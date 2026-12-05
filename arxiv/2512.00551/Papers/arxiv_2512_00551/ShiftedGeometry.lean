module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Asiryan, "The Linear Slicing Method
   for Equal Sums of Like Powers: Modular and Geometric Constraints", arXiv:2512.00551
   (2025-12-06), https://arxiv.org/abs/2512.00551. Original paper copyright (c) 2025 Valery
   Asiryan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2512_00551.AsymptoticDominance
public import Papers.arxiv_2512_00551.CentralSlice
public import Papers.arxiv_2512_00551.ModularObstruction

/-!
# Geometry of Shifted Linear Slices, Overlap Bounds, and Exclusion Zones

Formalization (under standard Lean axioms) of Section 5 of Valery Asiryan,
*The Linear Slicing Method for Equal Sums of Like Powers: Modular and Geometric Constraints*
(`arXiv:2512.00551`, `ak+bk=ck+dk.tex`, lines 398–591), together
with the combined slice-size column $2 M_k / (k - 1)$ of the odd-exponent table in Section 4
(lines 348–359) and joint cross-section verifications on classical taxicab witnesses.

For real $k > 1$ and $S \ge 0$, the slice power-sum function $f_S(x) = x^k + (S - x)^k$ on
$[0, S]$ attains its minimum $V_{\min}(S) = 2 (S / 2)^k$ at $x = S / 2$, its maximum $S^k$ at the
endpoints $0$ and $S$, and has exact image $[2 (S / 2)^k, S^k]$. Comparing the ranges on two
positive slices $a + b = S$ and $c + d = S + h$ yields the global overlap bound
\[
  \min\{S, S + h\} \ge C_k |h|, \qquad C_k := \frac{1}{2^{(k - 1) / k} - 1},
\]
which for $k = 13$ combines with $M_{13} = 2730 \mid h$ to force $\min\{S, S + h\} \ge 3047$ on
every non-central integer slice. For integer $k \ge 2$, a term-by-term binomial comparison proves
the quadratic power-mean upper bound
\[
  \frac{(X - \delta)^k + (X + \delta)^k}{2} \le \left(X + \frac{k - 1}{2 X} \delta^2\right)^k,
\]
yielding the local exclusion zone $\delta^2 \ge S h / (2 (k - 1))$ around the midpoint of the
smaller-sum slice, its combination $\min\{S, S + h\} \ge 2 M_k / (k - 1)$ with the modular
divisibility obstruction, and the strict dominance $C_k > 2 / (k - 1)$ for all integers $k \ge 2$.

## Main declarations

- **Slice minimum and overlap constant**:
  - `Papers.arxiv_2512_00551.sliceMin`, `Papers.arxiv_2512_00551.sliceMin_def`,
    `Papers.arxiv_2512_00551.sliceMin_apply`, `Papers.arxiv_2512_00551.sliceMin_zero`,
    `Papers.arxiv_2512_00551.sliceMin_nonneg`, `Papers.arxiv_2512_00551.sliceMin_pos`,
    `Papers.arxiv_2512_00551.sliceMin_eq_powerSlice_half`,
    `Papers.arxiv_2512_00551.sliceMin_natCast`.
  - `Papers.arxiv_2512_00551.overlapConst`, `Papers.arxiv_2512_00551.overlapConst_def`,
    `Papers.arxiv_2512_00551.overlapConst_one`,
    `Papers.arxiv_2512_00551.one_lt_two_rpow_sub_one_div`,
    `Papers.arxiv_2512_00551.overlapConst_pos`.
- **Slice range and midpoint-minimum convexity**:
  - `Papers.arxiv_2512_00551.isLeast_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.csInf_image_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.isGreatest_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.csSup_image_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.image_powerSlice_Icc`.
  - `Papers.arxiv_2512_00551.hasDerivAt_sliceMin`,
    `Papers.arxiv_2512_00551.strictMonoOn_sliceMin`,
    `Papers.arxiv_2512_00551.strictConvexOn_sliceMin`,
    `Papers.arxiv_2512_00551.sliceMin_add_sub_ge`,
    `Papers.arxiv_2512_00551.sliceMin_properties`.
- **Global overlap bounds and the $k = 13$ specialization**:
  - `Papers.arxiv_2512_00551.overlap_bound_pos`, `Papers.arxiv_2512_00551.overlap_bound`,
    `Papers.arxiv_2512_00551.overlapConst_mul_abs_le_min`,
    `Papers.arxiv_2512_00551.overlap_bound_sharp`.
  - `Papers.arxiv_2512_00551.overlapConst_thirteen_bounds`,
    `Papers.arxiv_2512_00551.overlap_bound_thirteen_real`,
    `Papers.arxiv_2512_00551.overlapConst_thirteen_mul_mdoModulus_gt`,
    `Papers.arxiv_2512_00551.overlap_bound_thirteen_nat`.
- **Exclusion zone principle and quadratic power-mean inequality**:
  - `Papers.arxiv_2512_00551.choose_two_mul_le_choose_mul_pow`,
    `Papers.arxiv_2512_00551.power_mean_quadratic_le`.
  - `Papers.arxiv_2512_00551.exclusion_zone`,
    `Papers.arxiv_2512_00551.exclusion_zone_pos`,
    `Papers.arxiv_2512_00551.exclusion_zone_neg`.
- **Combined MDO slice bounds, odd-exponent table values, and relative strength**:
  - `Papers.arxiv_2512_00551.combined_slice_lower_bound_real`,
    `Papers.arxiv_2512_00551.combined_slice_lower_bound_mdo`.
  - `Papers.arxiv_2512_00551.combined_mdo_bound_three` ..
    `Papers.arxiv_2512_00551.combined_mdo_bound_nineteen`,
    `Papers.arxiv_2512_00551.combined_mdo_table_odd`.
  - `Papers.arxiv_2512_00551.two_div_sub_one_lt_overlapConst`,
    `Papers.arxiv_2512_00551.two_mul_abs_div_lt_overlapConst_mul_abs`.
- **Joint cross-section taxicab verifications**:
  - `Papers.arxiv_2512_00551.ramanujanHardy_joint_slice_constraints`,
    `Papers.arxiv_2512_00551.euler_joint_slice_constraints`.

## Source correspondence

All references are to `ak+bk=ck+dk.tex`:
- Section 4 odd-exponent table, column $2 M_k / (k - 1)$ (lines 348–359):
  `Papers.arxiv_2512_00551.combined_mdo_bound_three` ..
  `Papers.arxiv_2512_00551.combined_mdo_bound_nineteen`,
  `Papers.arxiv_2512_00551.combined_mdo_table_odd`.
- Section 5 (`\label{sec:shifted-geometry}`, lines 398–591):
  - Slice minimum $V_{\min}(S)$, range $I_k(S) = [2(S/2)^k, S^k]$, and unlabelled Lemma 5.1
    (lines 401–417, 437–444):
    `Papers.arxiv_2512_00551.sliceMin`,
    `Papers.arxiv_2512_00551.isLeast_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.csInf_image_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.isGreatest_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.image_powerSlice_Icc`,
    `Papers.arxiv_2512_00551.strictMonoOn_sliceMin`,
    `Papers.arxiv_2512_00551.strictConvexOn_sliceMin`,
    `Papers.arxiv_2512_00551.sliceMin_add_sub_ge`,
    `Papers.arxiv_2512_00551.sliceMin_properties`.
  - Lemma 5.2 (`\label{lem:overlap}`, lines 419–463):
    `Papers.arxiv_2512_00551.overlapConst`,
    `Papers.arxiv_2512_00551.overlap_bound_pos`,
    `Papers.arxiv_2512_00551.overlap_bound`,
    `Papers.arxiv_2512_00551.overlapConst_mul_abs_le_min`,
    `Papers.arxiv_2512_00551.overlap_bound_sharp`.
  - Corollary 5.3 (`\label{cor:overlap-13}`, lines 465–479):
    `Papers.arxiv_2512_00551.overlapConst_thirteen_bounds`,
    `Papers.arxiv_2512_00551.overlap_bound_thirteen_real`,
    `Papers.arxiv_2512_00551.overlapConst_thirteen_mul_mdoModulus_gt`,
    `Papers.arxiv_2512_00551.overlap_bound_thirteen_nat`.
  - Theorem 5.4 (`\label{thm:exclusion}`, `\eqref{eq:power_mean_inequality}`,
    `\eqref{eq:coeff_comparison}`, lines 481–560):
    `Papers.arxiv_2512_00551.choose_two_mul_le_choose_mul_pow`,
    `Papers.arxiv_2512_00551.power_mean_quadratic_le`,
    `Papers.arxiv_2512_00551.exclusion_zone`,
    `Papers.arxiv_2512_00551.exclusion_zone_pos`,
    `Papers.arxiv_2512_00551.exclusion_zone_neg`.
  - Proposition 5.5 (`\label{prop:combination}`, lines 562–580):
    `Papers.arxiv_2512_00551.combined_slice_lower_bound_real`,
    `Papers.arxiv_2512_00551.combined_slice_lower_bound_mdo`.
  - Remark 5.6 (`Relative strength of bounds`, lines 582–590):
    `Papers.arxiv_2512_00551.two_div_sub_one_lt_overlapConst`,
    `Papers.arxiv_2512_00551.two_mul_abs_div_lt_overlapConst_mul_abs`.
- Cross-section taxicab witnesses (`k = 3`, `1729` and `k = 4`, `635318657`, lines 80–85, 281–288,
  419–590, 608–618):
  `Papers.arxiv_2512_00551.ramanujanHardy_joint_slice_constraints`,
  `Papers.arxiv_2512_00551.euler_joint_slice_constraints`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00551

/-! ### Midpoint slice minimum $V_{\min}(S)$ and overlap constant $C_k$ -/

/-- For real exponent `k` and slice sum `S`, the midpoint power-slice value
`V_{\min}(S) = 2 (S / 2) ^ k`. When `k > 1` and `S ≥ 0`, this equals the minimum of
`powerSlice k S` over `[0, S]`. -/
noncomputable def sliceMin (k S : ℝ) : ℝ :=
  2 * (S / 2) ^ k

/-- Function-level unfolding of `Papers.arxiv_2512_00551.sliceMin`. -/
theorem sliceMin_def (k : ℝ) : sliceMin k = fun S ↦ 2 * (S / 2) ^ k := by
  unfold sliceMin
  rfl

@[simp, grind =]
theorem sliceMin_apply (k S : ℝ) : sliceMin k S = 2 * (S / 2) ^ k := by
  unfold sliceMin
  rfl

/-- At slice sum `S = 0` and positive exponent `k > 0`, `sliceMin k 0 = 0`. -/
theorem sliceMin_zero {k : ℝ} (hk : 0 < k) : sliceMin k 0 = 0 := by
  rw [sliceMin_apply, zero_div, Real.zero_rpow hk.ne', mul_zero]

/-- Nonnegativity of `sliceMin k S` for nonnegative slice sum `S ≥ 0`. -/
theorem sliceMin_nonneg {k S : ℝ} (hS : 0 ≤ S) : 0 ≤ sliceMin k S := by
  rw [sliceMin_apply]
  exact mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg hS zero_le_two) k)

/-- Strict positivity of `sliceMin k S` for positive slice sum `S > 0`. -/
theorem sliceMin_pos {k S : ℝ} (hS : 0 < S) : 0 < sliceMin k S := by
  rw [sliceMin_apply]
  exact mul_pos zero_lt_two (Real.rpow_pos_of_pos (half_pos hS) k)

/-- Identification of `sliceMin k S` with the midpoint slice value `powerSlice k S (S / 2)`. -/
theorem sliceMin_eq_powerSlice_half (k S : ℝ) : sliceMin k S = powerSlice k S (S / 2) := by
  rw [sliceMin_apply, powerSlice_half]

/-- Compatibility of `sliceMin` at natural-number exponents `k : ℕ` with algebraic powers. -/
theorem sliceMin_natCast (k : ℕ) (S : ℝ) : sliceMin (k : ℝ) S = 2 * (S / 2) ^ k := by
  rw [sliceMin_apply, Real.rpow_natCast]

/-- For real exponent `k`, the global slice-overlap constant
`C_k = 1 / (2 ^ ((k - 1) / k) - 1)`. -/
noncomputable def overlapConst (k : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ ((k - 1) / k) - 1)

/-- Explicit formula for `Papers.arxiv_2512_00551.overlapConst`. -/
theorem overlapConst_def (k : ℝ) : overlapConst k = 1 / ((2 : ℝ) ^ ((k - 1) / k) - 1) := by
  unfold overlapConst
  rfl

@[simp, grind =]
theorem overlapConst_one : overlapConst 1 = 0 := by
  rw [overlapConst_def]; norm_num

/-- For real `k > 1`, `1 < 2 ^ ((k - 1) / k)`. -/
theorem one_lt_two_rpow_sub_one_div {k : ℝ} (hk : 1 < k) : 1 < (2 : ℝ) ^ ((k - 1) / k) :=
  Real.one_lt_rpow one_lt_two (div_pos (sub_pos.mpr hk) (zero_lt_one.trans hk))

/-- Strict positivity of `overlapConst k` for real `k > 1`. -/
theorem overlapConst_pos {k : ℝ} (hk : 1 < k) : 0 < overlapConst k := by
  rw [overlapConst_def]
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_two_rpow_sub_one_div hk))

/-! ### Slice image interval and convexity of $V_{\min}(S)$ -/

/-- For real `k > 1` and `S ≥ 0`, `sliceMin k S` is the least value of `powerSlice k S` on
`[0, S]`. -/
theorem isLeast_powerSlice_Icc {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    IsLeast (powerSlice k S '' Set.Icc 0 S) (sliceMin k S) := by
  refine ⟨⟨S / 2, ⟨div_nonneg hS zero_le_two, half_le_self hS⟩,
      (sliceMin_eq_powerSlice_half k S).symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [sliceMin_apply]
  exact two_mul_half_rpow_le_powerSlice hk hx

/-- Guarded infimum evaluation: for real `k > 1` and `S ≥ 0`, the infimum of `powerSlice k S` over
`[0, S]` equals `sliceMin k S`. -/
theorem csInf_image_powerSlice_Icc {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    sInf (powerSlice k S '' Set.Icc 0 S) = sliceMin k S :=
  (isLeast_powerSlice_Icc hk hS).csInf_eq

/-- For real `k > 1` and `S ≥ 0`, `S ^ k` is the greatest value of `powerSlice k S` on `[0, S]`. -/
theorem isGreatest_powerSlice_Icc {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    IsGreatest (powerSlice k S '' Set.Icc 0 S) (S ^ k) := by
  refine ⟨⟨0, ⟨le_rfl, hS⟩, powerSlice_zero (zero_lt_one.trans hk) S⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact powerSlice_le_rpow hk hx

/-- Guarded supremum evaluation: for real `k > 1` and `S ≥ 0`, the supremum of `powerSlice k S`
over `[0, S]` equals `S ^ k`. -/
theorem csSup_image_powerSlice_Icc {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    sSup (powerSlice k S '' Set.Icc 0 S) = S ^ k :=
  (isGreatest_powerSlice_Icc hk hS).csSup_eq

private lemma continuousOn_powerSlice_Icc {k S : ℝ} (hk : 0 ≤ k) :
    ContinuousOn (powerSlice k S) (Set.Icc 0 S) := by
  rw [powerSlice_def]
  exact (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hk)).add
    ((continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ ↦ Or.inr hk))

/-- For real `k > 1` and `S ≥ 0`, the image of `[0, S]` under `powerSlice k S` is the closed
interval `[sliceMin k S, S ^ k] = [2 (S / 2) ^ k, S ^ k]`. -/
theorem image_powerSlice_Icc {k S : ℝ} (hk : 1 < k) (hS : 0 ≤ S) :
    powerSlice k S '' Set.Icc 0 S = Set.Icc (sliceMin k S) (S ^ k) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(isLeast_powerSlice_Icc hk hS).2 ⟨x, hx, rfl⟩,
      (isGreatest_powerSlice_Icc hk hS).2 ⟨x, hx, rfl⟩⟩
  · have hsub : Set.Icc 0 (S / 2) ⊆ Set.Icc 0 S :=
      Set.Icc_subset_Icc_right (half_le_self hS)
    have hcont : ContinuousOn (powerSlice k S) (Set.Icc 0 (S / 2)) :=
      (continuousOn_powerSlice_Icc hk0.le).mono hsub
    have hivt := intermediate_value_Icc' (div_nonneg hS zero_le_two) hcont
    rw [← sliceMin_eq_powerSlice_half k S, powerSlice_zero hk0 S] at hivt
    exact hivt.trans (Set.image_mono hsub)

/-- For any real `k` and `S > 0`, `sliceMin k` has derivative `k * (S / 2) ^ (k - 1)` at `S`. -/
theorem hasDerivAt_sliceMin {k S : ℝ} (hS : 0 < S) :
    HasDerivAt (sliceMin k) (k * (S / 2) ^ (k - 1)) S := by
  rw [sliceMin_def]
  have h_half : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) S := (hasDerivAt_id S).div_const 2
  have h_mul := (h_half.rpow_const (p := k) (Or.inl (half_pos hS).ne')).const_mul 2
  have hderiv : 2 * (1 / 2 * k * (S / 2) ^ (k - 1)) = k * (S / 2) ^ (k - 1) := by ring
  exact hderiv ▸ h_mul

/-- For real `k > 1`, `sliceMin k` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_sliceMin {k : ℝ} (hk : 1 < k) :
    StrictMonoOn (sliceMin k) (Set.Ioi 0) := by
  intro x hx y _ hxy
  rw [Set.mem_Ioi] at hx
  rw [sliceMin_apply, sliceMin_apply]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (half_pos hx).le (div_lt_div_of_pos_right hxy zero_lt_two)
      (zero_lt_one.trans hk))
    zero_lt_two

/-- For real `k > 1`, `sliceMin k` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_sliceMin {k : ℝ} (hk : 1 < k) :
    StrictConvexOn ℝ (Set.Ioi 0) (sliceMin k) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  rw [Set.mem_Ioi] at hx hy
  have hne : x / 2 ≠ y / 2 := fun heq ↦ hxy (by linarith)
  have hconv := (strictConvexOn_rpow hk).2
    (Set.mem_Ici.mpr (half_pos hx).le) (Set.mem_Ici.mpr (half_pos hy).le) hne ha hb hab
  simp only [sliceMin_apply, smul_eq_mul] at hconv ⊢
  have hlin : (a * x + b * y) / 2 = a * (x / 2) + b * (y / 2) := by ring
  rw [hlin]
  linarith

/-- First-order convexity lower bound for `sliceMin k`: for real `k > 1`, `S > 0`, and `h > 0`,
`k * (S / 2) ^ (k - 1) * h ≤ sliceMin k (S + h) - sliceMin k S`. -/
theorem sliceMin_add_sub_ge {k S h : ℝ} (hk : 1 < k) (hS : 0 < S) (hh : 0 < h) :
    k * (S / 2) ^ (k - 1) * h ≤ sliceMin k (S + h) - sliceMin k S := by
  have hlt : S < S + h := by linarith
  have hcont : ContinuousOn (sliceMin k) (Set.Icc S (S + h)) := fun x hx ↦
    (hasDerivAt_sliceMin (lt_of_lt_of_le hS hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (sliceMin k)
    (fun x ↦ k * (x / 2) ^ (k - 1)) hlt hcont
    (fun x hx ↦ hasDerivAt_sliceMin (lt_of_lt_of_le hS hx.1.le))
  have hdiff : S + h - S = h := by ring
  rw [hdiff, eq_div_iff hh.ne'] at hslope
  rw [← hslope]
  have hrpow : (S / 2) ^ (k - 1) ≤ (c / 2) ^ (k - 1) :=
    Real.rpow_le_rpow (half_pos hS).le (by linarith [hc.1]) (by linarith)
  have hk_pos : 0 ≤ k := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hk_pos) hh.le

/-- Bundled monotonicity, strict convexity, and increment bound for `sliceMin k` on `(0, ∞)` when
`k > 1`. -/
theorem sliceMin_properties {k : ℝ} (hk : 1 < k) :
    StrictMonoOn (sliceMin k) (Set.Ioi 0) ∧
      StrictConvexOn ℝ (Set.Ioi 0) (sliceMin k) ∧
      ∀ ⦃S h : ℝ⦄, 0 < S → 0 < h →
        k * (S / 2) ^ (k - 1) * h ≤ sliceMin k (S + h) - sliceMin k S :=
  ⟨strictMonoOn_sliceMin hk, strictConvexOn_sliceMin hk,
    fun _ _ hS hh ↦ sliceMin_add_sub_ge hk hS hh⟩

/-! ### Global overlap bound for shifted slices and the case $k = 13$ -/

/-- Positive-shift global overlap bound: if `k > 1`, `S > 0`, `h > 0`, and nonnegative reals
`a, b, c, d` satisfy `a + b = S`, `c + d = S + h`, and `a ^ k + b ^ k = c ^ k + d ^ k`, then
`h / (2 ^ ((k - 1) / k) - 1) ≤ S`. -/
theorem overlap_bound_pos {k S h a b c d : ℝ} (hk : 1 < k) (hS : 0 < S) (hh : 0 < h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a + b = S) (hcd : c + d = S + h) (hpow : a ^ k + b ^ k = c ^ k + d ^ k) :
    h / ((2 : ℝ) ^ ((k - 1) / k) - 1) ≤ S := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hSh : 0 < S + h := by linarith
  have h_upper : a ^ k + b ^ k ≤ S ^ k := by
    have ha_mem : a ∈ Set.Icc 0 S := ⟨ha, by linarith⟩
    have hslice := powerSlice_le_rpow hk ha_mem
    rwa [powerSlice_apply, show S - a = b by linarith] at hslice
  have h_lower : 2 * ((S + h) / 2) ^ k ≤ c ^ k + d ^ k := by
    have hc_mem : c ∈ Set.Icc 0 (S + h) := ⟨hc, by linarith⟩
    have hslice := two_mul_half_rpow_le_powerSlice hk hc_mem
    rwa [powerSlice_apply, show S + h - c = d by linarith] at hslice
  have hrange : 2 * ((S + h) / 2) ^ k ≤ S ^ k := by linarith
  set r : ℝ := (2 : ℝ) ^ ((k - 1) / k)
  have hr_gt : 1 < r := one_lt_two_rpow_sub_one_div hk
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hr_pow : r ^ k = (2 : ℝ) ^ (k - 1) := by
    dsimp [r]
    rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hk0.ne']
  have h2_pow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = 1 + (k - 1) by ring]
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
  have hlhs_eq : ((S + h) / r) ^ k = 2 * ((S + h) / 2) ^ k := by
    rw [Real.div_rpow hSh.le hr_pos.le k, Real.div_rpow hSh.le zero_le_two k, hr_pow, h2_pow]
    have hpos : 0 < (2 : ℝ) ^ (k - 1) := Real.rpow_pos_of_pos zero_lt_two _
    field_simp
  have hrpow_le : ((S + h) / r) ^ k ≤ S ^ k := by linarith
  have hdiv_le : (S + h) / r ≤ S :=
    (Real.rpow_le_rpow_iff (div_nonneg hSh.le hr_pos.le) hS.le hk0).mp hrpow_le
  have hmul_le : S + h ≤ S * r := (div_le_iff₀ hr_pos).mp hdiv_le
  rw [div_le_iff₀ (sub_pos.mpr hr_gt)]
  linarith

/-- Symmetric global overlap bound for shifted slices: if `k > 1`, `S > 0`, `S + h > 0`, and
nonnegative reals `a, b, c, d` satisfy `a + b = S`, `c + d = S + h`, and
`a ^ k + b ^ k = c ^ k + d ^ k`, then `|h| / (2 ^ ((k - 1) / k) - 1) ≤ min S (S + h)`. -/
theorem overlap_bound {k S h a b c d : ℝ} (hk : 1 < k) (hS : 0 < S) (hSh : 0 < S + h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a + b = S) (hcd : c + d = S + h) (hpow : a ^ k + b ^ k = c ^ k + d ^ k) :
    |h| / ((2 : ℝ) ^ ((k - 1) / k) - 1) ≤ min S (S + h) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have hbound := overlap_bound_pos hk hSh (neg_pos.mpr hh) hc hd ha hb hcd
      (by linarith) hpow.symm
    rwa [abs_of_neg hh, min_eq_right (by linarith)]
  · simp [hS.le]
  · have hbound := overlap_bound_pos hk hS hh ha hb hc hd hab hcd hpow
    rwa [abs_of_pos hh, min_eq_left (by linarith)]

/-- Equivalent formulation of `Papers.arxiv_2512_00551.overlap_bound` in terms of
`overlapConst k`: `overlapConst k * |h| ≤ min S (S + h)`. -/
theorem overlapConst_mul_abs_le_min {k S h a b c d : ℝ} (hk : 1 < k) (hS : 0 < S)
    (hSh : 0 < S + h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a + b = S) (hcd : c + d = S + h) (hpow : a ^ k + b ^ k = c ^ k + d ^ k) :
    overlapConst k * |h| ≤ min S (S + h) := by
  rw [overlapConst_def, one_div_mul_eq_div]
  exact overlap_bound hk hS hSh ha hb hc hd hab hcd hpow

/-- Sharpness of `Papers.arxiv_2512_00551.overlap_bound` over `ℝ`: for every `k > 1` and
`S > 0`, choosing `h = (2 ^ ((k - 1) / k) - 1) * S > 0`, `(a, b) = (0, S)`, and
`c = d = (S + h) / 2` satisfies `a ^ k + b ^ k = c ^ k + d ^ k` and attains
`overlapConst k * |h| = min S (S + h) = S` with equality. -/
theorem overlap_bound_sharp {k S : ℝ} (hk : 1 < k) (hS : 0 < S) :
    let h := ((2 : ℝ) ^ ((k - 1) / k) - 1) * S
    let c := (S + h) / 2
    0 < h ∧ (0 : ℝ) ^ k + S ^ k = c ^ k + c ^ k ∧
      overlapConst k * |h| = min S (S + h) := by
  intro h c
  have hk0 : 0 < k := zero_lt_one.trans hk
  set r : ℝ := (2 : ℝ) ^ ((k - 1) / k)
  have hr1 : 1 < r := one_lt_two_rpow_sub_one_div hk
  have hh_pos : 0 < h := mul_pos (sub_pos.mpr hr1) hS
  have hSh_eq : S + h = r * S := by dsimp [h]; ring
  refine ⟨hh_pos, ?_, ?_⟩
  · rw [Real.zero_rpow hk0.ne', zero_add]
    have hc_eq : c = (2 : ℝ) ^ (-(1 / k)) * S := by
      dsimp [c]
      rw [hSh_eq, mul_div_right_comm]
      congr 1
      dsimp [r]
      rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
      calc
        (2 : ℝ) ^ ((k - 1) / k) = (2 : ℝ) ^ (-(1 / k) + 1) := by
          congr 1
          field_simp
          ring
        _ = (2 : ℝ) ^ (-(1 / k)) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add zero_lt_two _ _
        _ = (2 : ℝ) ^ (-(1 / k)) * 2 := by rw [Real.rpow_one]
    rw [hc_eq, ← two_mul, Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hS.le,
      ← Real.rpow_mul zero_le_two]
    have hexp2 : -(1 / k) * k = -1 := by field_simp
    rw [hexp2, ← mul_assoc]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-1 : ℝ) = 1 := by norm_num
    rw [h2, one_mul]
  · rw [abs_of_pos hh_pos, min_eq_left (by linarith), overlapConst_def]
    change (1 / (r - 1)) * ((r - 1) * S) = S
    have hsub : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp

/-- Tight rational enclosure of `overlapConst 13 = 1 / (2 ^ (12 / 13) - 1)`:
`1.115878 < overlapConst 13 < 1.115879`. -/
theorem overlapConst_thirteen_bounds :
    (1.115878 : ℝ) < overlapConst 13 ∧ overlapConst 13 < (1.115879 : ℝ) := by
  set r : ℝ := (2 : ℝ) ^ (((13 : ℝ) - 1) / 13)
  have hr1 : 1 < r := one_lt_two_rpow_sub_one_div (by norm_num : (1 : ℝ) < 13)
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr_nonneg : 0 ≤ r := (zero_lt_one.trans hr1).le
  have hr_pow : r ^ (13 : ℕ) = 4096 := by
    rw [← Real.rpow_natCast r 13]
    dsimp [r]
    rw [← Real.rpow_mul zero_le_two]
    norm_num
  rw [overlapConst_def]
  change (1.115878 : ℝ) < 1 / (r - 1) ∧ 1 / (r - 1) < (1.115879 : ℝ)
  constructor
  · rw [lt_div_iff₀ hr_sub_pos]
    suffices hr_lt : r < 2.115878 / 1.115878 by linarith
    rw [← pow_lt_pow_iff_left₀ hr_nonneg (by positivity) (by decide : (13 : ℕ) ≠ 0), hr_pow]
    norm_num
  · rw [div_lt_iff₀ hr_sub_pos]
    suffices hr_gt : 2.115879 / 1.115879 < r by linarith
    rw [← pow_lt_pow_iff_left₀ (by positivity) hr_nonneg (by decide : (13 : ℕ) ≠ 0), hr_pow]
    norm_num

private lemma pos_of_nonneg_pow_add_eq {k : ℕ} (hk : k ≠ 0) {a b c d S h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k)
    (hab : S = a + b) (hcd : S + h = c + d) (hh : h ≠ 0) :
    0 < S ∧ 0 < S + h := by
  have hS_nn : 0 ≤ S := by linarith
  have hSh_nn : 0 ≤ S + h := by linarith
  refine ⟨lt_of_le_of_ne hS_nn ?_, lt_of_le_of_ne hSh_nn ?_⟩
  · intro hS0
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, zero_pow hk, add_zero] at hpow
    have hc_nn : 0 ≤ c ^ k := pow_nonneg hc k
    have hd_nn : 0 ≤ d ^ k := pow_nonneg hd k
    have hc0 : c = 0 := eq_zero_of_pow_eq_zero (by linarith : c ^ k = 0)
    have hd0 : d = 0 := eq_zero_of_pow_eq_zero (by linarith : d ^ k = 0)
    exact hh (by linarith)
  · intro hSh0
    have hc0 : c = 0 := by linarith
    have hd0 : d = 0 := by linarith
    rw [hc0, hd0, zero_pow hk, add_zero] at hpow
    have ha_nn : 0 ≤ a ^ k := pow_nonneg ha k
    have hb_nn : 0 ≤ b ^ k := pow_nonneg hb k
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero (by linarith : a ^ k = 0)
    have hb0 : b = 0 := eq_zero_of_pow_eq_zero (by linarith : b ^ k = 0)
    exact hh (by linarith)

/-- Real overlap bound for $k = 13$: if nonnegative reals `a, b, c, d` satisfy
`a ^ 13 + b ^ 13 = c ^ 13 + d ^ 13` with `S = a + b`, `S + h = c + d`, and `h ≠ 0`, then
`overlapConst 13 * |h| ≤ min S (S + h)`. -/
theorem overlap_bound_thirteen_real {a b c d S h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ (13 : ℕ) + b ^ (13 : ℕ) = c ^ (13 : ℕ) + d ^ (13 : ℕ))
    (hab : S = a + b) (hcd : S + h = c + d) (hh : h ≠ 0) :
    overlapConst 13 * |h| ≤ min S (S + h) := by
  obtain ⟨hS_pos, hSh_pos⟩ :=
    pos_of_nonneg_pow_add_eq (by decide : (13 : ℕ) ≠ 0) ha hb hc hd hpow hab hcd hh
  have hpow_r : a ^ (13 : ℝ) + b ^ (13 : ℝ) = c ^ (13 : ℝ) + d ^ (13 : ℝ) := by
    have h13 : (13 : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
    rw [h13, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    exact hpow
  exact overlapConst_mul_abs_le_min (by norm_num : (1 : ℝ) < 13) hS_pos hSh_pos ha hb hc hd
    hab.symm hcd.symm hpow_r

/-- Product lower bound at $k = 13$: `3046 < overlapConst 13 * mdoModulus 13` (since
`mdoModulus 13 = 2730` and `1.115878 * 2730 = 3046.34694 > 3046`). -/
theorem overlapConst_thirteen_mul_mdoModulus_gt :
    (3046 : ℝ) < overlapConst 13 * (mdoModulus 13 : ℝ) := by
  have hc := overlapConst_thirteen_bounds.1
  rw [mdoModulus_thirteen]
  push_cast
  linarith

/-- Non-central integer slice bound at $k = 13$: for any nonnegative integers `a, b, c, d, S` and
nonzero shift `h ≠ 0` satisfying `a ^ 13 + b ^ 13 = c ^ 13 + d ^ 13`, `S = a + b`, and
`S + h = c + d`, `2730 ∣ h`, `3046 < overlapConst 13 * mdoModulus 13`, and
`3047 ≤ min (a + b) (c + d)`. -/
theorem overlap_bound_thirteen_nat {a b c d : ℕ} {S : ℕ} {h : ℤ}
    (hpow : a ^ 13 + b ^ 13 = c ^ 13 + d ^ 13)
    (hab : S = a + b) (hcd : (S : ℤ) + h = (c + d : ℤ)) (hh : h ≠ 0) :
    (2730 : ℤ) ∣ h ∧
      (3046 : ℝ) < overlapConst 13 * (mdoModulus 13 : ℝ) ∧
      3047 ≤ min (a + b) (c + d) := by
  have hdvd_mod : (mdoModulus 13 : ℤ) ∣ h :=
    mdoModulus_dvd_nat_shift (by decide : 2 ≤ 13) hpow (by omega)
  have hdvd : (2730 : ℤ) ∣ h := by
    rw [mdoModulus_thirteen] at hdvd_mod
    exact hdvd_mod
  have hpow_z : (a : ℤ) ^ 13 + (b : ℤ) ^ 13 = (c : ℤ) ^ 13 + (d : ℤ) ^ 13 := by
    exact_mod_cast hpow
  have hle_nat : mdoModulus 13 ≤ h.natAbs :=
    mdoModulus_le_natAbs_shift_of_ne_zero (by decide : 2 ≤ 13) hpow_z (by omega) hh
  have hle_abs : (mdoModulus 13 : ℝ) ≤ |(h : ℝ)| := by
    have hcast : ((mdoModulus 13 : ℕ) : ℝ) ≤ ((h.natAbs : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
  have hpow_r : (a : ℝ) ^ (13 : ℕ) + (b : ℝ) ^ (13 : ℕ) =
      (c : ℝ) ^ (13 : ℕ) + (d : ℝ) ^ (13 : ℕ) := by exact_mod_cast hpow
  have hab_r : (S : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast hab
  have hcd_r : (S : ℝ) + (h : ℝ) = (c : ℝ) + (d : ℝ) := by exact_mod_cast hcd
  have hov := overlap_bound_thirteen_real a.cast_nonneg b.cast_nonneg c.cast_nonneg d.cast_nonneg
    hpow_r hab_r hcd_r (Int.cast_ne_zero.mpr hh)
  have hmin_eq : min (S : ℝ) ((S : ℝ) + (h : ℝ)) = ((min (a + b) (c + d) : ℕ) : ℝ) := by
    rw [hcd_r, hab_r]
    push_cast
    rfl
  have hgt_prod := overlapConst_thirteen_mul_mdoModulus_gt
  have hc_pos : 0 < overlapConst 13 := overlapConst_pos (by norm_num)
  have hgt_3046 : ((3046 : ℕ) : ℝ) < ((min (a + b) (c + d) : ℕ) : ℝ) := by
    calc
      ((3046 : ℕ) : ℝ) = (3046 : ℝ) := by norm_num
      _ < overlapConst 13 * (mdoModulus 13 : ℝ) := hgt_prod
      _ ≤ overlapConst 13 * |(h : ℝ)| := mul_le_mul_of_nonneg_left hle_abs hc_pos.le
      _ ≤ min (S : ℝ) ((S : ℝ) + (h : ℝ)) := hov
      _ = ((min (a + b) (c + d) : ℕ) : ℝ) := hmin_eq
  have hlt_nat : 3046 < min (a + b) (c + d) := Nat.cast_lt.mp hgt_3046
  exact ⟨hdvd, hgt_prod, by omega⟩

/-! ### Exclusion zone principle and quadratic power-mean inequality -/

private lemma two_pow_mul_choose_two_mul_le (k m : ℕ) :
    2 ^ m * k.choose (2 * m) ≤ k.choose m * (k - 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < (m + 1) * (2 * m + 1) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    have h1 := Nat.choose_succ_right_eq k (2 * m + 1)
    have h2 := Nat.choose_succ_right_eq k (2 * m)
    have h3 := Nat.choose_succ_right_eq k m
    have hlhs : 2 ^ (m + 1) * k.choose (2 * (m + 1)) * ((m + 1) * (2 * m + 1)) =
        (2 ^ m * k.choose (2 * m)) * ((k - 2 * m) * (k - (2 * m + 1))) := by
      calc
        2 ^ (m + 1) * k.choose (2 * (m + 1)) * ((m + 1) * (2 * m + 1))
            = 2 ^ m * (k.choose (2 * m + 2) * (2 * m + 2)) * (2 * m + 1) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ]; ring
        _ = 2 ^ m * (k.choose (2 * m + 1) * (k - (2 * m + 1))) * (2 * m + 1) := by rw [h1]
        _ = 2 ^ m * (k.choose (2 * m + 1) * (2 * m + 1)) * (k - (2 * m + 1)) := by ring
        _ = (2 ^ m * k.choose (2 * m)) * ((k - 2 * m) * (k - (2 * m + 1))) := by rw [h2]; ring
    have hrhs : k.choose (m + 1) * (k - 1) ^ (m + 1) * ((m + 1) * (2 * m + 1)) =
        (k.choose m * (k - 1) ^ m) * ((k - m) * (k - 1) * (2 * m + 1)) := by
      calc
        k.choose (m + 1) * (k - 1) ^ (m + 1) * ((m + 1) * (2 * m + 1))
            = (k.choose (m + 1) * (m + 1)) * (k - 1) ^ m * ((k - 1) * (2 * m + 1)) := by
              rw [pow_succ]; ring
        _ = (k.choose m * (k - 1) ^ m) * ((k - m) * (k - 1) * (2 * m + 1)) := by rw [h3]; ring
    rw [hlhs, hrhs]
    have hfac : (k - 2 * m) * (k - (2 * m + 1)) ≤ (k - m) * (k - 1) * (2 * m + 1) := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul (Nat.mul_le_mul (by omega : k - 2 * m ≤ k - m)
          (by omega : k - (2 * m + 1) ≤ k - 1)) (by omega : 1 ≤ 2 * m + 1)
    exact Nat.mul_le_mul ih hfac

/-- Binomial coefficient comparison: for every integer `k ≥ 2` and `m : ℕ`,
`(k.choose (2 * m) : ℝ) ≤ (k.choose m : ℝ) * (((k : ℝ) - 1) / 2) ^ m`. -/
theorem choose_two_mul_le_choose_mul_pow {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (k.choose (2 * m) : ℝ) ≤ (k.choose m : ℝ) * (((k : ℝ) - 1) / 2) ^ m := by
  have hreal : ((2 ^ m * k.choose (2 * m) : ℕ) : ℝ) ≤
      ((k.choose m * (k - 1) ^ m : ℕ) : ℝ) := Nat.cast_le.mpr (two_pow_mul_choose_two_mul_le k m)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hreal
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  linarith

private lemma pow_sub_add_pow_div_two_eq_sum (k : ℕ) (X δ : ℝ) :
    ((X - δ) ^ k + (X + δ) ^ k) / 2 =
      ∑ m ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * m) : ℝ) * X ^ (k - 2 * m) * δ ^ (2 * m) := by
  have hexp1 : (X - δ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (-δ) ^ j * X ^ (k - j) * (k.choose j : ℝ) := by
    rw [show X - δ = -δ + X by ring, add_pow]
  have hexp2 : (X + δ) ^ k =
      ∑ j ∈ Finset.range (k + 1), δ ^ j * X ^ (k - j) * (k.choose j : ℝ) := by
    rw [show X + δ = δ + X by ring, add_pow]
  rw [hexp1, hexp2, ← Finset.sum_add_distrib, Finset.sum_div]
  have hterm : ∀ j : ℕ,
      ((-δ) ^ j * X ^ (k - j) * (k.choose j : ℝ) +
          δ ^ j * X ^ (k - j) * (k.choose j : ℝ)) / 2 =
        if j % 2 = 0 then (k.choose j : ℝ) * X ^ (k - j) * δ ^ j else 0 := fun j ↦ by
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · rw [hj]; simp only [↓reduceIte]; rw [Even.neg_pow ⟨j / 2, by omega⟩]; ring
    · rw [hj]; simp only [one_ne_zero, ↓reduceIte]; rw [Odd.neg_pow ⟨j / 2, by omega⟩]; ring
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j ↦ j / 2) (fun m ↦ 2 * m) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; rw [Finset.mem_range]; omega
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_filter] at hj; omega
  · intro m _; omega
  · intro j hj; rw [Finset.mem_filter] at hj; rw [show 2 * (j / 2) = j by omega]

/-- Quadratic power-mean upper bound: for every integer `k ≥ 2`, `X > 0`, and `δ ∈ ℝ`,
`((X - δ) ^ k + (X + δ) ^ k) / 2 ≤ (X + (k - 1) / (2 * X) * δ ^ 2) ^ k`. -/
theorem power_mean_quadratic_le {k : ℕ} (hk : 2 ≤ k) {X : ℝ} (hX : 0 < X) (δ : ℝ) :
    ((X - δ) ^ k + (X + δ) ^ k) / 2 ≤ (X + ((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ k := by
  rw [pow_sub_add_pow_div_two_eq_sum]
  have hrhs : (X + ((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        (((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ m * X ^ (k - m) * (k.choose m : ℝ) := by
    rw [show X + ((k : ℝ) - 1) / (2 * X) * δ ^ 2 =
        ((k : ℝ) - 1) / (2 * X) * δ ^ 2 + X by ring, add_pow]
  rw [hrhs]
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hstep1 : ∑ m ∈ Finset.range (k / 2 + 1),
        (k.choose (2 * m) : ℝ) * X ^ (k - 2 * m) * δ ^ (2 * m) ≤
      ∑ m ∈ Finset.range (k / 2 + 1),
        (((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ m * X ^ (k - m) * (k.choose m : ℝ) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have h2m : 2 * m ≤ k := by omega
    have hkm : k - m = k - 2 * m + m := by omega
    have hrhs_m : (((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ m * X ^ (k - m) * (k.choose m : ℝ) =
        (k.choose m : ℝ) * (((k : ℝ) - 1) / 2) ^ m * (X ^ (k - 2 * m) * δ ^ (2 * m)) := by
      rw [hkm, pow_add, mul_pow, div_pow, mul_pow, div_pow, ← pow_mul]
      have hXm : X ^ m ≠ 0 := pow_ne_zero m hX.ne'
      field_simp
    rw [hrhs_m, mul_assoc]
    have hnonneg : 0 ≤ X ^ (k - 2 * m) * δ ^ (2 * m) := by
      rw [pow_mul]
      exact mul_nonneg (pow_nonneg hX.le _) (pow_nonneg (sq_nonneg δ) m)
    exact mul_le_mul_of_nonneg_right (choose_two_mul_le_choose_mul_pow hk m) hnonneg
  have hstep2 : ∑ m ∈ Finset.range (k / 2 + 1),
        (((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ m * X ^ (k - m) * (k.choose m : ℝ) ≤
      ∑ m ∈ Finset.range (k + 1),
        (((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ m * X ^ (k - m) * (k.choose m : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ ↦ ?_
    have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith
    positivity
  exact hstep1.trans hstep2

private lemma exclusion_zone_pos_core {k : ℕ} (hk : 2 ≤ k) {S h a b c d : ℝ}
    (hS : 0 < S) (hh : 0 < h) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hab : a + b = S) (hcd : c + d = S + h) :
    S * h / (2 * ((k : ℝ) - 1)) ≤ (|a - b| / 2) ^ 2 := by
  set X : ℝ := S / 2
  set δ : ℝ := |a - b| / 2
  have hX : 0 < X := half_pos hS
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_sub_pos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk1
  have hab_pow : (X - δ) ^ k + (X + δ) ^ k = a ^ k + b ^ k := by
    rcases le_or_gt a b with hle | hgt
    · have habs : |a - b| = b - a := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have h1 : X - δ = a := by dsimp [X, δ]; rw [habs]; linarith
      have h2 : X + δ = b := by dsimp [X, δ]; rw [habs]; linarith
      rw [h1, h2]
    · have habs : |a - b| = a - b := abs_of_pos (by linarith)
      have h1 : X - δ = b := by dsimp [X, δ]; rw [habs]; linarith
      have h2 : X + δ = a := by dsimp [X, δ]; rw [habs]; linarith
      rw [h1, h2, add_comm]
  have hcd_min : 2 * (X + h / 2) ^ k ≤ c ^ k + d ^ k := by
    have hc_mem : c ∈ Set.Icc 0 (S + h) := ⟨hc, by linarith⟩
    have hslice := two_mul_half_rpow_le_powerSlice hk1 hc_mem
    rw [powerSlice_natCast, Real.rpow_natCast, show S + h - c = d by linarith,
      show (S + h) / 2 = X + h / 2 by dsimp [X]; ring] at hslice
    exact hslice
  have hquad := power_mean_quadratic_le hk hX δ
  have hpow_le : (X + h / 2) ^ k ≤ (X + ((k : ℝ) - 1) / (2 * X) * δ ^ 2) ^ k := by linarith
  have hbase_le : X + h / 2 ≤ X + ((k : ℝ) - 1) / (2 * X) * δ ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : k ≠ 0)).mp hpow_le
  have hlin : h / 2 ≤ ((k : ℝ) - 1) / (2 * X) * δ ^ 2 := by linarith
  have hmul : X * h ≤ ((k : ℝ) - 1) * δ ^ 2 := by
    have h2X : 0 < 2 * X := by positivity
    have h_ineq := mul_le_mul_of_nonneg_left hlin h2X.le
    have hl : 2 * X * (h / 2) = X * h := by ring
    have hr : 2 * X * (((k : ℝ) - 1) / (2 * X) * δ ^ 2) = ((k : ℝ) - 1) * δ ^ 2 := by
      field_simp
    linarith
  rw [div_le_iff₀ (mul_pos zero_lt_two hk_sub_pos)]
  dsimp [X, δ] at hmul ⊢
  linarith

/-- Symmetric exclusion-zone bound when `h < 0`: if `k ≥ 2`, `S > 0`, `h < 0`, and nonnegative
reals `a, b, c, d` satisfy `a ^ k + b ^ k = c ^ k + d ^ k`, `a + b = S`, and `c + d = S + h`, then
`(S + h) * (-h) / (2 * (k - 1)) ≤ (|c - d| / 2) ^ 2`. -/
theorem exclusion_zone_neg {k : ℕ} (hk : 2 ≤ k) {S h a b c d : ℝ}
    (hS : 0 < S) (hh : h < 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hab : a + b = S) (hcd : c + d = S + h) :
    (S + h) * (-h) / (2 * ((k : ℝ) - 1)) ≤ (|c - d| / 2) ^ 2 := by
  have hSh : 0 < S + h := by
    have hSh_nn : 0 ≤ S + h := by linarith
    refine lt_of_le_of_ne hSh_nn fun hSh0 ↦ ?_
    have hc0 : c = 0 := by linarith
    have hd0 : d = 0 := by linarith
    rw [hc0, hd0, zero_pow (by omega : k ≠ 0), add_zero] at hpow
    have ha_nn : 0 ≤ a ^ k := pow_nonneg ha k
    have hb_nn : 0 ≤ b ^ k := pow_nonneg hb k
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero (by linarith : a ^ k = 0)
    have hb0 : b = 0 := eq_zero_of_pow_eq_zero (by linarith : b ^ k = 0)
    linarith
  exact exclusion_zone_pos_core hk hSh (neg_pos.mpr hh) ha hb hpow.symm hcd (by linarith)

/-- Exclusion zone principle on non-central slices: for integer `k ≥ 2`, `S > 0`, `h ≠ 0`, and
nonnegative reals `a, b, c, d` satisfying `a ^ k + b ^ k = c ^ k + d ^ k`, `a + b = S`, and
`c + d = S + h`, either `h > 0` and `S * h / (2 * (k - 1)) ≤ (|a - b| / 2) ^ 2` or `h < 0` and
`(S + h) * (-h) / (2 * (k - 1)) ≤ (|c - d| / 2) ^ 2`. -/
theorem exclusion_zone {k : ℕ} (hk : 2 ≤ k) {S h a b c d : ℝ}
    (hS : 0 < S) (hh : h ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hab : a + b = S) (hcd : c + d = S + h) :
    (0 < h ∧ S * h / (2 * ((k : ℝ) - 1)) ≤ (|a - b| / 2) ^ 2) ∨
      (h < 0 ∧ (S + h) * (-h) / (2 * ((k : ℝ) - 1)) ≤ (|c - d| / 2) ^ 2) := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · exact Or.inr ⟨hneg, exclusion_zone_neg hk hS hneg ha hb hc hd hpow hab hcd⟩
  · exact Or.inl ⟨hpos, exclusion_zone_pos_core hk hS hpos hc hd hpow hab hcd⟩

/-- Positive-shift exclusion zone bound: if `k ≥ 2`, `S > 0`, `h > 0`, and nonnegative reals
`a, b, c, d` satisfy `a ^ k + b ^ k = c ^ k + d ^ k`, `a + b = S`, and `c + d = S + h`, then
`S * h / (2 * (k - 1)) ≤ (|a - b| / 2) ^ 2`. -/
theorem exclusion_zone_pos {k : ℕ} (hk : 2 ≤ k) {S h a b c d : ℝ}
    (hS : 0 < S) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hab : a + b = S) (hcd : c + d = S + h) :
    S * h / (2 * ((k : ℝ) - 1)) ≤ (|a - b| / 2) ^ 2 := by
  rcases exclusion_zone hk hS hh.ne' ha hb hc hd hpow hab hcd with ⟨_, hle⟩ | ⟨hneg, _⟩
  · exact hle
  · linarith

/-! ### Combination with MDO, odd-exponent table bounds, and relative strength -/

private lemma half_abs_sub_sq_le {u v T : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = T) :
    (|u - v| / 2) ^ 2 ≤ T ^ 2 / 4 := by
  have hT : 0 ≤ T := by linarith
  have habs : |u - v| ≤ T := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : |u - v| / 2 ≤ T / 2 := div_le_div_of_nonneg_right habs zero_le_two
  have hsq : (|u - v| / 2) ^ 2 ≤ (T / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  linarith [show (T / 2) ^ 2 = T ^ 2 / 4 by ring]

/-- Real slice-size lower bound deduced from the exclusion zone principle: for integer `k ≥ 2`,
`S > 0`, `h ≠ 0`, and nonnegative reals `a, b, c, d` satisfying `a ^ k + b ^ k = c ^ k + d ^ k`,
`a + b = S`, and `c + d = S + h`, one has `2 * |h| / (k - 1) ≤ min S (S + h)`. -/
theorem combined_slice_lower_bound_real {k : ℕ} (hk : 2 ≤ k) {S h a b c d : ℝ}
    (hS : 0 < S) (hh : h ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k) (hab : a + b = S) (hcd : c + d = S + h) :
    2 * |h| / ((k : ℝ) - 1) ≤ min S (S + h) := by
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hSh : 0 < S + h :=
      (pos_of_nonneg_pow_add_eq (by omega : k ≠ 0) ha hb hc hd hpow hab.symm hcd.symm hh).2
    have hexcl := exclusion_zone_neg hk hS hneg ha hb hc hd hpow hab hcd
    have hdelta := half_abs_sub_sq_le hc hd hcd
    have hcomb : (S + h) * (-h) / (2 * ((k : ℝ) - 1)) ≤ (S + h) ^ 2 / 4 := hexcl.trans hdelta
    rw [div_le_iff₀ (mul_pos zero_lt_two hk_sub_pos)] at hcomb
    have hmul : (S + h) * (4 * (-h)) ≤ (S + h) * ((S + h) * (2 * ((k : ℝ) - 1))) := by linarith
    have hcancel := le_of_mul_le_mul_left hmul hSh
    rw [abs_of_neg hneg, min_eq_right (by linarith), div_le_iff₀ hk_sub_pos]
    linarith
  · have hexcl := exclusion_zone_pos hk hS hpos ha hb hc hd hpow hab hcd
    have hdelta := half_abs_sub_sq_le ha hb hab
    have hcomb : S * h / (2 * ((k : ℝ) - 1)) ≤ S ^ 2 / 4 := hexcl.trans hdelta
    rw [div_le_iff₀ (mul_pos zero_lt_two hk_sub_pos)] at hcomb
    have hmul : S * (4 * h) ≤ S * (S * (2 * ((k : ℝ) - 1))) := by linarith
    have hcancel := le_of_mul_le_mul_left hmul hS
    rw [abs_of_pos hpos, min_eq_left (by linarith), div_le_iff₀ hk_sub_pos]
    linarith

/-- Combined modular divisibility obstruction and exclusion-zone slice lower bound: for integer
`k ≥ 2`, nonnegative integers `a, b, c, d`, and nonzero shift `h = (c + d) - (a + b) ≠ 0`
satisfying `a ^ k + b ^ k = c ^ k + d ^ k`, one has `mdoModulus k ∣ h` and
`2 * mdoModulus k / (k - 1) ≤ min (a + b) (c + d)`. -/
theorem combined_slice_lower_bound_mdo {k a b c d : ℕ} {h : ℤ} (hk : 2 ≤ k)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k)
    (hshift : (c + d : ℤ) - (a + b : ℤ) = h) (hh : h ≠ 0) :
    (mdoModulus k : ℤ) ∣ h ∧
      2 * (mdoModulus k : ℝ) / ((k : ℝ) - 1) ≤ (min (a + b) (c + d) : ℝ) := by
  have hdvd : (mdoModulus k : ℤ) ∣ h := mdoModulus_dvd_nat_shift hk hpow hshift.symm
  refine ⟨hdvd, ?_⟩
  have hpow_r : (a : ℝ) ^ k + (b : ℝ) ^ k = (c : ℝ) ^ k + (d : ℝ) ^ k := by exact_mod_cast hpow
  have hcd_r : ((a : ℝ) + (b : ℝ)) + (h : ℝ) = (c : ℝ) + (d : ℝ) := by
    have hcd_z : (a + b : ℤ) + h = (c + d : ℤ) := by omega
    exact_mod_cast hcd_z
  have hS_pos : 0 < (a : ℝ) + (b : ℝ) :=
    (pos_of_nonneg_pow_add_eq (by omega : k ≠ 0) a.cast_nonneg b.cast_nonneg
      c.cast_nonneg d.cast_nonneg hpow_r rfl hcd_r (Int.cast_ne_zero.mpr hh)).1
  have hreal := combined_slice_lower_bound_real hk hS_pos (Int.cast_ne_zero.mpr hh)
    a.cast_nonneg b.cast_nonneg c.cast_nonneg d.cast_nonneg hpow_r rfl hcd_r.symm
  have hle_nat : mdoModulus k ≤ h.natAbs :=
    mdoModulus_le_natAbs_shift_of_ne_zero hk (by exact_mod_cast hpow) hshift.symm hh
  have hle_abs : (mdoModulus k : ℝ) ≤ |(h : ℝ)| := by
    have hcast : ((mdoModulus k : ℕ) : ℝ) ≤ ((h.natAbs : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hmin_eq : min ((a : ℝ) + (b : ℝ)) (((a : ℝ) + (b : ℝ)) + (h : ℝ)) =
      (min (a + b) (c + d) : ℝ) := by
    rw [hcd_r]
  calc
    2 * (mdoModulus k : ℝ) / ((k : ℝ) - 1)
        ≤ 2 * |(h : ℝ)| / ((k : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) hk_sub_pos.le
    _ ≤ min ((a : ℝ) + (b : ℝ)) (((a : ℝ) + (b : ℝ)) + (h : ℝ)) := hreal
    _ = (min (a + b) (c + d) : ℝ) := hmin_eq

/-- At $k = 3$, the combined MDO slice bound $2 M_3 / (3 - 1)$ equals $6$. -/
theorem combined_mdo_bound_three : 2 * (mdoModulus 3 : ℝ) / ((3 : ℝ) - 1) = 6 := by
  rw [mdoModulus_three]; norm_num

/-- At $k = 5$, the combined MDO slice bound $2 M_5 / (5 - 1)$ equals $15$. -/
theorem combined_mdo_bound_five : 2 * (mdoModulus 5 : ℝ) / ((5 : ℝ) - 1) = 15 := by
  rw [mdoModulus_five]; norm_num

/-- At $k = 7$, the combined MDO slice bound $2 M_7 / (7 - 1)$ equals $14$. -/
theorem combined_mdo_bound_seven : 2 * (mdoModulus 7 : ℝ) / ((7 : ℝ) - 1) = 14 := by
  rw [mdoModulus_seven]; norm_num

/-- At $k = 9$, the combined MDO slice bound $2 M_9 / (9 - 1)$ equals $60 / 8$. -/
theorem combined_mdo_bound_nine : 2 * (mdoModulus 9 : ℝ) / ((9 : ℝ) - 1) = 60 / 8 := by
  rw [mdoModulus_nine]; norm_num

/-- At $k = 11$, the combined MDO slice bound $2 M_{11} / (11 - 1)$ equals $132 / 10$. -/
theorem combined_mdo_bound_eleven : 2 * (mdoModulus 11 : ℝ) / ((11 : ℝ) - 1) = 132 / 10 := by
  rw [mdoModulus_eleven]; norm_num

/-- At $k = 13$, the combined MDO slice bound $2 M_{13} / (13 - 1)$ equals $5460 / 12 = 455$. -/
theorem combined_mdo_bound_thirteen : 2 * (mdoModulus 13 : ℝ) / ((13 : ℝ) - 1) = 455 := by
  rw [mdoModulus_thirteen]; norm_num

/-- At $k = 15$, the combined MDO slice bound $2 M_{15} / (15 - 1)$ equals $12 / 14$. -/
theorem combined_mdo_bound_fifteen : 2 * (mdoModulus 15 : ℝ) / ((15 : ℝ) - 1) = 12 / 14 := by
  rw [mdoModulus_fifteen]; norm_num

/-- At $k = 17$, the combined MDO slice bound $2 M_{17} / (17 - 1)$ equals $1020 / 16$. -/
theorem combined_mdo_bound_seventeen : 2 * (mdoModulus 17 : ℝ) / ((17 : ℝ) - 1) = 1020 / 16 := by
  rw [mdoModulus_seventeen]; norm_num

/-- At $k = 19$, the combined MDO slice bound $2 M_{19} / (19 - 1)$ equals $1596 / 18$. -/
theorem combined_mdo_bound_nineteen : 2 * (mdoModulus 19 : ℝ) / ((19 : ℝ) - 1) = 1596 / 18 := by
  rw [mdoModulus_nineteen]; norm_num

/-- Bundled verification of the combined slice-size column $2 M_k / (k - 1)$ for all odd exponents
$k \in \{3, 5, 7, 9, 11, 13, 15, 17, 19\}$. -/
theorem combined_mdo_table_odd :
    2 * (mdoModulus 3 : ℝ) / ((3 : ℝ) - 1) = 6 ∧
      2 * (mdoModulus 5 : ℝ) / ((5 : ℝ) - 1) = 15 ∧
      2 * (mdoModulus 7 : ℝ) / ((7 : ℝ) - 1) = 14 ∧
      2 * (mdoModulus 9 : ℝ) / ((9 : ℝ) - 1) = 60 / 8 ∧
      2 * (mdoModulus 11 : ℝ) / ((11 : ℝ) - 1) = 132 / 10 ∧
      2 * (mdoModulus 13 : ℝ) / ((13 : ℝ) - 1) = 455 ∧
      2 * (mdoModulus 15 : ℝ) / ((15 : ℝ) - 1) = 12 / 14 ∧
      2 * (mdoModulus 17 : ℝ) / ((17 : ℝ) - 1) = 1020 / 16 ∧
      2 * (mdoModulus 19 : ℝ) / ((19 : ℝ) - 1) = 1596 / 18 :=
  ⟨combined_mdo_bound_three, combined_mdo_bound_five, combined_mdo_bound_seven,
    combined_mdo_bound_nine, combined_mdo_bound_eleven, combined_mdo_bound_thirteen,
    combined_mdo_bound_fifteen, combined_mdo_bound_seventeen, combined_mdo_bound_nineteen⟩

/-- Relative strength of the overlap bound versus the combined exclusion-zone bound: for every
integer `k ≥ 2`, `2 / (k - 1) < overlapConst k = 1 / (2 ^ ((k - 1) / k) - 1)`. -/
theorem two_div_sub_one_lt_overlapConst {k : ℕ} (hk : 2 ≤ k) :
    2 / ((k : ℝ) - 1) < overlapConst (k : ℝ) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hk1
  have hk_sub_pos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk1
  have hr_sub_pos : 0 < (2 : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) - 1 :=
    sub_pos.mpr (one_lt_two_rpow_sub_one_div hk1)
  rw [overlapConst_def, div_lt_div_iff₀ hk_sub_pos hr_sub_pos]
  suffices hmain : (4 : ℝ) < ((k : ℝ) + 1) * (2 : ℝ) ^ (1 / (k : ℝ)) by
    have hinv_pos : 0 < (2 : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hprod : (2 : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) * (2 : ℝ) ^ (1 / (k : ℝ)) = 2 := by
      rw [← Real.rpow_add zero_lt_two]
      have hexp : ((k : ℝ) - 1) / (k : ℝ) + 1 / (k : ℝ) = 1 := by field_simp; ring
      rw [hexp, Real.rpow_one]
    have hlt_mul : 2 * (2 : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) * (2 : ℝ) ^ (1 / (k : ℝ)) <
        ((k : ℝ) + 1) * (2 : ℝ) ^ (1 / (k : ℝ)) := by linarith
    have hlt : 2 * (2 : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) < (k : ℝ) + 1 :=
      lt_of_mul_lt_mul_right hlt_mul hinv_pos.le
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk3
  · push_cast
    have hr_nn : 0 ≤ ((2 : ℝ) + 1) * (2 : ℝ) ^ (1 / (2 : ℝ)) := by positivity
    rw [← pow_lt_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ 4) hr_nn (by decide : (2 : ℕ) ≠ 0),
      mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul zero_le_two]
    norm_num
  · have hk4 : (4 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ k + 1)
    have hr_gt1 : 1 < (2 : ℝ) ^ (1 / (k : ℝ)) :=
      Real.one_lt_rpow one_lt_two (one_div_pos.mpr hk0)
    calc
      (4 : ℝ) < 4 * (2 : ℝ) ^ (1 / (k : ℝ)) := by linarith
      _ ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hk4 (zero_lt_one.trans hr_gt1).le

/-- On every non-central slice (`h ≠ 0`) with integer exponent `k ≥ 2`, the global overlap lower
bound `overlapConst k * |h|` strictly exceeds the combined exclusion-zone bound
`2 * |h| / (k - 1)`. -/
theorem two_mul_abs_div_lt_overlapConst_mul_abs {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : h ≠ 0) :
    2 * |h| / ((k : ℝ) - 1) < overlapConst (k : ℝ) * |h| := by
  have habs : 0 < |h| := abs_pos.mpr hh
  calc
    2 * |h| / ((k : ℝ) - 1) = (2 / ((k : ℝ) - 1)) * |h| := by ring
    _ < overlapConst (k : ℝ) * |h| :=
        mul_lt_mul_of_pos_right (two_div_sub_one_lt_overlapConst hk) habs

/-! ### Joint cross-section verifications on classical taxicab witnesses -/

/-- Joint cross-section verification on the Ramanujan–Hardy order-$3$ taxicab witness
`1 ^ 3 + 12 ^ 3 = 9 ^ 3 + 10 ^ 3 = 1729` (`k = 3`, `S = 13`, `h = 6`, `S + h = 19`):
simultaneously witnesses MDO divisibility `M_3 = 6 ∣ 6`, the exclusion-zone inequality
`39 / 2 ≤ 121 / 4`, the combined MDO slice bound `6 ≤ 13`, the strictly stronger global overlap
bound `6 < overlapConst 3 * 6 ≤ 13`, and asymptotic dominance
`3 ≤ 12 * log 2 ≤ dominanceThreshold 13 6`. -/
theorem ramanujanHardy_joint_slice_constraints :
    (1 : ℕ) ^ 3 + 12 ^ 3 = 9 ^ 3 + 10 ^ 3 ∧
      (mdoModulus 3 : ℤ) ∣ ((9 + 10 : ℤ) - (1 + 12 : ℤ)) ∧
      (13 : ℝ) * 6 / (2 * ((3 : ℝ) - 1)) ≤ (|(1 : ℝ) - 12| / 2) ^ 2 ∧
      2 * (mdoModulus 3 : ℝ) / ((3 : ℝ) - 1) ≤ ((min (1 + 12) (9 + 10) : ℕ) : ℝ) ∧
      2 * |(6 : ℝ)| / ((3 : ℝ) - 1) < overlapConst 3 * |(6 : ℝ)| ∧
      overlapConst 3 * |(6 : ℝ)| ≤ min (13 : ℝ) ((13 : ℝ) + 6) ∧
      (3 : ℝ) ≤ (maxQuad 1 12 9 10 : ℝ) * Real.log 2 ∧
      (maxQuad 1 12 9 10 : ℝ) * Real.log 2 ≤ dominanceThreshold 13 6 := by
  have hpow_nat : (1 : ℕ) ^ 3 + 12 ^ 3 = 9 ^ 3 + 10 ^ 3 := by norm_num
  have hpow_real : (1 : ℝ) ^ (3 : ℕ) + (12 : ℝ) ^ (3 : ℕ) =
      (9 : ℝ) ^ (3 : ℕ) + (10 : ℝ) ^ (3 : ℕ) := by norm_num
  have hpow_rpow : (1 : ℝ) ^ (3 : ℝ) + (12 : ℝ) ^ (3 : ℝ) =
      (9 : ℝ) ^ (3 : ℝ) + (10 : ℝ) ^ (3 : ℝ) := by
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    exact hpow_real
  have hexcl := exclusion_zone_pos (k := 3) (by decide) (S := 13) (h := 6)
    (a := 1) (b := 12) (c := 9) (d := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hpow_real (by norm_num) (by norm_num)
  obtain ⟨hdvd, hcomb⟩ := combined_slice_lower_bound_mdo (k := 3) (a := 1) (b := 12)
    (c := 9) (d := 10) (h := 6) (by decide) hpow_nat (by decide) (by decide)
  have hrel := two_mul_abs_div_lt_overlapConst_mul_abs (k := 3) (by decide) (h := 6) (by norm_num)
  have hov := overlapConst_mul_abs_le_min (k := 3) (S := 13) (h := 6) (a := 1) (b := 12)
    (c := 9) (d := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpow_rpow
  obtain ⟨_, hdom1, hdom2⟩ := asymptotic_dominance (a := 1) (b := 12) (c := 9) (d := 10)
    (k := 3) (h := 6) (by decide) (by decide) hpow_nat (by decide)
  have hcomb' : 2 * (mdoModulus 3 : ℝ) / ((3 : ℝ) - 1) ≤ ((min (1 + 12) (9 + 10) : ℕ) : ℝ) := by
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_add]; exact hcomb
  have hdom3 : (maxQuad 1 12 9 10 : ℝ) * Real.log 2 ≤ dominanceThreshold 13 6 := by
    rw [dominanceThreshold_eq_max_natCast (S₁ := 13) (S₂ := 19) (h := 6) (by decide)]
    norm_num at hdom2 ⊢; exact hdom2
  exact ⟨hpow_nat, hdvd, by simpa using hexcl, hcomb', by simpa using hrel, hov, hdom1, hdom3⟩

/-- Joint cross-section verification on Euler's order-$4$ taxicab witness
`59 ^ 4 + 158 ^ 4 = 133 ^ 4 + 134 ^ 4 = 635318657` (`k = 4`, `S = 217`, `h = 50`, `S + h = 267`):
simultaneously witnesses MDO divisibility `M_4 = 2 ∣ 50`, the exclusion-zone inequality
`5425 / 3 ≤ 9801 / 4`, the combined MDO and real slice bounds
`2 * M_4 / 3 ≤ 100 / 3 ≤ 217`, the strictly stronger global overlap bound
`100 / 3 < overlapConst 4 * 50 ≤ 217`, and asymptotic dominance
`4 ≤ 158 * log 2 ≤ dominanceThreshold 217 50`. -/
theorem euler_joint_slice_constraints :
    (59 : ℕ) ^ 4 + 158 ^ 4 = 133 ^ 4 + 134 ^ 4 ∧
      (mdoModulus 4 : ℤ) ∣ ((133 + 134 : ℤ) - (59 + 158 : ℤ)) ∧
      (217 : ℝ) * 50 / (2 * ((4 : ℝ) - 1)) ≤ (|(59 : ℝ) - 158| / 2) ^ 2 ∧
      2 * (mdoModulus 4 : ℝ) / ((4 : ℝ) - 1) ≤ ((min (59 + 158) (133 + 134) : ℕ) : ℝ) ∧
      2 * |(50 : ℝ)| / ((4 : ℝ) - 1) < overlapConst 4 * |(50 : ℝ)| ∧
      overlapConst 4 * |(50 : ℝ)| ≤ min (217 : ℝ) ((217 : ℝ) + 50) ∧
      (4 : ℝ) ≤ (maxQuad 59 158 133 134 : ℝ) * Real.log 2 ∧
      (maxQuad 59 158 133 134 : ℝ) * Real.log 2 ≤ dominanceThreshold 217 50 := by
  have hpow_nat : (59 : ℕ) ^ 4 + 158 ^ 4 = 133 ^ 4 + 134 ^ 4 := by norm_num
  have hpow_real : (59 : ℝ) ^ (4 : ℕ) + (158 : ℝ) ^ (4 : ℕ) =
      (133 : ℝ) ^ (4 : ℕ) + (134 : ℝ) ^ (4 : ℕ) := by norm_num
  have hpow_rpow : (59 : ℝ) ^ (4 : ℝ) + (158 : ℝ) ^ (4 : ℝ) =
      (133 : ℝ) ^ (4 : ℝ) + (134 : ℝ) ^ (4 : ℝ) := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    exact hpow_real
  have hexcl := exclusion_zone_pos (k := 4) (by decide) (S := 217) (h := 50)
    (a := 59) (b := 158) (c := 133) (d := 134)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hpow_real (by norm_num) (by norm_num)
  obtain ⟨hdvd, hcomb⟩ := combined_slice_lower_bound_mdo (k := 4) (a := 59) (b := 158)
    (c := 133) (d := 134) (h := 50) (by decide) hpow_nat (by decide) (by decide)
  have hrel := two_mul_abs_div_lt_overlapConst_mul_abs (k := 4) (by decide) (h := 50) (by norm_num)
  have hov := overlapConst_mul_abs_le_min (k := 4) (S := 217) (h := 50) (a := 59) (b := 158)
    (c := 133) (d := 134) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpow_rpow
  obtain ⟨_, hdom1, hdom2⟩ := asymptotic_dominance (a := 59) (b := 158) (c := 133) (d := 134)
    (k := 4) (h := 50) (by decide) (by decide) hpow_nat (by decide)
  have hcomb' : 2 * (mdoModulus 4 : ℝ) / ((4 : ℝ) - 1) ≤
      ((min (59 + 158) (133 + 134) : ℕ) : ℝ) := by
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_add]; exact hcomb
  have hdom3 : (maxQuad 59 158 133 134 : ℝ) * Real.log 2 ≤ dominanceThreshold 217 50 := by
    rw [dominanceThreshold_eq_max_natCast (S₁ := 217) (S₂ := 267) (h := 50) (by decide)]
    norm_num at hdom2 ⊢; exact hdom2
  exact ⟨hpow_nat, hdvd, by simpa using hexcl, hcomb', by simpa using hrel, hov, hdom1, hdom3⟩

end Papers.arxiv_2512_00551
end
