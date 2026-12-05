module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06619.Decomposition
public import Papers.arxiv_2509_06619.FracOpt

/-!
# Optimal Robust Pricing under Fractional Moments

Connects the general competitive ratio decomposition on `MeasureTheory.Measure ℝ` to the
fractional-moment ambiguity set `P(μ, s, β, x ↦ x ^ q)` (`q > 1`), establishing its non-emptiness
bounds, the explicit piecewise worst-case competitive ratio formula, and the four-candidate
characterization of optimal robust posted prices under standard Lean axioms.

## Main declarations

- `fracAmbiguitySet`, `fracAmbiguitySet_def`, `mem_fracAmbiguitySet_iff`,
  `fracAmbiguitySet_nonempty_iff`: measure-theoretic fractional-moment ambiguity set and its
  non-emptiness characterization `μ ^ q ≤ s ≤ μ * β ^ (q - 1)`.
- `vAlpha_frac_low`, `p_div_alpha_frac_low`, `wBeta_div_wP_add_wBeta_frac_mid`: specialization of
  the general two-point and three-point weight formulas to `φ(x) = x ^ q`.
- `infCompRatio_fracAmbiguitySet`, `infCompRatio_fracAmbiguitySet_low`,
  `infCompRatio_fracAmbiguitySet_mid`, `infCompRatio_fracAmbiguitySet_high`: closed-form
  worst-case competitive ratio over `fracAmbiguitySet μ s β q`.
- `optimal_price_frac_exists`, `optimal_price_frac_mem`, `optimal_price_frac`: full
  measure-theoretic optimal robust pricing characterization on `(0, ∞)` with all four candidate
  characterizing equations.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec:frac` (equations
  `pr_q`, `inner_solution`, `functions_g`, Lemma `lemma:ulm`, Theorem `th:optimal_price_q`) and
  Appendix `appendix_powermoments`.

## Formalization Notes

- In Theorem `th:optimal_price_q` item (iii) of `arXiv:2509.06619`, the source writes `\bar{p}_l`
  instead of `\bar{p}_h` and the equation `(β^q - p^q + β p^(q-1)) / (2β - p) = s / μ` has no
  solution in `(0, τ₂]` when `s / μ ≤ β^(q-1) / 2`. Setting `fracBarHigh μ s β q = 0` in that
  regime preserves `max {\bar{p}_h, \hat{p}_h} = \hat{p}_h`, and `optimal_price_frac` explicitly
  characterizes both regimes.
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set

/-! ### Fractional-Moment Ambiguity Set and Non-Emptiness -/

/-- Ambiguity set `P(μ, s, β, x ↦ x ^ q)` of probability measures supported on `[0, β]` with mean
`μ` and `q`-th fractional moment `E[X ^ q] = s`. -/
noncomputable def fracAmbiguitySet (μ s β q : ℝ) : Set (Measure ℝ) :=
  ambiguitySet μ s β (fun x ↦ x ^ q)

/-- Definitional unfolding lemma for `fracAmbiguitySet`. -/
lemma fracAmbiguitySet_def (μ s β q : ℝ) :
    fracAmbiguitySet μ s β q = ambiguitySet μ s β (fun x ↦ x ^ q) := by rfl

/-- Membership characterization of `fracAmbiguitySet μ s β q`. -/
@[simp]
lemma mem_fracAmbiguitySet_iff {μ s β q : ℝ} {P : Measure ℝ} :
    P ∈ fracAmbiguitySet μ s β q ↔
      IsProbabilityMeasure P ∧ P (Icc 0 β)ᶜ = 0 ∧ Integrable (fun x : ℝ ↦ x ^ q) P ∧
        ∫ x, x ∂P = μ ∧ ∫ x, x ^ q ∂P = s := by
  rw [fracAmbiguitySet_def, mem_ambiguitySet_iff]

private lemma rpow_div_self {x q : ℝ} (hx : 0 < x) : x ^ q / x = x ^ (q - 1) := by
  rw [Real.rpow_sub hx, Real.rpow_one]

private lemma rpow_eq_mul_sub_one {x q : ℝ} (hx : 0 < x) : x ^ q = x * x ^ (q - 1) := by
  rw [mul_comm, ← div_eq_iff hx.ne']
  exact rpow_div_self hx

private lemma rpow_disp_hi {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_hi : s < μ * β ^ (q - 1)) :
    (s - (0 : ℝ) ^ q) / μ < (β ^ q - (0 : ℝ) ^ q) / β := by
  rw [Real.zero_rpow (by linarith : q ≠ 0), sub_zero, sub_zero,
    rpow_div_self (hμ.trans hμβ), div_lt_iff₀ hμ, mul_comm]
  exact hs_hi

/-- Non-emptiness of `fracAmbiguitySet μ s β q` for `q > 1` and `0 < μ ≤ β` holds if and only if
`μ ^ q ≤ s ≤ μ * β ^ (q - 1)`. -/
theorem fracAmbiguitySet_nonempty_iff {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ ≤ β) :
    (fracAmbiguitySet μ s β q).Nonempty ↔ μ ^ q ≤ s ∧ s ≤ μ * β ^ (q - 1) := by
  have hβ : 0 < β := hμ.trans_le hμβ
  rw [fracAmbiguitySet_def,
    ambiguitySet_nonempty_iff_bounds hμ hμβ (strictConvexOn_rpow_Icc hq)
      (continuousOn_rpow_Icc hq),
    Real.zero_rpow (by linarith : q ≠ 0), sub_zero, sub_zero,
    rpow_div_self hβ, div_le_iff₀ hμ, mul_comm (β ^ (q - 1)) μ]

/-! ### Parameter Matching and Closed-Form Worst-Case Competitive Ratio -/

/-- On `[0, τ₁]`, the two-point upper weight `vAlpha` for `φ(x) = x ^ q` equals
`fracG1a μ s q p`. -/
theorem vAlpha_frac_low {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
    (hp : p ∈ Icc 0 (tauOne μ s β (fun x ↦ x ^ q))) :
    vAlpha μ s β (fun x ↦ x ^ q) p = fracG1a μ s q p := by
  rw [vAlpha_def, fracG1a_def, fracAlpha_eq_alphaParam hq hμ hμβ hs_lo hs_hi hp]

/-- On `[0, τ₁]`, the ratio `p / alphaParam` for `φ(x) = x ^ q` equals `fracG1b μ s q p`. -/
theorem p_div_alpha_frac_low {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
    (hp : p ∈ Icc 0 (tauOne μ s β (fun x ↦ x ^ q))) :
    p / alphaParam μ s β (fun x ↦ x ^ q) p = fracG1b μ s q p := by
  rw [fracG1b_def, fracAlpha_eq_alphaParam hq hμ hμβ hs_lo hs_hi hp]

/-- On `[τ₁, τ₂]`, the three-point tail weight ratio `wBeta / (wP + wBeta)` for `φ(x) = x ^ q`
equals `fracG2a μ s β q p`. -/
theorem wBeta_div_wP_add_wBeta_frac_mid {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
    (hp : p ∈ Icc (tauOne μ s β (fun x ↦ x ^ q)) (fracTau2 μ s q)) :
    wBeta μ s β (fun x ↦ x ^ q) p /
        (wP μ s β (fun x ↦ x ^ q) p + wBeta μ s β (fun x ↦ x ^ q) p) =
      fracG2a μ s β q p := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo
    (rpow_disp_hi hq hμ hμβ hs_hi)
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hp0 : 0 < p := hτ₁.1.trans_le hp.1
  have hpβ : p < β := hp.2.trans_lt hτ₂.2
  have hden : threePointDenom β (fun x ↦ x ^ q) p ≠ 0 :=
    (threePointDenom_pos hp0 hpβ (strictConvexOn_rpow_Icc hq)).ne'
  rw [wBeta_def, wP_def, ← add_div, div_div_div_cancel_right₀ hden, fracG2a_def,
    Real.zero_rpow (by linarith : q ≠ 0)]
  congr 1 <;> ring

/-- Closed-form worst-case competitive ratio over `fracAmbiguitySet μ s β q` for every posted
price `p > 0`. -/
theorem infCompRatio_fracAmbiguitySet {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) (hp : 0 < p) :
    infCompRatio (fracAmbiguitySet μ s β q) p = fracCompRatio μ s β q p := by
  have hshi := rpow_disp_hi hq hμ hμβ hs_hi
  by_cases hpβ : p ≤ β
  · rw [fracAmbiguitySet_def,
      infCompRatio_formula hμ hμβ (strictConvexOn_rpow_Icc hq) (differentiableOn_rpow_Icc hq)
        hs_lo hshi ⟨hp, hpβ⟩,
      tauTwo_rpow_eq hq hμ hμβ hs_lo hs_hi, fracCompRatio_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]
    split_ifs with hp₁ hp₂
    · rw [vAlpha_frac_low hq hμ hμβ hs_lo hs_hi ⟨hp.le, hp₁⟩,
        p_div_alpha_frac_low hq hμ hμβ hs_lo hs_hi ⟨hp.le, hp₁⟩]
    · push Not at hp₁
      rw [wBeta_div_wP_add_wBeta_frac_mid hq hμ hμβ hs_lo hs_hi ⟨hp₁.le, hp₂⟩, fracG2b_def]
    · rfl
  · push Not at hpβ
    have hzero : ∀ P ∈ fracAmbiguitySet μ s β q, compRatio p P = 0 := fun P hP ↦ by
      rcases mem_fracAmbiguitySet_iff.mp hP with ⟨_, hsupp, _, _, _⟩
      rw [compRatio_def, rev_eq_zero_of_gt_beta hsupp hpβ, zero_div]
    obtain ⟨P₀, hP₀⟩ := (fracAmbiguitySet_nonempty_iff hq hμ hμβ.le).mpr ⟨hs_lo.le, hs_hi.le⟩
    have himg : (fun P : Measure ℝ ↦ compRatio p P) '' fracAmbiguitySet μ s β q = {0} := by
      ext y
      constructor
      · rintro ⟨P, hP, rfl⟩; exact mem_singleton_iff.mpr (hzero P hP)
      · intro hy; rw [mem_singleton_iff.mp hy]; exact ⟨P₀, hP₀, hzero P₀ hP₀⟩
    have hτ₁ : tauOne μ s β (fun x ↦ x ^ q) < p :=
      ((tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo hshi).2.trans hμβ).trans hpβ
    have hτ₂ : fracTau2 μ s q < p :=
      (fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi).2.trans hpβ
    rw [infCompRatio_def, himg, csInf_singleton, fracCompRatio_def]
    simp [not_le.mpr hp, not_le.mpr hτ₁, not_le.mpr hτ₂]

/-- Low-branch evaluation of `infCompRatio (fracAmbiguitySet μ s β q)` on `(0, τ₁]`. -/
theorem infCompRatio_fracAmbiguitySet_low {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
    (hp : p ∈ Ioc 0 (tauOne μ s β (fun x ↦ x ^ q))) :
    infCompRatio (fracAmbiguitySet μ s β q) p = min (fracG1a μ s q p) (fracG1b μ s q p) := by
  rw [infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hp.1, fracCompRatio_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp.1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h)]

/-- Middle-branch evaluation of `infCompRatio (fracAmbiguitySet μ s β q)` on `[τ₁, τ₂]`, including
both endpoints. -/
theorem infCompRatio_fracAmbiguitySet_mid {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
    (hp : p ∈ Icc (tauOne μ s β (fun x ↦ x ^ q)) (fracTau2 μ s q)) :
    infCompRatio (fracAmbiguitySet μ s β q) p = min (fracG2a μ s β q p) (fracG2b β p) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo
    (rpow_disp_hi hq hμ hμβ hs_hi)
  have hp0 : 0 < p := hτ₁.1.trans_le hp.1
  rw [infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hp0, fracCompRatio_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp0))]
  rcases hp.1.eq_or_lt with hEq | hlt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hEq.ge h), ← hEq,
      fracG1a_tauOne_eq_fracG2a hq hμ hμβ hs_lo hs_hi,
      fracG1b_tauOne_eq_fracG2b hq hμ hμβ hs_lo hs_hi]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h)]

/-- High-branch evaluation of `infCompRatio (fracAmbiguitySet μ s β q)` for `p ≥ τ₂`. -/
theorem infCompRatio_fracAmbiguitySet_high {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) (hp : fracTau2 μ s q ≤ p) :
    infCompRatio (fracAmbiguitySet μ s β q) p = 0 := by
  have hshi := rpow_disp_hi hq hμ hμβ hs_hi
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  by_cases hpβ : p ≤ β
  · rw [fracAmbiguitySet_def]
    refine infCompRatio_eq_high hμ hμβ (strictConvexOn_rpow_Icc hq)
      (differentiableOn_rpow_Icc hq) hs_lo hshi ⟨?_, hpβ⟩
    rwa [tauTwo_rpow_eq hq hμ hμβ hs_lo hs_hi]
  · push Not at hpβ
    have hp0 : 0 < p := (hμ.trans hμβ).trans hpβ
    have hτ₁ : tauOne μ s β (fun x ↦ x ^ q) < p :=
      ((tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo hshi).2.trans hμβ).trans hpβ
    have hτ₂_lt : fracTau2 μ s q < p := hτ₂.2.trans hpβ
    rw [infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hp0, fracCompRatio_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp0)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ₁)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ₂_lt))]

/-! ### Optimal Robust Pricing under Fractional Moments -/

private lemma infCompRatio_frac_nonpos_of_nonpos {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ)
    (hμβ : μ < β) (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) (hp : p ≤ 0) :
    infCompRatio (fracAmbiguitySet μ s β q) p ≤ 0 := by
  rw [infCompRatio_def]
  set S := (fun P : Measure ℝ ↦ compRatio p P) '' fracAmbiguitySet μ s β q
  by_cases hbdd : BddBelow S
  · obtain ⟨P₀, hP₀⟩ := (fracAmbiguitySet_nonempty_iff hq hμ hμβ.le).mpr ⟨hs_lo.le, hs_hi.le⟩
    refine (csInf_le hbdd ⟨P₀, hP₀, rfl⟩).trans ?_
    rcases mem_fracAmbiguitySet_iff.mp hP₀ with ⟨_, hsupp, _, hmean, _⟩
    dsimp only
    rw [compRatio_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (by rw [rev_def]; exact mul_nonpos_of_nonpos_of_nonneg hp measureReal_nonneg)
      (optRev_pos hμ (hμ.trans hμβ) hsupp hmean).le
  · rw [Real.sInf_of_not_bddBelow hbdd]

private lemma fracHighRatio_zero_eq {β q : ℝ} (hq : 1 < q) (hβ : 0 < β) :
    fracHighRatio β q 0 = β ^ (q - 1) / 2 := by
  rw [fracHighRatio_def, Real.zero_rpow (by linarith : q ≠ 0),
    Real.zero_rpow (by linarith : q - 1 ≠ 0), sub_zero, mul_zero, add_zero, sub_zero,
    rpow_eq_mul_sub_one hβ]
  field_simp [hβ.ne']

private lemma s_div_mu_lt_fracHighRatio_tau2 {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) :
    s / μ < fracHighRatio β q (fracTau2 μ s q) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hβ : 0 < β := hμ.trans hμβ
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hs_pos : 0 < s := (Real.rpow_pos_of_pos hμ q).trans hs_lo
  have hpow1 : fracTau2 μ s q ^ (q - 1) = s / μ := by
    rw [fracTau2_def, ← Real.rpow_mul (div_nonneg hs_pos.le hμ.le),
      one_div_mul_cancel hq1.ne', Real.rpow_one]
  have hpowq : fracTau2 μ s q ^ q = fracTau2 μ s q * (s / μ) := by
    rw [rpow_eq_mul_sub_one (hμ.trans hτ₂.1), hpow1]
  have hlt : s / μ < β ^ (q - 1) := (div_lt_iff₀ hμ).mpr (mul_comm μ _ ▸ hs_hi)
  rw [fracHighRatio_def, lt_div_iff₀ (by linarith [hτ₂.2]), hpowq, hpow1, rpow_eq_mul_sub_one hβ]
  nlinarith

/-- Attainment of the global maximum of `infCompRatio (fracAmbiguitySet μ s β q)` on `(0, ∞)`
within the two-element candidate set `{min p̄_l p̂_l, max p̄_h p̂_h}`. -/
theorem optimal_price_frac_exists {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) :
    ∃ p ∈ ({min (fracBarLow μ s q) (fracHatLow μ s q),
        max (fracBarHigh μ s β q) (fracHatHigh μ s q)} : Set ℝ),
      p ∈ Ioi 0 ∧ IsMaxOn (infCompRatio (fracAmbiguitySet μ s β q)) (Ioi 0) p := by
  have hpL_pos : 0 < min (fracBarLow μ s q) (fracHatLow μ s q) :=
    lt_min (fracBarLow_mem_Ioo hq hμ hs_lo).1 (fracHatLow_mem_Ioo hq hμ hs_lo).1
  have hpH_pos : 0 < max (fracBarHigh μ s β q) (fracHatHigh μ s q) :=
    (fracHatHigh_mem_Ioo hq hμ hs_lo).1.trans_le (le_max_right _ _)
  rcases fracCompRatio_exists_max_in_candidates hq hμ hμβ hs_lo hs_hi with hL | hH
  · refine ⟨min (fracBarLow μ s q) (fracHatLow μ s q), Or.inl rfl, hpL_pos, fun r hr ↦ ?_⟩
    change infCompRatio (fracAmbiguitySet μ s β q) r ≤
      infCompRatio (fracAmbiguitySet μ s β q) (min (fracBarLow μ s q) (fracHatLow μ s q))
    rw [infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hr,
      infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hpL_pos]
    exact hL hr
  · refine ⟨max (fracBarHigh μ s β q) (fracHatHigh μ s q), Or.inr rfl, hpH_pos, fun r hr ↦ ?_⟩
    change infCompRatio (fracAmbiguitySet μ s β q) r ≤
      infCompRatio (fracAmbiguitySet μ s β q) (max (fracBarHigh μ s β q) (fracHatHigh μ s q))
    rw [infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hr,
      infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hpH_pos]
    exact hH hr

/-- Every global maximizer of `infCompRatio (fracAmbiguitySet μ s β q)` on `(0, ∞)` equals either
`min (fracBarLow μ s q) (fracHatLow μ s q)` or `max (fracBarHigh μ s β q) (fracHatHigh μ s q)`. -/
theorem optimal_price_frac_mem {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) {p : ℝ}
    (hmax : IsMaxOn (infCompRatio (fracAmbiguitySet μ s β q)) (Ioi 0) p) :
    p = min (fracBarLow μ s q) (fracHatLow μ s q) ∨
      p = max (fracBarHigh μ s β q) (fracHatHigh μ s q) := by
  set τ₁ := tauOne μ s β (fun x ↦ x ^ q)
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo
    (rpow_disp_hi hq hμ hμβ hs_hi)
  have hα := fracAlpha_gt_mu hq hμ hs_lo ⟨hτ₁.1.le, hτ₁.2⟩
  have hτ₁_val : 0 < infCompRatio (fracAmbiguitySet μ s β q) τ₁ := by
    rw [infCompRatio_fracAmbiguitySet_low hq hμ hμβ hs_lo hs_hi ⟨hτ₁.1, le_rfl⟩,
      fracG1a_def, fracG1b_def]
    exact lt_min (div_pos (sub_pos.mpr hτ₁.2) (by linarith [hτ₁.2])) (div_pos hτ₁.1 (hμ.trans hα))
  have hp_pos : 0 < p := lt_of_not_ge fun hle ↦
    not_lt.mpr (infCompRatio_frac_nonpos_of_nonpos hq hμ hμβ hs_lo hs_hi hle)
      (hτ₁_val.trans_le (hmax hτ₁.1))
  refine fracCompRatio_isMaxOn_mem_candidates hq hμ hμβ hs_lo hs_hi hp_pos fun r hr ↦ ?_
  change fracCompRatio μ s β q r ≤ fracCompRatio μ s β q p
  rw [← infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hr,
    ← infCompRatio_fracAmbiguitySet hq hμ hμβ hs_lo hs_hi hp_pos]
  exact hmax hr

/-- Complete characterization of optimal robust posted pricing under fractional-moment ambiguity
(`th:optimal_price_q`): the global maximum of `infCompRatio (fracAmbiguitySet μ s β q)` on
`(0, ∞)` is attained and every maximizer lies in `{min p̄_l p̂_l, max p̄_h p̂_h}`, together with
the exact characterizing equations (i)–(iv) for the four candidate prices (handling both the
interior-intersection regime `β^(q-1) / 2 < s / μ` and the empty-intersection regime
`s / μ ≤ β^(q-1) / 2` in item (iii)). -/
theorem optimal_price_frac {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) :
    (∃ p ∈ ({min (fracBarLow μ s q) (fracHatLow μ s q),
        max (fracBarHigh μ s β q) (fracHatHigh μ s q)} : Set ℝ),
      p ∈ Ioi 0 ∧ IsMaxOn (infCompRatio (fracAmbiguitySet μ s β q)) (Ioi 0) p) ∧
    (∀ p, IsMaxOn (infCompRatio (fracAmbiguitySet μ s β q)) (Ioi 0) p →
      p = min (fracBarLow μ s q) (fracHatLow μ s q) ∨
        p = max (fracBarHigh μ s β q) (fracHatHigh μ s q)) ∧
    (fracBarLow μ s q ∈ Ioo 0 μ ∧
      fracBarLow μ s q = fracAlpha μ s q (fracBarLow μ s q) -
        Real.sqrt (fracAlpha μ s q (fracBarLow μ s q) *
          (fracAlpha μ s q (fracBarLow μ s q) - μ)) ∧
      ∀ x ∈ Ioo 0 μ,
        x = fracAlpha μ s q x - Real.sqrt (fracAlpha μ s q x * (fracAlpha μ s q x - μ)) →
          x = fracBarLow μ s q) ∧
    (fracHatLow μ s q ∈ Ioo 0 μ ∧
      (fracAlpha μ s q (fracHatLow μ s q) ^ q - fracHatLow μ s q ^ q) /
          (fracAlpha μ s q (fracHatLow μ s q) - fracHatLow μ s q) = q * s / μ ∧
      ∀ x ∈ Ioo 0 μ,
        (fracAlpha μ s q x ^ q - x ^ q) / (fracAlpha μ s q x - x) = q * s / μ →
          x = fracHatLow μ s q) ∧
    ((β ^ (q - 1) / 2 < s / μ →
        fracBarHigh μ s β q ∈ Ioo 0 (fracTau2 μ s q) ∧
        (β ^ q - fracBarHigh μ s β q ^ q + β * fracBarHigh μ s β q ^ (q - 1)) /
            (2 * β - fracBarHigh μ s β q) = s / μ ∧
        ∀ x ∈ Ioc 0 (fracTau2 μ s q),
          (β ^ q - x ^ q + β * x ^ (q - 1)) / (2 * β - x) = s / μ →
            x = fracBarHigh μ s β q) ∧
      (s / μ ≤ β ^ (q - 1) / 2 →
        fracBarHigh μ s β q = 0 ∧
        max (fracBarHigh μ s β q) (fracHatHigh μ s q) = fracHatHigh μ s q ∧
        ∀ x ∈ Ioc 0 (fracTau2 μ s q),
          (β ^ q - x ^ q + β * x ^ (q - 1)) / (2 * β - x) ≠ s / μ)) ∧
    (fracHatHigh μ s q = (s / (q * μ)) ^ (1 / (q - 1)) ∧
      fracHatHigh μ s q ∈ Ioo 0 (fracTau2 μ s q)) := by
  have hβ : 0 < β := hμ.trans hμβ
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  refine ⟨optimal_price_frac_exists hq hμ hμβ hs_lo hs_hi,
    fun _ hmax ↦ optimal_price_frac_mem hq hμ hμβ hs_lo hs_hi hmax,
    ⟨fracBarLow_mem_Ioo hq hμ hs_lo, fracBarLow_eq hq hμ hs_lo,
      fun _ hx heq ↦ fracBarLow_unique hq hμ hs_lo hx heq⟩,
    ⟨fracHatLow_mem_Ioo hq hμ hs_lo, fracHatLow_eq hq hμ hs_lo,
      fun _ hx heq ↦ fracHatLow_unique hq hμ hs_lo hx heq⟩,
    ⟨fun hcond ↦ ⟨fracBarHigh_mem_Ioo hq hμ hμβ hs_lo hs_hi hcond, ?_, ?_⟩,
      fun hle ↦ ?_⟩,
    ⟨fracHatHigh_def μ s q, fracHatHigh_mem_Ioo hq hμ hs_lo⟩⟩
  · simpa only [fracHighRatio_def] using fracBarHigh_eq hq hμ hμβ hs_lo hs_hi hcond
  · intro x hx heq
    have hx_lt : x < fracTau2 μ s q := lt_of_le_of_ne hx.2 fun hEq ↦ by
      have hgt := s_div_mu_lt_fracHighRatio_tau2 hq hμ hμβ hs_lo hs_hi
      rw [fracHighRatio_def, ← hEq, heq] at hgt
      exact lt_irrefl _ hgt
    exact fracBarHigh_unique hq hμ hμβ hs_lo hs_hi hcond ⟨hx.1, hx_lt⟩
      (by rwa [fracHighRatio_def])
  · have hbar0 : fracBarHigh μ s β q = 0 := by
      rw [fracBarHigh_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hle))]
    refine ⟨hbar0, ?_, fun x hx heq ↦ ?_⟩
    · rw [hbar0, max_eq_right (fracHatHigh_mem_Ioo hq hμ hs_lo).1.le]
    · have hmono := strictMonoOn_fracHighRatio hq hβ ⟨le_rfl, hβ.le⟩
        ⟨hx.1.le, hx.2.trans hτ₂.2.le⟩ hx.1
      rw [fracHighRatio_zero_eq hq hβ, fracHighRatio_def, heq] at hmono
      linarith

end Papers.arxiv_2509_06619
