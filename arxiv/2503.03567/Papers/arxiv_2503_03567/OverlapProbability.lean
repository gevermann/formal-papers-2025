module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Mathieu, "Visual tests using
   several safe confidence intervals", arXiv:2503.03567, https://arxiv.org/abs/2503.03567.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03567.Defs
public import Papers.arxiv_2503_03567.EProcessCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Separation Probability Under the Null and Type I Error Bounds

This module formalizes the null separation probability bound and Type I error guarantees from
Timothée Mathieu, *Visual tests using several safe confidence intervals* (`arXiv:2503.03567`):

- **Orabona's mediant inequality and weight-ratio bounds (`Section A.1`, Lemma 12.5 in Orabona
  2019)**: `sum_div_sum_le_sup'_div`, `exists_sum_div_sum_le_div`,
  `sum_weight_ratio_le_of_antitone`, and `weightRatio_le_typeIConstant_left` /
  `weightRatio_le_typeIConstant_right`.
- **Null separation probability bound (Lemma 6)**: `prob_intervalLeSub_le`
  and `prob_intervalGeAdd_le` (together with the general index-relation form
  `prob_intervalLeSub_rel_le`), bounding the probability that the sequential confidence intervals
  $C_n(\alpha; X, W)$ and $C_m(\alpha; Y, W)$ are separated by at least $\ell_{n,m}$ under
  $\mathbb{E}_P[X] = \mathbb{E}_Q[Y] = \mu$.
- **Type I error bounds (Theorem 7, and bilateral corollary,
  `Remark 3`)**:
  - `typeI_error_gt_le_of_crossRatio_le`, `typeI_error_lt_le_of_crossRatio_le`, and
    `bilateral_typeI_error_le_of_crossRatio_le` for general predictable weights `W_X, W_Y` on any
    index relation `R` with a.s. cross-stream ratio control;
  - `typeI_error_gt_diag_le`, `typeI_error_lt_diag_le`, and `bilateral_typeI_error_diag_le`
    (with no cross-ratio assumption) for predictable weights `W_X, W_Y` matching a deterministic
    burn-in sequence `w` on `t < t₀` with a.s. antitone tail on equal sample sizes `n = m ≥ t₀`;
  - `typeI_error_gt_le_alpha`, `typeI_error_lt_le_alpha`, and
    `bilateral_typeI_error_le_two_alpha` for arbitrary `n, m ≥ t₀`, arbitrary predictable weights,
    and arbitrary supports.

## Main declarations

- `Papers.arxiv_2503_03567.sum_div_sum_le_sup'_div`: Orabona's mediant inequality.
- `Papers.arxiv_2503_03567.weightRatio_le_typeIConstant_left`: burn-in weight-ratio bound.
- `Papers.arxiv_2503_03567.prob_intervalLeSub_le`,
  `Papers.arxiv_2503_03567.prob_intervalGeAdd_le`: null separation probability bounds.
- `Papers.arxiv_2503_03567.typeI_error_gt_diag_le`,
  `Papers.arxiv_2503_03567.typeI_error_lt_diag_le`,
  `Papers.arxiv_2503_03567.bilateral_typeI_error_diag_le`: directional and bilateral Type I
  error bounds with `C = typeIConstant`.

## Source correspondence

From `article.tex`:
- `\label{lem:elln}` (L270–280 & L611–713): `prob_intervalLeSub_le`, `prob_intervalGeAdd_le`.
- `\label{th:typeIerror}` (L290–297 & L426–450), `Remark 3` (L287):
  `typeI_error_gt_le_of_crossRatio_le`, `typeI_error_gt_diag_le`, `typeI_error_gt_le_alpha`, and
  their `<` and bilateral counterparts.

## Formalization Notes

- In `\label{lem:elln}` (`article.tex` L273–274 vs. L633, L637, L685), splitting at the midpoint
  $\widehat{F} = (u_X + l_Y)/2$ pairs $S_{X,n}^+$ with $S_{Y,m}^-$ and $S_{Y,m}^+$ with
  $S_{X,n}^-$ (with prefactor $\log(1/\alpha)$ rather than $\log(1/\alpha)/2$), and stream
  independence with one-parameter Ville replaces $(1/4)\alpha^{2-\eta}$ by $(1/2)\alpha^{2-\eta}$
  (cf. `two_param_ville_counterexample` in `ErrataCounterexamples.lean`).
- In `\label{th:typeIerror}` (`article.tex` L290–297), propagating $(1/2)\alpha^{2-\eta}$
  replaces $\alpha C_{t_0}/4$ and $1/4$ by $\alpha C_{t_0}/2$ and $1/2$, and requires
  post-burn-in weight decay (`theorem7_nonmonotone_counterexample`) together with cross-stream
  ratio control (automatically satisfied on `n = m ≥ t₀` with common support and burn-in `w`).
-/

public section

open Filter Finset Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_03567

/-! ### Orabona's mediant inequality and weight-ratio bounds -/

section OrabonaMediant

/-- **Orabona's mediant inequality** (Lemma 12.5 in Orabona 2019): for positive denominators
`b i > 0` on a nonempty finset `s`, `(∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ sup'_{i ∈ s} (a i / b i)`. -/
theorem sum_div_sum_le_sup'_div {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ s.sup' hs fun i ↦ a i / b i := by
  set M := s.sup' hs fun i ↦ a i / b i
  have hb_sum : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  rw [div_le_iff₀ hb_sum]
  calc
    ∑ i ∈ s, a i ≤ ∑ i ∈ s, M * b i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hle : a i / b i ≤ M := Finset.le_sup' (f := fun j ↦ a j / b j) hi
      exact (div_le_iff₀ (hb i hi)).mp hle
    _ = M * ∑ i ∈ s, b i := (Finset.mul_sum s b M).symm

/-- Existential form of Orabona's mediant inequality: there exists `i ∈ s` such that
`(∑ j ∈ s, a j) / (∑ j ∈ s, b j) ≤ a i / b i`. -/
theorem exists_sum_div_sum_le_div {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    ∃ i ∈ s, (∑ j ∈ s, a j) / (∑ j ∈ s, b j) ≤ a i / b i := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ a j / b j)
  exact ⟨i, hi, hmax ▸ sum_div_sum_le_sup'_div s hs a b hb⟩

private lemma weight_ratio_single_le_of_le {w₁ w₂ δ : ℝ} (hδ : 0 < δ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₂_lt : w₂ * δ < 1) (hle : w₁ ≤ w₂) :
    (w₁ / (1 - w₁ * δ)) / (w₁ / (1 + w₁ * δ)) ≤ (w₂ / (1 - w₂ * δ)) / (w₂ / (1 + w₂ * δ)) := by
  have hw₁_lt : w₁ * δ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hδ.le) hw₂_lt
  have hd1_pos : 0 < 1 - w₁ * δ := by linarith
  have hd2_pos : 0 < 1 - w₂ * δ := by linarith
  have hp1_pos : 0 < 1 + w₁ * δ := by positivity
  have hp2_pos : 0 < 1 + w₂ * δ := by positivity
  have h1 : (w₁ / (1 - w₁ * δ)) / (w₁ / (1 + w₁ * δ)) = (1 + w₁ * δ) / (1 - w₁ * δ) := by
    field_simp [hw₁.ne', hd1_pos.ne', hp1_pos.ne']
  have h2 : (w₂ / (1 - w₂ * δ)) / (w₂ / (1 + w₂ * δ)) = (1 + w₂ * δ) / (1 - w₂ * δ) := by
    field_simp [hw₂.ne', hd2_pos.ne', hp2_pos.ne']
  rw [h1, h2, div_le_div_iff₀ hd1_pos hd2_pos]
  nlinarith [mul_le_mul_of_nonneg_right hle hδ.le]

/-- Monotonicity bound for the cumulative distortion ratio: if `1 ≤ t₀ ≤ n` and weights are
positive, satisfy `w t * δ < 1`, and satisfy `w t ≤ w s` whenever `s < t₀ ≤ t < n`, then the
ratio of sums over `range n` is bounded by the burn-in ratio over `range t₀`. -/
theorem sum_weight_ratio_le_of_antitone {t₀ n : ℕ} {δ : ℝ} {w : ℕ → ℝ}
    (ht₀ : 1 ≤ t₀) (hn : t₀ ≤ n) (hδ : 0 < δ)
    (hw_pos : ∀ t < n, 0 < w t) (hw_lt : ∀ t < n, w t * δ < 1)
    (hw_anti : ∀ s < t₀, ∀ t, t₀ ≤ t → t < n → w t ≤ w s) :
    (∑ t ∈ range n, w t / (1 - w t * δ)) / (∑ t ∈ range n, w t / (1 + w t * δ)) ≤
      (∑ t ∈ range t₀, w t / (1 - w t * δ)) / (∑ t ∈ range t₀, w t / (1 + w t * δ)) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact le_rfl
  let a : ℕ → ℝ := fun t ↦ w t / (1 - w t * δ)
  let b : ℕ → ℝ := fun t ↦ w t / (1 + w t * δ)
  have hb_pos : ∀ t < n, 0 < b t := fun t ht ↦ by
    dsimp [b]
    exact div_pos (hw_pos t ht) (by have := hw_pos t ht; positivity)
  have hsplit_a : ∑ t ∈ range n, a t = (∑ t ∈ range t₀, a t) + ∑ t ∈ Finset.Ico t₀ n, a t :=
    (Finset.sum_range_add_sum_Ico a hn).symm
  have hsplit_b : ∑ t ∈ range n, b t = (∑ t ∈ range t₀, b t) + ∑ t ∈ Finset.Ico t₀ n, b t :=
    (Finset.sum_range_add_sum_Ico b hn).symm
  change (∑ t ∈ range n, a t) / (∑ t ∈ range n, b t) ≤
    (∑ t ∈ range t₀, a t) / (∑ t ∈ range t₀, b t)
  rw [hsplit_a, hsplit_b]
  set A₁ := ∑ t ∈ range t₀, a t
  set B₁ := ∑ t ∈ range t₀, b t
  set A₂ := ∑ t ∈ Finset.Ico t₀ n, a t
  set B₂ := ∑ t ∈ Finset.Ico t₀ n, b t
  have hne1 : (range t₀).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hne2 : (Finset.Ico t₀ n).Nonempty := Finset.nonempty_Ico.mpr hlt
  have hB₁_pos : 0 < B₁ :=
    Finset.sum_pos (fun t ht ↦ hb_pos t ((Finset.mem_range.mp ht).trans hlt)) hne1
  have hB₂_pos : 0 < B₂ :=
    Finset.sum_pos (fun t ht ↦ hb_pos t (Finset.mem_Ico.mp ht).2) hne2
  obtain ⟨t₁, ht₁, hmed⟩ := exists_sum_div_sum_le_div
    (Finset.Ico t₀ n) hne2 a b (fun t ht ↦ hb_pos t (Finset.mem_Ico.mp ht).2)
  have ht₁_bounds := Finset.mem_Ico.mp ht₁
  have hcross : A₂ * B₁ ≤ A₁ * B₂ := by
    rw [← div_le_div_iff₀ hB₂_pos hB₁_pos, le_div_iff₀ hB₁_pos]
    calc
      (A₂ / B₂) * B₁ = ∑ s ∈ range t₀, (A₂ / B₂) * b s := by
        simp [B₁, Finset.mul_sum]
      _ ≤ ∑ s ∈ range t₀, a s := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_lt : s < t₀ := Finset.mem_range.mp hs
        have hratio_le : a t₁ / b t₁ ≤ a s / b s :=
          weight_ratio_single_le_of_le hδ (hw_pos t₁ ht₁_bounds.2)
            (hw_pos s (hs_lt.trans hlt)) (hw_lt s (hs_lt.trans hlt))
            (hw_anti s hs_lt t₁ ht₁_bounds.1 ht₁_bounds.2)
        have hstep : A₂ / B₂ ≤ a s / b s := hmed.trans hratio_le
        exact (le_div_iff₀ (hb_pos s (hs_lt.trans hlt))).mp hstep
      _ = A₁ := rfl
  rw [div_le_div_iff₀ (by positivity : 0 < B₁ + B₂) hB₁_pos]
  linarith

/-- Left stream weight-ratio bound by `typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀`. -/
theorem weightRatio_le_typeIConstant_left {a_P b_P a_Q b_Q : ℝ} {w_X w_Y : ℕ → ℝ} {t₀ n : ℕ}
    (ht₀ : 1 ≤ t₀) (hn : t₀ ≤ n) (hab_P : a_P < b_P)
    (hwX_pos : ∀ t < n, 0 < w_X t) (hwX_lt : ∀ t < n, w_X t * (b_P - a_P) < 1)
    (hwX_anti : ∀ s < t₀, ∀ t, t₀ ≤ t → t < n → w_X t ≤ w_X s) :
    (∑ t ∈ range n, w_X t / (1 - w_X t * (b_P - a_P))) /
      (∑ t ∈ range n, w_X t / (1 + w_X t * (b_P - a_P))) ≤
      typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀ := by
  exact (sum_weight_ratio_le_of_antitone ht₀ hn (sub_pos.mpr hab_P) hwX_pos hwX_lt hwX_anti).trans
    (le_max_left _ _)

/-- Right stream weight-ratio bound by `typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀`. -/
theorem weightRatio_le_typeIConstant_right {a_P b_P a_Q b_Q : ℝ} {w_X w_Y : ℕ → ℝ} {t₀ m : ℕ}
    (ht₀ : 1 ≤ t₀) (hm : t₀ ≤ m) (hab_Q : a_Q < b_Q)
    (hwY_pos : ∀ t < m, 0 < w_Y t) (hwY_lt : ∀ t < m, w_Y t * (b_Q - a_Q) < 1)
    (hwY_anti : ∀ s < t₀, ∀ t, t₀ ≤ t → t < m → w_Y t ≤ w_Y s) :
    (∑ t ∈ range m, w_Y t / (1 - w_Y t * (b_Q - a_Q))) /
      (∑ t ∈ range m, w_Y t / (1 + w_Y t * (b_Q - a_Q))) ≤
      typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀ := by
  exact (sum_weight_ratio_le_of_antitone ht₀ hm (sub_pos.mpr hab_Q) hwY_pos hwY_lt hwY_anti).trans
    (le_max_right _ _)

/-- Under `1 ≤ t₀`, `a_P < b_P`, and positive weights `w_X t` with `w_X t * (b_P - a_P) < 1` on
`t < t₀`, we have `1 ≤ typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀`. -/
theorem one_le_typeIConstant {a_P b_P a_Q b_Q : ℝ} {w_X w_Y : ℕ → ℝ} {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hab_P : a_P < b_P)
    (hwX_pos : ∀ t < t₀, 0 < w_X t) (hwX_lt : ∀ t < t₀, w_X t * (b_P - a_P) < 1) :
    1 ≤ typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀ := by
  have hδ : 0 < b_P - a_P := sub_pos.mpr hab_P
  have hne : (range t₀).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hden_pos : 0 < ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P)) := by
    refine Finset.sum_pos (fun t ht ↦ ?_) hne
    have ht' := Finset.mem_range.mp ht
    have hw := hwX_pos t ht'
    exact div_pos hw (by positivity)
  have hle : ∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P)) ≤
      ∑ t ∈ range t₀, w_X t / (1 - w_X t * (b_P - a_P)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    have hw := hwX_pos t ht'
    have h1m : 0 < 1 - w_X t * (b_P - a_P) := by linarith [hwX_lt t ht']
    exact div_le_div_of_nonneg_left hw.le h1m (by nlinarith)
  have h1 : 1 ≤ (∑ t ∈ range t₀, w_X t / (1 - w_X t * (b_P - a_P))) /
      (∑ t ∈ range t₀, w_X t / (1 + w_X t * (b_P - a_P))) :=
    (one_le_div hden_pos).mpr hle
  exact h1.trans (le_max_left _ _)

end OrabonaMediant

/-! ### Null separation probability bound (Lemma 6) -/

section SeparationProbability

variable {Ω : Type*}

private lemma pos_factor_of_le_right {w x a b z : ℝ} (hx : x ∈ Icc a b) (hw0 : 0 ≤ w)
    (hw1 : w * (b - a) < 1) (hz : z ≤ b) : 0 < 1 + w * (x - z) := by
  have h1 : w * (z - x) ≤ w * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hw0
  linarith

private lemma neg_factor_of_ge_left {w x a b z : ℝ} (hx : x ∈ Icc a b) (hw0 : 0 ≤ w)
    (hw1 : w * (b - a) < 1) (hz : a ≤ z) : 0 < 1 - w * (x - z) := by
  have h1 : w * (x - z) ≤ w * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hw0
  linarith

private lemma one_div_half_mul_rpow {α p : ℝ} (hα : 0 < α) :
    1 / ((1 / 2 : ℝ) * α ^ p) = 2 * (1 / α) ^ p := by
  rw [one_div, mul_inv, inv_div, one_div, Real.inv_rpow hα.le]
  ring

private lemma measureReal_eq_inter_of_ae {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {s t : Set Ω} (ht : ∀ᵐ ω ∂P, ω ∈ t) :
    P.real s = P.real (s ∩ t) := by
  have htc : P tᶜ = 0 := ae_iff.mp ht
  have hnull : P.real tᶜ = 0 := by rw [measureReal_def, htc, ENNReal.toReal_zero]
  have hsub : s ⊆ (s ∩ t) ∪ tᶜ := fun ω hω ↦ by
    by_cases hωt : ω ∈ t
    · exact Or.inl ⟨hω, hωt⟩
    · exact Or.inr hωt
  refine le_antisymm ?_ (measureReal_mono inter_subset_left)
  calc
    P.real s ≤ P.real ((s ∩ t) ∪ tᶜ) := measureReal_mono hsub
    _ ≤ P.real (s ∩ t) + P.real tᶜ := measureReal_union_le _ _
    _ = P.real (s ∩ t) := by rw [hnull, add_zero]

private lemma log_half_posProd_sub_le {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ b) :
    Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 + W k ω * (X k ω - z₁))) -
      Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 + W k ω * (X k ω - z₂))) ≤
      (z₂ - z₁) * ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
  rcases eq_or_lt_of_le hz₁₂ with rfl | hlt
  · simp
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  let f : ℝ → ℝ := fun z ↦ ∑ k ∈ range n, Real.log (1 + W k ω * (X k ω - z)) - Real.log 2
  have heq : ∀ z ≤ b, Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 + W k ω * (X k ω - z))) = f z := by
    intro z hz
    have hpos : ∀ k ∈ range n, 0 < 1 + W k ω * (X k ω - z) := fun k hk ↦
      pos_factor_of_le_right (hX k hk) (hW_nn k hk) (hW_lt k hk) hz
    dsimp [f]
    rw [one_div, Real.log_mul (by positivity) (prod_pos hpos).ne', Real.log_inv,
      Real.log_prod fun k hk ↦ (hpos k hk).ne']
    ring
  rw [heq z₁ (hz₁₂.trans hz₂), heq z₂ hz₂]
  have hderiv : ∀ z ∈ Iic b,
      HasDerivAt f (- ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - z))) z := by
    intro z hz
    have hterm : ∀ k ∈ range n,
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + W k ω * (X k ω - t)))
          (-(W k ω / (1 + W k ω * (X k ω - z)))) z := by
      intro k hk
      have hpos := pos_factor_of_le_right (hX k hk) (hW_nn k hk) (hW_lt k hk) hz
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + W k ω * (X k ω - t)) (-W k ω) z := by
        have hid : HasDerivAt (fun t : ℝ ↦ X k ω - t) (-1) z := (hasDerivAt_id z).const_sub (X k ω)
        simpa using (hid.const_mul (W k ω)).const_add 1
      convert hlin.log hpos.ne' using 1
      ring
    convert (HasDerivAt.fun_sum hterm).sub_const (Real.log 2) using 1
    simp [sum_neg_distrib]
  have hcont : ContinuousOn f (Icc z₁ z₂) := fun z hz ↦
    (hderiv z (hz.2.trans hz₂)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont
    fun z hz ↦ hderiv z (hz.2.le.trans hz₂)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  have hsum_le : ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - ξ)) ≤
      ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
    refine sum_le_sum fun k hk ↦ ?_
    have h1m : 0 < 1 - W k ω * (b - a) := by linarith [hW_lt k hk]
    have hden : 1 - W k ω * (b - a) ≤ 1 + W k ω * (X k ω - ξ) := by
      have hsub : W k ω * (ξ - X k ω) ≤ W k ω * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [(hX k hk).1, hξ.2.le.trans hz₂]) (hW_nn k hk)
      linarith
    exact div_le_div_of_nonneg_left (hW_nn k hk) h1m hden
  have hdiff_eq : f z₁ - f z₂ =
      (z₂ - z₁) * ∑ k ∈ range n, W k ω / (1 + W k ω * (X k ω - ξ)) := by
    linarith
  rw [hdiff_eq]
  exact mul_le_mul_of_nonneg_left hsum_le (sub_pos.mpr hlt).le

private lemma log_half_negProd_sub_le {X W : ℕ → Ω → ℝ} {a b z₁ z₂ : ℝ} {n : ℕ} {ω : Ω}
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a b) (hW_pos : ∀ k ∈ range n, 0 < W k ω)
    (hW_lt : ∀ k ∈ range n, W k ω * (b - a) < 1) (hz₁ : a ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W k ω * (X k ω - z₂))) -
      Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W k ω * (X k ω - z₁))) ≤
      (z₂ - z₁) * ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
  rcases eq_or_lt_of_le hz₁₂ with rfl | hlt
  · simp
  have hW_nn : ∀ k ∈ range n, 0 ≤ W k ω := fun k hk ↦ (hW_pos k hk).le
  let f : ℝ → ℝ := fun z ↦ ∑ k ∈ range n, Real.log (1 - W k ω * (X k ω - z)) - Real.log 2
  have heq : ∀ z ≥ a, Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W k ω * (X k ω - z))) = f z := by
    intro z hz
    have hpos : ∀ k ∈ range n, 0 < 1 - W k ω * (X k ω - z) := fun k hk ↦
      neg_factor_of_ge_left (hX k hk) (hW_nn k hk) (hW_lt k hk) hz
    dsimp [f]
    rw [one_div, Real.log_mul (by positivity) (prod_pos hpos).ne', Real.log_inv,
      Real.log_prod fun k hk ↦ (hpos k hk).ne']
    ring
  rw [heq z₂ (hz₁.trans hz₁₂), heq z₁ hz₁]
  have hderiv : ∀ z ∈ Ici a,
      HasDerivAt f (∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - z))) z := by
    intro z hz
    have hterm : ∀ k ∈ range n,
        HasDerivAt (fun t : ℝ ↦ Real.log (1 - W k ω * (X k ω - t)))
          (W k ω / (1 - W k ω * (X k ω - z))) z := by
      intro k hk
      have hpos := neg_factor_of_ge_left (hX k hk) (hW_nn k hk) (hW_lt k hk) hz
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - W k ω * (X k ω - t)) (W k ω) z := by
        have hid : HasDerivAt (fun t : ℝ ↦ X k ω - t) (-1) z := (hasDerivAt_id z).const_sub (X k ω)
        simpa using (hid.const_mul (W k ω)).const_sub 1
      simpa [div_eq_mul_inv] using hlin.log hpos.ne'
    exact (HasDerivAt.fun_sum hterm).sub_const (Real.log 2)
  have hcont : ContinuousOn f (Icc z₁ z₂) := fun z hz ↦
    (hderiv z (hz₁.trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont
    fun z hz ↦ hderiv z (hz₁.trans hz.1.le)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  have hsum_le : ∑ k ∈ range n, W k ω / (1 - W k ω * (X k ω - ξ)) ≤
      ∑ k ∈ range n, W k ω / (1 - W k ω * (b - a)) := by
    refine sum_le_sum fun k hk ↦ ?_
    have h1m : 0 < 1 - W k ω * (b - a) := by linarith [hW_lt k hk]
    have hden : 1 - W k ω * (b - a) ≤ 1 - W k ω * (X k ω - ξ) := by
      have hsub : W k ω * (X k ω - ξ) ≤ W k ω * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [(hX k hk).2, hz₁.trans hξ.1.le]) (hW_nn k hk)
      linarith
    exact div_le_div_of_nonneg_left (hW_nn k hk) h1m hden
  rw [← hslope, mul_comm]
  exact mul_le_mul_of_nonneg_left hsum_le (sub_pos.mpr hlt).le

private lemma obsFiltration_le_comap_stream {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k)) (k : ℕ) :
    obsFiltration X hXm k ≤ MeasurableSpace.comap (fun ω (j : ℕ) ↦ X j ω) inferInstance := by
  cases k with
  | zero =>
    rw [obsFiltration_zero]
    exact bot_le
  | succ m =>
    rw [obsFiltration_succ]
    refine iSup₂_le fun j _ ↦ ?_
    have hcomp : X j = (fun f : ℕ → ℝ ↦ f j) ∘ (fun ω (i : ℕ) ↦ X i ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le

private lemma measurable_bettingWealthProcess_stream {mΩ : MeasurableSpace Ω}
    (X W : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k))
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k)) (μ : ℝ) (n : ℕ) :
    Measurable[MeasurableSpace.comap (fun ω (j : ℕ) ↦ X j ω) inferInstance]
      (bettingWealthProcess X W μ n) := by
  let mX := MeasurableSpace.comap (fun ω (j : ℕ) ↦ X j ω) inferInstance
  have hX_meas : ∀ k, Measurable[mX] (X k) := fun k ↦
    (stronglyMeasurable_obsFiltration_self X hXm k).measurable.mono
      (obsFiltration_le_comap_stream X hXm (k + 1)) le_rfl
  have hW_meas : ∀ k, Measurable[mX] (W k) := fun k ↦
    (hW_pred k).measurable.mono (obsFiltration_le_comap_stream X hXm k) le_rfl
  have heq : bettingWealthProcess X W μ n =
      fun ω ↦ ∏ k ∈ range n, (1 + W k ω * (X k ω - μ)) :=
    funext fun ω ↦ bettingWealthProcess_eq_prod X W μ n ω
  rw [heq]
  refine Finset.measurable_prod _ fun k _ ↦ ?_
  exact measurable_const.add ((hW_meas k).mul ((hX_meas k).sub measurable_const))

private lemma measurableSet_exists_ge_stream {mΩ : MeasurableSpace Ω}
    (X W : ℕ → Ω → ℝ) (hXm : ∀ k, StronglyMeasurable (X k))
    (hW_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W k)) (μ c : ℝ) :
    MeasurableSet[MeasurableSpace.comap (fun ω (j : ℕ) ↦ X j ω) inferInstance]
      {ω | ∃ n ≥ 1, c ≤ bettingWealthProcess X W μ n ω} := by
  let mX : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (j : ℕ) ↦ X j ω) inferInstance
  have hset : {ω | ∃ n ≥ 1, c ≤ bettingWealthProcess X W μ n ω} =
      ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), (bettingWealthProcess X W μ n) ⁻¹' Ici c := by
    ext ω; simp
  rw [hset]
  refine @MeasurableSet.iUnion _ _ mX _ _ fun n ↦
    @MeasurableSet.iUnion _ _ mX _ _ fun _ ↦ ?_
  exact (measurable_bettingWealthProcess_stream X W hXm hW_pred μ n) measurableSet_Ici

private lemma mean_mem_Icc_of_ae_mem {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b μ : ℝ}
    (hX_int : Integrable X P) (hX_mean : ∫ ω, X ω ∂P = μ)
    (hX_bound : ∀ᵐ ω ∂P, X ω ∈ Icc a b) : μ ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · simpa [hX_mean] using integral_mono_ae (integrable_const a) hX_int
      (by filter_upwards [hX_bound] with ω hω using hω.1)
  · simpa [hX_mean] using integral_mono_ae hX_int (integrable_const b)
      (by filter_upwards [hX_bound] with ω hω using hω.2)

private lemma pointwise_intervalLeSub_cases {X W_X Y W_Y : ℕ → Ω → ℝ}
    {a_P b_P a_Q b_Q μ α η η' : ℝ} {R : ℕ → ℕ → Prop} {ℓ : ℕ → ℕ → Ω → ℝ} {ω : Ω}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hη' : 0 < η')
    (hR : ∀ n m, R n m → 1 ≤ n ∧ 1 ≤ m)
    (hμ_P : μ ∈ Icc a_P b_P) (hμ_Q : μ ∈ Icc a_Q b_Q)
    (hX_bound : ∀ k, X k ω ∈ Icc a_P b_P) (hY_bound : ∀ k, Y k ω ∈ Icc a_Q b_Q)
    (hWX_pos : ∀ k, 0 < W_X k ω) (hWX_lt : ∀ k, W_X k ω * (b_P - a_P) < 1)
    (hWY_pos : ∀ k, 0 < W_Y k ω) (hWY_lt : ∀ k, W_Y k ω * (b_Q - a_Q) < 1)
    (hℓ_nn : ∀ n m, R n m → 0 ≤ ℓ n m ω)
    (hℓ_ge : ∀ n m, R n m →
      Real.log (1 / α) *
        max (η' / (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))) -
              η / (∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))))
            (η' / (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))) -
              η / (∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P)))) ≤ ℓ n m ω)
    (hex : ∃ n m, R n m ∧
      intervalLeSub (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)) :
    (∃ n ≥ 1, 1 / ((1 / 2) * α ^ (η' + 1)) ≤ bettingWealthProcess X (-W_X) μ n ω) ∨
    (∃ m ≥ 1, 1 / ((1 / 2) * α ^ (η' + 1)) ≤ bettingWealthProcess Y W_Y μ m ω) ∨
    ((∃ n ≥ 1, 1 / (α / 2) ≤ bettingWealthProcess X (-W_X) μ n ω) ∧
     (∃ m ≥ 1, 1 / ((1 / 2) * α ^ (1 - η)) ≤ bettingWealthProcess Y W_Y μ m ω)) ∨
    ((∃ m ≥ 1, 1 / (α / 2) ≤ bettingWealthProcess Y W_Y μ m ω) ∧
     (∃ n ≥ 1, 1 / ((1 / 2) * α ^ (1 - η)) ≤ bettingWealthProcess X (-W_X) μ n ω)) := by
  obtain ⟨n, m, hRnm, hsep⟩ := hex
  obtain ⟨hn, hm⟩ := hR n m hRnm
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < m := by omega
  have hX_n : ∀ k ∈ range n, X k ω ∈ Icc a_P b_P := fun k _ ↦ hX_bound k
  have hY_m : ∀ k ∈ range m, Y k ω ∈ Icc a_Q b_Q := fun k _ ↦ hY_bound k
  have hWX_pos_n : ∀ k ∈ range n, 0 < W_X k ω := fun k _ ↦ hWX_pos k
  have hWX_lt_n : ∀ k ∈ range n, W_X k ω * (b_P - a_P) < 1 := fun k _ ↦ hWX_lt k
  have hWY_pos_m : ∀ k ∈ range m, 0 < W_Y k ω := fun k _ ↦ hWY_pos k
  have hWY_lt_m : ∀ k ∈ range m, W_Y k ω * (b_Q - a_Q) < 1 := fun k _ ↦ hWY_lt k
  set u_X := ciUpper (eConfInterval X W_X α n ω)
  set l_Y := ciLower (eConfInterval Y W_Y α m ω)
  set μhat_X := crossoverPoint X W_X a_P b_P n ω
  set μhat_Y := crossoverPoint Y W_Y a_Q b_Q m ω
  have hμhatX_le_uX : μhat_X ≤ u_X :=
    crossoverPoint_le_ciUpper_eConfInterval hn_pos hα0 hα1 hX_n hWX_pos_n hWX_lt_n
  have hlY_le_μhatY : l_Y ≤ μhat_Y :=
    ciLower_eConfInterval_le_crossoverPoint hm_pos hα0 hα1 hY_m hWY_pos_m hWY_lt_m
  have huX_val : eVarProcess X W_X u_X n ω = 1 / α :=
    eVarProcess_ciUpper_eq hn_pos hα0 hα1 hX_n hWX_pos_n hWX_lt_n
  have hlY_val : eVarProcess Y W_Y l_Y m ω = 1 / α :=
    eVarProcess_ciLower_eq hm_pos hα0 hα1 hY_m hWY_pos_m hWY_lt_m
  have hℓ0 : 0 ≤ ℓ n m ω := hℓ_nn n m hRnm
  rw [intervalLeSub_def] at hsep
  have huX_add_le_lY : u_X + ℓ n m ω ≤ l_Y := by linarith
  have huX_le_lY : u_X ≤ l_Y := by linarith
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  set S_Xp := ∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))
  set S_Xm := ∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P))
  set S_Yp := ∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))
  set S_Ym := ∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))
  have hSXp_pos : 0 < S_Xp := Finset.sum_pos (fun k hk ↦ div_pos (hWX_pos k) (by
    have := hWX_pos k; have := (hX_bound k).1.trans (hX_bound k).2; positivity))
    (Finset.nonempty_range_iff.mpr hn_pos.ne')
  have hSXm_pos : 0 < S_Xm := Finset.sum_pos (fun k hk ↦ div_pos (hWX_pos k) (by
    linarith [hWX_lt k])) (Finset.nonempty_range_iff.mpr hn_pos.ne')
  have hSYp_pos : 0 < S_Yp := Finset.sum_pos (fun k hk ↦ div_pos (hWY_pos k) (by
    have := hWY_pos k; have := (hY_bound k).1.trans (hY_bound k).2; positivity))
    (Finset.nonempty_range_iff.mpr hm_pos.ne')
  have hSYm_pos : 0 < S_Ym := Finset.sum_pos (fun k hk ↦ div_pos (hWY_pos k) (by
    linarith [hWY_lt k])) (Finset.nonempty_range_iff.mpr hm_pos.ne')
  have hℓ_left : Real.log (1 / α) * (η' / S_Xp - η / S_Ym) ≤ ℓ n m ω :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hlog_pos.le).trans (hℓ_ge n m hRnm)
  have hℓ_right : Real.log (1 / α) * (η' / S_Yp - η / S_Xm) ≤ ℓ n m ω :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hlog_pos.le).trans (hℓ_ge n m hRnm)
  set F_hat := (u_X + l_Y) / 2
  set L_X := (Real.log (1 / α) / 2) * (η' / S_Xp + η / S_Ym)
  set L_Y := (Real.log (1 / α) / 2) * (η' / S_Yp + η / S_Xm)
  have hF_sub_uX : ℓ n m ω / 2 ≤ F_hat - u_X := by dsimp [F_hat]; linarith
  have hlY_sub_F : ℓ n m ω / 2 ≤ l_Y - F_hat := by dsimp [F_hat]; linarith
  have hLX_plus : η' * Real.log (1 / α) / S_Xp ≤ L_X + ℓ n m ω / 2 := by
    dsimp [L_X]; linarith [show η' * Real.log (1 / α) / S_Xp =
      (Real.log (1 / α) / 2) * (η' / S_Xp + η / S_Ym) +
      (Real.log (1 / α) * (η' / S_Xp - η / S_Ym)) / 2 by ring]
  have hLX_minus : L_X - ℓ n m ω / 2 ≤ η * Real.log (1 / α) / S_Ym := by
    dsimp [L_X]; linarith [show η * Real.log (1 / α) / S_Ym =
      (Real.log (1 / α) / 2) * (η' / S_Xp + η / S_Ym) -
      (Real.log (1 / α) * (η' / S_Xp - η / S_Ym)) / 2 by ring]
  have hLY_plus : η' * Real.log (1 / α) / S_Yp ≤ L_Y + ℓ n m ω / 2 := by
    dsimp [L_Y]; linarith [show η' * Real.log (1 / α) / S_Yp =
      (Real.log (1 / α) / 2) * (η' / S_Yp + η / S_Xm) +
      (Real.log (1 / α) * (η' / S_Yp - η / S_Xm)) / 2 by ring]
  have hLY_minus : L_Y - ℓ n m ω / 2 ≤ η * Real.log (1 / α) / S_Xm := by
    dsimp [L_Y]; linarith [show η * Real.log (1 / α) / S_Xm =
      (Real.log (1 / α) / 2) * (η' / S_Yp + η / S_Xm) -
      (Real.log (1 / α) * (η' / S_Yp - η / S_Xm)) / 2 by ring]
  have hwealthX_neg : ∀ z, μhat_X ≤ z →
      eVarProcess X W_X z n ω = (1 / 2 : ℝ) * bettingWealthProcess X (-W_X) z n ω := by
    intro z hz
    rw [eVarProcess_eq_neg_of_ge_crossoverPoint hn_pos hX_n hWX_pos_n hWX_lt_n hz,
      bettingWealthProcess_eq_prod]
    congr 1; refine prod_congr rfl fun k _ ↦ ?_; simp [sub_eq_add_neg]
  have hwealthY_pos : ∀ z, z ≤ μhat_Y →
      eVarProcess Y W_Y z m ω = (1 / 2 : ℝ) * bettingWealthProcess Y W_Y z m ω := by
    intro z hz
    rw [eVarProcess_eq_pos_of_le_crossoverPoint hm_pos hY_m hWY_pos_m hWY_lt_m hz,
      bettingWealthProcess_eq_prod]
  by_cases hC2_1 : F_hat + L_X < μ
  · left
    refine ⟨n, hn, ?_⟩
    have hpos_Xp : 0 < η' * Real.log (1 / α) / S_Xp :=
      div_pos (mul_pos hη' hlog_pos) hSXp_pos
    have hdiff : η' * Real.log (1 / α) / S_Xp ≤ μ - u_X := by linarith
    have hmvt := log_eVarProcess_sub_ge_of_ge_crossover hn_pos hX_n hWX_pos_n hWX_lt_n
      hμhatX_le_uX (by linarith) hμ_P.2
    have hprod_ge : η' * Real.log (1 / α) ≤ (μ - u_X) * S_Xp := by
      have h1 := (div_le_iff₀ hSXp_pos).mp hdiff
      linarith
    have hlog_ge : (η' + 1) * Real.log (1 / α) ≤ Real.log (eVarProcess X W_X μ n ω) := by
      rw [huX_val] at hmvt
      linarith [show (η' + 1) * Real.log (1 / α) = η' * Real.log (1 / α) + Real.log (1 / α) by ring]
    have hev_pos : 0 < eVarProcess X W_X μ n ω :=
      (eVarProcess_pos_of_mem_Icc hX_n (fun k _ ↦ (hWX_pos k).le) hWX_lt_n hμ_P).2.2
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log hev_pos, mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr hα0),
      hwealthX_neg μ (by linarith)] at hexp
    rw [one_div_half_mul_rpow hα0]
    linarith
  push Not at hC2_1
  by_cases hC2_2 : μ < F_hat - L_Y
  · right; left
    refine ⟨m, hm, ?_⟩
    have hpos_Yp : 0 < η' * Real.log (1 / α) / S_Yp :=
      div_pos (mul_pos hη' hlog_pos) hSYp_pos
    have hdiff : η' * Real.log (1 / α) / S_Yp ≤ l_Y - μ := by linarith
    have hmvt := log_eVarProcess_sub_ge_of_le_crossover hm_pos hY_m hWY_pos_m hWY_lt_m
      hμ_Q.1 (by linarith) hlY_le_μhatY
    have hprod_ge : η' * Real.log (1 / α) ≤ (l_Y - μ) * S_Yp := by
      have h1 := (div_le_iff₀ hSYp_pos).mp hdiff
      linarith
    have hlog_ge : (η' + 1) * Real.log (1 / α) ≤ Real.log (eVarProcess Y W_Y μ m ω) := by
      rw [hlY_val] at hmvt
      linarith [show (η' + 1) * Real.log (1 / α) = η' * Real.log (1 / α) + Real.log (1 / α) by ring]
    have hev_pos : 0 < eVarProcess Y W_Y μ m ω :=
      (eVarProcess_pos_of_mem_Icc hY_m (fun k _ ↦ (hWY_pos k).le) hWY_lt_m hμ_Q).2.2
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log hev_pos, mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr hα0),
      hwealthY_pos μ (by linarith)] at hexp
    rw [one_div_half_mul_rpow hα0]
    linarith
  push Not at hC2_2
  by_cases hC1_1 : F_hat ≤ μ
  · right; right; left
    refine ⟨⟨n, hn, ?_⟩, ⟨m, hm, ?_⟩⟩
    · have huX_le_μ : u_X ≤ μ := by linarith
      have hev_ge : 1 / α ≤ eVarProcess X W_X μ n ω := by
        rw [← huX_val]
        exact (strictMonoOn_eVarProcess_Ici_crossoverPoint hn_pos hX_n hWX_pos_n
          hWX_lt_n).monotoneOn hμhatX_le_uX (hμhatX_le_uX.trans huX_le_μ) huX_le_μ
      rw [hwealthX_neg μ (hμhatX_le_uX.trans huX_le_μ)] at hev_ge
      have hdiv : 1 / (α / 2) = 2 * (1 / α) := by ring
      linarith
    · have hlY_eq_prod : (1 / 2 : ℝ) * ∏ k ∈ range m, (1 + W_Y k ω * (Y k ω - l_Y)) = 1 / α := by
        rw [← eVarProcess_eq_pos_of_le_crossoverPoint hm_pos hY_m hWY_pos_m hWY_lt_m hlY_le_μhatY]
        exact hlY_val
      have hprod_pos : 0 < (1 / 2 : ℝ) * ∏ k ∈ range m, (1 + W_Y k ω * (Y k ω - μ)) := by
        refine mul_pos (by norm_num) (prod_pos fun k hk ↦ ?_)
        exact pos_factor_of_le_right (hY_bound k) (hWY_pos k).le (hWY_lt k) hμ_Q.2
      have hlog_bound : (1 - η) * Real.log (1 / α) ≤
          Real.log ((1 / 2 : ℝ) * ∏ k ∈ range m, (1 + W_Y k ω * (Y k ω - μ))) := by
        rcases le_or_gt μ l_Y with hμ_le | hlY_lt
        · have hlY_le_b : l_Y ≤ b_Q := hlY_le_μhatY.trans
            (crossoverPoint_mem_Icc hm_pos hY_m (fun k _ ↦ (hWY_pos k).le) hWY_lt_m).2
          have hprod_ge : 1 / α ≤ (1 / 2 : ℝ) * ∏ k ∈ range m, (1 + W_Y k ω * (Y k ω - μ)) := by
            rw [← hlY_eq_prod]
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
              (fun k hk ↦ (pos_factor_of_le_right (hY_bound k) (hWY_pos k).le (hWY_lt k)
                hlY_le_b).le)
              (fun k hk ↦ ?_)) (by norm_num)
            have hmul : W_Y k ω * (Y k ω - l_Y) ≤ W_Y k ω * (Y k ω - μ) :=
              mul_le_mul_of_nonneg_left (by linarith) (hWY_pos k).le
            linarith
          have hlog_ge1 : Real.log (1 / α) ≤
              Real.log ((1 / 2 : ℝ) * ∏ k ∈ range m, (1 + W_Y k ω * (Y k ω - μ))) :=
            Real.log_le_log (one_div_pos.mpr hα0) hprod_ge
          have hη_pos : 0 ≤ η * Real.log (1 / α) := mul_nonneg hη.le hlog_pos.le
          linarith [show (1 - η) * Real.log (1 / α) =
            Real.log (1 / α) - η * Real.log (1 / α) by ring]
        · have hsub := log_half_posProd_sub_le hY_m hWY_pos_m hWY_lt_m hlY_lt.le hμ_Q.2
          rw [hlY_eq_prod] at hsub
          change Real.log (1 / α) -
            Real.log (1 / 2 * ∏ k ∈ range m, (1 + W_Y k ω * (Y k ω - μ))) ≤
            (μ - l_Y) * S_Ym at hsub
          have hdiff : μ - l_Y ≤ η * Real.log (1 / α) / S_Ym := by linarith
          have hprod_le : (μ - l_Y) * S_Ym ≤ η * Real.log (1 / α) := (le_div_iff₀ hSYm_pos).mp hdiff
          linarith [show (1 - η) * Real.log (1 / α) =
            Real.log (1 / α) - η * Real.log (1 / α) by ring]
      have hexp := Real.exp_le_exp.mpr hlog_bound
      rw [Real.exp_log hprod_pos, mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr hα0),
        ← bettingWealthProcess_eq_prod] at hexp
      rw [one_div_half_mul_rpow hα0]
      linarith
  · push Not at hC1_1
    right; right; right
    refine ⟨⟨m, hm, ?_⟩, ⟨n, hn, ?_⟩⟩
    · have hμ_le_lY : μ ≤ l_Y := by linarith
      have hev_ge : 1 / α ≤ eVarProcess Y W_Y μ m ω := by
        rw [← hlY_val]
        exact (strictAntiOn_eVarProcess_Iic_crossoverPoint hm_pos hY_m hWY_pos_m
          hWY_lt_m).antitoneOn (hμ_le_lY.trans hlY_le_μhatY) hlY_le_μhatY hμ_le_lY
      rw [hwealthY_pos μ (hμ_le_lY.trans hlY_le_μhatY)] at hev_ge
      have hdiv : 1 / (α / 2) = 2 * (1 / α) := by ring
      linarith
    · have huX_eq_prod : (1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W_X k ω * (X k ω - u_X)) = 1 / α := by
        rw [← eVarProcess_eq_neg_of_ge_crossoverPoint hn_pos hX_n hWX_pos_n hWX_lt_n hμhatX_le_uX]
        exact huX_val
      have hprod_pos : 0 < (1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W_X k ω * (X k ω - μ)) := by
        refine mul_pos (by norm_num) (prod_pos fun k hk ↦ ?_)
        exact neg_factor_of_ge_left (hX_bound k) (hWX_pos k).le (hWX_lt k) hμ_P.1
      have hlog_bound : (1 - η) * Real.log (1 / α) ≤
          Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W_X k ω * (X k ω - μ))) := by
        rcases le_or_gt u_X μ with huX_le | hμ_lt
        · have ha_le_uX : a_P ≤ u_X :=
            (crossoverPoint_mem_Icc hn_pos hX_n (fun k _ ↦ (hWX_pos k).le) hWX_lt_n).1.trans
              hμhatX_le_uX
          have hprod_ge : 1 / α ≤ (1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W_X k ω * (X k ω - μ)) := by
            rw [← huX_eq_prod]
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
              (fun k hk ↦ (neg_factor_of_ge_left (hX_bound k) (hWX_pos k).le (hWX_lt k)
                ha_le_uX).le)
              (fun k hk ↦ ?_)) (by norm_num)
            have hmul : W_X k ω * (X k ω - μ) ≤ W_X k ω * (X k ω - u_X) :=
              mul_le_mul_of_nonneg_left (by linarith) (hWX_pos k).le
            linarith
          have hlog_ge1 : Real.log (1 / α) ≤
              Real.log ((1 / 2 : ℝ) * ∏ k ∈ range n, (1 - W_X k ω * (X k ω - μ))) :=
            Real.log_le_log (one_div_pos.mpr hα0) hprod_ge
          have hη_pos : 0 ≤ η * Real.log (1 / α) := mul_nonneg hη.le hlog_pos.le
          linarith [show (1 - η) * Real.log (1 / α) =
            Real.log (1 / α) - η * Real.log (1 / α) by ring]
        · have hsub := log_half_negProd_sub_le hX_n hWX_pos_n hWX_lt_n hμ_P.1 hμ_lt.le
          rw [huX_eq_prod] at hsub
          change Real.log (1 / α) -
            Real.log (1 / 2 * ∏ k ∈ range n, (1 - W_X k ω * (X k ω - μ))) ≤
            (u_X - μ) * S_Xm at hsub
          have hdiff : u_X - μ ≤ η * Real.log (1 / α) / S_Xm := by linarith
          have hprod_le : (u_X - μ) * S_Xm ≤ η * Real.log (1 / α) := (le_div_iff₀ hSXm_pos).mp hdiff
          linarith [show (1 - η) * Real.log (1 / α) =
            Real.log (1 / α) - η * Real.log (1 / α) by ring]
      have hexp := Real.exp_le_exp.mpr hlog_bound
      rw [Real.exp_log hprod_pos, mul_comm, Real.exp_mul,
        Real.exp_log (one_div_pos.mpr hα0)] at hexp
      have hprod_eq : ∏ k ∈ range n, (1 - W_X k ω * (X k ω - μ)) =
          bettingWealthProcess X (-W_X) μ n ω := by
        rw [bettingWealthProcess_eq_prod]
        refine prod_congr rfl fun k _ ↦ ?_; simp [sub_eq_add_neg]
      rw [hprod_eq] at hexp
      rw [one_div_half_mul_rpow hα0]
      linarith

/-- General index-relation version of **Lemma 6**: bounds
`P.real {ω | ∃ n m, R n m ∧ intervalLeSub (eConfInterval X W_X α n ω)`
`(eConfInterval Y W_Y α m ω) (ℓ n m ω)}` by `α ^ (η' + 1) + (1 / 2) * α ^ (2 - η)` for any index
relation `R : ℕ → ℕ → Prop` with `R n m → 1 ≤ n ∧ 1 ≤ m`. -/
theorem prob_intervalLeSub_rel_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ α η η' : ℝ}
    {R : ℕ → ℕ → Prop} {ℓ : ℕ → ℕ → Ω → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hη' : 0 < η')
    (hR : ∀ n m, R n m → 1 ≤ n ∧ 1 ≤ m)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hℓ_nn : ∀ n m, R n m → ∀ᵐ ω ∂P, 0 ≤ ℓ n m ω)
    (hℓ_ge : ∀ n m, R n m → ∀ᵐ ω ∂P,
      Real.log (1 / α) *
        max (η' / (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))) -
              η / (∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))))
            (η' / (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))) -
              η / (∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P)))) ≤ ℓ n m ω) :
    P.real {ω | ∃ n m, R n m ∧
      intervalLeSub (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)} ≤
      α ^ (η' + 1) + (1 / 2) * α ^ (2 - η) := by
  have hμ_P : μ ∈ Icc a_P b_P := mean_mem_Icc_of_ae_mem (hX_int 0) (hX_mean 0) (hX_bound 0)
  have hμ_Q : μ ∈ Icc a_Q b_Q := mean_mem_Icc_of_ae_mem (hY_int 0) (hY_mean 0) (hY_bound 0)
  have hWX_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W_X k ω := fun k ↦ by
    filter_upwards [hWX_pos k] with ω hω using hω.le
  have hWY_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W_Y k ω := fun k ↦ by
    filter_upwards [hWY_pos k] with ω hω using hω.le
  obtain ⟨_, hKX_neg⟩ := isTestMartingale_bettingWealthProcess_of_iIndepFun
    hXm hX_indep hX_int hX_mean hX_bound hWX_pred hWX_nn hWX_lt
  obtain ⟨hKY_pos, _⟩ := isTestMartingale_bettingWealthProcess_of_iIndepFun
    hYm hY_indep hY_int hY_mean hY_bound hWY_pred hWY_nn hWY_lt
  let c_tail : ℝ := (1 / 2) * α ^ (η' + 1)
  let c_mid : ℝ := (1 / 2) * α ^ (1 - η)
  have hc_tail_pos : 0 < c_tail := mul_pos (by norm_num) (Real.rpow_pos_of_pos hα0 _)
  have hc_mid_pos : 0 < c_mid := mul_pos (by norm_num) (Real.rpow_pos_of_pos hα0 _)
  let E_X_tail := {ω | ∃ n ≥ 1, 1 / c_tail ≤ bettingWealthProcess X (-W_X) μ n ω}
  let E_Y_tail := {ω | ∃ m ≥ 1, 1 / c_tail ≤ bettingWealthProcess Y W_Y μ m ω}
  let E_X_half := {ω | ∃ n ≥ 1, 1 / (α / 2) ≤ bettingWealthProcess X (-W_X) μ n ω}
  let E_Y_mid := {ω | ∃ m ≥ 1, 1 / c_mid ≤ bettingWealthProcess Y W_Y μ m ω}
  let E_Y_half := {ω | ∃ m ≥ 1, 1 / (α / 2) ≤ bettingWealthProcess Y W_Y μ m ω}
  let E_X_mid := {ω | ∃ n ≥ 1, 1 / c_mid ≤ bettingWealthProcess X (-W_X) μ n ω}
  have hgood_ℓ_nn : ∀ᵐ ω ∂P, ∀ n m, R n m → 0 ≤ ℓ n m ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro m
    by_cases hRnm : R n m
    · filter_upwards [hℓ_nn n m hRnm] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hRnm
  have hgood_ℓ_ge : ∀ᵐ ω ∂P, ∀ n m, R n m →
      Real.log (1 / α) *
        max (η' / (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))) -
              η / (∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))))
            (η' / (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))) -
              η / (∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P)))) ≤ ℓ n m ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro m
    by_cases hRnm : R n m
    · filter_upwards [hℓ_ge n m hRnm] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hRnm
  let Good := {ω |
    (∀ k, X k ω ∈ Icc a_P b_P) ∧ (∀ k, Y k ω ∈ Icc a_Q b_Q) ∧
    (∀ k, 0 < W_X k ω) ∧ (∀ k, W_X k ω * (b_P - a_P) < 1) ∧
    (∀ k, 0 < W_Y k ω) ∧ (∀ k, W_Y k ω * (b_Q - a_Q) < 1) ∧
    (∀ n m, R n m → 0 ≤ ℓ n m ω) ∧
    (∀ n m, R n m →
      Real.log (1 / α) *
        max (η' / (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))) -
              η / (∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))))
            (η' / (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))) -
              η / (∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P)))) ≤ ℓ n m ω)}
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [ae_all_iff.mpr hX_bound, ae_all_iff.mpr hY_bound, ae_all_iff.mpr hWX_pos,
      ae_all_iff.mpr hWX_lt, ae_all_iff.mpr hWY_pos, ae_all_iff.mpr hWY_lt,
      hgood_ℓ_nn, hgood_ℓ_ge] with ω h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  let Target := {ω | ∃ n m, R n m ∧
    intervalLeSub (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)}
  have hTarget_eq : P.real Target = P.real (Target ∩ Good) :=
    measureReal_eq_inter_of_ae hGood_ae
  have hsub : Target ∩ Good ⊆
      (E_X_tail ∪ E_Y_tail) ∪ ((E_X_half ∩ E_Y_mid) ∪ (E_Y_half ∩ E_X_mid)) := by
    rintro ω ⟨hT, hG⟩
    rcases hG with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases pointwise_intervalLeSub_cases hα0 hα1 hη hη' hR hμ_P hμ_Q h1 h2 h3 h4 h5 h6 h7 h8 hT with
      h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hE_X_tail : P.real E_X_tail ≤ c_tail := by
    refine (measureReal_mono (μ := P) (s₂ := {ω | ∃ n : ℕ, 1 / c_tail ≤
      bettingWealthProcess X (-W_X) μ n ω}) ?_).trans
      (hKX_neg.isEProcess.measureReal_exists_one_div_le hc_tail_pos)
    rintro ω ⟨n, _, hn⟩; exact ⟨n, hn⟩
  have hE_Y_tail : P.real E_Y_tail ≤ c_tail := by
    refine (measureReal_mono (μ := P) (s₂ := {ω | ∃ m : ℕ, 1 / c_tail ≤
      bettingWealthProcess Y W_Y μ m ω}) ?_).trans
      (hKY_pos.isEProcess.measureReal_exists_one_div_le hc_tail_pos)
    rintro ω ⟨m, _, hm⟩; exact ⟨m, hm⟩
  have hE_X_half : P.real E_X_half ≤ α / 2 := by
    refine (measureReal_mono (μ := P) (s₂ := {ω | ∃ n : ℕ, 1 / (α / 2) ≤
      bettingWealthProcess X (-W_X) μ n ω}) ?_).trans
      (hKX_neg.isEProcess.measureReal_exists_one_div_le (half_pos hα0))
    rintro ω ⟨n, _, hn⟩; exact ⟨n, hn⟩
  have hE_Y_half : P.real E_Y_half ≤ α / 2 := by
    refine (measureReal_mono (μ := P) (s₂ := {ω | ∃ m : ℕ, 1 / (α / 2) ≤
      bettingWealthProcess Y W_Y μ m ω}) ?_).trans
      (hKY_pos.isEProcess.measureReal_exists_one_div_le (half_pos hα0))
    rintro ω ⟨m, _, hm⟩; exact ⟨m, hm⟩
  have hE_X_mid : P.real E_X_mid ≤ c_mid := by
    refine (measureReal_mono (μ := P) (s₂ := {ω | ∃ n : ℕ, 1 / c_mid ≤
      bettingWealthProcess X (-W_X) μ n ω}) ?_).trans
      (hKX_neg.isEProcess.measureReal_exists_one_div_le hc_mid_pos)
    rintro ω ⟨n, _, hn⟩; exact ⟨n, hn⟩
  have hE_Y_mid : P.real E_Y_mid ≤ c_mid := by
    refine (measureReal_mono (μ := P) (s₂ := {ω | ∃ m : ℕ, 1 / c_mid ≤
      bettingWealthProcess Y W_Y μ m ω}) ?_).trans
      (hKY_pos.isEProcess.measureReal_exists_one_div_le hc_mid_pos)
    rintro ω ⟨m, _, hm⟩; exact ⟨m, hm⟩
  have hind1 : P.real (E_X_half ∩ E_Y_mid) = P.real E_X_half * P.real E_Y_mid := by
    have hm1 := measurableSet_exists_ge_stream X (-W_X) hXm (fun k ↦ (hWX_pred k).neg)
      μ (1 / (α / 2))
    have hm2 := measurableSet_exists_ge_stream Y W_Y hYm hWY_pred μ (1 / c_mid)
    rw [measureReal_def, hXY_indep.meas_inter hm1 hm2, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have hind2 : P.real (E_Y_half ∩ E_X_mid) = P.real E_Y_half * P.real E_X_mid := by
    have hm1 := measurableSet_exists_ge_stream Y W_Y hYm hWY_pred μ (1 / (α / 2))
    have hm2 := measurableSet_exists_ge_stream X (-W_X) hXm (fun k ↦ (hWX_pred k).neg)
      μ (1 / c_mid)
    rw [measureReal_def, hXY_indep.symm.meas_inter hm1 hm2, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have hpow : (α / 2) * c_mid = (1 / 4) * α ^ (2 - η) := by
    dsimp [c_mid]
    calc (α / 2) * ((1 / 2) * α ^ (1 - η))
        = (1 / 4) * (α ^ (1 : ℝ) * α ^ (1 - η)) := by rw [Real.rpow_one]; ring
      _ = (1 / 4) * α ^ (2 - η) := by rw [← Real.rpow_add hα0]; congr 2; ring
  have hprod1 : P.real (E_X_half ∩ E_Y_mid) ≤ (1 / 4) * α ^ (2 - η) := by
    rw [hind1]; linarith [mul_le_mul hE_X_half hE_Y_mid measureReal_nonneg (half_pos hα0).le]
  have hprod2 : P.real (E_Y_half ∩ E_X_mid) ≤ (1 / 4) * α ^ (2 - η) := by
    rw [hind2]; linarith [mul_le_mul hE_Y_half hE_X_mid measureReal_nonneg (half_pos hα0).le]
  have hu1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P)
    (E_X_tail ∪ E_Y_tail) ((E_X_half ∩ E_Y_mid) ∪ (E_Y_half ∩ E_X_mid)))
  have hu2 := add_le_add (measureReal_union_le (μ := P) E_X_tail E_Y_tail)
    (measureReal_union_le (μ := P) (E_X_half ∩ E_Y_mid) (E_Y_half ∩ E_X_mid))
  have hring : (c_tail + c_tail) + ((1 / 4) * α ^ (2 - η) + (1 / 4) * α ^ (2 - η)) =
      α ^ (η' + 1) + (1 / 2) * α ^ (2 - η) := by dsimp [c_tail]; ring
  linarith [hTarget_eq]

/-- **Lemma 6 — lower separation bound**: under `0 < α < 1`, `0 < η`,
`0 < η'`, independent bounded observations `X` in `[a_P, b_P]` and `Y` in `[a_Q, b_Q]` with
common mean `μ`, independent streams `(fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω)`, predictable
positive weights `W_X, W_Y`, and separation threshold `ℓ n m ω ≥ 0` dominating
`Real.log (1 / α) * max (η' / S_X⁺(n) - η / S_Y⁻(m)) (η' / S_Y⁺(m) - η / S_X⁻(n))`, the
probability that `intervalLeSub (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)`
holds for some `n ≥ 1, m ≥ 1` is at most `α ^ (η' + 1) + (1 / 2) * α ^ (2 - η)`. -/
theorem prob_intervalLeSub_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ α η η' : ℝ} {ℓ : ℕ → ℕ → Ω → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hη' : 0 < η')
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hℓ_nn : ∀ n m, 1 ≤ n → 1 ≤ m → ∀ᵐ ω ∂P, 0 ≤ ℓ n m ω)
    (hℓ_ge : ∀ n m, 1 ≤ n → 1 ≤ m → ∀ᵐ ω ∂P,
      Real.log (1 / α) *
        max (η' / (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))) -
              η / (∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))))
            (η' / (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))) -
              η / (∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P)))) ≤ ℓ n m ω) :
    P.real {ω | ∃ n ≥ 1, ∃ m ≥ 1,
      intervalLeSub (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)} ≤
      α ^ (η' + 1) + (1 / 2) * α ^ (2 - η) := by
  have hset : {ω | ∃ n ≥ 1, ∃ m ≥ 1,
      intervalLeSub (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)} =
      {ω | ∃ n m, (1 ≤ n ∧ 1 ≤ m) ∧
        intervalLeSub (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)} := by
    ext ω; simp [and_assoc]
  rw [hset]
  exact prob_intervalLeSub_rel_le hα0 hα1 hη hη' (fun _ _ h ↦ h)
    hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound hXY_indep
    hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt
    (fun n m h ↦ hℓ_nn n m h.1 h.2) (fun n m h ↦ hℓ_ge n m h.1 h.2)

/-- **Lemma 6 — upper separation bound**: symmetric bound for
`intervalGeAdd (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)`. -/
theorem prob_intervalGeAdd_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ α η η' : ℝ} {ℓ : ℕ → ℕ → Ω → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hη' : 0 < η')
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hℓ_nn : ∀ n m, 1 ≤ n → 1 ≤ m → ∀ᵐ ω ∂P, 0 ≤ ℓ n m ω)
    (hℓ_ge : ∀ n m, 1 ≤ n → 1 ≤ m → ∀ᵐ ω ∂P,
      Real.log (1 / α) *
        max (η' / (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))) -
              η / (∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))))
            (η' / (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))) -
              η / (∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P)))) ≤ ℓ n m ω) :
    P.real {ω | ∃ n ≥ 1, ∃ m ≥ 1,
      intervalGeAdd (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)} ≤
      α ^ (η' + 1) + (1 / 2) * α ^ (2 - η) := by
  have hset : {ω | ∃ n ≥ 1, ∃ m ≥ 1,
      intervalGeAdd (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) (ℓ n m ω)} =
      {ω | ∃ m ≥ 1, ∃ n ≥ 1,
        intervalLeSub (eConfInterval Y W_Y α m ω) (eConfInterval X W_X α n ω) (ℓ n m ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, intervalGeAdd_def, intervalLeSub_def, le_sub_iff_add_le]
    exact ⟨fun ⟨n, hn, m, hm, h⟩ ↦ ⟨m, hm, n, hn, h⟩, fun ⟨m, hm, n, hn, h⟩ ↦ ⟨n, hn, m, hm, h⟩⟩
  rw [hset]
  exact prob_intervalLeSub_le hα0 hα1 hη hη'
    hYm hY_indep hY_int hY_mean hY_bound hXm hX_indep hX_int hX_mean hX_bound hXY_indep.symm
    hWY_pred hWY_pos hWY_lt hWX_pred hWX_pos hWX_lt
    (fun m n hm hn ↦ hℓ_nn n m hn hm)
    (fun m n hm hn ↦ by
      filter_upwards [hℓ_ge n m hn hm] with ω hω
      rwa [max_comm])

end SeparationProbability

/-! ### Type I error bounds (Theorem 7, & bilateral corollary) -/

section TypeIError

variable {Ω : Type*}

private lemma opt_rpow_identity {α C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (hαC : α * C < 2) :
    ∃ η η' : ℝ, 0 < η ∧ 0 < η' ∧ η = C * η' ∧
      α ^ (η' + 1) + (1 / 2) * α ^ (2 - η) =
        α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C)) := by
  have hlogα : Real.log α < 0 := Real.log_neg hα0 hα1
  have hu_pos : 0 < α * C / 2 := by positivity
  have hlogu : Real.log (α * C / 2) < 0 := Real.log_neg hu_pos (by linarith)
  have h1C : 0 < 1 + C := by linarith
  let η' : ℝ := Real.log (α * C / 2) / ((1 + C) * Real.log α)
  let η : ℝ := C * η'
  refine ⟨η, η', mul_pos hC (div_pos_of_neg_of_neg hlogu (mul_neg_of_pos_of_neg h1C hlogα)),
    div_pos_of_neg_of_neg hlogu (mul_neg_of_pos_of_neg h1C hlogα), rfl, ?_⟩
  have hα_η' : α ^ η' = (α * C / 2) ^ (1 / (1 + C)) := by
    rw [Real.rpow_def_of_pos hα0, Real.rpow_def_of_pos hu_pos]
    congr 1; dsimp [η']
    have hmul : Real.log α * (Real.log (α * C / 2) / ((1 + C) * Real.log α)) =
        Real.log (α * C / 2) / (1 + C) := by field_simp [hlogα.ne, h1C.ne']
    rw [hmul]; ring
  have hα_neg_η : α ^ (-η) = (2 / (α * C)) ^ (C / (1 + C)) := by
    have hinv : 2 / (α * C) = (α * C / 2)⁻¹ := by field_simp [hα0.ne', hC.ne']
    rw [Real.rpow_def_of_pos hα0, hinv, Real.rpow_def_of_pos (inv_pos.mpr hu_pos), Real.log_inv]
    congr 1; dsimp [η, η']
    have hmul : Real.log α * -(C * (Real.log (α * C / 2) / ((1 + C) * Real.log α))) =
        -(C * Real.log (α * C / 2) / (1 + C)) := by field_simp [hlogα.ne, h1C.ne']
    rw [hmul]; ring
  rw [Real.rpow_add hα0, Real.rpow_one, hα_η', mul_comm,
    sub_eq_add_neg, Real.rpow_add hα0, Real.rpow_two, hα_neg_η, mul_assoc]

private lemma alpha_le_typeI_bound {α C : ℝ} (hα0 : 0 < α) (hC : 0 < C) (hαC : 2 ≤ α * C) :
    α ≤ α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C)) := by
  have hpow1 : 1 ≤ (α * C / 2) ^ (1 / (1 + C)) := Real.one_le_rpow (by linarith) (by positivity)
  have hterm1 : α ≤ α * (α * C / 2) ^ (1 / (1 + C)) := by
    simpa using mul_le_mul_of_nonneg_left hpow1 hα0.le
  have hpow2 := Real.rpow_nonneg (show 0 ≤ 2 / (α * C) by positivity) (C / (1 + C))
  linarith [show 0 ≤ (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C)) by positivity]

private lemma prob_intervalGt_le_alpha_of_indep {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ α : ℝ}
    {R : ℕ → ℕ → Prop} (hα0 : 0 < α) (hα1 : α < 1) (hR : ∀ n m, R n m → 1 ≤ n ∧ 1 ≤ m)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1) :
    P.real {ω | ∃ n m, R n m ∧
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ≤ α := by
  have hWX_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W_X k ω := fun k ↦ by
    filter_upwards [hWX_pos k] with ω hω using hω.le
  have hWY_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W_Y k ω := fun k ↦ by
    filter_upwards [hWY_pos k] with ω hω using hω.le
  obtain ⟨hKX_pos, _⟩ := isTestMartingale_bettingWealthProcess_of_iIndepFun
    hXm hX_indep hX_int hX_mean hX_bound hWX_pred hWX_nn hWX_lt
  obtain ⟨_, hKY_neg⟩ := isTestMartingale_bettingWealthProcess_of_iIndepFun
    hYm hY_indep hY_int hY_mean hY_bound hWY_pred hWY_nn hWY_lt
  let Good := {ω |
    (∀ k, X k ω ∈ Icc a_P b_P) ∧ (∀ k, Y k ω ∈ Icc a_Q b_Q) ∧
    (∀ k, 0 < W_X k ω) ∧ (∀ k, W_X k ω * (b_P - a_P) < 1) ∧
    (∀ k, 0 < W_Y k ω) ∧ (∀ k, W_Y k ω * (b_Q - a_Q) < 1)}
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [ae_all_iff.mpr hX_bound, ae_all_iff.mpr hY_bound, ae_all_iff.mpr hWX_pos,
      ae_all_iff.mpr hWX_lt, ae_all_iff.mpr hWY_pos, ae_all_iff.mpr hWY_lt] with ω h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  let Target := {ω | ∃ n m, R n m ∧
    intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)}
  let E_X := {ω | ∃ n : ℕ, 1 / (α / 2) ≤ bettingWealthProcess X W_X μ n ω}
  let E_Y := {ω | ∃ m : ℕ, 1 / (α / 2) ≤ bettingWealthProcess Y (-W_Y) μ m ω}
  have hsub : Target ∩ Good ⊆ E_X ∪ E_Y := by
    rintro ω ⟨⟨n, m, hRnm, hgt⟩, ⟨h1, h2, h3, h4, h5, h6⟩⟩
    obtain ⟨hn, hm⟩ := hR n m hRnm
    have hn_pos : 0 < n := by omega
    have hm_pos : 0 < m := by omega
    rw [intervalGt_def] at hgt
    set l_X := ciLower (eConfInterval X W_X α n ω)
    set u_Y := ciUpper (eConfInterval Y W_Y α m ω)
    set μhat_X := crossoverPoint X W_X a_P b_P n ω
    set μhat_Y := crossoverPoint Y W_Y a_Q b_Q m ω
    have hlX_le : l_X ≤ μhat_X := ciLower_eConfInterval_le_crossoverPoint hn_pos hα0 hα1
      (fun k _ ↦ h1 k) (fun k _ ↦ h3 k) (fun k _ ↦ h4 k)
    have huY_ge : μhat_Y ≤ u_Y := crossoverPoint_le_ciUpper_eConfInterval hm_pos hα0 hα1
      (fun k _ ↦ h2 k) (fun k _ ↦ h5 k) (fun k _ ↦ h6 k)
    have hlX_val : eVarProcess X W_X l_X n ω = 1 / α := eVarProcess_ciLower_eq hn_pos hα0 hα1
      (fun k _ ↦ h1 k) (fun k _ ↦ h3 k) (fun k _ ↦ h4 k)
    have huY_val : eVarProcess Y W_Y u_Y m ω = 1 / α := eVarProcess_ciUpper_eq hm_pos hα0 hα1
      (fun k _ ↦ h2 k) (fun k _ ↦ h5 k) (fun k _ ↦ h6 k)
    rcases le_or_gt μ l_X with hμ_le | hlX_lt
    · left
      refine ⟨n, ?_⟩
      have hev_ge : 1 / α ≤ eVarProcess X W_X μ n ω := by
        rw [← hlX_val]
        exact (strictAntiOn_eVarProcess_Iic_crossoverPoint hn_pos (fun k _ ↦ h1 k)
          (fun k _ ↦ h3 k) (fun k _ ↦ h4 k)).antitoneOn (hμ_le.trans hlX_le) hlX_le hμ_le
      rw [eVarProcess_eq_pos_of_le_crossoverPoint hn_pos (fun k _ ↦ h1 k)
        (fun k _ ↦ h3 k) (fun k _ ↦ h4 k) (hμ_le.trans hlX_le),
        ← bettingWealthProcess_eq_prod] at hev_ge
      have hdiv : 1 / (α / 2) = 2 * (1 / α) := by ring
      linarith
    · right
      refine ⟨m, ?_⟩
      have huY_le_μ : u_Y ≤ μ := by linarith
      have hev_ge : 1 / α ≤ eVarProcess Y W_Y μ m ω := by
        rw [← huY_val]
        exact (strictMonoOn_eVarProcess_Ici_crossoverPoint hm_pos (fun k _ ↦ h2 k)
          (fun k _ ↦ h5 k) (fun k _ ↦ h6 k)).monotoneOn huY_ge (huY_ge.trans huY_le_μ) huY_le_μ
      rw [eVarProcess_eq_neg_of_ge_crossoverPoint hm_pos (fun k _ ↦ h2 k)
        (fun k _ ↦ h5 k) (fun k _ ↦ h6 k) (huY_ge.trans huY_le_μ)] at hev_ge
      rw [bettingWealthProcess_eq_prod]
      have hprod_eq : ∏ k ∈ range m, (1 + (-W_Y) k ω * (Y k ω - μ)) =
          ∏ k ∈ range m, (1 - W_Y k ω * (Y k ω - μ)) := by
        refine prod_congr rfl fun k _ ↦ ?_; simp [sub_eq_add_neg]
      rw [hprod_eq]
      have hdiv : 1 / (α / 2) = 2 * (1 / α) := by ring
      linarith
  calc
    P.real Target = P.real (Target ∩ Good) := measureReal_eq_inter_of_ae hGood_ae
    _ ≤ P.real (E_X ∪ E_Y) := measureReal_mono hsub
    _ ≤ P.real E_X + P.real E_Y := measureReal_union_le _ _
    _ ≤ α / 2 + α / 2 := add_le_add
      (hKX_pos.isEProcess.measureReal_exists_one_div_le (half_pos hα0))
      (hKY_neg.isEProcess.measureReal_exists_one_div_le (half_pos hα0))
    _ = α := add_halves α

/-- **Theorem 7 — upper directional Type I error bound** over any index
relation `R : ℕ → ℕ → Prop` (`R n m → 1 ≤ n ∧ 1 ≤ m`) with predictable weights `W_X, W_Y` whose
cross-stream distortion ratios are a.s. bounded by `C > 0`. -/
theorem typeI_error_gt_le_of_crossRatio_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X W_X Y W_Y : ℕ → Ω → ℝ}
    {a_P b_P a_Q b_Q μ α C : ℝ} {R : ℕ → ℕ → Prop}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (hR : ∀ n m, R n m → 1 ≤ n ∧ 1 ≤ m)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hcross : ∀ n m, R n m → ∀ᵐ ω ∂P,
      max ((∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))) /
            (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))))
          ((∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P))) /
            (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q)))) ≤ C) :
    P.real {ω | ∃ n m, R n m ∧
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ≤
      α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C)) := by
  by_cases hαC : α * C < 2
  · obtain ⟨η, η', hη, hη', hη_eq, hopt⟩ := opt_rpow_identity hα0 hα1 hC hαC
    have hμ_P := mean_mem_Icc_of_ae_mem (hX_int 0) (hX_mean 0) (hX_bound 0)
    have hμ_Q := mean_mem_Icc_of_ae_mem (hY_int 0) (hY_mean 0) (hY_bound 0)
    have hab_P : a_P ≤ b_P := hμ_P.1.trans hμ_P.2
    have hab_Q : a_Q ≤ b_Q := hμ_Q.1.trans hμ_Q.2
    have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
    have hset : {ω | ∃ n m, R n m ∧
        intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ⊆
        {ω | ∃ m n, R n m ∧
          intervalLeSub (eConfInterval Y W_Y α m ω) (eConfInterval X W_X α n ω) 0} := by
      rintro ω ⟨n, m, hRnm, hgt⟩
      rw [intervalGt_def] at hgt
      refine ⟨m, n, hRnm, ?_⟩
      rw [intervalLeSub_def]; linarith
    have hlem := prob_intervalLeSub_rel_le (P := P)
      (X := Y) (W_X := W_Y) (Y := X) (W_Y := W_X)
      (a_P := a_Q) (b_P := b_Q) (a_Q := a_P) (b_Q := b_P)
      (R := fun m n ↦ R n m) (ℓ := fun _ _ _ ↦ 0)
      hα0 hα1 hη hη' (fun m n h ↦ (hR n m h).symm)
      hYm hY_indep hY_int hY_mean hY_bound hXm hX_indep hX_int hX_mean hX_bound hXY_indep.symm
      hWY_pred hWY_pos hWY_lt hWX_pred hWX_pos hWX_lt
      (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl)
      (fun m n hRnm ↦ by
        filter_upwards [ae_all_iff.mpr hWX_pos, ae_all_iff.mpr hWX_lt,
          ae_all_iff.mpr hWY_pos, ae_all_iff.mpr hWY_lt, hcross n m hRnm] with
          ω hWX0 hWX1 hWY0 hWY1 hcr
        obtain ⟨hn, hm⟩ := hR n m hRnm
        have hSXp_pos : 0 < ∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P)) :=
          Finset.sum_pos (fun k _ ↦ div_pos (hWX0 k) (by have := hWX0 k; positivity))
            (Finset.nonempty_range_iff.mpr (by omega))
        have hSYp_pos : 0 < ∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q)) :=
          Finset.sum_pos (fun k _ ↦ div_pos (hWY0 k) (by have := hWY0 k; positivity))
            (Finset.nonempty_range_iff.mpr (by omega))
        have hSXm_pos : 0 < ∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P)) :=
          Finset.sum_pos (fun k _ ↦ div_pos (hWX0 k) (by linarith [hWX1 k]))
            (Finset.nonempty_range_iff.mpr (by omega))
        have hSYm_pos : 0 < ∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q)) :=
          Finset.sum_pos (fun k _ ↦ div_pos (hWY0 k) (by linarith [hWY1 k]))
            (Finset.nonempty_range_iff.mpr (by omega))
        have hc1 := (le_max_left _ _).trans hcr
        have hc2 := (le_max_right _ _).trans hcr
        have h1 : η' / (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q))) -
            η / (∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P))) ≤ 0 := by
          rw [sub_nonpos, div_le_div_iff₀ hSYp_pos hSXm_pos, hη_eq]
          have hmul := (div_le_iff₀ hSYp_pos).mp hc2
          nlinarith
        have h2 : η' / (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))) -
            η / (∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))) ≤ 0 := by
          rw [sub_nonpos, div_le_div_iff₀ hSXp_pos hSYm_pos, hη_eq]
          have hmul := (div_le_iff₀ hSXp_pos).mp hc1
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos hlog_pos.le (max_le h1 h2))
    exact (measureReal_mono hset).trans (hlem.trans_eq hopt)
  · push Not at hαC
    exact (prob_intervalGt_le_alpha_of_indep hα0 hα1 hR
      hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound
      hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt).trans
      (alpha_le_typeI_bound hα0 hC hαC)

/-- **Theorem 7 — lower directional Type I error bound** over any index
relation `R : ℕ → ℕ → Prop` (`R n m → 1 ≤ n ∧ 1 ≤ m`) with predictable weights `W_X, W_Y` whose
cross-stream distortion ratios are a.s. bounded by `C > 0`. -/
theorem typeI_error_lt_le_of_crossRatio_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X W_X Y W_Y : ℕ → Ω → ℝ}
    {a_P b_P a_Q b_Q μ α C : ℝ} {R : ℕ → ℕ → Prop}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (hR : ∀ n m, R n m → 1 ≤ n ∧ 1 ≤ m)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hcross : ∀ n m, R n m → ∀ᵐ ω ∂P,
      max ((∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))) /
            (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))))
          ((∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P))) /
            (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q)))) ≤ C) :
    P.real {ω | ∃ n m, R n m ∧
      intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ≤
      α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C)) := by
  have hset : {ω | ∃ n m, R n m ∧
      intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} =
      {ω | ∃ m n, R n m ∧
        intervalGt (eConfInterval Y W_Y α m ω) (eConfInterval X W_X α n ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, intervalLt_def, intervalGt_def]
    exact ⟨fun ⟨n, m, hRnm, hlt⟩ ↦ ⟨m, n, hRnm, hlt⟩, fun ⟨m, n, hRnm, hgt⟩ ↦ ⟨n, m, hRnm, hgt⟩⟩
  rw [hset]
  exact typeI_error_gt_le_of_crossRatio_le hα0 hα1 hC
    (fun m n h ↦ (hR n m h).symm)
    hYm hY_indep hY_int hY_mean hY_bound hXm hX_indep hX_int hX_mean hX_bound hXY_indep.symm
    hWY_pred hWY_pos hWY_lt hWX_pred hWX_pos hWX_lt
    (fun m n hRnm ↦ by
      filter_upwards [hcross n m hRnm] with ω hcr
      rwa [max_comm])

private lemma bilateralReject_eConfInterval_imp {X W_X Y W_Y : ℕ → Ω → ℝ}
    {a_P b_P a_Q b_Q α : ℝ} {n m : ℕ} {ω : Ω}
    (hn : 0 < n) (hm : 0 < m) (hα0 : 0 < α) (hα1 : α < 1)
    (hX : ∀ k ∈ range n, X k ω ∈ Icc a_P b_P)
    (hWX_pos : ∀ k ∈ range n, 0 < W_X k ω) (hWX_lt : ∀ k ∈ range n, W_X k ω * (b_P - a_P) < 1)
    (hY : ∀ k ∈ range m, Y k ω ∈ Icc a_Q b_Q)
    (hWY_pos : ∀ k ∈ range m, 0 < W_Y k ω) (hWY_lt : ∀ k ∈ range m, W_Y k ω * (b_Q - a_Q) < 1)
    (hrej : bilateralReject (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)) :
    intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) ∨
      intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω) := by
  have heqX := eConfInterval_eq_Icc_ciLower_ciUpper hn hα0 hα1 hX hWX_pos hWX_lt
  have heqY := eConfInterval_eq_Icc_ciLower_ciUpper hm hα0 hα1 hY hWY_pos hWY_lt
  have hluX := ciLower_eConfInterval_le_ciUpper hn hα0 hα1 hX hWX_pos hWX_lt
  have hluY := ciLower_eConfInterval_le_ciUpper hm hα0 hα1 hY hWY_pos hWY_lt
  rw [bilateralReject_def, intervalOverlap_def, heqX, heqY] at hrej
  rw [intervalGt_def, intervalLt_def]
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨h1, h2⟩
  refine hrej ⟨max (ciLower (eConfInterval X W_X α n ω)) (ciLower (eConfInterval Y W_Y α m ω)), ?_⟩
  exact ⟨⟨le_max_left _ _, max_le hluX h2⟩, ⟨le_max_right _ _, max_le h1 hluY⟩⟩

/-- **Bilateral Type I error bound (`Remark 3`)** over any index relation `R : ℕ → ℕ → Prop`
(`R n m → 1 ≤ n ∧ 1 ≤ m`) with predictable weights `W_X, W_Y` whose cross-stream distortion
ratios are a.s. bounded by `C > 0`. -/
theorem bilateral_typeI_error_le_of_crossRatio_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X W_X Y W_Y : ℕ → Ω → ℝ}
    {a_P b_P a_Q b_Q μ α C : ℝ} {R : ℕ → ℕ → Prop}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C)
    (hR : ∀ n m, R n m → 1 ≤ n ∧ 1 ≤ m)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1)
    (hcross : ∀ n m, R n m → ∀ᵐ ω ∂P,
      max ((∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b_Q - a_Q))) /
            (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b_P - a_P))))
          ((∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b_P - a_P))) /
            (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b_Q - a_Q)))) ≤ C) :
    P.real {ω | ∃ n m, R n m ∧
      bilateralReject (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ≤
      2 * (α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C))) := by
  let Good := {ω |
    (∀ k, X k ω ∈ Icc a_P b_P) ∧ (∀ k, Y k ω ∈ Icc a_Q b_Q) ∧
    (∀ k, 0 < W_X k ω) ∧ (∀ k, W_X k ω * (b_P - a_P) < 1) ∧
    (∀ k, 0 < W_Y k ω) ∧ (∀ k, W_Y k ω * (b_Q - a_Q) < 1)}
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [ae_all_iff.mpr hX_bound, ae_all_iff.mpr hY_bound, ae_all_iff.mpr hWX_pos,
      ae_all_iff.mpr hWX_lt, ae_all_iff.mpr hWY_pos, ae_all_iff.mpr hWY_lt] with ω h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  let Target := {ω | ∃ n m, R n m ∧
    bilateralReject (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)}
  let E_gt := {ω | ∃ n m, R n m ∧
    intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)}
  let E_lt := {ω | ∃ n m, R n m ∧
    intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)}
  have hsub : Target ∩ Good ⊆ E_gt ∪ E_lt := by
    rintro ω ⟨⟨n, m, hRnm, hrej⟩, ⟨h1, h2, h3, h4, h5, h6⟩⟩
    obtain ⟨hn, hm⟩ := hR n m hRnm
    rcases bilateralReject_eConfInterval_imp (by omega) (by omega) hα0 hα1
      (fun k _ ↦ h1 k) (fun k _ ↦ h3 k) (fun k _ ↦ h4 k)
      (fun k _ ↦ h2 k) (fun k _ ↦ h5 k) (fun k _ ↦ h6 k) hrej with hgt | hlt
    · exact Or.inl ⟨n, m, hRnm, hgt⟩
    · exact Or.inr ⟨n, m, hRnm, hlt⟩
  have h1 := typeI_error_gt_le_of_crossRatio_le hα0 hα1 hC hR
    hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound hXY_indep
    hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt hcross
  have h2 := typeI_error_lt_le_of_crossRatio_le hα0 hα1 hC hR
    hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound hXY_indep
    hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt hcross
  have hu := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) E_gt E_lt)
  have hTeq : P.real Target = P.real (Target ∩ Good) := measureReal_eq_inter_of_ae hGood_ae
  linarith

private lemma typeIConstant_pos {a_P b_P a_Q b_Q : ℝ} {w_X w_Y : ℕ → ℝ} {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hab_P : a_P < b_P) (hwX_pos : ∀ k < t₀, 0 < w_X k)
    (hwX_lt : ∀ k < t₀, w_X k * (b_P - a_P) < 1) :
    0 < typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_typeIConstant ht₀ hab_P hwX_pos hwX_lt)

private lemma ae_diag_crossRatio_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W_X W_Y : ℕ → Ω → ℝ} {w : ℕ → ℝ} {a b : ℝ} {t₀ n m : ℕ}
    (ht₀ : 1 ≤ t₀) (hab : a < b)
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω) (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b - a) < 1)
    (hWX_init : ∀ t < t₀, ∀ ω, W_X t ω = w t) (hWY_init : ∀ t < t₀, ∀ ω, W_Y t ω = w t)
    (hW_eq : ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω = W_Y t ω)
    (hWX_tail : ∀ s < t₀, ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω ≤ w s)
    (h : t₀ ≤ n ∧ m = n) :
    ∀ᵐ ω ∂P,
      max ((∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b - a))) /
            (∑ k ∈ range n, W_X k ω / (1 + W_X k ω * (b - a))))
          ((∑ k ∈ range n, W_X k ω / (1 - W_X k ω * (b - a))) /
            (∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b - a)))) ≤
        typeIConstant a b a b w w t₀ := by
  rcases h with ⟨hn, rfl⟩
  have hW_all_eq : ∀ᵐ ω ∂P, ∀ k, W_X k ω = W_Y k ω := by
    rw [ae_all_iff]; intro k
    by_cases hk : k < t₀
    · exact Filter.Eventually.of_forall fun ω ↦ (hWX_init k hk ω).trans (hWY_init k hk ω).symm
    · exact hW_eq k (by omega)
  have hWX_t : ∀ᵐ ω ∂P, ∀ s < t₀, ∀ t ≥ t₀, W_X t ω ≤ w s := by
    rw [ae_all_iff]; intro s
    by_cases hs : s < t₀
    · simp only [hs, forall_true_left]
      rw [ae_all_iff]; intro t
      by_cases ht : t₀ ≤ t
      · simp only [ht, forall_true_left]; exact hWX_tail s hs t ht
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h ht
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hs
  filter_upwards [ae_all_iff.mpr hWX_pos, ae_all_iff.mpr hWX_lt, hW_all_eq, hWX_t] with
    ω hWX0 hWX1 hWeq hWXt
  have hsum_num : ∑ k ∈ range m, W_Y k ω / (1 - W_Y k ω * (b - a)) =
      ∑ k ∈ range m, W_X k ω / (1 - W_X k ω * (b - a)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hWeq k]
  have hsum_den : ∑ k ∈ range m, W_Y k ω / (1 + W_Y k ω * (b - a)) =
      ∑ k ∈ range m, W_X k ω / (1 + W_X k ω * (b - a)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hWeq k]
  rw [hsum_num, hsum_den, max_self]
  have hred := sum_weight_ratio_le_of_antitone (w := fun k ↦ W_X k ω) ht₀ hn (sub_pos.mpr hab)
    (fun k _ ↦ hWX0 k) (fun k _ ↦ hWX1 k)
    (fun s hs t ht _ ↦ (hWXt s hs t ht).trans_eq (hWX_init s hs ω).symm)
  have hinit_num : ∑ k ∈ range t₀, W_X k ω / (1 - W_X k ω * (b - a)) =
      ∑ k ∈ range t₀, w k / (1 - w k * (b - a)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hWX_init k (Finset.mem_range.mp hk) ω]
  have hinit_den : ∑ k ∈ range t₀, W_X k ω / (1 + W_X k ω * (b - a)) =
      ∑ k ∈ range t₀, w k / (1 + w k * (b - a)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hWX_init k (Finset.mem_range.mp hk) ω]
  rw [hinit_num, hinit_den] at hred
  exact hred.trans (le_max_left _ _)

/-- **Theorem 7 — upper directional Type I error bound** for equal
sample sizes `n = m ≥ t₀` on a common support `[a, b]`, for general predictable weights `W_X, W_Y`
matching a deterministic burn-in sequence `w` on `t < t₀`, agreeing a.s. for `t ≥ t₀`, and
satisfying an a.s. antitone tail bound `W_X t ω ≤ w s`. -/
theorem typeI_error_gt_diag_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {w : ℕ → ℝ} {a b μ α : ℝ} {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a b)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b - a) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b - a) < 1)
    (hw_pos : ∀ t < t₀, 0 < w t) (hw_lt : ∀ t < t₀, w t * (b - a) < 1)
    (hWX_init : ∀ t < t₀, ∀ ω, W_X t ω = w t) (hWY_init : ∀ t < t₀, ∀ ω, W_Y t ω = w t)
    (hW_eq : ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω = W_Y t ω)
    (hWX_tail : ∀ s < t₀, ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω ≤ w s) :
    let C := typeIConstant a b a b w w t₀
    P.real {ω | ∃ n ≥ t₀,
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α n ω)} ≤
      α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C)) := by
  intro C
  rw [show {ω | ∃ n ≥ t₀, intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α n ω)} =
    {ω | ∃ n m, (t₀ ≤ n ∧ m = n) ∧
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} by ext ω; simp]
  exact typeI_error_gt_le_of_crossRatio_le hα0 hα1 (typeIConstant_pos ht₀ hab hw_pos hw_lt)
    (fun _ _ h ↦ ⟨ht₀.trans h.1, h.2 ▸ ht₀.trans h.1⟩)
    hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound hXY_indep
    hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt
    (fun _ _ h ↦ ae_diag_crossRatio_le ht₀ hab hWX_pos hWX_lt hWX_init hWY_init hW_eq hWX_tail h)

/-- **Theorem 7 — lower directional Type I error bound** for equal
sample sizes `n = m ≥ t₀` on a common support `[a, b]`, for general predictable weights `W_X, W_Y`
matching a deterministic burn-in sequence `w` on `t < t₀`, agreeing a.s. for `t ≥ t₀`, and
satisfying an a.s. antitone tail bound `W_X t ω ≤ w s`. -/
theorem typeI_error_lt_diag_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {w : ℕ → ℝ} {a b μ α : ℝ} {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a b)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b - a) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b - a) < 1)
    (hw_pos : ∀ t < t₀, 0 < w t) (hw_lt : ∀ t < t₀, w t * (b - a) < 1)
    (hWX_init : ∀ t < t₀, ∀ ω, W_X t ω = w t) (hWY_init : ∀ t < t₀, ∀ ω, W_Y t ω = w t)
    (hW_eq : ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω = W_Y t ω)
    (hWX_tail : ∀ s < t₀, ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω ≤ w s) :
    let C := typeIConstant a b a b w w t₀
    P.real {ω | ∃ n ≥ t₀,
      intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α n ω)} ≤
      α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C)) := by
  intro C
  rw [show {ω | ∃ n ≥ t₀, intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α n ω)} =
    {ω | ∃ n m, (t₀ ≤ n ∧ m = n) ∧
      intervalLt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} by ext ω; simp]
  exact typeI_error_lt_le_of_crossRatio_le hα0 hα1 (typeIConstant_pos ht₀ hab hw_pos hw_lt)
    (fun _ _ h ↦ ⟨ht₀.trans h.1, h.2 ▸ ht₀.trans h.1⟩)
    hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound hXY_indep
    hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt
    (fun _ _ h ↦ ae_diag_crossRatio_le ht₀ hab hWX_pos hWX_lt hWX_init hWY_init hW_eq hWX_tail h)

/-- **Bilateral Type I error bound (`Remark 3`)** for equal sample sizes `n = m ≥ t₀` on a
common support `[a, b]`, for general predictable weights `W_X, W_Y` matching a deterministic
burn-in sequence `w` on `t < t₀`, agreeing a.s. for `t ≥ t₀`, and satisfying an a.s. antitone tail
bound `W_X t ω ≤ w s`. -/
theorem bilateral_typeI_error_diag_le {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X W_X Y W_Y : ℕ → Ω → ℝ} {w : ℕ → ℝ} {a b μ α : ℝ} {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hab : a < b) (hα0 : 0 < α) (hα1 : α < 1)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a b)
    (hXY_indep : (fun ω k ↦ X k ω) ⟂ᵢ[P] (fun ω k ↦ Y k ω))
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b - a) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b - a) < 1)
    (hw_pos : ∀ t < t₀, 0 < w t) (hw_lt : ∀ t < t₀, w t * (b - a) < 1)
    (hWX_init : ∀ t < t₀, ∀ ω, W_X t ω = w t) (hWY_init : ∀ t < t₀, ∀ ω, W_Y t ω = w t)
    (hW_eq : ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω = W_Y t ω)
    (hWX_tail : ∀ s < t₀, ∀ t ≥ t₀, ∀ᵐ ω ∂P, W_X t ω ≤ w s) :
    let C := typeIConstant a b a b w w t₀
    P.real {ω | ∃ n ≥ t₀,
      bilateralReject (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α n ω)} ≤
      2 * (α * (α * C / 2) ^ (1 / (1 + C)) + (1 / 2) * α ^ 2 * (2 / (α * C)) ^ (C / (1 + C))) := by
  intro C
  rw [show {ω | ∃ n ≥ t₀, bilateralReject (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α n ω)} =
    {ω | ∃ n m, (t₀ ≤ n ∧ m = n) ∧
      bilateralReject (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} by ext ω; simp]
  exact bilateral_typeI_error_le_of_crossRatio_le hα0 hα1 (typeIConstant_pos ht₀ hab hw_pos hw_lt)
    (fun _ _ h ↦ ⟨ht₀.trans h.1, h.2 ▸ ht₀.trans h.1⟩)
    hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound hXY_indep
    hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt
    (fun _ _ h ↦ ae_diag_crossRatio_le ht₀ hab hWX_pos hWX_lt hWX_init hWY_init hW_eq hWX_tail h)

/-- Unconditional upper directional Type I error bound `≤ α` for arbitrary `n, m ≥ t₀` (`1 ≤ t₀`),
arbitrary predictable weights `W_X, W_Y`, and arbitrary supports `[a_P, b_P], [a_Q, b_Q]`. -/
theorem typeI_error_gt_le_alpha {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X W_X Y W_Y : ℕ → Ω → ℝ} {a_P b_P a_Q b_Q μ α : ℝ} {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hXm : ∀ k, StronglyMeasurable (X k)) (hX_indep : iIndepFun X P)
    (hX_int : ∀ k, Integrable (X k) P) (hX_mean : ∀ k, ∫ ω, X k ω ∂P = μ)
    (hX_bound : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a_P b_P)
    (hYm : ∀ k, StronglyMeasurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_int : ∀ k, Integrable (Y k) P) (hY_mean : ∀ k, ∫ ω, Y k ω ∂P = μ)
    (hY_bound : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ Icc a_Q b_Q)
    (hWX_pred : ∀ k, StronglyMeasurable[obsFiltration X hXm k] (W_X k))
    (hWX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_X k ω)
    (hWX_lt : ∀ k, ∀ᵐ ω ∂P, W_X k ω * (b_P - a_P) < 1)
    (hWY_pred : ∀ k, StronglyMeasurable[obsFiltration Y hYm k] (W_Y k))
    (hWY_pos : ∀ k, ∀ᵐ ω ∂P, 0 < W_Y k ω)
    (hWY_lt : ∀ k, ∀ᵐ ω ∂P, W_Y k ω * (b_Q - a_Q) < 1) :
    P.real {ω | ∃ n ≥ t₀, ∃ m ≥ t₀,
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} ≤ α := by
  rw [show {ω | ∃ n ≥ t₀, ∃ m ≥ t₀,
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} =
    {ω | ∃ n m, (t₀ ≤ n ∧ t₀ ≤ m) ∧
      intervalGt (eConfInterval X W_X α n ω) (eConfInterval Y W_Y α m ω)} by
    ext ω; simp [and_assoc]]
  exact prob_intervalGt_le_alpha_of_indep hα0 hα1 (fun _ _ h ↦ ⟨ht₀.trans h.1, ht₀.trans h.2⟩)
    hXm hX_indep hX_int hX_mean hX_bound hYm hY_indep hY_int hY_mean hY_bound
    hWX_pred hWX_pos hWX_lt hWY_pred hWY_pos hWY_lt

end TypeIError

end Papers.arxiv_2503_03567
