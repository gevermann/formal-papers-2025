module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.HajlaszSpaces

/-!
# Median Oscillation Bounds and Cutoff Localization in `\dot{M}^{s,p}(X)`

This module develops quantitative two-set $\theta$-median oscillation inequalities, local $L^p$
oscillation estimates around medians on measurable sets, local $L^p$ integrability on open balls,
and Lipschitz plateau-cutoff localization from $\dot{M}^{s,p}(X)$ into $M^{s,p}(X)$, in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».plateauCutoff`, `Papers.«arxiv-2506.05037».plateauCutoff_def`:
  piecewise-linear radial plateau cutoff equal to `1` on `ball O R` and `0` outside
  `ball O (2 * R)`.
* `Papers.«arxiv-2506.05037».exists_subset_abs_qmedian_sub_qmedian_le`,
  `Papers.«arxiv-2506.05037».qmedian_sub_qmedian_rpow_le`:
  two-set quantitative $\theta$-median oscillation estimate via fractional $s$-gradients.
* `Papers.«arxiv-2506.05037».setLIntegral_sub_median_rpow_le`:
  local $L^p$ oscillation bound around the median on bounded measurable sets.
* `Papers.«arxiv-2506.05037».setLIntegral_rpow_ball_lt_top_of_memDotHajlasz`,
  `Papers.«arxiv-2506.05037».cutoff_memHajlasz_of_memDotHajlasz`:
  local $L^p$-integrability on balls and localization of $\dot{M}^{s,p}(X)$ functions to
  $M^{s,p}(X)$.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 4 part 2 (preliminary
  localization steps for `thm:quasicont repesent`).
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open MeasureTheory Set Filter ENNReal
open scoped NNReal Topology

noncomputable section

section MedianOscillation

variable {X : Type*} [MeasurableSpace X]

private lemma two_rpow_lt_top_loc (x : ℝ) : (2 : ℝ≥0∞) ^ x < ⊤ := by
  rcases le_or_gt 0 x with hx | hx
  · exact ENNReal.rpow_lt_top_of_nonneg hx ofNat_ne_top
  · exact (ENNReal.rpow_le_one_of_one_le_of_neg one_le_two hx).trans_lt one_lt_top

private lemma abs_max_zero_sub_le_loc (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  simpa only [max_comm (0 : ℝ)] using abs_max_sub_max_le_abs a b 0

private lemma abs_min_one_sub_le_loc (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  have h : ∀ x y : ℝ, min 1 x - min 1 y ≤ |x - y| := fun x y ↦ by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy <;>
      simp [hx, hy] <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  exact abs_le.mpr ⟨by linarith [h b a, abs_sub_comm a b], h a b⟩

/-- Radial plateau cutoff `x ↦ max 0 (min 1 (2 - dist x O / R))`, equal to `1` on `ball O R` and
`0` outside `ball O (2 * R)`. -/
def plateauCutoff {Y : Type*} [PseudoMetricSpace Y] (O : Y) (R : ℝ) (x : Y) : ℝ :=
  max 0 (min 1 (2 - dist x O / R))

lemma plateauCutoff_def {Y : Type*} [PseudoMetricSpace Y] (O : Y) (R : ℝ) (x : Y) :
    plateauCutoff O R x = max 0 (min 1 (2 - dist x O / R)) := rfl

lemma plateauCutoff_bnd {Y : Type*} [PseudoMetricSpace Y] (O : Y) (R : ℝ) (x : Y) :
    0 ≤ plateauCutoff O R x ∧ plateauCutoff O R x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma plateauCutoff_eq_one {Y : Type*} [PseudoMetricSpace Y] {O x : Y} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ Metric.ball O R) : plateauCutoff O R x = 1 := by
  dsimp [plateauCutoff]
  have hlt : dist x O / R < 1 := (div_lt_one hR).mpr hx
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma plateauCutoff_eq_zero {Y : Type*} [PseudoMetricSpace Y] {O x : Y} {R : ℝ}
    (hR : 0 < R) (hx : x ∉ Metric.ball O (2 * R)) : plateauCutoff O R x = 0 := by
  rw [Metric.mem_ball, not_lt] at hx
  dsimp [plateauCutoff]; rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith [(le_div_iff₀ hR).mpr hx])

lemma abs_plateauCutoff_sub_le {Y : Type*} [PseudoMetricSpace Y] (O : Y) {R : ℝ}
    (hR : 0 < R) (x y : Y) : |plateauCutoff O R x - plateauCutoff O R y| ≤ dist x y / R := by
  refine ((abs_max_zero_sub_le_loc _ _).trans (abs_min_one_sub_le_loc _ _)).trans ?_
  rw [show (2 - dist x O / R) - (2 - dist y O / R) = (dist y O - dist x O) / R by ring,
    abs_div, abs_of_pos hR, abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le x y O) hR.le

lemma continuous_plateauCutoff {Y : Type*} [PseudoMetricSpace Y] (O : Y) (R : ℝ) :
    Continuous (plateauCutoff O R) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_id.dist continuous_const).div_const R)))

private lemma laverage_const_mul_const_add {μ : Measure X} {E : Set X}
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c a : ℝ≥0∞) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ⨍⁻ y in E, c * (a + f y) ∂μ = c * (a + ⨍⁻ y in E, f y ∂μ) := by
  have hm : Measurable (fun y ↦ a + f y) := measurable_const.add hf
  rw [setLAverage_eq, lintegral_const_mul _ hm, lintegral_add_left measurable_const,
    setLIntegral_const, ENNReal.div_eq_inv_mul, mul_left_comm (μ E)⁻¹ c _, mul_add (μ E)⁻¹ _ _,
    mul_comm (μ E)⁻¹ (a * μ E), mul_assoc a (μ E) (μ E)⁻¹,
    ENNReal.mul_inv_cancel hE_pos.ne' hE_top.ne, mul_one, ← ENNReal.div_eq_inv_mul,
    ← setLAverage_eq, mul_add]

private lemma laverage_const_mul_add_const {μ : Measure X} {E : Set X}
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c a : ℝ≥0∞) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ⨍⁻ y in E, c * (f y + a) ∂μ = c * (⨍⁻ y in E, f y ∂μ + a) := by
  simp_rw [add_comm (f _) a]
  rw [laverage_const_mul_const_add hE_pos hE_top c a hf, add_comm a]

private lemma ofReal_abs_sub_le_abs_sub_pair' {m₁ m₂ : ℝ} {x y : EReal}
    (hm : m₁ ≤ m₂) (hxm : x ≤ (m₁ : EReal)) (hmy : (m₂ : EReal) ≤ y) :
    ENNReal.ofReal |m₁ - m₂| ≤ (x - y).abs := by
  cases x with
  | bot => simp
  | top => exact absurd hxm (not_le_of_gt (EReal.coe_lt_top m₁))
  | coe rx =>
    cases y with
    | bot => exact absurd hmy (not_le_of_gt (EReal.bot_lt_coe m₂))
    | top => simp
    | coe ry =>
      rw [← EReal.coe_sub, EReal.abs_def]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrx : rx ≤ m₁ := EReal.coe_le_coe_iff.mp hxm
      have hry : m₂ ≤ ry := EReal.coe_le_coe_iff.mp hmy
      rw [abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
      refine (sub_le_sub hry hrx).trans ?_
      rw [← neg_sub]
      exact neg_le_abs (rx - ry)

/-- For `0 < θ ≤ 1 / 2` and measurable sets `E, F` of positive finite measure, there exist
measurable subsets `E_tilde ⊆ E` and `F_tilde ⊆ F` of measure at least `θ * μ E` and `θ * μ F` on
which `|qmedian θ μ u E - qmedian θ μ u F| ≤ |(u x - u y)|`. -/
theorem exists_subset_abs_qmedian_sub_qmedian_le {θ : ℝ} {μ : Measure X} {u : X → EReal}
    {E F : Set X} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) (hu : InL0 μ u)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    (hF_pos : 0 < μ F) (hF_top : μ F < ⊤) :
    ∃ E_tilde ⊆ E, ∃ F_tilde ⊆ F, MeasurableSet E_tilde ∧ MeasurableSet F_tilde ∧
      ENNReal.ofReal θ * μ E ≤ μ E_tilde ∧ ENNReal.ofReal θ * μ F ≤ μ F_tilde ∧
      ∀ x ∈ E_tilde, ∀ y ∈ F_tilde,
        ENNReal.ofReal |qmedian θ μ u E - qmedian θ μ u F| ≤ (u x - u y).abs := by
  have hθ1 : θ < 1 := hθ.trans_lt (by norm_num)
  have hθ_le : ENNReal.ofReal θ ≤ ENNReal.ofReal (1 - θ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  by_cases hm : qmedian θ μ u E ≤ qmedian θ μ u F
  · refine ⟨qmedianSublevel θ E u μ, qmedianSublevel_subset θ E u μ,
      qmedianSuperlevel θ F u μ, qmedianSuperlevel_subset θ F u μ,
      measurableSet_qmedianSublevel hE hu.measurable,
      measurableSet_qmedianSuperlevel hF hu.measurable,
      le_trans (mul_le_mul_left hθ_le _) (measure_qmedianSublevel_ge hθ0 hθ1 hu hE hE_pos hE_top),
      measure_qmedianSuperlevel_ge hθ1 hu hF hF_pos hF_top,
      fun x hx y hy ↦ ofReal_abs_sub_le_abs_sub_pair' hm hx.2 hy.2⟩
  · have hm' : qmedian θ μ u F ≤ qmedian θ μ u E := (not_le.mp hm).le
    refine ⟨qmedianSuperlevel θ E u μ, qmedianSuperlevel_subset θ E u μ,
      qmedianSublevel θ F u μ, qmedianSublevel_subset θ F u μ,
      measurableSet_qmedianSuperlevel hE hu.measurable,
      measurableSet_qmedianSublevel hF hu.measurable,
      measure_qmedianSuperlevel_ge hθ1 hu hE hE_pos hE_top,
      le_trans (mul_le_mul_left hθ_le _) (measure_qmedianSublevel_ge hθ0 hθ1 hu hF hF_pos hF_top),
      fun x hx y hy ↦ ?_⟩
    rw [abs_sub_comm, abs_sub_comm_ereal]
    exact ofReal_abs_sub_le_abs_sub_pair' hm' hy.2 hx.2

/-- Quantitative two-set `θ`-median difference bound via a fractional `s`-gradient `g` (`0 < q`,
`0 ≤ s`, `0 < θ ≤ 1 / 2`) when pairwise distances between `E` and `F` are bounded by `D`. -/
theorem qmedian_sub_qmedian_rpow_le [MetricSpace X] {θ s q : ℝ} {μ : Measure X} {u : X → EReal}
    {g : X → ℝ≥0∞} {E F : Set X} {D : ℝ≥0∞}
    (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) (hs : 0 ≤ s) (hq : 0 < q) (hg : IsSGradient s μ u g)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    (hF_pos : 0 < μ F) (hF_top : μ F < ⊤) (hD : ∀ x ∈ E, ∀ y ∈ F, edist x y ≤ D) :
    ENNReal.ofReal |qmedian θ μ u E - qmedian θ μ u F| ^ q ≤
      2 ^ q * (ENNReal.ofReal θ)⁻¹ * D ^ (s * q) *
        (⨍⁻ x in E, g x ^ q ∂μ + ⨍⁻ y in F, g y ^ q ∂μ) := by
  obtain ⟨E_t, hE_sub, F_t, hF_sub, hEm, hFm, hμE, hμF, hpt_m⟩ :=
    exists_subset_abs_qmedian_sub_qmedian_le hθ0 hθ hg.inL0 hE hF hE_pos hE_top hF_pos hF_top
  rcases hg with ⟨_, hg_meas, N, hN, hgrad⟩
  let N_m : Set X := toMeasurable μ N
  have hNm_zero : μ N_m = 0 := by rw [measure_toMeasurable, hN]
  have hθ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal θ := ENNReal.ofReal_pos.mpr hθ0
  let E_g : Set X := E_t \ N_m
  let F_g : Set X := F_t \ N_m
  have hEg_eq : μ E_g = μ E_t := measure_sdiff_null hNm_zero
  have hFg_eq : μ F_g = μ F_t := measure_sdiff_null hNm_zero
  have hEg_pos : 0 < μ E_g := hEg_eq.symm ▸ (ENNReal.mul_pos hθ_pos.ne' hE_pos.ne').trans_le hμE
  have hFg_pos : 0 < μ F_g := hFg_eq.symm ▸ (ENNReal.mul_pos hθ_pos.ne' hF_pos.ne').trans_le hμF
  have hEg_top : μ E_g < ⊤ := hEg_eq.symm ▸ (measure_mono hE_sub).trans_lt hE_top
  have hFg_top : μ F_g < ⊤ := hFg_eq.symm ▸ (measure_mono hF_sub).trans_lt hF_top
  set C : ℝ≥0∞ := ENNReal.ofReal |qmedian θ μ u E - qmedian θ μ u F| ^ q
  have hpair : ∀ x ∈ E_g, ∀ y ∈ F_g, C ≤ 2 ^ q * D ^ (s * q) * (g x ^ q + g y ^ q) := by
    intro x hx y hy
    obtain ⟨hxb, hxt, hyb, hyt, hdiff⟩ :=
      hgrad (fun h ↦ hx.2 (subset_toMeasurable μ N h)) (fun h ↦ hy.2 (subset_toMeasurable μ N h))
    have h1 : ENNReal.ofReal |qmedian θ μ u E - qmedian θ μ u F| ≤ D ^ s * (g x + g y) := by
      refine (hpt_m x hx.1 y hy.1).trans ?_
      rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_toReal hyt hyb, ← EReal.coe_sub, EReal.abs_def]
      refine hdiff.trans ?_
      gcongr
      rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hs, ← edist_dist]
      exact ENNReal.rpow_le_rpow (hD x (hE_sub hx.1) y (hF_sub hy.1)) hs
    refine (ENNReal.rpow_le_rpow h1 hq.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul]
    calc D ^ (s * q) * (g x + g y) ^ q
        ≤ D ^ (s * q) * (2 ^ q * (g x ^ q + g y ^ q)) :=
          mul_le_mul_right (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq.le) _
      _ = 2 ^ q * D ^ (s * q) * (g x ^ q + g y ^ q) := by ring
  have havg_y : ∀ x ∈ E_g, C ≤ 2 ^ q * D ^ (s * q) * (g x ^ q + ⨍⁻ y in F_g, g y ^ q ∂μ) := by
    intro x hx
    have hm := laverage_mono_ae (μ := μ.restrict F_g)
      ((ae_restrict_iff' (hFm.diff (measurableSet_toMeasurable μ N))).mpr
        (ae_of_all _ (hpair x hx)))
    rwa [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hFg_pos.ne' hFg_top.ne,
      laverage_const_mul_const_add hFg_pos hFg_top _ _ (hg_meas.pow_const q)] at hm
  have havg_x : C ≤ 2 ^ q * D ^ (s * q) *
      (⨍⁻ x in E_g, g x ^ q ∂μ + ⨍⁻ y in F_g, g y ^ q ∂μ) := by
    have hm := laverage_mono_ae (μ := μ.restrict E_g)
      ((ae_restrict_iff' (hEm.diff (measurableSet_toMeasurable μ N))).mpr (ae_of_all _ havg_y))
    rwa [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hEg_pos.ne' hEg_top.ne,
      laverage_const_mul_add_const hEg_pos hEg_top _ _ (hg_meas.pow_const q)] at hm
  have hsub_avg : ∀ {A A_t : Set X}, A_t ⊆ A → ENNReal.ofReal θ * μ A ≤ μ (A_t \ N_m) →
      ⨍⁻ z in A_t \ N_m, g z ^ q ∂μ ≤ (ENNReal.ofReal θ)⁻¹ * ⨍⁻ z in A, g z ^ q ∂μ := by
    intro A A_t hsub hμA
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    calc (μ (A_t \ N_m))⁻¹ * ∫⁻ z in A_t \ N_m, g z ^ q ∂μ
        ≤ (ENNReal.ofReal θ * μ A)⁻¹ * ∫⁻ z in A, g z ^ q ∂μ :=
          mul_le_mul' (ENNReal.inv_le_inv.mpr hμA) (lintegral_mono_set (sdiff_subset.trans hsub))
      _ = (ENNReal.ofReal θ)⁻¹ * ((μ A)⁻¹ * ∫⁻ z in A, g z ^ q ∂μ) := by
          rw [ENNReal.mul_inv (.inl hθ_pos.ne') (.inl ENNReal.ofReal_ne_top), mul_assoc]
  refine havg_x.trans ((mul_le_mul_right (add_le_add (hsub_avg hE_sub (hEg_eq.symm ▸ hμE))
    (hsub_avg hF_sub (hFg_eq.symm ▸ hμF))) _).trans_eq ?_)
  rw [← mul_add]; ring

/-- Local `L^p` oscillation bound around the median on any bounded measurable set `E` of positive
finite measure (`0 ≤ s`, `0 < p`). -/
theorem setLIntegral_sub_median_rpow_le [MetricSpace X] {s p : ℝ} {μ : Measure X} {u : X → EReal}
    {g : X → ℝ≥0∞} {E : Set X} (hs : 0 ≤ s) (hp : 0 < p) (hg : IsSGradient s μ u g)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    ∫⁻ x in E, (u x - (median μ u E : EReal)).abs ^ p ∂μ ≤
      3 * 2 ^ p * Metric.ediam E ^ (s * p) * ∫⁻ x in E, g x ^ p ∂μ := by
  rcases hg with ⟨hu, hg_meas, N, hN, hgrad⟩
  let N_m : Set X := toMeasurable μ N
  have hNm_meas : MeasurableSet N_m := measurableSet_toMeasurable μ N
  have hNm_zero : μ N_m = 0 := by rw [measure_toMeasurable, hN]
  let E_g : Set X := E \ N_m
  have hEg_eq : μ E_g = μ E := measure_sdiff_null hNm_zero
  have hpt : ∀ x ∈ E_g, (u x - (median μ u E : EReal)).abs ^ p ≤
      2 ^ p * Metric.ediam E ^ (s * p) * (g x ^ p + 2 * ⨍⁻ y in E, g y ^ p ∂μ) := by
    intro x hx
    obtain ⟨hxb, hxt, -, -, _⟩ := hgrad (fun h ↦ hx.2 (subset_toMeasurable μ N h))
      (fun h ↦ hx.2 (subset_toMeasurable μ N h))
    obtain ⟨E_t, hE_sub, hEm, hμE, hmed⟩ :=
      exists_subset_abs_median_sub_const_le hu hE hE_pos hE_top (u x).toReal
    let E_tg : Set X := E_t \ N_m
    have hEtg_eq : μ E_tg = μ E_t := measure_sdiff_null hNm_zero
    have hEtg_pos : 0 < μ E_tg := by
      rw [hEtg_eq]; by_contra! h0; rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hμE
      exact hE_pos.not_ge hμE
    have hEtg_top : μ E_tg < ⊤ := hEtg_eq.symm ▸ (measure_mono hE_sub).trans_lt hE_top
    have hux_eq : ENNReal.ofReal |median μ u E - (u x).toReal| =
        (u x - (median μ u E : EReal)).abs := by
      conv_rhs => rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_sub, EReal.abs_def]
      rw [abs_sub_comm]
    have hy_pt : ∀ y ∈ E_tg,
        (u x - (median μ u E : EReal)).abs ^ p ≤
          2 ^ p * Metric.ediam E ^ (s * p) * (g x ^ p + g y ^ p) := by
      intro y hy
      obtain ⟨hyb, hyt, -, -, hdiff⟩ := hgrad (fun h ↦ hy.2 (subset_toMeasurable μ N h))
        (fun h ↦ hx.2 (subset_toMeasurable μ N h))
      have h1 : (u x - (median μ u E : EReal)).abs ≤ Metric.ediam E ^ s * (g x + g y) := by
        rw [← hux_eq]; refine (hmed y hy.1).trans ?_
        rw [← EReal.coe_toReal hyt hyb, ← EReal.coe_sub, EReal.abs_def]
        refine hdiff.trans ?_
        rw [add_comm (g y) (g x)]; gcongr
        rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hs, ← edist_dist]
        exact ENNReal.rpow_le_rpow (Metric.edist_le_ediam_of_mem (hE_sub hy.1) hx.1) hs
      refine (ENNReal.rpow_le_rpow h1 hp.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul]
      calc Metric.ediam E ^ (s * p) * (g x + g y) ^ p
          ≤ Metric.ediam E ^ (s * p) * (2 ^ p * (g x ^ p + g y ^ p)) :=
            mul_le_mul_right (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le) _
        _ = 2 ^ p * Metric.ediam E ^ (s * p) * (g x ^ p + g y ^ p) := by ring
    have hmono := laverage_mono_ae (μ := μ.restrict E_tg)
      ((ae_restrict_iff' (hEm.diff hNm_meas)).mpr (ae_of_all _ hy_pt))
    rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right hEtg_pos.ne' hEtg_top.ne,
      laverage_const_mul_const_add hEtg_pos hEtg_top _ _ (hg_meas.pow_const p)] at hmono
    have hEtg_avg : ⨍⁻ y in E_tg, g y ^ p ∂μ ≤ 2 * ⨍⁻ y in E, g y ^ p ∂μ := by
      simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
      have hμ_inv : (μ E_tg)⁻¹ ≤ 2 * (μ E)⁻¹ := calc
        (μ E_tg)⁻¹ = (μ E_tg)⁻¹ * (μ E * (μ E)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hE_pos.ne' hE_top.ne, mul_one]
        _ ≤ (μ E_tg)⁻¹ * (2 * μ E_t) * (μ E)⁻¹ := by rw [← mul_assoc]; gcongr
        _ = 2 * ((μ E_tg)⁻¹ * μ E_tg) * (μ E)⁻¹ := by rw [hEtg_eq]; ring
        _ = 2 * (μ E)⁻¹ := by rw [ENNReal.inv_mul_cancel hEtg_pos.ne' hEtg_top.ne, mul_one]
      exact (mul_le_mul' hμ_inv (lintegral_mono_set (sdiff_subset.trans hE_sub))).trans_eq
        (mul_assoc _ _ _)
    exact hmono.trans (mul_le_mul_right (add_le_add le_rfl hEtg_avg) _)
  have h_ae_set : E =ᵐ[μ] E_g := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun x hx ↦ not_not.mp fun hxNm ↦ hx.2 ⟨hx.1, hxNm⟩) hNm_zero,
      by simp [E_g]⟩
  have hm_x : Measurable (fun x ↦ g x ^ p + 2 * ⨍⁻ y in E, g y ^ p ∂μ) :=
    (hg_meas.pow_const p).add measurable_const
  calc ∫⁻ x in E, (u x - (median μ u E : EReal)).abs ^ p ∂μ
      = ∫⁻ x in E_g, (u x - (median μ u E : EReal)).abs ^ p ∂μ := setLIntegral_congr h_ae_set
    _ ≤ ∫⁻ x in E_g, (2 ^ p * Metric.ediam E ^ (s * p) *
          (g x ^ p + 2 * ⨍⁻ y in E, g y ^ p ∂μ)) ∂μ :=
        setLIntegral_mono' (hE.diff hNm_meas) hpt
    _ = 2 ^ p * Metric.ediam E ^ (s * p) *
          (∫⁻ x in E_g, g x ^ p ∂μ + (2 * ⨍⁻ y in E, g y ^ p ∂μ) * μ E_g) := by
        rw [lintegral_const_mul _ hm_x, lintegral_add_right _ measurable_const, setLIntegral_const]
    _ = 2 ^ p * Metric.ediam E ^ (s * p) *
          (∫⁻ x in E, g x ^ p ∂μ + 2 * ∫⁻ y in E, g y ^ p ∂μ) := by
        rw [setLIntegral_congr h_ae_set.symm, hEg_eq, setLAverage_eq, ENNReal.div_eq_inv_mul,
          mul_assoc 2 _ (μ E), mul_comm (μ E)⁻¹ _, mul_assoc _ (μ E)⁻¹ (μ E),
          ENNReal.inv_mul_cancel hE_pos.ne' hE_top.ne, mul_one]
    _ = 3 * 2 ^ p * Metric.ediam E ^ (s * p) * ∫⁻ x in E, g x ^ p ∂μ := by
        rw [show ∫⁻ x in E, g x ^ p ∂μ + 2 * ∫⁻ x in E, g x ^ p ∂μ =
            3 * ∫⁻ x in E, g x ^ p ∂μ by ring]; ring

/-- Every function in `\dot{M}^{s,p}(X)` (`0 ≤ s`, `0 < p`) is `L^p`-integrable on every open ball
under the standing assumptions. -/
theorem setLIntegral_rpow_ball_lt_top_of_memDotHajlasz [MetricSpace X] [OpensMeasurableSpace X]
    {c_μ c_R κ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p) {u : X → EReal} (hu : MemDotHajlasz s p μ u)
    (O : X) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball O R, (u x).abs ^ p ∂μ < ⊤ := by
  obtain ⟨huL0, g, hg, hg_lp⟩ := hu
  let B : Set X := Metric.ball O R
  let m : ℝ := median μ u B
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < μ B := hstand.measure_ball_pos O hR
  have hB_top : μ B < ⊤ := hstand.measure_ball_lt_top O hR
  have h_sub : ∫⁻ x in B, (u x - (m : EReal)).abs ^ p ∂μ < ⊤ := by
    refine (setLIntegral_sub_median_rpow_le hs hp hg hB_meas hB_pos hB_top).trans_lt ?_
    have hediam_le : Metric.ediam B ≤ ENNReal.ofReal (2 * R) :=
      Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ by
        have hx' : dist x O < R := hx
        have hy' : dist y O < R := hy
        linarith [dist_triangle x O y, dist_comm y O]
    have hediam_lt : Metric.ediam B < ⊤ := hediam_le.trans_lt ENNReal.ofReal_lt_top
    have hpow_lt : Metric.ediam B ^ (s * p) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (mul_nonneg hs hp.le) hediam_lt.ne
    have hg_int : ∫⁻ x in B, g x ^ p ∂μ < ⊤ :=
      (setLIntegral_le_lintegral _ _).trans_lt ((lpQuasiNorm_lt_top_iff hp).mp hg_lp)
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (two_rpow_lt_top_loc p)) hpow_lt)
      hg_int
  have h_const : ∫⁻ _x in B, (m : EReal).abs ^ p ∂μ < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le (by simp [EReal.abs_def])) hB_top
  have hm_sum : Measurable (fun x ↦ (u x - (m : EReal)).abs ^ p + (m : EReal).abs ^ p) :=
    ((measurable_ereal_abs.comp (huL0.measurable.sub measurable_const)).pow_const p).add
      measurable_const
  have habs_le : ∀ x, (u x).abs ≤ (u x - (m : EReal)).abs + (m : EReal).abs := fun x ↦ by
    cases hx : u x with
    | bot => simp
    | top => simp
    | coe rx =>
      rw [← EReal.coe_sub, EReal.abs_def, EReal.abs_def, EReal.abs_def,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa using abs_add_le (rx - m) m
  refine (lintegral_mono (μ := μ.restrict B) fun x ↦
    ENNReal.rpow_le_rpow (habs_le x) hp.le).trans_lt ?_
  refine (lintegral_mono (μ := μ.restrict B) fun x ↦
    ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le).trans_lt ?_
  rw [lintegral_const_mul _ hm_sum, lintegral_add_right _ measurable_const]
  exact ENNReal.mul_lt_top (two_rpow_lt_top_loc p) (ENNReal.add_lt_top.mpr ⟨h_sub, h_const⟩)

/-- Localizing cutoff of `u ∈ \dot{M}^{s,p}(X)` on `ball O (2 * R)` belongs to `M^{s,p}(X)` and
agrees with `u` on `ball O R` (`0 < s ≤ 1`, `0 < p`). -/
theorem cutoff_memHajlasz_of_memDotHajlasz [MetricSpace X] [OpensMeasurableSpace X]
    {c_μ c_R κ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hp : 0 < p) {u : X → EReal}
    (hu : MemDotHajlasz s p μ u) (O : X) {R : ℝ} (hR : 0 < R) :
    let χ : X → ℝ := fun x ↦ max 0 (min 1 (2 - dist x O / R))
    MemHajlasz s p μ (fun x ↦ (χ x : EReal) * u x) ∧
      ∀ x ∈ Metric.ball O R, (χ x : EReal) * u x = u x := by
  intro χ
  change MemHajlasz s p μ (fun x ↦ (plateauCutoff O R x : EReal) * u x) ∧
    ∀ x ∈ Metric.ball O R, (plateauCutoff O R x : EReal) * u x = u x
  let B : Set X := Metric.ball O (2 * R)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hχ_bnd : ∀ x, 0 ≤ plateauCutoff O R x ∧ plateauCutoff O R x ≤ 1 := plateauCutoff_bnd O R
  have hχ_supp : ∀ x ∉ B, plateauCutoff O R x = 0 := fun x ↦ plateauCutoff_eq_zero hR
  have hχ_s : ∀ x y, |plateauCutoff O R x - plateauCutoff O R y| ≤ dist x y ^ s * R ^ (-s) :=
    fun x y ↦ by
      have hdx : 0 ≤ dist x y := dist_nonneg
      rw [Real.rpow_neg hR.le, ← div_eq_mul_inv, ← Real.div_rpow hdx hR.le s]
      rcases le_or_gt (dist x y) R with hle | hlt
      · refine (abs_plateauCutoff_sub_le O hR x y).trans ?_
        rcases eq_or_lt_of_le (div_nonneg hdx hR.le) with h0 | hpos
        · rw [← h0, Real.zero_rpow hs0.ne']
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos
            ((div_le_one hR).mpr hle) hs1
      · exact (abs_sub_le_iff.mpr ⟨by linarith [(hχ_bnd x).2, (hχ_bnd y).1],
          by linarith [(hχ_bnd y).2, (hχ_bnd x).1]⟩).trans
          (Real.one_le_rpow ((one_le_div hR).mpr hlt.le) hs0.le)
  obtain ⟨huL0, g, hg_grad, hg_lp⟩ := hu
  let u_cut : X → EReal := fun x ↦ (plateauCutoff O R x : EReal) * u x
  have hu_cut_L0 : InL0 μ u_cut := by
    refine ⟨(continuous_coe_real_ereal.measurable.comp
      (continuous_plateauCutoff O R).measurable).mul huL0.measurable, ?_⟩
    filter_upwards [huL0.ae_finite] with x hx
    dsimp only [u_cut]
    rw [← EReal.coe_toReal hx.2 hx.1, ← EReal.coe_mul]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  let g_cut : X → ℝ≥0∞ :=
    fun x ↦ g x + ENNReal.ofReal (R ^ (-s)) * B.indicator (fun y ↦ (u y).abs) x
  have hg_cut_meas : Measurable g_cut :=
    hg_grad.measurable.add
      (measurable_const.mul ((measurable_ereal_abs.comp huL0.measurable).indicator hB_meas))
  have hg_cut_grad : IsSGradient s μ u_cut g_cut := by
    obtain ⟨_, _, N, hN, hpt⟩ := hg_grad
    refine ⟨hu_cut_L0, hg_cut_meas, N, hN, fun x hx y hy ↦ ?_⟩
    obtain ⟨hxb, hxt, hyb, hyt, hdiff⟩ := hpt hx hy
    have hcx : u_cut x = ((plateauCutoff O R x * (u x).toReal : ℝ) : EReal) := by
      dsimp only [u_cut]; conv_lhs => rw [← EReal.coe_toReal hxt hxb, ← EReal.coe_mul]
    have hcy : u_cut y = ((plateauCutoff O R y * (u y).toReal : ℝ) : EReal) := by
      dsimp only [u_cut]; conv_lhs => rw [← EReal.coe_toReal hyt hyb, ← EReal.coe_mul]
    refine ⟨by rw [hcx]; exact EReal.coe_ne_bot _, by rw [hcx]; exact EReal.coe_ne_top _,
      by rw [hcy]; exact EReal.coe_ne_bot _, by rw [hcy]; exact EReal.coe_ne_top _, ?_⟩
    rw [hcx, hcy, EReal.toReal_coe, EReal.toReal_coe]
    have h_abs : ∀ {z}, u z ≠ ⊥ → u z ≠ ⊤ → ENNReal.ofReal |(u z).toReal| = (u z).abs :=
      fun {z} hzb hzt ↦ by conv_rhs => rw [← EReal.coe_toReal hzt hzb, EReal.abs_def]
    have h_one : ∀ ⦃a b : X⦄, a ∈ B → b ∉ B → u a ≠ ⊥ → u a ≠ ⊤ →
        ENNReal.ofReal |plateauCutoff O R a * (u a).toReal - plateauCutoff O R b * (u b).toReal| ≤
          ENNReal.ofReal (dist a b ^ s) * (g_cut a + g_cut b) := fun a b haB hbB hab hat ↦ by
      have hineq : |plateauCutoff O R a * (u a).toReal - plateauCutoff O R b * (u b).toReal| ≤
          dist a b ^ s * (R ^ (-s) * |(u a).toReal|) := by
        rw [show plateauCutoff O R a * (u a).toReal - plateauCutoff O R b * (u b).toReal =
            (plateauCutoff O R a - plateauCutoff O R b) * (u a).toReal by
          rw [hχ_supp b hbB]; ring, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hχ_s a b) (abs_nonneg _)
      refine (ENNReal.ofReal_le_ofReal hineq).trans ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg s),
        ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), h_abs hab hat]
      refine mul_le_mul_right ((le_trans ?_ le_self_add)) _
      dsimp only [g_cut]; rw [indicator_of_mem haB]; exact le_add_self
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
    · have hineq_r : |plateauCutoff O R x * (u x).toReal - plateauCutoff O R y * (u y).toReal| ≤
          |(u x).toReal - (u y).toReal| + dist x y ^ s * R ^ (-s) * |(u y).toReal| := by
        rw [show plateauCutoff O R x * (u x).toReal - plateauCutoff O R y * (u y).toReal =
            plateauCutoff O R x * ((u x).toReal - (u y).toReal) +
              (plateauCutoff O R x - plateauCutoff O R y) * (u y).toReal by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (hχ_bnd x).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bnd x).2
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hχ_s x y) (abs_nonneg _)
      refine (ENNReal.ofReal_le_ofReal hineq_r).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), h_abs hyb hyt]
      refine (add_le_add hdiff le_rfl).trans ?_
      rw [mul_assoc (ENNReal.ofReal (dist x y ^ s)), ← mul_add]
      refine mul_le_mul_right ?_ _
      dsimp only [g_cut]; rw [indicator_of_mem hxB, indicator_of_mem hyB]
      calc g x + g y + ENNReal.ofReal (R ^ (-s)) * (u y).abs
          ≤ (g x + ENNReal.ofReal (R ^ (-s)) * (u x).abs) + g y +
              ENNReal.ofReal (R ^ (-s)) * (u y).abs := by gcongr; exact le_self_add
        _ = _ := by ring
    · exact h_one hxB hyB hxb hxt
    · rw [abs_sub_comm, dist_comm x y, add_comm (g_cut x) (g_cut y)]
      exact h_one hyB hxB hyb hyt
    · rw [hχ_supp x hxB, hχ_supp y hyB, zero_mul, zero_mul, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hB_int : ∫⁻ x in B, (u x).abs ^ p ∂μ < ⊤ :=
    setLIntegral_rpow_ball_lt_top_of_memDotHajlasz hstand hs0.le hp
      ⟨huL0, g, hg_grad, hg_lp⟩ O (by positivity)
  have hu_cut_lp : lpQuasiNorm p μ (fun x ↦ (u_cut x).abs) < ⊤ := by
    rw [lpQuasiNorm_lt_top_iff hp]
    refine (lintegral_mono (g := B.indicator fun x ↦ (u x).abs ^ p) fun x ↦ ?_).trans_lt
      (by rwa [lintegral_indicator hB_meas])
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]; dsimp only [u_cut]
      rw [EReal.abs_mul, EReal.abs_def, abs_of_nonneg (hχ_bnd x).1]
      exact ENNReal.rpow_le_rpow
        (mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr (hχ_bnd x).2)) hp.le
    · rw [indicator_of_notMem hxB]; dsimp only [u_cut]
      rw [hχ_supp x hxB, EReal.coe_zero, zero_mul, EReal.abs_zero, ENNReal.zero_rpow_of_pos hp]
  have hind_lp : lpQuasiNorm p μ (fun x ↦ B.indicator (fun y ↦ (u y).abs) x) < ⊤ := by
    rw [lpQuasiNorm_lt_top_iff hp, show (fun x ↦ B.indicator (fun y ↦ (u y).abs) x ^ p) =
        B.indicator (fun y ↦ (u y).abs ^ p) by
      ext x; by_cases hx : x ∈ B <;> simp [hx, ENNReal.zero_rpow_of_pos hp],
      lintegral_indicator hB_meas]
    exact hB_int
  have hg_cut_lp : lpQuasiNorm p μ g_cut < ⊤ := by
    refine (lpQuasiNorm_add_le hp hg_grad.measurable.aemeasurable
      (measurable_const.mul ((measurable_ereal_abs.comp huL0.measurable).indicator
        hB_meas)).aemeasurable).trans_lt (ENNReal.mul_lt_top
      (max_lt ENNReal.one_lt_top (two_rpow_lt_top_loc _)) (ENNReal.add_lt_top.mpr ⟨hg_lp, ?_⟩))
    rw [show ((fun _ ↦ ENNReal.ofReal (R ^ (-s))) * B.indicator (EReal.abs ∘ u)) =
        fun x ↦ ENNReal.ofReal (R ^ (-s)) * B.indicator (fun y ↦ (u y).abs) x by rfl,
      lpQuasiNorm_const_mul hp ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hind_lp
  exact ⟨⟨⟨hu_cut_L0, g_cut, hg_cut_grad, hg_cut_lp⟩, hu_cut_lp⟩, fun x hx ↦ by
    rw [plateauCutoff_eq_one hR hx, EReal.coe_one, one_mul]⟩

end MedianOscillation

end

end Papers.arxiv_2506_05037
