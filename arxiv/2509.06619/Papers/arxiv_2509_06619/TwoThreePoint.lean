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

public import Papers.arxiv_2509_06619.Model
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Point and Three-Point Extremal Distributions

Formalizes the two-point and three-point parametric distribution families within the
mean-dispersion-support ambiguity set `P(μ, s, β, φ)` under standard Lean axioms, including the
non-emptiness characterization, threshold points `τ₁` and `τ₂`, the two-point partner map `α(p)`,
and non-negativity and continuity of the three-point probability weights.

## Main declarations

- `phiLeft`, `phiRight`, `strictMonoOn_phiLeft`, `strictMonoOn_phiRight`,
  `twoPoint_moment_eq_iff`, `twoPoint_moment_eq_iff_high`: convexity secant-slope separation.
- `ambiguitySet_nonempty_iff_bounds`, `ambiguitySet_nonempty_iff`: non-emptiness characterization
  of `ambiguitySet μ s β φ`.
- `tauOne`, `tauTwo`, `alphaParam`: extreme support points and two-point support map with
  monotonicity, uniqueness, boundary values, and continuity.
- `vP`, `vAlpha`, `twoPointDist`: two-point weights, ambiguity-set membership, and continuity.
- `threePointDenom`, `wZero`, `wP`, `wBeta`, `threePointDist`, `threePointWeights_nonneg`:
  three-point probability weights, non-negativity on `[τ₁, τ₂]`, ambiguity-set membership,
  continuity, and endpoint matching with the two-point family.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec23points`
  (equations `alpha`, `P^*_2`, `eq:two_point_masses`, `eq:upsilon_2`, `eq:upsilon_1`,
  `eq:equations_threepoint`, `eq:three_point_masses`, `P^*_3`), Lemma `lemma:non-empty`
  (Appendix `ap:proof_lne`), and Lemma `lem:nn3pd` (Appendix `ap:proof_nn3pd`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set

/-! ### Convexity Secant and Slope Separation Helpers -/

/-- Left secant slope `(s - φ(p)) / (μ - p)` relative to `(μ, s)` for `p < μ`. -/
noncomputable def phiLeft (μ s : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (s - φ p) / (μ - p)

lemma phiLeft_def (μ s : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    phiLeft μ s φ p = (s - φ p) / (μ - p) := by rfl

/-- Right secant slope `(φ(a) - s) / (a - μ)` relative to `(μ, s)` for `a > μ`. -/
noncomputable def phiRight (μ s : ℝ) (φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  (φ a - s) / (a - μ)

lemma phiRight_def (μ s : ℝ) (φ : ℝ → ℝ) (a : ℝ) :
    phiRight μ s φ a = (φ a - s) / (a - μ) := by rfl

/-- `phiLeft μ s φ` is strictly increasing on `[0, μ)` when `φ` is strictly convex on `[0, β]`
and `φ(μ) < s`. -/
theorem strictMonoOn_phiLeft {μ s β : ℝ} {φ : ℝ → ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hs : φ μ < s) :
    StrictMonoOn (phiLeft μ s φ) (Ico 0 μ) := by
  intro p₁ hp₁ p₂ hp₂ hp
  rw [phiLeft_def, phiLeft_def, div_lt_div_iff₀ (sub_pos.mpr hp₁.2) (sub_pos.mpr hp₂.2)]
  have hsec := hconv.secant_strict_mono_aux1
    ⟨hp₁.1, hp₁.2.le.trans hμβ.le⟩ ⟨hμ.le, hμβ.le⟩ hp hp₂.2
  have hts : (p₂ - p₁) * φ μ < (p₂ - p₁) * s := mul_lt_mul_of_pos_left hs (sub_pos.mpr hp)
  linarith

/-- `phiRight μ s φ` is strictly increasing on `(μ, β]` when `φ` is strictly convex on `[0, β]`
and `φ(μ) < s`. -/
theorem strictMonoOn_phiRight {μ s β : ℝ} {φ : ℝ → ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hs : φ μ < s) :
    StrictMonoOn (phiRight μ s φ) (Ioc μ β) := by
  intro a₁ ha₁ a₂ ha₂ ha
  rw [phiRight_def, phiRight_def, div_lt_div_iff₀ (sub_pos.mpr ha₁.1) (sub_pos.mpr ha₂.1)]
  have hsec := hconv.secant_strict_mono_aux1
    ⟨hμ.le, hμβ.le⟩ ⟨hμ.le.trans (ha₁.1.le.trans ha.le), ha₂.2⟩ ha₁.1 ha
  have hts : (a₂ - a₁) * φ μ < (a₂ - a₁) * s := mul_lt_mul_of_pos_left hs (sub_pos.mpr ha)
  linarith

/-- `phiLeft μ s φ` is continuous on `[0, μ)` when `φ` is continuous on `[0, β]`. -/
theorem continuousOn_phiLeft {μ s β : ℝ} {φ : ℝ → ℝ} (hμβ : μ ≤ β)
    (hcont : ContinuousOn φ (Icc 0 β)) :
    ContinuousOn (phiLeft μ s φ) (Ico 0 μ) := by
  have hsub : Ico 0 μ ⊆ Icc 0 β := fun x hx ↦ ⟨hx.1, hx.2.le.trans hμβ⟩
  refine (continuousOn_const.sub (hcont.mono hsub)).div
    (continuousOn_const.sub continuousOn_id) fun x hx ↦ (sub_pos.mpr hx.2).ne'

/-- `phiRight μ s φ` is continuous on `(μ, β]` when `φ` is continuous on `[0, β]`. -/
theorem continuousOn_phiRight {μ s β : ℝ} {φ : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hcont : ContinuousOn φ (Icc 0 β)) :
    ContinuousOn (phiRight μ s φ) (Ioc μ β) := by
  have hsub : Ioc μ β ⊆ Icc 0 β := fun x hx ↦ ⟨hμ.trans hx.1.le, hx.2⟩
  refine ((hcont.mono hsub).sub continuousOn_const).div
    (continuousOn_id.sub continuousOn_const) fun x hx ↦ (sub_pos.mpr hx.1).ne'

/-- Equivalence between the two-point dispersion moment equation and slope equality when
`p < μ < a`. -/
theorem twoPoint_moment_eq_iff {μ s p a : ℝ} {φ : ℝ → ℝ} (hp : p < μ) (ha : μ < a) :
    φ a * ((μ - p) / (a - p)) + φ p * ((a - μ) / (a - p)) = s ↔
      phiRight μ s φ a = phiLeft μ s φ p := by
  have hμp : 0 < μ - p := sub_pos.mpr hp
  have haμ : 0 < a - μ := sub_pos.mpr ha
  have hap : 0 < a - p := by linarith
  rw [phiRight_def, phiLeft_def, div_eq_div_iff haμ.ne' hμp.ne']
  constructor <;> intro h
  · have h1 := congrArg (· * (a - p)) h
    field_simp [hap.ne'] at h1
    linarith
  · rw [show φ a * ((μ - p) / (a - p)) + φ p * ((a - μ) / (a - p)) =
        (φ a * (μ - p) + φ p * (a - μ)) / (a - p) by ring, div_eq_iff hap.ne']
    linarith

/-- Equivalence between the two-point dispersion moment equation and slope equality when
`a < μ < p`. -/
theorem twoPoint_moment_eq_iff_high {μ s p a : ℝ} {φ : ℝ → ℝ} (ha : a < μ) (hp : μ < p) :
    φ a * ((μ - p) / (a - p)) + φ p * ((a - μ) / (a - p)) = s ↔
      phiLeft μ s φ a = phiRight μ s φ p := by
  have hμa : 0 < μ - a := sub_pos.mpr ha
  have hpμ : 0 < p - μ := sub_pos.mpr hp
  have hap : a - p ≠ 0 := by linarith
  rw [phiLeft_def, phiRight_def, div_eq_div_iff hμa.ne' hpμ.ne']
  constructor <;> intro h
  · have h1 := congrArg (· * (a - p)) h
    field_simp [hap] at h1
    linarith
  · rw [show φ a * ((μ - p) / (a - p)) + φ p * ((a - μ) / (a - p)) =
        (φ a * (μ - p) + φ p * (a - μ)) / (a - p) by ring, div_eq_iff hap]
    linarith

private theorem strictMonoOn_originSlope_Icc {β : ℝ} {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) :
    StrictMonoOn (fun t ↦ (φ t - φ 0) / t) (Ioc 0 β) := by
  intro x hx y hy hxy
  have h0 : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, hx.1.le.trans (hxy.le.trans hy.2)⟩
  simpa only [sub_zero] using hconv.secant_strict_mono_aux2 h0 ⟨hy.1.le, hy.2⟩ hx.1 hxy

private theorem strictMonoOn_originSlope_Ici {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Ici 0) φ) :
    StrictMonoOn (fun t ↦ (φ t - φ 0) / t) (Ioi 0) := by
  intro x hx y hy hxy
  simpa only [sub_zero] using
    hconv.secant_strict_mono_aux2 self_mem_Ici (le_of_lt hy) hx hxy

private theorem exists_gt_phiLeft {μ s β : ℝ} {φ : ℝ → ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hcont : ContinuousOn φ (Icc 0 β)) (hs : φ μ < s) (M : ℝ) :
    ∃ t ∈ Ioo 0 μ, M < phiLeft μ s φ t := by
  have hgap : 0 < s - φ μ := sub_pos.mpr hs
  rcases Metric.continuousWithinAt_iff.mp (hcont μ ⟨hμ.le, hμβ.le⟩) ((s - φ μ) / 2)
      (half_pos hgap) with ⟨δ, hδ, hδ_prop⟩
  let ε : ℝ := min (min (μ / 2) (δ / 2)) ((s - φ μ) / (4 * (|M| + 1)))
  have hMpos : 0 < |M| + 1 := by positivity
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hμ) (half_pos hδ)) (by positivity)
  have hε_μ : ε ≤ μ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_δ : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_M : ε ≤ (s - φ μ) / (4 * (|M| + 1)) := min_le_right _ _
  refine ⟨μ - ε, ⟨by linarith, by linarith⟩, ?_⟩
  have hdist : dist (μ - ε) μ < δ := by
    rw [Real.dist_eq, show (μ - ε) - μ = -ε by ring, abs_neg, abs_of_pos hε_pos]
    linarith
  have hφ_close := hδ_prop ⟨by linarith, by linarith⟩ hdist
  rw [Real.dist_eq, abs_lt] at hφ_close
  have hmul : ε * (2 * (|M| + 1)) ≤ (s - φ μ) / 2 := by
    calc ε * (2 * (|M| + 1))
        ≤ (s - φ μ) / (4 * (|M| + 1)) * (2 * (|M| + 1)) :=
          mul_le_mul_of_nonneg_right hε_M (by positivity)
      _ = (s - φ μ) / 2 := by field_simp; ring
  have hM_lt : M < 2 * (|M| + 1) := by linarith [le_abs_self M]
  rw [phiLeft_def, show μ - (μ - ε) = ε by ring, lt_div_iff₀ hε_pos]
  calc M * ε < (2 * (|M| + 1)) * ε := mul_lt_mul_of_pos_right hM_lt hε_pos
    _ = ε * (2 * (|M| + 1)) := mul_comm _ _
    _ < s - φ (μ - ε) := hmul.trans_lt (by linarith)

private theorem continuousOn_of_strictMonoOn_comp {c d : ℝ} {S : Set ℝ} {f g h : ℝ → ℝ}
    (hf : StrictMonoOn f (Icc c d)) (hg : ContinuousOn g S)
    (hh_mem : ∀ x ∈ S, h x ∈ Icc c d) (hh_eq : ∀ x ∈ S, f (h x) = g x) :
    ContinuousOn h S := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hy₀ : h x₀ ∈ Icc c d := hh_mem x₀ hx₀
  have hlo : ∃ η₁ > 0, ∀ x ∈ S, g x₀ - η₁ < g x → h x₀ - ε < h x := by
    by_cases hc : c < h x₀
    · let y₁ := max c (h x₀ - ε / 2)
      have hy₁ : y₁ ∈ Icc c d :=
        ⟨le_max_left _ _, max_le (hy₀.1.trans hy₀.2) (by linarith [hy₀.2])⟩
      have hf_lt : f y₁ < g x₀ := by
        rw [← hh_eq x₀ hx₀]; exact hf hy₁ hy₀ (max_lt hc (by linarith))
      refine ⟨g x₀ - f y₁, sub_pos.mpr hf_lt, fun x hx hgx ↦ ?_⟩
      have hyx : y₁ < h x := (hf.lt_iff_lt hy₁ (hh_mem x hx)).mp (by rw [hh_eq x hx]; linarith)
      linarith [le_max_right c (h x₀ - ε / 2)]
    · refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
      linarith [le_antisymm (not_lt.mp hc) hy₀.1, (hh_mem x hx).1]
  have hhi : ∃ η₂ > 0, ∀ x ∈ S, g x < g x₀ + η₂ → h x < h x₀ + ε := by
    by_cases hd : h x₀ < d
    · let y₂ := min d (h x₀ + ε / 2)
      have hy₂ : y₂ ∈ Icc c d :=
        ⟨le_min (hy₀.1.trans hy₀.2) (by linarith [hy₀.1]), min_le_left _ _⟩
      have hf_lt : g x₀ < f y₂ := by
        rw [← hh_eq x₀ hx₀]; exact hf hy₀ hy₂ (lt_min hd (by linarith))
      refine ⟨f y₂ - g x₀, sub_pos.mpr hf_lt, fun x hx hgx ↦ ?_⟩
      have hxy : h x < y₂ := (hf.lt_iff_lt (hh_mem x hx) hy₂).mp (by rw [hh_eq x hx]; linarith)
      linarith [min_le_right d (h x₀ + ε / 2)]
    · refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
      linarith [le_antisymm hy₀.2 (not_lt.mp hd), (hh_mem x hx).2]
  rcases hlo with ⟨η₁, hη₁, hlo_imp⟩
  rcases hhi with ⟨η₂, hη₂, hhi_imp⟩
  rcases Metric.continuousWithinAt_iff.mp (hg x₀ hx₀) (min η₁ η₂) (lt_min hη₁ hη₂) with
    ⟨δ, hδ, hδ_imp⟩
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have hgx := hδ_imp hx hdist
  rw [Real.dist_eq, abs_lt] at hgx ⊢
  exact ⟨by linarith [hlo_imp x hx (by linarith [min_le_left η₁ η₂])],
    by linarith [hhi_imp x hx (by linarith [min_le_right η₁ η₂])]⟩

/-! ### Non-Emptiness Characterization of the Ambiguity Set -/

/-- The ambiguity set `ambiguitySet μ s β φ` is nonempty if and only if `φ(μ) ≤ s` and
`(s - φ(0)) / μ ≤ (φ(β) - φ(0)) / β`. -/
theorem ambiguitySet_nonempty_iff_bounds {μ s β : ℝ} {φ : ℝ → ℝ}
    (hμ : 0 < μ) (hμβ : μ ≤ β)
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hcont : ContinuousOn φ (Icc 0 β)) :
    (ambiguitySet μ s β φ).Nonempty ↔ φ μ ≤ s ∧ (s - φ 0) / μ ≤ (φ β - φ 0) / β := by
  have hβ : 0 < β := hμ.trans_le hμβ
  constructor
  · rintro ⟨P, hP⟩
    rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
    have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
    constructor
    · have hj := hconv.convexOn.map_integral_le hcont isClosed_Icc (ae_iff.mpr hsupp) hid hφ
      rwa [hmean, hdisp] at hj
    · have hpt : ∀ x ∈ Icc 0 β, φ x ≤ φ 0 + ((φ β - φ 0) / β) * x := by
        intro x hx
        have ha : 0 ≤ 1 - x / β := sub_nonneg.mpr ((div_le_one hβ).mpr hx.2)
        have hb : 0 ≤ x / β := div_nonneg hx.1 hβ.le
        have hlin := hconv.convexOn.2 ⟨le_rfl, hβ.le⟩ ⟨hβ.le, le_rfl⟩ ha hb (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hβ.ne'] at hlin
        calc φ x ≤ (1 - x / β) * φ 0 + x / β * φ β := hlin
          _ = φ 0 + ((φ β - φ 0) / β) * x := by ring
      have hint_lin : Integrable (fun x : ℝ ↦ φ 0 + ((φ β - φ 0) / β) * x) P :=
        (integrable_const _).add (hid.const_mul _)
      have hle := integral_mono_on_Icc hsupp hφ hint_lin hpt
      rw [hdisp, integral_add (integrable_const _) (hid.const_mul _), integral_const,
        integral_const_mul, hmean] at hle
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hle
      rw [div_le_iff₀ hμ]
      linarith
  · rintro ⟨hlo, hhi⟩
    rcases hlo.eq_or_lt with rfl | hs_lt
    · refine ⟨Measure.dirac μ, mem_ambiguitySet_iff.mpr ?_⟩
      refine ⟨inferInstance, ?_, integrable_dirac (by simp),
        by simp [integral_dirac], by simp [integral_dirac]⟩
      simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hμ.le, hμβ]
    · have hsub : Icc μ β ⊆ Icc 0 β := fun x hx ↦ ⟨hμ.le.trans hx.1, hx.2⟩
      have hg_cont : ContinuousOn (fun t ↦ (φ t - φ 0) / t) (Icc μ β) :=
        ((hcont.mono hsub).sub continuousOn_const).div continuousOn_id
          fun t ht ↦ (hμ.trans_le ht.1).ne'
      have hga : (φ μ - φ 0) / μ ≤ (s - φ 0) / μ :=
        div_le_div_of_nonneg_right (sub_le_sub_right hs_lt.le _) hμ.le
      rcases intermediate_value_Icc hμβ hg_cont ⟨hga, hhi⟩ with ⟨τ₂, hτ₂, hτ₂_eq⟩
      have hτ₂_pos : 0 < τ₂ := hμ.trans_le hτ₂.1
      have hw0 : 0 ≤ 1 - μ / τ₂ := sub_nonneg.mpr ((div_le_one hτ₂_pos).mpr hτ₂.1)
      have hw1 : 0 ≤ μ / τ₂ := div_nonneg hμ.le hτ₂_pos.le
      refine ⟨twoPointMeasure 0 τ₂ (1 - μ / τ₂) (μ / τ₂), mem_ambiguitySet_iff.mpr ?_⟩
      refine ⟨isProbabilityMeasure_twoPointMeasure hw0 hw1 (by ring),
        twoPointMeasure_compl_Icc_eq_zero ⟨le_rfl, hβ.le⟩ ⟨hτ₂_pos.le, hτ₂.2⟩,
        integrable_twoPointMeasure _ _ _ _ φ, ?_, ?_⟩
      · rw [integral_twoPointMeasure hw0 hw1 (fun x ↦ x)]
        field_simp [hτ₂_pos.ne']
        ring
      · rw [integral_twoPointMeasure hw0 hw1 φ]
        have hmul := (div_eq_div_iff hτ₂_pos.ne' hμ.ne').mp hτ₂_eq
        field_simp [hτ₂_pos.ne']
        linarith

/-- Non-emptiness criterion in terms of the extreme right support point `τ₂` solving
`(s - φ(0)) / μ = (φ(τ₂) - φ(0)) / τ₂`: `ambiguitySet μ s β φ` is nonempty if and only if
`μ ≤ τ₂ ≤ β`. -/
theorem ambiguitySet_nonempty_iff {μ s β τ₂ : ℝ} {φ : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hτ₂_pos : 0 < τ₂)
    (hconv : StrictConvexOn ℝ (Ici 0) φ) (hcont : ContinuousOn φ (Ici 0))
    (hτ₂ : (s - φ 0) / μ = (φ τ₂ - φ 0) / τ₂) :
    (ambiguitySet μ s β φ).Nonempty ↔ μ ≤ τ₂ ∧ τ₂ ≤ β := by
  have hmono := strictMonoOn_originSlope_Ici hconv
  constructor
  · rintro ⟨P, hP⟩
    rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, _, hmean, _⟩
    have hμβ : μ ≤ β := by
      have hle := integral_mono_on_Icc hsupp (integrable_id_of_support_Icc hsupp)
        (integrable_const β) (fun x hx ↦ hx.2)
      rw [hmean, integral_const] at hle
      simpa [measureReal_def] using hle
    have hbounds := (ambiguitySet_nonempty_iff_bounds hμ hμβ
      (hconv.subset Icc_subset_Ici_self (convex_Icc 0 β))
      (hcont.mono Icc_subset_Ici_self)).mp ⟨P, hP⟩
    refine ⟨(hmono.le_iff_le hμ hτ₂_pos).mp ?_, (hmono.le_iff_le hτ₂_pos hβ).mp ?_⟩
    · rw [← hτ₂]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hbounds.1 _) hμ.le
    · rw [← hτ₂]; exact hbounds.2
  · rintro ⟨hμτ, hτβ⟩
    refine (ambiguitySet_nonempty_iff_bounds hμ (hμτ.trans hτβ)
      (hconv.subset Icc_subset_Ici_self (convex_Icc 0 β))
      (hcont.mono Icc_subset_Ici_self)).mpr ⟨?_, ?_⟩
    · have hle : (φ μ - φ 0) / μ ≤ (s - φ 0) / μ := by
        rw [hτ₂]; exact (hmono.le_iff_le hμ hτ₂_pos).mpr hμτ
      linarith [(div_le_div_iff_of_pos_right hμ).mp hle]
    · rw [hτ₂]
      exact (hmono.le_iff_le hτ₂_pos hβ).mpr hτβ

/-! ### Thresholds `τ₁`, `τ₂` and Two-Point Support Map `α(p)` -/

/-- Upper threshold `τ₂ ∈ (μ, β)` solving `(s - φ(0)) / μ = (φ(τ₂) - φ(0)) / τ₂`. -/
noncomputable def tauTwo (μ s β : ℝ) (φ : ℝ → ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ t ∈ Ioo μ β ∧ (s - φ 0) / μ = (φ t - φ 0) / t)

lemma tauTwo_def (μ s β : ℝ) (φ : ℝ → ℝ) :
    tauTwo μ s β φ =
      Classical.epsilon (fun t ↦ t ∈ Ioo μ β ∧ (s - φ 0) / μ = (φ t - φ 0) / t) := by rfl

/-- Lower threshold `τ₁ ∈ (0, μ)` solving `phiLeft μ s φ τ₁ = phiRight μ s φ β`. -/
noncomputable def tauOne (μ s β : ℝ) (φ : ℝ → ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ t ∈ Ioo 0 μ ∧ phiLeft μ s φ t = phiRight μ s φ β)

lemma tauOne_def (μ s β : ℝ) (φ : ℝ → ℝ) :
    tauOne μ s β φ =
      Classical.epsilon (fun t ↦ t ∈ Ioo 0 μ ∧ phiLeft μ s φ t = phiRight μ s φ β) := by rfl

/-- Partner support point `α(p)` of the two-point distribution supported on `{p, α(p)}`. -/
noncomputable def alphaParam (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  if p < μ then
    Classical.epsilon (fun a ↦ a ∈ Ioc μ β ∧ phiRight μ s φ a = phiLeft μ s φ p)
  else
    Classical.epsilon (fun a ↦ a ∈ Ico 0 μ ∧ phiLeft μ s φ a = phiRight μ s φ p)

lemma alphaParam_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    alphaParam μ s β φ p =
      if p < μ then
        Classical.epsilon (fun a ↦ a ∈ Ioc μ β ∧ phiRight μ s φ a = phiLeft μ s φ p)
      else
        Classical.epsilon (fun a ↦ a ∈ Ico 0 μ ∧ phiLeft μ s φ a = phiRight μ s φ p) := by rfl

section ThresholdsAndAlpha

variable {μ s β : ℝ} {φ : ℝ → ℝ}
  (hμ : 0 < μ) (hμβ : μ < β)
  (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hcont : ContinuousOn φ (Icc 0 β))
  (hs_lo : φ μ < s) (hs_hi : (s - φ 0) / μ < (φ β - φ 0) / β)

include hμ hμβ hcont hs_lo hs_hi

private theorem tauTwo_spec :
    tauTwo μ s β φ ∈ Ioo μ β ∧
      (s - φ 0) / μ = (φ (tauTwo μ s β φ) - φ 0) / tauTwo μ s β φ := by
  have hsub : Icc μ β ⊆ Icc 0 β := fun x hx ↦ ⟨hμ.le.trans hx.1, hx.2⟩
  have hg_cont : ContinuousOn (fun t ↦ (φ t - φ 0) / t) (Icc μ β) :=
    ((hcont.mono hsub).sub continuousOn_const).div continuousOn_id
      fun t ht ↦ (hμ.trans_le ht.1).ne'
  have hga : (φ μ - φ 0) / μ < (s - φ 0) / μ :=
    div_lt_div_of_pos_right (sub_lt_sub_right hs_lo _) hμ
  rcases intermediate_value_Icc hμβ.le hg_cont ⟨hga.le, hs_hi.le⟩ with ⟨t, ht, hteq⟩
  have ht_gt : μ < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
  have ht_lt : t < β := lt_of_le_of_ne ht.2 fun h ↦ by subst h; linarith
  have hex : ∃ x, x ∈ Ioo μ β ∧ (s - φ 0) / μ = (φ x - φ 0) / x := ⟨t, ⟨ht_gt, ht_lt⟩, hteq.symm⟩
  exact Classical.epsilon_spec hex

/-- `tauTwo μ s β φ` lies strictly between `μ` and `β`. -/
theorem tauTwo_mem_Ioo : tauTwo μ s β φ ∈ Ioo μ β :=
  (tauTwo_spec hμ hμβ hcont hs_lo hs_hi).1

/-- Defining slope equation satisfied by `tauTwo μ s β φ`. -/
theorem tauTwo_eq : (s - φ 0) / μ = (φ (tauTwo μ s β φ) - φ 0) / tauTwo μ s β φ :=
  (tauTwo_spec hμ hμβ hcont hs_lo hs_hi).2

include hconv in
/-- Uniqueness of `tauTwo μ s β φ` on `(0, β]`. -/
theorem tauTwo_unique {t : ℝ} (ht : t ∈ Ioc 0 β) (heq : (s - φ 0) / μ = (φ t - φ 0) / t) :
    t = tauTwo μ s β φ := by
  have hspec := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  exact (strictMonoOn_originSlope_Icc hconv).injOn ht ⟨hμ.trans hspec.1.1, hspec.1.2.le⟩
    (heq.symm.trans hspec.2)

/-- Right secant slope at `tauTwo` equals the left secant slope at `0`. -/
theorem phiRight_tauTwo : phiRight μ s φ (tauTwo μ s β φ) = phiLeft μ s φ 0 := by
  have hspec := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hmul := (div_eq_div_iff hμ.ne' (hμ.trans hspec.1.1).ne').mp hspec.2
  rw [phiRight_def, phiLeft_def, sub_zero, div_eq_div_iff (sub_pos.mpr hspec.1.1).ne' hμ.ne']
  linarith

omit hcont hs_lo in
private theorem phiLeft_zero_lt_phiRight_beta :
    phiLeft μ s φ 0 < phiRight μ s φ β := by
  have hmul := (div_lt_div_iff₀ hμ (hμ.trans hμβ)).mp hs_hi
  rw [phiLeft_def, phiRight_def, sub_zero, div_lt_div_iff₀ hμ (sub_pos.mpr hμβ)]
  linarith

private theorem tauOne_spec :
    tauOne μ s β φ ∈ Ioo 0 μ ∧ phiLeft μ s φ (tauOne μ s β φ) = phiRight μ s φ β := by
  have h0 : phiLeft μ s φ 0 < phiRight μ s φ β := phiLeft_zero_lt_phiRight_beta hμ hμβ hs_hi
  rcases exists_gt_phiLeft hμ hμβ hcont hs_lo (phiRight μ s φ β) with ⟨t₁, ht₁, ht₁_gt⟩
  have hsub : Icc 0 t₁ ⊆ Ico 0 μ := fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht₁.2⟩
  have hc : ContinuousOn (phiLeft μ s φ) (Icc 0 t₁) :=
    (continuousOn_phiLeft hμβ.le hcont).mono hsub
  rcases intermediate_value_Icc ht₁.1.le hc ⟨h0.le, ht₁_gt.le⟩ with ⟨t, ht, hteq⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
  have hex : ∃ x, x ∈ Ioo 0 μ ∧ phiLeft μ s φ x = phiRight μ s φ β :=
    ⟨t, ⟨ht_pos, ht.2.trans_lt ht₁.2⟩, hteq⟩
  exact Classical.epsilon_spec hex

/-- `tauOne μ s β φ` lies strictly between `0` and `μ`. -/
theorem tauOne_mem_Ioo : tauOne μ s β φ ∈ Ioo 0 μ :=
  (tauOne_spec hμ hμβ hcont hs_lo hs_hi).1

/-- Left secant slope at `tauOne` equals the right secant slope at `β`. -/
theorem phiLeft_tauOne : phiLeft μ s φ (tauOne μ s β φ) = phiRight μ s φ β :=
  (tauOne_spec hμ hμβ hcont hs_lo hs_hi).2

/-- Two-point dispersion moment identity satisfied by `tauOne μ s β φ` and `β`. -/
theorem tauOne_eq :
    φ (tauOne μ s β φ) * ((β - μ) / (β - tauOne μ s β φ)) +
      φ β * ((μ - tauOne μ s β φ) / (β - tauOne μ s β φ)) = s := by
  have hspec := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  rw [add_comm]
  exact (twoPoint_moment_eq_iff hspec.1.2 hμβ).mpr hspec.2.symm

include hconv in
/-- Uniqueness of `tauOne μ s β φ` on `[0, μ)`. -/
theorem tauOne_unique {t : ℝ} (ht : t ∈ Ico 0 μ)
    (heq : φ t * ((β - μ) / (β - t)) + φ β * ((μ - t) / (β - t)) = s) :
    t = tauOne μ s β φ := by
  have hspec := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  have hslope : phiLeft μ s φ t = phiRight μ s φ β := by
    rw [add_comm] at heq
    exact ((twoPoint_moment_eq_iff ht.2 hμβ).mp heq).symm
  exact (strictMonoOn_phiLeft hμ hμβ hconv hs_lo).injOn ht ⟨hspec.1.1.le, hspec.1.2⟩
    (hslope.trans hspec.2.symm)

/-- Strict ordering `tauOne μ s β φ < tauTwo μ s β φ`. -/
theorem tauOne_lt_tauTwo : tauOne μ s β φ < tauTwo μ s β φ :=
  (tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi).2.trans (tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi).1

include hconv

private theorem alphaParam_spec_low {p : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) :
    alphaParam μ s β φ p ∈ Ioc μ β ∧
      phiRight μ s φ (alphaParam μ s β φ p) = phiLeft μ s φ p := by
  have hτ₁ := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hpμ : p < μ := hp.2.trans_lt hτ₁.1.2
  have hmonoL := (strictMonoOn_phiLeft hμ hμβ hconv hs_lo).monotoneOn
  have hlo : phiRight μ s φ (tauTwo μ s β φ) ≤ phiLeft μ s φ p := by
    rw [phiRight_tauTwo hμ hμβ hcont hs_lo hs_hi]
    exact hmonoL ⟨le_rfl, hμ⟩ ⟨hp.1, hpμ⟩ hp.1
  have hhi : phiLeft μ s φ p ≤ phiRight μ s φ β := by
    rw [← hτ₁.2]
    exact hmonoL ⟨hp.1, hpμ⟩ ⟨hτ₁.1.1.le, hτ₁.1.2⟩ hp.2
  have hsub : Icc (tauTwo μ s β φ) β ⊆ Ioc μ β := fun x hx ↦ ⟨hτ₂.1.1.trans_le hx.1, hx.2⟩
  have hc : ContinuousOn (phiRight μ s φ) (Icc (tauTwo μ s β φ) β) :=
    (continuousOn_phiRight hμ.le hcont).mono hsub
  rcases intermediate_value_Icc hτ₂.1.2.le hc ⟨hlo, hhi⟩ with ⟨a, ha, ha_eq⟩
  have hex : ∃ x, x ∈ Ioc μ β ∧ phiRight μ s φ x = phiLeft μ s φ p := ⟨a, hsub ha, ha_eq⟩
  rw [alphaParam_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpμ h)]
  exact Classical.epsilon_spec hex

/-- For `p ∈ [0, τ₁]`, the partner point `α(p)` lies in `[τ₂, β]`. -/
theorem alphaParam_mem_low {p : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) :
    alphaParam μ s β φ p ∈ Icc (tauTwo μ s β φ) β := by
  have hspec := alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi hp
  have hτ₁ := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hge : phiRight μ s φ (tauTwo μ s β φ) ≤ phiRight μ s φ (alphaParam μ s β φ p) := by
    rw [hspec.2, phiRight_tauTwo hμ hμβ hcont hs_lo hs_hi]
    exact (strictMonoOn_phiLeft hμ hμβ hconv hs_lo).monotoneOn
      ⟨le_rfl, hμ⟩ ⟨hp.1, hp.2.trans_lt hτ₁.1.2⟩ hp.1
  exact ⟨((strictMonoOn_phiRight hμ hμβ hconv hs_lo).le_iff_le
    ⟨hτ₂.1.1, hτ₂.1.2.le⟩ hspec.1).mp hge, hspec.1.2⟩

/-- Slope identity `phiRight μ s φ (α(p)) = phiLeft μ s φ p` on the low branch `p ∈ [0, τ₁]`. -/
theorem phiRight_alphaParam_low {p : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) :
    phiRight μ s φ (alphaParam μ s β φ p) = phiLeft μ s φ p :=
  (alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi hp).2

/-- Two-point dispersion moment identity satisfied by `α(p)` for `p ∈ [0, τ₁]`. -/
theorem alphaParam_eq_low {p : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) :
    φ (alphaParam μ s β φ p) * ((μ - p) / (alphaParam μ s β φ p - p)) +
      φ p * ((alphaParam μ s β φ p - μ) / (alphaParam μ s β φ p - p)) = s := by
  have hspec := alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi hp
  exact (twoPoint_moment_eq_iff (hp.2.trans_lt (tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi).2)
    hspec.1.1).mpr hspec.2

/-- Uniqueness of `α(p)` on `(μ, β]` for `p ∈ [0, τ₁]`. -/
theorem alphaParam_unique_low {p a : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) (ha : a ∈ Ioc μ β)
    (heq : φ a * ((μ - p) / (a - p)) + φ p * ((a - μ) / (a - p)) = s) :
    a = alphaParam μ s β φ p := by
  have hspec := alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi hp
  have hpμ : p < μ := hp.2.trans_lt (tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi).2
  have hslope := (twoPoint_moment_eq_iff hpμ ha.1).mp heq
  exact (strictMonoOn_phiRight hμ hμβ hconv hs_lo).injOn ha hspec.1 (hslope.trans hspec.2.symm)

/-- Boundary value `α(0) = τ₂`. -/
theorem alphaParam_zero : alphaParam μ s β φ 0 = tauTwo μ s β φ := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hspec := alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi ⟨le_rfl, hτ₁.1.le⟩
  exact (strictMonoOn_phiRight hμ hμβ hconv hs_lo).injOn hspec.1 ⟨hτ₂.1, hτ₂.2.le⟩
    (hspec.2.trans (phiRight_tauTwo hμ hμβ hcont hs_lo hs_hi).symm)

/-- Boundary value `α(τ₁) = β`. -/
theorem alphaParam_tauOne : alphaParam μ s β φ (tauOne μ s β φ) = β := by
  have hτ₁ := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  have hspec := alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi ⟨hτ₁.1.1.le, le_rfl⟩
  exact (strictMonoOn_phiRight hμ hμβ hconv hs_lo).injOn hspec.1 ⟨hμβ, le_rfl⟩
    (hspec.2.trans hτ₁.2)

/-- `α` is strictly increasing on `[0, τ₁]`. -/
theorem strictMonoOn_alphaParam_low :
    StrictMonoOn (alphaParam μ s β φ) (Icc 0 (tauOne μ s β φ)) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  intro p₁ hp₁ p₂ hp₂ hp
  have h1 := alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi hp₁
  have h2 := alphaParam_spec_low hμ hμβ hconv hcont hs_lo hs_hi hp₂
  have hlt : phiRight μ s φ (alphaParam μ s β φ p₁) < phiRight μ s φ (alphaParam μ s β φ p₂) := by
    rw [h1.2, h2.2]
    exact strictMonoOn_phiLeft hμ hμβ hconv hs_lo
      ⟨hp₁.1, hp₁.2.trans_lt hτ₁.2⟩ ⟨hp₂.1, hp₂.2.trans_lt hτ₁.2⟩ hp
  exact ((strictMonoOn_phiRight hμ hμβ hconv hs_lo).lt_iff_lt h1.1 h2.1).mp hlt

/-- `α` is continuous on `[0, τ₁]`. -/
theorem continuousOn_alphaParam_low :
    ContinuousOn (alphaParam μ s β φ) (Icc 0 (tauOne μ s β φ)) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  exact continuousOn_of_strictMonoOn_comp
    ((strictMonoOn_phiRight hμ hμβ hconv hs_lo).mono
      (fun x hx ↦ ⟨hτ₂.1.trans_le hx.1, hx.2⟩))
    ((continuousOn_phiLeft hμβ.le hcont).mono
      (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hτ₁.2⟩))
    (fun _ hp ↦ alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp)
    (fun _ hp ↦ phiRight_alphaParam_low hμ hμβ hconv hcont hs_lo hs_hi hp)

private theorem alphaParam_spec_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) :
    alphaParam μ s β φ p ∈ Ico 0 μ ∧
      phiLeft μ s φ (alphaParam μ s β φ p) = phiRight μ s φ p := by
  have hτ₁ := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hμp : μ < p := hτ₂.1.1.trans_le hp.1
  have hmonoR := (strictMonoOn_phiRight hμ hμβ hconv hs_lo).monotoneOn
  have hlo : phiLeft μ s φ 0 ≤ phiRight μ s φ p := by
    rw [← phiRight_tauTwo hμ hμβ hcont hs_lo hs_hi]
    exact hmonoR ⟨hτ₂.1.1, hτ₂.1.2.le⟩ ⟨hμp, hp.2⟩ hp.1
  have hhi : phiRight μ s φ p ≤ phiLeft μ s φ (tauOne μ s β φ) := by
    rw [hτ₁.2]
    exact hmonoR ⟨hμp, hp.2⟩ ⟨hμβ, le_rfl⟩ hp.2
  have hsub : Icc 0 (tauOne μ s β φ) ⊆ Ico 0 μ := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hτ₁.1.2⟩
  have hc : ContinuousOn (phiLeft μ s φ) (Icc 0 (tauOne μ s β φ)) :=
    (continuousOn_phiLeft hμβ.le hcont).mono hsub
  rcases intermediate_value_Icc hτ₁.1.1.le hc ⟨hlo, hhi⟩ with ⟨a, ha, ha_eq⟩
  have hex : ∃ x, x ∈ Ico 0 μ ∧ phiLeft μ s φ x = phiRight μ s φ p := ⟨a, hsub ha, ha_eq⟩
  rw [alphaParam_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hμp.le))]
  exact Classical.epsilon_spec hex

/-- For `p ∈ [τ₂, β]`, the partner point `α(p)` lies in `[0, τ₁]`. -/
theorem alphaParam_mem_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) :
    alphaParam μ s β φ p ∈ Icc 0 (tauOne μ s β φ) := by
  have hspec := alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi hp
  have hτ₁ := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hle : phiLeft μ s φ (alphaParam μ s β φ p) ≤ phiLeft μ s φ (tauOne μ s β φ) := by
    rw [hspec.2, hτ₁.2]
    exact (strictMonoOn_phiRight hμ hμβ hconv hs_lo).monotoneOn
      ⟨hτ₂.1.1.trans_le hp.1, hp.2⟩ ⟨hμβ, le_rfl⟩ hp.2
  exact ⟨hspec.1.1, ((strictMonoOn_phiLeft hμ hμβ hconv hs_lo).le_iff_le
    hspec.1 ⟨hτ₁.1.1.le, hτ₁.1.2⟩).mp hle⟩

/-- Slope identity `phiLeft μ s φ (α(p)) = phiRight μ s φ p` on the high branch `p ∈ [τ₂, β]`. -/
theorem phiLeft_alphaParam_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) :
    phiLeft μ s φ (alphaParam μ s β φ p) = phiRight μ s φ p :=
  (alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi hp).2

/-- Two-point dispersion moment identity satisfied by `α(p)` for `p ∈ [τ₂, β]`. -/
theorem alphaParam_eq_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) :
    φ (alphaParam μ s β φ p) * ((μ - p) / (alphaParam μ s β φ p - p)) +
      φ p * ((alphaParam μ s β φ p - μ) / (alphaParam μ s β φ p - p)) = s := by
  have hspec := alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi hp
  exact (twoPoint_moment_eq_iff_high hspec.1.2
    ((tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi).1.trans_le hp.1)).mpr hspec.2

/-- Uniqueness of `α(p)` on `[0, μ)` for `p ∈ [τ₂, β]`. -/
theorem alphaParam_unique_high {p a : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) (ha : a ∈ Ico 0 μ)
    (heq : φ a * ((μ - p) / (a - p)) + φ p * ((a - μ) / (a - p)) = s) :
    a = alphaParam μ s β φ p := by
  have hspec := alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi hp
  have hμp : μ < p := (tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi).1.trans_le hp.1
  have hslope := (twoPoint_moment_eq_iff_high ha.2 hμp).mp heq
  exact (strictMonoOn_phiLeft hμ hμβ hconv hs_lo).injOn ha hspec.1 (hslope.trans hspec.2.symm)

/-- Boundary value `α(τ₂) = 0`. -/
theorem alphaParam_tauTwo : alphaParam μ s β φ (tauTwo μ s β φ) = 0 := by
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hspec := alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi ⟨le_rfl, hτ₂.2.le⟩
  exact (strictMonoOn_phiLeft hμ hμβ hconv hs_lo).injOn hspec.1 ⟨le_rfl, hμ⟩
    (hspec.2.trans (phiRight_tauTwo hμ hμβ hcont hs_lo hs_hi))

/-- Boundary value `α(β) = τ₁`. -/
theorem alphaParam_beta : alphaParam μ s β φ β = tauOne μ s β φ := by
  have hτ₁ := tauOne_spec hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hspec := alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi ⟨hτ₂.2.le, le_rfl⟩
  exact (strictMonoOn_phiLeft hμ hμβ hconv hs_lo).injOn hspec.1 ⟨hτ₁.1.1.le, hτ₁.1.2⟩
    (hspec.2.trans hτ₁.2.symm)

/-- `α` is strictly increasing on `[τ₂, β]`. -/
theorem strictMonoOn_alphaParam_high :
    StrictMonoOn (alphaParam μ s β φ) (Icc (tauTwo μ s β φ) β) := by
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  intro p₁ hp₁ p₂ hp₂ hp
  have h1 := alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi hp₁
  have h2 := alphaParam_spec_high hμ hμβ hconv hcont hs_lo hs_hi hp₂
  have hlt : phiLeft μ s φ (alphaParam μ s β φ p₁) < phiLeft μ s φ (alphaParam μ s β φ p₂) := by
    rw [h1.2, h2.2]
    exact strictMonoOn_phiRight hμ hμβ hconv hs_lo
      ⟨hτ₂.1.trans_le hp₁.1, hp₁.2⟩ ⟨hτ₂.1.trans_le hp₂.1, hp₂.2⟩ hp
  exact ((strictMonoOn_phiLeft hμ hμβ hconv hs_lo).lt_iff_lt h1.1 h2.1).mp hlt

/-- `α` is continuous on `[τ₂, β]`. -/
theorem continuousOn_alphaParam_high :
    ContinuousOn (alphaParam μ s β φ) (Icc (tauTwo μ s β φ) β) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  exact continuousOn_of_strictMonoOn_comp
    ((strictMonoOn_phiLeft hμ hμβ hconv hs_lo).mono
      (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hτ₁.2⟩))
    ((continuousOn_phiRight hμ.le hcont).mono
      (fun x hx ↦ ⟨hτ₂.1.trans_le hx.1, hx.2⟩))
    (fun _ hp ↦ alphaParam_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp)
    (fun _ hp ↦ phiLeft_alphaParam_high hμ hμβ hconv hcont hs_lo hs_hi hp)

end ThresholdsAndAlpha

/-! ### Two-Point Probability Weights and Distribution Family -/

/-- Probability mass `v_p(p) = (α(p) - μ) / (α(p) - p)` placed at `p` in the two-point family. -/
noncomputable def vP (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (alphaParam μ s β φ p - μ) / (alphaParam μ s β φ p - p)

lemma vP_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    vP μ s β φ p = (alphaParam μ s β φ p - μ) / (alphaParam μ s β φ p - p) := by rfl

/-- Probability mass `v_α(p) = (μ - p) / (α(p) - p)` placed at `α(p)` in the two-point family. -/
noncomputable def vAlpha (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (μ - p) / (alphaParam μ s β φ p - p)

lemma vAlpha_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    vAlpha μ s β φ p = (μ - p) / (alphaParam μ s β φ p - p) := by rfl

/-- Parametric two-point distribution `P^*_2(p)` supported on `{p, α(p)}`. -/
noncomputable def twoPointDist (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : Measure ℝ :=
  twoPointMeasure p (alphaParam μ s β φ p) (vP μ s β φ p) (vAlpha μ s β φ p)

lemma twoPointDist_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    twoPointDist μ s β φ p =
      twoPointMeasure p (alphaParam μ s β φ p) (vP μ s β φ p) (vAlpha μ s β φ p) := by rfl

/-- The two-point weights `v_p(p)` and `v_α(p)` sum to `1` whenever `α(p) ≠ p`. -/
theorem vP_add_vAlpha {μ s β p : ℝ} {φ : ℝ → ℝ} (hne : alphaParam μ s β φ p ≠ p) :
    vP μ s β φ p + vAlpha μ s β φ p = 1 := by
  rw [vP_def, vAlpha_def, ← add_div,
    show (alphaParam μ s β φ p - μ) + (μ - p) = alphaParam μ s β φ p - p by ring,
    div_self (sub_ne_zero.mpr hne)]

section TwoPointProperties

variable {μ s β : ℝ} {φ : ℝ → ℝ}
  (hμ : 0 < μ) (hμβ : μ < β)
  (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hcont : ContinuousOn φ (Icc 0 β))
  (hs_lo : φ μ < s) (hs_hi : (s - φ 0) / μ < (φ β - φ 0) / β)

include hμ hμβ hconv hcont hs_lo hs_hi

/-- Strict positivity of `v_p(p)` on the low branch `p ∈ [0, τ₁]`. -/
theorem vP_pos_low {p : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) : 0 < vP μ s β φ p := by
  have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [vP_def]
  exact div_pos (by linarith [hα.1, hτ₂.1]) (by linarith [hp.2, hτ₁.2, hα.1, hτ₂.1])

/-- Strict positivity of `v_α(p)` on the low branch `p ∈ [0, τ₁]`. -/
theorem vAlpha_pos_low {p : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) : 0 < vAlpha μ s β φ p := by
  have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [vAlpha_def]
  exact div_pos (by linarith [hp.2, hτ₁.2]) (by linarith [hp.2, hτ₁.2, hα.1, hτ₂.1])

/-- Strict positivity of `v_p(p)` on the high branch `p ∈ [τ₂, β]`. -/
theorem vP_pos_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) : 0 < vP μ s β φ p := by
  have hα := alphaParam_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [vP_def]
  exact div_pos_of_neg_of_neg (by linarith [hα.2, hτ₁.2]) (by linarith [hα.2, hτ₁.2, hp.1, hτ₂.1])

/-- Strict positivity of `v_α(p)` on the high branch `p ∈ [τ₂, β]`. -/
theorem vAlpha_pos_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) : 0 < vAlpha μ s β φ p := by
  have hα := alphaParam_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [vAlpha_def]
  exact div_pos_of_neg_of_neg (by linarith [hp.1, hτ₂.1]) (by linarith [hα.2, hτ₁.2, hp.1, hτ₂.1])

/-- Membership of the low-branch two-point distribution `twoPointDist μ s β φ p` in
`ambiguitySet μ s β φ` for `p ∈ [0, τ₁]`. -/
theorem twoPointDist_mem_low {p : ℝ} (hp : p ∈ Icc 0 (tauOne μ s β φ)) :
    twoPointDist μ s β φ p ∈ ambiguitySet μ s β φ := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp
  have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi hp
  have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi hp
  have hne : alphaParam μ s β φ p ≠ p := by linarith [hp.2, hτ₁.2, hα.1, hτ₂.1]
  rw [twoPointDist_def, mem_ambiguitySet_iff]
  refine ⟨isProbabilityMeasure_twoPointMeasure hvp.le hvα.le (vP_add_vAlpha hne),
    twoPointMeasure_compl_Icc_eq_zero ⟨hp.1, hp.2.trans (hτ₁.2.le.trans hμβ.le)⟩
      ⟨hμ.le.trans (hτ₂.1.le.trans hα.1), hα.2⟩,
    integrable_twoPointMeasure _ _ _ _ φ, ?_, ?_⟩
  · rw [integral_twoPointMeasure hvp.le hvα.le (fun x ↦ x), vP_def, vAlpha_def]
    field_simp [sub_ne_zero.mpr hne]
    ring
  · rw [integral_twoPointMeasure hvp.le hvα.le φ, vP_def, vAlpha_def]
    linarith [alphaParam_eq_low hμ hμβ hconv hcont hs_lo hs_hi hp]

/-- Membership of the high-branch two-point distribution `twoPointDist μ s β φ p` in
`ambiguitySet μ s β φ` for `p ∈ [τ₂, β]`. -/
theorem twoPointDist_mem_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) :
    twoPointDist μ s β φ p ∈ ambiguitySet μ s β φ := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hα := alphaParam_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp
  have hvp := vP_pos_high hμ hμβ hconv hcont hs_lo hs_hi hp
  have hvα := vAlpha_pos_high hμ hμβ hconv hcont hs_lo hs_hi hp
  have hne : alphaParam μ s β φ p ≠ p := by linarith [hα.2, hτ₁.2, hp.1, hτ₂.1]
  rw [twoPointDist_def, mem_ambiguitySet_iff]
  refine ⟨isProbabilityMeasure_twoPointMeasure hvp.le hvα.le (vP_add_vAlpha hne),
    twoPointMeasure_compl_Icc_eq_zero ⟨hμ.le.trans (hτ₂.1.le.trans hp.1), hp.2⟩
      ⟨hα.1, hα.2.trans (hτ₁.2.le.trans hμβ.le)⟩,
    integrable_twoPointMeasure _ _ _ _ φ, ?_, ?_⟩
  · rw [integral_twoPointMeasure hvp.le hvα.le (fun x ↦ x), vP_def, vAlpha_def]
    field_simp [sub_ne_zero.mpr hne]
    ring
  · rw [integral_twoPointMeasure hvp.le hvα.le φ, vP_def, vAlpha_def]
    linarith [alphaParam_eq_high hμ hμβ hconv hcont hs_lo hs_hi hp]

/-- Continuity of `v_α(p)` on `[0, τ₁]`. -/
theorem continuousOn_vAlpha_low :
    ContinuousOn (vAlpha μ s β φ) (Icc 0 (tauOne μ s β φ)) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hcα := continuousOn_alphaParam_low hμ hμβ hconv hcont hs_lo hs_hi
  refine (continuousOn_const.sub continuousOn_id).div (hcα.sub continuousOn_id) fun p hp ↦ ?_
  have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp
  linarith [hp.2, hτ₁.2, hα.1, hτ₂.1]

/-- Continuity of `v_p(p)` on `[τ₂, β]`. -/
theorem continuousOn_vP_high :
    ContinuousOn (vP μ s β φ) (Icc (tauTwo μ s β φ) β) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hcα := continuousOn_alphaParam_high hμ hμβ hconv hcont hs_lo hs_hi
  refine (hcα.sub continuousOn_const).div (hcα.sub continuousOn_id) fun p hp ↦ ?_
  have hα := alphaParam_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp
  linarith [hα.2, hτ₁.2, hp.1, hτ₂.1]

end TwoPointProperties

/-! ### Three-Point Weights, Non-Negativity, and Distribution Family -/

/-- Common denominator `β(φ(0) - φ(p)) + p(φ(β) - φ(0))` of the three-point weights on
`{0, p, β}`. -/
noncomputable def threePointDenom (β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  β * (φ 0 - φ p) + p * (φ β - φ 0)

lemma threePointDenom_def (β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    threePointDenom β φ p = β * (φ 0 - φ p) + p * (φ β - φ 0) := by rfl

/-- Three-point probability weight `w_0(p)` placed at `0`. -/
noncomputable def wZero (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (s * (β - p) + (μ - β) * φ p + (p - μ) * φ β) / threePointDenom β φ p

lemma wZero_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    wZero μ s β φ p =
      (s * (β - p) + (μ - β) * φ p + (p - μ) * φ β) / threePointDenom β φ p := by rfl

/-- Three-point probability weight `w_p(p)` placed at `p`. -/
noncomputable def wP (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (β * (φ 0 - s) + μ * (φ β - φ 0)) / threePointDenom β φ p

lemma wP_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    wP μ s β φ p = (β * (φ 0 - s) + μ * (φ β - φ 0)) / threePointDenom β φ p := by rfl

/-- Three-point probability weight `w_β(p)` placed at `β`. -/
noncomputable def wBeta (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (μ * (φ 0 - φ p) - p * (φ 0 - s)) / threePointDenom β φ p

lemma wBeta_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    wBeta μ s β φ p = (μ * (φ 0 - φ p) - p * (φ 0 - s)) / threePointDenom β φ p := by rfl

/-- Parametric three-point distribution `P^*_3(p)` supported on `{0, p, β}`. -/
noncomputable def threePointDist (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : Measure ℝ :=
  threePointMeasure 0 p β (wZero μ s β φ p) (wP μ s β φ p) (wBeta μ s β φ p)

lemma threePointDist_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    threePointDist μ s β φ p =
      threePointMeasure 0 p β (wZero μ s β φ p) (wP μ s β φ p) (wBeta μ s β φ p) := by rfl

/-- Strict positivity of the three-point denominator on `(0, β)` by strict convexity of `φ`. -/
theorem threePointDenom_pos {β p : ℝ} {φ : ℝ → ℝ} (hp0 : 0 < p) (hpβ : p < β)
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) :
    0 < threePointDenom β φ p := by
  have hβ : 0 < β := hp0.trans hpβ
  have hsec := hconv.secant_strict_mono_aux1 ⟨le_rfl, hβ.le⟩ ⟨hβ.le, le_rfl⟩ hp0 hpβ
  rw [threePointDenom_def]
  linarith

/-- Normalization identity `w_0(p) + w_p(p) + w_β(p) = 1`. -/
theorem wZero_add_wP_add_wBeta {μ s β p : ℝ} {φ : ℝ → ℝ}
    (hden : threePointDenom β φ p ≠ 0) :
    wZero μ s β φ p + wP μ s β φ p + wBeta μ s β φ p = 1 := by
  rw [wZero_def, wP_def, wBeta_def]
  field_simp [hden]
  rw [threePointDenom_def]
  ring

/-- First-moment identity `p * w_p(p) + β * w_β(p) = μ`. -/
theorem wP_mul_add_wBeta_mul {μ s β p : ℝ} {φ : ℝ → ℝ}
    (hden : threePointDenom β φ p ≠ 0) :
    p * wP μ s β φ p + β * wBeta μ s β φ p = μ := by
  rw [wP_def, wBeta_def]
  field_simp [hden]
  rw [threePointDenom_def]
  ring

/-- Dispersion-moment identity `φ(0) w_0(p) + φ(p) w_p(p) + φ(β) w_β(p) = s`. -/
theorem wZero_phi_add_wP_phi_add_wBeta_phi {μ s β p : ℝ} {φ : ℝ → ℝ}
    (hden : threePointDenom β φ p ≠ 0) :
    φ 0 * wZero μ s β φ p + φ p * wP μ s β φ p + φ β * wBeta μ s β φ p = s := by
  rw [wZero_def, wP_def, wBeta_def]
  field_simp [hden]
  rw [threePointDenom_def]
  ring

section ThreePointProperties

variable {μ s β : ℝ} {φ : ℝ → ℝ}
  (hμ : 0 < μ) (hμβ : μ < β)
  (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hcont : ContinuousOn φ (Icc 0 β))
  (hs_lo : φ μ < s) (hs_hi : (s - φ 0) / μ < (φ β - φ 0) / β)

include hμ hμβ hconv hcont hs_lo hs_hi

omit hcont hs_lo in
/-- Strict positivity of `w_p(p)` on `(0, β)`. -/
theorem wP_pos {p : ℝ} (hp0 : 0 < p) (hpβ : p < β) : 0 < wP μ s β φ p := by
  have hmul := (div_lt_div_iff₀ hμ (hμ.trans hμβ)).mp hs_hi
  rw [wP_def]
  exact div_pos (by linarith) (threePointDenom_pos hp0 hpβ hconv)

/-- Strict positivity of `w_β(p)` on `(0, τ₂)`. -/
theorem wBeta_pos_of_lt_tauTwo {p : ℝ} (hp0 : 0 < p) (hpτ : p < tauTwo μ s β φ) :
    0 < wBeta μ s β φ p := by
  have hτ₂ := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hpβ : p < β := hpτ.trans hτ₂.1.2
  have hlt : (φ p - φ 0) / p < (φ (tauTwo μ s β φ) - φ 0) / tauTwo μ s β φ :=
    strictMonoOn_originSlope_Icc hconv ⟨hp0, hpβ.le⟩ ⟨hμ.trans hτ₂.1.1, hτ₂.1.2.le⟩ hpτ
  rw [← hτ₂.2, div_lt_div_iff₀ hp0 hμ] at hlt
  rw [wBeta_def]
  exact div_pos (by linarith) (threePointDenom_pos hp0 hpβ hconv)

/-- Non-negativity of all three weights `w_0(p), w_p(p), w_β(p)` for `p ∈ [τ₁, τ₂]`. -/
theorem threePointWeights_nonneg {p : ℝ} (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :
    0 ≤ wZero μ s β φ p ∧ 0 ≤ wP μ s β φ p ∧ 0 ≤ wBeta μ s β φ p := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hp0 : 0 < p := hτ₁.1.trans_le hp.1
  have hpβ : p < β := hp.2.trans_lt hτ₂.1.2
  have hden : 0 < threePointDenom β φ p := threePointDenom_pos hp0 hpβ hconv
  refine ⟨?_, (wP_pos hμ hμβ hconv hs_hi hp0 hpβ).le, ?_⟩
  · rw [wZero_def]
    refine div_nonneg ?_ hden.le
    have hβ : 0 < β := hμ.trans hμβ
    have hβτ₁ : 0 < β - tauOne μ s β φ := by linarith [hτ₁.2]
    have hβp : 0 < β - p := sub_pos.mpr hpβ
    have hslope : (φ β - φ (tauOne μ s β φ)) / (β - tauOne μ s β φ) ≤ (φ β - φ p) / (β - p) := by
      rcases hp.1.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hconv.secant_strict_mono_aux3
          ⟨hτ₁.1.le, hτ₁.2.le.trans hμβ.le⟩ ⟨hβ.le, le_rfl⟩ hlt hpβ).le
    have hmul := mul_le_mul_of_nonneg_left hslope (sub_pos.mpr hμβ).le
    have hs_id : φ β - (β - μ) * ((φ β - φ (tauOne μ s β φ)) / (β - tauOne μ s β φ)) = s := by
      calc φ β - (β - μ) * ((φ β - φ (tauOne μ s β φ)) / (β - tauOne μ s β φ))
          = φ (tauOne μ s β φ) * ((β - μ) / (β - tauOne μ s β φ)) +
              φ β * ((μ - tauOne μ s β φ) / (β - tauOne μ s β φ)) := by
            field_simp [hβτ₁.ne']
            ring
        _ = s := tauOne_eq hμ hμβ hcont hs_lo hs_hi
    have hnum_id : s * (β - p) + (μ - β) * φ p + (p - μ) * φ β =
        (β - p) * (s - (φ β - (β - μ) * ((φ β - φ p) / (β - p)))) := by
      field_simp [hβp.ne']
      ring
    rw [hnum_id]
    exact mul_nonneg hβp.le (by linarith)
  · rcases hp.2.eq_or_lt with rfl | hlt
    · rw [wBeta_def]
      have hmul := (div_eq_div_iff hμ.ne' (hμ.trans hτ₂.1.1).ne').mp hτ₂.2
      rw [show μ * (φ 0 - φ (tauTwo μ s β φ)) - tauTwo μ s β φ * (φ 0 - s) = 0 by linarith,
        zero_div]
    · exact (wBeta_pos_of_lt_tauTwo hμ hμβ hconv hcont hs_lo hs_hi hp0 hlt).le

/-- Membership of the three-point distribution `threePointDist μ s β φ p` in
`ambiguitySet μ s β φ` for `p ∈ [τ₁, τ₂]`. -/
theorem threePointDist_mem_ambiguitySet {p : ℝ}
    (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :
    threePointDist μ s β φ p ∈ ambiguitySet μ s β φ := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hp0 : 0 < p := hτ₁.1.trans_le hp.1
  have hpβ : p < β := hp.2.trans_lt hτ₂.2
  have hβ : 0 < β := hμ.trans hμβ
  have hden : threePointDenom β φ p ≠ 0 := (threePointDenom_pos hp0 hpβ hconv).ne'
  rcases threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi hp with ⟨hw0, hwp, hwβ⟩
  rw [threePointDist_def, mem_ambiguitySet_iff]
  refine ⟨isProbabilityMeasure_threePointMeasure hw0 hwp hwβ (wZero_add_wP_add_wBeta hden),
    threePointMeasure_compl_Icc_eq_zero ⟨le_rfl, hβ.le⟩ ⟨hp0.le, hpβ.le⟩ ⟨hβ.le, le_rfl⟩,
    integrable_threePointMeasure _ _ _ _ _ _ φ, ?_, ?_⟩
  · rw [integral_threePointMeasure hw0 hwp hwβ (fun x ↦ x)]
    linarith [wP_mul_add_wBeta_mul (μ := μ) (s := s) hden]
  · rw [integral_threePointMeasure hw0 hwp hwβ φ]
    linarith [wZero_phi_add_wP_phi_add_wBeta_phi (μ := μ) (s := s) hden]

omit hconv in
private theorem continuousOn_threePointDenom :
    ContinuousOn (threePointDenom β φ) (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hsub : Icc (tauOne μ s β φ) (tauTwo μ s β φ) ⊆ Icc 0 β :=
    fun x hx ↦ ⟨hτ₁.1.le.trans hx.1, hx.2.trans hτ₂.2.le⟩
  exact (continuousOn_const.mul (continuousOn_const.sub (hcont.mono hsub))).add
    (continuousOn_id.mul continuousOn_const)

/-- Continuity of `w_0(p)` on `[τ₁, τ₂]`. -/
theorem continuousOn_wZero :
    ContinuousOn (wZero μ s β φ) (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hsub : Icc (tauOne μ s β φ) (tauTwo μ s β φ) ⊆ Icc 0 β :=
    fun x hx ↦ ⟨hτ₁.1.le.trans hx.1, hx.2.trans hτ₂.2.le⟩
  have hnum : ContinuousOn (fun p ↦ s * (β - p) + (μ - β) * φ p + (p - μ) * φ β)
      (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :=
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
      (continuousOn_const.mul (hcont.mono hsub))).add
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
  refine hnum.div (continuousOn_threePointDenom hμ hμβ hcont hs_lo hs_hi) fun p hp ↦ ?_
  exact (threePointDenom_pos (hτ₁.1.trans_le hp.1) (hp.2.trans_lt hτ₂.2) hconv).ne'

/-- Continuity of `w_p(p)` on `[τ₁, τ₂]`. -/
theorem continuousOn_wP :
    ContinuousOn (wP μ s β φ) (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  refine continuousOn_const.div (continuousOn_threePointDenom hμ hμβ hcont hs_lo hs_hi)
    fun p hp ↦ ?_
  exact (threePointDenom_pos (hτ₁.1.trans_le hp.1) (hp.2.trans_lt hτ₂.2) hconv).ne'

/-- Continuity of `w_β(p)` on `[τ₁, τ₂]`. -/
theorem continuousOn_wBeta :
    ContinuousOn (wBeta μ s β φ) (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hsub : Icc (tauOne μ s β φ) (tauTwo μ s β φ) ⊆ Icc 0 β :=
    fun x hx ↦ ⟨hτ₁.1.le.trans hx.1, hx.2.trans hτ₂.2.le⟩
  have hnum : ContinuousOn (fun p ↦ μ * (φ 0 - φ p) - p * (φ 0 - s))
      (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :=
    (continuousOn_const.mul (continuousOn_const.sub (hcont.mono hsub))).sub
      (continuousOn_id.mul continuousOn_const)
  refine hnum.div (continuousOn_threePointDenom hμ hμβ hcont hs_lo hs_hi) fun p hp ↦ ?_
  exact (threePointDenom_pos (hτ₁.1.trans_le hp.1) (hp.2.trans_lt hτ₂.2) hconv).ne'

omit hconv in
/-- Endpoint value `w_0(τ₁) = 0`. -/
theorem wZero_tauOne : wZero μ s β φ (tauOne μ s β φ) = 0 := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hβτ₁ : 0 < β - tauOne μ s β φ := by linarith [hτ₁.2]
  have hmul := congrArg (· * (β - tauOne μ s β φ)) (tauOne_eq hμ hμβ hcont hs_lo hs_hi)
  field_simp [hβτ₁.ne'] at hmul
  rw [wZero_def, show s * (β - tauOne μ s β φ) + (μ - β) * φ (tauOne μ s β φ) +
    (tauOne μ s β φ - μ) * φ β = 0 by linarith, zero_div]

/-- Endpoint value `w_p(τ₁) + w_β(τ₁) = 1`. -/
theorem wP_add_wBeta_tauOne :
    wP μ s β φ (tauOne μ s β φ) + wBeta μ s β φ (tauOne μ s β φ) = 1 := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hden := (threePointDenom_pos hτ₁.1 (hτ₁.2.trans hμβ) hconv).ne'
  have hsum := wZero_add_wP_add_wBeta (μ := μ) (s := s) hden
  rw [wZero_tauOne hμ hμβ hcont hs_lo hs_hi, zero_add] at hsum
  exact hsum

/-- Endpoint matching `w_β(τ₁) = v_α(τ₁)`. -/
theorem wBeta_tauOne :
    wBeta μ s β φ (tauOne μ s β φ) = vAlpha μ s β φ (tauOne μ s β φ) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hden := (threePointDenom_pos hτ₁.1 (hτ₁.2.trans hμβ) hconv).ne'
  have hsum := wP_add_wBeta_tauOne hμ hμβ hconv hcont hs_lo hs_hi
  have hmean := wP_mul_add_wBeta_mul (μ := μ) (s := s) hden
  have hβτ₁ : 0 < β - tauOne μ s β φ := by linarith [hτ₁.2]
  rw [vAlpha_def, alphaParam_tauOne hμ hμβ hconv hcont hs_lo hs_hi, eq_div_iff hβτ₁.ne']
  nlinarith

omit hconv in
/-- Endpoint value `w_β(τ₂) = 0`. -/
theorem wBeta_tauTwo : wBeta μ s β φ (tauTwo μ s β φ) = 0 := by
  have hτ₂ := tauTwo_spec hμ hμβ hcont hs_lo hs_hi
  have hmul := (div_eq_div_iff hμ.ne' (hμ.trans hτ₂.1.1).ne').mp hτ₂.2
  rw [wBeta_def, show μ * (φ 0 - φ (tauTwo μ s β φ)) - tauTwo μ s β φ * (φ 0 - s) = 0 by linarith,
    zero_div]

/-- Endpoint value `v_p(τ₂) = μ / τ₂`. -/
theorem vP_tauTwo : vP μ s β φ (tauTwo μ s β φ) = μ / tauTwo μ s β φ := by
  rw [vP_def, alphaParam_tauTwo hμ hμβ hconv hcont hs_lo hs_hi, zero_sub, zero_sub,
    neg_div_neg_eq]

/-- Endpoint matching `w_p(τ₂) + w_β(τ₂) = v_p(τ₂)`. -/
theorem wP_add_wBeta_tauTwo :
    wP μ s β φ (tauTwo μ s β φ) + wBeta μ s β φ (tauTwo μ s β φ) =
      vP μ s β φ (tauTwo μ s β φ) := by
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂_pos : 0 < tauTwo μ s β φ := hμ.trans hτ₂.1
  have hden := (threePointDenom_pos hτ₂_pos hτ₂.2 hconv).ne'
  have hmean := wP_mul_add_wBeta_mul (μ := μ) (s := s) hden
  have hwβ := wBeta_tauTwo hμ hμβ hcont hs_lo hs_hi
  rw [hwβ, mul_zero, add_zero] at hmean
  rw [hwβ, add_zero, vP_tauTwo hμ hμβ hconv hcont hs_lo hs_hi, eq_div_iff hτ₂_pos.ne']
  linarith

end ThreePointProperties

end Papers.arxiv_2509_06619
