module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Bell Pan, Damon L. Woodard,
   "Efficient Generalization via Multimodal Co-Training under Data Scarcity and Distribution
   Shift", arXiv:2510.07509 (v1), https://arxiv.org/abs/2510.07509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07509.Convergence
public import Papers.arxiv_2510_07509.Benefit

import Mathlib.Tactic

/-!
# Two-Sample Uniform Concentration for Multimodal Co-Training (`arXiv:2510.07509v1`)

Formalization of the mixture-risk reduction identity (`\label{prop:gamma}`, proof lines
615–622) and the two-sample VC and Hoeffding uniform concentration bounds for Theorem 3.7
(`\label{theo2}`, compiled lines 317–325 and 636–650) of Tianyu Bell Pan and Damon L. Woodard,
*Efficient Generalization via Multimodal Co-Training under Data Scarcity and Distribution Shift*,
`arXiv:2510.07509v1`.

## Main declarations

- `Papers.«arxiv-2510.07509».viewOneError_sub_mixtureMeasure_eq`: one-step mixture-risk reduction
  identity from the proof of Proposition 3.6 (`\label{prop:gamma}`).
- `Papers.«arxiv-2510.07509».disagreementEventClass`,
  `Papers.«arxiv-2510.07509».disagreementEventClass_def`,
  `Papers.«arxiv-2510.07509».mem_disagreementEventClass_iff`,
  `Papers.«arxiv-2510.07509».countable_disagreementEventClass`,
  `Papers.«arxiv-2510.07509».card_tupleTrace_disagreementEventClass_le`: inter-view disagreement
  event class, countability transfer, and Sauer–Shelah growth bound $(N_U + 1)^{d_1 + d_2}$.
- `Papers.«arxiv-2510.07509».exists_vc_labeled_uniform_bound`,
  `Papers.«arxiv-2510.07509».exists_vc_labeled_uniform_bound_div`: finite-sample VC uniform
  generalization bounds on labeled samples in $\ln(N_L + 1)$ and $\ln(N_L / d_{\mathrm{eff}})$
  forms.
- `Papers.«arxiv-2510.07509».exists_unlabeled_disagreement_uniform_bound`,
  `Papers.«arxiv-2510.07509».cotraining_two_sample_uniform_concentration`: uniform disagreement
  concentration on unlabeled samples and joint two-sample uniform concentration with
  $\Gamma$-stability.

## Source correspondence

- `templateArxiv.tex`, Section 3.3 (`\label{prop:gamma}`,
  `\label{theo2}`, lines 317–325 and 615–650).

## Source notes

See `Papers/arxiv-2510.07509/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2510.07509/Errata.lean` for statement discrepancies in Theorem 3.7 (`\label{theo2}`),
including the semi-supervised sample ratio condition $N_L \le N_U$ absorbed into
`exists_unlabeled_disagreement_uniform_bound` and `cotraining_two_sample_uniform_concentration`.
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Mixture-Risk Reduction Identity -/

/-- Mixture-risk reduction identity from the proof of Proposition 3.6 (lines 615–622):
under `mixtureMeasure P h₂ (unlabeledFraction N_L N_U)`, the one-step error reduction
`viewOneError P h₁ - viewOneError (mixtureMeasure P h₂ η) h₁` equals
`η * (viewOneError P h₁ - disagreementRate P h₁ h₂)`. -/
theorem viewOneError_sub_mixtureMeasure_eq {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsFiniteMeasure P] {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (N_L N_U : ℕ) :
    viewOneError P h₁ - viewOneError (mixtureMeasure P h₂ (unlabeledFraction N_L N_U)) h₁ =
      unlabeledFraction N_L N_U * (viewOneError P h₁ - disagreementRate P h₁ h₂) := by
  rw [viewOneError_mixtureMeasure_decomp P hh₁ hh₂
    (unlabeledFraction_nonneg N_L N_U) (unlabeledFraction_le_one N_L N_U)]
  ring

/-! ### 2. Two-Sample VC and Unlabeled Disagreement Uniform Concentration -/

section GeneralizationBound

/-- Family of inter-view disagreement events
$\{\mathrm{disagreementEvent}(h_1, h_2) : h_1 \in \mathcal{H}_1, h_2 \in \mathcal{H}_2\}$
on $\mathcal{X}_1 \times \mathcal{X}_2$. -/
def disagreementEventClass {X₁ X₂ : Type*} (ℋ₁ : Set (X₁ → Bool)) (ℋ₂ : Set (X₂ → Bool)) :
    Set (Set (X₁ × X₂)) :=
  { E | ∃ h₁ ∈ ℋ₁, ∃ h₂ ∈ ℋ₂, E = disagreementEvent h₁ h₂ }

/-- Definitional expansion of `disagreementEventClass`. -/
lemma disagreementEventClass_def {X₁ X₂ : Type*}
    (ℋ₁ : Set (X₁ → Bool)) (ℋ₂ : Set (X₂ → Bool)) :
    disagreementEventClass ℋ₁ ℋ₂ =
      { E | ∃ h₁ ∈ ℋ₁, ∃ h₂ ∈ ℋ₂, E = disagreementEvent h₁ h₂ } := rfl

/-- Membership characterization for `disagreementEventClass`. -/
@[simp, grind =]
theorem mem_disagreementEventClass_iff {X₁ X₂ : Type*}
    {ℋ₁ : Set (X₁ → Bool)} {ℋ₂ : Set (X₂ → Bool)} {E : Set (X₁ × X₂)} :
    E ∈ disagreementEventClass ℋ₁ ℋ₂ ↔
      ∃ h₁ ∈ ℋ₁, ∃ h₂ ∈ ℋ₂, E = disagreementEvent h₁ h₂ := Iff.rfl

/-- Countability transfers from $\mathcal{H}_1$ and $\mathcal{H}_2$ to
`disagreementEventClass ℋ₁ ℋ₂`. -/
theorem countable_disagreementEventClass {X₁ X₂ : Type*}
    {ℋ₁ : Set (X₁ → Bool)} {ℋ₂ : Set (X₂ → Bool)}
    (hcount₁ : ℋ₁.Countable) (hcount₂ : ℋ₂.Countable) :
    (disagreementEventClass ℋ₁ ℋ₂).Countable := by
  have heq : disagreementEventClass ℋ₁ ℋ₂ =
      (fun p : (X₁ → Bool) × (X₂ → Bool) ↦ disagreementEvent p.1 p.2) '' (ℋ₁ ×ˢ ℋ₂) := by
    ext E
    simp [mem_disagreementEventClass_iff, eq_comm]
  rw [heq]
  exact (hcount₁.prod hcount₂).image _

/-- Sauer–Shelah growth bound for `disagreementEventClass ℋ₁ ℋ₂`: on any unlabeled sample
$U : \mathrm{Fin}\ N_U \to \mathcal{X}_1 \times \mathcal{X}_2$, the trace size is bounded by
$(N_U + 1)^{d_1 + d_2}$. -/
theorem card_tupleTrace_disagreementEventClass_le {X₁ X₂ : Type*}
    {ℋ₁ : Set (X₁ → Bool)} {ℋ₂ : Set (X₂ → Bool)} {d₁ d₂ : ℕ}
    (hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) d₁) (hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {N_U : ℕ} (U : Fin N_U → X₁ × X₂) :
    (tupleTrace (disagreementEventClass ℋ₁ ℋ₂) U).card ≤ (N_U + 1) ^ (d₁ + d₂) := by
  classical
  let 𝒞₁ : Set (Set X₁) := viewOneSubsets ℋ₁
  let 𝒞₂ : Set (Set X₂) := viewTwoSubsets ℋ₂
  let x₁ : Fin N_U → X₁ := fun j ↦ (U j).1
  let x₂ : Fin N_U → X₂ := fun j ↦ (U j).2
  let combine : Finset (Fin N_U) × Finset (Fin N_U) → Finset (Fin N_U) :=
    fun p ↦ Finset.univ.filter fun j : Fin N_U ↦ (j ∈ p.1 ↔ j ∉ p.2)
  have hsub : tupleTrace (disagreementEventClass ℋ₁ ℋ₂) U ⊆
      ((tupleTrace 𝒞₁ x₁) ×ˢ (tupleTrace 𝒞₂ x₂)).image combine := by
    intro s hs
    obtain ⟨E, hE, hsE⟩ := mem_tupleTrace_iff.mp hs
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_disagreementEventClass_iff.mp hE
    let s₁ : Finset (Fin N_U) := Finset.univ.filter fun j : Fin N_U ↦ h₁ (x₁ j) = true
    let s₂ : Finset (Fin N_U) := Finset.univ.filter fun j : Fin N_U ↦ h₂ (x₂ j) = true
    have hs₁ : s₁ ∈ tupleTrace 𝒞₁ x₁ := by
      convert filter_mem_tupleTrace (mem_viewOneSubsets_iff.mpr ⟨h₁, hh₁, rfl⟩) x₁ using 2
      ext j
      simp [s₁]
    have hs₂ : s₂ ∈ tupleTrace 𝒞₂ x₂ := by
      convert filter_mem_tupleTrace (mem_viewTwoSubsets_iff.mpr ⟨h₂, hh₂, rfl⟩) x₂ using 2
      ext j
      simp [s₂]
    refine Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_product.mpr ⟨hs₁, hs₂⟩, ?_⟩
    ext j
    simp only [combine, s₁, s₂, x₁, x₂, Finset.mem_filter, Finset.mem_univ, true_and, hsE,
      mem_disagreementEvent_iff]
    cases h₁ (U j).1 <;> cases h₂ (U j).2 <;> decide
  have hcard1 : (tupleTrace 𝒞₁ x₁).card ≤ (N_U + 1) ^ d₁ := by
    simpa using hvc₁.card_tupleTrace_le_add_one_pow x₁
  have hcard2 : (tupleTrace 𝒞₂ x₂).card ≤ (N_U + 1) ^ d₂ := by
    simpa using hvc₂.card_tupleTrace_le_add_one_pow x₂
  calc (tupleTrace (disagreementEventClass ℋ₁ ℋ₂) U).card
      ≤ (((tupleTrace 𝒞₁ x₁) ×ˢ (tupleTrace 𝒞₂ x₂)).image combine).card :=
        Finset.card_le_card hsub
    _ ≤ ((tupleTrace 𝒞₁ x₁) ×ˢ (tupleTrace 𝒞₂ x₂)).card := Finset.card_image_le
    _ = (tupleTrace 𝒞₁ x₁).card * (tupleTrace 𝒞₂ x₂).card := Finset.card_product _ _
    _ ≤ (N_U + 1) ^ d₁ * (N_U + 1) ^ d₂ := Nat.mul_le_mul hcard1 hcard2
    _ = (N_U + 1) ^ (d₁ + d₂) := (pow_add (N_U + 1) d₁ d₂).symm

private lemma sqrt_add_sqrt_le_sqrt_two_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a + √b ≤ √(2 * (a + b)) := by
  have h1 : 0 ≤ √a + √b := add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have h2 : (√a + √b) ^ 2 ≤ 2 * (a + b) := by
    have hsq : (√a + √b) ^ 2 = a + b + 2 * √a * √b := by
      calc (√a + √b) ^ 2 = √a ^ 2 + √b ^ 2 + 2 * √a * √b := by ring
        _ = a + b + 2 * √a * √b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hamgm : 2 * √a * √b ≤ a + b := by
      nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  exact (Real.sqrt_sq h1).symm.trans_le (Real.sqrt_le_sqrt h2)

/-- **Uniform VC Generalization Bound on Labeled Samples** (general $N_L \ge 1, d_{\mathrm{eff}}
\ge 0$): with probability at least $1 - \delta / 2$ over $S \sim P^{\otimes N_L}$, every
$h \in \mathcal{H}$ satisfies
$|R_{0\text{–}1}(P, h) - \hat{R}_{N_L}(S, h)| \le
5\sqrt{\frac{d_{\mathrm{eff}} \ln(N_L + 1) + \ln(2/\delta)}{N_L}}$. -/
theorem exists_vc_labeled_uniform_bound {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {ℋ : Set (X₁ × X₂ → Bool)}
    (hcount : ℋ.Countable) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {d_eff : ℕ} (hvc : HasBoundedVCDim ℋ d_eff)
    {N_L : ℕ} (hN_L : 1 ≤ N_L) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ E_L : Set (Fin N_L → X₁ × X₂ × Bool),
      MeasurableSet E_L ∧
      1 - δ / 2 ≤ (Measure.pi fun _ : Fin N_L ↦ P).real E_L ∧
      ∀ S ∈ E_L, ∀ h ∈ ℋ,
        |trueError P h - empiricalError S h| ≤
          5 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ)) / (N_L : ℝ)) := by
  let 𝒞 : Set (Set (X₁ × X₂ × Bool)) := errorEventClass ℋ
  let ℱ : Set (X₁ × X₂ × Bool → ℝ) := indicatorClass 𝒞
  let μ : Measure (Fin N_L → X₁ × X₂ × Bool) := Measure.pi fun _ : Fin N_L ↦ P
  have hvc_err : HasVCDimLe 𝒞 d_eff := hasVCDimLe_errorEventClass hvc
  have hcount_err : 𝒞.Countable := countable_errorEventClass hcount
  have hmeas_err : ∀ C ∈ 𝒞, MeasurableSet C := by
    rintro C hC
    obtain ⟨h, hh, rfl⟩ := mem_errorEventClass_iff.mp hC
    exact measurableSet_errorEvent (hmeas h hh)
  have hℱ_count : ℱ.Countable := hcount_err.indicatorClass
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f :=
    fun _ hf ↦ measurable_of_mem_indicatorClass hmeas_err hf
  have hℱ_int : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
    (integrable_const (1 : ℝ)).mono' (hℱ_meas f hf).aestronglyMeasurable
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z))
  have hℱ_osc : ∀ f ∈ ℱ, ∀ a b : X₁ × X₂ × Bool, |f a - f b| ≤ 1 :=
    fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b
  have h2δ_gt_two : 2 < 2 / δ := by
    rw [lt_div_iff₀ hδ₀]
    linarith
  have hlog2δ_pos : 0 < Real.log (2 / δ) := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (2 / δ) := Real.log_le_log zero_lt_two h2δ_gt_two.le
  let t : ℝ := √(Real.log (2 / δ) / (2 * (N_L : ℝ)))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  let B : ℝ := 2 * √(2 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ)) + t
  let Bad : Set (Fin N_L → X₁ × X₂ × Bool) :=
    {S | B ≤ empiricalSupDiscrepancy P ℱ S}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_le measurable_const (measurable_empiricalSupDiscrepancy P hℱ_count hℱ_meas)
  have hBad_le : μ.real Bad ≤ δ / 2 := by
    refine (hvc_err.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le P hN_L
      hcount_err hmeas_err ht_nn).trans ?_
    have hNL_pos : (0 : ℝ) < (N_L : ℝ) := Nat.cast_pos.mpr hN_L
    have hsq : t ^ 2 = Real.log (2 / δ) / (2 * (N_L : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have hexp : -2 * (N_L : ℝ) * t ^ 2 = Real.log (δ / 2) := by
      rw [hsq, show Real.log (δ / 2) = -Real.log (2 / δ) by
        rw [← Real.log_inv, inv_div]]
      field_simp [hNL_pos.ne']
    rw [hexp, Real.exp_log (half_pos hδ₀)]
  refine ⟨Badᶜ, hBad_meas.compl, ?_, ?_⟩
  · change 1 - δ / 2 ≤ μ.real Badᶜ
    rw [measureReal_compl hBad_meas, probReal_univ]
    linarith
  · intro S hS h hh
    have : Nonempty (Fin N_L) := ⟨⟨0, hN_L⟩⟩
    have hnot : empiricalSupDiscrepancy P ℱ S < B := not_le.mp hS
    let f : X₁ × X₂ × Bool → ℝ := (errorEvent h).indicator (1 : X₁ × X₂ × Bool → ℝ)
    have hf_mem : f ∈ ℱ :=
      indicator_mem_indicatorClass (mem_errorEventClass_iff.mpr ⟨h, hh, rfl⟩)
    have hdisc : |trueError P h - empiricalError S h| ≤ empiricalSupDiscrepancy P ℱ S := by
      rw [abs_sub_comm, empiricalError_eq_empiricalExpectation_indicator,
        trueError_eq_integral_indicator]
      exact abs_sub_le_empiricalSupDiscrepancy
        (bddAbove_empiricalSupDiscrepancy_of_osc P hℱ_int hℱ_osc S) hf_mem
    have hB_le : B ≤
        5 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ)) / (N_L : ℝ)) := by
      have hNL_pos : (0 : ℝ) < (N_L : ℝ) := Nat.cast_pos.mpr hN_L
      have ha_nn : 0 ≤ 8 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ) := by
        have hlog1 : 0 ≤ Real.log ((N_L : ℝ) + 1) := Real.log_nonneg (by linarith)
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
        positivity
      have hb_nn : 0 ≤ Real.log (2 / δ) / (2 * (N_L : ℝ)) := by positivity
      have h2eq : 2 * √(2 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ)) =
          √(8 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ)) := by
        have h4 : √4 = (2 : ℝ) := by norm_num
        rw [← h4, ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      have hsum_le := sqrt_add_sqrt_le_sqrt_two_mul ha_nn hb_nn
      have hinside :
          2 * (8 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ) +
            Real.log (2 / δ) / (2 * (N_L : ℝ))) ≤
          25 * (((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ)) / (N_L : ℝ)) := by
        have hlog1 : 0 ≤ Real.log ((N_L : ℝ) + 1) := Real.log_nonneg (by linarith)
        have hnum : 16 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) +
            Real.log (2 / δ) ≤
            25 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ)) := by
          nlinarith [show (0 : ℝ) ≤ (d_eff : ℝ) from Nat.cast_nonneg d_eff]
        calc 2 * (8 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ) +
              Real.log (2 / δ) / (2 * (N_L : ℝ)))
            = (16 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) +
                Real.log (2 / δ)) / (N_L : ℝ) := by
              field_simp [hNL_pos.ne']
              ring
          _ ≤ (25 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ))) / (N_L : ℝ) :=
              div_le_div_of_nonneg_right hnum hNL_pos.le
          _ = 25 * (((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ)) / (N_L : ℝ)) := by
              ring
      have h25 : √25 = (5 : ℝ) := by norm_num
      calc B = √(8 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ)) + t := by
            simp only [B, h2eq]
        _ ≤ √(2 * (8 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log 2) / (N_L : ℝ) +
              Real.log (2 / δ) / (2 * (N_L : ℝ)))) := hsum_le
        _ ≤ √(25 * (((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ)) / (N_L : ℝ))) :=
            Real.sqrt_le_sqrt hinside
        _ = 5 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) + 1) + Real.log (2 / δ)) / (N_L : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), h25]
    exact hdisc.trans (hnot.le.trans hB_le)

/-- **Uniform VC Generalization Bound in $\ln(N_L / d_{\mathrm{eff}})$ Form** (Theorem 3.7,
`\label{theo2}` labeled complexity term): for $1 \le d_{\mathrm{eff}}$ and $3 d_{\mathrm{eff}} \le
N_L$, with probability at least $1 - \delta / 2$ over $S \sim P^{\otimes N_L}$, every
$h \in \mathcal{H}$ satisfies
$|R_{0\text{–}1}(P, h) - \hat{R}_{N_L}(S, h)| \le
7\sqrt{\frac{d_{\mathrm{eff}} \ln(N_L / d_{\mathrm{eff}}) + \ln(1/\delta)}{N_L}}$. -/
theorem exists_vc_labeled_uniform_bound_div {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {ℋ : Set (X₁ × X₂ → Bool)}
    (hcount : ℋ.Countable) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {d_eff : ℕ} (hd_pos : 1 ≤ d_eff) (hvc : HasBoundedVCDim ℋ d_eff)
    {N_L : ℕ} (hN_L : 3 * d_eff ≤ N_L) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ E_L : Set (Fin N_L → X₁ × X₂ × Bool),
      MeasurableSet E_L ∧
      1 - δ / 2 ≤ (Measure.pi fun _ : Fin N_L ↦ P).real E_L ∧
      ∀ S ∈ E_L, ∀ h ∈ ℋ,
        |trueError P h - empiricalError S h| ≤
          7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
            (N_L : ℝ)) := by
  let 𝒞 : Set (Set (X₁ × X₂ × Bool)) := errorEventClass ℋ
  rcases 𝒞.eq_empty_or_nonempty with h𝒞_empty | h𝒞_ne
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun _ _ h hh ↦ ?_⟩
    · rw [probReal_univ]
      linarith
    · exfalso
      have hmem : errorEvent h ∈ 𝒞 := mem_errorEventClass_iff.mpr ⟨h, hh, rfl⟩
      rw [h𝒞_empty] at hmem
      exact Set.notMem_empty _ hmem
  · have hd_cast_pos : (0 : ℝ) < (d_eff : ℝ) := Nat.cast_pos.mpr hd_pos
    have hN_L_pos_nat : 1 ≤ N_L := by omega
    have hdn_nat : d_eff ≤ N_L := by omega
    have hNL_pos : (0 : ℝ) < (N_L : ℝ) := Nat.cast_pos.mpr hN_L_pos_nat
    have : Nonempty (Fin N_L) := ⟨⟨0, hN_L_pos_nat⟩⟩
    have hratio_ge3 : (3 : ℝ) ≤ (N_L : ℝ) / (d_eff : ℝ) := by
      rw [le_div_iff₀ hd_cast_pos]
      exact_mod_cast hN_L
    have hexp_lt3 : Real.exp 1 < 3 := by
      have h56 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
      have hpow : (5 / 6 : ℝ) ^ 6 < (Real.exp (-1 / 6)) ^ 6 :=
        pow_lt_pow_left₀ h56 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at hpow
      have hmul := mul_lt_mul_of_pos_left hpow (Real.exp_pos 1)
      rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at hmul
      norm_num at hmul
      linarith
    have hlog_ratio_gt1 : 1 < Real.log ((N_L : ℝ) / (d_eff : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (hexp_lt3.trans_le hratio_ge3)
    have hlog2_lt1 : Real.log 2 < 1 := by
      have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log zero_lt_two hexp_gt2
    have hlog1δ_pos : 0 < Real.log (1 / δ) :=
      Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ₀).mpr hδ₁)
    have hlog2δ_pos : 0 < Real.log (2 / δ) :=
      Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
    let ℱ : Set (X₁ × X₂ × Bool → ℝ) := indicatorClass 𝒞
    let μ : Measure (Fin N_L → X₁ × X₂ × Bool) := Measure.pi fun _ : Fin N_L ↦ P
    have hvc_err : HasVCDimLe 𝒞 d_eff := hasVCDimLe_errorEventClass hvc
    have hcount_err : 𝒞.Countable := countable_errorEventClass hcount
    have hmeas_err : ∀ C ∈ 𝒞, MeasurableSet C := by
      rintro C hC
      obtain ⟨h, hh, rfl⟩ := mem_errorEventClass_iff.mp hC
      exact measurableSet_errorEvent (hmeas h hh)
    have hℱ_count : ℱ.Countable := hcount_err.indicatorClass
    have hℱ_meas : ∀ f ∈ ℱ, Measurable f :=
      fun _ hf ↦ measurable_of_mem_indicatorClass hmeas_err hf
    have hℱ_int : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
      (integrable_const (1 : ℝ)).mono' (hℱ_meas f hf).aestronglyMeasurable
        (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf z))
    have hℱ_osc : ∀ f ∈ ℱ, ∀ a b : X₁ × X₂ × Bool, |f a - f b| ≤ 1 :=
      fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b
    have hrad_pw : ∀ S : Fin N_L → X₁ × X₂ × Bool,
        absEmpiricalRademacherComplexity ℱ S ≤
          √(6 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ)) := by
      intro S
      have hcard_pos : (0 : ℝ) < ((tupleTrace 𝒞 S).card : ℝ) :=
        Nat.cast_pos.mpr (card_tupleTrace_pos h𝒞_ne S)
      have hcard_le_sum : ((tupleTrace 𝒞 S).card : ℝ) ≤
          ∑ k ∈ Finset.range (d_eff + 1), (N_L.choose k : ℝ) := by
        exact_mod_cast hvc_err.card_tupleTrace_fin_le_sum_choose N_L S
      have hsum_le := sum_choose_le_exp_mul_div_pow hd_pos hdn_nat
      have hpow_ge3 : (3 : ℝ) ≤ ((N_L : ℝ) / (d_eff : ℝ)) ^ d_eff := by
        calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
          _ ≤ (3 : ℝ) ^ d_eff := pow_le_pow_right₀ (by norm_num) hd_pos
          _ ≤ ((N_L : ℝ) / (d_eff : ℝ)) ^ d_eff :=
            pow_le_pow_left₀ zero_le_three hratio_ge3 d_eff
      have hbase_le : Real.exp 1 * (N_L : ℝ) / (d_eff : ℝ) ≤
          ((N_L : ℝ) / (d_eff : ℝ)) * ((N_L : ℝ) / (d_eff : ℝ)) := by
        have hmul_eq : Real.exp 1 * (N_L : ℝ) / (d_eff : ℝ) =
            Real.exp 1 * ((N_L : ℝ) / (d_eff : ℝ)) := mul_div_assoc _ _ _
        rw [hmul_eq]
        exact mul_le_mul_of_nonneg_right (hexp_lt3.le.trans hratio_ge3) (by positivity)
      have h2card_le : 2 * ((tupleTrace 𝒞 S).card : ℝ) ≤
          ((N_L : ℝ) / (d_eff : ℝ)) ^ (3 * d_eff) := by
        calc 2 * ((tupleTrace 𝒞 S).card : ℝ)
            ≤ ((N_L : ℝ) / (d_eff : ℝ)) ^ d_eff *
                (Real.exp 1 * (N_L : ℝ) / (d_eff : ℝ)) ^ d_eff := by
              nlinarith [hcard_le_sum.trans hsum_le]
          _ ≤ ((N_L : ℝ) / (d_eff : ℝ)) ^ d_eff *
                (((N_L : ℝ) / (d_eff : ℝ)) * ((N_L : ℝ) / (d_eff : ℝ))) ^ d_eff := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_left₀ (by positivity) hbase_le d_eff
          _ = ((N_L : ℝ) / (d_eff : ℝ)) ^ (3 * d_eff) := by
              rw [mul_pow, show 3 * d_eff = d_eff + d_eff + d_eff by omega, pow_add, pow_add]
              ring
      have hlog_le : Real.log (2 * ((tupleTrace 𝒞 S).card : ℝ)) ≤
          3 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) := by
        calc Real.log (2 * ((tupleTrace 𝒞 S).card : ℝ))
            ≤ Real.log (((N_L : ℝ) / (d_eff : ℝ)) ^ (3 * d_eff)) :=
              Real.log_le_log (by positivity) h2card_le
          _ = ((3 * d_eff : ℕ) : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) := Real.log_pow _ _
          _ = 3 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) := by push_cast; ring
      refine (absEmpiricalRademacherComplexity_indicatorClass_fin_le_of_trace
        hN_L_pos_nat h𝒞_ne S).trans (Real.sqrt_le_sqrt ?_)
      exact div_le_div_of_nonneg_right (by linarith) hNL_pos.le
    have hmean_sup : ∫ S, empiricalSupDiscrepancy P ℱ S ∂μ ≤
        2 * √(6 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ)) := by
      refine (integral_empiricalSupDiscrepancy_le_two_mul_of_bdd P hℱ_count hℱ_meas
        zero_le_one (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [absPopulationRademacherComplexity_def]
      refine (integral_mono
        (integrable_absEmpiricalRademacherComplexity_of_bdd P hℱ_count hℱ_meas zero_le_one
          (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
        (integrable_const _) hrad_pw).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    let t : ℝ := √(Real.log (2 / δ) / (2 * (N_L : ℝ)))
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    let B : ℝ :=
      2 * √(6 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ)) + t
    let Bad : Set (Fin N_L → X₁ × X₂ × Bool) :=
      {S | B ≤ empiricalSupDiscrepancy P ℱ S}
    have hBad_meas : MeasurableSet Bad :=
      measurableSet_le measurable_const (measurable_empiricalSupDiscrepancy P hℱ_count hℱ_meas)
    have hBad_le : μ.real Bad ≤ δ / 2 := by
      have hsub : Bad ⊆ {S | t ≤ empiricalSupDiscrepancy P ℱ S -
          ∫ y, empiricalSupDiscrepancy P ℱ y ∂μ} :=
        fun S hS ↦ by dsimp [Bad] at hS ⊢; linarith
      refine (measureReal_mono hsub).trans ?_
      dsimp only [μ]
      refine (measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc
        P hℱ_count hℱ_meas hℱ_int zero_lt_one hℱ_osc ht_nn).trans ?_
      simp only [Fintype.card_fin, one_pow, div_one]
      have hsq : t ^ 2 = Real.log (2 / δ) / (2 * (N_L : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hexp : -2 * (N_L : ℝ) * t ^ 2 = Real.log (δ / 2) := by
        rw [hsq, show Real.log (δ / 2) = -Real.log (2 / δ) by
          rw [← Real.log_inv, inv_div]]
        field_simp [hNL_pos.ne']
      rw [hexp, Real.exp_log (half_pos hδ₀)]
    refine ⟨Badᶜ, hBad_meas.compl, ?_, ?_⟩
    · change 1 - δ / 2 ≤ μ.real Badᶜ
      rw [measureReal_compl hBad_meas, probReal_univ]
      linarith
    · intro S hS h hh
      have hnot : empiricalSupDiscrepancy P ℱ S < B := not_le.mp hS
      let f : X₁ × X₂ × Bool → ℝ := (errorEvent h).indicator (1 : X₁ × X₂ × Bool → ℝ)
      have hf_mem : f ∈ ℱ :=
        indicator_mem_indicatorClass (mem_errorEventClass_iff.mpr ⟨h, hh, rfl⟩)
      have hdisc : |trueError P h - empiricalError S h| ≤ empiricalSupDiscrepancy P ℱ S := by
        rw [abs_sub_comm, empiricalError_eq_empiricalExpectation_indicator,
          trueError_eq_integral_indicator]
        exact abs_sub_le_empiricalSupDiscrepancy
          (bddAbove_empiricalSupDiscrepancy_of_osc P hℱ_int hℱ_osc S) hf_mem
      have hB_le : B ≤
          7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
            (N_L : ℝ)) := by
        have ha_nn : 0 ≤ 24 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ) := by
          positivity
        have hb_nn : 0 ≤ Real.log (2 / δ) / (2 * (N_L : ℝ)) := by positivity
        have h2eq : 2 * √(6 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ)) =
            √(24 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ)) := by
          have h4 : √4 = (2 : ℝ) := by norm_num
          rw [← h4, ← Real.sqrt_mul (by norm_num)]
          congr 1; ring
        have hsum_le := sqrt_add_sqrt_le_sqrt_two_mul ha_nn hb_nn
        have hd_ge1 : (1 : ℝ) ≤ (d_eff : ℝ) := Nat.one_le_cast.mpr hd_pos
        have hlog2δ_eq : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
          rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring,
            Real.log_mul two_ne_zero (one_div_ne_zero hδ₀.ne')]
        have hlog2_le_term : Real.log 2 ≤
            (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) := by
          calc Real.log 2 ≤ 1 := hlog2_lt1.le
            _ = 1 * 1 := by ring
            _ ≤ (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) :=
              mul_le_mul hd_ge1 hlog_ratio_gt1.le zero_le_one hd_cast_pos.le
        have hinside :
            2 * (24 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ) +
              Real.log (2 / δ) / (2 * (N_L : ℝ))) ≤
            49 * (((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
              (N_L : ℝ)) := by
          have hnum : 48 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) +
              Real.log (2 / δ) ≤
              49 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) := by
            rw [hlog2δ_eq]
            linarith
          calc 2 * (24 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ) +
                Real.log (2 / δ) / (2 * (N_L : ℝ)))
              = (48 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) +
                  Real.log (2 / δ)) / (N_L : ℝ) := by
                field_simp [hNL_pos.ne']
                ring
            _ ≤ (49 * ((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) +
                  Real.log (1 / δ))) / (N_L : ℝ) :=
                div_le_div_of_nonneg_right hnum hNL_pos.le
            _ = 49 * (((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) +
                  Real.log (1 / δ)) / (N_L : ℝ)) := by ring
        have h49 : √49 = (7 : ℝ) := by norm_num
        calc B = √(24 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ)) + t := by
              simp only [B, h2eq]
          _ ≤ √(2 * (24 * (d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) / (N_L : ℝ) +
                Real.log (2 / δ) / (2 * (N_L : ℝ)))) := hsum_le
          _ ≤ √(49 * (((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) +
                Real.log (1 / δ)) / (N_L : ℝ))) := Real.sqrt_le_sqrt hinside
          _ = 7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) +
                Real.log (1 / δ)) / (N_L : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), h49]
      exact hdisc.trans (hnot.le.trans hB_le)

/-- **Uniform Disagreement Concentration on Unlabeled Samples** (Theorem 3.7, `\label{theo2}`
unlabeled Hoeffding/VC step, line 645): for $1 \le N_L \le N_U$ and $\delta \in (0, 1)$, with
probability at least $1 - \delta / 2$ over $U \sim P_X^{\otimes N_U}$, every
$h_1 \in \mathcal{H}_1$ and $h_2 \in \mathcal{H}_2$ satisfy
$|A_U(h_1, h_2) - d_P(h_1, h_2)| \le
6\sqrt{\frac{(d_1 + d_2)\ln(N_U + 1) + \ln(2/\delta)}{N_L + N_U}}$. -/
theorem exists_unlabeled_disagreement_uniform_bound {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] {ℋ₁ : Set (X₁ → Bool)} {ℋ₂ : Set (X₂ → Bool)}
    (hcount₁ : ℋ₁.Countable) (hcount₂ : ℋ₂.Countable)
    (hmeas₁ : ∀ h₁ ∈ ℋ₁, Measurable h₁) (hmeas₂ : ∀ h₂ ∈ ℋ₂, Measurable h₂)
    {d₁ d₂ : ℕ} (hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    (hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {N_L N_U : ℕ} (hN_L : 1 ≤ N_L) (hNL_le_NU : N_L ≤ N_U)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ E_U : Set (Fin N_U → X₁ × X₂),
      MeasurableSet E_U ∧
      1 - δ / 2 ≤ (Measure.pi fun _ : Fin N_U ↦ inputMarginal P).real E_U ∧
      ∀ U ∈ E_U, ∀ h₁ ∈ ℋ₁, ∀ h₂ ∈ ℋ₂,
        |empiricalDisagreement U h₁ h₂ - disagreementRate P h₁ h₂| ≤
          6 * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
            ((N_L : ℝ) + (N_U : ℝ))) := by
  let PX : Measure (X₁ × X₂) := inputMarginal P
  let 𝒞 : Set (Set (X₁ × X₂)) := disagreementEventClass ℋ₁ ℋ₂
  rcases 𝒞.eq_empty_or_nonempty with h𝒞_empty | h𝒞_ne
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun _ _ h₁ hh₁ h₂ hh₂ ↦ ?_⟩
    · rw [probReal_univ]
      linarith
    · exfalso
      have hmem : disagreementEvent h₁ h₂ ∈ 𝒞 :=
        mem_disagreementEventClass_iff.mpr ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      rw [h𝒞_empty] at hmem
      exact Set.notMem_empty _ hmem
  · have hN_U_pos_nat : 1 ≤ N_U := hN_L.trans hNL_le_NU
    have hNU_pos : (0 : ℝ) < (N_U : ℝ) := Nat.cast_pos.mpr hN_U_pos_nat
    have hNL_pos : (0 : ℝ) < (N_L : ℝ) := Nat.cast_pos.mpr hN_L
    have htot_pos : (0 : ℝ) < (N_L : ℝ) + (N_U : ℝ) := by positivity
    have : Nonempty (Fin N_U) := ⟨⟨0, hN_U_pos_nat⟩⟩
    have h2δ_gt_two : 2 < 2 / δ := by
      rw [lt_div_iff₀ hδ₀]
      linarith
    have hlog2δ_pos : 0 < Real.log (2 / δ) := Real.log_pos (by linarith)
    have hlog2_le : Real.log 2 ≤ Real.log (2 / δ) := Real.log_le_log zero_lt_two h2δ_gt_two.le
    let ℱ : Set (X₁ × X₂ → ℝ) := indicatorClass 𝒞
    let μ : Measure (Fin N_U → X₁ × X₂) := Measure.pi fun _ : Fin N_U ↦ PX
    have hcount_dis : 𝒞.Countable := countable_disagreementEventClass hcount₁ hcount₂
    have hmeas_dis : ∀ C ∈ 𝒞, MeasurableSet C := by
      rintro C hC
      obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_disagreementEventClass_iff.mp hC
      exact measurableSet_disagreementEvent (hmeas₁ h₁ hh₁) (hmeas₂ h₂ hh₂)
    have hℱ_count : ℱ.Countable := hcount_dis.indicatorClass
    have hℱ_meas : ∀ f ∈ ℱ, Measurable f :=
      fun _ hf ↦ measurable_of_mem_indicatorClass hmeas_dis hf
    have hℱ_int : ∀ f ∈ ℱ, Integrable f PX := fun f hf ↦
      (integrable_const (1 : ℝ)).mono' (hℱ_meas f hf).aestronglyMeasurable
        (ae_of_all PX fun u ↦ (Real.norm_eq_abs _).trans_le (abs_le_one_of_mem_indicatorClass hf u))
    have hℱ_osc : ∀ f ∈ ℱ, ∀ a b : X₁ × X₂, |f a - f b| ≤ 1 :=
      fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b
    have hrad_pw : ∀ U : Fin N_U → X₁ × X₂,
        absEmpiricalRademacherComplexity ℱ U ≤
          √(2 * (((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log 2) / (N_U : ℝ)) := by
      intro U
      have hcard_pos : (0 : ℝ) < ((tupleTrace 𝒞 U).card : ℝ) :=
        Nat.cast_pos.mpr (card_tupleTrace_pos h𝒞_ne U)
      have hcard_le : ((tupleTrace 𝒞 U).card : ℝ) ≤ ((N_U : ℝ) + 1) ^ (d₁ + d₂) := by
        exact_mod_cast card_tupleTrace_disagreementEventClass_le hvc₁ hvc₂ U
      have h2card_le : 2 * ((tupleTrace 𝒞 U).card : ℝ) ≤
          2 * ((N_U : ℝ) + 1) ^ (d₁ + d₂) := by linarith
      have hlog_le : Real.log (2 * ((tupleTrace 𝒞 U).card : ℝ)) ≤
          ((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log 2 := by
        calc Real.log (2 * ((tupleTrace 𝒞 U).card : ℝ))
            ≤ Real.log (2 * ((N_U : ℝ) + 1) ^ (d₁ + d₂)) :=
              Real.log_le_log (by positivity) h2card_le
          _ = Real.log 2 + Real.log (((N_U : ℝ) + 1) ^ (d₁ + d₂)) :=
              Real.log_mul two_ne_zero (by positivity)
          _ = ((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log 2 := by
              rw [Real.log_pow]; ring
      refine (absEmpiricalRademacherComplexity_indicatorClass_fin_le_of_trace
        hN_U_pos_nat h𝒞_ne U).trans (Real.sqrt_le_sqrt ?_)
      exact div_le_div_of_nonneg_right (by linarith) hNU_pos.le
    have hmean_sup : ∫ U, empiricalSupDiscrepancy PX ℱ U ∂μ ≤
        2 * √(2 * (((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log 2) / (N_U : ℝ)) := by
      refine (integral_empiricalSupDiscrepancy_le_two_mul_of_bdd PX hℱ_count hℱ_meas
        zero_le_one (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [absPopulationRademacherComplexity_def]
      refine (integral_mono
        (integrable_absEmpiricalRademacherComplexity_of_bdd PX hℱ_count hℱ_meas zero_le_one
          (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass hf a))
        (integrable_const _) hrad_pw).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    let t : ℝ := √(Real.log (2 / δ) / (2 * (N_U : ℝ)))
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    let B : ℝ :=
      2 * √(2 * (((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log 2) / (N_U : ℝ)) + t
    let Bad : Set (Fin N_U → X₁ × X₂) :=
      {U | B ≤ empiricalSupDiscrepancy PX ℱ U}
    have hBad_meas : MeasurableSet Bad :=
      measurableSet_le measurable_const (measurable_empiricalSupDiscrepancy PX hℱ_count hℱ_meas)
    have hBad_le : μ.real Bad ≤ δ / 2 := by
      have hsub : Bad ⊆ {U | t ≤ empiricalSupDiscrepancy PX ℱ U -
          ∫ y, empiricalSupDiscrepancy PX ℱ y ∂μ} :=
        fun U hU ↦ by dsimp [Bad] at hU ⊢; linarith
      refine (measureReal_mono hsub).trans ?_
      dsimp only [μ]
      refine (measureReal_empiricalSupDiscrepancy_sub_ge_le_of_osc
        PX hℱ_count hℱ_meas hℱ_int zero_lt_one hℱ_osc ht_nn).trans ?_
      simp only [Fintype.card_fin, one_pow, div_one]
      have hsq : t ^ 2 = Real.log (2 / δ) / (2 * (N_U : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hexp : -2 * (N_U : ℝ) * t ^ 2 = Real.log (δ / 2) := by
        rw [hsq, show Real.log (δ / 2) = -Real.log (2 / δ) by
          rw [← Real.log_inv, inv_div]]
        field_simp [hNU_pos.ne']
      rw [hexp, Real.exp_log (half_pos hδ₀)]
    refine ⟨Badᶜ, hBad_meas.compl, ?_, ?_⟩
    · change 1 - δ / 2 ≤ μ.real Badᶜ
      rw [measureReal_compl hBad_meas, probReal_univ]
      linarith
    · intro U hU h₁ hh₁ h₂ hh₂
      have hnot : empiricalSupDiscrepancy PX ℱ U < B := not_le.mp hU
      let f : X₁ × X₂ → ℝ :=
        (disagreementEvent h₁ h₂).indicator (1 : X₁ × X₂ → ℝ)
      have hf_mem : f ∈ ℱ := indicator_mem_indicatorClass
        (mem_disagreementEventClass_iff.mpr ⟨h₁, hh₁, h₂, hh₂, rfl⟩)
      have hdisc : |empiricalDisagreement U h₁ h₂ - disagreementRate P h₁ h₂| ≤
          empiricalSupDiscrepancy PX ℱ U := by
        rw [empiricalDisagreement_def,
          disagreementRate_eq_integral_indicator P (hmeas₁ h₁ hh₁) (hmeas₂ h₂ hh₂)]
        exact abs_sub_le_empiricalSupDiscrepancy
          (bddAbove_empiricalSupDiscrepancy_of_osc PX hℱ_int hℱ_osc U) hf_mem
      have hNL_le_NU_cast : (N_L : ℝ) ≤ (N_U : ℝ) := Nat.cast_le.mpr hNL_le_NU
      have hinv_le : 1 / (N_U : ℝ) ≤ 2 / ((N_L : ℝ) + (N_U : ℝ)) := by
        rw [div_le_div_iff₀ hNU_pos htot_pos]
        linarith
      have hB_le : B ≤
          6 * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
            ((N_L : ℝ) + (N_U : ℝ))) := by
        have hlog1 : 0 ≤ Real.log ((N_U : ℝ) + 1) := Real.log_nonneg (by linarith)
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
        have hd12_nn : 0 ≤ ((d₁ + d₂ : ℕ) : ℝ) := Nat.cast_nonneg (d₁ + d₂)
        let L : ℝ := ((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log 2
        let M : ℝ := ((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)
        have hL_nn : 0 ≤ L := by positivity
        have h2eq : 2 * √(2 * L / (N_U : ℝ)) = √(8 * L / (N_U : ℝ)) := by
          rw [show (2 : ℝ) = √4 by norm_num, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
        have h1 : 8 * L / (N_U : ℝ) ≤ 16 * L / ((N_L : ℝ) + (N_U : ℝ)) := by
          calc 8 * L / (N_U : ℝ) = (8 * L) * (1 / (N_U : ℝ)) := div_eq_mul_one_div _ _
            _ ≤ (8 * L) * (2 / ((N_L : ℝ) + (N_U : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = 16 * L / ((N_L : ℝ) + (N_U : ℝ)) := by ring
        have h2 : Real.log (2 / δ) / (2 * (N_U : ℝ)) ≤
            Real.log (2 / δ) / ((N_L : ℝ) + (N_U : ℝ)) := by
          calc Real.log (2 / δ) / (2 * (N_U : ℝ))
              = (Real.log (2 / δ) / 2) * (1 / (N_U : ℝ)) := by ring
            _ ≤ (Real.log (2 / δ) / 2) * (2 / ((N_L : ℝ) + (N_U : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = Real.log (2 / δ) / ((N_L : ℝ) + (N_U : ℝ)) := by ring
        have hinside : 2 * (8 * L / (N_U : ℝ) + Real.log (2 / δ) / (2 * (N_U : ℝ))) ≤
            36 * (M / ((N_L : ℝ) + (N_U : ℝ))) := by
          have hnum : 32 * L + 2 * Real.log (2 / δ) ≤ 36 * M := by dsimp [L, M]; nlinarith
          calc 2 * (8 * L / (N_U : ℝ) + Real.log (2 / δ) / (2 * (N_U : ℝ)))
              ≤ 2 * (16 * L / ((N_L : ℝ) + (N_U : ℝ)) +
                  Real.log (2 / δ) / ((N_L : ℝ) + (N_U : ℝ))) := by linarith
            _ = (32 * L + 2 * Real.log (2 / δ)) / ((N_L : ℝ) + (N_U : ℝ)) := by ring
            _ ≤ (36 * M) / ((N_L : ℝ) + (N_U : ℝ)) :=
                div_le_div_of_nonneg_right hnum htot_pos.le
            _ = 36 * (M / ((N_L : ℝ) + (N_U : ℝ))) := by ring
        calc B = √(8 * L / (N_U : ℝ)) + t := by simp only [B, L, h2eq]
          _ ≤ √(2 * (8 * L / (N_U : ℝ) + Real.log (2 / δ) / (2 * (N_U : ℝ)))) :=
              sqrt_add_sqrt_le_sqrt_two_mul (by positivity) (by positivity)
          _ ≤ √(36 * (M / ((N_L : ℝ) + (N_U : ℝ)))) := Real.sqrt_le_sqrt hinside
          _ = 6 * √(M / ((N_L : ℝ) + (N_U : ℝ))) := by
              rw [Real.sqrt_mul (by norm_num), show √36 = (6 : ℝ) by norm_num]
      exact hdisc.trans (hnot.le.trans hB_le)

/-- **Joint Two-Sample Uniform Concentration and $\Gamma$-Stability** (Theorem 3.7, `\label{theo2}`
product-measure union bound): over independent labeled draws $S \sim P^{\otimes N_L}$ and
unlabeled draws $U \sim P_X^{\otimes N_U}$ ($1 \le d_{\mathrm{eff}}$, $3 d_{\mathrm{eff}} \le N_L
\le N_U$, $\delta \in (0, 1)$), with joint probability at least $1 - \delta$, empirical risk,
empirical view disagreement, and empirical unlabeled benefit $\Gamma$ concentrate uniformly across
$\mathcal{H}, \mathcal{H}_1, \mathcal{H}_2$. -/
theorem cotraining_two_sample_uniform_concentration {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P]
    {ℋ : Set (X₁ × X₂ → Bool)} (hcount : ℋ.Countable) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {ℋ₁ : Set (X₁ → Bool)} (hcount₁ : ℋ₁.Countable) (hmeas₁ : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {ℋ₂ : Set (X₂ → Bool)} (hcount₂ : ℋ₂.Countable) (hmeas₂ : ∀ h₂ ∈ ℋ₂, Measurable h₂)
    {d_eff d₁ d₂ : ℕ} (hd_pos : 1 ≤ d_eff) (hvc : HasBoundedVCDim ℋ d_eff)
    (hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) d₁) (hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {N_L N_U : ℕ} (hN_L : 3 * d_eff ≤ N_L) (hNL_le_NU : N_L ≤ N_U)
    {cΓ δ : ℝ} (hcΓ : 0 ≤ cΓ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ E : Set ((Fin N_L → X₁ × X₂ × Bool) × (Fin N_U → X₁ × X₂)),
      MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin N_L ↦ P).prod
        (Measure.pi fun _ : Fin N_U ↦ inputMarginal P)).real E ∧
      ∀ p ∈ E,
        (∀ h ∈ ℋ, |trueError P h - empiricalError p.1 h| ≤
          7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
            (N_L : ℝ))) ∧
        (∀ h₁ ∈ ℋ₁, ∀ h₂ ∈ ℋ₂,
          |empiricalDisagreement p.2 h₁ h₂ - disagreementRate P h₁ h₂| ≤
            6 * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
              ((N_L : ℝ) + (N_U : ℝ)))) ∧
        (∀ h₁ ∈ ℋ₁, ∀ h₂ ∈ ℋ₂,
          |unlabeledBenefit cΓ (unlabeledFraction N_L N_U)
              (empiricalDisagreement p.2 h₁ h₂) (condIndepStrength P) -
            coTrainingBenefit P cΓ N_L N_U h₁ h₂| ≤
            6 * cΓ * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
              ((N_L : ℝ) + (N_U : ℝ)))) := by
  have hN_L_pos : 1 ≤ N_L := by omega
  obtain ⟨E_L, hEL_meas, hEL_prob, hEL_bound⟩ :=
    exists_vc_labeled_uniform_bound_div P hcount hmeas hd_pos hvc hN_L hδ₀ hδ₁
  obtain ⟨E_U, hEU_meas, hEU_prob, hEU_bound⟩ :=
    exists_unlabeled_disagreement_uniform_bound P hcount₁ hcount₂ hmeas₁ hmeas₂
      hvc₁ hvc₂ hN_L_pos hNL_le_NU hδ₀ hδ₁
  let μ₁ : Measure (Fin N_L → X₁ × X₂ × Bool) := Measure.pi fun _ : Fin N_L ↦ P
  let μ₂ : Measure (Fin N_U → X₁ × X₂) := Measure.pi fun _ : Fin N_U ↦ inputMarginal P
  let E : Set ((Fin N_L → X₁ × X₂ × Bool) × (Fin N_U → X₁ × X₂)) := E_L ×ˢ E_U
  refine ⟨E, hEL_meas.prod hEU_meas, ?_, ?_⟩
  · have hcompl : Eᶜ = (E_Lᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ E_Uᶜ) := by
      ext p
      simp only [E, Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ,
        and_true, true_and]
      tauto
    have h1 : (μ₁.prod μ₂).real (E_Lᶜ ×ˢ Set.univ) = μ₁.real E_Lᶜ := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    have h2 : (μ₁.prod μ₂).real (Set.univ ×ˢ E_Uᶜ) = μ₂.real E_Uᶜ := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, one_mul]
    have h1_le : μ₁.real E_Lᶜ ≤ δ / 2 := by
      rw [measureReal_compl hEL_meas, probReal_univ]
      linarith
    have h2_le : μ₂.real E_Uᶜ ≤ δ / 2 := by
      rw [measureReal_compl hEU_meas, probReal_univ]
      linarith
    have hbad_le : (μ₁.prod μ₂).real Eᶜ ≤ δ := by
      rw [hcompl]
      refine (measureReal_union_le _ _).trans ?_
      linarith
    have hE_meas : MeasurableSet E := hEL_meas.prod hEU_meas
    have hcompl_eq := measureReal_compl hE_meas (μ := μ₁.prod μ₂)
    rw [probReal_univ] at hcompl_eq
    change 1 - δ ≤ (μ₁.prod μ₂).real E
    linarith
  · rintro ⟨S, U⟩ ⟨hS, hU⟩
    refine ⟨hEL_bound S hS, hEU_bound U hU, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
    rw [coTrainingBenefit_def, unlabeledBenefit_def, unlabeledBenefit_def]
    have hdiff :
        cΓ * unlabeledFraction N_L N_U * (1 - empiricalDisagreement U h₁ h₂) *
          condIndepStrength P -
        cΓ * unlabeledFraction N_L N_U * (1 - disagreementRate P h₁ h₂) *
          condIndepStrength P =
        -(cΓ * unlabeledFraction N_L N_U * condIndepStrength P) *
          (empiricalDisagreement U h₁ h₂ - disagreementRate P h₁ h₂) := by ring
    rw [hdiff, abs_mul, abs_neg]
    have hlip_nn : 0 ≤ cΓ * unlabeledFraction N_L N_U * condIndepStrength P :=
      mul_nonneg (mul_nonneg hcΓ (unlabeledFraction_nonneg N_L N_U)) (condIndepStrength_nonneg P)
    have hlip_le : cΓ * unlabeledFraction N_L N_U * condIndepStrength P ≤ cΓ := by
      have h1 : unlabeledFraction N_L N_U * condIndepStrength P ≤ 1 :=
        (mul_le_mul_of_nonneg_left (condIndepStrength_le_one P)
          (unlabeledFraction_nonneg N_L N_U)).trans
          (by simpa using unlabeledFraction_le_one N_L N_U)
      calc cΓ * unlabeledFraction N_L N_U * condIndepStrength P
          = cΓ * (unlabeledFraction N_L N_U * condIndepStrength P) := mul_assoc _ _ _
        _ ≤ cΓ * 1 := mul_le_mul_of_nonneg_left h1 hcΓ
        _ = cΓ := mul_one cΓ
    rw [abs_of_nonneg hlip_nn]
    calc (cΓ * unlabeledFraction N_L N_U * condIndepStrength P) *
          |empiricalDisagreement U h₁ h₂ - disagreementRate P h₁ h₂|
        ≤ cΓ * |empiricalDisagreement U h₁ h₂ - disagreementRate P h₁ h₂| :=
          mul_le_mul_of_nonneg_right hlip_le (abs_nonneg _)
      _ ≤ cΓ * (6 * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
            ((N_L : ℝ) + (N_U : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hEU_bound U hU h₁ hh₁ h₂ hh₂) hcΓ
      _ = 6 * cΓ * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
            ((N_L : ℝ) + (N_U : ℝ))) := by ring

end GeneralizationBound

end Papers.arxiv_2510_07509
