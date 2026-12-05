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

public import Papers.arxiv_2506_05037.LimitsAtInfinity

/-!
# Codimension Hausdorff Content and Restricted Comparison

This module formalizes the $\rho$-restricted codimension-$d$ Hausdorff content
$\mathcal{H}_\rho^{\mu,d}$, its basic properties (cover bounds, emptiness, monotonicity, radius
antitonicity, and finite subadditivity), and the restricted-versus-unrestricted Hausdorff content
comparison on bounded subsets under quantitative reverse doubling ($0 \le d \le \sigma$), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».codimHausdorffContent`,
  `Papers.«arxiv-2506.05037».codimHausdorffContent_le_of_cover`,
  `Papers.«arxiv-2506.05037».codimHausdorffContent_le_ball`,
  `Papers.«arxiv-2506.05037».codimHausdorffContent_empty`,
  `Papers.«arxiv-2506.05037».codimHausdorffContent_mono`,
  `Papers.«arxiv-2506.05037».codimHausdorffContent_antitone_radius`,
  `Papers.«arxiv-2506.05037».codimHausdorffContent_union_le`:
  $\rho$-restricted Hausdorff content of codimension $d$ and its basic properties.
* `Papers.«arxiv-2506.05037».codimHausdorffContent_restricted_le_unrestricted`:
  restricted-vs-unrestricted Hausdorff content bound on sets inside $B(O, \rho)$ under
  quantitative reverse doubling ($0 \le d \le \sigma$).

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 8 (`s.h`): definition of
  $\mathcal{H}_\rho^{\mu, d}$, `(haus subadditivity)`, and the restricted-vs-unrestricted
  Hausdorff content estimate used in `thm:e.hthin`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Codimension Hausdorff Content -/

section CodimHausdorffContent

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The `ρ`-restricted Hausdorff content of codimension `d` of `E ⊆ X` with respect to `μ`:
the infimum of `∑' i, μ (ball (x i) (r i)) / ENNReal.ofReal (r i ^ d)` over countable open-ball
coverings `E ⊆ ⋃ i, ball (x i) (r i)` with `0 < r i` and `ENNReal.ofReal (r i) ≤ ρ`. -/
def codimHausdorffContent (ρ : ℝ≥0∞) (d : ℝ) (μ : Measure X) (E : Set X) : ℝ≥0∞ :=
  sInf { val : ℝ≥0∞ |
    ∃ (S : Set ℕ) (x : S → X) (r : S → ℝ),
      (∀ i : S, 0 < r i ∧ ENNReal.ofReal (r i) ≤ ρ) ∧
      E ⊆ ⋃ i : S, Metric.ball (x i) (r i) ∧
      val = ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) }

lemma codimHausdorffContent_def (ρ : ℝ≥0∞) (d : ℝ) (μ : Measure X) (E : Set X) :
    codimHausdorffContent ρ d μ E =
      sInf { val : ℝ≥0∞ |
        ∃ (S : Set ℕ) (x : S → X) (r : S → ℝ),
          (∀ i : S, 0 < r i ∧ ENNReal.ofReal (r i) ≤ ρ) ∧
          E ⊆ ⋃ i : S, Metric.ball (x i) (r i) ∧
          val = ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) } :=
  rfl

/-- Upper bound on `codimHausdorffContent` from any countable open-ball cover. -/
theorem codimHausdorffContent_le_of_cover {ι : Type*} [Countable ι] {ρ : ℝ≥0∞} {d : ℝ}
    {μ : Measure X} {E : Set X} (x : ι → X) (r : ι → ℝ)
    (hr : ∀ i : ι, 0 < r i ∧ ENNReal.ofReal (r i) ≤ ρ)
    (hcov : E ⊆ ⋃ i : ι, Metric.ball (x i) (r i)) :
    codimHausdorffContent ρ d μ E ≤
      ∑' i : ι, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let S : Set ℕ := Set.range f
  let e : ι ≃ S := Equiv.ofInjective f hf
  refine sInf_le ⟨S, x ∘ e.symm, r ∘ e.symm, fun j ↦ hr (e.symm j), ?_, ?_⟩
  · refine hcov.trans (iUnion_subset fun i ↦ subset_iUnion_of_subset (e i) ?_)
    simp
  · rw [← e.symm.tsum_eq (fun i ↦ μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d))]
    rfl

/-- Single-ball upper bound for `codimHausdorffContent`. -/
theorem codimHausdorffContent_le_ball {ρ : ℝ≥0∞} {d : ℝ} {μ : Measure X} {E : Set X} {x : X}
    {r : ℝ} (hr0 : 0 < r) (hrρ : ENNReal.ofReal r ≤ ρ) (hE : E ⊆ Metric.ball x r) :
    codimHausdorffContent ρ d μ E ≤ μ (Metric.ball x r) / ENNReal.ofReal (r ^ d) := by
  have hle := codimHausdorffContent_le_of_cover (ι := Unit) (ρ := ρ) (d := d) (μ := μ) (E := E)
    (fun _ ↦ x) (fun _ ↦ r) (fun _ ↦ ⟨hr0, hrρ⟩) (hE.trans (subset_iUnion (fun _ ↦ _) ()))
  rwa [tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu)] at hle

/-- The empty set has zero codimension Hausdorff content. -/
@[simp]
theorem codimHausdorffContent_empty (ρ : ℝ≥0∞) (d : ℝ) (μ : Measure X) :
    codimHausdorffContent ρ d μ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ bot_le
  have hle := codimHausdorffContent_le_of_cover (ι := Empty) (ρ := ρ) (d := d) (μ := μ)
    (E := (∅ : Set X)) Empty.elim Empty.elim (fun e ↦ e.elim) (fun _ hx ↦ hx.elim)
  simpa only [tsum_empty] using hle

/-- Monotonicity of `codimHausdorffContent` under set inclusion. -/
theorem codimHausdorffContent_mono (ρ : ℝ≥0∞) (d : ℝ) (μ : Measure X) {E F : Set X}
    (hEF : E ⊆ F) : codimHausdorffContent ρ d μ E ≤ codimHausdorffContent ρ d μ F := by
  refine sInf_le_sInf ?_
  rintro _ ⟨S, x, r, hr, hcov, rfl⟩
  exact ⟨S, x, r, hr, hEF.trans hcov, rfl⟩

/-- Antitonicity of `codimHausdorffContent` in the radius bound `ρ`. -/
theorem codimHausdorffContent_antitone_radius {ρ₁ ρ₂ : ℝ≥0∞} (hρ : ρ₁ ≤ ρ₂) (d : ℝ)
    (μ : Measure X) (E : Set X) :
    codimHausdorffContent ρ₂ d μ E ≤ codimHausdorffContent ρ₁ d μ E := by
  refine sInf_le_sInf ?_
  rintro _ ⟨S, x, r, hr, hcov, rfl⟩
  exact ⟨S, x, r, fun i ↦ ⟨(hr i).1, (hr i).2.trans hρ⟩, hcov, rfl⟩

/-- Finite subadditivity of codimension Hausdorff content (`(haus subadditivity)`). -/
theorem codimHausdorffContent_union_le (ρ : ℝ≥0∞) (d : ℝ) (μ : Measure X) (E F : Set X) :
    codimHausdorffContent ρ d μ (E ∪ F) ≤
      codimHausdorffContent ρ d μ E + codimHausdorffContent ρ d μ F := by
  rcases eq_or_ne (codimHausdorffContent ρ d μ E) ⊤ with hE | hE_top
  · simp [hE]
  rcases eq_or_ne (codimHausdorffContent ρ d μ F) ⊤ with hF | hF_top
  · simp [hF]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨_, ⟨S₁, x₁, r₁, hr₁, hcov₁, rfl⟩, hlt₁⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hE_top hε2.ne')
  obtain ⟨_, ⟨S₂, x₂, r₂, hr₂, hcov₂, rfl⟩, hlt₂⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hF_top hε2.ne')
  let x : S₁ ⊕ S₂ → X := Sum.elim x₁ x₂
  let r : S₁ ⊕ S₂ → ℝ := Sum.elim r₁ r₂
  have hr : ∀ p : S₁ ⊕ S₂, 0 < r p ∧ ENNReal.ofReal (r p) ≤ ρ := by
    rintro (i | j)
    · exact hr₁ i
    · exact hr₂ j
  have hcov : E ∪ F ⊆ ⋃ p : S₁ ⊕ S₂, Metric.ball (x p) (r p) := by
    rintro z (hz | hz)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov₁ hz)
      exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov₂ hz)
      exact mem_iUnion.mpr ⟨Sum.inr j, hj⟩
  have hsum_eq :
      (∑' p : S₁ ⊕ S₂, μ (Metric.ball (x p) (r p)) / ENNReal.ofReal (r p ^ d)) =
        (∑' i : S₁, μ (Metric.ball (x₁ i) (r₁ i)) / ENNReal.ofReal (r₁ i ^ d)) +
          ∑' j : S₂, μ (Metric.ball (x₂ j) (r₂ j)) / ENNReal.ofReal (r₂ j ^ d) :=
    (CompleteLattice.summable (f := fun i : S₁ ↦
      μ (Metric.ball (x₁ i) (r₁ i)) / ENNReal.ofReal (r₁ i ^ d))).tsum_sum
      (CompleteLattice.summable (f := fun j : S₂ ↦
        μ (Metric.ball (x₂ j) (r₂ j)) / ENNReal.ofReal (r₂ j ^ d)))
  calc codimHausdorffContent ρ d μ (E ∪ F)
      ≤ ∑' p : S₁ ⊕ S₂, μ (Metric.ball (x p) (r p)) / ENNReal.ofReal (r p ^ d) :=
        codimHausdorffContent_le_of_cover x r hr hcov
    _ = (∑' i : S₁, μ (Metric.ball (x₁ i) (r₁ i)) / ENNReal.ofReal (r₁ i ^ d)) +
          ∑' j : S₂, μ (Metric.ball (x₂ j) (r₂ j)) / ENNReal.ofReal (r₂ j ^ d) := hsum_eq
    _ ≤ (codimHausdorffContent ρ d μ E + (ε : ℝ≥0∞) / 2) +
          (codimHausdorffContent ρ d μ F + (ε : ℝ≥0∞) / 2) := add_le_add hlt₁.le hlt₂.le
    _ = codimHausdorffContent ρ d μ E + codimHausdorffContent ρ d μ F +
          ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = codimHausdorffContent ρ d μ E + codimHausdorffContent ρ d μ F + ε := by
        rw [ENNReal.add_halves]

end CodimHausdorffContent

/-! ### 2. Restricted-vs-Unrestricted Hausdorff Content Comparison -/

section RestrictedComparison

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- On sets `E ⊆ ball O ρ` (`0 < ρ`), `ρ`-restricted Hausdorff content of codimension `d`
(`0 ≤ d ≤ σ`) is controlled by unrestricted Hausdorff content up to a constant depending only on
`c_μ` and `c_σ`. -/
theorem codimHausdorffContent_restricted_le_unrestricted {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) {d : ℝ} (hd0 : 0 ≤ d) (hdσ : d ≤ σ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ (O : X) {ρ : ℝ}, 0 < ρ → ∀ {E : Set X}, E ⊆ Metric.ball O ρ →
        codimHausdorffContent (ENNReal.ofReal ρ) d μ E ≤
          C * codimHausdorffContent ⊤ d μ E := by
  let C : ℝ≥0∞ := max 1 (ENNReal.ofReal (c_σ * c_μ ^ 3))
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hC_top : C < ⊤ := max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top
  refine ⟨C, hC_pos, hC_top, fun O {ρ} hρ {E} hEO ↦ ?_⟩
  suffices hinv :
      C⁻¹ * codimHausdorffContent (ENNReal.ofReal ρ) d μ E ≤ codimHausdorffContent ⊤ d μ E by
    calc codimHausdorffContent (ENNReal.ofReal ρ) d μ E
        = C * (C⁻¹ * codimHausdorffContent (ENNReal.ofReal ρ) d μ E) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hC_pos.ne' hC_top.ne, one_mul]
      _ ≤ C * codimHausdorffContent ⊤ d μ E := mul_le_mul_right hinv C
  rw [codimHausdorffContent_def ⊤]
  refine le_sInf ?_
  rintro _ ⟨S, x, r, hr, hcov, rfl⟩
  suffices hmul : codimHausdorffContent (ENNReal.ofReal ρ) d μ E ≤
      C * ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) by
    calc C⁻¹ * codimHausdorffContent (ENNReal.ofReal ρ) d μ E
        ≤ C⁻¹ * (C * ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d)) :=
          mul_le_mul_right hmul C⁻¹
      _ = ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC_pos.ne' hC_top.ne, one_mul]
  let S' : Type _ := {i : S // (Metric.ball (x i) (r i) ∩ E).Nonempty}
  have hS'_sub : (∑' i : S', μ (Metric.ball (x i.1) (r i.1)) / ENNReal.ofReal (r i.1 ^ d)) ≤
      ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) :=
    tsum_comp_le_tsum_of_injective Subtype.coe_injective
      (fun i : S ↦ μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d))
  by_cases hbig : ∃ i₀ : S', ρ ≤ r i₀.1
  · obtain ⟨i₀, hi₀_rad⟩ := hbig
    obtain ⟨y, hy_ball, hyE⟩ := i₀.2
    have hyO : dist y O < ρ := Metric.mem_ball.mp (hEO hyE)
    rw [Metric.mem_ball] at hy_ball
    have hr₀_pos : 0 < r i₀.1 := (hr i₀.1).1
    have h4r_sub : Metric.ball O (4 * r i₀.1) ⊆ Metric.ball (x i₀.1) ((2 : ℝ) ^ 3 * r i₀.1) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      have htri1 : dist z (x i₀.1) ≤ dist z y + dist y (x i₀.1) := dist_triangle z y (x i₀.1)
      have htri2 : dist z y ≤ dist z O + dist O y := dist_triangle z O y
      rw [dist_comm O y] at htri2
      linarith
    have hμ_doub : μ (Metric.ball O (4 * r i₀.1)) ≤
        ENNReal.ofReal (c_μ ^ 3) * μ (Metric.ball (x i₀.1) (r i₀.1)) :=
      (measure_mono h4r_sub).trans (hstand.measure_ball_two_pow_mul_le 3 (x i₀.1) hr₀_pos)
    have hrev := hσ.measure_ball_le O hρ (by linarith : ρ < 4 * r i₀.1)
    have hpow_le : (ρ / (4 * r i₀.1)) ^ σ ≤ ρ ^ d / r i₀.1 ^ d := by
      have hrat_pos : 0 < ρ / (4 * r i₀.1) := div_pos hρ (by positivity)
      have hrat_le1 : ρ / (4 * r i₀.1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h1 : (ρ / (4 * r i₀.1)) ^ σ ≤ (ρ / (4 * r i₀.1)) ^ d :=
        Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hdσ
      have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ d := Real.one_le_rpow (by norm_num) hd0
      have hden_ge : r i₀.1 ^ d ≤ (4 * r i₀.1) ^ d := by
        rw [Real.mul_rpow (by norm_num) hr₀_pos.le]
        exact le_mul_of_one_le_left (Real.rpow_nonneg hr₀_pos.le _) h4_ge
      calc (ρ / (4 * r i₀.1)) ^ σ ≤ (ρ / (4 * r i₀.1)) ^ d := h1
        _ = ρ ^ d / (4 * r i₀.1) ^ d := Real.div_rpow hρ.le (by positivity) d
        _ ≤ ρ ^ d / r i₀.1 ^ d :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hρ.le _) (Real.rpow_pos_of_pos hr₀_pos d)
              hden_ge
    have hcσ_nn : 0 ≤ c_σ := hσ.c_σ_pos.le
    have hcμ_nn : 0 ≤ c_μ ^ 3 := pow_nonneg hstand.c_μ_pos.le 3
    have hρd_pos : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
    have hρd_ne0 : ENNReal.ofReal (ρ ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr hρd_pos).ne'
    have hμO_le : μ (Metric.ball O ρ) ≤
        ENNReal.ofReal (c_σ * c_μ ^ 3) * ENNReal.ofReal (ρ ^ d) *
          (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d)) := by
      have hrpow_div : ENNReal.ofReal (ρ ^ d / r i₀.1 ^ d) =
          ENNReal.ofReal (ρ ^ d) / ENNReal.ofReal (r i₀.1 ^ d) :=
        ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr₀_pos d)
      calc μ (Metric.ball O ρ)
          ≤ ENNReal.ofReal c_σ * ENNReal.ofReal ((ρ / (4 * r i₀.1)) ^ σ) *
              μ (Metric.ball O (4 * r i₀.1)) := hrev
        _ ≤ ENNReal.ofReal c_σ * ENNReal.ofReal (ρ ^ d / r i₀.1 ^ d) *
              (ENNReal.ofReal (c_μ ^ 3) * μ (Metric.ball (x i₀.1) (r i₀.1))) := by
            gcongr
        _ = (ENNReal.ofReal c_σ * ENNReal.ofReal (c_μ ^ 3)) * ENNReal.ofReal (ρ ^ d) *
              (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d)) := by
            rw [hrpow_div, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            ring
        _ = ENNReal.ofReal (c_σ * c_μ ^ 3) * ENNReal.ofReal (ρ ^ d) *
              (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d)) := by
            rw [ENNReal.ofReal_mul hcσ_nn]
    have hball_le : codimHausdorffContent (ENNReal.ofReal ρ) d μ E ≤
        μ (Metric.ball O ρ) / ENNReal.ofReal (ρ ^ d) :=
      codimHausdorffContent_le_ball hρ le_rfl hEO
    have hdiv_le : μ (Metric.ball O ρ) / ENNReal.ofReal (ρ ^ d) ≤
        ENNReal.ofReal (c_σ * c_μ ^ 3) *
          (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d)) := by
      calc μ (Metric.ball O ρ) / ENNReal.ofReal (ρ ^ d)
          ≤ (ENNReal.ofReal (c_σ * c_μ ^ 3) * ENNReal.ofReal (ρ ^ d) *
              (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d))) /
              ENNReal.ofReal (ρ ^ d) := ENNReal.div_le_div_right hμO_le _
        _ = (ENNReal.ofReal (c_σ * c_μ ^ 3) *
              (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d)) *
              ENNReal.ofReal (ρ ^ d)) / ENNReal.ofReal (ρ ^ d) := by ring_nf
        _ = ENNReal.ofReal (c_σ * c_μ ^ 3) *
              (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d)) :=
            ENNReal.mul_div_cancel_right hρd_ne0 ENNReal.ofReal_ne_top
    have hterm_le : μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d) ≤
        ∑' i : S', μ (Metric.ball (x i.1) (r i.1)) / ENNReal.ofReal (r i.1 ^ d) :=
      le_tsum (fun i : S' ↦ μ (Metric.ball (x i.1) (r i.1)) / ENNReal.ofReal (r i.1 ^ d)) i₀
    calc codimHausdorffContent (ENNReal.ofReal ρ) d μ E
        ≤ μ (Metric.ball O ρ) / ENNReal.ofReal (ρ ^ d) := hball_le
      _ ≤ ENNReal.ofReal (c_σ * c_μ ^ 3) *
            (μ (Metric.ball (x i₀.1) (r i₀.1)) / ENNReal.ofReal (r i₀.1 ^ d)) := hdiv_le
      _ ≤ C * ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) := by
          gcongr
          · exact le_max_right _ _
          · exact hterm_le.trans hS'_sub
  · push Not at hbig
    have hE_cov : E ⊆ ⋃ i : S', Metric.ball (x i.1) (r i.1) := fun y hyE ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hyE)
      exact mem_iUnion.mpr ⟨⟨i, ⟨y, hi, hyE⟩⟩, hi⟩
    have hle_S' := codimHausdorffContent_le_of_cover (ρ := ENNReal.ofReal ρ) (d := d) (μ := μ)
      (fun i : S' ↦ x i.1) (fun i : S' ↦ r i.1)
      (fun i ↦ ⟨(hr i.1).1, ENNReal.ofReal_le_ofReal (hbig i).le⟩) hE_cov
    calc codimHausdorffContent (ENNReal.ofReal ρ) d μ E
        ≤ ∑' i : S', μ (Metric.ball (x i.1) (r i.1)) / ENNReal.ofReal (r i.1 ^ d) := hle_S'
      _ ≤ ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) := hS'_sub
      _ = 1 * ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) :=
          (one_mul _).symm
      _ ≤ C * ∑' i : S, μ (Metric.ball (x i) (r i)) / ENNReal.ofReal (r i ^ d) := by
          gcongr
          exact le_max_left _ _

end RestrictedComparison

end

end Papers.arxiv_2506_05037
