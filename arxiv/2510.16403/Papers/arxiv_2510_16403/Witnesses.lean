module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Phuc Nguyen, Thai-Hung Nguyen,
   Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, Trung-Hieu Huynh, "Applications of optimal error
   bounds for some generalized two-step iterative processes in Banach spaces", arXiv:2510.16403
   (v1), https://arxiv.org/abs/2510.16403. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16403.Comparison

/-!
# Joint-Hypothesis Non-Vacuity Witnesses for `arXiv:2510.16403v1`

Unconditional non-degenerate witnesses on $\Omega = [-1/2, 1/2] \subseteq \mathbb{R}$ with
$x^* = 0$ and $x_0 = 1/4 \ne x^*$ verifying simultaneous satisfiability of all hypotheses and
conclusions of every headline theorem in Sections 3 and 4, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_16403

open Filter Function Set
open scoped BigOperators Topology

private lemma witness_not_summable_const {c : ℝ} (hc : c ≠ 0) :
    ¬ Summable (fun _ : ℕ ↦ c) := fun hsum ↦ by
  have h0 : Tendsto (fun _ : ℕ ↦ c) atTop (nhds 0) := hsum.tendsto_atTop_zero
  exact hc (tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c) atTop (nhds c)) h0)

private lemma witness_isKappaAlphaNonexpansiveOn_Icc {κ α c : ℝ}
    (hκ : 0 ≤ κ) (hκα : κ ≤ α) (hα : α ≤ 1) (hc1 : κ ≤ |c|) (hc2 : |c| ≤ α) :
    IsKappaAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) κ α (fun x ↦ c * x) := by
  have hball : Metric.closedBall (0 : ℝ) (1 / 2) = Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext x; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsmul := isKappaAlphaNonexpansiveOn_smul_closedBall (X := ℝ) (r := 1 / 2)
    hκ hκα hα (by norm_num) hc1 hc2
  simpa only [hball, smul_eq_mul] using hsmul

private lemma witness_isAlphaNonexpansiveOn_Icc {α c : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : |c| ≤ α) :
    IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) α (fun x ↦ c * x) :=
  (witness_isKappaAlphaNonexpansiveOn_Icc le_rfl hα0 hα1 (abs_nonneg c) hc).isAlphaNonexpansiveOn

private lemma witness_isAdmissibleIG {κ₁ α₁ κ₂ α₂ c₁ c₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₁α₁ : κ₁ ≤ α₁) (hα₁ : α₁ ≤ 1)
    (hκ₂ : 0 ≤ κ₂) (hκ₂α₂ : κ₂ ≤ α₂) (hα₂ : α₂ ≤ 1)
    (hc₁1 : κ₁ ≤ |c₁|) (hc₁2 : |c₁| ≤ α₁) (hc₂1 : κ₂ ≤ |c₂|) (hc₂2 : |c₂| ≤ α₂) :
    IsAdmissibleIG κ₁ α₁ κ₂ α₂
      (Icc (-1 / 2 : ℝ) (1 / 2), fun x ↦ c₁ * x, fun x ↦ c₂ * x, 0, 1 / 4) :=
  (isAdmissibleIG_iff).mpr ⟨isClosed_Icc, convex_Icc (-1 / 2) (1 / 2),
    witness_isKappaAlphaNonexpansiveOn_Icc hκ₁ hκ₁α₁ hα₁ hc₁1 hc₁2,
    witness_isKappaAlphaNonexpansiveOn_Icc hκ₂ hκ₂α₂ hα₂ hc₂1 hc₂2,
    ⟨by norm_num, by norm_num⟩,
    show c₁ * 0 = 0 by ring, show c₂ * 0 = 0 by ring,
    ⟨by norm_num, by norm_num⟩⟩

private lemma witness_isAdmissibleG {κ₁ κ₂ β₁ β₂ α₁ α₂ c₁ c₂ d₁ d₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ₁β₁ : κ₁ ≤ β₁) (hβ₁ : β₁ ≤ 1)
    (hκ₂ : 0 ≤ κ₂) (hκ₂β₂ : κ₂ ≤ β₂) (hβ₂ : β₂ ≤ 1)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hc₁1 : κ₁ ≤ |c₁|) (hc₁2 : |c₁| ≤ β₁) (hc₂1 : κ₂ ≤ |c₂|) (hc₂2 : |c₂| ≤ β₂)
    (hd₁ : |d₁| ≤ α₁) (hd₂ : |d₂| ≤ α₂) :
    IsAdmissibleG (Icc (-1 / 2 : ℝ) (1 / 2)) κ₁ κ₂ β₁ β₂ α₁ α₂
      (fun x ↦ c₁ * x) (fun x ↦ c₂ * x) (fun x ↦ d₁ * x) (fun x ↦ d₂ * x) 0 (1 / 4) :=
  (isAdmissibleG_iff).mpr ⟨isClosed_Icc, convex_Icc (-1 / 2) (1 / 2),
    witness_isKappaAlphaNonexpansiveOn_Icc hκ₁ hκ₁β₁ hβ₁ hc₁1 hc₁2,
    witness_isKappaAlphaNonexpansiveOn_Icc hκ₂ hκ₂β₂ hβ₂ hc₂1 hc₂2,
    witness_isAlphaNonexpansiveOn_Icc hα₁0 hα₁1 hd₁,
    witness_isAlphaNonexpansiveOn_Icc hα₂0 hα₂1 hd₂,
    ⟨by norm_num, by norm_num⟩,
    show c₁ * 0 = 0 by ring, show c₂ * 0 = 0 by ring,
    show d₁ * 0 = 0 by ring, show d₂ * 0 = 0 by ring,
    ⟨by norm_num, by norm_num⟩⟩

/-- Non-vacuity witness for Theorem 3.3 (`\label{theo-U-IG}`) and Corollary 3.5
(`\label{cor-IG}`). -/
theorem witness_section_3_1_upper_and_convergence :
    let Ω : Set ℝ := Icc (-1 / 2) (1 / 2)
    let κ₁ : ℝ := 1 / 4; let α₁ : ℝ := 1 / 2; let κ₂ : ℝ := 1 / 8; let α₂ : ℝ := 1 / 4
    let T₁ : ℝ → ℝ := fun x ↦ (1 / 2) * x; let T₂ : ℝ → ℝ := fun x ↦ (1 / 4) * x
    let a : ℕ → ℝ := fun _ ↦ 1 / 2; let b : ℕ → ℝ := fun _ ↦ 1 / 2
    let xStar : ℝ := 0; let x₀ : ℝ := 1 / 4
    IsAdmissibleIG κ₁ α₁ κ₂ α₂ (Ω, T₁, T₂, xStar, x₀) ∧
      0 < α₁ + α₂ ∧ α₁ + α₂ < 2 ∧ x₀ ≠ xStar ∧
      (∀ n, a n ∈ Icc (0 : ℝ) 1) ∧ (∀ n, b n ∈ Icc (0 : ℝ) 1) ∧
      IsOptimalUpperErrorBound (IsAdmissibleIG (X := ℝ) κ₁ α₁ κ₂ α₂)
        (fun cfg ↦ ishikawaIterIG cfg.2.1 cfg.2.2.1 a b cfg.2.2.2.2)
        (fun cfg ↦ cfg.2.2.2.1) (upperBoundIG α₁ α₂ a b) ∧
      Tendsto (upperBoundIG α₁ α₂ a b) atTop (nhds 0) ∧
      Tendsto (ishikawaIterIG T₁ T₂ a b x₀) atTop (nhds xStar) := by
  dsimp only
  have hadm := witness_isAdmissibleIG (κ₁ := 1 / 4) (α₁ := 1 / 2) (κ₂ := 1 / 8) (α₂ := 1 / 4)
    (c₁ := 1 / 2) (c₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hΩ, hT₁, hT₂, hxStarΩ, hfp₁, hfp₂, hx₀⟩ := (isAdmissibleIG_iff).mp hadm
  have ha : ∀ n : ℕ, (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  have hdiv1 : ¬ Summable (fun k : ℕ ↦
      (1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) + 1 - (1 / 2 : ℝ)) +
        (1 - (1 / 4 : ℝ)) * (1 / 2 : ℝ)) := by
    have heq : (fun k : ℕ ↦
        (1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) + 1 - (1 / 2 : ℝ)) +
          (1 - (1 / 4 : ℝ)) * (1 / 2 : ℝ)) = fun _ ↦ 7 / 8 :=
      funext fun _ ↦ by norm_num
    rw [heq]; exact witness_not_summable_const (by norm_num)
  have hdiv2 : ¬ Summable (fun k : ℕ ↦
      (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) +
        (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) + (1 - (1 / 4 : ℝ)) * (1 / 2 : ℝ)) := by
    have heq : (fun k : ℕ ↦
        (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) +
          (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) + (1 - (1 / 4 : ℝ)) * (1 / 2 : ℝ)) =
        fun _ ↦ 7 / 8 :=
      funext fun _ ↦ by norm_num
    rw [heq]; exact witness_not_summable_const (by norm_num)
  refine ⟨hadm, by norm_num, by norm_num, by norm_num, ha, ha,
    isOptimalUpperErrorBound_upperBoundIG ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) ha ha,
    (tendsto_upperBoundIG_zero_iff_of_mem_Ioo ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ha ha).mpr hdiv2,
    tendsto_ishikawaIterIG_of_not_summable hΩ hT₁ hT₂ ha ha hxStarΩ hfp₁ hfp₂ hx₀ hdiv1⟩

/-- Non-vacuity witness for Theorem 3.4 (`\label{theo-L-IG}`), covering both the repaired general
bound ($\kappa_1 < \alpha_1$) and the optimal equality case ($\alpha_1 = \kappa_1 = 1$). -/
theorem witness_section_3_1_lower_bounds :
    (let Ω : Set ℝ := Icc (-1 / 2) (1 / 2)
     let κ₁ : ℝ := 1 / 2; let α₁ : ℝ := 3 / 4; let κ₂ : ℝ := 1 / 4; let α₂ : ℝ := 1 / 2
     let T₁ : ℝ → ℝ := fun x ↦ (1 / 2) * x; let T₂ : ℝ → ℝ := fun x ↦ (1 / 4) * x
     let a : ℕ → ℝ := fun _ ↦ 1 / 4; let b : ℕ → ℝ := fun _ ↦ 1 / 4
     IsAdmissibleIG κ₁ α₁ κ₂ α₂ (Ω, T₁, T₂, 0, 1 / 4) ∧
       (∀ k, a k < 1 / (1 + α₁)) ∧ (∀ k, b k < κ₁ / (κ₁ + α₂)) ∧
       IsLowerErrorBound (lowerBoundG 1 κ₁ α₁ α₂ a b) (ishikawaIterIG T₁ T₂ a b (1 / 4)) 0) ∧
    (let Ω : Set ℝ := Icc (-1 / 2) (1 / 2)
     let κ₁ : ℝ := 1; let κ₂ : ℝ := 1 / 4; let α₂ : ℝ := 1 / 2
     let T₁ : ℝ → ℝ := fun x ↦ 1 * x; let T₂ : ℝ → ℝ := fun x ↦ (1 / 4) * x
     let a : ℕ → ℝ := fun _ ↦ 1 / 4; let b : ℕ → ℝ := fun _ ↦ 1 / 4
     IsAdmissibleIG κ₁ κ₁ κ₂ α₂ (Ω, T₁, T₂, 0, 1 / 4) ∧
       (∀ k, a k < 1 / (1 + κ₁)) ∧ (∀ k, b k < κ₁ / (κ₁ + α₂)) ∧
       IsOptimalLowerErrorBound (IsAdmissibleIG (X := ℝ) κ₁ κ₁ κ₂ α₂)
         (fun cfg ↦ ishikawaIterIG cfg.2.1 cfg.2.2.1 a b cfg.2.2.2.2)
         (fun cfg ↦ cfg.2.2.2.1) (lowerBoundIG κ₁ α₂ a b) ∧
       Tendsto (lowerBoundIG κ₁ α₂ a b) atTop (nhds 0)) := by
  dsimp only
  have hadm1 := witness_isAdmissibleIG (κ₁ := 1 / 2) (α₁ := 3 / 4) (κ₂ := 1 / 4) (α₂ := 1 / 2)
    (c₁ := 1 / 2) (c₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hΩ1, hT1₁, hT1₂, hxS1, hfp1₁, hfp1₂, hx01⟩ := (isAdmissibleIG_iff).mp hadm1
  have hadm2 := witness_isAdmissibleIG (κ₁ := 1) (α₁ := 1) (κ₂ := 1 / 4) (α₂ := 1 / 2)
    (c₁ := 1) (c₂ := 1 / 4) zero_le_one le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha4 : ∀ _ : ℕ, (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 / 4 : ℝ) + 1 / 4) := by
    have heq : (fun _ : ℕ ↦ (1 / 4 : ℝ) + 1 / 4) = fun _ ↦ 1 / 2 := funext fun _ ↦ by norm_num
    rw [heq]; exact witness_not_summable_const (by norm_num)
  refine ⟨⟨hadm1, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      isLowerErrorBound_lowerBoundG_of_IG hΩ1 hT1₁ hT1₂ ha4 ha4
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hxS1 hfp1₁ hfp1₂ hx01⟩,
    ⟨hadm2, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      isOptimalLowerErrorBound_lowerBoundIG ⟨zero_le_one, le_rfl⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) ha4 ha4
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
      (tendsto_lowerBoundIG_zero_iff_of_eq_one rfl ⟨by norm_num, by norm_num⟩ ha4 ha4
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).mpr hdiv⟩⟩

/-- Non-vacuity witness for Theorem 3.6 (`\label{theo-U-G}`), Theorem 3.7 (`\label{theo-L-G}`),
and the repaired convergence theorems in Corollary 3.8 (`\label{cor-G}`). -/
theorem witness_section_3_2_G_bounds_and_convergence :
    let Ω : Set ℝ := Icc (-1 / 2) (1 / 2)
    let κ₁ : ℝ := 1; let κ₂ : ℝ := 1; let β₁ : ℝ := 1; let β₂ : ℝ := 1
    let α₁ : ℝ := 1 / 2; let α₂ : ℝ := 1 / 2
    let S₁ : ℝ → ℝ := fun x ↦ 1 * x; let S₂ : ℝ → ℝ := fun x ↦ 1 * x
    let T₁ : ℝ → ℝ := fun x ↦ (1 / 2) * x; let T₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x
    let a : ℕ → ℝ := fun _ ↦ 1 / 3; let b : ℕ → ℝ := fun _ ↦ 1 / 3
    let xStar : ℝ := 0; let x₀ : ℝ := 1 / 4
    IsAdmissibleG Ω κ₁ κ₂ β₁ β₂ α₁ α₂ S₁ S₂ T₁ T₂ xStar x₀ ∧
      0 < α₁ + α₂ + β₁ + β₂ ∧ α₁ + α₂ + β₁ + β₂ < 4 ∧ x₀ ≠ xStar ∧
      (∀ n, a n ∈ Icc (0 : ℝ) 1) ∧ (∀ n, b n ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, a n < 1 / (1 + α₁)) ∧ (∀ n, b n < 1 / (1 + α₂)) ∧
      IsOptimalUpperErrorBound
        (fun t : Set ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × ℝ × ℝ ↦
          IsAdmissibleG t.1 κ₁ κ₂ β₁ β₂ α₁ α₂ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
            t.2.2.2.2.2.1 t.2.2.2.2.2.2)
        (fun t ↦ generalizedIterG t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 a b t.2.2.2.2.2.2)
        (fun t ↦ t.2.2.2.2.2.1) (upperBoundG α₁ α₂ β₁ β₂ a b) ∧
      IsOptimalLowerErrorBound
        (fun t : Set ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × ℝ × ℝ ↦
          IsAdmissibleG t.1 κ₁ κ₂ β₁ β₂ α₁ α₂ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
            t.2.2.2.2.2.1 t.2.2.2.2.2.2)
        (fun t ↦ generalizedIterG t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 a b t.2.2.2.2.2.2)
        (fun t ↦ t.2.2.2.2.2.1) (lowerBoundG κ₁ κ₂ α₁ α₂ a b) ∧
      Tendsto (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) atTop (nhds xStar) := by
  dsimp only
  have hadm := witness_isAdmissibleG (κ₁ := 1) (κ₂ := 1) (β₁ := 1) (β₂ := 1)
    (α₁ := 1 / 2) (α₂ := 1 / 2) (c₁ := 1) (c₂ := 1) (d₁ := 1 / 2) (d₂ := 1 / 2)
    zero_le_one le_rfl le_rfl zero_le_one le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hΩ, hS₁, hS₂, hT₁, hT₂, hxStarΩ, hfp₁, hfp₂, hfp₃, hfp₄, hx₀⟩ :=
    (isAdmissibleG_iff).mp hadm
  have ha3 : ∀ _ : ℕ, (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 / 3 : ℝ) + 1 / 3) := by
    have heq : (fun _ : ℕ ↦ (1 / 3 : ℝ) + 1 / 3) = fun _ ↦ 2 / 3 := funext fun _ ↦ by norm_num
    rw [heq]; exact witness_not_summable_const (by norm_num)
  refine ⟨hadm, by norm_num, by norm_num, by norm_num, ha3, ha3,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    isOptimalUpperErrorBound_upperBoundG zero_le_one le_rfl le_rfl zero_le_one le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha3 ha3,
    isOptimalLowerErrorBound_lowerBoundG zero_le_one le_rfl le_rfl zero_le_one le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha3 ha3
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
    (tendsto_generalizedIterG_iff_of_eq_one hΩ rfl rfl (by norm_num) (by norm_num) ha3 ha3
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hS₁ hS₂ hT₁ hT₂
      hxStarΩ hfp₁ hfp₂ hfp₃ hfp₄ hx₀ (by norm_num)).mpr hdiv⟩

/-- Non-vacuity witness for Theorem 4.2 (`\label{theo-IG-and-I}`) in both Case `(i)` and Case
`(ii)`. -/
theorem witness_theorem_4_2_IG_faster_than_I :
    (let T₁ : ℝ → ℝ := fun _ ↦ 0; let T₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x
     let a : ℕ → ℝ := fun _ ↦ 1 / 2; let b : ℕ → ℝ := fun _ ↦ 1 / 8
     Tendsto (ishikawaIterIG T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       Tendsto (ishikawaIterI T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b (1 / 4))
         (ishikawaIterI T₁ T₂ a b (1 / 4)) 0) ∧
    (let T₁ : ℝ → ℝ := fun _ ↦ 0; let T₂ : ℝ → ℝ := fun x ↦ 1 * x
     let a : ℕ → ℝ := fun _ ↦ 1 / 2; let b : ℕ → ℝ := fun _ ↦ 1 / 8
     Tendsto (ishikawaIterIG T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       Tendsto (ishikawaIterI T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b (1 / 4))
         (ishikawaIterI T₁ T₂ a b (1 / 4)) 0) := by
  dsimp only
  have hconv : Convex ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) := convex_Icc (-1 / 2 : ℝ) (1 / 2)
  have hx0 : (1 / 4 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hxs : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hT1 : IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) 0 (fun _ ↦ 0) := by
    simpa using witness_isAlphaNonexpansiveOn_Icc (c := 0) le_rfl zero_le_one (by norm_num)
  have hT2a : IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) (1 / 2) (fun x ↦ (1 / 2) * x) :=
    witness_isAlphaNonexpansiveOn_Icc (by norm_num) (by norm_num) (by norm_num)
  have hT2b : IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) 1 (fun x ↦ 1 * x) :=
    witness_isAlphaNonexpansiveOn_Icc zero_le_one le_rfl (by norm_num)
  have ha : ∀ _ : ℕ, (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  have hb : ∀ _ : ℕ, (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  refine ⟨?_, ?_⟩
  · refine theorem_4_2_IG_faster_than_I hconv ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
      hT1 hT2a ha hb hx0 hxs rfl (show (1 / 2 : ℝ) * 0 = 0 by ring) (δ := 1 / 2)
      (by norm_num) (fun _ ↦ by norm_num) ?_ (Or.inl ⟨by norm_num,
        witness_not_summable_const (by norm_num : (1 / 8 : ℝ) ≠ 0)⟩)
    have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ((1 - (0 : ℝ)) * ((1 / 2 : ℝ) + 1) +
          ((0 : ℝ) - 1 / 2 - (1 + 1 / 2) / (1 / 2)) * (1 / 8 : ℝ)) =
        (n + 1 : ℝ) * (17 / 16) := fun n ↦ by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hsum_eq]
    exact Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 17 / 16)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  · refine theorem_4_2_IG_faster_than_I hconv ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      hT1 hT2b ha hb hx0 hxs rfl (show (1 : ℝ) * 0 = 0 by ring) (δ := 1 / 2)
      (by norm_num) (fun _ ↦ by norm_num) ?_ (Or.inr ⟨zero_lt_one, rfl, ?_, ?_⟩)
    · have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ((1 - (0 : ℝ)) * ((1 / 2 : ℝ) + 1) +
            ((0 : ℝ) - 1 - (1 + 1) / (1 / 2)) * (1 / 8 : ℝ)) =
          (n + 1 : ℝ) * (7 / 8) := fun n ↦ by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hsum_eq]
      exact Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 7 / 8)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    · have heq : (fun _ : ℕ ↦ (1 / 2 : ℝ) - 1 / 8 + 1) = fun _ ↦ 11 / 8 :=
        funext fun _ ↦ by norm_num
      rw [heq]; exact witness_not_summable_const (by norm_num)
    · have heq : (fun _ : ℕ ↦ (1 / 2 : ℝ) * (1 / 8)) = fun _ ↦ 1 / 16 :=
        funext fun _ ↦ by norm_num
      rw [heq]; exact witness_not_summable_const (by norm_num)

/-- Non-vacuity witness for Theorem 4.3 (`\label{theo-IG-and-IM}`) in both Case `(i)` and Case
`(ii)`. -/
theorem witness_theorem_4_3_IG_faster_than_IM :
    (let T₁ : ℝ → ℝ := fun x ↦ (1 / 4) * x; let T₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x
     let a : ℕ → ℝ := fun _ ↦ 1 / 8; let b : ℕ → ℝ := fun _ ↦ 1 / 8
     Tendsto (ishikawaIterIG T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       Tendsto (ishikawaIterIM T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b (1 / 4))
         (ishikawaIterIM T₁ T₂ a b (1 / 4)) 0) ∧
    (let T₁ : ℝ → ℝ := fun x ↦ (1 / 4) * x; let T₂ : ℝ → ℝ := fun x ↦ 1 * x
     let a : ℕ → ℝ := fun _ ↦ 1 / 8; let b : ℕ → ℝ := fun _ ↦ 1 / 8
     Tendsto (ishikawaIterIG T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       Tendsto (ishikawaIterIM T₁ T₂ a b (1 / 4)) atTop (nhds 0) ∧
       ConvergesFasterThan (ishikawaIterIG T₁ T₂ a b (1 / 4))
         (ishikawaIterIM T₁ T₂ a b (1 / 4)) 0) := by
  dsimp only
  have hconv : Convex ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) := convex_Icc (-1 / 2 : ℝ) (1 / 2)
  have hx0 : (1 / 4 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hxs : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hT1 : IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) (1 / 4) (fun x ↦ (1 / 4) * x) :=
    witness_isAlphaNonexpansiveOn_Icc (by norm_num) (by norm_num) (by norm_num)
  have hT2a : IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) (1 / 2) (fun x ↦ (1 / 2) * x) :=
    witness_isAlphaNonexpansiveOn_Icc (by norm_num) (by norm_num) (by norm_num)
  have hT2b : IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) 1 (fun x ↦ 1 * x) :=
    witness_isAlphaNonexpansiveOn_Icc zero_le_one le_rfl (by norm_num)
  have ha : ∀ _ : ℕ, (1 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  refine ⟨?_, ?_⟩
  · refine theorem_4_3_IG_faster_than_IM hconv ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      hT1 hT2a ha ha hx0 hxs (show (1 / 4 : ℝ) * 0 = 0 by ring) (show (1 / 2 : ℝ) * 0 = 0 by ring)
      (ε := 3 / 4) (τ := 3 / 4) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) ?_
      (Or.inl ⟨by norm_num, witness_not_summable_const (by norm_num : (1 / 8 : ℝ) ≠ 0)⟩)
    have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ((1 - (1 / 4 : ℝ)) * (1 / 8 : ℝ) +
          ((1 / 4 - 1 / 2) / ((3 / 4) * (3 / 4))) * (1 / 8 : ℝ) +
          1 - (1 / 4) / ((3 / 4) * (3 / 4))) =
        (n + 1 : ℝ) * (19 / 32) := fun n ↦ by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hsum_eq]
    exact Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 19 / 32)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  · refine theorem_4_3_IG_faster_than_IM hconv ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩
      hT1 hT2b ha ha hx0 hxs (show (1 / 4 : ℝ) * 0 = 0 by ring) (show (1 : ℝ) * 0 = 0 by ring)
      (ε := 3 / 4) (τ := 3 / 4) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) ?_
      (Or.inr ⟨by norm_num, rfl, witness_not_summable_const (by norm_num : (1 / 8 : ℝ) ≠ 0), ?_⟩)
    · have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ((1 - (1 / 4 : ℝ)) * (1 / 8 : ℝ) +
            ((1 / 4 - 1) / ((3 / 4) * (3 / 4))) * (1 / 8 : ℝ) +
            1 - (1 / 4) / ((3 / 4) * (3 / 4))) =
          (n + 1 : ℝ) * (139 / 288) := fun n ↦ by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hsum_eq]
      exact Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 139 / 288)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    · have heq : (fun _ : ℕ ↦ (1 / 8 : ℝ) - 1 / 8 + 1) = fun _ ↦ 1 :=
        funext fun _ ↦ by norm_num
      rw [heq]; exact witness_not_summable_const one_ne_zero

/-- Non-vacuity witness for Theorem 4.4 (parts `(i)` and `(ii)`) and Theorem 4.5. -/
theorem witness_theorems_4_4_and_4_5 :
    (let S₁ : ℝ → ℝ := fun x ↦ (1 / 2) * x; let S₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x
     let T₁ : ℝ → ℝ := fun x ↦ (1 / 2) * x; let T₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x
     let a : ℕ → ℝ := fun _ ↦ 1 / 6; let b : ℕ → ℝ := fun _ ↦ 1 / 6
     ConvergesFasterThan (generalizedIterG S₁ S₂ T₁ T₂ a b (1 / 4))
       (ishikawaIterI T₁ T₂ a b (1 / 4)) 0 ∧
     ConvergesFasterThan (generalizedIterG S₁ S₂ T₁ T₂ a b (1 / 4))
       (ishikawaIterIM T₁ T₂ a b (1 / 4)) 0) ∧
    (let S₁ : ℝ → ℝ := fun x ↦ (1 / 2) * x; let S₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x
     let T₁ : ℝ → ℝ := fun x ↦ (3 / 4) * x; let T₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x
     let a : ℕ → ℝ := fun _ ↦ 0; let b : ℕ → ℝ := fun _ ↦ 0
     ConvergesFasterThan (generalizedIterG S₁ S₂ T₁ T₂ a b (1 / 4))
       (ishikawaIterIG T₁ T₂ a b (1 / 4)) 0) := by
  dsimp only
  have hconv : Convex ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) := convex_Icc (-1 / 2 : ℝ) (1 / 2)
  have hx0 : (1 / 4 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hxs : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hS_ka : IsKappaAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) (1 / 4) (1 / 2)
      (fun x ↦ (1 / 2) * x) :=
    witness_isKappaAlphaNonexpansiveOn_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hS_a : IsAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) (1 / 2) (fun x ↦ (1 / 2) * x) :=
    witness_isAlphaNonexpansiveOn_Icc (by norm_num) (by norm_num) (by norm_num)
  have hT1_45 : IsKappaAlphaNonexpansiveOn (Icc (-1 / 2 : ℝ) (1 / 2)) (3 / 4) 1
      (fun x ↦ (3 / 4) * x) :=
    witness_isKappaAlphaNonexpansiveOn_Icc (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num)
  have ha6 : ∀ _ : ℕ, (1 / 6 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  have ha0 : ∀ _ : ℕ, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  have hfp2 : IsFixedPt (fun x : ℝ ↦ (1 / 2) * x) 0 := show (1 / 2 : ℝ) * 0 = 0 by ring
  have hfp3 : IsFixedPt (fun x : ℝ ↦ (3 / 4) * x) 0 := show (3 / 4 : ℝ) * 0 = 0 by ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine generalizedIterG_convergesFasterThan_ishikawaIterI hconv
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      hS_ka hS_ka hS_a hS_a ha6 ha6 hx0 hxs hfp2 hfp2 hfp2 hfp2 (fun _ ↦ by norm_num) ?_
    have heq : (fun _ : ℕ ↦ (1 - (1 / 2 : ℝ)) / (1 - 1 / 2 + 2 * (1 / 2)) - 1 / 6) =
        fun _ ↦ 1 / 6 := funext fun _ ↦ by norm_num
    rw [heq]; exact witness_not_summable_const (by norm_num)
  · refine generalizedIterG_convergesFasterThan_ishikawaIterIM hconv
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      hS_ka hS_ka hS_a hS_a ha6 ha6 hx0 hxs hfp2 hfp2 hfp2 hfp2
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ?_
    have heq : (fun _ : ℕ ↦ ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2 + 2 * (1 / 2)) - 1 / 6) +
        ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2 + 2 * (1 / 2)) - 1 / 6)) = fun _ ↦ 1 / 3 :=
      funext fun _ ↦ by norm_num
    rw [heq]; exact witness_not_summable_const (by norm_num)
  · refine generalizedIterG_convergesFasterThan_ishikawaIterIG hconv
      ⟨zero_lt_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      ha0 ha0 (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      hT1_45 hS_a hS_a hS_a hx0 hxs hfp3 hfp2 hfp2 hfp2 ?_
    have heq : (fun _ : ℕ ↦ ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2 + 2 * (1 : ℝ)) - 0) +
        ((3 / 4 - (1 / 2 : ℝ)) / (3 / 4 - 1 / 2 + 2 * (1 / 2)) - 0)) = fun _ ↦ 2 / 5 :=
      funext fun _ ↦ by norm_num
    rw [heq]; exact witness_not_summable_const (by norm_num)

end Papers.arxiv_2510_16403
