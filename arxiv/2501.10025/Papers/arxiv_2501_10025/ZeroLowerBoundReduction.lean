module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.MinimaxRate

/-!
# Zero-Lower-Bound Half-Lift Reduction and Small-`ε` TV Modulus (`arxiv-2501.10025`)

Formalizes two components of `arXiv:2501.10025v1` (`main.tex`):

1. Small-$\epsilon$ TV–$L_2$ modulus sandwich (`Remark`, `main.tex:174-176`): for star-shaped
   `F ⊆ ambientDensityClass μ α β` and small `ε < tvDiam μ F / 3` (`2 / N ≤ ε ≤ 1 / 3`),
   `ε ^ 2 ≤ xiEpsilon μ F N ε ≤ 3 * (β - α) * ε`.
2. Half-lift reduction `G := {(f_α + f) / 2 : f ∈ F}` (`Proposition 13` of Shrotriya–Neykov 2023)
   for zero-lower-bounded classes `F ⊆ ambientDensityClass μ 0 β`: preserves star-convexity around
   an `α`-lower-bounded star center `f_α ∈ F`, shifts the ambient lower bound from `0` to `α / 2`,
   halves $L_2$ norms and diameter, preserves local metric entropy under `τ ↦ τ / 2` (yielding
   `(1 / 2) * tauStar_F ≤ tauStar_G ≤ tauStar_F`), preserves Condition 1 with `c₀ ↦ c₀ / 4`, and
   yields the minimax lower bound for Proposition `Extending results to zero lower bound`
   (`main.tex:605-607`) when `StarConvex ℝ f_α F`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

/-! ### 1. Small-`ε` Total-Variation / `L_2` Modulus Remark (`main.tex:174-176`) -/

section SmallEpsRemark

variable {B : Type*} [MeasurableSpace B]

private lemma probTvDist_ambient_eq' {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {f g : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    (hg : g ∈ ambientDensityClass μ α β) :
    probTvDist (densityMeasure μ f) (densityMeasure μ g) = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ :=
  probTvDist_densityMeasure_eq hf.1 hg.1 (fun x ↦ hα.trans (hf.2.1 x).1)
    (fun x ↦ hα.trans (hg.2.1 x).1) (integrable_of_integral_eq_one hf.2.2)
    (integrable_of_integral_eq_one hg.2.2)

/-- On a star-shaped density class `F ⊆ ambientDensityClass μ α β` (`0 ≤ α`), any
`0 ≤ ε < tvDiam μ F / 2` (in particular `0 ≤ ε < tvDiam μ F / 3`) is realized exactly as the total
variation distance between two densities in `F` (`Remark`, `main.tex:174-176`). -/
theorem exists_pair_probTvDist_eq_of_lt_half_tvDiam {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_diam : ε < tvDiam μ F / 2) :
    ∃ f₁ ∈ F, ∃ f₂ ∈ F, probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) = ε := by
  rcases hε0.eq_or_lt with rfl | hε_pos
  · exact ⟨f₀, hf₀, f₀, hf₀, probTvDist_self _⟩
  · have hS_ne : {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
        r = probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂)}.Nonempty :=
      ⟨0, f₀, hf₀, f₀, hf₀, (probTvDist_self _).symm⟩
    rw [tvDiam_def] at hε_diam
    obtain ⟨_, ⟨g₁, hg₁, g₂, hg₂, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup hS_ne (by linarith : 2 * ε < sSup _)
    have _ := isProbabilityMeasure_densityMeasure hα (hF hf₀)
    have _ := isProbabilityMeasure_densityMeasure hα (hF hg₁)
    have _ := isProbabilityMeasure_densityMeasure hα (hF hg₂)
    have htri : probTvDist (densityMeasure μ g₁) (densityMeasure μ g₂) ≤
        probTvDist (densityMeasure μ g₁) (densityMeasure μ f₀) +
          probTvDist (densityMeasure μ g₂) (densityMeasure μ f₀) := by
      simpa [probTvDist_comm (densityMeasure μ f₀) (densityMeasure μ g₂)] using
        probTvDist_triangle (densityMeasure μ g₁) (densityMeasure μ f₀) (densityMeasure μ g₂)
    obtain ⟨g, hgF, hg_gt⟩ :
        ∃ g ∈ F, ε < probTvDist (densityMeasure μ g) (densityMeasure μ f₀) := by
      by_cases h1 : ε < probTvDist (densityMeasure μ g₁) (densityMeasure μ f₀)
      · exact ⟨g₁, hg₁, h1⟩
      · exact ⟨g₂, hg₂, by linarith⟩
    let d : ℝ := probTvDist (densityMeasure μ g) (densityMeasure μ f₀)
    have hd_pos : 0 < d := hε_pos.trans hg_gt
    let t : ℝ := ε / d
    have ht0 : 0 ≤ t := (div_pos hε_pos hd_pos).le
    have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr hg_gt.le
    let f₁ : B → ℝ := (1 - t) • f₀ + t • g
    have hf₁F : f₁ ∈ F := hstar hgF (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    refine ⟨f₁, hf₁F, f₀, hf₀, ?_⟩
    rw [probTvDist_ambient_eq' hα (hF hf₁F) (hF hf₀)]
    have hpt : ∀ x, |f₁ x - f₀ x| = t * |g x - f₀ x| := fun x ↦ by
      rw [show f₁ x - f₀ x = t * (g x - f₀ x) by dsimp [f₁]; ring, abs_mul, abs_of_nonneg ht0]
    simp_rw [hpt, integral_const_mul]
    rw [show (1 / 2 : ℝ) * (t * ∫ x, |g x - f₀ x| ∂μ) = t * d by
      rw [show d = _ from probTvDist_ambient_eq' hα (hF hgF) (hF hf₀)]; ring]
    exact div_mul_cancel₀ ε hd_pos.ne'

/-- Lower bound `ε ^ 2 ≤ xiEpsilon μ F N ε` when `2 / N ≤ ε ≤ 1 / 3` and
`ε < tvDiam μ F / 3` (`Remark`, `main.tex:174-176`). -/
theorem xiEpsilon_ge_sq_of_lt_third_tvDiam {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hεN : (2 : ℝ) / N ≤ ε) (hε : ε ≤ 1 / 3)
    (hε_diam : ε < tvDiam μ F / 3) :
    ε ^ 2 ≤ xiEpsilon μ F N ε := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεN
  have hhalf_lt : ε / 2 < tvDiam μ F / 2 := by linarith
  obtain ⟨f₁, hf₁, f₂, hf₂, htv⟩ :=
    exists_pair_probTvDist_eq_of_lt_half_tvDiam hα hF hf₀ hstar (by linarith) hhalf_lt
  have h1N : 1 / (N : ℝ) ≤ ε / 2 := by
    rw [show (1 : ℝ) / N = (2 / (N : ℝ)) / 2 by ring]; linarith
  let ε' : ℝ := ε - 1 / (N : ℝ)
  have hε'_ge : ε / 2 ≤ ε' := by dsimp [ε']; linarith
  have hε'_lt1 : ε' < 1 := by dsimp [ε']; linarith [one_div_pos.mpr hNpos]
  have hratio_ge : ε / 2 ≤ ε' / (1 - ε') :=
    (le_div_iff₀ (sub_pos.mpr hε'_lt1)).mpr (by nlinarith)
  have hcs := probTvDist_densityMeasure_le_half_l2Norm hα (hF hf₁) (hF hf₂)
  rw [htv] at hcs
  have hl2_ge : ε ≤ l2Norm μ (f₁ - f₂) := by linarith
  have hsq : ε ^ 2 ≤ l2Norm μ (f₁ - f₂) ^ 2 := pow_le_pow_left₀ hε0.le hl2_ge 2
  exact hsq.trans (le_csSup (bddAbove_xiEpsilon_set hF N ε)
    ⟨f₁, hf₁, f₂, hf₂, htv.le.trans hratio_ge, rfl⟩)

/-- Full two-sided small-`ε` sandwich `ε ^ 2 ≤ xiEpsilon μ F N ε ≤ 3 * (β - α) * ε`
(`Remark`, `main.tex:174-176`). -/
theorem xiEpsilon_remark_sandwich {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hεN : (2 : ℝ) / N ≤ ε) (hε : ε ≤ 1 / 3) (hε_diam : ε < tvDiam μ F / 3) :
    ε ^ 2 ≤ xiEpsilon μ F N ε ∧ xiEpsilon μ F N ε ≤ 3 * (β - α) * ε :=
  have hε0 : 0 ≤ ε := (div_nonneg zero_le_two (Nat.cast_nonneg N)).trans hεN
  ⟨xiEpsilon_ge_sq_of_lt_third_tvDiam hα hF hf₀ hstar hN hεN hε hε_diam,
    xiEpsilon_le_three_mul_sub_mul hα hαβ hF hN hε0 hε⟩

end SmallEpsRemark

/-! ### 2. Half-Lift Map `halfLiftMap` and Half-Lifted Density Class `halfLiftClass` -/

section HalfLiftMap

variable {B : Type*}

/-- Pointwise midpoint average `(1 / 2) • f_α + (1 / 2) • f` shifting a density `f` toward an
`α`-lower-bounded reference density `f_α`. -/
@[expose] noncomputable def halfLiftMap (f_α f : B → ℝ) : B → ℝ :=
  (1 / 2 : ℝ) • f_α + (1 / 2 : ℝ) • f

lemma halfLiftMap_def (f_α f : B → ℝ) :
    halfLiftMap f_α f = (1 / 2 : ℝ) • f_α + (1 / 2 : ℝ) • f := rfl

@[simp]
theorem halfLiftMap_apply (f_α f : B → ℝ) (x : B) :
    halfLiftMap f_α f x = (1 / 2 : ℝ) * f_α x + (1 / 2 : ℝ) * f x := rfl

lemma halfLiftMap_sub (f_α f₁ f₂ : B → ℝ) :
    halfLiftMap f_α f₁ - halfLiftMap f_α f₂ = (1 / 2 : ℝ) • (f₁ - f₂) := by
  ext x; simp only [Pi.sub_apply, halfLiftMap_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Half-lifted density class `{(f_α + f) / 2 : f ∈ F}` (`Proposition 13` of Shrotriya–Neykov
2023). -/
@[expose] noncomputable def halfLiftClass (f_α : B → ℝ) (F : Set (B → ℝ)) : Set (B → ℝ) :=
  halfLiftMap f_α '' F

lemma halfLiftClass_def (f_α : B → ℝ) (F : Set (B → ℝ)) :
    halfLiftClass f_α F = halfLiftMap f_α '' F := rfl

@[simp]
theorem mem_halfLiftClass_iff (f_α : B → ℝ) (F : Set (B → ℝ)) (g : B → ℝ) :
    g ∈ halfLiftClass f_α F ↔ ∃ f ∈ F, halfLiftMap f_α f = g := Iff.rfl

theorem halfLiftClass_subset {f_α : B → ℝ} {F : Set (B → ℝ)} (hstar : StarConvex ℝ f_α F) :
    halfLiftClass f_α F ⊆ F := by
  rintro _ ⟨f, hf, rfl⟩
  exact hstar hf (by norm_num) (by norm_num) (by norm_num)

theorem f_alpha_mem_halfLiftClass {f_α : B → ℝ} {F : Set (B → ℝ)} (hf_α : f_α ∈ F) :
    f_α ∈ halfLiftClass f_α F :=
  ⟨f_α, hf_α, by ext x; simp only [halfLiftMap_apply]; ring⟩

theorem starConvex_halfLiftClass {f_α : B → ℝ} {F : Set (B → ℝ)} (hstar : StarConvex ℝ f_α F) :
    StarConvex ℝ f_α (halfLiftClass f_α F) := by
  rintro _ ⟨f, hf, rfl⟩ a b ha hb hab
  refine ⟨a • f_α + b • f, hstar hf ha hb hab, ?_⟩
  ext x
  simp only [halfLiftMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (1 / 2 : ℝ) * f_α x + 1 / 2 * (a * f_α x + b * f x) =
      ((a + b) / 2) * f_α x + (1 / 2) * (a * f_α x + b * f x) by rw [hab]]
  ring

end HalfLiftMap

/-! ### 3. Structural, Metric, Local-Entropy, and Condition-1 Transfer -/

section HalfLiftTransfer

variable {B : Type*} [MeasurableSpace B]

lemma alpha_le_beta_of_mem_ambient {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    {f_α : B → ℝ} (hf_α : f_α ∈ ambientDensityClass μ 0 β) (hα_lb : ∀ x, α ≤ f_α x) :
    α ≤ β := by
  have ⟨x₀⟩ : Nonempty B := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : μ Set.univ = 0 := by simp [Measure.eq_zero_of_isEmpty μ]
    have h1 : μ Set.univ = 1 := measure_univ
    simp [h0] at h1
  exact (hα_lb x₀).trans (hf_α.2.1 x₀).2

lemma half_alpha_lt_beta {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) {f_α : B → ℝ} (hf_α : f_α ∈ ambientDensityClass μ 0 β)
    (hα_lb : ∀ x, α ≤ f_α x) :
    α / 2 < β := by
  have hle := alpha_le_beta_of_mem_ambient hf_α hα_lb
  linarith

/-- If `f_α ∈ ambientDensityClass μ 0 β` satisfies `∀ x, α ≤ f_α x` and
`f ∈ ambientDensityClass μ 0 β`, then `halfLiftMap f_α f ∈ ambientDensityClass μ (α / 2) β`. -/
theorem halfLiftMap_mem_ambient {μ : Measure B} {α β : ℝ} {f_α f : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) (hα_lb : ∀ x, α ≤ f_α x)
    (hf : f ∈ ambientDensityClass μ 0 β) :
    halfLiftMap f_α f ∈ ambientDensityClass μ (α / 2) β := by
  refine ⟨(hf_α.1.const_smul (1 / 2 : ℝ)).add (hf.1.const_smul (1 / 2 : ℝ)), fun x ↦ ?_, ?_⟩
  · simp only [halfLiftMap_apply]
    exact ⟨by linarith [hα_lb x, (hf.2.1 x).1], by linarith [(hf_α.2.1 x).2, (hf.2.1 x).2]⟩
  · have hiα := integrable_of_integral_eq_one hf_α.2.2
    have hif := integrable_of_integral_eq_one hf.2.2
    simp only [halfLiftMap_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hiα.const_mul _) (hif.const_mul _),
      integral_const_mul, integral_const_mul, hf_α.2.2, hf.2.2]
    ring

theorem halfLiftClass_subset_ambient {μ : Measure B} {α β : ℝ} {f_α : B → ℝ} {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ 0 β) (hf_α : f_α ∈ ambientDensityClass μ 0 β)
    (hα_lb : ∀ x, α ≤ f_α x) :
    halfLiftClass f_α F ⊆ ambientDensityClass μ (α / 2) β := by
  rintro _ ⟨f, hf, rfl⟩
  exact halfLiftMap_mem_ambient hf_α hα_lb (hF hf)

theorem l2Norm_halfLiftMap_sub (μ : Measure B) (f_α f₁ f₂ : B → ℝ) :
    l2Norm μ (halfLiftMap f_α f₁ - halfLiftMap f_α f₂) = (1 / 2 : ℝ) * l2Norm μ (f₁ - f₂) := by
  rw [halfLiftMap_sub, l2Norm_smul, abs_of_pos (by norm_num)]

theorem l2Diam_halfLiftClass {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) (f_α : B → ℝ) :
    l2Diam μ (halfLiftClass f_α F) = (1 / 2 : ℝ) * l2Diam μ F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp [halfLiftClass, l2Diam_def]
  · have hneF : {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F, r = l2Norm μ (f₁ - f₂)}.Nonempty :=
      ⟨0, f₀, hf₀, f₀, hf₀, by simp⟩
    have hneG : {r : ℝ | ∃ g₁ ∈ halfLiftClass f_α F, ∃ g₂ ∈ halfLiftClass f_α F,
        r = l2Norm μ (g₁ - g₂)}.Nonempty :=
      ⟨0, halfLiftMap f_α f₀, ⟨f₀, hf₀, rfl⟩, halfLiftMap f_α f₀, ⟨f₀, hf₀, rfl⟩, by simp⟩
    have hbdF := bddAbove_l2Diam_set hF
    refine le_antisymm ?_ ?_
    · rw [l2Diam_def]
      refine csSup_le hneG ?_
      rintro _ ⟨_, ⟨f₁, hf₁, rfl⟩, _, ⟨f₂, hf₂, rfl⟩, rfl⟩
      rw [l2Norm_halfLiftMap_sub]
      exact mul_le_mul_of_nonneg_left (l2Norm_sub_le_l2Diam hF hf₁ hf₂) (by norm_num)
    · rw [l2Diam_def]
      have hle : sSup {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F, r = l2Norm μ (f₁ - f₂)} ≤
          2 * l2Diam μ (halfLiftClass f_α F) := by
        refine csSup_le hneF ?_
        rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
        have hbdG : BddAbove {r : ℝ | ∃ g₁ ∈ halfLiftClass f_α F, ∃ g₂ ∈ halfLiftClass f_α F,
            r = l2Norm μ (g₁ - g₂)} := by
          refine ⟨β, ?_⟩
          rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          rw [l2Norm_halfLiftMap_sub]
          have hsub := l2Norm_sub_le_of_mem_ambientDensityClass (hF ha) (hF hb)
          linarith [l2Norm_nonneg μ (a - b)]
        have hmemG : l2Norm μ (halfLiftMap f_α f₁ - halfLiftMap f_α f₂) ≤
            l2Diam μ (halfLiftClass f_α F) :=
          le_csSup hbdG ⟨_, ⟨f₁, hf₁, rfl⟩, _, ⟨f₂, hf₂, rfl⟩, rfl⟩
        linarith [l2Norm_halfLiftMap_sub μ f_α f₁ f₂]
      linarith

theorem localPackingNumber_halfLiftClass {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f_α : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) (τ : ℝ) {c : ℝ} (hc : 0 < c) :
    localPackingNumber μ (halfLiftClass f_α F) (τ / 2) c = localPackingNumber μ F τ c := by
  have hmem_α : MemLp f_α 2 μ := memLp_two_of_mem_ambientDensityClass le_rfl hf_α
  let u₀ : L2Member μ := toL2Member μ f_α hmem_α
  let Φ : L2Member μ → L2Member μ := fun u ↦ (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u
  have hΦ_toFun : ∀ u : L2Member μ, (Φ u).toFun = halfLiftMap f_α u.toFun := fun u ↦ rfl
  have hΦ_inj : Function.Injective Φ := fun u v huv ↦ by
    ext x
    have h1 := congrFun (congrArg L2Member.toFun huv) x
    simp only [hΦ_toFun, halfLiftMap_apply] at h1
    linarith
  have hΦ_dist : ∀ u v : L2Member μ, dist (Φ u) (Φ v) = (1 / 2 : ℝ) * dist u v := fun u v ↦ by
    rw [dist_l2Member_eq, dist_l2Member_eq, hΦ_toFun, hΦ_toFun, l2Norm_halfLiftMap_sub]
  have hΦ_mem : ∀ f ∈ F, ∀ u : L2Member μ,
      u ∈ toL2MemSet μ (F ∩ l2ClosedBall μ f τ) ↔
        Φ u ∈ toL2MemSet μ (halfLiftClass f_α F ∩ l2ClosedBall μ (halfLiftMap f_α f) (τ / 2)) :=
    fun f hf u ↦ by
      simp only [mem_toL2MemSet_iff, Set.mem_inter_iff, mem_halfLiftClass_iff, mem_l2ClosedBall_iff,
        hΦ_toFun, l2Norm_halfLiftMap_sub]
      constructor
      · rintro ⟨huF, hu_ball⟩
        exact ⟨⟨u.toFun, huF, rfl⟩, by linarith⟩
      · rintro ⟨⟨w, hwF, hweq⟩, hball⟩
        have hw_eq : w = u.toFun := by
          ext x
          have h1 := congrFun hweq x
          simp only [halfLiftMap_apply] at h1
          linarith
        exact ⟨hw_eq ▸ hwF, by linarith⟩
  have hΦ_sep : ∀ u v : L2Member μ,
      ((τ / c).toNNReal : ℝ≥0∞) < edist u v ↔
        (((τ / 2) / c).toNNReal : ℝ≥0∞) < edist (Φ u) (Φ v) := fun u v ↦ by
    rw [edist_dist, edist_dist, hΦ_dist]
    rcases le_or_gt τ 0 with hτ | hτ
    · have h1 : (τ / c).toNNReal = 0 :=
        Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hτ hc.le)
      have h2 : ((τ / 2) / c).toNNReal = 0 :=
        Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
      simp only [h1, h2, ENNReal.coe_zero, ENNReal.ofReal_pos]
      exact ⟨fun hd ↦ by positivity, fun hd ↦ by linarith⟩
    · rw [ENNReal.ofReal_eq_coe_nnreal dist_nonneg,
        ENNReal.ofReal_eq_coe_nnreal (by positivity),
        ENNReal.coe_lt_coe, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
        NNReal.coe_mk, NNReal.coe_mk,
        Real.coe_toNNReal _ (div_nonneg hτ.le hc.le),
        Real.coe_toNNReal _ (div_nonneg (by linarith) hc.le),
        show (τ / 2) / c = (1 / 2 : ℝ) * (τ / c) by ring]
      exact ⟨fun hd ↦ by linarith, fun hd ↦ by linarith⟩
  have hpack_eq : ∀ f ∈ F,
      l2PackingNumber μ ((τ / 2) / c)
          (halfLiftClass f_α F ∩ l2ClosedBall μ (halfLiftMap f_α f) (τ / 2)) =
        l2PackingNumber μ (τ / c) (F ∩ l2ClosedBall μ f τ) := fun f hf ↦ by
    refine le_antisymm ?_ ?_
    · rw [l2PackingNumber_def, l2PackingNumber_def, Metric.packingNumber, Metric.packingNumber]
      refine iSup₂_le fun S hSsub ↦ iSup_le fun hSsep ↦ ?_
      have hS_ran : ∀ v ∈ S, ∃ u : L2Member μ,
          u ∈ toL2MemSet μ (F ∩ l2ClosedBall μ f τ) ∧ Φ u = v := fun v hv ↦ by
        obtain ⟨⟨w, hwF, hweq⟩, hball⟩ := hSsub hv
        let u : L2Member μ := toL2Member μ w (memLp_two_of_mem_ambientDensityClass le_rfl (hF hwF))
        refine ⟨u, ⟨hwF, ?_⟩, ?_⟩
        · have hwball : l2Norm μ (halfLiftMap f_α w - halfLiftMap f_α f) ≤ τ / 2 := by
            simpa [hweq] using hball
          rw [l2Norm_halfLiftMap_sub] at hwball
          simpa [u] using show l2Norm μ (w - f) ≤ τ by linarith
        · ext x; simpa [hΦ_toFun, u] using congrFun hweq x
      let T : Set (L2Member μ) := {u : L2Member μ | Φ u ∈ S}
      have himg : Φ '' T = S := by
        ext v
        refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hv ↦ ?_⟩
        obtain ⟨u, _, rfl⟩ := hS_ran v hv
        exact ⟨u, hv, rfl⟩
      refine le_iSup₂_of_le T ?_ (le_iSup_of_le ?_ ?_)
      · intro u huT
        exact (hΦ_mem f hf u).mpr (hSsub huT)
      · intro u hu v hv huv
        exact (hΦ_sep u v).mpr (hSsep hu hv fun heq ↦ huv (hΦ_inj heq))
      · rw [← himg, hΦ_inj.injOn.encard_image]
    · rw [l2PackingNumber_def, l2PackingNumber_def, Metric.packingNumber, Metric.packingNumber]
      refine iSup₂_le fun S hSsub ↦ iSup_le fun hSsep ↦ ?_
      refine le_iSup₂_of_le (Φ '' S) ?_ (le_iSup_of_le ?_ ?_)
      · rintro _ ⟨u, huS, rfl⟩
        exact (hΦ_mem f hf u).mp (hSsub huS)
      · rintro _ ⟨u, huS, rfl⟩ _ ⟨v, hvS, rfl⟩ hne
        exact (hΦ_sep u v).mp (hSsep huS hvS fun heq ↦ hne (congrArg Φ heq))
      · rw [hΦ_inj.injOn.encard_image]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun g hg ↦ ?_
    rcases (mem_halfLiftClass_iff f_α F g).mp hg with ⟨f, hf, rfl⟩
    rw [hpack_eq f hf]
    exact le_iSup₂_of_le f hf le_rfl
  · refine iSup₂_le fun f hf ↦ ?_
    refine le_iSup₂_of_le (halfLiftMap f_α f) ⟨f, hf, rfl⟩ ?_
    rw [hpack_eq f hf]

theorem localMetricEntropy_halfLiftClass {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f_α : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) (τ : ℝ) {c : ℝ} (hc : 0 < c) :
    localMetricEntropy μ (halfLiftClass f_α F) (τ / 2) c = localMetricEntropy μ F τ c := by
  rw [localMetricEntropy_def, localMetricEntropy_def, localPackingNumber_halfLiftClass hF hf_α τ hc]

theorem half_tauStar_le_tauStar_halfLiftClass {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) (hne : F.Nonempty) {f_α : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) :
    (1 / 2 : ℝ) * tauStar μ F N c ≤ tauStar μ (halfLiftClass f_α F) N c := by
  set G := halfLiftClass f_α F
  have hG : G ⊆ ambientDensityClass μ 0 β :=
    (halfLiftClass_subset_ambient hF hf_α (fun x ↦ (hf_α.2.1 x).1)).trans
      (fun _ hg ↦ ⟨hg.1, fun x ↦ ⟨by linarith [(hf_α.2.1 x).1, (hg.2.1 x).1], (hg.2.1 x).2⟩,
        hg.2.2⟩)
  obtain ⟨f₀, hf₀⟩ := hne
  have hGne : G.Nonempty := ⟨halfLiftMap f_α f₀, f₀, hf₀, rfl⟩
  have hbdG := bddAbove_tauStar_set le_rfl hG hGne hN hc
  set SF := {τ : ℝ | 0 < τ ∧ ((N : ℝ) * τ ^ 2 : EReal) ≤ localMetricEntropy μ F τ c}
  rcases SF.eq_empty_or_nonempty with hSF | hSFne
  · rw [tauStar_def]; change (1 / 2 : ℝ) * sSup SF ≤ _; rw [hSF, Real.sSup_empty, mul_zero]
    exact tauStar_nonneg μ G N c
  · have hle : sSup SF ≤ 2 * tauStar μ G N c := by
      refine csSup_le hSFne fun τ hτ ↦ ?_
      have hτ2_pos : 0 < τ / 2 := half_pos hτ.1
      have hsq_le : ((N : ℝ) * (τ / 2) ^ 2 : EReal) ≤ localMetricEntropy μ G (τ / 2) c := by
        rw [localMetricEntropy_halfLiftClass hF hf_α τ hc]
        refine (EReal.coe_le_coe_iff.mpr ?_).trans hτ.2
        have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [sq_nonneg τ]
      have hmemG : τ / 2 ≤ tauStar μ G N c := le_csSup hbdG ⟨hτ2_pos, hsq_le⟩
      linarith
    rw [tauStar_def]
    linarith

theorem tauStar_halfLiftClass_le {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) {f_α : B → ℝ} (hf_α : f_α ∈ ambientDensityClass μ 0 β)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) :
    tauStar μ (halfLiftClass f_α F) N c ≤ tauStar μ F N c := by
  set G := halfLiftClass f_α F
  set SG := {τ : ℝ | 0 < τ ∧ ((N : ℝ) * τ ^ 2 : EReal) ≤ localMetricEntropy μ G τ c}
  rcases SG.eq_empty_or_nonempty with hSG | hSGne
  · rw [tauStar_def]; change sSup SG ≤ _; rw [hSG, Real.sSup_empty]
    exact tauStar_nonneg μ F N c
  · rw [tauStar_def]
    refine csSup_le hSGne fun τ hτ ↦ ?_
    by_contra! hgt
    have hent_lt : localMetricEntropy μ F τ c < ((N : ℝ) * τ ^ 2 : EReal) :=
      localMetricEntropy_lt_of_gt_tauStar le_rfl hF ⟨f₀, hf₀⟩ hN hc hgt
    have hpack_anti : localPackingNumber μ F (2 * τ) c ≤ localPackingNumber μ F τ c :=
      localPackingNumber_anti_tau le_rfl hF hf₀ hstar hτ.1 (by linarith [hτ.1]) hc
    have hent_anti : localMetricEntropy μ F (2 * τ) c ≤ localMetricEntropy μ F τ c :=
      monotone_enatLog hpack_anti
    have hG_eq : localMetricEntropy μ G τ c = localMetricEntropy μ F (2 * τ) c := by
      simpa [show (2 * τ) / 2 = τ by ring] using
        localMetricEntropy_halfLiftClass hF hf_α (2 * τ) hc
    exact (hτ.2.trans_eq hG_eq |>.trans hent_anti |>.trans_lt hent_lt).false

theorem probTvDist_halfLiftMap_eq {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {f_α f₁ f₂ : B → ℝ} (hf_α : f_α ∈ ambientDensityClass μ 0 β)
    (hf₁ : f₁ ∈ ambientDensityClass μ 0 β) (hf₂ : f₂ ∈ ambientDensityClass μ 0 β) :
    probTvDist (densityMeasure μ (halfLiftMap f_α f₁))
        (densityMeasure μ (halfLiftMap f_α f₂)) =
      (1 / 2 : ℝ) * probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) := by
  have hg₁ : halfLiftMap f_α f₁ ∈ ambientDensityClass μ 0 β := by
    simpa using halfLiftMap_mem_ambient hf_α (fun x ↦ (hf_α.2.1 x).1) hf₁
  have hg₂ : halfLiftMap f_α f₂ ∈ ambientDensityClass μ 0 β := by
    simpa using halfLiftMap_mem_ambient hf_α (fun x ↦ (hf_α.2.1 x).1) hf₂
  rw [probTvDist_ambient_eq' le_rfl hg₁ hg₂, probTvDist_ambient_eq' le_rfl hf₁ hf₂]
  have hpt : ∀ x, |halfLiftMap f_α f₁ x - halfLiftMap f_α f₂ x| = (1 / 2 : ℝ) * |f₁ x - f₂ x| :=
    fun x ↦ by
      rw [show halfLiftMap f_α f₁ x - halfLiftMap f_α f₂ x = (1 / 2 : ℝ) * (f₁ x - f₂ x) by
        simp only [halfLiftMap_apply]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  simp_rw [hpt, integral_const_mul]

theorem quarter_xiEpsilon_le_halfLiftClass {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f_α : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) (N : ℕ) (ε : ℝ) :
    (1 / 4 : ℝ) * xiEpsilon μ F N ε ≤ xiEpsilon μ (halfLiftClass f_α F) N ε := by
  set G := halfLiftClass f_α F
  have hG : G ⊆ ambientDensityClass μ 0 β :=
    (halfLiftClass_subset_ambient hF hf_α (fun x ↦ (hf_α.2.1 x).1)).trans
      (fun _ hg ↦ ⟨hg.1, fun x ↦ ⟨by linarith [(hf_α.2.1 x).1, (hg.2.1 x).1], (hg.2.1 x).2⟩,
        hg.2.2⟩)
  set SF := {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
    probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤
      (ε - 1 / (N : ℝ)) / (1 - (ε - 1 / (N : ℝ))) ∧ r = l2Norm μ (f₁ - f₂) ^ 2}
  rcases SF.eq_empty_or_nonempty with hSF | hSFne
  · rw [xiEpsilon_def]; change (1 / 4 : ℝ) * sSup SF ≤ _; rw [hSF, Real.sSup_empty, mul_zero]
    exact xiEpsilon_nonneg μ G N ε
  · have hle : sSup SF ≤ 4 * xiEpsilon μ G N ε := by
      refine csSup_le hSFne ?_
      rintro _ ⟨f₁, hf₁, f₂, hf₂, htv, rfl⟩
      have htv_nn : 0 ≤ probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) := by
        rw [probTvDist_ambient_eq' le_rfl (hF hf₁) (hF hf₂)]
        exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
      have htv_half : probTvDist (densityMeasure μ (halfLiftMap f_α f₁))
            (densityMeasure μ (halfLiftMap f_α f₂)) ≤
          (ε - 1 / (N : ℝ)) / (1 - (ε - 1 / (N : ℝ))) := by
        rw [probTvDist_halfLiftMap_eq hf_α (hF hf₁) (hF hf₂)]
        linarith
      have hl2_mem : (1 / 4 : ℝ) * l2Norm μ (f₁ - f₂) ^ 2 ≤ xiEpsilon μ G N ε := by
        refine le_csSup (bddAbove_xiEpsilon_set hG N ε) ⟨halfLiftMap f_α f₁, ⟨f₁, hf₁, rfl⟩,
          halfLiftMap f_α f₂, ⟨f₂, hf₂, rfl⟩, htv_half, ?_⟩
        rw [l2Norm_halfLiftMap_sub, mul_pow]; ring
      linarith
    rw [xiEpsilon_def]; linarith

theorem isConditionOptimal_halfLiftClass {μ : Measure B} [IsProbabilityMeasure μ] {β : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f_α : B → ℝ}
    (hf_α : f_α ∈ ambientDensityClass μ 0 β) {N : ℕ} {ε c₀ k : ℝ}
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    IsConditionOptimal μ (halfLiftClass f_α F) N ε (c₀ / 4) k := by
  refine ⟨hopt.1, div_pos hopt.2.1 (by norm_num), fun hεk ↦ ?_⟩
  have hc := hopt.2.2 hεk
  have hq := quarter_xiEpsilon_le_halfLiftClass hF hf_α N ε
  linarith

end HalfLiftTransfer

/-! ### 4. Subset Monotonicity and Zero-Lower-Bound Minimax Lower Bound -/

section ZeroLowerBound

variable {B : Type*} [MeasurableSpace B]

lemma corruptedKernelRisk_eq_of_subset {μ : Measure B} [IsProbabilityMeasure μ] {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {G F : Set (B → ℝ)}
    (hG : G ⊆ ambientDensityClass μ α₁ β₁) (hF : F ⊆ ambientDensityClass μ α₂ β₂)
    (hGF : G ⊆ F) (N : ℕ) (κ_est : Kernel (Fin N → B) (L2Member μ))
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (g : G) :
    corruptedKernelRisk μ hα₁ G hG N κ_est κ_c g =
      corruptedKernelRisk μ hα₂ F hF N κ_est κ_c ⟨g.1, hGF g.2⟩ := by
  rw [corruptedKernelRisk_def, corruptedKernelRisk_def]

theorem robustMinimaxRiskDet_mono_subset {μ : Measure B} [IsProbabilityMeasure μ] {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {G F : Set (B → ℝ)}
    (hG : G ⊆ ambientDensityClass μ α₁ β₁) (hF : F ⊆ ambientDensityClass μ α₂ β₂)
    (hGF : G ⊆ F) (N : ℕ) (ε : ℝ) :
    robustMinimaxRiskDet μ hα₁ G hG N ε ≤ robustMinimaxRiskDet μ hα₂ F hF N ε := by
  rw [robustMinimaxRiskDet_def, robustMinimaxRiskDet_def]
  refine iInf₂_mono fun κ_est _ ↦ iSup_le fun g ↦ iSup₂_le fun c hc ↦ ?_
  rw [corruptedKernelRisk_eq_of_subset hα₁ hα₂ hG hF hGF]
  exact le_iSup_of_le ⟨g.1, hGF g.2⟩ (le_iSup₂_of_le c hc le_rfl)

theorem robustMinimaxRiskRand_mono_subset {μ : Measure B} [IsProbabilityMeasure μ] {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {G F : Set (B → ℝ)}
    (hG : G ⊆ ambientDensityClass μ α₁ β₁) (hF : F ⊆ ambientDensityClass μ α₂ β₂)
    (hGF : G ⊆ F) (N : ℕ) (ε : ℝ) :
    robustMinimaxRiskRand μ hα₁ G hG N ε ≤ robustMinimaxRiskRand μ hα₂ F hF N ε := by
  rw [robustMinimaxRiskRand_def, robustMinimaxRiskRand_def]
  refine iInf₂_mono fun κ_est _ ↦ iSup_le fun g ↦ iSup₂_le fun κ_c hκc ↦ ?_
  rw [corruptedKernelRisk_eq_of_subset hα₁ hα₂ hG hF hGF]
  exact le_iSup_of_le ⟨g.1, hGF g.2⟩ (le_iSup₂_of_le κ_c hκc le_rfl)

/-- **Minimax lower bound for zero-lower-bounded classes** (repaired half-lift direction of
Proposition `Extending results to zero lower bound`, `main.tex:605-607`): when
`F ⊆ ambientDensityClass μ 0 β` is star-shaped around an `α`-lower-bounded density `f_α ∈ F`
(`0 < α`), and `IsConditionOptimal μ F N ε c₀ k` holds (`k > 7`, `0 ≤ ε ≤ 1 / 3`),
`(1 / 4) * minimaxLowerConst (α / 2) c (c₀ / 4) * rate_F ≤ robustMinimaxRiskDet ≤
robustMinimaxRiskRand`. -/
theorem robust_minimax_rate_zero_lower_bound_lower {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β c ε c₀ k : ℝ} (hα : 0 < α)
    (hc : minimaxThresholdC (α / 2) β k < c) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ 0 β) {f_α : B → ℝ} (hf_α : f_α ∈ F)
    (hα_lb : ∀ x, α ≤ f_α x) (hstar : StarConvex ℝ f_α F) (N : ℕ) (hN : 1 ≤ N)
    (hopt : IsConditionOptimal μ F N ε c₀ k) :
    let rate := max (min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2)) (min ε (l2Diam μ F ^ 2))
    ENNReal.ofReal ((1 / 4 : ℝ) * minimaxLowerConst (α / 2) c (c₀ / 4) * rate) ≤
        robustMinimaxRiskDet μ le_rfl F hF N ε ∧
      robustMinimaxRiskDet μ le_rfl F hF N ε ≤ robustMinimaxRiskRand μ le_rfl F hF N ε := by
  intro rate
  set G := halfLiftClass f_α F
  have hG : G ⊆ ambientDensityClass μ (α / 2) β :=
    halfLiftClass_subset_ambient hF (hF hf_α) hα_lb
  have hf_αG : f_α ∈ G := f_alpha_mem_halfLiftClass hf_α
  have hstarG : StarConvex ℝ f_α G := starConvex_halfLiftClass hstar
  have hoptG : IsConditionOptimal μ G N ε (c₀ / 4) k :=
    isConditionOptimal_halfLiftClass hF (hF hf_α) hopt
  have hα2 : 0 < α / 2 := half_pos hα
  have hαβ : α / 2 < β := half_alpha_lt_beta hα (hF hf_α) hα_lb
  obtain ⟨hdetG, -, -⟩ :=
    robust_minimax_rate hα2 hαβ hc hε0 hε1 hG hf_αG hstarG N hN hoptG
  have hc_pos : 0 < c := by
    rw [minimaxThresholdC_def] at hc
    have h1 : 8 + 4 * Real.sqrt (1 / ((α / 2) * klLowerConst (α / 2) β)) < c :=
      lt_of_le_of_lt (le_max_left _ _) hc
    linarith [Real.sqrt_nonneg (1 / ((α / 2) * klLowerConst (α / 2) β))]
  have htauG : (1 / 2 : ℝ) * tauStar μ F N c ≤ tauStar μ G N c :=
    half_tauStar_le_tauStar_halfLiftClass hF ⟨f_α, hf_α⟩ (hF hf_α) hN hc_pos
  have hdiamG : l2Diam μ G = (1 / 2 : ℝ) * l2Diam μ F := l2Diam_halfLiftClass hF f_α
  have hrate_le : (1 / 4 : ℝ) * rate ≤
      max (min (tauStar μ G N c ^ 2) (l2Diam μ G ^ 2)) (min ε (l2Diam μ G ^ 2)) := by
    have htau_sq : (1 / 4 : ℝ) * tauStar μ F N c ^ 2 ≤ tauStar μ G N c ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (tauStar_nonneg μ F N c)) htauG 2
      linarith
    have hdiam_sq : l2Diam μ G ^ 2 = (1 / 4 : ℝ) * l2Diam μ F ^ 2 := by
      rw [hdiamG, mul_pow]; ring
    have hmin1 : (1 / 4 : ℝ) * min (tauStar μ F N c ^ 2) (l2Diam μ F ^ 2) ≤
        min (tauStar μ G N c ^ 2) (l2Diam μ G ^ 2) := by
      rw [hdiam_sq]
      exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans htau_sq)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    have hmin2 : (1 / 4 : ℝ) * min ε (l2Diam μ F ^ 2) ≤ min ε (l2Diam μ G ^ 2) := by
      rw [hdiam_sq]
      exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
        (by linarith)) (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    dsimp only [rate]
    rw [mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le (hmin1.trans (le_max_left _ _)) (hmin2.trans (le_max_right _ _))
  have hconst_pos : 0 < minimaxLowerConst (α / 2) c (c₀ / 4) :=
    minimaxLowerConst_pos hα2 hc_pos (div_pos hopt.2.1 (by norm_num))
  have hmul_le : (1 / 4 : ℝ) * minimaxLowerConst (α / 2) c (c₀ / 4) * rate ≤
      minimaxLowerConst (α / 2) c (c₀ / 4) *
        max (min (tauStar μ G N c ^ 2) (l2Diam μ G ^ 2)) (min ε (l2Diam μ G ^ 2)) := by
    rw [show (1 / 4 : ℝ) * minimaxLowerConst (α / 2) c (c₀ / 4) * rate =
      minimaxLowerConst (α / 2) c (c₀ / 4) * ((1 / 4 : ℝ) * rate) by ring]
    exact mul_le_mul_of_nonneg_left hrate_le hconst_pos.le
  have hmono : robustMinimaxRiskDet μ hα2.le G hG N ε ≤ robustMinimaxRiskDet μ le_rfl F hF N ε :=
    robustMinimaxRiskDet_mono_subset hα2.le le_rfl hG hF (halfLiftClass_subset hstar) N ε
  exact ⟨((ENNReal.ofReal_le_ofReal hmul_le).trans hdetG).trans hmono,
    robustMinimaxRiskDet_le_robustMinimaxRiskRand μ le_rfl F hF N ε⟩

end ZeroLowerBound

end Papers.arxiv_2501_10025
