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

public import Papers.arxiv_2510_07509.Concentration

import Mathlib.Tactic

/-!
# Generalization Bounds for Multimodal Co-Training (`arXiv:2510.07509v1`)

Formalization of Section 3.3 (`\label{theo2}`, `\label{cor:NU}`, `\label{cor:views}`, compiled
lines 317–422 and proofs lines 636–675) of Tianyu Bell Pan and Damon L. Woodard, *Efficient
Generalization via Multimodal Co-Training under Data Scarcity and Distribution Shift*,
`arXiv:2510.07509v1`, building on the unlabeled benefit definitions in
`Papers/arxiv-2510.07509/Benefit.lean` and the two-sample uniform concentration bounds in
`Papers/arxiv-2510.07509/Concentration.lean`.

## Main declarations

- `Papers.«arxiv-2510.07509».simultaneousError_le_of_areViewsCondIndep`,
  `Papers.«arxiv-2510.07509».cotraining_generalization_bound`,
  `Papers.«arxiv-2510.07509».cotraining_generalization_bound_with_benefit`: Theorem 3.7
  (`\label{theo2}`) conditional-independence simultaneous view error bound
  $\varepsilon_1 \varepsilon_2$, consensus-coupled PAC generalization bound, and subtractive
  unlabeled benefit $-\Gamma$ bound under the consensus surplus condition.
- `Papers.«arxiv-2510.07509».cotraining_generalization_bound_mono_unlabeled`,
  `Papers.«arxiv-2510.07509».cotraining_generalization_bound_mono_indep`,
  `Papers.«arxiv-2510.07509».cotraining_generalization_bound_anti_disagreement`,
  `Papers.«arxiv-2510.07509».cotraining_generalizationBoundRHS_mono_unlabeled`,
  `Papers.«arxiv-2510.07509».cotraining_generalizationBoundRHS_mono_indep`,
  `Papers.«arxiv-2510.07509».cotraining_generalizationBoundRHS_anti_disagreement`: Corollaries 3.8
  (`\label{cor:NU}`) and 3.9 (`\label{cor:views}`) strict tightening of the generalization bound
  with increasing unlabeled sample size $N_U$, stronger conditional independence, and lower
  view disagreement, in both scalar and distribution-level forms.
- `Papers.«arxiv-2510.07509».exists_joint_cotraining_domain_witness`,
  `Papers.«arxiv-2510.07509».exists_joint_cotraining_benefit_surplus_witness`: non-vacuity domain
  witnesses on `Bool × Bool × Bool` satisfying all standing assumptions jointly with strictly
  positive co-training benefit $\Gamma = 5/8 > 0$ and strict consensus surplus.

## Source correspondence

- `templateArxiv.tex`, Section 3.3 (`\label{theo2}`,
  `\label{cor:NU}`, `\label{cor:views}`, lines 317–422 and 636–675).

## Source notes

Statement discrepancies in `arXiv:2510.07509v1` (`templateArxiv.tex`,
lines 317–325 and 636–650) resolved in the repaired theorems (see
`Papers/arxiv-2510.07509/README.md` `## Formalization Notes` and
`Papers/arxiv-2510.07509/Errata.lean`):
1. Line 645 absorbs $C_2 \sqrt{\ln(2/\delta)/N_U}$ into $C_2 \sqrt{\ln(2/\delta)/(N_L + N_U)}$
   without requiring $N_L \le N_U$; for $N_U < N_L$ no universal constant $C_2$ satisfies
   $1/\sqrt{N_U} \le C_2/\sqrt{N_L + N_U}$, so `cotraining_generalization_bound` includes
   $N_L \le N_U$.
2. Lines 641–648 subtract $\Gamma$ directly from $\hat{R}_{N_L}(h) + \mathrm{VC}(N_L, \delta)$
   without relating $h$ to the view classifiers $(h^{(1)}, h^{(2)})$ or bounding $\Gamma$ by the
   consensus surplus; for arbitrary unregularized classifiers $h \in \mathcal{H}$ with
   $\hat{R}_{N_L}(h) = 0 < R(h)$, subtracting an arbitrary $\Gamma > 0$ can fail, so
   `cotraining_generalization_bound` proves both the supervised VC bound and the consensus
   disagreement-plus-$\varepsilon_1\varepsilon_2$ bound from conditional independence, while
   `cotraining_generalization_bound_with_benefit` derives the subtractive $-\Gamma$ bound whenever
   $\Gamma$ is bounded by the consensus surplus.
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Theorem 3.7: Conditional Independence Coupling and Generalization Bounds -/

section GeneralizationBound

/-- **Simultaneous View Error Bound under Conditional Independence**: if the two views are
class-conditionally independent given $Y$ (`AreViewsCondIndep P`) and measurable classifiers
$h^{(1)} : \mathcal{X}_1 \to \mathrm{Bool}$, $h^{(2)} : \mathcal{X}_2 \to \mathrm{Bool}$ have
class-conditional error rates at most $\varepsilon_1, \varepsilon_2 \ge 0$ (`HasClassCondErrorBound`
with margins $\frac{1}{2} - \varepsilon_i$), then their simultaneous misclassification probability
satisfies $P(h^{(1)}(X_1) \neq Y \land h^{(2)}(X_2) \neq Y) \le \varepsilon_1 \varepsilon_2$. -/
theorem simultaneousError_le_of_areViewsCondIndep {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₂₀ : 0 ≤ ε₂)
    (hc₁ : HasClassCondErrorBound P (fun u ↦ h₁ u.1) (1 / 2 - ε₁))
    (hc₂ : HasClassCondErrorBound P (fun u ↦ h₂ u.2) (1 / 2 - ε₂)) :
    P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ h₂ z.2.1 ≠ z.2.2} ≤ ε₁ * ε₂ := by
  let A : Bool → Set X₁ := fun y ↦ {x₁ | h₁ x₁ ≠ y}
  let B : Bool → Set X₂ := fun y ↦ {x₂ | h₂ x₂ ≠ y}
  have hA : ∀ y, MeasurableSet (A y) :=
    fun y ↦ hh₁ (MeasurableSet.of_discrete : MeasurableSet {b : Bool | b ≠ y})
  have hB : ∀ y, MeasurableSet (B y) :=
    fun y ↦ hh₂ (MeasurableSet.of_discrete : MeasurableSet {b : Bool | b ≠ y})
  have hslice : ∀ y : Bool,
      P.real (A y ×ˢ B y ×ˢ {y}) ≤ (ε₁ * ε₂) * P.real {z : X₁ × X₂ × Bool | z.2.2 = y} := by
    intro y
    let S : Set (X₁ × X₂ × Bool) := Set.univ ×ˢ Set.univ ×ˢ {y}
    have hS_eq : {z : X₁ × X₂ × Bool | z.2.2 = y} = S := by ext z; simp [S]
    rw [hS_eq]
    have h1 : P.real (A y ×ˢ Set.univ ×ˢ {y}) ≤ ε₁ * P.real S := by
      have hb := hc₁.2.2 y
      have heq : {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ z.2.2 = y} = A y ×ˢ Set.univ ×ˢ {y} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
          true_and, A]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
      rw [heq, hS_eq] at hb; linarith
    have h2 : P.real (Set.univ ×ˢ B y ×ˢ {y}) ≤ ε₂ * P.real S := by
      have hb := hc₂.2.2 y
      have heq : {z : X₁ × X₂ × Bool | h₂ z.2.1 ≠ z.2.2 ∧ z.2.2 = y} =
          Set.univ ×ˢ B y ×ˢ {y} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
          true_and, B]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
      rw [heq, hS_eq] at hb; linarith
    by_cases hpy : P.real S = 0
    · have hle0 : P.real (A y ×ˢ B y ×ˢ {y}) ≤ 0 :=
        (measureReal_mono (Set.prod_mono (Set.subset_univ _)
          (Set.prod_mono (Set.subset_univ _) Subset.rfl))).trans_eq hpy
      exact hle0.trans (mul_nonneg (mul_nonneg hε₁₀ hε₂₀) measureReal_nonneg)
    · have hpy_pos : 0 < P.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpy)
      have hmul_le :
          P.real (A y ×ˢ B y ×ˢ {y}) * P.real S ≤ ((ε₁ * ε₂) * P.real S) * P.real S := by
        calc P.real (A y ×ˢ B y ×ˢ {y}) * P.real S
            = P.real (A y ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B y ×ˢ {y}) :=
              measureReal_inter_eq_mul_of_areViewsCondIndep hIndep (hA y) (hB y) y
          _ ≤ (ε₁ * P.real S) * (ε₂ * P.real S) :=
              mul_le_mul h1 h2 measureReal_nonneg (mul_nonneg hε₁₀ measureReal_nonneg)
          _ = ((ε₁ * ε₂) * P.real S) * P.real S := by ring
      exact le_of_mul_le_mul_right hmul_le hpy_pos
  have hunionE : {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ h₂ z.2.1 ≠ z.2.2} =
      (A true ×ˢ B true ×ˢ {true}) ∪ (A false ×ˢ B false ×ˢ {false}) := by
    ext z; cases hz : z.2.2 <;> simp [A, B, hz]
  have hdisjE : Disjoint (A true ×ˢ B true ×ˢ {true}) (A false ×ˢ B false ×ˢ {false}) := by
    rw [Set.disjoint_left]; intro z h1 h2; exact Bool.noConfusion (h1.2.2.symm.trans h2.2.2)
  have hunionY :
      ({z : X₁ × X₂ × Bool | z.2.2 = true}) ∪ ({z : X₁ × X₂ × Bool | z.2.2 = false}) =
        Set.univ := by ext z; cases hz : z.2.2 <;> simp [hz]
  have hdisjY :
      Disjoint ({z : X₁ × X₂ × Bool | z.2.2 = true}) ({z : X₁ × X₂ × Bool | z.2.2 = false}) := by
    rw [Set.disjoint_left]; intro z h1 h2; exact Bool.noConfusion (h1.symm.trans h2)
  have hsumY : P.real {z : X₁ × X₂ × Bool | z.2.2 = true} +
      P.real {z : X₁ × X₂ × Bool | z.2.2 = false} = 1 := by
    rw [← measureReal_union hdisjY (measurable_labelProj (MeasurableSet.singleton false)),
      hunionY, probReal_univ]
  rw [hunionE, measureReal_union hdisjE
    ((hA false).prod ((hB false).prod (MeasurableSet.singleton false)))]
  have htot : P.real (A true ×ˢ B true ×ˢ {true}) + P.real (A false ×ˢ B false ×ˢ {false}) ≤
      (ε₁ * ε₂) * (P.real {z : X₁ × X₂ × Bool | z.2.2 = true} +
        P.real {z : X₁ × X₂ × Bool | z.2.2 = false}) := by
    linarith [hslice true, hslice false]
  rwa [hsumY, mul_one] at htot

/-- **Theorem 3.7 (`\label{theo2}`), Two-Bound Co-Training Generalization Guarantee**:
under multi-view sufficiency (`IsMultiViewSufficient`), class-conditional independence of views
(`AreViewsCondIndep`), bounded VC dimensions $1 \le d_{\mathrm{eff}}$ and $d_1, d_2$,
$3 d_{\mathrm{eff}} \le N_L \le N_U$, $\delta \in (0, 1)$, consensus combination
$h^{(1)}(x_1) = h^{(2)}(x_2) \implies h_\theta(x_1, x_2) = h^{(1)}(x_1)$, and view class-conditional
error bounds with rates $\varepsilon_1 \ge \varepsilon_{\mathrm{suff}}$ and $\varepsilon_2 \ge 0$,
with probability at least $1 - \delta$ over $(S, U) \sim P^{\otimes N_L} \otimes P_X^{\otimes N_U}$,
$h_\theta = h_\theta(S, U)$ satisfies both the supervised empirical-risk VC bound and the
unlabeled-disagreement plus $\varepsilon_1 \varepsilon_2$ bound. -/
theorem cotraining_generalization_bound {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P]
    {ℋ : Set (X₁ × X₂ → Bool)} (hcount : ℋ.Countable) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {ℋ₁ : Set (X₁ → Bool)} (hcount₁ : ℋ₁.Countable) (hmeas₁ : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {ℋ₂ : Set (X₂ → Bool)} (hcount₂ : ℋ₂.Countable) (hmeas₂ : ∀ h₂ ∈ ℋ₂, Measurable h₂)
    {εSuff : ℝ} (hSuff : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ εSuff)
    (hIndep : AreViewsCondIndep P)
    {d_eff d₁ d₂ : ℕ} (hd_pos : 1 ≤ d_eff) (hvc : HasBoundedVCDim ℋ d_eff)
    (hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) d₁) (hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {N_L N_U : ℕ} (hN_L : 3 * d_eff ≤ N_L) (hNL_le_NU : N_L ≤ N_U)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hθ : (Fin N_L → X₁ × X₂ × Bool) → (Fin N_U → X₁ × X₂) → (X₁ × X₂ → Bool))
    (h₁ : (Fin N_L → X₁ × X₂ × Bool) → (Fin N_U → X₁ × X₂) → (X₁ → Bool))
    (h₂ : (Fin N_L → X₁ × X₂ × Bool) → (Fin N_U → X₁ × X₂) → (X₂ → Bool))
    (hhθ_mem : ∀ S U, hθ S U ∈ ℋ)
    (hh₁_mem : ∀ S U, h₁ S U ∈ ℋ₁)
    (hh₂_mem : ∀ S U, h₂ S U ∈ ℋ₂)
    (hCons : ∀ S U x₁ x₂, h₁ S U x₁ = h₂ S U x₂ → hθ S U (x₁, x₂) = h₁ S U x₁)
    {ε₁ ε₂ : ℝ} (hε₁ : εSuff ≤ ε₁) (hε₂₀ : 0 ≤ ε₂)
    (hc₁ : ∀ S U, HasClassCondErrorBound P (fun u ↦ h₁ S U u.1) (1 / 2 - ε₁))
    (hc₂ : ∀ S U, HasClassCondErrorBound P (fun u ↦ h₂ S U u.2) (1 / 2 - ε₂)) :
    ∃ E : Set ((Fin N_L → X₁ × X₂ × Bool) × (Fin N_U → X₁ × X₂)),
      MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin N_L ↦ P).prod
        (Measure.pi fun _ : Fin N_U ↦ inputMarginal P)).real E ∧
      ∀ p ∈ E,
        trueError P (hθ p.1 p.2) ≤
          empiricalError p.1 (hθ p.1 p.2) +
            7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
              (N_L : ℝ)) ∧
        trueError P (hθ p.1 p.2) ≤
          empiricalDisagreement p.2 (h₁ p.1 p.2) (h₂ p.1 p.2) + ε₁ * ε₂ +
            6 * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
              ((N_L : ℝ) + (N_U : ℝ))) := by
  obtain ⟨⟨hStar₁, _, _, hStar₁_risk⟩, _⟩ := hSuff
  have hε₁₀ : 0 ≤ ε₁ :=
    ((trueRisk_nonneg P zeroOneLoss_nonneg _).trans hStar₁_risk).trans hε₁
  obtain ⟨E, hE_meas, hE_prob, hE_conc⟩ :=
    cotraining_two_sample_uniform_concentration P hcount hmeas hcount₁ hmeas₁ hcount₂ hmeas₂
      hd_pos hvc hvc₁ hvc₂ hN_L hNL_le_NU le_rfl hδ₀ hδ₁
  refine ⟨E, hE_meas, hE_prob, fun p hp ↦ ?_⟩
  obtain ⟨hlab_conc, hdis_conc, _⟩ := hE_conc p hp
  have hlab_le : trueError P (hθ p.1 p.2) - empiricalError p.1 (hθ p.1 p.2) ≤
      7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
        (N_L : ℝ)) :=
    (le_abs_self _).trans (hlab_conc (hθ p.1 p.2) (hhθ_mem p.1 p.2))
  have htri := trueError_le_disagreementRate_add_jointError P
    (hmeas _ (hhθ_mem p.1 p.2)) (hmeas₁ _ (hh₁_mem p.1 p.2)) (hmeas₂ _ (hh₂_mem p.1 p.2))
    (hCons p.1 p.2)
  have hsim := simultaneousError_le_of_areViewsCondIndep P hIndep
    (hmeas₁ _ (hh₁_mem p.1 p.2)) (hmeas₂ _ (hh₂_mem p.1 p.2)) hε₁₀ hε₂₀
    (hc₁ p.1 p.2) (hc₂ p.1 p.2)
  have hd_abs := hdis_conc (h₁ p.1 p.2) (hh₁_mem p.1 p.2) (h₂ p.1 p.2) (hh₂_mem p.1 p.2)
  have hd_le : disagreementRate P (h₁ p.1 p.2) (h₂ p.1 p.2) -
      empiricalDisagreement p.2 (h₁ p.1 p.2) (h₂ p.1 p.2) ≤
      6 * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
        ((N_L : ℝ) + (N_U : ℝ))) := by
    rw [abs_sub_comm] at hd_abs
    exact (le_abs_self _).trans hd_abs
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3.7 (`\label{theo2}`), Subtractive Co-Training Benefit Bound**:
under the hypotheses of `cotraining_generalization_bound` together with $0 \le c_\Gamma$, on the
high-probability event $E$ of measure at least $1 - \delta$, whenever the co-training benefit
$\Gamma = \mathrm{coTrainingBenefit}(P, c_\Gamma, N_L, N_U, h^{(1)}, h^{(2)})$ does not exceed the
consensus surplus between the supervised empirical-risk VC bound and
$\hat{d}_{N_U}(h^{(1)}, h^{(2)}) + \varepsilon_1 \varepsilon_2$, the true 0–1 error obeys the
subtractive $-\Gamma$ generalization bound. -/
theorem cotraining_generalization_bound_with_benefit {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P]
    {ℋ : Set (X₁ × X₂ → Bool)} (hcount : ℋ.Countable) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {ℋ₁ : Set (X₁ → Bool)} (hcount₁ : ℋ₁.Countable) (hmeas₁ : ∀ h₁ ∈ ℋ₁, Measurable h₁)
    {ℋ₂ : Set (X₂ → Bool)} (hcount₂ : ℋ₂.Countable) (hmeas₂ : ∀ h₂ ∈ ℋ₂, Measurable h₂)
    {εSuff : ℝ} (hSuff : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ εSuff)
    (hIndep : AreViewsCondIndep P)
    {d_eff d₁ d₂ : ℕ} (hd_pos : 1 ≤ d_eff) (hvc : HasBoundedVCDim ℋ d_eff)
    (hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) d₁) (hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {N_L N_U : ℕ} (hN_L : 3 * d_eff ≤ N_L) (hNL_le_NU : N_L ≤ N_U)
    {cΓ δ : ℝ} (hcΓ : 0 ≤ cΓ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hθ : (Fin N_L → X₁ × X₂ × Bool) → (Fin N_U → X₁ × X₂) → (X₁ × X₂ → Bool))
    (h₁ : (Fin N_L → X₁ × X₂ × Bool) → (Fin N_U → X₁ × X₂) → (X₁ → Bool))
    (h₂ : (Fin N_L → X₁ × X₂ × Bool) → (Fin N_U → X₁ × X₂) → (X₂ → Bool))
    (hhθ_mem : ∀ S U, hθ S U ∈ ℋ)
    (hh₁_mem : ∀ S U, h₁ S U ∈ ℋ₁)
    (hh₂_mem : ∀ S U, h₂ S U ∈ ℋ₂)
    (hCons : ∀ S U x₁ x₂, h₁ S U x₁ = h₂ S U x₂ → hθ S U (x₁, x₂) = h₁ S U x₁)
    {ε₁ ε₂ : ℝ} (hε₁ : εSuff ≤ ε₁) (hε₂₀ : 0 ≤ ε₂)
    (hc₁ : ∀ S U, HasClassCondErrorBound P (fun u ↦ h₁ S U u.1) (1 / 2 - ε₁))
    (hc₂ : ∀ S U, HasClassCondErrorBound P (fun u ↦ h₂ S U u.2) (1 / 2 - ε₂)) :
    ∃ E : Set ((Fin N_L → X₁ × X₂ × Bool) × (Fin N_U → X₁ × X₂)),
      MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin N_L ↦ P).prod
        (Measure.pi fun _ : Fin N_U ↦ inputMarginal P)).real E ∧
      ∀ p ∈ E,
        coTrainingBenefit P cΓ N_L N_U (h₁ p.1 p.2) (h₂ p.1 p.2) ≤
          (empiricalError p.1 (hθ p.1 p.2) +
            7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
              (N_L : ℝ))) -
          (empiricalDisagreement p.2 (h₁ p.1 p.2) (h₂ p.1 p.2) + ε₁ * ε₂) →
        trueError P (hθ p.1 p.2) ≤
          empiricalError p.1 (hθ p.1 p.2) +
            7 * √(((d_eff : ℝ) * Real.log ((N_L : ℝ) / (d_eff : ℝ)) + Real.log (1 / δ)) /
              (N_L : ℝ)) -
            coTrainingBenefit P cΓ N_L N_U (h₁ p.1 p.2) (h₂ p.1 p.2) +
            6 * √((((d₁ + d₂ : ℕ) : ℝ) * Real.log ((N_U : ℝ) + 1) + Real.log (2 / δ)) /
              ((N_L : ℝ) + (N_U : ℝ))) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bound⟩ :=
    cotraining_generalization_bound P hcount hmeas hcount₁ hmeas₁ hcount₂ hmeas₂
      hSuff hIndep hd_pos hvc hvc₁ hvc₂ hN_L hNL_le_NU hδ₀ hδ₁
      hθ h₁ h₂ hhθ_mem hh₁_mem hh₂_mem hCons hε₁ hε₂₀ hc₁ hc₂
  refine ⟨E, hE_meas, hE_prob, fun p hp hsurplus ↦ ?_⟩
  have hnonneg : 0 ≤ coTrainingBenefit P cΓ N_L N_U (h₁ p.1 p.2) (h₂ p.1 p.2) :=
    coTrainingBenefit_nonneg P hcΓ N_L N_U (h₁ p.1 p.2) (h₂ p.1 p.2)
  have hdis_bound := (hE_bound p hp).2
  linarith

end GeneralizationBound

/-! ### 2. Corollaries 3.8 and 3.9: Monotonicity in Unlabeled Size, Independence, and Agreement -/

section Corollaries

/-- **Corollary 3.8 (`\label{cor:NU}`), Effect of Unlabeled Sample Size**:
with $N_L > 0$ fixed, $0 < c_\Gamma$, $0 < C_2$, $\delta \in (0, 1)$, $d_{\mathrm{agree}} < 1$,
and $0 < \mathrm{indep}$, as $N_{U,1} < N_{U,2}$ grows:
1. $\Gamma(\frac{N_{U,1}}{N_L + N_{U,1}}, d_{\mathrm{agree}}, \mathrm{indep}) <
   \Gamma(\frac{N_{U,2}}{N_L + N_{U,2}}, d_{\mathrm{agree}}, \mathrm{indep})$,
2. $C_2 \sqrt{\frac{\ln(1/\delta)}{N_L + N_{U,2}}} <
   C_2 \sqrt{\frac{\ln(1/\delta)}{N_L + N_{U,1}}}$,
3. the overall generalization bound `generalizationBoundRHS` strictly decreases. -/
theorem cotraining_generalization_bound_mono_unlabeled
    (empRisk C₁ : ℝ) (d_eff : ℕ) {N_L N_U₁ N_U₂ : ℕ} (hL : 0 < N_L) (hU : N_U₁ < N_U₂)
    {cΓ dAgree indep C₂ δ : ℝ} (hcΓ : 0 < cΓ) (hd : dAgree < 1) (hi : 0 < indep)
    (hC₂ : 0 < C₂) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    unlabeledBenefit cΓ (unlabeledFraction N_L N_U₁) dAgree indep <
        unlabeledBenefit cΓ (unlabeledFraction N_L N_U₂) dAgree indep ∧
      C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₂ : ℝ))) <
        C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₁ : ℝ))) ∧
      generalizationBoundRHS empRisk C₁ d_eff N_L N_U₂ cΓ dAgree indep C₂ δ <
        generalizationBoundRHS empRisk C₁ d_eff N_L N_U₁ cΓ dAgree indep C₂ δ := by
  have hfrac := unlabeledFraction_strictMono hL hU
  have hfactor : 0 < cΓ * (1 - dAgree) * indep := partial_unlabeledBenefit_frac_pos hcΓ hd hi
  have hΓ_lt : unlabeledBenefit cΓ (unlabeledFraction N_L N_U₁) dAgree indep <
      unlabeledBenefit cΓ (unlabeledFraction N_L N_U₂) dAgree indep := by
    rw [unlabeledBenefit_def, unlabeledBenefit_def]
    nlinarith
  have hlog_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ₀).mpr hδ₁)
  have hd1 : (0 : ℝ) < (N_L : ℝ) + (N_U₁ : ℝ) := by positivity
  have hd2 : (0 : ℝ) < (N_L : ℝ) + (N_U₂ : ℝ) := by positivity
  have hd_lt : (N_L : ℝ) + (N_U₁ : ℝ) < (N_L : ℝ) + (N_U₂ : ℝ) := by
    linarith [show (N_U₁ : ℝ) < (N_U₂ : ℝ) from Nat.cast_lt.mpr hU]
  have hdiv_lt : Real.log (1 / δ) / ((N_L : ℝ) + (N_U₂ : ℝ)) <
      Real.log (1 / δ) / ((N_L : ℝ) + (N_U₁ : ℝ)) :=
    div_lt_div_of_pos_left hlog_pos hd1 hd_lt
  have hsqrt_lt : √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₂ : ℝ))) <
      √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₁ : ℝ))) :=
    Real.sqrt_lt_sqrt (by positivity) hdiv_lt
  have hpen_lt : C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₂ : ℝ))) <
      C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₁ : ℝ))) :=
    mul_lt_mul_of_pos_left hsqrt_lt hC₂
  refine ⟨hΓ_lt, hpen_lt, ?_⟩
  rw [generalizationBoundRHS_def, generalizationBoundRHS_def]
  linarith

/-- **Corollary 3.9 (`\label{cor:views}`), (i) Effect of View Conditional Independence**:
stronger conditional independence ($\mathrm{indep}_1 < \mathrm{indep}_2$) strictly increases
$\Gamma$ and strictly decreases the generalization bound `generalizationBoundRHS` whenever
$c_\Gamma > 0$, $N_U > 0$, and $d_{\mathrm{agree}} < 1$. -/
theorem cotraining_generalization_bound_mono_indep
    (empRisk C₁ : ℝ) (d_eff N_L : ℕ) {N_U : ℕ} (hU : 0 < N_U)
    {cΓ dAgree indep₁ indep₂ C₂ δ : ℝ} (hcΓ : 0 < cΓ) (hd : dAgree < 1)
    (hi : indep₁ < indep₂) :
    unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree indep₁ <
        unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree indep₂ ∧
      generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ dAgree indep₂ C₂ δ <
        generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ dAgree indep₁ C₂ δ := by
  have hΓ_lt :=
    unlabeledBenefit_strictMono_indep hcΓ (unlabeledFraction_pos (N_L := N_L) hU) hd hi
  refine ⟨hΓ_lt, ?_⟩
  rw [generalizationBoundRHS_def, generalizationBoundRHS_def]
  linarith

/-- **Corollary 3.9 (`\label{cor:views}`), (ii) Effect of View Agreement**:
lower inter-view disagreement ($d_{\mathrm{agree},1} < d_{\mathrm{agree},2}$) strictly increases
$\Gamma$ and strictly decreases the generalization bound `generalizationBoundRHS` whenever
$c_\Gamma > 0$, $N_U > 0$, and $\mathrm{indep} > 0$. -/
theorem cotraining_generalization_bound_anti_disagreement
    (empRisk C₁ : ℝ) (d_eff N_L : ℕ) {N_U : ℕ} (hU : 0 < N_U)
    {cΓ dAgree₁ dAgree₂ indep C₂ δ : ℝ} (hcΓ : 0 < cΓ) (hi : 0 < indep)
    (hd : dAgree₁ < dAgree₂) :
    unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree₂ indep <
        unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree₁ indep ∧
      generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ dAgree₁ indep C₂ δ <
        generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ dAgree₂ indep C₂ δ := by
  have hη : 0 < unlabeledFraction N_L N_U := unlabeledFraction_pos hU
  have hfactor : 0 < cΓ * unlabeledFraction N_L N_U * indep := by positivity
  have hΓ_lt : unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree₂ indep <
      unlabeledBenefit cΓ (unlabeledFraction N_L N_U) dAgree₁ indep := by
    rw [unlabeledBenefit_def, unlabeledBenefit_def]
    nlinarith
  refine ⟨hΓ_lt, ?_⟩
  rw [generalizationBoundRHS_def, generalizationBoundRHS_def]
  linarith

/-- **Corollary 3.8 (`\label{cor:NU}`), Distribution-Level Effect of Unlabeled Sample Size**:
for a joint distribution $P$ and view classifiers $h^{(1)}, h^{(2)}$ with
$d_P(h^{(1)}, h^{(2)}) < 1$ and $0 < \mathrm{indep}(P)$, as $N_{U,1} < N_{U,2}$ grows with
$N_L > 0$, $0 < c_\Gamma$, $0 < C_2$, and $\delta \in (0, 1)$,
`coTrainingBenefit P cΓ N_L N_U h₁ h₂` strictly increases, the unlabeled confidence penalty
strictly decreases, and `generalizationBoundRHS` evaluated at `(disagreementRate P h₁ h₂,
condIndepStrength P)` strictly decreases. -/
theorem cotraining_generalizationBoundRHS_mono_unlabeled {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    (empRisk C₁ : ℝ) (d_eff : ℕ) {N_L N_U₁ N_U₂ : ℕ} (hL : 0 < N_L) (hU : N_U₁ < N_U₂)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    {cΓ C₂ δ : ℝ} (hcΓ : 0 < cΓ) (hd : disagreementRate P h₁ h₂ < 1)
    (hi : 0 < condIndepStrength P) (hC₂ : 0 < C₂) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    coTrainingBenefit P cΓ N_L N_U₁ h₁ h₂ < coTrainingBenefit P cΓ N_L N_U₂ h₁ h₂ ∧
      C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₂ : ℝ))) <
        C₂ * √(Real.log (1 / δ) / ((N_L : ℝ) + (N_U₁ : ℝ))) ∧
      generalizationBoundRHS empRisk C₁ d_eff N_L N_U₂ cΓ
          (disagreementRate P h₁ h₂) (condIndepStrength P) C₂ δ <
        generalizationBoundRHS empRisk C₁ d_eff N_L N_U₁ cΓ
          (disagreementRate P h₁ h₂) (condIndepStrength P) C₂ δ := by
  simpa only [coTrainingBenefit_def] using
    cotraining_generalization_bound_mono_unlabeled empRisk C₁ d_eff hL hU hcΓ hd hi hC₂ hδ₀ hδ₁

/-- **Corollary 3.9 (`\label{cor:views}`), (i) Distribution-Level Effect of View Conditional
Independence**: stronger conditional independence $\mathrm{indep}(P_1) < \mathrm{indep}(P_2)$
at fixed sample sizes $N_L, N_U$ ($N_U > 0$) and matched disagreement rate
$d_{P_1}(h^{(1)}, h^{(2)}) = d_{P_2}(h'^{(1)}, h'^{(2)}) < 1$ strictly increases
`coTrainingBenefit` and strictly decreases `generalizationBoundRHS`. -/
theorem cotraining_generalizationBoundRHS_mono_indep {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P₁ P₂ : Measure (X₁ × X₂ × Bool))
    (empRisk C₁ : ℝ) (d_eff N_L : ℕ) {N_U : ℕ} (hU : 0 < N_U)
    {cΓ C₂ δ : ℝ} (hcΓ : 0 < cΓ)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} {h₁' : X₁ → Bool} {h₂' : X₂ → Bool}
    (hd_eq : disagreementRate P₁ h₁ h₂ = disagreementRate P₂ h₁' h₂')
    (hd : disagreementRate P₁ h₁ h₂ < 1)
    (hi : condIndepStrength P₁ < condIndepStrength P₂) :
    coTrainingBenefit P₁ cΓ N_L N_U h₁ h₂ < coTrainingBenefit P₂ cΓ N_L N_U h₁' h₂' ∧
      generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ
          (disagreementRate P₂ h₁' h₂') (condIndepStrength P₂) C₂ δ <
        generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ
          (disagreementRate P₁ h₁ h₂) (condIndepStrength P₁) C₂ δ := by
  have hbase := cotraining_generalization_bound_mono_indep empRisk C₁ d_eff N_L hU
    (cΓ := cΓ) (dAgree := disagreementRate P₁ h₁ h₂) (C₂ := C₂) (δ := δ) hcΓ hd hi
  simpa only [coTrainingBenefit_def, hd_eq] using hbase

/-- **Corollary 3.9 (`\label{cor:views}`), (ii) Distribution-Level Effect of View Agreement**:
lower inter-view disagreement $d_P(h^{(1)}, h^{(2)}) < d_P(h'^{(1)}, h'^{(2)})$ on $P$ strictly
increases `coTrainingBenefit` and strictly decreases `generalizationBoundRHS` whenever
$c_\Gamma > 0$, $N_U > 0$, and $\mathrm{indep}(P) > 0$. -/
theorem cotraining_generalizationBoundRHS_anti_disagreement {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    (empRisk C₁ : ℝ) (d_eff N_L : ℕ) {N_U : ℕ} (hU : 0 < N_U)
    {cΓ C₂ δ : ℝ} (hcΓ : 0 < cΓ) (hi : 0 < condIndepStrength P)
    {h₁ h₁' : X₁ → Bool} {h₂ h₂' : X₂ → Bool}
    (hd : disagreementRate P h₁ h₂ < disagreementRate P h₁' h₂') :
    coTrainingBenefit P cΓ N_L N_U h₁' h₂' < coTrainingBenefit P cΓ N_L N_U h₁ h₂ ∧
      generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ
          (disagreementRate P h₁ h₂) (condIndepStrength P) C₂ δ <
        generalizationBoundRHS empRisk C₁ d_eff N_L N_U cΓ
          (disagreementRate P h₁' h₂') (condIndepStrength P) C₂ δ := by
  simpa only [coTrainingBenefit_def] using
    cotraining_generalization_bound_anti_disagreement empRisk C₁ d_eff N_L hU hcΓ hi hd

end Corollaries

/-! ### 3. Joint Non-Vacuity Domain Witnesses -/

section NonVacuityWitness

/-- **Joint Non-Vacuity Domain Witness**: on $\mathcal{X}_1 = \mathrm{Bool}, \mathcal{X}_2 =
\mathrm{Bool}$, the uniform distribution $P$ over $\{(y, y, y) : y \in \mathrm{Bool}\}$ and
view-identity hypothesis classes $\mathcal{H}_1 = \{\mathrm{id}\}, \mathcal{H}_2 = \{\mathrm{id}\},
\mathcal{H} = \{u \mapsto u.1\}$ simultaneously satisfy `IsProbabilityMeasure P`,
`IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ 0`, `AreViewsCondIndep P`,
`condIndepStrength P = 1`, `HasSymmetricCondErrorTwo P id 0`,
`HasBoundedVCDim ℋ 1`, `HasVCDimLe (viewOneSubsets ℋ₁) 1`, `HasVCDimLe (viewTwoSubsets ℋ₂) 1`,
`disagreementRate P id id = 0`, and strictly positive co-training benefit
`coTrainingBenefit P 1 3 5 id id = 5 / 8 > 0`. -/
theorem exists_joint_cotraining_domain_witness :
    ∃ (P : Measure (Bool × Bool × Bool))
      (ℋ : Set (Bool × Bool → Bool)) (ℋ₁ : Set (Bool → Bool)) (ℋ₂ : Set (Bool → Bool)),
      IsProbabilityMeasure P ∧
      IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ 0 ∧
      AreViewsCondIndep P ∧
      condIndepStrength P = 1 ∧
      HasSymmetricCondErrorTwo P id 0 ∧
      HasBoundedVCDim ℋ 1 ∧
      HasVCDimLe (viewOneSubsets ℋ₁) 1 ∧
      HasVCDimLe (viewTwoSubsets ℋ₂) 1 ∧
      disagreementRate P id id = 0 ∧
      coTrainingBenefit P 1 3 5 id id = 5 / 8 ∧
      0 < coTrainingBenefit P 1 3 5 id id := by
  let P : Measure (Bool × Bool × Bool) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (true, true, true) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (false, false, false)
  let ℋ : Set (Bool × Bool → Bool) := {fun u ↦ u.1}
  let ℋ₁ : Set (Bool → Bool) := {id}
  let ℋ₂ : Set (Bool → Bool) := {id}
  have hprob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have herr1 : viewOneError P id = 0 := by
    rw [viewOneError_eq_measureReal P Measurable.of_discrete, Measure.real]
    simp [P]
  have herr2 : viewTwoError P id = 0 := by
    rw [viewTwoError_eq_measureReal P Measurable.of_discrete, Measure.real]
    simp [P]
  have hsuff : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ 0 := by
    refine ⟨⟨id, Set.mem_singleton id, Measurable.of_discrete, ?_⟩,
      ⟨id, Set.mem_singleton id, Measurable.of_discrete, ?_⟩⟩
    · simpa [viewOneError_def] using herr1.le
    · simpa [viewTwoError_def] using herr2.le
  have hindep : AreViewsCondIndep P := by
    intro A B _ _ y
    cases y
    · by_cases hA : false ∈ A <;> by_cases hB : false ∈ B <;> simp [P, hA, hB]
    · by_cases hA : true ∈ A <;> by_cases hB : true ∈ B <;> simp [P, hA, hB]
  have hstr : condIndepStrength P = 1 :=
    (condIndepStrength_eq_one_iff P).mpr hindep
  have hsym : HasSymmetricCondErrorTwo P id 0 := by
    refine ⟨le_rfl, zero_le_one, fun y ↦ ?_⟩
    cases y <;> simp [P, Measure.real]
  have hvc : HasBoundedVCDim ℋ 1 := by
    rw [hasBoundedVCDim_iff]
    have hsub : jointSubsets ℋ =
        ({({u : Bool × Bool | u.1 = true})} : Set (Set (Bool × Bool))) := by
      ext S
      simp [ℋ]
    rw [hsub]
    exact hasVCDimLe_singleton _ 1
  have hvc1 : HasVCDimLe (viewOneSubsets ℋ₁) 1 := by
    have hsub : viewOneSubsets ℋ₁ = ({({x : Bool | x = true})} : Set (Set Bool)) := by
      ext S
      simp [ℋ₁]
    rw [hsub]
    exact hasVCDimLe_singleton _ 1
  have hvc2 : HasVCDimLe (viewTwoSubsets ℋ₂) 1 := by
    have hsub : viewTwoSubsets ℋ₂ = ({({x : Bool | x = true})} : Set (Set Bool)) := by
      ext S
      simp [ℋ₂]
    rw [hsub]
    exact hasVCDimLe_singleton _ 1
  have hdis : disagreementRate P id id = 0 := by
    rw [disagreementRate_eq_measureReal P Measurable.of_discrete Measurable.of_discrete,
      Measure.real]
    simp [P]
  have hben : coTrainingBenefit P 1 3 5 id id = 5 / 8 := by
    rw [coTrainingBenefit_def, unlabeledBenefit_def, unlabeledFraction_def, hdis, hstr]
    norm_num
  refine ⟨P, ℋ, ℋ₁, ℋ₂, hprob, hsuff, hindep, hstr, hsym, hvc, hvc1, hvc2, hdis, hben, ?_⟩
  linarith

/-- **Non-Vacuity of `cotraining_generalization_bound_with_benefit`**: on the `Bool × Bool × Bool`
domain witness above with $N_L = 3, N_U = 5, d_{\mathrm{eff}} = 1, \delta = 1/2, c_\Gamma = 1$,
and $\varepsilon_1 = \varepsilon_2 = 0$, the consensus surplus condition holds strictly for every
sample pair $(S, U)$, yielding strictly positive benefit $\Gamma = 5/8 > 0$. -/
theorem exists_joint_cotraining_benefit_surplus_witness :
    ∃ (P : Measure (Bool × Bool × Bool))
      (ℋ : Set (Bool × Bool → Bool)) (ℋ₁ : Set (Bool → Bool)) (ℋ₂ : Set (Bool → Bool)),
      IsProbabilityMeasure P ∧
      IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ 0 ∧
      AreViewsCondIndep P ∧
      HasBoundedVCDim ℋ 1 ∧
      HasVCDimLe (viewOneSubsets ℋ₁) 1 ∧
      HasVCDimLe (viewTwoSubsets ℋ₂) 1 ∧
      HasClassCondErrorBound P (fun u ↦ u.1) (1 / 2 - 0) ∧
      HasClassCondErrorBound P (fun u ↦ u.2) (1 / 2 - 0) ∧
      0 < coTrainingBenefit P 1 3 5 id id ∧
      ∀ (S : Fin 3 → Bool × Bool × Bool) (U : Fin 5 → Bool × Bool),
        coTrainingBenefit P 1 3 5 id id ≤
          (empiricalError S (fun u ↦ u.1) +
            7 * √(((1 : ℕ) * Real.log ((3 : ℕ) / (1 : ℕ)) + Real.log (1 / (1 / 2 : ℝ))) /
              (3 : ℕ))) -
          (empiricalDisagreement U id id + 0 * 0) := by
  obtain ⟨P, ℋ, ℋ₁, ℋ₂, hprob, hsuff, hindep, _, hsym, hvc, hvc1, hvc2, hdis, _, hben_pos⟩ :=
    exists_joint_cotraining_domain_witness
  have herr1 : viewOneError P id = 0 := by
    have hdis0 := disagreementRate_eq_of_areViewsCondIndep P hindep (h₁ := id)
      Measurable.of_discrete Measurable.of_discrete hsym
    linarith
  have hc₁ : HasClassCondErrorBound P (fun u : Bool × Bool ↦ u.1) (1 / 2 - 0) := by
    refine ⟨by norm_num, by norm_num, fun y ↦ ?_⟩
    rw [viewOneError_eq_measureReal P Measurable.of_discrete] at herr1
    have hsub : {z : Bool × Bool × Bool | z.1 ≠ z.2.2 ∧ z.2.2 = y} ⊆
        {z : Bool × Bool × Bool | z.1 ≠ z.2.2} := fun _ hz ↦ hz.1
    have h0 : P.real {z : Bool × Bool × Bool | z.1 ≠ z.2.2 ∧ z.2.2 = y} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq herr1) measureReal_nonneg
    rw [h0]; positivity
  have hc₂ : HasClassCondErrorBound P (fun u : Bool × Bool ↦ u.2) (1 / 2 - 0) :=
    ⟨by norm_num, by norm_num, fun y ↦ by simpa using (hsym.2.2 y).le⟩
  refine ⟨P, ℋ, ℋ₁, ℋ₂, hprob, hsuff, hindep, hvc, hvc1, hvc2, hc₁, hc₂, hben_pos, fun S U ↦ ?_⟩
  have hemp_nn : 0 ≤ empiricalError S (fun u ↦ u.1) := empiricalError_nonneg S _
  have hdis_le : empiricalDisagreement U id id ≤ 1 := empiricalDisagreement_le_one U id id
  have hexp1 : Real.exp 1 < 3 := by
    have hpow : (5 / 6 : ℝ) ^ 6 < (Real.exp (-1 / 6)) ^ 6 := pow_lt_pow_left₀
      (by linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]) (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at hpow
    have hmul := mul_lt_mul_of_pos_left hpow (Real.exp_pos 1)
    rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at hmul
    norm_num at hmul; linarith
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hrad_ge : (1 / 4 : ℝ) ≤
      (((1 : ℕ) : ℝ) * Real.log ((3 : ℕ) / (1 : ℕ)) + Real.log (1 / (1 / 2 : ℝ))) /
        ((3 : ℕ) : ℝ) := by norm_num; linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ √((((1 : ℕ) : ℝ) * Real.log ((3 : ℕ) / (1 : ℕ)) +
      Real.log (1 / (1 / 2 : ℝ))) / ((3 : ℕ) : ℝ)) :=
    calc (1 / 2 : ℝ) = √(1 / 4 : ℝ) := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt hrad_ge
  linarith

end NonVacuityWitness

end Papers.arxiv_2510_07509
