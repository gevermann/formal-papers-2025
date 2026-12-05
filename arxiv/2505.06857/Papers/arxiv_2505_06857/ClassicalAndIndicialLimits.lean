module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Sato, Kouichi Takemura,
   "Degenerations of $q$-Heun equation", arXiv:2505.06857v1, https://arxiv.org/abs/2505.06857.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06857.Defs

/-!
# Classical $q \to 1$ Differential Limits and $q\text{-P}(A_4)$ Local Indicial Equations

Formalization of Sections 5.3 and 6 of Chihiro Sato and Kouichi Takemura,
*Degenerations of $q$-Heun equation* (`arXiv:2505.06857v1`, 2025-05-11;
`main.tex`, lines 1531–1750):

1. **Section 5.3 (Classical $q \to 1$ differential limits)**: specializations of the $q = 1 +
   \varepsilon \to 1$ limit ODE to the confluent Heun (CHE, including reduced CHE), biconfluent
   Heun (BHE), and doubly confluent Heun (DHE, including singly- and doubly-reduced DHE)
   equations.
2. **Section 6 (Local indicial equations of $q\text{-P}(A_4)$ at $x = 0$ and $x = \infty$)**:
   leading-coefficient extraction for Frobenius expansions $x^\rho \sum_{n=0}^N c_n x^n$ at
   $x = 0$ (yielding the quadratic indicial equation $a_1 q^{2\rho} + (\theta_1 + \theta_2) q^\rho
   - \kappa_1 \kappa_2 a_2 a_3 = 0$) and Laurent expansions $x^{-\rho} \sum_{n=0}^N c_n x^{-n}$ at
   $x = \infty$ (yielding the linear indicial equation $\kappa_2 q^\rho - q = 0$).

## Main declarations

* **Section 5.3**: `IsQuadQShiftCoeffLimit`, `exists_che_of_confluent_qLimit`,
  `exists_reduced_che_of_reduced_confluent_qLimit`, `exists_bhe_of_biconfluent_qLimit`,
  `exists_dhe_of_doublyConfluent_qLimit`,
  `exists_reduced_dhe_of_singlyReduced_doublyConfluent_qLimit`,
  `doublyReduced_dhe_of_doublyReduced_doublyConfluent_qLimit`.
* **Section 6**: `qPMA4Op`, `frobeniusSeriesAtZero`, `laurentSeriesAtInfty`,
  `qPMA4Op_frobeniusSeriesAtZero_factor`, `qPMA4Op_frobeniusZero_leading_eq_zero_iff`,
  `exists_two_roots_qPMA4Op_indicialZero`, `qPMA4Op_laurentSeriesAtInfty_factor`,
  `qPMA4Op_laurentInfty_leading_eq_zero_iff`, `qPMA4Op_indicialInfty_eq_zero_iff_unique`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06857

open QCalculus ODE Filter Asymptotics
open scoped Topology

/-! ### Section 5.3: Classical $q = 1 + \varepsilon \to 1$ Differential Limits -/

section ClassicalLimits

/-- Nine-tuple scaling limit hypothesis for $(a_{-,i}, a_{+,i}, a_{0,i})$ ($i \in \{0, 1, 2\}$)
as $q = 1 + \varepsilon \to 1$. -/
def IsQuadQShiftCoeffLimit
    (aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ)
    (b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ) : Prop :=
  Tendsto (fun ε ↦ (aₘ₂ ε + aₚ₂ ε + a₀₂ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₂₀) ∧
  Tendsto (fun ε ↦ (aₘ₁ ε + aₚ₁ ε + a₀₁ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₁₀) ∧
  Tendsto (fun ε ↦ (aₘ₀ ε + aₚ₀ ε + a₀₀ ε) / ε ^ 2) (𝓝[≠] 0) (𝓝 b₀₀) ∧
  Tendsto (fun ε ↦ (aₚ₂ ε - aₘ₂ ε) / ε) (𝓝[≠] 0) (𝓝 b₂₁) ∧
  Tendsto (fun ε ↦ (aₚ₁ ε - aₘ₁ ε) / ε) (𝓝[≠] 0) (𝓝 b₁₁) ∧
  Tendsto (fun ε ↦ (aₚ₀ ε - aₘ₀ ε) / ε) (𝓝[≠] 0) (𝓝 b₀₁) ∧
  Tendsto (fun ε ↦ (aₚ₂ ε + aₘ₂ ε) / 2) (𝓝[≠] 0) (𝓝 b₂) ∧
  Tendsto (fun ε ↦ (aₚ₁ ε + aₘ₁ ε) / 2) (𝓝[≠] 0) (𝓝 b₁) ∧
  Tendsto (fun ε ↦ (aₚ₀ ε + aₘ₀ ε) / 2) (𝓝[≠] 0) (𝓝 b₀)

/-- Confluent $q \to 1$ differential limit: when $a_{+,2}(\varepsilon) = 0$ near $\varepsilon = 0$,
the second-order limit coefficient $b_2$ vanishes and a power-gauged rescaling solves the
confluent Heun differential equation (CHE) whenever $b_1 \neq 0$, $b_0 \neq 0$, and
$b_{2,1} \neq 0$. -/
theorem exists_che_of_confluent_qLimit
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hlimC : IsQuadQShiftCoeffLimit aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀
      b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀)
    (hb₁ : b₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₂₁ : b₂₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg_diff : ∀ x ∈ S', (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ᶠ ε in 𝓝[≠] 0, IsQuadQShiftEqOn (aₚ₂ ε) (aₚ₁ ε) (aₚ₀ ε)
      (-(a₀₂ ε)) (-(a₀₁ ε)) (-(a₀₀ ε)) (aₘ₂ ε) (aₘ₁ ε) (aₘ₀ ε) (1 + ε) g S')
    (hap2 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₂ ε = 0) :
    b₂ = 0 ∧ ∃ ρ α β γ δ B c : ℂ, c ≠ 0 ∧
      ODE.IsConfluentHeunODESolOn α β γ δ B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨hm2_0, hm1_0, hm0_0, hm2_1, hm1_1, hm0_1, hm2_2, hm1_2, hm0_2⟩ := hlimC
  have hb₂ : b₂ = 0 := eq_zero_of_tendsto_half_sum_of_pos_eq_zero hm2_0 hm2_1 hm2_2 hap2
  have hlim := isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg_diff heq
  rw [hb₂] at hlim
  exact ⟨hb₂, ODE.exists_isConfluentHeunODESolOn_of_isLimitHeunODESolOn hb₁ hb₀ hb₂₁ hS' hSlit hlim⟩

/-- Reduced confluent $q \to 1$ differential limit: when $a_{+,2}(\varepsilon) = 0$ (or
$a_{-,2}(\varepsilon) = 0$) and $a_{0,2}(\varepsilon) = 0$ near $\varepsilon = 0$, both $b_2 = 0$
and $b_{2,1} = 0$, yielding a solution of the reduced confluent Heun differential equation. -/
theorem exists_reduced_che_of_reduced_confluent_qLimit
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hlimC : IsQuadQShiftCoeffLimit aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀
      b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀)
    (hb₁ : b₁ ≠ 0) (hb₀ : b₀ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg_diff : ∀ x ∈ S', (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ᶠ ε in 𝓝[≠] 0, IsQuadQShiftEqOn (aₚ₂ ε) (aₚ₁ ε) (aₚ₀ ε)
      (-(a₀₂ ε)) (-(a₀₁ ε)) (-(a₀₀ ε)) (aₘ₂ ε) (aₘ₁ ε) (aₘ₀ ε) (1 + ε) g S')
    (hpn2 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₂ ε = 0 ∨ aₘ₂ ε = 0)
    (ha02 : ∀ᶠ ε in 𝓝[≠] 0, a₀₂ ε = 0) :
    (b₂ = 0 ∧ b₂₁ = 0) ∧ ∃ ρ γ δ c_lin B c : ℂ, c ≠ 0 ∧
      ODE.IsReducedConfluentHeunODESolOn γ δ c_lin B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨hm2_0, hm1_0, hm0_0, hm2_1, hm1_1, hm0_1, hm2_2, hm1_2, hm0_2⟩ := hlimC
  obtain ⟨hb₂, hb₂₁⟩ := eq_zero_of_tendsto_diff_div_of_zero hm2_0 hm2_1 hm2_2 hpn2 ha02
  have hlim := isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg_diff heq
  rw [hb₂, hb₂₁] at hlim
  exact ⟨⟨hb₂, hb₂₁⟩,
    ODE.isReducedConfluentHeunODESolOn_of_isLimitHeunODESolOn hb₁ hb₀ hS' hSlit hlim⟩

/-- Biconfluent $q \to 1$ differential limit: when $a_{+,2}(\varepsilon) = a_{+,1}(\varepsilon) = 0$
near $\varepsilon = 0$, both $b_2 = 0$ and $b_1 = 0$, yielding a solution of the biconfluent Heun
differential equation (BHE) whenever $b_0 \neq 0$ and $b_{2,1} \neq 0$. -/
theorem exists_bhe_of_biconfluent_qLimit
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hlimC : IsQuadQShiftCoeffLimit aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀
      b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀)
    (hb₀ : b₀ ≠ 0) (hb₂₁ : b₂₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg_diff : ∀ x ∈ S', (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ᶠ ε in 𝓝[≠] 0, IsQuadQShiftEqOn (aₚ₂ ε) (aₚ₁ ε) (aₚ₀ ε)
      (-(a₀₂ ε)) (-(a₀₁ ε)) (-(a₀₀ ε)) (aₘ₂ ε) (aₘ₁ ε) (aₘ₀ ε) (1 + ε) g S')
    (hap2 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₂ ε = 0)
    (hap1 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₁ ε = 0) :
    (b₂ = 0 ∧ b₁ = 0) ∧ ∃ ρ α γ δ B c : ℂ, c ≠ 0 ∧
      ODE.IsBiconfluentHeunODESolOn α γ δ B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨hm2_0, hm1_0, hm0_0, hm2_1, hm1_1, hm0_1, hm2_2, hm1_2, hm0_2⟩ := hlimC
  have hb₂ : b₂ = 0 := eq_zero_of_tendsto_half_sum_of_pos_eq_zero hm2_0 hm2_1 hm2_2 hap2
  have hb₁ : b₁ = 0 := eq_zero_of_tendsto_half_sum_of_pos_eq_zero hm1_0 hm1_1 hm1_2 hap1
  have hlim := isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg_diff heq
  rw [hb₂, hb₁] at hlim
  exact ⟨⟨hb₂, hb₁⟩,
    ODE.exists_isBiconfluentHeunODESolOn_of_isLimitHeunODESolOn hb₀ hb₂₁ hS' hSlit hlim⟩

/-- Doubly confluent $q \to 1$ differential limit: when $a_{+,2}(\varepsilon) = a_{+,0}(\varepsilon)
= 0$ near $\varepsilon = 0$, both $b_2 = 0$ and $b_0 = 0$, yielding a solution of the doubly
confluent Heun differential equation (DHE) whenever $b_1 \neq 0$, $b_{2,1} \neq 0$, and
$b_{0,1} \neq 0$. -/
theorem exists_dhe_of_doublyConfluent_qLimit
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀ : ℂ}
    (hlimC : IsQuadQShiftCoeffLimit aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀
      b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ b₀₀)
    (hb₁ : b₁ ≠ 0) (hb₂₁ : b₂₁ ≠ 0) (hb₀₁ : b₀₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ} (hS' : IsOpen S') (hSlit : S' ⊆ Complex.slitPlane)
    (hg_diff : ∀ x ∈ S', (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ᶠ ε in 𝓝[≠] 0, IsQuadQShiftEqOn (aₚ₂ ε) (aₚ₁ ε) (aₚ₀ ε)
      (-(a₀₂ ε)) (-(a₀₁ ε)) (-(a₀₀ ε)) (aₘ₂ ε) (aₘ₁ ε) (aₘ₀ ε) (1 + ε) g S')
    (hap2 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₂ ε = 0)
    (hap0 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₀ ε = 0) :
    (b₂ = 0 ∧ b₀ = 0) ∧ ∃ ρ α γ δ B c : ℂ, c ≠ 0 ∧
      ODE.IsDoublyConfluentHeunODESolOn α γ δ B
        (fun z ↦ (c * z) ^ (-ρ) * g (c * z)) {z | c * z ∈ S'} := by
  obtain ⟨hm2_0, hm1_0, hm0_0, hm2_1, hm1_1, hm0_1, hm2_2, hm1_2, hm0_2⟩ := hlimC
  have hb₂ : b₂ = 0 := eq_zero_of_tendsto_half_sum_of_pos_eq_zero hm2_0 hm2_1 hm2_2 hap2
  have hb₀ : b₀ = 0 := eq_zero_of_tendsto_half_sum_of_pos_eq_zero hm0_0 hm0_1 hm0_2 hap0
  have hlim := isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg_diff heq
  rw [hb₂, hb₀] at hlim
  exact ⟨⟨hb₂, hb₀⟩,
    ODE.exists_isDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn hb₁ hb₂₁ hb₀₁ hS' hSlit hlim⟩

/-- Singly-reduced doubly confluent $q \to 1$ differential limit (`b₀₀ = 0`): when
$a_{+,2}(\varepsilon) = a_{+,0}(\varepsilon) = 0$ and either $a_{0,2}(\varepsilon) = 0$ or
$a_{0,0}(\varepsilon) = 0$ near $\varepsilon = 0$, we obtain $b_2 = b_0 = 0$ and
$b_{2,1} = 0$ or $b_{0,1} = 0$, yielding a solution of
`ODE.IsReducedDoublyConfluentHeunODESolOn`. -/
theorem exists_reduced_dhe_of_singlyReduced_doublyConfluent_qLimit
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ : ℂ}
    (hlimC : IsQuadQShiftCoeffLimit aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀
      b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ 0)
    (hb₁ : b₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ}
    (hg_diff : ∀ x ∈ S', (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ᶠ ε in 𝓝[≠] 0, IsQuadQShiftEqOn (aₚ₂ ε) (aₚ₁ ε) (aₚ₀ ε)
      (-(a₀₂ ε)) (-(a₀₁ ε)) (-(a₀₀ ε)) (aₘ₂ ε) (aₘ₁ ε) (aₘ₀ ε) (1 + ε) g S')
    (hap2 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₂ ε = 0)
    (hap0 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₀ ε = 0)
    (hred : (∀ᶠ ε in 𝓝[≠] 0, a₀₂ ε = 0) ∨ (∀ᶠ ε in 𝓝[≠] 0, a₀₀ ε = 0)) :
    (b₂ = 0 ∧ b₀ = 0 ∧ (b₂₁ = 0 ∨ b₀₁ = 0)) ∧
      ∃ c₀ γ δ c₁ B : ℂ, ODE.IsReducedDoublyConfluentHeunODESolOn c₀ γ δ c₁ B g S' := by
  obtain ⟨hm2_0, hm1_0, hm0_0, hm2_1, hm1_1, hm0_1, hm2_2, hm1_2, hm0_2⟩ := hlimC
  have hb₂ : b₂ = 0 := eq_zero_of_tendsto_half_sum_of_pos_eq_zero hm2_0 hm2_1 hm2_2 hap2
  have hb₀ : b₀ = 0 := eq_zero_of_tendsto_half_sum_of_pos_eq_zero hm0_0 hm0_1 hm0_2 hap0
  have h1red : b₂₁ = 0 ∨ b₀₁ = 0 := by
    rcases hred with ha02 | ha00
    · left
      exact (eq_zero_of_tendsto_diff_div_of_zero hm2_0 hm2_1 hm2_2
        (hap2.mono fun _ h ↦ Or.inl h) ha02).2
    · right
      exact (eq_zero_of_tendsto_diff_div_of_zero hm0_0 hm0_1 hm0_2
        (hap0.mono fun _ h ↦ Or.inl h) ha00).2
  have hlim := isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg_diff heq
  rw [hb₂, hb₀] at hlim
  exact ⟨⟨hb₂, hb₀, h1red⟩,
    ODE.isReducedDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero hb₁ h1red hlim⟩

/-- Doubly-reduced doubly confluent $q \to 1$ differential limit (`b₀₀ = 0`): when
$a_{+,2}(\varepsilon) = a_{+,0}(\varepsilon) = a_{0,2}(\varepsilon) = a_{0,0}(\varepsilon) = 0$
near $\varepsilon = 0$, we obtain $b_2 = b_{2,1} = b_0 = b_{0,1} = 0$, yielding a solution of
`ODE.IsDoublyReducedDoublyConfluentHeunODESolOn`. -/
theorem doublyReduced_dhe_of_doublyReduced_doublyConfluent_qLimit
    {aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀ : ℂ → ℂ}
    {b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ : ℂ}
    (hlimC : IsQuadQShiftCoeffLimit aₘ₂ aₘ₁ aₘ₀ aₚ₂ aₚ₁ aₚ₀ a₀₂ a₀₁ a₀₀
      b₂ b₁ b₀ b₂₁ b₁₁ b₀₁ b₂₀ b₁₀ 0)
    (hb₁ : b₁ ≠ 0)
    {g : ℂ → ℂ} {S' : Set ℂ}
    (hg_diff : ∀ x ∈ S', (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) ∧ DifferentiableAt ℂ (deriv g) x)
    (heq : ∀ᶠ ε in 𝓝[≠] 0, IsQuadQShiftEqOn (aₚ₂ ε) (aₚ₁ ε) (aₚ₀ ε)
      (-(a₀₂ ε)) (-(a₀₁ ε)) (-(a₀₀ ε)) (aₘ₂ ε) (aₘ₁ ε) (aₘ₀ ε) (1 + ε) g S')
    (hap2 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₂ ε = 0)
    (hap0 : ∀ᶠ ε in 𝓝[≠] 0, aₚ₀ ε = 0)
    (ha02 : ∀ᶠ ε in 𝓝[≠] 0, a₀₂ ε = 0)
    (ha00 : ∀ᶠ ε in 𝓝[≠] 0, a₀₀ ε = 0) :
    (b₂ = 0 ∧ b₂₁ = 0 ∧ b₀ = 0 ∧ b₀₁ = 0) ∧
      ODE.IsDoublyReducedDoublyConfluentHeunODESolOn
        (-((b₁₁ + b₁) / b₁)) (b₂₀ / b₁) (b₁₀ / b₁) g S' := by
  obtain ⟨hm2_0, hm1_0, hm0_0, hm2_1, hm1_1, hm0_1, hm2_2, hm1_2, hm0_2⟩ := hlimC
  obtain ⟨hb₂, hb₂₁⟩ := eq_zero_of_tendsto_diff_div_of_zero hm2_0 hm2_1 hm2_2
    (hap2.mono fun _ h ↦ Or.inl h) ha02
  obtain ⟨hb₀, hb₀₁⟩ := eq_zero_of_tendsto_diff_div_of_zero hm0_0 hm0_1 hm0_2
    (hap0.mono fun _ h ↦ Or.inl h) ha00
  have hlim := isLimitHeunODESolOn_of_eventually_isQuadQShiftEqOn
    hm2_0 hm1_0 hm0_0 hm2_1 hm1_1 hm0_1 hm2_2 hm1_2 hm0_2 hg_diff heq
  rw [hb₂, hb₂₁, hb₀, hb₀₁] at hlim
  exact ⟨⟨hb₂, hb₂₁, hb₀, hb₀₁⟩,
    ODE.isDoublyReducedDoublyConfluentHeunODESolOn_of_isLimitHeunODESolOn_zero hb₁ hlim⟩

end ClassicalLimits

/-! ### Section 6: Local Indicial Equations of the $q\text{-P}(A_4)$ Lax Equation at $x = 0$ and
$x = \infty$ -/

section IndicialEquations

/-- Murata's $q\text{-P}(A_4)$ scalar Lax $q$-difference operator
$(q x - a_1 t) f(q x) - \bigl(q^2 \kappa_1 x^2 + d x + (\theta_1 + \theta_2) t\bigr) f(x) +
\kappa_1 \kappa_2 (q x - a_3)(x - a_2 t) f(x / q)$. -/
def qPMA4Op {K : Type*} [CommRing K] [Div K]
    (a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ q : K) (f : K → K) (x : K) : K :=
  (q * x - a₁ * t) * f (q * x) -
    (q ^ 2 * κ₁ * x ^ 2 + d * x + (θ₁ + θ₂) * t) * f x +
    κ₁ * κ₂ * (q * x - a₃) * (x - a₂ * t) * f (x / q)

/-- Definitional unfolding of `qPMA4Op`. -/
theorem qPMA4Op_def {K : Type*} [CommRing K] [Div K]
    (a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ q : K) (f : K → K) (x : K) :
    qPMA4Op a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ q f x =
      (q * x - a₁ * t) * f (q * x) -
        (q ^ 2 * κ₁ * x ^ 2 + d * x + (θ₁ + θ₂) * t) * f x +
        κ₁ * κ₂ * (q * x - a₃) * (x - a₂ * t) * f (x / q) :=
  rfl

/-- Vanishing of `qPMA4Op` on `S` is equivalent to `IsQuadQShiftEqOn` with confluent $q$-Heun
coefficients ($\alpha_2 = 0$). -/
theorem isQuadQShiftEqOn_qPMA4Op_iff {K : Type*} [CommRing K] [Div K]
    (a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ q : K) (f : K → K) (S : Set K) :
    (∀ x ∈ S, qPMA4Op a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ q f x = 0) ↔
      IsQuadQShiftEqOn 0 q (-a₁ * t) (q ^ 2 * κ₁) d ((θ₁ + θ₂) * t)
        (κ₁ * κ₂ * q) (-κ₁ * κ₂ * (q * a₂ * t + a₃)) (κ₁ * κ₂ * a₂ * a₃ * t) q f S := by
  rw [isQuadQShiftEqOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [qPMA4Op_def]
  constructor <;> intro h <;> linear_combination h

/-- Truncated Frobenius series $x^\rho \sum_{n=0}^N c_n x^n$ around $x = 0$. -/
noncomputable def frobeniusSeriesAtZero (ρ : ℂ) (c : ℕ → ℂ) (N : ℕ) (x : ℂ) : ℂ :=
  x ^ ρ * ∑ n ∈ Finset.range (N + 1), c n * x ^ n

/-- Truncated Laurent series $x^{-\rho} \sum_{n=0}^N c_n x^{-n}$ around $x = \infty$. -/
noncomputable def laurentSeriesAtInfty (ρ : ℂ) (c : ℕ → ℂ) (N : ℕ) (x : ℂ) : ℂ :=
  x ^ (-ρ) * ∑ n ∈ Finset.range (N + 1), c n * x⁻¹ ^ n

private lemma cpow_ofReal_mul {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0) (ρ : ℂ) :
    ((q : ℂ) * x) ^ ρ = (q : ℂ) ^ ρ * x ^ ρ := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hq0 hx),
    Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hx,
    ← Complex.exp_add, ← add_mul, Complex.log_ofReal_mul hq hx, Complex.ofReal_log hq.le]

private lemma cpow_div_ofReal {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0) (ρ : ℂ) :
    (x / (q : ℂ)) ^ ρ = (q : ℂ) ^ (-ρ) * x ^ ρ := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hq
  have hdiv : x / (q : ℂ) = ((q⁻¹ : ℝ) : ℂ) * x := by push_cast; ring
  have hinv_pow : ((q⁻¹ : ℝ) : ℂ) ^ ρ = (q : ℂ) ^ (-ρ) := by
    rw [Complex.ofReal_inv, Complex.cpow_neg, Complex.inv_cpow_eq_ite]
    refine ite_eq_right_iff.mpr fun harg ↦ ?_
    have h0 : ((q : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hq.le
    rw [h0] at harg
    exact absurd harg.symm Real.pi_ne_zero
  rw [hdiv, cpow_ofReal_mul hqinv hx ρ, hinv_pow]

private lemma finset_sum_range_succ_split (c : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    (∑ n ∈ Finset.range (N + 1), c n * z ^ n) =
      c 0 + z * ∑ n ∈ Finset.range N, c (n + 1) * z ^ n := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm _ (c 0)]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc c (n + 1) * z ^ (n + 1) = c (n + 1) * (z ^ n * z) := by rw [pow_succ]
    _ = z * (c (n + 1) * z ^ n) := by ring

/-- Exact $x^\rho$ leading-term decomposition of `qPMA4Op` applied to `frobeniusSeriesAtZero` at
$x = 0$: for $q > 0$ and $x \neq 0$,
$$\mathrm{qPMA4Op}(f)(x) = x^\rho \Bigl(-c_0 t q^{-\rho}
\bigl(a_1 q^{2\rho} + (\theta_1 + \theta_2) q^\rho - \kappa_1 \kappa_2 a_2 a_3\bigr) +
x R_0(x)\Bigr)$$
with a continuous remainder $R_0 : \mathbb{C} \to \mathbb{C}$. -/
theorem qPMA4Op_frobeniusSeriesAtZero_factor
    (a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ : ℂ) {q : ℝ} (hq : 0 < q) (ρ : ℂ) (c : ℕ → ℂ) (N : ℕ) :
    ∃ R₀ : ℂ → ℂ, Continuous R₀ ∧
      ∀ x : ℂ, x ≠ 0 →
        qPMA4Op a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ (q : ℂ) (frobeniusSeriesAtZero ρ c N) x =
          x ^ ρ * (-(c 0 * t * (q : ℂ) ^ (-ρ) *
              (a₁ * (q : ℂ) ^ (2 * ρ) + (θ₁ + θ₂) * (q : ℂ) ^ ρ - κ₁ * κ₂ * a₂ * a₃)) +
            x * R₀ x) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, c (n + 1) * z ^ n
  have hP_cont : Continuous P := by dsimp [P]; continuity
  let R₀ : ℂ → ℂ := fun z ↦
    (q : ℂ) * (q : ℂ) ^ ρ * (c 0 + (q : ℂ) * z * P ((q : ℂ) * z)) -
      a₁ * t * (q : ℂ) ^ (ρ + 1) * P ((q : ℂ) * z) -
      ((q : ℂ) ^ 2 * κ₁ * z + d) * (c 0 + z * P z) -
      (θ₁ + θ₂) * t * P z +
      κ₁ * κ₂ * ((q : ℂ) * z - ((q : ℂ) * a₂ * t + a₃)) * (q : ℂ) ^ (-ρ) *
        (c 0 + (z / (q : ℂ)) * P (z / (q : ℂ))) +
      κ₁ * κ₂ * a₂ * a₃ * t * (q : ℂ) ^ (-ρ - 1) * P (z / (q : ℂ))
  refine ⟨R₀, by dsimp [R₀]; continuity, fun x hx ↦ ?_⟩
  have h1 : frobeniusSeriesAtZero ρ c N ((q : ℂ) * x) =
      (q : ℂ) ^ ρ * x ^ ρ * (c 0 + (q : ℂ) * x * P ((q : ℂ) * x)) := by
    dsimp [frobeniusSeriesAtZero]; rw [cpow_ofReal_mul hq hx ρ, finset_sum_range_succ_split]
  have h2 : frobeniusSeriesAtZero ρ c N x = x ^ ρ * (c 0 + x * P x) := by
    dsimp [frobeniusSeriesAtZero]; rw [finset_sum_range_succ_split]
  have h3 : frobeniusSeriesAtZero ρ c N (x / (q : ℂ)) =
      (q : ℂ) ^ (-ρ) * x ^ ρ * (c 0 + (x / (q : ℂ)) * P (x / (q : ℂ))) := by
    dsimp [frobeniusSeriesAtZero]; rw [cpow_div_ofReal hq hx ρ, finset_sum_range_succ_split]
  have hpow0 : (q : ℂ) ^ (-ρ) * (q : ℂ) ^ ρ = 1 := by
    rw [← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero]
  have hpow1 : (q : ℂ) ^ (2 * ρ) = (q : ℂ) ^ ρ * (q : ℂ) ^ ρ := by
    rw [show (2 : ℂ) * ρ = ρ + ρ by ring, Complex.cpow_add _ _ hq0]
  have hpow2 : (q : ℂ) ^ (ρ + 1) = (q : ℂ) ^ ρ * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq0, Complex.cpow_one]
  have hpow3 : (q : ℂ) ^ (-ρ - 1) = (q : ℂ) ^ (-ρ) * (q : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hq0, Complex.cpow_one, div_eq_mul_inv]
  rw [qPMA4Op_def, h1, h2, h3]
  dsimp only [R₀]
  rw [hpow1, hpow2, hpow3]
  field_simp [hq0]
  linear_combination (x ^ ρ * (q : ℂ) * t * c 0 * (a₁ * (q : ℂ) ^ ρ + (θ₁ + θ₂))) * hpow0

/-- Convergence of the $x^{-\rho}$-normalized `qPMA4Op` residual as $x \to 0$ (`𝓝[≠] 0`) and
equivalence of vanishing of the $x^\rho$ leading coefficient with the quadratic indicial
equation $a_1 q^{2\rho} + (\theta_1 + \theta_2) q^\rho - \kappa_1 \kappa_2 a_2 a_3 = 0$. -/
theorem qPMA4Op_frobeniusZero_leading_eq_zero_iff
    (a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ : ℂ) {q : ℝ} (hq : 0 < q) (ρ : ℂ) (c : ℕ → ℂ) (N : ℕ)
    (hc₀ : c 0 ≠ 0) (ht : t ≠ 0) :
    Tendsto
        (fun x : ℂ ↦
          x ^ (-ρ) * qPMA4Op a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ (q : ℂ) (frobeniusSeriesAtZero ρ c N) x)
        (𝓝[≠] 0)
        (𝓝 (-(c 0 * t * (q : ℂ) ^ (-ρ) *
          (a₁ * (q : ℂ) ^ (2 * ρ) + (θ₁ + θ₂) * (q : ℂ) ^ ρ - κ₁ * κ₂ * a₂ * a₃)))) ∧
      (-(c 0 * t * (q : ℂ) ^ (-ρ) *
          (a₁ * (q : ℂ) ^ (2 * ρ) + (θ₁ + θ₂) * (q : ℂ) ^ ρ - κ₁ * κ₂ * a₂ * a₃)) = 0 ↔
        a₁ * (q : ℂ) ^ (2 * ρ) + (θ₁ + θ₂) * (q : ℂ) ^ ρ - κ₁ * κ₂ * a₂ * a₃ = 0) := by
  obtain ⟨R₀, hR₀_cont, hfac⟩ :=
    qPMA4Op_frobeniusSeriesAtZero_factor a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ hq ρ c N
  let L : ℂ := -(c 0 * t * (q : ℂ) ^ (-ρ) *
    (a₁ * (q : ℂ) ^ (2 * ρ) + (θ₁ + θ₂) * (q : ℂ) ^ ρ - κ₁ * κ₂ * a₂ * a₃))
  refine ⟨?_, ?_⟩
  · have ht0 : Tendsto (fun x : ℂ ↦ L + x * R₀ x) (𝓝[≠] 0) (𝓝 (L + 0 * R₀ 0)) :=
      ((continuous_const.add (continuous_id.mul hR₀_cont)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at ht0
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    rw [hfac x hx0, ← mul_assoc, ← Complex.cpow_add _ _ hx0, neg_add_cancel,
      Complex.cpow_zero, one_mul]
  · have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hqpow : (q : ℂ) ^ (-ρ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
    have hpre : c 0 * t * (q : ℂ) ^ (-ρ) ≠ 0 := mul_ne_zero (mul_ne_zero hc₀ ht) hqpow
    rw [neg_eq_zero, mul_eq_zero, or_iff_right hpre]

/-- Over $\mathbb{C}$, when $a_1 \neq 0$, $\kappa_1 \kappa_2 a_2 a_3 \neq 0$, and the discriminant
$(\theta_1 + \theta_2)^2 + 4 a_1 \kappa_1 \kappa_2 a_2 a_3 \neq 0$, the quadratic indicial
equation $a_1 u^2 + (\theta_1 + \theta_2) u - \kappa_1 \kappa_2 a_2 a_3 = 0$ at $x = 0$ admits
two distinct nonzero roots $u_1 \neq u_2$ factoring the indicial polynomial. -/
theorem exists_two_roots_qPMA4Op_indicialZero
    {a₁ a₂ a₃ θ₁ θ₂ κ₁ κ₂ : ℂ} (ha₁ : a₁ ≠ 0) (hk : κ₁ * κ₂ * a₂ * a₃ ≠ 0)
    (hdisc : (θ₁ + θ₂) ^ 2 + 4 * a₁ * (κ₁ * κ₂ * a₂ * a₃) ≠ 0) :
    ∃ u₁ u₂ : ℂ, u₁ ≠ u₂ ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      a₁ * u₁ ^ 2 + (θ₁ + θ₂) * u₁ - κ₁ * κ₂ * a₂ * a₃ = 0 ∧
      a₁ * u₂ ^ 2 + (θ₁ + θ₂) * u₂ - κ₁ * κ₂ * a₂ * a₃ = 0 ∧
      ∀ u : ℂ, a₁ * u ^ 2 + (θ₁ + θ₂) * u - κ₁ * κ₂ * a₂ * a₃ = a₁ * (u - u₁) * (u - u₂) := by
  obtain ⟨s, hs⟩ := Complex.isSquare ((θ₁ + θ₂) ^ 2 + 4 * a₁ * (κ₁ * κ₂ * a₂ * a₃))
  have hs0 : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact hdisc hs
  let u₁ : ℂ := (-(θ₁ + θ₂) + s) / (2 * a₁)
  let u₂ : ℂ := (-(θ₁ + θ₂) - s) / (2 * a₁)
  have hprod : u₁ * u₂ = -(κ₁ * κ₂ * a₂ * a₃) / a₁ := by
    dsimp [u₁, u₂]; field_simp [ha₁]; linear_combination hs
  have hu₁0 : u₁ ≠ 0 := fun h ↦ hk (by
    have hz : -(κ₁ * κ₂ * a₂ * a₃) / a₁ = 0 := by rw [← hprod, h, zero_mul]
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right ha₁))
  have hu₂0 : u₂ ≠ 0 := fun h ↦ hk (by
    have hz : -(κ₁ * κ₂ * a₂ * a₃) / a₁ = 0 := by rw [← hprod, h, mul_zero]
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right ha₁))
  have hne : u₁ ≠ u₂ := by
    intro heq
    have hdiff : u₁ - u₂ = s / a₁ := by dsimp [u₁, u₂]; field_simp [ha₁]; ring
    rw [heq, sub_self] at hdiff
    exact hs0 ((div_eq_zero_iff.mp hdiff.symm).resolve_right ha₁)
  refine ⟨u₁, u₂, hne, hu₁0, hu₂0, ?_, ?_, fun u ↦ ?_⟩
  · dsimp [u₁]; field_simp [ha₁]; linear_combination -hs
  · dsimp [u₂]; field_simp [ha₁]; linear_combination -hs
  · have hsum : u₁ + u₂ = -(θ₁ + θ₂) / a₁ := by dsimp [u₁, u₂]; field_simp [ha₁]; ring
    calc a₁ * u ^ 2 + (θ₁ + θ₂) * u - κ₁ * κ₂ * a₂ * a₃ =
          a₁ * (u ^ 2 - (u₁ + u₂) * u + u₁ * u₂) := by rw [hsum, hprod]; field_simp [ha₁]; ring
      _ = a₁ * (u - u₁) * (u - u₂) := by ring

/-- Exact $x^{2 - \rho}$ leading-term decomposition of `qPMA4Op` applied to `laurentSeriesAtInfty`
at $x = \infty$: for $q > 0$ and $x \neq 0$,
$$\mathrm{qPMA4Op}(f)(x) = x^{2 - \rho} \bigl(c_0 q \kappa_1 (\kappa_2 q^\rho - q) +
x^{-1} R_\infty(x^{-1})\bigr)$$
with a continuous remainder $R_\infty : \mathbb{C} \to \mathbb{C}$. -/
theorem qPMA4Op_laurentSeriesAtInfty_factor
    (a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ : ℂ) {q : ℝ} (hq : 0 < q) (ρ : ℂ) (c : ℕ → ℂ) (N : ℕ) :
    ∃ Rinf : ℂ → ℂ, Continuous Rinf ∧
      ∀ x : ℂ, x ≠ 0 →
        qPMA4Op a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ (q : ℂ) (laurentSeriesAtInfty ρ c N) x =
          x ^ (2 - ρ) * (c 0 * (q : ℂ) * κ₁ * (κ₂ * (q : ℂ) ^ ρ - (q : ℂ)) +
            x⁻¹ * Rinf x⁻¹) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  let P : ℂ → ℂ := fun u ↦ ∑ n ∈ Finset.range N, c (n + 1) * u ^ n
  have hP_cont : Continuous P := by dsimp [P]; continuity
  let Rinf : ℂ → ℂ := fun u ↦
    ((q : ℂ) - a₁ * t * u) * (q : ℂ) ^ (-ρ) * (c 0 + (u / (q : ℂ)) * P (u / (q : ℂ))) -
      (q : ℂ) ^ 2 * κ₁ * P u -
      (d + (θ₁ + θ₂) * t * u) * (c 0 + u * P u) -
      κ₁ * κ₂ * ((q : ℂ) * a₂ * t + a₃ - a₂ * a₃ * t * u) * (q : ℂ) ^ ρ *
        (c 0 + (q : ℂ) * u * P ((q : ℂ) * u)) +
      κ₁ * κ₂ * (q : ℂ) ^ (ρ + 2) * P ((q : ℂ) * u)
  refine ⟨Rinf, by dsimp [Rinf]; continuity, fun x hx ↦ ?_⟩
  have hinv_mul : ((q : ℂ) * x)⁻¹ = x⁻¹ / (q : ℂ) := by field_simp [hq0, hx]
  have hinv_div : (x / (q : ℂ))⁻¹ = (q : ℂ) * x⁻¹ := by field_simp [hq0, hx]
  have h1 : laurentSeriesAtInfty ρ c N ((q : ℂ) * x) =
      (q : ℂ) ^ (-ρ) * x ^ (-ρ) * (c 0 + (x⁻¹ / (q : ℂ)) * P (x⁻¹ / (q : ℂ))) := by
    dsimp [laurentSeriesAtInfty]
    rw [cpow_ofReal_mul hq hx (-ρ), hinv_mul, finset_sum_range_succ_split]
  have h2 : laurentSeriesAtInfty ρ c N x = x ^ (-ρ) * (c 0 + x⁻¹ * P x⁻¹) := by
    dsimp [laurentSeriesAtInfty]; rw [finset_sum_range_succ_split]
  have h3 : laurentSeriesAtInfty ρ c N (x / (q : ℂ)) =
      (q : ℂ) ^ ρ * x ^ (-ρ) * (c 0 + ((q : ℂ) * x⁻¹) * P ((q : ℂ) * x⁻¹)) := by
    dsimp [laurentSeriesAtInfty]
    rw [cpow_div_ofReal hq hx (-ρ), neg_neg, hinv_div, finset_sum_range_succ_split]
  have hx2 : x ^ (2 - ρ) = x ^ 2 * x ^ (-ρ) := by
    rw [show (2 : ℂ) - ρ = 2 + (-ρ) by ring, Complex.cpow_add _ _ hx, Complex.cpow_two]
  have hpow : (q : ℂ) ^ (ρ + 2) = (q : ℂ) ^ ρ * (q : ℂ) ^ 2 := by
    rw [Complex.cpow_add _ _ hq0, Complex.cpow_two]
  rw [qPMA4Op_def, h1, h2, h3, hx2]
  dsimp only [Rinf]
  rw [hpow]
  field_simp [hx, hq0]
  ring

/-- Asymptotic $x^{\rho - 2}$-normalized limit of `qPMA4Op` at $x = \infty$ (along
`Filter.comap (fun x : ℂ ↦ x⁻¹) (𝓝[≠] 0)`) and equivalence of vanishing of the $x^{2 - \rho}$
leading coefficient with the linear indicial equation $\kappa_2 q^\rho - q = 0$. -/
theorem qPMA4Op_laurentInfty_leading_eq_zero_iff
    (a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ : ℂ) {q : ℝ} (hq : 0 < q) (ρ : ℂ) (c : ℕ → ℂ) (N : ℕ)
    (hc₀ : c 0 ≠ 0) (hκ₁ : κ₁ ≠ 0) :
    Tendsto
        (fun x : ℂ ↦
          x ^ (ρ - 2) * qPMA4Op a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ (q : ℂ) (laurentSeriesAtInfty ρ c N) x)
        (Filter.comap (fun x : ℂ ↦ x⁻¹) (𝓝[≠] 0))
        (𝓝 (c 0 * (q : ℂ) * κ₁ * (κ₂ * (q : ℂ) ^ ρ - (q : ℂ)))) ∧
      (c 0 * (q : ℂ) * κ₁ * (κ₂ * (q : ℂ) ^ ρ - (q : ℂ)) = 0 ↔
        κ₂ * (q : ℂ) ^ ρ - (q : ℂ) = 0) := by
  obtain ⟨Rinf, hRinf_cont, hfac⟩ :=
    qPMA4Op_laurentSeriesAtInfty_factor a₁ a₂ a₃ d t θ₁ θ₂ κ₁ κ₂ hq ρ c N
  let L : ℂ := c 0 * (q : ℂ) * κ₁ * (κ₂ * (q : ℂ) ^ ρ - (q : ℂ))
  let F : Filter ℂ := Filter.comap (fun x : ℂ ↦ x⁻¹) (𝓝[≠] 0)
  refine ⟨?_, ?_⟩
  · have hinv : Tendsto (fun x : ℂ ↦ x⁻¹) F (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have ht0 : Tendsto (fun x : ℂ ↦ L + x⁻¹ * Rinf x⁻¹) F (𝓝 (L + 0 * Rinf 0)) :=
      ((continuous_const.add (continuous_id.mul hRinf_cont)).continuousAt).tendsto.comp hinv
    rw [zero_mul, add_zero] at ht0
    refine ht0.congr' ?_
    have hne_F : ∀ᶠ x : ℂ in F, x ≠ 0 := by
      refine Filter.eventually_comap.mpr ?_
      filter_upwards [self_mem_nhdsWithin] with u hu x hx hx0
      exact hu (Set.mem_singleton_iff.mpr (by rw [← hx, hx0, inv_zero]))
    filter_upwards [hne_F] with x hx0
    rw [hfac x hx0, ← mul_assoc, ← Complex.cpow_add _ _ hx0,
      show ρ - 2 + (2 - ρ) = 0 by ring, Complex.cpow_zero, one_mul]
  · have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hpre : c 0 * (q : ℂ) * κ₁ ≠ 0 := mul_ne_zero (mul_ne_zero hc₀ hq0) hκ₁
    rw [mul_eq_zero, or_iff_right hpre]

/-- Unique root $u = q / \kappa_2$ of the linear indicial equation $\kappa_2 u - q = 0$ at
$x = \infty$ whenever $\kappa_2 \neq 0$. -/
theorem qPMA4Op_indicialInfty_eq_zero_iff_unique
    {κ₂ q u : ℂ} (hκ₂ : κ₂ ≠ 0) :
    κ₂ * u - q = 0 ↔ u = q / κ₂ := by
  constructor
  · intro h
    have heq : κ₂ * u = q := sub_eq_zero.mp h
    field_simp [hκ₂]; rw [mul_comm]; exact heq
  · rintro rfl
    field_simp [hκ₂]; ring

end IndicialEquations

end Papers.arxiv_2505_06857
