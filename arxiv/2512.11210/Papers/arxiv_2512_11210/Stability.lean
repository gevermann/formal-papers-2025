module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11210.Assumptions

import all Papers.arxiv_2512_11210.Assumptions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Dependence, Uniqueness, and Counterexamples for Mild Solutions

This module formalizes Section 5, Theorem 2 of `arXiv:2512.11210v1` (`PM-MFG-v6`)
under standard Lean axioms: sharp repaired continuous dependence estimates in the pseudomeasure norm
under small velocity (Case 1) and small Hamiltonian constants (Case 2), uniqueness for common
initial data, and two Radon-measure counterexamples documenting the source discrepancies in
Theorem 2.

## Main declarations

* `Papers.arxiv_2512_11210.continuous_dependence_of_small_velocity`: Theorem 2, Case 1 (repaired).
* `Papers.arxiv_2512_11210.continuous_dependence_of_small_hamiltonian`: Theorem 2, Case 2
  (repaired).
* `Papers.arxiv_2512_11210.mildSolution_unique_of_small_velocity`,
  `Papers.arxiv_2512_11210.mildSolution_unique_of_small_hamiltonian`: uniqueness for common
  initial data $m_0 \in PM^0(\mathbb{T}^d)$.
* `Papers.arxiv_2512_11210.counterexample_main2_case1_missing_exponent`: Radon-measure
  counterexample showing that $\tilde{p}_{f_1} + p_{g_1} > 0$ cannot be omitted in Case 1.
* `Papers.arxiv_2512_11210.counterexample_main2_payoff_constant`: Radon-measure counterexample
  showing that the Theorem 2 stability factor must incorporate $\sqrt{d}\,\tilde{c}_G \Psi_2(2M)$.

## Source correspondence

* Section `convergenceSection`, Theorem `Main2` (`PM-MFG-v6.tex`, lines 898--979) of
  `arXiv:2512.11210v1`.

## Formalization Notes

In `arXiv:2512.11210v1` (`PM-MFG-v6.tex`, Theorem 2, lines 898--979), two discrepancies arise:
1. In Case 1 (lines 905--908), $p_{f_1} + \tilde{p}_{g_1} > 0$ and $p_{f_2} + \tilde{p}_{g_2} > 0$
   are each printed twice instead of $\tilde{p}_{f_1} + p_{g_1} > 0$ and $\tilde{p}_{f_2} +
   p_{g_2} > 0$ (compare Theorem 1(a), line 562); `counterexample_main2_case1_missing_exponent`
   refutes the unamended Case 1 statement on $d = 1, T = 1, \alpha = 1 / 2$ with Radon-measure data.
2. In lines 938--943, invoking `(LipschitzBoundPayoff)` from Theorem 1 (where $m_0^1 = m_0^2$
   canceled $e^{\Delta T} m_0$) omits $\sqrt{d}\,\tilde{c}_G \Psi_2(2M) \|m_0^1 - m_0^2\|_{PM^0}$
   when $m_0^1 \ne m_0^2$, giving the sharp factor $4(1 + \sqrt{d}\,\tilde{c}_G \Psi_2(2M))$ and
   dependence of $\varepsilon, \delta$ on $\tilde{c}_G, \Psi_2(2M)$;
   `counterexample_main2_payoff_constant` refutes the literal factor $4$ in both Case 1 and Case 2.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 1. Core Difference Estimate for Mild Solutions -/

private lemma three_term_le {a b₁ b₂ c₁ c₂ q₁ q₂ ρ M W : ℝ} (hM : 0 ≤ M)
    (ha : a ≤ W) (hb : b₁ * b₂ * ρ ^ q₁ ≤ W) (hc : c₁ * c₂ * ρ ^ q₂ ≤ W) :
    2 * b₁ * b₂ * ρ ^ q₁ * M + 2 * c₁ * c₂ * ρ ^ q₂ * M + a ≤ (1 + 4 * M) * W := by
  have hbM := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) hM
  have hcM := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) hM
  have e1 : 2 * b₁ * b₂ * ρ ^ q₁ * M = 2 * (b₁ * b₂ * ρ ^ q₁) * M := by ring
  have e2 : 2 * c₁ * c₂ * ρ ^ q₂ * M = 2 * (c₁ * c₂ * ρ ^ q₂) * M := by ring
  have hr : 2 * W * M + 2 * W * M + W = (1 + 4 * M) * W := by ring
  linarith only [ha, hbM, hcM, e1, e2, hr]

private lemma mildSolution_diff_bound (d : ℕ) {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hf₁ : IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁') (hg₁ : IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁')
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG ρ₁ M W : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG) (hM : 0 ≤ M)
    {m₀₁ m₀₂ : PseudomeasureSpace d 0} {v₁ v₂ : VecSpaceTimeWiener d T (α * T)}
    {m₁ m₂ : SpaceTimePseudomeasure d T α}
    (hsol₁ : IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁)
    (hsol₂ : IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀₂ v₂ m₂)
    (hv₁ : ‖v₁‖ ≤ ρ₁) (hv₂ : ‖v₂‖ ≤ ρ₁) (hm₁ : ‖m₁‖ ≤ M) (hm₂ : ‖m₂‖ ≤ M)
    (hb1 : cf₁ * cg₁ * ρ₁ ^ (pf₁ + pg₁) ≤ W) (hb2 : cf₁ * cg₁' * ρ₁ ^ (pf₁ + pg₁') ≤ W)
    (hb3 : cg₁ * cf₁' * ρ₁ ^ (pg₁ + pf₁') ≤ W) (hb4 : cf₂ * cg₂ * ρ₁ ^ (pf₂ + pg₂) ≤ W)
    (hb5 : cf₂ * cg₂' * ρ₁ ^ (pf₂ + pg₂') ≤ W) (hb6 : cg₂ * cf₂' * ρ₁ ^ (pg₂ + pf₂') ≤ W)
    (hW : ((Real.sqrt d * cTildeG * Ψ₂ (2 * M) + 1) * ((2 / (1 - α)) * M * (1 + 2 * M)) +
      (d : ℝ) * (1 + 4 * M)) * W ≤ 3 / 4) :
    ‖v₁ - v₂‖ + ‖m₁ - m₂‖ ≤ 4 * (1 + Real.sqrt d * cTildeG * Ψ₂ (2 * M)) * ‖m₀₁ - m₀₂‖ := by
  have hρ₁ : 0 ≤ ρ₁ := (norm_nonneg v₁).trans hv₁; have h1a : 0 < 1 - α := sub_pos.2 hα1
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, _, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, _, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, _, _, _, _⟩
  rcases payoffAssumption_iff.1 hG with ⟨_, ⟨_, hΨ₂_mono, hΨ₂_nonneg⟩, _, hcTildeG, _, hG_lip⟩
  have hW0 : 0 ≤ W := (mul_nonneg (mul_nonneg hcf₁ hcg₁) (Real.rpow_nonneg hρ₁ _)).trans hb1
  set D : ℝ := ‖v₁ - v₂‖ + ‖m₁ - m₂‖; have hD0 : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set L₁ : ℝ := (d : ℝ) * (1 + 4 * M) * W; set L₂ : ℝ := (2 / (1 - α)) * M * (1 + 2 * M) * W
  set KG : ℝ := Real.sqrt d * cTildeG * Ψ₂ (2 * M)
  have hKG0 : 0 ≤ KG :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hcTildeG) (hΨ₂_nonneg (2 * M) (by positivity))
  set H₁₁ := nonlocalHamiltonian1 hT hα0 f₁ g₁ v₁ m₁
  set H₁₂ := nonlocalHamiltonian1 hT hα0 f₁ g₁ v₂ m₂
  set H₂₁ := nonlocalHamiltonian2 hT hα0 f₂ g₂ v₁ m₁
  set H₂₂ := nonlocalHamiltonian2 hT hα0 f₂ g₂ v₂ m₂
  set J₁ := duhamelPlus hT hα0 hα1 H₂₁ m₁; set J₂ := duhamelPlus hT hα0 hα1 H₂₂ m₂
  have hH₂₁_le : ‖H₂₁‖ ≤ W * M := (norm_nonlocalHamiltonian2_le hT hα0 hf₂ hg₂ v₁ m₁).trans <|
    mul_le_mul ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg v₁) hv₁ (add_nonneg hpf₂ hpg₂))
      (mul_nonneg hcf₂ hcg₂)).trans hb4) hm₁ (norm_nonneg m₁) hW0
  have hJ_p1 : ‖duhamelPlus hT hα0 hα1 H₂₁ (m₁ - m₂)‖ ≤ (1 / (1 - α)) * (W * M) * D :=
    (norm_duhamelPlus_apply_le hT hα0 hα1 H₂₁ (m₁ - m₂)).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left hH₂₁_le (one_div_nonneg.2 h1a.le))
      (le_add_of_nonneg_left (norm_nonneg (v₁ - v₂))) (norm_nonneg _) (by positivity)
  have hH₂_sub := (norm_nonlocalHamiltonian2_sub_le hT hα0 hf₂ hg₂ hv₁ hv₂ hm₁ hm₂).trans
    (mul_le_mul_of_nonneg_right (three_term_le hM hb4 hb5 hb6) hD0)
  have hJ_p2 :
      ‖duhamelPlus hT hα0 hα1 (H₂₁ - H₂₂) m₂‖ ≤ (1 / (1 - α)) * ((1 + 4 * M) * W * D) * M :=
    (norm_duhamelPlus_apply_le hT hα0 hα1 (H₂₁ - H₂₂) m₂).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left hH₂_sub (one_div_nonneg.2 h1a.le))
      hm₂ (norm_nonneg _) (by positivity)
  have hJ_le : ‖J₁ - J₂‖ ≤ L₂ * D := by
    have hd : J₁ - J₂ =
        duhamelPlus hT hα0 hα1 H₂₁ (m₁ - m₂) + duhamelPlus hT hα0 hα1 (H₂₁ - H₂₂) m₂ := by
      dsimp only [J₁, J₂]; rw [map_sub, ContinuousLinearMap.map_sub, sub_apply]; abel
    rw [hd]; exact (norm_add_le _ _).trans ((add_le_add hJ_p1 hJ_p2).trans_eq (by dsimp [L₂]; ring))
  have hm_le : ‖m₁ - m₂‖ ≤ ‖m₀₁ - m₀₂‖ + L₂ * D := by
    have hm₁_eq := ((isMildSolution_def hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁).1 hsol₁).2
    have hm₂_eq := ((isMildSolution_def hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀₂ v₂ m₂).1 hsol₂).2
    rw [mfgMap2_def] at hm₁_eq hm₂_eq
    have hsub : m₁ - m₂ = forwardHeatPM hT hα0 hα1.le (m₀₁ - m₀₂) + (J₁ - J₂) := by
      conv_lhs => rw [hm₁_eq, hm₂_eq]
      rw [map_sub]; abel
    rw [hsub]; exact (norm_add_le _ _).trans
      (add_le_add (norm_forwardHeatPM_le hT hα0 hα1.le (m₀₁ - m₀₂)) hJ_le)
  set Ω₁ := terminalDist hT hα0 hα1 f₂ g₂ m₀₁ v₁ m₁
  set Ω₂ := terminalDist hT hα0 hα1 f₂ g₂ m₀₂ v₂ m₂
  have hΩ_sub : ‖Ω₁ - Ω₂‖ ≤ ‖m₀₁ - m₀₂‖ + L₂ * D := by
    dsimp only [Ω₁, Ω₂]
    rw [hsol₁.terminalDist_eq_sliceTerminal, hsol₂.terminalDist_eq_sliceTerminal,
      ← SpaceTimePseudomeasure.sliceTerminal_sub hT m₁ m₂]
    exact ((m₁ - m₂).norm_sliceTerminal_le hT).trans hm_le
  have hΨ₂_le : Ψ₂ (‖Ω₁‖ + ‖Ω₂‖) ≤ Ψ₂ (2 * M) := by
    have h1 : ‖Ω₁‖ ≤ M := by
      dsimp only [Ω₁]
      rw [hsol₁.terminalDist_eq_sliceTerminal]
      exact (m₁.norm_sliceTerminal_le hT).trans hm₁
    have h2 : ‖Ω₂‖ ≤ M := by
      dsimp only [Ω₂]
      rw [hsol₂.terminalDist_eq_sliceTerminal]
      exact (m₂.norm_sliceTerminal_le hT).trans hm₂
    exact hΨ₂_mono (Set.mem_Ici.2 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (Set.mem_Ici.2 (by positivity)) (by linarith only [h1, h2])
  have hgrad_le : ‖backwardHeatGrad hT (mul_nonneg hα0 hT) (G Ω₁) -
      backwardHeatGrad hT (mul_nonneg hα0 hT) (G Ω₂)‖ ≤ KG * (‖m₀₁ - m₀₂‖ + L₂ * D) := by
    rw [← map_sub]; exact ((norm_backwardHeatGrad_le hT (mul_nonneg hα0 hT) _).trans
      (mul_le_mul_of_nonneg_left ((hG_lip Ω₁ Ω₂).trans
        (mul_le_mul_of_nonneg_left hΨ₂_le (mul_nonneg hcTildeG (norm_nonneg _))))
        (Real.sqrt_nonneg d))).trans
      ((by dsimp only [KG]; ring : _ = KG * ‖Ω₁ - Ω₂‖).le.trans
        (mul_le_mul_of_nonneg_left hΩ_sub hKG0))
  have hIminus_le : ‖duhamelMinus hT hα0 H₁₁ - duhamelMinus hT hα0 H₁₂‖ ≤ L₁ * D := by
    rw [← map_sub]; exact (norm_duhamelMinus_apply_le hT hα0 (H₁₁ - H₁₂)).trans
      ((mul_le_mul_of_nonneg_left ((norm_nonlocalHamiltonian1_sub_le hT hα0 hf₁ hg₁ hv₁ hv₂ hm₁ hm₂
        ).trans (mul_le_mul_of_nonneg_right (three_term_le hM hb1 hb2 hb3) hD0))
        (Nat.cast_nonneg d)).trans_eq (by dsimp only [L₁]; ring))
  have hv_le : ‖v₁ - v₂‖ ≤ KG * (‖m₀₁ - m₀₂‖ + L₂ * D) + L₁ * D := by
    have hv₁_eq := ((isMildSolution_def hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁).1 hsol₁).1
    have hv₂_eq := ((isMildSolution_def hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀₂ v₂ m₂).1 hsol₂).1
    rw [mfgMap1_def] at hv₁_eq hv₂_eq
    have hsub : v₁ - v₂ = (backwardHeatGrad hT (mul_nonneg hα0 hT) (G Ω₁) -
        backwardHeatGrad hT (mul_nonneg hα0 hT) (G Ω₂)) +
        (duhamelMinus hT hα0 H₁₁ - duhamelMinus hT hα0 H₁₂) := by
      conv_lhs => rw [hv₁_eq, hv₂_eq]
      abel
    rw [hsub]; exact (norm_add_le _ _).trans (add_le_add hgrad_le hIminus_le)
  have hD_sum : D ≤ ‖v₁ - v₂‖ + ‖m₁ - m₂‖ := le_rfl
  have hD_bound : D ≤ (1 + KG) * ‖m₀₁ - m₀₂‖ + (KG * L₂ + L₁ + L₂) * D := by
    linarith only [hD_sum, hm_le, hv_le]
  have hL_eq : KG * L₂ + L₁ + L₂ =
      ((KG + 1) * ((2 / (1 - α)) * M * (1 + 2 * M)) + (d : ℝ) * (1 + 4 * M)) * W := by
    dsimp only [L₁, L₂]; ring
  have hD34 := mul_le_mul_of_nonneg_right (hL_eq.le.trans hW) hD0
  linarith only [hD_bound, hD34]

/-! ### 2. Repaired Theorem 2 and Uniqueness Corollaries -/

/-- **Theorem 2, Case 1** (`\label{Main2}`, `arXiv:2512.11210v1`, sharp repaired form): continuous
dependence of mild solutions in $(\mathcal{B}_{\alpha T})^d \times \mathcal{PM}^\alpha$ with respect
to initial data in $PM^0(\mathbb{T}^d)$ under the six symmetric positive-exponent conditions and
small velocity norm $\|v_i\|_{(\mathcal{B}_{\alpha T})^d} \le \varepsilon$. -/
theorem continuous_dependence_of_small_velocity (d : ℕ) {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hp1 : 0 < pf₁ + pg₁) (hp2 : 0 < pf₁ + pg₁') (hp3 : 0 < pf₁' + pg₁)
    (hp4 : 0 < pf₂ + pg₂) (hp5 : 0 < pf₂ + pg₂') (hp6 : 0 < pf₂' + pg₂)
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {M : ℝ} (hM : 0 < M) :
    ∃ ε > 0, ∀ (m₀₁ m₀₂ : PseudomeasureSpace d 0)
      (v₁ v₂ : VecSpaceTimeWiener d T (α * T)) (m₁ m₂ : SpaceTimePseudomeasure d T α),
      IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁ →
      IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀₂ v₂ m₂ →
      ‖m₁‖ ≤ M → ‖m₂‖ ≤ M → ‖v₁‖ ≤ ε → ‖v₂‖ ≤ ε →
      ‖v₁ - v₂‖ + ‖m₁ - m₂‖ ≤
        4 * (1 + Real.sqrt d * cTildeG * Ψ₂ (2 * M)) * ‖m₀₁ - m₀₂‖ := by
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, _, hcf₁', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, _, hcg₁', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, _, hcf₂', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, _, hcg₂', _, _, _⟩
  rcases payoffAssumption_iff.1 hG with ⟨_, ⟨_, _, hΨ₂_nonneg⟩, _, hcTildeG, _, _⟩
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  set pmin : ℝ := min (min (pf₁ + pg₁) (min (pf₁ + pg₁') (pf₁' + pg₁)))
    (min (pf₂ + pg₂) (min (pf₂ + pg₂') (pf₂' + pg₂)))
  have hpmin : 0 < pmin := lt_min (lt_min hp1 (lt_min hp2 hp3)) (lt_min hp4 (lt_min hp5 hp6))
  set KG : ℝ := Real.sqrt d * cTildeG * Ψ₂ (2 * M)
  have hKG0 : 0 ≤ KG :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hcTildeG) (hΨ₂_nonneg (2 * M) (by positivity))
  set K₀ : ℝ := (KG + 1) * ((2 / (1 - α)) * M * (1 + 2 * M)) + (d : ℝ) * (1 + 4 * M)
  have hK₀0 : 0 ≤ K₀ := by positivity
  set s1 := cf₁ * cg₁; set s2 := cf₁ * cg₁'; set s3 := cg₁ * cf₁'
  set s4 := cf₂ * cg₂; set s5 := cf₂ * cg₂'; set s6 := cg₂ * cf₂'
  set Csum : ℝ := s1 + s2 + s3 + s4 + s5 + s6
  have hs1 : 0 ≤ s1 := mul_nonneg hcf₁ hcg₁; have hs2 : 0 ≤ s2 := mul_nonneg hcf₁ hcg₁'
  have hs3 : 0 ≤ s3 := mul_nonneg hcg₁ hcf₁'; have hs4 : 0 ≤ s4 := mul_nonneg hcf₂ hcg₂
  have hs5 : 0 ≤ s5 := mul_nonneg hcf₂ hcg₂'; have hs6 : 0 ≤ s6 := mul_nonneg hcg₂ hcf₂'
  have hCsum0 : 0 ≤ Csum := by positivity
  set B : ℝ := K₀ * Csum + 1; have hB1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set ε : ℝ := (3 / (4 * B)) ^ (1 / pmin)
  have hbase_pos : 0 < 3 / (4 * B) := div_pos (by norm_num) (by positivity)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hbase_pos (1 / pmin)
  have hε_le_one : ε ≤ 1 := (Real.rpow_le_rpow hbase_pos.le
    ((div_le_one (by positivity)).2 (by linarith only [hB1]))
    (one_div_nonneg.2 hpmin.le)).trans_eq (Real.one_rpow _)
  have hε_rpow : ε ^ pmin = 3 / (4 * B) := by
    dsimp only [ε]; rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hpmin.ne', Real.rpow_one]
  refine ⟨ε, hε_pos, fun m₀₁ m₀₂ v₁ v₂ m₁ m₂ hsol₁ hsol₂ hm₁ hm₂ hv₁ hv₂ ↦ ?_⟩
  have hC_def : Csum = s1 + s2 + s3 + s4 + s5 + s6 := rfl
  have hrpow {c q : ℝ} (hc : c ≤ Csum) (hq : pmin ≤ q) : c * ε ^ q ≤ Csum * ε ^ pmin :=
    mul_le_mul hc (Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le_one hq)
      (Real.rpow_nonneg hε_pos.le _) hCsum0
  have hq3 : pmin ≤ pg₁ + pf₁' := by
    rw [add_comm]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq6 : pmin ≤ pg₂ + pf₂' := by
    rw [add_comm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine mildSolution_diff_bound d hT.le hα0 hα1 hf₁ hg₁ hf₂ hg₂ (W := Csum * ε ^ pmin) hG hM.le
    hsol₁ hsol₂ hv₁ hv₂ hm₁ hm₂
    (hrpow (by linarith only [hC_def, hs2, hs3, hs4, hs5, hs6])
      ((min_le_left _ _).trans (min_le_left _ _)))
    (hrpow (by linarith only [hC_def, hs1, hs3, hs4, hs5, hs6])
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hrpow (by linarith only [hC_def, hs1, hs2, hs4, hs5, hs6]) hq3)
    (hrpow (by linarith only [hC_def, hs1, hs2, hs3, hs5, hs6])
      ((min_le_right _ _).trans (min_le_left _ _)))
    (hrpow (by linarith only [hC_def, hs1, hs2, hs3, hs4, hs6])
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hrpow (by linarith only [hC_def, hs1, hs2, hs3, hs4, hs5]) hq6) ?_
  have hε0 : 0 ≤ ε ^ pmin := Real.rpow_nonneg hε_pos.le pmin
  have hB_eq : B * ε ^ pmin = 3 / 4 := by rw [hε_rpow]; field_simp [hB_pos.ne']
  have hB_exp : B * ε ^ pmin = K₀ * (Csum * ε ^ pmin) + ε ^ pmin := by dsimp only [B]; ring
  linarith only [hε0, hB_eq, hB_exp]

/-- **Theorem 2, Case 2** (`\label{Main2}`, `arXiv:2512.11210v1`, sharp repaired form): continuous
dependence of mild solutions bounded by $M$ under smallness of the Hamiltonian constants
$c_{f_1} c_{g_1} + \tilde{c}_{f_1} c_{g_1} + c_{f_1} \tilde{c}_{g_1} +
c_{f_2} c_{g_2} + \tilde{c}_{f_2} c_{g_2} + c_{f_2} \tilde{c}_{g_2} < \delta$. -/
theorem continuous_dependence_of_small_hamiltonian (d : ℕ) {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {pf₁ pf₁' pg₁ pg₁' pf₂ pf₂' pg₂ pg₂' : ℝ}
    (hpf₁ : 0 ≤ pf₁) (hpf₁' : 0 ≤ pf₁') (hpg₁ : 0 ≤ pg₁) (hpg₁' : 0 ≤ pg₁')
    (hpf₂ : 0 ≤ pf₂) (hpf₂' : 0 ≤ pf₂') (hpg₂ : 0 ≤ pg₂) (hpg₂' : 0 ≤ pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {M : ℝ} (hM : 0 < M) :
    ∃ δ > 0, ∀ (f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
      (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
      (cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' : ℝ),
      HamiltonianAssumptionAt f₁ f₂ g₁ g₂
        cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' →
      cf₁ * cg₁ + cf₁' * cg₁ + cf₁ * cg₁' + cf₂ * cg₂ + cf₂' * cg₂ + cf₂ * cg₂' < δ →
      ∀ (m₀₁ m₀₂ : PseudomeasureSpace d 0)
        (v₁ v₂ : VecSpaceTimeWiener d T (α * T)) (m₁ m₂ : SpaceTimePseudomeasure d T α),
        IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁ →
        IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀₂ v₂ m₂ →
        ‖v₁‖ ≤ M → ‖v₂‖ ≤ M → ‖m₁‖ ≤ M → ‖m₂‖ ≤ M →
        ‖v₁ - v₂‖ + ‖m₁ - m₂‖ ≤
          4 * (1 + Real.sqrt d * cTildeG * Ψ₂ (2 * M)) * ‖m₀₁ - m₀₂‖ := by
  rcases payoffAssumption_iff.1 hG with ⟨_, ⟨_, _, hΨ₂_nonneg⟩, _, hcTildeG, _, _⟩
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  set P : ℝ := pf₁ + pf₁' + pg₁ + pg₁' + pf₂ + pf₂' + pg₂ + pg₂'; set MP : ℝ := (1 + M) ^ P
  have hMP_pos : 0 < MP := Real.rpow_pos_of_pos (by linarith only [hM]) P
  set KG : ℝ := Real.sqrt d * cTildeG * Ψ₂ (2 * M)
  have hKG0 : 0 ≤ KG :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hcTildeG) (hΨ₂_nonneg (2 * M) (by positivity))
  set K₀ : ℝ := (KG + 1) * ((2 / (1 - α)) * M * (1 + 2 * M)) + (d : ℝ) * (1 + 4 * M)
  have hK₀0 : 0 ≤ K₀ := by positivity
  set B : ℝ := (K₀ + 1) * MP; have hB_pos : 0 < B := by positivity
  refine ⟨3 / (4 * B), div_pos (by norm_num) (by positivity),
    fun f₁ f₂ g₁ g₂ cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' hH hδ m₀₁ m₀₂ v₁ v₂ m₁ m₂
      hsol₁ hsol₂ hv₁ hv₂ hm₁ hm₂ ↦ ?_⟩
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, _, hcf₁', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, _, hcg₁', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, _, hcf₂', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, _, hcg₂', _, _, _⟩
  set s1 := cf₁ * cg₁; set s2 := cf₁' * cg₁; set s3 := cf₁ * cg₁'
  set s4 := cf₂ * cg₂; set s5 := cf₂' * cg₂; set s6 := cf₂ * cg₂'
  set S : ℝ := s1 + s2 + s3 + s4 + s5 + s6
  have hs1 : 0 ≤ s1 := mul_nonneg hcf₁ hcg₁; have hs2 : 0 ≤ s2 := mul_nonneg hcf₁' hcg₁
  have hs3 : 0 ≤ s3 := mul_nonneg hcf₁ hcg₁'; have hs4 : 0 ≤ s4 := mul_nonneg hcf₂ hcg₂
  have hs5 : 0 ≤ s5 := mul_nonneg hcf₂' hcg₂; have hs6 : 0 ≤ s6 := mul_nonneg hcf₂ hcg₂'
  have hS0 : 0 ≤ S := by positivity
  have hP_def : P = pf₁ + pf₁' + pg₁ + pg₁' + pf₂ + pf₂' + pg₂ + pg₂' := rfl
  have hS_def : S = s1 + s2 + s3 + s4 + s5 + s6 := rfl
  have hterm {c q : ℝ} (hc : c ≤ S) (hq0 : 0 ≤ q) (hqP : q ≤ P) : c * M ^ q ≤ MP * S :=
    (mul_le_mul hc ((Real.rpow_le_rpow hM.le (by linarith only [hM]) hq0).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hM]) hqP))
      (Real.rpow_nonneg hM.le _) hS0).trans_eq (mul_comm _ _)
  refine mildSolution_diff_bound d hT.le hα0 hα1 hf₁ hg₁ hf₂ hg₂ (W := MP * S) hG hM.le
    hsol₁ hsol₂ hv₁ hv₂ hm₁ hm₂
    (hterm (by linarith only [hS_def, hs2, hs3, hs4, hs5, hs6]) (add_nonneg hpf₁ hpg₁)
      (by linarith only [hP_def, hpf₁', hpg₁', hpf₂, hpf₂', hpg₂, hpg₂']))
    (hterm (by linarith only [hS_def, hs1, hs2, hs4, hs5, hs6]) (add_nonneg hpf₁ hpg₁')
      (by linarith only [hP_def, hpf₁', hpg₁, hpf₂, hpf₂', hpg₂, hpg₂']))
    (mul_comm cg₁ cf₁' ▸ hterm (by linarith only [hS_def, hs1, hs3, hs4, hs5, hs6])
      (add_nonneg hpg₁ hpf₁') (by linarith only [hP_def, hpf₁, hpg₁', hpf₂, hpf₂', hpg₂, hpg₂']))
    (hterm (by linarith only [hS_def, hs1, hs2, hs3, hs5, hs6]) (add_nonneg hpf₂ hpg₂)
      (by linarith only [hP_def, hpf₁, hpf₁', hpg₁, hpg₁', hpf₂', hpg₂']))
    (hterm (by linarith only [hS_def, hs1, hs2, hs3, hs4, hs5]) (add_nonneg hpf₂ hpg₂')
      (by linarith only [hP_def, hpf₁, hpf₁', hpg₁, hpg₁', hpf₂', hpg₂]))
    (mul_comm cg₂ cf₂' ▸ hterm (by linarith only [hS_def, hs1, hs2, hs3, hs4, hs6])
      (add_nonneg hpg₂ hpf₂') (by linarith only [hP_def, hpf₁, hpf₁', hpg₁, hpg₁', hpf₂, hpg₂'])) ?_
  have hW0 : 0 ≤ MP * S := mul_nonneg hMP_pos.le hS0
  have hBS : B * S ≤ 3 / 4 :=
    ((mul_lt_mul_of_pos_left hδ hB_pos).trans_eq (by field_simp [hB_pos.ne'])).le
  have hB_exp : B * S = K₀ * (MP * S) + MP * S := by dsimp only [B]; ring
  linarith only [hW0, hBS, hB_exp]

private lemma eq_of_norm_sub_add_le_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {v₁ v₂ : E} {m₁ m₂ : F} (hle : ‖v₁ - v₂‖ + ‖m₁ - m₂‖ ≤ 0) :
    v₁ = v₂ ∧ m₁ = m₂ := by
  have hnv := norm_nonneg (v₁ - v₂); have hnm := norm_nonneg (m₁ - m₂)
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith only [hle, hnm]) hnv)),
    sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith only [hle, hnv]) hnm))⟩

/-- Uniqueness corollary of Theorem 2, Case 1: for common initial data $m_0 \in PM^0(\mathbb{T}^d)$,
any two mild solutions with $\|m_i\|_{\mathcal{PM}^\alpha} \le M$ and sufficiently small velocity
norm coincide. -/
theorem mildSolution_unique_of_small_velocity (d : ℕ) {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hp1 : 0 < pf₁ + pg₁) (hp2 : 0 < pf₁ + pg₁') (hp3 : 0 < pf₁' + pg₁)
    (hp4 : 0 < pf₂ + pg₂) (hp5 : 0 < pf₂ + pg₂') (hp6 : 0 < pf₂' + pg₂)
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {M : ℝ} (hM : 0 < M) :
    ∃ ε > 0, ∀ (m₀ : PseudomeasureSpace d 0)
      (v₁ v₂ : VecSpaceTimeWiener d T (α * T)) (m₁ m₂ : SpaceTimePseudomeasure d T α),
      IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₁ m₁ →
      IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₂ m₂ →
      ‖m₁‖ ≤ M → ‖m₂‖ ≤ M → ‖v₁‖ ≤ ε → ‖v₂‖ ≤ ε → v₁ = v₂ ∧ m₁ = m₂ := by
  obtain ⟨ε, hε, hcd⟩ := continuous_dependence_of_small_velocity d hT hα0 hα1 hH
    hp1 hp2 hp3 hp4 hp5 hp6 hG hM
  refine ⟨ε, hε, fun m₀ v₁ v₂ m₁ m₂ hsol₁ hsol₂ hm₁ hm₂ hv₁ hv₂ ↦ ?_⟩
  have hle := hcd m₀ m₀ v₁ v₂ m₁ m₂ hsol₁ hsol₂ hm₁ hm₂ hv₁ hv₂
  rw [sub_self, norm_zero, mul_zero] at hle; exact eq_of_norm_sub_add_le_zero hle

/-- Uniqueness corollary of Theorem 2, Case 2: under small Hamiltonian constants, any two mild
solutions for common initial data $m_0 \in PM^0(\mathbb{T}^d)$ bounded by $M$ coincide. -/
theorem mildSolution_unique_of_small_hamiltonian (d : ℕ) {T α : ℝ} (hT : 0 < T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {pf₁ pf₁' pg₁ pg₁' pf₂ pf₂' pg₂ pg₂' : ℝ}
    (hpf₁ : 0 ≤ pf₁) (hpf₁' : 0 ≤ pf₁') (hpg₁ : 0 ≤ pg₁) (hpg₁' : 0 ≤ pg₁')
    (hpf₂ : 0 ≤ pf₂) (hpf₂' : 0 ≤ pf₂') (hpg₂ : 0 ≤ pg₂) (hpg₂' : 0 ≤ pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {M : ℝ} (hM : 0 < M) :
    ∃ δ > 0, ∀ (f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
      (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
      (cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' : ℝ),
      HamiltonianAssumptionAt f₁ f₂ g₁ g₂
        cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' →
      cf₁ * cg₁ + cf₁' * cg₁ + cf₁ * cg₁' + cf₂ * cg₂ + cf₂' * cg₂ + cf₂ * cg₂' < δ →
      ∀ (m₀ : PseudomeasureSpace d 0)
        (v₁ v₂ : VecSpaceTimeWiener d T (α * T)) (m₁ m₂ : SpaceTimePseudomeasure d T α),
        IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₁ m₁ →
        IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v₂ m₂ →
        ‖v₁‖ ≤ M → ‖v₂‖ ≤ M → ‖m₁‖ ≤ M → ‖m₂‖ ≤ M → v₁ = v₂ ∧ m₁ = m₂ := by
  obtain ⟨δ, hδ, hcd⟩ := continuous_dependence_of_small_hamiltonian d hT hα0 hα1
    hpf₁ hpf₁' hpg₁ hpg₁' hpf₂ hpf₂' hpg₂ hpg₂' hG hM
  refine ⟨δ, hδ, fun f₁ f₂ g₁ g₂ cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' hH hlt
    m₀ v₁ v₂ m₁ m₂ hsol₁ hsol₂ hv₁ hv₂ hm₁ hm₂ ↦ ?_⟩
  have hle := hcd f₁ f₂ g₁ g₂ cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' hH hlt
    m₀ m₀ v₁ v₂ m₁ m₂ hsol₁ hsol₂ hv₁ hv₂ hm₁ hm₂
  rw [sub_self, norm_zero, mul_zero] at hle; exact eq_of_norm_sub_add_le_zero hle

/-! ### 3. One-Dimensional Harmonic Modes and Genuine-Carrier Counterexamples -/

private abbrev β₀ : ℝ := (1 / 2 : ℝ) * 1
private lemma β₀_nonneg : 0 ≤ β₀ := by positivity
private def mode1 (n : ℤ) : Fin 1 → ℤ := fun _ ↦ n
private lemma eq_mode1 (k : Fin 1 → ℤ) : k = mode1 (k 0) := by
  ext i; rw [Subsingleton.elim i 0]; rfl
private lemma mode1_one_ne_zero : mode1 1 ≠ 0 := fun h ↦ by
  have h0 := congr_fun h 0; norm_num [mode1] at h0
private lemma mode1_one_ne_neg_one : mode1 1 ≠ mode1 (-1) := fun h ↦ by
  have h0 := congr_fun h 0; norm_num [mode1] at h0
private lemma freqNorm_mode1_sq (n : ℤ) : freqNorm (mode1 n) ^ 2 = (n : ℝ) ^ 2 := by
  rw [freqNorm_sq]; simp [mode1]
private lemma freqNorm_of_coord_unit {k : Fin 1 → ℤ} (hk : k 0 = 1 ∨ k 0 = -1) :
    freqNorm k = 1 := by
  refine (sq_eq_sq₀ (freqNorm_nonneg k) zero_le_one).1 ?_
  rw [eq_mode1 k, freqNorm_mode1_sq]; rcases hk with h1 | h1 <;> rw [h1] <;> norm_num
private lemma tsum_pair_mode1 {g : (Fin 1 → ℤ) → ℝ}
    (h0 : ∀ k : Fin 1 → ℤ, k ≠ mode1 1 → k ≠ mode1 (-1) → g k = 0) :
    (∑' k : Fin 1 → ℤ, g k) = g (mode1 1) + g (mode1 (-1)) := by
  rw [tsum_eq_sum (s := {mode1 1, mode1 (-1)}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h0 k hk.1 hk.2, Finset.sum_pair mode1_one_ne_neg_one]
private lemma summable_pair_mode1 {g : (Fin 1 → ℤ) → ℝ}
    (h0 : ∀ k : Fin 1 → ℤ, k ≠ mode1 1 → k ≠ mode1 (-1) → g k = 0) : Summable g :=
  summable_of_ne_finset_zero (s := {mode1 1, mode1 (-1)}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact h0 k hk.1 hk.2

private def cosCoeff (k : Fin 1 → ℤ) : ℂ := if k 0 = 1 ∨ k 0 = -1 then (1 / 2 : ℂ) else 0
private def sinCoeff (k : Fin 1 → ℤ) : ℂ :=
  if k 0 = 1 then -Complex.I / 2 else if k 0 = -1 then Complex.I / 2 else 0
private lemma cosCoeff_neg (k : Fin 1 → ℤ) : cosCoeff (-k) = conj (cosCoeff k) := by
  dsimp only [cosCoeff]; rw [Pi.neg_apply]
  rcases eq_or_ne (k 0) 1 with h1 | h1; · simp [h1, map_ofNat]
  rcases eq_or_ne (k 0) (-1) with h2 | h2; · simp [h2, map_ofNat]
  have hn1 : -k 0 ≠ 1 := by omega
  have hn2 : -k 0 ≠ -1 := by omega
  simp [h1, h2, hn1, hn2]
private lemma sinCoeff_neg (k : Fin 1 → ℤ) : sinCoeff (-k) = conj (sinCoeff k) := by
  dsimp only [sinCoeff]; rw [Pi.neg_apply]
  rcases eq_or_ne (k 0) 1 with h1 | h1; · simp [h1, map_ofNat]
  rcases eq_or_ne (k 0) (-1) with h2 | h2; · simp [h2, map_ofNat]
  have hn1 : -k 0 ≠ 1 := by omega
  have hn2 : -k 0 ≠ -1 := by omega
  simp [h1, h2, hn1, hn2]
private lemma coord_ne_unit {k : Fin 1 → ℤ} (h1 : k ≠ mode1 1) (h2 : k ≠ mode1 (-1)) :
    k 0 ≠ 1 ∧ k 0 ≠ -1 :=
  ⟨fun h ↦ h1 ((eq_mode1 k).trans (by rw [h])), fun h ↦ h2 ((eq_mode1 k).trans (by rw [h]))⟩
private lemma cosCoeff_eq_zero_of_ne {k : Fin 1 → ℤ} (h1 : k ≠ mode1 1) (h2 : k ≠ mode1 (-1)) :
    cosCoeff k = 0 := by obtain ⟨c1, c2⟩ := coord_ne_unit h1 h2; simp [cosCoeff, c1, c2]
private lemma sinCoeff_eq_zero_of_ne {k : Fin 1 → ℤ} (h1 : k ≠ mode1 1) (h2 : k ≠ mode1 (-1)) :
    sinCoeff k = 0 := by obtain ⟨c1, c2⟩ := coord_ne_unit h1 h2; simp [sinCoeff, c1, c2]

private def constPairST (c : (Fin 1 → ℤ) → ℂ) (hneg : ∀ k, c (-k) = conj (c k))
    (h0 : ∀ k, k ≠ mode1 1 → k ≠ mode1 (-1) → c k = 0) : SpaceTimeWiener 1 1 β₀ :=
  SpaceTimeWiener.ofFourierCoeff β₀_nonneg (fun k ↦ ContinuousMap.const _ (c k))
    (fun k _ ↦ by simp only [ContinuousMap.const_apply, hneg k])
    (summable_pair_mode1 fun k h1 h2 ↦ by
      rw [h0 k h1 h2, ContinuousMap.const_zero, norm_zero, mul_zero])
private lemma spaceTimeFourierCoeff_constPairST (c : (Fin 1 → ℤ) → ℂ)
    (hneg : ∀ k, c (-k) = conj (c k)) (h0 : ∀ k, k ≠ mode1 1 → k ≠ mode1 (-1) → c k = 0)
    (k : Fin 1 → ℤ) : spaceTimeFourierCoeff (constPairST c hneg h0).toContinuousMap k =
      ContinuousMap.const _ (c k) :=
  SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff β₀_nonneg _ _ _ k
private lemma norm_constPairST (c : (Fin 1 → ℤ) → ℂ) (hneg : ∀ k, c (-k) = conj (c k))
    (h0 : ∀ k, k ≠ mode1 1 → k ≠ mode1 (-1) → c k = 0)
    (h1 : ‖c (mode1 1)‖ = 1 / 2) (h2 : ‖c (mode1 (-1))‖ = 1 / 2) :
    ‖constPairST c hneg h0‖ = Real.exp β₀ := by
  have hnc (z : ℂ) : ‖ContinuousMap.const (Set.Icc (0 : ℝ) 1) z‖ = ‖z‖ :=
    le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ ↦ le_rfl)
      ((ContinuousMap.const _ z).norm_coe_le_norm ⟨0, by norm_num⟩)
  rw [SpaceTimeWiener.norm_def, tsum_pair_mode1 fun k hk1 hk2 ↦ by
    rw [spaceTimeFourierCoeff_constPairST, h0 k hk1 hk2, hnc, norm_zero, mul_zero],
    spaceTimeFourierCoeff_constPairST, spaceTimeFourierCoeff_constPairST, hnc, hnc, h1, h2,
    freqNorm_of_coord_unit (Or.inl rfl), freqNorm_of_coord_unit (Or.inr rfl), mul_one]; ring

private def cosST : SpaceTimeWiener 1 1 β₀ :=
  constPairST cosCoeff cosCoeff_neg fun _ ↦ cosCoeff_eq_zero_of_ne
private def sinST : SpaceTimeWiener 1 1 β₀ :=
  constPairST sinCoeff sinCoeff_neg fun _ ↦ sinCoeff_eq_zero_of_ne
private lemma spaceTimeFourierCoeff_cosST (k : Fin 1 → ℤ) (t : Set.Icc (0 : ℝ) 1) :
    spaceTimeFourierCoeff cosST.toContinuousMap k t = cosCoeff k := by
  dsimp only [cosST]; rw [spaceTimeFourierCoeff_constPairST]; rfl
private lemma spaceTimeFourierCoeff_sinST (k : Fin 1 → ℤ) (t : Set.Icc (0 : ℝ) 1) :
    spaceTimeFourierCoeff sinST.toContinuousMap k t = sinCoeff k := by
  dsimp only [sinST]; rw [spaceTimeFourierCoeff_constPairST]; rfl
private lemma norm_cosST : ‖cosST‖ = Real.exp β₀ :=
  norm_constPairST cosCoeff cosCoeff_neg (fun _ ↦ cosCoeff_eq_zero_of_ne)
    (by simp [cosCoeff, mode1]) (by simp [cosCoeff, mode1])
private lemma norm_sinST : ‖sinST‖ = Real.exp β₀ :=
  norm_constPairST sinCoeff sinCoeff_neg (fun _ ↦ sinCoeff_eq_zero_of_ne)
    (by simp [sinCoeff, mode1]) (by simp [sinCoeff, mode1])

private def cosCts : C(Torus 1, ℝ) := (cosST.slice ⟨0, by norm_num⟩).toContinuousMap
private lemma torusFourierCoeff_cosCts (k : Fin 1 → ℤ) : torusFourierCoeff cosCts k = cosCoeff k :=
  (SpaceTimeWiener.torusFourierCoeff_slice cosST ⟨0, by norm_num⟩ k).trans
    (spaceTimeFourierCoeff_cosST k _)
private def cosC1 : WienerC1Space 1 β₀ :=
  ⟨cosCts, summable_pair_mode1 fun k h1 h2 ↦ by
    rw [torusFourierCoeff_cosCts, cosCoeff_eq_zero_of_ne h1 h2, norm_zero, mul_zero]⟩
private lemma torusFourierCoeff_cosC1 (k : Fin 1 → ℤ) : torusFourierCoeff cosC1 k = cosCoeff k :=
  torusFourierCoeff_cosCts k
private lemma norm_cosC1 : ‖cosC1‖ = 2 * Real.exp β₀ := by
  rw [WienerC1Space.norm_def, tsum_pair_mode1 fun k h1 h2 ↦ by
    rw [torusFourierCoeff_cosC1, cosCoeff_eq_zero_of_ne h1 h2, norm_zero, mul_zero],
    freqNorm_of_coord_unit (Or.inl rfl), freqNorm_of_coord_unit (Or.inr rfl),
    torusFourierCoeff_cosC1, torusFourierCoeff_cosC1]
  simp only [cosCoeff, mode1, true_or, or_true, ↓reduceIte]; norm_num; ring
private lemma norm_spatialPartial_cosC1 : ‖spatialPartial β₀_nonneg 0 cosC1‖ = Real.exp β₀ := by
  rw [WienerSpace.norm_def, tsum_pair_mode1 fun k h1 h2 ↦ by
    rw [torusFourierCoeff_spatialPartial, torusFourierCoeff_cosC1, cosCoeff_eq_zero_of_ne h1 h2,
      mul_zero, norm_zero, mul_zero], freqNorm_of_coord_unit (Or.inl rfl),
    freqNorm_of_coord_unit (Or.inr rfl), torusFourierCoeff_spatialPartial,
    torusFourierCoeff_spatialPartial, torusFourierCoeff_cosC1, torusFourierCoeff_cosC1]
  simp only [cosCoeff, mode1, true_or, or_true, ↓reduceIte, norm_mul, Complex.norm_I]
  norm_num; ring

private lemma norm_fourierCoeff_coord0_le (v : VecSpaceTimeWiener 1 1 β₀) (k : Fin 1 → ℤ)
    (t : Set.Icc (0 : ℝ) 1) : ‖spaceTimeFourierCoeff (v 0).toContinuousMap k t‖ ≤ ‖v‖ := by
  have hexp1 := Real.one_le_exp (mul_nonneg β₀_nonneg (freqNorm_nonneg k))
  have h2 : ‖spaceTimeFourierCoeff (v 0).toContinuousMap k‖ ≤
      Real.exp (β₀ * freqNorm k) * ‖spaceTimeFourierCoeff (v 0).toContinuousMap k‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
  exact ((spaceTimeFourierCoeff (v 0).toContinuousMap k).norm_coe_le_norm t).trans
    ((h2.trans (SpaceTimeWiener.exp_mul_norm_fourierCoeff_le_norm (v 0) k)).trans
      (VecSpaceTimeWiener.norm_apply_le v 0))

private def linearModePayoff (K : ℝ) (m : PseudomeasureSpace 1 β₀) : WienerC1Space 1 β₀ :=
  (K * (m.coeff (mode1 1)).re) • cosC1
private lemma payoffAssumption_linearModePayoff {K : ℝ} (hK : 0 < K) :
    PayoffAssumption (linearModePayoff K) (fun _ ↦ 1) (fun _ ↦ 1) (2 * K) (2 * K) := by
  have hmod : IsPayoffModulus (fun _ ↦ (1 : ℝ)) :=
    ⟨continuousOn_const, monotoneOn_const, fun _ _ ↦ zero_le_one⟩
  have hbound (m : PseudomeasureSpace 1 β₀) : ‖linearModePayoff K m‖ ≤ 2 * K * ‖m‖ := by
    dsimp only [linearModePayoff]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hK, norm_cosC1]
    have h1 := m.exp_mul_norm_coeff_le_norm (mode1 1)
    rw [freqNorm_of_coord_unit (Or.inl rfl), mul_one] at h1
    exact ((by ring : K * |(m.coeff (mode1 1)).re| * (2 * Real.exp β₀) =
      2 * K * (Real.exp β₀ * |(m.coeff (mode1 1)).re|)).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
        (Real.exp_nonneg _)) (by positivity))).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  refine ⟨hmod, hmod, by positivity, by positivity,
    fun m ↦ (hbound m).trans_eq (by ring), fun m₁ m₂ ↦ ?_⟩
  have hsub : linearModePayoff K m₁ - linearModePayoff K m₂ = linearModePayoff K (m₁ - m₂) := by
    dsimp only [linearModePayoff]
    rw [PseudomeasureSpace.sub_coeff, Complex.sub_re, mul_sub, sub_smul]
  rw [hsub]; exact (hbound (m₁ - m₂)).trans_eq (by ring)

private def baseRadon : BoundedRadonMeasure 1 := BoundedRadonMeasure.ofContinuousDensity 1 1
private def pertRadon (ξ : ℝ) : BoundedRadonMeasure 1 :=
  BoundedRadonMeasure.ofContinuousDensity 1 (1 + ξ • cosCts)
private lemma torusFourierCoeff_one_cts (k : Fin 1 → ℤ) :
    torusFourierCoeff (1 : C(Torus 1, ℝ)) k = (Pi.single 0 1 : (Fin 1 → ℤ) → ℂ) k := by
  have h1 : (⇑(1 : C(Torus 1, ℝ)) : Torus 1 → ℝ) = ((1 : WienerSpace 1 0) : Torus 1 → ℝ) := by
    ext x; simp
  rw [h1, WienerSpace.torusFourierCoeff_one (β := 0) k]
private lemma coeff_basePM (k : Fin 1 → ℤ) :
    (BoundedRadonMeasure.toPseudomeasure 1 baseRadon).coeff k =
      (Pi.single 0 1 : (Fin 1 → ℤ) → ℂ) k := by
  rw [BoundedRadonMeasure.toPseudomeasure_coeff, baseRadon,
    BoundedRadonMeasure.fourierCoeff_ofContinuousDensity, torusFourierCoeff_one_cts]
private lemma coeff_pertPM (ξ : ℝ) (k : Fin 1 → ℤ) :
    (BoundedRadonMeasure.toPseudomeasure 1 (pertRadon ξ)).coeff k =
      (Pi.single 0 1 : (Fin 1 → ℤ) → ℂ) k + (ξ : ℂ) * cosCoeff k := by
  rw [BoundedRadonMeasure.toPseudomeasure_coeff, pertRadon,
    BoundedRadonMeasure.fourierCoeff_ofContinuousDensity, ContinuousMap.coe_add,
    torusFourierCoeff_add
      ((1 : C(Torus 1, ℝ)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((ξ • cosCts).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k,
    torusFourierCoeff_one_cts k, ContinuousMap.coe_smul, torusFourierCoeff_smul,
    torusFourierCoeff_cosCts]
private lemma norm_basePM_le : ‖BoundedRadonMeasure.toPseudomeasure 1 baseRadon‖ ≤ 1 :=
  PseudomeasureSpace.norm_le_iff.2 fun k ↦ by
    rw [zero_mul, Real.exp_zero, one_mul, coeff_basePM]
    rcases eq_or_ne k 0 with rfl | hk; · simp
    rw [Pi.single_eq_of_ne hk, norm_zero]; exact zero_le_one
private lemma norm_pertPM_sub_basePM_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖BoundedRadonMeasure.toPseudomeasure 1 (pertRadon ξ) -
        BoundedRadonMeasure.toPseudomeasure 1 baseRadon‖ ≤ ξ / 2 :=
  PseudomeasureSpace.norm_le_iff.2 fun k ↦ by
    rw [zero_mul, Real.exp_zero, one_mul, PseudomeasureSpace.sub_coeff, coeff_pertPM, coeff_basePM,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ]
    dsimp only [cosCoeff]; split_ifs <;> norm_num <;> linarith only [hξ]
private lemma norm_pertPM_le_two {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    ‖BoundedRadonMeasure.toPseudomeasure 1 (pertRadon ξ)‖ ≤ 2 := by
  set m₁ := BoundedRadonMeasure.toPseudomeasure 1 (pertRadon ξ)
  set m₂ := BoundedRadonMeasure.toPseudomeasure 1 baseRadon
  have htri : ‖m₁‖ ≤ ‖m₂‖ + ‖m₁ - m₂‖ := by
    simpa only [add_sub_cancel] using norm_add_le m₂ (m₁ - m₂)
  linarith only [htri, norm_basePM_le, norm_pertPM_sub_basePM_le hξ0, hξ1]
private lemma linearModePayoff_sliceTerminal_pert (K ξ : ℝ) :
    linearModePayoff K ((forwardHeatPM zero_le_one (le_of_lt one_half_pos) one_half_lt_one.le
      (BoundedRadonMeasure.toPseudomeasure 1 (pertRadon ξ))).sliceTerminal zero_le_one) =
      (K * Real.exp (-1) * (ξ / 2)) • cosC1 := by
  dsimp only [linearModePayoff]; congr 1
  rw [SpaceTimePseudomeasure.sliceTerminal_coeff, forwardHeatPM_coeff, freqNorm_mode1_sq 1,
    coeff_pertPM ξ (mode1 1), Pi.single_eq_of_ne mode1_one_ne_zero]
  simp only [cosCoeff, mode1, true_or, ↓reduceIte, zero_add]
  have hcast : (Real.exp (-((1 : ℤ) : ℝ) ^ 2 * (1 : ℝ)) : ℂ) * ((ξ : ℂ) * (1 / 2 : ℂ)) =
      ((Real.exp (-1) * (ξ / 2) : ℝ) : ℂ) := by norm_num; ring
  rw [hcast, Complex.ofReal_re]; ring

private lemma isMildSolution_zero_baseRadon
    {f₁ g₁ f₂ : VecSpaceTimeWiener 1 1 β₀ → SpaceTimeWiener 1 1 β₀}
    {g₂ : VecSpaceTimeWiener 1 1 β₀ → VecSpaceTimeWiener 1 1 β₀} (K : ℝ) (hf₁0 : f₁ 0 = 0)
    (hH₂0 : nonlocalHamiltonian2 zero_le_one (le_of_lt one_half_pos) f₂ g₂ 0
      (forwardHeatPM zero_le_one (le_of_lt one_half_pos) one_half_lt_one.le
        (BoundedRadonMeasure.toPseudomeasure 1 baseRadon)) = 0) :
    IsMildSolution zero_le_one (le_of_lt one_half_pos) one_half_lt_one
      f₁ g₁ f₂ g₂ (linearModePayoff K) (BoundedRadonMeasure.toPseudomeasure 1 baseRadon) 0
      (forwardHeatPM zero_le_one (le_of_lt one_half_pos) one_half_lt_one.le
        (BoundedRadonMeasure.toPseudomeasure 1 baseRadon)) := by
  set m₀₂ := BoundedRadonMeasure.toPseudomeasure 1 baseRadon
  set m₂ := forwardHeatPM zero_le_one (le_of_lt one_half_pos) one_half_lt_one.le m₀₂
  have hm₂_fp : m₂ = mfgMap2 zero_le_one (le_of_lt one_half_pos) one_half_lt_one f₂ g₂ m₀₂ 0 m₂ :=
    by rw [mfgMap2_def, hH₂0, map_zero, zero_apply, add_zero]
  refine (isMildSolution_def _ _ _ _ _ _ _ _ _ _ _).2 ⟨?_, hm₂_fp⟩
  have hΩ₂ : (terminalDist zero_le_one (le_of_lt one_half_pos) one_half_lt_one
      f₂ g₂ m₀₂ 0 m₂).coeff (mode1 1) = 0 := by
    rw [← sliceTerminal_mfgMap2, ← hm₂_fp, SpaceTimePseudomeasure.sliceTerminal_coeff,
      forwardHeatPM_coeff, coeff_basePM, Pi.single_eq_of_ne mode1_one_ne_zero, mul_zero]
  have hG₂ : linearModePayoff K
      (terminalDist zero_le_one (le_of_lt one_half_pos) one_half_lt_one f₂ g₂ m₀₂ 0 m₂) = 0 := by
    dsimp only [linearModePayoff]; rw [hΩ₂, Complex.zero_re, mul_zero, zero_smul]
  rw [mfgMap1_def, hG₂, map_zero, nonlocalHamiltonian1_def, hf₁0, map_zero, zero_apply,
    SpaceTimeWiener.timeSMul_zero_left, map_zero, add_zero]

/-- **Counterexample 1 for Theorem 2 (`README.md#formalization-notes`)**: on genuine carriers
$d = 1$, $T = 1$,
$\alpha = 1 / 2$, $M = 2$, with smooth Radon-measure initial data and strictly positive constants in
Assumptions 1 and 2 (even with $c_G + \tilde{c}_G < 1 / 2$), the unamended Case 1 exponent list
($p_{f_1} + p_{g_1} > 0$ and $p_{f_1} + \tilde{p}_{g_1} > 0$, omitting
$\tilde{p}_{f_1} + p_{g_1} > 0$) fails to give uniform Lipschitz stability for any velocity
threshold $\varepsilon > 0$. -/
theorem counterexample_main2_case1_missing_exponent :
    ∃ (f₁ f₂ g₁ : VecSpaceTimeWiener 1 1 ((1 / 2) * 1) → SpaceTimeWiener 1 1 ((1 / 2) * 1))
      (g₂ : VecSpaceTimeWiener 1 1 ((1 / 2) * 1) → VecSpaceTimeWiener 1 1 ((1 / 2) * 1))
      (cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ)
      (G : PseudomeasureSpace 1 ((1 / 2) * 1) → WienerC1Space 1 ((1 / 2) * 1))
      (Ψ₁ Ψ₂ : ℝ → ℝ) (cG cTildeG : ℝ),
      0 < cf₁ ∧ 0 < cf₁' ∧ 0 < cg₁ ∧ 0 < cg₁' ∧ 0 < cf₂ ∧ 0 < cf₂' ∧ 0 < cg₂ ∧ 0 < cg₂' ∧
      0 < cG ∧ 0 < cTildeG ∧ cG + cTildeG < 1 / 2 ∧
      HamiltonianAssumptionAt f₁ f₂ g₁ g₂
        cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' ∧
      0 < pf₁ + pg₁ ∧ 0 < pf₁ + pg₁' ∧ 0 < pf₂ + pg₂ ∧ 0 < pf₂ + pg₂' ∧ 0 < pf₂' + pg₂ ∧
      PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG ∧
      ∀ ε > 0, ∃ (μ₁ μ₂ : BoundedRadonMeasure 1)
        (v₁ v₂ : VecSpaceTimeWiener 1 1 ((1 / 2) * 1)) (m₁ m₂ : SpaceTimePseudomeasure 1 1 (1 / 2)),
        let m₀₁ := BoundedRadonMeasure.toPseudomeasure 1 μ₁
        let m₀₂ := BoundedRadonMeasure.toPseudomeasure 1 μ₂
        IsMildSolution zero_le_one (le_of_lt one_half_pos) one_half_lt_one f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁ ∧
        IsMildSolution zero_le_one (le_of_lt one_half_pos) one_half_lt_one f₁ g₁ f₂ g₂ G m₀₂ v₂ m₂ ∧
        ‖m₁‖ ≤ 2 ∧ ‖m₂‖ ≤ 2 ∧ ‖v₁‖ < ε ∧ ‖v₂‖ < ε ∧
        4 * ‖m₀₁ - m₀₂‖ < ‖v₁ - v₂‖ + ‖m₁ - m₂‖ ∧
        4 * (1 + Real.sqrt (1 : ℕ) * cTildeG * Ψ₂ (2 * 2)) * ‖m₀₁ - m₀₂‖ <
          ‖v₁ - v₂‖ + ‖m₁ - m₂‖ := by
  have hT0 : (0 : ℝ) ≤ 1 := zero_le_one; have hα0 : (0 : ℝ) ≤ 1 / 2 := le_of_lt one_half_pos
  have hα1 : (1 / 2 : ℝ) < 1 := one_half_lt_one
  let f₁ : VecSpaceTimeWiener 1 1 β₀ → SpaceTimeWiener 1 1 β₀ :=
    fun v ↦ (20 : ℝ) • SpaceTimeWiener.mulOfNonneg β₀_nonneg sinST (v 0)
  let g₁ : VecSpaceTimeWiener 1 1 β₀ → SpaceTimeWiener 1 1 β₀ := fun _ ↦ cosST
  let f₂ : VecSpaceTimeWiener 1 1 β₀ → SpaceTimeWiener 1 1 β₀ := 0
  let g₂ : VecSpaceTimeWiener 1 1 β₀ → VecSpaceTimeWiener 1 1 β₀ := 0
  have hf₁_b (v : VecSpaceTimeWiener 1 1 β₀) : ‖f₁ v‖ ≤ 20 * Real.exp β₀ * ‖v‖ := by
    calc ‖f₁ v‖ = ‖(20 : ℝ)‖ * ‖SpaceTimeWiener.mulOfNonneg β₀_nonneg sinST (v 0)‖ := norm_smul _ _
      _ ≤ 20 * (‖sinST‖ * ‖v 0‖) := by
        rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 20)]; exact mul_le_mul_of_nonneg_left
          (SpaceTimeWiener.norm_mulOfNonneg_le β₀_nonneg sinST (v 0)) (by positivity)
      _ ≤ 20 * (Real.exp β₀ * ‖v‖) := by
        rw [norm_sinST]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (VecSpaceTimeWiener.norm_apply_le v 0) (Real.exp_nonneg _))
          (by positivity)
      _ = 20 * Real.exp β₀ * ‖v‖ := by ring
  have hf₁_lip : IsPowerLipschitz f₁ (20 * Real.exp β₀) 1 (20 * Real.exp β₀) 0 := by
    refine ⟨by positivity, zero_le_one, by positivity, le_rfl,
      fun v ↦ by rw [Real.rpow_one]; exact hf₁_b v, fun v₁ v₂ ↦ ?_⟩
    rw [Real.rpow_zero, Real.rpow_zero]
    have hsub : f₁ v₁ - f₁ v₂ = f₁ (v₁ - v₂) := by dsimp only [f₁]; ext p; simp; ring
    have hb := hf₁_b (v₁ - v₂); have hn : 0 ≤ 20 * Real.exp β₀ * ‖v₁ - v₂‖ := by positivity
    rw [hsub]; linarith only [hb, hn]
  have hg₁_lip : IsPowerLipschitz g₁ (Real.exp β₀) 0 1 1 :=
    ⟨by positivity, le_rfl, zero_le_one, zero_le_one,
      fun _ ↦ by rw [Real.rpow_zero, mul_one]; exact norm_cosST.le,
      fun _ _ ↦ by dsimp only [g₁]; rw [sub_self, norm_zero]; positivity⟩
  have hzero_lip {E : Type} [NormedAddCommGroup E] :
      IsPowerLipschitz (0 : VecSpaceTimeWiener 1 1 β₀ → E) 1 2 1 1 :=
    ⟨zero_le_one, by norm_num, zero_le_one, zero_le_one,
      fun _ ↦ by simp only [Pi.zero_apply, norm_zero]; positivity,
      fun _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity⟩
  let G := linearModePayoff (1 / 10)
  refine ⟨f₁, f₂, g₁, g₂, 20 * Real.exp β₀, 1, 20 * Real.exp β₀, 0, Real.exp β₀, 0, 1, 1,
    1, 2, 1, 1, 1, 2, 1, 1, G, fun _ ↦ 1, fun _ ↦ 1, 2 * (1 / 10), 2 * (1 / 10),
    by positivity, by positivity, by positivity, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num,
    ⟨hf₁_lip, hg₁_lip, hzero_lip, hzero_lip⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, payoffAssumption_linearModePayoff (by norm_num), fun ε hε ↦ ?_⟩
  set ξ : ℝ := min 1 (ε / Real.exp (17 / 2))
  have hξ_pos : 0 < ξ := lt_min zero_lt_one (div_pos hε (Real.exp_pos _))
  have hξ_le_one : ξ ≤ 1 := min_le_left _ _; have hξ_le_ε : ξ ≤ ε / Real.exp (17 / 2) :=
    min_le_right _ _
  let m₀₁ := BoundedRadonMeasure.toPseudomeasure 1 (pertRadon ξ)
  let m₀₂ := BoundedRadonMeasure.toPseudomeasure 1 baseRadon
  let m₁ := forwardHeatPM hT0 hα0 hα1.le m₀₁; let m₂ := forwardHeatPM hT0 hα0 hα1.le m₀₂
  let a : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ -(ξ / 20) * Real.exp (8 - 9 * (t : ℝ)),
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)))⟩
  let v₁ : VecSpaceTimeWiener 1 1 β₀ :=
    VecSpaceTimeWiener.ofFn fun _ ↦ SpaceTimeWiener.timeSMul a sinST
  have hH₂_zero (v : VecSpaceTimeWiener 1 1 β₀) (m : SpaceTimePseudomeasure 1 1 (1 / 2)) :
      nonlocalHamiltonian2 hT0 hα0 f₂ g₂ v m = 0 := by
    rw [nonlocalHamiltonian2_def]; dsimp only [g₂, Pi.zero_apply]; simp
  have hm₁_fp : m₁ = mfgMap2 hT0 hα0 hα1 f₂ g₂ m₀₁ v₁ m₁ := by
    rw [mfgMap2_def, hH₂_zero, map_zero, zero_apply, add_zero]
  have hsol₂ : IsMildSolution hT0 hα0 hα1 f₁ g₁ f₂ g₂ G m₀₂ 0 m₂ :=
    isMildSolution_zero_baseRadon (1 / 10) (by dsimp only [f₁]; ext p; simp) (hH₂_zero 0 m₂)
  have hpair_eq : spaceTimePairing hT0 hα0 (f₁ v₁) m₁ = (10 : ℝ) • a := by
    ext t; apply Complex.ofReal_injective
    rw [coe_spaceTimePairing_apply, ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have hsin_sq (k : Fin 1 → ℤ) : spaceTimeFourierCoeff (f₁ v₁).toContinuousMap k t =
        (20 * a t : ℂ) * (sinCoeff (k - mode1 1) * (-Complex.I / 2) +
          sinCoeff (k - mode1 (-1)) * (Complex.I / 2)) := by
      have hf₁_eq : f₁ v₁ = SpaceTimeWiener.timeSMul ((20 : ℝ) • a)
          (SpaceTimeWiener.mulOfNonneg β₀_nonneg sinST sinST) := by
        ext p; dsimp only [f₁, v₁]; simp; ring
      rw [hf₁_eq, SpaceTimeWiener.spaceTimeFourierCoeff_timeSMul, ContinuousMap.smul_apply,
        smul_eq_mul, Complex.ofReal_mul]; congr 1
      have hprod := torusFourierCoeff_mul ((sinST.slice t).summable_norm_fourierCoeff β₀_nonneg)
        ((sinST.slice t).summable_norm_fourierCoeff β₀_nonneg) k
      have hslice_mul :
          ((SpaceTimeWiener.mulOfNonneg β₀_nonneg sinST sinST).slice t : Torus 1 → ℝ) =
            ⇑((sinST.slice t).toContinuousMap * (sinST.slice t).toContinuousMap) := by
        ext x; simp [SpaceTimeWiener.slice_apply]
      have hts (n : Fin 1 → ℤ) : torusFourierCoeff (sinST.slice t).toContinuousMap n = sinCoeff n :=
        (SpaceTimeWiener.torusFourierCoeff_slice sinST t n).trans (spaceTimeFourierCoeff_sinST n t)
      rw [← SpaceTimeWiener.torusFourierCoeff_slice, hslice_mul, hprod]; simp_rw [hts]
      rw [tsum_eq_sum (s := {mode1 1, mode1 (-1)}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [sinCoeff_eq_zero_of_ne hj.1 hj.2, mul_zero], Finset.sum_pair mode1_one_ne_neg_one]; rfl
    rw [tsum_eq_single (0 : Fin 1 → ℤ)]
    · rw [hsin_sq 0, neg_zero]
      have hm10 : m₁.coeff 0 t = 1 := by
        dsimp only [m₁]; rw [forwardHeatPM_coeff, freqNorm_zero, coeff_pertPM ξ 0]; simp [cosCoeff]
      have hI : sinCoeff (0 - mode1 1) * (-Complex.I / 2) +
          sinCoeff (0 - mode1 (-1)) * (Complex.I / 2) = (1 / 2 : ℂ) := by
        simp only [sinCoeff, mode1, Pi.sub_apply, Pi.zero_apply]; norm_num
        calc (Complex.I / 2) * (-Complex.I / 2) + (-Complex.I / 2) * (Complex.I / 2)
            = -(Complex.I ^ 2) / 2 := by ring
          _ = 1 / 2 := by rw [Complex.I_sq]; norm_num
      rw [hm10, hI, mul_one]; push_cast; ring
    · intro k hk0; by_cases hk_unit : k 0 = 1 ∨ k 0 = -1
      · rw [hsin_sq k]; rcases hk_unit with hk1 | hk1 <;> simp [sinCoeff, mode1, hk1]
      · push Not at hk_unit
        have hm0 : m₁.coeff (-k) t = 0 := by
          dsimp only [m₁]; rw [forwardHeatPM_coeff, coeff_pertPM ξ (-k),
            Pi.single_eq_of_ne (neg_ne_zero.2 hk0), cosCoeff_neg]; simp [cosCoeff, hk_unit]
        rw [hm0, mul_zero]
  have hsol₁ : IsMildSolution hT0 hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁ := by
    refine (isMildSolution_def hT0 hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁).2 ⟨?_, hm₁_fp⟩
    ext i p; rw [Subsingleton.elim i 0]
    suffices hv_coord : v₁ 0 = mfgMap1 hT0 hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁ 0 from
      DFunLike.congr_fun hv_coord p
    apply SpaceTimeWiener.ext_fourierCoeff; intro k; ext t
    have hΩ₁ : G (terminalDist hT0 hα0 hα1 f₂ g₂ m₀₁ v₁ m₁) =
        ((ξ / 20) * Real.exp (-1)) • cosC1 := by
      rw [← sliceTerminal_mfgMap2, ← hm₁_fp]
      exact (linearModePayoff_sliceTerminal_pert (1 / 10) ξ).trans (by congr 1; ring)
    rw [VecSpaceTimeWiener.ofFn_apply _ 0, mfgMap1_def, PiLp.add_apply,
      SpaceTimeWiener.toContinuousMap_add, spaceTimeFourierCoeff_add, ContinuousMap.add_apply,
      hΩ₁, nonlocalHamiltonian1_def, hpair_eq, map_smul, PiLp.smul_apply,
      SpaceTimeWiener.toContinuousMap_smul, spaceTimeFourierCoeff_smul, ContinuousMap.smul_apply,
      Complex.real_smul, backwardHeatGrad_apply, backwardHeatVecWiener_apply,
      spaceTimeFourierCoeff_backwardHeatWiener_apply, spatialGrad_apply,
      torusFourierCoeff_spatialPartial, spaceTimeFourierCoeff_duhamelMinus_apply,
      SpaceTimeWiener.spaceTimeFourierCoeff_timeSMul, spaceTimeFourierCoeff_sinST,
      torusFourierCoeff_cosC1]
    dsimp only [g₁]; by_cases hk_unit : k 0 = 1 ∨ k 0 = -1
    · have hmode_rel : Complex.I * (k 0 : ℂ) * cosCoeff k = -sinCoeff k := by
        rcases hk_unit with h1 | h1 <;> simp [cosCoeff, sinCoeff, h1] <;> ring
      rw [freqNorm_of_coord_unit hk_unit, hmode_rel]
      have hcongr : Set.EqOn
          (fun s : ℝ ↦ (Real.exp (-(1 : ℝ) ^ 2 * (s - (t : ℝ))) : ℂ) *
            (Complex.I * (k 0 : ℂ) * spaceTimeFourierCoeff
              (SpaceTimeWiener.timeSMul ((10 : ℝ) • a) cosST).toContinuousMap k
              (clampIcc hT0 s)))
          (fun s : ℝ ↦ (-(ξ / 2) * Real.exp ((t : ℝ) + 8 - 10 * s) : ℝ) • (-sinCoeff k))
          (Set.uIcc (t : ℝ) 1) := fun s hs ↦ by
        rw [Set.uIcc_of_le t.2.2] at hs
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2.1.trans hs.1, hs.2⟩
        dsimp only
        rw [clampIcc_of_mem hT0 hs01, SpaceTimeWiener.spaceTimeFourierCoeff_timeSMul,
          spaceTimeFourierCoeff_cosST, ContinuousMap.smul_apply, smul_eq_mul]
        have ha_s : (10 : ℝ) * a ⟨s, hs01⟩ = -(ξ / 2) * Real.exp (8 - 9 * s) := by
          dsimp only [a, ContinuousMap.coe_mk]; ring
        have hexp_s : Real.exp (-(1 : ℝ) ^ 2 * (s - (t : ℝ))) * (-(ξ / 2) * Real.exp (8 - 9 * s)) =
            -(ξ / 2) * Real.exp ((t : ℝ) + 8 - 10 * s) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 1; congr 1; ring
        rw [ha_s, Complex.real_smul, ← hmode_rel, ← hexp_s]
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
        Complex.real_smul]
      have hftc : (∫ s in (t : ℝ)..1, -(ξ / 2) * Real.exp ((t : ℝ) + 8 - 10 * s)) =
          (ξ / 20) * Real.exp ((t : ℝ) - 2) - (ξ / 20) * Real.exp (8 - 9 * (t : ℝ)) := by
        let F : ℝ → ℝ := fun s ↦ (ξ / 20) * Real.exp ((t : ℝ) + 8 - 10 * s)
        have hderiv : ∀ s ∈ Set.uIcc (t : ℝ) 1,
            HasDerivAt F (-(ξ / 2) * Real.exp ((t : ℝ) + 8 - 10 * s)) s := fun s _ ↦
          (((Real.hasDerivAt_exp ((t : ℝ) + 8 - 10 * s)).comp s
            ((hasDerivAt_const s ((t : ℝ) + 8)).sub ((hasDerivAt_id s).const_mul 10))).const_mul
            (ξ / 20)).congr_deriv (by ring)
        have hint : IntervalIntegrable
            (fun s ↦ -(ξ / 2) * Real.exp ((t : ℝ) + 8 - 10 * s)) volume (t : ℝ) 1 :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        dsimp only [F]; congr 1 <;> congr 2 <;> ring
      have hexp_t : ((ξ / 20) * Real.exp (-1)) * Real.exp (-(1 : ℝ) ^ 2 * (1 - (t : ℝ))) =
          (ξ / 20) * Real.exp ((t : ℝ) - 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hterm1 : ((ξ / 20 * Real.exp (-1) : ℝ) : ℂ) *
          ((Real.exp (-(1 : ℝ) ^ 2 * (1 - (t : ℝ))) : ℂ) * -sinCoeff k) =
          -(((ξ / 20) * Real.exp ((t : ℝ) - 2) : ℝ) : ℂ) * sinCoeff k := by
        rw [← mul_assoc, ← Complex.ofReal_mul, hexp_t]; ring
      rw [hftc, hterm1, Complex.ofReal_sub]; dsimp only [a, ContinuousMap.coe_mk]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    · push Not at hk_unit
      have hc0 : cosCoeff k = 0 := by simp [cosCoeff, hk_unit.1, hk_unit.2]
      have hs0 : sinCoeff k = 0 := by simp [sinCoeff, hk_unit.1, hk_unit.2]
      simp_rw [SpaceTimeWiener.spaceTimeFourierCoeff_timeSMul, spaceTimeFourierCoeff_cosST, hc0,
        mul_zero, intervalIntegral.integral_zero]; simp [hs0]
  have ha_norm_le : ‖a‖ ≤ (ξ / 20) * Real.exp 8 :=
    (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ by
      dsimp only [a, ContinuousMap.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < ξ / 20),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [t.2.1])) (by positivity)
  have hv₁_lt_ε : ‖v₁‖ < ε := by
    have hv₁_le : ‖v₁‖ ≤ (ξ / 20) * Real.exp (17 / 2) := by
      rw [VecSpaceTimeWiener.norm_eq_sum, Fin.sum_univ_one, VecSpaceTimeWiener.ofFn_apply]
      calc ‖SpaceTimeWiener.timeSMul a sinST‖ ≤ ‖a‖ * ‖sinST‖ :=
            SpaceTimeWiener.norm_timeSMul_le a sinST
        _ ≤ ((ξ / 20) * Real.exp 8) * Real.exp β₀ := by
            rw [norm_sinST]; exact mul_le_mul_of_nonneg_right ha_norm_le (Real.exp_nonneg _)
        _ = (ξ / 20) * Real.exp (17 / 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [β₀]; norm_num
    have h1 := mul_le_mul_of_nonneg_right hξ_le_ε (Real.exp_nonneg (17 / 2))
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h1
    have hpos : 0 < ε := hε; exact hv₁_le.trans_lt (by linarith only [h1, hpos])
  have hv₁_lower : (32 / 5) * ξ ≤ ‖v₁‖ := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h256 : (256 : ℝ) ≤ Real.exp 8 :=
      ((by norm_num : (256 : ℝ) = 2 ^ 8).le.trans (pow_le_pow_left₀ (by norm_num) h2 8)).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)
    let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    have hmode := norm_fourierCoeff_coord0_le v₁ (mode1 1) t0
    have hc_eval : ‖spaceTimeFourierCoeff (v₁ 0).toContinuousMap (mode1 1) t0‖ =
        (ξ / 40) * Real.exp 8 := by
      rw [VecSpaceTimeWiener.ofFn_apply _ 0, SpaceTimeWiener.spaceTimeFourierCoeff_timeSMul,
        spaceTimeFourierCoeff_sinST]
      simp only [sinCoeff, mode1, ↓reduceIte, norm_mul, Complex.norm_real, norm_div, norm_neg,
        Complex.norm_I]; dsimp only [a, t0, ContinuousMap.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < ξ / 20),
        abs_of_pos (Real.exp_pos _)]; norm_num; ring
    rw [hc_eval] at hmode
    have hm := mul_le_mul_of_nonneg_left h256 (by positivity : 0 ≤ ξ / 40)
    linarith only [hm, hmode]
  have hm₁_norm : ‖m₁‖ ≤ 2 :=
    (norm_forwardHeatPM_le hT0 hα0 hα1.le m₀₁).trans (norm_pertPM_le_two hξ_pos.le hξ_le_one)
  have hm₂_norm : ‖m₂‖ ≤ 2 :=
    (norm_forwardHeatPM_le hT0 hα0 hα1.le m₀₂).trans (norm_basePM_le.trans (by norm_num))
  have hm₀_sub : ‖m₀₁ - m₀₂‖ ≤ ξ / 2 := norm_pertPM_sub_basePM_le hξ_pos.le
  have hnm := norm_nonneg (m₁ - m₂)
  refine ⟨pertRadon ξ, baseRadon, v₁, 0, m₁, m₂, hsol₁, hsol₂, hm₁_norm, hm₂_norm,
    hv₁_lt_ε, by rw [norm_zero]; exact hε, ?_, ?_⟩
  · rw [sub_zero]; linarith only [hm₀_sub, hv₁_lower, hξ_pos, hnm]
  · rw [Nat.cast_one, Real.sqrt_one, sub_zero]; linarith only [hm₀_sub, hv₁_lower, hξ_pos, hnm]

private def mode2Proj (v : VecSpaceTimeWiener 1 1 β₀) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun t := (spaceTimeFourierCoeff (v 0).toContinuousMap (mode1 2) t).re
  continuous_toFun :=
    Complex.continuous_re.comp (spaceTimeFourierCoeff (v 0).toContinuousMap (mode1 2)).continuous
private lemma norm_mode2Proj_le (v : VecSpaceTimeWiener 1 1 β₀) : ‖mode2Proj v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).2 fun t ↦ by
    dsimp only [mode2Proj, ContinuousMap.coe_mk]; rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_fourierCoeff_coord0_le v (mode1 2) t)
private lemma mode2Proj_sub (v₁ v₂ : VecSpaceTimeWiener 1 1 β₀) :
    mode2Proj v₁ - mode2Proj v₂ = mode2Proj (v₁ - v₂) := by
  ext t; dsimp only [mode2Proj, ContinuousMap.sub_apply, ContinuousMap.coe_mk]
  rw [PiLp.sub_apply, SpaceTimeWiener.toContinuousMap_sub, spaceTimeFourierCoeff_sub,
    ContinuousMap.sub_apply, Complex.sub_re]
private def quadMode2 (η : ℝ) (v : VecSpaceTimeWiener 1 1 β₀) : SpaceTimeWiener 1 1 β₀ :=
  SpaceTimeWiener.timeSMul (η • (mode2Proj v * mode2Proj v)) 1
private lemma isPowerLipschitz_quadMode2 {η : ℝ} (hη : 0 < η) :
    IsPowerLipschitz (quadMode2 η) η 2 η 1 := by
  have hone : ‖(1 : SpaceTimeWiener 1 1 β₀)‖ = 1 :=
    SpaceTimeWiener.norm_one_eq_of_nonneg zero_le_one
  refine ⟨hη.le, by norm_num, hη.le, zero_le_one, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [Real.rpow_two, sq]; refine (SpaceTimeWiener.norm_timeSMul_le _ _).trans ?_
    rw [hone, mul_one, norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (norm_mode2Proj_le v) (norm_mode2Proj_le v)
        (norm_nonneg _) (norm_nonneg _))) hη.le
  · rw [Real.rpow_one, Real.rpow_one]
    have hdiff : quadMode2 η v₁ - quadMode2 η v₂ = SpaceTimeWiener.timeSMul
        (η • ((mode2Proj v₁ - mode2Proj v₂) * (mode2Proj v₁ + mode2Proj v₂))) 1 := by
      dsimp only [quadMode2]; rw [← SpaceTimeWiener.timeSMul_sub_left, ← smul_sub]
      congr 2; ext t; simp; ring
    rw [hdiff, mul_assoc]; refine (SpaceTimeWiener.norm_timeSMul_le _ _).trans ?_
    rw [hone, mul_one, norm_smul, Real.norm_of_nonneg hη.le, mode2Proj_sub]
    exact mul_le_mul_of_nonneg_left (((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))).trans
      (mul_le_mul (norm_mode2Proj_le (v₁ - v₂))
        (add_le_add (norm_mode2Proj_le v₁) (norm_mode2Proj_le v₂))
        (by positivity) (norm_nonneg _))) hη.le

/-- **Counterexample 2 for Theorem 2 (`README.md#formalization-notes`)**: on genuine carriers
$d = 1$, $T = 1$,
$\alpha = 1 / 2$, $M = 2$, with smooth Radon-measure initial data, strictly positive constants in
Assumptions 1 and 2, and all six repaired exponent sums strictly positive, the literal right-hand
side $4\|m_0^1 - m_0^2\|_{PM^0}$ in Theorem 2 is exceeded simultaneously in Case 1 (for every
$\varepsilon > 0$) and in Case 2 (for every $\delta > 0$) when $\tilde{c}_G$ is large. -/
theorem counterexample_main2_payoff_constant :
    ∃ (G : PseudomeasureSpace 1 ((1 / 2) * 1) → WienerC1Space 1 ((1 / 2) * 1))
      (Ψ₁ Ψ₂ : ℝ → ℝ) (cG cTildeG pf₁ pf₁' pg₁ pg₁' pf₂ pf₂' pg₂ pg₂' : ℝ),
      0 < cG ∧ 0 < cTildeG ∧ PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG ∧
      0 ≤ pf₁ ∧ 0 ≤ pf₁' ∧ 0 ≤ pg₁ ∧ 0 ≤ pg₁' ∧ 0 ≤ pf₂ ∧ 0 ≤ pf₂' ∧ 0 ≤ pg₂ ∧ 0 ≤ pg₂' ∧
      0 < pf₁ + pg₁ ∧ 0 < pf₁ + pg₁' ∧ 0 < pf₁' + pg₁ ∧
      0 < pf₂ + pg₂ ∧ 0 < pf₂ + pg₂' ∧ 0 < pf₂' + pg₂ ∧
      ∀ δ > 0,
        ∃ (f₁ f₂ g₁ : VecSpaceTimeWiener 1 1 ((1 / 2) * 1) → SpaceTimeWiener 1 1 ((1 / 2) * 1))
          (g₂ : VecSpaceTimeWiener 1 1 ((1 / 2) * 1) → VecSpaceTimeWiener 1 1 ((1 / 2) * 1))
          (cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' : ℝ),
          0 < cf₁ ∧ 0 < cf₁' ∧ 0 < cg₁ ∧ 0 < cg₁' ∧ 0 < cf₂ ∧ 0 < cf₂' ∧ 0 < cg₂ ∧ 0 < cg₂' ∧
          HamiltonianAssumptionAt f₁ f₂ g₁ g₂
            cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' ∧
          cf₁ * cg₁ + cf₁' * cg₁ + cf₁ * cg₁' + cf₂ * cg₂ + cf₂' * cg₂ + cf₂ * cg₂' < δ ∧
          ∀ ε > 0, ∃ (μ₁ μ₂ : BoundedRadonMeasure 1)
            (v₁ v₂ : VecSpaceTimeWiener 1 1 ((1 / 2) * 1))
            (m₁ m₂ : SpaceTimePseudomeasure 1 1 (1 / 2)),
            let m₀₁ := BoundedRadonMeasure.toPseudomeasure 1 μ₁
            let m₀₂ := BoundedRadonMeasure.toPseudomeasure 1 μ₂
            IsMildSolution zero_le_one (le_of_lt one_half_pos) one_half_lt_one
              f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁ ∧
            IsMildSolution zero_le_one (le_of_lt one_half_pos) one_half_lt_one
              f₁ g₁ f₂ g₂ G m₀₂ v₂ m₂ ∧
            ‖m₁‖ ≤ 2 ∧ ‖m₂‖ ≤ 2 ∧ ‖v₁‖ < ε ∧ ‖v₂‖ < ε ∧ ‖v₁‖ ≤ 2 ∧ ‖v₂‖ ≤ 2 ∧
            4 * ‖m₀₁ - m₀₂‖ < ‖v₁ - v₂‖ + ‖m₁ - m₂‖ := by
  have hT0 : (0 : ℝ) ≤ 1 := zero_le_one; have hα0 : (0 : ℝ) ≤ 1 / 2 := le_of_lt one_half_pos
  have hα1 : (1 / 2 : ℝ) < 1 := one_half_lt_one
  let K : ℝ := 20 * Real.exp 1; have hK : 0 < K := by positivity
  let G := linearModePayoff K
  refine ⟨G, fun _ ↦ 1, fun _ ↦ 1, 2 * K, 2 * K, 2, 1, 2, 1, 2, 1, 1, 0,
    by positivity, by positivity, payoffAssumption_linearModePayoff hK,
    by norm_num, zero_le_one, by norm_num, zero_le_one,
    by norm_num, zero_le_one, zero_le_one, le_rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun δ hδ ↦ ?_⟩
  set η : ℝ := min 1 (δ / 16)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ (by norm_num))
  have hη_le_one : η ≤ 1 := min_le_left _ _; have hη_le_δ : η ≤ δ / 16 := min_le_right _ _
  let f₁ := quadMode2 η; let f₂ := quadMode2 η
  let g₁ : VecSpaceTimeWiener 1 1 β₀ → SpaceTimeWiener 1 1 β₀ :=
    fun v ↦ η • VecSpaceTimeWiener.normSq β₀_nonneg v
  let g₂ : VecSpaceTimeWiener 1 1 β₀ → VecSpaceTimeWiener 1 1 β₀ := fun v ↦ (2 * η) • v
  have hg₁_lip : IsPowerLipschitz g₁ η 2 η 1 :=
    ⟨hη_pos.le, by norm_num, hη_pos.le, zero_le_one,
      fun v ↦ by
        rw [Real.rpow_two]; dsimp only [g₁]; rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
        exact mul_le_mul_of_nonneg_left (VecSpaceTimeWiener.norm_normSq_le β₀_nonneg v) hη_pos.le,
      fun v₁ v₂ ↦ by
        rw [Real.rpow_one, Real.rpow_one]; dsimp only [g₁]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (VecSpaceTimeWiener.norm_normSq_sub_le β₀_nonneg v₁ v₂) hη_pos.le⟩
  have hg₂_lip : IsPowerLipschitz g₂ (2 * η) 1 η 0 :=
    ⟨by positivity, zero_le_one, hη_pos.le, le_rfl,
      fun v ↦ by
        rw [Real.rpow_one]; dsimp only [g₂]
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * η)],
      fun v₁ v₂ ↦ by
        rw [Real.rpow_zero, Real.rpow_zero]; dsimp only [g₂]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * η)]
        exact (by ring : 2 * η * ‖v₁ - v₂‖ = η * ‖v₁ - v₂‖ * (1 + 1)).le⟩
  have hsum_δ : η * η + η * η + η * η + η * (2 * η) + η * (2 * η) + η * η < δ := by
    have hsq : η * η ≤ η := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hη_le_one hη_pos.le
    have hpos : 0 < δ := hδ; linarith only [hsq, hη_le_δ, hpos]
  refine ⟨f₁, f₂, g₁, g₂, η, η, η, η, η, η, 2 * η, η,
    hη_pos, hη_pos, hη_pos, hη_pos, hη_pos, hη_pos, by positivity, hη_pos,
    ⟨isPowerLipschitz_quadMode2 hη_pos, hg₁_lip, isPowerLipschitz_quadMode2 hη_pos, hg₂_lip⟩,
    hsum_δ, fun ε hε ↦ ?_⟩
  set ξ : ℝ := min 1 (min (ε / (20 * Real.exp β₀)) (1 / (10 * Real.exp β₀)))
  have hξ_pos : 0 < ξ := lt_min zero_lt_one
    (lt_min (div_pos hε (by positivity)) (div_pos zero_lt_one (by positivity)))
  have hξ_le_one : ξ ≤ 1 := min_le_left _ _
  have hξ_le_ε : ξ ≤ ε / (20 * Real.exp β₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hξ_le_M : ξ ≤ 1 / (10 * Real.exp β₀) := (min_le_right _ _).trans (min_le_right _ _)
  let m₀₁ := BoundedRadonMeasure.toPseudomeasure 1 (pertRadon ξ)
  let m₀₂ := BoundedRadonMeasure.toPseudomeasure 1 baseRadon
  let m₁ := forwardHeatPM hT0 hα0 hα1.le m₀₁; let m₂ := forwardHeatPM hT0 hα0 hα1.le m₀₂
  let v₁ := backwardHeatGrad hT0 β₀_nonneg (G (m₁.sliceTerminal hT0))
  have hG₁_eq : G (m₁.sliceTerminal hT0) = (10 * ξ) • cosC1 :=
    (linearModePayoff_sliceTerminal_pert K ξ).trans <| by
      congr 1; dsimp only [K]
      calc 20 * Real.exp 1 * Real.exp (-1) * (ξ / 2)
          = 10 * ξ * (Real.exp 1 * Real.exp (-1)) := by ring
        _ = 10 * ξ := by rw [← Real.exp_add]; norm_num
  have hP₂_v₁ : mode2Proj v₁ = 0 := by
    ext t; dsimp only [mode2Proj, v₁, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    rw [hG₁_eq, map_smul, PiLp.smul_apply, SpaceTimeWiener.toContinuousMap_smul,
      spaceTimeFourierCoeff_smul, ContinuousMap.smul_apply, backwardHeatGrad_apply,
      backwardHeatVecWiener_apply, spaceTimeFourierCoeff_backwardHeatWiener_apply,
      spatialGrad_apply, torusFourierCoeff_spatialPartial, torusFourierCoeff_cosC1]
    have hc2 : cosCoeff (mode1 2) = 0 := by simp [cosCoeff, mode1]
    rw [hc2]; simp
  have hquad_v₁ : quadMode2 η v₁ = 0 := by
    dsimp only [quadMode2]; rw [hP₂_v₁, mul_zero, smul_zero, SpaceTimeWiener.timeSMul_zero_left]
  have hquad_zero : quadMode2 η 0 = 0 := by
    have h0 : mode2Proj 0 = 0 := by ext t; simp [mode2Proj]
    dsimp only [quadMode2]; rw [h0, mul_zero, smul_zero, SpaceTimeWiener.timeSMul_zero_left]
  have hm₁_fp : m₁ = mfgMap2 hT0 hα0 hα1 f₂ g₂ m₀₁ v₁ m₁ := by
    rw [mfgMap2_def, nonlocalHamiltonian2_def]; dsimp only [f₂]
    rw [hquad_v₁, map_zero, zero_apply, VecSpaceTimeWiener.timeSMul_zero_left, map_zero,
      zero_apply, add_zero]
  have hsol₁ : IsMildSolution hT0 hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁ := by
    refine (isMildSolution_def hT0 hα0 hα1 f₁ g₁ f₂ g₂ G m₀₁ v₁ m₁).2 ⟨?_, hm₁_fp⟩
    rw [mfgMap1_def, ← sliceTerminal_mfgMap2, ← hm₁_fp, nonlocalHamiltonian1_def]
    dsimp only [f₁]
    rw [hquad_v₁, map_zero, zero_apply, SpaceTimeWiener.timeSMul_zero_left, map_zero, add_zero]
  have hsol₂ : IsMildSolution hT0 hα0 hα1 f₁ g₁ f₂ g₂ G m₀₂ 0 m₂ :=
    isMildSolution_zero_baseRadon K hquad_zero (by
      rw [nonlocalHamiltonian2_def]; dsimp only [f₂]
      rw [hquad_zero, map_zero, zero_apply, VecSpaceTimeWiener.timeSMul_zero_left])
  have hv₁_norm : ‖v₁‖ = 10 * ξ * Real.exp β₀ := by
    dsimp only [v₁]
    rw [hG₁_eq, map_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 10 * ξ),
      VecSpaceTimeWiener.norm_eq_sum, Fin.sum_univ_one, backwardHeatGrad_apply,
      backwardHeatVecWiener_apply, norm_backwardHeatWiener_eq, spatialGrad_apply,
      norm_spatialPartial_cosC1]
  have hv₁_lt_ε : ‖v₁‖ < ε := by
    rw [hv₁_norm]
    have h1 := mul_le_mul_of_nonneg_right hξ_le_ε (by positivity : 0 ≤ 10 * Real.exp β₀)
    have h2 : (ε / (20 * Real.exp β₀)) * (10 * Real.exp β₀) = ε / 2 := by
      field_simp [(Real.exp_pos β₀).ne']; ring
    have h3 : 10 * ξ * Real.exp β₀ = ξ * (10 * Real.exp β₀) := by ring
    rw [h2, ← h3] at h1; exact h1.trans_lt (half_lt_self hε)
  have hv₁_le_two : ‖v₁‖ ≤ 2 := by
    rw [hv₁_norm]
    have h1 := mul_le_mul_of_nonneg_right hξ_le_M (by positivity : 0 ≤ 10 * Real.exp β₀)
    have h2 : (1 / (10 * Real.exp β₀)) * (10 * Real.exp β₀) = 1 := by
      field_simp [(Real.exp_pos β₀).ne']
    have h3 : 10 * ξ * Real.exp β₀ = ξ * (10 * Real.exp β₀) := by ring
    rw [h2, ← h3] at h1; linarith only [h1]
  have hv₁_lower : 10 * ξ ≤ ‖v₁‖ := by
    rw [hv₁_norm]; simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_exp β₀_nonneg) (by positivity : 0 ≤ 10 * ξ)
  have hm₁_norm : ‖m₁‖ ≤ 2 :=
    (norm_forwardHeatPM_le hT0 hα0 hα1.le m₀₁).trans (norm_pertPM_le_two hξ_pos.le hξ_le_one)
  have hm₂_norm : ‖m₂‖ ≤ 2 :=
    (norm_forwardHeatPM_le hT0 hα0 hα1.le m₀₂).trans (norm_basePM_le.trans (by norm_num))
  have hm₀_sub : ‖m₀₁ - m₀₂‖ ≤ ξ / 2 := norm_pertPM_sub_basePM_le hξ_pos.le
  have hstrict : 4 * ‖m₀₁ - m₀₂‖ < ‖v₁ - 0‖ + ‖m₁ - m₂‖ := by
    rw [sub_zero]; have hnm := norm_nonneg (m₁ - m₂)
    linarith only [hm₀_sub, hv₁_lower, hξ_pos, hnm]
  exact ⟨pertRadon ξ, baseRadon, v₁, 0, m₁, m₂, hsol₁, hsol₂, hm₁_norm, hm₂_norm,
    hv₁_lt_ε, by rw [norm_zero]; exact hε, hv₁_le_two, by rw [norm_zero]; norm_num, hstrict⟩

end Papers.arxiv_2512_11210
