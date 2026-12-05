module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.PopulationOperators
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Empirical Normal Operators and Sample Second-Moment Bounds

This module formalizes the empirical trajectory normal operators and Appendix B Lemma B.1
(`\label{varinequality}`, lines 1594–1619) of Jinchao Feng, Charles Kulick, and Sui Tang,
*Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian Processes:
Convergence Theory and Applications* (`arXiv:2511.02053v1`).

## Main declarations

* `Papers.arxiv_2511_02053.stateNormalOpOnFunc`,
  `Papers.arxiv_2511_02053.trajNormalOpOnFunc`,
  `Papers.arxiv_2511_02053.empNormalOpOnFunc`:
  single-state, single-trajectory $\xi(\boldsymbol{\varphi}; \mathbf{X}^{(m)})$, and
  multi-trajectory empirical normal operators
  $B_M \boldsymbol{\varphi} = \frac{1}{M}\sum_{m=1}^M \xi(\boldsymbol{\varphi}; \mathbf{X}^{(m)})$.
* `Papers.arxiv_2511_02053.stronglyMeasurable_stateNormalOpOnFunc`:
  strong measurability of `stateNormalOpOnFunc H φ` for measurable kernel functions `φ`.
* `Papers.arxiv_2511_02053.norm_trajNormalOpOnFunc_le`,
  `Papers.arxiv_2511_02053.norm_empNormalOpOnFunc_le`,
  `Papers.arxiv_2511_02053.integral_norm_sq_trajNormalOpOnFunc_le`,
  `Papers.arxiv_2511_02053.integral_norm_sq_empNormalOpOnFunc_le`:
  Lemma B.1, almost-sure uniform and second-moment bounds for
  $\xi(\boldsymbol{\varphi}; \mathbf{X})$ and $B_M \boldsymbol{\varphi}$.

## Source correspondence

* Appendix B, Lemma B.1, eqs. (1596)–(1599), and `\eqref{positive}`
  (line 1631): `stateNormalOpOnFunc`, `trajNormalOpOnFunc`, `empNormalOpOnFunc`,
  `norm_trajNormalOpOnFunc_le`, `norm_empNormalOpOnFunc_le`,
  `integral_norm_sq_trajNormalOpOnFunc_le`, `integral_norm_sq_empNormalOpOnFunc_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_02053

/-! ### Empirical Normal Operators and Lemma B.1 -/

section EmpiricalOperators

private lemma norm_avg_sq_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E) :
    ‖((s.card : ℝ)⁻¹) • ∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  by_cases hs : s = ∅
  · subst hs; simp
  · have hc : (0 : ℝ) < s.card :=
      Nat.cast_pos.2 (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), mul_pow]
    have h1 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
      calc ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
        _ = (∑ i ∈ s, (1 : ℝ) * ‖f i‖) ^ 2 := by simp
        _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
        _ = (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by simp
    calc ((s.card : ℝ)⁻¹) ^ 2 * ‖∑ i ∈ s, f i‖ ^ 2
        ≤ ((s.card : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖f i‖ ^ 2 := by
          rw [sq, ← mul_assoc, mul_assoc (s.card : ℝ)⁻¹, inv_mul_cancel₀ hc.ne', mul_one]

variable {d N₁ N₂ : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Single-state empirical normal operator mapping $\boldsymbol{\varphi} : \mathrm{SpeciesPair}
\to \mathbb{R} \to \mathbb{R}$ to $\prod_{p,q} \mathcal{H}_{K^{pq}}$. -/
noncomputable def stateNormalOpOnFunc (φ : SpeciesPair → ℝ → ℝ) (X : StateVec d N₁ N₂) :
    ProdRKHS H :=
  WithLp.toLp 2 fun pq ↦ ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ •
    ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
      if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
        (∑ i'' : AgentIdx N₁ N₂,
          φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
            inner ℝ (dispVec X i i') (dispVec X i i'')) •
          extendZeroKer H pq (pairDist X i i')
      else 0

/-- Unfolding equation for `stateNormalOpOnFunc`. -/
theorem stateNormalOpOnFunc_def (φ : SpeciesPair → ℝ → ℝ) (X : StateVec d N₁ N₂) :
    stateNormalOpOnFunc H φ X =
      WithLp.toLp 2 fun pq ↦ ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ •
        ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ i'' : AgentIdx N₁ N₂,
              φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'')) •
              extendZeroKer H pq (pairDist X i i')
          else 0 := by
  unfold stateNormalOpOnFunc; rfl

/-- Componentwise evaluation of `stateNormalOpOnFunc` at species pair `pq`. -/
theorem stateNormalOpOnFunc_apply (φ : SpeciesPair → ℝ → ℝ) (X : StateVec d N₁ N₂)
    (pq : SpeciesPair) :
    stateNormalOpOnFunc H φ X pq =
      ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ •
        ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ i'' : AgentIdx N₁ N₂,
              φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'')) •
              extendZeroKer H pq (pairDist X i i')
          else 0 := by
  unfold stateNormalOpOnFunc; rfl

/-- Single-trajectory empirical normal operator
$\xi(\boldsymbol{\varphi}; \mathbf{X}^{(1,\dots,L)})$
averaging `stateNormalOpOnFunc` across $L$ observation times (`\eqref{positive}`, line 1631). -/
noncomputable def trajNormalOpOnFunc {L : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (Xtraj : Fin L → StateVec d N₁ N₂) : ProdRKHS H :=
  ((L : ℝ)⁻¹) • ∑ l : Fin L, stateNormalOpOnFunc H φ (Xtraj l)

/-- Unfolding equation for `trajNormalOpOnFunc`. -/
theorem trajNormalOpOnFunc_def {L : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (Xtraj : Fin L → StateVec d N₁ N₂) :
    trajNormalOpOnFunc H φ Xtraj =
      ((L : ℝ)⁻¹) • ∑ l : Fin L, stateNormalOpOnFunc H φ (Xtraj l) := by
  unfold trajNormalOpOnFunc; rfl

/-- Componentwise evaluation of `trajNormalOpOnFunc` at species pair `pq`. -/
theorem trajNormalOpOnFunc_apply {L : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (Xtraj : Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    trajNormalOpOnFunc H φ Xtraj pq =
      ((L : ℝ)⁻¹) • ∑ l : Fin L, stateNormalOpOnFunc H φ (Xtraj l) pq := by
  unfold trajNormalOpOnFunc; simp

/-- Multi-trajectory empirical normal operator
$B_M \boldsymbol{\varphi} = \frac{1}{M}\sum_{m=1}^M \xi(\boldsymbol{\varphi}; \mathbf{X}^{(m)})$
for general kernel functions $\boldsymbol{\varphi}$ (`\eqref{positive}`). -/
noncomputable def empNormalOpOnFunc {M L : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) : ProdRKHS H :=
  ((M : ℝ)⁻¹) • ∑ m : Fin M, trajNormalOpOnFunc H φ (Xdata m)

/-- Unfolding equation for `empNormalOpOnFunc`. -/
theorem empNormalOpOnFunc_def {M L : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    empNormalOpOnFunc H φ Xdata =
      ((M : ℝ)⁻¹) • ∑ m : Fin M, trajNormalOpOnFunc H φ (Xdata m) := by
  unfold empNormalOpOnFunc; rfl

/-- Componentwise evaluation of `empNormalOpOnFunc` at species pair `pq`. -/
theorem empNormalOpOnFunc_apply {M L : ℕ} (φ : SpeciesPair → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) :
    empNormalOpOnFunc H φ Xdata pq =
      ((M : ℝ)⁻¹) • ∑ m : Fin M, trajNormalOpOnFunc H φ (Xdata m) pq := by
  unfold empNormalOpOnFunc; simp

variable {H}

private lemma abs_inner_dispVec_le' (hR : 0 ≤ R)
    {X : StateVec d N₁ N₂} (hX : ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (i i' i'' : AgentIdx N₁ N₂) :
    |inner ℝ (dispVec X i i') (dispVec X i i'')| ≤ R ^ 2 := by
  calc _ ≤ ‖dispVec X i i'‖ * ‖dispVec X i i''‖ := abs_real_inner_le_norm _ _
    _ = pairDist X i i' * pairDist X i i'' := by rw [pairDist_def, pairDist_def]
    _ ≤ R * R := mul_le_mul (hX i i').2 (hX i i'').2 (hX i i'').1 hR
    _ = R ^ 2 := (sq R).symm

private lemma inv_totalAgents_sq_mul_sq (hN0 : totalAgents N₁ N₂ ≠ 0) :
    ((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * (totalAgents N₁ N₂ : ℝ) ^ 2 = 1 := by
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  rw [← mul_pow, inv_mul_cancel₀ hN_pos.ne', one_pow]

private lemma norm_stateNormalOpOnFunc_le_two (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {φ : SpeciesPair → ℝ → ℝ}
    (hbdd : ∀ pq, BddAbove ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R))
    {X : StateVec d N₁ N₂} (hX : ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    ‖stateNormalOpOnFunc H φ X‖ ≤ 2 * maxKappa κ * supNorm R φ * R ^ 2 := by
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hsup : 0 ≤ supNorm R φ := supNorm_nonneg hR hbdd
  rw [PiLp.norm_eq_of_L2]
  have hcomp (pq : SpeciesPair) :
      ‖stateNormalOpOnFunc H φ X pq‖ ≤ maxKappa κ * supNorm R φ * R ^ 2 := by
    by_cases hN0 : totalAgents N₁ N₂ = 0
    · simp only [stateNormalOpOnFunc_apply, hN0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, inv_zero, zero_smul, norm_zero]
      positivity
    · have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
      have hκ_nn : 0 ≤ κ pq := ((hasBoundedKernel_def H κ).1 hκ pq ⟨0, le_rfl, hR⟩).1
      rw [stateNormalOpOnFunc_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum_le :
          ‖∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
              (∑ i'' : AgentIdx N₁ N₂,
                φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                  inner ℝ (dispVec X i i') (dispVec X i i'')) •
                extendZeroKer H pq (pairDist X i i')
            else 0‖ ≤ (totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * supNorm R φ * R ^ 2) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
          ((totalAgents N₁ N₂ : ℝ) ^ 2 * (supNorm R φ * R ^ 2 * κ pq)) fun i _ ↦ ?_).trans ?_)
        · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
            ((totalAgents N₁ N₂ : ℝ) * (supNorm R φ * R ^ 2 * κ pq)) fun i' _ ↦ ?_).trans_eq ?_)
          · split_ifs
            · rw [norm_smul, Real.norm_eq_abs]
              have hinner : |∑ i'' : AgentIdx N₁ N₂,
                  φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                    inner ℝ (dispVec X i i') (dispVec X i i'')| ≤
                  (totalAgents N₁ N₂ : ℝ) * (supNorm R φ * R ^ 2) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_card_nsmul Finset.univ _ (supNorm R φ * R ^ 2)
                    fun i'' _ ↦ ?_).trans_eq ?_)
                · rw [abs_mul]
                  exact mul_le_mul (abs_apply_le_supNorm hbdd _ (hX i i''))
                    (abs_inner_dispVec_le' hR hX i i' i'') (abs_nonneg _) hsup
                · rw [Finset.card_univ, card_agentIdx, nsmul_eq_mul]
              exact (mul_le_mul hinner (norm_extendZeroKer_le hR hκ pq _) (norm_nonneg _)
                (by positivity)).trans_eq (by ring)
            · rw [norm_zero]; positivity
          · rw [Finset.card_univ, card_agentIdx, nsmul_eq_mul]; ring
        · rw [Finset.card_univ, card_agentIdx, nsmul_eq_mul]
          have hle := le_maxKappa κ pq
          have hnn : 0 ≤ (totalAgents N₁ N₂ : ℝ) ^ 3 * (supNorm R φ * R ^ 2) := by positivity
          calc (totalAgents N₁ N₂ : ℝ) *
                ((totalAgents N₁ N₂ : ℝ) ^ 2 * (supNorm R φ * R ^ 2 * κ pq))
              = (totalAgents N₁ N₂ : ℝ) ^ 3 * (supNorm R φ * R ^ 2) * κ pq := by ring
            _ ≤ (totalAgents N₁ N₂ : ℝ) ^ 3 * (supNorm R φ * R ^ 2) * maxKappa κ :=
                mul_le_mul_of_nonneg_left hle hnn
            _ = (totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * supNorm R φ * R ^ 2) := by ring
      calc ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ * _
          ≤ ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ *
              ((totalAgents N₁ N₂ : ℝ) ^ 3 * (maxKappa κ * supNorm R φ * R ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = maxKappa κ * supNorm R φ * R ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hN_pos.ne'), one_mul]
  have hcard : (∑ _pq : SpeciesPair, (maxKappa κ * supNorm R φ * R ^ 2) ^ 2) =
      (2 * maxKappa κ * supNorm R φ * R ^ 2) ^ 2 := by
    simp [Fintype.card_prod]; ring
  calc Real.sqrt (∑ pq : SpeciesPair, ‖stateNormalOpOnFunc H φ X pq‖ ^ 2)
      ≤ Real.sqrt (∑ _pq : SpeciesPair, (maxKappa κ * supNorm R φ * R ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum (s := (Finset.univ : Finset SpeciesPair))
          fun pq _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp pq) 2)
    _ = 2 * maxKappa κ * supNorm R φ * R ^ 2 := by rw [hcard, Real.sqrt_sq (by positivity)]

/-- **Lemma B.1 (`\label{varinequality}`, single-trajectory uniform bound)**:
$\|\xi(\boldsymbol{\varphi}; \mathbf{X})\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}} \le
8 \kappa_{\max} \|\boldsymbol{\varphi}\|_\infty R^2$. -/
theorem norm_trajNormalOpOnFunc_le {L : ℕ} (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {φ : SpeciesPair → ℝ → ℝ}
    (hbdd : ∀ pq, BddAbove ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R))
    {Xtraj : Fin L → StateVec d N₁ N₂}
    (hX : ∀ l i i', pairDist (Xtraj l) i i' ∈ Set.Icc (0 : ℝ) R) :
    ‖trajNormalOpOnFunc H φ Xtraj‖ ≤ 8 * maxKappa κ * supNorm R φ * R ^ 2 := by
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hsup : 0 ≤ supNorm R φ := supNorm_nonneg hR hbdd
  by_cases hL0 : L = 0
  · subst hL0
    simp only [trajNormalOpOnFunc_def, Nat.cast_zero, inv_zero, zero_smul, norm_zero]; positivity
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL0)
    rw [trajNormalOpOnFunc_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL_pos.le)]
    calc (L : ℝ)⁻¹ * ‖∑ l : Fin L, stateNormalOpOnFunc H φ (Xtraj l)‖
        ≤ (L : ℝ)⁻¹ * ∑ l : Fin L, ‖stateNormalOpOnFunc H φ (Xtraj l)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hL_pos.le)
      _ ≤ (L : ℝ)⁻¹ * ∑ _l : Fin L, 2 * maxKappa κ * supNorm R φ * R ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ ↦ norm_stateNormalOpOnFunc_le_two hR hκ hbdd (hX l))
            (inv_nonneg.2 hL_pos.le)
      _ = 2 * maxKappa κ * supNorm R φ * R ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne']
      _ ≤ 8 * maxKappa κ * supNorm R φ * R ^ 2 := by
          have hnn : 0 ≤ maxKappa κ * supNorm R φ * R ^ 2 := by positivity
          nlinarith

/-- **Lemma B.1 (`\label{varinequality}`, empirical uniform bound)**:
$\|B_M \boldsymbol{\varphi}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}} \le
8 \kappa_{\max} \|\boldsymbol{\varphi}\|_\infty R^2$. -/
theorem norm_empNormalOpOnFunc_le {M L : ℕ} (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {φ : SpeciesPair → ℝ → ℝ}
    (hbdd : ∀ pq, BddAbove ((fun r ↦ |φ pq r|) '' Set.Icc (0 : ℝ) R))
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂}
    (hX : ∀ m l i i', pairDist (Xdata m l) i i' ∈ Set.Icc (0 : ℝ) R) :
    ‖empNormalOpOnFunc H φ Xdata‖ ≤ 8 * maxKappa κ * supNorm R φ * R ^ 2 := by
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hsup : 0 ≤ supNorm R φ := supNorm_nonneg hR hbdd
  by_cases hM0 : M = 0
  · subst hM0
    simp only [empNormalOpOnFunc_def, Nat.cast_zero, inv_zero, zero_smul, norm_zero]; positivity
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM0)
    rw [empNormalOpOnFunc_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le)]
    calc (M : ℝ)⁻¹ * ‖∑ m : Fin M, trajNormalOpOnFunc H φ (Xdata m)‖
        ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, ‖trajNormalOpOnFunc H φ (Xdata m)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hM_pos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, 8 * maxKappa κ * supNorm R φ * R ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ norm_trajNormalOpOnFunc_le hR hκ hbdd (hX m))
            (inv_nonneg.2 hM_pos.le)
      _ = 8 * maxKappa κ * supNorm R φ * R ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne']

private lemma inner_stateNormalOpOnFunc_left (ψ : ProdRKHS H)
    (φ : SpeciesPair → ℝ → ℝ) (X : StateVec d N₁ N₂) :
    ⟪ψ, stateNormalOpOnFunc H φ X⟫_ℝ =
      ((totalAgents N₁ N₂ : ℝ)⁻¹) * ∑ i : AgentIdx N₁ N₂,
        inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i) (interactionForce φ X i) := by
  rw [PiLp.inner_apply]
  let f (i i' : AgentIdx N₁ N₂) : ℝ := ∑ i'' : AgentIdx N₁ N₂,
    prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
      φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
      inner ℝ (dispVec X i i') (dispVec X i i'')
  have hterm (pq : SpeciesPair) :
      ⟪ψ pq, stateNormalOpOnFunc H φ X pq⟫_ℝ = ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ *
        ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then f i i' else 0 := by
    rw [stateNormalOpOnFunc_apply, inner_smul_right, inner_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    split_ifs with h
    · rw [inner_smul_right, inner_extendZeroKer_right, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i'' _ ↦ ?_
      rw [h.1, h.2, show (pq.1, pq.2) = pq from rfl, prodRKHSExtendZero_apply]; ring
    · simp
  simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hswap : (∑ a : Fin 2, ∑ b : Fin 2, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
        if agentSpecies i = a ∧ agentSpecies i' = b then f i i' else 0) =
      ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂, f i i' := by
    calc _ = ∑ a : Fin 2, ∑ i : AgentIdx N₁ N₂, ∑ b : Fin 2, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = a ∧ agentSpecies i' = b then f i i' else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : AgentIdx N₁ N₂, ∑ a : Fin 2, ∑ b : Fin 2, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = a ∧ agentSpecies i' = b then f i i' else 0 := Finset.sum_comm
      _ = ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂, f i i' := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc (∑ a : Fin 2, ∑ b : Fin 2, ∑ i' : AgentIdx N₁ N₂,
              if agentSpecies i = a ∧ agentSpecies i' = b then f i i' else 0)
            = ∑ a : Fin 2, ∑ i' : AgentIdx N₁ N₂, ∑ b : Fin 2,
                if agentSpecies i = a ∧ agentSpecies i' = b then f i i' else 0 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i' : AgentIdx N₁ N₂, ∑ a : Fin 2, ∑ b : Fin 2,
                if agentSpecies i = a ∧ agentSpecies i' = b then f i i' else 0 := Finset.sum_comm
          _ = ∑ i' : AgentIdx N₁ N₂, f i i' := by
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              generalize ha : agentSpecies i = a; generalize hb : agentSpecies i' = b
              fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  rw [hswap]
  have hrhs (i : AgentIdx N₁ N₂) :
      inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i) (interactionForce φ X i) =
        ((totalAgents N₁ N₂ : ℝ)⁻¹ * (totalAgents N₁ N₂ : ℝ)⁻¹) *
          ∑ i' : AgentIdx N₁ N₂, f i i' := by
    simp only [interactionForce_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      sum_inner, inner_sum, Finset.mul_sum, f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset (AgentIdx N₁ N₂)) = _) fun i' _ ↦
      Finset.sum_congr (rfl : (Finset.univ : Finset (AgentIdx N₁ N₂)) = _) fun i'' _ ↦ ?_
    rw [real_inner_comm]; ring
  simp_rw [hrhs, ← Finset.mul_sum]; ring

private lemma norm_sq_stateNormalOpOnFunc_le (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (φ : SpeciesPair → ℝ → ℝ) {X : StateVec d N₁ N₂}
    (hX : ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    ‖stateNormalOpOnFunc H φ X‖ ^ 2 ≤ maxKappa κ ^ 2 * R ^ 2 *
      ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖ ^ 2) := by
  by_cases hN0 : totalAgents N₁ N₂ = 0
  · have hzero : stateNormalOpOnFunc H φ X = 0 :=
      WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ by simp [stateNormalOpOnFunc_apply, hN0])
    rw [hzero]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
    set ψ := stateNormalOpOnFunc H φ X
    have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
    have hforce_le (i : AgentIdx N₁ N₂) :
        ‖interactionForce (prodRKHSExtendZero ψ) X i‖ ≤ maxKappa κ * ‖ψ‖ * R := by
      simp only [interactionForce_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le)]
      have hsum : ‖∑ i' : AgentIdx N₁ N₂,
            prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') •
              dispVec X i i'‖ ≤ (totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖ψ‖ * R) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
          (maxKappa κ * ‖ψ‖ * R) fun i' _ ↦ ?_).trans_eq ?_)
        · rw [norm_smul, Real.norm_eq_abs, prodRKHSExtendZero_apply, ← pairDist_def]
          exact mul_le_mul ((abs_extendZero_le hR hκ _ _ _).trans
              (mul_le_mul (le_maxKappa κ _) (PiLp.norm_apply_le ψ _) (norm_nonneg _) hkmax))
            (hX i i').2 (pairDist_nonneg X i i') (mul_nonneg hkmax (norm_nonneg ψ))
        · rw [Finset.card_univ, card_agentIdx, nsmul_eq_mul]
      calc (totalAgents N₁ N₂ : ℝ)⁻¹ * _
          ≤ (totalAgents N₁ N₂ : ℝ)⁻¹ * ((totalAgents N₁ N₂ : ℝ) * (maxKappa κ * ‖ψ‖ * R)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN_pos.le)
        _ = maxKappa κ * ‖ψ‖ * R := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    have hψ_sq : ‖ψ‖ ^ 2 ≤ (maxKappa κ * ‖ψ‖ * R) *
        ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖) := by
      rw [← real_inner_self_eq_norm_sq, inner_stateNormalOpOnFunc_left]
      calc (totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂,
            inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i) (interactionForce φ X i)
          ≤ (totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂,
              (maxKappa κ * ‖ψ‖ * R) * ‖interactionForce φ X i‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              (abs_real_inner_le_norm _ _).trans' (le_abs_self _) |>.trans
                (mul_le_mul_of_nonneg_right (hforce_le i) (norm_nonneg _)))
              (inv_nonneg.2 hN_pos.le)
        _ = (maxKappa κ * ‖ψ‖ * R) *
              ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖) := by
            rw [← Finset.mul_sum]; ring
    have hcs : ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖) ^ 2 ≤
        (totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖ ^ 2 := by
      have havg := norm_avg_sq_le (Finset.univ : Finset (AgentIdx N₁ N₂))
        (fun i ↦ ‖interactionForce φ X i‖)
      simp_rw [norm_norm] at havg
      rwa [Finset.card_univ, card_agentIdx, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hN_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))] at havg
    by_cases hψ0 : ‖ψ‖ = 0
    · rw [hψ0, sq, zero_mul]; positivity
    · have hlin : ‖ψ‖ ≤ (maxKappa κ * R) *
          ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖) := by
        have h2 : ‖ψ‖ * ‖ψ‖ ≤ ‖ψ‖ * ((maxKappa κ * R) *
            ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖)) := by
          linarith [show ‖ψ‖ ^ 2 = ‖ψ‖ * ‖ψ‖ from sq _,
            show (maxKappa κ * ‖ψ‖ * R) * ((totalAgents N₁ N₂ : ℝ)⁻¹ *
              ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖) =
              ‖ψ‖ * ((maxKappa κ * R) * ((totalAgents N₁ N₂ : ℝ)⁻¹ *
                ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖)) by ring]
        exact le_of_mul_le_mul_left h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hψ0))
      calc ‖ψ‖ ^ 2 ≤ ((maxKappa κ * R) *
            ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlin 2
        _ ≤ (maxKappa κ * R) ^ 2 *
              ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖ ^ 2) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = maxKappa κ ^ 2 * R ^ 2 *
              ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖ ^ 2) := by
            ring

private lemma integrable_interactionForce_norm_sq
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq))
    {C : ℝ} (hφ_bdd : ∀ pq r, |φ pq r| ≤ C) (i : AgentIdx N₁ N₂) :
    Integrable (fun X : StateVec d N₁ N₂ ↦ ‖interactionForce φ X i‖ ^ 2) ρ := by
  by_cases hN0 : totalAgents N₁ N₂ = 0
  · have hzero : (fun X : StateVec d N₁ N₂ ↦ ‖interactionForce φ X i‖ ^ 2) = 0 := by
      ext X; simp [interactionForce_apply, hN0]
    rw [hzero]; exact integrable_zero _ _ _
  · have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
    have hmeas : Measurable (fun X : StateVec d N₁ N₂ ↦ interactionForce φ X i) := by
      simp_rw [interactionForce_apply]
      refine Measurable.const_smul
        (Finset.measurable_sum (Finset.univ : Finset (AgentIdx N₁ N₂)) fun i' _ ↦ ?_)
        ((totalAgents N₁ N₂ : ℝ)⁻¹)
      exact ((hφ_meas _).comp (measurable_pairDist i i')).smul (measurable_dispVec i i')
    refine Integrable.of_bound (hmeas.norm.pow_const 2).aestronglyMeasurable
      ((max 0 C * R) ^ 2) ?_
    filter_upwards [hsupp] with X hX
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum : ‖∑ i' : AgentIdx N₁ N₂,
          φ (agentSpecies i, agentSpecies i') (pairDist X i i') • dispVec X i i'‖ ≤
          (totalAgents N₁ N₂ : ℝ) * (max 0 C * R) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
        (max 0 C * R) fun i' _ ↦ ?_).trans_eq ?_)
      · rw [norm_smul, Real.norm_eq_abs, ← pairDist_def]
        exact mul_le_mul ((hφ_bdd _ _).trans (le_max_right 0 C)) (hX i i').2
          (pairDist_nonneg X i i') (le_max_left 0 C)
      · rw [Finset.card_univ, card_agentIdx, nsmul_eq_mul]
    simp only [interactionForce_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le),
      mul_pow]
    calc ((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * _ ^ 2
        ≤ ((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * ((totalAgents N₁ N₂ : ℝ) * (max 0 C * R)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (sq_nonneg _)
      _ = (((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * (totalAgents N₁ N₂ : ℝ) ^ 2) *
            (max 0 C * R) ^ 2 := by ring
      _ = max 0 C ^ 2 * R ^ 2 := by rw [inv_totalAgents_sq_mul_sq hN0, one_mul]; ring

private lemma stateL2NormSq_interactionForce_func_le_two_weighted
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq))
    {C : ℝ} (hφ_bdd : ∀ pq r, |φ pq r| ≤ C) :
    stateL2NormSq ρ (fun X ↦ interactionForce φ X) ≤ 2 * weightedL2NormSq ρ φ := by
  have hN0 : totalAgents N₁ N₂ ≠ 0 := by rw [totalAgents_def]; omega
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have hint_sp (pq : SpeciesPair) (i : AgentIdx N₁ N₂) :
      Integrable (fun X : StateVec d N₁ N₂ ↦ ‖speciesComponentForce pq (φ pq) X i‖ ^ 2) ρ := by
    have hmeas : Measurable (fun X : StateVec d N₁ N₂ ↦ speciesComponentForce pq (φ pq) X i) := by
      simp_rw [speciesComponentForce_apply]
      split_ifs
      · refine Measurable.const_smul
          (Finset.measurable_sum (Finset.univ : Finset (AgentIdx N₁ N₂)) fun i' _ ↦ ?_)
          ((totalAgents N₁ N₂ : ℝ)⁻¹)
        split_ifs
        · exact ((hφ_meas pq).comp (measurable_pairDist i i')).smul (measurable_dispVec i i')
        · exact measurable_const
      · exact measurable_const
    refine Integrable.of_bound (hmeas.norm.pow_const 2).aestronglyMeasurable
      ((max 0 C * R) ^ 2) ?_
    filter_upwards [hsupp] with X hX
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hi : agentSpecies i = pq.1
    · simp only [speciesComponentForce_apply, hi, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le), mul_pow]
      have hsum : ‖∑ i' : AgentIdx N₁ N₂,
            if agentSpecies i' = pq.2 then φ pq (pairDist X i i') • dispVec X i i' else 0‖ ≤
            (totalAgents N₁ N₂ : ℝ) * (max 0 C * R) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _
          (max 0 C * R) fun i' _ ↦ ?_).trans_eq ?_)
        · split_ifs
          · rw [norm_smul, Real.norm_eq_abs, ← pairDist_def]
            exact mul_le_mul ((hφ_bdd _ _).trans (le_max_right 0 C)) (hX i i').2
              (pairDist_nonneg X i i') (le_max_left 0 C)
          · rw [norm_zero]; exact mul_nonneg (le_max_left 0 C) hR
        · rw [Finset.card_univ, card_agentIdx, nsmul_eq_mul]
      calc ((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * _ ^ 2
          ≤ ((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * ((totalAgents N₁ N₂ : ℝ) * (max 0 C * R)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (sq_nonneg _)
        _ = (((totalAgents N₁ N₂ : ℝ)⁻¹) ^ 2 * (totalAgents N₁ N₂ : ℝ) ^ 2) *
              (max 0 C * R) ^ 2 := by ring
        _ = max 0 C ^ 2 * R ^ 2 := by rw [inv_totalAgents_sq_mul_sq hN0, one_mul]; ring
    · simp [speciesComponentForce_apply, hi, sq_nonneg]
  have hpt (X : StateVec d N₁ N₂) (i : AgentIdx N₁ N₂) :
      ‖interactionForce φ X i‖ ^ 2 ≤
        2 * ∑ pq : SpeciesPair, ‖speciesComponentForce pq (φ pq) X i‖ ^ 2 := by
    let F0 := speciesComponentForce (agentSpecies i, 0) (φ (agentSpecies i, 0)) X i
    let F1 := speciesComponentForce (agentSpecies i, 1) (φ (agentSpecies i, 1)) X i
    have hsplit : interactionForce φ X i = F0 + F1 := by
      rw [interactionForce_eq_sum_speciesComponentForce, Finset.sum_apply, Fintype.sum_prod_type]
      rcases i with i | i <;> simp [F0, F1, speciesComponentForce_apply]
    have htwo : ‖interactionForce φ X i‖ ^ 2 ≤ 2 * (‖F0‖ ^ 2 + ‖F1‖ ^ 2) := by
      rw [hsplit]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le F0 F1) 2
      nlinarith [sq_nonneg (‖F0‖ - ‖F1‖)]
    refine htwo.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rcases i with i | i <;> simp [F0, F1, Fintype.sum_prod_type, Fin.sum_univ_two,
      speciesComponentForce_apply]
  have h1 : stateL2NormSq ρ (fun X ↦ interactionForce φ X) ≤
      2 * ∑ pq : SpeciesPair, stateL2NormSq ρ (speciesComponentForce pq (φ pq)) := by
    simp only [stateL2NormSq_def, stateL2Inner_def, real_inner_self_eq_norm_sq]
    have hsum_int :
        (∑ i : AgentIdx N₁ N₂, ∫ X, ‖interactionForce φ X i‖ ^ 2 ∂ρ) ≤
          ∑ i : AgentIdx N₁ N₂, ∫ X,
            2 * ∑ pq : SpeciesPair, ‖speciesComponentForce pq (φ pq) X i‖ ^ 2 ∂ρ :=
      Finset.sum_le_sum fun i _ ↦ integral_mono
        (integrable_interactionForce_norm_sq hsupp hφ_meas hφ_bdd i)
        ((integrable_finsetSum Finset.univ fun pq _ ↦ hint_sp pq i).const_mul 2)
        fun X ↦ hpt X i
    calc ((totalAgents N₁ N₂ : ℝ)⁻¹) * _
        ≤ ((totalAgents N₁ N₂ : ℝ)⁻¹) *
            ∑ i : AgentIdx N₁ N₂, ∫ X,
              2 * ∑ pq : SpeciesPair, ‖speciesComponentForce pq (φ pq) X i‖ ^ 2 ∂ρ :=
          mul_le_mul_of_nonneg_left hsum_int (inv_nonneg.2 hN_pos.le)
      _ = 2 * ∑ pq : SpeciesPair,
            ((totalAgents N₁ N₂ : ℝ)⁻¹) *
              ∑ i : AgentIdx N₁ N₂, ∫ X, ‖speciesComponentForce pq (φ pq) X i‖ ^ 2 ∂ρ := by
          simp_rw [integral_const_mul,
            integral_finsetSum Finset.univ (fun pq _ ↦ hint_sp pq _), ← Finset.mul_sum]
          rw [Finset.sum_comm]; ring
  rw [weightedL2NormSq_def]
  refine h1.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := (Finset.univ : Finset SpeciesPair)) fun pq _ ↦ ?_) zero_le_two)
  have hle1 : ((totalAgents N₁ N₂ - 1 : ℝ) / (totalAgents N₁ N₂ : ℝ)) ≤ 1 := by
    rw [div_le_one hN_pos]; linarith
  exact (stateL2NormSq_speciesComponentForce_le hN₁ hN₂ pq (hφ_meas pq)
    (integrable_sq_weightedPairDistMeasure hsupp pq (hφ_meas pq) (hφ_bdd pq))).trans
    ((mul_le_mul_of_nonneg_right hle1 (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq (one_mul _))

private lemma stronglyMeasurable_stateNormalOpOnFunc_comp (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq)) (pq : SpeciesPair) :
    StronglyMeasurable (fun X : StateVec d N₁ N₂ ↦ stateNormalOpOnFunc H φ X pq) := by
  simp_rw [stateNormalOpOnFunc_apply]
  have hker_meas : StronglyMeasurable (extendZeroKer H pq) :=
    stronglyMeasurable_extendZeroKer hR hker_cont pq
  have hsum_meas : StronglyMeasurable
      (fun X : StateVec d N₁ N₂ ↦ ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
        if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          (∑ i'' : AgentIdx N₁ N₂,
            φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
              inner ℝ (dispVec X i i') (dispVec X i i'')) •
            extendZeroKer H pq (pairDist X i i')
        else 0) := by
    refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (AgentIdx N₁ N₂)) fun i _ ↦
      Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (AgentIdx N₁ N₂)) fun i' _ ↦ ?_
    split_ifs
    · refine StronglyMeasurable.smul ?_ (hker_meas.comp_measurable (measurable_pairDist i i'))
      refine (Finset.measurable_sum Finset.univ fun i'' _ ↦ ?_).stronglyMeasurable
      exact ((hφ_meas _).comp (measurable_pairDist i i'')).mul
        ((Continuous.inner continuous_fst continuous_snd).measurable.comp
          ((measurable_dispVec i i').prodMk (measurable_dispVec i i'')))
    · exact stronglyMeasurable_const
  exact hsum_meas.const_smul _

/-- Strong measurability of `stateNormalOpOnFunc H φ` as a `ProdRKHS H`-valued function of the
particle state vector for measurable kernel functions `φ`. -/
theorem stronglyMeasurable_stateNormalOpOnFunc (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq)) :
    StronglyMeasurable (stateNormalOpOnFunc (d := d) (N₁ := N₁) (N₂ := N₂) H φ) := by
  have hcont (pq : SpeciesPair) : Continuous (PiLp.single 2 pq : H pq → ProdRKHS H) := by
    refine Isometry.continuous (isometry_iff_dist_eq.2 fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, Finset.sum_eq_single pq]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have heq : stateNormalOpOnFunc (d := d) (N₁ := N₁) (N₂ := N₂) H φ =
      fun X ↦ ∑ pq : SpeciesPair, PiLp.single 2 pq (stateNormalOpOnFunc H φ X pq) := by
    ext1 X
    refine WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq' ↦ ?_)
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single pq']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun pq _ ↦
    (hcont pq).comp_stronglyMeasurable
      (stronglyMeasurable_stateNormalOpOnFunc_comp hR hker_cont hφ_meas pq)

omit [∀ pq, InnerProductSpace ℝ (H pq)] [∀ pq, CompleteSpace (H pq)] in
private lemma measurable_norm_sq_of_stronglyMeasurable {α : Type*} [MeasurableSpace α]
    {f : α → ProdRKHS H} (hf : ∀ pq : SpeciesPair, StronglyMeasurable (fun x ↦ f x pq)) :
    Measurable (fun x ↦ ‖f x‖ ^ 2) := by
  have heq : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ pq : SpeciesPair, ‖f x pq‖ ^ 2 := by
    ext x; rw [PiLp.norm_sq_eq_of_L2]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun pq _ ↦
    ((continuous_pow 2).comp_stronglyMeasurable (hf pq).norm).measurable

omit [∀ pq, InnerProductSpace ℝ (H pq)] [∀ pq, CompleteSpace (H pq)] in
private lemma aestronglyMeasurable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ProdRKHS H} (hf : ∀ pq : SpeciesPair, AEStronglyMeasurable (fun x ↦ f x pq) μ) :
    AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 2) μ := by
  have heq : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ pq : SpeciesPair, ‖f x pq‖ ^ 2 := by
    ext x; rw [PiLp.norm_sq_eq_of_L2]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun pq _ ↦
    (continuous_pow 2).comp_aestronglyMeasurable (hf pq).norm

private lemma integrable_norm_sq_stateNormalOpOnFunc (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq))
    {C : ℝ} (hφ_bdd : ∀ pq r, |φ pq r| ≤ C) :
    Integrable (fun X : StateVec d N₁ N₂ ↦ ‖stateNormalOpOnFunc H φ X‖ ^ 2) ρ := by
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hbdd := bddAbove_abs_of_le (R := R) fun pq r _ ↦ hφ_bdd pq r
  have hsup : 0 ≤ supNorm R φ := supNorm_nonneg hR hbdd
  have hmeas_sq : Measurable (fun X : StateVec d N₁ N₂ ↦ ‖stateNormalOpOnFunc H φ X‖ ^ 2) :=
    measurable_norm_sq_of_stronglyMeasurable (H := H)
      (stronglyMeasurable_stateNormalOpOnFunc_comp (d := d) (N₁ := N₁) (N₂ := N₂) (H := H)
        hR hker_cont hφ_meas)
  refine Integrable.of_bound hmeas_sq.aestronglyMeasurable
    ((2 * maxKappa κ * supNorm R φ * R ^ 2) ^ 2) ?_
  filter_upwards [hsupp] with X hX
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_stateNormalOpOnFunc_le_two hR hκ hbdd hX) 2

private lemma integral_norm_sq_stateNormalOpOnFunc_le
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq))
    {C : ℝ} (hφ_bdd : ∀ pq r, |φ pq r| ≤ C) :
    ∫ X, ‖stateNormalOpOnFunc H φ X‖ ^ 2 ∂ρ ≤
      2 * Real.sqrt 2 * weightedL2NormSq ρ φ * maxKappa κ ^ 2 * R ^ 2 := by
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hint_f := integrable_interactionForce_norm_sq hsupp hφ_meas hφ_bdd
  have h1 : ∫ X, ‖stateNormalOpOnFunc H φ X‖ ^ 2 ∂ρ ≤
      maxKappa κ ^ 2 * R ^ 2 * stateL2NormSq ρ (fun X ↦ interactionForce φ X) := by
    calc _ ≤ ∫ X, maxKappa κ ^ 2 * R ^ 2 *
          ((totalAgents N₁ N₂ : ℝ)⁻¹ * ∑ i : AgentIdx N₁ N₂, ‖interactionForce φ X i‖ ^ 2) ∂ρ :=
          integral_mono_ae
            (integrable_norm_sq_stateNormalOpOnFunc hR hker_cont hκ hsupp hφ_meas hφ_bdd)
            (((integrable_finsetSum Finset.univ fun i _ ↦ hint_f i).const_mul _).const_mul _)
            (hsupp.mono fun X hX ↦ norm_sq_stateNormalOpOnFunc_le hR hκ φ hX)
      _ = maxKappa κ ^ 2 * R ^ 2 * stateL2NormSq ρ (fun X ↦ interactionForce φ X) := by
          simp only [stateL2NormSq_def, stateL2Inner_def, real_inner_self_eq_norm_sq,
            integral_const_mul]
          congr 2; exact integral_finsetSum Finset.univ fun i _ ↦ hint_f i
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (stateL2NormSq_interactionForce_func_le_two_weighted hN₁ hN₂ hR hsupp hφ_meas hφ_bdd)
    (by positivity))
  have hwl_nn : 0 ≤ weightedL2NormSq ρ φ := by
    rw [weightedL2NormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsqrt2 : (2 : ℝ) ≤ 2 * Real.sqrt 2 := by
    nlinarith [Real.one_le_sqrt.2 (by norm_num : (1 : ℝ) ≤ 2)]
  calc ∫ X, ‖stateNormalOpOnFunc H φ X‖ ^ 2 ∂ρ
      ≤ maxKappa κ ^ 2 * R ^ 2 * (2 * weightedL2NormSq ρ φ) := h2
    _ = 2 * weightedL2NormSq ρ φ * maxKappa κ ^ 2 * R ^ 2 := by ring
    _ ≤ 2 * Real.sqrt 2 * weightedL2NormSq ρ φ * maxKappa κ ^ 2 * R ^ 2 := by
        have hnn : 0 ≤ weightedL2NormSq ρ φ * maxKappa κ ^ 2 * R ^ 2 := by positivity
        nlinarith

private lemma sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure' s μ f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurableSet_all_pairDist_mem_Icc (R : ℝ) :
    MeasurableSet {X : StateVec d N₁ N₂ | ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} := by
  have heq : {X : StateVec d N₁ N₂ | ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} =
      ⋂ (i : AgentIdx N₁ N₂) (i' : AgentIdx N₁ N₂),
        (fun X ↦ pairDist X i i') ⁻¹' Set.Icc (0 : ℝ) R := by ext X; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun i' ↦
    measurableSet_Icc.preimage (measurable_pairDist i i')

private lemma ae_pairDist_mem_Icc_of_hasLaw {L : ℕ}
    {μ₀ : Measure (StateVec d N₁ N₂)}
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xtraj : Ω → Fin L → StateVec d N₁ N₂}
    (hlaw : ∀ l, HasLaw (fun ω ↦ Xtraj ω l) (μ₀.map (traj l)) P) :
    (∀ l : Fin L, ∀ᵐ X ∂(μ₀.map (traj l)), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) ∧
      (∀ᵐ ω ∂P, ∀ l : Fin L, ∀ i i', pairDist (Xtraj ω l) i i' ∈ Set.Icc (0 : ℝ) R) := by
  have hsupp_l (l : Fin L) :
      ∀ᵐ X ∂(μ₀.map (traj l)), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R := by
    have h1 : (trajStateMeasure μ₀ traj)
        {X | ¬ ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} = 0 := hsupp
    rw [trajStateMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L)),
      sum_measure_apply, Finset.sum_eq_zero_iff] at h1
    exact h1 l (Finset.mem_univ l)
  refine ⟨hsupp_l, ae_all_iff.2 fun l ↦ ?_⟩
  have h1 := hsupp_l l
  rwa [← (hlaw l).map_eq,
    ae_map_iff (hlaw l).aemeasurable (measurableSet_all_pairDist_mem_Icc R)] at h1

/-- **Lemma B.1 (`\label{varinequality}`, single-trajectory second-moment bound)**:
$\mathbb{E}\|\xi(\boldsymbol{\varphi}; \mathbf{X})\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}}^2 \le
2\sqrt{2} \|\boldsymbol{\varphi}\|_{L^2(\tilde\rho_T^L)}^2 \kappa_{\max}^2 R^2$. -/
theorem integral_norm_sq_trajNormalOpOnFunc_le {L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq))
    {C : ℝ} (hφ_bdd : ∀ pq r, |φ pq r| ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtraj : Ω → Fin L → StateVec d N₁ N₂}
    (hlaw : ∀ l, HasLaw (fun ω ↦ Xtraj ω l) (μ₀.map (traj l)) P) :
    ∫ ω, ‖trajNormalOpOnFunc H φ (Xtraj ω)‖ ^ 2 ∂P ≤
      2 * Real.sqrt 2 * weightedL2NormSq (trajStateMeasure μ₀ traj) φ *
        maxKappa κ ^ 2 * R ^ 2 := by
  have : NeZero L := ⟨hL.ne'⟩
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajStateMeasure htraj
  have hcomp_meas := stronglyMeasurable_stateNormalOpOnFunc_comp (d := d) (N₁ := N₁) (N₂ := N₂)
    (H := H) hR hker_cont hφ_meas
  have hmeas_sq : Measurable (fun X : StateVec d N₁ N₂ ↦ ‖stateNormalOpOnFunc H φ X‖ ^ 2) :=
    measurable_norm_sq_of_stronglyMeasurable (H := H) hcomp_meas
  obtain ⟨hsupp_l, hae_all⟩ := ae_pairDist_mem_Icc_of_hasLaw hsupp hlaw
  have hint_l (l : Fin L) :
      Integrable (fun ω ↦ ‖stateNormalOpOnFunc H φ (Xtraj ω l)‖ ^ 2) P := by
    have h_map_int : Integrable (fun X ↦ ‖stateNormalOpOnFunc H φ X‖ ^ 2) (μ₀.map (traj l)) :=
      integrable_norm_sq_stateNormalOpOnFunc hR hker_cont hκ (hsupp_l l) hφ_meas hφ_bdd
    rw [← (hlaw l).map_eq] at h_map_int
    exact (integrable_map_measure h_map_int.aestronglyMeasurable (hlaw l).aemeasurable).1 h_map_int
  have hmeas_lhs :
      AEStronglyMeasurable (fun ω ↦ ‖trajNormalOpOnFunc H φ (Xtraj ω)‖ ^ 2) P := by
    refine aestronglyMeasurable_norm_sq (H := H) fun pq ↦ ?_
    simp_rw [trajNormalOpOnFunc_apply]
    exact (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin L)) fun l _ ↦
      (hcomp_meas pq).aestronglyMeasurable.comp_aemeasurable (hlaw l).aemeasurable).const_smul
      ((L : ℝ)⁻¹)
  calc ∫ ω, ‖trajNormalOpOnFunc H φ (Xtraj ω)‖ ^ 2 ∂P
      ≤ ∫ ω, ((L : ℝ)⁻¹ * ∑ l : Fin L, ‖stateNormalOpOnFunc H φ (Xtraj ω l)‖ ^ 2) ∂P := by
        refine integral_mono (Integrable.of_bound hmeas_lhs
          ((8 * maxKappa κ * supNorm R φ * R ^ 2) ^ 2) ?_)
          ((integrable_finsetSum Finset.univ fun l _ ↦ hint_l l).const_mul _)
          (fun ω ↦ by
            simpa [trajNormalOpOnFunc_def] using norm_avg_sq_le (Finset.univ : Finset (Fin L))
              (fun l ↦ stateNormalOpOnFunc H φ (Xtraj ω l)))
        filter_upwards [hae_all] with ω hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_trajNormalOpOnFunc_le hR hκ (bddAbove_abs_of_le fun pq r _ ↦ hφ_bdd pq r) hω) 2
    _ = ((L : ℝ)⁻¹) * ∑ l : Fin L, ∫ X, ‖stateNormalOpOnFunc H φ X‖ ^ 2 ∂(μ₀.map (traj l)) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← (hlaw l).map_eq, integral_map (hlaw l).aemeasurable hmeas_sq.aestronglyMeasurable]
    _ = ∫ X, ‖stateNormalOpOnFunc H φ X‖ ^ 2 ∂(trajStateMeasure μ₀ traj) := by
        rw [trajStateMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, smul_eq_mul,
          integral_finset_sum_measure' Finset.univ _ _ fun l _ ↦
            integrable_norm_sq_stateNormalOpOnFunc hR hker_cont hκ (hsupp_l l) hφ_meas hφ_bdd]
    _ ≤ 2 * Real.sqrt 2 * weightedL2NormSq (trajStateMeasure μ₀ traj) φ *
          maxKappa κ ^ 2 * R ^ 2 :=
        integral_norm_sq_stateNormalOpOnFunc_le hN₁ hN₂ hR hker_cont hκ hsupp hφ_meas hφ_bdd

/-- **Lemma B.1 (`\label{varinequality}`, second-moment bound)**:
$\mathbb{E}\|B_M \boldsymbol{\varphi}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}}^2 \le
2\sqrt{2} \|\boldsymbol{\varphi}\|_{L^2(\tilde\rho_T^L)}^2 \kappa_{\max}^2 R^2$. -/
theorem integral_norm_sq_empNormalOpOnFunc_le {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {φ : SpeciesPair → ℝ → ℝ} (hφ_meas : ∀ pq, Measurable (φ pq))
    {C : ℝ} (hφ_bdd : ∀ pq r, |φ pq r| ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hlaw : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P) :
    ∫ ω, ‖empNormalOpOnFunc H φ (fun m ↦ Xdata m ω)‖ ^ 2 ∂P ≤
      2 * Real.sqrt 2 * weightedL2NormSq (trajStateMeasure μ₀ traj) φ *
        maxKappa κ ^ 2 * R ^ 2 := by
  have : NeZero L := ⟨hL.ne'⟩
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajStateMeasure htraj
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hbdd := bddAbove_abs_of_le (R := R) fun pq r _ ↦ hφ_bdd pq r
  have hcomp_meas := stronglyMeasurable_stateNormalOpOnFunc_comp (d := d) (N₁ := N₁) (N₂ := N₂)
    (H := H) hR hker_cont hφ_meas
  have hcomp_m (m : Fin M) (pq : SpeciesPair) :
      AEStronglyMeasurable (fun ω ↦ trajNormalOpOnFunc H φ (Xdata m ω) pq) P := by
    simp_rw [trajNormalOpOnFunc_apply]
    exact (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin L)) fun l _ ↦
      (hcomp_meas pq).aestronglyMeasurable.comp_aemeasurable (hlaw m l).aemeasurable).const_smul
      ((L : ℝ)⁻¹)
  have hae_m (m : Fin M) :
      ∀ᵐ ω ∂P, ‖trajNormalOpOnFunc H φ (Xdata m ω)‖ ≤ 8 * maxKappa κ * supNorm R φ * R ^ 2 := by
    filter_upwards [(ae_pairDist_mem_Icc_of_hasLaw hsupp (hlaw m)).2] with ω hω
    exact norm_trajNormalOpOnFunc_le hR hκ hbdd hω
  have hint_m (m : Fin M) :
      Integrable (fun ω ↦ ‖trajNormalOpOnFunc H φ (Xdata m ω)‖ ^ 2) P :=
    Integrable.of_bound (aestronglyMeasurable_norm_sq (H := H) (hcomp_m m))
      ((8 * maxKappa κ * supNorm R φ * R ^ 2) ^ 2)
      ((hae_m m).mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hmeas_lhs :
      AEStronglyMeasurable (fun ω ↦ ‖empNormalOpOnFunc H φ (fun m ↦ Xdata m ω)‖ ^ 2) P := by
    refine aestronglyMeasurable_norm_sq (H := H) fun pq ↦ ?_
    simp_rw [empNormalOpOnFunc_apply]
    exact (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin M)) fun m _ ↦
      hcomp_m m pq).const_smul ((M : ℝ)⁻¹)
  have hint_lhs : Integrable (fun ω ↦ ‖empNormalOpOnFunc H φ (fun m ↦ Xdata m ω)‖ ^ 2) P :=
    Integrable.of_bound hmeas_lhs ((8 * maxKappa κ * supNorm R φ * R ^ 2) ^ 2)
      ((ae_all_iff.2 fun m ↦ (ae_pairDist_mem_Icc_of_hasLaw hsupp (hlaw m)).2).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_empNormalOpOnFunc_le hR hκ hbdd fun m l i i' ↦ hω m l i i') 2)
  calc ∫ ω, ‖empNormalOpOnFunc H φ (fun m ↦ Xdata m ω)‖ ^ 2 ∂P
      ≤ ∫ ω, ((M : ℝ)⁻¹ * ∑ m : Fin M, ‖trajNormalOpOnFunc H φ (Xdata m ω)‖ ^ 2) ∂P :=
        integral_mono hint_lhs ((integrable_finsetSum Finset.univ fun m _ ↦ hint_m m).const_mul _)
          fun ω ↦ by
            simpa [empNormalOpOnFunc_def] using norm_avg_sq_le (Finset.univ : Finset (Fin M))
              (fun m ↦ trajNormalOpOnFunc H φ (Xdata m ω))
    _ = ((M : ℝ)⁻¹) * ∑ m : Fin M, ∫ ω, ‖trajNormalOpOnFunc H φ (Xdata m ω)‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
    _ ≤ ((M : ℝ)⁻¹) * ∑ _m : Fin M,
          2 * Real.sqrt 2 * weightedL2NormSq (trajStateMeasure μ₀ traj) φ *
            maxKappa κ ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
          integral_norm_sq_trajNormalOpOnFunc_le hN₁ hN₂ hR hL hker_cont hκ htraj hsupp hφ_meas
            hφ_bdd (hlaw m)) (inv_nonneg.2 hM_pos.le)
    _ = 2 * Real.sqrt 2 * weightedL2NormSq (trajStateMeasure μ₀ traj) φ *
          maxKappa κ ^ 2 * R ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne']

end EmpiricalOperators

/-- Any real RKHS over $[0, R]$ with continuous reproducing kernel map $r \mapsto K_r$ is
second-countable (separable): the $\mathbb{Q}$-span of $\{K_r : r \in D\}$ for a countable dense
subset $D \subseteq [0, R]$ is countable and dense. -/
theorem secondCountableTopology_of_continuous_rkhsKer {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [RKHS ℝ E (Set.Icc (0 : ℝ) R) ℝ]
    (hker_cont : Continuous (fun r : Set.Icc (0 : ℝ) R ↦ RKHS.scalarKer E r)) :
    SecondCountableTopology E := by
  have hsep : TopologicalSpace.SeparableSpace E := by
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) R)
    let fK : D → E := fun r ↦ RKHS.scalarKer E (r : Set.Icc (0 : ℝ) R)
    have hspan_dense : Dense (Submodule.span ℝ (Set.range fK) : Set E) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
        Submodule.eq_bot_iff]
      intro g hg
      have hg_D : ∀ r ∈ D, g r = 0 := by
        intro r hr
        have hmem : RKHS.scalarKer E r ∈ Submodule.span ℝ (Set.range fK) :=
          Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
        have h0 : ⟪RKHS.scalarKer E r, g⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).1 hg _ hmem
        simpa [RKHS.inner_scalarKer_left] using h0
      have hcont_g : Continuous (fun r : Set.Icc (0 : ℝ) R ↦ g r) := by
        have h : Continuous (fun r : Set.Icc (0 : ℝ) R ↦ ⟪RKHS.scalarKer E r, g⟫_ℝ) :=
          hker_cont.inner continuous_const
        simpa [RKHS.inner_scalarKer_left] using h
      have hg_zero : ∀ r : Set.Icc (0 : ℝ) R, g r = 0 :=
        congrFun (hcont_g.ext_on hD_dense continuous_const hg_D)
      exact RKHS.ext fun r ↦ by simpa using hg_zero r
    let Qspan : Set E :=
      Set.range fun l : List (D × ℚ) ↦ (l.map fun p ↦ (p.2 : ℝ) • fK p.1).sum
    have hQ_count : Qspan.Countable := by
      have : Countable D := hD_count.to_subtype
      exact Set.countable_range _
    refine ⟨⟨Qspan, hQ_count, ?_⟩⟩
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨y, hy_dist, hy_span⟩ := Metric.dense_iff.1 hspan_dense x (ε / 2) (half_pos hε)
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy_span
    set M : ℝ := 1 + ∑ r ∈ c.support, ‖fK r‖
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ r ∈ c.support, ‖fK r‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    set η : ℝ := (ε / 2) / M
    have hη_pos : 0 < η := div_pos (half_pos hε) hM_pos
    have hex (r : D) : ∃ q : ℚ, |(q : ℝ) - c r| < η := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c r) hη_pos)
      exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    choose q hq using hex
    let z : E := ∑ r ∈ c.support, (q r : ℝ) • fK r
    have hz_mem : z ∈ Qspan := by
      refine ⟨c.support.toList.map fun r ↦ (r, q r), ?_⟩
      dsimp only
      rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    refine ⟨z, ?_, hz_mem⟩
    have hdiff_eq : z - (c.sum fun r a ↦ a • fK r) =
        ∑ r ∈ c.support, ((q r : ℝ) - c r) • fK r := by
      rw [Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
    have hzy : dist z (c.sum fun r a ↦ a • fK r) < ε / 2 := by
      rw [dist_eq_norm, hdiff_eq]
      calc ‖∑ r ∈ c.support, ((q r : ℝ) - c r) • fK r‖
          ≤ ∑ r ∈ c.support, ‖((q r : ℝ) - c r) • fK r‖ := norm_sum_le _ _
        _ = ∑ r ∈ c.support, |(q r : ℝ) - c r| * ‖fK r‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ r ∈ c.support, η * ‖fK r‖ :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hq r).le (norm_nonneg _)
        _ = η * ∑ r ∈ c.support, ‖fK r‖ := (Finset.mul_sum _ _ _).symm
        _ < η * M := mul_lt_mul_of_pos_left (by linarith) hη_pos
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM_pos.ne'
    calc dist z x
        ≤ dist z (c.sum fun r a ↦ a • fK r) +
          dist (c.sum fun r a ↦ a • fK r) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hzy hy_dist
      _ = ε := add_halves ε
  exact @UniformSpace.secondCountable_of_separable _ _ _ hsep

end Papers.arxiv_2511_02053
