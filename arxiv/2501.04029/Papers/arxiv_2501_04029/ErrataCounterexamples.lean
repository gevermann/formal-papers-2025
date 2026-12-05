module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marlies Pirner, "A consistent non-linear
   Fokker-Planck model for a gas mixture of polyatomic molecules", arXiv:2501.04029 (v1),
   https://arxiv.org/abs/2501.04029v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04029.MonoPolyMixture

import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples and Out-of-Equilibrium Non-Vacuity Witnesses

Concrete evaluations on strictly positive `KineticTheory.maxwellian` distributions on
`PhaseSpace 3 l` accompanying the formalization of Marlies Pirner, *"A consistent non-linear
Fokker-Planck model for a gas mixture of polyatomic molecules"*, `arXiv:2501.04029v1` (2024),
proved under standard Lean axioms: Section 2 (`counterexample_relax_missing_two`,
`counterexample_consistency_half_factor`), Section 3
(`counterexample_energyFlux_zero_not_eq_vel`), Section 4
(`counterexample_gamma_alpha_gt_one`, `counterexample_internal_balance_neg_lambda`),
Section 5 (`\label{sec6}`, `counterexample_htheorem_unweighted_pos`,
`counterexample_htheorem_unequal_dof_pos`, `counterexample_htheorem_monopoly_pos`,
`counterexample_htheorem_delta_eq_one`, `counterexample_htheorem_alpha_eq_one`,
`counterexample_assump_item4_5`), Section 6 (`\label{sec9}`,
`counterexample_sec9_contemp3_energy_nonconservation`), and out-of-equilibrium non-vacuity
(`nonvacuity_diatomic_mixture_out_of_equilibrium`,
`nonvacuity_monopoly_tempClosure_out_of_equilibrium`, and
`nonvacuity_monopoly_assump4_1_out_of_equilibrium`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04029

open MeasureTheory Real KineticTheory
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 0. Auxiliary vector, balance, flux, and Maxwellian dissipation lemmas -/

private lemma single0_ne_zero_ce :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp at h0

private lemma single0_sub_zero_norm_sq_ce :
    ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
  rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

private lemma single0_inner_neg_ce :
    ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      (0 : EuclideanSpace ℝ (Fin 3)) - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫ = -1 := by
  rw [zero_sub, inner_neg_right, real_inner_self_eq_norm_sq,
    ← sub_zero (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)), single0_sub_zero_norm_sq_ce]

private lemma maxwellian_bal_sum_ce {d l : ℕ} (hd : 0 < d) {n m Λ Θ Λ' Θ' : ℝ}
    (hn : 0 < n) (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    (hsum : (d : ℝ) * Λ' + (l : ℝ) * Θ' = (d : ℝ) * Λ + (l : ℝ) * Θ) :
    (d : ℝ) * Λ' + (l : ℝ) * Θ' =
      (d : ℝ) * transTemp m (maxwellian d l n m u Λ Θ) +
        (l : ℝ) * rotTemp m (maxwellian d l n m u Λ Θ) := by
  have hTt := transTemp_maxwellian (l := l) hd hn.ne' hm u hΛ hΘ
  rcases eq_or_ne l 0 with rfl | hl
  · rw [hTt]; simpa using hsum
  · rw [hTt, rotTemp_maxwellian (Nat.pos_of_ne_zero hl) hn.ne' hm u hΛ (hΘ.resolve_left hl),
      hsum]

private lemma maxwellian_bal_half_ce {d l : ℕ} (hd : 0 < d) {n m Λ Θ Λ' Θ' : ℝ}
    (hn : 0 < n) (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    (hsum : (d : ℝ) * Λ' + (l : ℝ) * Θ' = (d : ℝ) * Λ + (l : ℝ) * Θ) :
    ((d : ℝ) / 2) * numberDensity (maxwellian d l n m u Λ Θ) * Λ' =
      ((d : ℝ) / 2) * numberDensity (maxwellian d l n m u Λ Θ) *
          transTemp m (maxwellian d l n m u Λ Θ) +
        ((l : ℝ) / 2) * numberDensity (maxwellian d l n m u Λ Θ) *
          rotTemp m (maxwellian d l n m u Λ Θ) -
        ((l : ℝ) / 2) * numberDensity (maxwellian d l n m u Λ Θ) * Θ' :=
  (internalEnergyBalance_iff (by rw [numberDensity_maxwellian n hm u hΛ hΘ]; exact hn.ne')).mpr
    (maxwellian_bal_sum_ce hd hn hm u hΛ hΘ hsum)

private lemma maxwellian_props_ce (d l : ℕ) (hd : 0 < d) {n m Λ Θ Λ' Θ' : ℝ}
    (hn : 0 < n) (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    (hsum : (d : ℝ) * Λ' + (l : ℝ) * Θ' = (d : ℝ) * Λ + (l : ℝ) * Θ) :
    let M := maxwellian d l n m u Λ Θ
    (∀ w, 0 < M w) ∧ IsVelEntropyRegular M ∧ IsEtaEntropyRegular M ∧
      numberDensity M = n ∧ meanVelocity M = u ∧ meanInternal M = 0 ∧
      (d : ℝ) * Λ' + (l : ℝ) * Θ' = (d : ℝ) * transTemp m M + (l : ℝ) * rotTemp m M ∧
      ((d : ℝ) / 2) * numberDensity M * Λ' =
        ((d : ℝ) / 2) * numberDensity M * transTemp m M +
          ((l : ℝ) / 2) * numberDensity M * rotTemp m M - ((l : ℝ) / 2) * numberDensity M * Θ' :=
  ⟨maxwellian_pos hn hm u hΛ hΘ, isVelEntropyRegular_maxwellian hn hm u hΛ hΘ,
    isEtaEntropyRegular_maxwellian hn hm u hΛ hΘ, numberDensity_maxwellian n hm u hΛ hΘ,
    meanVelocity_maxwellian hn.ne' hm u hΛ hΘ, meanInternal_maxwellian n hm u Λ hΘ,
    maxwellian_bal_sum_ce hd hn hm u hΛ hΘ hsum, maxwellian_bal_half_ce hd hn hm u hΛ hΘ hsum⟩

private lemma energyFlux12_maxwellian_ce {d l₁ l₂ : ℕ} (hd : 0 < d) (c₁₂ : ℝ)
    {n₁ n₂ m₁ m₂ : ℝ} (hn₁ : 0 < n₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (u₁ u₂ u₁₂ : EuclideanSpace ℝ (Fin d)) {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁) (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂)
    (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂) :
    energyFlux12 c₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂ (numberDensity (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁))
        (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) =
      c₁₂ * n₂ * n₁ * (m₁ * ⟪u₁, u₁₂ - u₁⟫ + ((d : ℝ) * Λ₁₂ + (l₁ : ℝ) * Θ₁₂) -
        ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)) := by
  have hn₁_eq := numberDensity_maxwellian (d := d) (l := l₁) n₁ hm₁ u₁ hΛ₁ hΘ₁
  rw [energyFlux12_apply,
    integral_fpCollisionTerm_energy_centered c₁₂ _ hm₁ u₁₂ (by rw [hn₁_eq]; exact hn₁.ne') hΛ₁₂
      hΘ₁₂ (isVelFPRegular_maxwellian n₁ hm₁ u₁ hΛ₁ hΘ₁)
      (isEtaFPRegular_maxwellian n₁ hm₁ u₁ hΛ₁ hΘ₁) (by rw [hn₁_eq]; exact hn₁.ne')
      (meanInternal_maxwellian n₁ hm₁ u₁ Λ₁ hΘ₁),
    hn₁_eq, numberDensity_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂,
    meanVelocity_maxwellian hn₁.ne' hm₁ u₁ hΛ₁ hΘ₁,
    ← maxwellian_bal_sum_ce hd hn₁ hm₁ u₁ hΛ₁ hΘ₁ rfl]

private lemma energyFlux21_maxwellian_ce {d l₁ l₂ : ℕ} (hd : 0 < d) (c₂₁ : ℝ)
    {n₁ n₂ m₁ m₂ : ℝ} (hn₂ : 0 < n₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (u₁ u₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {Λ₁ Θ₁ Λ₂ Θ₂ Λ₂₁ Θ₂₁ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁) (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) :
    energyFlux21 c₂₁ m₂ u₂₁ Λ₂₁ Θ₂₁ (numberDensity (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂))
        (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) =
      c₂₁ * n₁ * n₂ * (m₂ * ⟪u₂, u₂₁ - u₂⟫ + ((d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁) -
        ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)) := by
  have hn₂_eq := numberDensity_maxwellian (d := d) (l := l₂) n₂ hm₂ u₂ hΛ₂ hΘ₂
  rw [energyFlux21_apply,
    integral_fpCollisionTerm_energy_centered c₂₁ _ hm₂ u₂₁ (by rw [hn₂_eq]; exact hn₂.ne') hΛ₂₁
      hΘ₂₁ (isVelFPRegular_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂)
      (isEtaFPRegular_maxwellian n₂ hm₂ u₂ hΛ₂ hΘ₂) (by rw [hn₂_eq]; exact hn₂.ne')
      (meanInternal_maxwellian n₂ hm₂ u₂ Λ₂ hΘ₂),
    hn₂_eq, numberDensity_maxwellian n₁ hm₁ u₁ hΛ₁ hΘ₁,
    meanVelocity_maxwellian hn₂.ne' hm₂ u₂ hΛ₂ hΘ₂,
    ← maxwellian_bal_sum_ce hd hn₂ hm₂ u₂ hΛ₂ hΘ₂ rfl]

private lemma oneSpeciesDissipation_eq_zero_maxwellian_ce {d l : ℕ} (hd : 0 < d)
    {n m Λ Θ : ℝ} (hn : 0 < n) (hm : 0 < m) (hΛ : 0 < Λ) (hΘΛ : l = 0 ∨ Λ = Θ)
    (u : EuclideanSpace ℝ (Fin d)) :
    oneSpeciesDissipation m n Λ Θ u (maxwellian d l n m u Λ Θ) = 0 := by
  have hΘ : l = 0 ∨ 0 < Θ := hΘΛ.imp_right fun h : Λ = Θ ↦ h ▸ hΛ
  have hTt := transTemp_maxwellian (l := l) hd hn.ne' hm u hΛ hΘ
  refine (oneSpeciesDissipation_eq_zero_iff hd hm hΛ hΘ u
    (isVelEntropyRegular_maxwellian hn hm u hΛ hΘ) (isEtaEntropyRegular_maxwellian hn hm u hΛ hΘ)
    (numberDensity_maxwellian n hm u hΛ hΘ) (meanVelocity_maxwellian hn.ne' hm u hΛ hΘ)
    (meanInternal_maxwellian n hm u Λ hΘ) (maxwellian_bal_sum_ce hd hn hm u hΛ hΘ rfl)).mpr
    ⟨rfl, ?_⟩
  rcases hΘΛ with rfl | h_eq
  · exact Or.inl rfl
  · rcases eq_or_ne l 0 with rfl | hl
    · exact Or.inl rfl
    · exact Or.inr ⟨h_eq, hTt.symm,
        (rotTemp_maxwellian (Nat.pos_of_ne_zero hl) hn.ne' hm u hΛ (h_eq ▸ hΛ)).symm⟩

private lemma interSpeciesDissipation_maxwellian_self_eq_ce {d l₁ l₂ : ℕ} (hd : 0 < d)
    (z c₁₂ c₂₁ : ℝ) {n₁ n₂ m₁ m₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₂₁ : ℝ} (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hT₁₂ : 0 < T₁₂) (hT₂₁ : 0 < T₂₁) :
    interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁ Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁
        (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) =
      (1 + z) * (c₁₂ * n₂ * ((d : ℝ) * n₁ * (1 - T₁₂ / Λ₁) + (l₁ : ℝ) * n₁ * (1 - T₁₂ / Θ₁)) +
        c₂₁ * n₁ * ((d : ℝ) * n₂ * (1 - T₂₁ / Λ₂) + (l₂ : ℝ) * n₂ * (1 - T₂₁ / Θ₂))) := by
  rw [interSpeciesDissipation_apply, totalTemp_interTemp12 (by omega) T₁₂,
    totalTemp_interTemp12 (by omega) T₂₁,
    pairDissipation_maxwellian_eq c₁₂ c₂₁ hn₁ hn₂ hm₁ hm₂ u₁ u₂ u₁₂ u₂₁
      hΛ₁ hΘ₁ hΛ₂ hΘ₂ hT₁₂ (Or.inr hT₁₂) hT₂₁ (Or.inr hT₂₁)]; ring

private lemma totalEntropyProduction_maxwellian_self_eq_ce {d l₁ l₂ : ℕ} (hd : 0 < d)
    (z c₁₁ c₂₂ c₁₂ c₂₁ : ℝ) {n₁ n₂ m₁ m₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (u₁ u₂ u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₂₁ : ℝ} (hΛ₁ : 0 < Λ₁) (hΘΛ₁ : l₁ = 0 ∨ Λ₁ = Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘΛ₂ : l₂ = 0 ∨ Λ₂ = Θ₂) :
    totalEntropyProduction z c₁₁ c₂₂ c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁
        Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁
        (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) =
      interSpeciesDissipation z c₁₂ c₂₁ n₁ n₂ m₁ m₂ u₁ u₂ u₁₂ u₂₁ Λ₁ Θ₁ Λ₂ Θ₂ T₁₂ T₁₂ T₂₁ T₂₁
        (maxwellian d l₁ n₁ m₁ u₁ Λ₁ Θ₁) (maxwellian d l₂ n₂ m₂ u₂ Λ₂ Θ₂) := by
  rw [totalEntropyProduction_apply,
    oneSpeciesDissipation_eq_zero_maxwellian_ce hd hn₁ hm₁ hΛ₁ hΘΛ₁ u₁,
    oneSpeciesDissipation_eq_zero_maxwellian_ce hd hn₂ hm₂ hΛ₂ hΘΛ₂ u₂]; ring

/-! ### 1. Section 2 moment and consistency evaluations (`\eqref{relax}` and energy exchange) -/

/-- On `d = 3, l = 2` with `M₁ = maxwellian 3 2 1 1 0 2 1` (`Λ₁ = 2, Θ₁ = 1, Λ₁₂ = Θ₁₂ = 1`),
the normalized internal second moment `(m₁ / l) ∫ ‖η‖² tempClosureRHS` equals `2`, whereas the
unweighted relaxation right-hand side without `2` equals `1`. -/
theorem counterexample_relax_missing_two :
    let M₁ : PhaseSpace 3 2 → ℝ := maxwellian 3 2 1 1 0 2 1
    let rhsMom := ((1 : ℝ) / 2) *
      (∫ w : PhaseSpace 3 2, ‖w.2‖ ^ 2 * tempClosureRHS 1 1 1 1 1 1 0 0 2 1 1 1 w)
    (∀ w, 0 < M₁ w) ∧ ((1 : ℝ) / 2) * (∫ w : PhaseSpace 3 2, ‖w.2‖ ^ 2 * M₁ w) = 1 * 1 ∧
      rhsMom = 2 ∧ rhsMom ≠ (1 * 1 / 1) * 1 * (2 - 1) + 1 * 1 * 1 * (totalTemp 3 2 1 1 - 1) := by
  intro M₁ rhsMom; dsimp only [M₁, rhsMom]
  have h := integral_eta_norm_sq_mul_maxwellian (d := 3) (l := 2) 1 zero_lt_one 0 zero_lt_two
    (Or.inr zero_lt_one)
  simp only [one_mul] at h
  have hT₁₂ : 0 < totalTemp 3 2 1 1 := by rw [totalTemp_apply]; norm_num
  have hint : ((1 : ℝ) / 2) *
      (∫ w : PhaseSpace 3 2, ‖w.2‖ ^ 2 * tempClosureRHS 1 1 1 1 1 1 0 0 2 1 1 1 w) = 2 := by
    rw [integral_eta_norm_sq_mul_tempClosureRHS (by decide : 0 < 3) 1 1 1 1 one_ne_zero
      zero_lt_one 0 0 zero_lt_two (Or.inr zero_lt_one) hT₁₂, totalTemp_apply]; norm_num
  exact ⟨maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_two (Or.inr zero_lt_one),
    by rw [h]; norm_num, hint, by rw [hint, totalTemp_apply]; norm_num⟩

/-- On `d = 3, l = 2` with `f₁ = maxwellian 3 2 1 1 0 1 1` and `Λ₁₂ = Θ₁₂ = 2`, the total
energy exchange integrals `(m₁ / 2) (‖v‖² + ‖η‖²)` against both `fpCollisionTerm` and
`tempClosureInter` equal `5`, whereas the `1 / 2`-prefactored energy difference expression
evaluates to `5 / 2`. -/
theorem counterexample_consistency_half_factor :
    let f₁ : PhaseSpace 3 2 → ℝ := maxwellian 3 2 1 1 0 1 1
    let E_fp := ∫ w : PhaseSpace 3 2, ((1 / 2 : ℝ) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
      fpCollisionTerm 1 1 1 0 2 2 1 f₁ w
    let E_tc := ∫ w : PhaseSpace 3 2, ((1 / 2 : ℝ) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
      tempClosureInter 1 1 (numberDensity f₁) 1 (meanVelocity f₁) 0 1 1 2 2 w
    (∀ w, 0 < f₁ w) ∧
      ((3 : ℝ) / 2) * numberDensity f₁ * 1 =
        ((3 : ℝ) / 2) * numberDensity f₁ * transTemp 1 f₁ +
          ((2 : ℝ) / 2) * numberDensity f₁ * rotTemp 1 f₁ - ((2 : ℝ) / 2) * numberDensity f₁ * 1 ∧
      E_fp = 5 ∧ E_tc = 5 ∧
      E_fp ≠ (1 / 2 : ℝ) * 1 * 1 * 1 * (3 * 2 + 2 * 2 - (3 * 1 + 2 * 1)) := by
  intro f₁ E_fp E_tc; dsimp only [f₁, E_fp, E_tc]
  obtain ⟨hf_pos, hfv, hfη, hn₁, hu₁, hη₁, -, hbal⟩ := maxwellian_props_ce 3 2 (by decide)
    zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one) (Λ' := 1) (Θ' := 1) rfl
  have hcons := consistency_total_energy_exchange (d := 3) (l := 2) (by decide) 1 1 zero_lt_one
    0 one_ne_zero zero_lt_two (Or.inr zero_lt_two) zero_lt_one (Or.inr zero_lt_one)
    hfv.fpRegular hfη.fpRegular (by rw [hn₁]; exact one_ne_zero) hη₁ hbal
  have heq₁ : (∫ w : PhaseSpace 3 2, ((1 / 2 : ℝ) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
      fpCollisionTerm 1 1 1 0 2 2 1 (maxwellian 3 2 1 1 0 1 1) w) = 5 := by
    rw [hcons.1, hn₁, hu₁, sub_zero, inner_zero_left]; norm_num
  have heq₂ : (∫ w : PhaseSpace 3 2, ((1 / 2 : ℝ) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
      tempClosureInter 1 1 (numberDensity (maxwellian 3 2 1 1 0 1 1)) 1
        (meanVelocity (maxwellian 3 2 1 1 0 1 1)) 0 1 1 2 2 w) = 5 := by
    rw [hcons.2, hn₁, hu₁, sub_zero, inner_zero_left]; norm_num
  exact ⟨hf_pos, hbal, heq₁, heq₂, by rw [heq₁]; norm_num⟩

/-! ### 2. Section 3 energy-flux vanishing evaluation (`consenergy` Remark) -/

/-- On `d = 3, l₁ = l₂ = 2` with `f₁ = maxwellian 3 2 1 1 (single 0 1) 1 1`,
`f₂ = maxwellian 3 2 1 1 0 1 1`, `c₁₂ = c₂₁ = ε = 1`, `α = 0 < 1`, `δ = 0 < 1`, and `γ = 1 > 0`,
all positive-temperature and parameter hypotheses hold and both `energyFlux12` and `energyFlux21`
vanish, yet `meanVelocity f₁ ≠ meanVelocity f₂`. -/
theorem counterexample_energyFlux_zero_not_eq_vel :
    let u₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let f₁ := maxwellian 3 2 1 1 u₁ 1 1; let f₂ := maxwellian 3 2 1 1 0 1 1
    let u₁₂ := interVel12 0 (meanVelocity f₁) (meanVelocity f₂)
    let u₂₁ := interVel21 1 1 1 0 (meanVelocity f₁) (meanVelocity f₂)
    let T₁₂ := interTemp12 3 2 0 1 5 5 (meanVelocity f₁) (meanVelocity f₂)
    let T₂₁ := interTemp21 3 2 1 1 0 0 1 5 5 (meanVelocity f₁) (meanVelocity f₂)
    (∀ w, 0 < f₁ w ∧ 0 < f₂ w) ∧
      ((0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 0 < T₁₂ ∧ 0 < T₂₁) ∧
      energyFlux12 1 1 u₁₂ T₁₂ T₁₂ (numberDensity f₁) f₁ f₂ = 0 ∧
      energyFlux21 1 1 u₂₁ T₂₁ T₂₁ (numberDensity f₂) f₁ f₂ = 0 ∧
      meanVelocity f₁ ≠ meanVelocity f₂ := by
  intro u₁ f₁ f₂ u₁₂ u₂₁ T₁₂ T₂₁
  have hu₁ : meanVelocity f₁ = u₁ :=
    meanVelocity_maxwellian one_ne_zero zero_lt_one u₁ zero_lt_one (Or.inr zero_lt_one)
  have hu₂ : meanVelocity f₂ = 0 :=
    meanVelocity_maxwellian one_ne_zero zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one)
  have hT₁₂ : T₁₂ = 6 / 5 := by
    dsimp only [T₁₂]; rw [hu₁, hu₂, interTemp12_apply, interEnergy12_apply,
      single0_sub_zero_norm_sq_ce]; norm_num
  have hT₂₁ : T₂₁ = 1 := by
    dsimp only [T₂₁]; rw [hu₁, hu₂, interTemp21_apply, interEnergy21_apply,
      single0_sub_zero_norm_sq_ce]; norm_num
  have hT₁₂_pos : 0 < T₁₂ := by rw [hT₁₂]; norm_num
  have hT₂₁_pos : 0 < T₂₁ := by rw [hT₂₁]; norm_num
  have hF₁₂ : energyFlux12 1 1 u₁₂ T₁₂ T₁₂ (numberDensity f₁) f₁ f₂ = 0 := by
    dsimp only [f₁, f₂]; rw [energyFlux12_maxwellian_ce (by decide) 1 zero_lt_one zero_lt_one
      zero_lt_one u₁ 0 u₁₂ zero_lt_one (Or.inr zero_lt_one) zero_lt_one (Or.inr zero_lt_one)
      hT₁₂_pos (Or.inr hT₁₂_pos), show u₁₂ - u₁ = 0 - u₁ by
        dsimp only [u₁₂]; rw [hu₁, hu₂, interVel12_sub_left, sub_zero, one_smul],
      single0_inner_neg_ce, hT₁₂]; norm_num
  have hF₂₁ : energyFlux21 1 1 u₂₁ T₂₁ T₂₁ (numberDensity f₂) f₁ f₂ = 0 := by
    dsimp only [f₁, f₂]; rw [energyFlux21_maxwellian_ce (by decide) 1 zero_lt_one zero_lt_one
      zero_lt_one u₁ 0 u₂₁ zero_lt_one (Or.inr zero_lt_one) zero_lt_one (Or.inr zero_lt_one)
      hT₂₁_pos (Or.inr hT₂₁_pos), inner_zero_left, hT₂₁]; norm_num
  exact ⟨fun w ↦ ⟨maxwellian_pos zero_lt_one zero_lt_one u₁ zero_lt_one (Or.inr zero_lt_one) w,
      maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one) w⟩,
    ⟨zero_lt_one, zero_lt_one, zero_lt_one, hT₁₂_pos, hT₂₁_pos⟩, hF₁₂, hF₂₁,
    by rw [hu₁, hu₂]; exact single0_ne_zero_ce⟩

/-! ### 3. Section 4 internal-energy positivity evaluations (`gamma`) -/

/-- On `d = 3, l₁ = l₂ = 2` with `f₁ = maxwellian 3 2 1 1 0 1 1`, `f₂ = maxwellian 3 2 1 1 0 4 4`,
`m₁ = m₂ = ε = 1`, `δ = 1 / 2`, `γ = 1 / 4` (`0 ≤ γ ≤ m₁ (1 - δ)`), and `α = 2`, the positivity
conditions excluding `0 ≤ α ≤ 1` hold while `interEnergy12 = -10 < 0`. -/
theorem counterexample_gamma_alpha_gt_one :
    let f₁ := maxwellian 3 2 1 1 0 1 1; let f₂ := maxwellian 3 2 1 1 0 4 4
    let E₁₂ := interEnergy12 2 (1 / 4) (3 * 1 + 2 * 1) (3 * 4 + 2 * 4)
      (meanVelocity f₁) (meanVelocity f₂)
    (∀ w, 0 < f₁ w ∧ 0 < f₂ w) ∧ ((0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 * (1 - 1 / 2)) ∧
      ((3 : ℝ) / 2) * numberDensity f₁ * 1 =
        ((3 : ℝ) / 2) * numberDensity f₁ * transTemp 1 f₁ +
          ((2 : ℝ) / 2) * numberDensity f₁ * rotTemp 1 f₁ - ((2 : ℝ) / 2) * numberDensity f₁ * 1 ∧
      ((3 : ℝ) / 2) * numberDensity f₂ * 4 =
        ((3 : ℝ) / 2) * numberDensity f₂ * transTemp 1 f₂ +
          ((2 : ℝ) / 2) * numberDensity f₂ * rotTemp 1 f₂ - ((2 : ℝ) / 2) * numberDensity f₂ * 4 ∧
      E₁₂ = -10 ∧ E₁₂ < 0 := by
  intro f₁ f₂ E₁₂; dsimp only [f₁, f₂, E₁₂]; have h4 : (0 : ℝ) < 4 := by norm_num
  have hval : interEnergy12 2 (1 / 4) (3 * 1 + 2 * 1) (3 * 4 + 2 * 4)
      (meanVelocity (maxwellian 3 2 1 1 0 1 1))
      (meanVelocity (maxwellian 3 2 1 1 0 4 4)) = -10 := by
    rw [meanVelocity_maxwellian one_ne_zero zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one),
      meanVelocity_maxwellian one_ne_zero zero_lt_one 0 h4 (Or.inr h4),
      interEnergy12_apply, sub_self, norm_zero]; norm_num
  exact ⟨fun w ↦ ⟨maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one) w,
      maxwellian_pos zero_lt_one zero_lt_one 0 h4 (Or.inr h4) w⟩, by norm_num,
    maxwellian_bal_half_ce (by decide) zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one)
      rfl,
    maxwellian_bal_half_ce (by decide) zero_lt_one zero_lt_one 0 h4 (Or.inr h4) rfl,
    hval, by rw [hval]; norm_num⟩

/-- On `d = 3, l = 2` with `f₁ = maxwellian 3 2 1 1 0 2 2` (`transTemp 1 f₁ = rotTemp 1 f₁ = 2`),
`Θ₁ = 6 > 0` and `Λ₁ = -2 / 3 < 0` satisfy the algebraic internal-energy balance while
`Λ₁ < 0`. -/
theorem counterexample_internal_balance_neg_lambda :
    let f₁ : PhaseSpace 3 2 → ℝ := maxwellian 3 2 1 1 0 2 2
    (∀ w, 0 < f₁ w) ∧ 0 < transTemp 1 f₁ ∧ 0 < rotTemp 1 f₁ ∧ (0 : ℝ) < 6 ∧
      ((3 : ℝ) / 2) * numberDensity f₁ * (-2 / 3) =
        ((3 : ℝ) / 2) * numberDensity f₁ * transTemp 1 f₁ +
          ((2 : ℝ) / 2) * numberDensity f₁ * rotTemp 1 f₁ - ((2 : ℝ) / 2) * numberDensity f₁ * 6 ∧
      0 < (3 : ℝ) * (-2 / 3) + (2 : ℝ) * 6 ∧ (-2 / 3 : ℝ) < 0 := by
  intro f₁; dsimp only [f₁]
  exact ⟨maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_two (Or.inr zero_lt_two),
    by rw [transTemp_maxwellian (by decide) one_ne_zero zero_lt_one 0 zero_lt_two
         (Or.inr zero_lt_two)]; norm_num,
    by rw [rotTemp_maxwellian (by decide) one_ne_zero zero_lt_one 0 zero_lt_two zero_lt_two]
       norm_num,
    by norm_num, maxwellian_bal_half_ce (by decide) zero_lt_one zero_lt_one 0 zero_lt_two
      (Or.inr zero_lt_two) (by norm_num), by norm_num, by norm_num⟩

/-! ### 4. Section 5 mixture H-theorem and `\label{assump}` evaluations -/

/-- On `d = 3, l₁ = l₂ = 2` with `f₁ = maxwellian 3 2 1 1 0 1 1` and
`f₂ = maxwellian 3 2 100 1 0 2 2` (`c₁₁ = c₂₂ = c₁₂ = c₂₁ = ε = Z₁ = Z₂ = 1`, `δ = α = 1 / 2`,
`γ = 1 / 4`), the unweighted eight-integral sum equals `245 > 0`, whereas the collision-weighted
functional `interSpeciesDissipation` equals `-200 < 0`. -/
theorem counterexample_htheorem_unweighted_pos :
    let f₁ := maxwellian 3 2 1 1 0 1 1; let f₂ := maxwellian 3 2 100 1 0 2 2
    let M₁₂ := maxwellian 3 2 1 1 0 (3 / 2) (3 / 2)
    let M₂₁ := maxwellian 3 2 100 1 0 (3 / 2) (3 / 2)
    let S₄ := (∫ w, fpVelDivOp ((3 / 2 : ℝ) / 1) M₁₂ f₁ w * Real.log (f₁ w)) +
      (∫ w, fpEtaDivOp ((3 / 2 : ℝ) / 1) M₁₂ f₁ w * Real.log (f₁ w)) +
      (∫ w, fpVelDivOp ((3 / 2 : ℝ) / 1) M₂₁ f₂ w * Real.log (f₂ w)) +
      (∫ w, fpEtaDivOp ((3 / 2 : ℝ) / 1) M₂₁ f₂ w * Real.log (f₂ w))
    (∀ w, 0 < f₁ w ∧ 0 < f₂ w) ∧ interTemp12 3 2 (1 / 2) (1 / 4) 5 10 0 0 = 3 / 2 ∧
      interTemp21 3 2 1 1 (1 / 2) (1 / 2) (1 / 4) 5 10 0 0 = 3 / 2 ∧ S₄ + S₄ = 245 ∧
      interSpeciesDissipation (3 / 5) 1 1 1 100 1 1 0 0 0 0 1 1 2 2 (3 / 2) (3 / 2)
          (3 / 2) (3 / 2) f₁ f₂ = -200 := by
  intro f₁ f₂ M₁₂ M₂₁ S₄; dsimp only [f₁, f₂, M₁₂, M₂₁, S₄]
  have h100 : (0 : ℝ) < 100 := by norm_num
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hp := pairDissipation_maxwellian_eq (d := 3) (l₁ := 2) (l₂ := 2) (1 / 100) 1 zero_lt_one
    h100 zero_lt_one zero_lt_one 0 0 0 0 zero_lt_one (Or.inr zero_lt_one) zero_lt_two
    (Or.inr zero_lt_two) h32 (Or.inr h32) h32 (Or.inr h32)
  rw [pairDissipation_apply] at hp
  refine ⟨fun w ↦ ⟨maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one) w,
      maxwellian_pos h100 zero_lt_one 0 zero_lt_two (Or.inr zero_lt_two) w⟩,
    by simp [interTemp12_apply, interEnergy12_apply]; norm_num,
    by simp [interTemp21_apply, interEnergy21_apply]; norm_num, by linarith, ?_⟩
  rw [interSpeciesDissipation_maxwellian_self_eq_ce (by decide) (3 / 5) 1 1 zero_lt_one h100
    zero_lt_one zero_lt_one 0 0 0 0 zero_lt_one (Or.inr zero_lt_one) zero_lt_two
    (Or.inr zero_lt_two) h32 h32]; norm_num

/-- On `d = 3, l₁ = 1, l₂ = 2` with `f₁ = maxwellian 3 1 1 1 0 10 10` and
`f₂ = maxwellian 3 2 1 1 0 9 9` (`c₁₁ = c₂₂ = c₁₂ = c₂₁ = ε = 1`, `δ = 3 / 4`, `γ = 1 / 8`,
`α = 1 / 2`), for all `z > 0` both `interSpeciesDissipation` and `totalEntropyProduction` equal
`(1 + z) / 36 > 0` under the internal-energy closure `interTemp12` / `interTemp21`. -/
theorem counterexample_htheorem_unequal_dof_pos {z : ℝ} (hz : 0 < z) :
    let f₁ := maxwellian 3 1 1 1 0 10 10; let f₂ := maxwellian 3 2 1 1 0 9 9
    let T₁₂ := interTemp12 3 1 (1 / 2) (1 / 8) 40 45 0 0
    let T₂₁ := interTemp21 3 2 1 1 (3 / 4) (1 / 2) (1 / 8) 40 45 0 0
    let I := interSpeciesDissipation z 1 1 1 1 1 1 0 0 0 0 10 10 9 9 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂
    let dH := totalEntropyProduction z 1 1 1 1 1 1 1 1 0 0 0 0 10 10 9 9 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂
    (∀ w, 0 < f₁ w) ∧ (∀ w, 0 < f₂ w) ∧ 0 < T₁₂ ∧ 0 < T₂₁ ∧
      ((1 / 8 : ℝ) = (1 / (1 + 1)) * 1 * (1 - 3 / 4) ∧
        max (1 / (1 + (1 : ℝ))) ((1 + 1 * (1 - (1 : ℝ) / 1)) / (1 + 1)) ≤ 3 / 4 ∧
        (1 : ℝ) * ((1 + 3) / (2 * 3 + 1 + 2)) ≤ 1 / 2) ∧
      I = (1 + z) / 36 ∧ 0 < I ∧ dH = (1 + z) / 36 ∧ 0 < dH := by
  intro f₁ f₂ T₁₂ T₂₁ I dH; dsimp only [f₁, f₂, I, dH]
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h9 : (0 : ℝ) < 9 := by norm_num
  have hT₁₂_eq : T₁₂ = 85 / 8 := by simp [T₁₂, interTemp12_apply, interEnergy12_apply]; norm_num
  have hT₂₁_eq : T₂₁ = 17 / 2 := by simp [T₂₁, interTemp21_apply, interEnergy21_apply]; norm_num
  have hT₁₂_pos : 0 < T₁₂ := by rw [hT₁₂_eq]; norm_num
  have hT₂₁_pos : 0 < T₂₁ := by rw [hT₂₁_eq]; norm_num
  have hI : interSpeciesDissipation z 1 1 1 1 1 1 0 0 0 0 10 10 9 9 T₁₂ T₁₂ T₂₁ T₂₁
      (maxwellian 3 1 1 1 0 10 10) (maxwellian 3 2 1 1 0 9 9) = (1 + z) / 36 := by
    rw [interSpeciesDissipation_maxwellian_self_eq_ce (by decide) z 1 1 zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one 0 0 0 0 h10 (Or.inr h10) h9 (Or.inr h9) hT₁₂_pos hT₂₁_pos,
      hT₁₂_eq, hT₂₁_eq]; ring
  have hH := (totalEntropyProduction_maxwellian_self_eq_ce (by decide) z 1 1 1 1 zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one 0 0 0 0 h10 (Or.inr rfl) h9 (Or.inr rfl)).trans hI
  have hpos_val : 0 < (1 + z) / 36 := by positivity
  exact ⟨maxwellian_pos zero_lt_one zero_lt_one 0 h10 (Or.inr h10),
    maxwellian_pos zero_lt_one zero_lt_one 0 h9 (Or.inr h9),
    hT₁₂_pos, hT₂₁_pos, by norm_num, hI, hI ▸ hpos_val, hH, hH ▸ hpos_val⟩

/-- Monoatomic–polyatomic specialization (`d = 3, l₁ = 0, l₂ = 2`): for
`f₁ = maxwellian 3 0 1 1 0 10 10` and `f₂ = maxwellian 3 2 1 1 0 7 7` (`δ = 3 / 4, γ = 1 / 8,
α = 1 / 2`), both `interSpeciesDissipation` and `totalEntropyProduction` under `interTemp12` /
`interTemp21` equal `(3 / 28) * (1 + z) > 0` for all `z > 0`. -/
theorem counterexample_htheorem_monopoly_pos {z : ℝ} (hz : 0 < z) :
    let f₁ := maxwellian 3 0 1 1 0 10 10; let f₂ := maxwellian 3 2 1 1 0 7 7
    let T₁₂ := interTemp12 3 0 (1 / 2) (1 / 8) 30 35 0 0
    let T₂₁ := interTemp21 3 2 1 1 (3 / 4) (1 / 2) (1 / 8) 30 35 0 0
    let I := interSpeciesDissipation z 1 1 1 1 1 1 0 0 0 0 10 10 7 7 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂
    let dH := totalEntropyProduction z 1 1 1 1 1 1 1 1 0 0 0 0 10 10 7 7 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂
    (∀ w, 0 < f₁ w) ∧ (∀ w, 0 < f₂ w) ∧ 0 < T₁₂ ∧ 0 < T₂₁ ∧
      ((1 / 8 : ℝ) = (1 / (1 + 1)) * 1 * (1 - 3 / 4) ∧
        (1 : ℝ) * ((0 + 3) / (2 * 3 + 0 + 2)) ≤ 1 / 2) ∧
      I = (3 / 28) * (1 + z) ∧ 0 < I ∧ dH = (3 / 28) * (1 + z) ∧ 0 < dH := by
  intro f₁ f₂ T₁₂ T₂₁ I dH; dsimp only [f₁, f₂, I, dH]
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h7 : (0 : ℝ) < 7 := by norm_num
  have hT₁₂_eq : T₁₂ = 65 / 6 := by simp [T₁₂, interTemp12_apply, interEnergy12_apply]; norm_num
  have hT₂₁_eq : T₂₁ = 13 / 2 := by simp [T₂₁, interTemp21_apply, interEnergy21_apply]; norm_num
  have hT₁₂_pos : 0 < T₁₂ := by rw [hT₁₂_eq]; norm_num
  have hT₂₁_pos : 0 < T₂₁ := by rw [hT₂₁_eq]; norm_num
  have hI : interSpeciesDissipation z 1 1 1 1 1 1 0 0 0 0 10 10 7 7 T₁₂ T₁₂ T₂₁ T₂₁
      (maxwellian 3 0 1 1 0 10 10) (maxwellian 3 2 1 1 0 7 7) = (3 / 28) * (1 + z) := by
    rw [interSpeciesDissipation_maxwellian_self_eq_ce (by decide) z 1 1 zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one 0 0 0 0 h10 (Or.inr h10) h7 (Or.inr h7) hT₁₂_pos hT₂₁_pos,
      hT₁₂_eq, hT₂₁_eq]; ring
  have hH := (totalEntropyProduction_maxwellian_self_eq_ce (by decide) z 1 1 1 1 zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one 0 0 0 0 h10 (Or.inl rfl) h7 (Or.inr rfl)).trans hI
  have hpos_val : 0 < (3 / 28) * (1 + z) := by positivity
  exact ⟨maxwellian_pos zero_lt_one zero_lt_one 0 h10 (Or.inr h10),
    maxwellian_pos zero_lt_one zero_lt_one 0 h7 (Or.inr h7),
    hT₁₂_pos, hT₂₁_pos, by norm_num, hI, hI ▸ hpos_val, hH, hH ▸ hpos_val⟩

/-- Boundary case `δ = 1`: on `d = 3, l = 2` with `f₁ = maxwellian 3 2 1 1 (single 0 1) 1 1`,
`f₂ = maxwellian 3 2 1 1 0 1 1`, `γ = 0`, `α = 1 / 2`, and `z = 3 / 5`, all non-strict parameter
bounds hold and both `interSpeciesDissipation` and `totalEntropyProduction` vanish while
`meanVelocity f₁ ≠ meanVelocity f₂`. -/
theorem counterexample_htheorem_delta_eq_one :
    let u₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let f₁ := maxwellian 3 2 1 1 u₁ 1 1; let f₂ := maxwellian 3 2 1 1 0 1 1
    let u₁₂ := interVel12 1 u₁ 0; let u₂₁ := interVel21 1 1 1 1 u₁ 0
    let T₁₂ := interTemp12 3 2 (1 / 2) 0 5 5 u₁ 0
    let T₂₁ := interTemp21 3 2 1 1 1 (1 / 2) 0 5 5 u₁ 0
    (∀ w, 0 < f₁ w ∧ 0 < f₂ w) ∧
      ((0 : ℝ) = (1 / (1 + 1)) * 1 * (1 - 1) ∧
        max (1 / (1 + (1 : ℝ))) ((1 + 1 * (1 - (1 : ℝ) / 1)) / (1 + 1)) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
      interSpeciesDissipation (3 / 5) 1 1 1 1 1 1 u₁ 0 u₁₂ u₂₁ 1 1 1 1 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ∧
      totalEntropyProduction (3 / 5) 1 1 1 1 1 1 1 1 u₁ 0 u₁₂ u₂₁ 1 1 1 1
          T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ∧ meanVelocity f₁ ≠ meanVelocity f₂ := by
  intro u₁ f₁ f₂ u₁₂ u₂₁ T₁₂ T₂₁; dsimp only [f₁, f₂]
  have hT₁₂_eq : T₁₂ = 1 := by simp [T₁₂, interTemp12_apply, interEnergy12_apply]; norm_num
  have hT₂₁_eq : T₂₁ = 1 := by simp [T₂₁, interTemp21_apply, interEnergy21_apply]; norm_num
  have hI : interSpeciesDissipation (3 / 5) 1 1 1 1 1 1 u₁ 0 u₁₂ u₂₁ 1 1 1 1 T₁₂ T₁₂ T₂₁ T₂₁
      (maxwellian 3 2 1 1 u₁ 1 1) (maxwellian 3 2 1 1 0 1 1) = 0 := by
    rw [hT₁₂_eq, hT₂₁_eq, interSpeciesDissipation_maxwellian_self_eq_ce (by decide) (3 / 5) 1 1
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one u₁ 0 u₁₂ u₂₁ zero_lt_one
      (Or.inr zero_lt_one) zero_lt_one (Or.inr zero_lt_one) zero_lt_one zero_lt_one]; norm_num
  have hH := (totalEntropyProduction_maxwellian_self_eq_ce (by decide) (3 / 5) 1 1 1 1
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one u₁ 0 u₁₂ u₂₁ zero_lt_one (Or.inr rfl)
    zero_lt_one (Or.inr rfl)).trans hI
  refine ⟨fun w ↦ ⟨maxwellian_pos zero_lt_one zero_lt_one u₁ zero_lt_one (Or.inr zero_lt_one) w,
      maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one) w⟩,
    by norm_num, hI, hH, ?_⟩
  rw [meanVelocity_maxwellian one_ne_zero zero_lt_one u₁ zero_lt_one (Or.inr zero_lt_one),
    meanVelocity_maxwellian one_ne_zero zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one)]
  exact single0_ne_zero_ce

/-- Boundary case `α = 1`: on `d = 3, l = 2` with `f₁ = maxwellian 3 2 1 1 0 1 1`,
`f₂ = maxwellian 3 2 1 1 0 2 2`, `δ = 1 / 2`, `γ = 1 / 4`, and `z = 3 / 5`, all non-strict
parameter bounds hold and both `interSpeciesDissipation` and `totalEntropyProduction` vanish while
`transTemp 1 f₁ ≠ transTemp 1 f₂`. -/
theorem counterexample_htheorem_alpha_eq_one :
    let f₁ := maxwellian 3 2 1 1 0 1 1; let f₂ := maxwellian 3 2 1 1 0 2 2
    let T₁₂ := interTemp12 3 2 1 (1 / 4) 5 10 0 0
    let T₂₁ := interTemp21 3 2 1 1 (1 / 2) 1 (1 / 4) 5 10 0 0
    (∀ w, 0 < f₁ w ∧ 0 < f₂ w) ∧
      ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) * ((2 + 3) / (2 * 3 + 2 + 2)) ≤ 1) ∧
      interSpeciesDissipation (3 / 5) 1 1 1 1 1 1 0 0 0 0 1 1 2 2 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ∧
      totalEntropyProduction (3 / 5) 1 1 1 1 1 1 1 1 0 0 0 0 1 1 2 2
          T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ = 0 ∧ transTemp 1 f₁ ≠ transTemp 1 f₂ := by
  intro f₁ f₂ T₁₂ T₂₁; dsimp only [f₁, f₂]
  have hT₁₂_eq : T₁₂ = 1 := by simp [T₁₂, interTemp12_apply, interEnergy12_apply]; norm_num
  have hT₂₁_eq : T₂₁ = 2 := by simp [T₂₁, interTemp21_apply, interEnergy21_apply]; norm_num
  have hI : interSpeciesDissipation (3 / 5) 1 1 1 1 1 1 0 0 0 0 1 1 2 2 T₁₂ T₁₂ T₂₁ T₂₁
      (maxwellian 3 2 1 1 0 1 1) (maxwellian 3 2 1 1 0 2 2) = 0 := by
    rw [hT₁₂_eq, hT₂₁_eq, interSpeciesDissipation_maxwellian_self_eq_ce (by decide) (3 / 5) 1 1
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0 0 0 0 zero_lt_one
      (Or.inr zero_lt_one) zero_lt_two (Or.inr zero_lt_two) zero_lt_one zero_lt_two]; norm_num
  have hH := (totalEntropyProduction_maxwellian_self_eq_ce (by decide) (3 / 5) 1 1 1 1
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one 0 0 0 0 zero_lt_one (Or.inr rfl)
    zero_lt_two (Or.inr rfl)).trans hI
  refine ⟨fun w ↦ ⟨maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one) w,
      maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_two (Or.inr zero_lt_two) w⟩,
    by norm_num, hI, hH, ?_⟩
  rw [transTemp_maxwellian (by decide) one_ne_zero zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one),
    transTemp_maxwellian (by decide) one_ne_zero zero_lt_one 0 zero_lt_two (Or.inr zero_lt_two)]
  norm_num

/-- Parameter evaluations showing that at `ε = 1, m₁ = 10, m₂ = 1, δ = 1 / 2, γ = 5 / 2`, the
`u₂₁`-centered quadratic coefficient equals `45 / 2 > 0`, and that at `d = 3, l₁ = 1, l₂ = 2,
Z₁ = 5, Z₂ = 4`, `(1 / Z₁) ((d + l₁) / d) ≠ (1 / Z₂) ((d + l₂) / d)`. -/
theorem counterexample_assump_item4_5 :
    (max (1 / (1 + (1 : ℝ))) ((1 + 1 * (1 - (10 : ℝ) / 1)) / (1 + 1)) ≤ 1 / 2 ∧
      (5 / 2 : ℝ) = (1 / (1 + 1)) * 10 * (1 - 1 / 2) ∧
      (1 : ℝ) * (1 - 1 / 2) ^ 2 * 1 ^ 2 * ((10 : ℝ) / 1) ^ 2 - 1 * 10 * (1 - 1 / 2) +
          1 * (5 / 2) = 45 / 2 ∧ 0 < (45 / 2 : ℝ)) ∧
    ((4 : ℝ) / 5 = ((3 : ℝ) + 1) / ((3 : ℝ) + 2) ∧
      (1 / (5 : ℝ)) * (((3 : ℝ) + 1) / 3) ≠ (1 / (4 : ℝ)) * (((3 : ℝ) + 2) / 3)) := by
  norm_num

/-! ### 5. Section 6 monoatomic–polyatomic temperature-closure evaluation -/

/-- On `d = 3, l₁ = 0, l₂ = 2` with `f₁ = maxwellian 3 0 1 1 0 2 1` (`transTemp 1 f₁ = 2`) and
`f₂ = maxwellian 3 2 1 1 0 1 1` (`c₁₂ = c₂₁ = ε = 1, α = δ = 1 / 2, γ = 0`), omitting the
factor `d = 3` in `3 * Λ₁₂ = α * transTemp 1 f₁ + (1 - α) * 5` yields
`energyFlux12 + energyFlux21 = -2 ≠ 0`. -/
theorem counterexample_sec9_contemp3_energy_nonconservation :
    let f₁ := maxwellian 3 0 1 1 0 2 1; let f₂ := maxwellian 3 2 1 1 0 1 1
    let F_sum := energyFlux12 1 1 0 (7 / 6) (7 / 6) (numberDensity f₁) f₁ f₂ +
      energyFlux21 1 1 0 (11 / 10) (11 / 10) (numberDensity f₂) f₁ f₂
    (∀ w, 0 < f₁ w) ∧ (∀ w, 0 < f₂ w) ∧
      (3 : ℝ) * (7 / 6) =
        (1 / 2) * transTemp 1 f₁ + (1 - 1 / 2) * (3 * 1 + 2 * 1) +
          0 * ‖meanVelocity f₁ - meanVelocity f₂‖ ^ 2 ∧
      (3 : ℝ) * (11 / 10) + (2 : ℝ) * (11 / 10) =
        (1 * 1 * (1 - 1 / 2) - 1 * 0) * ‖meanVelocity f₁ - meanVelocity f₂‖ ^ 2 +
          1 * (1 - 1 / 2) * (3 * transTemp 1 f₁) + (1 - 1 * (1 - 1 / 2)) * (3 * 1 + 2 * 1) ∧
      F_sum = -2 ∧ F_sum ≠ 0 := by
  intro f₁ f₂ F_sum; dsimp only [f₁, f₂, F_sum]
  have h76 : (0 : ℝ) < 7 / 6 := by norm_num
  have h1110 : (0 : ℝ) < 11 / 10 := by norm_num
  have hu₁ := meanVelocity_maxwellian (d := 3) (l := 0) one_ne_zero zero_lt_one 0 zero_lt_two
    (Or.inr zero_lt_one)
  have hu₂ := meanVelocity_maxwellian (d := 3) (l := 2) one_ne_zero zero_lt_one 0 zero_lt_one
    (Or.inr zero_lt_one)
  have hTt₁ := transTemp_maxwellian (d := 3) (l := 0) (by decide) one_ne_zero zero_lt_one 0
    zero_lt_two (Or.inr zero_lt_one)
  have hsum : energyFlux12 1 1 0 (7 / 6) (7 / 6) (numberDensity (maxwellian 3 0 1 1 0 2 1))
        (maxwellian 3 0 1 1 0 2 1) (maxwellian 3 2 1 1 0 1 1) +
      energyFlux21 1 1 0 (11 / 10) (11 / 10) (numberDensity (maxwellian 3 2 1 1 0 1 1))
        (maxwellian 3 0 1 1 0 2 1) (maxwellian 3 2 1 1 0 1 1) = -2 := by
    rw [energyFlux12_maxwellian_ce (by decide) 1 zero_lt_one zero_lt_one zero_lt_one 0 0 0
        zero_lt_two (Or.inr zero_lt_one) zero_lt_one (Or.inr zero_lt_one) h76 (Or.inl rfl),
      energyFlux21_maxwellian_ce (by decide) 1 zero_lt_one zero_lt_one zero_lt_one 0 0 0
        zero_lt_two (Or.inr zero_lt_one) zero_lt_one (Or.inr zero_lt_one) h1110 (Or.inr h1110),
      inner_zero_left]; norm_num
  exact ⟨maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_two (Or.inr zero_lt_one),
    maxwellian_pos zero_lt_one zero_lt_one 0 zero_lt_one (Or.inr zero_lt_one),
    by rw [hTt₁]; norm_num, by rw [hTt₁, hu₁, hu₂, sub_self, norm_zero]; norm_num,
    hsum, by rw [hsum]; norm_num⟩

/-! ### 6. Out-of-equilibrium joint non-vacuity witnesses -/

/-- Out-of-equilibrium 3D diatomic mixture (`d = 3, l = 2`, `m₁ = 1, m₂ = 2`, `n₁ = 2, n₂ = 1`,
`u₁ = single 0 1 ≠ 0 = u₂`, `T₁^t = 4 ≠ 1 = T₁^r`, `Λ₁ = 3 ≠ 5 / 2 = Θ₁`, `T₁ = 14 / 5 ≠ 2 = T₂`)
inhabiting `conservation_total_energy_inter`, `conservation_total_energy_rhs`,
`positivity_internal_energies`, `oneSpeciesDissipation_le_zero`, `hTheorem_equalDOF_le_zero`,
`totalEntropyProduction_equalDOF_le_zero`, and `totalEntropyProduction_eq_rhs_integral` with
strictly negative entropy production. -/
theorem nonvacuity_diatomic_mixture_out_of_equilibrium :
    let u₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let f₁ := maxwellian 3 2 2 1 u₁ 4 1; let f₂ := maxwellian 3 2 1 2 0 2 2
    let u₁₂ := interVel12 (1 / 2) u₁ 0; let u₂₁ := interVel21 1 2 1 (1 / 2) u₁ 0
    let T₁₂ := interTemp12 3 2 (3 / 4) (1 / 4) 14 10 u₁ 0
    let T₂₁ := interTemp21 3 2 1 1 (1 / 2) (3 / 4) (1 / 4) 14 10 u₁ 0
    let dH := totalEntropyProduction (3 / 5) 1 1 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
      3 (5 / 2) 2 2 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂
    (∀ w, 0 < f₁ w ∧ 0 < f₂ w) ∧ meanVelocity f₁ ≠ meanVelocity f₂ ∧
      transTemp 1 f₁ ≠ rotTemp 1 f₁ ∧ totalTemp 3 2 3 (5 / 2) ≠ totalTemp 3 2 2 2 ∧
      0 < T₁₂ ∧ 0 < T₂₁ ∧
      energyFlux12 1 1 u₁₂ T₁₂ T₁₂ 2 f₁ f₂ + energyFlux21 1 2 u₂₁ T₂₁ T₂₁ 1 f₁ f₂ = 0 ∧
      (∫ w, ((1 : ℝ) / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
          fpCollisionRHS 1 1 2 1 1 u₁ u₁₂ 3 (5 / 2) T₁₂ T₁₂ 2 f₁ w) +
        (∫ w, ((2 : ℝ) / 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) *
          fpCollisionRHS 1 1 1 2 2 0 u₂₁ 2 2 T₂₁ T₂₁ 1 f₂ w) = 0 ∧
      oneSpeciesDissipation 1 2 3 (5 / 2) u₁ f₁ < 0 ∧
      interSpeciesDissipation (3 / 5) 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
          3 (5 / 2) 2 2 T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ < 0 ∧ dH < 0 ∧
      ((∫ w, fpCollisionRHS 1 1 2 1 1 u₁ u₁₂ 3 (5 / 2) T₁₂ T₁₂ 2 f₁ w * Real.log (f₁ w)) +
          (3 / 5 : ℝ) * ∫ w, tempClosureRHS 1 1 1 2 1 1 u₁ u₁₂ 3 (5 / 2) T₁₂ T₁₂ w *
            Real.log (maxwellian 3 2 2 1 u₁ 3 (5 / 2) w)) +
        ((∫ w, fpCollisionRHS 1 1 1 2 2 0 u₂₁ 2 2 T₂₁ T₂₁ 1 f₂ w * Real.log (f₂ w)) +
          (3 / 5 : ℝ) * ∫ w, tempClosureRHS 1 1 1 1 2 2 0 u₂₁ 2 2 T₂₁ T₂₁ w *
            Real.log (maxwellian 3 2 1 2 0 2 2 w)) = dH := by
  intro u₁ f₁ f₂ u₁₂ u₂₁ T₁₂ T₂₁ dH; dsimp only [f₁, f₂, dH]
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h52 : (0 : ℝ) < 5 / 2 := by norm_num
  have h35 : (0 : ℝ) < 3 / 5 := by norm_num
  obtain ⟨hf₁_pos, hf₁v, hf₁η, hn₁, hu₁, hη₁, hbal₁_sum, hbal₁_half⟩ :=
    maxwellian_props_ce 3 2 (by decide) zero_lt_two zero_lt_one u₁ h4 (Or.inr zero_lt_one)
      (Λ' := 3) (Θ' := 5 / 2) (by norm_num)
  obtain ⟨hf₂_pos, hf₂v, hf₂η, hn₂, hu₂, hη₂, hbal₂_sum, hbal₂_half⟩ :=
    maxwellian_props_ce 3 2 (by decide) zero_lt_one zero_lt_two 0 zero_lt_two
      (Or.inr zero_lt_two) (Λ' := 2) (Θ' := 2) rfl
  have hT₁₂_def : T₁₂ = interTemp12 3 2 (3 / 4) (1 / 4) (((3 : ℕ) : ℝ) * 3 + ((2 : ℕ) : ℝ) *
      (5 / 2)) (((3 : ℕ) : ℝ) * 2 + ((2 : ℕ) : ℝ) * 2) u₁ 0 := by dsimp only [T₁₂]; norm_num
  have hT₂₁_def : T₂₁ = interTemp21 3 2 1 1 (1 / 2) (3 / 4) (1 / 4)
      (((3 : ℕ) : ℝ) * 3 + ((2 : ℕ) : ℝ) * (5 / 2))
      (((3 : ℕ) : ℝ) * 2 + ((2 : ℕ) : ℝ) * 2) u₁ 0 := by dsimp only [T₂₁]; norm_num
  have hpos := positivity_internal_energies (d := 3) (l₁ := 2) (l₂ := 2) (by decide)
    zero_lt_one zero_lt_two zero_lt_one le_rfl (α := 3 / 4) (γ := 1 / 4) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf₁_pos hf₂_pos
    hf₁v.fpRegular hf₁η.fpRegular hf₂v.fpRegular hf₂η.fpRegular hbal₁_half hbal₂_half
  have hT₁₂_pos : 0 < T₁₂ := by have h := hpos.2.2.2.2.2.2.2.2.1; rwa [hu₁, hu₂, ← hT₁₂_def] at h
  have hT₂₁_pos : 0 < T₂₁ := by have h := hpos.2.2.2.2.2.2.2.2.2; rwa [hu₁, hu₂, ← hT₂₁_def] at h
  have hflux := conservation_total_energy_inter (c₁₂ := 1) (c₂₁ := 1) (ε := 1) (δ := 1 / 2)
    (α := 3 / 4) (γ := 1 / 4) (by norm_num) zero_lt_one zero_lt_two (u₁₂ := u₁₂) (u₂₁ := u₂₁)
    hT₁₂_pos (Or.inr hT₁₂_pos) hT₂₁_pos (Or.inr hT₂₁_pos) hf₁v.fpRegular hf₁η.fpRegular
    hf₂v.fpRegular hf₂η.fpRegular (by rw [hn₁]; exact two_ne_zero)
    (by rw [hn₂]; exact one_ne_zero) hη₁ hη₂ (n₁₂ := 2) (n₂₁ := 1) hn₁.symm hn₂.symm
    (by rw [hu₁, hu₂]) (by rw [hu₁, hu₂]) hbal₁_half hbal₂_half
    (by rw [hu₁, hu₂, hT₁₂_def, ← add_mul, d_add_l_mul_interTemp12 (by decide)])
    (by rw [hu₁, hu₂, hT₂₁_def, ← add_mul, d_add_l_mul_interTemp21 (by decide)])
  have hcons := conservation_total_energy_rhs 1 1 (c₁₂ := 1) (c₂₁ := 1) (ε := 1) (δ := 1 / 2)
    (α := 3 / 4) (γ := 1 / 4) (by norm_num) zero_lt_one zero_lt_two (u₁₂ := u₁₂) (u₂₁ := u₂₁)
    h3 (Or.inr h52) zero_lt_two (Or.inr zero_lt_two) hT₁₂_pos (Or.inr hT₁₂_pos) hT₂₁_pos
    (Or.inr hT₂₁_pos) hf₁v.fpRegular hf₁η.fpRegular hf₂v.fpRegular hf₂η.fpRegular
    (by rw [hn₁]; exact two_ne_zero) (by rw [hn₂]; exact one_ne_zero) hη₁ hη₂ (n₁₂ := 2)
    (n₂₁ := 1) hn₁.symm hn₂.symm (by rw [hu₁, hu₂]) (by rw [hu₁, hu₂]) hbal₁_half hbal₂_half
    (by rw [hu₁, hu₂, hT₁₂_def, ← add_mul, d_add_l_mul_interTemp12 (by decide)])
    (by rw [hu₁, hu₂, hT₂₁_def, ← add_mul, d_add_l_mul_interTemp21 (by decide)])
  rw [hn₁, hn₂, hu₁, hu₂] at hcons
  have hI₁_lt : oneSpeciesDissipation 1 2 3 (5 / 2) u₁ (maxwellian 3 2 2 1 u₁ 4 1) < 0 :=
    lt_of_le_of_ne (oneSpeciesDissipation_le_zero (by decide) zero_lt_one h3 (Or.inr h52) u₁
      hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁_sum) fun h0 ↦ by
      linarith [((oneSpeciesDissipation_eq_zero_iff_of_pos (by decide) (by decide) zero_lt_one
        h3 h52 u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁_sum).mp h0).2.1]
  have hI_lt : interSpeciesDissipation (3 / 5) 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁ 3 (5 / 2) 2 2
      T₁₂ T₁₂ T₂₁ T₂₁ (maxwellian 3 2 2 1 u₁ 4 1) (maxwellian 3 2 1 2 0 2 2) < 0 :=
    lt_of_le_of_ne (hTheorem_equalDOF_le_zero (by decide) (c₁₂ := 1) (c₂₁ := 1) (ε := 1)
      (δ := 1 / 2) (α := 3 / 4) (γ := 1 / 4) (by norm_num) zero_lt_one le_rfl zero_le_one h35.le
      zero_lt_one zero_lt_two h3 (Or.inr h52) zero_lt_two (Or.inr zero_lt_two) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) u₁ 0 u₁₂ u₂₁ hT₁₂_def hT₂₁_def hf₁v hf₁η hf₂v
      hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁_sum hbal₂_sum) fun h0 ↦ by
      linarith [((hTheorem_equalDOF_eq_zero_iff (by decide) (c₁₂ := 1) (c₂₁ := 1) (ε := 1)
        (δ := 1 / 2) (α := 3 / 4) (γ := 1 / 4) (by norm_num) zero_lt_one le_rfl zero_lt_one h35
        zero_lt_one zero_lt_two h3 (Or.inr h52) zero_lt_two (Or.inr zero_lt_two) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) u₁ 0 u₁₂ u₂₁ hT₁₂_def hT₂₁_def
        hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁_sum hbal₂_sum).mp h0).2.2.2.1]
  have hH_le := totalEntropyProduction_equalDOF_le_zero (by decide) (c₁₁ := 1) (c₂₂ := 1)
    (c₁₂ := 1) (c₂₁ := 1) zero_le_one zero_le_one (ε := 1) (δ := 1 / 2) (α := 3 / 4) (γ := 1 / 4)
    (by norm_num) zero_lt_one le_rfl zero_le_one h35.le zero_lt_one zero_lt_two h3 (Or.inr h52)
    zero_lt_two (Or.inr zero_lt_two) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    u₁ 0 u₁₂ u₂₁ hT₁₂_def hT₂₁_def hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁_sum hbal₂_sum
  have hH_lt : totalEntropyProduction (3 / 5) 1 1 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁ 3 (5 / 2) 2 2
      T₁₂ T₁₂ T₂₁ T₂₁ (maxwellian 3 2 2 1 u₁ 4 1) (maxwellian 3 2 1 2 0 2 2) < 0 := by
    have hI₂_le := oneSpeciesDissipation_le_zero (by decide) zero_lt_two zero_lt_two
      (Or.inr zero_lt_two) 0 hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂_sum
    rw [totalEntropyProduction_apply] at hH_le ⊢; linarith
  have hrhs := totalEntropyProduction_eq_rhs_integral (d := 3) (l₁ := 2) (l₂ := 2) (by decide)
    (c₁₁ := 1) (c₂₂ := 1) (c₁₂ := 1) (c₂₁ := 1) h35 (Z₁ := 1) (Z₂ := 1) (by norm_num)
    (by norm_num) zero_lt_two zero_lt_one zero_lt_one zero_lt_two h3 (Or.inr h52) zero_lt_two
    (Or.inr zero_lt_two) hT₁₂_pos (Or.inr hT₁₂_pos) hT₂₁_pos (Or.inr hT₂₁_pos) u₁ 0 u₁₂ u₂₁
    hf₁v hf₁η hf₂v hf₂η
  exact ⟨fun w ↦ ⟨hf₁_pos w, hf₂_pos w⟩, by rw [hu₁, hu₂]; exact single0_ne_zero_ce,
    by rw [transTemp_maxwellian (by decide) two_ne_zero zero_lt_one u₁ h4 (Or.inr zero_lt_one),
         rotTemp_maxwellian (by decide) two_ne_zero zero_lt_one u₁ h4 zero_lt_one]; norm_num,
    by rw [totalTemp_apply, totalTemp_apply]; norm_num,
    hT₁₂_pos, hT₂₁_pos, hflux, hcons, hI₁_lt, hI_lt, hH_lt, hrhs⟩

/-- Out-of-equilibrium 3D monoatomic–diatomic gas mixture (`d = 3, l₁ = 0, l₂ = 2`,
`m₁ = 1, m₂ = 2`, `n₁ = 2, n₂ = 1`, `u₁ = single 0 1 ≠ 0 = u₂`, `T₂^t = 4 ≠ 1 = T₂^r`,
`Λ₂ = 3 ≠ 5 / 2 = Θ₂`, `T₁ = 2 ≠ 14 / 5 = T₂`) inhabiting
`conservation_total_energy_tempClosure`, `hTheorem_tempClosure_le_zero`,
`totalEntropyProduction_tempClosure_le_zero`, and `totalEntropyProduction_eq_rhs_integral` with
strictly negative dissipation. -/
theorem nonvacuity_monopoly_tempClosure_out_of_equilibrium :
    let u₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let f₁ := maxwellian 3 0 2 1 u₁ 2 1; let f₂ := maxwellian 3 2 1 2 0 4 1
    let u₁₂ := interVel12 (1 / 2) u₁ 0; let u₂₁ := interVel21 1 2 1 (1 / 2) u₁ 0
    let T₁₂ := tempClosureT12 0 (1 / 2) (3 / 16) (totalTemp 3 0 2 1) (totalTemp 3 2 3 (5 / 2))
      u₁ 0
    let T₂₁ := tempClosureT21 0 2 1 1 (1 / 2) (1 / 2) (3 / 16) (totalTemp 3 0 2 1)
      (totalTemp 3 2 3 (5 / 2)) u₁ 0
    let dH := totalEntropyProduction 3 1 1 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
      2 1 3 (5 / 2) T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂
    (∀ w, 0 < f₁ w) ∧ (∀ w, 0 < f₂ w) ∧ meanVelocity f₁ ≠ meanVelocity f₂ ∧
      transTemp 2 f₂ ≠ rotTemp 2 f₂ ∧ totalTemp 3 0 2 1 ≠ totalTemp 3 2 3 (5 / 2) ∧
      0 < T₁₂ ∧ 0 < T₂₁ ∧
      energyFlux12 1 1 u₁₂ T₁₂ T₁₂ 2 f₁ f₂ + energyFlux21 1 2 u₂₁ T₂₁ T₂₁ 1 f₁ f₂ = 0 ∧
      oneSpeciesDissipation 2 1 3 (5 / 2) 0 f₂ < 0 ∧
      interSpeciesDissipation 3 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
          2 1 3 (5 / 2) T₁₂ T₁₂ T₂₁ T₂₁ f₁ f₂ < 0 ∧ dH < 0 ∧
      ((∫ w, fpCollisionRHS 1 1 2 1 1 u₁ u₁₂ 2 1 T₁₂ T₁₂ 2 f₁ w * Real.log (f₁ w)) +
          (3 : ℝ) * ∫ w, tempClosureRHS 1 1 3 2 1 1 u₁ u₁₂ 2 1 T₁₂ T₁₂ w *
            Real.log (maxwellian 3 0 2 1 u₁ 2 1 w)) +
        ((∫ w, fpCollisionRHS 1 1 1 2 2 0 u₂₁ 3 (5 / 2) T₂₁ T₂₁ 1 f₂ w * Real.log (f₂ w)) +
          (3 : ℝ) * ∫ w, tempClosureRHS 1 1 5 1 2 2 0 u₂₁ 3 (5 / 2) T₂₁ T₂₁ w *
            Real.log (maxwellian 3 2 1 2 0 3 (5 / 2) w)) = dH := by
  intro u₁ f₁ f₂ u₁₂ u₂₁ T₁₂ T₂₁ dH; dsimp only [f₁, f₂, dH]
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h52 : (0 : ℝ) < 5 / 2 := by norm_num
  obtain ⟨hf₁_pos, hf₁v, hf₁η, hn₁, hu₁, hη₁, hbal₁_sum, hbal₁_half⟩ :=
    maxwellian_props_ce 3 0 (by decide) zero_lt_two zero_lt_one u₁ zero_lt_two
      (Or.inr zero_lt_one) (Λ' := 2) (Θ' := 1) rfl
  obtain ⟨hf₂_pos, hf₂v, hf₂η, hn₂, hu₂, hη₂, hbal₂_sum, hbal₂_half⟩ :=
    maxwellian_props_ce 3 2 (by decide) zero_lt_one zero_lt_two 0 h4 (Or.inr zero_lt_one)
      (Λ' := 3) (Θ' := 5 / 2) (by norm_num)
  have hT₁_pos := totalTemp_pos_of_vel (d := 3) (l := 0) (by decide) zero_lt_two
    (Or.inr zero_lt_one)
  have hT₂_pos := totalTemp_pos_of_vel (d := 3) (l := 2) (by decide) h3 (Or.inr h52)
  have hT₁₂_pos : 0 < T₁₂ := tempClosureT12_pos (by decide) 0 hT₁_pos hT₂_pos (by norm_num)
    (by norm_num) (by norm_num) u₁ 0
  have hT₂₁_pos : 0 < T₂₁ := tempClosureT21_pos (by decide) 0 2 hT₁_pos hT₂_pos zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) u₁ 0
  have hcons := conservation_total_energy_tempClosure (d := 3) (l₁ := 0) (l₂ := 2) (by decide)
    (c₁₂ := 1) (c₂₁ := 1) (ε := 1) (δ := 1 / 2) (α := 1 / 2) (γ := 3 / 16) (by norm_num)
    zero_lt_one zero_lt_two hT₁₂_pos hT₂₁_pos hf₁v.fpRegular hf₁η.fpRegular hf₂v.fpRegular
    hf₂η.fpRegular (by rw [hn₁]; exact two_ne_zero) (by rw [hn₂]; exact one_ne_zero) hη₁ hη₂
    (n₁₂ := 2) (n₂₁ := 1) hn₁.symm hn₂.symm (by rw [hu₁, hu₂]) (by rw [hu₁, hu₂])
    hbal₁_half hbal₂_half (by rw [hu₁, hu₂]) (by rw [hu₁, hu₂])
  have hI₂_lt : oneSpeciesDissipation 2 1 3 (5 / 2) 0 (maxwellian 3 2 1 2 0 4 1) < 0 :=
    lt_of_le_of_ne (oneSpeciesDissipation_le_zero (by decide) zero_lt_two h3 (Or.inr h52) 0
      hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂_sum) fun h0 ↦ by
      linarith [((oneSpeciesDissipation_eq_zero_iff_of_pos (by decide) (by decide) zero_lt_two
        h3 h52 0 hf₂v hf₂η hn₂ hu₂ hη₂ hbal₂_sum).mp h0).2.1]
  have hI_lt : interSpeciesDissipation 3 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁ 2 1 3 (5 / 2)
      T₁₂ T₁₂ T₂₁ T₂₁ (maxwellian 3 0 2 1 u₁ 2 1) (maxwellian 3 2 1 2 0 4 1) < 0 :=
    lt_of_le_of_ne (hTheorem_tempClosure_le_zero (by decide) (ε := 1) (δ := 1 / 2) (α := 1 / 2)
      (γ := 3 / 16) (by norm_num) zero_lt_one zero_le_one h3.le zero_lt_one zero_lt_two
      zero_lt_two (Or.inr zero_lt_one) h3 (Or.inr h52) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) u₁ 0 u₁₂ u₂₁ rfl rfl hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁
      hη₂ hbal₁_sum hbal₂_sum) fun h0 ↦
      single0_ne_zero_ce ((hTheorem_tempClosure_eq_zero_iff (by decide) (ε := 1) (δ := 1 / 2)
        (α := 1 / 2) (γ := 3 / 16) (by norm_num) zero_lt_one zero_lt_one h3 zero_lt_one
        zero_lt_two zero_lt_two (Or.inr zero_lt_one) h3 (Or.inr h52) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) u₁ 0 u₁₂ u₂₁ rfl rfl hf₁v hf₁η
        hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁ hη₂ hbal₁_sum hbal₂_sum).mp h0).2.2.1
  have hH_le := totalEntropyProduction_tempClosure_le_zero (by decide) (c₁₁ := 1) (c₂₂ := 1)
    (c₁₂ := 1) (c₂₁ := 1) zero_le_one zero_le_one (ε := 1) (δ := 1 / 2) (α := 1 / 2)
    (γ := 3 / 16) (by norm_num) zero_lt_one zero_le_one h3.le zero_lt_one zero_lt_two
    zero_lt_two (Or.inr zero_lt_one) h3 (Or.inr h52) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) u₁ 0 u₁₂ u₂₁ rfl rfl hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₁
    hη₂ hbal₁_sum hbal₂_sum
  have hH_lt : totalEntropyProduction 3 1 1 1 1 2 1 1 2 u₁ 0 u₁₂ u₂₁ 2 1 3 (5 / 2)
      T₁₂ T₁₂ T₂₁ T₂₁ (maxwellian 3 0 2 1 u₁ 2 1) (maxwellian 3 2 1 2 0 4 1) < 0 := by
    have hI₁_le := oneSpeciesDissipation_le_zero (by decide) zero_lt_one zero_lt_two
      (Or.inr zero_lt_one) u₁ hf₁v hf₁η hn₁ hu₁ hη₁ hbal₁_sum
    rw [totalEntropyProduction_apply] at hH_le ⊢; linarith
  have hrhs := totalEntropyProduction_eq_rhs_integral (d := 3) (l₁ := 0) (l₂ := 2) (by decide)
    (c₁₁ := 1) (c₂₂ := 1) (c₁₂ := 1) (c₂₁ := 1) h3 (Z₁ := 3) (Z₂ := 5) (by norm_num)
    (by norm_num) zero_lt_two zero_lt_one zero_lt_one zero_lt_two zero_lt_two
    (Or.inr zero_lt_one) h3 (Or.inr h52) hT₁₂_pos (Or.inr hT₁₂_pos) hT₂₁_pos (Or.inr hT₂₁_pos)
    u₁ 0 u₁₂ u₂₁ hf₁v hf₁η hf₂v hf₂η
  exact ⟨hf₁_pos, hf₂_pos, by rw [hu₁, hu₂]; exact single0_ne_zero_ce,
    by rw [transTemp_maxwellian (by decide) one_ne_zero zero_lt_two 0 h4 (Or.inr zero_lt_one),
         rotTemp_maxwellian (by decide) one_ne_zero zero_lt_two 0 h4 zero_lt_one]; norm_num,
    by rw [totalTemp_apply, totalTemp_apply]; norm_num,
    hT₁₂_pos, hT₂₁_pos, hcons, hI₂_lt, hI_lt, hH_lt, hrhs⟩

/-- Out-of-equilibrium 3D monoatomic–diatomic witness under the exact parameter choice
`ε = 1 / 2`, `δ = 3 / 4`, `γ = (ε / (1 + ε)) m₁ (1 - δ) = 1 / 12`, and
`α = ε (l₁ + d) / (2d + l₁ + l₂) = 3 / 16`, simultaneously inhabiting
`monoPoly_hTheorem_tempClosure_le_zero` and `monoPoly_hTheorem_tempClosure_eq_zero_iff` with
strictly negative dissipation (`< 0`). -/
theorem nonvacuity_monopoly_assump4_1_out_of_equilibrium :
    let u₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let f₁ := maxwellian 3 0 2 1 u₁ 2 1; let f₂ := maxwellian 3 2 1 2 0 4 1
    let u₁₂ := interVel12 (3 / 4) u₁ 0; let u₂₁ := interVel21 1 2 (1 / 2) (3 / 4) u₁ 0
    let Λ₁₂ := tempClosureT12 0 (3 / 16) (1 / 12) 2 (totalTemp 3 2 3 (5 / 2)) u₁ 0
    let T₂₁ := tempClosureT21 0 2 1 (1 / 2) (3 / 4) (3 / 16) (1 / 12) 2
      (totalTemp 3 2 3 (5 / 2)) u₁ 0
    let dH := totalEntropyProduction 3 1 1 (1 / 2) 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
      2 0 3 (5 / 2) Λ₁₂ 0 T₂₁ T₂₁ f₁ f₂
    (∀ w, 0 < f₁ w) ∧ (∀ w, 0 < f₂ w) ∧ meanVelocity f₁ ≠ meanVelocity f₂ ∧
      ((1 / 12 : ℝ) = ((1 / 2 : ℝ) / (1 + 1 / 2)) * 1 * (1 - 3 / 4) ∧
        (3 / 16 : ℝ) = (1 / 2 : ℝ) * (((0 : ℝ) + 3) / (2 * 3 + 0 + 2))) ∧
      0 < Λ₁₂ ∧ 0 < T₂₁ ∧
      interSpeciesDissipation 3 (1 / 2) 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
          2 0 3 (5 / 2) Λ₁₂ 0 T₂₁ T₂₁ f₁ f₂ < 0 ∧ dH < 0 := by
  intro u₁ f₁ f₂ u₁₂ u₂₁ Λ₁₂ T₂₁ dH; dsimp only [f₁, f₂, dH]
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h52 : (0 : ℝ) < 5 / 2 := by norm_num
  obtain ⟨hf₁_pos, hf₁v, hf₁η, hn₁, hu₁, -, -, -⟩ :=
    maxwellian_props_ce 3 0 (by decide) zero_lt_two zero_lt_one u₁ zero_lt_two
      (Or.inr zero_lt_one) (Λ' := 2) (Θ' := 1) rfl
  obtain ⟨hf₂_pos, hf₂v, hf₂η, hn₂, hu₂, hη₂, hbal₂_sum, -⟩ :=
    maxwellian_props_ce 3 2 (by decide) zero_lt_one zero_lt_two 0 h4 (Or.inr zero_lt_one)
      (Λ' := 3) (Θ' := 5 / 2) (by norm_num)
  have hT₁ := transTemp_maxwellian (d := 3) (l := 0) (by decide) two_ne_zero zero_lt_one u₁
    zero_lt_two (Or.inr zero_lt_one)
  have hT₂_pos := totalTemp_pos_of_vel (d := 3) (l := 2) (by decide) h3 (Or.inr h52)
  have hΛ₁₂_pos : 0 < Λ₁₂ := tempClosureT12_pos (by decide) 0 zero_lt_two hT₂_pos (by norm_num)
    (by norm_num) (by norm_num) u₁ 0
  have hT₂₁_pos : 0 < T₂₁ := tempClosureT21_pos (by decide) 0 2 zero_lt_two hT₂_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) u₁ 0
  obtain ⟨hI_le, hH_le⟩ := monoPoly_hTheorem_tempClosure_le_zero (d := 3) (l₂ := 2) (by decide)
    (z := 3) (c₁₂ := 1 / 2) (c₂₁ := 1) (ε := 1 / 2) (δ := 3 / 4) (α := 3 / 16) (γ := 1 / 12)
    0 0 (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num) zero_lt_one zero_lt_two
    h3 (Or.inr h52) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u₁ 0 u₁₂ u₂₁ rfl rfl
    hf₁v hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₂ hT₁ hbal₂_sum
  obtain ⟨hI_iff, -⟩ := monoPoly_hTheorem_tempClosure_eq_zero_iff (d := 3) (l₂ := 2) (by decide)
    (z := 3) (c₁₂ := 1 / 2) (c₂₁ := 1) (ε := 1 / 2) (δ := 3 / 4) (α := 3 / 16) (γ := 1 / 12)
    0 0 (by norm_num) (by norm_num) (by norm_num) zero_lt_one (by norm_num) zero_lt_one zero_lt_two
    h3 (Or.inr h52) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    u₁ 0 u₁₂ u₂₁ rfl rfl hf₁v hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₂ hT₁ hbal₂_sum
  have hI_lt : interSpeciesDissipation 3 (1 / 2) 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
      2 0 3 (5 / 2) Λ₁₂ 0 T₂₁ T₂₁ (maxwellian 3 0 2 1 u₁ 2 1) (maxwellian 3 2 1 2 0 4 1) < 0 :=
    lt_of_le_of_ne hI_le fun h0 ↦ single0_ne_zero_ce (hI_iff.mp h0).2.2.1
  have hH_lt : totalEntropyProduction 3 1 1 (1 / 2) 1 2 1 1 2 u₁ 0 u₁₂ u₂₁
      2 0 3 (5 / 2) Λ₁₂ 0 T₂₁ T₂₁ (maxwellian 3 0 2 1 u₁ 2 1) (maxwellian 3 2 1 2 0 4 1) < 0 :=
    lt_of_le_of_ne (hH_le zero_le_one zero_le_one) fun h0 ↦ by
      have hH_zero_iff := (monoPoly_hTheorem_tempClosure_eq_zero_iff (d := 3) (l₂ := 2) (by decide)
        (z := 3) (c₁₂ := 1 / 2) (c₂₁ := 1) (ε := 1 / 2) (δ := 3 / 4) (α := 3 / 16) (γ := 1 / 12)
        0 0 (by norm_num) (by norm_num) (by norm_num) zero_lt_one (by norm_num) zero_lt_one
        zero_lt_two h3 (Or.inr h52) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) u₁ 0 u₁₂ u₂₁ rfl rfl hf₁v hf₂v hf₂η hn₁ hn₂ hu₁ hu₂ hη₂ hT₁
        hbal₂_sum).2 (zero_le_one : (0 : ℝ) ≤ 1) zero_le_one
      exact single0_ne_zero_ce (hH_zero_iff.mp h0).2.2.1
  exact ⟨hf₁_pos, hf₂_pos, by rw [hu₁, hu₂]; exact single0_ne_zero_ce, by norm_num, hΛ₁₂_pos,
    hT₂₁_pos, hI_lt, hH_lt⟩

end Papers.arxiv_2501_04029

end
