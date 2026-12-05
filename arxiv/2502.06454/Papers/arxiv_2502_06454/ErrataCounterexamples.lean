module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyid Ali Benabdallah and Messaoud
   Souilah, "Existence and Uniqueness of Local Solutions for a Class of Partial
   Differential-Algebraic Equations", arXiv:2502.06454, https://arxiv.org/abs/2502.06454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06454.SemilinearMild
public import TauCeti.Analysis.Semigroups.Identity

/-!
# Blow-Up Inequality Counterexample for `arXiv:2502.06454v1`

This module provides a compiling Lean 4 counterexample verifying the typographical discrepancy in
Section 2, Theorem 2.1 (line 119 of `main.tex`),
where the finite-time blow-up alternative is printed with a non-strict inequality
`t_{max} ≤ +∞` instead of `t_{max} < +∞`.

## Main Declarations

* `theorem2_1_non_strict_blowup_counterexample`: exhibits a genuine `C₀`-semigroup on `X = ℝ`
  (`StronglyContinuousSemigroup.id ℝ`, with generator `0`), a time-continuous and locally
  Lipschitz nonlinearity `F(t, u) = 0`, and non-zero initial datum `u₀ = 1` whose unique maximal
  mild solution has `tmax = ⊤` (`t_max ≤ +∞`) and constant norm `‖u(t)‖ = 1` for all `t ≥ 0`,
  refuting `lim_{t → t_{max}} ‖u(t)‖ = +∞` when `t_{max} = +∞`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2502_06454

/-- **Counterexample to the `t_{max} ≤ +∞` blow-up alternative in Theorem 2.1 (`main.tex:119`)**:
On the real Banach space `X = ℝ` with the identity `C₀`-semigroup
`S = StronglyContinuousSemigroup.id ℝ` (generator `0`), zero nonlinearity `F(t, u) = 0`, and
non-zero initial value `u₀ = 1`, all hypotheses of Theorem 2.1 hold, the maximal existence time
is `tmax = ⊤` (`t_max = +∞ ≤ +∞`), and the unique maximal mild solution satisfies `u(t) = 1`
and `‖u(t)‖ = 1` for all `t ≥ 0`, so `‖u(t)‖` does not tend to `+∞` as `t → +∞`. -/
theorem theorem2_1_non_strict_blowup_counterexample :
    let S : TauCeti.Semigroups.StronglyContinuousSemigroup ℝ :=
      TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ
    let F : ℝ → ℝ → ℝ := fun _ _ => 0
    S.generator = 0 ∧
    IsTimeContinuous F ∧
    IsLocallyLipUniformOnBounded F ∧
    ∃ (tmax : WithTop ℝ≥0) (u : ℝ → ℝ),
      tmax = ⊤ ∧
      tmax ≤ ⊤ ∧
      IsSemilinearMildSolIco S F 1 tmax u ∧
      (∀ t : ℝ, 0 ≤ t → u t = 1 ∧ ‖u t‖ = 1) ∧
      ¬Tendsto (fun t : ℝ => ‖u t‖) atTop atTop := by
  dsimp only
  let S : TauCeti.Semigroups.StronglyContinuousSemigroup ℝ :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.id ℝ
  let F : ℝ → ℝ → ℝ := fun _ _ => 0
  have hF_cont : IsTimeContinuous F := fun _ => continuousOn_const
  have hF_lip : IsLocallyLipUniformOnBounded F := fun _ _ _ _ =>
    ⟨0, le_rfl, fun _ _ _ _ _ _ => by simp [F]⟩
  have hS_real : ∀ t : ℝ, S.realOperator t 1 = 1 := fun t => by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    exact TauCeti.Semigroups.StronglyContinuousSemigroup.id_apply_apply t.toNNReal 1
  have hconst_sol : IsSemilinearMildSolIco S F 1 ⊤ (fun _ : ℝ => (1 : ℝ)) := by
    intro T _
    refine ⟨continuousOn_const, fun t _ => ?_⟩
    simp [F, hS_real t]
  obtain ⟨tmax, u, _, _, hu_sol, hu_max, _⟩ :=
    existsUnique_maximal_semilinearMildSol S hF_cont hF_lip (1 : ℝ)
  have htmax_eq : tmax = ⊤ :=
    top_le_iff.mp (hu_max ⊤ (fun _ => 1) hconst_sol).1
  have hu_eq : ∀ t : ℝ, 0 ≤ t → u t = 1 := fun t ht =>
    ((hu_max ⊤ (fun _ => 1) hconst_sol).2 t (inHalfOpenNNReal_top.mpr ht)).symm
  refine ⟨TauCeti.Semigroups.StronglyContinuousSemigroup.id_generator_eq_zero,
    hF_cont, hF_lip, tmax, u, htmax_eq, le_top, hu_sol,
    fun t ht => ⟨hu_eq t ht, by simp [hu_eq t ht]⟩, ?_⟩
  intro htend
  obtain ⟨t, hgt, ht0⟩ :=
    ((Filter.tendsto_atTop.mp htend 2).and (eventually_ge_atTop (0 : ℝ))).exists
  rw [hu_eq t ht0, Real.norm_eq_abs, abs_one] at hgt
  linarith

end Papers.arxiv_2502_06454

end
