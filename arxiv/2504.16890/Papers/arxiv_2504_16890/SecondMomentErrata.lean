module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Franca Hoffmann, Ricardo
   Baptista, Eric Mazumdar, "Computing Optimal Transport Plans via Min-Max Gradient Flows",
   arXiv:2504.16890, https://arxiv.org/abs/2504.16890. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16890.BlockBestResponse
public import Papers.arxiv_2504_16890.LongTimeFlow

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Case-2 Refutations via Second-Moment Divergence on the Block Counterexample Grid

Uses the countable 3-state-per-block family `(blockCost, blockMu βstar, blockNu)` satisfying
Assumptions 3.1 and 3.3 (`blockParam_admissible`, `blockParam_uniqueMinimizer`) to refute three
claims from Sections 3.2–3.3 of *Computing Optimal Transport Plans via Min-Max Gradient Flows*
(`arXiv:2504.16890`) under standard Lean axioms:

1. `lem:cv_second_moments` (`arxiv.tex:330-332`): for `βstar_k = 1 + 1/(k+1)`,
   `\Lambda_k = (\beta^*_k)^{-1} \to 1`, yet `\int \|z\|^2 \, db[\Lambda_k](z) \to +\infty`.
2. `lem:continuity_b(rho)` in `\mathcal{W}_2` (`arxiv.tex:373-375`): along the same sequence,
   `b[\Lambda_k]` converges narrowly (`tendsto_bestResponse_probabilityMeasure`) but fails to
   converge in `TauCeti.WassersteinSpace 2`.
3. Final Corollary, `\mathcal{W}_2`-convergence clause (`arxiv.tex:497-499`): for
   `βstar_k = 1/(k+1)`, the unique ODE curve `\Lambda` with `\Lambda(0) = 1` diverges to `+\infty`,
   hits every `(\beta^*_k)^{-1} = k + 1` at times `t_k \to \infty`, and causes second moments of
   `b[\Lambda(t_k)]` to diverge to `+\infty`, preventing `\mathcal{W}_2` convergence while
   `E_d(\Lambda(t)) \to c^*` and narrow cluster optimality still hold.

## Main declarations

* `Papers.arxiv_2504_16890.betaStarConstLimit`,
  `Papers.arxiv_2504_16890.blockParam_betaStarConstLimit`: `1 + 1/(k+1)` family.
* `Papers.arxiv_2504_16890.lem_cv_second_moments_false`,
  `Papers.arxiv_2504_16890.lem_continuity_b_W2_false`: Section 3.2 refutations.
* `Papers.arxiv_2504_16890.betaStarZeroLimit`,
  `Papers.arxiv_2504_16890.blockParam_betaStarZeroLimit`: `1/(k+1)` family.
* `Papers.arxiv_2504_16890.cor_W2_convergence_any_limit_false`,
  `Papers.arxiv_2504_16890.cor_W2_convergence_false`: Section 3.3 Corollary `\mathcal{W}_2`
  refutations.

## Source correspondence

* `\label{lem:cv_second_moments}` (`arxiv.tex:330-332`): `blockConstLimit_cv_second_moments_false`,
  `lem_cv_second_moments_false`.
* `\label{lem:continuity_b(rho)}` (`arxiv.tex:373-375`): `blockConstLimit_cv_second_moments_false`,
  `lem_continuity_b_W2_false`.
* Final Corollary, `\mathcal{W}_2` clause (`arxiv.tex:497-499`):
  `blockZeroLimit_ode_not_tendsto_W2`, `cor_W2_convergence_any_limit_false`,
  `cor_W2_convergence_false`.

## Formalization Notes

* `lem:cv_second_moments` (`arxiv.tex:330-347`): the proof equates marginals of `b[\Lambda]` with
  the Gibbs product `\sigma[\Lambda]`, which fails in general (`GaussianMarginalErrata.lean`),
  and under Assumptions 3.1 and 3.3 alone a sequence `b[\Lambda_k]` can have unbounded second
  moments as `\Lambda_k \to \bar{\Lambda} > 0` (`betaStarConstLimit`).
* `lem:continuity_b(rho)` (`arxiv.tex:373-379`): narrow continuity holds unconditionally under
  Assumptions 3.1 and 3.3 (`GammaAndContinuity.lean`), whereas convergence in `\mathcal{W}_2`
  requires second-moment convergence and fails on `betaStarConstLimit`.
* Final Corollary (`arxiv.tex:497-508`): `E_d(\Lambda(t)) \to c^*`, `dE_d/dt = V^2`, and narrow
  cluster optimality in `\Gamma^*(\mu, \nu)` hold unconditionally (`LongTimeFlow.lean`), whereas
  `\mathcal{W}_2` convergence `b[\Lambda(t)] \to \rho^*` fails on `betaStarZeroLimit`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_16890

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

private abbrev BlockJointSpace : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))

/-! ### 1. Shared tail summability and Wasserstein-2 second-moment continuity -/

private lemma summable_blockTail_of_pos_bound {βstar : ℕ → ℝ} {β c : ℝ} (hc : 0 < c)
    (hbound : ∃ N₀ : ℕ, ∀ k ≥ N₀, c ≤ ((k : ℝ) + 1) ^ 2 * |β - βstar k|) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) ^ 3 * |β - βstar k|) := by
  obtain ⟨N₀, hN₀⟩ := hbound
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable fun m : ℕ ↦
      (2 / c) * Real.exp (-(c / 2) * ((N₀ : ℝ) + 1)) * (Real.exp (-(c / 2))) ^ m := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _
    exact Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hgeom
  let k : ℕ := m + N₀
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsq : c * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 3 * |β - βstar k| := by
    have h1 := mul_le_mul_of_nonneg_right (hN₀ k (Nat.le_add_left N₀ m)) hk_pos.le
    calc c * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 * |β - βstar k| * ((k : ℝ) + 1) := h1
      _ = ((k : ℝ) + 1) ^ 3 * |β - βstar k| := by ring
  have hexp1 : Real.exp (-((k : ℝ) + 1) ^ 3 * |β - βstar k|) ≤ Real.exp (-c * ((k : ℝ) + 1)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlin : (k : ℝ) + 1 ≤ (2 / c) * Real.exp ((c / 2) * ((k : ℝ) + 1)) := by
    have hadd := Real.add_one_le_exp ((c / 2) * ((k : ℝ) + 1))
    have h1 : (c / 2) * ((k : ℝ) + 1) ≤ Real.exp ((c / 2) * ((k : ℝ) + 1)) := by linarith
    calc (k : ℝ) + 1 = (2 / c) * ((c / 2) * ((k : ℝ) + 1)) := by
          field_simp [hc.ne']
      _ ≤ (2 / c) * Real.exp ((c / 2) * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) ^ 3 * |β - βstar k|)
      ≤ ((2 / c) * Real.exp ((c / 2) * ((k : ℝ) + 1))) * Real.exp (-c * ((k : ℝ) + 1)) :=
        mul_le_mul hlin hexp1 (Real.exp_pos _).le (by positivity)
    _ = (2 / c) * (Real.exp ((c / 2) * ((k : ℝ) + 1)) * Real.exp (-c * ((k : ℝ) + 1))) := by ring
    _ = (2 / c) * Real.exp (-(c / 2) * ((k : ℝ) + 1)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (2 / c) * Real.exp (-(c / 2) * ((N₀ : ℝ) + 1)) * (Real.exp (-(c / 2))) ^ m := by
        have hk_cast : (k : ℝ) + 1 = ((N₀ : ℝ) + 1) + (m : ℝ) := by
          dsimp [k]; push_cast; ring
        rw [hk_cast, mul_add, Real.exp_add,
          show -(c / 2) * (m : ℝ) = (m : ℝ) * -(c / 2) by ring, Real.exp_nat_mul]
        ring

private lemma continuous_integral_norm_sq :
    Continuous fun ρ : TauCeti.WassersteinSpace 2 BlockJointSpace ↦
      ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂ρ.toProbabilityMeasure.toMeasure := by
  have h := TauCeti.WassersteinSpace.continuous_integral_dist_rpow (p := (2 : ℝ≥0∞))
    (0 : BlockJointSpace)
  simpa only [dist_zero_right, ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma not_tendsto_wasserstein_of_secondMoment_atTop {ι : Type*} {L : Filter ι} [L.NeBot]
    {ρs : ι → TauCeti.WassersteinSpace 2 BlockJointSpace}
    (htop : Tendsto (fun i ↦ ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂(ρs i).toProbabilityMeasure.toMeasure)
      L atTop) :
    ¬ ∃ ρbar : TauCeti.WassersteinSpace 2 BlockJointSpace, Tendsto ρs L (𝓝 ρbar) := by
  rintro ⟨ρbar, hlim⟩
  have hmom := continuous_integral_norm_sq.continuousAt.tendsto.comp hlim
  have hev1 : ∀ᶠ i in L,
      (∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂ρbar.toProbabilityMeasure.toMeasure) + 1 <
        ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂(ρs i).toProbabilityMeasure.toMeasure :=
    htop.eventually (eventually_gt_atTop _)
  have hev2 : ∀ᶠ i in L,
      ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂(ρs i).toProbabilityMeasure.toMeasure <
        (∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂ρbar.toProbabilityMeasure.toMeasure) + 1 :=
    hmom.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨i, hi1, hi2⟩ := (hev1.and hev2).exists
  exact (lt_asymm hi1 hi2).elim

/-! ### 2. Constant-limit sequence `betaStarConstLimit` (`lem:cv_second_moments`,
`lem:continuity_b(rho)`) -/

/-- Inverse-temperature sequence `\beta^*_k = 1 + 1/(k+1) \to 1`. -/
def betaStarConstLimit (k : ℕ) : ℝ := 1 + 1 / ((k : ℝ) + 1)

theorem betaStarConstLimit_def (k : ℕ) :
    betaStarConstLimit k = 1 + 1 / ((k : ℝ) + 1) :=
  (rfl)

/-- `betaStarConstLimit` satisfies all hypotheses of `BlockParam`. -/
theorem blockParam_betaStarConstLimit : BlockParam betaStarConstLimit := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [betaStarConstLimit_def]; linarith
  · rw [betaStarConstLimit_def]
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  · by_cases hβ1 : β = 1
    · subst hβ1
      refine summable_blockTail_of_pos_bound zero_lt_one ⟨0, fun k _ ↦ ?_⟩
      rw [betaStarConstLimit_def, show (1 : ℝ) - (1 + 1 / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1))
          by ring,
        abs_neg, abs_of_pos (div_pos one_pos (by positivity))]
      have heq : ((k : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1)) = (k : ℝ) + 1 := by
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
      rw [heq]
      linarith
    · let δ : ℝ := |β - 1|
      have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hβ1)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / δ)
      refine summable_blockTail_of_pos_bound (half_pos hδ) ⟨N₀, fun k hk ↦ ?_⟩
      have hk_ge : 2 / δ ≤ (k : ℝ) + 1 := hN₀.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
      have hinv : 1 / ((k : ℝ) + 1) ≤ δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : 2 ≤ δ * ((k : ℝ) + 1) := by linarith [(div_le_iff₀ hδ).mp hk_ge]
        linarith
      have habs : δ / 2 ≤ |β - betaStarConstLimit k| := by
        have htri : |β - 1| ≤ |β - betaStarConstLimit k| + |betaStarConstLimit k - 1| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (β - betaStarConstLimit k)
            (betaStarConstLimit k - 1)
        have hdiff : |betaStarConstLimit k - 1| = 1 / ((k : ℝ) + 1) := by
          rw [betaStarConstLimit_def, add_sub_cancel_left,
            abs_of_pos (div_pos one_pos (by positivity))]
        dsimp only [δ] at *
        linarith
      have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        nlinarith
      calc δ / 2 = 1 * (δ / 2) := (one_mul _).symm
        _ ≤ ((k : ℝ) + 1) ^ 2 * |β - betaStarConstLimit k| :=
          mul_le_mul hsq habs (half_pos hδ).le (by positivity)

/-- Assumption 3.1 holds for `(blockCost, blockMu betaStarConstLimit, blockNu)`. -/
theorem blockConstLimit_admissible :
    AssumpAdmissible blockCost (blockMu betaStarConstLimit) blockNu :=
  blockParam_admissible blockParam_betaStarConstLimit

/-- Assumption 3.3 holds for `(blockCost, blockMu betaStarConstLimit, blockNu)`. -/
theorem blockConstLimit_uniqueMinimizer :
    AssumpUniqueMinimizer blockCost (blockMu betaStarConstLimit) blockNu :=
  blockParam_uniqueMinimizer blockParam_betaStarConstLimit

/-- Along `\Lambda_k = (1 + 1/(k+1))^{-1} \to 1`, the second moments of `b[\Lambda_k]` diverge
to `+\infty`. -/
theorem blockConstLimit_secondMoment_tendsto_atTop :
    Tendsto (fun k : ℕ ↦
      ∫ z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), ‖z‖ ^ 2 ∂
        (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
          blockConstLimit_uniqueMinimizer
            ((betaStarConstLimit k)⁻¹)).toProbabilityMeasure.toMeasure)
      atTop atTop := by
  have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (10 * Real.sqrt 2)) atTop atTop := by
    have hnum : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Tendsto.atTop_div_const (by positivity) hnum
  refine tendsto_atTop_mono (fun k ↦ ?_) hlin
  exact blockBestResponse_secondMoment_at_inv_ge blockParam_betaStarConstLimit
    blockConstLimit_uniqueMinimizer k

/-- Concrete refutation of both `lem:cv_second_moments` (`arxiv.tex:330-332`) and
`lem:continuity_b(rho)` in `\mathcal{W}_2` (`arxiv.tex:373-375`) on `betaStarConstLimit`:
`\Lambda_k \to 1 > 0`, `b[\Lambda_k] \to b[1]` narrowly, yet the second moments diverge to
`+\infty` and `b[\Lambda_k]` fails to converge in `TauCeti.WassersteinSpace 2`. -/
theorem blockConstLimit_cv_second_moments_false :
    let Λ : ℕ → ℝ := fun k ↦ (betaStarConstLimit k)⁻¹
    (∀ k : ℕ, 0 < Λ k) ∧
      Tendsto Λ atTop (𝓝 1) ∧
      Tendsto (fun k ↦
        (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
          blockConstLimit_uniqueMinimizer (Λ k)).toProbabilityMeasure)
        atTop
        (𝓝 (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
          blockConstLimit_uniqueMinimizer 1).toProbabilityMeasure) ∧
      ¬ Tendsto (fun k : ℕ ↦
          ∫ z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), ‖z‖ ^ 2 ∂
            (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
              blockConstLimit_uniqueMinimizer (Λ k)).toProbabilityMeasure.toMeasure)
          atTop
          (𝓝 (∫ z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), ‖z‖ ^ 2 ∂
            (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
              blockConstLimit_uniqueMinimizer 1).toProbabilityMeasure.toMeasure)) ∧
      ¬ ∃ ρbar : TauCeti.WassersteinSpace 2
            (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
          Tendsto (fun k ↦ bestResponse blockCost (blockMu betaStarConstLimit) blockNu
            blockConstLimit_uniqueMinimizer (Λ k)) atTop (𝓝 ρbar) := by
  intro Λ
  have hpos : ∀ k : ℕ, 0 < Λ k := fun k ↦ by
    dsimp [Λ, betaStarConstLimit]
    positivity
  have hinv_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hβ_lim : Tendsto betaStarConstLimit atTop (𝓝 1) := by
    rw [show betaStarConstLimit = fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1) from
      funext betaStarConstLimit_def]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_zero
  have hΛ_lim : Tendsto Λ atTop (𝓝 1) := by
    simpa only [Λ, inv_one] using hβ_lim.inv₀ one_ne_zero
  have hnarrow := (tendsto_bestResponse_probabilityMeasure blockConstLimit_admissible
    blockConstLimit_uniqueMinimizer one_pos).comp hΛ_lim
  have hnot_w2 := not_tendsto_wasserstein_of_secondMoment_atTop
    blockConstLimit_secondMoment_tendsto_atTop
  have hnot_mom : ¬ Tendsto (fun k : ℕ ↦
      ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂
        (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
          blockConstLimit_uniqueMinimizer (Λ k)).toProbabilityMeasure.toMeasure)
      atTop
      (𝓝 (∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂
        (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
          blockConstLimit_uniqueMinimizer 1).toProbabilityMeasure.toMeasure)) := fun hmom ↦ by
    have hev1 : ∀ᶠ k in atTop,
        (∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂
          (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
            blockConstLimit_uniqueMinimizer 1).toProbabilityMeasure.toMeasure) + 1 <
          ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂
            (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
              blockConstLimit_uniqueMinimizer (Λ k)).toProbabilityMeasure.toMeasure :=
      blockConstLimit_secondMoment_tendsto_atTop.eventually (eventually_gt_atTop _)
    have hev2 : ∀ᶠ k in atTop,
        ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂
          (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
            blockConstLimit_uniqueMinimizer (Λ k)).toProbabilityMeasure.toMeasure <
          (∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂
            (bestResponse blockCost (blockMu betaStarConstLimit) blockNu
              blockConstLimit_uniqueMinimizer 1).toProbabilityMeasure.toMeasure) + 1 :=
      hmom.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    exact lt_asymm hk1 hk2
  exact ⟨hpos, hΛ_lim, hnarrow, hnot_mom, hnot_w2⟩

/-- Universal Case-2 refutation of `lem:cv_second_moments` (`arxiv.tex:330-332`) under standing
Assumptions 3.1 and 3.3 (`AssumpAdmissible`, `AssumpUniqueMinimizer`): even when `0 < \Lambda_n`
and `\Lambda_n \to \bar{\Lambda} > 0`, `\int \|z\|^2 \, db[\Lambda_n](z)` need not converge to
`\int \|z\|^2 \, db[\bar{\Lambda}](z)`. -/
theorem lem_cv_second_moments_false :
    ¬ ∀ (d_x d_y : ℕ)
        (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
        (ν : Measure (EuclideanSpace ℝ (Fin d_y))),
        AssumpAdmissible c μ ν → ∀ huniq : AssumpUniqueMinimizer c μ ν,
          ∀ (Λ : ℕ → ℝ) (Λbar : ℝ), (∀ n : ℕ, 0 < Λ n) → 0 < Λbar →
            Tendsto Λ atTop (𝓝 Λbar) →
            Tendsto (fun n ↦ ∫ z, ‖z‖ ^ 2 ∂
                (bestResponse c μ ν huniq (Λ n)).toProbabilityMeasure.toMeasure)
              atTop
              (𝓝 (∫ z, ‖z‖ ^ 2 ∂
                (bestResponse c μ ν huniq Λbar).toProbabilityMeasure.toMeasure)) := by
  intro h
  have hc := blockConstLimit_cv_second_moments_false
  exact hc.2.2.2.1 (h 1 1 blockCost (blockMu betaStarConstLimit) blockNu
    blockConstLimit_admissible blockConstLimit_uniqueMinimizer
    (fun k ↦ (betaStarConstLimit k)⁻¹) 1 hc.1 one_pos hc.2.1)

/-- Universal Case-2 refutation of `lem:continuity_b(rho)` in `\mathcal{W}_2`
(`arxiv.tex:373-375`) under standing Assumptions 3.1 and 3.3 (`AssumpAdmissible`,
`AssumpUniqueMinimizer`): while narrow continuity holds (`tendsto_bestResponse_probabilityMeasure`),
`b[\Lambda_n]` need not converge to `b[\bar{\Lambda}]` in `TauCeti.WassersteinSpace 2`. -/
theorem lem_continuity_b_W2_false :
    ¬ ∀ (d_x d_y : ℕ)
        (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
        (ν : Measure (EuclideanSpace ℝ (Fin d_y))),
        AssumpAdmissible c μ ν → ∀ huniq : AssumpUniqueMinimizer c μ ν,
          ∀ (Λ : ℕ → ℝ) (Λbar : ℝ), (∀ n : ℕ, 0 < Λ n) → 0 < Λbar →
            Tendsto Λ atTop (𝓝 Λbar) →
            Tendsto (fun n ↦ bestResponse c μ ν huniq (Λ n)) atTop
              (𝓝 (bestResponse c μ ν huniq Λbar)) := by
  intro h
  have hc := blockConstLimit_cv_second_moments_false
  exact hc.2.2.2.2
    ⟨bestResponse blockCost (blockMu betaStarConstLimit) blockNu blockConstLimit_uniqueMinimizer 1,
      h 1 1 blockCost (blockMu betaStarConstLimit) blockNu
        blockConstLimit_admissible blockConstLimit_uniqueMinimizer
        (fun k ↦ (betaStarConstLimit k)⁻¹) 1 hc.1 one_pos hc.2.1⟩

/-! ### 3. Zero-limit sequence `betaStarZeroLimit` (Final Corollary `\mathcal{W}_2` clause) -/

/-- Inverse-temperature sequence `\beta^*_k = 1/(k+1) \to 0`. -/
def betaStarZeroLimit (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem betaStarZeroLimit_def (k : ℕ) : betaStarZeroLimit k = 1 / ((k : ℝ) + 1) := (rfl)

/-- `betaStarZeroLimit` satisfies all hypotheses of `BlockParam`. -/
theorem blockParam_betaStarZeroLimit : BlockParam betaStarZeroLimit := by
  refine ⟨fun k ↦ le_rfl, fun k ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [betaStarZeroLimit_def]
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / β)
    refine summable_blockTail_of_pos_bound (half_pos hβ) ⟨N₀, fun k hk ↦ ?_⟩
    have hk_ge : 2 / β ≤ (k : ℝ) + 1 := hN₀.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
    have hinv : 1 / ((k : ℝ) + 1) ≤ β / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : 2 ≤ β * ((k : ℝ) + 1) := by linarith [(div_le_iff₀ hβ).mp hk_ge]
      linarith
    have hsub : β / 2 ≤ β - betaStarZeroLimit k := by
      rw [betaStarZeroLimit_def]; linarith
    have habs : β / 2 ≤ |β - betaStarZeroLimit k| := hsub.trans (le_abs_self _)
    have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith
    calc β / 2 = 1 * (β / 2) := (one_mul _).symm
      _ ≤ ((k : ℝ) + 1) ^ 2 * |β - betaStarZeroLimit k| :=
        mul_le_mul hsq habs (half_pos hβ).le (by positivity)

/-- Assumption 3.1 holds for `(blockCost, blockMu betaStarZeroLimit, blockNu)`. -/
theorem blockZeroLimit_admissible :
    AssumpAdmissible blockCost (blockMu betaStarZeroLimit) blockNu :=
  blockParam_admissible blockParam_betaStarZeroLimit

/-- Assumption 3.3 holds for `(blockCost, blockMu betaStarZeroLimit, blockNu)`. -/
theorem blockZeroLimit_uniqueMinimizer :
    AssumpUniqueMinimizer blockCost (blockMu betaStarZeroLimit) blockNu :=
  blockParam_uniqueMinimizer blockParam_betaStarZeroLimit

/-- Divergence `\Lambda(t) \to +\infty` for any best-response ODE curve on
`betaStarZeroLimit`, proved from monotonicity, `klResidual_antitoneOn`, `blockParam_klResidual_pos`,
and `V(\Lambda(t)) \to 0`. -/
theorem blockZeroLimit_ode_tendsto_atTop {Λ₀ : ℝ} {Λ : ℝ → ℝ}
    (hΛ : IsBestResponseODECurve blockCost (blockMu betaStarZeroLimit) blockNu
      blockZeroLimit_uniqueMinimizer Λ₀ Λ) :
    Tendsto Λ atTop atTop := by
  by_contra hnot
  rw [tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  have hmono : MonotoneOn Λ (Ici 0) := monotoneOn_of_isBestResponseODECurve hΛ
  have hle_B : ∀ s ∈ Ici (0 : ℝ), Λ s ≤ B := fun s hs ↦ by
    obtain ⟨t, ht_ge, ht_lt⟩ := hB s
    have hst : t ∈ Ici (0 : ℝ) := hs.trans ht_ge
    exact (hmono hs hst ht_ge).trans ht_lt.le
  have hB_pos : 0 < B := lt_of_lt_of_le (hΛ.pos_on 0 self_mem_Ici) (hle_B 0 self_mem_Ici)
  have hVB_pos : 0 < klResidual blockCost (blockMu betaStarZeroLimit) blockNu
      blockZeroLimit_uniqueMinimizer B :=
    blockParam_klResidual_pos blockParam_betaStarZeroLimit blockZeroLimit_uniqueMinimizer hB_pos
  have hV_ge : ∀ t ∈ Ici (0 : ℝ),
      klResidual blockCost (blockMu betaStarZeroLimit) blockNu blockZeroLimit_uniqueMinimizer B ≤
        klResidual blockCost (blockMu betaStarZeroLimit) blockNu blockZeroLimit_uniqueMinimizer
          (Λ t) := fun t ht ↦
    klResidual_antitoneOn blockZeroLimit_admissible blockZeroLimit_uniqueMinimizer
      (hΛ.pos_on t ht) hB_pos (hle_B t ht)
  have hV_lim := tendsto_klResidual_comp_of_isBestResponseODECurve
    blockZeroLimit_admissible blockZeroLimit_uniqueMinimizer hΛ
  have hev := (hV_lim.eventually (gt_mem_nhds hVB_pos)).and (eventually_ge_atTop (0 : ℝ))
  obtain ⟨t, ht_lt, ht0⟩ := hev.exists
  exact not_le_of_gt ht_lt (hV_ge t ht0)

/-- On `(blockCost, blockMu betaStarZeroLimit, blockNu)` with `\Lambda(0) = 1`, the unique
solution `\Lambda` to `\dot{\Lambda} = V(\Lambda)` satisfies the sound energy convergence and
narrow cluster-optimality clauses of the final Corollary, yet hits every `(k+1) = (\beta^*_k)^{-1}`
at times `t_k \to \infty` where the second moments diverge to `+\infty`, so `b[\Lambda(t)]` fails
to converge in `TauCeti.WassersteinSpace 2` to any limit `\rho^*`. -/
theorem blockZeroLimit_ode_not_tendsto_W2 :
    ∃ Λ : ℝ → ℝ,
      IsBestResponseODECurve blockCost (blockMu betaStarZeroLimit) blockNu
        blockZeroLimit_uniqueMinimizer 1 Λ ∧
      Tendsto Λ atTop atTop ∧
      Tendsto (fun t ↦ dualEnergy blockCost (blockMu betaStarZeroLimit) blockNu (Λ t)) atTop
        (𝓝 (otCost blockCost (blockMu betaStarZeroLimit) blockNu)) ∧
      (∃ t : ℕ → ℝ, (∀ k : ℕ, 0 ≤ t k) ∧ Tendsto t atTop atTop ∧
        (∀ k : ℕ, Λ (t k) = (betaStarZeroLimit k)⁻¹) ∧
        Tendsto (fun k : ℕ ↦
          ∫ z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), ‖z‖ ^ 2 ∂
            (bestResponse blockCost (blockMu betaStarZeroLimit) blockNu
              blockZeroLimit_uniqueMinimizer (Λ (t k))).toProbabilityMeasure.toMeasure)
          atTop atTop) ∧
      ¬ ∃ ρstar : TauCeti.WassersteinSpace 2
            (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
          Tendsto (fun t ↦ bestResponse blockCost (blockMu betaStarZeroLimit) blockNu
            blockZeroLimit_uniqueMinimizer (Λ t)) atTop (𝓝 ρstar) := by
  obtain ⟨Λ, hΛ, -, -⟩ := prop_Lambda_properties blockZeroLimit_admissible
    blockZeroLimit_uniqueMinimizer one_pos
  have hΛ_top : Tendsto Λ atTop atTop := blockZeroLimit_ode_tendsto_atTop hΛ
  have hEd_lim := tendsto_dualEnergy_comp_otCost blockZeroLimit_admissible
    blockZeroLimit_uniqueMinimizer hΛ
  have himg : Ici (Λ 0) ⊆ Λ '' Ici 0 := intermediate_value_Ici hΛ.continuousOn hΛ_top
  have hex_t : ∀ k : ℕ, ∃ t ≥ (0 : ℝ), Λ t = (betaStarZeroLimit k)⁻¹ := fun k ↦ by
    have hk_mem : (betaStarZeroLimit k)⁻¹ ∈ Ici (Λ 0) := by
      rw [hΛ.init_eq, betaStarZeroLimit_def, one_div, inv_inv, mem_Ici]
      linarith
    obtain ⟨t, ht, hEq⟩ := himg hk_mem
    exact ⟨t, mem_Ici.mp ht, hEq⟩
  choose t ht0 ht_eq using hex_t
  have hsq : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 ≤
      2 * otCost blockCost (blockMu betaStarZeroLimit) blockNu * t k + 1 := fun k ↦ by
    have h1 := sq_le_of_isBestResponseODECurve blockZeroLimit_admissible
      blockZeroLimit_uniqueMinimizer hΛ (mem_Ici.2 (ht0 k))
    have hk_inv : (betaStarZeroLimit k)⁻¹ = (k : ℝ) + 1 := by
      rw [betaStarZeroLimit_def, one_div, inv_inv]
    rw [ht_eq k, hk_inv, one_pow] at h1
    exact h1
  have hot_pos : 0 < otCost blockCost (blockMu betaStarZeroLimit) blockNu := by
    have h1 := hsq 1
    have hge : (4 : ℝ) ≤ 2 * otCost blockCost (blockMu betaStarZeroLimit) blockNu * t 1 + 1 := by
      norm_num at h1; exact h1
    have hmul_pos : 0 < 2 * otCost blockCost (blockMu betaStarZeroLimit) blockNu * t 1 := by
      linarith
    rcases lt_or_eq_of_le (otCost_nonneg blockCost (blockMu betaStarZeroLimit) blockNu)
        with hpos | h0
    · exact hpos
    · rw [← h0, mul_zero, zero_mul] at hmul_pos
      exact absurd hmul_pos (lt_irrefl 0)
  have ht_top : Tendsto t atTop atTop := by
    have hlo : Tendsto (fun k : ℕ ↦
        (((k : ℝ) + 1) ^ 2 - 1) / (2 * otCost blockCost (blockMu betaStarZeroLimit) blockNu))
        atTop atTop := by
      have hnum : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 - 1) atTop atTop := by
        have hp : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (two_ne_zero)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hp.atTop_add tendsto_const_nhds
      exact Tendsto.atTop_div_const (by positivity) hnum
    refine tendsto_atTop_mono (fun k ↦ ?_) hlo
    exact (div_le_iff₀' (by positivity)).2 (by linarith [hsq k])
  have hmom_top : Tendsto (fun k : ℕ ↦ ∫ z : BlockJointSpace, ‖z‖ ^ 2 ∂
      (bestResponse blockCost (blockMu betaStarZeroLimit) blockNu
        blockZeroLimit_uniqueMinimizer (Λ (t k))).toProbabilityMeasure.toMeasure) atTop atTop := by
    have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (10 * Real.sqrt 2)) atTop atTop :=
      Tendsto.atTop_div_const (by positivity)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_atTop_mono (fun k ↦ ?_) hlin
    rw [ht_eq k]
    exact blockBestResponse_secondMoment_at_inv_ge blockParam_betaStarZeroLimit
      blockZeroLimit_uniqueMinimizer k
  refine ⟨Λ, hΛ, hΛ_top, hEd_lim, ⟨t, ht0, ht_top, ht_eq, hmom_top⟩, ?_⟩
  rintro ⟨ρstar, hlim⟩
  exact not_tendsto_wasserstein_of_secondMoment_atTop hmom_top ⟨ρstar, hlim.comp ht_top⟩

/-- Stronger Case-2 refutation of `\mathcal{W}_2` convergence for the final Corollary
(`arxiv.tex:497-499`) under standing Assumptions 3.1 and 3.3 (`AssumpAdmissible`,
`AssumpUniqueMinimizer`): `b[\Lambda(t)]` need not converge in `TauCeti.WassersteinSpace 2`
to any limit `\rho^*` at all as `t \to \infty`. -/
theorem cor_W2_convergence_any_limit_false :
    ¬ ∀ (d_x d_y : ℕ)
        (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
        (ν : Measure (EuclideanSpace ℝ (Fin d_y))),
        AssumpAdmissible c μ ν → ∀ huniq : AssumpUniqueMinimizer c μ ν,
          ∀ (Λ₀ : ℝ), 0 < Λ₀ → ∀ (Λ : ℝ → ℝ),
            IsBestResponseODECurve c μ ν huniq Λ₀ Λ →
            ∃ ρstar : TauCeti.WassersteinSpace 2
                (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
              Tendsto (fun t ↦ bestResponse c μ ν huniq (Λ t)) atTop (𝓝 ρstar) := by
  intro h
  obtain ⟨Λ, hΛ, -, -, -, hno⟩ := blockZeroLimit_ode_not_tendsto_W2
  exact hno (h 1 1 blockCost (blockMu betaStarZeroLimit) blockNu
    blockZeroLimit_admissible blockZeroLimit_uniqueMinimizer 1 one_pos Λ hΛ)

/-- Universal Case-2 refutation of the `\mathcal{W}_2`-convergence clause of the final Corollary
(`arxiv.tex:497-499`) under standing Assumptions 3.1 and 3.3 (`AssumpAdmissible`,
`AssumpUniqueMinimizer`): while `E_d(\Lambda(t)) \to c^*` and narrow cluster optimality in
`\Gamma^*(\mu, \nu)` hold unconditionally (`LongTimeFlow.lean`), `b[\Lambda(t)]` need not
converge in `TauCeti.WassersteinSpace 2` to an optimal transport plan `\rho^*`. -/
theorem cor_W2_convergence_false :
    ¬ ∀ (d_x d_y : ℕ)
        (c : EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y) → ℝ)
        (μ : Measure (EuclideanSpace ℝ (Fin d_x)))
        (ν : Measure (EuclideanSpace ℝ (Fin d_y))),
        AssumpAdmissible c μ ν → ∀ huniq : AssumpUniqueMinimizer c μ ν,
          ∀ (Λ₀ : ℝ), 0 < Λ₀ → ∀ (Λ : ℝ → ℝ),
            IsBestResponseODECurve c μ ν huniq Λ₀ Λ →
            ∃ ρstar : TauCeti.WassersteinSpace 2
                (WithLp 2 (EuclideanSpace ℝ (Fin d_x) × EuclideanSpace ℝ (Fin d_y))),
              IsOptimalOTPlan c μ ν (couplingOfJoint ρstar.toProbabilityMeasure.toMeasure) ∧
              Tendsto (fun t ↦ bestResponse c μ ν huniq (Λ t)) atTop (𝓝 ρstar) := by
  intro h
  refine cor_W2_convergence_any_limit_false fun d_x d_y c μ ν hadm huniq Λ₀ hΛ₀ Λ hΛ ↦ ?_
  obtain ⟨ρstar, -, hlim⟩ := h d_x d_y c μ ν hadm huniq Λ₀ hΛ₀ Λ hΛ
  exact ⟨ρstar, hlim⟩

end Papers.arxiv_2504_16890

end
