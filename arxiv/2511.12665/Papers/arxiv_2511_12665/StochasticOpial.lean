/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.Bases
public import Papers.arxiv_2511_12665.BasicFacts

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Stochastic Opial's Lemma (Lemma 3.5)

This module formalizes Lemma 3.5 (`\label{StochOpial}`, Stochastic Opial's Lemma) of
`arXiv:2511.12665v4` on a separable real Hilbert space `H`:

* `stoch_opial_ae_inner_tendsto`: combining a.s. boundedness of `(x_k)` with pairwise a.s.
  convergence of `⟪x_k, y₁ - y₂⟫` for `y₁, y₂ ∈ S` into a single full-measure event `Ω̃` on which
  `(x_k(ω))` is bounded and `⟪x_k(ω), y₁ - y₂⟫` converges simultaneously for all `y₁, y₂ ∈ S`.
* `stoch_opial_ae_weak_tendsto`: if in addition all sequential weak cluster points of `(x_k)`
  belong to `S` almost surely, then there exists a measurable `S`-valued random vector `xBar` such
  that `x_k ⇀ xBar` almost surely.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Lemma 3.5 (`\label{StochOpial}`, lines 854–926): `stoch_opial_ae_inner_tendsto`,
  `stoch_opial_ae_weak_tendsto`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Submodule TopologicalSpace Topology
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

section StochasticOpial

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace.SeparableSpace H] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

private lemma exists_measurable_full_subset_of_ae {E : Ω → Prop} (hE : ∀ᵐ ω ∂P, E ω) :
    ∃ A : Set Ω, MeasurableSet A ∧ P A = 1 ∧ ∀ ω ∈ A, E ω := by
  have hnull : P {ω | ¬ E ω} = 0 := ae_iff.mp hE
  obtain ⟨B, hEB, hBm, hBn⟩ := exists_measurable_superset_of_null hnull
  refine ⟨Bᶜ, hBm.compl, (prob_compl_eq_one_iff hBm).mpr hBn, fun ω hω ↦ ?_⟩
  by_contra hnot
  exact hω (hEB hnot)

/-- If `(x_k)` is almost surely bounded in a separable real Hilbert space `H` and
`⟪x_k, y₁ - y₂⟫` converges almost surely for each pair `y₁, y₂ ∈ S`, then there exists a measurable
full-measure event `ΩTilde` (`P ΩTilde = 1`) on which `(x_k(ω))` is bounded and `⟪x_k(ω), y₁ - y₂⟫`
converges simultaneously for all `y₁, y₂ ∈ S`. -/
theorem stoch_opial_ae_inner_tendsto {S : Set H} {x : ℕ → Ω → H}
    (hbdd : ∀ᵐ ω ∂P, IsBounded (range (fun k ↦ x k ω)))
    (hinner : ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      ∀ᵐ ω ∂P, ∃ β : ℝ, Tendsto (fun k ↦ ⟪x k ω, y₁ - y₂⟫) atTop (𝓝 β)) :
    ∃ ΩTilde : Set Ω, MeasurableSet ΩTilde ∧ P ΩTilde = 1 ∧
      ∀ ω ∈ ΩTilde, IsBounded (range (fun k ↦ x k ω)) ∧
        ∀ y₁ ∈ S, ∀ y₂ ∈ S, ∃ β : ℝ, Tendsto (fun k ↦ ⟪x k ω, y₁ - y₂⟫) atTop (𝓝 β) := by
  obtain ⟨D, hDS, hDc, hScl⟩ := (IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hD_pair : ∀ᵐ ω ∂P, ∀ d₁ ∈ D, ∀ d₂ ∈ D,
      ∃ β : ℝ, Tendsto (fun k ↦ ⟪x k ω, d₁ - d₂⟫) atTop (𝓝 β) := by
    rw [ae_ball_iff hDc]
    intro d₁ hd₁
    rw [ae_ball_iff hDc]
    intro d₂ hd₂
    exact hinner d₁ (hDS hd₁) d₂ (hDS hd₂)
  obtain ⟨ΩTilde, hΩm, hΩ1, hgood⟩ := exists_measurable_full_subset_of_ae (hbdd.and hD_pair)
  refine ⟨ΩTilde, hΩm, hΩ1, fun ω hω ↦ ?_⟩
  obtain ⟨hbω, hDω⟩ := hgood ω hω
  refine ⟨hbω, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbω
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hnorm_le : ∀ k, ‖x k ω‖ ≤ M := fun k ↦ (hC _ (mem_range_self k)).trans (le_max_left C 1)
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨d₁, hd₁D, hd₁_dist⟩ :=
    Metric.mem_closure_iff.mp (hScl hy₁) (ε / (6 * M)) (by positivity)
  obtain ⟨d₂, hd₂D, hd₂_dist⟩ :=
    Metric.mem_closure_iff.mp (hScl hy₂) (ε / (6 * M)) (by positivity)
  obtain ⟨β, hβ⟩ := hDω d₁ hd₁D d₂ hd₂D
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hβ.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have happrox : ∀ k, |⟪x k ω, y₁ - y₂⟫ - ⟪x k ω, d₁ - d₂⟫| < ε / 3 := by
    intro k
    have hid : ⟪x k ω, y₁ - y₂⟫ - ⟪x k ω, d₁ - d₂⟫ =
        ⟪x k ω, (y₁ - d₁) - (y₂ - d₂)⟫ := by
      rw [← inner_sub_right]
      congr 1; abel
    rw [hid, ← Real.norm_eq_abs]
    calc ‖⟪x k ω, (y₁ - d₁) - (y₂ - d₂)⟫‖
        ≤ ‖x k ω‖ * ‖(y₁ - d₁) - (y₂ - d₂)‖ := norm_inner_le_norm _ _
      _ ≤ M * (‖y₁ - d₁‖ + ‖y₂ - d₂‖) := by
          refine mul_le_mul (hnorm_le k) (norm_sub_le _ _) (norm_nonneg _) hM_pos.le
      _ < M * (ε / (6 * M) + ε / (6 * M)) := by
          rw [dist_eq_norm] at hd₁_dist hd₂_dist
          exact mul_lt_mul_of_pos_left (add_lt_add hd₁_dist hd₂_dist) hM_pos
      _ = ε / 3 := by field_simp; ring
  have hmid : dist ⟪x m ω, d₁ - d₂⟫ ⟪x n ω, d₁ - d₂⟫ < ε / 3 := hN m hm n hn
  rw [Real.dist_eq] at hmid ⊢
  calc |⟪x m ω, y₁ - y₂⟫ - ⟪x n ω, y₁ - y₂⟫|
      = |(⟪x m ω, y₁ - y₂⟫ - ⟪x m ω, d₁ - d₂⟫) +
          (⟪x m ω, d₁ - d₂⟫ - ⟪x n ω, d₁ - d₂⟫) +
          (⟪x n ω, d₁ - d₂⟫ - ⟪x n ω, y₁ - y₂⟫)| := by ring_nf
    _ ≤ |⟪x m ω, y₁ - y₂⟫ - ⟪x m ω, d₁ - d₂⟫| +
          |⟪x m ω, d₁ - d₂⟫ - ⟪x n ω, d₁ - d₂⟫| +
          |⟪x n ω, d₁ - d₂⟫ - ⟪x n ω, y₁ - y₂⟫| := by
        linarith [abs_add_le (⟪x m ω, y₁ - y₂⟫ - ⟪x m ω, d₁ - d₂⟫ +
          (⟪x m ω, d₁ - d₂⟫ - ⟪x n ω, d₁ - d₂⟫)) (⟪x n ω, d₁ - d₂⟫ - ⟪x n ω, y₁ - y₂⟫),
          abs_add_le (⟪x m ω, y₁ - y₂⟫ - ⟪x m ω, d₁ - d₂⟫) (⟪x m ω, d₁ - d₂⟫ - ⟪x n ω, d₁ - d₂⟫)]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have hm' := happrox m
        have hn' := happrox n
        rw [abs_sub_comm] at hn'
        linarith
    _ = ε := by ring

/-- **Stochastic Opial weak convergence criterion:** on a separable real Hilbert space `H`, if
`S` is nonempty, each `x k : Ω → H` is measurable, `(x_k)` is almost surely bounded,
`⟪x_k, y₁ - y₂⟫` converges almost surely for each pair `y₁, y₂ ∈ S`, and all sequential weak
cluster points of `(x_k)` belong to `S` almost surely, then there exists a measurable `S`-valued
random vector `xBar : Ω → H` such that `x_k ⇀ xBar` almost surely. -/
theorem stoch_opial_ae_weak_tendsto [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℕ → Ω → H}
    (hx_meas : ∀ k, Measurable (x k))
    (hbdd : ∀ᵐ ω ∂P, IsBounded (range (fun k ↦ x k ω)))
    (hinner : ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      ∀ᵐ ω ∂P, ∃ β : ℝ, Tendsto (fun k ↦ ⟪x k ω, y₁ - y₂⟫) atTop (𝓝 β))
    (hcl : ∀ᵐ ω ∂P, Optimization.weakSeqClusterSet (fun k ↦ x k ω) ⊆ S) :
    ∃ xBar : Ω → H, Measurable xBar ∧ (∀ ω, xBar ω ∈ S) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xBar ω))) := by
  classical
  obtain ⟨ΩTilde, hΩm, hΩ1, hTilde⟩ := stoch_opial_ae_inner_tendsto hbdd hinner
  have hTilde_ae : ∀ᵐ ω ∂P, ω ∈ ΩTilde := by
    rw [ae_iff, show {ω | ¬ ω ∈ ΩTilde} = ΩTildeᶜ from rfl]
    exact (prob_compl_eq_zero_iff hΩm).mpr hΩ1
  obtain ⟨Ωgood, hΩgm, hΩg1, hgood⟩ := exists_measurable_full_subset_of_ae (hTilde_ae.and hcl)
  have hweak_all : ∀ ω ∈ Ωgood, ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    intro ω hω
    obtain ⟨hωT, hωC⟩ := hgood ω hω
    obtain ⟨hbω, hinω⟩ := hTilde ω hωT
    refine opial_weak_converge_of_inner_tendsto hbω hωC fun y₁ hy₁ y₂ hy₂ ↦ ?_
    exact hinω y₂ hy₂ y₁ hy₁
  obtain ⟨s₀, hs₀⟩ := hS
  let xBar : Ω → H := fun ω ↦ if hω : ω ∈ Ωgood then (hweak_all ω hω).choose else s₀
  have hxBar_mem : ∀ ω, xBar ω ∈ S := fun ω ↦ by
    dsimp [xBar]
    split_ifs with hω
    · exact (hweak_all ω hω).choose_spec.1.1
    · exact hs₀
  have hxBar_tendsto : ∀ ω ∈ Ωgood,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xBar ω))) := by
    intro ω hω
    dsimp [xBar]
    split_ifs
    exact (hweak_all ω hω).choose_spec.1.2
  have hxBar_inner_meas : ∀ u : H, Measurable (fun ω ↦ ⟪u, xBar ω⟫) := by
    intro u
    let g : Ω → ℝ := fun ω ↦
      if ω ∈ Ωgood then (liminf (fun k ↦ (⟪u, x k ω⟫ : EReal)) atTop).toReal else ⟪u, s₀⟫
    have hg_meas : Measurable g := by
      have hlim_meas : Measurable (fun ω ↦ (liminf (fun k ↦ (⟪u, x k ω⟫ : EReal)) atTop).toReal) :=
        Measurable.ereal_toReal <| Measurable.liminf fun k ↦
          continuous_coe_real_ereal.measurable.comp
            ((innerSL ℝ u).continuous.measurable.comp (hx_meas k))
      exact Measurable.ite hΩgm hlim_meas measurable_const
    have hge_eq : (fun ω ↦ ⟪u, xBar ω⟫) = g := by
      ext ω
      dsimp [g]
      split_ifs with hω
      · have hlim_u : Tendsto (fun k ↦ ⟪u, x k ω⟫) atTop (𝓝 ⟪u, xBar ω⟫) := by
          simpa only [innerSL_apply_apply] using
            (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hxBar_tendsto ω hω))
              (innerSL ℝ u)
        have hlim_ereal : Tendsto (fun k ↦ (⟪u, x k ω⟫ : EReal)) atTop (𝓝 (⟪u, xBar ω⟫ : EReal)) :=
          (continuous_coe_real_ereal.tendsto _).comp hlim_u
        rw [hlim_ereal.liminf_eq, EReal.toReal_coe]
      · dsimp [xBar]
        split_ifs
        rfl
    rwa [hge_eq]
  have hxBar_meas : Measurable xBar := by
    obtain ⟨d, hd⟩ := exists_dense_seq H
    let U : ℕ → Submodule ℝ H := fun n ↦ span ℝ (d '' Iic n)
    have hU : Monotone U := fun _ _ hmn ↦ span_mono (image_mono (Iic_subset_Iic.2 hmn))
    have : ∀ n, FiniteDimensional ℝ (U n) := fun n ↦
      FiniteDimensional.span_of_finite ℝ ((finite_Iic n).image d)
    have hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure := by
      intro v _
      rw [← SetLike.mem_coe, topologicalClosure_coe]
      refine closure_mono ?_ (hd v)
      rintro _ ⟨n, rfl⟩
      exact mem_iSup_of_mem n (subset_span ⟨n, self_mem_Iic, rfl⟩)
    refine measurable_of_tendsto_metrizable (fun n ↦ ?_)
      (tendsto_pi_nhds.mpr fun ω ↦ starProjection_tendsto_self U hU (xBar ω) hdense)
    let b := stdOrthonormalBasis ℝ (U n)
    have hproj : (fun ω ↦ (U n).starProjection (xBar ω)) =
        fun ω ↦ ∑ i, ⟪(b i : H), xBar ω⟫ • (b i : H) := by
      ext ω
      rw [starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
    rw [hproj]
    exact Finset.measurable_sum _ fun i _ ↦ (hxBar_inner_meas (b i)).smul_const (b i : H)
  refine ⟨xBar, hxBar_meas, hxBar_mem, ?_⟩
  have hΩg_ae : ∀ᵐ ω ∂P, ω ∈ Ωgood := by
    rw [ae_iff, show {ω | ¬ ω ∈ Ωgood} = Ωgoodᶜ from rfl]
    exact (prob_compl_eq_zero_iff hΩgm).mpr hΩg1
  exact hΩg_ae.mono hxBar_tendsto

end StochasticOpial

end Papers.arxiv_2511_12665

end
