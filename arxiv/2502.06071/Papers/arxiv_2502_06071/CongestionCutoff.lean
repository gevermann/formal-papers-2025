module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.LoadMatrixBounds
public import Papers.arxiv_2502_06071.MatrixCoupling
public import Papers.arxiv_2502_06071.CongestionLower
public import Papers.arxiv_2502_06071.HittingTime
public import PaperLib.Probability.MixingCutoff.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 3 Cutoff Theorems and Main Theorem (`Thm:Gibbs`) for Congestion Dynamics

This module formalizes the Section 3 cutoff upper bound, the main
mixing-time cutoff theorem, and the canonical
`ProbabilityTheory.HasCutoff` theorem for the Glauber congestion dynamics on `ConfigSpace Q n κ`,
together with an intended-domain joint non-vacuity sanity check, under standard Lean axioms.

## Main declarations

* Upper bound: `glauberMaxTvDist_upper_explicit`,
  `glauberMaxTvDist_upper_window_bound`, `tendsto_limsup_glauberMaxTvDist_upper`.
* Main cutoff: `glauberMixingTime_cutoff`, `hasCutoff_glauberMaxTvDist`.
* Joint non-vacuity check: `joint_nonvacuity_glauberCutoff`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* `\label{Thm:Gibbs}` (lines 133–148) and `\label{Thm:upper}` (lines 1795–1910).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2502_06071

/-! ### 0. Pushforward Total-Variation and Markov Monotonicity Helpers -/

private def pushforwardDist {S T : Type*} [Fintype S] [DecidableEq T]
    (g : S → T) (μ : S → ℝ) (b : T) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), μ a

private lemma isProbDist_pushforwardDist {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (g : S → T) {μ : S → ℝ} (hμ : IsProbDist μ) : IsProbDist (pushforwardDist g μ) := by
  refine ⟨fun b ↦ Finset.sum_nonneg fun a _ ↦ hμ.1 a, ?_⟩
  simp only [pushforwardDist]
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) μ).trans hμ.2

private lemma tvDistVec_pushforward_vecMul_le_double_sum {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] (P : Matrix S S ℝ) (g : S → T) {μ₁ μ₂ : S → ℝ}
    (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) :
    tvDistVec (pushforwardDist g (μ₁ ᵥ* P)) (pushforwardDist g (μ₂ ᵥ* P)) ≤
      ∑ x : S, ∑ z : S,
        μ₁ x * μ₂ z * tvDistVec (pushforwardDist g (P x)) (pushforwardDist g (P z)) := by
  have hpush : ∀ (ν : S → ℝ) (b : T),
      pushforwardDist g (ν ᵥ* P) b = ∑ x : S, ν x * pushforwardDist g (P x) b := fun ν b ↦ by
    simp only [pushforwardDist, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiff : ∀ b : T,
      pushforwardDist g (μ₁ ᵥ* P) b - pushforwardDist g (μ₂ ᵥ* P) b =
        ∑ x : S, ∑ z : S,
          μ₁ x * μ₂ z * (pushforwardDist g (P x) b - pushforwardDist g (P z) b) := fun b ↦ by
    have h1 : pushforwardDist g (μ₁ ᵥ* P) b =
        ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * pushforwardDist g (P x) b := by
      rw [hpush μ₁ b]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show ∑ z : S, μ₁ x * μ₂ z * pushforwardDist g (P x) b =
        μ₁ x * pushforwardDist g (P x) b * ∑ z : S, μ₂ z by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hμ₂.2, mul_one]
    have h2 : pushforwardDist g (μ₂ ᵥ* P) b =
        ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * pushforwardDist g (P z) b := by
      rw [hpush μ₂ b, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show ∑ x : S, μ₁ x * μ₂ z * pushforwardDist g (P z) b =
        (∑ x : S, μ₁ x) * (μ₂ z * pushforwardDist g (P z) b) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hμ₁.2, one_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hsum : ∑ b : T, |pushforwardDist g (μ₁ ᵥ* P) b - pushforwardDist g (μ₂ ᵥ* P) b| ≤
      ∑ x : S, ∑ z : S, μ₁ x * μ₂ z *
        ∑ b : T, |pushforwardDist g (P x) b - pushforwardDist g (P z) b| := by
    calc ∑ b : T, |pushforwardDist g (μ₁ ᵥ* P) b - pushforwardDist g (μ₂ ᵥ* P) b|
        = ∑ b : T, |∑ x : S, ∑ z : S,
            μ₁ x * μ₂ z * (pushforwardDist g (P x) b - pushforwardDist g (P z) b)| :=
          Finset.sum_congr rfl fun b _ ↦ by rw [hdiff b]
      _ ≤ ∑ b : T, ∑ x : S, ∑ z : S,
            |μ₁ x * μ₂ z * (pushforwardDist g (P x) b - pushforwardDist g (P z) b)| :=
          Finset.sum_le_sum fun b _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ b : T, ∑ x : S, ∑ z : S,
            μ₁ x * μ₂ z * |pushforwardDist g (P x) b - pushforwardDist g (P z) b| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun z _ ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hμ₁.1 x) (hμ₂.1 z))]
      _ = ∑ x : S, ∑ b : T, ∑ z : S,
            μ₁ x * μ₂ z * |pushforwardDist g (P x) b - pushforwardDist g (P z) b| :=
          Finset.sum_comm
      _ = ∑ x : S, ∑ z : S, ∑ b : T,
            μ₁ x * μ₂ z * |pushforwardDist g (P x) b - pushforwardDist g (P z) b| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x : S, ∑ z : S, μ₁ x * μ₂ z *
            ∑ b : T, |pushforwardDist g (P x) b - pushforwardDist g (P z) b| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.mul_sum _ _ _).symm
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ b : T,
          |pushforwardDist g (μ₁ ᵥ* P) b - pushforwardDist g (μ₂ ᵥ* P) b|
      ≤ (1 / 2 : ℝ) * ∑ x : S, ∑ z : S, μ₁ x * μ₂ z *
          ∑ b : T, |pushforwardDist g (P x) b - pushforwardDist g (P z) b| :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ x : S, ∑ z : S,
          μ₁ x * μ₂ z * tvDistVec (pushforwardDist g (P x)) (pushforwardDist g (P z)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [tvDistVec_apply]; ring

private lemma tvDistVec_vecMul_stationary_le {S : Type*} [Fintype S]
    (P : Matrix S S ℝ) {ν π : S → ℝ} (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* P) π ≤ ∑ x : S, ν x * tvDistVec (P x) π := by
  have hdiff : ∀ y : S, (ν ᵥ* P) y - π y = ∑ x : S, ν x * (P x y - π y) := fun y ↦ by
    have hπy : π y = ∑ x : S, ν x * π y := by rw [← Finset.sum_mul, hν.2, one_mul]
    simp only [Matrix.vecMul, dotProduct]
    conv_lhs => rw [hπy]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hsum : ∑ y : S, |(ν ᵥ* P) y - π y| ≤ ∑ x : S, ν x * ∑ y : S, |P x y - π y| := by
    calc ∑ y : S, |(ν ᵥ* P) y - π y|
        = ∑ y : S, |∑ x : S, ν x * (P x y - π y)| :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hdiff y]
      _ ≤ ∑ y : S, ∑ x : S, |ν x * (P x y - π y)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : S, ∑ x : S, ν x * |P x y - π y| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg (hν.1 x)]
      _ = ∑ x : S, ∑ y : S, ν x * |P x y - π y| := Finset.sum_comm
      _ = ∑ x : S, ν x * ∑ y : S, |P x y - π y| :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ y : S, |(ν ᵥ* P) y - π y|
      ≤ (1 / 2 : ℝ) * ∑ x : S, ν x * ∑ y : S, |P x y - π y| :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ x : S, ν x * tvDistVec (P x) π := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [tvDistVec_apply]; ring

private lemma glauberMaxTvDist_nonneg_le_one {Q n κ : ℕ} (h : n ≤ κ * Q) (t : ℕ) :
    0 ≤ glauberMaxTvDist Q n κ t ∧ glauberMaxTvDist Q n κ t ≤ 1 := by
  rw [glauberMaxTvDist_def]
  refine ⟨Matrix.maxTvDist_nonneg _ _ _, Matrix.maxTvDist_le_of_forall zero_le_one fun ν hν ↦ ?_⟩
  exact tvDistVec_le_one (((isStochasticMatrix_glauberMatrix Q n κ).pow t).vecMul_isProbDist hν)
    (isProbDist_gibbsDist h)

private lemma glauberMaxTvDist_antitone (Q n κ : ℕ) : Antitone (glauberMaxTvDist Q n κ) :=
  fun s t hst ↦ by
    rw [glauberMaxTvDist_def, glauberMaxTvDist_def]
    exact Matrix.maxTvDist_antitone (isStochasticMatrix_glauberMatrix Q n κ)
      (isStationaryMeasure_glauberMatrix_gibbsDist Q n κ) hst

private lemma isProbDist_glauber_pow_row (Q n κ t : ℕ) (σ : ConfigSpace Q n κ) :
    IsProbDist (((glauberMatrix Q n κ) ^ t) σ) :=
  ⟨fun τ ↦ ((isStochasticMatrix_glauberMatrix Q n κ).pow t).nonneg σ τ,
    ((isStochasticMatrix_glauberMatrix Q n κ).pow t).row_sum σ⟩

private lemma floor_mul_le_self_g {N : ℕ} {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    ⌊ρ * (N : ℝ)⌋₊ ≤ N :=
  Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg N)).trans_eq (one_mul _))

/-! ### 1. Matrix-Coupling Coalescence Bound and Theorem `Thm:upper` -/

private lemma markovChainLaw_matrixCoupling_eval_zero_ae {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (σ₀ : ConfigSpace Q n κ) (p : ConfigSpace Q n κ × ConfigSpace Q n κ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac p) (matrixCouplingKernel Q n κ ρ δ cStar σ₀)),
      ω 0 = p := by
  let μ := markovChainLaw (Measure.dirac p) (matrixCouplingKernel Q n κ ρ δ cStar σ₀)
  have hmeas : μ.real {ω | ω 0 = p} = 1 := by
    rw [markovChainLaw_dirac_eval_singleton
      (isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀)
      (matrixCouplingKernel_apply_singleton Q n κ ρ δ cStar σ₀) p 0 p]
    simp
  have hset : MeasurableSet {ω : ℕ → ConfigSpace Q n κ × ConfigSpace Q n κ | ω 0 = p} := by
    change MeasurableSet ((fun ω : ℕ → ConfigSpace Q n κ × ConfigSpace Q n κ ↦ ω 0) ⁻¹' {p})
    exact measurable_pi_apply 0 (measurableSet_singleton p)
  rw [ae_iff]
  change μ {ω | ω 0 = p}ᶜ = 0
  rw [measure_compl hset (measure_ne_top _ _), measure_univ,
    (ENNReal.toReal_eq_one_iff _).mp hmeas, tsub_self]

/-- Coalescence total-variation bound for the projected load-matrix distributions under
`matrixCouplingKernel` from two configurations in $\mathcal{S}(\sigma_0, R / \sqrt{n})$. -/
private lemma matrix_coupling_tvDist_le {Q κ : ℕ} {ρ δ c_s α R : ℝ}
    (hQ : 2 ≤ Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (loadMatrixGoodConstant Q ρ * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ)))
    (hα : 0 < α) (hR : 0 < R)
    (hn_pos : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    (hR_le : R / Real.sqrt (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ) ≤ δ)
    (hT_le : ⌈α * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)⌉₊ ≤ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ ^ 2)
    (hKT : 32 * (Q : ℝ) ^ 3 / α ≤ (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ))
    (hexp_le : 4 * Real.exp (-c_s * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)) ≤
      4 * (Q : ℝ) ^ 2 * R / Real.sqrt α)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ)
    (hstay_comb : ∀ ζ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ,
      ζ ∈ configMatrixGoodSet σ₀ δ →
      (glauberChainLaw Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ (Measure.dirac ζ)).real
        (⋃ t ≤ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ ^ 2,
          {ω | ω t ∉ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ (2 * δ) ∩
            configMatrixGoodSet σ₀ (loadMatrixGoodConstant Q ρ * Real.sqrt δ)}) ≤
        2 * Real.exp (-c_s * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)))
    {σ_star τ_star : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ_star : σ_star ∈ configMatrixGoodSet σ₀ (R / Real.sqrt (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)))
    (hτ_star : τ_star ∈ configMatrixGoodSet σ₀ (R / Real.sqrt (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ))) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    let T : ℕ := ⌈α * (n : ℝ)⌉₊
    tvDistVec
      (pushforwardDist (toLoadMatrix σ₀) (((glauberMatrix Q n κ) ^ T) σ_star))
      (pushforwardDist (toLoadMatrix σ₀) (((glauberMatrix Q n κ) ^ T) τ_star)) ≤
      10 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
  intro n T
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (mul_pos hα hnr)
  have hδlt : δ < ρ / (2 * (Q : ℝ)) := by
    have h1 : δ ≤ ρ / (8 * (Q : ℝ)) := (le_max_left _ _).trans hmax
    have h2 : ρ / (8 * (Q : ℝ)) < ρ / (2 * (Q : ℝ)) :=
      div_lt_div_of_pos_left hρ0 (by positivity) (by linarith)
    exact lt_of_le_of_lt h1 h2
  let cStar : ℝ := loadMatrixGoodConstant Q ρ
  let S := ConfigSpace Q n κ × ConfigSpace Q n κ
  let goodPair : Set (ConfigSpace Q n κ) :=
    configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ)
  let P_pair :=
    markovChainLaw (Measure.dirac (σ_star, τ_star)) (matrixCouplingKernel Q n κ ρ δ cStar σ₀)
  have hmap_fst_meas : Measurable (fun ω : ℕ → S ↦ fun t ↦ (ω t).1) :=
    measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hmap_snd_meas : Measurable (fun ω : ℕ → S ↦ fun t ↦ (ω t).2) :=
    measurable_pi_iff.mpr fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have hfst_law :
      P_pair.map (fun ω t ↦ (ω t).1) = glauberChainLaw Q n κ (Measure.dirac σ_star) := by
    rw [Measure.markovChainLaw_map_fst_of_isCoupling _
      (matrixCouplingKernel_isCoupling Q n κ ρ δ cStar σ₀), glauberChainLaw_def]
    congr 1; rw [Measure.fst, Measure.map_dirac' measurable_fst]
  have hsnd_law :
      P_pair.map (fun ω t ↦ (ω t).2) = glauberChainLaw Q n κ (Measure.dirac τ_star) := by
    rw [Measure.markovChainLaw_map_snd_of_isCoupling _
      (matrixCouplingKernel_isCoupling Q n κ ρ δ cStar σ₀), glauberChainLaw_def]
    congr 1; rw [Measure.snd, Measure.map_dirac' measurable_snd]
  have hpush_law : ∀ (ζ : ConfigSpace Q n κ) (M : LoadMatrixSpace σ₀),
      pushforwardDist (toLoadMatrix σ₀) (((glauberMatrix Q n κ) ^ T) ζ) M =
        (glauberChainLaw Q n κ (Measure.dirac ζ)).real {ω | toLoadMatrix σ₀ (ω T) = M} := by
    intro ζ M
    simp only [pushforwardDist]
    have hpt : ∀ σ : ConfigSpace Q n κ,
        ((glauberMatrix Q n κ) ^ T) ζ σ =
          (glauberChainLaw Q n κ (Measure.dirac ζ)).real {ω | ω T = σ} := fun σ ↦ by
      rw [glauberChainLaw_def, markovChainLaw_dirac_eval_singleton
        (isStochasticMatrix_glauberMatrix Q n κ) (glauberKernel_apply_singleton Q n κ) ζ T σ]
    simp_rw [hpt]
    have hbi := measureReal_biUnion_finset (μ := glauberChainLaw Q n κ (Measure.dirac ζ))
      (s := Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoadMatrix σ₀ σ = M))
      (f := fun σ : ConfigSpace Q n κ ↦ {ω : ℕ → ConfigSpace Q n κ | ω T = σ})
      (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (Eq.trans h1.symm h2))
      (fun a _ ↦ show MeasurableSet ((fun ω : ℕ → ConfigSpace Q n κ ↦ ω T) ⁻¹' {a}) from
        measurable_pi_apply T (measurableSet_singleton a))
    rw [← hbi]; congr 1; ext ω; simp
  have htv_le : tvDistVec
      (pushforwardDist (toLoadMatrix σ₀) (((glauberMatrix Q n κ) ^ T) σ_star))
      (pushforwardDist (toLoadMatrix σ₀) (((glauberMatrix Q n κ) ^ T) τ_star)) ≤
      P_pair.real {ω | toLoadMatrix σ₀ (ω T).1 ≠ toLoadMatrix σ₀ (ω T).2} := by
    refine tvDistVec_pushforward_le_of_coupling (P := P_pair)
      (X := fun ω : ℕ → S ↦ (ω T).1) (Y := fun ω : ℕ → S ↦ (ω T).2) (g := toLoadMatrix σ₀)
      ((Measurable.of_discrete (f := toLoadMatrix σ₀)).comp
        (measurable_fst.comp (measurable_pi_apply T)))
      ((Measurable.of_discrete (f := toLoadMatrix σ₀)).comp
        (measurable_snd.comp (measurable_pi_apply T)))
      (fun M ↦ ?_) (fun M ↦ ?_)
    · rw [hpush_law σ_star M, ← hfst_law, Measure.real,
        show ({ω : ℕ → ConfigSpace Q n κ | toLoadMatrix σ₀ (ω T) = M} : Set _) =
          (toLoadMatrix σ₀ ∘ fun ω : ℕ → ConfigSpace Q n κ ↦ ω T) ⁻¹' {M} from rfl,
        Measure.map_apply hmap_fst_meas
          (((Measurable.of_discrete (f := toLoadMatrix σ₀)).comp (measurable_pi_apply T))
            (measurableSet_singleton M))]
      rfl
    · rw [hpush_law τ_star M, ← hsnd_law, Measure.real,
        show ({ω : ℕ → ConfigSpace Q n κ | toLoadMatrix σ₀ (ω T) = M} : Set _) =
          (toLoadMatrix σ₀ ∘ fun ω : ℕ → ConfigSpace Q n κ ↦ ω T) ⁻¹' {M} from rfl,
        Measure.map_apply hmap_snd_meas
          (((Measurable.of_discrete (f := toLoadMatrix σ₀)).comp (measurable_pi_apply T))
            (measurableSet_singleton M))]
      rfl
  let D : ℕ → (ℕ → S) → ℝ := fun t ω ↦ matrixDiscrepancy σ₀ (ω t).1 (ω t).2
  have hne_le_hit : P_pair.real {ω | toLoadMatrix σ₀ (ω T).1 ≠ toLoadMatrix σ₀ (ω T).2} ≤
      P_pair.real {ω | (T : ℕ∞) < hittingTimeZero D ω} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [matrixCoupling_ae_zero_of_hit Q n κ ρ δ cStar σ₀
      (Measure.dirac (σ_star, τ_star)) T] with ω hhit hne
    rw [lt_hittingTimeZero_iff]
    intro s hs
    have hsne : matrixDiscrepancy σ₀ (ω s).1 (ω s).2 ≠ 0 := fun hz ↦
      hne (matrixDiscrepancy_eq_zero_iff.mp (hhit ⟨s, hs, hz⟩))
    exact lt_of_le_of_ne (matrixDiscrepancy_nonneg _ _ _) (Ne.symm hsne)
  let G : ℕ → Set (ℕ → S) := fun s ↦ {ω | (ω s).1 ∈ goodPair ∧ (ω s).2 ∈ goodPair}
  have hG_meas : ∀ s : ℕ, MeasurableSet[Filtration.piLE s] (G s) := fun s ↦ by
    have hset : MeasurableSet {p : S | p.1 ∈ goodPair ∧ p.2 ∈ goodPair} :=
      DiscreteMeasurableSpace.forall_measurableSet _
    exact hset.preimage (Filtration.adapted_piLE s)
  let c : ℝ := 1 / (2 * (Q : ℝ) ^ 3)
  let M : ℝ := Real.sqrt (Q : ℝ) * R * Real.sqrt (n : ℝ)
  have hpos_u : ∀ u : Fin Q, 0 < loadCount σ₀.1 u :=
    fun u ↦ (loadCount_gt_of_mem_configGoodSet hQpos hρ0 hδlt hσ₀ hκ u).2.2
  have hhit_inter : P_pair.real ({ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ ⋂ s ≤ T, G s) ≤
      4 * M / Real.sqrt (c * (T : ℝ)) := by
    have hD_adp : StronglyAdapted (Filtration.piLE : Filtration ℕ _) D := fun t ↦
      (Measurable.of_discrete (f := fun p : S ↦ matrixDiscrepancy σ₀ p.1 p.2)).stronglyMeasurable
        |>.comp_measurable (Filtration.adapted_piLE t)
    have h0_le : ∀ᵐ ω ∂P_pair, D 0 ω ≤ M :=
      (markovChainLaw_matrixCoupling_eval_zero_ae (ρ := ρ) (δ := δ) (cStar := cStar) σ₀
        (σ_star, τ_star)).mono fun ω hω ↦ by
        dsimp only [D, M]; rw [hω]
        exact matrixDiscrepancy_le_of_mem_configMatrixGoodSet hpos_u hσ_star hτ_star
    have hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P_pair, ω ∈ G t → (t : ℕ∞) < hittingTimeZero D ω →
        P_pair[fun ω' ↦ D (t + 1) ω' - D t ω' | Filtration.piLE t] ω ≤ 0 := fun t ↦
      (matrixCoupling_condExp_nonpos hQpos hκ hρ0 hρ1 hmax rfl hσ₀
        (Measure.dirac (σ_star, τ_star)) t).mono fun ω hce hGt hlt ↦
          hce hGt.1 hGt.2 ((lt_hittingTimeZero_iff.mp hlt) t le_rfl)
    have hvar : ∀ t : ℕ, ∀ᵐ ω ∂P_pair, ω ∈ G t → (t : ℕ∞) < hittingTimeZero D ω →
        c ≤ P_pair[fun ω' ↦ (D (t + 1) ω' - D t ω') ^ 2 | Filtration.piLE t] ω -
          (P_pair[fun ω' ↦ D (t + 1) ω' - D t ω' | Filtration.piLE t] ω) ^ 2 := fun t ↦
      (matrixCoupling_condVar_ge hQpos hκ hρ0 hρ1 hmax rfl hσ₀
        (Measure.dirac (σ_star, τ_star)) t).mono fun ω hcv hGt hlt ↦
          hcv hGt.1 hGt.2 ((lt_hittingTimeZero_iff.mp hlt) t le_rfl)
    have hKT_sqrt : 2 * (2 : ℝ) ≤ Real.sqrt (c * (T : ℝ)) := by
      have h1 : 32 * (Q : ℝ) ^ 3 ≤ α * (n : ℝ) := by
        have := (div_le_iff₀ hα).mp hKT; linarith
      have h2 : 32 * (Q : ℝ) ^ 3 ≤ (T : ℝ) := h1.trans (Nat.le_ceil _)
      have h3 : (4 : ℝ) ^ 2 ≤ c * (T : ℝ) := by
        dsimp only [c]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    exact hittingTime_gt_inter_le_of_condExp_nonpos_condVar_ge (ℱ := Filtration.piLE)
      hD_adp hG_meas (by positivity) (by norm_num) (by positivity)
      (fun _ ↦ Eventually.of_forall fun _ ↦ matrixDiscrepancy_nonneg _ _ _)
      h0_le (fun t ↦ matrixCoupling_ae_step_discrepancy_le_two Q n κ ρ δ cStar σ₀
        (Measure.dirac (σ_star, τ_star)) t)
      hdrift hvar hT_pos hKT_sqrt
  have hmain_bound : 4 * M / Real.sqrt (c * (T : ℝ)) ≤ 6 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
    have hcT_ge : α * (n : ℝ) / (2 * (Q : ℝ) ^ 3) ≤ c * (T : ℝ) := by
      dsimp only [c]; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have hsqrt_ge : Real.sqrt α * Real.sqrt (n : ℝ) /
        (Real.sqrt 2 * (Q : ℝ) * Real.sqrt (Q : ℝ)) ≤ Real.sqrt (c * (T : ℝ)) := by
      have hq3 : Real.sqrt (2 * (Q : ℝ) ^ 3) = Real.sqrt 2 * (Q : ℝ) * Real.sqrt (Q : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show (Q : ℝ) ^ 3 = (Q : ℝ) ^ 2 * (Q : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQr.le, mul_assoc]
      have heq : Real.sqrt (α * (n : ℝ) / (2 * (Q : ℝ) ^ 3)) =
          Real.sqrt α * Real.sqrt (n : ℝ) / (Real.sqrt 2 * (Q : ℝ) * Real.sqrt (Q : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hα.le, hq3]
      rw [← heq]; exact Real.sqrt_le_sqrt hcT_ge
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc 4 * M / Real.sqrt (c * (T : ℝ))
        ≤ 4 * M / (Real.sqrt α * Real.sqrt (n : ℝ) /
            (Real.sqrt 2 * (Q : ℝ) * Real.sqrt (Q : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
      _ = 4 * Real.sqrt 2 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
          dsimp only [M]
          have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnr).ne'
          have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
          have hsQ : Real.sqrt (Q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQr).ne'
          have hsqQ : Real.sqrt (Q : ℝ) ^ 2 = (Q : ℝ) := Real.sq_sqrt hQr.le
          field_simp [hsn, hsα, hsQ, hQr.ne']
          rw [hsqQ]
      _ ≤ 4 * (3 / 2 : ℝ) * (Q : ℝ) ^ 2 * R / Real.sqrt α := by gcongr
      _ = 6 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by ring
  have hbad_meas : MeasurableSet (⋃ t ≤ n ^ 2,
      {ω : ℕ → ConfigSpace Q n κ | ω t ∉ goodPair}) := by
    rw [show (⋃ t ≤ n ^ 2, {ω : ℕ → ConfigSpace Q n κ | ω t ∉ goodPair}) =
        ⋃ t ∈ Finset.Iic (n ^ 2), (fun ω : ℕ → ConfigSpace Q n κ ↦ ω t) ⁻¹' goodPairᶜ by
      ext ω; simp]
    exact Finset.measurableSet_biUnion _ fun t _ ↦ measurable_pi_apply t trivial
  have hσ_δ : σ_star ∈ configMatrixGoodSet σ₀ δ :=
    mem_configMatrixGoodSet_iff.mpr fun u ↦ (mem_configMatrixGoodSet_iff.mp hσ_star u).trans hR_le
  have hτ_δ : τ_star ∈ configMatrixGoodSet σ₀ δ :=
    mem_configMatrixGoodSet_iff.mpr fun u ↦ (mem_configMatrixGoodSet_iff.mp hτ_star u).trans hR_le
  have hbad1 : P_pair.real (⋃ s ≤ T, {ω | (ω s).1 ∉ goodPair}) ≤ 2 * Real.exp (-c_s * (n : ℝ)) := by
    have hsub : (⋃ s ≤ T, {ω : ℕ → S | (ω s).1 ∉ goodPair}) ⊆
        (fun ω : ℕ → S ↦ fun t ↦ (ω t).1) ⁻¹'
          (⋃ t ≤ n ^ 2, {ω' : ℕ → ConfigSpace Q n κ | ω' t ∉ goodPair}) := by
      intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      obtain ⟨s, hs, hns⟩ := hω; exact ⟨s, hs.trans hT_le, hns⟩
    refine (measureReal_mono hsub).trans ?_
    rw [Measure.real, ← Measure.map_apply hmap_fst_meas hbad_meas, hfst_law, ← Measure.real]
    exact hstay_comb σ_star hσ_δ
  have hbad2 : P_pair.real (⋃ s ≤ T, {ω | (ω s).2 ∉ goodPair}) ≤ 2 * Real.exp (-c_s * (n : ℝ)) := by
    have hsub : (⋃ s ≤ T, {ω : ℕ → S | (ω s).2 ∉ goodPair}) ⊆
        (fun ω : ℕ → S ↦ fun t ↦ (ω t).2) ⁻¹'
          (⋃ t ≤ n ^ 2, {ω' : ℕ → ConfigSpace Q n κ | ω' t ∉ goodPair}) := by
      intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      obtain ⟨s, hs, hns⟩ := hω; exact ⟨s, hs.trans hT_le, hns⟩
    refine (measureReal_mono hsub).trans ?_
    rw [Measure.real, ← Measure.map_apply hmap_snd_meas hbad_meas, hsnd_law, ← Measure.real]
    exact hstay_comb τ_star hτ_δ
  have hsplit : {ω : ℕ → S | (T : ℕ∞) < hittingTimeZero D ω} ⊆
      ({ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ ⋂ s ≤ T, G s) ∪
      ((⋃ s ≤ T, {ω | (ω s).1 ∉ goodPair}) ∪ (⋃ s ≤ T, {ω | (ω s).2 ∉ goodPair})) := by
    intro ω hω
    by_cases hG : ω ∈ ⋂ s ≤ T, G s
    · exact Or.inl ⟨hω, hG⟩
    · refine Or.inr ?_
      simp only [Set.mem_iInter, G, Set.mem_ofPred_eq, not_forall, not_and] at hG
      obtain ⟨s, hs, hns⟩ := hG
      by_cases h1 : (ω s).1 ∈ goodPair
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs, hns h1⟩)
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨s, hs, h1⟩)
  have hprob_le : P_pair.real {ω | (T : ℕ∞) < hittingTimeZero D ω} ≤
      10 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
    have h1 := (measureReal_mono (μ := P_pair) hsplit).trans
      (measureReal_union_le (μ := P_pair) _ _)
    have h2 := measureReal_union_le (μ := P_pair)
      (⋃ s ≤ T, {ω | (ω s).1 ∉ goodPair}) (⋃ s ≤ T, {ω | (ω s).2 ∉ goodPair})
    linarith [hhit_inter.trans hmain_bound,
      show 6 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 4 * (Q : ℝ) ^ 2 * R / Real.sqrt α =
        10 * (Q : ℝ) ^ 2 * R / Real.sqrt α by ring]
  exact htv_le.trans (hne_le_hit.trans hprob_le)

/-- From any good configuration $\sigma_0 \in \mathcal{S}(\delta)$, the Glauber chain at time
$t_n + \lceil \alpha n \rceil$ satisfies the explicit coupling upper bound. -/
private lemma glauber_tvDist_from_good_le {Q κ : ℕ} {ρ δ c_s C α R : ℝ}
    (hQ : 2 ≤ Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (loadMatrixGoodConstant Q ρ * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ)))
    (hα : 0 < α) (hR : 1 < R)
    (hn_pos : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    (hR_le : R / Real.sqrt (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ) ≤ δ)
    (hT_le : ⌈α * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)⌉₊ ≤ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ ^ 2)
    (hKT : 32 * (Q : ℝ) ^ 3 / α ≤ (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ))
    (hexp_le : 4 * Real.exp (-c_s * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)) ≤
      4 * (Q : ℝ) ^ 2 * R / Real.sqrt α)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ)
    (hstay_comb : ∀ ζ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ,
      ζ ∈ configMatrixGoodSet σ₀ δ →
      (glauberChainLaw Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ (Measure.dirac ζ)).real
        (⋃ t ≤ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ ^ 2,
          {ω | ω t ∉ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ (2 * δ) ∩
            configMatrixGoodSet σ₀ (loadMatrixGoodConstant Q ρ * Real.sqrt δ)}) ≤
        2 * Real.exp (-c_s * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)))
    (hsq_dirac : (glauberChainLaw Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ (Measure.dirac σ₀)).real
      {ω | ω (glauberCutoffTime ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊) ∉
        configMatrixGoodSet σ₀ (R / Real.sqrt (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ))} ≤
      C * (Q : ℝ) ^ 2 / R)
    (hsq_stat : (glauberChainLaw Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ
        (toFiniteMeasure (gibbsDist (Q := Q) (n := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊) (κ := κ)))).real
      {ω | ω (glauberCutoffTime ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊) ∉
        configMatrixGoodSet σ₀ (R / Real.sqrt (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ))} ≤
      C * (Q : ℝ) ^ 2 / R) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    tvDistVec (((glauberMatrix Q n κ) ^ (glauberCutoffTime n + ⌈α * (n : ℝ)⌉₊)) σ₀) gibbsDist ≤
      10 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 2 * C * (Q : ℝ) ^ 2 / R := by
  classical
  intro n
  have hn_le : n ≤ κ * Q := floor_mul_le_self_g (by linarith)
  let P := glauberMatrix Q n κ
  let π := gibbsDist (Q := Q) (n := n) (κ := κ)
  let tn : ℕ := glauberCutoffTime n
  let T : ℕ := ⌈α * (n : ℝ)⌉₊
  let μ₁ : ConfigSpace Q n κ → ℝ := (P ^ tn) σ₀
  have hP := isStochasticMatrix_glauberMatrix Q n κ
  have hμ₁ : IsProbDist μ₁ := isProbDist_glauber_pow_row Q n κ tn σ₀
  have hπ : IsProbDist π := isProbDist_gibbsDist hn_le
  have hrow_eq : (P ^ (tn + T)) σ₀ = μ₁ ᵥ* P ^ T := by
    ext τ; simp only [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct, μ₁]
  have hstat_eq : π ᵥ* P ^ T = π := (isStationaryMeasure_glauberMatrix_gibbsDist Q n κ).pow T
  have hstat_push : loadMatrixStationaryDist σ₀ = pushforwardDist (toLoadMatrix σ₀) π :=
    funext fun M ↦ loadMatrixStationaryDist_def σ₀ M
  rw [tvDistVec_glauber_eq_loadMatrix σ₀ (tn + T), hstat_push]
  change tvDistVec (pushforwardDist (toLoadMatrix σ₀) ((P ^ (tn + T)) σ₀))
      (pushforwardDist (toLoadMatrix σ₀) π) ≤ _
  rw [hrow_eq, ← hstat_eq]
  refine (tvDistVec_pushforward_vecMul_le_double_sum (P ^ T) (toLoadMatrix σ₀) hμ₁ hπ).trans ?_
  let A : Set (ConfigSpace Q n κ) := configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))
  let B : ℝ := 10 * (Q : ℝ) ^ 2 * R / Real.sqrt α
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hterm_le : ∀ σ τ : ConfigSpace Q n κ,
      μ₁ σ * π τ * tvDistVec (pushforwardDist (toLoadMatrix σ₀) ((P ^ T) σ))
        (pushforwardDist (toLoadMatrix σ₀) ((P ^ T) τ)) ≤
        μ₁ σ * π τ * B + (if σ ∉ A then μ₁ σ * π τ else 0) +
          (if τ ∉ A then μ₁ σ * π τ else 0) := fun σ τ ↦ by
    have hprod_nn : 0 ≤ μ₁ σ * π τ := mul_nonneg (hμ₁.1 σ) (hπ.1 τ)
    have htv1 : tvDistVec (pushforwardDist (toLoadMatrix σ₀) ((P ^ T) σ))
        (pushforwardDist (toLoadMatrix σ₀) ((P ^ T) τ)) ≤ 1 :=
      tvDistVec_le_one (isProbDist_pushforwardDist _ (isProbDist_glauber_pow_row Q n κ T σ))
        (isProbDist_pushforwardDist _ (isProbDist_glauber_pow_row Q n κ T τ))
    by_cases hσA : σ ∈ A
    · by_cases hτA : τ ∈ A
      · simp only [hσA, hτA, not_true_eq_false, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left
          (matrix_coupling_tvDist_le hQ hκ hρ0 hρ1 hmax hα (by linarith) hn_pos hR_le hT_le
            hKT hexp_le hσ₀ hstay_comb hσA hτA) hprod_nn
      · simp only [hσA, hτA, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
        nlinarith [mul_nonneg hprod_nn hB_nn]
    · simp only [hσA, not_false_eq_true, ↓reduceIte]
      have hτ_nn : 0 ≤ if τ ∉ A then μ₁ σ * π τ else 0 := by split_ifs <;> linarith
      nlinarith [mul_nonneg hprod_nn hB_nn]
  have hsum_le : ∑ σ : ConfigSpace Q n κ, ∑ τ : ConfigSpace Q n κ,
        μ₁ σ * π τ * tvDistVec (pushforwardDist (toLoadMatrix σ₀) ((P ^ T) σ))
          (pushforwardDist (toLoadMatrix σ₀) ((P ^ T) τ)) ≤
      B + (∑ σ : ConfigSpace Q n κ, if σ ∉ A then μ₁ σ else 0) +
        (∑ τ : ConfigSpace Q n κ, if τ ∉ A then π τ else 0) := by
    have h1 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hterm_le σ τ
    simp_rw [Finset.sum_add_distrib] at h1
    have hgood : (∑ σ : ConfigSpace Q n κ, ∑ τ : ConfigSpace Q n κ, μ₁ σ * π τ * B) = B := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hπ.2, mul_one, hμ₁.2, one_mul]
    have hbad1 : (∑ σ : ConfigSpace Q n κ, ∑ τ : ConfigSpace Q n κ,
        if σ ∉ A then μ₁ σ * π τ else 0) =
        ∑ σ : ConfigSpace Q n κ, if σ ∉ A then μ₁ σ else 0 :=
      Finset.sum_congr rfl fun σ _ ↦ by
        split_ifs
        · simp
        · rw [← Finset.mul_sum, hπ.2, mul_one]
    have hbad2 : (∑ σ : ConfigSpace Q n κ, ∑ τ : ConfigSpace Q n κ,
        if τ ∉ A then μ₁ σ * π τ else 0) =
        ∑ τ : ConfigSpace Q n κ, if τ ∉ A then π τ else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ ↦ by
        split_ifs
        · simp
        · rw [← Finset.sum_mul, hμ₁.2, one_mul]
    linarith
  have htail1 : (∑ σ : ConfigSpace Q n κ, if σ ∉ A then μ₁ σ else 0) ≤ C * (Q : ℝ) ^ 2 / R := by
    have heq : (∑ σ : ConfigSpace Q n κ, if σ ∉ A then μ₁ σ else 0) =
        (glauberChainLaw Q n κ (Measure.dirac σ₀)).real {ω | ω tn ∉ A} := by
      rw [← Finset.sum_filter]
      have hpt : ∀ σ : ConfigSpace Q n κ,
          μ₁ σ = (glauberChainLaw Q n κ (Measure.dirac σ₀)).real {ω | ω tn = σ} := fun σ ↦ by
        rw [glauberChainLaw_def, markovChainLaw_dirac_eval_singleton hP
          (glauberKernel_apply_singleton Q n κ) σ₀ tn σ]
      simp_rw [hpt]
      have hbi := measureReal_biUnion_finset (μ := glauberChainLaw Q n κ (Measure.dirac σ₀))
        (s := Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ σ ∉ A))
        (f := fun σ : ConfigSpace Q n κ ↦ {ω : ℕ → ConfigSpace Q n κ | ω tn = σ})
        (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (Eq.trans h1.symm h2))
        (fun a _ ↦ show MeasurableSet ((fun ω : ℕ → ConfigSpace Q n κ ↦ ω tn) ⁻¹' {a}) from
          measurable_pi_apply tn (measurableSet_singleton a))
      rw [← hbi]; congr 1; ext ω; simp
    rw [heq]; exact hsq_dirac
  have htail2 : (∑ τ : ConfigSpace Q n κ, if τ ∉ A then π τ else 0) ≤ C * (Q : ℝ) ^ 2 / R := by
    have heq : (∑ τ : ConfigSpace Q n κ, if τ ∉ A then π τ else 0) =
        (toFiniteMeasure π).real {τ | τ ∉ A} :=
      (toFiniteMeasure_real_apply (fun τ ↦ hπ.1 τ) {τ | τ ∉ A}).symm
    rw [heq, ← glauberChainLaw_stationary_eval_real tn]
    exact hsq_stat
  linarith [show B + C * (Q : ℝ) ^ 2 / R + C * (Q : ℝ) ^ 2 / R =
    10 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 2 * C * (Q : ℝ) ^ 2 / R by ring]

/-- Explicit Section 3 upper bound (`\label{Thm:upper}` proof): for fixed $Q \ge 2$ and
$\rho \in (0, 1/2]$, there exist constants $C > 0$, $c_b > 0$, and $\alpha_b > 0$ such that for
all $\alpha > 0$ and $R > 1$, all sufficiently large $\kappa$ satisfy
$D_{\mathrm{TV}}(t_n + \lceil \alpha_b N \rceil + \lceil \alpha n \rceil) \le
\frac{10 Q^2 R}{\sqrt{\alpha}} + \frac{2 C Q^2}{R} + e^{-c_b N}$. -/
theorem glauberMaxTvDist_upper_explicit {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∃ C > 0, ∃ c_b > 0, ∃ α_b > 0, ∀ α > 0, ∀ R > 1, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      glauberMaxTvDist Q n κ (glauberCutoffTime n + ⌈α_b * (N : ℝ)⌉₊ + ⌈α * (n : ℝ)⌉₊) ≤
        10 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 2 * C * (Q : ℝ) ^ 2 / R +
          Real.exp (-c_b * (N : ℝ)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have hρ_lt1 : ρ < 1 := by linarith
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  let cStar : ℝ := loadMatrixGoodConstant Q ρ
  have hcStar_pos : 0 < cStar := loadMatrixGoodConstant_pos hQpos hρ0 hρ_lt1
  let δ : ℝ := min (ρ / (8 * (Q : ℝ))) ((ρ / (8 * (Q : ℝ) * cStar)) ^ 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le8 : δ ≤ ρ / (8 * (Q : ℝ)) := min_le_left _ _
  have hδlt : δ < ρ / (2 * (Q : ℝ)) :=
    lt_of_le_of_lt hδ_le8 (div_lt_div_of_pos_left hρ0 (by positivity) (by linarith))
  have hcStar_sqrt_le : cStar * Real.sqrt δ ≤ ρ / (8 * (Q : ℝ)) := by
    have hsq : Real.sqrt δ ≤ ρ / (8 * (Q : ℝ) * cStar) := by
      rw [← Real.sqrt_sq (show 0 ≤ ρ / (8 * (Q : ℝ) * cStar) by positivity)]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    calc cStar * Real.sqrt δ ≤ cStar * (ρ / (8 * (Q : ℝ) * cStar)) :=
          mul_le_mul_of_nonneg_left hsq hcStar_pos.le
      _ = ρ / (8 * (Q : ℝ)) := by field_simp [hcStar_pos.ne', hQr.ne']
  have hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ)) := max_le hδ_le8 hcStar_sqrt_le
  obtain ⟨c_b, hc_b, α_b, hα_b, N_b, hburn⟩ := configGoodSet_burningIn_bound hQ hρ0 hρ_lt1 hδ0
  obtain ⟨c_s1, hc_s1, n_s1, hstay1⟩ := configGoodSet_stay_bound_n hQ hρ0 hρ_lt1 hδ0
  obtain ⟨c_s2, hc_s2, n_s2, hstay2⟩ := configMatrixGoodSet_stay_bound hQ hρ0 hρ_lt1 hδ0 hδlt
  obtain ⟨C, hC, n_sq, hsq_law⟩ := configMatrixGoodSet_square_root_bound_of_law hQ hρ0 hρ_lt1
  let c_s : ℝ := min c_s1 c_s2
  have hc_s : 0 < c_s := lt_min hc_s1 hc_s2
  refine ⟨C, hC, c_b, hc_b, α_b, hα_b, fun α hα R hR ↦ ?_⟩
  let n_req : ℕ := max (max (max n_s1 n_s2) (max n_sq 2))
    (max (max (⌈1 / ((1 - ρ) * δ)⌉₊ + 1) ⌈(R / δ) ^ 2⌉₊)
      (max (max (⌈α⌉₊ + 2) ⌈32 * (Q : ℝ) ^ 3 / α⌉₊)
        ⌈Real.sqrt α / (c_s * (Q : ℝ) ^ 2 * R)⌉₊))
  let κ₀ : ℕ := max N_b (⌈((n_req : ℝ) + 1) / (ρ * (Q : ℝ))⌉₊ + 1)
  refine ⟨κ₀, fun κ hκ ↦ ?_⟩
  intro N n
  have hN_ge_Nb : N_b ≤ N := ((le_max_left _ _).trans hκ).trans (Nat.le_mul_of_pos_right κ hQpos)
  have hκ_pos : 0 < κ := by
    have h1 : 1 ≤ κ := by
      have := (le_max_right N_b _).trans hκ; omega
    omega
  have hN_pos : 0 < N := Nat.mul_pos hκ_pos hQpos
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_ge_req : n_req ≤ n := by
    have hκ1 : ⌈((n_req : ℝ) + 1) / (ρ * (Q : ℝ))⌉₊ ≤ κ := by
      have := (le_max_right N_b _).trans hκ; omega
    have h1 : ((n_req : ℝ) + 1) / (ρ * (Q : ℝ)) ≤ (κ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hκ1)
    have h2 : (n_req : ℝ) + 1 ≤ ρ * (N : ℝ) := by
      have := (div_le_iff₀ (mul_pos hρ0 hQr)).mp h1
      dsimp only [N]; push_cast; linarith
    have h3 : (n_req : ℝ) < (n : ℝ) + 1 := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
    have h4 : (n_req : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_floor (by linarith) : n_req ≤ ⌊ρ * (N : ℝ)⌋₊)
    exact_mod_cast h4
  have hn_s1 : n_s1 ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans hn_ge_req
  have hn_s2 : n_s2 ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans
    (le_max_left _ _)).trans hn_ge_req
  have hn_sq : n_sq ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hn_ge_req
  have hn_ge2 : 2 ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)).trans hn_ge_req
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn_ge2
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_le : n ≤ N := floor_mul_le_self_g (by linarith)
  have hn_le_ρN : (n : ℝ) ≤ ρ * (N : ℝ) := Nat.floor_le (by positivity)
  have hn_gt_ρN : ρ * (N : ℝ) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hn_floor_err : 1 / ((1 - ρ) * δ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    have h1 : ⌈1 / ((1 - ρ) * δ)⌉₊ + 1 ≤ n :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn_ge_req
    exact_mod_cast (by omega : ⌈1 / ((1 - ρ) * δ)⌉₊ ≤ n))
  have hR_le : R / Real.sqrt (n : ℝ) ≤ δ := by
    have h1 : (R / δ) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (((le_max_right _ _).trans (le_max_left _ _)).trans
        (le_max_right _ _)).trans hn_ge_req)
    have h2 : R / δ ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (by positivity : 0 ≤ R / δ)) ▸ Real.sqrt_le_sqrt h1
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hnr)).mpr
      ((div_le_iff₀ hδ0).mp h2 |> fun h ↦ by linarith)
  have hT_le : ⌈α * (n : ℝ)⌉₊ ≤ n ^ 2 := by
    have h1 : ⌈α⌉₊ + 2 ≤ n :=
      ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hn_ge_req
    refine Nat.ceil_le.mpr ?_
    have hα_le : α ≤ (n : ℝ) := (Nat.le_ceil α).trans (by exact_mod_cast (by omega : ⌈α⌉₊ ≤ n))
    push_cast; nlinarith
  have hKT : 32 * (Q : ℝ) ^ 3 / α ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans hn_ge_req)
  have hexp_le : 4 * Real.exp (-c_s * (n : ℝ)) ≤ 4 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
    have hn_exp : Real.sqrt α / (c_s * (Q : ℝ) ^ 2 * R) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hn_ge_req)
    have hinv : Real.exp (-c_s * (n : ℝ)) ≤ 1 / (c_s * (n : ℝ)) := by
      rw [show -c_s * (n : ℝ) = -(c_s * (n : ℝ)) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c_s * (n : ℝ))])
    have hfrac : 1 / (c_s * (n : ℝ)) ≤ (Q : ℝ) ^ 2 * R / Real.sqrt α := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hα)]
      have hmul := (div_le_iff₀ (show 0 < c_s * (Q : ℝ) ^ 2 * R by positivity)).mp hn_exp
      linarith
    calc 4 * Real.exp (-c_s * (n : ℝ))
        ≤ 4 * ((Q : ℝ) ^ 2 * R / Real.sqrt α) := by linarith [hinv.trans hfrac]
      _ = 4 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by ring
  have hstay_comb : ∀ σ₀ ∈ configGoodSet Q n κ ρ δ, ∀ ζ ∈ configMatrixGoodSet σ₀ δ,
      (glauberChainLaw Q n κ (Measure.dirac ζ)).real
        (⋃ t ≤ n ^ 2, {ω | ω t ∉ configGoodSet Q n κ ρ (2 * δ) ∩
          configMatrixGoodSet σ₀ (cStar * Real.sqrt δ)}) ≤ 2 * Real.exp (-c_s * (n : ℝ)) := by
    intro σ₀ hσ₀ ζ hζ
    have hζ_good : ζ ∈ configGoodSet Q n κ ρ δ := by
      rw [mem_configGoodSet_iff]
      have h1 := norm_loadDelta_le_of_mem_configMatrixGoodSet (ρ := ρ) hQpos hκ_pos
        (fun u ↦ (loadCount_gt_of_mem_configGoodSet hQpos hρ0 hδlt hσ₀ hκ_pos u).2.2) hζ
      have ht1 : δ * (n : ℝ) / (N : ℝ) ≤ δ * ρ := by rw [div_le_iff₀ hNr]; nlinarith
      have habs : |ρ - (n : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hNr).mpr hn_le_ρN)), sub_le_iff_le_add,
          ← add_div, le_div_iff₀ hNr]; linarith
      have ht2 : |ρ - (n : ℝ) / (N : ℝ)| / Real.sqrt (Q : ℝ) ≤ (1 - ρ) * δ := by
        have hsqrtQ : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hQ1
        calc _ ≤ (1 / (N : ℝ)) / Real.sqrt (Q : ℝ) :=
              div_le_div_of_nonneg_right habs (Real.sqrt_nonneg _)
          _ ≤ 1 / (N : ℝ) := div_le_self (by positivity) hsqrtQ
          _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hnr (Nat.cast_le.mpr hn_le)
          _ ≤ (1 - ρ) * δ := (div_le_iff₀ hnr).mpr
              (by linarith [(div_le_iff₀ (by positivity : 0 < (1 - ρ) * δ)).mp hn_floor_err])
      linarith
    have hsub : (⋃ t ≤ n ^ 2, {ω : ℕ → ConfigSpace Q n κ |
        ω t ∉ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ)}) ⊆
        (⋃ t ≤ n ^ 2, {ω | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) ∪
        (⋃ t ≤ n ^ 2, {ω | ω t ∉ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ)}) := by
      intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff, not_and] at hω
      obtain ⟨t, ht, hbad⟩ := hω
      by_cases h1 : ω t ∈ configGoodSet Q n κ ρ (2 * δ)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hbad h1⟩⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, h1⟩⟩)
    have hb1 : (glauberChainLaw Q n κ (Measure.dirac ζ)).real
        (⋃ t ≤ n ^ 2, {ω | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) ≤ Real.exp (-c_s * (n : ℝ)) :=
      (hstay1 κ hn_s1 ζ hζ_good).trans (Real.exp_le_exp.mpr
        (by nlinarith [min_le_left c_s1 c_s2]))
    have hb2 : (glauberChainLaw Q n κ (Measure.dirac ζ)).real
        (⋃ t ≤ n ^ 2, {ω | ω t ∉ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ)}) ≤
        Real.exp (-c_s * (n : ℝ)) :=
      (hstay2 κ hn_s2 σ₀ hσ₀ ζ hζ).trans (Real.exp_le_exp.mpr
        (by nlinarith [min_le_right c_s1 c_s2]))
    have hmon := (measureReal_mono (μ := glauberChainLaw Q n κ (Measure.dirac ζ)) hsub).trans
      (measureReal_union_le _ _)
    linarith
  have : Nonempty (ConfigSpace Q n κ) := nonempty_configSpace_of_le hn_le
  rw [glauberMaxTvDist_def, Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun σ_init _ ↦ ?_
  classical
  let P := glauberMatrix Q n κ
  let π := gibbsDist (Q := Q) (n := n) (κ := κ)
  let Tb : ℕ := ⌈α_b * (N : ℝ)⌉₊
  let tRest : ℕ := glauberCutoffTime n + ⌈α * (n : ℝ)⌉₊
  have htime : glauberCutoffTime n + Tb + ⌈α * (n : ℝ)⌉₊ = Tb + tRest := by omega
  change tvDistVec ((P ^ (glauberCutoffTime n + Tb + ⌈α * (n : ℝ)⌉₊)) σ_init) π ≤ _
  rw [htime]
  have hrow : (P ^ (Tb + tRest)) σ_init = ((P ^ Tb) σ_init) ᵥ* P ^ tRest := by
    ext τ; simp only [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [hrow]
  have hν_prob : IsProbDist ((P ^ Tb) σ_init) := isProbDist_glauber_pow_row Q n κ Tb σ_init
  refine (tvDistVec_vecMul_stationary_le (P ^ tRest) hν_prob).trans ?_
  let B0 : ℝ := 10 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 2 * C * (Q : ℝ) ^ 2 / R
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hπ_prob : IsProbDist π := isProbDist_gibbsDist hn_le
  have : IsProbabilityMeasure (toFiniteMeasure π) := isProbabilityMeasure_toFiniteMeasure hπ_prob
  have hterm : ∀ σ₀ : ConfigSpace Q n κ,
      (P ^ Tb) σ_init σ₀ * tvDistVec ((P ^ tRest) σ₀) π ≤
        (P ^ Tb) σ_init σ₀ * B0 +
          (if σ₀ ∉ configGoodSet Q n κ ρ δ then (P ^ Tb) σ_init σ₀ else 0) := fun σ₀ ↦ by
    have hnn := hν_prob.1 σ₀
    by_cases hgood : σ₀ ∈ configGoodSet Q n κ ρ δ
    · simp only [hgood, not_true_eq_false, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left
        (glauber_tvDist_from_good_le hQ hκ_pos hρ0 hρ1 hmax hα hR hn_pos hR_le hT_le hKT
          hexp_le hgood (hstay_comb σ₀ hgood)
          (hsq_law κ hn_sq δ hδ0 hδlt σ₀ hgood (Measure.dirac σ₀) R hR)
          (hsq_law κ hn_sq δ hδ0 hδlt σ₀ hgood (toFiniteMeasure π) R hR)) hnn
    · simp only [hgood, not_false_eq_true, ↓reduceIte]
      have htv1 : tvDistVec ((P ^ tRest) σ₀) π ≤ 1 :=
        tvDistVec_le_one (isProbDist_glauber_pow_row Q n κ tRest σ₀) hπ_prob
      nlinarith [mul_nonneg hnn hB0_nn]
  have hsum := Finset.sum_le_sum fun σ₀ (_ : σ₀ ∈ Finset.univ) ↦ hterm σ₀
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hν_prob.2, one_mul] at hsum
  have hburn_tail : (∑ σ₀ : ConfigSpace Q n κ,
        if σ₀ ∉ configGoodSet Q n κ ρ δ then (P ^ Tb) σ_init σ₀ else 0) ≤
      Real.exp (-c_b * (N : ℝ)) := by
    have heq : (∑ σ₀ : ConfigSpace Q n κ,
          if σ₀ ∉ configGoodSet Q n κ ρ δ then (P ^ Tb) σ_init σ₀ else 0) =
        (glauberChainLaw Q n κ (Measure.dirac σ_init)).real
          {ω | ω Tb ∉ configGoodSet Q n κ ρ δ} := by
      rw [← Finset.sum_filter]
      have hpt : ∀ σ₀ : ConfigSpace Q n κ,
          (P ^ Tb) σ_init σ₀ =
            (glauberChainLaw Q n κ (Measure.dirac σ_init)).real {ω | ω Tb = σ₀} := fun σ₀ ↦ by
        rw [glauberChainLaw_def, markovChainLaw_dirac_eval_singleton
          (isStochasticMatrix_glauberMatrix Q n κ) (glauberKernel_apply_singleton Q n κ)
          σ_init Tb σ₀]
      simp_rw [hpt]
      have hbi := measureReal_biUnion_finset (μ := glauberChainLaw Q n κ (Measure.dirac σ_init))
        (s := Finset.univ.filter (fun σ₀ : ConfigSpace Q n κ ↦ σ₀ ∉ configGoodSet Q n κ ρ δ))
        (f := fun σ₀ : ConfigSpace Q n κ ↦ {ω : ℕ → ConfigSpace Q n κ | ω Tb = σ₀})
        (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (Eq.trans h1.symm h2))
        (fun a _ ↦ show MeasurableSet ((fun ω : ℕ → ConfigSpace Q n κ ↦ ω Tb) ⁻¹' {a}) from
          measurable_pi_apply Tb (measurableSet_singleton a))
      rw [← hbi]; congr 1; ext ω; simp
    rw [heq]; exact hburn α_b le_rfl κ hN_ge_Nb σ_init
  linarith

/-- Windowed Section 3 upper bound: for any $\varepsilon > 0$, there exists
$\alpha_0 > 0$ such that for every $\alpha \ge \alpha_0$, all sufficiently large $\kappa$ satisfy
$D_{\mathrm{TV}}(t_n + \lceil \alpha n \rceil) \le \varepsilon$. -/
theorem glauberMaxTvDist_upper_window_bound {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∀ ε > 0, ∃ α₀ > 0, ∀ α ≥ α₀, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      glauberMaxTvDist Q n κ (glauberCutoffTime n + ⌈α * (n : ℝ)⌉₊) ≤ ε := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  obtain ⟨C, hC, c_b, hc_b, α_b, hα_b, hexp⟩ := glauberMaxTvDist_upper_explicit hQ hρ0 hρ1
  intro ε hε
  let R : ℝ := max 2 (6 * C * (Q : ℝ) ^ 2 / ε)
  have hR1 : 1 < R := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hR_pos : 0 < R := by linarith
  let α₀ : ℝ := max (4 * α_b / ρ + 4) (2 * (30 * (Q : ℝ) ^ 2 * R / ε) ^ 2)
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα
  obtain ⟨κ₁, hκ₁⟩ := hexp (α / 2) (half_pos hα_pos) R hR1
  let κ₀ : ℕ := max (max κ₁ (⌈4 / ρ⌉₊ + 1)) (⌈3 / (c_b * ε)⌉₊ + 1)
  refine ⟨κ₀, fun κ hκ ↦ ?_⟩
  intro n
  let N : ℕ := κ * Q
  have hκ1 : κ₁ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hN_ge4ρ : 4 / ρ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    have h1 : ⌈4 / ρ⌉₊ ≤ κ := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ; omega
    exact_mod_cast h1.trans (Nat.le_mul_of_pos_right κ hQpos))
  have hN_exp : 3 / (c_b * ε) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    have h1 : ⌈3 / (c_b * ε)⌉₊ ≤ κ := by
      have := (le_max_right _ _).trans hκ; omega
    exact_mod_cast h1.trans (Nat.le_mul_of_pos_right κ hQpos))
  have hρN_ge4 : 4 ≤ ρ * (N : ℝ) := by linarith [(div_le_iff₀ hρ0).mp hN_ge4ρ]
  have hn_gt : ρ * (N : ℝ) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hn_ge_half : (ρ / 2) * (N : ℝ) ≤ (n : ℝ) := by linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have hN_le_n : (N : ℝ) ≤ (2 / ρ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn_ge_half (show 0 ≤ 2 / ρ by positivity)
    linarith [show (2 / ρ) * ((ρ / 2) * (N : ℝ)) = (N : ℝ) by field_simp [hρ0.ne']]
  have htime_le : glauberCutoffTime n + ⌈α_b * (N : ℝ)⌉₊ + ⌈(α / 2) * (n : ℝ)⌉₊ ≤
      glauberCutoffTime n + ⌈α * (n : ℝ)⌉₊ := by
    rw [Nat.add_assoc]
    refine Nat.add_le_add_left ?_ _
    have hα_ge1 : 4 * α_b / ρ + 4 ≤ α := (le_max_left _ _).trans hα
    have hceil1 : (⌈α_b * (N : ℝ)⌉₊ : ℝ) < α_b * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hceil2 : (⌈(α / 2) * (n : ℝ)⌉₊ : ℝ) < (α / 2) * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hceil3 : α * (n : ℝ) ≤ (⌈α * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hαbN : α_b * (N : ℝ) ≤ (2 * α_b / ρ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN_le_n hα_b.le
      linarith [show α_b * ((2 / ρ) * (n : ℝ)) = (2 * α_b / ρ) * (n : ℝ) by ring]
    have h2 : 2 * (2 * α_b / ρ) = 4 * α_b / ρ := by ring
    have hlt_r : ((⌈α_b * (N : ℝ)⌉₊ + ⌈(α / 2) * (n : ℝ)⌉₊ : ℕ) : ℝ) < (⌈α * (n : ℝ)⌉₊ : ℝ) := by
      push_cast; nlinarith
    exact Nat.le_of_lt (by exact_mod_cast hlt_r)
  have hbase := (glauberMaxTvDist_antitone Q n κ htime_le).trans (hκ₁ κ hκ1)
  have ht1 : 10 * (Q : ℝ) ^ 2 * R / Real.sqrt (α / 2) ≤ ε / 3 := by
    have hα_ge2 : (30 * (Q : ℝ) ^ 2 * R / ε) ^ 2 ≤ α / 2 := by
      have := (le_max_right (4 * α_b / ρ + 4) _).trans hα; linarith
    have hsqrt_ge : 30 * (Q : ℝ) ^ 2 * R / ε ≤ Real.sqrt (α / 2) := by
      rw [← Real.sqrt_sq (show 0 ≤ 30 * (Q : ℝ) ^ 2 * R / ε by positivity)]
      exact Real.sqrt_le_sqrt hα_ge2
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 10 * (Q : ℝ) ^ 2 * R by positivity)
      (by positivity : 0 < 30 * (Q : ℝ) ^ 2 * R / ε) hsqrt_ge
    exact h1.trans_eq (by field_simp [hε.ne', hQr.ne', hR_pos.ne']; ring)
  have ht2 : 2 * C * (Q : ℝ) ^ 2 / R ≤ ε / 3 := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 2 * C * (Q : ℝ) ^ 2 by positivity)
      (by positivity : 0 < 6 * C * (Q : ℝ) ^ 2 / ε) (le_max_right 2 _)
    exact h1.trans_eq (by field_simp [hε.ne', hC.ne', hQr.ne']; ring)
  have ht3 : Real.exp (-c_b * (N : ℝ)) ≤ ε / 3 := by
    have hNr : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge4ρ
    have hinv : Real.exp (-c_b * (N : ℝ)) ≤ 1 / (c_b * (N : ℝ)) := by
      rw [show -c_b * (N : ℝ) = -(c_b * (N : ℝ)) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c_b * (N : ℝ))])
    have h1 : 3 / ε ≤ c_b * (N : ℝ) := by
      have := (div_le_iff₀ (mul_pos hc_b hε)).mp hN_exp
      rw [div_le_iff₀ hε]; linarith
    have h2 : 1 / (c_b * (N : ℝ)) ≤ ε / 3 := by
      rw [div_le_div_iff₀ (by positivity) three_pos]; linarith [(div_le_iff₀ hε).mp h1]
    exact hinv.trans h2
  linarith

/-- Theorem `\label{Thm:upper}` (exact limit form): for fixed $Q \ge 2$ and $\rho \in (0, 1/2]$,
letting $N = \kappa Q$, $n = \lfloor \rho N \rfloor$, and $t_n = \lceil \frac{1}{2} n \log n
\rceil$, $\lim_{\alpha \to \infty} \limsup_{\kappa \to \infty} D_{\mathrm{TV}}(t_n +
\lceil \alpha n \rceil) = 0$. -/
theorem tendsto_limsup_glauberMaxTvDist_upper {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    Tendsto
      (fun α : ℝ ↦ Filter.limsup
        (fun κ : ℕ ↦
          let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
          glauberMaxTvDist Q n κ (glauberCutoffTime n + ⌈α * (n : ℝ)⌉₊))
        atTop)
      atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨α₀, _, hwin⟩ := glauberMaxTvDist_upper_window_bound hQ hρ0 hρ1 (ε / 2) (half_pos hε)
  refine ⟨α₀, fun α hα ↦ ?_⟩
  obtain ⟨κ₀, hκ₀⟩ := hwin α hα
  let u : ℕ → ℝ := fun κ ↦
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    glauberMaxTvDist Q n κ (glauberCutoffTime n + ⌈α * (n : ℝ)⌉₊)
  have hu_bounds : ∀ κ : ℕ, 0 ≤ u κ ∧ u κ ≤ 1 := fun κ ↦
    glauberMaxTvDist_nonneg_le_one (floor_mul_le_self_g (by linarith)) _
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun κ ↦ (hu_bounds κ).2)⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    ⟨0, fun b hb ↦ by
      obtain ⟨κ, hκ⟩ := eventually_atTop.mp (eventually_map.mp hb)
      exact (hu_bounds κ).1.trans (hκ κ le_rfl)⟩
  have hle_half : Filter.limsup u atTop ≤ ε / 2 :=
    Filter.limsup_le_of_le hcobdd (eventually_atTop.mpr ⟨κ₀, fun κ hκ ↦ hκ₀ κ hκ⟩)
  have hnn : 0 ≤ Filter.limsup u atTop :=
    Filter.le_limsup_of_le hbdd fun c hc ↦ by
      obtain ⟨κ, hκ⟩ := eventually_atTop.mp hc
      exact (hu_bounds κ).1.trans (hκ κ le_rfl)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-! ### 2. Main Mixing-Time Cutoff (`Thm:Gibbs`) and `HasCutoff` -/

/-- Theorem `\label{Thm:Gibbs}`: for fixed $Q \ge 2$ and $\rho \in (0, 1/2]$, setting
$n = \lfloor \rho \kappa Q \rfloor$, for every $\varepsilon \in (0, 1)$ there exist
$C_\varepsilon > 0$ and $N_\varepsilon$ such that for all $n \ge N_\varepsilon$,
$\left|T^{\mathrm{mix}}(\varepsilon) - \frac{1}{2} n \log n\right| \le C_\varepsilon n$. -/
theorem glauberMixingTime_cutoff {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C_ε > 0, ∃ N_ε : ℕ, ∀ κ : ℕ,
        let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
        N_ε ≤ n →
          |(glauberMixingTime Q n κ ε : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)| ≤
            C_ε * (n : ℝ) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hρ_lt1 : ρ < 1 := by linarith
  intro ε hε0 hε1
  obtain ⟨α₁, hα₁, hup⟩ := glauberMaxTvDist_upper_window_bound hQ hρ0 hρ1 ε hε0
  obtain ⟨κ₁, hκ₁⟩ := hup α₁ le_rfl
  obtain ⟨C_lo, hC_lo, hlo⟩ := glauberMaxTvDist_lower_window_bound hQ hρ0 hρ_lt1
  let α₂ : ℝ := max 1 (Real.log (2 * C_lo / (1 - ε)) / 2 + 1)
  have hα₂_pos : 0 < α₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨κ₂, hκ₂⟩ := hlo α₂ hα₂_pos
  have hlo_val : ε < 1 - C_lo * Real.exp (-2 * α₂) := by
    have h1 : Real.log (2 * C_lo / (1 - ε)) < 2 * α₂ := by
      have := le_max_right (1 : ℝ) (Real.log (2 * C_lo / (1 - ε)) / 2 + 1); linarith
    have h2 : 2 * C_lo / (1 - ε) < Real.exp (2 * α₂) := by
      rw [← Real.exp_log (show 0 < 2 * C_lo / (1 - ε) by positivity)]
      exact Real.exp_lt_exp.mpr h1
    have h3 : C_lo * Real.exp (-2 * α₂) < (1 - ε) / 2 := by
      rw [show -2 * α₂ = -(2 * α₂) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_lt_div_iff₀ (Real.exp_pos _) two_pos]
      have := (div_lt_iff₀ (sub_pos.mpr hε1)).mp h2; linarith
    linarith
  let C_ε : ℝ := max α₁ α₂ + 2
  refine ⟨C_ε, by dsimp only [C_ε]; linarith [le_max_left α₁ α₂],
    max (max κ₁ κ₂ * Q) 2, fun κ hn_ge ↦ ?_⟩
  let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
  have hn_le : n ≤ κ * Q := floor_mul_le_self_g (by linarith)
  have hκ_ge : max κ₁ κ₂ ≤ κ :=
    Nat.le_of_mul_le_mul_right (((le_max_left _ _).trans hn_ge).trans hn_le) hQpos
  have hn_ge2 : 2 ≤ n := (le_max_right _ _).trans hn_ge
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn_ge2)
  let tn : ℕ := glauberCutoffTime n
  let t_real : ℝ := (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
  have ht_nn : 0 ≤ t_real := by have := Real.log_nonneg hn1r; dsimp only [t_real]; positivity
  have htn_ge : t_real ≤ (tn : ℝ) := by
    dsimp only [tn]; rw [glauberCutoffTime_def]; exact Nat.le_ceil _
  have htn_lt : (tn : ℝ) < t_real + 1 := by
    dsimp only [tn]; rw [glauberCutoffTime_def]; exact Nat.ceil_lt_add_one ht_nn
  have hup_at : glauberMaxTvDist Q n κ (tn + ⌈α₁ * (n : ℝ)⌉₊) ≤ ε :=
    hκ₁ κ ((le_max_left κ₁ κ₂).trans hκ_ge)
  have hmix_le : glauberMixingTime Q n κ ε ≤ tn + ⌈α₁ * (n : ℝ)⌉₊ := by
    rw [glauberMixingTime_def]
    exact Matrix.mixingTime_le_of_le (by simpa only [glauberMaxTvDist_def] using hup_at)
  have hmix_att : glauberMaxTvDist Q n κ (glauberMixingTime Q n κ ε) ≤ ε := by
    rw [glauberMaxTvDist_def, glauberMixingTime_def]
    exact Matrix.maxTvDist_mixingTime_le ⟨tn + ⌈α₁ * (n : ℝ)⌉₊,
      by simpa only [glauberMaxTvDist_def] using hup_at⟩
  have hlo_at : 1 - C_lo * Real.exp (-2 * α₂) ≤ glauberMaxTvDist Q n κ (tn - ⌊α₂ * (n : ℝ)⌋₊) :=
    hκ₂ κ ((le_max_right κ₁ κ₂).trans hκ_ge)
  have hmix_gt : tn - ⌊α₂ * (n : ℝ)⌋₊ < glauberMixingTime Q n κ ε := by
    by_contra hle; linarith [glauberMaxTvDist_antitone Q n κ (le_of_not_gt hle)]
  have hupper_r : (glauberMixingTime Q n κ ε : ℝ) - t_real ≤ C_ε * (n : ℝ) := by
    have hcast : (glauberMixingTime Q n κ ε : ℝ) ≤ (tn : ℝ) + (⌈α₁ * (n : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast hmix_le
    have hceil1 : (⌈α₁ * (n : ℝ)⌉₊ : ℝ) < α₁ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hα₁_le : α₁ * (n : ℝ) ≤ max α₁ α₂ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    dsimp only [C_ε]; nlinarith
  have hlower_r : -(C_ε * (n : ℝ)) ≤ (glauberMixingTime Q n κ ε : ℝ) - t_real := by
    have hcast_sub : (tn : ℝ) - (⌊α₂ * (n : ℝ)⌋₊ : ℝ) ≤ ((tn - ⌊α₂ * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
      rcases le_total ⌊α₂ * (n : ℝ)⌋₊ tn with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have : (tn : ℝ) ≤ (⌊α₂ * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast h
        linarith
    have hcast : ((tn - ⌊α₂ * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (glauberMixingTime Q n κ ε : ℝ) := by
      exact_mod_cast hmix_gt.le
    have hfl2 : (⌊α₂ * (n : ℝ)⌋₊ : ℝ) ≤ α₂ * (n : ℝ) := Nat.floor_le (by positivity)
    have hα₂_le : α₂ * (n : ℝ) ≤ max α₁ α₂ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    dsimp only [C_ε]; nlinarith
  exact abs_le.mpr ⟨hlower_r, hupper_r⟩

/-- Canonical Aldous–Diaconis cutoff (`ProbabilityTheory.HasCutoff`) for the Glauber congestion
dynamics at scale $t_\kappa = \frac{1}{2} n_\kappa \log n_\kappa$ with
$n_\kappa = \lfloor \rho \kappa Q \rfloor$. -/
theorem hasCutoff_glauberMaxTvDist {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    HasCutoff
      (fun κ k ↦ glauberMaxTvDist Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ k)
      (fun κ ↦
        let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
        (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hρ_lt1 : ρ < 1 := by linarith
  let n_of : ℕ → ℕ := fun κ ↦ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
  let w : ℕ → ℝ := fun κ ↦ (n_of κ : ℝ)
  let t : ℕ → ℝ := fun κ ↦ (1 / 2 : ℝ) * w κ * Real.log (w κ)
  have hw_atTop : Tendsto w atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⌈(max b 0 + 1) / (ρ * (Q : ℝ))⌉₊, fun κ hκ ↦ ?_⟩
    have h1 : (max b 0 + 1) / (ρ * (Q : ℝ)) ≤ (κ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hκ)
    have h2 : max b 0 + 1 ≤ ρ * ((κ * Q : ℕ) : ℝ) := by
      have := (div_le_iff₀ (mul_pos hρ0 hQr)).mp h1; push_cast; linarith
    have h3 : max b 0 < w κ + 1 := by
      dsimp only [w, n_of]; linarith [Nat.lt_floor_add_one (ρ * ((κ * Q : ℕ) : ℝ))]
    have h4 : (⌊max b 0 + 1⌋₊ : ℝ) ≤ w κ := by
      dsimp only [w, n_of]; exact_mod_cast Nat.floor_mono h2
    linarith [Nat.lt_floor_add_one (max b 0 + 1), le_max_left b 0]
  have hlogw_atTop : Tendsto (fun κ : ℕ ↦ Real.log (w κ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hw_atTop
  have ht_atTop : Tendsto t atTop atTop :=
    ((hw_atTop.atTop_mul_atTop₀ hlogw_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun κ ↦ by dsimp only [t]; ring
  have hwt : Tendsto (fun κ ↦ w κ / t κ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun κ : ℕ ↦ (2 : ℝ) * (Real.log (w κ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hlogw_atTop).const_mul (2 : ℝ)
    refine hinv.congr' ?_
    filter_upwards [hw_atTop.eventually (eventually_gt_atTop 1)] with κ hκ
    have hw_ne : w κ ≠ 0 := by linarith
    dsimp only [t]; field_simp [hw_ne]
  obtain ⟨C_up, hC_up, c_b, hc_b, α_b, hα_b, hup⟩ := glauberMaxTvDist_upper_explicit hQ hρ0 hρ1
  obtain ⟨C_lo, hC_lo, hlo⟩ := glauberMaxTvDist_lower_window_bound hQ hρ0 hρ_lt1
  let c₀ : ℝ := max 16 (8 * α_b / ρ + 8)
  let f_hi : ℝ → ℝ := fun c ↦
    if c₀ ≤ c then
      10 * (Q : ℝ) ^ 2 * Real.sqrt (Real.sqrt c) / Real.sqrt (c / 4) +
        2 * C_up * (Q : ℝ) ^ 2 / Real.sqrt (Real.sqrt c) +
        1 / c
    else 1
  let f_lo : ℝ → ℝ := fun c ↦ 1 - C_lo * Real.exp (-c)
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨(max M 0) ^ 2, fun x hx ↦
      (le_max_left M 0).trans ((Real.sqrt_sq (le_max_right M 0)).symm ▸ Real.sqrt_le_sqrt hx)⟩
  have hf_hi : Tendsto f_hi atTop (𝓝 0) := by
    have hss : Tendsto (fun c : ℝ ↦ Real.sqrt (Real.sqrt c)) atTop atTop :=
      hsqrt_atTop.comp hsqrt_atTop
    have h1 : Tendsto (fun c : ℝ ↦
        20 * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hss).const_mul _
    have h2 : Tendsto (fun c : ℝ ↦
        2 * C_up * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hss).const_mul _
    have h3 : Tendsto (fun c : ℝ ↦ c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h123 : Tendsto (fun c : ℝ ↦
        20 * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c))⁻¹ +
        2 * C_up * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c))⁻¹ + c⁻¹) atTop (𝓝 0) := by
      simpa only [add_zero] using (h1.add h2).add h3
    refine h123.congr' ?_
    filter_upwards [eventually_ge_atTop (max c₀ 1)] with c hc
    have hc_ge : c₀ ≤ c := (le_max_left _ _).trans hc
    have hc_pos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have hss_pos : 0 < Real.sqrt (Real.sqrt c) := Real.sqrt_pos.mpr hs
    have hsq : Real.sqrt (Real.sqrt c) * Real.sqrt (Real.sqrt c) = Real.sqrt c :=
      Real.mul_self_sqrt hs.le
    dsimp only [f_hi]; rw [ite_eq_left hc_ge, Real.sqrt_div hc_pos.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      div_eq_mul_inv (2 * C_up * (Q : ℝ) ^ 2), one_div]
    congr 2
    have hdiv : 10 * (Q : ℝ) ^ 2 * Real.sqrt (Real.sqrt c) / (Real.sqrt c / 2) =
        20 * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c) / Real.sqrt c) := by
      field_simp [hs.ne']; ring
    have hrat : Real.sqrt (Real.sqrt c) / Real.sqrt c = (Real.sqrt (Real.sqrt c))⁻¹ := by
      rw [div_eq_iff hs.ne', eq_inv_mul_iff_mul_eq₀ hss_pos.ne']; exact hsq
    rw [hdiv, hrat]
  have hf_lo : Tendsto f_lo atTop (𝓝 1) := by
    have hexp : Tendsto (fun c : ℝ ↦ C_lo * Real.exp (-c)) atTop (𝓝 0) := by
      simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C_lo
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp
  refine hasCutoff_of_window ht_atTop hwt (fun κ ↦ glauberMaxTvDist_antitone Q _ κ)
    (fun κ k ↦ glauberMaxTvDist_nonneg_le_one (floor_mul_le_self_g (by linarith)) k)
    (fun c hc ↦ ?_) hf_hi (fun c hc ↦ ?_) hf_lo
  · by_cases hc_ge : c₀ ≤ c
    · have hR1 : 1 < Real.sqrt (Real.sqrt c) := by
        have h16 : (16 : ℝ) ≤ c := (le_max_left _ _).trans hc_ge
        have hs1 : 1 < Real.sqrt c := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hs1
      obtain ⟨κ₁, hκ₁⟩ := hup (c / 4) (by linarith) (Real.sqrt (Real.sqrt c)) hR1
      filter_upwards [eventually_ge_atTop (max κ₁ (max (⌈4 / ρ⌉₊ + 1) (⌈c / c_b⌉₊ + 1))),
        hw_atTop.eventually (eventually_ge_atTop (max 2 (6 / c)))] with κ hκ hw_ge
      have hκ1 : κ₁ ≤ κ := (le_max_left _ _).trans hκ
      have hN_ge4ρ : 4 / ρ ≤ ((κ * Q : ℕ) : ℝ) := (Nat.le_ceil _).trans (by
        have h1 : ⌈4 / ρ⌉₊ ≤ κ := by
          have := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ; omega
        exact_mod_cast h1.trans (Nat.le_mul_of_pos_right κ hQpos))
      have hN_exp : c / c_b ≤ ((κ * Q : ℕ) : ℝ) := (Nat.le_ceil _).trans (by
        have h1 : ⌈c / c_b⌉₊ ≤ κ := by
          have := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ; omega
        exact_mod_cast h1.trans (Nat.le_mul_of_pos_right κ hQpos))
      have hρN_ge4 : 4 ≤ ρ * ((κ * Q : ℕ) : ℝ) := by linarith [(div_le_iff₀ hρ0).mp hN_ge4ρ]
      have hn_gt : ρ * ((κ * Q : ℕ) : ℝ) - 1 < w κ := by
        dsimp only [w, n_of]; linarith [Nat.lt_floor_add_one (ρ * ((κ * Q : ℕ) : ℝ))]
      have hN_le_n : ((κ * Q : ℕ) : ℝ) ≤ (2 / ρ) * w κ := by
        have hn_half : (ρ / 2) * ((κ * Q : ℕ) : ℝ) ≤ w κ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hn_half (show 0 ≤ 2 / ρ by positivity)
        linarith [show (2 / ρ) * ((ρ / 2) * ((κ * Q : ℕ) : ℝ)) = ((κ * Q : ℕ) : ℝ) by
          field_simp [hρ0.ne']]
      have hle_time : glauberCutoffTime (n_of κ) + ⌈α_b * ((κ * Q : ℕ) : ℝ)⌉₊ +
          ⌈(c / 4) * w κ⌉₊ ≤ ⌊t κ + c * w κ⌋₊ := by
        have hw1 : (1 : ℝ) ≤ w κ := by linarith [le_max_left (2 : ℝ) (6 / c)]
        have ht_nn : 0 ≤ t κ := by
          dsimp only [t]; have := Real.log_nonneg hw1; positivity
        have htn_lt : (glauberCutoffTime (n_of κ) : ℝ) < t κ + 1 := by
          rw [glauberCutoffTime_def]; exact Nat.ceil_lt_add_one ht_nn
        have hcb_lt : (⌈α_b * ((κ * Q : ℕ) : ℝ)⌉₊ : ℝ) < α_b * ((κ * Q : ℕ) : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hc4_lt : (⌈(c / 4) * w κ⌉₊ : ℝ) < (c / 4) * w κ + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hfl_gt : t κ + c * w κ - 1 < (⌊t κ + c * w κ⌋₊ : ℝ) := by
          linarith [Nat.lt_floor_add_one (t κ + c * w κ)]
        have hαbN : α_b * ((κ * Q : ℕ) : ℝ) ≤ (2 * α_b / ρ) * w κ := by
          have := mul_le_mul_of_nonneg_left hN_le_n hα_b.le
          linarith [show α_b * ((2 / ρ) * w κ) = (2 * α_b / ρ) * w κ by ring]
        have hc_ge_αb : 8 * α_b / ρ + 8 ≤ c := (le_max_right _ _).trans hc_ge
        have hw_ge2 : 2 ≤ w κ := (le_max_left _ _).trans hw_ge
        have h4 : 4 * (2 * α_b / ρ) = 8 * α_b / ρ := by ring
        have hlt_r : ((glauberCutoffTime (n_of κ) + ⌈α_b * ((κ * Q : ℕ) : ℝ)⌉₊ +
            ⌈(c / 4) * w κ⌉₊ : ℕ) : ℝ) < (⌊t κ + c * w κ⌋₊ : ℝ) := by
          rw [Nat.cast_add, Nat.cast_add]; nlinarith
        exact Nat.le_of_lt (by exact_mod_cast hlt_r)
      have hexp_c : Real.exp (-c_b * ((κ * Q : ℕ) : ℝ)) ≤ 1 / c := by
        have hNr : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hN_ge4ρ
        have hinv : Real.exp (-c_b * ((κ * Q : ℕ) : ℝ)) ≤ 1 / (c_b * ((κ * Q : ℕ) : ℝ)) := by
          rw [show -c_b * ((κ * Q : ℕ) : ℝ) = -(c_b * ((κ * Q : ℕ) : ℝ)) by ring, Real.exp_neg,
            one_div]
          exact inv_anti₀ (by positivity)
            (by linarith [Real.add_one_le_exp (c_b * ((κ * Q : ℕ) : ℝ))])
        have h1 : c ≤ c_b * ((κ * Q : ℕ) : ℝ) := by
          linarith [(div_le_iff₀ hc_b).mp hN_exp]
        exact hinv.trans (div_le_div_of_nonneg_left zero_le_one hc h1)
      have hbound := (glauberMaxTvDist_antitone Q (n_of κ) κ hle_time).trans (hκ₁ κ hκ1)
      dsimp only [f_hi]; rw [ite_eq_left hc_ge]; linarith
    · exact Eventually.of_forall fun κ ↦ by
        dsimp only [f_hi]; rw [ite_eq_right hc_ge]
        exact (glauberMaxTvDist_nonneg_le_one (floor_mul_le_self_g (by linarith)) _).2
  · obtain ⟨κ₀, hκ₀⟩ := hlo (c / 2) (half_pos hc)
    filter_upwards [eventually_ge_atTop κ₀,
      hw_atTop.eventually (eventually_ge_atTop (max 2 (2 / c))),
      hwt.eventually (Iio_mem_nhds (div_pos one_pos hc)),
      ht_atTop.eventually (eventually_gt_atTop 0)] with κ hκ hw_ge hratio ht_pos
    have hcw_le_t : c * w κ ≤ t κ := by
      have h1 := (div_lt_iff₀ ht_pos).mp hratio
      have h2 := mul_lt_mul_of_pos_left h1 hc
      rw [← mul_assoc, mul_div_cancel₀ _ hc.ne', one_mul] at h2; exact h2.le
    have hle_time : ⌊t κ - c * w κ⌋₊ ≤ glauberCutoffTime (n_of κ) - ⌊(c / 2) * w κ⌋₊ := by
      have hfl_le : (⌊t κ - c * w κ⌋₊ : ℝ) ≤ t κ - c * w κ := Nat.floor_le (by linarith)
      have htn_ge : t κ ≤ (glauberCutoffTime (n_of κ) : ℝ) := by
        rw [glauberCutoffTime_def]; exact Nat.le_ceil _
      have hc2_le : (⌊(c / 2) * w κ⌋₊ : ℝ) ≤ (c / 2) * w κ := Nat.floor_le (by positivity)
      have hcw_ge2 : 2 ≤ c * w κ := by
        linarith [(div_le_iff₀ hc).mp ((le_max_right _ _).trans hw_ge)]
      have hcast_sub : (glauberCutoffTime (n_of κ) : ℝ) - (⌊(c / 2) * w κ⌋₊ : ℝ) ≤
          ((glauberCutoffTime (n_of κ) - ⌊(c / 2) * w κ⌋₊ : ℕ) : ℝ) := by
        rcases le_total ⌊(c / 2) * w κ⌋₊ (glauberCutoffTime (n_of κ)) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
          have : (glauberCutoffTime (n_of κ) : ℝ) ≤ (⌊(c / 2) * w κ⌋₊ : ℝ) := by exact_mod_cast h
          linarith
      exact Nat.le_of_lt (by exact_mod_cast (by linarith :
        (⌊t κ - c * w κ⌋₊ : ℝ) < ((glauberCutoffTime (n_of κ) - ⌊(c / 2) * w κ⌋₊ : ℕ) : ℝ)))
    have hbound := (hκ₀ κ hκ).trans (glauberMaxTvDist_antitone Q (n_of κ) κ hle_time)
    rw [show -2 * (c / 2) = -c by ring] at hbound
    exact hbound

/-! ### 3. Joint Non-Vacuity Witness on Non-Degenerate Intended Domain -/

/-- Joint non-vacuity sanity check: the hypotheses of `glauberMixingTime_cutoff`,
`hasCutoff_glauberMaxTvDist`, `tendsto_limsup_glauberMaxTvDist_upper`, and
`tendsto_liminf_glauberMaxTvDist_lower` are jointly inhabited at $Q = 2$, $\rho = 1/2$,
$\varepsilon = 1/4$ alongside a non-degenerate configuration in `ConfigSpace 2 2 2`. -/
theorem joint_nonvacuity_glauberCutoff :
    Nonempty (ConfigSpace 2 2 2) ∧
      ∃ (C_ε : ℝ) (N_ε : ℕ),
        0 < C_ε ∧
        (∀ κ : ℕ, let n : ℕ := ⌊(1 / 2 : ℝ) * ((κ * 2 : ℕ) : ℝ)⌋₊
          N_ε ≤ n →
            |(glauberMixingTime 2 n κ (1 / 4) : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)| ≤
              C_ε * (n : ℝ)) ∧
        HasCutoff
          (fun κ k ↦ glauberMaxTvDist 2 ⌊(1 / 2 : ℝ) * ((κ * 2 : ℕ) : ℝ)⌋₊ κ k)
          (fun κ ↦
            let n : ℕ := ⌊(1 / 2 : ℝ) * ((κ * 2 : ℕ) : ℝ)⌋₊
            (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C_ε, hC_ε, N_ε, hcut⟩ :=
    glauberMixingTime_cutoff (Q := 2) (ρ := 1 / 2) le_rfl (by norm_num) le_rfl
      (1 / 4) (by norm_num) (by norm_num)
  exact ⟨nonempty_configSpace_of_le (Q := 2) (n := 2) (κ := 2) (by decide),
    C_ε, N_ε, hC_ε, hcut,
    hasCutoff_glauberMaxTvDist (Q := 2) (ρ := 1 / 2) le_rfl (by norm_num) le_rfl⟩

end Papers.arxiv_2502_06071
