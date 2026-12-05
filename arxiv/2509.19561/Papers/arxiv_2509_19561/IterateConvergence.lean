module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561v2, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.PathwiseConvergence
public import Papers.arxiv_2509_19561.PopulationRisk
public import Papers.arxiv_2509_19561.StochasticDefs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.HartmanWintner.FiniteDim
import Papers.arxiv_2509_19561.AuxLemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Law of the Iterated Logarithm and Almost-Sure Iterate Convergence for S-IGAHD

Formalization of `sec_conviterateslil.tex`: finite-dimensional
LIL gradient-noise envelopes (`lem:lil`, `logisticLoss_lil`, `quadLoss_lil_*`) with almost-sure
`atTop.IsBoundedUnder (· ≤ ·)` and `limsup` bounds, minibatch schedule bridges, and almost-sure
iterate convergence (`thm:conv_it`) on separable real Hilbert spaces, including `miniBatchAvg`
theorems (`stoch_iterate_convergence*_of_minibatch`) under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Finite-Dimensional Law of the Iterated Logarithm (`lem:lil`) and Logistic Loss -/

section LILGradientEnvelope

private lemma sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (g : ℕ → E) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, g i = ∑ i ∈ Finset.range N, g (i + 1) :=
  Finset.sum_nbij' (· - 1) (· + 1) (fun _ hi ↦ mem_range.2 (by have := mem_Icc.1 hi; omega))
    (fun _ hi ↦ mem_Icc.2 (by have := mem_range.1 hi; omega)) (fun _ hi ↦ by
      have := mem_Icc.1 hi; omega) (fun _ _ ↦ by omega) fun _ hi ↦ by
        have := mem_Icc.1 hi; congr 1; omega

private lemma ae_limsup_iid_norm_sum_range_sub_div_le {H Ξ Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ₀ : Measure Ξ} {μ : Measure Ω}
    {F_x : Ξ → H} {m_x : H} (hmeas_F : AEStronglyMeasurable F_x μ₀) (hLp : MemLp F_x 2 μ₀)
    (hm_eq : m_x = ∫ ξ, F_x ξ ∂μ₀) {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ)
    (hmeas : ∀ i, Measurable (ζ i)) (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦
        ‖∑ i ∈ Finset.range N, (F_x (ζ i ω) - m_x)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (F_x (ζ i ω) - m_x)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, ‖F_x ξ‖ ^ 2 ∂μ₀) := by
  let g := hmeas_F.mk F_x
  have hg_sm : StronglyMeasurable g := hmeas_F.stronglyMeasurable_mk
  have hg_m : Measurable g := hg_sm.measurable; have hg_ae : F_x =ᵐ[μ₀] g := hmeas_F.ae_eq_mk
  let X : ℕ → Ω → H := fun i ω ↦ g (ζ i ω)
  have hindX : iIndepFun X μ := hind.comp (fun _ ↦ g) (fun _ ↦ hg_m)
  have hidentX : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hg_m.comp (hmeas i)).aemeasurable, (hg_m.comp (hmeas 0)).aemeasurable, by
      change Measure.map (g ∘ ζ i) μ = Measure.map (g ∘ ζ 0) μ
      rw [← Measure.map_map hg_m (hmeas i), ← Measure.map_map hg_m (hmeas 0), hmap i, hmap 0]⟩
  have hLpX0 : MemLp (X 0) 2 μ := (hLp.ae_eq hg_ae).comp_measurePreserving ⟨hmeas 0, hmap 0⟩
  have hmeanX0 : ∫ ω, X 0 ω ∂μ = m_x := by
    change ∫ ω, g (ζ 0 ω) ∂μ = m_x
    rw [← integral_map_of_stronglyMeasurable (hmeas 0) hg_sm, hmap 0, ← integral_congr_ae hg_ae,
      hm_eq]
  have hsqX0 : ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ = ∫ ξ, ‖F_x ξ‖ ^ 2 ∂μ₀ := by
    change ∫ ω, (fun ξ ↦ ‖g ξ‖ ^ 2) (ζ 0 ω) ∂μ = ∫ ξ, ‖F_x ξ‖ ^ 2 ∂μ₀
    have hsm2 : StronglyMeasurable (fun ξ ↦ ‖g ξ‖ ^ 2) := hg_sm.norm.pow 2
    rw [← integral_map_of_stronglyMeasurable (hmeas 0) hsm2, hmap 0]
    exact integral_congr_ae (hg_ae.mono fun ξ hξ ↦ by simp [hξ])
  filter_upwards [hindX.ae_isBoundedUnder_norm_sum_range_sub_div hidentX hLpX0,
    hindX.ae_limsup_norm_sum_range_sub_div_le_second_moment hidentX hLpX0, ae_all_iff.2 fun i ↦
      ae_of_ae_map (hmeas i).aemeasurable (by rw [hmap i]; exact hg_ae)] with ω ⟨hb, _⟩ hω heq
  have hseq : (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (F_x (ζ i ω) - m_x)‖ /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) = fun N : ℕ ↦
      ‖∑ i ∈ Finset.range N, (X i ω - ∫ ω', X 0 ω' ∂μ)‖ /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
    funext fun N ↦ by congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [heq i, hmeanX0]
  rw [hsqX0] at hω; exact ⟨hseq ▸ hb, hseq ▸ hω⟩

/-- **Lemma `lem:lil` (`sec_conviterateslil.tex:9-30`):** finite-dimensional LIL gradient-noise
envelope under `IsPopulationRiskProblem` and `HasPopRiskGradSecondMoment`. -/
theorem lem_lil {H Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {μ₀ : Measure Ξ} {μ : Measure Ω}
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H}
    {l : Ξ → ℝ} (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (h0 : HasPopRiskGradSecondMoment μ₀ gradF) {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ)
    (hmeas : ∀ i, Measurable (ζ i)) (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) (x : H) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N,
      (gradF x (ζ i ω) - gradf x)‖ / Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (gradF x (ζ i ω) - gradf x)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀) := by
  obtain ⟨hx_lp, hx_bd⟩ := hpop.memLp_two_gradF h0 x
  exact (ae_limsup_iid_norm_sum_range_sub_div_le (hpop.aestronglyMeasurable_gradF x) hx_lp
    (hpop.gradf_eq x) hind hmeas hmap).mono fun _ ⟨hb, hω⟩ ↦ ⟨hb, hω.trans hx_bd⟩

/-- `1`-indexed (`Finset.Icc 1 N`) variant of `lem_lil`. -/
theorem lem_lil_Icc {H Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {μ₀ : Measure Ξ} {μ : Measure Ω}
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H}
    {l : Ξ → ℝ} (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (h0 : HasPopRiskGradSecondMoment μ₀ gradF) {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ)
    (hmeas : ∀ i, Measurable (ζ i)) (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) (x : H) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦ ‖∑ i ∈ Finset.Icc 1 N,
      (gradF x (ζ i ω) - gradf x)‖ / Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.Icc 1 N, (gradF x (ζ i ω) - gradf x)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀) :=
  (lem_lil hpop h0 (hind.precomp Nat.succ_injective) (fun i ↦ hmeas (i + 1))
    (fun i ↦ hmap (i + 1)) x).mono fun _ hω ↦ by simpa only [sum_Icc_one_eq_sum_range] using hω

/-- Specialization of `lem_lil` to `EuclideanSpace ℝ (Fin n)`. -/
theorem lem_lil_euclidean {n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ₀ : Measure Ξ} {μ : Measure Ω}
    {F : EuclideanSpace ℝ (Fin n) → Ξ → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {l : Ξ → ℝ}
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (h0 : HasPopRiskGradSecondMoment μ₀ gradF) {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ)
    (hmeas : ∀ i, Measurable (ζ i)) (hmap : ∀ i, Measure.map (ζ i) μ = μ₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N,
      (gradF x (ζ i ω) - gradf x)‖ / Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (gradF x (ζ i ω) - gradf x)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀) :=
  lem_lil hpop h0 hind hmeas hmap x

/-- **Logistic-loss LIL improvement (`sec_conviterateslil.tex:34-53`):** under `MemLp φ 2 μ₀`
and binary labels `yb ∈ {0, 1}` a.s., the LIL envelope is bounded by `√(∫ ‖φ‖² ∂μ₀)`. -/
theorem logisticLoss_lil {n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ₀ : Measure Ξ} {μ : Measure Ω}
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)} (hφ : MemLp φ 2 μ₀)
    (hy_meas : AEStronglyMeasurable yb μ₀) (hy_bin : ∀ᵐ ξ ∂μ₀, yb ξ ∈ ({0, 1} : Set ℝ))
    {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ) (hmeas : ∀ i, Measurable (ζ i))
    (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦
        ‖∑ i ∈ Finset.range N, (logisticLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, logisticLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (logisticLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, logisticLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, ‖φ ξ‖ ^ 2 ∂μ₀) := by
  obtain ⟨_, hall⟩ := logisticLoss_gradSecondMoment hφ hy_meas hy_bin
  obtain ⟨hx_lp, hx_sq⟩ := hall x
  exact (ae_limsup_iid_norm_sum_range_sub_div_le hx_lp.aestronglyMeasurable hx_lp rfl hind hmeas
    hmap).mono fun _ ⟨hb, hω⟩ ↦ ⟨hb, hω.trans (Real.sqrt_le_sqrt hx_sq)⟩

/-- `1`-indexed (`Finset.Icc 1 N`) variant of `logisticLoss_lil`. -/
theorem logisticLoss_lil_Icc {n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ₀ : Measure Ξ} {μ : Measure Ω}
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)} (hφ : MemLp φ 2 μ₀)
    (hy_meas : AEStronglyMeasurable yb μ₀) (hy_bin : ∀ᵐ ξ ∂μ₀, yb ξ ∈ ({0, 1} : Set ℝ))
    {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ) (hmeas : ∀ i, Measurable (ζ i))
    (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦
        ‖∑ i ∈ Finset.Icc 1 N, (logisticLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, logisticLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.Icc 1 N, (logisticLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, logisticLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, ‖φ ξ‖ ^ 2 ∂μ₀) :=
  (logisticLoss_lil hφ hy_meas hy_bin (hind.precomp Nat.succ_injective) (fun i ↦ hmeas (i + 1))
    (fun i ↦ hmap (i + 1)) x).mono fun _ hω ↦ by simpa only [sum_Icc_one_eq_sum_range] using hω

private lemma quadLoss_lil_envelope_eq {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    (yb : Ξ → ℝ) (φ : Ξ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    √(∫ ξ, ‖quadLossGrad 0 (yb ξ) (φ ξ)‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, (‖φ ξ‖ ^ 2) ^ 2 ∂μ₀) =
      √(∫ ξ, yb ξ ^ 2 * ‖φ ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, ‖φ ξ‖ ^ 4 ∂μ₀) := by
  congr 1
  · congr 1; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [quadLossGrad_zero, norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs])
  · congr 2; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; ring)

/-- Quadratic-loss finite-dimensional LIL envelope under fourth-moment features and responses
(`Example [Quadratic loss]`, `sec_conviterateslil.tex:55-68`). -/
theorem quadLoss_lil_of_memLp_four {n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure Ω}
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)} (hφ : MemLp φ 4 μ₀) (hy : MemLp yb 4 μ₀)
    {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ) (hmeas : ∀ i, Measurable (ζ i))
    (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N,
        (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) - ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, yb ξ ^ 2 * ‖φ ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, ‖φ ξ‖ ^ 4 ∂μ₀) := by
  obtain ⟨hpop, h0⟩ := quadLoss_isPopulationRiskProblem_of_memLp_four hφ hy
  exact (lem_lil hpop h0 hind hmeas hmap x).mono fun _ ⟨hb, hω⟩ ↦
    ⟨hb, hω.trans_eq (quadLoss_lil_envelope_eq μ₀ yb φ x)⟩

/-- `1`-indexed (`Finset.Icc 1 N`) variant of `quadLoss_lil_of_memLp_four`. -/
theorem quadLoss_lil_of_memLp_four_Icc {n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure Ω}
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 4 μ₀) (hy : MemLp yb 4 μ₀) {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ)
    (hmeas : ∀ i, Measurable (ζ i)) (hmap : ∀ i, Measure.map (ζ i) μ = μ₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦ ‖∑ i ∈ Finset.Icc 1 N,
        (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) - ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.Icc 1 N, (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, yb ξ ^ 2 * ‖φ ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, ‖φ ξ‖ ^ 4 ∂μ₀) :=
  (quadLoss_lil_of_memLp_four hφ hy (hind.precomp Nat.succ_injective) (fun i ↦ hmeas (i + 1))
    (fun i ↦ hmap (i + 1)) x).mono fun _ hω ↦ by simpa only [sum_Icc_one_eq_sum_range] using hω

/-- Quadratic-loss finite-dimensional LIL envelope under fourth-moment features, second-moment
responses, and feature-response independence (`sec_conviterateslil.tex:55-68`). -/
theorem quadLoss_lil_of_indep {n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure Ω}
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 4 μ₀) (hy : MemLp yb 2 μ₀) (hindep : IndepFun φ yb μ₀)
    {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ) (hmeas : ∀ i, Measurable (ζ i))
    (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N,
        (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) - ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, yb ξ ^ 2 * ‖φ ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, ‖φ ξ‖ ^ 4 ∂μ₀) := by
  obtain ⟨hpop, h0⟩ := quadLoss_isPopulationRiskProblem_of_indep hφ hy hindep
  exact (lem_lil hpop h0 hind hmeas hmap x).mono fun _ ⟨hb, hω⟩ ↦
    ⟨hb, hω.trans_eq (quadLoss_lil_envelope_eq μ₀ yb φ x)⟩

/-- `1`-indexed (`Finset.Icc 1 N`) variant of `quadLoss_lil_of_indep`. -/
theorem quadLoss_lil_of_indep_Icc {n : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure Ω}
    {yb : Ξ → ℝ} {φ : Ξ → EuclideanSpace ℝ (Fin n)}
    (hφ : MemLp φ 4 μ₀) (hy : MemLp yb 2 μ₀) (hindep : IndepFun φ yb μ₀)
    {ζ : ℕ → Ω → Ξ} (hind : iIndepFun ζ μ) (hmeas : ∀ i, Measurable (ζ i))
    (hmap : ∀ i, Measure.map (ζ i) μ = μ₀) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂μ, atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ ↦ ‖∑ i ∈ Finset.Icc 1 N,
        (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) - ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      limsup (fun N : ℕ ↦ ‖∑ i ∈ Finset.Icc 1 N, (quadLossGrad x (yb (ζ i ω)) (φ (ζ i ω)) -
            ∫ ξ, quadLossGrad x (yb ξ) (φ ξ) ∂μ₀)‖ /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop ≤
        √(∫ ξ, yb ξ ^ 2 * ‖φ ξ‖ ^ 2 ∂μ₀) + ‖x‖ * √(∫ ξ, ‖φ ξ‖ ^ 4 ∂μ₀) :=
  (quadLoss_lil_of_indep hφ hy hindep (hind.precomp Nat.succ_injective) (fun i ↦ hmeas (i + 1))
    (fun i ↦ hmap (i + 1)) x).mono fun _ hω ↦ by simpa only [sum_Icc_one_eq_sum_range] using hω

end LILGradientEnvelope

/-! ### Minibatch Schedule Analytic Bounds -/

section MinibatchScheduleBounds

/-- For `3 ≤ N`, `1 / √N ≤ (1 / √(log (log 3))) * √(log (log N) / N)`. -/
theorem inv_sqrt_le_const_mul_sqrt_log_log_div {N : ℕ} (hN : 3 ≤ N) :
    1 / √(N : ℝ) ≤
      (1 / √(Real.log (Real.log 3))) * √(Real.log (Real.log (N : ℝ)) / (N : ℝ)) := by
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hll3 : 0 < Real.log (Real.log (3 : ℝ)) := by
    rw [← Real.log_one]; exact Real.log_lt_log zero_lt_one hlog3
  have hll_le : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hsqrt_le := Real.sqrt_le_sqrt hll_le
  have hsqrt3 : 0 < √(Real.log (Real.log 3)) := Real.sqrt_pos.2 hll3
  have hsqrtN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  rw [Real.sqrt_div (hll3.le.trans hll_le), div_mul_div_comm, one_mul,
    mul_comm (√(Real.log (Real.log 3))), div_le_div_iff₀ hsqrtN (mul_pos hsqrtN hsqrt3)]
  nlinarith

/-- Summability of `w k * √(log (log (N k)) / N k)` with `∀ᶠ k, 3 ≤ N k` implies summability
of `w k / √(N k)` for nonnegative weights `w`. -/
theorem summable_div_sqrt_of_summable_sqrt_log_log_div {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {N : ℕ → ℕ} (hN : ∀ᶠ k in atTop, 3 ≤ N k)
    (hsum : Summable (fun k : ℕ ↦ w k * √(Real.log (Real.log (N k : ℝ)) / (N k : ℝ)))) :
    Summable (fun k : ℕ ↦ w k / √(N k : ℝ)) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hN
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hw _) (Real.sqrt_nonneg _)) (fun j ↦ ?_)
    (((summable_nat_add_iff K).2 hsum).mul_left (1 / √(Real.log (Real.log 3))))
  simpa only [mul_one_div, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left
    (inv_sqrt_le_const_mul_sqrt_log_log_div (hK (j + K) (Nat.le_add_left K j))) (hw (j + K))

end MinibatchScheduleBounds

/-! ### Almost-Sure Iterate Convergence (`thm:conv_it`) on Separable Hilbert Spaces -/

section StochasticIterateConvergence

/-- Every `IsStochIGAHD` trajectory satisfies `IsPathwiseIGAHD` pointwise at every `ω : Ω`. -/
theorem IsStochIGAHD.toIsPathwiseIGAHD {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {gradf : H → H} {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α L : ℝ}
    (h : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L) (ω : Ω) :
    IsPathwiseIGAHD gradf (fun k ↦ x k ω) (fun k ↦ y k ω) (fun k ↦ Mx k ω)
      (fun k ↦ MxPrev k ω) (fun k ↦ My k ω) s β α L :=
  isPathwiseIGAHD_iff.2 ⟨h.alpha_ge_three, congrFun h.x_one_eq_x_zero ω, h.step_bounds,
    h.step_succ_le, fun k ↦ ⟨(h.beta_pos k).le, lt_of_lt_of_le (h.beta_lt_half_sqrt k)
      (by have := Real.sqrt_nonneg (s k); linarith)⟩,
    fun _ hk ↦ h.y_step_grad_add_err hk ω, fun _ hk ↦ h.x_step_grad_add_err hk ω⟩

private lemma integral_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_lp : MemLp g 2 μ) :
    ∫ ω, g ω ∂μ ≤ √(∫ ω, g ω ^ 2 ∂μ) := by
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg_lp.integrable_norm_pow two_ne_zero
  let B : ℝ := √(∫ ω, g ω ^ 2 ∂μ)
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))
  rcases (Real.sqrt_nonneg (∫ ω, g ω ^ 2 ∂μ)).eq_or_lt with hB0 | hB_pos
  · have hg0 : (fun ω ↦ g ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ sq_nonneg _) hg2).1
        (by linarith [hB_sq, sq_eq_zero_iff.2 hB0.symm])
    rw [integral_congr_ae (hg0.mono fun _ hω ↦ sq_eq_zero_iff.1 hω), integral_zero]
    exact Real.sqrt_nonneg _
  · have hmono := integral_mono ((hg_lp.integrable one_le_two).const_mul (2 * B))
      ((integrable_const (B ^ 2)).add hg2) fun ω ↦ by dsimp; nlinarith [sq_nonneg (B - g ω)]
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (integrable_const (B ^ 2)) hg2, integral_const,
      probReal_univ, smul_eq_mul, one_mul, ← hB_sq] at hmono
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * B)

/-- Almost-sure weighted norm summability `∑ w_k ‖M_k‖ < ∞` from a conditional second-moment
bound `condSqNorm (m k) μ (M k) ≤ (A + ‖z_k‖ B)² / N_k`, summability of `w_k / √N_k`, and
almost-sure boundedness of `(z_k)`. -/
theorem ae_summable_of_condSqNorm_le_on_ball {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup H]
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ k, m k ≤ mΩ) {z M : ℕ → Ω → H}
    (hz_sm : ∀ k, StronglyMeasurable[m k] (z k)) (hM_lp : ∀ k, MemLp (M k) 2 μ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {N : ℕ → ℕ} (hN_pos : ∀ k, 0 < N k)
    (hbd : ∀ k, condSqNorm (m k) μ (M k) ≤ᵐ[μ] fun ω ↦ (A + ‖z k ω‖ * B) ^ 2 / (N k : ℝ))
    (hsum : Summable (fun k : ℕ ↦ w k / √(N k : ℝ)))
    (hz_bdd : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖z k ω‖ ≤ R) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ w k * ‖M k ω‖) := by
  have h_fixed_R : ∀ R : ℕ, ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦
      ({ω' : Ω | ‖z k ω'‖ ≤ (R : ℝ)}).indicator (fun ω' ↦ w k * ‖M k ω'‖) ω) := fun R ↦ by
    let S : ℕ → Set Ω := fun k ↦ {ω | ‖z k ω‖ ≤ (R : ℝ)}
    let g : ℕ → Ω → ℝ := fun k ω ↦ (S k).indicator (fun ω' ↦ w k * ‖M k ω'‖) ω
    have hS_mk : ∀ k, MeasurableSet[m k] (S k) := fun k ↦
      measurableSet_Iic.preimage (hz_sm k).norm.measurable
    have hg_lp : ∀ k, MemLp (g k) 2 μ := fun k ↦
      ((hM_lp k).norm.const_smul (w k)).indicator (hm k _ (hS_mk k)).nullMeasurableSet
    have hg_nn : ∀ k ω, 0 ≤ g k ω := fun k ω ↦
      Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (hw k) (norm_nonneg _)) ω
    have hInt_le : ∀ k, ∫ ω, g k ω ∂μ ≤ (A + (R : ℝ) * B) * (w k / √(N k : ℝ)) := fun k ↦ by
      have hS_m := hm k _ (hS_mk k)
      have hg2_eq : ∫ ω, g k ω ^ 2 ∂μ = w k ^ 2 * ∫ ω in S k, condSqNorm (m k) μ (M k) ω ∂μ := by
        rw [show (fun ω ↦ g k ω ^ 2) = (S k).indicator (fun ω' ↦ w k ^ 2 * ‖M k ω'‖ ^ 2) from
          funext fun ω ↦ by by_cases hω : ω ∈ S k <;> simp [g, hω, mul_pow],
          integral_indicator hS_m, integral_const_mul,
          ← setIntegral_condExp (hm k) ((hM_lp k).integrable_norm_pow two_ne_zero) (hS_mk k)]
        congr 1; exact setIntegral_congr_ae hS_m
          ((condSqNorm_ae_eq_condExp (m k) μ (M k)).symm.mono fun ω hω _ ↦ hω)
      have hset_bd :
          ∫ ω in S k, condSqNorm (m k) μ (M k) ω ∂μ ≤ (A + (R : ℝ) * B) ^ 2 / (N k : ℝ) := by
        refine (setIntegral_mono_ae_restrict (integrable_condSqNorm (m k) μ (M k)).integrableOn
          (integrable_const ((A + (R : ℝ) * B) ^ 2 / (N k : ℝ))).integrableOn
          (ae_restrict_of_ae_restrict_of_subset Set.Subset.rfl <| by
            filter_upwards [ae_restrict_of_ae (hbd k), ae_restrict_mem hS_m] with ω hω hmem
            exact hω.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
              (add_nonneg hA (mul_nonneg (norm_nonneg _) hB))
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmem hB)) 2)
              (Nat.cast_nonneg _)))).trans <| by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) (by
            simpa only [probReal_univ] using
              measureReal_mono (Set.subset_univ (S k)) (measure_ne_top μ Set.univ))
      have hsq_bd : ∫ ω, g k ω ^ 2 ∂μ ≤ ((A + (R : ℝ) * B) * (w k / √(N k : ℝ))) ^ 2 := by
        rw [hg2_eq]
        refine (mul_le_mul_of_nonneg_left hset_bd (sq_nonneg (w k))).trans_eq ?_
        rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_pos.2 (hN_pos k)).le]; ring
      exact (integral_le_sqrt_integral_sq (hg_lp k)).trans
        ((Real.sqrt_le_sqrt hsq_bd).trans_eq (Real.sqrt_sq (by have := hw k; positivity)))
    exact ae_summable_of_nonneg_of_summable_integral (fun k ↦ (hg_lp k).integrable one_le_two)
      (fun k ↦ ae_of_all μ (hg_nn k)) (Summable.of_nonneg_of_le
        (fun k ↦ integral_nonneg (hg_nn k)) hInt_le (hsum.mul_left (A + (R : ℝ) * B)))
  filter_upwards [ae_all_iff.2 h_fixed_R, hz_bdd] with ω hω_all ⟨R₀, hR₀⟩
  obtain ⟨R, hR⟩ := exists_nat_ge R₀
  exact (hω_all R).congr fun k ↦ Set.indicator_of_mem ((hR₀ k).trans hR) _

/-- Pettis-type measurability along almost-sure weak limits in a separable real Hilbert space:
if each `x k` is `AEStronglyMeasurable` and `x k ω → xLim ω` weakly for `μ`-a.e. `ω`, then
`xLim` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_of_ae_tendsto_toWeakSpace {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {x : ℕ → Ω → H} {xLim : Ω → H}
    (hx : ∀ k, AEStronglyMeasurable (x k) μ)
    (hw : ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xLim ω)))) :
    AEStronglyMeasurable xLim μ := by
  obtain ⟨w, b, hb_coe⟩ := exists_hilbertBasis ℝ H
  obtain ⟨d, hd_cnt, hd_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hq_ex : ∀ u : w, ∃ y : H, y ∈ d ∧ dist y (u : H) < 1 / 2 := fun u ↦ by
    obtain ⟨y, hyb, hyd⟩ := hd_dense.inter_open_nonempty (Metric.ball (u : H) (1 / 2))
      Metric.isOpen_ball (Metric.nonempty_ball.2 (by norm_num))
    exact ⟨y, hyd, by simpa [Metric.mem_ball] using hyb⟩
  let q : w → d := fun u ↦ ⟨(hq_ex u).choose, (hq_ex u).choose_spec.1⟩
  have hq_inj : Function.Injective q := fun u v huv ↦ by
    by_contra hne
    have hdist_sq : dist (u : H) (v : H) ^ 2 = 2 := by
      rw [dist_eq_norm, ← hb_coe]; change ‖b u - b v‖ ^ 2 = 2
      rw [norm_sub_sq_real, b.orthonormal.1 u, b.orthonormal.1 v, b.orthonormal.2 hne]; norm_num
    have htri : dist (u : H) (v : H) ≤ dist (q u : H) (u : H) + dist (q v : H) (v : H) := by
      rw [← congrArg Subtype.val huv, dist_comm (q u : H)]; exact dist_triangle _ _ _
    nlinarith [dist_nonneg (x := (u : H)) (y := (v : H)),
      (hq_ex u).choose_spec.2, (hq_ex v).choose_spec.2]
  have : Countable d := hd_cnt.to_subtype; have : Countable w := hq_inj.countable
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat w
  let S : ℕ → Finset w := fun n ↦ (Finset.range n).preimage φ (fun _ _ _ _ hab ↦ hφ hab)
  have hS_tendsto : Tendsto S atTop atTop := tendsto_atTop_atTop.2 fun F ↦ ⟨F.sup φ + 1,
    fun _ _ _ hi ↦ Finset.mem_preimage.2 (Finset.mem_range.2 ((Finset.le_sup hi).trans_lt
      (by omega)))⟩
  have hcoord : ∀ i : w, AEStronglyMeasurable (fun ω ↦ ⟪b i, xLim ω⟫_ℝ) μ := fun i ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable (hx k))
      (hw.mono fun ω hω ↦ by simpa only [innerSL_apply_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hω (innerSL ℝ (b i)))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum (S n) fun i _ ↦ (hcoord i).smul_const (b i))
    (ae_of_all μ fun ω ↦ by simpa only [Function.comp_def, b.repr_apply_apply] using
      (b.hasSum_repr (xLim ω)).comp hS_tendsto)

private lemma norm_y_bdd_of_pathwise_x_bdd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {gradf : H → H} {x y Mx MxPrev My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ}
    (halg : IsPathwiseIGAHD gradf x y Mx MxPrev My s β α L)
    (hlip : ∀ u v : H, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hx_bdd : ∃ R : ℝ, ∀ k : ℕ, ‖x k‖ ≤ R)
    (hMx : Summable (fun k : ℕ ↦ s k * (k : ℝ) * ‖Mx k‖))
    (hMxPrev : Summable (fun k : ℕ ↦ s (k - 1) * (k : ℝ) * ‖MxPrev k‖)) :
    ∃ Ry : ℝ, ∀ k : ℕ, ‖y k‖ ≤ Ry := by
  obtain ⟨R₀, hR₀⟩ := hx_bdd; let R := max R₀ 0
  have hx_le : ∀ k, ‖x k‖ ≤ R := fun k ↦ (hR₀ k).trans (le_max_left _ _)
  let Sx := ∑' j : ℕ, s j * (j : ℝ) * ‖Mx j‖; let Sxp := ∑' j : ℕ, s (j - 1) * (j : ℝ) * ‖MxPrev j‖
  let C := R + (1 + α) * (2 * R) + 2 * (s 0 * ‖gradf 0‖ + R + Sx) +
    2 * (s 0 * ‖gradf 0‖ + R + Sxp)
  refine ⟨max ‖y 0‖ C, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right ‖y 0‖ C)
    have hs_nn := halg.step_nonneg
    have hgrad_le : ∀ j, s j * ‖gradf (x j)‖ ≤ s 0 * ‖gradf 0‖ + R := fun j ↦ by
      have := mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add (gradf (x j)) (gradf 0)).trans
        (add_le_add (by simpa only [sub_zero] using hlip (x j) 0) le_rfl)) (hs_nn j)
      have := mul_le_mul (halg.step_mul_L_le_one j) (hx_le j) (norm_nonneg _) zero_le_one
      have := mul_le_mul_of_nonneg_right (halg.step_antitone j.zero_le) (norm_nonneg (gradf 0))
      linarith
    have hbeta : ∀ j, 0 ≤ β j * √(s j) ∧ β j * √(s j) ≤ 2 * s j := fun j ↦
      ⟨mul_nonneg (halg.beta_nonneg j) (Real.sqrt_nonneg _), by
        have hsq : 2 * √(s j) * √(s j) = 2 * s j := by rw [mul_assoc, ← sq, Real.sq_sqrt (hs_nn j)]
        linarith [mul_le_mul_of_nonneg_right (halg.beta_lt j).le (Real.sqrt_nonneg (s j))]⟩
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1k : 0 ≤ 1 - 1 / (k : ℝ) ∧ 1 - 1 / (k : ℝ) ≤ 1 :=
      ⟨sub_nonneg.2 ((div_le_one (by linarith)).2 hkR), sub_le_self _ (by positivity)⟩
    have hα_abs : |alphaCoeff α k| ≤ 1 + α := by
      have hα0 : 0 ≤ α := by linarith [halg.alpha_ge_three]
      rw [alphaCoeff_of_pos α hk, abs_le]
      constructor <;> linarith [div_le_self hα0 hkR, div_nonneg hα0 (Nat.cast_nonneg k)]
    have hMx_k : s k * ‖Mx k‖ ≤ Sx :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hs_nn k) hkR) (norm_nonneg _)).trans
        (hMx.le_tsum k fun j _ ↦ by have := hs_nn j; positivity)
    have hMxP_k : s (k - 1) * ‖MxPrev k‖ ≤ Sxp :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hs_nn (k - 1)) hkR)
        (norm_nonneg _)).trans (hMxPrev.le_tsum k fun j _ ↦ by have := hs_nn (j - 1); positivity)
    have ht1 : ‖alphaCoeff α k • (x k - x (k - 1))‖ ≤ (1 + α) * (2 * R) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hα_abs (by linarith [norm_sub_le (x k) (x (k - 1)), hx_le k, hx_le (k - 1)])
        (norm_nonneg _) (by linarith [halg.alpha_ge_three])
    have ht2 : ‖(β k * √(s k)) • (gradf (x k) + Mx k)‖ ≤ 2 * (s 0 * ‖gradf 0‖ + R + Sx) := by
      rw [norm_smul, Real.norm_of_nonneg (hbeta k).1]
      have := (mul_le_mul_of_nonneg_right (hbeta k).2 (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le (gradf (x k)) (Mx k)) (by linarith [hs_nn k]))
      linarith [hgrad_le k, hMx_k, show 2 * s k * (‖gradf (x k)‖ + ‖Mx k‖) =
        2 * (s k * ‖gradf (x k)‖ + s k * ‖Mx k‖) by ring]
    have ht3 : ‖(β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) •
        (gradf (x (k - 1)) + MxPrev k)‖ ≤ 2 * (s 0 * ‖gradf 0‖ + R + Sxp) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hbeta (k - 1)).1 h1k.1)]
      have hcoeff := (mul_le_of_le_one_right (hbeta (k - 1)).1 h1k.2).trans (hbeta (k - 1)).2
      have := (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le (gradf (x (k - 1))) (MxPrev k))
          (by linarith [hs_nn (k - 1)]))
      linarith [hgrad_le (k - 1), hMxP_k, show 2 * s (k - 1) * (‖gradf (x (k - 1))‖ +
        ‖MxPrev k‖) = 2 * (s (k - 1) * ‖gradf (x (k - 1))‖ + s (k - 1) * ‖MxPrev k‖) by ring]
    rw [halg.y_step hk]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl) ?_)
    dsimp only [C]; linarith [hx_le k]

/-- **Theorem `thm:conv_it` (`sec_conviterateslil.tex:70-169`):** almost-sure objective decay,
weighted gradient-norm square-summability, supercritical weighted suboptimality summability, and
constant-step velocity bounds and weak iterate convergence to an `AEStronglyMeasurable` global
minimizer on an arbitrary separable real Hilbert space `H`. -/
theorem stoch_iterate_convergence {H Ξ Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H} {l : Ξ → ℝ}
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l) (hmin : (argminSet f).Nonempty)
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {x y Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α η : ℝ}
    (hfilt : ∀ k, ℱ k ≤ 𝒢 k ∧ 𝒢 k ≤ ℱ (k + 1))
    (halg : ∀ᵐ ω ∂μ, IsPathwiseIGAHD gradf (fun k ↦ x k ω) (fun k ↦ y k ω)
      (fun k ↦ Mx k ω) (fun k ↦ MxPrev k ω) (fun k ↦ My k ω) s β α (∫ ξ, l ξ ∂μ₀))
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k)) (hy_sm : ∀ k, StronglyMeasurable[𝒢 k] (y k))
    (hMx_lp : ∀ k, MemLp (Mx k) 2 μ) (hMxPrev_lp : ∀ k, MemLp (MxPrev k) 2 μ)
    (hMy_lp : ∀ k, MemLp (My k) 2 μ) {Nx NxPrev Ny : ℕ → ℕ}
    (hNx_pos : ∀ k, 0 < Nx k) (hNxPrev_pos : ∀ k, 0 < NxPrev k) (hNy_pos : ∀ k, 0 < Ny k)
    (hN_ge : ∀ᶠ k in atTop, 3 ≤ min (Nx k) (min (NxPrev k) (Ny k)))
    (hMx_bd : ∀ k, condSqNorm (ℱ k) μ (Mx k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (Nx k : ℝ))
    (hMxPrev_bd : ∀ k, condSqNorm (ℱ k) μ (MxPrev k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x (k - 1) ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (NxPrev k : ℝ))
    (hMy_bd : ∀ k, condSqNorm (𝒢 k) μ (My k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖y k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (Ny k : ℝ))
    (hsum : Summable (fun k : ℕ ↦ s k * (k : ℝ) * √(Real.log (Real.log
      (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) / (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))))
    (hsum_prev : Summable (fun k : ℕ ↦ s (k - 1) * (k : ℝ) * √(Real.log (Real.log
      (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) / (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))))
    (hx_bdd : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖x k ω‖ ≤ R) :
    (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      (∃ C ≥ 0, ∀ k ≥ 1, f (x k ω) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
        (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (0 < ⨅ k : ℕ, s k →
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2))) ∧
    (3 < α → ∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
    (3 < α → ∀ s₀ : ℝ, (∀ k, s k = s₀) →
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)) ∧
      ∃ xLim : Ω → H, AEStronglyMeasurable xLim μ ∧ ∀ᵐ ω ∂μ, xLim ω ∈ argminSet f ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xLim ω)))) := by
  have hs_nn : ∀ k, 0 ≤ s k := halg.exists.choose_spec.step_nonneg
  let N : ℕ → ℕ := fun k ↦ min (Nx k) (min (NxPrev k) (Ny k))
  have hN_pos : ∀ k, 0 < N k := fun k ↦ lt_min (hNx_pos k) (lt_min (hNxPrev_pos k) (hNy_pos k))
  have hdiv_le {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {M : ℕ → ℕ} (hNM : ∀ k, N k ≤ M k)
      (hwN : Summable (fun k ↦ w k / √(N k : ℝ))) : Summable (fun k ↦ w k / √(M k : ℝ)) :=
    hwN.of_nonneg_of_le (fun k ↦ div_nonneg (hw k) (Real.sqrt_nonneg _)) fun k ↦
      div_le_div_of_nonneg_left (hw k) (Real.sqrt_pos.2 (Nat.cast_pos.2 (hN_pos k)))
        (Real.sqrt_le_sqrt (by exact_mod_cast hNM k))
  let w : ℕ → ℝ := fun k ↦ s k * (k : ℝ); let wp : ℕ → ℝ := fun k ↦ s (k - 1) * (k : ℝ)
  have hw : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (hs_nn k) (Nat.cast_nonneg k)
  have hwp : ∀ k, 0 ≤ wp k := fun k ↦ mul_nonneg (hs_nn (k - 1)) (Nat.cast_nonneg k)
  have hdiv := summable_div_sqrt_of_summable_sqrt_log_log_div hw hN_ge
    (hsum.congr fun k ↦ by dsimp only [w]; simp only [Nat.cast_min])
  have hdiv_prev := summable_div_sqrt_of_summable_sqrt_log_log_div hwp hN_ge
    (hsum_prev.congr fun k ↦ by dsimp only [wp]; simp only [Nat.cast_min])
  have hMx_ae : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ w k * ‖Mx k ω‖) :=
    ae_summable_of_condSqNorm_le_on_ball (fun k ↦ ℱ.le k) hx_sm hMx_lp (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hw hNx_pos hMx_bd (hdiv_le hw (fun k ↦ min_le_left _ _) hdiv) hx_bdd
  have hMxPrev_ae : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ wp k * ‖MxPrev k ω‖) :=
    ae_summable_of_condSqNorm_le_on_ball (fun k ↦ ℱ.le k)
      (fun k ↦ (hx_sm (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))) hMxPrev_lp (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hwp hNxPrev_pos hMxPrev_bd
      (hdiv_le hwp (fun k ↦ (min_le_right _ _).trans (min_le_left _ _)) hdiv_prev)
      (hx_bdd.mono fun _ ⟨R, hR⟩ ↦ ⟨R, fun k ↦ hR (k - 1)⟩)
  have hprob := hpop.toConvexSmoothProblem hmin
  have hy_bdd : ∀ᵐ ω ∂μ, ∃ Ry : ℝ, ∀ k : ℕ, ‖y k ω‖ ≤ Ry :=
    (halg.and (hx_bdd.and (hMx_ae.and hMxPrev_ae))).mono fun _ ⟨h1, h2, h3, h4⟩ ↦
      norm_y_bdd_of_pathwise_x_bdd h1 hprob.hasLipschitzGrad.lipschitz h2 h3 h4
  have hMy_ae : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ w k * ‖My k ω‖) :=
    ae_summable_of_condSqNorm_le_on_ball (fun k ↦ (hfilt k).2.trans (ℱ.le (k + 1))) hy_sm hMy_lp
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hw hNy_pos hMy_bd
      (hdiv_le hw (fun k ↦ (min_le_right _ _).trans (min_le_right _ _)) hdiv) hy_bdd
  have hpw := (halg.and (hMx_ae.and (hMxPrev_ae.and hMy_ae))).mono
    fun ω ⟨hω_alg, h1, h2, h3⟩ ↦ pathwise_inexact_igahd_convergence hprob hω_alg
      (detSepErrorSummable_iff.2 ⟨h1, h2, h3⟩) hη hβ
  refine ⟨hpw.mono fun _ h ↦ h.1, hpw.mono fun _ h ↦ h.2.1, fun hi ↦
    ⟨hpw.mono fun _ h ↦ (h.2.2.1 hi).1, hpw.mono fun _ h ↦ (h.2.2.1 hi).2.1,
      hpw.mono fun _ h ↦ (h.2.2.1 hi).2.2⟩, fun hα3 ↦ hpw.mono fun _ h ↦ h.2.2.2.1 hα3,
    fun hα3 s₀ hsc ↦ ⟨hpw.mono fun _ h ↦ (h.2.2.2.2 hα3 s₀ hsc).1,
      hpw.mono fun _ h ↦ (h.2.2.2.2 hα3 s₀ hsc).2.1, ?_⟩⟩
  classical
  let P : Ω → Prop := fun ω ↦ ∃ z ∈ argminSet f,
    Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H z))
  let xLim : Ω → H := fun ω ↦ if h : P ω then Classical.choose h else hmin.some
  have hxLim_ae : ∀ᵐ ω ∂μ, xLim ω ∈ argminSet f ∧
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xLim ω))) :=
    (hpw.mono fun _ h ↦ (h.2.2.2.2 hα3 s₀ hsc).2.2).mono fun ω hω ↦ by
      dsimp only [xLim]; split_ifs with hP <;> [exact Classical.choose_spec hP; exact absurd hω hP]
  exact ⟨xLim, aestronglyMeasurable_of_ae_tendsto_toWeakSpace (fun k ↦
    ((hx_sm k).mono (ℱ.le k)).aestronglyMeasurable) (hxLim_ae.mono fun _ h ↦ h.2), hxLim_ae⟩

/-- Step-ratio specialization of `stoch_iterate_convergence` (`thm:conv_it`): assuming a bounded
step-size ratio `s (k - 1) ≤ C * s k` (`k ≥ 1`), only the single `s k`-weighted LIL minibatch
summability hypothesis is required. -/
theorem stoch_iterate_convergence_of_step_ratio {H Ξ Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H} {l : Ξ → ℝ}
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l) (hmin : (argminSet f).Nonempty)
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {x y Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α η : ℝ}
    (hfilt : ∀ k, ℱ k ≤ 𝒢 k ∧ 𝒢 k ≤ ℱ (k + 1))
    (halg : ∀ᵐ ω ∂μ, IsPathwiseIGAHD gradf (fun k ↦ x k ω) (fun k ↦ y k ω)
      (fun k ↦ Mx k ω) (fun k ↦ MxPrev k ω) (fun k ↦ My k ω) s β α (∫ ξ, l ξ ∂μ₀))
    (hη : 0 < η ∧ η ≤ 1) (hβ : ∀ k, β k = η * √(s k) / 2)
    (hx_sm : ∀ k, StronglyMeasurable[ℱ k] (x k)) (hy_sm : ∀ k, StronglyMeasurable[𝒢 k] (y k))
    (hMx_lp : ∀ k, MemLp (Mx k) 2 μ) (hMxPrev_lp : ∀ k, MemLp (MxPrev k) 2 μ)
    (hMy_lp : ∀ k, MemLp (My k) 2 μ) {Nx NxPrev Ny : ℕ → ℕ}
    (hNx_pos : ∀ k, 0 < Nx k) (hNxPrev_pos : ∀ k, 0 < NxPrev k) (hNy_pos : ∀ k, 0 < Ny k)
    (hN_ge : ∀ᶠ k in atTop, 3 ≤ min (Nx k) (min (NxPrev k) (Ny k)))
    (hMx_bd : ∀ k, condSqNorm (ℱ k) μ (Mx k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (Nx k : ℝ))
    (hMxPrev_bd : ∀ k, condSqNorm (ℱ k) μ (MxPrev k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x (k - 1) ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (NxPrev k : ℝ))
    (hMy_bd : ∀ k, condSqNorm (𝒢 k) μ (My k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖y k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (Ny k : ℝ))
    (hratio : ∃ C : ℝ, ∀ k ≥ 1, s (k - 1) ≤ C * s k)
    (hsum : Summable (fun k : ℕ ↦ s k * (k : ℝ) * √(Real.log (Real.log
      (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) / (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))))
    (hx_bdd : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖x k ω‖ ≤ R) :
    (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      (∃ C ≥ 0, ∀ k ≥ 1, f (x k ω) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
        (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (0 < ⨅ k : ℕ, s k →
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2))) ∧
    (3 < α → ∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
    (3 < α → ∀ s₀ : ℝ, (∀ k, s k = s₀) →
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)) ∧
      ∃ xLim : Ω → H, AEStronglyMeasurable xLim μ ∧ ∀ᵐ ω ∂μ, xLim ω ∈ argminSet f ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xLim ω)))) := by
  obtain ⟨C, hC⟩ := hratio; have hs_nn : ∀ k, 0 ≤ s k := halg.exists.choose_spec.step_nonneg
  have hsum_prev := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (hs_nn (k - 1)) (Nat.cast_nonneg k)) (Real.sqrt_nonneg _))
    (fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((hC k hk).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (hs_nn k))) (Nat.cast_nonneg k))
          (Real.sqrt_nonneg _)).trans_eq (by ring))
    (hsum.mul_left (max C 0))
  exact stoch_iterate_convergence hpop hmin hfilt halg hη hβ hx_sm hy_sm hMx_lp hMxPrev_lp hMy_lp
    hNx_pos hNxPrev_pos hNy_pos hN_ge hMx_bd hMxPrev_bd hMy_bd hsum hsum_prev hx_bdd

/-- Constant-step specialization of `stoch_iterate_convergence` (`thm:conv_it`) for
`IsStochIGAHD` with `3 < α`, `s k = s₀`, and `β k = η * √(s k) / 2` (`0 < η < 1`), requiring
only the single LIL minibatch summability condition. -/
theorem stoch_iterate_convergence_const_step {H Ξ Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H} {l : Ξ → ℝ}
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l) (hmin : (argminSet f).Nonempty)
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α η s₀ : ℝ}
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α (∫ ξ, l ξ ∂μ₀))
    (hα : 3 < α) (hs_const : ∀ k, s k = s₀) (hη : 0 < η ∧ η < 1)
    (hβ : ∀ k, β k = η * √(s k) / 2) {Nx NxPrev Ny : ℕ → ℕ}
    (hNx_pos : ∀ k, 0 < Nx k) (hNxPrev_pos : ∀ k, 0 < NxPrev k) (hNy_pos : ∀ k, 0 < Ny k)
    (hN_ge : ∀ᶠ k in atTop, 3 ≤ min (Nx k) (min (NxPrev k) (Ny k)))
    (hMx_bd : ∀ k, condSqNorm (ℱ k) μ (Mx k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (Nx k : ℝ))
    (hMxPrev_bd : ∀ k, condSqNorm (ℱ k) μ (MxPrev k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x (k - 1) ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (NxPrev k : ℝ))
    (hMy_bd : ∀ k, condSqNorm (𝒢 k) μ (My k) ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖y k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (Ny k : ℝ))
    (hsum : Summable (fun k : ℕ ↦ s₀ * (k : ℝ) * √(Real.log (Real.log
      (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) / (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))))
    (hx_bdd : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖x k ω‖ ≤ R) :
    (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      (∃ C ≥ 0, ∀ k ≥ 1, f (x k ω) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
        (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
    (∀ᵐ ω ∂μ, BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)) ∧
    ∃ xLim : Ω → H, AEStronglyMeasurable xLim μ ∧ ∀ᵐ ω ∂μ, xLim ω ∈ argminSet f ∧
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xLim ω))) := by
  obtain ⟨h1, h2a, h2b, h3, h4⟩ := stoch_iterate_convergence hpop hmin halg.filtration_le
    (ae_of_all μ halg.toIsPathwiseIGAHD) ⟨hη.1, hη.2.le⟩ hβ halg.stronglyMeasurable_x
    halg.stronglyMeasurable_y halg.memLp_mx halg.memLp_mxPrev halg.memLp_my hNx_pos hNxPrev_pos
    hNy_pos hN_ge hMx_bd hMxPrev_bd hMy_bd (hsum.congr fun k ↦ by rw [hs_const k])
    (hsum.congr fun k ↦ by rw [hs_const (k - 1)]) hx_bdd
  obtain ⟨h2c, h2d, h2e⟩ := h2b (by
    rw [show s = fun _ ↦ s₀ from funext hs_const, ciInf_const]; exact hs_const 0 ▸ halg.step_pos 0)
  obtain ⟨h4a, h4b, h4c⟩ := h4 hα s₀ hs_const; exact ⟨h1, h2a, h2c, h2d, h2e, h3 hα, h4a, h4b, h4c⟩

private lemma condSqNorm_minibatch_gradF_le {H Ξ Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ξ] {m mΩ : MeasurableSpace Ω}
    {μ₀ : Measure Ξ} {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H} {l : Ξ → ℝ}
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (h0 : HasPopRiskGradSecondMoment μ₀ gradF) (hm : m ≤ mΩ) {N : ℕ} (hN : 0 < N)
    {z G M : Ω → H} {ζ : Fin N → Ω → Ξ} (hz_sm : StronglyMeasurable[m] z)
    (hgrad_cont : Continuous gradf) (hM_lp : MemLp M 2 μ)
    (hG : ∀ ω, G ω = miniBatchAvg (fun i ↦ gradF (z ω) (ζ i ω)) Finset.univ)
    (hM : ∀ ω, M ω = G ω - gradf (z ω)) (hmp : MeasurePreserving (ζ ⟨0, hN⟩) μ μ₀)
    (hg_lp : ∀ i, MemLp (fun ω ↦ gradF (z ω) (ζ i ω)) 2 μ)
    (horth : ∀ i j, i ≠ j → μ[fun ω ↦ ⟪gradF (z ω) (ζ i ω) - gradf (z ω),
      gradF (z ω) (ζ j ω) - gradf (z ω)⟫_ℝ | m] =ᵐ[μ] 0)
    (hunb : μ[fun ω ↦ gradF (z ω) (ζ ⟨0, hN⟩ ω) | m] =ᵐ[μ] fun ω ↦ gradf (z ω))
    (hident : ∀ i, μ[fun ω ↦ ‖gradF (z ω) (ζ i ω) - gradf (z ω)‖ ^ 2 | m] =ᵐ[μ]
      μ[fun ω ↦ ‖gradF (z ω) (ζ ⟨0, hN⟩ ω) - gradf (z ω)‖ ^ 2 | m])
    (h0_ce : μ[fun ω ↦ ‖gradF 0 (ζ ⟨0, hN⟩ ω)‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce : μ[fun ω ↦ l (ζ ⟨0, hN⟩ ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀) :
    condSqNorm m μ M ≤ᵐ[μ] fun ω ↦
      (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖z ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 / (N : ℝ) := by
  have hG_lp : MemLp G 2 μ := by
    rw [show G = (N : ℝ)⁻¹ • ∑ i : Fin N, fun ω ↦ gradF (z ω) (ζ i ω) from funext fun ω ↦ by
      rw [hG ω, miniBatchAvg_def, card_univ, Fintype.card_fin, Pi.smul_apply, Finset.sum_apply]]
    exact (memLp_finsetSum' Finset.univ fun i _ ↦ hg_lp i).const_smul _
  have hgrad_lp : MemLp (fun ω ↦ gradf (z ω)) 2 μ := by
    rw [show (fun ω ↦ gradf (z ω)) = G - M from funext fun ω ↦ by rw [Pi.sub_apply, hM ω]; abel]
    exact hG_lp.sub hM_lp
  have hmb := minibatch_condSqNorm_tower_le le_rfl hm hN hg_lp
    (hgrad_cont.comp_stronglyMeasurable hz_sm).aestronglyMeasurable hgrad_lp horth hunb hident
  rw [show (fun ω ↦ miniBatchAvg (fun i ↦ gradF (z ω) (ζ i ω)) Finset.univ - gradf (z ω)) = M
    from funext fun ω ↦ by rw [← hG ω, ← hM ω]] at hmb
  have hce := hpop.condExp_norm_sq_gradF_le_of_stronglyMeasurable hm hz_sm (hg_lp ⟨0, hN⟩)
    ((hasPopRiskGradSecondMoment_iff.1 h0).comp_measurePreserving hmp) (by
      simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using
        (hpop.memLp_l.comp_measurePreserving hmp).integrable_norm_pow two_ne_zero) h0_ce hl_ce
  filter_upwards [hmb, condSqNorm_ae_eq_condExp m μ (fun ω ↦ gradF (z ω) (ζ ⟨0, hN⟩ ω)), hce]
    with ω h1 hc h2
  rw [div_eq_inv_mul]; exact h1.trans (mul_le_mul_of_nonneg_left (hc ▸ h2) (by positivity))

/-- End-to-end `miniBatchAvg` formalization of `thm:conv_it` (`sec_conviterateslil.tex:70-169`
and `alg:hdds`) deriving the conditional second-moment error envelopes from
`IsPopulationRiskProblem`, `HasPopRiskGradSecondMoment` (`eq:assumlil`), and `IsStochIGAHD`. -/
theorem stoch_iterate_convergence_of_minibatch {H Ξ Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H} {l : Ξ → ℝ}
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (h0 : HasPopRiskGradSecondMoment μ₀ gradF) (hmin : (argminSet f).Nonempty)
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α η : ℝ}
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α (∫ ξ, l ξ ∂μ₀))
    (hη : 0 < η ∧ η < 1) (hβ : ∀ k, β k = η * √(s k) / 2) {Nx NxPrev Ny : ℕ → ℕ}
    (hNx_pos : ∀ k, 0 < Nx k) (hNxPrev_pos : ∀ k, 0 < NxPrev k) (hNy_pos : ∀ k, 0 < Ny k)
    (hN_ge : ∀ᶠ k in atTop, 3 ≤ min (Nx k) (min (NxPrev k) (Ny k)))
    {ζx : ∀ k, Fin (Nx k) → Ω → Ξ} {ζxPrev : ∀ k, Fin (NxPrev k) → Ω → Ξ}
    {ζy : ∀ k, Fin (Ny k) → Ω → Ξ}
    (hGx : ∀ k ω, Gx k ω = miniBatchAvg (fun i ↦ gradF (x k ω) (ζx k i ω)) Finset.univ)
    (hGxPrev : ∀ k ω,
      GxPrev k ω = miniBatchAvg (fun i ↦ gradF (x (k - 1) ω) (ζxPrev k i ω)) Finset.univ)
    (hGy : ∀ k ω, Gy k ω = miniBatchAvg (fun i ↦ gradF (y k ω) (ζy k i ω)) Finset.univ)
    (hmp_x : ∀ k, MeasurePreserving (ζx k ⟨0, hNx_pos k⟩) μ μ₀)
    (hmp_xPrev : ∀ k, MeasurePreserving (ζxPrev k ⟨0, hNxPrev_pos k⟩) μ μ₀)
    (hmp_y : ∀ k, MeasurePreserving (ζy k ⟨0, hNy_pos k⟩) μ μ₀)
    (hgx_lp : ∀ k i, MemLp (fun ω ↦ gradF (x k ω) (ζx k i ω)) 2 μ)
    (hgxPrev_lp : ∀ k i, MemLp (fun ω ↦ gradF (x (k - 1) ω) (ζxPrev k i ω)) 2 μ)
    (hgy_lp : ∀ k i, MemLp (fun ω ↦ gradF (y k ω) (ζy k i ω)) 2 μ)
    (horth_x : ∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gradF (x k ω) (ζx k i ω) - gradf (x k ω),
      gradF (x k ω) (ζx k j ω) - gradf (x k ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_xPrev : ∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gradF (x (k - 1) ω) (ζxPrev k i ω) -
      gradf (x (k - 1) ω), gradF (x (k - 1) ω) (ζxPrev k j ω) - gradf (x (k - 1) ω)⟫_ℝ | ℱ k]
      =ᵐ[μ] 0)
    (horth_y : ∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gradF (y k ω) (ζy k i ω) - gradf (y k ω),
      gradF (y k ω) (ζy k j ω) - gradf (y k ω)⟫_ℝ | 𝒢 k] =ᵐ[μ] 0)
    (hunb_x : ∀ k,
      μ[fun ω ↦ gradF (x k ω) (ζx k ⟨0, hNx_pos k⟩ ω) | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x k ω))
    (hunb_xPrev : ∀ k, μ[fun ω ↦ gradF (x (k - 1) ω) (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ gradf (x (k - 1) ω))
    (hunb_y : ∀ k,
      μ[fun ω ↦ gradF (y k ω) (ζy k ⟨0, hNy_pos k⟩ ω) | 𝒢 k] =ᵐ[μ] fun ω ↦ gradf (y k ω))
    (hident_x : ∀ k i, μ[fun ω ↦ ‖gradF (x k ω) (ζx k i ω) - gradf (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gradF (x k ω) (ζx k ⟨0, hNx_pos k⟩ ω) - gradf (x k ω)‖ ^ 2 | ℱ k])
    (hident_xPrev : ∀ k i, μ[fun ω ↦ ‖gradF (x (k - 1) ω) (ζxPrev k i ω) -
      gradf (x (k - 1) ω)‖ ^ 2 | ℱ k] =ᵐ[μ] μ[fun ω ↦
      ‖gradF (x (k - 1) ω) (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω) - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k])
    (hident_y : ∀ k i, μ[fun ω ↦ ‖gradF (y k ω) (ζy k i ω) - gradf (y k ω)‖ ^ 2 | 𝒢 k] =ᵐ[μ]
      μ[fun ω ↦ ‖gradF (y k ω) (ζy k ⟨0, hNy_pos k⟩ ω) - gradf (y k ω)‖ ^ 2 | 𝒢 k])
    (h0_ce_x : ∀ k, μ[fun ω ↦ ‖gradF 0 (ζx k ⟨0, hNx_pos k⟩ ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce_x : ∀ k, μ[fun ω ↦ l (ζx k ⟨0, hNx_pos k⟩ ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀)
    (h0_ce_xPrev : ∀ k, μ[fun ω ↦ ‖gradF 0 (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce_xPrev : ∀ k, μ[fun ω ↦ l (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω) ^ 2 | ℱ k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀)
    (h0_ce_y : ∀ k, μ[fun ω ↦ ‖gradF 0 (ζy k ⟨0, hNy_pos k⟩ ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce_y : ∀ k, μ[fun ω ↦ l (ζy k ⟨0, hNy_pos k⟩ ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀)
    (hsum : Summable (fun k : ℕ ↦ s k * (k : ℝ) * √(Real.log (Real.log
      (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) / (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))))
    (hsum_prev : Summable (fun k : ℕ ↦ s (k - 1) * (k : ℝ) * √(Real.log (Real.log
      (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) / (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))))
    (hx_bdd : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖x k ω‖ ≤ R) :
    (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      (∃ C ≥ 0, ∀ k ≥ 1, f (x k ω) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
        (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (0 < ⨅ k : ℕ, s k →
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2))) ∧
    (3 < α → ∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
    (3 < α → ∀ s₀ : ℝ, (∀ k, s k = s₀) →
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)) ∧
      ∃ xLim : Ω → H, AEStronglyMeasurable xLim μ ∧ ∀ᵐ ω ∂μ, xLim ω ∈ argminSet f ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xLim ω)))) := by
  have hc := hpop.hasLipschitzGrad.continuous_grad
  refine stoch_iterate_convergence hpop hmin halg.filtration_le
    (ae_of_all μ halg.toIsPathwiseIGAHD) ⟨hη.1, hη.2.le⟩ hβ halg.stronglyMeasurable_x
    halg.stronglyMeasurable_y halg.memLp_mx halg.memLp_mxPrev halg.memLp_my hNx_pos hNxPrev_pos
    hNy_pos hN_ge
    (fun k ↦ condSqNorm_minibatch_gradF_le hpop h0 (ℱ.le k) (hNx_pos k)
      (halg.stronglyMeasurable_x k) hc (halg.memLp_mx k) (hGx k) (halg.mx_eq k) (hmp_x k)
      (hgx_lp k) (horth_x k) (hunb_x k) (hident_x k) (h0_ce_x k) (hl_ce_x k))
    (fun k ↦ condSqNorm_minibatch_gradF_le hpop h0 (ℱ.le k) (hNxPrev_pos k)
      ((halg.stronglyMeasurable_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))) hc
      (halg.memLp_mxPrev k) (hGxPrev k) (halg.mxPrev_eq k) (hmp_xPrev k) (hgxPrev_lp k)
      (horth_xPrev k) (hunb_xPrev k) (hident_xPrev k) (h0_ce_xPrev k) (hl_ce_xPrev k))
    (fun k ↦ condSqNorm_minibatch_gradF_le hpop h0 (halg.mid_le_ambient k) (hNy_pos k)
      (halg.stronglyMeasurable_y k) hc (halg.memLp_my k) (hGy k) (halg.my_eq k) (hmp_y k)
      (hgy_lp k) (horth_y k) (hunb_y k) (hident_y k) (h0_ce_y k) (hl_ce_y k))
    hsum hsum_prev hx_bdd

/-- Constant-step end-to-end `miniBatchAvg` specialization of `thm:conv_it`
(`sec_conviterateslil.tex` and `alg:hdds`) requiring only the single LIL minibatch summability
condition. -/
theorem stoch_iterate_convergence_const_step_of_minibatch {H Ξ Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀] {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ]
    {F : H → Ξ → ℝ} {gradF : H → Ξ → H} {f : H → ℝ} {gradf : H → H} {l : Ξ → ℝ}
    (hpop : IsPopulationRiskProblem μ₀ F gradF f gradf l)
    (h0 : HasPopRiskGradSecondMoment μ₀ gradF) (hmin : (argminSet f).Nonempty)
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → H} {s β : ℕ → ℝ} {α η s₀ : ℝ}
    (halg : IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α (∫ ξ, l ξ ∂μ₀))
    (hα : 3 < α) (hs_const : ∀ k, s k = s₀) (hη : 0 < η ∧ η < 1)
    (hβ : ∀ k, β k = η * √(s k) / 2) {Nx NxPrev Ny : ℕ → ℕ}
    (hNx_pos : ∀ k, 0 < Nx k) (hNxPrev_pos : ∀ k, 0 < NxPrev k) (hNy_pos : ∀ k, 0 < Ny k)
    (hN_ge : ∀ᶠ k in atTop, 3 ≤ min (Nx k) (min (NxPrev k) (Ny k)))
    {ζx : ∀ k, Fin (Nx k) → Ω → Ξ} {ζxPrev : ∀ k, Fin (NxPrev k) → Ω → Ξ}
    {ζy : ∀ k, Fin (Ny k) → Ω → Ξ}
    (hGx : ∀ k ω, Gx k ω = miniBatchAvg (fun i ↦ gradF (x k ω) (ζx k i ω)) Finset.univ)
    (hGxPrev : ∀ k ω,
      GxPrev k ω = miniBatchAvg (fun i ↦ gradF (x (k - 1) ω) (ζxPrev k i ω)) Finset.univ)
    (hGy : ∀ k ω, Gy k ω = miniBatchAvg (fun i ↦ gradF (y k ω) (ζy k i ω)) Finset.univ)
    (hmp_x : ∀ k, MeasurePreserving (ζx k ⟨0, hNx_pos k⟩) μ μ₀)
    (hmp_xPrev : ∀ k, MeasurePreserving (ζxPrev k ⟨0, hNxPrev_pos k⟩) μ μ₀)
    (hmp_y : ∀ k, MeasurePreserving (ζy k ⟨0, hNy_pos k⟩) μ μ₀)
    (hgx_lp : ∀ k i, MemLp (fun ω ↦ gradF (x k ω) (ζx k i ω)) 2 μ)
    (hgxPrev_lp : ∀ k i, MemLp (fun ω ↦ gradF (x (k - 1) ω) (ζxPrev k i ω)) 2 μ)
    (hgy_lp : ∀ k i, MemLp (fun ω ↦ gradF (y k ω) (ζy k i ω)) 2 μ)
    (horth_x : ∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gradF (x k ω) (ζx k i ω) - gradf (x k ω),
      gradF (x k ω) (ζx k j ω) - gradf (x k ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0)
    (horth_xPrev : ∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gradF (x (k - 1) ω) (ζxPrev k i ω) -
      gradf (x (k - 1) ω), gradF (x (k - 1) ω) (ζxPrev k j ω) - gradf (x (k - 1) ω)⟫_ℝ | ℱ k]
      =ᵐ[μ] 0)
    (horth_y : ∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gradF (y k ω) (ζy k i ω) - gradf (y k ω),
      gradF (y k ω) (ζy k j ω) - gradf (y k ω)⟫_ℝ | 𝒢 k] =ᵐ[μ] 0)
    (hunb_x : ∀ k,
      μ[fun ω ↦ gradF (x k ω) (ζx k ⟨0, hNx_pos k⟩ ω) | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x k ω))
    (hunb_xPrev : ∀ k, μ[fun ω ↦ gradF (x (k - 1) ω) (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ gradf (x (k - 1) ω))
    (hunb_y : ∀ k,
      μ[fun ω ↦ gradF (y k ω) (ζy k ⟨0, hNy_pos k⟩ ω) | 𝒢 k] =ᵐ[μ] fun ω ↦ gradf (y k ω))
    (hident_x : ∀ k i, μ[fun ω ↦ ‖gradF (x k ω) (ζx k i ω) - gradf (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
      μ[fun ω ↦ ‖gradF (x k ω) (ζx k ⟨0, hNx_pos k⟩ ω) - gradf (x k ω)‖ ^ 2 | ℱ k])
    (hident_xPrev : ∀ k i, μ[fun ω ↦ ‖gradF (x (k - 1) ω) (ζxPrev k i ω) -
      gradf (x (k - 1) ω)‖ ^ 2 | ℱ k] =ᵐ[μ] μ[fun ω ↦
      ‖gradF (x (k - 1) ω) (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω) - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k])
    (hident_y : ∀ k i, μ[fun ω ↦ ‖gradF (y k ω) (ζy k i ω) - gradf (y k ω)‖ ^ 2 | 𝒢 k] =ᵐ[μ]
      μ[fun ω ↦ ‖gradF (y k ω) (ζy k ⟨0, hNy_pos k⟩ ω) - gradf (y k ω)‖ ^ 2 | 𝒢 k])
    (h0_ce_x : ∀ k, μ[fun ω ↦ ‖gradF 0 (ζx k ⟨0, hNx_pos k⟩ ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce_x : ∀ k, μ[fun ω ↦ l (ζx k ⟨0, hNx_pos k⟩ ω) ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀)
    (h0_ce_xPrev : ∀ k, μ[fun ω ↦ ‖gradF 0 (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce_xPrev : ∀ k, μ[fun ω ↦ l (ζxPrev k ⟨0, hNxPrev_pos k⟩ ω) ^ 2 | ℱ k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀)
    (h0_ce_y : ∀ k, μ[fun ω ↦ ‖gradF 0 (ζy k ⟨0, hNy_pos k⟩ ω)‖ ^ 2 | 𝒢 k] ≤ᵐ[μ]
      fun _ ↦ ∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀)
    (hl_ce_y : ∀ k, μ[fun ω ↦ l (ζy k ⟨0, hNy_pos k⟩ ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ ∫ ξ, l ξ ^ 2 ∂μ₀)
    (hsum : Summable (fun k : ℕ ↦ s₀ * (k : ℝ) * √(Real.log (Real.log
      (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) / (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))))
    (hx_bdd : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖x k ω‖ ≤ R) :
    (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      (∃ C ≥ 0, ∀ k ≥ 1, f (x k ω) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
        (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
    (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
      Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
    (∀ᵐ ω ∂μ, BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖)) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)) ∧
    ∃ xLim : Ω → H, AEStronglyMeasurable xLim μ ∧ ∀ᵐ ω ∂μ, xLim ω ∈ argminSet f ∧
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k ω)) atTop (𝓝 (toWeakSpace ℝ H (xLim ω))) := by
  have hc := hpop.hasLipschitzGrad.continuous_grad
  exact stoch_iterate_convergence_const_step hpop hmin halg hα hs_const hη hβ
    hNx_pos hNxPrev_pos hNy_pos hN_ge
    (fun k ↦ condSqNorm_minibatch_gradF_le hpop h0 (ℱ.le k) (hNx_pos k)
      (halg.stronglyMeasurable_x k) hc (halg.memLp_mx k) (hGx k) (halg.mx_eq k) (hmp_x k)
      (hgx_lp k) (horth_x k) (hunb_x k) (hident_x k) (h0_ce_x k) (hl_ce_x k))
    (fun k ↦ condSqNorm_minibatch_gradF_le hpop h0 (ℱ.le k) (hNxPrev_pos k)
      ((halg.stronglyMeasurable_x (k - 1)).mono (ℱ.mono (Nat.sub_le k 1))) hc
      (halg.memLp_mxPrev k) (hGxPrev k) (halg.mxPrev_eq k) (hmp_xPrev k) (hgxPrev_lp k)
      (horth_xPrev k) (hunb_xPrev k) (hident_xPrev k) (h0_ce_xPrev k) (hl_ce_xPrev k))
    (fun k ↦ condSqNorm_minibatch_gradF_le hpop h0 (halg.mid_le_ambient k) (hNy_pos k)
      (halg.stronglyMeasurable_y k) hc (halg.memLp_my k) (hGy k) (halg.my_eq k) (hmp_y k)
      (hgy_lp k) (horth_y k) (hunb_y k) (hident_y k) (h0_ce_y k) (hl_ce_y k))
    hsum hx_bdd

end StochasticIterateConvergence

end Papers.arxiv_2509_19561

end
