module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Papers.arxiv_2503_09471.EvolutionBounds

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Wazewski Conditions for Coupled `2 × 2` Block Linear Systems

Formalizes the Wazewski positivity results for coupled `2 × 2` block linear differential systems
from Atamas, Dashkovskiy, and Slynko (`arXiv:2503.09471v1`, Section II, `main.tex` lines
195–211) on canonical product cones `K₁.prodLp K₂`:
* `isWazewskiSystem_blockOp_of_decoupled_and_offDiag`: Duhamel–Picard weighted-norm contraction
  proving cone invariance of `K₁.prodLp K₂` for general locally Bochner-integrable `2 × 2`
  block systems whose decoupled diagonal blocks preserve `K₁, K₂` and whose off-diagonal
  couplings map `K₂ → K₁` and `K₁ → K₂` almost everywhere on `[τ, ∞)`.
* `isWazewskiSystem_blockOp_ae_iff`: full necessity-and-sufficiency characterization of Wazewski
  systems for general locally Bochner-integrable `2 × 2` block systems via `ProperCone.proj`,
  absolute continuity of the squared cone distance, and the a.e. subtangential condition.
* `isWazewskiSystem_blockOp_iff`: pointwise specialization for continuous `2 × 2` block systems.

## Source correspondence

* `main.tex` lines 203–211 (`\eqref{3}`, `\eqref{wazewski-conditions}`):
  `isWazewskiSystem_blockOp_of_decoupled_and_offDiag`, `isWazewskiSystem_blockOp_ae_iff`,
  `isWazewskiSystem_blockOp_iff`.

## Formalization Notes

* In `main.tex` lines 146 and 204–208, `\eqref{wazewski-conditions}` is stated as a pointwise
  `∀ t ≥ τ` equivalence for general locally Bochner-integrable operators `A(t) ∈ L¹_loc([τ, ∞))`;
  since modifying `A(t)` on a Lebesgue-null set does not alter `evolutionOp A t s`, pointwise
  necessity can fail for `L¹_loc` coefficients (see `CounterexamplesExtended.lean`), and the exact
  `L¹_loc` equivalence holds `∀ᵐ t ∂volume.restrict (Ici τ)` (`isWazewskiSystem_blockOp_ae_iff`)
  with pointwise equivalence recovered under continuity (`isWazewskiSystem_blockOp_iff`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2503_09471

section BlockWazewski

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [CompleteSpace H₁] [CompleteSpace H₂]

private lemma integrableOn_clm_apply_continuousOn {G F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] {τ a b : ℝ} (ha : τ ≤ a)
    (hab : a ≤ b) {B : ℝ → G →L[ℝ] F} (hB : IsLocBochnerIntegrableFrom τ B)
    {u : ℝ → G} (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun q ↦ B q (u q)) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.norm
  have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
    (hB.aestronglyMeasurable ha hab) (hu.aestronglyMeasurable measurableSet_Icc)
  refine ((hB.integrableOn_norm ha hab).mul_const (max M 0)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hMq : ‖u q‖ ≤ max M 0 := by
    have h := hM q hq
    have h' : ‖u q‖ ≤ M := by simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
    exact h'.trans (le_max_left M 0)
  exact ((B q).le_opNorm (u q)).trans (mul_le_mul_of_nonneg_left hMq (norm_nonneg _))

private lemma integrableOn_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b) volume) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun q ↦ k q * u q) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.norm
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hMq : ‖u q‖ ≤ max M 0 := by
    have h := hM q hq
    have h' : ‖u q‖ ≤ M := by simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
    exact h'.trans (le_max_left M 0)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hMq (norm_nonneg _)

private lemma integral_mul_exp_two_mul {k : ℝ → ℝ} {s r t : ℝ} (hst : s ≤ t)
    (hk : IntegrableOn k (Icc s t) volume) (hr : r ∈ Icc s t) :
    (∫ q in s..r, k q * Real.exp (2 * ∫ τ in s..q, k τ)) =
      (Real.exp (2 * ∫ τ in s..r, k τ) - 1) / 2 := by
  have hk_iv : IntervalIntegrable k volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hk
  let K : ℝ → ℝ := fun p ↦ ∫ τ in s..p, k τ
  let Ψ : ℝ → ℝ := fun p ↦ Real.exp (2 * K p) / 2
  have hK_ac : AbsolutelyContinuousOnInterval K s t :=
    hk_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ s r :=
    ((hK_ac.const_mul 2).comp_of_contDiffAt (φ := fun p : ℝ ↦ Real.exp p / 2)
      fun _ _ ↦ (Real.contDiff_exp.div_const 2).contDiffAt).mono
      (by rw [uIcc_of_le hr.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hr.2)
  have hcongr : ∀ᵐ q, q ∈ uIoc s r → k q * Real.exp (2 * K q) = deriv Ψ q := by
    filter_upwards [hk_iv.ae_hasDerivAt_integral] with q hq hqr
    rw [uIoc_of_le hr.1] at hqr
    have hqm : q ∈ uIcc s t := by
      rw [uIcc_of_le hst]; exact ⟨hqr.1.le, hqr.2.trans hr.2⟩
    have hsm : s ∈ uIcc s t := left_mem_uIcc
    have hdK := hq hqm s hsm
    exact ((((hdK.const_mul 2).exp).div_const 2).congr_deriv (by ring)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]
  simp only [Ψ, K, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; ring

private lemma trajFrom_blockOp_duhamel {τ s t : ℝ} (hτs : τ ≤ s) (_ : s ≤ t)
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
    (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
    (x₀ : WithLp 2 (H₁ × H₂)) :
    let A := fun r ↦ blockOp (A₁₁ r) (A₁₂ r) (A₂₁ r) (A₂₂ r)
    let x := trajFrom A s x₀
    ∀ r ∈ Icc s t,
      (x r).fst = evolutionOp A₁₁ r s x₀.fst +
          ∫ q in s..r, evolutionOp A₁₁ r q (A₁₂ q (x q).snd) ∧
        (x r).snd = evolutionOp A₂₂ r s x₀.snd +
          ∫ q in s..r, evolutionOp A₂₂ r q (A₂₁ q (x q).fst) := by
  intro A x r hr
  have hA : IsLocBochnerIntegrableFrom τ A :=
    isLocBochnerIntegrableFrom_blockOp_iff.mpr ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  have hτr : τ ≤ r := hτs.trans hr.1
  have hx_sol := isCauchySolutionFrom_trajFrom hA hτs x₀
  have hx_cont : ContinuousOn x (Icc s r) :=
    hx_sol.continuousOn.mono fun _ hq ↦ hq.1
  have hx₁_cont : ContinuousOn (fun q ↦ (x q).fst) (Icc s r) :=
    (WithLp.continuous_fst (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hx_cont
  have hx₂_cont : ContinuousOn (fun q ↦ (x q).snd) (Icc s r) :=
    (WithLp.continuous_snd (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hx_cont
  have hAx_int : IntegrableOn (fun q ↦ A q (x q)) (Icc s r) volume :=
    integrableOn_clm_apply_continuousOn hτs hr.1 hA hx_cont
  have hx_ac_ae :
      AbsolutelyContinuousOnInterval x s r ∧
        ∀ᵐ q ∂volume.restrict (Icc s r), HasDerivAt x (A q (x q)) q :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hr.1 hAx_int).mpr fun q hq ↦ by
        have hq' : x q = x₀ + ∫ u in s..q, A u (x u) := hx_sol.2 q hq.1
        simpa [x, trajFrom_self] using hq'
  have hfst_ac : AbsolutelyContinuousOnInterval (fun q ↦ (x q).fst) s r :=
    (WithLp.fstL 2 ℝ H₁ H₂).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac_ae.1
  have hsnd_ac : AbsolutelyContinuousOnInterval (fun q ↦ (x q).snd) s r :=
    (WithLp.sndL 2 ℝ H₁ H₂).lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac_ae.1
  have ⟨hΩ₁_ac, hΩ₁_ae⟩ := evolutionOp_snd_ac_and_ae_hasDerivAt h₁₁ hτs hr.1 hτr
  have ⟨hΩ₂_ac, hΩ₂_ae⟩ := evolutionOp_snd_ac_and_ae_hasDerivAt h₂₂ hτs hr.1 hτr
  have hprod₁_ac : AbsolutelyContinuousOnInterval
      (fun q ↦ evolutionOp A₁₁ r q (x q).fst) s r := by
    have hΩ₁_cont : ContinuousOn (fun q ↦ evolutionOp A₁₁ r q) (Icc s r) :=
      (continuousOn_evolutionOp_snd h₁₁ hτr).mono fun _ hq ↦ hτs.trans hq.1
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩ₁_cont.norm
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₁_cont.norm
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    let C : ℝ := max M₁ 0 + max M₂ 0 + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁, hΩ₁_δ⟩ := (absolutelyContinuousOnInterval_iff _ s r).mp hΩ₁_ac
      (ε / (2 * C)) (by positivity)
    obtain ⟨δ₂, hδ₂, hfst_δ⟩ := (absolutelyContinuousOnInterval_iff _ s r).mp hfst_ac
      (ε / (2 * C)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun F hF hsum ↦ ?_⟩
    have hsum1 := hΩ₁_δ F hF (hsum.trans_le (min_le_left _ _))
    have hsum2 := hfst_δ F hF (hsum.trans_le (min_le_right _ _))
    have hle : ∑ k ∈ Finset.range F.1,
          dist (evolutionOp A₁₁ r (F.2 k).1 (x (F.2 k).1).fst)
            (evolutionOp A₁₁ r (F.2 k).2 (x (F.2 k).2).fst) ≤
        C * ∑ k ∈ Finset.range F.1,
              dist (evolutionOp A₁₁ r (F.2 k).1) (evolutionOp A₁₁ r (F.2 k).2) +
          C * ∑ k ∈ Finset.range F.1, dist (x (F.2 k).1).fst (x (F.2 k).2).fst := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1_mem : (F.2 k).1 ∈ Icc s r := by rw [← uIcc_of_le hr.1]; exact (hF.1 k hk).1
      have h2_mem : (F.2 k).2 ∈ Icc s r := by rw [← uIcc_of_le hr.1]; exact (hF.1 k hk).2
      have htri : evolutionOp A₁₁ r (F.2 k).1 (x (F.2 k).1).fst -
            evolutionOp A₁₁ r (F.2 k).2 (x (F.2 k).2).fst =
          (evolutionOp A₁₁ r (F.2 k).1 - evolutionOp A₁₁ r (F.2 k).2) (x (F.2 k).1).fst +
            evolutionOp A₁₁ r (F.2 k).2 ((x (F.2 k).1).fst - (x (F.2 k).2).fst) := by
        simp [map_sub]
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, htri]
      calc ‖(evolutionOp A₁₁ r (F.2 k).1 - evolutionOp A₁₁ r (F.2 k).2) (x (F.2 k).1).fst +
              evolutionOp A₁₁ r (F.2 k).2 ((x (F.2 k).1).fst - (x (F.2 k).2).fst)‖
        _ ≤ ‖(evolutionOp A₁₁ r (F.2 k).1 - evolutionOp A₁₁ r (F.2 k).2) (x (F.2 k).1).fst‖ +
              ‖evolutionOp A₁₁ r (F.2 k).2 ((x (F.2 k).1).fst - (x (F.2 k).2).fst)‖ :=
            norm_add_le _ _
        _ ≤ ‖evolutionOp A₁₁ r (F.2 k).1 - evolutionOp A₁₁ r (F.2 k).2‖ * ‖(x (F.2 k).1).fst‖ +
              ‖evolutionOp A₁₁ r (F.2 k).2‖ * ‖(x (F.2 k).1).fst - (x (F.2 k).2).fst‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ C * ‖evolutionOp A₁₁ r (F.2 k).1 - evolutionOp A₁₁ r (F.2 k).2‖ +
              C * ‖(x (F.2 k).1).fst - (x (F.2 k).2).fst‖ := by
            have hC1 : ‖(x (F.2 k).1).fst‖ ≤ C := by
              have h := hM₂ _ h1_mem
              have h' : ‖(x (F.2 k).1).fst‖ ≤ M₂ := by
                simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
              dsimp [C]; linarith [le_max_left M₂ 0, le_max_right M₁ 0]
            have hC2 : ‖evolutionOp A₁₁ r (F.2 k).2‖ ≤ C := by
              have h := hM₁ _ h2_mem
              have h' : ‖evolutionOp A₁₁ r (F.2 k).2‖ ≤ M₁ := by
                simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
              dsimp [C]; linarith [le_max_left M₁ 0, le_max_right M₂ 0]
            exact add_le_add
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _))
    have h1_lt : C * ∑ k ∈ Finset.range F.1,
        dist (evolutionOp A₁₁ r (F.2 k).1) (evolutionOp A₁₁ r (F.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum1 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    have h2_lt : C * ∑ k ∈ Finset.range F.1,
        dist (x (F.2 k).1).fst (x (F.2 k).2).fst < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum2 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    linarith
  have hprod₂_ac : AbsolutelyContinuousOnInterval
      (fun q ↦ evolutionOp A₂₂ r q (x q).snd) s r := by
    have hΩ₂_cont : ContinuousOn (fun q ↦ evolutionOp A₂₂ r q) (Icc s r) :=
      (continuousOn_evolutionOp_snd h₂₂ hτr).mono fun _ hq ↦ hτs.trans hq.1
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩ₂_cont.norm
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₂_cont.norm
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    let C : ℝ := max M₁ 0 + max M₂ 0 + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ₁, hδ₁, hΩ₂_δ⟩ := (absolutelyContinuousOnInterval_iff _ s r).mp hΩ₂_ac
      (ε / (2 * C)) (by positivity)
    obtain ⟨δ₂, hδ₂, hsnd_δ⟩ := (absolutelyContinuousOnInterval_iff _ s r).mp hsnd_ac
      (ε / (2 * C)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun F hF hsum ↦ ?_⟩
    have hsum1 := hΩ₂_δ F hF (hsum.trans_le (min_le_left _ _))
    have hsum2 := hsnd_δ F hF (hsum.trans_le (min_le_right _ _))
    have hle : ∑ k ∈ Finset.range F.1,
          dist (evolutionOp A₂₂ r (F.2 k).1 (x (F.2 k).1).snd)
            (evolutionOp A₂₂ r (F.2 k).2 (x (F.2 k).2).snd) ≤
        C * ∑ k ∈ Finset.range F.1,
              dist (evolutionOp A₂₂ r (F.2 k).1) (evolutionOp A₂₂ r (F.2 k).2) +
          C * ∑ k ∈ Finset.range F.1, dist (x (F.2 k).1).snd (x (F.2 k).2).snd := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have h1_mem : (F.2 k).1 ∈ Icc s r := by rw [← uIcc_of_le hr.1]; exact (hF.1 k hk).1
      have h2_mem : (F.2 k).2 ∈ Icc s r := by rw [← uIcc_of_le hr.1]; exact (hF.1 k hk).2
      have htri : evolutionOp A₂₂ r (F.2 k).1 (x (F.2 k).1).snd -
            evolutionOp A₂₂ r (F.2 k).2 (x (F.2 k).2).snd =
          (evolutionOp A₂₂ r (F.2 k).1 - evolutionOp A₂₂ r (F.2 k).2) (x (F.2 k).1).snd +
            evolutionOp A₂₂ r (F.2 k).2 ((x (F.2 k).1).snd - (x (F.2 k).2).snd) := by
        simp [map_sub]
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, htri]
      calc ‖(evolutionOp A₂₂ r (F.2 k).1 - evolutionOp A₂₂ r (F.2 k).2) (x (F.2 k).1).snd +
              evolutionOp A₂₂ r (F.2 k).2 ((x (F.2 k).1).snd - (x (F.2 k).2).snd)‖
        _ ≤ ‖(evolutionOp A₂₂ r (F.2 k).1 - evolutionOp A₂₂ r (F.2 k).2) (x (F.2 k).1).snd‖ +
              ‖evolutionOp A₂₂ r (F.2 k).2 ((x (F.2 k).1).snd - (x (F.2 k).2).snd)‖ :=
            norm_add_le _ _
        _ ≤ ‖evolutionOp A₂₂ r (F.2 k).1 - evolutionOp A₂₂ r (F.2 k).2‖ * ‖(x (F.2 k).1).snd‖ +
              ‖evolutionOp A₂₂ r (F.2 k).2‖ * ‖(x (F.2 k).1).snd - (x (F.2 k).2).snd‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ C * ‖evolutionOp A₂₂ r (F.2 k).1 - evolutionOp A₂₂ r (F.2 k).2‖ +
              C * ‖(x (F.2 k).1).snd - (x (F.2 k).2).snd‖ := by
            have hC1 : ‖(x (F.2 k).1).snd‖ ≤ C := by
              have h := hM₂ _ h1_mem
              have h' : ‖(x (F.2 k).1).snd‖ ≤ M₂ := by
                simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
              dsimp [C]; linarith [le_max_left M₂ 0, le_max_right M₁ 0]
            have hC2 : ‖evolutionOp A₂₂ r (F.2 k).2‖ ≤ C := by
              have h := hM₁ _ h2_mem
              have h' : ‖evolutionOp A₂₂ r (F.2 k).2‖ ≤ M₁ := by
                simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
              dsimp [C]; linarith [le_max_left M₁ 0, le_max_right M₂ 0]
            exact add_le_add
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _))
    have h1_lt : C * ∑ k ∈ Finset.range F.1,
        dist (evolutionOp A₂₂ r (F.2 k).1) (evolutionOp A₂₂ r (F.2 k).2) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum1 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    have h2_lt : C * ∑ k ∈ Finset.range F.1,
        dist (x (F.2 k).1).snd (x (F.2 k).2).snd < ε / 2 := by
      have := mul_lt_mul_of_pos_left hsum2 hC_pos
      rwa [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    linarith
  have hfst_ae : ∀ᵐ q ∂volume.restrict (Icc s r),
      HasDerivAt (fun τ ↦ (x τ).fst) (A₁₁ q (x q).fst + A₁₂ q (x q).snd) q := by
    filter_upwards [hx_ac_ae.2] with q hq
    exact ((WithLp.fstL 2 ℝ H₁ H₂).hasFDerivAt.comp_hasDerivAt q hq).congr_deriv (by
      simp [A, blockOp_apply])
  have hsnd_ae : ∀ᵐ q ∂volume.restrict (Icc s r),
      HasDerivAt (fun τ ↦ (x τ).snd) (A₂₁ q (x q).fst + A₂₂ q (x q).snd) q := by
    filter_upwards [hx_ac_ae.2] with q hq
    exact ((WithLp.sndL 2 ℝ H₁ H₂).hasFDerivAt.comp_hasDerivAt q hq).congr_deriv (by
      simp [A, blockOp_apply])
  constructor
  · have hae1 : ∀ᵐ q, q ∈ uIoc s r →
        HasDerivAt (fun τ ↦ evolutionOp A₁₁ r τ (x τ).fst)
          (evolutionOp A₁₁ r q (A₁₂ q (x q).snd)) q := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΩ₁_ae,
        (ae_restrict_iff' measurableSet_Icc).mp hfst_ae] with q hΩq hxq hq
      rw [uIoc_of_le hr.1] at hq
      have hq' := Ioc_subset_Icc_self hq
      refine ((hΩq hq').clm_apply (hxq hq')).congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply, map_add]
    have hftc1 :
        ∫ q in s..r, evolutionOp A₁₁ r q (A₁₂ q (x q).snd) =
          evolutionOp A₁₁ r r (x r).fst - evolutionOp A₁₁ r s (x s).fst := by
      refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
      have hInt_iv : IntervalIntegrable
          (fun q ↦ evolutionOp A₁₁ r q (A₁₂ q (x q).snd)) volume s r := by
        have hg₂ := integrableOn_clm_apply_continuousOn hτs hr.1 h₁₂ hx₂_cont
        have hΩ₁_cont : ContinuousOn (fun q ↦ evolutionOp A₁₁ r q) (Icc s r) :=
          (continuousOn_evolutionOp_snd h₁₁ hτr).mono fun _ hq ↦ hτs.trans hq.1
        obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩ₁_cont.norm
        have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
          (hΩ₁_cont.aestronglyMeasurable measurableSet_Icc) hg₂.aestronglyMeasurable
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hg₂.norm.const_mul (max M₁ 0)).mono' hm ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
        have hMq : ‖evolutionOp A₁₁ r q‖ ≤ max M₁ 0 := by
          have h := hM₁ q hq
          have h' : ‖evolutionOp A₁₁ r q‖ ≤ M₁ := by
            simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
          exact h'.trans (le_max_left M₁ 0)
        exact ((evolutionOp A₁₁ r q).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hMq (norm_nonneg _))
      rw [← g.intervalIntegral_comp_comm hInt_iv, map_sub]
      have hg_ac : AbsolutelyContinuousOnInterval
          (fun q ↦ g (evolutionOp A₁₁ r q (x q).fst)) s r :=
        g.lipschitzWith.comp_absolutelyContinuousOnInterval hprod₁_ac
      have hg_deriv : ∀ᵐ q, q ∈ uIoc s r →
          g (evolutionOp A₁₁ r q (A₁₂ q (x q).snd)) =
            deriv (fun τ ↦ g (evolutionOp A₁₁ r τ (x τ).fst)) q := by
        filter_upwards [hae1] with q hq hqm
        exact (g.hasFDerivAt.comp_hasDerivAt q (hq hqm)).deriv.symm
      rw [intervalIntegral.integral_congr_ae hg_deriv, hg_ac.integral_deriv_eq_sub]
    simp only [evolutionOp_self, one_apply_eq_self] at hftc1
    rw [show (x s).fst = x₀.fst by simp [x]] at hftc1
    exact eq_add_of_sub_eq' hftc1.symm
  · have hae2 : ∀ᵐ q, q ∈ uIoc s r →
        HasDerivAt (fun τ ↦ evolutionOp A₂₂ r τ (x τ).snd)
          (evolutionOp A₂₂ r q (A₂₁ q (x q).fst)) q := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΩ₂_ae,
        (ae_restrict_iff' measurableSet_Icc).mp hsnd_ae] with q hΩq hxq hq
      rw [uIoc_of_le hr.1] at hq
      have hq' := Ioc_subset_Icc_self hq
      refine ((hΩq hq').clm_apply (hxq hq')).congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply, map_add]
    have hftc2 :
        ∫ q in s..r, evolutionOp A₂₂ r q (A₂₁ q (x q).fst) =
          evolutionOp A₂₂ r r (x r).snd - evolutionOp A₂₂ r s (x s).snd := by
      refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
      have hInt_iv : IntervalIntegrable
          (fun q ↦ evolutionOp A₂₂ r q (A₂₁ q (x q).fst)) volume s r := by
        have hg₁ := integrableOn_clm_apply_continuousOn hτs hr.1 h₂₁ hx₁_cont
        have hΩ₂_cont : ContinuousOn (fun q ↦ evolutionOp A₂₂ r q) (Icc s r) :=
          (continuousOn_evolutionOp_snd h₂₂ hτr).mono fun _ hq ↦ hτs.trans hq.1
        obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩ₂_cont.norm
        have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
          (hΩ₂_cont.aestronglyMeasurable measurableSet_Icc) hg₁.aestronglyMeasurable
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hg₁.norm.const_mul (max M₂ 0)).mono' hm ?_)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
        have hMq : ‖evolutionOp A₂₂ r q‖ ≤ max M₂ 0 := by
          have h := hM₂ q hq
          have h' : ‖evolutionOp A₂₂ r q‖ ≤ M₂ := by
            simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
          exact h'.trans (le_max_left M₂ 0)
        exact ((evolutionOp A₂₂ r q).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hMq (norm_nonneg _))
      rw [← g.intervalIntegral_comp_comm hInt_iv, map_sub]
      have hg_ac : AbsolutelyContinuousOnInterval
          (fun q ↦ g (evolutionOp A₂₂ r q (x q).snd)) s r :=
        g.lipschitzWith.comp_absolutelyContinuousOnInterval hprod₂_ac
      have hg_deriv : ∀ᵐ q, q ∈ uIoc s r →
          g (evolutionOp A₂₂ r q (A₂₁ q (x q).fst)) =
            deriv (fun τ ↦ g (evolutionOp A₂₂ r τ (x τ).snd)) q := by
        filter_upwards [hae2] with q hq hqm
        exact (g.hasFDerivAt.comp_hasDerivAt q (hq hqm)).deriv.symm
      rw [intervalIntegral.integral_congr_ae hg_deriv, hg_ac.integral_deriv_eq_sub]
    simp only [evolutionOp_self, one_apply_eq_self] at hftc2
    rw [show (x s).snd = x₀.snd by simp [x]] at hftc2
    exact eq_add_of_sub_eq' hftc2.symm

/-- **Sufficiency for `2 × 2` Wazewski block systems (locally Bochner integrable coefficients)**:
if the decoupled subsystems `A₁₁, A₂₂` preserve `K₁, K₂` and the off-diagonal couplings `A₁₂, A₂₁`
map `K₂ → K₁` and `K₁ → K₂` a.e. on `[τ, ∞)`, then the coupled block system is Wazewski with
respect to `K₁.prodLp K₂`. -/
theorem isWazewskiSystem_blockOp_of_decoupled_and_offDiag {τ : ℝ}
    {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
    (hK₁ : IsGeneratingProperCone K₁) (hK₁sa : K₁.IsSelfDual)
    (hK₂ : IsGeneratingProperCone K₂) (hK₂sa : K₂.IsSelfDual)
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
    (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂)
    (hW₁ : ∀ t s : ℝ, τ ≤ s → s ≤ t → IsConePositiveOp K₁ K₁ (evolutionOp A₁₁ t s))
    (hW₂ : ∀ t s : ℝ, τ ≤ s → s ≤ t → IsConePositiveOp K₂ K₂ (evolutionOp A₂₂ t s))
    (hpos₁₂ : ∀ᵐ t ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ t))
    (hpos₂₁ : ∀ᵐ t ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ t)) :
    IsWazewskiSystem τ (fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) (K₁.prodLp K₂) := by
  refine ⟨isLocBochnerIntegrableFrom_blockOp_iff.mpr ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩,
    hK₁.prodLp hK₂, (ProperCone.isSelfDual_prodLp_iff).mpr ⟨hK₁sa, hK₂sa⟩, ?_⟩
  intro t s hτs hst x₀ hx₀
  let A := fun r ↦ blockOp (A₁₁ r) (A₁₂ r) (A₂₁ r) (A₂₂ r)
  let X := C(Icc s t, WithLp 2 (H₁ × H₂))
  let hΩ₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ evolutionOp A₁₁ p.1 p.2)
      (Icc s t ×ˢ Icc s t) :=
    (continuousOn_evolutionOp h₁₁).mono
      (Set.prod_mono (fun _ hx ↦ hτs.trans hx.1) (fun _ hx ↦ hτs.trans hx.1))
  let hΩ₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ evolutionOp A₂₂ p.1 p.2)
      (Icc s t ×ˢ Icc s t) :=
    (continuousOn_evolutionOp h₂₂).mono
      (Set.prod_mono (fun _ hx ↦ hτs.trans hx.1) (fun _ hx ↦ hτs.trans hx.1))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΩ₁_cont.norm
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΩ₂_cont.norm
  let M : ℝ := max (max M₁ 0) (max M₂ 0) + 1
  have hM_pos : 0 < M := by positivity
  let k : ℝ → ℝ := fun q ↦ 2 * M * (‖A₁₂ q‖ + ‖A₂₁ q‖)
  have hk_int : IntegrableOn k (Icc s t) volume :=
    ((h₁₂.integrableOn_norm hτs hst).add (h₂₁.integrableOn_norm hτs hst)).const_mul (2 * M)
  let K : ℝ → ℝ := fun r ↦ ∫ q in s..r, k q
  have hK_cont : ContinuousOn K (Icc s t) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hst ▸ hk_int)
    rwa [uIcc_of_le hst] at h
  let duhamelFun (u : X) (r : ℝ) : WithLp 2 (H₁ × H₂) :=
    WithLp.toLp 2
      (evolutionOp A₁₁ r s x₀.fst +
        ∫ q in s..r, evolutionOp A₁₁ r q (A₁₂ q (IccExtend hst u q).snd),
       evolutionOp A₂₂ r s x₀.snd +
        ∫ q in s..r, evolutionOp A₂₂ r q (A₂₁ q (IccExtend hst u q).fst))
  have hduhamel_cont (u : X) : Continuous (fun r : Icc s t ↦ duhamelFun u r) := by
    have hu_ext : ContinuousOn (fun q ↦ IccExtend hst u q) (Icc s t) :=
      u.continuous.Icc_extend'.continuousOn
    have hu₁_cont : ContinuousOn (fun q ↦ (IccExtend hst u q).fst) (Icc s t) :=
      (WithLp.continuous_fst (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hu_ext
    have hu₂_cont : ContinuousOn (fun q ↦ (IccExtend hst u q).snd) (Icc s t) :=
      (WithLp.continuous_snd (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hu_ext
    have hg₁_int : IntegrableOn (fun q ↦ A₁₂ q (IccExtend hst u q).snd) (Icc s t) volume :=
      integrableOn_clm_apply_continuousOn hτs hst h₁₂ hu₂_cont
    have hg₂_int : IntegrableOn (fun q ↦ A₂₁ q (IccExtend hst u q).fst) (Icc s t) volume :=
      integrableOn_clm_apply_continuousOn hτs hst h₂₁ hu₁_cont
    have hΩ₁_fst_cont : ContinuousOn (fun r ↦ evolutionOp A₁₁ r τ) (Icc s t) :=
      (continuousOn_evolutionOp_fst h₁₁ le_rfl).mono fun _ hr ↦ hτs.trans hr.1
    have hΩ₂_fst_cont : ContinuousOn (fun r ↦ evolutionOp A₂₂ r τ) (Icc s t) :=
      (continuousOn_evolutionOp_fst h₂₂ le_rfl).mono fun _ hr ↦ hτs.trans hr.1
    have hτg₁_int : IntegrableOn (fun q ↦ evolutionOp A₁₁ τ q (A₁₂ q (IccExtend hst u q).snd))
        (Icc s t) volume := by
      have hΩτ : ContinuousOn (fun q ↦ evolutionOp A₁₁ τ q) (Icc s t) :=
        (continuousOn_evolutionOp_snd h₁₁ le_rfl).mono fun _ hr ↦ hτs.trans hr.1
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩτ.norm
      have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        (hΩτ.aestronglyMeasurable measurableSet_Icc) hg₁_int.aestronglyMeasurable
      refine (hg₁_int.norm.const_mul (max C₁ 0)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have hC1q : ‖evolutionOp A₁₁ τ q‖ ≤ max C₁ 0 := by
        have h := hC₁ q hq
        have h' : ‖evolutionOp A₁₁ τ q‖ ≤ C₁ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        exact h'.trans (le_max_left C₁ 0)
      exact ((evolutionOp A₁₁ τ q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hC1q (norm_nonneg _))
    have hτg₂_int : IntegrableOn (fun q ↦ evolutionOp A₂₂ τ q (A₂₁ q (IccExtend hst u q).fst))
        (Icc s t) volume := by
      have hΩτ : ContinuousOn (fun q ↦ evolutionOp A₂₂ τ q) (Icc s t) :=
        (continuousOn_evolutionOp_snd h₂₂ le_rfl).mono fun _ hr ↦ hτs.trans hr.1
      obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hΩτ.norm
      have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        (hΩτ.aestronglyMeasurable measurableSet_Icc) hg₂_int.aestronglyMeasurable
      refine (hg₂_int.norm.const_mul (max C₂ 0)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have hC2q : ‖evolutionOp A₂₂ τ q‖ ≤ max C₂ 0 := by
        have h := hC₂ q hq
        have h' : ‖evolutionOp A₂₂ τ q‖ ≤ C₂ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        exact h'.trans (le_max_left C₂ 0)
      exact ((evolutionOp A₂₂ τ q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hC2q (norm_nonneg _))
    have hprim₁ : ContinuousOn
        (fun r ↦ ∫ q in s..r, evolutionOp A₁₁ τ q (A₁₂ q (IccExtend hst u q).snd)) (Icc s t) := by
      have hτg₁_u : IntegrableOn
          (fun q ↦ evolutionOp A₁₁ τ q (A₁₂ q (IccExtend hst u q).snd)) (uIcc s t) volume := by
        simpa only [uIcc_of_le hst] using hτg₁_int
      have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) hτg₁_u
      rwa [uIcc_of_le hst] at hp
    have hprim₂ : ContinuousOn
        (fun r ↦ ∫ q in s..r, evolutionOp A₂₂ τ q (A₂₁ q (IccExtend hst u q).fst)) (Icc s t) := by
      have hτg₂_u : IntegrableOn
          (fun q ↦ evolutionOp A₂₂ τ q (A₂₁ q (IccExtend hst u q).fst)) (uIcc s t) volume := by
        simpa only [uIcc_of_le hst] using hτg₂_int
      have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) hτg₂_u
      rwa [uIcc_of_le hst] at hp
    have heq₁ : EqOn (fun r ↦ (duhamelFun u r).fst)
        (fun r ↦ evolutionOp A₁₁ r s x₀.fst +
          evolutionOp A₁₁ r τ (∫ q in s..r, evolutionOp A₁₁ τ q (A₁₂ q (IccExtend hst u q).snd)))
        (Icc s t) := by
      intro r hr
      dsimp only [duhamelFun, WithLp.toLp_fst]
      congr 1
      have hiv : IntervalIntegrable
          (fun q ↦ evolutionOp A₁₁ τ q (A₁₂ q (IccExtend hst u q).snd)) volume s r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hτg₁_int.mono_set (Icc_subset_Icc_right hr.2))
      rw [← (evolutionOp A₁₁ r τ).intervalIntegral_comp_comm hiv]
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hr.1] at hq
      have hcomp := evolutionOp_comp h₁₁ (hτs.trans hr.1) le_rfl (hτs.trans hq.1)
      exact congrArg (fun L : H₁ →L[ℝ] H₁ ↦ L (A₁₂ q (IccExtend hst u q).snd)) hcomp.symm
    have heq₂ : EqOn (fun r ↦ (duhamelFun u r).snd)
        (fun r ↦ evolutionOp A₂₂ r s x₀.snd +
          evolutionOp A₂₂ r τ (∫ q in s..r, evolutionOp A₂₂ τ q (A₂₁ q (IccExtend hst u q).fst)))
        (Icc s t) := by
      intro r hr
      dsimp only [duhamelFun, WithLp.toLp_snd]
      congr 1
      have hiv : IntervalIntegrable
          (fun q ↦ evolutionOp A₂₂ τ q (A₂₁ q (IccExtend hst u q).fst)) volume s r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hτg₂_int.mono_set (Icc_subset_Icc_right hr.2))
      rw [← (evolutionOp A₂₂ r τ).intervalIntegral_comp_comm hiv]
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hr.1] at hq
      have hcomp := evolutionOp_comp h₂₂ (hτs.trans hr.1) le_rfl (hτs.trans hq.1)
      exact congrArg (fun L : H₂ →L[ℝ] H₂ ↦ L (A₂₁ q (IccExtend hst u q).fst)) hcomp.symm
    have hc₁ : ContinuousOn (fun r ↦ (duhamelFun u r).fst) (Icc s t) := by
      refine ContinuousOn.congr ?_ heq₁
      refine ((ContinuousLinearMap.apply ℝ H₁ x₀.fst).continuous.comp_continuousOn
        ((continuousOn_evolutionOp_fst h₁₁ hτs).mono
          ((Icc_subset_Ici_iff hst).mpr hτs))).add ?_
      exact hΩ₁_fst_cont.clm_apply hprim₁
    have hc₂ : ContinuousOn (fun r ↦ (duhamelFun u r).snd) (Icc s t) := by
      refine ContinuousOn.congr ?_ heq₂
      refine ((ContinuousLinearMap.apply ℝ H₂ x₀.snd).continuous.comp_continuousOn
        ((continuousOn_evolutionOp_fst h₂₂ hτs).mono
          ((Icc_subset_Ici_iff hst).mpr hτs))).add ?_
      exact hΩ₂_fst_cont.clm_apply hprim₂
    exact (WithLp.prod_continuous_toLp 2 H₁ H₂).comp
      ((hc₁.comp_continuous continuous_subtype_val fun r ↦ r.2).prodMk
        (hc₂.comp_continuous continuous_subtype_val fun r ↦ r.2))
  let T : X → X := fun u ↦ ⟨fun r ↦ duhamelFun u r, hduhamel_cont u⟩
  let bScale (c : ℝ) (u : X) : X :=
    ⟨fun r ↦ Real.exp (c * K r) • u r,
      (Real.continuous_exp.comp
        (continuous_const.mul (hK_cont.comp_continuous continuous_subtype_val Subtype.prop))).smul
        u.continuous⟩
  have hbScale_cancel (c : ℝ) (u : X) : bScale c (bScale (-c) u) = u := by
    ext r
    change Real.exp (c * K r.1) • (Real.exp (-c * K r.1) • u r) = u r
    rw [smul_smul, ← Real.exp_add, show c * K r.1 + -c * K r.1 = 0 by ring, Real.exp_zero,
      one_smul]
  let S : X → X := fun w ↦ bScale (-2) (T (bScale 2 w))
  have hS_contr : ContractingWith (1 / 2 : ℝ≥0) S := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ContinuousMap.dist_le (by positivity)]
    intro r
    let u₁ := bScale 2 w₁
    let u₂ := bScale 2 w₂
    have hu_diff (q : ℝ) (hq : q ∈ Icc s r.1) :
        ‖IccExtend hst u₁ q - IccExtend hst u₂ q‖ ≤ Real.exp (2 * K q) * dist w₁ w₂ := by
      have hqb : q ∈ Icc s t := ⟨hq.1, hq.2.trans r.2.2⟩
      rw [IccExtend_of_mem hst u₁ hqb, IccExtend_of_mem hst u₂ hqb]
      change ‖Real.exp (2 * K q) • w₁ ⟨q, hqb⟩ - Real.exp (2 * K q) • w₂ ⟨q, hqb⟩‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) ⟨q, hqb⟩) (Real.exp_nonneg _)
    have h₁_int (u : X) :
        IntegrableOn (fun q ↦ evolutionOp A₁₁ r.1 q (A₁₂ q (IccExtend hst u q).snd))
          (Icc s r.1) volume := by
      have hu_ext : ContinuousOn (fun q ↦ IccExtend hst u q) (Icc s r.1) :=
        (u.continuous.Icc_extend' (h := hst)).continuousOn
      have hg := integrableOn_clm_apply_continuousOn hτs r.2.1 h₁₂
        ((WithLp.continuous_snd (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hu_ext)
      have hΩ : ContinuousOn (fun q ↦ evolutionOp A₁₁ r.1 q) (Icc s r.1) :=
        hΩ₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦
          ⟨⟨r.2.1, r.2.2⟩, ⟨hq.1, hq.2.trans r.2.2⟩⟩
      have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        (hΩ.aestronglyMeasurable measurableSet_Icc) hg.aestronglyMeasurable
      refine (hg.norm.const_mul M).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have hMq : ‖evolutionOp A₁₁ r.1 q‖ ≤ M := by
        have h := hM₁ (r.1, q) ⟨⟨r.2.1, r.2.2⟩, ⟨hq.1, hq.2.trans r.2.2⟩⟩
        have h' : ‖evolutionOp A₁₁ r.1 q‖ ≤ M₁ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        dsimp [M]; linarith [le_max_left M₁ 0, le_max_left (max M₁ 0) (max M₂ 0)]
      exact ((evolutionOp A₁₁ r.1 q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hMq (norm_nonneg _))
    have h₂_int (u : X) :
        IntegrableOn (fun q ↦ evolutionOp A₂₂ r.1 q (A₂₁ q (IccExtend hst u q).fst))
          (Icc s r.1) volume := by
      have hu_ext : ContinuousOn (fun q ↦ IccExtend hst u q) (Icc s r.1) :=
        (u.continuous.Icc_extend' (h := hst)).continuousOn
      have hg := integrableOn_clm_apply_continuousOn hτs r.2.1 h₂₁
        ((WithLp.continuous_fst (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hu_ext)
      have hΩ : ContinuousOn (fun q ↦ evolutionOp A₂₂ r.1 q) (Icc s r.1) :=
        hΩ₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦
          ⟨⟨r.2.1, r.2.2⟩, ⟨hq.1, hq.2.trans r.2.2⟩⟩
      have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        (hΩ.aestronglyMeasurable measurableSet_Icc) hg.aestronglyMeasurable
      refine (hg.norm.const_mul M).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have hMq : ‖evolutionOp A₂₂ r.1 q‖ ≤ M := by
        have h := hM₂ (r.1, q) ⟨⟨r.2.1, r.2.2⟩, ⟨hq.1, hq.2.trans r.2.2⟩⟩
        have h' : ‖evolutionOp A₂₂ r.1 q‖ ≤ M₂ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        dsimp [M]; linarith [le_max_left M₂ 0, le_max_right (max M₁ 0) (max M₂ 0)]
      exact ((evolutionOp A₂₂ r.1 q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hMq (norm_nonneg _))
    have h₁_iv (u : X) := (intervalIntegrable_iff_integrableOn_Icc_of_le r.2.1).mpr (h₁_int u)
    have h₂_iv (u : X) := (intervalIntegrable_iff_integrableOn_Icc_of_le r.2.1).mpr (h₂_int u)
    have hdom1_on :
        IntegrableOn (fun q ↦ M * ‖A₁₂ q‖ * Real.exp (2 * K q) * dist w₁ w₂)
          (Icc s r.1) volume := by
      have hexp_cont : ContinuousOn (fun q ↦ Real.exp (2 * K q)) (Icc s r.1) :=
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hK_cont)).mono
          (Icc_subset_Icc_right r.2.2)
      have hbase := integrableOn_mul_continuousOn ((h₁₂.integrableOn_norm hτs r.2.1).const_mul M)
        hexp_cont
      exact hbase.mul_const (dist w₁ w₂)
    have hdom2_on :
        IntegrableOn (fun q ↦ M * ‖A₂₁ q‖ * Real.exp (2 * K q) * dist w₁ w₂)
          (Icc s r.1) volume := by
      have hexp_cont : ContinuousOn (fun q ↦ Real.exp (2 * K q)) (Icc s r.1) :=
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hK_cont)).mono
          (Icc_subset_Icc_right r.2.2)
      have hbase := integrableOn_mul_continuousOn ((h₂₁.integrableOn_norm hτs r.2.1).const_mul M)
        hexp_cont
      exact hbase.mul_const (dist w₁ w₂)
    have hdom1 : IntervalIntegrable
        (fun q ↦ M * ‖A₁₂ q‖ * Real.exp (2 * K q) * dist w₁ w₂) volume s r.1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le r.2.1).mpr hdom1_on
    have hdom2 : IntervalIntegrable
        (fun q ↦ M * ‖A₂₁ q‖ * Real.exp (2 * K q) * dist w₁ w₂) volume s r.1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le r.2.1).mpr hdom2_on
    have hd₁ : ‖(T u₁ r).fst - (T u₂ r).fst‖ ≤
        ∫ q in s..r.1, M * ‖A₁₂ q‖ * Real.exp (2 * K q) * dist w₁ w₂ := by
      change ‖(evolutionOp A₁₁ r.1 s x₀.fst +
            ∫ q in s..r.1, evolutionOp A₁₁ r.1 q (A₁₂ q (IccExtend hst u₁ q).snd)) -
          (evolutionOp A₁₁ r.1 s x₀.fst +
            ∫ q in s..r.1, evolutionOp A₁₁ r.1 q (A₁₂ q (IccExtend hst u₂ q).snd))‖ ≤ _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (h₁_iv u₁) (h₁_iv u₂)]
      refine intervalIntegral.norm_integral_le_of_norm_le r.2.1 ?_ hdom1
      filter_upwards with q hq
      have hqm : q ∈ Icc s r.1 := Ioc_subset_Icc_self hq
      have hMq : ‖evolutionOp A₁₁ r.1 q‖ ≤ M := by
        have h := hM₁ (r.1, q) ⟨⟨r.2.1, r.2.2⟩, ⟨hqm.1, hqm.2.trans r.2.2⟩⟩
        have h' : ‖evolutionOp A₁₁ r.1 q‖ ≤ M₁ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        dsimp [M]; linarith [le_max_left M₁ 0, le_max_left (max M₁ 0) (max M₂ 0)]
      rw [← map_sub, ← map_sub]
      calc ‖evolutionOp A₁₁ r.1 q (A₁₂ q ((IccExtend hst u₁ q).snd - (IccExtend hst u₂ q).snd))‖
        _ ≤ ‖evolutionOp A₁₁ r.1 q‖ *
              ‖A₁₂ q ((IccExtend hst u₁ q).snd - (IccExtend hst u₂ q).snd)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (‖A₁₂ q‖ * ‖(IccExtend hst u₁ q - IccExtend hst u₂ q).snd‖) := by
            gcongr; exact (A₁₂ q).le_opNorm _
        _ ≤ M * (‖A₁₂ q‖ * (Real.exp (2 * K q) * dist w₁ w₂)) := by
            gcongr
            exact (WithLp.norm_snd_le (p := 2) (α := H₁)
              (IccExtend hst u₁ q - IccExtend hst u₂ q)).trans (hu_diff q hqm)
        _ = M * ‖A₁₂ q‖ * Real.exp (2 * K q) * dist w₁ w₂ := by ring
    have hd₂ : ‖(T u₁ r).snd - (T u₂ r).snd‖ ≤
        ∫ q in s..r.1, M * ‖A₂₁ q‖ * Real.exp (2 * K q) * dist w₁ w₂ := by
      change ‖(evolutionOp A₂₂ r.1 s x₀.snd +
            ∫ q in s..r.1, evolutionOp A₂₂ r.1 q (A₂₁ q (IccExtend hst u₁ q).fst)) -
          (evolutionOp A₂₂ r.1 s x₀.snd +
            ∫ q in s..r.1, evolutionOp A₂₂ r.1 q (A₂₁ q (IccExtend hst u₂ q).fst))‖ ≤ _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (h₂_iv u₁) (h₂_iv u₂)]
      refine intervalIntegral.norm_integral_le_of_norm_le r.2.1 ?_ hdom2
      filter_upwards with q hq
      have hqm : q ∈ Icc s r.1 := Ioc_subset_Icc_self hq
      have hMq : ‖evolutionOp A₂₂ r.1 q‖ ≤ M := by
        have h := hM₂ (r.1, q) ⟨⟨r.2.1, r.2.2⟩, ⟨hqm.1, hqm.2.trans r.2.2⟩⟩
        have h' : ‖evolutionOp A₂₂ r.1 q‖ ≤ M₂ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        dsimp [M]; linarith [le_max_left M₂ 0, le_max_right (max M₁ 0) (max M₂ 0)]
      rw [← map_sub, ← map_sub]
      calc ‖evolutionOp A₂₂ r.1 q (A₂₁ q ((IccExtend hst u₁ q).fst - (IccExtend hst u₂ q).fst))‖
        _ ≤ ‖evolutionOp A₂₂ r.1 q‖ *
              ‖A₂₁ q ((IccExtend hst u₁ q).fst - (IccExtend hst u₂ q).fst)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (‖A₂₁ q‖ * ‖(IccExtend hst u₁ q - IccExtend hst u₂ q).fst‖) := by
            gcongr; exact (A₂₁ q).le_opNorm _
        _ ≤ M * (‖A₂₁ q‖ * (Real.exp (2 * K q) * dist w₁ w₂)) := by
            gcongr
            exact (WithLp.norm_fst_le (p := 2) (α := H₁)
              (IccExtend hst u₁ q - IccExtend hst u₂ q)).trans (hu_diff q hqm)
        _ = M * ‖A₂₁ q‖ * Real.exp (2 * K q) * dist w₁ w₂ := by ring
    have hnorm_T : ‖T u₁ r - T u₂ r‖ ≤ (Real.exp (2 * K r.1) / 2) * dist w₁ w₂ := by
      have hk_exp_iv : IntervalIntegrable (fun q ↦ k q * Real.exp (2 * K q)) volume s r.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le r.2.1).mpr
          (integrableOn_mul_continuousOn (hk_int.mono_set (Icc_subset_Icc_right r.2.2))
            ((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul hK_cont)).mono (Icc_subset_Icc_right r.2.2)))
      have hsum_int :
          (∫ q in s..r.1, M * ‖A₁₂ q‖ * Real.exp (2 * K q) * dist w₁ w₂) +
            (∫ q in s..r.1, M * ‖A₂₁ q‖ * Real.exp (2 * K q) * dist w₁ w₂) ≤
          (∫ q in s..r.1, k q * Real.exp (2 * K q)) * dist w₁ w₂ := by
        rw [← intervalIntegral.integral_add hdom1 hdom2, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on r.2.1 (hdom1.add hdom2)
          (hk_exp_iv.mul_const _) fun q _ ↦ ?_
        dsimp [k]
        have h12_nn : 0 ≤ ‖A₁₂ q‖ := norm_nonneg _
        have h21_nn : 0 ≤ ‖A₂₁ q‖ := norm_nonneg _
        have hexp_nn : 0 ≤ Real.exp (2 * K q) := Real.exp_nonneg _
        have hdist_nn : 0 ≤ dist w₁ w₂ := dist_nonneg
        have hmul : M * ‖A₁₂ q‖ + M * ‖A₂₁ q‖ ≤ 2 * M * (‖A₁₂ q‖ + ‖A₂₁ q‖) := by nlinarith
        have hmul2 : (M * ‖A₁₂ q‖ + M * ‖A₂₁ q‖) * (Real.exp (2 * K q) * dist w₁ w₂) ≤
            (2 * M * (‖A₁₂ q‖ + ‖A₂₁ q‖)) * (Real.exp (2 * K q) * dist w₁ w₂) :=
          mul_le_mul_of_nonneg_right hmul (mul_nonneg hexp_nn hdist_nn)
        linarith
      have hT_le : ‖T u₁ r - T u₂ r‖ ≤
          ‖(T u₁ r).fst - (T u₂ r).fst‖ + ‖(T u₁ r).snd - (T u₂ r).snd‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hfst : ‖(T u₁ r - T u₂ r).fst‖ = ‖(T u₁ r).fst - (T u₂ r).fst‖ := rfl
        have hsnd : ‖(T u₁ r - T u₂ r).snd‖ = ‖(T u₁ r).snd - (T u₂ r).snd‖ := rfl
        rw [hfst, hsnd]
        have hnn1 : 0 ≤ ‖(T u₁ r).fst - (T u₂ r).fst‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖(T u₁ r).snd - (T u₂ r).snd‖ := norm_nonneg _
        nlinarith [mul_nonneg hnn1 hnn2]
      calc ‖T u₁ r - T u₂ r‖
        _ ≤ ‖(T u₁ r).fst - (T u₂ r).fst‖ + ‖(T u₁ r).snd - (T u₂ r).snd‖ := hT_le
        _ ≤ (∫ q in s..r.1, k q * Real.exp (2 * K q)) * dist w₁ w₂ := by linarith
        _ = ((Real.exp (2 * K r.1) - 1) / 2) * dist w₁ w₂ := by
            rw [integral_mul_exp_two_mul hst hk_int r.2]
        _ ≤ (Real.exp (2 * K r.1) / 2) * dist w₁ w₂ :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    rw [dist_eq_norm]
    change ‖Real.exp (-2 * K r.1) • T u₁ r - Real.exp (-2 * K r.1) • T u₂ r‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-2 * K r.1) * ‖T u₁ r - T u₂ r‖
      _ ≤ Real.exp (-2 * K r.1) * ((Real.exp (2 * K r.1) / 2) * dist w₁ w₂) :=
          mul_le_mul_of_nonneg_left hnorm_T (Real.exp_nonneg _)
      _ = (Real.exp (-2 * K r.1) * Real.exp (2 * K r.1)) * (1 / 2 * dist w₁ w₂) := by ring
      _ = 1 / 2 * dist w₁ w₂ := by
          rw [← Real.exp_add, show -2 * K r.1 + 2 * K r.1 = 0 by ring, Real.exp_zero, one_mul]
  let Kset : Set X := {u : X | ∀ r : Icc s t, u r ∈ K₁.prodLp K₂}
  have hKset_closed : IsClosed Kset := by
    have heq : Kset = ⋂ r : Icc s t, {u : X | u r ∈ K₁.prodLp K₂} := by ext u; simp [Kset]
    rw [heq]
    exact isClosed_iInter fun r ↦ (K₁.prodLp K₂).isClosed.preimage (continuous_eval_const r)
  have hT_maps : ∀ u ∈ Kset, T u ∈ Kset := by
    intro u hu r
    have h₁_pos : ∀ᵐ q ∂volume.restrict (Ioc s r.1),
        evolutionOp A₁₁ r.1 q (A₁₂ q (IccExtend hst u q).snd) ∈ K₁ := by
      have h12' : ∀ᵐ q ∂volume.restrict (Ioc s r.1), IsConePositiveOp K₂ K₁ (A₁₂ q) :=
        ae_restrict_of_ae_restrict_of_subset
          (fun q hq ↦ hτs.trans hq.1.le) hpos₁₂
      filter_upwards [h12', ae_restrict_mem measurableSet_Ioc] with q hq12 hqm
      have hqr : q ∈ Icc s r.1 := Ioc_subset_Icc_self hqm
      have hqt : q ∈ Icc s t := ⟨hqr.1, hqr.2.trans r.2.2⟩
      have huq : (IccExtend hst u q).snd ∈ K₂ := by
        rw [IccExtend_of_mem hst u hqt]
        exact (ProperCone.mem_prodLp_iff.mp (hu ⟨q, hqt⟩)).2
      exact hW₁ r.1 q (hτs.trans hqr.1) hqr.2 _ (hq12 _ huq)
    have h₂_pos : ∀ᵐ q ∂volume.restrict (Ioc s r.1),
        evolutionOp A₂₂ r.1 q (A₂₁ q (IccExtend hst u q).fst) ∈ K₂ := by
      have h21' : ∀ᵐ q ∂volume.restrict (Ioc s r.1), IsConePositiveOp K₁ K₂ (A₂₁ q) :=
        ae_restrict_of_ae_restrict_of_subset
          (fun q hq ↦ hτs.trans hq.1.le) hpos₂₁
      filter_upwards [h21', ae_restrict_mem measurableSet_Ioc] with q hq21 hqm
      have hqr : q ∈ Icc s r.1 := Ioc_subset_Icc_self hqm
      have hqt : q ∈ Icc s t := ⟨hqr.1, hqr.2.trans r.2.2⟩
      have huq : (IccExtend hst u q).fst ∈ K₁ := by
        rw [IccExtend_of_mem hst u hqt]
        exact (ProperCone.mem_prodLp_iff.mp (hu ⟨q, hqt⟩)).1
      exact hW₂ r.1 q (hτs.trans hqr.1) hqr.2 _ (hq21 _ huq)
    have h₁_int :
        IntegrableOn (fun q ↦ evolutionOp A₁₁ r.1 q (A₁₂ q (IccExtend hst u q).snd))
          (Ioc s r.1) volume := by
      have hu_ext : ContinuousOn (fun q ↦ IccExtend hst u q) (Icc s r.1) :=
        (u.continuous.Icc_extend' (h := hst)).continuousOn
      have hg := integrableOn_clm_apply_continuousOn hτs r.2.1 h₁₂
        ((WithLp.continuous_snd (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hu_ext)
      have hΩ : ContinuousOn (fun q ↦ evolutionOp A₁₁ r.1 q) (Icc s r.1) :=
        hΩ₁_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦
          ⟨⟨r.2.1, r.2.2⟩, ⟨hq.1, hq.2.trans r.2.2⟩⟩
      have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        ((hΩ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (hg.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
      refine ((hg.mono_set Ioc_subset_Icc_self).norm.const_mul M).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      have hqm := Ioc_subset_Icc_self hq
      have hMq : ‖evolutionOp A₁₁ r.1 q‖ ≤ M := by
        have h := hM₁ (r.1, q) ⟨⟨r.2.1, r.2.2⟩, ⟨hqm.1, hqm.2.trans r.2.2⟩⟩
        have h' : ‖evolutionOp A₁₁ r.1 q‖ ≤ M₁ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        dsimp [M]; linarith [le_max_left M₁ 0, le_max_left (max M₁ 0) (max M₂ 0)]
      exact ((evolutionOp A₁₁ r.1 q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hMq (norm_nonneg _))
    have h₂_int :
        IntegrableOn (fun q ↦ evolutionOp A₂₂ r.1 q (A₂₁ q (IccExtend hst u q).fst))
          (Ioc s r.1) volume := by
      have hu_ext : ContinuousOn (fun q ↦ IccExtend hst u q) (Icc s r.1) :=
        (u.continuous.Icc_extend' (h := hst)).continuousOn
      have hg := integrableOn_clm_apply_continuousOn hτs r.2.1 h₂₁
        ((WithLp.continuous_fst (p := 2) (α := H₁) (β := H₂)).comp_continuousOn hu_ext)
      have hΩ : ContinuousOn (fun q ↦ evolutionOp A₂₂ r.1 q) (Icc s r.1) :=
        hΩ₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦
          ⟨⟨r.2.1, r.2.2⟩, ⟨hq.1, hq.2.trans r.2.2⟩⟩
      have hm := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        ((hΩ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (hg.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
      refine ((hg.mono_set Ioc_subset_Icc_self).norm.const_mul M).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      have hqm := Ioc_subset_Icc_self hq
      have hMq : ‖evolutionOp A₂₂ r.1 q‖ ≤ M := by
        have h := hM₂ (r.1, q) ⟨⟨r.2.1, r.2.2⟩, ⟨hqm.1, hqm.2.trans r.2.2⟩⟩
        have h' : ‖evolutionOp A₂₂ r.1 q‖ ≤ M₂ := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h
        dsimp [M]; linarith [le_max_left M₂ 0, le_max_right (max M₁ 0) (max M₂ 0)]
      exact ((evolutionOp A₂₂ r.1 q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hMq (norm_nonneg _))
    rw [ProperCone.mem_prodLp_iff]
    refine ⟨K₁.add_mem (hW₁ r.1 s hτs r.2.1 _ (ProperCone.mem_prodLp_iff.mp hx₀).1)
        (intervalIntegral_mem_properCone r.2.1 h₁_int h₁_pos),
      K₂.add_mem (hW₂ r.1 s hτs r.2.1 _ (ProperCone.mem_prodLp_iff.mp hx₀).2)
        (intervalIntegral_mem_properCone r.2.1 h₂_int h₂_pos)⟩
  let w₀ : X := ContinuousMap.const _ x₀
  have hw₀_K : bScale 2 w₀ ∈ Kset := fun r ↦
    (K₁.prodLp K₂).smul_mem hx₀ (Real.exp_nonneg _)
  have hS_iter_K : ∀ n : ℕ, bScale 2 (S^[n] w₀) ∈ Kset := by
    intro n
    induction n with
    | zero => exact hw₀_K
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have heq : bScale 2 (S (S^[n] w₀)) = T (bScale 2 (S^[n] w₀)) := by
        dsimp only [S]
        rw [hbScale_cancel]
      rw [heq]
      exact hT_maps _ ih
  let _ : Nonempty X := ⟨w₀⟩
  let w_star : X := hS_contr.fixedPoint S
  let u_star : X := bScale 2 w_star
  have hw_tend : Tendsto (fun n ↦ S^[n] w₀) atTop (𝓝 w_star) :=
    hS_contr.tendsto_iterate_fixedPoint w₀
  have hcont_b : ∀ c : ℝ, Continuous (bScale c) := by
    intro c
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hK_cont))
    have hB_nn : 0 ≤ max B 0 := le_max_right B 0
    refine (LipschitzWith.of_dist_le_mul (K := (⟨max B 0, hB_nn⟩ : ℝ≥0)) fun v₁ v₂ ↦ ?_).continuous
    change dist (bScale c v₁) (bScale c v₂) ≤ max B 0 * dist v₁ v₂
    rw [ContinuousMap.dist_le (mul_nonneg hB_nn dist_nonneg)]
    intro r
    rw [dist_eq_norm]
    change ‖Real.exp (c * K r) • v₁ r - Real.exp (c * K r) • v₂ r‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← dist_eq_norm]
    have hBr : Real.exp (c * K r) ≤ max B 0 := by
      have h := hB r.1 r.2
      have h' : ‖Real.exp (c * K r.1)‖ ≤ B := by
        simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using h
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at h'
      exact h'.trans (le_max_left B 0)
    exact mul_le_mul hBr (ContinuousMap.dist_apply_le_dist r) dist_nonneg hB_nn
  have hu_tend : Tendsto (fun n ↦ bScale 2 (S^[n] w₀)) atTop (𝓝 u_star) :=
    ((hcont_b 2).tendsto w_star).comp hw_tend
  have hu_K : u_star ∈ Kset := hKset_closed.mem_of_tendsto hu_tend (Eventually.of_forall hS_iter_K)
  let x : ℝ → WithLp 2 (H₁ × H₂) := trajFrom A s x₀
  have hx_sol : IsCauchySolutionFrom A s x₀ x :=
    isCauchySolutionFrom_trajFrom (isLocBochnerIntegrableFrom_blockOp_iff.mpr ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩)
      hτs x₀
  let x_map : X :=
    ⟨fun r : Icc s t ↦ x r.1, hx_sol.continuousOn.comp_continuous continuous_subtype_val
      fun r ↦ r.2.1⟩
  have hx_fix_T : T x_map = x_map := by
    ext r
    apply WithLp.ofLp_injective 2
    ext
    · have hduh := (trajFrom_blockOp_duhamel hτs hst h₁₁ h₁₂ h₂₁ h₂₂ x₀ r.1 r.2).1
      change (duhamelFun x_map r.1).fst = (x r.1).fst
      dsimp only [duhamelFun, WithLp.toLp_fst]
      rw [hduh]
      congr 1
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le r.2.1] at hq
      have hqt : q ∈ Icc s t := ⟨hq.1, hq.2.trans r.2.2⟩
      rw [IccExtend_of_mem hst x_map hqt]
      rfl
    · have hduh := (trajFrom_blockOp_duhamel hτs hst h₁₁ h₁₂ h₂₁ h₂₂ x₀ r.1 r.2).2
      change (duhamelFun x_map r.1).snd = (x r.1).snd
      dsimp only [duhamelFun, WithLp.toLp_snd]
      rw [hduh]
      congr 1
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le r.2.1] at hq
      have hqt : q ∈ Icc s t := ⟨hq.1, hq.2.trans r.2.2⟩
      rw [IccExtend_of_mem hst x_map hqt]
      rfl
  have hx_fix_S : S (bScale (-2) x_map) = bScale (-2) x_map := by
    dsimp only [S]
    rw [hbScale_cancel, hx_fix_T]
  have huniq : bScale (-2) x_map = w_star := hS_contr.fixedPoint_unique hx_fix_S
  have hx_eq_u : x_map = u_star := by
    have h := congrArg (bScale 2) huniq
    simpa only [u_star, hbScale_cancel] using h
  have hxt : x t = u_star ⟨t, ⟨hst, le_rfl⟩⟩ :=
    congrArg (fun v : X ↦ v ⟨t, ⟨hst, le_rfl⟩⟩) hx_eq_u
  rw [show evolutionOp A t s x₀ = x t from rfl, hxt]
  exact hu_K ⟨t, ⟨hst, le_rfl⟩⟩

private lemma tendsto_inv_smul_sub_self_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {s : ℝ}
    (hf : HasDerivWithinAt f f' (Ici s) s) :
    Tendsto (fun h : ℝ ↦ (h⁻¹ : ℝ) • (f (s + h) - f s)) (𝓝[>] 0) (𝓝 f') := by
  have hf' : Tendsto (fun r : ℝ ↦ (r - s)⁻¹ • (f r - f s)) (𝓝[>] s) (𝓝 f') := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono s (subset_sdiff_singleton Ioi_subset_Ici_self (by simp)))
    simpa only [slope_fun_def, vsub_eq_sub] using h
  have hadd : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝[>] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun h : ℝ ↦ s + h) := continuous_const.add continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right s hh
  have hcomp := hf'.comp hadd
  simpa only [Function.comp_def, add_sub_cancel_left] using hcomp

/-- Almost-everywhere necessity of the subtangential condition for general locally Bochner
integrable linear systems `ẋ = B(t)x` preserving a proper cone `K` (yielding a single full-measure
subset of `[τ, ∞)` independent of `(x, y)` even in non-separable Hilbert spaces). -/
private lemma evolutionOp_pos_imp_ae_subtangential {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {K : ProperCone ℝ G}
    {τ : ℝ} {B : ℝ → G →L[ℝ] G} (hB : IsLocBochnerIntegrableFrom τ B)
    (hpos : ∀ t s : ℝ, τ ≤ s → s ≤ t → IsConePositiveOp K K (evolutionOp B t s)) :
    ∀ᵐ s ∂volume.restrict (Ici τ),
      ∀ x ∈ K, ∀ y ∈ ProperCone.innerDual (K : Set G), ⟪y, x⟫_ℝ = 0 → 0 ≤ ⟪y, B s x⟫_ℝ := by
  have hfst := ae_hasDerivAt_evolutionOp_fst hB (s := τ) le_rfl
  have hne : ∀ᵐ s : ℝ ∂volume.restrict (Ici τ), s ≠ τ := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have h0 : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff, measure_singleton]
    exact h0.mono fun _ hs _ ↦ hs
  rw [ae_restrict_iff' measurableSet_Ici] at hfst hne ⊢
  filter_upwards [hfst, hne] with s hs_deriv hs_ne hs x hx y hy hxy0
  have hs_gt : τ < s := lt_of_le_of_ne hs (Ne.symm (hs_ne hs))
  have hcomp_deriv : HasDerivAt (fun r ↦ (evolutionOp B r τ).comp (evolutionOp B τ s))
      ((B s ∘L evolutionOp B s τ).comp (evolutionOp B τ s)) s :=
    ((ContinuousLinearMap.compL ℝ G G G).flip (evolutionOp B τ s)).hasFDerivAt.comp_hasDerivAt s
      (hs_deriv hs)
  have hev : (fun r ↦ (evolutionOp B r τ).comp (evolutionOp B τ s)) =ᶠ[𝓝 s]
      fun r ↦ evolutionOp B r s := by
    filter_upwards [Ioi_mem_nhds hs_gt] with r (hr : τ < r)
    exact evolutionOp_comp hB hr.le le_rfl hs
  have hB_deriv : HasDerivAt (fun r ↦ evolutionOp B r s) (B s) s := by
    refine (hcomp_deriv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hswap : (evolutionOp B s τ).comp (evolutionOp B τ s) = 1 :=
      evolutionOp_comp_swap hB le_rfl hs
    change (B s).comp ((evolutionOp B s τ).comp (evolutionOp B τ s)) = B s
    rw [hswap]
    ext z; simp
  have hx_deriv : HasDerivWithinAt (fun r ↦ evolutionOp B r s x) (B s x) (Ici s) s :=
    ((ContinuousLinearMap.apply ℝ G x).hasFDerivAt.comp_hasDerivAt s
      hB_deriv).hasDerivWithinAt
  have hlim := tendsto_inv_smul_sub_self_of_hasDerivWithinAt hx_deriv
  have hinn :
      Tendsto (fun h : ℝ ↦ ⟪y, (h⁻¹ : ℝ) • (evolutionOp B (s + h) s x - evolutionOp B s s x)⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪y, B s x⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto (B s x)).comp hlim
  refine ge_of_tendsto hinn ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [real_inner_smul_right, inner_sub_right, evolutionOp_self, one_apply_eq_self, hxy0, sub_zero,
    real_inner_comm]
  exact mul_nonneg (inv_nonneg.mpr hh.le)
    ((ProperCone.mem_innerDual.mp hy) (hpos (s + h) s hs (by linarith) x hx))

/-- Almost-everywhere subtangential sufficiency for general locally Bochner integrable linear
systems `ẋ = B(t)x` via `ProperCone.proj`, absolute continuity of squared cone distance
`d(r) = ‖z(r) - K.proj (z(r))‖²`, and `IsLocalMin.hasDerivAt_eq_zero`. -/
private lemma evolutionOp_pos_of_ae_subtangential {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {K : ProperCone ℝ G}
    {τ : ℝ} {B : ℝ → G →L[ℝ] G} (hB : IsLocBochnerIntegrableFrom τ B)
    (hsub : ∀ᵐ r ∂volume.restrict (Ici τ),
      ∀ p ∈ K, ∀ y ∈ ProperCone.innerDual (K : Set G), ⟪y, p⟫_ℝ = 0 → 0 ≤ ⟪y, B r p⟫_ℝ) :
    ∀ t s : ℝ, τ ≤ s → s ≤ t → IsConePositiveOp K K (evolutionOp B t s) := by
  intro t s hs hst x₀ hx₀
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simpa using hx₀
  let z : ℝ → G := trajFrom B s x₀
  have hz_sol := isCauchySolutionFrom_trajFrom hB hs x₀
  have hBz_int : IntegrableOn (fun q ↦ B q (z q)) (Icc s t) volume :=
    integrableOn_clm_apply_continuousOn hs hst hB
      (hz_sol.continuousOn.mono fun _ hq ↦ hq.1)
  have hz_ac_ae :
      AbsolutelyContinuousOnInterval z s t ∧
        ∀ᵐ q ∂volume.restrict (Icc s t), HasDerivAt z (B q (z q)) q :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hst hBz_int).mpr fun q hq ↦ by
        have hq' : z q = x₀ + ∫ u in s..q, B u (z u) := hz_sol.2 q hq.1
        simpa [z, trajFrom_self] using hq'
  let u : ℝ → G := fun r ↦ K.polar.proj (z r)
  have hu_ac : AbsolutelyContinuousOnInterval u s t :=
    K.polar.lipschitzWith_one_proj.comp_absolutelyContinuousOnInterval hz_ac_ae.1
  have hn_ac : AbsolutelyContinuousOnInterval (fun r ↦ ‖u r‖) s t :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hu_ac
  let d : ℝ → ℝ := fun r ↦ ‖z r - K.proj (z r)‖ ^ 2
  have hd_eq (r : ℝ) : d r = ‖u r‖ * ‖u r‖ := by
    dsimp [d, u]
    have hsub_eq : z r - K.proj (z r) = K.polar.proj (z r) := by
      have h := K.add_polar_proj_eq_self (z r)
      exact sub_eq_iff_eq_add'.mpr h.symm
    rw [hsub_eq, sq]
  have hd_ac : AbsolutelyContinuousOnInterval d s t :=
    (hn_ac.mul hn_ac).congr fun r _ ↦ (hd_eq r).symm
  have hk_iv : IntervalIntegrable (fun q ↦ ‖B q‖) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr (hB.integrableOn_norm hs hst)
  let K_B : ℝ → ℝ := fun r ↦ ∫ q in s..r, ‖B q‖
  have hK_ac : AbsolutelyContinuousOnInterval K_B s t :=
    hk_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  let E : ℝ → ℝ := fun r ↦ Real.exp (-2 * K_B r)
  have hE_ac : AbsolutelyContinuousOnInterval E s t :=
    (hK_ac.const_mul (-2)).comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦
      Real.contDiff_exp.contDiffAt
  have hF_ac : AbsolutelyContinuousOnInterval (fun r ↦ E r * d r) s t := hE_ac.mul hd_ac
  have hsub_ae : ∀ᵐ r, τ ≤ r →
      ∀ p ∈ K, ∀ y ∈ ProperCone.innerDual (K : Set G), ⟪y, p⟫_ℝ = 0 → 0 ≤ ⟪y, B r p⟫_ℝ :=
    (ae_restrict_iff' measurableSet_Ici).mp hsub
  have hz_ae : ∀ᵐ r, r ∈ Icc s t → HasDerivAt z (B r (z r)) r :=
    (ae_restrict_iff' measurableSet_Icc).mp hz_ac_ae.2
  have hF_nonpos : ∀ᵐ r ∂volume.restrict (Ioc s t), deriv (fun q ↦ E q * d q) r ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hz_ae, hd_ac.ae_differentiableAt, hk_iv.ae_hasDerivAt_integral,
      hsub_ae] with r hzr hdr hKr hsubr hr_mem
    have hr_icc : r ∈ Icc s t := Ioc_subset_Icc_self hr_mem
    have hr_uicc : r ∈ uIcc s t := by rwa [uIcc_of_le hst]
    have hs_uicc : s ∈ uIcc s t := left_mem_uIcc
    have hdr_diff : DifferentiableAt ℝ d r := hdr hr_uicc
    have hzr_deriv : HasDerivAt z (B r (z r)) r := hzr hr_icc
    have hKr_deriv : HasDerivAt K_B ‖B r‖ r := hKr hr_uicc s hs_uicc
    let p : G := K.proj (z r)
    have hp : p ∈ K := K.proj_mem (z r)
    let g : ℝ → ℝ := fun q ↦ ‖z q - p‖ ^ 2 - d q
    have hg_min : IsLocalMin g r := by
      refine Eventually.of_forall fun q ↦ ?_
      change ‖z r - p‖ ^ 2 - d r ≤ ‖z q - p‖ ^ 2 - d q
      have hgr0 : ‖z r - p‖ ^ 2 - d r = 0 := sub_self _
      have hdist : ‖z q - K.proj (z q)‖ ≤ ‖z q - p‖ := by
        rw [K.norm_sub_proj_eq_iInf]
        exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨p, hp⟩ : K)
      have hd_le : d q ≤ ‖z q - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      linarith
    have hg_deriv : HasDerivAt g (2 * ⟪z r - p, B r (z r)⟫_ℝ - deriv d r) r := by
      have hnorm_deriv : HasDerivAt (fun q ↦ ‖z q - p‖ ^ 2) (2 * ⟪z r - p, B r (z r)⟫_ℝ) r :=
        ((hzr_deriv.sub_const p).norm_sq).congr_deriv (by simp)
      exact hnorm_deriv.sub hdr_diff.hasDerivAt
    have hd_deriv_eq : deriv d r = 2 * ⟪z r - p, B r (z r)⟫_ℝ :=
      sub_eq_zero.mp (hg_min.hasDerivAt_eq_zero hg_deriv) |>.symm
    have hd_bound : deriv d r ≤ 2 * ‖B r‖ * d r := by
      have hsplit : ⟪z r - p, B r (z r)⟫_ℝ =
          ⟪z r - p, B r (z r - p)⟫_ℝ + ⟪z r - p, B r p⟫_ℝ := by
        rw [← inner_add_right, ← map_add, sub_add_cancel]
      have h1 : ⟪z r - p, B r (z r - p)⟫_ℝ ≤ ‖B r‖ * d r := by
        calc ⟪z r - p, B r (z r - p)⟫_ℝ
          _ ≤ ‖z r - p‖ * ‖B r (z r - p)‖ := real_inner_le_norm _ _
          _ ≤ ‖z r - p‖ * (‖B r‖ * ‖z r - p‖) := by gcongr; exact (B r).le_opNorm _
          _ = ‖B r‖ * d r := by dsimp [d, p]; ring
      have h2 : ⟪z r - p, B r p⟫_ℝ ≤ 0 := by
        have hpol : z r - p ∈ K.polar := K.sub_proj_mem_polar (z r)
        have hdual : -(z r - p) ∈ ProperCone.innerDual (K : Set G) :=
          K.mem_polar_iff_neg_mem_innerDual.mp hpol
        have h0 : ⟪-(z r - p), p⟫_ℝ = 0 := by
          rw [inner_neg_left, K.inner_sub_proj_self (z r), neg_zero]
        have hp_sub := hsubr (hs.trans hr_icc.1) p hp (-(z r - p)) hdual h0
        rw [inner_neg_left] at hp_sub
        linarith
      linarith
    have hEr_deriv : HasDerivAt E (-2 * ‖B r‖ * E r) r :=
      ((hKr_deriv.const_mul (-2)).exp).congr_deriv (by dsimp [E]; ring)
    have hFr_deriv :
        HasDerivAt (fun q ↦ E q * d q) ((-2 * ‖B r‖ * E r) * d r + E r * deriv d r) r :=
      hEr_deriv.mul hdr_diff.hasDerivAt
    rw [hFr_deriv.deriv]
    have hfac : (-2 * ‖B r‖ * E r) * d r + E r * deriv d r =
        E r * (deriv d r - 2 * ‖B r‖ * d r) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hd_bound)
  have hsub_nonpos : E t * d t - E s * d s ≤ 0 := by
    rw [← hF_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hst]
    exact MeasureTheory.integral_nonpos_of_ae hF_nonpos
  have hzs : z s = x₀ := trajFrom_self B s x₀
  have hds : d s = 0 := by
    dsimp [d]
    rw [hzs, K.proj_of_mem hx₀, sub_self, norm_zero, sq, mul_zero]
  rw [hds, mul_zero, sub_zero] at hsub_nonpos
  have hdt0 : d t ≤ 0 := nonpos_of_mul_nonpos_right hsub_nonpos (Real.exp_pos _)
  have hdt_norm : ‖z t - K.proj (z t)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hdt0 (sq_nonneg _))
  have hzt_eq : z t = K.proj (z t) := sub_eq_zero.mp (norm_eq_zero.mp hdt_norm)
  rw [show evolutionOp B t s x₀ = z t from rfl, hzt_eq]
  exact K.proj_mem (z t)

private lemma continuousOn_isConePositiveOp_forall_of_ae {G F : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K_j : ProperCone ℝ G} {K_i : ProperCone ℝ F} {τ : ℝ} {B : ℝ → G →L[ℝ] F}
    (hB_cont : ContinuousOn B (Ici τ))
    (hB_ae : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K_j K_i (B s)) :
    ∀ t : ℝ, τ ≤ t → IsConePositiveOp K_j K_i (B t) := by
  intro t ht
  have hB_ae' : ∀ᵐ s, s ∈ Ici τ → IsConePositiveOp K_j K_i (B s) :=
    (ae_restrict_iff' measurableSet_Ici).mp hB_ae
  have hex : ∀ n : ℕ, ∃ s ∈ Ioo t (t + 1 / (n + 1 : ℝ)), IsConePositiveOp K_j K_i (B s) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hmeas_ne : volume (Ioo t (t + 1 / (n + 1 : ℝ))) ≠ 0 := by
      rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    have _ : (ae (volume.restrict (Ioo t (t + 1 / (n + 1 : ℝ))))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hmeas_ne)
    have hev : ∀ᵐ s ∂volume.restrict (Ioo t (t + 1 / (n + 1 : ℝ))),
        s ∈ Ioo t (t + 1 / (n + 1 : ℝ)) ∧ IsConePositiveOp K_j K_i (B s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hB_ae'] with s hs hBs
      exact ⟨hs, hBs (ht.trans hs.1.le)⟩
    exact hev.exists
  choose s hs_mem hs_pos using hex
  have hs_tend_nhds : Tendsto s atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (hs_mem n).1.le) (fun n ↦ (hs_mem n).2.le)
    simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hs_tend : Tendsto s atTop (𝓝[Ici τ] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend_nhds
      (Eventually.of_forall fun n ↦ ht.trans (hs_mem n).1.le)
  exact isConePositiveOp_of_tendsto ((hB_cont t ht).tendsto.comp hs_tend)
    (Eventually.of_forall hs_pos)

/-- **Necessary and sufficient Wazewski conditions (`\eqref{wazewski-conditions}`)** for general
locally Bochner-integrable `2 × 2` block systems on `[τ, ∞)`: the block system
`blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)` is Wazewski with respect to `K₁.prodLp K₂` iff the
decoupled subsystems `A₁₁, A₂₂` are Wazewski with respect to `K₁, K₂` and the off-diagonal
couplings `A₁₂, A₂₁` preserve cones a.e. on `[τ, ∞)`. -/
theorem isWazewskiSystem_blockOp_ae_iff {τ : ℝ}
    {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
    (hK₁ : IsGeneratingProperCone K₁) (hK₁sa : K₁.IsSelfDual)
    (hK₂ : IsGeneratingProperCone K₂) (hK₂sa : K₂.IsSelfDual)
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (h₁₁ : IsLocBochnerIntegrableFrom τ A₁₁) (h₁₂ : IsLocBochnerIntegrableFrom τ A₁₂)
    (h₂₁ : IsLocBochnerIntegrableFrom τ A₂₁) (h₂₂ : IsLocBochnerIntegrableFrom τ A₂₂) :
    IsWazewskiSystem τ (fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) (K₁.prodLp K₂) ↔
      IsWazewskiSystem τ A₁₁ K₁ ∧ IsWazewskiSystem τ A₂₂ K₂ ∧
        (∀ᵐ t ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ t)) ∧
        (∀ᵐ t ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ t)) := by
  constructor
  · intro hW
    let A := fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)
    have hA : IsLocBochnerIntegrableFrom τ A :=
      isLocBochnerIntegrableFrom_blockOp_iff.mpr ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    have hsub_A := evolutionOp_pos_imp_ae_subtangential hA hW.2.2.2
    have h12 : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₂ K₁ (A₁₂ s) := by
      filter_upwards [hsub_A] with s hs x₂ hx₂
      rw [hK₁sa.mem_iff_forall_inner_nonneg]
      intro y₁ hy₁
      have hx : WithLp.toLp 2 ((0 : H₁), x₂) ∈ K₁.prodLp K₂ :=
        ProperCone.mem_prodLp_iff.mpr ⟨K₁.zero_mem, hx₂⟩
      have hy : WithLp.toLp 2 (y₁, (0 : H₂)) ∈
          ProperCone.innerDual (K₁.prodLp K₂ : Set (WithLp 2 (H₁ × H₂))) := by
        rw [ProperCone.innerDual_prodLp, ProperCone.mem_prodLp_iff, hK₁sa.innerDual_eq,
          hK₂sa.innerDual_eq]
        exact ⟨hy₁, K₂.zero_mem⟩
      have h0 : ⟪WithLp.toLp 2 (y₁, (0 : H₂)), WithLp.toLp 2 ((0 : H₁), x₂)⟫_ℝ = 0 := by
        rw [WithLp.prod_inner_apply]; simp
      have hsub := hs _ hx _ hy h0
      rw [WithLp.prod_inner_apply] at hsub
      simpa [A, blockOp_apply, real_inner_comm] using hsub
    have h21 : ∀ᵐ s ∂volume.restrict (Ici τ), IsConePositiveOp K₁ K₂ (A₂₁ s) := by
      filter_upwards [hsub_A] with s hs x₁ hx₁
      rw [hK₂sa.mem_iff_forall_inner_nonneg]
      intro y₂ hy₂
      have hx : WithLp.toLp 2 (x₁, (0 : H₂)) ∈ K₁.prodLp K₂ :=
        ProperCone.mem_prodLp_iff.mpr ⟨hx₁, K₂.zero_mem⟩
      have hy : WithLp.toLp 2 ((0 : H₁), y₂) ∈
          ProperCone.innerDual (K₁.prodLp K₂ : Set (WithLp 2 (H₁ × H₂))) := by
        rw [ProperCone.innerDual_prodLp, ProperCone.mem_prodLp_iff, hK₁sa.innerDual_eq,
          hK₂sa.innerDual_eq]
        exact ⟨K₁.zero_mem, hy₂⟩
      have h0 : ⟪WithLp.toLp 2 ((0 : H₁), y₂), WithLp.toLp 2 (x₁, (0 : H₂))⟫_ℝ = 0 := by
        rw [WithLp.prod_inner_apply]; simp
      have hsub := hs _ hx _ hy h0
      rw [WithLp.prod_inner_apply] at hsub
      simpa [A, blockOp_apply, real_inner_comm] using hsub
    have hsub_11 : ∀ᵐ s ∂volume.restrict (Ici τ),
        ∀ x₁ ∈ K₁, ∀ y₁ ∈ ProperCone.innerDual (K₁ : Set H₁),
          ⟪y₁, x₁⟫_ℝ = 0 → 0 ≤ ⟪y₁, A₁₁ s x₁⟫_ℝ := by
      filter_upwards [hsub_A] with s hs x₁ hx₁ y₁ hy₁ hxy0
      have hx : WithLp.toLp 2 (x₁, (0 : H₂)) ∈ K₁.prodLp K₂ :=
        ProperCone.mem_prodLp_iff.mpr ⟨hx₁, K₂.zero_mem⟩
      have hy : WithLp.toLp 2 (y₁, (0 : H₂)) ∈
          ProperCone.innerDual (K₁.prodLp K₂ : Set (WithLp 2 (H₁ × H₂))) := by
        rw [ProperCone.innerDual_prodLp, ProperCone.mem_prodLp_iff]
        exact ⟨hy₁, (ProperCone.innerDual (K₂ : Set H₂)).zero_mem⟩
      have h0 : ⟪WithLp.toLp 2 (y₁, (0 : H₂)), WithLp.toLp 2 (x₁, (0 : H₂))⟫_ℝ = 0 := by
        rw [WithLp.prod_inner_apply]; simpa using hxy0
      have hsub := hs _ hx _ hy h0
      rw [WithLp.prod_inner_apply] at hsub
      simpa [A, blockOp_apply] using hsub
    have hsub_22 : ∀ᵐ s ∂volume.restrict (Ici τ),
        ∀ x₂ ∈ K₂, ∀ y₂ ∈ ProperCone.innerDual (K₂ : Set H₂),
          ⟪y₂, x₂⟫_ℝ = 0 → 0 ≤ ⟪y₂, A₂₂ s x₂⟫_ℝ := by
      filter_upwards [hsub_A] with s hs x₂ hx₂ y₂ hy₂ hxy0
      have hx : WithLp.toLp 2 ((0 : H₁), x₂) ∈ K₁.prodLp K₂ :=
        ProperCone.mem_prodLp_iff.mpr ⟨K₁.zero_mem, hx₂⟩
      have hy : WithLp.toLp 2 ((0 : H₁), y₂) ∈
          ProperCone.innerDual (K₁.prodLp K₂ : Set (WithLp 2 (H₁ × H₂))) := by
        rw [ProperCone.innerDual_prodLp, ProperCone.mem_prodLp_iff]
        exact ⟨(ProperCone.innerDual (K₁ : Set H₁)).zero_mem, hy₂⟩
      have h0 : ⟪WithLp.toLp 2 ((0 : H₁), y₂), WithLp.toLp 2 ((0 : H₁), x₂)⟫_ℝ = 0 := by
        rw [WithLp.prod_inner_apply]; simpa using hxy0
      have hsub := hs _ hx _ hy h0
      rw [WithLp.prod_inner_apply] at hsub
      simpa [A, blockOp_apply] using hsub
    exact ⟨⟨h₁₁, hK₁, hK₁sa, evolutionOp_pos_of_ae_subtangential h₁₁ hsub_11⟩,
      ⟨h₂₂, hK₂, hK₂sa, evolutionOp_pos_of_ae_subtangential h₂₂ hsub_22⟩, h12, h21⟩
  · rintro ⟨hW₁, hW₂, h12, h21⟩
    exact isWazewskiSystem_blockOp_of_decoupled_and_offDiag hK₁ hK₁sa hK₂ hK₂sa
      hW₁.locIntegrable h₁₂ h₂₁ hW₂.locIntegrable
      (fun t s hτs hst ↦ hW₁.evolutionOp_pos hτs hst)
      (fun t s hτs hst ↦ hW₂.evolutionOp_pos hτs hst) h12 h21

/-- **Pointwise Wazewski equivalence (`\eqref{wazewski-conditions}`)** for continuous `2 × 2` block
systems on `[τ, ∞)`: specializes `isWazewskiSystem_blockOp_ae_iff` to `ContinuousOn`
coefficients. -/
theorem isWazewskiSystem_blockOp_iff {τ : ℝ}
    {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
    (hK₁ : IsGeneratingProperCone K₁) (hK₁sa : K₁.IsSelfDual)
    (hK₂ : IsGeneratingProperCone K₂) (hK₂sa : K₂.IsSelfDual)
    {A₁₁ : ℝ → H₁ →L[ℝ] H₁} {A₁₂ : ℝ → H₂ →L[ℝ] H₁}
    {A₂₁ : ℝ → H₁ →L[ℝ] H₂} {A₂₂ : ℝ → H₂ →L[ℝ] H₂}
    (h₁₁ : ContinuousOn A₁₁ (Ici τ)) (h₁₂ : ContinuousOn A₁₂ (Ici τ))
    (h₂₁ : ContinuousOn A₂₁ (Ici τ)) (h₂₂ : ContinuousOn A₂₂ (Ici τ)) :
    IsWazewskiSystem τ (fun t ↦ blockOp (A₁₁ t) (A₁₂ t) (A₂₁ t) (A₂₂ t)) (K₁.prodLp K₂) ↔
      IsWazewskiSystem τ A₁₁ K₁ ∧ IsWazewskiSystem τ A₂₂ K₂ ∧
        (∀ t : ℝ, τ ≤ t → IsConePositiveOp K₂ K₁ (A₁₂ t)) ∧
        (∀ t : ℝ, τ ≤ t → IsConePositiveOp K₁ K₂ (A₂₁ t)) := by
  have hl₁₁ := ContinuousOn.isLocBochnerIntegrableFrom h₁₁
  have hl₁₂ := ContinuousOn.isLocBochnerIntegrableFrom h₁₂
  have hl₂₁ := ContinuousOn.isLocBochnerIntegrableFrom h₂₁
  have hl₂₂ := ContinuousOn.isLocBochnerIntegrableFrom h₂₂
  rw [isWazewskiSystem_blockOp_ae_iff hK₁ hK₁sa hK₂ hK₂sa hl₁₁ hl₁₂ hl₂₁ hl₂₂]
  constructor
  · rintro ⟨hW₁, hW₂, h12_ae, h21_ae⟩
    exact ⟨hW₁, hW₂, continuousOn_isConePositiveOp_forall_of_ae h₁₂ h12_ae,
      continuousOn_isConePositiveOp_forall_of_ae h₂₁ h21_ae⟩
  · rintro ⟨hW₁, hW₂, h12, h21⟩
    exact ⟨hW₁, hW₂, (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall h12),
      (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall h21)⟩

end BlockWazewski

end Papers.arxiv_2503_09471
