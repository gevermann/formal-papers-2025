module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.LocalVectorIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2503_18656.SpectralBarron
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.Predictable.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Process.Filtration.NullAugmentation

/-!
# Additive-Noise SDEs, Feynman–Kac Formula, and Admissible Feedback Controls

This module develops the pathwise and stochastic calculus foundation used in the control
formulation and policy iteration analysis of Ye Feng and Jianfeng Lu, *Solution Theory of
Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces* (`arXiv:2503.18656`).

## Main declarations

* `Papers.arxiv_2503_18656.additiveODESol`: unique continuous pathwise solution to the
  additive-noise integral equation `X t = x + ∫_{Iic t} b (X s) ∂nnvolume + √2 • w t`
  constructed by Picard iteration.
* `Papers.arxiv_2503_18656.wienerPath` and `Papers.arxiv_2503_18656.sdeSol`: canonical
  `d`-dimensional Brownian path on `MultiWienerSpace (Fin d)` and the strong solution to the
  additive-noise SDE `dX_t = b(X_t) dt + √2 dW_t`, together with continuity, uniqueness,
  strong predictability, and the coordinatewise local Itô representation `sdeSol_coord_ito`.
* `Papers.arxiv_2503_18656.feynmanKac_finite_horizon`,
  `Papers.arxiv_2503_18656.feynmanKac_identity`,
  `Papers.arxiv_2503_18656.feynmanKac_le_of_pde_le`, and
  `Papers.arxiv_2503_18656.feynmanKac_eq_of_pde_eq`: finite- and infinite-horizon
  Feynman–Kac / Dynkin identities and comparison corollaries for bounded `C²` test functions.
* `Papers.arxiv_2503_18656.controlledDrift`, `Papers.arxiv_2503_18656.costFunctional`,
  `Papers.arxiv_2503_18656.IsAdmissibleFeedbackControl`,
  `Papers.arxiv_2503_18656.isAdmissibleFeedbackControl_of_bounded_lipschitz`, and
  `Papers.arxiv_2503_18656.exists_usualFilteredBrownianSpace`: Definition 2 (`def:adm_fd`)
  over arbitrary complete, null-augmented, right-continuous filtered probability spaces carrying a
  continuous `d`-dimensional Brownian motion, admissibility of globally bounded Lipschitz feedback
  controls, and non-vacuity of the usual filtered Brownian space hypotheses.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real ProbabilityTheory TauCeti
open scoped ENNReal NNReal BigOperators

/-! ### Auxiliary `nnvolume` Integration Lemmas -/

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Set.Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma setIntegral_Iic_coe_pow_nnvolume (t : ℝ≥0) (n : ℕ) :
    ∫ s in Set.Iic t, (s : ℝ) ^ n ∂nnvolume = (t : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  rw [nnvolume_restrict_Iic_eq_Ioc, setIntegral_Ioc_coe_pow_nnvolume]

private lemma integrableOn_Iic_nnvolume_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} (hf : Continuous f) (t : ℝ≥0) : IntegrableOn f (Set.Iic t) nnvolume :=
  hf.continuousOn.integrableOn_compact (isCompact_Iic_nnreal t)

private lemma continuous_setIntegral_Iic_nnvolume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ≥0 → E} (hf : Continuous f) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Iic t, f s ∂nnvolume) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ≥0 := t₀ + 1
  obtain ⟨C, hC⟩ := (isCompact_Iic_nnreal T).exists_bound_of_continuousOn hf.continuousOn
  have hC_nonneg : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 (Set.mem_Iic.mpr (by simp)))
  have hle : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      dist (∫ r in Set.Iic s, f r ∂nnvolume) (∫ r in Set.Iic t, f r ∂nnvolume) ≤
        C * dist s t := by
    intro s t hst htT
    have hsplit : ∫ r in Set.Iic t, f r ∂nnvolume =
        (∫ r in Set.Iic s, f r ∂nnvolume) + ∫ r in Set.Ioc s t, f r ∂nnvolume := by
      rw [← Set.Iic_union_Ioc_eq_Iic hst, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (integrableOn_Iic_nnvolume_of_continuous hf s)
        ((integrableOn_Iic_nnvolume_of_continuous hf t).mono_set Set.Ioc_subset_Iic_self)]
    rw [dist_comm, dist_eq_norm, hsplit, add_sub_cancel_left]
    calc
      ‖∫ r in Set.Ioc s t, f r ∂nnvolume‖ ≤ C * (nnvolume (Set.Ioc s t)).toReal :=
        norm_setIntegral_le_of_norm_le_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          fun r hr ↦ hC r (hr.2.trans htT)
      _ = C * ((t - s : ℝ≥0) : ℝ) := by rw [nnvolume_Ioc, ENNReal.coe_toReal]
      _ = C * dist s t := by
        rw [NNReal.dist_eq, NNReal.coe_sub hst,
          abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst)), neg_sub]
  have hcontOn : ContinuousOn (fun t : ℝ≥0 ↦ ∫ r in Set.Iic t, f r ∂nnvolume) (Set.Iic T) := by
    refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦
      ⟨ε / (C + 1), div_pos hε (by positivity), fun s hs hst ↦ ?_⟩
    have hdist : dist (∫ r in Set.Iic s, f r ∂nnvolume) (∫ r in Set.Iic t, f r ∂nnvolume) ≤
        C * dist s t := by
      rcases le_total s t with h | h
      · exact hle s t h ht
      · rw [dist_comm, dist_comm s t]; exact hle t s h hs
    calc
      dist (∫ r in Set.Iic s, f r ∂nnvolume) (∫ r in Set.Iic t, f r ∂nnvolume)
          ≤ C * dist s t := hdist
      _ ≤ C * (ε / (C + 1)) := by gcongr
      _ < (C + 1) * (ε / (C + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact hcontOn.continuousAt (Iic_mem_nhds (lt_add_one t₀))

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 := (hf i (Finset.mem_insert_self i s)).fun_add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1

private lemma integrable_exp_neg_mul_nnvolume {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ))) nnvolume := by
  have hIci : Integrable (fun x : ℝ ↦ Real.exp (-γ * x)) (volume.restrict (Set.Ici 0)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0
  rw [← TauCeti.map_coe_nnvolume] at hIci
  exact (integrable_map_measure hIci.aestronglyMeasurable
    NNReal.continuous_coe.measurable.aemeasurable).mp hIci

/-! ### Pathwise Additive-Noise ODE Solver via Picard Iteration -/

private def picardIter {d : ℕ} (b : Euc d → Euc d) (x : Euc d) (w : ℝ≥0 → Euc d) :
    ℕ → ℝ≥0 → Euc d
  | 0, t => x + Real.sqrt 2 • w t
  | n + 1, t => x + (∫ s in Set.Iic t, b (picardIter b x w n s) ∂nnvolume) + Real.sqrt 2 • w t

private lemma continuous_picardIter {d : ℕ} {b : Euc d → Euc d} (hb : Continuous b)
    (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w) :
    ∀ n : ℕ, Continuous (picardIter b x w n)
  | 0 => continuous_const.add (hw.const_smul (Real.sqrt 2))
  | n + 1 =>
    (continuous_const.add
      (continuous_setIntegral_Iic_nnvolume (hb.comp (continuous_picardIter hb x hw n)))).add
      (hw.const_smul (Real.sqrt 2))

private lemma picardIter_zero_time {d : ℕ} (b : Euc d → Euc d) (x : Euc d) (w : ℝ≥0 → Euc d) :
    ∀ n : ℕ, picardIter b x w n 0 = x + Real.sqrt 2 • w 0
  | 0 => rfl
  | n + 1 => by
    simp only [picardIter]
    rw [setIntegral_measure_zero _ (by simp [nnvolume_Iic]), add_zero]

private lemma norm_picardIter_succ_sub_le {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w)
    (T : ℝ≥0) {M : ℝ} (hM : ∀ s ≤ T, ‖b (picardIter b x w 0 s)‖ ≤ M) :
    ∀ n : ℕ, ∀ t ≤ T,
      ‖picardIter b x w (n + 1) t - picardIter b x w n t‖ ≤
        M * (L : ℝ) ^ n * (t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)
  | 0, t, ht => by
    have hsub : picardIter b x w 1 t - picardIter b x w 0 t =
        ∫ s in Set.Iic t, b (picardIter b x w 0 s) ∂nnvolume := by simp only [picardIter]; abel
    rw [hsub]
    calc
      ‖∫ s in Set.Iic t, b (picardIter b x w 0 s) ∂nnvolume‖
          ≤ M * (nnvolume (Set.Iic t)).toReal :=
        norm_setIntegral_le_of_norm_le_const (by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top)
          fun s hs ↦ hM s (hs.trans ht)
      _ = M * (L : ℝ) ^ 0 * (t : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) := by
        rw [nnvolume_Iic, ENNReal.coe_toReal]; simp
  | n + 1, t, ht => by
    have hc_n : Continuous (fun s ↦ b (picardIter b x w n s)) :=
      hb.continuous.comp (continuous_picardIter hb.continuous x hw n)
    have hc_s : Continuous (fun s ↦ b (picardIter b x w (n + 1) s)) :=
      hb.continuous.comp (continuous_picardIter hb.continuous x hw (n + 1))
    have hsub : picardIter b x w (n + 2) t - picardIter b x w (n + 1) t =
        ∫ s in Set.Iic t,
          (b (picardIter b x w (n + 1) s) - b (picardIter b x w n s)) ∂nnvolume := by
      have hi := integral_sub (integrableOn_Iic_nnvolume_of_continuous hc_s t)
        (integrableOn_Iic_nnvolume_of_continuous hc_n t)
      change (x + (∫ s in Set.Iic t, b (picardIter b x w (n + 1) s) ∂nnvolume) +
          Real.sqrt 2 • w t) -
        (x + (∫ s in Set.Iic t, b (picardIter b x w n s) ∂nnvolume) + Real.sqrt 2 • w t) = _
      rw [hi]; abel
    rw [hsub]
    have hpw : ∀ s ∈ Set.Iic t,
        ‖b (picardIter b x w (n + 1) s) - b (picardIter b x w n s)‖ ≤
          (M * (L : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (s : ℝ) ^ (n + 1) := fun s hs ↦ by
      calc
        ‖b (picardIter b x w (n + 1) s) - b (picardIter b x w n s)‖
            ≤ (L : ℝ) * ‖picardIter b x w (n + 1) s - picardIter b x w n s‖ :=
          hb.norm_sub_le _ _
        _ ≤ (L : ℝ) * (M * (L : ℝ) ^ n * (s : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          gcongr; exact norm_picardIter_succ_sub_le hb x hw T hM n s (hs.trans ht)
        _ = (M * (L : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (s : ℝ) ^ (n + 1) := by ring
    calc
      ‖∫ s in Set.Iic t,
          (b (picardIter b x w (n + 1) s) - b (picardIter b x w n s)) ∂nnvolume‖
          ≤ ∫ s in Set.Iic t,
              ‖b (picardIter b x w (n + 1) s) - b (picardIter b x w n s)‖ ∂nnvolume :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Iic t,
            (M * (L : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (s : ℝ) ^ (n + 1) ∂nnvolume :=
        setIntegral_mono_on (integrableOn_Iic_nnvolume_of_continuous (hc_s.sub hc_n).norm t)
          (integrableOn_Iic_nnvolume_of_continuous
            (continuous_const.mul (NNReal.continuous_coe.pow (n + 1))) t)
          measurableSet_Iic hpw
      _ = (M * (L : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            ((t : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) := by
        rw [integral_const_mul, setIntegral_Iic_coe_pow_nnvolume]
      _ = M * (L : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
        rw [Nat.factorial_succ (n + 1)]; push_cast; field_simp; ring

private lemma summable_picard_bound (M : ℝ) (L T : ℝ≥0) :
    Summable (fun n : ℕ ↦ M * (L : ℝ) ^ n * (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have h1 : Summable (fun n : ℕ ↦ |M| * (T : ℝ) * (((L : ℝ) * (T : ℝ)) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((L : ℝ) * (T : ℝ))).mul_left (|M| * (T : ℝ))
  refine Summable.of_norm_bounded h1 fun n ↦ ?_
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg L.coe_nonneg n),
    abs_of_nonneg (pow_nonneg T.coe_nonneg (n + 1)), Nat.abs_cast]
  calc
    |M| * (L : ℝ) ^ n * (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)
        ≤ |M| * (L : ℝ) ^ n * (T : ℝ) ^ (n + 1) / (n.factorial : ℝ) := by gcongr
    _ = |M| * (T : ℝ) * (((L : ℝ) * (T : ℝ)) ^ n / (n.factorial : ℝ)) := by
      rw [mul_pow, pow_succ]; ring

/-- Pathwise solution to the additive-noise integral equation
`X t = x + ∫ s in Iic t, b (X s) ∂nnvolume + √2 • w t`, constructed as the Picard limit. -/
def additiveODESol {d : ℕ} (b : Euc d → Euc d) (x : Euc d) (w : ℝ≥0 → Euc d)
    (t : ℝ≥0) : Euc d :=
  limUnder atTop (fun n ↦ picardIter b x w n t)

private lemma tendstoUniformlyOn_picardIter {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w) (T : ℝ≥0) :
    TendstoUniformlyOn (picardIter b x w) (additiveODESol b x w) atTop (Set.Iic T) := by
  have hc0 : Continuous (fun s ↦ b (picardIter b x w 0 s)) :=
    hb.continuous.comp (continuous_picardIter hb.continuous x hw 0)
  obtain ⟨M, hM⟩ := (isCompact_Iic_nnreal T).exists_bound_of_continuousOn hc0.continuousOn
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Set.mem_Iic.mpr (by simp)))
  let u : ℕ → ℝ := fun n ↦ M * (L : ℝ) ^ n * (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hbound : ∀ n : ℕ, ∀ t ∈ Set.Iic T,
      ‖picardIter b x w (n + 1) t - picardIter b x w n t‖ ≤ u n := fun n t ht ↦
    (norm_picardIter_succ_sub_le hb x hw T (fun s hs ↦ hM s hs) n t ht).trans (by
      dsimp only [u]; gcongr; exact NNReal.coe_le_coe.mpr ht)
  have huc : UniformCauchySeqOn (picardIter b x w) atTop (Set.Iic T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp (summable_picard_bound M L T)) ε hε
    let N : ℕ := s.sup id + 1
    refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
    have hle_sum : ∀ p q : ℕ, N ≤ p → p ≤ q →
        dist (picardIter b x w q t) (picardIter b x w p t) < ε := by
      intro p q hNp hpq
      have htele : picardIter b x w q t - picardIter b x w p t =
          ∑ k ∈ Finset.Ico p q, (picardIter b x w (k + 1) t - picardIter b x w k t) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simpa [add_assoc, add_comm, add_left_comm, Nat.add_sub_of_le hpq] using
          (Finset.sum_range_sub (fun k ↦ picardIter b x w (p + k) t) (q - p)).symm
      rw [dist_eq_norm, htele]
      have hdisj : Disjoint (Finset.Ico p q) s := Finset.disjoint_left.mpr fun k hk hks ↦ by
        have hkN : N ≤ k := hNp.trans (Finset.mem_Ico.mp hk).1
        have hks' : k ≤ s.sup id := Finset.le_sup (f := id) hks
        omega
      calc
        ‖∑ k ∈ Finset.Ico p q, (picardIter b x w (k + 1) t - picardIter b x w k t)‖
            ≤ ∑ k ∈ Finset.Ico p q, ‖picardIter b x w (k + 1) t - picardIter b x w k t‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico p q, u k := Finset.sum_le_sum fun k _ ↦ hbound k t ht
        _ ≤ ‖∑ k ∈ Finset.Ico p q, u k‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ < ε := hs (Finset.Ico p q) hdisj
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact hle_sum m n hm hmn
    · exact hle_sum n m hn hnm
  refine huc.tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (huc.cauchySeq ht)
  have hlim : additiveODESol b x w t = y := hy.limUnder_eq
  simpa only [hlim] using hy

private lemma tendsto_picardIter {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w) (t : ℝ≥0) :
    Tendsto (fun n ↦ picardIter b x w n t) atTop (𝓝 (additiveODESol b x w t)) :=
  (tendstoUniformlyOn_picardIter hb x hw t).tendsto_at (Set.mem_Iic.mpr le_rfl)

/-- Continuity of the pathwise additive-noise ODE solution `additiveODESol`. -/
theorem continuous_additiveODESol {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w) :
    Continuous (additiveODESol b x w) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcontOn : ContinuousOn (additiveODESol b x w) (Set.Iic (t₀ + 1)) :=
    (tendstoUniformlyOn_picardIter hb x hw (t₀ + 1)).continuousOn
      (Eventually.of_forall fun n ↦
        (continuous_picardIter hb.continuous x hw n).continuousOn).frequently
  exact hcontOn.continuousAt (Iic_mem_nhds (lt_add_one t₀))

/-- Initial value of `additiveODESol` at `t = 0`. -/
theorem additiveODESol_zero {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w)
    (hw0 : w 0 = 0) :
    additiveODESol b x w 0 = x := by
  have ht := tendsto_picardIter hb x hw 0
  have hconst : (fun n ↦ picardIter b x w n 0) = fun _ ↦ x := by
    ext n; simp [picardIter_zero_time, hw0]
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Integral equation satisfied by `additiveODESol`. -/
theorem additiveODESol_eq {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w) (t : ℝ≥0) :
    additiveODESol b x w t =
      x + (∫ s in Set.Iic t, b (additiveODESol b x w s) ∂nnvolume) + Real.sqrt 2 • w t := by
  have htu := tendstoUniformlyOn_picardIter hb x hw t
  have hconv_lhs : Tendsto (fun n ↦ picardIter b x w (n + 1) t) atTop
      (𝓝 (additiveODESol b x w t)) :=
    (htu.tendsto_at (Set.mem_Iic.mpr le_rfl)).comp (tendsto_add_atTop_nat 1)
  have hint_conv : Tendsto (fun n ↦ ∫ s in Set.Iic t, b (picardIter b x w n s) ∂nnvolume) atTop
      (𝓝 (∫ s in Set.Iic t, b (additiveODESol b x w s) ∂nnvolume)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (((L : ℝ) + 1) * ((t : ℝ) + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp htu) δ hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hc_n : Continuous (fun s ↦ b (picardIter b x w n s)) :=
      hb.continuous.comp (continuous_picardIter hb.continuous x hw n)
    have hc_lim : Continuous (fun s ↦ b (additiveODESol b x w s)) :=
      hb.continuous.comp (continuous_additiveODESol hb x hw)
    rw [dist_eq_norm, ← integral_sub (integrableOn_Iic_nnvolume_of_continuous hc_n t)
      (integrableOn_Iic_nnvolume_of_continuous hc_lim t)]
    have hpt : ∀ s ∈ Set.Iic t,
        ‖b (picardIter b x w n s) - b (additiveODESol b x w s)‖ ≤ (L : ℝ) * δ := fun s hs ↦
      (hb.norm_sub_le _ _).trans <| by
        rw [← dist_eq_norm, dist_comm]; gcongr; exact (hN n hn s hs).le
    calc
      ‖∫ s in Set.Iic t, (b (picardIter b x w n s) - b (additiveODESol b x w s)) ∂nnvolume‖
          ≤ (L : ℝ) * δ * (nnvolume (Set.Iic t)).toReal :=
        norm_setIntegral_le_of_norm_le_const (by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top) hpt
      _ = (L : ℝ) * δ * (t : ℝ) := by rw [nnvolume_Iic, ENNReal.coe_toReal]
      _ ≤ (L : ℝ) * δ * ((t : ℝ) + 1) := by gcongr; linarith
      _ < ((L : ℝ) + 1) * δ * ((t : ℝ) + 1) := by gcongr; linarith
      _ = ε := by dsimp only [δ]; field_simp
  exact tendsto_nhds_unique hconv_lhs ((tendsto_const_nhds.add hint_conv).add tendsto_const_nhds)

/-- Pathwise uniqueness for continuous solutions to the additive-noise integral equation. -/
theorem additiveODESol_unique {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : ℝ≥0 → Euc d} (hw : Continuous w)
    {Y : ℝ≥0 → Euc d} (hY_cont : Continuous Y)
    (hY_eq : ∀ t : ℝ≥0, Y t = x + (∫ s in Set.Iic t, b (Y s) ∂nnvolume) + Real.sqrt 2 • w t) :
    ∀ t : ℝ≥0, Y t = additiveODESol b x w t := by
  intro T
  have hX_cont := continuous_additiveODESol hb x hw
  have hX_eq := additiveODESol_eq hb x hw
  obtain ⟨D, hD⟩ := (isCompact_Iic_nnreal T).exists_bound_of_continuousOn
    (f := fun s ↦ Y s - additiveODESol b x w s) (hY_cont.sub hX_cont).continuousOn
  have hD_nonneg : 0 ≤ D := (norm_nonneg _).trans (hD 0 (Set.mem_Iic.mpr (by simp)))
  have hind : ∀ n : ℕ, ∀ t ≤ T,
      ‖Y t - additiveODESol b x w t‖ ≤ D * (L : ℝ) ^ n * (t : ℝ) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hD t ht
    | succ n ih =>
      intro t ht
      have hcY : Continuous (fun s ↦ b (Y s)) := hb.continuous.comp hY_cont
      have hcX : Continuous (fun s ↦ b (additiveODESol b x w s)) := hb.continuous.comp hX_cont
      have hsub : Y t - additiveODESol b x w t =
          ∫ s in Set.Iic t, (b (Y s) - b (additiveODESol b x w s)) ∂nnvolume := by
        rw [hY_eq t, hX_eq t, integral_sub (integrableOn_Iic_nnvolume_of_continuous hcY t)
          (integrableOn_Iic_nnvolume_of_continuous hcX t)]; abel
      rw [hsub]
      calc
        ‖∫ s in Set.Iic t, (b (Y s) - b (additiveODESol b x w s)) ∂nnvolume‖
            ≤ ∫ s in Set.Iic t, ‖b (Y s) - b (additiveODESol b x w s)‖ ∂nnvolume :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic t,
              (D * (L : ℝ) ^ (n + 1) / (n.factorial : ℝ)) * (s : ℝ) ^ n ∂nnvolume :=
          setIntegral_mono_on (integrableOn_Iic_nnvolume_of_continuous (hcY.sub hcX).norm t)
            (integrableOn_Iic_nnvolume_of_continuous
              (continuous_const.mul (NNReal.continuous_coe.pow n)) t)
            measurableSet_Iic fun s hs ↦ by
              calc
                ‖b (Y s) - b (additiveODESol b x w s)‖
                    ≤ (L : ℝ) * ‖Y s - additiveODESol b x w s‖ := hb.norm_sub_le _ _
                _ ≤ (L : ℝ) * (D * (L : ℝ) ^ n * (s : ℝ) ^ n / (n.factorial : ℝ)) := by
                  gcongr; exact ih s (hs.trans ht)
                _ = (D * (L : ℝ) ^ (n + 1) / (n.factorial : ℝ)) * (s : ℝ) ^ n := by ring
        _ = (D * (L : ℝ) ^ (n + 1) / (n.factorial : ℝ)) *
              ((t : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
          rw [integral_const_mul, setIntegral_Iic_coe_pow_nnvolume]
        _ = D * (L : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; field_simp
  have hzero : Tendsto (fun n : ℕ ↦ D * (L : ℝ) ^ n * (T : ℝ) ^ n / (n.factorial : ℝ))
      atTop (𝓝 0) := by
    have h1 := (Real.summable_pow_div_factorial ((L : ℝ) * (T : ℝ))).tendsto_atTop_zero
    have h2 := h1.const_mul D
    simp only [mul_zero] at h2
    exact h2.congr fun n ↦ by rw [mul_pow]; ring
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hzero (Eventually.of_forall fun n ↦ hind n T le_rfl)))

/-! ### Canonical `d`-Dimensional Brownian Path and Strong SDE Solution -/

/-- Canonical `d`-dimensional Brownian driving path on `MultiWienerSpace (Fin d)`. -/
def wienerPath (d : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : Euc d :=
  WithLp.toLp 2 fun k ↦ multiWienerCoord k t ω

/-- Unapplied definitional characterization of `wienerPath`. -/
theorem wienerPath_def (d : ℕ) :
    wienerPath d = fun t ω ↦ WithLp.toLp 2 fun k ↦ multiWienerCoord k t ω := by rfl

/-- Evaluation of `wienerPath`. -/
@[simp]
theorem wienerPath_apply (d : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
    wienerPath d t ω = WithLp.toLp 2 fun k ↦ multiWienerCoord k t ω := by rfl

/-- The Brownian driving path starts at `0`. -/
theorem wienerPath_zero (d : ℕ) (ω : MultiWienerSpace (Fin d)) :
    wienerPath d 0 ω = 0 := by
  ext k; simp [wienerPath_apply, multiWienerCoord_zero]

/-- Every sample path of `wienerPath` is continuous. -/
theorem continuous_wienerPath (d : ℕ) (ω : MultiWienerSpace (Fin d)) :
    Continuous (fun t ↦ wienerPath d t ω) :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun k ↦ continuous_multiWienerCoord k ω)

/-- `wienerPath` is strongly adapted to `multiWienerFiltration (Fin d)`. -/
theorem stronglyAdapted_wienerPath (d : ℕ) :
    StronglyAdapted (multiWienerFiltration (Fin d)) (wienerPath d) := by
  intro t
  let : MeasurableSpace (MultiWienerSpace (Fin d)) := multiWienerFiltration (Fin d) t
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable
    (Measurable.of_eval fun k ↦ adapted_multiWienerCoord k t).stronglyMeasurable

/-- `wienerPath` is strongly predictable with respect to `multiWienerFiltration (Fin d)`. -/
theorem isStronglyPredictable_wienerPath (d : ℕ) :
    IsStronglyPredictable (multiWienerFiltration (Fin d)) (wienerPath d) :=
  (stronglyAdapted_wienerPath d).isStronglyPredictable_of_continuous (continuous_wienerPath d)

/-- Strong solution on `MultiWienerSpace (Fin d)` to the additive-noise SDE
`dX_t = b(X_t) dt + √2 dW_t`, `X_0 = x`. -/
def sdeSol (d : ℕ) (b : Euc d → Euc d) (x : Euc d) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) : Euc d :=
  additiveODESol b x (fun s ↦ wienerPath d s ω) t

/-- Unapplied definitional characterization of `sdeSol`. -/
theorem sdeSol_def (d : ℕ) (b : Euc d → Euc d) (x : Euc d) :
    sdeSol d b x = fun t ω ↦ additiveODESol b x (fun s ↦ wienerPath d s ω) t := by rfl

/-- Evaluation of `sdeSol`. -/
@[simp]
theorem sdeSol_apply (d : ℕ) (b : Euc d → Euc d) (x : Euc d) (t : ℝ≥0)
    (ω : MultiWienerSpace (Fin d)) :
    sdeSol d b x t ω = additiveODESol b x (fun s ↦ wienerPath d s ω) t := by rfl

/-- Every sample path of `sdeSol` is continuous. -/
theorem continuous_sdeSol {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d} (hb : LipschitzWith L b)
    (x : Euc d) (ω : MultiWienerSpace (Fin d)) :
    Continuous (fun t ↦ sdeSol d b x t ω) :=
  continuous_additiveODESol hb x (continuous_wienerPath d ω)

/-- `sdeSol` starts at `x` at time `0`. -/
theorem sdeSol_zero {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d} (hb : LipschitzWith L b)
    (x : Euc d) (ω : MultiWienerSpace (Fin d)) :
    sdeSol d b x 0 ω = x :=
  additiveODESol_zero hb x (continuous_wienerPath d ω) (wienerPath_zero d ω)

/-- `sdeSol` solves the additive-noise integral equation pathwise for every `ω` and `t`. -/
theorem sdeSol_eq {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d} (hb : LipschitzWith L b)
    (x : Euc d) (ω : MultiWienerSpace (Fin d)) (t : ℝ≥0) :
    sdeSol d b x t ω =
      x + (∫ s in Set.Iic t, b (sdeSol d b x s ω) ∂nnvolume) +
        Real.sqrt 2 • wienerPath d t ω :=
  additiveODESol_eq hb x (continuous_wienerPath d ω) t

/-- Pathwise uniqueness of continuous solutions to the additive-noise SDE at each `ω`. -/
theorem sdeSol_unique {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d} (hb : LipschitzWith L b)
    (x : Euc d) {Y : ℝ≥0 → MultiWienerSpace (Fin d) → Euc d} (ω : MultiWienerSpace (Fin d))
    (hY_cont : Continuous (fun t ↦ Y t ω))
    (hY_eq : ∀ t : ℝ≥0, Y t ω =
      x + (∫ s in Set.Iic t, b (Y s ω) ∂nnvolume) + Real.sqrt 2 • wienerPath d t ω) :
    ∀ t : ℝ≥0, Y t ω = sdeSol d b x t ω :=
  additiveODESol_unique hb x (continuous_wienerPath d ω) hY_cont hY_eq

private lemma isStronglyPredictable_additiveODESol {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) {w : Ω → ℝ≥0 → Euc d}
    (hw_cont : ∀ ω, Continuous (w ω))
    (hw_pred : IsStronglyPredictable ℱ (fun t ω ↦ w ω t)) :
    IsStronglyPredictable ℱ (fun t ω ↦ additiveODESol b x (w ω) t) := by
  let Xn : ℕ → ℝ≥0 → Ω → Euc d := fun n t ω ↦ picardIter b x (w ω) n t
  have hXn_pred : ∀ n : ℕ, IsStronglyPredictable ℱ (Xn n) := by
    intro n
    induction n with
    | zero =>
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact stronglyMeasurable_const.add (hw_pred.const_smul (Real.sqrt 2))
    | succ n ih =>
      have hint_pred : IsStronglyPredictable ℱ
          (fun t ω ↦ ∫ s in Set.Iic t, b (Xn n s ω) ∂nnvolume) := by
        have hcomp : IsStronglyPredictable ℱ (fun s ω ↦ b (Xn n s ω)) := by
          let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact hb.continuous.comp_stronglyMeasurable ih
        have hcoord : ∀ j : Fin d, IsStronglyPredictable ℱ
            (fun t ω ↦ (∫ s in Set.Iic t, b (Xn n s ω) ∂nnvolume).ofLp j) := by
          intro j
          have hj_pred : IsStronglyPredictable ℱ (fun s ω ↦ (b (Xn n s ω)).ofLp j) := by
            let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
            exact (EuclideanSpace.proj j).continuous.comp_stronglyMeasurable hcomp
          have heq : (fun t ω ↦ (∫ s in Set.Iic t, b (Xn n s ω) ∂nnvolume).ofLp j) =
              fun t ω ↦ ∫ s in Set.Ioc 0 t, (b (Xn n s ω)).ofLp j ∂nnvolume := by
            ext t ω
            have hint : IntegrableOn (fun s ↦ b (Xn n s ω)) (Set.Iic t) nnvolume :=
              integrableOn_Iic_nnvolume_of_continuous
                (hb.continuous.comp (continuous_picardIter hb.continuous x (hw_cont ω) n)) t
            have hcomm : (∫ s in Set.Iic t, b (Xn n s ω) ∂nnvolume).ofLp j =
                ∫ s in Set.Iic t, (b (Xn n s ω)).ofLp j ∂nnvolume :=
              (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hint).symm
            rw [hcomm, nnvolume_restrict_Iic_eq_Ioc]
          rw [heq]
          exact isStronglyPredictable_integral_Ioc hj_pred
        have hrec : (fun t ω ↦ ∫ s in Set.Iic t, b (Xn n s ω) ∂nnvolume) =
            fun t ω ↦ WithLp.toLp 2 fun j ↦
              (∫ s in Set.Iic t, b (Xn n s ω) ∂nnvolume).ofLp j := by
          ext t ω j; rfl
        rw [hrec]
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable
          (Measurable.of_eval fun j ↦ (hcoord j).measurable).stronglyMeasurable
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (stronglyMeasurable_const.add hint_pred).add (hw_pred.const_smul (Real.sqrt 2))
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact stronglyMeasurable_of_tendsto atTop hXn_pred (tendsto_pi_nhds.mpr fun p ↦
    tendsto_picardIter hb x (hw_cont p.2) p.1)

/-- `sdeSol` is strongly predictable with respect to `multiWienerFiltration (Fin d)`. -/
theorem isStronglyPredictable_sdeSol {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (x : Euc d) :
    IsStronglyPredictable (multiWienerFiltration (Fin d)) (sdeSol d b x) :=
  isStronglyPredictable_additiveODESol hb x (continuous_wienerPath d)
    (isStronglyPredictable_wienerPath d)

/-- Coordinatewise local Itô semimartingale representation of `sdeSol` on `[0, T]`. -/
theorem sdeSol_coord_ito {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d} (hb : LipschitzWith L b)
    (x : Euc d) (T : ℝ≥0) (j : Fin d) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), ∀ t ≤ T,
      (sdeSol d b x t ω).ofLp j = (sdeSol d b x 0 ω).ofLp j +
        multiLocalItoIntegral (isFilteredIndepPreBrownian_multiWiener (Fin d))
          (fun k _ _ ↦ (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)).ofLp j) t ω +
        ∫ s in Set.Iic t, (b (sdeSol d b x s ω)).ofLp j ∂nnvolume := by
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin d)
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂(multiWienerMeasure (Fin d)),
      Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ Eventually.of_forall (continuous_multiWienerCoord k)
  have hcoord_const (k : Fin d) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun _ _ ↦ (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)).ofLp j) ≡ᵐ[
          multiWienerMeasure (Fin d)]
      fun t ω ↦ (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)).ofLp j *
        (multiWienerCoord k t ω - multiWienerCoord k 0 ω) :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_const_indist (hcB k)
      stronglyMeasurable_const
  filter_upwards [ae_all_iff.mpr hcoord_const] with ω hω t _
  have hito_val :
      multiLocalItoIntegral hB
        (fun k _ _ ↦ (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)).ofLp j) t ω =
      (Real.sqrt 2 • wienerPath d t ω).ofLp j := by
    rw [multiLocalItoIntegral_apply]
    calc
      ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun _ _ ↦ (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)).ofLp j) t ω
          = ∑ k : Fin d, (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)).ofLp j *
              (multiWienerCoord k t ω - multiWienerCoord k 0 ω) :=
        Finset.sum_congr rfl fun k _ ↦ hω k t
      _ = ∑ k : Fin d, (if j = k then Real.sqrt 2 else 0) * multiWienerCoord k t ω := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [multiWienerCoord_zero, sub_zero]
        have hs : (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)).ofLp j =
            if j = k then Real.sqrt 2 else 0 := by
          change Real.sqrt 2 * (EuclideanSpace.single k (1 : ℝ)).ofLp j = _
          rw [PiLp.single_apply]
          split_ifs <;> simp
        rw [hs]
      _ = Real.sqrt 2 * multiWienerCoord j t ω := by simp [Finset.sum_ite_eq]
      _ = (Real.sqrt 2 • wienerPath d t ω).ofLp j := by simp [wienerPath_apply]
  have hint : IntegrableOn (fun s ↦ b (sdeSol d b x s ω)) (Set.Iic t) nnvolume :=
    integrableOn_Iic_nnvolume_of_continuous (hb.continuous.comp (continuous_sdeSol hb x ω)) t
  have hproj : (∫ s in Set.Iic t, b (sdeSol d b x s ω) ∂nnvolume).ofLp j =
      ∫ s in Set.Iic t, (b (sdeSol d b x s ω)).ofLp j ∂nnvolume :=
    (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hint).symm
  have hmain := congrArg (fun v : Euc d ↦ v.ofLp j) (sdeSol_eq hb x ω t)
  rw [sdeSol_zero hb x ω, hito_val, ← hproj]
  simpa [add_assoc, add_comm, add_left_comm] using hmain

/-! ### Finite- and Infinite-Horizon Feynman–Kac / Dynkin Formula -/

private def generatorVal {d : ℕ} (b : Euc d → Euc d) (γ : ℝ) (V : Euc d → ℝ) (z : Euc d) : ℝ :=
  -γ * V z + fderiv ℝ V z (b z) +
    ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) z (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)

private lemma continuous_laplacian_term {d : ℕ} {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V) :
    Continuous (fun z : Euc d ↦ ∑ k : Fin d,
      fderiv ℝ (fderiv ℝ V) z (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) := by
  refine continuous_sum_finset Finset.univ fun k _ ↦ ?_
  have hfd2 : Continuous (fun z : Euc d ↦ fderiv ℝ (fderiv ℝ V) z) :=
    ((hV.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
    ((ContinuousLinearMap.apply ℝ (Euc d →L[ℝ] ℝ) (EuclideanSpace.single k 1)).continuous.comp hfd2)

private lemma continuous_generatorVal {d : ℕ} {b : Euc d → Euc d} (hb : Continuous b)
    (γ : ℝ) {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V) :
    Continuous (generatorVal b γ V) :=
  ((continuous_const.mul hV.continuous).add
    ((hV.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply hb)).add
    (continuous_laplacian_term hV)

private lemma abs_generatorVal_le {d : ℕ} {b : Euc d → Euc d} {M_b : ℝ}
    (hb_bdd : ∀ z, ‖b z‖ ≤ M_b) (γ : ℝ) {V : Euc d → ℝ}
    {M₀ M₁ M₂ : ℝ} (hV₀ : ∀ z, |V z| ≤ M₀) (hV₁ : ∀ z, ‖fderiv ℝ V z‖ ≤ M₁)
    (hV₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ M₂) (z : Euc d) :
    |generatorVal b γ V z| ≤
      |γ| * max M₀ 0 + max M₁ 0 * max M_b 0 + (d : ℝ) * max M₂ 0 := by
  have h1 : |-γ * V z| ≤ |γ| * max M₀ 0 := by
    rw [abs_mul, abs_neg]; gcongr; exact (hV₀ z).trans (le_max_left _ _)
  have h2 : |fderiv ℝ V z (b z)| ≤ max M₁ 0 * max M_b 0 :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul
      ((hV₁ z).trans (le_max_left _ _)) ((hb_bdd z).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have h3 : |∑ k : Fin d, fderiv ℝ (fderiv ℝ V) z
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ (d : ℝ) * max M₂ 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ max M₂ 0) fun k _ ↦ ?_).trans (by simp)
    have he : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have hk := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ V) z (EuclideanSpace.single k 1))
      (EuclideanSpace.single k (1 : ℝ))).trans (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ V) z) (EuclideanSpace.single k (1 : ℝ)))
        (norm_nonneg _))
    rw [he, mul_one, mul_one] at hk
    exact hk.trans ((hV₂ z).trans (le_max_left _ _))
  dsimp only [generatorVal]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h3)).trans (by linarith)

private lemma ae_ito_discounted_sdeSol {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb : LipschitzWith L b) (γ : ℝ) {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V)
    (x : Euc d) (T : ℝ≥0) :
    let hB := isFilteredIndepPreBrownian_multiWiener (Fin d)
    let X := sdeSol d b x
    ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), ∀ t ≤ T,
      Real.exp (-γ * (t : ℝ)) * V (X t ω) - V x =
        multiLocalItoIntegral hB
          (fun k s ω' ↦ Real.exp (-γ * (s : ℝ)) *
            fderiv ℝ V (X s ω') (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))) t ω +
        ∫ s in Set.Iic t, Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume := by
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin d)
  let ℱ := multiWienerFiltration (Fin d)
  let P := multiWienerMeasure (Fin d)
  let X := sdeSol d b x
  let σ : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → Euc d :=
    fun k _ _ ↦ Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ Eventually.of_forall (continuous_multiWienerCoord k)
  have hX_pred : IsStronglyPredictable ℱ X := isStronglyPredictable_sdeSol hb x
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    Eventually.of_forall (continuous_sdeSol hb x)
  have hσ_loc : ∀ k j : Fin d, LocallyBrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j) :=
    fun k j ↦ locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hb_int : ∀ j : Fin d, ∀ᵐ ω ∂P,
      IntegrableOn (fun s ↦ (b (X s ω)).ofLp j) (Set.Iic T) nnvolume := fun j ↦
    Eventually.of_forall fun ω ↦ integrableOn_Iic_nnvolume_of_continuous
      ((EuclideanSpace.proj j).continuous.comp (hb.continuous.comp (continuous_sdeSol hb x ω))) T
  have hitoV := hB.ito_formula_contDiff_vector_predictable hcB hV hX_pred hX_cont hσ_loc hb_int
    (fun j ↦ sdeSol_coord_ito hb x T j)
  let η : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ :=
    fun k s ω ↦ fderiv ℝ V (X s ω) (σ k s ω)
  let drift : ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun s ω ↦
    fderiv ℝ V (X s ω) (b (X s ω)) +
      ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (X s ω)
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  have hdrift_eq : ∀ s ω,
      fderiv ℝ V (X s ω) (b (X s ω)) +
        (1 / 2) * ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (X s ω) (σ k s ω) (σ k s ω) =
      drift s ω := fun s ω ↦ by
    dsimp only [drift, σ]
    congr 1
    have hsum : ∑ k : Fin d,
        fderiv ℝ (fderiv ℝ V) (X s ω) (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))
          (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)) =
        2 * ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (X s ω)
          (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt (by norm_num)]
    rw [hsum]; ring
  have hη_loc : ∀ k : Fin d, LocallyBrownianIntegrable ℱ P (η k) := by
    intro k
    have hcη : Continuous (fun z : Euc d ↦
        fderiv ℝ V z (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))) :=
      (ContinuousLinearMap.apply ℝ ℝ
        (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))).continuous.comp
        (hV.fderiv_right (m := 1) (by norm_num)).continuous
    have hη_pred : IsStronglyPredictable ℱ (η k) := by
      let : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin d)) := ℱ.predictable
      exact hcη.comp_stronglyMeasurable hX_pred
    rw [locallyBrownianIntegrable_iff_nat]
    refine ⟨hη_pred, fun n ↦ Eventually.of_forall fun ω ↦ ?_⟩
    have hcm : (volume.restrict (Set.Ioc 0 (n : ℝ))).comap ((↑) : ℝ≥0 → ℝ) =
        nnvolume.restrict (Set.Ioc 0 (n : ℝ≥0)) := by
      rw [← NNReal.coe_natCast n, NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    rw [hcm]
    have hcont : Continuous (fun s ↦ η k s ω) := hcη.comp (continuous_sdeSol hb x ω)
    obtain ⟨C, hC⟩ :=
      (isCompact_Iic_nnreal (n : ℝ≥0)).exists_bound_of_continuousOn hcont.continuousOn
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 (n : ℝ≥0))) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s hs.2)
  have hA_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : MultiWienerSpace (Fin d)) ↦
      -γ * (t : ℝ)) :=
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_const.mul NNReal.continuous_coe)
  have hA_cont : ∀ᵐ _ ∂P, Continuous (fun t : ℝ≥0 ↦ -γ * (t : ℝ)) :=
    Eventually.of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe
  have hU_ad : Adapted ℱ (fun t ω ↦ V (X t ω)) := fun t ↦
    hV.continuous.measurable.comp (hX_pred.stronglyAdapted t).measurable
  have hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V (X t ω)) :=
    Eventually.of_forall fun ω ↦ hV.continuous.comp (continuous_sdeSol hb x ω)
  have ha_int : ∀ᵐ _ ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ -γ) (Set.Iic T) nnvolume :=
    Eventually.of_forall fun _ ↦ integrableOn_Iic_nnvolume_of_continuous continuous_const T
  have hb_drift_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ drift s ω) (Set.Iic T) nnvolume :=
    Eventually.of_forall fun ω ↦ integrableOn_Iic_nnvolume_of_continuous
      ((((hV.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply hb.continuous).add
        (continuous_laplacian_term hV)).comp (continuous_sdeSol hb x ω)) T
  have hA_eq : ∀ᵐ _ ∂P, ∀ t ≤ T,
      -γ * (t : ℝ) = -γ * ((0 : ℝ≥0) : ℝ) + ∫ _ in Set.Iic t, (-γ) ∂nnvolume :=
    Eventually.of_forall fun _ t _ ↦ by
      rw [setIntegral_const, Measure.real, nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul]
      simp [mul_comm]
  have hU_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      V (X t ω) = V (X 0 ω) + multiLocalItoIntegral hB η t ω +
        ∫ s in Set.Iic t, drift s ω ∂nnvolume := by
    filter_upwards [hitoV] with ω hω t ht
    have h1 := hω t ht
    have h2 : ∫ s in Set.Iic t, (fderiv ℝ V (X s ω) (b (X s ω)) +
        (1 / 2) * ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (X s ω) (σ k s ω) (σ k s ω)) ∂nnvolume =
        ∫ s in Set.Iic t, drift s ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hdrift_eq s ω
    rw [h2] at h1; linarith
  have hprod := hB.ito_formula_exp_drift_mul_multiSemimartingale_predictable hcB
    hA_pred hA_cont hU_ad hU_cont hη_loc ha_int hb_drift_int hA_eq hU_eq
  filter_upwards [hprod] with ω hω t ht
  have h1 := hω t ht
  have h0 : Real.exp (-γ * ((0 : ℝ≥0) : ℝ)) * V (X 0 ω) = V x := by
    have hx : X 0 ω = x := sdeSol_zero hb x ω
    rw [hx]; simp
  rw [h0] at h1
  simpa only [generatorVal, drift, add_assoc] using h1

private lemma stronglyMeasurable_discounted_comp {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Euc d}
    (hX_pred : IsStronglyPredictable ℱ X) (γ : ℝ) {g : Euc d → ℝ} (hg_cont : Continuous g) :
    StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      Real.exp (-γ * (s : ℝ)) * g (X s ω)) := by
  have hX_meas : StronglyMeasurable (Function.uncurry X) :=
    hX_pred.mono ℱ.predictable_le_prod
  have hexp_meas : StronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ Real.exp (-γ * (p.1 : ℝ))) :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      measurable_fst).stronglyMeasurable
  exact hexp_meas.mul (hg_cont.comp_stronglyMeasurable hX_meas)

/-- Finite-horizon Feynman–Kac / Dynkin identity for bounded `C²` functions along `sdeSol`. -/
theorem feynmanKac_finite_horizon {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb_lip : LipschitzWith L b) {M_b : ℝ} (hb_bdd : ∀ z, ‖b z‖ ≤ M_b)
    (γ : ℝ) {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V)
    {M₀ M₁ M₂ : ℝ} (hV₀ : ∀ z, |V z| ≤ M₀) (hV₁ : ∀ z, ‖fderiv ℝ V z‖ ≤ M₁)
    (hV₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ M₂)
    (T : ℝ≥0) (x : Euc d) :
    (∫ ω, Real.exp (-γ * (T : ℝ)) * V (sdeSol d b x T ω) ∂(multiWienerMeasure (Fin d))) - V x =
      ∫ ω, (∫ s in Set.Iic T, Real.exp (-γ * (s : ℝ)) *
        (-γ * V (sdeSol d b x s ω) + fderiv ℝ V (sdeSol d b x s ω) (b (sdeSol d b x s ω)) +
          ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (sdeSol d b x s ω)
            (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∂nnvolume)
        ∂(multiWienerMeasure (Fin d)) := by
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin d)
  let ℱ := multiWienerFiltration (Fin d)
  let P := multiWienerMeasure (Fin d)
  let X := sdeSol d b x
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ Eventually.of_forall (continuous_multiWienerCoord k)
  have hX_pred : IsStronglyPredictable ℱ X := isStronglyPredictable_sdeSol hb_lip x
  let H : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ :=
    fun k s ω ↦ Real.exp (-γ * (s : ℝ)) *
      fderiv ℝ V (X s ω) (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))
  have hH_bi : ∀ k : Fin d, BrownianIntegrable ℱ P (H k) := by
    intro k
    have hH_pred : IsStronglyPredictable ℱ (H k) := by
      let : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin d)) := ℱ.predictable
      have hexp : IsStronglyPredictable ℱ
          (fun (s : ℝ≥0) (_ : MultiWienerSpace (Fin d)) ↦ Real.exp (-γ * (s : ℝ))) :=
        StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
          fun _ ↦ Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
      have hfd : IsStronglyPredictable ℱ (fun s ω ↦
          fderiv ℝ V (X s ω) (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))) :=
        ((ContinuousLinearMap.apply ℝ ℝ
          (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))).continuous.comp
          (hV.fderiv_right (m := 1) (by norm_num)).continuous).comp_stronglyMeasurable hX_pred
      exact hexp.mul hfd
    refine brownianIntegrable_of_local_bound hH_pred fun T' ↦
      ⟨Real.exp (|γ| * (T' : ℝ)) * (max M₁ 0 * Real.sqrt 2), fun s hs ω ↦ ?_⟩
    have hexp_le : Real.exp (-γ * (s : ℝ)) ≤ Real.exp (|γ| * (T' : ℝ)) :=
      Real.exp_le_exp.mpr <| calc
        -γ * (s : ℝ) ≤ |γ| * (s : ℝ) := by gcongr; exact neg_le_abs γ
        _ ≤ |γ| * (T' : ℝ) := by gcongr
    have hfd_le : |fderiv ℝ V (X s ω) (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))| ≤
        max M₁ 0 * Real.sqrt 2 := by
      have hnorm : ‖Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)‖ = Real.sqrt 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), PiLp.norm_single,
          Real.norm_of_nonneg zero_le_one, mul_one]
      calc
        |fderiv ℝ V (X s ω) (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))|
            = ‖fderiv ℝ V (X s ω) (Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ))‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ V (X s ω)‖ * ‖Real.sqrt 2 • EuclideanSpace.single k (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ max M₁ 0 * Real.sqrt 2 := by rw [hnorm]; gcongr; exact (hV₁ _).trans (le_max_left _ _)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp_le hfd_le (abs_nonneg _) (Real.exp_nonneg _)
  have hindist := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hH_bi
  have hmart_zero : ∫ ω, multiLocalItoIntegral hB H T ω ∂P = 0 := by
    rw [integral_congr_ae (hindist.mono fun ω hω ↦ hω T)]
    exact hB.integral_indepMultiIto_eq_zero hcB hH_bi T
  have hmart_int : Integrable (fun ω ↦ multiLocalItoIntegral hB H T ω) P :=
    ((hB.memLp_indepMultiIto hcB hH_bi T).integrable one_le_two).congr
      (hindist.mono fun ω hω ↦ (hω T).symm)
  let C : ℝ := |γ| * max M₀ 0 + max M₁ 0 * max M_b 0 + (d : ℝ) * max M₂ 0
  have hgen_cont : Continuous (generatorVal b γ V) :=
    continuous_generatorVal hb_lip.continuous γ hV
  have hdrift_int : Integrable (fun ω ↦ ∫ s in Set.Iic T,
      Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ∫ s in Set.Iic T,
        Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume) :=
      (stronglyMeasurable_discounted_comp hX_pred γ hgen_cont).integral_prod_left
    refine Integrable.of_bound hsm.aestronglyMeasurable
      (Real.exp (|γ| * (T : ℝ)) * C * (T : ℝ)) (Eventually.of_forall fun ω ↦ ?_)
    calc
      ‖∫ s in Set.Iic T, Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume‖
          ≤ (Real.exp (|γ| * (T : ℝ)) * C) * (nnvolume (Set.Iic T)).toReal := by
        refine norm_setIntegral_le_of_norm_le_const
          (by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top) fun s hs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (Real.exp_le_exp.mpr <| calc
            -γ * (s : ℝ) ≤ |γ| * (s : ℝ) := by gcongr; exact neg_le_abs γ
            _ ≤ |γ| * (T : ℝ) := by gcongr; exact NNReal.coe_le_coe.mpr hs)
          (abs_generatorVal_le hb_bdd γ hV₀ hV₁ hV₂ _) (abs_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (|γ| * (T : ℝ)) * C * (T : ℝ) := by rw [nnvolume_Iic, ENNReal.coe_toReal]
  have hV_int : Integrable (fun ω ↦ Real.exp (-γ * (T : ℝ)) * V (X T ω)) P :=
    Integrable.of_bound
      (stronglyMeasurable_const.mul (hV.continuous.comp_stronglyMeasurable
        ((hX_pred.stronglyAdapted T).mono (ℱ.le T)))).aestronglyMeasurable
      (Real.exp (-γ * (T : ℝ)) * max M₀ 0) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr; exact (hV₀ _).trans (le_max_left _ _))
  have hae := (ae_ito_discounted_sdeSol hb_lip γ hV x T).mono fun ω hω ↦ hω T le_rfl
  calc
    (∫ ω, Real.exp (-γ * (T : ℝ)) * V (X T ω) ∂P) - V x
        = ∫ ω, (Real.exp (-γ * (T : ℝ)) * V (X T ω) - V x) ∂P := by
      rw [integral_sub hV_int (integrable_const _), integral_const]; simp [P]
    _ = ∫ ω, (multiLocalItoIntegral hB H T ω +
          ∫ s in Set.Iic T, Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume) ∂P :=
      integral_congr_ae hae
    _ = (∫ ω, multiLocalItoIntegral hB H T ω ∂P) +
          ∫ ω, (∫ s in Set.Iic T,
            Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume) ∂P :=
      integral_add hmart_int hdrift_int
    _ = ∫ ω, (∫ s in Set.Iic T,
          Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume) ∂P := by
      rw [hmart_zero, zero_add]

private lemma integrable_discounted_comp_prod {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → Euc d} (hX_pred : IsStronglyPredictable ℱ X)
    {γ : ℝ} (hγ : 0 < γ) {g : Euc d → ℝ} (hg_cont : Continuous g)
    {M_g : ℝ} (hg_bdd : ∀ z, |g z| ≤ M_g) :
    Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      Real.exp (-γ * (s : ℝ)) * g (X s ω)) (nnvolume.prod P) := by
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ max M_g 0 * Real.exp (-γ * (p.1 : ℝ)))
      (nnvolume.prod P) := by
    have h1 : Integrable (fun s : ℝ≥0 ↦ max M_g 0 * Real.exp (-γ * (s : ℝ))) nnvolume :=
      (integrable_exp_neg_mul_nnvolume hγ).const_mul (max M_g 0)
    have h2 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
    simpa only [mul_one] using h1.mul_prod h2
  refine hdom.mono' (stronglyMeasurable_discounted_comp hX_pred γ hg_cont).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  gcongr; exact (hg_bdd _).trans (le_max_left _ _)

private lemma integrable_discounted_comp_inner {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb_lip : LipschitzWith L b) {γ : ℝ} (hγ : 0 < γ)
    {g : Euc d → ℝ} (hg_cont : Continuous g) {M_g : ℝ} (hg_bdd : ∀ z, |g z| ≤ M_g)
    (x : Euc d) (ω : MultiWienerSpace (Fin d)) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) * g (sdeSol d b x s ω)) nnvolume := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) * g (sdeSol d b x s ω)) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hg_cont.comp (continuous_sdeSol hb_lip x ω))
  refine ((integrable_exp_neg_mul_nnvolume hγ).const_mul (max M_g 0)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  gcongr; exact (hg_bdd _).trans (le_max_left _ _)

private lemma integrable_discounted_comp_outer {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb_lip : LipschitzWith L b) {γ : ℝ} (hγ : 0 < γ)
    {g : Euc d → ℝ} (hg_cont : Continuous g) {M_g : ℝ} (hg_bdd : ∀ z, |g z| ≤ M_g)
    (x : Euc d) :
    Integrable (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * g (sdeSol d b x s ω) ∂nnvolume)
      (multiWienerMeasure (Fin d)) :=
  (integrable_discounted_comp_prod (isStronglyPredictable_sdeSol hb_lip x) hγ hg_cont
    hg_bdd).integral_prod_right

/-- Infinite-horizon Feynman–Kac / Dynkin identity for bounded `C²` functions along `sdeSol`. -/
theorem feynmanKac_identity {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb_lip : LipschitzWith L b) {M_b : ℝ} (hb_bdd : ∀ z, ‖b z‖ ≤ M_b)
    {γ : ℝ} (hγ : 0 < γ) {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V)
    {M₀ M₁ M₂ : ℝ} (hV₀ : ∀ z, |V z| ≤ M₀) (hV₁ : ∀ z, ‖fderiv ℝ V z‖ ≤ M₁)
    (hV₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ M₂)
    (x : Euc d) :
    (∀ ω, Integrable (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) *
      (-γ * V (sdeSol d b x s ω) + fderiv ℝ V (sdeSol d b x s ω) (b (sdeSol d b x s ω)) +
        ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (sdeSol d b x s ω)
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1))) nnvolume) ∧
    Integrable (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) *
      (-γ * V (sdeSol d b x s ω) + fderiv ℝ V (sdeSol d b x s ω) (b (sdeSol d b x s ω)) +
        ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (sdeSol d b x s ω)
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∂nnvolume)
      (multiWienerMeasure (Fin d)) ∧
    -V x = ∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) *
      (-γ * V (sdeSol d b x s ω) + fderiv ℝ V (sdeSol d b x s ω) (b (sdeSol d b x s ω)) +
        ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (sdeSol d b x s ω)
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∂nnvolume)
      ∂(multiWienerMeasure (Fin d)) := by
  let P := multiWienerMeasure (Fin d)
  let X := sdeSol d b x
  let C : ℝ := |γ| * max M₀ 0 + max M₁ 0 * max M_b 0 + (d : ℝ) * max M₂ 0
  have hgen_cont : Continuous (generatorVal b γ V) :=
    continuous_generatorVal hb_lip.continuous γ hV
  have hgen_bdd : ∀ z, |generatorVal b γ V z| ≤ C := abs_generatorVal_le hb_bdd γ hV₀ hV₁ hV₂
  have hinner : ∀ ω, Integrable
      (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω)) nnvolume :=
    integrable_discounted_comp_inner hb_lip hγ hgen_cont hgen_bdd x
  have houter : Integrable
      (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume) P :=
    integrable_discounted_comp_outer hb_lip hγ hgen_cont hgen_bdd x
  refine ⟨hinner, houter, ?_⟩
  have hlhs_tendsto : Tendsto (fun n : ℕ ↦
      (∫ ω, Real.exp (-γ * ((n : ℝ≥0) : ℝ)) * V (X (n : ℝ≥0) ω) ∂P) - V x)
      atTop (𝓝 (-V x)) := by
    have hterm : Tendsto (fun n : ℕ ↦
        ∫ ω, Real.exp (-γ * ((n : ℝ≥0) : ℝ)) * V (X (n : ℝ≥0) ω) ∂P) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ ↦ Real.exp (-γ * (n : ℝ)) * max M₀ 0) (fun n ↦ ?_) ?_
      · calc
          ‖∫ ω, Real.exp (-γ * ((n : ℝ≥0) : ℝ)) * V (X (n : ℝ≥0) ω) ∂P‖
              ≤ (Real.exp (-γ * (n : ℝ)) * max M₀ 0) * (P Set.univ).toReal :=
            norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              simp only [NNReal.coe_natCast]; gcongr; exact (hV₀ _).trans (le_max_left _ _))
          _ = Real.exp (-γ * (n : ℝ)) * max M₀ 0 := by simp [P]
      · have h1 : Tendsto (fun n : ℕ ↦ -γ * (n : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def, zero_mul] using
          (Real.tendsto_exp_atBot.comp h1).mul_const (max M₀ 0)
    simpa only [zero_sub] using hterm.sub tendsto_const_nhds
  let F : ℕ → MultiWienerSpace (Fin d) → ℝ := fun n ω ↦
    ∫ s in Set.Iic (n : ℝ≥0), Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume
  let B : ℝ := max C 0 * ∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) ∂nnvolume
  have hrhs_tendsto : Tendsto (fun n : ℕ ↦ ∫ ω, F n ω ∂P) atTop
      (𝓝 (∫ ω, (∫ s : ℝ≥0,
        Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω) ∂nnvolume) ∂P)) := by
    have hsm (n : ℕ) : StronglyMeasurable (F n) :=
      (stronglyMeasurable_discounted_comp (isStronglyPredictable_sdeSol hb_lip x) γ
        hgen_cont).integral_prod_left
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (hsm n).aestronglyMeasurable) (integrable_const B)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · have hdom : Integrable (fun s : ℝ≥0 ↦ max C 0 * Real.exp (-γ * (s : ℝ))) nnvolume :=
        (integrable_exp_neg_mul_nnvolume hγ).const_mul (max C 0)
      calc
        ‖F n ω‖ ≤ ∫ s in Set.Iic (n : ℝ≥0),
            ‖Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω)‖ ∂nnvolume :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Iic (n : ℝ≥0), max C 0 * Real.exp (-γ * (s : ℝ)) ∂nnvolume :=
          setIntegral_mono_on (hinner ω).norm.integrableOn hdom.integrableOn measurableSet_Iic
            fun s _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
              gcongr; exact (hgen_bdd _).trans (le_max_left _ _)
        _ ≤ ∫ s : ℝ≥0, max C 0 * Real.exp (-γ * (s : ℝ)) ∂nnvolume :=
          setIntegral_le_integral hdom (Eventually.of_forall fun _ ↦ by positivity)
        _ = B := integral_const_mul _ _
    · have hrew : (fun n : ℕ ↦ F n ω) = fun n : ℕ ↦
          ∫ s : ℝ≥0, (Set.Iic (n : ℝ≥0)).indicator
            (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω)) s ∂nnvolume := by
        ext n; exact (integral_indicator measurableSet_Iic).symm
      rw [hrew]
      refine tendsto_integral_of_dominated_convergence
        (fun s : ℝ≥0 ↦ max C 0 * Real.exp (-γ * (s : ℝ)))
        (fun n ↦ (hinner ω).aestronglyMeasurable.indicator measurableSet_Iic)
        ((integrable_exp_neg_mul_nnvolume hγ).const_mul (max C 0))
        (fun n ↦ Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
      · by_cases hs : s ∈ Set.Iic (n : ℝ≥0)
        · rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _), mul_comm]
          gcongr; exact (hgen_bdd _).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hs, norm_zero]; positivity
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (s : ℝ)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hsn : s ∈ Set.Iic (n : ℝ≥0) := by
          change (s : ℝ) ≤ (n : ℝ); exact hN.trans (Nat.cast_le.mpr hn)
        exact (Set.indicator_of_mem hsn
          (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) * generatorVal b γ V (X s ω))).symm
  have heq : (fun n : ℕ ↦
      (∫ ω, Real.exp (-γ * ((n : ℝ≥0) : ℝ)) * V (X (n : ℝ≥0) ω) ∂P) - V x) =
      fun n : ℕ ↦ ∫ ω, F n ω ∂P := by
    ext n; exact feynmanKac_finite_horizon hb_lip hb_bdd γ hV hV₀ hV₁ hV₂ (n : ℝ≥0) x
  rw [heq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

/-- Comparison corollary of `feynmanKac_identity`: a pointwise PDE supersolution bound yields an
upper bound on `V x` by the discounted running-cost expectation. -/
theorem feynmanKac_le_of_pde_le {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb_lip : LipschitzWith L b) {M_b : ℝ} (hb_bdd : ∀ z, ‖b z‖ ≤ M_b)
    {γ : ℝ} (hγ : 0 < γ) {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V)
    {M₀ M₁ M₂ : ℝ} (hV₀ : ∀ z, |V z| ≤ M₀) (hV₁ : ∀ z, ‖fderiv ℝ V z‖ ≤ M₁)
    (hV₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ M₂)
    {r : Euc d → ℝ} (hr_cont : Continuous r) {M_r : ℝ} (hr_bdd : ∀ z, |r z| ≤ M_r)
    (hpde : ∀ z : Euc d, -γ * V z + fderiv ℝ V z (b z) +
      ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) z
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) + r z ≥ 0)
    (x : Euc d) :
    V x ≤ ∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * r (sdeSol d b x s ω) ∂nnvolume)
      ∂(multiWienerMeasure (Fin d)) := by
  obtain ⟨hinner, houter, hfk⟩ := feynmanKac_identity hb_lip hb_bdd hγ hV hV₀ hV₁ hV₂ x
  have hr_inner : ∀ ω, Integrable
      (fun s : ℝ≥0 ↦ Real.exp (-γ * (s : ℝ)) * (-r (sdeSol d b x s ω))) nnvolume := fun ω ↦
    integrable_discounted_comp_inner hb_lip hγ hr_cont.neg
      (fun z ↦ by simpa [abs_neg] using hr_bdd z) x ω
  have hr_outer : Integrable
      (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * (-r (sdeSol d b x s ω)) ∂nnvolume)
      (multiWienerMeasure (Fin d)) :=
    integrable_discounted_comp_outer hb_lip hγ hr_cont.neg
      (fun z ↦ by simpa [abs_neg] using hr_bdd z) x
  have hle :
      (∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * (-r (sdeSol d b x s ω)) ∂nnvolume)
        ∂(multiWienerMeasure (Fin d))) ≤
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) *
        (-γ * V (sdeSol d b x s ω) + fderiv ℝ V (sdeSol d b x s ω) (b (sdeSol d b x s ω)) +
          ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (sdeSol d b x s ω)
            (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∂nnvolume)
        ∂(multiWienerMeasure (Fin d)) :=
    integral_mono hr_outer houter fun ω ↦ integral_mono (hr_inner ω) (hinner ω) fun s ↦
      mul_le_mul_of_nonneg_left (by linarith [hpde (sdeSol d b x s ω)]) (Real.exp_nonneg _)
  have hneg :
      (∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * (-r (sdeSol d b x s ω)) ∂nnvolume)
        ∂(multiWienerMeasure (Fin d))) =
      -(∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * r (sdeSol d b x s ω) ∂nnvolume)
        ∂(multiWienerMeasure (Fin d))) := by
    simp only [mul_neg, integral_neg]
  rw [← hfk, hneg] at hle
  linarith

/-- Probabilistic representation corollary of `feynmanKac_identity`: a pointwise PDE solution
equals its infinite-horizon discounted running-cost expectation. -/
theorem feynmanKac_eq_of_pde_eq {d : ℕ} {L : ℝ≥0} {b : Euc d → Euc d}
    (hb_lip : LipschitzWith L b) {M_b : ℝ} (hb_bdd : ∀ z, ‖b z‖ ≤ M_b)
    {γ : ℝ} (hγ : 0 < γ) {V : Euc d → ℝ} (hV : ContDiff ℝ 2 V)
    {M₀ M₁ M₂ : ℝ} (hV₀ : ∀ z, |V z| ≤ M₀) (hV₁ : ∀ z, ‖fderiv ℝ V z‖ ≤ M₁)
    (hV₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ M₂)
    {r : Euc d → ℝ}
    (hpde : ∀ z : Euc d, -γ * V z + fderiv ℝ V z (b z) +
      ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) z
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) + r z = 0)
    (x : Euc d) :
    V x = ∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) * r (sdeSol d b x s ω) ∂nnvolume)
      ∂(multiWienerMeasure (Fin d)) := by
  obtain ⟨_, _, hfk⟩ := feynmanKac_identity hb_lip hb_bdd hγ hV hV₀ hV₁ hV₂ x
  have hpt : ∀ (ω : MultiWienerSpace (Fin d)) (s : ℝ≥0),
      Real.exp (-γ * (s : ℝ)) *
        (-γ * V (sdeSol d b x s ω) + fderiv ℝ V (sdeSol d b x s ω) (b (sdeSol d b x s ω)) +
          ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (sdeSol d b x s ω)
            (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) =
      -(Real.exp (-γ * (s : ℝ)) * r (sdeSol d b x s ω)) := fun ω s ↦ by
    have h0 : -γ * V (sdeSol d b x s ω) + fderiv ℝ V (sdeSol d b x s ω) (b (sdeSol d b x s ω)) +
        ∑ k : Fin d, fderiv ℝ (fderiv ℝ V) (sdeSol d b x s ω)
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = -r (sdeSol d b x s ω) := by
      linarith [hpde (sdeSol d b x s ω)]
    rw [h0, mul_neg]
  simp only [hpt, integral_neg] at hfk
  linarith

/-! ### Control Formulation and Definition 2 (`def:adm_fd`) -/

/-- Closed-loop drift `x ↦ f(x) + g(x) u(x)` associated with a feedback control `u`. -/
def controlledDrift {d m : ℕ} (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) (x : Euc d) : Euc d :=
  f x + WithLp.toLp 2 ((g x).mulVec (u x))

/-- Unapplied definitional characterization of `controlledDrift`. -/
theorem controlledDrift_def {d m : ℕ} (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) :
    controlledDrift f g u = fun x ↦ f x + WithLp.toLp 2 ((g x).mulVec (u x)) := by rfl

/-- Evaluation of `controlledDrift`. -/
@[simp]
theorem controlledDrift_apply {d m : ℕ} (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) (x : Euc d) :
    controlledDrift f g u x = f x + WithLp.toLp 2 ((g x).mulVec (u x)) := by rfl

/-- Infinite-horizon discounted quadratic cost functional along a state process `X`. -/
def costFunctional {d m : ℕ} (γ : ℝ) (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) (X : ℝ≥0 → MultiWienerSpace (Fin d) → Euc d) : ℝ :=
  ∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) *
    (ℓ (X s ω) + dotProduct (u (X s ω)) (R.mulVec (u (X s ω)))) ∂nnvolume)
    ∂(multiWienerMeasure (Fin d))

/-- Unapplied definitional characterization of `costFunctional`. -/
theorem costFunctional_def {d m : ℕ} (γ : ℝ) (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) :
    costFunctional γ ℓ R u = fun X ↦
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) *
        (ℓ (X s ω) + dotProduct (u (X s ω)) (R.mulVec (u (X s ω)))) ∂nnvolume)
        ∂(multiWienerMeasure (Fin d)) := by rfl

/-- Evaluation of `costFunctional`. -/
@[simp]
theorem costFunctional_apply {d m : ℕ} (γ : ℝ) (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) (X : ℝ≥0 → MultiWienerSpace (Fin d) → Euc d) :
    costFunctional γ ℓ R u X =
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-γ * (s : ℝ)) *
        (ℓ (X s ω) + dotProduct (u (X s ω)) (R.mulVec (u (X s ω)))) ∂nnvolume)
        ∂(multiWienerMeasure (Fin d)) := by rfl

/-- Definition 2 (`def:adm_fd`): admissibility of a feedback control `u : ℝᵈ → ℝᵐ`.
A feedback control `u` is admissible if (i) `u` is continuous, and (ii) on every complete,
null-set-augmented, right-continuous filtered probability space `(Ω, mΩ, ℱ, P)` carrying an
a.s. continuous `d`-dimensional Brownian motion `W`, for every initial state `x ∈ ℝᵈ` there
exists a `P`-a.s. continuous, strongly progressively measurable strong solution `X` to the
closed-loop SDE `dX_t = (f(X_t) + g(X_t) u(X_t)) dt + √2 dW_t`, `X_0 = x`, unique up to
indistinguishability, whose discounted running cost is jointly integrable on `ℝ≥0 × Ω`. -/
def IsAdmissibleFeedbackControl.{u} {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) : Prop :=
  Continuous u ∧
  ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω),
    P.IsComplete → ℱ.IsComplete P → ℱ.IsRightContinuous →
    ∀ (W : Fin d → ℝ≥0 → Ω → ℝ),
      IsFilteredIndepPreBrownian ℱ W P →
      (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) →
      ∀ x : Euc d, ∃ X : ℝ≥0 → Ω → Euc d,
        ((∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
          IsStronglyProgressive ℱ X ∧
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = x +
            (∫ s in Set.Iic t, controlledDrift f g u (X s ω) ∂nnvolume) +
            Real.sqrt 2 • (WithLp.toLp 2 fun k ↦ W k t ω)) ∧
        (∀ Y : ℝ≥0 → Ω → Euc d,
          ((∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
            IsStronglyProgressive ℱ Y ∧
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = x +
              (∫ s in Set.Iic t, controlledDrift f g u (Y s ω) ∂nnvolume) +
              Real.sqrt 2 • (WithLp.toLp 2 fun k ↦ W k t ω)) →
          Y ≡ᵐ[P] X) ∧
        Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
          Real.exp (-γ * (s : ℝ)) *
            (ℓ (X s ω) + dotProduct (u (X s ω)) (R.mulVec (u (X s ω)))))
          (nnvolume.prod P)

/-- Characterization of `IsAdmissibleFeedbackControl`. -/
theorem isAdmissibleFeedbackControl_iff.{u} {d m : ℕ} (γ : ℝ)
    (f : Euc d → Euc d) (g : Euc d → Matrix (Fin d) (Fin m) ℝ)
    (ℓ : Euc d → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u : Euc d → Fin m → ℝ) :
    IsAdmissibleFeedbackControl.{u} γ f g ℓ R u ↔
      Continuous u ∧
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω),
        P.IsComplete → ℱ.IsComplete P → ℱ.IsRightContinuous →
        ∀ (W : Fin d → ℝ≥0 → Ω → ℝ),
          IsFilteredIndepPreBrownian ℱ W P →
          (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) →
          ∀ x : Euc d, ∃ X : ℝ≥0 → Ω → Euc d,
            ((∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
              IsStronglyProgressive ℱ X ∧
              ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = x +
                (∫ s in Set.Iic t, controlledDrift f g u (X s ω) ∂nnvolume) +
                Real.sqrt 2 • (WithLp.toLp 2 fun k ↦ W k t ω)) ∧
            (∀ Y : ℝ≥0 → Ω → Euc d,
              ((∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
                IsStronglyProgressive ℱ Y ∧
                ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = x +
                  (∫ s in Set.Iic t, controlledDrift f g u (Y s ω) ∂nnvolume) +
                  Real.sqrt 2 • (WithLp.toLp 2 fun k ↦ W k t ω)) →
              Y ≡ᵐ[P] X) ∧
            Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
              Real.exp (-γ * (s : ℝ)) *
                (ℓ (X s ω) + dotProduct (u (X s ω)) (R.mulVec (u (X s ω)))))
              (nnvolume.prod P) := by rfl

private lemma norm_toLp_le_sum_abs {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin d, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i ↦ |v i|) fun _ _ ↦ abs_nonneg _

/-- Global Lipschitz continuity of `controlledDrift f g u` when `f`, `g`, `u` are Lipschitz and
`g`, `u` are bounded. -/
theorem exists_lipschitzWith_controlledDrift {d m : ℕ}
    {L_f L_g L_u : ℝ≥0} {M_g M_u : ℝ}
    {f : Euc d → Euc d} {g : Euc d → Matrix (Fin d) (Fin m) ℝ} {u : Euc d → Fin m → ℝ}
    (hf_lip : LipschitzWith L_f f)
    (hg_lip : ∀ i j, LipschitzWith L_g (fun z ↦ g z i j))
    (hg_bdd : ∀ i j z, |g z i j| ≤ M_g)
    (hu_lip : ∀ j, LipschitzWith L_u (fun z ↦ u z j))
    (hu_bdd : ∀ j z, |u z j| ≤ M_u) :
    ∃ L : ℝ≥0, LipschitzWith L (controlledDrift f g u) := by
  let Mg : ℝ≥0 := Real.toNNReal (max M_g 0)
  let Mu : ℝ≥0 := Real.toNNReal (max M_u 0)
  let L_gu : ℝ≥0 := (d : ℝ≥0) * (m : ℝ≥0) * (L_g * Mu + Mg * L_u)
  refine ⟨L_f + L_gu, LipschitzWith.of_dist_le_mul fun z z' ↦ ?_⟩
  have hMg : (Mg : ℝ) = max M_g 0 := Real.coe_toNNReal _ (le_max_right _ _)
  have hMu : (Mu : ℝ) = max M_u 0 := Real.coe_toNNReal _ (le_max_right _ _)
  have hgu : ‖WithLp.toLp 2 ((g z).mulVec (u z)) - WithLp.toLp 2 ((g z').mulVec (u z'))‖ ≤
      (L_gu : ℝ) * dist z z' := by
    change ‖WithLp.toLp 2 ((g z).mulVec (u z) - (g z').mulVec (u z'))‖ ≤ _
    refine (norm_toLp_le_sum_abs _).trans ?_
    have hrow : ∀ i : Fin d, |((g z).mulVec (u z) - (g z').mulVec (u z')) i| ≤
        (m : ℝ) * ((L_g : ℝ) * (Mu : ℝ) + (Mg : ℝ) * (L_u : ℝ)) * dist z z' := fun i ↦ by
      have hcoord : ((g z).mulVec (u z) - (g z').mulVec (u z')) i =
          ∑ j : Fin m, (g z i j * u z j - g z' i j * u z' j) := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
      rw [hcoord]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin m ↦
        ((L_g : ℝ) * (Mu : ℝ) + (Mg : ℝ) * (L_u : ℝ)) * dist z z') fun j _ ↦ ?_).trans
        (by simp [mul_assoc])
      have hdecomp : g z i j * u z j - g z' i j * u z' j =
          (g z i j - g z' i j) * u z j + g z' i j * (u z j - u z' j) := by ring
      rw [hdecomp]
      have h1 : |g z i j - g z' i j| ≤ (L_g : ℝ) * dist z z' := by
        simpa [Real.dist_eq] using (hg_lip i j).dist_le_mul z z'
      have h2 : |u z j - u z' j| ≤ (L_u : ℝ) * dist z z' := by
        simpa [Real.dist_eq] using (hu_lip j).dist_le_mul z z'
      have h3 : |u z j| ≤ (Mu : ℝ) := by rw [hMu]; exact (hu_bdd j z).trans (le_max_left _ _)
      have h4 : |g z' i j| ≤ (Mg : ℝ) := by rw [hMg]; exact (hg_bdd i j z').trans (le_max_left _ _)
      calc
        |(g z i j - g z' i j) * u z j + g z' i j * (u z j - u z' j)|
            ≤ |g z i j - g z' i j| * |u z j| + |g z' i j| * |u z j - u z' j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ((L_g : ℝ) * dist z z') * (Mu : ℝ) + (Mg : ℝ) * ((L_u : ℝ) * dist z z') :=
          add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (by positivity))
            (mul_le_mul h4 h2 (abs_nonneg _) (by positivity))
        _ = ((L_g : ℝ) * (Mu : ℝ) + (Mg : ℝ) * (L_u : ℝ)) * dist z z' := by ring
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans (by simp [L_gu, mul_assoc])
  have hf_dist : ‖f z - f z'‖ ≤ (L_f : ℝ) * dist z z' := by
    simpa [dist_eq_norm] using hf_lip.dist_le_mul z z'
  rw [dist_eq_norm, controlledDrift_apply, controlledDrift_apply]
  have hsplit : (f z + WithLp.toLp 2 ((g z).mulVec (u z))) -
      (f z' + WithLp.toLp 2 ((g z').mulVec (u z'))) =
      (f z - f z') + (WithLp.toLp 2 ((g z).mulVec (u z)) -
        WithLp.toLp 2 ((g z').mulVec (u z'))) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans <| (add_le_add hf_dist hgu).trans (by push_cast; ring_nf; rfl)

/-- Global boundedness of `controlledDrift f g u` when `f`, `g`, `u` are bounded. -/
theorem exists_norm_le_controlledDrift {d m : ℕ} {M_f M_g M_u : ℝ}
    {f : Euc d → Euc d} {g : Euc d → Matrix (Fin d) (Fin m) ℝ} {u : Euc d → Fin m → ℝ}
    (hf_bdd : ∀ z, ‖f z‖ ≤ M_f)
    (hg_bdd : ∀ i j z, |g z i j| ≤ M_g)
    (hu_bdd : ∀ j z, |u z j| ≤ M_u) :
    ∃ M : ℝ, ∀ z, ‖controlledDrift f g u z‖ ≤ M := by
  refine ⟨max M_f 0 + (d : ℝ) * (m : ℝ) * max M_g 0 * max M_u 0, fun z ↦ ?_⟩
  rw [controlledDrift_apply]
  have hgu : ‖WithLp.toLp 2 ((g z).mulVec (u z))‖ ≤ (d : ℝ) * (m : ℝ) * max M_g 0 * max M_u 0 := by
    refine (norm_toLp_le_sum_abs _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (m : ℝ) * max M_g 0 * max M_u 0)
      fun i _ ↦ ?_).trans (by simp [mul_assoc])
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ : Fin m ↦ max M_g 0 * max M_u 0) fun j _ ↦ ?_).trans
        (by simp [mul_assoc])
    rw [abs_mul]
    exact mul_le_mul ((hg_bdd i j z).trans (le_max_left _ _))
      ((hu_bdd j z).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  exact (norm_add_le _ _).trans (add_le_add ((hf_bdd z).trans (le_max_left _ _)) hgu)

/-- Globally bounded Lipschitz feedback controls are admissible in the sense of Definition 2
(`def:adm_fd`), with Picard iteration on good Brownian paths providing the pathwise-unique
strongly progressive strong solution for every initial state. -/
theorem isAdmissibleFeedbackControl_of_bounded_lipschitz.{u} {d m : ℕ}
    {γ : ℝ} (hγ : 0 < γ)
    {L_f L_g L_u : ℝ≥0} {M_g M_u M_ℓ : ℝ}
    {f : Euc d → Euc d} {g : Euc d → Matrix (Fin d) (Fin m) ℝ}
    {ℓ : Euc d → ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {u : Euc d → Fin m → ℝ}
    (hf_lip : LipschitzWith L_f f)
    (hg_lip : ∀ i j, LipschitzWith L_g (fun z ↦ g z i j))
    (hg_bdd : ∀ i j z, |g z i j| ≤ M_g)
    (hu_lip : ∀ j, LipschitzWith L_u (fun z ↦ u z j))
    (hu_bdd : ∀ j z, |u z j| ≤ M_u)
    (hℓ_cont : Continuous ℓ) (hℓ_bdd : ∀ z, |ℓ z| ≤ M_ℓ) :
    IsAdmissibleFeedbackControl.{u} γ f g ℓ R u := by
  have hu_cont : Continuous u := continuous_pi fun j ↦ (hu_lip j).continuous
  obtain ⟨L_b, hb_lip⟩ := exists_lipschitzWith_controlledDrift hf_lip hg_lip hg_bdd hu_lip hu_bdd
  let b := controlledDrift f g u
  let r : Euc d → ℝ := fun z ↦ ℓ z + dotProduct (u z) (R.mulVec (u z))
  have hr_cont : Continuous r := hℓ_cont.add (continuous_sum_finset Finset.univ fun j _ ↦
    (hu_lip j).continuous.mul (continuous_sum_finset Finset.univ fun k _ ↦
      continuous_const.mul (hu_lip k).continuous))
  let M_r : ℝ := max M_ℓ 0 + ∑ j : Fin m, ∑ k : Fin m, |R j k| * (max M_u 0) ^ 2
  have hr_bdd : ∀ z, |r z| ≤ M_r := fun z ↦ by
    have hquad : |dotProduct (u z) (R.mulVec (u z))| ≤
        ∑ j : Fin m, ∑ k : Fin m, |R j k| * (max M_u 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      have hinner : |∑ k : Fin m, R j k * u z k| ≤ ∑ k : Fin m, |R j k| * max M_u 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; gcongr; exact (hu_bdd k z).trans (le_max_left _ _)
      refine (mul_le_mul ((hu_bdd j z).trans (le_max_left _ _)) hinner
        (abs_nonneg _) (le_max_right _ _)).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact (abs_add_le _ _).trans (add_le_add ((hℓ_bdd z).trans (le_max_left _ _)) hquad)
  refine ⟨hu_cont, fun {Ω mΩ} ℱ P _ hℱ_comp _ W hW hW_cont x ↦ ?_⟩
  classical
  have := hW.isProbabilityMeasure
  let G : Set Ω := {ω | ∀ k : Fin d, Continuous (fun t ↦ W k t ω) ∧ W k 0 ω = 0}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := ae_all_iff.mpr fun k ↦
    (hW_cont k).and (hW.coord_isFilteredPreBrownianReal k).eval_zero_ae_eq_zero
  have hG_meas : ∀ t : ℝ≥0, MeasurableSet[ℱ t] G := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact (hℱ_comp.measurableSet_of_null (ae_iff.mp hG_ae) t).of_compl
  let w : Ω → ℝ≥0 → Euc d := fun ω t ↦ if ω ∈ G then WithLp.toLp 2 fun k ↦ W k t ω else 0
  have hw_cont : ∀ ω, Continuous (w ω) := fun ω ↦ by
    by_cases hω : ω ∈ G
    · rw [show w ω = fun t ↦ WithLp.toLp 2 fun k ↦ W k t ω from
        funext fun t ↦ by simp only [w, hω, ite_true]]
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
        (continuous_pi fun k ↦ (hω k).1)
    · rw [show w ω = fun _ ↦ 0 from funext fun t ↦ by simp only [w, hω, ite_false]]
      exact continuous_const
  have hw_adapted : StronglyAdapted ℱ (fun t ω ↦ w ω t) := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    have hbase : StronglyMeasurable (fun ω ↦ WithLp.toLp 2 (fun k ↦ W k t ω)) :=
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable
        (Measurable.of_eval fun k ↦ hW.2.2.1 k t).stronglyMeasurable
    have heq : (fun ω ↦ w ω t) = G.indicator (fun ω ↦ WithLp.toLp 2 fun k ↦ W k t ω) := by
      ext ω; by_cases hω : ω ∈ G <;> simp [w, hω]
    change StronglyMeasurable (fun ω ↦ w ω t)
    rw [heq]; exact hbase.indicator (hG_meas t)
  let X : ℝ≥0 → Ω → Euc d := fun t ω ↦ additiveODESol b x (w ω) t
  have hX_pred : IsStronglyPredictable ℱ X := isStronglyPredictable_additiveODESol hb_lip x
    hw_cont (hw_adapted.isStronglyPredictable_of_continuous hw_cont)
  refine ⟨X, ⟨Eventually.of_forall fun ω ↦ continuous_additiveODESol hb_lip x (hw_cont ω),
    hX_pred.isStronglyProgressive, ?_⟩, fun Y ⟨hY_cont, _, hY_eq⟩ ↦ ?_,
    integrable_discounted_comp_prod hX_pred hγ hr_cont hr_bdd⟩
  · filter_upwards [hG_ae] with ω hω t
    simpa only [X, w, hω, ite_true] using additiveODESol_eq hb_lip x (hw_cont ω) t
  · filter_upwards [hG_ae, hY_cont, hY_eq] with ω hω hYc hYe t
    refine additiveODESol_unique hb_lip x (hw_cont ω) hYc (fun s ↦ ?_) t
    simpa only [w, hω, ite_true] using hYe s

/-- Non-vacuity of the usual filtered Brownian space hypotheses in Definition 2 (`def:adm_fd`):
in any universe `Type u`, there exists a complete probability space `(Ω, mΩ, P)` with a
`P`-complete, right-continuous filtration `ℱ` carrying an a.s. continuous `d`-dimensional
filtered Brownian motion `W`. -/
theorem exists_usualFilteredBrownianSpace.{u} (d : ℕ) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (W : Fin d → ℝ≥0 → Ω → ℝ),
      P.IsComplete ∧ ℱ.IsComplete P ∧ ℱ.IsRightContinuous ∧
        IsFilteredIndepPreBrownian ℱ W P ∧ (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) := by
  let Ω₀ := MultiWienerSpace (Fin d); let P₀ := multiWienerMeasure (Fin d)
  let ℱ₀ := multiWienerFiltration (Fin d); let hW₀ := isFilteredIndepPreBrownian_multiWiener (Fin d)
  let Ω₁ := NullMeasurableSpace Ω₀ P₀; let P₁ : Measure Ω₁ := P₀.completion
  let ℱ_null : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁) := ℱ₀.nullAugment P₀
  let ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁) := ℱ_null.rightCont
  let W₁ : Fin d → ℝ≥0 → Ω₁ → ℝ := fun k t ω ↦ multiWienerCoord k t ω
  have hP₁_prob : IsProbabilityMeasure P₁ :=
    ⟨(Measure.completion_apply P₀ Set.univ).trans measure_univ⟩
  have hℱ₁_comp : ℱ₁.IsComplete P₁ := ⟨fun s hs t ↦ Filtration.le_rightCont ℱ_null t _
    (ℱ₀.measurableSet_nullAugment_of_null P₀ t (show P₀ s = 0 from hs))⟩
  have hℱ₁_rc : ℱ₁.IsRightContinuous := inferInstance
  have hW₁_null : IsFilteredIndepPreBrownian ℱ_null W₁ P₁ := by
    refine ⟨hP₁_prob, fun i ↦ ⟨fun I ↦ ((hW₀.2.1 i).hasLaw I).completion⟩,
      fun i t ↦ (hW₀.2.2.1 i t).mono (ℱ₀.le_nullAugment P₀ t) le_rfl, fun s t hst ↦ ⟨?_, ?_⟩⟩
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S E hE
      have hcoe (A : Set Ω₁) : P₁ A = P₀ A := Measure.completion_apply P₀ A
      simp_rw [hcoe]
      exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hW₀.2.2.2 hst).1 S hE
    · have hind : Indep (MeasurableSpace.comap (fun ω i ↦ multiWienerCoord i t ω -
          multiWienerCoord i s ω) inferInstance) (ℱ_null s) P₀ := by
        rw [show ℱ_null s = eventuallyMeasurableSpace (ℱ₀ s) (ae P₀) from
          ℱ₀.nullAugment_apply P₀ s]
        exact (hW₀.2.2.2 hst).2.eventuallyMeasurableSpace_right
      exact indep_completion_iff.mpr hind
  have hW₁ : IsFilteredIndepPreBrownian ℱ₁ W₁ P₁ := hW₁_null.rightCont fun i _ ↦
    .of_forall fun ω ↦ (continuous_multiWienerCoord i ω).continuousAt.continuousWithinAt
  let Ω := ULift.{u, 0} Ω₁; let e : Ω ≃ᵐ Ω₁ := MeasurableEquiv.ulift.{0, u}
  let P : Measure Ω := P₁.map e.symm
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ (ℱ₁ t).comap e
      mono' := fun _ _ hst ↦ MeasurableSpace.comap_mono (ℱ₁.mono hst)
      le' := fun t ↦ (MeasurableSpace.comap_mono (ℱ₁.le t)).trans e.measurable.comap_le }
  let W : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ W₁ i t (e ω)
  have hP_pre : ∀ A : Set Ω₁, P (e ⁻¹' A) = P₁ A := fun A ↦ by rw [e.symm.map_apply]; rfl
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [← Set.preimage_univ (f := e), hP_pre, measure_univ]⟩
  have hP_comp : P.IsComplete := ⟨fun s hs ↦ by
    have hm₁ := (Measure.completion.isComplete P₀).out _ ((e.symm.map_apply s).symm.trans hs)
    rw [show s = e ⁻¹' (e.symm ⁻¹' s) by ext ω; simp only [Set.mem_preimage, e.symm_apply_apply]]
    exact hm₁.preimage e.measurable⟩
  have hℱ_comp : ℱ.IsComplete P := ⟨fun s hs t ↦ ⟨e.symm ⁻¹' s,
    hℱ₁_comp.measurableSet_of_null ((e.symm.map_apply s).symm.trans hs) t,
    by ext ω; simp only [Set.mem_preimage, e.symm_apply_apply]⟩⟩
  have hℱ_rc : ℱ.IsRightContinuous := ⟨fun t s hs ↦ by
    change MeasurableSet[ℱ.rightCont t] s at hs
    rw [Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf] at hs
    have hm₁ : MeasurableSet[ℱ₁.rightCont t] (e.symm ⁻¹' s) := by
      rw [Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf]
      intro j; rw [MeasurableSpace.measurableSet_iInf]; intro hj
      have hsj := hs j; rw [MeasurableSpace.measurableSet_iInf] at hsj
      obtain ⟨B, hB, hBs⟩ := hsj hj
      rwa [show B = e.symm ⁻¹' s by ext ω₁; rw [← hBs]; rfl] at hB
    exact ⟨e.symm ⁻¹' s, hℱ₁_rc.measurableSet hm₁, by ext ω; rfl⟩⟩
  refine ⟨Ω, inferInstance, ℱ, P, W, hP_comp, hℱ_comp, hℱ_rc, ⟨hP_prob, fun i ↦ ⟨fun I ↦ ?_⟩,
    fun i t ↦ (hW₁.2.2.1 i t).comp (comap_measurable e), fun s t hst ↦ ⟨?_, ?_⟩⟩,
    fun i ↦ .of_forall fun ω ↦ continuous_multiWienerCoord i (e ω)⟩
  · have hm : Measurable (fun ω₁ (t : I) ↦ W₁ i t ω₁) := measurable_pi_iff.mpr fun t ↦
      (hW₁.2.2.1 i ↑t).mono (ℱ₁.le ↑t) le_rfl
    refine ⟨(hm.comp e.measurable).aemeasurable, ?_⟩
    have hfun : (fun ω ↦ I.restrict fun x ↦ W i x ω) = (fun ω₁ (t : I) ↦ W₁ i t ω₁) ∘ e := rfl
    rw [hfun, ← Measure.map_map hm e.measurable, Measure.map_map e.measurable e.symm.measurable,
      e.self_comp_symm, Measure.map_id]
    exact ((hW₁.2.1 i).hasLaw I).map_eq
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S E hE
    have hinter : (⋂ i ∈ S, (fun ω ↦ W i t ω - W i s ω) ⁻¹' E i) =
        e ⁻¹' (⋂ i ∈ S, (fun ω₁ ↦ W₁ i t ω₁ - W₁ i s ω₁) ⁻¹' E i) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, W]
    have hmem (i : Fin d) : (fun ω ↦ W i t ω - W i s ω) ⁻¹' E i =
        e ⁻¹' ((fun ω₁ ↦ W₁ i t ω₁ - W₁ i s ω₁) ⁻¹' E i) := rfl
    rw [hinter, hP_pre]; simp_rw [hmem, hP_pre]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hW₁.2.2.2 hst).1 S hE
  · rw [Indep_iff]; rintro A B ⟨A₀, hA₀, rfl⟩ ⟨B₁, hB₁, rfl⟩
    let A₁ : Set Ω₁ := (fun ω₁ i ↦ W₁ i t ω₁ - W₁ i s ω₁) ⁻¹' A₀
    change P ((e ⁻¹' A₁) ∩ (e ⁻¹' B₁)) = P (e ⁻¹' A₁) * P (e ⁻¹' B₁)
    rw [← Set.preimage_inter, hP_pre, hP_pre, hP_pre]
    exact (Indep_iff _ _ _).mp (hW₁.2.2.2 hst).2 A₁ B₁ ⟨A₀, hA₀, rfl⟩ hB₁

end Papers.arxiv_2503_18656

end
end
