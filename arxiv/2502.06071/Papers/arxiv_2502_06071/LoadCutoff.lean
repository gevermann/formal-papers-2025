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

public import Papers.arxiv_2502_06071.LoadDrift
public import Papers.arxiv_2502_06071.LoadCoupling
public import Papers.arxiv_2502_06071.HittingTime
public import PaperLib.Probability.MixingCutoff.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 2 Cutoff Theorems for the Load Profile Chain

This module formalizes the Section 2 cutoff upper bound, cutoff lower
bound, main mixing-time cutoff theorem, and the
canonical `ProbabilityTheory.HasCutoff` corollary for the unlabeled load profile Markov chain on
`LoadSpace Q n κ` under standard Lean axioms.

## Main declarations

* Upper bound: `loadMaxTvDist_upper_explicit`,
  `loadMaxTvDist_upper_window_bound`, `tendsto_limsup_loadMaxTvDist_upper`.
* Lower bound: `extremalLoadProfile`, `extremalLoadProfile_zero`,
  `loadMaxTvDist_lower_window_bound`, `loadMaxTvDist_lower_window_bound_eps`,
  `tendsto_liminf_loadMaxTvDist_lower`.
* Main cutoff: `loadMixingTime_cutoff_N_form`,
  `loadMixingTime_cutoff_general`, `loadMixingTime_cutoff`, `hasCutoff_loadMaxTvDist`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* `\label{Thm:load}` (lines 169–193), `\label{Thm:load_upper}` (lines 852–955), and
  `\label{Thm:load_lower}` (lines 958–1056).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2502_06071

/-! ### 0. Elementary Matrix, Total-Variation, and Asymptotic Helpers -/

private lemma tvDistVec_vecMul_le_double_sum {S : Type*} [Fintype S]
    (P : Matrix S S ℝ) {μ₁ μ₂ : S → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) :
    tvDistVec (μ₁ ᵥ* P) (μ₂ ᵥ* P) ≤
      ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * tvDistVec (P x) (P z) := by
  have hdiff : ∀ y : S, (μ₁ ᵥ* P) y - (μ₂ ᵥ* P) y =
      ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * (P x y - P z y) := fun y ↦ by
    have h1 : (μ₁ ᵥ* P) y = ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * P x y := by
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show ∑ z : S, μ₁ x * μ₂ z * P x y = μ₁ x * P x y * ∑ z : S, μ₂ z by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hμ₂.2, mul_one]
    have h2 : (μ₂ ᵥ* P) y = ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * P z y := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show ∑ x : S, μ₁ x * μ₂ z * P z y = (∑ x : S, μ₁ x) * (μ₂ z * P z y) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hμ₁.2, one_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hsum : ∑ y : S, |(μ₁ ᵥ* P) y - (μ₂ ᵥ* P) y| ≤
      ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * ∑ y : S, |P x y - P z y| := by
    calc ∑ y : S, |(μ₁ ᵥ* P) y - (μ₂ ᵥ* P) y|
        = ∑ y : S, |∑ x : S, ∑ z : S, μ₁ x * μ₂ z * (P x y - P z y)| :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hdiff y]
      _ ≤ ∑ y : S, ∑ x : S, ∑ z : S, |μ₁ x * μ₂ z * (P x y - P z y)| :=
          Finset.sum_le_sum fun y _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ y : S, ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * |P x y - P z y| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x _ ↦
            Finset.sum_congr rfl fun z _ ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hμ₁.1 x) (hμ₂.1 z))]
      _ = ∑ x : S, ∑ y : S, ∑ z : S, μ₁ x * μ₂ z * |P x y - P z y| := Finset.sum_comm
      _ = ∑ x : S, ∑ z : S, ∑ y : S, μ₁ x * μ₂ z * |P x y - P z y| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * ∑ y : S, |P x y - P z y| :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ y : S, |(μ₁ ᵥ* P) y - (μ₂ ᵥ* P) y|
      ≤ (1 / 2 : ℝ) * ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * ∑ y : S, |P x y - P z y| :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ x : S, ∑ z : S, μ₁ x * μ₂ z * tvDistVec (P x) (P z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [tvDistVec_apply]; ring

private lemma floor_mul_le_self {N : ℕ} {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    ⌊ρ * (N : ℝ)⌋₊ ≤ N :=
  Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg N)).trans_eq (one_mul _))

private lemma loadMaxTvDist_nonneg_le_one {Q n κ : ℕ} (h : n ≤ κ * Q) (t : ℕ) :
    0 ≤ loadMaxTvDist Q n κ t ∧ loadMaxTvDist Q n κ t ≤ 1 := by
  rw [loadMaxTvDist_def]
  refine ⟨Matrix.maxTvDist_nonneg _ _ _, Matrix.maxTvDist_le_of_forall zero_le_one fun ν hν ↦ ?_⟩
  exact tvDistVec_le_one (((isStochasticMatrix_loadMatrix Q n κ).pow t).vecMul_isProbDist hν)
    (isProbDist_loadStationaryDist h)

private lemma loadMaxTvDist_antitone (Q n κ : ℕ) : Antitone (loadMaxTvDist Q n κ) :=
  fun s t hst ↦ by
    rw [loadMaxTvDist_def, loadMaxTvDist_def]
    exact Matrix.maxTvDist_antitone (isStochasticMatrix_loadMatrix Q n κ)
      (isStationaryMeasure_loadMatrix_loadStationaryDist Q n κ) hst

private lemma isProbDist_matrix_pow_row {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (t : ℕ) (x : S) :
    IsProbDist ((P ^ t) x) :=
  ⟨fun y ↦ (hP.pow t).nonneg x y, (hP.pow t).row_sum x⟩

private lemma exp_neg_le_one_sub_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) :
    Real.exp (-(r + 2 * r ^ 2)) ≤ 1 - r := by
  have hprod : 1 ≤ (1 - r) * (1 + (r + 2 * r ^ 2)) := by
    nlinarith [sq_nonneg r]
  have hexp : 1 ≤ Real.exp (r + 2 * r ^ 2) * (1 - r) := by
    rw [mul_comm]
    exact hprod.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (r + 2 * r ^ 2)]) (by linarith))
  simpa only [← Real.exp_neg] using
    (inv_le_iff_one_le_mul₀' (Real.exp_pos (r + 2 * r ^ 2))).mpr hexp

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num
  rw [hlog_sq]
  linarith [Real.log_le_sub_one_of_pos hs]

private lemma exp_neg_half_log {x : ℝ} (hx : 0 < x) :
    Real.exp (-(1 / 2 : ℝ) * Real.log x) = 1 / Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num
  rw [hlog, show -(1 / 2 : ℝ) * (2 * Real.log (Real.sqrt x)) = -Real.log (Real.sqrt x) by ring,
    Real.exp_neg, Real.exp_log hs, one_div]

/-! ### 1. Section 2 Upper Bound (`Thm:load_upper`) -/

private lemma markovChainLaw_coupling_eval_zero_ae {Q n κ : ℕ} {ρ δ : ℝ}
    (p : LoadSpace Q n κ × LoadSpace Q n κ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac p) (loadCouplingKernel Q n κ ρ δ)), ω 0 = p := by
  let μ := markovChainLaw (Measure.dirac p) (loadCouplingKernel Q n κ ρ δ)
  have hmeas : μ.real {ω | ω 0 = p} = 1 := by
    rw [markovChainLaw_dirac_eval_singleton (isStochasticMatrix_loadCouplingMatrix Q n κ ρ δ)
      (loadCouplingKernel_apply_singleton Q n κ ρ δ) p 0 p]
    simp
  have hset : MeasurableSet {ω : ℕ → LoadSpace Q n κ × LoadSpace Q n κ | ω 0 = p} := by
    change MeasurableSet ((fun ω : ℕ → LoadSpace Q n κ × LoadSpace Q n κ ↦ ω 0) ⁻¹' {p})
    exact measurable_pi_apply 0 (measurableSet_singleton p)
  rw [ae_iff]
  change μ {ω | ω 0 = p}ᶜ = 0
  rw [measure_compl hset (measure_ne_top _ _), measure_univ,
    (ENNReal.toReal_eq_one_iff _).mp hmeas, tsub_self]

/-- Coalescence TV bound between two load chains started inside $\Xi(R / \sqrt{N})$. -/
private lemma load_coupling_tvDist_le {Q κ : ℕ} {ρ δ c_δ α R : ℝ}
    (hQ : 2 ≤ Q) (hκ : 0 < κ)
    (hδ0 : 0 < δ) (hδ : δ < min ρ (1 - ρ) / (4 * (Q : ℝ)))
    (hα : 0 < α) (hR : 0 < R)
    (hR_le : R / Real.sqrt ((κ * Q : ℕ) : ℝ) ≤ δ)
    (hT_le : ⌈α * ((κ * Q : ℕ) : ℝ)⌉₊ ≤ (κ * Q) ^ 2)
    (hKT : 32 * (Q : ℝ) ^ 2 / α ≤ ((κ * Q : ℕ) : ℝ))
    (hexp_le : 2 * Real.exp (-c_δ * ((κ * Q : ℕ) : ℝ)) ≤
      4 * (Q : ℝ) ^ 2 * R / Real.sqrt α)
    (hstay : ∀ ζ : LoadSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ,
      ζ ∈ loadGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ →
      (loadChainLaw Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ (Measure.dirac ζ)).real
        (⋃ t ≤ (κ * Q) ^ 2,
          {ω | ω t ∉ loadGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ (2 * δ)}) ≤
        Real.exp (-c_δ * ((κ * Q : ℕ) : ℝ)))
    {ξ₀ η₀ : LoadSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hξ₀ : ξ₀ ∈ loadGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ (R / Real.sqrt ((κ * Q : ℕ) : ℝ)))
    (hη₀ : η₀ ∈ loadGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ (R / Real.sqrt ((κ * Q : ℕ) : ℝ))) :
    let N : ℕ := κ * Q
    let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    let T : ℕ := ⌈α * (N : ℝ)⌉₊
    tvDistVec (((loadMatrix Q n κ) ^ T) ξ₀) (((loadMatrix Q n κ) ^ T) η₀) ≤
      10 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
  intro N n T
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hNr : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (mul_pos hα hNr)
  let S := LoadSpace Q n κ × LoadSpace Q n κ
  let P_pair := markovChainLaw (Measure.dirac (ξ₀, η₀)) (loadCouplingKernel Q n κ ρ δ)
  have hmap_fst_meas : Measurable (fun ω : ℕ → S ↦ fun t ↦ (ω t).1) :=
    measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hmap_snd_meas : Measurable (fun ω : ℕ → S ↦ fun t ↦ (ω t).2) :=
    measurable_pi_iff.mpr fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have hfst_law : P_pair.map (fun ω t ↦ (ω t).1) = loadChainLaw Q n κ (Measure.dirac ξ₀) := by
    rw [Measure.markovChainLaw_map_fst_of_isCoupling _ (loadCouplingKernel_isCoupling Q n κ ρ δ),
      loadChainLaw_def]
    congr 1
    rw [Measure.fst, Measure.map_dirac' measurable_fst]
  have hsnd_law : P_pair.map (fun ω t ↦ (ω t).2) = loadChainLaw Q n κ (Measure.dirac η₀) := by
    rw [Measure.markovChainLaw_map_snd_of_isCoupling _ (loadCouplingKernel_isCoupling Q n κ ρ δ),
      loadChainLaw_def]
    congr 1
    rw [Measure.snd, Measure.map_dirac' measurable_snd]
  have htv_le : tvDistVec (((loadMatrix Q n κ) ^ T) ξ₀) (((loadMatrix Q n κ) ^ T) η₀) ≤
      P_pair.real {ω | (ω T).1 ≠ (ω T).2} := by
    refine tvDistVec_pushforward_le_of_coupling (P := P_pair)
      (X := fun ω : ℕ → S ↦ (ω T).1) (Y := fun ω : ℕ → S ↦ (ω T).2) (g := id)
      (measurable_fst.comp (measurable_pi_apply T))
      (measurable_snd.comp (measurable_pi_apply T))
      (fun a ↦ ?_) (fun a ↦ ?_)
    · rw [← markovChainLaw_dirac_eval_singleton (isStochasticMatrix_loadMatrix Q n κ)
        (loadKernel_apply_singleton Q n κ) ξ₀ T a, ← loadChainLaw_def, ← hfst_law,
        Measure.real, show ({ω : ℕ → LoadSpace Q n κ | ω T = a} : Set _) =
          (fun ω : ℕ → LoadSpace Q n κ ↦ ω T) ⁻¹' {a} from rfl,
        Measure.map_apply hmap_fst_meas
          (measurable_pi_apply T (measurableSet_singleton a))]
      rfl
    · rw [← markovChainLaw_dirac_eval_singleton (isStochasticMatrix_loadMatrix Q n κ)
        (loadKernel_apply_singleton Q n κ) η₀ T a, ← loadChainLaw_def, ← hsnd_law,
        Measure.real, show ({ω : ℕ → LoadSpace Q n κ | ω T = a} : Set _) =
          (fun ω : ℕ → LoadSpace Q n κ ↦ ω T) ⁻¹' {a} from rfl,
        Measure.map_apply hmap_snd_meas
          (measurable_pi_apply T (measurableSet_singleton a))]
      rfl
  let D : ℕ → (ℕ → S) → ℝ := fun t ω ↦ loadDiscrepancy (ω t).1 (ω t).2
  have hne_le_hit : P_pair.real {ω | (ω T).1 ≠ (ω T).2} ≤
      P_pair.real {ω | (T : ℕ∞) < hittingTimeZero D ω} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [loadCoupling_ae_eq_of_hit Q n κ ρ δ (Measure.dirac (ξ₀, η₀)) T] with ω hhit hne
    rw [lt_hittingTimeZero_iff]
    intro s hs
    have hsne : (ω s).1 ≠ (ω s).2 := fun heq ↦ hne (hhit ⟨s, hs, heq⟩)
    exact lt_of_le_of_ne (loadDiscrepancy_nonneg _ _)
      (Ne.symm (mt loadDiscrepancy_eq_zero_iff.mp hsne))
  let G : ℕ → Set (ℕ → S) := fun s ↦
    {ω | (ω s).1 ∈ loadGoodSet Q n κ ρ (2 * δ) ∧ (ω s).2 ∈ loadGoodSet Q n κ ρ (2 * δ)}
  have hG_meas : ∀ s : ℕ, MeasurableSet[Filtration.piLE s] (G s) := fun s ↦ by
    have hset : MeasurableSet {p : S | p.1 ∈ loadGoodSet Q n κ ρ (2 * δ) ∧
        p.2 ∈ loadGoodSet Q n κ ρ (2 * δ)} := DiscreteMeasurableSpace.forall_measurableSet _
    exact hset.preimage (Filtration.adapted_piLE s)
  let c : ℝ := 1 / (2 * (Q : ℝ) ^ 2)
  let M : ℝ := (Q : ℝ) * R * Real.sqrt (N : ℝ)
  have hhit_inter : P_pair.real ({ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ ⋂ s ≤ T, G s) ≤
      4 * M / Real.sqrt (c * (T : ℝ)) := by
    have hD_adp : StronglyAdapted (Filtration.piLE : Filtration ℕ _) D := fun t ↦
      (Measurable.of_discrete (f := fun p : S ↦ loadDiscrepancy p.1 p.2)).stronglyMeasurable
        |>.comp_measurable (Filtration.adapted_piLE t)
    have h0_le : ∀ᵐ ω ∂P_pair, D 0 ω ≤ M :=
      (markovChainLaw_coupling_eval_zero_ae (ρ := ρ) (δ := δ) (ξ₀, η₀)).mono fun ω hω ↦ by
        dsimp only [D, M]
        rw [hω]
        exact loadDiscrepancy_le_of_mem_loadGoodSet hQpos hκ hξ₀ hη₀
    have hdrift : ∀ t : ℕ, ∀ᵐ ω ∂P_pair, ω ∈ G t → (t : ℕ∞) < hittingTimeZero D ω →
        P_pair[fun ω' ↦ D (t + 1) ω' - D t ω' | Filtration.piLE t] ω ≤ 0 := fun t ↦
      (loadCoupling_condExp_nonpos hδ0 hδ rfl (Measure.dirac (ξ₀, η₀)) t).mono
        fun ω hce hGt hlt ↦ hce hGt.1 hGt.2 ((lt_hittingTimeZero_iff.mp hlt) t le_rfl)
    have hvar : ∀ t : ℕ, ∀ᵐ ω ∂P_pair, ω ∈ G t → (t : ℕ∞) < hittingTimeZero D ω →
        c ≤ P_pair[fun ω' ↦ (D (t + 1) ω' - D t ω') ^ 2 | Filtration.piLE t] ω -
          (P_pair[fun ω' ↦ D (t + 1) ω' - D t ω' | Filtration.piLE t] ω) ^ 2 := fun t ↦
      (loadCoupling_condVar_ge hδ0 hδ rfl (Measure.dirac (ξ₀, η₀)) t).mono
        fun ω hcv hGt hlt ↦ hcv hGt.1 hGt.2 ((lt_hittingTimeZero_iff.mp hlt) t le_rfl)
    have hKT_sqrt : 2 * (2 : ℝ) ≤ Real.sqrt (c * (T : ℝ)) := by
      have h1 : 32 * (Q : ℝ) ^ 2 ≤ α * (N : ℝ) := by
        have := (div_le_iff₀ hα).mp hKT; linarith
      have h2 : 32 * (Q : ℝ) ^ 2 ≤ (T : ℝ) := h1.trans (Nat.le_ceil _)
      have h3 : (4 : ℝ) ^ 2 ≤ c * (T : ℝ) := by
        dsimp only [c]
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    exact hittingTime_gt_inter_le_of_condExp_nonpos_condVar_ge (ℱ := Filtration.piLE)
      hD_adp hG_meas (by positivity) (by norm_num) (by positivity)
      (fun _ ↦ Eventually.of_forall fun _ ↦ loadDiscrepancy_nonneg _ _)
      h0_le (fun t ↦ loadCoupling_ae_step_discrepancy_le_two Q n κ ρ δ (Measure.dirac (ξ₀, η₀)) t)
      hdrift hvar hT_pos hKT_sqrt
  have hmain_bound : 4 * M / Real.sqrt (c * (T : ℝ)) ≤ 6 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
    have hcT_ge : α * (N : ℝ) / (2 * (Q : ℝ) ^ 2) ≤ c * (T : ℝ) := by
      dsimp only [c]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have hsqrt_ge : Real.sqrt α * Real.sqrt (N : ℝ) / (Real.sqrt 2 * (Q : ℝ)) ≤
        Real.sqrt (c * (T : ℝ)) := by
      have heq : Real.sqrt (α * (N : ℝ) / (2 * (Q : ℝ) ^ 2)) =
          Real.sqrt α * Real.sqrt (N : ℝ) / (Real.sqrt 2 * (Q : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hα.le, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq hQr.le]
      rw [← heq]
      exact Real.sqrt_le_sqrt hcT_ge
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc 4 * M / Real.sqrt (c * (T : ℝ))
        ≤ 4 * M / (Real.sqrt α * Real.sqrt (N : ℝ) / (Real.sqrt 2 * (Q : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
      _ = 4 * Real.sqrt 2 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
          dsimp only [M]
          have hsN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr).ne'
          have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
          field_simp [hsN, hsα, hQr.ne']
      _ ≤ 4 * (3 / 2 : ℝ) * (Q : ℝ) ^ 2 * R / Real.sqrt α := by gcongr
      _ = 6 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by ring
  have hbad_meas : MeasurableSet (⋃ t ≤ N ^ 2,
      {ω : ℕ → LoadSpace Q n κ | ω t ∉ loadGoodSet Q n κ ρ (2 * δ)}) := by
    rw [show (⋃ t ≤ N ^ 2, {ω : ℕ → LoadSpace Q n κ | ω t ∉ loadGoodSet Q n κ ρ (2 * δ)}) =
        ⋃ t ∈ Finset.Iic (N ^ 2), (fun ω : ℕ → LoadSpace Q n κ ↦ ω t) ⁻¹'
          (loadGoodSet Q n κ ρ (2 * δ))ᶜ by ext ω; simp]
    exact Finset.measurableSet_biUnion _ fun t _ ↦ measurable_pi_apply t trivial
  have hξ₀_δ : ξ₀ ∈ loadGoodSet Q n κ ρ δ :=
    mem_loadGoodSet_iff.mpr ((mem_loadGoodSet_iff.mp hξ₀).trans hR_le)
  have hη₀_δ : η₀ ∈ loadGoodSet Q n κ ρ δ :=
    mem_loadGoodSet_iff.mpr ((mem_loadGoodSet_iff.mp hη₀).trans hR_le)
  have hbad1 : P_pair.real (⋃ s ≤ T, {ω | (ω s).1 ∉ loadGoodSet Q n κ ρ (2 * δ)}) ≤
      Real.exp (-c_δ * (N : ℝ)) := by
    have hsub : (⋃ s ≤ T, {ω : ℕ → S | (ω s).1 ∉ loadGoodSet Q n κ ρ (2 * δ)}) ⊆
        (fun ω : ℕ → S ↦ fun t ↦ (ω t).1) ⁻¹'
          (⋃ t ≤ N ^ 2, {ω' : ℕ → LoadSpace Q n κ | ω' t ∉ loadGoodSet Q n κ ρ (2 * δ)}) := by
      intro ω hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      obtain ⟨s, hs, hns⟩ := hω
      exact ⟨s, hs.trans hT_le, hns⟩
    refine (measureReal_mono hsub).trans ?_
    rw [Measure.real, ← Measure.map_apply hmap_fst_meas hbad_meas, hfst_law, ← Measure.real]
    exact hstay ξ₀ hξ₀_δ
  have hbad2 : P_pair.real (⋃ s ≤ T, {ω | (ω s).2 ∉ loadGoodSet Q n κ ρ (2 * δ)}) ≤
      Real.exp (-c_δ * (N : ℝ)) := by
    have hsub : (⋃ s ≤ T, {ω : ℕ → S | (ω s).2 ∉ loadGoodSet Q n κ ρ (2 * δ)}) ⊆
        (fun ω : ℕ → S ↦ fun t ↦ (ω t).2) ⁻¹'
          (⋃ t ≤ N ^ 2, {ω' : ℕ → LoadSpace Q n κ | ω' t ∉ loadGoodSet Q n κ ρ (2 * δ)}) := by
      intro ω hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      obtain ⟨s, hs, hns⟩ := hω
      exact ⟨s, hs.trans hT_le, hns⟩
    refine (measureReal_mono hsub).trans ?_
    rw [Measure.real, ← Measure.map_apply hmap_snd_meas hbad_meas, hsnd_law, ← Measure.real]
    exact hstay η₀ hη₀_δ
  have hsplit : {ω : ℕ → S | (T : ℕ∞) < hittingTimeZero D ω} ⊆
      ({ω | (T : ℕ∞) < hittingTimeZero D ω} ∩ ⋂ s ≤ T, G s) ∪
      ((⋃ s ≤ T, {ω | (ω s).1 ∉ loadGoodSet Q n κ ρ (2 * δ)}) ∪
        (⋃ s ≤ T, {ω | (ω s).2 ∉ loadGoodSet Q n κ ρ (2 * δ)})) := by
    intro ω hω
    by_cases hG : ω ∈ ⋂ s ≤ T, G s
    · exact Or.inl ⟨hω, hG⟩
    · refine Or.inr ?_
      simp only [Set.mem_iInter, G, Set.mem_ofPred_eq, not_forall, not_and] at hG
      obtain ⟨s, hs, hns⟩ := hG
      by_cases h1 : (ω s).1 ∈ loadGoodSet Q n κ ρ (2 * δ)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs, hns h1⟩)
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨s, hs, h1⟩)
  have hprob_le : P_pair.real {ω | (T : ℕ∞) < hittingTimeZero D ω} ≤
      10 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
    have h1 := (measureReal_mono (μ := P_pair) hsplit).trans
      (measureReal_union_le (μ := P_pair) _ _)
    have h2 := measureReal_union_le (μ := P_pair)
      (⋃ s ≤ T, {ω | (ω s).1 ∉ loadGoodSet Q n κ ρ (2 * δ)})
      (⋃ s ≤ T, {ω | (ω s).2 ∉ loadGoodSet Q n κ ρ (2 * δ)})
    linarith [hhit_inter.trans hmain_bound,
      show 6 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 4 * (Q : ℝ) ^ 2 * R / Real.sqrt α =
        10 * (Q : ℝ) ^ 2 * R / Real.sqrt α by ring]
  exact htv_le.trans (hne_le_hit.trans hprob_le)

/-- Explicit Section 2 upper bound (`\label{Thm:load_upper}` proof): for fixed $Q \ge 2$ and
$\rho \in (0, 1)$, there exists $C > 0$ such that for all $\alpha > 0$ and $R > 0$, all
sufficiently large $\kappa$ satisfy
$D_{\mathrm{TV}}(t_N + \lceil \alpha N \rceil) \le \frac{10 Q^2 R}{\sqrt{\alpha}} +
\frac{2 C Q}{R^2}$. -/
theorem loadMaxTvDist_upper_explicit {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ α > 0, ∀ R > 0, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      loadMaxTvDist Q n κ (loadCutoffTime Q κ ρ + ⌈α * (N : ℝ)⌉₊) ≤
        10 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 2 * C * (Q : ℝ) / R ^ 2 := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  obtain ⟨C, hC, hsq⟩ := load_square_root_bound_of_law hQ hρ0 hρ1
  let δ : ℝ := min ρ (1 - ρ) / (8 * (Q : ℝ))
  have hmin_pos : 0 < min ρ (1 - ρ) := lt_min hρ0 (sub_pos.mpr hρ1)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt : δ < min ρ (1 - ρ) / (4 * (Q : ℝ)) := by
    dsimp only [δ]; exact div_lt_div_of_pos_left hmin_pos (by positivity) (by linarith)
  obtain ⟨c_δ, hcδ, N_δ, hstay⟩ := loadGoodSet_stay_bound hQ hρ0 hρ1 hδ0
  refine ⟨C, hC, fun α hα R hR ↦ ?_⟩
  let N_req : ℕ := max (max N_δ 2)
    (max (max ⌈(R / δ) ^ 2⌉₊ (⌈α⌉₊ + 2))
      (max ⌈32 * (Q : ℝ) ^ 2 / α⌉₊ ⌈Real.sqrt α / (2 * c_δ * (Q : ℝ) ^ 2 * R)⌉₊))
  refine ⟨N_req, fun κ hκ ↦ ?_⟩
  intro N n
  have hN_ge : N_req ≤ N := hκ.trans (Nat.le_mul_of_pos_right κ hQpos)
  have hN_δ : N_δ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge
  have hN_ge2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN_ge2
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hκ_pos : 0 < κ := Nat.pos_of_mul_pos_right hNpos
  have hn_le : n ≤ N := floor_mul_le_self hρ1.le
  have hR_le : R / Real.sqrt (N : ℝ) ≤ δ := by
    have h1 : (R / δ) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (((le_max_left _ _).trans (le_max_left _ _)).trans
        (le_max_right _ _)).trans hN_ge)
    have h2 : R / δ ≤ Real.sqrt (N : ℝ) :=
      (Real.sqrt_sq (by positivity : 0 ≤ R / δ)) ▸ Real.sqrt_le_sqrt h1
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hNr)).mpr
      ((div_le_iff₀ hδ0).mp h2 |> fun h ↦ by linarith)
  have hT_le : ⌈α * (N : ℝ)⌉₊ ≤ N ^ 2 := by
    have h1 : ⌈α⌉₊ + 2 ≤ N :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_ge
    refine Nat.ceil_le.mpr ?_
    have hα_le : α ≤ (N : ℝ) := (Nat.le_ceil α).trans (by exact_mod_cast (by omega : ⌈α⌉₊ ≤ N))
    push_cast; nlinarith
  have hKT : 32 * (Q : ℝ) ^ 2 / α ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans hN_ge)
  have hexp_le : 2 * Real.exp (-c_δ * (N : ℝ)) ≤ 4 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
    have hN_exp : Real.sqrt α / (2 * c_δ * (Q : ℝ) ^ 2 * R) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hN_ge)
    have hinv : Real.exp (-c_δ * (N : ℝ)) ≤ 1 / (c_δ * (N : ℝ)) := by
      rw [show -c_δ * (N : ℝ) = -(c_δ * (N : ℝ)) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c_δ * (N : ℝ))])
    have hfrac : 2 / (c_δ * (N : ℝ)) ≤ 4 * (Q : ℝ) ^ 2 * R / Real.sqrt α := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hα)]
      have hmul := (div_le_iff₀ (show 0 < 2 * c_δ * (Q : ℝ) ^ 2 * R by positivity)).mp hN_exp
      linarith
    linarith [mul_le_mul_of_nonneg_left hinv zero_le_two,
      show 2 * (1 / (c_δ * (N : ℝ))) = 2 / (c_δ * (N : ℝ)) by ring]
  have : Nonempty (LoadSpace Q n κ) := nonempty_loadSpace_iff.mpr hn_le
  rw [loadMaxTvDist_def, Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun ξ₀ _ ↦ ?_
  classical
  let P := loadMatrix Q n κ
  let π := loadStationaryDist (Q := Q) (n := n) (κ := κ)
  let tN : ℕ := loadCutoffTime Q κ ρ
  let T : ℕ := ⌈α * (N : ℝ)⌉₊
  let μ₁ : LoadSpace Q n κ → ℝ := (P ^ tN) ξ₀
  have hP := isStochasticMatrix_loadMatrix Q n κ
  have hμ₁ : IsProbDist μ₁ := isProbDist_matrix_pow_row hP tN ξ₀
  have hπ : IsProbDist π := isProbDist_loadStationaryDist hn_le
  have hrow_eq : (P ^ (tN + T)) ξ₀ = μ₁ ᵥ* P ^ T := by
    ext y; simp only [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct, μ₁]
  have hstat_eq : π ᵥ* P ^ T = π := (isStationaryMeasure_loadMatrix_loadStationaryDist Q n κ).pow T
  change tvDistVec ((P ^ (tN + T)) ξ₀) π ≤ _
  rw [hrow_eq, ← hstat_eq]
  refine (tvDistVec_vecMul_le_double_sum (P ^ T) hμ₁ hπ).trans ?_
  let A : Set (LoadSpace Q n κ) := loadGoodSet Q n κ ρ (R / Real.sqrt (N : ℝ))
  let B : ℝ := 10 * (Q : ℝ) ^ 2 * R / Real.sqrt α
  have hterm_le : ∀ ξ η : LoadSpace Q n κ,
      μ₁ ξ * π η * tvDistVec ((P ^ T) ξ) ((P ^ T) η) ≤
        μ₁ ξ * π η * B +
        (if ξ ∉ A then μ₁ ξ * π η else 0) +
        (if η ∉ A then μ₁ ξ * π η else 0) := fun ξ η ↦ by
    have hprod_nn : 0 ≤ μ₁ ξ * π η := mul_nonneg (hμ₁.1 ξ) (hπ.1 η)
    by_cases hξA : ξ ∈ A
    · by_cases hηA : η ∈ A
      · simp only [hξA, hηA, not_true_eq_false, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left
          (load_coupling_tvDist_le hQ hκ_pos hδ0 hδ_lt hα hR hR_le hT_le hKT hexp_le
            (hstay κ hN_δ) hξA hηA) hprod_nn
      · simp only [hξA, hηA, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
        have htv1 : tvDistVec ((P ^ T) ξ) ((P ^ T) η) ≤ 1 :=
          tvDistVec_le_one (isProbDist_matrix_pow_row hP T ξ) (isProbDist_matrix_pow_row hP T η)
        have hB_nn : 0 ≤ μ₁ ξ * π η * B := mul_nonneg hprod_nn (by dsimp only [B]; positivity)
        nlinarith
    · simp only [hξA, not_false_eq_true, ↓reduceIte]
      have htv1 : tvDistVec ((P ^ T) ξ) ((P ^ T) η) ≤ 1 :=
        tvDistVec_le_one (isProbDist_matrix_pow_row hP T ξ) (isProbDist_matrix_pow_row hP T η)
      have hB_nn : 0 ≤ μ₁ ξ * π η * B := mul_nonneg hprod_nn (by dsimp only [B]; positivity)
      have hη_nn : 0 ≤ if η ∉ A then μ₁ ξ * π η else 0 := by split_ifs <;> linarith
      nlinarith
  have hsum_le : ∑ ξ : LoadSpace Q n κ, ∑ η : LoadSpace Q n κ,
        μ₁ ξ * π η * tvDistVec ((P ^ T) ξ) ((P ^ T) η) ≤
      B + (∑ ξ : LoadSpace Q n κ, if ξ ∉ A then μ₁ ξ else 0) +
        (∑ η : LoadSpace Q n κ, if η ∉ A then π η else 0) := by
    have h1 : ∑ ξ : LoadSpace Q n κ, ∑ η : LoadSpace Q n κ,
          μ₁ ξ * π η * tvDistVec ((P ^ T) ξ) ((P ^ T) η) ≤
        ∑ ξ : LoadSpace Q n κ, ∑ η : LoadSpace Q n κ,
          (μ₁ ξ * π η * B + (if ξ ∉ A then μ₁ ξ * π η else 0) +
            (if η ∉ A then μ₁ ξ * π η else 0)) :=
      Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun η _ ↦ hterm_le ξ η
    simp_rw [Finset.sum_add_distrib] at h1
    have hgood : (∑ ξ : LoadSpace Q n κ, ∑ η : LoadSpace Q n κ, μ₁ ξ * π η * B) = B := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hπ.2, mul_one, hμ₁.2, one_mul]
    have hbad1 : (∑ ξ : LoadSpace Q n κ, ∑ η : LoadSpace Q n κ,
        if ξ ∉ A then μ₁ ξ * π η else 0) =
        ∑ ξ : LoadSpace Q n κ, if ξ ∉ A then μ₁ ξ else 0 :=
      Finset.sum_congr rfl fun ξ _ ↦ by
        split_ifs
        · simp
        · rw [← Finset.mul_sum, hπ.2, mul_one]
    have hbad2 : (∑ ξ : LoadSpace Q n κ, ∑ η : LoadSpace Q n κ,
        if η ∉ A then μ₁ ξ * π η else 0) =
        ∑ η : LoadSpace Q n κ, if η ∉ A then π η else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun η _ ↦ by
        split_ifs
        · simp
        · rw [← Finset.sum_mul, hμ₁.2, one_mul]
    linarith
  have htail1 : (∑ ξ : LoadSpace Q n κ, if ξ ∉ A then μ₁ ξ else 0) ≤ C * (Q : ℝ) / R ^ 2 := by
    have heq : (∑ ξ : LoadSpace Q n κ, if ξ ∉ A then μ₁ ξ else 0) =
        (loadChainLaw Q n κ (Measure.dirac ξ₀)).real {ω | ω tN ∉ A} := by
      rw [← Finset.sum_filter]
      have hpt : ∀ ξ : LoadSpace Q n κ,
          μ₁ ξ = (loadChainLaw Q n κ (Measure.dirac ξ₀)).real {ω | ω tN = ξ} := fun ξ ↦ by
        rw [loadChainLaw_def, markovChainLaw_dirac_eval_singleton hP
          (loadKernel_apply_singleton Q n κ) ξ₀ tN ξ]
      simp_rw [hpt]
      have hbi := measureReal_biUnion_finset (μ := loadChainLaw Q n κ (Measure.dirac ξ₀))
        (s := Finset.univ.filter (fun ξ : LoadSpace Q n κ ↦ ξ ∉ A))
        (f := fun ξ : LoadSpace Q n κ ↦ {ω : ℕ → LoadSpace Q n κ | ω tN = ξ})
        (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (Eq.trans h1.symm h2))
        (fun a _ ↦ show MeasurableSet ((fun ω : ℕ → LoadSpace Q n κ ↦ ω tN) ⁻¹' {a}) from
          measurable_pi_apply tN (measurableSet_singleton a))
      rw [← hbi]; congr 1; ext ω; simp
    rw [heq]; exact hsq κ hκ_pos R hR (Measure.dirac ξ₀)
  have htail2 : (∑ η : LoadSpace Q n κ, if η ∉ A then π η else 0) ≤ C * (Q : ℝ) / R ^ 2 := by
    have : IsProbabilityMeasure (toFiniteMeasure π) := isProbabilityMeasure_toFiniteMeasure hπ
    have heq : (∑ η : LoadSpace Q n κ, if η ∉ A then π η else 0) =
        (toFiniteMeasure π).real {η | η ∉ A} :=
      (toFiniteMeasure_real_apply (fun η ↦ hπ.1 η) {η | η ∉ A}).symm
    rw [heq, ← loadChainLaw_stationary_eval_real tN]
    exact hsq κ hκ_pos R hR (toFiniteMeasure π)
  linarith [show B + C * (Q : ℝ) / R ^ 2 + C * (Q : ℝ) / R ^ 2 =
    10 * (Q : ℝ) ^ 2 * R / Real.sqrt α + 2 * C * (Q : ℝ) / R ^ 2 by ring]

/-- Windowed Section 2 upper bound: for any $\varepsilon > 0$, there
exists $\alpha_0 > 0$ such that for every $\alpha \ge \alpha_0$, all sufficiently large $\kappa$
satisfy $D_{\mathrm{TV}}(t_N + \lceil \alpha N \rceil) \le \varepsilon$. -/
theorem loadMaxTvDist_upper_window_bound {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ ε > 0, ∃ α₀ > 0, ∀ α ≥ α₀, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      loadMaxTvDist Q n κ (loadCutoffTime Q κ ρ + ⌈α * (N : ℝ)⌉₊) ≤ ε := by
  obtain ⟨C, hC, hexp⟩ := loadMaxTvDist_upper_explicit hQ hρ0 hρ1
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hQ
  intro ε hε
  let R : ℝ := Real.sqrt (4 * C * (Q : ℝ) / ε)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let α₀ : ℝ := (20 * (Q : ℝ) ^ 2 * R / ε) ^ 2
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ?_⟩
  obtain ⟨κ₀, hκ₀⟩ := hexp α (lt_of_lt_of_le hα₀_pos hα) R hR_pos
  refine ⟨κ₀, fun κ hκ ↦ (hκ₀ κ hκ).trans ?_⟩
  have hterm2 : 2 * C * (Q : ℝ) / R ^ 2 = ε / 2 := by
    dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; field_simp [hε.ne', hC.ne', hQr.ne']; ring
  have hsqrt_ge : 20 * (Q : ℝ) ^ 2 * R / ε ≤ Real.sqrt α := by
    rw [← Real.sqrt_sq (show 0 ≤ 20 * (Q : ℝ) ^ 2 * R / ε by positivity)]
    exact Real.sqrt_le_sqrt hα
  have hterm1 : 10 * (Q : ℝ) ^ 2 * R / Real.sqrt α ≤ ε / 2 := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 10 * (Q : ℝ) ^ 2 * R by positivity)
      (by positivity : 0 < 20 * (Q : ℝ) ^ 2 * R / ε) hsqrt_ge
    exact h1.trans_eq (by field_simp [hε.ne', hQr.ne', hR_pos.ne']; ring)
  linarith

/-- Theorem `\label{Thm:load_upper}` (exact limit form):
$\lim_{\alpha \to \infty} \limsup_{N \to \infty} D_{\mathrm{TV}}(t_N + \lceil \alpha N \rceil)
= 0$. -/
theorem tendsto_limsup_loadMaxTvDist_upper {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto
      (fun α : ℝ ↦ Filter.limsup
        (fun κ : ℕ ↦ loadMaxTvDist Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ
          (loadCutoffTime Q κ ρ + ⌈α * ((κ * Q : ℕ) : ℝ)⌉₊))
        atTop)
      atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨α₀, _, hwin⟩ := loadMaxTvDist_upper_window_bound hQ hρ0 hρ1 (ε / 2) (half_pos hε)
  refine ⟨α₀, fun α hα ↦ ?_⟩
  let u : ℕ → ℝ := fun κ ↦ loadMaxTvDist Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ
    (loadCutoffTime Q κ ρ + ⌈α * ((κ * Q : ℕ) : ℝ)⌉₊)
  have hu_bounds : ∀ κ : ℕ, 0 ≤ u κ ∧ u κ ≤ 1 := fun κ ↦
    loadMaxTvDist_nonneg_le_one (floor_mul_le_self hρ1.le) _
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun κ ↦ (hu_bounds κ).2)⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    ⟨0, fun b hb ↦ by
      obtain ⟨κ, hκ⟩ := (eventually_atTop.mp (eventually_map.mp hb))
      exact (hu_bounds κ).1.trans (hκ κ le_rfl)⟩
  have hnn : 0 ≤ Filter.limsup u atTop :=
    Filter.le_limsup_of_le hbdd fun c hc ↦ by
      obtain ⟨κ, hκ⟩ := eventually_atTop.mp hc
      exact (hu_bounds κ).1.trans (hκ κ le_rfl)
  obtain ⟨κ₀, hκ₀⟩ := hwin α hα
  have hle : Filter.limsup u atTop ≤ ε / 2 :=
    Filter.limsup_le_of_le hcobdd (eventually_atTop.mpr ⟨κ₀, hκ₀⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-! ### 2. Section 2 Lower Bound (`Thm:load_lower`) -/

private lemma sum_min_sub_mul_eq : ∀ (Q n κ : ℕ), n ≤ κ * Q →
    ∑ i : Fin Q, min κ (n - i.1 * κ) = n
  | 0, n, _, h => by simp at h ⊢; omega
  | Q + 1, n, κ, h => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_mul, Nat.sub_zero, Fin.val_succ]
    have hstep : ∀ j : Fin Q, n - (j.1 + 1) * κ = (n - κ) - j.1 * κ := fun j ↦ by
      rw [Nat.add_mul, one_mul, Nat.sub_sub, Nat.add_comm]
    simp_rw [hstep]
    have hrem : n - κ ≤ κ * Q := by rw [Nat.mul_succ] at h; omega
    rw [sum_min_sub_mul_eq Q (n - κ) κ hrem]; omega

/-- Explicit extremal load profile $\xi_0 \in \Xi_{n, S, \kappa}$ packing as many players as
possible into resource $0$ (and greedily filling subsequent resources): $\xi_{0, i} =
\min\{\kappa, n - i \kappa\}$. -/
def extremalLoadProfile {Q n κ : ℕ} (h : n ≤ κ * Q) : LoadSpace Q n κ :=
  ⟨fun i : Fin Q ↦ min κ (n - i.1 * κ),
   ⟨fun _ ↦ min_le_left _ _, sum_min_sub_mul_eq Q n κ h⟩⟩

/-- At resource $0$, the extremal load profile has load $\min\{\kappa, n\}$. -/
lemma extremalLoadProfile_zero {Q n κ : ℕ} (hQ : 0 < Q) (h : n ≤ κ * Q) :
    (extremalLoadProfile h).1 ⟨0, hQ⟩ = min κ n := by
  simp [extremalLoadProfile]

/-- Upper bound on the one-step decay rate $r = N / ((1 + N - n) n)$. -/
private lemma load_rate_upper_bound {N n : ℕ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN_2ρ : 2 / ρ ≤ (N : ℝ)) (hn_eq : n = ⌊ρ * (N : ℝ)⌋₊) :
    let γ : ℝ := loadGamma ρ
    let r : ℝ := (N : ℝ) / ((1 + ((N - n : ℕ) : ℝ)) * (n : ℝ))
    0 < n ∧ n < N ∧ 0 < r ∧ r ≤ γ / (N : ℝ) + (2 * γ / ρ) / (N : ℝ) ^ 2 ∧
      r ≤ 2 * γ / (N : ℝ) := by
  intro γ r
  have hγ_def : γ = 1 / ((1 - ρ) * ρ) := loadGamma_def ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  have hNr : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_2ρ
  have hn_le_r : (n : ℝ) ≤ ρ * (N : ℝ) := hn_eq ▸ Nat.floor_le (by positivity)
  have hn_gt_r : ρ * (N : ℝ) - 1 < (n : ℝ) := by
    linarith [hn_eq ▸ Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hρN_ge2 : 2 ≤ ρ * (N : ℝ) := by linarith [(div_le_iff₀ hρ0).mp hN_2ρ]
  have hn_ge_half : (ρ / 2) * (N : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge_half
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_r
  have hn_lt : n < N := by
    exact_mod_cast (lt_of_le_of_lt hn_le_r (by nlinarith) : (n : ℝ) < (N : ℝ))
  let D : ℝ := 1 + ((N - n : ℕ) : ℝ)
  have hD_eq : D = 1 + (N : ℝ) - (n : ℝ) := by dsimp only [D]; rw [Nat.cast_sub hn_lt.le]; ring
  have hD_gt : (1 - ρ) * (N : ℝ) < D := by rw [hD_eq]; linarith
  have hD_pos : 0 < D := lt_trans (by positivity) hD_gt
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le : r ≤ γ / (N : ℝ) + (2 * γ / ρ) / (N : ℝ) ^ 2 := by
    let x : ℝ := 1 / (ρ * (N : ℝ))
    have hx_half : x ≤ 1 / 2 := by
      dsimp only [x]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have h1mx : 1 ≤ (1 - x) * (1 + 2 * x) := by
      have hx0 : 0 ≤ x := by dsimp only [x]; positivity
      nlinarith
    have hnx : ρ * (N : ℝ) * (1 - x) ≤ (n : ℝ) := by
      dsimp only [x]
      have : ρ * (N : ℝ) * (1 - 1 / (ρ * (N : ℝ))) = ρ * (N : ℝ) - 1 := by
        field_simp [hρ0.ne', hNr.ne']
      linarith
    have hprod : (1 - ρ) * ρ * (N : ℝ) ^ 2 ≤ D * (n : ℝ) * (1 + 2 * x) := by
      have h1 : ((1 - ρ) * (N : ℝ)) * (ρ * (N : ℝ) * (1 - x)) ≤ D * (n : ℝ) :=
        mul_le_mul hD_gt.le hnx (by nlinarith) hD_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ 1 + 2 * x by dsimp only [x]; positivity)
      have h3 : ((1 - ρ) * (N : ℝ)) * (ρ * (N : ℝ) * (1 - x)) * (1 + 2 * x) =
          (1 - ρ) * ρ * (N : ℝ) ^ 2 * ((1 - x) * (1 + 2 * x)) := by ring
      have h4 := le_mul_of_one_le_right (show 0 ≤ (1 - ρ) * ρ * (N : ℝ) ^ 2 by positivity) h1mx
      linarith
    have hr_bound : r ≤ (1 + 2 * x) / ((1 - ρ) * ρ * (N : ℝ)) := by
      dsimp only [r]
      rw [div_le_div_iff₀ (mul_pos hD_pos hn_pos_r) (by positivity)]
      have : (N : ℝ) * ((1 - ρ) * ρ * (N : ℝ)) = (1 - ρ) * ρ * (N : ℝ) ^ 2 := by ring
      linarith
    exact hr_bound.trans_eq (by
      dsimp only [x]; rw [hγ_def]; field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne', hNr.ne'])
  have hr_le_2γ : r ≤ 2 * γ / (N : ℝ) := by
    have h1 : (2 * γ / ρ) / (N : ℝ) ^ 2 ≤ γ / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNr]
      have := mul_le_mul_of_nonneg_left hρN_ge2 (mul_nonneg hγ_pos.le hNr.le)
      field_simp [hρ0.ne'] at this ⊢; linarith
    linarith [show γ / (N : ℝ) + γ / (N : ℝ) = 2 * γ / (N : ℝ) by ring]
  exact ⟨hn_pos, hn_lt, hr_pos, hr_le, hr_le_2γ⟩

/-- Exponential lower bound on $(1 - r)^t$ at $t = t_N - \lceil \alpha N \rceil$. -/
private lemma one_sub_rate_pow_ge_exp_div_sqrt {Q κ : ℕ} {ρ α : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα : 0 < α)
    (hN2 : 2 ≤ κ * Q) (hN_2ρ : 2 / ρ ≤ ((κ * Q : ℕ) : ℝ))
    (hN_4γ : 4 * loadGamma ρ ≤ ((κ * Q : ℕ) : ℝ))
    (hN_err : ((loadGamma ρ + (2 * loadGamma ρ / ρ + 8 * (loadGamma ρ) ^ 2) / loadGamma ρ +
      (2 * loadGamma ρ / ρ + 8 * (loadGamma ρ) ^ 2)) / Real.log 2) ^ 2 ≤ ((κ * Q : ℕ) : ℝ))
    (hN_exp : Real.exp (2 * loadGamma ρ * (α + 1)) ≤ ((κ * Q : ℕ) : ℝ)) :
    let N : ℕ := κ * Q
    let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    let r : ℝ := (N : ℝ) / ((1 + ((N - n : ℕ) : ℝ)) * (n : ℝ))
    0 < n ∧ n < N ∧ r ≤ 1 / 2 ∧
      Real.exp (loadGamma ρ * α) / (2 * Real.sqrt (N : ℝ)) ≤
        (1 - r) ^ (loadCutoffTime Q κ ρ - ⌈α * (N : ℝ)⌉₊) := by
  intro N n r
  let γ : ℝ := loadGamma ρ
  let C₂ : ℝ := 2 * γ / ρ + 8 * γ ^ 2
  have hγ_def : γ = 1 / ((1 - ρ) * ρ) := loadGamma_def ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN2
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  obtain ⟨hn_pos, hn_lt, hr_pos, hr_le, hr_le_2γ⟩ :=
    load_rate_upper_bound hρ0 hρ1 hN_2ρ (rfl : n = ⌊ρ * (N : ℝ)⌋₊)
  have hr_half : r ≤ 1 / 2 := hr_le_2γ.trans ((div_le_iff₀ hNr).mpr (by linarith))
  refine ⟨hn_pos, hn_lt, hr_half, ?_⟩
  let tN : ℕ := loadCutoffTime Q κ ρ
  let Tsub : ℕ := ⌈α * (N : ℝ)⌉₊
  let t : ℕ := tN - Tsub
  have hTsub_le_tN : Tsub ≤ tN := by
    have hlogN : 2 * γ * (α + 1) ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hN_exp
      rwa [Real.log_exp] at h
    have hreal : (α + 1) * (N : ℝ) ≤ (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlogN (show 0 ≤ (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ)
        by positivity)
      have hlhs : 2 * γ * (α + 1) * ((1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ)) = (α + 1) * (N : ℝ) := by
        rw [hγ_def]; field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne']
      linarith
    have h1 : (Tsub : ℝ) < α * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) ≤ (tN : ℝ) := by
      dsimp only [tN]; rw [loadCutoffTime_def]; exact Nat.le_ceil _
    exact Nat.le_of_lt (by exact_mod_cast (by linarith : (Tsub : ℝ) < (tN : ℝ)))
  have ht_le : (t : ℝ) ≤ (1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ) - α * (N : ℝ) + 1 := by
    have hcast : (t : ℝ) = (tN : ℝ) - (Tsub : ℝ) := Nat.cast_sub hTsub_le_tN
    have htN_lt : (tN : ℝ) < (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) + 1 := by
      dsimp only [tN]; rw [loadCutoffTime_def]
      exact Nat.ceil_lt_add_one (by have := Real.log_nonneg hN1r; positivity)
    have hcoeff : (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) =
        (1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ) := by
      rw [hγ_def]; field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne']
    have hTsub_ge : α * (N : ℝ) ≤ (Tsub : ℝ) := Nat.le_ceil _
    linarith
  have hpow : Real.exp ((t : ℝ) * -(r + 2 * r ^ 2)) ≤ (1 - r) ^ t := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_one_sub_of_le_half hr_half) t
  have hr2_le : r + 2 * r ^ 2 ≤ γ / (N : ℝ) + C₂ / (N : ℝ) ^ 2 := by
    have hsq : r ^ 2 ≤ (2 * γ / (N : ℝ)) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le_2γ 2
    have hsq' : 2 * r ^ 2 ≤ 8 * γ ^ 2 / (N : ℝ) ^ 2 := by
      linarith [show 2 * (2 * γ / (N : ℝ)) ^ 2 = 8 * γ ^ 2 / (N : ℝ) ^ 2 by ring]
    dsimp only [C₂]; rw [add_div]; linarith
  have ht_le_pos : (t : ℝ) ≤ (1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ) + 1 := by
    linarith [mul_pos hα hNr]
  have hterm1 : (t : ℝ) * (γ / (N : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) - γ * α + γ / (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right ht_le (div_nonneg hγ_pos.le hNr.le)
    have hsimp : ((1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ) - α * (N : ℝ) + 1) * (γ / (N : ℝ)) =
        (1 / 2 : ℝ) * Real.log (N : ℝ) - γ * α + γ / (N : ℝ) := by
      field_simp [hγ_pos.ne', hNr.ne']
    linarith
  have hterm2 : (t : ℝ) * (C₂ / (N : ℝ) ^ 2) ≤
      (C₂ / γ) / Real.sqrt (N : ℝ) + C₂ / (N : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right ht_le_pos (div_nonneg hC₂_nn (sq_nonneg (N : ℝ)))
    have hlog_div : ((1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ)) * (C₂ / (N : ℝ) ^ 2) ≤
        (C₂ / γ) / Real.sqrt (N : ℝ) := by
      have h1 : ((1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ)) * (C₂ / (N : ℝ) ^ 2) =
          (C₂ / (2 * γ)) * (Real.log (N : ℝ) / (N : ℝ)) := by field_simp [hγ_pos.ne', hNr.ne']
      rw [h1]
      have h2 : Real.log (N : ℝ) / (N : ℝ) ≤ 2 / Real.sqrt (N : ℝ) := by
        have hs := Real.sqrt_pos.mpr hNr
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNr.le
        rw [div_le_div_iff₀ hNr hs]; nlinarith [log_le_two_mul_sqrt hNr]
      calc (C₂ / (2 * γ)) * (Real.log (N : ℝ) / (N : ℝ))
          ≤ (C₂ / (2 * γ)) * (2 / Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (C₂ / γ) / Real.sqrt (N : ℝ) := by field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr hNr).ne']
    linarith [show ((1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ) + 1) * (C₂ / (N : ℝ) ^ 2) =
      ((1 / (2 * γ)) * (N : ℝ) * Real.log (N : ℝ)) * (C₂ / (N : ℝ) ^ 2) + C₂ / (N : ℝ) ^ 2 by ring]
  have herr_le_log2 : γ / (N : ℝ) + (C₂ / γ) / Real.sqrt (N : ℝ) + C₂ / (N : ℝ) ^ 2 ≤
      Real.log 2 := by
    have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
    have hs_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1r
    have hs_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by nlinarith [Real.mul_self_sqrt hNr.le]
    have h1 : γ / (N : ℝ) ≤ γ / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_left hγ_pos.le hs_pos hs_le_N
    have h2 : C₂ / (N : ℝ) ^ 2 ≤ C₂ / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_left hC₂_nn hs_pos (hs_le_N.trans (by nlinarith))
    have h3 : (γ + C₂ / γ + C₂) / Real.log 2 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ (γ + C₂ / γ + C₂) / Real.log 2 by positivity)]
      exact Real.sqrt_le_sqrt hN_err
    have h4 : (γ + C₂ / γ + C₂) / Real.sqrt (N : ℝ) ≤ Real.log 2 :=
      (div_le_iff₀ hs_pos).mpr (by linarith [(div_le_iff₀ hlog2_pos).mp h3])
    linarith [show γ / Real.sqrt (N : ℝ) + (C₂ / γ) / Real.sqrt (N : ℝ) + C₂ / Real.sqrt (N : ℝ) =
      (γ + C₂ / γ + C₂) / Real.sqrt (N : ℝ) by ring]
  have hexp_arg : -(1 / 2 : ℝ) * Real.log (N : ℝ) + γ * α - Real.log 2 ≤
      (t : ℝ) * -(r + 2 * r ^ 2) := by
    have htr := mul_le_mul_of_nonneg_left hr2_le (Nat.cast_nonneg t)
    rw [mul_add] at htr
    have : (t : ℝ) * -(r + 2 * r ^ 2) = -((t : ℝ) * (r + 2 * r ^ 2)) := by ring
    linarith
  have hlhs_eq : Real.exp (-(1 / 2 : ℝ) * Real.log (N : ℝ) + γ * α - Real.log 2) =
      Real.exp (γ * α) / (2 * Real.sqrt (N : ℝ)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, exp_neg_half_log hNr,
      Real.exp_neg, Real.exp_log two_pos]
    ring
  exact hlhs_eq ▸ (Real.exp_le_exp.mpr hexp_arg).trans hpow

/-- Section 2 lower bound (`\label{Thm:load_lower}` quantitative form): there exists $C > 0$
independent of $\alpha$ and $\kappa$ such that for every $\alpha > 0$ and all sufficiently large
$\kappa$,
$D_{\mathrm{TV}}(t_N - \lceil \alpha N \rceil) \ge 1 - C e^{-2 \gamma \alpha}$. -/
theorem loadMaxTvDist_lower_window_bound {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ α > 0, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      1 - C * Real.exp (-2 * loadGamma ρ * α) ≤
        loadMaxTvDist Q n κ (loadCutoffTime Q κ ρ - ⌈α * (N : ℝ)⌉₊) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  let γ : ℝ := loadGamma ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  obtain ⟨C_var, hC_var, N₀_var, hvar⟩ := load_coord_var_le hQ hρ0 hρ1
  obtain ⟨C_stat, hC_stat, N₀_stat, hstat⟩ := load_stationary_coord_var_le hQ hρ0 hρ1
  let c₀ : ℝ := min ((1 - ρ) / (Q : ℝ)) (ρ / 4)
  have hc₀_pos : 0 < c₀ := lt_min (div_pos (sub_pos.mpr hρ1) hQr) (by positivity)
  let C : ℝ := 16 * (C_var + C_stat) / c₀ ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let C₂ : ℝ := 2 * γ / ρ + 8 * γ ^ 2
  refine ⟨C, hC_pos, fun α hα ↦ ?_⟩
  let N_req : ℕ := max (max (max N₀_var N₀_stat) 2)
    (max (max ⌈2 / ρ⌉₊ ⌈4 * γ⌉₊)
      (max ⌈((γ + C₂ / γ + C₂) / Real.log 2) ^ 2⌉₊ ⌈Real.exp (2 * γ * (α + 1))⌉₊))
  refine ⟨N_req, fun κ hκ ↦ ?_⟩
  intro N n
  have hN_ge : N_req ≤ N := hκ.trans (Nat.le_mul_of_pos_right κ hQpos)
  have hN_var : N₀_var ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN_ge
  have hN_stat : N₀_stat ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN_ge
  have hN_ge2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_two hN_ge2
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_2ρ : 2 / ρ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_left _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans hN_ge)
  have hN_4γ : 4 * γ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans hN_ge)
  have hN_err : ((γ + C₂ / γ + C₂) / Real.log 2) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hN_ge)
  have hN_exp : Real.exp (2 * γ * (α + 1)) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hN_ge)
  obtain ⟨hn_pos, hn_lt, hr_half, h1mr_pow⟩ :=
    one_sub_rate_pow_ge_exp_div_sqrt hρ0 hρ1 hα hN_ge2 hN_2ρ hN_4γ hN_err hN_exp
  let t : ℕ := loadCutoffTime Q κ ρ - ⌈α * (N : ℝ)⌉₊
  let r : ℝ := (N : ℝ) / ((1 + ((N - n : ℕ) : ℝ)) * (n : ℝ))
  have hn_le_r : (n : ℝ) ≤ ρ * (N : ℝ) := Nat.floor_le (by positivity)
  have hn_gt_r : ρ * (N : ℝ) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hρN_ge2 : 2 ≤ ρ * (N : ℝ) := by linarith [(div_le_iff₀ hρ0).mp hN_2ρ]
  have hn_ge_half : (ρ / 2) * (N : ℝ) ≤ (n : ℝ) := by linarith
  let v₀ : Fin Q := ⟨0, hQpos⟩
  let ξ₀ : LoadSpace Q n κ := extremalLoadProfile hn_lt.le
  let m_stat : ℝ := (n : ℝ) / ((Q : ℝ) * (N : ℝ))
  have hξ₀_excess : c₀ ≤ (ξ₀.1 v₀ : ℝ) / (N : ℝ) - m_stat := by
    rw [extremalLoadProfile_zero hQpos hn_lt.le, Nat.cast_min, le_sub_iff_add_le,
      le_div_iff₀ hNr, le_min_iff]
    constructor
    · have h1 : m_stat ≤ ρ / (Q : ℝ) := by
        dsimp only [m_stat]; rw [div_le_div_iff₀ (by positivity) hQr]; nlinarith
      have h2 : c₀ ≤ (1 - ρ) / (Q : ℝ) := min_le_left _ _
      have hsum_1Q : (1 - ρ) / (Q : ℝ) + ρ / (Q : ℝ) = 1 / (Q : ℝ) := by ring
      have h3 : (c₀ + m_stat) * (N : ℝ) ≤ (1 / (Q : ℝ)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hNr.le
      exact h3.trans_eq (by dsimp only [N]; push_cast; field_simp [hQr.ne'])
    · have h1 : c₀ ≤ ρ / 4 := min_le_right _ _
      have h2 : (n : ℝ) / (N : ℝ) - m_stat = ((n : ℝ) / (N : ℝ)) * (1 - 1 / (Q : ℝ)) := by
        dsimp only [m_stat]; field_simp [hQr.ne', hNr.ne']
      have h3 : ρ / 2 ≤ (n : ℝ) / (N : ℝ) := (le_div_iff₀ hNr).mpr (by linarith)
      have h4 : 1 / 2 ≤ 1 - 1 / (Q : ℝ) := by
        have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hQ2r; linarith
      have h5 : c₀ + m_stat ≤ (n : ℝ) / (N : ℝ) := by nlinarith
      exact (le_div_iff₀ hNr).mp h5
  let μ_law := loadChainLaw Q n κ (Measure.dirac ξ₀)
  let m_t : ℝ := ∫ ω, ((ω t).1 v₀ : ℝ) / (N : ℝ) ∂μ_law
  have hm_t_eq : m_t - m_stat = (1 - r) ^ t * ((ξ₀.1 v₀ : ℝ) / (N : ℝ) - m_stat) := by
    have hmean := load_coord_mean_eq hn_pos ξ₀ t v₀
    have hdiv : m_t = (∫ ω, ((ω t).1 v₀ : ℝ) ∂μ_law) / (N : ℝ) :=
      integral_div (N : ℝ) (fun ω : ℕ → LoadSpace Q n κ ↦ ((ω t).1 v₀ : ℝ))
    have h1 : ((∫ ω, ((ω t).1 v₀ : ℝ) ∂μ_law) - (n : ℝ) / (Q : ℝ)) / (N : ℝ) =
        ((1 - r) ^ t * ((ξ₀.1 v₀ : ℝ) - (n : ℝ) / (Q : ℝ))) / (N : ℝ) :=
      congrArg (· / (N : ℝ)) hmean
    rw [sub_div, mul_div_assoc, sub_div, div_div] at h1
    rw [hdiv]; exact h1
  let Δ : ℝ := c₀ * Real.exp (γ * α) / (4 * Real.sqrt (N : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hm_t_ge : m_stat + 2 * Δ ≤ m_t := by
    have hmul := mul_le_mul h1mr_pow hξ₀_excess hc₀_pos.le
      (pow_nonneg (by linarith : 0 ≤ 1 - r) t)
    have h2Δ : 2 * Δ = Real.exp (γ * α) / (2 * Real.sqrt (N : ℝ)) * c₀ := by
      dsimp only [Δ]; ring
    linarith
  let P := loadMatrix Q n κ
  let π := loadStationaryDist (Q := Q) (n := n) (κ := κ)
  let μ_t : LoadSpace Q n κ → ℝ := (P ^ t) ξ₀
  have hP := isStochasticMatrix_loadMatrix Q n κ
  have hμ_t : IsProbDist μ_t := isProbDist_matrix_pow_row hP t ξ₀
  have hπ : IsProbDist π := isProbDist_loadStationaryDist hn_lt.le
  classical
  let A : Finset (LoadSpace Q n κ) :=
    Finset.univ.filter fun ξ : LoadSpace Q n κ ↦ m_stat + Δ ≤ (ξ.1 v₀ : ℝ) / (N : ℝ)
  have hΔ_sq : Δ ^ 2 = c₀ ^ 2 * Real.exp (2 * γ * α) / (16 * (N : ℝ)) := by
    dsimp only [Δ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hNr.le, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (γ * α) = 2 * γ * α by push_cast; ring]; ring
  have hneg_exp : Real.exp (-2 * γ * α) = (Real.exp (2 * γ * α))⁻¹ := by
    rw [show -2 * γ * α = -(2 * γ * α) by ring, Real.exp_neg]
  have hstat_A : ∑ ξ ∈ A, π ξ ≤ (16 * C_stat / c₀ ^ 2) * Real.exp (-2 * γ * α) := by
    have hcheb : Δ ^ 2 * ∑ ξ ∈ A, π ξ ≤ C_stat / (N : ℝ) := by
      calc Δ ^ 2 * ∑ ξ ∈ A, π ξ
          = ∑ ξ ∈ A, π ξ * Δ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ ξ ∈ A, π ξ * ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_stat) ^ 2 :=
            Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hΔ_pos.le (by linarith [(Finset.mem_filter.mp hξ).2]) 2) (hπ.1 ξ)
        _ ≤ ∑ ξ : LoadSpace Q n κ, π ξ * ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_stat) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun ξ ↦ mul_nonneg (hπ.1 ξ) (sq_nonneg _)
        _ ≤ C_stat / (N : ℝ) := hstat κ hN_stat v₀
    refine ((le_div_iff₀' (sq_pos_of_pos hΔ_pos)).mpr hcheb).trans_eq ?_
    rw [hΔ_sq, hneg_exp]
    field_simp [hNr.ne', hc₀_pos.ne', (Real.exp_pos (2 * γ * α)).ne']
  have hchain_Ac : ∑ ξ ∈ Aᶜ, μ_t ξ ≤ (16 * C_var / c₀ ^ 2) * Real.exp (-2 * γ * α) := by
    have hvar_sum : ∑ ξ : LoadSpace Q n κ, μ_t ξ * ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 ≤
        C_var / (N : ℝ) := by
      have hint : ∫ ω, (((ω t).1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 ∂μ_law ≤ C_var / (N : ℝ) :=
        hvar κ hN_var ξ₀ t v₀
      have heq : ∫ ω, (((ω t).1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 ∂μ_law =
          ∑ ξ : LoadSpace Q n κ, μ_t ξ * ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 := by
        dsimp only [μ_law, μ_t]; rw [loadChainLaw_def]
        exact integral_eval_markovChainLaw_dirac hP (loadKernel_apply_singleton Q n κ) ξ₀ t
          (fun ξ ↦ ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2)
      exact heq ▸ hint
    have hcheb : Δ ^ 2 * ∑ ξ ∈ Aᶜ, μ_t ξ ≤ C_var / (N : ℝ) := by
      calc Δ ^ 2 * ∑ ξ ∈ Aᶜ, μ_t ξ
          = ∑ ξ ∈ Aᶜ, μ_t ξ * Δ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ ξ ∈ Aᶜ, μ_t ξ * ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 :=
            Finset.sum_le_sum fun ξ hξ ↦ by
              have hlt : (ξ.1 v₀ : ℝ) / (N : ℝ) < m_stat + Δ := by
                have hnm := Finset.mem_compl.mp hξ
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnm
                exact hnm
              have hsq : Δ ^ 2 ≤ ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 := by
                calc Δ ^ 2 ≤ (m_t - (ξ.1 v₀ : ℝ) / (N : ℝ)) ^ 2 :=
                      pow_le_pow_left₀ hΔ_pos.le (by linarith) 2
                  _ = ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 := by ring
              exact mul_le_mul_of_nonneg_left hsq (hμ_t.1 ξ)
        _ ≤ ∑ ξ : LoadSpace Q n κ, μ_t ξ * ((ξ.1 v₀ : ℝ) / (N : ℝ) - m_t) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun ξ ↦ mul_nonneg (hμ_t.1 ξ) (sq_nonneg _)
        _ ≤ C_var / (N : ℝ) := hvar_sum
    refine ((le_div_iff₀' (sq_pos_of_pos hΔ_pos)).mpr hcheb).trans_eq ?_
    rw [hΔ_sq, hneg_exp]
    field_simp [hNr.ne', hc₀_pos.ne', (Real.exp_pos (2 * γ * α)).ne']
  have hchain_A : 1 - (16 * C_var / c₀ ^ 2) * Real.exp (-2 * γ * α) ≤ ∑ ξ ∈ A, μ_t ξ := by
    linarith [(Finset.sum_add_sum_compl A μ_t).trans hμ_t.2]
  have hdiff_le_tv : ∑ ξ ∈ A, (μ_t ξ - π ξ) ≤ tvDistVec μ_t π :=
    (le_abs_self _).trans (abs_sum_sub_le_tvDistVec (hμ_t.2.trans hπ.2.symm) A)
  have htv_le_max : tvDistVec μ_t π ≤ loadMaxTvDist Q n κ t := by
    have : Nonempty (LoadSpace Q n κ) := ⟨ξ₀⟩
    rw [loadMaxTvDist_def, Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (f := fun ξ : LoadSpace Q n κ ↦ tvDistVec ((P ^ t) ξ) π)
      (Finset.mem_univ ξ₀)
  have hcomb : 1 - C * Real.exp (-2 * γ * α) ≤ ∑ ξ ∈ A, (μ_t ξ - π ξ) := by
    rw [Finset.sum_sub_distrib]
    have hCeq : C * Real.exp (-2 * γ * α) =
        (16 * C_var / c₀ ^ 2) * Real.exp (-2 * γ * α) +
        (16 * C_stat / c₀ ^ 2) * Real.exp (-2 * γ * α) := by dsimp only [C]; ring
    linarith
  exact hcomb.trans (hdiff_le_tv.trans htv_le_max)

/-- Epsilon-windowed Section 2 lower bound: for any $\varepsilon > 0$,
there exists $\alpha_0 > 0$ such that for every $\alpha \ge \alpha_0$, all sufficiently large
$\kappa$ satisfy $1 - \varepsilon \le D_{\mathrm{TV}}(t_N - \lceil \alpha N \rceil)$. -/
theorem loadMaxTvDist_lower_window_bound_eps {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ ε > 0, ∃ α₀ > 0, ∀ α ≥ α₀, ∃ κ₀ : ℕ, ∀ κ ≥ κ₀,
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      1 - ε ≤ loadMaxTvDist Q n κ (loadCutoffTime Q κ ρ - ⌈α * (N : ℝ)⌉₊) := by
  obtain ⟨C, hC, hlo⟩ := loadMaxTvDist_lower_window_bound hQ hρ0 hρ1
  have hγ_pos : 0 < loadGamma ρ := loadGamma_pos hρ0 hρ1
  intro ε hε
  let α₀ : ℝ := max 1 (Real.log (C / ε) / (2 * loadGamma ρ) + 1)
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ?_⟩
  obtain ⟨κ₀, hκ₀⟩ := hlo α (lt_of_lt_of_le hα₀_pos hα)
  refine ⟨κ₀, fun κ hκ ↦ ?_⟩
  have hlog_le : Real.log (C / ε) ≤ 2 * loadGamma ρ * α := by
    have h1 : Real.log (C / ε) / (2 * loadGamma ρ) ≤ α :=
      le_trans (by linarith) ((le_max_right _ _).trans hα)
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * loadGamma ρ)).mp h1]
  have hexp_le : C * Real.exp (-2 * loadGamma ρ * α) ≤ ε := by
    have h1 : Real.exp (-2 * loadGamma ρ * α) ≤ ε / C :=
      (Real.exp_le_exp.mpr (by linarith : -2 * loadGamma ρ * α ≤ -Real.log (C / ε))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (div_pos hC hε), inv_div])
    exact (mul_le_mul_of_nonneg_left h1 hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')
  linarith [hκ₀ κ hκ]

/-- Theorem `\label{Thm:load_lower}` (exact limit form):
$\lim_{\alpha \to \infty} \liminf_{N \to \infty} D_{\mathrm{TV}}(t_N - \lceil \alpha N \rceil)
= 1$. -/
theorem tendsto_liminf_loadMaxTvDist_lower {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto
      (fun α : ℝ ↦ Filter.liminf
        (fun κ : ℕ ↦ loadMaxTvDist Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ
          (loadCutoffTime Q κ ρ - ⌈α * ((κ * Q : ℕ) : ℝ)⌉₊))
        atTop)
      atTop (𝓝 (1 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨α₀, _, hwin⟩ := loadMaxTvDist_lower_window_bound_eps hQ hρ0 hρ1 (ε / 2) (half_pos hε)
  refine ⟨α₀, fun α hα ↦ ?_⟩
  let u : ℕ → ℝ := fun κ ↦ loadMaxTvDist Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ
    (loadCutoffTime Q κ ρ - ⌈α * ((κ * Q : ℕ) : ℝ)⌉₊)
  have hu_bounds : ∀ κ : ℕ, 0 ≤ u κ ∧ u κ ≤ 1 := fun κ ↦
    loadMaxTvDist_nonneg_le_one (floor_mul_le_self hρ1.le) _
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun κ ↦ (hu_bounds κ).1)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u :=
    ⟨1, fun b hb ↦ by
      obtain ⟨κ, hκ⟩ := eventually_atTop.mp (eventually_map.mp hb)
      exact (hκ κ le_rfl).trans (hu_bounds κ).2⟩
  have hle1 : Filter.liminf u atTop ≤ 1 :=
    Filter.liminf_le_of_le hbdd fun c hc ↦ by
      obtain ⟨κ, hκ⟩ := eventually_atTop.mp hc
      exact (hκ κ le_rfl).trans (hu_bounds κ).2
  obtain ⟨κ₀, hκ₀⟩ := hwin α hα
  have hge : 1 - ε / 2 ≤ Filter.liminf u atTop :=
    Filter.le_liminf_of_le hcobdd (eventually_atTop.mpr ⟨κ₀, hκ₀⟩)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### 3. Main Mixing-Time Cutoff (`Thm:load`) and `HasCutoff` -/

/-- Equivalent $N$-scale form of Theorem `\label{Thm:load}` (line 188) for all $\rho \in (0, 1)$:
$T^{\mathrm{mix}}(\varepsilon) = \frac{1}{2}(1 - \rho)\rho N \log N + O_\varepsilon(N)$. -/
theorem loadMixingTime_cutoff_N_form {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C_ε > 0, ∃ N_ε : ℕ, ∀ κ : ℕ,
        let N : ℕ := κ * Q
        let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
        N_ε ≤ N →
          |(loadMixingTime Q n κ ε : ℝ) -
            (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ)| ≤ C_ε * (N : ℝ) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  intro ε hε0 hε1
  obtain ⟨α₁, hα₁, hup⟩ := loadMaxTvDist_upper_window_bound hQ hρ0 hρ1 ε hε0
  obtain ⟨κ₁, hκ₁⟩ := hup α₁ le_rfl
  obtain ⟨α₂, hα₂, hlo⟩ :=
    loadMaxTvDist_lower_window_bound_eps hQ hρ0 hρ1 ((1 - ε) / 2) (by linarith)
  obtain ⟨κ₂, hκ₂⟩ := hlo α₂ le_rfl
  let C_ε : ℝ := max α₁ α₂ + 2
  refine ⟨C_ε, by dsimp only [C_ε]; linarith [le_max_left α₁ α₂],
    max (max κ₁ κ₂ * Q) 2, fun κ hN ↦ ?_⟩
  let N : ℕ := κ * Q
  let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
  have hκ_ge : max κ₁ κ₂ ≤ κ := Nat.le_of_mul_le_mul_right ((le_max_left _ _).trans hN) hQpos
  have hN_ge2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hN_ge2)
  let tN : ℕ := loadCutoffTime Q κ ρ
  let t_real : ℝ := (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ)
  have ht_nn : 0 ≤ t_real := by have := Real.log_nonneg hN1r; dsimp only [t_real]; positivity
  have htN_ge : t_real ≤ (tN : ℝ) := by
    dsimp only [tN]; rw [loadCutoffTime_def]; exact Nat.le_ceil _
  have htN_lt : (tN : ℝ) < t_real + 1 := by
    dsimp only [tN]; rw [loadCutoffTime_def]; exact Nat.ceil_lt_add_one ht_nn
  have hup_at : loadMaxTvDist Q n κ (tN + ⌈α₁ * (N : ℝ)⌉₊) ≤ ε :=
    hκ₁ κ ((le_max_left κ₁ κ₂).trans hκ_ge)
  have hmix_le : loadMixingTime Q n κ ε ≤ tN + ⌈α₁ * (N : ℝ)⌉₊ := by
    rw [loadMixingTime_def]
    exact Matrix.mixingTime_le_of_le (by simpa only [loadMaxTvDist_def] using hup_at)
  have hmix_att : loadMaxTvDist Q n κ (loadMixingTime Q n κ ε) ≤ ε := by
    rw [loadMaxTvDist_def, loadMixingTime_def]
    exact Matrix.maxTvDist_mixingTime_le ⟨tN + ⌈α₁ * (N : ℝ)⌉₊,
      by simpa only [loadMaxTvDist_def] using hup_at⟩
  have hlo_at : 1 - (1 - ε) / 2 ≤ loadMaxTvDist Q n κ (tN - ⌈α₂ * (N : ℝ)⌉₊) :=
    hκ₂ κ ((le_max_right κ₁ κ₂).trans hκ_ge)
  have hmix_gt : tN - ⌈α₂ * (N : ℝ)⌉₊ < loadMixingTime Q n κ ε := by
    by_contra hle; linarith [loadMaxTvDist_antitone Q n κ (le_of_not_gt hle)]
  have hupper_r : (loadMixingTime Q n κ ε : ℝ) - t_real ≤ C_ε * (N : ℝ) := by
    have hcast : (loadMixingTime Q n κ ε : ℝ) ≤ (tN : ℝ) + (⌈α₁ * (N : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast hmix_le
    have hceil1 : (⌈α₁ * (N : ℝ)⌉₊ : ℝ) < α₁ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hα₁_le : α₁ * (N : ℝ) ≤ max α₁ α₂ * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    dsimp only [C_ε]; nlinarith
  have hlower_r : -(C_ε * (N : ℝ)) ≤ (loadMixingTime Q n κ ε : ℝ) - t_real := by
    have hcast_sub : (tN : ℝ) - (⌈α₂ * (N : ℝ)⌉₊ : ℝ) ≤ ((tN - ⌈α₂ * (N : ℝ)⌉₊ : ℕ) : ℝ) := by
      rcases le_total ⌈α₂ * (N : ℝ)⌉₊ tN with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have : (tN : ℝ) ≤ (⌈α₂ * (N : ℝ)⌉₊ : ℝ) := by exact_mod_cast h
        linarith
    have hcast : ((tN - ⌈α₂ * (N : ℝ)⌉₊ : ℕ) : ℝ) ≤ (loadMixingTime Q n κ ε : ℝ) := by
      exact_mod_cast hmix_gt.le
    have hceil2 : (⌈α₂ * (N : ℝ)⌉₊ : ℝ) < α₂ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hα₂_le : α₂ * (N : ℝ) ≤ max α₁ α₂ * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    dsimp only [C_ε]; nlinarith
  exact abs_le.mpr ⟨hlower_r, hupper_r⟩

/-- General density form of Theorem `\label{Thm:load}` valid for all $\rho \in (0, 1)$ and
$Q \ge 2$: for each $\varepsilon \in (0, 1)$, there exist $C_\varepsilon > 0$ and $N_\varepsilon$
such that for all $n = \lfloor \rho \kappa Q \rfloor \ge N_\varepsilon$,
$\left|T^{\mathrm{mix}}(\varepsilon) - \frac{1}{2}(1 - \rho) n \log n\right| \le C_\varepsilon n$.
-/
theorem loadMixingTime_cutoff_general {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C_ε > 0, ∃ N_ε : ℕ, ∀ κ : ℕ,
        let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
        N_ε ≤ n →
          |(loadMixingTime Q n κ ε : ℝ) -
            (1 / 2 : ℝ) * (1 - ρ) * (n : ℝ) * Real.log (n : ℝ)| ≤ C_ε * (n : ℝ) := by
  intro ε hε0 hε1
  obtain ⟨C_N, hC_N, N_0, hN_cut⟩ := loadMixingTime_cutoff_N_form hQ hρ0 hρ1 ε hε0 hε1
  let C_shift : ℝ := (1 / 2 : ℝ) * (1 - ρ) * (2 / ρ + Real.log (2 / ρ))
  have hlog_pos : 0 < Real.log (2 / ρ) := Real.log_pos (by rw [one_lt_div hρ0]; linarith)
  let C_ε : ℝ := C_N * (2 / ρ) + C_shift
  refine ⟨C_ε, by dsimp only [C_ε, C_shift]; positivity, max (max N_0 ⌈4 / ρ⌉₊) 2, fun κ hn_ge ↦ ?_⟩
  let N : ℕ := κ * Q
  let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
  have hn_le : n ≤ N := floor_mul_le_self hρ1.le
  have hN_ge : N_0 ≤ N := (((le_max_left _ _).trans (le_max_left _ _)).trans hn_ge).trans hn_le
  have hN_4ρ : 4 / ρ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_right _ _).trans (le_max_left _ _)).trans hn_ge).trans hn_le)
  have hn_ge2 : 2 ≤ n := (le_max_right _ _).trans hn_ge
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn_ge2)
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hn_pos_r (by exact_mod_cast hn_le)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two (hn_ge2.trans hn_le))
  have hn_le_r : (n : ℝ) ≤ ρ * (N : ℝ) := Nat.floor_le (by positivity)
  have hn_gt_r : ρ * (N : ℝ) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hρN_ge4 : 4 ≤ ρ * (N : ℝ) := by linarith [(div_le_iff₀ hρ0).mp hN_4ρ]
  have hn_ge_half : (ρ / 2) * (N : ℝ) ≤ (n : ℝ) := by linarith
  have hN_le_n : (N : ℝ) ≤ (2 / ρ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn_ge_half (show 0 ≤ 2 / ρ by positivity)
    linarith [show (2 / ρ) * ((ρ / 2) * (N : ℝ)) = (N : ℝ) by field_simp [hρ0.ne']]
  have hmain := hN_cut κ hN_ge
  have hscale_diff : |(1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) -
      (1 / 2 : ℝ) * (1 - ρ) * (n : ℝ) * Real.log (n : ℝ)| ≤ C_shift * (n : ℝ) := by
    have hsplit : (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) -
        (1 / 2 : ℝ) * (1 - ρ) * (n : ℝ) * Real.log (n : ℝ) =
        (1 / 2 : ℝ) * (1 - ρ) * ((ρ * (N : ℝ) - (n : ℝ)) * Real.log (N : ℝ) +
          (n : ℝ) * Real.log ((N : ℝ) / (n : ℝ))) := by
      rw [Real.log_div hN_pos_r.ne' hn_pos_r.ne']; ring
    rw [hsplit]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
    have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hN_pos_r]
    have hratio_ge1 : 1 ≤ (N : ℝ) / (n : ℝ) := (one_le_div hn_pos_r).mpr (by exact_mod_cast hn_le)
    have hratio_le : (N : ℝ) / (n : ℝ) ≤ 2 / ρ := (div_le_iff₀ hn_pos_r).mpr hN_le_n
    have hlog_ratio_nn : 0 ≤ Real.log ((N : ℝ) / (n : ℝ)) := Real.log_nonneg hratio_ge1
    have hlog_ratio_le : Real.log ((N : ℝ) / (n : ℝ)) ≤ Real.log (2 / ρ) :=
      Real.log_le_log (by positivity) hratio_le
    have hterm1_nn : 0 ≤ (ρ * (N : ℝ) - (n : ℝ)) * Real.log (N : ℝ) :=
      mul_nonneg (by linarith) hlogN_nn
    have hterm1_le : (ρ * (N : ℝ) - (n : ℝ)) * Real.log (N : ℝ) ≤ (2 / ρ) * (n : ℝ) :=
      (mul_le_mul (by linarith : ρ * (N : ℝ) - (n : ℝ) ≤ 1) hlogN_le hlogN_nn zero_le_one).trans
        (by linarith)
    have hterm2_nn : 0 ≤ (n : ℝ) * Real.log ((N : ℝ) / (n : ℝ)) :=
      mul_nonneg hn_pos_r.le hlog_ratio_nn
    have hterm2_le : (n : ℝ) * Real.log ((N : ℝ) / (n : ℝ)) ≤ Real.log (2 / ρ) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_ratio_le hn_pos_r.le).trans_eq (mul_comm _ _)
    have h1mρ : 0 ≤ (1 / 2 : ℝ) * (1 - ρ) := by linarith
    rw [abs_of_nonneg (mul_nonneg h1mρ (add_nonneg hterm1_nn hterm2_nn))]
    dsimp only [C_shift]
    calc (1 / 2 : ℝ) * (1 - ρ) * ((ρ * (N : ℝ) - (n : ℝ)) * Real.log (N : ℝ) +
          (n : ℝ) * Real.log ((N : ℝ) / (n : ℝ)))
        ≤ (1 / 2 : ℝ) * (1 - ρ) * ((2 / ρ) * (n : ℝ) + Real.log (2 / ρ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1_le hterm2_le) h1mρ
      _ = (1 / 2 : ℝ) * (1 - ρ) * (2 / ρ + Real.log (2 / ρ)) * (n : ℝ) := by ring
  have htri : |(loadMixingTime Q n κ ε : ℝ) -
      (1 / 2 : ℝ) * (1 - ρ) * (n : ℝ) * Real.log (n : ℝ)| ≤
      |(loadMixingTime Q n κ ε : ℝ) -
        (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ)| +
      |(1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) -
        (1 / 2 : ℝ) * (1 - ρ) * (n : ℝ) * Real.log (n : ℝ)| := abs_sub_le _ _ _
  have hCN_bound : C_N * (N : ℝ) ≤ C_N * (2 / ρ) * (n : ℝ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hN_le_n hC_N.le
  dsimp only [C_ε]; linarith

/-- Theorem `\label{Thm:load}`: for fixed $Q \ge 2$ and $\rho \in (0, 1/2]$, setting
$n = \lfloor \rho \kappa Q \rfloor$, for every $\varepsilon \in (0, 1)$ there exist
$C_\varepsilon > 0$ and $N_\varepsilon$ such that for all $n \ge N_\varepsilon$,
$\left|T^{\mathrm{mix}}(\varepsilon) - \frac{1}{2}(1 - \rho) n \log n\right| \le C_\varepsilon n$.
-/
theorem loadMixingTime_cutoff {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C_ε > 0, ∃ N_ε : ℕ, ∀ κ : ℕ,
        let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
        N_ε ≤ n →
          |(loadMixingTime Q n κ ε : ℝ) -
            (1 / 2 : ℝ) * (1 - ρ) * (n : ℝ) * Real.log (n : ℝ)| ≤ C_ε * (n : ℝ) :=
  loadMixingTime_cutoff_general hQ hρ0 (by linarith)

/-- Canonical Aldous–Diaconis cut-off (`ProbabilityTheory.HasCutoff`) for the load profile chain
at scale $t_\kappa = \frac{1}{2}(1 - \rho)\rho (\kappa Q) \log(\kappa Q)$. -/
theorem hasCutoff_loadMaxTvDist {Q : ℕ} {ρ : ℝ}
    (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasCutoff
      (fun κ k ↦ loadMaxTvDist Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ k)
      (fun κ ↦ (1 / 2 : ℝ) * (1 - ρ) * ρ * ((κ * Q : ℕ) : ℝ) * Real.log ((κ * Q : ℕ) : ℝ)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  let a : ℝ := (1 / 2 : ℝ) * (1 - ρ) * ρ
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  let t : ℕ → ℝ := fun κ ↦ a * ((κ * Q : ℕ) : ℝ) * Real.log ((κ * Q : ℕ) : ℝ)
  let w : ℕ → ℝ := fun κ ↦ ((κ * Q : ℕ) : ℝ)
  have hN_atTop : Tendsto w atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hQr).congr fun κ ↦ (Nat.cast_mul κ Q).symm
  have hlogN_atTop : Tendsto (fun κ : ℕ ↦ Real.log (w κ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_atTop
  have ht_atTop : Tendsto t atTop atTop :=
    ((hN_atTop.atTop_mul_atTop₀ hlogN_atTop).const_mul_atTop ha_pos).congr
      fun κ ↦ by dsimp only [t, w]; ring
  have hwt : Tendsto (fun κ ↦ w κ / t κ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun κ : ℕ ↦ (1 / a) * (Real.log (w κ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hlogN_atTop).const_mul (1 / a)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with κ hκ
    have hN_ne : w κ ≠ 0 := by dsimp only [w]; positivity
    dsimp only [t, w]; field_simp [ha_pos.ne', hN_ne]
  obtain ⟨C_up, hC_up, hup⟩ := loadMaxTvDist_upper_explicit hQ hρ0 hρ1
  obtain ⟨C_lo, hC_lo, hlo⟩ := loadMaxTvDist_lower_window_bound hQ hρ0 hρ1
  let f_hi : ℝ → ℝ := fun c ↦
    10 * (Q : ℝ) ^ 2 * Real.sqrt (Real.sqrt c) / Real.sqrt (c / 2) +
    2 * C_up * (Q : ℝ) / Real.sqrt c
  let f_lo : ℝ → ℝ := fun c ↦ 1 - C_lo * Real.exp (-loadGamma ρ * c)
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨(max M 0) ^ 2, fun x hx ↦
      (le_max_left M 0).trans ((Real.sqrt_sq (le_max_right M 0)).symm ▸ Real.sqrt_le_sqrt hx)⟩
  have hf_hi : Tendsto f_hi atTop (𝓝 0) := by
    have hss : Tendsto (fun c : ℝ ↦ Real.sqrt (Real.sqrt c)) atTop atTop :=
      hsqrt_atTop.comp hsqrt_atTop
    have h1 : Tendsto (fun c : ℝ ↦
        10 * Real.sqrt 2 * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hss).const_mul _
    have h2 : Tendsto (fun c : ℝ ↦ 2 * C_up * (Q : ℝ) * (Real.sqrt c)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul _
    have h12 : Tendsto (fun c : ℝ ↦
        10 * Real.sqrt 2 * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c))⁻¹ +
        2 * C_up * (Q : ℝ) * (Real.sqrt c)⁻¹) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hss_pos : 0 < Real.sqrt (Real.sqrt c) := Real.sqrt_pos.mpr hs
    have hsq : Real.sqrt (Real.sqrt c) * Real.sqrt (Real.sqrt c) = Real.sqrt c :=
      Real.mul_self_sqrt hs.le
    dsimp only [f_hi]
    rw [Real.sqrt_div hc.le, div_eq_mul_inv (2 * C_up * (Q : ℝ))]
    congr 1
    have hdiv : 10 * (Q : ℝ) ^ 2 * Real.sqrt (Real.sqrt c) / (Real.sqrt c / Real.sqrt 2) =
        10 * Real.sqrt 2 * (Q : ℝ) ^ 2 * (Real.sqrt (Real.sqrt c) / Real.sqrt c) := by
      field_simp [hs.ne', (Real.sqrt_pos.mpr two_pos).ne']
    have hrat : Real.sqrt (Real.sqrt c) / Real.sqrt c = (Real.sqrt (Real.sqrt c))⁻¹ := by
      rw [div_eq_iff hs.ne', eq_inv_mul_iff_mul_eq₀ hss_pos.ne']; exact hsq
    rw [hdiv, hrat]
  have hf_lo : Tendsto f_lo atTop (𝓝 1) := by
    have hγ_pos : 0 < loadGamma ρ := loadGamma_pos hρ0 hρ1
    have harg : Tendsto (fun c : ℝ ↦ loadGamma ρ * c) atTop atTop :=
      tendsto_id.const_mul_atTop hγ_pos
    have hexp : Tendsto (fun c : ℝ ↦ C_lo * Real.exp (-loadGamma ρ * c)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul C_lo
      simpa only [Function.comp_def, mul_zero, neg_mul] using h0
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp
  refine hasCutoff_of_window ht_atTop hwt (fun κ ↦ loadMaxTvDist_antitone Q _ κ)
    (fun κ k ↦ loadMaxTvDist_nonneg_le_one (floor_mul_le_self hρ1.le) k)
    (fun c hc ↦ ?_) hf_hi (fun c hc ↦ ?_) hf_lo
  · have hR_pos : 0 < Real.sqrt (Real.sqrt c) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hc)
    obtain ⟨κ₀, hκ₀⟩ := hup (c / 2) (half_pos hc) (Real.sqrt (Real.sqrt c)) hR_pos
    filter_upwards [eventually_ge_atTop (max κ₀ (max ⌈6 / c⌉₊ 1))] with κ hκ
    have hκ0 : κ₀ ≤ κ := (le_max_left _ _).trans hκ
    have hκ1 : 1 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
    have hN_ge : 6 / c ≤ w κ := (Nat.le_ceil _).trans (by
      dsimp only [w]
      exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hκ).trans
        (Nat.le_mul_of_pos_right κ hQpos))
    have hle_time : loadCutoffTime Q κ ρ + ⌈(c / 2) * w κ⌉₊ ≤ ⌊t κ + c * w κ⌋₊ := by
      have hN1r : (1 : ℝ) ≤ w κ := by
        dsimp only [w]; exact_mod_cast hκ1.trans (Nat.le_mul_of_pos_right κ hQpos)
      have ht_nn : 0 ≤ t κ := by
        dsimp only [t, w]; have := Real.log_nonneg hN1r; positivity
      have htN_lt : (loadCutoffTime Q κ ρ : ℝ) < t κ + 1 := by
        rw [loadCutoffTime_def]; exact Nat.ceil_lt_add_one ht_nn
      have hc2_lt : (⌈(c / 2) * w κ⌉₊ : ℝ) < (c / 2) * w κ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hfl_gt : t κ + c * w κ - 1 < (⌊t κ + c * w κ⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (t κ + c * w κ)]
      have hcN_ge6 : 6 ≤ c * w κ := by linarith [(div_le_iff₀ hc).mp hN_ge]
      have hlt_r : ((loadCutoffTime Q κ ρ + ⌈(c / 2) * w κ⌉₊ : ℕ) : ℝ) <
          (⌊t κ + c * w κ⌋₊ : ℝ) := by push_cast; linarith
      exact Nat.le_of_lt (by exact_mod_cast hlt_r)
    have hanti := loadMaxTvDist_antitone Q ⌊ρ * (w κ)⌋₊ κ hle_time
    have hbound := hκ₀ κ hκ0
    rw [Real.sq_sqrt (Real.sqrt_nonneg c)] at hbound
    exact hanti.trans hbound
  · obtain ⟨κ₀, hκ₀⟩ := hlo (c / 2) (half_pos hc)
    filter_upwards [eventually_ge_atTop (max κ₀ (max ⌈2 / c⌉₊ 1)),
      hwt.eventually (Iio_mem_nhds (div_pos one_pos hc)),
      ht_atTop.eventually (eventually_gt_atTop 0)] with κ hκ hratio ht_pos
    have hκ0 : κ₀ ≤ κ := (le_max_left _ _).trans hκ
    have hN_ge : 2 / c ≤ w κ := (Nat.le_ceil _).trans (by
      dsimp only [w]
      exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hκ).trans
        (Nat.le_mul_of_pos_right κ hQpos))
    have hcw_le_t : c * w κ ≤ t κ := by
      have h1 := (div_lt_iff₀ ht_pos).mp hratio
      have h2 := mul_lt_mul_of_pos_left h1 hc
      rw [← mul_assoc, mul_div_cancel₀ _ hc.ne', one_mul] at h2; exact h2.le
    have hle_time : ⌊t κ - c * w κ⌋₊ ≤ loadCutoffTime Q κ ρ - ⌈(c / 2) * w κ⌉₊ := by
      have hfl_le : (⌊t κ - c * w κ⌋₊ : ℝ) ≤ t κ - c * w κ := Nat.floor_le (by linarith)
      have htN_ge : t κ ≤ (loadCutoffTime Q κ ρ : ℝ) := by
        rw [loadCutoffTime_def]; exact Nat.le_ceil _
      have hc2_lt : (⌈(c / 2) * w κ⌉₊ : ℝ) < (c / 2) * w κ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hcN_ge2 : 2 ≤ c * w κ := by linarith [(div_le_iff₀ hc).mp hN_ge]
      have hcast_sub : (loadCutoffTime Q κ ρ : ℝ) - (⌈(c / 2) * w κ⌉₊ : ℝ) ≤
          ((loadCutoffTime Q κ ρ - ⌈(c / 2) * w κ⌉₊ : ℕ) : ℝ) := by
        rcases le_total ⌈(c / 2) * w κ⌉₊ (loadCutoffTime Q κ ρ) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
          have : (loadCutoffTime Q κ ρ : ℝ) ≤ (⌈(c / 2) * w κ⌉₊ : ℝ) := by exact_mod_cast h
          linarith
      exact Nat.le_of_lt (by exact_mod_cast (by linarith :
        (⌊t κ - c * w κ⌋₊ : ℝ) < ((loadCutoffTime Q κ ρ - ⌈(c / 2) * w κ⌉₊ : ℕ) : ℝ)))
    have hanti := loadMaxTvDist_antitone Q ⌊ρ * (w κ)⌋₊ κ hle_time
    have hbound := hκ₀ κ hκ0
    rw [show -2 * loadGamma ρ * (c / 2) = -loadGamma ρ * c by ring] at hbound
    exact hbound.trans hanti

end Papers.arxiv_2502_06071
