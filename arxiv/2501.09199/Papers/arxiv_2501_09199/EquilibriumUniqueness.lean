module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.DominationUniqueness
public import Papers.arxiv_2501_09199.FrostmanEverywhere

import PaperLib.Analysis.Complex.LogarithmicPotential.MinimumPrinciple
import PaperLib.Analysis.Complex.LogarithmicPotential.Subharmonic

/-!
# Weighted Equilibrium Domination Characterization and Max-Min Formula

Completion of Section 2 of Martínez-Finkelshtein and Rakhmanov (2025), *"Weighted equilibrium and
the flow of derivatives of polynomials"*, `arXiv:2501.09199`: the quasi-everywhere domination
characterization `\eqref{charact1a}` and the max-min formula `\eqref{eqConstant}` for
`weightedEquilibriumMeasure τ φ` when `φ` is continuous on `Δ = [-1, 1]` and `τ > 0`.

## Main declarations

* `Papers.arxiv_2501_09199.eq_weightedEquilibriumMeasure_of_qe_le`:
  quasi-everywhere domination characterization (`\eqref{charact1a}`).
* `Papers.arxiv_2501_09199.eqConstant_eq_sSup_sInf`:
  max-min characterization of the equilibrium constant (`\eqref{eqConstant}`).

## Source correspondence

Formalizes `\eqref{eqConstant}` (`main.tex:231-233`) and `\eqref{charact1a}` (`main.tex:234-237`)
of `main.tex` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

private lemma add_mul_extLogPotential_pos {μ η : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure η] (hμ : μ deltaSetᶜ = 0) (hη : η deltaSetᶜ = 0) {θ : ℝ} (hθ : 0 < θ)
    (z : ℂ) :
    extLogPotential (μ + ENNReal.ofReal θ • η) z =
      extLogPotential μ z + ((θ : ℝ) : EReal) * extLogPotential η z := by
  have : IsFiniteMeasure (ENNReal.ofReal θ • η) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hθη : (ENNReal.ofReal θ • η) deltaSetᶜ = 0 := by simp [hη]
  rw [extLogPotential_add_of_compact isCompact_deltaSet hμ hθη,
    show ENNReal.ofReal θ • η = ((Real.toNNReal θ : ℝ≥0) : ℝ≥0∞) • η from rfl,
    extLogPotential_smul_of_compact isCompact_deltaSet hη (Real.toNNReal θ),
    EReal.coe_nnreal_eq_coe_real, Real.coe_toNNReal θ hθ.le]

private lemma ereal_coe_mul_le_mul {θ a : ℝ} (hθ : 0 < θ) {x : EReal} (hx : (a : EReal) ≤ x) :
    ((θ * a : ℝ) : EReal) ≤ (θ : EReal) * x := by
  rcases eq_or_ne x ⊤ with rfl | hntop
  · rw [EReal.coe_mul_top_of_pos hθ]; exact le_top
  · have hbot : x ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe a) hx).ne'
    rw [← EReal.coe_toReal hntop hbot, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hntop hbot, EReal.coe_le_coe_iff] at hx
    exact mul_le_mul_of_nonneg_left hx hθ.le

/-- **Quasi-everywhere equilibrium characterization** (`\eqref{charact1a}`): any measure
`μ ∈ IsMassSupported τ · deltaSet` satisfying `eqConstant τ φ ≤ extLogPotential μ x + φ x`
quasi-everywhere on `deltaSet` equals `weightedEquilibriumMeasure τ φ`. -/
theorem eq_weightedEquilibriumMeasure_of_qe_le {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsContinuousField φ) {μ : Measure ℝ}
    (hμ : IsMassSupported τ μ deltaSet)
    (hE : ∃ E : Set ℝ, IsZeroCapacity E ∧ ∀ x ∈ deltaSet \ E,
      (eqConstant τ φ : EReal) ≤ extLogPotential μ (x : ℂ) + φ x) :
    μ = weightedEquilibriumMeasure τ φ := by
  set eqm := weightedEquilibriumMeasure τ φ
  set m := eqConstant τ φ
  obtain ⟨_, hφ_bot, _⟩ := (isContinuousField_iff φ).1 hφ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ.isAdmissibleField
  obtain ⟨_, heqm_m, heqm_univ, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  obtain ⟨_, hμ_m, hμ_univ, hμ_compl⟩ := (isMassSupported_iff τ μ deltaSet).1 hμ
  obtain ⟨hpot_cont, _⟩ := continuous_logPotential_weightedEquilibrium hτ hφ
  obtain ⟨E, hE_cap, hE_bd⟩ := hE
  let S : Set ℝ := eqm.support
  have hS_sub : S ⊆ deltaSet := heqm_supp.support_subset isClosed_deltaSet
  have hS_comp : IsCompact S :=
    isCompact_deltaSet.of_isClosed_subset Measure.isClosed_support hS_sub
  have hS_supp : eqm Sᶜ = 0 := Measure.measure_compl_support
  have hfin_on_S (x : ℝ) (hx : x ∈ S) :
      extLogPotential eqm (x : ℂ) < ⊤ ∧ φ x < ⊤ ∧ ⊥ < φ x := by
    have heq := extLogPotential_weightedEquilibrium_add_field_eq_on_support hτ hφ x hx
    have hbot_l := (bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x : ℂ)).ne'
    have hbot_φ := hφ_bot x (hS_sub hx)
    refine ⟨?_, ?_, hbot_φ⟩
    · by_contra hnot
      have htop : extLogPotential eqm (x : ℂ) = ⊤ := top_le_iff.1 (not_lt.1 hnot)
      rw [htop, EReal.top_add_of_ne_bot hbot_φ.ne'] at heq
      exact EReal.top_ne_coe _ heq
    · by_contra hnot
      have htop : φ x = ⊤ := top_le_iff.1 (not_lt.1 hnot)
      rw [htop, EReal.add_top_of_ne_bot hbot_l] at heq
      exact EReal.top_ne_coe _ heq
  have hle_diff_on_SE : ∀ x ∈ S \ E,
      (logPotential eqm (x : ℂ) : EReal) ≤ extLogPotential μ (x : ℂ) := fun x ⟨hxS, hxnE⟩ ↦ by
    have h1 := extLogPotential_weightedEquilibrium_add_field_eq_on_support hτ hφ x hxS
    have h2 := hE_bd x ⟨hS_sub hxS, hxnE⟩
    have hpot_eq := (continuous_logPotential_weightedEquilibrium hτ hφ).2 (x : ℂ)
    rw [hpot_eq] at h1
    rcases eq_or_ne (extLogPotential μ (x : ℂ)) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · have hbot_μ := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ_compl (x : ℂ)).ne'
      have hfin_φ := hfin_on_S x hxS
      set u := (extLogPotential μ (x : ℂ)).toReal
      set p := (φ x).toReal
      have hu : extLogPotential μ (x : ℂ) = (u : EReal) := (EReal.coe_toReal hntop hbot_μ).symm
      have hp : φ x = (p : EReal) := (EReal.coe_toReal hfin_φ.2.1.ne hfin_φ.2.2.ne').symm
      rw [hp, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
      rw [hu, hp, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      rw [hu, EReal.coe_le_coe_iff]
      linarith
  let C : ℕ → Set ℝ := fun n ↦
    {x ∈ S | extLogPotential μ (x : ℂ) ≤
      ((logPotential eqm (x : ℂ) - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal)}
  have hC_lsc : LowerSemicontinuous
      (fun x : ℝ ↦ extLogPotential μ (x : ℂ) - (logPotential eqm (x : ℂ) : EReal)) := by
    have hlsc_μ := (lowerSemicontinuous_extLogPotential isCompact_deltaSet hμ_compl).comp
      Complex.continuous_ofReal
    intro x₀ a ha
    rcases eq_or_ne a ⊥ with rfl | habot
    · refine Eventually.of_forall fun x ↦ ?_
      change (⊥ : EReal) < extLogPotential μ (x : ℂ) - (logPotential eqm (x : ℂ) : EReal)
      have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ_compl (x : ℂ)).ne'
      rcases eq_or_ne (extLogPotential μ (x : ℂ)) ⊤ with htop | hntop
      · rw [htop, EReal.top_sub_coe]; exact bot_lt_top
      · have heq := (EReal.coe_toReal hntop hbot).symm
        rw [heq, ← EReal.coe_sub]; exact EReal.bot_lt_coe _
    rcases eq_or_ne a ⊤ with rfl | hatop
    · exact absurd ha not_top_lt
    let r : ℝ := a.toReal
    have har : a = (r : EReal) := (EReal.coe_toReal hatop habot).symm
    rw [har] at ha ⊢
    let u₀ : ℝ := logPotential eqm (x₀ : ℂ)
    have hlt_μ : ((r + u₀ : ℝ) : EReal) < extLogPotential μ (x₀ : ℂ) := by
      have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ_compl (x₀ : ℂ)).ne'
      rcases eq_or_ne (extLogPotential μ (x₀ : ℂ)) ⊤ with htop | hntop
      · rw [htop]; exact EReal.coe_lt_top _
      · have heq := (EReal.coe_toReal hntop hbot).symm
        have ha' : (r : EReal) < extLogPotential μ (x₀ : ℂ) - (u₀ : EReal) := ha
        rw [heq, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at ha'
        rw [heq, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, r + u₀ < t ∧ (t : EReal) < extLogPotential μ (x₀ : ℂ) := by
      rcases eq_or_ne (extLogPotential μ (x₀ : ℂ)) ⊤ with htop | hntop
      · exact ⟨r + u₀ + 1, by linarith, htop ▸ EReal.coe_lt_top _⟩
      · have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ_compl (x₀ : ℂ)).ne'
        set p := (extLogPotential μ (x₀ : ℂ)).toReal
        have hp : extLogPotential μ (x₀ : ℂ) = (p : EReal) := (EReal.coe_toReal hntop hbot).symm
        rw [hp, EReal.coe_lt_coe_iff] at hlt_μ
        exact ⟨(r + u₀ + p) / 2, by linarith, by rw [hp, EReal.coe_lt_coe_iff]; linarith⟩
    let δ : ℝ := (t - (r + u₀)) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have h1 : ∀ᶠ x : ℝ in 𝓝 x₀, (t : EReal) < extLogPotential μ (x : ℂ) :=
      hlsc_μ x₀ (t : EReal) ht2
    have h2 : ∀ᶠ x : ℝ in 𝓝 x₀, logPotential eqm (x : ℂ) < u₀ + δ :=
      (hpot_cont.comp Complex.continuous_ofReal).continuousAt.tendsto
        (Iio_mem_nhds (by dsimp [u₀]; linarith))
    filter_upwards [h1, h2] with x hx1 hx2
    change (r : EReal) < extLogPotential μ (x : ℂ) - (logPotential eqm (x : ℂ) : EReal)
    have hbot := (lt_of_le_of_lt bot_le hx1).ne'
    rcases eq_or_ne (extLogPotential μ (x : ℂ)) ⊤ with htop | hntop
    · rw [htop, EReal.top_sub_coe]; exact EReal.coe_lt_top _
    · have hp : extLogPotential μ (x : ℂ) = ((extLogPotential μ (x : ℂ)).toReal : EReal) :=
        (EReal.coe_toReal hntop hbot).symm
      rw [hp, EReal.coe_lt_coe_iff] at hx1
      rw [hp, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      dsimp only [δ] at hx2; linarith
  have hC_comp (n : ℕ) : IsCompact (C n) := by
    have heq : C n = S ∩
        {x : ℝ | extLogPotential μ (x : ℂ) - (logPotential eqm (x : ℂ) : EReal) ≤
          (((-((n : ℝ) + 1)⁻¹ : ℝ) : EReal))} := by
      ext x
      simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ_compl (x : ℂ)).ne'
      rcases eq_or_ne (extLogPotential μ (x : ℂ)) ⊤ with htop | hntop
      · rw [htop, EReal.top_sub_coe, top_le_iff, top_le_iff]
        constructor <;> intro h <;> exact absurd h (EReal.coe_ne_top _)
      · have hp : extLogPotential μ (x : ℂ) = ((extLogPotential μ (x : ℂ)).toReal : EReal) :=
          (EReal.coe_toReal hntop hbot).symm
        rw [hp, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
    rw [heq]
    exact hS_comp.of_isClosed_subset
      (Measure.isClosed_support.inter (hC_lsc.isClosed_preimage _)) Set.inter_subset_left
  have hC_sub_E (n : ℕ) : C n ⊆ E := fun x ⟨hxS, hle⟩ ↦ by
    by_contra hxnE
    have hge := hle_diff_on_SE x ⟨hxS, hxnE⟩
    have hlt : ((logPotential eqm (x : ℂ) - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) <
        (logPotential eqm (x : ℂ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])
    exact not_lt_of_ge (hge.trans hle) hlt
  have hC_cap (n : ℕ) : Complex.logCapacity (Complex.ofReal '' C n) = 0 :=
    (isZeroCapacity_iff _).1 hE_cap (C n) (hC_sub_E n) (hC_comp n)
  obtain ⟨η, hη_m, hη_compl, hη_univ, hη_top, hη_lb⟩ :=
    exists_evansBarrier_of_compact_seq hC_comp (fun n ↦ (Set.sep_subset _ _).trans hS_sub) hC_cap
  have hμ_icc : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [← deltaSet_def]
  have heqm_icc : eqm (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [← deltaSet_def]
  have hη_icc : η (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [← deltaSet_def]
  refine eq_of_logPotential_le_of_compl_deltaSet hμ_compl heqm_compl
    (hμ_univ.trans heqm_univ.symm) ?_
  intro z₀ hz₀
  by_contra hlt_z₀; push Not at hlt_z₀
  let δ : ℝ := (logPotential eqm z₀ - logPotential μ z₀) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htend := PaperLib.MeasureTheory.tendsto_logPotential_sub_cocompact
    isCompact_Icc isCompact_Icc hμ_icc heqm_icc (hμ_univ.trans heqm_univ.symm)
  obtain ⟨K₀, hK₀, hK₀_bd⟩ :=
    (hasBasis_cocompact.tendsto_left_iff.1 htend) (Iio δ) (Iio_mem_nhds hδ)
  obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.exists_norm_le
  let R : ℝ := max (max R₀ ‖z₀‖) 2 + 2
  have hR2 : 2 < R := by dsimp [R]; linarith [le_max_right (max R₀ ‖z₀‖) 2]
  have hz₀_U : z₀ ∈ Metric.ball (0 : ℂ) R \ (Complex.ofReal '' S) := by
    refine ⟨?_, fun ⟨t, ht, heq⟩ ↦ ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; dsimp [R]
      linarith [le_max_right R₀ ‖z₀‖, le_max_left (max R₀ ‖z₀‖) 2]
    · have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact (mem_deltaSet_iff t).1 (hS_sub ht)
      rw [← heq] at hz₀; linarith
  have hz₀_out : z₀ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := fun ⟨t, ht, heq⟩ ↦ by
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
    rw [← heq] at hz₀; linarith
  have hlogη_lt : extLogPotential η z₀ = (logPotential η z₀ : EReal) :=
    extLogPotential_eq_coe_logPotential_of_notMem_Icc hη_icc hz₀_out
  let M_η : ℝ := max (Real.log (R + 1)) |logPotential η z₀| + 1
  have hM_η : 0 < M_η := by positivity
  let θ : ℝ := δ / M_η
  have hθ : 0 < θ := div_pos hδ hM_η
  let μθ : Measure ℝ := μ + ENNReal.ofReal θ • η
  have : IsFiniteMeasure (ENNReal.ofReal θ • η) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hμθ_compl : μθ deltaSetᶜ = 0 := by simp [μθ, hμ_compl, hη_compl]
  have hμθ_eq (z : ℂ) :
      extLogPotential μθ z = extLogPotential μ z + ((θ : ℝ) : EReal) * extLogPotential η z :=
    add_mul_extLogPotential_pos hμ_compl hη_compl hθ z
  have hU_open : IsOpen (Metric.ball (0 : ℂ) R \ (Complex.ofReal '' S)) :=
    isOpen_ball.sdiff (hS_comp.image Complex.continuous_ofReal).isClosed
  have hU_bdd : Bornology.IsBounded (Metric.ball (0 : ℂ) R \ (Complex.ofReal '' S)) :=
    isBounded_ball.subset Set.sdiff_subset
  have hU_conn : IsPreconnected (Metric.ball (0 : ℂ) R \ (Complex.ofReal '' S)) :=
    isPreconnected_ball_sdiff_ofReal hR2 hS_sub
  have hharm :
      HarmonicOnNhd (logPotential eqm) (Metric.ball (0 : ℂ) R \ (Complex.ofReal '' S)) :=
    (harmonicOnNhd_logPotential_compl hS_comp hS_supp).mono fun z hz ↦ hz.2
  have hθR : θ * Real.log (R + 1) ≤ δ := by
    have hlog_nn : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
    have h1 : Real.log (R + 1) ≤ M_η := by
      dsimp [M_η]; linarith [le_max_left (Real.log (R + 1)) |logPotential η z₀|]
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_η]
    exact mul_le_mul_of_nonneg_left h1 hδ.le
  have hθz₀ : θ * logPotential η z₀ ≤ δ := by
    have h1 : logPotential η z₀ ≤ M_η := by
      dsimp [M_η]
      linarith [le_abs_self (logPotential η z₀),
        le_max_right (Real.log (R + 1)) |logPotential η z₀|]
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_η]
    exact mul_le_mul_of_nonneg_left h1 hδ.le
  have hbd_U := harmonic_sub_extLogPotential_le_of_frontier_le hU_open hU_bdd hU_conn hharm
    hμθ_compl (C := 2 * δ) (fun ξ hξ ε hε ↦ ?_) z₀ hz₀_U
  · have hμz₀ : extLogPotential μ z₀ = (logPotential μ z₀ : EReal) :=
      extLogPotential_eq_coe_logPotential_of_notMem_Icc hμ_icc hz₀_out
    rw [hμθ_eq z₀, hμz₀, hlogη_lt, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hbd_U
    dsimp [δ] at hbd_U hθz₀
    linarith
  · have hξ_mem : ξ ∈ frontier (Metric.ball (0 : ℂ) R) ∪ (Complex.ofReal '' S) := by
      have hsub := frontier_inter_subset (Metric.ball (0 : ℂ) R) (Complex.ofReal '' S)ᶜ
      rw [frontier_compl] at hsub
      rcases hsub hξ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr ((hS_comp.image Complex.continuous_ofReal).isClosed.frontier_subset h2)
    rcases hξ_mem with hξ_sph | ⟨x, hxS, rfl⟩
    · have hξR : ‖ξ‖ = R := by
        simpa [frontier_ball (0 : ℂ) (by linarith : R ≠ 0), mem_sphere_zero_iff_norm] using hξ_sph
      refine ⟨Metric.ball ξ 1, ball_mem_nhds ξ zero_lt_one, fun z ⟨hzV, hzU⟩ ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hzV
      have hz_gt : R₀ < ‖z‖ := by
        have h1 : R - 1 < ‖z‖ := by
          linarith [norm_sub_norm_le ξ z, norm_sub_rev ξ z]
        dsimp [R] at h1
        linarith [le_max_left R₀ ‖z₀‖, le_max_left (max R₀ ‖z₀‖) 2]
      have hz_not_K : z ∉ K₀ := fun hmem ↦ by linarith [hR₀ z hmem]
      have hdiff_δ : logPotential eqm z - logPotential μ z < δ := by
        simpa using hK₀_bd hz_not_K
      have hz_out : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := fun ⟨t, ht, heq⟩ ↦ by
        have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
        have h1 : R - 1 < ‖z‖ := by
          linarith [norm_sub_norm_le ξ z, norm_sub_rev ξ z]
        rw [← heq] at h1
        linarith
      have hz_ballR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hzU.1
      have hμ_eq : extLogPotential μ z = (logPotential μ z : EReal) :=
        extLogPotential_eq_coe_logPotential_of_notMem_Icc hμ_icc hz_out
      have hη_ge : ((-Real.log (R + 1) : ℝ) : EReal) ≤ extLogPotential η z :=
        (EReal.coe_le_coe_iff.2 (neg_le_neg (Real.log_le_log (by positivity)
          (by linarith)))).trans (hη_lb z)
      have hmul_η : ((-(θ * Real.log (R + 1)) : ℝ) : EReal) ≤
          ((θ : ℝ) : EReal) * extLogPotential η z := by
        rw [show (-(θ * Real.log (R + 1)) : ℝ) = θ * (-Real.log (R + 1)) by ring]
        exact ereal_coe_mul_le_mul hθ hη_ge
      rw [hμθ_eq z, hμ_eq]
      calc (logPotential eqm z : EReal) -
              ((logPotential μ z : EReal) + ((θ : ℝ) : EReal) * extLogPotential η z)
          ≤ (logPotential eqm z : EReal) -
              ((logPotential μ z : EReal) + ((-(θ * Real.log (R + 1)) : ℝ) : EReal)) :=
            EReal.sub_le_sub le_rfl (add_le_add le_rfl hmul_η)
        _ = ((logPotential eqm z - logPotential μ z + θ * Real.log (R + 1) : ℝ) : EReal) := by
            rw [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring
        _ ≤ ((2 * δ + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
    · have hf_ev : ∀ᶠ z in 𝓝 (x : ℂ), logPotential eqm z < logPotential eqm (x : ℂ) + ε / 2 :=
        hpot_cont.continuousAt.tendsto (Iio_mem_nhds (by linarith))
      have hbot_μ : ⊥ < extLogPotential μ (x : ℂ) :=
        bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ_compl (x : ℂ)
      have hη_ge : ((-Real.log (R + 1) : ℝ) : EReal) ≤ extLogPotential η (x : ℂ) := by
        have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact (mem_deltaSet_iff x).1 (hS_sub hxS)
        exact (EReal.coe_le_coe_iff.2 (neg_le_neg (Real.log_le_log (by positivity)
          (by linarith)))).trans (hη_lb (x : ℂ))
      have hlsc_μθ := lowerSemicontinuous_extLogPotential isCompact_deltaSet hμθ_compl
      have hlt_μθ : ((logPotential eqm (x : ℂ) - 2 * δ - ε / 2 : ℝ) : EReal) <
          extLogPotential μθ (x : ℂ) := by
        by_cases hB_mem : ∃ n : ℕ, x ∈ C n
        · obtain ⟨n, hn⟩ := hB_mem
          have htop : extLogPotential μθ (x : ℂ) = ⊤ := by
            rw [hμθ_eq (x : ℂ), hη_top n x hn, EReal.coe_mul_top_of_pos hθ,
              EReal.add_top_of_ne_bot hbot_μ.ne']
          rw [htop]; exact EReal.coe_lt_top _
        · push Not at hB_mem
          have hμ_ge : (logPotential eqm (x : ℂ) : EReal) ≤ extLogPotential μ (x : ℂ) := by
            by_contra hnot; push Not at hnot
            rcases eq_or_ne (extLogPotential μ (x : ℂ)) ⊤ with htop | hntop
            · rw [htop] at hnot; exact not_top_lt hnot
            · set u := (extLogPotential μ (x : ℂ)).toReal
              have hu : extLogPotential μ (x : ℂ) = (u : EReal) :=
                (EReal.coe_toReal hntop hbot_μ.ne').symm
              rw [hu, EReal.coe_lt_coe_iff] at hnot
              obtain ⟨n, hn⟩ :=
                exists_nat_one_div_lt (by linarith : 0 < logPotential eqm (x : ℂ) - u)
              rw [one_div] at hn
              exact hB_mem n ⟨hxS, by rw [hu, EReal.coe_le_coe_iff]; linarith⟩
          have hmul_η : ((-(θ * Real.log (R + 1)) : ℝ) : EReal) ≤
              ((θ : ℝ) : EReal) * extLogPotential η (x : ℂ) := by
            rw [show (-(θ * Real.log (R + 1)) : ℝ) = θ * (-Real.log (R + 1)) by ring]
            exact ereal_coe_mul_le_mul hθ hη_ge
          have hlb : ((logPotential eqm (x : ℂ) - θ * Real.log (R + 1) : ℝ) : EReal) ≤
              extLogPotential μθ (x : ℂ) := by
            rw [hμθ_eq (x : ℂ), sub_eq_add_neg, EReal.coe_add]
            exact add_le_add hμ_ge hmul_η
          exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hlb
      have hμθ_ev := hlsc_μθ (x : ℂ)
        ((logPotential eqm (x : ℂ) - 2 * δ - ε / 2 : ℝ) : EReal) hlt_μθ
      obtain ⟨V, hV, hV_sub⟩ := (hf_ev.and hμθ_ev).exists_mem
      refine ⟨V, hV, fun z ⟨hzV, _⟩ ↦ ?_⟩
      obtain ⟨hfz, hμz⟩ := hV_sub z hzV
      have hbot_z : ⊥ < extLogPotential μθ z :=
        bot_lt_extLogPotential_of_compact isCompact_deltaSet hμθ_compl z
      rcases eq_or_ne (extLogPotential μθ z) ⊤ with htop | hntop
      · rw [htop]; simp
      · set v := (extLogPotential μθ z).toReal
        have hv : extLogPotential μθ z = (v : EReal) := (EReal.coe_toReal hntop hbot_z.ne').symm
        change ((logPotential eqm (x : ℂ) - 2 * δ - ε / 2 : ℝ) : EReal) <
          extLogPotential μθ z at hμz
        rw [hv, EReal.coe_lt_coe_iff] at hμz
        rw [hv, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith

/-- **Max-min characterization of the equilibrium constant** (`\eqref{eqConstant}`):
`eqConstant τ φ` equals `min_{x ∈ Δ} (U^λ(x) + φ(x))` and the supremum of
`min_{x ∈ Δ} (U^μ(x) + φ(x))` over `IsMassSupported τ μ deltaSet`. -/
theorem eqConstant_eq_sSup_sInf {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → EReal} (hφ : IsContinuousField φ) :
    (eqConstant τ φ : EReal) =
        sInf ((fun x : ℝ ↦ extLogPotential (weightedEquilibriumMeasure τ φ) (x : ℂ) + φ x) ''
          deltaSet) ∧
      (eqConstant τ φ : EReal) =
        sSup {s : EReal | ∃ μ : Measure ℝ, IsMassSupported τ μ deltaSet ∧
          s = sInf ((fun x : ℝ ↦ extLogPotential μ (x : ℂ) + φ x) '' deltaSet)} := by
  set eqm := weightedEquilibriumMeasure τ φ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ.isAdmissibleField
  obtain ⟨_, _, heqm_univ, _⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  have hS_ne : eqm.support.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h0 : eqm Set.univ = 0 := by
      have hc := Measure.measure_compl_support (μ := eqm)
      rwa [hem, Set.compl_empty] at hc
    rw [heqm_univ] at h0
    exact (ENNReal.ofReal_pos.2 hτ).ne' h0
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hx₀_d := heqm_supp.support_subset isClosed_deltaSet hx₀
  have hsInf_eq : (eqConstant τ φ : EReal) =
      sInf ((fun x : ℝ ↦ extLogPotential eqm (x : ℂ) + φ x) '' deltaSet) := by
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact eqConstant_le_extLogPotential_add_field_on_deltaSet hτ hφ hx
    · have hmem : extLogPotential eqm (x₀ : ℂ) + φ x₀ ∈
          (fun x : ℝ ↦ extLogPotential eqm (x : ℂ) + φ x) '' deltaSet := ⟨x₀, hx₀_d, rfl⟩
      exact (sInf_le hmem).trans
        (extLogPotential_weightedEquilibrium_add_field_eq_on_support hτ hφ x₀ hx₀).le
  refine ⟨hsInf_eq, ?_⟩
  refine le_antisymm (le_sSup ⟨eqm, heqm_supp, hsInf_eq⟩) (sSup_le ?_)
  rintro _ ⟨μ, hμ, rfl⟩
  by_contra hlt; push Not at hlt
  have hge_all : ∀ x ∈ deltaSet \ ∅, (eqConstant τ φ : EReal) ≤ extLogPotential μ (x : ℂ) + φ x :=
    fun x hx ↦ hlt.le.trans (sInf_le ⟨x, hx.1, rfl⟩)
  have hμ_eq := eq_weightedEquilibriumMeasure_of_qe_le hτ hφ hμ ⟨∅, isZeroCapacity_empty, hge_all⟩
  rw [hμ_eq, ← hsInf_eq] at hlt
  exact lt_irrefl _ hlt

end Papers.arxiv_2501_09199
