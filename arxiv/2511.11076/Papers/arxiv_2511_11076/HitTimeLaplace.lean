module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.AlternativeConstruction

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Conditional Laplace Transforms and First-Step Hitting Systems

Formalization of the conditional Laplace transforms `f_i`, `f_i^n`, `F_i^n = 1 - f_i^n`,
directional waiting-time Laplace transforms `φ_i^±`, `Φ_i^±`, the one-step shift Markov
expectation identity, and the first-step linear systems `\eqref{eqn: system for f}` and
`\eqref{eqn: system for F}` from Section 5.3 (`\label{preliminaries}`) of Pilipenko and
Tkachenko (`arXiv:2511.11076`).

## Main declarations

* `ennrealExpNeg`, `explosionLaplace`, `hitTimeLaplace`, `hitTimeLaplaceDefect`.
* `rightWaitLaplace`, `leftWaitLaplace`, `rightWaitDefect`, `leftWaitDefect`,
  `rightWaitLaplace_pos_and_lt_one`, `leftWaitLaplace_pos_and_lt_one`.
* `shiftOneCtrw`, `integral_step_mul_shiftOneCtrw`, `canonicalHitTime_eq_step_add_shift`,
  `canonicalExplosionTime_eq_step_add_shift`, `canonicalCtrwMeasure_apply_eq_lintegral`.
* `hitTimeLaplace_self`, `hitTimeLaplace_zero`, `hitTimeLaplace_step`,
  `hitTimeLaplaceDefect_self`, `hitTimeLaplaceDefect_zero`, `hitTimeLaplaceDefect_step`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex` (Section 5.3,
`\label{preliminaries}`, lines 527–583):
* Definitions of `f_i`, `f_i^n`, `F_i^n`, `φ_i^±`, `Φ_i^±`.
* `\eqref{eqn: system for f}`: `hitTimeLaplace_self`, `hitTimeLaplace_zero`, `hitTimeLaplace_step`.
* `\eqref{eqn: system for F}`: `hitTimeLaplaceDefect_self`, `hitTimeLaplaceDefect_zero`,
  `hitTimeLaplaceDefect_step`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Extended-Real Exponential and Laplace Transforms -/

/-- Extended-real Laplace kernel `t ↦ e^{-t}` on `ℝ≥0∞`, vanishing at `⊤`. -/
noncomputable def ennrealExpNeg (t : ℝ≥0∞) : ℝ :=
  if t = ⊤ then 0 else Real.exp (-t.toReal)

/-- Definitional expansion of `ennrealExpNeg`. -/
theorem ennrealExpNeg_def (t : ℝ≥0∞) :
    ennrealExpNeg t = if t = ⊤ then 0 else Real.exp (-t.toReal) := (rfl)

@[simp] theorem ennrealExpNeg_top : ennrealExpNeg ⊤ = 0 := by simp [ennrealExpNeg_def]

@[simp] theorem ennrealExpNeg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ennrealExpNeg (ENNReal.ofReal r) = Real.exp (-r) := by
  simp [ennrealExpNeg_def, ENNReal.toReal_ofReal hr]

@[simp] theorem ennrealExpNeg_zero : ennrealExpNeg 0 = 1 := by
  simpa using ennrealExpNeg_ofReal le_rfl

theorem ennrealExpNeg_nonneg (t : ℝ≥0∞) : 0 ≤ ennrealExpNeg t := by
  rw [ennrealExpNeg_def]; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem ennrealExpNeg_le_one (t : ℝ≥0∞) : ennrealExpNeg t ≤ 1 := by
  rw [ennrealExpNeg_def]; split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)

theorem ennrealExpNeg_anti : Antitone ennrealExpNeg := by
  intro a b hab
  by_cases hb : b = ⊤
  · subst hb; rw [ennrealExpNeg_top]; exact ennrealExpNeg_nonneg a
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    rw [ennrealExpNeg_def, ennrealExpNeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha, Real.exp_le_exp, neg_le_neg_iff]
    exact ENNReal.toReal_mono hb hab

theorem ennrealExpNeg_add (a b : ℝ≥0∞) :
    ennrealExpNeg (a + b) = ennrealExpNeg a * ennrealExpNeg b := by
  by_cases ha : a = ⊤
  · subst ha; simp
  · by_cases hb : b = ⊤
    · subst hb; simp
    · have hab : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
      rw [ennrealExpNeg_def, ennrealExpNeg_def, ennrealExpNeg_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hab, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb, ENNReal.toReal_add ha hb, neg_add, Real.exp_add]

theorem measurable_ennrealExpNeg : Measurable ennrealExpNeg := by
  rw [show ennrealExpNeg = fun t : ℝ≥0∞ ↦ if t = ⊤ then 0 else Real.exp (-t.toReal) from
    funext ennrealExpNeg_def]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (Real.measurable_exp.comp (measurable_id.ennreal_toReal.neg))

theorem continuous_ennrealExpNeg : Continuous ennrealExpNeg := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = ⊤
  · subst ht; rw [ContinuousAt, ennrealExpNeg_top, Metric.tendsto_nhds]
    intro ε hε
    let R : ℝ := max 0 (-Real.log (ε / 2))
    filter_upwards [Ioi_mem_nhds (lt_top_iff_ne_top.mpr (ENNReal.ofReal_ne_top (r := R)))] with s hs
    by_cases hs_top : s = ⊤
    · subst hs_top; simpa using hε
    · rw [ennrealExpNeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs_top,
        Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
      have hR_le : R ≤ s.toReal :=
        (ENNReal.toReal_ofReal (le_max_left 0 _)).symm.trans_le (ENNReal.toReal_mono hs_top hs.le)
      have hlog : -Real.log (ε / 2) ≤ s.toReal := (le_max_right 0 _).trans hR_le
      calc Real.exp (-s.toReal) ≤ Real.exp (Real.log (ε / 2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = ε / 2 := Real.exp_log (half_pos hε)
        _ < ε := half_lt_self hε
  · have hev : ∀ᶠ s in 𝓝 t, ennrealExpNeg s = Real.exp (-s.toReal) := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      rw [ennrealExpNeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    rw [ContinuousAt, ennrealExpNeg_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      ((ENNReal.continuousAt_toReal ht).neg)).congr' (EventuallyEq.symm hev)

/-- Conditional Laplace transform `f_i = mathsf{E}_i e^{-σ_∞}` of the moment of explosion
starting from state `i`. -/
noncomputable def explosionLaplace (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (i : ℕ) : ℝ :=
  ∫ ω, ennrealExpNeg (canonicalCtrwExplosionTime ω)
    ∂(canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus)

/-- Definitional expansion of `explosionLaplace`. -/
theorem explosionLaplace_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) :
    explosionLaplace p μPlus μMinus i = ∫ ω, ennrealExpNeg (canonicalCtrwExplosionTime ω)
      ∂(canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus) := (rfl)

/-- Conditional Laplace transform `f_i^n = mathsf{E}_i e^{-σ_n}` of the first hitting time of `n`
starting from state `i`. -/
noncomputable def hitTimeLaplace (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (n i : ℕ) : ℝ :=
  ∫ ω, ennrealExpNeg (canonicalCtrwHitTime n ω)
    ∂(canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus)

/-- Definitional expansion of `hitTimeLaplace`. -/
theorem hitTimeLaplace_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (n i : ℕ) :
    hitTimeLaplace p μPlus μMinus n i = ∫ ω, ennrealExpNeg (canonicalCtrwHitTime n ω)
      ∂(canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus) := (rfl)

theorem hitTimeLaplace_nonneg {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (n i : ℕ) :
    0 ≤ hitTimeLaplace p μPlus μMinus n i := by
  rw [hitTimeLaplace_def]; exact integral_nonneg fun ω ↦ ennrealExpNeg_nonneg _

/-- Laplace transform defect `F_i^n = 1 - f_i^n = 1 - mathsf{E}_i e^{-σ_n}`. -/
noncomputable def hitTimeLaplaceDefect (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (n i : ℕ) : ℝ := 1 - hitTimeLaplace p μPlus μMinus n i

/-- Definitional expansion of `hitTimeLaplaceDefect`. -/
theorem hitTimeLaplaceDefect_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (n i : ℕ) :
    hitTimeLaplaceDefect p μPlus μMinus n i = 1 - hitTimeLaplace p μPlus μMinus n i := (rfl)

/-- Directional Laplace transform `φ_i^+ = mathsf{E} e^{-τ_i^+}` of the right waiting time at
`i`. -/
noncomputable def rightWaitLaplace (μPlus : ℕ → Measure ℝ) (i : ℕ) : ℝ :=
  ∫ x, Real.exp (-x) ∂(μPlus i)

/-- Definitional expansion of `rightWaitLaplace`. -/
theorem rightWaitLaplace_def (μPlus : ℕ → Measure ℝ) (i : ℕ) :
    rightWaitLaplace μPlus i = ∫ x, Real.exp (-x) ∂(μPlus i) := (rfl)

/-- Directional Laplace transform `φ_i^- = mathsf{E} e^{-τ_i^-}` of the left waiting time at `i`. -/
noncomputable def leftWaitLaplace (μMinus : ℕ → Measure ℝ) (i : ℕ) : ℝ :=
  ∫ x, Real.exp (-x) ∂(μMinus i)

/-- Definitional expansion of `leftWaitLaplace`. -/
theorem leftWaitLaplace_def (μMinus : ℕ → Measure ℝ) (i : ℕ) :
    leftWaitLaplace μMinus i = ∫ x, Real.exp (-x) ∂(μMinus i) := (rfl)

/-- Right waiting-time Laplace defect `Φ_i^+ = 1 - φ_i^+`. -/
noncomputable def rightWaitDefect (μPlus : ℕ → Measure ℝ) (i : ℕ) : ℝ :=
  1 - rightWaitLaplace μPlus i

/-- Definitional expansion of `rightWaitDefect`. -/
theorem rightWaitDefect_def (μPlus : ℕ → Measure ℝ) (i : ℕ) :
    rightWaitDefect μPlus i = 1 - rightWaitLaplace μPlus i := (rfl)

/-- Left waiting-time Laplace defect `Φ_i^- = 1 - φ_i^-`. -/
noncomputable def leftWaitDefect (μMinus : ℕ → Measure ℝ) (i : ℕ) : ℝ :=
  1 - leftWaitLaplace μMinus i

/-- Definitional expansion of `leftWaitDefect`. -/
theorem leftWaitDefect_def (μMinus : ℕ → Measure ℝ) (i : ℕ) :
    leftWaitDefect μMinus i = 1 - leftWaitLaplace μMinus i := (rfl)

/-! ### 2. Measurability, Full-Measure Support, and One-Step Shift Decomposition -/

private lemma measurable_canonicalChain (k : ℕ) : Measurable (canonicalChain k) :=
  (measurable_pi_apply k).comp measurable_fst

private lemma measurable_canonicalTauPlus (i k : ℕ) : Measurable (canonicalTauPlus i k) :=
  (measurable_pi_apply (i, k)).comp (measurable_fst.comp measurable_snd)

private lemma measurable_canonicalTauMinus (i k : ℕ) : Measurable (canonicalTauMinus i k) :=
  (measurable_pi_apply (i, k)).comp (measurable_snd.comp measurable_snd)

private lemma integrable_of_bounded_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hbdd : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbdd x)

private lemma abs_integral_le_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hbdd : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C :=
  abs_integral_le_integral_abs.trans
    ((integral_mono (integrable_of_bounded_meas hf hbdd).norm (integrable_const C) hbdd).trans
      (by simp))

lemma ae_canonicalCtrw_tau_pos {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀] {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus,
      ∀ i k : ℕ, 0 < canonicalTauPlus i k ω ∧ 0 < canonicalTauMinus i k ω := by
  have := hμ.1; have := hμ.2.1
  have hae_pos : ∀ {f : CanonicalCtrwSpace → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ],
      Measurable f → (canonicalCtrwMeasure ν₀ p μPlus μMinus).map f = μ → μ (Ioi 0) = 1 →
      ∀ᵐ ω ∂canonicalCtrwMeasure ν₀ p μPlus μMinus, 0 < f ω := fun {f μ} _ hf hmap h1 ↦ by
    rw [ae_iff, ← Set.compl_ofPred, show {ω | 0 < f ω}ᶜ = f ⁻¹' (Ioi 0)ᶜ from by ext ω; simp,
      ← Measure.map_apply hf measurableSet_Ioi.compl, hmap,
      prob_compl_eq_zero_iff measurableSet_Ioi]; exact h1
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro k
  refine (hae_pos (measurable_canonicalTauPlus i k) ?_ (hμ.2.2.1 i)).and
    (hae_pos (measurable_canonicalTauMinus i k) ?_ (hμ.2.2.2 i))
  · rw [show canonicalTauPlus i k =
        (fun u : (ℕ × ℕ) → ℝ ↦ u (i, k)) ∘ Prod.fst ∘ Prod.snd from rfl,
      canonicalCtrwMeasure_def,
      ← Measure.map_map (measurable_pi_apply (i, k)) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval]
  · rw [show canonicalTauMinus i k =
        (fun v : (ℕ × ℕ) → ℝ ↦ v (i, k)) ∘ Prod.snd ∘ Prod.snd from rfl,
      canonicalCtrwMeasure_def,
      ← Measure.map_map (measurable_pi_apply (i, k)) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval]

lemma canonicalCtrwHitTime_eq_meas_of_pos {n : ℕ} {ω : CanonicalCtrwSpace}
    (hpos : ∀ i k : ℕ, 0 < canonicalTauPlus i k ω ∧ 0 < canonicalTauMinus i k ω) :
    canonicalCtrwHitTime n ω = canonicalCtrwHitTimeMeas n ω := by
  rw [canonicalCtrwHitTime_def, canonicalCtrwHitTimeMeas_def,
    ctrwHitTime_eq_jumpTime_chainHitStep hpos n, chainHitStep_canonicalChain_eq_hittingAfter]
  cases hittingAfter (fun k x ↦ x k) {n} 0 ω.1 <;> rfl

lemma ae_canonicalCtrwHitTime_eq_meas_of_wait {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    canonicalCtrwHitTime n =ᵐ[canonicalCtrwMeasure ν₀ p μPlus μMinus]
      canonicalCtrwHitTimeMeas n := by
  filter_upwards [ae_canonicalCtrw_tau_pos hμ] with ω hpos
  exact canonicalCtrwHitTime_eq_meas_of_pos hpos

lemma aemeasurable_canonicalCtrwHitTime {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    AEMeasurable (canonicalCtrwHitTime n) (canonicalCtrwMeasure ν₀ p μPlus μMinus) :=
  (measurable_canonicalCtrwHitTimeMeas n).aemeasurable.congr
    (ae_canonicalCtrwHitTime_eq_meas_of_wait hμ n).symm

lemma aemeasurable_canonicalCtrwExplosionTime {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    AEMeasurable canonicalCtrwExplosionTime (canonicalCtrwMeasure ν₀ p μPlus μMinus) :=
  AEMeasurable.liminf fun n ↦ aemeasurable_canonicalCtrwHitTime hμ n

lemma integrable_ennrealExpNeg_of_aemeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    Integrable (fun ω ↦ ennrealExpNeg (f ω)) μ := by
  refine Integrable.of_bound
    (measurable_ennrealExpNeg.comp_aemeasurable hf).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (ennrealExpNeg_nonneg _)]; exact ennrealExpNeg_le_one _

lemma integrable_ennrealExpNeg_hitTime {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    Integrable (fun ω ↦ ennrealExpNeg (canonicalCtrwHitTime n ω))
      (canonicalCtrwMeasure ν₀ p μPlus μMinus) := by
  have := hμ.1; have := hμ.2.1
  exact integrable_ennrealExpNeg_of_aemeasurable (aemeasurable_canonicalCtrwHitTime hμ n)

lemma integrable_ennrealExpNeg_explosionTime {ν₀ : Measure ℕ} [IsProbabilityMeasure ν₀]
    {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) :
    Integrable (fun ω ↦ ennrealExpNeg (canonicalCtrwExplosionTime ω))
      (canonicalCtrwMeasure ν₀ p μPlus μMinus) := by
  have := hμ.1; have := hμ.2.1
  exact integrable_ennrealExpNeg_of_aemeasurable (aemeasurable_canonicalCtrwExplosionTime hμ)

lemma rightWaitLaplace_pos_and_lt_one {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    0 < rightWaitLaplace μPlus i ∧ rightWaitLaplace μPlus i < 1 := by
  have : IsProbabilityMeasure (μPlus i) := hμ.1 i
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-x)) (μPlus i) := by
    refine Integrable.of_bound (Real.measurable_exp.comp measurable_neg).aestronglyMeasurable 1 ?_
    filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ioi).mpr (hμ.2.2.1 i))]
      with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [show 0 < x by simpa using hx])
  refine ⟨?_, ?_⟩
  · rw [rightWaitLaplace_def, integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le) hint_exp,
      show Function.support (fun x : ℝ ↦ Real.exp (-x)) = Set.univ from by
        ext x; simp [(Real.exp_pos (-x)).ne'], measure_univ]
    exact zero_lt_one
  · let g : ℝ → ℝ := (fun _ : ℝ ↦ (1 : ℝ)) - fun x ↦ Real.exp (-x)
    have hg_pos : 0 < ∫ x : ℝ, g x ∂(μPlus i) := by
      rw [integral_pos_iff_support_of_nonneg_ae _ ((integrable_const (1 : ℝ)).sub hint_exp)]
      · have hsub : Ioi (0 : ℝ) ⊆
            Function.support ((fun _ : ℝ ↦ (1 : ℝ)) - fun x ↦ Real.exp (-x)) := fun x hx ↦ by
          simp only [Pi.sub_apply, Function.mem_support, ne_eq, sub_eq_zero]
          intro heq
          simp only [eq_comm (a := (1 : ℝ)), Real.exp_eq_one_iff, neg_eq_zero] at heq
          linarith [show (0 : ℝ) < x from hx]
        calc (0 : ℝ≥0∞) < 1 := zero_lt_one
          _ = (μPlus i) (Ioi 0) := (hμ.2.2.1 i).symm
          _ ≤ (μPlus i) (Function.support ((fun _ : ℝ ↦ (1 : ℝ)) - fun x ↦ Real.exp (-x))) :=
            measure_mono hsub
      · filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ioi).mpr (hμ.2.2.1 i))]
          with x hx
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [show 0 < x by simpa using hx]))
    have hsub_eq : ∫ x : ℝ, g x ∂(μPlus i) =
        (∫ _ : ℝ, (1 : ℝ) ∂(μPlus i)) - ∫ x : ℝ, Real.exp (-x) ∂(μPlus i) :=
      integral_sub (integrable_const (1 : ℝ)) hint_exp
    rw [hsub_eq, integral_const, probReal_univ, one_smul, ← rightWaitLaplace_def] at hg_pos
    linarith

lemma leftWaitLaplace_pos_and_lt_one {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    0 < leftWaitLaplace μMinus i ∧ leftWaitLaplace μMinus i < 1 :=
  rightWaitLaplace_pos_and_lt_one ⟨hμ.2.1, hμ.1, hμ.2.2.2, hμ.2.2.1⟩ i

/-- One-step trajectory and waiting-time shift on `CanonicalCtrwSpace`. -/
def shiftOneCtrw (ω : CanonicalCtrwSpace) : CanonicalCtrwSpace :=
  (shift ℕ ω.1, fun ik : ℕ × ℕ ↦ ω.2.1 (ik.1, ik.2 + 1),
    fun ik : ℕ × ℕ ↦ ω.2.2 (ik.1, ik.2 + 1))

/-- Definitional expansion of `shiftOneCtrw`. -/
lemma shiftOneCtrw_def (ω : CanonicalCtrwSpace) :
    shiftOneCtrw ω = (shift ℕ ω.1, fun ik : ℕ × ℕ ↦ ω.2.1 (ik.1, ik.2 + 1),
      fun ik : ℕ × ℕ ↦ ω.2.2 (ik.1, ik.2 + 1)) := (rfl)

lemma measurable_shiftOneCtrw : Measurable shiftOneCtrw :=
  ((measurable_shift_iterate 1).comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun ik : ℕ × ℕ ↦ measurable_canonicalTauPlus ik.1 (ik.2 + 1)).prodMk
      (measurable_pi_iff.mpr fun ik : ℕ × ℕ ↦ measurable_canonicalTauMinus ik.1 (ik.2 + 1)))

lemma chainHitStep_zero_eq_one_add_shift {x : ℕ → ℕ} {n : ℕ} (hx0 : x 0 ≠ n) :
    chainHitStep (fun k w ↦ w k) n x = 1 + chainHitStep (fun k w ↦ w k) n (shift ℕ x) := by
  have hchs : ∀ y : ℕ → ℕ, chainHitStep (fun k w ↦ w k) n y =
      sInf {m : WithTop ℕ | ∃ k : ℕ, (k : WithTop ℕ) = m ∧ y k = n} := fun _ ↦ rfl
  apply WithTop.eq_of_forall_le_coe_iff; rintro (_ | k)
  · refine iff_of_false (not_le_of_gt ?_) ?_
    · by_contra! hle
      have hne : {m : WithTop ℕ | ∃ j : ℕ, (j : WithTop ℕ) = m ∧ x j = n}.Nonempty := by
        by_contra! hemp; rw [hchs, hemp, sInf_empty] at hle
        exact not_le_of_gt (WithTop.coe_lt_top 0) hle
      obtain ⟨j, hjm, hj⟩ := csInf_mem hne
      have hle' : (j : WithTop ℕ) ≤ 0 := by rw [hjm]; exact hle
      have hj0 : j = 0 := Nat.le_zero.mp (WithTop.coe_le_coe.mp hle')
      exact hx0 (hj0 ▸ hj)
    · induction chainHitStep (fun k w ↦ w k) n (shift ℕ x) using WithTop.recTopCoe with
      | top => simp
      | coe j => intro hj; have hj' : 1 + j ≤ 0 := WithTop.coe_le_coe.mp hj; omega
  · have hstep : ∀ (y : ℕ → ℕ) (m : ℕ),
        chainHitStep (fun j w ↦ w j) n y ≤ (m : WithTop ℕ) ↔ ∃ j ≤ m, y j = n := by
      intro y m
      refine ⟨fun hle ↦ ?_, fun ⟨j, hjm, hj⟩ ↦
        (sInf_le (s := {u : WithTop ℕ | ∃ j : ℕ, (j : WithTop ℕ) = u ∧ y j = n})
          ⟨j, rfl, hj⟩).trans (WithTop.coe_le_coe.mpr hjm)⟩
      have hne : {u : WithTop ℕ | ∃ j : ℕ, (j : WithTop ℕ) = u ∧ y j = n}.Nonempty := by
        by_contra! hemp; rw [hchs, hemp, sInf_empty] at hle
        exact not_le_of_gt (WithTop.coe_lt_top m) hle
      obtain ⟨j, hjm, hj⟩ := csInf_mem hne
      have hle' : (j : WithTop ℕ) ≤ m := by rw [hjm]; exact hle
      exact ⟨j, WithTop.coe_le_coe.mp hle', hj⟩
    have h1 : 1 + chainHitStep (fun j w ↦ w j) n (shift ℕ x) ≤ ((k + 1 : ℕ) : WithTop ℕ) ↔
        chainHitStep (fun j w ↦ w j) n (shift ℕ x) ≤ (k : WithTop ℕ) := by
      induction chainHitStep (fun j w ↦ w j) n (shift ℕ x) using WithTop.recTopCoe with
      | top => simp
      | coe j =>
        change WithTop.some (1 + j) ≤ WithTop.some (k + 1) ↔ WithTop.some j ≤ WithTop.some k
        rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega
    refine Iff.trans (hstep x (k + 1)) (Iff.trans ?_ (h1.trans (hstep (shift ℕ x) k)).symm)
    refine ⟨fun ⟨j, hjk, hj⟩ ↦ ?_, fun ⟨j, hjk, hj⟩ ↦
      ⟨j + 1, by omega, by simpa [shift_apply] using hj⟩⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd hj hx0
    · exact ⟨j - 1, by omega,
        by simpa [shift_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hj⟩

lemma canonicalJumpTime_succ_eq_step_add_shift (m : ℕ) (ω : CanonicalCtrwSpace) :
    ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus (m + 1) ω =
      ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω +
        ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m (shiftOneCtrw ω) := by
  rw [ctrwJumpTime_def, Finset.sum_range_succ', add_comm, ctrwJumpTime_def]; congr 1

lemma canonicalHitTime_eq_step_add_shift {n : ℕ} {ω : CanonicalCtrwSpace}
    (h0 : canonicalChain 0 ω ≠ n)
    (hpos : ∀ i k : ℕ, 0 < canonicalTauPlus i k ω ∧ 0 < canonicalTauMinus i k ω) :
    canonicalCtrwHitTime n ω =
      ENNReal.ofReal (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω) +
        canonicalCtrwHitTime n (shiftOneCtrw ω) := by
  have hpos_shift : ∀ i k : ℕ,
      0 < canonicalTauPlus i k (shiftOneCtrw ω) ∧ 0 < canonicalTauMinus i k (shiftOneCtrw ω) :=
    fun i k ↦ hpos i (k + 1)
  have hdef1 : canonicalCtrwHitTime n ω =
      ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n ω := rfl
  have hdef2 : canonicalCtrwHitTime n (shiftOneCtrw ω) =
      ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n (shiftOneCtrw ω) := rfl
  have hstep_eq : chainHitStep canonicalChain n ω =
      1 + chainHitStep canonicalChain n (shiftOneCtrw ω) :=
    chainHitStep_zero_eq_one_add_shift (x := ω.1) h0
  rw [hdef1, hdef2, ctrwHitTime_eq_jumpTime_chainHitStep hpos n,
    ctrwHitTime_eq_jumpTime_chainHitStep hpos_shift n, hstep_eq]
  induction chainHitStep canonicalChain n (shiftOneCtrw ω) using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    change ENNReal.ofReal
        (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus (1 + m) ω) =
      ENNReal.ofReal (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω) +
        ENNReal.ofReal
          (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m (shiftOneCtrw ω))
    rw [Nat.add_comm 1 m, canonicalJumpTime_succ_eq_step_add_shift m ω,
      ENNReal.ofReal_add (ctrwStepDuration_pos (X := canonicalChain) hpos 0).le
        (ctrwJumpTime_nonneg (X := canonicalChain) hpos_shift m)]

lemma canonicalExplosionTime_eq_step_add_shift {ω : CanonicalCtrwSpace}
    (hpos : ∀ i k : ℕ, 0 < canonicalTauPlus i k ω ∧ 0 < canonicalTauMinus i k ω) :
    canonicalCtrwExplosionTime ω =
      ENNReal.ofReal (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω) +
        canonicalCtrwExplosionTime (shiftOneCtrw ω) := by
  let c : ℝ≥0∞ :=
    ENNReal.ofReal (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω)
  have hev : (fun n : ℕ ↦ ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n ω)
      =ᶠ[atTop] (fun n : ℕ ↦ c +
        ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n (shiftOneCtrw ω)) := by
    filter_upwards [eventually_gt_atTop (canonicalChain 0 ω)] with n hn
    exact canonicalHitTime_eq_step_add_shift (by omega) hpos
  have hdef1 : canonicalCtrwExplosionTime ω =
      liminf (fun n : ℕ ↦ ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n ω)
        atTop := rfl
  have hdef2 : canonicalCtrwExplosionTime (shiftOneCtrw ω) =
      liminf (fun n : ℕ ↦
        ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n (shiftOneCtrw ω))
        atTop := rfl
  rw [hdef1, hdef2, liminf_congr hev, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
  have h1 : ∀ m : ℕ, (⨅ n ≥ m, (c +
      ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n (shiftOneCtrw ω))) =
      c + ⨅ n ≥ m, ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n
        (shiftOneCtrw ω) :=
    fun m ↦ by simp_rw [ENNReal.add_iInf]
  simp_rw [h1]; rw [ENNReal.add_iSup]

private lemma map_infinitePi_step_shift (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ℕ) :
    (Measure.infinitePi fun ik : ℕ × ℕ ↦ μ ik.1).map
        (fun u : (ℕ × ℕ) → ℝ ↦ (u (i, 0), fun ik : ℕ × ℕ ↦ u (ik.1, ik.2 + 1))) =
      (μ i).prod (Measure.infinitePi fun ik : ℕ × ℕ ↦ μ ik.1) := by
  let emb : Unit ⊕ (ℕ × ℕ) → ℕ × ℕ :=
    Sum.elim (fun _ ↦ (i, 0)) (fun ik ↦ (ik.1, ik.2 + 1))
  have hemb : Function.Injective emb := by
    rintro (_ | a) (_ | b) h
    · rfl
    · simp [emb] at h
    · simp [emb] at h
    · simp only [emb, Sum.elim_inr, Prod.mk.injEq, add_left_inj] at h
      exact congrArg Sum.inr (Prod.ext h.1 h.2)
  let Q : Measure (Unit ⊕ (ℕ × ℕ) → ℝ) :=
    Measure.infinitePi fun z : Unit ⊕ (ℕ × ℕ) ↦ μ (emb z).1
  let X₁ : (Unit ⊕ (ℕ × ℕ) → ℝ) → ℝ := fun w ↦ w (Sum.inl ())
  let X₂ : (Unit ⊕ (ℕ × ℕ) → ℝ) → ((ℕ × ℕ) → ℝ) := fun w ik ↦ w (Sum.inr ik)
  have hindep : ProbabilityTheory.IndepFun X₁ X₂ Q := by
    have hi : ProbabilityTheory.iIndepFun (fun z (w : Unit ⊕ (ℕ × ℕ) → ℝ) ↦ w z) Q :=
      iIndepFun_infinitePi (P := fun z : Unit ⊕ (ℕ × ℕ) ↦ μ (emb z).1)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
    let S : Set (Unit ⊕ (ℕ × ℕ)) := Set.range Sum.inl
    let T : Set (Unit ⊕ (ℕ × ℕ)) := Set.range Sum.inr
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
    exact (ProbabilityTheory.iIndepFun.indepFun_set S T hdisj hi
      fun _ ↦ measurable_pi_apply _).comp
      (measurable_pi_apply (⟨Sum.inl (), ⟨(), rfl⟩⟩ : S))
      (measurable_pi_iff.mpr fun ik : ℕ × ℕ ↦ measurable_pi_apply (⟨Sum.inr ik, ⟨ik, rfl⟩⟩ : T))
  have hm1 : Measurable (fun w : Unit ⊕ (ℕ × ℕ) → ℝ ↦ (X₁ w, X₂ w)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hm2 : Measurable (fun (u : (ℕ × ℕ) → ℝ) (z : Unit ⊕ (ℕ × ℕ)) ↦ u (emb z)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  rw [show (fun u : (ℕ × ℕ) → ℝ ↦ (u (i, 0), fun ik : ℕ × ℕ ↦ u (ik.1, ik.2 + 1))) =
      (fun w ↦ (X₁ w, X₂ w)) ∘ (fun u z ↦ u (emb z)) from rfl,
    ← Measure.map_map hm1 hm2, Measure.map_infinitePi_infinitePi_of_inj hemb,
    hindep.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable,
    Measure.infinitePi_map_eval _ (Sum.inl ()),
    Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective]
  dsimp only [emb, Sum.elim_inl, Sum.elim_inr]

/-- One-step Markov expectation factorization on `CanonicalCtrwSpace` with respect to the first
embedded jump `canonicalChain 1`, initial waiting times `canonicalTauPlus i 0`,
`canonicalTauMinus i 0`, and shifted path `shiftOneCtrw ω`. -/
lemma integral_step_mul_shiftOneCtrw {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ)
    {w : ℕ → ℝ → ℝ → ℝ} (hw_meas : Measurable (fun q : ℕ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2))
    {C : ℝ} (hC : 0 ≤ C) (hw_bdd : ∀ y t₁ t₂, |w y t₁ t₂| ≤ C)
    {H : CanonicalCtrwSpace → ℝ} (hH_meas : Measurable H) (hH_bdd : ∀ ω, |H ω| ≤ 1) :
    ∫ ω, w (canonicalChain 1 ω) (canonicalTauPlus i 0 ω) (canonicalTauMinus i 0 ω) *
        H (shiftOneCtrw ω) ∂(canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus) =
      ∫ y, (∫ t₁, (∫ t₂, w y t₁ t₂ ∂(μMinus i)) ∂(μPlus i)) *
        (∫ ω', H ω' ∂(canonicalCtrwMeasure (Measure.dirac y) p μPlus μMinus))
        ∂(birthDeathKernel p i) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let κ := birthDeathKernel p
  let M : ℕ → Measure (ℕ → ℕ) := fun y ↦ markovChainLaw (Measure.dirac y) κ
  let PPlus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1
  let PMinus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1
  let gPlus : ((ℕ × ℕ) → ℝ) → ℝ × ((ℕ × ℕ) → ℝ) :=
    fun u ↦ (u (i, 0), fun ik ↦ u (ik.1, ik.2 + 1))
  let gMinus : ((ℕ × ℕ) → ℝ) → ℝ × ((ℕ × ℕ) → ℝ) :=
    fun v ↦ (v (i, 0), fun ik ↦ v (ik.1, ik.2 + 1))
  have hgP : Measurable gPlus :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hgM : Measurable gMinus :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  let F : CanonicalCtrwSpace → ℝ := fun ω ↦
    w (canonicalChain 1 ω) (canonicalTauPlus i 0 ω) (canonicalTauMinus i 0 ω) * H (shiftOneCtrw ω)
  have hF_meas : Measurable F :=
    (hw_meas.comp ((measurable_canonicalChain 1).prodMk
      ((measurable_canonicalTauPlus i 0).prodMk (measurable_canonicalTauMinus i 0)))).mul
      (hH_meas.comp measurable_shiftOneCtrw)
  have hF_bdd : ∀ ω, |F ω| ≤ C := fun ω ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hw_bdd _ _ _) (hH_bdd _) (abs_nonneg _) hC).trans_eq (mul_one C)
  change ∫ ω, F ω ∂((M i).prod (PPlus.prod PMinus)) = _
  rw [integral_prod F (integrable_of_bounded_meas hF_meas hF_bdd)]
  let W : ℕ → ℝ := fun y ↦ ∫ t₁, (∫ t₂, w y t₁ t₂ ∂(μMinus i)) ∂(μPlus i)
  let J : (ℕ → ℕ) → ℝ := fun z ↦ ∫ uv', H (z, uv') ∂(PPlus.prod PMinus)
  have hW_meas : Measurable W := Measurable.of_discrete
  have hJ_meas : Measurable J := hH_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hW1_meas : ∀ y : ℕ, Measurable (fun t₁ : ℝ ↦ ∫ t₂, w y t₁ t₂ ∂(μMinus i)) := fun y ↦
    (hw_meas.comp (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hW1_bdd : ∀ y t₁, |∫ t₂, w y t₁ t₂ ∂(μMinus i)| ≤ C := fun y t₁ ↦
    abs_integral_le_of_bounded
      (hw_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      fun t₂ ↦ hw_bdd _ _ _
  have hW_bdd : ∀ y, |W y| ≤ C := fun y ↦ abs_integral_le_of_bounded (hW1_meas y) (hW1_bdd y)
  have hJ_bdd : ∀ z, |J z| ≤ 1 := fun z ↦
    abs_integral_le_of_bounded (hH_meas.comp (measurable_const.prodMk measurable_id))
      fun uv' ↦ hH_bdd _
  have hx_inner : ∀ x : ℕ → ℕ,
      (∫ uv, F (x, uv) ∂(PPlus.prod PMinus)) = W (x 1) * J (shift ℕ x) := by
    intro x
    let G : (ℝ × ((ℕ × ℕ) → ℝ)) × (ℝ × ((ℕ × ℕ) → ℝ)) → ℝ := fun pq ↦
      w (x 1) pq.1.1 pq.2.1 * H (shift ℕ x, pq.1.2, pq.2.2)
    have hG_meas : Measurable G :=
      (hw_meas.comp (measurable_const.prodMk
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
        (hH_meas.comp (measurable_const.prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
    have hG_int : Integrable G (((μPlus i).prod PPlus).prod ((μMinus i).prod PMinus)) :=
      integrable_of_bounded_meas hG_meas fun pq ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hw_bdd _ _ _) (hH_bdd _) (abs_nonneg _) hC).trans_eq (mul_one C)
    change ∫ uv, G (Prod.map gPlus gMinus uv) ∂(PPlus.prod PMinus) = _
    rw [← integral_map (hgP.prodMap hgM).aemeasurable hG_meas.aestronglyMeasurable,
      ← Measure.map_prod_map PPlus PMinus hgP hgM, map_infinitePi_step_shift μPlus i,
      map_infinitePi_step_shift μMinus i, integral_prod G hG_int]
    have hp1_eq : ∀ p₁ : ℝ × ((ℕ × ℕ) → ℝ),
        (∫ p₂, G (p₁, p₂) ∂((μMinus i).prod PMinus)) =
          (∫ t₂, w (x 1) p₁.1 t₂ ∂(μMinus i)) * (∫ v', H (shift ℕ x, p₁.2, v') ∂PMinus) := fun p₁ ↦
      integral_prod_mul (fun t₂ ↦ w (x 1) p₁.1 t₂) (fun v' ↦ H (shift ℕ x, p₁.2, v'))
    simp_rw [hp1_eq]
    rw [integral_prod_mul (fun t₁ ↦ ∫ t₂, w (x 1) t₁ t₂ ∂(μMinus i))
      (fun u' ↦ ∫ v', H (shift ℕ x, u', v') ∂PMinus)]
    dsimp only [W, J]; congr 1
    rw [integral_prod (fun uv' : ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ) ↦ H (shift ℕ x, uv'.1, uv'.2))
      (integrable_of_bounded_meas
        (hH_meas.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
        fun uv' ↦ hH_bdd _)]
  simp_rw [hx_inner]
  have hdir : (⇑κ ∘ₘ Measure.dirac i) = κ i := Measure.dirac_bind κ.measurable i
  have hM_shift : (M i).map ((shift ℕ)^[1]) = (κ i).bind κ.markovChainKernel := by
    rw [Measure.markovChainLaw_map_shift_iterate, pow_one, hdir, Measure.markovChainLaw_eq_comp]
  let WJ : (ℕ → ℕ) → ℝ := fun z ↦ W (z 0) * J z
  have hWJ_meas : Measurable WJ := (hW_meas.comp (measurable_pi_apply 0)).mul hJ_meas
  have hWJ_bdd : ∀ z, |WJ z| ≤ C := fun z ↦ by
    rw [abs_mul]; exact (mul_le_mul (hW_bdd _) (hJ_bdd _) (abs_nonneg _) hC).trans_eq (mul_one C)
  change ∫ x, WJ ((shift ℕ)^[1] x) ∂(M i) = _
  rw [← integral_map (measurable_shift_iterate 1).aemeasurable hWJ_meas.aestronglyMeasurable,
    hM_shift, Measure.integral_bind κ.markovChainKernel.measurable.aemeasurable
      (integrable_of_bounded_meas hWJ_meas hWJ_bdd)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [Kernel.markovChainKernel_apply]
  have hcongr_z : WJ =ᵐ[M y] fun z ↦ W y * J z := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ y] with z hz0; dsimp only [WJ]; rw [hz0]
  rw [integral_congr_ae hcongr_z, integral_const_mul]
  congr 1
  change ∫ z, (∫ uv', H (z, uv') ∂(PPlus.prod PMinus)) ∂(M y) =
    ∫ ω', H ω' ∂((M y).prod (PPlus.prod PMinus))
  rw [integral_prod H (integrable_of_bounded_meas hH_meas hH_bdd)]

lemma canonicalCtrwMeasure_apply_eq_lintegral (P₀ : Measure ℕ) (p : ℕ → ℝ)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {E : Set CanonicalCtrwSpace} (hE : MeasurableSet E) :
    canonicalCtrwMeasure P₀ p μPlus μMinus E =
      ∫⁻ i, canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus E ∂P₀ := by
  have := hμ.1; have := hμ.2.1
  rw [canonicalCtrwMeasure_def, Measure.prod_apply hE, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (birthDeathKernel p).markovChainKernel.measurable.aemeasurable
      (measurable_measure_prodMk_left hE).aemeasurable]
  refine lintegral_congr fun i ↦ ?_
  rw [Kernel.markovChainKernel_apply, canonicalCtrwMeasure_def, Measure.prod_apply hE]

/-! ### 3. First-Step Systems `\eqref{eqn: system for f}` and `\eqref{eqn: system for F}` -/

private lemma hitTimeLaplace_firstStep {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {n i : ℕ} (hin : i < n) :
    hitTimeLaplace p μPlus μMinus n i =
      ∫ y, (if y = i + 1 then rightWaitLaplace μPlus i else leftWaitLaplace μMinus i) *
        hitTimeLaplace p μPlus μMinus n y ∂(birthDeathKernel p i) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  rw [hitTimeLaplace_def]
  let w : ℕ → ℝ → ℝ → ℝ := fun y t₁ t₂ ↦
    if y = i + 1 then Real.exp (-max 0 t₁) else Real.exp (-max 0 t₂)
  let H : CanonicalCtrwSpace → ℝ := fun ω ↦ ennrealExpNeg (canonicalCtrwHitTimeMeas n ω)
  have hw_meas : Measurable (fun q : ℕ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (Real.measurable_exp.comp ((measurable_const.max (measurable_fst.comp measurable_snd)).neg))
      (Real.measurable_exp.comp ((measurable_const.max (measurable_snd.comp measurable_snd)).neg))
  have hw_bdd : ∀ y t₁ t₂, |w y t₁ t₂| ≤ 1 := fun y t₁ t₂ ↦ by
    dsimp only [w]; split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [le_max_left (0 : ℝ) t₁])
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [le_max_left (0 : ℝ) t₂])
  have hH_meas : Measurable H :=
    measurable_ennrealExpNeg.comp (measurable_canonicalCtrwHitTimeMeas n)
  have hH_bdd : ∀ ω, |H ω| ≤ 1 := fun ω ↦ by
    rw [abs_of_nonneg (ennrealExpNeg_nonneg _)]; exact ennrealExpNeg_le_one _
  have hae : ∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus,
      ennrealExpNeg (canonicalCtrwHitTime n ω) =
        w (canonicalChain 1 ω) (canonicalTauPlus i 0 ω) (canonicalTauMinus i 0 ω) *
          H (shiftOneCtrw ω) := by
    filter_upwards [ae_canonicalCtrw_eval_zero p μPlus μMinus i,
      ae_canonicalCtrw_tau_pos hμ] with ω h0 hpos
    rw [canonicalHitTime_eq_step_add_shift (by change ω.1 0 ≠ n; omega) hpos, ennrealExpNeg_add]
    have hstep0 : ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω =
        if canonicalChain 1 ω = i + 1 then canonicalTauPlus i 0 ω
        else canonicalTauMinus i 0 ω := by
      simp only [ctrwStepDuration_def, canonicalChain_def, h0, zero_add]
      split_ifs with h <;> simp [h]
    have hexp0 : ennrealExpNeg
        (ENNReal.ofReal (ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus 0 ω)) =
        w (canonicalChain 1 ω) (canonicalTauPlus i 0 ω) (canonicalTauMinus i 0 ω) := by
      rw [ennrealExpNeg_ofReal (ctrwStepDuration_pos (X := canonicalChain) hpos 0).le, hstep0]
      dsimp only [w]; split_ifs with h1
      · rw [max_eq_right (hpos i 0).1.le]
      · rw [max_eq_right (hpos i 0).2.le]
    rw [hexp0, congrArg ennrealExpNeg
      (canonicalCtrwHitTime_eq_meas_of_pos (ω := shiftOneCtrw ω) fun j k ↦ hpos j (k + 1))]
  rw [integral_congr_ae hae,
    integral_step_mul_shiftOneCtrw hμ i hw_meas zero_le_one hw_bdd hH_meas hH_bdd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have h_hit : (∫ ω', H ω' ∂(canonicalCtrwMeasure (Measure.dirac y) p μPlus μMinus)) =
      hitTimeLaplace p μPlus μMinus n y := by
    rw [hitTimeLaplace_def]; refine integral_congr_ae ?_
    filter_upwards [ae_canonicalCtrwHitTime_eq_meas_of_wait (ν₀ := Measure.dirac y) (p := p) hμ n]
      with ω' hω'
    dsimp only [H]; rw [hω']
  have hae_max : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], μ (Ioi 0) = 1 →
      (∫ t : ℝ, Real.exp (-max 0 t) ∂μ) = ∫ t : ℝ, Real.exp (-t) ∂μ := fun {μ} _ h1 ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ioi).mpr h1)] with t ht
    rw [max_eq_right (by simpa using ht : 0 < t).le]
  rw [h_hit]; congr 1
  by_cases hy : y = i + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, rightWaitLaplace_def, ← hae_max (hμ.2.2.1 i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
    simp [w, hy, integral_const, probReal_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, leftWaitLaplace_def, ← hae_max (hμ.2.2.2 i)]
    simp_rw [show ∀ t₁ : ℝ, (∫ t₂, w y t₁ t₂ ∂(μMinus i)) =
      ∫ t₂, Real.exp (-max 0 t₂) ∂(μMinus i) from fun t₁ ↦ by simp [w, hy],
      integral_const, probReal_univ, one_smul]

/-- Boundary condition `f_n^n = 1` in `\eqref{eqn: system for f}`. -/
theorem hitTimeLaplace_self {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    hitTimeLaplace p μPlus μMinus n n = 1 := by
  have := hμ.1; have := hμ.2.1
  rw [hitTimeLaplace_def]
  have hae : ∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac n) p μPlus μMinus,
      ennrealExpNeg (canonicalCtrwHitTime n ω) = 1 := by
    filter_upwards [ae_canonicalCtrw_eval_zero p μPlus μMinus n,
      ae_canonicalCtrw_tau_pos hμ] with ω h0 hpos
    have hstep : chainHitStep canonicalChain n ω = 0 :=
      le_antisymm (sInf_le ⟨0, rfl, h0⟩) bot_le
    have hhit : canonicalCtrwHitTime n ω = 0 := by
      change ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n ω = 0
      rw [ctrwHitTime_eq_jumpTime_chainHitStep hpos n, hstep]; simp [ctrwJumpTime_def]
    rw [hhit, ennrealExpNeg_zero]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Reflecting boundary equation `f_0^n = φ_0^+ f_1^n` for `n ≥ 1` in
`\eqref{eqn: system for f}`. -/
theorem hitTimeLaplace_zero {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {n : ℕ} (hn : 1 ≤ n) :
    hitTimeLaplace p μPlus μMinus n 0 =
      rightWaitLaplace μPlus 0 * hitTimeLaplace p μPlus μMinus n 1 := by
  rw [hitTimeLaplace_firstStep hμ (by omega : 0 < n), integral_birthDeathKernel_zero]; simp

/-- Interior first-step equation
`f_i^n = p_i φ_i^+ f_{i+1}^n + (1 - p_i) φ_i^- f_{i-1}^n` for `1 ≤ i < n` in
`\eqref{eqn: system for f}`. -/
theorem hitTimeLaplace_step {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    hitTimeLaplace p μPlus μMinus n i =
      p i * rightWaitLaplace μPlus i * hitTimeLaplace p μPlus μMinus n (i + 1) +
        (1 - p i) * leftWaitLaplace μMinus i * hitTimeLaplace p μPlus μMinus n (i - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨hp0, hp1⟩ := hp.2 (m + 1) hi
  rw [hitTimeLaplace_firstStep hμ hin,
    integral_birthDeathKernel_succ_of_nonneg_of_le_one hp0.le hp1.le]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, ite_true, show m ≠ m + 2 by omega, ite_false]
  ring

/-- Boundary condition `F_n^n = 0` in `\eqref{eqn: system for F}`. -/
theorem hitTimeLaplaceDefect_self {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    hitTimeLaplaceDefect p μPlus μMinus n n = 0 := by
  rw [hitTimeLaplaceDefect_def, hitTimeLaplace_self hμ n, sub_self]

/-- Reflecting boundary equation `F_0^n = Φ_0^+ (1 - F_1^n) + F_1^n` for `n ≥ 1` in
`\eqref{eqn: system for F}`. -/
theorem hitTimeLaplaceDefect_zero {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {n : ℕ} (hn : 1 ≤ n) :
    hitTimeLaplaceDefect p μPlus μMinus n 0 =
      rightWaitDefect μPlus 0 * (1 - hitTimeLaplaceDefect p μPlus μMinus n 1) +
        hitTimeLaplaceDefect p μPlus μMinus n 1 := by
  rw [hitTimeLaplaceDefect_def, hitTimeLaplaceDefect_def, rightWaitDefect_def,
    hitTimeLaplace_zero hμ hn]; ring

/-- Interior first-step defect equation in `\eqref{eqn: system for F}` for `1 ≤ i < n`. -/
theorem hitTimeLaplaceDefect_step {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    hitTimeLaplaceDefect p μPlus μMinus n i =
      p i * rightWaitDefect μPlus i * (1 - hitTimeLaplaceDefect p μPlus μMinus n (i + 1)) +
        (1 - p i) * leftWaitDefect μMinus i *
          (1 - hitTimeLaplaceDefect p μPlus μMinus n (i - 1)) +
        p i * hitTimeLaplaceDefect p μPlus μMinus n (i + 1) +
        (1 - p i) * hitTimeLaplaceDefect p μPlus μMinus n (i - 1) := by
  rw [hitTimeLaplaceDefect_def, hitTimeLaplaceDefect_def, hitTimeLaplaceDefect_def,
    rightWaitDefect_def, leftWaitDefect_def, hitTimeLaplace_step hp hμ hi hin]; ring

end Papers.arxiv_2511_11076
