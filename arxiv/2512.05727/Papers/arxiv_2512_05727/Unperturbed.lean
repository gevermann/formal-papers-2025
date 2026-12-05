module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_05727.UnperturbedEnergy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Analytic Solution in `regionCa γ` and Global Unperturbed Finite-Time Convergence

Formalization of the unperturbed (`d = 0`) harmonic analytic solutions in `regionCa γ`
(Proposition 1, repaired Remark 5) and global unperturbed finite-time convergence on
`quadrantU ∪ regionCa γ` (Section 3 and Section 3.3) from Ruderman and Efimov
(`arXiv:2512.05727v1`).

## Main declarations

- `Papers.«arxiv-2512.05727».harmonicOffsetB`, `Papers.«arxiv-2512.05727».harmonicPhase`,
  `Papers.«arxiv-2512.05727».harmonicFreq`, `Papers.«arxiv-2512.05727».harmonicSolIV`,
  `Papers.«arxiv-2512.05727».harmonicSolII`, `Papers.«arxiv-2512.05727».repairedConvergenceTimeCa`:
  analytic harmonic trajectory parameters, trajectories, and repaired convergence time.
- `Papers.«arxiv-2512.05727».prop1_harmonicSolIV_init`,
  `Papers.«arxiv-2512.05727».prop1_harmonicSolIV_mem_regionCa`,
  `Papers.«arxiv-2512.05727».prop1_harmonicSolIV_ode`,
  `Papers.«arxiv-2512.05727».prop1_harmonicSolIV_abs_control_le`,
  `Papers.«arxiv-2512.05727».prop1_harmonicSolIV_terminal`,
  `Papers.«arxiv-2512.05727».prop1_harmonicSolIV_isModifiedQCSol`,
  `Papers.«arxiv-2512.05727».prop1_harmonicSolIV_unique`,
  `Papers.«arxiv-2512.05727».prop1_harmonicSolII_*`: full existence, invariance, ODE, control
  amplitude bound `|u| ≤ γ`, finite-time arrival, and uniqueness on `regionCa γ`.
- `Papers.«arxiv-2512.05727».unperturbedConvergenceTime`,
  `Papers.«arxiv-2512.05727».unperturbedSol`,
  `Papers.«arxiv-2512.05727».unperturbed_finite_time_convergence`,
  `Papers.«arxiv-2512.05727».unperturbedSol_mem_regionCa_after_transientTime`,
  `Papers.«arxiv-2512.05727».section3_numerical_gain_admissible`: global unperturbed trajectory,
  finite-time convergence to the origin, uniqueness on `quadrantU ∪ regionCa γ`, and numerical
  gain admissibility (`γ = 100`).

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{sec:3:sub:2}`, `\label{prop:1}`, `\label{eq:3:1:1}`–`\label{eq:3:1:7}`:
    `harmonicOffsetB`, `harmonicPhase`, `harmonicFreq`, `harmonicSolIV`, `harmonicSolII`,
    `prop1_harmonicSolIV_*`, `prop1_harmonicSolII_*`.
  - `\label{rem:5}`, `\label{eq:3:1:8}`: `repairedConvergenceTimeCa`,
    `repairedConvergenceTimeCa_eq_phase_div_freq`.
  - `\label{sec:3}`, `\label{sec:3:sub:3}`: `unperturbedConvergenceTime`, `unperturbedSol`,
    `unperturbed_finite_time_convergence`, `unperturbedSol_mem_regionCa_after_transientTime`,
    `section3_numerical_gain_admissible`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_05727

private lemma isACOn_of_acInt' {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) : ODE.IsAbsolutelyContinuousOn f a b := by
  refine ODE.isAbsolutelyContinuousOn_iff.mpr ⟨deriv f, hf.intervalIntegrable_deriv, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  linarith [(hf.mono hsub).integral_deriv_eq_sub]

private lemma acInt_clm' (L : ℝ × ℝ →L[ℝ] ℝ) {x : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ L (x t)) a b := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx
  have hvL : IntervalIntegrable (fun s ↦ L (v s)) volume a b :=
    ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩
  refine (((LipschitzWith.const (L (x a))).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hvL.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; have h0 := congrArg L (hrep t ht); rw [map_add] at h0
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  dsimp only [Pi.add_apply]; rw [L.intervalIntegral_comp_comm (hv.mono_set hsub), ← h0]

private lemma tendsto_nhdsLT' {x : ℝ → ℝ × ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hc : ContinuousOn x (Set.Ici 0)) : Tendsto x (𝓝[<] t₀) (𝓝 (x t₀)) := by
  have hm : Set.Ici (0 : ℝ) ∈ 𝓝[<] t₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Ioi 0, Ioi_mem_nhds ht₀, fun _ hu ↦ le_of_lt hu.1⟩
  exact (hc t₀ (mem_Ici.mpr ht₀.le)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hm))

private lemma Ico_mem_nhdsLT' {t₀ : ℝ} (ht₀ : 0 < t₀) : Set.Ico 0 t₀ ∈ 𝓝[<] t₀ := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Ioi 0, Ioi_mem_nhds ht₀, fun _ hu ↦ ⟨hu.1.le, hu.2⟩⟩

private lemma isModifiedQCSol_concat' {γ s : ℝ} (hs : 0 ≤ s) {x₁ x₂ : ℝ → ℝ × ℝ}
    (h₁ : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) 0 s x₁)
    (h₂ : IsModifiedQCSol γ 0 x₂) (hmatch : x₂ 0 = x₁ s) :
    IsModifiedQCSol γ 0 (fun t ↦ if t ≤ s then x₁ t else x₂ (t - s)) := by
  set x : ℝ → ℝ × ℝ := fun t ↦ if t ≤ s then x₁ t else x₂ (t - s)
  have hx_le : ∀ t ≤ s, x t = x₁ t := fun _ ht ↦ ite_eq_left ht
  have hx_ge : ∀ t ≥ s, x t = x₂ (t - s) := fun _ ht ↦
    ht.eq_or_lt.elim (fun h ↦ by simp [x, ← h, hmatch]) (fun hlt ↦ ite_eq_right (not_le_of_gt hlt))
  have hcont : ContinuousOn x (Set.Ici 0) := by
    have hu : Set.Ici (0 : ℝ) = Set.Icc 0 s ∪ Set.Ici s := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t s).imp (fun h ↦ ⟨ht, h⟩) id, fun h ↦ h.elim And.left hs.trans⟩
    rw [hu]
    exact ContinuousOn.union_of_isClosed
      ((h₁.isAbsolutelyContinuousOn.continuousOn hs).congr fun t ht ↦ hx_le t ht.2)
      (((isModifiedQCSol_iff.mp h₂).1.comp (continuous_id.sub continuous_const).continuousOn
        fun _ ht ↦ sub_nonneg.mpr ht).congr fun t ht ↦ hx_ge t ht) isClosed_Icc isClosed_Ici
  rw [isModifiedQCSol_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨hcont, fun T hT ↦ ?_⟩
  rcases le_or_gt T s with hTs | hsT
  · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ :=
      ODE.isNonautDiffInclusionSolOn_iff.mp (h₁.mono le_rfl hT.le hTs)
    refine ODE.isNonautDiffInclusionSolOn_iff.mpr
      ⟨v₁, hv₁, fun t ht ↦ by rw [hx_le t (ht.2.trans hTs), hx_le 0 hs]; exact hrep₁ t ht, ?_⟩
    filter_upwards [hae₁, ae_restrict_mem measurableSet_Icc] with t ht hm
    rwa [hx_le t (hm.2.trans hTs)]
  · have h₂s : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) s T
        (fun t ↦ x₂ (t - s)) := by
      obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
        ((isModifiedQCSol_iff.mp h₂).2 (T - s) (sub_pos.mpr hsT))
      refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨fun u ↦ v₂ (u - s),
        by simpa only [zero_add, sub_add_cancel] using hv₂.comp_sub_right s, fun t ht ↦ ?_, ?_⟩
      · dsimp only
        have hc : ∫ u in s..t, v₂ (u - s) = ∫ u in (0 : ℝ)..(t - s), v₂ u := by
          simpa only [sub_self] using
            intervalIntegral.integral_comp_sub_right v₂ s (a := s) (b := t)
        rw [hc, sub_self]; exact hrep₂ (t - s) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
      · rw [ae_restrict_iff' measurableSet_Icc] at hae₂ ⊢
        have hq := (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae
          hae₂
        filter_upwards [hq] with t ht hm
        simpa only [modifiedQCInclusion_def, sub_add_cancel, Pi.zero_apply] using
          ht ⟨sub_nonneg.mpr hm.1, sub_le_sub_right hm.2 s⟩
    rcases hs.eq_or_lt with rfl | _
    · obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp h₂s
      refine ODE.isNonautDiffInclusionSolOn_iff.mpr
        ⟨v₂, hv₂, fun t ht ↦ by rw [hx_ge t ht.1, hx_ge 0 le_rfl]; exact hrep₂ t ht, ?_⟩
      filter_upwards [hae₂, ae_restrict_mem measurableSet_Icc] with t ht hm
      rwa [hx_ge t hm.1]
    · exact h₁.concat hs hsT.le h₂s (by simpa using hmatch)

/-! ## 1. Analytic Solution in `regionCa γ`: Proposition 1 and Repaired Remark 5 -/

section RegionCaAnalytic

/-- Harmonic offset $B = \frac{\gamma x_1^2(0)}{2 \gamma x_1(0) - x_2^2(0)}$ (`\label{eq:3:1:3}`).
-/
noncomputable def harmonicOffsetB (γ : ℝ) (x₀ : ℝ × ℝ) : ℝ :=
  γ * x₀.1 ^ 2 / (2 * γ * x₀.1 - x₀.2 ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».harmonicOffsetB`. -/
theorem harmonicOffsetB_def (γ : ℝ) (x₀ : ℝ × ℝ) :
    harmonicOffsetB γ x₀ = γ * x₀.1 ^ 2 / (2 * γ * x₀.1 - x₀.2 ^ 2) := rfl

/-- Harmonic phase $\phi = \pi + \arccos(1 - x_2^2(0)/(\gamma x_1(0)))$ (`\label{eq:3:1:4}`). -/
noncomputable def harmonicPhase (γ : ℝ) (x₀ : ℝ × ℝ) : ℝ :=
  Real.pi + Real.arccos (1 - x₀.2 ^ 2 / (γ * x₀.1))

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».harmonicPhase`. -/
theorem harmonicPhase_def (γ : ℝ) (x₀ : ℝ × ℝ) :
    harmonicPhase γ x₀ = Real.pi + Real.arccos (1 - x₀.2 ^ 2 / (γ * x₀.1)) := rfl

/-- Harmonic frequency $\omega = \sqrt{\gamma / B}$ (`\label{eq:3:1:4}`). -/
noncomputable def harmonicFreq (γ : ℝ) (x₀ : ℝ × ℝ) : ℝ := Real.sqrt (γ / harmonicOffsetB γ x₀)

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».harmonicFreq`. -/
theorem harmonicFreq_def (γ : ℝ) (x₀ : ℝ × ℝ) :
    harmonicFreq γ x₀ = Real.sqrt (γ / harmonicOffsetB γ x₀) := rfl

/-- Harmonic trajectory in quadrant IV (`\label{eq:3:1:1}`, `\label{eq:3:1:2}`). -/
noncomputable def harmonicSolIV (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (-(γ / harmonicFreq γ x₀ ^ 2) * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀) +
      harmonicOffsetB γ x₀,
    (γ / harmonicFreq γ x₀) * Real.sin (harmonicFreq γ x₀ * t + harmonicPhase γ x₀))

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».harmonicSolIV`. -/
theorem harmonicSolIV_def (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    harmonicSolIV γ x₀ t =
      (-(γ / harmonicFreq γ x₀ ^ 2) * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀) +
          harmonicOffsetB γ x₀,
        (γ / harmonicFreq γ x₀) * Real.sin (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) := rfl

/-- Harmonic trajectory in quadrant II (origin reflection of `harmonicSolIV`). -/
noncomputable def harmonicSolII (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := -harmonicSolIV γ (-x₀) t

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».harmonicSolII`. -/
theorem harmonicSolII_def (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    harmonicSolII γ x₀ t = -harmonicSolIV γ (-x₀) t := rfl

/-- Repaired finite convergence time in `regionCa γ` (`\label{rem:5}`, `\label{eq:3:1:8}`). -/
noncomputable def repairedConvergenceTimeCa (γ : ℝ) (x₀ : ℝ × ℝ) : ℝ :=
  |x₀.1| * (Real.pi - Real.arccos (1 - x₀.2 ^ 2 / (γ * |x₀.1|))) /
    Real.sqrt (2 * γ * |x₀.1| - x₀.2 ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».repairedConvergenceTimeCa`. -/
theorem repairedConvergenceTimeCa_def (γ : ℝ) (x₀ : ℝ × ℝ) :
    repairedConvergenceTimeCa γ x₀ =
      |x₀.1| * (Real.pi - Real.arccos (1 - x₀.2 ^ 2 / (γ * |x₀.1|))) /
        Real.sqrt (2 * γ * |x₀.1| - x₀.2 ^ 2) := rfl

/-- Origin-reflection invariance of `repairedConvergenceTimeCa`. -/
@[simp, grind =]
theorem repairedConvergenceTimeCa_neg (γ : ℝ) (x₀ : ℝ × ℝ) :
    repairedConvergenceTimeCa γ (-x₀) = repairedConvergenceTimeCa γ x₀ := by
  simp [repairedConvergenceTimeCa_def, Prod.fst_neg, Prod.snd_neg]

/-- Nonnegativity of `repairedConvergenceTimeCa`. -/
theorem repairedConvergenceTimeCa_nonneg (γ : ℝ) (x₀ : ℝ × ℝ) :
    0 ≤ repairedConvergenceTimeCa γ x₀ := by
  rw [repairedConvergenceTimeCa_def]
  exact div_nonneg (mul_nonneg (abs_nonneg x₀.1) (sub_nonneg.mpr (Real.arccos_le_pi _)))
    (Real.sqrt_nonneg _)

/-- Simplification of `repairedConvergenceTimeCa` when `0 < x₀.1`. -/
theorem repairedConvergenceTimeCa_eq_of_fst_pos {γ : ℝ} {x₀ : ℝ × ℝ} (hx1 : 0 < x₀.1) :
    repairedConvergenceTimeCa γ x₀ =
      x₀.1 * (Real.pi - Real.arccos (1 - x₀.2 ^ 2 / (γ * x₀.1))) /
        Real.sqrt (2 * γ * x₀.1 - x₀.2 ^ 2) := by
  rw [repairedConvergenceTimeCa_def, abs_of_pos hx1]

private lemma harmonicParams_props {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ) (hx1 : 0 < x₀.1)
    (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1) :
    0 < harmonicOffsetB γ x₀ ∧
      harmonicFreq γ x₀ = Real.sqrt (2 * γ * x₀.1 - x₀.2 ^ 2) / x₀.1 ∧
      0 < harmonicFreq γ x₀ ∧ γ / harmonicFreq γ x₀ ^ 2 = harmonicOffsetB γ x₀ ∧
      Real.pi ≤ harmonicPhase γ x₀ ∧ harmonicPhase γ x₀ < 2 * Real.pi ∧
      (x₀.2 ≠ 0 → Real.pi < harmonicPhase γ x₀) := by
  have hD : 0 < 2 * γ * x₀.1 - x₀.2 ^ 2 := sub_pos.mpr hpar
  have hB : 0 < harmonicOffsetB γ x₀ := by
    rw [harmonicOffsetB_def]; exact div_pos (mul_pos hγ (sq_pos_of_pos hx1)) hD
  have hω_eq : harmonicFreq γ x₀ = Real.sqrt (2 * γ * x₀.1 - x₀.2 ^ 2) / x₀.1 := by
    have hdiv : γ / harmonicOffsetB γ x₀ = (2 * γ * x₀.1 - x₀.2 ^ 2) / x₀.1 ^ 2 := by
      rw [harmonicOffsetB_def]; field_simp [hγ.ne', hx1.ne', hD.ne']
    rw [harmonicFreq_def, hdiv, Real.sqrt_div hD.le, Real.sqrt_sq hx1.le]
  have hω : 0 < harmonicFreq γ x₀ := hω_eq ▸ div_pos (Real.sqrt_pos.mpr hD) hx1
  have hB_eq : γ / harmonicFreq γ x₀ ^ 2 = harmonicOffsetB γ x₀ := by
    rw [harmonicFreq_def, Real.sq_sqrt (div_pos hγ hB).le]; field_simp [hγ.ne', hB.ne']
  let c : ℝ := 1 - x₀.2 ^ 2 / (γ * x₀.1)
  have hgt : -1 < c := by
    linarith [(div_lt_iff₀ (mul_pos hγ hx1)).mpr (by linarith : x₀.2 ^ 2 < 2 * (γ * x₀.1))]
  refine ⟨hB, hω_eq, hω, hB_eq, by rw [harmonicPhase_def]; linarith [Real.arccos_nonneg c],
    by rw [harmonicPhase_def]; linarith [Real.arccos_lt_pi.mpr hgt], fun hx2 ↦ ?_⟩
  have hlt : c < 1 := by linarith [div_pos (sq_pos_of_ne_zero hx2) (mul_pos hγ hx1)]
  rw [harmonicPhase_def]; linarith [Real.arccos_pos.mpr hlt]

/-- Equivalence of `repairedConvergenceTimeCa γ x₀` and `(2 * π - φ) / ω` (`\label{rem:5}`,
`\label{eq:3:1:6}`, `\label{eq:3:1:8}`). -/
theorem repairedConvergenceTimeCa_eq_phase_div_freq {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ)
    (hx1 : 0 < x₀.1) (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1) :
    repairedConvergenceTimeCa γ x₀ =
      (2 * Real.pi - harmonicPhase γ x₀) / harmonicFreq γ x₀ := by
  rw [repairedConvergenceTimeCa_eq_of_fst_pos hx1, (harmonicParams_props hγ hx1 hpar).2.1,
    harmonicPhase_def, show 2 * Real.pi - (Real.pi + Real.arccos (1 - x₀.2 ^ 2 / (γ * x₀.1))) =
      Real.pi - Real.arccos (1 - x₀.2 ^ 2 / (γ * x₀.1)) by ring, div_div_eq_mul_div,
    mul_comm (Real.pi - Real.arccos _) x₀.1]

private lemma regionCa_iv_params {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ) (hx1 : 0 < x₀.1) :
    0 < γ ∧ x₀.2 < 0 ∧ x₀.2 ^ 2 < 2 * γ * x₀.1 := by
  rw [mem_regionCa_iff, mem_quadrantC_iff, abs_of_pos hx1] at hx₀
  exact ⟨by nlinarith [sq_nonneg x₀.2, hx₀.2], by nlinarith, hx₀.2⟩

private lemma harmonicSolIV_init_term {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ) (hx1 : 0 < x₀.1)
    (hx2 : x₀.2 ≤ 0) (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1) :
    harmonicSolIV γ x₀ 0 = x₀ ∧ harmonicSolIV γ x₀ (repairedConvergenceTimeCa γ x₀) = 0 := by
  obtain ⟨_, hω_eq, hω, hB_eq, _, _, _⟩ := harmonicParams_props hγ hx1 hpar
  have hD : 0 < 2 * γ * x₀.1 - x₀.2 ^ 2 := sub_pos.mpr hpar
  refine ⟨?_, ?_⟩
  · let c : ℝ := 1 - x₀.2 ^ 2 / (γ * x₀.1)
    have hgt : -1 ≤ c := by
      linarith [(div_le_iff₀ (mul_pos hγ hx1)).mpr (by linarith : x₀.2 ^ 2 ≤ 2 * (γ * x₀.1))]
    have hle : c ≤ 1 := by linarith [div_nonneg (sq_nonneg x₀.2) (mul_pos hγ hx1).le]
    have hcos : Real.cos (harmonicPhase γ x₀) = -c := by
      rw [harmonicPhase_def, add_comm, Real.cos_add_pi, Real.cos_arccos hgt hle]
    have hsin : Real.sin (harmonicPhase γ x₀) =
        x₀.2 * Real.sqrt (2 * γ * x₀.1 - x₀.2 ^ 2) / (γ * x₀.1) := by
      rw [harmonicPhase_def, add_comm, Real.sin_add_pi, Real.sin_arccos]
      have h1c : 1 - c ^ 2 = (x₀.2 ^ 2 * (2 * γ * x₀.1 - x₀.2 ^ 2)) / (γ * x₀.1) ^ 2 := by
        dsimp only [c]; field_simp [hγ.ne', hx1.ne']; ring
      rw [h1c, Real.sqrt_div (mul_nonneg (sq_nonneg _) hD.le), Real.sqrt_sq (mul_pos hγ hx1).le,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonpos hx2]; ring
    have h1c_eq : 1 + c = (2 * γ * x₀.1 - x₀.2 ^ 2) / (γ * x₀.1) := by
      dsimp only [c]; field_simp [hγ.ne', hx1.ne']; ring
    have hfst : harmonicOffsetB γ x₀ * (1 + c) = x₀.1 := by
      rw [harmonicOffsetB_def, h1c_eq, div_mul_div_comm,
        show γ * x₀.1 ^ 2 * (2 * γ * x₀.1 - x₀.2 ^ 2) =
          x₀.1 * ((2 * γ * x₀.1 - x₀.2 ^ 2) * (γ * x₀.1)) by ring]
      exact mul_div_cancel_right₀ x₀.1 (mul_ne_zero hD.ne' (mul_pos hγ hx1).ne')
    rw [harmonicSolIV_def, mul_zero, zero_add, hB_eq, hcos, hsin, hω_eq]
    ext
    · rw [show -harmonicOffsetB γ x₀ * -c + harmonicOffsetB γ x₀ =
        harmonicOffsetB γ x₀ * (1 + c) by ring, hfst]
    · set s := Real.sqrt (2 * γ * x₀.1 - x₀.2 ^ 2)
      have hs : s ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      calc γ / (s / x₀.1) * (x₀.2 * s / (γ * x₀.1))
          = x₀.2 * (γ * x₀.1 * s) / (γ * x₀.1 * s) := by field_simp [hγ.ne', hx1.ne', hs]
        _ = x₀.2 := mul_div_cancel_right₀ x₀.2 (mul_ne_zero (mul_pos hγ hx1).ne' hs)
  · have hang : harmonicFreq γ x₀ * repairedConvergenceTimeCa γ x₀ + harmonicPhase γ x₀ =
        2 * Real.pi := by
      rw [repairedConvergenceTimeCa_eq_phase_div_freq hγ hx1 hpar]; field_simp [hω.ne']; ring
    rw [harmonicSolIV_def, hang, Real.cos_two_pi, Real.sin_two_pi, hB_eq]; ext <;> simp

private lemma harmonicSolIV_mem_regionCa_of_param {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ)
    (hx1 : 0 < x₀.1) (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1) :
    (∀ t ∈ Set.Ico 0 (repairedConvergenceTimeCa γ x₀), 0 < (harmonicSolIV γ x₀ t).1) ∧
      (∀ t ∈ Set.Ioo 0 (repairedConvergenceTimeCa γ x₀),
        harmonicSolIV γ x₀ t ∈ regionCa γ ∧ (harmonicSolIV γ x₀ t).2 < 0) ∧
      (x₀.2 ≠ 0 → harmonicSolIV γ x₀ 0 ∈ regionCa γ ∧ (harmonicSolIV γ x₀ 0).2 < 0) := by
  obtain ⟨hB, _, hω, hB_eq, _, hφ_lt, hφ_gt⟩ := harmonicParams_props hγ hx1 hpar
  have hT_eq := repairedConvergenceTimeCa_eq_phase_div_freq hγ hx1 hpar
  have hω_sq : harmonicFreq γ x₀ ^ 2 = γ / harmonicOffsetB γ x₀ := by
    rw [harmonicFreq_def, Real.sq_sqrt (div_pos hγ hB).le]
  have hcoord : ∀ t : ℝ,
      (harmonicSolIV γ x₀ t).1 =
        harmonicOffsetB γ x₀ * (1 - Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) ∧
      (harmonicSolIV γ x₀ t).2 =
        (γ / harmonicFreq γ x₀) * Real.sin (harmonicFreq γ x₀ * t + harmonicPhase γ x₀) ∧
      2 * γ * (harmonicSolIV γ x₀ t).1 - (harmonicSolIV γ x₀ t).2 ^ 2 =
        γ * harmonicOffsetB γ x₀ *
          (1 - Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) ^ 2 := fun t ↦ by
    have hsq : (γ / harmonicFreq γ x₀) ^ 2 = γ * harmonicOffsetB γ x₀ := by
      rw [div_pow, hω_sq]; field_simp [hγ.ne', hB.ne']
    refine ⟨by rw [harmonicSolIV_def, hB_eq]; ring, by rw [harmonicSolIV_def], ?_⟩
    rw [harmonicSolIV_def, hB_eq]; set α := harmonicFreq γ x₀ * t + harmonicPhase γ x₀
    calc 2 * γ * (-harmonicOffsetB γ x₀ * Real.cos α + harmonicOffsetB γ x₀) -
          (γ / harmonicFreq γ x₀ * Real.sin α) ^ 2
        = 2 * (γ * harmonicOffsetB γ x₀) * (1 - Real.cos α) -
            (γ / harmonicFreq γ x₀) ^ 2 * Real.sin α ^ 2 := by ring
      _ = 2 * (γ * harmonicOffsetB γ x₀) * (1 - Real.cos α) -
            (γ * harmonicOffsetB γ x₀) * (1 - Real.cos α ^ 2) := by rw [hsq, Real.sin_sq]
      _ = γ * harmonicOffsetB γ x₀ * (1 - Real.cos α) ^ 2 := by ring
  have hangle_lt : ∀ t ∈ Set.Ico 0 (repairedConvergenceTimeCa γ x₀),
      harmonicFreq γ x₀ * t + harmonicPhase γ x₀ < 2 * Real.pi := fun t ht ↦ by
    have hmul : harmonicFreq γ x₀ * t < 2 * Real.pi - harmonicPhase γ x₀ :=
      (mul_lt_mul_of_pos_left ht.2 hω).trans_eq (by rw [hT_eq]; field_simp [hω.ne'])
    linarith
  have hcos_lt : ∀ {α : ℝ}, Real.pi ≤ α → α < 2 * Real.pi → Real.cos α < 1 := fun {α} h1 h2 ↦ by
    have hcos := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨Real.pi_pos.le, le_rfl⟩
      (show α - Real.pi < Real.pi by linarith)
    rw [show α = (α - Real.pi) + Real.pi by ring, Real.cos_add_pi]
    rw [Real.cos_pi] at hcos; linarith
  have hmem_of : ∀ t : ℝ, Real.pi < harmonicFreq γ x₀ * t + harmonicPhase γ x₀ →
      harmonicFreq γ x₀ * t + harmonicPhase γ x₀ < 2 * Real.pi →
      harmonicSolIV γ x₀ t ∈ regionCa γ ∧ (harmonicSolIV γ x₀ t).2 < 0 := fun t h1 h2 ↦ by
    set α := harmonicFreq γ x₀ * t + harmonicPhase γ x₀
    have hsin : Real.sin α < 0 := by
      rw [show α = (α - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith))
    have hcos := hcos_lt h1.le h2
    have h1p : 0 < (harmonicSolIV γ x₀ t).1 := (hcoord t).1 ▸ mul_pos hB (sub_pos.mpr hcos)
    have h2n : (harmonicSolIV γ x₀ t).2 < 0 :=
      (hcoord t).2.1 ▸ mul_neg_of_pos_of_neg (div_pos hγ hω) hsin
    have hpt : (harmonicSolIV γ x₀ t).2 ^ 2 < 2 * γ * |(harmonicSolIV γ x₀ t).1| := by
      rw [abs_of_pos h1p]
      linarith [(hcoord t).2.2, mul_pos (mul_pos hγ hB) (sq_pos_of_pos (sub_pos.mpr hcos))]
    exact ⟨mem_regionCa_iff.mpr ⟨mem_quadrantC_iff.mpr (mul_neg_of_pos_of_neg h1p h2n), hpt⟩, h2n⟩
  refine ⟨fun t ht ↦ (hcoord t).1 ▸ mul_pos hB (sub_pos.mpr
      (hcos_lt (by nlinarith [mul_nonneg hω.le ht.1]) (hangle_lt t ht))),
    fun t ht ↦ hmem_of t (by nlinarith [mul_pos hω ht.1]) (hangle_lt t ⟨ht.1.le, ht.2⟩),
    fun hx2 ↦ hmem_of 0 (by simpa only [mul_zero, zero_add] using hφ_gt hx2)
      (by simpa only [mul_zero, zero_add] using hφ_lt)⟩

private lemma harmonicSolIV_ode_of_param {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ) (hx1 : 0 < x₀.1)
    (hx2 : x₀.2 ≤ 0) (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1) :
    (∀ t : ℝ, HasDerivAt (harmonicSolIV γ x₀)
      ((harmonicSolIV γ x₀ t).2,
        γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) t) ∧
    (∀ t ∈ Set.Ico 0 (repairedConvergenceTimeCa γ x₀),
      controlLaw γ (harmonicSolIV γ x₀ t) =
        γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) := by
  obtain ⟨hB, _, hω, hB_eq, _, _, _⟩ := harmonicParams_props hγ hx1 hpar
  have hderiv : ∀ t : ℝ, HasDerivAt (harmonicSolIV γ x₀)
      ((harmonicSolIV γ x₀ t).2,
        γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ harmonicFreq γ x₀ * s + harmonicPhase γ x₀)
        (harmonicFreq γ x₀) t :=
      (((hasDerivAt_id t).const_mul (harmonicFreq γ x₀)).fun_add
        (hasDerivAt_const t (harmonicPhase γ x₀))).congr_deriv (by simp)
    have hcos : HasDerivAt
        (fun s ↦ -(γ / harmonicFreq γ x₀ ^ 2) *
            Real.cos (harmonicFreq γ x₀ * s + harmonicPhase γ x₀) + harmonicOffsetB γ x₀)
        ((harmonicSolIV γ x₀ t).2) t :=
      ((((Real.hasDerivAt_cos _).comp t hlin).const_mul (-(γ / harmonicFreq γ x₀ ^ 2))).fun_add
        (hasDerivAt_const t (harmonicOffsetB γ x₀))).congr_deriv (by
          rw [harmonicSolIV_def]; field_simp [hω.ne']; ring)
    have hsin : HasDerivAt
        (fun s ↦ (γ / harmonicFreq γ x₀) * Real.sin (harmonicFreq γ x₀ * s + harmonicPhase γ x₀))
        (γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) t :=
      (((Real.hasDerivAt_sin _).comp t hlin).const_mul (γ / harmonicFreq γ x₀)).congr_deriv
        (by field_simp [hω.ne'])
    exact hcos.prodMk hsin
  refine ⟨hderiv, fun t ht ↦ ?_⟩
  have hneg_case : (0 < (harmonicSolIV γ x₀ t).1 ∧ (harmonicSolIV γ x₀ t).2 < 0) →
      controlLaw γ (harmonicSolIV γ x₀ t) =
        γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀) := fun ⟨h1p, h2n⟩ ↦ by
    rw [controlLaw_eq_iv h1p h2n, harmonicSolIV_def, hB_eq]
    set α := harmonicFreq γ x₀ * t + harmonicPhase γ x₀
    have hcos_ne : 1 - Real.cos α ≠ 0 := by
      rw [harmonicSolIV_def, hB_eq] at h1p
      exact (pos_of_mul_pos_right (by linarith : 0 < harmonicOffsetB γ x₀ * (1 - Real.cos α))
        hB.le).ne'
    have hω_sq : harmonicFreq γ x₀ ^ 2 = γ / harmonicOffsetB γ x₀ := by
      rw [harmonicFreq_def, Real.sq_sqrt (div_pos hγ hB).le]
    have hsq : (γ / harmonicFreq γ x₀) ^ 2 = γ * harmonicOffsetB γ x₀ := by
      rw [div_pow, hω_sq]; field_simp [hγ.ne', hB.ne']
    change -γ + (γ / harmonicFreq γ x₀ * Real.sin α) ^ 2 /
        (-harmonicOffsetB γ x₀ * Real.cos α + harmonicOffsetB γ x₀) = γ * Real.cos α
    rw [show -harmonicOffsetB γ x₀ * Real.cos α + harmonicOffsetB γ x₀ =
        harmonicOffsetB γ x₀ * (1 - Real.cos α) by ring, mul_pow, hsq, Real.sin_sq]
    field_simp [hB.ne', hcos_ne]; ring
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rcases hx2.eq_or_lt with hx2_0 | hx2_neg
    · have hx0_eq : x₀ = (x₀.1, 0) := Prod.ext rfl hx2_0
      have hφ_pi : harmonicPhase γ x₀ = Real.pi := by rw [hx0_eq]; simp [harmonicPhase_def]
      rw [(harmonicSolIV_init_term hγ hx1 hx2 hpar).1, hx0_eq,
        controlLaw_eq_of_mem_quadrantU (mem_quadrantU_iff.mpr (by simp)), ODE.scalarSgn_of_pos hx1,
        ← hx0_eq, hφ_pi, mul_zero, zero_add, Real.cos_pi]; ring
    · exact hneg_case ⟨(harmonicSolIV_mem_regionCa_of_param hγ hx1 hpar).1 0 ht,
        ((harmonicSolIV_mem_regionCa_of_param hγ hx1 hpar).2.2 hx2_neg.ne).2⟩
  · exact hneg_case ⟨(harmonicSolIV_mem_regionCa_of_param hγ hx1 hpar).1 t ht,
      ((harmonicSolIV_mem_regionCa_of_param hγ hx1 hpar).2.1 t ⟨ht_pos, ht.2⟩).2⟩

private lemma harmonicSolIV_abs_control_le_of_param {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ)
    (hx1 : 0 < x₀.1) (hx2 : x₀.2 ≤ 0) (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (repairedConvergenceTimeCa γ x₀)) :
    |controlLaw γ (harmonicSolIV γ x₀ t)| ≤ γ := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · rw [(harmonicSolIV_init_term hγ hx1 hx2 hpar).2, controlLaw_zero, abs_zero]; exact hγ.le
  · rw [(harmonicSolIV_ode_of_param hγ hx1 hx2 hpar).2 t ⟨ht.1, hlt⟩, abs_mul, abs_of_pos hγ]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hγ.le).trans_eq (mul_one γ)

private lemma harmonicSolIV_isModifiedQCSol_of_param {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ)
    (hx1 : 0 < x₀.1) (hx2 : x₀.2 ≤ 0) (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1) :
    IsModifiedQCSol γ 0
      (fun t ↦ if t ≤ repairedConvergenceTimeCa γ x₀ then harmonicSolIV γ x₀ t else 0) := by
  let T := repairedConvergenceTimeCa γ x₀
  let x : ℝ → ℝ × ℝ := fun t ↦ if t ≤ T then harmonicSolIV γ x₀ t else 0
  have hT_pos : 0 < T := by
    change 0 < repairedConvergenceTimeCa γ x₀
    rw [repairedConvergenceTimeCa_eq_phase_div_freq hγ hx1 hpar]
    obtain ⟨_, _, hω, _, _, hφ_lt, _⟩ := harmonicParams_props hγ hx1 hpar
    exact div_pos (sub_pos.mpr hφ_lt) hω
  have hcont_h : Continuous (harmonicSolIV γ x₀) := continuous_iff_continuousAt.mpr fun t ↦
    ((harmonicSolIV_ode_of_param hγ hx1 hx2 hpar).1 t).continuousAt
  have hcont_x : ContinuousOn x (Set.Ici 0) := by
    have hu : Set.Ici (0 : ℝ) = Set.Icc 0 T ∪ Set.Ici T := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t T).imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim And.left hT_pos.le.trans⟩
    rw [hu]
    refine ContinuousOn.union_of_isClosed (hcont_h.continuousOn.congr fun t ht ↦ ite_eq_left ht.2)
      ((continuousOn_const (c := (0 : ℝ × ℝ))).congr fun t ht ↦ ?_) isClosed_Icc isClosed_Ici
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | hgt
    · change (if T ≤ T then harmonicSolIV γ x₀ T else 0) = 0
      rw [ite_eq_left le_rfl]; exact (harmonicSolIV_init_term hγ hx1 hx2 hpar).2
    · exact ite_eq_right (not_le_of_gt hgt)
  refine isModifiedQCSol_of_hasDerivAt_off_countable hcont_x (fun _ _ ↦ ⟨{T}, countable_singleton T,
      fun t ht ↦ ?_⟩) (fun M hM ↦ ?_)
  · rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · have hd := ((harmonicSolIV_ode_of_param hγ hx1 hx2 hpar).1 t).congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦ ite_eq_left (le_of_lt hu) :
          x =ᶠ[𝓝 t] harmonicSolIV γ x₀)
      change HasDerivAt x ((x t).2, controlLaw γ (x t) + (0 : ℝ → ℝ) t) t
      rw [show x t = harmonicSolIV γ x₀ t from ite_eq_left hlt.le,
        (harmonicSolIV_ode_of_param hγ hx1 hx2 hpar).2 t ⟨ht.1.1.le, hlt⟩, Pi.zero_apply,
        add_zero]; exact hd
    · have hd := (hasDerivAt_const t (0 : ℝ × ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun u hu ↦ ite_eq_right (not_le_of_gt hu) :
          x =ᶠ[𝓝 t] 0)
      change HasDerivAt x ((x t).2, controlLaw γ (x t) + (0 : ℝ → ℝ) t) t
      rw [show x t = 0 from ite_eq_right (not_le_of_gt hgt)]
      exact hd.congr_deriv (by ext <;> simp)
  · let g₀ : ℝ → ℝ × ℝ := fun t ↦ ((harmonicSolIV γ x₀ t).2,
      γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀))
    let g : ℝ → ℝ × ℝ := fun t ↦ if t ≤ T then g₀ t else 0
    have hg0 : Continuous g₀ := (continuous_snd.comp hcont_h).prodMk (continuous_const.mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)))
    have hg_int : IntervalIntegrable g volume 0 M := by
      have hc1 : IntervalIntegrable g volume 0 (min M T) :=
        (hg0.intervalIntegrable 0 (min M T)).congr_ae (by
          rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          filter_upwards with t ht; rw [uIoc_of_le (le_min hM.le hT_pos.le)] at ht
          exact (ite_eq_left (ht.2.trans (min_le_right M T))).symm)
      rcases le_or_gt M T with hMT | hTM
      · simpa [min_eq_left hMT] using hc1
      · have hc2 : IntervalIntegrable g volume T M :=
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ × ℝ)) volume T M)
            |>.congr_ae (by
              rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
              filter_upwards with t ht; rw [uIoc_of_le hTM.le] at ht
              exact (ite_eq_right (not_le_of_gt ht.1)).symm)
        rw [min_eq_right hTM.le] at hc1; exact hc1.trans hc2
    refine hg_int.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t htT ht
    rw [uIoc_of_le hM.le] at ht
    by_cases ht_le : t ≤ T
    · dsimp only [g, g₀, x]; rw [ite_eq_left ht_le, ite_eq_left ht_le, Pi.zero_apply, add_zero,
        (harmonicSolIV_ode_of_param hγ hx1 hx2 hpar).2 t ⟨ht.1.le, lt_of_le_of_ne ht_le htT⟩]
    · dsimp only [g, x]; rw [ite_eq_right ht_le, ite_eq_right ht_le]; ext <;> simp

private lemma controlLaw_sub_abs_le {γ ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : ε ≤ z₁.1) (hz₂ : ε ≤ z₂.1) (hr₁ : |z₁.2| ≤ R) (hr₂ : |z₂.2| ≤ R) :
    |controlLaw γ z₁ - controlLaw γ z₂| ≤
      max (2 * R / ε) (R ^ 2 / ε ^ 2) * (|z₁.1 - z₂.1| + |z₁.2 - z₂.2|) := by
  let φ : ℝ → ℝ := fun v ↦ if v < 0 then v ^ 2 else 0
  let L := max (2 * R / ε) (R ^ 2 / ε ^ 2)
  have h1p : 0 < z₁.1 := hε.trans_le hz₁; have h2p : 0 < z₂.1 := hε.trans_le hz₂
  have hctrl : ∀ z : ℝ × ℝ, 0 < z.1 → controlLaw γ z = -γ + φ z.2 / z.1 := fun z hz ↦ by
    by_cases hz2 : z.2 < 0
    · rw [controlLaw_eq_iv hz hz2]; simp [φ, hz2]
    · rw [controlLaw_eq_of_mem_quadrantU (mem_quadrantU_iff.mpr (mul_nonneg hz.le (not_lt.mp hz2))),
        ODE.scalarSgn_of_pos hz]; simp [φ, hz2]
  have hφ_lip : |φ z₁.2 - φ z₂.2| ≤ 2 * R * |z₁.2 - z₂.2| := by
    by_cases hu : z₁.2 < 0 <;> by_cases hv : z₂.2 < 0
    · simp only [φ, hu, hv, ↓reduceIte]
      rw [show z₁.2 ^ 2 - z₂.2 ^ 2 = (z₁.2 + z₂.2) * (z₁.2 - z₂.2) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    · simp only [φ, hu, hv, ↓reduceIte, sub_zero, abs_pow]
      have h1 : |z₁.2| ≤ |z₁.2 - z₂.2| := by
        rw [abs_of_neg hu, abs_of_neg (by linarith [not_lt.mp hv])]; linarith [not_lt.mp hv]
      calc |z₁.2| ^ 2 = |z₁.2| * |z₁.2| := sq _
        _ ≤ R * |z₁.2 - z₂.2| := mul_le_mul hr₁ h1 (abs_nonneg _) hR
        _ ≤ 2 * R * |z₁.2 - z₂.2| := by nlinarith [abs_nonneg (z₁.2 - z₂.2)]
    · simp only [φ, hu, hv, ↓reduceIte, zero_sub, abs_neg, abs_pow]
      have h1 : |z₂.2| ≤ |z₁.2 - z₂.2| := by
        rw [abs_of_neg hv, abs_of_nonneg (by linarith [not_lt.mp hu])]; linarith [not_lt.mp hu]
      calc |z₂.2| ^ 2 = |z₂.2| * |z₂.2| := sq _
        _ ≤ R * |z₁.2 - z₂.2| := mul_le_mul hr₂ h1 (abs_nonneg _) hR
        _ ≤ 2 * R * |z₁.2 - z₂.2| := by nlinarith [abs_nonneg (z₁.2 - z₂.2)]
    · simp only [φ, hu, hv, ↓reduceIte, sub_self, abs_zero]; positivity
  have hdiff : controlLaw γ z₁ - controlLaw γ z₂ =
      (φ z₁.2 - φ z₂.2) / z₁.1 + φ z₂.2 * (z₂.1 - z₁.1) / (z₁.1 * z₂.1) := by
    rw [hctrl z₁ h1p, hctrl z₂ h2p]; field_simp [h1p.ne', h2p.ne']; ring
  have hφb : |φ z₂.2| ≤ R ^ 2 := by
    by_cases hy0 : z₂.2 < 0
    · simp only [φ, hy0, ↓reduceIte, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hr₂ 2
    · simp only [φ, hy0, ↓reduceIte, abs_zero]; positivity
  have ht1 : |(φ z₁.2 - φ z₂.2) / z₁.1| ≤ (2 * R / ε) * |z₁.2 - z₂.2| := by
    rw [abs_div, abs_of_pos h1p]
    calc |φ z₁.2 - φ z₂.2| / z₁.1 ≤ (2 * R * |z₁.2 - z₂.2|) / z₁.1 :=
          div_le_div_of_nonneg_right hφ_lip h1p.le
      _ ≤ (2 * R * |z₁.2 - z₂.2|) / ε :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hR) (abs_nonneg _)) hε hz₁
      _ = (2 * R / ε) * |z₁.2 - z₂.2| := by ring
  have ht2 : |φ z₂.2 * (z₂.1 - z₁.1) / (z₁.1 * z₂.1)| ≤ (R ^ 2 / ε ^ 2) * |z₁.1 - z₂.1| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos h1p, abs_of_pos h2p, abs_sub_comm z₂.1 z₁.1]
    have hden : ε ^ 2 ≤ z₁.1 * z₂.1 := by nlinarith [sq ε, mul_le_mul hz₁ hz₂ hε.le h1p.le]
    calc |φ z₂.2| * |z₁.1 - z₂.1| / (z₁.1 * z₂.1)
        ≤ (R ^ 2 * |z₁.1 - z₂.1|) / (z₁.1 * z₂.1) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hφb (abs_nonneg _)) (mul_pos h1p h2p).le
      _ ≤ (R ^ 2 * |z₁.1 - z₂.1|) / ε ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg R) (abs_nonneg _)) (sq_pos_of_pos hε)
            hden
      _ = (R ^ 2 / ε ^ 2) * |z₁.1 - z₂.1| := by ring
  rw [hdiff]
  calc |(φ z₁.2 - φ z₂.2) / z₁.1 + φ z₂.2 * (z₂.1 - z₁.1) / (z₁.1 * z₂.1)|
      ≤ |(φ z₁.2 - φ z₂.2) / z₁.1| + |φ z₂.2 * (z₂.1 - z₁.1) / (z₁.1 * z₂.1)| := abs_add_le _ _
    _ ≤ (2 * R / ε) * |z₁.2 - z₂.2| + (R ^ 2 / ε ^ 2) * |z₁.1 - z₂.1| := add_le_add ht1 ht2
    _ ≤ L * |z₁.2 - z₂.2| + L * |z₁.1 - z₂.1| := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = L * (|z₁.1 - z₂.1| + |z₁.2 - z₂.2|) := by ring

private lemma eqOn_of_pos_fst_solOn {γ a b : ℝ} (hab : a ≤ b) {x y : ℝ → ℝ × ℝ}
    (hx : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) a b x)
    (hy : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) a b y)
    (hxy_a : x a = y a) (hx_pos : ∀ t ∈ Set.Icc a b, 0 < (x t).1)
    (hy_pos : ∀ t ∈ Set.Icc a b, 0 < (y t).1) : Set.EqOn x y (Set.Icc a b) := by
  have hx_c := hx.isAbsolutelyContinuousOn.continuousOn hab
  have hy_c := hy.isAbsolutelyContinuousOn.continuousOn hab
  obtain ⟨tx, htx_m, htx_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (continuous_fst.comp_continuousOn hx_c)
  obtain ⟨ty, hty_m, hty_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (continuous_fst.comp_continuousOn hy_c)
  let ε := min (x tx).1 (y ty).1; have hε : 0 < ε := lt_min (hx_pos tx htx_m) (hy_pos ty hty_m)
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_snd.comp_continuousOn hx_c)
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_snd.comp_continuousOn hy_c)
  let R := max 0 (max Rx Ry); have hR : 0 ≤ R := le_max_left _ _
  let w : ℝ → ℝ := fun t ↦ ((x t).1 - (y t).1) ^ 2 + ((x t).2 - (y t).2) ^ 2
  have hw_ac : AbsolutelyContinuousOnInterval w a b := by
    have he1 := (acInt_clm' (ContinuousLinearMap.fst ℝ ℝ ℝ) hab hx.isAbsolutelyContinuousOn).sub
      (acInt_clm' (ContinuousLinearMap.fst ℝ ℝ ℝ) hab hy.isAbsolutelyContinuousOn)
    have he2 := (acInt_clm' (ContinuousLinearMap.snd ℝ ℝ ℝ) hab hx.isAbsolutelyContinuousOn).sub
      (acInt_clm' (ContinuousLinearMap.snd ℝ ℝ ℝ) hab hy.isAbsolutelyContinuousOn)
    rw [show w = fun t ↦ ((x t).1 - (y t).1) * ((x t).1 - (y t).1) +
        ((x t).2 - (y t).2) * ((x t).2 - (y t).2) by ext t; simp only [w]; ring]
    exact (he1.mul he1).add (he2.mul he2)
  let L := max (2 * R / ε) (R ^ 2 / ε ^ 2)
  have hL : 0 ≤ L := le_max_of_le_left (div_nonneg (mul_nonneg zero_le_two hR) hε.le)
  let C := 1 + 3 * L
  have hw_d : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv w t ≤ -(-C) * w t := by
    filter_upwards [hx.ae_hasDerivAt_mem hab, hy.ae_hasDerivAt_mem hab,
      ae_restrict_mem measurableSet_Icc] with t ⟨hdx, hmx⟩ ⟨hdy, hmy⟩ hm
    rw [modifiedQCInclusion_of_fst_ne_zero (hx_pos t hm).ne', Set.mem_singleton_iff] at hmx
    rw [modifiedQCInclusion_of_fst_ne_zero (hy_pos t hm).ne', Set.mem_singleton_iff] at hmy
    have hdx1 : HasDerivAt (fun s ↦ (x s).1) (x t).2 t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdx).congr_deriv
        (by rw [hmx]; simp)
    have hdx2 : HasDerivAt (fun s ↦ (x s).2) (controlLaw γ (x t)) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdx).congr_deriv
        (by rw [hmx]; simp)
    have hdy1 : HasDerivAt (fun s ↦ (y s).1) (y t).2 t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdy).congr_deriv
        (by rw [hmy]; simp)
    have hdy2 : HasDerivAt (fun s ↦ (y s).2) (controlLaw γ (y t)) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdy).congr_deriv
        (by rw [hmy]; simp)
    let e₁ := (x t).1 - (y t).1; let e₂ := (x t).2 - (y t).2
    let du := controlLaw γ (x t) - controlLaw γ (y t)
    have hdw : HasDerivAt w (2 * (e₁ * e₂ + e₂ * du)) t :=
      ((hdx1.fun_sub hdy1).pow 2 |>.fun_add ((hdx2.fun_sub hdy2).pow 2)).congr_deriv (by ring)
    rw [hdw.deriv]
    have hdu_bd : |du| ≤ L * (|e₁| + |e₂|) := controlLaw_sub_abs_le hε hR
      ((min_le_left _ _).trans (htx_min hm)) ((min_le_right _ _).trans (hty_min hm))
      ((Real.norm_eq_abs (x t).2 ▸ hRx t hm).trans ((le_max_left Rx Ry).trans (le_max_right 0 _)))
      ((Real.norm_eq_abs (y t).2 ▸ hRy t hm).trans ((le_max_right Rx Ry).trans (le_max_right 0 _)))
    have hp1 : e₁ * e₂ ≤ (e₁ ^ 2 + e₂ ^ 2) / 2 := by nlinarith only [sq_nonneg (e₁ - e₂)]
    have hp2 : e₂ * du ≤ L * (|e₁| * |e₂| + |e₂| ^ 2) := by
      calc e₂ * du ≤ |e₂ * du| := le_abs_self _
        _ = |e₂| * |du| := abs_mul _ _
        _ ≤ |e₂| * (L * (|e₁| + |e₂|)) := mul_le_mul_of_nonneg_left hdu_bd (abs_nonneg _)
        _ = L * (|e₁| * |e₂| + |e₂| ^ 2) := by rw [sq]; ring
    have hap : |e₁| * |e₂| ≤ (e₁ ^ 2 + e₂ ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|e₁| - |e₂|), sq_abs e₁, sq_abs e₂]
    have he2 : |e₂| ^ 2 ≤ e₁ ^ 2 + e₂ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg e₁]
    have hLt := mul_le_mul_of_nonneg_left (show |e₁| * |e₂| + |e₂| ^ 2 ≤
      (3 / 2 : ℝ) * (e₁ ^ 2 + e₂ ^ 2) by linarith) hL
    have hwt : w t = e₁ ^ 2 + e₂ ^ 2 := rfl
    rw [hwt]; dsimp only [C]; linarith
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hwl := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht.1
    (isACOn_of_acInt' ht.1 (hw_ac.mono hsub))
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hw_d)
  have hwa : w a = 0 := by simp [w, hxy_a]
  rw [hwa, zero_mul] at hwl
  have hw0 : ((x t).1 - (y t).1) ^ 2 + ((x t).2 - (y t).2) ^ 2 = 0 :=
    le_antisymm hwl (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact Prod.ext
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith only [hw0, sq_nonneg ((x t).2 - (y t).2)])))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith only [hw0, sq_nonneg ((x t).1 - (y t).1)])))

private lemma harmonicSolIV_unique_of_param {γ : ℝ} {x₀ : ℝ × ℝ} (hγ : 0 < γ) (hx1 : 0 < x₀.1)
    (hx2 : x₀.2 ≤ 0) (hpar : x₀.2 ^ 2 < 2 * γ * x₀.1) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ 0 x) (hinit : x 0 = x₀) :
    ∀ t ≥ 0, x t = if t ≤ repairedConvergenceTimeCa γ x₀ then harmonicSolIV γ x₀ t else 0 := by
  let T := repairedConvergenceTimeCa γ x₀; let h := harmonicSolIV γ x₀
  have hT_pos : 0 < T := by
    change 0 < repairedConvergenceTimeCa γ x₀
    rw [repairedConvergenceTimeCa_eq_phase_div_freq hγ hx1 hpar]
    obtain ⟨_, _, hω, _, _, hφ_lt, _⟩ := harmonicParams_props hγ hx1 hpar
    exact div_pos (sub_pos.mpr hφ_lt) hω
  have h_sol := harmonicSolIV_isModifiedQCSol_of_param hγ hx1 hx2 hpar
  have h_cont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦
    ((harmonicSolIV_ode_of_param hγ hx1 hx2 hpar).1 t).continuousAt
  let S : Set ℝ := {t ∈ Set.Ico 0 T | ∀ s ∈ Set.Icc 0 t, x s = h s}
  have h0m : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT_pos⟩, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1, hinit]; exact (harmonicSolIV_init_term hγ hx1 hx2 hpar).1.symm⟩
  have hbdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2.le⟩; let t₀ := sSup S
  have ht₀_ge : 0 ≤ t₀ := le_csSup hbdd h0m
  have ht₀_le : t₀ ≤ T := csSup_le ⟨0, h0m⟩ fun _ ht ↦ ht.1.2.le
  have ht₀_sub : ∀ s ∈ Set.Ico 0 t₀, x s = h s := fun s hs ↦ by
    obtain ⟨t, htS, hst⟩ := (lt_csSup_iff hbdd ⟨0, h0m⟩).mp hs.2; exact htS.2 s ⟨hs.1, hst.le⟩
  have ht₀_at : x t₀ = h t₀ := by
    rcases ht₀_ge.eq_or_lt with h0 | hp
    · rw [← h0, hinit]; exact (harmonicSolIV_init_term hγ hx1 hx2 hpar).1.symm
    · exact tendsto_nhds_unique ((tendsto_nhdsLT' hp hx.continuousOn).congr'
        (eventually_of_mem (Ico_mem_nhdsLT' hp) ht₀_sub))
        (h_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ht₀_eq : t₀ = T := by
    by_contra hne; have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le hne
    have h_p1 := (harmonicSolIV_mem_regionCa_of_param hγ hx1 hpar).1 t₀ ⟨ht₀_ge, ht₀_lt⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      (((continuous_fst.continuousAt.comp_continuousWithinAt
        (hx.continuousOn t₀ (mem_Ici.mpr ht₀_ge))).eventually (isOpen_Ioi.mem_nhds
          (show (0 : ℝ) < (x t₀).1 by rw [ht₀_at]; exact h_p1))).and
      (((continuous_fst.comp h_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (isOpen_Ioi.mem_nhds h_p1)))
    let δ' := min (δ / 2) ((T - t₀) / 2)
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₀_lt))
    have hpseg : ∀ s ∈ Set.Icc t₀ (t₀ + δ'), 0 < (x s).1 ∧ 0 < (h s).1 := fun s hs ↦
      hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
               exact (sub_le_iff_le_add'.mpr hs.2).trans_lt
                 ((min_le_left _ _).trans_lt (half_lt_self hδ)),
        mem_Ici.mpr (ht₀_ge.trans hs.1)⟩
    have hx_on := ((isModifiedQCSol_iff.mp hx).2 (t₀ + δ') (by linarith)).mono ht₀_ge
      (by linarith) le_rfl
    have hh_on : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) t₀ (t₀ + δ') h := by
      have hsub_on := ((isModifiedQCSol_iff.mp h_sol).2 (t₀ + δ') (by linarith)).mono ht₀_ge
        (by linarith) le_rfl
      obtain ⟨v, hv, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp hsub_on
      refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, fun s hs ↦ ?_, ?_⟩
      · have hsl : s ≤ T := hs.2.trans (by linarith [min_le_right (δ / 2) ((T - t₀) / 2)])
        have hrs := hrep s hs
        change (if s ≤ T then h s else 0) = (if t₀ ≤ T then h t₀ else 0) + ∫ u in t₀..s, v u at hrs
        rwa [ite_eq_left hsl, ite_eq_left ht₀_lt.le] at hrs
      · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hm
        have hsl : s ≤ T := hm.2.trans (by linarith [min_le_right (δ / 2) ((T - t₀) / 2)])
        change v s ∈ modifiedQCInclusion γ 0 s (if s ≤ T then h s else 0) at hs
        rwa [ite_eq_left hsl] at hs
    have hseg := eqOn_of_pos_fst_solOn (by linarith : t₀ ≤ t₀ + δ') hx_on hh_on ht₀_at
      (fun s hs ↦ (hpseg s hs).1) (fun s hs ↦ (hpseg s hs).2)
    have ht₁m : t₀ + δ' ∈ S := ⟨⟨by linarith, by linarith [min_le_right (δ / 2) ((T - t₀) / 2)]⟩,
      fun s hs ↦ (lt_or_ge s t₀).elim (fun hlt ↦ ht₀_sub s ⟨hs.1, hlt⟩)
        (fun hge ↦ hseg ⟨hge, hs.2⟩)⟩
    linarith [le_csSup hbdd ht₁m]
  have hIcc : ∀ t ∈ Set.Icc 0 T, x t = h t := fun t ht ↦
    ht.2.eq_or_lt.elim (fun hte ↦ hte ▸ ht₀_eq ▸ ht₀_at) fun hlt ↦ ht₀_sub t ⟨ht.1, ht₀_eq ▸ hlt⟩
  have hxT0 : x T = 0 := by
    rw [hIcc T (right_mem_Icc.mpr hT_pos.le)]; exact (harmonicSolIV_init_term hγ hx1 hx2 hpar).2
  intro t ht
  by_cases htT : t ≤ T
  · rw [ite_eq_left htT]; exact hIcc t ⟨ht, htT⟩
  · rw [ite_eq_right htT]
    have hsh : IsModifiedQCSol γ 0 (fun τ ↦ x (τ + T)) := by simpa using hx.shift hT_pos.le
    simpa [sub_add_cancel] using eq_zero_of_isModifiedQCSol_zero_origin hγ hsh
      (by simpa using hxT0) (t - T) (sub_nonneg.mpr (le_of_not_ge htT))

/-- **Proposition 1 (quadrant IV initial value)**. -/
theorem prop1_harmonicSolIV_init {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ) (hx1 : 0 < x₀.1) :
    harmonicSolIV γ x₀ 0 = x₀ := by
  obtain ⟨hγ, hx2, hpar⟩ := regionCa_iv_params hx₀ hx1
  exact (harmonicSolIV_init_term hγ hx1 hx2.le hpar).1

/-- **Proposition 1 (quadrant IV invariance)** on `[0, T_{C_a})`. -/
theorem prop1_harmonicSolIV_mem_regionCa {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : 0 < x₀.1) {t : ℝ} (ht : t ∈ Set.Ico 0 (repairedConvergenceTimeCa γ x₀)) :
    harmonicSolIV γ x₀ t ∈ regionCa γ ∧ 0 < (harmonicSolIV γ x₀ t).1 ∧
      (harmonicSolIV γ x₀ t).2 < 0 := by
  obtain ⟨hγ, hx2_neg, hpar⟩ := regionCa_iv_params hx₀ hx1
  have hm := harmonicSolIV_mem_regionCa_of_param hγ hx1 hpar
  rcases ht.1.eq_or_lt with rfl | htp
  · exact ⟨(hm.2.2 hx2_neg.ne).1, hm.1 0 ht, (hm.2.2 hx2_neg.ne).2⟩
  · exact ⟨(hm.2.1 t ⟨htp, ht.2⟩).1, hm.1 t ht, (hm.2.1 t ⟨htp, ht.2⟩).2⟩

/-- **Proposition 1 (quadrant IV derivatives, `\label{eq:3:1:5}`)**: `(x₂(t), γ cos(ω t + φ))`. -/
theorem prop1_harmonicSolIV_hasDerivAt {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : 0 < x₀.1) (t : ℝ) :
    HasDerivAt (harmonicSolIV γ x₀)
      ((harmonicSolIV γ x₀ t).2,
        γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀)) t := by
  obtain ⟨hγ, hx2, hpar⟩ := regionCa_iv_params hx₀ hx1
  exact (harmonicSolIV_ode_of_param hγ hx1 hx2.le hpar).1 t

/-- **Proposition 1 (quadrant IV closed-loop ODE, `\label{eq:3:1:7}`)** on `[0, T_{C_a})`. -/
theorem prop1_harmonicSolIV_ode {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ) (hx1 : 0 < x₀.1)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (repairedConvergenceTimeCa γ x₀)) :
    HasDerivAt (harmonicSolIV γ x₀)
        ((harmonicSolIV γ x₀ t).2, controlLaw γ (harmonicSolIV γ x₀ t)) t ∧
      γ * Real.cos (harmonicFreq γ x₀ * t + harmonicPhase γ x₀) -
          (harmonicSolIV γ x₀ t).2 ^ 2 / (harmonicSolIV γ x₀ t).1 + γ = 0 := by
  obtain ⟨hγ, hx2, hpar⟩ := regionCa_iv_params hx₀ hx1
  have hode := harmonicSolIV_ode_of_param hγ hx1 hx2.le hpar
  have hm := prop1_harmonicSolIV_mem_regionCa hx₀ hx1 ht
  have hc := hode.2 t ht; rw [controlLaw_eq_iv hm.2.1 hm.2.2] at hc
  exact ⟨by rw [hode.2 t ht]; exact hode.1 t, by linarith⟩

/-- **Proposition 1 (quadrant IV control amplitude bound)** on `[0, T_{C_a}]`. -/
theorem prop1_harmonicSolIV_abs_control_le {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : 0 < x₀.1) {t : ℝ} (ht : t ∈ Set.Icc 0 (repairedConvergenceTimeCa γ x₀)) :
    |controlLaw γ (harmonicSolIV γ x₀ t)| ≤ γ := by
  obtain ⟨hγ, hx2, hpar⟩ := regionCa_iv_params hx₀ hx1
  exact harmonicSolIV_abs_control_le_of_param hγ hx1 hx2.le hpar ht

/-- **Proposition 1 (quadrant IV finite-time arrival at origin)**. -/
theorem prop1_harmonicSolIV_terminal {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : 0 < x₀.1) : harmonicSolIV γ x₀ (repairedConvergenceTimeCa γ x₀) = 0 := by
  obtain ⟨hγ, hx2, hpar⟩ := regionCa_iv_params hx₀ hx1
  exact (harmonicSolIV_init_term hγ hx1 hx2.le hpar).2

/-- **Proposition 1 (quadrant IV global Filippov solution)** extended by `0` for `t ≥ T_{C_a}`. -/
theorem prop1_harmonicSolIV_isModifiedQCSol {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : 0 < x₀.1) :
    IsModifiedQCSol γ 0
      (fun t ↦ if t ≤ repairedConvergenceTimeCa γ x₀ then harmonicSolIV γ x₀ t else 0) := by
  obtain ⟨hγ, hx2, hpar⟩ := regionCa_iv_params hx₀ hx1
  exact harmonicSolIV_isModifiedQCSol_of_param hγ hx1 hx2.le hpar

/-- **Proposition 1 (quadrant IV uniqueness)** for unperturbed solutions from `regionCa γ`. -/
theorem prop1_harmonicSolIV_unique {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ) (hx1 : 0 < x₀.1)
    {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ 0 x) (hinit : x 0 = x₀) :
    ∀ t ≥ 0, x t = if t ≤ repairedConvergenceTimeCa γ x₀ then harmonicSolIV γ x₀ t else 0 := by
  obtain ⟨hγ, hx2, hpar⟩ := regionCa_iv_params hx₀ hx1
  exact harmonicSolIV_unique_of_param hγ hx1 hx2.le hpar hx hinit

/-- **Proposition 1 (quadrant II initial value)**. -/
theorem prop1_harmonicSolII_init {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ) (hx1 : x₀.1 < 0) :
    harmonicSolII γ x₀ 0 = x₀ := by
  rw [harmonicSolII_def, prop1_harmonicSolIV_init (neg_mem_regionCa_iff.mpr hx₀) (neg_pos.mpr hx1),
    neg_neg]

/-- **Proposition 1 (quadrant II invariance)** on `[0, T_{C_a})`. -/
theorem prop1_harmonicSolII_mem_regionCa {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : x₀.1 < 0) {t : ℝ} (ht : t ∈ Set.Ico 0 (repairedConvergenceTimeCa γ x₀)) :
    harmonicSolII γ x₀ t ∈ regionCa γ ∧ (harmonicSolII γ x₀ t).1 < 0 ∧
      0 < (harmonicSolII γ x₀ t).2 := by
  have hm := prop1_harmonicSolIV_mem_regionCa (neg_mem_regionCa_iff.mpr hx₀) (neg_pos.mpr hx1)
    (by rwa [repairedConvergenceTimeCa_neg])
  rw [harmonicSolII_def]
  exact ⟨neg_mem_regionCa_iff.mpr hm.1, by simpa [Prod.fst_neg] using neg_lt_zero.mpr hm.2.1,
    by simpa [Prod.snd_neg] using neg_pos.mpr hm.2.2⟩

/-- **Proposition 1 (quadrant II derivatives)**. -/
theorem prop1_harmonicSolII_hasDerivAt {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : x₀.1 < 0) (t : ℝ) :
    HasDerivAt (harmonicSolII γ x₀)
      ((harmonicSolII γ x₀ t).2,
        -γ * Real.cos (harmonicFreq γ (-x₀) * t + harmonicPhase γ (-x₀))) t := by
  rw [show harmonicSolII γ x₀ = fun s ↦ -harmonicSolIV γ (-x₀) s from
    funext fun s ↦ harmonicSolII_def γ x₀ s]
  simpa only [harmonicSolII_def, Prod.neg_mk, Prod.snd_neg, neg_mul] using
    (prop1_harmonicSolIV_hasDerivAt (neg_mem_regionCa_iff.mpr hx₀) (neg_pos.mpr hx1) t).fun_neg

/-- **Proposition 1 (quadrant II closed-loop ODE)** on `[0, T_{C_a})`. -/
theorem prop1_harmonicSolII_ode {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ) (hx1 : x₀.1 < 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 (repairedConvergenceTimeCa γ x₀)) :
    HasDerivAt (harmonicSolII γ x₀)
      ((harmonicSolII γ x₀ t).2, controlLaw γ (harmonicSolII γ x₀ t)) t := by
  rw [show harmonicSolII γ x₀ = fun s ↦ -harmonicSolIV γ (-x₀) s from
    funext fun s ↦ harmonicSolII_def γ x₀ s]
  simpa only [harmonicSolII_def, Prod.neg_mk, Prod.snd_neg, controlLaw_neg] using
    (prop1_harmonicSolIV_ode (neg_mem_regionCa_iff.mpr hx₀) (neg_pos.mpr hx1)
      (by rwa [repairedConvergenceTimeCa_neg])).1.fun_neg

/-- **Proposition 1 (quadrant II control amplitude bound)** on `[0, T_{C_a}]`. -/
theorem prop1_harmonicSolII_abs_control_le {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : x₀.1 < 0) {t : ℝ} (ht : t ∈ Set.Icc 0 (repairedConvergenceTimeCa γ x₀)) :
    |controlLaw γ (harmonicSolII γ x₀ t)| ≤ γ := by
  rw [harmonicSolII_def, controlLaw_neg, abs_neg]
  exact prop1_harmonicSolIV_abs_control_le (neg_mem_regionCa_iff.mpr hx₀) (neg_pos.mpr hx1)
    (by rwa [repairedConvergenceTimeCa_neg])

/-- **Proposition 1 (quadrant II finite-time arrival at origin)**. -/
theorem prop1_harmonicSolII_terminal {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : x₀.1 < 0) : harmonicSolII γ x₀ (repairedConvergenceTimeCa γ x₀) = 0 := by
  rw [harmonicSolII_def, ← repairedConvergenceTimeCa_neg γ x₀,
    prop1_harmonicSolIV_terminal (neg_mem_regionCa_iff.mpr hx₀) (neg_pos.mpr hx1), neg_zero]

/-- **Proposition 1 (quadrant II global Filippov solution)** extended by `0` for `t ≥ T_{C_a}`. -/
theorem prop1_harmonicSolII_isModifiedQCSol {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ)
    (hx1 : x₀.1 < 0) :
    IsModifiedQCSol γ 0
      (fun t ↦ if t ≤ repairedConvergenceTimeCa γ x₀ then harmonicSolII γ x₀ t else 0) := by
  have hn := (prop1_harmonicSolIV_isModifiedQCSol (neg_mem_regionCa_iff.mpr hx₀)
    (neg_pos.mpr hx1)).neg
  have heq : (fun t ↦ if t ≤ repairedConvergenceTimeCa γ x₀ then harmonicSolII γ x₀ t else 0) =
      -(fun t ↦ if t ≤ repairedConvergenceTimeCa γ (-x₀) then harmonicSolIV γ (-x₀) t else 0) := by
    funext t; simp only [Pi.neg_apply, harmonicSolII_def, repairedConvergenceTimeCa_neg]
    split_ifs <;> simp
  rw [heq]; simpa only [neg_zero] using hn

/-- **Proposition 1 (quadrant II uniqueness)** for unperturbed solutions from `regionCa γ`. -/
theorem prop1_harmonicSolII_unique {γ : ℝ} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ regionCa γ) (hx1 : x₀.1 < 0)
    {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ 0 x) (hinit : x 0 = x₀) :
    ∀ t ≥ 0, x t = if t ≤ repairedConvergenceTimeCa γ x₀ then harmonicSolII γ x₀ t else 0 := by
  have h := prop1_harmonicSolIV_unique (neg_mem_regionCa_iff.mpr hx₀) (neg_pos.mpr hx1)
    (by simpa only [neg_zero] using hx.neg) (by simp [hinit])
  intro t ht
  have hte := h t ht; simp only [Pi.neg_apply, repairedConvergenceTimeCa_neg] at hte
  rw [← neg_neg (x t), hte, harmonicSolII_def]; split_ifs <;> simp

/-- Limiting `φ = π` harmonic offset on the positive `x₁`-axis: `B = a / 2`. -/
theorem harmonicOffsetB_fst_zero {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    harmonicOffsetB γ (a, 0) = a / 2 := by
  rw [harmonicOffsetB_def]; norm_num; field_simp [hγ.ne', ha.ne']

/-- Limiting harmonic phase on the positive `x₁`-axis: `φ = π`. -/
theorem harmonicPhase_fst_zero (γ a : ℝ) : harmonicPhase γ (a, 0) = Real.pi := by
  simp [harmonicPhase_def]

/-- Limiting harmonic frequency on the positive `x₁`-axis: `ω = √(2γ / a)`. -/
theorem harmonicFreq_fst_zero {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    harmonicFreq γ (a, 0) = Real.sqrt (2 * γ / a) := by
  rw [harmonicFreq_def, harmonicOffsetB_fst_zero hγ ha]; congr 1; field_simp [ha.ne']

/-- Limiting `φ = π` harmonic trajectory on the positive `x₁`-axis. -/
theorem harmonicSolIV_fst_zero {γ a t : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    harmonicSolIV γ (a, 0) t =
      ((a / 2) * (1 + Real.cos (Real.sqrt (2 * γ / a) * t)),
        -(a / 2) * Real.sqrt (2 * γ / a) * Real.sin (Real.sqrt (2 * γ / a) * t)) := by
  have hω := harmonicFreq_fst_zero hγ ha; have hB := harmonicOffsetB_fst_zero hγ ha
  have hBe : γ / harmonicFreq γ (a, 0) ^ 2 = a / 2 := by
    rw [(harmonicParams_props hγ ha (by norm_num; positivity)).2.2.2.1, hB]
  have hγw : γ / harmonicFreq γ (a, 0) = (a / 2) * Real.sqrt (2 * γ / a) := by
    rw [hω]
    have hsq : Real.sqrt (2 * γ / a) ^ 2 = 2 * γ / a := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (2 * γ / a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc γ / Real.sqrt (2 * γ / a) = (a / 2) * (2 * γ / a) / Real.sqrt (2 * γ / a) := by
          field_simp [ha.ne']
      _ = (a / 2) * Real.sqrt (2 * γ / a) ^ 2 / Real.sqrt (2 * γ / a) := by rw [hsq]
      _ = (a / 2) * Real.sqrt (2 * γ / a) := by field_simp [hne]
  rw [harmonicSolIV_def, hBe, hB, hγw, hω, harmonicPhase_fst_zero, Real.cos_add_pi,
    Real.sin_add_pi]; ext <;> ring

/-- Convergence time on the punctured `x₁`-axis (`a ≠ 0`): `T = π * √(|a| / (2γ))`. -/
theorem repairedConvergenceTimeCa_fst_zero {γ a : ℝ} (hγ : 0 < γ) (ha : a ≠ 0) :
    repairedConvergenceTimeCa γ (a, 0) = Real.pi * Real.sqrt (|a| / (2 * γ)) := by
  have habs : 0 < |a| := abs_pos.mpr ha
  rw [repairedConvergenceTimeCa_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Real.arccos_one]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div habs.le]
  have h1 : Real.sqrt (2 * γ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt |a| ≠ 0 := (Real.sqrt_pos.mpr habs).ne'
  calc |a| * Real.pi / (Real.sqrt (2 * γ) * Real.sqrt |a|)
      = (Real.sqrt |a| * Real.sqrt |a|) * Real.pi / (Real.sqrt (2 * γ) * Real.sqrt |a|) := by
        rw [Real.mul_self_sqrt habs.le]
    _ = Real.pi * (Real.sqrt |a| / Real.sqrt (2 * γ)) := by field_simp [h1, h2]

end RegionCaAnalytic

/-! ## 2. Global Unperturbed Convergence (`quadrantU ∪ regionCa γ`) and Section 3.3 Gain -/

section GlobalUnperturbed

/-- Global finite convergence time to the origin on `quadrantU ∪ regionCa γ`. -/
noncomputable def unperturbedConvergenceTime (γ : ℝ) (x₀ : ℝ × ℝ) : ℝ :=
  if x₀ = 0 then 0
  else if 0 ≤ x₀.1 * x₀.2 then
    let xU := if 0 ≤ x₀.1 ∧ 0 ≤ x₀.2 then quadrantISol γ x₀ else quadrantIIISol γ x₀
    transientTimeU γ x₀ + repairedConvergenceTimeCa γ (xU (transientTimeU γ x₀))
  else repairedConvergenceTimeCa γ x₀

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».unperturbedConvergenceTime`. -/
theorem unperturbedConvergenceTime_def (γ : ℝ) (x₀ : ℝ × ℝ) :
    unperturbedConvergenceTime γ x₀ =
      if x₀ = 0 then 0
      else if 0 ≤ x₀.1 * x₀.2 then
        let xU := if 0 ≤ x₀.1 ∧ 0 ≤ x₀.2 then quadrantISol γ x₀ else quadrantIIISol γ x₀
        transientTimeU γ x₀ + repairedConvergenceTimeCa γ (xU (transientTimeU γ x₀))
      else repairedConvergenceTimeCa γ x₀ := rfl

/-- Explicit global analytic unperturbed trajectory on `[0, ∞)` for `x₀ ∈ quadrantU ∪ regionCa γ`.
-/
noncomputable def unperturbedSol (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if x₀ = 0 then 0
  else if 0 ≤ x₀.1 * x₀.2 then
    let T_U := transientTimeU γ x₀
    let xU := if 0 ≤ x₀.1 ∧ 0 ≤ x₀.2 then quadrantISol γ x₀ else quadrantIIISol γ x₀
    let x_mid := xU T_U
    let T_C := repairedConvergenceTimeCa γ x_mid
    let xC := if 0 < x_mid.1 then harmonicSolIV γ x_mid else harmonicSolII γ x_mid
    if t ≤ T_U then xU t else if t ≤ T_U + T_C then xC (t - T_U) else 0
  else
    let T_C := repairedConvergenceTimeCa γ x₀
    let xC := if 0 < x₀.1 then harmonicSolIV γ x₀ else harmonicSolII γ x₀
    if t ≤ T_C then xC t else 0

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».unperturbedSol`. -/
theorem unperturbedSol_def (γ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    unperturbedSol γ x₀ t =
      if x₀ = 0 then 0
      else if 0 ≤ x₀.1 * x₀.2 then
        let T_U := transientTimeU γ x₀
        let xU := if 0 ≤ x₀.1 ∧ 0 ≤ x₀.2 then quadrantISol γ x₀ else quadrantIIISol γ x₀
        let x_mid := xU T_U
        let T_C := repairedConvergenceTimeCa γ x_mid
        let xC := if 0 < x_mid.1 then harmonicSolIV γ x_mid else harmonicSolII γ x_mid
        if t ≤ T_U then xU t else if t ≤ T_U + T_C then xC (t - T_U) else 0
      else
        let T_C := repairedConvergenceTimeCa γ x₀
        let xC := if 0 < x₀.1 then harmonicSolIV γ x₀ else harmonicSolII γ x₀
        if t ≤ T_C then xC t else 0 := rfl

private lemma harmonicSol_axis_spec {γ a : ℝ} (hγ : 0 < γ) (ha : a ≠ 0) :
    let T := repairedConvergenceTimeCa γ (a, 0)
    let xC := if 0 < a then harmonicSolIV γ (a, 0) else harmonicSolII γ (a, 0)
    let sol := fun t ↦ if t ≤ T then xC t else 0
    0 < T ∧ xC 0 = (a, 0) ∧ xC T = 0 ∧
      (∀ t ∈ Set.Ioo 0 T, xC t ∈ regionCa γ) ∧
      (∀ t ∈ Set.Icc 0 T, |controlLaw γ (xC t)| ≤ γ) ∧ IsModifiedQCSol γ 0 sol ∧
      (∀ y : ℝ → ℝ × ℝ, IsModifiedQCSol γ 0 y → y 0 = (a, 0) → ∀ t ≥ 0, y t = sol t) := by
  have hpos : ∀ {b : ℝ} (hb : 0 < b),
      let T := repairedConvergenceTimeCa γ (b, 0)
      let sol := fun t ↦ if t ≤ T then harmonicSolIV γ (b, 0) t else 0
      0 < T ∧ harmonicSolIV γ (b, 0) 0 = (b, 0) ∧ harmonicSolIV γ (b, 0) T = 0 ∧
        (∀ t ∈ Set.Ioo 0 T, harmonicSolIV γ (b, 0) t ∈ regionCa γ) ∧
        (∀ t ∈ Set.Icc 0 T, |controlLaw γ (harmonicSolIV γ (b, 0) t)| ≤ γ) ∧
        IsModifiedQCSol γ 0 sol ∧
        (∀ y : ℝ → ℝ × ℝ, IsModifiedQCSol γ 0 y → y 0 = (b, 0) → ∀ t ≥ 0, y t = sol t) :=
    fun {b} hb ↦ by
      have hp : (0 : ℝ) ^ 2 < 2 * γ * b := by nlinarith
      obtain ⟨_, _, hω, _, _, hφ_lt, _⟩ := harmonicParams_props (x₀ := (b, 0)) hγ hb hp
      have hTp : 0 < repairedConvergenceTimeCa γ (b, 0) := by
        rw [repairedConvergenceTimeCa_eq_phase_div_freq (x₀ := (b, 0)) hγ hb hp]
        exact div_pos (sub_pos.mpr hφ_lt) hω
      exact ⟨hTp, (harmonicSolIV_init_term hγ hb le_rfl hp).1,
        (harmonicSolIV_init_term hγ hb le_rfl hp).2,
        fun t ht ↦ ((harmonicSolIV_mem_regionCa_of_param hγ hb hp).2.1 t ht).1,
        fun t ht ↦ harmonicSolIV_abs_control_le_of_param hγ hb le_rfl hp ht,
        harmonicSolIV_isModifiedQCSol_of_param hγ hb le_rfl hp,
        fun y hy hy0 t ht ↦ harmonicSolIV_unique_of_param hγ hb le_rfl hp hy hy0 t ht⟩
  intro T xC sol
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hneg0 : -(a, (0 : ℝ)) = (-a, 0) := by simp
    have hTe : T = repairedConvergenceTimeCa γ (-a, 0) := by
      simpa using (repairedConvergenceTimeCa_neg γ (a, 0)).symm
    obtain ⟨hTp, hi, ht, hm, hc, hs, hu⟩ := hpos (neg_pos.mpr ha_neg)
    have hxCe : xC = harmonicSolII γ (a, 0) := ite_eq_right (not_lt.mpr ha_neg.le)
    refine ⟨hTe ▸ hTp, ?_, ?_, fun s hs' ↦ ?_, fun s hs' ↦ ?_, ?_, fun y hy hy0 s hs' ↦ ?_⟩
    · rw [hxCe, harmonicSolII_def, hneg0]; simpa using congrArg Neg.neg hi
    · rw [hxCe, harmonicSolII_def, hneg0, hTe]; simpa using congrArg Neg.neg ht
    · rw [hxCe, harmonicSolII_def, hneg0]; exact neg_mem_regionCa_iff.mpr (hm s (hTe ▸ hs'))
    · rw [hxCe, harmonicSolII_def, hneg0, controlLaw_neg, abs_neg]; exact hc s (hTe ▸ hs')
    · have heq : sol = -(fun t ↦ if t ≤ repairedConvergenceTimeCa γ (-a, 0)
          then harmonicSolIV γ (-a, 0) t else 0) := by
        funext r; simp only [sol, hxCe, harmonicSolII_def, hneg0, Pi.neg_apply, ← hTe]
        split_ifs <;> simp
      rw [heq]; simpa only [neg_zero] using hs.neg
    · have h := hu (-y) (by simpa only [neg_zero] using hy.neg) (by simp [hy0]) s hs'
      simp only [Pi.neg_apply, ← hTe] at h
      rw [← neg_neg (y s), h]; simp only [sol, hxCe, harmonicSolII_def, hneg0]; split_ifs <;> simp
  · simpa only [T, xC, sol, ite_eq_left ha_pos] using hpos ha_pos

private lemma quadrantU_mid_spec {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ} (hx0 : x₀ ≠ 0)
    (hxU : x₀ ∈ quadrantU) :
    let T_U := transientTimeU γ x₀
    let xU := if 0 ≤ x₀.1 ∧ 0 ≤ x₀.2 then quadrantISol γ x₀ else quadrantIIISol γ x₀
    0 ≤ T_U ∧ ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) 0 T_U xU ∧
      xU 0 = x₀ ∧ (xU T_U).2 = 0 ∧ (xU T_U).1 ≠ 0 ∧ (∀ t ∈ Set.Icc 0 T_U, xU t ∈ quadrantU) := by
  intro T_U xU; have hT_U := transientTimeU_nonneg hγ.le x₀
  have hne : x₀.1 ≠ 0 ∨ x₀.2 ≠ 0 := by by_contra h; push Not at h; exact hx0 (Prod.ext h.1 h.2)
  rcases mem_quadrantU_iff_quadrants.mp hxU with hI | hIII
  · have hTe := transientTimeU_eq_of_snd_nonneg (γ := γ) hI.2
    have hev := quadrantISol_at_transientTime hγ x₀
    have hp1 : (quadrantISol γ x₀ (x₀.2 / γ)).1 ≠ 0 := by
      rw [hev.2]; rcases hne with h1 | h2
      · linarith [lt_of_le_of_ne hI.1 h1.symm, show 0 ≤ x₀.2 ^ 2 / (2 * γ) by positivity]
      · linarith [div_pos (sq_pos_of_ne_zero h2) (by positivity : 0 < 2 * γ)]
    dsimp only [T_U, xU]; rw [ite_eq_left hI, hTe]
    exact ⟨hTe ▸ hT_U, isNonautDiffInclusionSolOn_quadrantISol hγ hI.1 hI.2,
      quadrantISol_zero γ x₀, hev.1, hp1,
      fun t ht ↦ (quadrantISol_mem_quadrantU_on_Icc hγ hI.1 hI.2 ht).2.2⟩
  · by_cases hI : 0 ≤ x₀.1 ∧ 0 ≤ x₀.2
    · exfalso; exact hx0 (Prod.ext (le_antisymm hIII.1 hI.1) (le_antisymm hIII.2 hI.2))
    · have hTe := transientTimeU_eq_of_snd_nonpos (γ := γ) hIII.2
      have hev := quadrantIIISol_at_transientTime hγ x₀
      have hn1 : (quadrantIIISol γ x₀ (-x₀.2 / γ)).1 ≠ 0 := by
        rw [hev.2]; rcases hne with h1 | h2
        · linarith [lt_of_le_of_ne hIII.1 h1, show 0 ≤ x₀.2 ^ 2 / (2 * γ) by positivity]
        · linarith [div_pos (sq_pos_of_ne_zero h2) (by positivity : 0 < 2 * γ)]
      dsimp only [T_U, xU]; rw [ite_eq_right hI, hTe]
      exact ⟨hTe ▸ hT_U, isNonautDiffInclusionSolOn_quadrantIIISol hγ hIII.1 hIII.2,
        quadrantIIISol_zero γ x₀, hev.1, hn1,
        fun t ht ↦ (quadrantIIISol_mem_quadrantU_on_Icc hγ hIII.1 hIII.2 ht).2.2⟩

private lemma regionCa_conv_spec {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ} (hxCa : x₀ ∈ regionCa γ) :
    0 ≤ unperturbedConvergenceTime γ x₀ ∧ unperturbedSol γ x₀ 0 = x₀ ∧
      IsModifiedQCSol γ 0 (unperturbedSol γ x₀) ∧
      (∀ t ≥ unperturbedConvergenceTime γ x₀, unperturbedSol γ x₀ t = 0) ∧
      (∀ t ≥ 0, |controlLaw γ (unperturbedSol γ x₀ t)| ≤ γ) ∧
      (∀ y : ℝ → ℝ × ℝ, IsModifiedQCSol γ 0 y → y 0 = x₀ →
        ∀ t ≥ 0, y t = unperturbedSol γ x₀ t) := by
  have hx1_ne := fst_ne_zero_of_mem_quadrantC (regionCa_subset_quadrantC γ hxCa)
  have h0 : x₀ ≠ 0 := fun h ↦ hx1_ne (by simp [h])
  have hxU_not : ¬ (0 ≤ x₀.1 * x₀.2) := by
    rw [← mem_quadrantU_iff]
    exact fun hU ↦ disjoint_quadrantU_quadrantC.notMem_of_mem_left hU
      (regionCa_subset_quadrantC γ hxCa)
  let T_C := repairedConvergenceTimeCa γ x₀; have hT_nn := repairedConvergenceTimeCa_nonneg γ x₀
  have hTe : unperturbedConvergenceTime γ x₀ = T_C := by
    rw [unperturbedConvergenceTime_def, ite_eq_right h0, ite_eq_right hxU_not]
  have hxe : unperturbedSol γ x₀ = fun t ↦ if t ≤ T_C then
      (if 0 < x₀.1 then harmonicSolIV γ x₀ else harmonicSolII γ x₀) t else 0 := by
    funext t; rw [unperturbedSol_def, ite_eq_right h0, ite_eq_right hxU_not]
  rcases lt_or_gt_of_ne hx1_ne with hneg | hpos
  · have hxII : unperturbedSol γ x₀ = fun t ↦ if t ≤ T_C then harmonicSolII γ x₀ t else 0 := by
      funext t; rw [hxe]; dsimp only; rw [ite_eq_right (not_lt.mpr hneg.le)]
    rw [hxII]
    refine ⟨hTe ▸ hT_nn,
      by dsimp only; rw [ite_eq_left hT_nn]; exact prop1_harmonicSolII_init hxCa hneg,
      prop1_harmonicSolII_isModifiedQCSol hxCa hneg, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun y hy hy0 t ht ↦ prop1_harmonicSolII_unique hxCa hneg hy hy0 t ht⟩
    · rw [hTe] at ht; dsimp only
      rcases ht.eq_or_lt with rfl | hgt
      · rw [ite_eq_left le_rfl]; exact prop1_harmonicSolII_terminal hxCa hneg
      · rw [ite_eq_right (not_le_of_gt hgt)]
    · dsimp only; by_cases htT : t ≤ T_C
      · rw [ite_eq_left htT]; exact prop1_harmonicSolII_abs_control_le hxCa hneg ⟨ht, htT⟩
      · rw [ite_eq_right htT, controlLaw_zero, abs_zero]; exact hγ.le
  · have hxIV : unperturbedSol γ x₀ = fun t ↦ if t ≤ T_C then harmonicSolIV γ x₀ t else 0 := by
      funext t; rw [hxe]; dsimp only; rw [ite_eq_left hpos]
    rw [hxIV]
    refine ⟨hTe ▸ hT_nn,
      by dsimp only; rw [ite_eq_left hT_nn]; exact prop1_harmonicSolIV_init hxCa hpos,
      prop1_harmonicSolIV_isModifiedQCSol hxCa hpos, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun y hy hy0 t ht ↦ prop1_harmonicSolIV_unique hxCa hpos hy hy0 t ht⟩
    · rw [hTe] at ht; dsimp only
      rcases ht.eq_or_lt with rfl | hgt
      · rw [ite_eq_left le_rfl]; exact prop1_harmonicSolIV_terminal hxCa hpos
      · rw [ite_eq_right (not_le_of_gt hgt)]
    · dsimp only; by_cases htT : t ≤ T_C
      · rw [ite_eq_left htT]; exact prop1_harmonicSolIV_abs_control_le hxCa hpos ⟨ht, htT⟩
      · rw [ite_eq_right htT, controlLaw_zero, abs_zero]; exact hγ.le

/-- **Full unperturbed trajectory and finite-time convergence theorem** on `quadrantU ∪ regionCa γ`
(`\label{sec:3}`). -/
theorem unperturbed_finite_time_convergence {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ quadrantU ∪ regionCa γ) :
    0 ≤ unperturbedConvergenceTime γ x₀ ∧ unperturbedSol γ x₀ 0 = x₀ ∧
      IsModifiedQCSol γ 0 (unperturbedSol γ x₀) ∧
      (∀ t ≥ unperturbedConvergenceTime γ x₀, unperturbedSol γ x₀ t = 0) ∧
      (∀ t ≥ 0, |controlLaw γ (unperturbedSol γ x₀ t)| ≤ γ) ∧
      (∀ y : ℝ → ℝ × ℝ, IsModifiedQCSol γ 0 y → y 0 = x₀ →
        ∀ t ≥ 0, y t = unperturbedSol γ x₀ t) := by
  by_cases h0 : x₀ = 0
  · subst h0
    have hT0 : unperturbedConvergenceTime γ 0 = 0 := by rw [unperturbedConvergenceTime_def]; simp
    have hxe : unperturbedSol γ 0 = 0 := funext fun _ ↦ by rw [unperturbedSol_def]; simp
    rw [hxe]
    exact ⟨by simp [hT0], rfl,
      isModifiedQCSol_zero (Eventually.of_forall fun _ ↦ by simpa using hγ.le),
      fun _ _ ↦ rfl, fun _ _ ↦ by simpa using hγ.le,
      fun y hy hy0 t ht ↦ eq_zero_of_isModifiedQCSol_zero_origin hγ hy hy0 t ht⟩
  · rcases hx₀ with hxU | hxCa
    · obtain ⟨hT_U, hU_sol, hU_init, hU_snd, hU_fst, hU_mem⟩ := quadrantU_mid_spec hγ h0 hxU
      have hUm : 0 ≤ x₀.1 * x₀.2 := mem_quadrantU_iff.mp hxU
      let T_U := transientTimeU γ x₀
      let xU := if 0 ≤ x₀.1 ∧ 0 ≤ x₀.2 then quadrantISol γ x₀ else quadrantIIISol γ x₀
      let x_mid := xU T_U
      have haxis := harmonicSol_axis_spec hγ hU_fst
      rw [← show x_mid = (x_mid.1, 0) from Prod.ext rfl hU_snd] at haxis
      obtain ⟨hTC_p, hxC_init, hxC_term, _, hxC_ctrl, hxC_sol, hxC_uniq⟩ := haxis
      let T_C := repairedConvergenceTimeCa γ x_mid
      let xC := if 0 < x_mid.1 then harmonicSolIV γ x_mid else harmonicSolII γ x_mid
      have hTe : unperturbedConvergenceTime γ x₀ = T_U + T_C := by
        rw [unperturbedConvergenceTime_def, ite_eq_right h0, ite_eq_left hUm]
      have hxe : unperturbedSol γ x₀ = fun t ↦ if t ≤ T_U then xU t else
          (fun τ ↦ if τ ≤ T_C then xC τ else 0) (t - T_U) := by
        funext t; rw [unperturbedSol_def, ite_eq_right h0, ite_eq_left hUm]
        dsimp only [T_U, xU, x_mid, T_C, xC]; by_cases ht1 : t ≤ T_U
        · simp [T_U, ht1]
        · simp only [T_U, ht1, ↓reduceIte, sub_le_iff_le_add']
      refine ⟨by rw [hTe]; linarith, by rw [hxe]; dsimp only; rw [ite_eq_left hT_U]; exact hU_init,
        ?_, ?_, ?_, ?_⟩
      · rw [hxe]
        exact isModifiedQCSol_concat' hT_U hU_sol hxC_sol (by
          change (if (0 : ℝ) ≤ T_C then xC 0 else 0) = x_mid
          rw [ite_eq_left hTC_p.le]; exact hxC_init)
      · intro t ht; rw [hTe] at ht; rw [hxe]; dsimp only
        rw [ite_eq_right (not_le_of_gt (lt_of_lt_of_le (by linarith) ht))]
        rcases ht.eq_or_lt with rfl | hgt
        · rw [add_sub_cancel_left, ite_eq_left le_rfl]; exact hxC_term
        · rw [ite_eq_right (not_le_of_gt (by linarith))]
      · intro t ht; rw [hxe]; dsimp only
        by_cases ht1 : t ≤ T_U
        · rw [ite_eq_left ht1]; exact abs_controlLaw_le_on_U hγ.le (hU_mem t ⟨ht, ht1⟩)
        · rw [ite_eq_right ht1]
          by_cases ht2 : t - T_U ≤ T_C
          · rw [ite_eq_left ht2]; exact hxC_ctrl (t - T_U) ⟨sub_nonneg.mpr (le_of_not_ge ht1), ht2⟩
          · rw [ite_eq_right ht2, controlLaw_zero, abs_zero]; exact hγ.le
      · intro y hy hy0 t ht
        have hr := sol_quadrantU_reaches_x1_axis hγ hy (by rwa [hy0]); rw [hy0] at hr
        have hyU : ∀ s ∈ Set.Icc 0 T_U, y s = xU s := fun s hs ↦ by
          by_cases hI : 0 ≤ x₀.1 ∧ 0 ≤ x₀.2
          · simpa only [xU, ite_eq_left hI] using hr.2.2.2.2.1 hI hs
          · simpa only [xU, ite_eq_right hI] using
              hr.2.2.2.2.2 ((mem_quadrantU_iff_quadrants.mp hxU).resolve_left hI) hs
        rw [hxe]; dsimp only
        by_cases ht1 : t ≤ T_U
        · rw [ite_eq_left ht1]; exact hyU t ⟨ht, ht1⟩
        · rw [ite_eq_right ht1]
          simpa [sub_add_cancel] using hxC_uniq (fun τ ↦ y (τ + T_U)) (by simpa using hy.shift hT_U)
            (by simpa using hyU T_U (right_mem_Icc.mpr hT_U)) (t - T_U)
            (sub_nonneg.mpr (le_of_not_ge ht1))
    · exact regionCa_conv_spec hγ hxCa

/-- Phase-flow invariance for `quadrantU \ {0}`: `unperturbedSol γ x₀` stays in `quadrantU` on
`[0, transientTimeU γ x₀]` and in `regionCa γ` on `(transientTimeU γ x₀, unperturbedConvergenceTime
γ x₀)`. -/
theorem unperturbedSol_mem_regionCa_after_transientTime {γ : ℝ} (hγ : 0 < γ) {x₀ : ℝ × ℝ}
    (hxU : x₀ ∈ quadrantU) (hx0 : x₀ ≠ 0) :
    (∀ t ∈ Set.Icc 0 (transientTimeU γ x₀), unperturbedSol γ x₀ t ∈ quadrantU) ∧
      (∀ t ∈ Set.Ioo (transientTimeU γ x₀) (unperturbedConvergenceTime γ x₀),
        unperturbedSol γ x₀ t ∈ regionCa γ) := by
  obtain ⟨_, _, _, hU_snd, hU_fst, hU_mem⟩ := quadrantU_mid_spec hγ hx0 hxU
  have hUm : 0 ≤ x₀.1 * x₀.2 := mem_quadrantU_iff.mp hxU
  let T_U := transientTimeU γ x₀
  let xU := if 0 ≤ x₀.1 ∧ 0 ≤ x₀.2 then quadrantISol γ x₀ else quadrantIIISol γ x₀
  let x_mid := xU T_U
  have haxis := harmonicSol_axis_spec hγ hU_fst
  rw [← show x_mid = (x_mid.1, 0) from Prod.ext rfl hU_snd] at haxis
  have hxe : unperturbedSol γ x₀ = fun t ↦ if t ≤ T_U then xU t else
      if t ≤ T_U + repairedConvergenceTimeCa γ x_mid then
        (if 0 < x_mid.1 then harmonicSolIV γ x_mid else harmonicSolII γ x_mid) (t - T_U)
      else 0 := by
    funext t; rw [unperturbedSol_def, ite_eq_right hx0, ite_eq_left hUm]
  have hTe : unperturbedConvergenceTime γ x₀ = T_U + repairedConvergenceTimeCa γ x_mid := by
    rw [unperturbedConvergenceTime_def, ite_eq_right hx0, ite_eq_left hUm]
  refine ⟨fun t ht ↦ by rw [hxe]; dsimp only; rw [ite_eq_left ht.2]; exact hU_mem t ht,
    fun t ht ↦ ?_⟩
  rw [hTe] at ht; rw [hxe]; dsimp only; rw [ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2.le]
  exact haxis.2.2.2.1 (t - T_U) ⟨sub_pos.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩

/-- Section 3.3 numerical gain admissibility (`\label{sec:3:sub:3}`): `γ = 100 > 0` admits zero
disturbance and finite-time convergence on `quadrantU ∪ regionCa 100`. -/
theorem section3_numerical_gain_admissible :
    (0 : ℝ) < 100 ∧ IsBoundedMeasurableDisturbance 0 0 ∧
      ((1 : ℝ), (1 : ℝ)) ∈ quadrantU ∧ ((1 : ℝ), (-1 : ℝ)) ∈ regionCa 100 ∧
      ((-1 : ℝ), (1 : ℝ)) ∈ regionCa 100 ∧
      (∀ x₀ ∈ quadrantU ∪ regionCa 100,
        IsModifiedQCSol 100 0 (unperturbedSol 100 x₀) ∧
          ∀ t ≥ unperturbedConvergenceTime 100 x₀, unperturbedSol 100 x₀ t = 0) := by
  refine ⟨by norm_num, isBoundedMeasurableDisturbance_zero le_rfl, by simp,
    by simp [mem_regionCa_iff, mem_quadrantC_iff]; norm_num,
    by simp [mem_regionCa_iff, mem_quadrantC_iff]; norm_num, fun x₀ hx₀ ↦ ?_⟩
  have hc := unperturbed_finite_time_convergence (γ := 100) (by norm_num) hx₀
  exact ⟨hc.2.2.1, hc.2.2.2.1⟩

end GlobalUnperturbed

end Papers.arxiv_2512_05727
