module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12257.Model

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Behavioral-Feedback SIR Model: Global Well-Posedness and Qualitative Asymptotics

Global forward existence, uniqueness, canonical trajectory selection, and asymptotic behavior
(Lemma 1) in both the reduced 2D epidemic triangle `stateSetS` and the canonical 3D probability
simplex `simplexΔ = ODE.massSimplex (Fin 3) 1` for Section 2.1 of Martina Alutto, Leonardo
Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise, *Behavioral-feedback SIR epidemic
model: analysis and control* (`arXiv:2509.12257v1`), proved under standard Lean axioms.

## Main declarations

* **Existence, uniqueness, and canonical trajectory**: `exists_bfSirSol`,
  `bfSirSol_eqOn_of_eq_zero`, `existsUnique_bfSirSol`, `existsUnique_bfSirSol3D`, `bfSirTraj`,
  `bfSirTraj_def`, `bfSirTraj_spec`, and `eq_bfSirTraj_of_isBFSIRSol`.
* **Qualitative monotonicity and invariance**: `bfSirSol_antitone_fst`,
  `bfSirSol_fst_eq_zero_of_zero`, `bfSirSol_pos_snd_iff`, `bfSirSol_snd_eq_zero_of_zero`,
  `bfSirSol_pos_fst_iff`, `bfSirSol3D_antitone_fst`, and `bfSirSol3D_pos_snd_iff`.
* **Asymptotic convergence and Lemma 1**: `bfSirSol_tendsto_limit`, `bfSirSol3D_tendsto_limit`,
  `bfSir2D_wellposedness`, and `bfSir3D_wellposedness`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 2.1, Lemma 1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

/-! ### 1. Clamped Vector Field and Lyapunov Barrier for Global Existence -/

private def c01 (r : ℝ) : ℝ := max 0 (min 1 r)

private lemma c01_mem_Icc (r : ℝ) : c01 r ∈ Icc 0 1 :=
  ⟨le_max_left 0 (min 1 r), max_le zero_le_one (min_le_left 1 r)⟩

private lemma c01_eq_self {r : ℝ} (hr : r ∈ Icc 0 1) : c01 r = r := by
  simp only [c01, min_eq_right hr.2, max_eq_right hr.1]

private lemma c01_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) : c01 r = 0 := by
  simp only [c01, min_eq_right (hr.trans zero_le_one), max_eq_left hr]

private lemma continuous_c01 : Continuous c01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma stateToSimplex_simplexToState_of_mem {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ simplexΔ) : stateToSimplex (simplexToState q) = q := by
  have hsum := hq.2
  rw [Fin.sum_univ_three] at hsum
  ext i
  fin_cases i <;>
    simp [stateToSimplex_apply_zero, stateToSimplex_apply_one, stateToSimplex_apply_two,
      simplexToState_apply]
  linarith

private lemma isBFSIRSol_hasDerivAt_fst {b : ℝ → ℝ} {a γ : ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ (sol r).1)
      (-b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2) s :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (hsol.hasDerivAt hs)).congr_deriv (by simp [bfSirField_def])

private lemma isBFSIRSol_hasDerivAt_snd {b : ℝ → ℝ} {a γ : ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ (sol r).2)
      (b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 - γ * (sol s).2) s :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (hsol.hasDerivAt hs)).congr_deriv (by simp [bfSirField_def])

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp only [min_eq_left (le_of_lt hs)]
    rw [min_eq_left hr.le]
    exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]
        exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
            (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _))
            (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp only [min_eq_right (le_of_lt hs), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  have hmax_eq : ∀ s : ℝ, max s 0 = -min (-s) 0 := fun s ↦ by
    rcases le_total s 0 with h | h <;> simp [h]
  have heq : (fun s : ℝ ↦ (max s 0) ^ 2) = (fun s : ℝ ↦ (min (-s) 0) ^ 2) := by
    ext s
    rw [hmax_eq s]
    ring
  rw [heq]
  have hd := (hasDerivAt_sq_min_zero (-r)).comp r (hasDerivAt_id' r).neg
  refine hd.congr_deriv ?_
  rw [hmax_eq r]
  ring

private def bfSirClampedField (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-b (c01 p.1) / (1 + a * c01 p.2) * c01 p.1 * c01 p.2,
    b (c01 p.1) / (1 + a * c01 p.2) * c01 p.1 * c01 p.2 - γ * c01 p.2)

private lemma bfSirClampedField_eq_of_mem {b : ℝ → ℝ} {a γ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ stateSetS) : bfSirClampedField b a γ p = bfSirField b a γ p := by
  have hmem := mem_Icc_of_mem_stateSetS hp
  simp only [bfSirClampedField, bfSirField_def, c01_eq_self hmem.1, c01_eq_self hmem.2]

private lemma continuous_bfSirClampedField {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_cont : ContinuousOn b (Icc 0 1)) : Continuous (bfSirClampedField b a γ) := by
  have hb_comp : Continuous (fun p : ℝ × ℝ ↦ b (c01 p.1)) :=
    hb_cont.comp_continuous (continuous_c01.comp continuous_fst) fun p ↦ c01_mem_Icc p.1
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ c01 p.1) := continuous_c01.comp continuous_fst
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ c01 p.2) := continuous_c01.comp continuous_snd
  have hden : ∀ p : ℝ × ℝ, 1 + a * c01 p.2 ≠ 0 := fun p ↦ by
    linarith [mul_nonneg ha (c01_mem_Icc p.2).1]
  have hden_cont : Continuous (fun p : ℝ × ℝ ↦ 1 + a * c01 p.2) :=
    continuous_const.fun_add (continuous_const.fun_mul hc2)
  exact ((hb_comp.fun_neg.div hden_cont hden).fun_mul hc1 |>.fun_mul hc2).prodMk
    (((hb_comp.div hden_cont hden).fun_mul hc1 |>.fun_mul hc2).fun_sub
      (continuous_const.fun_mul hc2))

private def trapEnergy (p : ℝ × ℝ) : ℝ :=
  (min p.1 0) ^ 2 + (min p.2 0) ^ 2 + (max (p.1 + p.2 - 1) 0) ^ 2

private lemma trapEnergy_le_zero_iff {p : ℝ × ℝ} : trapEnergy p ≤ 0 ↔ p ∈ stateSetS := by
  have h1 : 0 ≤ (min p.1 0) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (min p.2 0) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (max (p.1 + p.2 - 1) 0) ^ 2 := sq_nonneg _
  constructor
  · intro hle
    dsimp only [trapEnergy] at hle
    have e1 : (min p.1 0) ^ 2 = 0 := by linarith
    have e2 : (min p.2 0) ^ 2 = 0 := by linarith
    have e3 : (max (p.1 + p.2 - 1) 0) ^ 2 = 0 := by linarith
    rw [sq_eq_zero_iff] at e1 e2 e3
    exact ⟨by linarith [min_le_left p.1 0], by linarith [min_le_left p.2 0],
      by linarith [le_max_left (p.1 + p.2 - 1) 0]⟩
  · intro hp
    rw [mem_stateSetS_iff] at hp
    simp [trapEnergy, min_eq_right hp.1, min_eq_right hp.2.1,
      max_eq_right (by linarith [hp.2.2] : p.1 + p.2 - 1 ≤ 0)]

private def trapEnergyDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (2 * min p.1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * min p.2 0) • ContinuousLinearMap.snd ℝ ℝ ℝ +
    (2 * max (p.1 + p.2 - 1) 0) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_trapEnergy (p : ℝ × ℝ) :
    HasFDerivAt trapEnergy (trapEnergyDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (min q.1 0) ^ 2)
      ((2 * min p.1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    ((hasDerivAt_sq_min_zero p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv (by ext <;> simp)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (min q.2 0) ^ 2)
      ((2 * min p.2 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hasDerivAt_sq_min_zero p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv (by ext <;> simp)
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2 - 1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).sub_const 1
  have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ (max (q.1 + q.2 - 1) 0) ^ 2)
      ((2 * max (p.1 + p.2 - 1) 0) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have hd := (hasDerivAt_sq_max_zero (p.1 + p.2 - 1)).hasFDerivAt.comp p hsum
    exact hd.congr_fderiv (by ext <;> simp)
  exact (h1.add h2).add h3

private lemma trapEnergyDeriv_bfSirClampedField_nonpos {b : ℝ → ℝ} {a γ : ℝ} (hγ : 0 < γ)
    (p : ℝ × ℝ) : trapEnergyDeriv p (bfSirClampedField b a γ p) ≤ 0 := by
  simp only [trapEnergyDeriv, bfSirClampedField, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have t1 : (2 * min p.1 0) * (-b (c01 p.1) / (1 + a * c01 p.2) * c01 p.1 * c01 p.2) = 0 := by
    rcases le_or_gt p.1 0 with hp1 | hp1
    · simp [c01_eq_zero_of_nonpos hp1]
    · rw [min_eq_right hp1.le, mul_zero, zero_mul]
  have t2 : (2 * min p.2 0) *
      (b (c01 p.1) / (1 + a * c01 p.2) * c01 p.1 * c01 p.2 - γ * c01 p.2) = 0 := by
    rcases le_or_gt p.2 0 with hp2 | hp2
    · rw [c01_eq_zero_of_nonpos hp2, mul_zero, mul_zero, sub_zero, mul_zero]
    · rw [min_eq_right hp2.le, mul_zero, zero_mul]
  have hsum : -b (c01 p.1) / (1 + a * c01 p.2) * c01 p.1 * c01 p.2 +
      (b (c01 p.1) / (1 + a * c01 p.2) * c01 p.1 * c01 p.2 - γ * c01 p.2) =
      -(γ * c01 p.2) := by ring
  rw [t1, t2, zero_add, zero_add, hsum]
  have hmax_nn : 0 ≤ 2 * max (p.1 + p.2 - 1) 0 := mul_nonneg zero_le_two (le_max_right _ _)
  have hc2_nn : 0 ≤ γ * c01 p.2 := mul_nonneg hγ.le (c01_mem_Icc p.2).1
  nlinarith

/-! ### 2. Global Existence, Uniqueness, and Canonical Trajectory -/

/-- Existence of a global forward solution on `stateSetS` assuming only continuity of `b`. -/
theorem exists_bfSirSol {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    ∃ sol : ℝ → ℝ × ℝ, IsBFSIRSol b a γ p₀ sol := by
  have heq0 : trapEnergy p₀ = 0 :=
    le_antisymm (trapEnergy_le_zero_iff.mpr hp₀) (by dsimp [trapEnergy]; positivity)
  have hK : IsCompact {p : ℝ × ℝ | (0 : ℝ × ℝ →L[ℝ] ℝ) p = (0 : ℝ × ℝ →L[ℝ] ℝ) p₀ ∧
      trapEnergy p ≤ trapEnergy p₀} := by
    have hset : {p : ℝ × ℝ | (0 : ℝ × ℝ →L[ℝ] ℝ) p = (0 : ℝ × ℝ →L[ℝ] ℝ) p₀ ∧
        trapEnergy p ≤ trapEnergy p₀} = stateSetS := by
      ext p; simp only [zero_apply, true_and, mem_ofPred_eq, heq0]; exact trapEnergy_le_zero_iff
    rw [hset]; exact isCompact_stateSetS
  obtain ⟨sol, h0, hsol⟩ := ODE.exists_globalForward_of_continuous_lyapunov
    (continuous_bfSirClampedField ha hb_cont) hasFDerivAt_trapEnergy
    (trapEnergyDeriv_bfSirClampedField_nonpos hγ) (0 : ℝ × ℝ →L[ℝ] ℝ) (fun _ ↦ rfl) hK
  have hmem : ∀ t ∈ Ici 0, sol t ∈ stateSetS := fun t ht ↦
    trapEnergy_le_zero_iff.mp ((hsol t ht).2.1.trans (trapEnergy_le_zero_iff.mpr hp₀))
  refine ⟨sol, h0, hmem, fun t ht ↦ ?_⟩
  rw [← bfSirClampedField_eq_of_mem (hmem t ht)]
  exact (hsol t ht).2.2.1

/-- Two global BF-SIR solutions starting from the same initial state coincide on `[0, ∞)`. -/
theorem bfSirSol_eqOn_of_eq_zero {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    {p₀ : ℝ × ℝ} {sol₁ sol₂ : ℝ → ℝ × ℝ}
    (hsol₁ : IsBFSIRSol b a γ p₀ sol₁) (hsol₂ : IsBFSIRSol b a γ p₀ sol₂) :
    EqOn sol₁ sol₂ (Ici 0) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
  let x₁ : ℝ → ℝ := fun s ↦ (sol₁ s).1
  let y₁ : ℝ → ℝ := fun s ↦ (sol₁ s).2
  let x₂ : ℝ → ℝ := fun s ↦ (sol₂ s).1
  let y₂ : ℝ → ℝ := fun s ↦ (sol₂ s).2
  let E : ℝ → ℝ := fun s ↦ (x₁ s - x₂ s) ^ 2 + ((x₁ s + y₁ s) - (x₂ s + y₂ s)) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 (t + 1)) := by
    have hx₁ : ContinuousOn x₁ (Icc 0 (t + 1)) :=
      (continuous_fst.comp_continuousOn hsol₁.continuousOn).mono Icc_subset_Ici_self
    have hy₁ : ContinuousOn y₁ (Icc 0 (t + 1)) :=
      (continuous_snd.comp_continuousOn hsol₁.continuousOn).mono Icc_subset_Ici_self
    have hx₂ : ContinuousOn x₂ (Icc 0 (t + 1)) :=
      (continuous_fst.comp_continuousOn hsol₂.continuousOn).mono Icc_subset_Ici_self
    have hy₂ : ContinuousOn y₂ (Icc 0 (t + 1)) :=
      (continuous_snd.comp_continuousOn hsol₂.continuousOn).mono Icc_subset_Ici_self
    exact ((hx₁.sub hx₂).pow 2).add (((hx₁.add hy₁).sub (hx₂.add hy₂)).pow 2)
  have hd_on : ∀ s ∈ Ioo 0 (t + 1),
      HasDerivAt E
        (2 * (x₁ s - x₂ s) *
          (-b (x₁ s) / (1 + a * y₁ s) * x₁ s * y₁ s -
            (-b (x₂ s) / (1 + a * y₂ s) * x₂ s * y₂ s)) +
        2 * ((x₁ s + y₁ s) - (x₂ s + y₂ s)) * (-γ * (y₁ s - y₂ s))) s := by
    intro s hs
    have hx₁' := isBFSIRSol_hasDerivAt_fst hsol₁ hs.1
    have hy₁' := isBFSIRSol_hasDerivAt_snd hsol₁ hs.1
    have hx₂' := isBFSIRSol_hasDerivAt_fst hsol₂ hs.1
    have hy₂' := isBFSIRSol_hasDerivAt_snd hsol₂ hs.1
    have hsum₁ : HasDerivAt (fun r ↦ x₁ r + y₁ r) (-γ * y₁ s) s :=
      (hx₁'.add hy₁').congr_deriv (by ring)
    have hsum₂ : HasDerivAt (fun r ↦ x₂ r + y₂ r) (-γ * y₂ s) s :=
      (hx₂'.add hy₂').congr_deriv (by ring)
    have hsq₁ : HasDerivAt (fun r ↦ (x₁ r - x₂ r) ^ 2)
        (2 * (x₁ s - x₂ s) * (-b (x₁ s) / (1 + a * y₁ s) * x₁ s * y₁ s -
          (-b (x₂ s) / (1 + a * y₂ s) * x₂ s * y₂ s))) s :=
      ((hx₁'.fun_sub hx₂').fun_pow 2).congr_deriv (by ring)
    have hsq₂ : HasDerivAt (fun r ↦ ((x₁ r + y₁ r) - (x₂ r + y₂ r)) ^ 2)
        (2 * ((x₁ s + y₁ s) - (x₂ s + y₂ s)) * (-γ * (y₁ s - y₂ s))) s :=
      ((hsum₁.fun_sub hsum₂).fun_pow 2).congr_deriv (by ring)
    exact hsq₁.add hsq₂
  have hE0 : E 0 = 0 := by
    simp only [E, x₁, y₁, x₂, y₂, hsol₁.apply_zero, hsol₂.apply_zero, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hEn : ∀ s ∈ Icc 0 (t + 1), 0 ≤ E s := fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE' : ∀ s ∈ Ioo 0 (t + 1), deriv E s ≤ 4 * (b 1 + γ) * E s := by
    intro s hs
    rw [(hd_on s hs).deriv]
    have hm₁ := mem_Icc_of_mem_stateSetS (hsol₁.mem_domain hs.1.le)
    have hm₂ := mem_Icc_of_mem_stateSetS (hsol₂.mem_domain hs.1.le)
    have hdx : 0 ≤ (x₁ s - x₂ s) * (x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) := by
      rcases le_total (x₂ s) (x₁ s) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr
          (mul_le_mul hle (hb_mono hm₂.1 hm₁.1 hle) (hb_pos _ hm₂.1).le hm₁.1.1))
      · rw [show (x₁ s - x₂ s) * (x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) =
          (x₂ s - x₁ s) * (x₂ s * b (x₂ s) - x₁ s * b (x₁ s)) by ring]
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr
          (mul_le_mul hle (hb_mono hm₁.1 hm₂.1 hle) (hb_pos _ hm₁.1).le hm₂.1.1))
    have hd₁_ge : 1 ≤ 1 + a * y₁ s := by linarith [mul_nonneg ha hm₁.2.1]
    have hd₂_ge : 1 ≤ 1 + a * y₂ s := by linarith [mul_nonneg ha hm₂.2.1]
    have hd₁_pos : 0 < 1 + a * y₁ s := by linarith
    have hd₂_pos : 0 < 1 + a * y₂ s := by linarith
    have hden_ge : 1 ≤ (1 + a * y₁ s) * (1 + a * y₂ s) := by nlinarith
    have hg_diff : |y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s)| ≤ |y₁ s - y₂ s| := by
      have hdiff_eq : y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s) =
          (y₁ s - y₂ s) / ((1 + a * y₁ s) * (1 + a * y₂ s)) := by
        rw [div_sub_div _ _ hd₁_pos.ne' hd₂_pos.ne']; congr 1; ring
      rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
      exact div_le_self (abs_nonneg _) hden_ge
    have hfx₂_nn : 0 ≤ x₂ s * b (x₂ s) := mul_nonneg hm₂.1.1 (hb_pos _ hm₂.1).le
    have hfx₂_le : x₂ s * b (x₂ s) ≤ b 1 := by
      calc x₂ s * b (x₂ s) ≤ 1 * b (x₂ s) :=
            mul_le_mul_of_nonneg_right hm₂.1.2 (hb_pos _ hm₂.1).le
        _ = b (x₂ s) := one_mul _
        _ ≤ b 1 := hb_mono hm₂.1 ⟨zero_le_one, le_rfl⟩ hm₂.1.2
    have hy₁_div_nn : 0 ≤ y₁ s / (1 + a * y₁ s) := div_nonneg hm₁.2.1 hd₁_pos.le
    have hsplit : -b (x₁ s) / (1 + a * y₁ s) * x₁ s * y₁ s -
        (-b (x₂ s) / (1 + a * y₂ s) * x₂ s * y₂ s) =
        -((x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) * (y₁ s / (1 + a * y₁ s))) -
          (x₂ s * b (x₂ s)) * (y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s)) := by ring
    let dx : ℝ := x₁ s - x₂ s
    let du : ℝ := (x₁ s + y₁ s) - (x₂ s + y₂ s)
    have htermA : 2 * dx * (-((x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) * (y₁ s / (1 + a * y₁ s)))) ≤
        0 := by
      rw [show 2 * dx * (-((x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) * (y₁ s / (1 + a * y₁ s)))) =
        -(2 * (dx * (x₁ s * b (x₁ s) - x₂ s * b (x₂ s))) * (y₁ s / (1 + a * y₁ s))) by ring,
        neg_nonpos]
      exact mul_nonneg (mul_nonneg zero_le_two hdx) hy₁_div_nn
    have htermB : 2 * dx * (-(x₂ s * b (x₂ s)) * (y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s))) ≤
        3 * b 1 * (dx ^ 2 + du ^ 2) := by
      have habs := le_abs_self (2 * dx * (-(x₂ s * b (x₂ s)) *
        (y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s))))
      have hbd : |2 * dx * (-(x₂ s * b (x₂ s)) *
          (y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s)))| =
          2 * |dx| * (x₂ s * b (x₂ s)) *
            |y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s)| := by
        simp only [abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
          abs_of_nonneg hfx₂_nn]; ring
      have hdy : |y₁ s - y₂ s| ≤ |du| + |dx| := by
        rw [show y₁ s - y₂ s = du - dx by dsimp [du, dx]; ring]; exact abs_sub _ _
      have hb1_pos : 0 < b 1 := hb_pos 1 ⟨zero_le_one, le_rfl⟩
      have h1 : 2 * |dx| * (x₂ s * b (x₂ s)) * |y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s)| ≤
          2 * b 1 * |dx| * (|du| + |dx|) := by
        have hmul1 : 2 * |dx| * (x₂ s * b (x₂ s)) ≤ 2 * |dx| * b 1 :=
          mul_le_mul_of_nonneg_left hfx₂_le (mul_nonneg zero_le_two (abs_nonneg _))
        calc 2 * |dx| * (x₂ s * b (x₂ s)) * |y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s)|
            ≤ (2 * |dx| * b 1) * (|du| + |dx|) := mul_le_mul hmul1 (hg_diff.trans hdy)
                (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hb1_pos.le)
          _ = 2 * b 1 * |dx| * (|du| + |dx|) := by ring
      have hsq_id : 2 * |dx| * (|du| + |dx|) ≤ 3 * (dx ^ 2 + du ^ 2) := by
        nlinarith [sq_nonneg (|dx| - |du|), sq_abs dx, sq_abs du]
      have h2 : 2 * b 1 * |dx| * (|du| + |dx|) ≤ 3 * b 1 * (dx ^ 2 + du ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hsq_id hb1_pos.le]
      exact habs.trans (hbd.symm ▸ h1.trans h2)
    have htermC : 2 * du * (-γ * (y₁ s - y₂ s)) ≤ γ * (dx ^ 2 + du ^ 2) := by
      rw [show y₁ s - y₂ s = du - dx by dsimp [du, dx]; ring,
        show 2 * du * (-γ * (du - dx)) = γ * (-(2 * du ^ 2) + 2 * du * dx) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (dx - du)]) hγ.le
    have hfull : 2 * dx * (-b (x₁ s) / (1 + a * y₁ s) * x₁ s * y₁ s -
        (-b (x₂ s) / (1 + a * y₂ s) * x₂ s * y₂ s)) + 2 * du * (-γ * (y₁ s - y₂ s)) =
        2 * dx * (-((x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) * (y₁ s / (1 + a * y₁ s)))) +
          2 * dx * (-(x₂ s * b (x₂ s)) * (y₁ s / (1 + a * y₁ s) - y₂ s / (1 + a * y₂ s))) +
          2 * du * (-γ * (y₁ s - y₂ s)) := by rw [hsplit]; ring
    change 2 * dx * (-b (x₁ s) / (1 + a * y₁ s) * x₁ s * y₁ s -
        (-b (x₂ s) / (1 + a * y₂ s) * x₂ s * y₂ s)) +
        2 * du * (-γ * (y₁ s - y₂ s)) ≤ 4 * (b 1 + γ) * (dx ^ 2 + du ^ 2)
    rw [hfull]
    have hb1_pos : 0 < b 1 := hb_pos 1 ⟨zero_le_one, le_rfl⟩
    have hE_nn : 0 ≤ dx ^ 2 + du ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun s hs ↦ (hd_on s hs).differentiableAt) hE0 hEn hE'
  have hEt : E t = 0 := hzero ⟨ht, by linarith⟩
  have hx_eq : x₁ t - x₂ t = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [show 0 ≤ ((x₁ t + y₁ t) - (x₂ t + y₂ t)) ^ 2 from sq_nonneg _]) (sq_nonneg _))
  have hu_eq : (x₁ t + y₁ t) - (x₂ t + y₂ t) = 0 := sq_eq_zero_iff.mp (le_antisymm
    (by linarith [show 0 ≤ (x₁ t - x₂ t) ^ 2 from sq_nonneg _]) (sq_nonneg _))
  ext
  · exact sub_eq_zero.mp hx_eq
  · dsimp only [x₁, y₁, x₂, y₂] at hx_eq hu_eq ⊢; linarith

/-- Global existence and uniqueness of the 2D BF-SIR initial value problem on `stateSetS`. -/
theorem existsUnique_bfSirSol {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    ∃ sol : ℝ → ℝ × ℝ, IsBFSIRSol b a γ p₀ sol ∧
      ∀ sol', IsBFSIRSol b a γ p₀ sol' → EqOn sol' sol (Ici 0) := by
  obtain ⟨sol, hsol⟩ := exists_bfSirSol ha hγ hb_cont hp₀
  exact ⟨sol, hsol, fun _ hsol' ↦ bfSirSol_eqOn_of_eq_zero ha hγ hb_pos hb_mono hsol' hsol⟩

/-- Global existence and uniqueness of the 3D BF-SIR initial value problem on `simplexΔ`. -/
theorem existsUnique_bfSirSol3D {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {q₀ : EuclideanSpace ℝ (Fin 3)}
    (hq₀ : q₀ ∈ simplexΔ) :
    ∃ sol : ℝ → EuclideanSpace ℝ (Fin 3), IsBFSIRSol3D b a γ q₀ sol ∧
      ∀ sol', IsBFSIRSol3D b a γ q₀ sol' → EqOn sol' sol (Ici 0) := by
  obtain ⟨sol₂, hsol₂, huniq₂⟩ :=
    existsUnique_bfSirSol ha hγ hb_pos hb_mono hb_cont (simplexToState_mem_stateSetS hq₀)
  refine ⟨fun t ↦ stateToSimplex (sol₂ t), ?_, fun sol' hsol' t ht ↦ ?_⟩
  · simpa only [stateToSimplex_simplexToState_of_mem hq₀] using
      isBFSIRSol3D_stateToSimplex_iff.mpr hsol₂
  · have heq := huniq₂ (fun s ↦ simplexToState (sol' s))
      (isBFSIRSol_simplexToState_of_isBFSIRSol3D hsol') ht
    exact (stateToSimplex_simplexToState_of_mem (hsol'.mem_domain ht)).symm.trans
      (congrArg stateToSimplex heq)

/-- Canonical global forward trajectory starting from `p₀ ∈ stateSetS`. -/
def bfSirTraj (b : ℝ → ℝ) (a γ : ℝ) (p₀ : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ sol : ℝ → ℝ × ℝ, IsBFSIRSol b a γ p₀ sol then h.choose else fun _ ↦ p₀

/-- Defining equality for `bfSirTraj`. -/
theorem bfSirTraj_def (b : ℝ → ℝ) (a γ : ℝ) (p₀ : ℝ × ℝ) :
    bfSirTraj b a γ p₀ =
      let _ := Classical.propDecidable
      if h : ∃ sol : ℝ → ℝ × ℝ, IsBFSIRSol b a γ p₀ sol then h.choose else fun _ ↦ p₀ :=
  rfl

/-- The canonical trajectory `bfSirTraj` satisfies `IsBFSIRSol` on `[0, ∞)`. -/
theorem bfSirTraj_spec {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    IsBFSIRSol b a γ p₀ (bfSirTraj b a γ p₀) := by
  classical
  have hex : ∃ sol : ℝ → ℝ × ℝ, IsBFSIRSol b a γ p₀ sol := exists_bfSirSol ha hγ hb_cont hp₀
  simpa only [bfSirTraj, dite_eq_left hex] using hex.choose_spec

/-- Any global forward BF-SIR solution agrees with `bfSirTraj` on `[0, ∞)`. -/
theorem eq_bfSirTraj_of_isBFSIRSol {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS)
    {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol) :
    EqOn sol (bfSirTraj b a γ p₀) (Ici 0) :=
  bfSirSol_eqOn_of_eq_zero ha hγ hb_pos hb_mono hsol (bfSirTraj_spec ha hγ hb_cont hp₀)

/-! ### 3. Qualitative Monotonicity, Positivity Invariance, and Asymptotic Convergence -/

/-- Property (i): along any BF-SIR solution, the susceptible fraction `t ↦ (sol t).1` is
monotonically non-increasing on `[0, ∞)`. -/
theorem bfSirSol_antitone_fst {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    AntitoneOn (fun t ↦ (sol t).1) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (continuous_fst.comp_continuousOn hsol.continuousOn)
    (f' := fun t ↦ -b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (isBFSIRSol_hasDerivAt_fst hsol ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain ht.le)
    have hden : 0 < 1 + a * (sol t).2 := by linarith [mul_nonneg ha hm.2.1]
    have hprod : 0 ≤ b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2 :=
      mul_nonneg (mul_nonneg (div_nonneg (hb_pos _ hm.1).le hden.le) hm.1.1) hm.2.1
    rw [neg_div, neg_mul, neg_mul, neg_nonpos]
    exact hprod

/-- If the initial susceptible fraction is zero, it remains zero for all `t ≥ 0`. -/
theorem bfSirSol_fst_eq_zero_of_zero {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀ : p₀.1 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (sol t).1 = 0 := by
  have hle : (sol t).1 ≤ (sol 0).1 := bfSirSol_antitone_fst ha hb_pos hsol le_rfl ht ht
  rw [hsol.apply_zero, hp₀] at hle
  exact le_antisymm hle (hsol.mem_domain ht).1

/-- Property (ii): along any BF-SIR solution, the infected fraction `y(t)` stays positive for all
`t ≥ 0` if and only if `y(0) > 0`. -/
theorem bfSirSol_pos_snd_iff {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    (∀ t ∈ Ici 0, 0 < (sol t).2) ↔ 0 < p₀.2 := by
  refine ⟨fun h ↦ by simpa only [hsol.apply_zero] using h 0 le_rfl, fun hp₀ t ht ↦ ?_⟩
  let w : ℝ → ℝ := fun s ↦ (sol s).2 * Real.exp (γ * s)
  have hw_cont : ContinuousOn w (Ici 0) :=
    (continuous_snd.comp_continuousOn hsol.continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hw_mono : MonotoneOn w (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hw_cont
      (f' := fun s ↦ b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 *
        Real.exp (γ * s)) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hexp' : HasDerivAt (fun r ↦ Real.exp (γ * r)) (γ * Real.exp (γ * s)) s :=
        (((hasDerivAt_id' s).const_mul γ).exp).congr_deriv (by ring)
      exact (((isBFSIRSol_hasDerivAt_snd hsol hs).mul hexp').congr_deriv
        (by ring)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain hs.le)
      have hden : 0 < 1 + a * (sol s).2 := by linarith [mul_nonneg ha hm.2.1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hb_pos _ hm.1).le hden.le) hm.1.1)
        hm.2.1) (Real.exp_pos _).le
  have hle : w 0 ≤ w t := hw_mono le_rfl ht ht
  simp only [w, hsol.apply_zero, mul_zero, Real.exp_zero, mul_one] at hle
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp (hp₀.trans_le hle)

/-- If the initial infected fraction is zero, it remains zero for all `t ≥ 0`. -/
theorem bfSirSol_snd_eq_zero_of_zero {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol)
    (hp₀ : p₀.2 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (sol t).2 = 0 := by
  let v : ℝ → ℝ := fun s ↦ (sol s).2 * Real.exp (-b 1 * s)
  have hv_cont : ContinuousOn v (Ici 0) :=
    (continuous_snd.comp_continuousOn hsol.continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hv_anti : AntitoneOn v (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hv_cont
      (f' := fun s ↦ (b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 -
        γ * (sol s).2 - b 1 * (sol s).2) * Real.exp (-b 1 * s)) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hexp' : HasDerivAt (fun r ↦ Real.exp (-b 1 * r)) (-b 1 * Real.exp (-b 1 * s)) s :=
        (((hasDerivAt_id' s).const_mul (-b 1)).exp).congr_deriv (by ring)
      exact (((isBFSIRSol_hasDerivAt_snd hsol hs).mul hexp').congr_deriv
        (by ring)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain hs.le)
      have hden : 1 ≤ 1 + a * (sol s).2 := by linarith [mul_nonneg ha hm.2.1]
      have hbx : b (sol s).1 ≤ b 1 := hb_mono hm.1 ⟨zero_le_one, le_rfl⟩ hm.1.2
      have hfac : b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 ≤ b 1 := by
        calc b (sol s).1 / (1 + a * (sol s).2) * (sol s).1
            ≤ b (sol s).1 * (sol s).1 := mul_le_mul_of_nonneg_right
                (div_le_self (hb_pos _ hm.1).le hden) hm.1.1
          _ ≤ b (sol s).1 * 1 := mul_le_mul_of_nonneg_left hm.1.2 (hb_pos _ hm.1).le
          _ ≤ b 1 := by rw [mul_one]; exact hbx
      have hcoef : b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 - γ - b 1 ≤ 0 := by linarith
      have heq : (b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 -
          γ * (sol s).2 - b 1 * (sol s).2) * Real.exp (-b 1 * s) =
          (b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 - γ - b 1) * (sol s).2 *
            Real.exp (-b 1 * s) := by ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hcoef hm.2.1) (Real.exp_pos _).le
  have hle : v t ≤ v 0 := hv_anti le_rfl ht ht
  simp only [v, hsol.apply_zero, hp₀, zero_mul] at hle
  have hge : 0 ≤ (sol t).2 * Real.exp (-b 1 * t) :=
    mul_nonneg (hsol.mem_domain ht).2.1 (Real.exp_pos _).le
  exact (mul_eq_zero.mp (le_antisymm hle hge)).resolve_right (Real.exp_pos _).ne'

/-- Along any BF-SIR solution, the susceptible fraction `x(t)` stays positive for all `t ≥ 0` if
and only if `x(0) > 0`. -/
theorem bfSirSol_pos_fst_iff {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol) :
    (∀ t ∈ Ici 0, 0 < (sol t).1) ↔ 0 < p₀.1 := by
  refine ⟨fun h ↦ by simpa only [hsol.apply_zero] using h 0 le_rfl, fun hp₀ t ht ↦ ?_⟩
  let u : ℝ → ℝ := fun s ↦ (sol s).1 * Real.exp (b 1 * s)
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuous_fst.comp_continuousOn hsol.continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hu_mono : MonotoneOn u (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hu_cont
      (f' := fun s ↦ (-b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 +
        (sol s).1 * b 1) * Real.exp (b 1 * s)) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hexp' : HasDerivAt (fun r ↦ Real.exp (b 1 * r)) (b 1 * Real.exp (b 1 * s)) s :=
        (((hasDerivAt_id' s).const_mul (b 1)).exp).congr_deriv (by ring)
      exact (((isBFSIRSol_hasDerivAt_fst hsol hs).mul hexp').congr_deriv
        (by ring)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain hs.le)
      have hden : 1 ≤ 1 + a * (sol s).2 := by linarith [mul_nonneg ha hm.2.1]
      have hbx : b (sol s).1 ≤ b 1 := hb_mono hm.1 ⟨zero_le_one, le_rfl⟩ hm.1.2
      have hrate : b (sol s).1 / (1 + a * (sol s).2) * (sol s).2 ≤ b 1 := by
        calc b (sol s).1 / (1 + a * (sol s).2) * (sol s).2
            ≤ b (sol s).1 * (sol s).2 := mul_le_mul_of_nonneg_right
                (div_le_self (hb_pos _ hm.1).le hden) hm.2.1
          _ ≤ b (sol s).1 * 1 := mul_le_mul_of_nonneg_left hm.2.2 (hb_pos _ hm.1).le
          _ ≤ b 1 := by rw [mul_one]; exact hbx
      have heq : (-b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 +
          (sol s).1 * b 1) * Real.exp (b 1 * s) =
          (b 1 - b (sol s).1 / (1 + a * (sol s).2) * (sol s).2) *
            (sol s).1 * Real.exp (b 1 * s) := by ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hrate) hm.1.1) (Real.exp_pos _).le
  have hle : u 0 ≤ u t := hu_mono le_rfl ht ht
  simp only [u, hsol.apply_zero, mul_zero, Real.exp_zero, mul_one] at hle
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp (hp₀.trans_le hle)

private lemma tendsto_of_antitoneOn_Ici_bddBelow {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Ici 0)) (hbdd : ∀ t ∈ Ici 0, 0 ≤ f t) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto f atTop (𝓝 L) := by
  let g : ℝ → ℝ := fun t ↦ f (max t 0)
  have hg_anti : Antitone g := fun t₁ t₂ ht ↦
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max ht le_rfl)
  have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hbdd _ (le_max_right _ _)⟩
  have hev : g =ᶠ[atTop] f :=
    eventually_atTop.mpr ⟨0, fun t ht ↦ by simp only [g, max_eq_left ht]⟩
  exact ⟨⨅ t, g t, le_ciInf fun t ↦ hbdd _ (le_max_right _ _),
    (tendsto_atTop_ciInf hg_anti hg_bdd).congr' hev⟩

/-- Property (iii) in 2D: every BF-SIR solution converges to `(xInf, 0)` with `xInf ∈ [0, 1]`. -/
theorem bfSirSol_tendsto_limit {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    ∃ xInf ∈ Icc 0 1, Tendsto sol atTop (𝓝 (xInf, 0)) := by
  obtain ⟨xInf, hxInf_nn, hx_tend⟩ := tendsto_of_antitoneOn_Ici_bddBelow
    (bfSirSol_antitone_fst ha hb_pos hsol) fun t ht ↦ (hsol.mem_domain ht).1
  have hxInf_le : xInf ≤ 1 :=
    le_of_tendsto hx_tend (eventually_atTop.mpr ⟨0, fun t ht ↦
      (mem_Icc_of_mem_stateSetS (hsol.mem_domain ht)).1.2⟩)
  let s : ℝ → ℝ := fun t ↦ (sol t).1 + (sol t).2
  have hs_cont : ContinuousOn s (Ici 0) :=
    (continuous_fst.comp_continuousOn hsol.continuousOn).add
      (continuous_snd.comp_continuousOn hsol.continuousOn)
  have hs_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt s (-γ * (sol t).2) t := fun t ht ↦
    ((isBFSIRSol_hasDerivAt_fst hsol ht).add
      (isBFSIRSol_hasDerivAt_snd hsol ht)).congr_deriv (by ring)
  have hs_anti : AntitoneOn s (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hs_cont
      (f' := fun t ↦ -γ * (sol t).2) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hs_deriv t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (hsol.mem_domain ht.le).2.1
  obtain ⟨sInfVal, _, hs_tend⟩ := tendsto_of_antitoneOn_Ici_bddBelow hs_anti
    fun t ht ↦ add_nonneg (hsol.mem_domain ht).1 (hsol.mem_domain ht).2.1
  have hy_tend : Tendsto (fun t ↦ (sol t).2) atTop (𝓝 (sInfVal - xInf)) := by
    have heq : (fun t ↦ (sol t).2) = fun t ↦ s t - (sol t).1 := by ext t; dsimp [s]; ring
    rw [heq]; exact hs_tend.sub hx_tend
  have hyInf_nn : 0 ≤ sInfVal - xInf :=
    ge_of_tendsto hy_tend (eventually_atTop.mpr ⟨0, fun t ht ↦ (hsol.mem_domain ht).2.1⟩)
  have hyInf_zero : sInfVal - xInf = 0 := by
    by_contra hne
    have hyInf_pos : 0 < sInfVal - xInf := lt_of_le_of_ne hyInf_nn (Ne.symm hne)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hy_tend (Ioi_mem_nhds (half_lt_self hyInf_pos)))
    let T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let ε : ℝ := (sInfVal - xInf) / 2
    have hε_pos : 0 < ε := half_pos hyInf_pos
    let t₁ : ℝ := T + (s T + 1) / (γ * ε)
    have hT_lt : T < t₁ := by
      have hsT_nn : 0 ≤ s T :=
        add_nonneg (hsol.mem_domain hT_pos.le).1 (hsol.mem_domain hT_pos.le).2.1
      linarith [div_pos (by linarith : 0 < s T + 1) (mul_pos hγ hε_pos)]
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc T t₁)
      (hs_cont.mono (fun r hr ↦ hT_pos.le.trans hr.1))
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact (hs_deriv r (hT_pos.trans hr.1)).differentiableAt.differentiableWithinAt)
      (C := -(γ * ε)) (fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [(hs_deriv r (hT_pos.trans hr.1)).deriv]
        have hy_gt : ε < (sol r).2 := hT₀ r ((le_max_left T₀ 1).trans hr.1.le)
        nlinarith)
      T ⟨le_rfl, hT_lt.le⟩ t₁ ⟨hT_lt.le, le_rfl⟩ hT_lt.le
    have hs_t₁_nn : 0 ≤ s t₁ :=
      add_nonneg (hsol.mem_domain (hT_pos.le.trans hT_lt.le)).1
        (hsol.mem_domain (hT_pos.le.trans hT_lt.le)).2.1
    have hcalc : -(γ * ε) * (t₁ - T) = -(s T + 1) := by
      have hden : γ * ε ≠ 0 := (mul_pos hγ hε_pos).ne'
      dsimp only [t₁]; field_simp [hden]; ring
    linarith
  rw [hyInf_zero] at hy_tend
  exact ⟨xInf, ⟨hxInf_nn, hxInf_le⟩, hx_tend.prodMk_nhds hy_tend⟩

/-! ### 4. 3D Simplex Qualitative Properties and Unified Lemma 1 Statements -/

/-- Along any 3D simplex BF-SIR solution, `t ↦ sol t 0` is non-increasing on `[0, ∞)`. -/
theorem bfSirSol3D_antitone_fst {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {q₀ : EuclideanSpace ℝ (Fin 3)}
    {sol : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsBFSIRSol3D b a γ q₀ sol) :
    AntitoneOn (fun t ↦ sol t 0) (Ici 0) :=
  bfSirSol_antitone_fst ha hb_pos (isBFSIRSol_simplexToState_of_isBFSIRSol3D hsol)

/-- Along any 3D simplex BF-SIR solution, `sol t 1 > 0` on `[0, ∞)` iff `q₀ 1 > 0`. -/
theorem bfSirSol3D_pos_snd_iff {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {q₀ : EuclideanSpace ℝ (Fin 3)}
    {sol : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsBFSIRSol3D b a γ q₀ sol) :
    (∀ t ∈ Ici 0, 0 < sol t 1) ↔ 0 < q₀ 1 :=
  bfSirSol_pos_snd_iff ha hb_pos (isBFSIRSol_simplexToState_of_isBFSIRSol3D hsol)

/-- Every 3D simplex BF-SIR solution converges as `t → ∞` to `(xInf, 0, 1 - xInf)`. -/
theorem bfSirSol3D_tendsto_limit {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {q₀ : EuclideanSpace ℝ (Fin 3)}
    {sol : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsBFSIRSol3D b a γ q₀ sol) :
    ∃ xInf ∈ Icc 0 1, Tendsto sol atTop (𝓝 (WithLp.toLp 2 ![xInf, 0, 1 - xInf])) := by
  obtain ⟨xInf, hxInf, hlim⟩ :=
    bfSirSol_tendsto_limit ha hγ hb_pos (isBFSIRSol_simplexToState_of_isBFSIRSol3D hsol)
  have hcont : Continuous stateToSimplex :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> continuity)
  have hten : Tendsto (fun t ↦ stateToSimplex (simplexToState (sol t))) atTop
      (𝓝 (WithLp.toLp 2 ![xInf, 0, 1 - xInf])) := by
    have h2 : stateToSimplex (xInf, 0) = WithLp.toLp 2 ![xInf, 0, 1 - xInf] := by
      simp only [stateToSimplex_def, sub_zero]
    rw [← h2]; exact (hcont.tendsto _).comp hlim
  have hev : (fun t ↦ stateToSimplex (simplexToState (sol t))) =ᶠ[atTop] sol := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact stateToSimplex_simplexToState_of_mem (hsol.mem_domain ht)
  exact ⟨xInf, hxInf, hten.congr' hev⟩

/-- Combined well-posedness and qualitative asymptotic properties (Lemma 1) for the reduced 2D
BF-SIR system on `stateSetS`: existence, uniqueness, monotonicity of `x(t)`, positivity invariance
of `y(t)`, and convergence `(x(t), y(t)) → (xInf, 0)` as `t → +∞`. -/
theorem bfSir2D_wellposedness {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    ∃ sol : ℝ → ℝ × ℝ,
      IsBFSIRSol b a γ p₀ sol ∧
      (∀ sol', IsBFSIRSol b a γ p₀ sol' → EqOn sol' sol (Ici 0)) ∧
      AntitoneOn (fun t ↦ (sol t).1) (Ici 0) ∧
      ((∀ t ∈ Ici 0, 0 < (sol t).2) ↔ 0 < p₀.2) ∧
      ∃ xInf ∈ Icc 0 1, Tendsto sol atTop (𝓝 (xInf, 0)) := by
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_bfSirSol ha hγ hb_pos hb_mono hb_cont hp₀
  exact ⟨sol, hsol, huniq,
    bfSirSol_antitone_fst ha hb_pos hsol,
    bfSirSol_pos_snd_iff ha hb_pos hsol,
    bfSirSol_tendsto_limit ha hγ hb_pos hsol⟩

/-- Combined well-posedness and qualitative asymptotic properties (Lemma 1) on the probability
simplex `simplexΔ`: existence, uniqueness, monotonicity of `x(t)`, positivity invariance of
`y(t)`, and convergence `(x(t), y(t), z(t)) → (xInf, 0, 1 - xInf)` as `t → +∞`. -/
theorem bfSir3D_wellposedness {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {q₀ : EuclideanSpace ℝ (Fin 3)}
    (hq₀ : q₀ ∈ simplexΔ) :
    ∃ sol : ℝ → EuclideanSpace ℝ (Fin 3),
      IsBFSIRSol3D b a γ q₀ sol ∧
      (∀ sol', IsBFSIRSol3D b a γ q₀ sol' → EqOn sol' sol (Ici 0)) ∧
      AntitoneOn (fun t ↦ sol t 0) (Ici 0) ∧
      ((∀ t ∈ Ici 0, 0 < sol t 1) ↔ 0 < q₀ 1) ∧
      ∃ xInf ∈ Icc 0 1, Tendsto sol atTop (𝓝 (WithLp.toLp 2 ![xInf, 0, 1 - xInf])) := by
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_bfSirSol3D ha hγ hb_pos hb_mono hb_cont hq₀
  exact ⟨sol, hsol, huniq,
    bfSirSol3D_antitone_fst ha hb_pos hsol,
    bfSirSol3D_pos_snd_iff ha hb_pos hsol,
    bfSirSol3D_tendsto_limit ha hγ hb_pos hsol⟩

end Papers.arxiv_2509_12257
