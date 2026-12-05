module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.Defs
public import Papers.arxiv_2510_16613.Characteristics
public import Papers.arxiv_2510_16613.PeriodAndPulse
public import Papers.arxiv_2510_16613.MainTheorem
public import Papers.arxiv_2510_16613.Comment3ODE
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Blow-up Criteria, Qualitative Properties, and Analytical Links (`arXiv:2510.16613`)

Section 3.1, 3.2, 3.3, and 4.1 results from Rozanova & Chizhonkov (`arXiv:2510.16613v1`):

* Signed square-root characteristic form (`\eqref{char1d+}`), Eulerian-to-characteristic
  derivative system (`\eqref{char1d}`), and phase-plane ellipse comparison (`\eqref{K}`).
* Finite-time gradient blowup (`charQ < 0`, hence nonexistence of `C¹` global Cauchy solutions) for
  any smooth initial data with nonconstant characteristic energy invariant `C(ρ)` (`Section 3.1`),
  and joint smooth-existence-plus-eventual-blowup specialization of Theorem 1.
* Comment 1 (`K_- → 1⁻`) and Comment 4 (`n`-monotonicity) of Section 3.2, plus Section 3.3 root
  equivalence and `\eqref{prop}` density estimate.
* Odd symmetry of characteristic and Eulerian solutions for odd profiles (`\eqref{cd1all}`),
  logarithmic derivative and integral divergence (`Section 4.1`), and `p → -∞` blowup under
  `e → -∞`.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

/-! ### Section 3.1: Characteristic Eliminated Form, Eulerian `\eqref{char1d}`, and `\eqref{K}` -/

/-- Eliminated characteristic ODE `\eqref{char1d+}`: along `charPPt P₀ E₀`, `E(θ)² = C - 2 γ(P)`,
giving `dP/dθ = -√(C - 2 √(1 + P²))` when `E(θ) ≥ 0` and `+√(...)` when `E(θ) ≤ 0`. -/
theorem charPPt_hasDerivAt_sqrt (P₀ E₀ θ : ℝ) :
    (0 ≤ charEPt P₀ E₀ θ → HasDerivAt (charPPt P₀ E₀)
      (-Real.sqrt (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 -
        2 * Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2))) θ) ∧
    (charEPt P₀ E₀ θ ≤ 0 → HasDerivAt (charPPt P₀ E₀)
      (Real.sqrt (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 -
        2 * Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2))) θ) ∧
    (deriv (charPPt P₀ E₀) θ) ^ 2 =
      2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 - 2 * Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) := by
  have hfi := firstIntegral_charPt P₀ E₀ θ
  have hE_sq : 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 -
      2 * Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) = charEPt P₀ E₀ θ ^ 2 := by linarith
  have hhd := hasDerivAt_charPPt P₀ E₀ θ
  refine ⟨fun hnn ↦ ?_, fun hnp ↦ ?_, ?_⟩
  · have hsqrt : Real.sqrt (charEPt P₀ E₀ θ ^ 2) = charEPt P₀ E₀ θ := Real.sqrt_sq hnn
    rwa [hE_sq, hsqrt]
  · have hsqrt : Real.sqrt (charEPt P₀ E₀ θ ^ 2) = -charEPt P₀ E₀ θ := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hnp]
    rwa [hE_sq, hsqrt, ← neg_neg (charEPt P₀ E₀ θ), neg_neg]
  · rw [hhd.deriv, hE_sq]; ring

/-- Along an Eulerian Cauchy solution `(P, E)` on a convex interval `I` containing `0`, the
spatial derivatives `(∂_ρ P, ∂_ρ E)` evaluated along the characteristic `charRho P₀ E₀ · ρ₀`
satisfy `\eqref{char1d}` (`IsGradCharSolOn`). -/
theorem isGradCharSolOn_eulerianDeriv_of_isColdPlasma1DCauchySolOn
    {I : Set ℝ} (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn I P₀ E₀ P E) (ρ₀ : ℝ) :
    IsGradCharSolOn I (fun θ ↦ charP P₀ E₀ θ ρ₀)
      (fun θ ↦ deriv (fun y ↦ P (θ, y)) (charRho P₀ E₀ θ ρ₀))
      (fun θ ↦ deriv (fun y ↦ E (θ, y)) (charRho P₀ E₀ θ ρ₀)) := by
  have hlin_u := isExtLinCharSolOn_iff.mp (isExtLinCharSolOn_charDeriv hP₀ hE₀ ρ₀)
  have hlin : IsExtLinCharSolOn I (fun θ ↦ charP P₀ E₀ θ ρ₀)
      (fun θ ↦ charPBar P₀ E₀ θ ρ₀) (fun θ ↦ charEBar P₀ E₀ θ ρ₀)
      (fun θ ↦ charQ P₀ E₀ θ ρ₀) := isExtLinCharSolOn_iff.mpr fun θ _ ↦ by
    obtain ⟨dP, dE, dQ⟩ := hlin_u θ (mem_univ θ)
    exact ⟨dP.mono (subset_univ I), dE.mono (subset_univ I), dQ.mono (subset_univ I)⟩
  have hgrad := isGradCharSolOn_of_isExtLinCharSolOn hlin fun θ hθ ↦
    charQ_ne_zero_of_isColdPlasma1DCauchySolOn hIc h0 hP₀ hE₀ hsol hθ ρ₀
  rw [isGradCharSolOn_iff] at hgrad ⊢
  intro θ hθ
  have hq_ne : ∀ t ∈ I, charQ P₀ E₀ t ρ₀ ≠ 0 := fun t ht ↦
    charQ_ne_zero_of_isColdPlasma1DCauchySolOn hIc h0 hP₀ hE₀ hsol ht ρ₀
  have hp_eq : ∀ t ∈ I, charPBar P₀ E₀ t ρ₀ / charQ P₀ E₀ t ρ₀ =
      deriv (fun y ↦ P (t, y)) (charRho P₀ E₀ t ρ₀) := fun t ht ↦ by
    rw [charPBar_eq_deriv_mul_charQ hIc h0 hP₀ hE₀ hsol ht ρ₀, mul_div_cancel_right₀ _ (hq_ne t ht)]
  have he_eq : ∀ t ∈ I, charEBar P₀ E₀ t ρ₀ / charQ P₀ E₀ t ρ₀ =
      deriv (fun y ↦ E (t, y)) (charRho P₀ E₀ t ρ₀) := fun t ht ↦ by
    rw [charEBar_eq_deriv_mul_charQ hIc h0 hP₀ hE₀ hsol ht ρ₀, mul_div_cancel_right₀ _ (hq_ne t ht)]
  obtain ⟨dp, de⟩ := hgrad θ hθ
  refine ⟨(dp.congr (fun t ht ↦ (hp_eq t ht).symm) (hp_eq θ hθ).symm).congr_deriv ?_,
    (de.congr (fun t ht ↦ (he_eq t ht).symm) (he_eq θ hθ).symm).congr_deriv ?_⟩
  · rw [hp_eq θ hθ, he_eq θ hθ]
  · rw [hp_eq θ hθ, he_eq θ hθ]

/-- Phase-plane ellipse comparison (`\eqref{K}`): along `\eqref{char1dlin}` with
`eBar = q + e₀ - 1`, `p̄² + q² - 2(1 - e₀)q` decreases in QI/QIII (`(q - (1 - e₀)) p̄ ≥ 0`)
and `K_- p̄² + q² - 2(1 - e₀)q` decreases in QII/QIV (`(q - (1 - e₀)) p̄ ≤ 0`). -/
theorem ellipse_comparison_eqK {a b KMin e₀ : ℝ} (hab : a ≤ b) {P pBar eBar q : ℝ → ℝ}
    (hK : ∀ θ ∈ Icc a b, KMin ≤ plasmaK (P θ) ∧ plasmaK (P θ) ≤ 1)
    (h : IsExtLinCharSolOn (Icc a b) P pBar eBar q)
    (heq : ∀ θ ∈ Icc a b, eBar θ = q θ + e₀ - 1) :
    ((∀ θ ∈ Icc a b, 0 ≤ (q θ - (1 - e₀)) * pBar θ) →
      pBar b ^ 2 + q b ^ 2 - 2 * (1 - e₀) * q b ≤
        pBar a ^ 2 + q a ^ 2 - 2 * (1 - e₀) * q a) ∧
    ((∀ θ ∈ Icc a b, (q θ - (1 - e₀)) * pBar θ ≤ 0) →
      KMin * pBar b ^ 2 + q b ^ 2 - 2 * (1 - e₀) * q b ≤
        KMin * pBar a ^ 2 + q a ^ 2 - 2 * (1 - e₀) * q a) := by
  let u : ℝ → ℝ := fun θ ↦ q θ - (1 - e₀)
  have h' := isExtLinCharSolOn_iff.mp h
  have hu : ∀ θ ∈ Icc a b, HasDerivWithinAt u (plasmaK (P θ) * pBar θ) (Icc a b) θ :=
    fun θ hθ ↦ (h' θ hθ).2.2.sub_const (1 - e₀)
  have hv : ∀ θ ∈ Icc a b, HasDerivWithinAt pBar (-u θ) (Icc a b) θ := fun θ hθ ↦ by
    refine (h' θ hθ).1.congr_deriv ?_
    rw [heq θ hθ]; ring
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  refine ⟨fun hnn ↦ ?_, fun hnp ↦ ?_⟩
  · have hanti := u_sq_add_v_sq_antitoneOn_of_mul_nonneg (fun θ hθ ↦ (hK θ hθ).2) hu hv hnn
    have hle := hanti ha hb hab
    dsimp only [u] at hle
    linarith
  · have hanti := u_sq_add_KMin_mul_v_sq_antitoneOn_of_mul_nonpos (fun θ hθ ↦ (hK θ hθ).1) hu hv hnp
    have hle := hanti ha hb hab
    dsimp only [u] at hle
    linarith

/-! ### Section 3.1: Finite-Time Gradient Blowup for Nonconstant `C(ρ)` -/

private lemma contDiff_plasmaC {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) : ContDiff ℝ 1 (plasmaC P₀ E₀) := by
  have heq : plasmaC P₀ E₀ = fun ρ ↦ 2 * Real.sqrt (1 + P₀ ρ ^ 2) + E₀ ρ ^ 2 := by
    ext ρ; rw [plasmaC_apply]
  rw [heq]
  exact (contDiff_const.mul ((contDiff_const.add (hP₀.pow 2)).sqrt
    fun ρ ↦ by positivity)).add (hE₀.pow 2)

private lemma deriv_plasmaPeriodTrig_pos {C : ℝ} (hC : 2 < C) :
    0 < deriv plasmaPeriodTrig C := by
  rw [(hasDerivAt_plasmaPeriodTrig hC).deriv]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by positivity) ?_ ?_ ?_)
  · refine (Continuous.div (by fun_prop) (Continuous.mul (by fun_prop) (Continuous.sqrt
      (by fun_prop))) fun φ ↦ ?_).continuousOn
    have hrad : 2 ≤ 2 + (C / 2 - 1) * Real.sin φ ^ 2 := by nlinarith [sq_nonneg (Real.sin φ)]
    exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne'
  · intro φ _
    have hrad : 2 ≤ 2 + (C / 2 - 1) * Real.sin φ ^ 2 := by nlinarith [sq_nonneg (Real.sin φ)]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  · refine ⟨Real.pi / 2, right_mem_Icc.mpr (by positivity), ?_⟩
    have : 0 < C / 2 - 1 := by linarith
    rw [Real.sin_pi_div_two]; positivity

private lemma char_nat_period {P₀ E₀ : ℝ → ℝ} {ρ : ℝ} (hC : 2 < plasmaC P₀ E₀ ρ)
    (θ : ℝ) (k : ℕ) :
    charP P₀ E₀ (θ + k * plasmaPeriodTrig (plasmaC P₀ E₀ ρ)) ρ = charP P₀ E₀ θ ρ ∧
      charE P₀ E₀ (θ + k * plasmaPeriodTrig (plasmaC P₀ E₀ ρ)) ρ = charE P₀ E₀ θ ρ ∧
      charRho P₀ E₀ (θ + k * plasmaPeriodTrig (plasmaC P₀ E₀ ρ)) ρ = charRho P₀ E₀ θ ρ := by
  set T := plasmaPeriodTrig (plasmaC P₀ E₀ ρ)
  have hC_eq : 2 * Real.sqrt (1 + charP P₀ E₀ 0 ρ ^ 2) + charE P₀ E₀ 0 ρ ^ 2 =
      plasmaC P₀ E₀ ρ := by
    rw [charP_apply, charE_apply, charPPt_zero, charEPt_zero, ← plasmaC_apply]
  have hC' : 2 < 2 * Real.sqrt (1 + charP P₀ E₀ 0 ρ ^ 2) + charE P₀ E₀ 0 ρ ^ 2 := by
    rwa [hC_eq]
  have hper := char_periodic_of_isCharSolOn (isCharSolOn_char P₀ E₀ ρ) hC'
  rw [hC_eq] at hper
  have hPE : ∀ m : ℕ, charP P₀ E₀ (θ + m * T) ρ = charP P₀ E₀ θ ρ ∧
      charE P₀ E₀ (θ + m * T) ρ = charE P₀ E₀ θ ρ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show θ + ((m + 1 : ℕ) : ℝ) * T = (θ + m * T) + T by push_cast; ring]
      exact ⟨(hper _).1.trans ih.1, (hper _).2.trans ih.2⟩
  have hdiff : ∀ s : ℝ, HasDerivAt (fun t ↦ charRho P₀ E₀ t ρ - charE P₀ E₀ t ρ) 0 s :=
    fun s ↦ by
      simp_rw [charRho_apply, charE_apply]
      exact ((hasDerivAt_charRhoPt (P₀ ρ) (E₀ ρ) ρ s).sub
        (hasDerivAt_charEPt (P₀ ρ) (E₀ ρ) s)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) (θ + k * T) θ
  exact ⟨(hPE k).1, (hPE k).2, by linarith [(hPE k).2]⟩

private lemma exists_relVel_mul_pos {P₀ E₀ : ℝ → ℝ} {ρ₀ : ℝ} (hC : 2 < plasmaC P₀ E₀ ρ₀)
    {c : ℝ} (hc : c ≠ 0) :
    ∃ θ ≥ (0 : ℝ), 0 < relVel (charP P₀ E₀ θ ρ₀) * c := by
  set T₀ := plasmaPeriodTrig (plasmaC P₀ E₀ ρ₀)
  have hT₀_pos : 0 < T₀ := by
    have h2pi := strictMonoOn_plasmaPeriodTrig self_mem_Ici hC.le hC
    rw [plasmaPeriodTrig_two] at h2pi; linarith [Real.pi_pos]
  have hperE : charE P₀ E₀ T₀ ρ₀ = charE P₀ E₀ 0 ρ₀ := by
    simpa [T₀] using (char_nat_period hC 0 1).2.1
  have hint_eq : ∫ s in (0 : ℝ)..T₀, relVel (charP P₀ E₀ s ρ₀) = 0 := by
    have hcont : Continuous (fun s ↦ relVel (charPPt (P₀ ρ₀) (E₀ ρ₀) s)) :=
      contDiff_relVel.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_charPPt (P₀ ρ₀) (E₀ ρ₀) s).continuousAt)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T₀)
      (fun s _ ↦ hasDerivAt_charEPt (P₀ ρ₀) (E₀ ρ₀) s) (hcont.intervalIntegrable _ _)
    simp_rw [← charP_apply, ← charE_apply] at hftc
    rw [hperE, sub_self] at hftc
    exact hftc
  have hzero_of_sign : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      (∀ s ∈ Icc 0 T₀, 0 ≤ σ * relVel (charP P₀ E₀ s ρ₀)) → False := by
    intro σ hσ hnn
    have hcont : ContinuousOn (fun s ↦ σ * relVel (charP P₀ E₀ s ρ₀)) (Icc 0 T₀) := by
      simp_rw [charP_apply]
      exact (continuous_const.mul (contDiff_relVel.continuous.comp
        (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_charPPt (P₀ ρ₀) (E₀ ρ₀) s).continuousAt))).continuousOn
    have hneg : ∀ s ∈ Icc 0 T₀, σ * relVel (charP P₀ E₀ s ρ₀) = 0 := by
      intro s hs; by_contra hne
      have hint_pos := intervalIntegral.integral_pos hT₀_pos hcont
        (fun t ht ↦ hnn t (Ioc_subset_Icc_self ht))
        ⟨s, hs, lt_of_le_of_ne (hnn s hs) (Ne.symm hne)⟩
      rw [intervalIntegral.integral_const_mul, hint_eq, mul_zero] at hint_pos
      exact lt_irrefl 0 hint_pos
    have hP0 : ∀ s ∈ Icc 0 T₀, charP P₀ E₀ s ρ₀ = 0 := fun s hs ↦ by
      have h1 : relVel (charP P₀ E₀ s ρ₀) = 0 := by
        rcases hσ with rfl | rfl <;> linarith [hneg s hs]
      rw [relVel_apply, div_eq_zero_iff] at h1
      exact h1.resolve_right (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmid_mem : T₀ / 2 ∈ Ioo 0 T₀ := ⟨by linarith, by linarith⟩
    have hP_mid : charP P₀ E₀ (T₀ / 2) ρ₀ = 0 := hP0 (T₀ / 2) (Ioo_subset_Icc_self hmid_mem)
    have hder0 : HasDerivAt (fun s ↦ charP P₀ E₀ s ρ₀) 0 (T₀ / 2) :=
      ((hasDerivWithinAt_const (T₀ / 2) (Icc 0 T₀) (0 : ℝ)).congr hP0 hP_mid).hasDerivAt
        (Icc_mem_nhds hmid_mem.1 hmid_mem.2)
    have hderP : HasDerivAt (fun s ↦ charP P₀ E₀ s ρ₀) (-charE P₀ E₀ (T₀ / 2) ρ₀) (T₀ / 2) := by
      simp_rw [charP_apply, charE_apply]
      exact hasDerivAt_charPPt (P₀ ρ₀) (E₀ ρ₀) (T₀ / 2)
    have hE_mid : charE P₀ E₀ (T₀ / 2) ρ₀ = 0 := by linarith [hder0.unique hderP]
    have hfi := firstIntegral_char P₀ E₀ (T₀ / 2) ρ₀
    rw [hP_mid, hE_mid] at hfi
    norm_num at hfi
    rw [← plasmaC_apply] at hfi
    linarith
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hns : ¬ ∀ s ∈ Icc 0 T₀, 0 ≤ 1 * relVel (charP P₀ E₀ s ρ₀) :=
      fun h ↦ hzero_of_sign 1 (Or.inl rfl) h
    push Not at hns; obtain ⟨θ, hθ, hlt⟩ := hns
    exact ⟨θ, hθ.1, mul_pos_of_neg_of_neg (by linarith) hc_neg⟩
  · have hns : ¬ ∀ s ∈ Icc 0 T₀, 0 ≤ -1 * relVel (charP P₀ E₀ s ρ₀) :=
      fun h ↦ hzero_of_sign (-1) (Or.inr rfl) h
    push Not at hns; obtain ⟨θ, hθ, hlt⟩ := hns
    exact ⟨θ, hθ.1, mul_pos (by linarith) hc_pos⟩

/-- Section 3.1 (L265): any `C¹` initial data `(P₀, E₀)` with nonconstant characteristic energy
invariant `plasmaC P₀ E₀` exhibits finite-time gradient blowup (`charQ < 0`). -/
theorem exists_charQ_neg_of_nonconstant_plasmaC {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (hnc : ∃ ρ₁ ρ₂ : ℝ, plasmaC P₀ E₀ ρ₁ ≠ plasmaC P₀ E₀ ρ₂) :
    ∃ θ ≥ (0 : ℝ), ∃ ρ₀ : ℝ, charQ P₀ E₀ θ ρ₀ < 0 := by
  have hC_cd := contDiff_plasmaC hP₀ hE₀
  have hC_diff : Differentiable ℝ (plasmaC P₀ E₀) := hC_cd.differentiable one_ne_zero
  have hex_deriv : ∃ ρ₀ : ℝ, deriv (plasmaC P₀ E₀) ρ₀ ≠ 0 := by
    by_contra! hall; obtain ⟨ρ₁, ρ₂, hne⟩ := hnc
    exact hne (is_const_of_deriv_eq_zero hC_diff hall ρ₁ ρ₂)
  obtain ⟨ρ₀, hC'_ne⟩ := hex_deriv
  have hC₀ : 2 < plasmaC P₀ E₀ ρ₀ := lt_of_le_of_ne (two_le_plasmaC P₀ E₀ ρ₀) fun h2 ↦
    hC'_ne (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun ρ ↦ h2.symm ▸ two_le_plasmaC _ _ ρ))
  set C₀ := plasmaC P₀ E₀ ρ₀
  set T₀ := plasmaPeriodTrig C₀
  let T : ℝ → ℝ := fun ρ ↦ plasmaPeriodTrig (plasmaC P₀ E₀ ρ)
  let T'₀ : ℝ := deriv plasmaPeriodTrig C₀ * deriv (plasmaC P₀ E₀) ρ₀
  have hT'₀_ne : T'₀ ≠ 0 := mul_ne_zero (deriv_plasmaPeriodTrig_pos hC₀).ne' hC'_ne
  have hTp : HasDerivAt plasmaPeriodTrig (deriv plasmaPeriodTrig C₀) C₀ :=
    (hasDerivAt_plasmaPeriodTrig hC₀).congr_deriv (hasDerivAt_plasmaPeriodTrig hC₀).deriv.symm
  have hT_deriv : HasDerivAt T T'₀ ρ₀ := hTp.comp ρ₀ (hC_diff ρ₀).hasDerivAt
  have hT₀_pos : 0 < T₀ := by
    have h := strictMonoOn_plasmaPeriodTrig self_mem_Ici hC₀.le hC₀
    rw [plasmaPeriodTrig_two] at h; linarith [Real.pi_pos]
  obtain ⟨θ, hθ_nonneg, hprod_pos⟩ := exists_relVel_mul_pos hC₀ hT'₀_ne
  have hQ_eq : ∀ k : ℕ, charQ P₀ E₀ (θ + k * T₀) ρ₀ =
      charQ P₀ E₀ θ ρ₀ - k * (relVel (charP P₀ E₀ θ ρ₀) * T'₀) := by
    intro k
    have hev : (fun ρ ↦ charRho P₀ E₀ (θ + k * T ρ) ρ) =ᶠ[𝓝 ρ₀]
        fun ρ ↦ charRho P₀ E₀ θ ρ := by
      filter_upwards [(hC_diff.continuous.continuousAt.tendsto).eventually (Ioi_mem_nhds hC₀)]
        with ρ hρ
      exact (char_nat_period hρ θ k).2.2
    let Φ : ℝ × ℝ → ℝ := fun p ↦ charRho P₀ E₀ p.1 p.2
    have hΦ_diff : DifferentiableAt ℝ Φ (θ + k * T₀, ρ₀) :=
      (contDiff_charRho hP₀ hE₀).differentiable one_ne_zero _
    have hΦ1 : fderiv ℝ Φ (θ + k * T₀, ρ₀) (1, 0) = relVel (charP P₀ E₀ θ ρ₀) := by
      have hcomp := hΦ_diff.hasFDerivAt.comp_hasDerivAt (θ + k * T₀)
        ((hasDerivAt_id (θ + k * T₀)).prodMk (hasDerivAt_const (θ + k * T₀) ρ₀))
      have heq_rho : (fun t ↦ Φ (t, ρ₀)) = charRhoPt (P₀ ρ₀) (E₀ ρ₀) ρ₀ :=
        funext fun t ↦ charRho_apply ..
      have hrho := hasDerivAt_charRhoPt (P₀ ρ₀) (E₀ ρ₀) ρ₀ (θ + k * T₀)
      rw [← heq_rho] at hrho
      rw [← charP_apply, (char_nat_period hC₀ θ k).1] at hrho
      exact hcomp.unique hrho
    have hΦ2 : fderiv ℝ Φ (θ + k * T₀, ρ₀) (0, 1) = charQ P₀ E₀ (θ + k * T₀) ρ₀ := by
      have hline : HasDerivAt (fun r : ℝ ↦ (θ + k * T₀, r)) (0, 1) ρ₀ :=
        (hasDerivAt_const ρ₀ (θ + k * T₀)).prodMk (hasDerivAt_id ρ₀)
      have hc := (hΦ_diff.hasFDerivAt.comp_hasDerivAt ρ₀ hline).deriv
      have hfn : (Φ ∘ fun r : ℝ ↦ (θ + k * T₀, r)) =
          fun r ↦ charRho P₀ E₀ (θ + k * T₀) r := rfl
      rw [hfn] at hc
      rw [charQ_apply, ← hc]
    have hT₀_eq : T ρ₀ = T₀ := rfl
    have hfd : HasFDerivAt Φ (fderiv ℝ Φ (θ + k * T₀, ρ₀))
        ((fun r : ℝ ↦ (θ + k * T r, r)) ρ₀) := by
      change HasFDerivAt Φ (fderiv ℝ Φ (θ + k * T₀, ρ₀)) (θ + k * T ρ₀, ρ₀)
      rw [hT₀_eq]; exact hΦ_diff.hasFDerivAt
    have hg_d : HasDerivAt (fun r : ℝ ↦ (θ + k * T r, r)) (k * T'₀, 1) ρ₀ :=
      ((hT_deriv.const_mul (k : ℝ)).const_add θ).prodMk (hasDerivAt_id ρ₀)
    have hLHS := hfd.comp_hasDerivAt (f := fun r : ℝ ↦ (θ + k * T r, r)) ρ₀ hg_d
    have hv_dec : (k * T'₀, (1 : ℝ)) = (k * T'₀) • ((1 : ℝ), 0) + (0, 1) := by ext <;> simp
    have hLHS_val : fderiv ℝ Φ (θ + k * T₀, ρ₀) (k * T'₀, 1) =
        k * (relVel (charP P₀ E₀ θ ρ₀) * T'₀) + charQ P₀ E₀ (θ + k * T₀) ρ₀ := by
      rw [hv_dec, map_add, map_smul, smul_eq_mul, hΦ1, hΦ2]; ring
    have hRHS' : HasDerivAt (fun ρ ↦ charRho P₀ E₀ θ ρ) (charQ P₀ E₀ θ ρ₀) ρ₀ := by
      have hline : HasDerivAt (fun r : ℝ ↦ (θ, r)) (0, 1) ρ₀ :=
        (hasDerivAt_const ρ₀ θ).prodMk (hasDerivAt_id ρ₀)
      have hfd0 : HasFDerivAt (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2)
          (fderiv ℝ (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) (θ, ρ₀))
          ((fun r : ℝ ↦ (θ, r)) ρ₀) :=
        ((contDiff_charRho hP₀ hE₀).differentiable one_ne_zero (θ, ρ₀)).hasFDerivAt
      have hd := hfd0.comp_hasDerivAt ρ₀ hline
      have hcomp := hd.deriv
      have hfn : ((fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) ∘ fun r : ℝ ↦ (θ, r)) =
          fun r ↦ charRho P₀ E₀ θ r := rfl
      rw [hfn, ← charQ_apply] at hcomp
      exact hd.congr_deriv hcomp.symm
    have huniq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS'
    linarith [hLHS_val]
  obtain ⟨k, hk⟩ := exists_nat_gt (charQ P₀ E₀ θ ρ₀ / (relVel (charP P₀ E₀ θ ρ₀) * T'₀))
  refine ⟨θ + k * T₀, by positivity, ρ₀, ?_⟩
  rw [hQ_eq k]; linarith [(div_lt_iff₀ hprod_pos).mp hk]

/-- Corollary of `exists_charQ_neg_of_nonconstant_plasmaC`: no global `C¹` Cauchy solution exists
when `plasmaC P₀ E₀` is nonconstant. -/
theorem not_exists_isColdPlasma1DCauchySolOn_of_nonconstant_plasmaC {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (hnc : ∃ ρ₁ ρ₂ : ℝ, plasmaC P₀ E₀ ρ₁ ≠ plasmaC P₀ E₀ ρ₂) :
    ∃ T ≥ (0 : ℝ), ¬ ∃ P E : ℝ × ℝ → ℝ,
      IsColdPlasma1DCauchySolOn (Icc 0 T) P₀ E₀ P E := by
  obtain ⟨T, hT, ρ₀, hq⟩ := exists_charQ_neg_of_nonconstant_plasmaC hP₀ hE₀ hnc
  refine ⟨T, hT, fun ⟨P, E, hsol⟩ ↦ ?_⟩
  linarith [charQ_pos_of_isColdPlasma1DCauchySolOn_Icc hT hP₀ hE₀ hsol (right_mem_Icc.mpr hT) ρ₀]

/-- **Theorem 1 with Nonconstant Energy Invariant (Smooth Existence and Eventual Blowup)**:
for `n ≥ 1`, `C¹` initial data `(P₀, E₀)` with nonconstant `plasmaC P₀ E₀` and
`0 < inf_ρ sufficientConditionExpr n P₀ E₀ ρ` admit a `C¹` Cauchy solution `(P, E)` with
positive electron density `1 - ∂_ρ E > 0` on `[0, tStar]` (`tStar > n π`), followed by finite-time
smooth-solution breakdown at some later time `T_br > tStar`. -/
theorem theorem1_smooth_existence_and_blowup {n : ℕ} (hn : 1 ≤ n) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (hnonconst : ∃ ρ₁ ρ₂ : ℝ, plasmaC P₀ E₀ ρ₁ ≠ plasmaC P₀ E₀ ρ₂)
    (hcond : 0 < sInf (Set.range (sufficientConditionExpr n P₀ E₀))) :
    ∃ tStar > (n : ℝ) * Real.pi, ∃ P E : ℝ × ℝ → ℝ,
      IsColdPlasma1DCauchySolOn (Icc 0 tStar) P₀ E₀ P E ∧
      (∀ θ ∈ Icc 0 tStar, ∀ ρ : ℝ, 0 < 1 - deriv (fun y ↦ E (θ, y)) ρ) ∧
      ∃ T_br > tStar, ¬ ∃ P' E' : ℝ × ℝ → ℝ,
        IsColdPlasma1DCauchySolOn (Icc 0 T_br) P₀ E₀ P' E' := by
  obtain ⟨tStar, htStar, P, E, hsol, hN_pos⟩ := theorem1_smooth_existence hn hP₀ hE₀ hcond
  obtain ⟨T_br, hT_nn, hno⟩ := not_exists_isColdPlasma1DCauchySolOn_of_nonconstant_plasmaC
    hP₀ hE₀ hnonconst
  have hlt : tStar < T_br := by
    by_contra! hle
    exact hno ⟨P, E, isColdPlasma1DCauchySolOn_mono (Icc_subset_Icc_right hle) hsol⟩
  exact ⟨tStar, htStar, P, E, hsol, hN_pos, T_br, hlt, hno⟩

/-! ### Section 3.2 Comments 1 & 4 and Section 3.3 Asymptotic Links -/

/-- Section 3.2 Comment 1 (`K_- → 1⁻`): for any fixed `n : ℕ` and derivatives `(p₀, e₀)`
satisfying the non-relativistic criterion `p₀² + 2 e₀ - 1 < 0`, the sufficient condition expression
remains positive whenever `K_-` is sufficiently close to `1`. -/
theorem comment1_sufficientCondition_pos_near_KMin_one (n : ℕ) {p₀ e₀ : ℝ}
    (hnonrel : p₀ ^ 2 + 2 * e₀ - 1 < 0) :
    ∃ K₀ ∈ Ioo (0 : ℝ) 1, ∀ KMin ∈ Icc K₀ 1,
      0 < KMin ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / KMin - p₀ ^ 2 := by
  let f : ℝ → ℝ := fun K ↦ K ^ (n - 1) * (1 - e₀) ^ 2 - e₀ ^ 2 / K - p₀ ^ 2
  have hf_cont : ContinuousAt f 1 :=
    (((continuousAt_id.pow (n - 1)).mul continuousAt_const).sub
      (continuousAt_const.div continuousAt_id one_ne_zero)).sub continuousAt_const
  have hf1 : 0 < f 1 := by
    dsimp [f]; rw [one_pow, one_mul, div_one]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont (f 1 / 2) (by linarith)
  let K₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hK₀_mem : K₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩
  refine ⟨K₀, hK₀_mem, fun KMin hK ↦ ?_⟩
  have hdist : dist KMin 1 < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hK.2), neg_sub]
    have : K₀ ≤ KMin := hK.1
    have : 1 - δ / 2 ≤ K₀ := le_max_right _ _
    linarith
  have hval := hδ hdist
  rw [Real.dist_eq, abs_lt] at hval
  linarith

/-- Section 3.2 Comment 4: for any `(P₀, E₀)` and `ρ : ℝ`, `sufficientConditionExpr n P₀ E₀ ρ` is
antitone in `n : ℕ`, so `n = 1` gives the sharpest (largest) sufficient-condition value. -/
theorem sufficientConditionExpr_antitone_nat {P₀ E₀ : ℝ → ℝ} {ρ : ℝ} {m n : ℕ}
    (hmn : m ≤ n) :
    sufficientConditionExpr n P₀ E₀ ρ ≤ sufficientConditionExpr m P₀ E₀ ρ := by
  rw [sufficientConditionExpr_apply, sufficientConditionExpr_apply]
  have hpow : plasmaKMin P₀ E₀ ρ ^ (n - 1) ≤ plasmaKMin P₀ E₀ ρ ^ (m - 1) :=
    pow_le_pow_of_le_one (plasmaKMin_pos P₀ E₀ ρ).le (plasmaKMin_le_one P₀ E₀ ρ) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg (1 - deriv E₀ ρ))
  linarith

/-- Section 3.3 boundary root link (L469): for `n ≥ 1`, when `deriv P₀ ρ = 0`, vanishing of
`sufficientConditionExpr n P₀ E₀ ρ` is equivalent to `K_-^n (1 - e₀)² - e₀² = 0`. -/
theorem sufficientConditionExpr_eq_zero_iff_pulseRoot {n : ℕ} (hn : 1 ≤ n) {P₀ E₀ : ℝ → ℝ}
    {ρ : ℝ} (hp₀ : deriv P₀ ρ = 0) :
    sufficientConditionExpr n P₀ E₀ ρ = 0 ↔
      plasmaKMin P₀ E₀ ρ ^ n * (1 - deriv E₀ ρ) ^ 2 - (deriv E₀ ρ) ^ 2 = 0 := by
  set K := plasmaKMin P₀ E₀ ρ
  have hK_pos : 0 < K := plasmaKMin_pos P₀ E₀ ρ
  rw [sufficientConditionExpr_apply, hp₀, zero_pow two_ne_zero, sub_zero]
  change K ^ (n - 1) * (1 - deriv E₀ ρ) ^ 2 - (deriv E₀ ρ) ^ 2 / K = 0 ↔
    K ^ n * (1 - deriv E₀ ρ) ^ 2 - (deriv E₀ ρ) ^ 2 = 0
  have hmul : K * (K ^ (n - 1) * (1 - deriv E₀ ρ) ^ 2 - (deriv E₀ ρ) ^ 2 / K) =
      K ^ n * (1 - deriv E₀ ρ) ^ 2 - (deriv E₀ ρ) ^ 2 := by
    rw [mul_sub, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn,
      mul_div_cancel₀ _ hK_pos.ne']
  rw [← hmul, mul_eq_zero]
  exact (or_iff_right hK_pos.ne').symm

/-- Section 3.3 break-time order estimate (`\eqref{prop}`): writing `N₀ := 1 - deriv E₀ ρ`
(`\eqref{3gl4}`) along `\eqref{cd1p}` (`P₀ = 0`, `E₀ = gaussianE0 aStar ρStar`), `n π` satisfies the
two-sided estimate of order `(E₀(ρ)² (1 - N₀))⁻¹`. -/
theorem gaussian_pulse_npi_N₀_bound {aStar ρStar ρ : ℝ} {n : ℕ}
    (hE₀_ne : gaussianE0 aStar ρStar ρ ≠ 0)
    (hN₀_gt : (1 / 2 : ℝ) < 1 - deriv (gaussianE0 aStar ρStar) ρ)
    (hN₀_lt : 1 - deriv (gaussianE0 aStar ρStar) ρ < 1)
    (hroot : plasmaKMin (fun _ ↦ 0) (gaussianE0 aStar ρStar) ρ ^ n *
        (1 - deriv (gaussianE0 aStar ρStar) ρ) ^ 2 -
        (deriv (gaussianE0 aStar ρStar) ρ) ^ 2 = 0) :
    let E₀ := gaussianE0 aStar ρStar ρ
    let N₀ := 1 - deriv (gaussianE0 aStar ρStar) ρ
    (4 / 3 : ℝ) * Real.pi * (2 * N₀ - 1) / (E₀ ^ 2 * N₀) ≤ (n : ℝ) * Real.pi ∧
      (n : ℝ) * Real.pi ≤
        (4 / 3 : ℝ) * Real.pi * (2 * N₀ - 1) * (1 + E₀ ^ 2 / 2) / (E₀ ^ 2 * (1 - N₀)) := by
  dsimp only
  set e₀ := deriv (gaussianE0 aStar ρStar) ρ
  set E₀ := gaussianE0 aStar ρStar ρ
  set N₀ := 1 - e₀
  have he₀_pos : 0 < e₀ := by dsimp [e₀]; linarith
  have he₀_lt : e₀ < 1 / 2 := by dsimp [e₀]; linarith
  have hr := (gaussianE0_pulse_root_iff ⟨he₀_pos, he₀_lt.trans (by norm_num)⟩).mp hroot
  obtain ⟨_, hlb, hub, _, _⟩ :=
    gaussian_pulse_n_estimate he₀_pos he₀_lt (sq_pos_of_ne_zero hE₀_ne) hr
  have h12 : 1 - 2 * e₀ = 2 * N₀ - 1 := by dsimp [N₀]; ring
  have h1e : 1 - e₀ = N₀ := rfl
  have he_N : e₀ = 1 - N₀ := by dsimp [N₀]; ring
  have hlb' := mul_le_mul_of_nonneg_right hlb Real.pi_pos.le
  have hub' := mul_le_mul_of_nonneg_right hub Real.pi_pos.le
  rw [h12, h1e] at hlb'
  rw [h12, he_N] at hub'
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hlb'; ring
  · refine le_trans hub' (le_of_eq ?_); ring

/-! ### Section 4.1: Qualitative Blow-up Properties (`\eqref{cd1all}`) -/

theorem oddGaussianProfile_neg (α ρStar ρ : ℝ) :
    oddGaussianProfile α ρStar (-ρ) = -oddGaussianProfile α ρStar ρ := by
  simp only [oddGaussianProfile_apply, neg_sq]; ring

theorem char_odd_symmetry {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ∀ ρ : ℝ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ : ℝ, E₀ (-ρ) = -E₀ ρ) (θ ρ : ℝ) :
    charP P₀ E₀ θ (-ρ) = -charP P₀ E₀ θ ρ ∧
      charE P₀ E₀ θ (-ρ) = -charE P₀ E₀ θ ρ ∧
      charRho P₀ E₀ θ (-ρ) = -charRho P₀ E₀ θ ρ := by
  have hrel : ∀ x : ℝ, relVel (-x) = -relVel x := fun x ↦ by
    simp only [relVel_apply, neg_sq, neg_div]
  have hsol : IsCharSolOn univ (fun s ↦ -charP P₀ E₀ s ρ) (fun s ↦ -charE P₀ E₀ s ρ)
      (fun s ↦ -charRho P₀ E₀ s ρ) := by
    rw [isCharSolOn_iff]
    simp_rw [charP_apply, charE_apply, charRho_apply]
    intro s _
    refine ⟨(((hasDerivAt_charPPt (P₀ ρ) (E₀ ρ) s).fun_neg).congr_deriv
        (by ring)).hasDerivWithinAt,
      (((hasDerivAt_charEPt (P₀ ρ) (E₀ ρ) s).fun_neg).congr_deriv
        (by rw [hrel])).hasDerivWithinAt,
      (((hasDerivAt_charRhoPt (P₀ ρ) (E₀ ρ) ρ s).fun_neg).congr_deriv
        (by rw [hrel])).hasDerivWithinAt⟩
  have heq := eq_charPt_of_isCharSolOn convex_univ (mem_univ (0 : ℝ)) hsol
    (P₀ := P₀ (-ρ)) (E₀ := E₀ (-ρ)) (ρ₀ := -ρ)
    (by simp [hP₀]) (by simp [hE₀]) (by simp) (mem_univ θ)
  rw [← charP_apply, ← charE_apply, ← charRho_apply] at heq
  exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

theorem sol_odd_symmetry {T : ℝ} (hT : 0 ≤ T) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ∀ ρ : ℝ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ : ℝ, E₀ (-ρ) = -E₀ ρ)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn (Icc 0 T) P₀ E₀ P E)
    {θ : ℝ} (hθ : θ ∈ Icc 0 T) (ρ : ℝ) :
    P (θ, -ρ) = -P (θ, ρ) ∧ E (θ, -ρ) = -E (θ, ρ) := by
  have hsol' := hsol
  rw [isColdPlasma1DCauchySolOn_iff, isColdPlasma1DSolOn_iff] at hsol'
  obtain ⟨⟨hP_cd, hE_cd, _⟩, hinit⟩ := hsol'
  have hmap : MapsTo (fun r : ℝ ↦ ((0 : ℝ), r)) univ (Icc 0 T ×ˢ univ) :=
    fun r _ ↦ ⟨left_mem_Icc.mpr hT, mem_univ r⟩
  have hP₀_cd : ContDiff ℝ 1 P₀ := contDiffOn_univ.mp <|
    (hP_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap).congr
      fun r _ ↦ (hinit r).1.symm
  have hE₀_cd : ContDiff ℝ 1 E₀ := contDiffOn_univ.mp <|
    (hE_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap).congr
      fun r _ ↦ (hinit r).2.symm
  have hrho_cont : Continuous (fun r : ℝ ↦ charRho P₀ E₀ θ r) :=
    (contDiff_charRho hP₀_cd hE₀_cd).continuous.comp (continuous_const.prodMk continuous_id)
  have ha : charRho P₀ E₀ θ (ρ - |θ| - 1) ≤ ρ := by
    have := (abs_le.mp (abs_charRho_sub_le P₀ E₀ θ (ρ - |θ| - 1))).2; linarith
  have hb : ρ ≤ charRho P₀ E₀ θ (ρ + |θ| + 1) := by
    have := (abs_le.mp (abs_charRho_sub_le P₀ E₀ θ (ρ + |θ| + 1))).1; linarith
  obtain ⟨ρ₀, _, hρ₀⟩ := intermediate_value_Icc
    (by linarith [abs_nonneg θ] : ρ - |θ| - 1 ≤ ρ + |θ| + 1) hrho_cont.continuousOn ⟨ha, hb⟩
  have hρ₀_eq : charRho P₀ E₀ θ ρ₀ = ρ := hρ₀
  have hodd := char_odd_symmetry hP₀ hE₀ θ ρ₀
  have htr_pos := eulerian_tracking_of_isColdPlasma1DCauchySolOn (convex_Icc 0 T)
    (left_mem_Icc.mpr hT) hsol hθ ρ₀
  have htr_neg := eulerian_tracking_of_isColdPlasma1DCauchySolOn (convex_Icc 0 T)
    (left_mem_Icc.mpr hT) hsol hθ (-ρ₀)
  have hρ₀_neg : charRho P₀ E₀ θ (-ρ₀) = -ρ := by rw [hodd.2.2, hρ₀_eq]
  rw [hρ₀_eq] at htr_pos; rw [hρ₀_neg] at htr_neg
  exact ⟨htr_neg.1.trans (hodd.1.trans (congrArg Neg.neg htr_pos.1.symm)),
    htr_neg.2.trans (hodd.2.1.trans (congrArg Neg.neg htr_pos.2.symm))⟩

theorem hasDerivAt_neg_log_abs_one_sub_e {S : Set ℝ} {P p e : ℝ → ℝ}
    (hsol : IsGradCharSolOn S P p e) {θ : ℝ} (hθ : θ ∈ S) (he : 1 - e θ ≠ 0) :
    HasDerivWithinAt (fun t ↦ -Real.log |1 - e t|) (plasmaK (P θ) * p θ) S θ := by
  have heq : (fun t ↦ -Real.log |1 - e t|) = fun t ↦ -(1 / 2 : ℝ) * Real.log ((1 - e t) ^ 2) := by
    ext t; rw [← sq_abs (1 - e t), Real.log_pow]; push_cast; ring
  rw [heq]
  have h1e : HasDerivWithinAt (fun t ↦ 1 - e t) (-((1 - e θ) * plasmaK (P θ) * p θ)) S θ :=
    ((hasDerivWithinAt_const θ S (1 : ℝ)).sub (isGradCharSolOn_iff.mp hsol θ hθ).2).congr_deriv
      (by ring)
  have hlog := ((h1e.pow 2).log (pow_ne_zero 2 he)).const_mul (-(1 / 2 : ℝ))
  refine hlog.congr_deriv ?_; dsimp only [Pi.pow_apply]; field_simp [he]; ring

theorem neg_log_abs_one_sub_e_integral {S : Set ℝ} {P p e : ℝ → ℝ}
    (hsol : IsGradCharSolOn S P p e) {θ₁ θ₂ : ℝ} (hsub : uIcc θ₁ θ₂ ⊆ S)
    (hP_cont : ContinuousOn P (uIcc θ₁ θ₂)) (he : ∀ t ∈ uIcc θ₁ θ₂, 1 - e t ≠ 0) :
    -Real.log |1 - e θ₂| + Real.log |1 - e θ₁| = ∫ t in θ₁..θ₂, plasmaK (P t) * p t := by
  have hp_cont : ContinuousOn p (uIcc θ₁ θ₂) := fun t ht ↦
    ((isGradCharSolOn_iff.mp hsol t (hsub ht)).1.continuousWithinAt).mono hsub
  have hK_cont : Continuous plasmaK := by
    have heq : plasmaK = fun x ↦ ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))⁻¹ := by
      ext x; rw [plasmaK_apply]
    rw [heq]
    exact ((continuous_const.add (continuous_id.pow 2)).mul
      (continuous_const.add (continuous_id.pow 2)).sqrt).inv₀
      fun x ↦ mul_ne_zero (by dsimp; positivity) (Real.sqrt_pos.mpr (by dsimp; positivity)).ne'
  have hint : IntervalIntegrable (fun t ↦ plasmaK (P t) * p t) volume θ₁ θ₂ :=
    ((hK_cont.comp_continuousOn hP_cont).mul hp_cont).intervalIntegrable
  have hf_cont : ContinuousOn (fun t ↦ -Real.log |1 - e t|) (uIcc θ₁ θ₂) := fun t ht ↦
    ((hasDerivAt_neg_log_abs_one_sub_e hsol (hsub ht) (he t ht)).continuousWithinAt).mono hsub
  have hf_der : ∀ t ∈ Ioo (min θ₁ θ₂) (max θ₁ θ₂),
      HasDerivWithinAt (fun s ↦ -Real.log |1 - e s|) (plasmaK (P t) * p t) (Ioi t) t := by
    intro t ht; have ht_u : t ∈ uIcc θ₁ θ₂ := Ioo_subset_Icc_self ht
    exact ((hasDerivAt_neg_log_abs_one_sub_e hsol (hsub ht_u) (he t ht_u)).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
        (Ioo_subset_Icc_self.trans hsub))).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont hf_der hint
  linarith

/-- Section 4.1 (L693): when `e(θ) → -∞` as `θ → θStar⁻`, the characteristic integral
`∫ t in θ₁..θ₂, K(P(t)) p(t)` diverges to `-∞` as `θ₂ → θStar⁻`. -/
theorem tendsto_integral_K_mul_p_atBot_of_tendsto_e_atBot {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {θStar ρ₀ : ℝ} (hθStar : 0 < θStar)
    (hq_pos : ∀ θ ∈ Ico 0 θStar, 0 < charQ P₀ E₀ θ ρ₀)
    (he : Tendsto (fun θ ↦ charEBar P₀ E₀ θ ρ₀ / charQ P₀ E₀ θ ρ₀) (𝓝[<] θStar) atBot) :
    ∃ θ₁ ∈ Ico 0 θStar,
      Tendsto (fun θ₂ ↦ ∫ t in θ₁..θ₂,
        plasmaK (charP P₀ E₀ t ρ₀) * (charPBar P₀ E₀ t ρ₀ / charQ P₀ E₀ t ρ₀))
        (𝓝[<] θStar) atBot := by
  let P : ℝ → ℝ := fun θ ↦ charP P₀ E₀ θ ρ₀
  let p : ℝ → ℝ := fun θ ↦ charPBar P₀ E₀ θ ρ₀ / charQ P₀ E₀ θ ρ₀
  let e : ℝ → ℝ := fun θ ↦ charEBar P₀ E₀ θ ρ₀ / charQ P₀ E₀ θ ρ₀
  have hlin_u := isExtLinCharSolOn_iff.mp (isExtLinCharSolOn_charDeriv hP₀ hE₀ ρ₀)
  have hlin : IsExtLinCharSolOn (Ico 0 θStar) P (fun θ ↦ charPBar P₀ E₀ θ ρ₀)
      (fun θ ↦ charEBar P₀ E₀ θ ρ₀) (fun θ ↦ charQ P₀ E₀ θ ρ₀) :=
    isExtLinCharSolOn_iff.mpr fun θ _ ↦ by
      obtain ⟨dP, dE, dQ⟩ := hlin_u θ (mem_univ θ)
      exact ⟨dP.mono (subset_univ _), dE.mono (subset_univ _), dQ.mono (subset_univ _)⟩
  have hgrad := isGradCharSolOn_of_isExtLinCharSolOn hlin fun θ hθ ↦ (hq_pos θ hθ).ne'
  have he_lt0 : ∀ᶠ θ in 𝓝[<] θStar, e θ < 0 := he (Iio_mem_atBot 0)
  obtain ⟨θ₁, hθ₁_lt, hθ₁_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (he_lt0.and (Ioo_mem_nhdsLT hθStar))
  have hθ₁_lt' : θ₁ < θStar := hθ₁_lt
  set θ₀ := (θ₁ + θStar) / 2
  have hθ₀_Ioo : θ₀ ∈ Ioo θ₁ θStar := ⟨by dsimp only [θ₀]; linarith, by dsimp only [θ₀]; linarith⟩
  have hθ₀_mem : θ₀ ∈ Ico 0 θStar :=
    ⟨le_trans (hθ₁_sub hθ₀_Ioo).2.1.le (by linarith), hθ₀_Ioo.2⟩
  have hP_cont : Continuous P :=
    (contDiff_charP hP₀ hE₀).continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨θ₀, hθ₀_mem, ?_⟩
  have hlog_neg : Tendsto (fun θ₂ ↦ -Real.log |1 - e θ₂| + Real.log |1 - e θ₀|)
      (𝓝[<] θStar) atBot := by
    have h1 : Tendsto (fun θ₂ ↦ |1 - e θ₂|) (𝓝[<] θStar) atTop :=
      tendsto_abs_atTop_atTop.comp
        ((tendsto_atTop_add_const_left (𝓝[<] θStar) (1 : ℝ)
          (tendsto_neg_atBot_atTop.comp he)).congr fun θ₂ ↦ (sub_eq_add_neg 1 (e θ₂)).symm)
    exact tendsto_atBot_add_const_right _ (Real.log |1 - e θ₀|)
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp h1))
  refine hlog_neg.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hθ₀_Ioo.2] with θ₂ hθ₂
  have hsub : uIcc θ₀ θ₂ ⊆ Ico 0 θStar := by
    rw [uIcc_of_le hθ₂.1.le]
    exact fun t ht ↦ ⟨hθ₀_mem.1.trans ht.1, ht.2.trans_lt hθ₂.2⟩
  have he_ne : ∀ t ∈ uIcc θ₀ θ₂, 1 - e t ≠ 0 := fun t ht ↦ by
    rw [uIcc_of_le hθ₂.1.le] at ht
    have ht_Ioo : t ∈ Ioo θ₁ θStar := ⟨hθ₀_Ioo.1.trans_le ht.1, ht.2.trans_lt hθ₂.2⟩
    have het : e t < 0 := (hθ₁_sub ht_Ioo).1
    linarith
  exact neg_log_abs_one_sub_e_integral hgrad hsub (hP_cont.continuousOn.mono (subset_univ _)) he_ne

theorem tendsto_p_atBot_of_tendsto_e_atBot {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {θStar ρ₀ : ℝ} (hθStar : 0 < θStar)
    (hq_pos : ∀ θ ∈ Ico 0 θStar, 0 < charQ P₀ E₀ θ ρ₀)
    (hq_zero : charQ P₀ E₀ θStar ρ₀ = 0)
    (he : Tendsto (fun θ ↦ charEBar P₀ E₀ θ ρ₀ / charQ P₀ E₀ θ ρ₀) (𝓝[<] θStar) atBot) :
    Tendsto (fun θ ↦ charPBar P₀ E₀ θ ρ₀ / charQ P₀ E₀ θ ρ₀) (𝓝[<] θStar) atBot := by
  let pBar : ℝ → ℝ := fun θ ↦ charPBar P₀ E₀ θ ρ₀
  let eBar : ℝ → ℝ := fun θ ↦ charEBar P₀ E₀ θ ρ₀
  let q : ℝ → ℝ := fun θ ↦ charQ P₀ E₀ θ ρ₀
  let K : ℝ → ℝ := fun θ ↦ plasmaK (charP P₀ E₀ θ ρ₀)
  have hlin := isExtLinCharSolOn_iff.mp (isExtLinCharSolOn_charDeriv hP₀ hE₀ ρ₀)
  have hp_d : ∀ θ, HasDerivAt pBar (-eBar θ) θ := fun θ ↦
    hasDerivWithinAt_univ.mp (hlin θ (mem_univ θ)).1
  have he_d : ∀ θ, HasDerivAt eBar (K θ * pBar θ) θ := fun θ ↦
    hasDerivWithinAt_univ.mp (hlin θ (mem_univ θ)).2.1
  have hq_d : ∀ θ, HasDerivAt q (K θ * pBar θ) θ := fun θ ↦
    hasDerivWithinAt_univ.mp (hlin θ (mem_univ θ)).2.2
  have hp_cont : Continuous pBar := continuous_iff_continuousAt.mpr fun s ↦ (hp_d s).continuousAt
  have he_cont : Continuous eBar := continuous_iff_continuousAt.mpr fun s ↦ (he_d s).continuousAt
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun s ↦ (hq_d s).continuousAt
  have hIoo_mem : Ioo 0 θStar ∈ 𝓝[<] θStar := Ioo_mem_nhdsLT hθStar
  have hq_ev_pos : ∀ᶠ θ in 𝓝[<] θStar, 0 < q θ :=
    Filter.mem_of_superset hIoo_mem fun θ hθ ↦ hq_pos θ (Ioo_subset_Ico_self hθ)
  have hq_star : q θStar = 0 := hq_zero
  have hq_tendsto : Tendsto q (𝓝[<] θStar) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by rw [← hq_star]; exact (hq_cont.tendsto θStar).mono_left nhdsWithin_le_nhds, hq_ev_pos⟩
  have he_star_le : eBar θStar ≤ 0 := by
    have he_ev : ∀ᶠ θ in 𝓝[<] θStar, eBar θ ≤ 0 := by
      filter_upwards [he (Iic_mem_atBot 0), hq_ev_pos] with θ hdiv hqθ
      change eBar θ / q θ ≤ 0 at hdiv
      exact (div_nonpos_iff.mp hdiv).elim (fun h ↦ by linarith) fun h ↦ h.1
    exact le_of_tendsto ((he_cont.tendsto θStar).mono_left nhdsWithin_le_nhds) he_ev
  have hnot_both : ¬ (pBar θStar = 0 ∧ eBar θStar = 0) := by
    rintro ⟨hp0, he0⟩
    let u : ℝ → ℝ × ℝ := fun s ↦ (pBar (θStar - s), eBar (θStar - s))
    have hu_cont : ContinuousOn u (Icc 0 θStar) :=
      (hp_cont.comp (continuous_const.sub continuous_id)).prodMk
        (he_cont.comp (continuous_const.sub continuous_id)) |>.continuousOn
    have hu_d : ∀ s ∈ Ico 0 θStar, HasDerivWithinAt u
        (eBar (θStar - s), -(K (θStar - s) * pBar (θStar - s))) (Ici s) s := fun s _ ↦ by
      have hl : HasDerivAt (fun t : ℝ ↦ θStar - t) (-1) s :=
        ((hasDerivAt_id s).const_sub θStar).congr_deriv (by ring)
      exact ((((hp_d (θStar - s)).comp s hl).congr_deriv (by ring)).prodMk
        (((he_d (θStar - s)).comp s hl).congr_deriv (by ring))).hasDerivWithinAt
    have hu_bd : ∀ s ∈ Ico 0 θStar,
        ‖(eBar (θStar - s), -(K (θStar - s) * pBar (θStar - s)))‖ ≤ 1 * ‖u s‖ := fun s _ ↦ by
      rw [one_mul]
      change max ‖eBar (θStar - s)‖ ‖-(K (θStar - s) * pBar (θStar - s))‖ ≤
        max ‖pBar (θStar - s)‖ ‖eBar (θStar - s)‖
      refine max_le (le_max_right _ _) ?_
      rw [norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (plasmaK_pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (plasmaK_le_one _)).trans (le_max_left _ _)
    have hu0 : u 0 = 0 := by ext <;> simp [u, hp0, he0]
    have huz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hu_cont hu_d hu0 hu_bd
    have he_zero : ∀ᶠ θ in 𝓝[<] θStar, eBar θ / q θ = 0 := by
      filter_upwards [hIoo_mem] with θ hθ
      have hs := huz (θStar - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have he_eq : eBar θ = 0 := by
        simpa [u, show θStar - (θStar - θ) = θ by ring] using congrArg Prod.snd hs
      simp [he_eq]
    exact not_tendsto_atBot_of_tendsto_nhds
      (tendsto_const_nhds.congr' (EventuallyEq.symm he_zero)) he
  have hp_star_le : pBar θStar ≤ 0 := by
    by_contra! hp_pos
    have hq_lim : Tendsto (fun θ ↦ (q θ - q θStar) / (θ - θStar))
        (𝓝[<] θStar) (𝓝 (K θStar * pBar θStar)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp (hq_d θStar)).mono_left
        (nhdsWithin_mono θStar (s := Iio θStar) (t := {θStar}ᶜ) fun _ hx ↦ ne_of_lt hx)
      exact h1.congr fun θ ↦ slope_def_field q θStar θ
    obtain ⟨θ, ⟨hq_pos_θ, hlt⟩, hneg⟩ :=
      ((hq_ev_pos.and eventually_mem_nhdsWithin).and
        (hq_lim (Ioi_mem_nhds (mul_pos (plasmaK_pos _) hp_pos)))).exists
    dsimp only at hneg
    rw [hq_star, sub_zero] at hneg
    change 0 < q θ / (θ - θStar) at hneg
    have hlt' : θ < θStar := hlt
    have : θ - θStar < 0 := sub_neg.mpr hlt'
    have hq_neg : q θ < 0 := (div_pos_iff.mp hneg).elim (fun h ↦ by linarith) (fun h ↦ h.1)
    linarith
  rcases lt_or_eq_of_le hp_star_le with hp_neg | hp_zero
  · have hp_lim : Tendsto pBar (𝓝[<] θStar) (𝓝 (pBar θStar)) :=
      (hp_cont.tendsto θStar).mono_left nhdsWithin_le_nhds
    have hmul := Tendsto.pos_mul_atTop (by linarith) hp_lim.neg
      (tendsto_inv_nhdsGT_zero.comp hq_tendsto)
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, neg_neg] using
      tendsto_neg_atTop_atBot.comp hmul
  · have he_neg : eBar θStar < 0 := lt_of_le_of_ne he_star_le fun he0 ↦ hnot_both ⟨hp_zero, he0⟩
    set c : ℝ := -eBar θStar
    have hc : 0 < c := by dsimp [c]; linarith
    have hp_lim : Tendsto (fun θ ↦ (pBar θ - pBar θStar) / (θ - θStar)) (𝓝[<] θStar) (𝓝 c) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp (hp_d θStar)).mono_left
        (nhdsWithin_mono θStar (s := Iio θStar) (t := {θStar}ᶜ) fun _ hx ↦ ne_of_lt hx)
      exact h1.congr fun θ ↦ slope_def_field pBar θStar θ
    have h_slope_ev : ∀ᶠ θ in 𝓝[<] θStar, c / 2 < (pBar θ - pBar θStar) / (θ - θStar) ∧
        (pBar θ - pBar θStar) / (θ - θStar) < 2 * c :=
      hp_lim (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨θ₁, hθ₁_lt, hθ₁_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h_slope_ev.and hq_ev_pos)
    have hf_mono : MonotoneOn (fun θ ↦ q θ - c * (θStar - θ) ^ 2) (Icc θ₁ θStar) := by
      have hf_cont : ContinuousOn (fun θ ↦ q θ - c * (θStar - θ) ^ 2) (Icc θ₁ θStar) :=
        (hq_cont.sub (continuous_const.mul ((continuous_const.sub
          continuous_id).pow 2))).continuousOn
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ₁ θStar) hf_cont
        (f' := fun θ ↦ K θ * pBar θ + 2 * c * (θStar - θ))
        (fun θ _ ↦ ?_) (fun θ hθ ↦ ?_)
      · have hsq : HasDerivAt (fun s : ℝ ↦ (θStar - s) ^ 2) (-2 * (θStar - θ)) θ :=
          (((hasDerivAt_id θ).const_sub θStar).pow 2).congr_deriv (by simp only [id]; ring)
        exact ((hq_d θ).sub (hsq.const_mul c)).congr_deriv (by ring) |>.hasDerivWithinAt
      · rw [interior_Icc, mem_Ioo] at hθ
        have hs := (hθ₁_sub hθ).1.2; rw [hp_zero, sub_zero] at hs
        have hp_lb : -(2 * c) * (θStar - θ) ≤ pBar θ := by
          have := (div_lt_iff_of_neg (sub_neg.mpr hθ.2)).mp hs; linarith
        have hle1 : K θ * (-(2 * c) * (θStar - θ)) ≤ K θ * pBar θ :=
          mul_le_mul_of_nonneg_left hp_lb (plasmaK_pos _).le
        have hle2 : 1 * (-(2 * c) * (θStar - θ)) ≤ K θ * (-(2 * c) * (θStar - θ)) :=
          mul_le_mul_of_nonpos_right (plasmaK_le_one _) (by nlinarith [hθ.2])
        linarith
    have hq_ub : ∀ θ ∈ Ioo θ₁ θStar, q θ ≤ c * (θStar - θ) ^ 2 := fun θ hθ ↦ by
      have hm := hf_mono ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ₁_lt.le, le_rfl⟩ hθ.2.le
      simp only [hq_star, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at hm
      linarith
    have hcomp_ub : ∀ᶠ θ in 𝓝[<] θStar, pBar θ / q θ ≤ -1 / (2 * (θStar - θ)) := by
      filter_upwards [Ioo_mem_nhdsLT hθ₁_lt] with θ hθ
      obtain ⟨⟨hsl, _⟩, hqθ⟩ := hθ₁_sub hθ; rw [hp_zero, sub_zero] at hsl
      have hp_ub : pBar θ ≤ -(c / 2) * (θStar - θ) := by
        have := (lt_div_iff_of_neg (sub_neg.mpr hθ.2)).mp hsl; linarith
      have hdiff_pos : 0 < θStar - θ := sub_pos.mpr hθ.2
      have hden_pos : 0 < c * (θStar - θ) ^ 2 := by positivity
      calc pBar θ / q θ
        _ ≤ (-(c / 2) * (θStar - θ)) / q θ := div_le_div_of_nonneg_right hp_ub hqθ.le
        _ ≤ (-(c / 2) * (θStar - θ)) / (c * (θStar - θ) ^ 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_left ((inv_le_inv₀ hden_pos hqθ).mpr (hq_ub θ hθ))
              (by nlinarith [hθ.2])
        _ = -1 / (2 * (θStar - θ)) := by field_simp [hc.ne', hdiff_pos.ne']
    have hrhs : Tendsto (fun θ ↦ -1 / (2 * (θStar - θ))) (𝓝[<] θStar) atBot := by
      have hsub_nhds : Tendsto (fun θ ↦ 2 * (θStar - θ)) (𝓝[<] θStar) (𝓝 0) := by
        have hcont : Continuous (fun θ : ℝ ↦ 2 * (θStar - θ)) :=
          continuous_const.mul (continuous_const.sub continuous_id)
        have hlim := (hcont.tendsto θStar).mono_left (nhdsWithin_le_nhds (s := Iio θStar))
        rwa [sub_self, mul_zero] at hlim
      have hsub_pos : ∀ᶠ θ in 𝓝[<] θStar, (0 : ℝ) < 2 * (θStar - θ) := by
        filter_upwards [eventually_mem_nhdsWithin] with θ hθ
        change θ < θStar at hθ; linarith
      have hsub : Tendsto (fun θ ↦ 2 * (θStar - θ)) (𝓝[<] θStar) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hsub_nhds, hsub_pos⟩
      simpa only [Function.comp_def, neg_div, one_div] using
        tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hsub)
    exact tendsto_atBot_mono' (𝓝[<] θStar) hcomp_ub hrhs

/-! ### Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `theorem1_smooth_existence` and
`theorem1_smooth_existence_and_blowup`: for every `n ≥ 1`, there exist non-constant `C¹` initial
data `(P₀, E₀)` satisfying `plasmaC P₀ E₀ 0 ≠ plasmaC P₀ E₀ (Real.pi / 2)` and
`0 < sInf (Set.range (sufficientConditionExpr n P₀ E₀))`, together with the resulting smooth
solution on `[0, tStar]` and eventual finite-time breakdown at `T_br > tStar`. -/
theorem exists_joint_witness_theorem1 {n : ℕ} (hn : 1 ≤ n) :
    ∃ P₀ E₀ : ℝ → ℝ, ContDiff ℝ 1 P₀ ∧ ContDiff ℝ 1 E₀ ∧
      (∃ ρ₁ ρ₂ : ℝ, plasmaC P₀ E₀ ρ₁ ≠ plasmaC P₀ E₀ ρ₂) ∧
      0 < sInf (Set.range (sufficientConditionExpr n P₀ E₀)) ∧
      ∃ tStar > (n : ℝ) * Real.pi, ∃ P E : ℝ × ℝ → ℝ,
        IsColdPlasma1DCauchySolOn (Icc 0 tStar) P₀ E₀ P E ∧
        (∀ θ ∈ Icc 0 tStar, ∀ ρ : ℝ, 0 < 1 - deriv (fun y ↦ E (θ, y)) ρ) ∧
        ∃ T_br > tStar, ¬ ∃ P' E' : ℝ × ℝ → ℝ,
          IsColdPlasma1DCauchySolOn (Icc 0 T_br) P₀ E₀ P' E' := by
  obtain ⟨δ, hδ_pos, hδ⟩ := comment1_near_equilibrium n
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt : ε < δ := (min_le_right _ _).trans_lt (by linarith)
  let P₀ : ℝ → ℝ := fun _ ↦ 0
  let E₀ : ℝ → ℝ := fun ρ ↦ ε * Real.sin ρ
  have hP₀ : ContDiff ℝ 1 P₀ := contDiff_const
  have hE₀ : ContDiff ℝ 1 E₀ := contDiff_const.mul Real.contDiff_sin
  have hnc : ∃ ρ₁ ρ₂ : ℝ, plasmaC P₀ E₀ ρ₁ ≠ plasmaC P₀ E₀ ρ₂ := by
    refine ⟨0, Real.pi / 2, ?_⟩
    simp only [P₀, E₀, plasmaC_apply, zero_pow two_ne_zero, add_zero, Real.sin_zero, mul_zero,
      Real.sin_pi_div_two, mul_one, Real.sqrt_one]
    nlinarith [sq_pos_of_pos hε_pos]
  have hpt : ∀ ρ : ℝ, (1 / 2 : ℝ) < sufficientConditionExpr n P₀ E₀ ρ := fun ρ ↦ by
    have hE_abs : |E₀ ρ| < δ := by
      dsimp only [E₀]; rw [abs_mul, abs_of_pos hε_pos]
      exact (mul_le_of_le_one_right hε_pos.le (Real.abs_sin_le_one ρ)).trans_lt hε_lt
    have hE_der : deriv E₀ ρ = ε * Real.cos ρ :=
      ((Real.hasDerivAt_sin ρ).const_mul ε).deriv
    have hE'_abs : |deriv E₀ ρ| < δ := by
      rw [hE_der, abs_mul, abs_of_pos hε_pos]
      exact (mul_le_of_le_one_right hε_pos.le (Real.abs_cos_le_one ρ)).trans_lt hε_lt
    have hP'_abs : |deriv P₀ ρ| < δ := by
      dsimp only [P₀]; rw [deriv_const, abs_zero]; exact hδ_pos
    exact hδ P₀ E₀ ρ (by dsimp only [P₀]; rwa [abs_zero]) hE_abs hP'_abs hE'_abs
  have hcond : 0 < sInf (Set.range (sufficientConditionExpr n P₀ E₀)) := by
    have hhalf : (1 / 2 : ℝ) ≤ sInf (Set.range (sufficientConditionExpr n P₀ E₀)) :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨ρ, rfl⟩; exact (hpt ρ).le)
    linarith
  exact ⟨P₀, E₀, hP₀, hE₀, hnc, hcond,
    theorem1_smooth_existence_and_blowup hn hP₀ hE₀ hnc hcond⟩

/-- Joint non-vacuity witness for `gaussian_pulse_npi_N₀_bound` and
`sufficientConditionExpr_eq_zero_iff_pulseRoot`: for every `n ≥ 1`, there exists an explicit
amplitude `aStar > 0` at `(ρStar, ρ) = (2, 1 / 2)` satisfying all hypotheses and conclusion bounds
of `gaussian_pulse_npi_N₀_bound`. -/
theorem exists_joint_witness_gaussian_pulse {n : ℕ} (hn : 1 ≤ n) :
    ∃ aStar : ℝ, 0 < aStar ∧
      gaussianE0 aStar 2 (1 / 2) ≠ 0 ∧
      (1 / 2 : ℝ) < 1 - deriv (gaussianE0 aStar 2) (1 / 2) ∧
      1 - deriv (gaussianE0 aStar 2) (1 / 2) < 1 ∧
      plasmaKMin (fun _ ↦ 0) (gaussianE0 aStar 2) (1 / 2) ^ n *
        (1 - deriv (gaussianE0 aStar 2) (1 / 2)) ^ 2 -
        (deriv (gaussianE0 aStar 2) (1 / 2)) ^ 2 = 0 ∧
      sufficientConditionExpr n (fun _ ↦ 0) (gaussianE0 aStar 2) (1 / 2) = 0 := by
  let c₁ : ℝ := (3 / 16 : ℝ) * Real.exp (-(1 / 8 : ℝ))
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  let A : ℝ := Real.sqrt (1 / (2 * c₁))
  have hA : 0 < A := by dsimp only [A]; exact Real.sqrt_pos.mpr (by positivity)
  have hA_sq : A ^ 2 = 1 / (2 * c₁) := by dsimp only [A]; exact Real.sq_sqrt (by positivity)
  let E_val : ℝ → ℝ := fun a ↦ (a / 2) ^ 2 * (1 / 2) * Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / 2 ^ 2)
  let e_val : ℝ → ℝ :=
    fun a ↦ (a / 2) ^ 2 * (1 - 4 * (1 / 2 : ℝ) ^ 2 / 2 ^ 2) *
      Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / 2 ^ 2)
  let g : ℝ → ℝ := fun a ↦
    (8 / (2 + E_val a ^ 2) ^ 3) ^ n * (1 - e_val a) ^ 2 - e_val a ^ 2
  have hg_cont : Continuous g := by
    have hE_cont : Continuous E_val := by dsimp only [E_val]; fun_prop
    have he_cont : Continuous e_val := by dsimp only [e_val]; fun_prop
    refine Continuous.sub (Continuous.mul (Continuous.pow ?_ n) (by fun_prop)) (by fun_prop)
    exact Continuous.div continuous_const (Continuous.pow (by fun_prop) 3) fun a ↦ by
      have : 0 ≤ E_val a ^ 2 := sq_nonneg _
      positivity
  have hE_eq : ∀ a : ℝ, gaussianE0 a 2 (1 / 2) = E_val a := fun a ↦ by
    simp only [gaussianE0_apply, E_val]
  have he_eq : ∀ a : ℝ, deriv (gaussianE0 a 2) (1 / 2) = e_val a := fun a ↦ by
    simp only [deriv_gaussianE0, e_val]
  have he_simp : ∀ a : ℝ, e_val a = a ^ 2 * c₁ := fun a ↦ by
    dsimp only [e_val, c₁]
    rw [show (-2 * (1 / 2 : ℝ) ^ 2 / 2 ^ 2 : ℝ) = -(1 / 8 : ℝ) by norm_num]
    ring
  have hE_simp : ∀ a : ℝ, E_val a = a ^ 2 * (Real.exp (-(1 / 8 : ℝ)) / 8) := fun a ↦ by
    dsimp only [E_val]
    rw [show (-2 * (1 / 2 : ℝ) ^ 2 / 2 ^ 2 : ℝ) = -(1 / 8 : ℝ) by norm_num]
    ring
  have hg_eq : ∀ a : ℝ, g a =
      plasmaKMin (fun _ ↦ 0) (gaussianE0 a 2) (1 / 2) ^ n *
        (1 - deriv (gaussianE0 a 2) (1 / 2)) ^ 2 -
        (deriv (gaussianE0 a 2) (1 / 2)) ^ 2 := fun a ↦ by
    rw [he_eq, plasmaKMin_apply, plasmaC_apply, hE_eq]
    norm_num [g]
  have hg0 : g 0 = 1 := by
    have hE0 : E_val 0 = 0 := by simp [hE_simp]
    have he0 : e_val 0 = 0 := by simp [he_simp]
    dsimp only [g]; rw [hE0, he0]; norm_num
  have hgA : g A < 0 := by
    have heA : e_val A = 1 / 2 := by rw [he_simp, hA_sq]; field_simp [hc₁.ne']
    have hEA : E_val A = 1 / 3 := by
      rw [hE_simp, hA_sq]; dsimp only [c₁]
      have hexp : Real.exp (-(1 / 8 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp]; norm_num
    have hKA_pos : 0 ≤ 8 / (2 + E_val A ^ 2) ^ 3 := by positivity
    have hKA_lt : 8 / (2 + E_val A ^ 2) ^ 3 < 1 := by
      rw [hEA]; norm_num
    have hpow_le : (8 / (2 + E_val A ^ 2) ^ 3) ^ n ≤ 8 / (2 + E_val A ^ 2) ^ 3 := by
      simpa only [pow_one] using pow_le_pow_of_le_one hKA_pos hKA_lt.le hn
    dsimp only [g]; rw [heA]
    nlinarith
  obtain ⟨aStar, haStar_mem, haStar_root⟩ :=
    intermediate_value_Icc' hA.le hg_cont.continuousOn ⟨hgA.le, by linarith [hg0]⟩
  have haStar_pos : 0 < aStar := by
    refine lt_of_le_of_ne haStar_mem.1 fun h0 ↦ ?_
    rw [← h0, hg0] at haStar_root
    linarith
  have haStar_lt : aStar < A := by
    refine lt_of_le_of_ne haStar_mem.2 fun hA_eq ↦ ?_
    rw [hA_eq] at haStar_root
    linarith
  have hsq_pos : 0 < aStar ^ 2 := sq_pos_of_pos haStar_pos
  have hsq_lt : aStar ^ 2 < 1 / (2 * c₁) := by
    rw [← hA_sq]
    nlinarith
  have hE_pos : 0 < gaussianE0 aStar 2 (1 / 2) := by
    rw [hE_eq, hE_simp]
    exact mul_pos hsq_pos (by positivity)
  have he_pos : 0 < deriv (gaussianE0 aStar 2) (1 / 2) := by
    rw [he_eq, he_simp]
    exact mul_pos hsq_pos hc₁
  have he_lt : deriv (gaussianE0 aStar 2) (1 / 2) < 1 / 2 := by
    rw [he_eq, he_simp]
    calc aStar ^ 2 * c₁ < (1 / (2 * c₁)) * c₁ := mul_lt_mul_of_pos_right hsq_lt hc₁
      _ = 1 / 2 := by field_simp [hc₁.ne']
  have hroot : plasmaKMin (fun _ ↦ 0) (gaussianE0 aStar 2) (1 / 2) ^ n *
      (1 - deriv (gaussianE0 aStar 2) (1 / 2)) ^ 2 -
      (deriv (gaussianE0 aStar 2) (1 / 2)) ^ 2 = 0 := by
    rw [← hg_eq, haStar_root]
  have hsuff : sufficientConditionExpr n (fun _ ↦ 0) (gaussianE0 aStar 2) (1 / 2) = 0 :=
    (sufficientConditionExpr_eq_zero_iff_pulseRoot hn (deriv_const _ _)).mpr hroot
  exact ⟨aStar, haStar_pos, hE_pos.ne', by linarith, by linarith, hroot, hsuff⟩

/-- Constant neutral plasma equilibrium `(n₀, 0, 0, 0)` solves the 3D relativistic cold plasma
Maxwell–Euler system (`\eqref{base1}`) for any `prm : ColdPlasma3DParams` and `n₀ : ℝ`. -/
theorem isRelColdPlasma3DSol_equilibrium (prm : ColdPlasma3DParams) (n₀ : ℝ) :
    IsRelColdPlasma3DSol prm univ univ
      (fun _ _ ↦ n₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [isRelColdPlasma3DSol_iff]
  intro t _ x _
  have hdiv : ∀ (w : IncompressibleNavierStokes.Vec3 → IncompressibleNavierStokes.Vec3),
      (∀ y, w y = 0) → IncompressibleNavierStokes.spatialDiv w x = 0 := fun w hw ↦ by
    rw [IncompressibleNavierStokes.spatialDiv_apply]
    simp [hw]
  have hconv : IncompressibleNavierStokes.spatialConvection
      (fun _ ↦ (0 : IncompressibleNavierStokes.Vec3))
      (fun _ ↦ (0 : IncompressibleNavierStokes.Vec3)) x = 0 := by
    ext i; rw [IncompressibleNavierStokes.spatialConvection_apply]; simp
  have hcurl : IncompressibleNavierStokes.vecCurl
      (fun _ ↦ (0 : IncompressibleNavierStokes.Vec3)) x = 0 := by
    ext m; rw [IncompressibleNavierStokes.vecCurl_apply]; simp
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deriv_const, zero_add]
    exact hdiv _ fun _ ↦ by simp
  · simp [hconv]
  · simp [hcurl]
  · simp [hcurl]
  · exact hdiv _ fun _ ↦ rfl

/-- Joint non-vacuity witness for the Section 2 parameter structures and PDE reductions
(`IsRelColdPlasma3DSol`, `IsPlanar1DPlasmaDimSol`, `IsDimlessDensityPlasmaSol`). -/
theorem exists_coldPlasma_equilibrium_witnesses :
    ∃ (prm : ColdPlasma3DParams) (sc : DimlessPlasmaScale prm),
      IsRelColdPlasma3DSol prm univ univ
        (fun _ _ ↦ sc.n₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      IsPlanar1DPlasmaDimSol prm univ univ (fun _ _ ↦ sc.n₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      IsDimlessDensityPlasmaSol univ univ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  let prm : ColdPlasma3DParams := ⟨-1, 1, 1, one_pos, one_pos, by norm_num⟩
  let sc : DimlessPlasmaScale prm := ⟨1, one_pos⟩
  have h3 := isRelColdPlasma3DSol_equilibrium prm sc.n₀
  have h1 : IsPlanar1DPlasmaDimSol prm univ univ
      (fun _ _ ↦ sc.n₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    isPlanar1DPlasmaDimSol_of_isRelColdPlasma3DSol (B1 := fun _ _ ↦ 0) h3
      (fun _ _ ↦ rfl) (fun _ _ ↦ by ext i; fin_cases i <;> rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hd : IsDimlessDensityPlasmaSol univ univ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isDimlessDensityPlasmaSol_iff_isPlanar1DPlasmaDimSol sc
      (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)).mp h1
  exact ⟨prm, sc, h3, h1, hd⟩

end

end

end Papers.arxiv_2510_16613
