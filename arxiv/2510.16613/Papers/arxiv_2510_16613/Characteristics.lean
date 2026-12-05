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

public import Papers.arxiv_2510_16613.CharacteristicsFlow
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Flow Regularity, Linearized System, and Tracking (`arXiv:2510.16613`)

Integral characterization, ODE uniqueness, energy first integral and bounds, joint `C¹` regularity
of the global characteristic flow `\eqref{char1}`, the extended linearized variational system
`\eqref{char1dlin}`, Eulerian-to-Lagrangian tracking, and the nonvanishing condition `q(θ, ρ₀) > 0`
for classical solutions of `\eqref{u1}`–`\eqref{cd1}`.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Interval Topology

/-! ### Integral Characterization, Uniqueness, First Integral, and Bounds -/

theorem charStatePt_eq_integral (P₀ E₀ ρ₀ θ : ℝ) :
    charStatePt P₀ E₀ ρ₀ θ =
      (P₀, E₀, ρ₀) + ∫ s in (0 : ℝ)..θ, charRHS s (charStatePt P₀ E₀ ρ₀ s) := by
  let a := min (0 : ℝ) θ
  let b := max (0 : ℝ) θ
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hθ : θ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hcongr : ∫ s in (0 : ℝ)..θ, charRHS s (ODE.nonautFlow charRHS a b 0 (P₀, E₀, ρ₀) s) =
      ∫ s in (0 : ℝ)..θ, charRHS s (charStatePt P₀ E₀ ρ₀ s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs' : s ∈ Icc a b := uIcc_subset_Icc h0 hθ hs
      rw [charStatePt_def, ODE.nonautFlowGlobal_eq_nonautFlow h0 hs'
        continuous_uncurry_charRHS.continuousOn (fun τ _ ↦ norm_charRHS_sub_le τ) _]
  rw [charStatePt_def, ODE.nonautFlowGlobal_eq_nonautFlow h0 hθ
    continuous_uncurry_charRHS.continuousOn (fun τ _ ↦ norm_charRHS_sub_le τ) _,
    ODE.nonautFlow_eq_integral h0 continuous_uncurry_charRHS.continuousOn
      (fun τ _ ↦ norm_charRHS_sub_le τ) _ hθ, hcongr]

theorem charRhoPt_eq_integral (P₀ E₀ ρ₀ θ : ℝ) :
    charRhoPt P₀ E₀ ρ₀ θ = ρ₀ + ∫ s in (0 : ℝ)..θ, relVel (charPPt P₀ E₀ s) := by
  have hcont : Continuous (fun s ↦ charStatePt P₀ E₀ ρ₀ s) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_charStatePt P₀ E₀ ρ₀ s).continuousAt
  have hint : IntervalIntegrable (fun s ↦ charRHS s (charStatePt P₀ E₀ ρ₀ s)) volume 0 θ :=
    (continuous_uncurry_charRHS.comp (continuous_id.prodMk hcont)).intervalIntegrable _ _
  let pr := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h := congr_arg pr (charStatePt_eq_integral P₀ E₀ ρ₀ θ)
  rw [map_add, ← pr.intervalIntegral_comp_comm hint] at h
  simpa [pr, charRhoPt_def, charRHS_def, charStatePt_fst] using h

theorem eq_charPt_of_isCharSolOn {I : Set ℝ} (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {P E ρ : ℝ → ℝ} (hsol : IsCharSolOn I P E ρ)
    {P₀ E₀ ρ₀ : ℝ} (hP₀ : P 0 = P₀) (hE₀ : E 0 = E₀) (hρ₀ : ρ 0 = ρ₀)
    {θ : ℝ} (hθ : θ ∈ I) :
    P θ = charPPt P₀ E₀ θ ∧ E θ = charEPt P₀ E₀ θ ∧ ρ θ = charRhoPt P₀ E₀ ρ₀ θ := by
  have hsol' := isCharSolOn_iff.mp hsol
  let a := min (0 : ℝ) θ
  let b := max (0 : ℝ) θ
  have hsub : Icc a b ⊆ I := hIc.ordConnected.uIcc_subset h0 hθ
  let γ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (P s, E s, ρ s)
  have hcont : ContinuousOn γ (Icc a b) := fun s hs ↦ by
    obtain ⟨dP, dE, dρ⟩ := hsol' s (hsub hs)
    exact (dP.continuousWithinAt.mono hsub).prodMk
      ((dE.continuousWithinAt.mono hsub).prodMk (dρ.continuousWithinAt.mono hsub))
  have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt γ (charRHS s (γ s)) (Icc a b) s := fun s hs ↦ by
    obtain ⟨dP, dE, dρ⟩ := hsol' s (hsub hs)
    have hprod := (dP.mono hsub).prodMk ((dE.mono hsub).prodMk (dρ.mono hsub))
    simpa [γ, charRHS_apply] using hprod
  have hγ0 : γ 0 = (P₀, E₀, ρ₀) := by simp [γ, hP₀, hE₀, hρ₀]
  have heq := ODE.eq_nonautFlow_of_hasDerivWithinAt
    (t₀ := (0 : ℝ)) ⟨min_le_left _ _, le_max_left _ _⟩
    continuous_uncurry_charRHS.continuousOn (fun τ _ ↦ norm_charRHS_sub_le τ)
    hcont hγ0 hderiv ⟨min_le_right _ _, le_max_right _ _⟩
  rw [← ODE.nonautFlowGlobal_def, ← charStatePt_def, charStatePt_eq] at heq
  refine ⟨congr_arg Prod.fst heq, congr_arg (fun z ↦ z.2.1) heq, ?_⟩
  have h3 := congr_arg (fun z ↦ z.2.2) heq
  rwa [← charRhoPt_eq_add] at h3

theorem firstIntegral_charPt (P₀ E₀ θ : ℝ) :
    2 * Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) + charEPt P₀ E₀ θ ^ 2 =
      2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 := by
  let H : ℝ → ℝ := fun s ↦ 2 * relGamma (charPPt P₀ E₀ s) + charEPt P₀ E₀ s ^ 2
  have hderiv : ∀ s : ℝ, HasDerivAt H 0 s := fun s ↦ by
    have h1 := ((hasDerivAt_relGamma (charPPt P₀ E₀ s)).comp s
      (hasDerivAt_charPPt P₀ E₀ s)).const_mul 2
    have h2 := (hasDerivAt_charEPt P₀ E₀ s).pow 2
    exact (h1.add h2).congr_deriv (by simp; ring)
  have hc : H θ = H 0 := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) θ 0
  simpa [H, relGamma_apply] using hc

theorem firstIntegral_char (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    2 * Real.sqrt (1 + charP P₀ E₀ θ ρ₀ ^ 2) + charE P₀ E₀ θ ρ₀ ^ 2 = plasmaC P₀ E₀ ρ₀ := by
  simpa [charP_apply, charE_apply, plasmaC_apply] using firstIntegral_charPt (P₀ ρ₀) (E₀ ρ₀) θ

theorem relGamma_charPPt_le (P₀ E₀ θ : ℝ) :
    Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) ≤ (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) / 2 := by
  have hfi := firstIntegral_charPt P₀ E₀ θ
  have hsq : 0 ≤ charEPt P₀ E₀ θ ^ 2 := sq_nonneg _
  linarith

theorem relGamma_charP_le (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    relGamma (charP P₀ E₀ θ ρ₀) ≤ plasmaC P₀ E₀ ρ₀ / 2 := by
  simpa [relGamma_apply, charP_apply, plasmaC_apply] using relGamma_charPPt_le (P₀ ρ₀) (E₀ ρ₀) θ

theorem abs_charEPt_le (P₀ E₀ θ : ℝ) :
    |charEPt P₀ E₀ θ| ≤ Real.sqrt (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 - 2) := by
  have hfi := firstIntegral_charPt P₀ E₀ θ
  have h1 : 1 ≤ Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma (charPPt P₀ E₀ θ)
  have hsq : charEPt P₀ E₀ θ ^ 2 ≤ 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2 - 2 := by linarith
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

theorem abs_charE_le (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    |charE P₀ E₀ θ ρ₀| ≤ Real.sqrt (plasmaC P₀ E₀ ρ₀ - 2) := by
  simpa [charE_apply, plasmaC_apply] using abs_charEPt_le (P₀ ρ₀) (E₀ ρ₀) θ

theorem plasmaKMin_pt_le_plasmaK_charPPt (P₀ E₀ θ : ℝ) :
    8 / (2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2) ^ 3 ≤ plasmaK (charPPt P₀ E₀ θ) := by
  set C := 2 * Real.sqrt (1 + P₀ ^ 2) + E₀ ^ 2
  have h1 : 1 ≤ Real.sqrt (1 + P₀ ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma P₀
  have hC : 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg E₀]
  have hg1 : 1 ≤ Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma (charPPt P₀ E₀ θ)
  have hg2 : Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) ≤ C / 2 := relGamma_charPPt_le P₀ E₀ θ
  have hden_eq : (1 + charPPt P₀ E₀ θ ^ 2) * Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) =
      Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) ^ 3 := by
    rw [pow_succ _ 2, Real.sq_sqrt (by positivity)]
  have hpow : Real.sqrt (1 + charPPt P₀ E₀ θ ^ 2) ^ 3 ≤ (C / 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hg2 3
  have hinv : ((C / 2) ^ 3)⁻¹ ≤ plasmaK (charPPt P₀ E₀ θ) := by
    rw [plasmaK_apply, hden_eq]
    exact inv_anti₀ (by positivity) hpow
  simpa [div_pow, inv_div, show (2 : ℝ) ^ 3 = 8 by norm_num] using hinv

theorem plasmaKMin_le_plasmaK_charP (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    plasmaKMin P₀ E₀ ρ₀ ≤ plasmaK (charP P₀ E₀ θ ρ₀) := by
  simpa [plasmaKMin_apply, plasmaC_apply, charP_apply] using
    plasmaKMin_pt_le_plasmaK_charPPt (P₀ ρ₀) (E₀ ρ₀) θ

theorem plasmaK_charP_le_one (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    plasmaK (charP P₀ E₀ θ ρ₀) ≤ 1 :=
  plasmaK_le_one _

theorem abs_charRhoPt_sub_le (P₀ E₀ ρ₀ θ : ℝ) :
    |charRhoPt P₀ E₀ ρ₀ θ - ρ₀| ≤ |θ| := by
  rw [charRhoPt_eq_integral, add_sub_cancel_left]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
    (C := (1 : ℝ)) (f := fun s ↦ relVel (charPPt P₀ E₀ s)) fun s _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_relVel_le_one (charPPt P₀ E₀ s)
  simpa only [Real.norm_eq_abs, one_mul, sub_zero] using hle

theorem abs_charRho_sub_le (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    |charRho P₀ E₀ θ ρ₀ - ρ₀| ≤ |θ| := by
  simpa [charRho_apply] using abs_charRhoPt_sub_le (P₀ ρ₀) (E₀ ρ₀) ρ₀ θ

/-! ### Joint `C¹` Regularity & Extended Linearized Variational System `(p̄, ē, q)` -/

private noncomputable def charPath (a b : ℝ) (h0 : (0 : ℝ) ∈ Icc a b)
    (x : ℝ × ℝ × ℝ) : C(Icc a b, ℝ × ℝ × ℝ) :=
  ⟨fun t : Icc a b ↦ ODE.nonautFlow charRHS a b 0 x t,
    (ODE.continuousOn_nonautFlow h0 continuous_uncurry_charRHS.continuousOn
      (fun τ _ ↦ norm_charRHS_sub_le τ) x).comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma contDiff_charPath {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b) :
    ContDiff ℝ (⊤ : ℕ∞) (charPath a b h0) := by
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  rw [← htop]
  exact ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) h0
    continuous_uncurry_charRHS.continuousOn
    (fun τ _ ↦ by simpa [htop] using contDiff_charRHS τ)
    (fun k _ ↦ (continuous_iteratedFDeriv_charRHS k).continuousOn)
    (fun τ _ ↦ norm_charRHS_sub_le τ)

private lemma charStatePt_fderiv_eval_continuous {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (v : ℝ × ℝ × ℝ) :
    Continuous (fun p : Icc a b × (ℝ × ℝ × ℝ) ↦
      fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y p.1) p.2 v) := by
  have hΦ_cd := contDiff_charPath h0
  have hΦ_diff : Differentiable ℝ (charPath a b h0) := hΦ_cd.differentiable (by simp)
  have hΦ_fd : Continuous (fderiv ℝ (charPath a b h0)) := hΦ_cd.continuous_fderiv (by simp)
  have heq : (fun p : Icc a b × (ℝ × ℝ × ℝ) ↦
      fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y p.1) p.2 v) =
      fun p ↦ (fderiv ℝ (charPath a b h0) p.2 v) p.1 := by
    funext ⟨t, x⟩
    have hcomp := ((ContinuousMap.evalCLM (R := ℝ) t).hasFDerivAt.comp x
      (hΦ_diff x).hasFDerivAt).fderiv
    have hfn : (ContinuousMap.evalCLM (R := ℝ) t) ∘ (charPath a b h0) =
        fun y ↦ ODE.nonautFlow charRHS a b 0 y t := rfl
    rw [hfn] at hcomp
    exact congrArg (fun L ↦ L v) hcomp
  rw [heq]
  exact ContinuousEval.continuous_eval.comp
    (((hΦ_fd.clm_apply continuous_const).comp continuous_snd).prodMk continuous_fst)

private lemma charStatePt_fderiv_continuous {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b) :
    Continuous (fun p : Icc a b × (ℝ × ℝ × ℝ) ↦
      fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y p.1) p.2) := by
  let p1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L : Icc a b × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := fun p ↦
    p1.smulRight (fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y p.1) p.2 (1, 0, 0)) +
    p2.smulRight (fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y p.1) p.2 (0, 1, 0)) +
    p3.smulRight (fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y p.1) p.2 (0, 0, 1))
  have heq : (fun p : Icc a b × (ℝ × ℝ × ℝ) ↦
      fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y p.1) p.2) = L := by
    funext p; apply ContinuousLinearMap.ext; intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    simp only [L, add_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, p1, p2, p3, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
  rw [heq]
  have hc1 := charStatePt_fderiv_eval_continuous h0 (1, 0, 0)
  have hc2 := charStatePt_fderiv_eval_continuous h0 (0, 1, 0)
  have hc3 := charStatePt_fderiv_eval_continuous h0 (0, 0, 1)
  exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) p1).continuous.comp hc1).add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) p2).continuous.comp hc2) |>.add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) p3).continuous.comp hc3)

theorem contDiff_charStatePt :
    ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ charStatePt p.2.1 p.2.2.1 p.2.2.2 p.1) := by
  let G : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun θ x ↦ charStatePt x.1 x.2.1 x.2.2 θ
  let f₁ : ℝ → (ℝ × ℝ × ℝ) → ℝ →L[ℝ] (ℝ × ℝ × ℝ) :=
    fun θ x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (charRHS θ (G θ x))
  let f₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    fun θ x ↦ fderiv ℝ (G θ) x
  let f' : ℝ × (ℝ × ℝ × ℝ) → (ℝ × (ℝ × ℝ × ℝ)) →L[ℝ] (ℝ × ℝ × ℝ) :=
    fun u ↦ (↿f₁ u).coprod (↿f₂ u)
  change ContDiff ℝ 1 ↿G
  rw [contDiff_one_iff_hasFDerivAt]
  have hpoint : ∀ u : ℝ × (ℝ × ℝ × ℝ),
      HasFDerivAt ↿G (f' u) u ∧ ContinuousAt f' u := by
    rintro ⟨θ₀, x₀⟩
    let a := min (0 : ℝ) θ₀ - 1
    let b := max (0 : ℝ) θ₀ + 1
    have h0 : (0 : ℝ) ∈ Icc a b := ⟨by linarith [min_le_left (0 : ℝ) θ₀],
      by linarith [le_max_left (0 : ℝ) θ₀]⟩
    have hθ₀ : θ₀ ∈ Ioo a b := ⟨by linarith [min_le_right (0 : ℝ) θ₀],
      by linarith [le_max_right (0 : ℝ) θ₀]⟩
    have hab : a ≤ b := h0.1.trans h0.2
    let F_ab : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun θ x ↦ ODE.nonautFlow charRHS a b 0 x θ
    have hG_eq : ∀ θ ∈ Icc a b, ∀ x, G θ x = F_ab θ x := fun θ hθ x ↦ by
      dsimp [G, F_ab]
      rw [charStatePt_def]
      exact ODE.nonautFlowGlobal_eq_nonautFlow h0 hθ continuous_uncurry_charRHS.continuousOn
        (fun τ _ ↦ norm_charRHS_sub_le τ) x
    have hnhd : Ioo a b ×ˢ (univ : Set (ℝ × ℝ × ℝ)) ∈ 𝓝 (θ₀, x₀) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hθ₀, mem_univ x₀⟩
    have hG_cont : ContinuousAt ↿G (θ₀, x₀) := by
      let H : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ :=
        fun p ↦ charPath a b h0 p.2 (projIcc a b hab p.1)
      have hH_cont : Continuous H :=
        ContinuousEval.continuous_eval.comp
          (((contDiff_charPath h0).continuous.comp continuous_snd).prodMk
            ((continuous_projIcc (h := hab)).comp continuous_fst))
      refine hH_cont.continuousAt.congr ?_
      filter_upwards [hnhd] with p hp
      change charPath a b h0 p.2 (projIcc a b hab p.1) = G p.1 p.2
      rw [projIcc_of_mem hab (Ioo_subset_Icc_self hp.1),
        hG_eq p.1 (Ioo_subset_Icc_self hp.1) p.2]
      rfl
    have cf₁ : ContinuousAt ↿f₁ (θ₀, x₀) := by
      have hL : Continuous (fun q : ℝ × ℝ × ℝ ↦ (1 : ℝ →L[ℝ] ℝ).smulRight q) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℝ × ℝ) 1).continuous
      have hR : ContinuousAt (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ charRHS p.1 (↿G p)) (θ₀, x₀) :=
        (continuous_uncurry_charRHS.continuousAt).comp (continuousAt_fst.prodMk hG_cont)
      exact hL.continuousAt.comp hR
    have cf₂ : ContinuousAt ↿f₂ (θ₀, x₀) := by
      let H₂ : ℝ × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
        fun p ↦ fderiv ℝ (fun y ↦ ODE.nonautFlow charRHS a b 0 y (projIcc a b hab p.1)) p.2
      have hH₂_cont : Continuous H₂ :=
        (charStatePt_fderiv_continuous h0).comp
          (((continuous_projIcc (h := hab)).comp continuous_fst).prodMk continuous_snd)
      refine hH₂_cont.continuousAt.congr ?_
      filter_upwards [hnhd] with p hp
      have hfun : (fun y ↦ ODE.nonautFlow charRHS a b 0 y (projIcc a b hab p.1)) = G p.1 := by
        funext y
        rw [projIcc_of_mem hab (Ioo_subset_Icc_self hp.1)]
        exact (hG_eq p.1 (Ioo_subset_Icc_self hp.1) y).symm
      dsimp only [H₂]
      rw [hfun]
      rfl
    have df₁ : ∀ᶠ v in 𝓝 (θ₀, x₀), HasFDerivAt (G · v.2) (↿f₁ v) v.1 := by
      filter_upwards [hnhd] with ⟨θ, x⟩ ⟨hθ, _⟩
      have hd : HasDerivAt (F_ab · x) (charRHS θ (F_ab θ x)) θ :=
        ODE.hasDerivAt_nonautFlow h0 continuous_uncurry_charRHS.continuousOn
          (fun τ _ ↦ norm_charRHS_sub_le τ) x hθ
      have hev : (G · x) =ᶠ[𝓝 θ] (F_ab · x) := by
        filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with s hs
        exact hG_eq s hs x
      have hdG : HasDerivAt (G · x) (charRHS θ (G θ x)) θ := by
        rw [hG_eq θ (Ioo_subset_Icc_self hθ) x]
        exact hd.congr_of_eventuallyEq hev
      exact hdG.hasFDerivAt
    have df₂ : ∀ᶠ v in 𝓝 (θ₀, x₀), HasFDerivAt (G v.1 ·) (↿f₂ v) v.2 := by
      filter_upwards [hnhd] with ⟨θ, x⟩ ⟨hθ, _⟩
      have hcd : ContDiff ℝ ∞ (F_ab θ) :=
        ODE.contDiff_infty_nonautFlow h0 (Ioo_subset_Icc_self hθ)
          (fun τ _ ↦ contDiff_charRHS τ)
          (fun k ↦ (continuous_iteratedFDeriv_charRHS k).continuousOn)
          (fun τ _ _ ↦ norm_fderiv_charRHS_le τ _)
      have hfd := (hcd.differentiable (by simp) x).hasFDerivAt
      have heq : G θ = F_ab θ := funext fun y ↦ hG_eq θ (Ioo_subset_Icc_self hθ) y
      change HasFDerivAt (G θ) (fderiv ℝ (G θ) x) x
      rw [heq]
      exact hfd
    have hstrict := hasStrictFDerivAt_uncurry_coprod df₁ df₂ cf₁ cf₂
    have hf'_cont : ContinuousAt f' (θ₀, x₀) := by
      have heq : f' = fun u ↦ (↿f₁ u).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) +
          (↿f₂ u).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) := by
        funext u; apply ContinuousLinearMap.ext; intro v; simp [f']
      rw [heq]
      exact (cf₁.clm_comp continuousAt_const).add (cf₂.clm_comp continuousAt_const)
    exact ⟨hstrict.hasFDerivAt, hf'_cont⟩
  exact ⟨f', continuous_iff_continuousAt.mpr fun u ↦ (hpoint u).2, fun u ↦ (hpoint u).1⟩

theorem contDiff_charFlow {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) :
    ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ (charP P₀ E₀ p.1 p.2, charE P₀ E₀ p.1 p.2, charRho P₀ E₀ p.1 p.2)) := by
  have heq : (fun p : ℝ × ℝ ↦
      (charP P₀ E₀ p.1 p.2, charE P₀ E₀ p.1 p.2, charRho P₀ E₀ p.1 p.2)) =
      fun p : ℝ × ℝ ↦ charStatePt (P₀ p.2) (E₀ p.2) p.2 p.1 := by
    ext p
    · rw [charP_apply, charStatePt_fst]
    · rw [charE_apply, charStatePt_snd_fst]
    · rw [charRho_apply, charRhoPt_def]
  rw [heq]
  exact contDiff_charStatePt.comp
    (contDiff_fst.prodMk ((hP₀.comp contDiff_snd).prodMk
      ((hE₀.comp contDiff_snd).prodMk contDiff_snd)))

theorem contDiff_charP {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ charP P₀ E₀ p.1 p.2) :=
  contDiff_fst.comp (contDiff_charFlow hP₀ hE₀)

theorem contDiff_charE {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ charE P₀ E₀ p.1 p.2) :=
  (contDiff_fst.comp contDiff_snd).comp (contDiff_charFlow hP₀ hE₀)

theorem contDiff_charRho {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ charRho P₀ E₀ p.1 p.2) :=
  (contDiff_snd.comp contDiff_snd).comp (contDiff_charFlow hP₀ hE₀)

/-- Spatial derivative `p̄(θ, ρ₀) = ∂_{ρ₀} P(θ, ρ₀)` along characteristics. -/
def charPBar (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) : ℝ :=
  deriv (fun r ↦ charP P₀ E₀ θ r) ρ₀

theorem charPBar_def (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charPBar P₀ E₀ θ ρ₀ = deriv (fun r ↦ charP P₀ E₀ θ r) ρ₀ := by rfl

@[simp]
theorem charPBar_apply (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charPBar P₀ E₀ θ ρ₀ = deriv (fun r ↦ charP P₀ E₀ θ r) ρ₀ := by rfl

theorem charPBar_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charPBar P₀ E₀ 0 ρ₀ = deriv P₀ ρ₀ := by
  simp only [charPBar_apply, charP_zero]

/-- Spatial derivative `ē(θ, ρ₀) = ∂_{ρ₀} E(θ, ρ₀)` along characteristics. -/
def charEBar (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) : ℝ :=
  deriv (fun r ↦ charE P₀ E₀ θ r) ρ₀

theorem charEBar_def (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charEBar P₀ E₀ θ ρ₀ = deriv (fun r ↦ charE P₀ E₀ θ r) ρ₀ := by rfl

@[simp]
theorem charEBar_apply (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charEBar P₀ E₀ θ ρ₀ = deriv (fun r ↦ charE P₀ E₀ θ r) ρ₀ := by rfl

theorem charEBar_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charEBar P₀ E₀ 0 ρ₀ = deriv E₀ ρ₀ := by
  simp only [charEBar_apply, charE_zero]

/-- Lagrangian-to-Eulerian Jacobian `q(θ, ρ₀) = ∂_{ρ₀} ρ(θ, ρ₀)`. -/
def charQ (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) : ℝ :=
  deriv (fun r ↦ charRho P₀ E₀ θ r) ρ₀

theorem charQ_def (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charQ P₀ E₀ θ ρ₀ = deriv (fun r ↦ charRho P₀ E₀ θ r) ρ₀ := by rfl

@[simp]
theorem charQ_apply (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charQ P₀ E₀ θ ρ₀ = deriv (fun r ↦ charRho P₀ E₀ θ r) ρ₀ := by rfl

theorem charQ_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charQ P₀ E₀ 0 ρ₀ = 1 := by
  simp only [charQ_apply, charRho_zero, deriv_id'']

theorem isExtLinCharSolOn_charDeriv {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀)
    (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ : ℝ) :
    IsExtLinCharSolOn univ (fun θ ↦ charP P₀ E₀ θ ρ₀)
      (fun θ ↦ charPBar P₀ E₀ θ ρ₀) (fun θ ↦ charEBar P₀ E₀ θ ρ₀)
      (fun θ ↦ charQ P₀ E₀ θ ρ₀) := by
  let Z : ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p ↦ (charP P₀ E₀ p.1 p.2, charE P₀ E₀ p.1 p.2, charRho P₀ E₀ p.1 p.2)
  have hZ_cd : ContDiff ℝ 1 Z := contDiff_charFlow hP₀ hE₀
  have hZ_eq : ∀ θ r, Z (θ, r) = charStatePt (P₀ r) (E₀ r) r θ := fun θ r ↦ by
    ext <;> simp [Z, charP_apply, charE_apply, charRho_apply, charStatePt_fst,
      charStatePt_snd_fst, charRhoPt_def]
  have hZ_diff_r : ∀ θ r, DifferentiableAt ℝ (fun q ↦ Z (θ, q)) r := fun θ r ↦
    (hZ_cd.differentiable_one (θ, r)).comp r
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  have hZ_deriv_r : ∀ θ r, deriv (fun q ↦ Z (θ, q)) r =
      fderiv ℝ Z (θ, r) (0, 1) := fun θ r ↦ by
    have hcomp := (hZ_cd.differentiable_one (θ, r)).hasFDerivAt.comp_hasDerivAt r
      (HasDerivAt.prodMk (hasDerivAt_const r θ) (hasDerivAt_id r))
    simpa [Function.comp_def] using hcomp.deriv
  have hZ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun q ↦ Z (p.1, q)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun q ↦ Z (p.1, q)) p.2) =
        fun p ↦ fderiv ℝ Z p (0, 1) := by
      funext p; exact hZ_deriv_r p.1 p.2
    rw [heq]
    exact (hZ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let w : ℝ → ℝ × ℝ × ℝ := fun θ ↦ deriv (fun q ↦ Z (θ, q)) ρ₀
  have hw_cont : Continuous w :=
    hZ_deriv_cont.comp (continuous_id.prodMk continuous_const)
  have hw_eq : ∀ θ, w θ = (charPBar P₀ E₀ θ ρ₀, charEBar P₀ E₀ θ ρ₀, charQ P₀ E₀ θ ρ₀) := by
    intro θ
    have harg : DifferentiableAt ℝ (fun r : ℝ ↦ (θ, r)) ρ₀ :=
      (differentiableAt_const θ).prodMk differentiableAt_id
    have hP_d : DifferentiableAt ℝ (fun r ↦ charP P₀ E₀ θ r) ρ₀ :=
      ((contDiff_charP hP₀ hE₀).differentiable_one (θ, ρ₀)).comp ρ₀ harg
    have hE_d : DifferentiableAt ℝ (fun r ↦ charE P₀ E₀ θ r) ρ₀ :=
      ((contDiff_charE hP₀ hE₀).differentiable_one (θ, ρ₀)).comp ρ₀ harg
    have hR_d : DifferentiableAt ℝ (fun r ↦ charRho P₀ E₀ θ r) ρ₀ :=
      ((contDiff_charRho hP₀ hE₀).differentiable_one (θ, ρ₀)).comp ρ₀ harg
    have hd : HasDerivAt (fun r ↦ Z (θ, r))
        (charPBar P₀ E₀ θ ρ₀, charEBar P₀ E₀ θ ρ₀, charQ P₀ E₀ θ ρ₀) ρ₀ :=
      hP_d.hasDerivAt.prodMk (hE_d.hasDerivAt.prodMk hR_d.hasDerivAt)
    exact hd.deriv
  have hw_int : ∀ θ : ℝ, w θ = (deriv P₀ ρ₀, deriv E₀ ρ₀, 1) +
      ∫ s in (0 : ℝ)..θ, fderiv ℝ (charRHS s) (Z (s, ρ₀)) (w s) := by
    intro θ
    let F : ℝ → ℝ → ℝ × ℝ × ℝ := fun r s ↦ charRHS s (Z (s, r))
    let F' : ℝ → ℝ → ℝ →L[ℝ] (ℝ × ℝ × ℝ) := fun r s ↦
      (1 : ℝ →L[ℝ] ℝ).smulRight (fderiv ℝ (charRHS s) (Z (s, r)) (deriv (fun q ↦ Z (s, q)) r))
    have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
      continuous_uncurry_charRHS.comp (continuous_snd.prodMk
        (hZ_cd.continuous.comp (continuous_snd.prodMk continuous_fst)))
    have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) := by
      have hfd_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (charRHS p.2) (Z (p.2, p.1))) := by
        have heq : (fun p : ℝ × ℝ ↦ fderiv ℝ (charRHS p.2) (Z (p.2, p.1))) =
            fun p ↦ fderiv ℝ (charRHS 0) (Z (p.2, p.1)) := by
          funext ⟨r, s⟩
          have hc : charRHS s = charRHS 0 := by funext ⟨P, E, ρ⟩; simp [charRHS_apply]
          rw [hc]
        rw [heq]
        exact ((contDiff_charRHS 0).continuous_fderiv (by simp)).comp
          (hZ_cd.continuous.comp (continuous_snd.prodMk continuous_fst))
      exact (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ × ℝ × ℝ) 1).continuous.comp
        (hfd_cont.clm_apply (hZ_deriv_cont.comp (continuous_snd.prodMk continuous_fst)))
    have hcomp_bnd : ∃ M : ℝ, ∀ r ∈ closedBall ρ₀ 1, ∀ s ∈ uIcc (0 : ℝ) θ, ‖F' r s‖ ≤ M := by
      obtain ⟨M, hM⟩ :=
        ((isCompact_closedBall ρ₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
          hF'_cont.continuousOn
      exact ⟨M, fun r hr s hs ↦ hM (r, s) ⟨hr, hs⟩⟩
    obtain ⟨M, hM⟩ := hcomp_bnd
    have hint_diff : HasFDerivAt (fun r ↦ ∫ s in (0 : ℝ)..θ, F r s)
        (∫ s in (0 : ℝ)..θ, F' ρ₀ s) ρ₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
        (s := ball ρ₀ 1) (bound := fun _ ↦ M) (ball_mem_nhds ρ₀ one_pos)
        (Eventually.of_forall fun r ↦
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs r hr
          exact hM r (ball_subset_closedBall hr) s (uIoc_subset_uIcc hs))
        intervalIntegrable_const
        (Eventually.of_forall fun s r _ ↦ ?_)
      have hcd := ((hasFDerivAt_charRHS s (Z (s, r))).comp_hasDerivAt r
        (hZ_diff_r s r).hasDerivAt).hasFDerivAt
      rwa [← (hasFDerivAt_charRHS s (Z (s, r))).fderiv] at hcd
    have hint_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..θ, F r s)
        (∫ s in (0 : ℝ)..θ, fderiv ℝ (charRHS s) (Z (s, ρ₀)) (w s)) ρ₀ := by
      have h1 := hint_diff.hasDerivAt
      have hint_int : IntervalIntegrable (fun s ↦ F' ρ₀ s) volume 0 θ :=
        (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have happ := ContinuousLinearMap.intervalIntegral_apply hint_int (1 : ℝ)
      simpa only [F', w, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        one_smul] using h1.congr_deriv happ
    have hinit_deriv : HasDerivAt (fun r : ℝ ↦ (P₀ r, E₀ r, r))
        (deriv P₀ ρ₀, deriv E₀ ρ₀, 1) ρ₀ :=
      (hP₀.differentiable_one ρ₀).hasDerivAt.prodMk
        ((hE₀.differentiable_one ρ₀).hasDerivAt.prodMk (hasDerivAt_id ρ₀))
    have heq_int : (fun r ↦ Z (θ, r)) =
        fun r ↦ (P₀ r, E₀ r, r) + ∫ s in (0 : ℝ)..θ, F r s := by
      funext r
      rw [hZ_eq, charStatePt_eq_integral]
      refine congr_arg ((P₀ r, E₀ r, r) + ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
      rw [← hZ_eq]
    have hsum := hinit_deriv.add hint_deriv
    change HasDerivAt (fun r ↦ (P₀ r, E₀ r, r) + ∫ s in (0 : ℝ)..θ, F r s) _ ρ₀ at hsum
    rw [← heq_int] at hsum
    exact hsum.deriv
  have hw_deriv : ∀ θ : ℝ, HasDerivAt w (fderiv ℝ (charRHS θ) (Z (θ, ρ₀)) (w θ)) θ := by
    intro θ
    have hint_cont : Continuous (fun s ↦ fderiv ℝ (charRHS s) (Z (s, ρ₀)) (w s)) := by
      have heq : (fun s ↦ fderiv ℝ (charRHS s) (Z (s, ρ₀)) (w s)) =
          fun s ↦ fderiv ℝ (charRHS 0) (Z (s, ρ₀)) (w s) := by
        funext s
        have hc : charRHS s = charRHS 0 := by funext ⟨P, E, ρ⟩; simp [charRHS_apply]
        rw [hc]
      rw [heq]
      exact (((contDiff_charRHS 0).continuous_fderiv (by simp)).comp
        (hZ_cd.continuous.comp (continuous_id.prodMk continuous_const))).clm_apply hw_cont
    have hprim := (hint_cont.integral_hasStrictDerivAt 0 θ).hasDerivAt.const_add
      (deriv P₀ ρ₀, deriv E₀ ρ₀, (1 : ℝ))
    refine hprim.congr_of_eventuallyEq (Eventually.of_forall hw_int)
  rw [isExtLinCharSolOn_iff]
  intro θ _
  have hwd := hw_deriv θ
  have hev : w = fun t ↦ (charPBar P₀ E₀ t ρ₀, charEBar P₀ E₀ t ρ₀, charQ P₀ E₀ t ρ₀) :=
    funext hw_eq
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt θ hwd
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt θ hwd
  have h3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt θ hwd
  have hfd_eval : fderiv ℝ (charRHS θ) (Z (θ, ρ₀)) (w θ) =
      (-charEBar P₀ E₀ θ ρ₀, plasmaK (charP P₀ E₀ θ ρ₀) * charPBar P₀ E₀ θ ρ₀,
        plasmaK (charP P₀ E₀ θ ρ₀) * charPBar P₀ E₀ θ ρ₀) := by
    rw [hw_eq]
    exact fderiv_charRHS_apply θ (charP P₀ E₀ θ ρ₀) (charE P₀ E₀ θ ρ₀) (charRho P₀ E₀ θ ρ₀)
      (charPBar P₀ E₀ θ ρ₀) (charEBar P₀ E₀ θ ρ₀) (charQ P₀ E₀ θ ρ₀)
  rw [hfd_eval] at h1 h2 h3
  rw [hev] at h1 h2 h3
  exact ⟨h1.hasDerivWithinAt, h2.hasDerivWithinAt, h3.hasDerivWithinAt⟩

/-! ### Eulerian-to-Lagrangian Tracking & Nonvanishing Necessary Condition -/

private lemma abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |(projIcc a b hab x : ℝ) - (projIcc a b hab y : ℝ)| ≤ |x - y| := by
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦ by
    rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦ by
    rcases le_total u c with h1 | h1 <;> rcases le_total v c with h2 | h2
    · rw [min_eq_right h1, min_eq_right h2]
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
  simpa only [coe_projIcc] using (hmax a (min b x) (min b y)).trans (hmin b x y)

private lemma lipschitz_relVel_comp_projIcc {I : Set ℝ} {P : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (I ×ˢ univ)) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (R : ℝ) (hR : -R ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Icc a b, ∀ y₁ y₂ : ℝ,
      ‖relVel (P (θ, (projIcc (-R) R hR y₁ : ℝ))) -
        relVel (P (θ, (projIcc (-R) R hR y₂ : ℝ)))‖ ≤ K * ‖y₁ - y₂‖ := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hP_cd : ContDiffOn ℝ 1 P (Icc a b ×ˢ univ) := hP.mono (prod_mono_left hsub)
  have hfd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ P (Icc a b ×ˢ univ) p (0, 1))
      (Icc a b ×ˢ univ) :=
    (hP_cd.continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hfd_cont.mono (prod_mono_right (subset_univ _)))
  refine ⟨max M 0, le_max_right M 0, fun θ hθ y₁ y₂ ↦ ?_⟩
  let u₁ : ℝ := projIcc (-R) R hR y₁
  let u₂ : ℝ := projIcc (-R) R hR y₂
  have hder : ∀ y ∈ Icc (-R) R, HasDerivWithinAt (fun r ↦ P (θ, r))
      (fderivWithin ℝ P (Icc a b ×ˢ univ) (θ, y) (0, 1)) (Icc (-R) R) y := fun y _ ↦ by
    have hfd := (hP_cd.differentiableOn one_ne_zero (θ, y) ⟨hθ, mem_univ y⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun r : ℝ ↦ (θ, r)) (0, 1) (Icc (-R) R) y :=
      (HasDerivAt.prodMk (hasDerivAt_const y θ) (hasDerivAt_id y)).hasDerivWithinAt
    exact hfd.comp_hasDerivWithinAt y hline fun r _ ↦ ⟨hθ, mem_univ r⟩
  have hP_lip : ‖P (θ, u₁) - P (θ, u₂)‖ ≤ max M 0 * ‖u₁ - u₂‖ :=
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun y hy ↦ (hM (θ, y) ⟨hθ, hy⟩).trans (le_max_left M 0))
      (projIcc (-R) R hR y₂).2 (projIcc (-R) R hR y₁).2
  calc ‖relVel (P (θ, u₁)) - relVel (P (θ, u₂))‖
    _ ≤ ‖P (θ, u₁) - P (θ, u₂)‖ := norm_relVel_sub_le _ _
    _ ≤ max M 0 * ‖u₁ - u₂‖ := hP_lip
    _ ≤ max M 0 * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using abs_projIcc_sub_le hR y₁ y₂) (le_max_right M 0)

private lemma exists_local_charCurve_on_Icc {I : Set ℝ} {P : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (I ×ˢ univ)) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hab : a < b) (hsub : Icc a b ⊆ I) (ρ₀ : ℝ) :
    ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc a b) ∧ γ 0 = ρ₀ ∧
      ∀ θ ∈ Ioo a b, HasDerivAt γ (relVel (P (θ, γ θ))) θ := by
  let R : ℝ := |ρ₀| + (b - a) + 1
  have hR : -R ≤ R := by linarith [abs_nonneg ρ₀, hab.le]
  let F : ℝ → ℝ → ℝ := fun θ y ↦ relVel (P (θ, (projIcc (-R) R hR y : ℝ)))
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ) := by
    have hproj : Continuous (fun p : ℝ × ℝ ↦ (p.1, (projIcc (-R) R hR p.2 : ℝ))) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp (continuous_projIcc (h := hR))).comp
        continuous_snd)
    have hP_cont : ContinuousOn (fun p : ℝ × ℝ ↦ P (p.1, (projIcc (-R) R hR p.2 : ℝ)))
        (Icc a b ×ˢ univ) :=
      (hP.mono (prod_mono_left hsub)).continuousOn.comp hproj.continuousOn
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    exact contDiff_relVel.continuous.comp_continuousOn hP_cont
  obtain ⟨K, _, hF_lip⟩ := lipschitz_relVel_comp_projIcc hP hab hsub R hR
  let γ : ℝ → ℝ := ODE.nonautFlow F a b 0 ρ₀
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    ODE.continuousOn_nonautFlow h0 hF_cont (fun τ hτ x y ↦ hF_lip τ hτ x y) ρ₀
  have hγ_init : γ 0 = ρ₀ := ODE.nonautFlow_init F h0 ρ₀
  have hγ_box : ∀ θ ∈ Icc a b, γ θ ∈ Icc (-R) R := fun θ hθ ↦ by
    have hint := ODE.nonautFlow_eq_integral h0 hF_cont (fun τ hτ x y ↦ hF_lip τ hτ x y) ρ₀ hθ
    have hsub_le : |γ θ - ρ₀| ≤ |θ| := by
      dsimp only [γ]
      rw [hint, add_sub_cancel_left]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
        (C := (1 : ℝ)) (f := fun s ↦ F s (ODE.nonautFlow F a b 0 ρ₀ s)) fun s _ ↦ by
          simpa only [Real.norm_eq_abs] using abs_relVel_le_one _
      simpa only [Real.norm_eq_abs, one_mul, sub_zero] using hle
    have hθ_abs : |θ| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, h0.1, h0.2]
    have hγ_abs : |γ θ| ≤ |ρ₀| + (b - a) := by
      calc |γ θ| = |(γ θ - ρ₀) + ρ₀| := by ring_nf
        _ ≤ |γ θ - ρ₀| + |ρ₀| := abs_add_le _ _
        _ ≤ (b - a) + |ρ₀| := add_le_add (hsub_le.trans hθ_abs) le_rfl
        _ = |ρ₀| + (b - a) := add_comm _ _
    rw [mem_Icc, ← abs_le]
    linarith
  refine ⟨γ, hγ_cont, hγ_init, fun θ hθ ↦ ?_⟩
  have hd := ODE.hasDerivAt_nonautFlow h0 hF_cont (fun τ hτ x y ↦ hF_lip τ hτ x y) ρ₀ hθ
  have heq : F θ (γ θ) = relVel (P (θ, γ θ)) := by
    dsimp only [F]
    rw [projIcc_of_mem hR (hγ_box θ (Ioo_subset_Icc_self hθ))]
  rwa [heq] at hd

private lemma eulerian_tracking_on_Icc {I : Set ℝ} {P E : ℝ × ℝ → ℝ}
    (hsol : IsColdPlasma1DSolOn I P E) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hsub : Icc a b ⊆ I) {γ : ℝ → ℝ} {ρ₀ : ℝ}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ 0 = ρ₀)
    (hγ_deriv : ∀ θ ∈ Ioo a b, HasDerivAt γ (relVel (P (θ, γ θ))) θ)
    {θ : ℝ} (hθ : θ ∈ Icc a b) :
    P (θ, γ θ) = charPPt (P (0, ρ₀)) (E (0, ρ₀)) θ ∧
      E (θ, γ θ) = charEPt (P (0, ρ₀)) (E (0, ρ₀)) θ ∧
      γ θ = charRhoPt (P (0, ρ₀)) (E (0, ρ₀)) ρ₀ θ := by
  obtain ⟨hP_cd, hE_cd, hpde⟩ := (isColdPlasma1DSolOn_iff.mp hsol)
  have hIoo_sub : Ioo a b ×ˢ (univ : Set ℝ) ⊆ I ×ˢ univ :=
    prod_mono_left (Ioo_subset_Icc_self.trans hsub)
  have hP_open : ContDiffOn ℝ 1 P (Ioo a b ×ˢ univ) := hP_cd.mono hIoo_sub
  have hE_open : ContDiffOn ℝ 1 E (Ioo a b ×ˢ univ) := hE_cd.mono hIoo_sub
  have hΩ_open : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  let ψ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (P (s, γ s), E (s, γ s), γ s)
  have hψ_cont : ContinuousOn ψ (Icc a b) := by
    have hpair : ContinuousOn (fun s ↦ (s, γ s)) (Icc a b) := continuousOn_id.prodMk hγ_cont
    have hmaps : MapsTo (fun s ↦ (s, γ s)) (Icc a b) (I ×ˢ univ) :=
      fun s hs ↦ ⟨hsub hs, mem_univ _⟩
    exact (hP_cd.continuousOn.comp hpair hmaps).prodMk
      ((hE_cd.continuousOn.comp hpair hmaps).prodMk hγ_cont)
  have hψ_init : ψ 0 = (P (0, ρ₀), E (0, ρ₀), ρ₀) := by simp [ψ, hγ_init]
  have hψ_deriv : ∀ s ∈ Ioo a b, HasDerivAt ψ (charRHS s (ψ s)) s := fun s hs ↦ by
    have hsI : s ∈ I := hsub (Ioo_subset_Icc_self hs)
    obtain ⟨_, _, _, _, hmom, hamp⟩ := hpde s hsI (γ s)
    have hP_d := hasDerivAt_comp_graph_real hΩ_open hP_open (z := s) (y := γ)
      ⟨hs, mem_univ _⟩ (hγ_deriv s hs)
    have hE_d := hasDerivAt_comp_graph_real hΩ_open hE_open (z := s) (y := γ)
      ⟨hs, mem_univ _⟩ (hγ_deriv s hs)
    have hP_rhs : partialFst P (s, γ s) + partialSnd P (s, γ s) * relVel (P (s, γ s)) =
        -E (s, γ s) := by rw [partialFst_def, partialSnd_def]; linarith
    have hE_rhs : partialFst E (s, γ s) + partialSnd E (s, γ s) * relVel (P (s, γ s)) =
        relVel (P (s, γ s)) := by rw [partialFst_def, partialSnd_def]; linarith
    rw [hP_rhs] at hP_d; rw [hE_rhs] at hE_d
    have hprod := HasDerivAt.prodMk hP_d (HasDerivAt.prodMk hE_d (hγ_deriv s hs))
    rwa [← charRHS_apply s (P (s, γ s)) (E (s, γ s)) (γ s)] at hprod
  have heq := ODE.eq_nonautFlow_of_hasDerivAt h0 continuous_uncurry_charRHS.continuousOn
    (fun τ _ ↦ norm_charRHS_sub_le τ) hψ_cont hψ_init hψ_deriv hθ
  rw [← ODE.nonautFlowGlobal_eq_nonautFlow h0 hθ continuous_uncurry_charRHS.continuousOn
    (fun τ _ ↦ norm_charRHS_sub_le τ), ← charStatePt_def, charStatePt_eq] at heq
  refine ⟨congr_arg Prod.fst heq, congr_arg (fun z ↦ z.2.1) heq, ?_⟩
  have h3 := congr_arg (fun z ↦ z.2.2) heq
  rwa [← charRhoPt_eq_add] at h3

theorem eulerian_tracking_of_hasDerivWithinAt {I : Set ℝ} (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DSolOn I P E) {γ : ℝ → ℝ} {ρ₀ : ℝ}
    (hγ_init : γ 0 = ρ₀) (hγ_deriv : ∀ θ ∈ I, HasDerivWithinAt γ (relVel (P (θ, γ θ))) I θ)
    {θ : ℝ} (hθ : θ ∈ I) :
    P (θ, γ θ) = charPPt (P (0, ρ₀)) (E (0, ρ₀)) θ ∧
      E (θ, γ θ) = charEPt (P (0, ρ₀)) (E (0, ρ₀)) θ ∧
      γ θ = charRhoPt (P (0, ρ₀)) (E (0, ρ₀)) ρ₀ θ := by
  by_cases hθ0 : θ = 0
  · subst hθ0; simp [hγ_init]
  · let a := min (0 : ℝ) θ
    let b := max (0 : ℝ) θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    have hsub : Icc a b ⊆ I := hIc.ordConnected.uIcc_subset h0 hθ
    have hcont : ContinuousOn γ (Icc a b) := fun s hs ↦
      ((hγ_deriv s (hsub hs)).continuousWithinAt).mono hsub
    have hderiv : ∀ s ∈ Ioo a b, HasDerivAt γ (relVel (P (s, γ s))) s := fun s hs ↦
      (hγ_deriv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Ioo_subset_Icc_self.trans hsub))
    exact eulerian_tracking_on_Icc hsol h0_ab hsub hcont hγ_init hderiv hθ_ab

theorem eulerian_tracking_of_isColdPlasma1DSolOn {I : Set ℝ} (hIc : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DSolOn I P E)
    {θ : ℝ} (hθ : θ ∈ I) (ρ₀ : ℝ) :
    P (θ, charRhoPt (P (0, ρ₀)) (E (0, ρ₀)) ρ₀ θ) = charPPt (P (0, ρ₀)) (E (0, ρ₀)) θ ∧
      E (θ, charRhoPt (P (0, ρ₀)) (E (0, ρ₀)) ρ₀ θ) = charEPt (P (0, ρ₀)) (E (0, ρ₀)) θ := by
  by_cases hθ0 : θ = 0
  · subst hθ0; simp
  · let a := min (0 : ℝ) θ
    let b := max (0 : ℝ) θ
    have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hθ_ab : θ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    have hab : a < b := min_lt_max.mpr (Ne.symm hθ0)
    have hsub : Icc a b ⊆ I := hIc.ordConnected.uIcc_subset h0 hθ
    obtain ⟨γ, hγ_cont, hγ_init, hγ_deriv⟩ :=
      exists_local_charCurve_on_Icc (isColdPlasma1DSolOn_iff.mp hsol).1 h0_ab hab hsub ρ₀
    obtain ⟨hP_eq, hE_eq, hγ_eq⟩ :=
      eulerian_tracking_on_Icc hsol h0_ab hsub hγ_cont hγ_init hγ_deriv hθ_ab
    rw [← hγ_eq]
    exact ⟨hP_eq, hE_eq⟩

theorem exists_charCurve_of_isColdPlasma1DSolOn {I : Set ℝ} (hIc : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DSolOn I P E) (ρ₀ : ℝ) :
    ∃ γ : ℝ → ℝ, γ 0 = ρ₀ ∧
      ∀ θ ∈ I, HasDerivWithinAt γ (relVel (P (θ, γ θ))) I θ := by
  refine ⟨charRhoPt (P (0, ρ₀)) (E (0, ρ₀)) ρ₀, charRhoPt_zero _ _ _, fun θ hθ ↦ ?_⟩
  have hP_eq := (eulerian_tracking_of_isColdPlasma1DSolOn hIc h0 hsol hθ ρ₀).1
  have hd := (hasDerivAt_charRhoPt (P (0, ρ₀)) (E (0, ρ₀)) ρ₀ θ).hasDerivWithinAt (s := I)
  rwa [← hP_eq] at hd

theorem eulerian_tracking_of_isColdPlasma1DCauchySolOn {I : Set ℝ} (hIc : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {P₀ E₀ : ℝ → ℝ} {P E : ℝ × ℝ → ℝ}
    (hsol : IsColdPlasma1DCauchySolOn I P₀ E₀ P E) {θ : ℝ} (hθ : θ ∈ I) (ρ₀ : ℝ) :
    P (θ, charRho P₀ E₀ θ ρ₀) = charP P₀ E₀ θ ρ₀ ∧
      E (θ, charRho P₀ E₀ θ ρ₀) = charE P₀ E₀ θ ρ₀ := by
  obtain ⟨hsol1, hinit⟩ := isColdPlasma1DCauchySolOn_iff.mp hsol
  have h := eulerian_tracking_of_isColdPlasma1DSolOn hIc h0 hsol1 hθ ρ₀
  simpa only [charP_apply, charE_apply, charRho_apply, (hinit ρ₀).1, (hinit ρ₀).2] using h

theorem charPBar_eq_deriv_mul_charQ {I : Set ℝ} (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn I P₀ E₀ P E)
    {θ : ℝ} (hθ : θ ∈ I) (ρ₀ : ℝ) :
    charPBar P₀ E₀ θ ρ₀ =
      deriv (fun y ↦ P (θ, y)) (charRho P₀ E₀ θ ρ₀) * charQ P₀ E₀ θ ρ₀ := by
  have hsol1 := (isColdPlasma1DCauchySolOn_iff.mp hsol).1
  have hPy : DifferentiableAt ℝ (fun y ↦ P (θ, y)) (charRho P₀ E₀ θ ρ₀) :=
    ((isColdPlasma1DSolOn_iff.mp hsol1).2.2 θ hθ (charRho P₀ E₀ θ ρ₀)).2.1
  have hRho : DifferentiableAt ℝ (fun r ↦ charRho P₀ E₀ θ r) ρ₀ :=
    ((contDiff_charRho hP₀ hE₀).differentiable_one (θ, ρ₀)).comp ρ₀
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  have heq : (fun r ↦ charP P₀ E₀ θ r) = fun r ↦ P (θ, charRho P₀ E₀ θ r) := by
    ext r; exact (eulerian_tracking_of_isColdPlasma1DCauchySolOn hIc h0 hsol hθ r).1.symm
  rw [charPBar_apply, charQ_apply, heq]
  exact (hPy.hasDerivAt.comp ρ₀ hRho.hasDerivAt).deriv

theorem charEBar_eq_deriv_mul_charQ {I : Set ℝ} (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn I P₀ E₀ P E)
    {θ : ℝ} (hθ : θ ∈ I) (ρ₀ : ℝ) :
    charEBar P₀ E₀ θ ρ₀ =
      deriv (fun y ↦ E (θ, y)) (charRho P₀ E₀ θ ρ₀) * charQ P₀ E₀ θ ρ₀ := by
  have hsol1 := (isColdPlasma1DCauchySolOn_iff.mp hsol).1
  have hEy : DifferentiableAt ℝ (fun y ↦ E (θ, y)) (charRho P₀ E₀ θ ρ₀) :=
    ((isColdPlasma1DSolOn_iff.mp hsol1).2.2 θ hθ (charRho P₀ E₀ θ ρ₀)).2.2.2.1
  have hRho : DifferentiableAt ℝ (fun r ↦ charRho P₀ E₀ θ r) ρ₀ :=
    ((contDiff_charRho hP₀ hE₀).differentiable_one (θ, ρ₀)).comp ρ₀
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  have heq : (fun r ↦ charE P₀ E₀ θ r) = fun r ↦ E (θ, charRho P₀ E₀ θ r) := by
    ext r; exact (eulerian_tracking_of_isColdPlasma1DCauchySolOn hIc h0 hsol hθ r).2.symm
  rw [charEBar_apply, charQ_apply, heq]
  exact (hEy.hasDerivAt.comp ρ₀ hRho.hasDerivAt).deriv

theorem charQ_ne_zero_of_isColdPlasma1DCauchySolOn {I : Set ℝ} (hIc : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn I P₀ E₀ P E)
    {θ : ℝ} (hθ : θ ∈ I) (ρ₀ : ℝ) :
    charQ P₀ E₀ θ ρ₀ ≠ 0 := by
  intro hq0
  have hp0 : charPBar P₀ E₀ θ ρ₀ = 0 := by
    rw [charPBar_eq_deriv_mul_charQ hIc h0 hP₀ hE₀ hsol hθ ρ₀, hq0, mul_zero]
  have he0 : charEBar P₀ E₀ θ ρ₀ = 0 := by
    rw [charEBar_eq_deriv_mul_charQ hIc h0 hP₀ hE₀ hsol hθ ρ₀, hq0, mul_zero]
  have hlin := isExtLinCharSolOn_iff.mp (isExtLinCharSolOn_charDeriv hP₀ hE₀ ρ₀)
  let L : ℝ → ℝ × ℝ → ℝ × ℝ := fun s x ↦ (-x.2, plasmaK (charP P₀ E₀ s ρ₀) * x.1)
  have hP_cont : Continuous (fun s ↦ charP P₀ E₀ s ρ₀) :=
    (contDiff_charP hP₀ hE₀).continuous.comp (continuous_id.prodMk continuous_const)
  have hK_cont : Continuous plasmaK := by
    have heq : plasmaK = fun P ↦ ((1 + P ^ 2) * Real.sqrt (1 + P ^ 2))⁻¹ := by
      ext P; rw [plasmaK_apply]
    have hd_cont : Continuous (fun P : ℝ ↦ (1 + P ^ 2) * Real.sqrt (1 + P ^ 2)) :=
      (continuous_const.add (continuous_id.pow 2)).mul
        (continuous_const.add (continuous_id.pow 2)).sqrt
    rw [heq]
    exact hd_cont.inv₀ fun P ↦ mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hL_cont : Continuous (Function.uncurry L) :=
    (continuous_snd.comp continuous_snd).neg.prodMk
      ((hK_cont.comp (hP_cont.comp continuous_fst)).mul (continuous_fst.comp continuous_snd))
  have hL_lip : ∀ s : ℝ, ∀ x y : ℝ × ℝ, ‖L s x - L s y‖ ≤ 1 * ‖x - y‖ := fun s x y ↦ by
    rw [one_mul]
    change max ‖-x.2 - -y.2‖ ‖plasmaK (charP P₀ E₀ s ρ₀) * x.1 -
        plasmaK (charP P₀ E₀ s ρ₀) * y.1‖ ≤ max ‖x.1 - y.1‖ ‖x.2 - y.2‖
    have h1 : ‖-x.2 - -y.2‖ = ‖x.2 - y.2‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]; congr 1; ring
    have h2 : ‖plasmaK (charP P₀ E₀ s ρ₀) * x.1 - plasmaK (charP P₀ E₀ s ρ₀) * y.1‖ ≤
        ‖x.1 - y.1‖ := by
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (plasmaK_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (plasmaK_le_one _)
    exact max_le (h1 ▸ le_max_right _ _) (h2.trans (le_max_left _ _))
  let v : ℝ → ℝ × ℝ := fun s ↦ (charPBar P₀ E₀ s ρ₀, charEBar P₀ E₀ s ρ₀)
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (L s (v s)) s := fun s ↦ by
    obtain ⟨dP, dE, -⟩ := hlin s (mem_univ s)
    exact (hasDerivWithinAt_univ.mp dP).prodMk (hasDerivWithinAt_univ.mp dE)
  have hv_cont : Continuous v :=
    continuous_iff_continuousAt.mpr fun s ↦ (hv_deriv s).continuousAt
  let a := min (0 : ℝ) θ
  let b := max (0 : ℝ) θ
  have h0_ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hθ_ab : θ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hvθ : v θ = ((0 : ℝ), (0 : ℝ)) := Prod.ext hp0 he0
  have hv_eq := ODE.eq_nonautFlow_of_hasDerivAt hθ_ab hL_cont.continuousOn (fun τ _ ↦ hL_lip τ)
    hv_cont.continuousOn hvθ (fun s _ ↦ hv_deriv s)
  have hz_eq := ODE.eq_nonautFlow_of_hasDerivAt hθ_ab hL_cont.continuousOn (fun τ _ ↦ hL_lip τ)
    (γ := fun _ ↦ (0, 0)) continuousOn_const rfl
    (fun s _ ↦ (hasDerivAt_const s ((0 : ℝ), (0 : ℝ))).congr_deriv (by simp [L, Prod.ext_iff]))
  have hp_zero : ∀ s ∈ uIcc (0 : ℝ) θ, charPBar P₀ E₀ s ρ₀ = 0 := fun s hs ↦ by
    have hs' : s ∈ Icc a b := uIcc_subset_Icc h0_ab hθ_ab hs
    exact congr_arg Prod.fst ((hv_eq hs').trans (hz_eq hs').symm)
  have hq_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ charQ P₀ E₀ r ρ₀)
      (plasmaK (charP P₀ E₀ s ρ₀) * charPBar P₀ E₀ s ρ₀) s := fun s ↦
    hasDerivWithinAt_univ.mp (hlin s (mem_univ s)).2.2
  have hint : IntervalIntegrable (fun s ↦ plasmaK (charP P₀ E₀ s ρ₀) * charPBar P₀ E₀ s ρ₀)
      volume 0 θ :=
    ((hK_cont.comp hP_cont).mul (continuous_fst.comp hv_cont)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hq_deriv s) hint
  have hint0 : ∫ s in (0 : ℝ)..θ, plasmaK (charP P₀ E₀ s ρ₀) * charPBar P₀ E₀ s ρ₀ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      fun s hs ↦ by rw [hp_zero s hs, mul_zero], intervalIntegral.integral_zero]
  rw [hint0, hq0, charQ_zero] at hftc
  linarith

theorem charQ_pos_of_isColdPlasma1DCauchySolOn {I : Set ℝ} (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn I P₀ E₀ P E)
    {θ : ℝ} (hθ : θ ∈ I) (ρ₀ : ℝ) :
    0 < charQ P₀ E₀ θ ρ₀ := by
  by_contra! hle
  have hlin := isExtLinCharSolOn_iff.mp (isExtLinCharSolOn_charDeriv hP₀ hE₀ ρ₀)
  have hq_cont : Continuous (fun s ↦ charQ P₀ E₀ s ρ₀) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivWithinAt_univ.mp (hlin s (mem_univ s)).2.2).continuousAt
  obtain ⟨s, hs, hqs⟩ := isPreconnected_uIcc.intermediate_value₂ (a := θ) (b := (0 : ℝ))
    right_mem_uIcc left_mem_uIcc hq_cont.continuousOn continuousOn_const hle (by simp)
  exact charQ_ne_zero_of_isColdPlasma1DCauchySolOn hIc h0 hP₀ hE₀ hsol
    (hIc.ordConnected.uIcc_subset h0 hθ hs) ρ₀ hqs

theorem charQ_pos_of_isColdPlasma1DCauchySolOn_Icc {T : ℝ} (hT : 0 ≤ T)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    {P E : ℝ × ℝ → ℝ} (hsol : IsColdPlasma1DCauchySolOn (Icc 0 T) P₀ E₀ P E)
    {θ : ℝ} (hθ : θ ∈ Icc 0 T) (ρ₀ : ℝ) :
    0 < charQ P₀ E₀ θ ρ₀ :=
  charQ_pos_of_isColdPlasma1DCauchySolOn (convex_Icc 0 T) (left_mem_Icc.mpr hT)
    hP₀ hE₀ hsol hθ ρ₀

end

end

end Papers.arxiv_2510_16613
