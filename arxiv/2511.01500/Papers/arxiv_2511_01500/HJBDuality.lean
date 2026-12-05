module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2511_01500.HJBOperator
public import Papers.arxiv_2511_01500.HJBFixedPoint

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Optimal Feedback Control $\alpha[\lambda]$, Characteristic HJB, and Verification

This module constructs the dual optimal feedback control and establishes the smooth HJB
verification theorem for the mean-field PDMP control problem in
`main.tex` (under standard Lean axioms):

1. **Optimal feedback control $\alpha[\lambda]$ (`\eqref{e:alpha}`, lines 292–297)**: constructs
   `dualOptControl h lam` in `ControlMap I T`, proves admissibility
   `dualOptControl_mem_admissibleControlSet`, and establishes uniform $L^2([0, T])$ Lipschitz
   continuity (`exists_lipschitz_dualOptControl`, `norm_dualOptControl_sub_le`).
2. **Characteristic HJB equation**: proves the dynamic programming segment identity
   `hjbValueFn_char_seg` along characteristic curves `charFlow`, and derives the almost-everywhere
   directional derivative `ae_hasDerivAt_hjbValueFn_along_charFlow`.
3. **Fenchel–Young verification**: proves pointwise jump-rate optimality
   `hjb_pointwise_jump_fenchel_ge` / `hjb_pointwise_jump_fenchel_eq`, and the smooth HJB PDE
   verification inequality `hjb_smooth_verification_ge` with exact equality at
   `dualOptControl h lam` (`hjb_smooth_verification_eq_dualOptControl`).

## Source correspondence

- `main.tex`, Section III.D (`\label{s:Prob}`, lines 292–311):
  optimal feedback control `\eqref{e:alpha}` and HJB verification.

## Formalization Notes

- In `\eqref{e:alpha}` (line 295), `\alpha[\lambda]` denotes the controlled jump intensity
  `H'(\varphi_i - \varphi_j)` for `j ≠ i` (and `0` on the diagonal `j = i`), without adding
  `\hat{\alpha}_j`, so the total PDMP intensity is `dualOptControl h lam + αHat`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 3. Optimal Feedback Control $\alpha[\lambda]$, Characteristic HJB, and Verification -/

section OptimalControlAndVerification

/-- Optimal feedback jump-intensity control `α[λ] ∈ ControlMap I T` (`\eqref{e:alpha}`,
lines 292–297): off the diagonal (`j ≠ i`),
`α[λ]_j(t, i, θ) = H'(φ[λ](t, i, θ) - φ[λ](t, j, θ))`, and on the diagonal (`j = i`),
`α[λ]_i(t, i, θ) = 0`, so the total PDMP transition intensity is `dualOptControl h lam + αHat`. -/
noncomputable def dualOptControl {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) : ControlMap I T :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun q : Set.Icc (0 : ℝ) T × ℝ ↦ fun i j : I ↦
      if j = i then 0
      else jumpOptRate l
        (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 i q.2 -
          extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 j q.2), by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      by_cases hji : j = i
      · simp [hji, continuous_const]
      · simp only [hji, ↓reduceIte]
        have hrate_cont : Continuous (jumpOptRate l) :=
          Metric.continuous_iff.2 fun x ε hε ↦ by
            have hμ := h.jumpCost.pos_mu
            refine ⟨μ_l * ε, mul_pos hμ hε, fun y hy ↦ ?_⟩
            rw [Real.dist_eq] at hy ⊢
            calc |jumpOptRate l y - jumpOptRate l x|
                ≤ (1 / μ_l) * |y - x| := lipschitz_jumpOptRate h.jumpCost y x
              _ < (1 / μ_l) * (μ_l * ε) := mul_lt_mul_of_pos_left hy (one_div_pos.2 hμ)
              _ = ε := by field_simp [hμ.ne']
        have harg : Continuous (fun q : Set.Icc (0 : ℝ) T × ℝ ↦ ((q.1 : ℝ), q.2)) :=
          (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
        exact hrate_cont.comp
          (((continuous_extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) i).comp harg).sub
            ((continuous_extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) j).comp harg))⟩
    (2 * jumpOptRate l (2 * ‖hjbValueFn h lam‖))
    (fun q₁ q₂ ↦ by
      set B : ℝ := jumpOptRate l (2 * ‖hjbValueFn h lam‖)
      have hB_nn : 0 ≤ B := jumpOptRate_nonneg h.jumpCost _
      have hentry : ∀ (q : Set.Icc (0 : ℝ) T × ℝ) (i j : I),
          0 ≤ (if j = i then (0 : ℝ)
            else jumpOptRate l
              (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 i q.2 -
                extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 j q.2)) ∧
            (if j = i then (0 : ℝ)
              else jumpOptRate l
                (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 i q.2 -
                  extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 j q.2)) ≤ B := by
        intro q i j
        split_ifs
        · exact ⟨le_rfl, hB_nn⟩
        · refine ⟨jumpOptRate_nonneg h.jumpCost _, monotone_jumpOptRate h.jumpCost ?_⟩
          have h1 := ContinuousMap.norm_coe_le_norm (hjbValueFn h lam)
            ⟨Set.projIcc 0 T h.nonneg_T q.1, equivDiscreteIdx I i,
              Set.projIcc θ₀ θ₁ h.theta_le q.2⟩
          have h2 := ContinuousMap.norm_coe_le_norm (hjbValueFn h lam)
            ⟨Set.projIcc 0 T h.nonneg_T q.1, equivDiscreteIdx I j,
              Set.projIcc θ₀ θ₁ h.theta_le q.2⟩
          simp only [Real.norm_eq_abs] at h1 h2
          simp only [extendHJBValue_def]
          linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
      rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [dist_pi_le_iff (by positivity)]
      intro j
      rw [Real.dist_eq]
      simp only [ContinuousMap.coe_mk]
      rw [abs_le]
      have h1 := hentry q₁ i j
      have h2 := hentry q₂ i j
      exact ⟨by linarith, by linarith⟩)

/-- Defining formula for `dualOptControl` at any `(q, i, j)`. -/
theorem dualOptControl_def {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (q : Set.Icc (0 : ℝ) T × ℝ) (i j : I) :
    dualOptControl h lam q i j =
      if j = i then 0
      else jumpOptRate l
        (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 i q.2 -
          extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 j q.2) := by
  rfl

@[simp, grind =]
theorem dualOptControl_apply {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam : L2Interval T) (q : Set.Icc (0 : ℝ) T × ℝ) (i j : I) :
    dualOptControl h lam q i j =
      if j = i then 0
      else jumpOptRate l
        (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 i q.2 -
          extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) q.1 j q.2) := by
  rfl

/-- Admissibility of `dualOptControl`: `dualOptControl h lam ∈ admissibleControlSet I T`. -/
theorem dualOptControl_mem_admissibleControlSet {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T) :
    dualOptControl h lam ∈ admissibleControlSet I T := by
  rw [mem_admissibleControlSet_iff]
  refine ⟨fun q i j ↦ ?_, fun q i ↦ by simp⟩
  rw [dualOptControl_apply]
  split_ifs
  · exact le_rfl
  · exact jumpOptRate_nonneg h.jumpCost _

/-- Uniform `L²([0, T])`-Lipschitz continuity of `lam ↦ dualOptControl h lam` on bounded balls. -/
theorem exists_lipschitz_dualOptControl {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) {R_lam : ℝ} (hR : 0 ≤ R_lam) :
    ∃ L_α : ℝ, 0 ≤ L_α ∧ ∀ {lam₁ lam₂ : L2Interval T},
      ‖lam₁‖ ≤ R_lam → ‖lam₂‖ ≤ R_lam →
      ‖dualOptControl h lam₁ - dualOptControl h lam₂‖ ≤ L_α * ‖lam₁ - lam₂‖ := by
  obtain ⟨C_lip, hC_nn, hlip⟩ := exists_lipschitz_hjbValueFn h hR
  have hμ := h.jumpCost.pos_mu
  refine ⟨(2 / μ_l) * C_lip, by positivity, fun {lam₁ lam₂} h₁ h₂ ↦ ?_⟩
  refine norm_controlMap_le (by positivity) fun q i j ↦ ?_
  simp only [FunLike.coe_sub, Pi.sub_apply, dualOptControl_apply]
  split_ifs with hji
  · rw [sub_self, abs_zero]; positivity
  · set pt := fun k : I ↦
      (⟨Set.projIcc 0 T h.nonneg_T q.1, equivDiscreteIdx I k,
        Set.projIcc θ₀ θ₁ h.theta_le q.2⟩ : HJBStateDomain I T θ₀ θ₁)
    set φ₁ := hjbValueFn h lam₁
    set φ₂ := hjbValueFn h lam₂
    have hd_pt : ∀ k : I, |φ₁ (pt k) - φ₂ (pt k)| ≤ ‖φ₁ - φ₂‖ := fun k ↦ by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        ContinuousMap.norm_coe_le_norm (φ₁ - φ₂) (pt k)
    have hd_diff : |(φ₁ (pt i) - φ₁ (pt j)) - (φ₂ (pt i) - φ₂ (pt j))| ≤ 2 * ‖φ₁ - φ₂‖ := by
      have htri := abs_sub_le (φ₁ (pt i) - φ₂ (pt i)) 0 (φ₁ (pt j) - φ₂ (pt j))
      simp only [sub_zero, zero_sub, abs_neg] at htri
      have hrew : (φ₁ (pt i) - φ₁ (pt j)) - (φ₂ (pt i) - φ₂ (pt j)) =
          (φ₁ (pt i) - φ₂ (pt i)) - (φ₁ (pt j) - φ₂ (pt j)) := by ring
      rw [hrew]
      linarith [hd_pt i, hd_pt j]
    calc |jumpOptRate l (φ₁ (pt i) - φ₁ (pt j)) - jumpOptRate l (φ₂ (pt i) - φ₂ (pt j))|
        ≤ (1 / μ_l) * |(φ₁ (pt i) - φ₁ (pt j)) - (φ₂ (pt i) - φ₂ (pt j))| :=
          lipschitz_jumpOptRate h.jumpCost _ _
      _ ≤ (1 / μ_l) * (2 * ‖φ₁ - φ₂‖) :=
          mul_le_mul_of_nonneg_left hd_diff (by positivity)
      _ ≤ (1 / μ_l) * (2 * (C_lip * ‖lam₁ - lam₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hlip h₁ h₂) zero_le_two) (by positivity)
      _ = ((2 / μ_l) * C_lip) * ‖lam₁ - lam₂‖ := by ring

/-- Pointwise `L²([0, T])`-Lipschitz bound
`‖dualOptControl h lam₁ - dualOptControl h lam₂‖ ≤ L_α * ‖lam₁ - lam₂‖`. -/
theorem norm_dualOptControl_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam₁ lam₂ : L2Interval T) :
    ∃ L_α : ℝ, 0 ≤ L_α ∧
      ‖dualOptControl h lam₁ - dualOptControl h lam₂‖ ≤ L_α * ‖lam₁ - lam₂‖ := by
  obtain ⟨L_α, hL, hlip⟩ := exists_lipschitz_dualOptControl h
    ((norm_nonneg lam₁).trans (le_max_left _ _))
  exact ⟨L_α, hL, hlip (le_max_left _ _) (le_max_right _ _)⟩

/-- Dynamic programming / characteristic semigroup identity along `charFlow b T i t θ`
for `hjbValueFn h lam` on `[t, s] ⊆ [0, T]`. -/
theorem hjbValueFn_char_seg {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) (hts : t ≤ s)
    (i : I) {θ : ℝ} (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    hjbValueFn h lam (hjbStatePt ht i hθ) =
      (∫ τ in t..s,
        (c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
          ∑ j ∈ Finset.univ.erase i,
            (-jumpHamiltonian l
              (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) τ i
                  (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) τ j
                  (charFlow b T i t θ τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) τ i
                    (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) τ j
                    (charFlow b T i t θ τ))))) +
        hjbValueFn h lam (hjbStatePt hs i
          (charFlow_mem_Icc h.driftField i (fun _ hr ↦ h.bdry hr i) ht hs hts hθ)) := by
  set φ := hjbValueFn h lam
  have hfp : hjbTruncOp h ‖φ‖ lam φ = φ := by
    rw [hjbTruncOp_eq_hjbIntegralOp_of_norm_le h lam le_rfl]
    exact hjbIntegralOp_hjbValueFn h lam
  rw [hjbTruncOp_char_seg h (norm_nonneg φ) lam hfp ht hs hts i hθ]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hts] at hτ
  have hτ0T : τ ∈ Set.Icc 0 T := ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
  have hx_mem : charFlow b T i t θ τ ∈ Set.Icc θ₀ θ₁ :=
    charFlow_mem_Icc h.driftField i (fun _ hr ↦ h.bdry hr i) ht hτ0T hτ.1 hθ
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  refine truncJumpHamiltonian_eq_of_abs_le l ?_
  simp only [extendHJBValue_def, Set.projIcc_of_mem h.nonneg_T hτ0T,
    Set.projIcc_of_mem h.theta_le hx_mem]
  have h1 := ContinuousMap.norm_coe_le_norm φ ⟨⟨τ, hτ0T⟩, equivDiscreteIdx I i, ⟨_, hx_mem⟩⟩
  have h2 := ContinuousMap.norm_coe_le_norm φ ⟨⟨τ, hτ0T⟩, equivDiscreteIdx I j, ⟨_, hx_mem⟩⟩
  simp only [Real.norm_eq_abs] at h1 h2
  have htri := abs_sub_le
    (φ ⟨⟨τ, hτ0T⟩, equivDiscreteIdx I i, ⟨_, hx_mem⟩⟩) 0
    (φ ⟨⟨τ, hτ0T⟩, equivDiscreteIdx I j, ⟨_, hx_mem⟩⟩)
  simp only [sub_zero, zero_sub, abs_neg] at htri
  linarith

/-- Almost-everywhere directional derivative of `hjbValueFn h lam` along characteristic curves
`τ ↦ charFlow b T i t θ τ`. -/
theorem ae_hasDerivAt_hjbValueFn_along_charFlow {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : I) {θ : ℝ} (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo t T)),
      HasDerivAt
        (fun r ↦ extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) r i
          (charFlow b T i t θ r))
        (-(c s i (charFlow b T i t θ s) + p s i (charFlow b T i t θ s) * lam s +
          ∑ j ∈ Finset.univ.erase i,
            (-jumpHamiltonian l
              (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s i
                  (charFlow b T i t θ s) -
                extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s j
                  (charFlow b T i t θ s)) -
              αHat (Set.projIcc 0 T h.nonneg_T s, charFlow b T i t θ s) i j *
                (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s i
                    (charFlow b T i t θ s) -
                  extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s j
                    (charFlow b T i t θ s))))) s := by
  set φ := hjbValueFn h lam
  let F : ℝ → ℝ := fun τ ↦
    c τ i (charFlow b T i t θ τ) + p τ i (charFlow b T i t θ τ) * lam τ +
      ∑ j ∈ Finset.univ.erase i,
        (-jumpHamiltonian l
          (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
            extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
          αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
            (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
              extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)))
  have hH_cont : Continuous (jumpHamiltonian l) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_jumpHamiltonian h.jumpCost x).continuousAt
  have hF_int : IntervalIntegrable F volume t T := by
    have hsub : Set.uIcc t T ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le h.nonneg_T]
      exact Set.uIcc_subset_Icc ht (right_mem_Icc.2 h.nonneg_T)
    refine ((intervalIntegrable_hjbMildOp h hH_cont lam φ i
      (⟨t, ht⟩, ⟨θ, hθ⟩)).mono_set hsub).congr fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le ht.2] at hτ
    have hτ0T : τ ∈ Set.Icc 0 T := ⟨ht.1.trans hτ.1.le, hτ.2⟩
    have hx_eq : (projCharFlow T h.theta_le b i t θ τ : ℝ) = charFlow b T i t θ τ :=
      projCharFlow_coe_eq h.theta_le h.driftField (fun u hu j ↦ h.bdry hu j) i
        ht hτ0T hτ.1.le hθ
    have hx_mem : charFlow b T i t θ τ ∈ Set.Icc θ₀ θ₁ :=
      charFlow_mem_Icc h.driftField i (fun u hu ↦ h.bdry hu i) ht hτ0T hτ.1.le hθ
    have hx_sub : projCharFlow T h.theta_le b i t θ τ = ⟨charFlow b T i t θ τ, hx_mem⟩ :=
      Subtype.ext hx_eq
    simp only [F, hjbJumpTerm_def, extendHJBValue_def, hx_sub,
      Set.projIcc_of_mem h.theta_le hx_mem]
  have hae_ftc := hF_int.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae_ftc] with s hs_ftc hs_mem
  have hs_u : s ∈ Set.uIcc t T := by
    rw [Set.uIcc_of_le ht.2]; exact Ioo_subset_Icc_self hs_mem
  have ht_u : t ∈ Set.uIcc t T := left_mem_uIcc
  have hd := hs_ftc hs_u t ht_u
  have hnhds : Set.Icc t T ∈ 𝓝 s := Icc_mem_nhds hs_mem.1 hs_mem.2
  have heq_ev :
      (fun r ↦ φ (hjbStatePt ht i hθ) - ∫ τ in t..r, F τ) =ᶠ[𝓝 s]
      fun r ↦ extendHJBValue h.nonneg_T h.theta_le φ r i (charFlow b T i t θ r) := by
    filter_upwards [hnhds] with r hr
    have hr0T : r ∈ Set.Icc 0 T := ⟨ht.1.trans hr.1, hr.2⟩
    have hx_r : charFlow b T i t θ r ∈ Set.Icc θ₀ θ₁ :=
      charFlow_mem_Icc h.driftField i (fun _ hu ↦ h.bdry hu i) ht hr0T hr.1 hθ
    rw [extendHJBValue_eq_of_mem h.nonneg_T h.theta_le φ hr0T i hx_r,
      hjbValueFn_char_seg h lam ht hr0T hr.1 i hθ]
    ring
  exact (hd.const_sub (φ (hjbStatePt ht i hθ))).congr_of_eventuallyEq heq_ev.symm

/-- Pointwise Fenchel–Young jump-rate optimality with strong convexity gap (`\eqref{e:alpha}`):
for any `α, αHat ∈ admissibleControlSet I T` and any state `(q, i)`, the controlled jump cost plus
transition value change dominates the HJB jump term with quadratic residual
`∑_{j ≠ i} (μ_l / 2) * (α q i j - dualOptControl h lam q i j) ^ 2`. -/
theorem hjb_pointwise_jump_fenchel_ge {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    (q : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
    let φExt := extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam)
    (∑ j ∈ Finset.univ.erase i,
      (-jumpHamiltonian l (φExt q.1 i q.2 - φExt q.1 j q.2) -
        αHat q i j * (φExt q.1 i q.2 - φExt q.1 j q.2))) +
      ∑ j ∈ Finset.univ.erase i,
        (μ_l / 2) * (α q i j - dualOptControl h lam q i j) ^ 2 ≤
    (∑ j : I, l (α q i j)) +
      ∑ j : I, (α q i j + αHat q i j) * (φExt q.1 j q.2 - φExt q.1 i q.2) := by
  intro φExt
  rw [← Finset.add_sum_erase _ (fun j ↦ l (α q i j)) (Finset.mem_univ i),
    controlMap_diag hα q i, h.jumpCost.apply_zero, zero_add,
    ← Finset.add_sum_erase _
      (fun j ↦ (α q i j + αHat q i j) * (φExt q.1 j q.2 - φExt q.1 i q.2)) (Finset.mem_univ i),
    sub_self, mul_zero, zero_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.1 hj).1
  have hopt_eq : dualOptControl h lam q i j = jumpOptRate l (φExt q.1 i q.2 - φExt q.1 j q.2) := by
    simp [dualOptControl_apply, hji, φExt]
  rw [hopt_eq]
  set x : ℝ := φExt q.1 i q.2 - φExt q.1 j q.2
  have hfy := jumpCost_sub_mul_add_jumpHamiltonian_ge h.jumpCost
    (controlMap_nonneg hα q i j) (x := φExt q.1 i q.2 - φExt q.1 j q.2)
  have hfy' : μ_l / 2 * (α q i j - jumpOptRate l x) ^ 2 ≤
      l (α q i j) - x * α q i j + jumpHamiltonian l x := hfy
  have halg : (α q i j + αHat q i j) * (φExt q.1 j q.2 - φExt q.1 i q.2) =
      -(x * α q i j) - αHat q i j * x := by
    simp only [x]; ring
  change -jumpHamiltonian l x - αHat q i j * x + μ_l / 2 * (α q i j - jumpOptRate l x) ^ 2 ≤
    l (α q i j) + (α q i j + αHat q i j) * (φExt q.1 j q.2 - φExt q.1 i q.2)
  rw [halg]
  linarith [hfy']

/-- Pointwise Fenchel–Young jump-rate equality at `α = dualOptControl h lam` (`\eqref{e:alpha}`). -/
theorem hjb_pointwise_jump_fenchel_eq {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    (q : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
    let φExt := extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam)
    (∑ j : I, l (dualOptControl h lam q i j)) +
      ∑ j : I, (dualOptControl h lam q i j + αHat q i j) *
        (φExt q.1 j q.2 - φExt q.1 i q.2) =
    ∑ j ∈ Finset.univ.erase i,
      (-jumpHamiltonian l (φExt q.1 i q.2 - φExt q.1 j q.2) -
        αHat q i j * (φExt q.1 i q.2 - φExt q.1 j q.2)) := by
  intro φExt
  have hα := dualOptControl_mem_admissibleControlSet h lam
  rw [← Finset.add_sum_erase _ (fun j ↦ l (dualOptControl h lam q i j)) (Finset.mem_univ i),
    controlMap_diag hα q i, h.jumpCost.apply_zero, zero_add,
    ← Finset.add_sum_erase _
      (fun j ↦ (dualOptControl h lam q i j + αHat q i j) * (φExt q.1 j q.2 - φExt q.1 i q.2))
      (Finset.mem_univ i),
    sub_self, mul_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.1 hj).1
  have hopt_eq : dualOptControl h lam q i j = jumpOptRate l (φExt q.1 i q.2 - φExt q.1 j q.2) := by
    simp [dualOptControl_apply, hji, φExt]
  rw [hopt_eq]
  set x : ℝ := φExt q.1 i q.2 - φExt q.1 j q.2
  have hH : jumpHamiltonian l x = jumpOptRate l x * x - l (jumpOptRate l x) :=
    jumpHamiltonian_eq_mul_sub h.jumpCost x
  have halg : (jumpOptRate l x + αHat q i j) * (φExt q.1 j q.2 - φExt q.1 i q.2) =
      -(jumpOptRate l x * x) - αHat q i j * x := by
    simp only [x]; ring
  change l (jumpOptRate l x) + (jumpOptRate l x + αHat q i j) * (φExt q.1 j q.2 - φExt q.1 i q.2) =
    -jumpHamiltonian l x - αHat q i j * x
  rw [halg, hH]
  ring

/-- Smooth HJB PDE verification inequality along an arbitrary admissible control `α`:
if a `C¹` test function `ψ` agrees with `hjbValueFn h lam` and solves the HJB PDE on
`[0, T] × I × [θ₀, θ₁]`, then the controlled generator plus running cost dominates the
strong-convexity quadratic gap `(μ_l / 2) * ‖α - dualOptControl h lam‖²`. -/
theorem hjb_smooth_verification_ge {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {ψ : ℝ → I → ℝ → ℝ}
    (hψ_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (k : I) (θ : ℝ) (hθ : θ ∈ Set.Icc θ₀ θ₁),
      ψ t k θ = hjbValueFn h lam (hjbStatePt ht k hθ))
    (hψ_pde : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ (i : I) (θ : ℝ), θ ∈ Set.Icc θ₀ θ₁ →
        deriv (fun r ↦ ψ r i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
          (c t i θ + p t i θ * lam t +
            ∑ j ∈ Finset.univ.erase i,
              (-jumpHamiltonian l (ψ t i θ - ψ t j θ) -
                αHat (Set.projIcc 0 T h.nonneg_T t, θ) i j * (ψ t i θ - ψ t j θ))) = 0)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    (i : I) (θ : ℝ) (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      0 ≤ (deriv (fun r ↦ ψ r i θ) s + b s i θ * deriv (fun x ↦ ψ s i x) θ +
            ∑ j : I, (α (Set.projIcc 0 T h.nonneg_T s, θ) i j +
              αHat (Set.projIcc 0 T h.nonneg_T s, θ) i j) * (ψ s j θ - ψ s i θ)) +
          (c s i θ + p s i θ * lam s +
            ∑ j : I, l (α (Set.projIcc 0 T h.nonneg_T s, θ) i j)) -
          ∑ j ∈ Finset.univ.erase i,
            (μ_l / 2) * (α (Set.projIcc 0 T h.nonneg_T s, θ) i j -
              dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, θ) i j) ^ 2 := by
  filter_upwards [hψ_pde, ae_restrict_mem measurableSet_Icc] with s hs_pde hs_mem
  have hpde := hs_pde i θ hθ
  have hproj : Set.projIcc 0 T h.nonneg_T s = ⟨s, hs_mem⟩ := Set.projIcc_of_mem h.nonneg_T hs_mem
  have hfy := hjb_pointwise_jump_fenchel_ge h lam hα (⟨s, hs_mem⟩, θ) i
  have hφ_eq : ∀ k : I,
      extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s k θ = ψ s k θ := fun k ↦ by
    rw [extendHJBValue_eq_of_mem h.nonneg_T h.theta_le _ hs_mem k hθ, hψ_eq s hs_mem k θ hθ]
  dsimp only at hfy
  simp only [hφ_eq] at hfy
  rw [hproj] at hpde ⊢
  linarith

/-- Smooth HJB PDE verification equality at `α = dualOptControl h lam`. -/
theorem hjb_smooth_verification_eq_dualOptControl {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {ψ : ℝ → I → ℝ → ℝ}
    (hψ_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (k : I) (θ : ℝ) (hθ : θ ∈ Set.Icc θ₀ θ₁),
      ψ t k θ = hjbValueFn h lam (hjbStatePt ht k hθ))
    (hψ_pde : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ (i : I) (θ : ℝ), θ ∈ Set.Icc θ₀ θ₁ →
        deriv (fun r ↦ ψ r i θ) t + b t i θ * deriv (fun x ↦ ψ t i x) θ +
          (c t i θ + p t i θ * lam t +
            ∑ j ∈ Finset.univ.erase i,
              (-jumpHamiltonian l (ψ t i θ - ψ t j θ) -
                αHat (Set.projIcc 0 T h.nonneg_T t, θ) i j * (ψ t i θ - ψ t j θ))) = 0)
    (i : I) (θ : ℝ) (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      (deriv (fun r ↦ ψ r i θ) s + b s i θ * deriv (fun x ↦ ψ s i x) θ +
        ∑ j : I, (dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, θ) i j +
          αHat (Set.projIcc 0 T h.nonneg_T s, θ) i j) * (ψ s j θ - ψ s i θ)) +
      (c s i θ + p s i θ * lam s +
        ∑ j : I, l (dualOptControl h lam (Set.projIcc 0 T h.nonneg_T s, θ) i j)) = 0 := by
  filter_upwards [hψ_pde, ae_restrict_mem measurableSet_Icc] with s hs_pde hs_mem
  have hpde := hs_pde i θ hθ
  have hproj : Set.projIcc 0 T h.nonneg_T s = ⟨s, hs_mem⟩ := Set.projIcc_of_mem h.nonneg_T hs_mem
  have hfy := hjb_pointwise_jump_fenchel_eq h lam (⟨s, hs_mem⟩, θ) i
  have hφ_eq : ∀ k : I,
      extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam) s k θ = ψ s k θ := fun k ↦ by
    rw [extendHJBValue_eq_of_mem h.nonneg_T h.theta_le _ hs_mem k hθ, hψ_eq s hs_mem k θ hθ]
  dsimp only at hfy
  simp only [hφ_eq] at hfy
  rw [hproj] at hpde ⊢
  linarith

end OptimalControlAndVerification

end Papers.arxiv_2511_01500.MeanFieldPDMP
