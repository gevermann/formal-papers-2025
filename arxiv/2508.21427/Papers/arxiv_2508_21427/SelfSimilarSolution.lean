module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.RankineHugoniot

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Existence, Uniqueness, and 3-Shock Root of the Self-Similar Solution

Formalization of Lai's self-similar ODE (`\eqref{GL_ODE_sys}`), local rarefaction existence and
uniqueness, global forward existence up to `θ_max > √3`, and unique 3-shock root determination
(`\eqref{vvalue}`, `\eqref{shockvalues}`) in Section 5 of Ferdinand Thein and Hendrik Ranocha,
*Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Local rarefaction existence and uniqueness**: `exists_selfSimilarRarefaction_local`.
* **Global forward existence, uniqueness, and 3-shock root**:
  `existsUnique_selfSimilarSolution_and_shockRoot`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 5
  (`lines 1196–1243`, `1349–1360`): `exists_selfSimilarRarefaction_local`,
  `existsUnique_selfSimilarSolution_and_shockRoot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped Topology

section SelfSimilarODE

private lemma selfSimilar_maximal_solution (d : ℕ) {v₀ p₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 1) (hp₀ : 0 < p₀) :
    ∃ (J : Set ℝ) (γ : ℝ → Fin 3 → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = ![0, v₀, p₀] ∧
      (∀ θ ∈ J, γ θ 0 = θ ∧ γ θ 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < γ θ 2 ∧
        0 < selfSimilarDenom θ (γ θ 1) ∧
        HasDerivAt (fun r ↦ γ r 1) (selfSimilarOdeV d θ (γ θ 1)) θ ∧
        HasDerivAt (fun r ↦ γ r 2) (selfSimilarOdeP d θ (γ θ 1) (γ θ 2)) θ) ∧
      (∀ (T : ℝ) (V₁ P₁ : ℝ → ℝ), 0 < T → V₁ 0 = v₀ → P₁ 0 = p₀ →
        (∀ θ ∈ Set.Ico 0 T, V₁ θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P₁ θ ∧
          0 < selfSimilarDenom θ (V₁ θ) ∧
          HasDerivWithinAt V₁ (selfSimilarOdeV d θ (V₁ θ)) (Set.Ici 0) θ ∧
          HasDerivWithinAt P₁ (selfSimilarOdeP d θ (V₁ θ) (P₁ θ)) (Set.Ici 0) θ) →
        Set.Ico 0 T ⊆ J ∧ Set.EqOn V₁ (fun θ ↦ γ θ 1) (Set.Ico 0 T) ∧
          Set.EqOn P₁ (fun θ ↦ γ θ 2) (Set.Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (Fin 3 → ℝ),
        IsCompact K → K ⊆ selfSimilarDomain → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  let z₀ : Fin 3 → ℝ := ![0, v₀, p₀]
  have hz₀ : z₀ ∈ selfSimilarDomain := by
    rw [mem_selfSimilarDomain]; have hv_sq : v₀ ^ 2 < 1 := by nlinarith [hv₀.1, hv₀.2]
    refine ⟨by simpa [z₀] using hv₀.1, by simpa [z₀] using hv₀.2, by simpa [z₀] using hp₀, ?_⟩
    rw [selfSimilarDenom_apply]
    simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, huniq_Ico, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_selfSimilarDomain
      (contDiffOn_selfSimilarVecField d) hz₀
  have hθ_coord : ∀ θ ∈ J, γ θ 0 = θ := fun θ hθ ↦ by
    let g : ℝ → ℝ := fun τ ↦ γ τ 0 - τ
    have hdiff : ∀ τ ∈ J, HasDerivWithinAt g 0 J τ := fun τ hτ ↦ by
      have h0 := hasDerivAt_pi.mp (hγ_sol τ hτ).2 0
      have h0val : selfSimilarVecField d (γ τ) 0 = 1 := by simp [selfSimilarVecField_apply]
      rw [h0val] at h0; simpa [g] using (h0.fun_sub (hasDerivAt_id' τ)).hasDerivWithinAt
    have hconst := hJ_ord.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun τ hτ ↦ (hdiff τ hτ).differentiableWithinAt) (fun τ hτ ↦ by
        simpa using (hdiff τ hτ).hasFDerivWithinAt.fderivWithin (hJ_open.uniqueDiffWithinAt hτ))
      hθ h0J
    have hg0 : g 0 = 0 := by simp [g, hγ0, z₀]
    dsimp [g] at hconst; linarith
  refine ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, fun θ hθ ↦ ?_, fun T V₁ P₁ hT hV₁0 hP₁0 hsol ↦ ?_,
    hescape⟩
  · have hsol_θ := hγ_sol θ hθ; have hdom := mem_selfSimilarDomain.mp hsol_θ.1
    have h0 := hθ_coord θ hθ; rw [h0] at hdom
    exact ⟨h0, ⟨hdom.1, hdom.2.1⟩, hdom.2.2.1, hdom.2.2.2,
      by simpa [selfSimilarVecField_apply, h0] using hasDerivAt_pi.mp hsol_θ.2 1,
      by simpa [selfSimilarVecField_apply, h0] using hasDerivAt_pi.mp hsol_θ.2 2⟩
  · let δ_curve : ℝ → Fin 3 → ℝ := fun θ ↦ ![θ, V₁ θ, P₁ θ]
    have hδ0 : δ_curve 0 = z₀ := by ext i; fin_cases i <;> simp [δ_curve, z₀, hV₁0, hP₁0]
    have hδ_sol : ∀ θ ∈ Set.Ico 0 T, δ_curve θ ∈ selfSimilarDomain ∧
        HasDerivWithinAt δ_curve (selfSimilarVecField d (δ_curve θ)) (Set.Ici 0) θ := by
      intro θ hθ; obtain ⟨hV_mem, hP_pos, hden, hVd, hPd⟩ := hsol θ hθ
      refine ⟨mem_selfSimilarDomain.mpr ⟨hV_mem.1, hV_mem.2, hP_pos, hden⟩, ?_⟩
      rw [hasDerivWithinAt_pi]; intro i; fin_cases i
      · simpa [δ_curve, selfSimilarVecField_apply] using (hasDerivAt_id' θ).hasDerivWithinAt
      · simpa [δ_curve, selfSimilarVecField_apply] using hVd
      · simpa [δ_curve, selfSimilarVecField_apply] using hPd
    obtain ⟨hsub, heq⟩ := huniq_Ico T δ_curve hT hδ0 hδ_sol
    exact ⟨hsub, fun θ hθ ↦ by simpa [δ_curve] using congrArg (fun f : Fin 3 → ℝ ↦ f 1) (heq hθ),
      fun θ hθ ↦ by simpa [δ_curve] using congrArg (fun f : Fin 3 → ℝ ↦ f 2) (heq hθ)⟩

/-- Local existence and uniqueness on an open interval `(a, b)` around `0` for the self-similar
expansion/rarefaction ODE `\eqref{GL_ODE_sys}` with `v₀ ∈ (0, 1)` and `0 < p₀`. -/
theorem exists_selfSimilarRarefaction_local {d : ℕ} {v₀ p₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1) (hp₀ : 0 < p₀) :
    ∃ (a b : ℝ) (V P : ℝ → ℝ),
      a < 0 ∧ 0 < b ∧ V 0 = v₀ ∧ P 0 = p₀ ∧
      (∀ θ ∈ Set.Ioo a b, V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ) ∧
        HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
        HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ) ∧
      (∀ θ ∈ Set.Ico 0 b, V θ ∈ Set.Ioo 0 1) ∧
      (∀ (T : ℝ) (V₁ P₁ : ℝ → ℝ), 0 < T → V₁ 0 = v₀ → P₁ 0 = p₀ →
        (∀ θ ∈ Set.Ico 0 T, V₁ θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P₁ θ ∧
          0 < selfSimilarDenom θ (V₁ θ) ∧
          HasDerivWithinAt V₁ (selfSimilarOdeV d θ (V₁ θ)) (Set.Ici 0) θ ∧
          HasDerivWithinAt P₁ (selfSimilarOdeP d θ (V₁ θ) (P₁ θ)) (Set.Ici 0) θ) →
        Set.EqOn V₁ V (Set.Ico 0 (min T b)) ∧ Set.EqOn P₁ P (Set.Ico 0 (min T b))) := by
  obtain ⟨J, γ, hJ_open, -, h0J, hγ0, hγ_sol, huniq, -⟩ :=
    selfSimilar_maximal_solution d ⟨by linarith [hv₀.1], hv₀.2⟩ hp₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  let V : ℝ → ℝ := fun θ ↦ γ θ 1; let P : ℝ → ℝ := fun θ ↦ γ θ 2
  obtain ⟨δ, hδ, hV_pos⟩ := Metric.continuousAt_iff.mp
    (hγ_sol 0 h0J).2.2.2.2.1.continuousAt (v₀ / 2) (half_pos hv₀.1)
  let a : ℝ := -(ε / 2); let b : ℝ := min (ε / 2) (δ / 2)
  have ha0 : a < 0 := by dsimp [a]; linarith
  have hIoo_sub : Set.Ioo a b ⊆ J := fun θ hθ ↦ hball ⟨by dsimp [a] at hθ; linarith [hθ.1],
    lt_of_lt_of_le hθ.2 (le_trans (min_le_left _ _) (by linarith))⟩
  refine ⟨a, b, V, P, ha0, lt_min (half_pos hε) (half_pos hδ), by simp [V, hγ0], by simp [P, hγ0],
    fun θ hθ ↦ (hγ_sol θ (hIoo_sub hθ)).2, fun θ hθ ↦ ?_, fun T V₁ P₁ hT hV₁0 hP₁0 hsol ↦ ?_⟩
  · have hV_near := hV_pos (show dist θ 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
      exact lt_of_lt_of_le hθ.2 (le_trans (min_le_right _ _) (by linarith)))
    rw [Real.dist_eq, show γ 0 1 = v₀ by simp [hγ0], abs_lt] at hV_near
    exact ⟨by linarith [hV_near.1], (hγ_sol θ (hIoo_sub ⟨ha0.trans_le hθ.1, hθ.2⟩)).2.1.2⟩
  · obtain ⟨-, heqV, heqP⟩ := huniq T V₁ P₁ hT hV₁0 hP₁0 hsol
    exact ⟨heqV.mono (Set.Ico_subset_Ico_right (min_le_left T b)),
      heqP.mono (Set.Ico_subset_Ico_right (min_le_left T b))⟩

private lemma selfSimilarDenom_factor (θ V : ℝ) : selfSimilarDenom θ V =
    (Real.sqrt 3 * (1 - θ * V) - (θ - V)) * (Real.sqrt 3 * (1 - θ * V) + (θ - V)) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [selfSimilarDenom_apply]; linear_combination -((1 - θ * V) ^ 2 * h3)

private lemma selfSimilarDenom_F1_zero_one {θ V : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hV0 : -1 < V) (hV1 : V < 0) : Real.sqrt 3 - 1 ≤ Real.sqrt 3 * (1 - θ * V) - (θ - V) := by
  have hs3 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [show Real.sqrt 3 * (1 - θ * V) - (θ - V) = (Real.sqrt 3 - θ) + V * (1 - Real.sqrt 3 * θ)
    by ring]
  by_cases hsign : 0 ≤ 1 - Real.sqrt 3 * θ
  · nlinarith [show (Real.sqrt 3 - 1) * (1 + θ) ≤ (Real.sqrt 3 - θ) + V * (1 - Real.sqrt 3 * θ)
      by nlinarith]
  · linarith [mul_pos_of_neg_of_neg hV1 (lt_of_not_ge hsign)]

private lemma selfSimilarDenom_lower_zero_one {θ V : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hV0 : -1 < V) (hV1 : V < 0) : 3 - Real.sqrt 3 ≤ selfSimilarDenom θ V := by
  have hs3 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hF1 := selfSimilarDenom_F1_zero_one hθ0 hθ1 hV0 hV1
  have hF2 : Real.sqrt 3 ≤ Real.sqrt 3 * (1 - θ * V) + (θ - V) := by
    nlinarith [mul_nonneg hθ0 (le_of_lt (neg_pos.mpr hV1))]
  have hprod : (Real.sqrt 3 - 1) * Real.sqrt 3 ≤ selfSimilarDenom θ V := by
    rw [selfSimilarDenom_factor]; exact mul_le_mul hF1 hF2 (by positivity) (by linarith)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); linarith

private lemma selfSimilarDenom_lower_zero_sqrt3 {θ V wmin : ℝ} (hθ0 : 0 ≤ θ)
    (hθ3 : θ ≤ Real.sqrt 3) (hV0 : -1 < V) (hVw : V ≤ -wmin) (hw0 : 0 < wmin) :
    Real.sqrt 3 * (Real.sqrt 3 - 1) * wmin ≤ selfSimilarDenom θ V := by
  have hs3 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hF1 : (Real.sqrt 3 - 1) * wmin ≤ Real.sqrt 3 * (1 - θ * V) - (θ - V) := by
    by_cases hθ1 : θ ≤ 1
    · have := selfSimilarDenom_F1_zero_one hθ0 hθ1 hV0 (by linarith)
      nlinarith [show wmin < 1 by linarith]
    · rw [show Real.sqrt 3 * (1 - θ * V) - (θ - V) =
          (Real.sqrt 3 - θ) + (-V) * (Real.sqrt 3 * θ - 1) by ring]
      nlinarith [show Real.sqrt 3 - 1 ≤ Real.sqrt 3 * θ - 1 by nlinarith,
        show wmin ≤ -V by linarith]
  have hF2 : Real.sqrt 3 ≤ Real.sqrt 3 * (1 - θ * V) + (θ - V) := by
    nlinarith [mul_nonneg hθ0 (by linarith : 0 ≤ -V)]
  have hnn : 0 ≤ (Real.sqrt 3 - 1) * wmin := by nlinarith
  rw [selfSimilarDenom_factor]
  calc Real.sqrt 3 * (Real.sqrt 3 - 1) * wmin = ((Real.sqrt 3 - 1) * wmin) * Real.sqrt 3 := by ring
    _ ≤ _ := mul_le_mul hF1 hF2 (by positivity) (by nlinarith)

private lemma validSpaceDim_sub_one {d : ℕ} (hd : ValidSpaceDim d) :
    (1 : ℝ) ≤ (d : ℝ) - 1 ∧ (d : ℝ) - 1 ≤ 2 := by rcases hd with rfl | rfl <;> norm_num

private lemma selfSimilarOdeV_pos_of_neg {d : ℕ} (hd : ValidSpaceDim d) {θ V : ℝ}
    (hθ : 0 ≤ θ) (hV0 : -1 < V) (hV1 : V < 0) (hden : 0 < selfSimilarDenom θ V) :
    0 < selfSimilarOdeV d θ V := by
  have hd1 := (validSpaceDim_sub_one hd).1; rw [selfSimilarOdeV_apply]
  have : 0 < V * (V - θ) * (1 - V ^ 2) :=
    mul_pos (mul_pos_of_neg_of_neg hV1 (by linarith)) (by nlinarith)
  positivity

private lemma selfSimilarOdeP_pos_of_neg {d : ℕ} (hd : ValidSpaceDim d) {θ V P : ℝ}
    (hθ : 0 ≤ θ) (hV1 : V < 0) (hP : 0 < P) (hden : 0 < selfSimilarDenom θ V) :
    0 < selfSimilarOdeP d θ V P := by
  have hd1 := (validSpaceDim_sub_one hd).1; rw [selfSimilarOdeP_apply]
  have : θ * V - 1 ≤ -1 := by nlinarith
  have : 0 < V * (θ * V - 1) := mul_pos_of_neg_of_neg hV1 (by linarith)
  have : 0 < 4 * P * V * (θ * V - 1) := by rw [mul_assoc (4 * P)]; positivity
  positivity

private lemma first_nonneg_of_neg_left {V : ℝ → ℝ} {a θ : ℝ} (ha : a ≤ θ)
    (hV : ContinuousOn V (Set.Icc a θ)) (hVa : V a < 0) (hVθ : 0 ≤ V θ) :
    ∃ t₁ ∈ Set.Ioc a θ, 0 ≤ V t₁ ∧ ∀ s ∈ Set.Ico a t₁, V s < 0 := by
  let S : Set ℝ := Set.Icc a θ ∩ V ⁻¹' Set.Ici 0
  have hS_closed : IsClosed S := hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sInf S
  have ht₁ : t₁ ∈ S := hS_closed.csInf_mem ⟨θ, ⟨ha, le_rfl⟩, hVθ⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have ht₁_ge : 0 ≤ V t₁ := ht₁.2
  refine ⟨t₁, ⟨lt_of_le_of_ne ht₁.1.1 (fun h ↦ by linarith [h ▸ ht₁_ge]), ht₁.1.2⟩,
    ht₁_ge, fun s hs ↦ ?_⟩
  by_contra hge
  exact (not_le_of_gt hs.2)
    (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁.1.2⟩, not_lt.mp hge⟩)

private lemma selfSimilar_pressure_bounds {d : ℕ} (hd : ValidSpaceDim d) {V P : ℝ → ℝ}
    {a b R Dmin : ℝ} (ha0 : 0 ≤ a) (hbR : b ≤ R) (hDmin : 0 < Dmin)
    (hsol : ∀ θ ∈ Set.Ico a b, V θ ∈ Set.Ioo (-1 : ℝ) 0 ∧ 0 < P θ ∧
      Dmin ≤ selfSimilarDenom θ (V θ) ∧ HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ) :
    ∀ θ ∈ Set.Ico a b, P a ≤ P θ ∧ P θ ≤ P a * Real.exp ((8 * (1 + R) / Dmin) * (θ - a)) := by
  intro θ hθ; let C : ℝ := 8 * (1 + R) / Dmin
  have hsub : Set.Icc a θ ⊆ Set.Ico a b := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hθ.2⟩
  have hP_mono : MonotoneOn P (Set.Icc a θ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a θ)
      (fun r hr ↦ (hsol r (hsub hr)).2.2.2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hsol r (hsub (interior_subset hr))).2.2.2.hasDerivWithinAt) (fun r hr ↦ ?_)
    have hr' := hsol r (hsub (interior_subset hr))
    exact (selfSimilarOdeP_pos_of_neg hd (ha0.trans (interior_subset hr).1) hr'.1.2 hr'.2.1
      (hDmin.trans_le hr'.2.2.1)).le
  let ψ : ℝ → ℝ := fun r ↦ P r * Real.exp (-C * (r - a))
  have hψ_d : ∀ r ∈ Set.Ico a b, HasDerivAt ψ
      ((selfSimilarOdeP d r (V r) (P r) - C * P r) * Real.exp (-C * (r - a))) r := fun r hr ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-C * (s - a))) (-C * Real.exp (-C * (r - a))) r := by
      simpa [mul_comm] using (((hasDerivAt_id' r).sub_const a).const_mul (-C)).exp
    exact ((hsol r hr).2.2.2.fun_mul hexp).congr_deriv (by ring)
  have hψ_anti : AntitoneOn ψ (Set.Icc a θ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a θ)
      (fun r hr ↦ (hψ_d r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hψ_d r (hsub (interior_subset hr))).hasDerivWithinAt) (fun r hr ↦ ?_)
    have hr_mem := hsub (interior_subset hr); have hr' := hsol r hr_mem
    have hr0 : 0 ≤ r := ha0.trans hr_mem.1; have hrR : r ≤ R := hr_mem.2.le.trans hbR
    have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (by linarith)) hDmin.le
    have hnum_le : ((d : ℝ) - 1) * (4 * P r * V r * (r * V r - 1)) ≤ 8 * (1 + R) * P r := by
      have h1 : -V r * (1 - r * V r) ≤ 1 + R := by
        have hmul := mul_le_mul (by linarith [hr'.1.1] : -V r ≤ 1)
          (by nlinarith [hr'.1.1, hr0, hrR] : 1 - r * V r ≤ 1 + R)
          (by nlinarith [hr'.1.2, hr0]) zero_le_one
        linarith
      have hnn : 0 ≤ 4 * P r * (-V r * (1 - r * V r)) :=
        mul_nonneg (by linarith [hr'.2.1])
          (mul_nonneg (by linarith [hr'.1.2]) (by nlinarith [hr'.1.2, hr0]))
      linarith [mul_le_mul (validSpaceDim_sub_one hd).2
        (mul_le_mul_of_nonneg_left h1 (by linarith [hr'.2.1])) hnn zero_le_two]
    have hP'_le : selfSimilarOdeP d r (V r) (P r) ≤ C * P r := by
      rw [selfSimilarOdeP_apply, div_le_iff₀ (hDmin.trans_le hr'.2.2.1)]
      calc ((d : ℝ) - 1) * (4 * P r * V r * (r * V r - 1)) ≤ 8 * (1 + R) * P r := hnum_le
        _ = C * P r * Dmin := by dsimp [C]; field_simp [hDmin.ne']
        _ ≤ C * P r * selfSimilarDenom r (V r) :=
          mul_le_mul_of_nonneg_left hr'.2.2.1 (mul_nonneg hC_nn hr'.2.1.le)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hP'_le) (Real.exp_pos _).le
  have h1 := hP_mono ⟨le_rfl, hθ.1⟩ ⟨hθ.1, le_rfl⟩ hθ.1
  have h2 := hψ_anti ⟨le_rfl, hθ.1⟩ ⟨hθ.1, le_rfl⟩ hθ.1
  dsimp only [ψ] at h2; simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h2
  exact ⟨h1, by calc P θ = (P θ * Real.exp (-C * (θ - a))) * Real.exp (C * (θ - a)) := by
                          rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ P a * Real.exp (C * (θ - a)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le⟩

private lemma selfSimilar_neg_bound_zero_one {d : ℕ} (hd : ValidSpaceDim d) {V : ℝ → ℝ}
    {v₀ T : ℝ} (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0) (hT1 : T ≤ 1) (hV0 : V 0 = v₀)
    (hsol : ∀ θ ∈ Set.Ico 0 T, V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < selfSimilarDenom θ (V θ) ∧
      HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ) :
    ∀ θ ∈ Set.Ico 0 T,
      V θ < 0 ∧ v₀ ≤ V θ ∧ (-v₀) * Real.exp (-(4 / (3 - Real.sqrt 3)) * θ) ≤ -V θ := by
  let C₁ : ℝ := 4 / (3 - Real.sqrt 3)
  have h3s : 0 < 3 - Real.sqrt 3 := by
    have : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hmono_phi : ∀ {b : ℝ}, 0 < b → b < T → (∀ θ ∈ Set.Ico 0 b, V θ < 0) →
      ∀ θ ∈ Set.Icc 0 b, (-v₀) * Real.exp (-C₁ * θ) ≤ -V θ := by
    intro b hb0 hbT hneg θ hθ; let φ : ℝ → ℝ := fun r ↦ (-V r) * Real.exp (C₁ * r)
    have hsub : Set.Icc 0 b ⊆ Set.Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hbT⟩
    have hφ_mono : MonotoneOn φ (Set.Icc 0 b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
        (fun r hr ↦ (hsol r (hsub hr)).2.2.continuousAt.neg.continuousWithinAt.mul
          (Continuous.continuousWithinAt (by fun_prop)))
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hexp : HasDerivAt (fun s ↦ Real.exp (C₁ * s)) (C₁ * Real.exp (C₁ * r)) r := by
            simpa [mul_comm] using ((hasDerivAt_id' r).const_mul C₁).exp
          exact (((hsol r (hsub (Set.Ioo_subset_Icc_self hr))).2.2.fun_neg.fun_mul
            hexp).congr_deriv (by ring :
              -selfSimilarOdeV d r (V r) * Real.exp (C₁ * r) + -V r * (C₁ * Real.exp (C₁ * r)) =
                (C₁ * (-V r) - selfSimilarOdeV d r (V r)) * Real.exp (C₁ * r))).hasDerivWithinAt)
        (fun r hr ↦ ?_)
      rw [interior_Icc] at hr; have hr' := hsol r (hsub (Set.Ioo_subset_Icc_self hr))
      have hr_neg := hneg r ⟨hr.1.le, hr.2⟩
      have hden_lo := selfSimilarDenom_lower_zero_one hr.1.le (hr.2.le.trans hbT.le |>.trans hT1)
        hr'.1.1 hr_neg
      have hV'_le : selfSimilarOdeV d r (V r) ≤ C₁ * (-V r) := by
        rw [selfSimilarOdeV_apply, div_le_iff₀ hr'.2.1]
        have hd2 := (validSpaceDim_sub_one hd).2; have hW : 0 < -V r := by linarith
        have h1V_pos : 0 < 1 - V r ^ 2 := by nlinarith [hr'.1.1]
        have h1 := mul_le_mul_of_nonneg_left
          (by linarith [hr.2.le.trans hbT.le |>.trans hT1, hr'.1.1] : r - V r ≤ 2) hW.le
        have h2 := mul_le_mul h1 (by nlinarith : 1 - V r ^ 2 ≤ 1) h1V_pos.le (by positivity)
        have hnum : ((d : ℝ) - 1) * (V r * (V r - r) * (1 - V r ^ 2)) ≤ 4 * (-V r) := by
          rw [show V r * (V r - r) = (-V r) * (r - V r) by ring]
          have hpos : 0 ≤ (-V r) * (r - V r) * (1 - V r ^ 2) :=
            mul_nonneg (mul_nonneg hW.le (by linarith [hr.1])) h1V_pos.le
          linarith [mul_le_mul hd2 h2 hpos zero_le_two]
        calc ((d : ℝ) - 1) * (V r * (V r - r) * (1 - V r ^ 2)) ≤ 4 * (-V r) := hnum
          _ = C₁ * (-V r) * (3 - Real.sqrt 3) := by dsimp [C₁]; field_simp [h3s.ne']
          _ ≤ C₁ * (-V r) * selfSimilarDenom r (V r) :=
            mul_le_mul_of_nonneg_left hden_lo (mul_nonneg (div_nonneg (by norm_num) h3s.le) hW.le)
      exact mul_nonneg (sub_nonneg.mpr hV'_le) (Real.exp_pos _).le
    have h0b := hφ_mono ⟨le_rfl, hb0.le⟩ hθ hθ.1
    dsimp only [φ] at h0b; rw [hV0, mul_zero, Real.exp_zero, mul_one] at h0b
    calc (-v₀) * Real.exp (-C₁ * θ) = (-v₀) * (Real.exp (C₁ * θ))⁻¹ := by
          rw [show -C₁ * θ = -(C₁ * θ) by ring, Real.exp_neg]
      _ ≤ (-V θ * Real.exp (C₁ * θ)) * (Real.exp (C₁ * θ))⁻¹ :=
          mul_le_mul_of_nonneg_right h0b (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = -V θ := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hV_neg : ∀ θ ∈ Set.Ico 0 T, V θ < 0 := fun θ hθ ↦ by
    by_contra hnot
    obtain ⟨t₁, ht₁, ht₁_ge, hbefore⟩ := first_nonneg_of_neg_left hθ.1
      (fun s hs ↦ (hsol s ⟨hs.1, hs.2.trans_lt hθ.2⟩).2.2.continuousAt.continuousWithinAt)
      (hV0 ▸ hv₀.2) (not_lt.mp hnot)
    have hbound := hmono_phi ht₁.1 (ht₁.2.trans_lt hθ.2) hbefore t₁ ⟨ht₁.1.le, le_rfl⟩
    linarith [mul_pos (by linarith [hv₀.2] : 0 < -v₀) (Real.exp_pos (-C₁ * t₁))]
  intro θ hθ; have hsub : Set.Icc 0 θ ⊆ Set.Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hθ.2⟩
  have hV_mono : MonotoneOn V (Set.Icc 0 θ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 θ)
      (fun r hr ↦ (hsol r (hsub hr)).2.2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hsol r (hsub (interior_subset hr))).2.2.hasDerivWithinAt) (fun r hr ↦ ?_)
    rw [interior_Icc] at hr; have hr' := hsol r (hsub (Set.Ioo_subset_Icc_self hr))
    exact (selfSimilarOdeV_pos_of_neg hd hr.1.le hr'.1.1
      (hV_neg r (hsub (Set.Ioo_subset_Icc_self hr))) hr'.2.1).le
  refine ⟨hV_neg θ hθ, by simpa only [hV0] using hV_mono ⟨le_rfl, hθ.1⟩ ⟨hθ.1, le_rfl⟩ hθ.1, ?_⟩
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp [hV0]
  · exact hmono_phi hθ_pos hθ.2 (fun s hs ↦ hV_neg s ⟨hs.1, hs.2.trans hθ.2⟩) θ ⟨hθ_pos.le, le_rfl⟩

private lemma selfSimilar_lyapunov_deriv_nonpos {d : ℕ} (hd : ValidSpaceDim d) {θ V : ℝ}
    (hθ1 : 1 ≤ θ) (hθ3 : θ ≤ Real.sqrt 3) (hV0 : -1 < V) (hV1 : V < 0) :
    ((Real.sqrt 3 - θ) + (Real.sqrt 3 - 1) * (-V)) * selfSimilarOdeV d θ V ≤ -V := by
  let W := -V; have hW : 0 < W := by dsimp [W]; linarith
  have hW1 : W < 1 := by dsimp [W]; linarith
  let F₁ := Real.sqrt 3 * (1 + θ * W) - (θ + W); let F₂ := Real.sqrt 3 * (1 + θ * W) + (θ + W)
  have hden_eq : selfSimilarDenom θ V = F₁ * F₂ := by
    rw [selfSimilarDenom_factor]; dsimp [W, F₁, F₂]; ring_nf
  have hA : (Real.sqrt 3 - θ) + (Real.sqrt 3 - 1) * W ≤ F₁ := by
    dsimp [F₁]; nlinarith [show 0 ≤ Real.sqrt 3 * W * (θ - 1) by positivity]
  have hs3 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hF1_pos : 0 < F₁ := lt_of_lt_of_le (by nlinarith) hA
  have hB : ((d : ℝ) - 1) * (θ + W) * (1 - W ^ 2) ≤ F₂ := by
    have hd2 := (validSpaceDim_sub_one hd).2
    have hF2_diff : F₂ - 2 * (θ + W) * (1 - W ^ 2) = F₁ + 2 * W ^ 2 * (θ + W) := by
      dsimp [F₁, F₂]; ring
    have h2 : 2 * (θ + W) * (1 - W ^ 2) ≤ F₂ := by
      linarith [show 0 ≤ F₁ + 2 * W ^ 2 * (θ + W) by positivity]
    have : 0 ≤ (θ + W) * (1 - W ^ 2) := mul_nonneg (by linarith) (by nlinarith); nlinarith
  have hB0 : 0 ≤ ((d : ℝ) - 1) * (θ + W) * (1 - W ^ 2) := by
    have hd1 := (validSpaceDim_sub_one hd).1
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have hF2_pos : 0 < F₂ := by dsimp [F₂]; positivity
  have hmul : ((Real.sqrt 3 - θ) + (Real.sqrt 3 - 1) * W) *
      (((d : ℝ) - 1) * (θ + W) * (1 - W ^ 2)) ≤ selfSimilarDenom θ V := by
    rw [hden_eq]; exact mul_le_mul hA hB hB0 hF1_pos.le
  rw [selfSimilarOdeV_apply, mul_div_assoc', div_le_iff₀ (hden_eq ▸ mul_pos hF1_pos hF2_pos)]
  rw [show ((Real.sqrt 3 - θ) + (Real.sqrt 3 - 1) * (-V)) *
      (((d : ℝ) - 1) * (V * (V - θ) * (1 - V ^ 2))) =
      W * (((Real.sqrt 3 - θ) + (Real.sqrt 3 - 1) * W) *
        (((d : ℝ) - 1) * (θ + W) * (1 - W ^ 2))) by dsimp [W]; ring]
  exact mul_le_mul_of_nonneg_left hmul hW.le

private lemma selfSimilar_neg_bound_one_sqrt3 {d : ℕ} (hd : ValidSpaceDim d) {V : ℝ → ℝ}
    {T : ℝ} (hT1 : 1 < T) (hT3 : T ≤ Real.sqrt 3) (hV1_neg : V 1 < 0)
    (hsol : ∀ θ ∈ Set.Ico 1 T, V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < selfSimilarDenom θ (V θ) ∧
      HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ) :
    ∀ θ ∈ Set.Ico 1 T, V θ < 0 ∧ V 1 ≤ V θ ∧ (-V 1) * Real.exp (-(1 / (-V 1))) ≤ -V θ := by
  have hk_pos : 0 < Real.sqrt 3 - 1 := by
    have : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hmono_lyap : ∀ {b : ℝ}, 1 < b → b ≤ T → (∀ θ ∈ Set.Ico 1 b, V θ < 0) →
      ∀ c ∈ Set.Ico 1 b, (-V 1) * Real.exp (-(1 / (-V 1))) ≤ -V c := by
    intro b _ hbT hneg c hc; let k := Real.sqrt 3 - 1
    let Φ : ℝ → ℝ := fun r ↦ (Real.sqrt 3 - r) / (-V r) - k * Real.log (-V r)
    have hsub : Set.Icc 1 c ⊆ Set.Ico 1 b := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hc.2⟩
    have hsubT : Set.Icc 1 c ⊆ Set.Ico 1 T := fun r hr ↦ ⟨(hsub hr).1, (hsub hr).2.trans_le hbT⟩
    have hΦ_cont : ContinuousOn Φ (Set.Icc 1 c) :=
      ((continuousOn_const.sub continuousOn_id).div
        (fun r hr ↦ (hsol r (hsubT hr)).2.2.continuousAt.neg.continuousWithinAt)
        (fun r hr ↦ (neg_pos.mpr (hneg r (hsub hr))).ne')).sub
        (continuousOn_const.mul (ContinuousOn.log
          (fun r hr ↦ (hsol r (hsubT hr)).2.2.continuousAt.neg.continuousWithinAt)
          (fun r hr ↦ (neg_pos.mpr (hneg r (hsub hr))).ne')))
    have hΦ_d : ∀ r ∈ Set.Ioo 1 c, HasDerivAt Φ
        ((-(-V r) + ((Real.sqrt 3 - r) + k * (-V r)) * selfSimilarOdeV d r (V r)) /
          (-V r) ^ 2) r := fun r hr ↦ by
      have hr_mem := Set.Ioo_subset_Icc_self hr
      have hW_pos : 0 < -V r := neg_pos.mpr (hneg r (hsub hr_mem))
      have hWd := (hsol r (hsubT hr_mem)).2.2.fun_neg
      have h1 := ((hasDerivAt_const r (Real.sqrt 3)).fun_sub (hasDerivAt_id' r)).fun_div hWd
        hW_pos.ne'
      exact ((h1.fun_sub ((hWd.log hW_pos.ne').const_mul k)).congr_deriv
        (by field_simp [hW_pos.ne']; ring))
    have hΦ_anti : AntitoneOn Φ (Set.Icc 1 c) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 c) hΦ_cont
        (fun r hr ↦ by rw [interior_Icc] at hr; exact (hΦ_d r hr).hasDerivWithinAt) (fun r hr ↦ ?_)
      rw [interior_Icc] at hr; have hr_mem := Set.Ioo_subset_Icc_self hr
      have hr' := hsol r (hsubT hr_mem)
      have hle := selfSimilar_lyapunov_deriv_nonpos hd hr_mem.1
        (hr_mem.2.trans (hc.2.le.trans (hbT.trans hT3))) hr'.1.1 (hneg r (hsub hr_mem))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hΦ_le := hΦ_anti ⟨le_rfl, hc.1⟩ ⟨hc.1, le_rfl⟩ hc.1
    have hW1_pos : 0 < -V 1 := neg_pos.mpr hV1_neg
    have hWc_pos : 0 < -V c := neg_pos.mpr (hneg c ⟨hc.1, hc.2⟩)
    have hnonneg : 0 ≤ (Real.sqrt 3 - c) / (-V c) :=
      div_nonneg (by linarith [hc.2.le.trans (hbT.trans hT3)]) hWc_pos.le
    have hlog_k : k * (Real.log (-V 1) - 1 / (-V 1)) ≤ k * Real.log (-V c) := by
      have h1 : -k * Real.log (-V c) ≤ (Real.sqrt 3 - 1) / (-V 1) - k * Real.log (-V 1) := by
        dsimp only [Φ] at hΦ_le; linarith
      dsimp only [k] at h1 ⊢
      linarith [show (Real.sqrt 3 - 1) / (-V 1) = (Real.sqrt 3 - 1) * (1 / (-V 1)) by ring]
    have hexp := Real.exp_le_exp.mpr ((mul_le_mul_iff_right₀ hk_pos).mp hlog_k)
    rwa [sub_eq_add_neg, Real.exp_add, Real.exp_log hW1_pos, Real.exp_log hWc_pos] at hexp
  have hV_neg : ∀ θ ∈ Set.Ico 1 T, V θ < 0 := fun θ hθ ↦ by
    by_contra hnot
    obtain ⟨t₁, ht₁, ht₁_ge, hbefore⟩ := first_nonneg_of_neg_left hθ.1
      (fun s hs ↦ (hsol s ⟨hs.1, hs.2.trans_lt hθ.2⟩).2.2.continuousAt.continuousWithinAt)
      hV1_neg (not_lt.mp hnot)
    have htend : Filter.Tendsto (fun s ↦ -V s) (𝓝[<] t₁) (𝓝 (-V t₁)) :=
      (hsol t₁ ⟨ht₁.1.le, ht₁.2.trans_lt hθ.2⟩).2.2.continuousAt.neg.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] t₁, (-V 1) * Real.exp (-(1 / (-V 1))) ≤ -V s := by
      filter_upwards [Ioo_mem_nhdsLT ht₁.1] with s hs
      exact hmono_lyap ht₁.1 (ht₁.2.trans_lt hθ.2).le hbefore s ⟨hs.1.le, hs.2⟩
    linarith [ge_of_tendsto htend hev,
      mul_pos (neg_pos.mpr hV1_neg) (Real.exp_pos (-(1 / (-V 1))))]
  intro θ hθ; have hsub : Set.Icc 1 θ ⊆ Set.Ico 1 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt hθ.2⟩
  have hV_mono : MonotoneOn V (Set.Icc 1 θ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 θ)
      (fun r hr ↦ (hsol r (hsub hr)).2.2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hsol r (hsub (interior_subset hr))).2.2.hasDerivWithinAt) (fun r hr ↦ ?_)
    rw [interior_Icc] at hr; have hr' := hsol r (hsub (Set.Ioo_subset_Icc_self hr))
    exact (selfSimilarOdeV_pos_of_neg hd (by linarith [hr.1]) hr'.1.1
      (hV_neg r (hsub (Set.Ioo_subset_Icc_self hr))) hr'.2.1).le
  exact ⟨hV_neg θ hθ, hV_mono ⟨le_rfl, hθ.1⟩ ⟨hθ.1, le_rfl⟩ hθ.1, hmono_lyap hT1 le_rfl hV_neg θ hθ⟩

private lemma selfSimilar_compact_box {a b c d₁ e f : ℝ} :
    IsCompact {z : Fin 3 → ℝ | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc c d₁ ∧ z 2 ∈ Set.Icc e f} := by
  have heq : {z : Fin 3 → ℝ | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc c d₁ ∧ z 2 ∈ Set.Icc e f} =
      Set.pi Set.univ (Fin.cases (Set.Icc a b) (Fin.cases (Set.Icc c d₁) (fun _ ↦ Set.Icc e f))) :=
    by ext z; simp [Fin.forall_fin_succ]
  rw [heq]; exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

private lemma selfSimilar_sSup_bound {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected)
    (h0J : (0 : ℝ) ∈ J) {M : ℝ} (hM0 : 0 ≤ M) (hM : M ∉ J) :
    BddAbove J ∧ 0 < sSup J ∧ sSup J ≤ M ∧ Set.Ico 0 (sSup J) ⊆ J := by
  have hbdd : BddAbove J := by
    by_contra hunb; obtain ⟨s, hs, hMs⟩ := not_bddAbove_iff.mp hunb M
    exact hM (hJ_ord.out h0J hs ⟨hM0, hMs.le⟩)
  have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hpos : 0 < sSup J := lt_of_lt_of_le (half_pos hε)
    (hlub.1 (hball ⟨by linarith, by linarith⟩))
  have hle : sSup J ≤ M := by
    by_contra hlt; obtain ⟨s, hs, hMs, -⟩ := hlub.exists_between (not_le.mp hlt)
    exact hM (hJ_ord.out h0J hs ⟨hM0, hMs.le⟩)
  refine ⟨hbdd, hpos, hle, fun θ hθ ↦ ?_⟩
  obtain ⟨s, hs, hθs, -⟩ := hlub.exists_between hθ.2; exact hJ_ord.out h0J hs ⟨hθ.1, hθs.le⟩

private lemma selfSimilar_escape_box {d : ℕ} (hd : ValidSpaceDim d) {v₀ p₀ M w_lo Dmin : ℝ}
    (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0) (hp₀ : 0 < p₀) (hM0 : 0 ≤ M) (hw : 0 < w_lo)
    (hDmin : 0 < Dmin) {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected)
    (h0J : (0 : ℝ) ∈ J) {γ : ℝ → Fin 3 → ℝ} (hγ0 : γ 0 = ![0, v₀, p₀])
    (hγ_sol : ∀ θ ∈ J, γ θ 0 = θ ∧ γ θ 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < γ θ 2 ∧
      0 < selfSimilarDenom θ (γ θ 1) ∧
      HasDerivAt (fun r ↦ γ r 1) (selfSimilarOdeV d θ (γ θ 1)) θ ∧
      HasDerivAt (fun r ↦ γ r 2) (selfSimilarOdeP d θ (γ θ 1) (γ θ 2)) θ)
    (hescape : BddAbove J → ∀ K : Set (Fin 3 → ℝ),
      IsCompact K → K ⊆ selfSimilarDomain → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K)
    (h_on : BddAbove J → 0 < sSup J → sSup J ≤ M → Set.Ico 0 (sSup J) ⊆ J →
      ∀ θ ∈ Set.Ico 0 (sSup J), γ θ 1 ∈ Set.Ioo (-1 : ℝ) 0 ∧ v₀ ≤ γ θ 1 ∧ γ θ 1 ≤ -w_lo ∧
        Dmin ≤ selfSimilarDenom θ (γ θ 1))
    (h_box_den : ∀ z0 ∈ Set.Icc 0 M, ∀ z1 ∈ Set.Icc v₀ (-w_lo), 0 < selfSimilarDenom z0 z1) :
    M ∈ J := by
  by_contra hM_not
  obtain ⟨hbdd, hT_pos, hT_le, hIco⟩ := selfSimilar_sSup_bound hJ_open hJ_ord h0J hM0 hM_not
  have hP0 : γ 0 2 = p₀ := by simp [hγ0]
  have hP_bd := selfSimilar_pressure_bounds hd le_rfl hT_le hDmin (fun θ hθ ↦ by
    have hθJ := hγ_sol θ (hIco hθ); have hθn := h_on hbdd hT_pos hT_le hIco θ hθ
    exact ⟨hθn.1, hθJ.2.2.1, hθn.2.2.2, hθJ.2.2.2.2.2⟩)
  let p_hi := p₀ * Real.exp ((8 * (1 + M) / Dmin) * M)
  let K := {z : Fin 3 → ℝ | z 0 ∈ Set.Icc 0 M ∧ z 1 ∈ Set.Icc v₀ (-w_lo) ∧ z 2 ∈ Set.Icc p₀ p_hi}
  have hK_sub : K ⊆ selfSimilarDomain := fun z hz ↦ by
    rw [mem_selfSimilarDomain]
    exact ⟨lt_of_lt_of_le hv₀.1 hz.2.1.1, by linarith [hz.2.1.2, hw],
      lt_of_lt_of_le hp₀ hz.2.2.1, h_box_den (z 0) hz.1 (z 1) hz.2.1⟩
  obtain ⟨t, ht_nhds, ht_notK⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
      (hescape hbdd K selfSimilar_compact_box hK_sub)).exists
  have ht_Ico : t ∈ Set.Ico 0 (sSup J) := ⟨ht_nhds.1.le, ht_nhds.2⟩
  have ht_n := h_on hbdd hT_pos hT_le hIco t ht_Ico; have ht_p := hP_bd t ht_Ico
  rw [hP0] at ht_p
  have hp_le : γ t 2 ≤ p_hi := ht_p.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have hcoeff : 0 ≤ 8 * (1 + M) / Dmin := div_nonneg (mul_nonneg (by norm_num) (by linarith))
      hDmin.le
    nlinarith [ht_Ico.2.le.trans hT_le])) hp₀.le)
  exact ht_notK ⟨by rw [(hγ_sol t (hIco ht_Ico)).1]; exact ⟨ht_Ico.1, ht_Ico.2.le.trans hT_le⟩,
    ⟨ht_n.2.1, ht_n.2.2.1⟩, ⟨ht_p.1, hp_le⟩⟩

private lemma selfSimilar_neg_on_nonneg {d : ℕ} (hd : ValidSpaceDim d) {v₀ p₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0) (hp₀ : 0 < p₀) {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J) {γ : ℝ → Fin 3 → ℝ} (hγ0 : γ 0 = ![0, v₀, p₀])
    (hγ_sol : ∀ θ ∈ J, γ θ 0 = θ ∧ γ θ 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < γ θ 2 ∧
      0 < selfSimilarDenom θ (γ θ 1) ∧
      HasDerivAt (fun r ↦ γ r 1) (selfSimilarOdeV d θ (γ θ 1)) θ ∧
      HasDerivAt (fun r ↦ γ r 2) (selfSimilarOdeP d θ (γ θ 1) (γ θ 2)) θ)
    (hescape : BddAbove J → ∀ K : Set (Fin 3 → ℝ),
      IsCompact K → K ⊆ selfSimilarDomain → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) :
    (1 : ℝ) ∈ J ∧ Real.sqrt 3 ∈ J ∧ ∀ θ ∈ J, 0 ≤ θ → γ θ 1 < 0 := by
  let V : ℝ → ℝ := fun θ ↦ γ θ 1
  have hV0 : V 0 = v₀ := by simp [V, hγ0]
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_lt3 : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let w₁ := (-v₀) * Real.exp (-(4 / (3 - Real.sqrt 3)))
  have hw₁ : 0 < w₁ := mul_pos (by linarith [hv₀.2]) (Real.exp_pos _)
  have h3s : 0 < 3 - Real.sqrt 3 := by linarith
  have h1J : (1 : ℝ) ∈ J := by
    refine selfSimilar_escape_box hd hv₀ hp₀ zero_le_one hw₁ h3s hJ_open hJ_ord h0J hγ0 hγ_sol
      hescape (fun _ _ hT_le hIco θ hθ ↦ ?_) (fun z0 hz0 z1 hz1 ↦ lt_of_lt_of_le h3s
        (selfSimilarDenom_lower_zero_one hz0.1 hz0.2 (lt_of_lt_of_le hv₀.1 hz1.1)
          (lt_of_le_of_lt hz1.2 (neg_lt_zero.mpr hw₁))))
    have hneg := selfSimilar_neg_bound_zero_one hd hv₀ hT_le hV0 (fun r hr ↦
      ⟨(hγ_sol r (hIco hr)).2.1, (hγ_sol r (hIco hr)).2.2.2.1, (hγ_sol r (hIco hr)).2.2.2.2.1⟩)
      θ hθ
    have hexp : -(4 / (3 - Real.sqrt 3)) ≤ -(4 / (3 - Real.sqrt 3)) * θ := by
      have : 0 ≤ 4 / (3 - Real.sqrt 3) := div_nonneg (by norm_num) h3s.le
      nlinarith [hθ.2.le.trans hT_le]
    have hw₁_le : w₁ ≤ -V θ := le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (by linarith [hv₀.2])) hneg.2.2
    exact ⟨⟨by linarith [hneg.2.1, hv₀.1], hneg.1⟩, hneg.2.1, by linarith,
      selfSimilarDenom_lower_zero_one hθ.1 (hθ.2.le.trans hT_le) (by linarith [hneg.2.1, hv₀.1])
        hneg.1⟩
  have hIco01 : Set.Ico 0 (1 : ℝ) ⊆ J := fun θ hθ ↦ hJ_ord.out h0J h1J ⟨hθ.1, hθ.2.le⟩
  have hneg01 := selfSimilar_neg_bound_zero_one hd hv₀ le_rfl hV0 (fun θ hθ ↦
    ⟨(hγ_sol θ (hIco01 hθ)).2.1, (hγ_sol θ (hIco01 hθ)).2.2.2.1,
      (hγ_sol θ (hIco01 hθ)).2.2.2.2.1⟩)
  have hV1_neg : V 1 < 0 := by
    have htend : Filter.Tendsto (fun s ↦ -V s) (𝓝[<] 1) (𝓝 (-V 1)) :=
      (hγ_sol 1 h1J).2.2.2.2.1.continuousAt.neg.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] 1, w₁ ≤ -V s := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      have hexp : -(4 / (3 - Real.sqrt 3)) ≤ -(4 / (3 - Real.sqrt 3)) * s := by
        have : 0 ≤ 4 / (3 - Real.sqrt 3) := div_nonneg (by norm_num) h3s.le; nlinarith [hs.2]
      exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by linarith [hv₀.2]))
        (hneg01 s ⟨hs.1.le, hs.2⟩).2.2
    linarith [ge_of_tendsto htend hev]
  have hV1_ge : v₀ ≤ V 1 := ge_of_tendsto
    ((hγ_sol 1 h1J).2.2.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs; exact (hneg01 s ⟨hs.1.le, hs.2⟩).2.1)
  let w_lo := min w₁ ((-V 1) * Real.exp (-(1 / (-V 1))))
  have hw_lo : 0 < w_lo := lt_min hw₁ (mul_pos (neg_pos.mpr hV1_neg) (Real.exp_pos _))
  have hDmin : 0 < Real.sqrt 3 * (Real.sqrt 3 - 1) * w_lo := by
    have : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hs3_gt1; positivity
  have h3J : Real.sqrt 3 ∈ J := by
    refine selfSimilar_escape_box hd hv₀ hp₀ hs3_pos.le hw_lo hDmin hJ_open hJ_ord h0J hγ0 hγ_sol
      hescape (fun hbdd _ hT_le3 hIco θ hθ ↦ ?_) (fun z0 hz0 z1 hz1 ↦ lt_of_lt_of_le hDmin
        (selfSimilarDenom_lower_zero_sqrt3 hz0.1 hz0.2 (lt_of_lt_of_le hv₀.1 hz1.1) hz1.2 hw_lo))
    have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 1 h1J; rw [Real.ball_eq_Ioo] at hball
    have hT_gt1 : 1 < sSup J := lt_of_lt_of_le (by linarith : (1 : ℝ) < 1 + ε / 2)
      (hlub.1 (hball ⟨by linarith, by linarith⟩))
    have hneg13 := selfSimilar_neg_bound_one_sqrt3 hd hT_gt1 hT_le3 hV1_neg (fun r hr ↦
      ⟨(hγ_sol r (hIco ⟨by linarith [hr.1], hr.2⟩)).2.1,
        (hγ_sol r (hIco ⟨by linarith [hr.1], hr.2⟩)).2.2.2.1,
        (hγ_sol r (hIco ⟨by linarith [hr.1], hr.2⟩)).2.2.2.2.1⟩)
    by_cases hθ1 : θ < 1
    · have hn := hneg01 θ ⟨hθ.1, hθ1⟩
      have hexp : -(4 / (3 - Real.sqrt 3)) ≤ -(4 / (3 - Real.sqrt 3)) * θ := by
        have : 0 ≤ 4 / (3 - Real.sqrt 3) := div_nonneg (by norm_num) h3s.le; nlinarith
      have hw1 : w_lo ≤ -V θ := le_trans (min_le_left _ _) (le_trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by linarith [hv₀.2])) hn.2.2)
      exact ⟨⟨by linarith [hn.2.1, hv₀.1], hn.1⟩, hn.2.1, by linarith,
        selfSimilarDenom_lower_zero_sqrt3 hθ.1 (hθ.2.le.trans hT_le3)
          (by linarith [hn.2.1, hv₀.1]) (by linarith) hw_lo⟩
    · have hn := hneg13 θ ⟨not_lt.mp hθ1, hθ.2⟩
      have hw2 : w_lo ≤ -V θ := le_trans (min_le_right _ _) hn.2.2
      exact ⟨⟨by linarith [hn.2.1, hV1_ge, hv₀.1], hn.1⟩, by linarith [hn.2.1], by linarith,
        selfSimilarDenom_lower_zero_sqrt3 hθ.1 (hθ.2.le.trans hT_le3)
          (by linarith [hn.2.1, hV1_ge, hv₀.1]) (by linarith) hw_lo⟩
  have hIco03 : Set.Ico 0 (Real.sqrt 3) ⊆ J := fun θ hθ ↦ hJ_ord.out h0J h3J ⟨hθ.1, hθ.2.le⟩
  refine ⟨h1J, h3J, fun θ hθJ hθ0 ↦ ?_⟩
  by_cases hθ3 : θ < Real.sqrt 3
  · by_cases hθ1 : θ < 1
    · exact (hneg01 θ ⟨hθ0, hθ1⟩).1
    · exact (selfSimilar_neg_bound_one_sqrt3 hd hs3_gt1 le_rfl hV1_neg (fun r hr ↦
        ⟨(hγ_sol r (hIco03 ⟨by linarith [hr.1], hr.2⟩)).2.1,
          (hγ_sol r (hIco03 ⟨by linarith [hr.1], hr.2⟩)).2.2.2.1,
          (hγ_sol r (hIco03 ⟨by linarith [hr.1], hr.2⟩)).2.2.2.2.1⟩) θ
        ⟨not_lt.mp hθ1, hθ3⟩).1
  · have hV3_neg : V (Real.sqrt 3) < 0 := by
      have htend := (hγ_sol (Real.sqrt 3) h3J).2.2.2.2.1.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] Real.sqrt 3 ≤ 𝓝 (Real.sqrt 3))
      have hneg13 := selfSimilar_neg_bound_one_sqrt3 hd hs3_gt1 le_rfl hV1_neg (fun r hr ↦
        ⟨(hγ_sol r (hIco03 ⟨by linarith [hr.1], hr.2⟩)).2.1,
          (hγ_sol r (hIco03 ⟨by linarith [hr.1], hr.2⟩)).2.2.2.1,
          (hγ_sol r (hIco03 ⟨by linarith [hr.1], hr.2⟩)).2.2.2.2.1⟩)
      have hle : γ (Real.sqrt 3) 1 ≤ -((-V 1) * Real.exp (-(1 / (-V 1)))) :=
        le_of_tendsto htend (by
          filter_upwards [Ioo_mem_nhdsLT hs3_gt1] with r hr
          have := (hneg13 r ⟨hr.1.le, hr.2⟩).2.2
          change (-V 1) * Real.exp (-(1 / (-V 1))) ≤ -γ r 1 at this; linarith)
      linarith [mul_pos (neg_pos.mpr hV1_neg) (Real.exp_pos (-(1 / (-V 1))))]
    rcases eq_or_lt_of_le (not_lt.mp hθ3) with rfl | h3_lt
    · exact hV3_neg
    · by_contra hge; have hIcc3 : Set.Icc (Real.sqrt 3) θ ⊆ J := fun r hr ↦ hJ_ord.out h3J hθJ hr
      obtain ⟨r₀, hr₀, hr₀_eq⟩ := intermediate_value_Icc h3_lt.le
        (fun r hr ↦ (hγ_sol r (hIcc3 hr)).2.2.2.2.1.continuousAt.continuousWithinAt)
        ⟨hV3_neg.le, not_lt.mp hge⟩
      have hden0 := (hγ_sol r₀ (hIcc3 hr₀)).2.2.2.1
      dsimp only at hr₀_eq; rw [hr₀_eq, selfSimilarDenom_apply] at hden0
      linarith [show 3 ≤ r₀ ^ 2 by nlinarith [hr₀.1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]

private lemma selfSimilar_bddAbove {d : ℕ} (hd : ValidSpaceDim d) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0) {J : Set ℝ} (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {V : ℝ → ℝ} (hV0 : V 0 = v₀)
    (hsol : ∀ θ ∈ J, V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < selfSimilarDenom θ (V θ) ∧
      HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ)
    (hV_neg_all : ∀ θ ∈ J, 0 ≤ θ → V θ < 0)
    (hV_strict : StrictMonoOn V (J ∩ Set.Ici 0)) : BddAbove J := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_lt3 : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hV_Ioo : ∀ θ ∈ J, 0 ≤ θ → V θ ∈ Set.Ioo (-1 : ℝ) 0 := fun θ hθJ hθ0 ↦
    ⟨(hsol θ hθJ).1.1, hV_neg_all θ hθJ hθ0⟩
  have hV_sonic : ∀ θ ∈ J, Real.sqrt 3 < θ →
      V θ < (Real.sqrt 3 - θ) / (Real.sqrt 3 * θ - 1) := fun θ hθJ hθ3 ↦ by
    have hθ0 : 0 < θ := lt_trans hs3_pos hθ3
    have hden := (hsol θ hθJ).2.1; rw [selfSimilarDenom_factor] at hden
    have hV_bd := hV_Ioo θ hθJ hθ0.le
    have hF2 : 0 < Real.sqrt 3 * (1 - θ * V θ) + (θ - V θ) := by
      have h1 : 0 < 1 - θ * V θ := by nlinarith [mul_pos hθ0 (neg_pos.mpr hV_bd.2)]
      have h2 : 0 < θ - V θ := by linarith [hV_bd.2]
      positivity
    have hF1 : 0 < Real.sqrt 3 * (1 - θ * V θ) - (θ - V θ) :=
      (mul_pos_iff.mp hden).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hF2.not_gt)
    rw [lt_div_iff₀ (by nlinarith : 0 < Real.sqrt 3 * θ - 1)]; linarith
  by_contra hunb
  have hIci : Set.Ici (0 : ℝ) ⊆ J := fun θ hθ ↦ by
    obtain ⟨s, hs, hθs⟩ := not_bddAbove_iff.mp hunb θ; exact hJ_ord.out h0J hs ⟨hθ, hθs.le⟩
  by_cases h_above : ∃ θ₁ : ℝ, 3 ≤ θ₁ ∧ -1 / Real.sqrt 3 < V θ₁
  · obtain ⟨θ₁, hθ₁3, hv₁⟩ := h_above
    have hpos1 : 0 < Real.sqrt 3 * V θ₁ + 1 := by
      have : -1 < Real.sqrt 3 * V θ₁ := by
        calc -1 = Real.sqrt 3 * (-1 / Real.sqrt 3) := by field_simp [hs3_pos.ne']
          _ < Real.sqrt 3 * V θ₁ := mul_lt_mul_of_pos_left hv₁ hs3_pos
      linarith
    let θ₂ := max θ₁ ((Real.sqrt 3 + V θ₁) / (Real.sqrt 3 * V θ₁ + 1) + 1)
    have h0₁ : 0 ≤ θ₁ := by linarith
    have hθ₁₂ : θ₁ ≤ θ₂ := le_max_left _ _
    have h0₂ : 0 ≤ θ₂ := le_trans h0₁ hθ₁₂
    have hV_mono : V θ₁ ≤ V θ₂ := hV_strict.monotoneOn ⟨hIci h0₁, h0₁⟩ ⟨hIci h0₂, h0₂⟩ hθ₁₂
    have hVs := hV_sonic θ₂ (hIci h0₂) (by linarith)
    have hden2 : 0 < Real.sqrt 3 * θ₂ - 1 := by nlinarith
    have hlt_sonic : (Real.sqrt 3 - θ₂) / (Real.sqrt 3 * θ₂ - 1) < V θ₁ := by
      rw [div_lt_iff₀ hden2]
      have hgt : (Real.sqrt 3 + V θ₁) / (Real.sqrt 3 * V θ₁ + 1) < θ₂ :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      rw [div_lt_iff₀ hpos1] at hgt; linarith
    linarith
  · push Not at h_above
    let c : ℝ := ((d : ℝ) - 1) * (1 / Real.sqrt 3) * (1 - v₀ ^ 2) / 12
    have hc : 0 < c := by
      have hd1 := (validSpaceDim_sub_one hd).1; have : 0 < 1 - v₀ ^ 2 := by nlinarith [hv₀.1, hv₀.2]
      positivity
    let θ := 3 * Real.exp ((1 - V 3) / c)
    have hV3_neg : V 3 < 0 := hV_neg_all 3 (hIci (by norm_num)) (by norm_num)
    have hθ_ge3 : 3 ≤ θ := by
      have hnn : 0 ≤ (1 - V 3) / c := div_nonneg (by linarith [hV3_neg]) hc.le
      nlinarith [Real.one_le_exp hnn]
    let g : ℝ → ℝ := fun r ↦ V r - c * Real.log r
    have hg_mono : MonotoneOn g (Set.Icc 3 θ) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun r ↦ selfSimilarOdeV d r (V r) - c * r⁻¹) (convex_Icc 3 θ) ?_ ?_ ?_
      · rintro r ⟨hr3, -⟩; have hr_pos : 0 < r := by linarith
        exact (hsol r (hIci hr_pos.le)).2.2.continuousAt.continuousWithinAt.sub
          (ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const
            (Real.continuousAt_log hr_pos.ne')))
      · intro r hr; rw [interior_Icc] at hr; have hr_pos : 0 < r := by linarith [hr.1]
        exact ((hsol r (hIci hr_pos.le)).2.2.fun_sub
          ((Real.hasDerivAt_log hr_pos.ne').const_mul c)).hasDerivWithinAt
      · intro r hr; rw [interior_Icc] at hr; have hr_pos : 0 < r := by linarith [hr.1]
        have hrJ := hIci hr_pos.le; have hVr_Ioo := hV_Ioo r hrJ hr_pos.le
        have hVr_ge : v₀ ≤ V r :=
          hV0 ▸ hV_strict.monotoneOn ⟨h0J, le_rfl⟩ ⟨hrJ, hr_pos.le⟩ hr_pos.le
        have hVr_le : V r ≤ -1 / Real.sqrt 3 := h_above r hr.1.le
        have hden_le : selfSimilarDenom r (V r) ≤ 12 * r ^ 2 := by
          rw [selfSimilarDenom_apply]
          have h1 : 0 ≤ 1 - r * V r := by nlinarith [hVr_Ioo.2, hr.1]
          have h2 : 1 - r * V r ≤ r + 1 := by nlinarith [hVr_Ioo.1, hr.1]
          nlinarith [show (r * V r - 1) ^ 2 ≤ (r + 1) ^ 2 by
            nlinarith [show (r * V r - 1) ^ 2 = (1 - r * V r) ^ 2 by ring],
            sq_nonneg (V r - r), hr.1]
        have hV'_ge : c / r ≤ selfSimilarOdeV d r (V r) := by
          rw [selfSimilarOdeV_apply, div_le_div_iff₀ hr_pos (hsol r hrJ).2.1]
          have hnum_ge : ((d : ℝ) - 1) * (1 / Real.sqrt 3) * r * (1 - v₀ ^ 2) ≤
              ((d : ℝ) - 1) * (V r * (V r - r) * (1 - V r ^ 2)) := by
            have hd1 := (validSpaceDim_sub_one hd).1
            have h1 : 1 / Real.sqrt 3 ≤ -V r := by rw [neg_div] at hVr_le; linarith
            have h2 : r ≤ r - V r := by linarith [hVr_Ioo.2]
            have h4 := mul_le_mul (mul_le_mul h1 h2 hr_pos.le (by linarith [hVr_Ioo.2]))
              (by nlinarith : 1 - v₀ ^ 2 ≤ 1 - V r ^ 2) (by nlinarith [hv₀.1, hv₀.2])
              (mul_nonneg (by linarith [hVr_Ioo.2]) (by linarith [hr_pos, hVr_Ioo.2]))
            rw [show V r * (V r - r) = (-V r) * (r - V r) by ring]; nlinarith
          calc c * selfSimilarDenom r (V r) ≤ c * (12 * r ^ 2) :=
                mul_le_mul_of_nonneg_left hden_le hc.le
            _ = (((d : ℝ) - 1) * (1 / Real.sqrt 3) * r * (1 - v₀ ^ 2)) * r := by dsimp [c]; ring
            _ ≤ (((d : ℝ) - 1) * (V r * (V r - r) * (1 - V r ^ 2))) * r :=
                mul_le_mul_of_nonneg_right hnum_ge hr_pos.le
        rw [← div_eq_mul_inv]; linarith
    have h3θ := hg_mono ⟨le_rfl, hθ_ge3⟩ ⟨hθ_ge3, le_rfl⟩ hθ_ge3; dsimp only [g] at h3θ
    have hlog : Real.log θ - Real.log 3 = (1 - V 3) / c := by
      rw [show θ = 3 * Real.exp ((1 - V 3) / c) from rfl,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
    have hVθ_ge : 1 ≤ V θ := by
      have : c * (Real.log θ - Real.log 3) = 1 - V 3 := by rw [hlog]; field_simp [hc.ne']
      linarith
    have hθ0 : (0 : ℝ) ≤ θ := by linarith
    exact absurd (hV_neg_all θ (hIci hθ0) hθ0) (by linarith)

private lemma selfSimilar_shockRoot_cross {d : ℕ} (hd : ValidSpaceDim d)
    {v₀ θ_max : ℝ} (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0)
    (hθ_max_gt3 : Real.sqrt 3 < θ_max) {V P : ℝ → ℝ} (hV0 : V 0 = v₀)
    (hsol : ∀ θ ∈ Set.Ico 0 θ_max, V θ ∈ Set.Ioo (-1 : ℝ) 0 ∧ 0 < P θ ∧
      0 < selfSimilarDenom θ (V θ) ∧ HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
      HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ)
    (hV_strict : StrictMonoOn V (Set.Ico 0 θ_max))
    (hescape : ∀ K : Set (Fin 3 → ℝ), IsCompact K → K ⊆ selfSimilarDomain →
      ∀ᶠ t in 𝓝[<] θ_max, ![t, V t, P t] ∉ K) :
    let θ_star := Real.sqrt (v₀ ^ 2 + 3) - v₀
    let f : ℝ → ℝ := fun θ ↦ 3 / (2 * θ) - θ / 2
    θ_star < 3 ∧ Real.sqrt 3 < θ_star ∧ f (Real.sqrt 3) = 0 ∧ f θ_star = v₀ ∧
      StrictAntiOn f (Set.Ioi 0) ∧
      ∃ θ₁ ∈ Set.Ico (Real.sqrt 3) θ_max, θ₁ ≤ θ_star ∧ f θ₁ ≤ V θ₁ := by
  intro θ_star f
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hθ_star_gt3 : Real.sqrt 3 < θ_star := by
    have : Real.sqrt 3 < Real.sqrt (v₀ ^ 2 + 3) :=
      Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [hv₀.2])
    dsimp [θ_star]; linarith [hv₀.2]
  have hθ_star_lt3 : θ_star < 3 := by
    dsimp [θ_star]; rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by linarith [hv₀.1])]; nlinarith [hv₀.1]
  have hf_sqrt3 : f (Real.sqrt 3) = 0 := by
    dsimp [f]; field_simp [hs3_pos.ne']; rw [Real.sq_sqrt (by norm_num)]; ring
  have hf_star : f θ_star = v₀ := by
    dsimp [f, θ_star]; have hpos : 0 < Real.sqrt (v₀ ^ 2 + 3) - v₀ := by linarith [hθ_star_gt3]
    have hsq : Real.sqrt (v₀ ^ 2 + 3) ^ 2 = v₀ ^ 2 + 3 := Real.sq_sqrt (by positivity)
    field_simp [hpos.ne']
    calc 3 - (Real.sqrt (v₀ ^ 2 + 3) - v₀) ^ 2
        = 3 - (Real.sqrt (v₀ ^ 2 + 3) ^ 2 - 2 * v₀ * Real.sqrt (v₀ ^ 2 + 3) + v₀ ^ 2) := by ring
      _ = 2 * v₀ * (Real.sqrt (v₀ ^ 2 + 3) - v₀) := by rw [hsq]; ring
  have hf_anti : StrictAntiOn f (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    dsimp only [f]
    have hdiff : (3 / (2 * x) - x / 2) - (3 / (2 * y) - y / 2) =
        (y - x) * (3 + x * y) / (2 * x * y) := by field_simp [hx.ne', hy.ne']; ring
    have hpos : 0 < (y - x) * (3 + x * y) / (2 * x * y) := by
      have : 0 < y - x := by linarith
      have hx' : 0 < x := hx; have hy' : 0 < y := hy; positivity
    linarith
  refine ⟨hθ_star_lt3, hθ_star_gt3, hf_sqrt3, hf_star, hf_anti, ?_⟩
  by_cases hstar : θ_star < θ_max
  · refine ⟨θ_star, ⟨hθ_star_gt3.le, hstar⟩, le_rfl, ?_⟩
    rw [hf_star, ← hV0]
    exact (hV_strict ⟨le_rfl, hs3_pos.trans hθ_max_gt3⟩
      ⟨(hs3_pos.trans hθ_star_gt3).le, hstar⟩ (hs3_pos.trans hθ_star_gt3)).le
  · have hmax_le : θ_max ≤ θ_star := not_lt.mp hstar; by_contra hnot; push Not at hnot
    let θ₀ := (Real.sqrt 3 + θ_max) / 2
    have hθ₀_gt3 : Real.sqrt 3 < θ₀ := by dsimp [θ₀]; linarith
    have hθ₀_lt : θ₀ < θ_max := by dsimp [θ₀]; linarith
    have hθ₀_pos : 0 < θ₀ := lt_trans hs3_pos hθ₀_gt3
    let c₀ := Real.sqrt 3 * (θ₀ ^ 2 - 1) * (θ₀ - Real.sqrt 3) / (2 * 3 * (3 * Real.sqrt 3 - 1))
    have hc₀ : 0 < c₀ := by
      have : 1 < θ₀ ^ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have : 0 < θ₀ - Real.sqrt 3 := sub_pos.mpr hθ₀_gt3
      have : 0 < 3 * Real.sqrt 3 - 1 := by linarith
      dsimp [c₀]; positivity
    have hgap_all : ∀ θ ∈ Set.Icc θ₀ 3, ∀ Vz : ℝ, Vz ≤ f θ → -1 < Vz → Vz < 0 →
        4 * Real.sqrt 3 * c₀ ≤ selfSimilarDenom θ Vz := by
      intro θ hθ Vz hVzf hVz0 hVz1
      have hθ3 : Real.sqrt 3 < θ := lt_of_lt_of_le hθ₀_gt3 hθ.1
      have hθ_pos : 0 < θ := lt_trans hs3_pos hθ3
      have hden_s : 0 < Real.sqrt 3 * θ - 1 := by nlinarith
      have hgap : c₀ ≤ (Real.sqrt 3 - θ) / (Real.sqrt 3 * θ - 1) - f θ := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hdiff : (Real.sqrt 3 - θ) / (Real.sqrt 3 * θ - 1) - f θ =
            Real.sqrt 3 * (θ ^ 2 - 1) * (θ - Real.sqrt 3) / (2 * θ * (Real.sqrt 3 * θ - 1)) := by
          dsimp [f]; field_simp [hθ_pos.ne', hden_s.ne']
          calc θ * (Real.sqrt 3 - θ) * 2 - (Real.sqrt 3 * θ - 1) * (3 - θ ^ 2)
              = Real.sqrt 3 * θ ^ 3 - 3 * θ ^ 2 - Real.sqrt 3 * θ + 3 := by ring
            _ = Real.sqrt 3 * θ ^ 3 - Real.sqrt 3 ^ 2 * θ ^ 2 - Real.sqrt 3 * θ +
                  Real.sqrt 3 ^ 2 := by rw [h3]
            _ = Real.sqrt 3 * (θ ^ 2 - 1) * (θ - Real.sqrt 3) := by ring
        rw [hdiff]; dsimp [c₀]
        have hnum : Real.sqrt 3 * (θ₀ ^ 2 - 1) * (θ₀ - Real.sqrt 3) ≤
            Real.sqrt 3 * (θ ^ 2 - 1) * (θ - Real.sqrt 3) := by
          rw [mul_assoc (Real.sqrt 3), mul_assoc (Real.sqrt 3)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith [hθ.1, hθ₀_pos])
            (by linarith [hθ.1]) (by linarith [hθ₀_gt3])
            (by nlinarith [hθ.1, hθ₀_gt3, hs3_gt1])) hs3_pos.le
        have hden_ub : 2 * θ * (Real.sqrt 3 * θ - 1) ≤ 2 * 3 * (3 * Real.sqrt 3 - 1) := by
          nlinarith [hθ.2, hθ_pos, hs3_pos]
        have hnum_nn : 0 ≤ Real.sqrt 3 * (θ ^ 2 - 1) * (θ - Real.sqrt 3) := by
          have : 1 ≤ θ ^ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          exact mul_nonneg (mul_nonneg hs3_pos.le (by linarith)) (by linarith [hθ3])
        exact div_le_div₀ hnum_nn hnum (by positivity) hden_ub
      have hF1 : 2 * c₀ ≤ Real.sqrt 3 * (1 - θ * Vz) - (θ - Vz) := by
        have h1 : 2 ≤ Real.sqrt 3 * θ - 1 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have h2 : c₀ ≤ (Real.sqrt 3 - θ) / (Real.sqrt 3 * θ - 1) - Vz := by linarith
        rw [show Real.sqrt 3 * (1 - θ * Vz) - (θ - Vz) =
            (Real.sqrt 3 * θ - 1) * ((Real.sqrt 3 - θ) / (Real.sqrt 3 * θ - 1) - Vz) by
          field_simp [hden_s.ne']; ring]
        exact mul_le_mul h1 h2 hc₀.le (by linarith)
      have hF2 : 2 * Real.sqrt 3 ≤ Real.sqrt 3 * (1 - θ * Vz) + (θ - Vz) := by
        nlinarith [mul_pos hθ_pos (neg_pos.mpr hVz1)]
      rw [selfSimilarDenom_factor]
      calc 4 * Real.sqrt 3 * c₀ = (2 * c₀) * (2 * Real.sqrt 3) := by ring
        _ ≤ _ := mul_le_mul hF1 hF2 (by positivity) (by linarith)
    have hD₀ : 0 < 4 * Real.sqrt 3 * c₀ := by positivity
    have hP_bd := selfSimilar_pressure_bounds hd hθ₀_pos.le (hmax_le.trans hθ_star_lt3.le)
      hD₀ (fun θ hθ ↦ by
        have hθs := hsol θ ⟨hθ₀_pos.le.trans hθ.1, hθ.2⟩
        exact ⟨hθs.1, hθs.2.1, hgap_all θ ⟨hθ.1, hθ.2.le.trans (hmax_le.trans hθ_star_lt3.le)⟩
          (V θ) (hnot θ ⟨hθ₀_gt3.le.trans hθ.1, hθ.2⟩ (hθ.2.le.trans hmax_le)).le
          hθs.1.1 hθs.1.2, hθs.2.2.2.2⟩)
    let p_hi := P θ₀ * Real.exp ((8 * (1 + 3) / (4 * Real.sqrt 3 * c₀)) * (3 - θ₀))
    have hfθ₀_neg : f θ₀ < 0 := by rw [← hf_sqrt3]; exact hf_anti hs3_pos hθ₀_pos hθ₀_gt3
    let S₃ := {z : Fin 3 → ℝ | z 0 ∈ Set.Icc θ₀ 3 ∧ z 1 ∈ Set.Icc v₀ (f θ₀) ∧
      z 2 ∈ Set.Icc (P θ₀) p_hi} ∩ {z : Fin 3 → ℝ | 2 * z 0 * z 1 + z 0 ^ 2 ≤ 3}
    have hS₃_comp : IsCompact S₃ := selfSimilar_compact_box.inter_right
      (isClosed_le (by fun_prop) continuous_const)
    let φ : ℝ → Fin 3 → ℝ := fun t ↦ ![t, V t, P t]
    have hφ_cont : ContinuousOn φ (Set.Icc 0 θ₀) := by
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact continuousOn_id
      · exact fun r hr ↦
          (hsol r ⟨hr.1, hr.2.trans_lt hθ₀_lt⟩).2.2.2.1.continuousAt.continuousWithinAt
      · exact fun r hr ↦
          (hsol r ⟨hr.1, hr.2.trans_lt hθ₀_lt⟩).2.2.2.2.continuousAt.continuousWithinAt
    let K₃ := (φ '' Set.Icc 0 θ₀) ∪ S₃
    have hK₃_comp : IsCompact K₃ := (isCompact_Icc.image_of_continuousOn hφ_cont).union hS₃_comp
    have hK₃_sub : K₃ ⊆ selfSimilarDomain := by
      rintro z (⟨r, hr, rfl⟩ | ⟨hz_box, hz_poly⟩)
      · have hr' := hsol r ⟨hr.1, hr.2.trans_lt hθ₀_lt⟩
        simp only [φ, mem_selfSimilarDomain, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        exact ⟨hr'.1.1, by linarith [hr'.1.2], hr'.2.1, hr'.2.2.1⟩
      · rw [mem_selfSimilarDomain]
        have hz0 : 0 < z 0 := lt_of_lt_of_le hθ₀_pos hz_box.1.1
        have hzf : z 1 ≤ f (z 0) := by
          dsimp only [f]; rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
          linarith [show (z 1 + z 0 / 2) * (2 * z 0) = 2 * z 0 * z 1 + z 0 ^ 2 by ring,
            show 2 * z 0 * z 1 + z 0 ^ 2 ≤ 3 from hz_poly]
        have hz1_neg : z 1 < 0 := lt_of_le_of_lt hz_box.2.1.2 hfθ₀_neg
        have hz1_gt : -1 < z 1 := lt_of_lt_of_le hv₀.1 hz_box.2.1.1
        have hPθ₀ : 0 < P θ₀ := (hsol θ₀ ⟨hθ₀_pos.le, hθ₀_lt⟩).2.1
        exact ⟨hz1_gt, by linarith, lt_of_lt_of_le hPθ₀ hz_box.2.2.1,
          lt_of_lt_of_le hD₀ (hgap_all (z 0) hz_box.1 (z 1) hzf hz1_gt hz1_neg)⟩
    obtain ⟨t, ht_nhds, ht_notK⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hθ_max_gt3) (hescape K₃ hK₃_comp hK₃_sub)).exists
    have ht_pos : 0 ≤ t := (hs3_pos.trans ht_nhds.1).le
    by_cases ht_le : t ≤ θ₀
    · exact ht_notK (Or.inl ⟨t, ⟨ht_pos, ht_le⟩, rfl⟩)
    · have ht_Ico : t ∈ Set.Ico θ₀ θ_max := ⟨(not_le.mp ht_le).le, ht_nhds.2⟩
      have ht_V_lt : V t < f t := hnot t ⟨hθ₀_gt3.le.trans ht_Ico.1, ht_nhds.2⟩
        (ht_nhds.2.le.trans hmax_le)
      have ht_V_le : V t ≤ f θ₀ :=
        ht_V_lt.le.trans (hf_anti.antitoneOn hθ₀_pos (hθ₀_pos.trans_le ht_Ico.1) ht_Ico.1)
      have ht_V_ge : v₀ ≤ V t := hV0 ▸ hV_strict.monotoneOn ⟨le_rfl, hs3_pos.trans hθ_max_gt3⟩
        ⟨ht_pos, ht_nhds.2⟩ ht_pos
      have ht_p := hP_bd t ht_Ico
      have hp_le : P t ≤ p_hi := ht_p.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht_nhds.2, hmax_le, hθ_star_lt3])
          (by positivity))) (hsol θ₀ ⟨hθ₀_pos.le, hθ₀_lt⟩).2.1.le)
      have ht_poly : 2 * t * V t + t ^ 2 ≤ 3 := by
        have ht0 : 0 < t := lt_of_lt_of_le hθ₀_pos ht_Ico.1
        have hmul := mul_le_mul_of_nonneg_left ht_V_lt.le (by positivity : 0 ≤ 2 * t)
        dsimp only [f] at hmul
        have hid : 2 * t * (3 / (2 * t) - t / 2) = 3 - t ^ 2 := by field_simp [ht0.ne']
        linarith
      exact ht_notK (Or.inr ⟨⟨⟨ht_Ico.1, ht_nhds.2.le.trans (hmax_le.trans hθ_star_lt3.le)⟩,
        ⟨ht_V_ge, ht_V_le⟩, ⟨ht_p.1, hp_le⟩⟩, ht_poly⟩)

private lemma selfSimilar_shockRoot_existsUnique {d : ℕ} (hd : ValidSpaceDim d)
    {v₀ θ_max : ℝ} (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0)
    (hθ_max_gt3 : Real.sqrt 3 < θ_max) {V P : ℝ → ℝ} (hV0 : V 0 = v₀)
    (hsol : ∀ θ ∈ Set.Ico 0 θ_max, V θ ∈ Set.Ioo (-1 : ℝ) 0 ∧ 0 < P θ ∧
      0 < selfSimilarDenom θ (V θ) ∧ HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
      HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ)
    (hV_strict : StrictMonoOn V (Set.Ico 0 θ_max))
    (hescape : ∀ K : Set (Fin 3 → ℝ), IsCompact K → K ⊆ selfSimilarDomain →
      ∀ᶠ t in 𝓝[<] θ_max, ![t, V t, P t] ∉ K) :
    Real.sqrt (v₀ ^ 2 + 3) - v₀ < 3 ∧
      (∃! θ_tilde : ℝ, Real.sqrt 3 < θ_tilde ∧ θ_tilde < Real.sqrt (v₀ ^ 2 + 3) - v₀ ∧
        θ_tilde < θ_max ∧ V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2) ∧
      (∀ θ_tilde : ℝ, Real.sqrt 3 < θ_tilde → θ_tilde < Real.sqrt (v₀ ^ 2 + 3) - v₀ →
        θ_tilde < θ_max → V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2 →
        let s_tilde := 1 / θ_tilde; let vPlus := V θ_tilde; let pPlus := P θ_tilde
        let pMinus := pPlus * (3 * (1 - s_tilde ^ 2)) / (9 * s_tilde ^ 2 - 1)
        1 / 3 < s_tilde ∧ s_tilde < 1 / Real.sqrt 3 ∧ 0 < pPlus ∧ pPlus < pMinus ∧
        vPlus ∈ Set.Ioo (-1 : ℝ) 0 ∧
        pPlus / pMinus = (9 * s_tilde ^ 2 - 1) / (3 * (1 - s_tilde ^ 2)) ∧
        vPlus = (3 / 2 : ℝ) * s_tilde - 1 / (2 * s_tilde) ∧
        IsRankineHugoniotJump s_tilde pMinus 0 pPlus vPlus) := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  let θ_star := Real.sqrt (v₀ ^ 2 + 3) - v₀
  let f : ℝ → ℝ := fun θ ↦ 3 / (2 * θ) - θ / 2
  obtain ⟨hθ_star_lt3, hθ_star_gt3, hf_sqrt3, hf_star, hf_anti, θ₁, hθ₁_Ico, hθ₁_le_star,
    hθ₁_ge⟩ := selfSimilar_shockRoot_cross hd hv₀ hθ_max_gt3 hV0 hsol hV_strict hescape
  change f (Real.sqrt 3) = 0 at hf_sqrt3; change f θ_star = v₀ at hf_star
  change StrictAntiOn f (Set.Ioi 0) at hf_anti; change f θ₁ ≤ V θ₁ at hθ₁_ge
  have hf_cont : ContinuousOn f (Set.Icc (Real.sqrt 3) θ₁) :=
    ContinuousOn.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      (fun θ hθ ↦ mul_ne_zero two_ne_zero (lt_of_lt_of_le hs3_pos hθ.1).ne'))
      (continuousOn_id.div continuousOn_const fun _ _ ↦ two_ne_zero)
  have hg_cont : ContinuousOn (fun θ ↦ V θ - f θ) (Set.Icc (Real.sqrt 3) θ₁) :=
    ContinuousOn.sub (fun θ hθ ↦ (hsol θ ⟨hs3_pos.le.trans hθ.1,
      hθ.2.trans_lt hθ₁_Ico.2⟩).2.2.2.1.continuousAt.continuousWithinAt) hf_cont
  have hV_sqrt3_neg : V (Real.sqrt 3) - f (Real.sqrt 3) < 0 := by
    rw [hf_sqrt3, sub_zero]; exact (hsol (Real.sqrt 3) ⟨hs3_pos.le, hθ_max_gt3⟩).1.2
  obtain ⟨θ_tilde, hθ_tilde_Icc, hθ_tilde_eq⟩ := intermediate_value_Icc hθ₁_Ico.1 hg_cont
    ⟨hV_sqrt3_neg.le, sub_nonneg.mpr hθ₁_ge⟩
  have hθ_tilde_gt3 : Real.sqrt 3 < θ_tilde :=
    lt_of_le_of_ne hθ_tilde_Icc.1 (fun h ↦ by linarith [h ▸ hθ_tilde_eq])
  have hθ_tilde_lt_max : θ_tilde < θ_max := lt_of_le_of_lt hθ_tilde_Icc.2 hθ₁_Ico.2
  have hθ_tilde_lt_star : θ_tilde < θ_star := by
    by_cases hstar : θ_star < θ_max
    · rcases eq_or_lt_of_le (hθ_tilde_Icc.2.trans hθ₁_le_star) with rfl | hlt
      · exfalso
        have hV_gt : v₀ < V θ_star := hV0 ▸ hV_strict ⟨le_rfl, hs3_pos.trans hθ_max_gt3⟩
          ⟨(hs3_pos.trans hθ_star_gt3).le, hstar⟩ (hs3_pos.trans hθ_star_gt3)
        linarith [hθ_tilde_eq, hf_star]
      · exact hlt
    · exact lt_of_lt_of_le hθ_tilde_lt_max (not_lt.mp hstar)
  have h_uniq_root : ∀ θ' : ℝ, Real.sqrt 3 < θ' → θ' < θ_star → θ' < θ_max →
      V θ' = f θ' → θ' = θ_tilde := by
    intro θ' h3' _ hmax' heq'
    have hmono_g : StrictMonoOn (fun θ ↦ V θ - f θ) (Set.Ico (Real.sqrt 3) θ_max) :=
      fun x hx y hy hxy ↦ by
        have hx0 : 0 < x := lt_of_lt_of_le hs3_pos hx.1; have hy0 : 0 < y := hx0.trans hxy
        have hVx := hV_strict ⟨hx0.le, hx.2⟩ ⟨hy0.le, hy.2⟩ hxy
        have hfx := hf_anti hx0 hy0 hxy; dsimp only; linarith
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono_g ⟨h3'.le, hmax'⟩ ⟨hθ_tilde_gt3.le, hθ_tilde_lt_max⟩ hlt, heq', hθ_tilde_eq]
    · linarith [hmono_g ⟨hθ_tilde_gt3.le, hθ_tilde_lt_max⟩ ⟨h3'.le, hmax'⟩ hgt, heq', hθ_tilde_eq]
  refine ⟨hθ_star_lt3, ⟨θ_tilde, ⟨hθ_tilde_gt3, hθ_tilde_lt_star, hθ_tilde_lt_max,
    sub_eq_zero.mp hθ_tilde_eq⟩, fun θ' h' ↦ h_uniq_root θ' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2⟩,
    fun θ' h3' hstar' hmax' heq' ↦ ?_⟩
  have hθ'0 : 0 < θ' := hs3_pos.trans h3'
  have hs_lo : 1 / 3 < 1 / θ' := one_div_lt_one_div_of_lt hθ'0 (lt_trans hstar' hθ_star_lt3)
  have hs_hi : 1 / θ' < 1 / Real.sqrt 3 := one_div_lt_one_div_of_lt hs3_pos h3'
  have hpPlus : 0 < P θ' := (hsol θ' ⟨hθ'0.le, hmax'⟩).2.1
  have hjb := shockJumpValues_bounds hs_lo hs_hi hpPlus
  have hs_pos : 0 < 1 / θ' := by linarith
  have hs_lt1 : 1 / θ' < 1 := lt_trans hs_hi ((div_lt_one hs3_pos).mpr hs3_gt1)
  have hv_eq : V θ' = (3 / 2 : ℝ) * (1 / θ') - 1 / (2 * (1 / θ')) := by
    rw [heq']; field_simp [hθ'0.ne']
  have hp_m_pos : 0 < P θ' * (3 * (1 - (1 / θ') ^ 2)) / (9 * (1 / θ') ^ 2 - 1) := by
    linarith [hjb.1, hjb.2.1]
  have hrh := (rankineHugoniot_threeShock_iff ⟨hs_pos, hs_lt1⟩ hp_m_pos hpPlus
    (abs_lt.mpr ⟨(hv_eq ▸ hjb.2.2.1).1, by linarith [(hv_eq ▸ hjb.2.2.1).2]⟩)
    (hv_eq ▸ hjb.2.2.1).2.ne hjb.2.1).mp (hv_eq ▸ hjb.2.2.2)
  exact ⟨hs_lo, hs_hi, hpPlus, hjb.2.1, hv_eq ▸ hjb.2.2.1, hrh.1, hv_eq, hv_eq ▸ hjb.2.2.2⟩

/-- Global forward existence up to `θ_max > √3`, uniqueness on `[0, T)`, and existence and
uniqueness of the 3-shock root `θ_tilde ∈ (√3, √(v₀² + 3) - v₀)` satisfying `\eqref{vvalue}`
and Rankine–Hugoniot jump relations `\eqref{pplus}`, `\eqref{ungl}`, `\eqref{shockvalues}`. -/
theorem existsUnique_selfSimilarSolution_and_shockRoot {d : ℕ} (hd : ValidSpaceDim d)
    {v₀ p₀ : ℝ} (hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0) (hp₀ : 0 < p₀) :
    ∃ (a θ_max : ℝ) (V P : ℝ → ℝ),
      a < 0 ∧ Real.sqrt 3 < θ_max ∧ V 0 = v₀ ∧ P 0 = p₀ ∧
      (∀ θ ∈ Set.Ioo a θ_max,
        V θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ) ∧
        HasDerivAt V (selfSimilarOdeV d θ (V θ)) θ ∧
        HasDerivAt P (selfSimilarOdeP d θ (V θ) (P θ)) θ) ∧
      (∀ θ ∈ Set.Ico 0 θ_max,
        V θ ∈ Set.Ioo (-1 : ℝ) 0 ∧ 0 < P θ ∧ 0 < selfSimilarDenom θ (V θ)) ∧
      (∀ (T : ℝ) (V₁ P₁ : ℝ → ℝ), 0 < T → V₁ 0 = v₀ → P₁ 0 = p₀ →
        (∀ θ ∈ Set.Ico 0 T, V₁ θ ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < P₁ θ ∧
          0 < selfSimilarDenom θ (V₁ θ) ∧
          HasDerivWithinAt V₁ (selfSimilarOdeV d θ (V₁ θ)) (Set.Ici 0) θ ∧
          HasDerivWithinAt P₁ (selfSimilarOdeP d θ (V₁ θ) (P₁ θ)) (Set.Ici 0) θ) →
        T ≤ θ_max ∧ Set.EqOn V₁ V (Set.Ico 0 T) ∧ Set.EqOn P₁ P (Set.Ico 0 T)) ∧
      Real.sqrt (v₀ ^ 2 + 3) - v₀ < 3 ∧
      (∃! θ_tilde : ℝ, Real.sqrt 3 < θ_tilde ∧ θ_tilde < Real.sqrt (v₀ ^ 2 + 3) - v₀ ∧
        θ_tilde < θ_max ∧ V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2) ∧
      (∀ θ_tilde : ℝ, Real.sqrt 3 < θ_tilde → θ_tilde < Real.sqrt (v₀ ^ 2 + 3) - v₀ →
        θ_tilde < θ_max → V θ_tilde = 3 / (2 * θ_tilde) - θ_tilde / 2 →
        let s_tilde := 1 / θ_tilde; let vPlus := V θ_tilde; let pPlus := P θ_tilde
        let pMinus := pPlus * (3 * (1 - s_tilde ^ 2)) / (9 * s_tilde ^ 2 - 1)
        1 / 3 < s_tilde ∧ s_tilde < 1 / Real.sqrt 3 ∧ 0 < pPlus ∧ pPlus < pMinus ∧
        vPlus ∈ Set.Ioo (-1 : ℝ) 0 ∧
        pPlus / pMinus = (9 * s_tilde ^ 2 - 1) / (3 * (1 - s_tilde ^ 2)) ∧
        vPlus = (3 / 2 : ℝ) * s_tilde - 1 / (2 * s_tilde) ∧
        IsRankineHugoniotJump s_tilde pMinus 0 pPlus vPlus) := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq, hescape⟩ :=
    selfSimilar_maximal_solution d ⟨hv₀.1, by linarith [hv₀.2]⟩ hp₀
  let V : ℝ → ℝ := fun θ ↦ γ θ 1; let P : ℝ → ℝ := fun θ ↦ γ θ 2
  have hV0 : V 0 = v₀ := by simp [V, hγ0]
  have hP0 : P 0 = p₀ := by simp [P, hγ0]
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  obtain ⟨-, h3J, hV_neg_all⟩ :=
    selfSimilar_neg_on_nonneg hd hv₀ hp₀ hJ_open hJ_ord h0J hγ0 hγ_sol hescape
  have hV_Ioo_all : ∀ θ ∈ J, 0 ≤ θ → V θ ∈ Set.Ioo (-1 : ℝ) 0 := fun θ hθJ hθ0 ↦
    ⟨(hγ_sol θ hθJ).2.1.1, hV_neg_all θ hθJ hθ0⟩
  have hV_strict : StrictMonoOn V (J ∩ Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (hJ_ord.convex.inter (convex_Ici 0))
      (fun θ hθ ↦ (hγ_sol θ hθ.1).2.2.2.2.1.continuousAt.continuousWithinAt)
      (fun θ hθ ↦ (hγ_sol θ (interior_subset hθ).1).2.2.2.2.1.hasDerivWithinAt) (fun θ hθ ↦ ?_)
    have hθm := interior_subset hθ
    exact selfSimilarOdeV_pos_of_neg hd hθm.2 (hV_Ioo_all θ hθm.1 hθm.2).1
      (hV_Ioo_all θ hθm.1 hθm.2).2 (hγ_sol θ hθm.1).2.2.2.1
  have hBdd := selfSimilar_bddAbove hd hv₀ hJ_ord h0J hV0
    (fun θ hθ ↦ ⟨(hγ_sol θ hθ).2.1, (hγ_sol θ hθ).2.2.2.1, (hγ_sol θ hθ).2.2.2.2.1⟩)
    hV_neg_all hV_strict
  let θ_max := sSup J; have hlub := isLUB_csSup ⟨0, h0J⟩ hBdd
  have hθ_max_gt3 : Real.sqrt 3 < θ_max := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open (Real.sqrt 3) h3J
    rw [Real.ball_eq_Ioo] at hball
    exact lt_of_lt_of_le (by linarith : Real.sqrt 3 < Real.sqrt 3 + δ / 2)
      (hlub.1 (hball ⟨by linarith, by linarith⟩))
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball₀
  let a := -(ε₀ / 2); have ha0 : a < 0 := by dsimp [a]; linarith
  have haJ : a ∈ J := hball₀ ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hIoo_sub : Set.Ioo a θ_max ⊆ J := fun θ hθ ↦ by
    obtain ⟨s, hs, hθs, -⟩ := hlub.exists_between hθ.2
    exact hJ_ord.out haJ hs ⟨hθ.1.le, hθs.le⟩
  have hIco_sub : Set.Ico 0 θ_max ⊆ J := fun θ hθ ↦ hIoo_sub ⟨ha0.trans_le hθ.1, hθ.2⟩
  have hesc' : ∀ K : Set (Fin 3 → ℝ), IsCompact K → K ⊆ selfSimilarDomain →
      ∀ᶠ t in 𝓝[<] θ_max, ![t, V t, P t] ∉ K := by
    intro K hK hK_sub
    filter_upwards [Ioo_mem_nhdsLT hθ_max_gt3, hescape hBdd K hK hK_sub] with t ht hnot
    have htJ := hIco_sub ⟨(hs3_pos.trans ht.1).le, ht.2⟩
    have hγ_eq : ![t, V t, P t] = γ t := by
      ext i; fin_cases i
      · exact (hγ_sol t htJ).1.symm
      · rfl
      · rfl
    rwa [hγ_eq]
  obtain ⟨hstar_lt3, h_uniq_root, h_jump⟩ := selfSimilar_shockRoot_existsUnique hd hv₀
    hθ_max_gt3 hV0 (fun θ hθ ↦ let h := hγ_sol θ (hIco_sub hθ); ⟨hV_Ioo_all θ (hIco_sub hθ) hθ.1,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (hV_strict.mono fun θ hθ ↦ ⟨hIco_sub hθ, hθ.1⟩) hesc'
  refine ⟨a, θ_max, V, P, ha0, hθ_max_gt3, hV0, hP0, fun θ hθ ↦ (hγ_sol θ (hIoo_sub hθ)).2,
    fun θ hθ ↦ ⟨hV_Ioo_all θ (hIco_sub hθ) hθ.1, (hγ_sol θ (hIco_sub hθ)).2.2.1,
      (hγ_sol θ (hIco_sub hθ)).2.2.2.1⟩, fun T V₁ P₁ hT hV₁0 hP₁0 hsol ↦ ?_,
    hstar_lt3, h_uniq_root, h_jump⟩
  obtain ⟨hsub, heqV, heqP⟩ := huniq T V₁ P₁ hT hV₁0 hP₁0 hsol
  have hT_le : T ≤ θ_max := by
    by_contra hlt
    exact absurd (hlub.1 (hsub ⟨by linarith [hs3_pos, hθ_max_gt3, hT],
      show (θ_max + T) / 2 < T by linarith⟩)) (by linarith)
  exact ⟨hT_le, heqV, heqP⟩

end SelfSimilarODE

end Papers.arxiv_2508_21427
