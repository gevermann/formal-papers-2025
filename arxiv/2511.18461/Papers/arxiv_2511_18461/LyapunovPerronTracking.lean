module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_18461.LyapunovPerronForward

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Sided Lyapunov–Perron Contraction and Asymptotic Completeness

Extends `LyapunovPerronForward.lean` with the two-sided contraction operator
$\mathcal{T} = (\mathcal{T}_-, \mathcal{T}_+)$ on $\mathcal{C}_\beta^- \times \mathcal{C}_\beta^+$,
the tracking point $\tilde{x}(\omega) = \psi^*(0) \in \mathscr{M}(\omega)$, joint measurability
via Picard iteration, and Step 3 asymptotic completeness (`3-4.8`) of Theorems 4.1–4.2 of Wu and
Shu (`arXiv:2511.18461v1`).

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Theorem 4.1 Step 3 two-sided fixed point & asymptotic completeness (`\label{3-4.7}`,
    `\label{3-4.8}`, lines 615–638): `twoSidedOperator`, `twoSidedFixedPoint`, `lpTrackPoint`,
    `lpTrackPoint_properties`, `norm_twoSidedFixedPoint_snd_le`,
    `hasAsymptoticCompleteness_lpGraph`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Two-Sided Contraction `(T_-, T_+)` and Step 3 Asymptotic Completeness (`3-4.8`) -/

section TwoSidedAndAsymptoticCompleteness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Combined two-sided weighted drift: `backWeightedDrift` for $s \le 0$ and
`fwdWeightedDeltaDrift` for $s > 0$. -/
noncomputable def combWeightedDrift {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ)
    (ψ : BackCurveSpace A σ) (φ : FwdCurveSpace A σ) (s : ℝ) : H :=
  if s ≤ 0 then backWeightedDrift β z F ψ s else fwdWeightedDeltaDrift β z F u_ref φ s

lemma combWeightedDrift_of_nonpos {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ)
    (ψ : BackCurveSpace A σ) (φ : FwdCurveSpace A σ) {s : ℝ} (hs : s ≤ 0) :
    combWeightedDrift β z F u_ref ψ φ s = backWeightedDrift β z F ψ s := by
  simp [combWeightedDrift, hs]

lemma combWeightedDrift_of_pos {A : DiscretePositiveOperator H} {σ : ℝ}
    (β : ℝ) (z : ℝ → ℝ) (F : FractionalPowerSpace A σ → H)
    (u_ref : ℝ → FractionalPowerSpace A σ)
    (ψ : BackCurveSpace A σ) (φ : FwdCurveSpace A σ) {s : ℝ} (hs : 0 < s) :
    combWeightedDrift β z F u_ref ψ φ s = fwdWeightedDeltaDrift β z F u_ref φ s := by
  simp [combWeightedDrift, not_le.mpr hs]

theorem aestronglyMeasurable_combWeightedDrift {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    {u_ref : ℝ → FractionalPowerSpace A σ} (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (ψ : BackCurveSpace A σ) (φ : FwdCurveSpace A σ) :
    AEStronglyMeasurable (combWeightedDrift β z F u_ref ψ φ) volume := by
  have heq : combWeightedDrift β z F u_ref ψ φ =
      Set.indicator (Set.Iic 0) (backWeightedDrift β z F ψ) +
        Set.indicator (Set.Ioi 0) (fwdWeightedDeltaDrift β z F u_ref φ) := by
    ext s; by_cases hs : s ≤ 0
    · simp [combWeightedDrift_of_nonpos _ _ _ _ _ _ hs, hs, not_lt.mpr hs]
    · push Not at hs
      simp [combWeightedDrift_of_pos _ _ _ _ _ _ hs, hs, not_le.mpr hs]
  rw [heq]
  exact ((aestronglyMeasurable_backWeightedDrift hF β hz ψ).indicator measurableSet_Iic).add
    ((aestronglyMeasurable_fwdWeightedDeltaDrift hF β hz hu_cont φ).indicator measurableSet_Ioi)

theorem norm_combWeightedDrift_sub_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (u_ref : ℝ → FractionalPowerSpace A σ)
    (p₁ p₂ : BackCurveSpace A σ × FwdCurveSpace A σ) (s : ℝ) :
    ‖combWeightedDrift β z F u_ref p₁.1 p₁.2 s - combWeightedDrift β z F u_ref p₂.1 p₂.2 s‖ ≤
      L * dist p₁ p₂ := by
  by_cases hs : s ≤ 0
  · rw [combWeightedDrift_of_nonpos _ _ _ _ _ _ hs, combWeightedDrift_of_nonpos _ _ _ _ _ _ hs]
    exact (norm_backWeightedDrift_sub_le hF β z p₁.1 p₂.1 s).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_max_left _ _) hF.L_pos.le)
  · push Not at hs
    rw [combWeightedDrift_of_pos _ _ _ _ _ _ hs, combWeightedDrift_of_pos _ _ _ _ _ _ hs]
    exact (norm_fwdWeightedDeltaDrift_sub_le hF β z u_ref p₁.2 p₂.2 s).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_max_right _ _) hF.L_pos.le)

theorem norm_combWeightedDrift_le {A : DiscretePositiveOperator H} {σ L : ℝ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (β : ℝ) (z : ℝ → ℝ) (u_ref : ℝ → FractionalPowerSpace A σ)
    (p : BackCurveSpace A σ × FwdCurveSpace A σ) (s : ℝ) :
    ‖combWeightedDrift β z F u_ref p.1 p.2 s‖ ≤ L * max ‖p.1‖ ‖p.2‖ := by
  by_cases hs : s ≤ 0
  · rw [combWeightedDrift_of_nonpos _ _ _ _ _ _ hs]
    exact (norm_backWeightedDrift_le hF β z p.1 s).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hF.L_pos.le)
  · push Not at hs
    rw [combWeightedDrift_of_pos _ _ _ _ _ _ hs]
    exact (norm_fwdWeightedDeltaDrift_le hF β z u_ref p.2 s).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hF.L_pos.le)

section TwoSidedFixedParams
variable (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ}
  {F : FractionalPowerSpace A σ → H} {β : ℝ} {z : ℝ → ℝ}
  {u_ref : ℝ → FractionalPowerSpace A σ}

/-- Combined two-sided Lyapunov–Perron contraction operator
$\mathcal{T} = (\mathcal{T}_-, \mathcal{T}_+)$ on `BackCurveSpace A σ × FwdCurveSpace A σ`,
contracting with constant `lpContractionConst ≤ μ < 1` for all $\mu \in (0, 1)$. -/
noncomputable def twoSidedOperator (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (x : FractionalPowerSpace A σ)
    (p : BackCurveSpace A σ × FwdCurveSpace A σ) : BackCurveSpace A σ × FwdCurveSpace A σ :=
  let g := combWeightedDrift β z F u_ref p.1 p.2
  have hg_m := aestronglyMeasurable_combWeightedDrift hF β hz hu_cont p.1 p.2
  have hg_b := norm_combWeightedDrift_le hF β z u_ref p
  have hsum : (L * max ‖p.1‖ ‖p.2‖) * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
      (L * max ‖p.1‖ ‖p.2‖) * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β)) = lpContractionConst A σ L N β * max ‖p.1‖ ‖p.2‖ := by
    rw [lpContractionConst_def]; ring
  have c2 : Continuous fun t : Set.Ici (0 : ℝ) ↦
      -(Real.exp (β * t.1) • expNegAHigh A σ N t.1 x) :=
    (((((continuous_const (y := β)).mul continuous_subtype_val).rexp).smul
      ((continuous_expNegAHigh_apply A σ N x).comp
        (continuous_real_toNNReal.comp continuous_subtype_val))).congr fun ⟨t, ht⟩ ↦ by
      change Real.exp (β * t) • expNegAHigh A σ N (Real.toNNReal t : ℝ) x =
        Real.exp (β * t) • expNegAHigh A σ N t x
      rw [Real.coe_toNNReal t ht]).neg
  (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Set.Iic (0 : ℝ) ↦
        Real.exp (β * t.1) • expNegALow A σ N t.1 x +
        lowModeFwdIntegral A σ N β g t.1 + highModeIntegral A σ N β g t.1)
      ((((((continuous_const.mul continuous_id).rexp).smul
            (continuous_expNegALow_apply A σ N x)).add
          (continuous_lowModeFwdIntegral A hN hF.σ_nonneg hβ.1 hg_m hg_b)).add
        (continuous_highModeIntegral A N hF.σ_nonneg hF.σ_lt_one hβ.2 hg_m hg_b)).comp
          continuous_subtype_val)
      (‖x‖ + lpContractionConst A σ L N β * max ‖p.1‖ ‖p.2‖)
      (fun ⟨t, ht⟩ ↦
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add (norm_exp_mul_expNegALow_le A hN hβ.1 ht x)
            (norm_lowModeFwdIntegral_le A hN hF.σ_nonneg hβ.1 hg_m hg_b t))
            (norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hg_m hg_b t)).trans_eq
            (by linarith))),
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Set.Ici (0 : ℝ) ↦
        -(Real.exp (β * t.1) • expNegAHigh A σ N t.1 x) +
        lowModeFwdIntegral A σ N β g t.1 + highModeIntegral A σ N β g t.1)
      ((c2.add ((continuous_lowModeFwdIntegral A hN hF.σ_nonneg hβ.1 hg_m hg_b).comp
          continuous_subtype_val)).add
        ((continuous_highModeIntegral A N hF.σ_nonneg hF.σ_lt_one hβ.2 hg_m hg_b).comp
          continuous_subtype_val))
      (‖x‖ + lpContractionConst A σ L N β * max ‖p.1‖ ‖p.2‖)
      (fun ⟨t, ht⟩ ↦ by
        have h1 : ‖-(Real.exp (β * t) • expNegAHigh A σ N t x)‖ ≤ ‖x‖ := by
          rw [norm_neg]; exact norm_exp_mul_expNegAHigh_le A N hβ.2 ht x
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          ((add_le_add (add_le_add h1
            (norm_lowModeFwdIntegral_le A hN hF.σ_nonneg hβ.1 hg_m hg_b t))
            (norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hg_m hg_b t)).trans_eq
            (by linarith))))

@[simp] theorem twoSidedOperator_fst_apply (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (x : FractionalPowerSpace A σ)
    (p : BackCurveSpace A σ × FwdCurveSpace A σ) (t : Set.Iic (0 : ℝ)) :
    (twoSidedOperator A hN hF hz hu_cont hβ x p).1 t =
      Real.exp (β * t.1) • expNegALow A σ N t.1 x +
      lowModeFwdIntegral A σ N β (combWeightedDrift β z F u_ref p.1 p.2) t.1 +
      highModeIntegral A σ N β (combWeightedDrift β z F u_ref p.1 p.2) t.1 := by rfl

@[simp] theorem twoSidedOperator_snd_apply (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (x : FractionalPowerSpace A σ)
    (p : BackCurveSpace A σ × FwdCurveSpace A σ) (t : Set.Ici (0 : ℝ)) :
    (twoSidedOperator A hN hF hz hu_cont hβ x p).2 t =
      -(Real.exp (β * t.1) • expNegAHigh A σ N t.1 x) +
      lowModeFwdIntegral A σ N β (combWeightedDrift β z F u_ref p.1 p.2) t.1 +
      highModeIntegral A σ N β (combWeightedDrift β z F u_ref p.1 p.2) t.1 := by rfl

theorem contractingWith_twoSidedOperator (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (x : FractionalPowerSpace A σ) :
    ContractingWith ⟨lpContractionConst A σ L N β,
        lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ⟩
      (twoSidedOperator A hN hF hz hu_cont hβ x) := by
  refine ⟨by exact_mod_cast hcontr, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  let g₁ := combWeightedDrift β z F u_ref p₁.1 p₁.2
  let g₂ := combWeightedDrift β z F u_ref p₂.1 p₂.2
  let dg := g₁ - g₂
  have hg₁_m := aestronglyMeasurable_combWeightedDrift hF β hz hu_cont p₁.1 p₁.2
  have hg₂_m := aestronglyMeasurable_combWeightedDrift hF β hz hu_cont p₂.1 p₂.2
  have hg₁_b := norm_combWeightedDrift_le hF β z u_ref p₁
  have hg₂_b := norm_combWeightedDrift_le hF β z u_ref p₂
  have hdg_m := hg₁_m.sub hg₂_m
  have hdg_b := norm_combWeightedDrift_sub_le hF β z u_ref p₁ p₂
  have hC_nn : 0 ≤ lpContractionConst A σ L N β * dist p₁ p₂ :=
    mul_nonneg (lpContractionConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ) dist_nonneg
  have hpt_bound : ∀ t : ℝ,
      ‖(lowModeFwdIntegral A σ N β g₁ t - lowModeFwdIntegral A σ N β g₂ t) +
        (highModeIntegral A σ N β g₁ t - highModeIntegral A σ N β g₂ t)‖ ≤
      lpContractionConst A σ L N β * dist p₁ p₂ := fun t ↦ by
    have hlow : lowModeFwdIntegral A σ N β g₁ t - lowModeFwdIntegral A σ N β g₂ t =
        lowModeFwdIntegral A σ N β dg t := by
      rw [lowModeFwdIntegral_def, lowModeFwdIntegral_def, lowModeFwdIntegral_def, neg_sub_neg,
        ← neg_sub, ← integral_sub
          (integrableOn_lowIntegrand_Ici A hN hF.σ_nonneg hβ.1 t hg₁_m hg₁_b)
          (integrableOn_lowIntegrand_Ici A hN hF.σ_nonneg hβ.1 t hg₂_m hg₂_b)]
      congr 1; refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
      dsimp only [dg, g₁, g₂, Pi.sub_apply]; rw [map_sub, smul_sub]
    have hhigh : highModeIntegral A σ N β g₁ t - highModeIntegral A σ N β g₂ t =
        highModeIntegral A σ N β dg t := by
      rw [highModeIntegral_def, highModeIntegral_def, highModeIntegral_def, ← integral_sub
          (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg₁_m hg₁_b)
          (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg₂_m hg₂_b)]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      dsimp only [dg, g₁, g₂, Pi.sub_apply]; rw [map_sub, smul_sub]
    rw [hlow, hhigh]
    have h2 := norm_lowModeFwdIntegral_le A hN hF.σ_nonneg hβ.1 hdg_m hdg_b t
    have h3 := norm_highModeIntegral_le A N hF.σ_nonneg hF.σ_lt_one hβ.2 hdg_m hdg_b t
    have hsum : (L * dist p₁ p₂) * (A.eig (N - 1)) ^ σ / (β - A.eig (N - 1)) +
        (L * dist p₁ p₂) * (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β) ^ (1 - σ) +
          (A.eig N) ^ σ / (A.eig N - β)) = lpContractionConst A σ L N β * dist p₁ p₂ := by
      rw [lpContractionConst_def]; ring
    exact (norm_add_le _ _).trans ((add_le_add h2 h3).trans_eq hsum)
  change max (dist _ _) (dist _ _) ≤ lpContractionConst A σ L N β * dist p₁ p₂
  refine max_le ?_ ?_
  · rw [dist_eq_norm, BoundedContinuousFunction.norm_le hC_nn]; intro ⟨t, ht⟩
    have hsub : ((twoSidedOperator A hN hF hz hu_cont hβ x p₁).1 -
        (twoSidedOperator A hN hF hz hu_cont hβ x p₂).1) ⟨t, ht⟩ =
        (lowModeFwdIntegral A σ N β g₁ t - lowModeFwdIntegral A σ N β g₂ t) +
        (highModeIntegral A σ N β g₁ t - highModeIntegral A σ N β g₂ t) := by
      simp only [sub_apply, twoSidedOperator_fst_apply]; abel
    rw [hsub]; exact hpt_bound t
  · rw [dist_eq_norm, BoundedContinuousFunction.norm_le hC_nn]; intro ⟨t, ht⟩
    have hsub : ((twoSidedOperator A hN hF hz hu_cont hβ x p₁).2 -
        (twoSidedOperator A hN hF hz hu_cont hβ x p₂).2) ⟨t, ht⟩ =
        (lowModeFwdIntegral A σ N β g₁ t - lowModeFwdIntegral A σ N β g₂ t) +
        (highModeIntegral A σ N β g₁ t - highModeIntegral A σ N β g₂ t) := by
      simp only [sub_apply, twoSidedOperator_snd_apply]; abel
    rw [hsub]; exact hpt_bound t

/-- Unique two-sided fixed point $(\psi^*, \varphi^*)$ of `twoSidedOperator`. -/
noncomputable def twoSidedFixedPoint (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (x : FractionalPowerSpace A σ) : BackCurveSpace A σ × FwdCurveSpace A σ :=
  (contractingWith_twoSidedOperator A hN hF hz hu_cont hβ hcontr x).fixedPoint _

/-- Tracking point $\tilde{x} = \psi^*(0) \in \mathscr{M}(z)$ for Step 3 asymptotic
completeness. -/
noncomputable def lpTrackPoint (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (x : FractionalPowerSpace A σ) : FractionalPowerSpace A σ :=
  (twoSidedFixedPoint A hN hF hz hu_cont hβ hcontr x).1 ⟨0, le_rfl⟩

theorem lpTrackPoint_properties (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (x : FractionalPowerSpace A σ) :
    let x_tilde := lpTrackPoint A hN hF hz hu_cont hβ hcontr x
    let φ_star := (twoSidedFixedPoint A hN hF hz hu_cont hβ hcontr x).2
    x_tilde = (projPSub A σ N x_tilde : FractionalPowerSpace A σ) +
        (lpGraphMap A hN hF hz hβ hcontr (projPSub A σ N x_tilde) : FractionalPowerSpace A σ) ∧
      φ_star ⟨0, le_rfl⟩ = x_tilde - x ∧
      φ_star = fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr (projQ A σ N (x_tilde - x)) := by
  set p_star := twoSidedFixedPoint A hN hF hz hu_cont hβ hcontr x
  set ψ_star := p_star.1; set φ_star := p_star.2
  set g := combWeightedDrift β z F u_ref ψ_star φ_star
  have hfp : twoSidedOperator A hN hF hz hu_cont hβ x p_star = p_star :=
    (contractingWith_twoSidedOperator A hN hF hz hu_cont hβ hcontr x).fixedPoint_isFixedPt
  have hfp1 : (twoSidedOperator A hN hF hz hu_cont hβ x p_star).1 = ψ_star := congrArg Prod.fst hfp
  have hfp2 : (twoSidedOperator A hN hF hz hu_cont hβ x p_star).2 = φ_star := congrArg Prod.snd hfp
  have hg_m := aestronglyMeasurable_combWeightedDrift hF β hz hu_cont ψ_star φ_star
  have hg_b := norm_combWeightedDrift_le hF β z u_ref p_star
  have hsub0 : ψ_star ⟨0, le_rfl⟩ - φ_star ⟨0, le_rfl⟩ = x := by
    have h1 := DFunLike.congr_fun hfp1 ⟨0, le_rfl⟩
    have h2 := DFunLike.congr_fun hfp2 ⟨0, le_rfl⟩
    rw [← h1, ← h2, twoSidedOperator_fst_apply, twoSidedOperator_snd_apply]
    simp only [mul_zero, Real.exp_zero, one_smul, expNegALow_zero, expNegAHigh_zero]
    rw [show (projP A σ N x + lowModeFwdIntegral A σ N β g 0 + highModeIntegral A σ N β g 0) -
        (-projQ A σ N x + lowModeFwdIntegral A σ N β g 0 + highModeIntegral A σ N β g 0) =
        projP A σ N x + projQ A σ N x by abel, projP_add_projQ]
  have hφ0 : φ_star ⟨0, le_rfl⟩ = ψ_star ⟨0, le_rfl⟩ - x := by rw [← hsub0]; abel
  set v0 := lowModeFwdIntegral A σ N β g 0
  have hψ_fp : lpOperator A hN hF hz hβ (x + v0) ψ_star = ψ_star := by
    ext ⟨t, ht⟩ : 1; have ht0 : t ≤ 0 := ht
    rw [← DFunLike.congr_fun hfp1 ⟨t, ht⟩, twoSidedOperator_fst_apply, lpOperator_apply,
      lowModeFwdIntegral_eq_shift A hN hF.σ_nonneg hβ.1 hg_m hg_b t, map_add, smul_add]
    have hlow_eq : lowModeBackIntegral A σ N β g t =
        lowModeBackIntegral A σ N β (backWeightedDrift β z F ψ_star) t := by
      rw [lowModeBackIntegral_def, lowModeBackIntegral_def]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : s ≤ 0 := by rcases Set.mem_uIcc.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      simp [g, combWeightedDrift_of_nonpos _ _ _ _ _ _ hs0]
    have hhigh_eq : highModeIntegral A σ N β g t =
        highModeIntegral A σ N β (backWeightedDrift β z F ψ_star) t := by
      rw [highModeIntegral_def, highModeIntegral_def]
      refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
      simp [g, combWeightedDrift_of_nonpos _ _ _ _ _ _ (le_trans hs ht0)]
    rw [hlow_eq, hhigh_eq]; abel
  have hψ_uniq := lpFixedPointWeighted_unique A hN hF hz hβ hcontr (x + v0) hψ_fp
  have hP_eq : projP A σ N (ψ_star ⟨0, le_rfl⟩) = projP A σ N (x + v0) := by
    have := projP_lpFixedPoint_zero A hN hF hz hβ hcontr (x + v0)
    rwa [lpFixedPoint_def, fromWeightedBack_zero, ← hψ_uniq] at this
  have hψ_mem : ψ_star ⟨0, le_rfl⟩ =
      (projPSub A σ N (ψ_star ⟨0, le_rfl⟩) : FractionalPowerSpace A σ) +
      (lpGraphMap A hN hF hz hβ hcontr (projPSub A σ N (ψ_star ⟨0, le_rfl⟩)) :
        FractionalPowerSpace A σ) := by
    have hlp_same : lpOperator A hN hF hz hβ
        (projPSub A σ N (ψ_star ⟨0, le_rfl⟩) : FractionalPowerSpace A σ) ψ_star = ψ_star := by
      have hsub : lpOperator A hN hF hz hβ
          (projPSub A σ N (ψ_star ⟨0, le_rfl⟩) : FractionalPowerSpace A σ) ψ_star =
          lpOperator A hN hF hz hβ (x + v0) ψ_star := by
        ext ⟨t, ht⟩ : 1
        simp only [lpOperator_apply]
        have hL : ∀ u, expNegALow A σ N t (projP A σ N u) = expNegALow A σ N t u := fun u ↦ by
          simpa [add_zero, expNegALow_zero] using
            (DFunLike.congr_fun (expNegALow_add A σ N t 0) u).symm
        rw [coe_projPSub, hP_eq, hL]
      exact hsub.trans hψ_fp
    have huniq2 := lpFixedPointWeighted_unique A hN hF hz hβ hcontr _ hlp_same
    have h0 := lpFixedPoint_zero_eq A hN hF hz hβ hcontr (projPSub A σ N (ψ_star ⟨0, le_rfl⟩))
    rwa [lpFixedPoint_def, fromWeightedBack_zero, ← huniq2] at h0
  set w0 := highModeIntegral A σ N β g 0
  have hQ_w0 : projQ A σ N (ψ_star ⟨0, le_rfl⟩) = w0 := by
    have h1 := DFunLike.congr_fun hfp1 ⟨0, le_rfl⟩
    rw [← h1, twoSidedOperator_fst_apply]
    simp only [mul_zero, Real.exp_zero, one_smul, expNegALow_zero, map_add, projQ_projP, zero_add]
    have hQv0 : projQ A σ N (lowModeFwdIntegral A σ N β g 0) = 0 := by
      rw [lowModeFwdIntegral_def, map_neg,
        ← (projQ A σ N).integral_comp_comm
          (integrableOn_lowIntegrand_Ici A hN hF.σ_nonneg hβ.1 0 hg_m hg_b)]
      have h0 : ∫ s in Set.Ici (0 : ℝ), projQ A σ N (Real.exp (β * (0 - s)) •
          expNegALowFromH A σ N (0 - s) (g s)) = 0 := by simp
      rw [h0, neg_zero]
    have hQw0 : projQ A σ N w0 = w0 := by
      dsimp only [w0]
      rw [highModeIntegral_def,
        ← (projQ A σ N).integral_comp_comm
          (integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 0 hg_m hg_b)]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [g]
    rw [hQv0, zero_add, hQw0]
  have hφ_fp : fwdOperator A hN hF hz hu_cont hβ (projQ A σ N (ψ_star ⟨0, le_rfl⟩ - x)) φ_star =
      φ_star := by
    ext ⟨t, ht⟩ : 1; have ht0 : 0 ≤ t := ht
    rw [← DFunLike.congr_fun hfp2 ⟨t, ht⟩, twoSidedOperator_snd_apply, fwdOperator_apply]
    have hlow_eq : lowModeFwdIntegral A σ N β g t =
        lowModeFwdIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ_star) t := by
      rw [lowModeFwdIntegral_def, lowModeFwdIntegral_def,
        MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      simp [g, combWeightedDrift_of_pos _ _ _ _ _ _ (lt_of_le_of_lt ht0 hs)]
    have hhigh_split : highModeIntegral A σ N β g t =
        Real.exp (β * t) • expNegAHigh A σ N t w0 +
        highModeIntegral A σ N β (fwdWeightedDeltaDrift β z F u_ref φ_star) t := by
      have ht_int :=
        integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t hg_m hg_b
      have h0_int :=
        integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 0 hg_m hg_b
      rw [highModeIntegral_def, ← Set.Iic_union_Ioc_eq_Iic ht0,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (ht_int.mono_set (Set.Iic_subset_Iic.mpr ht0))
          (ht_int.mono_set Set.Ioc_subset_Iic_self)]
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [w0]
        rw [highModeIntegral_def,
          ← (expNegAHigh A σ N t).integral_comp_comm h0_int, ← integral_smul]
        have hio : ∀ᵐ s ∂(volume.restrict (Set.Iic (0 : ℝ))), s < 0 := by
          rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]; exact ae_restrict_mem measurableSet_Iio
        refine setIntegral_congr_ae measurableSet_Iic ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Iic).mp hio] with s hs hs_mem
        rw [map_smul, smul_smul, ← Real.exp_add,
          expNegAHigh_expNegAHighFromH A σ N ht0 (by linarith [hs hs_mem]),
          show β * t + β * (0 - s) = β * (t - s) by ring, show t + (0 - s) = t - s by ring]
      · have hft_int := integrableOn_highIntegrand_Iic A N hF.σ_nonneg hF.σ_lt_one hβ.2 t
          (aestronglyMeasurable_fwdWeightedDeltaDrift hF β hz hu_cont φ_star)
          (norm_fwdWeightedDeltaDrift_le hF β z u_ref φ_star)
        rw [highModeIntegral_def, ← Set.Iic_union_Ioc_eq_Iic ht0,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (hft_int.mono_set (Set.Iic_subset_Iic.mpr ht0))
            (hft_int.mono_set Set.Ioc_subset_Iic_self)]
        have hzero : ∫ s in Set.Iic (0 : ℝ), Real.exp (β * (t - s)) •
            expNegAHighFromH A σ N (t - s) (fwdWeightedDeltaDrift β z F u_ref φ_star s) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
            rw [fwdWeightedDeltaDrift_of_nonpos β z F u_ref φ_star hs, map_zero, smul_zero]
        rw [hzero, zero_add]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [combWeightedDrift_of_pos _ _ _ _ _ _ hs.1]
    rw [hlow_eq, hhigh_split, map_sub, hQ_w0, map_sub, smul_sub,
      show expNegAHigh A σ N t (projQ A σ N x) = expNegAHigh A σ N t x by
        rw [← expNegAOnFrac_projQ, ← expNegAOnFrac_projQ, projQ_idem]]
    abel
  exact ⟨hψ_mem, hφ0, fwdFixedPointWeighted_unique A hN hF hz hu_cont hβ hcontr _ hφ_fp⟩

theorem norm_twoSidedFixedPoint_snd_le {μ' : ℝ} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (hle : lpContractionConst A σ L N β ≤ μ') (hμ'1 : μ' < 1) (x : FractionalPowerSpace A σ) :
    ‖(twoSidedFixedPoint A hN hF hz hu_cont hβ hcontr x).2‖ ≤
      (1 - μ')⁻¹ * ‖x - lpTrackPoint A hN hF hz hu_cont hβ hcontr x‖ := by
  have hprop := lpTrackPoint_properties A hN hF hz hu_cont hβ hcontr x
  rw [hprop.2.2]
  calc ‖fwdFixedPointWeighted A hN hF hz hu_cont hβ hcontr
        (projQ A σ N (lpTrackPoint A hN hF hz hu_cont hβ hcontr x - x))‖
      ≤ (1 - μ')⁻¹ * ‖projQ A σ N (lpTrackPoint A hN hF hz hu_cont hβ hcontr x - x)‖ :=
        norm_fwdFixedPointWeighted_le A hN hF hz hu_cont hβ hcontr hle hμ'1 _
    _ ≤ (1 - μ')⁻¹ * (1 * ‖lpTrackPoint A hN hF hz hu_cont hβ hcontr x - x‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_projQ_le_one A σ N) (norm_nonneg _)))
          (inv_nonneg.mpr (sub_pos.mpr hμ'1).le)
    _ = (1 - μ')⁻¹ * ‖x - lpTrackPoint A hN hF hz hu_cont hβ hcontr x‖ := by
        rw [one_mul, norm_sub_rev]

end TwoSidedFixedParams

/-- Countable rational supremum $\sup_{q \in \mathbb{Q}_{\ge 0}} \exp(\int_0^q z - b q)$,
giving a strictly positive measurable constant $C(\omega)$ for `(3-4.8)`. -/
noncomputable def expIntegralTailBound (b : ℝ) (z : ℝ → ℝ) : ℝ :=
  (⨆ q : {q : ℚ // (0 : ℚ) ≤ q},
    ENNReal.ofReal (Real.exp ((∫ r in (0 : ℝ)..(q.1 : ℝ), z r) - b * (q.1 : ℝ)))).toReal

theorem expIntegralTailBound_pos_and_ge {b : ℝ} (hb : 0 < b) {z : ℝ → ℝ}
    (hz : LocallyIntegrable z volume)
    (hsub : Tendsto (fun t : ℝ ↦ (∫ r in (0 : ℝ)..t, z r) / t) atTop (𝓝 0)) :
    0 < expIntegralTailBound b z ∧
      ∀ t ≥ 0, Real.exp ((∫ r in (0 : ℝ)..t, z r) - b * t) ≤ expIntegralTailBound b z := by
  let f : ℝ → ℝ := fun t ↦ Real.exp ((∫ r in (0 : ℝ)..t, z r) - b * t)
  have hf_cont : Continuous f :=
    ((intervalIntegral.continuous_primitive
      (fun a c ↦ intervalIntegrable_of_locallyIntegrable hz a c) 0).sub
      (continuous_const.mul continuous_id)).rexp
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hsub) (b / 2) (half_pos hb)
  set T : ℝ := max T₀ 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn
    hf_cont.continuousOn |>.bddAbove
  set M := max M₀ 1
  have hM_bound : ∀ t ≥ 0, f t ≤ M := fun t ht ↦ by
    by_cases htT : t ≤ T
    · exact (hM₀ ⟨t, ⟨ht, htT⟩, rfl⟩).trans (le_max_left _ _)
    · push Not at htT
      have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)) htT.le
      have h1 : |∫ r in (0 : ℝ)..t, z r| / t < b / 2 := by
        have h' := hT₀ t ((le_max_left T₀ 1).trans htT.le)
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos] at h'
        exact h'
      have h2 : (∫ r in (0 : ℝ)..t, z r) / t ≤ b / 2 :=
        (div_le_div_of_nonneg_right (le_abs_self _) ht_pos.le).trans h1.le
      have h3 : (∫ r in (0 : ℝ)..t, z r) ≤ (b / 2) * t := (div_le_iff₀ ht_pos).mp h2
      have hle1 : f t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact hle1.trans (le_max_right _ _)
  have hsup_ne_top : (⨆ q : {q : ℚ // (0 : ℚ) ≤ q}, ENNReal.ofReal (f q.1)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (hM_bound q.1 (by exact_mod_cast q.2)))
  have hge_q : ∀ q : {q : ℚ // (0 : ℚ) ≤ q}, f q.1 ≤ expIntegralTailBound b z := fun q ↦ by
    dsimp only [f]
    rw [expIntegralTailBound, ← ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact ENNReal.toReal_mono hsup_ne_top
      (le_iSup (fun r : {q : ℚ // (0 : ℚ) ≤ q} ↦ ENNReal.ofReal (f r.1)) q)
  have hpos : 0 < expIntegralTailBound b z := by
    have h0 := hge_q ⟨0, le_rfl⟩
    simp only [f, Rat.cast_zero, intervalIntegral.integral_same, mul_zero, sub_self,
      Real.exp_zero] at h0
    linarith
  refine ⟨hpos, fun t ht ↦ ?_⟩
  have hq_ex : ∀ n : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right t (by positivity))
  choose q hq_gt hq_lt using hq_ex
  have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [one_div, add_zero] using
        (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
  exact le_of_tendsto (hf_cont.continuousAt.tendsto.comp hq_tend)
    (Eventually.of_forall fun n ↦ hge_q ⟨q n, by exact_mod_cast (ht.trans (hq_gt n).le)⟩)

theorem measurable_expIntegralTailBound {Ω : Type*} [MeasurableSpace Ω] (b : ℝ)
    {z : Ω → ℝ → ℝ} (hz_meas : Measurable (Function.uncurry z)) :
    Measurable (fun ω ↦ expIntegralTailBound b (z ω)) :=
  Measurable.ennreal_toReal (Measurable.iSup fun q ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (((measurable_intervalIntegral_zero hz_meas).comp
        (measurable_id.prodMk (measurable_const (a := (q.1 : ℝ))))).sub
        (measurable_const (a := b * (q.1 : ℝ))))))

private lemma continuousAt_clm_uncurry' {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {T : ℝ → E₁ →L[ℝ] E₂} {t₀ : ℝ} {v₀ : E₁} {M δ₀ : ℝ} (hM : 0 < M) (hδ₀ : 0 < δ₀)
    (hpt : ContinuousAt (fun t ↦ T t v₀) t₀) (hbdd : ∀ t, dist t t₀ < δ₀ → ‖T t‖ ≤ M) :
    ContinuousAt (fun p : ℝ × E₁ ↦ T p.1 p.2) (t₀, v₀) := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hpt (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₀) (ε / (2 * M)), lt_min (lt_min hδ₁_pos hδ₀) (by positivity),
    fun ⟨t, v⟩ hdist ↦ ?_⟩
  have ht_d := (le_max_left (dist t t₀) (dist v v₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hv_d := (le_max_right (dist t t₀) (dist v v₀)).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : ‖T t (v - v₀)‖ < ε / 2 := by
    have hM_mul : M * ‖v - v₀‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact (mul_lt_mul_of_pos_left hv_d hM).trans_eq (by field_simp [hM.ne'])
    exact (ContinuousLinearMap.le_opNorm _ _).trans_lt
      ((mul_le_mul_of_nonneg_right (hbdd t (lt_of_lt_of_le ht_d (min_le_right _ _)))
        (norm_nonneg _)).trans_lt hM_mul)
  have h2 : ‖T t v₀ - T t₀ v₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁ (lt_of_lt_of_le ht_d (min_le_left _ _))
  rw [dist_eq_norm, show T t v - T t₀ v₀ = T t (v - v₀) + (T t v₀ - T t₀ v₀) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

private lemma continuous_expNegAHigh_max_uncurry (A : DiscretePositiveOperator H) (σ : ℝ)
    (N : ℕ) :
    Continuous (fun q : ℝ × FractionalPowerSpace A σ ↦
      expNegAHigh A σ N (Real.toNNReal (max q.1 0) : ℝ) q.2) := by
  have hbnd : ∀ t : ℝ, ‖expNegAHigh A σ N (Real.toNNReal (max t 0) : ℝ)‖ ≤ 1 := fun t ↦ by
    have h0 : 0 ≤ (Real.toNNReal (max t 0) : ℝ) := NNReal.coe_nonneg _
    exact (norm_expNegAHigh_le A σ N h0).trans
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (A.eig_nonneg N)) h0))
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, v₀⟩
  exact continuousAt_clm_uncurry' (T := fun t ↦ expNegAHigh A σ N (Real.toNNReal (max t 0) : ℝ))
    one_pos zero_lt_one
    ((continuous_expNegAHigh_apply A σ N v₀).continuousAt.comp
      (continuous_real_toNNReal.continuousAt.comp
        (continuous_id.max continuous_const).continuousAt))
    fun t _ ↦ hbnd t

private lemma measurable_combWeightedDrift_prod {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {A : DiscretePositiveOperator H} {σ L : ℝ} (β : ℝ) {F : FractionalPowerSpace A σ → H}
    (hF : IsNonlinearDrift A σ F L) {z : Ω → ℝ → ℝ}
    (hz_meas : Measurable (Function.uncurry z)) {u_ref : Ω → ℝ → FractionalPowerSpace A σ}
    (hu_meas : Measurable (Function.uncurry u_ref)) (ψ : Ω → BackCurveSpace A σ)
    (φ : Ω → FwdCurveSpace A σ)
    (hψ : Measurable (fun p : Ω × ℝ ↦ ψ p.1 ⟨min p.2 0, min_le_right p.2 0⟩))
    (hφ : Measurable (fun p : Ω × ℝ ↦ φ p.1 ⟨max p.2 0, le_max_right p.2 0⟩)) :
    Measurable (fun q : (Ω × ℝ) × ℝ ↦
      combWeightedDrift β (z q.1.1) F (u_ref q.1.1) (ψ q.1.1) (φ q.1.1) q.2) := by
  have hωs : Measurable (fun q : (Ω × ℝ) × ℝ ↦ (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hw := (measurable_lpWeight β hz_meas).comp hωs
  have hz_q := hz_meas.comp hωs
  have hψ_q := hψ.comp hωs
  have hφ_q := hφ.comp hωs
  have hu_q : Measurable (fun q : (Ω × ℝ) × ℝ ↦ u_ref q.1.1 (max q.2 0)) :=
    hu_meas.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.max measurable_const))
  have hback : Measurable (fun q : (Ω × ℝ) × ℝ ↦
      backWeightedDrift β (z q.1.1) F (ψ q.1.1) q.2) := by
    have hrew : (fun q : (Ω × ℝ) × ℝ ↦ backWeightedDrift β (z q.1.1) F (ψ q.1.1) q.2) =
        fun q ↦ lpWeight β (z q.1.1) q.2 • (Real.exp (-z q.1.1 q.2) •
          F (Real.exp (z q.1.1 q.2) • ((lpWeight β (z q.1.1) q.2)⁻¹ •
            ψ q.1.1 ⟨min q.2 0, min_le_right q.2 0⟩))) := by
      funext q; simp [backWeightedDrift_def, weightedDrift_def, conjDrift_def]
    rw [hrew]
    exact hw.smul ((Real.continuous_exp.measurable.comp hz_q.neg).smul
      (hF.continuous.measurable.comp
        ((Real.continuous_exp.measurable.comp hz_q).smul (hw.inv.smul hψ_q))))
  have hfwd : Measurable (fun q : (Ω × ℝ) × ℝ ↦
      fwdWeightedDeltaDrift β (z q.1.1) F (u_ref q.1.1) (φ q.1.1) q.2) := by
    have hrew : (fun q : (Ω × ℝ) × ℝ ↦
        fwdWeightedDeltaDrift β (z q.1.1) F (u_ref q.1.1) (φ q.1.1) q.2) =
        fun q ↦ if 0 < q.2 then lpWeight β (z q.1.1) q.2 •
          (Real.exp (-z q.1.1 q.2) • F (Real.exp (z q.1.1 q.2) •
            ((lpWeight β (z q.1.1) q.2)⁻¹ • φ q.1.1 ⟨max q.2 0, le_max_right q.2 0⟩ +
              u_ref q.1.1 (max q.2 0))) -
          Real.exp (-z q.1.1 q.2) • F (Real.exp (z q.1.1 q.2) • u_ref q.1.1 (max q.2 0)))
        else 0 := by
      funext q; by_cases hq : 0 < q.2
      · simp [fwdWeightedDeltaDrift_def, weightedDeltaDrift_def, conjDrift_def, hq,
          max_eq_left hq.le]
      · simp [fwdWeightedDeltaDrift_def, hq]
    rw [hrew]
    have hexp_p := Real.continuous_exp.measurable.comp hz_q
    have hexp_n := Real.continuous_exp.measurable.comp hz_q.neg
    exact Measurable.ite (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd)
      (hw.smul ((hexp_n.smul (hF.continuous.measurable.comp
          (hexp_p.smul ((hw.inv.smul hφ_q).add hu_q)))).sub
        (hexp_n.smul (hF.continuous.measurable.comp (hexp_p.smul hu_q)))))
      (measurable_const (a := (0 : H)))
  exact Measurable.ite (measurableSet_le measurable_snd (measurable_const (a := (0 : ℝ))))
    hback hfwd

private lemma measurable_lowModeFwdIntegral_prod {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H]
    (A : DiscretePositiveOperator H) (σ β : ℝ) (N : ℕ) (hN : 1 ≤ N) (hσ0 : 0 ≤ σ)
    (g : Ω → ℝ → H) (hg : Measurable (fun q : (Ω × ℝ) × ℝ ↦ g q.1.1 q.2))
    {f_t : Ω × ℝ → ℝ} (hf_t : Measurable f_t) :
    Measurable (fun p : Ω × ℝ ↦ lowModeFwdIntegral A σ N β (g p.1) (f_t p)) := by
  have hlow_m := measurable_expNegALowFromH_borel A hN hσ0
  let g2 : (Ω × ℝ) → ℝ → FractionalPowerSpace A σ := fun p s ↦
    if f_t p ≤ s then Real.exp (β * (f_t p - s)) •
      expNegALowFromH A σ N (f_t p - s) (g p.1 s) else 0
  have hrew : (fun p : Ω × ℝ ↦ lowModeFwdIntegral A σ N β (g p.1) (f_t p)) =
      fun p ↦ -(∫ s : ℝ, g2 p s) := by
    funext p; rw [lowModeFwdIntegral_def, ← integral_indicator measurableSet_Ici]
    exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun s ↦ by
      simp [g2, Set.indicator_apply, Set.mem_Ici]))
  rw [hrew]
  have hdiff : Measurable (fun q : (Ω × ℝ) × ℝ ↦ f_t q.1 - q.2) :=
    (hf_t.comp measurable_fst).sub measurable_snd
  exact (StronglyMeasurable.integral_prod_right (f := g2) (ν := (volume : Measure ℝ))
    (Measurable.ite (measurableSet_le (hf_t.comp measurable_fst) measurable_snd)
      ((Real.continuous_exp.measurable.comp (hdiff.const_mul β)).smul
        (hlow_m.comp (hdiff.prodMk hg)))
      (measurable_const (a := (0 : FractionalPowerSpace A σ)))).stronglyMeasurable).measurable.neg

private lemma measurable_highModeIntegral_prod {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [BorelSpace H]
    (A : DiscretePositiveOperator H) (σ β : ℝ) (N : ℕ) (hσ0 : 0 ≤ σ)
    (g : Ω → ℝ → H) (hg : Measurable (fun q : (Ω × ℝ) × ℝ ↦ g q.1.1 q.2))
    {f_t : Ω × ℝ → ℝ} (hf_t : Measurable f_t) :
    Measurable (fun p : Ω × ℝ ↦ highModeIntegral A σ N β (g p.1) (f_t p)) := by
  have hhigh_m := measurable_expNegAHighFromH_ite_borel (N := N) A hσ0
  let g3 : (Ω × ℝ) → ℝ → FractionalPowerSpace A σ := fun p s ↦
    if s < f_t p then Real.exp (β * (f_t p - s)) •
      (if 0 < f_t p - s then expNegAHighFromH A σ N (f_t p - s) (g p.1 s) else 0) else 0
  have hrew : (fun p : Ω × ℝ ↦ highModeIntegral A σ N β (g p.1) (f_t p)) =
      fun p ↦ ∫ s : ℝ, g3 p s := by
    funext p; rw [highModeIntegral_def, MeasureTheory.integral_Iic_eq_integral_Iio,
      ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hst : s < f_t p
    · simp [g3, Set.indicator, Set.mem_Iio, hst]
    · simp [g3, Set.indicator, Set.mem_Iio, hst]
  rw [hrew]
  have hdiff : Measurable (fun q : (Ω × ℝ) × ℝ ↦ f_t q.1 - q.2) :=
    (hf_t.comp measurable_fst).sub measurable_snd
  exact (StronglyMeasurable.integral_prod_right (f := g3) (ν := (volume : Measure ℝ))
    (Measurable.ite (measurableSet_lt measurable_snd (hf_t.comp measurable_fst))
      ((Real.continuous_exp.measurable.comp (hdiff.const_mul β)).smul
        (hhigh_m.comp (hdiff.prodMk hg)))
      (measurable_const (a := (0 : FractionalPowerSpace A σ)))).stronglyMeasurable).measurable

private noncomputable def twoSidedIter
    (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
    {β : ℝ} {z : ℝ → ℝ} {u_ref : ℝ → FractionalPowerSpace A σ}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz : LocallyIntegrable z volume) (hu_cont : ContinuousOn u_ref (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (x : FractionalPowerSpace A σ)
    (n : ℕ) : BackCurveSpace A σ × FwdCurveSpace A σ :=
  (twoSidedOperator A hN hF hz hu_cont hβ x)^[n] (0, 0)

/-- Joint measurability of `ω ↦ lpTrackPoint ... (z ω) (u_ref ω) (x ω)` for any measurable
random initial point `x : Ω → FractionalPowerSpace A σ`, via Picard iterates on
`BackCurveSpace A σ × FwdCurveSpace A σ`. -/
theorem measurable_lpTrackPoint_map {Ω : Type*} [MeasurableSpace Ω]
    (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
    {β : ℝ} {z : Ω → ℝ → ℝ} {u_ref : Ω → ℝ → FractionalPowerSpace A σ}
    {x : Ω → FractionalPowerSpace A σ}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz_meas : Measurable (Function.uncurry z)) (hz_loc : ∀ ω, LocallyIntegrable (z ω) volume)
    (hu_meas : Measurable (Function.uncurry u_ref))
    (hu_cont : ∀ ω, ContinuousOn (u_ref ω) (Set.Ici 0))
    (hx_meas : Measurable x)
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1) :
    Measurable (fun ω ↦ lpTrackPoint A hN hF (hz_loc ω) (hu_cont ω) hβ hcontr (x ω)) := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_discretePositiveOperator A
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let iter : ℕ → Ω → BackCurveSpace A σ × FwdCurveSpace A σ := fun n ω ↦
    twoSidedIter A hN hF (hz_loc ω) (hu_cont ω) hβ (x ω) n
  have hiter_m : ∀ n : ℕ,
      Measurable (fun p : Ω × ℝ ↦ (iter n p.1).1 ⟨min p.2 0, min_le_right p.2 0⟩) ∧
      Measurable (fun p : Ω × ℝ ↦ (iter n p.1).2 ⟨max p.2 0, le_max_right p.2 0⟩) := by
    intro n; induction n with
    | zero => exact ⟨by simp [iter, twoSidedIter], by simp [iter, twoSidedIter]⟩
    | succ n ih =>
        have hcomb_m := measurable_combWeightedDrift_prod β hF hz_meas hu_meas
          (fun ω ↦ (iter n ω).1) (fun ω ↦ (iter n ω).2) ih.1 ih.2
        have hmin : Measurable (fun p : Ω × ℝ ↦ min p.2 0) := measurable_snd.min measurable_const
        have hmax : Measurable (fun p : Ω × ℝ ↦ max p.2 0) := measurable_snd.max measurable_const
        let g : Ω → ℝ → H := fun ω s ↦
          combWeightedDrift β (z ω) F (u_ref ω) (iter n ω).1 (iter n ω).2 s
        have hlow_min := measurable_lowModeFwdIntegral_prod A σ β N hN hF.σ_nonneg g hcomb_m hmin
        have hhigh_min := measurable_highModeIntegral_prod A σ β N hF.σ_nonneg g hcomb_m hmin
        have hlow_max := measurable_lowModeFwdIntegral_prod A σ β N hN hF.σ_nonneg g hcomb_m hmax
        have hhigh_max := measurable_highModeIntegral_prod A σ β N hF.σ_nonneg g hcomb_m hmax
        constructor
        · have hstep1 : (fun p : Ω × ℝ ↦ (iter (n + 1) p.1).1 ⟨min p.2 0, min_le_right p.2 0⟩) =
              fun p ↦ Real.exp (β * min p.2 0) • expNegALow A σ N (min p.2 0) (x p.1) +
                lowModeFwdIntegral A σ N β (g p.1) (min p.2 0) +
                highModeIntegral A σ N β (g p.1) (min p.2 0) := by
            funext p
            simp only [iter, twoSidedIter, Function.iterate_succ_apply', twoSidedOperator_fst_apply,
              g]
          rw [hstep1]
          exact (((Real.continuous_exp.measurable.comp (hmin.const_mul β)).smul
            ((continuous_expNegALow_uncurry A σ hN).measurable.comp
              (hmin.prodMk (hx_meas.comp measurable_fst)))).add hlow_min).add hhigh_min
        · have hstep2 : (fun p : Ω × ℝ ↦ (iter (n + 1) p.1).2 ⟨max p.2 0, le_max_right p.2 0⟩) =
              fun p ↦ -(Real.exp (β * max p.2 0) •
                  expNegAHigh A σ N (Real.toNNReal (max p.2 0) : ℝ) (x p.1)) +
                lowModeFwdIntegral A σ N β (g p.1) (max p.2 0) +
                highModeIntegral A σ N β (g p.1) (max p.2 0) := by
            funext p
            simp only [iter, twoSidedIter, Function.iterate_succ_apply', twoSidedOperator_snd_apply,
              Real.coe_toNNReal _ (le_max_right p.2 0), g]
          rw [hstep2]
          exact ((((Real.continuous_exp.measurable.comp (hmax.const_mul β)).smul
            ((continuous_expNegAHigh_max_uncurry A σ N).measurable.comp
              (measurable_snd.prodMk (hx_meas.comp measurable_fst)))).neg).add
            hlow_max).add hhigh_max
  have hiter0_m : ∀ n : ℕ, Measurable (fun ω ↦ (iter n ω).1 ⟨0, le_rfl⟩) := fun n ↦ by
    have hcomp := (hiter_m n).1.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
    have heq : (fun ω ↦ (iter n ω).1 ⟨0, le_rfl⟩) =
        fun ω ↦ (iter n ω).1 ⟨min 0 0, min_le_right 0 0⟩ := by
      funext ω; congr 1; ext; simp
    rw [heq]; exact hcomp
  refine measurable_of_tendsto_metrizable hiter0_m (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hev0 : Continuous (fun f : BackCurveSpace A σ ↦ f ⟨0, le_rfl⟩) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa [dist_eq_norm] using (f - g).norm_coe_le_norm ⟨0, le_rfl⟩).continuous
  have hev : Continuous (fun p : BackCurveSpace A σ × FwdCurveSpace A σ ↦ p.1 ⟨0, le_rfl⟩) :=
    hev0.comp continuous_fst
  have hiter_lim :=
    (contractingWith_twoSidedOperator A hN hF (hz_loc ω) (hu_cont ω) hβ hcontr
      (x ω)).tendsto_iterate_fixedPoint (0, 0)
  dsimp only [iter, twoSidedIter, lpTrackPoint, twoSidedFixedPoint]
  exact hev.continuousAt.tendsto.comp hiter_lim

theorem measurable_lpTrackPoint {Ω : Type*} [MeasurableSpace Ω]
    (A : DiscretePositiveOperator H) {σ L : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
    {β : ℝ} {z : Ω → ℝ → ℝ} {u_ref : Ω → ℝ → FractionalPowerSpace A σ}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz_meas : Measurable (Function.uncurry z)) (hz_loc : ∀ ω, LocallyIntegrable (z ω) volume)
    (hu_meas : Measurable (Function.uncurry u_ref))
    (hu_cont : ∀ ω, ContinuousOn (u_ref ω) (Set.Ici 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (x : FractionalPowerSpace A σ) :
    Measurable (fun ω ↦ lpTrackPoint A hN hF (hz_loc ω) (hu_cont ω) hβ hcontr x) :=
  measurable_lpTrackPoint_map A hN hF hz_meas hz_loc hu_meas hu_cont measurable_const hβ hcontr

/-- Step 3 (`\label{3-4.8}`): asymptotic completeness of the Lyapunov–Perron graph manifold
$\mathscr{M}(\omega)$ for any mild-solution flow $\phi$ of the transformed equation `(3-2.4)`,
valid for **all** $\mu \in (0, 1)$. -/
theorem hasAsymptoticCompleteness_lpGraph {Ω : Type*} [MeasurableSpace Ω]
    (A : DiscretePositiveOperator H) {σ L μ' : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
    {β : ℝ} {z : Ω → ℝ → ℝ} {φ : ℝ≥0 → Ω → FractionalPowerSpace A σ → FractionalPowerSpace A σ}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hz_meas : Measurable (Function.uncurry z)) (hz_loc : ∀ ω, LocallyIntegrable (z ω) volume)
    (hz_avg : ∀ ω, Tendsto (fun t : ℝ ↦ (∫ r in (0 : ℝ)..t, z ω r) / t) atTop (𝓝 0))
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (hle : lpContractionConst A σ L N β ≤ μ') (hμ'1 : μ' < 1)
    (hφ_meas : ∀ x, Measurable (fun p : Ω × ℝ ↦ φ (Real.toNNReal p.2) p.1 x))
    (hφ_cont : ∀ ω x, ContinuousOn (fun t : ℝ ↦ φ (Real.toNNReal t) ω x) (Set.Ici 0))
    (hφ_mild : ∀ ω x (t : ℝ), 0 ≤ t →
      φ (Real.toNNReal t) ω x =
        Real.exp (∫ r in (0 : ℝ)..t, z ω r) • expNegAOnFrac A σ t x +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z ω r) •
          expNegAFromH A σ (t - s) (conjDrift (z ω) F s (φ (Real.toNNReal s) ω x)))
    (hφ_int : ∀ ω x (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun s ↦ Real.exp (∫ r in s..t, z ω r) •
        expNegAFromH A σ (t - s) (conjDrift (z ω) F s (φ (Real.toNNReal s) ω x))) volume 0 t)
    (hφ_uniq : ∀ ω (v : ℝ → FractionalPowerSpace A σ), ContinuousOn v (Set.Ici 0) →
      (∀ t ≥ 0, v t = Real.exp (∫ r in (0 : ℝ)..t, z ω r) • expNegAOnFrac A σ t (v 0) +
        ∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z ω r) •
          expNegAFromH A σ (t - s) (conjDrift (z ω) F s (v s))) →
      ∀ t : ℝ≥0, v (t : ℝ) = φ t ω (v 0)) :
    HasAsymptoticCompleteness φ
      (randomGraphSet fun ω ξ ↦ lpGraphMap A hN hF (hz_loc ω) hβ hcontr ξ) := by
  have hβ_pos : 0 < β := lt_trans (A.eig_pos (N - 1)) hβ.1
  have h1μ_pos : 0 < 1 - μ' := sub_pos.mpr hμ'1
  rw [hasAsymptoticCompleteness_iff]
  refine ⟨β / 2, half_pos hβ_pos, fun ω ↦ expIntegralTailBound (β / 2) (z ω) * (1 - μ')⁻¹,
    (measurable_expIntegralTailBound (β / 2) hz_meas).mul measurable_const,
    fun ω ↦ mul_pos (expIntegralTailBound_pos_and_ge (half_pos hβ_pos) (hz_loc ω) (hz_avg ω)).1
      (inv_pos.mpr h1μ_pos),
    fun x ↦ ?_⟩
  let u_ref : Ω → ℝ → FractionalPowerSpace A σ := fun ω t ↦ φ (Real.toNNReal t) ω x
  have hu_meas : Measurable (Function.uncurry u_ref) := hφ_meas x
  have htrack_m := measurable_lpTrackPoint A hN hF hz_meas hz_loc hu_meas
    (fun ω ↦ hφ_cont ω x) hβ hcontr x
  refine ⟨fun ω ↦ lpTrackPoint A hN hF (hz_loc ω) (hφ_cont ω x) hβ hcontr x,
    fun ω ↦ mem_randomGraphSet_iff.mpr ⟨projPSub A σ N _,
      (lpTrackPoint_properties A hN hF (hz_loc ω) (hφ_cont ω x) hβ hcontr x).1⟩,
    continuous_norm.measurable.comp (measurable_const.sub htrack_m),
    fun t ω ↦ ?_⟩
  have hprop := lpTrackPoint_properties A hN hF (hz_loc ω) (hφ_cont ω x) hβ hcontr x
  set x_tilde := lpTrackPoint A hN hF (hz_loc ω) (hφ_cont ω x) hβ hcontr x
  set φ_star := (twoSidedFixedPoint A hN hF (hz_loc ω) (hφ_cont ω x) hβ hcontr x).2
  set v : ℝ → FractionalPowerSpace A σ := fun r ↦ fromWeightedFwd β (z ω) φ_star r + u_ref ω r
  have hu0 : u_ref ω 0 = x := by simpa [u_ref] using hφ_mild ω x 0 le_rfl
  have hv0 : v 0 = x_tilde := by
    simp only [v, fromWeightedFwd_zero, hu0, hprop.2.1]; abel
  have hv_cont : ContinuousOn v (Set.Ici 0) :=
    (continuousOn_fromWeightedFwd β (hz_loc ω) φ_star).add (hφ_cont ω x)
  have hv_mild : ∀ r ≥ 0, v r = Real.exp (∫ q in (0 : ℝ)..r, z ω q) • expNegAOnFrac A σ r (v 0) +
      ∫ s in (0 : ℝ)..r, Real.exp (∫ q in s..r, z ω q) •
        expNegAFromH A σ (r - s) (conjDrift (z ω) F s (v s)) := by
    intro r hr
    have h0 : φ (Real.toNNReal 0) ω x = x := by simpa [u_ref] using hu0
    have h1 := fwdFixedPoint_add_isMildSol A hN hF (hz_loc ω) (hφ_cont ω x) hβ hcontr
      (projQ A σ N (x_tilde - x)) (fun s hs ↦ by rw [h0]; exact hφ_mild ω x s hs)
      (hφ_int ω x) r hr
    have heq0 : φ_star ⟨0, le_rfl⟩ + u_ref ω 0 = x_tilde := by rw [hu0, hprop.2.1]; abel
    rw [← hprop.2.2, heq0, ← hv0] at h1; exact h1
  have hvt : v (t : ℝ) = φ t ω x_tilde := by rw [← hv0]; exact hφ_uniq ω v hv_cont hv_mild t
  have hdiff : φ t ω x - φ t ω x_tilde = -(fromWeightedFwd β (z ω) φ_star (t : ℝ)) := by
    have hu_t : u_ref ω (t : ℝ) = φ t ω x := by simp [u_ref]
    rw [← hvt]; simp only [v, hu_t]; abel
  have htail := (expIntegralTailBound_pos_and_ge (half_pos hβ_pos) (hz_loc ω) (hz_avg ω)).2 t t.2
  have hnorm_φ := norm_twoSidedFixedPoint_snd_le A hN hF (hz_loc ω) (hφ_cont ω x)
    hβ hcontr hle hμ'1 x
  rw [hdiff, norm_neg]
  calc ‖fromWeightedFwd β (z ω) φ_star (t : ℝ)‖
      ≤ (lpWeight β (z ω) (t : ℝ))⁻¹ * ‖φ_star‖ := norm_fromWeightedFwd_le β (z ω) φ_star t.2
    _ ≤ (lpWeight β (z ω) (t : ℝ))⁻¹ * ((1 - μ')⁻¹ * ‖x - x_tilde‖) :=
        mul_le_mul_of_nonneg_left hnorm_φ (inv_nonneg.mpr (lpWeight_nonneg _ _ _))
    _ = (Real.exp ((∫ r in (0 : ℝ)..(t : ℝ), z ω r) - (β / 2) * (t : ℝ)) *
          Real.exp (-(β / 2) * (t : ℝ))) * ((1 - μ')⁻¹ * ‖x - x_tilde‖) := by
        rw [lpWeight_def, ← Real.exp_neg, ← Real.exp_add]; congr 2; ring
    _ ≤ (expIntegralTailBound (β / 2) (z ω) * Real.exp (-(β / 2) * (t : ℝ))) *
          ((1 - μ')⁻¹ * ‖x - x_tilde‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htail (Real.exp_nonneg _))
          (mul_nonneg (inv_nonneg.mpr h1μ_pos.le) (norm_nonneg _))
    _ = (expIntegralTailBound (β / 2) (z ω) * (1 - μ')⁻¹) * Real.exp (-(β / 2) * (t : ℝ)) *
          ‖x - x_tilde‖ := by ring

end TwoSidedAndAsymptoticCompleteness

end Papers.arxiv_2511_18461
