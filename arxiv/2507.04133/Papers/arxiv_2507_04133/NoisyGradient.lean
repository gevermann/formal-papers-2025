module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Shah, Purna Chandrasekhar, Rahul
   Vaze, "Online Convex Optimization with Switching Cost with Only One Single Gradient
   Evaluation", arXiv:2507.04133, https://arxiv.org/abs/2507.04133. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04133.Basic
public import Papers.arxiv_2507_04133.FreshGradient
public import Papers.arxiv_2507_04133.FreshLowerBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noisy Gradient Setting (`Theorem:UB-noisy` and `Theorem:LB-noisy`)

Formalizes the noisy fresh-gradient analysis for 1D online convex optimization with linear
switching cost (`arXiv:2507.04133`, Section `Noisy Gradient setting` and Appendix
`proof:Theorem-4`), including extremal trajectory sandwiching (`eq:Mupline`, `eq:Mundline`,
`ineq:UB-LB-Mt`, `ineq:UB-LB-Ht`), single-step hitting-to-switching bounds (`lemma:overline-UB`,
`lemma:underline-LB`, `lemma:received-LB-noisy`, `lemma:received-UB-noisy`, `lemma:noisy-bounds`),
dynamic parameter selection (`remark:beta`), competitive-ratio upper bound (`Theorem:UB-noisy`),
and linear-in-`α` lower bound (`Theorem:LB-noisy`).

## Main declarations

- `Papers.arxiv_2507_04133.IsNoisyGradientOracle`, `noisyDeltaPaper`, `noisyDeltaRepaired`
- `Papers.arxiv_2507_04133.noisyHatAPaper`, `noisyHatARepaired`, `noisyHatB`,
  `noisyCompetitiveBound`, `aobdNoisyAdaptiveTrajectory`
- `Papers.arxiv_2507_04133.noisy_overline_hitting_ge` (`lemma:overline-UB`)
- `Papers.arxiv_2507_04133.noisy_underline_hitting_le` (`lemma:underline-LB`)
- `Papers.arxiv_2507_04133.noisy_received_hitting_ge` (`lemma:received-LB-noisy`)
- `Papers.arxiv_2507_04133.noisy_received_hitting_le` (`lemma:received-UB-noisy`)
- `Papers.arxiv_2507_04133.noisy_step_cost_bounds` (`lemma:noisy-bounds`)
- `Papers.arxiv_2507_04133.aobd_noisy_fresh_totalCost_le` (`Theorem:UB-noisy`)
- `Papers.arxiv_2507_04133.noisy_lowerBound_linear_alpha` (`Theorem:LB-noisy`)

## Source correspondence

- `Theorem:UB-noisy`: `IEEE-SingleGradient-OCO.tex` lines 349-357, 760-930
- `Theorem:LB-noisy`: lines 367-374
- `lemma:overline-UB`, `lemma:underline-LB`, `lemma:received-LB-noisy`,
  `lemma:received-UB-noisy`, `lemma:noisy-bounds`, `remark:beta`: lines 814-926

## Formalization Notes

1. In `Theorem:UB-noisy` (line 356) and `remark:beta` (line 918), the dynamic parameter is written
   with signed `∇_t^{avl}` as `δ_t = G + L - ∇_t^{avl}` rather than `δ_t = G + L - |∇_t^{avl}|`
   (an artifact of omitting absolute values under the WLOG assumption `∇_t = |∇_t|` on line 781).
   When `∇_t^{avl} < 0`, the signed formula inflates `δ_t` and violates `Theorem:UB-noisy`
   (counterexample in `Papers/arxiv_2507_04133/Errata.lean`); using `G + L - |∇_t^{avl}|` repairs
   the theorem.
2. In `Theorem:UB-noisy` (line 355), `â` is printed with `(1 + α / (G + L - α))` instead of
   `(1 - α / (G + L - α))` (as derived in `eq:new-ab` on line 924), and positivity `â > 0`
   requires `0 < L` and `3α < G + L`.
-/

namespace Papers.arxiv_2507_04133

@[expose] public section

/-- Uniform `α`-bounded additive gradient noise oracle (`setting:noisy-grad`):
`|gradOracle t x - f'_t(x)| ≤ α` for all `1 ≤ t ≤ T` and `x ∈ [0, 1]`. -/
def IsNoisyGradientOracle (α : ℝ) (f' gradOracle : ℕ → ℝ → ℝ) (T : ℕ) : Prop :=
  0 ≤ α ∧ ∀ t ∈ Finset.Icc 1 T, ∀ x ∈ Set.Icc (0 : ℝ) 1, |gradOracle t x - f' t x| ≤ α

/-- The source paper's signed dynamic parameter `δ_t = G + L - ∇_t^{avl}` (`Theorem:UB-noisy`). -/
def noisyDeltaPaper (G L gradAvl : ℝ) : ℝ :=
  G + L - gradAvl

theorem noisyDeltaPaper_def (G L gradAvl : ℝ) :
    noisyDeltaPaper G L gradAvl = G + L - gradAvl := rfl

/-- Repaired sign-invariant dynamic parameter `δ_t = G + L - |∇_t^{avl}|` (`remark:beta`). -/
def noisyDeltaRepaired (G L gradAvl : ℝ) : ℝ :=
  G + L - |gradAvl|

/-- Single-step lower hitting-to-switching ratio `a` in `lemma:noisy-bounds` (line 892). -/
noncomputable def noisyLowerRatio (L α δ absGradAvl : ℝ) : ℝ :=
  (δ - α * L / (absGradAvl + δ - 2 * α)) * (1 - α / (absGradAvl + δ - α))

/-- Single-step upper hitting-to-switching ratio `b` in `lemma:noisy-bounds` (line 893). -/
noncomputable def noisyUpperRatio (M L α δ absGradAvl : ℝ) : ℝ :=
  (δ + M / 2 + α * L / (absGradAvl + δ)) * (1 + α / (absGradAvl + δ - α))

/-- The source paper's printed `â` in `Theorem:UB-noisy` (line 355). -/
noncomputable def noisyHatAPaper (G L α : ℝ) : ℝ :=
  (L - α * L / (G + L - 2 * α)) * (1 + α / (G + L - α))

theorem noisyHatAPaper_def (G L α : ℝ) :
    noisyHatAPaper G L α = (L - α * L / (G + L - 2 * α)) * (1 + α / (G + L - α)) := rfl

/-- Repaired `â` from `eq:new-ab` (line 924): `(L - αL/(G + L - 2α)) * (1 - α/(G + L - α))`. -/
noncomputable def noisyHatARepaired (G L α : ℝ) : ℝ :=
  (L - α * L / (G + L - 2 * α)) * (1 - α / (G + L - α))

theorem noisyHatARepaired_def (G L α : ℝ) :
    noisyHatARepaired G L α = (L - α * L / (G + L - 2 * α)) * (1 - α / (G + L - α)) := rfl

/-- Uniform upper ratio `b̂` in `Theorem:UB-noisy` (line 356, `eq:new-ab` line 925). -/
noncomputable def noisyHatB (M G L α : ℝ) : ℝ :=
  (G + L + M / 2 + α * L / (G + L)) * (1 + α / (G + L - α))

theorem noisyHatB_def (M G L α : ℝ) :
    noisyHatB M G L α = (G + L + M / 2 + α * L / (G + L)) * (1 + α / (G + L - α)) := rfl

/-- Competitive-ratio bound `max {1 + (2 + b) / a, 1 + b}` in `Theorem:UB-noisy` (line 352). -/
noncomputable def noisyCompetitiveBound (a b : ℝ) : ℝ :=
  max (1 + (2 + b) / a) (1 + b)

theorem noisyCompetitiveBound_def (a b : ℝ) :
    noisyCompetitiveBound a b = max (1 + (2 + b) / a) (1 + b) := rfl

/-- Adaptive noisy fresh-gradient `A-OBD` trajectory with step-dependent parameter
`δ_t = δFn (gradOracle t (x_{t-1}))` (`Theorem:UB-noisy`, `remark:beta`). -/
noncomputable def aobdNoisyAdaptiveTrajectory (f : ℕ → ℝ → ℝ) (gradOracle : ℕ → ℝ → ℝ)
    (x₀ : ℝ) (δFn : ℝ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
    let xPrev := aobdNoisyAdaptiveTrajectory f gradOracle x₀ δFn t
    let gradAvl := gradOracle (t + 1) xPrev
    aobdStep (f (t + 1) xPrev) gradAvl xPrev (δFn gradAvl)

/-- Hypothetical `A-OBD` step using the true gradient `f'_t(x_{t-1})` (`alg:subroutine-AOBD`). -/
noncomputable def noisyTrueStep (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (δ : ℝ) (t : ℕ) : ℝ :=
  aobdStep (f t (x (t - 1))) (f' t (x (t - 1))) (x (t - 1)) δ

/-- Extremal `A-OBD` step with gradient magnitude `|∇_t| - α` (`alg:subroutine-AOBD`). -/
noncomputable def noisyUpperStep (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (δ α : ℝ) (t : ℕ) : ℝ :=
  let g := f' t (x (t - 1))
  aobdStep (f t (x (t - 1))) (g - Real.sign g * α) (x (t - 1)) δ

/-- Extremal `A-OBD` step with gradient magnitude `|∇_t| + α` (`alg:subroutine-AOBD`). -/
noncomputable def noisyLowerStep (f f' : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (δ α : ℝ) (t : ℕ) : ℝ :=
  let g := f' t (x (t - 1))
  aobdStep (f t (x (t - 1))) (g + Real.sign g * α) (x (t - 1)) δ

end

public section

@[simp]
theorem aobdNoisyAdaptiveTrajectory_zero (f : ℕ → ℝ → ℝ) (gradOracle : ℕ → ℝ → ℝ)
    (x₀ : ℝ) (δFn : ℝ → ℝ) :
    aobdNoisyAdaptiveTrajectory f gradOracle x₀ δFn 0 = x₀ := rfl

@[simp]
theorem aobdNoisyAdaptiveTrajectory_succ (f : ℕ → ℝ → ℝ) (gradOracle : ℕ → ℝ → ℝ)
    (x₀ : ℝ) (δFn : ℝ → ℝ) (t : ℕ) :
    aobdNoisyAdaptiveTrajectory f gradOracle x₀ δFn (t + 1) =
      let xPrev := aobdNoisyAdaptiveTrajectory f gradOracle x₀ δFn t
      let gradAvl := gradOracle (t + 1) xPrev
      aobdStep (f (t + 1) xPrev) gradAvl xPrev (δFn gradAvl) := rfl

theorem aobdNoisyAdaptiveTrajectory_eq_fresh (f : ℕ → ℝ → ℝ) (gradOracle : ℕ → ℝ → ℝ)
    (x₀ : ℝ) (δFn : ℝ → ℝ) :
    aobdNoisyAdaptiveTrajectory f gradOracle x₀ δFn =
      aobdNoisyFreshTrajectory f gradOracle x₀
        (fun t ↦ δFn (gradOracle t (aobdNoisyAdaptiveTrajectory f gradOracle x₀ δFn (t - 1)))) := by
  ext t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [aobdNoisyAdaptiveTrajectory_succ, aobdNoisyFreshTrajectory_succ,
      Nat.add_sub_cancel]
    rw [ih]

/-- Under A4 (`0 ≤ α < |grad|`) and `|gradAvl - grad| ≤ α`, `gradAvl` and `grad` share the same
strict sign (`sec:a4`) and satisfy `|grad| - α ≤ |gradAvl| ≤ |grad| + α`. -/
theorem noisy_grad_sign_and_abs {grad gradAvl α : ℝ}
    (hα0 : 0 ≤ α) (hA4 : α < |grad|) (hnoise : |gradAvl - grad| ≤ α) :
    ((grad < 0 ∧ gradAvl < 0) ∨ (0 < grad ∧ 0 < gradAvl)) ∧
      (|grad| - α ≤ |gradAvl| ∧ |gradAvl| ≤ |grad| + α) ∧
      (|gradAvl| - α ≤ |grad| ∧ |grad| ≤ |gradAvl| + α) := by
  have hgne : grad ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hA4; linarith
  have hdiff := abs_le.mp hnoise
  rcases lt_or_gt_of_ne hgne with hneg | hpos
  · have habs_g : |grad| = -grad := abs_of_neg hneg
    have hgav_neg : gradAvl < 0 := by linarith
    have habs_ga : |gradAvl| = -gradAvl := abs_of_neg hgav_neg
    refine ⟨Or.inl ⟨hneg, hgav_neg⟩, ?_, ?_⟩
    · constructor <;> linarith
    · constructor <;> linarith
  · have habs_g : |grad| = grad := abs_of_pos hpos
    have hgav_pos : 0 < gradAvl := by linarith
    have habs_ga : |gradAvl| = gradAvl := abs_of_pos hgav_pos
    refine ⟨Or.inr ⟨hpos, hgav_pos⟩, ?_, ?_⟩
    · constructor <;> linarith
    · constructor <;> linarith

private lemma extremal_grad_sign_abs {grad α : ℝ} (hα0 : 0 ≤ α) (hA4 : α < |grad|) :
    ((grad < 0 ∧ grad - Real.sign grad * α < 0 ∧ grad + Real.sign grad * α < 0) ∨
     (0 < grad ∧ 0 < grad - Real.sign grad * α ∧ 0 < grad + Real.sign grad * α)) ∧
    |grad - Real.sign grad * α| = |grad| - α ∧
    |grad + Real.sign grad * α| = |grad| + α := by
  have hgne : grad ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hA4; linarith
  rcases lt_or_gt_of_ne hgne with hneg | hpos
  · have hs : Real.sign grad = -1 := Real.sign_of_neg hneg
    have habs : |grad| = -grad := abs_of_neg hneg
    rw [hs]
    refine ⟨Or.inl ⟨hneg, by linarith, by linarith⟩, ?_, ?_⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · have hs : Real.sign grad = 1 := Real.sign_of_pos hpos
    have habs : |grad| = grad := abs_of_pos hpos
    rw [hs]
    refine ⟨Or.inr ⟨hpos, by linarith, by linarith⟩, ?_, ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- Under `IsSmoothConvexCost` and A2 (`L`-Lipschitz), the derivative magnitude on `[0, 1]` is
at most `L`. -/
theorem abs_deriv_le_of_satisfiesA2 {M L : ℝ} {f f' : ℕ → ℝ → ℝ} {T t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t)) (hA2 : SatisfiesA2 L f T)
    (ht : t ∈ Finset.Icc 1 T) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |f' t x| ≤ L := by
  have hd : HasDerivWithinAt (f t) (f' t x) (Set.Icc (0 : ℝ) 1) x := hf.hasDerivWithinAt x hx
  have hlim : Filter.Tendsto (slope (f t) x)
      (nhdsWithin x (Set.Icc (0 : ℝ) 1 \ {x})) (nhds (f' t x)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hnorm : Filter.Tendsto (fun y ↦ ‖slope (f t) x y‖)
      (nhdsWithin x (Set.Icc (0 : ℝ) 1 \ {x})) (nhds ‖f' t x‖) := hlim.norm
  have hle_ev : ∀ᶠ y in nhdsWithin x (Set.Icc (0 : ℝ) 1 \ {x}),
      ‖slope (f t) x y‖ ≤ L := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards with y hy
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hy.2)
    have hlip := hA2.2 t ht y hy.1 x hx
    rw [div_le_iff₀ hpos]
    linarith
  have hmem : (nhdsWithin x (Set.Icc (0 : ℝ) 1 \ {x})).NeBot := by
    by_cases hx2 : x < 1
    · have hsub : Set.Ioo x 1 ⊆ Set.Icc (0 : ℝ) 1 \ {x} := fun y hy ↦
        ⟨⟨le_trans hx.1 hy.1.le, hy.2.le⟩, ne_of_gt hy.1⟩
      have hne : (nhdsWithin x (Set.Ioo x 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo (ne_of_lt hx2)]; exact Set.left_mem_Icc.mpr hx2.le)
      exact hne.mono (nhdsWithin_mono x hsub)
    · have hx1 : x = 1 := le_antisymm hx.2 (not_lt.mp hx2)
      subst hx1
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 \ {1} := fun y hy ↦
        ⟨⟨hy.1.le, hy.2.le⟩, ne_of_lt hy.2⟩
      have hne : (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo zero_ne_one]; exact Set.right_mem_Icc.mpr zero_le_one)
      exact hne.mono (nhdsWithin_mono 1 hsub)
  simpa [Real.norm_eq_abs] using le_of_tendsto hnorm hle_ev

/-- Single-step feasibility of noisy `A-OBD`: when `0 < δ` and `α ≤ δ`, `x_t` lies between
`x_{t-1}` and `x*_t`, hence `x_t ∈ [0, 1]`. -/
theorem aobdStep_noisy_between_and_mem {M : ℝ} {f f' : ℝ → ℝ}
    (hf : IsSmoothConvexCost M f f') {xPrev gradAvl δ α : ℝ}
    (hxPrev : xPrev ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' xPrev|) (hnoise : |gradAvl - f' xPrev| ≤ α)
    (hδ_pos : 0 < δ) (hαδ : α ≤ δ) :
    ∃ xStar ∈ Set.Icc (0 : ℝ) 1, f xStar = 0 ∧
      ((xPrev ≤ aobdStep (f xPrev) gradAvl xPrev δ ∧
          aobdStep (f xPrev) gradAvl xPrev δ ≤ xStar) ∨
       (xStar ≤ aobdStep (f xPrev) gradAvl xPrev δ ∧
          aobdStep (f xPrev) gradAvl xPrev δ ≤ xPrev)) ∧
      aobdStep (f xPrev) gradAvl xPrev δ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨xStar, hxStar, hmin⟩ := hf.exists_min_zero
  obtain ⟨hsign_raw, _, habs_ge⟩ := noisy_grad_sign_and_abs hα0 hA4 hnoise
  have hsign : (f' xPrev = 0 ∧ gradAvl = 0) ∨
      (f' xPrev < 0 ∧ gradAvl < 0) ∨ (0 < f' xPrev ∧ 0 < gradAvl) := by
    rcases hsign_raw with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hscale : |f' xPrev| ≤ δ + |gradAvl| := by linarith
  have hbw := aobdStep_between_min hf hxPrev hxStar hmin hδ_pos hsign hscale
  refine ⟨xStar, hxStar, hmin, hbw, ?_⟩
  rcases hbw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_trans hxPrev.1 h1, le_trans h2 hxStar.2⟩
  · exact ⟨le_trans hxStar.1 h1, le_trans h2 hxPrev.2⟩

/-- Trajectory feasibility of `aobdNoisyAdaptiveTrajectory` under A1–A4 with the repaired step-size
parameter `δ_t = G + L - |∇_t^{avl}|` (`remark:beta`). -/
theorem aobdNoisyAdaptiveTrajectory_feasible {M L G α : ℝ} {f f' gradOracle : ℕ → ℝ → ℝ}
    {x₀ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hA1 : SatisfiesA1 M f f' T)
    (hnoise : IsNoisyGradientOracle α f' gradOracle T)
    (hA3 : SatisfiesA3 G (fun t ↦ gradOracle t
      (aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L) (t - 1))) T)
    (hA4 : SatisfiesA4 α f'
      (aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L)) T)
    (hαL : α ≤ L) (hL : 0 < L) :
    IsFeasibleTrajectory x₀ T
      (aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L)) := by
  refine ⟨rfl, ?_⟩
  intro t ht
  induction t with
  | zero => exact hx₀
  | succ k ih =>
    have hkT : k ≤ T := by have := (Finset.mem_Icc.mp ht).2; omega
    have hxPrev : aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L) k ∈
        Set.Icc (0 : ℝ) 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hx₀
      · exact ih (Finset.mem_Icc.mpr ⟨hkpos, hkT⟩)
    have hA4k := hA4.2 (k + 1) ht
    have hA3k := hA3.2 (k + 1) ht
    have hnoisek := hnoise.2 (k + 1) ht _ hxPrev
    simp only [Nat.add_sub_cancel] at hA3k hA4k
    have hδ_pos : 0 < noisyDeltaRepaired G L
        (gradOracle (k + 1) (aobdNoisyAdaptiveTrajectory f gradOracle x₀
          (noisyDeltaRepaired G L) k)) := by
      rw [noisyDeltaRepaired]
      linarith
    have hαδ : α ≤ noisyDeltaRepaired G L
        (gradOracle (k + 1) (aobdNoisyAdaptiveTrajectory f gradOracle x₀
          (noisyDeltaRepaired G L) k)) := by
      rw [noisyDeltaRepaired]
      linarith
    obtain ⟨_, _, _, _, hmem⟩ := aobdStep_noisy_between_and_mem (hA1 (k + 1) ht) hxPrev
      hnoise.1 hA4k hnoisek hδ_pos hαδ
    simpa [aobdNoisyAdaptiveTrajectory_succ] using hmem

private lemma aobdStep_switching_abs {fVal grad xPrev δ : ℝ}
    (hfVal : 0 ≤ fVal) (hg : grad ≠ 0) (hden : 0 < δ + |grad|) :
    |aobdStep fVal grad xPrev δ - xPrev| = fVal / (δ + |grad|) := by
  rw [aobdStep_def]
  have hsub : xPrev - fVal * Real.sign grad / (δ + |grad|) - xPrev =
      -(fVal * Real.sign grad / (δ + |grad|)) := by ring
  rw [hsub, abs_neg, abs_div, abs_mul, abs_of_nonneg hfVal, abs_of_pos hden]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_neg, abs_one, mul_one]
  · rw [Real.sign_of_pos hpos, abs_one, mul_one]

/-- Equations `eq:Mupline` and `eq:Mundline`: extremal switching costs `M̄_t` and `M̲_t` expressed
in terms of the true-gradient switching cost `M_t^{true}`. -/
theorem noisy_extremal_switching_eq {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {δ α : ℝ} {t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t))
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' t (x (t - 1))|) (hδ : α < δ) :
    |noisyUpperStep f f' x δ α t - x (t - 1)| =
      |noisyTrueStep f f' x δ t - x (t - 1)| *
        ((|f' t (x (t - 1))| + δ) / (|f' t (x (t - 1))| - α + δ)) ∧
    |noisyLowerStep f f' x δ α t - x (t - 1)| =
      |noisyTrueStep f f' x δ t - x (t - 1)| *
        ((|f' t (x (t - 1))| + δ) / (|f' t (x (t - 1))| + α + δ)) := by
  set grad := f' t (x (t - 1))
  set fVal := f t (x (t - 1))
  have hfVal : 0 ≤ fVal := hf.nonneg _ hxPrev
  obtain ⟨hsign, habs_minus, habs_plus⟩ := extremal_grad_sign_abs hα0 hA4
  have hg_ne : grad ≠ 0 := by intro h0; rw [h0, abs_zero] at hA4; linarith
  have hgm_ne : grad - Real.sign grad * α ≠ 0 := by
    rcases hsign with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> linarith
  have hgp_ne : grad + Real.sign grad * α ≠ 0 := by
    rcases hsign with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> linarith
  have hden0 : 0 < δ + |grad| := by linarith
  have hdenm : 0 < δ + |grad - Real.sign grad * α| := by linarith
  have hdenp : 0 < δ + |grad + Real.sign grad * α| := by linarith
  have hm0 : |noisyTrueStep f f' x δ t - x (t - 1)| = fVal / (δ + |grad|) :=
    aobdStep_switching_abs hfVal hg_ne hden0
  have hmm : |noisyUpperStep f f' x δ α t - x (t - 1)| =
      fVal / (δ + |grad - Real.sign grad * α|) :=
    aobdStep_switching_abs hfVal hgm_ne hdenm
  have hmp : |noisyLowerStep f f' x δ α t - x (t - 1)| =
      fVal / (δ + |grad + Real.sign grad * α|) :=
    aobdStep_switching_abs hfVal hgp_ne hdenp
  rw [hm0, hmm, hmp, habs_minus, habs_plus]
  have hd1 : |grad| - α + δ ≠ 0 := by linarith
  have hd2 : |grad| + α + δ ≠ 0 := by linarith
  have hd3 : |grad| + δ ≠ 0 := by linarith
  have hc1 : δ + (|grad| - α) = |grad| - α + δ := by ring
  have hc2 : δ + (|grad| + α) = |grad| + α + δ := by ring
  have hc3 : δ + |grad| = |grad| + δ := by ring
  rw [hc1, hc2, hc3]
  constructor
  · rw [div_mul_div_cancel₀ hd3]
  · rw [div_mul_div_cancel₀ hd3]

private lemma convexOn_le_of_between_min {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {xStar y z : ℝ} (hxStar : xStar ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hmin : f xStar = 0) (hfz : 0 ≤ f z)
    (hbw : (z ≤ y ∧ y ≤ xStar) ∨ (xStar ≤ y ∧ y ≤ z)) :
    f y ≤ f z := by
  by_cases hzx : z = xStar
  · subst hzx
    have hyz : y = z := by rcases hbw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    subst hyz; exact le_rfl
  · have hpos : 0 < |z - xStar| := abs_pos.mpr (sub_ne_zero.mpr hzx)
    set θ : ℝ := |z - y| / |z - xStar|
    have hθ_nonneg : 0 ≤ θ := div_nonneg (abs_nonneg _) hpos.le
    have hθ_le : θ ≤ 1 := by
      rw [div_le_one hpos]
      rcases hbw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (le_trans h1 h2))]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (le_trans h1 h2))]
        linarith
    have hy_eq : y = (1 - θ) • z + θ • xStar := by
      dsimp [θ]
      rcases hbw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (le_trans h1 h2))]
        have hne : z - xStar ≠ 0 := sub_ne_zero.mpr hzx
        field_simp [hne]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (le_trans h1 h2))]
        have hne : z - xStar ≠ 0 := sub_ne_zero.mpr hzx
        field_simp [hne]; ring
    have hc := hconv.2 hz hxStar (sub_nonneg.mpr hθ_le) hθ_nonneg (sub_add_cancel 1 θ)
    rw [← hy_eq, smul_eq_mul, smul_eq_mul, hmin, mul_zero, add_zero] at hc
    nlinarith

/-- Sandwiching of received switching and hitting costs (`ineq:UB-LB-Mt`, `ineq:UB-LB-Ht`) and
exact distance identities `|x_t^{true} - x̄_t| = M̄_t - M_t^{true}` and
`|x_t^{true} - x̲_t| = M_t^{true} - M̲_t` (`proof:Theorem-4`). -/
theorem noisy_extremal_sandwich {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {gradAvl δ α : ℝ} {t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t))
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' t (x (t - 1))|)
    (hnoise : |gradAvl - f' t (x (t - 1))| ≤ α) (hδ : α < δ) :
    let xPrev := x (t - 1)
    let xRec := aobdStep (f t xPrev) gradAvl xPrev δ
    let xTrue := noisyTrueStep f f' x δ t
    let xOver := noisyUpperStep f f' x δ α t
    let xUnder := noisyLowerStep f f' x δ α t
    xOver ∈ Set.Icc (0 : ℝ) 1 ∧
      xUnder ∈ Set.Icc (0 : ℝ) 1 ∧
      |xUnder - xPrev| ≤ |xRec - xPrev| ∧
      |xRec - xPrev| ≤ |xOver - xPrev| ∧
      f t xOver ≤ f t xRec ∧
      f t xRec ≤ f t xUnder ∧
      |xTrue - xOver| = |xOver - xPrev| - |xTrue - xPrev| ∧
      |xTrue - xUnder| = |xTrue - xPrev| - |xUnder - xPrev| := by
  dsimp only
  set xPrev := x (t - 1)
  set grad := f' t xPrev
  set fVal := f t xPrev
  have hfVal : 0 ≤ fVal := hf.nonneg xPrev hxPrev
  obtain ⟨xStar, hxStar, hmin⟩ := hf.exists_min_zero
  obtain ⟨hsign_ga, habs_ga_bounds, habs_g_bounds⟩ := noisy_grad_sign_and_abs hα0 hA4 hnoise
  obtain ⟨hsign_ext, habs_gm, habs_gp⟩ := extremal_grad_sign_abs hα0 hA4
  have hbw_over : (xPrev ≤ noisyUpperStep f f' x δ α t ∧
      noisyUpperStep f f' x δ α t ≤ xStar) ∨
      (xStar ≤ noisyUpperStep f f' x δ α t ∧
      noisyUpperStep f f' x δ α t ≤ xPrev) := by
    refine aobdStep_between_min hf hxPrev hxStar hmin (by linarith) ?_ ?_
    · rcases hsign_ext with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rw [habs_gm]; linarith
  have hbw_under : (xPrev ≤ noisyLowerStep f f' x δ α t ∧
      noisyLowerStep f f' x δ α t ≤ xStar) ∨
      (xStar ≤ noisyLowerStep f f' x δ α t ∧
      noisyLowerStep f f' x δ α t ≤ xPrev) := by
    refine aobdStep_between_min hf hxPrev hxStar hmin (by linarith) ?_ ?_
    · rcases hsign_ext with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h3⟩)
      · exact Or.inr (Or.inr ⟨h1, h3⟩)
    · rw [habs_gp]; linarith
  have hxOver_mem : noisyUpperStep f f' x δ α t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hbw_over with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans hxPrev.1 h1, le_trans h2 hxStar.2⟩
    · exact ⟨le_trans hxStar.1 h1, le_trans h2 hxPrev.2⟩
  have hxUnder_mem : noisyLowerStep f f' x δ α t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hbw_under with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans hxPrev.1 h1, le_trans h2 hxStar.2⟩
    · exact ⟨le_trans hxStar.1 h1, le_trans h2 hxPrev.2⟩
  have hbw_rec := aobdStep_noisy_between_and_mem hf hxPrev hα0 hA4 hnoise
    (hδ_pos := by linarith) (hαδ := le_of_lt hδ)
  obtain ⟨_, _, _, hbw_rec', hxRec_mem⟩ := hbw_rec
  have hden_p : 0 < δ + |grad + Real.sign grad * α| := by linarith
  have hden_ga : 0 < δ + |gradAvl| := by linarith
  have hden_0 : 0 < δ + |grad| := by linarith
  have hden_m : 0 < δ + |grad - Real.sign grad * α| := by linarith
  have hstep_p_le_ga : fVal / (δ + |grad + Real.sign grad * α|) ≤ fVal / (δ + |gradAvl|) :=
    div_le_div_of_nonneg_left hfVal hden_ga (by linarith)
  have hstep_ga_le_m : fVal / (δ + |gradAvl|) ≤ fVal / (δ + |grad - Real.sign grad * α|) :=
    div_le_div_of_nonneg_left hfVal hden_m (by linarith)
  have hstep_p_le_0 : fVal / (δ + |grad + Real.sign grad * α|) ≤ fVal / (δ + |grad|) :=
    div_le_div_of_nonneg_left hfVal hden_0 (by linarith)
  have hstep_0_le_m : fVal / (δ + |grad|) ≤ fVal / (δ + |grad - Real.sign grad * α|) :=
    div_le_div_of_nonneg_left hfVal hden_m (by linarith)
  rcases hsign_ga with ⟨hg_neg, hga_neg⟩ | ⟨hg_pos, hga_pos⟩
  · have hsign_ext' : grad - Real.sign grad * α < 0 ∧ grad + Real.sign grad * α < 0 := by
      rcases hsign_ext with ⟨_, h1, h2⟩ | ⟨h1, _, _⟩
      · exact ⟨h1, h2⟩
      · linarith
    have hs_g : Real.sign grad = -1 := Real.sign_of_neg hg_neg
    have hs_ga : Real.sign gradAvl = -1 := Real.sign_of_neg hga_neg
    have hs_gm : Real.sign (grad - Real.sign grad * α) = -1 := Real.sign_of_neg hsign_ext'.1
    have hs_gp : Real.sign (grad + Real.sign grad * α) = -1 := Real.sign_of_neg hsign_ext'.2
    have hEq_under : noisyLowerStep f f' x δ α t =
        xPrev + fVal / (δ + |grad + Real.sign grad * α|) := by
      dsimp only [noisyLowerStep]; rw [aobdStep_def, hs_gp]; ring
    have hEq_rec : aobdStep fVal gradAvl xPrev δ = xPrev + fVal / (δ + |gradAvl|) := by
      rw [aobdStep_def, hs_ga]; ring
    have hEq_true : noisyTrueStep f f' x δ t = xPrev + fVal / (δ + |grad|) := by
      dsimp only [noisyTrueStep]; rw [aobdStep_def, hs_g]; ring
    have hEq_over : noisyUpperStep f f' x δ α t =
        xPrev + fVal / (δ + |grad - Real.sign grad * α|) := by
      dsimp only [noisyUpperStep]; rw [aobdStep_def, hs_gm]; ring
    have hxStar_ge : noisyUpperStep f f' x δ α t ≤ xStar := by
      rcases hbw_over with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · have hpos_step : 0 ≤ fVal / (δ + |grad - Real.sign grad * α|) :=
          div_nonneg hfVal hden_m.le
        rw [hEq_over] at h1 h2 ⊢
        have htan := hf.tangent_le hxPrev hxStar
        rw [hmin] at htan
        have hxPrev_le_star : xPrev ≤ xStar := by nlinarith
        linarith
    have hchain : xPrev ≤ noisyLowerStep f f' x δ α t ∧
        noisyLowerStep f f' x δ α t ≤ aobdStep fVal gradAvl xPrev δ ∧
        aobdStep fVal gradAvl xPrev δ ≤ noisyUpperStep f f' x δ α t ∧
        noisyUpperStep f f' x δ α t ≤ xStar := by
      refine ⟨?_, ?_, ?_, hxStar_ge⟩
      · rw [hEq_under]; linarith [div_nonneg hfVal hden_p.le]
      · rw [hEq_under, hEq_rec]; linarith
      · rw [hEq_rec, hEq_over]; linarith
    have hchain_true : xPrev ≤ noisyLowerStep f f' x δ α t ∧
        noisyLowerStep f f' x δ α t ≤ noisyTrueStep f f' x δ t ∧
        noisyTrueStep f f' x δ t ≤ noisyUpperStep f f' x δ α t := by
      refine ⟨hchain.1, ?_, ?_⟩
      · rw [hEq_under, hEq_true]; linarith
      · rw [hEq_true, hEq_over]; linarith
    refine ⟨hxOver_mem, hxUnder_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hchain.1),
        abs_of_nonneg (sub_nonneg.mpr (le_trans hchain.1 hchain.2.1))]
      linarith [hchain.2.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_trans hchain.1 hchain.2.1)),
        abs_of_nonneg (sub_nonneg.mpr (le_trans hchain.1 (le_trans hchain.2.1 hchain.2.2.1)))]
      linarith [hchain.2.2.1]
    · exact convexOn_le_of_between_min hf.convexOn hxStar hxRec_mem hmin
        (hf.nonneg _ hxRec_mem) (Or.inl ⟨hchain.2.2.1, hchain.2.2.2⟩)
    · exact convexOn_le_of_between_min hf.convexOn hxStar hxUnder_mem hmin
        (hf.nonneg _ hxUnder_mem) (Or.inl ⟨hchain.2.1, le_trans hchain.2.2.1 hchain.2.2.2⟩)
    · rw [abs_of_nonpos (sub_nonpos.mpr hchain_true.2.2),
        abs_of_nonneg (sub_nonneg.mpr
          (le_trans hchain_true.1 (le_trans hchain_true.2.1 hchain_true.2.2))),
        abs_of_nonneg (sub_nonneg.mpr (le_trans hchain_true.1 hchain_true.2.1))]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hchain_true.2.1),
        abs_of_nonneg (sub_nonneg.mpr (le_trans hchain_true.1 hchain_true.2.1)),
        abs_of_nonneg (sub_nonneg.mpr hchain_true.1)]
      ring
  · have hsign_ext' : 0 < grad - Real.sign grad * α ∧ 0 < grad + Real.sign grad * α := by
      rcases hsign_ext with ⟨h1, _, _⟩ | ⟨_, h1, h2⟩
      · linarith
      · exact ⟨h1, h2⟩
    have hs_g : Real.sign grad = 1 := Real.sign_of_pos hg_pos
    have hs_ga : Real.sign gradAvl = 1 := Real.sign_of_pos hga_pos
    have hs_gm : Real.sign (grad - Real.sign grad * α) = 1 := Real.sign_of_pos hsign_ext'.1
    have hs_gp : Real.sign (grad + Real.sign grad * α) = 1 := Real.sign_of_pos hsign_ext'.2
    have hEq_under : noisyLowerStep f f' x δ α t =
        xPrev - fVal / (δ + |grad + Real.sign grad * α|) := by
      dsimp only [noisyLowerStep]; rw [aobdStep_def, hs_gp]; ring
    have hEq_rec : aobdStep fVal gradAvl xPrev δ = xPrev - fVal / (δ + |gradAvl|) := by
      rw [aobdStep_def, hs_ga]; ring
    have hEq_true : noisyTrueStep f f' x δ t = xPrev - fVal / (δ + |grad|) := by
      dsimp only [noisyTrueStep]; rw [aobdStep_def, hs_g]; ring
    have hEq_over : noisyUpperStep f f' x δ α t =
        xPrev - fVal / (δ + |grad - Real.sign grad * α|) := by
      dsimp only [noisyUpperStep]; rw [aobdStep_def, hs_gm]; ring
    have hxStar_le : xStar ≤ noisyUpperStep f f' x δ α t := by
      rcases hbw_over with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hpos_step : 0 ≤ fVal / (δ + |grad - Real.sign grad * α|) :=
          div_nonneg hfVal hden_m.le
        have h_eq : noisyUpperStep f f' x δ α t = xPrev := by rw [hEq_over] at h1 ⊢; linarith
        have htan := hf.tangent_le hxPrev hxStar
        rw [hmin] at htan
        have hxStar_le_prev : xStar ≤ xPrev := by nlinarith [hf.nonneg xPrev hxPrev]
        linarith
      · exact h1
    have hchain : xStar ≤ noisyUpperStep f f' x δ α t ∧
        noisyUpperStep f f' x δ α t ≤ aobdStep fVal gradAvl xPrev δ ∧
        aobdStep fVal gradAvl xPrev δ ≤ noisyLowerStep f f' x δ α t ∧
        noisyLowerStep f f' x δ α t ≤ xPrev := by
      refine ⟨hxStar_le, ?_, ?_, ?_⟩
      · rw [hEq_over, hEq_rec]; linarith
      · rw [hEq_rec, hEq_under]; linarith
      · rw [hEq_under]; linarith [div_nonneg hfVal hden_p.le]
    have hchain_true : noisyUpperStep f f' x δ α t ≤ noisyTrueStep f f' x δ t ∧
        noisyTrueStep f f' x δ t ≤ noisyLowerStep f f' x δ α t ∧
        noisyLowerStep f f' x δ α t ≤ xPrev := by
      refine ⟨?_, ?_, hchain.2.2.2⟩
      · rw [hEq_over, hEq_true]; linarith
      · rw [hEq_true, hEq_under]; linarith
    refine ⟨hxOver_mem, hxUnder_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hchain.2.2.2),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hchain.2.2.1 hchain.2.2.2))]
      linarith [hchain.2.2.1]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hchain.2.2.1 hchain.2.2.2)),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hchain.2.1 (le_trans hchain.2.2.1 hchain.2.2.2)))]
      linarith [hchain.2.1]
    · exact convexOn_le_of_between_min hf.convexOn hxStar hxRec_mem hmin
        (hf.nonneg _ hxRec_mem) (Or.inr ⟨hchain.1, hchain.2.1⟩)
    · exact convexOn_le_of_between_min hf.convexOn hxStar hxUnder_mem hmin
        (hf.nonneg _ hxUnder_mem) (Or.inr ⟨le_trans hchain.1 hchain.2.1, hchain.2.2.1⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr hchain_true.1),
        abs_of_nonpos (sub_nonpos.mpr
          (le_trans hchain_true.1 (le_trans hchain_true.2.1 hchain_true.2.2))),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hchain_true.2.1 hchain_true.2.2))]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hchain_true.2.1),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hchain_true.2.1 hchain_true.2.2)),
        abs_of_nonpos (sub_nonpos.mpr hchain_true.2.2)]
      ring

/-- Lemma `lemma:overline-UB` (line 814): lower bound on `H̄_t = f_t(x̄_t)` in terms of
`M̄_t = |x̄_t - x_{t-1}|`. -/
theorem noisy_overline_hitting_ge {M L : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {gradAvl δ α : ℝ} {T t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t)) (hA2 : SatisfiesA2 L f T) (ht : t ∈ Finset.Icc 1 T)
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' t (x (t - 1))|)
    (hnoise : |gradAvl - f' t (x (t - 1))| ≤ α) (hδ : α < δ) :
    let grad := f' t (x (t - 1))
    let xOver := noisyUpperStep f f' x δ α t
    let mOver := |xOver - x (t - 1)|
    (δ - α * L / (|grad| + δ - α)) * ((|grad| + δ - α) / (|grad| + δ)) * mOver ≤
      f t xOver := by
  dsimp only
  set grad := f' t (x (t - 1))
  set xTrue := noisyTrueStep f f' x δ t
  set xOver := noisyUpperStep f f' x δ α t
  set mTrue := |xTrue - x (t - 1)|
  set mOver := |xOver - x (t - 1)|
  obtain ⟨hxOver_mem, _, _, _, _, _, hdist_over, _⟩ :=
    noisy_extremal_sandwich hf hxPrev hα0 hA4 hnoise hδ
  obtain ⟨hmOver_eq, _⟩ := noisy_extremal_switching_eq hf hxPrev hα0 hA4 hδ
  have htrue_mem : xTrue ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨_, _, _, _, hmem⟩ := aobdStep_noisy_between_and_mem hf hxPrev hα0 hA4
      (gradAvl := f' t (x (t - 1))) (by simpa [sub_self, abs_zero] using hα0)
      (hδ_pos := by linarith) (hαδ := le_of_lt hδ)
    exact hmem
  have hlb_true : δ * mTrue ≤ f t xTrue :=
    fresh_hitting_ge_mul_switching (f := fun _ ↦ f t) (f' := fun _ ↦ f' t)
      hxPrev (fun _ _ ↦ hf) (by linarith) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  have hlip : f t xTrue - f t xOver ≤ L * |xTrue - xOver| :=
    le_trans (le_abs_self _) (hA2.2 t ht xTrue htrue_mem xOver hxOver_mem)
  have hdist_expr : |xTrue - xOver| = α * mTrue / (|grad| + δ - α) := by
    rw [hdist_over, hmOver_eq]
    dsimp only [mTrue, xTrue, grad]
    have hd : |f' t (x (t - 1))| - α + δ ≠ 0 := by linarith
    rw [show |f' t (x (t - 1))| + δ - α = |f' t (x (t - 1))| - α + δ by ring]
    rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]; ring
  have hmTrue_eq : mTrue = ((|grad| + δ - α) / (|grad| + δ)) * mOver := by
    dsimp only [mTrue, mOver, xTrue, xOver, grad]
    rw [hmOver_eq]
    have hd1 : |f' t (x (t - 1))| - α + δ ≠ 0 := by linarith
    have hd2 : |f' t (x (t - 1))| + δ ≠ 0 := by linarith
    rw [show |f' t (x (t - 1))| + δ - α = |f' t (x (t - 1))| - α + δ by ring]
    rw [mul_left_comm, div_mul_div_cancel₀ hd2, div_self hd1, mul_one]
  calc (δ - α * L / (|grad| + δ - α)) * ((|grad| + δ - α) / (|grad| + δ)) * mOver
      = δ * (((|grad| + δ - α) / (|grad| + δ)) * mOver) -
          L * (α * (((|grad| + δ - α) / (|grad| + δ)) * mOver) / (|grad| + δ - α)) := by ring
    _ = δ * mTrue - L * |xTrue - xOver| := by rw [← hmTrue_eq, ← hdist_expr]
    _ ≤ f t xTrue - L * |xTrue - xOver| := by linarith
    _ ≤ f t xOver := by linarith

/-- Lemma `lemma:underline-LB` (line 836): upper bound on `H̲_t = f_t(x̲_t)` in terms of
`M̲_t = |x̲_t - x_{t-1}|`. -/
theorem noisy_underline_hitting_le {M L : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {gradAvl δ α : ℝ} {T t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t)) (hA2 : SatisfiesA2 L f T) (ht : t ∈ Finset.Icc 1 T)
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' t (x (t - 1))|)
    (hnoise : |gradAvl - f' t (x (t - 1))| ≤ α) (hδ : α < δ) :
    let grad := f' t (x (t - 1))
    let xUnder := noisyLowerStep f f' x δ α t
    let mUnder := |xUnder - x (t - 1)|
    f t xUnder ≤
      (δ + M / 2 + α * L / (|grad| + δ + α)) * ((|grad| + δ + α) / (|grad| + δ)) * mUnder := by
  dsimp only
  set grad := f' t (x (t - 1))
  set xTrue := noisyTrueStep f f' x δ t
  set xUnder := noisyLowerStep f f' x δ α t
  set mTrue := |xTrue - x (t - 1)|
  set mUnder := |xUnder - x (t - 1)|
  obtain ⟨_, hxUnder_mem, _, _, _, _, _, hdist_under⟩ :=
    noisy_extremal_sandwich hf hxPrev hα0 hA4 hnoise hδ
  obtain ⟨_, hmUnder_eq⟩ := noisy_extremal_switching_eq hf hxPrev hα0 hA4 hδ
  have htrue_mem : xTrue ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨_, _, _, _, hmem⟩ := aobdStep_noisy_between_and_mem hf hxPrev hα0 hA4
      (gradAvl := f' t (x (t - 1))) (by simpa [sub_self, abs_zero] using hα0)
      (hδ_pos := by linarith) (hαδ := le_of_lt hδ)
    exact hmem
  have hub_true : f t xTrue ≤ (δ + M / 2) * mTrue :=
    fresh_hitting_le_mul_switching (f := fun _ ↦ f t) (f' := fun _ ↦ f' t)
      hxPrev (fun _ _ ↦ hf) (by linarith) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  have hlip : f t xUnder - f t xTrue ≤ L * |xTrue - xUnder| := by
    rw [abs_sub_comm]
    exact le_trans (le_abs_self _) (hA2.2 t ht xUnder hxUnder_mem xTrue htrue_mem)
  have hdist_expr : |xTrue - xUnder| = α * mTrue / (|grad| + δ + α) := by
    rw [hdist_under, hmUnder_eq]
    dsimp only [mTrue, xTrue, grad]
    have hd : |f' t (x (t - 1))| + α + δ ≠ 0 := by linarith
    rw [show |f' t (x (t - 1))| + δ + α = |f' t (x (t - 1))| + α + δ by ring]
    rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]; ring
  have hmTrue_eq : mTrue = ((|grad| + δ + α) / (|grad| + δ)) * mUnder := by
    dsimp only [mTrue, mUnder, xTrue, xUnder, grad]
    rw [hmUnder_eq]
    have hd1 : |f' t (x (t - 1))| + α + δ ≠ 0 := by linarith
    have hd2 : |f' t (x (t - 1))| + δ ≠ 0 := by linarith
    rw [show |f' t (x (t - 1))| + δ + α = |f' t (x (t - 1))| + α + δ by ring]
    rw [mul_left_comm, div_mul_div_cancel₀ hd2, div_self hd1, mul_one]
  calc f t xUnder
      ≤ f t xTrue + L * |xTrue - xUnder| := by linarith
    _ ≤ (δ + M / 2) * mTrue + L * |xTrue - xUnder| := by linarith
    _ = (δ + M / 2) * (((|grad| + δ + α) / (|grad| + δ)) * mUnder) +
          L * (α * (((|grad| + δ + α) / (|grad| + δ)) * mUnder) / (|grad| + δ + α)) := by
        rw [← hmTrue_eq, ← hdist_expr]
    _ = (δ + M / 2 + α * L / (|grad| + δ + α)) * ((|grad| + δ + α) / (|grad| + δ)) * mUnder := by
        ring

/-- Lemma `lemma:received-LB-noisy` (line 857): lower bound on received hitting cost `H_t`
in terms of received switching cost `M_t` and true gradient magnitude `|∇_t|`. -/
theorem noisy_received_hitting_ge {M L : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {gradAvl δ α : ℝ} {T t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t)) (hA2 : SatisfiesA2 L f T) (ht : t ∈ Finset.Icc 1 T)
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' t (x (t - 1))|)
    (hnoise : |gradAvl - f' t (x (t - 1))| ≤ α) (hδ : α < δ)
    (hnonneg : 0 ≤ δ - α * L / (|f' t (x (t - 1))| + δ - α)) :
    let grad := f' t (x (t - 1))
    let xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
    (δ - α * L / (|grad| + δ - α)) * ((|grad| + δ - α) / (|grad| + δ)) *
      |xRec - x (t - 1)| ≤ f t xRec := by
  dsimp only
  set grad := f' t (x (t - 1))
  set xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
  set xOver := noisyUpperStep f f' x δ α t
  obtain ⟨_, _, _, hm_le, hh_ge, _, _, _⟩ :=
    noisy_extremal_sandwich hf hxPrev hα0 hA4 hnoise hδ
  have hbase := noisy_overline_hitting_ge hf hA2 ht hxPrev hα0 hA4 hnoise hδ
  have hfac_nonneg : 0 ≤ (δ - α * L / (|grad| + δ - α)) * ((|grad| + δ - α) / (|grad| + δ)) := by
    refine mul_nonneg hnonneg (div_nonneg ?_ ?_) <;> linarith
  exact le_trans (mul_le_mul_of_nonneg_left hm_le hfac_nonneg) (le_trans hbase hh_ge)

/-- Lemma `lemma:received-UB-noisy` (line 870): upper bound on received hitting cost `H_t`
in terms of received switching cost `M_t` and true gradient magnitude `|∇_t|`. -/
theorem noisy_received_hitting_le {M L : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {gradAvl δ α : ℝ} {T t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t)) (hA2 : SatisfiesA2 L f T) (ht : t ∈ Finset.Icc 1 T)
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' t (x (t - 1))|)
    (hnoise : |gradAvl - f' t (x (t - 1))| ≤ α) (hδ : α < δ) :
    let grad := f' t (x (t - 1))
    let xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
    f t xRec ≤
      (δ + M / 2 + α * L / (|grad| + δ + α)) * ((|grad| + δ + α) / (|grad| + δ)) *
        |xRec - x (t - 1)| := by
  dsimp only
  set grad := f' t (x (t - 1))
  set xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
  set xUnder := noisyLowerStep f f' x δ α t
  obtain ⟨_, _, hm_ge, _, _, hh_le, _, _⟩ :=
    noisy_extremal_sandwich hf hxPrev hα0 hA4 hnoise hδ
  have hbase := noisy_underline_hitting_le hf hA2 ht hxPrev hα0 hA4 hnoise hδ
  have hL0 : 0 ≤ L := hA2.1
  have hM0 : 0 ≤ M := hf.smooth_nonneg
  have hfac_nonneg :
      0 ≤ (δ + M / 2 + α * L / (|grad| + δ + α)) * ((|grad| + δ + α) / (|grad| + δ)) := by
    refine mul_nonneg ?_ (div_nonneg (by linarith) (by linarith))
    have : 0 ≤ α * L / (|grad| + δ + α) := div_nonneg (mul_nonneg hα0 hL0) (by linarith)
    linarith
  exact le_trans hh_le (le_trans hbase (mul_le_mul_of_nonneg_left hm_ge hfac_nonneg))

/-- Lemma `lemma:noisy-bounds` (line 885): eliminates the unknown true gradient `|∇_t|` via
`|∇_t^{avl}| - α ≤ |∇_t| ≤ |∇_t^{avl}| + α` to obtain `a M_t ≤ H_t ≤ b M_t`. -/
theorem noisy_step_cost_bounds {M L : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {gradAvl δ α : ℝ} {T t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t)) (hA2 : SatisfiesA2 L f T) (ht : t ∈ Finset.Icc 1 T)
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA4 : α < |f' t (x (t - 1))|)
    (hnoise : |gradAvl - f' t (x (t - 1))| ≤ α) (hδ : α < δ)
    (hden : 2 * α < |gradAvl| + δ)
    (ha_nonneg : 0 ≤ δ - α * L / (|gradAvl| + δ - 2 * α)) :
    let xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
    noisyLowerRatio L α δ |gradAvl| * |xRec - x (t - 1)| ≤ f t xRec ∧
      f t xRec ≤ noisyUpperRatio M L α δ |gradAvl| * |xRec - x (t - 1)| := by
  dsimp only
  set grad := f' t (x (t - 1))
  set xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
  have hA4' : α < |grad| := hA4
  obtain ⟨_, _, habs_g_lo, habs_g_hi⟩ :
      ((f' t (x (t - 1)) < 0 ∧ gradAvl < 0) ∨ (0 < f' t (x (t - 1)) ∧ 0 < gradAvl)) ∧
      (|grad| - α ≤ |gradAvl| ∧ |gradAvl| ≤ |grad| + α) ∧
      (|gradAvl| - α ≤ |grad| ∧ |grad| ≤ |gradAvl| + α) :=
    noisy_grad_sign_and_abs hα0 hA4 hnoise
  have hL0 : 0 ≤ L := hA2.1
  have hM0 : 0 ≤ M := hf.smooth_nonneg
  have hm0 : 0 ≤ |xRec - x (t - 1)| := abs_nonneg _
  have hden1 : 0 < |gradAvl| + δ - 2 * α := by linarith
  have hden2 : 0 < |grad| + δ - α := by linarith [hA4']
  have hden3 : 0 < |gradAvl| + δ - α := by linarith [hA4', habs_g_hi]
  have hden4 : 0 < |grad| + δ := by linarith [hA4']
  have hden5 : 0 < |gradAvl| + δ := by linarith [hA4', habs_g_hi]
  have hden6 : 0 < |grad| + δ + α := by linarith [hA4']
  have hlo1 : δ - α * L / (|gradAvl| + δ - 2 * α) ≤ δ - α * L / (|grad| + δ - α) := by
    have hdiv : α * L / (|grad| + δ - α) ≤ α * L / (|gradAvl| + δ - 2 * α) :=
      div_le_div_of_nonneg_left (mul_nonneg hα0 hL0) hden1 (by linarith [habs_g_lo])
    linarith
  have hlo2 : 1 - α / (|gradAvl| + δ - α) ≤ (|grad| + δ - α) / (|grad| + δ) := by
    have hEq : (|grad| + δ - α) / (|grad| + δ) = 1 - α / (|grad| + δ) := by
      rw [div_eq_iff hden4.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden4.ne']
    rw [hEq]
    have hdiv : α / (|grad| + δ) ≤ α / (|gradAvl| + δ - α) :=
      div_le_div_of_nonneg_left hα0 hden3 (by linarith [habs_g_lo])
    linarith
  have hlow_raw := noisy_received_hitting_ge hf hA2 ht hxPrev hα0 hA4 hnoise hδ
    (le_trans ha_nonneg hlo1)
  have hlow_fac : noisyLowerRatio L α δ |gradAvl| ≤
      (δ - α * L / (|grad| + δ - α)) * ((|grad| + δ - α) / (|grad| + δ)) := by
    rw [noisyLowerRatio]
    refine mul_le_mul hlo1 hlo2 ?_ (le_trans ha_nonneg hlo1)
    rw [sub_nonneg, div_le_one hden3]
    linarith [hA4', habs_g_hi]
  have hup_raw := noisy_received_hitting_le hf hA2 ht hxPrev hα0 hA4 hnoise hδ
  have hup1 : δ + M / 2 + α * L / (|grad| + δ + α) ≤ δ + M / 2 + α * L / (|gradAvl| + δ) := by
    have hdiv : α * L / (|grad| + δ + α) ≤ α * L / (|gradAvl| + δ) :=
      div_le_div_of_nonneg_left (mul_nonneg hα0 hL0) hden5 (by linarith [habs_g_lo])
    linarith
  have hup2 : (|grad| + δ + α) / (|grad| + δ) ≤ 1 + α / (|gradAvl| + δ - α) := by
    have hEq : (|grad| + δ + α) / (|grad| + δ) = 1 + α / (|grad| + δ) := by
      rw [div_eq_iff hden4.ne', add_mul, one_mul, div_mul_cancel₀ _ hden4.ne']
    rw [hEq]
    have hdiv : α / (|grad| + δ) ≤ α / (|gradAvl| + δ - α) :=
      div_le_div_of_nonneg_left hα0 hden3 (by linarith [habs_g_lo])
    linarith
  have hup_fac : (δ + M / 2 + α * L / (|grad| + δ + α)) * ((|grad| + δ + α) / (|grad| + δ)) ≤
      noisyUpperRatio M L α δ |gradAvl| := by
    rw [noisyUpperRatio]
    refine mul_le_mul hup1 hup2 (div_nonneg (by linarith [abs_nonneg grad]) hden4.le) ?_
    have : 0 ≤ α * L / (|gradAvl| + δ) := div_nonneg (mul_nonneg hα0 hL0) hden5.le
    linarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hlow_fac hm0) hlow_raw,
    le_trans hup_raw (mul_le_mul_of_nonneg_right hup_fac hm0)⟩

/-- Positivity of `noisyHatARepaired G L α` when `0 < L`, `0 ≤ α`, and `3 * α < G + L`. -/
theorem noisyHatARepaired_pos {G L α : ℝ} (hL : 0 < L) (hα0 : 0 ≤ α) (h3α : 3 * α < G + L) :
    0 < noisyHatARepaired G L α := by
  rw [noisyHatARepaired]
  have hd1 : 0 < G + L - 2 * α := by linarith
  have hd2 : 0 < G + L - α := by linarith
  have h1 : L - α * L / (G + L - 2 * α) = L * (G + L - 3 * α) / (G + L - 2 * α) := by
    rw [eq_div_iff hd1.ne', sub_mul, div_mul_cancel₀ _ hd1.ne']; ring
  have h2 : 1 - α / (G + L - α) = (G + L - 2 * α) / (G + L - α) := by
    rw [eq_div_iff hd2.ne', sub_mul, div_mul_cancel₀ _ hd2.ne']; ring
  rw [h1, h2]
  exact mul_pos (div_pos (mul_pos hL (by linarith)) hd1) (div_pos hd1 hd2)

/-- Non-negativity of `noisyHatB M G L α` when `0 ≤ M`, `0 ≤ L`, `0 ≤ α`, and `3 * α < G + L`. -/
theorem noisyHatB_nonneg {M G L α : ℝ}
    (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hα0 : 0 ≤ α) (h3α : 3 * α < G + L) :
    0 ≤ noisyHatB M G L α := by
  rw [noisyHatB]
  have hd1 : 0 < G + L := by linarith
  have hd2 : 0 < G + L - α := by linarith
  have hterm : 0 ≤ α * L / (G + L) := div_nonneg (mul_nonneg hα0 hL0) hd1.le
  refine mul_nonneg (by linarith) ?_
  have : 0 ≤ α / (G + L - α) := div_nonneg hα0 hd2.le
  linarith

/-- Ordering `noisyHatARepaired G L α ≤ noisyHatB M G L α` when `0 ≤ M`, `0 < L`, `0 ≤ α`,
`0 ≤ G`, and `3 * α < G + L`. -/
theorem noisyHatARepaired_le_noisyHatB {M G L α : ℝ}
    (hM0 : 0 ≤ M) (hG0 : 0 ≤ G) (hL : 0 < L) (hα0 : 0 ≤ α) (h3α : 3 * α < G + L) :
    noisyHatARepaired G L α ≤ noisyHatB M G L α := by
  rw [noisyHatARepaired, noisyHatB]
  have hd1 : 0 < G + L - 2 * α := by linarith
  have hd2 : 0 < G + L - α := by linarith
  have hd3 : 0 < G + L := by linarith
  have h1_nonneg : 0 ≤ L - α * L / (G + L - 2 * α) := by
    rw [show L - α * L / (G + L - 2 * α) = L * (G + L - 3 * α) / (G + L - 2 * α) by
      rw [eq_div_iff hd1.ne', sub_mul, div_mul_cancel₀ _ hd1.ne']; ring]
    exact div_nonneg (mul_nonneg hL.le (by linarith)) hd1.le
  have h1_le : L - α * L / (G + L - 2 * α) ≤ G + L + M / 2 + α * L / (G + L) := by
    have hsub : 0 ≤ α * L / (G + L - 2 * α) := div_nonneg (mul_nonneg hα0 hL.le) hd1.le
    have hadd : 0 ≤ α * L / (G + L) := div_nonneg (mul_nonneg hα0 hL.le) hd3.le
    linarith
  have h2_nonneg : 0 ≤ 1 - α / (G + L - α) := by
    rw [sub_nonneg, div_le_one hd2]; linarith
  have h2_le : 1 - α / (G + L - α) ≤ 1 + α / (G + L - α) := by
    have : 0 ≤ α / (G + L - α) := div_nonneg hα0 hd2.le
    linarith
  exact mul_le_mul h1_le h2_le h2_nonneg (by linarith [h1_nonneg])

/-- Dynamic parameter substitution `δ_t = G + L - |∇_t^{avl}|` (`remark:beta`, `eq:new-ab`):
yields uniform step constants `â ≤ a` and `b ≤ b̂` under A2–A4. -/
theorem noisy_step_cost_bounds_repaired {M L G α : ℝ} {f f' : ℕ → ℝ → ℝ} {x : ℕ → ℝ}
    {gradAvl : ℝ} {T t : ℕ}
    (hf : IsSmoothConvexCost M (f t) (f' t)) (hA2 : SatisfiesA2 L f T) (ht : t ∈ Finset.Icc 1 T)
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hA3 : |gradAvl| ≤ G) (hA4 : α < |f' t (x (t - 1))|)
    (hnoise : |gradAvl - f' t (x (t - 1))| ≤ α) (h3α : 3 * α < G + L) :
    let δ := noisyDeltaRepaired G L gradAvl
    let xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
    0 < noisyHatARepaired G L α ∧
      noisyHatARepaired G L α * |xRec - x (t - 1)| ≤ f t xRec ∧
      f t xRec ≤ noisyHatB M G L α * |xRec - x (t - 1)| := by
  dsimp only
  set δ := noisyDeltaRepaired G L gradAvl
  set xRec := aobdStep (f t (x (t - 1))) gradAvl (x (t - 1)) δ
  have hgrad_le_L : |f' t (x (t - 1))| ≤ L := abs_deriv_le_of_satisfiesA2 hf hA2 ht hxPrev
  have hαL : α < L := lt_of_lt_of_le hA4 hgrad_le_L
  have hL : 0 < L := lt_of_le_of_lt hα0 hαL
  have hsum : |gradAvl| + δ = G + L := by dsimp only [δ, noisyDeltaRepaired]; ring
  have hδ_ge_L : L ≤ δ := by dsimp only [δ, noisyDeltaRepaired]; linarith
  have hδ_le_GL : δ ≤ G + L := by
    have : 0 ≤ |gradAvl| := abs_nonneg _
    dsimp only [δ, noisyDeltaRepaired]; linarith
  have hαδ : α < δ := lt_of_lt_of_le hαL hδ_ge_L
  have ha_pos : 0 < noisyHatARepaired G L α := noisyHatARepaired_pos hL hα0 h3α
  have ha_le : noisyHatARepaired G L α ≤ noisyLowerRatio L α δ |gradAvl| := by
    rw [noisyHatARepaired, noisyLowerRatio, hsum]
    have hd2 : 0 < G + L - α := by linarith
    have hfac2 : 0 ≤ 1 - α / (G + L - α) := by
      rw [sub_nonneg, div_le_one hd2]; linarith
    exact mul_le_mul_of_nonneg_right (by linarith) hfac2
  have hb_le : noisyUpperRatio M L α δ |gradAvl| ≤ noisyHatB M G L α := by
    rw [noisyUpperRatio, noisyHatB, hsum]
    have hd2 : 0 < G + L - α := by linarith
    have hfac2 : 0 ≤ 1 + α / (G + L - α) := by
      have : 0 ≤ α / (G + L - α) := div_nonneg hα0 hd2.le
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith) hfac2
  have ha_nonneg : 0 ≤ δ - α * L / (|gradAvl| + δ - 2 * α) := by
    rw [hsum]
    have hd1 : 0 < G + L - 2 * α := by linarith
    have hnum : 0 ≤ L - α * L / (G + L - 2 * α) := by
      rw [show L - α * L / (G + L - 2 * α) = L * (G + L - 3 * α) / (G + L - 2 * α) by
        rw [eq_div_iff hd1.ne', sub_mul, div_mul_cancel₀ _ hd1.ne']; ring]
      exact div_nonneg (mul_nonneg hL.le (by linarith)) hd1.le
    linarith
  obtain ⟨hlow, hup⟩ := noisy_step_cost_bounds hf hA2 ht hxPrev hα0 hA4 hnoise hαδ
    (by linarith) ha_nonneg
  have hm0 : 0 ≤ |xRec - x (t - 1)| := abs_nonneg _
  exact ⟨ha_pos,
    le_trans (mul_le_mul_of_nonneg_right ha_le hm0) hlow,
    le_trans hup (mul_le_mul_of_nonneg_right hb_le hm0)⟩

/-- Theorem 4 (`Theorem:UB-noisy`, repaired): under A1–A4 with `3α < G + L`, adaptive
`A-OBD(δ_t)` using `δ_t = G + L - |∇_t^{avl}|` achieves total cost at most
`max {1 + (2 + b̂) / â, 1 + b̂} * C_OPT`. -/
theorem aobd_noisy_fresh_totalCost_le {M L G α : ℝ} {f f' gradOracle : ℕ → ℝ → ℝ}
    {x₀ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hA1 : SatisfiesA1 M f f' T) (hA2 : SatisfiesA2 L f T)
    (hnoise : IsNoisyGradientOracle α f' gradOracle T)
    (hA3 : SatisfiesA3 G (fun t ↦ gradOracle t
      (aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L) (t - 1))) T)
    (hA4 : SatisfiesA4 α f'
      (aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L)) T)
    (hαL : α ≤ L) (h3α : 3 * α < G + L) (hL : 0 < L) (hM0 : 0 ≤ M) :
    totalCost f (aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L)) T ≤
      noisyCompetitiveBound (noisyHatARepaired G L α) (noisyHatB M G L α) * optCost f x₀ T := by
  set x := aobdNoisyAdaptiveTrajectory f gradOracle x₀ (noisyDeltaRepaired G L)
  have hfeas := aobdNoisyAdaptiveTrajectory_feasible hx₀ hA1 hnoise hA3 hA4 hαL hL
  have ha_pos : 0 < noisyHatARepaired G L α := noisyHatARepaired_pos hL hnoise.1 h3α
  have hb_nonneg : 0 ≤ noisyHatB M G L α := noisyHatB_nonneg hM0 hA2.1 hnoise.1 h3α
  have hab : noisyHatARepaired G L α ≤ noisyHatB M G L α :=
    noisyHatARepaired_le_noisyHatB hM0 hA3.1 hL hnoise.1 h3α
  obtain ⟨xOpt, hxOpt, hopt_eq⟩ := exists_optTrajectory hx₀
    (fun t ht ↦ (hA1 t ht).nonneg) (fun t ht ↦ (hA1 t ht).continuousOn)
  rw [noisyCompetitiveBound, ← hopt_eq]
  let a := noisyHatARepaired G L α
  let b := noisyHatB M G L α
  have hsum_step : ∀ t ∈ Finset.Icc 1 T,
      hittingCost f x t + switchingCost x t + deltaPhi (1 + b) x xOpt t ≤
        max (1 + b) (1 + (2 + b) / a) * (hittingCost f xOpt t + switchingCost xOpt t) := by
    intro t ht
    have hft := hA1 t ht
    have hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1 := by
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
      rcases eq_or_lt_of_le ht1 with rfl | htgt
      · exact hx₀
      · exact hfeas.2 (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep_eq : x t = aobdStep (f t (x (t - 1))) (gradOracle t (x (t - 1))) (x (t - 1))
        (noisyDeltaRepaired G L (gradOracle t (x (t - 1)))) := by
      rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rfl
    have hA3t : |gradOracle t (x (t - 1))| ≤ G := hA3.2 t ht
    have hδ_pos : 0 < noisyDeltaRepaired G L (gradOracle t (x (t - 1))) := by
      rw [noisyDeltaRepaired]
      linarith
    have hαδ : α ≤ noisyDeltaRepaired G L (gradOracle t (x (t - 1))) := by
      rw [noisyDeltaRepaired]
      linarith
    obtain ⟨xStar, hxStar, hmin, hbw, _⟩ := aobdStep_noisy_between_and_mem hft hxPrev
      hnoise.1 (hA4.2 t ht) (hnoise.2 t ht _ hxPrev) hδ_pos hαδ
    have hbetween : ∃ xStar ∈ Set.Icc (0 : ℝ) 1, f t xStar = 0 ∧
        ((x (t - 1) ≤ x t ∧ x t ≤ xStar) ∨ (xStar ≤ x t ∧ x t ≤ x (t - 1))) := by
      refine ⟨xStar, hxStar, hmin, ?_⟩
      rwa [hstep_eq]
    obtain ⟨_, hlow, hup⟩ := noisy_step_cost_bounds_repaired hft hA2 ht hxPrev hnoise.1
      (hA3.2 t ht) (hA4.2 t ht) (hnoise.2 t ht _ hxPrev) h3α
    have hLB : a * switchingCost x t ≤ hittingCost f x t := by
      rw [hittingCost_def, switchingCost_def, hstep_eq]
      exact hlow
    have hUB : hittingCost f x t ≤ b * switchingCost x t := by
      rw [hittingCost_def, switchingCost_def, hstep_eq]
      exact hup
    exact amortized_step_bound_of_cost_ratio ha_pos hab hft hxPrev (hxOpt.2 t ht)
      hLB hUB hbetween
  have hsum_le := Finset.sum_le_sum hsum_step
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hx0_eq : xOpt 0 = x 0 := hxOpt.1.trans hfeas.1.symm
  have hphi_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 T, deltaPhi (1 + b) x xOpt t :=
    sum_deltaPhi_nonneg (by linarith) hx0_eq T
  have htot_alg : totalCost f x T =
      ∑ t ∈ Finset.Icc 1 T, (hittingCost f x t + switchingCost x t) := rfl
  have htot_opt : totalCost f xOpt T =
      ∑ t ∈ Finset.Icc 1 T, (hittingCost f xOpt t + switchingCost xOpt t) := rfl
  rw [htot_alg, htot_opt, max_comm]
  linarith

/-- Theorem 5 (`Theorem:LB-noisy`): for any noise level `α > 3 / 2` and any causal online
algorithm in the noisy fresh-gradient setting, there exists an instance satisfying A1–A4
(with `M = L = 5α`, `G = 2α`, and noiseless oracle `gradOracle_t = f'_t`) forcing competitive
ratio at least `(2α) / 45 = Ω(α)`. -/
theorem noisy_lowerBound_linear_alpha (alg : OnlineFreshAlgorithm) {α : ℝ} (hα : 3 / 2 < α) :
    ∃ (f f' : ℝ → ℝ), IsSmoothConvexCost (5 * α) f f' ∧
      SatisfiesA2 (5 * α) (fun _ ↦ f) 1 ∧
      IsNoisyGradientOracle α (fun _ ↦ f') (fun _ ↦ f') 1 ∧
      SatisfiesA3 (2 * α) (fun t ↦ f' (alg.run (fun _ ↦ f) (fun _ ↦ f') 0 (t - 1))) 1 ∧
      SatisfiesA4 α (fun _ ↦ f') (alg.run (fun _ ↦ f) (fun _ ↦ f') 0) 1 ∧
      (0 : ℝ) < optCost (fun _ ↦ f) 0 1 ∧
      (2 * α / 45) * optCost (fun _ ↦ f) 0 1 ≤
        totalCost (fun _ ↦ f) (alg.run (fun _ ↦ f) (fun _ ↦ f') 0) 1 := by
  have hM : 0 < 5 * α := by linarith
  have hg0 : 3 < 2 * α := by linarith
  have hdom : 5 * (2 * α) / (2 * (5 * α)) ≤ 1 := by
    have : 5 * (2 * α) / (2 * (5 * α)) = 1 := by field_simp [hM.ne']
    linarith
  obtain ⟨f, f', hf, hA2, hf'0, hopt, hle⟩ := fresh_lowerBound_of_grad alg hM hg0 hdom
  have hA2' : SatisfiesA2 (5 * α) (fun _ ↦ f) 1 := by
    rwa [max_eq_right (by linarith)] at hA2
  have hnoise : IsNoisyGradientOracle α (fun _ ↦ f') (fun _ ↦ f') 1 := by
    refine ⟨by linarith, fun t _ x _ ↦ ?_⟩
    simp [le_of_lt (by linarith : 0 < α)]
  have hA4 : SatisfiesA4 α (fun _ ↦ f') (alg.run (fun _ ↦ f) (fun _ ↦ f') 0) 1 := by
    refine ⟨by linarith, fun t ht ↦ ?_⟩
    have ht1 : t = 1 := by rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; omega
    subst ht1
    simp only [Nat.sub_self]
    rw [OnlineFreshAlgorithm.run_zero, hf'0, abs_neg, abs_of_pos (by linarith : 0 < 2 * α)]
    linarith
  have hA3 : SatisfiesA3 (2 * α) (fun t ↦ f' (alg.run (fun _ ↦ f) (fun _ ↦ f') 0 (t - 1))) 1 := by
    refine ⟨by linarith, fun t ht ↦ ?_⟩
    have ht1 : t = 1 := by rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; omega
    subst ht1
    simp only [Nat.sub_self]
    rw [OnlineFreshAlgorithm.run_zero, hf'0, abs_neg, abs_of_pos (by linarith : 0 < 2 * α)]
  exact ⟨f, f', hf, hA2', hnoise, hA3, hA4, hopt, hle⟩

end

end Papers.arxiv_2507_04133
