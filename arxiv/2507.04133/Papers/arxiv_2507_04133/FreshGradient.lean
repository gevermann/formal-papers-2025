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
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fresh Gradient Upper Bound (`Theorem:UB-fresh`)

Formalizes the fresh-gradient upper bound for 1D online convex optimization with linear switching
cost (`arXiv:2507.04133`, Section `sec:fresh-grad` and Appendix `proof:theorem-1`).

## Main declarations

- `Papers.arxiv_2507_04133.deltaHat`, `deltaStar`, `freshUpperRatio`, `freshUpperRatioRepaired`
- `Papers.arxiv_2507_04133.fresh_hitting_ge_mul_switching` (`lemma:lb-cost`)
- `Papers.arxiv_2507_04133.fresh_hitting_le_mul_switching` (`lemma:ub-cost`)
- `Papers.arxiv_2507_04133.amortized_step_bound_of_cost_ratio` (`eq:ub-fresh` core step)
- `Papers.arxiv_2507_04133.aobd_fresh_totalCost_le_of_pos`,
  `aobd_fresh_totalCost_le_deltaHat`, `aobd_fresh_totalCost_le_deltaStar` (`Theorem:UB-fresh`)

## Source correspondence

- `lemma:lb-cost`, `lemma:ub-cost`: `IEEE-SingleGradient-OCO.tex` lines 481-501
- `Theorem:UB-fresh`, `eq:ub-fresh`: lines 231-237, 505-564

## Formalization Notes

In `Theorem:UB-fresh` (lines 234-236 and 556-560), the source formula writes `+ 7` under the
radical in `deltaHat` and the upper-bound expression instead of `+ 8` when equating the two
branches `δ + 1 + M/2` and `2 + 2/δ + M/(2δ)`. With `+ 7`, the second branch equals
`freshUpperRatio M + 1 / (4 * deltaHat M)` and exceeds `freshUpperRatio M` (explicit
counterexample in `Papers/arxiv_2507_04133/Errata.lean`); replacing `+ 7` by `+ 8` (or keeping
`deltaHat` with the exact bound `freshUpperRatio M + 1 / (4 * deltaHat M)`) repairs the bound.
-/

namespace Papers.arxiv_2507_04133

@[expose] public section

/-- The source paper's fresh-gradient parameter
`δ̂ = (1/2) * sqrt((M/2 + 1)^2 + 7) - M/4 + 1/2` (`Theorem:UB-fresh`). -/
noncomputable def deltaHat (M : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt ((M / 2 + 1) ^ 2 + 7) - M / 4 + 1 / 2

theorem deltaHat_def (M : ℝ) :
    deltaHat M = (1 / 2) * Real.sqrt ((M / 2 + 1) ^ 2 + 7) - M / 4 + 1 / 2 := rfl

/-- Repaired optimal fresh-gradient parameter
`δ* = (1/2) * sqrt((M/2 + 1)^2 + 8) - M/4 + 1/2`, which exactly equates the two branches of the
upper bound (`δ + 1 + M/2 = 2 + 2/δ + M/(2δ)`). -/
noncomputable def deltaStar (M : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt ((M / 2 + 1) ^ 2 + 8) - M / 4 + 1 / 2

/-- The source paper's stated fresh-gradient ratio `M/4 + 3/2 + (1/2) * sqrt((M/2 + 1)^2 + 7)`. -/
noncomputable def freshUpperRatio (M : ℝ) : ℝ :=
  M / 4 + 3 / 2 + (1 / 2) * Real.sqrt ((M / 2 + 1) ^ 2 + 7)

/-- Repaired fresh-gradient competitive-ratio upper bound
`M/4 + 3/2 + (1/2) * sqrt((M/2 + 1)^2 + 8)`. -/
noncomputable def freshUpperRatioRepaired (M : ℝ) : ℝ :=
  M / 4 + 3 / 2 + (1 / 2) * Real.sqrt ((M / 2 + 1) ^ 2 + 8)

end

public section

/-- Positivity of `deltaHat M` for all `M ≥ 0`. -/
theorem deltaHat_pos (M : ℝ) (hM : 0 ≤ M) : 0 < deltaHat M := by
  unfold deltaHat
  have hsq : (M / 2 + 1) ^ 2 < (M / 2 + 1) ^ 2 + 7 := by linarith
  have h1 : |M / 2 + 1| < Real.sqrt ((M / 2 + 1) ^ 2 + 7) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hpos : 0 < M / 2 + 1 := by linarith
  rw [abs_of_pos hpos] at h1
  linarith

/-- Positivity of `deltaStar M` for all `M ≥ 0`. -/
theorem deltaStar_pos (M : ℝ) (hM : 0 ≤ M) : 0 < deltaStar M := by
  unfold deltaStar
  have hsq : (M / 2 + 1) ^ 2 < (M / 2 + 1) ^ 2 + 8 := by linarith
  have h1 : |M / 2 + 1| < Real.sqrt ((M / 2 + 1) ^ 2 + 8) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hpos : 0 < M / 2 + 1 := by linarith
  rw [abs_of_pos hpos] at h1
  linarith

/-- Quadratic identity for `deltaHat M`:
`(deltaHat M)^2 + (M/2 - 1) * deltaHat M - (7/4 + M/2) = 0`. -/
theorem deltaHat_sq_eq (M : ℝ) :
    (deltaHat M) ^ 2 + (M / 2 - 1) * deltaHat M - (7 / 4 + M / 2) = 0 := by
  unfold deltaHat
  have hnonneg : 0 ≤ (M / 2 + 1) ^ 2 + 7 := by positivity
  have hs : Real.sqrt ((M / 2 + 1) ^ 2 + 7) ^ 2 = (M / 2 + 1) ^ 2 + 7 := Real.sq_sqrt hnonneg
  have hexp :
      (1 / 2 * Real.sqrt ((M / 2 + 1) ^ 2 + 7) - M / 4 + 1 / 2) ^ 2 +
          (M / 2 - 1) * (1 / 2 * Real.sqrt ((M / 2 + 1) ^ 2 + 7) - M / 4 + 1 / 2) -
          (7 / 4 + M / 2) =
        (Real.sqrt ((M / 2 + 1) ^ 2 + 7) ^ 2 - ((M / 2 + 1) ^ 2 + 7)) / 4 := by
    ring
  rw [hexp, hs]
  ring

/-- Quadratic identity for the repaired optimal parameter `deltaStar M`:
`(deltaStar M)^2 + (M/2 - 1) * deltaStar M - (2 + M/2) = 0`. -/
theorem deltaStar_sq_eq (M : ℝ) :
    (deltaStar M) ^ 2 + (M / 2 - 1) * deltaStar M - (2 + M / 2) = 0 := by
  unfold deltaStar
  have hnonneg : 0 ≤ (M / 2 + 1) ^ 2 + 8 := by positivity
  have hs : Real.sqrt ((M / 2 + 1) ^ 2 + 8) ^ 2 = (M / 2 + 1) ^ 2 + 8 := Real.sq_sqrt hnonneg
  have hexp :
      (1 / 2 * Real.sqrt ((M / 2 + 1) ^ 2 + 8) - M / 4 + 1 / 2) ^ 2 +
          (M / 2 - 1) * (1 / 2 * Real.sqrt ((M / 2 + 1) ^ 2 + 8) - M / 4 + 1 / 2) -
          (2 + M / 2) =
        (Real.sqrt ((M / 2 + 1) ^ 2 + 8) ^ 2 - ((M / 2 + 1) ^ 2 + 8)) / 4 := by
    ring
  rw [hexp, hs]
  ring

/-- Exact equality `deltaHat M + 1 + M / 2 = freshUpperRatio M`. -/
theorem deltaHat_add_eq (M : ℝ) :
    deltaHat M + 1 + M / 2 = freshUpperRatio M := by
  unfold deltaHat freshUpperRatio
  ring

/-- Exact equality `deltaStar M + 1 + M / 2 = freshUpperRatioRepaired M`. -/
theorem deltaStar_add_eq (M : ℝ) :
    deltaStar M + 1 + M / 2 = freshUpperRatioRepaired M := by
  unfold deltaStar freshUpperRatioRepaired
  ring

/-- Exact value of the second branch for `deltaHat M`:
`2 + 2 / deltaHat M + M / (2 * deltaHat M) = freshUpperRatio M + 1 / (4 * deltaHat M)`. -/
theorem fresh_second_branch_eq_add (M : ℝ) (hM : 0 ≤ M) :
    2 + 2 / deltaHat M + M / (2 * deltaHat M) =
      freshUpperRatio M + 1 / (4 * deltaHat M) := by
  have hpos := deltaHat_pos M hM
  have hne : deltaHat M ≠ 0 := hpos.ne'
  have hq := deltaHat_sq_eq M
  have h1 : 2 + 2 / deltaHat M + M / (2 * deltaHat M) =
      deltaHat M + 1 + M / 2 + 1 / (4 * deltaHat M) := by
    field_simp [hne]
    linarith
  rw [h1, deltaHat_add_eq]

/-- Exact equality of the second branch for `deltaStar M`:
`2 + 2 / deltaStar M + M / (2 * deltaStar M) = freshUpperRatioRepaired M`. -/
theorem fresh_second_branch_deltaStar_eq (M : ℝ) (hM : 0 ≤ M) :
    2 + 2 / deltaStar M + M / (2 * deltaStar M) = freshUpperRatioRepaired M := by
  have hpos := deltaStar_pos M hM
  have hne : deltaStar M ≠ 0 := hpos.ne'
  have hq := deltaStar_sq_eq M
  have h1 : 2 + 2 / deltaStar M + M / (2 * deltaStar M) = deltaStar M + 1 + M / 2 := by
    field_simp [hne]
    linarith
  rw [h1, deltaStar_add_eq]

private lemma aobd_step_sign_identity {fVal grad xPrev xNext δ : ℝ}
    (hnonneg : 0 ≤ fVal) (hδ : 0 < δ) (hg : grad ≠ 0)
    (hx : xNext = aobdStep fVal grad xPrev δ) :
    fVal + grad * (xNext - xPrev) = δ * |xNext - xPrev| := by
  have hline := aobdLine1_eq_line2_aobdStep fVal grad xPrev δ hδ (fun h ↦ (hg h).elim)
  rw [← hx, aobdLine1_def, aobdLine2_def] at hline
  have hsgn : Real.sign (-grad) * (xNext - xPrev) = |xNext - xPrev| := by
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · have hs1 : Real.sign (-grad) = 1 := Real.sign_of_pos (neg_pos.mpr hneg)
      have hstep_pos : 0 ≤ xNext - xPrev := by
        rw [hx, aobdStep_def, Real.sign_of_neg hneg]
        have hden : 0 < δ + |grad| := by positivity
        have hdiv : 0 ≤ fVal / (δ + |grad|) := div_nonneg hnonneg hden.le
        have hsub : xPrev - fVal * (-1) / (δ + |grad|) - xPrev = fVal / (δ + |grad|) := by ring
        rw [hsub]
        exact hdiv
      rw [hs1, one_mul, abs_of_nonneg hstep_pos]
    · have hs1 : Real.sign (-grad) = -1 := Real.sign_of_neg (neg_neg_of_pos hpos)
      have hstep_neg : xNext - xPrev ≤ 0 := by
        rw [hx, aobdStep_def, Real.sign_of_pos hpos]
        have hden : 0 < δ + |grad| := by positivity
        have hdiv : 0 ≤ fVal / (δ + |grad|) := div_nonneg hnonneg hden.le
        have hsub : xPrev - fVal * 1 / (δ + |grad|) - xPrev = -(fVal / (δ + |grad|)) := by ring
        rw [hsub]
        linarith
      rw [hs1, neg_one_mul, abs_of_nonpos hstep_neg]
  calc fVal + grad * (xNext - xPrev)
      = δ * Real.sign (-grad) * (xNext - xPrev) := hline
    _ = δ * (Real.sign (-grad) * (xNext - xPrev)) := by ring
    _ = δ * |xNext - xPrev| := by rw [hsgn]

/-- Lemma 2 (`lemma:lb-cost`): under A1 in the fresh gradient setting, any step
`x_t = aobdStep (f_t(x_{t-1})) (f'_t(x_{t-1})) x_{t-1} δ` satisfies `H_t ≥ δ * M_t`. -/
theorem fresh_hitting_ge_mul_switching {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x₀ δ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hA1 : SatisfiesA1 M f f' T) (hδ : 0 < δ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    let x := aobdFreshTrajectory f f' x₀ δ
    δ * switchingCost x t ≤ hittingCost f x t := by
  intro x
  have hfeas := aobdFreshTrajectory_feasible hx₀ hA1 hδ
  have hft := hA1 t ht
  rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hkPrev : x k ∈ Set.Icc (0 : ℝ) 1 := by
    cases k with
    | zero => exact hx₀
    | succ m => exact hfeas.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hxk1 : x (k + 1) ∈ Set.Icc (0 : ℝ) 1 := hfeas.2 (k + 1) ht
  have hconv := hft.tangent_le hkPrev hxk1
  have hxk_eq : x (k + 1) = aobdStep (f (k + 1) (x k)) (f' (k + 1) (x k)) (x k) δ := rfl
  rw [hittingCost_def, switchingCost_def]
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  by_cases hg : f' (k + 1) (x k) = 0
  · have hstep : x (k + 1) = x k := by rw [hxk_eq, hg, aobdStep_zero_grad]
    rw [hstep, sub_self, abs_zero, mul_zero]
    exact hft.nonneg (x k) hkPrev
  · have hline := aobd_step_sign_identity (hft.nonneg (x k) hkPrev) hδ hg hxk_eq
    linarith

/-- Lemma 3 (`lemma:ub-cost`): under A1 in the fresh gradient setting, any step satisfies
`H_t ≤ (δ + M / 2) * M_t`. -/
theorem fresh_hitting_le_mul_switching {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x₀ δ : ℝ} {T : ℕ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hA1 : SatisfiesA1 M f f' T) (hδ : 0 < δ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    let x := aobdFreshTrajectory f f' x₀ δ
    hittingCost f x t ≤ (δ + M / 2) * switchingCost x t := by
  intro x
  have hfeas := aobdFreshTrajectory_feasible hx₀ hA1 hδ
  have hft := hA1 t ht
  rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hkPrev : x k ∈ Set.Icc (0 : ℝ) 1 := by
    cases k with
    | zero => exact hx₀
    | succ m => exact hfeas.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hxk1 : x (k + 1) ∈ Set.Icc (0 : ℝ) 1 := hfeas.2 (k + 1) ht
  have hsmooth := hft.sub_tangent_le hkPrev hxk1
  have hxk_eq : x (k + 1) = aobdStep (f (k + 1) (x k)) (f' (k + 1) (x k)) (x k) δ := rfl
  rw [hittingCost_def, switchingCost_def]
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  have hdist_le1 : |x (k + 1) - x k| ≤ 1 := by
    have h1 := hkPrev.1; have h2 := hkPrev.2
    have h3 := hxk1.1; have h4 := hxk1.2
    rw [abs_le]
    constructor <;> linarith
  have hsq_le : (x (k + 1) - x k) ^ 2 ≤ |x (k + 1) - x k| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x (k + 1) - x k)]
  by_cases hg : f' (k + 1) (x k) = 0
  · have hstep : x (k + 1) = x k := by rw [hxk_eq, hg, aobdStep_zero_grad]
    have hlin0 : f (k + 1) (x k) = 0 := by
      obtain ⟨xStar, hxStar, hmin⟩ := hft.exists_min_zero
      have htng := hft.tangent_le hkPrev hxStar
      rw [hg, zero_mul, add_zero, hmin] at htng
      exact le_antisymm htng (hft.nonneg (x k) hkPrev)
    rw [hstep, sub_self, abs_zero, mul_zero, hlin0]
  · have hline := aobd_step_sign_identity (hft.nonneg (x k) hkPrev) hδ hg hxk_eq
    have hM := hft.smooth_nonneg
    nlinarith

/-- One-step amortized potential inequality (`eq:ub-fresh`, Appendix `proof:theorem-1`):
for any parameters `0 < a ≤ b` satisfying `a * M_t ≤ H_t ≤ b * M_t`, setting `γ = 1 + b` gives
`H_t + M_t + Δϕ_t ≤ max (1 + b) (1 + (2 + b) / a) * (H_t^{OPT} + M_t^{OPT})`
whenever `x_t` moves monotonically from `x_{t-1}` toward `x*_t`. -/
theorem amortized_step_bound_of_cost_ratio {M a b : ℝ} {f f' : ℕ → ℝ → ℝ}
    {x xOpt : ℕ → ℝ} {t : ℕ}
    (ha : 0 < a) (hab : a ≤ b)
    (hf : IsSmoothConvexCost M (f t) (f' t))
    (hxPrev : x (t - 1) ∈ Set.Icc (0 : ℝ) 1)
    (hxOpt : xOpt t ∈ Set.Icc (0 : ℝ) 1)
    (hLB : a * switchingCost x t ≤ hittingCost f x t)
    (hUB : hittingCost f x t ≤ b * switchingCost x t)
    (hbetween : ∃ xStar ∈ Set.Icc (0 : ℝ) 1, f t xStar = 0 ∧
      ((x (t - 1) ≤ x t ∧ x t ≤ xStar) ∨ (xStar ≤ x t ∧ x t ≤ x (t - 1)))) :
    hittingCost f x t + switchingCost x t + deltaPhi (1 + b) x xOpt t ≤
      max (1 + b) (1 + (2 + b) / a) * (hittingCost f xOpt t + switchingCost xOpt t) := by
  let γ := 1 + b
  have hγ : 0 ≤ γ := by linarith
  have hM_nonneg : 0 ≤ switchingCost x t := abs_nonneg _
  have hH_nonneg : 0 ≤ hittingCost f x t := le_trans (mul_nonneg ha.le hM_nonneg) hLB
  have hHopt_nonneg : 0 ≤ hittingCost f xOpt t := hf.nonneg (xOpt t) hxOpt
  have hMopt_nonneg : 0 ≤ switchingCost xOpt t := abs_nonneg _
  have hsum_opt : 0 ≤ hittingCost f xOpt t + switchingCost xOpt t :=
    add_nonneg hHopt_nonneg hMopt_nonneg
  rcases lt_or_ge (hittingCost f xOpt t) (hittingCost f x t) with hlt | hge
  · obtain ⟨xStar, hxStar, hmin, hbw⟩ := hbetween
    have hphi := deltaPhi_le_sub_of_lt hγ hf hxStar hmin hxPrev hxOpt hbw hlt
    have hstep1 : hittingCost f x t + switchingCost x t + deltaPhi γ x xOpt t ≤
        γ * (hittingCost f xOpt t + switchingCost xOpt t) := by
      have h1 : hittingCost f x t + switchingCost x t ≤ γ * switchingCost x t := by
        dsimp [γ]; linarith
      nlinarith
    have hle_max : γ ≤ max (1 + b) (1 + (2 + b) / a) := le_max_left _ _
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hle_max hsum_opt)
  · have hphi := deltaPhi_le_add hγ x xOpt t
    have hM_le : switchingCost x t ≤ hittingCost f x t / a := (le_div_iff₀ ha).mpr (by linarith)
    have hstep2 : hittingCost f x t + switchingCost x t + deltaPhi γ x xOpt t ≤
        (1 + (2 + b) / a) * hittingCost f xOpt t + γ * switchingCost xOpt t := by
      have hcoef : 0 ≤ 1 + (2 + b) / a := by
        have : 0 < 2 + b := by linarith
        positivity
      have hcombine : hittingCost f x t + (1 + γ) * switchingCost x t ≤
          (1 + (2 + b) / a) * hittingCost f x t := by
        have hmul := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ 1 + γ by linarith)
        have hdiv : (1 + γ) * (hittingCost f x t / a) = ((1 + γ) / a) * hittingCost f x t := by
          ring
        have heq : (1 + (1 + γ) / a) * hittingCost f x t =
            (1 + (2 + b) / a) * hittingCost f x t := by
          dsimp [γ]; ring
        linarith
      have hopt_mul : (1 + (2 + b) / a) * hittingCost f x t ≤
          (1 + (2 + b) / a) * hittingCost f xOpt t :=
        mul_le_mul_of_nonneg_left hge hcoef
      linarith
    have h1_le : 1 + (2 + b) / a ≤ max (1 + b) (1 + (2 + b) / a) := le_max_right _ _
    have h2_le : γ ≤ max (1 + b) (1 + (2 + b) / a) := le_max_left _ _
    calc hittingCost f x t + switchingCost x t + deltaPhi γ x xOpt t
        ≤ (1 + (2 + b) / a) * hittingCost f xOpt t + γ * switchingCost xOpt t := hstep2
      _ ≤ max (1 + b) (1 + (2 + b) / a) * hittingCost f xOpt t +
            max (1 + b) (1 + (2 + b) / a) * switchingCost xOpt t := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right h1_le hHopt_nonneg
          · exact mul_le_mul_of_nonneg_right h2_le hMopt_nonneg
      _ = max (1 + b) (1 + (2 + b) / a) * (hittingCost f xOpt t + switchingCost xOpt t) := by
          ring

private lemma fresh_ratio_branch_eq {M δ : ℝ} (hδ : δ ≠ 0) :
    1 + (2 + (δ + M / 2)) / δ = 2 + 2 / δ + M / (2 * δ) := by
  field_simp [hδ]
  ring

private lemma fresh_ratio_left_eq (M δ : ℝ) :
    1 + (δ + M / 2) = δ + 1 + M / 2 := by ring

/-- Parametric fresh-gradient competitive-ratio bound (`eq:ub-fresh`, Appendix `proof:theorem-1`):
for any `δ > 0`, `C_{A-OBD(δ)} ≤ max (δ + 1 + M/2) (2 + 2/δ + M/(2δ)) * C_{OPT}`. -/
theorem aobd_fresh_totalCost_le_of_pos {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x₀ δ : ℝ} {T : ℕ}
    (hM : 0 ≤ M) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hA1 : SatisfiesA1 M f f' T) (hδ : 0 < δ) :
    totalCost f (aobdFreshTrajectory f f' x₀ δ) T ≤
      max (δ + 1 + M / 2) (2 + 2 / δ + M / (2 * δ)) * optCost f x₀ T := by
  let x := aobdFreshTrajectory f f' x₀ δ
  have hfeas_x := aobdFreshTrajectory_feasible hx₀ hA1 hδ
  obtain ⟨xOpt, hxOpt, hopt_eq⟩ := exists_optTrajectory hx₀
    (fun t ht ↦ (hA1 t ht).nonneg) (fun t ht ↦ (hA1 t ht).continuousOn)
  rw [← hopt_eq]
  let b := δ + M / 2
  have hab : δ ≤ b := by dsimp [b]; linarith
  have h1_eq : 1 + b = δ + 1 + M / 2 := fresh_ratio_left_eq M δ
  have h2_eq : 1 + (2 + b) / δ = 2 + 2 / δ + M / (2 * δ) := fresh_ratio_branch_eq hδ.ne'
  have hsum_step : ∀ t ∈ Finset.Icc 1 T,
      hittingCost f x t + switchingCost x t + deltaPhi (1 + b) x xOpt t ≤
        max (1 + b) (1 + (2 + b) / δ) * (hittingCost f xOpt t + switchingCost xOpt t) := by
    intro t ht
    have hft := hA1 t ht
    have hLB := fresh_hitting_ge_mul_switching hx₀ hA1 hδ ht
    have hUB := fresh_hitting_le_mul_switching hx₀ hA1 hδ ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, _⟩
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hkPrev : x k ∈ Set.Icc (0 : ℝ) 1 := by
      cases k with
      | zero => exact hx₀
      | succ m => exact hfeas_x.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hbetween : ∃ xStar ∈ Set.Icc (0 : ℝ) 1, f t xStar = 0 ∧
        ((x (t - 1) ≤ x t ∧ x t ≤ xStar) ∨ (xStar ≤ x t ∧ x t ≤ x (t - 1))) := by
      obtain ⟨xStar, hxStar, hmin⟩ := hft.exists_min_zero
      refine ⟨xStar, hxStar, hmin, ?_⟩
      subst hk_eq
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
      have hsign : (f' (k + 1) (x k) = 0 ∧ f' (k + 1) (x k) = 0) ∨
          (f' (k + 1) (x k) < 0 ∧ f' (k + 1) (x k) < 0) ∨
          (0 < f' (k + 1) (x k) ∧ 0 < f' (k + 1) (x k)) := by
        rcases lt_trichotomy (f' (k + 1) (x k)) 0 with h | h | h
        · exact Or.inr (Or.inl ⟨h, h⟩)
        · exact Or.inl ⟨h, h⟩
        · exact Or.inr (Or.inr ⟨h, h⟩)
      have hscale : |f' (k + 1) (x k)| ≤ δ + |f' (k + 1) (x k)| := by linarith
      exact aobdStep_between_min hft hkPrev hxStar hmin hδ hsign hscale
    have hkPrev' : x (t - 1) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hk_eq]
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
      exact hkPrev
    exact amortized_step_bound_of_cost_ratio hδ hab hft hkPrev' (hxOpt.2 t ht) hLB hUB hbetween
  have hsum_le := Finset.sum_le_sum hsum_step
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hx0_eq : xOpt 0 = x 0 := hxOpt.1.trans hfeas_x.1.symm
  have hphi_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 T, deltaPhi (1 + b) x xOpt t :=
    sum_deltaPhi_nonneg (by dsimp [b]; linarith) hx0_eq T
  have htot_x : totalCost f x T = ∑ t ∈ Finset.Icc 1 T, (hittingCost f x t + switchingCost x t) :=
    rfl
  have htot_opt : totalCost f xOpt T =
      ∑ t ∈ Finset.Icc 1 T, (hittingCost f xOpt t + switchingCost xOpt t) := rfl
  rw [← htot_x, ← htot_opt, h1_eq, h2_eq] at hsum_le
  rw [h1_eq] at hphi_nonneg
  linarith

/-- Sharp upper bound for the source paper's `deltaHat M` (`Theorem:UB-fresh`):
`C_{A-OBD(δ̂)} ≤ (freshUpperRatio M + 1 / (4 * deltaHat M)) * C_{OPT}`. -/
theorem aobd_fresh_totalCost_le_deltaHat {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x₀ : ℝ} {T : ℕ}
    (hM : 0 ≤ M) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hA1 : SatisfiesA1 M f f' T) :
    totalCost f (aobdFreshTrajectory f f' x₀ (deltaHat M)) T ≤
      (freshUpperRatio M + 1 / (4 * deltaHat M)) * optCost f x₀ T := by
  have h := aobd_fresh_totalCost_le_of_pos hM hx₀ hA1 (deltaHat_pos M hM)
  rw [deltaHat_add_eq, fresh_second_branch_eq_add M hM] at h
  have hle : freshUpperRatio M ≤ freshUpperRatio M + 1 / (4 * deltaHat M) := by
    have hpos := deltaHat_pos M hM
    linarith [show (0 : ℝ) < 1 / (4 * deltaHat M) by positivity]
  rwa [max_eq_right hle] at h

/-- Repaired Theorem 1 (`Theorem:UB-fresh` with `+ 8` under the radical):
with `δ* = (1/2) * sqrt((M/2 + 1)^2 + 8) - M/4 + 1/2`,
`C_{A-OBD(δ*)} ≤ (M/4 + 3/2 + (1/2) * sqrt((M/2 + 1)^2 + 8)) * C_{OPT}` for all `M ≥ 0`. -/
theorem aobd_fresh_totalCost_le_deltaStar {M : ℝ} {f f' : ℕ → ℝ → ℝ} {x₀ : ℝ} {T : ℕ}
    (hM : 0 ≤ M) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hA1 : SatisfiesA1 M f f' T) :
    totalCost f (aobdFreshTrajectory f f' x₀ (deltaStar M)) T ≤
      freshUpperRatioRepaired M * optCost f x₀ T := by
  have h := aobd_fresh_totalCost_le_of_pos hM hx₀ hA1 (deltaStar_pos M hM)
  rwa [deltaStar_add_eq, fresh_second_branch_deltaStar_eq M hM, max_self] at h

end

end Papers.arxiv_2507_04133
