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
public import Papers.arxiv_2507_04133.StaleGradient
public import Papers.arxiv_2507_04133.NoisyGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Paper Errata (`arXiv:2507.04133`)

Constructs concrete, compiling counterexamples on `[0, 1]` satisfying all standing assumptions
(A1–A4) for the three statement discrepancies documented in `README.md#formalization-notes`:

1. `counterexample_ub_fresh_M_zero`: for `M = 0`, the paper's printed
   `δ̂(0) = (1/2)√8 + 1/2 = √2 + 1/2` (`Theorem:UB-fresh`, line 237, `+ 7` instead of `+ 8` under
   the radical) yields `C_{A-OBD(δ̂(0))} > 3 * C_{OPT} > (3 / 2 + √2) * C_{OPT}` on a two-step
   linear (`0`-smooth convex) instance.
2. `counterexample_ub_stale_radicand_neg` & `counterexample_ub_stale_printed`: in `Theorem:UB-stale`
   (line 284), the printed radicand `(M + 2L - 2)^2 - 8(M + 4L + 4)` is negative at
   `(M, L) = (1, 1)` (`-71 < 0`), and at `(M, L) = (20, 10)` (where the radicand `932 > 0` is
   positive) the printed parameter `δ̃` yields `x₂ > 1` outside `[0, 1]`.
3. `counterexample_ub_noisy_signed_delta` & `noisyHatAPaper_ne_repaired`: in `Theorem:UB-noisy`
   (lines 355–356), `â` has a `+` sign slip and `δ_t = G + L - ∇_t^{avl}` violates
   the competitive-ratio bound at `(M, L, G, α) = (0, 2, 10, 0)` over `T = 30` rounds
   (`C_{A-OBD(δ_t)} > 14 > 13`).
-/

namespace Papers.arxiv_2507_04133

public section

private lemma linear_isSmoothConvex_of_nonneg {M a b : ℝ} (hM : 0 ≤ M)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a * x + b)
    {xStar : ℝ} (hxStar : xStar ∈ Set.Icc (0 : ℝ) 1) (hmin : a * xStar + b = 0) :
    IsSmoothConvexCost M (fun x ↦ a * x + b) (fun _ ↦ a) := by
  refine ⟨hM, ?_, fun x _ ↦ ?_, fun _ _ _ _ ↦ by simp only [sub_self, abs_zero]; positivity,
    hnonneg, ⟨xStar, hxStar, hmin⟩⟩
  · have hlin : ConvexOn ℝ Set.univ (fun x : ℝ ↦ a * x + b) := by
      refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
      dsimp only [smul_eq_mul]
      have heq : a * (u * x + v * y) + b = u * (a * x + b) + v * (a * y + b) := by
        calc a * (u * x + v * y) + b
            = a * (u * x + v * y) + (u + v) * b := by rw [huv, one_mul]
          _ = u * (a * x + b) + v * (a * y + b) := by ring
      linarith
    exact hlin.subset (Set.subset_univ _) (convex_Icc 0 1)
  · have hd : HasDerivAt (fun x : ℝ ↦ a * x + b) (a * 1) x :=
      ((hasDerivAt_id x).const_mul a).add_const b
    convert hd.hasDerivWithinAt using 1
    ring

private lemma linear_satisfiesA2 {L a b : ℝ} (hL : 0 ≤ L) (ha : |a| ≤ L) (T : ℕ) :
    SatisfiesA2 L (fun _ x ↦ a * x + b) T := by
  refine ⟨hL, fun _ _ x _ y _ ↦ ?_⟩
  rw [show (a * x + b) - (a * y + b) = a * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- Erratum 1 counterexample (`Theorem:UB-fresh`, line 237): with `M = 0`, `L = 1000`, `T = 2`,
`x₀ = 0`, `f₁(x) = (1 - x) / 1000`, and `f₂(x) = 1000 * x`, all assumptions A1–A2 hold on `[0, 1]`,
yet `A-OBD(δ̂(0))` with the paper's printed `δ̂(0) = √2 + 1/2` incurs cost strictly greater
than `(3 / 2 + √2) * optCost`. -/
theorem counterexample_ub_fresh_M_zero :
    let f : ℕ → ℝ → ℝ := fun t x ↦ if t = 1 then (1 - x) / 1000 else 1000 * x
    let f' : ℕ → ℝ → ℝ := fun t _ ↦ if t = 1 then -(1 / 1000 : ℝ) else 1000
    SatisfiesA1 0 f f' 2 ∧
      SatisfiesA2 1000 f 2 ∧
      (3 / 2 + Real.sqrt 2) * optCost f 0 2 <
        totalCost f (aobdFreshTrajectory f f' 0 (deltaHat 0)) 2 := by
  dsimp only
  set f : ℕ → ℝ → ℝ := fun t x ↦ if t = 1 then (1 - x) / 1000 else 1000 * x
  set f' : ℕ → ℝ → ℝ := fun t _ ↦ if t = 1 then -(1 / 1000 : ℝ) else 1000
  have hf1 : IsSmoothConvexCost 0 (fun x ↦ -(1 / 1000 : ℝ) * x + 1 / 1000)
      (fun _ ↦ -(1 / 1000 : ℝ)) :=
    linear_isSmoothConvex_of_nonneg le_rfl (fun _ hx ↦ by linarith [hx.2])
      ⟨zero_le_one, le_rfl⟩ (by ring)
  have hf2 : IsSmoothConvexCost 0 (fun x ↦ (1000 : ℝ) * x + 0) (fun _ ↦ (1000 : ℝ)) :=
    linear_isSmoothConvex_of_nonneg le_rfl (fun _ hx ↦ by linarith [hx.1])
      ⟨le_rfl, zero_le_one⟩ (by ring)
  have hA1 : SatisfiesA1 0 f f' 2 := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    interval_cases t
    · convert hf1 using 1
      · ext x; simp [f]; ring
      · ext x; simp [f']
    · convert hf2 using 1
      · ext x; simp [f]
      · ext x; simp [f']
  have hA2 : SatisfiesA2 1000 f 2 := by
    refine ⟨by norm_num, fun t ht x _ y _ ↦ ?_⟩
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    interval_cases t
    · simp only [f, ↓reduceIte]
      rw [show (1 - x) / 1000 - (1 - y) / 1000 = -(1 / 1000 : ℝ) * (x - y) by ring, abs_mul]
      norm_num
      nlinarith [abs_nonneg (x - y)]
    · simp only [f, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [show 1000 * x - 1000 * y = (1000 : ℝ) * (x - y) by ring, abs_mul]
      norm_num
  have hopt_le : optCost f 0 2 ≤ 1 / 1000 := by
    refine le_trans (optCost_le_totalCost (y := fun _ ↦ 0) (fun t _ z hz ↦ by
      by_cases ht1 : t = 1 <;> simp [f, ht1] <;> linarith [hz.1, hz.2])
      ⟨rfl, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩) ?_
    rw [totalCost_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton]
    simp [f]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hsqrt_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hdelta_eq : deltaHat 0 = Real.sqrt 2 + 1 / 2 := by
    rw [deltaHat_def]
    have h8 : Real.sqrt ((0 / 2 + 1) ^ 2 + 7) = 2 * Real.sqrt 2 := by
      rw [show ((0 : ℝ) / 2 + 1) ^ 2 + 7 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h8]; ring
  set δ := deltaHat 0
  have hδ_pos : 0 < δ := by linarith
  set x := aobdFreshTrajectory f f' 0 δ
  have hx1_eq : x 1 = 1 / (1000 * δ + 1) := by
    simp only [x, aobdFreshTrajectory_succ, aobdFreshTrajectory_zero, f, f', ↓reduceIte,
      aobdStep_def, sub_zero, Real.sign_of_neg (by norm_num : -(1 / 1000 : ℝ) < 0),
      abs_of_neg (by norm_num : -(1 / 1000 : ℝ) < 0)]
    have hd : δ + 1 / 1000 ≠ 0 := by linarith
    field_simp [hd]; ring
  have hx1_pos : 0 < x 1 := by
    rw [hx1_eq]; positivity
  have hx1_gt : (1 / 1921 : ℝ) < x 1 := by
    rw [hx1_eq, one_div_lt_one_div (by norm_num) (by linarith)]
    linarith
  have hx2_eq : x 2 = x 1 * δ / (δ + 1000) := by
    have hx2_step : x 2 = aobdStep (f 2 (x 1)) (f' 2 (x 1)) (x 1) δ := rfl
    rw [hx2_step]
    simp only [f, f', show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      aobdStep_def, Real.sign_of_pos (by norm_num : (0 : ℝ) < 1000),
      abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    have hd : δ + 1000 ≠ 0 := by linarith
    field_simp [hd]; ring
  have hstep1_eq : f 1 (x 1) + |x 1 - x 0| = (1 + δ) * x 1 := by
    have hx0 : x 0 = 0 := aobdFreshTrajectory_zero f f' 0 δ
    rw [hx0, sub_zero, abs_of_pos hx1_pos]
    simp only [f, ↓reduceIte]
    rw [hx1_eq]
    have hd : 1000 * δ + 1 ≠ 0 := by linarith
    field_simp [hd]; ring
  have hstep2_eq : f 2 (x 2) + |x 2 - x 1| = (1000 * (δ + 1) / (δ + 1000)) * x 1 := by
    simp only [f, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [hx2_eq]
    have hdiff : x 1 * δ / (δ + 1000) - x 1 = -(1000 * x 1 / (δ + 1000)) := by
      have hd : δ + 1000 ≠ 0 := by linarith
      field_simp [hd]; ring
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
    ring
  have hstep1_gt : (291 / 192100 : ℝ) < f 1 (x 1) + |x 1 - x 0| := by
    rw [hstep1_eq]
    nlinarith
  have hstep2_gt : (2910 / (1002 * 1921) : ℝ) < f 2 (x 2) + |x 2 - x 1| := by
    rw [hstep2_eq]
    have hfac : (2910 / 1002 : ℝ) < 1000 * (δ + 1) / (δ + 1000) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    nlinarith
  have htot_gt : (3 / 1000 : ℝ) < totalCost f x 2 := by
    rw [totalCost_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.add_sub_cancel]
    linarith
  have hbound_le : (3 / 2 + Real.sqrt 2) * optCost f 0 2 ≤ 3 / 1000 := by
    have hpos_fac : 0 ≤ 3 / 2 + Real.sqrt 2 := by linarith
    nlinarith
  exact ⟨hA1, hA2, lt_of_le_of_lt hbound_le htot_gt⟩

/-- Erratum 2a (`Theorem:UB-stale`, line 284): at `(M, L) = (1, 1)`, the paper's printed radicand
`(M + 2L - 2)^2 - 8(M + 4L + 4)` equals `-71 < 0`. -/
theorem counterexample_ub_stale_radicand_neg :
    (1 + 2 * (1 : ℝ) - 2) ^ 2 - 8 * (1 + 4 * (1 : ℝ) + 4) = -71 := by
  norm_num

/-- Erratum 2b (`Theorem:UB-stale`, line 284): at `(M, L) = (20, 10)` (where the printed radicand
`932 > 0` is strictly positive), the printed parameter `δ̃(20, 10)` is strictly negative, so
on the two-step constant instance `f₁(x) = f₂(x) = 10(1 - x)` with `x₀ = 0`, `A-OBD(δ̃(20, 10))`
produces an infeasible action `x₂ > 1` outside `[0, 1]`. -/
theorem counterexample_ub_stale_printed :
    let f : ℕ → ℝ → ℝ := fun _ x ↦ 10 * (1 - x)
    let f' : ℕ → ℝ → ℝ := fun _ _ ↦ -10
    SatisfiesA1 20 f f' 2 ∧
      SatisfiesA2 10 f 2 ∧
      deltaTilde 20 10 < 0 ∧
      1 < aobdStaleTrajectory f f' 0 (deltaTilde 20 10) 2 := by
  dsimp only
  set f : ℕ → ℝ → ℝ := fun _ x ↦ 10 * (1 - x)
  set f' : ℕ → ℝ → ℝ := fun _ _ ↦ -10
  have hf_base : IsSmoothConvexCost 20 (fun x ↦ (-10 : ℝ) * x + 10) (fun _ ↦ (-10 : ℝ)) :=
    linear_isSmoothConvex_of_nonneg (by norm_num) (fun _ hx ↦ by linarith [hx.2])
      ⟨zero_le_one, le_rfl⟩ (by ring)
  have hA1 : SatisfiesA1 20 f f' 2 := by
    intro _ _
    convert hf_base using 1
    ext x; simp [f]; ring
  have hA2 : SatisfiesA2 10 f 2 := by
    convert linear_satisfiesA2 (L := 10) (a := -10) (b := 10) (by norm_num) (by norm_num) 2 using 2
    ext x; simp [f]; ring
  have hrad_eq : (20 + 2 * (10 : ℝ) - 2) ^ 2 - 8 * (20 + 4 * (10 : ℝ) + 4) = 932 := by norm_num
  have hsqrt_gt : (30 : ℝ) < Real.sqrt 932 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 932 < 31 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set δ := deltaTilde 20 10
  have hδ_def : δ =
      Real.sqrt ((20 + 2 * (10 : ℝ) - 2) ^ 2 - 8 * (20 + 4 * (10 : ℝ) + 4)) / 4 -
        (20 + 2 * (10 : ℝ) - 2) / 4 := deltaTilde_def 20 10
  have hδ_lt : δ < -(7 / 4 : ℝ) := by
    rw [hδ_def, hrad_eq]
    linarith
  have hδ_gt : -2 < δ := by
    rw [hδ_def, hrad_eq]
    linarith
  set x := aobdStaleTrajectory f f' 0 δ
  have hx2 : x 2 = 10 / (δ + 10) := by
    simp only [x, aobdStaleTrajectory_succ_eq_fresh, aobdFreshTrajectory_succ,
      aobdFreshTrajectory_zero, f, f', aobdStep_def, sub_zero,
      Real.sign_of_neg (by norm_num : (-10 : ℝ) < 0),
      abs_of_neg (by norm_num : (-10 : ℝ) < 0)]
    have hd : δ + 10 ≠ 0 := by linarith
    field_simp [hd]; ring
  have hx2_gt : 1 < x 2 := by
    rw [hx2, one_lt_div (by linarith)]
    linarith
  exact ⟨hA1, hA2, by linarith, hx2_gt⟩

/-- Erratum 3a (`Theorem:UB-noisy`, line 355): the printed `noisyHatAPaper` differs from the
derived `noisyHatARepaired` (`eq:new-ab`, line 924) due to the `+` vs `-` sign slip. -/
theorem noisyHatAPaper_ne_repaired :
    noisyHatAPaper 1 2 (1 / 2) ≠ noisyHatARepaired 1 2 (1 / 2) := by
  rw [noisyHatAPaper_def, noisyHatARepaired_def]
  norm_num

/-- Erratum 3b (`Theorem:UB-noisy`, line 356): using the paper's signed parameter
`δ_t = G + L - ∇_t^{avl}` (`noisyDeltaPaper`) instead of `G + L - |∇_t^{avl}|` violates
`Theorem:UB-noisy` on `f_t(x) = 2(1 - x)` with `(M, L, G, α) = (0, 2, 10, 0)`, `x₀ = 0`,
`T = 30`. -/
theorem counterexample_ub_noisy_signed_delta :
    let f : ℕ → ℝ → ℝ := fun _ x ↦ 2 * (1 - x)
    let f' : ℕ → ℝ → ℝ := fun _ _ ↦ -2
    let x := aobdNoisyAdaptiveTrajectory f f' 0 (noisyDeltaPaper 10 2)
    SatisfiesA1 0 f f' 30 ∧
      SatisfiesA2 2 f 30 ∧
      IsNoisyGradientOracle 0 f' f' 30 ∧
      SatisfiesA3 10 (fun t ↦ f' t (x (t - 1))) 30 ∧
      SatisfiesA4 0 f' x 30 ∧
      noisyCompetitiveBound (noisyHatAPaper 10 2 0) (noisyHatB 0 10 2 0) * optCost f 0 30 <
        totalCost f x 30 := by
  dsimp only
  set f : ℕ → ℝ → ℝ := fun _ x ↦ 2 * (1 - x)
  set f' : ℕ → ℝ → ℝ := fun _ _ ↦ -2
  set x := aobdNoisyAdaptiveTrajectory f f' 0 (noisyDeltaPaper 10 2)
  have hf_base : IsSmoothConvexCost 0 (fun x ↦ (-2 : ℝ) * x + 2) (fun _ ↦ (-2 : ℝ)) :=
    linear_isSmoothConvex_of_nonneg le_rfl (fun _ hx ↦ by linarith [hx.2])
      ⟨zero_le_one, le_rfl⟩ (by ring)
  have hA1 : SatisfiesA1 0 f f' 30 := by
    intro _ _
    convert hf_base using 1
    ext z; simp [f]; ring
  have hA2 : SatisfiesA2 2 f 30 := by
    convert linear_satisfiesA2 (L := 2) (a := -2) (b := 2) (by norm_num) (by norm_num) 30 using 2
    ext z; simp [f]; ring
  have hnoise : IsNoisyGradientOracle 0 f' f' 30 := ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩
  have hA3 : SatisfiesA3 10 (fun t ↦ f' t (x (t - 1))) 30 :=
    ⟨by norm_num, fun _ _ ↦ by simp only [f']; norm_num⟩
  have hA4 : SatisfiesA4 0 f' x 30 := ⟨le_rfl, fun _ _ ↦ by simp [f']⟩
  have hopt_le : optCost f 0 30 ≤ 1 := by
    let y : ℕ → ℝ := fun t ↦ if t = 0 then 0 else 1
    refine le_trans (optCost_le_totalCost (y := y)
      (fun _ _ z hz ↦ by simp only [f]; linarith [hz.2])
      ⟨rfl, fun t ht ↦ by
        have ht0 : t ≠ 0 := by rcases Finset.mem_Icc.mp ht with ⟨h1, _⟩; omega
        simp [y, ht0]⟩) ?_
    rw [totalCost_def]
    have hsplit : Finset.Icc 1 30 = insert 1 (Finset.Icc 2 30) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ t ∈ Finset.Icc 2 30, (f t (y t) + |y t - y (t - 1)|) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      have hyt : y t = 1 := by simp [y, show t ≠ 0 by omega]
      have hyt1 : y (t - 1) = 1 := by simp [y, show t - 1 ≠ 0 by omega]
      simp [f, hyt, hyt1]
    simp [f, y, hrest]
  have hx_closed : ∀ k : ℕ, x k = 1 - (7 / 8 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [x]
    | succ k ih =>
      simp only [x, aobdNoisyAdaptiveTrajectory_succ, ih, f, f', noisyDeltaPaper_def, aobdStep_def,
        Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0),
        abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
      ring
  have htot_gt : (14 : ℝ) < totalCost f x 30 := by
    have hstep_sum : ∀ n : ℕ,
        ∑ t ∈ Finset.Icc 1 n, (f t (x t) + |x t - x (t - 1)|) =
          15 * (1 - (7 / 8 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
        simp only [f, hx_closed]
        have habs : |(1 - (7 / 8 : ℝ) ^ (n + 1)) - (1 - (7 / 8 : ℝ) ^ n)| =
            (1 / 8 : ℝ) * (7 / 8 : ℝ) ^ n := by
          have hpos : 0 < (1 / 8 : ℝ) * (7 / 8 : ℝ) ^ n := by positivity
          rw [show (1 - (7 / 8 : ℝ) ^ (n + 1)) - (1 - (7 / 8 : ℝ) ^ n) =
              (1 / 8 : ℝ) * (7 / 8 : ℝ) ^ n by rw [pow_succ]; ring, abs_of_pos hpos]
        rw [habs, pow_succ]
        ring
    rw [totalCost_def, hstep_sum]
    norm_num
  have hbound_val : noisyCompetitiveBound (noisyHatAPaper 10 2 0) (noisyHatB 0 10 2 0) = 13 := by
    rw [noisyCompetitiveBound_def, noisyHatAPaper_def, noisyHatB_def]
    norm_num
  have hbound_le : noisyCompetitiveBound (noisyHatAPaper 10 2 0) (noisyHatB 0 10 2 0) *
      optCost f 0 30 ≤ 13 := by
    rw [hbound_val]
    linarith
  exact ⟨hA1, hA2, hnoise, hA3, hA4,
    lt_trans (lt_of_le_of_lt hbound_le (by norm_num : (13 : ℝ) < 14)) htot_gt⟩

end

end Papers.arxiv_2507_04133
