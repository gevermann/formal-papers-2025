module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova, Julien
   Ugon, "KKT-based optimality conditions for neural network approximation", arXiv:2506.17305,
   https://arxiv.org/abs/2506.17305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17305.ManhattanOptimality
public import Papers.arxiv_2506_17305.UniformOptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Formalization Notes

Compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
illustrating the boundary and precision remarks documented in
`Papers/arxiv_2506_17305/README.md` (`## Formalization Notes`) for Vinesha Peiris, Nadezda
Sukhorukova, and Julien Ugon, *KKT-based optimality conditions for neural network approximation*
(`arXiv:2506.17305v1`):

1. **Zero optimal uniform error (`z = 0`)**: when exact interpolation achieves `uniformLoss = 0`,
   `uniformPosSet r z = uniformNegSet r z`, while filtering by strictly positive/negative
   residuals yields empty convex hulls with empty intersection.
2. **Non-constant `σ'` in no-hidden-layer uniform approximation (`ArxivCOT.tex` line 282 &
   `\label{eq:KKTco1}`)**: with `σ(t) = t^2 + 3t` and smooth target `f(x) = -x_0^2 + 3x_0 + 1`,
   `p = (1, 0)` is a global minimizer (`z = 1`) and a KKT point of `uniformNoHiddenNLP`, yet
   `co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} = ∅`.
3. **One-hidden-layer (`n = 1`) uniform approximation**: with `σ = exp` and smooth target
   `f(x) = exp(x_0) + cos(π x_0)`, `p = ((1, 0), 1)` is a global minimizer (`z = 1`) and a KKT
   point of `uniformSingleHiddenNLP`, yet `co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} = ∅`.
4. **One-hidden-layer (`n = 2 > 1`) uniform approximation**: with `σ = exp` and smooth target
   `f(x) = exp(x_0) + exp(-x_0) - cos(π x_0)` on `{-2, -1, 0, 1, 2}`,
   `p = (((1, -1), (0, 0)), (1, 1))` is a global minimizer (`z = 1`) and a KKT point of
   `uniformSingleHiddenNLP`, yet `co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} = ∅`.
5. **Decoupled block-product set vs. coupled zonotope in Manhattan approximation
   (`ArxivCOT.tex` lines 649–675)**: for `d = 1, n = 2`, `singleHiddenBlockSet` strictly contains
   `∑_{i ∈ ℂ} co{g_i, -g_i}`.

## Main declarations

- `Papers.arxiv_2506_17305.counterexample_uniform_zero_error_empty_hulls`
- `Papers.arxiv_2506_17305.counterexample_uniform_nonconstant_deriv_unequal_weights`
- `Papers.arxiv_2506_17305.counterexample_uniform_singleHidden_n1_unequal_weights`
- `Papers.arxiv_2506_17305.counterexample_uniform_singleHidden_n2_unequal_weights`
- `Papers.arxiv_2506_17305.counterexample_manhattan_blockSet_strict_superset`
-/

public section

open Filter Set Topology BigOperators
open scoped Pointwise
open NeuralNetwork Optimization

namespace Papers.arxiv_2506_17305

/-! ### Helper: Exponential Polynomials Vanishing at `k` Points -/

/-- An exponential sum `∑ m : Fin k, c m * exp (α m * t)` that vanishes at `k` strictly increasing
points must vanish identically on `ℝ`. -/
private lemma expSum_eq_zero_of_zeros :
    ∀ {k : ℕ} (c α x : Fin k → ℝ),
      StrictMono x →
      (∀ i : Fin k, ∑ m : Fin k, c m * Real.exp (α m * x i) = 0) →
      ∀ t : ℝ, ∑ m : Fin k, c m * Real.exp (α m * t) = 0
  | 0, _, _, _, _, _ => by simp
  | k + 1, c, α, x, hx, hzero => by
    let G : ℝ → ℝ := fun t ↦ c 0 + ∑ m : Fin k, c m.succ * Real.exp ((α m.succ - α 0) * t)
    have hG_eq : ∀ t : ℝ,
        G t = Real.exp (-α 0 * t) * ∑ m : Fin (k + 1), c m * Real.exp (α m * t) := by
      intro t
      dsimp only [G]
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      have h0 : Real.exp (-α 0 * t) * (c 0 * Real.exp (α 0 * t)) = c 0 := by
        rw [mul_left_comm, ← Real.exp_add, show -α 0 * t + α 0 * t = 0 by ring, Real.exp_zero,
          mul_one]
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show (α m.succ - α 0) * t = -α 0 * t + α m.succ * t by ring, Real.exp_add]; ring
    have hG_deriv : ∀ t : ℝ,
        HasDerivAt G
          (∑ m : Fin k, (c m.succ * (α m.succ - α 0)) * Real.exp ((α m.succ - α 0) * t)) t := by
      intro t
      have hsum : HasDerivAt
          (fun u ↦ ∑ m : Fin k, c m.succ * Real.exp ((α m.succ - α 0) * u))
          (∑ m : Fin k, (c m.succ * (α m.succ - α 0)) * Real.exp ((α m.succ - α 0) * t)) t := by
        refine HasDerivAt.fun_sum fun m _ ↦ ?_
        have hlin : HasDerivAt (fun u : ℝ ↦ (α m.succ - α 0) * u) (α m.succ - α 0) t := by
          simpa using (hasDerivAt_id t).const_mul (α m.succ - α 0)
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          ((Real.hasDerivAt_exp _).comp t hlin).const_mul (c m.succ)
      simpa [G] using hsum.const_add (c 0)
    have hG_zero : ∀ i : Fin (k + 1), G (x i) = 0 := fun i ↦ by rw [hG_eq, hzero i, mul_zero]
    have hG_cont : Continuous G :=
      continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
    have hrolle : ∀ i : Fin k, ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv G y = 0 := fun i ↦
      exists_deriv_eq_zero (hx Fin.castSucc_lt_succ) hG_cont.continuousOn (by rw [hG_zero, hG_zero])
    choose y hy_mem hy_deriv using hrolle
    have hy_mono : StrictMono y := fun i j hij ↦
      lt_trans (hy_mem i).2
        ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
    have hIH := expSum_eq_zero_of_zeros
      (fun m : Fin k ↦ c m.succ * (α m.succ - α 0)) (fun m : Fin k ↦ α m.succ - α 0) y hy_mono
      (fun i ↦ by rw [← (hG_deriv (y i)).deriv]; exact hy_deriv i)
    have hG_const : ∀ t : ℝ, G t = 0 := fun t ↦ by
      rw [is_const_of_deriv_eq_zero (fun u ↦ (hG_deriv u).differentiableAt)
        (fun u ↦ by rw [(hG_deriv u).deriv]; exact hIH u) t (x 0), hG_zero 0]
    intro t
    exact (mul_eq_zero.mp ((hG_eq t).symm.trans (hG_const t))).resolve_left
      (ne_of_gt (Real.exp_pos _))

/-! ### 1. Zero Optimal Uniform Error (`z = 0`) -/

/-- Counterexample 1 (`z = 0` boundary case in `\label{eq:KKTco1}`): when exact interpolation
achieves `uniformLoss = 0`, `uniformPosSet r z = uniformNegSet r z = Finset.univ` (so `ℙ` and `ℕ`
fail to be disjoint), while restricting to strictly positive/negative residuals gives empty sets
and empty convex hulls. -/
theorem counterexample_uniform_zero_error_empty_hulls :
    let T : Fin 2 → (Fin 1 → ℝ) := fun i _ ↦ (i.val : ℝ)
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    let p : Param0 1 := (fun _ ↦ 1, 0)
    let z := uniformLoss (fun i ↦ evalNoHidden id p (T i)) (fun i ↦ f (T i))
    let r := residualVec (fun i ↦ evalNoHidden id p (T i)) (fun i ↦ f (T i))
    z = 0 ∧
    uniformPosSet r z = uniformNegSet r z ∧
    ¬ ((convexHull ℝ ((featureGradNoHidden (fun _ ↦ 1) p ∘ T) ''
        ((uniformPosSet r z).filter (fun i ↦ 0 < r i) : Set (Fin 2)))) ∩
      (convexHull ℝ ((featureGradNoHidden (fun _ ↦ 1) p ∘ T) ''
        ((uniformNegSet r z).filter (fun i ↦ r i < 0) : Set (Fin 2))))).Nonempty := by
  intro T f p z r
  have hr : ∀ i : Fin 2, r i = 0 := by
    intro i; fin_cases i <;> simp [r, T, f, p]
  have hz : z = 0 := by
    apply le_antisymm
    · rw [uniformLoss_le_iff]
      intro i
      have hri : |evalNoHidden id p (T i) - f (T i)| = 0 := by
        simpa [r] using congr_arg abs (hr i)
      exact le_of_eq hri
    · exact uniformLoss_nonneg _ _
  have hPN : uniformPosSet r z = uniformNegSet r z := by
    ext i
    simp [hz]
  have hP0 : (uniformPosSet r z).filter (fun i ↦ 0 < r i) = ∅ := by
    ext i
    simp [hr i]
  refine ⟨hz, hPN, ?_⟩
  simp [hP0]

/-! ### 2. Non-Constant `σ'` in No-Hidden-Layer Uniform Approximation -/

/-- Counterexample 2 (non-constant `σ'` in `ArxivCOT.tex` line 282 & `\label{eq:KKTco1}`): for
`σ(t) = t^2 + 3t` on `T_0 = -1, T_1 = 1, T_2 = 0` with smooth target `f(x) = -x_0^2 + 3x_0 + 1`
at `p = (1, 0)`, `p` is a global (hence local) minimizer with uniform loss `1`, KKT holds for
`uniformNoHiddenNLP σ T f` at `(p, 1)` with multipliers `λ_0 = 15/28, λ_1 = 3/28` on `ℙ = {0, 1}`
(summing to `9/14 ≠ 1/2`) and `λ_2 = 5/14 ≠ 1/2` on `ℕ = {2}`, while
`co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} = ∅`. -/
theorem counterexample_uniform_nonconstant_deriv_unequal_weights :
    let σ : ℝ → ℝ := fun t ↦ t ^ 2 + 3 * t
    let σ' : ℝ → ℝ := fun t ↦ 2 * t + 3
    let T : Fin 3 → (Fin 1 → ℝ)
      | ⟨0, _⟩ => fun _ ↦ -1
      | ⟨1, _⟩ => fun _ ↦ 1
      | ⟨2, _⟩ => fun _ ↦ 0
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ -(x 0) ^ 2 + 3 * x 0 + 1
    let p : Param0 1 := (fun _ ↦ 1, 0)
    IsLocalMin (fun q ↦ uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))) p ∧
    (∃ (μ : Empty → ℝ) (lam : Fin 3 ⊕ Fin 3 → ℝ),
      (uniformNoHiddenNLP σ T f).IsKKTPoint (p, 1) μ lam) ∧
    let r := residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))
    ¬ ((convexHull ℝ ((featureGradNoHidden σ' p ∘ T) ''
        (uniformPosSet r 1 : Set (Fin 3)))) ∩
      (convexHull ℝ ((featureGradNoHidden σ' p ∘ T) ''
        (uniformNegSet r 1 : Set (Fin 3))))).Nonempty := by
  intro σ σ' T f p
  have hderiv : ∀ i : Fin 3,
      HasDerivAt σ (σ' (affineNoHidden p (T i))) (affineNoHidden p (T i)) := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * affineNoHidden p (T i))
        (affineNoHidden p (T i)) := by simpa using hasDerivAt_pow 2 (affineNoHidden p (T i))
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 (affineNoHidden p (T i)) := by
      simpa using (hasDerivAt_id (affineNoHidden p (T i))).const_mul 3
    simpa [σ, σ'] using h1.fun_add h2
  have hval : uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)) = 1 := by
    apply le_antisymm
    · rw [uniformLoss_le_iff]
      intro i
      fin_cases i <;> norm_num [T, f, p, σ]
    · simpa [T, f, p, σ] using
        abs_sub_le_uniformLoss (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i)) 0
  have hmin :
      IsLocalMin (fun q ↦ uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i))) p := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    dsimp only
    rw [hval]
    by_contra! hlt
    have hm0 : |evalNoHidden σ q (T 0) - f (T 0)| < 1 :=
      (abs_sub_le_uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i)) 0).trans_lt hlt
    have hm1 : |evalNoHidden σ q (T 1) - f (T 1)| < 1 :=
      (abs_sub_le_uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i)) 1).trans_lt hlt
    have hm2 : |evalNoHidden σ q (T 2) - f (T 2)| < 1 :=
      (abs_sub_le_uniformLoss (fun i ↦ evalNoHidden σ q (T i)) (fun i ↦ f (T i)) 2).trans_lt hlt
    simp only [Fin.isValue, T, f, evalNoHidden_apply, affineNoHidden_apply, Fin.sum_univ_one,
      σ] at hm0 hm1 hm2
    set w₁ : ℝ := q.1 0
    set w₀ : ℝ := q.2
    obtain ⟨_, h0u⟩ := abs_lt.mp hm0
    obtain ⟨_, h1u⟩ := abs_lt.mp hm1
    obtain ⟨h2l, _⟩ := abs_lt.mp hm2
    have hprod0 : (w₁ * (-1) + w₀ + 1) * (w₁ * (-1) + w₀ + 2) < 0 := by linarith
    have hprod1 : (w₁ * 1 + w₀ + 4) * (w₁ * 1 + w₀ - 1) < 0 := by linarith
    have hprod2 : 0 < w₀ * (w₀ + 3) := by linarith
    have h0_upper : w₁ * (-1) + w₀ < -1 := by nlinarith
    have h0_lower : -2 < w₁ * (-1) + w₀ := by nlinarith
    have h1_upper : w₁ * 1 + w₀ < 1 := by nlinarith
    have h1_lower : -4 < w₁ * 1 + w₀ := by nlinarith
    rcases lt_or_ge 0 w₀ with hw₀_pos | hw₀_le
    · linarith
    · have hw₀_lt : w₀ < -3 := by nlinarith
      linarith
  have hP : uniformPosSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) 1 =
      {0, 1} := by
    ext i
    fin_cases i <;> norm_num [T, f, p, σ]
  have hN : uniformNegSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) 1 =
      {2} := by
    ext i
    fin_cases i <;> norm_num [T, f, p, σ]
  refine ⟨hmin, ?_, ?_⟩
  · rw [uniformNoHidden_isKKTPoint_iff T f hderiv]
    let lamP : Fin 3 → ℝ
      | ⟨0, _⟩ => 15 / 28
      | ⟨1, _⟩ => 3 / 28
      | ⟨2, _⟩ => 0
    let lamN : Fin 3 → ℝ
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 5 / 14
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [T, f, p, σ],
      lamP, lamN,
      fun i _ ↦ by fin_cases i <;> norm_num [lamP],
      fun i _ ↦ by fin_cases i <;> norm_num [lamN], ?_, ?_⟩
    · rw [hP, hN]
      norm_num [lamP, lamN]
    · rw [hP, hN]
      ext k
      · fin_cases k
        norm_num [lamP, lamN, σ', T, p]
      · norm_num [lamP, lamN, σ', T, p]
  · intro r
    change ¬ ((convexHull ℝ ((featureGradNoHidden σ' p ∘ T) ''
        (uniformPosSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) 1 :
          Set (Fin 3)))) ∩
      (convexHull ℝ ((featureGradNoHidden σ' p ∘ T) ''
        (uniformNegSet (residualVec (fun i ↦ evalNoHidden σ p (T i)) (fun i ↦ f (T i))) 1 :
          Set (Fin 3))))).Nonempty
    rw [hP, hN]
    rintro ⟨u, huP, huN⟩
    rw [mem_convexHull_finset_image_iff] at huP huN
    obtain ⟨wP, _, hwP1, rfl⟩ := huP
    obtain ⟨wN, _, hwN1, heq⟩ := huN
    simp only [Finset.mem_singleton, zero_ne_one, Finset.sum_insert, not_false_eq_true,
      Finset.sum_singleton] at hwP1 hwN1 heq
    have h1 := congr_fun (congr_arg Prod.fst heq) 0
    have h2 := congr_arg Prod.snd heq
    simp [σ', T, p] at h1 h2
    linarith

/-! ### 3. One-Hidden-Layer (`n = 1`) Uniform Approximation with Exponential Activation -/

/-- Counterexample 3 (one-hidden-layer uniform approximation with `n = 1` unit and exponential
activation in `\label{eq:necessary_uniform_single_geom}`): for `σ(t) = exp(t)` on
`T_0 = 0, T_1 = 1, T_2 = 2` with smooth target `f(x) = exp(x_0) + cos(π x_0)` at
`p = ((1, 0), 1)`, `p` is a global (hence local) minimizer with uniform loss `1`, KKT holds for
`uniformSingleHiddenNLP σ T f` at `(p, 1)` with multipliers `λ_1 = 2e / (e + 1)^2` on `ℙ = {1}`
and `λ_0 = e^2 / (e + 1)^2, λ_2 = 1 / (e + 1)^2` on `ℕ = {0, 2}`, while
`co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} = ∅`. -/
theorem counterexample_uniform_singleHidden_n1_unequal_weights :
    let σ : ℝ → ℝ := Real.exp
    let σ' : ℝ → ℝ := Real.exp
    let T : Fin 3 → (Fin 1 → ℝ)
      | ⟨0, _⟩ => fun _ ↦ 0
      | ⟨1, _⟩ => fun _ ↦ 1
      | ⟨2, _⟩ => fun _ ↦ 2
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.exp (x 0) + Real.cos (Real.pi * x 0)
    let p : Param1 1 1 := (((fun _ _ ↦ 1), fun _ ↦ 0), fun _ ↦ 1)
    IsLocalMin (fun q ↦ uniformLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))) p ∧
    (∃ (μ : Empty → ℝ) (lam : Fin 3 ⊕ Fin 3 → ℝ),
      (uniformSingleHiddenNLP σ T f).IsKKTPoint (p, 1) μ lam) ∧
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    ¬ ((convexHull ℝ ((featureGradSingleHidden σ σ' p ∘ T) ''
        (uniformPosSet r 1 : Set (Fin 3)))) ∩
      (convexHull ℝ ((featureGradSingleHidden σ σ' p ∘ T) ''
        (uniformNegSet r 1 : Set (Fin 3))))).Nonempty := by
  intro σ σ' T f p
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt2 : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hf0 : f (T 0) = 2 := by simp [f, T]; norm_num
  have hf1 : f (T 1) = Real.exp 1 - 1 := by simp [f, T, Real.cos_pi]; ring
  have hf2 : f (T 2) = Real.exp 2 + 1 := by
    simp only [Fin.isValue, f, T]
    rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi]
  have hres : ∀ i : Fin 3,
      evalSingleHidden σ p (T i) - f (T i) = if i.val = 1 then 1 else -1 := by
    intro i
    fin_cases i
    · change evalSingleHidden σ p (T 0) - f (T 0) = -1
      rw [hf0]; simp [T, p, σ]; norm_num
    · change evalSingleHidden σ p (T 1) - f (T 1) = 1
      rw [hf1]; simp [T, p, σ]
    · change evalSingleHidden σ p (T 2) - f (T 2) = -1
      rw [hf2]; simp [T, p, σ]
  have hderiv : ∀ (i : Fin 3) (j : Fin 1),
      HasDerivAt σ (σ' (affineHiddenUnit p j (T i))) (affineHiddenUnit p j (T i)) :=
    fun _ _ ↦ Real.hasDerivAt_exp _
  have hval : uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)) = 1 := by
    apply le_antisymm
    · rw [uniformLoss_le_iff]
      intro i; rw [hres i]; fin_cases i <;> norm_num
    · have h0 := abs_sub_le_uniformLoss (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i)) 0
      have h0_lhs : |evalSingleHidden σ p (T 0) - f (T 0)| = 1 := by rw [hres 0]; norm_num
      linarith
  have hmin :
      IsLocalMin (fun q ↦ uniformLoss (fun i ↦ evalSingleHidden σ q (T i))
        (fun i ↦ f (T i))) p := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    dsimp only
    rw [hval]
    by_contra! hlt
    have hm0 : |evalSingleHidden σ q (T 0) - f (T 0)| < 1 :=
      (abs_sub_le_uniformLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i)) 0).trans_lt hlt
    have hm1 : |evalSingleHidden σ q (T 1) - f (T 1)| < 1 :=
      (abs_sub_le_uniformLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i)) 1).trans_lt hlt
    have hm2 : |evalSingleHidden σ q (T 2) - f (T 2)| < 1 :=
      (abs_sub_le_uniformLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i)) 2).trans_lt hlt
    set w₁ : ℝ := q.1.1 0 0
    set b₁ : ℝ := q.1.2 0
    set a₁ : ℝ := q.2 0
    set u₀ : ℝ := a₁ * Real.exp b₁
    set u₁ : ℝ := a₁ * Real.exp (w₁ + b₁)
    set u₂ : ℝ := a₁ * Real.exp (2 * w₁ + b₁)
    have hev0 : evalSingleHidden σ q (T 0) = u₀ := by
      simp [evalSingleHidden_apply, affineHiddenUnit_apply, T, σ, b₁, a₁, u₀]
    have hev1 : evalSingleHidden σ q (T 1) = u₁ := by
      simp [evalSingleHidden_apply, affineHiddenUnit_apply, T, σ, w₁, b₁, a₁, u₁]
    have hev2 : evalSingleHidden σ q (T 2) = u₂ := by
      simp only [Fin.isValue, evalSingleHidden_apply, affineHiddenUnit_apply, Fin.sum_univ_one,
        T, σ, w₁, b₁, a₁, u₂]
      ring_nf
    rw [hev0, hf0] at hm0
    rw [hev1, hf1] at hm1
    rw [hev2, hf2] at hm2
    obtain ⟨hu0_gt, _⟩ := abs_lt.mp hm0
    obtain ⟨hu1_gt, hu1_lt⟩ := abs_lt.mp hm1
    obtain ⟨hu2_gt, _⟩ := abs_lt.mp hm2
    have hu1_pos : 0 < u₁ := by linarith
    have hrel : u₀ * u₂ = u₁ ^ 2 := by
      dsimp only [u₀, u₁, u₂]
      rw [show a₁ * Real.exp b₁ * (a₁ * Real.exp (2 * w₁ + b₁)) =
          a₁ ^ 2 * (Real.exp b₁ * Real.exp (2 * w₁ + b₁)) by ring, ← Real.exp_add,
        show b₁ + (2 * w₁ + b₁) = (w₁ + b₁) + (w₁ + b₁) by ring, Real.exp_add]; ring
    have hsq : u₁ ^ 2 < Real.exp 2 := by rw [he2]; nlinarith
    have hprod : Real.exp 2 < u₀ * u₂ := by nlinarith [Real.exp_pos 2]
    linarith
  have hP : uniformPosSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) 1 =
      {1} := by
    ext i; simp only [mem_uniformPosSet_iff, residualVec_apply, hres i]; fin_cases i <;> norm_num
  have hN : uniformNegSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) 1 =
      {0, 2} := by
    ext i; simp only [mem_uniformNegSet_iff, residualVec_apply, hres i]; fin_cases i <;> norm_num
  refine ⟨hmin, ?_, ?_⟩
  · rw [uniformSingleHidden_isKKTPoint_iff T f hderiv]
    let denom : ℝ := (Real.exp 1 + 1) ^ 2
    have hdenom_pos : 0 < denom := by positivity
    let lamP : Fin 3 → ℝ := ![0, 2 * Real.exp 1 / denom, 0]
    let lamN : Fin 3 → ℝ := ![Real.exp 2 / denom, 0, 1 / denom]
    refine ⟨fun i ↦ by rw [hres i]; fin_cases i <;> norm_num,
      lamP, lamN,
      fun i _ ↦ by fin_cases i <;> dsimp [lamP] <;> positivity,
      fun i _ ↦ by fin_cases i <;> dsimp [lamN] <;> positivity, ?_, ?_⟩
    · rw [hP, hN]
      simp [lamP, lamN, denom, he2]
      field_simp; ring
    · rw [hP, hN]
      ext j k
      · fin_cases j; fin_cases k
        simp [T, p, σ', lamP, lamN, denom]
        norm_num [he2]; field_simp
      · fin_cases j
        simp [T, p, σ', lamP, lamN, denom]
        norm_num [he2]; field_simp; ring
      · fin_cases j
        simp [T, p, σ, lamP, lamN, denom]
        norm_num [he2]; field_simp; ring
  · intro r
    change ¬ ((convexHull ℝ ((featureGradSingleHidden σ σ' p ∘ T) ''
        (uniformPosSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) 1 :
          Set (Fin 3)))) ∩
      (convexHull ℝ ((featureGradSingleHidden σ σ' p ∘ T) ''
        (uniformNegSet (residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))) 1 :
          Set (Fin 3))))).Nonempty
    rw [hP, hN]
    rintro ⟨u, huP, huN⟩
    rw [mem_convexHull_finset_image_iff] at huP huN
    obtain ⟨wP, _, hwP1, rfl⟩ := huP
    obtain ⟨wN, _, hwN1, heq⟩ := huN
    simp only [Fin.isValue, Finset.sum_singleton, Finset.mem_singleton, Fin.reduceEq,
      not_false_eq_true, Finset.sum_insert] at hwP1 hwN1 heq
    have hw_coord : wN 2 * (Real.exp 1 * Real.exp 1 * 2) = Real.exp 1 := by
      simpa [T, p, σ', hwP1, he2] using
        congr_fun (congr_fun (congr_arg Prod.fst (congr_arg Prod.fst heq)) 0) 0
    have hb_coord : wN 0 + wN 2 * (Real.exp 1 * Real.exp 1) = Real.exp 1 := by
      simpa [T, p, σ', hwP1, he2] using
        congr_fun (congr_arg Prod.snd (congr_arg Prod.fst heq)) 0
    have he1_ne : Real.exp 1 ≠ 0 := ne_of_gt he_pos
    have hwN2 : 2 * Real.exp 1 * wN 2 = 1 := by
      apply mul_right_cancel₀ he1_ne
      linarith
    have hquad : (Real.exp 1 - 1) ^ 2 = 0 := by
      have hmul : 2 * Real.exp 1 * (wN 0 + wN 2 * (Real.exp 1 * Real.exp 1)) =
          2 * Real.exp 1 * Real.exp 1 := by rw [hb_coord]
      have hsum2 : 2 * Real.exp 1 * wN 0 + 2 * Real.exp 1 * wN 2 = 2 * Real.exp 1 := by
        linear_combination 2 * Real.exp 1 * hwN1
      nlinarith [hwN2, hmul, hsum2]
    nlinarith [he_gt2, hquad]

/-! ### 4. One-Hidden-Layer (`n = 2`) Uniform Approximation with Exponential Activation -/

private def n2Points : Fin 5 → (Fin 1 → ℝ)
  | ⟨0, _⟩ => fun _ ↦ -2
  | ⟨1, _⟩ => fun _ ↦ -1
  | ⟨2, _⟩ => fun _ ↦ 0
  | ⟨3, _⟩ => fun _ ↦ 1
  | ⟨4, _⟩ => fun _ ↦ 2

private noncomputable def n2Target (x : Fin 1 → ℝ) : ℝ :=
  Real.exp (x 0) + Real.exp (-(x 0)) - Real.cos (Real.pi * x 0)

private def n2Param : Param1 1 2 :=
  (((fun j _ ↦ if j.val = 0 then 1 else -1), fun _ ↦ 0), fun _ ↦ 1)

private lemma n2Target_eval :
    n2Target (n2Points 0) = Real.exp (-2) + Real.exp 2 - 1 ∧
    n2Target (n2Points 1) = Real.exp (-1) + Real.exp 1 + 1 ∧
    n2Target (n2Points 2) = 1 ∧
    n2Target (n2Points 3) = Real.exp 1 + Real.exp (-1) + 1 ∧
    n2Target (n2Points 4) = Real.exp 2 + Real.exp (-2) - 1 := by
  have hc_m2 : Real.cos (Real.pi * (-2)) = 1 := by
    rw [show Real.pi * (-2) = -(2 * Real.pi) by ring, Real.cos_neg, Real.cos_two_pi]
  have hc_m1 : Real.cos (Real.pi * (-1)) = -1 := by
    rw [show Real.pi * (-1) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
  have hc_1 : Real.cos (Real.pi * 1) = -1 := by rw [mul_one, Real.cos_pi]
  have hc_2 : Real.cos (Real.pi * 2) = 1 := by
    rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [n2Target, n2Points, neg_neg, hc_m2]
  · simp only [n2Target, n2Points, neg_neg, hc_m1]; ring
  · simp [n2Target, n2Points]
  · simp only [n2Target, n2Points, hc_1]; ring
  · simp only [n2Target, n2Points, hc_2]

private lemma n2_residual (i : Fin 5) :
    evalSingleHidden Real.exp n2Param (n2Points i) - n2Target (n2Points i) =
      if i.val = 1 ∨ i.val = 3 then -1 else 1 := by
  have hev : evalSingleHidden Real.exp n2Param (n2Points i) =
      Real.exp (n2Points i 0) + Real.exp (-(n2Points i 0)) := by
    simp [evalSingleHidden_apply, affineHiddenUnit_apply, Fin.sum_univ_two, n2Param]
  rw [hev, n2Target, sub_sub_cancel]
  fin_cases i
  · simp only [n2Points, show Real.pi * (-2) = -(2 * Real.pi) by ring, Real.cos_neg,
      Real.cos_two_pi]; norm_num
  · simp only [n2Points, show Real.pi * (-1) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    norm_num
  · simp [n2Points]
  · simp only [n2Points, mul_one, Real.cos_pi]; norm_num
  · simp only [n2Points, show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num

private lemma n2_posSet :
    uniformPosSet (residualVec (fun i ↦ evalSingleHidden Real.exp n2Param (n2Points i))
      (fun i ↦ n2Target (n2Points i))) 1 = {0, 2, 4} := by
  ext i
  simp only [mem_uniformPosSet_iff, residualVec_apply, n2_residual i]
  fin_cases i <;> norm_num

private lemma n2_negSet :
    uniformNegSet (residualVec (fun i ↦ evalSingleHidden Real.exp n2Param (n2Points i))
      (fun i ↦ n2Target (n2Points i))) 1 = {1, 3} := by
  ext i
  simp only [mem_uniformNegSet_iff, residualVec_apply, n2_residual i]
  fin_cases i <;> norm_num

private lemma n2_isLocalMin :
    IsLocalMin
      (fun q ↦ uniformLoss (fun i ↦ evalSingleHidden Real.exp q (n2Points i))
        (fun i ↦ n2Target (n2Points i))) n2Param := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := n2Target_eval
  have hval : uniformLoss (fun i ↦ evalSingleHidden Real.exp n2Param (n2Points i))
      (fun i ↦ n2Target (n2Points i)) = 1 := by
    apply le_antisymm
    · rw [uniformLoss_le_iff]; intro i; rw [n2_residual i]; fin_cases i <;> norm_num
    · have h0 := abs_sub_le_uniformLoss (fun i ↦ evalSingleHidden Real.exp n2Param (n2Points i))
        (fun i ↦ n2Target (n2Points i)) 0
      have h0_lhs : |evalSingleHidden Real.exp n2Param (n2Points 0) - n2Target (n2Points 0)| = 1 :=
        by rw [n2_residual 0]; norm_num
      linarith
  refine Filter.Eventually.of_forall fun q ↦ ?_
  dsimp only; rw [hval]; by_contra! hlt
  have hm : ∀ i : Fin 5, |evalSingleHidden Real.exp q (n2Points i) - n2Target (n2Points i)| < 1 :=
    fun i ↦ (abs_sub_le_uniformLoss (fun j ↦ evalSingleHidden Real.exp q (n2Points j))
      (fun j ↦ n2Target (n2Points j)) i).trans_lt hlt
  let c : Fin 4 → ℝ := fun i ↦ match i.val with
    | 0 | 1 => 1 | 2 => -(q.2 0 * Real.exp (q.1.2 0)) | _ => -(q.2 1 * Real.exp (q.1.2 1))
  let α : Fin 4 → ℝ := fun i ↦ match i.val with
    | 0 => 1 | 1 => -1 | 2 => q.1.1 0 0 | _ => q.1.1 1 0
  let g : ℝ → ℝ := fun t ↦ ∑ m : Fin 4, c m * Real.exp (α m * t)
  have hg_eq : ∀ t : ℝ,
      g t = Real.exp t + Real.exp (-t) - evalSingleHidden Real.exp q (fun _ ↦ t) := by
    intro t
    simp only [g, Fin.sum_univ_four, c, α, Fin.val_zero, Fin.val_one, Fin.val_two, one_mul,
      neg_mul, evalSingleHidden_apply, affineHiddenUnit_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    have h0 : q.2 0 * Real.exp (q.1.1 0 0 * t + q.1.2 0) =
        q.2 0 * Real.exp (q.1.2 0) * Real.exp (q.1.1 0 0 * t) := by rw [Real.exp_add]; ring
    have h1 : q.2 1 * Real.exp (q.1.1 1 0 * t + q.1.2 1) =
        q.2 1 * Real.exp (q.1.2 1) * Real.exp (q.1.1 1 0 * t) := by rw [Real.exp_add]; ring
    rw [h0, h1]; ring
  have hg_cont : Continuous g := by fun_prop
  have hg_m2 : 0 < g (-2) := by
    have h0 := (abs_lt.mp (hm 0)).2; rw [hf0] at h0
    rw [hg_eq (-2)]; change 0 < _ - evalSingleHidden Real.exp q (n2Points 0)
    norm_num at h0 ⊢; linarith
  have hg_m1 : g (-1) < 0 := by
    have h1 := (abs_lt.mp (hm 1)).1; rw [hf1] at h1
    rw [hg_eq (-1)]; change _ - evalSingleHidden Real.exp q (n2Points 1) < 0
    norm_num at h1 ⊢; linarith
  have hg_0 : 0 < g 0 := by
    have h2 := (abs_lt.mp (hm 2)).2; rw [hf2] at h2
    rw [hg_eq 0]; change 0 < _ - evalSingleHidden Real.exp q (n2Points 2)
    norm_num at h2 ⊢; linarith
  have hg_1 : g 1 < 0 := by
    have h3 := (abs_lt.mp (hm 3)).1; rw [hf3] at h3
    rw [hg_eq 1]; change _ - evalSingleHidden Real.exp q (n2Points 3) < 0; linarith
  have hg_2 : 0 < g 2 := by
    have h4 := (abs_lt.mp (hm 4)).2; rw [hf4] at h4
    rw [hg_eq 2]; change 0 < _ - evalSingleHidden Real.exp q (n2Points 4); linarith
  obtain ⟨x0, hx0, hz0⟩ :=
    intermediate_value_Ioo' (by norm_num : (-2 : ℝ) ≤ -1) hg_cont.continuousOn ⟨hg_m1, hg_m2⟩
  obtain ⟨x1, hx1, hz1⟩ :=
    intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hg_cont.continuousOn ⟨hg_m1, hg_0⟩
  obtain ⟨x2, hx2, hz2⟩ :=
    intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn ⟨hg_1, hg_0⟩
  obtain ⟨x3, hx3, hz3⟩ :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hg_cont.continuousOn ⟨hg_1, hg_2⟩
  let x : Fin 4 → ℝ := fun i ↦ match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [x] <;>
      linarith [hx0.2, hx1.1, hx1.2, hx2.1, hx2.2, hx3.1]
  have hx_zero : ∀ i : Fin 4, g (x i) = 0 := fun i ↦ by fin_cases i <;> assumption
  linarith [expSum_eq_zero_of_zeros c α x hx_mono hx_zero 0, hg_0]

private lemma n2_isKKTPoint :
    ∃ (μ : Empty → ℝ) (lam : Fin 5 ⊕ Fin 5 → ℝ),
      (uniformSingleHiddenNLP Real.exp n2Points n2Target).IsKKTPoint (n2Param, 1) μ lam := by
  have he_mul_em : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hem2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [uniformSingleHidden_isKKTPoint_iff (σ' := Real.exp) n2Points n2Target
    (fun _ _ ↦ Real.hasDerivAt_exp _)]
  let u : ℝ := 1
  let v : ℝ := 2 * (Real.exp 1 + Real.exp (-1))
  let w : ℝ := Real.exp 2 + 4 + Real.exp (-2)
  let S : ℝ := 2 * u + 2 * v + w
  have hS_pos : 0 < S := by
    dsimp only [S, u, v, w]
    linarith [Real.exp_pos 1, Real.exp_pos (-1), Real.exp_pos 2, Real.exp_pos (-2)]
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  let lamP : Fin 5 → ℝ := fun i ↦
    if i.val = 0 ∨ i.val = 4 then u / S else if i.val = 2 then w / S else 0
  let lamN : Fin 5 → ℝ := fun i ↦ if i.val = 1 ∨ i.val = 3 then v / S else 0
  refine ⟨fun i ↦ by rw [n2_residual i]; fin_cases i <;> norm_num,
    lamP, lamN,
    fun i _ ↦ by fin_cases i <;> simp only [lamP] <;> dsimp [u, w] <;> positivity,
    fun i _ ↦ by fin_cases i <;> simp only [lamN] <;> dsimp [v] <;> positivity, ?_, ?_⟩
  · rw [n2_posSet, n2_negSet]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, lamP, lamN]
    norm_num; field_simp [hS_ne]; dsimp only [S]; ring
  · rw [n2_posSet, n2_negSet]
    ext j k
    · fin_cases j <;> fin_cases k <;>
      · simp [n2Points, n2Param, lamP, lamN, u, v, w]
        norm_num [he2, hem2]; field_simp [hS_ne]; ring
    · fin_cases j <;>
      · simp [n2Points, n2Param, lamP, lamN, u, v, w]
        norm_num [he2, hem2]; field_simp [hS_ne]; linear_combination -4 * he_mul_em
    · fin_cases j <;>
      · simp [n2Points, n2Param, lamP, lamN, u, v, w]
        norm_num [he2, hem2]; field_simp [hS_ne]; linear_combination -4 * he_mul_em

private lemma n2_hulls_disjoint :
    let r := residualVec (fun i ↦ evalSingleHidden Real.exp n2Param (n2Points i))
      (fun i ↦ n2Target (n2Points i))
    ¬ ((convexHull ℝ ((featureGradSingleHidden Real.exp Real.exp n2Param ∘ n2Points) ''
        (uniformPosSet r 1 : Set (Fin 5)))) ∩
      (convexHull ℝ ((featureGradSingleHidden Real.exp Real.exp n2Param ∘ n2Points) ''
        (uniformNegSet r 1 : Set (Fin 5))))).Nonempty := by
  intro r
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hem_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_mul_em : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hem2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  change ¬ ((convexHull ℝ ((featureGradSingleHidden Real.exp Real.exp n2Param ∘ n2Points) ''
      (uniformPosSet (residualVec (fun i ↦ evalSingleHidden Real.exp n2Param (n2Points i))
        (fun i ↦ n2Target (n2Points i))) 1 : Set (Fin 5)))) ∩
    (convexHull ℝ ((featureGradSingleHidden Real.exp Real.exp n2Param ∘ n2Points) ''
      (uniformNegSet (residualVec (fun i ↦ evalSingleHidden Real.exp n2Param (n2Points i))
        (fun i ↦ n2Target (n2Points i))) 1 : Set (Fin 5))))).Nonempty
  rw [n2_posSet, n2_negSet]
  rintro ⟨u, huP, huN⟩
  rw [mem_convexHull_finset_image_iff] at huP huN
  obtain ⟨wP, _, hwP1, rfl⟩ := huP
  obtain ⟨wN, _, hwN1, heq⟩ := huN
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hwP1 hwN1 heq
  set e : ℝ := Real.exp 1
  set em : ℝ := Real.exp (-1)
  have ha0 : wN 1 * em + wN 3 * e = wP 0 * (em * em) + (wP 2 + wP 4 * (e * e)) := by
    have h := congr_fun (congr_arg Prod.snd heq) 0
    simp [n2Points, n2Param] at h
    norm_num [he2, hem2] at h
    simpa [e, em] using h
  have ha1 : wN 1 * e + wN 3 * em = wP 0 * (e * e) + (wP 2 + wP 4 * (em * em)) := by
    have h := congr_fun (congr_arg Prod.snd heq) 1
    simp [n2Points, n2Param] at h
    norm_num [he2, hem2] at h
    simpa [e, em] using h
  have hw0 : -(wN 1 * em) + wN 3 * e = -(wP 0 * (em * em * 2)) + wP 4 * (e * e * 2) := by
    have h := congr_fun (congr_fun (congr_arg Prod.fst (congr_arg Prod.fst heq)) 0) 0
    simp [n2Points, n2Param] at h
    norm_num [he2, hem2] at h
    simpa [e, em] using h
  have hw1 : -(wN 1 * e) + wN 3 * em = -(wP 0 * (e * e * 2)) + wP 4 * (em * em * 2) := by
    have h := congr_fun (congr_fun (congr_arg Prod.fst (congr_arg Prod.fst heq)) 1) 0
    simp [n2Points, n2Param] at h
    norm_num [he2, hem2] at h
    simpa [e, em] using h
  set s : ℝ := wP 0 + wP 4
  have hA : 2 + s * (e * e + em * em - 2) = e + em := by
    linear_combination -(ha0 + ha1) + (e + em) * hwN1 - 2 * hwP1
  have hW : 2 * s * (e * e - em * em) = e - em := by
    linear_combination -(hw0 - hw1) + (e - em) * hwN1
  have hsub_pos : 0 < e - em := by
    have hem_lt1 : em < 1 := by nlinarith [he_mul_em]
    linarith
  have h2s : 2 * s * (e + em) = 1 := by
    have hfac : (e - em) * (2 * s * (e + em) - 1) = 0 := by linear_combination hW
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (ne_of_gt hsub_pos))
  have hE_gt2 : 2 < e + em := by
    have hsq_pos : 0 < (e - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith [he_mul_em]
  have hquad : (e + em - 2) ^ 2 = 0 := by
    linear_combination
      -2 * (e + em) * hA + (e * e + em * em - 2) * h2s - 2 * he_mul_em
  nlinarith [hE_gt2, hquad]

/-- Counterexample 4 (one-hidden-layer uniform approximation with `n = 2 > 1` units and
exponential activation in `\label{eq:necessary_uniform_single_geom}`): for `σ(t) = exp(t)` on
`T = (-2, -1, 0, 1, 2)` with smooth target `f(x) = exp(x_0) + exp(-x_0) - cos(π x_0)` at
`p = (((1, -1), (0, 0)), (1, 1))`, `p` is a global (hence local) minimizer with uniform loss `1`,
KKT holds for `uniformSingleHiddenNLP σ T f` at `(p, 1)` with unequal positive/negative multiplier
sums, while `co{g_i | i ∈ ℙ} ∩ co{g_i | i ∈ ℕ} = ∅`. -/
theorem counterexample_uniform_singleHidden_n2_unequal_weights :
    let σ : ℝ → ℝ := Real.exp
    let σ' : ℝ → ℝ := Real.exp
    let T : Fin 5 → (Fin 1 → ℝ)
      | ⟨0, _⟩ => fun _ ↦ -2
      | ⟨1, _⟩ => fun _ ↦ -1
      | ⟨2, _⟩ => fun _ ↦ 0
      | ⟨3, _⟩ => fun _ ↦ 1
      | ⟨4, _⟩ => fun _ ↦ 2
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦
      Real.exp (x 0) + Real.exp (-(x 0)) - Real.cos (Real.pi * x 0)
    let p : Param1 1 2 :=
      (((fun j _ ↦ if j.val = 0 then 1 else -1), fun _ ↦ 0), fun _ ↦ 1)
    IsLocalMin (fun q ↦ uniformLoss (fun i ↦ evalSingleHidden σ q (T i)) (fun i ↦ f (T i))) p ∧
    (∃ (μ : Empty → ℝ) (lam : Fin 5 ⊕ Fin 5 → ℝ),
      (uniformSingleHiddenNLP σ T f).IsKKTPoint (p, 1) μ lam) ∧
    let r := residualVec (fun i ↦ evalSingleHidden σ p (T i)) (fun i ↦ f (T i))
    ¬ ((convexHull ℝ ((featureGradSingleHidden σ σ' p ∘ T) ''
        (uniformPosSet r 1 : Set (Fin 5)))) ∩
      (convexHull ℝ ((featureGradSingleHidden σ σ' p ∘ T) ''
        (uniformNegSet r 1 : Set (Fin 5))))).Nonempty :=
  ⟨n2_isLocalMin, n2_isKKTPoint, n2_hulls_disjoint⟩

/-! ### 5. Decoupled Block-Product Set vs. Coupled Zonotope in Manhattan Approximation -/

/-- Counterexample 5 (decoupled block-product set in `ArxivCOT.tex` lines 649–675 vs. coupled
KKT zonotope): for `d = 1, n = 2, N = 1` with `σ(t) = t + 1`, `T_0 = 0`, `p = ((0, 0), (1, -1))`,
`singleHiddenBlockSet` contains elements outside `∑_{i ∈ ℂ} co{g_i, -g_i}`. -/
theorem counterexample_manhattan_blockSet_strict_superset :
    let σ : ℝ → ℝ := fun t ↦ t + 1
    let σ' : ℝ → ℝ := fun _ ↦ 1
    let T : Fin 1 → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let p : Param1 1 2 := (((fun _ _ ↦ 0), fun _ ↦ 0), fun j ↦ if j.val = 0 then 1 else -1)
    let C : Finset (Fin 1) := {0}
    ∃ q : Param1 1 2,
      q ∈ singleHiddenBlockSet σ σ' T p C ∧
      q ∉ ∑ i ∈ C, convexHull ℝ
        ({featureGradSingleHidden σ σ' p (T i), -featureGradSingleHidden σ σ' p (T i)} :
          Set (Param1 1 2)) := by
  intro σ σ' T p C
  let q : Param1 1 2 := (((fun _ _ ↦ 0), fun j ↦ if j.val = 0 then 1 else 0),
    fun j ↦ if j.val = 0 then -1 else 0)
  refine ⟨q, ?_, ?_⟩
  · refine ⟨fun _ j ↦ if j.val = 0 then 1 else 0, fun _ j ↦ if j.val = 0 then -1 else 0,
      fun _ _ j ↦ by fin_cases j <;> norm_num, fun _ _ j ↦ by fin_cases j <;> norm_num,
      ?_, ?_, ?_⟩
    · intro j k; simp [q, T, C]
    · intro j; fin_cases j <;> simp [q, p, σ', T, C]
    · intro j; fin_cases j <;> simp [q, p, σ, T, C]
  · rw [mem_finset_sum_convexHull_pair_neg_iff]
    rintro ⟨α, _, heq⟩
    have hb0 := congr_fun (congr_arg Prod.snd (congr_arg Prod.fst heq)) 0
    have ha0 := congr_fun (congr_arg Prod.snd heq) 0
    simp [q, p, σ, σ', T, C] at hb0 ha0
    linarith

end Papers.arxiv_2506_17305
