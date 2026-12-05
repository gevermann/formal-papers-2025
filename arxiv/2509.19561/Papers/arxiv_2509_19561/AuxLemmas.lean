module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Auxiliary Analytic, Sequence, and Weak-Convergence Lemmas

Auxiliary lemmas supporting the deterministic and stochastic convergence analyses of
inertial gradient algorithms with Hessian-driven damping (`Papers/arxiv-2509.19561/`), stated
over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».extended_descent_lemma_sharp`,
  `Papers.«arxiv-2509.19561».extended_descent_lemma`,
  `Papers.«arxiv-2509.19561».extended_descent_lemma_of_pos`,
  `Papers.«arxiv-2509.19561».extended_descent_lemma_coercive`: extended descent inequalities for
  convex functions with Lipschitz-continuous gradient.
* `Papers.«arxiv-2509.19561».discrete_gronwall_quadratic_fin`,
  `Papers.«arxiv-2509.19561».discrete_gronwall_quadratic_from`,
  `Papers.«arxiv-2509.19561».discrete_gronwall_quadratic_succ`,
  `Papers.«arxiv-2509.19561».discrete_gronwall_quadratic`: discrete quadratic Gronwall--Bellman
  inequalities.
* `Papers.«arxiv-2509.19561».summable_and_tendsto_of_sub_add_le_from`,
  `Papers.«arxiv-2509.19561».summable_and_tendsto_of_sub_add_le`: deterministic nonnegative
  almost-supermartingale summability and convergence.
* `Papers.«arxiv-2509.19561».forall_exists_lt_of_summable_mul`,
  `Papers.«arxiv-2509.19561».liminf_eq_zero_of_summable_mul`,
  `Papers.«arxiv-2509.19561».eq_zero_of_tendsto_of_summable_mul`,
  `Papers.«arxiv-2509.19561».tendsto_zero_of_summable_mul`: `liminf` and limit vanishing from a
  summable weighted product against a non-summable nonnegative weight sequence.
* `Papers.«arxiv-2509.19561».summable_and_tendsto_mul_zero_of_le_from`,
  `Papers.«arxiv-2509.19561».summable_and_tendsto_mul_zero_of_le`: summability and `o(1 / k)`
  decay for contracted nonnegative scalar recursions.
* `Papers.«arxiv-2509.19561».robbins_siegmund_almost_supermartingale`: Robbins--Siegmund
  convergence and summability for nonnegative almost-supermartingales (`lemma:A3`).
* `Papers.«arxiv-2509.19561».ae_summable_of_nonneg_of_summable_integral`,
  `Papers.«arxiv-2509.19561».ae_tendsto_zero_of_summable_integral_abs`: almost sure summability
  and convergence to zero from summability of `L¹` expectations.
* `Papers.«arxiv-2509.19561».tendsto_weak_of_opial`: Opial's weak convergence lemma on arbitrary
  complete real inner product spaces.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2509_19561

/-! ### Extended descent inequality for smooth convex functions -/

section ExtendedDescent

private lemma convex_hasLipschitzGrad_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L s : ℝ} {g : H → ℝ} {gradg : H → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : TauCeti.HasLipschitzGrad L g gradg)
    (hsL : s * L ≤ 1) (x y : H) :
    g y ≤ g x + ⟪gradg y, y - x⟫_ℝ - (s / 2) * ‖gradg x - gradg y‖ ^ 2 := by
  rcases hg_lip.nonneg.eq_or_lt with hL0 | hLpos
  · have hgrad_eq : gradg x = gradg y := by
      have hlip := hg_lip.lipschitz x y
      rw [← hL0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
      exact hlip
    have hconv := ConvexOn.add_inner_le_of_hasFDerivAt hg_conv (hg_lip.hasFDerivAt y) x
    have hxy : x - y = -(y - x) := by abel
    rw [hxy, inner_neg_right] at hconv
    have hgnorm : ‖gradg x - gradg y‖ ^ 2 = 0 := by simp [hgrad_eq]
    rw [hgnorm, mul_zero, sub_zero]
    linarith
  · let h : H → ℝ := fun z ↦ g z - ⟪gradg y, z⟫_ℝ
    let gradh : H → H := fun z ↦ gradg z - gradg y
    have hh_conv : ConvexOn ℝ Set.univ h := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      have hg := hg_conv.2 (mem_univ u) (mem_univ v) ha hb hab
      dsimp only [h]
      simp only [smul_eq_mul, inner_add_right, inner_smul_right] at hg ⊢
      linarith
    have hh_lip : TauCeti.HasLipschitzGrad L h gradh := by
      refine ⟨hg_lip.nonneg, fun z ↦ ?_, fun u v ↦ ?_⟩
      · have hdf : HasFDerivAt h (innerSL ℝ (gradg z) - innerSL ℝ (gradg y)) z :=
          (hg_lip.hasFDerivAt z).sub (innerSL ℝ (gradg y)).hasFDerivAt
        have hmap : innerSL ℝ (gradg z) - innerSL ℝ (gradg y) = innerSL ℝ (gradh z) := by
          ext w
          simp [gradh]
        rwa [hmap] at hdf
      · simpa [gradh, sub_sub_sub_cancel_right] using hg_lip.lipschitz u v
    have hh_min : IsMinOn h Set.univ y := by
      intro z _
      have hconv := ConvexOn.add_inner_le_of_hasFDerivAt hg_conv (hg_lip.hasFDerivAt y) z
      rw [inner_sub_right] at hconv
      change g y - ⟪gradg y, y⟫_ℝ ≤ g z - ⟪gradg y, z⟫_ℝ
      linarith
    have hself := hh_lip.norm_grad_sq_le_two_mul_sub_of_isMin hh_min x
    have hhx : h x - h y = g x - g y + ⟪gradg y, y - x⟫_ℝ := by
      dsimp only [h]
      rw [inner_sub_right]
      ring
    rw [hhx] at hself
    have hgy : g y ≤ g x + ⟪gradg y, y - x⟫_ℝ - ‖gradg x - gradg y‖ ^ 2 / (2 * L) := by
      have hdiv : ‖gradg x - gradg y‖ ^ 2 / (2 * L) ≤ g x - g y + ⟪gradg y, y - x⟫_ℝ :=
        (div_le_iff₀ (by positivity)).2 (by simpa [gradh, mul_comm] using hself)
      linarith
    have hs_div : s / 2 ≤ 1 / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hterm2 :
        (s / 2) * ‖gradg x - gradg y‖ ^ 2 ≤ ‖gradg x - gradg y‖ ^ 2 / (2 * L) := by
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hs_div (sq_nonneg _)
    linarith

/-- **Sharp extended descent lemma:** retains the full quadratic-step factor `s - L * s ^ 2 / 2`
(= `s / 2 + (s / 2) * (1 - s * L)`) for `0 ≤ s` and `s * L ≤ 1`. -/
theorem extended_descent_lemma_sharp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L s : ℝ} {g : H → ℝ} {gradg : H → H} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lip : TauCeti.HasLipschitzGrad L g gradg) (hs_nonneg : 0 ≤ s) (hsL : s * L ≤ 1)
    (x y : H) :
    g (y - s • gradg y) ≤
      g x + ⟪gradg y, y - x⟫_ℝ - (s - L * s ^ 2 / 2) * ‖gradg y‖ ^ 2 -
        (s / 2) * ‖gradg x - gradg y‖ ^ 2 := by
  have hdesc : g (y - s • gradg y) ≤
      g y - (s - L * s ^ 2 / 2) * ‖gradg y‖ ^ 2 := by
    have h0 := hg_lip.apply_le_add_inner_add_div_norm_sq y (y - s • gradg y)
    have hsub : (y - s • gradg y) - y = -(s • gradg y) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg hs_nonneg] at h0
    linarith
  linarith [convex_hasLipschitzGrad_inner_le hg_conv hg_lip hsL x y]

/-- **Extended descent lemma:** for a globally convex function `g` with `L`-Lipschitz gradient
`gradg` on a real inner product space and any step size `0 ≤ s` with `s * L ≤ 1`,
`g (y - s • gradg y) ≤ g x + ⟪gradg y, y - x⟫_ℝ - (s / 2) * ‖gradg y‖ ^ 2 -
(s / 2) * ‖gradg x - gradg y‖ ^ 2`. -/
theorem extended_descent_lemma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L s : ℝ} {g : H → ℝ} {gradg : H → H} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lip : TauCeti.HasLipschitzGrad L g gradg) (hs_nonneg : 0 ≤ s) (hsL : s * L ≤ 1)
    (x y : H) :
    g (y - s • gradg y) ≤
      g x + ⟪gradg y, y - x⟫_ℝ - (s / 2) * ‖gradg y‖ ^ 2 -
        (s / 2) * ‖gradg x - gradg y‖ ^ 2 := by
  have hs := extended_descent_lemma_sharp hg_conv hg_lip hs_nonneg hsL x y
  have hs_quad : s / 2 ≤ s - L * s ^ 2 / 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hs_quad (sq_nonneg ‖gradg y‖)]

/-- **Extended descent lemma (positive smoothness constant):** specialization of
`extended_descent_lemma` for `0 < L` and `0 ≤ s ≤ 1 / L`. -/
theorem extended_descent_lemma_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L s : ℝ} {g : H → ℝ} {gradg : H → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : TauCeti.HasLipschitzGrad L g gradg)
    (hL : 0 < L) (hs_nonneg : 0 ≤ s) (hsL : s ≤ 1 / L) (x y : H) :
    g (y - s • gradg y) ≤
      g x + ⟪gradg y, y - x⟫_ℝ - (s / 2) * ‖gradg y‖ ^ 2 -
        (s / 2) * ‖gradg x - gradg y‖ ^ 2 :=
  extended_descent_lemma hg_conv hg_lip hs_nonneg ((le_div_iff₀ hL).mp hsL) x y

/-- **Coercive extended descent lemma:** retains the post-step gradient-norm dissipation
`-(s / 2) * ‖gradg (y - s • gradg y)‖ ^ 2` via gradient cocoercivity for `s * L ≤ 1`. -/
theorem extended_descent_lemma_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L s : ℝ} {g : H → ℝ} {gradg : H → H}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : TauCeti.HasLipschitzGrad L g gradg)
    (hsL : s * L ≤ 1) (x y : H) :
    g (y - s • gradg y) ≤
      g x + ⟪gradg y, y - x⟫_ℝ - (s / 2) * ‖gradg y‖ ^ 2 -
        (s / 2) * ‖gradg (y - s • gradg y)‖ ^ 2 - (s / 2) * ‖gradg x - gradg y‖ ^ 2 := by
  let z : H := y - s • gradg y
  have h1 := convex_hasLipschitzGrad_inner_le hg_conv hg_lip hsL y z
  have hzy : z - y = -(s • gradg y) := by dsimp only [z]; abel
  have hnorm : ‖gradg y - gradg z‖ ^ 2 =
      ‖gradg y‖ ^ 2 - 2 * ⟪gradg y, gradg z⟫_ℝ + ‖gradg z‖ ^ 2 := norm_sub_sq_real _ _
  rw [hzy, inner_neg_right, real_inner_smul_right, hnorm, real_inner_comm (gradg z) (gradg y)] at h1
  have h2 := convex_hasLipschitzGrad_inner_le hg_conv hg_lip hsL x y
  dsimp only [z] at h1
  linarith

end ExtendedDescent

/-! ### Discrete quadratic Gronwall--Bellman inequalities -/

section DiscreteGronwall

/-- Finite-horizon discrete quadratic Gronwall--Bellman inequality starting at index `k₀`:
if `a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc k₀ k, β j * a j` for all `k ≥ k₀` with `0 ≤ c`, `0 ≤ a`,
`0 ≤ β`, then `a k ≤ c + ∑ j ∈ Finset.Icc k₀ k, β j` for all `k ≥ k₀`. -/
theorem discrete_gronwall_quadratic_fin {k₀ : ℕ} {a β : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ k ≥ k₀, 0 ≤ a k) (hβ : ∀ k ≥ k₀, 0 ≤ β k)
    (hrec : ∀ k ≥ k₀, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc k₀ k, β j * a j) :
    ∀ k ≥ k₀, a k ≤ c + ∑ j ∈ Finset.Icc k₀ k, β j := by
  let S : ℕ → ℝ := fun m ↦ c ^ 2 + ∑ j ∈ Finset.Ico k₀ (k₀ + m), β j * a j
  have hS_nonneg : ∀ m : ℕ, 0 ≤ S m := by
    intro m
    refine add_nonneg (sq_nonneg c) (Finset.sum_nonneg fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    exact mul_nonneg (hβ j hj.1) (ha j hj.1)
  have ha_le_sqrt : ∀ m : ℕ, a (k₀ + m) ≤ Real.sqrt (S (m + 1)) := by
    intro m
    have hrec_m := hrec (k₀ + m) (Nat.le_add_right k₀ m)
    have hIco : Finset.Icc k₀ (k₀ + m) = Finset.Ico k₀ (k₀ + (m + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIco] at hrec_m
    exact Real.le_sqrt_of_sq_le hrec_m
  have hIco_succ : ∀ m : ℕ,
      Finset.Ico k₀ (k₀ + (m + 1)) = insert (k₀ + m) (Finset.Ico k₀ (k₀ + m)) := fun m ↦ by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hsqrt_step : ∀ m : ℕ, Real.sqrt (S (m + 1)) - Real.sqrt (S m) ≤ β (k₀ + m) := by
    intro m
    have hS_succ : S (m + 1) = S m + β (k₀ + m) * a (k₀ + m) := by
      dsimp only [S]
      rw [hIco_succ m, Finset.sum_insert (by simp [Finset.mem_Ico])]
      ring
    have hS_le : S m ≤ S (m + 1) := by
      rw [hS_succ]
      have hterm : 0 ≤ β (k₀ + m) * a (k₀ + m) :=
        mul_nonneg (hβ _ (Nat.le_add_right k₀ m)) (ha _ (Nat.le_add_right k₀ m))
      linarith
    rcases (hS_nonneg (m + 1)).eq_or_lt with hS0 | hSpos
    · have hSm0 : S m = 0 := le_antisymm (hS_le.trans hS0.symm.le) (hS_nonneg m)
      rw [← hS0, hSm0, Real.sqrt_zero, sub_zero]
      exact hβ _ (Nat.le_add_right k₀ m)
    · have hsq_pos : 0 < Real.sqrt (S (m + 1)) := Real.sqrt_pos.2 hSpos
      have hsum_pos : 0 < Real.sqrt (S (m + 1)) + Real.sqrt (S m) := by
        linarith [Real.sqrt_nonneg (S m)]
      have hdiff :
          (Real.sqrt (S (m + 1)) - Real.sqrt (S m)) *
              (Real.sqrt (S (m + 1)) + Real.sqrt (S m)) ≤
            β (k₀ + m) * (Real.sqrt (S (m + 1)) + Real.sqrt (S m)) := by
        have hprod :
            (Real.sqrt (S (m + 1)) - Real.sqrt (S m)) *
                (Real.sqrt (S (m + 1)) + Real.sqrt (S m)) =
              β (k₀ + m) * a (k₀ + m) := by
          calc
            (Real.sqrt (S (m + 1)) - Real.sqrt (S m)) *
                (Real.sqrt (S (m + 1)) + Real.sqrt (S m)) =
                (Real.sqrt (S (m + 1))) ^ 2 - (Real.sqrt (S m)) ^ 2 := by ring
            _ = S (m + 1) - S m := by
                rw [Real.sq_sqrt (hS_nonneg (m + 1)), Real.sq_sqrt (hS_nonneg m)]
            _ = β (k₀ + m) * a (k₀ + m) := by linarith
        rw [hprod]
        have hβm := hβ (k₀ + m) (Nat.le_add_right k₀ m)
        calc
          β (k₀ + m) * a (k₀ + m) ≤ β (k₀ + m) * Real.sqrt (S (m + 1)) :=
            mul_le_mul_of_nonneg_left (ha_le_sqrt m) hβm
          _ ≤ β (k₀ + m) * (Real.sqrt (S (m + 1)) + Real.sqrt (S m)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hβm
      exact le_of_mul_le_mul_right hdiff hsum_pos
  have hsqrt_le : ∀ m : ℕ, Real.sqrt (S m) ≤ c + ∑ j ∈ Finset.Ico k₀ (k₀ + m), β j := by
    intro m
    induction m with
    | zero =>
      simp [S, Real.sqrt_sq hc]
    | succ m ih =>
      rw [hIco_succ m, Finset.sum_insert (by simp [Finset.mem_Ico])]
      linarith [hsqrt_step m]
  intro k hk
  have hk_eq : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
  have ha_k : a k ≤ Real.sqrt (S (k - k₀ + 1)) := by
    simpa [hk_eq] using ha_le_sqrt (k - k₀)
  have hS_k := hsqrt_le (k - k₀ + 1)
  have hIco : Finset.Ico k₀ (k₀ + (k - k₀ + 1)) = Finset.Icc k₀ k := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco] at hS_k
  exact ha_k.trans hS_k

/-- Infinite-horizon discrete quadratic Gronwall--Bellman inequality starting at index `k₀`:
for `k ≥ k₀`, `a k ≤ c + ∑' j, β (j + k₀)`. -/
theorem discrete_gronwall_quadratic_from {k₀ : ℕ} {a β : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ k ≥ k₀, 0 ≤ a k) (hβ : ∀ j ≥ k₀, 0 ≤ β j)
    (hβ_sum : Summable (fun j ↦ β (j + k₀)))
    (hrec : ∀ k ≥ k₀, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc k₀ k, β j * a j) :
    ∀ k ≥ k₀, a k ≤ c + ∑' j, β (j + k₀) := by
  intro k hk
  have hfin := discrete_gronwall_quadratic_fin hc ha hβ hrec k hk
  have hsum_eq :
      ∑ j ∈ Finset.Icc k₀ k, β j = ∑ i ∈ Finset.range (k - k₀ + 1), β (i + k₀) := by
    have hbij : Finset.Icc k₀ k = (Finset.range (k - k₀ + 1)).image (· + k₀) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨j - k₀, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hbij, Finset.sum_image]
    intro x _ y _ hxy
    exact Nat.add_right_cancel hxy
  have hle : ∑ j ∈ Finset.Icc k₀ k, β j ≤ ∑' j, β (j + k₀) := by
    rw [hsum_eq]
    exact hβ_sum.sum_le_tsum (Finset.range (k - k₀ + 1))
      (fun j _ ↦ hβ (j + k₀) (Nat.le_add_left k₀ j))
  linarith

/-- Discrete quadratic Gronwall--Bellman inequality with sum starting at `1` and series tail
`∑' j, β (j + 1)`. -/
theorem discrete_gronwall_quadratic_succ {a β : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ k, 0 ≤ a k) (hβ : ∀ j ≥ 1, 0 ≤ β j) (hβ_sum : Summable (fun j ↦ β (j + 1)))
    (hrec : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, β j * a j) :
    ∀ k, a k ≤ c + ∑' j, β (j + 1) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have ha0 : a 0 ^ 2 ≤ c ^ 2 := by simpa using hrec 0
    have hle_c : a 0 ≤ c := by nlinarith [ha 0]
    have htsum_nonneg : 0 ≤ ∑' j, β (j + 1) :=
      tsum_nonneg fun j ↦ hβ (j + 1) (Nat.le_add_left 1 j)
    linarith
  · exact discrete_gronwall_quadratic_from hc (fun j _ ↦ ha j) hβ hβ_sum
      (fun j _ ↦ hrec j) k hk

/-- Discrete quadratic Gronwall--Bellman inequality: if
`a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, β j * a j` for all `k` with `0 ≤ c`, `0 ≤ a`,
`0 ≤ β`, and `Summable β`, then `a k ≤ c + ∑' j, β j`. -/
theorem discrete_gronwall_quadratic {a β : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ k, 0 ≤ a k) (hβ : ∀ j, 0 ≤ β j) (hβ_sum : Summable β)
    (hrec : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, β j * a j) :
    ∀ k, a k ≤ c + ∑' j, β j := by
  have hβ_succ : Summable (fun j ↦ β (j + 1)) := (summable_nat_add_iff 1).2 hβ_sum
  have hsucc := discrete_gronwall_quadratic_succ hc ha (fun j _ ↦ hβ j) hβ_succ hrec
  have htsum_le : ∑' j, β (j + 1) ≤ ∑' j, β j := by
    rw [hβ_sum.tsum_eq_zero_add]
    linarith [hβ 0]
  intro k
  linarith [hsucc k, htsum_le]

end DiscreteGronwall

/-! ### Deterministic almost-supermartingale summability and convergence -/

section DeterministicAlmostSupermartingale

/-- Deterministic nonnegative almost-supermartingale lemma from index `k₀`: if `a` is bounded
below on `[k₀, ∞)` and `a (k + 1) ≤ a k - b k + β k` for `k ≥ k₀` with `0 ≤ b`, `0 ≤ β`, and
`Summable (fun k ↦ β (k + k₀))`, then `Summable (fun k ↦ b (k + k₀))` and `a` converges. -/
theorem summable_and_tendsto_of_sub_add_le_from {k₀ : ℕ} {a b β : ℕ → ℝ}
    (ha_bdd : BddBelow (Set.range fun k ↦ a (k + k₀))) (hb : ∀ k ≥ k₀, 0 ≤ b k)
    (hβ : ∀ k ≥ k₀, 0 ≤ β k) (hβ_sum : Summable (fun k ↦ β (k + k₀)))
    (hrec : ∀ k ≥ k₀, a (k + 1) ≤ a k - b k + β k) :
    Summable (fun k ↦ b (k + k₀)) ∧ ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  obtain ⟨m, hm⟩ := ha_bdd
  have ha_ge : ∀ n : ℕ, m ≤ a (n + k₀) := fun n ↦ hm ⟨n, rfl⟩
  have hb_sum : Summable (fun k ↦ b (k + k₀)) := by
    refine summable_of_sum_range_le (c := a k₀ - m + ∑' k, β (k + k₀))
      (fun k ↦ hb (k + k₀) (Nat.le_add_left k₀ k)) fun N ↦ ?_
    have hstep : ∀ k : ℕ, b (k + k₀) ≤ a (k + k₀) - a (k + 1 + k₀) + β (k + k₀) := by
      intro k
      have hk := hrec (k + k₀) (Nat.le_add_left k₀ k)
      have heq : k + k₀ + 1 = k + 1 + k₀ := by ring
      rw [heq] at hk
      linarith
    have hsum_le :
        ∑ k ∈ Finset.range N, b (k + k₀) ≤
          ∑ k ∈ Finset.range N, (a (k + k₀) - a (k + 1 + k₀)) +
            ∑ k ∈ Finset.range N, β (k + k₀) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hstep k
    have htel :
        ∑ k ∈ Finset.range N, (a (k + k₀) - a (k + 1 + k₀)) = a k₀ - a (N + k₀) := by
      simpa using Finset.sum_range_sub' (fun k ↦ a (k + k₀)) N
    have hβ_le : ∑ k ∈ Finset.range N, β (k + k₀) ≤ ∑' k, β (k + k₀) :=
      hβ_sum.sum_le_tsum (Finset.range N) (fun k _ ↦ hβ (k + k₀) (Nat.le_add_left k₀ k))
    linarith [ha_ge N]
  let u : ℕ → ℝ := fun n ↦ a (n + k₀) - ∑ k ∈ Finset.range n, β (k + k₀)
  have hu_anti : Antitone u := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    dsimp only [u]
    rw [Finset.sum_range_succ]
    have hn := hrec (n + k₀) (Nat.le_add_left k₀ n)
    have hbn := hb (n + k₀) (Nat.le_add_left k₀ n)
    have heq : n + k₀ + 1 = n + 1 + k₀ := by ring
    rw [heq] at hn
    linarith
  have hu_bdd : BddBelow (Set.range u) := by
    refine ⟨m - ∑' k, β (k + k₀), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hβ_le : ∑ k ∈ Finset.range n, β (k + k₀) ≤ ∑' k, β (k + k₀) :=
      hβ_sum.sum_le_tsum (Finset.range n) (fun k _ ↦ hβ (k + k₀) (Nat.le_add_left k₀ k))
    dsimp only [u]
    linarith [ha_ge n]
  have hu_lim : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hB_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, β (k + k₀)) atTop
      (𝓝 (∑' k, β (k + k₀))) := hβ_sum.hasSum.tendsto_sum_nat
  have ha_shift : Tendsto (fun n ↦ a (n + k₀)) atTop (𝓝 ((⨅ n, u n) + ∑' k, β (k + k₀))) := by
    have hsum := hu_lim.add hB_lim
    simpa [u, sub_add_cancel] using hsum
  exact ⟨hb_sum, _, (tendsto_add_atTop_iff_nat k₀).mp ha_shift⟩

/-- Unshifted deterministic nonnegative almost-supermartingale lemma (`k₀ = 0`). -/
theorem summable_and_tendsto_of_sub_add_le {a b β : ℕ → ℝ}
    (ha_bdd : BddBelow (Set.range a)) (hb : ∀ k, 0 ≤ b k) (hβ : ∀ k, 0 ≤ β k)
    (hβ_sum : Summable β) (hrec : ∀ k, a (k + 1) ≤ a k - b k + β k) :
    Summable b ∧ ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  simpa using summable_and_tendsto_of_sub_add_le_from (k₀ := 0) (by simpa using ha_bdd)
    (fun k _ ↦ hb k) (fun k _ ↦ hβ k) (by simpa using hβ_sum) (fun k _ ↦ hrec k)

end DeterministicAlmostSupermartingale

/-! ### Vanishing of `liminf` and limits from weighted summability -/

section WeightedSummability

/-- If `c ≥ 0`, `∑ k, c k * d k < ∞`, and `∑ k, c k = ∞`, then `d k < ε` for arbitrarily large
`k`. -/
theorem forall_exists_lt_of_summable_mul {c d : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcd : Summable (fun k ↦ c k * d k)) (hc_nsum : ¬ Summable c) :
    ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, d k < ε := by
  by_contra hneg
  push Not at hneg
  obtain ⟨ε, hε, N, hN⟩ := hneg
  have hsum_shift : Summable (fun k ↦ c (k + N)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hc (k + N)) (fun k ↦ ?_)
      (((summable_nat_add_iff N).2 hcd).mul_left (1 / ε))
    have hdk : ε ≤ d (k + N) := hN (k + N) (Nat.le_add_left N k)
    have hmul : ε * c (k + N) ≤ c (k + N) * d (k + N) := by
      nlinarith [hc (k + N)]
    calc
      c (k + N) = (1 / ε) * (ε * c (k + N)) := by field_simp [hε.ne']
      _ ≤ (1 / ε) * (c (k + N) * d (k + N)) := mul_le_mul_of_nonneg_left hmul (by positivity)
  exact hc_nsum ((summable_nat_add_iff N).1 hsum_shift)

/-- If `c, d ≥ 0`, `∑ k, c k * d k < ∞`, and `∑ k, c k = ∞`, then `liminf d atTop = 0`. -/
theorem liminf_eq_zero_of_summable_mul {c d : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hd : ∀ k, 0 ≤ d k) (hcd : Summable (fun k ↦ c k * d k)) (hc_nsum : ¬ Summable c) :
    Filter.liminf d atTop = 0 := by
  have hfreq : ∀ ε > 0, ∃ᶠ k in atTop, d k ≤ ε := by
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk, hlt⟩ := forall_exists_lt_of_summable_mul hc hcd hc_nsum ε hε N
    exact ⟨k, hk, hlt.le⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop d := by
    refine ⟨1, ?_⟩
    intro b hb
    rw [Filter.eventually_map, Filter.eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    obtain ⟨k, hk, hlt⟩ := forall_exists_lt_of_summable_mul hc hcd hc_nsum 1 one_pos N
    exact (hN k hk).trans hlt.le
  have hbdd : IsBoundedUnder (· ≥ ·) atTop d :=
    isBoundedUnder_of ⟨0, hd⟩
  have h0_le : 0 ≤ Filter.liminf d atTop :=
    le_liminf_of_le hcobdd (Eventually.of_forall hd)
  have h_le_0 : Filter.liminf d atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    simpa using Filter.liminf_le_of_frequently_le (hfreq ε hε) hbdd
  exact le_antisymm h_le_0 h0_le

/-- If `c, d ≥ 0`, `∑ k, c k * d k < ∞`, `∑ k, c k = ∞`, and `d k → l`, then `l = 0`. -/
theorem eq_zero_of_tendsto_of_summable_mul {c d : ℕ → ℝ} {l : ℝ} (hc : ∀ k, 0 ≤ c k)
    (hd : ∀ k, 0 ≤ d k) (hcd : Summable (fun k ↦ c k * d k)) (hc_nsum : ¬ Summable c)
    (hd_lim : Tendsto d atTop (𝓝 l)) : l = 0 := by
  have hliminf := liminf_eq_zero_of_summable_mul hc hd hcd hc_nsum
  rwa [hd_lim.liminf_eq] at hliminf

/-- If `c, d ≥ 0`, `∑ k, c k * d k < ∞`, `∑ k, c k = ∞`, and `d` converges, then `d k → 0`. -/
theorem tendsto_zero_of_summable_mul {c d : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hd : ∀ k, 0 ≤ d k) (hcd : Summable (fun k ↦ c k * d k)) (hc_nsum : ¬ Summable c)
    (hd_lim : ∃ l : ℝ, Tendsto d atTop (𝓝 l)) : Tendsto d atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := hd_lim
  rwa [eq_zero_of_tendsto_of_summable_mul hc hd hcd hc_nsum hl] at hl

end WeightedSummability

/-! ### Summability and `o(1 / k)` decay for contracted scalar recursions -/

section ContractedRecursion

/-- Tail recursion lemma from `k₀ ≥ 1`: if `α > 1`, `0 ≤ a k`, `0 ≤ ω k`,
`a (k + 1) ≤ (1 - α / k) * a k + ω k` for `k ≥ k₀`, and `∑ k, (k + k₀) * ω (k + k₀) < ∞`,
then `Summable (fun k ↦ a (k + k₀))` and `k * a k → 0`. -/
theorem summable_and_tendsto_mul_zero_of_le_from {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {α : ℝ}
    (hα : 1 < α) {a ω : ℕ → ℝ} (ha : ∀ k ≥ k₀, 0 ≤ a k) (hω : ∀ k ≥ k₀, 0 ≤ ω k)
    (hrec : ∀ k ≥ k₀, a (k + 1) ≤ (1 - α / (k : ℝ)) * a k + ω k)
    (hω_sum : Summable (fun k ↦ ((k + k₀ : ℕ) : ℝ) * ω (k + k₀))) :
    Summable (fun k ↦ a (k + k₀)) ∧ Tendsto (fun k : ℕ ↦ (k : ℝ) * a k) atTop (𝓝 0) := by
  let A : ℕ → ℝ := fun k ↦ (k : ℝ) * a k
  let b : ℕ → ℝ := fun k ↦ (α - 1) * a k
  let β : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * ω k
  have hA_bdd : BddBelow (Set.range fun k ↦ A (k + k₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact mul_nonneg (Nat.cast_nonneg _) (ha (k + k₀) (Nat.le_add_left k₀ k))
  have hb_nonneg : ∀ k ≥ k₀, 0 ≤ b k := fun k hk ↦
    mul_nonneg (by linarith) (ha k hk)
  have hβ_nonneg : ∀ k ≥ k₀, 0 ≤ β k := fun k hk ↦
    mul_nonneg (Nat.cast_nonneg _) (hω k hk)
  have hβ_sum : Summable (fun k ↦ β (k + k₀)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hβ_nonneg (k + k₀) (Nat.le_add_left k₀ k))
      (fun k ↦ ?_) (hω_sum.mul_left 2)
    dsimp only [β]
    have hk_ge : 1 ≤ k + k₀ := hk₀.trans (Nat.le_add_left k₀ k)
    have hcast : ((k + k₀ + 1 : ℕ) : ℝ) ≤ 2 * ((k + k₀ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + k₀ + 1 ≤ 2 * (k + k₀))
    have hωk := hω (k + k₀) (Nat.le_add_left k₀ k)
    calc
      ((k + k₀ + 1 : ℕ) : ℝ) * ω (k + k₀) ≤ (2 * ((k + k₀ : ℕ) : ℝ)) * ω (k + k₀) :=
        mul_le_mul_of_nonneg_right hcast hωk
      _ = 2 * (((k + k₀ : ℕ) : ℝ) * ω (k + k₀)) := by ring
  have hA_rec : ∀ k ≥ k₀, A (k + 1) ≤ A k - b k + β k := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (hk₀.trans hk)
    have hk1_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left (hrec k hk) hk1_nonneg
    have hcoeff : ((k + 1 : ℕ) : ℝ) * (1 - α / (k : ℝ)) ≤ (k : ℝ) - (α - 1) := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiv_pos : 0 < α / (k : ℝ) := div_pos (by linarith) hk_pos
      have hid : ((k : ℝ) + 1) * (1 - α / (k : ℝ)) = (k : ℝ) - (α - 1) - α / (k : ℝ) := by
        field_simp [hk_pos.ne']
        ring
      linarith
    have hak := ha k hk
    calc
      A (k + 1) = ((k + 1 : ℕ) : ℝ) * a (k + 1) := rfl
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((1 - α / (k : ℝ)) * a k + ω k) := hmul
      _ = (((k + 1 : ℕ) : ℝ) * (1 - α / (k : ℝ))) * a k + β k := by dsimp only [β]; ring
      _ ≤ ((k : ℝ) - (α - 1)) * a k + β k :=
        add_le_add_left (mul_le_mul_of_nonneg_right hcoeff hak) (β k)
      _ = A k - b k + β k := by dsimp only [A, b]; ring
  obtain ⟨hb_sum, hA_lim⟩ :=
    summable_and_tendsto_of_sub_add_le_from hA_bdd hb_nonneg hβ_nonneg hβ_sum hA_rec
  have ha_sum : Summable (fun k ↦ a (k + k₀)) := by
    have hinv := hb_sum.mul_left (1 / (α - 1))
    have hα1 : α - 1 ≠ 0 := by linarith
    simpa [b, hα1] using hinv
  let c : ℕ → ℝ := fun k ↦ 1 / ((k + k₀ : ℕ) : ℝ)
  let d : ℕ → ℝ := fun k ↦ A (k + k₀)
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k ↦ by positivity
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (ha (k + k₀) (Nat.le_add_left k₀ k))
  have hcd_sum : Summable (fun k ↦ c k * d k) := by
    have hcongr : (fun k ↦ c k * d k) = (fun k ↦ a (k + k₀)) := by
      ext k
      have hk_ne : ((k + k₀ : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : k + k₀ ≠ 0)
      dsimp only [c, d, A]
      field_simp [hk_ne]
    rwa [hcongr]
  have hc_nsum : ¬ Summable c := by
    have hharm : ¬ Summable (fun k : ℕ ↦ 1 / (k : ℝ)) := Real.not_summable_one_div_natCast
    simpa [c] using (summable_nat_add_iff k₀).not.2 hharm
  have hd_lim : ∃ l : ℝ, Tendsto d atTop (𝓝 l) := by
    obtain ⟨l, hl⟩ := hA_lim
    exact ⟨l, (tendsto_add_atTop_iff_nat k₀).2 hl⟩
  have hd_zero := tendsto_zero_of_summable_mul hc_nonneg hd_nonneg hcd_sum hc_nsum hd_lim
  exact ⟨ha_sum, (tendsto_add_atTop_iff_nat k₀).1 hd_zero⟩

/-- Unshifted contracted recursion lemma (`k₀ = 1`): if `α > 1`, `0 ≤ a k`, `0 ≤ ω k` for `k ≥ 1`,
`a (k + 1) ≤ (1 - α / k) * a k + ω k` for `k ≥ 1`, and `∑ k, k * ω k < ∞`, then `Summable a`
and `k * a k → 0`. -/
theorem summable_and_tendsto_mul_zero_of_le {α : ℝ} (hα : 1 < α) {a ω : ℕ → ℝ}
    (ha : ∀ k ≥ 1, 0 ≤ a k) (hω : ∀ k ≥ 1, 0 ≤ ω k)
    (hrec : ∀ k ≥ 1, a (k + 1) ≤ (1 - α / (k : ℝ)) * a k + ω k)
    (hω_sum : Summable (fun k : ℕ ↦ (k : ℝ) * ω k)) :
    Summable a ∧ Tendsto (fun k : ℕ ↦ (k : ℝ) * a k) atTop (𝓝 0) := by
  have hω_shift : Summable (fun k ↦ ((k + 1 : ℕ) : ℝ) * ω (k + 1)) := by
    simpa using (summable_nat_add_iff 1).2 hω_sum
  obtain ⟨ha_shift, hlim⟩ :=
    summable_and_tendsto_mul_zero_of_le_from (le_refl 1) hα ha hω hrec hω_shift
  exact ⟨(summable_nat_add_iff 1).1 ha_shift, hlim⟩

end ContractedRecursion

/-! ### Nonnegative Almost-Supermartingale Convergence (`lemma:A3`) -/

section AlmostSupermartingale

/-- Almost-sure summability from summable expectations of nonnegative integrable functions. -/
theorem ae_summable_of_nonneg_of_summable_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : ℕ → Ω → ℝ} (hg_int : ∀ n, Integrable (g n) μ)
    (hg_nonneg : ∀ n, 0 ≤ᵐ[μ] g n) (hsum : Summable (fun n ↦ ∫ ω, g n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ g n ω) := by
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (g n ω)) μ :=
    fun n ↦ (hg_int n).aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ ω, ∑' n, ENNReal.ofReal (g n ω) ∂μ = ∑' n, ENNReal.ofReal (∫ ω, g n ω ∂μ) := by
    rw [lintegral_tsum hmeas]
    exact tsum_congr fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hg_int n) (hg_nonneg n)).symm
  have hne_top : ∫⁻ ω, ∑' n, ENNReal.ofReal (g n ω) ∂μ ≠ ⊤ := by
    rw [hlint]
    exact hsum.tsum_ofReal_ne_top
  have htsum_am : AEMeasurable (fun ω ↦ ∑' n, ENNReal.ofReal (g n ω)) μ := by
    have heq : (fun ω ↦ ∑' n, ENNReal.ofReal (g n ω)) =
        fun ω ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (g n ω) :=
      funext fun ω ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    refine AEMeasurable.iSup fun N ↦ ?_
    induction N with
    | zero => simp [aemeasurable_const]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hmeas N)
  have hae_lt := ae_lt_top' htsum_am hne_top
  filter_upwards [hae_lt, ae_all_iff.2 hg_nonneg] with ω hω_lt hω_nn
  exact (ENNReal.summable_toReal hω_lt.ne).congr fun n ↦ ENNReal.toReal_ofReal (hω_nn n)

private lemma stronglyMeasurable_range_sum {Ω : Type*} {m : MeasurableSpace Ω}
    (f : ℕ → Ω → ℝ) (n : ℕ) (hf : ∀ j < n, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) := by
  induction n with
  | zero => simpa using stronglyMeasurable_const
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma integrable_range_sum {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (n : ℕ) (hf : ∀ j < n, Integrable (f j) μ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range n, f j ω) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma integral_range_sum {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (n : ℕ) (hf : ∀ j < n, Integrable (f j) μ) :
    ∫ ω, (∑ j ∈ Finset.range n, f j ω) ∂μ = ∑ j ∈ Finset.range n, ∫ ω, f j ω ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum f n fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
      (hf n (Nat.lt_succ_self n)), ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)]

private lemma robbins_siegmund_truncated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℛ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {r' a' z' : ℕ → Ω → ℝ}
    (hr'_adapt : StronglyAdapted ℛ r') (ha'_adapt : StronglyAdapted ℛ a')
    (hz'_adapt : StronglyAdapted ℛ z') (hr'_int : ∀ k, Integrable (r' k) μ)
    (hr'_nn : ∀ k ω, 0 ≤ r' k ω) (ha'_nn : ∀ k ω, 0 ≤ a' k ω)
    (hz'_nn : ∀ k ω, 0 ≤ z' k ω)
    (hrec' : ∀ k, μ[r' (k + 1) | ℛ k] ≤ᵐ[μ] fun ω ↦ r' k ω - a' k ω + z' k ω)
    (M : ℕ) :
    let E : ℕ → Set Ω := fun k ↦ {ω | ∑ j ∈ Finset.range (k + 1), z' j ω ≤ (M : ℝ)}
    (∀ᵐ ω ∂μ, Summable (fun k ↦ (E k).indicator (a' k) ω)) ∧
      ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto
        (fun n ↦ (if n = 0 then r' 0 ω else (E (n - 1)).indicator (r' n) ω) +
          ∑ k ∈ Finset.range n, (E k).indicator (a' k) ω +
          ((M : ℝ) - ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω)) atTop (𝓝 l) := by
  classical
  intro E
  have hE_meas : ∀ k, MeasurableSet[ℛ k] (E k) := by
    intro k
    have hsm : StronglyMeasurable[ℛ k] (fun ω ↦ ∑ j ∈ Finset.range (k + 1), z' j ω) :=
      stronglyMeasurable_range_sum z' (k + 1) fun j hj ↦
        (hz'_adapt j).mono (ℛ.mono (Nat.lt_succ_iff.1 hj))
    exact measurableSet_Iic.preimage hsm.measurable
  have hE_meas₀ : ∀ k, MeasurableSet (E k) := fun k ↦ ℛ.le k _ (hE_meas k)
  have hE_anti : ∀ k, E (k + 1) ⊆ E k := by
    intro k ω hω
    have hle : ∑ j ∈ Finset.range (k + 1), z' j ω ≤ ∑ j ∈ Finset.range (k + 2), z' j ω := by
      rw [Finset.sum_range_succ _ (k + 1)]
      linarith [hz'_nn (k + 1) ω]
    exact hle.trans hω
  have hzE_sm : ∀ k, StronglyMeasurable[ℛ k] ((E k).indicator (z' k)) :=
    fun k ↦ (hz'_adapt k).indicator (hE_meas k)
  have hzE_int : ∀ k, Integrable ((E k).indicator (z' k)) μ := by
    intro k
    refine Integrable.of_bound ((hzE_sm k).mono (ℛ.le k)).aestronglyMeasurable (M : ℝ)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hz'_nn k _) _)]
    by_cases hω : ω ∈ E k
    · rw [Set.indicator_of_mem hω]
      exact (Finset.single_le_sum (fun j _ ↦ hz'_nn j ω)
        (Finset.mem_range.2 (Nat.lt_succ_self k))).trans hω
    · rw [Set.indicator_of_notMem hω]
      positivity
  have haE_sm : ∀ k, StronglyMeasurable[ℛ k] ((E k).indicator (a' k)) :=
    fun k ↦ (ha'_adapt k).indicator (hE_meas k)
  have haE_int : ∀ k, Integrable ((E k).indicator (a' k)) μ := by
    intro k
    let U : Ω → ℝ := (E k).indicator (r' k) + (E k).indicator (z' k) -
      (E k).indicator (μ[r' (k + 1) | ℛ k])
    have hU_int : Integrable U μ :=
      (((hr'_int k).indicator (hE_meas₀ k)).add (hzE_int k)).sub
        (integrable_condExp.indicator (hE_meas₀ k))
    refine hU_int.mono' ((haE_sm k).mono (ℛ.le k)).aestronglyMeasurable ?_
    filter_upwards [hrec' k] with ω hω
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ ha'_nn k _) _)]
    by_cases hmem : ω ∈ E k
    · simp only [U, Pi.sub_apply, Pi.add_apply, Set.indicator_of_mem hmem]
      linarith
    · simp only [U, Pi.sub_apply, Pi.add_apply, Set.indicator_of_notMem hmem, add_zero, sub_zero,
        le_refl]
  have hzE_sum_le : ∀ (n : ℕ) (ω : Ω),
      ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω ≤ (M : ℝ) := by
    intro n ω
    by_cases hne : ((Finset.range n).filter (fun k ↦ ω ∈ E k)).Nonempty
    · let k₀ : ℕ := ((Finset.range n).filter (fun k ↦ ω ∈ E k)).max' hne
      have hk₀_mem : k₀ ∈ (Finset.range n).filter (fun k ↦ ω ∈ E k) := Finset.max'_mem _ hne
      have hk₀_lt : k₀ < n := Finset.mem_range.1 (Finset.mem_filter.1 hk₀_mem).1
      have hω_k₀ : ω ∈ E k₀ := (Finset.mem_filter.1 hk₀_mem).2
      have hsub : Finset.range (k₀ + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
      have hsum_eq : ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω =
          ∑ k ∈ Finset.range (k₀ + 1), (E k).indicator (z' k) ω := by
        rw [← Finset.sum_subset hsub]
        intro k hk hkn
        have hnot : ω ∉ E k := by
          intro hmem
          have hk_le : k ≤ k₀ := Finset.le_max' _ k (Finset.mem_filter.2 ⟨hk, hmem⟩)
          exact hkn (Finset.mem_range.2 (Nat.lt_succ_of_le hk_le))
        exact Set.indicator_of_notMem hnot _
      rw [hsum_eq]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hω_k₀
      exact Set.indicator_le_self' (fun _ _ ↦ hz'_nn k ω) _
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro k hk
        have hnot : ω ∉ E k := fun hmem ↦ hne ⟨k, Finset.mem_filter.2 ⟨hk, hmem⟩⟩
        exact Set.indicator_of_notMem hnot _
  let R : ℕ → Ω → ℝ := fun n ω ↦ if n = 0 then r' 0 ω else (E (n - 1)).indicator (r' n) ω
  let S : ℕ → Ω → ℝ := fun n ω ↦
    R n ω + ∑ k ∈ Finset.range n, (E k).indicator (a' k) ω +
      ((M : ℝ) - ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω)
  have hR_adapt : StronglyAdapted ℛ R := by
    intro n
    rcases n with _ | m
    · simpa [R] using hr'_adapt 0
    · simpa [R] using (hr'_adapt (m + 1)).indicator ((ℛ.mono (Nat.le_succ m)) _ (hE_meas m))
  have hR_int : ∀ n, Integrable (R n) μ := by
    intro n
    rcases n with _ | m
    · simpa [R] using hr'_int 0
    · simpa [R] using (hr'_int (m + 1)).indicator (hE_meas₀ m)
  have hR_nn : ∀ n ω, 0 ≤ R n ω := by
    intro n ω
    rcases n with _ | m
    · exact hr'_nn 0 ω
    · exact Set.indicator_nonneg (fun _ _ ↦ hr'_nn (m + 1) _) ω
  have hR_ge : ∀ n ω, (E n).indicator (r' n) ω ≤ R n ω := by
    intro n ω
    rcases n with _ | m
    · exact Set.indicator_le_self' (fun _ _ ↦ hr'_nn 0 ω) _
    · exact Set.indicator_le_indicator_of_subset (hE_anti m) (fun _ ↦ hr'_nn (m + 1) _) ω
  have haSum_adapt : StronglyAdapted ℛ (fun n ω ↦ ∑ k ∈ Finset.range n, (E k).indicator (a' k) ω) :=
    fun n ↦ stronglyMeasurable_range_sum (fun k ↦ (E k).indicator (a' k)) n fun k hk ↦
      (haE_sm k).mono (ℛ.mono hk.le)
  have hzSum_adapt : StronglyAdapted ℛ (fun n ω ↦ ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω) :=
    fun n ↦ stronglyMeasurable_range_sum (fun k ↦ (E k).indicator (z' k)) n fun k hk ↦
      (hzE_sm k).mono (ℛ.mono hk.le)
  have hS_adapt : StronglyAdapted ℛ S := by
    intro n
    exact ((hR_adapt n).add (haSum_adapt n)).add
      ((stronglyMeasurable_const).sub (hzSum_adapt n))
  have haSum_int : ∀ n, Integrable (fun ω ↦ ∑ k ∈ Finset.range n, (E k).indicator (a' k) ω) μ :=
    fun n ↦ integrable_range_sum (fun k ↦ (E k).indicator (a' k)) n fun k _ ↦ haE_int k
  have hzSum_int : ∀ n, Integrable (fun ω ↦ ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω) μ :=
    fun n ↦ integrable_range_sum (fun k ↦ (E k).indicator (z' k)) n fun k _ ↦ hzE_int k
  have hS_int : ∀ n, Integrable (S n) μ := fun n ↦
    ((hR_int n).add (haSum_int n)).add ((integrable_const (M : ℝ)).sub (hzSum_int n))
  have hS_nn : ∀ n ω, 0 ≤ S n ω := by
    intro n ω
    have h1 : 0 ≤ R n ω := hR_nn n ω
    have h2 : 0 ≤ ∑ k ∈ Finset.range n, (E k).indicator (a' k) ω :=
      Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha'_nn k _) _
    have h3 : 0 ≤ (M : ℝ) - ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω :=
      sub_nonneg.2 (hzE_sum_le n ω)
    dsimp only [S]
    linarith
  have hS_super : Supermartingale S ℛ μ := by
    refine supermartingale_nat hS_adapt hS_int fun n ↦ ?_
    let B : Ω → ℝ := fun ω ↦
      ∑ k ∈ Finset.range (n + 1), (E k).indicator (a' k) ω +
        ((M : ℝ) - ∑ k ∈ Finset.range (n + 1), (E k).indicator (z' k) ω)
    have hB_sm : StronglyMeasurable[ℛ n] B := by
      have ha1 : StronglyMeasurable[ℛ n]
          (fun ω ↦ ∑ k ∈ Finset.range (n + 1), (E k).indicator (a' k) ω) :=
        stronglyMeasurable_range_sum (fun k ↦ (E k).indicator (a' k)) (n + 1) fun k hk ↦
          (haE_sm k).mono (ℛ.mono (Nat.lt_succ_iff.1 hk))
      have hz1 : StronglyMeasurable[ℛ n]
          (fun ω ↦ ∑ k ∈ Finset.range (n + 1), (E k).indicator (z' k) ω) :=
        stronglyMeasurable_range_sum (fun k ↦ (E k).indicator (z' k)) (n + 1) fun k hk ↦
          (hzE_sm k).mono (ℛ.mono (Nat.lt_succ_iff.1 hk))
      exact ha1.add (stronglyMeasurable_const.sub hz1)
    have hB_int : Integrable B μ :=
      (haSum_int (n + 1)).add ((integrable_const (M : ℝ)).sub (hzSum_int (n + 1)))
    have hSn1 : S (n + 1) = R (n + 1) + B := by
      ext ω
      dsimp only [S, B, Pi.add_apply]
      ring
    have hR1_eq : R (n + 1) = (E n).indicator (r' (n + 1)) := by
      ext ω
      simp [R]
    have hcond_add : μ[S (n + 1) | ℛ n] =ᵐ[μ] μ[R (n + 1) | ℛ n] + B := by
      rw [hSn1]
      refine (condExp_add (hR_int (n + 1)) hB_int (ℛ n)).trans ?_
      have hB_ce : μ[B | ℛ n] = B := condExp_of_stronglyMeasurable (ℛ.le n) hB_sm hB_int
      filter_upwards with ω
      simp [hB_ce]
    have hcond_ind : μ[R (n + 1) | ℛ n] =ᵐ[μ] (E n).indicator (μ[r' (n + 1) | ℛ n]) := by
      rw [hR1_eq]
      exact condExp_indicator (hr'_int (n + 1)) (hE_meas n)
    filter_upwards [hcond_add, hcond_ind, hrec' n] with ω hadd hind hrecω
    rw [hadd]
    change μ[R (n + 1) | ℛ n] ω + B ω ≤ S n ω
    rw [hind]
    dsimp only [B, S]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdiff : (E n).indicator (μ[r' (n + 1) | ℛ n]) ω +
        (E n).indicator (a' n) ω - (E n).indicator (z' n) ω ≤ R n ω := by
      by_cases hmem : ω ∈ E n
      · simp only [Set.indicator_of_mem hmem]
        have hEn_le : r' n ω ≤ R n ω := by
          simpa [Set.indicator_of_mem hmem] using hR_ge n ω
        linarith
      · simp only [Set.indicator_of_notMem hmem, add_zero, sub_zero]
        exact hR_nn n ω
    linarith
  have hS0_int_le : ∀ n, ∫ ω, S n ω ∂μ ≤ ∫ ω, S 0 ω ∂μ := by
    intro n
    simpa only [MeasureTheory.setIntegral_univ] using
      hS_super.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  have ha_int_sum : Summable (fun k ↦ ∫ ω, (E k).indicator (a' k) ω ∂μ) := by
    refine summable_of_sum_range_le (c := ∫ ω, S 0 ω ∂μ)
      (fun k ↦ integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ ha'_nn k _) ω) fun n ↦ ?_
    rw [← integral_range_sum (fun k ↦ (E k).indicator (a' k)) n fun k _ ↦ haE_int k]
    refine (integral_mono (haSum_int n) (hS_int n) fun ω ↦ ?_).trans (hS0_int_le n)
    have h1 : 0 ≤ R n ω := hR_nn n ω
    have h2 : 0 ≤ (M : ℝ) - ∑ k ∈ Finset.range n, (E k).indicator (z' k) ω :=
      sub_nonneg.2 (hzE_sum_le n ω)
    dsimp only [S]
    linarith
  have ha_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ (E k).indicator (a' k) ω) :=
    ae_summable_of_nonneg_of_summable_integral haE_int
      (fun k ↦ Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ ha'_nn k _) ω)
      ha_int_sum
  have hS_neg_sub : Submartingale (-S) ℛ μ := hS_super.neg
  have hS_bdd : ⨆ n, eLpNorm ((-S) n) 1 μ < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := ∫ ω, S 0 ω ∂μ))
    change eLpNorm (-(S n)) 1 μ ≤ ENNReal.ofReal (∫ ω, S 0 ω ∂μ)
    rw [eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hS_int n).aestronglyMeasurable]
    have hcongr : ∫⁻ ω, ‖S n ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (S n ω) ∂μ :=
      lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hS_nn n ω)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hS_int n) (Eventually.of_forall (hS_nn n))]
    exact ENNReal.ofReal_le_ofReal (hS0_int_le n)
  have hS_conv : ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n ↦ S n ω) atTop (𝓝 l) := by
    filter_upwards [hS_neg_sub.ae_tendsto_limitProcess hS_bdd] with ω hω
    exact ⟨-(ℛ.limitProcess (-S) μ ω), by simpa using hω.neg⟩
  exact ⟨ha_ae, hS_conv⟩

/-- **Robbins--Siegmund almost-supermartingale lemma (`lemma:A3`):** for adapted nonnegative
sequences `r`, `a`, `z` with `r k` integrable, `∑ k, z k < ∞` almost surely, and
`μ[r (k + 1) | ℛ k] ≤ᵐ[μ] r k - a k + z k`, we have `∑ k, a k < ∞` almost surely and `r k`
converges almost surely to a nonnegative finite limit. -/
theorem robbins_siegmund_almost_supermartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℛ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {r a z : ℕ → Ω → ℝ}
    (hr_adapt : StronglyAdapted ℛ r) (ha_adapt : StronglyAdapted ℛ a)
    (hz_adapt : StronglyAdapted ℛ z) (hr_int : ∀ k, Integrable (r k) μ)
    (hr_nn : ∀ k, 0 ≤ᵐ[μ] r k) (ha_nn : ∀ k, 0 ≤ᵐ[μ] a k) (hz_nn : ∀ k, 0 ≤ᵐ[μ] z k)
    (hz_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ z k ω))
    (hrec : ∀ k, μ[r (k + 1) | ℛ k] ≤ᵐ[μ] fun ω ↦ r k ω - a k ω + z k ω) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω)) ∧
      ∀ᵐ ω ∂μ, ∃ l ≥ 0, Tendsto (fun k ↦ r k ω) atTop (𝓝 l) := by
  let r' : ℕ → Ω → ℝ := fun k ω ↦ max 0 (r k ω)
  let a' : ℕ → Ω → ℝ := fun k ω ↦ max 0 (a k ω)
  let z' : ℕ → Ω → ℝ := fun k ω ↦ max 0 (z k ω)
  have hmax_cont : Continuous (fun x : ℝ ↦ max 0 x) := continuous_const.max continuous_id
  have hr'_adapt : StronglyAdapted ℛ r' := fun k ↦ hmax_cont.comp_stronglyMeasurable (hr_adapt k)
  have ha'_adapt : StronglyAdapted ℛ a' := fun k ↦ hmax_cont.comp_stronglyMeasurable (ha_adapt k)
  have hz'_adapt : StronglyAdapted ℛ z' := fun k ↦ hmax_cont.comp_stronglyMeasurable (hz_adapt k)
  have hr'_ae : ∀ k, r' k =ᵐ[μ] r k := fun k ↦ by
    filter_upwards [hr_nn k] with ω hω
    exact max_eq_right hω
  have ha'_ae : ∀ k, a' k =ᵐ[μ] a k := fun k ↦ by
    filter_upwards [ha_nn k] with ω hω
    exact max_eq_right hω
  have hz'_ae : ∀ k, z' k =ᵐ[μ] z k := fun k ↦ by
    filter_upwards [hz_nn k] with ω hω
    exact max_eq_right hω
  have hr'_int : ∀ k, Integrable (r' k) μ := fun k ↦ (hr_int k).congr (hr'_ae k).symm
  have hrec' : ∀ k, μ[r' (k + 1) | ℛ k] ≤ᵐ[μ] fun ω ↦ r' k ω - a' k ω + z' k ω := by
    intro k
    filter_upwards [condExp_congr_ae (hr'_ae (k + 1)), hrec k, hr'_ae k, ha'_ae k, hz'_ae k] with
      ω hce hle hrω haω hzω
    calc
      μ[r' (k + 1) | ℛ k] ω = μ[r (k + 1) | ℛ k] ω := hce
      _ ≤ r k ω - a k ω + z k ω := hle
      _ = r' k ω - a' k ω + z' k ω := by rw [hrω, haω, hzω]
  have hM_good : ∀ M : ℕ, ∀ᵐ ω ∂μ,
      (∀ k, ∑ j ∈ Finset.range (k + 1), z' j ω ≤ (M : ℝ)) →
      Summable (fun k ↦ a' k ω) ∧ ∃ l ≥ 0, Tendsto (fun k ↦ r' k ω) atTop (𝓝 l) := by
    intro M
    obtain ⟨haE, hS_conv⟩ := robbins_siegmund_truncated hr'_adapt ha'_adapt hz'_adapt hr'_int
      (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ le_max_left _ _) (fun _ _ ↦ le_max_left _ _)
      hrec' M
    filter_upwards [haE, hS_conv, hz_sum, ae_all_iff.2 hz'_ae] with ω hsumE ⟨lS, hlS⟩ hzω hzeq hmem
    have hmemE : ∀ k, ω ∈ {ω' | ∑ j ∈ Finset.range (k + 1), z' j ω' ≤ (M : ℝ)} := hmem
    have ha'_sum : Summable (fun k ↦ a' k ω) :=
      hsumE.congr fun k ↦ Set.indicator_of_mem (hmemE k) _
    have hz'_sum : Summable (fun k ↦ z' k ω) := hzω.congr fun k ↦ (hzeq k).symm
    have hpsum_a : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        ({ω' | ∑ j ∈ Finset.range (k + 1), z' j ω' ≤ (M : ℝ)}).indicator (a' k) ω)
        atTop (𝓝 (∑' k, a' k ω)) := by
      simpa only [Set.indicator_of_mem (hmemE _)] using ha'_sum.hasSum.tendsto_sum_nat
    have hpsum_z : Tendsto (fun n ↦ (M : ℝ) - ∑ k ∈ Finset.range n,
        ({ω' | ∑ j ∈ Finset.range (k + 1), z' j ω' ≤ (M : ℝ)}).indicator (z' k) ω)
        atTop (𝓝 ((M : ℝ) - ∑' k, z' k ω)) := by
      simpa only [Set.indicator_of_mem (hmemE _)] using
        tendsto_const_nhds.sub hz'_sum.hasSum.tendsto_sum_nat
    let l : ℝ := lS - ∑' k, a' k ω - ((M : ℝ) - ∑' k, z' k ω)
    have hR_lim : Tendsto
        (fun n ↦ if n = 0 then r' 0 ω else
          ({ω' | ∑ j ∈ Finset.range (n - 1 + 1), z' j ω' ≤ (M : ℝ)}).indicator (r' n) ω)
        atTop (𝓝 l) := by
      have hsub := (hlS.sub hpsum_a).sub hpsum_z
      refine hsub.congr fun n ↦ ?_
      ring
    have hr'_lim : Tendsto (fun n ↦ r' n ω) atTop (𝓝 l) := by
      refine hR_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      simp [hn0, Set.indicator_of_mem (hmemE (n - 1))]
    have hl_nn : 0 ≤ l := ge_of_tendsto hr'_lim (Eventually.of_forall fun k ↦ le_max_left _ _)
    exact ⟨ha'_sum, l, hl_nn, hr'_lim⟩
  have h_all : ∀ᵐ ω ∂μ,
      Summable (fun k ↦ a k ω) ∧ ∃ l ≥ 0, Tendsto (fun k ↦ r k ω) atTop (𝓝 l) := by
    filter_upwards [ae_all_iff.2 hM_good, hz_sum, ae_all_iff.2 hz'_ae,
      ae_all_iff.2 ha'_ae, ae_all_iff.2 hr'_ae] with ω hM hzω hzeq haeq hreq
    have hz'_sum : Summable (fun k ↦ z' k ω) := hzω.congr fun k ↦ (hzeq k).symm
    obtain ⟨M, hM_ge⟩ := exists_nat_ge (∑' k, z' k ω)
    have hmem : ∀ k, ∑ j ∈ Finset.range (k + 1), z' j ω ≤ (M : ℝ) := fun k ↦
      (hz'_sum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ le_max_left _ _).trans hM_ge
    obtain ⟨ha'_sum, l, hl_nn, hr'_lim⟩ := hM M hmem
    exact ⟨ha'_sum.congr haeq, l, hl_nn, hr'_lim.congr hreq⟩
  exact ⟨h_all.mono fun _ h ↦ h.1, h_all.mono fun _ h ↦ h.2⟩

end AlmostSupermartingale

/-! ### Almost-sure convergence from `L¹`-summability -/

section MeanAlmostSure

/-- If `X k` are integrable real-valued measurable functions on a measure space with
`∑ k, ∫ ω, |X k ω| ∂μ < ∞`, then `X k → 0` almost surely. -/
theorem ae_tendsto_zero_of_summable_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX_int : ∀ k, Integrable (X k) μ)
    (hX_sum : Summable (fun k ↦ ∫ ω, |X k ω| ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 0) := by
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ |X k ω|) :=
    ae_summable_of_nonneg_of_summable_integral
      (fun k ↦ (hX_int k).abs)
      (fun k ↦ Eventually.of_forall fun ω ↦ abs_nonneg (X k ω))
      hX_sum
  filter_upwards [hae_sum] with ω hω
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (by simpa [Real.norm_eq_abs] using hω.tendsto_atTop_zero)

end MeanAlmostSure

/-! ### Opial's weak convergence lemma in Hilbert spaces -/

section OpialConvergence

private lemma hilbert_isCompact_toWeakSpace_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (R : ℝ) :
    IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)) := by
  let e := InnerProductSpace.toDual ℝ H
  let g : WeakDual ℝ H → WeakSpace ℝ H :=
    fun ψ ↦ toWeakSpace ℝ H (e.symm (WeakDual.toStrongDual ψ))
  have hg_cont : Continuous g := by
    refine WeakBilin.continuous_of_continuous_eval (B := (topDualPairing ℝ H).flip) fun ℓ ↦ ?_
    have heq : (fun ψ : WeakDual ℝ H ↦ (topDualPairing ℝ H).flip (g ψ) ℓ) =
        fun ψ : WeakDual ℝ H ↦ ψ (e.symm ℓ) := by
      ext ψ
      change ℓ (e.symm (WeakDual.toStrongDual ψ)) = ψ (e.symm ℓ)
      conv_lhs => rw [← e.apply_symm_apply ℓ]
      change (e (e.symm ℓ)) (e.symm (WeakDual.toStrongDual ψ)) = ψ (e.symm ℓ)
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [heq]
    exact WeakDual.eval_continuous (e.symm ℓ)
  have himg : toWeakSpace ℝ H '' Metric.closedBall (0 : H) R =
      g '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨StrongDual.toWeakDual (e x), ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hx
      · simp [g, StrongDual.toStrongDual_toWeakDual]
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨e.symm (WeakDual.toStrongDual ψ), ?_, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map] using hψ
  have hcomp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) := by
    rw [himg]
    exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R).image hg_cont
  rwa [hcomp.isClosed.closure_eq]

private lemma hilbert_opial_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : ℕ → H} {z y : H} {r₁ r₂ : ℝ}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hne : z ≠ y) (hz : Tendsto (fun n ↦ ‖u n - z‖) atTop (𝓝 r₁))
    (hy : Tendsto (fun n ↦ ‖u n - y‖) atTop (𝓝 r₂)) : r₁ < r₂ := by
  let ℓ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (z - y)
  have hℓ : Tendsto (fun n ↦ ℓ (u n)) atTop (𝓝 (ℓ z)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw ℓ
  have hinner : Tendsto (fun n ↦ ⟪u n - z, z - y⟫_ℝ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ ℓ (u n) - ℓ z) atTop (𝓝 0) := by
      simpa using hℓ.sub_const (ℓ z)
    refine hsub.congr fun n ↦ ?_
    rw [real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := z - y) (y := u n - z), map_sub]
  have hsq1 : Tendsto (fun n ↦ ‖u n - z‖ ^ 2 + 2 * ⟪u n - z, z - y⟫_ℝ + ‖z - y‖ ^ 2)
      atTop (𝓝 (r₁ ^ 2 + ‖z - y‖ ^ 2)) := by
    have hlim : Tendsto (fun n ↦ ‖u n - z‖ ^ 2 + 2 * ⟪u n - z, z - y⟫_ℝ + ‖z - y‖ ^ 2)
        atTop (𝓝 (r₁ ^ 2 + 2 * 0 + ‖z - y‖ ^ 2)) :=
      ((hz.pow 2).add (hinner.const_mul 2)).add tendsto_const_nhds
    simpa using hlim
  have hsq2 : Tendsto (fun n ↦ ‖u n - y‖ ^ 2) atTop (𝓝 (r₂ ^ 2)) := hy.pow 2
  have hsq_eq : (fun n ↦ ‖u n - y‖ ^ 2) =
      fun n ↦ ‖u n - z‖ ^ 2 + 2 * ⟪u n - z, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
    ext n
    have h := norm_add_sq_real (u n - z) (z - y)
    rwa [show (u n - z) + (z - y) = u n - y by abel] at h
  rw [hsq_eq] at hsq2
  have heq : r₂ ^ 2 = r₁ ^ 2 + ‖z - y‖ ^ 2 := tendsto_nhds_unique hsq2 hsq1
  have hpos : 0 < ‖z - y‖ ^ 2 := sq_pos_iff.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  have hr1_nn : 0 ≤ r₁ := ge_of_tendsto hz (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hr2_nn : 0 ≤ r₂ := ge_of_tendsto hy (Eventually.of_forall fun _ ↦ norm_nonneg _)
  nlinarith

/-- **Opial's lemma** on an arbitrary complete real inner product space: if `S` is nonempty,
every weak sequential cluster point of `x` belongs to `S`, and `lim_k ‖x k - z‖` exists for
every `z ∈ S`, then `x` converges weakly to some `xStar ∈ S`. -/
theorem tendsto_weak_of_opial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hcluster : ∀ (z : H) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S)
    (hlim : ∀ z ∈ S, ∃ r : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 r)) :
    ∃ xStar ∈ S, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨r₀, hr₀⟩ := hlim z₀ hz₀
  obtain ⟨R₀, hR₀⟩ := hr₀.bddAbove_range
  let R : ℝ := R₀ + ‖z₀‖
  have hx_mem : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : H) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk : ‖x k - z₀‖ ≤ R₀ := hR₀ ⟨k, rfl⟩
    calc
      ‖x k‖ = ‖(x k - z₀) + z₀‖ := by simp
      _ ≤ ‖x k - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)) :=
    hilbert_isCompact_toWeakSpace_closedBall R
  obtain ⟨xStar, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hx_mem
  have hxStar : xStar ∈ S := hcluster xStar φ hφ_mono hφ_lim
  have huniq : ∀ (y : H) (ψ : ℕ → ℕ), StrictMono ψ →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (ψ n))) atTop (𝓝 (toWeakSpace ℝ H y)) →
      y = xStar := by
    intro y ψ hψ_mono hψ_lim
    have hy : y ∈ S := hcluster y ψ hψ_mono hψ_lim
    by_contra hy_ne
    obtain ⟨r₁, hr₁⟩ := hlim xStar hxStar
    obtain ⟨r₂, hr₂⟩ := hlim y hy
    have hr12 : r₁ < r₂ := hilbert_opial_lt hφ_lim (Ne.symm hy_ne)
      (hr₁.comp hφ_mono.tendsto_atTop) (hr₂.comp hφ_mono.tendsto_atTop)
    have hr21 : r₂ < r₁ := hilbert_opial_lt hψ_lim hy_ne
      (hr₂.comp hψ_mono.tendsto_atTop) (hr₁.comp hψ_mono.tendsto_atTop)
    exact lt_asymm hr12 hr21
  refine ⟨xStar, hxStar, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun ℓ ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ dist (ℓ (x k)) (ℓ xStar) :=
    Filter.frequently_atTop.2 hfreq
  obtain ⟨χ, hχ_mono, hχ_dist⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨y, ψ, hψ_mono, hψ_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (fun n ↦ hx_mem (χ n))
  have hy_eq : y = xStar := huniq y (χ ∘ ψ) (hχ_mono.comp hψ_mono) hψ_lim
  subst hy_eq
  have hℓ_lim : Tendsto (fun m ↦ ℓ (x (χ (ψ m)))) atTop (𝓝 (ℓ y)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hψ_lim ℓ
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hℓ_lim) ε hε
  have hlt := hM M (le_refl M)
  exact not_lt_of_ge (hχ_dist (ψ M)) hlt

end OpialConvergence

end Papers.arxiv_2509_19561
