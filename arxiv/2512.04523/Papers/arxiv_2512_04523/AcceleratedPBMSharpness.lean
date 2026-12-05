module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.AHPEEstimateSeq

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sharpness Counterexamples for Accelerated PBM (`thm:A-PBM`)

Explicit quadratic counterexample and universal regime-necessity theorems under standard Lean
axioms showing why Theorem `thm:A-PBM` (`eq:PBM-acceleration` and `eq:PBM-acceleration-complexity`)
in Feng-Yi Liao, Thomas Madden, and Yang Zheng, *An accelerated proximal bundle method for convex
optimization* (`arXiv:2512.04523v2`) requires its $\beta$ lower bound
($\beta \ge (c + 2\sqrt{c} + 2)/(c + 2\sqrt{c} + 3) = 5/6$ at $c = 1$, $\rho = M$) rather than
holding for all $\beta \in (0, 1)$, failing at $\beta = 3 / 5 \in (1 / 2, 5 / 6)$ with
$M = \rho = 1$.

## Main declarations

* `Papers.«arxiv-2512.04523».intermediate_beta_accelerated_pbm_counterexample`:
  explicit `IsAcceleratedPBMSeq` trajectory on `f x = (1 / 2) * x ^ 2` with `M = ρ = 1` and
  `β = 3 / 5 ∈ (1 / 2, 5 / 6)` whose objective gap `f (x k) - optVal f` grows unboundedly.
* `Papers.«arxiv-2512.04523».not_forall_beta_accelerated_pbm_convergence`:
  universal sharpness negation for `eq:PBM-acceleration` over unrestricted `β ∈ (0, 1)`.
* `Papers.«arxiv-2512.04523».not_forall_beta_accelerated_pbm_complexity`:
  universal sharpness negation for `eq:PBM-acceleration-complexity` over unrestricted `β ∈ (0, 1)`.
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section AcceleratedPBMSharpness

private abbrev quadFn (x : ℝ) : ℝ := (1 / 2) * x ^ 2

private lemma quadFn_eq_half_norm_sq : (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = quadFn := by
  ext x; rw [Real.norm_eq_abs, sq_abs]

private lemma quadFn_convex : ConvexOn ℝ univ quadFn := by
  rw [← quadFn_eq_half_norm_sq]
  exact convexOn_half_mul_norm_sq (E := ℝ) (M := 1) zero_le_one

private lemma quadFn_hasLipschitzGrad : TauCeti.HasLipschitzGrad 1 quadFn (fun x : ℝ ↦ x) := by
  have hg : (fun x : ℝ ↦ (1 : ℝ) • x) = fun x : ℝ ↦ x := by ext x; rw [one_smul]
  rw [← quadFn_eq_half_norm_sq, ← hg]
  exact hasLipschitzGrad_half_mul_norm_sq (E := ℝ) (M := 1) zero_le_one

private lemma quad_grad_mem (z : ℝ) : z ∈ realSubdiff quadFn z :=
  grad_mem_realSubdiff_of_convexOn quadFn_convex quadFn_hasLipschitzGrad z

private lemma convexOn_affineSub (a b : ℝ) : ConvexOn ℝ univ (fun y : ℝ ↦ a * y - b) :=
  ⟨convex_univ, fun _ _ _ _ s t _ _ hst ↦ by
    simp only [smul_eq_mul]; nlinarith [show (s + t - 1) * b = 0 by rw [hst]; ring]⟩

private def quadTailStep (yₖ zInit : ℝ) (fInit : ℝ → ℝ) : ℕ → ℝ × (ℝ → ℝ)
  | 0 => (twoCutModelMin quadFn fInit 1 yₖ zInit zInit, twoCutModel quadFn fInit 1 yₖ zInit zInit)
  | n + 1 =>
    let st := quadTailStep yₖ zInit fInit n
    (twoCutModelMin quadFn st.2 1 yₖ st.1 st.1, twoCutModel quadFn st.2 1 yₖ st.1 st.1)

private lemma quadTailStep_props (yₖ zInit : ℝ) (fInit : ℝ → ℝ) (hc : ConvexOn ℝ univ fInit)
    (hm : IsProxSubproblemMinimizer fInit 1 yₖ zInit) (hl : ∀ y : ℝ, fInit y ≤ quadFn y)
    (n : ℕ) :
    ConvexOn ℝ univ (quadTailStep yₖ zInit fInit n).2 ∧
    IsProxSubproblemMinimizer (quadTailStep yₖ zInit fInit n).2 1 yₖ
      (quadTailStep yₖ zInit fInit n).1 ∧
    (∀ y : ℝ, (quadTailStep yₖ zInit fInit n).2 y ≤ quadFn y) := by
  have step {z : ℝ} {φ : ℝ → ℝ} (hc' : ConvexOn ℝ univ φ)
      (hm' : IsProxSubproblemMinimizer φ 1 yₖ z) (hl' : ∀ y : ℝ, φ y ≤ quadFn y) :
      ConvexOn ℝ univ (twoCutModel quadFn φ 1 yₖ z z) ∧
      IsProxSubproblemMinimizer (twoCutModel quadFn φ 1 yₖ z z) 1 yₖ
        (twoCutModelMin quadFn φ 1 yₖ z z) ∧
      (∀ y : ℝ, twoCutModel quadFn φ 1 yₖ z z y ≤ quadFn y) := by
    refine ⟨convexOn_twoCutModel quadFn φ 1 yₖ z z,
      isProxSubproblemMinimizer_twoCutModelMin quadFn φ zero_lt_one yₖ z z, fun y ↦ ?_⟩
    simp only [twoCutModel_def]
    have hs := (isProxSubproblemMinimizer_iff_mem_realSubdiff hc' zero_lt_one).mp hm'
    exact max_le (mem_realSubdiff_iff.mp (quad_grad_mem z) y)
      ((mem_realSubdiff_iff.mp hs y).trans (hl' y))
  induction n with
  | zero => exact step hc hm hl
  | succ _ ih => exact step ih.1 ih.2.1 ih.2.2

private lemma proxDescent_quad_one_tenth (yₖ : ℝ) :
    IsProxDescentOutput quadFn (3 / 5) 1 yₖ ((1 / 10) * yₖ) 0 := by
  let z₁ : ℝ := (1 / 10) * yₖ
  let f₀ : ℝ → ℝ := fun y ↦ max (yₖ * y - yₖ ^ 2 / 2) ((9 / 10 * yₖ) * y - 81 / 200 * yₖ ^ 2)
  have hconv0 : ConvexOn ℝ univ f₀ :=
    (convexOn_affineSub yₖ (yₖ ^ 2 / 2)).sup (convexOn_affineSub (9 / 10 * yₖ) (81 / 200 * yₖ ^ 2))
  have hlow0 : ∀ y : ℝ, f₀ y ≤ quadFn y := fun y ↦ max_le
    (by dsimp [quadFn]; nlinarith [sq_nonneg (y - yₖ)])
    (by dsimp [quadFn]; nlinarith [sq_nonneg (y - 9 / 10 * yₖ)])
  have hmax : yₖ * z₁ - yₖ ^ 2 / 2 ≤ (9 / 10 * yₖ) * z₁ - 81 / 200 * yₖ ^ 2 := by
    dsimp [z₁]; nlinarith [sq_nonneg yₖ]
  have hmin0 : IsProxSubproblemMinimizer f₀ 1 yₖ z₁ := by
    rw [isProxSubproblemMinimizer_iff]; intro y
    have hm : (9 / 10 * yₖ) * y - 81 / 200 * yₖ ^ 2 ≤ f₀ y := le_max_right _ _
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show f₀ z₁ = (9 / 10 * yₖ) * z₁ - 81 / 200 * yₖ ^ 2 from max_eq_right hmax]
    dsimp [z₁] at hm ⊢; nlinarith [sq_nonneg (y - 1 / 10 * yₖ)]
  let zSeq : ℕ → ℝ | 0 => yₖ | 1 => z₁ | n + 2 => (quadTailStep yₖ z₁ f₀ n).1
  let fSeq : ℕ → ℝ → ℝ | 0 => f₀ | n + 1 => (quadTailStep yₖ z₁ f₀ n).2
  have ht := quadTailStep_props yₖ z₁ f₀ hconv0 hmin0 hlow0
  refine ⟨zSeq, fSeq, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_, rfl⟩
  · intro j; cases j <;> first | exact hconv0 | exact (ht _).1
  · intro j; cases j <;> first | exact hmin0 | exact (ht _).2.1
  · intro j y; cases j <;> first | exact hlow0 y | exact (ht _).2.2 y
  · intro j; cases j with
    | zero => exact ⟨yₖ, quad_grad_mem yₖ, fun y ↦ by
        simp only [fSeq, zSeq, f₀, quadFn, RCLike.inner_apply, conj_trivial]
        exact (le_of_eq (by ring)).trans (le_max_left _ _)⟩
    | succ n =>
      refine ⟨zSeq (n + 1), quad_grad_mem (zSeq (n + 1)), fun y ↦ ?_⟩
      cases n <;> (simp only [fSeq, quadTailStep, twoCutModel_def]; exact le_max_left _ _)
  · intro j y; cases j <;>
      (simp only [fSeq, zSeq, quadTailStep, twoCutModel_def]; exact le_max_right _ _)
  · rw [satisfiesDescentTest_iff]; simp only [fSeq, zSeq, quadFn, f₀, max_eq_right hmax]
    dsimp [z₁]; nlinarith [sq_nonneg yₖ]

private lemma proxDescent_quad_nineteen_twentyfifths {yₖ : ℝ} (hyk : yₖ ≠ 0) :
    IsProxDescentOutput quadFn (3 / 5) 1 yₖ ((19 / 25) * yₖ) 1 := by
  let z₁ : ℝ := (19 / 100) * yₖ; let z₂ : ℝ := (19 / 25) * yₖ
  let f₀ : ℝ → ℝ :=
    fun y ↦ max (yₖ * y - yₖ ^ 2 / 2) ((-31 / 50 * yₖ) * y - 961 / 5000 * yₖ ^ 2)
  let lbar₀ : ℝ → ℝ := fun y ↦ (81 / 100 * yₖ) * y - 4639 / 10000 * yₖ ^ 2
  let l₁ : ℝ → ℝ := fun y ↦ (19 / 100 * yₖ) * y - 361 / 20000 * yₖ ^ 2
  let l₂ : ℝ → ℝ := fun y ↦ (6 / 25 * yₖ) * y - 18 / 625 * yₖ ^ 2
  let f₁ : ℝ → ℝ := fun y ↦ max (lbar₀ y) (max (l₁ y) (l₂ y))
  have hconv0 : ConvexOn ℝ univ f₀ := (convexOn_affineSub yₖ (yₖ ^ 2 / 2)).sup
    (convexOn_affineSub (-31 / 50 * yₖ) (961 / 5000 * yₖ ^ 2))
  have hconv1 : ConvexOn ℝ univ f₁ :=
    (convexOn_affineSub (81 / 100 * yₖ) (4639 / 10000 * yₖ ^ 2)).sup
    ((convexOn_affineSub (19 / 100 * yₖ) (361 / 20000 * yₖ ^ 2)).sup
      (convexOn_affineSub (6 / 25 * yₖ) (18 / 625 * yₖ ^ 2)))
  have hlow0 : ∀ y, f₀ y ≤ quadFn y := fun y ↦ max_le
    (by dsimp [quadFn]; nlinarith [sq_nonneg (y - yₖ)])
    (by dsimp [quadFn]; nlinarith [sq_nonneg (y + 31 / 50 * yₖ)])
  have hlow1 : ∀ y, f₁ y ≤ quadFn y := fun y ↦ max_le
    (by dsimp [lbar₀, quadFn]; nlinarith [sq_nonneg (y - 81 / 100 * yₖ), sq_nonneg yₖ])
    (max_le (by dsimp [l₁, quadFn]; nlinarith [sq_nonneg (y - 19 / 100 * yₖ)])
      (by dsimp [l₂, quadFn]; nlinarith [sq_nonneg (y - 6 / 25 * yₖ)]))
  have hmax : yₖ * z₁ - yₖ ^ 2 / 2 = (-31 / 50 * yₖ) * z₁ - 961 / 5000 * yₖ ^ 2 := by
    dsimp [z₁]; ring
  have hmin0 : IsProxSubproblemMinimizer f₀ 1 yₖ z₁ := by
    rw [isProxSubproblemMinimizer_iff]; intro y
    have h1 := le_max_left (yₖ * y - yₖ ^ 2 / 2) ((-31 / 50 * yₖ) * y - 961 / 5000 * yₖ ^ 2)
    have h2 := le_max_right (yₖ * y - yₖ ^ 2 / 2) ((-31 / 50 * yₖ) * y - 961 / 5000 * yₖ ^ 2)
    have hcomb : (-31 / 100) * yₖ ^ 2 + (81 / 100 * yₖ) * (y - z₁) ≤ f₀ y := by
      have hid : (-31 / 100) * yₖ ^ 2 + (81 / 100 * yₖ) * (y - z₁) = (143 / 162) *
          (yₖ * y - yₖ ^ 2 / 2) + (19 / 162) * ((-31 / 50 * yₖ) * y - 961 / 5000 * yₖ ^ 2) := by
        dsimp [z₁]; ring
      dsimp only [f₀] at h1 h2 ⊢; linarith
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show f₀ z₁ = yₖ * z₁ - yₖ ^ 2 / 2 from max_eq_left hmax.ge]
    dsimp [z₁] at hcomb ⊢; nlinarith [sq_nonneg (y - 19 / 100 * yₖ)]
  have hf1_z2 : f₁ z₂ = l₂ z₂ := by
    have h12 : max (l₁ z₂) (l₂ z₂) = l₂ z₂ :=
      max_eq_right (by dsimp [l₁, l₂, z₂]; nlinarith [sq_nonneg yₖ])
    dsimp [f₁]; rw [h12, max_eq_right (by dsimp [lbar₀, l₂, z₂]; nlinarith [sq_nonneg yₖ])]
  have hmin1 : IsProxSubproblemMinimizer f₁ 1 yₖ z₂ := by
    rw [isProxSubproblemMinimizer_iff]; intro y
    have hm : l₂ y ≤ f₁ y := (le_max_right _ _).trans (le_max_right _ _)
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hf1_z2]; dsimp [l₂, z₂] at hm ⊢; nlinarith [sq_nonneg (y - 19 / 25 * yₖ)]
  let zSeq : ℕ → ℝ | 0 => yₖ | 1 => z₁ | 2 => z₂ | n + 3 => (quadTailStep yₖ z₂ f₁ n).1
  let fSeq : ℕ → ℝ → ℝ | 0 => f₀ | 1 => f₁ | n + 2 => (quadTailStep yₖ z₂ f₁ n).2
  have ht := quadTailStep_props yₖ z₂ f₁ hconv1 hmin1 hlow1
  refine ⟨zSeq, fSeq, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, fun j hj ↦ ?_, ?_, rfl⟩
  · intro j; rcases j with _ | _ | n <;> first | exact hconv0 | exact hconv1 | exact (ht _).1
  · intro j; rcases j with _ | _ | n <;> first | exact hmin0 | exact hmin1 | exact (ht _).2.1
  · intro j y; rcases j with _ | _ | n <;> first
      | exact hlow0 y | exact hlow1 y | exact (ht _).2.2 y
  · intro j; rcases j with _ | _ | n
    · exact ⟨yₖ, quad_grad_mem yₖ, fun y ↦ by
        simp only [fSeq, zSeq, f₀, quadFn, RCLike.inner_apply, conj_trivial]
        exact (le_of_eq (by ring)).trans (le_max_left _ _)⟩
    · exact ⟨z₁, quad_grad_mem z₁, fun y ↦ by
        simp only [fSeq, zSeq, f₁, quadFn, RCLike.inner_apply, conj_trivial]
        have hle : 1 / 2 * z₁ ^ 2 + (y - z₁) * z₁ = l₁ y := by dsimp [z₁, l₁]; ring
        exact hle.le.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · refine ⟨zSeq (n + 2), quad_grad_mem (zSeq (n + 2)), fun y ↦ ?_⟩
      cases n <;> (simp only [fSeq, quadTailStep, twoCutModel_def]; exact le_max_left _ _)
  · intro j y; rcases j with _ | _ | n
    · simp only [fSeq, zSeq, f₀, f₁, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        max_eq_left hmax.ge]
      exact (le_of_eq (by dsimp [z₁, lbar₀]; ring)).trans (le_max_left _ _)
    · simp only [fSeq, zSeq, quadTailStep, twoCutModel_def]; exact le_max_right _ _
    · simp only [fSeq, zSeq, quadTailStep, twoCutModel_def]; exact le_max_right _ _
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [satisfiesDescentTest_iff]; simp only [fSeq, zSeq, quadFn, f₀, max_eq_left hmax.ge]
    have := sq_pos_iff.mpr hyk; dsimp [z₁]; nlinarith
  · rw [satisfiesDescentTest_iff]; simp only [fSeq, zSeq, quadFn, hf1_z2]
    dsimp only [l₂, z₂]; nlinarith [sq_nonneg yₖ]

private lemma ahpeStepA_mono {i j : ℕ} (hij : i ≤ j) : ahpeStepA i ≤ ahpeStepA j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_; rw [ahpeStepA_def, ahpeStepA_def]
    linarith [Real.sqrt_le_sqrt (by rw [ahpeCumA_succ]; linarith [ahpeStepA_pos m] :
      1 + 4 * ahpeCumA m ≤ 1 + 4 * ahpeCumA (m + 1))]

private lemma ahpeStepA_le_add_one (k : ℕ) : ahpeStepA k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ahpeStepA_def, ahpeCumA_succ_eq_sq]
    have hsq := pow_le_pow_left₀ (ahpeStepA_pos k).le ih 2
    have hsqrt : Real.sqrt (1 + 4 * ahpeStepA k ^ 2) ≤ 2 * (k : ℝ) + 3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    push_cast; linarith

private def pWeight (k : ℕ) : ℝ := Real.sqrt (ahpeCumA k) / ahpeStepA k
private lemma pWeight_nonneg (k : ℕ) : 0 ≤ pWeight k :=
  div_nonneg (Real.sqrt_nonneg _) (ahpeStepA_pos k).le
private lemma pWeight_le_one (k : ℕ) : pWeight k ≤ 1 := by
  rw [pWeight, div_le_one (ahpeStepA_pos k)]
  refine Real.sqrt_le_iff.mpr ⟨(ahpeStepA_pos k).le, ?_⟩
  rw [← ahpeCumA_succ_eq_sq, ahpeCumA_succ]; linarith [ahpeStepA_pos k]
private lemma pWeight_sq (k : ℕ) : pWeight k ^ 2 = 1 - (ahpeStepA k)⁻¹ := by
  have ha : ahpeStepA k ≠ 0 := (ahpeStepA_pos k).ne'
  have hA : ahpeCumA k = ahpeStepA k ^ 2 - ahpeStepA k := by
    linarith [ahpeCumA_succ k, ahpeCumA_succ_eq_sq k]
  rw [pWeight, div_pow, Real.sq_sqrt (ahpeCumA_nonneg k), hA]; field_simp [ha]
private lemma pWeight_mono {i j : ℕ} (hij : i ≤ j) : pWeight i ≤ pWeight j := by
  have hinv := inv_anti₀ (ahpeStepA_pos i) (ahpeStepA_mono hij)
  have hsq : pWeight i ^ 2 ≤ pWeight j ^ 2 := by rw [pWeight_sq, pWeight_sq]; linarith
  nlinarith [pWeight_nonneg i, pWeight_nonneg j]
private lemma pWeight_ge_618 {k : ℕ} (hk : 1 ≤ k) : 618 / 1000 ≤ pWeight k := by
  have hA1 : ahpeCumA 1 = 1 := by simp
  have hs : 2236 / 1000 ≤ Real.sqrt (1 + 4 * ahpeCumA 1) :=
    Real.le_sqrt_of_sq_le (by rw [hA1]; norm_num)
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1618 / 1000)
    (by rw [ahpeStepA_def]; linarith : 1618 / 1000 ≤ ahpeStepA 1)
  have hsq : (618 / 1000 : ℝ) ^ 2 ≤ pWeight 1 ^ 2 := by
    rw [pWeight_sq]; linarith [show (618 / 1000 : ℝ) ^ 2 ≤ 1 - (1618 / 1000 : ℝ)⁻¹ by norm_num]
  exact (by nlinarith [pWeight_nonneg 1] : 618 / 1000 ≤ pWeight 1).trans (pWeight_mono hk)
private lemma pWeight_ge_99 {k : ℕ} (hk : 100 ≤ k) : 99 / 100 ≤ pWeight k := by
  have hstep : (101 / 2 : ℝ) ≤ ahpeStepA k := by
    have h := half_mul_le_sqrt_ahpeCumA (k + 1)
    rw [ahpeCumA_succ_eq_sq, Real.sqrt_sq (ahpeStepA_pos k).le] at h
    have hk_cast : (101 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 101 ≤ k + 1)
    linarith
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 101 / 2) hstep
  have hsq : (99 / 100 : ℝ) ^ 2 ≤ pWeight k ^ 2 := by
    rw [pWeight_sq]; linarith [show (99 / 100 : ℝ) ^ 2 ≤ 1 - (101 / 2 : ℝ)⁻¹ by norm_num]
  nlinarith [pWeight_nonneg k]
private lemma pWeight_mem_global {j : ℕ} (hj : 1 ≤ j) :
    618 / 1000 ≤ pWeight j ∧ pWeight j ≤ 1 := ⟨pWeight_ge_618 hj, pWeight_le_one _⟩
private def p₀Val (m : ℕ) : ℝ := if m = 0 then 618 / 1000 else pWeight (4 * m)
private lemma p₀Val_mem (m : ℕ) : 618 / 1000 ≤ p₀Val m ∧ p₀Val m ≤ 1 := by
  by_cases hm : m = 0
  · simp only [p₀Val, hm, ↓reduceIte]; norm_num
  · simp only [p₀Val, hm, ↓reduceIte]; exact pWeight_mem_global (by omega)

private abbrev Mat2 := ℝ × ℝ × ℝ × ℝ
private def stepMat (c p : ℝ) : Mat2 := (c * p, c, -(1 - c) * p, c)
private def matVec (M : Mat2) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)
private def matMul (B A : Mat2) : Mat2 :=
  (B.1 * A.1 + B.2.1 * A.2.2.1, B.1 * A.2.1 + B.2.1 * A.2.2.2,
   B.2.2.1 * A.1 + B.2.2.2 * A.2.2.1, B.2.2.1 * A.2.1 + B.2.2.2 * A.2.2.2)

private lemma matVec_matMul (B A : Mat2) (v : ℝ × ℝ) :
    matVec (matMul B A) v = matVec B (matVec A v) := by
  simp only [matVec, matMul, Prod.mk.injEq]; constructor <;> ring

private def InMatBox (lo hi X : Mat2) : Prop :=
  lo.1 ≤ X.1 ∧ X.1 ≤ hi.1 ∧ lo.2.1 ≤ X.2.1 ∧ X.2.1 ≤ hi.2.1 ∧
  lo.2.2.1 ≤ X.2.2.1 ∧ X.2.2.1 ≤ hi.2.2.1 ∧ lo.2.2.2 ≤ X.2.2.2 ∧ X.2.2.2 ≤ hi.2.2.2

private def step4Mat (c0 c1 c2 c3 p0 p1 p2 p3 : ℝ) : Mat2 :=
  matMul (stepMat c3 p3) (matMul (stepMat c2 p2) (matMul (stepMat c1 p1) (stepMat c0 p0)))

private lemma step4Mat_bounds {c0 c1 c2 c3 p0 p1 p2 p3 : ℝ} (lo hi : ℝ) (loBox hiBox : Mat2)
    (hp0 : lo ≤ p0 ∧ p0 ≤ hi) (hp1 : lo ≤ p1 ∧ p1 ≤ hi)
    (hp2 : lo ≤ p2 ∧ p2 ≤ hi) (hp3 : lo ≤ p3 ∧ p3 ≤ hi)
    (hc : ∀ b0 b1 b2 b3 : Bool, InMatBox loBox hiBox (step4Mat c0 c1 c2 c3
      (if b0 then lo else hi) (if b1 then lo else hi) (if b2 then lo else hi)
      (if b3 then lo else hi))) :
    InMatBox loBox hiBox (step4Mat c0 c1 c2 c3 p0 p1 p2 p3) := by
  have am {a b m M t : ℝ} (hlt : lo ≤ t) (hut : t ≤ hi) (hlo : m ≤ a * lo + b ∧ a * lo + b ≤ M)
      (hhi : m ≤ a * hi + b ∧ a * hi + b ≤ M) : m ≤ a * t + b ∧ a * t + b ≤ M := by
    rcases le_total a 0 with ha | ha <;> constructor <;> nlinarith
  have amb {A B : Mat2} {M : ℝ → Mat2} {t : ℝ}
      (hM : ∀ s, M s = (A.1 * s + B.1, A.2.1 * s + B.2.1, A.2.2.1 * s + B.2.2.1,
        A.2.2.2 * s + B.2.2.2)) (hlt : lo ≤ t) (hut : t ≤ hi)
      (hlo : InMatBox loBox hiBox (M lo)) (hhi : InMatBox loBox hiBox (M hi)) :
      InMatBox loBox hiBox (M t) := by
    have hlo' := hlo; have hhi' := hhi
    rw [InMatBox, hM lo] at hlo'; rw [InMatBox, hM hi] at hhi'; rw [InMatBox, hM t]
    have c1 := am hlt hut ⟨hlo'.1, hlo'.2.1⟩ ⟨hhi'.1, hhi'.2.1⟩
    have c2 := am hlt hut ⟨hlo'.2.2.1, hlo'.2.2.2.1⟩ ⟨hhi'.2.2.1, hhi'.2.2.2.1⟩
    have c3 := am hlt hut ⟨hlo'.2.2.2.2.1, hlo'.2.2.2.2.2.1⟩ ⟨hhi'.2.2.2.2.1, hhi'.2.2.2.2.2.1⟩
    have c4 := am hlt hut ⟨hlo'.2.2.2.2.2.2.1, hlo'.2.2.2.2.2.2.2⟩
      ⟨hhi'.2.2.2.2.2.2.1, hhi'.2.2.2.2.2.2.2⟩
    exact ⟨c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2⟩
  let S := stepMat; let M := matMul; let F := step4Mat c0 c1 c2 c3
  let e : Bool → ℝ := fun b ↦ if b then lo else hi
  have s2 (b0 b1 b2 : Bool) : InMatBox loBox hiBox (F (e b0) (e b1) (e b2) p3) :=
    amb (M := fun t ↦ F (e b0) (e b1) (e b2) t)
      (A := M (c3, 0, -(1 - c3), 0) (M (S c2 (e b2)) (M (S c1 (e b1)) (S c0 (e b0)))))
      (B := M (0, c3, 0, c3) (M (S c2 (e b2)) (M (S c1 (e b1)) (S c0 (e b0)))))
      (fun t ↦ by simp only [F, step4Mat, M, S, matMul, stepMat, Prod.mk.injEq]; exact ⟨by ring,
        by ring, by ring, by ring⟩) hp3.1 hp3.2 (hc b0 b1 b2 true) (hc b0 b1 b2 false)
  have s1 (b0 b1 : Bool) : InMatBox loBox hiBox (F (e b0) (e b1) p2 p3) :=
    amb (M := fun t ↦ F (e b0) (e b1) t p3)
      (A := M (S c3 p3) (M (c2, 0, -(1 - c2), 0) (M (S c1 (e b1)) (S c0 (e b0)))))
      (B := M (S c3 p3) (M (0, c2, 0, c2) (M (S c1 (e b1)) (S c0 (e b0)))))
      (fun t ↦ by simp only [F, step4Mat, M, S, matMul, stepMat, Prod.mk.injEq]; exact ⟨by ring,
        by ring, by ring, by ring⟩) hp2.1 hp2.2 (s2 b0 b1 true) (s2 b0 b1 false)
  have s0 (b0 : Bool) : InMatBox loBox hiBox (F (e b0) p1 p2 p3) :=
    amb (M := fun t ↦ F (e b0) t p2 p3)
      (A := M (S c3 p3) (M (S c2 p2) (M (c1, 0, -(1 - c1), 0) (S c0 (e b0)))))
      (B := M (S c3 p3) (M (S c2 p2) (M (0, c1, 0, c1) (S c0 (e b0)))))
      (fun t ↦ by simp only [F, step4Mat, M, S, matMul, stepMat, Prod.mk.injEq]; exact ⟨by ring,
        by ring, by ring, by ring⟩) hp1.1 hp1.2 (s1 b0 true) (s1 b0 false)
  exact amb (M := fun t ↦ F t p1 p2 p3)
    (A := M (S c3 p3) (M (S c2 p2) (M (S c1 p1) (c0, 0, -(1 - c0), 0))))
    (B := M (S c3 p3) (M (S c2 p2) (M (S c1 p1) (0, c0, 0, c0))))
    (fun t ↦ by simp only [F, step4Mat, M, S, matMul, stepMat, Prod.mk.injEq]; exact ⟨by ring,
      by ring, by ring, by ring⟩) hp0.1 hp0.2 (s0 true) (s0 false)

private lemma matVec_cone_of_inMatBox {a1 a2 a3 l4 b4 r u v u' v' : ℝ}
    (hb4 : 0 ≤ b4) {X : Mat2}
    (hbox : InMatBox (-a1, -a2, -a3, l4) (a1, a2, a3, -b4) X)
    (huv : (u', v') = matVec X (u, v)) (hcone : |u| ≤ r * |v|) :
    |u'| ≤ (a1 * r + a2) * |v| ∧ (b4 - a3 * r) * |v| ≤ |v'| := by
  rcases hbox with ⟨h1l, h1u, h2l, h2u, h3l, h3u, _, h4u⟩
  have hu_eq : u' = X.1 * u + X.2.1 * v := (congrArg Prod.fst huv).trans (by simp [matVec])
  have hv_eq : v' = X.2.2.1 * u + X.2.2.2 * v := (congrArg Prod.snd huv).trans (by simp [matVec])
  have hX1 := abs_le.mpr ⟨h1l, h1u⟩; have hX2 := abs_le.mpr ⟨h2l, h2u⟩
  have hX3 := abs_le.mpr ⟨h3l, h3u⟩
  have hX4 : b4 ≤ |X.2.2.2| := by rw [abs_of_nonpos (by linarith)]; linarith
  refine ⟨?_, ?_⟩
  · rw [hu_eq]
    calc |X.1 * u + X.2.1 * v| ≤ |X.1| * |u| + |X.2.1| * |v| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ a1 * (r * |v|) + a2 * |v| := add_le_add
          (mul_le_mul hX1 hcone (abs_nonneg _) ((abs_nonneg _).trans hX1))
          (mul_le_mul_of_nonneg_right hX2 (abs_nonneg _))
      _ = (a1 * r + a2) * |v| := by ring
  · rw [hv_eq]
    have htri := abs_sub_abs_le_abs_sub (X.2.2.2 * v) (-(X.2.2.1 * u))
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_mul] at htri
    linarith [mul_le_mul_of_nonneg_right hX4 (abs_nonneg v),
      mul_le_mul hX3 hcone (abs_nonneg u) ((abs_nonneg _).trans hX3)]

private def cStep (k : ℕ) : ℝ := if k % 4 = 3 then 1 / 10 else 19 / 25
private def xzCounter : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let (xk, zk) := xzCounter k
    let yk := (ahpeCumA k / ahpeCumA (k + 1)) * xk + (ahpeStepA k / ahpeCumA (k + 1)) * zk
    let xNext := cStep k * yk
    (xNext, zk - ahpeStepA k * (yk - xNext))
private def xCounter (k : ℕ) : ℝ := (xzCounter k).1
private def zCounter (k : ℕ) : ℝ := (xzCounter k).2
private def yCounter (k : ℕ) : ℝ :=
  (ahpeCumA k / ahpeCumA (k + 1)) * xCounter k + (ahpeStepA k / ahpeCumA (k + 1)) * zCounter k
private def uCounter (k : ℕ) : ℝ := Real.sqrt (ahpeCumA k) * xCounter k

private lemma ahpeStepA_mul_yCounter (k : ℕ) :
    ahpeStepA k * yCounter k = pWeight k * uCounter k + zCounter k := by
  have ha : ahpeStepA k ≠ 0 := (ahpeStepA_pos k).ne'
  rw [yCounter, pWeight, uCounter, ahpeCumA_succ_eq_sq]
  have hsq := Real.mul_self_sqrt (ahpeCumA_nonneg k)
  have hdiv : (Real.sqrt (ahpeCumA k) / ahpeStepA k) * Real.sqrt (ahpeCumA k) =
      ahpeCumA k / ahpeStepA k := by rw [div_mul_eq_mul_div, hsq]
  calc ahpeStepA k *
        ((ahpeCumA k / ahpeStepA k ^ 2) * xCounter k +
          (ahpeStepA k / ahpeStepA k ^ 2) * zCounter k)
      = (ahpeCumA k / ahpeStepA k) * xCounter k + zCounter k := by field_simp [ha]
    _ = (Real.sqrt (ahpeCumA k) / ahpeStepA k) * (Real.sqrt (ahpeCumA k) * xCounter k) +
          zCounter k := by rw [← hdiv]; ring

private lemma uzCounter_succ (k : ℕ) :
    (uCounter (k + 1), zCounter (k + 1)) =
      matVec (stepMat (cStep k) (pWeight k)) (uCounter k, zCounter k) := by
  have hu : uCounter (k + 1) = ahpeStepA k * (cStep k * yCounter k) := by
    rw [uCounter, ahpeCumA_succ_eq_sq, Real.sqrt_sq (ahpeStepA_pos k).le]; rfl
  have hy := ahpeStepA_mul_yCounter k
  simp only [matVec, stepMat, Prod.mk.injEq]
  exact ⟨by rw [hu, mul_left_comm, hy]; ring, by
    change zCounter k - ahpeStepA k * (yCounter k - cStep k * yCounter k) = _
    rw [show zCounter k - ahpeStepA k * (yCounter k - cStep k * yCounter k) =
      zCounter k - (1 - cStep k) * (ahpeStepA k * yCounter k) by ring, hy]; ring⟩

private lemma uzCounter_four_step (m : ℕ) :
    (uCounter (4 * m + 4), zCounter (4 * m + 4)) =
      matVec (step4Mat (19 / 25) (19 / 25) (19 / 25) (1 / 10) (pWeight (4 * m))
        (pWeight (4 * m + 1)) (pWeight (4 * m + 2)) (pWeight (4 * m + 3)))
        (uCounter (4 * m), zCounter (4 * m)) := by
  have hc0 : cStep (4 * m) = 19 / 25 := by simp [cStep, Nat.mul_mod_right]
  have hc1 : cStep (4 * m + 1) = 19 / 25 := by simp [cStep]
  have hc2 : cStep (4 * m + 2) = 19 / 25 := by simp [cStep]
  have hc3 : cStep (4 * m + 3) = 1 / 10 := by simp [cStep]
  rw [show 4 * m + 4 = (4 * m + 3) + 1 by ring, uzCounter_succ, hc3,
    show 4 * m + 3 = (4 * m + 2) + 1 by ring, uzCounter_succ, hc2,
    show 4 * m + 2 = (4 * m + 1) + 1 by ring, uzCounter_succ, hc1, uzCounter_succ, hc0]
  simp only [step4Mat, matVec_matMul]

private lemma uzCounter_global_bound :
    ∀ m : ℕ, |uCounter (4 * m)| ≤ (36 / 100) * |zCounter (4 * m)| ∧ zCounter (4 * m) ≠ 0 := by
  intro m; induction m with
  | zero =>
    have hu0 : uCounter 0 = 0 := by simp [uCounter]
    have hz0 : zCounter 0 = 1 := rfl
    rw [Nat.mul_zero, hu0, hz0]; norm_num
  | succ m ih =>
    rcases ih with ⟨hu_prev, hz_prev⟩
    have hbox : InMatBox (-(43 / 1000), -(121 / 1000), -(104 / 1000), -(1060 / 1000))
        (43 / 1000, 121 / 1000, 104 / 1000, -(419 / 1000))
        (step4Mat (19 / 25) (19 / 25) (19 / 25) (1 / 10) (p₀Val m) (pWeight (4 * m + 1))
          (pWeight (4 * m + 2)) (pWeight (4 * m + 3))) :=
      step4Mat_bounds (618 / 1000) 1 _ _ (p₀Val_mem m) (pWeight_mem_global (by omega))
        (pWeight_mem_global (by omega)) (pWeight_mem_global (by omega)) fun b0 b1 b2 b3 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            (dsimp only [InMatBox, step4Mat, matMul, stepMat]; norm_num)
    have hstep : (uCounter (4 * (m + 1)), zCounter (4 * (m + 1))) =
        matVec (step4Mat (19 / 25) (19 / 25) (19 / 25) (1 / 10) (p₀Val m) (pWeight (4 * m + 1))
          (pWeight (4 * m + 2)) (pWeight (4 * m + 3))) (uCounter (4 * m), zCounter (4 * m)) := by
      have h4 := uzCounter_four_step m
      rw [show 4 * m + 4 = 4 * (m + 1) by ring] at h4; rw [h4]
      by_cases hm : m = 0
      · subst hm; have hu0 : uCounter 0 = 0 := by simp [uCounter]
        simp only [hu0, p₀Val, ↓reduceIte, matVec, step4Mat, matMul, stepMat, mul_zero, zero_add]
      · simp only [p₀Val, hm, ↓reduceIte]
    obtain ⟨_, _⟩ := matVec_cone_of_inMatBox (by norm_num) hbox hstep hu_prev
    have := abs_pos.mpr hz_prev; exact ⟨by linarith, abs_pos.mp (by linarith)⟩

private lemma step_y_lb {j : ℕ} (hcj : cStep j = 19 / 25) {cu cv : ℝ}
    (hp1 : cv ≤ pWeight (j + 1)) (hcone : |uCounter j| ≤ cu * |zCounter j|) :
    ((19 / 25) * (1 + cv) - (13 / 25) * cu) * |zCounter j| ≤
      |ahpeStepA (j + 1) * yCounter (j + 1)| := by
  have huz := uzCounter_succ j; rw [hcj] at huz
  have hu_eq : uCounter (j + 1) = (19 / 25) * (pWeight j * uCounter j + zCounter j) := by
    have h := congrArg Prod.fst huz; simp only [matVec, stepMat] at h; linarith
  have hz_eq : zCounter (j + 1) = -(6 / 25) * pWeight j * uCounter j + (19 / 25) * zCounter j := by
    have h := congrArg Prod.snd huz; simp only [matVec, stepMat] at h; linarith
  have hay : ahpeStepA (j + 1) * yCounter (j + 1) =
      ((19 / 25) * pWeight (j + 1) - 6 / 25) * pWeight j * uCounter j +
        (19 / 25) * (pWeight (j + 1) + 1) * zCounter j := by
    rw [ahpeStepA_mul_yCounter, hu_eq, hz_eq]; ring
  have h1 : |((19 / 25) * pWeight (j + 1) - 6 / 25) * pWeight j| ≤ 13 / 25 := by
    rw [abs_mul, abs_of_nonneg (pWeight_nonneg _)]
    have hb : |(19 / 25) * pWeight (j + 1) - 6 / 25| ≤ 13 / 25 :=
      abs_le.mpr ⟨by linarith [pWeight_nonneg (j + 1)], by linarith [pWeight_le_one (j + 1)]⟩
    exact (mul_le_mul hb (pWeight_le_one _) (pWeight_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : (19 / 25) * (1 + cv) ≤ |(19 / 25) * (pWeight (j + 1) + 1)| := by
    rw [abs_of_nonneg (by linarith [pWeight_nonneg (j + 1)])]; linarith
  have htri := abs_sub_abs_le_abs_sub ((19 / 25) * (pWeight (j + 1) + 1) * zCounter j)
    (-(((19 / 25) * pWeight (j + 1) - 6 / 25) * pWeight j * uCounter j))
  rw [sub_neg_eq_add, show (19 / 25) * (pWeight (j + 1) + 1) * zCounter j +
      ((19 / 25) * pWeight (j + 1) - 6 / 25) * pWeight j * uCounter j =
      ahpeStepA (j + 1) * yCounter (j + 1) by rw [hay]; ring,
    abs_neg, abs_mul _ (zCounter j), abs_mul _ (uCounter j)] at htri
  have ht1 := (mul_le_mul_of_nonneg_right h1 (abs_nonneg (uCounter j))).trans
    (mul_le_mul_of_nonneg_left hcone (by norm_num))
  have ht2 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (zCounter j))
  linarith

private lemma yCounter_four_mul_add_three_lb (m : ℕ) :
    (49 / 100) * |zCounter (4 * m)| ≤ |ahpeStepA (4 * m + 3) * yCounter (4 * m + 3)| := by
  obtain ⟨hu_prev, _⟩ := uzCounter_global_bound m
  have hbox : InMatBox (-(43 / 100), 649 / 1000, -1, -1) (43 / 100, 1210 / 1000, 1, 1)
      (step4Mat (19 / 25) (19 / 25) (19 / 25) 1 (p₀Val m) (pWeight (4 * m + 1))
        (pWeight (4 * m + 2)) (pWeight (4 * m + 3))) :=
    step4Mat_bounds (618 / 1000) 1 _ _ (p₀Val_mem m) (pWeight_mem_global (by omega))
      (pWeight_mem_global (by omega)) (pWeight_mem_global (by omega)) fun b0 b1 b2 b3 ↦ by
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          (dsimp only [InMatBox, step4Mat, matMul, stepMat]; norm_num)
  set X := step4Mat (19 / 25) (19 / 25) (19 / 25) 1 (p₀Val m) (pWeight (4 * m + 1))
    (pWeight (4 * m + 2)) (pWeight (4 * m + 3))
  have hstep : (ahpeStepA (4 * m + 3) * yCounter (4 * m + 3), zCounter (4 * m + 3)) =
      matVec X (uCounter (4 * m), zCounter (4 * m)) := by
    have hc0 : cStep (4 * m) = 19 / 25 := by simp [cStep, Nat.mul_mod_right]
    have hc1 : cStep (4 * m + 1) = 19 / 25 := by simp [cStep]
    have hc2 : cStep (4 * m + 2) = 19 / 25 := by simp [cStep]
    have h3 : (ahpeStepA (4 * m + 3) * yCounter (4 * m + 3), zCounter (4 * m + 3)) =
        matVec (stepMat 1 (pWeight (4 * m + 3))) (uCounter (4 * m + 3), zCounter (4 * m + 3)) := by
      simp only [matVec, stepMat, ahpeStepA_mul_yCounter, one_mul, sub_self, neg_zero, zero_mul,
        zero_add]
    rw [h3, show 4 * m + 3 = (4 * m + 2) + 1 by ring, uzCounter_succ, hc2,
      show 4 * m + 2 = (4 * m + 1) + 1 by ring, uzCounter_succ, hc1, uzCounter_succ, hc0]
    simp only [X, step4Mat, matVec_matMul]
    by_cases hm : m = 0
    · subst hm; have hu0 : uCounter 0 = 0 := by simp [uCounter]
      simp only [hu0, p₀Val, ↓reduceIte, matVec, stepMat, mul_zero, zero_add]
    · simp only [p₀Val, hm, ↓reduceIte]
  have hay_eq : ahpeStepA (4 * m + 3) * yCounter (4 * m + 3) =
      X.1 * uCounter (4 * m) + X.2.1 * zCounter (4 * m) :=
    (congrArg Prod.fst hstep).trans (by simp [matVec])
  rcases hbox with ⟨h1l, h1u, h2l, _⟩
  have hX1 := abs_le.mpr ⟨h1l, h1u⟩
  have hX2 : 649 / 1000 ≤ |X.2.1| := by rw [abs_of_nonneg (by linarith)]; exact h2l
  have htri := abs_sub_abs_le_abs_sub (X.2.1 * zCounter (4 * m)) (-(X.1 * uCounter (4 * m)))
  rw [sub_neg_eq_add, add_comm, ← hay_eq, abs_neg, abs_mul, abs_mul] at htri
  have ht1 := mul_le_mul hX1 hu_prev (abs_nonneg _) (by norm_num)
  have ht2 := mul_le_mul_of_nonneg_right hX2 (abs_nonneg (zCounter (4 * m)))
  linarith [abs_nonneg (zCounter (4 * m))]

private lemma ahpeStepA_mul_yCounter_uniform_lb (k : ℕ) :
    (28 / 100) * |zCounter (4 * (k / 4))| ≤ |ahpeStepA k * yCounter k| := by
  set m := k / 4; obtain ⟨hu0, _⟩ := uzCounter_global_bound m
  have hc0 : cStep (4 * m) = 19 / 25 := by simp [cStep, Nat.mul_mod_right]
  have hrem : k = 4 * m ∨ k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3 := by omega
  rcases hrem with hk | hk | hk | hk <;> rw [hk]
  · have htri := abs_sub_abs_le_abs_sub (zCounter (4 * m)) (-(pWeight (4 * m) * uCounter (4 * m)))
    rw [sub_neg_eq_add, add_comm (zCounter (4 * m)), abs_neg, abs_mul, ← ahpeStepA_mul_yCounter,
      abs_of_nonneg (pWeight_nonneg _)] at htri
    have hpu := mul_le_mul (pWeight_le_one (4 * m)) hu0 (abs_nonneg _) zero_le_one
    linarith [abs_nonneg (zCounter (4 * m))]
  · linarith [step_y_lb hc0 (pWeight_nonneg _) hu0, abs_nonneg (zCounter (4 * m))]
  · have hc1 : cStep (4 * m + 1) = 19 / 25 := by simp [cStep]
    have huz1 := uzCounter_succ (4 * m); rw [hc0] at huz1
    have hpu := mul_le_mul (pWeight_le_one (4 * m)) hu0 (abs_nonneg _) zero_le_one
    have hu1_ub : |uCounter (4 * m + 1)| ≤ (19 / 25) * (1 + 36 / 100) * |zCounter (4 * m)| := by
      have h := congrArg Prod.fst huz1; simp only [matVec, stepMat] at h
      have htri : |uCounter (4 * m + 1)| ≤
          |19 / 25 * pWeight (4 * m) * uCounter (4 * m)| + |19 / 25 * zCounter (4 * m)| := by
        rw [h]; exact abs_add_le _ _
      simp only [abs_mul, abs_of_nonneg (pWeight_nonneg _),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 25)] at htri; nlinarith
    have hz1_lb : (1684 / 2500) * |zCounter (4 * m)| ≤ |zCounter (4 * m + 1)| := by
      have h := congrArg Prod.snd huz1; simp only [matVec, stepMat] at h
      have htri := abs_sub_abs_le_abs_sub ((19 / 25) * zCounter (4 * m))
        ((1 - 19 / 25) * pWeight (4 * m) * uCounter (4 * m))
      rw [show (19 / 25) * zCounter (4 * m) - (1 - 19 / 25) * pWeight (4 * m) *
          uCounter (4 * m) = zCounter (4 * m + 1) by linarith] at htri
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 25),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 19 / 25),
        abs_of_nonneg (pWeight_nonneg _)] at htri; linarith
    have h2 := step_y_lb hc1 (pWeight_ge_618 (by omega))
      (by linarith [abs_nonneg (zCounter (4 * m))] :
        |uCounter (4 * m + 1)| ≤ (154 / 100) * |zCounter (4 * m + 1)|)
    linarith [abs_nonneg (zCounter (4 * m))]
  · linarith [yCounter_four_mul_add_three_lb m, abs_nonneg (zCounter (4 * m))]

private lemma yCounter_ne_zero (k : ℕ) : yCounter k ≠ 0 := by
  have hpos : 0 < (28 / 100) * |zCounter (4 * (k / 4))| :=
    mul_pos (by norm_num) (abs_pos.mpr (uzCounter_global_bound _).2)
  have hlb := ahpeStepA_mul_yCounter_uniform_lb k
  exact fun h ↦ by simp [h] at hlb; linarith

private lemma zCounter_tail_growth (n : ℕ) :
    |uCounter (4 * (n + 26))| ≤ (1 / 4) * |zCounter (4 * (n + 26))| ∧
    |zCounter 104| * (102 / 100) ^ n ≤ |zCounter (4 * (n + 26))| ∧ zCounter 104 ≠ 0 := by
  have hbox (k : ℕ) (hk : 100 ≤ k) :
      InMatBox (-(36 / 1000), -(121 / 1000), -(59 / 1000), -(1060 / 1000))
        (36 / 1000, 121 / 1000, 59 / 1000, -(1036 / 1000))
        (step4Mat (19 / 25) (19 / 25) (19 / 25) (1 / 10) (pWeight k) (pWeight (k + 1))
          (pWeight (k + 2)) (pWeight (k + 3))) :=
    step4Mat_bounds (99 / 100) 1 _ _ ⟨pWeight_ge_99 hk, pWeight_le_one _⟩
      ⟨pWeight_ge_99 (by omega), pWeight_le_one _⟩ ⟨pWeight_ge_99 (by omega), pWeight_le_one _⟩
      ⟨pWeight_ge_99 (by omega), pWeight_le_one _⟩ fun b0 b1 b2 b3 ↦ by
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          (dsimp only [InMatBox, step4Mat, matMul, stepMat]; norm_num)
  have hz100_bd := uzCounter_global_bound 25
  have h100_to_104 : |uCounter 104| ≤ (1 / 4) * |zCounter 104| ∧ zCounter 104 ≠ 0 := by
    obtain ⟨hu_next, hz_next⟩ := matVec_cone_of_inMatBox (by norm_num) (hbox 100 le_rfl)
      (uzCounter_four_step 25) hz100_bd.1
    have := abs_pos.mpr hz100_bd.2
    exact ⟨by linarith, abs_pos.mp (by linarith : 0 < |zCounter 104|)⟩
  induction n with
  | zero => exact ⟨h100_to_104.1, by simp, h100_to_104.2⟩
  | succ n ih =>
    rcases ih with ⟨hu_prev, hz_grow, hz104_ne⟩
    have hstep := uzCounter_four_step (n + 26)
    rw [show 4 * (n + 26) + 4 = 4 * (n + 1 + 26) by ring] at hstep
    obtain ⟨hu_next, hz_next⟩ := matVec_cone_of_inMatBox (by norm_num)
      (hbox (4 * (n + 26)) (by omega)) hstep hu_prev
    have hmul := mul_le_mul_of_nonneg_left hz_grow (by norm_num : (0 : ℝ) ≤ 102 / 100)
    have hnonneg := abs_nonneg (zCounter (4 * (n + 26)))
    exact ⟨by linarith, by linarith [show |zCounter 104| * (102 / 100) ^ (n + 1) =
      (102 / 100) * (|zCounter 104| * (102 / 100) ^ n) by ring], hz104_ne⟩

private lemma quadFn_optVal_eq_zero : optVal quadFn = 0 := by
  have h0 : (0 : ℝ) ∈ optSet quadFn :=
    mem_optSet_iff.mpr fun y ↦ by dsimp only [quadFn]; norm_num; positivity
  exact (eq_optVal_of_mem_optSet h0).symm.trans (by simp [quadFn])

private lemma xCounter_isAcceleratedPBMSeq :
    let numNullSteps : ℕ → ℕ := fun k ↦ if k % 4 = 3 then 0 else 1
    IsAcceleratedPBMSeq quadFn (3 / 5) 1 xCounter yCounter zCounter numNullSteps := by
  refine ⟨rfl, fun _ ↦ rfl, fun k ↦ ?_, fun _ ↦ rfl⟩
  by_cases hk : k % 4 = 3
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), show xCounter (k + 1) = (1 / 10) * yCounter k by
      change cStep k * yCounter k = _; simp [cStep, hk]]
    exact proxDescent_quad_one_tenth (yCounter k)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), show xCounter (k + 1) =
    (19 / 25) * yCounter k by
      change cStep k * yCounter k = _; simp [cStep, hk]]
    exact proxDescent_quad_nineteen_twentyfifths (yCounter_ne_zero k)

private lemma xCounter_tail_ge (C : ℝ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → C < quadFn (xCounter k) - optVal quadFn := by
  set c₀ : ℝ := (28 / 1000) * |zCounter 104|
  have hc₀_pos : 0 < c₀ := by have := abs_pos.mpr (zCounter_tail_growth 0).2.2; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (108 : ℝ) (50000 * (|C| + 2) / c₀))
  refine ⟨4 * (N₀ + 26) + 1, fun k hk ↦ ?_⟩
  set j := k - 1; set m := j / 4; set n := m - 26
  have hn_ge_108 : 108 ≤ n :=
    le_trans (by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN₀).le) (by omega)
  have hn_bound : 50000 * (|C| + 2) / c₀ < (n : ℝ) :=
    (lt_of_le_of_lt (le_max_right _ _) hN₀).trans_le (by exact_mod_cast (by omega : N₀ ≤ n))
  obtain ⟨_, hz_bd, _⟩ := zCounter_tail_growth n
  have hc_lb : (1 / 10 : ℝ) ≤ cStep j := by
    by_cases hmod : j % 4 = 3 <;> simp [cStep, hmod]; norm_num
  have hn_real : (108 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_108
  have hn5_pos : (0 : ℝ) < 5 * (n : ℝ) := by linarith
  have ha_ub : ahpeStepA j ≤ 5 * (n : ℝ) := by
    have hjk : (j : ℝ) + 1 ≤ 4 * (n : ℝ) + 108 := by exact_mod_cast (by omega : j + 1 ≤ 4 * n + 108)
    linarith [ahpeStepA_le_add_one j]
  have hy_lb : (28 / 100) * |zCounter 104| * (102 / 100) ^ n / (5 * (n : ℝ)) ≤ |yCounter j| := by
    have h1 := mul_le_mul_of_nonneg_left hz_bd (by norm_num : (0 : ℝ) ≤ 28 / 100)
    rw [← show m = n + 26 by omega] at h1
    have h2 : (28 / 100) * |zCounter 104| * (102 / 100) ^ n ≤ ahpeStepA j * |yCounter j| := by
      have hm2 := h1.trans (ahpeStepA_mul_yCounter_uniform_lb j)
      rw [abs_mul, abs_of_pos (ahpeStepA_pos j)] at hm2
      linarith
    exact (div_le_iff₀' hn5_pos).mpr (h2.trans (mul_le_mul_of_nonneg_right ha_ub (abs_nonneg _)))
  have hx_lb : c₀ * (102 / 100) ^ n / (5 * (n : ℝ)) ≤ |xCounter k| := by
    rw [show xCounter k = cStep j * yCounter j by rw [show k = j + 1 by omega]; rfl,
      abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ cStep j)]
    linarith [mul_le_mul hc_lb hy_lb (by positivity) (by linarith),
      show (1 / 10 : ℝ) * ((28 / 100) * |zCounter 104| * (102 / 100) ^ n / (5 * (n : ℝ))) =
        c₀ * (102 / 100) ^ n / (5 * (n : ℝ)) by dsimp [c₀]; ring]
  have hpow : (n : ℝ) * ((n : ℝ) - 1) / 5000 ≤ (102 / 100 : ℝ) ^ n := by
    have hsum : (102 / 100 : ℝ) ^ n =
        ∑ i ∈ range (n + 1), (1 / 50 : ℝ) ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ) := by
      rw [show (102 / 100 : ℝ) = 1 / 50 + 1 by norm_num, add_pow]
    have hterm := single_le_sum (f := fun i ↦ (1 / 50 : ℝ) ^ i * (1 : ℝ) ^ (n - i) *
      (n.choose i : ℝ)) (fun i _ ↦ by positivity) (mem_range.mpr (by omega : 2 < n + 1))
    rw [← hsum, one_pow, mul_one, Nat.choose_two_right] at hterm
    have hcast : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)),
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    push_cast at hcast; linarith
  have hratio_lb : (n : ℝ) / 50000 ≤ (102 / 100 : ℝ) ^ n / (5 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hn5_pos]
    have hnum_lb : (n : ℝ) ^ 2 / 10000 ≤ (n : ℝ) * ((n : ℝ) - 1) / 5000 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left (hnum_lb.trans hpow) (by norm_num : (0 : ℝ) ≤ 50000)]
  have hx_gt : |C| + 2 < |xCounter k| := by
    have h1 := mul_le_mul_of_nonneg_left hratio_lb hc₀_pos.le
    have h2 := (div_lt_iff₀ hc₀_pos).mp hn_bound
    linarith [show c₀ * ((n : ℝ) / 50000) = ((n : ℝ) * c₀) / 50000 by ring,
      show c₀ * ((102 / 100 : ℝ) ^ n / (5 * (n : ℝ))) =
        c₀ * (102 / 100) ^ n / (5 * (n : ℝ)) by ring]
  have hfx_lb : (1 / 2 : ℝ) * (|C| + 2) ^ 2 < quadFn (xCounter k) := by
    dsimp only [quadFn]; rw [← sq_abs (xCounter k)]
    nlinarith [abs_nonneg (xCounter k), show (0 : ℝ) ≤ |C| + 2 by positivity]
  rw [quadFn_optVal_eq_zero, sub_zero]; nlinarith [le_abs_self C, abs_nonneg C]

private lemma exists_pos_eps_forall_lt_quadFn :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ε < quadFn (xCounter k) - optVal quadFn := by
  have hpos_all : ∀ k : ℕ, 0 < quadFn (xCounter k) - optVal quadFn := fun k ↦ by
    have hx_ne : xCounter k ≠ 0 := by
      cases k with
      | zero => change (1 : ℝ) ≠ 0; norm_num
      | succ k =>
        change cStep k * yCounter k ≠ 0
        have hc : cStep k ≠ 0 := by by_cases hk : k % 4 = 3 <;> simp [cStep, hk]
        exact mul_ne_zero hc (yCounter_ne_zero k)
    rw [quadFn_optVal_eq_zero, sub_zero]; exact mul_pos (by norm_num) (sq_pos_iff.mpr hx_ne)
  obtain ⟨K₀, hK₀⟩ := xCounter_tail_ge (1 / 2)
  set S : Finset ℕ := Icc 0 (K₀ + 1)
  have hS : S.Nonempty := ⟨0, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set mFin : ℝ := S.inf' hS (fun k ↦ quadFn (xCounter k) - optVal quadFn)
  have hmFin_pos : 0 < mFin := (lt_inf'_iff hS).mpr fun k _ ↦ hpos_all k
  refine ⟨min (1 / 2) mFin / 2, by positivity, fun k ↦ ?_⟩
  rcases le_or_gt k (K₀ + 1) with hk_le | hk_gt
  · exact (by linarith [min_le_right (1 / 2 : ℝ) mFin] : min (1 / 2) mFin / 2 < mFin).trans_le
      (inf'_le (fun j ↦ quadFn (xCounter j) - optVal quadFn) (mem_Icc.mpr ⟨Nat.zero_le k, hk_le⟩))
  · linarith [hK₀ k (by omega), min_le_left (1 / 2 : ℝ) mFin]

/-- Explicit quadratic sharpness counterexample showing why `thm:A-PBM` (`eq:PBM-acceleration` and
`eq:PBM-acceleration-complexity`) requires its `β` lower bound (`β ≥ 5 / 6` at `ρ = M`) rather
than holding for all `β ∈ (0, 1)`: on `E = ℝ`, `f x = (1 / 2) * x ^ 2`, `g x = x`, `M = 1`,
`ρ = 1`, and `β = 3 / 5 ∈ (1 / 2, 5 / 6)`, there exists a valid `IsAcceleratedPBMSeq` trajectory
starting at `x 0 = 1` whose objective gap `f (x k) - optVal f` grows unboundedly as `k → ∞`,
violating both `eq:PBM-acceleration` and any `O(1 / √ε)` iteration bound
`eq:PBM-acceleration-complexity`. -/
theorem intermediate_beta_accelerated_pbm_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let g : ℝ → ℝ := fun x ↦ x
    let M : ℝ := 1
    let ρ : ℝ := 1
    let β : ℝ := 3 / 5
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad M f g ∧
    (optSet f).Nonempty ∧
    optVal f = 0 ∧
    Metric.infDist (1 : ℝ) (optSet f) = 1 ∧
    0 < β ∧ β < 1 ∧ 0 < ρ ∧ M ≤ ρ ∧
    ∃ (x y z : ℕ → ℝ) (numNullSteps : ℕ → ℕ),
      x 0 = 1 ∧
      IsAcceleratedPBMSeq f β ρ x y z numNullSteps ∧
      (∃ k : ℕ, 1 ≤ k ∧
        2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (k : ℝ) ^ 2 < f (x k) - optVal f) ∧
      (∀ C : ℝ, ∃ k : ℕ, 1 ≤ k ∧ C < f (x k) - optVal f) := by
  dsimp only
  have h0_mem : (0 : ℝ) ∈ optSet quadFn :=
    mem_optSet_iff.mpr fun y ↦ by dsimp only [quadFn]; norm_num; positivity
  have hoptSet : optSet quadFn = {0} := by
    ext x; simp only [mem_optSet_iff, mem_singleton_iff, quadFn]
    exact ⟨fun hx ↦ sq_eq_zero_iff.mp (le_antisymm (by linarith [hx 0]) (sq_nonneg x)),
      fun h y ↦ by rw [h]; norm_num; positivity⟩
  have hinfDist : Metric.infDist (1 : ℝ) (optSet quadFn) = 1 := by
    rw [hoptSet, Metric.infDist_singleton]; norm_num
  refine ⟨quadFn_convex, quadFn_hasLipschitzGrad, ⟨0, h0_mem⟩, quadFn_optVal_eq_zero, hinfDist,
    by norm_num, by norm_num, by norm_num, le_rfl, xCounter, yCounter, zCounter,
    fun k ↦ if k % 4 = 3 then 0 else 1, rfl, xCounter_isAcceleratedPBMSeq, ?_, fun C ↦ ?_⟩
  · obtain ⟨k, hk⟩ := xCounter_tail_ge 2
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
      have hk2 := hk k le_rfl; rw [hk0] at hk2
      have h0 : quadFn (xCounter 0) - optVal quadFn = 1 / 2 := by
        rw [quadFn_optVal_eq_zero, show xCounter 0 = 1 from rfl]; simp [quadFn]
      linarith
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hdiv : 2 * (1 : ℝ) * Metric.infDist (xCounter 0) (optSet quadFn) ^ 2 / (k : ℝ) ^ 2 ≤
      2 := by
      rw [show xCounter 0 = 1 from rfl, hinfDist, one_pow, mul_one, mul_one,
        div_le_iff₀ (by positivity)]; nlinarith
    exact ⟨k, hk1, by have hk2 := hk k le_rfl; dsimp only [quadFn] at hk2 hdiv; linarith⟩
  · obtain ⟨K₀, hK₀⟩ := xCounter_tail_ge C
    exact ⟨max K₀ 1, le_max_right _ _, hK₀ _ (le_max_left _ _)⟩

/-- Universal sharpness theorem showing that the $\mathcal{O}(1 / k^2)$ convergence bound
`eq:PBM-acceleration` in `thm:A-PBM` cannot hold for unrestricted $\beta \in (0, 1)$ with
$\rho \ge M$: without the lower bound $\beta \ge 5 / 6$ (at $\rho = M$), convergence fails at
`β = 3 / 5 ∈ (1 / 2, 5 / 6)`. -/
theorem not_forall_beta_accelerated_pbm_convergence :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (g : E → E) (M ρ β : ℝ),
      ConvexOn ℝ univ f →
      TauCeti.HasLipschitzGrad M f g →
      (optSet f).Nonempty →
      0 < M → 0 < β → β < 1 → 0 < ρ → M ≤ ρ →
      ∀ (x y z : ℕ → E) (numNullSteps : ℕ → ℕ),
        IsAcceleratedPBMSeq f β ρ x y z numNullSteps →
        ∀ k : ℕ, 1 ≤ k →
          f (x k) - optVal f ≤
            2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / (k : ℝ) ^ 2) := by
  intro h
  obtain ⟨hconv, hsmooth, hS, _, _, hβ0, hβ1, hρ, hMρ, x, y, z, numNullSteps, _, hapbm,
    ⟨k, hk1, hk_lt⟩, _⟩ := intermediate_beta_accelerated_pbm_counterexample
  have hle := h ℝ (fun x : ℝ ↦ (1 / 2) * x ^ 2) (fun x : ℝ ↦ x) 1 1 (3 / 5)
    hconv hsmooth hS zero_lt_one hβ0 hβ1 hρ hMρ x y z numNullSteps hapbm k hk1
  linarith

/-- Universal sharpness theorem showing that the $\mathcal{O}(1 / \sqrt{\varepsilon})$ total
inner-plus-outer iteration complexity bound `eq:PBM-acceleration-complexity` in `thm:A-PBM` cannot
hold for unrestricted $\beta \in (0, 1)$ with $\rho \ge M$: at `β = 3 / 5 ∈ (1 / 2, 5 / 6)` along
the counterexample trajectory `xCounter`, `f (xCounter k) - optVal f` is bounded strictly away from
zero uniformly over all `k : ℕ`. -/
theorem not_forall_beta_accelerated_pbm_complexity :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (g : E → E) (M ρ β : ℝ),
      ConvexOn ℝ univ f →
      TauCeti.HasLipschitzGrad M f g →
      (optSet f).Nonempty →
      0 < M → 0 < β → β < 1 → 0 < ρ → M ≤ ρ →
      ∀ (x y z : ℕ → E) (numNullSteps : ℕ → ℕ),
        IsAcceleratedPBMSeq f β ρ x y z numNullSteps →
        ∀ ε : ℝ, 0 < ε →
          ∃ k : ℕ, f (x k) - optVal f ≤ ε ∧
            ((∑ i ∈ range k, (numNullSteps i + 1) : ℕ) : ℝ) ≤
              16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) *
                Real.sqrt (2 * ρ * Metric.infDist (x 0) (optSet f) ^ 2 / ε)) := by
  intro h
  obtain ⟨hconv, hsmooth, hS, _, _, hβ0, hβ1, hρ, hMρ, _⟩ :=
    intermediate_beta_accelerated_pbm_counterexample
  obtain ⟨ε, hε, hall⟩ := exists_pos_eps_forall_lt_quadFn
  obtain ⟨k, hle, _⟩ := h ℝ quadFn (fun x : ℝ ↦ x) 1 1 (3 / 5)
    hconv hsmooth hS zero_lt_one hβ0 hβ1 hρ hMρ xCounter yCounter zCounter
    (fun k ↦ if k % 4 = 3 then 0 else 1) xCounter_isAcceleratedPBMSeq ε hε
  linarith [hall k]

end AcceleratedPBMSharpness

end Papers.arxiv_2512_04523
