module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis and Panos Parpas,
"Convergence rates of Newton's method for strongly self-concordant minimization",
arXiv:2507.23558 (v1), https://arxiv.org/abs/2507.23558. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2507_23558.ConvergenceRates

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Optimization.SelfConcordant.Nesterov
import PaperLib.Optimization.SelfConcordant.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Complexity, Rate Comparisons, and 2D Witness (`arXiv:2507.23558v1`)

Lean 4 formalization (under standard Lean axioms) of the second half of Section 3 of Nick
Tsipinakis and Panos Parpas, *Convergence rates of Newton's method for strongly self-concordant
minimization* (`arXiv:2507.23558v1`, <https://arxiv.org/abs/2507.23558>,
`sn-article.tex`, lines 385–431), together with a concrete
non-quadratic 2D intended-domain witness.

## Main declarations

* `Papers.arxiv_2507_23558.stronglySelfConcordant_pureNewton_contraction_131`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_pureNewton_strict_contraction_131`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_dampedNewton_uniform_decrease_131`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_firstPhase_step_bound`,
  `Papers.arxiv_2507_23558.exists_le_firstPhase_steps_newtonDecrement_le`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_newton_progress_avgHessian`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_pureNewton_conservative_rate`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_vs_selfConcordant_rate_chain`,
  `Papers.arxiv_2507_23558.stronglySelfConcordant_expanded_quadratic_region`.
* `Papers.arxiv_2507_23558.coshQuad2D`, `Papers.arxiv_2507_23558.coshQuad2D_def`,
  `Papers.arxiv_2507_23558.coshQuad2D_properties`,
  `Papers.arxiv_2507_23558.coshQuad2D_expanded_region_witness`.
-/

public section

namespace Papers.arxiv_2507_23558

open Filter MeasureTheory Optimization Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### Phase-Transition Complexity, Rate Comparisons, and Expanded Quadratic Region -/

section ComplexityAndComparison

private lemma newtonStepCoeff_zero_eq {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam) :
    newtonStepCoeff M lam 0 = M * lam / 2 := by
  have hMlam : 0 ≤ M * lam := mul_nonneg hM hlam
  rw [newtonStepCoeff_def, add_zero, sub_zero, abs_of_nonneg (div_nonneg hMlam zero_le_two)]
  exact max_eq_right (div_le_div_of_nonneg_left hMlam zero_lt_two (by linarith))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pure Newton contraction on the expanded quadratic region `λ(x_k) ≤ 131 / (100 * M)`:
`λ(x_{k+1}) ≤ (√(1 + 131 / 100) / 2) * (131 / 100) * λ(x_k)`. -/
theorem stronglySelfConcordant_pureNewton_contraction_131 {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hx : IsDampedNewtonScheme f α x)
    {k : ℕ} (hα : α k = 0) (hlam : newtonDecrement f (x k) ≤ 131 / (100 * M)) :
    newtonDecrement f (x (k + 1)) ≤
      (Real.sqrt (1 + 131 / 100) / 2) * (131 / 100) * newtonDecrement f (x k) := by
  set lam := newtonDecrement f (x k)
  have hrate := stronglySelfConcordant_pureNewton_rate hf hstrict hx hα
  have hMlam : M * lam ≤ 131 / 100 := by
    have hmul := mul_le_mul_of_nonneg_left hlam hf.pos.le
    rwa [show M * (131 / (100 * M)) = 131 / 100 by field_simp [hf.pos.ne']] at hmul
  have hlam_nn : 0 ≤ lam := newtonDecrement_nonneg f (x k)
  have hsqrt_le : Real.sqrt (1 + M * lam) ≤ Real.sqrt (1 + 131 / 100) :=
    Real.sqrt_le_sqrt (by linarith)
  have hs_nn : 0 ≤ Real.sqrt (1 + M * lam) / 2 := by positivity
  have hMlam_nn : 0 ≤ M * lam := mul_nonneg hf.pos.le hlam_nn
  exact hrate.trans ((by ring : (Real.sqrt (1 + M * lam) / 2) * M * lam ^ 2 =
    (Real.sqrt (1 + M * lam) / 2) * (M * lam) * lam) ▸ by gcongr)

/-- Numerical contraction factor `(√(1 + 131 / 100) / 2) * (131 / 100) < 1`, yielding strict
decrease `λ(x_{k+1}) < λ(x_k)` for pure Newton whenever `0 < λ(x_k) ≤ 131 / (100 * M)`. -/
theorem stronglySelfConcordant_pureNewton_strict_contraction_131 {f : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hx : IsDampedNewtonScheme f α x)
    {k : ℕ} (hα : α k = 0) (hlam_pos : 0 < newtonDecrement f (x k))
    (hlam : newtonDecrement f (x k) ≤ 131 / (100 * M)) :
    (Real.sqrt (1 + 131 / 100) / 2) * (131 / 100) < 1 ∧
      newtonDecrement f (x (k + 1)) < newtonDecrement f (x k) := by
  have hsqrt_lt : Real.sqrt (1 + 131 / 100) < 200 / 131 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hfac : (Real.sqrt (1 + 131 / 100) / 2) * (131 / 100) < 1 := by linarith
  have hcon := stronglySelfConcordant_pureNewton_contraction_131 hf hstrict hx hα hlam
  exact ⟨hfac, by linarith [mul_lt_mul_of_pos_right hfac hlam_pos]⟩

/-- Uniform first-phase objective decrease when `α k = M * λ(x_k)` and `λ(x_k) > 131 / (100 * M)`:
`f (x (k + 1)) ≤ f (x k) - (1 / (4 * M ^ 2)) * ω(262 / 100)`. -/
theorem stronglySelfConcordant_dampedNewton_uniform_decrease_131 {f : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hx : IsDampedNewtonScheme f α x)
    {k : ℕ} (hα : α k = M * newtonDecrement f (x k))
    (hlam : 131 / (100 * M) < newtonDecrement f (x k)) :
    f (x (k + 1)) ≤ f (x k) - (1 / (4 * M ^ 2)) * Conic.nesterovOmega (262 / 100) := by
  have hdec : f (x k) - f (x (k + 1)) ≥
      (1 / (4 * M ^ 2)) * Conic.nesterovOmega (2 * M * newtonDecrement f (x k)) := by
    rw [(hx k).2, hα]; exact hf.dampedNewtonStep_decrease hstrict (x k)
  have hM : 0 < M := hf.pos
  have harg : 262 / 100 ≤ 2 * M * newtonDecrement f (x k) := by
    have hmul := mul_lt_mul_of_pos_left hlam (by positivity : 0 < 2 * M)
    rw [show 2 * M * (131 / (100 * M)) = 262 / 100 by field_simp [hM.ne']; ring] at hmul
    exact hmul.le
  have hω := Conic.nesterovOmega_mono (by norm_num : (0 : ℝ) ≤ 262 / 100) harg
  linarith [mul_le_mul_of_nonneg_left hω (by positivity : (0 : ℝ) ≤ 1 / (4 * M ^ 2))]

/-- First-phase step count bound: if `xStar` is a global minimizer of `f` and
`131 / (100 * M) < newtonDecrement f (x k)` for all `k < K` along the adaptive damped Newton
scheme (`α k = M * λ(x k)`), then `(K : ℝ) ≤ (4 * M ^ 2 / ω(262 / 100)) * (f (x 0) - f xStar)`. -/
theorem stronglySelfConcordant_firstPhase_step_bound {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {xStar : EuclideanSpace ℝ ι}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (hx : IsDampedNewtonScheme f α x) (hα : ∀ k : ℕ, α k = M * newtonDecrement f (x k))
    (hmin : IsMinOn f Set.univ xStar) {K : ℕ}
    (hphase : ∀ k : ℕ, k < K → 131 / (100 * M) < newtonDecrement f (x k)) :
    (K : ℝ) ≤ (4 * M ^ 2 / Conic.nesterovOmega (262 / 100)) * (f (x 0) - f xStar) := by
  set γ : ℝ := (1 / (4 * M ^ 2)) * Conic.nesterovOmega (262 / 100)
  have hω_pos : 0 < Conic.nesterovOmega (262 / 100) := Conic.nesterovOmega_pos (by norm_num)
  have hγ_pos : 0 < γ := by have hM := hf.pos; dsimp [γ]; positivity
  have hteles : ∀ m : ℕ, m ≤ K → (m : ℝ) * γ ≤ f (x 0) - f (x m) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < K := Nat.lt_of_succ_le hm
      have hdec := stronglySelfConcordant_dampedNewton_uniform_decrease_131 hf hstrict hx
        (hα m) (hphase m hm_lt)
      push_cast; dsimp [γ] at *; linarith [ih hm_lt.le]
  have hfxK : f xStar ≤ f (x K) := hmin (mem_univ (x K))
  have hK_le : (K : ℝ) * γ ≤ f (x 0) - f xStar := by linarith [hteles K le_rfl]
  rwa [← le_div_iff₀ hγ_pos, div_eq_inv_mul,
    show γ⁻¹ = 4 * M ^ 2 / Conic.nesterovOmega (262 / 100) by
      dsimp [γ]; field_simp [hf.pos.ne', hω_pos.ne']] at hK_le

/-- Existence of an iterate entering the quadratic convergence region `λ(x k) ≤ 131 / (100 * M)`
within `⌊(4 * M ^ 2 / ω(262 / 100)) * (f (x 0) - f xStar)⌋` adaptive damped Newton steps. -/
theorem exists_le_firstPhase_steps_newtonDecrement_le {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {xStar : EuclideanSpace ℝ ι}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (hx : IsDampedNewtonScheme f α x) (hα : ∀ k : ℕ, α k = M * newtonDecrement f (x k))
    (hmin : IsMinOn f Set.univ xStar) :
    ∃ k ≤ Nat.floor ((4 * M ^ 2 / Conic.nesterovOmega (262 / 100)) * (f (x 0) - f xStar)),
      newtonDecrement f (x k) ≤ 131 / (100 * M) := by
  set B : ℝ := (4 * M ^ 2 / Conic.nesterovOmega (262 / 100)) * (f (x 0) - f xStar)
  by_contra hnot; push Not at hnot
  have hbound := stronglySelfConcordant_firstPhase_step_bound hf hstrict hx hα hmin
    (K := Nat.floor B + 1) fun k hk ↦ hnot k (Nat.lt_succ_iff.mp hk)
  have hbound' : (Nat.floor B : ℝ) + 1 ≤ B := by simpa [B] using hbound
  linarith [Nat.lt_floor_add_one B]

/-- Conservative single-step progress via the segment-averaged Hessian `G_k`:
`λ(x_{k+1}) ≤ (1 + M r_k / 2) * c_k * λ(x_k)`. -/
theorem stronglySelfConcordant_newton_progress_avgHessian {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hx : IsDampedNewtonScheme f α x) :
    ∀ k : ℕ, newtonDecrement f (x (k + 1)) ≤
      (1 + M * newtonStepRadius f x k / 2) * newtonStepCoeff M (newtonStepRadius f x k) (α k) *
        newtonDecrement f (x k) := fun k ↦ by
  obtain ⟨hα, hstep⟩ := hx k
  set x_next := dampedNewtonStep f (α k) (x k); set r := hessianLocalNorm f (x k) (x_next - x k)
  have hr_nn : 0 ≤ r := hessianLocalNorm_nonneg f (x k) (x_next - x k)
  have h1Mr2_nn : 0 ≤ 1 + M * r / 2 := by have hM := hf.pos; positivity
  have hinv_quad1 := Matrix.dotProduct_mulVec_le_of_loewner
    (hf.hessianMat_inv_le_averageHessianMat_inv hstrict (x k) x_next) (gradient f x_next).ofLp
  have hinv_quad2 := Matrix.dotProduct_mulVec_le_of_loewner
    (hf.averageHessianMat_inv_le_hessianMat_inv hstrict (x k) x_next) (gradient f x_next).ofLp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hinv_quad1 hinv_quad2
  have hquad := dual_grad_dampedNewtonStep_sq_le hf hstrict hα (x k)
  have hdec_sq : newtonDecrement f x_next ^ 2 ≤
      ((1 + M * r / 2) * newtonStepCoeff M r (α k) * r) ^ 2 := by
    rw [sq_newtonDecrement_of_posSemidef (hf.posDef_hessianMat hstrict x_next).posSemidef]
    calc (gradient f x_next).ofLp ⬝ᵥ ((hessianMat f x_next)⁻¹ *ᵥ (gradient f x_next).ofLp)
        ≤ (1 + M * r / 2) * ((gradient f x_next).ofLp ⬝ᵥ
            ((averageHessianMat f (x k) x_next)⁻¹ *ᵥ (gradient f x_next).ofLp)) := hinv_quad1
      _ ≤ (1 + M * r / 2) * ((1 + M * r / 2) * ((gradient f x_next).ofLp ⬝ᵥ
            ((hessianMat f (x k))⁻¹ *ᵥ (gradient f x_next).ofLp))) :=
          mul_le_mul_of_nonneg_left hinv_quad2 h1Mr2_nn
      _ ≤ (1 + M * r / 2) * ((1 + M * r / 2) * (newtonStepCoeff M r (α k) * r) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad h1Mr2_nn) h1Mr2_nn
      _ = ((1 + M * r / 2) * newtonStepCoeff M r (α k) * r) ^ 2 := by ring
  have hle_r : newtonDecrement f x_next ≤ (1 + M * r / 2) * newtonStepCoeff M r (α k) * r :=
    (sq_le_sq₀ (newtonDecrement_nonneg f x_next)
      (mul_nonneg (mul_nonneg h1Mr2_nn newtonStepCoeff_nonneg) hr_nn)).mp hdec_sq
  have hr_eq : newtonStepRadius f x k = r := by rw [newtonStepRadius_def, hstep]
  have hr_le : r ≤ newtonDecrement f (x k) := by
    rw [← hr_eq, newtonStepRadius_eq_div hx (hf.posDef_hessianMat hstrict (x k))]
    exact div_le_self (newtonDecrement_nonneg f (x k)) (by linarith)
  rw [hstep, hr_eq]
  exact hle_r.trans (mul_le_mul_of_nonneg_left hr_le (mul_nonneg h1Mr2_nn newtonStepCoeff_nonneg))

/-- Conservative local quadratic convergence rate of pure Newton (`α k = 0`):
`λ(x_{k+1}) ≤ (1 + M λ(x_k) / 2) * (M λ(x_k)² / 2)`. -/
theorem stronglySelfConcordant_pureNewton_conservative_rate {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hx : IsDampedNewtonScheme f α x)
    {k : ℕ} (hα : α k = 0) : newtonDecrement f (x (k + 1)) ≤
      (1 + M * newtonDecrement f (x k) / 2) * (M * newtonDecrement f (x k) ^ 2 / 2) := by
  have hprog := stronglySelfConcordant_newton_progress_avgHessian hf hstrict hx k
  have hr_eq : newtonStepRadius f x k = newtonDecrement f (x k) := by
    rw [newtonStepRadius_eq_div hx (hf.posDef_hessianMat hstrict (x k)), hα, add_zero, div_one]
  rw [hr_eq, hα, newtonStepCoeff_zero_eq hf.pos.le (newtonDecrement_nonneg f (x k))] at hprog
  exact hprog.trans_eq (by ring)

/-- Three-step rate comparison chain between the sharp strongly self-concordant pure Newton rate,
the conservative strongly self-concordant rate, and the general self-concordant quadratic rate with
`Msc = M / 2` on `λ(x_k) < 2 / M`. -/
theorem stronglySelfConcordant_vs_selfConcordant_rate_chain {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hx : IsDampedNewtonScheme f α x)
    {k : ℕ} (hα : α k = 0) (hlam : newtonDecrement f (x k) < 2 / M) :
    newtonDecrement f (x (k + 1)) ≤
        (Real.sqrt (1 + M * newtonDecrement f (x k)) / 2) * M * newtonDecrement f (x k) ^ 2 ∧
      (Real.sqrt (1 + M * newtonDecrement f (x k)) / 2) * M * newtonDecrement f (x k) ^ 2 ≤
        (1 + M * newtonDecrement f (x k) / 2) * (M * newtonDecrement f (x k) ^ 2 / 2) ∧
      (1 + M * newtonDecrement f (x k) / 2) * (M * newtonDecrement f (x k) ^ 2 / 2) ≤
        (M / 2) * newtonDecrement f (x k) ^ 2 / (1 - (M / 2) * newtonDecrement f (x k)) ^ 2 := by
  set lam : ℝ := newtonDecrement f (x k)
  set t : ℝ := M * lam
  have ht_nn : 0 ≤ t := mul_nonneg hf.pos.le (newtonDecrement_nonneg f (x k))
  have ht_lt : t < 2 := by
    have hmul := mul_lt_mul_of_pos_left hlam hf.pos
    rwa [show M * (2 / M) = 2 by field_simp [hf.pos.ne']] at hmul
  have hsqrt_le : Real.sqrt (1 + t) ≤ 1 + t / 2 := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp ?_
    rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg t]
  have h2 : (Real.sqrt (1 + M * lam) / 2) * M * lam ^ 2 ≤ (1 + M * lam / 2) * (M * lam ^ 2 / 2) :=
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_le zero_le_two)
      (mul_nonneg hf.pos.le (sq_nonneg lam))).trans_eq' (by ring)).trans (le_of_eq (by ring))
  set u : ℝ := t / 2
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hu_lt : u < 1 := by dsimp [u]; linarith
  have hinv_le : 1 + u ≤ 1 / (1 - u) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hu_lt)),
      show (1 + u) * (1 - u) ^ 2 = 1 - u - u ^ 2 + u ^ 3 by ring]
    nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) hu_nn]
  have h3 : (1 + M * lam / 2) * (M * lam ^ 2 / 2) ≤
      (M / 2) * lam ^ 2 / (1 - (M / 2) * lam) ^ 2 :=
    (mul_le_mul_of_nonneg_right hinv_le
      (div_nonneg (mul_nonneg hf.pos.le (sq_nonneg lam)) zero_le_two)).trans_eq
      (by dsimp only [u, t]; ring)
  exact ⟨stronglySelfConcordant_pureNewton_rate hf hstrict hx hα, h2, h3⟩

/-- Expanded quadratic contraction region for strongly self-concordant pure Newton:
for `λ(x_k) ≤ 6 / (5 * M)`, pure Newton contracts by at least `24 / 25 < 1` (and strictly decreases
`λ` when `0 < λ(x_k)`), and for every `0 < M`,
`7 / (10 * M) < (3 - √5) / M < 6 / (5 * M) < 131 / (100 * M)`. -/
theorem stronglySelfConcordant_expanded_quadratic_region {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {α : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ ι} (hf : IsStronglySelfConcordant f M)
    (hstrict : StrictConvexOn ℝ Set.univ f) (hx : IsDampedNewtonScheme f α x) :
    (∀ {k : ℕ}, α k = 0 → newtonDecrement f (x k) ≤ 6 / (5 * M) →
      newtonDecrement f (x (k + 1)) ≤ (24 / 25 : ℝ) * newtonDecrement f (x k) ∧
        (0 < newtonDecrement f (x k) → newtonDecrement f (x (k + 1)) < newtonDecrement f (x k))) ∧
      (7 / (10 * M) < (3 - Real.sqrt 5) / M ∧
        (3 - Real.sqrt 5) / M < 6 / (5 * M) ∧
        6 / (5 * M) < 131 / (100 * M)) := by
  have hM : 0 < M := hf.pos
  have hsqrt5_gt : (223 : ℝ) / 100 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 23 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨fun {k} hα hlam ↦ ?_, ?_⟩
  · set lam := newtonDecrement f (x k)
    have hrate := stronglySelfConcordant_pureNewton_rate hf hstrict hx hα
    have hMlam : M * lam ≤ 6 / 5 := by
      have hmul := mul_le_mul_of_nonneg_left hlam hM.le
      rwa [show M * (6 / (5 * M)) = 6 / 5 by field_simp [hM.ne']] at hmul
    have hhalf_le : Real.sqrt (1 + M * lam) / 2 ≤ 4 / 5 := by
      have hsqrt_le : Real.sqrt (1 + M * lam) ≤ 8 / 5 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
      linarith
    have hfac : (Real.sqrt (1 + M * lam) / 2) * (M * lam) ≤ 24 / 25 :=
      (mul_le_mul hhalf_le hMlam (mul_nonneg hM.le (newtonDecrement_nonneg f (x k)))
        (by norm_num)).trans_eq (by norm_num)
    have hcon : newtonDecrement f (x (k + 1)) ≤ (24 / 25 : ℝ) * lam :=
      hrate.trans ((by ring : (Real.sqrt (1 + M * lam) / 2) * M * lam ^ 2 =
        (Real.sqrt (1 + M * lam) / 2) * (M * lam) * lam) ▸
        mul_le_mul_of_nonneg_right hfac (newtonDecrement_nonneg f (x k)))
    exact ⟨hcon, fun hpos ↦ by linarith⟩
  · refine ⟨(by ring : 7 / (10 * M) = (7 / 10) / M) ▸
        div_lt_div_of_pos_right (by linarith : (7 / 10 : ℝ) < 3 - Real.sqrt 5) hM,
      (by ring : 6 / (5 * M) = (6 / 5) / M) ▸
        div_lt_div_of_pos_right (by linarith : 3 - Real.sqrt 5 < (6 / 5 : ℝ)) hM, ?_⟩
    have h3 := div_lt_div_of_pos_right (by norm_num : (6 / 5 : ℝ) < 131 / 100) hM
    rwa [show (6 / 5 : ℝ) / M = 6 / (5 * M) by ring,
      show (131 / 100 : ℝ) / M = 131 / (100 * M) by ring] at h3

end ComplexityAndComparison

/-! ### Genuine Non-Quadratic 2D Intended-Domain Witness -/

section NonQuadraticWitness2D

/-- Smooth non-quadratic strongly self-concordant benchmark on `EuclideanSpace ℝ (Fin 2)`:
`coshQuad2D x = log (exp (x 0) + exp (-x 0)) + ‖x‖ ^ 2`. -/
@[expose] noncomputable def coshQuad2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (Real.exp (x 0) + Real.exp (-x 0)) + ‖x‖ ^ 2
theorem coshQuad2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    coshQuad2D x = Real.log (Real.exp (x 0) + Real.exp (-x 0)) + ‖x‖ ^ 2 := rfl

private lemma coshQuad2D_eq_log_cosh (x : EuclideanSpace ℝ (Fin 2)) :
    coshQuad2D x = Real.log (2 * Real.cosh (x 0)) + ‖x‖ ^ 2 := by
  rw [coshQuad2D_def, Real.cosh_eq]; congr 2; ring

private lemma contDiff_coshQuad2D : ContDiff ℝ ⊤ coshQuad2D := by
  rw [funext coshQuad2D_def]
  have hcoord : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  exact (((hcoord.exp).add (hcoord.neg.exp)).log fun x ↦ by positivity).add (contDiff_norm_sq ℝ)

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have hcos : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) hcos
  rw [show (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh from
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at h
  exact h.congr_deriv (by have hid := Real.cosh_sq_sub_sinh_sq t; field_simp [hcos]; linarith)

private lemma abs_inv_cosh_sq_sub_le (a b : ℝ) :
    |1 / Real.cosh b ^ 2 - 1 / Real.cosh a ^ 2| ≤ 2 * |a - b| := by
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / Real.cosh s ^ 2 : ℝ))
      (-2 * Real.tanh t / Real.cosh t ^ 2) t := fun t ↦ by
    have hcos : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hsq : HasDerivAt (fun s : ℝ ↦ Real.cosh s ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
      convert (Real.hasDerivAt_cosh t).pow 2 using 1; ring
    refine ((hasDerivAt_const t (1 : ℝ)).fun_div hsq (pow_ne_zero 2 hcos)).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcos]; ring
  have hbound : ∀ t : ℝ, |-2 * Real.tanh t / Real.cosh t ^ 2| ≤ 2 := fun t ↦ by
    have hcos_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hcos_sq : 1 ≤ Real.cosh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t, sq_nonneg (Real.sinh t)]
    have habs_s : |Real.sinh t| ≤ |Real.cosh t| := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      (by rw [sq_abs, sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq t])
    have htanh : |Real.tanh t| ≤ 1 := by
      rwa [Real.tanh_eq_sinh_div_cosh, abs_div, div_le_one (abs_pos.mpr hcos_pos.ne')]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hcos_pos)]
    exact (by gcongr : 2 * |Real.tanh t| / Real.cosh t ^ 2 ≤ 2 * 1 / 1).trans_eq (by norm_num)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun s : ℝ ↦ (1 / Real.cosh s ^ 2 : ℝ)) (C := 2)
    (fun s _ ↦ (hder s).differentiableAt)
    (fun s _ ↦ by rw [Real.norm_eq_abs, (hder s).deriv]; exact hbound s)
    convex_univ (mem_univ a) (mem_univ b)
  simpa only [Real.norm_eq_abs, abs_sub_comm a b] using hmv

private lemma gradient_coshQuad2D (x : EuclideanSpace ℝ (Fin 2)) :
    gradient coshQuad2D x = WithLp.toLp 2 ![Real.tanh (x 0) + 2 * x 0, 2 * x 1] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : HasFDerivAt (Real.cosh ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (Real.sinh (x 0) • p0) x := (Real.hasDerivAt_cosh (x 0)).comp_hasFDerivAt x p0.hasFDerivAt
  have hcosh : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.cosh (y 0))
      ((2 * Real.sinh (x 0)) • p0) x := by simpa [smul_smul] using h1.const_mul 2
  have h2cosh_pos : 0 < 2 * Real.cosh (x 0) := mul_pos zero_lt_two (Real.cosh_pos (x 0))
  have hadd := (hcosh.log h2cosh_pos.ne').add (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show ((fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (2 * Real.cosh (y 0))) +
      fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = coshQuad2D from
      funext fun y ↦ (coshQuad2D_eq_log_cosh y).symm] at hadd
  have hfderiv : HasFDerivAt coshQuad2D
      (innerSL ℝ (WithLp.toLp 2 ![Real.tanh (x 0) + 2 * x 0, 2 * x 1])) x := by
    refine hadd.congr_fderiv ?_; ext v
    have hlhs : (((2 * Real.cosh (x 0))⁻¹ • ((2 * Real.sinh (x 0)) • p0)) +
        (2 : ℕ) • innerSL ℝ x) v =
        (2 * Real.cosh (x 0))⁻¹ * (2 * Real.sinh (x 0)) * v 0 + 2 * inner ℝ x v := by
      simp [p0, PiLp.proj_apply, nsmul_eq_mul, mul_assoc]
    have hrhs : innerSL ℝ (WithLp.toLp 2 ![Real.tanh (x 0) + 2 * x 0, 2 * x 1]) v =
        (Real.tanh (x 0) + 2 * x 0) * v 0 + (2 * x 1) * v 1 := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two]; simp; ring
    have h2x : inner ℝ x v = x 0 * v 0 + x 1 * v 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring
    change (((2 * Real.cosh (x 0))⁻¹ • ((2 * Real.sinh (x 0)) • p0)) +
        (2 : ℕ) • innerSL ℝ x) v =
      innerSL ℝ (WithLp.toLp 2 ![Real.tanh (x 0) + 2 * x 0, 2 * x 1]) v
    rw [hlhs, hrhs, h2x, Real.tanh_eq_sinh_div_cosh]; field_simp [h2cosh_pos.ne']; ring
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    (by rw [toDual_gradient, hfderiv.fderiv]; ext v; simp)

private lemma hessianMat_coshQuad2D (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMat coshQuad2D x = Matrix.of ![![1 / Real.cosh (x 0) ^ 2 + 2, 0], ![0, 2]] := by
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![(1 / Real.cosh (x 0) ^ 2 + 2) * v 0, 2 * v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hgrad_fd : HasFDerivAt (gradient coshQuad2D) H x := by
    rw [show gradient coshQuad2D = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (Real.tanh (y 0) + 2 * y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (2 * y 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by
      ext y i; rw [gradient_coshQuad2D]; fin_cases i <;> simp]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have htanh : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.tanh (y 0))
        ((1 / Real.cosh (x 0) ^ 2) • p0) x := by
      change HasFDerivAt (Real.tanh ∘ ⇑p0) ((1 / Real.cosh (x 0) ^ 2) • p0) x
      exact (hasDerivAt_tanh (x 0)).comp_hasFDerivAt x p0.hasFDerivAt
    refine (((htanh.add (p0.hasFDerivAt.const_mul 2)).smul_const
        (EuclideanSpace.single 0 1)).add
      ((p1.hasFDerivAt.const_mul 2).smul_const (EuclideanSpace.single 1 1))).congr_fderiv ?_
    ext v i; fin_cases i <;> simp [H, p0, p1, PiLp.proj_apply, add_mul]
  ext i j; rw [hessianMat_apply, ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient,
    hgrad_fd.fderiv, real_inner_comm]
  fin_cases i <;> fin_cases j <;> simp [H, EuclideanSpace.inner_single_left]

/-- `coshQuad2D` has a non-constant Hessian (`∇²f(0) ≠ ∇²f(e₀)`), is globally strictly convex,
attains its unique global minimum at `0`, and is strongly self-concordant with parameter `M = 2`. -/
theorem coshQuad2D_properties :
    hessianMat coshQuad2D 0 0 0 ≠ hessianMat coshQuad2D (WithLp.toLp 2 ![1, 0]) 0 0 ∧
      StrictConvexOn ℝ Set.univ coshQuad2D ∧ IsMinOn coshQuad2D Set.univ 0 ∧
      IsStronglySelfConcordant coshQuad2D 2 := by
  have hcd2 : ContDiff ℝ 2 coshQuad2D := contDiff_coshQuad2D.of_le le_top
  have hneq : hessianMat coshQuad2D 0 0 0 ≠ hessianMat coshQuad2D (WithLp.toLp 2 ![1, 0]) 0 0 := by
    rw [hessianMat_coshQuad2D, hessianMat_coshQuad2D]
    simp only [PiLp.zero_apply, Real.cosh_zero, one_pow, div_one, Matrix.of_apply,
      Matrix.cons_val_zero, ne_eq]
    have hsq : 1 < Real.cosh 1 ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq 1, sq_pos_of_pos (Real.sinh_pos_iff.mpr one_pos)]
    linarith [(div_lt_one (by linarith)).mpr hsq]
  have hstrong : ∀ x : EuclideanSpace ℝ (Fin 2),
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ hessianMat coshQuad2D x := fun x ↦ by
    rw [Matrix.IsSymm.le_iff_dotProduct_mulVec (Matrix.isSymm_one.smul 2)
      (isSymm_hessianMat (hcd2.contDiffAt (x := x)))]
    intro v; rw [hessianMat_coshQuad2D]
    have hlhs : v ⬝ᵥ (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) =
        2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hrhs : v ⬝ᵥ (Matrix.of ![![1 / Real.cosh (x 0) ^ 2 + 2, 0], ![0, 2]] *ᵥ v) =
        (1 / Real.cosh (x 0) ^ 2 + 2) * v 0 ^ 2 + 2 * v 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hlhs, hrhs]; nlinarith [sq_nonneg (v 0), (by positivity : 0 ≤ 1 / Real.cosh (x 0) ^ 2)]
  have hstrict : StrictConvexOn ℝ Set.univ coshQuad2D :=
    strictConvexOn_univ_of_posDef_hessianMat hcd2 fun x ↦ by
      simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul
        (zero_lt_two : (0 : ℝ) < 2)).add_posSemidef (Matrix.le_iff.mp (hstrong x))
  have hmin : IsMinOn coshQuad2D Set.univ 0 := fun y _ ↦ by
    change coshQuad2D 0 ≤ coshQuad2D y
    have h0_val : coshQuad2D 0 = Real.log 2 := by simp [coshQuad2D_def]; norm_num
    have hcos_ge : 1 ≤ Real.cosh (y 0) := by
      have hsq : 1 ≤ Real.cosh (y 0) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (y 0), sq_nonneg (Real.sinh (y 0))]
      nlinarith [Real.cosh_pos (y 0)]
    rw [h0_val, coshQuad2D_eq_log_cosh]
    linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ 2 * Real.cosh (y 0)),
      sq_nonneg ‖y‖]
  have hlip : ∀ x y u : EuclideanSpace ℝ (Fin 2),
      |u.ofLp ⬝ᵥ ((hessianMat coshQuad2D y - hessianMat coshQuad2D x) *ᵥ u.ofLp)| ≤
        2 * ‖x - y‖ * ‖u‖ ^ 2 := fun x y u ↦ by
    rw [hessianMat_coshQuad2D, hessianMat_coshQuad2D]
    have hquad : u.ofLp ⬝ᵥ ((Matrix.of ![![1 / Real.cosh (y 0) ^ 2 + 2, 0], ![0, 2]] -
          Matrix.of ![![1 / Real.cosh (x 0) ^ 2 + 2, 0], ![0, 2]]) *ᵥ u.ofLp) =
        (1 / Real.cosh (y 0) ^ 2 - 1 / Real.cosh (x 0) ^ 2) * (u 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change _ = (1 / Real.cosh (y 0) ^ 2 - 1 / Real.cosh (x 0) ^ 2) * (u.ofLp 0) ^ 2; ring
    rw [hquad, abs_mul, abs_of_nonneg (sq_nonneg (u 0))]
    have hdiff_le : |1 / Real.cosh (y 0) ^ 2 - 1 / Real.cosh (x 0) ^ 2| ≤ 2 * ‖x - y‖ :=
      (abs_inv_cosh_sq_sub_le (x 0) (y 0)).trans
        (mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le (x - y) 0) zero_le_two)
    have hcoord_u : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hu0 : |u 0| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u 0
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u 0), norm_nonneg u]) hu0
    exact (mul_le_mul hdiff_le hcoord_u (sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact ⟨hneq, hstrict, hmin, (isStronglySelfConcordant_of_stronglyConvex_lipschitzHessian
    zero_lt_two zero_lt_two hcd2 hstrong hlip).mono
    (div_le_self (by norm_num) (Real.one_le_rpow (by norm_num) (by norm_num)))⟩

/-- Concrete non-quadratic 2D witness at `x₀ = (0, 2 / 5)` for `coshQuad2D` (`M = 2`):
`newtonDecrement coshQuad2D x₀ = 2 * √2 / 5` lies strictly inside the expanded strongly
self-concordant contraction region `((3 - √5) / 2, 6 / (5 * 2))`, satisfying both the pure and
damped local quadratic convergence rates, the adaptive damped decrease bound, and the 3-step rate
comparison chain against general self-concordance. -/
theorem coshQuad2D_expanded_region_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (2 / 5 : ℝ)]
    let x₁ := pureNewtonStep coshQuad2D x₀
    let x₁_damp := dampedNewtonStep coshQuad2D (2 * newtonDecrement coshQuad2D x₀) x₀
    hessianMat coshQuad2D 0 0 0 ≠ hessianMat coshQuad2D (WithLp.toLp 2 ![1, 0]) 0 0 ∧
      StrictConvexOn ℝ Set.univ coshQuad2D ∧ IsMinOn coshQuad2D Set.univ 0 ∧
      IsStronglySelfConcordant coshQuad2D 2 ∧
      newtonDecrement coshQuad2D x₀ = 2 * Real.sqrt 2 / 5 ∧
      (3 - Real.sqrt 5) / 2 < newtonDecrement coshQuad2D x₀ ∧
      newtonDecrement coshQuad2D x₀ < 6 / (5 * 2) ∧
      coshQuad2D x₀ - coshQuad2D x₁_damp ≥
        (1 / (4 * (2 : ℝ) ^ 2)) * Conic.nesterovOmega (2 * 2 * newtonDecrement coshQuad2D x₀) ∧
      newtonDecrement coshQuad2D x₁ ≤
        (Real.sqrt (1 + 2 * newtonDecrement coshQuad2D x₀) / 2) * 2 *
          newtonDecrement coshQuad2D x₀ ^ 2 ∧
      newtonDecrement coshQuad2D x₁_damp ≤
        (3 * Real.sqrt 2 / 2) * 2 * newtonDecrement coshQuad2D x₀ ^ 2 ∧
      newtonDecrement coshQuad2D x₁ < newtonDecrement coshQuad2D x₀ ∧
      (1 + 2 * newtonDecrement coshQuad2D x₀ / 2) * (2 * newtonDecrement coshQuad2D x₀ ^ 2 / 2) ≤
        (2 / 2) * newtonDecrement coshQuad2D x₀ ^ 2 /
          (1 - (2 / 2) * newtonDecrement coshQuad2D x₀) ^ 2 := by
  intro x₀ x₁ x₁_damp
  obtain ⟨hneq, hstrict, hmin, hsc⟩ := coshQuad2D_properties
  have hgrad : gradient coshQuad2D x₀ = WithLp.toLp 2 ![0, (4 / 5 : ℝ)] := by
    rw [gradient_coshQuad2D, show x₀ 0 = 0 by simp [x₀], show x₀ 1 = 2 / 5 by simp [x₀]]
    ext i; fin_cases i <;> norm_num
  have hH_inv :
      (hessianMat coshQuad2D x₀)⁻¹ = Matrix.of ![![(1 / 3 : ℝ), 0], ![0, (1 / 2 : ℝ)]] := by
    rw [show hessianMat coshQuad2D x₀ = Matrix.of ![![3, 0], ![0, 2]] by
      rw [hessianMat_coshQuad2D, show x₀ 0 = 0 by simp [x₀]]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hlam : newtonDecrement coshQuad2D x₀ = 2 * Real.sqrt 2 / 5 := by
    rw [newtonDecrement_def, hessianDualNorm_def, hgrad, hH_inv, show
      (WithLp.toLp 2 ![0, (4 / 5 : ℝ)]).ofLp ⬝ᵥ
        (Matrix.of ![![(1 / 3 : ℝ), 0], ![0, (1 / 2 : ℝ)]] *ᵥ
          (WithLp.toLp 2 ![0, (4 / 5 : ℝ)]).ofLp) = (2 * Real.sqrt 2 / 5) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      norm_num]
    exact Real.sqrt_sq (by positivity)
  have hsqrt5_gt : (223 : ℝ) / 100 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_gt : (141 : ℝ) / 100 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgt : (3 - Real.sqrt 5) / 2 < newtonDecrement coshQuad2D x₀ := by rw [hlam]; linarith
  have hlt : newtonDecrement coshQuad2D x₀ < 6 / (5 * 2) := by rw [hlam]; linarith
  have hscheme_damp : IsDampedNewtonScheme coshQuad2D
      (fun k ↦ 2 * newtonDecrement coshQuad2D (adaptiveDampedNewtonIter coshQuad2D 2 x₀ k))
      (adaptiveDampedNewtonIter coshQuad2D 2 x₀) :=
    fun k ↦ ⟨mul_nonneg zero_le_two (newtonDecrement_nonneg _ _),
      adaptiveDampedNewtonIter_succ coshQuad2D 2 x₀ k⟩
  have hdec1 := stronglySelfConcordant_dampedNewton_decrease hsc hstrict hscheme_damp
    (fun _ ↦ rfl) 0
  have hdamp_rate := (stronglySelfConcordant_newton_rates hsc hstrict hscheme_damp 0).2 rfl
  simp only [adaptiveDampedNewtonIter_zero, adaptiveDampedNewtonIter_succ] at hdec1 hdamp_rate
  have hscheme0 := isDampedNewtonScheme_dampedNewtonSchemeIter (f := coshQuad2D)
    (α := fun _ ↦ 0) (fun _ ↦ le_rfl) x₀
  have hpure := (stronglySelfConcordant_newton_rates hsc hstrict hscheme0 0).1 rfl
  have hcon := ((stronglySelfConcordant_expanded_quadratic_region hsc hstrict hscheme0).1
    (k := 0) rfl hlt.le).2 (by rw [dampedNewtonSchemeIter_zero, hlam]; positivity)
  simp only [dampedNewtonSchemeIter_zero, dampedNewtonSchemeIter_succ, dampedNewtonStep_zero]
    at hpure hcon
  have hchain := stronglySelfConcordant_vs_selfConcordant_rate_chain hsc hstrict hscheme0
    (k := 0) rfl (by rw [dampedNewtonSchemeIter_zero, hlam]; linarith)
  exact ⟨hneq, hstrict, hmin, hsc, hlam, hgt, hlt, hdec1, hpure,
    hdamp_rate.1.trans hdamp_rate.2, hcon, hchain.2.2⟩

end NonQuadraticWitness2D

end Papers.arxiv_2507_23558
