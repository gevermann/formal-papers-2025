module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_17106.WeightDefs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Boundary Extrapolation and WLS Stencils: Uniform-Grid and Recurrence Helpers

Uniform-grid greedy stencil selection, Lagrange Lebesgue-constant bounds, Jiang–Shu indicator
lower bounds and uniform top-level upper bounds, and five-step recursive error bounds
(`arXiv:2501.17106v1`, Baeza–Mulet–Zorío, Section 4.3), under standard Lean axioms.

## Main declarations

- **Boundary greedy stencils**: `greedyStencil_of_gt_top`, `greedyLeft_of_gt_top`,
  `greedyStencil_of_lt_zero`, `greedyLeft_of_lt_zero`.
- **Uniform Lagrange weights and Lebesgue constant**: `lagrangeUnifWeight`, `lebesgueConstUnif`,
  `lebesgueConstUnif_nonneg`, `eval_extrapPoly_unif_eq`, `abs_eval_extrapPoly_unif_le`.
- **Jiang–Shu and five-step recurrence bounds**: `jiangShuInd_ge_sq_diff`,
  `globalSmoothInd_top_le_const`, `weightedExtrapRec_five_error_le`,
  `weightedExtrapRec_five_sub_two_le`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`, Sections 4.1–4.4).

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2501_17106

/-! ### Uniform-Grid Stencil, Lebesgue-Constant, and Five-Step Recurrence Bounds -/

section UniformGridHelpers

private lemma greedyNextIdx_eq_of_lt {x : ℕ → ℝ} {xStar : ℝ} {rem : Finset ℕ} {m : ℕ}
    (hm : m ∈ rem) (hmin : ∀ j ∈ rem, j ≠ m → |x m - xStar| < |x j - xStar|) :
    greedyNextIdx x xStar rem = m := by
  have hne : rem.Nonempty := ⟨m, hm⟩
  by_contra h
  exact not_lt_of_ge (greedyNextIdx_dist_le hne hm)
    (hmin (greedyNextIdx x xStar rem) (greedyNextIdx_mem hne) h)

/-- When `x r < xStar` on a strictly increasing stencil `x`, the greedy stencil of size `k + 1`
selects the rightmost indices `Finset.Icc (r - k) r`. -/
theorem greedyStencil_of_gt_top {x : ℕ → ℝ} {r : ℕ} {xStar : ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 r)) (htop : x r < xStar) :
    ∀ k ≤ r, greedyStencil x r xStar k = Finset.Icc (r - k) r := by
  have hdist : ∀ {i j : ℕ}, i < j → j ≤ r → |x j - xStar| < |x i - xStar| := by
    intro i j hij hj
    have hxj : x j < xStar := lt_of_le_of_lt
      (hx.monotoneOn ⟨Nat.zero_le j, hj⟩ ⟨Nat.zero_le r, le_rfl⟩ hj) htop
    have hxi : x i < xStar :=
      (hx ⟨Nat.zero_le i, hij.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hij).trans hxj
    rw [abs_of_neg (sub_neg.mpr hxj), abs_of_neg (sub_neg.mpr hxi)]
    linarith [hx ⟨Nat.zero_le i, hij.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hij]
  intro k
  induction k with
  | zero =>
      intro _
      have heq : greedyNextIdx x xStar (Finset.Icc 0 r) = r :=
        greedyNextIdx_eq_of_lt (Finset.right_mem_Icc.mpr (Nat.zero_le r)) fun j hj hne ↦
          hdist (lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hne) le_rfl
      rw [greedyStencil_zero, heq, Nat.sub_zero, Finset.Icc_self]
  | succ k ih =>
      intro hkr
      let rem := Finset.Icc 0 r \ Finset.Icc (r - k) r
      let m := r - (k + 1)
      have hm : m ∈ rem := Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le m, Nat.sub_le r (k + 1)⟩,
          fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega⟩
      have heq : greedyNextIdx x xStar rem = m :=
        greedyNextIdx_eq_of_lt hm fun j hj hne ↦ by
          rcases Finset.mem_sdiff.mp hj with ⟨hj1, hj2⟩
          have hjm : j ≤ m := by
            by_contra hgt
            exact hj2 (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj1).2⟩)
          exact hdist (lt_of_le_of_ne hjm hne) (Nat.sub_le r (k + 1))
      rw [greedyStencil_succ, ih (Nat.le_of_succ_le hkr), heq]
      ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- When `x r < xStar` on a strictly increasing stencil `x`, `greedyLeft x r xStar k = r - k`. -/
theorem greedyLeft_of_gt_top {x : ℕ → ℝ} {r : ℕ} {xStar : ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 r)) (htop : x r < xStar) {k : ℕ} (hk : k ≤ r) :
    greedyLeft x r xStar k = r - k := by
  rw [greedyLeft_eq_min']
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun j hj ↦ ?_)
  · rw [greedyStencil_of_gt_top hx htop k hk]; exact Finset.left_mem_Icc.mpr (Nat.sub_le r k)
  · rw [greedyStencil_of_gt_top hx htop k hk, Finset.mem_Icc] at hj; exact hj.1

/-- When `xStar < x 0` on a strictly increasing stencil `x`, the greedy stencil of size `k + 1`
selects the leftmost indices `Finset.Icc 0 k`. -/
theorem greedyStencil_of_lt_zero {x : ℕ → ℝ} {r : ℕ} {xStar : ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 r)) (hbot : xStar < x 0) :
    ∀ k ≤ r, greedyStencil x r xStar k = Finset.Icc 0 k := by
  have hdist : ∀ {i j : ℕ}, i < j → j ≤ r → |x i - xStar| < |x j - xStar| := by
    intro i j hij hj
    have hxi : xStar < x i := lt_of_lt_of_le hbot
      (hx.monotoneOn ⟨Nat.zero_le 0, Nat.zero_le r⟩ ⟨Nat.zero_le i, hij.le.trans hj⟩
        (Nat.zero_le i))
    have hxj : xStar < x j := hxi.trans
      (hx ⟨Nat.zero_le i, hij.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hij)
    rw [abs_of_pos (sub_pos.mpr hxi), abs_of_pos (sub_pos.mpr hxj)]
    linarith [hx ⟨Nat.zero_le i, hij.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hij]
  intro k
  induction k with
  | zero =>
      intro _
      have heq : greedyNextIdx x xStar (Finset.Icc 0 r) = 0 :=
        greedyNextIdx_eq_of_lt (Finset.left_mem_Icc.mpr (Nat.zero_le r)) fun j hj hne ↦
          hdist (Nat.pos_of_ne_zero hne) (Finset.mem_Icc.mp hj).2
      rw [greedyStencil_zero, heq, Finset.Icc_self]
  | succ k ih =>
      intro hkr
      let rem := Finset.Icc 0 r \ Finset.Icc 0 k
      have hm : k + 1 ∈ rem := Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hkr⟩,
          fun h ↦ by have := (Finset.mem_Icc.mp h).2; omega⟩
      have heq : greedyNextIdx x xStar rem = k + 1 :=
        greedyNextIdx_eq_of_lt hm fun j hj hne ↦ by
          rcases Finset.mem_sdiff.mp hj with ⟨hj1, hj2⟩
          have hkj : k + 1 ≤ j := by
            by_contra hlt
            exact hj2 (Finset.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩)
          exact hdist (lt_of_le_of_ne hkj hne.symm) (Finset.mem_Icc.mp hj1).2
      rw [greedyStencil_succ, ih (Nat.le_of_succ_le hkr), heq]
      ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- When `xStar < x 0` on a strictly increasing stencil `x`, `greedyLeft x r xStar k = 0`. -/
theorem greedyLeft_of_lt_zero {x : ℕ → ℝ} {r : ℕ} {xStar : ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 r)) (hbot : xStar < x 0) {k : ℕ} (hk : k ≤ r) :
    greedyLeft x r xStar k = 0 := by
  rw [greedyLeft_eq_min']
  refine le_antisymm (Finset.min'_le _ _ ?_) (Nat.zero_le _)
  rw [greedyStencil_of_lt_zero hx hbot k hk]; exact Finset.left_mem_Icc.mpr (Nat.zero_le k)

/-- Cauchy–Schwarz lower bound on `jiangShuInd` from a subinterval `[u, u + h] ⊆ [a, b]`. -/
theorem jiangShuInd_ge_sq_diff (r : ℕ) {a b u h : ℝ} {m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hh : 0 < h) (hau : a ≤ u) (hub : u + h ≤ b) (p : ℝ[X]) :
    (1 / (r : ℝ)) * (p.eval (u + h) - p.eval u) ^ 2 ≤ jiangShuInd r a b h p m := by
  rw [jiangShuInd_def]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hab : a ≤ b := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hrpos.le)
  have hsum : ∫ t in a..b, h ^ (2 * 1 - 1) * ((Polynomial.derivative^[1] p).eval t) ^ 2 ≤
      ∑ ℓ ∈ Finset.Icc 1 m,
        ∫ t in a..b, h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] p).eval t) ^ 2 :=
    Finset.single_le_sum (f := fun ℓ ↦
      ∫ t in a..b, h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] p).eval t) ^ 2)
      (fun ℓ _ ↦ intervalIntegral.integral_nonneg hab fun _ _ ↦
        mul_nonneg (pow_nonneg hh.le _) (sq_nonneg _)) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
  refine le_trans ?_ hsum
  simp only [Nat.mul_one, Nat.add_one_sub_one, pow_one, Function.iterate_one]
  have hint_sub : ∫ t in u..(u + h), h * (p.derivative.eval t) ^ 2 ≤
      ∫ t in a..b, h * (p.derivative.eval t) ^ 2 := by
    have hint : ∀ x y, IntervalIntegrable (fun t : ℝ ↦ h * (p.derivative.eval t) ^ 2)
        MeasureTheory.volume x y := fun x y ↦ Continuous.intervalIntegrable (by fun_prop) x y
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint a u) (hint u (u + h))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint a (u + h)) (hint (u + h) b)
    have ha_u : 0 ≤ ∫ t in a..u, h * (p.derivative.eval t) ^ 2 :=
      intervalIntegral.integral_nonneg hau fun _ _ ↦ mul_nonneg hh.le (sq_nonneg _)
    have hub_b : 0 ≤ ∫ t in (u + h)..b, h * (p.derivative.eval t) ^ 2 :=
      intervalIntegral.integral_nonneg hub fun _ _ ↦ mul_nonneg hh.le (sq_nonneg _)
    linarith
  refine le_trans ?_ hint_sub
  let c : ℝ := (p.eval (u + h) - p.eval u) / h
  have hftc : ∫ t in u..(u + h), p.derivative.eval t = p.eval (u + h) - p.eval u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ p.hasDerivAt t)
      (p.derivative.continuous.intervalIntegrable u (u + h))
  have hquad : ∫ t in u..(u + h), h * (c ^ 2 + 2 * c * (p.derivative.eval t - c)) ≤
      ∫ t in u..(u + h), h * (p.derivative.eval t) ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) u (u + h))
      (Continuous.intervalIntegrable (by fun_prop) u (u + h)) fun t _ ↦
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p.derivative.eval t - c)]) hh.le
  have hlin : ∫ t in u..(u + h), h * (c ^ 2 + 2 * c * (p.derivative.eval t - c)) =
      h * (h * c ^ 2 + 2 * c * ((∫ t in u..(u + h), p.derivative.eval t) - h * c)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦
          2 * c * (p.derivative.eval t - c)).intervalIntegrable u (u + h)),
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (p.derivative.continuous.intervalIntegrable u (u + h))
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  rw [hlin, hftc] at hquad
  have hval : h * (h * c ^ 2 + 2 * c * ((p.eval (u + h) - p.eval u) - h * c)) =
      (p.eval (u + h) - p.eval u) ^ 2 := by dsimp [c]; field_simp [hh.ne']; ring
  linarith

/-- Uniform-grid Lagrange basis weight at node `i` on `Finset.Icc a (a + k)` evaluated at `α`. -/
noncomputable def lagrangeUnifWeight (a k : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ (Finset.Icc a (a + k)).erase i, (α - (j : ℝ)) / ((i : ℝ) - (j : ℝ))

theorem lagrangeUnifWeight_def (a k : ℕ) (α : ℝ) (i : ℕ) :
    lagrangeUnifWeight a k α i =
      ∏ j ∈ (Finset.Icc a (a + k)).erase i, (α - (j : ℝ)) / ((i : ℝ) - (j : ℝ)) := by rfl

/-- Uniform-grid Lebesgue constant `∑ i ∈ Icc a (a + k), |lagrangeUnifWeight a k α i|`. -/
noncomputable def lebesgueConstUnif (a k : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc a (a + k), |lagrangeUnifWeight a k α i|

theorem lebesgueConstUnif_def (a k : ℕ) (α : ℝ) :
    lebesgueConstUnif a k α = ∑ i ∈ Finset.Icc a (a + k), |lagrangeUnifWeight a k α i| := by rfl

/-- Nonnegativity of `lebesgueConstUnif a k α`. -/
theorem lebesgueConstUnif_nonneg (a k : ℕ) (α : ℝ) : 0 ≤ lebesgueConstUnif a k α := by
  rw [lebesgueConstUnif_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Exact uniform-grid evaluation of `extrapPoly x u a k` at `c + α * h`. -/
theorem eval_extrapPoly_unif_eq {x u : ℕ → ℝ} {c h α : ℝ} (hh : h ≠ 0)
    (hx : ∀ m, x m = c + (m : ℝ) * h) (a k : ℕ) :
    (extrapPoly x u a k).eval (c + α * h) =
      ∑ i ∈ Finset.Icc a (a + k), u i * lagrangeUnifWeight a k α i := by
  rw [extrapPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod,
    lagrangeUnifWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, hx i, hx j]
  rw [show c + α * h - (c + (j : ℝ) * h) = (α - (j : ℝ)) * h by ring,
    show c + (i : ℝ) * h - (c + (j : ℝ) * h) = ((i : ℝ) - (j : ℝ)) * h by ring]
  by_cases hij : (i : ℝ) - (j : ℝ) = 0
  · simp [hij]
  · field_simp [hh, hij]

/-- Lebesgue-constant bound on uniform-grid polynomial extrapolation `extrapPoly`. -/
theorem abs_eval_extrapPoly_unif_le {x u : ℕ → ℝ} {c h α M : ℝ} (hh : h ≠ 0)
    (hx : ∀ m, x m = c + (m : ℝ) * h) (a k : ℕ)
    (hu : ∀ i ∈ Finset.Icc a (a + k), |u i| ≤ M) :
    |(extrapPoly x u a k).eval (c + α * h)| ≤ lebesgueConstUnif a k α * M := by
  rw [eval_extrapPoly_unif_eq hh hx a k, lebesgueConstUnif_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, mul_comm |u i|]
  exact mul_le_mul_of_nonneg_left (hu i hi) (abs_nonneg _)

private noncomputable def lagrangeRefPoly (r i : ℕ) : ℝ[X] :=
  ∏ j ∈ (Finset.Icc 0 r).erase i,
    Polynomial.C (((i : ℝ) - (j : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℝ))

private lemma iterate_derivative_comp_linear (Q : ℝ[X]) (a b : ℝ) :
    ∀ ℓ : ℕ, Polynomial.derivative^[ℓ] (Q.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
      Polynomial.C (a ^ ℓ) *
        ((Polynomial.derivative^[ℓ] Q).comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) :=
  fun ℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
          Polynomial.derivative_comp, Function.iterate_succ_apply']
        have hd : Polynomial.derivative (Polynomial.C a * Polynomial.X + Polynomial.C b) =
            Polynomial.C a := by simp
        rw [hd]; simp only [pow_succ, map_mul]; ring

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    ∀ ℓ : ℕ, Polynomial.derivative^[ℓ] (∑ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative^[ℓ] (f i) := fun ℓ ↦ by
  induction ℓ with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Function.iterate_succ_apply' _ _ _).symm

private lemma iterate_derivative_C_mul (c : ℝ) (P : ℝ[X]) :
    ∀ ℓ : ℕ, Polynomial.derivative^[ℓ] (Polynomial.C c * P) =
      Polynomial.C c * Polynomial.derivative^[ℓ] P := fun ℓ ↦ by
  induction ℓ with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
        Function.iterate_succ_apply']

/-- Uniform-in-`h` upper bound `globalSmoothInd x u r xStar r ≤ C * M ^ 2` for bounded data
`|u m| ≤ M` on a uniform grid `x m = c + m * h`. -/
theorem globalSmoothInd_top_le_const (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x u : ℕ → ℝ} {c h xStar M : ℝ},
      0 < h → (∀ m, x m = c + (m : ℝ) * h) → greedyLeft x r xStar r = 0 →
      0 ≤ M → (∀ m ≤ r, |u m| ≤ M) → globalSmoothInd x u r xStar r ≤ C * M ^ 2 := by
  let Q : ℕ → ℕ → ℝ[X] := fun ℓ i ↦ Polynomial.derivative^[ℓ] (lagrangeRefPoly r i)
  let bnd : ℕ → ℕ → ℝ := fun ℓ i ↦
    ∑ d ∈ Finset.range ((Q ℓ i).natDegree + 1), |(Q ℓ i).coeff d| * (r : ℝ) ^ d
  let B : ℕ → ℝ := fun ℓ ↦ ∑ i ∈ Finset.Icc 0 r, bnd ℓ i
  refine ⟨1 + ∑ ℓ ∈ Finset.Icc 1 r, B ℓ ^ 2, by positivity, ?_⟩
  intro x u c h xStar M hh hx hleft hM hu
  have hx_inj : Set.InjOn x (Finset.Icc 0 r) := by
    intro i _ j _ hij; rw [hx i, hx j] at hij
    have hmul : ((i : ℝ) - (j : ℝ)) * h = 0 := by linarith
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hh.ne'))
  let lin : ℝ[X] := Polynomial.C h⁻¹ * Polynomial.X + Polynomial.C (-c * h⁻¹)
  have hlin_eval : ∀ t : ℝ, lin.eval t = (t - c) / h := fun t ↦ by
    simp only [lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hh.ne']; ring
  let P : ℝ[X] := ∑ i ∈ Finset.Icc 0 r, Polynomial.C (u i) * (lagrangeRefPoly r i).comp lin
  have hdeg_ref : ∀ i ∈ Finset.Icc 0 r, (lagrangeRefPoly r i).natDegree ≤ r := by
    intro i hi
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.Icc 0 r).erase i,
        (Polynomial.C (((i : ℝ) - (j : ℝ))⁻¹) *
          (Polynomial.X - Polynomial.C (j : ℝ))).natDegree ≤ 1 := fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (by compute_degree!)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hi, Nat.card_Icc]
    omega
  have hdeg_P : P.natDegree ≤ r := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le r, fun i hi ↦ (Polynomial.natDegree_C_mul_le _ _).trans ?_⟩
    rw [Polynomial.natDegree_comp]
    have hlin_deg : lin.natDegree ≤ 1 := by dsimp [lin]; compute_degree!
    exact (Nat.mul_le_mul_left _ hlin_deg).trans (by simpa using hdeg_ref i hi)
  have hP_interp : extrapPoly x u 0 r = P := by
    have hu_eq : ∀ m ∈ Finset.Icc 0 r, u m = P.eval (x m) := by
      intro m hm
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, hlin_eval, hx m]
      have hxm : (c + (m : ℝ) * h - c) / h = (m : ℝ) := by field_simp [hh.ne']; ring
      rw [hxm, ← Finset.add_sum_erase _ _ hm]
      have hself : (lagrangeRefPoly r m).eval (m : ℝ) = 1 := by
        rw [lagrangeRefPoly, Polynomial.eval_prod]
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hneR : (m : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr
          fun h0 ↦ (Finset.mem_erase.mp hj).1.symm (Nat.cast_injective h0)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
        exact inv_mul_cancel₀ hneR
      have hother : ∑ i ∈ (Finset.Icc 0 r).erase m,
          u i * (lagrangeRefPoly r i).eval (m : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [lagrangeRefPoly, Polynomial.eval_prod, Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hm⟩) (by simp), mul_zero]
      rw [hself, mul_one, hother, add_zero]
    rw [extrapPoly_def, zero_add, Lagrange.interpolate_eq_of_values_eq_on _ _ hu_eq,
      ← zero_add r, ← extrapPoly_def]
    exact extrapPoly_eq_of_natDegree_le (by simpa using hx_inj) hdeg_P
  have hx10 : x 1 - x 0 = h := by rw [hx 1, hx 0]; ring
  rw [globalSmoothInd_def, hleft, hP_interp, jiangShuInd_def, hx10, hx 0, hx r]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hterm_le : ∀ ℓ ∈ Finset.Icc 1 r,
      ∫ t in c..(c + (r : ℝ) * h), h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] P).eval t) ^ 2 ≤
        (r : ℝ) * (B ℓ ^ 2 * M ^ 2) := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hB_nn : 0 ≤ B ℓ := Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg r) _)
    have hpt : ∀ t ∈ Set.Icc c (c + (r : ℝ) * h),
        h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] P).eval t) ^ 2 ≤
          h⁻¹ * (B ℓ ^ 2 * M ^ 2) := by
      intro t ht
      have ht_lin : |lin.eval t| ≤ (r : ℝ) := by
        rw [hlin_eval, abs_div, abs_of_pos hh]
        refine (div_le_iff₀ hh).mpr ?_
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
      have hP_der : Polynomial.derivative^[ℓ] P = ∑ i ∈ Finset.Icc 0 r,
          Polynomial.C (u i * h⁻¹ ^ ℓ) * ((Q ℓ i).comp lin) := by
        dsimp [P, Q]; rw [iterate_derivative_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iterate_derivative_C_mul, iterate_derivative_comp_linear, ← mul_assoc,
          ← Polynomial.C_mul]
      have hderiv_eval : |(Polynomial.derivative^[ℓ] P).eval t| ≤ h⁻¹ ^ ℓ * M * B ℓ := by
        rw [hP_der, Polynomial.eval_finsetSum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsum_i : ∑ i ∈ Finset.Icc 0 r,
            |(Polynomial.C (u i * h⁻¹ ^ ℓ) * ((Q ℓ i).comp lin)).eval t| ≤
            ∑ i ∈ Finset.Icc 0 r, h⁻¹ ^ ℓ * M * bnd ℓ i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) ℓ)]
          have hpoly_le : |(Q ℓ i).eval (lin.eval t)| ≤ bnd ℓ i := by
            rw [Polynomial.eval_eq_sum_range]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_lin d)
              (abs_nonneg _)
          calc |u i| * h⁻¹ ^ ℓ * |(Q ℓ i).eval (lin.eval t)|
              ≤ M * h⁻¹ ^ ℓ * bnd ℓ i :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hu i (Finset.mem_Icc.mp hi).2)
                  (by positivity)) hpoly_le (abs_nonneg _) (by positivity)
            _ = h⁻¹ ^ ℓ * M * bnd ℓ i := by ring
        refine hsum_i.trans_eq ?_; dsimp [B]; rw [Finset.mul_sum]
      have hsq : ((Polynomial.derivative^[ℓ] P).eval t) ^ 2 ≤
          (h⁻¹ ^ ℓ) ^ 2 * (B ℓ ^ 2 * M ^ 2) :=
        (sq_le_sq.mpr (hderiv_eval.trans_eq
          (abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hM) hB_nn)).symm)).trans_eq
          (by ring)
      have hpow : h ^ (2 * ℓ - 1) * (h⁻¹ ^ ℓ) ^ 2 = h⁻¹ := by
        have h2ℓ : ℓ * 2 = (2 * ℓ - 1) + 1 := by omega
        rw [← pow_mul, h2ℓ, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow,
          one_mul]
      calc h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] P).eval t) ^ 2
          ≤ h ^ (2 * ℓ - 1) * ((h⁻¹ ^ ℓ) ^ 2 * (B ℓ ^ 2 * M ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (pow_nonneg hh.le _)
        _ = h⁻¹ * (B ℓ ^ 2 * M ^ 2) := by rw [← mul_assoc, hpow]
    have hint_le : ∫ t in c..(c + (r : ℝ) * h),
          h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] P).eval t) ^ 2 ≤
        ∫ _ in c..(c + (r : ℝ) * h), h⁻¹ * (B ℓ ^ 2 * M ^ 2) :=
      intervalIntegral.integral_mono_on (by nlinarith)
        (Continuous.intervalIntegrable (by fun_prop) c (c + (r : ℝ) * h))
        (continuous_const.intervalIntegrable c (c + (r : ℝ) * h)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show c + (r : ℝ) * h - c = (r : ℝ) * h by ring] at hint_le
    refine hint_le.trans_eq ?_; field_simp [hh.ne']
  have hsum_le : ∑ ℓ ∈ Finset.Icc 1 r,
      ∫ t in c..(c + (r : ℝ) * h), h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] P).eval t) ^ 2 ≤
      (r : ℝ) * ((∑ ℓ ∈ Finset.Icc 1 r, B ℓ ^ 2) * M ^ 2) :=
    (Finset.sum_le_sum hterm_le).trans_eq (by rw [← Finset.mul_sum, ← Finset.sum_mul])
  calc (1 / (r : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 r,
        ∫ t in c..(c + (r : ℝ) * h), h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] P).eval t) ^ 2
      ≤ (1 / (r : ℝ)) * ((r : ℝ) * ((∑ ℓ ∈ Finset.Icc 1 r, B ℓ ^ 2) * M ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (∑ ℓ ∈ Finset.Icc 1 r, B ℓ ^ 2) * M ^ 2 := by field_simp [hrpos.ne']
    _ ≤ (1 + ∑ ℓ ∈ Finset.Icc 1 r, B ℓ ^ 2) * M ^ 2 := by nlinarith [sq_nonneg M]

/-- Five-step recursive third-order error bound when weights `1 - ω 1, 1 - ω 2` are `O(h^2)` and
weights `ω 3, ω 4, ω 5` are `O(h^6)`. -/
theorem weightedExtrapRec_five_error_le {p ω : ℕ → ℝ} {uTrue h A₀ A₁ A₂ A₃ B₁ B₂ : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hω : ∀ k ∈ Finset.Icc 1 5, ω k ∈ Set.Icc 0 1)
    (hp0 : |p 0 - uTrue| ≤ A₀ * h) (hp1 : |p 1 - uTrue| ≤ A₁ * h ^ 2)
    (hp2 : |p 2 - uTrue| ≤ A₂ * h ^ 3)
    (hp3 : |p 3 - uTrue| ≤ A₃) (hp4 : |p 4 - uTrue| ≤ A₃) (hp5 : |p 5 - uTrue| ≤ A₃)
    (h1w1 : 1 - ω 1 ≤ B₁ * h ^ 2) (h1w2 : 1 - ω 2 ≤ B₁ * h ^ 2)
    (hw3 : ω 3 ≤ B₂ * h ^ 6) (hw4 : ω 4 ≤ B₂ * h ^ 6) (hw5 : ω 5 ≤ B₂ * h ^ 6) :
    |weightedExtrapRec p ω 5 - uTrue| ≤
      (B₁ ^ 2 * A₀ + B₁ * A₁ + A₂ + 3 * B₂ * (A₀ + A₁ + A₂ + 2 * A₃)) * h ^ 3 := by
  have hw_mem : ∀ k, 1 ≤ k → k ≤ 5 → 0 ≤ ω k ∧ ω k ≤ 1 :=
    fun k hk1 hk5 ↦ hω k (Finset.mem_Icc.mpr ⟨hk1, hk5⟩)
  have h1w_mem : ∀ k, 1 ≤ k → k ≤ 5 → 0 ≤ 1 - ω k ∧ 1 - ω k ≤ 1 := fun k hk1 hk5 ↦ by
    rcases hw_mem k hk1 hk5 with ⟨h0, h1⟩; exact ⟨sub_nonneg.mpr h1, sub_le_self 1 h0⟩
  have hstep : ∀ k, 1 ≤ k → k ≤ 5 → weightedExtrapRec p ω k - uTrue =
      (1 - ω k) * (weightedExtrapRec p ω (k - 1) - uTrue) + ω k * (p k - uTrue) := by
    intro k hk1 _; rcases k with _ | m; · omega
    simp only [weightedExtrapRec_succ, Nat.add_sub_cancel]; ring
  have h2_bound : |weightedExtrapRec p ω 2 - uTrue| ≤ A₀ + A₁ + A₂ := by
    have h0 : |weightedExtrapRec p ω 0 - uTrue| ≤ A₀ := by
      rw [weightedExtrapRec_zero]; exact hp0.trans (by nlinarith)
    have h1 : |weightedExtrapRec p ω 1 - uTrue| ≤ A₀ + A₁ := by
      rw [hstep 1 le_rfl (by omega), Nat.sub_self]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (h1w_mem 1 le_rfl (by omega)).1,
        abs_of_nonneg (hw_mem 1 le_rfl (by omega)).1]
      have hp1' : |p 1 - uTrue| ≤ A₁ :=
        hp1.trans (mul_le_of_le_one_right hA₁ (pow_le_one₀ (n := 2) hh0 hh1))
      nlinarith [(h1w_mem 1 le_rfl (by omega)).2, (hw_mem 1 le_rfl (by omega)).2,
        abs_nonneg (p 1 - uTrue)]
    rw [hstep 2 (by omega) (by omega)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (h1w_mem 2 (by omega) (by omega)).1,
      abs_of_nonneg (hw_mem 2 (by omega) (by omega)).1]
    have hp2' : |p 2 - uTrue| ≤ A₂ :=
      hp2.trans (mul_le_of_le_one_right hA₂ (pow_le_one₀ (n := 3) hh0 hh1))
    nlinarith [(h1w_mem 2 (by omega) (by omega)).2, (hw_mem 2 (by omega) (by omega)).2,
      abs_nonneg (p 2 - uTrue)]
  have h2_cub : |weightedExtrapRec p ω 2 - uTrue| ≤ (B₁ ^ 2 * A₀ + B₁ * A₁ + A₂) * h ^ 3 := by
    rw [show weightedExtrapRec p ω 2 - uTrue = (1 - ω 2) * (1 - ω 1) * (p 0 - uTrue) +
        (1 - ω 2) * ω 1 * (p 1 - uTrue) + ω 2 * (p 2 - uTrue) by
      rw [hstep 2 (by omega) (by omega), hstep 1 le_rfl (by omega), Nat.sub_self,
        weightedExtrapRec_zero]; ring]
    have ht1 : |(1 - ω 2) * (1 - ω 1) * (p 0 - uTrue)| ≤ B₁ ^ 2 * A₀ * h ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (h1w_mem 2 (by omega) (by omega)).1,
        abs_of_nonneg (h1w_mem 1 le_rfl (by omega)).1]
      have hprod := mul_le_mul h1w2 h1w1 (h1w_mem 1 le_rfl (by omega)).1
        (mul_nonneg hB₁ (sq_nonneg h))
      have hh5 : h ^ 4 * h ≤ h ^ 3 := (by ring : h ^ 4 * h = h ^ 3 * h ^ 2).trans_le
        ((mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hh0 hh1)
          (pow_nonneg hh0 3)).trans_eq (mul_one _))
      exact (mul_le_mul hprod hp0 (abs_nonneg _) (by positivity)).trans
        ((by ring : B₁ * h ^ 2 * (B₁ * h ^ 2) * (A₀ * h) = B₁ ^ 2 * A₀ * (h ^ 4 * h)).trans_le
          (mul_le_mul_of_nonneg_left hh5 (by positivity)))
    have ht2 : |(1 - ω 2) * ω 1 * (p 1 - uTrue)| ≤ B₁ * A₁ * h ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (h1w_mem 2 (by omega) (by omega)).1,
        abs_of_nonneg (hw_mem 1 le_rfl (by omega)).1]
      have hprod := mul_le_mul h1w2 (hw_mem 1 le_rfl (by omega)).2
        (hw_mem 1 le_rfl (by omega)).1 (mul_nonneg hB₁ (sq_nonneg h))
      have hh4 : h ^ 2 * h ^ 2 ≤ h ^ 3 := by nlinarith [pow_nonneg hh0 3]
      exact (mul_le_mul hprod hp1 (abs_nonneg _) (by positivity)).trans
        ((by ring : B₁ * h ^ 2 * 1 * (A₁ * h ^ 2) = B₁ * A₁ * (h ^ 2 * h ^ 2)).trans_le
          (mul_le_mul_of_nonneg_left hh4 (by positivity)))
    have ht3 : |ω 2 * (p 2 - uTrue)| ≤ A₂ * h ^ 3 := by
      rw [abs_mul, abs_of_nonneg (hw_mem 2 (by omega) (by omega)).1]
      exact (mul_le_mul (hw_mem 2 (by omega) (by omega)).2 hp2 (abs_nonneg _) zero_le_one).trans_eq
        (by ring)
    have := abs_add_le ((1 - ω 2) * (1 - ω 1) * (p 0 - uTrue)) ((1 - ω 2) * ω 1 * (p 1 - uTrue))
    have := abs_add_le ((1 - ω 2) * (1 - ω 1) * (p 0 - uTrue) +
      (1 - ω 2) * ω 1 * (p 1 - uTrue)) (ω 2 * (p 2 - uTrue))
    linarith
  let M : ℝ := A₀ + A₁ + A₂ + A₃
  have hjump : ∀ k, 3 ≤ k → k ≤ 5 → |p k - uTrue| ≤ A₃ → ω k ≤ B₂ * h ^ 6 →
      |weightedExtrapRec p ω (k - 1) - uTrue| ≤ M →
      |weightedExtrapRec p ω k - uTrue| ≤ M ∧
        |weightedExtrapRec p ω k - uTrue| - |weightedExtrapRec p ω (k - 1) - uTrue| ≤
          B₂ * (A₀ + A₁ + A₂ + 2 * A₃) * h ^ 3 := by
    intro k hk3 hk5 hpk hwk hprev
    have hk1 : 1 ≤ k := by omega
    rw [hstep k hk1 hk5]
    have htri : |(1 - ω k) * (weightedExtrapRec p ω (k - 1) - uTrue) + ω k * (p k - uTrue)| ≤
        (1 - ω k) * |weightedExtrapRec p ω (k - 1) - uTrue| + ω k * |p k - uTrue| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (h1w_mem k hk1 hk5).1,
        abs_of_nonneg (hw_mem k hk1 hk5).1]
    refine ⟨?_, ?_⟩
    · have : A₃ ≤ M := by dsimp [M]; linarith
      nlinarith [hpk.trans this, (h1w_mem k hk1 hk5).1, (hw_mem k hk1 hk5).1]
    · have hh6 : h ^ 6 ≤ h ^ 3 := (by ring : h ^ 6 = h ^ 3 * h ^ 3).trans_le
        ((mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) hh0 hh1)
          (pow_nonneg hh0 3)).trans_eq (mul_one _))
      calc |(1 - ω k) * (weightedExtrapRec p ω (k - 1) - uTrue) + ω k * (p k - uTrue)| -
            |weightedExtrapRec p ω (k - 1) - uTrue|
          ≤ ω k * |p k - uTrue| - ω k * |weightedExtrapRec p ω (k - 1) - uTrue| := by linarith
        _ ≤ ω k * |p k - uTrue| :=
            sub_le_self _ (mul_nonneg (hw_mem k hk1 hk5).1 (abs_nonneg _))
        _ ≤ (B₂ * h ^ 6) * A₃ := mul_le_mul hwk hpk (abs_nonneg _) (by positivity)
        _ ≤ (B₂ * h ^ 3) * (A₀ + A₁ + A₂ + 2 * A₃) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hh6 hB₂) (by linarith) hA₃ (by positivity)
        _ = B₂ * (A₀ + A₁ + A₂ + 2 * A₃) * h ^ 3 := by ring
  have h2M : |weightedExtrapRec p ω 2 - uTrue| ≤ M := by dsimp [M]; linarith
  obtain ⟨h3M, hd3⟩ := hjump 3 le_rfl (by omega) hp3 hw3 h2M
  obtain ⟨h4M, hd4⟩ := hjump 4 (by omega) (by omega) hp4 hw4 h3M
  obtain ⟨_, hd5⟩ := hjump 5 (by omega) le_rfl hp5 hw5 h4M
  linarith

/-- Perturbation bound between step `5` and step `2` of `weightedExtrapRec` when `ω 3, ω 4, ω 5`
are bounded above by `δ`. -/
theorem weightedExtrapRec_five_sub_two_le {p ω : ℕ → ℝ} {uTrue M δ : ℝ} (hδ : 0 ≤ δ)
    (hω : ∀ k ∈ Finset.Icc 1 5, ω k ∈ Set.Icc 0 1)
    (hp : ∀ k ≤ 5, |p k - uTrue| ≤ M)
    (hw3 : ω 3 ≤ δ) (hw4 : ω 4 ≤ δ) (hw5 : ω 5 ≤ δ) :
    |weightedExtrapRec p ω 5 - weightedExtrapRec p ω 2| ≤ 6 * M * δ := by
  have hbound : ∀ k ≤ 5, |weightedExtrapRec p ω k - uTrue| ≤ M := by
    intro k
    induction k with
    | zero => intro _; rw [weightedExtrapRec_zero]; exact hp 0 (Nat.zero_le 5)
    | succ n ih =>
        intro hn
        rcases hω (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩) with ⟨h0, h1⟩
        rw [weightedExtrapRec_succ, show (1 - ω (n + 1)) * weightedExtrapRec p ω n +
            ω (n + 1) * p (n + 1) - uTrue = (1 - ω (n + 1)) * (weightedExtrapRec p ω n - uTrue) +
            ω (n + 1) * (p (n + 1) - uTrue) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0]
        nlinarith [ih (Nat.le_of_succ_le hn), hp (n + 1) hn]
  have hstep : ∀ k, 3 ≤ k → k ≤ 5 → ω k ≤ δ →
      |weightedExtrapRec p ω k - weightedExtrapRec p ω (k - 1)| ≤ 2 * M * δ := by
    intro k hk3 hk5 hwk
    rcases k with _ | n
    · omega
    · simp only [weightedExtrapRec_succ, Nat.add_sub_cancel]
      rw [show (1 - ω (n + 1)) * weightedExtrapRec p ω n + ω (n + 1) * p (n + 1) -
          weightedExtrapRec p ω n =
          ω (n + 1) * ((p (n + 1) - uTrue) - (weightedExtrapRec p ω n - uTrue)) by ring,
        abs_mul, abs_of_nonneg (hω (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hk5⟩)).1]
      have hdiff : |(p (n + 1) - uTrue) - (weightedExtrapRec p ω n - uTrue)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hp (n + 1) hk5, hbound n (by omega)])
      exact (mul_le_mul hwk hdiff (abs_nonneg _) hδ).trans_eq (by ring)
  have hd3 := hstep 3 le_rfl (by omega) hw3
  have hd4 := hstep 4 (by omega) (by omega) hw4
  have hd5 := hstep 5 (by omega) le_rfl hw5
  have h52 : weightedExtrapRec p ω 5 - weightedExtrapRec p ω 2 =
      ((weightedExtrapRec p ω 5 - weightedExtrapRec p ω 4) +
        (weightedExtrapRec p ω 4 - weightedExtrapRec p ω 3)) +
        (weightedExtrapRec p ω 3 - weightedExtrapRec p ω 2) := by ring
  have := h52 ▸ abs_add_le ((weightedExtrapRec p ω 5 - weightedExtrapRec p ω 4) +
    (weightedExtrapRec p ω 4 - weightedExtrapRec p ω 3))
    (weightedExtrapRec p ω 3 - weightedExtrapRec p ω 2)
  have := abs_add_le (weightedExtrapRec p ω 5 - weightedExtrapRec p ω 4)
    (weightedExtrapRec p ω 4 - weightedExtrapRec p ω 3)
  linarith

end UniformGridHelpers

end Papers.arxiv_2501_17106
