module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Base Case `n = 6`: Modified Weight and KKT Analysis

This module develops (in `namespace Papers.«arxiv-2512.03489»`) the modified length weight `phi6`,
its discrete Fourier matrix `phi6Mat`, the associated Karush--Kuhn--Tucker system `IsSixKKTSol`,
and the complete proof that `IsSixKKTSol` admits no solutions.

## Main declarations

* `phi6`, `phi6_def`, `phi6_even`, `phi6_nonneg`:
  the modified length weight `(0, 1, 2, 1, 2, 1)` on `ZMod 6`.
* `phi6Mat`, `isSymm_phi6Mat`, `four_mul_phi6Mat_mulVec`:
  the `6 × 6` real symmetric matrix `\Phi(6)` and its action on vectors in `\mathbb{R}^6`.
* `IsSixKKTSol`, `isSixKKTSol_def`, `isSixKKTSol_iff`:
  the `n = 6` KKT stationarity, normalization, nonnegativity, and complementarity system.
* `not_exists_isSixKKTSol_opposite_eq`: nonexistence of KKT solutions with pairwise equal opposite
  coordinates `\lambda_j = \lambda_{j+3}`.
* `not_exists_isSixKKTSol_opposite_ne`: nonexistence of KKT solutions with at least one unequal
  opposite pair `\lambda_{j_0} \neq \lambda_{j_0+3}`.
* `not_exists_isSixKKTSol`: global nonexistence of solutions to `IsSixKKTSol`.

## Source correspondence

Corresponds to Section 3 (`n = 6` KKT analysis, lines 349--607) of
`LSI_on_a_tower_of_Z_n.tex`:
* `\label{Thm: Log Sobolev inequality n=6}`: `phi6`, `phi6Mat`.
* `\eqref{Eqns: Lagrange for n=6, (0,1,2,1,2,1)}`: `IsSixKKTSol`.
* `\label{Lem: pairwise-opposite-equality, n=6}`: `not_exists_isSixKKTSol_opposite_eq`.
* `\label{Lem: one opposite pair unequal, n=6}`: `not_exists_isSixKKTSol_opposite_ne`.
-/

@[expose] public section

open Real Finset Filter
open scoped Topology Matrix

namespace Papers.arxiv_2512_03489

section WeightAndMatrix

/-- Modified length weight `\phi_6` on `ZMod 6`, taking values `(0, 1, 2, 1, 2, 1)` on
`0, 1, 2, 3, 4, 5`. -/
noncomputable def phi6 (j : ZMod 6) : ℝ :=
  if j = 3 then 1 else min (j.val : ℝ) (6 - j.val)

/-- Unfolding identity for `phi6`. -/
theorem phi6_def (j : ZMod 6) :
    phi6 j = if j = 3 then 1 else min (j.val : ℝ) (6 - j.val) := rfl

@[simp, grind =]
theorem phi6_zero : phi6 0 = 0 := by
  rw [phi6_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  rw [show (0 : ZMod 6).val = 0 by decide]; norm_num

@[simp, grind =]
theorem phi6_one : phi6 1 = 1 := by
  rw [phi6_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  rw [show (1 : ZMod 6).val = 1 by decide]; norm_num

@[simp, grind =]
theorem phi6_two : phi6 2 = 2 := by
  rw [phi6_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  rw [show (2 : ZMod 6).val = 2 by decide]; norm_num

@[simp, grind =]
theorem phi6_three : phi6 3 = 1 := by
  rw [phi6_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp, grind =]
theorem phi6_four : phi6 4 = 2 := by
  rw [phi6_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  rw [show (4 : ZMod 6).val = 4 by decide]; norm_num

@[simp, grind =]
theorem phi6_five : phi6 5 = 1 := by
  rw [phi6_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  rw [show (5 : ZMod 6).val = 5 by decide]; norm_num

private lemma zmod6_cases (P : ZMod 6 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (j : ZMod 6) : P j := by
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- The modified weight `phi6` is even on `ZMod 6`. -/
theorem phi6_even (j : ZMod 6) : phi6 (-j) = phi6 j := by
  refine zmod6_cases (fun k ↦ phi6 (-k) = phi6 k) ?_ ?_ ?_ ?_ ?_ ?_ j
  · simp
  · rw [show -(1 : ZMod 6) = 5 by decide]; simp
  · rw [show -(2 : ZMod 6) = 4 by decide]; simp
  · rw [show -(3 : ZMod 6) = 3 by decide]
  · rw [show -(4 : ZMod 6) = 2 by decide]; simp
  · rw [show -(5 : ZMod 6) = 1 by decide]; simp

/-- The modified weight `phi6` is pointwise nonnegative on `ZMod 6`. -/
theorem phi6_nonneg (j : ZMod 6) : 0 ≤ phi6 j := by
  refine zmod6_cases (fun k ↦ 0 ≤ phi6 k) ?_ ?_ ?_ ?_ ?_ ?_ j <;> simp

/-- The `6 × 6` real matrix `\Phi(6) = \frac{1}{6} F_6 \mathrm{diag}(\phi_6) F_6^{-1}`
associated with the modified weight `phi6`. -/
noncomputable def phi6Mat : Matrix (ZMod 6) (ZMod 6) ℝ :=
  Matrix.of fun j k ↦ if j = k then 7 / 36 else if k = j + 3 then 1 / 36 else -(1 / 18)

/-- Unfolding identity for `phi6Mat`. -/
theorem phi6Mat_def :
    phi6Mat =
      Matrix.of fun j k ↦ if j = k then 7 / 36 else if k = j + 3 then 1 / 36 else -(1 / 18) :=
  rfl

/-- Entry evaluation lemma for `phi6Mat`. -/
@[simp, grind =]
theorem phi6Mat_apply (j k : ZMod 6) :
    phi6Mat j k = if j = k then 7 / 36 else if k = j + 3 then 1 / 36 else -(1 / 18) := rfl

private lemma zmod6_add_three_ne (j : ZMod 6) : j + 3 ≠ j := by
  intro h
  have h3 : (3 : ZMod 6) = 0 := by linear_combination h
  exact absurd h3 (by decide)

private lemma zmod6_add_three_add_three (j : ZMod 6) : j + 3 + 3 = j := by
  rw [add_assoc, show (3 + 3 : ZMod 6) = 0 by decide, add_zero]

private lemma zmod6_add_three_eq_iff (j k : ZMod 6) : k = j + 3 ↔ j = k + 3 := by
  constructor <;> rintro rfl <;> exact (zmod6_add_three_add_three _).symm

/-- Symmetry of the `6 × 6` matrix `phi6Mat`. -/
theorem isSymm_phi6Mat : phi6Mat.IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, phi6Mat_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hkj : k ≠ j := Ne.symm hjk
    simp [hjk, hkj, zmod6_add_three_eq_iff]

private lemma zmod6_sum_split (f : ZMod 6 → ℝ) (j : ZMod 6) :
    ∑ k : ZMod 6, f k =
      f j + f (j + 3) + ∑ k ∈ (Finset.univ.erase j).erase (j + 3), f k := by
  have hj : j ∈ (Finset.univ : Finset (ZMod 6)) := Finset.mem_univ j
  have hj3 : j + 3 ∈ (Finset.univ : Finset (ZMod 6)).erase j :=
    Finset.mem_erase.mpr ⟨zmod6_add_three_ne j, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f hj, ← Finset.add_sum_erase _ f hj3]
  ring

private lemma zmod6_sum_six (f : ZMod 6 → ℝ) :
    ∑ k : ZMod 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  have hne : (0 : ZMod 6) ∉ ({1, 2, 3, 4, 5} : Finset (ZMod 6)) ∧
      (1 : ZMod 6) ∉ ({2, 3, 4, 5} : Finset (ZMod 6)) ∧
      (2 : ZMod 6) ∉ ({3, 4, 5} : Finset (ZMod 6)) ∧
      (3 : ZMod 6) ∉ ({4, 5} : Finset (ZMod 6)) ∧
      (4 : ZMod 6) ≠ (5 : ZMod 6) := by decide
  rw [Finset.sum_insert hne.1, Finset.sum_insert hne.2.1, Finset.sum_insert hne.2.2.1,
    Finset.sum_insert hne.2.2.2.1, Finset.sum_pair hne.2.2.2.2]
  ring

private lemma zmod6_sum_three_pairs (f : ZMod 6 → ℝ) (j₀ : ZMod 6) :
    ∑ k : ZMod 6, f k =
      (f j₀ + f (j₀ + 3)) + (f (j₀ + 1) + f (j₀ + 4)) + (f (j₀ + 2) + f (j₀ + 5)) := by
  rw [← Equiv.sum_comp (Equiv.addLeft j₀), zmod6_sum_six]
  simp only [Equiv.coe_addLeft, add_zero]
  ring

/-- Exact coordinatewise formula for `4 * (phi6Mat *ᵥ lam) j`. -/
theorem four_mul_phi6Mat_mulVec (lam : ZMod 6 → ℝ) (j : ZMod 6) :
    4 * (phi6Mat *ᵥ lam) j =
      (7 / 9 : ℝ) * lam j -
        (2 / 9) * ∑ k ∈ (Finset.univ.erase j).erase (j + 3), lam k +
        (1 / 9) * lam (j + 3) := by
  rw [Matrix.mulVec]
  change 4 * (∑ k : ZMod 6, phi6Mat j k * lam k) = _
  rw [zmod6_sum_split (fun k ↦ phi6Mat j k * lam k) j]
  have hjj : phi6Mat j j * lam j = (7 / 36 : ℝ) * lam j := by simp
  have hjj3 : phi6Mat j (j + 3) * lam (j + 3) = (1 / 36 : ℝ) * lam (j + 3) := by
    simp [phi6Mat_apply, (zmod6_add_three_ne j).symm]
  have hrest :
      ∑ k ∈ (Finset.univ.erase j).erase (j + 3), phi6Mat j k * lam k =
        ∑ k ∈ (Finset.univ.erase j).erase (j + 3), -(1 / 18 : ℝ) * lam k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : k ≠ j + 3 := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [phi6Mat_apply, hkj.symm, hk3]
  rw [hjj, hjj3, hrest, ← Finset.mul_sum]
  ring

end WeightAndMatrix

section KKTPredicate

/-- The `n = 6` Karush--Kuhn--Tucker stationarity, normalization, nonnegativity, and complementary
slackness system for `phi6Mat` on `ZMod 6`. -/
def IsSixKKTSol (lam nu : ZMod 6 → ℝ) : Prop :=
  (∀ j : ZMod 6, -(2 / 3 : ℝ) * (lam j * Real.log (lam j)) +
    ((7 / 9) * lam j - (2 / 9) * ∑ k ∈ (Finset.univ.erase j).erase (j + 3), lam k +
      (1 / 9) * lam (j + 3)) - nu j = 0) ∧
  (0 < ∑ k : ZMod 6, lam k ^ 2 ∧ ∑ k : ZMod 6, lam k ^ 2 < 6) ∧
  (∀ j : ZMod 6, 0 ≤ lam j) ∧
  (∀ j : ZMod 6, lam j * nu j = 0) ∧
  (∀ j : ZMod 6, 0 ≤ nu j)

/-- Unfolding equality for `IsSixKKTSol`. -/
theorem isSixKKTSol_def (lam nu : ZMod 6 → ℝ) :
    IsSixKKTSol lam nu =
      ((∀ j : ZMod 6, -(2 / 3 : ℝ) * (lam j * Real.log (lam j)) +
        ((7 / 9) * lam j - (2 / 9) * ∑ k ∈ (Finset.univ.erase j).erase (j + 3), lam k +
          (1 / 9) * lam (j + 3)) - nu j = 0) ∧
      (0 < ∑ k : ZMod 6, lam k ^ 2 ∧ ∑ k : ZMod 6, lam k ^ 2 < 6) ∧
      (∀ j : ZMod 6, 0 ≤ lam j) ∧
      (∀ j : ZMod 6, lam j * nu j = 0) ∧
      (∀ j : ZMod 6, 0 ≤ nu j)) :=
  rfl

/-- Logical equivalence unfolding `IsSixKKTSol`. -/
@[simp, grind =]
theorem isSixKKTSol_iff (lam nu : ZMod 6 → ℝ) :
    IsSixKKTSol lam nu ↔
      (∀ j : ZMod 6, -(2 / 3 : ℝ) * (lam j * Real.log (lam j)) +
        ((7 / 9) * lam j - (2 / 9) * ∑ k ∈ (Finset.univ.erase j).erase (j + 3), lam k +
          (1 / 9) * lam (j + 3)) - nu j = 0) ∧
      (0 < ∑ k : ZMod 6, lam k ^ 2 ∧ ∑ k : ZMod 6, lam k ^ 2 < 6) ∧
      (∀ j : ZMod 6, 0 ≤ lam j) ∧
      (∀ j : ZMod 6, lam j * nu j = 0) ∧
      (∀ j : ZMod 6, 0 ≤ nu j) :=
  Iff.rfl

end KKTPredicate

section CalculusHelpers

private noncomputable def F6 (x : ℝ) : ℝ := -(2 / 3) * x * Real.log x + (2 / 3) * x

private noncomputable def G6 (x : ℝ) : ℝ := -(2 / 3) * x * Real.log x + (4 / 3) * x

private noncomputable def H6 (x : ℝ) : ℝ := -3 * x * Real.log x + 4 * x

private noncomputable def theta6 (x : ℝ) : ℝ := F6 x - F6 (2 - x)

private lemma hasDerivAt_F6 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt F6 (-(2 / 3) * Real.log x) x := by
  have h1 := ((hasDerivAt_id x).const_mul (-(2 / 3 : ℝ))).fun_mul (hasDerivAt_log hx)
  have h2 := (hasDerivAt_id x).const_mul (2 / 3 : ℝ)
  refine (h1.fun_add h2).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hx]
  ring

private lemma hasDerivAt_G6 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt G6 ((2 / 3) * (1 - Real.log x)) x := by
  have h1 := ((hasDerivAt_id x).const_mul (-(2 / 3 : ℝ))).fun_mul (hasDerivAt_log hx)
  have h2 := (hasDerivAt_id x).const_mul (4 / 3 : ℝ)
  refine (h1.fun_add h2).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hx]
  ring

private lemma hasDerivAt_H6 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt H6 (-3 * Real.log x + 1) x := by
  have h1 := ((hasDerivAt_id x).const_mul (-3 : ℝ)).fun_mul (hasDerivAt_log hx)
  have h2 := (hasDerivAt_id x).const_mul (4 : ℝ)
  refine (h1.fun_add h2).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hx]
  ring

private lemma hasDerivAt_theta6 {x : ℝ} (hx0 : x ≠ 0) (hx2 : 2 - x ≠ 0) :
    HasDerivAt theta6 (-(2 / 3) * Real.log (x * (2 - x))) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) x :=
    ((hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun t ↦ F6 (2 - t)) (-(2 / 3) * Real.log (2 - x) * (-1)) x :=
    (hasDerivAt_F6 hx2).comp x hsub
  refine ((hasDerivAt_F6 hx0).fun_sub hcomp).congr_deriv ?_
  rw [Real.log_mul hx0 hx2]
  ring

private lemma strictMonoOn_Ioc_zero_of_pos_deriv {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Set.Ioc 0 b))
    (hderiv : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo 0 b, 0 < f' x) : StrictMonoOn f (Set.Ioc 0 b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioc 0 b) hf ?_ ?_
  · rw [interior_Ioc]
    exact fun x hx ↦ (hderiv x hx).hasDerivWithinAt
  · rw [interior_Ioc]
    exact hpos

private lemma strictMonoOn_Ici_of_pos_deriv {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Set.Ici a))
    (hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioi a, 0 < f' x) : StrictMonoOn f (Set.Ici a) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ici a) hf ?_ ?_
  · rw [interior_Ici]
    exact fun x hx ↦ (hderiv x hx).hasDerivWithinAt
  · rw [interior_Ici]
    exact hpos

private lemma strictAntiOn_Ici_of_neg_deriv {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Set.Ici a))
    (hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioi a, f' x < 0) : StrictAntiOn f (Set.Ici a) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ici a) hf ?_ ?_
  · rw [interior_Ici]
    exact fun x hx ↦ (hderiv x hx).hasDerivWithinAt
  · rw [interior_Ici]
    exact hneg

private lemma pos_on_Ici_of_pos_deriv {f f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < f' x) (h1 : 0 < f 1) :
    ∀ x ∈ Set.Ici (1 : ℝ), 0 < f x := by
  have hmono : StrictMonoOn f (Set.Ici 1) := by
    refine strictMonoOn_Ici_of_pos_deriv ?_ (fun x hx ↦ hderiv x (by linarith [Set.mem_Ioi.mp hx]))
      hpos
    exact fun x hx ↦ (hderiv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hgt
  · exact h1
  · exact h1.trans (hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hx hgt)

private lemma pos_on_Ioi_of_pos_deriv {f f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < f' x) (h1 : 0 ≤ f 1) :
    ∀ x ∈ Set.Ioi (1 : ℝ), 0 < f x := by
  have hmono : StrictMonoOn f (Set.Ici 1) := by
    refine strictMonoOn_Ici_of_pos_deriv ?_ (fun x hx ↦ hderiv x (by linarith [Set.mem_Ioi.mp hx]))
      hpos
    exact fun x hx ↦ (hderiv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  intro x hx
  exact h1.trans_lt (hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) (Set.Ioi_subset_Ici_self hx) hx)

private lemma pos_on_Ici_of_deriv_div {f g : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (g x / x) x)
    (hg : ∀ x ∈ Set.Ici (1 : ℝ), 0 < g x) (h1 : 0 < f 1) :
    ∀ x ∈ Set.Ici (1 : ℝ), 0 < f x :=
  pos_on_Ici_of_pos_deriv hderiv
    (fun x hx ↦ div_pos (hg x (Set.Ioi_subset_Ici_self hx)) (lt_trans zero_lt_one hx)) h1

private lemma pos_on_Ioi_of_deriv_div {f g : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (g x / x) x)
    (hg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < g x) (h1 : 0 ≤ f 1) :
    ∀ x ∈ Set.Ioi (1 : ℝ), 0 < f x :=
  pos_on_Ioi_of_pos_deriv hderiv
    (fun x hx ↦ div_pos (hg x hx) (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))) h1

private lemma strictMonoOn_F6 : StrictMonoOn F6 (Set.Ioc 0 1) := by
  refine strictMonoOn_Ioc_zero_of_pos_deriv ?_ (fun x hx ↦ hasDerivAt_F6 hx.1.ne') ?_
  · exact fun x hx ↦ (hasDerivAt_F6 hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    have hlog : Real.log x < 0 := Real.log_neg hx.1 hx.2
    linarith

private lemma strictAntiOn_F6 : StrictAntiOn F6 (Set.Ici 1) := by
  refine strictAntiOn_Ici_of_neg_deriv ?_
      (fun x hx ↦ hasDerivAt_F6 (by linarith [Set.mem_Ioi.mp hx])) ?_
  · exact fun x hx ↦
      (hasDerivAt_F6 (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  · intro x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    linarith

private lemma strictMonoOn_G6 : StrictMonoOn G6 (Set.Ioc 0 (Real.exp 1)) := by
  refine strictMonoOn_Ioc_zero_of_pos_deriv ?_ (fun x hx ↦ hasDerivAt_G6 hx.1.ne') ?_
  · exact fun x hx ↦ (hasDerivAt_G6 hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    have hlog : Real.log x < 1 := by
      calc Real.log x < Real.log (Real.exp 1) := Real.log_lt_log hx.1 hx.2
        _ = 1 := Real.log_exp 1
    linarith

private lemma strictMonoOn_H6 : StrictMonoOn H6 (Set.Ioc 0 1) := by
  refine strictMonoOn_Ioc_zero_of_pos_deriv ?_ (fun x hx ↦ hasDerivAt_H6 hx.1.ne') ?_
  · exact fun x hx ↦ (hasDerivAt_H6 hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    have hlog : Real.log x < 0 := Real.log_neg hx.1 hx.2
    linarith

private lemma theta6_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : theta6 x < 0 := by
  have hmono : StrictMonoOn theta6 (Set.Ioc 0 1) := by
    refine strictMonoOn_Ioc_zero_of_pos_deriv ?_
        (fun y hy ↦ hasDerivAt_theta6 hy.1.ne' (by linarith [hy.2])) ?_
    · intro y hy
      exact (hasDerivAt_theta6 hy.1.ne' (by linarith [hy.2])).continuousAt.continuousWithinAt
    · intro y hy
      have hprod_pos : 0 < y * (2 - y) := mul_pos hy.1 (by linarith [hy.2])
      have hprod_lt : y * (2 - y) < 1 := by
        have hsq : 0 < (1 - y) ^ 2 := sq_pos_of_pos (by linarith [hy.2])
        linarith
      have hlog : Real.log (y * (2 - y)) < 0 := Real.log_neg hprod_pos hprod_lt
      linarith
  have h1 : theta6 1 = 0 := by
    simp only [theta6, F6]
    norm_num
  rw [← h1]
  exact hmono ⟨hx0, hx1.le⟩ ⟨zero_lt_one, le_rfl⟩ hx1

private lemma six_lt_exp_one_sq : (6 : ℝ) < Real.exp 1 ^ 2 := by
  have h := Real.exp_one_gt_d9
  nlinarith

private lemma three_lt_exp_one_sq : (3 : ℝ) < Real.exp 1 ^ 2 := by
  linarith [six_lt_exp_one_sq]

end CalculusHelpers

section OppositeEqAndSteps

private lemma isSixKKTSol_pair_eq {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu)
    (j : ZMod 6) :
    F6 (lam j) - nu j =
      (2 / 9 : ℝ) * (∑ k : ZMod 6, lam k) - (1 / 3) * (lam j + lam (j + 3)) := by
  have hkkt := (isSixKKTSol_iff lam nu).mp h |>.1 j
  rw [zmod6_sum_split lam j]
  simp only [F6]
  linarith

private lemma isSixKKTSol_opposite_F6_eq {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu)
    (j : ZMod 6) :
    F6 (lam j) - nu j = F6 (lam (j + 3)) - nu (j + 3) := by
  rw [isSixKKTSol_pair_eq h j, isSixKKTSol_pair_eq h (j + 3), zmod6_add_three_add_three]
  ring

private lemma isSixKKTSol_pos_and_nu_zero {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu) :
    (∀ j : ZMod 6, 0 < lam j) ∧ (∀ j : ZMod 6, nu j = 0) := by
  obtain ⟨hkkt, ⟨_, hsum_lt⟩, hnn, hcomp, hnu_nn⟩ := (isSixKKTSol_iff lam nu).mp h
  have hpos : ∀ j : ZMod 6, 0 < lam j := by
    intro l
    by_contra hle
    have hl0 : lam l = 0 := le_antisymm (not_lt.mp hle) (hnn l)
    by_cases hopp : lam l = lam (l + 3)
    · have hl3 : lam (l + 3) = 0 := by linarith
      have hl_eq := hkkt l
      rw [hl0, hl3] at hl_eq
      simp only [zero_mul, mul_zero, zero_add, add_zero] at hl_eq
      have hsum_nonpos : ∑ k ∈ (Finset.univ.erase l).erase (l + 3), lam k ≤ 0 := by
        have hnu := hnu_nn l
        linarith
      have hsum_nonneg : 0 ≤ ∑ k ∈ (Finset.univ.erase l).erase (l + 3), lam k :=
        Finset.sum_nonneg fun k _ ↦ hnn k
      have hsum_zero : ∑ k ∈ (Finset.univ.erase l).erase (l + 3), lam k = 0 :=
        le_antisymm hsum_nonpos hsum_nonneg
      have hmem_zero : ∀ k ∈ (Finset.univ.erase l).erase (l + 3), lam k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hsum_zero
      have hall_zero : ∀ k : ZMod 6, lam k = 0 := by
        intro k
        by_cases hkl : k = l
        · simpa [hkl] using hl0
        · by_cases hkl3 : k = l + 3
          · simpa [hkl3] using hl3
          · exact hmem_zero k (Finset.mem_erase.mpr ⟨hkl3, Finset.mem_erase.mpr ⟨hkl, mem_univ _⟩⟩)
      have hsq_zero : ∑ k : ZMod 6, lam k ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hall_zero k]
      linarith [((isSixKKTSol_iff lam nu).mp h).2.1.1]
    · have hl3_ne : (0 : ℝ) ≠ lam (l + 3) := by rw [← hl0]; exact hopp
      have hl3_pos : 0 < lam (l + 3) := lt_of_le_of_ne (hnn (l + 3)) hl3_ne
      have hnu3 : nu (l + 3) = 0 :=
        (mul_eq_zero.mp (hcomp (l + 3))).resolve_left hl3_pos.ne'
      have hF : F6 (lam (l + 3)) = -nu l := by
        have hoppF := isSixKKTSol_opposite_F6_eq h l
        have hF0 : F6 (lam l) = 0 := by simp [F6, hl0]
        linarith
      have hF_nonpos : F6 (lam (l + 3)) ≤ 0 := by linarith [hnu_nn l]
      have hlog_ge : 1 ≤ Real.log (lam (l + 3)) := by
        have hmul : (2 / 3 : ℝ) * lam (l + 3) * (1 - Real.log (lam (l + 3))) ≤ 0 := by
          simp only [F6] at hF_nonpos
          linarith
        have hc : 0 < (2 / 3 : ℝ) * lam (l + 3) := by positivity
        have h1 : 1 - Real.log (lam (l + 3)) ≤ 0 := nonpos_of_mul_nonpos_right hmul hc
        linarith
      have hexp_le : Real.exp 1 ≤ lam (l + 3) := by
        calc Real.exp 1 ≤ Real.exp (Real.log (lam (l + 3))) := Real.exp_le_exp.mpr hlog_ge
          _ = lam (l + 3) := Real.exp_log hl3_pos
      have hsq_le : lam (l + 3) ^ 2 ≤ ∑ k : ZMod 6, lam k ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ lam k ^ 2) (fun k _ ↦ sq_nonneg (lam k)) (mem_univ _)
      have hsq_lt : lam (l + 3) ^ 2 < 6 := lt_of_le_of_lt hsq_le hsum_lt
      have hexp_sq_le : Real.exp 1 ^ 2 ≤ lam (l + 3) ^ 2 := by
        nlinarith [Real.exp_pos 1]
      linarith [six_lt_exp_one_sq]
  refine ⟨hpos, fun j ↦ (mul_eq_zero.mp (hcomp j)).resolve_left (hpos j).ne'⟩

/-- Nonexistence of solutions to `IsSixKKTSol` with pairwise equal opposite coordinates
`\lambda_j = \lambda_{j+3}` for all `j : ZMod 6`. -/
theorem not_exists_isSixKKTSol_opposite_eq :
    ¬ ∃ lam nu : ZMod 6 → ℝ, IsSixKKTSol lam nu ∧ ∀ j : ZMod 6, lam j = lam (j + 3) := by
  rintro ⟨lam, nu, hsol, heq⟩
  obtain ⟨hpos, hnu⟩ := isSixKKTSol_pos_and_nu_zero hsol
  obtain ⟨hkkt, ⟨_, hsum_lt⟩, _, _, _⟩ := (isSixKKTSol_iff lam nu).mp hsol
  have hG_const : ∀ j : ZMod 6, G6 (lam j) = (2 / 9 : ℝ) * ∑ k : ZMod 6, lam k := by
    intro j
    have hpair := isSixKKTSol_pair_eq hsol j
    rw [hnu j, ← heq j] at hpair
    simp only [F6, G6] at hpair ⊢
    linarith
  have hsum_pairs :
      ∑ k : ZMod 6, lam k ^ 2 = 2 * (lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2) := by
    have h03 : lam (0 + 3 : ZMod 6) = lam 0 := (heq 0).symm
    have h14 : lam (0 + 4 : ZMod 6) = lam 1 := by
      rw [show (0 + 4 : ZMod 6) = 1 + 3 by decide]
      exact (heq 1).symm
    have h25 : lam (0 + 5 : ZMod 6) = lam 2 := by
      rw [show (0 + 5 : ZMod 6) = 2 + 3 by decide]
      exact (heq 2).symm
    rw [zmod6_sum_three_pairs (fun k ↦ lam k ^ 2) 0, h03, h14, h25]
    simp only [zero_add]
    ring
  have hlt_exp : ∀ j : ZMod 6, lam j < Real.exp 1 := by
    intro j
    have hj_sq : lam j ^ 2 < 3 := by
      have h0 : lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 < 3 := by linarith
      have hle : lam j ^ 2 ≤ lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
        refine zmod6_cases (fun k ↦ lam k ^ 2 ≤ lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2)
          ?_ ?_ ?_ ?_ ?_ ?_ j
        · linarith [sq_nonneg (lam 1), sq_nonneg (lam 2)]
        · linarith [sq_nonneg (lam 0), sq_nonneg (lam 2)]
        · linarith [sq_nonneg (lam 0), sq_nonneg (lam 1)]
        · rw [show (3 : ZMod 6) = 0 + 3 by decide, ← heq 0]
          linarith [sq_nonneg (lam 1), sq_nonneg (lam 2)]
        · rw [show (4 : ZMod 6) = 1 + 3 by decide, ← heq 1]
          linarith [sq_nonneg (lam 0), sq_nonneg (lam 2)]
        · rw [show (5 : ZMod 6) = 2 + 3 by decide, ← heq 2]
          linarith [sq_nonneg (lam 0), sq_nonneg (lam 1)]
      linarith
    nlinarith [three_lt_exp_one_sq, Real.exp_pos 1, hpos j]
  have heq_all : ∀ j : ZMod 6, lam j = lam 0 := by
    intro j
    exact strictMonoOn_G6.injOn ⟨hpos j, (hlt_exp j).le⟩ ⟨hpos 0, (hlt_exp 0).le⟩
      (by rw [hG_const j, hG_const 0])
  have hlam0_sq_lt : lam 0 ^ 2 < 1 := by
    rw [hsum_pairs, heq_all 1, heq_all 2] at hsum_lt
    linarith
  have hlam0_lt : lam 0 < 1 := by nlinarith [hpos 0]
  have hkkt0 := hkkt 0
  rw [hnu 0] at hkkt0
  have hsum_er : ∑ k ∈ (Finset.univ.erase (0 : ZMod 6)).erase (0 + 3), lam k = 4 * lam 0 := by
    have hsp := zmod6_sum_split lam 0
    have hS : ∑ k : ZMod 6, lam k = 6 * lam 0 := by
      calc ∑ k : ZMod 6, lam k = ∑ _k : ZMod 6, lam 0 := Finset.sum_congr rfl fun k _ ↦ heq_all k
        _ = 6 * lam 0 := by simp
    rw [hS, heq_all (0 + 3)] at hsp
    linarith
  rw [hsum_er, ← heq 0] at hkkt0
  have hlog_eq : -(2 / 3 : ℝ) * (lam 0 * Real.log (lam 0)) = 0 := by linarith
  have hlog_neg : Real.log (lam 0) < 0 := Real.log_neg (hpos 0) hlam0_lt
  have hprod_pos : 0 < -(2 / 3 : ℝ) * (lam 0 * Real.log (lam 0)) := by nlinarith [hpos 0]
  linarith

private lemma isSixKKTSol_opposite_lt_bounds {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu)
    {j : ZMod 6} (hlt : lam j < lam (j + 3)) :
    lam j < 1 ∧ 1 < lam (j + 3) ∧ 2 < lam j + lam (j + 3) ∧ 2 < lam j ^ 2 + lam (j + 3) ^ 2 := by
  obtain ⟨hpos, hnu⟩ := isSixKKTSol_pos_and_nu_zero h
  have hF : F6 (lam j) = F6 (lam (j + 3)) := by
    have hopp := isSixKKTSol_opposite_F6_eq h j
    rw [hnu j, hnu (j + 3)] at hopp
    linarith
  have h1_lt : 1 < lam (j + 3) := by
    by_contra hle
    have hltF := strictMonoOn_F6 ⟨hpos j, (hlt.le.trans (not_lt.mp hle))⟩
      ⟨hpos (j + 3), not_lt.mp hle⟩ hlt
    linarith
  have h_lt1 : lam j < 1 := by
    by_contra hle
    have hltF := strictAntiOn_F6 (not_lt.mp hle) (le_trans (not_lt.mp hle) hlt.le) hlt
    linarith
  have htheta : F6 (lam j) < F6 (2 - lam j) := by
    have ht := theta6_neg_of_Ioo (hpos j) h_lt1
    simp only [theta6] at ht
    linarith
  have hsum_gt2 : 2 < lam j + lam (j + 3) := by
    have h2m : 1 ≤ 2 - lam j := by linarith
    by_contra hle
    have hle2 : lam (j + 3) ≤ 2 - lam j := by linarith
    rcases eq_or_lt_of_le hle2 with heq2 | hlt2
    · rw [heq2] at hF
      linarith
    · have hanti := strictAntiOn_F6 h1_lt.le h2m hlt2
      linarith
  have hsq_gt2 : 2 < lam j ^ 2 + lam (j + 3) ^ 2 := by
    nlinarith [sq_nonneg (lam j - lam (j + 3))]
  exact ⟨h_lt1, h1_lt, hsum_gt2, hsq_gt2⟩

private lemma isSixKKTSol_opposite_ne_bounds {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu)
    {j : ZMod 6} (hne : lam j ≠ lam (j + 3)) :
    2 < lam j + lam (j + 3) ∧ 2 < lam j ^ 2 + lam (j + 3) ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨(isSixKKTSol_opposite_lt_bounds h hlt).2.2.1,
      (isSixKKTSol_opposite_lt_bounds h hlt).2.2.2⟩
  · have hlt' : lam (j + 3) < lam ((j + 3) + 3) := by
      simpa [zmod6_add_three_add_three] using hgt
    have hb := isSixKKTSol_opposite_lt_bounds h hlt'
    rw [zmod6_add_three_add_three] at hb
    exact ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩

private lemma isSixKKTSol_pair_eq_forces_other {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu)
    {j₀ l l' : ZMod 6} (hne : lam j₀ ≠ lam (j₀ + 3))
    (hsum_er : ∑ k ∈ (Finset.univ.erase l).erase (l + 3), lam k =
      lam j₀ + lam (j₀ + 3) + lam l' + lam (l' + 3))
    (hl_eq : lam l = lam (l + 3)) (hl_lt : lam l < 1) :
    lam l' = lam (l' + 3) ∧ lam l = lam l' := by
  obtain ⟨hpos, hnu⟩ := isSixKKTSol_pos_and_nu_zero h
  obtain ⟨hkkt, _, _, _, _⟩ := (isSixKKTSol_iff lam nu).mp h
  have hkl := hkkt l
  rw [hnu l, hsum_er, ← hl_eq] at hkl
  have hH_eq : lam j₀ + lam (j₀ + 3) + lam l' + lam (l' + 3) = H6 (lam l) := by
    simp only [H6]
    linarith
  have hH_lt : H6 (lam l) < 4 := by
    have h4 : H6 1 = 4 := by simp [H6]
    rw [← h4]
    exact strictMonoOn_H6 ⟨hpos l, hl_lt.le⟩ ⟨zero_lt_one, le_rfl⟩ hl_lt
  have h_gt2 := (isSixKKTSol_opposite_ne_bounds h hne).1
  have hsum_l'_lt : lam l' + lam (l' + 3) < 2 := by linarith
  have hl'_eq : lam l' = lam (l' + 3) := by
    by_contra hne'
    have h_gt2' := (isSixKKTSol_opposite_ne_bounds h hne').1
    linarith
  have hl'_lt : lam l' < 1 := by linarith
  have hG_eq : G6 (lam l) = G6 (lam l') := by
    have hp1 := isSixKKTSol_pair_eq h l
    have hp2 := isSixKKTSol_pair_eq h l'
    rw [hnu l, ← hl_eq] at hp1
    rw [hnu l', ← hl'_eq] at hp2
    simp only [F6, G6] at hp1 hp2 ⊢
    linarith
  have hexp_gt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hl_eq_l' : lam l = lam l' :=
    strictMonoOn_G6.injOn ⟨hpos l, (hl_lt.trans hexp_gt1).le⟩
      ⟨hpos l', (hl'_lt.trans hexp_gt1).le⟩ hG_eq
  exact ⟨hl'_eq, hl_eq_l'⟩

private lemma isSixKKTSol_other_pairs_eq {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu)
    {j₀ : ZMod 6} (hne : lam j₀ ≠ lam (j₀ + 3)) :
    lam (j₀ + 1) = lam (j₀ + 4) ∧ lam (j₀ + 2) = lam (j₀ + 5) ∧
      lam (j₀ + 1) = lam (j₀ + 2) ∧ lam (j₀ + 1) < 1 := by
  obtain ⟨_, ⟨_, hsum_lt⟩, _, _, _⟩ := (isSixKKTSol_iff lam nu).mp h
  have hsum_3 := zmod6_sum_three_pairs (fun k ↦ lam k ^ 2) j₀
  have h_j0_gt2 := (isSixKKTSol_opposite_ne_bounds h hne).2
  have hrem_lt4 :
      (lam (j₀ + 1) ^ 2 + lam (j₀ + 4) ^ 2) + (lam (j₀ + 2) ^ 2 + lam (j₀ + 5) ^ 2) < 4 := by
    linarith
  have ha : j₀ + 1 + 3 = j₀ + 4 := by ring
  have hb : j₀ + 2 + 3 = j₀ + 5 := by ring
  have hexists :
      (lam (j₀ + 1) = lam (j₀ + 4) ∧ lam (j₀ + 1) < 1) ∨
        (lam (j₀ + 2) = lam (j₀ + 5) ∧ lam (j₀ + 2) < 1) := by
    by_contra hneither
    rw [not_or] at hneither
    have hge1 : 2 ≤ lam (j₀ + 1) ^ 2 + lam (j₀ + 4) ^ 2 := by
      by_cases heq1 : lam (j₀ + 1) = lam (j₀ + 4)
      · have hle1 : 1 ≤ lam (j₀ + 1) := by
          by_contra hlt1
          exact hneither.1 ⟨heq1, not_le.mp hlt1⟩
        nlinarith
      · have hne1 : lam (j₀ + 1) ≠ lam ((j₀ + 1) + 3) := by rw [ha]; exact heq1
        have hgt := (isSixKKTSol_opposite_ne_bounds h hne1).2
        rw [ha] at hgt
        exact hgt.le
    have hge2 : 2 ≤ lam (j₀ + 2) ^ 2 + lam (j₀ + 5) ^ 2 := by
      by_cases heq2 : lam (j₀ + 2) = lam (j₀ + 5)
      · have hle2 : 1 ≤ lam (j₀ + 2) := by
          by_contra hlt2
          exact hneither.2 ⟨heq2, not_le.mp hlt2⟩
        nlinarith
      · have hne2 : lam (j₀ + 2) ≠ lam ((j₀ + 2) + 3) := by rw [hb]; exact heq2
        have hgt := (isSixKKTSol_opposite_ne_bounds h hne2).2
        rw [hb] at hgt
        exact hgt.le
    linarith
  have her1 :
      ∑ k ∈ (Finset.univ.erase (j₀ + 1)).erase ((j₀ + 1) + 3), lam k =
        lam j₀ + lam (j₀ + 3) + lam (j₀ + 2) + lam ((j₀ + 2) + 3) := by
    have hsp := zmod6_sum_split lam (j₀ + 1)
    have h3p := zmod6_sum_three_pairs lam j₀
    rw [ha] at hsp ⊢
    rw [hb]
    linarith
  have her2 :
      ∑ k ∈ (Finset.univ.erase (j₀ + 2)).erase ((j₀ + 2) + 3), lam k =
        lam j₀ + lam (j₀ + 3) + lam (j₀ + 1) + lam ((j₀ + 1) + 3) := by
    have hsp := zmod6_sum_split lam (j₀ + 2)
    have h3p := zmod6_sum_three_pairs lam j₀
    rw [hb] at hsp ⊢
    rw [ha]
    linarith
  rcases hexists with ⟨heq1, hlt1⟩ | ⟨heq2, hlt2⟩
  · have heq1' : lam (j₀ + 1) = lam ((j₀ + 1) + 3) := by rw [ha]; exact heq1
    obtain ⟨heq2', h12⟩ := isSixKKTSol_pair_eq_forces_other h hne her1 heq1' hlt1
    have heq2 : lam (j₀ + 2) = lam (j₀ + 5) := by rw [← hb]; exact heq2'
    exact ⟨heq1, heq2, h12, hlt1⟩
  · have heq2' : lam (j₀ + 2) = lam ((j₀ + 2) + 3) := by rw [hb]; exact heq2
    obtain ⟨heq1', h21⟩ := isSixKKTSol_pair_eq_forces_other h hne her2 heq2' hlt2
    have heq1 : lam (j₀ + 1) = lam (j₀ + 4) := by rw [← ha]; exact heq1'
    exact ⟨heq1, heq2, h21.symm, h21.symm ▸ hlt2⟩

end OppositeEqAndSteps

section StepFourCalculus

private noncomputable def hDenom (x : ℝ) : ℝ := x ^ 2 + 6 * x * Real.log x - 1

private noncomputable def hNum (x : ℝ) : ℝ := -2 * x ^ 2 + 4 * x * Real.log x + 2

private noncomputable def hFun (x : ℝ) : ℝ :=
  Real.log (hDenom x) - Real.log (8 * (x - 1)) - x * Real.log x / (x - 1) + 1 -
    hNum x / hDenom x

private noncomputable def h1 (x : ℝ) : ℝ :=
  36 * x ^ 2 * Real.log x ^ 3 - 24 * x * (x ^ 2 - 1) * Real.log x ^ 2 +
    (11 * x ^ 2 + 14 * x + 11) * (x - 1) ^ 2 * Real.log x - 12 * (x + 1) * (x - 1) ^ 3

private noncomputable def h2 (x : ℝ) : ℝ :=
  -(x - 1) ^ 2 * (37 * x ^ 2 + 10 * x - 11) + 72 * x ^ 2 * Real.log x ^ 3 -
    12 * x * (6 * x ^ 2 - 9 * x - 2) * Real.log x ^ 2 +
    4 * x * (11 * x ^ 3 - 18 * x ^ 2 - 3 * x + 10) * Real.log x

private noncomputable def h2d (x : ℝ) : ℝ :=
  8 * (-13 * x ^ 3 + 15 * x ^ 2 - 3 * x + 1 + 18 * x * Real.log x ^ 3 +
    (-27 * x ^ 2 + 54 * x + 3) * Real.log x ^ 2 +
    (22 * x ^ 3 - 45 * x ^ 2 + 24 * x + 11) * Real.log x)

private noncomputable def h3 (x : ℝ) : ℝ :=
  8 * (-17 * x ^ 3 - 15 * x ^ 2 + 6 * (11 * x ^ 3 - 24 * x ^ 2 + 22 * x + 1) * Real.log x +
    21 * x + 18 * x * Real.log x ^ 3 - 54 * (x - 2) * x * Real.log x ^ 2 + 11)

private noncomputable def h4 (x : ℝ) : ℝ :=
  24 * (5 * x ^ 3 - 58 * x ^ 2 + 2 * (33 * x ^ 2 - 66 * x + 58) * x * Real.log x +
    51 * x + 6 * x * Real.log x ^ 3 + 18 * (3 - 2 * x) * x * Real.log x ^ 2 + 2)

private noncomputable def h4d (x : ℝ) : ℝ :=
  24 * (81 * x ^ 2 - 248 * x + 167 + 6 * Real.log x ^ 3 + 72 * (1 - x) * Real.log x ^ 2 +
    (198 * x ^ 2 - 336 * x + 224) * Real.log x)

private noncomputable def h5 (x : ℝ) : ℝ :=
  48 * (4 * (45 * x ^ 2 - 73 * x + 28) + 6 * (33 * x ^ 2 - 40 * x + 12) * Real.log x +
    (9 - 36 * x) * Real.log x ^ 2)

private noncomputable def h6 (x : ℝ) : ℝ :=
  96 * (279 * x ^ 2 + 3 * (66 * x ^ 2 - 52 * x + 3) * Real.log x - 266 * x -
    18 * x * Real.log x ^ 2 + 36)

private noncomputable def h7 (x : ℝ) : ℝ :=
  96 * (756 * x ^ 2 - 422 * x - 18 * x * Real.log x ^ 2 +
    12 * (33 * x - 16) * x * Real.log x + 9)

private noncomputable def h7d (x : ℝ) : ℝ :=
  96 * (1908 * x - 614 - 18 * Real.log x ^ 2 + (792 * x - 228) * Real.log x)

private noncomputable def h8 (x : ℝ) : ℝ :=
  1152 * (225 * x + (66 * x - 3) * Real.log x - 19)

private noncomputable def h8d (x : ℝ) : ℝ :=
  1152 * (291 + 66 * Real.log x - 3 / x)

private lemma hDenom_pos {x : ℝ} (hx : 1 < x) : 0 < hDenom x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hx2 : 1 < x ^ 2 := by nlinarith
  simp only [hDenom]
  nlinarith

private lemma kkt_hFun_eq_zero {lam nu : ZMod 6 → ℝ} (h : IsSixKKTSol lam nu)
    {j₀ : ZMod 6} (hlt : lam j₀ < lam (j₀ + 3)) :
    let r := lam (j₀ + 3) / lam j₀
    1 < r ∧
      lam j₀ = Real.exp 1 * r ^ (-(r / (r - 1))) ∧
      lam (j₀ + 3) = Real.exp 1 * r ^ (-(1 / (r - 1))) ∧
      hFun r = 0 := by
  intro r
  obtain ⟨hpos, hnu⟩ := isSixKKTSol_pos_and_nu_zero h
  obtain ⟨hkkt, _, _, _, _⟩ := (isSixKKTSol_iff lam nu).mp h
  have hne : lam j₀ ≠ lam (j₀ + 3) := hlt.ne
  obtain ⟨heq1, _, _, _⟩ := isSixKKTSol_other_pairs_eq h hne
  set a := lam (j₀ + 1)
  have h0_pos : 0 < lam j₀ := hpos j₀
  have h3_pos : 0 < lam (j₀ + 3) := hpos (j₀ + 3)
  have hr_gt1 : 1 < r := (one_lt_div h0_pos).2 hlt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hrm1_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
  have h3_eq : lam (j₀ + 3) = r * lam j₀ := (div_mul_cancel₀ _ h0_pos.ne').symm
  have hL0 : -(2 / 3 : ℝ) * (lam j₀ * Real.log (lam j₀)) +
      (7 / 9) * lam j₀ + (1 / 9) * lam (j₀ + 3) - (8 / 9) * a = 0 := by
    have he := hkkt j₀
    have hsp := zmod6_sum_split lam j₀
    have h3p := zmod6_sum_three_pairs lam j₀
    have her : ∑ k ∈ (Finset.univ.erase j₀).erase (j₀ + 3), lam k = 4 * a := by linarith
    rw [hnu j₀, her] at he
    linarith
  have hL3 : -(2 / 3 : ℝ) * (lam (j₀ + 3) * Real.log (lam (j₀ + 3))) +
      (7 / 9) * lam (j₀ + 3) + (1 / 9) * lam j₀ - (8 / 9) * a = 0 := by
    have he := hkkt (j₀ + 3)
    have hsp := zmod6_sum_split lam (j₀ + 3)
    have h3p := zmod6_sum_three_pairs lam j₀
    rw [zmod6_add_three_add_three] at he hsp
    have her : ∑ k ∈ (Finset.univ.erase (j₀ + 3)).erase j₀, lam k = 4 * a := by linarith
    rw [hnu (j₀ + 3), her] at he
    linarith
  have hLa : -(2 / 3 : ℝ) * (a * Real.log a) +
      (4 / 9) * a - (2 / 9) * (lam j₀ + lam (j₀ + 3)) = 0 := by
    have he := hkkt (j₀ + 1)
    have hsp := zmod6_sum_split lam (j₀ + 1)
    have h3p := zmod6_sum_three_pairs lam j₀
    have ha3 : (j₀ + 1) + 3 = j₀ + 4 := by ring
    rw [ha3] at he hsp
    have her :
        ∑ k ∈ (Finset.univ.erase (j₀ + 1)).erase (j₀ + 4), lam k =
          lam j₀ + lam (j₀ + 3) + 2 * a := by
      linarith
    rw [hnu (j₀ + 1), her, ← heq1] at he
    linarith
  have hlog_lam0 : Real.log (lam j₀) = 1 - r * Real.log r / (r - 1) := by
    have hF_eq : -(2 / 3 : ℝ) * (lam j₀ * Real.log (lam j₀)) + (2 / 3) * lam j₀ =
        -(2 / 3 : ℝ) * (lam (j₀ + 3) * Real.log (lam (j₀ + 3))) + (2 / 3) * lam (j₀ + 3) := by
      linarith
    rw [h3_eq, Real.log_mul hr_pos.ne' h0_pos.ne'] at hF_eq
    have hscaled : (r - 1) * Real.log (lam j₀) = r - 1 - r * Real.log r := by
      have hdiff : lam j₀ * ((r - 1) * Real.log (lam j₀) - (r - 1 - r * Real.log r)) = 0 := by
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h0_pos.ne')
    rw [show 1 - r * Real.log r / (r - 1) = (r - 1 - r * Real.log r) / (r - 1) by
      field_simp [hrm1_pos.ne']]
    exact (eq_div_iff hrm1_pos.ne').2 (by linarith)
  have hlam0_rpow : lam j₀ = Real.exp 1 * r ^ (-(r / (r - 1))) := by
    rw [Real.rpow_def_of_pos hr_pos, ← Real.exp_add, ← Real.exp_log h0_pos, hlog_lam0]
    congr 1
    ring
  have hlam3_rpow : lam (j₀ + 3) = Real.exp 1 * r ^ (-(1 / (r - 1))) := by
    have hlog_lam3 : Real.log (lam (j₀ + 3)) = 1 - Real.log r / (r - 1) := by
      rw [h3_eq, Real.log_mul hr_pos.ne' h0_pos.ne', hlog_lam0]
      field_simp [hrm1_pos.ne']
      ring
    rw [Real.rpow_def_of_pos hr_pos, ← Real.exp_add, ← Real.exp_log h3_pos, hlog_lam3]
    congr 1
    ring
  have hD_pos : 0 < hDenom r := hDenom_pos hr_gt1
  have hlog_a_eq1 : Real.log a = hNum r / hDenom r := by
    have hsum_log :
        lam j₀ * Real.log (lam j₀) + lam (j₀ + 3) * Real.log (lam (j₀ + 3)) +
          4 * a * Real.log a = 0 := by
      linarith
    have hB_eq : (3 * Real.log a - 2) * a = -(lam j₀ + lam (j₀ + 3)) := by linarith
    have h1' : 4 * a * Real.log a =
        -(lam j₀ * Real.log (lam j₀) + lam (j₀ + 3) * Real.log (lam (j₀ + 3))) := by linarith
    have hcross :
        (4 * (lam j₀ + lam (j₀ + 3)) -
          3 * (lam j₀ * Real.log (lam j₀) + lam (j₀ + 3) * Real.log (lam (j₀ + 3)))) *
            Real.log a =
          -2 * (lam j₀ * Real.log (lam j₀) + lam (j₀ + 3) * Real.log (lam (j₀ + 3))) := by
      linear_combination (4 * Real.log a) * hB_eq + (-3 * Real.log a + 2) * h1'
    have hA_sub :
        lam j₀ * Real.log (lam j₀) + lam (j₀ + 3) * Real.log (lam (j₀ + 3)) =
          lam j₀ * (r ^ 2 - 1 - 2 * r * Real.log r) / (r - 1) := by
      rw [h3_eq, Real.log_mul hr_pos.ne' h0_pos.ne', hlog_lam0]
      field_simp [hrm1_pos.ne']
      ring
    rw [hA_sub, h3_eq] at hcross
    have hcross' :
        lam j₀ / (r - 1) * (hDenom r * Real.log a - hNum r) = 0 := by
      simp only [hDenom, hNum]
      have hd : (4 * (lam j₀ + r * lam j₀) -
            3 * (lam j₀ * (r ^ 2 - 1 - 2 * r * Real.log r) / (r - 1))) * Real.log a -
          (-2 * (lam j₀ * (r ^ 2 - 1 - 2 * r * Real.log r) / (r - 1))) = 0 := by linarith
      calc lam j₀ / (r - 1) *
            ((r ^ 2 + 6 * r * Real.log r - 1) * Real.log a - (-2 * r ^ 2 + 4 * r * Real.log r + 2))
          = (4 * (lam j₀ + r * lam j₀) -
              3 * (lam j₀ * (r ^ 2 - 1 - 2 * r * Real.log r) / (r - 1))) * Real.log a -
            (-2 * (lam j₀ * (r ^ 2 - 1 - 2 * r * Real.log r) / (r - 1))) := by
              field_simp [hrm1_pos.ne']; ring
        _ = 0 := hd
    have hcoeff_ne : lam j₀ / (r - 1) ≠ 0 := (div_pos h0_pos hrm1_pos).ne'
    have hdiff0 : hDenom r * Real.log a - hNum r = 0 :=
      (mul_eq_zero.mp hcross').resolve_left hcoeff_ne
    exact eq_div_of_mul_eq hD_pos.ne' (by linarith)
  have ha_eq : a = lam j₀ * hDenom r / (8 * (r - 1)) := by
    have ha_lin : a = (9 / 8 : ℝ) * (-(2 / 3) * (lam j₀ * Real.log (lam j₀)) +
        (7 / 9) * lam j₀ + (1 / 9) * lam (j₀ + 3)) := by linarith
    rw [ha_lin, h3_eq, hlog_lam0]
    simp only [hDenom]
    field_simp [hrm1_pos.ne']
    ring
  have hlog_a_eq2 :
      Real.log a = Real.log (hDenom r) - Real.log (8 * (r - 1)) -
        r * Real.log r / (r - 1) + 1 := by
    have h8_pos : 0 < 8 * (r - 1) := by positivity
    have hprod_pos : 0 < lam j₀ * hDenom r := mul_pos h0_pos hD_pos
    rw [ha_eq, Real.log_div hprod_pos.ne' h8_pos.ne',
      Real.log_mul h0_pos.ne' hD_pos.ne', hlog_lam0]
    ring
  refine ⟨hr_gt1, hlam0_rpow, hlam3_rpow, ?_⟩
  simp only [hFun]
  linarith

private lemma hasDerivAt_hDenom (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt hDenom (2 * x + 6 * Real.log x + 6) x := by
  have hx2 := (hasDerivAt_id x).fun_pow 2
  have hxlog := ((hasDerivAt_id x).const_mul (6 : ℝ)).fun_mul (hasDerivAt_log hx)
  refine ((hx2.fun_add hxlog).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hx]
  ring

private lemma hasDerivAt_hNum (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt hNum (-4 * x + 4 * Real.log x + 4) x := by
  have hx2 := ((hasDerivAt_id x).fun_pow 2).const_mul (-2 : ℝ)
  have hxlog := ((hasDerivAt_id x).const_mul (4 : ℝ)).fun_mul (hasDerivAt_log hx)
  refine ((hx2.fun_add hxlog).fun_add (hasDerivAt_const x (2 : ℝ))).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hx]
  ring

private lemma tendsto_hFun_nhdsWithin_Ioi_one :
    Tendsto hFun (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hle : (𝓝[>] (1 : ℝ)) ≤ (𝓝[≠] (1 : ℝ)) := nhdsWithin_mono _ (fun _ hx ↦ ne_of_gt hx)
  have hD1 : hDenom 1 = 0 := by simp [hDenom]
  have hN1 : hNum 1 = 0 := by simp [hNum]
  have hsl_D : Tendsto (slope hDenom 1) (𝓝[>] (1 : ℝ)) (𝓝 8) := by
    have hd : HasDerivAt hDenom 8 1 :=
      (hasDerivAt_hDenom 1 one_ne_zero).congr_deriv (by norm_num)
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left hle
  have hsl_N : Tendsto (slope hNum 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hd : HasDerivAt hNum 0 1 :=
      (hasDerivAt_hNum 1 one_ne_zero).congr_deriv (by norm_num)
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left hle
  have hsl_xlog : Tendsto (slope (fun t : ℝ ↦ t * Real.log t) 1) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) 1 1 :=
      ((hasDerivAt_id (1 : ℝ)).fun_mul (hasDerivAt_log one_ne_zero)).congr_deriv (by simp)
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left hle
  have hlim1 : Tendsto (fun x ↦ Real.log (hDenom x) - Real.log (8 * (x - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hratio : Tendsto (fun x ↦ (1 / 8 : ℝ) * slope hDenom 1 x) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hm := (tendsto_const_nhds (x := (1 / 8 : ℝ))).mul hsl_D
      norm_num at hm
      exact hm
    have hlog_ratio :
        Tendsto (fun x ↦ Real.log ((1 / 8 : ℝ) * slope hDenom 1 x)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      simpa only [Function.comp_def, Real.log_one] using hc
    refine hlog_ratio.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : 1 < x := hx
    have hD_pos : 0 < hDenom x := hDenom_pos hx1
    have h8_pos : 0 < 8 * (x - 1) := by linarith
    rw [← Real.log_div hD_pos.ne' h8_pos.ne']
    congr 1
    simp only [slope_def_field, hD1, sub_zero]
    field_simp [hD_pos.ne', (sub_pos.mpr hx1).ne']
  have hlim2 : Tendsto (fun x ↦ -(x * Real.log x / (x - 1)) + 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h2' : Tendsto (fun x ↦ -slope (fun t : ℝ ↦ t * Real.log t) 1 x + 1)
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hm := hsl_xlog.neg.add (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at hm
      exact hm
    refine h2'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [slope_def_field, Real.log_one, mul_zero, sub_zero]
  have hlim3 : Tendsto (fun x ↦ hNum x / hDenom x) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h3' : Tendsto (fun x ↦ slope hNum 1 x / slope hDenom 1 x) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hd := hsl_N.div hsl_D (by norm_num)
      norm_num at hd
      exact hd
    refine h3'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    simp only [slope_def_field, hN1, hD1, sub_zero]
    rw [div_div_div_cancel_right₀ hne]
  have hcomb := (hlim1.add hlim2).sub hlim3
  simp only [add_zero, sub_zero] at hcomb
  refine hcomb.congr fun x ↦ ?_
  simp only [hFun]
  ring

private lemma hasDerivAt_hFun {x : ℝ} (hx : 1 < x) :
    (x - 1) ^ 2 * hDenom x ^ 2 * deriv hFun x = h1 x := by
  have hx0 : x ≠ 0 := by linarith
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have h8 : 8 * (x - 1) ≠ 0 := mul_ne_zero (by norm_num) hxm1
  have hD_pos : 0 < hDenom x := hDenom_pos hx
  have hD_ne : hDenom x ≠ 0 := hD_pos.ne'
  have hdD := hasDerivAt_hDenom x hx0
  have hdN := hasDerivAt_hNum x hx0
  have hd_logD := hdD.log hD_ne
  have hd_8 : HasDerivAt (fun t ↦ 8 * (t - 1)) 8 x :=
    (((hasDerivAt_id x).fun_sub (hasDerivAt_const x (1 : ℝ))).const_mul (8 : ℝ)).congr_deriv
      (by ring)
  have hd_log8 := hd_8.log h8
  have hd_xlog : HasDerivAt (fun t ↦ t * Real.log t) (Real.log x + x * x⁻¹) x :=
    ((hasDerivAt_id x).fun_mul (hasDerivAt_log hx0)).congr_deriv (by dsimp only [id_eq]; ring)
  have hd_xm1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x :=
    ((hasDerivAt_id x).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)
  have hd_div1 := hd_xlog.fun_div hd_xm1 hxm1
  have hd_div2 := hdN.fun_div hdD hD_ne
  have hd_h := ((((hd_logD.fun_sub hd_log8).fun_sub hd_div1).fun_add
    (hasDerivAt_const x (1 : ℝ))).fun_sub hd_div2)
  change HasDerivAt hFun _ x at hd_h
  rw [hd_h.deriv]
  field_simp [hx0, hxm1, hD_ne]
  simp only [hDenom, hNum, h1]
  ring

private lemma hasDerivAt_poly4 (a4 a3 a2 a1 a0 x : ℝ) :
    HasDerivAt (fun t ↦ a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0)
      (4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1) x := by
  have h4 := ((hasDerivAt_id x).fun_pow 4).const_mul a4
  have h3 := ((hasDerivAt_id x).fun_pow 3).const_mul a3
  have h2 := ((hasDerivAt_id x).fun_pow 2).const_mul a2
  have h1 := (hasDerivAt_id x).const_mul a1
  have h0 := hasDerivAt_const x a0
  refine (((h4.fun_add h3).fun_add h2).fun_add h1).fun_add h0 |>.congr_deriv ?_
  dsimp only [id_eq]
  ring

private lemma hasDerivAt_poly4Log {x : ℝ} (hx : x ≠ 0)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 : ℝ) :
    HasDerivAt
      (fun t ↦
        (a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) +
        (b4 * t ^ 4 + b3 * t ^ 3 + b2 * t ^ 2 + b1 * t + b0) * Real.log t +
        (c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) * Real.log t ^ 2 +
        (d4 * t ^ 4 + d3 * t ^ 3 + d2 * t ^ 2 + d1 * t + d0) * Real.log t ^ 3)
      ((4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1) +
        ((4 * b4 * x ^ 3 + 3 * b3 * x ^ 2 + 2 * b2 * x + b1) * Real.log x +
          (b4 * x ^ 4 + b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0) * x⁻¹) +
        ((4 * c4 * x ^ 3 + 3 * c3 * x ^ 2 + 2 * c2 * x + c1) * Real.log x ^ 2 +
          (c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0) * (2 * Real.log x * x⁻¹)) +
        ((4 * d4 * x ^ 3 + 3 * d3 * x ^ 2 + 2 * d2 * x + d1) * Real.log x ^ 3 +
          (d4 * x ^ 4 + d3 * x ^ 3 + d2 * x ^ 2 + d1 * x + d0) *
            (3 * Real.log x ^ 2 * x⁻¹))) x := by
  have hlog := hasDerivAt_log hx
  have hL2 : HasDerivAt (fun t ↦ Real.log t ^ 2) (2 * Real.log x * x⁻¹) x :=
    (hlog.fun_pow 2).congr_deriv (by norm_num)
  have hL3 : HasDerivAt (fun t ↦ Real.log t ^ 3) (3 * Real.log x ^ 2 * x⁻¹) x :=
    (hlog.fun_pow 3).congr_deriv (by norm_num)
  have ha := hasDerivAt_poly4 a4 a3 a2 a1 a0 x
  have hb := (hasDerivAt_poly4 b4 b3 b2 b1 b0 x).fun_mul hlog
  have hc := (hasDerivAt_poly4 c4 c3 c2 c1 c0 x).fun_mul hL2
  have hd := (hasDerivAt_poly4 d4 d3 d2 d1 d0 x).fun_mul hL3
  exact ((ha.fun_add hb).fun_add hc).fun_add hd

private lemma hasDerivAt_h1 {x : ℝ} (hx : 0 < x) : HasDerivAt h1 (h2 x / x) x := by
  have heq : h1 = fun t ↦
      ((-12) * t ^ 4 + 24 * t ^ 3 + 0 * t ^ 2 + (-24) * t + 12) +
      (11 * t ^ 4 + (-8) * t ^ 3 + (-6) * t ^ 2 + (-8) * t + 11) * Real.log t +
      (0 * t ^ 4 + (-24) * t ^ 3 + 0 * t ^ 2 + 24 * t + 0) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 36 * t ^ 2 + 0 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h1]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 12 (-24) 0 24 (-12) 11 (-8) (-6) (-8) 11
    0 24 0 (-24) 0 0 0 36 0 0).congr_deriv ?_
  simp only [h2]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h2 {x : ℝ} (hx : 0 < x) : HasDerivAt h2 (h2d x) x := by
  have heq : h2 = fun t ↦
      ((-37) * t ^ 4 + 64 * t ^ 3 + (-6) * t ^ 2 + (-32) * t + 11) +
      (44 * t ^ 4 + (-72) * t ^ 3 + (-12) * t ^ 2 + 40 * t + 0) * Real.log t +
      (0 * t ^ 4 + (-72) * t ^ 3 + 108 * t ^ 2 + 24 * t + 0) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 72 * t ^ 2 + 0 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h2]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 11 (-32) (-6) 64 (-37) 0 40 (-12) (-72) 44
    0 24 108 (-72) 0 0 0 72 0 0).congr_deriv ?_
  simp only [h2d]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h2d {x : ℝ} (hx : 0 < x) : HasDerivAt h2d (h3 x / x) x := by
  have heq : h2d = fun t ↦
      (0 * t ^ 4 + (-104) * t ^ 3 + 120 * t ^ 2 + (-24) * t + 8) +
      (0 * t ^ 4 + 176 * t ^ 3 + (-360) * t ^ 2 + 192 * t + 88) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + (-216) * t ^ 2 + 432 * t + 24) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 144 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h2d]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 8 (-24) 120 (-104) 0 88 192 (-360) 176 0
    24 432 (-216) 0 0 0 144 0 0 0).congr_deriv ?_
  simp only [h3]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h3 {x : ℝ} (hx : 0 < x) : HasDerivAt h3 (h4 x / x) x := by
  have heq : h3 = fun t ↦
      (0 * t ^ 4 + (-136) * t ^ 3 + (-120) * t ^ 2 + 168 * t + 88) +
      (0 * t ^ 4 + 528 * t ^ 3 + (-1152) * t ^ 2 + 1056 * t + 48) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + (-432) * t ^ 2 + 864 * t + 0) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 144 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h3]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 88 168 (-120) (-136) 0 48 1056 (-1152) 528 0
    0 864 (-432) 0 0 0 144 0 0 0).congr_deriv ?_
  simp only [h4]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h4 {x : ℝ} (hx : 0 < x) : HasDerivAt h4 (h4d x) x := by
  have heq : h4 = fun t ↦
      (0 * t ^ 4 + 120 * t ^ 3 + (-1392) * t ^ 2 + 1224 * t + 48) +
      (0 * t ^ 4 + 1584 * t ^ 3 + (-3168) * t ^ 2 + 2784 * t + 0) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + (-864) * t ^ 2 + 1296 * t + 0) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 144 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h4]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 48 1224 (-1392) 120 0 0 2784 (-3168) 1584 0
    0 1296 (-864) 0 0 0 144 0 0 0).congr_deriv ?_
  simp only [h4d]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h4d {x : ℝ} (hx : 0 < x) : HasDerivAt h4d (h5 x / x) x := by
  have heq : h4d = fun t ↦
      (0 * t ^ 4 + 0 * t ^ 3 + 1944 * t ^ 2 + (-5952) * t + 4008) +
      (0 * t ^ 4 + 0 * t ^ 3 + 4752 * t ^ 2 + (-8064) * t + 5376) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + (-1728) * t + 1728) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 144) * Real.log t ^ 3 := by
    ext t; simp only [h4d]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 4008 (-5952) 1944 0 0 5376 (-8064) 4752 0 0
    1728 (-1728) 0 0 0 144 0 0 0 0).congr_deriv ?_
  simp only [h5]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h5 {x : ℝ} (hx : 0 < x) : HasDerivAt h5 (h6 x / x) x := by
  have heq : h5 = fun t ↦
      (0 * t ^ 4 + 0 * t ^ 3 + 8640 * t ^ 2 + (-14016) * t + 5376) +
      (0 * t ^ 4 + 0 * t ^ 3 + 9504 * t ^ 2 + (-11520) * t + 3456) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + (-1728) * t + 432) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h5]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 5376 (-14016) 8640 0 0 3456 (-11520) 9504 0 0
    432 (-1728) 0 0 0 0 0 0 0 0).congr_deriv ?_
  simp only [h6]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h6 {x : ℝ} (hx : 0 < x) : HasDerivAt h6 (h7 x / x) x := by
  have heq : h6 = fun t ↦
      (0 * t ^ 4 + 0 * t ^ 3 + 26784 * t ^ 2 + (-25536) * t + 3456) +
      (0 * t ^ 4 + 0 * t ^ 3 + 19008 * t ^ 2 + (-14976) * t + 864) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + (-1728) * t + 0) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h6]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 3456 (-25536) 26784 0 0 864 (-14976) 19008 0 0
    0 (-1728) 0 0 0 0 0 0 0 0).congr_deriv ?_
  simp only [h7]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h7 {x : ℝ} (hx : 0 < x) : HasDerivAt h7 (h7d x) x := by
  have heq : h7 = fun t ↦
      (0 * t ^ 4 + 0 * t ^ 3 + 72576 * t ^ 2 + (-40512) * t + 864) +
      (0 * t ^ 4 + 0 * t ^ 3 + 38016 * t ^ 2 + (-18432) * t + 0) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + (-1728) * t + 0) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h7]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' 864 (-40512) 72576 0 0 0 (-18432) 38016 0 0
    0 (-1728) 0 0 0 0 0 0 0 0).congr_deriv ?_
  simp only [h7d]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h7d {x : ℝ} (hx : 0 < x) : HasDerivAt h7d (h8 x / x) x := by
  have heq : h7d = fun t ↦
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 183168 * t + (-58944)) +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 76032 * t + (-21888)) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + (-1728)) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h7d]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' (-58944) 183168 0 0 0 (-21888) 76032 0 0 0
    (-1728) 0 0 0 0 0 0 0 0 0).congr_deriv ?_
  simp only [h8]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h8 {x : ℝ} (hx : 0 < x) : HasDerivAt h8 (h8d x) x := by
  have heq : h8 = fun t ↦
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 259200 * t + (-21888)) +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 76032 * t + (-3456)) * Real.log t +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 0) * Real.log t ^ 2 +
      (0 * t ^ 4 + 0 * t ^ 3 + 0 * t ^ 2 + 0 * t + 0) * Real.log t ^ 3 := by
    ext t; simp only [h8]; ring
  rw [heq]
  refine (hasDerivAt_poly4Log hx.ne' (-21888) 259200 0 0 0 (-3456) 76032 0 0 0
    0 0 0 0 0 0 0 0 0 0).congr_deriv ?_
  simp only [h8d]; field_simp [hx.ne']; ring

private lemma hasDerivAt_h8d {x : ℝ} (hx : 0 < x) :
    HasDerivAt h8d (3456 * (22 * x + 1) / x ^ 2) x := by
  have hx0 := hx.ne'
  have ha : HasDerivAt (fun t ↦ 66 * Real.log t) (66 * x⁻¹) x :=
    (hasDerivAt_log hx0).const_mul (66 : ℝ)
  have hb : HasDerivAt (fun t : ℝ ↦ 3 / t) (3 * (-1 / x ^ 2)) x := by
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-1 / x ^ 2) x :=
      ((hasDerivAt_id x).inv hx0).congr_deriv (by dsimp only [id_eq])
    exact (hinv.const_mul (3 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ by simp [div_eq_mul_inv])
  refine (((hasDerivAt_const x (291 : ℝ)).fun_add ha).fun_sub hb).const_mul (1152 : ℝ)
    |>.congr_deriv ?_
  field_simp [hx0]
  ring

private lemma h1_pos_of_one_lt : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < h1 x := by
  have hh8d : h8d 1 = 331776 := by simp only [h8d, Real.log_one]; norm_num
  have hh8 : h8 1 = 237312 := by simp only [h8, Real.log_one]; norm_num
  have hh7d : h7d 1 = 124224 := by simp only [h7d, Real.log_one]; norm_num
  have hh7 : h7 1 = 32928 := by simp only [h7, Real.log_one]; norm_num
  have hh6 : h6 1 = 4704 := by simp only [h6, Real.log_one]; norm_num
  have hh5 : h5 1 = 0 := by simp only [h5, Real.log_one]; norm_num
  have hh4d : h4d 1 = 0 := by simp only [h4d, Real.log_one]; norm_num
  have hh4 : h4 1 = 0 := by simp only [h4, Real.log_one]; norm_num
  have hh3 : h3 1 = 0 := by simp only [h3, Real.log_one]; norm_num
  have hh2d : h2d 1 = 0 := by simp only [h2d, Real.log_one]; norm_num
  have hh2 : h2 1 = 0 := by simp only [h2, Real.log_one]; norm_num
  have hh1 : h1 1 = 0 := by simp only [h1, Real.log_one]; norm_num
  have h8d_pos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < h8d x :=
    pos_on_Ici_of_pos_deriv (fun x hx ↦ hasDerivAt_h8d hx)
      (fun x hx ↦ by have : 1 < x := hx; positivity) (by linarith)
  have h8_pos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < h8 x :=
    pos_on_Ici_of_pos_deriv (fun x hx ↦ hasDerivAt_h8 hx)
      (fun x hx ↦ h8d_pos x (Set.Ioi_subset_Ici_self hx)) (by linarith)
  have h7d_pos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < h7d x :=
    pos_on_Ici_of_deriv_div (fun x hx ↦ hasDerivAt_h7d hx) h8_pos (by linarith)
  have h7_pos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < h7 x :=
    pos_on_Ici_of_pos_deriv (fun x hx ↦ hasDerivAt_h7 hx)
      (fun x hx ↦ h7d_pos x (Set.Ioi_subset_Ici_self hx)) (by linarith)
  have h6_pos : ∀ x ∈ Set.Ici (1 : ℝ), 0 < h6 x :=
    pos_on_Ici_of_deriv_div (fun x hx ↦ hasDerivAt_h6 hx) h7_pos (by linarith)
  have h5_pos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < h5 x :=
    pos_on_Ioi_of_deriv_div (fun x hx ↦ hasDerivAt_h5 hx)
      (fun x hx ↦ h6_pos x (Set.Ioi_subset_Ici_self hx)) hh5.ge
  have h4d_pos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < h4d x :=
    pos_on_Ioi_of_deriv_div (fun x hx ↦ hasDerivAt_h4d hx) h5_pos hh4d.ge
  have h4_pos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < h4 x :=
    pos_on_Ioi_of_pos_deriv (fun x hx ↦ hasDerivAt_h4 hx) h4d_pos hh4.ge
  have h3_pos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < h3 x :=
    pos_on_Ioi_of_deriv_div (fun x hx ↦ hasDerivAt_h3 hx) h4_pos hh3.ge
  have h2d_pos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < h2d x :=
    pos_on_Ioi_of_deriv_div (fun x hx ↦ hasDerivAt_h2d hx) h3_pos hh2d.ge
  have h2_pos : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < h2 x :=
    pos_on_Ioi_of_pos_deriv (fun x hx ↦ hasDerivAt_h2 hx) h2d_pos hh2.ge
  exact pos_on_Ioi_of_deriv_div (fun x hx ↦ hasDerivAt_h1 hx) h2_pos hh1.ge

private lemma hFun_pos_of_one_lt {r : ℝ} (hr : 1 < r) : 0 < hFun r := by
  let hExt : ℝ → ℝ := fun x ↦ if x ≤ 1 then 0 else hFun x
  have hderiv_ext : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < deriv hExt x := by
    intro x hx
    have hx1 : 1 < x := hx
    have heq : hExt =ᶠ[𝓝 x] hFun := by
      filter_upwards [eventually_gt_nhds hx1] with y hy
      simp [hExt, not_le.mpr hy]
    rw [heq.deriv_eq]
    have hd := hasDerivAt_hFun hx1
    have hh1 : 0 < h1 x := h1_pos_of_one_lt x hx
    have hcoeff : 0 < (x - 1) ^ 2 * hDenom x ^ 2 :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr hx1)) (sq_pos_of_pos (hDenom_pos hx1))
    nlinarith
  have hcont_ext : ContinuousOn hExt (Set.Ici 1) := by
    intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx1
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      have h1_eq : hExt 1 = 0 := by simp [hExt]
      rw [h1_eq]
      refine tendsto_hFun_nhdsWithin_Ioi_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [hExt, not_le.mpr (Set.mem_Ioi.mp hy)]
    · exact (differentiableAt_of_deriv_ne_zero
        (hderiv_ext x hx1).ne').continuousAt.continuousWithinAt
  have hmono : StrictMonoOn hExt (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont_ext ?_
    rw [interior_Ici]
    exact hderiv_ext
  have hr_eq : hExt r = hFun r := by simp [hExt, not_le.mpr hr]
  have h1_eq : hExt 1 = 0 := by simp [hExt]
  rw [← hr_eq, ← h1_eq]
  exact hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hr.le hr

end StepFourCalculus

section MainTheorems

/-- Nonexistence of solutions to `IsSixKKTSol` with at least one unequal pair of opposite
coordinates `\lambda_{j_0} \neq \lambda_{j_0+3}`. -/
theorem not_exists_isSixKKTSol_opposite_ne :
    ¬ ∃ lam nu : ZMod 6 → ℝ, IsSixKKTSol lam nu ∧ ∃ j₀ : ZMod 6, lam j₀ ≠ lam (j₀ + 3) := by
  rintro ⟨lam, nu, hsol, j₀, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hr1, _, _, hhr⟩ := kkt_hFun_eq_zero hsol hlt
    exact absurd hhr (hFun_pos_of_one_lt hr1).ne'
  · have hlt' : lam (j₀ + 3) < lam ((j₀ + 3) + 3) := by
      simpa [zmod6_add_three_add_three] using hgt
    obtain ⟨hr1, _, _, hhr⟩ := kkt_hFun_eq_zero hsol hlt'
    exact absurd hhr (hFun_pos_of_one_lt hr1).ne'

/-- Global nonexistence of solutions to the `n = 6` KKT system `IsSixKKTSol`. -/
theorem not_exists_isSixKKTSol :
    ¬ ∃ lam nu : ZMod 6 → ℝ, IsSixKKTSol lam nu := by
  rintro ⟨lam, nu, hsol⟩
  by_cases heq : ∀ j : ZMod 6, lam j = lam (j + 3)
  · exact not_exists_isSixKKTSol_opposite_eq ⟨lam, nu, hsol, heq⟩
  · push Not at heq
    exact not_exists_isSixKKTSol_opposite_ne ⟨lam, nu, hsol, heq⟩

end MainTheorems

end Papers.arxiv_2512_03489
