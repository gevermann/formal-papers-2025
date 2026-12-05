module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Polynomial Continued
   Fractions for Algebraic Numbers", arXiv:2502.19575, https://arxiv.org/abs/2502.19575.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Root Localization and Fractional Linear Symmetries of $x^3 - cx + c$

Formalizes Lemmas 2.8 and 2.9 (`\label{lem55}` and `\label{lem6}`) of Henri Cohen's
*Polynomial Continued Fractions for Algebraic Numbers* (`arXiv:2502.19575`).

## Main declarations

- `trinomialCubicPoly`: the cubic polynomial $X^3 - cX + c$ over a commutative ring.
- `exists_three_roots_trinomial`: for $c > 27/4$, $x^3 - cx + c = 0$ has three distinct real
  roots $\beta_1 < -3 < 1 < \beta_2 < 3/2 < \beta_3$ (Lemma 2.8 / `\label{lem55}`).
- `phiTransform`, `phiMatrix`, `phiGL`, `phiParam`: the fractional linear transformation
  $\phi_c(x) = \frac{3c(x - 3)}{(2c - 27)x}$ and induced parameter
  $C = \frac{27c^2}{(2c - 27)^2}$.
- `phiTransform_roots_of_lt_half`, `phiTransform_roots_of_gt_half`: exact permutation of the
  ordered roots $(\beta_1, \beta_2, \beta_3)$ onto $(\gamma_1, \gamma_2, \gamma_3)$ in both
  regimes $27/4 < c < 27/2$ and $c > 27/2$ (Lemma 2.9 / `\label{lem6}`).

## Source correspondence

From `main.tex` (`arXiv:2502.19575`):
- Lemma 2.8 (`\label{lem55}`, lines 189–194): `exists_three_roots_trinomial`.
- Lemma 2.9 (`\label{lem6}`, lines 196–209): `phiTransform`, `phiMatrix`, `phiGL`, `phiParam`,
  `phiTransform_is_root`, `phiTransform_roots_of_lt_half`, `phiTransform_roots_of_gt_half`.
-/

public section

namespace Papers.arxiv_2502_19575

open Polynomial
open scoped Matrix

/-! ### The depressed trinomial $x^3 - cx + c$ and its three real roots -/

/-- The trinomial polynomial $X^3 - cX + c$ over a commutative ring $R$. -/
noncomputable def trinomialCubicPoly {R : Type*} [CommRing R] (c : R) : R[X] :=
  X ^ 3 - C c * X + C c

/-- Unfolding formula for `trinomialCubicPoly`. -/
theorem trinomialCubicPoly_def {R : Type*} [CommRing R] (c : R) :
    trinomialCubicPoly c = X ^ 3 - C c * X + C c := by rfl

/-- Evaluation formula for `trinomialCubicPoly`. -/
@[simp, grind =]
theorem eval_trinomialCubicPoly {R : Type*} [CommRing R] (c x : R) :
    (trinomialCubicPoly c).eval x = x ^ 3 - c * x + c := by
  simp [trinomialCubicPoly_def]

private lemma degree_trinomial_tail_lt {R : Type*} [CommRing R] (c : R) :
    (C (-c) * X + C c).degree < ((3 : ℕ) : WithBot ℕ) := by
  calc (C (-c) * X + C c).degree ≤ max (C (-c) * X).degree (C c).degree := degree_add_le _ _
    _ ≤ max 1 0 := max_le_max (degree_C_mul_X_le (-c)) degree_C_le
    _ < (3 : ℕ) := by decide

/-- The cubic polynomial `trinomialCubicPoly c` is monic. -/
theorem monic_trinomialCubicPoly {R : Type*} [CommRing R] (c : R) :
    (trinomialCubicPoly c).Monic := by
  rw [trinomialCubicPoly_def, sub_eq_add_neg, add_assoc, ← neg_mul, ← C_neg]
  exact monic_X_pow_add (degree_trinomial_tail_lt c)

/-- Over a nontrivial commutative ring, `trinomialCubicPoly c` has natural degree `3`. -/
theorem natDegree_trinomialCubicPoly {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (trinomialCubicPoly c).natDegree = 3 := by
  rw [trinomialCubicPoly_def, sub_eq_add_neg, add_assoc, ← neg_mul, ← C_neg]
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_trinomial_tail_lt c),
    natDegree_X_pow]

/-- If $c > 27/4$, the equation $x^3 - cx + c = 0$ has three real roots
$\beta_1, \beta_2, \beta_3$ satisfying $\beta_1 < -3 < 1 < \beta_2 < 3/2 < \beta_3$,
factoring $X^3 - cX + c = (X - \beta_1)(X - \beta_2)(X - \beta_3)$. -/
theorem exists_three_roots_trinomial {c : ℝ} (hc : 27 / 4 < c) :
    ∃ β₁ β₂ β₃ : ℝ,
      β₁ < -3 ∧ 1 < β₂ ∧ β₂ < 3 / 2 ∧ 3 / 2 < β₃ ∧
      β₁ ^ 3 - c * β₁ + c = 0 ∧
      β₂ ^ 3 - c * β₂ + c = 0 ∧
      β₃ ^ 3 - c * β₃ + c = 0 ∧
      trinomialCubicPoly c = (X - C β₁) * (X - C β₂) * (X - C β₃) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - c * x + c
  have hf_cont : Continuous f := by fun_prop
  have hc_pos : 0 < c := by linarith
  have h_neg3 : 0 < f (-3) := by
    dsimp [f]
    linarith
  have h_one : 0 < f 1 := by
    dsimp [f]
    linarith
  have h_three_halves : f (3 / 2) < 0 := by
    dsimp [f]
    linarith
  have h_left : f (-(c + 4)) < 0 := by
    dsimp [f]
    nlinarith [sq_nonneg c]
  have h_right : 0 < f (c + 4) := by
    dsimp [f]
    nlinarith [sq_nonneg c]
  have hle1 : -(c + 4) ≤ -3 := by linarith
  obtain ⟨β₁, hβ₁_mem, hβ₁_eq⟩ :=
    intermediate_value_Icc hle1 hf_cont.continuousOn ⟨h_left.le, h_neg3.le⟩
  have hβ₁_lt : β₁ < -3 := by
    rcases lt_or_eq_of_le hβ₁_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hle2 : (1 : ℝ) ≤ 3 / 2 := by norm_num
  obtain ⟨β₂, hβ₂_mem, hβ₂_eq⟩ :=
    intermediate_value_Icc' hle2 hf_cont.continuousOn ⟨h_three_halves.le, h_one.le⟩
  have hβ₂_gt : 1 < β₂ := by
    rcases lt_or_eq_of_le hβ₂_mem.1 with hlt | h_eq
    · exact hlt
    · rw [← h_eq] at hβ₂_eq
      linarith
  have hβ₂_lt : β₂ < 3 / 2 := by
    rcases lt_or_eq_of_le hβ₂_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hle3 : (3 / 2 : ℝ) ≤ c + 4 := by linarith
  obtain ⟨β₃, hβ₃_mem, hβ₃_eq⟩ :=
    intermediate_value_Icc hle3 hf_cont.continuousOn ⟨h_three_halves.le, h_right.le⟩
  have hβ₃_gt : 3 / 2 < β₃ := by
    rcases lt_or_eq_of_le hβ₃_mem.1 with hlt | h_eq
    · exact hlt
    · rw [← h_eq] at hβ₃_eq
      linarith
  have hroot1 : IsRoot (trinomialCubicPoly c) β₁ := by
    rw [IsRoot, eval_trinomialCubicPoly]
    exact hβ₁_eq
  have hroot2 : IsRoot (trinomialCubicPoly c) β₂ := by
    rw [IsRoot, eval_trinomialCubicPoly]
    exact hβ₂_eq
  have hroot3 : IsRoot (trinomialCubicPoly c) β₃ := by
    rw [IsRoot, eval_trinomialCubicPoly]
    exact hβ₃_eq
  have hdvd1 : X - C β₁ ∣ trinomialCubicPoly c := dvd_iff_isRoot.mpr hroot1
  obtain ⟨q₁, hq₁⟩ := hdvd1
  have hq₁_root2 : IsRoot q₁ β₂ := by
    have h0 : (trinomialCubicPoly c).eval β₂ = 0 := hroot2
    rw [hq₁, eval_mul, eval_sub, eval_X, eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (by linarith))
  obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr hq₁_root2
  have hq₂_root3 : IsRoot q₂ β₃ := by
    have h0 : (trinomialCubicPoly c).eval β₃ = 0 := hroot3
    rw [hq₁, hq₂, eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C] at h0
    rw [← mul_assoc] at h0
    have hne1 : β₃ - β₁ ≠ 0 := by linarith
    have hne2 : β₃ - β₂ ≠ 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hne1 hne2)
  obtain ⟨q₃, hq₃⟩ := dvd_iff_isRoot.mpr hq₂_root3
  have hprod_monic : ((X - C β₁) * (X - C β₂) * (X - C β₃)).Monic :=
    ((monic_X_sub_C β₁).mul (monic_X_sub_C β₂)).mul (monic_X_sub_C β₃)
  have hfac : trinomialCubicPoly c = (X - C β₁) * (X - C β₂) * (X - C β₃) * q₃ := by
    rw [hq₁, hq₂, hq₃]
    ring
  have hq₃_one : q₃ = 1 := by
    have hq₃_ne : q₃ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac
      exact (monic_trinomialCubicPoly c).ne_zero hfac
    have hdeg_eq : (trinomialCubicPoly c).natDegree =
        ((X - C β₁) * (X - C β₂) * (X - C β₃)).natDegree + q₃.natDegree := by
      rw [hfac, natDegree_mul hprod_monic.ne_zero hq₃_ne]
    have hdeg_lhs : (trinomialCubicPoly c).natDegree = 3 := natDegree_trinomialCubicPoly c
    have hdeg_prod : ((X - C β₁) * (X - C β₂) * (X - C β₃)).natDegree = 3 := by
      rw [natDegree_mul ((monic_X_sub_C β₁).mul (monic_X_sub_C β₂)).ne_zero
          (monic_X_sub_C β₃).ne_zero,
        natDegree_mul (monic_X_sub_C β₁).ne_zero (monic_X_sub_C β₂).ne_zero,
        natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    have hq₃_deg : q₃.natDegree = 0 := by omega
    have hq₃_monic : q₃.Monic := by
      have hlc : (trinomialCubicPoly c).leadingCoeff =
          ((X - C β₁) * (X - C β₂) * (X - C β₃)).leadingCoeff * q₃.leadingCoeff := by
        rw [hfac, leadingCoeff_mul]
      rw [(monic_trinomialCubicPoly c).leadingCoeff, hprod_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    exact eq_one_of_monic_natDegree_zero hq₃_monic hq₃_deg
  rw [hq₃_one, mul_one] at hfac
  exact ⟨β₁, β₂, β₃, hβ₁_lt, hβ₂_gt, hβ₂_lt, hβ₃_gt, hβ₁_eq, hβ₂_eq, hβ₃_eq, hfac⟩

/-- Exact characterization of real roots of $x^3 - cx + c = 0$ given a linear factorization. -/
theorem trinomial_root_iff_of_three_roots {c β₁ β₂ β₃ : ℝ}
    (hfac : trinomialCubicPoly c = (X - C β₁) * (X - C β₂) * (X - C β₃)) (x : ℝ) :
    x ^ 3 - c * x + c = 0 ↔ x = β₁ ∨ x = β₂ ∨ x = β₃ := by
  rw [← eval_trinomialCubicPoly, hfac, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub,
    eval_X, eval_C, eval_C, eval_C]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-! ### Fractional linear transformation $\phi_c$ and parameter $C = \frac{27c^2}{(2c-27)^2}$ -/

/-- The fractional linear transformation $\phi_c(x) = \frac{3c(x - 3)}{(2c - 27)x}$. -/
noncomputable def phiTransform (c x : ℝ) : ℝ :=
  3 * c * (x - 3) / ((2 * c - 27) * x)

/-- Unfolding formula for `phiTransform`. -/
theorem phiTransform_def (c x : ℝ) :
    phiTransform c x = 3 * c * (x - 3) / ((2 * c - 27) * x) := by rfl

/-- The rational $2 \times 2$ matrix representing $\phi_c$. -/
def phiMatrix (c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 * c
    | 0, 1 => -9 * c
    | 1, 0 => 2 * c - 27
    | 1, 1 => 0

/-- Unfolding formula for `phiMatrix`. -/
theorem phiMatrix_def (c : ℚ) :
    phiMatrix c = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 3 * c
      | 0, 1 => -9 * c
      | 1, 0 => 2 * c - 27
      | 1, 1 => 0 := by rfl

/-- Entrywise evaluation formula for `phiMatrix`. -/
@[simp]
theorem phiMatrix_apply (c : ℚ) (i j : Fin 2) :
    phiMatrix c i j = match i, j with
      | 0, 0 => 3 * c
      | 0, 1 => -9 * c
      | 1, 0 => 2 * c - 27
      | 1, 1 => 0 := by rfl

/-- For $c \ne 0$ and $c \ne 27/2$, `phiMatrix c` has unit determinant. -/
theorem phiMatrix_isUnit_det {c : ℚ} (hc0 : c ≠ 0) (hc : c ≠ 27 / 2) :
    IsUnit (phiMatrix c).det := by
  rw [Matrix.det_fin_two]
  have h2 : 2 * c - 27 ≠ 0 := by
    intro h0
    apply hc
    linarith
  have hdet : phiMatrix c 0 0 * phiMatrix c 1 1 - phiMatrix c 0 1 * phiMatrix c 1 0 =
      9 * c * (2 * c - 27) := by
    simp [phiMatrix_apply]
  rw [hdet]
  exact IsUnit.mk0 _ (mul_ne_zero (mul_ne_zero (by norm_num) hc0) h2)

/-- For $c \ne 0$ and $c \ne 27/2$, `phiMatrix c` lies in $\mathrm{GL}_2(\mathbb{Q})$. -/
noncomputable def phiGL (c : ℚ) (hc0 : c ≠ 0) (hc : c ≠ 27 / 2) :
    Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mk'' (phiMatrix c) (phiMatrix_isUnit_det hc0 hc)

/-- Unfolding formula for `phiGL`. -/
theorem phiGL_def (c : ℚ) (hc0 : c ≠ 0) (hc : c ≠ 27 / 2) :
    phiGL c hc0 hc =
      Matrix.GeneralLinearGroup.mk'' (phiMatrix c) (phiMatrix_isUnit_det hc0 hc) := by rfl

/-- Underlying matrix of `phiGL`. -/
@[simp]
theorem phiGL_val (c : ℚ) (hc0 : c ≠ 0) (hc : c ≠ 27 / 2) :
    (phiGL c hc0 hc).val = phiMatrix c := by rfl

/-- Evaluating the Möbius action of `phiGL c` recovers `phiTransform c`. -/
theorem phiGL_apply_eq (c : ℚ) (hc0 : c ≠ 0) (hc : c ≠ 27 / 2) (x : ℝ) :
    (((phiGL c hc0 hc).val 0 0 : ℚ) * x + ((phiGL c hc0 hc).val 0 1 : ℚ)) /
      (((phiGL c hc0 hc).val 1 0 : ℚ) * x + ((phiGL c hc0 hc).val 1 1 : ℚ)) =
      phiTransform (c : ℝ) x := by
  simp only [phiGL_val, phiMatrix_apply, phiTransform_def]
  push_cast
  ring

/-- The transformed trinomial parameter $C(c) = \frac{27 c^2}{(2c - 27)^2}$. -/
noncomputable def phiParam (c : ℝ) : ℝ :=
  27 * c ^ 2 / (2 * c - 27) ^ 2

/-- Unfolding formula for `phiParam`. -/
theorem phiParam_def (c : ℝ) :
    phiParam c = 27 * c ^ 2 / (2 * c - 27) ^ 2 := by rfl

/-- If $c > 27/4$ and $c \ne 27/2$, then $C(c) > 27/4$. -/
theorem phiParam_gt_quarter {c : ℝ} (hc : 27 / 4 < c) (hne : c ≠ 27 / 2) :
    27 / 4 < phiParam c := by
  have hden_ne : 2 * c - 27 ≠ 0 := by
    intro h0
    apply hne
    linarith
  have hden_pos : 0 < (2 * c - 27) ^ 2 := sq_pos_of_ne_zero hden_ne
  rw [phiParam_def, lt_div_iff₀ hden_pos]
  nlinarith

/-- If $c \in \mathbb{Q}$ and $c \ne 27/2$, then $C(c) \ne 27/2$ (as $2(c - 27)^2 = 27^2$ has no
rational root). -/
theorem phiParam_rat_ne_half (c : ℚ) (hne : c ≠ 27 / 2) :
    phiParam (c : ℝ) ≠ 27 / 2 := by
  intro heq
  have hden_ne : (2 : ℝ) * (c : ℝ) - 27 ≠ 0 := by
    intro h0
    apply hne
    have : (c : ℝ) = ((27 / 2 : ℚ) : ℝ) := by
      push_cast
      linarith
    exact Rat.cast_injective this
  rw [phiParam_def, div_eq_iff (sq_pos_of_ne_zero hden_ne).ne'] at heq
  have hq : (27 : ℚ) * c ^ 2 = (27 / 2 : ℚ) * (2 * c - 27) ^ 2 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact heq
  have hsq : (2 * c - 54) ^ 2 = 2 * 27 ^ 2 := by linear_combination -(4 / 27 : ℚ) * hq
  let r : ℚ := (2 * c - 54) / 27
  have hr2 : r ^ 2 = 2 := by
    dsimp [r]
    rw [div_pow, hsq]
    norm_num
  have hrat : (r.num : ℚ) = r * r.den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz)).mp (Rat.num_div_den r)
  have hq2 : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    calc (r.num : ℚ) ^ 2 = r ^ 2 * (r.den : ℚ) ^ 2 := by rw [hrat]; ring
      _ = 2 * (r.den : ℚ) ^ 2 := by rw [hr2]
  have hz : (r.num ^ 2 : ℤ) = 2 * (r.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hq2
  have hnum_sq : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    rw [← Int.natAbs_sq r.num] at hz
    exact_mod_cast hz
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨r.den ^ 2, hnum_sq⟩
  rw [hk, mul_pow] at hnum_sq
  have hden_sq : r.den ^ 2 = 2 * k ^ 2 := by linarith
  have h2nat_den : 2 ∣ r.den := Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden_sq⟩
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h2_dvd_one : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ h2nat_den
  omega

/-- Algebraic identity: if $x \ne 0$ satisfies $x^3 - cx + c = 0$ with $c \ne 0$ and
$c \ne 27/2$, then $y = \phi_c(x)$ satisfies $y^3 - C(c) y + C(c) = 0$. -/
theorem phiTransform_is_root {c x : ℝ} (hc0 : c ≠ 0) (hc : c ≠ 27 / 2) (hx0 : x ≠ 0)
    (hx : x ^ 3 - c * x + c = 0) :
    (phiTransform c x) ^ 3 - phiParam c * phiTransform c x + phiParam c = 0 := by
  have hden_ne : 2 * c - 27 ≠ 0 := by
    intro h0
    apply hc
    linarith
  have hnum0 :
      (3 * c * (x - 3)) ^ 3 - 27 * c ^ 2 * (3 * c * (x - 3)) * x ^ 2 +
        27 * c ^ 2 * (2 * c - 27) * x ^ 3 = 0 := by
    linear_combination -729 * c ^ 2 * hx
  rw [phiTransform_def, phiParam_def]
  have hdiv :
      (3 * c * (x - 3) / ((2 * c - 27) * x)) ^ 3 -
        27 * c ^ 2 / (2 * c - 27) ^ 2 * (3 * c * (x - 3) / ((2 * c - 27) * x)) +
        27 * c ^ 2 / (2 * c - 27) ^ 2 =
      ((3 * c * (x - 3)) ^ 3 - 27 * c ^ 2 * (3 * c * (x - 3)) * x ^ 2 +
        27 * c ^ 2 * (2 * c - 27) * x ^ 3) / ((2 * c - 27) ^ 3 * x ^ 3) := by
    field_simp
  rw [hdiv, hnum0, zero_div]

private lemma phiTransform_root_three_lt {c x : ℝ} (hc : 27 / 2 < c)
    (hx : x ^ 3 - c * x + c = 0) (hx_gt : 3 / 2 < x) : 3 < x := by
  by_contra! hle
  have hx1_pos : 0 < x - 1 := by linarith
  have hlt : 0 < x ^ 3 - (27 / 2 : ℝ) * (x - 1) := by
    have hmul : (27 / 2 : ℝ) * (x - 1) < c * (x - 1) := mul_lt_mul_of_pos_right hc hx1_pos
    linarith [show c * (x - 1) = c * x - c by ring]
  have hfac : x ^ 3 - (27 / 2 : ℝ) * (x - 1) =
      (1 / 2 : ℝ) * (x - 3) * (2 * x ^ 2 + 6 * x - 9) := by ring
  have h1 : x - 3 ≤ 0 := sub_nonpos.mpr hle
  have h2 : 0 < 2 * x ^ 2 + 6 * x - 9 := by nlinarith
  have hle0 : (1 / 2 : ℝ) * (x - 3) * (2 * x ^ 2 + 6 * x - 9) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1) h2.le
  linarith

/-- When $27/4 < c < 27/2$, the map $\phi_c$ sends the three ordered roots
$(\beta_1, \beta_2, \beta_3)$ of $x^3 - cx + c = 0$ to $(\gamma_1, \gamma_3, \gamma_2)$,
where $\gamma_1 < -3 < 1 < \gamma_2 < 3/2 < \gamma_3$ are the roots of
$x^3 - C(c) x + C(c) = 0$. -/
theorem phiTransform_roots_of_lt_half {c β₁ β₂ β₃ γ₁ γ₂ γ₃ : ℝ}
    (hc1 : 27 / 4 < c) (hc2 : c < 27 / 2)
    (hβ₁_lt : β₁ < -3) (hβ₂_gt : 1 < β₂) (hβ₂_lt : β₂ < 3 / 2) (hβ₃_gt : 3 / 2 < β₃)
    (hβ₁ : β₁ ^ 3 - c * β₁ + c = 0) (hβ₂ : β₂ ^ 3 - c * β₂ + c = 0)
    (hβ₃ : β₃ ^ 3 - c * β₃ + c = 0)
    (hγ₁_lt : γ₁ < -3) (hγ₂_gt : 1 < γ₂) (hγ₂_lt : γ₂ < 3 / 2) (hγ₃_gt : 3 / 2 < γ₃)
    (hγfac : trinomialCubicPoly (phiParam c) = (X - C γ₁) * (X - C γ₂) * (X - C γ₃)) :
    phiTransform c β₁ = γ₁ ∧ phiTransform c β₂ = γ₃ ∧ phiTransform c β₃ = γ₂ := by
  have hc0 : c ≠ 0 := by linarith
  have hc_ne : c ≠ 27 / 2 := hc2.ne
  have hden_neg : 2 * c - 27 < 0 := by linarith
  have hnum_pos : 0 < 3 * c := by linarith
  have hβ₁_ne : β₁ ≠ 0 := by linarith
  have hβ₂_ne : β₂ ≠ 0 := by linarith
  have hβ₃_ne : β₃ ≠ 0 := by linarith
  have hr1 : phiTransform c β₁ = γ₁ ∨ phiTransform c β₁ = γ₂ ∨ phiTransform c β₁ = γ₃ :=
    (trinomial_root_iff_of_three_roots hγfac _).mp
      (phiTransform_is_root hc0 hc_ne hβ₁_ne hβ₁)
  have hr2 : phiTransform c β₂ = γ₁ ∨ phiTransform c β₂ = γ₂ ∨ phiTransform c β₂ = γ₃ :=
    (trinomial_root_iff_of_three_roots hγfac _).mp
      (phiTransform_is_root hc0 hc_ne hβ₂_ne hβ₂)
  have hr3 : phiTransform c β₃ = γ₁ ∨ phiTransform c β₃ = γ₂ ∨ phiTransform c β₃ = γ₃ :=
    (trinomial_root_iff_of_three_roots hγfac _).mp
      (phiTransform_is_root hc0 hc_ne hβ₃_ne hβ₃)
  have hp1_neg : phiTransform c β₁ < 0 := by
    rw [phiTransform_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum_pos (by linarith))
      (mul_pos_of_neg_of_neg hden_neg (by linarith))
  have hp2_pos : 0 < phiTransform c β₂ := by
    rw [phiTransform_def]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hnum_pos (by linarith))
      (mul_neg_of_neg_of_pos hden_neg (by linarith))
  have hp3_pos : 0 < phiTransform c β₃ := by
    rw [phiTransform_def]
    have hβ₃_lt3 : β₃ < 3 := by
      by_contra! hge
      have h3 : 0 < (3 : ℝ) ^ 3 - c * 3 + c := by linarith
      have hfac3 : β₃ ^ 3 - c * β₃ + c - ((3 : ℝ) ^ 3 - c * 3 + c) =
          (β₃ - 3) * (β₃ ^ 2 + 3 * β₃ + 9 - c) := by ring
      have hquad : 0 < β₃ ^ 2 + 3 * β₃ + 9 - c := by nlinarith
      have hprod : 0 ≤ (β₃ - 3) * (β₃ ^ 2 + 3 * β₃ + 9 - c) :=
        mul_nonneg (sub_nonneg.mpr hge) hquad.le
      linarith
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hnum_pos (by linarith))
      (mul_neg_of_neg_of_pos hden_neg (by linarith))
  have hp3_lt_hp2 : phiTransform c β₃ < phiTransform c β₂ := by
    rw [phiTransform_def, phiTransform_def]
    have hd2_neg : (2 * c - 27) * β₂ < 0 := mul_neg_of_neg_of_pos hden_neg (by linarith)
    have hd3_neg : (2 * c - 27) * β₃ < 0 := mul_neg_of_neg_of_pos hden_neg (by linarith)
    rw [div_lt_iff_of_neg hd3_neg, div_mul_eq_mul_div, div_lt_iff_of_neg hd2_neg]
    have hdiff : (3 * c * (β₃ - 3)) * ((2 * c - 27) * β₂) -
        (3 * c * (β₂ - 3)) * ((2 * c - 27) * β₃) =
        9 * c * (2 * c - 27) * (β₃ - β₂) := by ring
    have hneg : 9 * c * (2 * c - 27) * (β₃ - β₂) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hden_neg) (by linarith)
    linarith
  have h1 : phiTransform c β₁ = γ₁ := by
    rcases hr1 with h | h | h
    · exact h
    · linarith
    · linarith
  have h23 : phiTransform c β₂ = γ₃ ∧ phiTransform c β₃ = γ₂ := by
    rcases hr2 with h2 | h2 | h2 <;> rcases hr3 with h3 | h3 | h3 <;>
      first | exact ⟨h2, h3⟩ | (exfalso; linarith)
  exact ⟨h1, h23.1, h23.2⟩

/-- When $c > 27/2$, the map $\phi_c$ sends the three ordered roots
$(\beta_1, \beta_2, \beta_3)$ of $x^3 - cx + c = 0$ to $(\gamma_3, \gamma_1, \gamma_2)$,
where $\gamma_1 < -3 < 1 < \gamma_2 < 3/2 < \gamma_3$ are the roots of
$x^3 - C(c) x + C(c) = 0$. -/
theorem phiTransform_roots_of_gt_half {c β₁ β₂ β₃ γ₁ γ₂ γ₃ : ℝ}
    (hc : 27 / 2 < c)
    (hβ₁_lt : β₁ < -3) (hβ₂_gt : 1 < β₂) (hβ₂_lt : β₂ < 3 / 2) (hβ₃_gt : 3 / 2 < β₃)
    (hβ₁ : β₁ ^ 3 - c * β₁ + c = 0) (hβ₂ : β₂ ^ 3 - c * β₂ + c = 0)
    (hβ₃ : β₃ ^ 3 - c * β₃ + c = 0)
    (hγ₁_lt : γ₁ < -3) (hγ₂_gt : 1 < γ₂) (hγ₂_lt : γ₂ < 3 / 2) (hγ₃_gt : 3 / 2 < γ₃)
    (hγfac : trinomialCubicPoly (phiParam c) = (X - C γ₁) * (X - C γ₂) * (X - C γ₃)) :
    phiTransform c β₁ = γ₃ ∧ phiTransform c β₂ = γ₁ ∧ phiTransform c β₃ = γ₂ := by
  have hc0 : c ≠ 0 := by linarith
  have hc_ne : c ≠ 27 / 2 := hc.ne'
  have hden_pos : 0 < 2 * c - 27 := by linarith
  have hnum_pos : 0 < 3 * c := by linarith
  have hβ₁_ne : β₁ ≠ 0 := by linarith
  have hβ₂_ne : β₂ ≠ 0 := by linarith
  have hβ₃_ne : β₃ ≠ 0 := by linarith
  have hβ₃_gt3 : 3 < β₃ := phiTransform_root_three_lt hc hβ₃ hβ₃_gt
  have hr1 : phiTransform c β₁ = γ₁ ∨ phiTransform c β₁ = γ₂ ∨ phiTransform c β₁ = γ₃ :=
    (trinomial_root_iff_of_three_roots hγfac _).mp
      (phiTransform_is_root hc0 hc_ne hβ₁_ne hβ₁)
  have hr2 : phiTransform c β₂ = γ₁ ∨ phiTransform c β₂ = γ₂ ∨ phiTransform c β₂ = γ₃ :=
    (trinomial_root_iff_of_three_roots hγfac _).mp
      (phiTransform_is_root hc0 hc_ne hβ₂_ne hβ₂)
  have hr3 : phiTransform c β₃ = γ₁ ∨ phiTransform c β₃ = γ₂ ∨ phiTransform c β₃ = γ₃ :=
    (trinomial_root_iff_of_three_roots hγfac _).mp
      (phiTransform_is_root hc0 hc_ne hβ₃_ne hβ₃)
  have hp2_neg : phiTransform c β₂ < 0 := by
    rw [phiTransform_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum_pos (by linarith))
      (mul_pos hden_pos (by linarith))
  have hp3_pos : 0 < phiTransform c β₃ := by
    rw [phiTransform_def]
    exact div_pos (mul_pos hnum_pos (by linarith)) (mul_pos hden_pos (by linarith))
  have hp3_lt_hp1 : phiTransform c β₃ < phiTransform c β₁ := by
    rw [phiTransform_def, phiTransform_def]
    have hd1_neg : (2 * c - 27) * β₁ < 0 := mul_neg_of_pos_of_neg hden_pos (by linarith)
    have hd3_pos : 0 < (2 * c - 27) * β₃ := mul_pos hden_pos (by linarith)
    rw [div_lt_iff₀ hd3_pos, div_mul_eq_mul_div, lt_div_iff_of_neg hd1_neg]
    have hdiff : (3 * c * (β₃ - 3)) * ((2 * c - 27) * β₁) -
        (3 * c * (β₁ - 3)) * ((2 * c - 27) * β₃) =
        9 * c * (2 * c - 27) * (β₃ - β₁) := by ring
    have hpos : 0 < 9 * c * (2 * c - 27) * (β₃ - β₁) :=
      mul_pos (mul_pos (by linarith) hden_pos) (by linarith)
    linarith
  have h2 : phiTransform c β₂ = γ₁ := by
    rcases hr2 with h | h | h
    · exact h
    · linarith
    · linarith
  have h13 : phiTransform c β₁ = γ₃ ∧ phiTransform c β₃ = γ₂ := by
    rcases hr1 with h1 | h1 | h1 <;> rcases hr3 with h3 | h3 | h3 <;>
      first | exact ⟨h1, h3⟩ | (exfalso; linarith)
  exact ⟨h13.1, h2, h13.2⟩

end Papers.arxiv_2502_19575
