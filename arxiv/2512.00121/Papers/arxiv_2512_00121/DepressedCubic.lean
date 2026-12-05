module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Rupture in Aperiodic
   Nonlinear Oscillators: Theory and Simulation", arXiv:2512.00121,
   https://arxiv.org/abs/2512.00121v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.TFAE

/-!
# Depressed Cubic Double-Root Criterion and Rupture Parameter $C$

This module formalizes the depressed cubic double-root and discriminant equivalence and the
initial-condition parameter $C$ from Subsection 2.1 of Johannes Hagel,
*Tube Rupture in Aperiodic Nonlinear Oscillators: Theory and Simulation* (`arXiv:2512.00121`),
building directly on `Real.signedCbrt` from `PaperLib.Analysis.Real.CardanoCubic` and
`Cubic` from `Mathlib.Algebra.CubicDiscriminant`.

## Main declarations

* `depressedCubic`, `depressedCubicEval`, `depressedCubicDeriv`: the depressed cubic polynomial
  $F(r) = A r^3 + B r^2 + D$ and its radial derivative $F'(r) = 3 A r^2 + 2 B r$.
* `ruptureRadius`: the nonzero critical radius $r^* = -\frac{2B}{3A}$.
* `depressedCubic_doubleRoot_tfae` and `depressedCubic_doubleRoot_iff`: equivalence between
  existence of a nonzero double root of $F(r)$, vanishing of $F(r^*)$, the fundamental algebraic
  rupture relation $D + \frac{4}{27}\frac{B^3}{A^2} = 0$, vanishing of the cubic discriminant,
  and $B = \left(-\frac{27}{4} D A^2\right)^{1/3}$ via `Real.signedCbrt`.
* `depressedCubic_toPoly_eq_of_ruptureCond` and `two_le_rootMultiplicity_ruptureRadius`: explicit
  factorization $A (X - r^*)^2 (X - \frac{B}{3A})$ and root multiplicity $\ge 2$ at $r^*$.
* `ruptureParamC`, `ruptureParamC_pos`, and `ruptureParamC_lt_pow_three_iff`: the initial-condition
  parameter $C = z_0^2 (3 y_0^{5/2} + 2 z_0) / y_0^{9/2}$, its positivity on the potential-well
  region, and the sub-separatrix threshold $C < y_0^3 \iff z_0 < \frac{1}{2} y_0^{5/2}$.

## Source correspondence

* Subsection 2.1, Eq. (13)–(23) (`paper3.tex`, lines 325–370): depressed cubic $A r^3 + B r^2 + D$,
  nontrivial critical point $r^* = -2B/(3A)$, algebraic rupture relation $D + 4 B^3 / (27 A^2) = 0$,
  closed-form expression for $B$ via the signed real cube root, and definition and positivity of
  the rupture parameter $C$.

## Formalization Notes

* None in the algebraic double-root derivation or parameter $C$ formula formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### Depressed Cubic Polynomial, Critical Radius, and Discriminant -/

/-- The depressed cubic polynomial $A r^3 + B r^2 + D$ with vanishing linear coefficient. -/
def depressedCubic (A B D : ℝ) : Cubic ℝ :=
  ⟨A, B, 0, D⟩

/-- Definitional unfolding of `depressedCubic`. -/
theorem depressedCubic_def (A B D : ℝ) : depressedCubic A B D = ⟨A, B, 0, D⟩ :=
  rfl

@[simp]
theorem depressedCubic_a (A B D : ℝ) : (depressedCubic A B D).a = A :=
  rfl

@[simp]
theorem depressedCubic_b (A B D : ℝ) : (depressedCubic A B D).b = B :=
  rfl

@[simp]
theorem depressedCubic_c (A B D : ℝ) : (depressedCubic A B D).c = 0 :=
  rfl

@[simp]
theorem depressedCubic_d (A B D : ℝ) : (depressedCubic A B D).d = D :=
  rfl

/-- Evaluation $F(r) = A r^3 + B r^2 + D$ of the depressed cubic. -/
def depressedCubicEval (A B D r : ℝ) : ℝ :=
  A * r ^ 3 + B * r ^ 2 + D

/-- Definitional unfolding of `depressedCubicEval`. -/
theorem depressedCubicEval_def (A B D r : ℝ) :
    depressedCubicEval A B D r = A * r ^ 3 + B * r ^ 2 + D :=
  rfl

/-- Evaluating `(depressedCubic A B D).toPoly` at `r` agrees with `depressedCubicEval A B D r`. -/
@[simp]
theorem depressedCubic_toPoly_eval (A B D r : ℝ) :
    (depressedCubic A B D).toPoly.eval r = depressedCubicEval A B D r := by
  simp [depressedCubic, depressedCubicEval, Cubic.toPoly]

/-- Evaluation of the depressed cubic at $r = 0$ equals $D$. -/
@[simp]
theorem depressedCubicEval_zero (A B D : ℝ) : depressedCubicEval A B D 0 = D := by
  simp [depressedCubicEval]

/-- Radial derivative $F'(r) = 3 A r^2 + 2 B r$ of the depressed cubic
$F(r) = A r^3 + B r^2 + D$. -/
def depressedCubicDeriv (A B r : ℝ) : ℝ :=
  3 * A * r ^ 2 + 2 * B * r

/-- Definitional unfolding of `depressedCubicDeriv`. -/
theorem depressedCubicDeriv_def (A B r : ℝ) :
    depressedCubicDeriv A B r = 3 * A * r ^ 2 + 2 * B * r :=
  rfl

/-- The radial derivative vanishes at $r = 0$. -/
@[simp]
theorem depressedCubicDeriv_zero (A B : ℝ) : depressedCubicDeriv A B 0 = 0 := by
  simp [depressedCubicDeriv]

/-- Nontrivial critical radius $r^* = -\frac{2B}{3A}$ of the depressed cubic $A r^3 + B r^2 + D$. -/
noncomputable def ruptureRadius (A B : ℝ) : ℝ :=
  -(2 * B) / (3 * A)

/-- Definitional unfolding of `ruptureRadius`. -/
theorem ruptureRadius_def (A B : ℝ) : ruptureRadius A B = -(2 * B) / (3 * A) :=
  rfl

/-- For $A \ne 0$, the critical points of $F(r) = A r^3 + B r^2 + D$ are $r = 0$ and
$r = r^* = -\frac{2B}{3A}$. -/
theorem depressedCubicDeriv_eq_zero_iff {A B : ℝ} (hA : A ≠ 0) (r : ℝ) :
    depressedCubicDeriv A B r = 0 ↔ r = 0 ∨ r = ruptureRadius A B := by
  unfold depressedCubicDeriv ruptureRadius
  have hfac : 3 * A * r ^ 2 + 2 * B * r = r * (3 * A * r + 2 * B) := by ring
  rw [hfac, mul_eq_zero]
  refine or_congr_right ?_
  have h3A : 3 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    rw [h]
    field_simp
    ring

/-- The radial derivative vanishes at $r^* = -\frac{2B}{3A}$ whenever $A \ne 0$. -/
@[simp]
theorem depressedCubicDeriv_ruptureRadius {A B : ℝ} (hA : A ≠ 0) :
    depressedCubicDeriv A B (ruptureRadius A B) = 0 :=
  (depressedCubicDeriv_eq_zero_iff hA _).mpr (Or.inr rfl)

/-- If $A \ne 0$ and $D \ne 0$, then any root of $F$ at $r^*$ forces $r^* \ne 0$. -/
theorem ruptureRadius_ne_zero_of_eval_eq_zero {A B D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0)
    (heval : depressedCubicEval A B D (ruptureRadius A B) = 0) :
    ruptureRadius A B ≠ 0 := by
  intro hr0
  have hB : B = 0 := by
    unfold ruptureRadius at hr0
    have h3A : 3 * A ≠ 0 := mul_ne_zero (by norm_num) hA
    have h2B : -(2 * B) = 0 := (div_eq_zero_iff.mp hr0).resolve_right h3A
    linarith
  rw [hr0, depressedCubicEval_zero] at heval
  exact hD heval

/-- Evaluation of the depressed cubic at the nontrivial critical point $r^* = -\frac{2B}{3A}$:
$$F(r^*) = D + \frac{4}{27}\frac{B^3}{A^2}.$$ -/
theorem depressedCubicEval_ruptureRadius {A B D : ℝ} (hA : A ≠ 0) :
    depressedCubicEval A B D (ruptureRadius A B) = D + 4 / 27 * (B ^ 3 / A ^ 2) := by
  unfold depressedCubicEval ruptureRadius
  field_simp
  ring

/-- The cubic discriminant of $A r^3 + B r^2 + D$ is $-D (4 B^3 + 27 A^2 D)$. -/
theorem depressedCubic_discr_eq (A B D : ℝ) :
    (depressedCubic A B D).discr = -D * (4 * B ^ 3 + 27 * A ^ 2 * D) := by
  simp only [depressedCubic, Cubic.discr]
  ring

/-! ### Double-Root Equivalences and Polynomial Factorization -/

/-- Five-way equivalence characterizing a nonzero double root of $A r^3 + B r^2 + D$ for
$A \ne 0$ and $D \ne 0$:
1. $\exists r \ne 0,\; F(r) = 0 \wedge F'(r) = 0$;
2. $F(r^*) = 0$ where $r^* = -2B / (3A)$;
3. $D + \frac{4}{27} \frac{B^3}{A^2} = 0$;
4. $\mathrm{discr}(A r^3 + B r^2 + D) = 0$;
5. $B = \left(-\frac{27}{4} D A^2\right)^{1/3}$. -/
theorem depressedCubic_doubleRoot_tfae {A B D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
    List.TFAE
      [ ∃ r ≠ 0, depressedCubicEval A B D r = 0 ∧ depressedCubicDeriv A B r = 0,
        depressedCubicEval A B D (ruptureRadius A B) = 0,
        D + 4 / 27 * (B ^ 3 / A ^ 2) = 0,
        (depressedCubic A B D).discr = 0,
        B = Real.signedCbrt (-(27 / 4) * D * A ^ 2) ] := by
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨r, hr0, heval, hderiv⟩
      rcases (depressedCubicDeriv_eq_zero_iff hA r).mp hderiv with rfl | rfl
      · exact (hr0 rfl).elim
      · exact heval
    · intro heval
      exact ⟨ruptureRadius A B, ruptureRadius_ne_zero_of_eval_eq_zero hA hD heval, heval,
        depressedCubicDeriv_ruptureRadius hA⟩
  tfae_have 2 ↔ 3 := by
    rw [depressedCubicEval_ruptureRadius hA]
  tfae_have 3 ↔ 4 := by
    rw [depressedCubic_discr_eq, mul_eq_zero, neg_eq_zero, or_iff_right hD]
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
    constructor
    · intro h
      have h' : (4 * B ^ 3 + 27 * A ^ 2 * D) / (27 * A ^ 2) = 0 := by
        convert h using 1
        field_simp
        ring
      exact (div_eq_zero_iff.mp h').resolve_right (mul_ne_zero (by norm_num) hA2)
    · intro h
      field_simp
      linear_combination h
  tfae_have 3 ↔ 5 := by
    have hcb : B = Real.signedCbrt (-(27 / 4) * D * A ^ 2) ↔ B ^ 3 = -(27 / 4) * D * A ^ 2 := by
      constructor
      · intro h
        rw [h, Real.signedCbrt_pow_three]
      · intro h
        rw [← h, Real.signedCbrt_cube]
    rw [hcb]
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
    constructor
    · intro h
      have h' : (4 * B ^ 3 + 27 * A ^ 2 * D) / (27 * A ^ 2) = 0 := by
        convert h using 1
        field_simp
        ring
      have h4 : 4 * B ^ 3 + 27 * A ^ 2 * D = 0 :=
        (div_eq_zero_iff.mp h').resolve_right (mul_ne_zero (by norm_num) hA2)
      linear_combination (1 / 4 : ℝ) * h4
    · intro h
      field_simp
      linear_combination 4 * h
  tfae_finish

/-- Equivalence between existence of a nonzero double root and the algebraic rupture relation
$D + \frac{4}{27}\frac{B^3}{A^2} = 0$. -/
theorem depressedCubic_doubleRoot_iff {A B D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
    (∃ r ≠ 0, depressedCubicEval A B D r = 0 ∧ depressedCubicDeriv A B r = 0) ↔
      D + 4 / 27 * (B ^ 3 / A ^ 2) = 0 :=
  (depressedCubic_doubleRoot_tfae hA hD).out 1 3

/-- Equivalence between existence of a nonzero double root and vanishing of $F(r^*)$. -/
theorem depressedCubic_doubleRoot_iff_eval_ruptureRadius {A B D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
    (∃ r ≠ 0, depressedCubicEval A B D r = 0 ∧ depressedCubicDeriv A B r = 0) ↔
      depressedCubicEval A B D (ruptureRadius A B) = 0 :=
  (depressedCubic_doubleRoot_tfae hA hD).out 1 2

/-- Equivalence between the algebraic rupture relation and vanishing of the cubic discriminant. -/
theorem depressedCubic_discr_eq_zero_iff {A B D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
    D + 4 / 27 * (B ^ 3 / A ^ 2) = 0 ↔ (depressedCubic A B D).discr = 0 :=
  (depressedCubic_doubleRoot_tfae hA hD).out 3 4

/-- Equivalence between the algebraic rupture relation and
$B = \left(-\frac{27}{4} D A^2\right)^{1/3}$. -/
theorem depressedCubic_B_eq_signedCbrt_iff {A B D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
    D + 4 / 27 * (B ^ 3 / A ^ 2) = 0 ↔ B = Real.signedCbrt (-(27 / 4) * D * A ^ 2) :=
  (depressedCubic_doubleRoot_tfae hA hD).out 3 5

/-- Equivalence between existence of a nonzero double root and vanishing of the cubic
discriminant. -/
theorem depressedCubic_doubleRoot_iff_discr_eq_zero {A B D : ℝ} (hA : A ≠ 0) (hD : D ≠ 0) :
    (∃ r ≠ 0, depressedCubicEval A B D r = 0 ∧ depressedCubicDeriv A B r = 0) ↔
      (depressedCubic A B D).discr = 0 :=
  (depressedCubic_doubleRoot_tfae hA hD).out 1 4

/-- Under the algebraic rupture condition $D + \frac{4}{27}\frac{B^3}{A^2} = 0$ with $A \ne 0$,
the depressed cubic factors explicitly with a double root at $r^* = -\frac{2B}{3A}$ and a simple
root at $\frac{B}{3A}$. -/
theorem depressedCubic_toPoly_eq_of_ruptureCond {A B D : ℝ} (hA : A ≠ 0)
    (hcond : D + 4 / 27 * (B ^ 3 / A ^ 2) = 0) :
    (depressedCubic A B D).toPoly =
      Polynomial.C A * (Polynomial.X - Polynomial.C (ruptureRadius A B)) ^ 2 *
        (Polynomial.X - Polynomial.C (B / (3 * A))) := by
  have hprod :
      Polynomial.C A * (Polynomial.X - Polynomial.C (ruptureRadius A B)) ^ 2 *
        (Polynomial.X - Polynomial.C (B / (3 * A))) =
      Polynomial.C A * (Polynomial.X - Polynomial.C (ruptureRadius A B)) *
        (Polynomial.X - Polynomial.C (ruptureRadius A B)) *
        (Polynomial.X - Polynomial.C (B / (3 * A))) := by
    rw [pow_two (Polynomial.X - Polynomial.C (ruptureRadius A B))]
    ring
  rw [hprod, Cubic.C_mul_prod_X_sub_C_eq (S := ℝ)]
  refine congrArg Cubic.toPoly ?_
  apply Cubic.ext <;> simp only [depressedCubic, ruptureRadius]
  · field_simp
    ring
  · field_simp
    ring
  · have hD : D = -(4 / 27 * (B ^ 3 / A ^ 2)) := by linear_combination hcond
    rw [hD]
    field_simp
    ring

/-- Under the algebraic rupture condition, the critical radius $r^* = -\frac{2B}{3A}$ has root
multiplicity at least `2` in `(depressedCubic A B D).toPoly`. -/
theorem two_le_rootMultiplicity_ruptureRadius {A B D : ℝ} (hA : A ≠ 0)
    (hcond : D + 4 / 27 * (B ^ 3 / A ^ 2) = 0) :
    2 ≤ (depressedCubic A B D).toPoly.rootMultiplicity (ruptureRadius A B) := by
  have hp0 : (depressedCubic A B D).toPoly ≠ 0 := Cubic.ne_zero_of_a_ne_zero hA
  rw [Polynomial.le_rootMultiplicity_iff hp0, depressedCubic_toPoly_eq_of_ruptureCond hA hcond]
  exact ⟨Polynomial.C A * (Polynomial.X - Polynomial.C (B / (3 * A))), by ring⟩

/-! ### Rupture Parameter $C$ and Sub-Separatrix Threshold -/

/-- Initial-condition rupture parameter
$$C = \frac{z_0^2 \left(3 y_0^{5/2} + 2 z_0\right)}{y_0^{9/2}}$$
from Eq. (23) of Subsection 2.1. -/
noncomputable def ruptureParamC (y₀ z₀ : ℝ) : ℝ :=
  z₀ ^ 2 * (3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₀) / y₀ ^ ((9 : ℝ) / 2)

/-- Definitional unfolding of `ruptureParamC`. -/
theorem ruptureParamC_def (y₀ z₀ : ℝ) :
    ruptureParamC y₀ z₀ = z₀ ^ 2 * (3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₀) / y₀ ^ ((9 : ℝ) / 2) :=
  rfl

/-- At $z_0 = 0$, the rupture parameter $C$ vanishes. -/
@[simp]
theorem ruptureParamC_zero_right (y₀ : ℝ) : ruptureParamC y₀ 0 = 0 := by
  simp [ruptureParamC]

/-- Positivity of `ruptureParamC y₀ z₀` whenever $y_0 > 0$, $z_0 \ne 0$, and
$z_0 > -\frac{3}{2} y_0^{5/2}$. -/
theorem ruptureParamC_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀) :
    0 < ruptureParamC y₀ z₀ := by
  unfold ruptureParamC
  have hz2 : 0 < z₀ ^ 2 := sq_pos_of_ne_zero hz₀
  have hlin : 0 < 3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₀ := by linarith
  have hden : 0 < y₀ ^ ((9 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  positivity

/-- Positivity of `ruptureParamC y₀ z₀` for $y_0 > 0$ and $z_0 > 0$. -/
theorem ruptureParamC_pos_of_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hz₀ : 0 < z₀) :
    0 < ruptureParamC y₀ z₀ := by
  apply ruptureParamC_pos hy₀ hz₀.ne'
  have hs : 0 < y₀ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  linarith

/-- Nonnegativity of `ruptureParamC y₀ z₀` whenever $y_0 > 0$ and
$z_0 \ge -\frac{3}{2} y_0^{5/2}$. -/
theorem ruptureParamC_nonneg {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) ≤ z₀) :
    0 ≤ ruptureParamC y₀ z₀ := by
  unfold ruptureParamC
  have hlin : 0 ≤ 3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₀ := by linarith
  have hden : 0 ≤ y₀ ^ ((9 : ℝ) / 2) := Real.rpow_nonneg hy₀.le _
  positivity

/-- Exact polynomial factorization of $C - y_0^3$ for $y_0 > 0$:
$$C - y_0^3 = \frac{\left(z_0 + y_0^{5/2}\right)^2 \left(2 z_0 - y_0^{5/2}\right)}
{y_0^{5/2} y_0^2},$$
corresponding to $2 u^3 + 3 u^2 - 1 = (u + 1)^2 (2 u - 1)$ with $u = z_0 / y_0^{5/2}$. -/
theorem ruptureParamC_sub_pow_three_eq {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) :
    ruptureParamC y₀ z₀ - y₀ ^ 3 =
      (z₀ + y₀ ^ ((5 : ℝ) / 2)) ^ 2 * (2 * z₀ - y₀ ^ ((5 : ℝ) / 2)) /
        (y₀ ^ ((5 : ℝ) / 2) * y₀ ^ 2) := by
  unfold ruptureParamC
  set s : ℝ := y₀ ^ ((5 : ℝ) / 2)
  have hs_sq : s ^ 2 = y₀ ^ 5 := by
    calc
      s ^ 2 = (y₀ ^ ((5 : ℝ) / 2)) ^ (2 : ℕ) := rfl
      _ = y₀ ^ (((5 : ℝ) / 2) * (2 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy₀.le]
      _ = y₀ ^ (5 : ℕ) := by norm_num
  have hy92 : y₀ ^ ((9 : ℝ) / 2) = s * y₀ ^ 2 := by
    calc
      y₀ ^ ((9 : ℝ) / 2) = y₀ ^ ((5 : ℝ) / 2 + (2 : ℕ)) := by norm_num
      _ = y₀ ^ ((5 : ℝ) / 2) * y₀ ^ (2 : ℕ) := by rw [Real.rpow_add hy₀, Real.rpow_natCast]
      _ = s * y₀ ^ 2 := rfl
  have hs_ne : s ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have hy2_ne : y₀ ^ 2 ≠ 0 := pow_ne_zero 2 hy₀.ne'
  rw [hy92]
  field_simp
  rw [← hs_sq]
  ring

/-- Non-strict sub-separatrix bound: for $y_0 > 0$,
$C \le y_0^3 \iff z_0 \le \frac{1}{2} y_0^{5/2}$. -/
theorem ruptureParamC_le_pow_three_iff {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) :
    ruptureParamC y₀ z₀ ≤ y₀ ^ 3 ↔ z₀ ≤ y₀ ^ ((5 : ℝ) / 2) / 2 := by
  rw [← sub_nonpos, ruptureParamC_sub_pow_three_eq hy₀]
  set s : ℝ := y₀ ^ ((5 : ℝ) / 2)
  have hs : 0 < s := Real.rpow_pos_of_pos hy₀ _
  have hden : 0 < s * y₀ ^ 2 := mul_pos hs (sq_pos_of_pos hy₀)
  rw [div_le_iff₀ hden, zero_mul]
  constructor
  · intro hnum
    rcases eq_or_lt_of_le (sq_nonneg (z₀ + s)) with hsq0 | hsq_pos
    · have hzs : z₀ + s = 0 := sq_eq_zero_iff.mp hsq0.symm
      linarith
    · have h2 : 2 * z₀ - s ≤ 0 := nonpos_of_mul_nonpos_right hnum hsq_pos
      linarith
  · intro hz
    have h2 : 2 * z₀ - s ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2

/-- Exact strict sub-separatrix characterization for $y_0 > 0$:
$C < y_0^3 \iff z_0 < \frac{1}{2} y_0^{5/2} \wedge z_0 \ne -y_0^{5/2}$
(at the saddle separatrix point $z_0 = -y_0^{5/2}$, $C = y_0^3$). -/
theorem ruptureParamC_lt_pow_three_iff_ne {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) :
    ruptureParamC y₀ z₀ < y₀ ^ 3 ↔
      z₀ < y₀ ^ ((5 : ℝ) / 2) / 2 ∧ z₀ ≠ -y₀ ^ ((5 : ℝ) / 2) := by
  rw [← sub_neg, ruptureParamC_sub_pow_three_eq hy₀]
  set s : ℝ := y₀ ^ ((5 : ℝ) / 2)
  have hs : 0 < s := Real.rpow_pos_of_pos hy₀ _
  have hden : 0 < s * y₀ ^ 2 := mul_pos hs (sq_pos_of_pos hy₀)
  rw [div_lt_iff₀ hden, zero_mul]
  constructor
  · intro hnum
    have hsq_ne : (z₀ + s) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hnum
      exact lt_irrefl 0 hnum
    have hsq_pos : 0 < (z₀ + s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) hsq_ne.symm
    have h2 : 2 * z₀ - s < 0 := neg_of_mul_neg_right hnum hsq_pos.le
    refine ⟨by linarith, ?_⟩
    intro heq
    apply hsq_ne
    rw [heq, neg_add_cancel, zero_pow (by norm_num)]
  · intro ⟨hz, hne⟩
    have hzs : z₀ + s ≠ 0 := by
      intro h0
      exact hne (eq_neg_of_add_eq_zero_left h0)
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hzs) (by linarith)

/-- Strict sub-separatrix bound away from the negative saddle point $z_0 = -y_0^{5/2}$:
$$C < y_0^3 \iff z_0 < \frac{1}{2} y_0^{5/2}.$$ -/
theorem ruptureParamC_lt_pow_three_iff {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hsep : z₀ ≠ -y₀ ^ ((5 : ℝ) / 2)) :
    ruptureParamC y₀ z₀ < y₀ ^ 3 ↔ z₀ < y₀ ^ ((5 : ℝ) / 2) / 2 := by
  rw [ruptureParamC_lt_pow_three_iff_ne hy₀]
  exact and_iff_left hsep

/-- Strict sub-separatrix bound inside the potential well $z_0 > -y_0^{5/2}$:
$$C < y_0^3 \iff z_0 < \frac{1}{2} y_0^{5/2}.$$ -/
theorem ruptureParamC_lt_pow_three_iff_of_well {y₀ z₀ : ℝ} (hy₀ : 0 < y₀)
    (hwell : -y₀ ^ ((5 : ℝ) / 2) < z₀) :
    ruptureParamC y₀ z₀ < y₀ ^ 3 ↔ z₀ < y₀ ^ ((5 : ℝ) / 2) / 2 :=
  ruptureParamC_lt_pow_three_iff hy₀ hwell.ne'

/-- Strict sub-separatrix bound for positive initial displacements $z_0 > 0$:
$$C < y_0^3 \iff z_0 < \frac{1}{2} y_0^{5/2}.$$ -/
theorem ruptureParamC_lt_pow_three_iff_of_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hz₀ : 0 < z₀) :
    ruptureParamC y₀ z₀ < y₀ ^ 3 ↔ z₀ < y₀ ^ ((5 : ℝ) / 2) / 2 := by
  apply ruptureParamC_lt_pow_three_iff_of_well hy₀
  have hs : 0 < y₀ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  linarith

/-- Algebraic reduction of $-\frac{27}{4} D A(\varphi)^2$ to $C \cos^6 \varphi$ for $y_0 > 0$,
connecting Eq. (21) to Eq. (22)–(23) in Subsection 2.1. -/
theorem neg_twentySeven_div_four_polar_coeff_eq {y₀ z₀ c : ℝ} (hy₀ : 0 < y₀) :
    -(27 / 4) * (-y₀ * z₀ ^ 2 - 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2))) *
        (2 / (3 * y₀ ^ ((3 : ℝ) / 2)) * c ^ 3) ^ 2 =
      ruptureParamC y₀ z₀ * c ^ 6 := by
  set y32 : ℝ := y₀ ^ ((3 : ℝ) / 2)
  have hy32_ne : y32 ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have hy52 : y₀ ^ ((5 : ℝ) / 2) = y₀ * y32 := by
    calc
      y₀ ^ ((5 : ℝ) / 2) = y₀ ^ ((1 : ℝ) + (3 : ℝ) / 2) := by norm_num
      _ = y₀ ^ (1 : ℝ) * y₀ ^ ((3 : ℝ) / 2) := Real.rpow_add hy₀ _ _
      _ = y₀ * y32 := by rw [Real.rpow_one]
  have hy92 : y₀ ^ ((9 : ℝ) / 2) = y32 ^ 3 := by
    calc
      y₀ ^ ((9 : ℝ) / 2) = y₀ ^ (((3 : ℝ) / 2) * (3 : ℕ)) := by norm_num
      _ = (y₀ ^ ((3 : ℝ) / 2)) ^ (3 : ℕ) := by rw [Real.rpow_mul hy₀.le, Real.rpow_natCast]
      _ = y32 ^ 3 := rfl
  unfold ruptureParamC
  rw [hy52, hy92]
  field_simp
  ring

end Papers.arxiv_2512_00121
