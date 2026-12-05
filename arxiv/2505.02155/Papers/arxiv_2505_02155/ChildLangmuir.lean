module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Child-Langmuir Sub- and Supersolutions for the Zero-Magnetic-Field Diode BVP

Formalizes Proposition "Child-Langmuir Law" from Section 3 ("Main Results") of Sidorov,
Sinitsyn, Leguizamon, and Wang (`arXiv:2505.02155`, `sidsin1251arxivNEW.tex`), analyzing the
zero-magnetic-potential ($a = 0$) Child-Langmuir boundary-value problem
$$\varphi'' = j_x \frac{1 + \varphi}{\sqrt{\varphi (2 + \varphi)}}, \qquad
  \varphi(0) = 0, \quad \varphi(1) = \varphi_L.$$

## Main declarations

- `Papers.arxiv_2505_02155.childLangmuirRHS`: nonlinear right-hand side
  $j_x (1 + y) / \sqrt{y (2 + y)}$ with unfolding lemma `childLangmuirRHS_def` and positivity
  `childLangmuirRHS_pos`.
- `Papers.arxiv_2505_02155.IsLowerChildLangmuirSol`,
  `Papers.arxiv_2505_02155.IsUpperChildLangmuirSol`: `C^1[0, 1] ∩ C^2(0, 1)` positive
  subsolution and supersolution predicates for the Child-Langmuir BVP, with `_def` and
  `@[simp, grind =] *_iff` lemmas.
- `Papers.arxiv_2505_02155.childLangmuirLower`,
  `Papers.arxiv_2505_02155.childLangmuirUpper`: explicit lower solution
  $u_0(x) = \delta^2 x^{4/3}$ and upper solution $u^0(x) = \alpha + \beta x$, together with
  their endpoint evaluations and exact first and second derivatives.
- `Papers.arxiv_2505_02155.isLowerChildLangmuirSol_childLangmuirLower`,
  `Papers.arxiv_2505_02155.isUpperChildLangmuirSol_childLangmuirUpper`,
  `Papers.arxiv_2505_02155.childLangmuirLower_le_childLangmuirUpper`,
  `Papers.arxiv_2505_02155.childLangmuir_lower_upper_sol`,
  `Papers.arxiv_2505_02155.childLangmuir_lower_upper_ordered`: faithful formalization of the
  Child-Langmuir lower/upper solution proposition and its ordered pair corollary.
- `Papers.arxiv_2505_02155.exists_childLangmuir_witness`: concrete non-vacuity witness showing
  joint satisfiability of all hypotheses and conclusions under standard Lean axioms.

## Source correspondence

- `sidsin1251arxivNEW.tex` (Section 3, lines 206-212, Proposition 3.2
  "Child-Langmuir Law"): formalized by `childLangmuir_lower_upper_sol` and
  `childLangmuir_lower_upper_ordered`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02155

open Set

/-- Nonlinear right-hand side of the zero-magnetic-field ($a = 0$) Child-Langmuir boundary-value
problem $\varphi'' = j_x (1 + \varphi) / \sqrt{\varphi (2 + \varphi)}$. -/
noncomputable def childLangmuirRHS (j_x y : ℝ) : ℝ :=
  j_x * (1 + y) / Real.sqrt (y * (2 + y))

lemma childLangmuirRHS_def (j_x y : ℝ) :
    childLangmuirRHS j_x y = j_x * (1 + y) / Real.sqrt (y * (2 + y)) := rfl

/-- Nonnegativity of `childLangmuirRHS j_x y` for `j_x ≥ 0` and `y ≥ 0`. -/
lemma childLangmuirRHS_nonneg {j_x y : ℝ} (hj : 0 ≤ j_x) (hy : 0 ≤ y) :
    0 ≤ childLangmuirRHS j_x y := by
  rw [childLangmuirRHS_def]
  exact div_nonneg (mul_nonneg hj (by linarith)) (Real.sqrt_nonneg _)

/-- Strict positivity of `childLangmuirRHS j_x y` for `j_x > 0` and `y > 0`. -/
lemma childLangmuirRHS_pos {j_x y : ℝ} (hj : 0 < j_x) (hy : 0 < y) :
    0 < childLangmuirRHS j_x y := by
  rw [childLangmuirRHS_def]
  exact div_pos (mul_pos hj (by linarith)) (Real.sqrt_pos.mpr (mul_pos hy (by linarith)))

/-- Subsolution (lower positive solution) predicate on $[0, 1]$ for the Child-Langmuir BVP
$\varphi'' = j_x (1 + \varphi) / \sqrt{\varphi (2 + \varphi)}$, $\varphi(0) = 0$,
$\varphi(1) = \varphi_L$. -/
def IsLowerChildLangmuirSol (j_x φ_L : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Icc 0 1) ∧
    ContDiffOn ℝ 2 u (Ioo 0 1) ∧
    (∀ x ∈ Ioo 0 1, 0 < u x) ∧
    u 0 ≤ 0 ∧
    u 1 ≤ φ_L ∧
    ∀ x ∈ Ioo 0 1, childLangmuirRHS j_x (u x) ≤ deriv (deriv u) x

lemma isLowerChildLangmuirSol_def (j_x φ_L : ℝ) (u : ℝ → ℝ) :
    IsLowerChildLangmuirSol j_x φ_L u =
      (ContDiffOn ℝ 1 u (Icc 0 1) ∧
        ContDiffOn ℝ 2 u (Ioo 0 1) ∧
        (∀ x ∈ Ioo 0 1, 0 < u x) ∧
        u 0 ≤ 0 ∧
        u 1 ≤ φ_L ∧
        ∀ x ∈ Ioo 0 1, childLangmuirRHS j_x (u x) ≤ deriv (deriv u) x) := rfl

@[simp, grind =]
lemma isLowerChildLangmuirSol_iff (j_x φ_L : ℝ) (u : ℝ → ℝ) :
    IsLowerChildLangmuirSol j_x φ_L u ↔
      ContDiffOn ℝ 1 u (Icc 0 1) ∧
        ContDiffOn ℝ 2 u (Ioo 0 1) ∧
        (∀ x ∈ Ioo 0 1, 0 < u x) ∧
        u 0 ≤ 0 ∧
        u 1 ≤ φ_L ∧
        ∀ x ∈ Ioo 0 1, childLangmuirRHS j_x (u x) ≤ deriv (deriv u) x :=
  Iff.rfl

/-- Supersolution (upper positive solution) predicate on $[0, 1]$ for the Child-Langmuir BVP
$\varphi'' = j_x (1 + \varphi) / \sqrt{\varphi (2 + \varphi)}$, $\varphi(0) = 0$,
$\varphi(1) = \varphi_L$. -/
def IsUpperChildLangmuirSol (j_x φ_L : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Icc 0 1) ∧
    ContDiffOn ℝ 2 u (Ioo 0 1) ∧
    (∀ x ∈ Ioo 0 1, 0 < u x) ∧
    0 ≤ u 0 ∧
    φ_L ≤ u 1 ∧
    ∀ x ∈ Ioo 0 1, deriv (deriv u) x ≤ childLangmuirRHS j_x (u x)

lemma isUpperChildLangmuirSol_def (j_x φ_L : ℝ) (u : ℝ → ℝ) :
    IsUpperChildLangmuirSol j_x φ_L u =
      (ContDiffOn ℝ 1 u (Icc 0 1) ∧
        ContDiffOn ℝ 2 u (Ioo 0 1) ∧
        (∀ x ∈ Ioo 0 1, 0 < u x) ∧
        0 ≤ u 0 ∧
        φ_L ≤ u 1 ∧
        ∀ x ∈ Ioo 0 1, deriv (deriv u) x ≤ childLangmuirRHS j_x (u x)) := rfl

@[simp, grind =]
lemma isUpperChildLangmuirSol_iff (j_x φ_L : ℝ) (u : ℝ → ℝ) :
    IsUpperChildLangmuirSol j_x φ_L u ↔
      ContDiffOn ℝ 1 u (Icc 0 1) ∧
        ContDiffOn ℝ 2 u (Ioo 0 1) ∧
        (∀ x ∈ Ioo 0 1, 0 < u x) ∧
        0 ≤ u 0 ∧
        φ_L ≤ u 1 ∧
        ∀ x ∈ Ioo 0 1, deriv (deriv u) x ≤ childLangmuirRHS j_x (u x) :=
  Iff.rfl

/-- Explicit Child-Langmuir lower solution candidate $u_0(x) = \delta^2 x^{4/3}$. -/
noncomputable def childLangmuirLower (δ x : ℝ) : ℝ :=
  δ ^ 2 * x ^ (4 / 3 : ℝ)

lemma childLangmuirLower_def (δ x : ℝ) :
    childLangmuirLower δ x = δ ^ 2 * x ^ (4 / 3 : ℝ) := rfl

@[simp]
lemma childLangmuirLower_zero (δ : ℝ) : childLangmuirLower δ 0 = 0 := by
  simp [childLangmuirLower_def]

@[simp]
lemma childLangmuirLower_one (δ : ℝ) : childLangmuirLower δ 1 = δ ^ 2 := by
  simp [childLangmuirLower_def]

/-- Strict positivity of $u_0(x) = \delta^2 x^{4/3}$ for $\delta > 0$ and $x > 0$. -/
lemma childLangmuirLower_pos {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    0 < childLangmuirLower δ x :=
  mul_pos (sq_pos_of_pos hδ) (Real.rpow_pos_of_pos hx _)

/-- Global $C^1$ regularity of $u_0(x) = \delta^2 x^{4/3}$ on $\mathbb{R}$. -/
lemma contDiff_one_childLangmuirLower (δ : ℝ) :
    ContDiff ℝ 1 (childLangmuirLower δ) := by
  unfold childLangmuirLower
  exact contDiff_const.mul (Real.contDiff_rpow_const_of_le (by norm_num))

/-- Interior $C^2$ regularity of $u_0(x) = \delta^2 x^{4/3}$ on $(0, 1)$. -/
lemma contDiffOn_two_childLangmuirLower (δ : ℝ) :
    ContDiffOn ℝ 2 (childLangmuirLower δ) (Ioo 0 1) := by
  unfold childLangmuirLower
  exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.1.ne')

/-- Exact first derivative $u_0'(x) = \frac{4}{3}\delta^2 x^{1/3}$. -/
lemma deriv_childLangmuirLower (δ x : ℝ) :
    deriv (childLangmuirLower δ) x = δ ^ 2 * ((4 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ (4 / 3 : ℝ)) ((4 / 3 : ℝ) * x ^ ((4 / 3 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  change deriv (fun y : ℝ ↦ δ ^ 2 * y ^ (4 / 3 : ℝ)) x = _
  rw [deriv_const_mul _ hd.differentiableAt, hd.deriv]
  norm_num

/-- Exact second derivative $u_0''(x) = \frac{4}{9}\delta^2 x^{-2/3}$ for $x \neq 0$. -/
lemma deriv_deriv_childLangmuirLower (δ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (childLangmuirLower δ)) x = δ ^ 2 * (4 / 9 : ℝ) * x ^ (-2 / 3 : ℝ) := by
  have hfun : deriv (childLangmuirLower δ) = fun y : ℝ ↦ δ ^ 2 * ((4 / 3 : ℝ) * y ^ (1 / 3 : ℝ)) :=
    funext (deriv_childLangmuirLower δ)
  rw [hfun]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 3 : ℝ)) ((1 / 3 : ℝ) * x ^ ((1 / 3 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx)
  have hdiff2 : DifferentiableAt ℝ (fun y : ℝ ↦ (4 / 3 : ℝ) * y ^ (1 / 3 : ℝ)) x :=
    hd1.differentiableAt.const_mul (4 / 3 : ℝ)
  rw [deriv_const_mul _ hdiff2, deriv_const_mul _ hd1.differentiableAt, hd1.deriv]
  have hexp : (1 / 3 : ℝ) - 1 = (-2 / 3 : ℝ) := by norm_num
  rw [hexp]
  ring

/-- Explicit Child-Langmuir upper solution candidate $u^0(x) = \alpha + \beta x$. -/
def childLangmuirUpper (α β x : ℝ) : ℝ :=
  α + β * x

lemma childLangmuirUpper_def (α β x : ℝ) :
    childLangmuirUpper α β x = α + β * x := rfl

@[simp]
lemma childLangmuirUpper_zero (α β : ℝ) : childLangmuirUpper α β 0 = α := by
  simp [childLangmuirUpper_def]

@[simp]
lemma childLangmuirUpper_one (α β : ℝ) : childLangmuirUpper α β 1 = α + β := by
  simp [childLangmuirUpper_def]

/-- Global $C^n$ regularity of the affine upper candidate $u^0(x) = \alpha + \beta x$. -/
lemma contDiff_childLangmuirUpper (α β : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (childLangmuirUpper α β) := by
  unfold childLangmuirUpper
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- Constant first derivative $(u^0)'(x) = \beta$ for $u^0(x) = \alpha + \beta x$. -/
lemma deriv_childLangmuirUpper (α β x : ℝ) :
    deriv (childLangmuirUpper α β) x = β := by
  change deriv (fun y : ℝ ↦ α + β * y) x = β
  rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

@[simp]
lemma deriv_deriv_childLangmuirUpper (α β x : ℝ) :
    deriv (deriv (childLangmuirUpper α β)) x = 0 := by
  have hfun : deriv (childLangmuirUpper α β) = fun _ ↦ β :=
    funext (deriv_childLangmuirUpper α β)
  rw [hfun, deriv_const']

private lemma one_add_div_sqrt_two_add_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + s) / Real.sqrt (2 + s) ≤ (1 + t) / Real.sqrt (2 + t) := by
  have hs2 : 0 < 2 + s := by linarith
  have ht2 : 0 < 2 + t := by linarith
  have hsq_num : (1 + s) ^ 2 * (2 + t) ≤ (1 + t) ^ 2 * (2 + s) := by
    have hdiff : (1 + t) ^ 2 * (2 + s) - (1 + s) ^ 2 * (2 + t) =
        (t - s) * (3 + 2 * (t + s) + s * t) := by ring
    have hnonneg : 0 ≤ (t - s) * (3 + 2 * (t + s) + s * t) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hsq_div : ((1 + s) / Real.sqrt (2 + s)) ^ 2 ≤ ((1 + t) / Real.sqrt (2 + t)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hs2.le, Real.sq_sqrt ht2.le]
    exact (div_le_div_iff₀ hs2 ht2).mpr hsq_num
  have hle : 0 ≤ (1 + t) / Real.sqrt (2 + t) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg ((1 + t) / Real.sqrt (2 + t) - (1 + s) / Real.sqrt (2 + s)),
    div_nonneg (by linarith : 0 ≤ 1 + s) (Real.sqrt_nonneg (2 + s))]

private lemma delta_pos_of_childLangmuir_bound {c j_x j_x_max δ : ℝ}
    (hc : 0 < c) (hcj : c ≤ j_x) (hjmax : j_x ≤ j_x_max)
    (hδ : 9 * j_x_max * (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) ≤ 4 * δ ^ 3) :
    0 < δ := by
  have hjmax_pos : 0 < j_x_max := lt_of_lt_of_le hc (hcj.trans hjmax)
  have hnum_pos : 0 < 9 * j_x_max * (1 + δ ^ 2) := by positivity
  have hden_pos : 0 < Real.sqrt (2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpow : 0 < δ ^ 3 := by linarith [div_pos hnum_pos hden_pos]
  by_contra hle
  push Not at hle
  have hcube : δ ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
  linarith

/-- Under the Child-Langmuir parameter conditions $0 < c \le j_x \le j_x^{\max}$,
$4 \delta^3 \ge 9 j_x^{\max} (1 + \delta^2) / \sqrt{2 + \delta^2}$, and $\delta^2 \le \varphi_L$,
$u_0(x) = \delta^2 x^{4/3}$ is a lower positive solution on $[0, 1]$. -/
theorem isLowerChildLangmuirSol_childLangmuirLower {c j_x j_x_max δ φ_L : ℝ}
    (hc : 0 < c) (hcj : c ≤ j_x) (hjmax : j_x ≤ j_x_max)
    (hδ : 9 * j_x_max * (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) ≤ 4 * δ ^ 3)
    (hφ : δ ^ 2 ≤ φ_L) :
    IsLowerChildLangmuirSol j_x φ_L (childLangmuirLower δ) := by
  have hδpos : 0 < δ := delta_pos_of_childLangmuir_bound hc hcj hjmax hδ
  refine ⟨(contDiff_one_childLangmuirLower δ).contDiffOn,
    contDiffOn_two_childLangmuirLower δ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact childLangmuirLower_pos hδpos hx.1
  · simp
  · simpa using hφ
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hpow_le_one : x ^ (4 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one hx0.le hx1.le (by norm_num)
    have hu_nonneg : 0 ≤ childLangmuirLower δ x :=
      (childLangmuirLower_pos hδpos hx0).le
    have hu_le : childLangmuirLower δ x ≤ δ ^ 2 := by
      rw [childLangmuirLower_def]
      calc
        δ ^ 2 * x ^ (4 / 3 : ℝ) ≤ δ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hpow_le_one (sq_nonneg δ)
        _ = δ ^ 2 := mul_one _
    have hmono : (1 + childLangmuirLower δ x) / Real.sqrt (2 + childLangmuirLower δ x) ≤
        (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) :=
      one_add_div_sqrt_two_add_mono hu_nonneg hu_le
    have hratio_nonneg :
        0 ≤ (1 + childLangmuirLower δ x) / Real.sqrt (2 + childLangmuirLower δ x) :=
      div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hbound : 9 * j_x *
        ((1 + childLangmuirLower δ x) / Real.sqrt (2 + childLangmuirLower δ x)) ≤
        4 * δ ^ 3 := by
      calc
        9 * j_x * ((1 + childLangmuirLower δ x) / Real.sqrt (2 + childLangmuirLower δ x))
            ≤ 9 * j_x_max *
              ((1 + childLangmuirLower δ x) / Real.sqrt (2 + childLangmuirLower δ x)) := by
              nlinarith
        _ ≤ 9 * j_x_max * ((1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2)) := by
              nlinarith
        _ = 9 * j_x_max * (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) := by ring
        _ ≤ 4 * δ ^ 3 := hδ
    have hx23_pos : 0 < x ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hx23_sq : (x ^ (2 / 3 : ℝ)) ^ 2 = x ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hx0.le]
      norm_num
    have hsqrt_u : Real.sqrt (childLangmuirLower δ x * (2 + childLangmuirLower δ x)) =
        δ * x ^ (2 / 3 : ℝ) * Real.sqrt (2 + childLangmuirLower δ x) := by
      have hu_eq : childLangmuirLower δ x = (δ * x ^ (2 / 3 : ℝ)) ^ 2 := by
        rw [childLangmuirLower_def, mul_pow, hx23_sq]
      nth_rw 1 [hu_eq]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hδpos.le hx23_pos.le)]
    have hscale_pos : 0 < 9 * (δ * x ^ (2 / 3 : ℝ)) := by positivity
    have hrhs_eq : childLangmuirRHS j_x (childLangmuirLower δ x) =
        (9 * j_x * ((1 + childLangmuirLower δ x) / Real.sqrt (2 + childLangmuirLower δ x))) /
          (9 * (δ * x ^ (2 / 3 : ℝ))) := by
      rw [childLangmuirRHS_def, hsqrt_u]
      field_simp [hδpos.ne', hx23_pos.ne']
    have hx_inv : (x ^ (2 / 3 : ℝ))⁻¹ = x ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_neg hx0.le]
      norm_num
    have hlhs_eq : (4 * δ ^ 3) / (9 * (δ * x ^ (2 / 3 : ℝ))) =
        deriv (deriv (childLangmuirLower δ)) x := by
      rw [deriv_deriv_childLangmuirLower δ hx0.ne']
      calc
        4 * δ ^ 3 / (9 * (δ * x ^ (2 / 3 : ℝ)))
            = δ ^ 2 * (4 / 9 : ℝ) * (x ^ (2 / 3 : ℝ))⁻¹ := by
              field_simp [hδpos.ne', hx23_pos.ne']
        _ = δ ^ 2 * (4 / 9 : ℝ) * x ^ (-2 / 3 : ℝ) := by rw [hx_inv]
    rw [hrhs_eq, ← hlhs_eq]
    exact div_le_div_of_nonneg_right hbound hscale_pos.le

/-- Under $j_x \ge 0$, $\varphi_L > 0$, $\alpha \ge 0$, and $\alpha + \beta \ge \varphi_L$,
the affine function $u^0(x) = \alpha + \beta x$ is an upper positive solution on $[0, 1]$. -/
theorem isUpperChildLangmuirSol_childLangmuirUpper {j_x φ_L α β : ℝ}
    (hj : 0 ≤ j_x) (hφ : 0 < φ_L) (hα : 0 ≤ α) (hαβ : φ_L ≤ α + β) :
    IsUpperChildLangmuirSol j_x φ_L (childLangmuirUpper α β) := by
  refine ⟨(contDiff_childLangmuirUpper α β 1).contDiffOn,
    (contDiff_childLangmuirUpper α β 2).contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hcomb : childLangmuirUpper α β x = (1 - x) * α + x * (α + β) := by
      rw [childLangmuirUpper_def]
      ring
    rw [hcomb]
    have h1 : 0 ≤ (1 - x) * α := mul_nonneg (by linarith [hx.2]) hα
    have h2 : 0 < x * (α + β) := mul_pos hx.1 (lt_of_lt_of_le hφ hαβ)
    linarith
  · simpa using hα
  · simpa using hαβ
  · intro x hx
    rw [deriv_deriv_childLangmuirUpper]
    have hcomb : childLangmuirUpper α β x = (1 - x) * α + x * (α + β) := by
      rw [childLangmuirUpper_def]
      ring
    have hu_nonneg : 0 ≤ childLangmuirUpper α β x := by
      rw [hcomb]
      exact add_nonneg (mul_nonneg (by linarith [hx.2]) hα)
        (mul_nonneg hx.1.le (le_trans hφ.le hαβ))
    exact childLangmuirRHS_nonneg hj hu_nonneg

/-- Pointwise ordering $u_0(x) \le u^0(x)$ on $[0, 1]$ whenever $\delta^2 \le \alpha$ and
$0 \le \beta$. -/
theorem childLangmuirLower_le_childLangmuirUpper {δ α β x : ℝ}
    (hδα : δ ^ 2 ≤ α) (hβ : 0 ≤ β) (hx : x ∈ Icc 0 1) :
    childLangmuirLower δ x ≤ childLangmuirUpper α β x := by
  rw [childLangmuirLower_def, childLangmuirUpper_def]
  have hpow : x ^ (4 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hx.1 hx.2 (by norm_num)
  have h1 : δ ^ 2 * x ^ (4 / 3 : ℝ) ≤ δ ^ 2 := by
    calc
      δ ^ 2 * x ^ (4 / 3 : ℝ) ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow (sq_nonneg δ)
      _ = δ ^ 2 := mul_one _
  have h2 : α ≤ α + β * x := le_add_of_nonneg_right (mul_nonneg hβ hx.1)
  linarith

/-- **Child-Langmuir Law** for the zero-magnetic-field ($a = 0$) diode BVP:
for $0 < c \le j_x \le j_x^{\max}$, if
$4 \delta^3 \ge 9 j_x^{\max} (1 + \delta^2) / \sqrt{2 + \delta^2}$ and $\varphi_L \ge \delta^2$,
then $u_0(x) = \delta^2 x^{4/3}$ is a lower positive solution and $u^0(x) = \alpha + \beta x$
(for any $\alpha \ge 0$ with $\alpha + \beta \ge \varphi_L$) is an upper positive solution on
$[0, 1]$. -/
theorem childLangmuir_lower_upper_sol {c j_x j_x_max δ φ_L α β : ℝ}
    (hc : 0 < c) (hcj : c ≤ j_x) (hjmax : j_x ≤ j_x_max)
    (hδ : 9 * j_x_max * (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) ≤ 4 * δ ^ 3)
    (hφ : δ ^ 2 ≤ φ_L) (hα : 0 ≤ α) (hαβ : φ_L ≤ α + β) :
    IsLowerChildLangmuirSol j_x φ_L (childLangmuirLower δ) ∧
      IsUpperChildLangmuirSol j_x φ_L (childLangmuirUpper α β) := by
  have hδpos : 0 < δ := delta_pos_of_childLangmuir_bound hc hcj hjmax hδ
  have hjnonneg : 0 ≤ j_x := (lt_of_lt_of_le hc hcj).le
  have hφpos : 0 < φ_L := lt_of_lt_of_le (sq_pos_of_pos hδpos) hφ
  exact ⟨isLowerChildLangmuirSol_childLangmuirLower hc hcj hjmax hδ hφ,
    isUpperChildLangmuirSol_childLangmuirUpper hjnonneg hφpos hα hαβ⟩

/-- Ordered sub- and supersolution pair version of the Child-Langmuir law: when
$\delta^2 \le \alpha$, $0 \le \beta$, and $\varphi_L \le \alpha + \beta$ (in particular for
$\alpha = \varphi_L$ and $\beta \ge 0$), $u_0(x) \le u^0(x)$ holds on all of $[0, 1]$. -/
theorem childLangmuir_lower_upper_ordered {c j_x j_x_max δ φ_L α β : ℝ}
    (hc : 0 < c) (hcj : c ≤ j_x) (hjmax : j_x ≤ j_x_max)
    (hδ : 9 * j_x_max * (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) ≤ 4 * δ ^ 3)
    (hφ : δ ^ 2 ≤ φ_L) (hδα : δ ^ 2 ≤ α) (hβ : 0 ≤ β) (hαβ : φ_L ≤ α + β) :
    IsLowerChildLangmuirSol j_x φ_L (childLangmuirLower δ) ∧
      IsUpperChildLangmuirSol j_x φ_L (childLangmuirUpper α β) ∧
      ∀ x ∈ Icc 0 1, childLangmuirLower δ x ≤ childLangmuirUpper α β x := by
  have hα : 0 ≤ α := le_trans (sq_nonneg δ) hδα
  have hsol := childLangmuir_lower_upper_sol hc hcj hjmax hδ hφ hα hαβ
  exact ⟨hsol.1, hsol.2, fun x hx ↦ childLangmuirLower_le_childLangmuirUpper hδα hβ hx⟩

/-- Special case $\alpha = \varphi_L$, $\beta \ge 0$ of `childLangmuir_lower_upper_ordered`:
$u_0(x) = \delta^2 x^{4/3}$ and $u^0(x) = \varphi_L + \beta x$ form an ordered lower/upper
solution pair on $[0, 1]$. -/
theorem childLangmuir_lower_upper_of_alpha_eq {c j_x j_x_max δ φ_L β : ℝ}
    (hc : 0 < c) (hcj : c ≤ j_x) (hjmax : j_x ≤ j_x_max)
    (hδ : 9 * j_x_max * (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) ≤ 4 * δ ^ 3)
    (hφ : δ ^ 2 ≤ φ_L) (hβ : 0 ≤ β) :
    IsLowerChildLangmuirSol j_x φ_L (childLangmuirLower δ) ∧
      IsUpperChildLangmuirSol j_x φ_L (childLangmuirUpper φ_L β) ∧
      ∀ x ∈ Icc 0 1, childLangmuirLower δ x ≤ childLangmuirUpper φ_L β x :=
  childLangmuir_lower_upper_ordered hc hcj hjmax hδ hφ hφ hβ (le_add_of_nonneg_right hβ)

/-- Concrete non-vacuity witness showing that all hypotheses and conclusions of the
Child-Langmuir law (`childLangmuir_lower_upper_sol` and
`childLangmuir_lower_upper_ordered`) are jointly inhabited on explicit positive parameters
($c = j_x = j_x^{\max} = 1$, $\delta = 3$, $\varphi_L = 9$, $\alpha = 9$, $\beta = 1$). -/
theorem exists_childLangmuir_witness :
    ∃ c j_x j_x_max δ φ_L α β : ℝ,
      0 < c ∧ c ≤ j_x ∧ j_x ≤ j_x_max ∧ 0 < δ ∧
      9 * j_x_max * (1 + δ ^ 2) / Real.sqrt (2 + δ ^ 2) ≤ 4 * δ ^ 3 ∧
      δ ^ 2 ≤ φ_L ∧ 0 ≤ α ∧ 0 ≤ β ∧ φ_L ≤ α + β ∧
      IsLowerChildLangmuirSol j_x φ_L (childLangmuirLower δ) ∧
      IsUpperChildLangmuirSol j_x φ_L (childLangmuirUpper α β) ∧
      ∀ x ∈ Icc 0 1, childLangmuirLower δ x ≤ childLangmuirUpper α β x := by
  have hsqrt : (3 : ℝ) < Real.sqrt (2 + (3 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hδ : 9 * (1 : ℝ) * (1 + (3 : ℝ) ^ 2) / Real.sqrt (2 + (3 : ℝ) ^ 2) ≤
      4 * (3 : ℝ) ^ 3 := by
    have hdiv : 9 * (1 : ℝ) * (1 + (3 : ℝ) ^ 2) / Real.sqrt (2 + (3 : ℝ) ^ 2) ≤ 90 / 3 := by
      have hnum : 9 * (1 : ℝ) * (1 + (3 : ℝ) ^ 2) = 90 := by norm_num
      rw [hnum]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt.le
    linarith
  have hord := childLangmuir_lower_upper_ordered (c := 1) (j_x := 1) (j_x_max := 1) (δ := 3)
    (φ_L := 9) (α := 9) (β := 1) (by norm_num) (by norm_num) (by norm_num) hδ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨1, 1, 1, 3, 9, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num, hδ,
    by norm_num, by norm_num, by norm_num, by norm_num, hord.1, hord.2.1, hord.2.2⟩

end Papers.arxiv_2505_02155
