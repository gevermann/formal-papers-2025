module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2507_00747.SlowManifoldTangency
public import Papers.arxiv_2507_00747.ManifoldConditioning

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# 2D Pedagogical Slow–Fast System, Taylor Expansion, and Manifold-Informed Library

Formalization of the 2D pedagogical slow–fast system (`\label{eq:toy_system}`,
`\label{eq:toy_system DAE}`), Appendix A.1 (`\label{app1}`) fourth-order Taylor uniqueness,
and the exact 8-term manifold-informed library (Sections 3.2, 3.4, 3.5, 4.1, 5.1) of Delgado-Cano,
Kracht, Fasel, and Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`).

## Main declarations

- `toySlowField`, `toyFastField`, `toySlowPoly`, `toyFastPoly`, `eval_toySlowPoly`,
  `eval_toyFastPoly`, `totalDegree_toySlowPoly`, `totalDegree_toyFastPoly`.
- `toyTaylorCoeff_unique`, `toyTaylorPoly_eq_zero_iff`, `toyManifold_iteratedDeriv_unique_nhds`,
  `toyManifold_iteratedDeriv_unique_Ioo`.
- `toyManifoldFun`, `hasFDerivAt_toyManifoldFun`, `contDiff_toyManifoldFun`, `toyManifoldPoly`,
  `toyManifoldQuadraticPoly`, `slowManifoldTangencyDefect_toyManifoldFun`,
  `abs_slowManifoldTangencyDefect_toyManifoldFun_le`, `toyReducedODEPoly`,
  `substSlowFast_toySlowPoly`, `substSlowFast_toySlowPoly_eq`, `eval_toyReducedODEPoly`.
- `manifoldInformedLibrary_toyManifoldPoly_eq`,
  `manifoldInformedLibraryNoBias_toyManifoldPoly_eq`,
  `card_manifoldInformedLibrary_toyManifoldPoly`,
  `card_manifoldInformedLibraryNoBias_toyManifoldPoly`,
  `seven_notMem_manifoldInformedLibrary_toyManifoldPoly`,
  `card_manifoldInformedLibrary_toyManifoldPoly_bounds`,
  `toyReducedODEPoly_mem_manifoldInformedLibrary`, `toyReducedODEPoly_exact_representation`,
  `toyReducedODEPoly_exact_representation_noBias`.

## Source correspondence

Source: `manuscript_arxiv.tex` (`arXiv:2507.00747v1`, 2025-07-01):
Sections 3.2, 3.4–3.5, 4.1, 5.1, and Appendix `\label{app1}`.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open Dynamics Filter Topology
open scoped ContDiff Matrix

/-! ### 1. 2D Slow–Fast System (`\label{eq:toy_system}`) -/

section ToySystem

/-- Slow vector field $f(x, y) = x - x y$ of the 2D pedagogical slow–fast system. -/
def toySlowField (x y : Fin 1 → ℝ) (_ : Fin 1) : ℝ := x 0 - x 0 * y 0

/-- Definitional formula for `toySlowField`. -/
theorem toySlowField_def : toySlowField = fun x y _ ↦ x 0 - x 0 * y 0 := rfl

/-- Pointwise evaluation of `toySlowField`. -/
@[simp, grind =] theorem toySlowField_apply (x y : Fin 1 → ℝ) (i : Fin 1) :
    toySlowField x y i = x 0 - x 0 * y 0 := rfl

/-- Fast vector field $g(x, y) = -y + x^2$ of the 2D pedagogical slow–fast system. -/
def toyFastField (x y : Fin 1 → ℝ) (_ : Fin 1) : ℝ := -y 0 + (x 0) ^ 2

/-- Definitional formula for `toyFastField`. -/
theorem toyFastField_def : toyFastField = fun x y _ ↦ -y 0 + (x 0) ^ 2 := rfl

/-- Pointwise evaluation of `toyFastField`. -/
@[simp, grind =] theorem toyFastField_apply (x y : Fin 1 → ℝ) (i : Fin 1) :
    toyFastField x y i = -y 0 + (x 0) ^ 2 := rfl

/-- Polynomial representation $x_0 - x_0 y_0$ of `toySlowField`. -/
noncomputable def toySlowPoly : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
  MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0)

/-- Definitional formula for `toySlowPoly`. -/
theorem toySlowPoly_def : toySlowPoly =
    MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) := rfl

/-- Evaluation bridge between `toySlowPoly` and `toySlowField`. -/
@[simp, grind =] theorem eval_toySlowPoly (x y : Fin 1 → ℝ) :
    MvPolynomial.eval (Sum.elim x y) toySlowPoly = toySlowField x y 0 := by simp [toySlowPoly_def]

/-- Vector-valued evaluation bridge between `toySlowField` and `toySlowPoly`. -/
theorem toySlowField_eq_eval (x y : Fin 1 → ℝ) :
    toySlowField x y = fun _ ↦ MvPolynomial.eval (Sum.elim x y) toySlowPoly := by ext i; simp

/-- Polynomial representation $-y_0 + x_0^2$ of `toyFastField`. -/
noncomputable def toyFastPoly : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
  -MvPolynomial.X (Sum.inr 0) + MvPolynomial.X (Sum.inl 0) ^ 2

/-- Definitional formula for `toyFastPoly`. -/
theorem toyFastPoly_def : toyFastPoly =
    -MvPolynomial.X (Sum.inr 0) + MvPolynomial.X (Sum.inl 0) ^ 2 := rfl

/-- Evaluation bridge between `toyFastPoly` and `toyFastField`. -/
@[simp, grind =] theorem eval_toyFastPoly (x y : Fin 1 → ℝ) :
    MvPolynomial.eval (Sum.elim x y) toyFastPoly = toyFastField x y 0 := by simp [toyFastPoly_def]

/-- Vector-valued evaluation bridge between `toyFastField` and `toyFastPoly`. -/
theorem toyFastField_eq_eval (x y : Fin 1 → ℝ) :
    toyFastField x y = fun _ ↦ MvPolynomial.eval (Sum.elim x y) toyFastPoly := by ext i; simp

/-- `toySlowPoly` has total degree `2`. -/
theorem totalDegree_toySlowPoly : toySlowPoly.totalDegree = 2 := by
  rw [toySlowPoly_def]
  have h1 : (MvPolynomial.X (Sum.inl (0 : Fin 1)) :
      MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree = 1 := MvPolynomial.totalDegree_X _
  have h2 : (MvPolynomial.X (Sum.inl (0 : Fin 1)) *
      MvPolynomial.X (Sum.inr (0 : Fin 1)) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree = 2 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
  have hlt : (MvPolynomial.X (Sum.inl (0 : Fin 1)) :
      MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree <
      (-(MvPolynomial.X (Sum.inl (0 : Fin 1)) *
        MvPolynomial.X (Sum.inr (0 : Fin 1)) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ)).totalDegree := by
    rw [MvPolynomial.totalDegree_neg, h1, h2]; decide
  rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlt,
    MvPolynomial.totalDegree_neg, h2]

/-- `toySlowPoly` has zero constant term. -/
theorem coeff_zero_toySlowPoly : toySlowPoly.coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq, toySlowPoly_def]; simp

/-- `toyFastPoly` has total degree `2`. -/
theorem totalDegree_toyFastPoly : toyFastPoly.totalDegree = 2 := by
  rw [toyFastPoly_def]
  have h1 : (-MvPolynomial.X (Sum.inr (0 : Fin 1)) :
      MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree = 1 := by
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
  have h2 : (MvPolynomial.X (Sum.inl (0 : Fin 1)) ^ 2 :
      MvPolynomial (Fin 1 ⊕ Fin 1) ℝ).totalDegree = 2 := MvPolynomial.totalDegree_X_pow _ 2
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (by rw [h1, h2]; decide), h2]

/-- `toyFastPoly` has zero constant term. -/
theorem coeff_zero_toyFastPoly : toyFastPoly.coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq, toyFastPoly_def]; simp

end ToySystem

/-! ### 2. Appendix A.1 Taylor Expansion Uniqueness (`\label{app1}`) -/

section AppendixTaylorUniqueness

/-- **Algebraic coefficient determination (Appendix A.1)**: real coefficients `a, b, c` satisfy
$(2a x^2 + 3b x^3 + (4c - 2a^2)x^4) - ((1 - a)x^2 - b x^3 - c x^4) = 0$ for all $x \in \mathbb{R}$
if and only if $a = 1/3$, $b = 0$, and $c = 2/45$. -/
theorem toyTaylorCoeff_unique {a b c : ℝ} :
    (∀ x : ℝ, (2 * a * x ^ 2 + 3 * b * x ^ 3 + (4 * c - 2 * a ^ 2) * x ^ 4) -
      ((1 - a) * x ^ 2 - b * x ^ 3 - c * x ^ 4) = 0) ↔
    a = 1 / 3 ∧ b = 0 ∧ c = 2 / 45 := by
  constructor
  · intro h; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
    have hb : b = 0 := by linarith
    rw [hb] at h1 h2; have ha : a = 1 / 3 := by linarith
    rw [ha] at h1; exact ⟨ha, hb, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ x; ring

/-- **Polynomial coefficient determination (Appendix A.1)**: equivalence in $\mathbb{R}[X]$ with
$(a, b, c) = (1/3, 0, 2/45)$. -/
theorem toyTaylorPoly_eq_zero_iff {a b c : ℝ} :
    (Polynomial.C (2 * a) * Polynomial.X ^ 2 + Polynomial.C (3 * b) * Polynomial.X ^ 3 +
        Polynomial.C (4 * c - 2 * a ^ 2) * Polynomial.X ^ 4) -
      (Polynomial.C (1 - a) * Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X ^ 3 -
        Polynomial.C c * Polynomial.X ^ 4) = 0 ↔
    a = 1 / 3 ∧ b = 0 ∧ c = 2 / 45 := by
  rw [← toyTaylorCoeff_unique]
  constructor
  · intro hp x
    simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using congrArg (Polynomial.eval x) hp
  · intro hall; ext n; rcases (toyTaylorCoeff_unique.mp hall) with ⟨rfl, rfl, rfl⟩
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero]
    split_ifs <;> norm_num

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {m k : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + k : ℕ) : ℕ∞ω) f x) :
    ContDiffAt ℝ (m : ℕ∞ω) (iteratedDeriv k f) x := by
  induction k generalizing m f with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih (hf.derivWithin (by exact_mod_cast (by omega : m + k + 1 ≤ m + (k + 1))))

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt_four {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 4 f 0) (k : ℕ) (hk : k ≤ 3) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f 0) 0 := by
  have h4 : (((4 - k : ℕ) + k : ℕ) : ℕ∞ω) = 4 := by exact_mod_cast (by omega : 4 - k + k = 4)
  have hc := contDiffAt_iteratedDeriv (h4.symm ▸ hf)
  have hd := (hc.differentiableAt (by exact_mod_cast (by omega : 4 - k ≠ 0))).hasDerivAt
  rwa [← iteratedDeriv_succ] at hd

private lemma hasDerivAt_continuousAt_mul_of_zero {a g : ℝ → ℝ} {g' : ℝ}
    (ha : ContinuousAt a 0) (hg0 : g 0 = 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun x ↦ a x * g x) (a 0 * g') 0 := by
  rw [hasDerivAt_iff_tendsto_slope, show slope (fun x ↦ a x * g x) 0 = fun x ↦ a x * slope g 0 x
    from funext fun x ↦ by simp [slope_def_field, hg0, mul_div_assoc]]
  exact (ha.mono_left nhdsWithin_le_nhds).mul (hasDerivAt_iff_tendsto_slope.mp hg)

private lemma iteratedDeriv_toyG_zero {h : ℝ → ℝ} (hh : ContDiffAt ℝ 4 h 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    iteratedDeriv m (fun x : ℝ ↦ x - x * h x) 0 =
      (if m = 1 then (1 : ℝ) else 0) - m * iteratedDeriv (m - 1) h 0 := by
  have h_id : ContDiffAt ℝ (m : ℕ∞ω) (fun x : ℝ ↦ x) 0 := contDiffAt_id
  have h_h : ContDiffAt ℝ (m : ℕ∞ω) h 0 := hh.of_le (by exact_mod_cast hm4)
  rw [iteratedDeriv_fun_sub h_id (h_id.mul h_h), iteratedDeriv_fun_id_zero,
    iteratedDeriv_fun_mul h_id h_h]
  have hsum : (∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ x) 0 * iteratedDeriv (m - i) h 0) =
      (m : ℝ) * iteratedDeriv (m - 1) h 0 := by
    rw [Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right, iteratedDeriv_fun_id_zero]
    · intro i _ hi; simp [iteratedDeriv_fun_id_zero, hi]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsum]

/-- **General $C^4$ Taylor-jet uniqueness (neighborhood form)**: any `h : ℝ → ℝ` that is $C^4$ at
`0` with `h 0 = 0`, `deriv h 0 = 0`, and $-h(x) + x^2 = h'(x)(x - x h(x))$ on a neighborhood of
`0` satisfies `h''(0) = 2 / 3`, `h'''(0) = 0`, and `h''''(0) = 16 / 15`. -/
theorem toyManifold_iteratedDeriv_unique_nhds {h : ℝ → ℝ} (hh : ContDiffAt ℝ 4 h 0)
    (h0 : h 0 = 0) (hd0 : deriv h 0 = 0)
    (htang : ∀ᶠ x in 𝓝 (0 : ℝ), -h x + x ^ 2 = deriv h x * (x - x * h x)) :
    iteratedDeriv 2 h 0 = 2 / 3 ∧ iteratedDeriv 3 h 0 = 0 ∧ iteratedDeriv 4 h 0 = 16 / 15 := by
  let g : ℝ → ℝ := fun x ↦ x - x * h x
  let lhs : ℝ → ℝ := fun x ↦ -h x + x ^ 2
  let rhs : ℝ → ℝ := fun x ↦ deriv h x * g x
  have heq : lhs =ᶠ[𝓝 (0 : ℝ)] rhs := htang
  have hg4 : ContDiffAt ℝ 4 g 0 := contDiffAt_id.sub (contDiffAt_id.mul hh)
  have hdf3 : ContDiffAt ℝ 3 (deriv h) 0 := by
    have h4 : (((3 + 1 : ℕ) : ℕ∞ω)) = 4 := by norm_num
    have h3 : (((3 : ℕ) : ℕ∞ω)) = 3 := by norm_num
    rw [← h3, ← iteratedDeriv_one]
    exact contDiffAt_iteratedDeriv (m := 3) (k := 1) (h4.symm ▸ hh)
  have hlhs_eval : ∀ k : ℕ, k ≤ 4 →
      iteratedDeriv k lhs 0 = -iteratedDeriv k h 0 + if k = 2 then (2 : ℝ) else 0 := by
    intro k hk
    have h_sq : ContDiffAt ℝ (k : ℕ∞ω) (fun x : ℝ ↦ x ^ 2) 0 := contDiffAt_id.pow 2
    rw [show lhs = fun x ↦ -h x + x ^ 2 from rfl,
      iteratedDeriv_fun_add (hh.of_le (by exact_mod_cast hk)).neg h_sq,
      iteratedDeriv_fun_neg, iteratedDeriv_fun_pow_zero]; norm_num
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : iteratedDeriv 1 g 0 = 1 := by
    simpa [g, h0] using iteratedDeriv_toyG_zero hh (m := 1) le_rfl (by decide)
  have hg2 : iteratedDeriv 2 g 0 = 0 := by
    simpa [g, iteratedDeriv_one, hd0] using
      iteratedDeriv_toyG_zero hh (m := 2) (by decide) (by decide)
  have hg3 : iteratedDeriv 3 g 0 = -3 * iteratedDeriv 2 h 0 := by
    have ht := iteratedDeriv_toyG_zero hh (m := 3) (by decide) (by decide)
    change iteratedDeriv 3 g 0 = _ at ht; norm_num at ht; linarith
  have hrhs_eval : ∀ k : ℕ, k ≤ 3 →
      iteratedDeriv k rhs 0 = ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv (i + 1) h 0 * iteratedDeriv (k - i) g 0 := by
    intro k hk
    rw [show rhs = fun x ↦ deriv h x * g x from rfl,
      iteratedDeriv_fun_mul (hdf3.of_le (by exact_mod_cast hk))
        (hg4.of_le (by exact_mod_cast (hk.trans (by decide))))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← iteratedDeriv_succ']
  have hc31 : Nat.choose 3 1 = 3 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  have h_order2 : iteratedDeriv 2 h 0 = 2 / 3 := by
    have h2 := heq.iteratedDeriv_eq 2
    rw [hlhs_eval 2 (by decide), hrhs_eval 2 (by decide)] at h2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
      one_mul, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one,
      hd0, hg0, hg1, hg2, ite_true] at h2; linarith
  have h_order3 : iteratedDeriv 3 h 0 = 0 := by
    have h3 := heq.iteratedDeriv_eq 3
    rw [hlhs_eval 3 (by decide), hrhs_eval 3 (by decide)] at h3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one, hd0, hg0, hg1, hg2] at h3
    rw [hc31, hc32] at h3; norm_num at h3; linarith
  have hg4_val : iteratedDeriv 4 g 0 = 0 := by
    have ht := iteratedDeriv_toyG_zero hh (m := 4) (by decide) (by decide)
    change iteratedDeriv 4 g 0 = _ at ht; rw [h_order3] at ht; norm_num at ht; exact ht
  have heq3 : iteratedDeriv 3 lhs =ᶠ[𝓝 (0 : ℝ)] fun y ↦ deriv h y * iteratedDeriv 3 g y +
      3 * iteratedDeriv 2 h y * iteratedDeriv 2 g y +
      3 * iteratedDeriv 3 h y * iteratedDeriv 1 g y + iteratedDeriv 4 h y * g y := by
    filter_upwards [heq.iteratedDeriv 3, hdf3.eventually (by decide),
      (hg4.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)).eventually (by decide)] with y hy hdfy hgy
    rw [hy, show rhs = fun x ↦ deriv h x * g x from rfl, iteratedDeriv_fun_mul hdfy hgy]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, iteratedDeriv_zero, ← iteratedDeriv_succ', iteratedDeriv_one, hc31, hc32,
      Nat.cast_ofNat]
  have hC := fun k hk ↦ hasDerivAt_iteratedDeriv_of_contDiffAt_four hh k hk
  have gC := fun k hk ↦ hasDerivAt_iteratedDeriv_of_contDiffAt_four hg4 k hk
  have hd_term1 : HasDerivAt (fun y ↦ deriv h y * iteratedDeriv 3 g y)
      (iteratedDeriv 2 h 0 * iteratedDeriv 3 g 0 + deriv h 0 * iteratedDeriv 4 g 0) 0 := by
    have hdh : HasDerivAt (deriv h) (iteratedDeriv 2 h 0) 0 := by
      simpa only [iteratedDeriv_one] using hC 1 (by decide)
    exact hdh.mul (gC 3 (by decide))
  have hd_term4 : HasDerivAt (fun y ↦ iteratedDeriv 4 h y * g y)
      (iteratedDeriv 4 h 0 * iteratedDeriv 1 g 0) 0 := by
    have h4 : (((0 + 4 : ℕ) : ℕ∞ω)) = 4 := by norm_num
    exact hasDerivAt_continuousAt_mul_of_zero
      (contDiffAt_iteratedDeriv (m := 0) (k := 4) (h4.symm ▸ hh)).continuousAt hg0
      (by simpa only [iteratedDeriv_zero] using gC 0 (by decide))
  have h4_eq : iteratedDeriv 4 lhs 0 =
      (iteratedDeriv 2 h 0 * iteratedDeriv 3 g 0 + deriv h 0 * iteratedDeriv 4 g 0) +
      (3 * iteratedDeriv 3 h 0 * iteratedDeriv 2 g 0 +
        3 * iteratedDeriv 2 h 0 * iteratedDeriv 3 g 0) +
      (3 * iteratedDeriv 4 h 0 * iteratedDeriv 1 g 0 +
        3 * iteratedDeriv 3 h 0 * iteratedDeriv 2 g 0) +
      iteratedDeriv 4 h 0 * iteratedDeriv 1 g 0 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, heq3.deriv_eq]
    exact (((hd_term1.add (((hC 2 (by decide)).const_mul 3).mul (gC 2 (by decide)))).add
      (((hC 3 (by decide)).const_mul 3).mul (gC 1 (by decide)))).add hd_term4).deriv
  rw [hlhs_eval 4 (by decide), h_order2, h_order3, hd0, hg1, hg2, hg3, h_order2, hg4_val] at h4_eq
  norm_num at h4_eq; exact ⟨h_order2, h_order3, by linarith⟩

/-- **General $C^4$ Taylor-jet uniqueness on an open interval $(-\delta, \delta)$**. -/
theorem toyManifold_iteratedDeriv_unique_Ioo {h : ℝ → ℝ} (hh : ContDiffAt ℝ 4 h 0)
    (h0 : h 0 = 0) (hd0 : deriv h 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (htang : ∀ x ∈ Set.Ioo (-δ) δ, -h x + x ^ 2 = deriv h x * (x - x * h x)) :
    iteratedDeriv 2 h 0 = 2 / 3 ∧ iteratedDeriv 3 h 0 = 0 ∧ iteratedDeriv 4 h 0 = 16 / 15 :=
  toyManifold_iteratedDeriv_unique_nhds hh h0 hd0
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) htang)

end AppendixTaylorUniqueness

/-! ### 3. Quartic Manifold, Tangency Defect, and Reduced DAE (`\label{eq:toy_system DAE}`) -/

section QuarticManifoldAndDAE

/-- Fourth-order Taylor approximation $h(x) = x^2/3 + 2x^4/45$ of the unstable slow manifold. -/
noncomputable def toyManifoldFun (x : Fin 1 → ℝ) (_ : Fin 1) : ℝ :=
  (x 0) ^ 2 / 3 + 2 * (x 0) ^ 4 / 45

/-- Definitional formula for `toyManifoldFun`. -/
theorem toyManifoldFun_def :
    toyManifoldFun = fun x _ ↦ (x 0) ^ 2 / 3 + 2 * (x 0) ^ 4 / 45 := rfl

/-- Pointwise evaluation of `toyManifoldFun`. -/
@[simp, grind =]
theorem toyManifoldFun_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    toyManifoldFun x i = (x 0) ^ 2 / 3 + 2 * (x 0) ^ 4 / 45 := rfl

/-- Fréchet derivative of `toyManifoldFun` at `x : Fin 1 → ℝ`. -/
theorem hasFDerivAt_toyManifoldFun (x : Fin 1 → ℝ) :
    HasFDerivAt toyManifoldFun
      ((2 * x 0 / 3 + 8 * (x 0) ^ 3 / 45) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) x := by
  rw [hasFDerivAt_pi']; intro i
  have hp : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ x' 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hsum := ((hp.pow 2).const_mul (1 / 3 : ℝ)).fun_add ((hp.pow 4).const_mul (2 / 45 : ℝ))
  have hfun : (fun x' : Fin 1 → ℝ ↦ (1 / 3 : ℝ) * (x' 0) ^ 2 + (2 / 45 : ℝ) * (x' 0) ^ 4) =
      fun x' ↦ toyManifoldFun x' i := by ext x'; simp only [toyManifoldFun_apply]; ring
  rw [hfun] at hsum; refine hsum.congr_fderiv ?_
  ext v; have hi : i = 0 := Subsingleton.elim i 0; subst hi
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `toyManifoldFun` is $C^\infty$-smooth on `Fin 1 → ℝ`. -/
theorem contDiff_toyManifoldFun : ContDiff ℝ ∞ toyManifoldFun := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hp : ContDiff ℝ ∞ (fun x : Fin 1 → ℝ ↦ x 0) := contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0
  have hfun : (fun x : Fin 1 → ℝ ↦ (1 / 3 : ℝ) * (x 0) ^ 2 + (2 / 45 : ℝ) * (x 0) ^ 4) =
      fun x ↦ toyManifoldFun x i := by ext x; simp only [toyManifoldFun_apply]; ring
  rw [← hfun]; exact (contDiff_const.mul (hp.pow 2)).add (contDiff_const.mul (hp.pow 4))

/-- Polynomial representation $(1/3) X_0^2 + (2/45) X_0^4$ of the quartic slow manifold. -/
noncomputable def toyManifoldPoly : MvPolynomial (Fin 1) ℝ :=
  (1 / 3 : ℝ) • (MvPolynomial.X 0) ^ 2 + (2 / 45 : ℝ) • (MvPolynomial.X 0) ^ 4

/-- Definitional formula for `toyManifoldPoly`. -/
theorem toyManifoldPoly_def :
    toyManifoldPoly =
      (1 / 3 : ℝ) • (MvPolynomial.X 0) ^ 2 + (2 / 45 : ℝ) • (MvPolynomial.X 0) ^ 4 := rfl

/-- Evaluation bridge between `toyManifoldPoly` and `toyManifoldFun`. -/
@[simp, grind =]
theorem eval_toyManifoldPoly (x : Fin 1 → ℝ) :
    MvPolynomial.eval x toyManifoldPoly = toyManifoldFun x 0 := by
  simp only [toyManifoldPoly_def, toyManifoldFun_apply, map_add, MvPolynomial.smul_eval,
    map_pow, MvPolynomial.eval_X]; ring

private lemma totalDegree_C_mul_X_pow {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X (0 : Fin 1) ^ k).totalDegree = k := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ hc]; simp

/-- `toyManifoldPoly` has total degree `4`. -/
theorem totalDegree_toyManifoldPoly : toyManifoldPoly.totalDegree = 4 := by
  rw [toyManifoldPoly_def, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  have h1 := totalDegree_C_mul_X_pow (by norm_num : (1 / 3 : ℝ) ≠ 0) 2
  have h2 := totalDegree_C_mul_X_pow (by norm_num : (2 / 45 : ℝ) ≠ 0) 4
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (by rw [h1, h2]; decide), h2]

/-- `toyManifoldPoly` has zero constant term. -/
theorem coeff_zero_toyManifoldPoly : toyManifoldPoly.coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq, toyManifoldPoly_def, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul]; simp

/-- Quadratic truncation $(1/3) X_0^2$ of the slow manifold polynomial. -/
noncomputable def toyManifoldQuadraticPoly : MvPolynomial (Fin 1) ℝ :=
  (1 / 3 : ℝ) • (MvPolynomial.X 0) ^ 2

/-- Definitional formula for `toyManifoldQuadraticPoly`. -/
theorem toyManifoldQuadraticPoly_def :
    toyManifoldQuadraticPoly = (1 / 3 : ℝ) • (MvPolynomial.X 0) ^ 2 := rfl

/-- Evaluation bridge for `toyManifoldQuadraticPoly`. -/
@[simp, grind =]
theorem eval_toyManifoldQuadraticPoly (x : Fin 1 → ℝ) :
    MvPolynomial.eval x toyManifoldQuadraticPoly = (x 0) ^ 2 / 3 := by
  simp only [toyManifoldQuadraticPoly_def, MvPolynomial.smul_eval, map_pow, MvPolynomial.eval_X]
  ring

/-- `toyManifoldQuadraticPoly` has total degree `2`. -/
theorem totalDegree_toyManifoldQuadraticPoly : toyManifoldQuadraticPoly.totalDegree = 2 := by
  rw [toyManifoldQuadraticPoly_def, MvPolynomial.smul_eq_C_mul]
  exact totalDegree_C_mul_X_pow (by norm_num : (1 / 3 : ℝ) ≠ 0) 2

/-- `toyManifoldQuadraticPoly` has zero constant term. -/
theorem coeff_zero_toyManifoldQuadraticPoly : toyManifoldQuadraticPoly.coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq, toyManifoldQuadraticPoly_def, MvPolynomial.smul_eq_C_mul]
  simp

/-- Exact sixth-order tangency defect of `toyManifoldFun`:
$g(x, h(x)) - h'(x) f(x, h(x)) = \frac{4}{45} x^6 + \frac{16}{2025} x^8$. -/
theorem slowManifoldTangencyDefect_toyManifoldFun (x : ℝ) :
    slowManifoldTangencyDefect toySlowField toyFastField toyManifoldFun (fun _ ↦ x) 0 =
      (4 / 45 : ℝ) * x ^ 6 + (16 / 2025 : ℝ) * x ^ 8 := by
  rw [slowManifoldTangencyDefect_apply, (hasFDerivAt_toyManifoldFun (fun _ ↦ x)).fderiv]
  simp only [Pi.sub_apply, toyFastField_apply, toySlowField_apply, toyManifoldFun_apply,
    smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Asymptotic sixth-order tangency bound for `|x| ≤ 1`. -/
theorem abs_slowManifoldTangencyDefect_toyManifoldFun_le {x : ℝ} (hx : |x| ≤ 1) :
    |slowManifoldTangencyDefect toySlowField toyFastField toyManifoldFun (fun _ ↦ x) 0| ≤
      (4 / 45 + 16 / 2025 : ℝ) * |x| ^ 6 := by
  rw [slowManifoldTangencyDefect_toyManifoldFun]
  have hsq_le : x ^ 2 ≤ 1 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hx6_nn : 0 ≤ x ^ 6 := by rw [show x ^ 6 = (x ^ 3) ^ 2 by ring]; exact sq_nonneg _
  have hpos_val : 0 ≤ (4 / 45 : ℝ) * x ^ 6 + (16 / 2025 : ℝ) * x ^ 8 := by positivity
  rw [abs_of_nonneg hpos_val, show x ^ 8 = x ^ 6 * x ^ 2 by ring]
  have hle : (4 / 45 : ℝ) * x ^ 6 + (16 / 2025 : ℝ) * (x ^ 6 * x ^ 2) ≤
      (4 / 45 + 16 / 2025 : ℝ) * x ^ 6 := by nlinarith
  rw [← show x ^ 6 = |x| ^ 6 by
    rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, sq_abs]]
  exact hle

/-- Reduced slow-variable polynomial $X_0 - \frac{1}{3} X_0^3 - \frac{2}{45} X_0^5$ on the
quartic slow manifold (`\label{eq:toy_system DAE}`). -/
noncomputable def toyReducedODEPoly : MvPolynomial (Fin 1) ℝ :=
  MvPolynomial.X 0 - (1 / 3 : ℝ) • (MvPolynomial.X 0) ^ 3 -
    (2 / 45 : ℝ) • (MvPolynomial.X 0) ^ 5

/-- Definitional formula for `toyReducedODEPoly`. -/
theorem toyReducedODEPoly_def : toyReducedODEPoly =
    MvPolynomial.X 0 - (1 / 3 : ℝ) • (MvPolynomial.X 0) ^ 3 -
      (2 / 45 : ℝ) • (MvPolynomial.X 0) ^ 5 := rfl

/-- Exact reduced polynomial identity (`\label{eq:toy_system DAE}`). -/
theorem substSlowFast_toySlowPoly :
    substSlowFast (fun _ : Fin 1 ↦ toyManifoldPoly) toySlowPoly =
      MvPolynomial.X 0 - (1 / 3 : ℝ) • (MvPolynomial.X 0) ^ 3 -
        (2 / 45 : ℝ) • (MvPolynomial.X 0) ^ 5 := by
  rw [toySlowPoly_def, map_sub, map_mul, substSlowFast_X_inl,
    substSlowFast_X_inr, toyManifoldPoly_def, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring

/-- Equality between `substSlowFast (fun _ ↦ toyManifoldPoly) toySlowPoly` and
`toyReducedODEPoly`. -/
theorem substSlowFast_toySlowPoly_eq :
    substSlowFast (fun _ : Fin 1 ↦ toyManifoldPoly) toySlowPoly = toyReducedODEPoly :=
  substSlowFast_toySlowPoly.trans toyReducedODEPoly_def.symm

/-- Evaluation bridge for `toyReducedODEPoly` on `Fin 1 → ℝ`. -/
@[simp, grind =]
theorem eval_toyReducedODEPoly (x : Fin 1 → ℝ) :
    MvPolynomial.eval x toyReducedODEPoly = toySlowField x (toyManifoldFun x) 0 := by
  rw [← substSlowFast_toySlowPoly_eq, eval_substSlowFast]
  simp only [eval_toyManifoldPoly, eval_toySlowPoly, toySlowField_apply]

/-- Total degree of `toyReducedODEPoly` equals `5`. -/
theorem totalDegree_toyReducedODEPoly : toyReducedODEPoly.totalDegree = 5 := by
  rw [toyReducedODEPoly_def, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  have h1 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X _
  have h3 := totalDegree_C_mul_X_pow (by norm_num : (1 / 3 : ℝ) ≠ 0) 3
  have h5 := totalDegree_C_mul_X_pow (by norm_num : (2 / 45 : ℝ) ≠ 0) 5
  have h13 : (MvPolynomial.X (0 : Fin 1) -
      MvPolynomial.C (1 / 3 : ℝ) * (MvPolynomial.X (0 : Fin 1)) ^ 3).totalDegree ≤ 3 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [h1]; decide) h3.le)
  have hlt : (MvPolynomial.X (0 : Fin 1) -
      MvPolynomial.C (1 / 3 : ℝ) * (MvPolynomial.X (0 : Fin 1)) ^ 3).totalDegree <
      (-(MvPolynomial.C (2 / 45 : ℝ) * (MvPolynomial.X (0 : Fin 1)) ^ 5)).totalDegree := by
    rw [MvPolynomial.totalDegree_neg, h5]; omega
  rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt hlt,
    MvPolynomial.totalDegree_neg, h5]

end QuarticManifoldAndDAE

/-! ### 4. Manifold-Informed Library for the 2D System (Sections 3.4, 3.5, 5.1) -/

section ToyManifoldInformedLibrary

private lemma finOne_sum_finsupp_eq (α : Fin 1 ⊕ Fin 1 →₀ ℕ) :
    α = Finsupp.single (Sum.inl (0 : Fin 1)) (α (Sum.inl 0)) +
      Finsupp.single (Sum.inr (0 : Fin 1)) (α (Sum.inr 0)) := by
  ext (i | i) <;> fin_cases i <;> simp

private lemma support_monomial_single_add_two (a b : ℕ) (hab : a ≠ b) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) a) c₁ +
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) b) c₂).support =
      {Finsupp.single (0 : Fin 1) a, Finsupp.single (0 : Fin 1) b} := by
  ext μ; simp only [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hμ; by_contra hnot; push Not at hnot
    simp [MvPolynomial.coeff_monomial, hnot.1.symm, hnot.2.symm] at hμ
  · rintro (rfl | rfl)
    · simp [MvPolynomial.coeff_monomial, hab.symm, hc₁]
    · simp [MvPolynomial.coeff_monomial, hab, hc₂]

private lemma support_monomial_single_add_three (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {c₁ c₂ c₃ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) a) c₁ +
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) b) c₂ +
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) c) c₃).support =
      {Finsupp.single (0 : Fin 1) a, Finsupp.single (0 : Fin 1) b,
        Finsupp.single (0 : Fin 1) c} := by
  ext μ; simp only [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hμ; by_contra hnot; push Not at hnot
    simp [MvPolynomial.coeff_monomial, hnot.1.symm, hnot.2.1.symm, hnot.2.2.symm] at hμ
  · rintro (rfl | rfl | rfl)
    · simp [MvPolynomial.coeff_monomial, hab.symm, hac.symm, hc₁]
    · simp [MvPolynomial.coeff_monomial, hab, hbc.symm, hc₂]
    · simp [MvPolynomial.coeff_monomial, hac, hbc, hc₃]

private lemma toyManifoldPoly_eq_C_mul :
    toyManifoldPoly = MvPolynomial.C (1 / 3 : ℝ) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2 / 45 : ℝ) * MvPolynomial.X 0 ^ 4 := by
  rw [toyManifoldPoly_def, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]

private lemma toyManifoldPoly_mul_X :
    MvPolynomial.X (0 : Fin 1) * toyManifoldPoly =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 3) (1 / 3 : ℝ) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 5) (2 / 45 : ℝ) := by
  rw [toyManifoldPoly_eq_C_mul]; simp only [← MvPolynomial.C_mul_X_pow_eq_monomial]; ring

private lemma toyManifoldPoly_sq :
    toyManifoldPoly ^ 2 =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 4) (1 / 9 : ℝ) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 6) (4 / 135 : ℝ) +
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 8) (4 / 2025 : ℝ) := by
  rw [toyManifoldPoly_eq_C_mul]
  have hsq : (MvPolynomial.C (1 / 3 : ℝ) * MvPolynomial.X (0 : Fin 1) ^ 2 +
        MvPolynomial.C (2 / 45 : ℝ) * MvPolynomial.X 0 ^ 4) ^ 2 =
      MvPolynomial.C ((1 / 3 : ℝ) ^ 2) * MvPolynomial.X 0 ^ 4 +
        MvPolynomial.C (2 * (1 / 3 : ℝ) * (2 / 45 : ℝ)) * MvPolynomial.X 0 ^ 6 +
        MvPolynomial.C ((2 / 45 : ℝ) ^ 2) * MvPolynomial.X 0 ^ 8 := by
    simp only [map_pow, map_mul, map_ofNat]; ring
  rw [hsq]; norm_num; simp only [← MvPolynomial.C_mul_X_pow_eq_monomial]

private lemma toyManifold_subst_supports :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ toyManifoldPoly
    let s : ℕ → (Fin 1 →₀ ℕ) := Finsupp.single (0 : Fin 1)
    (substSlowFast h
        (MvPolynomial.monomial (Finsupp.single (Sum.inr (0 : Fin 1)) 1) (1 : ℝ))).support =
        {s 2, s 4} ∧
      (substSlowFast h
        (MvPolynomial.monomial (Finsupp.single (Sum.inl (0 : Fin 1)) 1 +
          Finsupp.single (Sum.inr (0 : Fin 1)) 1) (1 : ℝ))).support = {s 3, s 5} ∧
      (substSlowFast h
        (MvPolynomial.monomial (Finsupp.single (Sum.inr (0 : Fin 1)) 2) (1 : ℝ))).support =
        {s 4, s 6, s 8} := by
  let s : ℕ → (Fin 1 →₀ ℕ) := Finsupp.single (0 : Fin 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [← MvPolynomial.X_pow_eq_monomial, pow_one, substSlowFast_X_inr]
    change toyManifoldPoly.support = {s 2, s 4}
    rw [toyManifoldPoly_eq_C_mul, MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.C_mul_X_pow_eq_monomial]
    exact support_monomial_single_add_two 2 4 (by decide) (by norm_num) (by norm_num)
  · rw [← one_mul (1 : ℝ), ← MvPolynomial.monomial_mul_monomial, map_mul,
      ← MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.X_pow_eq_monomial, pow_one, pow_one,
      substSlowFast_X_inl, substSlowFast_X_inr]
    change (MvPolynomial.X 0 * toyManifoldPoly).support = {s 3, s 5}
    rw [toyManifoldPoly_mul_X]
    exact support_monomial_single_add_two 3 5 (by decide) (by norm_num) (by norm_num)
  · rw [← MvPolynomial.X_pow_eq_monomial, map_pow, substSlowFast_X_inr]
    change (toyManifoldPoly ^ 2).support = {s 4, s 6, s 8}
    rw [toyManifoldPoly_sq]
    exact support_monomial_single_add_three 4 6 8 (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)

private lemma subst_support_subset_toySet (α : Fin 1 ⊕ Fin 1 →₀ ℕ) (hα : α.degree ≤ 2) :
    (substSlowFast (fun _ : Fin 1 ↦ toyManifoldPoly)
      (MvPolynomial.monomial α (1 : ℝ))).support ⊆
      ({0, 1, 2, 3, 4, 5, 6, 8} : Finset ℕ).image (Finsupp.single (0 : Fin 1)) := by
  obtain ⟨h01, h11, h02⟩ := toyManifold_subst_supports
  have hle : α (Sum.inl 0) + α (Sum.inr 0) ≤ 2 := by
    have hd := hα; rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type] at hd; simpa using hd
  have hi : α (Sum.inl 0) = 0 ∨ α (Sum.inl 0) = 1 ∨ α (Sum.inl 0) = 2 := by omega
  have hj : α (Sum.inr 0) = 0 ∨ α (Sum.inr 0) = 1 ∨ α (Sum.inr 0) = 2 := by omega
  rw [finOne_sum_finsupp_eq α]
  rcases hi with (hi | hi | hi) <;> rcases hj with (hj | hj | hj)
  all_goals rw [hi, hj] at hle ⊢
  all_goals try omega
  · simp
  · simp only [Finsupp.single_zero, zero_add]; rw [h01]; simp [Finset.insert_subset_iff]
  · simp only [Finsupp.single_zero, zero_add]; rw [h02]; simp [Finset.insert_subset_iff]
  · simp only [Finsupp.single_zero, add_zero]
    rw [← MvPolynomial.X_pow_eq_monomial, pow_one, substSlowFast_X_inl,
      MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp
  · rw [h11]; simp [Finset.insert_subset_iff]
  · simp only [Finsupp.single_zero, add_zero]
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, substSlowFast_X_inl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp

/-- Explicit exponent characterization of `manifoldInformedLibrary (fun _ ↦
toyManifoldPoly) 2`: it consists of `{0, 1, 2, 3, 4, 5, 6, 8}` (omitting `7`). -/
theorem manifoldInformedLibrary_toyManifoldPoly_eq :
    manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2 =
      ({0, 1, 2, 3, 4, 5, 6, 8} : Finset ℕ).image (Finsupp.single (0 : Fin 1)) := by
  obtain ⟨h01, h11, h02⟩ := toyManifold_subst_supports
  ext β; simp only [mem_manifoldInformedLibrary, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨α, hα, hβ⟩
    simpa only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] using
      subst_support_subset_toySet α hα hβ
  · rintro ⟨k, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨Finsupp.single (Sum.inl 0) 1, by simp, by simp [← MvPolynomial.X_pow_eq_monomial]⟩
    · refine ⟨Finsupp.single (Sum.inl 0) 2, by simp, ?_⟩
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow, substSlowFast_X_inl,
        MvPolynomial.X_pow_eq_monomial]; simp
    · exact ⟨Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1, by simp,
        by rw [h11]; simp⟩
    · exact ⟨Finsupp.single (Sum.inr 0) 1, by simp, by rw [h01]; simp⟩
    · exact ⟨Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1, by simp,
        by rw [h11]; simp⟩
    · exact ⟨Finsupp.single (Sum.inr 0) 2, by simp, by rw [h02]; simp⟩
    · exact ⟨Finsupp.single (Sum.inr 0) 2, by simp, by rw [h02]; simp⟩

/-- Explicit exponent characterization of `manifoldInformedLibraryNoBias (fun _ ↦
toyManifoldPoly) 2`: it consists of `{1, 2, 3, 4, 5, 6, 8}`. -/
theorem manifoldInformedLibraryNoBias_toyManifoldPoly_eq :
    manifoldInformedLibraryNoBias (fun _ : Fin 1 ↦ toyManifoldPoly) 2 =
      ({1, 2, 3, 4, 5, 6, 8} : Finset ℕ).image (Finsupp.single (0 : Fin 1)) := by
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ toyManifoldPoly
  have herase : manifoldInformedLibraryNoBias h 2 =
      (manifoldInformedLibrary h 2).erase 0 := by
    ext β; rw [Finset.mem_erase]; constructor
    · intro hβ
      have hdense := manifoldInformedLibraryNoBias_subset_dense (d_y := 4) (by decide)
        (fun r ↦ by fin_cases r; exact totalDegree_toyManifoldPoly.le)
        (fun r ↦ by fin_cases r; exact coeff_zero_toyManifoldPoly) hβ
      exact ⟨fun h0 ↦ (zero_notMem_denseMonomialExponentsNoBias (Fin 1) (2 * 4))
        (h0 ▸ hdense), manifoldInformedLibraryNoBias_subset h 2 hβ⟩
    · rintro ⟨hβ0, hβ⟩
      obtain ⟨α, hα, hsupp⟩ := mem_manifoldInformedLibrary.1 hβ
      have hα0 : α ≠ 0 := fun hz ↦ by rw [hz] at hsupp; exact hβ0 (by simpa using hsupp)
      exact mem_manifoldInformedLibraryNoBias.2 ⟨α, Nat.succ_le_of_lt
        (Nat.pos_of_ne_zero fun hd ↦ hα0 ((Finsupp.degree_eq_zero_iff α).1 hd)), hα, hsupp⟩
  rw [herase, manifoldInformedLibrary_toyManifoldPoly_eq,
    show (0 : Fin 1 →₀ ℕ) = Finsupp.single 0 0 from (Finsupp.single_zero _).symm,
    ← Finset.image_erase (Finsupp.single_injective 0)]
  congr 1

/-- Exact cardinality of the manifold-informed library for the 2D pedagogical system: `8`. -/
theorem card_manifoldInformedLibrary_toyManifoldPoly :
    (manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card = 8 := by
  rw [manifoldInformedLibrary_toyManifoldPoly_eq,
    Finset.card_image_of_injective _ (Finsupp.single_injective 0)]; decide

/-- Exact cardinality of the bias-free manifold-informed library: `7`. -/
theorem card_manifoldInformedLibraryNoBias_toyManifoldPoly :
    (manifoldInformedLibraryNoBias (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card = 7 := by
  rw [manifoldInformedLibraryNoBias_toyManifoldPoly_eq,
    Finset.card_image_of_injective _ (Finsupp.single_injective 0)]; decide

/-- The monomial $x^7$ (`Finsupp.single 0 7`) is absent from
`manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2` (and its bias-free
counterpart). -/
theorem seven_notMem_manifoldInformedLibrary_toyManifoldPoly :
    Finsupp.single (0 : Fin 1) 7 ∉
      manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2 ∧
    Finsupp.single (0 : Fin 1) 7 ∉
      manifoldInformedLibraryNoBias (fun _ : Fin 1 ↦ toyManifoldPoly) 2 := by
  rw [manifoldInformedLibrary_toyManifoldPoly_eq, manifoldInformedLibraryNoBias_toyManifoldPoly_eq]
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor <;> · rintro ⟨k, hk, hEq⟩; have h7 := Finsupp.single_injective (0 : Fin 1) hEq; omega

/-- Library-size bounds for the 2D pedagogical system (Sections `3.4`–`3.5`). -/
theorem card_manifoldInformedLibrary_toyManifoldPoly_bounds :
    denseLibrarySize 1 2 + (2 - 2 / 4) = 5 ∧
      5 ≤ (manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card ∧
      (manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card = 8 ∧
      denseLibrarySize 1 8 = 9 ∧
      (manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card <
        denseLibrarySize 1 8 ∧
      denseLibrarySizeNoBias 1 2 + (2 - 2 / 4) = 4 ∧
      4 ≤
        (manifoldInformedLibraryNoBias (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card ∧
      (manifoldInformedLibraryNoBias (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card = 7 ∧
      denseLibrarySizeNoBias 1 8 = 8 ∧
      (manifoldInformedLibraryNoBias (fun _ : Fin 1 ↦ toyManifoldPoly) 2).card <
        denseLibrarySizeNoBias 1 8 := by
  have h5 : denseLibrarySize 1 2 + (2 - 2 / 4) = 5 := by
    rw [denseLibrarySize_eq_choose 1 2]; decide
  have h9 : denseLibrarySize 1 8 = 9 := by
    rw [denseLibrarySize_eq_choose 1 8]; decide
  have h4 : denseLibrarySizeNoBias 1 2 + (2 - 2 / 4) = 4 := by
    rw [denseLibrarySizeNoBias_eq_choose_sub_one 1 2]; decide
  have h8 : denseLibrarySizeNoBias 1 8 = 8 := by
    rw [denseLibrarySizeNoBias_eq_choose_sub_one 1 8]; decide
  have := card_manifoldInformedLibrary_toyManifoldPoly
  have := card_manifoldInformedLibraryNoBias_toyManifoldPoly; omega

/-- `toyReducedODEPoly` belongs to the subspace spanned by the manifold-informed library
for `toyManifoldPoly` (and its bias-free restriction). -/
theorem toyReducedODEPoly_mem_manifoldInformedLibrary :
    toyReducedODEPoly ∈ MvPolynomial.restrictSupport ℝ
        (manifoldInformedLibrary (fun _ : Fin 1 ↦ toyManifoldPoly) 2 :
          Set (Fin 1 →₀ ℕ)) ∧
    toyReducedODEPoly ∈ MvPolynomial.restrictSupport ℝ
        (manifoldInformedLibraryNoBias (fun _ : Fin 1 ↦ toyManifoldPoly) 2 :
          Set (Fin 1 →₀ ℕ)) := by
  have hrep := manifoldInformed_exact_representation
    (fun _ : Fin 1 ↦ toyManifoldPoly) (fun _ : Fin 1 ↦ toySlowPoly)
    (fun _ ↦ totalDegree_toySlowPoly.le)
  have hrep_nb := manifoldInformedNoBias_exact_representation
    (fun _ : Fin 1 ↦ toyManifoldPoly) (fun _ : Fin 1 ↦ toySlowPoly)
    (fun _ ↦ totalDegree_toySlowPoly.le) (fun _ ↦ coeff_zero_toySlowPoly)
  exact ⟨by simpa only [substSlowFast_toySlowPoly_eq] using hrep.1 0,
    by simpa only [substSlowFast_toySlowPoly_eq] using hrep_nb.1 0⟩

/-- Exact representation of `toyReducedODEPoly` in
`manifoldInformedMatrix (fun _ ↦ toyManifoldPoly) 2 x_pts`. -/
theorem toyReducedODEPoly_exact_representation {m : ℕ} (x_pts : Fin m → Fin 1 → ℝ) :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ toyManifoldPoly
    let Ξ_true := manifoldInformedCoeffs h 2 (fun _ : Fin 1 ↦ toySlowPoly)
    Matrix.of (fun j (_ : Fin 1) ↦ MvPolynomial.eval (x_pts j) toyReducedODEPoly) =
      manifoldInformedMatrix h 2 x_pts * Ξ_true ∧
    (∀ β : manifoldInformedLibrary h 2,
      Ξ_true β 0 =
        if β.1 = Finsupp.single (0 : Fin 1) 1 then (1 : ℝ)
        else if β.1 = Finsupp.single (0 : Fin 1) 3 then -(1 / 3 : ℝ)
        else if β.1 = Finsupp.single (0 : Fin 1) 5 then -(2 / 45 : ℝ) else 0) := by
  dsimp only
  have hmat := (manifoldInformed_exact_representation
    (fun _ : Fin 1 ↦ toyManifoldPoly) (fun _ : Fin 1 ↦ toySlowPoly)
    (fun _ ↦ totalDegree_toySlowPoly.le)).2 x_pts
  simp_rw [substSlowFast_toySlowPoly_eq] at hmat; refine ⟨hmat, fun β ↦ ?_⟩
  rw [manifoldInformedCoeffs_apply, substSlowFast_toySlowPoly_eq,
    toyReducedODEPoly_def, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have h13 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single (0 : Fin 1) 3 :=
    fun h ↦ by have := Finsupp.single_injective 0 h; omega
  have h15 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single (0 : Fin 1) 5 :=
    fun h ↦ by have := Finsupp.single_injective 0 h; omega
  have h35 : Finsupp.single (0 : Fin 1) 3 ≠ Finsupp.single (0 : Fin 1) 5 :=
    fun h ↦ by have := Finsupp.single_injective 0 h; omega
  by_cases h1 : β.1 = Finsupp.single (0 : Fin 1) 1
  · simp [h1]
  · by_cases h3 : β.1 = Finsupp.single (0 : Fin 1) 3
    · simp [h3, h35, Ne.symm]
    · by_cases h5 : β.1 = Finsupp.single (0 : Fin 1) 5
      · simp [h5, Ne.symm]
      · simp [h1, h3, h5, Ne.symm]

/-- Bias-free exact representation of `toyReducedODEPoly` in
`manifoldInformedMatrixNoBias (fun _ ↦ toyManifoldPoly) 2 x_pts`. -/
theorem toyReducedODEPoly_exact_representation_noBias {m : ℕ} (x_pts : Fin m → Fin 1 → ℝ) :
    let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ toyManifoldPoly
    let Ξ_true := manifoldInformedCoeffsNoBias h 2 (fun _ : Fin 1 ↦ toySlowPoly)
    Matrix.of (fun j (_ : Fin 1) ↦ MvPolynomial.eval (x_pts j) toyReducedODEPoly) =
      manifoldInformedMatrixNoBias h 2 x_pts * Ξ_true := by
  dsimp only
  have hmat := (manifoldInformedNoBias_exact_representation
    (fun _ : Fin 1 ↦ toyManifoldPoly) (fun _ : Fin 1 ↦ toySlowPoly)
    (fun _ ↦ totalDegree_toySlowPoly.le) (fun _ ↦ coeff_zero_toySlowPoly)).2 x_pts
  simp_rw [substSlowFast_toySlowPoly_eq] at hmat; exact hmat

end ToyManifoldInformedLibrary

end Papers.arxiv_2507_00747
