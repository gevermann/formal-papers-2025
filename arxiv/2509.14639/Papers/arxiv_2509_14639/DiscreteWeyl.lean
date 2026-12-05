module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_14639.ZeroCurvature

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Weyl Function and Stieltjes Continued Fraction for the Discrete Matrix String

This module formalizes Subsection 2.2 ("The Weyl function for the discrete Matrix String") of
Beals and Szmigielski (`arXiv:2509.14639v1`):

1. **Discrete matrix string recurrence and piecewise-linear fundamental matrix**:
   `discretePhiPoly` and `discretePhiDerivPoly` define the polynomial sequences `Φ_j(λ)` and
   `Φ'_j(λ)` in `Polynomial A` over any associative `ℝ`-algebra `A`, while
   `discreteFundamental` constructs the continuous piecewise-linear solution `Φ(x, λ)` on
   `[-1, 1]` with jump points `-1 = x_0 < x_1 < ... < x_N < x_{N+1} = 1`.
2. **Degree and leading-coefficient invertibility (Proposition 2.9)**:
   `discretePhi_natDegree` proves `natDegree Φ_j = natDegree Φ'_j = j - 1` for all
   `1 ≤ j ≤ N + 1` and shows that both leading coefficients are units in `A`.
3. **Invertibility for large spectral parameter (Proposition 2.10)**:
   `poly_isUnit_of_large` uses Neumann-series invertibility (`Units.oneSub`) in a complete normed
   `ℝ`-algebra to show that any polynomial over `A` with unit leading coefficient evaluates to a
   unit for all sufficiently large `|λ|`, and `discretePhi_isUnit_large` deduces simultaneous
   invertibility of `Φ_j(λ)` and `Φ'_j(λ)` for `1 ≤ j ≤ N + 1`.
4. **Transfer-matrix product representation (Proposition 2.11)**:
   `discreteTransferMatrix`, `discretePhi_eq_prod_transfer`, and `discretePhi_eq_foldr_transfer`
   express `![Φ_{j+1}, Φ'_{j+1}]` as the ordered `2 × 2` transfer-matrix product acting on
   `![0, 1]`.
5. **Stieltjes continued fraction expansion of the Weyl function (Theorem 2.12)**:
   `stieltjesCF`, `weylFunction`, `discreteFundamental_weylFunction_eq`,
   `weylFunction_eq_stieltjesCF`, and `weylFunction_eq_stieltjesCF_large` prove that
   `λ⁻¹ • (Φ'_{n+1}(λ) * Ring.inverse (Φ_{n+1}(λ)))` equals the noncommutative Stieltjes continued
   fraction with coefficients `λ l_n, M_n, ..., λ l_0`, instantiated on `CliffordAlgebra Q` via
   `instNormedAlgebraCliffordAlgebra` and illustrated on a two-atom Minkowski Clifford string.

## Main declarations

* `discretePhiPoly`, `discretePhiDerivPoly`
* `discreteFundamental`, `discreteFundamental_continuous`, `discreteFundamental_neg_one`,
  `discreteFundamental_hasDerivWithinAt_neg_one`, `discreteFundamental_second_deriv_Ioo`,
  `discreteFundamental_jump`, `discreteFundamental_weylFunction_eq`
* `discretePhi_natDegree`
* `poly_isUnit_of_large`, `discretePhi_isUnit_large`
* `discreteTransferMatrix`, `discretePhi_eq_prod_transfer`, `discretePhi_eq_foldr_transfer`,
  `discretePhiEval_eq_prod_transfer`
* `stieltjesCF`, `weylFunction`, `weylFunction_eq_stieltjesCF`, `weylFunction_eq_stieltjesCF_large`
* `clifford_weylFunction_eq_stieltjesCF`, `minkowski_two_atom_weylFunction`

## Source correspondence

* Equations `\eqref{eq:DIVP}`–`\eqref{eq:prime j+1}`:
  `discretePhiPoly`, `discretePhiDerivPoly`, `discreteFundamental`,
  `discreteFundamental_neg_one`, `discreteFundamental_hasDerivWithinAt_neg_one`,
  `discreteFundamental_second_deriv_Ioo`, `discreteFundamental_jump`.
* Proposition `\label{prop:degrees}`: `discretePhi_natDegree`.
* Proposition `\label{prop:inv}`: `poly_isUnit_of_large`, `discretePhi_isUnit_large`.
* Equation `\eqref{eq:Matrecurrence}` and Proposition 2.11:
  `discreteTransferMatrix`, `discreteTransferMatrix_eq_mul`, `discretePhi_eq_prod_transfer`,
  `discretePhi_eq_foldr_transfer`.
* Theorem `\label{thm:SCfrac}` (`\eqref{eq:SCfrac}`):
  `stieltjesCF`, `weylFunction`, `discreteFundamental_weylFunction_eq`,
  `weylFunction_eq_stieltjesCF`, `weylFunction_eq_stieltjesCF_large`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter Metric Polynomial Set Topology
open scoped Matrix

/-! ### Polynomial Recurrence for the Discrete Matrix String -/

section Recurrence

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Auxiliary paired recurrence producing `(Φ_j, Φ'_j)` in `Polynomial A × Polynomial A` for the
discrete matrix string with jump weights `M : ℕ → A` and segment lengths `l : ℕ → ℝ`. -/
noncomputable def discretePhiPair (M : ℕ → A) (l : ℕ → ℝ) : ℕ → Polynomial A × Polynomial A
  | 0 => (0, 1)
  | j + 1 =>
    let p := discretePhiPair M l j
    let phi' := p.2 + Polynomial.X * (Polynomial.C (M j) * p.1)
    (p.1 + l j • phi', phi')

/-- Polynomial `Φ_j(λ)` in `Polynomial A` solving the discrete matrix string recurrence with
initial conditions `Φ_0 = 0`, `Φ'_0 = 1`. -/
noncomputable def discretePhiPoly (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) : Polynomial A :=
  (discretePhiPair M l j).1

/-- Derivative polynomial `Φ'_j(λ)` in `Polynomial A` solving the discrete matrix string
recurrence with initial conditions `Φ_0 = 0`, `Φ'_0 = 1`. -/
noncomputable def discretePhiDerivPoly (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) : Polynomial A :=
  (discretePhiPair M l j).2

/-- Base value `Φ_0 = 0` of the discrete matrix string polynomial recurrence. -/
@[simp]
lemma discretePhiPoly_zero (M : ℕ → A) (l : ℕ → ℝ) :
    discretePhiPoly M l 0 = 0 :=
  rfl

/-- Base value `Φ'_0 = 1` of the discrete matrix string derivative polynomial recurrence. -/
@[simp]
lemma discretePhiDerivPoly_zero (M : ℕ → A) (l : ℕ → ℝ) :
    discretePhiDerivPoly M l 0 = 1 :=
  rfl

/-- Recurrence step `Φ'_{j+1} = Φ'_j + X * (C (M j) * Φ_j)`. -/
@[simp]
lemma discretePhiDerivPoly_succ (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) :
    discretePhiDerivPoly M l (j + 1) =
      discretePhiDerivPoly M l j + Polynomial.X * (Polynomial.C (M j) * discretePhiPoly M l j) :=
  rfl

/-- Recurrence step `Φ_{j+1} = Φ_j + l j • Φ'_{j+1}`. -/
@[simp]
lemma discretePhiPoly_succ (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) :
    discretePhiPoly M l (j + 1) =
      discretePhiPoly M l j + l j • discretePhiDerivPoly M l (j + 1) :=
  rfl

/-- First-step derivative polynomial `Φ'_1 = 1`. -/
lemma discretePhiDerivPoly_one (M : ℕ → A) (l : ℕ → ℝ) :
    discretePhiDerivPoly M l 1 = 1 := by
  simp

/-- First-step solution polynomial `Φ_1 = C (algebraMap ℝ A (l 0))`. -/
lemma discretePhiPoly_one (M : ℕ → A) (l : ℕ → ℝ) :
    discretePhiPoly M l 1 = Polynomial.C (algebraMap ℝ A (l 0)) := by
  simp [Algebra.smul_def]

/-- Ring homomorphism evaluating `Polynomial A` at a scalar `algebraMap ℝ A lam` in a possibly
noncommutative `ℝ`-algebra `A`. -/
private noncomputable def evalRealHom (lam : ℝ) : Polynomial A →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id A) (algebraMap ℝ A lam)
    (fun a ↦ (Algebra.commutes lam a).symm)

private lemma evalRealHom_apply (P : Polynomial A) (lam : ℝ) :
    evalRealHom lam P = P.eval (algebraMap ℝ A lam) :=
  rfl

/-- Multiplicativity of polynomial evaluation at central scalar elements `algebraMap ℝ A lam`. -/
@[simp]
private lemma eval_algebraMap_mul (P Q : Polynomial A) (lam : ℝ) :
    (P * Q).eval (algebraMap ℝ A lam) =
      P.eval (algebraMap ℝ A lam) * Q.eval (algebraMap ℝ A lam) :=
  (evalRealHom (A := A) lam).map_mul P Q

/-- Compatibility of polynomial evaluation at `algebraMap ℝ A lam` with real scalar
multiplication. -/
private lemma eval_algebraMap_smul (r : ℝ) (P : Polynomial A) (lam : ℝ) :
    (r • P).eval (algebraMap ℝ A lam) = r • P.eval (algebraMap ℝ A lam) := by
  rw [Algebra.smul_def, Polynomial.algebraMap_apply, eval_algebraMap_mul, Polynomial.eval_C,
    ← Algebra.smul_def]

/-- Evaluated derivative recurrence `Φ'_{j+1}(λ) = Φ'_j(λ) + λ • (M_j * Φ_j(λ))`. -/
lemma discretePhiDerivPoly_eval_succ (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) (lam : ℝ) :
    (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam) =
      (discretePhiDerivPoly M l j).eval (algebraMap ℝ A lam) +
        lam • (M j * (discretePhiPoly M l j).eval (algebraMap ℝ A lam)) := by
  rw [discretePhiDerivPoly_succ, Polynomial.eval_add, eval_algebraMap_mul, eval_algebraMap_mul,
    Polynomial.eval_X, Polynomial.eval_C, ← mul_assoc, ← Algebra.smul_def,
    Algebra.smul_mul_assoc]

/-- Evaluated solution recurrence `Φ_{j+1}(λ) = Φ_j(λ) + l_j • Φ'_{j+1}(λ)`. -/
lemma discretePhiPoly_eval_succ (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) (lam : ℝ) :
    (discretePhiPoly M l (j + 1)).eval (algebraMap ℝ A lam) =
      (discretePhiPoly M l j).eval (algebraMap ℝ A lam) +
        l j • (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam) := by
  rw [discretePhiPoly_succ, Polynomial.eval_add, eval_algebraMap_smul]

end Recurrence

/-! ### Piecewise-Linear Fundamental Matrix on `[-1, 1]` -/

section FundamentalMatrix

/-- Piecewise-linear partial fundamental matrix `Φ(t, λ)` on `[-1, 1]` associated with jump
points `x 0 < x 1 < ... < x N < x (N + 1)` and jump weights `M : ℕ → A`. -/
noncomputable def discreteFundamental {A : Type*} [Ring A] [Algebra ℝ A]
    (N : ℕ) (M : ℕ → A) (x : ℕ → ℝ) (lam t : ℝ) : A :=
  let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
  (t - x 0) • (discretePhiDerivPoly M l 1).eval (algebraMap ℝ A lam) +
    ∑ j ∈ Finset.range N,
      max (t - x (j + 1)) 0 •
        ((discretePhiDerivPoly M l (j + 2)).eval (algebraMap ℝ A lam) -
          (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam))

private lemma monotone_of_adj_lt {x : ℕ → ℝ} {N : ℕ} (hx : ∀ j ≤ N, x j < x (j + 1)) :
    ∀ a b, a ≤ b → b ≤ N + 1 → x a ≤ x b := by
  intro a b hab hb
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (le_of_lt (hx b (by omega)))

private lemma telescope_discreteFundamental {A : Type*} [Ring A] [Algebra ℝ A]
    (M : ℕ → A) (x : ℕ → ℝ) (lam t : ℝ) (k : ℕ) :
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    (t - x 0) • (discretePhiDerivPoly M l 1).eval (algebraMap ℝ A lam) +
      ∑ j ∈ Finset.range k,
        (t - x (j + 1)) •
          ((discretePhiDerivPoly M l (j + 2)).eval (algebraMap ℝ A lam) -
            (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam)) =
      (t - x k) • (discretePhiDerivPoly M l (k + 1)).eval (algebraMap ℝ A lam) +
        (discretePhiPoly M l k).eval (algebraMap ℝ A lam) := by
  intro l
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    set d₁ := (discretePhiDerivPoly M l (k + 1)).eval (algebraMap ℝ A lam)
    set p₁ := (discretePhiPoly M l k).eval (algebraMap ℝ A lam)
    have hsplit : t - x k = (t - x (k + 1)) + l k := by simp [l]
    have hp₂ : (discretePhiPoly M l (k + 1)).eval (algebraMap ℝ A lam) = p₁ + l k • d₁ :=
      discretePhiPoly_eval_succ M l k lam
    rw [hp₂, hsplit, add_smul, smul_sub]
    abel

/-- On each closed subinterval `[x k, x (k + 1)]` (`k ≤ N`), `discreteFundamental` is the affine
function `(t - x k) • Φ'_{k+1}(λ) + Φ_k(λ)`. -/
theorem discreteFundamental_eq_on_Icc {A : Type*} [Ring A] [Algebra ℝ A]
    {N : ℕ} {x : ℕ → ℝ} (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) {k : ℕ} (hk : k ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (x k) (x (k + 1))) :
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    discreteFundamental N M x lam t =
      (t - x k) • (discretePhiDerivPoly M l (k + 1)).eval (algebraMap ℝ A lam) +
        (discretePhiPoly M l k).eval (algebraMap ℝ A lam) := by
  intro l
  have hmono := monotone_of_adj_lt hx
  have hN : N = k + (N - k) := (Nat.add_sub_cancel' hk).symm
  unfold discreteFundamental
  dsimp only
  rw [hN, Finset.sum_range_add]
  have hsum1 :
      ∑ j ∈ Finset.range k,
        max (t - x (j + 1)) 0 •
          ((discretePhiDerivPoly M l (j + 2)).eval (algebraMap ℝ A lam) -
            (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam)) =
      ∑ j ∈ Finset.range k,
        (t - x (j + 1)) •
          ((discretePhiDerivPoly M l (j + 2)).eval (algebraMap ℝ A lam) -
            (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hxj : x (j + 1) ≤ t := le_trans (hmono (j + 1) k (by omega) (by omega)) ht.1
    rw [max_eq_left (sub_nonneg.mpr hxj)]
  have hsum2 :
      ∑ j ∈ Finset.range (N - k),
        max (t - x (k + j + 1)) 0 •
          ((discretePhiDerivPoly M l (k + j + 2)).eval (algebraMap ℝ A lam) -
            (discretePhiDerivPoly M l (k + j + 1)).eval (algebraMap ℝ A lam)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < N - k := Finset.mem_range.mp hj
    have htx : t ≤ x (k + j + 1) :=
      le_trans ht.2 (hmono (k + 1) (k + j + 1) (by omega) (by omega))
    rw [max_eq_right (sub_nonpos.mpr htx), zero_smul]
  rw [hsum1, hsum2, add_zero]
  exact telescope_discreteFundamental M x lam t k

/-- Value of `discreteFundamental` at every node `x k` (`0 ≤ k ≤ N + 1`). -/
theorem discreteFundamental_at_node {A : Type*} [Ring A] [Algebra ℝ A]
    {N : ℕ} {x : ℕ → ℝ} (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) {k : ℕ} (hk : k ≤ N + 1) :
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    discreteFundamental N M x lam (x k) =
      (discretePhiPoly M l k).eval (algebraMap ℝ A lam) := by
  intro l
  rcases Nat.le_or_eq_of_le_succ hk with hkN | rfl
  · have hmem : x k ∈ Set.Icc (x k) (x (k + 1)) := ⟨le_rfl, le_of_lt (hx k hkN)⟩
    rw [discreteFundamental_eq_on_Icc hx M lam hkN hmem, sub_self, zero_smul, zero_add]
  · have hmem : x (N + 1) ∈ Set.Icc (x N) (x (N + 1)) := ⟨le_of_lt (hx N le_rfl), le_rfl⟩
    rw [discreteFundamental_eq_on_Icc hx M lam le_rfl hmem, discretePhiPoly_eval_succ, add_comm]

/-- Dirichlet initial condition `Φ(-1, λ) = 0` at the left endpoint `x 0 = -1`. -/
theorem discreteFundamental_neg_one {A : Type*} [Ring A] [Algebra ℝ A]
    {N : ℕ} {x : ℕ → ℝ} (hx0 : x 0 = -1) (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) :
    discreteFundamental N M x lam (-1) = 0 := by
  rw [← hx0, discreteFundamental_at_node hx M lam (Nat.zero_le (N + 1)),
    discretePhiPoly_zero, Polynomial.eval_zero]

section AnalyticProperties

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Global continuity of `discreteFundamental` in `x` across `[-1, 1]` and all jump nodes. -/
theorem discreteFundamental_continuous (N : ℕ) (M : ℕ → A) (x : ℕ → ℝ) (lam : ℝ) :
    Continuous (discreteFundamental N M x lam) := by
  unfold discreteFundamental
  dsimp only
  refine ((continuous_id.sub continuous_const).smul continuous_const).add ?_
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact continuous_const
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (((continuous_id.sub continuous_const).max continuous_const).smul continuous_const)

/-- Right-derivative `Φ'(-1+, λ) = 1` at the left endpoint `x 0 = -1`. -/
theorem discreteFundamental_hasDerivWithinAt_neg_one
    {N : ℕ} {x : ℕ → ℝ} (hx0 : x 0 = -1) (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) :
    HasDerivWithinAt (discreteFundamental N M x lam) 1 (Set.Ioi (-1)) (-1) ∧
      derivWithin (discreteFundamental N M x lam) (Set.Ioi (-1)) (-1) = 1 := by
  let g : ℝ → A := fun t ↦ (t - (-1 : ℝ)) • (1 : A)
  have hg : HasDerivWithinAt g (1 : A) (Set.Ioi (-1)) (-1) := by
    have h1 : HasDerivAt g ((1 : ℝ) • (1 : A)) (-1) :=
      ((hasDerivAt_id (-1 : ℝ)).sub_const (-1 : ℝ)).smul_const (1 : A)
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  have hlt : (-1 : ℝ) < x 1 := hx0 ▸ hx 0 (Nat.zero_le N)
  have hmem_nhds : Set.Ioo (-1 : ℝ) (x 1) ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    Ioo_mem_nhdsGT hlt
  have heq : discreteFundamental N M x lam =ᶠ[nhdsWithin (-1 : ℝ) (Set.Ioi (-1))] g := by
    filter_upwards [hmem_nhds] with t ht
    have htIcc : t ∈ Set.Icc (x 0) (x 1) := by
      rw [hx0]
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    rw [discreteFundamental_eq_on_Icc hx M lam (Nat.zero_le N) htIcc]
    simp [g, hx0]
  have hfx : discreteFundamental N M x lam (-1) = g (-1) := by
    simp [g, discreteFundamental_neg_one hx0 hx M lam]
  have hd : HasDerivWithinAt (discreteFundamental N M x lam) 1 (Set.Ioi (-1)) (-1) :=
    hg.congr_of_eventuallyEq heq hfx
  exact ⟨hd, hd.derivWithin (uniqueDiffWithinAt_Ioi (-1))⟩

/-- On each open segment `(x k, x (k + 1))` (`k ≤ N`), `discreteFundamental` has constant first
derivative `Φ'_{k+1}(λ)` and vanishing second derivative `Φ''(t, λ) = 0`. -/
theorem discreteFundamental_second_deriv_Ioo
    {N : ℕ} {x : ℕ → ℝ} (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) {k : ℕ} (hk : k ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (x k) (x (k + 1))) :
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    HasDerivAt (discreteFundamental N M x lam)
      ((discretePhiDerivPoly M l (k + 1)).eval (algebraMap ℝ A lam)) t ∧
      deriv (deriv (discreteFundamental N M x lam)) t = 0 := by
  intro l
  set c : A := (discretePhiDerivPoly M l (k + 1)).eval (algebraMap ℝ A lam)
  set d : A := (discretePhiPoly M l k).eval (algebraMap ℝ A lam)
  have hnhds : Set.Ioo (x k) (x (k + 1)) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hderiv_at : ∀ s ∈ Set.Ioo (x k) (x (k + 1)),
      HasDerivAt (discreteFundamental N M x lam) c s := by
    intro s hs
    have hnhds_s : Set.Ioo (x k) (x (k + 1)) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hev_s : discreteFundamental N M x lam =ᶠ[𝓝 s] fun u ↦ (u - x k) • c + d := by
      filter_upwards [hnhds_s] with u hu
      exact discreteFundamental_eq_on_Icc hx M lam hk ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hlin : HasDerivAt (fun u ↦ (u - x k) • c + d) ((1 : ℝ) • c) s :=
      (((hasDerivAt_id s).sub_const (x k)).smul_const c).add_const d
    rw [one_smul] at hlin
    exact hlin.congr_of_eventuallyEq hev_s
  have hd1 : HasDerivAt (discreteFundamental N M x lam) c t := hderiv_at t ht
  have hd_const : deriv (discreteFundamental N M x lam) =ᶠ[𝓝 t] fun _ ↦ c := by
    filter_upwards [hnhds] with s hs
    exact (hderiv_at s hs).deriv
  have hd2 : deriv (deriv (discreteFundamental N M x lam)) t = 0 := by
    rw [hd_const.deriv_eq, deriv_const]
  exact ⟨hd1, hd2⟩

private lemma discreteFundamental_hasDerivWithinAt_left
    {N : ℕ} {x : ℕ → ℝ} (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) {k : ℕ} (hkN : k ≤ N) :
    let l : ℕ → ℝ := fun m ↦ x (m + 1) - x m
    HasDerivWithinAt (discreteFundamental N M x lam)
      ((discretePhiDerivPoly M l (k + 1)).eval (algebraMap ℝ A lam))
      (Set.Iio (x (k + 1))) (x (k + 1)) := by
  intro l
  set cL : A := (discretePhiDerivPoly M l (k + 1)).eval (algebraMap ℝ A lam)
  set dL : A := (discretePhiPoly M l k).eval (algebraMap ℝ A lam)
  have hltL : x k < x (k + 1) := hx k hkN
  have heqL : discreteFundamental N M x lam =ᶠ[nhdsWithin (x (k + 1)) (Set.Iio (x (k + 1)))]
      fun s ↦ (s - x k) • cL + dL := by
    filter_upwards [Ioo_mem_nhdsLT hltL] with s hs
    exact discreteFundamental_eq_on_Icc hx M lam hkN ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hfxL : discreteFundamental N M x lam (x (k + 1)) = (x (k + 1) - x k) • cL + dL := by
    have hmem : x (k + 1) ∈ Set.Icc (x k) (x (k + 1)) := ⟨le_of_lt hltL, le_rfl⟩
    exact discreteFundamental_eq_on_Icc hx M lam hkN hmem
  have hlinL : HasDerivWithinAt (fun s ↦ (s - x k) • cL + dL) cL
      (Set.Iio (x (k + 1))) (x (k + 1)) := by
    have h1 : HasDerivAt (fun s ↦ (s - x k) • cL + dL) ((1 : ℝ) • cL) (x (k + 1)) :=
      (((hasDerivAt_id (x (k + 1))).sub_const (x k)).smul_const cL).add_const dL
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  exact hlinL.congr_of_eventuallyEq heqL hfxL

/-- Right- and left-derivatives at each interior jump node `x j` (`1 ≤ j ≤ N`) and the discrete
matrix string jump condition `Φ'(x_j+) - Φ'(x_j-) = λ M_j Φ(x_j)`. -/
theorem discreteFundamental_jump
    {N : ℕ} {x : ℕ → ℝ} (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    let l : ℕ → ℝ := fun k ↦ x (k + 1) - x k
    HasDerivWithinAt (discreteFundamental N M x lam)
      ((discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam)) (Set.Ioi (x j)) (x j) ∧
    HasDerivWithinAt (discreteFundamental N M x lam)
      ((discretePhiDerivPoly M l j).eval (algebraMap ℝ A lam)) (Set.Iio (x j)) (x j) ∧
    derivWithin (discreteFundamental N M x lam) (Set.Ioi (x j)) (x j) -
      derivWithin (discreteFundamental N M x lam) (Set.Iio (x j)) (x j) =
      lam • (M j * discreteFundamental N M x lam (x j)) := by
  intro l
  set cR : A := (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam)
  set dR : A := (discretePhiPoly M l j).eval (algebraMap ℝ A lam)
  have hltR : x j < x (j + 1) := hx j hjN
  have heqR : discreteFundamental N M x lam =ᶠ[nhdsWithin (x j) (Set.Ioi (x j))]
      fun s ↦ (s - x j) • cR + dR := by
    filter_upwards [Ioo_mem_nhdsGT hltR] with s hs
    exact discreteFundamental_eq_on_Icc hx M lam hjN ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hfxR : discreteFundamental N M x lam (x j) = (x j - x j) • cR + dR := by
    rw [sub_self, zero_smul, zero_add]
    exact discreteFundamental_at_node hx M lam (by omega)
  have hlinR : HasDerivWithinAt (fun s ↦ (s - x j) • cR + dR) cR (Set.Ioi (x j)) (x j) := by
    have h1 : HasDerivAt (fun s ↦ (s - x j) • cR + dR) ((1 : ℝ) • cR) (x j) :=
      (((hasDerivAt_id (x j)).sub_const (x j)).smul_const cR).add_const dR
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  have hdR : HasDerivWithinAt (discreteFundamental N M x lam) cR (Set.Ioi (x j)) (x j) :=
    hlinR.congr_of_eventuallyEq heqR hfxR
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hdL := discreteFundamental_hasDerivWithinAt_left hx M lam (k := k) (by omega)
  refine ⟨hdR, hdL, ?_⟩
  rw [hdR.derivWithin (uniqueDiffWithinAt_Ioi _), hdL.derivWithin (uniqueDiffWithinAt_Iio _),
    discreteFundamental_at_node hx M lam (by omega)]
  dsimp only [cR]
  rw [discretePhiDerivPoly_eval_succ, add_sub_cancel_left]

/-- Left-derivative `Φ'(1-, λ) = Φ'_{N+1}(λ)` at the right endpoint `x (N + 1) = 1`. -/
theorem discreteFundamental_leftDeriv_one
    {N : ℕ} {x : ℕ → ℝ} (hxN : x (N + 1) = 1) (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) :
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    HasDerivWithinAt (discreteFundamental N M x lam)
      ((discretePhiDerivPoly M l (N + 1)).eval (algebraMap ℝ A lam)) (Set.Iio 1) 1 ∧
      derivWithin (discreteFundamental N M x lam) (Set.Iio 1) 1 =
        (discretePhiDerivPoly M l (N + 1)).eval (algebraMap ℝ A lam) := by
  have hd := hxN ▸ discreteFundamental_hasDerivWithinAt_left hx M lam (k := N) le_rfl
  exact ⟨hd, hd.derivWithin (uniqueDiffWithinAt_Iio 1)⟩

end AnalyticProperties

end FundamentalMatrix

/-! ### Proposition 2.9: Polynomial Degrees and Unit Leading Coefficients -/

section DegreeTheory

/-- Polynomial degree bound and unit leading coefficient: for all `1 ≤ j ≤ N + 1`, both `Φ_j`
and `Φ'_j` have degree `j - 1` in `λ`, and their leading coefficients are units in `A`. -/
theorem discretePhi_natDegree {A : Type*} [Ring A] [Nontrivial A] [Algebra ℝ A]
    (N : ℕ) (M : ℕ → A) (l : ℕ → ℝ)
    (hl : ∀ j ≤ N, l j ≠ 0)
    (hM : ∀ j, 1 ≤ j → j ≤ N → IsUnit (M j)) :
    ∀ j, 1 ≤ j → j ≤ N + 1 →
      (discretePhiPoly M l j).natDegree = j - 1 ∧
      (discretePhiDerivPoly M l j).natDegree = j - 1 ∧
      IsUnit (discretePhiPoly M l j).leadingCoeff ∧
      IsUnit (discretePhiDerivPoly M l j).leadingCoeff := by
  have hstep : ∀ k ≤ N,
      (discretePhiPoly M l (k + 1)).natDegree = k ∧
      (discretePhiDerivPoly M l (k + 1)).natDegree = k ∧
      IsUnit (discretePhiPoly M l (k + 1)).leadingCoeff ∧
      IsUnit (discretePhiDerivPoly M l (k + 1)).leadingCoeff := by
    intro k hk
    induction k with
    | zero =>
      have hl0 : IsUnit (algebraMap ℝ A (l 0)) :=
        (Ne.isUnit (hl 0 (Nat.zero_le N))).map (algebraMap ℝ A)
      simp only [Nat.reduceAdd, discretePhiPoly_one, discretePhiDerivPoly_one,
        Polynomial.natDegree_C, Polynomial.natDegree_one, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_one, isUnit_one, and_true, true_and]
      exact hl0
    | succ k ih =>
      obtain ⟨hdegP, hdegD, huP, huD⟩ := ih (Nat.le_of_succ_le hk)
      have huM : IsUnit (M (k + 1)) := hM (k + 1) (Nat.le_add_left 1 k) hk
      have hul : IsUnit (algebraMap ℝ A (l (k + 1))) :=
        (Ne.isUnit (hl (k + 1) hk)).map (algebraMap ℝ A)
      let Q1 : Polynomial A := Polynomial.C (M (k + 1)) * discretePhiPoly M l (k + 1)
      have hdegQ1 : Q1.natDegree = k :=
        Polynomial.natDegree_C_mul_of_isUnit huM (discretePhiPoly M l (k + 1)) |>.trans hdegP
      have huQ1 : IsUnit Q1.leadingCoeff := by
        rw [Polynomial.leadingCoeff_C_mul_of_isUnit huM]
        exact huM.mul huP
      have hQ1_ne : Q1 ≠ 0 := by
        intro h0
        rw [h0, Polynomial.leadingCoeff_zero] at huQ1
        exact not_isUnit_zero huQ1
      let Q : Polynomial A := Polynomial.X * Q1
      have hQ_eq : Q = Q1 * Polynomial.X := (Polynomial.commute_X Q1).eq
      have hdegQ : Q.natDegree = k + 1 := by
        rw [hQ_eq, Polynomial.natDegree_mul_X hQ1_ne, hdegQ1]
      have huQ : IsUnit Q.leadingCoeff := by
        rw [hQ_eq, Polynomial.leadingCoeff_mul_X]
        exact huQ1
      have hltD : (discretePhiDerivPoly M l (k + 1)).natDegree < Q.natDegree := by
        rw [hdegD, hdegQ]
        exact Nat.lt_succ_self k
      have hdegD' : (discretePhiDerivPoly M l (k + 2)).natDegree = k + 1 := by
        change (discretePhiDerivPoly M l (k + 1) + Q).natDegree = k + 1
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hltD, hdegQ]
      have huD' : IsUnit (discretePhiDerivPoly M l (k + 2)).leadingCoeff := by
        change IsUnit (discretePhiDerivPoly M l (k + 1) + Q).leadingCoeff
        rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hltD)]
        exact huQ
      let R : Polynomial A :=
        Polynomial.C (algebraMap ℝ A (l (k + 1))) * discretePhiDerivPoly M l (k + 2)
      have hR_eq : l (k + 1) • discretePhiDerivPoly M l (k + 2) = R := by
        rw [Algebra.smul_def, Polynomial.algebraMap_apply]
      have hdegR : R.natDegree = k + 1 :=
        (Polynomial.natDegree_C_mul_of_isUnit hul (discretePhiDerivPoly M l (k + 2))).trans hdegD'
      have huR : IsUnit R.leadingCoeff := by
        rw [Polynomial.leadingCoeff_C_mul_of_isUnit hul]
        exact hul.mul huD'
      have hltP : (discretePhiPoly M l (k + 1)).natDegree < R.natDegree := by
        rw [hdegP, hdegR]
        exact Nat.lt_succ_self k
      have hdegP' : (discretePhiPoly M l (k + 2)).natDegree = k + 1 := by
        rw [discretePhiPoly_succ, hR_eq,
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hltP, hdegR]
      have huP' : IsUnit (discretePhiPoly M l (k + 2)).leadingCoeff := by
        rw [discretePhiPoly_succ, hR_eq,
          Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hltP)]
        exact huR
      exact ⟨hdegP', hdegD', huP', huD'⟩
  intro j hj1 hjN
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simpa using hstep k (by omega)

end DegreeTheory

/-! ### Proposition 2.10: Invertibility for Large Spectral Parameter `|λ|` -/

section LargeLambdaInvertibility

/-- In a complete normed `ℝ`-algebra `A`, any polynomial `P : Polynomial A` whose leading
coefficient is a unit evaluates to a unit at `algebraMap ℝ A lam` (equivalently
`P.eval₂ (RingHom.id A) (algebraMap ℝ A lam)`) for all sufficiently large `|lam|`. -/
theorem poly_isUnit_of_large {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (P : Polynomial A) (hP : IsUnit P.leadingCoeff) :
    ∃ R : ℝ, 0 < R ∧ ∀ lam : ℝ, R ≤ |lam| → IsUnit (P.eval (algebraMap ℝ A lam)) := by
  by_cases hsub : Subsingleton A
  · exact ⟨1, one_pos, fun lam _ ↦ isUnit_of_subsingleton _⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨u, hu⟩ := hP
  set n : ℕ := P.natDegree
  by_cases hn : n = 0
  · refine ⟨1, one_pos, fun lam _ ↦ ?_⟩
    have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    have hlc : P.coeff 0 = (u : A) := by
      rw [Polynomial.leadingCoeff] at hu
      change (u : A) = P.coeff n at hu
      rw [hn] at hu
      exact hu.symm
    rw [hP0, hlc, Polynomial.eval_C]
    exact u.isUnit
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let C : ℝ := ‖(u.inv : A)‖ * ∑ k ∈ Finset.range n, ‖P.coeff k‖
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨max 1 (C + 1), by positivity, fun lam hlam ↦ ?_⟩
  have h1_le : 1 ≤ |lam| := le_trans (le_max_left _ _) hlam
  have hC_lt : C < |lam| := by
    have hle : C + 1 ≤ |lam| := le_trans (le_max_right _ _) hlam
    linarith
  have hlam_ne : lam ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one h1_le)
  have habs_pos : 0 < |lam| := abs_pos.mpr hlam_ne
  let t : A := -(u.inv * ∑ k ∈ Finset.range n, ((lam ^ n)⁻¹ * lam ^ k) • P.coeff k)
  have ht_norm : ‖t‖ < 1 := by
    have hinv_le : |lam|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
    have hterm : ∀ k ∈ Finset.range n,
        ‖((lam ^ n)⁻¹ * lam ^ k) • P.coeff k‖ ≤ |lam|⁻¹ * ‖P.coeff k‖ := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_pow]
      have hpow_eq : (|lam| ^ n)⁻¹ * |lam| ^ k = (|lam|⁻¹) ^ (n - k) := by
        have hnk : n = (n - k) + k := (Nat.sub_add_cancel (le_of_lt hk_lt)).symm
        conv_lhs => rw [hnk, pow_add, mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero k habs_pos.ne'), mul_one, ← inv_pow]
      rw [hpow_eq]
      have hpow_le : (|lam|⁻¹) ^ (n - k) ≤ |lam|⁻¹ := by
        simpa using pow_le_pow_of_le_one (inv_nonneg.mpr habs_pos.le) hinv_le
          (Nat.sub_pos_of_lt hk_lt)
      exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    calc
      ‖t‖ = ‖u.inv * ∑ k ∈ Finset.range n, ((lam ^ n)⁻¹ * lam ^ k) • P.coeff k‖ :=
        norm_neg _
      _ ≤ ‖u.inv‖ * ‖∑ k ∈ Finset.range n, ((lam ^ n)⁻¹ * lam ^ k) • P.coeff k‖ :=
        norm_mul_le _ _
      _ ≤ ‖u.inv‖ * ∑ k ∈ Finset.range n, ‖((lam ^ n)⁻¹ * lam ^ k) • P.coeff k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖u.inv‖ * ∑ k ∈ Finset.range n, |lam|⁻¹ * ‖P.coeff k‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg _)
      _ = |lam|⁻¹ * C := by
        rw [← Finset.mul_sum]
        ring
      _ < 1 := by
        rw [inv_mul_lt_one₀ habs_pos]
        exact hC_lt
  have hdecomp :
      P.eval (algebraMap ℝ A lam) = ((lam ^ n) • (u : A)) * (1 - t) := by
    have heval : P.eval (algebraMap ℝ A lam) =
        ∑ k ∈ Finset.range (n + 1), (lam ^ k) • P.coeff k := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def]
    rw [heval, Finset.sum_range_succ, add_comm]
    have hlead : (lam ^ n) • P.coeff n = (lam ^ n) • (u : A) := by
      rw [← Polynomial.leadingCoeff, ← hu]
    have hlow : ∑ k ∈ Finset.range n, (lam ^ k) • P.coeff k =
        ((lam ^ n) • (u : A)) * (-t) := by
      dsimp only [t]
      rw [neg_neg, Algebra.smul_mul_assoc, ← mul_assoc, u.val_inv, one_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hlam_ne), one_mul]
    rw [hlead, hlow, mul_neg, ← sub_eq_add_neg, mul_sub, mul_one]
  rw [hdecomp]
  have hu_pow : IsUnit ((lam ^ n) • (u : A)) := by
    rw [Algebra.smul_def]
    exact ((Ne.isUnit (pow_ne_zero n hlam_ne)).map (algebraMap ℝ A)).mul u.isUnit
  exact hu_pow.mul (Units.oneSub t ht_norm).isUnit

/-- Simultaneous invertibility of `Φ_j(λ)` and `Φ'_j(λ)` in `A` for all `1 ≤ j ≤ N + 1` and all
sufficiently large `|λ|`. -/
theorem discretePhi_isUnit_large {A : Type*} [NormedRing A] [Nontrivial A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (N : ℕ) (M : ℕ → A) (l : ℕ → ℝ)
    (hl : ∀ j ≤ N, l j ≠ 0)
    (hM : ∀ j, 1 ≤ j → j ≤ N → IsUnit (M j)) :
    ∃ R : ℝ, 0 < R ∧ ∀ lam : ℝ, R ≤ |lam| → ∀ j, 1 ≤ j → j ≤ N + 1 →
      IsUnit ((discretePhiPoly M l j).eval (algebraMap ℝ A lam)) ∧
      IsUnit ((discretePhiDerivPoly M l j).eval (algebraMap ℝ A lam)) := by
  have hdeg := discretePhi_natDegree N M l hl hM
  have hex : ∀ j ∈ Finset.Icc 1 (N + 1), ∃ Rj : ℝ, 0 < Rj ∧
      ∀ lam : ℝ, Rj ≤ |lam| →
        IsUnit ((discretePhiPoly M l j).eval (algebraMap ℝ A lam)) ∧
        IsUnit ((discretePhiDerivPoly M l j).eval (algebraMap ℝ A lam)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨_, _, huP, huD⟩ := hdeg j hj.1 hj.2
    obtain ⟨R1, hR1_pos, hR1⟩ := poly_isUnit_of_large (discretePhiPoly M l j) huP
    obtain ⟨R2, hR2_pos, hR2⟩ := poly_isUnit_of_large (discretePhiDerivPoly M l j) huD
    refine ⟨max R1 R2, lt_of_lt_of_le hR1_pos (le_max_left _ _), fun lam hlam ↦ ?_⟩
    exact ⟨hR1 lam (le_trans (le_max_left _ _) hlam), hR2 lam (le_trans (le_max_right _ _) hlam)⟩
  choose Rj hRj_pos hRj using hex
  let R : ℝ := 1 + (Finset.Icc 1 (N + 1)).attach.sum fun j ↦ Rj j.1 j.2
  have hsum_nonneg : 0 ≤ (Finset.Icc 1 (N + 1)).attach.sum fun j ↦ Rj j.1 j.2 :=
    Finset.sum_nonneg fun j _ ↦ le_of_lt (hRj_pos j.1 j.2)
  refine ⟨R, by linarith, fun lam hlam j hj1 hjN ↦ ?_⟩
  have hj : j ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨hj1, hjN⟩
  have hle : Rj j hj ≤ R := by
    have hsingle : Rj j hj ≤ (Finset.Icc 1 (N + 1)).attach.sum fun i ↦ Rj i.1 i.2 :=
      Finset.single_le_sum (f := fun i : {x // x ∈ Finset.Icc 1 (N + 1)} ↦ Rj i.1 i.2)
        (fun i _ ↦ le_of_lt (hRj_pos i.1 i.2)) (Finset.mem_attach _ ⟨j, hj⟩)
    linarith
  exact hRj j hj lam (le_trans hle hlam)

end LargeLambdaInvertibility

/-! ### Proposition 2.11: Transfer-Matrix Product Formula -/

section TransferMatrix

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- One-step `2 × 2` polynomial transfer matrix `T_k(λ)` for the discrete string recurrence. -/
noncomputable def discreteTransferMatrix (M : ℕ → A) (l : ℕ → ℝ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) (Polynomial A) :=
  Matrix.of ![![1 + l k • (Polynomial.X * Polynomial.C (M k)),
    Polynomial.C (algebraMap ℝ A (l k))],
    ![Polynomial.X * Polynomial.C (M k), 1]]

/-- Upper-lower triangular factorization of `discreteTransferMatrix M l k`. -/
theorem discreteTransferMatrix_eq_mul (M : ℕ → A) (l : ℕ → ℝ) (k : ℕ) :
    discreteTransferMatrix M l k =
      Matrix.of ![![(1 : Polynomial A), Polynomial.C (algebraMap ℝ A (l k))], ![0, 1]] *
        Matrix.of ![![(1 : Polynomial A), 0], ![Polynomial.X * Polynomial.C (M k), 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [discreteTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def]

/-- One-step vector recurrence `T_k *ᵥ ![Φ_k, Φ'_k] = ![Φ_{k+1}, Φ'_{k+1}]`. -/
theorem discreteTransferMatrix_mulVec (M : ℕ → A) (l : ℕ → ℝ) (k : ℕ) :
    discreteTransferMatrix M l k *ᵥ ![discretePhiPoly M l k, discretePhiDerivPoly M l k] =
      ![discretePhiPoly M l (k + 1), discretePhiDerivPoly M l (k + 1)] := by
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [discreteTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, discretePhiPoly_succ,
      discretePhiDerivPoly_succ]
    rw [add_mul, one_mul, Algebra.smul_mul_assoc, mul_assoc, ← Polynomial.algebraMap_apply,
      ← Algebra.smul_def, smul_add]
    abel
  · simp only [discreteTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, discretePhiDerivPoly_succ]
    rw [one_mul, mul_assoc, add_comm]

/-- Iterated `2 × 2` transfer-matrix product formula
`![Φ_{j+1}, Φ'_{j+1}] = (List.ofFn fun k : Fin (j + 1) ↦ T_{j - k}).prod *ᵥ ![0, 1]`. -/
theorem discretePhi_eq_prod_transfer (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) :
    ![discretePhiPoly M l (j + 1), discretePhiDerivPoly M l (j + 1)] =
      (List.ofFn fun k : Fin (j + 1) ↦ discreteTransferMatrix M l (j - k.1)).prod *ᵥ ![0, 1] := by
  induction j with
  | zero =>
    simpa using (discreteTransferMatrix_mulVec M l 0).symm
  | succ j ih =>
    have hprod :
        (List.ofFn fun k : Fin (j + 2) ↦ discreteTransferMatrix M l (j + 1 - k.1)).prod =
          discreteTransferMatrix M l (j + 1) *
            (List.ofFn fun k : Fin (j + 1) ↦ discreteTransferMatrix M l (j - k.1)).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ]
    rw [hprod, ← Matrix.mulVec_mulVec, ← ih, discreteTransferMatrix_mulVec]

/-- Ordered transfer-matrix product formula expressed via `Fin.foldr`. -/
theorem discretePhi_eq_foldr_transfer (M : ℕ → A) (l : ℕ → ℝ) (j : ℕ) :
    ![discretePhiPoly M l (j + 1), discretePhiDerivPoly M l (j + 1)] =
      (Fin.foldr (j + 1) (fun k acc ↦ discreteTransferMatrix M l (j - k.1) * acc) 1) *ᵥ
        ![0, 1] := by
  induction j with
  | zero =>
    simpa [Fin.foldr_succ] using (discreteTransferMatrix_mulVec M l 0).symm
  | succ j ih =>
    have hfold :
        Fin.foldr (j + 2) (fun k acc ↦ discreteTransferMatrix M l (j + 1 - k.1) * acc) 1 =
          discreteTransferMatrix M l (j + 1) *
            Fin.foldr (j + 1) (fun k acc ↦ discreteTransferMatrix M l (j - k.1) * acc) 1 := by
      rw [Fin.foldr_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ]
    rw [hfold, ← Matrix.mulVec_mulVec, ← ih, discreteTransferMatrix_mulVec]

/-- Evaluated `2 × 2` transfer matrix `T_k(lam)` in `Matrix (Fin 2) (Fin 2) A`. -/
noncomputable def discreteTransferMatrixEval (M : ℕ → A) (l : ℕ → ℝ) (lam : ℝ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) A :=
  Matrix.of ![![1 + (lam * l k) • M k, algebraMap ℝ A (l k)], ![lam • M k, 1]]

/-- Simplification of the initial evaluated transfer matrix when `M 0 = 0`. -/
@[simp]
lemma discreteTransferMatrixEval_zero_weight {M : ℕ → A} (hM0 : M 0 = 0) (l : ℕ → ℝ) (lam : ℝ) :
    discreteTransferMatrixEval M l lam 0 =
      Matrix.of ![![1, algebraMap ℝ A (l 0)], ![0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [discreteTransferMatrixEval, hM0]

/-- Evaluated transfer-matrix product formula at `lam : ℝ`. -/
theorem discretePhiEval_eq_prod_transfer (M : ℕ → A) (l : ℕ → ℝ) (lam : ℝ) (j : ℕ) :
    ![(discretePhiPoly M l (j + 1)).eval (algebraMap ℝ A lam),
      (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam)] =
      (List.ofFn fun k : Fin (j + 1) ↦
        discreteTransferMatrixEval M l lam (j - k.1)).prod *ᵥ ![0, 1] := by
  let φ : Polynomial A →+* A := evalRealHom lam
  have hmap : ∀ k, (discreteTransferMatrix M l k).map φ = discreteTransferMatrixEval M l lam k := by
    intro k
    ext i j
    fin_cases i <;> fin_cases j
    · dsimp [discreteTransferMatrix, discreteTransferMatrixEval, φ, evalRealHom_apply]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.algebraMap_apply,
        eval_algebraMap_mul, Polynomial.eval_X, Polynomial.eval_C, Algebra.smul_def]
      rw [← mul_assoc, ← map_mul, mul_comm (l k) lam]
    · simp [discreteTransferMatrix, discreteTransferMatrixEval, φ, evalRealHom_apply]
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.map_apply,
        discreteTransferMatrix, discreteTransferMatrixEval, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, φ, evalRealHom_apply, eval_algebraMap_mul,
        Polynomial.eval_X, Polynomial.eval_C, Algebra.smul_def, Algebra.commutes]
    · simp [discreteTransferMatrix, discreteTransferMatrixEval, φ, evalRealHom_apply]
  have hprod :
      ((List.ofFn fun k : Fin (j + 1) ↦ discreteTransferMatrix M l (j - k.1)).prod).map φ =
        (List.ofFn fun k : Fin (j + 1) ↦ discreteTransferMatrixEval M l lam (j - k.1)).prod := by
    change (RingHom.mapMatrix φ)
      (List.ofFn fun k : Fin (j + 1) ↦ discreteTransferMatrix M l (j - k.1)).prod = _
    rw [map_list_prod, List.map_ofFn]
    exact congrArg (List.prod ∘ List.ofFn) (funext fun k ↦ hmap (j - k.1))
  have hvec := congrArg (fun v : Fin 2 → Polynomial A ↦ fun i ↦ φ (v i))
    (discretePhi_eq_prod_transfer M l j)
  have hmulvec : ∀ (T : Matrix (Fin 2) (Fin 2) (Polynomial A)) (v : Fin 2 → Polynomial A),
      (fun i ↦ φ ((T *ᵥ v) i)) = T.map φ *ᵥ (fun i ↦ φ (v i)) := by
    intro T v
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h01 : (fun i : Fin 2 ↦ φ (![0, 1] i)) = ![0, 1] := by
    ext i
    fin_cases i <;> simp
  have hLHS :
      (fun i : Fin 2 ↦ φ (![discretePhiPoly M l (j + 1), discretePhiDerivPoly M l (j + 1)] i)) =
        ![(discretePhiPoly M l (j + 1)).eval (algebraMap ℝ A lam),
          (discretePhiDerivPoly M l (j + 1)).eval (algebraMap ℝ A lam)] := by
    ext i
    fin_cases i <;> rfl
  rw [hmulvec, hprod, h01, hLHS] at hvec
  exact hvec

end TransferMatrix

/-! ### Theorem 2.12: Stieltjes Continued Fraction Expansion of the Weyl Function -/

section ContinuedFraction

/-- Finite Stieltjes continued fraction in an associative `ℝ`-algebra `A`:
`CF(n) = (λ l_n + (M_n + (λ l_{n-1} + ... + (λ l_0)⁻¹)⁻¹)⁻¹)⁻¹`, using `Ring.inverse` for unit
inversion in `A`. -/
noncomputable def stieltjesCF {A : Type*} [Ring A] [Algebra ℝ A]
    (M : ℕ → A) (l : ℕ → ℝ) (lam : ℝ) : ℕ → A
  | 0 => Ring.inverse (algebraMap ℝ A (lam * l 0))
  | n + 1 =>
    Ring.inverse
      (algebraMap ℝ A (lam * l (n + 1)) + Ring.inverse (M (n + 1) + stieltjesCF M l lam n))

/-- Base step `stieltjesCF M l lam 0 = Ring.inverse (algebraMap ℝ A (lam * l 0))`. -/
@[simp]
lemma stieltjesCF_zero {A : Type*} [Ring A] [Algebra ℝ A]
    (M : ℕ → A) (l : ℕ → ℝ) (lam : ℝ) :
    stieltjesCF M l lam 0 = Ring.inverse (algebraMap ℝ A (lam * l 0)) :=
  rfl

/-- Recursive step of `stieltjesCF` at depth `n + 1`. -/
@[simp]
lemma stieltjesCF_succ {A : Type*} [Ring A] [Algebra ℝ A]
    (M : ℕ → A) (l : ℕ → ℝ) (lam : ℝ) (n : ℕ) :
    stieltjesCF M l lam (n + 1) =
      Ring.inverse
        (algebraMap ℝ A (lam * l (n + 1)) + Ring.inverse (M (n + 1) + stieltjesCF M l lam n)) :=
  rfl

/-- Matrix-valued Weyl function `W_n(λ) = λ⁻¹ Φ'_{n+1}(λ) Φ_{n+1}(λ)⁻¹` of the discrete matrix
string. -/
noncomputable def weylFunction {A : Type*} [Ring A] [Algebra ℝ A]
    (M : ℕ → A) (l : ℕ → ℝ) (n : ℕ) (lam : ℝ) : A :=
  lam⁻¹ • ((discretePhiDerivPoly M l (n + 1)).eval (algebraMap ℝ A lam) *
    Ring.inverse ((discretePhiPoly M l (n + 1)).eval (algebraMap ℝ A lam)))

/-- Defining formula for `weylFunction M l n lam`. -/
@[simp]
lemma weylFunction_def {A : Type*} [Ring A] [Algebra ℝ A]
    (M : ℕ → A) (l : ℕ → ℝ) (n : ℕ) (lam : ℝ) :
    weylFunction M l n lam =
      lam⁻¹ • ((discretePhiDerivPoly M l (n + 1)).eval (algebraMap ℝ A lam) *
        Ring.inverse ((discretePhiPoly M l (n + 1)).eval (algebraMap ℝ A lam))) :=
  rfl

/-- Boundary-value expression for `weylFunction M l N lam` in terms of `discreteFundamental` at
`x = 1`. -/
theorem discreteFundamental_weylFunction_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {N : ℕ} {x : ℕ → ℝ} (hxN : x (N + 1) = 1) (hx : ∀ j ≤ N, x j < x (j + 1))
    (M : ℕ → A) (lam : ℝ) :
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    lam⁻¹ • (derivWithin (discreteFundamental N M x lam) (Set.Iio 1) 1 *
      Ring.inverse (discreteFundamental N M x lam 1)) =
      weylFunction M l N lam := by
  intro l
  rw [← hxN, discreteFundamental_at_node hx M lam le_rfl, hxN,
    (discreteFundamental_leftDeriv_one hxN hx M lam).2]
  rfl

/-- Pointwise unit Stieltjes continued-fraction expansion: whenever `λ ≠ 0` and
`Φ_1(λ), ..., Φ_{n+1}(λ)` and `Φ'_1(λ), ..., Φ'_{n+1}(λ)` are invertible in `A`, the Weyl
function `λ⁻¹ • (Φ'_{n+1}(λ) * Ring.inverse (Φ_{n+1}(λ)))` equals `stieltjesCF M l lam n`. -/
theorem weylFunction_eq_stieltjesCF {A : Type*} [Ring A] [Algebra ℝ A]
    (M : ℕ → A) (l : ℕ → ℝ) (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ)
    (hunit : ∀ j, 1 ≤ j → j ≤ n + 1 →
      IsUnit ((discretePhiPoly M l j).eval (algebraMap ℝ A lam)) ∧
      IsUnit ((discretePhiDerivPoly M l j).eval (algebraMap ℝ A lam))) :
    lam⁻¹ • ((discretePhiDerivPoly M l (n + 1)).eval (algebraMap ℝ A lam) *
      Ring.inverse ((discretePhiPoly M l (n + 1)).eval (algebraMap ℝ A lam))) =
      stieltjesCF M l lam n := by
  let c : Aˣ := Units.map (algebraMap ℝ A).toMonoidHom (Units.mk0 lam hlam)
  have hc_val : (c : A) = algebraMap ℝ A lam := rfl
  have hc_inv : (c.inv : A) = algebraMap ℝ A lam⁻¹ := rfl
  induction n with
  | zero =>
    obtain ⟨u₀, hu₀⟩ := (hunit 1 le_rfl le_rfl).1
    have hphi1 : (discretePhiPoly M l 1).eval (algebraMap ℝ A lam) = (u₀ : A) := by
      simpa using hu₀.symm
    have hphi'1 : (discretePhiDerivPoly M l 1).eval (algebraMap ℝ A lam) = 1 := by
      simp
    have hprod : ((c * u₀ : Aˣ) : A) = algebraMap ℝ A (lam * l 0) := by
      rw [Units.val_mul, hc_val, ← hphi1]
      simp only [discretePhiPoly_one, Polynomial.eval_C, ← map_mul]
    rw [stieltjesCF_zero, ← hprod, Ring.inverse_unit, mul_inv_rev, Units.val_mul,
      hphi'1, one_mul, hphi1, Ring.inverse_unit, Algebra.smul_def]
    change algebraMap ℝ A lam⁻¹ * (u₀.inv : A) = (u₀.inv : A) * (c.inv : A)
    rw [hc_inv, ← Algebra.commutes]
  | succ n ih =>
    have ih' := ih fun j hj1 hjN ↦ hunit j hj1 (by omega)
    obtain ⟨u₁, hu₁⟩ := (hunit (n + 1) (by omega) (by omega)).1
    obtain ⟨v₁, hv₁⟩ := (hunit (n + 1) (by omega) (by omega)).2
    obtain ⟨u₂, hu₂⟩ := (hunit (n + 2) (by omega) le_rfl).1
    obtain ⟨v₂, hv₂⟩ := (hunit (n + 2) (by omega) le_rfl).2
    have hW_eq : stieltjesCF M l lam n = (c.inv : A) * (v₁ : A) * (u₁.inv : A) := by
      rw [← ih', ← hu₁, ← hv₁, Ring.inverse_unit, Algebra.smul_def, hc_inv, mul_assoc]
      rfl
    let w : Aˣ := c * u₁ * v₂⁻¹
    have hw_inv : (w.inv : A) = M (n + 1) + stieltjesCF M l lam n := by
      have hv₂_rec : (v₂ : A) = (v₁ : A) + (c : A) * M (n + 1) * (u₁ : A) := by
        rw [hv₂, hv₁, hu₁, discretePhiDerivPoly_eval_succ, Algebra.smul_def, hc_val, mul_assoc]
      calc
        (w.inv : A) = (v₂ : A) * (u₁.inv : A) * (c.inv : A) := by
          change ((w⁻¹ : Aˣ) : A) = _
          simp only [w, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
          rfl
        _ = (c.inv : A) * ((v₂ : A) * (u₁.inv : A)) := by
          rw [hc_inv, ← Algebra.commutes]
        _ = (c.inv : A) * (((v₁ : A) + (c : A) * M (n + 1) * (u₁ : A)) * (u₁.inv : A)) := by
          rw [hv₂_rec]
        _ = (c.inv : A) * (v₁ : A) * (u₁.inv : A) +
            ((c.inv : A) * (c : A)) * M (n + 1) * ((u₁ : A) * (u₁.inv : A)) := by
          noncomm_ring
        _ = stieltjesCF M l lam n + 1 * M (n + 1) * 1 := by
          rw [← hW_eq, c.inv_val, u₁.val_inv]
        _ = M (n + 1) + stieltjesCF M l lam n := by
          rw [one_mul, mul_one, add_comm]
    have hCF_inner : Ring.inverse (M (n + 1) + stieltjesCF M l lam n) =
        (c : A) * (u₁ : A) * (v₂.inv : A) := by
      rw [← hw_inv]
      change Ring.inverse ((w⁻¹ : Aˣ) : A) = _
      rw [Ring.inverse_unit, inv_inv]
      simp [w, mul_assoc]
    let z : Aˣ := c⁻¹ * v₂ * u₂⁻¹
    have hz_inv : (z.inv : A) =
        algebraMap ℝ A (lam * l (n + 1)) + Ring.inverse (M (n + 1) + stieltjesCF M l lam n) := by
      have hu₂_rec : (u₂ : A) = (u₁ : A) + algebraMap ℝ A (l (n + 1)) * (v₂ : A) := by
        rw [hu₂, hu₁, hv₂, discretePhiPoly_eval_succ, Algebra.smul_def]
      calc
        (z.inv : A) = (u₂ : A) * (v₂.inv : A) * (c : A) := by
          change ((z⁻¹ : Aˣ) : A) = _
          simp only [z, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
          rfl
        _ = (c : A) * ((u₂ : A) * (v₂.inv : A)) := by
          rw [hc_val, ← Algebra.commutes]
        _ = (c : A) * (((u₁ : A) + algebraMap ℝ A (l (n + 1)) * (v₂ : A)) * (v₂.inv : A)) := by
          rw [hu₂_rec]
        _ = (c : A) * (u₁ : A) * (v₂.inv : A) +
            (c : A) * algebraMap ℝ A (l (n + 1)) * ((v₂ : A) * (v₂.inv : A)) := by
          noncomm_ring
        _ = Ring.inverse (M (n + 1) + stieltjesCF M l lam n) +
            algebraMap ℝ A (lam * l (n + 1)) * 1 := by
          rw [← hCF_inner, v₂.val_inv, hc_val, ← map_mul]
        _ = algebraMap ℝ A (lam * l (n + 1)) +
            Ring.inverse (M (n + 1) + stieltjesCF M l lam n) := by
          rw [mul_one, add_comm]
    rw [stieltjesCF_succ, ← hz_inv]
    change _ = Ring.inverse ((z⁻¹ : Aˣ) : A)
    rw [Ring.inverse_unit, inv_inv, ← hu₂, ← hv₂, Ring.inverse_unit, Algebra.smul_def, ← hc_inv]
    simp [z, mul_assoc]

/-- Large-`λ` Stieltjes continued-fraction expansion: in a complete normed `ℝ`-algebra `A`,
whenever `l j ≠ 0` for `j ≤ N` and `IsUnit (M j)` for `1 ≤ j ≤ N`, there exists `R > 0` such
that for all `|λ| ≥ R` and all `n ≤ N`, `weylFunction M l n lam = stieltjesCF M l lam n`. -/
theorem weylFunction_eq_stieltjesCF_large {A : Type*} [NormedRing A] [Nontrivial A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (N : ℕ) (M : ℕ → A) (l : ℕ → ℝ)
    (hl : ∀ j ≤ N, l j ≠ 0)
    (hM : ∀ j, 1 ≤ j → j ≤ N → IsUnit (M j)) :
    ∃ R : ℝ, 0 < R ∧ ∀ lam : ℝ, R ≤ |lam| → ∀ n ≤ N,
      lam⁻¹ • ((discretePhiDerivPoly M l (n + 1)).eval (algebraMap ℝ A lam) *
        Ring.inverse ((discretePhiPoly M l (n + 1)).eval (algebraMap ℝ A lam))) =
        stieltjesCF M l lam n := by
  obtain ⟨R, hR_pos, hunit⟩ := discretePhi_isUnit_large N M l hl hM
  refine ⟨R, hR_pos, fun lam hlam n hn ↦ ?_⟩
  have hlam_ne : lam ≠ 0 := abs_pos.mp (lt_of_lt_of_le hR_pos hlam)
  exact weylFunction_eq_stieltjesCF M l lam hlam_ne n
    fun j hj1 hjN ↦ hunit lam hlam j hj1 (by omega)

end ContinuedFraction

/-! ### Clifford Algebra Instantiation and Benchmark Example -/

section CliffordInstantiation

/-- A Clifford vector `ι Q v` with nonvanishing quadratic form `Q v ≠ 0` is a unit in
`CliffordAlgebra Q`. -/
theorem clifford_ι_isUnit_of_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (Q : QuadraticForm ℝ W) {v : W} (hv : Q v ≠ 0) :
    IsUnit (CliffordAlgebra.ι Q v) := by
  refine ⟨⟨CliffordAlgebra.ι Q v, (Q v)⁻¹ • CliffordAlgebra.ι Q v, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, CliffordAlgebra.ι_sq_scalar, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hv, map_one]
  · rw [Algebra.smul_mul_assoc, CliffordAlgebra.ι_sq_scalar, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hv, map_one]

/-- Clifford-valued Weyl continued-fraction expansion: for a discrete Clifford measure
`M = ∑_{j=1}^N (ι Q v_j) δ_{x_j}` on `[-1, 1]` with `-1 = x_0 < x_1 < ... < x_N < x_{N+1} = 1`
and `Q (v_j) ≠ 0` for `1 ≤ j ≤ N`, the Clifford-valued Weyl function admits the Stieltjes
continued fraction expansion for all sufficiently large `|λ|`. -/
theorem clifford_weylFunction_eq_stieltjesCF {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W) (N : ℕ)
    (v : ℕ → W) (hv : ∀ j, 1 ≤ j → j ≤ N → Q (v j) ≠ 0)
    (x : ℕ → ℝ) (hx : ∀ j ≤ N, x j < x (j + 1)) :
    let M : ℕ → CliffordAlgebra Q := fun j ↦ if j = 0 then 0 else CliffordAlgebra.ι Q (v j)
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    ∃ R : ℝ, 0 < R ∧ ∀ lam : ℝ, R ≤ |lam| →
      weylFunction M l N lam = stieltjesCF M l lam N := by
  intro M l
  have hl : ∀ j ≤ N, l j ≠ 0 := fun j hj ↦ sub_ne_zero.mpr (ne_of_gt (hx j hj))
  have hM : ∀ j, 1 ≤ j → j ≤ N → IsUnit (M j) := by
    intro j hj1 hjN
    have hj0 : j ≠ 0 := by omega
    simp only [M, hj0, ↓reduceIte]
    exact clifford_ι_isUnit_of_ne_zero Q (hv j hj1 hjN)
  obtain ⟨R, hR_pos, hcf⟩ := weylFunction_eq_stieltjesCF_large N M l hl hM
  exact ⟨R, hR_pos, fun lam hlam ↦ hcf lam hlam N le_rfl⟩

/-- Non-vacuous benchmark instantiation on the 2-atom discrete Minkowski Clifford string (`N = 2`,
`W = ℝ²` with `minkowskiBilin` signature `(+, -)`, jump points `-1 < -1/3 < 1/3 < 1`, and
anisotropic Clifford vector weights `M_1 = ι(2 e_1 + e_2)`, `M_2 = ι(e_1 + 2 e_2)`). -/
theorem minkowski_two_atom_weylFunction :
    let Q := minkowskiBilin.toQuadraticMap
    let x : ℕ → ℝ := fun j ↦ match j with
      | 0 => -1
      | 1 => -1 / 3
      | 2 => 1 / 3
      | _ => 1
    let v : ℕ → (Fin 2 → ℝ) := fun j ↦ match j with
      | 1 => ![2, 1]
      | 2 => ![1, 2]
      | _ => 0
    let M : ℕ → CliffordAlgebra Q := fun j ↦ if j = 0 then 0 else CliffordAlgebra.ι Q (v j)
    let l : ℕ → ℝ := fun j ↦ x (j + 1) - x j
    (∀ lam : ℝ, discreteFundamental 2 M x lam (-1) = 0 ∧
      derivWithin (discreteFundamental 2 M x lam) (Set.Ioi (-1)) (-1) = 1 ∧
      derivWithin (discreteFundamental 2 M x lam) (Set.Ioi (x 1)) (x 1) -
        derivWithin (discreteFundamental 2 M x lam) (Set.Iio (x 1)) (x 1) =
        lam • (M 1 * discreteFundamental 2 M x lam (x 1))) ∧
    ∃ R : ℝ, 0 < R ∧ ∀ lam : ℝ, R ≤ |lam| →
      weylFunction M l 2 lam = stieltjesCF M l lam 2 := by
  intro Q x v M l
  have hx0 : x 0 = -1 := rfl
  have hx : ∀ j ≤ 2, x j < x (j + 1) := by
    intro j hj
    rcases j with _ | _ | _ | j
    · norm_num [x]
    · norm_num [x]
    · norm_num [x]
    · omega
  have hv : ∀ j, 1 ≤ j → j ≤ 2 → Q (v j) ≠ 0 := by
    intro j hj1 hj2
    rcases j with _ | _ | _ | j
    · omega
    · simp only [Q, v, LinearMap.BilinMap.toQuadraticMap_apply, minkowskiBilin_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [Q, v, LinearMap.BilinMap.toQuadraticMap_apply, minkowskiBilin_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · omega
  refine ⟨fun lam ↦ ⟨discreteFundamental_neg_one hx0 hx M lam,
    (discreteFundamental_hasDerivWithinAt_neg_one hx0 hx M lam).2,
    (discreteFundamental_jump hx M lam (j := 1) le_rfl (by omega)).2.2⟩, ?_⟩
  exact clifford_weylFunction_eq_stieltjesCF Q 2 v hv x hx

end CliffordInstantiation

end Papers.arxiv_2509_14639
