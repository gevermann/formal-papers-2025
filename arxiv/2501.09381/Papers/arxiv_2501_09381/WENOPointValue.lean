module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Point-Value WENO-$2r$ Interpolation as a Non-Linear Partition of Unity Method

Section 4 (`\label{weno}`) of Ramón, Ruiz-Álvarez, and Yáñez, "Non-linear Partition of Unity
method" (`arXiv:2501.09381v1`): univariate point-value WENO-$2r$ interpolation at arbitrary
stencil half-width $r \ge 1$ formulated as a partition-of-unity method on uniform grids
$x_k = a + k h$, $h = (b - a) / J$.

## Main declarations

* `Papers.«arxiv-2501.09381».wenoGridStep`, `wenoGridNode`, `wenoGridStep_pos`,
  `wenoGridNode_strictMono`, `wenoFullStencil`, `card_wenoFullStencil`, `wenoSubStencil`,
  `card_wenoSubStencil`, `biUnion_wenoSubStencil`, `wenoSubInterval`, `Icc_subset_wenoSubInterval`.
* `Papers.«arxiv-2501.09381».wenoFullLagrangePoly`, `wenoFullInterp`, `wenoSubLagrangePoly`,
  `wenoSubInterp`, `wenoFullInterp_node`, `wenoSubInterp_node`, `wenoFullInterp_eval_poly`,
  `wenoSubInterp_eval_poly`.
* `Papers.«arxiv-2501.09381».wenoPointOptWeightPoly`, `wenoPointOptWeight`,
  `wenoFullInterp_eq_sum_wenoPointOptWeight`, `sum_wenoPointOptWeight_eq_one`,
  `wenoPointOptWeight_pos_of_mem_Icc`, `wenoPointOptWeight_pos_of_mem_Ioo`,
  `wenoPointOptWeight_one`, `wenoPointOptWeight_two_zero`, `wenoPointOptWeight_two_one`,
  `contDiff_wenoPointOptWeight`.
* `Papers.«arxiv-2501.09381».wenoPointAlpha`, `wenoPointNonlinearWeight`, `wenoPointOperator`,
  `wenoPointNonlinearWeight_pos_of_mem_Icc`, `sum_wenoPointNonlinearWeight_eq_one`,
  `wenoPointOperator_eval_poly`, `wenoPointOperator_eq_wenoFullInterp_of_const`,
  `wenoPointNonlinearWeight_le_contaminated`.

## Source correspondence

* Section 4 (`\label{weno}`), lines 291–295: `wenoGridStep`, `wenoGridNode`, `wenoFullStencil`,
  `wenoSubStencil`, `wenoSubInterval`, `wenoFullLagrangePoly`, `wenoFullInterp`,
  `wenoSubLagrangePoly`, `wenoSubInterp`, `wenoPointOptWeightPoly`, `wenoPointOptWeight`,
  `wenoFullInterp_eq_sum_wenoPointOptWeight`, `sum_wenoPointOptWeight_eq_one`,
  `wenoPointOptWeight_pos_of_mem_Icc`, `wenoPointOptWeight_pos_of_mem_Ioo`.
* Section 4 (`\label{weno}`), lines 295–306, Equations (6) and `\eqref{Wjs}`: `wenoPointAlpha`,
  `wenoPointNonlinearWeight`, `wenoPointOperator`, `wenoPointNonlinearWeight_pos_of_mem_Icc`,
  `sum_wenoPointNonlinearWeight_eq_one`, `wenoPointOperator_eval_poly`,
  `wenoPointOperator_eq_wenoFullInterp_of_const`, `wenoPointNonlinearWeight_le_contaminated`.

-/

public section

open scoped Polynomial

namespace Papers.arxiv_2501_09381

/-! ### 1. Uniform Interval Partition, Grid Nodes, and WENO-$2r$ Stencils -/
section UniformGridAndStencils
/-- Uniform grid step size $h = (b - a) / J$ partitioning $[a, b]$ into $J$ subintervals. -/
noncomputable def wenoGridStep (a b : ℝ) (J : ℕ) : ℝ := (b - a) / (J : ℝ)
theorem wenoGridStep_def (a b : ℝ) (J : ℕ) : wenoGridStep a b J = (b - a) / (J : ℝ) := by rfl

/-- Uniform grid node $x_k = a + k h$ with $h = (b - a) / J$. -/
noncomputable def wenoGridNode (a b : ℝ) (J : ℕ) (k : ℤ) : ℝ :=
  a + (k : ℝ) * wenoGridStep a b J
theorem wenoGridNode_def (a b : ℝ) (J : ℕ) :
    wenoGridNode a b J = fun k : ℤ ↦ a + (k : ℝ) * wenoGridStep a b J := by rfl
@[grind =] theorem wenoGridNode_apply (a b : ℝ) (J : ℕ) (k : ℤ) :
    wenoGridNode a b J k = a + (k : ℝ) * wenoGridStep a b J := by rfl

/-- `wenoGridStep a b J` is strictly positive when `a < b` and `1 ≤ J`. -/
theorem wenoGridStep_pos {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J) :
    0 < wenoGridStep a b J := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hJ)
@[simp, grind =] theorem wenoGridNode_zero (a b : ℝ) (J : ℕ) : wenoGridNode a b J 0 = a := by
  simp [wenoGridNode_apply]

/-- At index `J`, `wenoGridNode a b J J` equals the right endpoint `b` whenever `1 ≤ J`. -/
@[simp, grind =] theorem wenoGridNode_natCast_self (a b : ℝ) {J : ℕ} (hJ : 1 ≤ J) :
    wenoGridNode a b J (J : ℤ) = b := by
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [wenoGridNode_apply, wenoGridStep_def, Int.cast_natCast, mul_div_cancel₀ _ hJne]; ring

/-- Difference between any two uniform grid nodes `x_k - x_m = (k - m) h`. -/
theorem wenoGridNode_sub (a b : ℝ) (J : ℕ) (k m : ℤ) :
    wenoGridNode a b J k - wenoGridNode a b J m = ((k - m : ℤ) : ℝ) * wenoGridStep a b J := by
  rw [wenoGridNode_apply, wenoGridNode_apply, Int.cast_sub]; ring

/-- `wenoGridNode a b J` is strictly increasing when `a < b` and `1 ≤ J`. -/
theorem wenoGridNode_strictMono {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J) :
    StrictMono (wenoGridNode a b J) := fun m k hmk ↦ by
  have hdiff : 0 < ((k - m : ℤ) : ℝ) * wenoGridStep a b J :=
    mul_pos (Int.cast_pos.mpr (sub_pos.mpr hmk)) (wenoGridStep_pos hab hJ)
  linarith [wenoGridNode_sub a b J k m]

/-- `wenoGridNode a b J` is injective when `a < b` and `1 ≤ J`. -/
theorem wenoGridNode_injective {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J) :
    Function.Injective (wenoGridNode a b J) := (wenoGridNode_strictMono hab hJ).injective

/-- Full $2r$-node WENO-$2r$ stencil $X = \{i - r, \dots, i + r - 1\}$ around $[x_{i-1}, x_i]$. -/
def wenoFullStencil (i : ℤ) (r : ℕ) : Finset ℤ := Finset.Ico (i - (r : ℤ)) (i + (r : ℤ))
theorem wenoFullStencil_def (i : ℤ) (r : ℕ) :
    wenoFullStencil i r = Finset.Ico (i - (r : ℤ)) (i + (r : ℤ)) := by rfl
@[simp, grind =] theorem mem_wenoFullStencil {i : ℤ} {r : ℕ} {k : ℤ} :
    k ∈ wenoFullStencil i r ↔ i - (r : ℤ) ≤ k ∧ k < i + (r : ℤ) := Finset.mem_Ico
/-- The full WENO-$2r$ stencil has cardinality `2 * r`. -/
@[simp, grind =] theorem card_wenoFullStencil (i : ℤ) (r : ℕ) :
    (wenoFullStencil i r).card = 2 * r := by rw [wenoFullStencil_def, Int.card_Ico]; omega
/-- Representation of `wenoFullStencil i r` as `Finset.Icc (i - r) (i + r - 1)`. -/
theorem wenoFullStencil_eq_Icc (i : ℤ) (r : ℕ) :
    wenoFullStencil i r = Finset.Icc (i - (r : ℤ)) (i + (r : ℤ) - 1) := by
  ext k; simp only [mem_wenoFullStencil, Finset.mem_Icc]; omega

/-- The $j$-th $(r + 1)$-node WENO-$2r$ substencil $\mathcal{S}_j = \{i - r + j, \dots, i + j\}$. -/
def wenoSubStencil (i : ℤ) (r : ℕ) (j : Fin r) : Finset ℤ :=
  Finset.Icc (i - (r : ℤ) + (j.1 : ℤ)) (i + (j.1 : ℤ))
theorem wenoSubStencil_def (i : ℤ) (r : ℕ) (j : Fin r) :
    wenoSubStencil i r j = Finset.Icc (i - (r : ℤ) + (j.1 : ℤ)) (i + (j.1 : ℤ)) := by rfl
@[simp, grind =] theorem mem_wenoSubStencil {i : ℤ} {r : ℕ} {j : Fin r} {k : ℤ} :
    k ∈ wenoSubStencil i r j ↔ i - (r : ℤ) + (j.1 : ℤ) ≤ k ∧ k ≤ i + (j.1 : ℤ) := Finset.mem_Icc
/-- Every WENO-$2r$ substencil $\mathcal{S}_j$ has cardinality `r + 1`. -/
@[simp, grind =] theorem card_wenoSubStencil (i : ℤ) (r : ℕ) (j : Fin r) :
    (wenoSubStencil i r j).card = r + 1 := by rw [wenoSubStencil_def, Int.card_Icc]; omega
/-- Every WENO-$2r$ substencil $\mathcal{S}_j$ is contained in `wenoFullStencil i r`. -/
theorem wenoSubStencil_subset_wenoFullStencil (i : ℤ) (r : ℕ) (j : Fin r) :
    wenoSubStencil i r j ⊆ wenoFullStencil i r := fun k hk ↦ by
  rw [mem_wenoSubStencil] at hk; rw [mem_wenoFullStencil]; have := j.2; omega

/-- For `1 ≤ r`, the union of the $r$ substencils $\mathcal{S}_j$ equals `wenoFullStencil i r`. -/
theorem biUnion_wenoSubStencil (i : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    Finset.univ.biUnion (wenoSubStencil i r) = wenoFullStencil i r := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_wenoSubStencil, mem_wenoFullStencil]
  refine ⟨fun ⟨j, _, _⟩ ↦ by have := j.2; omega, fun ⟨hk1, hk2⟩ ↦ ?_⟩
  by_cases hle : k ≤ i
  · exact ⟨⟨0, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨(k - i).toNat, by omega⟩, by dsimp only; omega⟩

/-- Patch interval $\Omega_j = [x_{i-r+j}, x_{i+j}]$ associated with substencil $\mathcal{S}_j$. -/
noncomputable def wenoSubInterval (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) : Set ℝ :=
  Set.Icc (wenoGridNode a b J (i - (r : ℤ) + (j.1 : ℤ))) (wenoGridNode a b J (i + (j.1 : ℤ)))
theorem wenoSubInterval_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) :
    wenoSubInterval a b J i r j =
      Set.Icc (wenoGridNode a b J (i - (r : ℤ) + (j.1 : ℤ)))
        (wenoGridNode a b J (i + (j.1 : ℤ))) := by rfl
@[simp, grind =] theorem mem_wenoSubInterval {a b : ℝ} {J : ℕ} {i : ℤ} {r : ℕ} {j : Fin r}
    {x : ℝ} : x ∈ wenoSubInterval a b J i r j ↔
      wenoGridNode a b J (i - (r : ℤ) + (j.1 : ℤ)) ≤ x ∧
        x ≤ wenoGridNode a b J (i + (j.1 : ℤ)) := Iff.rfl

/-- Every patch interval $\Omega_j = [x_{i-r+j}, x_{i+j}]$ contains $[x_{i-1}, x_i]$ whenever
`a < b` and `1 ≤ J`. -/
theorem Icc_subset_wenoSubInterval {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) (j : Fin r) :
    Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i) ⊆ wenoSubInterval a b J i r j := by
  have hmono := (wenoGridNode_strictMono hab hJ).monotone; have := j.2
  exact Set.Icc_subset_Icc (hmono (by omega)) (hmono (by omega))
end UniformGridAndStencils

/-! ### 2. Lagrange Interpolatory Polynomials on the Full Stencil and Substencils -/
section LagrangeInterpolants
/-- Full $(2r)$-node Lagrange interpolatory polynomial on `wenoFullStencil i r`. -/
noncomputable def wenoFullLagrangePoly (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (f : ℤ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (wenoFullStencil i r) (wenoGridNode a b J) f
theorem wenoFullLagrangePoly_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (f : ℤ → ℝ) :
    wenoFullLagrangePoly a b J i r f =
      Lagrange.interpolate (wenoFullStencil i r) (wenoGridNode a b J) f := by rfl

/-- Full $(2r)$-node Lagrange interpolator $\tilde{\mathcal{I}}(f)(x)$ evaluated at `x : ℝ`. -/
noncomputable def wenoFullInterp (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  (wenoFullLagrangePoly a b J i r f).eval x
theorem wenoFullInterp_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (f : ℤ → ℝ) :
    wenoFullInterp a b J i r f = fun x : ℝ ↦ (wenoFullLagrangePoly a b J i r f).eval x := by rfl
@[simp, grind =] theorem wenoFullInterp_apply (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (f : ℤ → ℝ)
    (x : ℝ) : wenoFullInterp a b J i r f x = (wenoFullLagrangePoly a b J i r f).eval x := by rfl

/-- Substencil $(r + 1)$-node Lagrange interpolatory polynomial on `wenoSubStencil i r j`. -/
noncomputable def wenoSubLagrangePoly (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r)
    (f : ℤ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (wenoSubStencil i r j) (wenoGridNode a b J) f
theorem wenoSubLagrangePoly_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) (f : ℤ → ℝ) :
    wenoSubLagrangePoly a b J i r j f =
      Lagrange.interpolate (wenoSubStencil i r j) (wenoGridNode a b J) f := by rfl

/-- Substencil $(r + 1)$-node Lagrange interpolator $\tilde{\mathcal{I}}_j(f)(x)$ at `x : ℝ`. -/
noncomputable def wenoSubInterp (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r)
    (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  (wenoSubLagrangePoly a b J i r j f).eval x
theorem wenoSubInterp_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) (f : ℤ → ℝ) :
    wenoSubInterp a b J i r j f = fun x : ℝ ↦ (wenoSubLagrangePoly a b J i r j f).eval x := by rfl
@[simp, grind =] theorem wenoSubInterp_apply (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r)
    (f : ℤ → ℝ) (x : ℝ) :
    wenoSubInterp a b J i r j f x = (wenoSubLagrangePoly a b J i r j f).eval x := by rfl

/-- Nodal exactness of `wenoFullInterp` at every node `k ∈ wenoFullStencil i r`. -/
theorem wenoFullInterp_node {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) (f : ℤ → ℝ) {k : ℤ} (hk : k ∈ wenoFullStencil i r) :
    wenoFullInterp a b J i r f (wenoGridNode a b J k) = f k :=
  Lagrange.eval_interpolate_at_node f (wenoGridNode_injective hab hJ).injOn hk

/-- Nodal exactness of `wenoSubInterp` at every node `k ∈ wenoSubStencil i r j`. -/
theorem wenoSubInterp_node {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) (j : Fin r) (f : ℤ → ℝ) {k : ℤ} (hk : k ∈ wenoSubStencil i r j) :
    wenoSubInterp a b J i r j f (wenoGridNode a b J k) = f k :=
  Lagrange.eval_interpolate_at_node f (wenoGridNode_injective hab hJ).injOn hk

/-- Polynomial reproduction for `wenoFullLagrangePoly` on `natDegree ≤ 2 * r - 1` (`1 ≤ r`). -/
theorem wenoFullLagrangePoly_eq_self {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {P : ℝ[X]} (hP : P.natDegree ≤ 2 * r - 1) :
    wenoFullLagrangePoly a b J i r (fun k ↦ P.eval (wenoGridNode a b J k)) = P := by
  rw [wenoFullLagrangePoly_def]
  refine (Lagrange.eq_interpolate (wenoGridNode_injective hab hJ).injOn ?_).symm
  rw [card_wenoFullStencil]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))

/-- Pointwise polynomial reproduction for `wenoFullInterp` on `natDegree ≤ 2 * r - 1` (`1 ≤ r`). -/
theorem wenoFullInterp_eval_poly {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {P : ℝ[X]} (hP : P.natDegree ≤ 2 * r - 1) (x : ℝ) :
    wenoFullInterp a b J i r (fun k ↦ P.eval (wenoGridNode a b J k)) x = P.eval x := by
  rw [wenoFullInterp_apply, wenoFullLagrangePoly_eq_self hab hJ i hr hP]

/-- Polynomial reproduction for `wenoSubLagrangePoly` on `natDegree ≤ r`. -/
theorem wenoSubLagrangePoly_eq_self {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) (j : Fin r) {P : ℝ[X]} (hP : P.natDegree ≤ r) :
    wenoSubLagrangePoly a b J i r j (fun k ↦ P.eval (wenoGridNode a b J k)) = P := by
  rw [wenoSubLagrangePoly_def]
  refine (Lagrange.eq_interpolate (wenoGridNode_injective hab hJ).injOn ?_).symm
  rw [card_wenoSubStencil]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (Nat.lt_succ_of_le hP))

/-- Pointwise polynomial reproduction for `wenoSubInterp` on polynomials of `natDegree ≤ r`. -/
theorem wenoSubInterp_eval_poly {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) (j : Fin r) {P : ℝ[X]} (hP : P.natDegree ≤ r) (x : ℝ) :
    wenoSubInterp a b J i r j (fun k ↦ P.eval (wenoGridNode a b J k)) x = P.eval x := by
  rw [wenoSubInterp_apply, wenoSubLagrangePoly_eq_self hab hJ i r j hP]
end LagrangeInterpolants

/-! ### 3. Neville–Aitken Polynomial Optimal Weights for Arbitrary $r \ge 1$ -/
section OptimalWeights
private lemma erase_Icc_right (p q : ℤ) : (Finset.Icc p q).erase q = Finset.Icc p (q - 1) := by
  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
private lemma erase_Icc_left (p q : ℤ) : (Finset.Icc p q).erase p = Finset.Icc (p + 1) q := by
  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private lemma neville_aitken_Icc {v : ℤ → ℝ} (hv : Function.Injective v) {p q : ℤ}
    (hpq : p < q) (f : ℤ → ℝ) :
    Lagrange.interpolate (Finset.Icc p q) v f =
      Lagrange.basisDivisor (v p) (v q) * Lagrange.interpolate (Finset.Icc p (q - 1)) v f +
        Lagrange.basisDivisor (v q) (v p) * Lagrange.interpolate (Finset.Icc (p + 1) q) v f := by
  have hp : p ∈ Finset.Icc p q := Finset.mem_Icc.mpr ⟨le_rfl, hpq.le⟩
  have hq : q ∈ Finset.Icc p q := Finset.mem_Icc.mpr ⟨hpq.le, le_rfl⟩
  rw [Lagrange.interpolate_eq_add_interpolate_erase f hv.injOn hp hq hpq.ne,
    erase_Icc_right p q, erase_Icc_left p q, mul_comm, mul_comm (Lagrange.interpolate _ _ _)]

private noncomputable def nevilleWeightPoly (v : ℤ → ℝ) (p₀ : ℤ) (w : ℕ) :
    (d : ℕ) → Fin (d + 1) → ℝ[X]
  | 0, _ => 1
  | d + 1, j =>
      (if h : j.1 < d + 1 then nevilleWeightPoly v p₀ w d ⟨j.1, h⟩ *
          Lagrange.basisDivisor (v (p₀ + (j.1 : ℤ))) (v (p₀ + (w : ℤ) - (d : ℤ) + (j.1 : ℤ)))
      else 0) +
      (if h : 0 < j.1 then nevilleWeightPoly v p₀ w d ⟨j.1 - 1, by omega⟩ *
          Lagrange.basisDivisor (v (p₀ + (w : ℤ) - (d : ℤ) + (((j.1 - 1 : ℕ) : ℤ))))
            (v (p₀ + (((j.1 - 1 : ℕ) : ℤ))))
      else 0)

private lemma nevilleWeightPoly_succ_eq_sum (v : ℤ → ℝ) (p₀ : ℤ) (w d : ℕ) (j : Fin (d + 2)) :
    nevilleWeightPoly v p₀ w (d + 1) j =
      ∑ k : Fin (d + 1),
        ((if j = k.castSucc then nevilleWeightPoly v p₀ w d k *
              Lagrange.basisDivisor (v (p₀ + (k.1 : ℤ))) (v (p₀ + (w : ℤ) - (d : ℤ) + (k.1 : ℤ)))
          else 0) +
        (if j = k.succ then nevilleWeightPoly v p₀ w d k *
              Lagrange.basisDivisor (v (p₀ + (w : ℤ) - (d : ℤ) + (k.1 : ℤ))) (v (p₀ + (k.1 : ℤ)))
          else 0)) := by
  rw [Finset.sum_add_distrib]; dsimp [nevilleWeightPoly]; congr 1
  · split_ifs with h1
    · rw [Finset.sum_eq_single ⟨j.1, h1⟩]
      · simp
      · intro k _ hk; rw [ite_eq_right_iff.mpr]; intro hjk
        exact absurd (Fin.ext (by simpa [Fin.ext_iff] using hjk.symm)) hk
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hjk ↦ by
        have : j.1 = k.1 := by simpa [Fin.ext_iff] using hjk
        omega).symm
  · split_ifs with h2
    · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · have hj : j = (⟨j.1 - 1, by omega⟩ : Fin (d + 1)).succ := by ext; dsimp; omega
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd hj hne]
      · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun hjk ↦ by
          have : j.1 = k.1 + 1 := by simpa [Fin.ext_iff] using hjk
          exact absurd (Fin.ext (by dsimp; omega)) hk
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hjk ↦ by
        have : j.1 = k.1 + 1 := by simpa [Fin.ext_iff] using hjk
        omega).symm

private lemma nevilleWeightPoly_sum_eq_one {v : ℤ → ℝ} (hv : Function.Injective v)
    (p₀ : ℤ) (w d : ℕ) (hd : d ≤ w) :
    ∑ j : Fin (d + 1), nevilleWeightPoly v p₀ w d j = 1 := by
  induction d with
  | zero => simp [nevilleWeightPoly]
  | succ d ih =>
      simp_rw [nevilleWeightPoly_succ_eq_sum]; rw [Finset.sum_comm]
      have hterm : ∀ k : Fin (d + 1),
          (∑ j : Fin (d + 2),
            ((if j = k.castSucc then nevilleWeightPoly v p₀ w d k *
                Lagrange.basisDivisor (v (p₀ + (k.1 : ℤ))) (v (p₀ + (w : ℤ) - (d : ℤ) + (k.1 : ℤ)))
              else 0) +
            (if j = k.succ then nevilleWeightPoly v p₀ w d k *
                Lagrange.basisDivisor (v (p₀ + (w : ℤ) - (d : ℤ) + (k.1 : ℤ))) (v (p₀ + (k.1 : ℤ)))
              else 0))) = nevilleWeightPoly v p₀ w d k := fun k ↦ by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, ← mul_add]
        rw [Lagrange.basisDivisor_add_symm (hv.ne (by omega)), mul_one]
      simp_rw [hterm]; exact ih (by omega)

private lemma nevilleWeightPoly_decomp {v : ℤ → ℝ} (hv : Function.Injective v)
    (p₀ : ℤ) (w d : ℕ) (hd : d ≤ w) (f : ℤ → ℝ) :
    Lagrange.interpolate (Finset.Icc p₀ (p₀ + (w : ℤ))) v f =
      ∑ j : Fin (d + 1), nevilleWeightPoly v p₀ w d j *
        Lagrange.interpolate
          (Finset.Icc (p₀ + (j.1 : ℤ)) (p₀ + (w : ℤ) - (d : ℤ) + (j.1 : ℤ))) v f := by
  induction d with
  | zero => simp [nevilleWeightPoly]
  | succ d ih =>
      rw [ih (by omega)]; simp_rw [nevilleWeightPoly_succ_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [add_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hpq : p₀ + (k.1 : ℤ) < p₀ + (w : ℤ) - (d : ℤ) + (k.1 : ℤ) := by omega
      rw [neville_aitken_Icc hv hpq f, mul_add, mul_assoc, mul_assoc]
      congr 2
      · congr 2
        have h1 : p₀ + (w : ℤ) - (d : ℤ) + (k.1 : ℤ) - 1 =
            p₀ + (w : ℤ) - ((d + 1 : ℕ) : ℤ) + ((k.castSucc).1 : ℤ) := by simp; omega
        rw [h1]; rfl
      · congr 2
        have h2 : p₀ + (k.1 : ℤ) + 1 = p₀ + ((k.succ).1 : ℤ) := by simp; omega
        have h3 : p₀ + (w : ℤ) - (d : ℤ) + (k.1 : ℤ) =
            p₀ + (w : ℤ) - ((d + 1 : ℕ) : ℤ) + ((k.succ).1 : ℤ) := by simp; omega
        rw [h2, h3]

private lemma eval_basisDivisor_left_pos {u v x : ℝ} (hux : u < x) (hxv : x < v) :
    0 < (Lagrange.basisDivisor u v).eval x := by
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, inv_mul_eq_div]
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

private lemma eval_basisDivisor_right_pos {u v x : ℝ} (hux : u < x) (hxv : x < v) :
    0 < (Lagrange.basisDivisor v u).eval x := by
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, inv_mul_eq_div]
  exact div_pos (by linarith) (by linarith)

private lemma nevilleWeightPoly_eval_pos {v : ℤ → ℝ} (hv : StrictMono v)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : x ∈ Set.Icc (v (i - 1)) (v i))
    (d : ℕ) (hd : d ≤ r - 1) (j : Fin (d + 1)) :
    0 < (nevilleWeightPoly v (i - (r : ℤ)) (2 * r - 1) d j).eval x := by
  induction d with
  | zero => simp [nevilleWeightPoly]
  | succ d ih =>
      dsimp [nevilleWeightPoly]; rw [Polynomial.eval_add]
      have hleft_pos : ∀ (h : j.1 < d + 1),
          0 < ((nevilleWeightPoly v (i - (r : ℤ)) (2 * r - 1) d ⟨j.1, h⟩) *
            Lagrange.basisDivisor (v (i - (r : ℤ) + (j.1 : ℤ)))
              (v (i - (r : ℤ) + ((2 * r - 1 : ℕ) : ℤ) - (d : ℤ) + (j.1 : ℤ)))).eval x :=
        fun h ↦ by
          rw [Polynomial.eval_mul]
          exact mul_pos (ih (by omega) ⟨j.1, h⟩)
            (eval_basisDivisor_left_pos (lt_of_lt_of_le (hv (by omega)) hx.1)
              (lt_of_le_of_lt hx.2 (hv (by omega))))
      have hright_pos : ∀ (h : 0 < j.1),
          0 < ((nevilleWeightPoly v (i - (r : ℤ)) (2 * r - 1) d ⟨j.1 - 1, by omega⟩) *
            Lagrange.basisDivisor
              (v (i - (r : ℤ) + ((2 * r - 1 : ℕ) : ℤ) - (d : ℤ) + (((j.1 - 1 : ℕ) : ℤ))))
              (v (i - (r : ℤ) + (((j.1 - 1 : ℕ) : ℤ))))).eval x :=
        fun h ↦ by
          rw [Polynomial.eval_mul]
          exact mul_pos (ih (by omega) ⟨j.1 - 1, by omega⟩)
            (eval_basisDivisor_right_pos (lt_of_lt_of_le (hv (by omega)) hx.1)
              (lt_of_le_of_lt hx.2 (hv (by omega))))
      split_ifs with h1 h2 h2
      · exact add_pos (hleft_pos h1) (hright_pos h2)
      · rw [Polynomial.eval_zero, add_zero]; exact hleft_pos h1
      · rw [Polynomial.eval_zero, zero_add]; exact hright_pos h2
      · exfalso; have := j.2; omega

/-- Polynomial optimal weight $\tilde{w}_j \in \mathbb{R}[X]$ for the $j$-th substencil of
point-value WENO-$2r$ around $[x_{i-1}, x_i]$, constructed by iterating the two-stencil
Neville–Aitken identity $r - 1$ times from `wenoFullStencil i r`. -/
noncomputable def wenoPointOptWeightPoly (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) : ℝ[X] :=
  nevilleWeightPoly (wenoGridNode a b J) (i - (r : ℤ)) (2 * r - 1) (r - 1)
    ⟨j.1, by have := j.2; omega⟩

/-- Optimal weight function $\tilde{w}_j : \mathbb{R} \to \mathbb{R}$ for point-value WENO-$2r$,
defined as polynomial evaluation of `wenoPointOptWeightPoly`. -/
noncomputable def wenoPointOptWeight (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) (x : ℝ) : ℝ :=
  (wenoPointOptWeightPoly a b J i r j).eval x
theorem wenoPointOptWeight_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) :
    wenoPointOptWeight a b J i r j =
      fun x : ℝ ↦ (wenoPointOptWeightPoly a b J i r j).eval x := by rfl
@[simp, grind =] theorem wenoPointOptWeight_apply (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r)
    (x : ℝ) : wenoPointOptWeight a b J i r j x = (wenoPointOptWeightPoly a b J i r j).eval x := by
  rfl

/-- Polynomial Lagrange decomposition: for `1 ≤ r`, `a < b`, and `1 ≤ J`, `wenoFullLagrangePoly`
equals `∑ j, wenoPointOptWeightPoly j * wenoSubLagrangePoly j`. -/
theorem wenoFullLagrangePoly_eq_sum_wenoPointOptWeightPoly {a b : ℝ} {J : ℕ}
    (hab : a < b) (hJ : 1 ≤ J) (i : ℤ) {r : ℕ} (hr : 1 ≤ r) (f : ℤ → ℝ) :
    wenoFullLagrangePoly a b J i r f =
      ∑ j : Fin r, wenoPointOptWeightPoly a b J i r j * wenoSubLagrangePoly a b J i r j f := by
  have hfull : wenoFullStencil i r =
      Finset.Icc (i - (r : ℤ)) (i - (r : ℤ) + ((2 * r - 1 : ℕ) : ℤ)) := by
    rw [wenoFullStencil_eq_Icc]; congr 1; omega
  rw [wenoFullLagrangePoly_def, hfull,
    nevilleWeightPoly_decomp (wenoGridNode_injective hab hJ) (i - (r : ℤ)) (2 * r - 1) (r - 1)
      (by omega) f]
  let e : Fin r ≃ Fin (r - 1 + 1) := finCongr (by omega)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : e j = ⟨j.1, by have := j.2; omega⟩ := by ext; rfl
  rw [he, wenoPointOptWeightPoly, wenoSubLagrangePoly_def, wenoSubStencil_def]
  have hIcc : Finset.Icc (i - (r : ℤ) + (j.1 : ℤ))
      (i - (r : ℤ) + ((2 * r - 1 : ℕ) : ℤ) - ((r - 1 : ℕ) : ℤ) + (j.1 : ℤ)) =
      Finset.Icc (i - (r : ℤ) + (j.1 : ℤ)) (i + (j.1 : ℤ)) := by congr 1; omega
  dsimp only; rw [hIcc]

/-- Pointwise Lagrange decomposition of the full $(2r)$-node WENO-$2r$ interpolator:
$\tilde{\mathcal{I}}(f)(x) = \sum_{j=0}^{r-1} \tilde{w}_j(x) \tilde{\mathcal{I}}_j(f)(x)$. -/
theorem wenoFullInterp_eq_sum_wenoPointOptWeight {a b : ℝ} {J : ℕ}
    (hab : a < b) (hJ : 1 ≤ J) (i : ℤ) {r : ℕ} (hr : 1 ≤ r) (f : ℤ → ℝ) (x : ℝ) :
    wenoFullInterp a b J i r f x =
      ∑ j : Fin r, wenoPointOptWeight a b J i r j x * wenoSubInterp a b J i r j f x := by
  rw [wenoFullInterp_apply, wenoFullLagrangePoly_eq_sum_wenoPointOptWeightPoly hab hJ i hr f,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, ← wenoPointOptWeight_apply, ← wenoSubInterp_apply]

/-- Polynomial partition-of-unity identity `∑ j : Fin r, wenoPointOptWeightPoly j = 1` in `ℝ[X]`. -/
theorem sum_wenoPointOptWeightPoly_eq_one {a b : ℝ} {J : ℕ}
    (hab : a < b) (hJ : 1 ≤ J) (i : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ j : Fin r, wenoPointOptWeightPoly a b J i r j = 1 := by
  let e : Fin r ≃ Fin (r - 1 + 1) := finCongr (by omega)
  have hsum := nevilleWeightPoly_sum_eq_one (wenoGridNode_injective hab hJ)
    (i - (r : ℤ)) (2 * r - 1) (r - 1) (by omega)
  rw [← e.sum_comp] at hsum; rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : e j = ⟨j.1, by have := j.2; omega⟩ := by ext; rfl
  rw [he, wenoPointOptWeightPoly]

/-- Pointwise partition-of-unity identity $\sum_{j=0}^{r-1} \tilde{w}_j(x) = 1$ for every `1 ≤ r`,
`a < b`, `1 ≤ J`, and `x : ℝ`. -/
theorem sum_wenoPointOptWeight_eq_one {a b : ℝ} {J : ℕ}
    (hab : a < b) (hJ : 1 ≤ J) (i : ℤ) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    ∑ j : Fin r, wenoPointOptWeight a b J i r j x = 1 := by
  simp_rw [wenoPointOptWeight_apply, ← Polynomial.eval_finsetSum,
    sum_wenoPointOptWeightPoly_eq_one hab hJ i hr, Polynomial.eval_one]

/-- Strict positivity $\tilde{w}_j(x) > 0$ on the closed target interval $[x_{i-1}, x_i]$. -/
theorem wenoPointOptWeight_pos_of_mem_Icc {a b : ℝ} {J : ℕ}
    (hab : a < b) (hJ : 1 ≤ J) (i : ℤ) (r : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) (j : Fin r) :
    0 < wenoPointOptWeight a b J i r j x := by
  have hr : 1 ≤ r := by have := j.2; omega
  rw [wenoPointOptWeight_apply, wenoPointOptWeightPoly]
  exact nevilleWeightPoly_eval_pos (wenoGridNode_strictMono hab hJ) i hr hx (r - 1) le_rfl
    ⟨j.1, by have := j.2; omega⟩

/-- Strict positivity $\tilde{w}_j(x) > 0$ on the open target interval $(x_{i-1}, x_i)$. -/
theorem wenoPointOptWeight_pos_of_mem_Ioo {a b : ℝ} {J : ℕ}
    (hab : a < b) (hJ : 1 ≤ J) (i : ℤ) (r : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) (j : Fin r) :
    0 < wenoPointOptWeight a b J i r j x :=
  wenoPointOptWeight_pos_of_mem_Icc hab hJ i r (Set.Ioo_subset_Icc_self hx) j

/-- Every optimal weight function `wenoPointOptWeight a b J i r j` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_wenoPointOptWeight (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (j : Fin r) :
    ContDiff ℝ (⊤ : ℕ∞) (wenoPointOptWeight a b J i r j) := by
  rw [wenoPointOptWeight_def]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    (wenoPointOptWeightPoly a b J i r j).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)

@[simp, grind =] theorem wenoPointOptWeightPoly_one (a b : ℝ) (J : ℕ) (i : ℤ) :
    wenoPointOptWeightPoly a b J i 1 0 = 1 := by rfl
/-- Closed-form evaluation of `wenoPointOptWeight` at `r = 1`: $\tilde{w}_0(x) = 1$. -/
@[grind =] theorem wenoPointOptWeight_one (a b : ℝ) (J : ℕ) (i : ℤ) (x : ℝ) :
    wenoPointOptWeight a b J i 1 0 x = 1 := by simp

/-- Closed-form left optimal weight $\tilde{w}_0(x) = (x_{i+1} - x) / (3 h)$ at `r = 2`. -/
theorem wenoPointOptWeight_two_zero {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (x : ℝ) : wenoPointOptWeight a b J i 2 0 x =
      (wenoGridNode a b J (i + 1) - x) / (3 * wenoGridStep a b J) := by
  have hh : wenoGridStep a b J ≠ 0 := (wenoGridStep_pos hab hJ).ne'
  rw [wenoPointOptWeight_apply, wenoPointOptWeightPoly]; dsimp [nevilleWeightPoly]
  simp only [Lagrange.basisDivisor, one_mul, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  have h2 : i - (2 : ℤ) + (3 : ℤ) - (0 : ℤ) = i + 1 := by omega
  have hdiff : wenoGridNode a b J (i - 2) - wenoGridNode a b J (i + 1) =
      -(3 * wenoGridStep a b J) := by rw [wenoGridNode_sub]; push_cast; ring
  rw [h2, hdiff]; field_simp [hh]; ring

/-- Closed-form right optimal weight $\tilde{w}_1(x) = (x - x_{i-2}) / (3 h)$ at `r = 2`. -/
theorem wenoPointOptWeight_two_one {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (x : ℝ) : wenoPointOptWeight a b J i 2 1 x =
      (x - wenoGridNode a b J (i - 2)) / (3 * wenoGridStep a b J) := by
  have hh : wenoGridStep a b J ≠ 0 := (wenoGridStep_pos hab hJ).ne'
  rw [wenoPointOptWeight_apply, wenoPointOptWeightPoly]; dsimp [nevilleWeightPoly]
  simp only [Lagrange.basisDivisor, one_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  have h2 : i - (2 : ℤ) + (3 : ℤ) - (0 : ℤ) = i + 1 := by omega
  have hdiff : wenoGridNode a b J (i + 1) - wenoGridNode a b J (i - 2) =
      3 * wenoGridStep a b J := by rw [wenoGridNode_sub]; push_cast; ring
  rw [h2, add_zero, add_zero, hdiff, inv_mul_eq_div]
end OptimalWeights

/-! ### 4. Non-Linear Point-Value WENO-$2r$ Weights and Operator -/
section NonlinearWENO
/-- Unnormalized non-linear point-value WENO-$2r$ weight
$\tilde{\alpha}_j(x) = \tilde{w}_j(x) / (\varepsilon + \tilde{I}_j)^t$ with real exponent `t : ℝ`.
-/
noncomputable def wenoPointAlpha (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (j : Fin r) (x : ℝ) : ℝ :=
  wenoPointOptWeight a b J i r j x / (ε + Itilde j) ^ t
theorem wenoPointAlpha_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (j : Fin r) : wenoPointAlpha a b J i r ε t Itilde j =
      fun x : ℝ ↦ wenoPointOptWeight a b J i r j x / (ε + Itilde j) ^ t := by rfl
@[simp, grind =] theorem wenoPointAlpha_apply (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (j : Fin r) (x : ℝ) : wenoPointAlpha a b J i r ε t Itilde j x =
      wenoPointOptWeight a b J i r j x / (ε + Itilde j) ^ t := by rfl

/-- Normalized non-linear point-value WENO-$2r$ weight
$\tilde{\mathcal{W}}_j(x) = \tilde{\alpha}_j(x) / \sum_{k=0}^{r-1} \tilde{\alpha}_k(x)$. -/
noncomputable def wenoPointNonlinearWeight (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (j : Fin r) (x : ℝ) : ℝ :=
  wenoPointAlpha a b J i r ε t Itilde j x / ∑ k : Fin r, wenoPointAlpha a b J i r ε t Itilde k x
theorem wenoPointNonlinearWeight_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (j : Fin r) : wenoPointNonlinearWeight a b J i r ε t Itilde j =
      fun x : ℝ ↦ wenoPointAlpha a b J i r ε t Itilde j x /
        ∑ k : Fin r, wenoPointAlpha a b J i r ε t Itilde k x := by rfl
@[simp, grind =] theorem wenoPointNonlinearWeight_apply (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (j : Fin r) (x : ℝ) : wenoPointNonlinearWeight a b J i r ε t Itilde j x =
      wenoPointAlpha a b J i r ε t Itilde j x /
        ∑ k : Fin r, wenoPointAlpha a b J i r ε t Itilde k x := by rfl

/-- Point-value WENO-$2r$ non-linear interpolation operator
$\mathcal{I}_{\mathrm{WENO}}(f)(x) = \sum_{j=0}^{r-1} \tilde{\mathcal{W}}_j(x)
\tilde{\mathcal{I}}_j(f)(x)$. -/
noncomputable def wenoPointOperator (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin r, wenoPointNonlinearWeight a b J i r ε t Itilde j x * wenoSubInterp a b J i r j f x
theorem wenoPointOperator_def (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (f : ℤ → ℝ) : wenoPointOperator a b J i r ε t Itilde f =
      fun x : ℝ ↦ ∑ j : Fin r,
        wenoPointNonlinearWeight a b J i r ε t Itilde j x * wenoSubInterp a b J i r j f x := by rfl
@[simp, grind =] theorem wenoPointOperator_apply (a b : ℝ) (J : ℕ) (i : ℤ) (r : ℕ) (ε t : ℝ)
    (Itilde : Fin r → ℝ) (f : ℤ → ℝ) (x : ℝ) : wenoPointOperator a b J i r ε t Itilde f x =
      ∑ j : Fin r,
        wenoPointNonlinearWeight a b J i r ε t Itilde j x * wenoSubInterp a b J i r j f x := by rfl

/-- Strict positivity of $\tilde{\alpha}_j(x)$ on $[x_{i-1}, x_i]$ when `a < b`, `1 ≤ J`, `0 < ε`,
and `0 ≤ Itilde j`. -/
theorem wenoPointAlpha_pos_of_mem_Icc {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {Itilde : Fin r → ℝ}
    {j : Fin r} (hIj : 0 ≤ Itilde j) {x : ℝ}
    (hx : x ∈ Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) :
    0 < wenoPointAlpha a b J i r ε t Itilde j x :=
  div_pos (wenoPointOptWeight_pos_of_mem_Icc hab hJ i r hx j)
    (Real.rpow_pos_of_pos (by linarith) t)

/-- Strict positivity of $\sum_{k=0}^{r-1} \tilde{\alpha}_k(x)$ on $[x_{i-1}, x_i]$. -/
theorem sum_wenoPointAlpha_pos_of_mem_Icc {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {Itilde : Fin r → ℝ}
    (hI : ∀ k : Fin r, 0 ≤ Itilde k) {x : ℝ}
    (hx : x ∈ Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) :
    0 < ∑ k : Fin r, wenoPointAlpha a b J i r ε t Itilde k x := by
  let k₀ : Fin r := ⟨0, hr⟩
  exact lt_of_lt_of_le (wenoPointAlpha_pos_of_mem_Icc hab hJ i r hε t (hI k₀) hx)
    (Finset.single_le_sum
      (fun k _ ↦ (wenoPointAlpha_pos_of_mem_Icc hab hJ i r hε t (hI k) hx).le)
      (Finset.mem_univ k₀))

/-- Strict positivity $\tilde{\mathcal{W}}_j(x) > 0$ on $[x_{i-1}, x_i]$. -/
theorem wenoPointNonlinearWeight_pos_of_mem_Icc {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {Itilde : Fin r → ℝ}
    (hI : ∀ k : Fin r, 0 ≤ Itilde k) (j : Fin r) {x : ℝ}
    (hx : x ∈ Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) :
    0 < wenoPointNonlinearWeight a b J i r ε t Itilde j x := by
  have hr : 1 ≤ r := by have := j.2; omega
  exact div_pos (wenoPointAlpha_pos_of_mem_Icc hab hJ i r hε t (hI j) hx)
    (sum_wenoPointAlpha_pos_of_mem_Icc hab hJ i hr hε t hI hx)

/-- Partition-of-unity property $\sum_{j=0}^{r-1} \tilde{\mathcal{W}}_j(x) = 1$ on
$[x_{i-1}, x_i]$. -/
theorem sum_wenoPointNonlinearWeight_eq_one {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {Itilde : Fin r → ℝ}
    (hI : ∀ k : Fin r, 0 ≤ Itilde k) {x : ℝ}
    (hx : x ∈ Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) :
    ∑ j : Fin r, wenoPointNonlinearWeight a b J i r ε t Itilde j x = 1 := by
  simp_rw [wenoPointNonlinearWeight_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_wenoPointAlpha_pos_of_mem_Icc hab hJ i hr hε t hI hx).ne'

/-- Exact reproduction of polynomials `P : ℝ[X]` of `natDegree ≤ r` by `wenoPointOperator` on
$[x_{i-1}, x_i]$ regardless of `Itilde`. -/
theorem wenoPointOperator_eval_poly {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (t : ℝ) {Itilde : Fin r → ℝ}
    (hI : ∀ k : Fin r, 0 ≤ Itilde k) {P : ℝ[X]} (hP : P.natDegree ≤ r) {x : ℝ}
    (hx : x ∈ Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) :
    wenoPointOperator a b J i r ε t Itilde (fun k ↦ P.eval (wenoGridNode a b J k)) x =
      P.eval x := by
  rw [wenoPointOperator_apply]
  simp_rw [wenoSubInterp_eval_poly hab hJ i r _ hP x, ← Finset.sum_mul,
    sum_wenoPointNonlinearWeight_eq_one hab hJ i hr hε t hI hx, one_mul]

/-- When all substencil smoothness indicators equal `c` (`0 < ε + c`), `wenoPointNonlinearWeight`
coincides with `wenoPointOptWeight`. -/
theorem wenoPointNonlinearWeight_eq_opt_of_const {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {ε c : ℝ} (hεc : 0 < ε + c) (t : ℝ) {Itilde : Fin r → ℝ}
    (hconst : ∀ k : Fin r, Itilde k = c) (j : Fin r) (x : ℝ) :
    wenoPointNonlinearWeight a b J i r ε t Itilde j x = wenoPointOptWeight a b J i r j x := by
  have hrpow : (ε + c) ^ t ≠ 0 := (Real.rpow_pos_of_pos hεc t).ne'
  rw [wenoPointNonlinearWeight_apply]
  simp_rw [wenoPointAlpha_apply, hconst, div_eq_mul_inv, ← Finset.sum_mul,
    sum_wenoPointOptWeight_eq_one hab hJ i hr x, one_mul]
  field_simp [hrpow]

/-- Exact recovery of `wenoFullInterp` by `wenoPointOperator` whenever `Itilde` is constant across
`Fin r` (`0 < ε + c`). -/
theorem wenoPointOperator_eq_wenoFullInterp_of_const {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) {r : ℕ} (hr : 1 ≤ r) {ε c : ℝ} (hεc : 0 < ε + c) (t : ℝ) {Itilde : Fin r → ℝ}
    (hconst : ∀ k : Fin r, Itilde k = c) (f : ℤ → ℝ) (x : ℝ) :
    wenoPointOperator a b J i r ε t Itilde f x = wenoFullInterp a b J i r f x := by
  rw [wenoPointOperator_apply, wenoFullInterp_eq_sum_wenoPointOptWeight hab hJ i hr f x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wenoPointNonlinearWeight_eq_opt_of_const hab hJ i hr hεc t hconst j x]

/-- Contaminated-substencil $O(h^{2t})$ weight suppression: if a smooth substencil `j₀` satisfies
`Itilde j₀ ≤ C_I * h ^ 2` with `ε ≤ C_ε * h ^ 2` (`0 < h`), while a discontinuity-crossed
substencil `j` satisfies `c₀ ≤ Itilde j` (`0 < c₀`), then for any `0 ≤ t` and
`x ∈ [x_{i-1}, x_i]`,
$\tilde{\mathcal{W}}_j(x) \le \frac{\tilde{w}_j(x)}{\tilde{w}_{j_0}(x)}
\left(\frac{C_\varepsilon + C_I}{c_0}\right)^t h^{2t}$. -/
theorem wenoPointNonlinearWeight_le_contaminated {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 1 ≤ J)
    (i : ℤ) (r : ℕ) {ε t h C_ε C_I c₀ : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (hh : 0 < h)
    (hc₀ : 0 < c₀) {Itilde : Fin r → ℝ} (hI : ∀ k : Fin r, 0 ≤ Itilde k)
    {j₀ j : Fin r} (hε_le : ε ≤ C_ε * h ^ 2) (hIj₀ : Itilde j₀ ≤ C_I * h ^ 2)
    (hIj : c₀ ≤ Itilde j) {x : ℝ}
    (hx : x ∈ Set.Icc (wenoGridNode a b J (i - 1)) (wenoGridNode a b J i)) :
    wenoPointNonlinearWeight a b J i r ε t Itilde j x ≤
      (wenoPointOptWeight a b J i r j x / wenoPointOptWeight a b J i r j₀ x) *
        ((C_ε + C_I) / c₀) ^ t * h ^ (2 * t) := by
  have hwj := wenoPointOptWeight_pos_of_mem_Icc hab hJ i r hx j
  have hwj₀ := wenoPointOptWeight_pos_of_mem_Icc hab hJ i r hx j₀
  have hαj := (wenoPointAlpha_pos_of_mem_Icc hab hJ i r hε t (hI j) hx).le
  have hαj₀ := wenoPointAlpha_pos_of_mem_Icc hab hJ i r hε t (hI j₀) hx
  have hstep1 : wenoPointNonlinearWeight a b J i r ε t Itilde j x ≤
      wenoPointAlpha a b J i r ε t Itilde j x / wenoPointAlpha a b J i r ε t Itilde j₀ x :=
    div_le_div_of_nonneg_left hαj hαj₀ (Finset.single_le_sum
      (fun k _ ↦ (wenoPointAlpha_pos_of_mem_Icc hab hJ i r hε t (hI k) hx).le)
      (Finset.mem_univ j₀))
  have hden_j : 0 < ε + Itilde j := by linarith [hI j]
  have hden_j₀ : 0 < ε + Itilde j₀ := by linarith [hI j₀]
  have hratio_eq : wenoPointAlpha a b J i r ε t Itilde j x /
      wenoPointAlpha a b J i r ε t Itilde j₀ x =
      (wenoPointOptWeight a b J i r j x / wenoPointOptWeight a b J i r j₀ x) *
        ((ε + Itilde j₀) / (ε + Itilde j)) ^ t := by
    rw [wenoPointAlpha_apply, wenoPointAlpha_apply, Real.div_rpow hden_j₀.le hden_j.le t]
    field_simp [(Real.rpow_pos_of_pos hden_j t).ne', (Real.rpow_pos_of_pos hden_j₀ t).ne', hwj₀.ne']
  have hnum_le : ε + Itilde j₀ ≤ (C_ε + C_I) * h ^ 2 := by linarith
  have hC_pos : 0 < C_ε + C_I := pos_of_mul_pos_left (lt_of_lt_of_le hden_j₀ hnum_le) (sq_nonneg h)
  have hquot_le : (ε + Itilde j₀) / (ε + Itilde j) ≤ ((C_ε + C_I) / c₀) * h ^ 2 := by
    calc (ε + Itilde j₀) / (ε + Itilde j)
        ≤ (ε + Itilde j₀) / c₀ := div_le_div_of_nonneg_left hden_j₀.le hc₀ (by linarith)
      _ ≤ ((C_ε + C_I) * h ^ 2) / c₀ := div_le_div_of_nonneg_right hnum_le hc₀.le
      _ = ((C_ε + C_I) / c₀) * h ^ 2 := by ring
  have hrpow_le :
      ((ε + Itilde j₀) / (ε + Itilde j)) ^ t ≤ ((C_ε + C_I) / c₀) ^ t * h ^ (2 * t) := by
    calc ((ε + Itilde j₀) / (ε + Itilde j)) ^ t
        ≤ (((C_ε + C_I) / c₀) * h ^ 2) ^ t :=
          Real.rpow_le_rpow (div_nonneg hden_j₀.le hden_j.le) hquot_le ht
      _ = ((C_ε + C_I) / c₀) ^ t * (h ^ 2) ^ t :=
          Real.mul_rpow (div_nonneg hC_pos.le hc₀.le) (sq_nonneg h)
      _ = ((C_ε + C_I) / c₀) ^ t * h ^ (2 * t) := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le, Nat.cast_ofNat]
  refine le_trans (hstep1.trans_eq hratio_eq) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hrpow_le (div_pos hwj hwj₀).le
end NonlinearWENO

end Papers.arxiv_2501_09381
