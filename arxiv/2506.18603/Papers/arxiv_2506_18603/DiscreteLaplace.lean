module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Discrete Laplace Invariants, Laplace Transformations, and Cascade Method

This module formalizes the purely discrete theory of Section 4 of Sergey V.
Smirnov, *"Darboux formulae for linear hyperbolic equations in discrete case"*
(`arXiv:2506.18603v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_18603.shift1D`, `Papers.arxiv_2506_18603.shift1DIter`: 1D shift operators
  on `ℤ → ℝ`.
- `Papers.arxiv_2506_18603.solveRec1D`: bidirectional 1D multiplicative recurrence solver on `ℤ`.
- `Papers.arxiv_2506_18603.antidiff1D`, `Papers.arxiv_2506_18603.solveInhom1D`: bidirectional
  1D additive antidifference and inhomogeneous first-order recurrence solver on `ℤ`.
- `Papers.arxiv_2506_18603.eq_zero_of_sum_shift_eq_zero`: linear independence of shifted
  evaluations of arbitrary functions on `ℤ`.
- `Papers.arxiv_2506_18603.DiscreteHyperbolicOp`: second-order hyperbolic difference operator
  `T_n T_m + a_{n,m} T_n + b_{n,m} T_m + c_{n,m}` on the 2D integer lattice `ℤ × ℤ`.
- `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.kInv`,
  `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.hInv`: discrete Laplace invariants.
- `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.kInv_and_hInv_eq_iff_exists_gaugeTransform`:
  characterization of gauge equivalence by equality of discrete Laplace invariants.
- `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.laplaceForward`,
  `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.laplaceBackward`: forward and backward discrete
  Laplace transformations.
- `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.discreteToda_second_eq`: purely discrete
  two-dimensional Toda lattice equation relating consecutive Laplace invariants.
- `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.forwardDarbouxSolutionEquiv`,
  `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.backwardDarbouxSolutionEquiv`: invertibility of
  discrete Laplace transformations on solution spaces.
- `DiscreteHyperbolicOp.isSolution_iff_exists_decomposition_of_kTilde_eq_zero`,
  `DiscreteHyperbolicOp.isSolution_iff_exists_decomposition_of_hTilde_eq_zero`:
  general solution decompositions for factorizable hyperbolic difference equations.
- `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.isSolution_iff_exists_cascadeInvPos`,
  `Papers.arxiv_2506_18603.DiscreteHyperbolicOp.isSolution_iff_exists_cascadeInvNeg`: discrete
  Laplace cascade general solution formulas for terminating Laplace series.

## Source correspondence

- Section 4, lines 273–290: `DiscreteHyperbolicOp`, `kInv`, `hInv`,
  `eval_eq_opN_backwardDarbouxOp_add_kInv`, `eval_eq_opM_forwardDarbouxOp_add_hInv`.
- Section 4, line 295 (discrete 2D Toda lattice): `laplaceForward_kInv`, `discreteToda_second_eq`.
- Section 4, Proposition 2 (lines 298–300): `kInv_and_hInv_eq_iff_exists_gaugeTransform`.
- Section 4, Remark 3 (lines 301–308): `kTilde`, `hTilde`, `gaugeTransform_kTilde`,
  `gaugeTransform_hTilde`.
- Section 4, Remark 4 (lines 309–312): `IsNonDegenerate`, `IsStrictlyNonDegenerate`,
  `laplaceForward_isNonDegenerate`, `laplaceBackward_isNonDegenerate`.
- Section 4, Eqs. (10)–(11) (`\label{xxx}`, lines 321–329):
  `exists_initialData_expansion_of_kInv_eq_zero`, `exists_initialData_expansion_of_hInv_eq_zero`.
- Section 4, Proposition 3 (`\label{propsol}`, lines 332–338):
  `isSolution_iff_exists_decomposition_of_kTilde_eq_zero`,
  `isSolution_iff_exists_decomposition_of_hTilde_eq_zero`.
- Section 4, Proposition 4 (lines 340–344): `forwardDarbouxSolutionEquiv`,
  `backwardDarbouxSolutionEquiv`.
- Section 4, Theorem 4 (`\label{ttt}`, lines 349–365): `isSolution_iff_exists_cascadeInvPos`,
  `isSolution_iff_exists_cascadeInvNeg`.

## Formalization Notes notes

In Section 4, Proposition 4 (lines 340–344) gives the exact inverse transformation operators
`-(a_{n,m} b_{n,m-1} h_{n,m})^{-1}(T_m + a_{n,m})` and
`-(a_{n-1,m} b_{n,m} k_{n,m})^{-1}(T_n + b_{n,m})`. In the two displayed cascade formulas of
Theorem 4 (Eq. (11), lines 354–355, and lines 361–362), the printed denominators contain index
typos (`b_{j,n-1,m}` in place of `b_{j,n,m-1}` in the first display, and
`a_{-j,n,m-1} b_{-j,n,m} h_{-j,n,m}` with `b_{1,n,m}` in place of
`a_{-j,n-1,m} b_{-j,n,m} k_{-j,n,m}` with `b_{-1,n,m}` in the second display). The theorem
`theorem4_printed_index_discrepancy_counterexample` demonstrates on a concrete strictly
non-degenerate operator with terminating Laplace series at `r = 1` that the literal printed
expression does not invert the Laplace transformation, whereas the Proposition 4 operator used in
`cascadeInvPos` and `cascadeInvNeg` does.
-/

@[expose] public section

namespace Papers.arxiv_2506_18603

/-! ## 1. One-Dimensional Discrete Calculus on `ℤ → ℝ` -/
/-- The 1D unit shift operator `(T u)_n = u_{n+1}` on functions `ℤ → ℝ`. -/
def shift1D (u : ℤ → ℝ) (n : ℤ) : ℝ := u (n + 1)
@[simp, grind =] theorem shift1D_apply (u : ℤ → ℝ) (n : ℤ) : shift1D u n = u (n + 1) := rfl
/-- The iterated 1D shift operator `(T^k u)_n = u_{n+k}` on functions `ℤ → ℝ`. -/
def shift1DIter (k : ℕ) (u : ℤ → ℝ) (n : ℤ) : ℝ := u (n + (k : ℤ))
@[simp, grind =]
theorem shift1DIter_apply (k : ℕ) (u : ℤ → ℝ) (n : ℤ) : shift1DIter k u n = u (n + (k : ℤ)) := rfl
theorem shift1DIter_zero (u : ℤ → ℝ) (n : ℤ) : shift1DIter 0 u n = u n := by simp [shift1DIter]
theorem shift1DIter_succ (k : ℕ) (u : ℤ → ℝ) (n : ℤ) :
    shift1DIter (k + 1) u n = shift1D (shift1DIter k u) n := by
  simp only [shift1DIter, shift1D, Nat.cast_add, Nat.cast_one]; ring_nf
/-- Bidirectional solver for the 1D homogeneous first-order multiplicative recurrence
`u (n + 1) = r n * u n` with initial value `u 0 = u₀`. -/
noncomputable def solveRec1D (r : ℤ → ℝ) (u₀ : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then u₀ * ∏ i ∈ Finset.range n.toNat, r (i : ℤ)
  else u₀ * (∏ i ∈ Finset.range (-n).toNat, r (-1 - (i : ℤ)))⁻¹
@[simp, grind =]
theorem solveRec1D_zero (r : ℤ → ℝ) (u₀ : ℝ) : solveRec1D r u₀ 0 = u₀ := by simp [solveRec1D]
theorem solveRec1D_mul (r : ℤ → ℝ) (u₀ c : ℝ) (n : ℤ) :
    solveRec1D r (u₀ * c) n = solveRec1D r u₀ n * c := by unfold solveRec1D; split_ifs <;> ring
theorem solveRec1D_eq_mul_one (r : ℤ → ℝ) (u₀ : ℝ) (n : ℤ) :
    solveRec1D r u₀ n = u₀ * solveRec1D r 1 n := by simpa [mul_comm] using solveRec1D_mul r 1 u₀ n
theorem solveRec1D_add_one {r : ℤ → ℝ} (hr : ∀ n, r n ≠ 0) (u₀ : ℝ) (n : ℤ) :
    solveRec1D r u₀ (n + 1) = r n * solveRec1D r u₀ n := by
  unfold solveRec1D; split_ifs with h1 h2 h2
  · have htoNat : (n + 1).toNat = n.toNat + 1 := by omega
    rw [htoNat, Finset.prod_range_succ, Int.toNat_of_nonneg h2]; ring
  · have hn1 : n = -1 := by omega
    subst hn1; have h0 : ((-1 + 1 : ℤ)).toNat = 0 := rfl; have h1' : (-(-1 : ℤ)).toNat = 1 := rfl
    rw [h0, h1', Finset.range_zero, Finset.prod_empty, Finset.range_one, Finset.prod_singleton]
    simp only [Nat.cast_zero, sub_zero, mul_one]; have := hr (-1); field_simp
  · omega
  · have htoNat : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    have hcast : -1 - (((-(n + 1)).toNat : ℕ) : ℤ) = n := by omega
    rw [htoNat, Finset.prod_range_succ, hcast, mul_inv]
    calc
      u₀ * (∏ i ∈ Finset.range (-(n + 1)).toNat, r (-1 - (i : ℤ)))⁻¹ =
          u₀ * (∏ i ∈ Finset.range (-(n + 1)).toNat, r (-1 - (i : ℤ)))⁻¹ * (r n * (r n)⁻¹) := by
        rw [mul_inv_cancel₀ (hr n), mul_one]
      _ = r n * (u₀ * ((∏ i ∈ Finset.range (-(n + 1)).toNat, r (-1 - (i : ℤ)))⁻¹ * (r n)⁻¹)) := by
        ring
theorem solveRec1D_sub_one {r : ℤ → ℝ} (hr : ∀ n, r n ≠ 0) (u₀ : ℝ) (n : ℤ) :
    solveRec1D r u₀ (n - 1) = (r (n - 1))⁻¹ * solveRec1D r u₀ n := by
  have h := solveRec1D_add_one hr u₀ (n - 1); have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at h; rw [h, ← mul_assoc, inv_mul_cancel₀ (hr (n - 1)), one_mul]
theorem solveRec1D_ne_zero {r : ℤ → ℝ} (hr : ∀ n, r n ≠ 0) {u₀ : ℝ} (hu₀ : u₀ ≠ 0) (n : ℤ) :
    solveRec1D r u₀ n ≠ 0 := by
  unfold solveRec1D; split_ifs
  · exact mul_ne_zero hu₀ (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hr (i : ℤ)))
  · exact mul_ne_zero hu₀ (inv_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hr (-1 - (i : ℤ)))))
/-- Uniqueness of solutions to the 1D homogeneous first-order recurrence `u (n + 1) = r n * u n`
across all integers `n : ℤ`. -/
theorem eq_solveRec1D_of_add_one {r u : ℤ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hu : ∀ n, u (n + 1) = r n * u n) (n : ℤ) : u n = solveRec1D r (u 0) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k hk => rw [hu (k : ℤ), hk, solveRec1D_add_one hr (u 0) (k : ℤ)]
  | pred k hk =>
    have hstep := hu (-(k : ℤ) - 1); have hidx : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    rw [hidx] at hstep
    have hu_pred : u (-(k : ℤ) - 1) = (r (-(k : ℤ) - 1))⁻¹ * u (-(k : ℤ)) := by
      rw [hstep, ← mul_assoc, inv_mul_cancel₀ (hr (-(k : ℤ) - 1)), one_mul]
    rw [hu_pred, hk, ← solveRec1D_sub_one hr (u 0) (-(k : ℤ))]
/-- Bidirectional 1D additive antidifference operator solving `F (n + 1) - F n = g n` with
`F 0 = 0`. -/
noncomputable def antidiff1D (g : ℤ → ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then ∑ i ∈ Finset.range n.toNat, g (i : ℤ)
  else -∑ i ∈ Finset.range (-n).toNat, g (-1 - (i : ℤ))
@[simp, grind =] theorem antidiff1D_zero (g : ℤ → ℝ) : antidiff1D g 0 = 0 := by simp [antidiff1D]
theorem antidiff1D_add_one (g : ℤ → ℝ) (n : ℤ) : antidiff1D g (n + 1) - antidiff1D g n = g n := by
  unfold antidiff1D; split_ifs with h1 h2 h2
  · have htoNat : (n + 1).toNat = n.toNat + 1 := by omega
    rw [htoNat, Finset.sum_range_succ, Int.toNat_of_nonneg h2]; ring
  · have hn1 : n = -1 := by omega
    subst hn1; have h0 : ((-1 + 1 : ℤ)).toNat = 0 := rfl; have h1' : (-(-1 : ℤ)).toNat = 1 := rfl
    rw [h0, h1', Finset.range_zero, Finset.sum_empty, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, sub_zero]; ring
  · omega
  · have htoNat : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    have hcast : -1 - (((-(n + 1)).toNat : ℕ) : ℤ) = n := by omega
    rw [htoNat, Finset.sum_range_succ, hcast]; ring
theorem antidiff1D_add_one_eq (g : ℤ → ℝ) (n : ℤ) :
    antidiff1D g (n + 1) = antidiff1D g n + g n := by linarith [antidiff1D_add_one g n]
/-- Uniqueness of the 1D antidifference up to an additive constant `f 0`. -/
theorem eq_add_antidiff1D_of_sub_eq {f g : ℤ → ℝ} (hf : ∀ n, f (n + 1) - f n = g n) (n : ℤ) :
    f n = f 0 + antidiff1D g n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k hk => linarith [hf (k : ℤ), antidiff1D_add_one_eq g (k : ℤ)]
  | pred k hk =>
    have hstep := hf (-(k : ℤ) - 1); have hant := antidiff1D_add_one g (-(k : ℤ) - 1)
    have hidx : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    rw [hidx] at hstep hant; linarith
/-- Particular solver for the 1D inhomogeneous first-order recurrence `u (n + 1) = r n * u n + g n`
with initial value `u 0 = 0`, constructed via discrete variation of parameters. -/
noncomputable def solveInhom1D (r g : ℤ → ℝ) (n : ℤ) : ℝ :=
  solveRec1D r 1 n * antidiff1D (fun k ↦ g k / solveRec1D r 1 (k + 1)) n
@[simp, grind =]
theorem solveInhom1D_zero (r g : ℤ → ℝ) : solveInhom1D r g 0 = 0 := by simp [solveInhom1D]
theorem solveInhom1D_add_one {r : ℤ → ℝ} (hr : ∀ n, r n ≠ 0) (g : ℤ → ℝ) (n : ℤ) :
    solveInhom1D r g (n + 1) = r n * solveInhom1D r g n + g n := by
  simp only [solveInhom1D, antidiff1D_add_one_eq]; have hrec := solveRec1D_add_one hr 1 n
  have hne : solveRec1D r 1 (n + 1) ≠ 0 := solveRec1D_ne_zero hr one_ne_zero (n + 1)
  calc
    solveRec1D r 1 (n + 1) *
        (antidiff1D (fun k ↦ g k / solveRec1D r 1 (k + 1)) n + g n / solveRec1D r 1 (n + 1)) =
        solveRec1D r 1 (n + 1) * antidiff1D (fun k ↦ g k / solveRec1D r 1 (k + 1)) n +
          solveRec1D r 1 (n + 1) * (g n / solveRec1D r 1 (n + 1)) := by ring
    _ = r n * (solveRec1D r 1 n * antidiff1D (fun k ↦ g k / solveRec1D r 1 (k + 1)) n) + g n := by
      rw [mul_div_cancel₀ _ hne, hrec]; ring
/-- General solution representation for a 1D inhomogeneous first-order linear recurrence
`u (n + 1) = r n * u n + g n` on `ℤ`. -/
theorem eq_solveRec1D_add_solveInhom1D_of_add_one {r g u : ℤ → ℝ} (hr : ∀ n, r n ≠ 0)
    (hu : ∀ n, u (n + 1) = r n * u n + g n) (n : ℤ) :
    u n = solveRec1D r (u 0) n + solveInhom1D r g n := by
  have hdiff : ∀ k, (u - solveInhom1D r g) (k + 1) = r k * (u - solveInhom1D r g) k := fun k ↦ by
    simp only [Pi.sub_apply, hu k, solveInhom1D_add_one hr g k]; ring
  have hhom := eq_solveRec1D_of_add_one hr hdiff n
  simp only [Pi.sub_apply, solveInhom1D_zero, sub_zero] at hhom; linarith
/-- Pointwise linear independence of shifted evaluations on `ℤ → ℝ`. -/
theorem eq_zero_of_sum_shift_pointwise {k : ℕ} {B : Fin k → ℝ} (m : ℤ)
    (h : ∀ M : ℤ → ℝ, ∑ j : Fin k, B j * M (m + (j.val : ℤ)) = 0) (j : Fin k) : B j = 0 := by
  have htest := h (fun x ↦ if x = m + (j.val : ℤ) then 1 else 0)
  have hsum : (∑ j' : Fin k, B j' * (if m + (j'.val : ℤ) = m + (j.val : ℤ) then (1 : ℝ) else 0)) =
      B j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; split_ifs with heq
      · exfalso; apply hj'; ext; omega
      · ring
    · intro hjmem; exact (hjmem (Finset.mem_univ j)).elim
  linarith
/-- Linear independence of shifted evaluations on `ℤ → ℝ`. -/
theorem eq_zero_of_sum_shift_eq_zero {r : ℕ} {B : Fin (r + 1) → ℝ}
    (h : ∀ M : ℤ → ℝ, ∀ m : ℤ, ∑ j : Fin (r + 1), B j * M (m + (j.val : ℤ)) = 0)
    (j : Fin (r + 1)) : B j = 0 :=
  eq_zero_of_sum_shift_pointwise 0 (fun M ↦ h M 0) j
/-- Lattice version of linear independence of shifted evaluations in the second variable `m`. -/
theorem eq_zero_of_sum_shiftM_eq_zero {k : ℕ} {B : Fin k → ℤ → ℤ → ℝ}
    (h : ∀ M : ℤ → ℝ, ∀ n m : ℤ, ∑ j : Fin k, B j n m * M (m + (j.val : ℤ)) = 0)
    (j : Fin k) (n m : ℤ) : B j n m = 0 :=
  eq_zero_of_sum_shift_pointwise m (fun M ↦ h M n m) j
/-- Lattice version of linear independence of shifted evaluations in the first variable `n`. -/
theorem eq_zero_of_sum_shiftN_eq_zero {k : ℕ} {A : Fin k → ℤ → ℤ → ℝ}
    (h : ∀ N : ℤ → ℝ, ∀ n m : ℤ, ∑ i : Fin k, A i n m * N (n + (i.val : ℤ)) = 0)
    (i : Fin k) (n m : ℤ) : A i n m = 0 :=
  eq_zero_of_sum_shift_pointwise n (fun N ↦ h N n m) i
/-- Joint linear independence of shifted evaluations in `N (n + i)` and `M (m + j)`. -/
theorem eq_zero_of_sum_shiftN_add_sum_shiftM_eq_zero {k₁ k₂ : ℕ}
    {A : Fin k₁ → ℤ → ℤ → ℝ} {B : Fin k₂ → ℤ → ℤ → ℝ}
    (h : ∀ N M : ℤ → ℝ, ∀ n m : ℤ,
      (∑ i : Fin k₁, A i n m * N (n + (i.val : ℤ))) +
        (∑ j : Fin k₂, B j n m * M (m + (j.val : ℤ))) = 0) :
    (∀ i n m, A i n m = 0) ∧ (∀ j n m, B j n m = 0) := by
  refine ⟨fun i n m ↦ eq_zero_of_sum_shiftN_eq_zero (fun N n' m' ↦ ?_) i n m,
    fun j n m ↦ eq_zero_of_sum_shiftM_eq_zero (fun M n' m' ↦ ?_) j n m⟩
  · simpa using h N (fun _ ↦ 0) n' m'
  · simpa using h (fun _ ↦ 0) M n' m'

/-! ## 2. 2D Lattice Shifts, First-Order Operators, and `DiscreteHyperbolicOp` -/
/-- Shift operator `T_n` in the first lattice coordinate: `(T_n ψ)_{n,m} = ψ_{n+1,m}`. -/
def shiftN (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ := ψ (n + 1) m
@[simp, grind =] theorem shiftN_apply (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : shiftN ψ n m = ψ (n + 1) m := rfl
/-- Shift operator `T_m` in the second lattice coordinate: `(T_m ψ)_{n,m} = ψ_{n,m+1}`. -/
def shiftM (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ := ψ n (m + 1)
@[simp, grind =] theorem shiftM_apply (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : shiftM ψ n m = ψ n (m + 1) := rfl
@[simp, grind =]
theorem shiftN_shiftM (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : shiftN (shiftM ψ) n m = ψ (n + 1) (m + 1) := rfl
@[simp, grind =]
theorem shiftM_shiftN (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : shiftM (shiftN ψ) n m = ψ (n + 1) (m + 1) := rfl
/-- First-order difference operator `(T_n + b) ψ_{n,m} = ψ_{n+1,m} + b_{n,m} ψ_{n,m}` in `n`. -/
def opN (b : ℤ → ℤ → ℝ) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ := ψ (n + 1) m + b n m * ψ n m
@[simp, grind =] theorem opN_apply (b : ℤ → ℤ → ℝ) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) :
    opN b ψ n m = ψ (n + 1) m + b n m * ψ n m := rfl
/-- First-order difference operator `(T_m + a) ψ_{n,m} = ψ_{n,m+1} + a_{n,m} ψ_{n,m}` in `m`. -/
def opM (a : ℤ → ℤ → ℝ) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ := ψ n (m + 1) + a n m * ψ n m
@[simp, grind =] theorem opM_apply (a : ℤ → ℤ → ℝ) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) :
    opM a ψ n m = ψ n (m + 1) + a n m * ψ n m := rfl
/-- A purely discrete second-order linear hyperbolic difference operator
`L = T_n T_m + a_{n,m} T_n + b_{n,m} T_m + c_{n,m}` on the 2D integer lattice `ℤ × ℤ`. -/
@[ext]
structure DiscreteHyperbolicOp where
  /-- Coefficient `a_{n,m}` of the shift `T_n`. -/
  a : ℤ → ℤ → ℝ
  /-- Coefficient `b_{n,m}` of the shift `T_m`. -/
  b : ℤ → ℤ → ℝ
  /-- Zero-order coefficient `c_{n,m}`. -/
  c : ℤ → ℤ → ℝ

namespace DiscreteHyperbolicOp
/-- Evaluation of `L` on `ψ : ℤ → ℤ → ℝ`:
`(L ψ)_{n,m} = ψ_{n+1,m+1} + a_{n,m} ψ_{n+1,m} + b_{n,m} ψ_{n,m+1} + c_{n,m} ψ_{n,m}`. -/
def eval (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  ψ (n + 1) (m + 1) + L.a n m * ψ (n + 1) m + L.b n m * ψ n (m + 1) + L.c n m * ψ n m
@[simp, grind =] theorem eval_apply (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.eval ψ n m =
      ψ (n + 1) (m + 1) + L.a n m * ψ (n + 1) m + L.b n m * ψ n (m + 1) + L.c n m * ψ n m := rfl
theorem eval_zero (L : DiscreteHyperbolicOp) (n m : ℤ) : L.eval 0 n m = 0 := by simp [eval]
/-- Predicate stating that `ψ : ℤ → ℤ → ℝ` solves `L ψ = 0` on `ℤ × ℤ`. -/
def IsSolution (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) : Prop := ∀ n m : ℤ, L.eval ψ n m = 0
@[simp, grind =] theorem isSolution_iff (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) :
    L.IsSolution ψ ↔ ∀ n m : ℤ, L.eval ψ n m = 0 := Iff.rfl
theorem isSolution_zero (L : DiscreteHyperbolicOp) : L.IsSolution 0 := fun _ _ ↦ by simp
/-- Standing non-degeneracy condition: `a_{n,m}` and `b_{n,m}` vanish nowhere on `ℤ × ℤ`. -/
def IsNonDegenerate (L : DiscreteHyperbolicOp) : Prop :=
  (∀ n m : ℤ, L.a n m ≠ 0) ∧ (∀ n m : ℤ, L.b n m ≠ 0)
@[simp, grind =] theorem isNonDegenerate_iff (L : DiscreteHyperbolicOp) :
    L.IsNonDegenerate ↔ (∀ n m : ℤ, L.a n m ≠ 0) ∧ (∀ n m : ℤ, L.b n m ≠ 0) := Iff.rfl
/-- Strict non-degeneracy condition: `a_{n,m}`, `b_{n,m}`, and `c_{n,m}` vanish nowhere. -/
def IsStrictlyNonDegenerate (L : DiscreteHyperbolicOp) : Prop :=
  L.IsNonDegenerate ∧ ∀ n m : ℤ, L.c n m ≠ 0
@[simp, grind =] theorem isStrictlyNonDegenerate_iff (L : DiscreteHyperbolicOp) :
    L.IsStrictlyNonDegenerate ↔ L.IsNonDegenerate ∧ ∀ n m : ℤ, L.c n m ≠ 0 := Iff.rfl
/-- The first discrete Laplace invariant `k_{n,m} = c_{n,m} / (a_{n-1,m} b_{n,m}) - 1`. -/
noncomputable def kInv (L : DiscreteHyperbolicOp) (n m : ℤ) : ℝ :=
  L.c n m / (L.a (n - 1) m * L.b n m) - 1
@[simp, grind =] theorem kInv_apply (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.kInv n m = L.c n m / (L.a (n - 1) m * L.b n m) - 1 := rfl
/-- The second discrete Laplace invariant `h_{n,m} = c_{n,m} / (a_{n,m} b_{n,m-1}) - 1`. -/
noncomputable def hInv (L : DiscreteHyperbolicOp) (n m : ℤ) : ℝ :=
  L.c n m / (L.a n m * L.b n (m - 1)) - 1
@[simp, grind =] theorem hInv_apply (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.hInv n m = L.c n m / (L.a n m * L.b n (m - 1)) - 1 := rfl
/-- Unnormalized polynomial residual `\tilde k_{n,m} = c_{n,m} - a_{n-1,m} b_{n,m}`. -/
def kTilde (L : DiscreteHyperbolicOp) (n m : ℤ) : ℝ := L.c n m - L.a (n - 1) m * L.b n m
@[simp, grind =] theorem kTilde_apply (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.kTilde n m = L.c n m - L.a (n - 1) m * L.b n m := rfl
/-- Unnormalized polynomial residual `\tilde h_{n,m} = c_{n,m} - a_{n,m} b_{n,m-1}`. -/
def hTilde (L : DiscreteHyperbolicOp) (n m : ℤ) : ℝ := L.c n m - L.a n m * L.b n (m - 1)
@[simp, grind =] theorem hTilde_apply (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.hTilde n m = L.c n m - L.a n m * L.b n (m - 1) := rfl
theorem one_add_kInv (L : DiscreteHyperbolicOp) (n m : ℤ) :
    1 + L.kInv n m = L.c n m / (L.a (n - 1) m * L.b n m) := by simp only [kInv]; ring
theorem one_add_hInv (L : DiscreteHyperbolicOp) (n m : ℤ) :
    1 + L.hInv n m = L.c n m / (L.a n m * L.b n (m - 1)) := by simp only [hInv]; ring
theorem kTilde_eq_mul_kInv (L : DiscreteHyperbolicOp) {n m : ℤ}
    (ha : L.a (n - 1) m ≠ 0) (hb : L.b n m ≠ 0) :
    L.kTilde n m = L.a (n - 1) m * L.b n m * L.kInv n m := by simp only [kTilde, kInv]; field_simp
theorem hTilde_eq_mul_hInv (L : DiscreteHyperbolicOp) {n m : ℤ}
    (ha : L.a n m ≠ 0) (hb : L.b n (m - 1) ≠ 0) :
    L.hTilde n m = L.a n m * L.b n (m - 1) * L.hInv n m := by simp only [hTilde, hInv]; field_simp
theorem kInv_eq_zero_iff_kTilde_eq_zero (L : DiscreteHyperbolicOp) {n m : ℤ}
    (ha : L.a (n - 1) m ≠ 0) (hb : L.b n m ≠ 0) : L.kInv n m = 0 ↔ L.kTilde n m = 0 := by
  rw [L.kTilde_eq_mul_kInv ha hb, mul_eq_zero]; have := mul_ne_zero ha hb; tauto
theorem hInv_eq_zero_iff_hTilde_eq_zero (L : DiscreteHyperbolicOp) {n m : ℤ}
    (ha : L.a n m ≠ 0) (hb : L.b n (m - 1) ≠ 0) : L.hInv n m = 0 ↔ L.hTilde n m = 0 := by
  rw [L.hTilde_eq_mul_hInv ha hb, mul_eq_zero]; have := mul_ne_zero ha hb; tauto
/-- The forward first-order Darboux--Laplace operator `D = T_n + b_{n,m-1}`. -/
def forwardDarbouxOp (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  ψ (n + 1) m + L.b n (m - 1) * ψ n m
@[simp, grind =] theorem forwardDarbouxOp_apply (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ)
    (n m : ℤ) : L.forwardDarbouxOp ψ n m = ψ (n + 1) m + L.b n (m - 1) * ψ n m := rfl
/-- The backward first-order Darboux--Laplace operator `D' = T_m + a_{n-1,m}`. -/
def backwardDarbouxOp (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  ψ n (m + 1) + L.a (n - 1) m * ψ n m
@[simp, grind =] theorem backwardDarbouxOp_apply (L : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ)
    (n m : ℤ) : L.backwardDarbouxOp ψ n m = ψ n (m + 1) + L.a (n - 1) m * ψ n m := rfl
/-- First factorization identity in terms of `kTilde`:
`L = (T_n + b_{n,m})(T_m + a_{n-1,m}) + \tilde k_{n,m}`. -/
theorem eval_eq_opN_backwardDarbouxOp_add_kTilde (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.eval ψ n m = opN L.b (L.backwardDarbouxOp ψ) n m + L.kTilde n m * ψ n m := by
  simp only [eval, opN, backwardDarbouxOp, kTilde, add_sub_cancel_right]; ring
/-- First factorization identity in terms of `kInv`:
`L = (T_n + b_{n,m})(T_m + a_{n-1,m}) + a_{n-1,m} b_{n,m} k_{n,m}`. -/
theorem eval_eq_opN_backwardDarbouxOp_add_kInv (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (ha : L.a (n - 1) m ≠ 0) (hb : L.b n m ≠ 0) :
    L.eval ψ n m =
      opN L.b (L.backwardDarbouxOp ψ) n m + L.a (n - 1) m * L.b n m * L.kInv n m * ψ n m := by
  rw [L.eval_eq_opN_backwardDarbouxOp_add_kTilde, L.kTilde_eq_mul_kInv ha hb]
theorem eval_eq_opN_backwardDarbouxOp_of_kTilde_eq_zero (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (hk : L.kTilde n m = 0) :
    L.eval ψ n m = opN L.b (L.backwardDarbouxOp ψ) n m := by
  rw [L.eval_eq_opN_backwardDarbouxOp_add_kTilde, hk, zero_mul, add_zero]
theorem eval_eq_opN_backwardDarbouxOp_of_kInv_eq_zero (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (ha : L.a (n - 1) m ≠ 0) (hb : L.b n m ≠ 0) (hk : L.kInv n m = 0) :
    L.eval ψ n m = opN L.b (L.backwardDarbouxOp ψ) n m := by
  rw [L.eval_eq_opN_backwardDarbouxOp_add_kInv ψ ha hb, hk, mul_zero, zero_mul, add_zero]
/-- Second factorization identity in terms of `hTilde`:
`L = (T_m + a_{n,m})(T_n + b_{n,m-1}) + \tilde h_{n,m}`. -/
theorem eval_eq_opM_forwardDarbouxOp_add_hTilde (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.eval ψ n m = opM L.a (L.forwardDarbouxOp ψ) n m + L.hTilde n m * ψ n m := by
  simp only [eval, opM, forwardDarbouxOp, hTilde, add_sub_cancel_right]; ring
/-- Second factorization identity in terms of `hInv`:
`L = (T_m + a_{n,m})(T_n + b_{n,m-1}) + a_{n,m} b_{n,m-1} h_{n,m}`. -/
theorem eval_eq_opM_forwardDarbouxOp_add_hInv (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (ha : L.a n m ≠ 0) (hb : L.b n (m - 1) ≠ 0) :
    L.eval ψ n m =
      opM L.a (L.forwardDarbouxOp ψ) n m + L.a n m * L.b n (m - 1) * L.hInv n m * ψ n m := by
  rw [L.eval_eq_opM_forwardDarbouxOp_add_hTilde, L.hTilde_eq_mul_hInv ha hb]
theorem eval_eq_opM_forwardDarbouxOp_of_hTilde_eq_zero (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (hh : L.hTilde n m = 0) :
    L.eval ψ n m = opM L.a (L.forwardDarbouxOp ψ) n m := by
  rw [L.eval_eq_opM_forwardDarbouxOp_add_hTilde, hh, zero_mul, add_zero]
theorem eval_eq_opM_forwardDarbouxOp_of_hInv_eq_zero (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (ha : L.a n m ≠ 0) (hb : L.b n (m - 1) ≠ 0) (hh : L.hInv n m = 0) :
    L.eval ψ n m = opM L.a (L.forwardDarbouxOp ψ) n m := by
  rw [L.eval_eq_opM_forwardDarbouxOp_add_hInv ψ ha hb, hh, mul_zero, zero_mul, add_zero]

/-! ## 3. Gauge Transformations and Characterization of Laplace Invariants -/
/-- Gauge transformation `\bar L = \omega_{n+1,m+1}^{-1} L \omega_{n,m}` by `ω : ℤ → ℤ → ℝ`. -/
noncomputable def gaugeTransform (L : DiscreteHyperbolicOp) (ω : ℤ → ℤ → ℝ) :
    DiscreteHyperbolicOp where
  a n m := L.a n m * ω (n + 1) m / ω (n + 1) (m + 1)
  b n m := L.b n m * ω n (m + 1) / ω (n + 1) (m + 1)
  c n m := L.c n m * ω n m / ω (n + 1) (m + 1)
@[simp, grind =] theorem gaugeTransform_a (L : DiscreteHyperbolicOp) (ω : ℤ → ℤ → ℝ) (n m : ℤ) :
    (L.gaugeTransform ω).a n m = L.a n m * ω (n + 1) m / ω (n + 1) (m + 1) := rfl
@[simp, grind =] theorem gaugeTransform_b (L : DiscreteHyperbolicOp) (ω : ℤ → ℤ → ℝ) (n m : ℤ) :
    (L.gaugeTransform ω).b n m = L.b n m * ω n (m + 1) / ω (n + 1) (m + 1) := rfl
@[simp, grind =] theorem gaugeTransform_c (L : DiscreteHyperbolicOp) (ω : ℤ → ℤ → ℝ) (n m : ℤ) :
    (L.gaugeTransform ω).c n m = L.c n m * ω n m / ω (n + 1) (m + 1) := rfl
theorem gaugeTransform_isNonDegenerate {L : DiscreteHyperbolicOp} {ω : ℤ → ℤ → ℝ}
    (hL : L.IsNonDegenerate) (hω : ∀ n m, ω n m ≠ 0) : (L.gaugeTransform ω).IsNonDegenerate :=
  ⟨fun n m ↦ div_ne_zero (mul_ne_zero (hL.1 n m) (hω (n + 1) m)) (hω (n + 1) (m + 1)),
   fun n m ↦ div_ne_zero (mul_ne_zero (hL.2 n m) (hω n (m + 1))) (hω (n + 1) (m + 1))⟩
theorem gaugeTransform_isStrictlyNonDegenerate {L : DiscreteHyperbolicOp} {ω : ℤ → ℤ → ℝ}
    (hL : L.IsStrictlyNonDegenerate) (hω : ∀ n m, ω n m ≠ 0) :
    (L.gaugeTransform ω).IsStrictlyNonDegenerate :=
  ⟨L.gaugeTransform_isNonDegenerate hL.1 hω,
   fun n m ↦ div_ne_zero (mul_ne_zero (hL.2 n m) (hω n m)) (hω (n + 1) (m + 1))⟩
/-- Operator conjugation identity: `(\bar L ψ)_{n,m} = \omega_{n+1,m+1}^{-1} (L (\omega ψ))_{n,m}`.
-/
theorem gaugeTransform_eval (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (hω : ω (n + 1) (m + 1) ≠ 0) :
    (L.gaugeTransform ω).eval ψ n m =
      (ω (n + 1) (m + 1))⁻¹ * L.eval (fun n' m' ↦ ω n' m' * ψ n' m') n m := by
  simp only [eval, gaugeTransform]; field_simp
theorem gaugeTransform_isSolution_iff (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (hω : ∀ n m, ω n m ≠ 0) (ψ : ℤ → ℤ → ℝ) :
    (L.gaugeTransform ω).IsSolution ψ ↔ L.IsSolution (fun n m ↦ ω n m * ψ n m) := by
  simp only [IsSolution]; refine ⟨fun h n m ↦ ?_, fun h n m ↦ ?_⟩
  · have hev := L.gaugeTransform_eval ψ (hω (n + 1) (m + 1))
    rw [h n m] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (inv_ne_zero (hω (n + 1) (m + 1)))
  · rw [L.gaugeTransform_eval ψ (hω (n + 1) (m + 1)), h n m, mul_zero]
/-- Under a gauge transformation, `kTilde` scales by `\omega_{n,m} / \omega_{n+1,m+1}`. -/
theorem gaugeTransform_kTilde (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    {n m : ℤ} (hω : ω n (m + 1) ≠ 0) :
    (L.gaugeTransform ω).kTilde n m = (ω n m / ω (n + 1) (m + 1)) * L.kTilde n m := by
  simp only [kTilde, gaugeTransform, sub_add_cancel]
  by_cases hω1 : ω (n + 1) (m + 1) = 0 <;> [simp [hω1]; field_simp]
/-- Under a gauge transformation, `hTilde` scales by `\omega_{n,m} / \omega_{n+1,m+1}`. -/
theorem gaugeTransform_hTilde (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    {n m : ℤ} (hω : ω (n + 1) m ≠ 0) :
    (L.gaugeTransform ω).hTilde n m = (ω n m / ω (n + 1) (m + 1)) * L.hTilde n m := by
  simp only [hTilde, gaugeTransform, sub_add_cancel]
  by_cases hω1 : ω (n + 1) (m + 1) = 0 <;> [simp [hω1]; field_simp]
/-- Gauge invariance of the first discrete Laplace invariant `kInv`. -/
theorem gaugeTransform_kInv (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (hω : ∀ n m, ω n m ≠ 0) (n m : ℤ) : (L.gaugeTransform ω).kInv n m = L.kInv n m := by
  simp only [kInv, gaugeTransform, sub_add_cancel]
  have := hω n m; have := hω n (m + 1); have := hω (n + 1) (m + 1)
  by_cases ha : L.a (n - 1) m = 0
  · simp [ha]
  · by_cases hb : L.b n m = 0 <;> [simp [hb]; field_simp]
/-- Gauge invariance of the second discrete Laplace invariant `hInv`. -/
theorem gaugeTransform_hInv (L : DiscreteHyperbolicOp) {ω : ℤ → ℤ → ℝ}
    (hω : ∀ n m, ω n m ≠ 0) (n m : ℤ) : (L.gaugeTransform ω).hInv n m = L.hInv n m := by
  simp only [hInv, gaugeTransform, sub_add_cancel]
  have := hω n m; have := hω (n + 1) m; have := hω (n + 1) (m + 1)
  by_cases ha : L.a n m = 0
  · simp [ha]
  · by_cases hb : L.b n (m - 1) = 0 <;> [simp [hb]; field_simp]
/-- Two strictly non-degenerate hyperbolic second-order difference operators `L` and `Lbar` have
the same discrete Laplace invariants `\bar k = k` and `\bar h = h` if and only if they are related
by a non-vanishing gauge transformation `\bar L = \omega_{n+1,m+1}^{-1} L \omega_{n,m}`. -/
theorem kInv_and_hInv_eq_iff_exists_gaugeTransform {L Lbar : DiscreteHyperbolicOp}
    (hL : L.IsStrictlyNonDegenerate) (hLbar : Lbar.IsStrictlyNonDegenerate) :
    ((∀ n m, Lbar.kInv n m = L.kInv n m) ∧ (∀ n m, Lbar.hInv n m = L.hInv n m)) ↔
      ∃ ω : ℤ → ℤ → ℝ, (∀ n m, ω n m ≠ 0) ∧ Lbar = L.gaugeTransform ω := by
  constructor
  · rintro ⟨hk, hh⟩
    let Rm : ℤ → ℤ → ℝ := fun n m ↦ L.a (n - 1) m / Lbar.a (n - 1) m
    let Rn : ℤ → ℤ → ℝ := fun n m ↦ L.b n (m - 1) / Lbar.b n (m - 1)
    have hRm_ne : ∀ n m, Rm n m ≠ 0 := fun n m ↦
      div_ne_zero (hL.1.1 (n - 1) m) (hLbar.1.1 (n - 1) m)
    have hRn_ne : ∀ n m, Rn n m ≠ 0 := fun n m ↦
      div_ne_zero (hL.1.2 n (m - 1)) (hLbar.1.2 n (m - 1))
    have hcompat : ∀ n m, Rn n (m + 1) * Rm n m = Rm (n + 1) m * Rn n m := fun n m ↦ by
      have hk1 : 1 + Lbar.kInv n m = 1 + L.kInv n m := by rw [hk n m]
      have hh1 : 1 + Lbar.hInv n m = 1 + L.hInv n m := by rw [hh n m]
      rw [Lbar.one_add_kInv, L.one_add_kInv] at hk1; rw [Lbar.one_add_hInv, L.one_add_hInv] at hh1
      have hLa1 := hL.1.1 (n - 1) m; have hLb1 := hL.1.2 n m
      have hLa2 := hL.1.1 n m; have hLb2 := hL.1.2 n (m - 1); have hLc := hL.2 n m
      have hBa1 := hLbar.1.1 (n - 1) m; have hBb1 := hLbar.1.2 n m
      have hBa2 := hLbar.1.1 n m; have hBb2 := hLbar.1.2 n (m - 1)
      dsimp only [Rm, Rn]; simp only [add_sub_cancel_right]
      have hk_mul := (div_eq_div_iff (mul_ne_zero hBa1 hBb1) (mul_ne_zero hLa1 hLb1)).mp hk1
      have hh_mul := (div_eq_div_iff (mul_ne_zero hBa2 hBb2) (mul_ne_zero hLa2 hLb2)).mp hh1
      have hcross :
          L.c n m * (Lbar.a (n - 1) m * Lbar.b n m) * (L.a n m * L.b n (m - 1)) =
            L.c n m * (Lbar.a n m * Lbar.b n (m - 1)) * (L.a (n - 1) m * L.b n m) := by
        calc
          L.c n m * (Lbar.a (n - 1) m * Lbar.b n m) * (L.a n m * L.b n (m - 1)) =
              Lbar.c n m * (L.a (n - 1) m * L.b n m) * (L.a n m * L.b n (m - 1)) := by rw [← hk_mul]
          _ = Lbar.c n m * (L.a n m * L.b n (m - 1)) * (L.a (n - 1) m * L.b n m) := by ring
          _ = L.c n m * (Lbar.a n m * Lbar.b n (m - 1)) * (L.a (n - 1) m * L.b n m) := by
            rw [hh_mul]
      have hcancel := mul_left_cancel₀ hLc (by linarith :
        L.c n m * ((Lbar.a (n - 1) m * Lbar.b n m) * (L.a n m * L.b n (m - 1))) =
          L.c n m * ((Lbar.a n m * Lbar.b n (m - 1)) * (L.a (n - 1) m * L.b n m)))
      rw [div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hBb1 hBa1) (mul_ne_zero hBa2 hBb2)]; linarith
    let ω₀ : ℤ → ℝ := solveRec1D (fun n' ↦ Rn n' 0) 1
    let ω : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun m' ↦ Rm n m') (ω₀ n) m
    have hω₀_ne : ∀ n, ω₀ n ≠ 0 := solveRec1D_ne_zero (fun n' ↦ hRn_ne n' 0) one_ne_zero
    have hω_ne : ∀ n m, ω n m ≠ 0 := fun n m ↦
      solveRec1D_ne_zero (fun m' ↦ hRm_ne n m') (hω₀_ne n) m
    have hω_step_m : ∀ n m, ω n (m + 1) = Rm n m * ω n m := fun n m ↦
      solveRec1D_add_one (fun m' ↦ hRm_ne n m') (ω₀ n) m
    have hω_step_n : ∀ n m, ω (n + 1) m = Rn n m * ω n m := fun n m ↦ by
      let u : ℤ → ℝ := fun m' ↦ Rn n m' * ω n m'
      have hu0 : u 0 = ω₀ (n + 1) := by
        dsimp only [u, ω, ω₀]; rw [solveRec1D_zero, solveRec1D_add_one (fun n' ↦ hRn_ne n' 0) 1 n]
      have hu_step : ∀ m', u (m' + 1) = Rm (n + 1) m' * u m' := fun m' ↦ by
        dsimp only [u]; rw [hω_step_m n m', ← mul_assoc, hcompat n m', mul_assoc]
      have hu_eq := eq_solveRec1D_of_add_one (fun m' ↦ hRm_ne (n + 1) m') hu_step m
      rw [hu0] at hu_eq; exact hu_eq.symm
    refine ⟨ω, hω_ne, ?_⟩; ext n m
    · simp only [gaugeTransform_a]
      have hstep := hω_step_m (n + 1) m; dsimp only [Rm] at hstep
      simp only [add_sub_cancel_right] at hstep
      have := hL.1.1 n m; have := hLbar.1.1 n m; have := hω_ne (n + 1) m; rw [hstep]; field_simp
    · simp only [gaugeTransform_b]
      have hstep := hω_step_n n (m + 1); dsimp only [Rn] at hstep
      simp only [add_sub_cancel_right] at hstep
      have := hL.1.2 n m; have := hLbar.1.2 n m; have := hω_ne n (m + 1); rw [hstep]; field_simp
    · simp only [gaugeTransform_c]
      have hstep_m := hω_step_m (n + 1) m; have hstep_n := hω_step_n n m
      dsimp only [Rm] at hstep_m; dsimp only [Rn] at hstep_n
      simp only [add_sub_cancel_right] at hstep_m
      have hh1 : 1 + Lbar.hInv n m = 1 + L.hInv n m := by rw [hh n m]
      rw [Lbar.one_add_hInv, L.one_add_hInv] at hh1
      have hLa := hL.1.1 n m; have hLb := hL.1.2 n (m - 1)
      have hBa := hLbar.1.1 n m; have hBb := hLbar.1.2 n (m - 1); have := hω_ne n m
      have hh_mul := (div_eq_div_iff (mul_ne_zero hBa hBb) (mul_ne_zero hLa hLb)).mp hh1
      rw [hstep_m, hstep_n]; field_simp; linarith
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨fun n m ↦ L.gaugeTransform_kInv hω n m, fun n m ↦ L.gaugeTransform_hInv hω n m⟩

/-! ## 4. Discrete Laplace Transformations, Invertibility, and Discrete 2D Toda Lattice -/
/-- Forward discrete Laplace transform `\hat L` associated with `D = T_n + b_{n,m-1}`. -/
noncomputable def laplaceForward (L : DiscreteHyperbolicOp) : DiscreteHyperbolicOp where
  a n m := L.a (n + 1) m
  b n m := L.b n (m - 1) * (L.hTilde (n + 1) m / L.hTilde n m)
  c n m := L.a n m * L.b n (m - 1) * (L.hTilde (n + 1) m / L.hTilde n m) + L.hTilde (n + 1) m
@[simp, grind =] theorem laplaceForward_a (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceForward.a n m = L.a (n + 1) m := rfl
@[simp, grind =] theorem laplaceForward_b (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceForward.b n m = L.b n (m - 1) * (L.hTilde (n + 1) m / L.hTilde n m) := rfl
@[simp, grind =] theorem laplaceForward_c (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceForward.c n m =
      L.a n m * L.b n (m - 1) * (L.hTilde (n + 1) m / L.hTilde n m) + L.hTilde (n + 1) m := rfl
/-- Backward discrete Laplace transform `\check L` associated with `D' = T_m + a_{n-1,m}`. -/
noncomputable def laplaceBackward (L : DiscreteHyperbolicOp) : DiscreteHyperbolicOp where
  a n m := L.a (n - 1) m * (L.kTilde n (m + 1) / L.kTilde n m)
  b n m := L.b n (m + 1)
  c n m := L.a (n - 1) m * L.b n m * (L.kTilde n (m + 1) / L.kTilde n m) + L.kTilde n (m + 1)
@[simp, grind =] theorem laplaceBackward_a (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceBackward.a n m = L.a (n - 1) m * (L.kTilde n (m + 1) / L.kTilde n m) := rfl
@[simp, grind =] theorem laplaceBackward_b (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceBackward.b n m = L.b n (m + 1) := rfl
@[simp, grind =] theorem laplaceBackward_c (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceBackward.c n m =
      L.a (n - 1) m * L.b n m * (L.kTilde n (m + 1) / L.kTilde n m) + L.kTilde n (m + 1) := rfl
/-- Forward Darboux--Laplace operator intertwining identity `\hat L \circ D = \hat D \circ L`. -/
theorem laplaceForward_eval_forwardDarbouxOp (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (hh : L.hTilde n m ≠ 0) :
    L.laplaceForward.eval (L.forwardDarbouxOp ψ) n m =
      opN L.laplaceForward.b (L.eval ψ) n m := by
  rw [opN, L.eval_eq_opM_forwardDarbouxOp_add_hTilde ψ (n + 1) m,
    L.eval_eq_opM_forwardDarbouxOp_add_hTilde ψ n m]
  simp only [opM, laplaceForward, eval, forwardDarbouxOp]; field_simp; ring
/-- Backward Darboux--Laplace operator intertwining identity
`\check L \circ D' = \check D' \circ L`. -/
theorem laplaceBackward_eval_backwardDarbouxOp (L : DiscreteHyperbolicOp)
    (ψ : ℤ → ℤ → ℝ) {n m : ℤ} (hk : L.kTilde n m ≠ 0) :
    L.laplaceBackward.eval (L.backwardDarbouxOp ψ) n m =
      opM L.laplaceBackward.a (L.eval ψ) n m := by
  rw [opM, L.eval_eq_opN_backwardDarbouxOp_add_kTilde ψ n (m + 1),
    L.eval_eq_opN_backwardDarbouxOp_add_kTilde ψ n m]
  simp only [opN, laplaceBackward, eval, backwardDarbouxOp]; field_simp; ring
/-- `forwardDarbouxOp` maps solutions of `L ψ = 0` to solutions of `L.laplaceForward φ = 0`. -/
theorem IsSolution.forwardDarbouxOp {L : DiscreteHyperbolicOp} {ψ : ℤ → ℤ → ℝ}
    (hψ : L.IsSolution ψ) (hh : ∀ n m, L.hTilde n m ≠ 0) :
    L.laplaceForward.IsSolution (L.forwardDarbouxOp ψ) := fun n m ↦ by
  rw [L.laplaceForward_eval_forwardDarbouxOp ψ (hh n m), opN, hψ (n + 1) m, hψ n m]; ring
/-- `backwardDarbouxOp` maps solutions of `L ψ = 0` to solutions of `L.laplaceBackward φ = 0`. -/
theorem IsSolution.backwardDarbouxOp {L : DiscreteHyperbolicOp} {ψ : ℤ → ℤ → ℝ}
    (hψ : L.IsSolution ψ) (hk : ∀ n m, L.kTilde n m ≠ 0) :
    L.laplaceBackward.IsSolution (L.backwardDarbouxOp ψ) := fun n m ↦ by
  rw [L.laplaceBackward_eval_backwardDarbouxOp ψ (hk n m), opM, hψ n (m + 1), hψ n m]; ring
/-- Preservation of non-degeneracy under `laplaceForward` when `hInv` vanishes nowhere. -/
theorem laplaceForward_isNonDegenerate {L : DiscreteHyperbolicOp}
    (hL : L.IsNonDegenerate) (hh : ∀ n m, L.hInv n m ≠ 0) : L.laplaceForward.IsNonDegenerate := by
  have hhT : ∀ n m, L.hTilde n m ≠ 0 := fun n m ↦ by
    rw [L.hTilde_eq_mul_hInv (hL.1 n m) (hL.2 n (m - 1))]
    exact mul_ne_zero (mul_ne_zero (hL.1 n m) (hL.2 n (m - 1))) (hh n m)
  exact ⟨fun n m ↦ hL.1 (n + 1) m,
    fun n m ↦ mul_ne_zero (hL.2 n (m - 1)) (div_ne_zero (hhT (n + 1) m) (hhT n m))⟩
/-- Preservation of non-degeneracy under `laplaceBackward` when `kInv` vanishes nowhere. -/
theorem laplaceBackward_isNonDegenerate {L : DiscreteHyperbolicOp}
    (hL : L.IsNonDegenerate) (hk : ∀ n m, L.kInv n m ≠ 0) : L.laplaceBackward.IsNonDegenerate := by
  have hkT : ∀ n m, L.kTilde n m ≠ 0 := fun n m ↦ by
    rw [L.kTilde_eq_mul_kInv (hL.1 (n - 1) m) (hL.2 n m)]
    exact mul_ne_zero (mul_ne_zero (hL.1 (n - 1) m) (hL.2 n m)) (hk n m)
  exact ⟨fun n m ↦ mul_ne_zero (hL.1 (n - 1) m) (div_ne_zero (hkT n (m + 1)) (hkT n m)),
    fun n m ↦ hL.2 n (m + 1)⟩
theorem laplaceForward_kTilde (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceForward.kTilde n m = L.hTilde (n + 1) m := by
  simp only [kTilde, laplaceForward, sub_add_cancel]; ring
theorem laplaceBackward_hTilde (L : DiscreteHyperbolicOp) (n m : ℤ) :
    L.laplaceBackward.hTilde n m = L.kTilde n (m + 1) := by
  simp only [hTilde, laplaceBackward, sub_add_cancel]; ring
/-- First equation of the purely discrete two-dimensional Toda lattice: `k_{j+1,n,m} = h_{j,n,m}`.
-/
theorem laplaceForward_kInv (L : DiscreteHyperbolicOp) {n m : ℤ}
    (ha : L.a n m ≠ 0) (hb : L.b n (m - 1) ≠ 0)
    (hh0 : L.hTilde n m ≠ 0) (hh1 : L.hTilde (n + 1) m ≠ 0) :
    L.laplaceForward.kInv n m = L.hInv n m := by
  have ha1 : L.laplaceForward.a (n - 1) m ≠ 0 := by simpa [laplaceForward] using ha
  have hb1 : L.laplaceForward.b n m ≠ 0 := mul_ne_zero hb (div_ne_zero hh1 hh0)
  have hkT := L.laplaceForward.kTilde_eq_mul_kInv ha1 hb1; rw [L.laplaceForward_kTilde] at hkT
  simp only [laplaceForward_a, laplaceForward_b, sub_add_cancel] at hkT
  have hhT := L.hTilde_eq_mul_hInv ha hb
  have hrel : L.hTilde (n + 1) m * L.hTilde n m =
      (L.a n m * L.b n (m - 1) * L.hTilde (n + 1) m) * L.laplaceForward.kInv n m := by
    calc
      L.hTilde (n + 1) m * L.hTilde n m =
          (L.a n m * (L.b n (m - 1) * (L.hTilde (n + 1) m / L.hTilde n m)) *
            L.laplaceForward.kInv n m) * L.hTilde n m := by rw [← hkT]
      _ = (L.a n m * L.b n (m - 1) * L.laplaceForward.kInv n m) *
            ((L.hTilde (n + 1) m / L.hTilde n m) * L.hTilde n m) := by ring
      _ = (L.a n m * L.b n (m - 1) * L.hTilde (n + 1) m) * L.laplaceForward.kInv n m := by
        rw [div_mul_cancel₀ _ hh0]; ring
  rw [hhT] at hrel; exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hh1) (by linarith)
/-- Symmetric Toda identity for the backward Laplace transformation: `h_{j-1,n,m} = k_{j,n,m}`. -/
theorem laplaceBackward_hInv (L : DiscreteHyperbolicOp) {n m : ℤ}
    (ha : L.a (n - 1) m ≠ 0) (hb : L.b n m ≠ 0)
    (hk0 : L.kTilde n m ≠ 0) (hk1 : L.kTilde n (m + 1) ≠ 0) :
    L.laplaceBackward.hInv n m = L.kInv n m := by
  have ha1 : L.laplaceBackward.a n m ≠ 0 := mul_ne_zero ha (div_ne_zero hk1 hk0)
  have hb1 : L.laplaceBackward.b n (m - 1) ≠ 0 := by simpa [laplaceBackward] using hb
  have hhT := L.laplaceBackward.hTilde_eq_mul_hInv ha1 hb1; rw [L.laplaceBackward_hTilde] at hhT
  simp only [laplaceBackward_a, laplaceBackward_b, sub_add_cancel] at hhT
  have hkT := L.kTilde_eq_mul_kInv ha hb
  have hrel : L.kTilde n (m + 1) * L.kTilde n m =
      (L.a (n - 1) m * L.b n m * L.kTilde n (m + 1)) * L.laplaceBackward.hInv n m := by
    calc
      L.kTilde n (m + 1) * L.kTilde n m =
          (L.a (n - 1) m * (L.kTilde n (m + 1) / L.kTilde n m) * L.b n m *
            L.laplaceBackward.hInv n m) * L.kTilde n m := by rw [← hhT]
      _ = (L.a (n - 1) m * L.b n m * L.laplaceBackward.hInv n m) *
            ((L.kTilde n (m + 1) / L.kTilde n m) * L.kTilde n m) := by ring
      _ = (L.a (n - 1) m * L.b n m * L.kTilde n (m + 1)) * L.laplaceBackward.hInv n m := by
        rw [div_mul_cancel₀ _ hk0]; ring
  rw [hkT] at hrel; exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hk1) (by linarith)
/-- Second equation of the purely discrete two-dimensional Toda lattice:
`(h_{j,n+1,m} h_{j,n,m-1}) / (h_{j,n,m} h_{j,n+1,m-1}) =
((1 + h_{j+1,n,m})(1 + k_{j,n+1,m-1})) / ((1 + h_{j,n,m})(1 + h_{j,n+1,m-1}))`. -/
theorem discreteToda_second_eq (L : DiscreteHyperbolicOp)
    (hL : L.IsStrictlyNonDegenerate) (hh : ∀ n m, L.hInv n m ≠ 0) (n m : ℤ) :
    (L.hInv (n + 1) m * L.hInv n (m - 1)) / (L.hInv n m * L.hInv (n + 1) (m - 1)) =
      ((1 + L.laplaceForward.hInv n m) * (1 + L.kInv (n + 1) (m - 1))) /
        ((1 + L.hInv n m) * (1 + L.hInv (n + 1) (m - 1))) := by
  have ha0 := hL.1.1 n m; have ha1 := hL.1.1 (n + 1) m
  have ha01 := hL.1.1 n (m - 1); have ha11 := hL.1.1 (n + 1) (m - 1)
  have hb01 := hL.1.2 n (m - 1); have hb11 := hL.1.2 (n + 1) (m - 1)
  have hb02 := hL.1.2 n (m - 1 - 1); have hb12 := hL.1.2 (n + 1) (m - 1 - 1)
  have hc0 := hL.2 n m; have hc11 := hL.2 (n + 1) (m - 1)
  have hh0 := hh n m; have hh1 := hh (n + 1) m
  have hh01 := hh n (m - 1); have hh11 := hh (n + 1) (m - 1)
  have h1h0 : 1 + L.hInv n m ≠ 0 := by
    rw [L.one_add_hInv]; exact div_ne_zero hc0 (mul_ne_zero ha0 hb01)
  have h1h11 : 1 + L.hInv (n + 1) (m - 1) ≠ 0 := by
    rw [L.one_add_hInv]; exact div_ne_zero hc11 (mul_ne_zero ha11 hb12)
  rw [L.laplaceForward.one_add_hInv, L.one_add_kInv (n + 1) (m - 1),
    L.one_add_hInv (n + 1) (m - 1)]
  simp only [laplaceForward_a, laplaceForward_b, laplaceForward_c, add_sub_cancel_right]
  rw [L.hTilde_eq_mul_hInv ha0 hb01, L.hTilde_eq_mul_hInv ha1 hb11,
    L.hTilde_eq_mul_hInv ha01 hb02, L.hTilde_eq_mul_hInv ha11 hb12]
  field_simp
/-- Inverse transformation operator `-(a_{n,m} b_{n,m-1} h_{n,m})^{-1} (T_m + a_{n,m})`. -/
noncomputable def forwardDarbouxInvOp (L : DiscreteHyperbolicOp) (φ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  -(L.a n m * L.b n (m - 1) * L.hInv n m)⁻¹ * (φ n (m + 1) + L.a n m * φ n m)
@[simp, grind =] theorem forwardDarbouxInvOp_apply (L : DiscreteHyperbolicOp) (φ : ℤ → ℤ → ℝ)
    (n m : ℤ) : L.forwardDarbouxInvOp φ n m =
      -(L.a n m * L.b n (m - 1) * L.hInv n m)⁻¹ * (φ n (m + 1) + L.a n m * φ n m) := rfl
/-- Inverse transformation operator `-(a_{n-1,m} b_{n,m} k_{n,m})^{-1} (T_n + b_{n,m})`. -/
noncomputable def backwardDarbouxInvOp (L : DiscreteHyperbolicOp) (φ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  -(L.a (n - 1) m * L.b n m * L.kInv n m)⁻¹ * (φ (n + 1) m + L.b n m * φ n m)
@[simp, grind =] theorem backwardDarbouxInvOp_apply (L : DiscreteHyperbolicOp) (φ : ℤ → ℤ → ℝ)
    (n m : ℤ) : L.backwardDarbouxInvOp φ n m =
      -(L.a (n - 1) m * L.b n m * L.kInv n m)⁻¹ * (φ (n + 1) m + L.b n m * φ n m) := rfl
/-- Left inverse property of `forwardDarbouxInvOp` on solutions of `L ψ = 0`. -/
theorem forwardDarbouxInvOp_forwardDarbouxOp {L : DiscreteHyperbolicOp} {ψ : ℤ → ℤ → ℝ}
    (hψ : L.IsSolution ψ) {n m : ℤ} (h : L.a n m * L.b n (m - 1) * L.hInv n m ≠ 0) :
    L.forwardDarbouxInvOp (L.forwardDarbouxOp ψ) n m = ψ n m := by
  have ha : L.a n m ≠ 0 := fun ha0 ↦ h (by simp [ha0])
  have hb : L.b n (m - 1) ≠ 0 := fun hb0 ↦ h (by simp [hb0])
  have hev := L.eval_eq_opM_forwardDarbouxOp_add_hInv ψ ha hb; rw [hψ n m] at hev
  have hop : L.forwardDarbouxOp ψ n (m + 1) + L.a n m * L.forwardDarbouxOp ψ n m =
      -(L.a n m * L.b n (m - 1) * L.hInv n m) * ψ n m := by simp only [opM] at hev; linarith
  rw [forwardDarbouxInvOp, hop, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ h, one_mul]
/-- Right inverse property of `forwardDarbouxInvOp` on solutions of `L.laplaceForward φ = 0`. -/
theorem forwardDarbouxOp_forwardDarbouxInvOp {L : DiscreteHyperbolicOp} {φ : ℤ → ℤ → ℝ}
    (hφ : L.laplaceForward.IsSolution φ)
    (h : ∀ n m, L.a n m * L.b n (m - 1) * L.hInv n m ≠ 0) (n m : ℤ) :
    L.forwardDarbouxOp (L.forwardDarbouxInvOp φ) n m = φ n m := by
  have h0 := h n m; have h1 := h (n + 1) m; have ha0 : L.a n m ≠ 0 := fun ha ↦ h0 (by simp [ha])
  have hb0 : L.b n (m - 1) ≠ 0 := fun hb ↦ h0 (by simp [hb])
  have ha1 : L.a (n + 1) m ≠ 0 := fun ha ↦ h1 (by simp [ha])
  have hb1 : L.b (n + 1) (m - 1) ≠ 0 := fun hb ↦ h1 (by simp [hb])
  have hT0 := L.hTilde_eq_mul_hInv ha0 hb0; have hT1 := L.hTilde_eq_mul_hInv ha1 hb1
  have hT0_ne : L.hTilde n m ≠ 0 := hT0 ▸ h0; have hT1_ne : L.hTilde (n + 1) m ≠ 0 := hT1 ▸ h1
  have hev := hφ n m; simp only [eval, laplaceForward] at hev
  simp only [forwardDarbouxOp, forwardDarbouxInvOp, ← hT0, ← hT1]; apply mul_left_cancel₀ hT1_ne
  have hcalc :
      L.hTilde (n + 1) m *
          (-(L.hTilde (n + 1) m)⁻¹ * (φ (n + 1) (m + 1) + L.a (n + 1) m * φ (n + 1) m) +
            L.b n (m - 1) * (-(L.hTilde n m)⁻¹ * (φ n (m + 1) + L.a n m * φ n m))) =
        L.hTilde (n + 1) m * φ n m -
          (φ (n + 1) (m + 1) + L.a (n + 1) m * φ (n + 1) m +
            L.b n (m - 1) * (L.hTilde (n + 1) m / L.hTilde n m) * φ n (m + 1) +
            (L.a n m * L.b n (m - 1) * (L.hTilde (n + 1) m / L.hTilde n m) +
              L.hTilde (n + 1) m) * φ n m) := by field_simp; ring
  rw [hcalc, hev, sub_zero]
/-- `forwardDarbouxInvOp` maps solutions of `L.laplaceForward φ = 0` to solutions of `L ψ = 0`. -/
theorem IsSolution.forwardDarbouxInvOp {L : DiscreteHyperbolicOp} {φ : ℤ → ℤ → ℝ}
    (hφ : L.laplaceForward.IsSolution φ)
    (h : ∀ n m, L.a n m * L.b n (m - 1) * L.hInv n m ≠ 0) :
    L.IsSolution (L.forwardDarbouxInvOp φ) := fun n m ↦ by
  have h0 := h n m; have ha0 : L.a n m ≠ 0 := fun ha ↦ h0 (by simp [ha])
  have hb0 : L.b n (m - 1) ≠ 0 := fun hb ↦ h0 (by simp [hb])
  rw [L.eval_eq_opM_forwardDarbouxOp_add_hInv _ ha0 hb0]
  have hfg : L.forwardDarbouxOp (L.forwardDarbouxInvOp φ) = φ := by
    ext n' m'; exact L.forwardDarbouxOp_forwardDarbouxInvOp hφ h n' m'
  rw [hfg, DiscreteHyperbolicOp.forwardDarbouxInvOp, ← opM_apply, ← mul_assoc, mul_neg,
    mul_inv_cancel₀ h0]; ring
/-- Equivalence between `{ψ // L.IsSolution ψ}` and `{φ // L.laplaceForward.IsSolution φ}`. -/
noncomputable def forwardDarbouxSolutionEquiv (L : DiscreteHyperbolicOp)
    (h : ∀ n m, L.a n m * L.b n (m - 1) * L.hInv n m ≠ 0) :
    {ψ // L.IsSolution ψ} ≃ {φ // L.laplaceForward.IsSolution φ} where
  toFun ψ := ⟨L.forwardDarbouxOp ψ.1, ψ.2.forwardDarbouxOp (fun n m ↦ by
    have h0 := h n m; have ha : L.a n m ≠ 0 := fun ha0 ↦ h0 (by simp [ha0])
    have hb : L.b n (m - 1) ≠ 0 := fun hb0 ↦ h0 (by simp [hb0])
    rwa [L.hTilde_eq_mul_hInv ha hb])⟩
  invFun φ := ⟨L.forwardDarbouxInvOp φ.1, φ.2.forwardDarbouxInvOp h⟩
  left_inv ψ := by ext n m; exact L.forwardDarbouxInvOp_forwardDarbouxOp ψ.2 (h n m)
  right_inv φ := by ext n m; exact L.forwardDarbouxOp_forwardDarbouxInvOp φ.2 h n m
/-- Left inverse property of `backwardDarbouxInvOp` on solutions of `L ψ = 0`. -/
theorem backwardDarbouxInvOp_backwardDarbouxOp {L : DiscreteHyperbolicOp} {ψ : ℤ → ℤ → ℝ}
    (hψ : L.IsSolution ψ) {n m : ℤ} (h : L.a (n - 1) m * L.b n m * L.kInv n m ≠ 0) :
    L.backwardDarbouxInvOp (L.backwardDarbouxOp ψ) n m = ψ n m := by
  have ha : L.a (n - 1) m ≠ 0 := fun ha0 ↦ h (by simp [ha0])
  have hb : L.b n m ≠ 0 := fun hb0 ↦ h (by simp [hb0])
  have hev := L.eval_eq_opN_backwardDarbouxOp_add_kInv ψ ha hb; rw [hψ n m] at hev
  have hop : L.backwardDarbouxOp ψ (n + 1) m + L.b n m * L.backwardDarbouxOp ψ n m =
      -(L.a (n - 1) m * L.b n m * L.kInv n m) * ψ n m := by simp only [opN] at hev; linarith
  rw [backwardDarbouxInvOp, hop, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ h, one_mul]
/-- Right inverse property of `backwardDarbouxInvOp` on solutions of `L.laplaceBackward φ = 0`. -/
theorem backwardDarbouxOp_backwardDarbouxInvOp {L : DiscreteHyperbolicOp} {φ : ℤ → ℤ → ℝ}
    (hφ : L.laplaceBackward.IsSolution φ)
    (h : ∀ n m, L.a (n - 1) m * L.b n m * L.kInv n m ≠ 0) (n m : ℤ) :
    L.backwardDarbouxOp (L.backwardDarbouxInvOp φ) n m = φ n m := by
  have h0 := h n m; have h1 := h n (m + 1)
  have ha0 : L.a (n - 1) m ≠ 0 := fun ha ↦ h0 (by simp [ha])
  have hb0 : L.b n m ≠ 0 := fun hb ↦ h0 (by simp [hb])
  have ha1 : L.a (n - 1) (m + 1) ≠ 0 := fun ha ↦ h1 (by simp [ha])
  have hb1 : L.b n (m + 1) ≠ 0 := fun hb ↦ h1 (by simp [hb])
  have hT0 := L.kTilde_eq_mul_kInv ha0 hb0; have hT1 := L.kTilde_eq_mul_kInv ha1 hb1
  have hT0_ne : L.kTilde n m ≠ 0 := hT0 ▸ h0; have hT1_ne : L.kTilde n (m + 1) ≠ 0 := hT1 ▸ h1
  have hev := hφ n m; simp only [eval, laplaceBackward] at hev
  simp only [backwardDarbouxOp, backwardDarbouxInvOp, ← hT0, ← hT1]; apply mul_left_cancel₀ hT1_ne
  have hcalc :
      L.kTilde n (m + 1) *
          (-(L.kTilde n (m + 1))⁻¹ * (φ (n + 1) (m + 1) + L.b n (m + 1) * φ n (m + 1)) +
            L.a (n - 1) m * (-(L.kTilde n m)⁻¹ * (φ (n + 1) m + L.b n m * φ n m))) =
        L.kTilde n (m + 1) * φ n m -
          (φ (n + 1) (m + 1) +
            L.a (n - 1) m * (L.kTilde n (m + 1) / L.kTilde n m) * φ (n + 1) m +
            L.b n (m + 1) * φ n (m + 1) +
            (L.a (n - 1) m * L.b n m * (L.kTilde n (m + 1) / L.kTilde n m) +
              L.kTilde n (m + 1)) * φ n m) := by field_simp; ring
  rw [hcalc, hev, sub_zero]
/-- `backwardDarbouxInvOp` maps solutions of `L.laplaceBackward φ = 0` to solutions of `L ψ = 0`. -/
theorem IsSolution.backwardDarbouxInvOp {L : DiscreteHyperbolicOp} {φ : ℤ → ℤ → ℝ}
    (hφ : L.laplaceBackward.IsSolution φ)
    (h : ∀ n m, L.a (n - 1) m * L.b n m * L.kInv n m ≠ 0) :
    L.IsSolution (L.backwardDarbouxInvOp φ) := fun n m ↦ by
  have h0 := h n m; have ha0 : L.a (n - 1) m ≠ 0 := fun ha ↦ h0 (by simp [ha])
  have hb0 : L.b n m ≠ 0 := fun hb ↦ h0 (by simp [hb])
  rw [L.eval_eq_opN_backwardDarbouxOp_add_kInv _ ha0 hb0]
  have hfg : L.backwardDarbouxOp (L.backwardDarbouxInvOp φ) = φ := by
    ext n' m'; exact L.backwardDarbouxOp_backwardDarbouxInvOp hφ h n' m'
  rw [hfg, DiscreteHyperbolicOp.backwardDarbouxInvOp, ← opN_apply, ← mul_assoc, mul_neg,
    mul_inv_cancel₀ h0]; ring
/-- Equivalence between `{ψ // L.IsSolution ψ}` and `{φ // L.laplaceBackward.IsSolution φ}`. -/
noncomputable def backwardDarbouxSolutionEquiv (L : DiscreteHyperbolicOp)
    (h : ∀ n m, L.a (n - 1) m * L.b n m * L.kInv n m ≠ 0) :
    {ψ // L.IsSolution ψ} ≃ {φ // L.laplaceBackward.IsSolution φ} where
  toFun ψ := ⟨L.backwardDarbouxOp ψ.1, ψ.2.backwardDarbouxOp (fun n m ↦ by
    have h0 := h n m; have ha : L.a (n - 1) m ≠ 0 := fun ha0 ↦ h0 (by simp [ha0])
    have hb : L.b n m ≠ 0 := fun hb0 ↦ h0 (by simp [hb0])
    rwa [L.kTilde_eq_mul_kInv ha hb])⟩
  invFun φ := ⟨L.backwardDarbouxInvOp φ.1, φ.2.backwardDarbouxInvOp h⟩
  left_inv ψ := by ext n m; exact L.backwardDarbouxInvOp_backwardDarbouxOp ψ.2 (h n m)
  right_inv φ := by ext n m; exact L.backwardDarbouxOp_backwardDarbouxInvOp φ.2 h n m

/-! ## 5. Factorizable Equations, Laplace Series, and Cascade Theorem -/
/-- Homogeneous solution family `\theta_{n,m} = \alpha_{n,m} N_n` of `(T_m + a_{n-1,m}) \theta = 0`.
-/
noncomputable def homSolK (L : DiscreteHyperbolicOp) (N : ℤ → ℝ) (n m : ℤ) : ℝ :=
  solveRec1D (fun m' ↦ -L.a (n - 1) m') 1 m * N n
@[simp, grind =] theorem homSolK_apply (L : DiscreteHyperbolicOp) (N : ℤ → ℝ) (n m : ℤ) :
    L.homSolK N n m = solveRec1D (fun m' ↦ -L.a (n - 1) m') 1 m * N n := rfl
theorem backwardDarbouxOp_homSolK (L : DiscreteHyperbolicOp)
    (ha : ∀ n m, L.a n m ≠ 0) (N : ℤ → ℝ) (n m : ℤ) :
    L.backwardDarbouxOp (L.homSolK N) n m = 0 := by
  have hne : ∀ m', -L.a (n - 1) m' ≠ 0 := fun m' ↦ neg_ne_zero.mpr (ha (n - 1) m')
  simp only [backwardDarbouxOp, homSolK, solveRec1D_add_one hne 1 m]; ring
theorem backwardDarbouxOp_eq_zero_iff_exists_homSolK (L : DiscreteHyperbolicOp)
    (ha : ∀ n m, L.a n m ≠ 0) (θ : ℤ → ℤ → ℝ) :
    (∀ n m, L.backwardDarbouxOp θ n m = 0) ↔ ∃ N : ℤ → ℝ, θ = L.homSolK N := by
  refine ⟨fun hθ ↦ ⟨fun n ↦ θ n 0, ?_⟩, fun ⟨N, hN⟩ n m ↦ hN ▸ L.backwardDarbouxOp_homSolK ha N n m⟩
  ext n m; have hne : ∀ m', -L.a (n - 1) m' ≠ 0 := fun m' ↦ neg_ne_zero.mpr (ha (n - 1) m')
  have hrec : ∀ m', θ n (m' + 1) = -L.a (n - 1) m' * θ n m' := fun m' ↦ by
    have h0 := hθ n m'; simp only [backwardDarbouxOp] at h0; linarith
  have heq := @eq_solveRec1D_of_add_one _ (fun m' ↦ θ n m') hne hrec m
  rw [heq, solveRec1D_eq_mul_one, mul_comm]; rfl
theorem isSolution_homSolK_of_kTilde_eq_zero (L : DiscreteHyperbolicOp)
    (ha : ∀ n m, L.a n m ≠ 0) (hk : ∀ n m, L.kTilde n m = 0) (N : ℤ → ℝ) :
    L.IsSolution (L.homSolK N) := fun n m ↦ by
  rw [L.eval_eq_opN_backwardDarbouxOp_of_kTilde_eq_zero _ (hk n m), opN,
    L.backwardDarbouxOp_homSolK ha N (n + 1) m, L.backwardDarbouxOp_homSolK ha N n m]; ring
/-- Homogeneous solution family `\chi_{n,m} = \beta_{n,m} M_m` of `(T_n + b_{n,m-1}) \chi = 0`. -/
noncomputable def homSolH (L : DiscreteHyperbolicOp) (M : ℤ → ℝ) (n m : ℤ) : ℝ :=
  solveRec1D (fun n' ↦ -L.b n' (m - 1)) 1 n * M m
@[simp, grind =] theorem homSolH_apply (L : DiscreteHyperbolicOp) (M : ℤ → ℝ) (n m : ℤ) :
    L.homSolH M n m = solveRec1D (fun n' ↦ -L.b n' (m - 1)) 1 n * M m := rfl
theorem forwardDarbouxOp_homSolH (L : DiscreteHyperbolicOp)
    (hb : ∀ n m, L.b n m ≠ 0) (M : ℤ → ℝ) (n m : ℤ) :
    L.forwardDarbouxOp (L.homSolH M) n m = 0 := by
  have hne : ∀ n', -L.b n' (m - 1) ≠ 0 := fun n' ↦ neg_ne_zero.mpr (hb n' (m - 1))
  simp only [forwardDarbouxOp, homSolH, solveRec1D_add_one hne 1 n]; ring
theorem forwardDarbouxOp_eq_zero_iff_exists_homSolH (L : DiscreteHyperbolicOp)
    (hb : ∀ n m, L.b n m ≠ 0) (χ : ℤ → ℤ → ℝ) :
    (∀ n m, L.forwardDarbouxOp χ n m = 0) ↔ ∃ M : ℤ → ℝ, χ = L.homSolH M := by
  refine ⟨fun hχ ↦ ⟨fun m ↦ χ 0 m, ?_⟩, fun ⟨M, hM⟩ n m ↦ hM ▸ L.forwardDarbouxOp_homSolH hb M n m⟩
  ext n m; have hne : ∀ n', -L.b n' (m - 1) ≠ 0 := fun n' ↦ neg_ne_zero.mpr (hb n' (m - 1))
  have hrec : ∀ n', χ (n' + 1) m = -L.b n' (m - 1) * χ n' m := fun n' ↦ by
    have h0 := hχ n' m; simp only [forwardDarbouxOp] at h0; linarith
  have heq := @eq_solveRec1D_of_add_one _ (fun n' ↦ χ n' m) hne hrec n
  rw [heq, solveRec1D_eq_mul_one, mul_comm]; rfl
theorem isSolution_homSolH_of_hTilde_eq_zero (L : DiscreteHyperbolicOp)
    (hb : ∀ n m, L.b n m ≠ 0) (hh : ∀ n m, L.hTilde n m = 0) (M : ℤ → ℝ) :
    L.IsSolution (L.homSolH M) := fun n m ↦ by
  rw [L.eval_eq_opM_forwardDarbouxOp_of_hTilde_eq_zero _ (hh n m), opM,
    L.forwardDarbouxOp_homSolH hb M n (m + 1), L.forwardDarbouxOp_homSolH hb M n m]; ring
/-- Particular solution `\theta^0` of `(T_m + a_{n-1,m}) \theta^0_{n,m} = \phi_{n,m}` with
`\theta^0_{n,0} = 0`. -/
noncomputable def inhomSolK (L : DiscreteHyperbolicOp) (φ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  solveInhom1D (fun m' ↦ -L.a (n - 1) m') (fun m' ↦ φ n m') m
@[simp, grind =] theorem inhomSolK_apply (L : DiscreteHyperbolicOp) (φ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.inhomSolK φ n m = solveInhom1D (fun m' ↦ -L.a (n - 1) m') (fun m' ↦ φ n m') m := rfl
theorem backwardDarbouxOp_inhomSolK (L : DiscreteHyperbolicOp)
    (ha : ∀ n m, L.a n m ≠ 0) (φ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.backwardDarbouxOp (L.inhomSolK φ) n m = φ n m := by
  have hne : ∀ m', -L.a (n - 1) m' ≠ 0 := fun m' ↦ neg_ne_zero.mpr (ha (n - 1) m')
  simp only [backwardDarbouxOp, inhomSolK, solveInhom1D_add_one hne (fun m' ↦ φ n m') m]; ring
/-- Particular solution `\chi^0` of `(T_n + b_{n,m-1}) \chi^0_{n,m} = \tau_{n,m}` with
`\chi^0_{0,m} = 0`. -/
noncomputable def inhomSolH (L : DiscreteHyperbolicOp) (τ : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  solveInhom1D (fun n' ↦ -L.b n' (m - 1)) (fun n' ↦ τ n' m) n
@[simp, grind =] theorem inhomSolH_apply (L : DiscreteHyperbolicOp) (τ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.inhomSolH τ n m = solveInhom1D (fun n' ↦ -L.b n' (m - 1)) (fun n' ↦ τ n' m) n := rfl
theorem forwardDarbouxOp_inhomSolH (L : DiscreteHyperbolicOp)
    (hb : ∀ n m, L.b n m ≠ 0) (τ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.forwardDarbouxOp (L.inhomSolH τ) n m = τ n m := by
  have hne : ∀ n', -L.b n' (m - 1) ≠ 0 := fun n' ↦ neg_ne_zero.mpr (hb n' (m - 1))
  simp only [forwardDarbouxOp, inhomSolH, solveInhom1D_add_one hne (fun n' ↦ τ n' m) n]; ring
/-- General solution decomposition for `L = (T_n + b_{n,m})(T_m + a_{n-1,m})` (`kTilde = 0`). -/
theorem isSolution_iff_exists_decomposition_of_kTilde_eq_zero (L : DiscreteHyperbolicOp)
    (ha : ∀ n m, L.a n m ≠ 0) (hk : ∀ n m, L.kTilde n m = 0) (ψ : ℤ → ℤ → ℝ) :
    L.IsSolution ψ ↔
      ∃ θ θ₀ φ : ℤ → ℤ → ℝ,
        (∀ n m, L.backwardDarbouxOp θ n m = 0) ∧
        (∀ n m, L.backwardDarbouxOp θ₀ n m = φ n m) ∧
        (∀ n m, opN L.b φ n m = 0) ∧ ψ = θ + θ₀ := by
  constructor
  · intro hψ
    let φ := L.backwardDarbouxOp ψ; let θ₀ := L.inhomSolK φ; let θ := ψ - θ₀
    refine ⟨θ, θ₀, φ, fun n m ↦ ?_, L.backwardDarbouxOp_inhomSolK ha φ, fun n m ↦ ?_,
      by ext; simp [θ]⟩
    · have hinh := L.backwardDarbouxOp_inhomSolK ha (L.backwardDarbouxOp ψ) n m
      simp only [θ, θ₀, φ, backwardDarbouxOp, Pi.sub_apply] at hinh ⊢; linarith
    · have hev := L.eval_eq_opN_backwardDarbouxOp_of_kTilde_eq_zero ψ (hk n m)
      rw [hψ n m] at hev; exact hev.symm
  · rintro ⟨θ, θ₀, φ, hθ, hθ₀, hφ, rfl⟩ n m
    rw [L.eval_eq_opN_backwardDarbouxOp_of_kTilde_eq_zero _ (hk n m)]
    have hadd : L.backwardDarbouxOp (θ + θ₀) = φ := by
      ext n' m'; have h0 := hθ n' m'; have h1 := hθ₀ n' m'
      simp only [backwardDarbouxOp, Pi.add_apply] at h0 h1 ⊢; linarith
    rw [hadd, hφ n m]
/-- General solution decomposition for `L = (T_m + a_{n,m})(T_n + b_{n,m-1})` (`hTilde = 0`). -/
theorem isSolution_iff_exists_decomposition_of_hTilde_eq_zero (L : DiscreteHyperbolicOp)
    (hb : ∀ n m, L.b n m ≠ 0) (hh : ∀ n m, L.hTilde n m = 0) (ψ : ℤ → ℤ → ℝ) :
    L.IsSolution ψ ↔
      ∃ χ χ₀ τ : ℤ → ℤ → ℝ,
        (∀ n m, L.forwardDarbouxOp χ n m = 0) ∧
        (∀ n m, L.forwardDarbouxOp χ₀ n m = τ n m) ∧
        (∀ n m, opM L.a τ n m = 0) ∧ ψ = χ + χ₀ := by
  constructor
  · intro hψ
    let τ := L.forwardDarbouxOp ψ; let χ₀ := L.inhomSolH τ; let χ := ψ - χ₀
    refine ⟨χ, χ₀, τ, fun n m ↦ ?_, L.forwardDarbouxOp_inhomSolH hb τ, fun n m ↦ ?_,
      by ext; simp [χ]⟩
    · have hinh := L.forwardDarbouxOp_inhomSolH hb (L.forwardDarbouxOp ψ) n m
      simp only [χ, χ₀, τ, forwardDarbouxOp, Pi.sub_apply] at hinh ⊢; linarith
    · have hev := L.eval_eq_opM_forwardDarbouxOp_of_hTilde_eq_zero ψ (hh n m)
      rw [hψ n m] at hev; exact hev.symm
  · rintro ⟨χ, χ₀, τ, hχ, hχ₀, hτ, rfl⟩ n m
    rw [L.eval_eq_opM_forwardDarbouxOp_of_hTilde_eq_zero _ (hh n m)]
    have hadd : L.forwardDarbouxOp (χ + χ₀) = τ := by
      ext n' m'; have h0 := hχ n' m'; have h1 := hχ₀ n' m'
      simp only [forwardDarbouxOp, Pi.add_apply] at h0 h1 ⊢; linarith
    rw [hadd, hτ n m]
/-- Explicit 1D parameterization of the general solution of `L ψ = 0` when `kInv = 0`. -/
theorem isSolution_iff_exists_1D_of_kInv_eq_zero (L : DiscreteHyperbolicOp)
    (hL : L.IsNonDegenerate) (hk : ∀ n m, L.kInv n m = 0) (ψ : ℤ → ℤ → ℝ) :
    L.IsSolution ψ ↔
      ∃ N M : ℤ → ℝ,
        ψ = L.homSolK N +
          L.inhomSolK (fun n m ↦ solveRec1D (fun n' ↦ -L.b n' m) 1 n * M m) := by
  have hkT : ∀ n m, L.kTilde n m = 0 := fun n m ↦
    (L.kInv_eq_zero_iff_kTilde_eq_zero (hL.1 (n - 1) m) (hL.2 n m)).mp (hk n m)
  rw [L.isSolution_iff_exists_decomposition_of_kTilde_eq_zero hL.1 hkT]
  constructor
  · rintro ⟨θ, θ₀, φ, hθ, hθ₀, hφ, rfl⟩
    obtain ⟨N, rfl⟩ := (L.backwardDarbouxOp_eq_zero_iff_exists_homSolK hL.1 θ).mp hθ
    let M : ℤ → ℝ := fun m ↦ φ 0 m
    have hφ_eq : φ = fun n m ↦ solveRec1D (fun n' ↦ -L.b n' m) 1 n * M m := by
      ext n m; have hne : ∀ n', -L.b n' m ≠ 0 := fun n' ↦ neg_ne_zero.mpr (hL.2 n' m)
      have hrec : ∀ n', φ (n' + 1) m = -L.b n' m * φ n' m := fun n' ↦ by
        have h0 := hφ n' m; simp only [opN] at h0; linarith
      have heq := @eq_solveRec1D_of_add_one _ (fun n' ↦ φ n' m) hne hrec n
      rw [heq, solveRec1D_eq_mul_one, mul_comm]
    have hdiff : ∀ n m, L.backwardDarbouxOp (θ₀ - L.inhomSolK φ) n m = 0 := fun n m ↦ by
      have h1 := hθ₀ n m; have h2 := L.backwardDarbouxOp_inhomSolK hL.1 φ n m
      simp only [backwardDarbouxOp, Pi.sub_apply] at h1 h2 ⊢; linarith
    obtain ⟨N₀, hN₀⟩ := (L.backwardDarbouxOp_eq_zero_iff_exists_homSolK hL.1 _).mp hdiff
    refine ⟨N + N₀, M, ?_⟩; ext n m
    have hsub := congr_fun (congr_fun hN₀ n) m; simp only [Pi.sub_apply] at hsub; rw [hφ_eq] at hsub
    simp only [Pi.add_apply, homSolK] at hsub ⊢; linarith
  · rintro ⟨N, M, rfl⟩
    let φ : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun n' ↦ -L.b n' m) 1 n * M m
    refine ⟨L.homSolK N, L.inhomSolK φ, φ,
      L.backwardDarbouxOp_homSolK hL.1 N, L.backwardDarbouxOp_inhomSolK hL.1 φ, fun n m ↦ ?_, rfl⟩
    have hne : ∀ n', -L.b n' m ≠ 0 := fun n' ↦ neg_ne_zero.mpr (hL.2 n' m)
    dsimp only [φ]; simp only [opN, solveRec1D_add_one hne 1 n]; ring
/-- Explicit 1D parameterization of the general solution of `L ψ = 0` when `hInv = 0`. -/
theorem isSolution_iff_exists_1D_of_hInv_eq_zero (L : DiscreteHyperbolicOp)
    (hL : L.IsNonDegenerate) (hh : ∀ n m, L.hInv n m = 0) (ψ : ℤ → ℤ → ℝ) :
    L.IsSolution ψ ↔
      ∃ M N : ℤ → ℝ,
        ψ = L.homSolH M +
          L.inhomSolH (fun n m ↦ solveRec1D (fun m' ↦ -L.a n m') 1 m * N n) := by
  have hhT : ∀ n m, L.hTilde n m = 0 := fun n m ↦
    (L.hInv_eq_zero_iff_hTilde_eq_zero (hL.1 n m) (hL.2 n (m - 1))).mp (hh n m)
  rw [L.isSolution_iff_exists_decomposition_of_hTilde_eq_zero hL.2 hhT]
  constructor
  · rintro ⟨χ, χ₀, τ, hχ, hχ₀, hτ, rfl⟩
    obtain ⟨M, rfl⟩ := (L.forwardDarbouxOp_eq_zero_iff_exists_homSolH hL.2 χ).mp hχ
    let N : ℤ → ℝ := fun n ↦ τ n 0
    have hτ_eq : τ = fun n m ↦ solveRec1D (fun m' ↦ -L.a n m') 1 m * N n := by
      ext n m; have hne : ∀ m', -L.a n m' ≠ 0 := fun m' ↦ neg_ne_zero.mpr (hL.1 n m')
      have hrec : ∀ m', τ n (m' + 1) = -L.a n m' * τ n m' := fun m' ↦ by
        have h0 := hτ n m'; simp only [opM] at h0; linarith
      have heq := @eq_solveRec1D_of_add_one _ (fun m' ↦ τ n m') hne hrec m
      rw [heq, solveRec1D_eq_mul_one, mul_comm]
    have hdiff : ∀ n m, L.forwardDarbouxOp (χ₀ - L.inhomSolH τ) n m = 0 := fun n m ↦ by
      have h1 := hχ₀ n m; have h2 := L.forwardDarbouxOp_inhomSolH hL.2 τ n m
      simp only [forwardDarbouxOp, Pi.sub_apply] at h1 h2 ⊢; linarith
    obtain ⟨M₀, hM₀⟩ := (L.forwardDarbouxOp_eq_zero_iff_exists_homSolH hL.2 _).mp hdiff
    refine ⟨M + M₀, N, ?_⟩; ext n m
    have hsub := congr_fun (congr_fun hM₀ n) m; simp only [Pi.sub_apply] at hsub; rw [hτ_eq] at hsub
    simp only [Pi.add_apply, homSolH] at hsub ⊢; linarith
  · rintro ⟨M, N, rfl⟩
    let τ : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun m' ↦ -L.a n m') 1 m * N n
    refine ⟨L.homSolH M, L.inhomSolH τ, τ,
      L.forwardDarbouxOp_homSolH hL.2 M, L.forwardDarbouxOp_inhomSolH hL.2 τ, fun n m ↦ ?_, rfl⟩
    have hne : ∀ m', -L.a n m' ≠ 0 := fun m' ↦ neg_ne_zero.mpr (hL.1 n m')
    dsimp only [τ]; simp only [opM, solveRec1D_add_one hne 1 m]; ring
/-- Initial-data expansion when `kInv = 0`: for `m : ℕ`, every solution `ψ` satisfies
`\psi_{n,m} = \alpha_{n,m} \psi_{n,0} + \sum_{j=0}^{m} \gamma^j_{n,m} \psi_{0,j}`. -/
theorem exists_initialData_expansion_of_kInv_eq_zero (L : DiscreteHyperbolicOp)
    (hL : L.IsNonDegenerate) (hk : ∀ n m, L.kInv n m = 0) :
    ∃ (α : ℤ → ℕ → ℝ) (γ : ℤ → ∀ m : ℕ, Fin (m + 1) → ℝ),
      ∀ ψ : ℤ → ℤ → ℝ, L.IsSolution ψ → ∀ (n : ℤ) (m : ℕ),
        ψ n (m : ℤ) =
          α n m * ψ n 0 + ∑ j : Fin (m + 1), γ n m j * ψ 0 (j.val : ℤ) := by
  let Ea : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun m' ↦ -L.a (n - 1) m') 1 m
  let Eb : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun n' ↦ -L.b n' m) 1 n
  let w : ℤ → ℕ → ℕ → ℝ := fun n m k ↦ Ea n (m : ℤ) / Ea n ((k : ℤ) + 1) * Eb n (k : ℤ)
  refine ⟨fun n m ↦ Ea n (m : ℤ),
    fun n m j ↦ (if j.val < m then w n m j.val * L.a (-1) (j.val : ℤ) else 0) +
      (if 0 < j.val then w n m (j.val - 1) else 0), fun ψ hψ n m ↦ ?_⟩
  have hkT : ∀ n' m', L.kTilde n' m' = 0 := fun n' m' ↦
    (L.kInv_eq_zero_iff_kTilde_eq_zero (hL.1 (n' - 1) m') (hL.2 n' m')).mp (hk n' m')
  let φ : ℤ → ℤ → ℝ := L.backwardDarbouxOp ψ
  have hφ_rec : ∀ n' m', φ (n' + 1) m' = -L.b n' m' * φ n' m' := fun n' m' ↦ by
    have hev := L.eval_eq_opN_backwardDarbouxOp_of_kTilde_eq_zero ψ (hkT n' m')
    rw [hψ n' m'] at hev; simp only [opN] at hev; linarith
  have hφ_eq : ∀ k : ℕ, φ n (k : ℤ) =
      Eb n (k : ℤ) * (ψ 0 ((k : ℤ) + 1) + L.a (-1) (k : ℤ) * ψ 0 (k : ℤ)) := fun k ↦ by
    have hne : ∀ n', -L.b n' (k : ℤ) ≠ 0 := fun n' ↦ neg_ne_zero.mpr (hL.2 n' (k : ℤ))
    have heq := @eq_solveRec1D_of_add_one _ (fun n' ↦ φ n' (k : ℤ)) hne
      (fun n' ↦ hφ_rec n' (k : ℤ)) n
    rw [heq, solveRec1D_eq_mul_one, mul_comm]; rfl
  have hψ_rec : ∀ m', ψ n (m' + 1) = -L.a (n - 1) m' * ψ n m' + φ n m' := fun m' ↦ by
    dsimp only [φ, backwardDarbouxOp]; ring
  have hne_a : ∀ m', -L.a (n - 1) m' ≠ 0 := fun m' ↦ neg_ne_zero.mpr (hL.1 (n - 1) m')
  have hψ_sol := @eq_solveRec1D_add_solveInhom1D_of_add_one _ _ (fun m' ↦ ψ n m')
    hne_a hψ_rec (m : ℤ)
  rw [solveRec1D_eq_mul_one, mul_comm (ψ n 0)] at hψ_sol
  have hant : antidiff1D (fun k ↦ φ n k / Ea n (k + 1)) (m : ℤ) =
      ∑ i ∈ Finset.range m, φ n (i : ℤ) / Ea n ((i : ℤ) + 1) := by
    unfold antidiff1D; split_ifs with h0 <;> [simp; omega]
  rw [hψ_sol]
  change Ea n (m : ℤ) * ψ n 0 +
    Ea n (m : ℤ) * antidiff1D (fun k ↦ φ n k / Ea n (k + 1)) (m : ℤ) = _
  rw [hant, Finset.mul_sum]; congr 1
  have hsum_eq :
      ∑ i ∈ Finset.range m, Ea n (m : ℤ) * (φ n (i : ℤ) / Ea n ((i : ℤ) + 1)) =
        ∑ i ∈ Finset.range m,
          (w n m i * L.a (-1) (i : ℤ) * ψ 0 (i : ℤ) + w n m i * ψ 0 (((i + 1 : ℕ) : ℤ))) :=
    Finset.sum_congr rfl (fun i _ ↦ by rw [hφ_eq i]; dsimp only [w]; push_cast; ring)
  rw [hsum_eq, Finset.sum_add_distrib]
  have hsum1 : ∑ i ∈ Finset.range m, w n m i * L.a (-1) (i : ℤ) * ψ 0 (i : ℤ) =
      ∑ j : Fin (m + 1),
        (if j.val < m then w n m j.val * L.a (-1) (j.val : ℤ) else 0) * ψ 0 (j.val : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
      zero_mul, add_zero, Finset.sum_range]
  have hsum2 : ∑ i ∈ Finset.range m, w n m i * ψ 0 (((i + 1 : ℕ) : ℤ)) =
      ∑ j : Fin (m + 1),
        (if 0 < j.val then w n m (j.val - 1) else 0) * ψ 0 (j.val : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_mul, zero_add, Fin.val_succ,
      Nat.succ_pos', Nat.add_sub_cancel, Finset.sum_range]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
/-- Initial-data expansion when `hInv = 0`: for `n : ℕ`, every solution `ψ` satisfies
`\psi_{n,m} = \beta_{n,m} \psi_{0,m} + \sum_{i=0}^{n} \delta^i_{n,m} \psi_{i,0}`. -/
theorem exists_initialData_expansion_of_hInv_eq_zero (L : DiscreteHyperbolicOp)
    (hL : L.IsNonDegenerate) (hh : ∀ n m, L.hInv n m = 0) :
    ∃ (β : ℕ → ℤ → ℝ) (δ : ∀ n : ℕ, ℤ → Fin (n + 1) → ℝ),
      ∀ ψ : ℤ → ℤ → ℝ, L.IsSolution ψ → ∀ (n : ℕ) (m : ℤ),
        ψ (n : ℤ) m =
          β n m * ψ 0 m + ∑ i : Fin (n + 1), δ n m i * ψ (i.val : ℤ) 0 := by
  let Eb : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun n' ↦ -L.b n' (m - 1)) 1 n
  let Ea : ℤ → ℤ → ℝ := fun n m ↦ solveRec1D (fun m' ↦ -L.a n m') 1 m
  let w : ℕ → ℤ → ℕ → ℝ := fun n m k ↦ Eb (n : ℤ) m / Eb ((k : ℤ) + 1) m * Ea (k : ℤ) m
  refine ⟨fun n m ↦ Eb (n : ℤ) m,
    fun n m i ↦ (if i.val < n then w n m i.val * L.b (i.val : ℤ) (-1) else 0) +
      (if 0 < i.val then w n m (i.val - 1) else 0), fun ψ hψ n m ↦ ?_⟩
  have hhT : ∀ n' m', L.hTilde n' m' = 0 := fun n' m' ↦
    (L.hInv_eq_zero_iff_hTilde_eq_zero (hL.1 n' m') (hL.2 n' (m' - 1))).mp (hh n' m')
  let τ : ℤ → ℤ → ℝ := L.forwardDarbouxOp ψ
  have hτ_rec : ∀ n' m', τ n' (m' + 1) = -L.a n' m' * τ n' m' := fun n' m' ↦ by
    have hev := L.eval_eq_opM_forwardDarbouxOp_of_hTilde_eq_zero ψ (hhT n' m')
    rw [hψ n' m'] at hev; simp only [opM] at hev; linarith
  have hτ_eq : ∀ k : ℕ, τ (k : ℤ) m =
      Ea (k : ℤ) m * (ψ ((k : ℤ) + 1) 0 + L.b (k : ℤ) (-1) * ψ (k : ℤ) 0) := fun k ↦ by
    have hne : ∀ m', -L.a (k : ℤ) m' ≠ 0 := fun m' ↦ neg_ne_zero.mpr (hL.1 (k : ℤ) m')
    have heq := @eq_solveRec1D_of_add_one _ (fun m' ↦ τ (k : ℤ) m') hne
      (fun m' ↦ hτ_rec (k : ℤ) m') m
    rw [heq, solveRec1D_eq_mul_one, mul_comm]; rfl
  have hψ_rec : ∀ n', ψ (n' + 1) m = -L.b n' (m - 1) * ψ n' m + τ n' m := fun n' ↦ by
    dsimp only [τ, forwardDarbouxOp]; ring
  have hne_b : ∀ n', -L.b n' (m - 1) ≠ 0 := fun n' ↦ neg_ne_zero.mpr (hL.2 n' (m - 1))
  have hψ_sol := @eq_solveRec1D_add_solveInhom1D_of_add_one _ _ (fun n' ↦ ψ n' m)
    hne_b hψ_rec (n : ℤ)
  rw [solveRec1D_eq_mul_one, mul_comm (ψ 0 m)] at hψ_sol
  have hant : antidiff1D (fun k ↦ τ k m / Eb (k + 1) m) (n : ℤ) =
      ∑ i ∈ Finset.range n, τ (i : ℤ) m / Eb ((i : ℤ) + 1) m := by
    unfold antidiff1D; split_ifs with h0 <;> [simp; omega]
  rw [hψ_sol]
  change Eb (n : ℤ) m * ψ 0 m +
    Eb (n : ℤ) m * antidiff1D (fun k ↦ τ k m / Eb (k + 1) m) (n : ℤ) = _
  rw [hant, Finset.mul_sum]; congr 1
  have hsum_eq :
      ∑ i ∈ Finset.range n, Eb (n : ℤ) m * (τ (i : ℤ) m / Eb ((i : ℤ) + 1) m) =
        ∑ i ∈ Finset.range n,
          (w n m i * L.b (i : ℤ) (-1) * ψ (i : ℤ) 0 + w n m i * ψ (((i + 1 : ℕ) : ℤ)) 0) :=
    Finset.sum_congr rfl (fun i _ ↦ by rw [hτ_eq i]; dsimp only [w]; push_cast; ring)
  rw [hsum_eq, Finset.sum_add_distrib]
  have hsum1 : ∑ i ∈ Finset.range n, w n m i * L.b (i : ℤ) (-1) * ψ (i : ℤ) 0 =
      ∑ i : Fin (n + 1),
        (if i.val < n then w n m i.val * L.b (i.val : ℤ) (-1) else 0) * ψ (i.val : ℤ) 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
      zero_mul, add_zero, Finset.sum_range]
  have hsum2 : ∑ i ∈ Finset.range n, w n m i * ψ (((i + 1 : ℕ) : ℤ)) 0 =
      ∑ i : Fin (n + 1),
        (if 0 < i.val then w n m (i.val - 1) else 0) * ψ (i.val : ℤ) 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_mul, zero_add, Fin.val_succ,
      Nat.succ_pos', Nat.add_sub_cancel, Finset.sum_range]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
/-- Positive direction of the discrete Laplace series `L_0, L_1, L_2, \dots`. -/
noncomputable def laplaceSeriesPos (L₀ : DiscreteHyperbolicOp) : ℕ → DiscreteHyperbolicOp
  | 0 => L₀
  | j + 1 => (laplaceSeriesPos L₀ j).laplaceForward
@[simp, grind =] theorem laplaceSeriesPos_zero (L₀ : DiscreteHyperbolicOp) :
    laplaceSeriesPos L₀ 0 = L₀ := rfl
@[simp, grind =] theorem laplaceSeriesPos_succ (L₀ : DiscreteHyperbolicOp) (j : ℕ) :
    laplaceSeriesPos L₀ (j + 1) = (laplaceSeriesPos L₀ j).laplaceForward := rfl
/-- Negative direction of the discrete Laplace series `L_0, L_{-1}, L_{-2}, \dots`. -/
noncomputable def laplaceSeriesNeg (L₀ : DiscreteHyperbolicOp) : ℕ → DiscreteHyperbolicOp
  | 0 => L₀
  | j + 1 => (laplaceSeriesNeg L₀ j).laplaceBackward
@[simp, grind =] theorem laplaceSeriesNeg_zero (L₀ : DiscreteHyperbolicOp) :
    laplaceSeriesNeg L₀ 0 = L₀ := rfl
@[simp, grind =] theorem laplaceSeriesNeg_succ (L₀ : DiscreteHyperbolicOp) (j : ℕ) :
    laplaceSeriesNeg L₀ (j + 1) = (laplaceSeriesNeg L₀ j).laplaceBackward := rfl
/-- Iterated forward Darboux operator `D_{r-1} \circ \dots \circ D_0`. -/
noncomputable def cascadeForward (L₀ : DiscreteHyperbolicOp) : ℕ → (ℤ → ℤ → ℝ) → (ℤ → ℤ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => (laplaceSeriesPos L₀ j).forwardDarbouxOp (cascadeForward L₀ j ψ)
@[simp, grind =] theorem cascadeForward_zero (L₀ : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) :
    cascadeForward L₀ 0 ψ = ψ := rfl
@[simp, grind =] theorem cascadeForward_succ (L₀ : DiscreteHyperbolicOp) (j : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeForward L₀ (j + 1) ψ =
      (laplaceSeriesPos L₀ j).forwardDarbouxOp (cascadeForward L₀ j ψ) := rfl
/-- Iterated backward Darboux operator `D'_{-s+1} \circ \dots \circ D'_0`. -/
noncomputable def cascadeBackward (L₀ : DiscreteHyperbolicOp) : ℕ → (ℤ → ℤ → ℝ) → (ℤ → ℤ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => (laplaceSeriesNeg L₀ j).backwardDarbouxOp (cascadeBackward L₀ j ψ)
@[simp, grind =] theorem cascadeBackward_zero (L₀ : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) :
    cascadeBackward L₀ 0 ψ = ψ := rfl
@[simp, grind =] theorem cascadeBackward_succ (L₀ : DiscreteHyperbolicOp) (j : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeBackward L₀ (j + 1) ψ =
      (laplaceSeriesNeg L₀ j).backwardDarbouxOp (cascadeBackward L₀ j ψ) := rfl
/-- Iterated inverse forward Darboux operator `D_0^{-1} \circ \dots \circ D_{r-1}^{-1}`. -/
noncomputable def cascadeInvPos (L₀ : DiscreteHyperbolicOp) : ℕ → (ℤ → ℤ → ℝ) → (ℤ → ℤ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => cascadeInvPos L₀ j ((laplaceSeriesPos L₀ j).forwardDarbouxInvOp ψ)
@[simp, grind =] theorem cascadeInvPos_zero (L₀ : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) :
    cascadeInvPos L₀ 0 ψ = ψ := rfl
@[simp, grind =] theorem cascadeInvPos_succ (L₀ : DiscreteHyperbolicOp) (j : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeInvPos L₀ (j + 1) ψ =
      cascadeInvPos L₀ j ((laplaceSeriesPos L₀ j).forwardDarbouxInvOp ψ) := rfl
/-- Iterated inverse backward Darboux operator `(D'_0)^{-1} \circ \dots \circ (D'_{-s+1})^{-1}`. -/
noncomputable def cascadeInvNeg (L₀ : DiscreteHyperbolicOp) : ℕ → (ℤ → ℤ → ℝ) → (ℤ → ℤ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => cascadeInvNeg L₀ j ((laplaceSeriesNeg L₀ j).backwardDarbouxInvOp ψ)
@[simp, grind =] theorem cascadeInvNeg_zero (L₀ : DiscreteHyperbolicOp) (ψ : ℤ → ℤ → ℝ) :
    cascadeInvNeg L₀ 0 ψ = ψ := rfl
@[simp, grind =] theorem cascadeInvNeg_succ (L₀ : DiscreteHyperbolicOp) (j : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeInvNeg L₀ (j + 1) ψ =
      cascadeInvNeg L₀ j ((laplaceSeriesNeg L₀ j).backwardDarbouxInvOp ψ) := rfl
theorem IsSolution.cascadeForward {L₀ : DiscreteHyperbolicOp} {r : ℕ} {ψ : ℤ → ℤ → ℝ}
    (hψ : L₀.IsSolution ψ)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m * (laplaceSeriesPos L₀ j).b n (m - 1) *
      (laplaceSeriesPos L₀ j).hInv n m ≠ 0) :
    (laplaceSeriesPos L₀ r).IsSolution (cascadeForward L₀ r ψ) := by
  induction r with
  | zero => exact hψ
  | succ j ih =>
    refine (ih (fun i hi ↦ hh i (Nat.lt_succ_of_lt hi))).forwardDarbouxOp (fun n m ↦ ?_)
    have h0 := hh j (Nat.lt_succ_self j) n m
    have ha : (laplaceSeriesPos L₀ j).a n m ≠ 0 := fun ha0 ↦ h0 (by simp [ha0])
    have hb : (laplaceSeriesPos L₀ j).b n (m - 1) ≠ 0 := fun hb0 ↦ h0 (by simp [hb0])
    rwa [(laplaceSeriesPos L₀ j).hTilde_eq_mul_hInv ha hb]
theorem cascadeInvPos_cascadeForward {L₀ : DiscreteHyperbolicOp} {r : ℕ} {ψ : ℤ → ℤ → ℝ}
    (hψ : L₀.IsSolution ψ)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m * (laplaceSeriesPos L₀ j).b n (m - 1) *
      (laplaceSeriesPos L₀ j).hInv n m ≠ 0) :
    cascadeInvPos L₀ r (cascadeForward L₀ r ψ) = ψ := by
  induction r with
  | zero => rfl
  | succ j ih =>
    simp only [cascadeInvPos_succ, cascadeForward_succ]
    have hsol_j := hψ.cascadeForward (fun i hi ↦ hh i (Nat.lt_succ_of_lt hi))
    have hinv : (laplaceSeriesPos L₀ j).forwardDarbouxInvOp
        ((laplaceSeriesPos L₀ j).forwardDarbouxOp (cascadeForward L₀ j ψ)) =
          cascadeForward L₀ j ψ := by
      ext n m; exact (laplaceSeriesPos L₀ j).forwardDarbouxInvOp_forwardDarbouxOp hsol_j
        (hh j (Nat.lt_succ_self j) n m)
    rw [hinv]; exact ih (fun i hi ↦ hh i (Nat.lt_succ_of_lt hi))
theorem IsSolution.cascadeInvPos {L₀ : DiscreteHyperbolicOp} {r : ℕ} {ψ_r : ℤ → ℤ → ℝ}
    (hψ : (laplaceSeriesPos L₀ r).IsSolution ψ_r)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m * (laplaceSeriesPos L₀ j).b n (m - 1) *
      (laplaceSeriesPos L₀ j).hInv n m ≠ 0) :
    L₀.IsSolution (cascadeInvPos L₀ r ψ_r) := by
  induction r generalizing ψ_r with
  | zero => exact hψ
  | succ j ih =>
    exact ih (hψ.forwardDarbouxInvOp (hh j (Nat.lt_succ_self j)))
      (fun i hi ↦ hh i (Nat.lt_succ_of_lt hi))
theorem cascadeForward_cascadeInvPos {L₀ : DiscreteHyperbolicOp} {r : ℕ} {ψ_r : ℤ → ℤ → ℝ}
    (hψ : (laplaceSeriesPos L₀ r).IsSolution ψ_r)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m * (laplaceSeriesPos L₀ j).b n (m - 1) *
      (laplaceSeriesPos L₀ j).hInv n m ≠ 0) :
    cascadeForward L₀ r (cascadeInvPos L₀ r ψ_r) = ψ_r := by
  induction r generalizing ψ_r with
  | zero => rfl
  | succ j ih =>
    simp only [cascadeInvPos_succ, cascadeForward_succ]
    rw [ih (hψ.forwardDarbouxInvOp (hh j (Nat.lt_succ_self j)))
      (fun i hi ↦ hh i (Nat.lt_succ_of_lt hi))]
    ext n m; exact (laplaceSeriesPos L₀ j).forwardDarbouxOp_forwardDarbouxInvOp hψ
      (hh j (Nat.lt_succ_self j)) n m
/-- Discrete Laplace cascade theorem in the positive direction. -/
theorem isSolution_iff_exists_cascadeInvPos (L₀ : DiscreteHyperbolicOp) (r : ℕ)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m * (laplaceSeriesPos L₀ j).b n (m - 1) *
      (laplaceSeriesPos L₀ j).hInv n m ≠ 0)
    (ψ₀ : ℤ → ℤ → ℝ) :
    L₀.IsSolution ψ₀ ↔
      ∃ ψ_r : ℤ → ℤ → ℝ,
        (laplaceSeriesPos L₀ r).IsSolution ψ_r ∧ ψ₀ = cascadeInvPos L₀ r ψ_r :=
  ⟨fun hψ₀ ↦ ⟨cascadeForward L₀ r ψ₀, hψ₀.cascadeForward hh,
    (cascadeInvPos_cascadeForward hψ₀ hh).symm⟩,
   fun ⟨_, hψ_r, h⟩ ↦ h ▸ hψ_r.cascadeInvPos hh⟩
theorem IsSolution.cascadeBackward {L₀ : DiscreteHyperbolicOp} {s : ℕ} {ψ : ℤ → ℤ → ℝ}
    (hψ : L₀.IsSolution ψ)
    (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).a (n - 1) m * (laplaceSeriesNeg L₀ j).b n m *
      (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) :
    (laplaceSeriesNeg L₀ s).IsSolution (cascadeBackward L₀ s ψ) := by
  induction s with
  | zero => exact hψ
  | succ j ih =>
    refine (ih (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))).backwardDarbouxOp (fun n m ↦ ?_)
    have h0 := hk j (Nat.lt_succ_self j) n m
    have ha : (laplaceSeriesNeg L₀ j).a (n - 1) m ≠ 0 := fun ha0 ↦ h0 (by simp [ha0])
    have hb : (laplaceSeriesNeg L₀ j).b n m ≠ 0 := fun hb0 ↦ h0 (by simp [hb0])
    rwa [(laplaceSeriesNeg L₀ j).kTilde_eq_mul_kInv ha hb]
theorem cascadeInvNeg_cascadeBackward {L₀ : DiscreteHyperbolicOp} {s : ℕ} {ψ : ℤ → ℤ → ℝ}
    (hψ : L₀.IsSolution ψ)
    (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).a (n - 1) m * (laplaceSeriesNeg L₀ j).b n m *
      (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) :
    cascadeInvNeg L₀ s (cascadeBackward L₀ s ψ) = ψ := by
  induction s with
  | zero => rfl
  | succ j ih =>
    simp only [cascadeInvNeg_succ, cascadeBackward_succ]
    have hsol_j := hψ.cascadeBackward (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))
    have hinv : (laplaceSeriesNeg L₀ j).backwardDarbouxInvOp
        ((laplaceSeriesNeg L₀ j).backwardDarbouxOp (cascadeBackward L₀ j ψ)) =
          cascadeBackward L₀ j ψ := by
      ext n m; exact (laplaceSeriesNeg L₀ j).backwardDarbouxInvOp_backwardDarbouxOp hsol_j
        (hk j (Nat.lt_succ_self j) n m)
    rw [hinv]; exact ih (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))
theorem IsSolution.cascadeInvNeg {L₀ : DiscreteHyperbolicOp} {s : ℕ} {ψ_s : ℤ → ℤ → ℝ}
    (hψ : (laplaceSeriesNeg L₀ s).IsSolution ψ_s)
    (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).a (n - 1) m * (laplaceSeriesNeg L₀ j).b n m *
      (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) :
    L₀.IsSolution (cascadeInvNeg L₀ s ψ_s) := by
  induction s generalizing ψ_s with
  | zero => exact hψ
  | succ j ih =>
    exact ih (hψ.backwardDarbouxInvOp (hk j (Nat.lt_succ_self j)))
      (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))
theorem cascadeBackward_cascadeInvNeg {L₀ : DiscreteHyperbolicOp} {s : ℕ} {ψ_s : ℤ → ℤ → ℝ}
    (hψ : (laplaceSeriesNeg L₀ s).IsSolution ψ_s)
    (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).a (n - 1) m * (laplaceSeriesNeg L₀ j).b n m *
      (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) :
    cascadeBackward L₀ s (cascadeInvNeg L₀ s ψ_s) = ψ_s := by
  induction s generalizing ψ_s with
  | zero => rfl
  | succ j ih =>
    simp only [cascadeInvNeg_succ, cascadeBackward_succ]
    rw [ih (hψ.backwardDarbouxInvOp (hk j (Nat.lt_succ_self j)))
      (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))]
    ext n m; exact (laplaceSeriesNeg L₀ j).backwardDarbouxOp_backwardDarbouxInvOp hψ
      (hk j (Nat.lt_succ_self j)) n m
/-- Discrete Laplace cascade theorem in the negative direction. -/
theorem isSolution_iff_exists_cascadeInvNeg (L₀ : DiscreteHyperbolicOp) (s : ℕ)
    (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).a (n - 1) m * (laplaceSeriesNeg L₀ j).b n m *
      (laplaceSeriesNeg L₀ j).kInv n m ≠ 0)
    (ψ₀ : ℤ → ℤ → ℝ) :
    L₀.IsSolution ψ₀ ↔
      ∃ ψ_s : ℤ → ℤ → ℝ,
        (laplaceSeriesNeg L₀ s).IsSolution ψ_s ∧ ψ₀ = cascadeInvNeg L₀ s ψ_s :=
  ⟨fun hψ₀ ↦ ⟨cascadeBackward L₀ s ψ₀, hψ₀.cascadeBackward hk,
    (cascadeInvNeg_cascadeBackward hψ₀ hk).symm⟩,
   fun ⟨_, hψ_s, h⟩ ↦ h ▸ hψ_s.cascadeInvNeg hk⟩
/-- Concrete counterexample on a genuine strictly non-degenerate operator with Laplace series
terminating at `r = 1` demonstrating that the literal printed subscript `b_{0,n-1,m}` in the
displayed cascade formula fails to invert the Laplace transformation or produce a solution of
`L₀ ψ = 0`, whereas `cascadeInvPos` (using `b_{0,n,m-1}`) succeeds. -/
theorem theorem4_printed_index_discrepancy_counterexample :
    ∃ (L₀ : DiscreteHyperbolicOp) (ψ₁ : ℤ → ℤ → ℝ),
      L₀.IsStrictlyNonDegenerate ∧
      (∀ n m, L₀.a n m * L₀.b n (m - 1) * L₀.hInv n m ≠ 0) ∧
      (∀ n m, (laplaceSeriesPos L₀ 1).hInv n m = 0) ∧
      (laplaceSeriesPos L₀ 1).IsSolution ψ₁ ∧
      L₀.IsSolution (cascadeInvPos L₀ 1 ψ₁) ∧
      ¬ L₀.IsSolution (fun n m ↦
        -(L₀.a n m * L₀.b (n - 1) m * L₀.hInv n m)⁻¹ *
          (ψ₁ n (m + 1) + L₀.a n m * ψ₁ n m)) := by
  let L₀ : DiscreteHyperbolicOp :=
    { a := fun _ _ ↦ -1
      b := fun _ m ↦ -((m : ℝ) ^ 2 + 2)
      c := fun _ m ↦ ((m - 2 : ℤ) : ℝ) ^ 2 + 2 }
  let ψ₁ : ℤ → ℤ → ℝ := fun _ m ↦ -(((m - 2 : ℤ) : ℝ) ^ 2 + 1)⁻¹
  have hL₀_strict : L₀.IsStrictlyNonDegenerate := by
    refine ⟨⟨fun _ _ ↦ by norm_num [L₀], fun _ m ↦ ?_⟩, fun _ m ↦ ?_⟩
    · dsimp only [L₀]; have hpos : (0 : ℝ) < (m : ℝ) ^ 2 + 2 := by positivity
      linarith
    · dsimp only [L₀]; have hpos : (0 : ℝ) < ((m - 2 : ℤ) : ℝ) ^ 2 + 2 := by positivity
      linarith
  have hhT0 : ∀ n m : ℤ, L₀.hTilde n m = 3 - 2 * (m : ℝ) := fun n m ↦ by
    dsimp only [DiscreteHyperbolicOp.hTilde, L₀]; push_cast; ring
  have hhT0_ne : ∀ n m : ℤ, L₀.hTilde n m ≠ 0 := fun n m ↦ by
    rw [hhT0]; intro h0
    have h2m : (2 * m : ℤ) = 3 := by exact_mod_cast (by linarith : (2 * (m : ℝ)) = 3)
    omega
  have hh0 : ∀ n m : ℤ, L₀.a n m * L₀.b n (m - 1) * L₀.hInv n m ≠ 0 := fun n m ↦ by
    rw [← L₀.hTilde_eq_mul_hInv (hL₀_strict.1.1 n m) (hL₀_strict.1.2 n (m - 1))]; exact hhT0_ne n m
  have hhT1_zero : ∀ n m : ℤ, (laplaceSeriesPos L₀ 1).hTilde n m = 0 := fun n m ↦ by
    rw [DiscreteHyperbolicOp.hTilde]
    simp only [laplaceSeriesPos_succ, laplaceSeriesPos_zero, laplaceForward_a, laplaceForward_b,
      laplaceForward_c]
    have hdiv1 : L₀.hTilde (n + 1) m / L₀.hTilde n m = 1 := by
      rw [hhT0 (n + 1) m, hhT0 n m, div_self (hhT0 (n + 1) m ▸ hhT0_ne (n + 1) m)]
    have hdiv2 : L₀.hTilde (n + 1) (m - 1) / L₀.hTilde n (m - 1) = 1 := by
      rw [hhT0 (n + 1) (m - 1), hhT0 n (m - 1),
        div_self (hhT0 (n + 1) (m - 1) ▸ hhT0_ne (n + 1) (m - 1))]
    rw [hdiv1, hdiv2, hhT0 (n + 1) m]; dsimp only [L₀]; push_cast; ring
  have hh1_zero : ∀ n m : ℤ, (laplaceSeriesPos L₀ 1).hInv n m = 0 := fun n m ↦ by
    have ha1 : (laplaceSeriesPos L₀ 1).a n m ≠ 0 := hL₀_strict.1.1 (n + 1) m
    have hb1 : (laplaceSeriesPos L₀ 1).b n (m - 1) ≠ 0 :=
      mul_ne_zero (hL₀_strict.1.2 n (m - 1 - 1))
        (div_ne_zero (hhT0_ne (n + 1) (m - 1)) (hhT0_ne n (m - 1)))
    exact ((laplaceSeriesPos L₀ 1).hInv_eq_zero_iff_hTilde_eq_zero ha1 hb1).mpr (hhT1_zero n m)
  have hψ₁_sol : (laplaceSeriesPos L₀ 1).IsSolution ψ₁ := fun n m ↦ by
    rw [(laplaceSeriesPos L₀ 1).eval_eq_opM_forwardDarbouxOp_of_hTilde_eq_zero ψ₁ (hhT1_zero n m)]
    have hfwd : ∀ n' m' : ℤ, (laplaceSeriesPos L₀ 1).forwardDarbouxOp ψ₁ n' m' = 1 :=
      fun n' m' ↦ by
        rw [DiscreteHyperbolicOp.forwardDarbouxOp]
        simp only [laplaceSeriesPos_succ, laplaceSeriesPos_zero, laplaceForward_b]
        have hdiv : L₀.hTilde (n' + 1) (m' - 1) / L₀.hTilde n' (m' - 1) = 1 := by
          rw [hhT0 (n' + 1) (m' - 1), hhT0 n' (m' - 1),
            div_self (hhT0 (n' + 1) (m' - 1) ▸ hhT0_ne (n' + 1) (m' - 1))]
        rw [hdiv, mul_one]; dsimp only [ψ₁, L₀]
        have hden : ((m' - 2 : ℤ) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
        field_simp; push_cast; ring
    rw [opM, hfwd n (m + 1), hfwd n m]; dsimp only [laplaceSeriesPos, laplaceForward, L₀]; ring
  refine ⟨L₀, ψ₁, hL₀_strict, hh0, hh1_zero, hψ₁_sol, hψ₁_sol.cascadeInvPos (fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0; exact hh0), ?_⟩
  intro hbad; have hbad00 := hbad 0 0
  dsimp only [DiscreteHyperbolicOp.eval, DiscreteHyperbolicOp.hInv, L₀, ψ₁] at hbad00
  norm_num at hbad00

end DiscreteHyperbolicOp

end Papers.arxiv_2506_18603
end
