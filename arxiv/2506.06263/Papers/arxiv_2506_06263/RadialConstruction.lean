module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06263.RealRootMonotonicity

import Mathlib.Algebra.Polynomial.BigOperators


/-!
# Radial Derivative Step Operator, Root Interlacing, Monotonicity, and Iterated Polynomials

Formalization under standard Lean axioms of the radial derivative operator
$S(X) = q Q(X) + m X Q'(X)$ associated with differentiating $X^q Q(X^m)$, real-root splitting
and interlacing (Lemma 3.1), monotonicity of the induced radial root maps
(Lemma 4.2), and the iterated polynomial sequence $(Q_k)_{1 \le k \le m}$
representing $(d/dz)^k P_{n,m}(z) = z^{m-k} Q_k(z^m)$.

## Main declarations

- `Papers.arxiv_2506_06263.radialStepPoly`,
  `Papers.arxiv_2506_06263.derivative_X_pow_mul_comp_X_pow_of_pos`,
  `Papers.arxiv_2506_06263.derivative_comp_X_pow_zero`: radial derivative operator and
  differentiation formulas for $X^q Q(X^m)$ over $\mathbb{R}$ and $\mathbb{C}$.
- `Papers.arxiv_2506_06263.radialStepSortedRoots`,
  `Papers.arxiv_2506_06263.radialStepSortedRoots_strict_interlace_and_eq`,
  `Papers.arxiv_2506_06263.radialZeroStepSortedRoots`,
  `Papers.arxiv_2506_06263.radialZeroStepSortedRoots_strict_interlace_and_eq`: positive root
  tuples, closed and strict interlacing, and partial-fraction equations for $q \ge 1$ and $q = 0$.
- `Papers.arxiv_2506_06263.monotone_radialStepSortedRoots`,
  `Papers.arxiv_2506_06263.strictMono_radialStepSortedRoots`,
  `Papers.arxiv_2506_06263.monotone_radialZeroStepSortedRoots`,
  `Papers.arxiv_2506_06263.strictMono_radialZeroStepSortedRoots`: monotonicity and strict
  monotonicity of the radial step root maps (Lemma 4.2).
- `Papers.arxiv_2506_06263.iteratedRadialPoly`,
  `Papers.arxiv_2506_06263.iterated_derivative_comp_X_pow`,
  `Papers.arxiv_2506_06263.iteratedRadialSortedRoots`,
  `Papers.arxiv_2506_06263.leadingCoeff_iteratedRadialPoly_m_prod`: iterated polynomials
  $(Q_k)_{1 \le k \le m}$, their positive root tuples, monotonicity, and leading coefficient
  $(nm)!/((n-1)m)!$ at $k = m$.
-/

public section

noncomputable section

open Polynomial Set

namespace Papers.arxiv_2506_06263

/-! ### Radial derivative operator and differentiation formulas -/

section RadialStepOperator

/-- The radial derivative step polynomial $S(X) = q Q(X) + m X Q'(X) \in \mathbb{R}[X]$
arising from differentiating $X^q Q(X^m)$. -/
def radialStepPoly (m q : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  C (q : ℝ) * Q + C (m : ℝ) * X * Q.derivative

/-- Definitional unfolding of `radialStepPoly`. -/
theorem radialStepPoly_def (m q : ℕ) (Q : ℝ[X]) :
    radialStepPoly m q Q = C (q : ℝ) * Q + C (m : ℝ) * X * Q.derivative := (rfl)

/-- Evaluation of `radialStepPoly m q Q` at a real point `x`. -/
@[simp, grind =]
theorem radialStepPoly_eval (m q : ℕ) (Q : ℝ[X]) (x : ℝ) :
    (radialStepPoly m q Q).eval x = (q : ℝ) * Q.eval x + (m : ℝ) * x * Q.derivative.eval x := by
  simp [radialStepPoly_def]

/-- Scaling `Q` by a real constant `c` scales `radialStepPoly m q Q` by `C c`. -/
theorem radialStepPoly_C_mul (m q : ℕ) (c : ℝ) (Q : ℝ[X]) :
    radialStepPoly m q (C c * Q) = C c * radialStepPoly m q Q := by
  rw [radialStepPoly_def, radialStepPoly_def, derivative_C_mul]
  ring

/-- Mapping coefficients from `ℝ` to `ℂ` commutes with `radialStepPoly`. -/
@[simp]
theorem map_radialStepPoly (m q : ℕ) (Q : ℝ[X]) :
    (radialStepPoly m q Q).map (algebraMap ℝ ℂ) =
      C (q : ℂ) * Q.map (algebraMap ℝ ℂ) +
        C (m : ℂ) * X * (Q.map (algebraMap ℝ ℂ)).derivative := by
  simp [radialStepPoly_def, derivative_map]

/-- Derivative formula for `Q.comp (X ^ m)` (`q = 0` case of Lemma `\label{lemmaConstruction}`). -/
theorem derivative_comp_X_pow_zero {m : ℕ} (Q : ℝ[X]) :
    (Q.comp (X ^ m)).derivative = C (m : ℝ) * X ^ (m - 1) * Q.derivative.comp (X ^ m) := by
  rw [derivative_comp, derivative_X_pow]

/-- Derivative formula for `X ^ q * Q.comp (X ^ m)` when `1 ≤ m` and `1 ≤ q`
(`q ≥ 1` case of Lemma `\label{lemmaConstruction}`). -/
theorem derivative_X_pow_mul_comp_X_pow_of_pos {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (Q : ℝ[X]) :
    (X ^ q * Q.comp (X ^ m)).derivative = X ^ (q - 1) * (radialStepPoly m q Q).comp (X ^ m) := by
  rw [derivative_mul, derivative_X_pow, derivative_comp_X_pow_zero Q, radialStepPoly_def]
  simp only [add_comp, mul_comp, C_comp, X_comp]
  have hexp : q + (m - 1) = q - 1 + m := by omega
  calc C (q : ℝ) * X ^ (q - 1) * Q.comp (X ^ m) +
          X ^ q * (C (m : ℝ) * X ^ (m - 1) * Q.derivative.comp (X ^ m))
      = X ^ (q - 1) * (C (q : ℝ) * Q.comp (X ^ m)) +
          C (m : ℝ) * (X ^ q * X ^ (m - 1)) * Q.derivative.comp (X ^ m) := by ring
    _ = X ^ (q - 1) * (C (q : ℝ) * Q.comp (X ^ m)) +
          C (m : ℝ) * (X ^ (q - 1) * X ^ m) * Q.derivative.comp (X ^ m) := by
          rw [← pow_add, ← pow_add, hexp]
    _ = X ^ (q - 1) * (C (q : ℝ) * Q.comp (X ^ m) +
          C (m : ℝ) * X ^ m * Q.derivative.comp (X ^ m)) := by ring

private lemma derivative_map_comp_X_pow_zero {m : ℕ} (Q : ℝ[X]) :
    ((Q.map (algebraMap ℝ ℂ)).comp (X ^ m)).derivative =
      C (m : ℂ) * X ^ (m - 1) * (Q.derivative.map (algebraMap ℝ ℂ)).comp (X ^ m) := by
  rw [derivative_comp, derivative_X_pow, derivative_map]

/-- Complex polynomial version of `derivative_X_pow_mul_comp_X_pow_of_pos` via
`.map (algebraMap ℝ ℂ)`. -/
theorem derivative_X_pow_mul_map_comp_X_pow_of_pos {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (Q : ℝ[X]) :
    (X ^ q * (Q.map (algebraMap ℝ ℂ)).comp (X ^ m)).derivative =
      X ^ (q - 1) * ((radialStepPoly m q Q).map (algebraMap ℝ ℂ)).comp (X ^ m) := by
  rw [derivative_mul, derivative_X_pow, derivative_map_comp_X_pow_zero Q, map_radialStepPoly]
  simp only [add_comp, mul_comp, C_comp, X_comp]
  have hexp : q + (m - 1) = q - 1 + m := by omega
  calc C (q : ℂ) * X ^ (q - 1) * (Q.map (algebraMap ℝ ℂ)).comp (X ^ m) +
          X ^ q * (C (m : ℂ) * X ^ (m - 1) *
            (Q.derivative.map (algebraMap ℝ ℂ)).comp (X ^ m))
      = X ^ (q - 1) * (C (q : ℂ) * (Q.map (algebraMap ℝ ℂ)).comp (X ^ m)) +
          C (m : ℂ) * (X ^ q * X ^ (m - 1)) *
            (Q.derivative.map (algebraMap ℝ ℂ)).comp (X ^ m) := by ring
    _ = X ^ (q - 1) * (C (q : ℂ) * (Q.map (algebraMap ℝ ℂ)).comp (X ^ m)) +
          C (m : ℂ) * (X ^ (q - 1) * X ^ m) *
            (Q.derivative.map (algebraMap ℝ ℂ)).comp (X ^ m) := by
          rw [← pow_add, ← pow_add, hexp]
    _ = X ^ (q - 1) * (C (q : ℂ) * (Q.map (algebraMap ℝ ℂ)).comp (X ^ m) +
          C (m : ℂ) * X ^ m * (Q.derivative.map (algebraMap ℝ ℂ)).comp (X ^ m)) := by ring
    _ = X ^ (q - 1) * (C (q : ℂ) * (Q.map (algebraMap ℝ ℂ)).comp (X ^ m) +
          C (m : ℂ) * X ^ m * (Q.map (algebraMap ℝ ℂ)).derivative.comp (X ^ m)) := by
          rw [derivative_map]

/-- `radialPolyReal n m r` expressed as a composition with `X ^ m`. -/
theorem radialPolyReal_eq_comp_X_pow (n m : ℕ) (r : Fin n → ℝ) :
    radialPolyReal n m r = (∏ j : Fin n, (X - C (r j ^ m))).comp (X ^ m) := by
  rw [radialPolyReal_def, prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [sub_comp]

/-- `radialPoly n m r` expressed as a mapped composition with `X ^ m`. -/
theorem radialPoly_eq_map_comp_X_pow (n m : ℕ) (r : Fin n → ℝ) :
    radialPoly n m r =
      ((∏ j : Fin n, (X - C (r j ^ m))).map (algebraMap ℝ ℂ)).comp (X ^ m) := by
  rw [← map_radialPolyReal, radialPolyReal_eq_comp_X_pow, map_comp]
  simp

end RadialStepOperator

/-! ### Weight and tuple extensions for `q ≥ 1` -/

section RadialStepWeightsAndTuples

/-- Prepend `0` to a positive nondecreasing `n`-tuple to obtain an ordered `(n + 1)`-tuple. -/
def extendZeroTuple {n : ℕ} (z : PosOrderedTuple n) : OrderedTuple (n + 1) :=
  ⟨Fin.cons 0 z.1, by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j' => exact (z.2.2 j').le
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' => exact z.2.1 (Fin.succ_le_succ_iff.mp hij)⟩

/-- Entry `0` of `extendZeroTuple z` is `0`. -/
@[simp, grind =]
theorem extendZeroTuple_zero {n : ℕ} (z : PosOrderedTuple n) :
    (extendZeroTuple z).1 0 = 0 := (rfl)

/-- Entry `j.succ` of `extendZeroTuple z` is `z.1 j`. -/
@[simp, grind =]
theorem extendZeroTuple_succ {n : ℕ} (z : PosOrderedTuple n) (j : Fin n) :
    (extendZeroTuple z).1 j.succ = z.1 j := (rfl)

/-- `extendZeroTuple` is monotone on `PosOrderedTuple n`. -/
theorem monotone_extendZeroTuple {n : ℕ} : Monotone (extendZeroTuple (n := n)) := by
  intro z z' hzz' i
  refine Fin.cases le_rfl (fun j ↦ hzz' j) i

/-- `extendZeroTuple` is strictly monotone on `PosOrderedTuple n`. -/
theorem strictMono_extendZeroTuple {n : ℕ} : StrictMono (extendZeroTuple (n := n)) := by
  intro z z' hlt
  refine lt_of_le_of_ne (monotone_extendZeroTuple hlt.le) fun heq ↦ hlt.ne ?_
  apply Subtype.ext
  funext j
  exact congrFun (congrArg Subtype.val heq) j.succ

/-- If `z.1` is strictly increasing, then `(extendZeroTuple z).1` is strictly increasing. -/
theorem strictMono_extendZeroTuple_val {n : ℕ} {z : PosOrderedTuple n} (hz : StrictMono z.1) :
    StrictMono (extendZeroTuple z).1 := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j' => simpa using z.2.2 j'
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j' => exact hz (Fin.succ_lt_succ_iff.mp hij)

/-- Weight vector `(q, m, ..., m)` of length `n + 1` corresponding to `q Q(X) + m X Q'(X)`. -/
def radialStepWeights (n m q : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cons (q : ℝ) (fun _ : Fin n ↦ (m : ℝ))

/-- Entry `0` of `radialStepWeights n m q` is `(q : ℝ)`. -/
@[simp, grind =]
theorem radialStepWeights_zero (n m q : ℕ) :
    radialStepWeights n m q 0 = (q : ℝ) := (rfl)

/-- Entry `j.succ` of `radialStepWeights n m q` is `(m : ℝ)`. -/
@[simp, grind =]
theorem radialStepWeights_succ (n m q : ℕ) (j : Fin n) :
    radialStepWeights n m q j.succ = (m : ℝ) := (rfl)

/-- Every entry of `radialStepWeights n m q` is strictly positive when `1 ≤ m` and `1 ≤ q`. -/
theorem radialStepWeights_pos {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (i : Fin (n + 1)) :
    0 < radialStepWeights n m q i := by
  refine Fin.cases ?_ (fun _ ↦ ?_) i
  · exact Nat.cast_pos.mpr (by omega)
  · exact Nat.cast_pos.mpr (by omega)

/-- Sum of `radialStepWeights n m q` equals `((q + m * n : ℕ) : ℝ)`. -/
theorem sum_radialStepWeights (n m q : ℕ) :
    ∑ i : Fin (n + 1), radialStepWeights n m q i = ((q + m * n : ℕ) : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp only [radialStepWeights_zero, radialStepWeights_succ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  ring

/-- Identity `radialStepPoly m q Q = weightedRootDerivPoly w zExt.1` for
`Q = ∏ j : Fin n, (X - C (z.1 j))`. -/
theorem radialStepPoly_eq_weightedRootDerivPoly (n m q : ℕ) (z : PosOrderedTuple n) :
    radialStepPoly m q (∏ j : Fin n, (X - C (z.1 j))) =
      weightedRootDerivPoly (radialStepWeights n m q) (extendZeroTuple z).1 := by
  classical
  rw [radialStepPoly_def, derivative_prod_finset, weightedRootDerivPoly_def, Fin.sum_univ_succ]
  simp only [radialStepWeights_zero, radialStepWeights_succ]
  congr 1
  · congr 1
    refine Finset.prod_bij (fun (j : Fin n) _ ↦ j.succ)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun i hi ↦ ?_)
      (fun j _ ↦ by simp)
    cases i using Fin.cases with
    | zero => exact False.elim ((Finset.mem_erase.mp hi).1 rfl)
    | succ j => exact ⟨j, Finset.mem_univ j, rfl⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase j.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ 0⟩
    have hprod_erase :
        ∏ l ∈ Finset.univ.erase j.succ, (X - C ((extendZeroTuple z).1 l)) =
          X * ∏ k ∈ Finset.univ.erase j, (X - C (z.1 k)) := by
      rw [← Finset.mul_prod_erase _ _ h0mem]
      simp only [extendZeroTuple_zero, map_zero, sub_zero]
      congr 1
      refine (Finset.prod_bij (fun (k : Fin n) _ ↦ k.succ)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.succ_injective _ h),
            Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
        (fun i hi ↦ ?_)
        (fun k _ ↦ by simp)).symm
      obtain ⟨hi0, hij⟩ := Finset.mem_erase.mp hi
      obtain ⟨hij', _⟩ := Finset.mem_erase.mp hij
      cases i using Fin.cases with
      | zero => exact False.elim (hi0 rfl)
      | succ k =>
        exact ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ hij' (congrArg Fin.succ h),
          Finset.mem_univ k⟩, rfl⟩
    have hderiv1 : (X - C (z.1 j)).derivative = 1 := by simp
    rw [hderiv1, mul_one, hprod_erase]
    ring

/-- Degree of `radialStepPoly m q (∏ j, (X - C (z.1 j)))` is `n` when `1 ≤ n`, `1 ≤ q`. -/
theorem natDegree_radialStepPoly_prod {n m q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) :
    (radialStepPoly m q (∏ j : Fin n, (X - C (z.1 j)))).natDegree = n := by
  have hsum_pos : 0 < ∑ i : Fin (n + 1), radialStepWeights n m q i := by
    rw [sum_radialStepWeights]
    exact Nat.cast_pos.mpr (by omega)
  rw [radialStepPoly_eq_weightedRootDerivPoly,
    (natDegree_and_leadingCoeff_weightedRootDerivPoly hsum_pos.ne' _).1]
  omega

/-- Leading coefficient of `radialStepPoly m q (∏ j, (X - C (z.1 j)))` is `((q + m * n : ℕ) : ℝ)`
when `1 ≤ q`. -/
theorem leadingCoeff_radialStepPoly_prod {n m q : ℕ} (hq : 1 ≤ q)
    (z : PosOrderedTuple n) :
    (radialStepPoly m q (∏ j : Fin n, (X - C (z.1 j)))).leadingCoeff =
      ((q + m * n : ℕ) : ℝ) := by
  have hsum_pos : 0 < ∑ i : Fin (n + 1), radialStepWeights n m q i := by
    rw [sum_radialStepWeights]
    exact Nat.cast_pos.mpr (by omega)
  rw [radialStepPoly_eq_weightedRootDerivPoly,
    (natDegree_and_leadingCoeff_weightedRootDerivPoly hsum_pos.ne' _).2,
    sum_radialStepWeights]

/-- `radialStepPoly m q (∏ j, (X - C (z.1 j)))` splits completely over `ℝ` when `1 ≤ n`, `1 ≤ m`,
`1 ≤ q`. -/
theorem splits_radialStepPoly_prod {n m q : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) :
    (radialStepPoly m q (∏ j : Fin n, (X - C (z.1 j)))).Splits := by
  rw [radialStepPoly_eq_weightedRootDerivPoly]
  exact splits_weightedRootDerivPoly (by omega : 2 ≤ n + 1) (radialStepWeights n m q)
    (radialStepWeights_pos hm hq) (extendZeroTuple z)

/-- `radialStepPoly m q (∏ j, (X - C (z.1 j)))` has `n` real roots counted with multiplicity when
`1 ≤ n`, `1 ≤ m`, `1 ≤ q`. -/
theorem card_roots_radialStepPoly_prod {n m q : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) :
    (radialStepPoly m q (∏ j : Fin n, (X - C (z.1 j)))).roots.card = n := by
  rw [radialStepPoly_eq_weightedRootDerivPoly]
  have h := card_roots_weightedRootDerivPoly (by omega : 2 ≤ n + 1) (radialStepWeights n m q)
    (radialStepWeights_pos hm hq) (extendZeroTuple z)
  omega

end RadialStepWeightsAndTuples

/-! ### Sorted root maps, interlacing, and Lemma `\label{monotonicitym}` -/

section RadialSortedRootsAndMonotonicity

/-- For `1 ≤ m`, `1 ≤ q`, and `z : PosOrderedTuple n`, the nondecreasing tuple of `n` positive
roots of `radialStepPoly m q (∏ j, (X - C (z.1 j)))`. -/
def radialStepSortedRoots {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (z : PosOrderedTuple n) :
    PosOrderedTuple n :=
  ⟨fun j : Fin n ↦
      (weightedDerivSortedRoots (by have := j.isLt; omega : 2 ≤ n + 1)
        (radialStepWeights n m q) (radialStepWeights_pos hm hq) (extendZeroTuple z)).1
        ⟨j.val, by omega⟩,
    ⟨fun i j hij ↦
      (weightedDerivSortedRoots (by have := j.isLt; omega : 2 ≤ n + 1)
        (radialStepWeights n m q) (radialStepWeights_pos hm hq) (extendZeroTuple z)).2
        (Fin.mk_le_mk.mpr hij),
     fun j ↦ by
       have hn1 : 2 ≤ n + 1 := by have := j.isLt; omega
       let s : Fin ((n + 1) - 1) := ⟨j.val, by omega⟩
       have hIcc := weightedDerivSortedRoots_mem_Icc hn1 (radialStepWeights n m q)
         (radialStepWeights_pos hm hq) (extendZeroTuple z) s
       have hnonneg :
           0 ≤ (weightedDerivSortedRoots hn1 (radialStepWeights n m q)
             (radialStepWeights_pos hm hq) (extendZeroTuple z)).1 s := by
         have h0 : 0 ≤ (extendZeroTuple z).1 ⟨s.val, by omega⟩ := by
           refine Fin.cases le_rfl (fun k ↦ (z.2.2 k).le) ⟨s.val, by omega⟩
         exact h0.trans hIcc.1
       have hne0 :
           (weightedDerivSortedRoots hn1 (radialStepWeights n m q)
             (radialStepWeights_pos hm hq) (extendZeroTuple z)).1 s ≠ 0 := by
         intro heq0
         have hmem_roots :
             (weightedDerivSortedRoots hn1 (radialStepWeights n m q)
               (radialStepWeights_pos hm hq) (extendZeroTuple z)).1 s ∈
               (weightedRootDerivPoly (radialStepWeights n m q) (extendZeroTuple z).1).roots := by
           rw [weightedDerivSortedRoots_def,
             mem_roots_iff_mem_range_sortedRootsAsc _ _
               (card_roots_weightedRootDerivPoly hn1 (radialStepWeights n m q)
                 (radialStepWeights_pos hm hq) (extendZeroTuple z))]
           exact ⟨s, rfl⟩
         rw [← radialStepPoly_eq_weightedRootDerivPoly] at hmem_roots
         have heval_s :
             (radialStepPoly m q (∏ l : Fin n, (X - C (z.1 l)))).eval
               ((weightedDerivSortedRoots hn1 (radialStepWeights n m q)
                 (radialStepWeights_pos hm hq) (extendZeroTuple z)).1 s) = 0 :=
           IsRoot.def.mp (isRoot_of_mem_roots hmem_roots)
         have heval0 :
             (radialStepPoly m q (∏ l : Fin n, (X - C (z.1 l)))).eval 0 = 0 :=
           (congrArg (fun x ↦
             (radialStepPoly m q (∏ l : Fin n, (X - C (z.1 l)))).eval x) heq0.symm).trans
             heval_s
         rw [radialStepPoly_eval] at heval0
         have hprod_eval : (∏ l : Fin n, (X - C (z.1 l))).eval 0 = ∏ l : Fin n, (-z.1 l) := by
           simp [eval_prod]
         rw [hprod_eval, mul_zero, zero_mul, add_zero] at heval0
         have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
         have hprod_ne : (∏ l : Fin n, (-z.1 l)) ≠ 0 :=
           Finset.prod_ne_zero_iff.mpr fun l _ ↦ neg_ne_zero.mpr (z.2.2 l).ne'
         exact mul_ne_zero hq_ne hprod_ne heval0
       exact lt_of_le_of_ne hnonneg hne0.symm⟩⟩

/-- Componentwise evaluation of `radialStepSortedRoots`. -/
@[simp, grind =]
theorem radialStepSortedRoots_apply {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) (j : Fin n) :
    (radialStepSortedRoots hm hq z).1 j =
      (weightedDerivSortedRoots (by have := j.isLt; omega : 2 ≤ n + 1)
        (radialStepWeights n m q) (radialStepWeights_pos hm hq) (extendZeroTuple z)).1
        ⟨j.val, by omega⟩ := (rfl)

/-- Positivity of every entry of `radialStepSortedRoots`. -/
theorem radialStepSortedRoots_pos {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) (j : Fin n) :
    0 < (radialStepSortedRoots hm hq z).1 j :=
  (radialStepSortedRoots hm hq z).2.2 j

/-- Closed upper interlacing bound `(radialStepSortedRoots hm hq z).1 j ≤ z.1 j`. -/
theorem radialStepSortedRoots_le {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) (j : Fin n) :
    (radialStepSortedRoots hm hq z).1 j ≤ z.1 j := by
  have hn1 : 2 ≤ n + 1 := by have := j.isLt; omega
  have hIcc := weightedDerivSortedRoots_mem_Icc hn1 (radialStepWeights n m q)
    (radialStepWeights_pos hm hq) (extendZeroTuple z) ⟨j.val, by omega⟩
  have hsucc : (extendZeroTuple z).1 ⟨j.val + 1, by omega⟩ = z.1 j :=
    extendZeroTuple_succ z j
  rw [radialStepSortedRoots_apply]
  exact hIcc.2.trans_eq hsucc

/-- Closed lower interlacing bound `z.1 ⟨j.val - 1, _⟩ ≤ (radialStepSortedRoots hm hq z).1 j`
for `0 < j.val`. -/
theorem le_radialStepSortedRoots {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) (j : Fin n) (hj : 0 < j.val) :
    z.1 ⟨j.val - 1, by omega⟩ ≤ (radialStepSortedRoots hm hq z).1 j := by
  have hn1 : 2 ≤ n + 1 := by have := j.isLt; omega
  have hIcc := weightedDerivSortedRoots_mem_Icc hn1 (radialStepWeights n m q)
    (radialStepWeights_pos hm hq) (extendZeroTuple z) ⟨j.val, by omega⟩
  have hprev : (extendZeroTuple z).1 ⟨j.val, by omega⟩ = z.1 ⟨j.val - 1, by omega⟩ := by
    have hidx : (⟨j.val, by omega⟩ : Fin (n + 1)) = (⟨j.val - 1, by omega⟩ : Fin n).succ := by
      ext
      simp
      omega
    rw [hidx, extendZeroTuple_succ]
  rw [radialStepSortedRoots_apply]
  exact hprev.symm.trans_le hIcc.1

/-- Strict interlacing and partial-fraction zero equation `\eqref{rootsS}` for
`radialStepSortedRoots` when `z.1` is strictly increasing. -/
theorem radialStepSortedRoots_strict_interlace_and_eq {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    {z : PosOrderedTuple n} (hz : StrictMono z.1) (k : Fin n) :
    (radialStepSortedRoots hm hq z).1 k < z.1 k ∧
      (∀ hk : 0 < k.val, z.1 ⟨k.val - 1, by omega⟩ < (radialStepSortedRoots hm hq z).1 k) ∧
      (q : ℝ) / (radialStepSortedRoots hm hq z).1 k +
        ∑ j : Fin n, (m : ℝ) / ((radialStepSortedRoots hm hq z).1 k - z.1 j) = 0 := by
  have hn1 : 2 ≤ n + 1 := by have := k.isLt; omega
  let s : Fin ((n + 1) - 1) := ⟨k.val, by omega⟩
  have hlt_ext :
      (extendZeroTuple z).1 ⟨s.val, by omega⟩ < (extendZeroTuple z).1 ⟨s.val + 1, by omega⟩ :=
    strictMono_extendZeroTuple_val hz (Fin.mk_lt_mk.mpr (by simp [s]))
  obtain ⟨hIoo, hsum⟩ := weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero hn1
    (radialStepWeights n m q) (radialStepWeights_pos hm hq) (extendZeroTuple z) s hlt_ext
  have hsucc : (extendZeroTuple z).1 ⟨s.val + 1, by omega⟩ = z.1 k :=
    extendZeroTuple_succ z k
  refine ⟨?_, ?_, ?_⟩
  · rw [radialStepSortedRoots_apply]
    exact hIoo.2.trans_eq hsucc
  · intro hk
    have hprev : (extendZeroTuple z).1 ⟨s.val, by omega⟩ = z.1 ⟨k.val - 1, by omega⟩ := by
      have hidx : (⟨s.val, by omega⟩ : Fin (n + 1)) = (⟨k.val - 1, by omega⟩ : Fin n).succ := by
        ext
        simp [s]
        omega
      rw [hidx, extendZeroTuple_succ]
    rw [radialStepSortedRoots_apply]
    exact hprev.symm.trans_lt hIoo.1
  · rw [Fin.sum_univ_succ] at hsum
    dsimp [s] at hsum
    rw [radialStepSortedRoots_apply]
    simpa [radialStepWeights_zero, radialStepWeights_succ, extendZeroTuple_zero,
      extendZeroTuple_succ] using hsum

/-- `radialStepSortedRoots` agrees with `sortedRootsAsc` of
`radialStepPoly m q (∏ j, (X - C (z.1 j)))`. -/
theorem sortedRootsAsc_radialStepPoly_prod {n m q : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (z : PosOrderedTuple n) :
    sortedRootsAsc (radialStepPoly m q (∏ j : Fin n, (X - C (z.1 j)))) n
        (card_roots_radialStepPoly_prod hn hm hq z) =
      ⟨(radialStepSortedRoots hm hq z).1, (radialStepSortedRoots hm hq z).2.1⟩ := by
  apply Subtype.ext
  funext j
  simp [sortedRootsAsc_apply, radialStepSortedRoots_apply, weightedDerivSortedRoots_apply,
    radialStepPoly_eq_weightedRootDerivPoly]

/-- For `2 ≤ n` and `z : PosOrderedTuple n`, the nondecreasing tuple of `n - 1` positive roots
of `Q'` where `Q = ∏ j, (X - C (z.1 j))` (`q = 0` case of Lemma `\label{lemmaConstruction}`). -/
def radialZeroStepSortedRoots {n : ℕ} (hn : 2 ≤ n) (z : PosOrderedTuple n) :
    PosOrderedTuple (n - 1) :=
  let μ := weightedDerivSortedRoots hn (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    ⟨z.1, z.2.1⟩
  ⟨μ.1, ⟨μ.2, fun k ↦ lt_of_lt_of_le (z.2.2 ⟨k.val, by omega⟩)
    (weightedDerivSortedRoots_mem_Icc hn (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      ⟨z.1, z.2.1⟩ k).1⟩⟩

/-- Definitional unfolding of `radialZeroStepSortedRoots`. -/
theorem radialZeroStepSortedRoots_def {n : ℕ} (hn : 2 ≤ n) (z : PosOrderedTuple n) :
    radialZeroStepSortedRoots hn z =
      let μ := weightedDerivSortedRoots hn (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        ⟨z.1, z.2.1⟩
      ⟨μ.1, ⟨μ.2, fun k ↦ lt_of_lt_of_le (z.2.2 ⟨k.val, by omega⟩)
        (weightedDerivSortedRoots_mem_Icc hn (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
          ⟨z.1, z.2.1⟩ k).1⟩⟩ := (rfl)

/-- Componentwise evaluation of `radialZeroStepSortedRoots`. -/
@[simp, grind =]
theorem radialZeroStepSortedRoots_apply {n : ℕ} (hn : 2 ≤ n) (z : PosOrderedTuple n)
    (k : Fin (n - 1)) :
    (radialZeroStepSortedRoots hn z).1 k =
      (weightedDerivSortedRoots hn (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        ⟨z.1, z.2.1⟩).1 k := (rfl)

/-- Closed interlacing `z_k ≤ s'_k ≤ z_{k+1}` for `radialZeroStepSortedRoots`. -/
theorem radialZeroStepSortedRoots_mem_Icc {n : ℕ} (hn : 2 ≤ n) (z : PosOrderedTuple n)
    (k : Fin (n - 1)) :
    (radialZeroStepSortedRoots hn z).1 k ∈
      Set.Icc (z.1 ⟨k.val, by omega⟩) (z.1 ⟨k.val + 1, by omega⟩) :=
  weightedDerivSortedRoots_mem_Icc hn (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    ⟨z.1, z.2.1⟩ k

/-- Strict interlacing and partial-fraction zero equation `\eqref{rootsS}` at `q = 0` for
`radialZeroStepSortedRoots` when `z.1` is strictly increasing. -/
theorem radialZeroStepSortedRoots_strict_interlace_and_eq {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    {z : PosOrderedTuple n} (hz : StrictMono z.1) (k : Fin (n - 1)) :
    (radialZeroStepSortedRoots hn z).1 k ∈
        Set.Ioo (z.1 ⟨k.val, by omega⟩) (z.1 ⟨k.val + 1, by omega⟩) ∧
      (0 : ℝ) / (radialZeroStepSortedRoots hn z).1 k +
        ∑ j : Fin n, (m : ℝ) / ((radialZeroStepSortedRoots hn z).1 k - z.1 j) = 0 := by
  have hlt : z.1 ⟨k.val, by omega⟩ < z.1 ⟨k.val + 1, by omega⟩ :=
    hz (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨hIoo, hsum⟩ := weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero hn
    (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ⟨z.1, z.2.1⟩ k hlt
  refine ⟨hIoo, ?_⟩
  rw [radialZeroStepSortedRoots_apply]
  have hmul :
      ∑ j : Fin n,
        (m : ℝ) / ((weightedDerivSortedRoots hn (fun _ : Fin n ↦ (1 : ℝ))
          (fun _ ↦ zero_lt_one) ⟨z.1, z.2.1⟩).1 k - z.1 j) = 0 := by
    have h1 :
        ∑ j : Fin n,
          (m : ℝ) * (1 / ((weightedDerivSortedRoots hn (fun _ : Fin n ↦ (1 : ℝ))
            (fun _ ↦ zero_lt_one) ⟨z.1, z.2.1⟩).1 k - z.1 j)) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    simpa [div_eq_mul_inv] using h1
  rw [zero_div, zero_add, hmul]

/-- `radialZeroStepSortedRoots` agrees with `sortedRootsAsc` of the derivative of
`∏ j, (X - C (z.1 j))`. -/
theorem sortedRootsAsc_derivative_prod {n : ℕ} (hn : 2 ≤ n) (z : PosOrderedTuple n) :
    ∃ hcard' : (∏ j : Fin n, (X - C (z.1 j))).derivative.roots.card = n - 1,
      sortedRootsAsc (∏ j : Fin n, (X - C (z.1 j))).derivative (n - 1) hcard' =
        ⟨(radialZeroStepSortedRoots hn z).1, (radialZeroStepSortedRoots hn z).2.1⟩ := by
  let Q : ℝ[X] := ∏ j : Fin n, (X - C (z.1 j))
  have hsplits : Q.Splits := Splits.prod fun j _ ↦ Splits.X_sub_C _
  have hcard : Q.roots.card = n := by
    rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero (z.1 j))]
    simp [roots_X_sub_C]
  obtain ⟨hcard', hsorted⟩ := card_roots_derivative_of_splits hsplits hn hcard
  have hQ_sorted : sortedRootsAsc Q n hcard = ⟨z.1, z.2.1⟩ := by
    refine sortedRootsAsc_unique hcard one_ne_zero ⟨z.1, z.2.1⟩ ?_
    simp [Q]
  refine ⟨hcard', ?_⟩
  rw [hsorted, hQ_sorted]
  apply Subtype.ext
  funext k
  rfl

/-- Lemma `\label{monotonicitym}` (`q ≥ 1` case): for `1 ≤ m` and `1 ≤ q`,
`radialStepSortedRoots hm hq` is monotone with respect to componentwise order on
`PosOrderedTuple n`. -/
theorem monotone_radialStepSortedRoots {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    Monotone (radialStepSortedRoots (n := n) hm hq) := by
  intro z z' hzz' j
  have hn1 : 2 ≤ n + 1 := by have := j.isLt; omega
  exact monotone_weightedDerivSortedRoots hn1 (radialStepWeights n m q)
    (radialStepWeights_pos hm hq) (monotone_extendZeroTuple hzz') ⟨j.val, by omega⟩

/-- Lemma `\label{monotonicitym}` (`q ≥ 1` case, strict monotonicity): for `1 ≤ m` and `1 ≤ q`,
`radialStepSortedRoots hm hq` is strictly monotone on `PosOrderedTuple n`. -/
theorem strictMono_radialStepSortedRoots {n m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    StrictMono (radialStepSortedRoots (n := n) hm hq) := by
  intro z z' hlt
  refine lt_of_le_of_ne (monotone_radialStepSortedRoots hm hq hlt.le) fun heq ↦ ?_
  have hex : Nonempty (Fin n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hlt.ne (Subtype.ext (funext fun j ↦ False.elim (hne.false j)))
  obtain ⟨j₀⟩ := hex
  have hn1 : 2 ≤ n + 1 := by have := j₀.isLt; omega
  have hstrict := strictMono_weightedDerivSortedRoots hn1 (radialStepWeights n m q)
    (radialStepWeights_pos hm hq) (strictMono_extendZeroTuple hlt)
  refine hstrict.ne (Subtype.ext (funext fun s ↦ ?_))
  have hval := congrFun (congrArg Subtype.val heq) ⟨s.val, by omega⟩
  simpa [radialStepSortedRoots_apply] using hval

/-- Lemma `\label{monotonicitym}` (`q = 0` case): for `2 ≤ n`, `radialZeroStepSortedRoots hn` is
monotone from `PosOrderedTuple n` to `PosOrderedTuple (n - 1)`. -/
theorem monotone_radialZeroStepSortedRoots {n : ℕ} (hn : 2 ≤ n) :
    Monotone (radialZeroStepSortedRoots hn) := by
  intro z z' hzz' k
  exact monotone_weightedDerivSortedRoots hn (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    hzz' k

/-- Lemma `\label{monotonicitym}` (`q = 0` case, strict monotonicity): for `2 ≤ n`,
`radialZeroStepSortedRoots hn` is strictly monotone from `PosOrderedTuple n` to
`PosOrderedTuple (n - 1)`. -/
theorem strictMono_radialZeroStepSortedRoots {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (radialZeroStepSortedRoots hn) := by
  intro z z' hlt
  refine lt_of_le_of_ne (monotone_radialZeroStepSortedRoots hn hlt.le) fun heq ↦ ?_
  have hlt' : (⟨z.1, z.2.1⟩ : OrderedTuple n) < ⟨z'.1, z'.2.1⟩ := hlt
  have hstrict := strictMono_weightedDerivSortedRoots hn (fun _ : Fin n ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) hlt'
  refine hstrict.ne (Subtype.ext (funext fun k ↦ ?_))
  exact congrFun (congrArg Subtype.val heq) k

end RadialSortedRootsAndMonotonicity

/-! ### Iterated radial polynomials $(Q_k)_{1 \le k \le m}$ -/

section IteratedRadialPolynomials

/-- Iterated radial polynomials $(Q_k)_{k \ge 0}$ associated with $Q(X^m)$: $Q_0 = Q$,
$Q_1 = m Q'$, and $Q_{k+1}(X) = (m - k) Q_k(X) + m X Q_k'(X)$ for $1 \le k \le m - 1$. -/
def iteratedRadialPoly (m : ℕ) (Q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => Q
  | k + 1 =>
    if k = 0 then C (m : ℝ) * Q.derivative
    else radialStepPoly m (m - k) (iteratedRadialPoly m Q k)

/-- Step `0` of `iteratedRadialPoly` is `Q`. -/
@[simp, grind =]
theorem iteratedRadialPoly_zero (m : ℕ) (Q : ℝ[X]) :
    iteratedRadialPoly m Q 0 = Q := (rfl)

/-- Step `1` of `iteratedRadialPoly` is `C (m : ℝ) * Q.derivative`. -/
@[simp, grind =]
theorem iteratedRadialPoly_one (m : ℕ) (Q : ℝ[X]) :
    iteratedRadialPoly m Q 1 = C (m : ℝ) * Q.derivative := (rfl)

/-- Recurrence `Q_{k+1} = radialStepPoly m (m - k) Q_k` for `1 ≤ k`. -/
theorem iteratedRadialPoly_succ_of_pos (m : ℕ) (Q : ℝ[X]) {k : ℕ} (hk : 1 ≤ k) :
    iteratedRadialPoly m Q (k + 1) = radialStepPoly m (m - k) (iteratedRadialPoly m Q k) := by
  simp [iteratedRadialPoly, Nat.ne_of_gt hk]

/-- Iterated derivative formula `(derivative^[k]) (Q.comp (X ^ m)) = X ^ (m - k) * Q_k.comp (X ^ m)`
for `1 ≤ m` and `1 ≤ k ≤ m`. -/
theorem iterated_derivative_comp_X_pow {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (Q : ℝ[X]) :
    (derivative^[k]) (Q.comp (X ^ m)) =
      X ^ (m - k) * (iteratedRadialPoly m Q k).comp (X ^ m) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Function.iterate_one, iteratedRadialPoly_one, mul_comp, C_comp,
        derivative_comp_X_pow_zero Q]
      ring
    · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [Function.iterate_succ_apply', ih hk1' (by omega),
        derivative_X_pow_mul_comp_X_pow_of_pos hm (by omega : 1 ≤ m - k),
        iteratedRadialPoly_succ_of_pos m Q hk1']
      have hexp : m - k - 1 = m - (k + 1) := by omega
      rw [hexp]

/-- Complex polynomial version of `iterated_derivative_comp_X_pow` via
`.map (algebraMap ℝ ℂ)`. -/
theorem iterated_derivative_map_comp_X_pow {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (Q : ℝ[X]) :
    (derivative^[k]) ((Q.map (algebraMap ℝ ℂ)).comp (X ^ m)) =
      X ^ (m - k) * ((iteratedRadialPoly m Q k).map (algebraMap ℝ ℂ)).comp (X ^ m) := by
  rw [← Polynomial.map_X (algebraMap ℝ ℂ), ← Polynomial.map_pow, ← map_comp,
    iterate_derivative_map, iterated_derivative_comp_X_pow hm hk1 hkm Q]
  simp [map_comp, Polynomial.map_mul, Polynomial.map_pow, map_X]

/-- Nondecreasing tuple of `n - 1` positive roots of `iteratedRadialPoly m Q k` for
$1 \le k \le m$, starting from $Q(X) = \prod_{j=1}^n (X - z_j)$. -/
def iteratedRadialSortedRoots {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (z : PosOrderedTuple n) :
    (k : ℕ) → 1 ≤ k → k ≤ m → PosOrderedTuple (n - 1)
  | 0, hk1, _ => False.elim (by omega)
  | 1, _, _ => radialZeroStepSortedRoots hn z
  | k + 2, _, hkm =>
    radialStepSortedRoots hm (by omega : 1 ≤ m - (k + 1))
      (iteratedRadialSortedRoots hn hm z (k + 1) (by omega) (by omega))

/-- Step `1` of `iteratedRadialSortedRoots` is `radialZeroStepSortedRoots hn z`. -/
@[simp, grind =]
theorem iteratedRadialSortedRoots_one {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) (h1m : 1 ≤ m) :
    iteratedRadialSortedRoots hn hm z 1 le_rfl h1m = radialZeroStepSortedRoots hn z := (rfl)

/-- Recurrence step for `iteratedRadialSortedRoots` when `1 ≤ k` and `k + 1 ≤ m`. -/
theorem iteratedRadialSortedRoots_succ {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    iteratedRadialSortedRoots hn hm z (k + 1) (by omega) hkm =
      radialStepSortedRoots hm (by omega : 1 ≤ m - k)
        (iteratedRadialSortedRoots hn hm z k hk1 (by omega)) := by
  rcases k with _ | k
  · omega
  · rfl

/-- Splitting, root count `n - 1`, and sorted root tuple identification for
`iteratedRadialPoly m (∏ j, (X - C (z.1 j))) k` for all `1 ≤ k ≤ m`. -/
theorem splits_and_sortedRootsAsc_iteratedRadialPoly_prod {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) k).Splits ∧
      ∃ hcard : (iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) k).roots.card = n - 1,
        sortedRootsAsc (iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) k) (n - 1) hcard =
          ⟨(iteratedRadialSortedRoots hn hm z k hk1 hkm).1,
            (iteratedRadialSortedRoots hn hm z k hk1 hkm).2.1⟩ := by
  let Q : ℝ[X] := ∏ j : Fin n, (X - C (z.1 j))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [iteratedRadialPoly_one, iteratedRadialSortedRoots_one]
      have hQ_splits : Q.Splits := Splits.prod fun j _ ↦ Splits.X_sub_C _
      have hQ_card : Q.roots.card = n := by
        rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero (z.1 j))]
        simp [roots_X_sub_C]
      refine ⟨(Splits.C _).mul (derivative_splits_of_splits hQ_splits hn hQ_card), ?_⟩
      obtain ⟨hcard', hsorted'⟩ := sortedRootsAsc_derivative_prod hn z
      have hcard'' : (C (m : ℝ) * Q.derivative).roots.card = n - 1 := by
        rw [roots_C_mul _ hm_ne]
        exact hcard'
      refine ⟨hcard'', ?_⟩
      rw [sortedRootsAsc_C_mul hm_ne (n - 1) hcard' hcard'', hsorted']
    · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      obtain ⟨hsplits_k, hcard_k, hsorted_k⟩ := ih hk1' (by omega)
      set Qk := iteratedRadialPoly m Q k
      have hQk_ne : Qk ≠ 0 := by
        rintro h0
        rw [h0, roots_zero] at hcard_k
        simp at hcard_k
        omega
      have hlc_ne : Qk.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQk_ne
      let μk := iteratedRadialSortedRoots hn hm z k hk1' (by omega)
      have hQk_fac : Qk = C Qk.leadingCoeff * ∏ i : Fin (n - 1), (X - C (μk.1 i)) := by
        have hfac := eq_prod_sortedRootsAsc_of_splits hsplits_k (n - 1) hcard_k
        change sortedRootsAsc Qk (n - 1) hcard_k = ⟨μk.1, μk.2.1⟩ at hsorted_k
        rw [hsorted_k] at hfac
        exact hfac
      rw [iteratedRadialPoly_succ_of_pos m Q hk1', iteratedRadialSortedRoots_succ hn hm z hk1' hkm]
      change (radialStepPoly m (m - k) Qk).Splits ∧
        ∃ hcard : (radialStepPoly m (m - k) Qk).roots.card = n - 1,
          sortedRootsAsc (radialStepPoly m (m - k) Qk) (n - 1) hcard =
            ⟨(radialStepSortedRoots hm (by omega : 1 ≤ m - k) μk).1,
              (radialStepSortedRoots hm (by omega : 1 ≤ m - k) μk).2.1⟩
      have hstep_eq : radialStepPoly m (m - k) Qk =
          C Qk.leadingCoeff *
            radialStepPoly m (m - k) (∏ i : Fin (n - 1), (X - C (μk.1 i))) := by
        conv_lhs => rw [hQk_fac, radialStepPoly_C_mul]
      refine ⟨?_, ?_⟩
      · rw [hstep_eq]
        exact (Splits.C _).mul (splits_radialStepPoly_prod (by omega) hm (by omega) μk)
      · have hcard_step := card_roots_radialStepPoly_prod (by omega : 1 ≤ n - 1) hm
          (by omega : 1 ≤ m - k) μk
        have hcard_next : (radialStepPoly m (m - k) Qk).roots.card = n - 1 := by
          rw [hstep_eq, roots_C_mul _ hlc_ne]
          exact hcard_step
        refine ⟨hcard_next, ?_⟩
        rw [← sortedRootsAsc_radialStepPoly_prod (by omega : 1 ≤ n - 1) hm
          (by omega : 1 ≤ m - k) μk]
        apply Subtype.ext
        funext i
        simp [sortedRootsAsc_apply, hstep_eq, roots_C_mul _ hlc_ne]

/-- `iteratedRadialPoly m (∏ j, (X - C (z.1 j))) k` splits completely over `ℝ` for `1 ≤ k ≤ m`. -/
theorem splits_iteratedRadialPoly_prod {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) k).Splits :=
  (splits_and_sortedRootsAsc_iteratedRadialPoly_prod hn hm z hk1 hkm).1

/-- `iteratedRadialPoly m (∏ j, (X - C (z.1 j))) k` has `n - 1` real roots counted with
multiplicity for `1 ≤ k ≤ m`. -/
theorem card_roots_iteratedRadialPoly_prod {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) k).roots.card = n - 1 :=
  (splits_and_sortedRootsAsc_iteratedRadialPoly_prod hn hm z hk1 hkm).2.choose

/-- `sortedRootsAsc` of `iteratedRadialPoly m (∏ j, (X - C (z.1 j))) k` agrees with
`iteratedRadialSortedRoots hn hm z k hk1 hkm` for `1 ≤ k ≤ m`. -/
theorem sortedRootsAsc_iteratedRadialPoly_prod {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    sortedRootsAsc (iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) k) (n - 1)
        (card_roots_iteratedRadialPoly_prod hn hm z hk1 hkm) =
      ⟨(iteratedRadialSortedRoots hn hm z k hk1 hkm).1,
        (iteratedRadialSortedRoots hn hm z k hk1 hkm).2.1⟩ := by
  obtain ⟨_, hcard, hsorted⟩ := splits_and_sortedRootsAsc_iteratedRadialPoly_prod hn hm z hk1 hkm
  exact hsorted

/-- Componentwise monotonicity of `z ↦ iteratedRadialSortedRoots hn hm z k hk1 hkm` on
`PosOrderedTuple n` for all `1 ≤ k ≤ m`. -/
theorem monotone_iteratedRadialSortedRoots {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Monotone (fun z : PosOrderedTuple n ↦ iteratedRadialSortedRoots hn hm z k hk1 hkm) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · intro z z' hzz'
      dsimp only
      rw [iteratedRadialSortedRoots_one, iteratedRadialSortedRoots_one]
      exact monotone_radialZeroStepSortedRoots hn hzz'
    · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      intro z z' hzz'
      dsimp only
      rw [iteratedRadialSortedRoots_succ hn hm z hk1' hkm,
        iteratedRadialSortedRoots_succ hn hm z' hk1' hkm]
      exact monotone_radialStepSortedRoots hm (by omega : 1 ≤ m - k) (ih hk1' (by omega) hzz')

/-- Componentwise strict monotonicity of `z ↦ iteratedRadialSortedRoots hn hm z k hk1 hkm` on
`PosOrderedTuple n` for all `1 ≤ k ≤ m`. -/
theorem strictMono_iteratedRadialSortedRoots {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    StrictMono (fun z : PosOrderedTuple n ↦ iteratedRadialSortedRoots hn hm z k hk1 hkm) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · intro z z' hlt
      dsimp only
      rw [iteratedRadialSortedRoots_one, iteratedRadialSortedRoots_one]
      exact strictMono_radialZeroStepSortedRoots hn hlt
    · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      intro z z' hlt
      dsimp only
      rw [iteratedRadialSortedRoots_succ hn hm z hk1' hkm,
        iteratedRadialSortedRoots_succ hn hm z' hk1' hkm]
      exact strictMono_radialStepSortedRoots hm (by omega : 1 ≤ m - k) (ih hk1' (by omega) hlt)

/-- Leading coefficient of `Q_m = iteratedRadialPoly m (∏ j, (X - C (z.1 j))) m` equals
`(n * m)! / ((n - 1) * m)!`. -/
theorem leadingCoeff_iteratedRadialPoly_m_prod {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) :
    (iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) m).leadingCoeff =
      ((Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) : ℕ) : ℝ) := by
  let Q : ℝ[X] := ∏ j : Fin n, (X - C (z.1 j))
  let Qm : ℝ[X] := iteratedRadialPoly m Q m
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (z.1 j)
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (z.1 j)]
    simp
  have hXm_deg : (X ^ m : ℝ[X]).natDegree = m := natDegree_X_pow m
  have hXm_ne : (X ^ m : ℝ[X]).natDegree ≠ 0 := by omega
  have hcomp_deg : (Q.comp (X ^ m)).natDegree = n * m := by
    rw [natDegree_comp, hQ_deg, hXm_deg]
  have hcomp_monic : (Q.comp (X ^ m)).Monic := by
    rw [Monic, leadingCoeff_comp hXm_ne, hQ_monic.leadingCoeff, (monic_X_pow m).leadingCoeff]
    simp
  have hid := iterated_derivative_comp_X_pow hm hm le_rfl Q
  rw [Nat.sub_self, pow_zero, one_mul] at hid
  have hsub_eq : n * m - m = (n - 1) * m := by
    rw [Nat.sub_one_mul]
  have hm_le_nm : m ≤ n * m := by
    calc m = 1 * m := (one_mul m).symm
      _ ≤ n * m := Nat.mul_le_mul_right m hn
  have hdesc_eq :
      (n * m).descFactorial m = Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) := by
    rw [Nat.descFactorial_eq_div hm_le_nm, hsub_eq]
  have hcoeff_lhs : ((derivative^[m]) (Q.comp (X ^ m))).coeff ((n - 1) * m) =
      ((Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) : ℕ) : ℝ) := by
    rw [coeff_iterate_derivative]
    have hadd : (n - 1) * m + m = n * m := by omega
    rw [hadd, ← hcomp_deg, hcomp_monic.coeff_natDegree, nsmul_eq_mul, mul_one, hcomp_deg,
      hdesc_eq]
  have hdesc_pos : 0 < Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) := by
    rw [← hdesc_eq]
    exact Nat.descFactorial_pos.mpr hm_le_nm
  have hcoeff_ne : ((derivative^[m]) (Q.comp (X ^ m))).coeff ((n - 1) * m) ≠ 0 := by
    rw [hcoeff_lhs]
    exact Nat.cast_ne_zero.mpr hdesc_pos.ne'
  have hdeg_lhs : ((derivative^[m]) (Q.comp (X ^ m))).natDegree = (n - 1) * m := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hcoeff_ne)
    have hle := natDegree_iterate_derivative (Q.comp (X ^ m)) m
    omega
  have hlc_lhs : ((derivative^[m]) (Q.comp (X ^ m))).leadingCoeff =
      ((Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) : ℕ) : ℝ) := by
    rw [leadingCoeff, hdeg_lhs, hcoeff_lhs]
  have hlc_rhs : (Qm.comp (X ^ m)).leadingCoeff = Qm.leadingCoeff := by
    rw [leadingCoeff_comp hXm_ne, (monic_X_pow m).leadingCoeff, one_pow, mul_one]
  calc Qm.leadingCoeff
      = (Qm.comp (X ^ m)).leadingCoeff := hlc_rhs.symm
    _ = ((derivative^[m]) (Q.comp (X ^ m))).leadingCoeff := by rw [← hid]
    _ = ((Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) : ℕ) : ℝ) := hlc_lhs

/-- Factored form of `Q_m = iteratedRadialPoly m (∏ j, (X - C (z.1 j))) m` in terms of
`iteratedRadialSortedRoots`. -/
theorem iteratedRadialPoly_m_eq_prod {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (z : PosOrderedTuple n) :
    iteratedRadialPoly m (∏ j : Fin n, (X - C (z.1 j))) m =
      C ((Nat.factorial (n * m) / Nat.factorial ((n - 1) * m) : ℕ) : ℝ) *
        ∏ i : Fin (n - 1), (X - C ((iteratedRadialSortedRoots hn hm z m hm le_rfl).1 i)) := by
  have hfac := eq_prod_sortedRootsAsc_of_splits
    (splits_iteratedRadialPoly_prod hn hm z hm le_rfl) (n - 1)
    (card_roots_iteratedRadialPoly_prod hn hm z hm le_rfl)
  rw [leadingCoeff_iteratedRadialPoly_m_prod (by omega) hm z,
    sortedRootsAsc_iteratedRadialPoly_prod hn hm z hm le_rfl] at hfac
  exact hfac

end IteratedRadialPolynomials

end Papers.arxiv_2506_06263
