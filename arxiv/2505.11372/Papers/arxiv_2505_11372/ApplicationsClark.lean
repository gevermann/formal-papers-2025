module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas,
   "Increasing delay as a strategy to prove stability", arXiv:2505.11372v2,
   https://arxiv.org/abs/2505.11372, DOI: https://doi.org/10.1080/10236198.2025.2508263.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Dynamics.DifferenceEquation.DelayExpansion
public import PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay
public import Papers.arxiv_2505_11372.ConeInstability
public import Papers.arxiv_2505_11372.Nonlinear

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Clark's Type Delay-Difference Models (`arXiv:2505.11372v2`, Subsection 5.2)

Formalization of Subsection 5.2 ("Clark's type models") of Ziyad AlSharawi and Jose S. Cánovas,
*Increasing delay as a strategy to prove stability* (`arXiv:2505.11372v2`), under standard Lean
axioms.

## Source correspondence

- Eqs. (5.8)–(5.11), local stability (`|β| < 1`), instability (`β > 1`), `k → ∞` limits, and
  unit-circle eigenvalues: Section 1 (`clarkOp`, `clarkLinCoeffs`, `delayExpand_clarkOp_k`,
  `l1Norm_clarkLinCoeffs_expand_*`, `clark_locallyAsymptoticallyStable_of_abs_lt_one`,
  `clark_spectrallyUnstable_of_one_lt`, `tendsto_clark_l1Norm_*`, `clark_charpoly_unit_circle_iff`).
- Proposition 5.5: Section 2 (`clarkGamma1`, `clarkG2`,
  `clarkG2_locallyAsymptoticallyStable`, `clarkG2_globallyAsymptoticallyStableIn_Ioi`,
  `clarkG2_no_twoCycle`).
- Proposition 5.6: Section 3 (`clarkGamma2Paper`, `clarkGamma2True`,
  `clarkG3Param`, `clarkG4Param`, `clarkG3Param_props`, `clarkG4Param_props`,
  `clark_prClark2_paper`, `clark_prClark2_true`, `clarkGamma2Paper_one`).
- Theorem 5.7 & Formalization Notes 3–4: Section 4 (Part (i) vacuity on `[0, ∞)`,
  counterexample on `ℝ`, sharp repaired global stability on `ℝ`, affine example) and Section 5
  (Part (ii) cone-instability counterexample at `k = 2, a = 9/10`, sharp repair on `[0, ∞)`).
- Example 5.8 & Formalization Note 5: Section 6 (`clarkBevertonHolt`, `ex58_paper_identities`,
  `ex58_parameter_violation`, `ex58_corrected_globalAttractor`).
-/

public section

open Filter Topology
open scoped ContDiff Matrix Polynomial

namespace Papers.arxiv_2505_11372

private lemma sum_pow_range_mul (a : ℝ) (n : ℕ) :
    (1 - a) * ∑ j ∈ Finset.range n, a ^ j = 1 - a ^ n := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
private lemma sum_fin_pow_succ_mul (k : ℕ) (a c : ℝ) :
    (1 - a) * ∑ j : Fin k, a ^ (j.1 + 1) * c = (a - a ^ (k + 1)) * c := by
  rw [show (1 - a) * ∑ j : Fin k, a ^ (j.1 + 1) * c =
      a * c * ((1 - a) * ∑ j ∈ Finset.range k, a ^ j) by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ a ^ (j + 1) * c), Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring,
    sum_pow_range_mul, pow_succ']; ring
private lemma a_sub_pow_pos {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < a - a ^ (k + 1) :=
  sub_pos.mpr (by rw [pow_succ']; nlinarith [pow_lt_one₀ ha0.le ha1 (by omega : k ≠ 0)])
private lemma iterate_delayStepMap_tail {α : Type*} {k : ℕ} (F₀ : (Fin (k + 1) → α) → α)
    (u : Fin (k + 1) → α) : ∀ (m : ℕ) (j : Fin (k + 1)), m ≤ j.1 →
      ((Dynamics.delayStepMap F₀)^[m] u) j = u ⟨j.1 - m, by omega⟩
  | 0, _, _ => by simp
  | m + 1, j, hj => by
    obtain ⟨r, rfl⟩ : ∃ r : Fin k, j = r.succ := ⟨⟨j.1 - 1, by omega⟩, by ext; dsimp; omega⟩
    rw [Function.iterate_succ_apply', Dynamics.delayStepMap_succ,
      iterate_delayStepMap_tail F₀ u m r.castSucc (by dsimp at hj ⊢; omega)]
    congr 1; ext; dsimp; omega
private lemma hasDerivAt_clarkFirstCoord {k : ℕ} (a : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s : ℝ ↦ a ^ (k + 1) * s + (1 - a) * f s)
      (a ^ (k + 1) + (1 - a) * deriv f t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a ^ (k + 1) * s) (a ^ (k + 1)) t := by
    simpa using (hasDerivAt_id t).const_mul (a ^ (k + 1))
  exact h1.add (hf.hasDerivAt.const_mul (1 - a))

/-! ### 1. Clark's Delay Equation, Linearization, Expansion, and Local Stability -/
section ClarkLocalStability
/-- Clark's delay-difference operator `F₀(u) = a * u₀ + (1 - a) * f (u_k)` on `Fin (k + 1) → ℝ`. -/
def clarkOp (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (u : Fin (k + 1) → ℝ) : ℝ :=
  a * u 0 + (1 - a) * f (u (Fin.last k))
/-- Definitional formula for `clarkOp`. -/
theorem clarkOp_def (k : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    clarkOp k a f = fun u ↦ a * u 0 + (1 - a) * f (u (Fin.last k)) := by rfl
/-- Evaluation lemma for `clarkOp`. -/
@[simp, grind =] theorem clarkOp_apply (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (u : Fin (k + 1) → ℝ) :
    clarkOp k a f u = a * u 0 + (1 - a) * f (u (Fin.last k)) := by rfl
/-- Lag-ordered solutions of `clarkOp k a f` satisfy `x_{n+k+1} = a x_{n+k} + (1 - a) f(x_n)`. -/
theorem isLagDelaySolution_clarkOp_iff (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) :
    Dynamics.IsLagDelaySolution (clarkOp k a f) x ↔
      ∀ n : ℕ, x (n + k + 1) = a * x (n + k) + (1 - a) * f (x n) := by
  rw [Dynamics.isLagDelaySolution_iff]
  exact forall_congr' fun n ↦ by simp [clarkOp_apply, Nat.add_assoc]
/-- For `a ≠ 1`, scalar equilibria of `clarkOp k a f` coincide with fixed points of `f`. -/
theorem isScalarFixedPt_clarkOp_iff {k : ℕ} {a : ℝ} (ha : a ≠ 1) (f : ℝ → ℝ) (x : ℝ) :
    Dynamics.IsScalarFixedPt (clarkOp k a f) x ↔ f x = x := by
  rw [Dynamics.isScalarFixedPt_iff, clarkOp_apply]
  exact ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp
    (by linarith : (1 - a) * (f x - x) = 0)).resolve_left (sub_ne_zero.mpr ha.symm)),
    fun h ↦ by rw [h]; ring⟩
/-- First row of the Jacobian companion matrix of `clarkOp k a f` at a fixed point (`k ≥ 1`). -/
def clarkLinCoeffs (k : ℕ) (a β : ℝ) : Fin (k + 1) → ℝ :=
  fun j ↦ if j.1 = 0 then a else if j.1 = k then (1 - a) * β else 0
/-- Definitional formula for `clarkLinCoeffs`. -/
theorem clarkLinCoeffs_def (k : ℕ) (a β : ℝ) :
    clarkLinCoeffs k a β = fun j ↦ if j.1 = 0 then a else if j.1 = k then (1 - a) * β else 0 := by
  rfl
/-- Evaluation lemma for `clarkLinCoeffs`. -/
@[simp, grind =] theorem clarkLinCoeffs_apply (k : ℕ) (a β : ℝ) (j : Fin (k + 1)) :
    clarkLinCoeffs k a β j = if j.1 = 0 then a else if j.1 = k then (1 - a) * β else 0 := by rfl
/-- Differentiability of `clarkOp k a f` at `u` when `f` is differentiable at `u (Fin.last k)`. -/
theorem differentiableAt_clarkOp {k : ℕ} {a : ℝ} {f : ℝ → ℝ} {u : Fin (k + 1) → ℝ}
    (hf : DifferentiableAt ℝ f (u (Fin.last k))) : DifferentiableAt ℝ (clarkOp k a f) u := by
  rw [clarkOp_def]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (k + 1))).differentiableAt
    |>.const_mul a).add ((hf.comp u (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
      (Fin.last k)).differentiableAt).const_mul (1 - a))
/-- Gradient of `clarkOp k a f` at `(xbar, ..., xbar)` is `clarkLinCoeffs k a (deriv f xbar)`. -/
theorem delayGrad_clarkOp {k : ℕ} (hk : 1 ≤ k) {a : ℝ} {f : ℝ → ℝ} {xbar : ℝ}
    (hf : DifferentiableAt ℝ f xbar) :
    Dynamics.delayGrad (clarkOp k a f) (fun _ ↦ xbar) = clarkLinCoeffs k a (deriv f xbar) := by
  ext j; rw [delayGrad_const_apply_eq_deriv (differentiableAt_clarkOp hf), clarkLinCoeffs_apply]
  have h0k : (0 : Fin (k + 1)) ≠ Fin.last k :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  by_cases hj0 : j.1 = 0
  · have hj : j = 0 := Fin.ext hj0; simp only [hj0, ↓reduceIte]
    rw [show (fun t ↦ clarkOp k a f (Function.update (fun _ ↦ xbar) j t)) =
      fun t ↦ a * t + (1 - a) * f xbar from funext fun t ↦ by
        rw [clarkOp_apply, hj, Function.update_self, Function.update_of_ne h0k.symm]]
    exact (((hasDerivAt_id xbar).const_mul a).add_const _).deriv.trans (by ring)
  · by_cases hjk : j.1 = k
    · have hj : j = Fin.last k := Fin.ext hjk; simp only [hjk, show k ≠ 0 by omega, ↓reduceIte]
      rw [show (fun t ↦ clarkOp k a f (Function.update (fun _ ↦ xbar) j t)) =
        fun t ↦ a * xbar + (1 - a) * f t from funext fun t ↦ by
          rw [clarkOp_apply, hj, Function.update_self, Function.update_of_ne h0k]]
      exact ((hf.hasDerivAt.const_mul (1 - a)).const_add _).deriv
    · simp only [hj0, hjk, ↓reduceIte]
      rw [show (fun t ↦ clarkOp k a f (Function.update (fun _ ↦ xbar) j t)) =
        fun _ ↦ a * xbar + (1 - a) * f xbar from funext fun t ↦ by
          rw [clarkOp_apply, Function.update_of_ne fun h ↦ hj0 (congrArg Fin.val h).symm,
            Function.update_of_ne fun h ↦ hjk (congrArg Fin.val h).symm], deriv_const]
/-- Characteristic polynomial of the Clark linearization companion matrix. -/
theorem charpoly_delayCompanion_clarkLinCoeffs {k : ℕ} (hk : 1 ≤ k) (a β : ℝ) :
    (Dynamics.delayCompanion (clarkLinCoeffs k a β)).charpoly =
      Polynomial.X ^ (k + 1) - Polynomial.C a * Polynomial.X ^ k -
        Polynomial.C ((1 - a) * β) := by
  rw [Dynamics.charpoly_delayCompanion, Dynamics.delayCharPoly_def, Dynamics.delayExpandCoeffs_zero,
    Fin.sum_univ_succ, Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
  · have hv : (⟨k - 1, by omega⟩ : Fin k).succ.1 = k := by simp; omega
    simp only [clarkLinCoeffs_apply, hv, Fin.val_zero, show k ≠ 0 by omega, ↓reduceIte,
      Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, sub_add_eq_sub_sub]
  · intro b _ hb
    simp [clarkLinCoeffs_apply, show b.1 + 1 ≠ k from fun h ↦ hb (Fin.ext (by dsimp at h ⊢; omega))]
  · simp
/-- Exact `m`-step nonlinear expansion of `clarkOp k a f` for `0 ≤ m ≤ k`. -/
theorem delayExpand_clarkOp_of_le {k m : ℕ} (hm : m ≤ k) (a : ℝ) (f : ℝ → ℝ)
    (u : Fin (k + 1) → ℝ) :
    Dynamics.delayExpand (clarkOp k a f) m u =
      a ^ (m + 1) * u 0 + (1 - a) * ∑ j : Fin (m + 1),
        a ^ j.1 * f (u ⟨k - m + j.1, by omega⟩) := by
  induction m with
  | zero => rw [Dynamics.delayExpand_zero, clarkOp_apply, Fin.sum_univ_one]; simp [Fin.last]
  | succ m ih =>
    have hstep : Dynamics.delayExpand (clarkOp k a f) (m + 1) u =
        a * Dynamics.delayExpand (clarkOp k a f) m u + (1 - a) * f (u ⟨k - (m + 1), by omega⟩) := by
      rw [Dynamics.delayExpand_eq_comp_iterate, clarkOp_apply,
        iterate_delayStepMap_tail (clarkOp k a f) u (m + 1) (Fin.last k) hm,
        Function.iterate_succ_apply', Dynamics.delayStepMap_zero,
        Dynamics.delayExpand_eq_comp_iterate]; simp only [Fin.val_last]
    rw [hstep, ih (Nat.le_of_succ_le hm)]; conv_rhs => rw [Fin.sum_univ_succ]
    rw [show ∑ j : Fin (m + 1), a ^ j.succ.1 * f (u ⟨k - (m + 1) + j.succ.1, by omega⟩) =
        a * ∑ j : Fin (m + 1), a ^ j.1 * f (u ⟨k - m + j.1, by omega⟩) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (⟨k - (m + 1) + j.succ.1, by omega⟩ : Fin (k + 1)) = ⟨k - m + j.1, by omega⟩ from
          Fin.ext (by simp; omega), Fin.val_succ, pow_succ']; ring,
      show (⟨k - (m + 1) + (0 : Fin (m + 2)).1, by omega⟩ : Fin (k + 1)) =
        ⟨k - (m + 1), by omega⟩ from Fin.ext (by simp), Fin.val_zero, pow_zero, one_mul]; ring
/-- Full `k`-step nonlinear expansion of Clark's equation. -/
theorem delayExpand_clarkOp_k (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (u : Fin (k + 1) → ℝ) :
    Dynamics.delayExpand (clarkOp k a f) k u =
      a ^ (k + 1) * u 0 + (1 - a) * f (u 0) +
        (1 - a) * ∑ j : Fin k, a ^ (j.1 + 1) * f (u j.succ) := by
  rw [delayExpand_clarkOp_of_le le_rfl,
    show ∑ j : Fin (k + 1), a ^ j.1 * f (u ⟨k - k + j.1, by omega⟩) =
      ∑ j : Fin (k + 1), a ^ j.1 * f (u j) from Finset.sum_congr rfl fun j _ ↦ by
        rw [show (⟨k - k + j.1, by omega⟩ : Fin (k + 1)) = j from Fin.ext (by simp)],
    Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, mul_add]
  simp only [Fin.val_succ]; ring
private lemma continuousOn_delayExpand_clarkOp {k : ℕ} (a : ℝ) {f : ℝ → ℝ} {V : Set ℝ}
    (hf : ContinuousOn f V) :
    ContinuousOn (Dynamics.delayExpand (clarkOp k a f) k)
      (Set.univ.pi fun _ : Fin (k + 1) ↦ V) := by
  rw [show Dynamics.delayExpand (clarkOp k a f) k = fun u ↦ a ^ (k + 1) * u 0 + (1 - a) * f (u 0) +
    (1 - a) * ∑ j : Fin k, a ^ (j.1 + 1) * f (u j.succ) from funext (delayExpand_clarkOp_k k a f)]
  have hp (i : Fin (k + 1)) : ContinuousOn (fun u : Fin (k + 1) → ℝ ↦ f (u i))
      (Set.univ.pi fun _ : Fin (k + 1) ↦ V) :=
    hf.comp (continuous_apply i).continuousOn fun u hu ↦ hu i trivial
  have hsum : ∀ s : Finset (Fin k), ContinuousOn (fun u ↦ ∑ j ∈ s, a ^ (j.1 + 1) * f (u j.succ))
      (Set.univ.pi fun _ : Fin (k + 1) ↦ V) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuousOn_const
    | insert j s hj ih =>
      exact fun u hu ↦ by
        simp only [Finset.sum_insert hj]
        exact (continuousOn_const.mul (hp j.succ) u hu).add (ih u hu)
  exact ((continuousOn_const.mul (continuous_apply 0).continuousOn).add
    (continuousOn_const.mul (hp 0))).add (continuousOn_const.mul (hsum Finset.univ))
/-- Closed form of the expanded Clark linear coefficient vector `V_m` for `m < k`. -/
theorem delayExpandCoeffs_clarkLinCoeffs_of_lt {k m : ℕ} (hm : m < k) (a β : ℝ)
    (j : Fin (k + 1)) :
    Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) m j =
      if j.1 = 0 then a ^ (m + 1)
      else if k - m ≤ j.1 then a ^ (j.1 - (k - m)) * ((1 - a) * β) else 0 := by
  induction m generalizing j with
  | zero =>
    rw [Dynamics.delayExpandCoeffs_zero, clarkLinCoeffs_apply]
    by_cases h0 : j.1 = 0; · simp [h0]
    · by_cases hk : j.1 = k; · simp [hk, show k ≠ 0 by omega]
      · have := j.isLt; simp [h0, hk, show ¬ k ≤ j.1 by omega]
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_lt hm
    by_cases hjk : j.1 = k
    · have hj : j = Fin.last k := Fin.ext hjk
      rw [hj, Dynamics.delayExpandCoeffs_succ_last, ih hm' 0, clarkLinCoeffs_apply]
      simp [show k ≠ 0 by omega, show k - (k - (m + 1)) = m + 1 by omega]; ring
    · obtain ⟨p, rfl⟩ : ∃ p : Fin k, j = p.castSucc := ⟨⟨j.1, by omega⟩, by ext; rfl⟩
      rw [Dynamics.delayExpandCoeffs_succ_castSucc, ih hm' 0, ih hm' p.succ, clarkLinCoeffs_apply]
      by_cases hp0 : p.1 = 0; · simp [hp0, show ¬ k - m ≤ 1 by omega]; ring
      · simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, hp0, show p.1 ≠ k by omega,
          ↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        split_ifs <;> first | (congr 2; omega) | omega | rfl
/-- Closed form of the expanded coefficient vector `V_k` for Clark's model (`k ≥ 1`). -/
theorem delayExpandCoeffs_clarkLinCoeffs_k {k : ℕ} (hk : 1 ≤ k) (a β : ℝ) (j : Fin (k + 1)) :
    Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) k j =
      if j.1 = 0 then a ^ (k + 1) + (1 - a) * β else a ^ j.1 * ((1 - a) * β) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hlt : k - 1 < k := by omega
  rw [show Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) k =
    Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) ((k - 1) + 1) by congr 1]
  by_cases hjk : j.1 = k
  · have hj : j = Fin.last k := Fin.ext hjk
    rw [hj, Dynamics.delayExpandCoeffs_succ_last, delayExpandCoeffs_clarkLinCoeffs_of_lt hlt a β 0,
      clarkLinCoeffs_apply]; simp [show k ≠ 0 by omega, ← hk_eq]; ring
  · obtain ⟨p, rfl⟩ : ∃ p : Fin k, j = p.castSucc := ⟨⟨j.1, by omega⟩, by ext; rfl⟩
    rw [Dynamics.delayExpandCoeffs_succ_castSucc, delayExpandCoeffs_clarkLinCoeffs_of_lt hlt a β 0,
      delayExpandCoeffs_clarkLinCoeffs_of_lt hlt a β p.succ, clarkLinCoeffs_apply]
    by_cases hp0 : p.1 = 0; · simp [hp0, show k - (k - 1) = 1 by omega, ← hk_eq]; ring
    · simp [hp0, show p.1 ≠ k by omega, show k - (k - 1) = 1 by omega]
/-- Closed form of the expanded coefficient vector `V_{k+1}` for Clark's model (`k ≥ 1`). -/
theorem delayExpandCoeffs_clarkLinCoeffs_k_add_one {k : ℕ} (hk : 1 ≤ k) (a β : ℝ)
    (j : Fin (k + 1)) :
    Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) (k + 1) j =
      if j.1 = 0 then a ^ (k + 2) + 2 * a * ((1 - a) * β)
      else if j.1 = k then (a ^ (k + 1) + (1 - a) * β) * ((1 - a) * β)
      else a ^ (j.1 + 1) * ((1 - a) * β) := by
  by_cases hjk : j.1 = k
  · have hj : j = Fin.last k := Fin.ext hjk
    rw [hj, Dynamics.delayExpandCoeffs_succ_last, delayExpandCoeffs_clarkLinCoeffs_k hk a β 0,
      clarkLinCoeffs_apply]; simp [show k ≠ 0 by omega]; ring
  · obtain ⟨p, rfl⟩ : ∃ p : Fin k, j = p.castSucc := ⟨⟨j.1, by omega⟩, by ext; rfl⟩
    rw [Dynamics.delayExpandCoeffs_succ_castSucc, delayExpandCoeffs_clarkLinCoeffs_k hk a β 0,
      delayExpandCoeffs_clarkLinCoeffs_k hk a β p.succ, clarkLinCoeffs_apply]
    by_cases hp0 : p.1 = 0; · simp [hp0]; ring
    · simp [hp0, show p.1 ≠ k by omega]
/-- Exact `ℓ¹` norm of `V_m` for `m < k`: `a^{m+1} + (1 - a^{m+1}) |β|`. -/
theorem l1Norm_clarkLinCoeffs_expand_lt {k m : ℕ} (hm : m < k) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (β : ℝ) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) m) =
      a ^ (m + 1) + (1 - a ^ (m + 1)) * |β| := by
  rw [Dynamics.l1Norm_def, Fin.sum_univ_succ, delayExpandCoeffs_clarkLinCoeffs_of_lt hm a β 0]
  simp only [Fin.val_zero, ↓reduceIte, abs_of_nonneg (pow_nonneg ha0 _)]; congr 1
  rw [show ∑ j : Fin k, |Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) m j.succ| =
      ∑ j ∈ Finset.range ((k - m - 1) + (m + 1)),
        |if k - m ≤ j + 1 then a ^ (j + 1 - (k - m)) * ((1 - a) * β) else 0| by
    rw [show (k - m - 1) + (m + 1) = k by omega, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [delayExpandCoeffs_clarkLinCoeffs_of_lt hm a β j.succ]; simp,
    Finset.sum_range_add, Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_range] at hx; simp [show ¬ k - m ≤ x + 1 by omega],
    zero_add, ← sum_pow_range_mul a (m + 1), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [show k - m ≤ k - m - 1 + r + 1 by omega, ↓reduceIte,
      show k - m - 1 + r + 1 - (k - m) = r by omega, abs_mul, abs_of_nonneg (pow_nonneg ha0 _),
      abs_of_nonneg (sub_nonneg.mpr ha1)]; ring
/-- Exact `ℓ¹` norm of `V₀` for Clark's model (`k ≥ 1`). -/
theorem l1Norm_clarkLinCoeffs {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (β : ℝ) :
    Dynamics.l1Norm (clarkLinCoeffs k a β) = a + (1 - a) * |β| := by
  simpa [Dynamics.delayExpandCoeffs_zero] using l1Norm_clarkLinCoeffs_expand_lt hk ha0 ha1 β
/-- Exact `ℓ¹` norm of `V_k` for Clark's model (`k ≥ 1`). -/
theorem l1Norm_clarkLinCoeffs_expand_k {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (β : ℝ) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) k) =
      |a ^ (k + 1) + (1 - a) * β| + a * |β| * (1 - a ^ k) := by
  rw [Dynamics.l1Norm_def, Fin.sum_univ_succ, delayExpandCoeffs_clarkLinCoeffs_k hk a β 0]
  simp only [Fin.val_zero, ↓reduceIte]; congr 1
  rw [show ∑ j : Fin k, |Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) k j.succ| =
      (1 - a) * ∑ j : Fin k, a ^ (j.1 + 1) * |β| by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [delayExpandCoeffs_clarkLinCoeffs_k hk a β j.succ]
      simp [abs_mul, abs_of_nonneg (pow_nonneg ha0 _), abs_of_nonneg (sub_nonneg.mpr ha1)]; ring,
    sum_fin_pow_succ_mul, pow_succ']; ring
/-- Exact `ℓ¹` norm of `V_{k+1}` for Clark's model (`k ≥ 1`). -/
theorem l1Norm_clarkLinCoeffs_expand_k_add_one {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (β : ℝ) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) (k + 1)) =
      |a ^ (k + 2) + 2 * a * (1 - a) * β| + a ^ 2 * |β| * (1 - a ^ (k - 1)) +
        (1 - a) * |β| * |a ^ (k + 1) + (1 - a) * β| := by
  rw [Dynamics.l1Norm_def, Fin.sum_univ_succ, delayExpandCoeffs_clarkLinCoeffs_k_add_one hk a β 0]
  simp only [Fin.val_zero, ↓reduceIte, mul_assoc]
  rw [show ∑ j : Fin k, |Dynamics.delayExpandCoeffs (clarkLinCoeffs k a β) (k + 1) j.succ| =
      ∑ j ∈ Finset.range ((k - 1) + 1),
        |if j + 1 = k then (a ^ (k + 1) + (1 - a) * β) * ((1 - a) * β)
          else a ^ (j + 2) * ((1 - a) * β)| by
    rw [show (k - 1) + 1 = k by omega, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [delayExpandCoeffs_clarkLinCoeffs_k_add_one hk a β j.succ]; simp,
    Finset.sum_range_succ, show k - 1 + 1 = k by omega, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    show ∑ j ∈ Finset.range (k - 1),
        |if j + 1 = k then (a ^ (k + 1) + (1 - a) * β) * ((1 - a) * β)
          else a ^ (j + 2) * ((1 - a) * β)| = a ^ 2 * |β| * (1 - a ^ (k - 1)) by
      rw [← sum_pow_range_mul a (k - 1), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp only [show j + 1 ≠ k by omega, ↓reduceIte, abs_mul, abs_of_nonneg (pow_nonneg ha0 _),
          abs_of_nonneg (sub_nonneg.mpr ha1), pow_add]; ring,
    abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1)]; ring
/-- At `β = 1`, `‖V₀‖₁ = ‖V_k‖₁ = ‖V_{k+1}‖₁ = 1` and `1` is a characteristic root. -/
theorem clark_beta_one_boundary {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Dynamics.l1Norm (clarkLinCoeffs k a 1) = 1 ∧
      Dynamics.l1Norm (Dynamics.delayExpandCoeffs (clarkLinCoeffs k a 1) k) = 1 ∧
      Dynamics.l1Norm (Dynamics.delayExpandCoeffs (clarkLinCoeffs k a 1) (k + 1)) = 1 ∧
      (Dynamics.delayCompanion (clarkLinCoeffs k a 1)).charpoly.eval 1 = 0 := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hpow : a ^ 2 * a ^ (k - 1) = a ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  exact ⟨by rw [l1Norm_clarkLinCoeffs hk ha0 ha1 1]; simp,
    by rw [l1Norm_clarkLinCoeffs_expand_k hk ha0 ha1 1, abs_one, mul_one,
      abs_of_nonneg (by positivity)]; ring,
    by rw [l1Norm_clarkLinCoeffs_expand_k_add_one hk ha0 ha1 1, abs_one, mul_one, mul_one, mul_one,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linear_combination -hpow,
    by rw [charpoly_delayCompanion_clarkLinCoeffs hk a 1]; simp⟩
/-- Local asymptotic stability of Clark's equation whenever `|f'(xbar)| < 1`. -/
theorem clark_locallyAsymptoticallyStable_of_abs_lt_one {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {f : ℝ → ℝ} {xbar : ℝ}
    (hfix : f xbar = xbar) (hf : DifferentiableAt ℝ f xbar) (hβ : |deriv f xbar| < 1) :
    IsSpectrallyLocallyAsymptoticallyStable (clarkOp k a f) xbar ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStepMap (clarkOp k a f)) (fun _ ↦ xbar) := by
  have hsfix := (isScalarFixedPt_clarkOp_iff (k := k) ha1.ne f xbar).mpr hfix
  have hdiff := differentiableAt_clarkOp (k := k) (a := a) (u := fun _ ↦ xbar) hf
  have hl1 : Dynamics.l1Norm (Dynamics.delayGrad (Dynamics.delayExpand (clarkOp k a f) 0)
      (fun _ ↦ xbar)) < 1 := by
    rw [Dynamics.delayExpand_zero, delayGrad_clarkOp hk hf, l1Norm_clarkLinCoeffs hk ha0.le ha1.le]
    nlinarith
  exact ⟨(isSpectrallyLocallyAsymptoticallyStable_iff_exists_l1Norm_lt_one hsfix hdiff).mpr
    ⟨0, hl1⟩, isDiscreteLocallyAsymptoticallyStable_of_exists_l1Norm_lt_one hsfix hdiff ⟨0, hl1⟩⟩
/-- For `β > 1`, `x^{k+1} - a x^k - (1 - a) β = 0` has a real root strictly greater than `1`. -/
theorem clark_exists_real_root_gt_one {k : ℕ} {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 1 < β) : ∃ r : ℝ, 1 < r ∧ r ^ (k + 1) - a * r ^ k - (1 - a) * β = 0 := by
  let p : ℝ → ℝ := fun r ↦ r ^ (k + 1) - a * r ^ k - (1 - a) * β
  let R : ℝ := 1 + (1 - a) * β; have hR : 1 < R := by dsimp [R]; nlinarith
  have hp1 : p 1 < 0 := by simp only [p, one_pow, mul_one]; nlinarith
  have hpR : 0 < p R := by
    have := one_le_pow₀ hR.le (n := k); dsimp [p]; rw [pow_succ]; nlinarith
  have hp_cont : Continuous p := ((continuous_id.pow (k + 1)).sub
    (continuous_const.mul (continuous_id.pow k))).sub continuous_const
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hR.le hp_cont.continuousOn
    (⟨hp1.le, hpR.le⟩ : (0 : ℝ) ∈ Set.Icc (p 1) (p R))
  exact ⟨r, lt_of_le_of_ne hr.1 fun h ↦ by rw [← h] at hr0; linarith, hr0⟩
/-- For `f'(xbar) > 1`, `xbar` is spectrally unstable and not locally asymptotically stable. -/
theorem clark_spectrallyUnstable_of_one_lt {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {f : ℝ → ℝ} {xbar : ℝ} (hfix : f xbar = xbar)
    (hf : DifferentiableAt ℝ f xbar) (hβ : 1 < deriv f xbar) :
    IsSpectrallyUnstable (clarkOp k a f) xbar ∧
      ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStepMap (clarkOp k a f)) (fun _ ↦ xbar) := by
  obtain ⟨r, hr, hr0⟩ := clark_exists_real_root_gt_one (k := k) ha0 ha1 hβ
  have hunst : IsSpectrallyUnstable (clarkOp k a f) xbar := by
    rw [isSpectrallyUnstable_iff]
    exact ⟨(isScalarFixedPt_clarkOp_iff (k := k) ha1.ne f xbar).mpr hfix, (r : ℂ), by
        rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, delayGrad_clarkOp hk hf,
          charpoly_delayCompanion_clarkLinCoeffs hk a (deriv f xbar)]
        simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          Complex.coe_algebraMap]; exact_mod_cast hr0,
      by simpa [Real.norm_of_nonneg (zero_lt_one.trans hr).le]⟩
  exact ⟨hunst, not_isDiscreteLocallyAsymptoticallyStable_of_isSpectrallyUnstable
    (differentiableAt_clarkOp hf) hunst⟩
/-- Large-delay limit: `‖V_k‖₁ → |β|` as `k → ∞` for `0 < a < 1`. -/
theorem tendsto_clark_l1Norm_k {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (β : ℝ) :
    Tendsto (fun k : ℕ ↦ |a ^ (k + 1) + (1 - a) * β| + a * |β| * (1 - a ^ k))
      atTop (𝓝 |β|) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
  convert (((tendsto_add_atTop_iff_nat 1).mpr hpow).add tendsto_const_nhds).abs.add
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)) using 2
  rw [zero_add, sub_zero, mul_one, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1.le)]; ring
/-- Large-delay limit of `‖V_{k+1}‖₁`, strictly less than `1` whenever `|β| < 1`. -/
theorem tendsto_clark_l1Norm_k_add_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (β : ℝ) :
    Tendsto (fun k : ℕ ↦ |a ^ (k + 2) + 2 * a * (1 - a) * β| +
        a ^ 2 * |β| * (1 - a ^ (k - 1)) + (1 - a) * |β| * |a ^ (k + 1) + (1 - a) * β|)
      atTop (𝓝 (|β| * ((1 - a) ^ 2 * |β| + a * (2 - a)))) ∧
      (|β| < 1 → |β| * ((1 - a) ^ 2 * |β| + a * (2 - a)) < 1) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
  have hpow1 : Tendsto (fun k : ℕ ↦ a ^ (k - 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa using hpow)
  refine ⟨?_, fun hβ ↦ by
    have : (1 - a) ^ 2 * |β| + a * (2 - a) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr ha1)]
    nlinarith [abs_nonneg β]⟩
  convert ((((tendsto_add_atTop_iff_nat 2).mpr hpow).add tendsto_const_nhds).abs.add
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow1))).add
    (tendsto_const_nhds.mul
      (((tendsto_add_atTop_iff_nat 1).mpr hpow).add tendsto_const_nhds).abs) using 2
  simp only [zero_add, sub_zero, mul_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    abs_of_nonneg ha0.le, abs_of_nonneg (sub_nonneg.mpr ha1.le)]; ring
/-- Unit-circle eigenvalue parameterization for Clark's characteristic polynomial. -/
theorem clark_charpoly_unit_circle_iff {k : ℕ} {a β t : ℝ}
    (hs1 : Real.sin (k * t) ≠ 0) (hs2 : Real.sin ((k + 1) * t) - Real.sin (k * t) ≠ 0) :
    Polynomial.aeval (Complex.exp (t * Complex.I))
        (Polynomial.X ^ (k + 1) - Polynomial.C a * Polynomial.X ^ k -
          Polynomial.C ((1 - a) * β)) = 0 ↔
      a = Real.sin ((k + 1) * t) / Real.sin (k * t) ∧
        β = Real.sin t / (Real.sin ((k + 1) * t) - Real.sin (k * t)) := by
  rw [show Polynomial.aeval (Complex.exp (t * Complex.I))
        (Polynomial.X ^ (k + 1) - Polynomial.C a * Polynomial.X ^ k - Polynomial.C ((1 - a) * β)) =
      Complex.exp (((k + 1 : ℕ) * t : ℝ) * Complex.I) -
        (a : ℂ) * Complex.exp ((k * t : ℝ) * Complex.I) - (((1 - a) * β : ℝ) : ℂ) by
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, ← Complex.exp_nat_mul]; push_cast; ring_nf, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
    sub_zero, add_zero, Complex.zero_re, Complex.zero_im, Nat.cast_add, Nat.cast_one]
  have htrig : Real.cos ((k + 1) * t) * Real.sin (k * t) -
      Real.sin ((k + 1) * t) * Real.cos (k * t) = -Real.sin t := by
    have h := Real.sin_sub ((k + 1) * t) (k * t); rw [show (k + 1) * t - k * t = t by ring] at h
    linarith
  refine ⟨fun ⟨hre, him⟩ ↦ ?_, fun ⟨ha, hβ⟩ ↦ ⟨by
      rw [ha, hβ]; field_simp [hs1, hs2]
      linear_combination (Real.sin ((k + 1) * t) - Real.sin (k * t)) * htrig,
    by rw [ha]; field_simp [hs1]; ring⟩⟩
  have ha : a = Real.sin ((k + 1) * t) / Real.sin (k * t) := by field_simp [hs1]; linarith
  refine ⟨ha, ?_⟩; rw [ha] at hre
  have hmul := congrArg (· * Real.sin (k * t)) hre
  field_simp [hs1] at hmul; field_simp [hs2]; linarith
end ClarkLocalStability

/-! ### 2. Auxiliary Map `g₂` and Global/Local One-Dimensional Properties -/
section ClarkPropG2
/-- Threshold parameter `γ₁ = -(1 + a^{k+1}) / (1 - a^{k+1})`. -/
noncomputable def clarkGamma1 (k : ℕ) (a : ℝ) : ℝ := -(1 + a ^ (k + 1)) / (1 - a ^ (k + 1))
/-- Definitional formula for `clarkGamma1`. -/
theorem clarkGamma1_def (k : ℕ) (a : ℝ) :
    clarkGamma1 k a = -(1 + a ^ (k + 1)) / (1 - a ^ (k + 1)) := by rfl
/-- Auxiliary one-dimensional map `g₂(x) = -((γ₁ + 1)/(1 - γ₁)) x + (2/(1 - γ₁)) f(x)`. -/
noncomputable def clarkG2 (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((clarkGamma1 k a + 1) / (1 - clarkGamma1 k a)) * x + (2 / (1 - clarkGamma1 k a)) * f x
/-- Definitional formula for `clarkG2`. -/
theorem clarkG2_def (k : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    clarkG2 k a f = fun x ↦ -((clarkGamma1 k a + 1) / (1 - clarkGamma1 k a)) * x +
      (2 / (1 - clarkGamma1 k a)) * f x := by rfl
/-- Evaluation lemma for `clarkG2`. -/
@[simp, grind =] theorem clarkG2_apply (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    clarkG2 k a f x = -((clarkGamma1 k a + 1) / (1 - clarkGamma1 k a)) * x +
      (2 / (1 - clarkGamma1 k a)) * f x := by rfl
/-- For `0 < a < 1`, `γ₁ < -1`. -/
theorem clarkGamma1_lt_neg_one {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    clarkGamma1 k a < -1 := by
  rw [clarkGamma1_def, div_lt_iff₀ (sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega)))]
  linarith [pow_pos ha0 (k + 1)]
/-- Simplified convex-combination formula `g₂(x) = a^{k+1} x + (1 - a^{k+1}) f(x)`. -/
theorem clarkG2_eq {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (f : ℝ → ℝ) (x : ℝ) :
    clarkG2 k a f x = a ^ (k + 1) * x + (1 - a ^ (k + 1)) * f x := by
  have h1 : 1 - a ^ (k + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))).ne'
  have h2 : 1 - clarkGamma1 k a ≠ 0 := by linarith [clarkGamma1_lt_neg_one (k := k) ha0 ha1]
  rw [clarkG2_apply, clarkGamma1_def]; field_simp [h1, h2]; ring
/-- Diagonal evaluation of the `k`-step expansion equals `g₂`: `F_k(x, ..., x) = g₂(x)`. -/
theorem delayExpand_clarkOp_diag {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (f : ℝ → ℝ)
    (x : ℝ) : Dynamics.delayExpand (clarkOp k a f) k (fun _ ↦ x) = clarkG2 k a f x := by
  rw [delayExpand_clarkOp_k, clarkG2_eq ha0 ha1, sum_fin_pow_succ_mul]; ring
/-- Derivative formula for `clarkG2`. -/
theorem hasDerivAt_clarkG2 {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (clarkG2 k a f) (a ^ (k + 1) + (1 - a ^ (k + 1)) * deriv f x) x := by
  rw [show clarkG2 k a f = fun t ↦ a ^ (k + 1) * t + (1 - a ^ (k + 1)) * f t from
    funext (clarkG2_eq ha0 ha1 f)]
  have h1 : HasDerivAt (fun t : ℝ ↦ a ^ (k + 1) * t) (a ^ (k + 1)) x := by
    simpa using (hasDerivAt_id x).const_mul (a ^ (k + 1))
  exact h1.add (hf.hasDerivAt.const_mul (1 - a ^ (k + 1)))
private lemma isDiscreteLAS_real_of_abs_deriv_lt_one {g : ℝ → ℝ} {xbar : ℝ}
    (hfix : g xbar = xbar) (hd : DifferentiableAt ℝ g xbar) (hlt : |deriv g xbar| < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g xbar := by
  let r := (|deriv g xbar| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg (deriv g xbar)]
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨δ, hδ, hbd⟩ := Metric.eventually_nhds_iff.mp
    (hd.hasDerivAt.isLittleO.bound (show 0 < r - |deriv g xbar| by dsimp [r]; linarith))
  have hiter (x : ℝ) (hx : |x - xbar| < δ) (n : ℕ) : |g^[n] x - xbar| ≤ r ^ n * |x - xbar| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h0 := hbd (y := g^[n] x) (by
        simpa [Real.dist_eq] using show |g^[n] x - xbar| < δ by
          nlinarith [pow_le_one₀ hr0.le hr1.le (n := n), abs_nonneg (x - xbar)])
      simp only [hfix, smul_eq_mul, Real.norm_eq_abs] at h0
      have htri := abs_sub_abs_le_abs_sub (g (g^[n] x) - xbar) ((g^[n] x - xbar) * deriv g xbar)
      rw [abs_mul] at htri; rw [pow_succ']; nlinarith [abs_nonneg (g^[n] x - xbar)]
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm.mpr
    ⟨fun ε hε ↦ ⟨min δ ε, lt_min hδ hε, fun x hx n ↦ by
      simp only [Real.norm_eq_abs] at hx ⊢
      exact (hiter x (hx.trans_le (min_le_left _ _)) n).trans_lt <|
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr0.le hr1.le)).trans_lt
          (hx.trans_le (min_le_right _ _))⟩,
    δ, hδ, fun x hx ↦ squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hiter x hx n)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const |x - xbar|)⟩
/-- Local asymptotic stability preservation from `f` to `g₂`. -/
theorem clarkG2_locallyAsymptoticallyStable {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} {xbar : ℝ} (hfix : f xbar = xbar) (hf : DifferentiableAt ℝ f xbar)
    (hβ : |deriv f xbar| < 1) :
    -1 < (3 + clarkGamma1 k a) / (clarkGamma1 k a - 1) ∧
      (3 + clarkGamma1 k a) / (clarkGamma1 k a - 1) < deriv (clarkG2 k a f) xbar ∧
      deriv (clarkG2 k a f) xbar < 1 ∧ |deriv (clarkG2 k a f) xbar| < 1 ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (clarkG2 k a f) xbar := by
  have hd := hasDerivAt_clarkG2 (k := k) ha0 ha1 hf
  have h1a : 0 < 1 - a ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have hbd_eq : (3 + clarkGamma1 k a) / (clarkGamma1 k a - 1) = 2 * a ^ (k + 1) - 1 := by
    have hγne : clarkGamma1 k a - 1 ≠ 0 := by linarith [clarkGamma1_lt_neg_one (k := k) ha0 ha1]
    rw [clarkGamma1_def]; field_simp [h1a.ne', hγne]; ring
  have hβ' := abs_lt.mp hβ
  have h3 : deriv (clarkG2 k a f) xbar < 1 := by rw [hd.deriv]; nlinarith
  have habs : |deriv (clarkG2 k a f) xbar| < 1 :=
    abs_lt.mpr ⟨by rw [hd.deriv]; nlinarith [pow_pos ha0 (k + 1)], h3⟩
  exact ⟨by rw [hbd_eq]; linarith [pow_pos ha0 (k + 1)], by rw [hbd_eq, hd.deriv]; nlinarith, h3,
    habs, isDiscreteLAS_real_of_abs_deriv_lt_one (by rw [clarkG2_eq ha0 ha1, hfix]; ring)
      hd.differentiableAt habs⟩
/-- Global stability of `g₂` on `(0, ∞)` when `f` is increasing with a unique locally stable
positive fixed point. -/
theorem clarkG2_globallyAsymptoticallyStableIn_Ioi {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} {xbar : ℝ} (hcont : ContinuousOn f (Set.Ioi 0))
    (hmono : MonotoneOn f (Set.Ioi 0)) (hxbar_pos : 0 < xbar) (hfix : f xbar = xbar)
    (huniq : ∀ x > 0, f x = x → x = xbar) (hf : DifferentiableAt ℝ f xbar)
    (hβ : deriv f xbar < 1) :
    (∀ x > 0, x ≠ xbar → (x - xbar) * (clarkG2 k a f x - x) < 0) ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (clarkG2 k a f) (Set.Ioi 0) xbar := by
  have h1a : 0 < 1 - a ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have hg_eq := clarkG2_eq (k := k) ha0 ha1 f
  have hdh : HasDerivAt (fun x ↦ f x - x) (deriv f xbar - 1) xbar :=
    hf.hasDerivAt.sub (hasDerivAt_id xbar)
  obtain ⟨δ, hδ, hbd⟩ := Metric.eventually_nhds_iff.mp
    (hdh.isLittleO.bound (show 0 < (1 - deriv f xbar) / 2 by linarith))
  have hδ_prop (x : ℝ) (hx : dist x xbar < δ) (hne : x ≠ xbar) : (x - xbar) * (f x - x) < 0 := by
    have h0 := hbd (y := x) hx
    simp only [hfix, sub_self, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h0
    obtain ⟨hlo, hhi⟩ := abs_le.mp h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hlo; nlinarith [show 0 < f x - x by nlinarith]
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hhi; nlinarith [show f x - x < 0 by nlinarith]
  have hsign : ∀ x > 0, x ≠ xbar → (x - xbar) * (clarkG2 k a f x - x) < 0 := fun x hx hne ↦ by
    rw [show clarkG2 k a f x - x = (1 - a ^ (k + 1)) * (f x - x) by rw [hg_eq]; ring]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · suffices x < f x from mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos h1a (sub_pos.mpr this))
      by_contra hle; push Not at hle
      let t := max x (xbar - δ / 2); have ht : t < xbar := max_lt hlt (by linarith)
      have := hδ_prop t (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht)]
                            linarith [le_max_right x (xbar - δ / 2)]) ht.ne
      obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc (le_max_left x (xbar - δ / 2))
        ((hcont.mono fun s (hs : s ∈ Set.Icc x t) ↦ lt_of_lt_of_le hx hs.1).sub continuousOn_id)
        (⟨by linarith, by nlinarith⟩ : (0 : ℝ) ∈ Set.Icc (f x - x) (f t - t))
      linarith [hc.2, huniq c (lt_of_lt_of_le hx hc.1) (sub_eq_zero.mp hceq)]
    · suffices f x < x from
        mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (mul_neg_of_pos_of_neg h1a (sub_neg.mpr this))
      by_contra hle; push Not at hle
      let t := min x (xbar + δ / 2); have ht : xbar < t := lt_min hgt (by linarith)
      have := hδ_prop t (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
                            linarith [min_le_right x (xbar + δ / 2)]) ht.ne'
      obtain ⟨c, hc, hceq⟩ := intermediate_value_Icc (min_le_left x (xbar + δ / 2))
        ((hcont.mono fun s (hs : s ∈ Set.Icc t x) ↦ hxbar_pos.trans (ht.trans_le hs.1)).sub
          continuousOn_id) (⟨by nlinarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f t - t) (f x - x))
      linarith [hc.1, huniq c (hxbar_pos.trans (ht.trans_le hc.1)) (sub_eq_zero.mp hceq)]
  have hg_mono : MonotoneOn (clarkG2 k a f) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    rw [hg_eq, hg_eq]; nlinarith [pow_pos ha0 (k + 1), hmono hx hy hxy]
  have hg_cont : ContinuousOn (clarkG2 k a f) (Set.Ioi 0) := by
    rw [show clarkG2 k a f = fun x ↦ a ^ (k + 1) * x + (1 - a ^ (k + 1)) * f x from funext hg_eq]
    exact (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hcont)
  have hg_fix : clarkG2 k a f xbar = xbar := by rw [hg_eq, hfix]; ring
  have hg_pos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < (clarkG2 k a f)^[n] x := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases lt_trichotomy ((clarkG2 k a f)^[n] x) xbar with hlt | heq | hgt
      · nlinarith [hsign _ ih hlt.ne]
      · rwa [heq, hg_fix]
      · linarith [hg_fix ▸ hg_mono hxbar_pos ih hgt.le]
  have hlim_eq (x L : ℝ) (hL_pos : 0 < L)
      (hlim : Tendsto (fun n ↦ (clarkG2 k a f)^[n] x) atTop (𝓝 L)) : L = xbar := by
    have hL_fix : clarkG2 k a f L = L := tendsto_nhds_unique
      ((hg_cont.continuousAt (isOpen_Ioi.mem_nhds hL_pos)).tendsto.comp hlim)
      (by simpa only [Function.comp_def, Function.iterate_succ_apply'] using
        (tendsto_add_atTop_iff_nat 1).mpr hlim)
    exact huniq L hL_pos (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith [hg_eq L] :
      (1 - a ^ (k + 1)) * (f L - L) = 0)).resolve_left h1a.ne'))
  have horb (x : ℝ) (hx : 0 < x) :
      (∀ n, |(clarkG2 k a f)^[n] x - xbar| ≤ |x - xbar|) ∧
        Tendsto (fun n ↦ (clarkG2 k a f)^[n] x) atTop (𝓝 xbar) := by
    rcases lt_trichotomy x xbar with hlt | rfl | hgt
    · have hle (n : ℕ) : (clarkG2 k a f)^[n] x ≤ xbar := by
        induction n with
        | zero => exact hlt.le
        | succ n ih =>
          rw [Function.iterate_succ_apply', ← hg_fix]; exact hg_mono (hg_pos x hx n) hxbar_pos ih
      have hinc : Monotone (fun n ↦ (clarkG2 k a f)^[n] x) := monotone_nat_of_le_succ fun n ↦ by
        rw [Function.iterate_succ_apply']
        by_cases heq : (clarkG2 k a f)^[n] x = xbar; · rw [heq, hg_fix]
        · nlinarith [hsign _ (hg_pos x hx n) heq, hle n]
      have hbdd : BddAbove (Set.range fun n ↦ (clarkG2 k a f)^[n] x) :=
        ⟨xbar, by rintro _ ⟨n, rfl⟩; exact hle n⟩
      have hlim := tendsto_atTop_ciSup hinc hbdd
      exact ⟨fun n ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hle n)), abs_of_neg (sub_neg.mpr hlt)]
        linarith [show x ≤ (clarkG2 k a f)^[n] x from hinc (Nat.zero_le n)],
        by rwa [hlim_eq x _ (lt_of_lt_of_le hx (le_ciSup hbdd 0)) hlim] at hlim⟩
    · exact ⟨fun _ ↦ by simp [Function.iterate_fixed hg_fix],
        by simp [Function.iterate_fixed hg_fix]⟩
    · have hge (n : ℕ) : xbar ≤ (clarkG2 k a f)^[n] x := by
        induction n with
        | zero => exact hgt.le
        | succ n ih =>
          rw [Function.iterate_succ_apply', ← hg_fix]; exact hg_mono hxbar_pos (hg_pos x hx n) ih
      have hdec : Antitone (fun n ↦ (clarkG2 k a f)^[n] x) :=
        antitone_nat_of_succ_le (f := fun n ↦ (clarkG2 k a f)^[n] x) fun n ↦ by
          rw [Function.iterate_succ_apply']
          by_cases heq : (clarkG2 k a f)^[n] x = xbar; · rw [heq, hg_fix]
          · nlinarith [hsign _ (hg_pos x hx n) heq, hge n]
      have hbdd : BddBelow (Set.range fun n ↦ (clarkG2 k a f)^[n] x) :=
        ⟨xbar, by rintro _ ⟨n, rfl⟩; exact hge n⟩
      have hlim := tendsto_atTop_ciInf hdec hbdd
      exact ⟨fun n ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (hge n)), abs_of_pos (sub_pos.mpr hgt)]
        linarith [show (clarkG2 k a f)^[n] x ≤ x from hdec (Nat.zero_le n)],
        by rwa [hlim_eq x _ (lt_of_lt_of_le hxbar_pos (le_ciInf hge)) hlim] at hlim⟩
  exact ⟨hsign, Dynamics.isDiscreteGloballyAsymptoticallyStableIn_iff_norm.mpr
    ⟨fun ε hε ↦ ⟨ε, hε, fun x hx hxb n ↦ (horb x hx).1 n |>.trans_lt hxb⟩,
      fun x hx ↦ by simpa [sub_self] using ((horb x hx).2.sub_const xbar).norm⟩⟩
/-- Non-existence of 2-cycles for `g₂` on any order-connected set where `g₂' ≠ -1`. -/
theorem clarkG2_no_twoCycle {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {f : ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hf : ∀ t ∈ I, DifferentiableAt ℝ f t)
    (hne : ∀ t ∈ I, deriv (clarkG2 k a f) t ≠ -1) :
    ∀ x ∈ I, ∀ y ∈ I, clarkG2 k a f x = y → clarkG2 k a f y = x → x = y := by
  have h1a : 0 < 1 - a ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  intro x hx y hy hxy hyx; by_contra hne_xy
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hyx hxy (Ne.symm hne_xy)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne_xy))
  obtain ⟨t, ht_ioo, ht_eq⟩ := exists_deriv_eq_slope f hlt
    (fun s hs ↦ (hf s (hI.out hx hy hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (hI.out hx hy (Set.Ioo_subset_Icc_self hs))).differentiableWithinAt)
  have ht_I := hI.out hx hy (Set.Ioo_subset_Icc_self ht_ioo)
  have hslope : (f y - f x) / (y - x) = clarkGamma1 k a := by
    have := clarkG2_eq (k := k) ha0 ha1 f x; have := clarkG2_eq (k := k) ha0 ha1 f y
    rw [clarkGamma1_def]; field_simp [h1a.ne', (sub_pos.mpr hlt).ne']; linarith
  exact hne t ht_I <| by
    rw [(hasDerivAt_clarkG2 ha0 ha1 (hf t ht_I)).deriv, ht_eq, hslope, clarkGamma1_def]
    field_simp [h1a.ne']; ring
/-- Equivalence `g₂'(t) = -1 ↔ f'(t) = γ₁` at differentiable points of `f`. -/
theorem deriv_clarkG2_eq_neg_one_iff {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {f : ℝ → ℝ}
    {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (clarkG2 k a f) t = -1 ↔ deriv f t = clarkGamma1 k a := by
  have h1a : 0 < 1 - a ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  rw [(hasDerivAt_clarkG2 ha0 ha1 hf).deriv, clarkGamma1_def]
  exact ⟨fun h ↦ by field_simp [h1a.ne']; linarith, fun h ↦ by rw [h]; field_simp [h1a.ne']; ring⟩
end ClarkPropG2

/-! ### 3. Parametric Auxiliary Maps `g₃` and `g₄` -/
section ClarkPropG3G4
/-- Paper's stated constant `γ₂ = (1 - a^k) / (1 - a)`. -/
noncomputable def clarkGamma2Paper (k : ℕ) (a : ℝ) : ℝ := (1 - a ^ k) / (1 - a)
/-- Definitional formula for `clarkGamma2Paper`. -/
theorem clarkGamma2Paper_def (k : ℕ) (a : ℝ) :
    clarkGamma2Paper k a = (1 - a ^ k) / (1 - a) := by rfl
/-- Exact expansion constant `γ̃₂ = (1 - a^{k+1}) / (1 - a)` from `F_k(x, y, ..., y) = x`. -/
noncomputable def clarkGamma2True (k : ℕ) (a : ℝ) : ℝ := (1 - a ^ (k + 1)) / (1 - a)
/-- Definitional formula for `clarkGamma2True`. -/
theorem clarkGamma2True_def (k : ℕ) (a : ℝ) :
    clarkGamma2True k a = (1 - a ^ (k + 1)) / (1 - a) := by rfl
/-- Degeneracy of the paper's `γ₂` at `k = 1`: `clarkGamma2Paper 1 a = 1`. -/
theorem clarkGamma2Paper_one {a : ℝ} (ha : a ≠ 1) : clarkGamma2Paper 1 a = 1 := by
  rw [clarkGamma2Paper_def, pow_one, div_self (sub_ne_zero.mpr ha.symm)]
/-- For `0 < a < 1` and `k ≥ 2`, `1 < clarkGamma2Paper k a`. -/
theorem one_lt_clarkGamma2Paper {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    1 < clarkGamma2Paper k a := by
  rw [clarkGamma2Paper_def, one_lt_div (sub_pos.mpr ha1)]
  linarith [(pow_le_pow_of_le_one ha0.le ha1.le hk).trans_lt (by rw [sq]; nlinarith : a ^ 2 < a)]
/-- For `0 < a < 1` and all `k ≥ 1`, `1 < clarkGamma2True k a`. -/
theorem one_lt_clarkGamma2True {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    1 < clarkGamma2True k a := by
  simpa [clarkGamma2True_def, clarkGamma2Paper_def] using
    one_lt_clarkGamma2Paper (k := k + 1) (by omega) ha0 ha1
/-- Parametric auxiliary map `g₃(γ₂; x) = (γ₂ x - f(x)) / (γ₂ - 1)`. -/
noncomputable def clarkG3Param (γ₂ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (γ₂ * x - f x) / (γ₂ - 1)
/-- Definitional formula for `clarkG3Param`. -/
theorem clarkG3Param_def (γ₂ : ℝ) (f : ℝ → ℝ) :
    clarkG3Param γ₂ f = fun x ↦ (γ₂ * x - f x) / (γ₂ - 1) := by rfl
/-- Evaluation lemma for `clarkG3Param`. -/
@[simp, grind =] theorem clarkG3Param_apply (γ₂ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    clarkG3Param γ₂ f x = (γ₂ * x - f x) / (γ₂ - 1) := by rfl
/-- Paper's `g₃` specialized to `clarkGamma2Paper`. -/
noncomputable def clarkG3Paper (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  clarkG3Param (clarkGamma2Paper k a) f x
/-- Evaluation lemma for `clarkG3Paper`. -/
@[simp, grind =] theorem clarkG3Paper_apply (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    clarkG3Paper k a f x = clarkG3Param (clarkGamma2Paper k a) f x := by rfl
/-- Repaired `g₃` specialized to `clarkGamma2True`. -/
noncomputable def clarkG3True (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  clarkG3Param (clarkGamma2True k a) f x
/-- Evaluation lemma for `clarkG3True`. -/
@[simp, grind =] theorem clarkG3True_apply (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    clarkG3True k a f x = clarkG3Param (clarkGamma2True k a) f x := by rfl
/-- Parametric auxiliary map `g₄(γ₂; x) = f⁻¹(g₃(γ₂; x))` via the inverse of `f` on `[0, ∞)`. -/
noncomputable def clarkG4Param (γ₂ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Function.invFunOn f (Set.Ici (0 : ℝ)) (clarkG3Param γ₂ f x)
/-- Definitional formula for `clarkG4Param`. -/
theorem clarkG4Param_def (γ₂ : ℝ) (f : ℝ → ℝ) :
    clarkG4Param γ₂ f = fun x ↦ Function.invFunOn f (Set.Ici (0 : ℝ)) (clarkG3Param γ₂ f x) := by
  rfl
/-- Evaluation lemma for `clarkG4Param`. -/
@[simp, grind =] theorem clarkG4Param_apply (γ₂ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    clarkG4Param γ₂ f x = Function.invFunOn f (Set.Ici (0 : ℝ)) (clarkG3Param γ₂ f x) := by rfl
/-- Paper's `g₄` specialized to `clarkGamma2Paper`. -/
noncomputable def clarkG4Paper (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  clarkG4Param (clarkGamma2Paper k a) f x
/-- Evaluation lemma for `clarkG4Paper`. -/
@[simp, grind =] theorem clarkG4Paper_apply (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    clarkG4Paper k a f x = clarkG4Param (clarkGamma2Paper k a) f x := by rfl
/-- Repaired `g₄` specialized to `clarkGamma2True`. -/
noncomputable def clarkG4True (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  clarkG4Param (clarkGamma2True k a) f x
/-- Evaluation lemma for `clarkG4True`. -/
@[simp, grind =] theorem clarkG4True_apply (k : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    clarkG4True k a f x = clarkG4Param (clarkGamma2True k a) f x := by rfl
private lemma image_Ici_eq_Ioc_of_strictAnti {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici (0 : ℝ))) (hanti : StrictAntiOn f (Set.Ici (0 : ℝ)))
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t) (hlim : Tendsto f atTop (𝓝 0)) :
    f '' Set.Ici (0 : ℝ) = Set.Ioc 0 (f 0) := by
  ext y; refine ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨hpos t ht, hanti.antitoneOn le_rfl ht ht⟩, ?_⟩
  rintro ⟨hy0, hy_le⟩; obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds hy0))
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (le_max_right M 0)
    (hcont.mono fun s (hs : s ∈ Set.Icc 0 (max M 0)) ↦ hs.1)
    (⟨(hM (max M 0) (le_max_left M 0)).le, hy_le⟩ : y ∈ Set.Icc (f (max M 0)) (f 0))
  exact ⟨t, ht.1, hft⟩
/-- Parametric properties of `g₃` for any `γ₂ > 1` on `[0, ∞)`. -/
theorem clarkG3Param_props {γ₂ : ℝ} (hγ : 1 < γ₂) {f : ℝ → ℝ} {xbar : ℝ}
    (hcont : ContinuousOn f (Set.Ici (0 : ℝ))) (hanti : StrictAntiOn f (Set.Ici (0 : ℝ)))
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t) (hxbar_mem : xbar ∈ Set.Ici (0 : ℝ))
    (hfix : f xbar = xbar) :
    StrictMonoOn (clarkG3Param γ₂ f) (Set.Ici (0 : ℝ)) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), clarkG3Param γ₂ f x = x ↔ x = xbar) ∧
      (∃! xstar : ℝ, xstar ∈ Set.Ici (0 : ℝ) ∧ clarkG3Param γ₂ f xstar = 0) ∧
      (∀ xstar ∈ Set.Ici (0 : ℝ), clarkG3Param γ₂ f xstar = 0 → 0 < xstar ∧ xstar < xbar) ∧
      (∃! xhi : ℝ, xhi ∈ Set.Ici (0 : ℝ) ∧ clarkG3Param γ₂ f xhi = f 0) := by
  have hγ1 : 0 < γ₂ - 1 := sub_pos.mpr hγ
  have hxbar_pos : 0 < xbar := hfix ▸ hpos xbar hxbar_mem
  have hmono : StrictMonoOn (clarkG3Param γ₂ f) (Set.Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
    rw [clarkG3Param_apply, clarkG3Param_apply, div_lt_div_iff_of_pos_right hγ1]
    linarith [hanti hx hy hxy, mul_lt_mul_of_pos_left hxy (by linarith : 0 < γ₂)]
  have hfix_iff : ∀ x ∈ Set.Ici (0 : ℝ), clarkG3Param γ₂ f x = x ↔ x = xbar := fun x hx ↦ by
    rw [clarkG3Param_apply, div_eq_iff hγ1.ne']
    exact ⟨fun h ↦ by rcases lt_trichotomy x xbar with h' | rfl | h' <;>
      first | rfl | linarith [hanti hx hxbar_mem h'] | linarith [hanti hxbar_mem hx h'],
      by rintro rfl; rw [hfix]; ring⟩
  have hg3_cont : ContinuousOn (clarkG3Param γ₂ f) (Set.Ici (0 : ℝ)) := by
    rw [clarkG3Param_def]; exact ((continuousOn_const.mul continuousOn_id).sub hcont).div_const _
  have hg3_zero : clarkG3Param γ₂ f 0 < 0 := by
    rw [clarkG3Param_apply, mul_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hpos 0 le_rfl)) hγ1
  have hg3_xbar : clarkG3Param γ₂ f xbar = xbar := (hfix_iff xbar hxbar_mem).mpr rfl
  obtain ⟨xstar, hxstar, hxstar_eq⟩ := intermediate_value_Icc hxbar_pos.le
    (hg3_cont.mono fun s (hs : s ∈ Set.Icc 0 xbar) ↦ hs.1)
    (⟨hg3_zero.le, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (clarkG3Param γ₂ f 0) (clarkG3Param γ₂ f xbar))
  have hM_nn : 0 ≤ xbar + f 0 := by linarith [hpos 0 le_rfl]
  have hM_val : f 0 < clarkG3Param γ₂ f (xbar + f 0) := by
    rw [clarkG3Param_apply, lt_div_iff₀ hγ1]; nlinarith [hanti.antitoneOn le_rfl hM_nn hM_nn]
  obtain ⟨xhi, hxhi, hxhi_eq⟩ := intermediate_value_Icc hM_nn
    (hg3_cont.mono fun s (hs : s ∈ Set.Icc 0 (xbar + f 0)) ↦ hs.1)
    (⟨by linarith [hpos 0 le_rfl], hM_val.le⟩ :
      f 0 ∈ Set.Icc (clarkG3Param γ₂ f 0) (clarkG3Param γ₂ f (xbar + f 0)))
  exact ⟨hmono, hfix_iff,
    ⟨xstar, ⟨hxstar.1, hxstar_eq⟩,
      fun z ⟨hz, hzeq⟩ ↦ hmono.injOn hz hxstar.1 (hzeq.trans hxstar_eq.symm)⟩,
    fun z hz hzeq ↦ ⟨lt_of_le_of_ne hz fun h0 ↦ by rw [← h0] at hzeq; linarith,
      by by_contra hge; push Not at hge; linarith [hmono.monotoneOn hxbar_mem hz hge]⟩,
    ⟨xhi, ⟨hxhi.1, hxhi_eq⟩, fun z ⟨hz, hzeq⟩ ↦ hmono.injOn hz hxhi.1 (hzeq.trans hxhi_eq.symm)⟩⟩
/-- Parametric properties of `g₄ = f⁻¹ ∘ g₃` and 2-cycle equivalence on `(x*, x_hi]`. -/
theorem clarkG4Param_props {γ₂ : ℝ} (hγ : 1 < γ₂) {f : ℝ → ℝ} {xbar xstar xhi : ℝ}
    (hcont : ContinuousOn f (Set.Ici (0 : ℝ))) (hanti : StrictAntiOn f (Set.Ici (0 : ℝ)))
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t) (hlim : Tendsto f atTop (𝓝 0))
    (hxbar_mem : xbar ∈ Set.Ici (0 : ℝ)) (hfix : f xbar = xbar)
    (hxstar_mem : xstar ∈ Set.Ici (0 : ℝ)) (hxstar_eq : clarkG3Param γ₂ f xstar = 0)
    (hxhi_mem : xhi ∈ Set.Ici (0 : ℝ)) (hxhi_eq : clarkG3Param γ₂ f xhi = f 0) :
    xstar < xhi ∧ Set.MapsTo (clarkG4Param γ₂ f) (Set.Ioc xstar xhi) (Set.Ici (0 : ℝ)) ∧
      (∀ x ∈ Set.Ioc xstar xhi, f (clarkG4Param γ₂ f x) = clarkG3Param γ₂ f x) ∧
      StrictAntiOn (clarkG4Param γ₂ f) (Set.Ioc xstar xhi) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
        (f y = clarkG3Param γ₂ f x ∧ f x = clarkG3Param γ₂ f y) ↔
          x ∈ Set.Ioc xstar xhi ∧ y ∈ Set.Ioc xstar xhi ∧
            clarkG4Param γ₂ f x = y ∧ clarkG4Param γ₂ f y = x) := by
  have hmono3 := (clarkG3Param_props hγ hcont hanti hpos hxbar_mem hfix).1
  have himg := image_Ici_eq_Ioc_of_strictAnti hcont hanti hpos hlim
  have hg3_mem (x : ℝ) (hx : x ∈ Set.Ioc xstar xhi) :
      clarkG3Param γ₂ f x ∈ f '' Set.Ici (0 : ℝ) := by
    have hx_nn : x ∈ Set.Ici (0 : ℝ) := le_trans hxstar_mem hx.1.le
    rw [himg]; exact ⟨hxstar_eq ▸ hmono3 hxstar_mem hx_nn hx.1,
      hxhi_eq ▸ hmono3.monotoneOn hx_nn hxhi_mem hx.2⟩
  have hmaps : Set.MapsTo (clarkG4Param γ₂ f) (Set.Ioc xstar xhi) (Set.Ici (0 : ℝ)) :=
    fun x hx ↦ Function.invFunOn_mem (hg3_mem x hx)
  have hrinv : ∀ x ∈ Set.Ioc xstar xhi, f (clarkG4Param γ₂ f x) = clarkG3Param γ₂ f x :=
    fun x hx ↦ Function.invFunOn_eq (hg3_mem x hx)
  have hioc (x y : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) (hy : y ∈ Set.Ici (0 : ℝ))
      (hfy : f y = clarkG3Param γ₂ f x) : x ∈ Set.Ioc xstar xhi :=
    ⟨by by_contra hle; push Not at hle; linarith [hmono3.monotoneOn hx hxstar_mem hle, hpos y hy],
     by by_contra hgt; push Not at hgt
        linarith [hmono3 hxhi_mem hx hgt, hanti.antitoneOn le_rfl hy hy]⟩
  exact ⟨by by_contra hge; push Not at hge
            linarith [hmono3.monotoneOn hxhi_mem hxstar_mem hge, hpos 0 le_rfl],
    hmaps, hrinv, fun x hx y hy hxy ↦ by
      have h3 := hmono3 (le_trans hxstar_mem hx.1.le) (le_trans hxstar_mem hy.1.le) hxy
      rw [← hrinv x hx, ← hrinv y hy] at h3
      by_contra hle; push Not at hle; exact h3.not_ge (hanti.antitoneOn (hmaps hx) (hmaps hy) hle),
    fun x hx y hy ↦ ⟨fun ⟨hfy, hfx⟩ ↦ by
      have hxi := hioc x y hx hy hfy; have hyi := hioc y x hy hx hfx
      exact ⟨hxi, hyi, hanti.injOn (hmaps hxi) hy ((hrinv x hxi).trans hfy.symm),
        hanti.injOn (hmaps hyi) hx ((hrinv y hyi).trans hfx.symm)⟩,
      fun ⟨hxi, hyi, hgx, hgy⟩ ↦ ⟨hgx ▸ hrinv x hxi, hgy ▸ hrinv y hyi⟩⟩⟩
/-- Combined `g₃`/`g₄` properties for any `γ₂ > 1`. -/
theorem clark_prClark2_param {γ₂ : ℝ} (hγ : 1 < γ₂) {f : ℝ → ℝ} {xbar : ℝ}
    (hcont : ContinuousOn f (Set.Ici (0 : ℝ))) (hanti : StrictAntiOn f (Set.Ici (0 : ℝ)))
    (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t) (hlim : Tendsto f atTop (𝓝 0))
    (hxbar_mem : xbar ∈ Set.Ici (0 : ℝ)) (hfix : f xbar = xbar) :
    StrictMonoOn (clarkG3Param γ₂ f) (Set.Ici (0 : ℝ)) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), clarkG3Param γ₂ f x = x ↔ x = xbar) ∧
      ∃ xstar xhi : ℝ, 0 < xstar ∧ xstar < xbar ∧ xstar < xhi ∧
        clarkG3Param γ₂ f xstar = 0 ∧ clarkG3Param γ₂ f xhi = f 0 ∧
        Set.MapsTo (clarkG4Param γ₂ f) (Set.Ioc xstar xhi) (Set.Ici (0 : ℝ)) ∧
        StrictAntiOn (clarkG4Param γ₂ f) (Set.Ioc xstar xhi) := by
  have hp := clarkG3Param_props hγ hcont hanti hpos hxbar_mem hfix
  obtain ⟨xstar, ⟨hxstar_nn, hxstar_eq⟩, _⟩ := hp.2.2.1
  obtain ⟨xhi, ⟨hxhi_nn, hxhi_eq⟩, _⟩ := hp.2.2.2.2
  have h4 := clarkG4Param_props hγ hcont hanti hpos hlim hxbar_mem hfix
    hxstar_nn hxstar_eq hxhi_nn hxhi_eq
  have hzb := hp.2.2.2.1 xstar hxstar_nn hxstar_eq
  exact ⟨hp.1, hp.2.1, xstar, xhi, hzb.1, hzb.2, h4.1, hxstar_eq, hxhi_eq, h4.2.1, h4.2.2.2.1⟩
/-- Specialization of `g₃`/`g₄` properties to `γ₂ = (1 - a^k) / (1 - a)` for `k ≥ 2`. -/
theorem clark_prClark2_paper {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} {xbar : ℝ} (hcont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hanti : StrictAntiOn f (Set.Ici (0 : ℝ))) (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t)
    (hlim : Tendsto f atTop (𝓝 0)) (hxbar_mem : xbar ∈ Set.Ici (0 : ℝ)) (hfix : f xbar = xbar) :
    StrictMonoOn (clarkG3Paper k a f) (Set.Ici (0 : ℝ)) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), clarkG3Paper k a f x = x ↔ x = xbar) ∧
      ∃ xstar xhi : ℝ, 0 < xstar ∧ xstar < xbar ∧ xstar < xhi ∧
        clarkG3Paper k a f xstar = 0 ∧ clarkG3Paper k a f xhi = f 0 ∧
        Set.MapsTo (clarkG4Paper k a f) (Set.Ioc xstar xhi) (Set.Ici (0 : ℝ)) ∧
        StrictAntiOn (clarkG4Paper k a f) (Set.Ioc xstar xhi) :=
  clark_prClark2_param (one_lt_clarkGamma2Paper hk ha0 ha1) hcont hanti hpos hlim hxbar_mem hfix
/-- Specialization of `g₃`/`g₄` properties to `γ̃₂ = (1 - a^{k+1}) / (1 - a)` for `k ≥ 1`. -/
theorem clark_prClark2_true {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} {xbar : ℝ} (hcont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hanti : StrictAntiOn f (Set.Ici (0 : ℝ))) (hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t)
    (hlim : Tendsto f atTop (𝓝 0)) (hxbar_mem : xbar ∈ Set.Ici (0 : ℝ)) (hfix : f xbar = xbar) :
    StrictMonoOn (clarkG3True k a f) (Set.Ici (0 : ℝ)) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), clarkG3True k a f x = x ↔ x = xbar) ∧
      ∃ xstar xhi : ℝ, 0 < xstar ∧ xstar < xbar ∧ xstar < xhi ∧
        clarkG3True k a f xstar = 0 ∧ clarkG3True k a f xhi = f 0 ∧
        Set.MapsTo (clarkG4True k a f) (Set.Ioc xstar xhi) (Set.Ici (0 : ℝ)) ∧
        StrictAntiOn (clarkG4True k a f) (Set.Ioc xstar xhi) :=
  clark_prClark2_param (one_lt_clarkGamma2True hk ha0 ha1) hcont hanti hpos hlim hxbar_mem hfix
end ClarkPropG3G4

/-! ### 4. Global Stability Part (i): Vacuity, Counterexample, Sharp Repair, and Affine Example -/
section ClarkGlobalPart1
/-- Threshold slope `γ = -a^{k+1} / (1 - a)` separating monotone and mixed-monotone regimes. -/
noncomputable def clarkGamma (k : ℕ) (a : ℝ) : ℝ := -(a ^ (k + 1) / (1 - a))
/-- Definitional formula for `clarkGamma`. -/
theorem clarkGamma_def (k : ℕ) (a : ℝ) : clarkGamma k a = -(a ^ (k + 1) / (1 - a)) := by rfl
/-- Vacuity on `[0, ∞)`: no positive differentiable function on `[0, ∞)` satisfies `f' ≤ c < 0`. -/
theorem clark_part1_vacuous_on_Ici {f : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t)
    {c : ℝ} (hc : c < 0) (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), deriv f t ≤ c) : False := by
  let t : ℝ := -f 0 / c + 1
  have ht_pos : 0 < t := by linarith [div_pos_of_neg_of_neg (neg_lt_zero.mpr (hf_pos 0 le_rfl)) hc]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f ht_pos
    (fun s hs ↦ (hf_diff s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf_diff s hs.1.le).differentiableWithinAt)
  have hle : (f t - f 0) / (t - 0) ≤ c := hξ_eq ▸ hderiv ξ hξ.1.le
  rw [sub_zero, div_le_iff₀ ht_pos] at hle
  have hct : c * t = -f 0 + c := by dsimp [t]; field_simp [hc.ne]
  linarith [hf_pos t ht_pos.le]
/-- Counterexample on `ℝ` (`k = 1, a = 1/2, f(t) = -10 t + 11`): satisfies `f' < γ`, `f' ≠ γ₁`,
and zero 2-cycles for `g₂`, yet `1` is spectrally unstable with a non-convergent orbit. -/
theorem clark_part1_counterexample :
    let f : ℝ → ℝ := fun t ↦ -10 * t + 11
    ContDiff ℝ 1 f ∧ StrictAnti f ∧ (∀ x : ℝ, f x = x ↔ x = 1) ∧
      (∀ t : ℝ, deriv f t = -10) ∧ (-10 : ℝ) < clarkGamma 1 (1 / 2) ∧
      (-10 : ℝ) ≠ clarkGamma1 1 (1 / 2) ∧
      (∀ x y : ℝ, clarkG2 1 (1 / 2) f x = y → clarkG2 1 (1 / 2) f y = x → x = y) ∧
      IsSpectrallyUnstable (clarkOp 1 (1 / 2) f) 1 ∧
      ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStepMap (clarkOp 1 (1 / 2) f)) (fun _ ↦ 1) ∧
      ∃ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (clarkOp 1 (1 / 2) f) x ∧
        ¬ Tendsto x atTop (𝓝 1) := by
  intro f
  have hC1 : ContDiff ℝ 1 f := (contDiff_const.mul contDiff_id).add contDiff_const
  have hfix : ∀ x : ℝ, f x = x ↔ x = 1 := fun x ↦ by dsimp [f]; constructor <;> intro h <;> linarith
  have hderiv : ∀ t : ℝ, deriv f t = -10 := fun t ↦
    (((hasDerivAt_id t).const_mul (-10 : ℝ)).add_const (11 : ℝ)).deriv.trans (mul_one _)
  let r : ℂ := ⟨1 / 4, Real.sqrt 79 / 4⟩; let rbar : ℂ := starRingEnd ℂ r
  have hsq79 : Real.sqrt 79 * Real.sqrt 79 = 79 := Real.mul_self_sqrt (by norm_num)
  have hsum : r + rbar = (1 / 2 : ℂ) := by apply Complex.ext <;> simp [r, rbar]; norm_num
  have hprod : r * rbar = (5 : ℂ) := by apply Complex.ext <;> simp [r, rbar] <;> nlinarith
  have hr_norm : 1 < ‖r‖ := by
    have : 1 < ‖r‖ ^ 2 := by rw [Complex.sq_norm]; simp only [Complex.normSq_apply, r]; nlinarith
    nlinarith [norm_nonneg r]
  have hunst : IsSpectrallyUnstable (clarkOp 1 (1 / 2) f) 1 := by
    rw [isSpectrallyUnstable_iff]
    exact ⟨(isScalarFixedPt_clarkOp_iff (k := 1) (by norm_num) f 1).mpr ((hfix 1).mpr rfl), r, by
      rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
        delayGrad_clarkOp le_rfl (hC1.differentiable one_ne_zero 1), hderiv 1,
        charpoly_delayCompanion_clarkLinCoeffs le_rfl (1 / 2) (-10)]
      simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap]
      convert (by rw [← hsum, ← hprod]; ring : r ^ 2 - (1 / 2 : ℂ) * r + 5 = 0) using 1
      push_cast; ring, hr_norm⟩
  let x : ℕ → ℝ := Dynamics.lagDelayOrbit (clarkOp 1 (1 / 2) f) ![2, 1]
  have hx_sol := Dynamics.isLagDelaySolution_lagDelayOrbit (clarkOp 1 (1 / 2) f) ![2, 1]
  let w : ℕ → ℂ := fun n ↦ (x (n + 1) : ℂ) - 1 - r * ((x n : ℂ) - 1)
  have hw_eq (n : ℕ) : w n = rbar ^ n := by
    induction n with | zero => simp [w, x]; norm_num | succ n ih =>
      have hrec := (isLagDelaySolution_clarkOp_iff 1 (1 / 2) f x).mp hx_sol n; dsimp [f] at hrec
      have hrecC := congrArg Complex.ofReal
        (by linarith : x (n + 2) - 1 = (1 / 2 : ℝ) * (x (n + 1) - 1) - 5 * (x n - 1))
      push_cast at hrecC; dsimp [w] at ih ⊢; rw [hrecC, pow_succ', ← ih, ← hsum, ← hprod]; ring
  exact ⟨hC1, fun a b hab ↦ by dsimp [f]; linarith, hfix, hderiv,
    by rw [clarkGamma_def]; norm_num, by rw [clarkGamma1_def]; norm_num,
    fun a b hab hba ↦ by
      rw [clarkG2_eq (by norm_num) (by norm_num)] at hab hba; dsimp [f] at hab hba; linarith,
    hunst, not_isDiscreteLocallyAsymptoticallyStable_of_isSpectrallyUnstable
      (differentiableAt_clarkOp (hC1.differentiable one_ne_zero 1)) hunst, x, hx_sol, fun hlim ↦ by
    have hsub : Tendsto (fun n ↦ (x n : ℂ) - 1) atTop (𝓝 (0 : ℂ)) := by
      simpa [sub_self] using ((Complex.continuous_ofReal.tendsto 1).comp hlim).sub_const (1 : ℂ)
    have hw0 : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) := by
      simpa [w] using (((tendsto_add_atTop_iff_nat 1).mpr hsub).sub
        (tendsto_const_nhds.mul hsub)).norm
    exact absurd (ge_of_tendsto' hw0 fun n ↦ by
      rw [hw_eq, norm_pow, Complex.norm_conj]; exact one_le_pow₀ hr_norm.le) (by norm_num)⟩
/-- Sharp repaired global stability on `ℝ`: if `γ₁ < c_lo ≤ f' ≤ c_hi ≤ γ` globally on `ℝ`, then
`F_k` is antitone in every coordinate, `g₂` is a strict contraction, and every lag-ordered solution
converges to `xbar`. -/
theorem clark_globalAttractor_part1_repaired {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} {xbar c_lo c_hi : ℝ} (hf_diff : Differentiable ℝ f) (hfix : f xbar = xbar)
    (hlo : clarkGamma1 k a < c_lo) (hhi : c_hi ≤ clarkGamma k a)
    (hderiv : ∀ t : ℝ, c_lo ≤ deriv f t ∧ deriv f t ≤ c_hi) :
    Dynamics.IsTauMonotoneOn (fun _ : Fin (k + 1) ↦ false)
        (Dynamics.delayExpand (clarkOp k a f) k) Set.univ ∧
      (∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧
        ∀ x y : ℝ, |clarkG2 k a f x - clarkG2 k a f y| ≤ L * |x - y|) ∧
      ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (clarkOp k a f) x →
        Tendsto x atTop (𝓝 xbar) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1ak : 0 < 1 - a ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have hkey (s : ℝ) (hs : s ≤ clarkGamma k a) : a ^ (k + 1) + (1 - a ^ (k + 1)) * s ≤ 0 := by
    rw [clarkGamma_def] at hs
    have h1 : (1 - a) * s ≤ -(a ^ (k + 1)) := by
      have := mul_le_mul_of_nonneg_left hs h1a.le; rwa [mul_neg, mul_div_cancel₀ _ h1a.ne'] at this
    have hak : a ^ (k + 1) ≤ a := by simpa using pow_le_pow_of_le_one ha0.le ha1.le (Nat.succ_pos k)
    exact nonpos_of_mul_nonpos_right (by nlinarith [pow_pos ha0 (k + 1)]) h1a
  have hf_anti : Antitone f := antitone_of_deriv_nonpos hf_diff fun t ↦
    (hderiv t).2.trans (hhi.trans (clarkGamma_def k a ▸
      (neg_lt_zero.mpr (div_pos (pow_pos ha0 _) h1a)).le))
  have h0_anti : Antitone (fun t : ℝ ↦ a ^ (k + 1) * t + (1 - a) * f t) :=
    antitone_of_deriv_nonpos ((differentiable_id.const_mul _).add (hf_diff.const_mul _)) fun t ↦ by
      rw [(hasDerivAt_clarkFirstCoord (k := k) a (hf_diff t)).deriv]
      have hmul := mul_le_mul_of_nonneg_left ((hderiv t).2.trans (clarkGamma_def k a ▸ hhi)) h1a.le
      rw [mul_neg, mul_div_cancel₀ _ h1a.ne'] at hmul; linarith
  have hmono : Dynamics.IsTauMonotoneOn (fun _ : Fin (k + 1) ↦ false)
      (Dynamics.delayExpand (clarkOp k a f) k) Set.univ := fun u _ v _ hle ↦ by
    rw [Dynamics.orthantLE_iff_ite] at hle; rw [delayExpand_clarkOp_k, delayExpand_clarkOp_k]
    have h0 := h0_anti (by simpa using hle 0)
    have hsum : ∑ j : Fin k, a ^ (j.1 + 1) * f (u j.succ) ≤
        ∑ j : Fin k, a ^ (j.1 + 1) * f (v j.succ) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hf_anti (by simpa using hle j.succ)) (pow_nonneg ha0.le (j.1 + 1))
    nlinarith
  let L : ℝ := -(a ^ (k + 1) + (1 - a ^ (k + 1)) * c_lo)
  have hL_nn : 0 ≤ L := neg_nonneg.mpr (hkey c_lo ((hderiv 0).1.trans ((hderiv 0).2.trans hhi)))
  have hL_lt : L < 1 := by
    dsimp [L]; rw [clarkGamma1_def] at hlo
    have := mul_lt_mul_of_pos_left hlo h1ak; rw [mul_div_cancel₀ _ h1ak.ne'] at this; linarith
  have hcontr : ∀ x y : ℝ, |clarkG2 k a f x - clarkG2 k a f y| ≤ L * |x - y| := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hne; · simp
    wlog hlt : x < y generalizing x y
    · simpa [abs_sub_comm] using
        this y x (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope (clarkG2 k a f) hlt
      (fun s _ ↦ (hasDerivAt_clarkG2 ha0 ha1 (hf_diff s)).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_clarkG2 ha0 ha1 (hf_diff s)).differentiableAt.differentiableWithinAt)
    have hdt := (hasDerivAt_clarkG2 (k := k) ha0 ha1 (hf_diff t)).deriv
    have habs_d : |deriv (clarkG2 k a f) t| ≤ L := abs_le.mpr
      ⟨by dsimp [L]; rw [hdt]; nlinarith [(hderiv t).1],
        (hdt ▸ hkey _ ((hderiv t).2.trans hhi)).trans hL_nn⟩
    rw [abs_sub_comm, show clarkG2 k a f y - clarkG2 k a f x = deriv (clarkG2 k a f) t * (y - x) by
      rw [ht, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'], abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right habs_d (abs_nonneg _)
  have hgfix : clarkG2 k a f xbar = xbar := by rw [clarkG2_eq ha0 ha1, hfix]; ring
  exact ⟨hmono, ⟨L, hL_nn, hL_lt, hcontr⟩, fun x hx ↦
    (globalAttractor_of_tauMonotone_delayExpand Set.ordConnected_univ (Set.mapsTo_univ _ _)
      (continuousOn_delayExpand_clarkOp a hf_diff.continuous.continuousOn) hmono
      (fun y _ hy ↦ by
        rw [Dynamics.isScalarFixedPt_iff, delayExpand_clarkOp_diag ha0 ha1] at hy
        by_contra hne; have hc := hcontr y xbar; rw [hy, hgfix] at hc
        nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)])
      (Dynamics.hasNoPseudoFixedPtsOn_const_false_iff_no_twoCycle.mpr fun p _ q _ hpq hqp ↦ by
        rw [delayExpand_clarkOp_diag ha0 ha1] at hpq hqp
        by_contra hne; have hc := hcontr p q; rw [hpq, hqp, abs_sub_comm q p] at hc
        nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)])
      (fun X₀ _ ↦ by
        let R := max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (k + 1) ↦ |X₀ i - xbar|)) 1
        have hR : 1 ≤ R := le_max_right _ _; have hR_abs : |R| = R := abs_of_pos (by linarith)
        exact ⟨xbar - R, xbar + R, trivial, trivial, by linarith,
          by rw [Dynamics.tauLowerVertex_const_false, delayExpand_clarkOp_diag ha0 ha1]
             have hc := hcontr (xbar + R) xbar; rw [hgfix, add_sub_cancel_left, hR_abs] at hc
             nlinarith [(abs_le.mp hc).1],
          by rw [Dynamics.tauUpperVertex_const_false, delayExpand_clarkOp_diag ha0 ha1]
             have hc := hcontr (xbar - R) xbar
             rw [hgfix, sub_sub_cancel_left, abs_neg, hR_abs] at hc; nlinarith [(abs_le.mp hc).2],
          Dynamics.orthantLE_tauLowerVertex_iff.mpr fun i ↦ by
            have hle := (Finset.le_sup' (fun j : Fin (k + 1) ↦ |X₀ j - xbar|)
              (Finset.mem_univ i)).trans (le_max_left _ (1 : ℝ))
            exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩⟩)
      hx (fun _ _ ↦ trivial)).2⟩
/-- Affine example `f(t) = -t + 2 b`: although `f` has infinitely many 2-cycles (`f(f(t)) = t`),
whenever `0 < a < 1` and `a (1 + a^k) ≤ 1`, every lag-ordered solution converges to `b`. -/
theorem clark_affine_example {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ha_cond : a * (1 + a ^ k) ≤ 1) (b : ℝ) :
    let f : ℝ → ℝ := fun t ↦ -t + 2 * b
    (∀ t : ℝ, f (f t) = t) ∧
      (∀ t : ℝ, clarkG2 k a f t = (2 * a ^ (k + 1) - 1) * t + 2 * b * (1 - a ^ (k + 1))) ∧
      ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (clarkOp k a f) x →
        Tendsto x atTop (𝓝 b) := by
  intro f
  have hhi : (-1 : ℝ) ≤ clarkGamma k a := by
    rw [clarkGamma_def, le_neg, neg_neg, div_le_one (sub_pos.mpr ha1), pow_succ']; linarith
  have hderiv : ∀ t : ℝ, (-1 : ℝ) ≤ deriv f t ∧ deriv f t ≤ -1 := fun t ↦ by
    have hd : HasDerivAt f (-1) t := (hasDerivAt_id t).neg.add_const (2 * b)
    rw [hd.deriv]; exact ⟨le_rfl, le_rfl⟩
  exact ⟨fun t ↦ by dsimp [f]; ring, fun t ↦ by rw [clarkG2_eq ha0 ha1]; dsimp [f]; ring,
    (clark_globalAttractor_part1_repaired ha0 ha1 (differentiable_id.neg.add_const (2 * b))
      (by dsimp [f]; ring) (clarkGamma1_lt_neg_one ha0 ha1) hhi hderiv).2.2⟩
end ClarkGlobalPart1

/-! ### 5. Global Stability Part (ii): Counterexample and Sharp Repair -/
section ClarkGlobalPart2
/-- Logistic recruitment function `f(t) = 2 / (1 + exp (14 (t - 1)))` witnessing failure of the
unrepaired global-stability criterion using `γ₂ = (1 - a^k) / (1 - a)`. -/
noncomputable def clarkPart2CounterFn (t : ℝ) : ℝ := 2 / (1 + Real.exp (14 * (t - 1)))
/-- Definitional formula for `clarkPart2CounterFn`. -/
theorem clarkPart2CounterFn_def :
    clarkPart2CounterFn = fun t ↦ 2 / (1 + Real.exp (14 * (t - 1))) := by rfl
/-- Evaluation lemma for `clarkPart2CounterFn`. -/
@[simp, grind =] theorem clarkPart2CounterFn_apply (t : ℝ) :
    clarkPart2CounterFn t = 2 / (1 + Real.exp (14 * (t - 1))) := by rfl
private lemma one_add_exp_pos (t : ℝ) : 0 < 1 + Real.exp (14 * (t - 1)) := by
  linarith [Real.exp_pos (14 * (t - 1))]
private lemma hasDerivAt_clarkPart2CounterFn (t : ℝ) :
    HasDerivAt clarkPart2CounterFn
      (-28 * Real.exp (14 * (t - 1)) / (1 + Real.exp (14 * (t - 1))) ^ 2) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (14 * (s - 1)))
      (14 * Real.exp (14 * (t - 1))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).sub_const 1).const_mul 14).exp.const_add 1
  rw [show clarkPart2CounterFn = fun s ↦ 2 * (1 + Real.exp (14 * (s - 1)))⁻¹ from
    funext fun s ↦ by rw [clarkPart2CounterFn_apply, div_eq_mul_inv]]
  convert (hexp.inv (one_add_exp_pos t).ne').const_mul 2 using 1; ring
/-- Genuine-carrier counterexample to the unrepaired global-stability criterion with
`γ₂ = (1 - a^k) / (1 - a)`. -/
theorem clark_part2_counterexample :
    let f := clarkPart2CounterFn
    ContDiff ℝ 1 f ∧ (∀ t : ℝ, 0 < f t) ∧ StrictAnti f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ x : ℝ, f x = x ↔ x = 1) ∧
      clarkGamma 2 (9 / 10) < sInf (deriv f '' Set.Ici (0 : ℝ)) ∧
      (∀ t : ℝ, clarkGamma 2 (9 / 10) < deriv f t) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
        f y = clarkG3Paper 2 (9 / 10) f x → f x = clarkG3Paper 2 (9 / 10) f y → x = y) ∧
      (∀ xstar xhi : ℝ, xstar ∈ Set.Ici (0 : ℝ) → clarkG3Paper 2 (9 / 10) f xstar = 0 →
        xhi ∈ Set.Ici (0 : ℝ) → clarkG3Paper 2 (9 / 10) f xhi = f 0 →
        ∀ x ∈ Set.Ioc xstar xhi, ∀ y ∈ Set.Ioc xstar xhi,
          clarkG4Paper 2 (9 / 10) f x = y → clarkG4Paper 2 (9 / 10) f y = x → x = y) ∧
      ∃ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (clarkOp 2 (9 / 10) f) x ∧
        (∀ n : ℕ, 0 < x n) ∧ ¬ Tendsto x atTop (𝓝 1) := by
  intro f
  have hC1 : ContDiff ℝ 1 f := by
    rw [show f = fun t ↦ 2 / (1 + Real.exp (14 * (t - 1))) from clarkPart2CounterFn_def]
    exact contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))) fun t ↦ (one_add_exp_pos t).ne'
  have hpos : ∀ t : ℝ, 0 < f t := fun t ↦ div_pos two_pos (one_add_exp_pos t)
  have hanti : StrictAnti f := fun x y hxy ↦ div_lt_div_of_pos_left two_pos (one_add_exp_pos x)
    (by linarith [Real.exp_strictMono (by linarith : 14 * (x - 1) < 14 * (y - 1))])
  have hlim : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.div_atTop <|
    tendsto_const_nhds.add_atTop <| Real.tendsto_exp_atTop.comp <|
      Tendsto.const_mul_atTop (by norm_num) (tendsto_id.atTop_add tendsto_const_nhds)
  have hf1 : f 1 = 1 := by simp [f, clarkPart2CounterFn_apply]; norm_num
  have hderiv_ge (t : ℝ) : (-7 : ℝ) ≤ deriv f t := by
    rw [(hasDerivAt_clarkPart2CounterFn t).deriv, le_div_iff₀ (sq_pos_of_pos (one_add_exp_pos t))]
    nlinarith [sq_nonneg (1 - Real.exp (14 * (t - 1)))]
  have hderiv1 : deriv f 1 = -7 := by rw [(hasDerivAt_clarkPart2CounterFn 1).deriv]; norm_num
  have hγ_lt : clarkGamma 2 (9 / 10) < -7 := by rw [clarkGamma_def]; norm_num
  have hno2 : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      f y = clarkG3Paper 2 (9 / 10) f x → f x = clarkG3Paper 2 (9 / 10) f y → x = y := by
    intro x _ y _ hfy hfx
    rw [clarkG3Paper_apply, clarkG3Param_apply, clarkGamma2Paper_def] at hfy hfx
    norm_num at hfy hfx
    rcases lt_trichotomy x y with h | rfl | h <;> first | rfl | linarith [hanti h]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Dynamics.delayCompanion (clarkLinCoeffs 2 (9 / 10) (-7))
  have hchar : A.charpoly = Polynomial.X ^ 3 + Polynomial.C (-(9 / 10 : ℝ)) * Polynomial.X ^ 2 +
      Polynomial.C (0 : ℝ) * Polynomial.X + Polynomial.C (7 / 10 : ℝ) := by
    dsimp [A]; rw [charpoly_delayCompanion_clarkLinCoeffs (by omega) (9 / 10) (-7)]
    simp only [map_zero, zero_mul, add_zero, map_neg, neg_mul]; norm_num; ring
  have hnot_disk : ¬ A.charpoly.HasRootsInUnitDisk := by
    rw [hchar, Polynomial.hasRootsInUnitDisk_cubic_iff_minimal]; norm_num
  rw [Polynomial.hasRootsInUnitDisk_iff] at hnot_disk; push Not at hnot_disk
  obtain ⟨μ, hμ_root, hμ_ge⟩ := hnot_disk
  have hμ_gt : 1 < ‖μ‖ := lt_of_le_of_ne hμ_ge fun hnorm1 ↦ by
    have hpoly : μ ^ 3 - (9 / 10 : ℂ) * μ ^ 2 + (7 / 10 : ℂ) = 0 := by
      rw [hchar] at hμ_root; simp only [map_add, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Complex.coe_algebraMap] at hμ_root; push_cast at hμ_root
      linear_combination hμ_root
    have hnsq1 : Complex.normSq μ = 1 := by rw [← Complex.sq_norm, ← hnorm1]; norm_num
    have hre_im : μ.re ^ 2 + μ.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hnsq1
    have hnsq_eq := congrArg Complex.normSq
      (by linear_combination hpoly : μ ^ 2 * (μ - (9 / 10 : ℂ)) = -(7 / 10 : ℂ))
    rw [map_mul, map_pow, hnsq1, one_pow, one_mul, Complex.normSq_neg,
      show Complex.normSq (μ - (9 / 10 : ℂ)) = (μ.re - 9 / 10) ^ 2 + μ.im ^ 2 by
        simp [Complex.normSq_apply, sq],
      show Complex.normSq (7 / 10 : ℂ) = 49 / 100 by simp; norm_num] at hnsq_eq
    have hre2 : (μ ^ 2).re = μ.re ^ 2 - μ.im ^ 2 := by simp [sq, Complex.mul_re]
    have hre3 : (μ ^ 3).re = μ.re ^ 3 - 3 * μ.re * μ.im ^ 2 := by
      rw [pow_succ, Complex.mul_re, hre2,
        show (μ ^ 2).im = 2 * μ.re * μ.im by simp [sq, Complex.mul_im]; ring]; ring
    have hre_poly := congrArg Complex.re hpoly
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.zero_re,
      show (9 / 10 : ℂ).re = 9 / 10 by norm_num, show (9 / 10 : ℂ).im = 0 by norm_num,
      show (7 / 10 : ℂ).re = 7 / 10 by norm_num, zero_mul, sub_zero, hre2, hre3] at hre_poly
    nlinarith [show μ.re = 11 / 15 by nlinarith]
  let G := Dynamics.delayStepMap (clarkOp 2 (9 / 10) f)
  let U : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioi (0 : ℝ)
  let W : Set (Fin 3 → ℝ) := {v | 0 < v 1} ∩ ({v | 0 < v 2} ∩
    ({v | 0 < 10 * v 0 - 9 * v 1} ∩ {v | 10 * v 0 - 9 * v 1 < f 0}))
  let Ginv : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun v ↦ ![v 1, v 2, 1 + Real.log (2 / (10 * v 0 - 9 * v 1) - 1) / 14]
  have hstep_pos (u : Fin 3 → ℝ) (hu : u ∈ U) : 0 < clarkOp 2 (9 / 10) f u := by
    have h0 : 0 < u 0 := hu 0 trivial; rw [clarkOp_apply]; nlinarith [hpos (u (Fin.last 2))]
  have hG_C1 : ContDiff ℝ 1 G := contDiff_pi.mpr fun i ↦ by
    have hproj (j : Fin 3) : ContDiff ℝ 1 (fun v : Fin 3 → ℝ ↦ v j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).contDiff
    fin_cases i
    · change ContDiff ℝ 1 (clarkOp 2 (9 / 10) f); rw [clarkOp_def]
      exact (contDiff_const.mul (hproj 0)).add (contDiff_const.mul (hC1.comp (hproj 2)))
    · exact hproj 0
    · exact hproj 1
  have hlin_cont : Continuous (fun v : Fin 3 → ℝ ↦ 10 * v 0 - 9 * v 1) :=
    (continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))
  have hW_open : IsOpen W := (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      ((isOpen_lt continuous_const hlin_cont).inter (isOpen_lt hlin_cont continuous_const)))
  have hW_arg_gt (v : Fin 3 → ℝ) (hv : v ∈ W) : Real.exp (-14) < 2 / (10 * v 0 - 9 * v 1) - 1 := by
    have h2 := (lt_div_iff₀ (by positivity : 0 < 1 + Real.exp (-14))).mp
      (by simpa [f, clarkPart2CounterFn_apply] using (hv.2.2.2 : 10 * v 0 - 9 * v 1 < f 0))
    have h3 : 1 + Real.exp (-14) < 2 / (10 * v 0 - 9 * v 1) :=
      (lt_div_iff₀ (hv.2.2.1 : 0 < 10 * v 0 - 9 * v 1)).mpr (by linarith)
    linarith
  have hGinv_cont : ContinuousOn Ginv W := continuousOn_pi.mpr fun i ↦ by
    fin_cases i; · exact (continuous_apply 1).continuousOn
    · exact (continuous_apply 2).continuousOn
    · exact continuousOn_const.add ((ContinuousOn.log ((ContinuousOn.div (s := W)
        continuousOn_const hlin_cont.continuousOn fun v hv ↦
          (hv.2.2.1 : 0 < 10 * v 0 - 9 * v 1).ne').sub continuousOn_const) fun v hv ↦
        (lt_trans (Real.exp_pos (-14)) (hW_arg_gt v hv)).ne').div_const 14)
  have hopenU : ∀ s ⊆ U, IsOpen s → IsOpen (G '' s) := fun s hsU hs_open ↦ by
    rw [show G '' s = W ∩ Ginv ⁻¹' s by
      ext v; constructor
      · rintro ⟨u, hu, rfl⟩; have huU := hsU hu
        have hlin : 10 * G u 0 - 9 * G u 1 = f (u 2) := by
          change 10 * ((9 / 10 : ℝ) * u 0 + (1 - 9 / 10) * f (u 2)) - 9 * u 0 = f (u 2); ring
        have hback : Ginv (G u) = u := by
          ext i; fin_cases i <;> try rfl
          change 1 + Real.log (2 / (10 * G u 0 - 9 * G u 1) - 1) / 14 = u 2
          rw [hlin, show 2 / f (u 2) - 1 = Real.exp (14 * (u 2 - 1)) by
            dsimp [f]; rw [clarkPart2CounterFn_apply]
            field_simp [(one_add_exp_pos (u 2)).ne']; ring, Real.log_exp]; ring
        exact ⟨⟨huU 0 trivial, huU 1 trivial,
          show 0 < 10 * G u 0 - 9 * G u 1 by rw [hlin]; exact hpos (u 2),
          show 10 * G u 0 - 9 * G u 1 < f 0 by rw [hlin]; exact hanti (huU 2 trivial)⟩,
          by simpa [hback] using hu⟩
      · rintro ⟨hvW, hvS⟩; refine ⟨Ginv v, hvS, ?_⟩; ext i; fin_cases i <;> try rfl
        change (9 / 10 : ℝ) * v 1 +
          (1 - 9 / 10) * f (1 + Real.log (2 / (10 * v 0 - 9 * v 1) - 1) / 14) = v 0
        have hy0 : 0 < 10 * v 0 - 9 * v 1 := hvW.2.2.1
        rw [show f (1 + Real.log (2 / (10 * v 0 - 9 * v 1) - 1) / 14) = 10 * v 0 - 9 * v 1 by
          dsimp [f]; rw [clarkPart2CounterFn_apply,
            show 14 * (1 + Real.log (2 / (10 * v 0 - 9 * v 1) - 1) / 14 - 1) =
              Real.log (2 / (10 * v 0 - 9 * v 1) - 1) by ring,
            Real.exp_log (lt_trans (Real.exp_pos (-14)) (hW_arg_gt v hvW))]
          field_simp [hy0.ne']; ring]; ring]
    exact hGinv_cont.isOpen_inter_preimage hW_open hs_open
  have hderivG : HasFDerivAt G (Matrix.toLin' A).toContinuousLinearMap (fun _ ↦ 1) := by
    have h := Dynamics.hasFDerivAt_delayStepMap (differentiableAt_clarkOp (k := 2) (a := 9 / 10)
      (u := fun _ ↦ 1) (hC1.differentiable one_ne_zero 1))
    rwa [delayGrad_clarkOp (by omega) (hC1.differentiable one_ne_zero 1), hderiv1] at h
  obtain ⟨u₀, hu₀U, hu₀_not⟩ := not_globallyAttracting_of_isOpenMap_of_exists_norm_gt_one
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi) (fun _ _ ↦ zero_lt_one)
    (fun u hu i _ ↦ by
      fin_cases i <;> first | exact hstep_pos u hu | exact hu 0 trivial | exact hu 1 trivial)
    hG_C1.continuous.continuousOn hopenU hG_C1.contDiffAt hderivG
    ⟨μ, (Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly A μ).mpr hμ_root, hμ_gt⟩
  let x := Dynamics.lagDelayOrbit (clarkOp 2 (9 / 10) f) u₀
  have hx_sol := Dynamics.isLagDelaySolution_lagDelayOrbit (clarkOp 2 (9 / 10) f) u₀
  exact ⟨hC1, hpos, hanti, hlim, fun z ↦ ⟨fun h ↦ by
      rcases lt_trichotomy z 1 with h' | rfl | h' <;> first | rfl | linarith [hanti h'],
      fun h ↦ h ▸ hf1⟩,
    hγ_lt.trans_le (le_csInf ⟨deriv f 1, 1, by norm_num, rfl⟩ fun _ ⟨t, _, ht⟩ ↦ ht ▸ hderiv_ge t),
    fun t ↦ hγ_lt.trans_le (hderiv_ge t), hno2,
    fun xstar xhi hxstar hxeq hxhi hhieq p hp q hq hpq hqp ↦ by
      have hsys := ((clarkG4Param_props
        (one_lt_clarkGamma2Paper (k := 2) le_rfl (by norm_num) (by norm_num))
        hC1.continuous.continuousOn (hanti.strictAntiOn _) (fun t _ ↦ hpos t) hlim
        (by norm_num : (1 : ℝ) ∈ Set.Ici 0) hf1 hxstar hxeq hxhi hhieq).2.2.2.2
        p (le_trans hxstar hp.1.le) q (le_trans hxstar hq.1.le)).mpr ⟨hp, hq, hpq, hqp⟩
      exact hno2 p (le_trans hxstar hp.1.le) q (le_trans hxstar hq.1.le) hsys.1 hsys.2,
    x, hx_sol, fun n ↦ Dynamics.lagDelayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ)) hstep_pos
      (fun i ↦ hu₀U i trivial) n, fun hlim_x ↦ hu₀_not (tendsto_pi_nhds.mpr fun j ↦ by
      have hwin := Dynamics.iterate_delayStepMap_window_of_rec (F₀ := clarkOp 2 (9 / 10) f) (x := x)
        (fun n ↦ by simpa only [Nat.add_sub_cancel] using hx_sol n)
      have hinit_eq : (fun i : Fin 3 ↦ x (0 + (2 - i.1))) = u₀ := by
        ext i; simpa [x] using Dynamics.lagDelayOrbit_sub (clarkOp 2 (9 / 10) f) u₀ i
      exact ((tendsto_add_atTop_iff_nat (2 - j.1)).mpr hlim_x).congr fun n ↦ by
        have hn := congr_fun (hwin n 0) j; rw [hinit_eq] at hn; simpa [G] using hn.symm)⟩
private lemma delayExpand_clarkOp_tauLower {k : ℕ} (a : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    Dynamics.delayExpand (clarkOp k a f) k
        (Dynamics.tauLowerVertex (fun i : Fin (k + 1) ↦ decide (i.1 = 0)) x y) =
      a ^ (k + 1) * x + (1 - a) * f x + (a - a ^ (k + 1)) * f y := by
  rw [delayExpand_clarkOp_k]; simp [Dynamics.tauLowerVertex_apply, sum_fin_pow_succ_mul]
private lemma delayExpand_clarkOp_tauLower_sub {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (f : ℝ → ℝ) (x y : ℝ) :
    Dynamics.delayExpand (clarkOp k a f) k
        (Dynamics.tauLowerVertex (fun i : Fin (k + 1) ↦ decide (i.1 = 0)) x y) - x =
      (a - a ^ (k + 1)) * (f y - clarkG3True k a f x) := by
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hak : a - a ^ (k + 1) ≠ 0 := (a_sub_pow_pos hk ha0 ha1).ne'
  rw [delayExpand_clarkOp_tauLower, clarkG3True_apply, clarkG3Param_apply, clarkGamma2True_def,
    show (1 - a ^ (k + 1)) / (1 - a) - 1 = (a - a ^ (k + 1)) / (1 - a) by field_simp [h1a]; ring]
  field_simp [h1a, hak]; ring
/-- Lower feasible-region inequality equivalence with the exact constant `clarkGamma2True`. -/
theorem lt_delayExpand_clarkOp_tauLower_iff {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (f : ℝ → ℝ) (x y : ℝ) :
    x < Dynamics.delayExpand (clarkOp k a f) k
        (Dynamics.tauLowerVertex (fun i : Fin (k + 1) ↦ decide (i.1 = 0)) x y) ↔
      clarkG3True k a f x < f y := by
  rw [← sub_pos, delayExpand_clarkOp_tauLower_sub hk ha0 ha1,
    mul_pos_iff_of_pos_left (a_sub_pow_pos hk ha0 ha1), sub_pos]
/-- Upper feasible-region inequality equivalence with the exact constant `clarkGamma2True`. -/
theorem delayExpand_clarkOp_tauUpper_lt_iff {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (f : ℝ → ℝ) (x y : ℝ) :
    Dynamics.delayExpand (clarkOp k a f) k
        (Dynamics.tauUpperVertex (fun i : Fin (k + 1) ↦ decide (i.1 = 0)) x y) < y ↔
      f x < clarkG3True k a f y := by
  have hpos := a_sub_pow_pos hk ha0 ha1
  rw [Dynamics.tauUpperVertex_eq_swap, ← sub_neg, delayExpand_clarkOp_tauLower_sub hk ha0 ha1]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩
/-- Sharp repaired global stability on `[0, ∞)` using `γ̃₂ = (1 - a^{k+1}) / (1 - a)` (`k ≥ 1`). -/
theorem clark_globalAttractor_part2_repaired {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {f : ℝ → ℝ} {xbar : ℝ}
    (hf_diff : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t) (hf_anti : StrictAntiOn f (Set.Ici (0 : ℝ)))
    (hxbar_mem : xbar ∈ Set.Ici (0 : ℝ)) (hfix : f xbar = xbar)
    (hderiv_ge : ∀ t ∈ Set.Ici (0 : ℝ), clarkGamma k a ≤ deriv f t)
    (hno2 : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ),
      f y = clarkG3True k a f x → f x = clarkG3True k a f y → x = y)
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution (clarkOp k a f) x) (hinit : ∀ j ≤ k, 0 ≤ x j) :
    (∀ n : ℕ, 0 ≤ x n) ∧ Tendsto x atTop (𝓝 xbar) := by
  let τ : Fin (k + 1) → Bool := fun i ↦ decide (i.1 = 0)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1ak : 0 < 1 - a ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have hak_pos := a_sub_pow_pos hk ha0 ha1
  have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
    fun t ht ↦ (hf_diff t ht).continuousAt.continuousWithinAt
  have h0_mono : MonotoneOn (fun t : ℝ ↦ a ^ (k + 1) * t + (1 - a) * f t) (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hf_cont))
      (fun t ht ↦ (hasDerivAt_clarkFirstCoord (k := k) a
        (hf_diff t (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hasDerivAt_clarkFirstCoord (k := k) a (hf_diff t (interior_subset ht))).deriv]
      have hmul := mul_le_mul_of_nonneg_left
        (clarkGamma_def k a ▸ hderiv_ge t (interior_subset ht)) h1a.le
      rw [mul_neg, mul_div_cancel₀ _ h1a.ne'] at hmul; linarith
  refine globalAttractor_of_tauMonotone_delayExpand (τ := τ) (m := k) Set.ordConnected_Ici
    (fun u hu ↦ by
      change 0 ≤ a * u 0 + (1 - a) * f (u (Fin.last k))
      have h0 : 0 ≤ u 0 := hu 0 trivial; have hf0 := (hf_pos _ (hu (Fin.last k) trivial)).le
      nlinarith) (continuousOn_delayExpand_clarkOp a hf_cont) ?_ ?_ ?_ ?_ hx hinit
  · intro u hu v hv hle
    rw [Dynamics.orthantLE_iff_ite] at hle; rw [delayExpand_clarkOp_k, delayExpand_clarkOp_k]
    have h0 := h0_mono (hu 0 trivial) (hv 0 trivial) (by simpa [τ] using hle 0)
    have hsum : ∑ j : Fin k, a ^ (j.1 + 1) * f (u j.succ) ≤
        ∑ j : Fin k, a ^ (j.1 + 1) * f (v j.succ) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hf_anti.antitoneOn (hv j.succ trivial) (hu j.succ trivial) (by simpa [τ] using hle j.succ))
        (pow_nonneg ha0.le (j.1 + 1))
    nlinarith
  · intro y hy hfy
    rw [Dynamics.isScalarFixedPt_iff, delayExpand_clarkOp_diag ha0 ha1, clarkG2_eq ha0 ha1] at hfy
    have hfy' : f y = y := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : (1 - a ^ (k + 1)) * (f y - y) = 0)).resolve_left h1ak.ne')
    rcases lt_trichotomy y xbar with h | rfl | h <;>
      first | rfl | linarith [hf_anti hy hxbar_mem h] | linarith [hf_anti hxbar_mem hy h]
  · rw [Dynamics.hasNoPseudoFixedPtsOn_iff_eq]; intro p hp q hq hp_eq hq_eq
    have hsub (u v : ℝ)
        (h : Dynamics.delayExpand (clarkOp k a f) k (Dynamics.tauLowerVertex τ u v) = u) :
        f v = clarkG3True k a f u := sub_eq_zero.mp ((mul_eq_zero.mp (by
      rw [← delayExpand_clarkOp_tauLower_sub hk ha0 ha1, h, sub_self])).resolve_left hak_pos.ne')
    exact hno2 p hp q hq (hsub p q hp_eq)
      (hsub q p (by rwa [Dynamics.tauUpperVertex_eq_swap] at hq_eq))
  · intro X₀ hX₀
    let u_max := Finset.univ.sup' Finset.univ_nonempty X₀
    have hu_nn : 0 ≤ u_max := (hX₀ 0).trans (Finset.le_sup' X₀ (Finset.mem_univ 0))
    let b := max u_max (f 0) + 1
    have hb_nn : 0 ≤ b := by dsimp [b]; linarith [le_max_left u_max (f 0)]
    exact ⟨0, b, le_rfl, hb_nn, hb_nn,
      by rw [delayExpand_clarkOp_tauLower, mul_zero, zero_add]
         nlinarith [hf_pos 0 le_rfl, hf_pos b hb_nn],
      by rw [Dynamics.tauUpperVertex_eq_swap, delayExpand_clarkOp_tauLower]
         nlinarith [hf_anti.antitoneOn le_rfl hb_nn hb_nn, le_max_right u_max (f 0)],
      Dynamics.orthantLE_tauLowerVertex_iff.mpr fun i ↦
        ⟨hX₀ i, (Finset.le_sup' X₀ (Finset.mem_univ i)).trans
          (by dsimp [b]; linarith [le_max_left u_max (f 0)])⟩⟩
/-- Repaired global stability stated via non-existence of 2-cycles for `clarkG4True`. -/
theorem clark_globalAttractor_part2_repaired_of_no_g4_twoCycle {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {f : ℝ → ℝ} {xbar xstar xhi : ℝ}
    (hf_diff : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < f t)
    (hf_anti : StrictAntiOn f (Set.Ici (0 : ℝ))) (hf_lim : Tendsto f atTop (𝓝 0))
    (hxbar_mem : xbar ∈ Set.Ici (0 : ℝ)) (hfix : f xbar = xbar)
    (hxstar_mem : xstar ∈ Set.Ici (0 : ℝ)) (hxstar_eq : clarkG3True k a f xstar = 0)
    (hxhi_mem : xhi ∈ Set.Ici (0 : ℝ)) (hxhi_eq : clarkG3True k a f xhi = f 0)
    (hderiv_ge : ∀ t ∈ Set.Ici (0 : ℝ), clarkGamma k a ≤ deriv f t)
    (hno2_g4 : ∀ x ∈ Set.Ioc xstar xhi, ∀ y ∈ Set.Ioc xstar xhi,
      clarkG4True k a f x = y → clarkG4True k a f y = x → x = y)
    {x : ℕ → ℝ} (hx : Dynamics.IsLagDelaySolution (clarkOp k a f) x) (hinit : ∀ j ≤ k, 0 ≤ x j) :
    (∀ n : ℕ, 0 ≤ x n) ∧ Tendsto x atTop (𝓝 xbar) :=
  clark_globalAttractor_part2_repaired hk ha0 ha1 hf_diff hf_pos hf_anti hxbar_mem hfix hderiv_ge
    (fun u hu v hv hfv hfu ↦ by
      obtain ⟨hu_ioc, hv_ioc, hgu, hgv⟩ := ((clarkG4Param_props (one_lt_clarkGamma2True hk ha0 ha1)
        (fun t ht ↦ (hf_diff t ht).continuousAt.continuousWithinAt) hf_anti hf_pos hf_lim
        hxbar_mem hfix hxstar_mem hxstar_eq hxhi_mem hxhi_eq).2.2.2.2 u hu v hv).mp ⟨hfv, hfu⟩
      exact hno2_g4 u hu_ioc v hv_ioc hgu hgv) hx hinit
end ClarkGlobalPart2

/-! ### 6. Beverton-Holt Recruitment Model, Parameter Discrepancy, and Corrected Witness -/
section ClarkExample58
/-- Beverton-Holt decreasing recruitment function `f(t) = b / (1 + t)`. -/
noncomputable def clarkBevertonHolt (b t : ℝ) : ℝ := b / (1 + t)
/-- Definitional formula for `clarkBevertonHolt`. -/
theorem clarkBevertonHolt_def (b : ℝ) : clarkBevertonHolt b = fun t ↦ b / (1 + t) := by rfl
/-- Evaluation lemma for `clarkBevertonHolt`. -/
@[simp, grind =] theorem clarkBevertonHolt_apply (b t : ℝ) :
    clarkBevertonHolt b t = b / (1 + t) := by rfl
private lemma hasDerivAt_clarkBevertonHolt (b : ℝ) {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (clarkBevertonHolt b) (-b / (1 + t) ^ 2) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  rw [show clarkBevertonHolt b = fun s ↦ b * (1 + s)⁻¹ from
    funext fun s ↦ by rw [clarkBevertonHolt_apply, div_eq_mul_inv]]
  convert (hlin.inv ht).const_mul b using 1; ring
/-- Algebraic identities for `b = 2, k = 3, a = 7/10` with the paper's `γ₂ = 219 / 100`. -/
theorem ex58_paper_identities :
    clarkGamma2Paper 3 (7 / 10) = 219 / 100 ∧
      (∀ x : ℝ, clarkG3Paper 3 (7 / 10) (clarkBevertonHolt 2) x =
        219 / 119 * x - 200 / (119 * (x + 1))) ∧
      (∀ x : ℝ, 0 ≤ x → 0 < clarkG3Paper 3 (7 / 10) (clarkBevertonHolt 2) x →
        clarkG3Paper 3 (7 / 10) (clarkBevertonHolt 2) x ≤ 2 →
        clarkG4Paper 3 (7 / 10) (clarkBevertonHolt 2) x =
          (438 + 19 * x - 219 * x ^ 2) / (219 * x ^ 2 + 219 * x - 200)) := by
  have hγ : clarkGamma2Paper 3 (7 / 10) = 219 / 100 := by rw [clarkGamma2Paper_def]; norm_num
  have hg3 (x : ℝ) : clarkG3Paper 3 (7 / 10) (clarkBevertonHolt 2) x =
      219 / 119 * x - 200 / (119 * (x + 1)) := by
    rw [clarkG3Paper_apply, clarkG3Param_apply, hγ, clarkBevertonHolt_apply]
    by_cases h1x : x + 1 = 0
    · rw [show 1 + x = 0 by linarith, h1x, div_zero, mul_zero, div_zero]; ring
    · field_simp [h1x, show 1 + x ≠ 0 by intro h; exact h1x (by linarith)]; ring
  refine ⟨hγ, hg3, fun x hx hpos hle ↦ ?_⟩
  set z := clarkG3Paper 3 (7 / 10) (clarkBevertonHolt 2) x; have h1x : 1 + x ≠ 0 := by linarith
  have hz_eq : z = (219 * x ^ 2 + 219 * x - 200) / (119 * (1 + x)) := by
    dsimp [z]; rw [hg3]; field_simp [h1x]; ring
  have hden_pos : 0 < 219 * x ^ 2 + 219 * x - 200 := by
    have := mul_pos hpos (show (0 : ℝ) < 119 * (1 + x) by linarith)
    rwa [hz_eq, div_mul_cancel₀ _ (by linarith : 119 * (1 + x) ≠ 0)] at this
  let y := (438 + 19 * x - 219 * x ^ 2) / (219 * x ^ 2 + 219 * x - 200)
  have hy_nn : y ∈ Set.Ici (0 : ℝ) := div_nonneg (by
    have := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 119 * (1 + x))
    rw [hz_eq, div_mul_cancel₀ _ (by linarith : 119 * (1 + x) ≠ 0)] at this; linarith) hden_pos.le
  have hfy : clarkBevertonHolt 2 y = z := by
    rw [clarkBevertonHolt_apply, hz_eq]; dsimp [y]
    rw [one_add_div hden_pos.ne', show 219 * x ^ 2 + 219 * x - 200 + (438 + 19 * x - 219 * x ^ 2) =
      238 * (1 + x) by ring]; field_simp [hden_pos.ne', h1x]; ring
  have hinj : Set.InjOn (clarkBevertonHolt 2) (Set.Ici (0 : ℝ)) := fun u hu v hv huv ↦ by
    rw [clarkBevertonHolt_apply, clarkBevertonHolt_apply] at huv
    field_simp [show 1 + u ≠ 0 by linarith [Set.mem_Ici.mp hu],
      show 1 + v ≠ 0 by linarith [Set.mem_Ici.mp hv]] at huv; linarith
  exact hinj (Function.invFunOn_mem ⟨y, hy_nn, hfy⟩) hy_nn
    ((Function.invFunOn_eq ⟨y, hy_nn, hfy⟩).trans hfy.symm)
/-- Parameter discrepancy at `b = 2, k = 3, a = 7/10` (`-γ < 2`, `F₃' < 0` at `0`, `γ̃₂ ≠ γ₂`). -/
theorem ex58_parameter_violation :
    -clarkGamma 3 (7 / 10) = 2401 / 3000 ∧ ¬ ((2 : ℝ) < -clarkGamma 3 (7 / 10)) ∧
      deriv (clarkBevertonHolt 2) 0 = -2 ∧
      (7 / 10 : ℝ) ^ 4 + (1 - 7 / 10) * deriv (clarkBevertonHolt 2) 0 = -(3599 / 10000) ∧
      clarkGamma2True 3 (7 / 10) = 2533 / 1000 ∧
      clarkGamma2True 3 (7 / 10) ≠ clarkGamma2Paper 3 (7 / 10) := by
  have hd0 : deriv (clarkBevertonHolt 2) 0 = -2 := by
    rw [(hasDerivAt_clarkBevertonHolt 2 (by norm_num)).deriv]; norm_num
  exact ⟨by rw [clarkGamma_def]; norm_num, by rw [clarkGamma_def]; norm_num, hd0,
    by rw [hd0]; norm_num, by rw [clarkGamma2True_def]; norm_num,
    by rw [clarkGamma2True_def, clarkGamma2Paper_def]; norm_num⟩
/-- Corrected Beverton-Holt witness (`b = 1/2, k = 3, a = 7/10`) converging globally. -/
theorem ex58_corrected_globalAttractor :
    let f := clarkBevertonHolt (1 / 2)
    let xbar := (Real.sqrt 3 - 1) / 2
    (1 / 2 : ℝ) < -clarkGamma 3 (7 / 10) ∧ 0 < xbar ∧ f xbar = xbar ∧
      ∀ x : ℕ → ℝ, Dynamics.IsLagDelaySolution (clarkOp 3 (7 / 10) f) x →
        (∀ j ≤ 3, 0 ≤ x j) → (∀ n : ℕ, 0 ≤ x n) ∧ Tendsto x atTop (𝓝 xbar) := by
  intro f xbar
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxbar_pos : 0 < xbar := by dsimp [xbar]; nlinarith [Real.sqrt_nonneg 3]
  have hfix : f xbar = xbar := by
    dsimp [f, xbar]; rw [clarkBevertonHolt_apply, div_eq_iff (by linarith [Real.sqrt_nonneg 3])]
    nlinarith
  exact ⟨by rw [clarkGamma_def]; norm_num, hxbar_pos, hfix, fun x hx hinit ↦
    clark_globalAttractor_part2_repaired (by omega) (by norm_num) (by norm_num)
      (fun t ht ↦ (hasDerivAt_clarkBevertonHolt (1 / 2)
        (by linarith [Set.mem_Ici.mp ht])).differentiableAt)
      (fun t ht ↦ div_pos (by norm_num) (by linarith [Set.mem_Ici.mp ht]))
      (fun u hu v hv huv ↦ div_lt_div_of_pos_left (by norm_num)
        (by linarith [Set.mem_Ici.mp hu]) (by linarith))
      hxbar_pos.le hfix (fun t ht ↦ by
        have h1t : (1 : ℝ) ≤ 1 + t := by linarith [Set.mem_Ici.mp ht]
        rw [(hasDerivAt_clarkBevertonHolt (1 / 2) (by linarith)).deriv, clarkGamma_def]
        have : -(1 / 2 : ℝ) ≤ -(1 / 2) / (1 + t) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith [show -(7 / 10 : ℝ) ^ 4 / (1 - 7 / 10) < -(1 / 2) by norm_num])
      (fun u hu v hv hfv hfu ↦ by
        rw [clarkG3True_apply, clarkG3Param_apply, clarkGamma2True_def] at hfv hfu
        norm_num at hfv hfu
        have h1u : 1 + u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
        have h1v : 1 + v ≠ 0 := by linarith [Set.mem_Ici.mp hv]
        have hfdiff : f v - f u = (1 / 2 : ℝ) * (u - v) / ((1 + u) * (1 + v)) := by
          dsimp [f]; rw [clarkBevertonHolt_apply, clarkBevertonHolt_apply]
          field_simp [h1u, h1v]; ring
        have hrel : (533 / 1000 : ℝ) * (f v - f u) = (2533 / 1000 : ℝ) * (u - v) := by
          dsimp [f] at hfv hfu ⊢; simp only [clarkBevertonHolt_apply]; linarith
        rw [hfdiff] at hrel; have hmul := congrArg (· * ((1 + u) * (1 + v))) hrel
        field_simp [h1u, h1v] at hmul
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
          (u - v) * (5066 * ((1 + u) * (1 + v)) - 533) = 0)).resolve_right
          (by nlinarith [Set.mem_Ici.mp hu, Set.mem_Ici.mp hv]))) hx hinit⟩
end ClarkExample58

end Papers.arxiv_2505_11372
