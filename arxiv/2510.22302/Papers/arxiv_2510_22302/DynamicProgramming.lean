module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22302.RootBranches
public import Papers.arxiv_2510_22302.InitialConditions

/-!
# Section 3.4 Computable Dynamic Programming Enumeration (Theorem 2)

Formalizes the computable dynamic-programming enumeration (`dpCount`) and Theorem 2
(`\label{theorem_2}`, lines 531–534) of Naveed Ahmed Azam and Seemab Hayat, *"Enumeration of
Tree-like Multigraphs with a Given Number of Vertices, Self-loops and Multiple Edges"*
(`arXiv:2510.22302v1`), in `namespace Papers.arxiv_2510_22302` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `StepAggregation`: computable aggregation `stepEqEqEqLe`–`stepLeLeLeLe` and count identities.
- `DynamicProgramming`: `dpCountEqEqEqEq`–`dpCountLeLeLeLe`, `dpCount`, `count_eq_dpCount`, and
  `theorem2_count_eq_dpCount`.
- `Evaluations`: closed forms for $n = 1, 2$ and concrete DP checks at $(3, 0, 0)$ and
  $(2, 1, 1)$.
-/

public section

namespace Papers.arxiv_2510_22302
open SimpleGraph
namespace RootedTreeMultigraph

/-! ### 1. Computable Cumulative Aggregation Steps -/

section StepAggregation

/-- When `n ≤ f`, `countEqLeLeLe`, `countEqEqLeLe`, `countEqEqEqLe`, and `countEqEqEqEq`
vanish (Lemma 4(vi), line 506). -/
theorem countEqLeLeLe_eq_zero_of_le {n s m f g h k : ℕ} (hfn : n ≤ f) :
    countEqLeLeLe n s m f g h k = 0 := (lemma4_vi hfn).2.2.2
theorem countEqEqLeLe_eq_zero_of_le {n s m f g h k : ℕ} (hfn : n ≤ f) :
    countEqEqLeLe n s m f g h k = 0 := (lemma4_vi hfn).2.2.1
theorem countEqEqEqLe_eq_zero_of_le {n s m f g h k : ℕ} (hfn : n ≤ f) :
    countEqEqEqLe n s m f g h k = 0 := (lemma4_vi hfn).2.1
theorem countEqEqEqEq_eq_zero_of_le {n s m f g h k : ℕ} (hfn : n ≤ f) :
    countEqEqEqEq n s m f g h k = 0 := (lemma4_vi hfn).1

/-- Lemma 3(vii)–(viii) aggregation step for $p(n, s, m, f_{=}, g_{=}, h_{=}, k_{\le})$. -/
def stepEqEqEqLe (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g h : ℕ) : ℕ → ℕ
  | 0 => eqFn s m f g h 0
  | k + 1 => stepEqEqEqLe eqFn s m f g h k + eqFn s m f g h (k + 1)
@[simp] theorem stepEqEqEqLe_zero (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g h : ℕ) :
    stepEqEqEqLe eqFn s m f g h 0 = eqFn s m f g h 0 := by rw [stepEqEqEqLe.eq_1]
@[simp] theorem stepEqEqEqLe_succ (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g h k : ℕ) :
    stepEqEqEqLe eqFn s m f g h (k + 1) =
      stepEqEqEqLe eqFn s m f g h k + eqFn s m f g h (k + 1) := by rw [stepEqEqEqLe.eq_2]

/-- Lemma 3(v)–(vi) aggregation step for $p(n, s, m, f_{=}, g_{=}, h_{\le}, k_{\le})$. -/
def stepEqEqLeLe (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g : ℕ) : ℕ → ℕ → ℕ
  | 0, k => stepEqEqEqLe eqFn s m f g 0 k
  | h + 1, k => stepEqEqLeLe eqFn s m f g h k + stepEqEqEqLe eqFn s m f g (h + 1) k
@[simp] theorem stepEqEqLeLe_zero (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g k : ℕ) :
    stepEqEqLeLe eqFn s m f g 0 k = stepEqEqEqLe eqFn s m f g 0 k := by rw [stepEqEqLeLe.eq_1]
@[simp] theorem stepEqEqLeLe_succ (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g h k : ℕ) :
    stepEqEqLeLe eqFn s m f g (h + 1) k =
      stepEqEqLeLe eqFn s m f g h k + stepEqEqEqLe eqFn s m f g (h + 1) k := by
  rw [stepEqEqLeLe.eq_2]

/-- Lemma 3(iii)–(iv) aggregation step for $p(n, s, m, f_{=}, g_{\le}, h_{\le}, k_{\le})$. -/
def stepEqLeLeLe (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, h, k => stepEqEqLeLe eqFn s m f 0 h k
  | g + 1, h, k => stepEqLeLeLe eqFn s m f g h k + stepEqEqLeLe eqFn s m f (g + 1) h k
@[simp] theorem stepEqLeLeLe_zero (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f h k : ℕ) :
    stepEqLeLeLe eqFn s m f 0 h k = stepEqEqLeLe eqFn s m f 0 h k := by rw [stepEqLeLeLe.eq_1]
@[simp] theorem stepEqLeLeLe_succ (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g h k : ℕ) :
    stepEqLeLeLe eqFn s m f (g + 1) h k =
      stepEqLeLeLe eqFn s m f g h k + stepEqEqLeLe eqFn s m f (g + 1) h k := by
  rw [stepEqLeLeLe.eq_2]

/-- Lemma 3(i)–(ii) aggregation step for $p(n, s, m, f_{\le}, g_{\le}, h_{\le}, k_{\le})$. -/
def stepLeLeLeLe (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, g, h, k => stepEqLeLeLe eqFn s m 0 g h k
  | f + 1, g, h, k => stepLeLeLeLe eqFn s m f g h k + stepEqLeLeLe eqFn s m (f + 1) g h k
@[simp] theorem stepLeLeLeLe_zero (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m g h k : ℕ) :
    stepLeLeLeLe eqFn s m 0 g h k = stepEqLeLeLe eqFn s m 0 g h k := by rw [stepLeLeLeLe.eq_1]
@[simp] theorem stepLeLeLeLe_succ (eqFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (s m f g h k : ℕ) :
    stepLeLeLeLe eqFn s m (f + 1) g h k =
      stepLeLeLeLe eqFn s m f g h k + stepEqLeLeLe eqFn s m (f + 1) g h k := by
  rw [stepLeLeLeLe.eq_2]

/-- `stepEqEqEqLe` applied to `countEqEqEqEq n` equals `countEqEqEqLe n`. -/
theorem stepEqEqEqLe_countEqEqEqEq (n s m f g h k : ℕ) :
    stepEqEqEqLe (countEqEqEqEq n) s m f g h k = countEqEqEqLe n s m f g h k := by
  induction k with
  | zero => exact (countEqEqEqLe_zero n s m f g h).symm
  | succ k ih =>
    rw [stepEqEqEqLe_succ, ih, countEqEqEqLe_pos (k := k + 1) (by omega), Nat.add_sub_cancel]
/-- `stepEqEqLeLe` applied to `countEqEqEqEq n` equals `countEqEqLeLe n`. -/
theorem stepEqEqLeLe_countEqEqEqEq (n s m f g h k : ℕ) :
    stepEqEqLeLe (countEqEqEqEq n) s m f g h k = countEqEqLeLe n s m f g h k := by
  induction h with
  | zero => rw [stepEqEqLeLe_zero, stepEqEqEqLe_countEqEqEqEq, countEqEqLeLe_zero]
  | succ h ih =>
    rw [stepEqEqLeLe_succ, ih, stepEqEqEqLe_countEqEqEqEq,
      countEqEqLeLe_pos (h := h + 1) (by omega), Nat.add_sub_cancel]
/-- `stepEqLeLeLe` applied to `countEqEqEqEq n` equals `countEqLeLeLe n`. -/
theorem stepEqLeLeLe_countEqEqEqEq (n s m f g h k : ℕ) :
    stepEqLeLeLe (countEqEqEqEq n) s m f g h k = countEqLeLeLe n s m f g h k := by
  induction g with
  | zero => rw [stepEqLeLeLe_zero, stepEqEqLeLe_countEqEqEqEq, countEqLeLeLe_zero]
  | succ g ih =>
    rw [stepEqLeLeLe_succ, ih, stepEqEqLeLe_countEqEqEqEq,
      countEqLeLeLe_pos (g := g + 1) (by omega), Nat.add_sub_cancel]
/-- `stepLeLeLeLe` applied to `countEqEqEqEq n` equals `countLeLeLeLe n`. -/
theorem stepLeLeLeLe_countEqEqEqEq (n s m f g h k : ℕ) :
    stepLeLeLeLe (countEqEqEqEq n) s m f g h k = countLeLeLeLe n s m f g h k := by
  induction f with
  | zero => rw [stepLeLeLeLe_zero, stepEqLeLeLe_countEqEqEqEq, countLeLeLeLe_zero]
  | succ f ih =>
    rw [stepLeLeLeLe_succ, ih, stepEqLeLeLe_countEqEqEqEq,
      countLeLeLeLe_pos (f := f + 1) (by omega), Nat.add_sub_cancel]

end StepAggregation

/-! ### 2. Computable Dynamic Programming and Theorem 2 -/

section DynamicProgramming

/-- Computable dynamic programming evaluation of $p(n, s, m, f_{=}, g_{=}, h_{=}, k_{=})$
determined by the initial conditions of Lemma 4 and the C1-decomposition recurrence. -/
def dpCountEqEqEqEq (n s m f g h k : ℕ) : ℕ :=
  if hf : f = 0 then
    if n = 1 ∧ m = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0 then 1 else 0
  else if hfn : f < n then
    have : f < n := hfn
    let pSub := stepLeLeLeLe (dpCountEqEqEqEq f) g h (f - 1) g h h
    ∑ y ∈ (validYRange n s m f g h k).attach,
      have hy : 1 ≤ y.1 ∧ y.1 * f ≤ n - 1 := by
        have hm := (mem_validYRange_iff_mul_le (Nat.pos_of_ne_zero hf)).mp y.2
        exact ⟨hm.1, hm.2.1⟩
      have : n - y.1 * f < n := by
        have : 1 ≤ y.1 * f := Nat.mul_pos hy.1 (Nat.pos_of_ne_zero hf); omega
      let eqRes := dpCountEqEqEqEq (n - y.1 * f)
      let s' := s - y.1 * g
      let m' := m - y.1 * (h + k)
      (pSub + y.1 - 1).choose y.1 *
        ((if 1 ≤ k then stepEqEqEqLe eqRes s' m' f g h (min m' (k - 1)) else 0) +
         (if 1 ≤ h then stepEqEqLeLe eqRes s' m' f g (min m' (h - 1)) m' else 0) +
         (if 1 ≤ g then stepEqLeLeLe eqRes s' m' f (min s' (g - 1)) m' m' else 0) +
         stepLeLeLeLe eqRes s' m' (min (n - y.1 * f - 1) (f - 1)) s' m' m')
  else 0
termination_by n

/-- Base case `f = 0` for `dpCountEqEqEqEq`. -/
theorem dpCountEqEqEqEq_zero_maxVertices (n s m g h k : ℕ) :
    dpCountEqEqEqEq n s m 0 g h k =
      if n = 1 ∧ m = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0 then 1 else 0 := by
  rw [dpCountEqEqEqEq]; simp
/-- Vanishing of `dpCountEqEqEqEq` when `n ≤ f`. -/
theorem dpCountEqEqEqEq_eq_zero_of_le {n s m f g h k : ℕ} (hfn : n ≤ f) :
    dpCountEqEqEqEq n s m f g h k = 0 := by rw [dpCountEqEqEqEq]; split_ifs <;> omega
/-- Unfolding equation for `dpCountEqEqEqEq` when `1 ≤ f < n`. -/
theorem dpCountEqEqEqEq_pos {n s m f g h k : ℕ} (hf : 1 ≤ f) (hfn : f < n) :
    dpCountEqEqEqEq n s m f g h k =
      let pSub := stepLeLeLeLe (dpCountEqEqEqEq f) g h (f - 1) g h h
      ∑ y ∈ validYRange n s m f g h k,
        let eqRes := dpCountEqEqEqEq (n - y * f)
        let s' := s - y * g
        let m' := m - y * (h + k)
        (pSub + y - 1).choose y *
          ((if 1 ≤ k then stepEqEqEqLe eqRes s' m' f g h (min m' (k - 1)) else 0) +
           (if 1 ≤ h then stepEqEqLeLe eqRes s' m' f g (min m' (h - 1)) m' else 0) +
           (if 1 ≤ g then stepEqLeLeLe eqRes s' m' f (min s' (g - 1)) m' m' else 0) +
           stepLeLeLeLe eqRes s' m' (min (n - y * f - 1) (f - 1)) s' m' m') := by
  rw [dpCountEqEqEqEq]
  simp only [show f ≠ 0 by omega, ↓reduceDIte, hfn,
    ← Finset.sum_attach (validYRange n s m f g h k)]

/-- Computable DP evaluation of $p(n, s, m, f_{=}, g_{=}, h_{=}, k_{\le})$. -/
def dpCountEqEqEqLe (n s m f g h k : ℕ) : ℕ := stepEqEqEqLe (dpCountEqEqEqEq n) s m f g h k
theorem dpCountEqEqEqLe_def (n s m f g h k : ℕ) :
    dpCountEqEqEqLe n s m f g h k = stepEqEqEqLe (dpCountEqEqEqEq n) s m f g h k := by
  unfold dpCountEqEqEqLe; rfl
/-- Computable DP evaluation of $p(n, s, m, f_{=}, g_{=}, h_{\le}, k_{\le})$. -/
def dpCountEqEqLeLe (n s m f g h k : ℕ) : ℕ := stepEqEqLeLe (dpCountEqEqEqEq n) s m f g h k
theorem dpCountEqEqLeLe_def (n s m f g h k : ℕ) :
    dpCountEqEqLeLe n s m f g h k = stepEqEqLeLe (dpCountEqEqEqEq n) s m f g h k := by
  unfold dpCountEqEqLeLe; rfl
/-- Computable DP evaluation of $p(n, s, m, f_{=}, g_{\le}, h_{\le}, k_{\le})$. -/
def dpCountEqLeLeLe (n s m f g h k : ℕ) : ℕ := stepEqLeLeLe (dpCountEqEqEqEq n) s m f g h k
theorem dpCountEqLeLeLe_def (n s m f g h k : ℕ) :
    dpCountEqLeLeLe n s m f g h k = stepEqLeLeLe (dpCountEqEqEqEq n) s m f g h k := by
  unfold dpCountEqLeLeLe; rfl
/-- Computable DP evaluation of $p(n, s, m, f_{\le}, g_{\le}, h_{\le}, k_{\le})$. -/
def dpCountLeLeLeLe (n s m f g h k : ℕ) : ℕ := stepLeLeLeLe (dpCountEqEqEqEq n) s m f g h k
theorem dpCountLeLeLeLe_def (n s m f g h k : ℕ) :
    dpCountLeLeLeLe n s m f g h k = stepLeLeLeLe (dpCountEqEqEqEq n) s m f g h k := by
  unfold dpCountLeLeLeLe; rfl
/-- Computable dynamic programming algorithm `dpCount n s m` computing $p(n, s, m)$
(Theorem 2 `\label{theorem_2}`, lines 531–534). -/
def dpCount (n s m : ℕ) : ℕ := if n = 0 then 0 else dpCountLeLeLeLe n s m (n - 1) s m m
theorem dpCount_def (n s m : ℕ) :
    dpCount n s m = if n = 0 then 0 else dpCountLeLeLeLe n s m (n - 1) s m m := by
  unfold dpCount; rfl

/-- Exact equality `countEqEqEqEq n s m f g h k = dpCountEqEqEqEq n s m f g h k`. -/
theorem countEqEqEqEq_eq_dpCountEqEqEqEq (n s m f g h k : ℕ) :
    countEqEqEqEq n s m f g h k = dpCountEqEqEqEq n s m f g h k := by
  induction n using Nat.strong_induction_on generalizing s m f g h k with
  | ind n ih =>
    rw [dpCountEqEqEqEq]; by_cases hf : f = 0
    · subst hf; simp [countEqEqEqEq_zero_maxVertices]
    · simp only [hf, ↓reduceDIte]; by_cases hfn : f < n
      · simp only [hfn, ↓reduceDIte]
        have hf1 : 1 ≤ f := Nat.pos_of_ne_zero hf
        have ih_f : dpCountEqEqEqEq f = countEqEqEqEq f := by
          ext s' m' f' g' h' k'; exact (ih f hfn s' m' f' g' h' k').symm
        rw [ih_f, stepLeLeLeLe_countEqEqEqEq, countEqEqEqEq_eq_sum_validYRange hf1,
          ← Finset.sum_attach (validYRange n s m f g h k)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hy_mem := (mem_validYRange_iff_mul_le hf1).mp y.2
        have hlt : n - y.1 * f < n := by have : 1 ≤ y.1 * f := Nat.mul_pos hy_mem.1 hf1; omega
        have ih_res : dpCountEqEqEqEq (n - y.1 * f) = countEqEqEqEq (n - y.1 * f) := by
          ext s' m' f' g' h' k'; exact (ih (n - y.1 * f) hlt s' m' f' g' h' k').symm
        rw [ih_res, stepEqEqEqLe_countEqEqEqEq, stepEqEqLeLe_countEqEqEqEq,
          stepEqLeLeLe_countEqEqEqEq, stepLeLeLeLe_countEqEqEqEq, combinationsWithRep_def]
      · simp only [hfn, ↓reduceDIte]; exact (lemma4_vi (by omega)).1

private lemma dpCountEqEqEqEq_fun_eq (n : ℕ) : dpCountEqEqEqEq n = countEqEqEqEq n := by
  ext s m f g h k; exact (countEqEqEqEq_eq_dpCountEqEqEqEq n s m f g h k).symm

/-- Exact equality `countEqEqEqLe n s m f g h k = dpCountEqEqEqLe n s m f g h k`. -/
theorem countEqEqEqLe_eq_dpCountEqEqEqLe (n s m f g h k : ℕ) :
    countEqEqEqLe n s m f g h k = dpCountEqEqEqLe n s m f g h k := by
  rw [dpCountEqEqEqLe_def, dpCountEqEqEqEq_fun_eq, stepEqEqEqLe_countEqEqEqEq]
/-- Exact equality `countEqEqLeLe n s m f g h k = dpCountEqEqLeLe n s m f g h k`. -/
theorem countEqEqLeLe_eq_dpCountEqEqLeLe (n s m f g h k : ℕ) :
    countEqEqLeLe n s m f g h k = dpCountEqEqLeLe n s m f g h k := by
  rw [dpCountEqEqLeLe_def, dpCountEqEqEqEq_fun_eq, stepEqEqLeLe_countEqEqEqEq]
/-- Exact equality `countEqLeLeLe n s m f g h k = dpCountEqLeLeLe n s m f g h k`. -/
theorem countEqLeLeLe_eq_dpCountEqLeLeLe (n s m f g h k : ℕ) :
    countEqLeLeLe n s m f g h k = dpCountEqLeLeLe n s m f g h k := by
  rw [dpCountEqLeLeLe_def, dpCountEqEqEqEq_fun_eq, stepEqLeLeLe_countEqEqEqEq]
/-- Exact equality `countLeLeLeLe n s m f g h k = dpCountLeLeLeLe n s m f g h k`. -/
theorem countLeLeLeLe_eq_dpCountLeLeLeLe (n s m f g h k : ℕ) :
    countLeLeLeLe n s m f g h k = dpCountLeLeLeLe n s m f g h k := by
  rw [dpCountLeLeLeLe_def, dpCountEqEqEqEq_fun_eq, stepLeLeLeLe_countEqEqEqEq]

/-- Exact equality between `count n s m` and `dpCount n s m` for all `n s m : ℕ`. -/
theorem count_eq_dpCount (n s m : ℕ) : count n s m = dpCount n s m := by
  rw [dpCount_def]; split_ifs with hn
  · subst hn; exact count_zero_left s m
  · rw [count_eq_countLeLeLeLe, countLeLeLeLe_eq_dpCountLeLeLeLe]

/-- **Theorem 2** (`\label{theorem_2}`, lines 531–534): for any integers $n \ge 1$, $s \ge 0$,
and $m \ge 0$, the number $p(n, s, m)$ of mutually non-isomorphic rooted tree-like multigraphs
with $n$ vertices, $s$ self-loops, and $m$ multiple edges is determined by the computable
dynamic-programming recurrence `dpCountLeLeLeLe n s m (n - 1) s m m`. -/
theorem theorem2_count_eq_dpCount (n s m : ℕ) (hn : 1 ≤ n) :
    count n s m = dpCountLeLeLeLe n s m (n - 1) s m m := by
  rw [count_eq_dpCount, dpCount_def, ite_eq_right_iff]; intro h0; omega

end DynamicProgramming

/-! ### 3. Closed-Form and Concrete Computable DP Evaluations -/

section Evaluations

/-- Evaluation for $n = 1$: $p(1, s, m) = 1$ if $m = 0$ and $0$ otherwise. -/
theorem count_one_eq (s m : ℕ) : count 1 s m = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; exact count_one_zero s
  · exact count_one_of_pos s (Nat.pos_of_ne_zero hm)
/-- Base case evaluation $p(1, s, 0) = 1$. -/
theorem count_one_zero_eq_one (s : ℕ) : count 1 s 0 = 1 := count_one_zero s

/-- Exact evaluation of `countEqEqEqEq 2 s m 1 g h k` for 2-vertex rooted tree-like
multigraphs. -/
theorem countEqEqEqEq_two_one (s m g h k : ℕ) :
    countEqEqEqEq 2 s m 1 g h k = if g ≤ s ∧ h = 0 ∧ k = m then 1 else 0 := by
  split_ifs with hcond
  · rcases hcond with ⟨hgs, rfl, rfl⟩; exact (lemma4_iv_two_vertex (m := k) (h := 0) hgs).1
  · rw [countEqEqEqEq_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc; rw [mem_subproblemEqEqEqEq_iff, mem_isoClassFinset_iff] at hc
    obtain ⟨⟨hn, hs, hm⟩, _, hg, hh, hk⟩ := hc; obtain ⟨_, P, rfl⟩ := c.exists_rep
    simp only [IsoClass.vertexCount_toIsoClass, IsoClass.totalSelfLoops_toIsoClass,
      IsoClass.totalMultEdges_toIsoClass, IsoClass.maxSelfLoops_toIsoClass,
      IsoClass.maxMultEdges_toIsoClass, IsoClass.maxRootMultEdges_toIsoClass] at hn hs hm hg hh hk
    obtain ⟨_, hmm, hml, htot_s, _⟩ := P.two_vertex_invariants hn; omega

/-- Exact evaluation of `countEqLeLeLe 2 s m 1 g m m`. -/
theorem countEqLeLeLe_two_one (s m g : ℕ) : countEqLeLeLe 2 s m 1 g m m = min g s + 1 :=
  countEqLeLeLe_two_one_m s m g m
/-- Closed-form evaluation for $n = 2$: for all $s, m \in \mathbb{N}$, $p(2, s, m) = s + 1$. -/
theorem count_two_eq (s m : ℕ) : count 2 s m = s + 1 := by
  rw [count_eq_countLeLeLeLe, show (2 - 1 : ℕ) = 1 by rfl, countLeLeLeLe_two_one_m, min_self]

/-- Concrete computable evaluation `dpCount 3 0 0 = 2`. -/
theorem dpCount_three_zero_zero_eq_two : dpCount 3 0 0 = 2 := by
  have hY1 : validYRange 3 0 0 1 0 0 0 = {1, 2} := by
    ext y; simp only [mem_validYRange_iff, Finset.mem_insert, Finset.mem_singleton]; omega
  have hY2 : validYRange 3 0 0 2 0 0 0 = {1} := by
    ext y; simp only [mem_validYRange_iff, Finset.mem_singleton]; omega
  have hY21 : validYRange 2 0 0 1 0 0 0 = {1} := by
    ext y; simp only [mem_validYRange_iff, Finset.mem_singleton]; omega
  have h21 : dpCountEqEqEqEq 2 0 0 1 0 0 0 = 1 := by
    rw [dpCountEqEqEqEq_pos (by omega) (by omega), hY21, Finset.sum_singleton]
    simp [dpCountEqEqEqEq_zero_maxVertices]
  have h31 : dpCountEqEqEqEq 3 0 0 1 0 0 0 = 1 := by
    rw [dpCountEqEqEqEq_pos (by omega) (by omega), hY1, Finset.sum_pair (by decide)]
    simp [dpCountEqEqEqEq_zero_maxVertices]
  have h32 : dpCountEqEqEqEq 3 0 0 2 0 0 0 = 1 := by
    rw [dpCountEqEqEqEq_pos (by omega) (by omega), hY2, Finset.sum_singleton]
    simp [dpCountEqEqEqEq_zero_maxVertices, h21]
  simp [dpCount_def, dpCountLeLeLeLe_def, dpCountEqEqEqEq_zero_maxVertices, h31, h32]

/-- Concrete evaluation `count 3 0 0 = 2`. -/
theorem count_three_zero_zero_eq_two : count 3 0 0 = 2 := by
  rw [count_eq_dpCount, dpCount_three_zero_zero_eq_two]

/-- Concrete computable evaluation `dpCount 2 1 1 = 2`. -/
theorem dpCount_two_one_one_eq_two : dpCount 2 1 1 = 2 := by
  have h21 (g h k : ℕ) :
      dpCountEqEqEqEq 2 1 1 1 g h k = if g ≤ 1 ∧ h = 0 ∧ k = 1 then 1 else 0 := by
    rw [dpCountEqEqEqEq_pos (by omega) (by omega)]
    by_cases hc : g ≤ 1 ∧ h + k ≤ 1
    · have hY : validYRange 2 1 1 1 g h k = {1} := by
        ext y; rw [mem_validYRange_iff_mul_le (by omega), Finset.mem_singleton]
        refine ⟨fun _ ↦ by omega, ?_⟩; rintro rfl; simp [hc.1, hc.2]
      have h0 (a b c d e : ℕ) : dpCountEqEqEqEq 1 a b 1 c d e = 0 :=
        dpCountEqEqEqEq_eq_zero_of_le (le_refl 1)
      have hk : (h = 0 ∧ k = 0) ∨ (h = 0 ∧ k = 1) ∨ (h = 1 ∧ k = 0) := by omega
      rw [hY, Finset.sum_singleton]; simp only [one_mul, Nat.sub_self, Nat.min_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc.1 with rfl | rfl <;>
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dpCountEqEqEqEq_zero_maxVertices, h0]
    · have hY : validYRange 2 1 1 1 g h k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
        rw [mem_validYRange_iff_mul_le (by omega)] at hy
        have hy1 : y = 1 := by omega
        subst hy1; simp only [one_mul] at hy; exact hc ⟨hy.2.2.1, hy.2.2.2⟩
      rw [hY, Finset.sum_empty]; split_ifs <;> [omega; rfl]
  simp [dpCount_def, dpCountLeLeLeLe_def, dpCountEqEqEqEq_zero_maxVertices, h21]

/-- Concrete evaluation `count 2 1 1 = 2`. -/
theorem count_two_one_one_eq_two : count 2 1 1 = 2 := by rw [count_two_eq]

end Evaluations
end RootedTreeMultigraph
end Papers.arxiv_2510_22302
