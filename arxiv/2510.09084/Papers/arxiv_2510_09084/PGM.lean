module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Approximately Bisubmodular Regret Minimization in Billboard and Social Media Advertising",
   arXiv:2510.09084v1, https://arxiv.org/abs/2510.09084v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
public import Papers.arxiv_2510_09084.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lovász Extension and Projected Subgradient Method (`arXiv:2510.09084`, Section 3.1)

This module formalizes the Lovász extension theory (Section 2.2), the Projected Subgradient
Method (Algorithm `Algo:PGM`, `main.tex:463-517`), its approximation guarantees (unnamed theorem,
`main.tex:527-538`), and its time/space complexity analysis (Theorem `Th:TC1`, `main.tex:523-525`).

## Main definitions

* `clipUnitCube`: coordinate-wise Euclidean projection onto `[0, 1]^d` (`main.tex:499`).
* `lovaszRound`: prefix rounding returning `argmin_{k ≤ d} f(permPrefix (descSort x) k)`.
* `pgmIterates`, `pgmBestIterate`, `pgmRounded`: Projected Subgradient Method using
  `Cslib.MachineLearning.OnlineLearning.OCO.ogd` with step size `η = √d / (L · √T)`.
* `bisetToFin`, `finToBiset`: canonical bijection between `Finset (Fin m) × Finset (Fin r)`
  and `Finset (Fin (m + r))`.
* `pgmTimeOps`, `pgmSpaceCells`: operation-count and memory-cell complexity accounting for
  Algorithm `Algo:PGM` (`main.tex:519-525`).

## Main results

* `shiftedLovaszExtension_indicator`: `h_L(1_S) = f(S)` for every `S ⊆ Fin d`.
* `lovaszRound_le_shiftedLovaszExtension`: prefix rounding satisfies `f(round x) ≤ h_L(x)` on
  `[0, 1]^d` for arbitrary `f`.
* `lovasz_approx_subgradient_ineq`: for any `ε`-approximately submodular `f`, the greedy vector
  `lovaszSubgradient f x` satisfies the `(d · ε)`-approximate subgradient inequality on `[0, 1]^d`.
* `lovasz_convex_of_submodular`: when `ε = 0`, `shiftedLovaszExtension f` is convex on `[0, 1]^d`.
* `lovasz_not_convex_of_approx_bisubmodular`: counterexample refuting the proof claim
  (`main.tex:536`) that `h_L` is convex for `ε > 0`.
* `theorem_pgm_approx_bisubmodular`, `theorem_pgm_exact_bisubmodular`,
  `theorem_pgm_antitone_literal` (unnamed PGM theorem, `main.tex:527-538`).
* `theorem_pgm_time_complexity`, `theorem_pgm_space_complexity` (Theorem `Th:TC1`,
  `main.tex:523-525`).
-/

public section

namespace Papers.arxiv_2510_09084

open Cslib.MachineLearning.OnlineLearning.OCO
open scoped RealInnerProductSpace

/-! ## Lovász Extension Theory -/

section LovaszTheory

variable {d : ℕ}

/-- Adjacent descending coordinate gap `x(σ k) - x(σ (k+1))` (or `x(σ (d-1))` at the last index). -/
def stepDiff (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  if h : k.val + 1 < d then x (σ k) - x (σ ⟨k.val + 1, h⟩) else x (σ k)

private theorem sum_by_parts_fin (a : Fin d → ℝ) (c : ℕ → ℝ) :
    ∑ k : Fin d, a k * (c (k.val + 1) - c k.val) =
      ∑ k : Fin d,
        (if h : k.val + 1 < d then a k - a ⟨k.val + 1, h⟩ else a k) * (c (k.val + 1) - c 0) := by
  have hmain : ∀ m (hm : m ≤ d),
      ∑ k : Fin d, (if k.val < m then a k * (c (k.val + 1) - c k.val) else 0) =
        ∑ k : Fin d,
          if k.val < m then
            (if h : k.val + 1 < m then a k - a ⟨k.val + 1, lt_of_lt_of_le h hm⟩ else a k) *
              (c (k.val + 1) - c 0)
          else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ n ih =>
      have hL :
          (∑ k : Fin d, if k.val < n + 1 then a k * (c (k.val + 1) - c k.val) else 0) =
          (∑ k : Fin d, if k.val < n then a k * (c (k.val + 1) - c k.val) else 0) +
            a ⟨n, hm⟩ * (c (n + 1) - c n) := by
        have hstep : ∀ k : Fin d,
            (if k.val < n + 1 then a k * (c (k.val + 1) - c k.val) else 0) =
            (if k.val < n then a k * (c (k.val + 1) - c k.val) else 0) +
              if k = ⟨n, hm⟩ then a k * (c (k.val + 1) - c k.val) else 0 := by
          intro k
          by_cases hkn : k.val < n
          · have hlt : k.val < n + 1 := Nat.lt_succ_of_lt hkn
            have hne : k ≠ ⟨n, hm⟩ := fun h ↦ by simp [h] at hkn
            simp [hkn, hlt, hne]
          · by_cases hkeq : k.val = n
            · have hk : k = ⟨n, hm⟩ := Fin.ext hkeq
              subst hk
              simp
            · have hnot : ¬ k.val < n + 1 := by omega
              have hne : k ≠ ⟨n, hm⟩ := fun h ↦ hkeq (congrArg Fin.val h)
              simp [hkn, hnot, hne]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hR :
          (∑ k : Fin d,
            if k.val < n + 1 then
              (if h : k.val + 1 < n + 1 then
                  a k - a ⟨k.val + 1, lt_of_lt_of_le h hm⟩
                else a k) * (c (k.val + 1) - c 0)
            else 0) =
          (∑ k : Fin d,
            if k.val < n then
              (if h : k.val + 1 < n then
                  a k - a ⟨k.val + 1, lt_of_lt_of_le h (Nat.le_of_succ_le hm)⟩
                else a k) * (c (k.val + 1) - c 0)
            else 0) + a ⟨n, hm⟩ * (c (n + 1) - c n) := by
        cases n with
        | zero =>
          have h1 : ∀ k : Fin d,
              (if k.val < 1 then
                (if h : k.val + 1 < 1 then
                    a k - a ⟨k.val + 1, lt_of_lt_of_le h hm⟩
                  else a k) * (c (k.val + 1) - c 0)
              else 0) =
              if k = ⟨0, hm⟩ then a k * (c 1 - c 0) else 0 := by
            intro k
            by_cases hk0 : k = ⟨0, hm⟩
            · subst hk0; simp
            · have hval : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
              have hnot : ¬ k.val < 1 := by omega
              simp [hk0, hnot]
          simp_rw [h1, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          simp
        | succ m =>
          have hdiff : ∀ k : Fin d,
              (if k.val < m + 2 then
                (if h : k.val + 1 < m + 2 then
                    a k - a ⟨k.val + 1, lt_of_lt_of_le h hm⟩
                  else a k) * (c (k.val + 1) - c 0)
              else 0) =
              (if k.val < m + 1 then
                (if h : k.val + 1 < m + 1 then
                    a k - a ⟨k.val + 1, lt_of_lt_of_le h (Nat.le_of_succ_le hm)⟩
                  else a k) * (c (k.val + 1) - c 0)
              else 0) +
              (if k = ⟨m, by omega⟩ then -a ⟨m + 1, hm⟩ * (c (m + 1) - c 0) else 0) +
              (if k = ⟨m + 1, hm⟩ then a ⟨m + 1, hm⟩ * (c (m + 2) - c 0) else 0) := by
            intro k
            by_cases hkm : k.val < m
            · have h1 : k.val < m + 2 := by omega
              have h2 : k.val + 1 < m + 2 := by omega
              have h3 : k.val < m + 1 := by omega
              have h4 : k.val + 1 < m + 1 := by omega
              have hne1 : k ≠ ⟨m, by omega⟩ := fun h ↦ by simp [h] at hkm
              have hne2 : k ≠ ⟨m + 1, hm⟩ := fun h ↦ by simp [h] at hkm
              simp [h1, h2, h3, h4, hne1, hne2]
            · by_cases hkeqm : k.val = m
              · have hmd : m < d := Nat.lt_of_succ_lt hm
                have hk : k = ⟨m, hmd⟩ := Fin.ext hkeqm
                subst hk
                have hne2 : (⟨m, hmd⟩ : Fin d) ≠ ⟨m + 1, hm⟩ := by
                  intro h
                  have hval : m = m + 1 := congrArg Fin.val h
                  omega
                simp [hne2]
                ring
              · by_cases hkeqm1 : k.val = m + 1
                · have hk : k = ⟨m + 1, hm⟩ := Fin.ext hkeqm1
                  subst hk
                  have hne1 : (⟨m + 1, hm⟩ : Fin d) ≠ ⟨m, by omega⟩ := by
                    intro h
                    have hval : m + 1 = m := congrArg Fin.val h
                    omega
                  simp [hne1]
                · have h1 : ¬ k.val < m + 2 := by omega
                  have h3 : ¬ k.val < m + 1 := by omega
                  have hne1 : k ≠ ⟨m, by omega⟩ := fun h ↦ hkeqm (congrArg Fin.val h)
                  have hne2 : k ≠ ⟨m + 1, hm⟩ := fun h ↦ hkeqm1 (congrArg Fin.val h)
                  simp [h1, h3, hne1, hne2]
          simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          ring
      rw [hL, hR, ih (Nat.le_of_succ_le hm)]
  have hfull := hmain d le_rfl
  simpa using hfull

/-- Summation-by-parts representation of `lovaszAlong`. -/
theorem lovaszAlong_eq_weighted_sum (f : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    lovaszAlong f σ x =
      ∑ k : Fin d, stepDiff σ x k * (f (permPrefix σ (k.val + 1)) - f ∅) := by
  rw [lovaszAlong_eq_sum]
  have h := sum_by_parts_fin (fun k : Fin d ↦ x (σ k)) (fun k ↦ f (permPrefix σ k))
  simpa only [permPrefix_zero, stepDiff] using h

/-- `lovaszAlong f σ x` equals the Euclidean inner product `⟪lovaszGradAlong f σ, x⟫`. -/
theorem lovaszAlong_eq_inner (f : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    lovaszAlong f σ x = ⟪lovaszGradAlong f σ, x⟫ := by
  rw [lovaszAlong_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  symm
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lovaszGradAlong_apply_perm]

/-- Inner product `⟪v, y⟫` rewritten via summation by parts along a permutation `τ`. -/
theorem inner_eq_weighted_sum (v y : EuclideanSpace ℝ (Fin d)) (τ : Equiv.Perm (Fin d)) :
    ⟪v, y⟫ = ∑ k : Fin d, stepDiff τ y k * ∑ e ∈ permPrefix τ (k.val + 1), v e := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [← Equiv.sum_comp τ]
  let c : ℕ → ℝ := fun k ↦ ∑ e ∈ permPrefix τ k, v e
  have hc0 : c 0 = 0 := by simp [c]
  have hstep : ∀ k : Fin d, y (τ k) * v (τ k) = y (τ k) * (c (k.val + 1) - c k.val) := by
    intro k
    dsimp only [c]
    rw [permPrefix_succ, Finset.sum_insert (apply_notMem_permPrefix τ k)]
    ring
  simp_rw [hstep]
  have h := sum_by_parts_fin (fun k : Fin d ↦ y (τ k)) c
  simpa only [hc0, sub_zero, stepDiff, c] using h

/-- On `unitCube d`, `stepDiff τ y k ≥ 0` for any descending sort permutation `τ` of `y`. -/
theorem stepDiff_nonneg {y : EuclideanSpace ℝ (Fin d)} {τ : Equiv.Perm (Fin d)}
    (hy : y ∈ unitCube d) (hτ : IsDescSort y τ) (k : Fin d) :
    0 ≤ stepDiff τ y k := by
  unfold stepDiff
  split_ifs with h
  · have hle : k ≤ ⟨k.val + 1, h⟩ := Nat.le_succ k.val
    linarith [hτ hle]
  · exact ((mem_unitCube_iff.mp hy) (τ k)).1

/-- Sum of `stepDiff τ y k` equals `y (τ 0)` (when `d > 0`) and is always at most `1` on
`unitCube d`. -/
theorem sum_stepDiff_le_one {y : EuclideanSpace ℝ (Fin d)} {τ : Equiv.Perm (Fin d)}
    (hy : y ∈ unitCube d) :
    ∑ k : Fin d, stepDiff τ y k ≤ 1 := by
  have hsum : ∑ k : Fin d, stepDiff τ y k = if h : 0 < d then y (τ ⟨0, h⟩) else 0 := by
    have h1 := sum_by_parts_fin (fun k : Fin d ↦ y (τ k)) (fun k ↦ if k = 0 then 0 else 1)
    have hL : (∑ k : Fin d, y (τ k) * ((if k.val + 1 = 0 then (0 : ℝ) else 1) -
        if k.val = 0 then 0 else 1)) = if h : 0 < d then y (τ ⟨0, h⟩) else 0 := by
      by_cases hd : 0 < d
      · simp only [hd, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp
        · intro k _ hne
          have hk0 : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hk0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hd0 : d = 0 := by omega
        subst hd0; simp
    have hR : (∑ k : Fin d,
        (if h : k.val + 1 < d then y (τ k) - y (τ ⟨k.val + 1, h⟩) else y (τ k)) *
          ((if k.val + 1 = 0 then (0 : ℝ) else 1) - if 0 = 0 then 0 else 1)) =
        ∑ k : Fin d, stepDiff τ y k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [stepDiff]
    linarith
  rw [hsum]
  split_ifs with hd
  · exact ((mem_unitCube_iff.mp hy) (τ ⟨0, hd⟩)).2
  · exact zero_le_one

/-- Exact identity for the sum of `stepDiff`: `1 - ∑ k, stepDiff σ x k ≥ 0` on `unitCube d`. -/
theorem one_sub_sum_stepDiff_nonneg {x : EuclideanSpace ℝ (Fin d)} {σ : Equiv.Perm (Fin d)}
    (hx : x ∈ unitCube d) :
    0 ≤ 1 - ∑ k : Fin d, stepDiff σ x k :=
  sub_nonneg.mpr (sum_stepDiff_le_one hx)

/-- Key discrete lemma: for any `ε`-approximately submodular `f`, any permutation `σ`, and any
subset `T ⊆ Fin d`, `f(T) - f(∅) ≥ ∑_{e ∈ T} g_σ(e) - |T| · ε`. -/
theorem approx_submodular_set_ge_sum_grad {f : Finset (Fin d) → ℝ} {ε : ℝ}
    (hf : IsApproxSubmodular f ε) (σ : Equiv.Perm (Fin d)) (T : Finset (Fin d)) :
    f T - f ∅ ≥ (∑ e ∈ T, lovaszGradAlong f σ e) - (T.card : ℝ) * ε := by
  have hind : ∀ k : ℕ, k ≤ d →
      let Tk := T ∩ permPrefix σ k
      f Tk - f ∅ ≥ (∑ e ∈ Tk, lovaszGradAlong f σ e) - (Tk.card : ℝ) * ε := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ m ih =>
      have hm : m < d := hk
      let j : Fin d := ⟨m, hm⟩
      have hih := ih (Nat.le_of_succ_le hk)
      dsimp only at hih ⊢
      have hsplit : T ∩ permPrefix σ (m + 1) =
          if σ j ∈ T then insert (σ j) (T ∩ permPrefix σ m) else T ∩ permPrefix σ m := by
        ext e
        rw [show m + 1 = j.val + 1 from rfl, permPrefix_succ]
        by_cases hmem : σ j ∈ T
        · simp only [hmem, ↓reduceIte, Finset.mem_inter, Finset.mem_insert, show j.val = m from rfl]
          grind
        · simp only [hmem, ↓reduceIte, Finset.mem_inter, Finset.mem_insert, show j.val = m from rfl]
          grind
      rw [hsplit]
      split_ifs with hmem
      · have hnot : σ j ∉ permPrefix σ m := apply_notMem_permPrefix σ j
        have hnotTk : σ j ∉ T ∩ permPrefix σ m := fun h ↦ hnot (Finset.mem_inter.mp h).2
        have hsub : T ∩ permPrefix σ m ⊆ permPrefix σ m := Finset.inter_subset_right
        have hdim := hf.marginal_ge (σ j) hsub hnot
        have hgrad : lovaszGradAlong f σ (σ j) =
            f (insert (σ j) (permPrefix σ m)) - f (permPrefix σ m) := by
          rw [lovaszGradAlong_apply_perm, permPrefix_succ]
        rw [Finset.sum_insert hnotTk, Finset.card_insert_of_notMem hnotTk, Nat.cast_add,
          Nat.cast_one, hgrad]
        linarith
      · exact hih
  have hfull := hind d le_rfl
  simpa only [permPrefix_full, Finset.inter_univ] using hfull

/-- **Approximate Subgradient Inequality for the Lovász Extension**:
if `f : Finset (Fin d) → ℝ` is `ε`-approximately submodular, then for all `x ∈ ℝ^d` and
`y ∈ [0, 1]^d`, `h_L(x) + ⟪lovaszSubgradient f x, y - x⟫ - d · ε ≤ h_L(y)`. -/
theorem lovasz_approx_subgradient_ineq {f : Finset (Fin d) → ℝ} {ε : ℝ}
    (hf : IsApproxSubmodular f ε) (x : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ unitCube d) :
    shiftedLovaszExtension f x + ⟪lovaszSubgradient f x, y - x⟫ - (d : ℝ) * ε ≤
      shiftedLovaszExtension f y := by
  let σ := descSort x
  let τ := descSort y
  have hτ : IsDescSort y τ := isDescSort_descSort y
  rw [shiftedLovaszExtension_eq, shiftedLovaszExtension_eq, lovaszExtension_eq_along,
    lovaszExtension_eq_along, lovaszSubgradient_eq, inner_sub_right]
  rw [lovaszAlong_eq_inner f σ x]
  have hstep1 : ⟪lovaszGradAlong f σ, y⟫ - (d : ℝ) * ε ≤ lovaszAlong f τ y := by
    rw [inner_eq_weighted_sum (lovaszGradAlong f σ) y τ, lovaszAlong_eq_weighted_sum f τ y]
    have hterm : ∀ k : Fin d,
        stepDiff τ y k * (∑ e ∈ permPrefix τ (k.val + 1), lovaszGradAlong f σ e - (d : ℝ) * ε) ≤
          stepDiff τ y k * (f (permPrefix τ (k.val + 1)) - f ∅) := by
      intro k
      have hcard : ((permPrefix τ (k.val + 1)).card : ℝ) ≤ (d : ℝ) := by
        have hle : (permPrefix τ (k.val + 1)).card ≤ Fintype.card (Fin d) :=
          Finset.card_le_univ _
        simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle
      have hdisc := approx_submodular_set_ge_sum_grad hf σ (permPrefix τ (k.val + 1))
      have hmul_eps : ((permPrefix τ (k.val + 1)).card : ℝ) * ε ≤ (d : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hcard hf.nonneg
      exact mul_le_mul_of_nonneg_left (by linarith) (stepDiff_nonneg hy hτ k)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    have hrew : (∑ k : Fin d,
        stepDiff τ y k * (∑ e ∈ permPrefix τ (k.val + 1), lovaszGradAlong f σ e - (d : ℝ) * ε)) =
        (∑ k : Fin d, stepDiff τ y k * ∑ e ∈ permPrefix τ (k.val + 1), lovaszGradAlong f σ e) -
          (∑ k : Fin d, stepDiff τ y k) * ((d : ℝ) * ε) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hrew] at hsum
    have hdeps : 0 ≤ (d : ℝ) * ε := mul_nonneg (Nat.cast_nonneg d) hf.nonneg
    have hbound : (∑ k : Fin d, stepDiff τ y k) * ((d : ℝ) * ε) ≤ 1 * ((d : ℝ) * ε) :=
      mul_le_mul_of_nonneg_right (sum_stepDiff_le_one hy) hdeps
    linarith
  linarith

/-- **Lovász Extension Convexity (Lovász 1983)**: when `f` is exactly submodular (`ε = 0`),
`shiftedLovaszExtension f` is convex on the unit hypercube `[0, 1]^d`. -/
theorem lovasz_convex_of_submodular {f : Finset (Fin d) → ℝ} (hf : IsApproxSubmodular f 0) :
    ConvexOn ℝ (unitCube d) (shiftedLovaszExtension f) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine mem_unitCube_iff.mpr fun i ↦ ?_
    have hxi := mem_unitCube_iff.mp hx i
    have hyi := mem_unitCube_iff.mp hy i
    constructor
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hxi.1) (mul_nonneg hb hyi.1)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        a * x i + b * y i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hxi.2 ha)
            (mul_le_mul_of_nonneg_left hyi.2 hb)
        _ = 1 := by linarith
  · intro x hx y hy a b ha hb hab
    let z : EuclideanSpace ℝ (Fin d) := a • x + b • y
    have h1 := lovasz_approx_subgradient_ineq hf z hx
    have h2 := lovasz_approx_subgradient_ineq hf z hy
    rw [mul_zero, sub_zero] at h1 h2
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      ext i
      simp only [z, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    have hinner : a * ⟪lovaszSubgradient f z, x - z⟫ + b * ⟪lovaszSubgradient f z, y - z⟫ = 0 := by
      have := congrArg (fun v ↦ ⟪lovaszSubgradient f z, v⟫) hcomb
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right] at this
      exact this
    have hm1 := mul_le_mul_of_nonneg_left h1 ha
    have hm2 := mul_le_mul_of_nonneg_left h2 hb
    have hz_eq : (a + b) * shiftedLovaszExtension f z = shiftedLovaszExtension f z := by
      rw [hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- Indicator agreement: for every subset `S ⊆ Fin d`,
`shiftedLovaszExtension f (indicatorVec S) = f S`. -/
theorem shiftedLovaszExtension_indicator (f : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    shiftedLovaszExtension f (indicatorVec S) = f S := by
  let σ := descSort (indicatorVec S)
  have hσ : IsDescSort (indicatorVec S) σ := isDescSort_descSort (indicatorVec S)
  have hmem_iff : ∀ k : Fin d, σ k ∈ S ↔ k.val < S.card := by
    have hcard_pre : (Finset.univ.filter fun k : Fin d ↦ σ k ∈ S).card = S.card := by
      have heq : Finset.univ.filter (fun k : Fin d ↦ σ k ∈ S) = S.image σ.symm := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨σ k, h, by simp⟩, fun ⟨s, hs, hEq⟩ ↦ by rw [← hEq]; simpa using hs⟩
      rw [heq, Finset.card_image_of_injective _ σ.symm.injective]
    have hdown : ∀ k₁ k₂ : Fin d, k₁ ≤ k₂ → σ k₂ ∈ S → σ k₁ ∈ S := by
      intro k₁ k₂ hle h2
      have hge := hσ hle
      dsimp only at hge
      rw [indicatorVec_apply, indicatorVec_apply] at hge
      simp only [h2, ↓reduceIte] at hge
      by_contra h1
      simp only [h1, ↓reduceIte] at hge
      linarith
    have hprefix : Finset.univ.filter (fun k : Fin d ↦ σ k ∈ S) =
        Finset.univ.filter (fun k : Fin d ↦ k.val < S.card) := by
      by_contra hne
      have hcard_lt : (Finset.univ.filter (fun k : Fin d ↦ k.val < S.card)).card = S.card := by
        have hle : S.card ≤ d := by simpa using Finset.card_le_univ S
        have hbij : (Finset.univ.filter (fun k : Fin d ↦ k.val < S.card)).card =
            (Finset.range S.card).card := by
          refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
          · intro k hk
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          · intro a _ b _ hab; exact Fin.ext hab
          · intro n hn
            have hn' : n < S.card := Finset.mem_range.mp hn
            exact ⟨⟨n, lt_of_lt_of_le hn' hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hnot_sub : ¬ Finset.univ.filter (fun k : Fin d ↦ σ k ∈ S) ⊆
          Finset.univ.filter (fun k : Fin d ↦ k.val < S.card) := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨k₂, hk₂_mem, hk₂_not⟩ := hnot_sub
      have hk₂S : σ k₂ ∈ S := (Finset.mem_filter.mp hk₂_mem).2
      have hk₂_ge : S.card ≤ k₂.val := Nat.le_of_not_lt (by simpa using hk₂_not)
      have hsub_all : Finset.univ.filter (fun k : Fin d ↦ k.val ≤ k₂.val) ⊆
          Finset.univ.filter (fun k : Fin d ↦ σ k ∈ S) := by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown k k₂ (Finset.mem_filter.mp hk).2 hk₂S⟩
      have hcard_le_k2 : k₂.val + 1 ≤ S.card := by
        have hcard1 : (Finset.univ.filter (fun k : Fin d ↦ k.val ≤ k₂.val)).card = k₂.val + 1 := by
          have hbij : (Finset.univ.filter (fun k : Fin d ↦ k.val ≤ k₂.val)).card =
              (Finset.range (k₂.val + 1)).card := by
            refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
            · intro k hk
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
            · intro a _ b _ hab; exact Fin.ext hab
            · intro n hn
              have hn' : n < k₂.val + 1 := Finset.mem_range.mp hn
              exact ⟨⟨n, lt_of_le_of_lt (Nat.le_of_lt_succ hn') k₂.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hn'⟩, rfl⟩
          rw [hbij, Finset.card_range]
        have := Finset.card_le_card hsub_all
        omega
      omega
    intro k
    have := Finset.ext_iff.mp hprefix k
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hpreS : permPrefix σ S.card = S := by
    ext e
    rw [mem_permPrefix_iff, ← hmem_iff (σ.symm e)]
    simp
  rw [shiftedLovaszExtension_eq, lovaszExtension_eq_along, lovaszAlong_eq_sum]
  have hsum : (∑ k : Fin d, indicatorVec S (σ k) *
      (f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val))) =
      ∑ k : Fin d, if k.val < S.card then
        f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [indicatorVec_apply]
    by_cases hk : k.val < S.card
    · have hmem : σ k ∈ S := (hmem_iff k).mpr hk
      simp [hmem, hk]
    · have hmem : σ k ∉ S := fun h ↦ hk ((hmem_iff k).mp h)
      simp [hmem, hk]
  rw [hsum]
  have htele : ∀ m (hm : m ≤ d),
      (∑ k : Fin d, if k.val < m then
        f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val) else 0) =
      f (permPrefix σ m) - f ∅ := by
    intro m hm
    induction m with
    | zero => simp
    | succ n ih =>
      have hsplit : ∀ k : Fin d,
          (if k.val < n + 1 then f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val) else 0) =
          (if k.val < n then f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val) else 0) +
            if k = ⟨n, hm⟩ then f (permPrefix σ (n + 1)) - f (permPrefix σ n) else 0 := by
        intro k
        by_cases hkn : k.val < n
        · have hne : k ≠ ⟨n, hm⟩ := fun h ↦ by simp [h] at hkn
          have hlt : k.val < n + 1 := Nat.lt_succ_of_lt hkn
          simp [hkn, hne, hlt]
        · by_cases hkeq : k.val = n
          · have hk : k = ⟨n, hm⟩ := Fin.ext hkeq
            simp only [hk, lt_self_iff_false, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one,
              zero_add]
          · have hnot : ¬ k.val < n + 1 := by omega
            have hne : k ≠ ⟨n, hm⟩ := fun h ↦ hkeq (congrArg Fin.val h)
            simp [hkn, hnot, hne]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hm)]
      ring
  have hle : S.card ≤ d := by simpa using Finset.card_le_univ S
  rw [htele S.card hle, hpreS]
  ring

/-- Prefix rounding of `x ∈ [0, 1]^d` along `descSort x`: returns the prefix
`permPrefix (descSort x) k` (`0 ≤ k ≤ d`) minimizing `f`. -/
noncomputable def lovaszRound (f : Finset (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin d) :=
  permPrefix (descSort x)
    ((Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1)))
      (fun k : Fin (d + 1) ↦ f (permPrefix (descSort x) k.val)) Finset.univ_nonempty).choose).val

/-- `lovaszRound f x` achieves value at most `f (permPrefix (descSort x) k)` for every
`k : Fin (d + 1)`. -/
theorem lovaszRound_le_prefix (f : Finset (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin (d + 1)) :
    f (lovaszRound f x) ≤ f (permPrefix (descSort x) k.val) := by
  unfold lovaszRound
  exact (Finset.exists_min_image (Finset.univ : Finset (Fin (d + 1)))
    (fun j : Fin (d + 1) ↦ f (permPrefix (descSort x) j.val)) Finset.univ_nonempty).choose_spec.2
    k (Finset.mem_univ k)

/-- **Lovász Prefix Rounding Inequality** (`main.tex:537`): for *any* set function `f` and
any `x ∈ [0, 1]^d`, `f (lovaszRound f x) ≤ shiftedLovaszExtension f x`. -/
theorem lovaszRound_le_shiftedLovaszExtension (f : Finset (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    f (lovaszRound f x) ≤ shiftedLovaszExtension f x := by
  let σ := descSort x
  have hσ : IsDescSort x σ := isDescSort_descSort x
  let m : ℝ := f (lovaszRound f x)
  have hm0 : m ≤ f ∅ := by
    simpa [m] using lovaszRound_le_prefix f x ⟨0, Nat.zero_lt_succ d⟩
  have hmk : ∀ k : Fin d, m ≤ f (permPrefix σ (k.val + 1)) := fun k ↦
    lovaszRound_le_prefix f x ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  rw [shiftedLovaszExtension_eq, lovaszExtension_eq_along, lovaszAlong_eq_weighted_sum f σ x]
  have hconvex :
      f ∅ + ∑ k : Fin d, stepDiff σ x k * (f (permPrefix σ (k.val + 1)) - f ∅) =
      (1 - ∑ k : Fin d, stepDiff σ x k) * f ∅ +
        ∑ k : Fin d, stepDiff σ x k * f (permPrefix σ (k.val + 1)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hconvex]
  have h1 : (1 - ∑ k : Fin d, stepDiff σ x k) * m ≤ (1 - ∑ k : Fin d, stepDiff σ x k) * f ∅ :=
    mul_le_mul_of_nonneg_left hm0 (one_sub_sum_stepDiff_nonneg hx)
  have h2 : (∑ k : Fin d, stepDiff σ x k) * m ≤
      ∑ k : Fin d, stepDiff σ x k * f (permPrefix σ (k.val + 1)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hmk k) (stepDiff_nonneg hx hσ k)
  linarith

/-- **Counterexample to the convexity claim in the PGM proof (`main.tex:536`)**:
for `ε = 1 > 0`, there exists a non-negative, monotonically non-increasing, `1`-approximately
submodular function `f : Finset (Fin 2) → ℝ` whose Lovász extension `shiftedLovaszExtension f`
is strictly non-convex on `[0, 1]^2`. -/
theorem lovasz_not_convex_of_approx_bisubmodular :
    ∃ f : Finset (Fin 2) → ℝ,
      (∀ S, 0 ≤ f S) ∧ Antitone f ∧ IsApproxSubmodular f 1 ∧
      ¬ ConvexOn ℝ (unitCube 2) (shiftedLovaszExtension f) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S = ∅ then 2 else 1
  have hnn : ∀ S, 0 ≤ f S := fun S ↦ by dsimp [f]; split_ifs <;> norm_num
  have hanti : Antitone f := by
    intro A B hAB
    dsimp [f]
    by_cases hB : B = ∅
    · subst hB
      have hA : A = ∅ := Finset.subset_empty.mp hAB
      simp [hA]
    · simp only [hB, ↓reduceIte]
      split_ifs <;> norm_num
  have happrox : IsApproxSubmodular f 1 := by
    refine isApproxSubmodular_mk zero_le_one fun A B s _ _ ↦ ?_
    have hA1 : 1 ≤ f A ∧ f A ≤ 2 := by dsimp [f]; split_ifs <;> norm_num
    have hB1 : 1 ≤ f B ∧ f B ≤ 2 := by dsimp [f]; split_ifs <;> norm_num
    have hiA : f (insert s A) = 1 := by simp [f]
    have hiB : f (insert s B) = 1 := by simp [f]
    rw [hiA, hiB]
    linarith
  refine ⟨f, hnn, hanti, happrox, fun hconv ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := indicatorVec {0}
  let e1 : EuclideanSpace ℝ (Fin 2) := indicatorVec {1}
  have he0 : e0 ∈ unitCube 2 := indicatorVec_mem_unitCube {0}
  have he1 : e1 ∈ unitCube 2 := indicatorVec_mem_unitCube {1}
  have hineq := hconv.2 he0 he1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hval0 : shiftedLovaszExtension f e0 = 1 := by
    rw [shiftedLovaszExtension_indicator]
    simp [f]
  have hval1 : shiftedLovaszExtension f e1 = 1 := by
    rw [shiftedLovaszExtension_indicator]
    simp [f]
  let mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
  have hmid_coord : ∀ i : Fin 2, mid i = 1 / 2 := by
    intro i
    fin_cases i
    · simp [mid, e0, e1, indicatorVec_apply]
    · simp [mid, e0, e1, indicatorVec_apply]
  have hmid_val : shiftedLovaszExtension f mid = 3 / 2 := by
    rw [shiftedLovaszExtension_eq, lovaszExtension_eq_along, lovaszAlong_eq_sum]
    simp only [hmid_coord, Fin.sum_univ_two]
    have h0 : permPrefix (descSort mid) 0 = ∅ := permPrefix_zero _
    have h1 : permPrefix (descSort mid) 1 = {descSort mid 0} := by
      have hs := permPrefix_succ (descSort mid) 0
      rw [Fin.val_zero, Nat.zero_add, permPrefix_zero] at hs
      rw [hs]; ext; simp
    have h2 : permPrefix (descSort mid) 2 = Finset.univ := permPrefix_full _
    have hne1 : ({descSort mid 0} : Finset (Fin 2)) ≠ ∅ := Finset.singleton_ne_empty _
    have hne2 : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, h0, h1, h2]
    simp only [f, ↓reduceIte, hne1, hne2]
    norm_num
  have hmid_eq : (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1 = mid := rfl
  rw [hmid_eq, hmid_val, hval0, hval1] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

end LovaszTheory

/-! ## Projected Subgradient Method (Algorithm `Algo:PGM`) -/

section PGMAlgorithm

variable {d : ℕ}

/-- Coordinate-wise clipping projection `clip(x, 0, 1)` onto the unit hypercube `[0, 1]^d`
(Algorithm `Algo:PGM`, `main.tex:499`). -/
noncomputable def clipUnitCube (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ max 0 (min 1 (x i))

private theorem clipUnitCube_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    clipUnitCube x i = max 0 (min 1 (x i)) := rfl

/-- `clipUnitCube` is a Pythagorean projection onto `unitCube d`, enabling direct application
of `Cslib.MachineLearning.OnlineLearning.OCO.ogd_sum_inner_le_of_const`. -/
theorem isPythagoreanProjection_clipUnitCube :
    IsPythagoreanProjection (unitCube d) (clipUnitCube (d := d)) where
  mem y := mem_unitCube_iff.mpr fun i ↦ by
    rw [clipUnitCube_apply]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  norm_sub_le y z hz := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, clipUnitCube_apply, Real.norm_eq_abs, sq_abs]
    have hz0 := ((mem_unitCube_iff.mp hz) i).1
    have hz1 := ((mem_unitCube_iff.mp hz) i).2
    rcases le_total (y i) 0 with hy0 | hy0
    · have hmin : min 1 (y i) = y i := min_eq_right (hy0.trans zero_le_one)
      rw [hmin, max_eq_left hy0]
      nlinarith
    · rcases le_total (y i) 1 with hy1 | hy1
      · rw [min_eq_right hy1, max_eq_right hy0]
      · rw [min_eq_left hy1, max_eq_right zero_le_one]
        nlinarith

/-- Euclidean diameter of the unit hypercube `[0, 1]^d` is at most `R = √d` (`main.tex:478`). -/
theorem unitCube_diam_le {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    ‖x - y‖ ≤ Real.sqrt (d : ℝ) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg d),
    EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hx0 := ((mem_unitCube_iff.mp hx) i).1
      have hx1 := ((mem_unitCube_iff.mp hx) i).2
      have hy0 := ((mem_unitCube_iff.mp hy) i).1
      have hy1 := ((mem_unitCube_iff.mp hy) i).2
      nlinarith
    _ = (d : ℝ) := by simp

/-- Projected Subgradient Method iterates (`main.tex:485-500`) using `OCO.ogd` with constant step
size `η = √d / (L · √T)`. -/
noncomputable def pgmIterates (f : Finset (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (L : ℝ) (T : ℕ) : ℕ → EuclideanSpace ℝ (Fin d) :=
  ogd clipUnitCube (fun _ ↦ Real.sqrt (d : ℝ) / (L * Real.sqrt (T : ℝ)))
    (fun _ x ↦ lovaszSubgradient f x) x₀

/-- Best iterate `x̂` across `t ∈ {0, ..., T - 1}` minimizing `shiftedLovaszExtension f`
(`main.tex:502`, `main.tex:537`). -/
noncomputable def pgmBestIterate (f : Finset (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (L : ℝ) {T : ℕ} (hT : 0 < T) : EuclideanSpace ℝ (Fin d) :=
  pgmIterates f x₀ L T
    ((Finset.exists_min_image (Finset.range T)
      (fun t ↦ shiftedLovaszExtension f (pgmIterates f x₀ L T t))
      (Finset.nonempty_range_iff.mpr hT.ne')).choose)

/-- `pgmBestIterate` achieves the minimum `shiftedLovaszExtension` value over `t < T`. -/
theorem pgmBestIterate_le (f : Finset (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (L : ℝ) {T : ℕ} (hT : 0 < T) {t : ℕ} (ht : t < T) :
    shiftedLovaszExtension f (pgmBestIterate f x₀ L hT) ≤
      shiftedLovaszExtension f (pgmIterates f x₀ L T t) := by
  unfold pgmBestIterate
  exact (Finset.exists_min_image (Finset.range T)
    (fun s ↦ shiftedLovaszExtension f (pgmIterates f x₀ L T s))
    (Finset.nonempty_range_iff.mpr hT.ne')).choose_spec.2 t (Finset.mem_range.mpr ht)

/-- `pgmBestIterate` remains in the unit hypercube `[0, 1]^d`. -/
theorem pgmBestIterate_mem (f : Finset (Fin d) → ℝ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ unitCube d) (L : ℝ) {T : ℕ} (hT : 0 < T) :
    pgmBestIterate f x₀ L hT ∈ unitCube d :=
  ogd_mem isPythagoreanProjection_clipUnitCube hx₀ _

/-- Rounded discrete solution `lovaszRound f (pgmBestIterate ...)` (`main.tex:504-506`,
`main.tex:537`). -/
noncomputable def pgmRounded (f : Finset (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (L : ℝ) {T : ℕ} (hT : 0 < T) : Finset (Fin d) :=
  lovaszRound f (pgmBestIterate f x₀ L hT)

/-- Core continuous + discrete PGM bound for `ε`-approximately submodular functions on `Fin d`
(directly calling `Cslib.MachineLearning.OnlineLearning.OCO.ogd_sum_inner_le_of_const`). -/
theorem pgm_approx_submodular_bound {f : Finset (Fin d) → ℝ} {ε L : ℝ}
    (hf : IsApproxSubmodular f ε) (hd : 0 < d) (hL : 0 < L)
    (hG : ∀ x ∈ unitCube d, ‖lovaszSubgradient f x‖ ≤ L)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ unitCube d)
    {T : ℕ} (hT : 0 < T) (S : Finset (Fin d)) :
    f (pgmRounded f x₀ L hT) ≤
      f S + Real.sqrt (d : ℝ) * L / Real.sqrt (T : ℝ) + (d : ℝ) * ε := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hRpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTr
  let η : ℝ := Real.sqrt (d : ℝ) / (L * Real.sqrt (T : ℝ))
  have hη : 0 < η := div_pos hRpos (mul_pos hL hsqrtT)
  have hmem : ∀ t, pgmIterates f x₀ L T t ∈ unitCube d :=
    ogd_mem isPythagoreanProjection_clipUnitCube hx₀
  let u : EuclideanSpace ℝ (Fin d) := indicatorVec S
  have hu : u ∈ unitCube d := indicatorVec_mem_unitCube S
  have hsum_sub :
      ∑ t ∈ Finset.range T,
        (shiftedLovaszExtension f (pgmIterates f x₀ L T t) - shiftedLovaszExtension f u) ≤
      (∑ t ∈ Finset.range T,
        ⟪lovaszSubgradient f (pgmIterates f x₀ L T t), pgmIterates f x₀ L T t - u⟫) +
        (T : ℝ) * ((d : ℝ) * ε) := by
    have hpt : ∀ t ∈ Finset.range T,
        shiftedLovaszExtension f (pgmIterates f x₀ L T t) - shiftedLovaszExtension f u ≤
          ⟪lovaszSubgradient f (pgmIterates f x₀ L T t), pgmIterates f x₀ L T t - u⟫ +
            (d : ℝ) * ε := by
      intro t _
      have h := lovasz_approx_subgradient_ineq hf (pgmIterates f x₀ L T t) hu
      rw [← neg_sub (pgmIterates f x₀ L T t) u, inner_neg_right] at h
      linarith
    calc
      ∑ t ∈ Finset.range T,
          (shiftedLovaszExtension f (pgmIterates f x₀ L T t) - shiftedLovaszExtension f u)
        ≤ ∑ t ∈ Finset.range T,
            (⟪lovaszSubgradient f (pgmIterates f x₀ L T t), pgmIterates f x₀ L T t - u⟫ +
              (d : ℝ) * ε) := Finset.sum_le_sum hpt
      _ = (∑ t ∈ Finset.range T,
            ⟪lovaszSubgradient f (pgmIterates f x₀ L T t), pgmIterates f x₀ L T t - u⟫) +
            (T : ℝ) * ((d : ℝ) * ε) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hogd := ogd_sum_inner_le_of_const
    (grad := fun _ x ↦ lovaszSubgradient f x) (x₀ := x₀)
    isPythagoreanProjection_clipUnitCube hη hu T
  have h1 : ‖x₀ - u‖ ^ 2 / (2 * η) ≤ Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) / 2 := by
    have hdiam : ‖x₀ - u‖ ^ 2 ≤ (Real.sqrt (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (unitCube_diam_le hx₀ hu) 2
    calc
      ‖x₀ - u‖ ^ 2 / (2 * η) ≤ (Real.sqrt (d : ℝ)) ^ 2 / (2 * η) := by gcongr
      _ = Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) / 2 := by
        dsimp only [η]; field_simp
  have h2 : η * (∑ t ∈ Finset.range T, ‖lovaszSubgradient f (pgmIterates f x₀ L T t)‖ ^ 2) / 2 ≤
      Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) / 2 := by
    have hgs : ∑ t ∈ Finset.range T, ‖lovaszSubgradient f (pgmIterates f x₀ L T t)‖ ^ 2 ≤
        (T : ℝ) * L ^ 2 := by
      calc
        ∑ t ∈ Finset.range T, ‖lovaszSubgradient f (pgmIterates f x₀ L T t)‖ ^ 2
          ≤ ∑ _t ∈ Finset.range T, L ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hG _ (hmem t)) 2
        _ = (T : ℝ) * L ^ 2 := by simp
    have hdivT : (T : ℝ) / Real.sqrt (T : ℝ) = Real.sqrt (T : ℝ) := by
      rw [div_eq_iff hsqrtT.ne', Real.mul_self_sqrt hTr.le]
    have hid : η * ((T : ℝ) * L ^ 2) = Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) := by
      calc
        η * ((T : ℝ) * L ^ 2) = Real.sqrt (d : ℝ) * L * ((T : ℝ) / Real.sqrt (T : ℝ)) := by
          dsimp only [η]; field_simp
        _ = Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) := by rw [hdivT]
    have := mul_le_mul_of_nonneg_left hgs hη.le
    linarith
  have hsum_best :
      (T : ℝ) * (shiftedLovaszExtension f (pgmBestIterate f x₀ L hT) - shiftedLovaszExtension f u) ≤
      ∑ t ∈ Finset.range T,
        (shiftedLovaszExtension f (pgmIterates f x₀ L T t) - shiftedLovaszExtension f u) := by
    calc
      (T : ℝ) * (shiftedLovaszExtension f (pgmBestIterate f x₀ L hT) - shiftedLovaszExtension f u)
        = ∑ _t ∈ Finset.range T,
            (shiftedLovaszExtension f (pgmBestIterate f x₀ L hT) - shiftedLovaszExtension f u) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T,
            (shiftedLovaszExtension f (pgmIterates f x₀ L T t) - shiftedLovaszExtension f u) :=
          Finset.sum_le_sum fun t ht ↦
            sub_le_sub_right (pgmBestIterate_le f x₀ L hT (Finset.mem_range.mp ht)) _
  have hbest_mul :
      (T : ℝ) * (shiftedLovaszExtension f (pgmBestIterate f x₀ L hT) - shiftedLovaszExtension f u) ≤
        Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) + (T : ℝ) * ((d : ℝ) * ε) := by
    have hinner_le :
        ∑ t ∈ Finset.range T,
          ⟪lovaszSubgradient f (pgmIterates f x₀ L T t), pgmIterates f x₀ L T t - u⟫ ≤
        Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) := by
      change η * (∑ t ∈ Finset.range T,
        ‖lovaszSubgradient f (ogd clipUnitCube (fun _ ↦ η) (fun _ x ↦ lovaszSubgradient f x) x₀ t)‖
          ^ 2) / 2 ≤ Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) / 2 at h2
      change ∑ t ∈ Finset.range T,
          ⟪lovaszSubgradient f
            (ogd clipUnitCube (fun _ ↦ η) (fun _ x ↦ lovaszSubgradient f x) x₀ t),
            ogd clipUnitCube (fun _ ↦ η) (fun _ x ↦ lovaszSubgradient f x) x₀ t - u⟫ ≤ _
      linarith
    linarith
  have hbest_div :
      shiftedLovaszExtension f (pgmBestIterate f x₀ L hT) - shiftedLovaszExtension f u ≤
        Real.sqrt (d : ℝ) * L / Real.sqrt (T : ℝ) + (d : ℝ) * ε := by
    have hdivT : (T : ℝ) / Real.sqrt (T : ℝ) = Real.sqrt (T : ℝ) := by
      rw [div_eq_iff hsqrtT.ne', Real.mul_self_sqrt hTr.le]
    have hrew : (T : ℝ) * (Real.sqrt (d : ℝ) * L / Real.sqrt (T : ℝ) + (d : ℝ) * ε) =
        Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) + (T : ℝ) * ((d : ℝ) * ε) := by
      calc
        (T : ℝ) * (Real.sqrt (d : ℝ) * L / Real.sqrt (T : ℝ) + (d : ℝ) * ε)
          = Real.sqrt (d : ℝ) * L * ((T : ℝ) / Real.sqrt (T : ℝ)) + (T : ℝ) * ((d : ℝ) * ε) := by
            ring
        _ = Real.sqrt (d : ℝ) * L * Real.sqrt (T : ℝ) + (T : ℝ) * ((d : ℝ) * ε) := by
            rw [hdivT]
    have hle_mul : (T : ℝ) *
        (shiftedLovaszExtension f (pgmBestIterate f x₀ L hT) - shiftedLovaszExtension f u) ≤
        (T : ℝ) * (Real.sqrt (d : ℝ) * L / Real.sqrt (T : ℝ) + (d : ℝ) * ε) := by
      rw [hrew]; exact hbest_mul
    exact le_of_mul_le_mul_left hle_mul hTr
  have hround := lovaszRound_le_shiftedLovaszExtension f (pgmBestIterate_mem f hx₀ L hT)
  have hind_u : shiftedLovaszExtension f u = f S := shiftedLovaszExtension_indicator f S
  change f (lovaszRound f (pgmBestIterate f x₀ L hT)) ≤ _
  linarith

end PGMAlgorithm

/-! ## Biset Formulation of PGM Guarantees (`main.tex:527-538`) -/

section BisetPGM

variable {m r : ℕ}

/-- Canonical equivalence `Fin m ⊕ Fin r ≃ Fin (m + r)`. -/
def sumFinEquiv (m r : ℕ) : Fin m ⊕ Fin r ≃ Fin (m + r) :=
  finSumFinEquiv

/-- Convert a pair `(S, P) : Finset (Fin m) × Finset (Fin r)` into `Finset (Fin (m + r))`. -/
def bisetToFin (S : Finset (Fin m)) (P : Finset (Fin r)) : Finset (Fin (m + r)) :=
  (joinSumFinset S P).map (sumFinEquiv m r).toEmbedding

/-- Convert `A : Finset (Fin (m + r))` back into `(S, P) : Finset (Fin m) × Finset (Fin r)`. -/
noncomputable def finToBiset (A : Finset (Fin (m + r))) : Finset (Fin m) × Finset (Fin r) :=
  splitSumFinset (A.map (sumFinEquiv m r).symm.toEmbedding)

@[simp]
theorem finToBiset_bisetToFin (S : Finset (Fin m)) (P : Finset (Fin r)) :
    finToBiset (bisetToFin S P) = (S, P) := by
  simp [finToBiset, bisetToFin, Finset.map_map]

@[simp]
theorem bisetToFin_finToBiset (A : Finset (Fin (m + r))) :
    bisetToFin (finToBiset A).1 (finToBiset A).2 = A := by
  simp [finToBiset, bisetToFin, Finset.map_map]

/-- View a biset function `R : Finset (Fin m) → Finset (Fin r) → ℝ` on `Finset (Fin (m + r))`. -/
noncomputable def uncurryFin (R : Finset (Fin m) → Finset (Fin r) → ℝ)
    (A : Finset (Fin (m + r))) : ℝ :=
  R (finToBiset A).1 (finToBiset A).2

@[simp]
theorem uncurryFin_bisetToFin (R : Finset (Fin m) → Finset (Fin r) → ℝ)
    (S : Finset (Fin m)) (P : Finset (Fin r)) :
    uncurryFin R (bisetToFin S P) = R S P := by
  simp [uncurryFin]

/-- `IsApproxBisubmodular R ε` transfers directly to `IsApproxSubmodular (uncurryFin R) ε`. -/
theorem isApproxSubmodular_uncurryFin {R : Finset (Fin m) → Finset (Fin r) → ℝ} {ε : ℝ}
    (hR : IsApproxBisubmodular R ε) :
    IsApproxSubmodular (uncurryFin R) ε := by
  have hsum := (isApproxBisubmodular_iff_uncurrySum R ε).mp hR
  refine isApproxSubmodular_mk hsum.nonneg fun A B e hAB he ↦ ?_
  let e' : Fin m ⊕ Fin r := (sumFinEquiv m r).symm e
  have hAB' : A.map (sumFinEquiv m r).symm.toEmbedding ⊆
      B.map (sumFinEquiv m r).symm.toEmbedding := Finset.map_subset_map.mpr hAB
  have he' : e' ∉ B.map (sumFinEquiv m r).symm.toEmbedding := by
    simpa [e'] using he
  have hstep := hsum.marginal_ge e' hAB' he'
  have hins : ∀ X : Finset (Fin (m + r)),
      (insert e X).map (sumFinEquiv m r).symm.toEmbedding =
        insert e' (X.map (sumFinEquiv m r).symm.toEmbedding) := fun X ↦ by
    simp [e']
  have huncurry : ∀ X : Finset (Fin m ⊕ Fin r),
      uncurrySum R X = R (splitSumFinset X).1 (splitSumFinset X).2 := fun X ↦ by
    rw [← uncurrySum_joinSumFinset R (splitSumFinset X).1 (splitSumFinset X).2,
      joinSumFinset_splitSumFinset]
  simpa only [uncurryFin, finToBiset, huncurry, hins] using hstep

/-- Discrete biset allocation `(Ŝ, P̂)` returned by PGM + Lovász prefix rounding. -/
noncomputable def pgmBisetRounded (R : Finset (Fin m) → Finset (Fin r) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (m + r))) (L : ℝ) {T : ℕ} (hT : 0 < T) :
    Finset (Fin m) × Finset (Fin r) :=
  finToBiset (pgmRounded (uncurryFin R) x₀ L hT)

/-- **Repaired PGM Approximation Guarantee (Unnamed Theorem, `main.tex:527-538`)**:
for *any* `ε`-approximately bisubmodular regret function `R` (without requiring monotonicity)
with subgradient norm bound `L > 0`, PGM with step size `η = √(m + r) / (L · √T)` and Lovász
prefix rounding returns `(Ŝ, P̂)` satisfying
`R(Ŝ, P̂) ≤ R(S, P) + √(m + r) · L / √T + (m + r) · ε` for all `S, P`. -/
theorem theorem_pgm_approx_bisubmodular {R : Finset (Fin m) → Finset (Fin r) → ℝ} {ε L : ℝ}
    (hR : IsApproxBisubmodular R ε) (hd : 0 < m + r) (hL : 0 < L)
    (hG : ∀ x ∈ unitCube (m + r), ‖lovaszSubgradient (uncurryFin R) x‖ ≤ L)
    {x₀ : EuclideanSpace ℝ (Fin (m + r))} (hx₀ : x₀ ∈ unitCube (m + r))
    {T : ℕ} (hT : 0 < T) (S : Finset (Fin m)) (P : Finset (Fin r)) :
    let res := pgmBisetRounded R x₀ L hT
    R res.1 res.2 ≤ R S P + Real.sqrt ((m + r : ℕ) : ℝ) * L / Real.sqrt (T : ℝ) +
      ((m + r : ℕ) : ℝ) * ε := by
  have h := pgm_approx_submodular_bound (isApproxSubmodular_uncurryFin hR) hd hL hG hx₀ hT
    (bisetToFin S P)
  simpa only [pgmBisetRounded, uncurryFin, finToBiset_bisetToFin] using h

/-- **Exact-Bisubmodular PGM Approximation Guarantee (`ε = 0`, `main.tex:527-538`)**:
when `R` is exactly (`0`-approximately) bisubmodular, the Lovász extension is convex and PGM
achieves `R(Ŝ, P̂) ≤ R(S, P) + √(m + r) · L / √T` with explicit constant `1`. -/
theorem theorem_pgm_exact_bisubmodular {R : Finset (Fin m) → Finset (Fin r) → ℝ} {L : ℝ}
    (hR : IsApproxBisubmodular R 0) (hd : 0 < m + r) (hL : 0 < L)
    (hG : ∀ x ∈ unitCube (m + r), ‖lovaszSubgradient (uncurryFin R) x‖ ≤ L)
    {x₀ : EuclideanSpace ℝ (Fin (m + r))} (hx₀ : x₀ ∈ unitCube (m + r))
    {T : ℕ} (hT : 0 < T) (S : Finset (Fin m)) (P : Finset (Fin r)) :
    let res := pgmBisetRounded R x₀ L hT
    R res.1 res.2 ≤ R S P + Real.sqrt ((m + r : ℕ) : ℝ) * L / Real.sqrt (T : ℝ) := by
  have h := theorem_pgm_approx_bisubmodular hR hd hL hG hx₀ hT S P
  simpa only [mul_zero, add_zero] using h

/-- **Literal Antitone PGM Guarantee (`main.tex:527-533`)**:
when `R` is monotonically non-increasing on `2^{Fin m} × 2^{Fin r}`, Lovász prefix rounding
evaluates the full prefix `(univ, univ)`, so `R(Ŝ, P̂) ≤ R(S, P) ≤ R(S, P) + √(m+r) · L / √T`
holds for every `S, P` (even for `ε > 0`, though the paper's intermediate convexity claim in
`main.tex:536` fails for `ε > 0` as shown in `lovasz_not_convex_of_approx_bisubmodular`). -/
theorem theorem_pgm_antitone_literal {R : Finset (Fin m) → Finset (Fin r) → ℝ} {L : ℝ}
    (hanti : IsAntitoneBiset R) (hL : 0 ≤ L)
    (x₀ : EuclideanSpace ℝ (Fin (m + r))) {T : ℕ} (hT : 0 < T)
    (S : Finset (Fin m)) (P : Finset (Fin r)) :
    let res := pgmBisetRounded R x₀ L hT
    R res.1 res.2 ≤ R S P + Real.sqrt ((m + r : ℕ) : ℝ) * L / Real.sqrt (T : ℝ) := by
  have hfull := lovaszRound_le_prefix (uncurryFin R) (pgmBestIterate (uncurryFin R) x₀ L hT)
    ⟨m + r, Nat.lt_succ_self _⟩
  rw [permPrefix_full] at hfull
  have hle_univ : uncurryFin R Finset.univ ≤ R S P := by
    rw [uncurryFin]
    have hmap_univ : (Finset.univ : Finset (Fin (m + r))).map (sumFinEquiv m r).symm.toEmbedding =
        Finset.univ := by
      ext z
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding, iff_true]
      exact ⟨sumFinEquiv m r z, by simp⟩
    have hsub1 : S ⊆ (finToBiset (Finset.univ : Finset (Fin (m + r)))).1 := by
      intro b _
      rw [finToBiset, hmap_univ]
      have hins : insert (Sum.inl b : Fin m ⊕ Fin r) Finset.univ = Finset.univ :=
        Finset.insert_eq_of_mem (Finset.mem_univ _)
      have hsp := congrArg (fun X ↦ (splitSumFinset X).1) hins
      rw [splitSumFinset_insert_inl] at hsp
      exact hsp ▸ Finset.mem_insert_self b _
    have hsub2 : P ⊆ (finToBiset (Finset.univ : Finset (Fin (m + r)))).2 := by
      intro v _
      rw [finToBiset, hmap_univ]
      have hins : insert (Sum.inr v : Fin m ⊕ Fin r) Finset.univ = Finset.univ :=
        Finset.insert_eq_of_mem (Finset.mem_univ _)
      have hsp := congrArg (fun X ↦ (splitSumFinset X).2) hins
      rw [splitSumFinset_insert_inr] at hsp
      exact hsp ▸ Finset.mem_insert_self v _
    exact hanti hsub1 hsub2
  have hnn : 0 ≤ Real.sqrt ((m + r : ℕ) : ℝ) * L / Real.sqrt (T : ℝ) := by positivity
  change uncurryFin R (pgmRounded (uncurryFin R) x₀ L hT) ≤ _
  dsimp only [pgmRounded]
  linarith

end BisetPGM

/-! ## Theorem `Th:TC1`: Time and Space Complexity of Algorithm `Algo:PGM` -/

section PGMComplexity

/-- Operation-count model matching the line-by-line complexity analysis of Algorithm `Algo:PGM`
(`main.tex:519-525`): `n` advertisers, `m` slots, `r` seeds, `t` trajectories, `T` subgradient
iterations, assuming at most `m` while-loop passes per advertiser (`m ≥ r`). -/
def pgmTimeOps (n m r t T : ℕ) : ℕ :=
  let evalCost := m * t + r * t + m * r * t
  let sortCost := m * m + r * r
  let innerIterCost := sortCost + m * evalCost + r * evalCost + (m + r)
  let roundCost := (m + r) * (m * evalCost + r * evalCost)
  let updateCost := m + r
  1 + n * (m + r) + n * m * (T * innerIterCost + roundCost + updateCost)

/-- Space-cell model matching the space complexity analysis of Algorithm `Algo:PGM`
(`main.tex:521-525`): per-advertiser vectors (`O(m + r)`), temporary sets (`O(m + r)`),
iteration history (`T`), and global available sets (`m + r`). -/
def pgmSpaceCells (n m r T : ℕ) : ℕ :=
  n * (4 * (m + r) + T) + (m + r)

/-- **Theorem `Th:TC1` (Time Complexity)** (`main.tex:523-525`):
under `1 ≤ n, 1 ≤ r ≤ m, 1 ≤ t, 1 ≤ T`, `pgmTimeOps n m r t T` is
`O(T·m³·n·r·t + T·m²·n·r²·t + m⁴·n·r·t + m³·n·r²·t + m²·n·r³·t)`. -/
theorem theorem_pgm_time_complexity :
    ∃ C : ℕ, ∀ n m r t T : ℕ, 1 ≤ n → 1 ≤ r → r ≤ m → 1 ≤ t → 1 ≤ T →
      pgmTimeOps n m r t T ≤
        C * (T * m ^ 3 * n * r * t + T * m ^ 2 * n * r ^ 2 * t +
          m ^ 4 * n * r * t + m ^ 3 * n * r ^ 2 * t + m ^ 2 * n * r ^ 3 * t) := by
  refine ⟨16, fun n m r t T hn hr hrm ht hT ↦ ?_⟩
  have hm : 1 ≤ m := hr.trans hrm
  unfold pgmTimeOps
  dsimp only
  have h1 : 1 ≤ T * m ^ 3 * n * r * t := by
    have : 0 < T * m ^ 3 * n * r * t :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hT (pow_pos (by omega) 3)) hn) hr) ht
    omega
  have h2 : n * m ≤ T * m ^ 3 * n * r * t := by
    have hrest : 1 ≤ T * m ^ 2 * r * t :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hT (pow_pos (by omega) 2)) hr) ht
    have hle := Nat.mul_le_mul_left (n * m) hrest
    have heq : n * m * (T * m ^ 2 * r * t) = T * m ^ 3 * n * r * t := by ring
    omega
  have h3 : n * r ≤ T * m ^ 3 * n * r * t := by
    have hrest : 1 ≤ T * m ^ 3 * t :=
      Nat.mul_pos (Nat.mul_pos hT (pow_pos (by omega) 3)) ht
    have hle := Nat.mul_le_mul_left (n * r) hrest
    have heq : n * r * (T * m ^ 3 * t) = T * m ^ 3 * n * r * t := by ring
    omega
  have h4 : n * m * (T * (m * m)) ≤ T * m ^ 3 * n * r * t := by
    have : n * m * (T * (m * m)) = T * m ^ 3 * n := by ring
    rw [this]
    have hrt : 1 ≤ r * t := Nat.mul_pos hr ht
    have hle := Nat.mul_le_mul_left (T * m ^ 3 * n) hrt
    have heq : T * m ^ 3 * n * (r * t) = T * m ^ 3 * n * r * t := by ring
    omega
  have h5 : n * m * (T * (r * r)) ≤ T * m ^ 2 * n * r ^ 2 * t := by
    have : n * m * (T * (r * r)) = T * m * n * r ^ 2 := by ring
    rw [this]
    have hmt : 1 ≤ m * t := Nat.mul_pos hm ht
    have hle : T * m * n * r ^ 2 * 1 ≤ T * m * n * r ^ 2 * (m * t) :=
      Nat.mul_le_mul_left _ hmt
    have heq : T * m * n * r ^ 2 * (m * t) = T * m ^ 2 * n * r ^ 2 * t := by ring
    omega
  have hmt : m * t ≤ m * r * t := by
    rw [mul_right_comm]
    exact Nat.le_mul_of_pos_right (m * t) hr
  have hrt : r * t ≤ m * r * t := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left (r * t) hm
  have heval : m * t + r * t + m * r * t ≤ 3 * (m * r * t) := by omega
  have h6 : n * m * (T * (m * (m * t + r * t + m * r * t))) ≤
      3 * (T * m ^ 3 * n * r * t) := by
    have hmul := Nat.mul_le_mul_left (n * m * T * m) heval
    have hL : n * m * (T * (m * (m * t + r * t + m * r * t))) =
        n * m * T * m * (m * t + r * t + m * r * t) := by ring
    have hR : n * m * T * m * (3 * (m * r * t)) = 3 * (T * m ^ 3 * n * r * t) := by ring
    omega
  have h7 : n * m * (T * (r * (m * t + r * t + m * r * t))) ≤
      3 * (T * m ^ 2 * n * r ^ 2 * t) := by
    have hmul := Nat.mul_le_mul_left (n * m * T * r) heval
    have hL : n * m * (T * (r * (m * t + r * t + m * r * t))) =
        n * m * T * r * (m * t + r * t + m * r * t) := by ring
    have hR : n * m * T * r * (3 * (m * r * t)) = 3 * (T * m ^ 2 * n * r ^ 2 * t) := by ring
    omega
  have h8 : n * m * (T * (m + r)) ≤ 2 * (T * m ^ 3 * n * r * t) := by
    have hmr : m + r ≤ 2 * m := by omega
    have hmul := Nat.mul_le_mul_left (n * m * T) hmr
    have hL : n * m * (T * (m + r)) = n * m * T * (m + r) := by ring
    have hR : n * m * T * (2 * m) = 2 * (T * m ^ 2 * n) := by ring
    have hstep : T * m ^ 2 * n ≤ T * m ^ 3 * n * r * t := by
      have hmrt : 1 ≤ m * r * t := Nat.mul_pos (Nat.mul_pos hm hr) ht
      have := Nat.mul_le_mul_left (T * m ^ 2 * n) hmrt
      have heq : T * m ^ 2 * n * (m * r * t) = T * m ^ 3 * n * r * t := by ring
      omega
    omega
  have h9 : n * m * ((m + r) * (m * (m * t + r * t + m * r * t))) ≤
      3 * (m ^ 4 * n * r * t + m ^ 3 * n * r ^ 2 * t) := by
    have hmul := Nat.mul_le_mul_left (n * m * (m + r) * m) heval
    have hL : n * m * ((m + r) * (m * (m * t + r * t + m * r * t))) =
        n * m * (m + r) * m * (m * t + r * t + m * r * t) := by ring
    have hR : n * m * (m + r) * m * (3 * (m * r * t)) =
        3 * (m ^ 4 * n * r * t + m ^ 3 * n * r ^ 2 * t) := by ring
    omega
  have h10 : n * m * ((m + r) * (r * (m * t + r * t + m * r * t))) ≤
      3 * (m ^ 3 * n * r ^ 2 * t + m ^ 2 * n * r ^ 3 * t) := by
    have hmul := Nat.mul_le_mul_left (n * m * (m + r) * r) heval
    have hL : n * m * ((m + r) * (r * (m * t + r * t + m * r * t))) =
        n * m * (m + r) * r * (m * t + r * t + m * r * t) := by ring
    have hR : n * m * (m + r) * r * (3 * (m * r * t)) =
        3 * (m ^ 3 * n * r ^ 2 * t + m ^ 2 * n * r ^ 3 * t) := by ring
    omega
  have h11 : n * m * (m + r) ≤ 2 * (m ^ 4 * n * r * t) := by
    have hmr : m + r ≤ 2 * m := by omega
    have hmul := Nat.mul_le_mul_left (n * m) hmr
    have hstep : m ^ 2 * n ≤ m ^ 4 * n * r * t := by
      have hm2rt : 1 ≤ m ^ 2 * r * t := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) hr) ht
      have := Nat.mul_le_mul_left (m ^ 2 * n) hm2rt
      have heq : m ^ 2 * n * (m ^ 2 * r * t) = m ^ 4 * n * r * t := by ring
      omega
    have hR : n * m * (2 * m) = 2 * (m ^ 2 * n) := by ring
    omega
  have hexpand :
      1 + n * (m + r) + n * m *
        (T * (m * m + r * r + m * (m * t + r * t + m * r * t) +
            r * (m * t + r * t + m * r * t) + (m + r)) +
          (m + r) * (m * (m * t + r * t + m * r * t) + r * (m * t + r * t + m * r * t)) +
          (m + r)) =
      1 + n * m + n * r +
        n * m * (T * (m * m)) + n * m * (T * (r * r)) +
        n * m * (T * (m * (m * t + r * t + m * r * t))) +
        n * m * (T * (r * (m * t + r * t + m * r * t))) +
        n * m * (T * (m + r)) +
        n * m * ((m + r) * (m * (m * t + r * t + m * r * t))) +
        n * m * ((m + r) * (r * (m * t + r * t + m * r * t))) +
        n * m * (m + r) := by ring
  rw [hexpand]
  omega

/-- **Theorem `Th:TC1` (Space Complexity)** (`main.tex:523-525`):
for all `1 ≤ n`, `pgmSpaceCells n m r T` is `O(n · (m + r + T))`. -/
theorem theorem_pgm_space_complexity :
    ∃ C : ℕ, ∀ n m r T : ℕ, 1 ≤ n → pgmSpaceCells n m r T ≤ C * (n * (m + r + T)) := by
  refine ⟨5, fun n m r T hn ↦ ?_⟩
  unfold pgmSpaceCells
  have hmr : m + r ≤ n * (m + r) := Nat.le_mul_of_pos_left (m + r) hn
  nlinarith

/-- Unconditional non-degenerate witness showing the hypotheses of
`theorem_pgm_exact_bisubmodular` are jointly inhabited on `Fin 2 × Fin 1` (`m = 2, r = 1`). -/
theorem pgm_hypotheses_nonvacuous :
    ∃ (R : Finset (Fin 2) → Finset (Fin 1) → ℝ) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 + 1))),
      IsApproxBisubmodular R 0 ∧ 0 < L ∧
      (∀ x ∈ unitCube (2 + 1), ‖lovaszSubgradient (uncurryFin R) x‖ ≤ L) ∧
      x₀ ∈ unitCube (2 + 1) := by
  let R : Finset (Fin 2) → Finset (Fin 1) → ℝ := fun S P ↦ 3 - (S.card : ℝ) - (P.card : ℝ)
  have hR : IsApproxBisubmodular R 0 := by
    refine isApproxBisubmodular_mk le_rfl (fun X₁ X₁' X₂ X₂' x h₁ _ hx ↦ ?_)
      (fun X₁ X₁' X₂ X₂' y _ h₂ hy ↦ ?_)
    · have hx1 : x ∉ X₁ := fun h ↦ hx (h₁ h)
      simp only [R, Finset.card_insert_of_notMem hx1, Finset.card_insert_of_notMem hx, Nat.cast_add,
        Nat.cast_one]
      linarith
    · have hy1 : y ∉ X₂ := fun h ↦ hy (h₂ h)
      simp only [R, Finset.card_insert_of_notMem hy1, Finset.card_insert_of_notMem hy, Nat.cast_add,
        Nat.cast_one]
      linarith
  let x₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun _ ↦ 1 / 2
  have hx₀ : x₀ ∈ unitCube 3 := mem_unitCube_iff.mpr fun _ ↦ by
    change 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1
    norm_num
  refine ⟨R, 3, x₀, hR, by norm_num, fun x _ ↦ ?_, hx₀⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin 3, ‖lovaszSubgradient (uncurryFin R) x i‖ ^ 2 ≤ 1 := by
    intro i
    rw [lovaszSubgradient_eq, lovaszGradAlong_apply]
    let σ := descSort x
    let k := σ.symm i
    have hnot : σ k ∉ permPrefix σ k.val := apply_notMem_permPrefix σ k
    have hsucc : permPrefix σ (k.val + 1) = insert (σ k) (permPrefix σ k.val) :=
      permPrefix_succ σ k
    have hval :
        uncurryFin R (permPrefix σ (k.val + 1)) - uncurryFin R (permPrefix σ k.val) = -1 := by
      rw [hsucc, uncurryFin, uncurryFin]
      dsimp only [finToBiset, R]
      let X := (permPrefix σ k.val).map (sumFinEquiv 2 1).symm.toEmbedding
      have hmap : (insert (σ k) (permPrefix σ k.val)).map (sumFinEquiv 2 1).symm.toEmbedding =
          insert ((sumFinEquiv 2 1).symm (σ k)) X := by
        simp [X]
      have hnot' : (sumFinEquiv 2 1).symm (σ k) ∉ X := by
        simpa [X] using hnot
      rw [hmap]
      cases he : (sumFinEquiv 2 1).symm (σ k) with
      | inl a =>
        rw [splitSumFinset_insert_inl]
        have ha : a ∉ (splitSumFinset X).1 := by
          intro hmem
          have hsp : splitSumFinset (insert (Sum.inl a) X) = splitSumFinset X := by
            rw [splitSumFinset_insert_inl, Finset.insert_eq_of_mem hmem]
          have hjoin := congrArg (fun p ↦ joinSumFinset p.1 p.2) hsp
          rw [joinSumFinset_splitSumFinset, joinSumFinset_splitSumFinset] at hjoin
          have hin : Sum.inl a ∈ X := hjoin ▸ Finset.mem_insert_self _ _
          exact hnot' (he.symm ▸ hin)
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        ring
      | inr b =>
        rw [splitSumFinset_insert_inr]
        have hb : b ∉ (splitSumFinset X).2 := by
          intro hmem
          have hsp : splitSumFinset (insert (Sum.inr b) X) = splitSumFinset X := by
            rw [splitSumFinset_insert_inr, Finset.insert_eq_of_mem hmem]
          have hjoin := congrArg (fun p ↦ joinSumFinset p.1 p.2) hsp
          rw [joinSumFinset_splitSumFinset, joinSumFinset_splitSumFinset] at hjoin
          have hin : Sum.inr b ∈ X := hjoin ▸ Finset.mem_insert_self _ _
          exact hnot' (he.symm ▸ hin)
        rw [Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one]
        ring
    change ‖uncurryFin R (permPrefix σ (k.val + 1)) - uncurryFin R (permPrefix σ k.val)‖ ^ 2 ≤ 1
    rw [hval]
    norm_num
  calc
    ∑ i : Fin 3, ‖lovaszSubgradient (uncurryFin R) x i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ ≤ 3 ^ 2 := by norm_num

end PGMComplexity

end Papers.arxiv_2510_09084
