module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01825.CriticalAndConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Distance Degree Sequences `X_{n,d}^{\lambda}` (`Definition 4.1`)

This module formalizes `Definition 4.1` (repaired) of Mafunda (`arXiv:2509.01825`), defines the
admissibility predicate `EdgeExtremalAdmissible`, proves that `X_{n,d}^{\lambda}` satisfies
conditions `(B1)`–`(B6)` (`edgeConnLayerSeq_lambdaExtremalSeq`), evaluates its exact edge count
`seqF (lambdaExtremalSeq n d lam)` (`seqF_lambdaExtremalSeq`), and proves that
`G(X_{n,d}^{\lambda})` realizes a bipartite graph of order `n`, diameter `d`, and
edge-connectivity `λ` (`seqGraph_lambdaExtremalSeq_realizes`).

## Main declarations

- `Papers.arxiv_2509_01825.lambdaExtremalSeq`: the repaired extremal sequence
  `X_{n,d}^{\lambda}` (`Definition 4.1`).
- `Papers.arxiv_2509_01825.EdgeExtremalAdmissible`: parameter admissibility for `d ≥ 6`,
  `\lambda \in \{2, 3, 4\}`.
- `Papers.arxiv_2509_01825.edgeConnLayerSeq_lambdaExtremalSeq`: verification of `(B1)`–`(B6)`.
- `Papers.arxiv_2509_01825.seqF_lambdaExtremalSeq`: exact edge count `f(X_{n,d}^{\lambda})`.
- `Papers.arxiv_2509_01825.seqGraph_lambdaExtremalSeq_realizes`: realization of
  `G(X_{n,d}^{\lambda})`.

## Source correspondence

- Section 5.

## Formalization Notes

- `Definition 4.1` (`\label{def4.1}`, lines 424–425 & 448) and `Lemma 4.6` Claim 9 (line 552):
  1. For `\lambda = 2`, `d ≥ 6` even, `2n - 3d - 4` in the paper has the wrong sign for `+4`; the
     sum `n_{d-2} + n_{d-1}` equals `(2n - 3d + 4)/2` (`(1, 2)` when `2n = 3d + 2`, and
     `(\lceil(2n-3d+4)/4\rceil, \lfloor(2n-3d+4)/4\rfloor)` when `2n \ge 3d + 4`).
  2. For `\lambda = 4`, `d ≥ 6`, `n \ge 2d + 8` even, `n - 2d - 20` is a misprint for
     `n - 2d - 4`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Repaired Extremal Sequence `X_{n,d}^{\lambda}` (`Definition 4.1`) -/

/-- **Definition 4.1** (repaired): The extremal sequence `X_{n,d}^{\lambda}` of length `d + 1`
for `λ`-edge-connected bipartite graphs of order `n` and diameter `d ≥ 6`
(`\lambda \in \{2, 3, 4\}`). -/
def lambdaExtremalSeq (n d lam : ℕ) : Fin (d + 1) → ℕ :=
  fun i ↦
    if lam = 2 then
      if Odd d then
        if i.val = d then 1
        else if i.val + 1 = d then 2
        else if i.val + 3 = d then (2 * n - 3 * d + 3) / 4
        else if i.val + 2 = d then (2 * n - 3 * d + 5) / 4
        else if Even i.val then 1 else 2
      else
        if i.val = d then 1
        else if i.val + 2 = d then
          if 2 * n = 3 * d + 2 then 1 else (2 * n - 3 * d + 6) / 4
        else if i.val + 1 = d then
          if 2 * n = 3 * d + 2 then 2 else (2 * n - 3 * d + 4) / 4
        else if Even i.val then 1 else 2
    else if lam = 3 then
      if i.val = 0 ∨ i.val = d then 1
      else if i.val = 1 ∨ i.val + 1 = d then 3
      else if i.val + 3 = d then
        if n = 2 * d + 2 then 2
        else if Odd n then (n - 2 * d + 1) / 2
        else (n - 2 * d) / 2
      else if i.val + 2 = d then
        if n = 2 * d + 2 then 2
        else if Odd n then (n - 2 * d + 3) / 2
        else (n - 2 * d + 4) / 2
      else 2
    else
      if i.val = 0 ∨ i.val = d then 1
      else if i.val = 1 ∨ i.val + 1 = d then 4
      else if i.val = 2 then 3
      else if i.val + 3 = d then
        if n = 2 * d + 6 then 2
        else if Odd n then (n - 2 * d - 3) / 2
        else (n - 2 * d - 4) / 2
      else if i.val + 2 = d then
        if n = 2 * d + 6 then 3
        else if Odd n then (n - 2 * d + 1) / 2
        else (n - 2 * d + 2) / 2
      else 2

lemma lambdaExtremalSeq_apply (n d lam : ℕ) (i : Fin (d + 1)) :
    lambdaExtremalSeq n d lam i =
      if lam = 2 then
        if Odd d then
          if i.val = d then 1
          else if i.val + 1 = d then 2
          else if i.val + 3 = d then (2 * n - 3 * d + 3) / 4
          else if i.val + 2 = d then (2 * n - 3 * d + 5) / 4
          else if Even i.val then 1 else 2
        else
          if i.val = d then 1
          else if i.val + 2 = d then
            if 2 * n = 3 * d + 2 then 1 else (2 * n - 3 * d + 6) / 4
          else if i.val + 1 = d then
            if 2 * n = 3 * d + 2 then 2 else (2 * n - 3 * d + 4) / 4
          else if Even i.val then 1 else 2
      else if lam = 3 then
        if i.val = 0 ∨ i.val = d then 1
        else if i.val = 1 ∨ i.val + 1 = d then 3
        else if i.val + 3 = d then
          if n = 2 * d + 2 then 2
          else if Odd n then (n - 2 * d + 1) / 2
          else (n - 2 * d) / 2
        else if i.val + 2 = d then
          if n = 2 * d + 2 then 2
          else if Odd n then (n - 2 * d + 3) / 2
          else (n - 2 * d + 4) / 2
        else 2
      else
        if i.val = 0 ∨ i.val = d then 1
        else if i.val = 1 ∨ i.val + 1 = d then 4
        else if i.val = 2 then 3
        else if i.val + 3 = d then
          if n = 2 * d + 6 then 2
          else if Odd n then (n - 2 * d - 3) / 2
          else (n - 2 * d - 4) / 2
        else if i.val + 2 = d then
          if n = 2 * d + 6 then 3
          else if Odd n then (n - 2 * d + 1) / 2
          else (n - 2 * d + 2) / 2
        else 2 := rfl

/-- Admissibility condition on `(n, d, lam)` for `Definition 4.1`, `Lemma 4.6`, and `Theorem 4.7`
(`d ≥ 6`, `\lambda \in \{2, 3, 4\}`). -/
def EdgeExtremalAdmissible (n d lam : ℕ) : Prop :=
  6 ≤ d ∧
    ((lam = 2 ∧ ((Odd d ∧ 3 * (d + 1) ≤ 2 * n) ∨ (Even d ∧ 3 * d + 2 ≤ 2 * n))) ∨
     (lam = 3 ∧ 2 * d + 2 ≤ n) ∨
     (lam = 4 ∧ 2 * d + 6 ≤ n))

/-! ### Alternating Prefix Helpers for `\lambda = 2` -/

private lemma sum_alt_one_two_prefix {N : ℕ} (f : Fin N → ℕ) :
    ∀ (m : ℕ), 2 * m ≤ N →
      (∀ i : Fin N, i.val < 2 * m → f i = if Even i.val then 1 else 2) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < 2 * m), f i = 3 * m
  | 0, _, _ => by simp
  | m + 1, hm, hf => by
    let j0 : Fin N := ⟨2 * m, by omega⟩
    let j1 : Fin N := ⟨2 * m + 1, by omega⟩
    let F0 := Finset.univ.filter (fun i : Fin N ↦ i.val < 2 * m)
    let F1 := Finset.univ.filter (fun i : Fin N ↦ i.val < 2 * (m + 1))
    have hF1 : F1 = insert j1 (insert j0 F0) := by
      ext x
      simp only [F1, F0, j0, j1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hj1_not : j1 ∉ insert j0 F0 := by
      simp [F0, j0, j1, Fin.ext_iff]
    have hj0_not : j0 ∉ F0 := by
      simp [F0, j0]
    have hrec : ∑ i ∈ F0, f i = 3 * m :=
      sum_alt_one_two_prefix f m (by omega) (fun i hi ↦ hf i (by omega))
    have hj0_val : f j0 = 1 := by
      rw [hf j0 (by simp [j0]), ite_eq_left ⟨m, by simp [j0]; omega⟩]
    have hj1_val : f j1 = 2 := by
      rw [hf j1 (by simp [j1]; omega), ite_eq_right (by simp [j1])]
    change ∑ i ∈ F1, f i = 3 * (m + 1)
    rw [hF1, Finset.sum_insert hj1_not, Finset.sum_insert hj0_not, hj1_val, hj0_val, hrec]
    ring

private lemma seqF_alt_one_two_prefix {N : ℕ} (f : Fin (N + 1) → ℕ) :
    ∀ (m : ℕ), 2 * m + 1 ≤ N →
      (∀ i : Fin (N + 1), i.val ≤ 2 * m + 1 → f i = if Even i.val then 1 else 2) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < 2 * m + 1),
        f k.castSucc * f k.succ = 4 * m + 2
  | 0, hm, hf => by
    let k0 : Fin N := ⟨0, by omega⟩
    have hF : Finset.univ.filter (fun k : Fin N ↦ k.val < 2 * 0 + 1) = {k0} := by
      ext x
      simp only [k0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hF, Finset.sum_singleton]
    have e0 : f k0.castSucc = 1 := by rw [hf _ (by simp [k0])]; simp [k0]
    have e1 : f k0.succ = 2 := by rw [hf _ (by simp [k0])]; simp [k0]
    rw [e0, e1]
  | m + 1, hm, hf => by
    let k1 : Fin N := ⟨2 * m + 1, by omega⟩
    let k2 : Fin N := ⟨2 * m + 2, by omega⟩
    let F0 := Finset.univ.filter (fun k : Fin N ↦ k.val < 2 * m + 1)
    let F1 := Finset.univ.filter (fun k : Fin N ↦ k.val < 2 * (m + 1) + 1)
    have hF1 : F1 = insert k2 (insert k1 F0) := by
      ext x
      simp only [F1, F0, k1, k2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hk2_not : k2 ∉ insert k1 F0 := by
      simp [F0, k1, k2, Fin.ext_iff]
    have hk1_not : k1 ∉ F0 := by
      simp [F0, k1]
    have hrec : ∑ k ∈ F0, f k.castSucc * f k.succ = 4 * m + 2 :=
      seqF_alt_one_two_prefix f m (by omega) (fun i hi ↦ hf i (by omega))
    have hk1_val : f k1.castSucc * f k1.succ = 2 * 1 := by
      have e1 : f k1.castSucc = 2 := by
        rw [hf _ (by simp [k1]), ite_eq_right (by simp [k1])]
      have e2 : f k1.succ = 1 := by
        rw [hf _ (by simp [k1]), ite_eq_left ⟨m + 1, by simp [k1]; omega⟩]
      rw [e1, e2]
    have hk2_val : f k2.castSucc * f k2.succ = 1 * 2 := by
      have e1 : f k2.castSucc = 1 := by
        rw [hf _ (by simp [k2]), ite_eq_left ⟨m + 1, by simp [k2]; omega⟩]
      have hk2_odd : ¬ Even k2.succ.val :=
        Nat.not_even_iff_odd.mpr ⟨m + 1, by simp [k2]; omega⟩
      have e2 : f k2.succ = 2 := by
        rw [hf _ (by simp [k2]; omega), ite_eq_right hk2_odd]
      rw [e1, e2]
    change ∑ k ∈ F1, f k.castSucc * f k.succ = 4 * (m + 1) + 2
    rw [hF1, Finset.sum_insert hk2_not, Finset.sum_insert hk1_not, hk2_val, hk1_val, hrec]
    ring

/-! ### Sum and `f`-Evaluation Helpers for `\lambda = 2` -/

private lemma sum_seq_lam2_odd {k a b : ℕ} (X : Fin (2 * k + 8) → ℕ)
    (ha : X ⟨2 * k + 4, by omega⟩ = a) (hb : X ⟨2 * k + 5, by omega⟩ = b)
    (hpen : X ⟨2 * k + 6, by omega⟩ = 2) (hlast : X (Fin.last (2 * k + 7)) = 1)
    (halt : ∀ i : Fin (2 * k + 8), i.val ≤ 2 * k + 3 → X i = if Even i.val then 1 else 2) :
    ∑ i : Fin (2 * k + 8), X i = 3 * k + 9 + a + b := by
  let ia : Fin (2 * k + 8) := ⟨2 * k + 4, by omega⟩
  let ib : Fin (2 * k + 8) := ⟨2 * k + 5, by omega⟩
  let ip : Fin (2 * k + 8) := ⟨2 * k + 6, by omega⟩
  let il : Fin (2 * k + 8) := ⟨2 * k + 7, by omega⟩
  let S : Finset (Fin (2 * k + 8)) := {ia, ib, ip, il}
  have hS_sum : ∑ i ∈ S, X i = a + b + 2 + 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [ia, ib, ip, il, Fin.ext_iff]),
      Finset.sum_insert (by simp [ib, ip, il, Fin.ext_iff]),
      Finset.sum_pair (Fin.ne_of_val_ne (by simp [ip, il]))]
    have el : X il = 1 := hlast
    rw [ha, hb, hpen, el]
    ring
  have hcomp : Finset.univ \ S =
      Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ i.val < 2 * (k + 2)) := by
    ext x
    simp only [S, ia, ib, ip, il, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.ext_iff]
    have hx := x.isLt
    omega
  rw [← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hcomp,
    sum_alt_one_two_prefix X (k + 2) (by omega) (fun i hi ↦ halt i (by omega))]
  ring

private lemma seqF_seq_lam2_odd {k a b : ℕ} (X : Fin (2 * k + 8) → ℕ)
    (ha : X ⟨2 * k + 4, by omega⟩ = a) (hb : X ⟨2 * k + 5, by omega⟩ = b)
    (hpen : X ⟨2 * k + 6, by omega⟩ = 2) (hlast : X (Fin.last (2 * k + 7)) = 1)
    (halt : ∀ i : Fin (2 * k + 8), i.val ≤ 2 * k + 3 → X i = if Even i.val then 1 else 2) :
    seqF X = 4 * k + 8 + 2 * (a + b) + a * b := by
  let k1 : Fin (2 * k + 7) := ⟨2 * k + 3, by omega⟩
  let k2 : Fin (2 * k + 7) := ⟨2 * k + 4, by omega⟩
  let k3 : Fin (2 * k + 7) := ⟨2 * k + 5, by omega⟩
  let k4 : Fin (2 * k + 7) := ⟨2 * k + 6, by omega⟩
  let S : Finset (Fin (2 * k + 7)) := {k1, k2, k3, k4}
  have hS_sum : ∑ j ∈ S, X j.castSucc * X j.succ = 2 * a + a * b + b * 2 + 2 * 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [k1, k2, k3, k4, Fin.ext_iff]),
      Finset.sum_insert (by simp [k2, k3, k4, Fin.ext_iff]),
      Finset.sum_pair (Fin.ne_of_val_ne (by simp [k3, k4]))]
    have hk1_odd : ¬ Even k1.castSucc.val :=
      Nat.not_even_iff_odd.mpr ⟨k + 1, by simp [k1]; omega⟩
    have t1 : X k1.castSucc * X k1.succ = 2 * a := by
      have f1 : X k1.castSucc = 2 := by
        rw [halt _ (by simp [k1]), ite_eq_right hk1_odd]
      have f2 : X k1.succ = a := ha
      rw [f1, f2]
    have t2 : X k2.castSucc * X k2.succ = a * b := by
      have f1 : X k2.castSucc = a := ha
      have f2 : X k2.succ = b := hb
      rw [f1, f2]
    have t3 : X k3.castSucc * X k3.succ = b * 2 := by
      have f1 : X k3.castSucc = b := hb
      have f2 : X k3.succ = 2 := hpen
      rw [f1, f2]
    have t4 : X k4.castSucc * X k4.succ = 2 * 1 := by
      have f1 : X k4.castSucc = 2 := hpen
      have f2 : X k4.succ = 1 := by
        have : k4.succ = Fin.last (2 * k + 7) := Fin.ext (by simp [k4])
        rw [this, hlast]
      rw [f1, f2]
    rw [t1, t2, t3, t4]
    ring
  have hcomp : Finset.univ \ S =
      Finset.univ.filter (fun j : Fin (2 * k + 7) ↦ j.val < 2 * (k + 1) + 1) := by
    ext x
    simp only [S, k1, k2, k3, k4, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.ext_iff]
    have hx := x.isLt
    omega
  rw [seqF_def, ← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hcomp,
    seqF_alt_one_two_prefix X (k + 1) (by omega) (fun i hi ↦ halt i (by omega))]
  ring

private lemma sum_seq_lam2_even {k a b : ℕ} (X : Fin (2 * k + 7) → ℕ)
    (ha : X ⟨2 * k + 4, by omega⟩ = a) (hb : X ⟨2 * k + 5, by omega⟩ = b)
    (hlast : X (Fin.last (2 * k + 6)) = 1)
    (halt : ∀ i : Fin (2 * k + 7), i.val ≤ 2 * k + 3 → X i = if Even i.val then 1 else 2) :
    ∑ i : Fin (2 * k + 7), X i = 3 * k + 7 + a + b := by
  let ia : Fin (2 * k + 7) := ⟨2 * k + 4, by omega⟩
  let ib : Fin (2 * k + 7) := ⟨2 * k + 5, by omega⟩
  let il : Fin (2 * k + 7) := ⟨2 * k + 6, by omega⟩
  let S : Finset (Fin (2 * k + 7)) := {ia, ib, il}
  have hS_sum : ∑ i ∈ S, X i = a + b + 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [ia, ib, il, Fin.ext_iff]),
      Finset.sum_pair (Fin.ne_of_val_ne (by simp [ib, il]))]
    have el : X il = 1 := hlast
    rw [ha, hb, el]
    ring
  have hcomp : Finset.univ \ S =
      Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ i.val < 2 * (k + 2)) := by
    ext x
    simp only [S, ia, ib, il, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.ext_iff]
    have hx := x.isLt
    omega
  rw [← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hcomp,
    sum_alt_one_two_prefix X (k + 2) (by omega) (fun i hi ↦ halt i (by omega))]
  ring

private lemma seqF_seq_lam2_even {k a b : ℕ} (X : Fin (2 * k + 7) → ℕ)
    (ha : X ⟨2 * k + 4, by omega⟩ = a) (hb : X ⟨2 * k + 5, by omega⟩ = b)
    (hlast : X (Fin.last (2 * k + 6)) = 1)
    (halt : ∀ i : Fin (2 * k + 7), i.val ≤ 2 * k + 3 → X i = if Even i.val then 1 else 2) :
    seqF X = 4 * k + 6 + 2 * a + b + a * b := by
  let k1 : Fin (2 * k + 6) := ⟨2 * k + 3, by omega⟩
  let k2 : Fin (2 * k + 6) := ⟨2 * k + 4, by omega⟩
  let k3 : Fin (2 * k + 6) := ⟨2 * k + 5, by omega⟩
  let S : Finset (Fin (2 * k + 6)) := {k1, k2, k3}
  have hS_sum : ∑ j ∈ S, X j.castSucc * X j.succ = 2 * a + a * b + b * 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [k1, k2, k3, Fin.ext_iff]),
      Finset.sum_pair (Fin.ne_of_val_ne (by simp [k2, k3]))]
    have hk1_odd : ¬ Even k1.castSucc.val :=
      Nat.not_even_iff_odd.mpr ⟨k + 1, by simp [k1]; omega⟩
    have t1 : X k1.castSucc * X k1.succ = 2 * a := by
      have f1 : X k1.castSucc = 2 := by
        rw [halt _ (by simp [k1]), ite_eq_right hk1_odd]
      have f2 : X k1.succ = a := ha
      rw [f1, f2]
    have t2 : X k2.castSucc * X k2.succ = a * b := by
      have f1 : X k2.castSucc = a := ha
      have f2 : X k2.succ = b := hb
      rw [f1, f2]
    have t3 : X k3.castSucc * X k3.succ = b * 1 := by
      have f1 : X k3.castSucc = b := hb
      have f2 : X k3.succ = 1 := by
        have : k3.succ = Fin.last (2 * k + 6) := Fin.ext (by simp [k3])
        rw [this, hlast]
      rw [f1, f2]
    rw [t1, t2, t3]
    ring
  have hcomp : Finset.univ \ S =
      Finset.univ.filter (fun j : Fin (2 * k + 6) ↦ j.val < 2 * (k + 1) + 1) := by
    ext x
    simp only [S, k1, k2, k3, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.ext_iff]
    have hx := x.isLt
    omega
  rw [seqF_def, ← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hcomp,
    seqF_alt_one_two_prefix X (k + 1) (by omega) (fun i hi ↦ halt i (by omega))]
  ring

/-! ### Sum and `f`-Evaluation Helpers for `\lambda \in \{3, 4\}` -/

private lemma sum_seq_lam34 {d lam c2 a b : ℕ} (hd : 6 ≤ d) (X : Fin (d + 1) → ℕ)
    (h0 : X 0 = 1) (h1 : X ⟨1, by omega⟩ = lam) (h2 : X ⟨2, by omega⟩ = c2)
    (ha : X ⟨d - 3, by omega⟩ = a) (hb : X ⟨d - 2, by omega⟩ = b)
    (hpen : X ⟨d - 1, by omega⟩ = lam) (hlast : X (Fin.last d) = 1)
    (hmid : ∀ i : Fin (d + 1), 3 ≤ i.val → i.val ≤ d - 4 → X i = 2) :
    ∑ i : Fin (d + 1), X i = 2 * (d - 6) + 2 * lam + c2 + a + b + 2 := by
  let i0 : Fin (d + 1) := ⟨0, by omega⟩
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  let i2 : Fin (d + 1) := ⟨2, by omega⟩
  let ia : Fin (d + 1) := ⟨d - 3, by omega⟩
  let ib : Fin (d + 1) := ⟨d - 2, by omega⟩
  let ip : Fin (d + 1) := ⟨d - 1, by omega⟩
  let il : Fin (d + 1) := ⟨d, by omega⟩
  let S : Finset (Fin (d + 1)) := {i0, i1, i2, ia, ib, ip, il}
  have hS_card : S.card = 7 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [i0, i1, i2, ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [i1, i2, ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [i2, ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [ib, ip, il, Fin.ext_iff]; omega),
      Finset.card_pair (Fin.ne_of_val_ne (by simp [ip, il]; omega))]
  have hS_sum : ∑ i ∈ S, X i = 1 + lam + c2 + a + b + lam + 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [i0, i1, i2, ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [i1, i2, ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [i2, ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [ia, ib, ip, il, Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [ib, ip, il, Fin.ext_iff]; omega),
      Finset.sum_pair (Fin.ne_of_val_ne (by simp [ip, il]; omega))]
    have e0 : X i0 = 1 := h0
    have el : X il = 1 := hlast
    rw [e0, h1, h2, ha, hb, hpen, el]
    ring
  have hrest_sum : ∑ i ∈ Finset.univ \ S, X i = 2 * (d - 6) := by
    calc
      ∑ i ∈ Finset.univ \ S, X i = ∑ _i ∈ Finset.univ \ S, 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [S, i0, i1, i2, ia, ib, ip, il, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hi
        have h_ne0 : i.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
        have h_ne1 : i.val ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
        have h_ne2 : i.val ≠ 2 := fun h ↦ hi.2.2.1 (Fin.ext h)
        have h_nea : i.val ≠ d - 3 := fun h ↦ hi.2.2.2.1 (Fin.ext h)
        have h_neb : i.val ≠ d - 2 := fun h ↦ hi.2.2.2.2.1 (Fin.ext h)
        have h_nep : i.val ≠ d - 1 := fun h ↦ hi.2.2.2.2.2.1 (Fin.ext h)
        have h_nel : i.val ≠ d := fun h ↦ hi.2.2.2.2.2.2 (Fin.ext h)
        have hilt := i.isLt
        exact hmid i (by omega) (by omega)
      _ = (Finset.univ \ S).card * 2 := by simp
      _ = 2 * (d - 6) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hS_card]
        omega
  rw [← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hrest_sum]
  ring

private lemma seqF_seq_lam34 {d lam c2 a b : ℕ} (hd : 6 ≤ d) (X : Fin (d + 1) → ℕ)
    (h0 : X 0 = 1) (h1 : X ⟨1, by omega⟩ = lam) (h2 : X ⟨2, by omega⟩ = c2)
    (ha : X ⟨d - 3, by omega⟩ = a) (hb : X ⟨d - 2, by omega⟩ = b)
    (hpen : X ⟨d - 1, by omega⟩ = lam) (hlast : X (Fin.last d) = 1)
    (hmid : ∀ i : Fin (d + 1), 3 ≤ i.val → i.val ≤ d - 4 → X i = 2) :
    seqF X =
      if d = 6 then lam + lam * c2 + c2 * a + a * b + b * lam + lam
      else lam + lam * c2 + 2 * c2 + 4 * (d - 7) + 2 * a + a * b + b * lam + lam := by
  by_cases hd6 : d = 6
  · subst hd6
    rw [ite_eq_left rfl, seqF_def, Fin.sum_univ_six]
    have e0 : X (0 : Fin 6).castSucc = 1 := h0
    have e1 : X (0 : Fin 6).succ = lam := h1
    have e2 : X (1 : Fin 6).castSucc = lam := h1
    have e3 : X (1 : Fin 6).succ = c2 := h2
    have e4 : X (2 : Fin 6).castSucc = c2 := h2
    have e5 : X (2 : Fin 6).succ = a := ha
    have e6 : X (3 : Fin 6).castSucc = a := ha
    have e7 : X (3 : Fin 6).succ = b := hb
    have e8 : X (4 : Fin 6).castSucc = b := hb
    have e9 : X (4 : Fin 6).succ = lam := hpen
    have e10 : X (5 : Fin 6).castSucc = lam := hpen
    have e11 : X (5 : Fin 6).succ = 1 := hlast
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    ring
  · rw [ite_eq_right hd6]
    have hd7 : 7 ≤ d := by omega
    let k0 : Fin d := ⟨0, by omega⟩
    let k1 : Fin d := ⟨1, by omega⟩
    let k2 : Fin d := ⟨2, by omega⟩
    let ka : Fin d := ⟨d - 4, by omega⟩
    let kb : Fin d := ⟨d - 3, by omega⟩
    let kp : Fin d := ⟨d - 2, by omega⟩
    let kl : Fin d := ⟨d - 1, by omega⟩
    let S : Finset (Fin d) := {k0, k1, k2, ka, kb, kp, kl}
    have hS_card : S.card = 7 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp [k0, k1, k2, ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [k1, k2, ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [k2, ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [kb, kp, kl, Fin.ext_iff]; omega),
        Finset.card_pair (Fin.ne_of_val_ne (by simp [kp, kl]; omega))]
    have hS_sum : ∑ k ∈ S, X k.castSucc * X k.succ =
        1 * lam + lam * c2 + c2 * 2 + 2 * a + a * b + b * lam + lam * 1 := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [k0, k1, k2, ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [k1, k2, ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [k2, ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [ka, kb, kp, kl, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [kb, kp, kl, Fin.ext_iff]; omega),
        Finset.sum_pair (Fin.ne_of_val_ne (by simp [kp, kl]; omega))]
      have t0 : X k0.castSucc * X k0.succ = 1 * lam := by
        have f1 : X k0.castSucc = 1 := h0
        have f2 : X k0.succ = lam := h1
        rw [f1, f2]
      have t1 : X k1.castSucc * X k1.succ = lam * c2 := by
        have f1 : X k1.castSucc = lam := h1
        have f2 : X k1.succ = c2 := h2
        rw [f1, f2]
      have t2 : X k2.castSucc * X k2.succ = c2 * 2 := by
        have f1 : X k2.castSucc = c2 := h2
        have f2 : X k2.succ = 2 := hmid _ (by simp [k2]) (by simp [k2]; omega)
        rw [f1, f2]
      have ta : X ka.castSucc * X ka.succ = 2 * a := by
        have f1 : X ka.castSucc = 2 := hmid _ (by simp [ka]; omega) (by simp [ka])
        have f2 : X ka.succ = a := by
          have : ka.succ = ⟨d - 3, by omega⟩ := Fin.ext (by simp [ka]; omega)
          rw [this, ha]
        rw [f1, f2]
      have tb : X kb.castSucc * X kb.succ = a * b := by
        have f1 : X kb.castSucc = a := ha
        have f2 : X kb.succ = b := by
          have : kb.succ = ⟨d - 2, by omega⟩ := Fin.ext (by simp [kb]; omega)
          rw [this, hb]
        rw [f1, f2]
      have tp : X kp.castSucc * X kp.succ = b * lam := by
        have f1 : X kp.castSucc = b := hb
        have f2 : X kp.succ = lam := by
          have : kp.succ = ⟨d - 1, by omega⟩ := Fin.ext (by simp [kp]; omega)
          rw [this, hpen]
        rw [f1, f2]
      have tl : X kl.castSucc * X kl.succ = lam * 1 := by
        have f1 : X kl.castSucc = lam := hpen
        have f2 : X kl.succ = 1 := by
          have : kl.succ = Fin.last d := Fin.ext (by simp [kl]; omega)
          rw [this, hlast]
        rw [f1, f2]
      rw [t0, t1, t2, ta, tb, tp, tl]
      ring
    have hrest_sum : ∑ k ∈ Finset.univ \ S, X k.castSucc * X k.succ = 4 * (d - 7) := by
      calc
        ∑ k ∈ Finset.univ \ S, X k.castSucc * X k.succ =
            ∑ _k ∈ Finset.univ \ S, 2 * 2 := by
          refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
          simp only [S, k0, k1, k2, ka, kb, kp, kl, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk_mem
          have hk0 : k.val ≠ 0 := fun h ↦ hk_mem.1 (Fin.ext h)
          have hk1 : k.val ≠ 1 := fun h ↦ hk_mem.2.1 (Fin.ext h)
          have hk2 : k.val ≠ 2 := fun h ↦ hk_mem.2.2.1 (Fin.ext h)
          have hka : k.val ≠ d - 4 := fun h ↦ hk_mem.2.2.2.1 (Fin.ext h)
          have hkb : k.val ≠ d - 3 := fun h ↦ hk_mem.2.2.2.2.1 (Fin.ext h)
          have hkp : k.val ≠ d - 2 := fun h ↦ hk_mem.2.2.2.2.2.1 (Fin.ext h)
          have hkl : k.val ≠ d - 1 := fun h ↦ hk_mem.2.2.2.2.2.2 (Fin.ext h)
          have hklt := k.isLt
          have f1 : X k.castSucc = 2 := hmid _ (by simp; omega) (by simp; omega)
          have f2 : X k.succ = 2 := hmid _ (by simp; omega) (by simp; omega)
          rw [f1, f2]
        _ = (Finset.univ \ S).card * (2 * 2) := by simp
        _ = 4 * (d - 7) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hS_card]
          omega
    rw [seqF_def, ← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hrest_sum]
    ring

/-! ### Fast Entry Bounds for `lambdaExtremalSeq` -/

private lemma lambdaExtremalSeq_two_odd_ge {n d : ℕ} (_hd6 : 6 ≤ d) (hodd : Odd d)
    (hn : 3 * (d + 1) ≤ 2 * n) (i : Fin (d + 1)) :
    1 ≤ lambdaExtremalSeq n d 2 i ∧
      (i.val + 2 = d ∨ i.val + 1 = d → 2 ≤ lambdaExtremalSeq n d 2 i) ∧
      (i.val + 4 ≤ d → lambdaExtremalSeq n d 2 i = if Even i.val then 1 else 2) := by
  have hilt := i.isLt
  have hn' : 3 * d + 3 ≤ 2 * n := by linarith
  dsimp only [lambdaExtremalSeq]
  rw [ite_eq_left rfl, ite_eq_left hodd]
  by_cases h0 : i.val = d
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    by_cases h1 : i.val + 1 = d
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h3 : i.val + 3 = d
      · rw [ite_eq_left h3]; omega
      · rw [ite_eq_right h3]
        by_cases h2 : i.val + 2 = d
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2]
          refine ⟨by split_ifs <;> omega, fun h ↦ by omega, fun _ ↦ rfl⟩

private lemma lambdaExtremalSeq_two_even_ge {n d : ℕ} (_hd6 : 6 ≤ d) (heven : Even d)
    (hn : 3 * d + 2 ≤ 2 * n) (i : Fin (d + 1)) :
    1 ≤ lambdaExtremalSeq n d 2 i ∧
      (i.val + 2 = d → 1 ≤ lambdaExtremalSeq n d 2 i) ∧
      (i.val + 1 = d → 2 ≤ lambdaExtremalSeq n d 2 i) ∧
      (i.val + 3 ≤ d → lambdaExtremalSeq n d 2 i = if Even i.val then 1 else 2) := by
  have hilt := i.isLt
  have hn' : 3 * d + 2 ≤ 2 * n := hn
  have hnot_odd : ¬ Odd d := Nat.not_odd_iff_even.mpr heven
  dsimp only [lambdaExtremalSeq]
  rw [ite_eq_left rfl, ite_eq_right hnot_odd]
  by_cases h0 : i.val = d
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    by_cases h2 : i.val + 2 = d
    · rw [ite_eq_left h2]
      split_ifs <;> omega
    · rw [ite_eq_right h2]
      by_cases h1 : i.val + 1 = d
      · rw [ite_eq_left h1]
        obtain ⟨m, hm⟩ := heven
        split_ifs <;> omega
      · rw [ite_eq_right h1]
        refine ⟨by split_ifs <;> omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ rfl⟩

private lemma lambdaExtremalSeq_three_prop {n d : ℕ} (hd6 : 6 ≤ d) (hn : 2 * d + 2 ≤ n) :
    (∀ i : Fin (d + 1),
      1 ≤ lambdaExtremalSeq n d 3 i ∧
      (i.val ≠ 0 → i.val ≠ d → 2 ≤ lambdaExtremalSeq n d 3 i) ∧
      (i.val = 1 ∨ i.val + 1 = d → 3 ≤ lambdaExtremalSeq n d 3 i) ∧
      (3 ≤ i.val → i.val ≤ d - 4 → lambdaExtremalSeq n d 3 i = 2)) ∧
    lambdaExtremalSeq n d 3 0 = 1 ∧
    lambdaExtremalSeq n d 3 ⟨1, by omega⟩ = 3 ∧
    lambdaExtremalSeq n d 3 ⟨2, by omega⟩ = 2 ∧
    lambdaExtremalSeq n d 3 ⟨d - 3, by omega⟩ =
      (if n = 2 * d + 2 then 2 else if Odd n then (n - 2 * d + 1) / 2 else (n - 2 * d) / 2) ∧
    lambdaExtremalSeq n d 3 ⟨d - 2, by omega⟩ =
      (if n = 2 * d + 2 then 2 else if Odd n then (n - 2 * d + 3) / 2 else (n - 2 * d + 4) / 2) ∧
    lambdaExtremalSeq n d 3 ⟨d - 1, by omega⟩ = 3 ∧
    lambdaExtremalSeq n d 3 (Fin.last d) = 1 := by
  have heval : ∀ i : Fin (d + 1), lambdaExtremalSeq n d 3 i =
      if i.val = 0 ∨ i.val = d then 1
      else if i.val = 1 ∨ i.val + 1 = d then 3
      else if i.val + 3 = d then
        if n = 2 * d + 2 then 2 else if Odd n then (n - 2 * d + 1) / 2 else (n - 2 * d) / 2
      else if i.val + 2 = d then
        if n = 2 * d + 2 then 2 else if Odd n then (n - 2 * d + 3) / 2 else (n - 2 * d + 4) / 2
      else 2 := by
    intro i; dsimp only [lambdaExtremalSeq]; rw [ite_eq_right (by omega), ite_eq_left rfl]
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval]
    by_cases h0 : i.val = 0 ∨ i.val = d
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0]
      by_cases h1 : i.val = 1 ∨ i.val + 1 = d
      · rw [ite_eq_left h1]; omega
      · rw [ite_eq_right h1]
        by_cases h3 : i.val + 3 = d
        · rw [ite_eq_left h3]
          split_ifs with h_eq h_odd
          · omega
          · obtain ⟨t, ht⟩ := h_odd; omega
          · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd; omega
        · rw [ite_eq_right h3]
          by_cases h2 : i.val + 2 = d
          · rw [ite_eq_left h2]
            split_ifs with h_eq h_odd
            · omega
            · obtain ⟨t, ht⟩ := h_odd; omega
            · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd; omega
          · rw [ite_eq_right h2]; omega
  · rw [heval]; simp
  · rw [heval]; simp; omega
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [heval]; simp

private lemma lambdaExtremalSeq_four_prop {n d : ℕ} (hd6 : 6 ≤ d) (hn : 2 * d + 6 ≤ n) :
    (∀ i : Fin (d + 1),
      1 ≤ lambdaExtremalSeq n d 4 i ∧
      (i.val ≠ 0 → i.val ≠ d → 2 ≤ lambdaExtremalSeq n d 4 i) ∧
      (i.val = 1 ∨ i.val = 2 ∨ i.val + 2 = d ∨ i.val + 1 = d → 3 ≤ lambdaExtremalSeq n d 4 i) ∧
      (i.val = 1 ∨ i.val + 1 = d → 4 ≤ lambdaExtremalSeq n d 4 i) ∧
      (3 ≤ i.val → i.val ≤ d - 4 → lambdaExtremalSeq n d 4 i = 2)) ∧
    lambdaExtremalSeq n d 4 0 = 1 ∧
    lambdaExtremalSeq n d 4 ⟨1, by omega⟩ = 4 ∧
    lambdaExtremalSeq n d 4 ⟨2, by omega⟩ = 3 ∧
    lambdaExtremalSeq n d 4 ⟨d - 3, by omega⟩ =
      (if n = 2 * d + 6 then 2 else if Odd n then (n - 2 * d - 3) / 2 else (n - 2 * d - 4) / 2) ∧
    lambdaExtremalSeq n d 4 ⟨d - 2, by omega⟩ =
      (if n = 2 * d + 6 then 3 else if Odd n then (n - 2 * d + 1) / 2 else (n - 2 * d + 2) / 2) ∧
    lambdaExtremalSeq n d 4 ⟨d - 1, by omega⟩ = 4 ∧
    lambdaExtremalSeq n d 4 (Fin.last d) = 1 := by
  have heval : ∀ i : Fin (d + 1), lambdaExtremalSeq n d 4 i =
      if i.val = 0 ∨ i.val = d then 1
      else if i.val = 1 ∨ i.val + 1 = d then 4
      else if i.val = 2 then 3
      else if i.val + 3 = d then
        if n = 2 * d + 6 then 2 else if Odd n then (n - 2 * d - 3) / 2 else (n - 2 * d - 4) / 2
      else if i.val + 2 = d then
        if n = 2 * d + 6 then 3 else if Odd n then (n - 2 * d + 1) / 2 else (n - 2 * d + 2) / 2
      else 2 := by
    intro i; dsimp only [lambdaExtremalSeq]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval]
    by_cases h0 : i.val = 0 ∨ i.val = d
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0]
      by_cases h1 : i.val = 1 ∨ i.val + 1 = d
      · rw [ite_eq_left h1]; omega
      · rw [ite_eq_right h1]
        by_cases h2' : i.val = 2
        · rw [ite_eq_left h2']; omega
        · rw [ite_eq_right h2']
          by_cases h3 : i.val + 3 = d
          · rw [ite_eq_left h3]
            split_ifs with h_eq h_odd
            · omega
            · obtain ⟨t, ht⟩ := h_odd; omega
            · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd; omega
          · rw [ite_eq_right h3]
            by_cases h2 : i.val + 2 = d
            · rw [ite_eq_left h2]
              split_ifs with h_eq h_odd
              · omega
              · obtain ⟨t, ht⟩ := h_odd; omega
              · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd; omega
            · rw [ite_eq_right h2]; omega
  · rw [heval]; simp
  · rw [heval]; simp; omega
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left (by simp)]
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      ite_eq_left (by simp; omega)]
  · rw [heval]
    rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [heval]; simp

/-! ### `(B1)`–`(B6)`, Exact `seqF`, and Graph Realization for `X_{n,d}^{\lambda}` -/

/-- `lambdaExtremalSeq n d lam` satisfies `(B1)`–`(B6)` for all admissible `(n, d, lam)`. -/
theorem edgeConnLayerSeq_lambdaExtremalSeq {n d lam : ℕ} (hadm : EdgeExtremalAdmissible n d lam) :
    EdgeConnLayerSeq n d lam (lambdaExtremalSeq n d lam) := by
  rcases hadm with ⟨hd6, ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩⟩
  · rcases h2 with ⟨hodd, hn⟩ | ⟨heven, hn⟩
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 7 := by
        obtain ⟨t, ht⟩ := hodd; refine ⟨t - 3, by omega⟩
      have hprop := lambdaExtremalSeq_two_odd_ge (n := n) hd6 hodd hn
      have hsum : ∑ i : Fin (2 * k + 7 + 1), lambdaExtremalSeq n (2 * k + 7) 2 i = n := by
        have ha : lambdaExtremalSeq n (2 * k + 7) 2 ⟨2 * k + 4, by omega⟩ =
            (2 * n - 3 * (2 * k + 7) + 3) / 4 := by
          dsimp only [lambdaExtremalSeq]
          rw [ite_eq_left rfl, ite_eq_left hodd, ite_eq_right (by simp), ite_eq_right (by simp),
            ite_eq_left (by simp)]
        have hb : lambdaExtremalSeq n (2 * k + 7) 2 ⟨2 * k + 5, by omega⟩ =
            (2 * n - 3 * (2 * k + 7) + 5) / 4 := by
          dsimp only [lambdaExtremalSeq]
          rw [ite_eq_left rfl, ite_eq_left hodd, ite_eq_right (by simp), ite_eq_right (by simp),
            ite_eq_right (by simp), ite_eq_left (by simp)]
        have hp : lambdaExtremalSeq n (2 * k + 7) 2 ⟨2 * k + 6, by omega⟩ = 2 := by
          dsimp only [lambdaExtremalSeq]
          rw [ite_eq_left rfl, ite_eq_left hodd, ite_eq_right (by simp), ite_eq_left (by simp)]
        have hl : lambdaExtremalSeq n (2 * k + 7) 2 (Fin.last (2 * k + 7)) = 1 := by
          simp [lambdaExtremalSeq, hodd]
        rw [sum_seq_lam2_odd (lambdaExtremalSeq n (2 * k + 7) 2) ha hb hp hl
          (fun i hi ↦ (hprop i).2.2 (by omega))]
        omega
      refine ⟨by simp [lambdaExtremalSeq, hodd], hsum, ?_, ?_, ?_,
        by simp [lambdaExtremalSeq, hodd]⟩
      · intro i _ _ j _
        exact (hprop j).1
      · intro j
        have hj := j.isLt
        have h1 := (hprop j.castSucc).1
        have h2' := (hprop j.succ).1
        by_cases h_ge : j.val + 5 ≤ 2 * k + 7
        · rw [(hprop j.castSucc).2.2 (by simp [Fin.val_castSucc]; omega),
            (hprop j.succ).2.2 (by simp [Fin.val_succ]; omega)]
          simp only [Fin.val_castSucc, Fin.val_succ]
          rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hev : Even j.val := ⟨m, hm⟩
            have hne1 : ¬ Even (j.val + 1) := Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
            rw [ite_eq_left hev, ite_eq_right hne1]
          · have hne : ¬ Even j.val := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
            have hev1 : Even (j.val + 1) := ⟨m + 1, by omega⟩
            rw [ite_eq_right hne, ite_eq_left hev1]
        · by_cases h_mid_end : j.val = 2 * k + 3
          · have hcs : lambdaExtremalSeq n (2 * k + 7) 2 j.castSucc = 2 := by
              rw [(hprop j.castSucc).2.2 (by simp [Fin.val_castSucc, h_mid_end])]
              simp only [Fin.val_castSucc, h_mid_end]
              have hnot_ev : ¬ Even (2 * k + 3) :=
                Nat.not_even_iff_odd.mpr ⟨k + 1, by omega⟩
              rw [ite_eq_right hnot_ev]
            nlinarith
          · by_cases h_end : j.val = 2 * k + 6
            · have hcs : 2 ≤ lambdaExtremalSeq n (2 * k + 7) 2 j.castSucc :=
                (hprop j.castSucc).2.1 (Or.inr (by simp [Fin.val_castSucc, h_end]))
              nlinarith
            · by_cases h_pen : j.val + 2 = 2 * k + 7
              · have hsu : 2 ≤ lambdaExtremalSeq n (2 * k + 7) 2 j.succ :=
                  (hprop j.succ).2.1 (Or.inr (by simp [Fin.val_succ, h_pen]))
                nlinarith
              · have hsu : 2 ≤ lambdaExtremalSeq n (2 * k + 7) 2 j.succ :=
                  (hprop j.succ).2.1 (Or.inl (by simp [Fin.val_succ]; omega))
                nlinarith
      · intro i
        have hi := i.isLt
        rw [seqPrev_def, seqNext_def]
        split_ifs with h_gt h_lt h_lt2
        · by_cases h_ge : i.val + 5 ≤ 2 * k + 7
          · have hp : lambdaExtremalSeq n (2 * k + 7) 2 ⟨i.val - 1, by omega⟩ =
                if Even (i.val - 1) then 1 else 2 :=
              (hprop ⟨i.val - 1, by omega⟩).2.2 (by simp; omega)
            have hn' : lambdaExtremalSeq n (2 * k + 7) 2 ⟨i.val + 1, h_lt⟩ =
                if Even (i.val + 1) then 1 else 2 :=
              (hprop ⟨i.val + 1, h_lt⟩).2.2 (by simp; omega)
            rw [hp, hn']
            clear hp hn'
            rcases Nat.even_or_odd (i.val - 1) with hev | hod
            · rw [ite_eq_left hev]
              rcases Nat.even_or_odd (i.val + 1) with hev2 | hod2
              · rw [ite_eq_left hev2]
              · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod2)]; omega
            · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod)]
              rcases Nat.even_or_odd (i.val + 1) with hev2 | hod2
              · rw [ite_eq_left hev2]; omega
              · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod2)]; omega
          · have hp := (hprop ⟨i.val - 1, by omega⟩).1
            have hn' := (hprop ⟨i.val + 1, h_lt⟩).1
            omega
        · let jm : Fin (2 * k + 7 + 1) := ⟨i.val - 1, by omega⟩
          have hp : 2 ≤ lambdaExtremalSeq n (2 * k + 7) 2 jm :=
            (hprop jm).2.1 (Or.inr (by simp [jm]; omega))
          change 2 ≤ lambdaExtremalSeq n (2 * k + 7) 2 jm + 0
          omega
        · let jp : Fin (2 * k + 7 + 1) := ⟨i.val + 1, h_lt2⟩
          have hn' : 2 ≤ lambdaExtremalSeq n (2 * k + 7) 2 jp := by
            rw [(hprop jp).2.2 (by simp [jp]; omega)]
            dsimp only [jp]
            have hnot_ev : ¬ Even (i.val + 1) := by
              have hi0 : i.val = 0 := by omega
              simp [hi0]
            rw [ite_eq_right hnot_ev]
          change 2 ≤ 0 + lambdaExtremalSeq n (2 * k + 7) 2 jp
          omega
        · omega
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 6 := by
        obtain ⟨t, ht⟩ := heven; refine ⟨t - 3, by omega⟩
      have hnot_odd : ¬ Odd (2 * k + 6) := Nat.not_odd_iff_even.mpr heven
      have hprop := lambdaExtremalSeq_two_even_ge (n := n) hd6 heven hn
      have hsum : ∑ i : Fin (2 * k + 6 + 1), lambdaExtremalSeq n (2 * k + 6) 2 i = n := by
        have ha : lambdaExtremalSeq n (2 * k + 6) 2 ⟨2 * k + 4, by omega⟩ =
            if 2 * n = 3 * (2 * k + 6) + 2 then 1 else (2 * n - 3 * (2 * k + 6) + 6) / 4 := by
          dsimp only [lambdaExtremalSeq]
          rw [ite_eq_left rfl, ite_eq_right hnot_odd, ite_eq_right (by simp),
            ite_eq_left (by simp)]
        have hb : lambdaExtremalSeq n (2 * k + 6) 2 ⟨2 * k + 5, by omega⟩ =
            if 2 * n = 3 * (2 * k + 6) + 2 then 2 else (2 * n - 3 * (2 * k + 6) + 4) / 4 := by
          dsimp only [lambdaExtremalSeq]
          rw [ite_eq_left rfl, ite_eq_right hnot_odd, ite_eq_right (by simp),
            ite_eq_right (by simp), ite_eq_left (by simp)]
        have hl : lambdaExtremalSeq n (2 * k + 6) 2 (Fin.last (2 * k + 6)) = 1 := by
          simp [lambdaExtremalSeq, hnot_odd]
        rw [sum_seq_lam2_even (lambdaExtremalSeq n (2 * k + 6) 2) ha hb hl
          (fun i hi ↦ (hprop i).2.2.2 (by omega))]
        split_ifs <;> omega
      refine ⟨by simp [lambdaExtremalSeq, hnot_odd], hsum, ?_, ?_, ?_,
        by simp [lambdaExtremalSeq, hnot_odd]⟩
      · intro i _ _ j _
        exact (hprop j).1
      · intro j
        have hj := j.isLt
        have h1 := (hprop j.castSucc).1
        have h2' := (hprop j.succ).1
        by_cases h_ge : j.val + 4 ≤ 2 * k + 6
        · rw [(hprop j.castSucc).2.2.2 (by simp [Fin.val_castSucc]; omega),
            (hprop j.succ).2.2.2 (by simp [Fin.val_succ]; omega)]
          simp only [Fin.val_castSucc, Fin.val_succ]
          rcases Nat.even_or_odd j.val with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hev : Even j.val := ⟨m, hm⟩
            have hne1 : ¬ Even (j.val + 1) := Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
            rw [ite_eq_left hev, ite_eq_right hne1]
          · have hne : ¬ Even j.val := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
            have hev1 : Even (j.val + 1) := ⟨m + 1, by omega⟩
            rw [ite_eq_right hne, ite_eq_left hev1]
        · by_cases h_mid_end : j.val = 2 * k + 3
          · have hcs : lambdaExtremalSeq n (2 * k + 6) 2 j.castSucc = 2 := by
              rw [(hprop j.castSucc).2.2.2 (by simp [Fin.val_castSucc, h_mid_end])]
              simp only [Fin.val_castSucc, h_mid_end]
              have hnot_ev : ¬ Even (2 * k + 3) :=
                Nat.not_even_iff_odd.mpr ⟨k + 1, by omega⟩
              rw [ite_eq_right hnot_ev]
            nlinarith
          · by_cases h_end : j.val = 2 * k + 5
            · have hcs : 2 ≤ lambdaExtremalSeq n (2 * k + 6) 2 j.castSucc :=
                (hprop j.castSucc).2.2.1 (by simp [Fin.val_castSucc, h_end])
              nlinarith
            · have hsu : 2 ≤ lambdaExtremalSeq n (2 * k + 6) 2 j.succ :=
                (hprop j.succ).2.2.1 (by simp [Fin.val_succ]; omega)
              nlinarith
      · intro i
        have hi := i.isLt
        rw [seqPrev_def, seqNext_def]
        split_ifs with h_gt h_lt h_lt2
        · by_cases h_ge : i.val + 4 ≤ 2 * k + 6
          · have hp : lambdaExtremalSeq n (2 * k + 6) 2 ⟨i.val - 1, by omega⟩ =
                if Even (i.val - 1) then 1 else 2 :=
              (hprop ⟨i.val - 1, by omega⟩).2.2.2 (by simp; omega)
            have hn' : lambdaExtremalSeq n (2 * k + 6) 2 ⟨i.val + 1, h_lt⟩ =
                if Even (i.val + 1) then 1 else 2 :=
              (hprop ⟨i.val + 1, h_lt⟩).2.2.2 (by simp; omega)
            rw [hp, hn']
            clear hp hn'
            rcases Nat.even_or_odd (i.val - 1) with hev | hod
            · rw [ite_eq_left hev]
              rcases Nat.even_or_odd (i.val + 1) with hev2 | hod2
              · rw [ite_eq_left hev2]
              · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod2)]; omega
            · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod)]
              rcases Nat.even_or_odd (i.val + 1) with hev2 | hod2
              · rw [ite_eq_left hev2]; omega
              · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod2)]; omega
          · have hp := (hprop ⟨i.val - 1, by omega⟩).1
            have hn' := (hprop ⟨i.val + 1, h_lt⟩).1
            omega
        · let jm : Fin (2 * k + 6 + 1) := ⟨i.val - 1, by omega⟩
          have hp : 2 ≤ lambdaExtremalSeq n (2 * k + 6) 2 jm :=
            (hprop jm).2.2.1 (by simp [jm]; omega)
          change 2 ≤ lambdaExtremalSeq n (2 * k + 6) 2 jm + 0
          omega
        · let jp : Fin (2 * k + 6 + 1) := ⟨i.val + 1, h_lt2⟩
          have hn' : 2 ≤ lambdaExtremalSeq n (2 * k + 6) 2 jp := by
            rw [(hprop jp).2.2.2 (by simp [jp]; omega)]
            dsimp only [jp]
            have hnot_ev : ¬ Even (i.val + 1) := by
              have hi0 : i.val = 0 := by omega
              simp [hi0]
            rw [ite_eq_right hnot_ev]
          change 2 ≤ 0 + lambdaExtremalSeq n (2 * k + 6) 2 jp
          omega
        · omega
  · obtain ⟨hp, e0, e1, e2, ea, eb, ep, el⟩ := lambdaExtremalSeq_three_prop hd6 h3
    have hsum : ∑ i : Fin (d + 1), lambdaExtremalSeq n d 3 i = n := by
      rw [sum_seq_lam34 hd6 _ e0 e1 e2 ea eb ep el (fun i h3' hm ↦ (hp i).2.2.2 h3' hm)]
      split_ifs with h_eq h_odd
      · omega
      · obtain ⟨t, ht⟩ := h_odd; omega
      · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd; omega
    refine ⟨e0, hsum, ?_, ?_, ?_, el⟩
    · intro i _ _ j _
      exact (hp j).1
    · intro k'
      have hk' := k'.isLt
      have h1 := (hp k'.castSucc).1
      have h2 := (hp k'.succ).1
      by_cases h_end : k'.val = 0 ∨ k'.val + 1 = d
      · rcases h_end with h0 | hl
        · have hs : 3 ≤ lambdaExtremalSeq n d 3 k'.succ :=
            (hp k'.succ).2.2.1 (Or.inl (by simp [Fin.val_succ, h0]))
          nlinarith
        · have hc : 3 ≤ lambdaExtremalSeq n d 3 k'.castSucc :=
            (hp k'.castSucc).2.2.1 (Or.inr (by simp [Fin.val_castSucc, hl]))
          nlinarith
      · have hc : 2 ≤ lambdaExtremalSeq n d 3 k'.castSucc :=
          (hp k'.castSucc).2.1 (by simp [Fin.val_castSucc]; omega)
            (by simp [Fin.val_castSucc]; omega)
        have hs : 2 ≤ lambdaExtremalSeq n d 3 k'.succ :=
          (hp k'.succ).2.1 (by simp [Fin.val_succ]) (by simp [Fin.val_succ]; omega)
        nlinarith
    · intro i
      have hi := i.isLt
      rw [seqPrev_def, seqNext_def]
      split_ifs with h_gt h_lt h_lt2
      · have h1 := (hp ⟨i.val - 1, by omega⟩).1
        have h2 := (hp ⟨i.val + 1, h_lt⟩).1
        by_cases h_l : i.val = 1
        · have hn' : 2 ≤ lambdaExtremalSeq n d 3 ⟨i.val + 1, h_lt⟩ :=
            (hp ⟨i.val + 1, h_lt⟩).2.1 (by simp) (by simp; omega)
          omega
        · have hp' : 2 ≤ lambdaExtremalSeq n d 3 ⟨i.val - 1, by omega⟩ :=
            (hp ⟨i.val - 1, by omega⟩).2.1 (by simp; omega) (by simp; omega)
          omega
      · let jm : Fin (d + 1) := ⟨i.val - 1, by omega⟩
        have hp' : 3 ≤ lambdaExtremalSeq n d 3 jm :=
          (hp jm).2.2.1 (Or.inr (by simp [jm]; omega))
        change 3 ≤ lambdaExtremalSeq n d 3 jm + 0
        linarith
      · let jp : Fin (d + 1) := ⟨i.val + 1, h_lt2⟩
        have hn' : 3 ≤ lambdaExtremalSeq n d 3 jp :=
          (hp jp).2.2.1 (Or.inl (by simp [jp] at *; omega))
        change 3 ≤ 0 + lambdaExtremalSeq n d 3 jp
        linarith
      · exfalso
        have hi0 : i = 0 := le_antisymm (not_lt.mp h_gt) (Fin.zero_le i)
        subst hi0
        exact h_lt2 (by simp; omega)
  · obtain ⟨hp, e0, e1, e2, ea, eb, ep, el⟩ := lambdaExtremalSeq_four_prop hd6 h4
    have hsum : ∑ i : Fin (d + 1), lambdaExtremalSeq n d 4 i = n := by
      rw [sum_seq_lam34 hd6 _ e0 e1 e2 ea eb ep el (fun i h3' hm ↦ (hp i).2.2.2.2 h3' hm)]
      split_ifs with h_eq h_odd
      · omega
      · obtain ⟨t, ht⟩ := h_odd; omega
      · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd; omega
    refine ⟨e0, hsum, ?_, ?_, ?_, el⟩
    · intro i _ _ j _
      exact (hp j).1
    · intro k'
      have hk' := k'.isLt
      have h1 := (hp k'.castSucc).1
      have h2 := (hp k'.succ).1
      by_cases h_end : k'.val = 0 ∨ k'.val + 1 = d
      · rcases h_end with h0 | hl
        · have hs : 4 ≤ lambdaExtremalSeq n d 4 k'.succ :=
            (hp k'.succ).2.2.2.1 (Or.inl (by simp [Fin.val_succ, h0]))
          nlinarith
        · have hc : 4 ≤ lambdaExtremalSeq n d 4 k'.castSucc :=
            (hp k'.castSucc).2.2.2.1 (Or.inr (by simp [Fin.val_castSucc, hl]))
          nlinarith
      · have hc : 2 ≤ lambdaExtremalSeq n d 4 k'.castSucc :=
          (hp k'.castSucc).2.1 (by simp [Fin.val_castSucc]; omega)
            (by simp [Fin.val_castSucc]; omega)
        have hs : 2 ≤ lambdaExtremalSeq n d 4 k'.succ :=
          (hp k'.succ).2.1 (by simp [Fin.val_succ]) (by simp [Fin.val_succ]; omega)
        nlinarith
    · intro i
      have hi := i.isLt
      rw [seqPrev_def, seqNext_def]
      split_ifs with h_gt h_lt h_lt2
      · by_cases h_l : i.val = 1
        · have h1 := (hp ⟨i.val - 1, by omega⟩).1
          have hn' : 3 ≤ lambdaExtremalSeq n d 4 ⟨i.val + 1, h_lt⟩ :=
            (hp ⟨i.val + 1, h_lt⟩).2.2.1 (Or.inr (Or.inl (by simp [h_l])))
          omega
        · by_cases h_r : i.val + 1 = d
          · have hp' : 3 ≤ lambdaExtremalSeq n d 4 ⟨i.val - 1, by omega⟩ :=
              (hp ⟨i.val - 1, by omega⟩).2.2.1 (Or.inr (Or.inr (Or.inl (by simp; omega))))
            have h2 := (hp ⟨i.val + 1, h_lt⟩).1
            omega
          · have hp' : 2 ≤ lambdaExtremalSeq n d 4 ⟨i.val - 1, by omega⟩ :=
              (hp ⟨i.val - 1, by omega⟩).2.1 (by simp; omega) (by simp; omega)
            have hn' : 2 ≤ lambdaExtremalSeq n d 4 ⟨i.val + 1, h_lt⟩ :=
              (hp ⟨i.val + 1, h_lt⟩).2.1 (by simp) (by simp; omega)
            omega
      · let jm : Fin (d + 1) := ⟨i.val - 1, by omega⟩
        have hp' : 4 ≤ lambdaExtremalSeq n d 4 jm :=
          (hp jm).2.2.2.1 (Or.inr (by simp [jm]; omega))
        change 4 ≤ lambdaExtremalSeq n d 4 jm + 0
        linarith
      · let jp : Fin (d + 1) := ⟨i.val + 1, h_lt2⟩
        have hn' : 4 ≤ lambdaExtremalSeq n d 4 jp :=
          (hp jp).2.2.2.1 (Or.inl (by simp [jp] at *; omega))
        change 4 ≤ 0 + lambdaExtremalSeq n d 4 jp
        linarith
      · exfalso
        have hi0 : i = 0 := le_antisymm (not_lt.mp h_gt) (Fin.zero_le i)
        subst hi0
        exact h_lt2 (by simp; omega)

/-- Exact edge count `f(X_{n,d}^{\lambda})` for all admissible `(n, d, lam)` (`d ≥ 6`). -/
theorem seqF_lambdaExtremalSeq {n d lam : ℕ} (hadm : EdgeExtremalAdmissible n d lam) :
    seqF (lambdaExtremalSeq n d lam) =
      if lam = 2 then
        if Odd d then
          2 * (d - 3) + 2 * ((2 * n - 3 * d + 3) / 4 + (2 * n - 3 * d + 5) / 4) +
            ((2 * n - 3 * d + 3) / 4) * ((2 * n - 3 * d + 5) / 4)
        else if 2 * n = 3 * d + 2 then
          2 * (d - 3) + 6
        else
          2 * (d - 3) + 2 * ((2 * n - 3 * d + 6) / 4) + (2 * n - 3 * d + 4) / 4 +
            ((2 * n - 3 * d + 6) / 4) * ((2 * n - 3 * d + 4) / 4)
      else if lam = 3 then
        if n = 2 * d + 2 then 2 * (2 * d + 1)
        else if Odd n then (5 * n - 13 - 2 * d) / 2 + ((n - 2 * d + 1) / 2) * ((n - 2 * d + 3) / 2)
        else (5 * n - 12 - 2 * d) / 2 + ((n - 2 * d) / 2) * ((n - 2 * d + 4) / 2)
      else
        if n = 2 * d + 6 then 2 * (2 * d + 10)
        else if Odd n then
          3 * (n - 1) - 2 * d + (if d = 6 then (n - 19) / 2 else 0) +
            ((n - 2 * d - 3) / 2) * ((n - 2 * d + 1) / 2)
        else
          3 * (n - 2) - 2 * d + 4 + (if d = 6 then (n - 20) / 2 else 0) +
            ((n - 2 * d - 4) / 2) * ((n - 2 * d + 2) / 2) := by
  rcases hadm with ⟨hd6, ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩⟩
  · rcases h2 with ⟨hodd, hn⟩ | ⟨heven, hn⟩
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 7 := by
        obtain ⟨t, ht⟩ := hodd; refine ⟨t - 3, by omega⟩
      have hprop := lambdaExtremalSeq_two_odd_ge (n := n) hd6 hodd hn
      have ha : lambdaExtremalSeq n (2 * k + 7) 2 ⟨2 * k + 4, by omega⟩ =
          (2 * n - 3 * (2 * k + 7) + 3) / 4 := by
        dsimp only [lambdaExtremalSeq]
        rw [ite_eq_left rfl, ite_eq_left hodd, ite_eq_right (by simp), ite_eq_right (by simp),
          ite_eq_left (by simp)]
      have hb : lambdaExtremalSeq n (2 * k + 7) 2 ⟨2 * k + 5, by omega⟩ =
          (2 * n - 3 * (2 * k + 7) + 5) / 4 := by
        dsimp only [lambdaExtremalSeq]
        rw [ite_eq_left rfl, ite_eq_left hodd, ite_eq_right (by simp), ite_eq_right (by simp),
          ite_eq_right (by simp), ite_eq_left (by simp)]
      have hp : lambdaExtremalSeq n (2 * k + 7) 2 ⟨2 * k + 6, by omega⟩ = 2 := by
        dsimp only [lambdaExtremalSeq]
        rw [ite_eq_left rfl, ite_eq_left hodd, ite_eq_right (by simp), ite_eq_left (by simp)]
      have hl : lambdaExtremalSeq n (2 * k + 7) 2 (Fin.last (2 * k + 7)) = 1 := by
        simp [lambdaExtremalSeq, hodd]
      have hval := seqF_seq_lam2_odd (lambdaExtremalSeq n (2 * k + 7) 2) ha hb hp hl
        (fun i hi ↦ (hprop i).2.2 (by omega))
      simp only [↓reduceIte, hodd]
      rw [hval]
      have hd_sub : 2 * (2 * k + 7 - 3) = 4 * k + 8 := by omega
      rw [hd_sub]
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 6 := by
        obtain ⟨t, ht⟩ := heven; refine ⟨t - 3, by omega⟩
      have hnot_odd : ¬ Odd (2 * k + 6) := Nat.not_odd_iff_even.mpr heven
      have hprop := lambdaExtremalSeq_two_even_ge (n := n) hd6 heven hn
      have ha : lambdaExtremalSeq n (2 * k + 6) 2 ⟨2 * k + 4, by omega⟩ =
          if 2 * n = 3 * (2 * k + 6) + 2 then 1 else (2 * n - 3 * (2 * k + 6) + 6) / 4 := by
        dsimp only [lambdaExtremalSeq]
        rw [ite_eq_left rfl, ite_eq_right hnot_odd, ite_eq_right (by simp),
          ite_eq_left (by simp)]
      have hb : lambdaExtremalSeq n (2 * k + 6) 2 ⟨2 * k + 5, by omega⟩ =
          if 2 * n = 3 * (2 * k + 6) + 2 then 2 else (2 * n - 3 * (2 * k + 6) + 4) / 4 := by
        dsimp only [lambdaExtremalSeq]
        rw [ite_eq_left rfl, ite_eq_right hnot_odd, ite_eq_right (by simp),
          ite_eq_right (by simp), ite_eq_left (by simp)]
      have hl : lambdaExtremalSeq n (2 * k + 6) 2 (Fin.last (2 * k + 6)) = 1 := by
        simp [lambdaExtremalSeq, hnot_odd]
      have hval := seqF_seq_lam2_even (lambdaExtremalSeq n (2 * k + 6) 2) ha hb hl
        (fun i hi ↦ (hprop i).2.2.2 (by omega))
      simp only [↓reduceIte, hnot_odd]
      rw [hval]
      have hd_sub : 2 * (2 * k + 6 - 3) = 4 * k + 6 := by omega
      rw [hd_sub]
      split_ifs <;> ring
  · have hn3 : 2 * d + 2 ≤ n := h3
    by_cases hd6' : d = 6
    · subst hd6'
      obtain ⟨hp, e0, e1, e2, ea, eb, ep, el⟩ := lambdaExtremalSeq_three_prop hd6 h3
      have hval := seqF_seq_lam34 hd6 _ e0 e1 e2 ea eb ep el (fun i h3' hm ↦ (hp i).2.2.2 h3' hm)
      rw [ite_eq_right (by omega), ite_eq_left rfl, hval]
      simp only [↓reduceIte]
      split_ifs with h_eq h_odd
      · omega
      · obtain ⟨t, ht⟩ := h_odd; omega
      · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd; omega
    · have hd7 : 7 ≤ d := by omega
      obtain ⟨hp, e0, e1, e2, ea, eb, ep, el⟩ := lambdaExtremalSeq_three_prop hd6 h3
      have hval := seqF_seq_lam34 hd6 _ e0 e1 e2 ea eb ep el (fun i h3' hm ↦ (hp i).2.2.2 h3' hm)
      rw [ite_eq_right (by omega), ite_eq_left rfl, hval, ite_eq_right hd6']
      split_ifs with h_eq h_odd
      · omega
      · obtain ⟨t, ht⟩ := h_odd
        set p := ((n - 2 * d + 1) / 2) * ((n - 2 * d + 3) / 2)
        have hlin : 3 + 3 * 2 + 2 * 2 + 4 * (d - 7) + 2 * ((n - 2 * d + 1) / 2) +
            ((n - 2 * d + 3) / 2) * 3 + 3 = (5 * n - 13 - 2 * d) / 2 := by omega
        linarith
      · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp h_odd
        set p := ((n - 2 * d) / 2) * ((n - 2 * d + 4) / 2)
        have hlin : 3 + 3 * 2 + 2 * 2 + 4 * (d - 7) + 2 * ((n - 2 * d) / 2) +
            ((n - 2 * d + 4) / 2) * 3 + 3 = (5 * n - 12 - 2 * d) / 2 := by omega
        linarith
  · have hn4 : 2 * d + 6 ≤ n := h4
    by_cases hd6' : d = 6
    · subst hd6'
      obtain ⟨hp, e0, e1, e2, ea, eb, ep, el⟩ := lambdaExtremalSeq_four_prop hd6 h4
      have hval := seqF_seq_lam34 hd6 _ e0 e1 e2 ea eb ep el (fun i h3' hm ↦ (hp i).2.2.2.2 h3' hm)
      rw [ite_eq_left rfl] at hval
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
      by_cases h_eq : n = 18
      · rw [hval]; clear hval; simp only [h_eq, ↓reduceIte]
      · rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hev : Even n := ⟨t, ht⟩
          have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
          rw [hval]; clear hval; simp only [h_eq, hno, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd]
          set p := (n - 12 - 4) / 2 * ((n - 12 + 2) / 2)
          omega
        · have hodd : Odd n := ⟨t, ht⟩
          rw [hval]; clear hval; simp only [h_eq, hodd, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd]
          set p := (n - 12 - 3) / 2 * ((n - 12 + 1) / 2)
          omega
    · have hd7 : 7 ≤ d := by omega
      obtain ⟨hp, e0, e1, e2, ea, eb, ep, el⟩ := lambdaExtremalSeq_four_prop hd6 h4
      have hval := seqF_seq_lam34 hd6 _ e0 e1 e2 ea eb ep el (fun i h3' hm ↦ (hp i).2.2.2.2 h3' hm)
      rw [ite_eq_right hd6'] at hval
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hd6', ite_eq_right hd6']
      by_cases h_eq : n = 2 * d + 6
      · rw [hval]; clear hval; simp only [h_eq, ↓reduceIte]; omega
      · rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hev : Even n := ⟨t, ht⟩
          have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
          rw [hval]; clear hval; simp only [h_eq, hno, ↓reduceIte]
          have h2t : n = 2 * t := by omega
          rw [h2t] at hn4 h_eq ⊢
          generalize ((2 * t - 2 * d - 4) / 2) * ((2 * t - 2 * d + 2) / 2) = p
          omega
        · have hodd : Odd n := ⟨t, ht⟩
          rw [hval]; clear hval; simp only [h_eq, hodd, ↓reduceIte]
          set p := (n - 2 * d - 3) / 2 * ((n - 2 * d + 1) / 2)
          omega

/-- `G(X_{n,d}^{\lambda})` realizes a bipartite graph of order `n`, diameter `d`, and
edge-connectivity `lam` (`isEdgeConnected_seqGraph`). -/
theorem seqGraph_lambdaExtremalSeq_realizes {n d lam : ℕ} (hadm : EdgeExtremalAdmissible n d lam) :
    Fintype.card (SeqVert (lambdaExtremalSeq n d lam)) = n ∧
      (SeqGraph (lambdaExtremalSeq n d lam)).IsBipartite ∧
      (SeqGraph (lambdaExtremalSeq n d lam)).diam = d ∧
      (SeqGraph (lambdaExtremalSeq n d lam)).IsEdgeConnected lam := by
  have hB := edgeConnLayerSeq_lambdaExtremalSeq hadm
  have hpos : ∀ i : Fin (d + 1), 0 < lambdaExtremalSeq n d lam i := by
    intro i
    have hi := i.isLt
    by_cases hid : i.val = d
    · rw [(Fin.ext hid : i = Fin.last d), hB.b6]; omega
    · exact hB.b3 (Fin.last d) (by have := hadm.1; simp; omega)
        (by rw [hB.b6]; omega) i (by simp; omega)
  refine ⟨?_, isBipartite_seqGraph _, ?_, ?_⟩
  · rw [card_seqVert, hB.b2]
  · exact diam_seqGraph (by have := hadm.1; omega) hpos
  · exact isEdgeConnected_seqGraph hpos hB.b4 hB.b5

end Papers.arxiv_2509_01825
