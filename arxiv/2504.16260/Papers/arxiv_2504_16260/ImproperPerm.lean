/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "On Euler's magic matrices
   of sizes $3$ and $8$", arXiv:2504.16260, https://arxiv.org/abs/2504.16260, DOI:
   https://doi.org/10.4064/aa250422-2-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2504_16260.Defs
public import Papers.arxiv_2504_16260.Impossibility3x3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Improper Euler's Magic Matrices for $n \ge 4$ and Near-Proper $5 \times 5$ Examples

This module formalizes Section 4 (`\label{n=5}`) and the existence characterization across all
positive integers $n \ge 1$ from Section 1 of Peter Müller, *On Euler's magic matrices of sizes
$3$ and $8$* (`arXiv:2504.16260v2`).

## Main declarations

- `eulerPermEven` and `eulerPermOdd`: the permutations
  $\sigma = (1\;2\;\ldots\;n-1)(n)$ (for even $n \ge 4$) and
  $\sigma = (1\;2\;\ldots\;k-1)(k)(k+1\;\ldots\;2k-1)$ (for odd $n = 2k - 1 \ge 5$).
- `isEulerMagicMatrix_eulerPerm_of_four_le`: for every $n \ge 4$ and every nontrivial commutative
  ring $R$, the permutation matrix $M(\sigma)$ is an Euler's magic matrix (`n=5`).
- `not_isProperMatrix_permMatrix_of_two_le`: no permutation matrix of size $n \ge 2$ is proper.
- `exists_eulerMagicMatrix_rat_iff`: for $n \ge 1$, an Euler's magic matrix in
  $\mathbb{Q}^{n \times n}$ exists if and only if $n \neq 3$.
- `nearProperFiveMatrix₁` through `nearProperFiveMatrix₅`: the five $5 \times 5$ integer Euler's
  magic matrices with $24$ distinct squared entries and one repeated square pair.

## Source correspondence

- Section 4 (`euler_magic_matrices_v2.tex`, lines 549–642): `eulerPermEven`, `eulerPermOdd`,
  `isEulerMagicMatrix_eulerPerm_of_four_le`, `not_isProperMatrix_permMatrix_of_two_le`,
  `nearProperFiveMatrix₁`–`nearProperFiveMatrix₅`.
- Section 1 existence summary (`euler_magic_matrices_v2.tex`, lines 119–122):
  `exists_eulerMagicMatrix_rat_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16260

open Matrix Equiv

private lemma permMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R]
    (σ : Perm (Fin n)) (i j : Fin n) :
    (σ.permMatrix R) i j = if σ i = j then 1 else 0 := by
  simp [Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Every permutation matrix $M(\sigma)$ satisfies $M(\sigma) M(\sigma)^T = I_n$. -/
theorem permMatrix_mul_transpose_self {n : ℕ} {R : Type*} [CommRing R]
    (σ : Perm (Fin n)) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- No permutation matrix of size $n \ge 2$ is proper, since all entry squares lie in $\{0, 1\}$. -/
theorem not_isProperMatrix_permMatrix_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {R : Type*} [CommRing R] (σ : Perm (Fin n)) :
    ¬ IsProperMatrix (σ.permMatrix R) := by
  intro hprop
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congr_arg Fin.val h
    dsimp [i0, i1] at this
    omega
  obtain ⟨j0, hj0⟩ : ∃ j : Fin n, σ i0 ≠ j := by
    by_cases h : σ i0 = i0
    · exact ⟨i1, fun h' ↦ hi01 (h.symm.trans h')⟩
    · exact ⟨i0, h⟩
  obtain ⟨j1, hj1⟩ : ∃ j : Fin n, σ i1 ≠ j := by
    by_cases h : σ i1 = i1
    · exact ⟨i0, fun h' ↦ hi01 (h.symm.trans h').symm⟩
    · exact ⟨i1, h⟩
  have hsq : (σ.permMatrix R) i0 j0 ^ 2 = (σ.permMatrix R) i1 j1 ^ 2 := by
    simp [hj0, hj1]
  have heq := @hprop (i0, j0) (i1, j1) hsq
  exact hi01 (congr_arg Prod.fst heq)

/-- Coordinate formula for the $(2k - 1)$-cycle fixing $2k - 1$ on $\{0, \dots, 2k - 1\}$. -/
def evenFwd (k x : ℕ) : ℕ :=
  if x = 2 * k - 1 then x else (x + 1) % (2 * k - 1)

/-- Inverse coordinate formula for `evenFwd`. -/
def evenInv (k x : ℕ) : ℕ :=
  if x = 2 * k - 1 then x else (x + (2 * k - 2)) % (2 * k - 1)

lemma evenFwd_lt (k x : ℕ) (hk : 2 ≤ k) (hx : x < 2 * k) :
    evenFwd k x < 2 * k := by
  dsimp [evenFwd]
  split_ifs
  · exact hx
  · have hlt : (x + 1) % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt _ (by omega)
    omega

lemma evenInv_lt (k x : ℕ) (hk : 2 ≤ k) (hx : x < 2 * k) :
    evenInv k x < 2 * k := by
  dsimp [evenInv]
  split_ifs
  · exact hx
  · have hlt : (x + (2 * k - 2)) % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt _ (by omega)
    omega

lemma evenInv_evenFwd (k x : ℕ) (hk : 2 ≤ k) (hx : x < 2 * k) :
    evenInv k (evenFwd k x) = x := by
  by_cases h1 : x = 2 * k - 1
  · simp [evenFwd, evenInv, h1]
  · have hlt : (x + 1) % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt _ (by omega)
    have hf : evenFwd k x = (x + 1) % (2 * k - 1) := by simp [evenFwd, h1]
    rw [hf]
    have hi : evenInv k ((x + 1) % (2 * k - 1)) =
        ((x + 1) % (2 * k - 1) + (2 * k - 2)) % (2 * k - 1) := by
      simp [evenInv, Nat.ne_of_lt hlt]
    rw [hi]
    have hmod : ((x + 1) % (2 * k - 1) + (2 * k - 2)) % (2 * k - 1) =
        (x + 1 + (2 * k - 2)) % (2 * k - 1) := by simp [Nat.add_mod]
    rw [hmod]
    have heq : x + 1 + (2 * k - 2) = x + (2 * k - 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma evenFwd_evenInv (k x : ℕ) (hk : 2 ≤ k) (hx : x < 2 * k) :
    evenFwd k (evenInv k x) = x := by
  by_cases h1 : x = 2 * k - 1
  · simp [evenFwd, evenInv, h1]
  · have hlt : (x + (2 * k - 2)) % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt _ (by omega)
    have hi : evenInv k x = (x + (2 * k - 2)) % (2 * k - 1) := by simp [evenInv, h1]
    rw [hi]
    have hf : evenFwd k ((x + (2 * k - 2)) % (2 * k - 1)) =
        ((x + (2 * k - 2)) % (2 * k - 1) + 1) % (2 * k - 1) := by
      simp [evenFwd, Nat.ne_of_lt hlt]
    rw [hf]
    have hmod : ((x + (2 * k - 2)) % (2 * k - 1) + 1) % (2 * k - 1) =
        (x + (2 * k - 2) + 1) % (2 * k - 1) := by simp [Nat.add_mod]
    rw [hmod]
    have heq : x + (2 * k - 2) + 1 = x + (2 * k - 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The permutation $(1\;2\;\ldots\;n-1)(n)$ on `Fin n` for even $n = 2k \ge 4$ (0-indexed: a
$(n-1)$-cycle on $\{0, \dots, n-2\}$ fixing $n-1$). -/
def eulerPermEven (k : ℕ) (hk : 2 ≤ k) : Perm (Fin (2 * k)) where
  toFun i := ⟨evenFwd k i.val, evenFwd_lt k i.val hk i.isLt⟩
  invFun i := ⟨evenInv k i.val, evenInv_lt k i.val hk i.isLt⟩
  left_inv i := Fin.ext (evenInv_evenFwd k i.val hk i.isLt)
  right_inv i := Fin.ext (evenFwd_evenInv k i.val hk i.isLt)

lemma eulerPermEven_fixed_iff (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k)) :
    eulerPermEven k hk i = i ↔ i.val = 2 * k - 1 := by
  constructor
  · intro h
    have hv : evenFwd k i.val = i.val := congr_arg Fin.val h
    dsimp [evenFwd] at hv
    split_ifs at hv with h1
    · exact h1
    · exfalso
      have hi : i.val < 2 * k - 1 := by omega
      by_cases htop : i.val + 1 = 2 * k - 1
      · rw [htop, Nat.mod_self] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
  · intro h
    ext
    simp [eulerPermEven, evenFwd, h]

lemma eulerPermEven_rev_iff (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k)) :
    eulerPermEven k hk i = Fin.rev i ↔ i.val = k - 1 := by
  constructor
  · intro h
    have hv : evenFwd k i.val = (Fin.rev i).val := congr_arg Fin.val h
    dsimp [evenFwd, Fin.rev] at hv
    split_ifs at hv with h1
    · omega
    · have hi : i.val < 2 * k - 1 := by omega
      by_cases htop : i.val + 1 = 2 * k - 1
      · rw [htop, Nat.mod_self] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
  · intro h
    ext
    simp only [Fin.val_rev, Equiv.coe_fn_mk, eulerPermEven, evenFwd]
    split_ifs
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- Coordinate formula for $(1\;\dots\;k-1)(k)(k+1\;\dots\;2k-1)$ on $\{0, \dots, 2k - 2\}$. -/
def oddFwd (k x : ℕ) : ℕ :=
  if x < k - 1 then (x + 1) % (k - 1)
  else if x = k - 1 then x
  else k + (x - k + 1) % (k - 1)

/-- Inverse coordinate formula for `oddFwd`. -/
def oddInv (k x : ℕ) : ℕ :=
  if x < k - 1 then (x + (k - 2)) % (k - 1)
  else if x = k - 1 then x
  else k + (x - k + (k - 2)) % (k - 1)

lemma oddFwd_lt (k x : ℕ) (hk : 3 ≤ k) (hx : x < 2 * k - 1) :
    oddFwd k x < 2 * k - 1 := by
  dsimp [oddFwd]
  split_ifs
  · have hlt : (x + 1) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    omega
  · exact hx
  · have hlt : (x - k + 1) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    omega

lemma oddInv_lt (k x : ℕ) (hk : 3 ≤ k) (hx : x < 2 * k - 1) :
    oddInv k x < 2 * k - 1 := by
  dsimp [oddInv]
  split_ifs
  · have hlt : (x + (k - 2)) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    omega
  · exact hx
  · have hlt : (x - k + (k - 2)) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    omega

lemma oddInv_oddFwd (k x : ℕ) (hk : 3 ≤ k) (hx : x < 2 * k - 1) :
    oddInv k (oddFwd k x) = x := by
  by_cases h1 : x < k - 1
  · have hlt : (x + 1) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    have hf : oddFwd k x = (x + 1) % (k - 1) := by simp [oddFwd, h1]
    rw [hf]
    have hi : oddInv k ((x + 1) % (k - 1)) =
        ((x + 1) % (k - 1) + (k - 2)) % (k - 1) := by simp [oddInv, hlt]
    rw [hi]
    have hmod : ((x + 1) % (k - 1) + (k - 2)) % (k - 1) =
        (x + 1 + (k - 2)) % (k - 1) := by simp [Nat.add_mod]
    rw [hmod]
    have heq : x + 1 + (k - 2) = x + (k - 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  · by_cases h2 : x = k - 1
    · simp [oddFwd, oddInv, h2]
    · have hy : k + (x - k + 1) % (k - 1) ≥ k := Nat.le_add_right _ _
      have hf : oddFwd k x = k + (x - k + 1) % (k - 1) := by simp [oddFwd, h1, h2]
      rw [hf]
      have hi : oddInv k (k + (x - k + 1) % (k - 1)) =
          k + ((x - k + 1) % (k - 1) + (k - 2)) % (k - 1) := by
        dsimp [oddInv]
        rw [ite_eq_right (fun _ ↦ by omega), ite_eq_right (fun _ ↦ by omega)]
        simp
      rw [hi]
      have hsub : x - k < k - 1 := by omega
      have hmod : ((x - k + 1) % (k - 1) + (k - 2)) % (k - 1) =
          (x - k + 1 + (k - 2)) % (k - 1) := by simp [Nat.add_mod]
      rw [hmod]
      have heq : x - k + 1 + (k - 2) = (x - k) + (k - 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      omega

lemma oddFwd_oddInv (k x : ℕ) (hk : 3 ≤ k) (hx : x < 2 * k - 1) :
    oddFwd k (oddInv k x) = x := by
  by_cases h1 : x < k - 1
  · have hlt : (x + (k - 2)) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    have hi : oddInv k x = (x + (k - 2)) % (k - 1) := by simp [oddInv, h1]
    rw [hi]
    have hf : oddFwd k ((x + (k - 2)) % (k - 1)) =
        ((x + (k - 2)) % (k - 1) + 1) % (k - 1) := by simp [oddFwd, hlt]
    rw [hf]
    have hmod : ((x + (k - 2)) % (k - 1) + 1) % (k - 1) =
        (x + (k - 2) + 1) % (k - 1) := by simp [Nat.add_mod]
    rw [hmod]
    have heq : x + (k - 2) + 1 = x + (k - 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  · by_cases h2 : x = k - 1
    · simp [oddFwd, oddInv, h2]
    · have hy : k + (x - k + (k - 2)) % (k - 1) ≥ k := Nat.le_add_right _ _
      have hi : oddInv k x = k + (x - k + (k - 2)) % (k - 1) := by simp [oddInv, h1, h2]
      rw [hi]
      have hf : oddFwd k (k + (x - k + (k - 2)) % (k - 1)) =
          k + ((x - k + (k - 2)) % (k - 1) + 1) % (k - 1) := by
        dsimp [oddFwd]
        rw [ite_eq_right (fun _ ↦ by omega), ite_eq_right (fun _ ↦ by omega)]
        simp
      rw [hf]
      have hsub : x - k < k - 1 := by omega
      have hmod : ((x - k + (k - 2)) % (k - 1) + 1) % (k - 1) =
          (x - k + (k - 2) + 1) % (k - 1) := by simp [Nat.add_mod]
      rw [hmod]
      have heq : x - k + (k - 2) + 1 = (x - k) + (k - 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      omega

/-- The permutation $(1\;2\;\ldots\;k-1)(k)(k+1\;\ldots\;2k-1)$ on `Fin (2 * k - 1)` for odd
$n = 2k - 1 \ge 5$ ($k \ge 3$). -/
def eulerPermOdd (k : ℕ) (hk : 3 ≤ k) : Perm (Fin (2 * k - 1)) where
  toFun i := ⟨oddFwd k i.val, oddFwd_lt k i.val hk i.isLt⟩
  invFun i := ⟨oddInv k i.val, oddInv_lt k i.val hk i.isLt⟩
  left_inv i := Fin.ext (oddInv_oddFwd k i.val hk i.isLt)
  right_inv i := Fin.ext (oddFwd_oddInv k i.val hk i.isLt)

lemma eulerPermOdd_fixed_iff (k : ℕ) (hk : 3 ≤ k) (i : Fin (2 * k - 1)) :
    eulerPermOdd k hk i = i ↔ i.val = k - 1 := by
  constructor
  · intro h
    have hv : oddFwd k i.val = i.val := congr_arg Fin.val h
    dsimp [oddFwd] at hv
    split_ifs at hv with h1 h2
    · exfalso
      by_cases htop : i.val + 1 = k - 1
      · rw [htop, Nat.mod_self] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
    · exact h2
    · exfalso
      have hi : i.val - k < k - 1 := by omega
      by_cases htop : i.val - k + 1 = k - 1
      · rw [htop, Nat.mod_self] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
  · intro h
    ext
    simp [eulerPermOdd, oddFwd, h]

lemma eulerPermOdd_rev_iff (k : ℕ) (hk : 3 ≤ k) (i : Fin (2 * k - 1)) :
    eulerPermOdd k hk i = Fin.rev i ↔ i.val = k - 1 := by
  constructor
  · intro h
    have hv : oddFwd k i.val = (Fin.rev i).val := congr_arg Fin.val h
    dsimp [oddFwd, Fin.rev] at hv
    split_ifs at hv with h1 h2
    · exfalso
      have hlt : (i.val + 1) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
      omega
    · exact h2
    · exfalso
      omega
  · intro h
    ext
    simp [eulerPermOdd, oddFwd, Fin.rev, h]
    omega

/-- **Theorem 4.1 (`n=5`)**: For every $n \ge 4$ and every nontrivial commutative ring $R$, there
exists a permutation $\sigma \in S_n$ whose permutation matrix $M(\sigma) \in R^{n \times n}$ is an
Euler's magic matrix (with $\gamma = 1$). -/
theorem isEulerMagicMatrix_eulerPerm_of_four_le
    {n : ℕ} [NeZero n] (hn : 4 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ σ : Perm (Fin n), IsEulerMagicMatrix (σ.permMatrix R) := by
  rcases Nat.even_or_odd n with ⟨k, hk2⟩ | ⟨k, hk2⟩
  · have hn2k : n = 2 * k := by omega
    subst hn2k
    have hk : 2 ≤ k := by omega
    refine ⟨eulerPermEven k hk, 1, one_ne_zero, ?_, ?_, ?_⟩
    · rw [permMatrix_mul_transpose_self, one_smul]
    · let i_fix : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
      rw [Finset.sum_eq_single i_fix]
      · have hfix : eulerPermEven k hk i_fix = i_fix :=
          (eulerPermEven_fixed_iff k hk i_fix).mpr rfl
        simp [hfix]
      · intro i _ hne
        have hnotfix : eulerPermEven k hk i ≠ i := by
          intro h
          apply hne
          ext
          exact (eulerPermEven_fixed_iff k hk i).mp h
        simp [hnotfix]
      · intro h
        exact absurd (Finset.mem_univ i_fix) h
    · let i_anti : Fin (2 * k) := ⟨k - 1, by omega⟩
      rw [Finset.sum_eq_single i_anti]
      · have hrev : eulerPermEven k hk i_anti = Fin.rev i_anti :=
          (eulerPermEven_rev_iff k hk i_anti).mpr rfl
        simp [hrev]
      · intro i _ hne
        have hnotrev : eulerPermEven k hk i ≠ Fin.rev i := by
          intro h
          apply hne
          ext
          exact (eulerPermEven_rev_iff k hk i).mp h
        simp [hnotrev]
      · intro h
        exact absurd (Finset.mem_univ i_anti) h
  · have hn2k : n = 2 * (k + 1) - 1 := by omega
    subst hn2k
    have hk : 3 ≤ k + 1 := by omega
    refine ⟨eulerPermOdd (k + 1) hk, 1, one_ne_zero, ?_, ?_, ?_⟩
    · rw [permMatrix_mul_transpose_self, one_smul]
    · let i_fix : Fin (2 * (k + 1) - 1) := ⟨(k + 1) - 1, by omega⟩
      rw [Finset.sum_eq_single i_fix]
      · have hfix : eulerPermOdd (k + 1) hk i_fix = i_fix :=
          (eulerPermOdd_fixed_iff (k + 1) hk i_fix).mpr rfl
        simp [hfix]
      · intro i _ hne
        have hnotfix : eulerPermOdd (k + 1) hk i ≠ i := by
          intro h
          apply hne
          ext
          exact (eulerPermOdd_fixed_iff (k + 1) hk i).mp h
        simp [hnotfix]
      · intro h
        exact absurd (Finset.mem_univ i_fix) h
    · let i_anti : Fin (2 * (k + 1) - 1) := ⟨(k + 1) - 1, by omega⟩
      rw [Finset.sum_eq_single i_anti]
      · have hrev : eulerPermOdd (k + 1) hk i_anti = Fin.rev i_anti :=
          (eulerPermOdd_rev_iff (k + 1) hk i_anti).mpr rfl
        simp [hrev]
      · intro i _ hne
        have hnotrev : eulerPermOdd (k + 1) hk i ≠ Fin.rev i := by
          intro h
          apply hne
          ext
          exact (eulerPermOdd_rev_iff (k + 1) hk i).mp h
        simp [hnotrev]
      · intro h
        exact absurd (Finset.mem_univ i_anti) h

/-- **Existence characterization across all sizes $n \ge 1$** (Section 1): an Euler's magic
matrix in $\mathbb{Q}^{n \times n}$ exists if and only if $n \neq 3$. -/
theorem exists_eulerMagicMatrix_rat_iff {n : ℕ} [NeZero n] :
    (∃ M : Matrix (Fin n) (Fin n) ℚ, IsEulerMagicMatrix M) ↔ n ≠ 3 := by
  constructor
  · rintro ⟨M, hM⟩ rfl
    exact no_eulerMagicMatrix_three M hM
  · intro hn3
    have hn0 : n ≠ 0 := NeZero.ne n
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, isEulerMagicMatrix_one_of_ne_zero 1 one_ne_zero⟩
    · by_cases hn2 : n = 2
      · subst hn2
        refine ⟨mat2 1 1 1 (-1), (isEulerMagicMatrix_two_iff _).mpr ?_⟩
        exact ⟨1, by norm_num, Or.inl rfl⟩
      · have hn4 : 4 ≤ n := by omega
        rcases isEulerMagicMatrix_eulerPerm_of_four_le hn4 ℚ with ⟨σ, hσ⟩
        exact ⟨σ.permMatrix ℚ, hσ⟩

/-- First $5 \times 5$ near-proper Euler's magic matrix in Section 4 ($\gamma = 20449$, repeated
square $20^2$ at $(3,2)$ and $(5,3)$ in 1-based indexing). -/
def nearProperFiveMatrix₁ : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -106 | 0, 1 => -32  | 0, 2 => -8   | 0, 3 => -75  | 0, 4 => -50
    | 1, 0 => -4   | 1, 1 => -38  | 1, 2 => -120 | 1, 3 => 58   | 1, 4 => -35
    | 2, 0 => 24   | 2, 1 => 20   | 2, 2 => -73  | 2, 3 => -88  | 2, 4 => 80
    | 3, 0 => 61   | 3, 1 => 66   | 3, 2 => -16  | 3, 3 => -46  | 3, 4 => -100
    | 4, 0 => 70   | 4, 1 => -115 | 4, 2 => 20   | 4, 3 => -40  | 4, 4 => -18
    | _, _ => 0

/-- Second $5 \times 5$ near-proper Euler's magic matrix in Section 4 ($\gamma = 30625$, repeated
square $(\pm 82)^2$ at $(4,2)$ and $(5,2)$ in 1-based indexing). -/
def nearProperFiveMatrix₂ : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 4    | 0, 1 => 3    | 0, 2 => 40   | 0, 3 => -94  | 0, 4 => -142
    | 1, 0 => -29  | 1, 1 => -128 | 1, 2 => -90  | 1, 3 => 44   | 1, 4 => -58
    | 2, 0 => 154  | 2, 1 => 28   | 2, 2 => -35  | 2, 3 => 56   | 2, 4 => -42
    | 3, 0 => 74   | 3, 1 => -82  | 3, 2 => -10  | 3, 3 => -114 | 3, 4 => 73
    | 4, 0 => -24  | 4, 1 => 82   | 4, 2 => -140 | 4, 3 => -61  | 4, 4 => 2
    | _, _ => 0

/-- Third $5 \times 5$ near-proper Euler's magic matrix in Section 4 ($\gamma = 140625$, repeated
square $102^2$ at $(3,2)$ and $(4,2)$ in 1-based indexing). -/
def nearProperFiveMatrix₃ : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -204 | 0, 1 => -38  | 0, 2 => 10   | 0, 3 => -11  | 0, 4 => -312
    | 1, 0 => 54   | 1, 1 => -262 | 1, 2 => -260 | 1, 3 => 36   | 1, 4 => -13
    | 2, 0 => -84  | 2, 1 => 102  | 2, 2 => -165 | 2, 3 => -306 | 2, 4 => 48
    | 3, 0 => 291  | 3, 1 => 102  | 3, 2 => -40  | 3, 3 => -56  | 3, 4 => -202
    | 4, 0 => 66   | 4, 1 => -223 | 4, 2 => 210  | 4, 3 => -206 | 4, 4 => -2
    | _, _ => 0

/-- Fourth $5 \times 5$ near-proper Euler's magic matrix in Section 4 ($\gamma = 253009$, repeated
square $(\pm 188)^2$ at $(1,4)$ and $(5,2)$ in 1-based indexing). -/
def nearProperFiveMatrix₄ : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 29   | 0, 1 => -218 | 0, 2 => -370 | 0, 3 => -188 | 0, 4 => 180
    | 1, 0 => 88   | 1, 1 => -384 | 1, 2 => 22   | 1, 3 => 158  | 1, 4 => -269
    | 2, 0 => -160 | 2, 1 => 58   | 2, 2 => -40  | 2, 3 => -333 | 2, 4 => -334
    | 3, 0 => 210  | 3, 1 => -139 | 3, 2 => 304  | 3, 3 => -286 | 3, 4 => 124
    | 4, 0 => 418  | 4, 1 => 188  | 4, 2 => -147 | 4, 3 => -4   | 4, 4 => -146
    | _, _ => 0

/-- Fifth $5 \times 5$ near-proper Euler's magic matrix in Section 4 ($\gamma = 390625$, repeated
square $(-392)^2$ at $(1,1)$ and $(2,4)$ in 1-based indexing). -/
def nearProperFiveMatrix₅ : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -392 | 0, 1 => -336 | 0, 2 => -21  | 0, 3 => 282  | 0, 4 => 210
    | 1, 0 => 177  | 1, 1 => -384 | 1, 2 => -24  | 1, 3 => -392 | 1, 4 => 240
    | 2, 0 => 408  | 2, 1 => -186 | 2, 2 => -246 | 2, 3 => 357  | 2, 4 => -40
    | 3, 0 => -48  | 3, 1 => -309 | 3, 2 => 176  | 3, 3 => -42  | 3, 4 => -510
    | 4, 0 => -192 | 4, 1 => 14   | 4, 2 => -546 | 4, 3 => -168 | 4, 4 => -165
    | _, _ => 0

/-- All five $5 \times 5$ matrices in Section 4 are Euler's magic matrices whose squared entries
take $24$ distinct values (failing properness only at the single highlighted pair). -/
theorem nearProperFiveMatrices_valid :
    IsEulerMagicMatrix nearProperFiveMatrix₁ ∧
      (Finset.univ.image fun p : Fin 5 × Fin 5 ↦ nearProperFiveMatrix₁ p.1 p.2 ^ 2).card = 24 ∧
    IsEulerMagicMatrix nearProperFiveMatrix₂ ∧
      (Finset.univ.image fun p : Fin 5 × Fin 5 ↦ nearProperFiveMatrix₂ p.1 p.2 ^ 2).card = 24 ∧
    IsEulerMagicMatrix nearProperFiveMatrix₃ ∧
      (Finset.univ.image fun p : Fin 5 × Fin 5 ↦ nearProperFiveMatrix₃ p.1 p.2 ^ 2).card = 24 ∧
    IsEulerMagicMatrix nearProperFiveMatrix₄ ∧
      (Finset.univ.image fun p : Fin 5 × Fin 5 ↦ nearProperFiveMatrix₄ p.1 p.2 ^ 2).card = 24 ∧
    IsEulerMagicMatrix nearProperFiveMatrix₅ ∧
      (Finset.univ.image fun p : Fin 5 × Fin 5 ↦ nearProperFiveMatrix₅ p.1 p.2 ^ 2).card = 24 := by
  refine ⟨⟨20449, by decide, ?_, by decide, by decide⟩, by decide,
          ⟨30625, by decide, ?_, by decide, by decide⟩, by decide,
          ⟨140625, by decide, ?_, by decide, by decide⟩, by decide,
          ⟨253009, by decide, ?_, by decide, by decide⟩, by decide,
          ⟨390625, by decide, ?_, by decide, by decide⟩, by decide⟩ <;>
  · ext i j
    revert i j
    decide

end Papers.arxiv_2504_16260
