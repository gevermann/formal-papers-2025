module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2508_07125.PoissonGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D Discrete Poincaré Inequality, Positive Definiteness, and `‖G⁻¹‖ = O(1)`

Formalizes Appendix A (`sec:Proof of ||G^{-1}||`, `main.tex:491-520`) and the effective condition
number scaling in Section 5 (`sec:condition_number`, `main.tex:304-308`) of `arXiv:2508.07125`.

## Main definitions

* `Papers.arxiv_2508_07125.gradEnergy1D`: 1D squared discrete gradient energy with homogeneous
  Dirichlet endpoints.
* `Papers.arxiv_2508_07125.discreteGradEnergy`: 3D squared discrete gradient energy `‖∇_d u‖²`.

## Main results

* `Papers.arxiv_2508_07125.discrete_poincare_1d` and `discrete_poincare_3d`: unconditional
  discrete Poincaré inequalities `∑ u_a² ≤ (L² / 3) · ‖∇_d u‖²` (`main.tex:494`).
* `Papers.arxiv_2508_07125.poissonMatrix_quadForm_ge`: `uᵀ G u ≥ k_min · ‖∇_d u‖²`
  (`main.tex:503-509`).
* `Papers.arxiv_2508_07125.poissonMatrix_posDef`: `G` is positive definite (`main.tex:203, 492`).
* `Papers.arxiv_2508_07125.poissonMatrix_inv_l2_opNorm_le_of_poincare` and
  `poissonMatrix_inv_l2_opNorm_le`: `‖G⁻¹‖ ≤ C² / k_min` and unconditionally
  `‖G⁻¹‖ ≤ L² / (3 k_min) = O(1)` (`main.tex:519`).
* `Papers.arxiv_2508_07125.normalizedPoissonMatrix_inv_l2_opNorm_le`:
  `‖(G')⁻¹‖ ≤ 4 (k_max / k_min) n² = O(N^{2/3})` (`main.tex:307-308`).
-/

public section

namespace Papers.arxiv_2508_07125

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1. 1D and 3D Discrete Gradient Energy and Poincaré Inequality -/

/-- Squared 1D discrete gradient energy with homogeneous zero-Dirichlet ghost endpoints:
`v(0)² + ∑_{r=0}^{n-2} (v(r+1) - v(r))² + v(n-1)²`. -/
def gradEnergy1D {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ r : Fin n, if h : 0 < r.val then (v r - v ⟨r.val - 1, by omega⟩) ^ 2 else v r ^ 2) +
  (∑ r : Fin n, if r.val + 1 < n then 0 else v r ^ 2)

/-- Weighted 1D quadratic form along a line of `n` cells with left/right face weights. -/
private def weightedEnergy1D {n : ℕ} (wL wR : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ r : Fin n,
      if h : 0 < r.val then wL r * (v r - v ⟨r.val - 1, by omega⟩) ^ 2 else wL r * v r ^ 2) +
  (∑ r : Fin n, if r.val + 1 < n then 0 else wR r * v r ^ 2)

/-- 1D summation-by-parts identity for a tridiagonal weighted Dirichlet operator. -/
private lemma tridiag1D_quadForm {n : ℕ} (wL wR : Fin n → ℝ)
    (hmatch : ∀ r : Fin n, ∀ h : r.val + 1 < n, wR r = wL ⟨r.val + 1, h⟩) (v : Fin n → ℝ) :
    ∑ r : Fin n,
      v r * ((wL r + wR r) * v r
        - (if h : 0 < r.val then wL r * v ⟨r.val - 1, by omega⟩ else 0)
        - (if h : r.val + 1 < n then wR r * v ⟨r.val + 1, h⟩ else 0)) =
    weightedEnergy1D wL wR v := by
  cases n with
  | zero => simp [weightedEnergy1D]
  | succ m =>
    have hsplit :
        ∑ r : Fin (m + 1),
          v r * ((wL r + wR r) * v r
            - (if h : 0 < r.val then wL r * v ⟨r.val - 1, by omega⟩ else 0)
            - (if h : r.val + 1 < m + 1 then wR r * v ⟨r.val + 1, h⟩ else 0)) =
        (∑ r : Fin (m + 1), wL r * v r ^ 2) +
        (∑ r : Fin (m + 1), wR r * v r ^ 2) -
        (∑ r : Fin (m + 1),
          if h : 0 < r.val then wL r * v r * v ⟨r.val - 1, by omega⟩ else 0) -
        (∑ r : Fin (m + 1),
          if h : r.val + 1 < m + 1 then wR r * v r * v ⟨r.val + 1, h⟩ else 0) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
    have h1 : ∑ r : Fin (m + 1), wL r * v r ^ 2 =
        wL 0 * v 0 ^ 2 + ∑ j : Fin m, wL j.succ * v j.succ ^ 2 :=
      Fin.sum_univ_succ _
    have h2 : ∑ r : Fin (m + 1), wR r * v r ^ 2 =
        (∑ j : Fin m, wR j.castSucc * v j.castSucc ^ 2) +
        wR (Fin.last m) * v (Fin.last m) ^ 2 :=
      Fin.sum_univ_castSucc _
    have h3 : (∑ r : Fin (m + 1),
          if h : 0 < r.val then wL r * v r * v ⟨r.val - 1, by omega⟩ else 0) =
        ∑ j : Fin m, wL j.succ * v j.succ * v j.castSucc := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : 0 < j.succ.val := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte]
      have hpred : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
        Fin.ext (by simp)
      rw [hpred]
    have h4 : (∑ r : Fin (m + 1),
          if h : r.val + 1 < m + 1 then wR r * v r * v ⟨r.val + 1, h⟩ else 0) =
        ∑ j : Fin m, wR j.castSucc * v j.castSucc * v j.succ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : j.castSucc.val + 1 < m + 1 := by simp [j.isLt]
      simp only [hlt, ↓reduceDIte]
      have hnext : (⟨j.castSucc.val + 1, hlt⟩ : Fin (m + 1)) = j.succ :=
        Fin.ext (by simp)
      rw [hnext]
    have hR1 : (∑ r : Fin (m + 1),
          if h : 0 < r.val then wL r * (v r - v ⟨r.val - 1, by omega⟩) ^ 2
          else wL r * v r ^ 2) =
        wL 0 * v 0 ^ 2 + ∑ j : Fin m, wL j.succ * (v j.succ - v j.castSucc) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]
      apply congrArg (wL 0 * v 0 ^ 2 + ·)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : 0 < j.succ.val := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte]
      have hpred : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
        Fin.ext (by simp)
      rw [hpred]
    have hR2 : (∑ r : Fin (m + 1), if r.val + 1 < m + 1 then 0 else wR r * v r ^ 2) =
        wR (Fin.last m) * v (Fin.last m) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hzero : (∑ j : Fin m, if j.castSucc.val + 1 < m + 1 then (0 : ℝ)
          else wR j.castSucc * v j.castSucc ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hlt : j.castSucc.val + 1 < m + 1 := by simp [j.isLt]
        simp only [hlt, ↓reduceIte]
      rw [hzero, zero_add]
      simp
    have hw : ∀ j : Fin m, wR j.castSucc = wL j.succ := fun j ↦ by
      have hlt : j.castSucc.val + 1 < m + 1 := by simp [j.isLt]
      have hm := hmatch j.castSucc hlt
      have hnext : (⟨j.castSucc.val + 1, hlt⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp)
      rwa [hnext] at hm
    rw [hsplit, h1, h2, h3, h4, weightedEnergy1D, hR1, hR2]
    have hcomb :
        (∑ j : Fin m, wL j.succ * v j.succ ^ 2) +
        (∑ j : Fin m, wR j.castSucc * v j.castSucc ^ 2) -
        (∑ j : Fin m, wL j.succ * v j.succ * v j.castSucc) -
        (∑ j : Fin m, wR j.castSucc * v j.castSucc * v j.succ) =
        ∑ j : Fin m, wL j.succ * (v j.succ - v j.castSucc) ^ 2 := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw j]
      ring
    linarith

private lemma weightedEnergy1D_ge {n : ℕ} (wL wR : Fin n → ℝ) (c : ℝ)
    (hwL : ∀ r, c ≤ wL r) (hwR : ∀ r, c ≤ wR r) (v : Fin n → ℝ) :
    c * gradEnergy1D v ≤ weightedEnergy1D wL wR v := by
  unfold gradEnergy1D weightedEnergy1D
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun r _ ↦ ?_
    split_ifs <;> exact mul_le_mul_of_nonneg_right (hwL r) (sq_nonneg _)
  · refine Finset.sum_le_sum fun r _ ↦ ?_
    split_ifs
    · simp
    · exact mul_le_mul_of_nonneg_right (hwR r) (sq_nonneg _)

/-- Elementary Cauchy–Schwarz inequality `(∑_{t ∈ S} f t)² ≤ |S| · ∑_{t ∈ S} (f t)²`. -/
private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ t ∈ S, f t) ^ 2 ≤ (S.card : ℝ) * ∑ t ∈ S, f t ^ 2 := by
  have hnonneg : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hexpand : ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 =
      2 * ((S.card : ℝ) * ∑ t ∈ S, f t ^ 2 - (∑ t ∈ S, f t) ^ 2) := by
    have hstep : ∀ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 =
        (S.card : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ S, f b) + ∑ b ∈ S, f b ^ 2 := by
      intro a _
      have hterm : ∀ b ∈ S, (f a - f b) ^ 2 = f a ^ 2 - 2 * f a * f b + f b ^ 2 :=
        fun b _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ a ∈ S, 2 * f a * ∑ b ∈ S, f b = 2 * (∑ a ∈ S, f a) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  linarith

/-- Telescoping identity on `Fin n`: `v r` equals the sum of backward differences from `0`
to `r`. -/
private lemma telescope_fin_aux {n : ℕ} (v : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n),
      v ⟨k, hk⟩ = ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.val ≤ k),
        if h : 0 < t.val then v t - v ⟨t.val - 1, by omega⟩ else v t := by
  intro k
  induction k with
  | zero =>
    intro hk
    let r : Fin n := ⟨0, hk⟩
    have hfilt : Finset.univ.filter (fun t : Fin n ↦ t.val ≤ 0) = {r} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, r]
      constructor
      · intro ht; exact Fin.ext (by dsimp only; omega)
      · intro ht; subst ht; simp
    rw [hfilt, Finset.sum_singleton]
    simp [r]
  | succ k ih =>
    intro hk
    let r : Fin n := ⟨k + 1, hk⟩
    have hprev := ih (by omega)
    have hfilt : Finset.univ.filter (fun t : Fin n ↦ t.val ≤ k + 1) =
        insert r (Finset.univ.filter (fun t : Fin n ↦ t.val ≤ k)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, r]
      constructor
      · intro ht
        by_cases hteq : t.val = k + 1
        · left; exact Fin.ext hteq
        · right; omega
      · rintro (rfl | ht)
        · simp
        · omega
    have hnotmem : r ∉ Finset.univ.filter (fun t : Fin n ↦ t.val ≤ k) := by
      simp [r]
    rw [hfilt, Finset.sum_insert hnotmem, ← hprev]
    have hpos : 0 < r.val := Nat.succ_pos k
    simp only [hpos, ↓reduceDIte]
    have hsub : (⟨r.val - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by simp [r])
    rw [hsub]
    ring

/-- 1D discrete Poincaré inequality: `∑ v_r² ≤ n² · gradEnergy1D v`. -/
theorem discrete_poincare_1d {n : ℕ} (v : Fin n → ℝ) :
    ∑ r : Fin n, v r ^ 2 ≤ (n : ℝ) ^ 2 * gradEnergy1D v := by
  let d : Fin n → ℝ := fun t ↦ if h : 0 < t.val then v t - v ⟨t.val - 1, by omega⟩ else v t
  have hd_le : ∑ t : Fin n, d t ^ 2 ≤ gradEnergy1D v := by
    unfold gradEnergy1D
    have h2 : 0 ≤ ∑ r : Fin n, if r.val + 1 < n then (0 : ℝ) else v r ^ 2 := by
      refine Finset.sum_nonneg fun r _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have h1 : ∑ t : Fin n, d t ^ 2 =
        ∑ r : Fin n, if h : 0 < r.val then (v r - v ⟨r.val - 1, by omega⟩) ^ 2 else v r ^ 2 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [d]
      split_ifs <;> rfl
    linarith
  have hpt : ∀ r : Fin n, v r ^ 2 ≤ (n : ℝ) * gradEnergy1D v := by
    intro r
    let S := Finset.univ.filter (fun t : Fin n ↦ t.val ≤ r.val)
    have htel : v r = ∑ t ∈ S, d t := telescope_fin_aux v r.val r.isLt
    have hcs : (∑ t ∈ S, d t) ^ 2 ≤ (S.card : ℝ) * ∑ t ∈ S, d t ^ 2 :=
      sq_sum_le_card_mul_sum_sq' S d
    have hcard : (S.card : ℝ) ≤ n := by
      have h1 : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hsum_le : ∑ t ∈ S, d t ^ 2 ≤ ∑ t : Fin n, d t ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun t ↦ sq_nonneg (d t)
    have hsum_nonneg : 0 ≤ ∑ t ∈ S, d t ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ sq_nonneg (d t)
    calc
      v r ^ 2 = (∑ t ∈ S, d t) ^ 2 := by rw [htel]
      _ ≤ (S.card : ℝ) * ∑ t ∈ S, d t ^ 2 := hcs
      _ ≤ (n : ℝ) * ∑ t : Fin n, d t ^ 2 :=
        mul_le_mul hcard hsum_le hsum_nonneg (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * gradEnergy1D v :=
        mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg n)
  calc
    ∑ r : Fin n, v r ^ 2 ≤ ∑ _r : Fin n, (n : ℝ) * gradEnergy1D v :=
      Finset.sum_le_sum fun r _ ↦ hpt r
    _ = (n : ℝ) * ((n : ℝ) * gradEnergy1D v) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) ^ 2 * gradEnergy1D v := by ring

/-- Squared discrete `L²` gradient energy `‖∇_d u‖²` on the 3D cubic grid (`main.tex:494, 509`),
summing squared finite differences `(u_a - u_b)² / (Δx)²` over all interior faces and
`u_a² / (Δx)²` over all zero-Dirichlet exterior faces in all three coordinate directions. -/
noncomputable def discreteGradEnergy (n : ℕ) (L : ℝ) (u : Fin (n ^ 3) → ℝ) : ℝ :=
  ((n : ℝ) ^ 2 / L ^ 2) *
    ((∑ j : Fin n, ∑ k : Fin n, gradEnergy1D (fun i ↦ u (gridEquiv n (i, j, k)))) +
     (∑ i : Fin n, ∑ k : Fin n, gradEnergy1D (fun j ↦ u (gridEquiv n (i, j, k)))) +
     (∑ i : Fin n, ∑ j : Fin n, gradEnergy1D (fun k ↦ u (gridEquiv n (i, j, k)))))

/-- **3D Discrete Poincaré Inequality** (`main.tex:494`): on an `n × n × n` cubic domain of side
length `L > 0` with homogeneous Dirichlet boundary conditions,
`∑_a u_a² ≤ (L² / 3) · ‖∇_d u‖²`, i.e., `‖u‖₂ ≤ (L / √3) · ‖∇_d u‖₂` with constant `C = L / √3`
independent of the grid size `N = n³`. -/
theorem discrete_poincare_3d {n : ℕ} {L : ℝ} (hL : 0 < L) (u : Fin (n ^ 3) → ℝ) :
    ∑ a : Fin (n ^ 3), u a ^ 2 ≤ (L ^ 2 / 3) * discreteGradEnergy n L u := by
  have hsum_eq : ∑ a : Fin (n ^ 3), u a ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, u (gridEquiv n (i, j, k)) ^ 2 := by
    rw [← Equiv.sum_comp (gridEquiv n)]
    simp only [Fintype.sum_prod_type]
  have hx : ∑ a : Fin (n ^ 3), u a ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ j : Fin n, ∑ k : Fin n, gradEnergy1D (fun i ↦ u (gridEquiv n (i, j, k))) := by
    rw [hsum_eq, Finset.mul_sum]
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, u (gridEquiv n (i, j, k)) ^ 2
        = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, u (gridEquiv n (i, j, k)) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ ≤ ∑ j : Fin n, (n : ℝ) ^ 2 * ∑ k : Fin n,
            gradEnergy1D (fun i ↦ u (gridEquiv n (i, j, k))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ discrete_poincare_1d (fun i ↦ u (gridEquiv n (i, j, k)))
  have hy : ∑ a : Fin (n ^ 3), u a ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ k : Fin n, gradEnergy1D (fun j ↦ u (gridEquiv n (i, j, k))) := by
    rw [hsum_eq, Finset.mul_sum]
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, u (gridEquiv n (i, j, k)) ^ 2
        = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, u (gridEquiv n (i, j, k)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ ≤ ∑ i : Fin n, (n : ℝ) ^ 2 * ∑ k : Fin n,
            gradEnergy1D (fun j ↦ u (gridEquiv n (i, j, k))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ discrete_poincare_1d (fun j ↦ u (gridEquiv n (i, j, k)))
  have hz : ∑ a : Fin (n ^ 3), u a ^ 2 ≤
      (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, gradEnergy1D (fun k ↦ u (gridEquiv n (i, j, k))) := by
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ discrete_poincare_1d (fun k ↦ u (gridEquiv n (i, j, k)))
  have hsum3 : 3 * ∑ a : Fin (n ^ 3), u a ^ 2 ≤ L ^ 2 * discreteGradEnergy n L u := by
    have hLne : L ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hL)
    have hcancel : L ^ 2 * ((n : ℝ) ^ 2 / L ^ 2) = (n : ℝ) ^ 2 := by field_simp
    unfold discreteGradEnergy
    rw [← mul_assoc, hcancel]
    linarith
  linarith

/-! ### 2. Quadratic Form Lower Bound, Positive Definiteness, and `‖G⁻¹‖ = O(1)` -/

/-- Quadratic form lower bound `uᵀ G u ≥ k_min · ‖∇_d u‖²` (`main.tex:503-509`). -/
theorem poissonMatrix_quadForm_ge {n : ℕ} (P : Poisson3DParams n) (u : Fin (n ^ 3) → ℝ) :
    P.kMin * discreteGradEnergy n P.L u ≤ u ⬝ᵥ (poissonMatrix P *ᵥ u) := by
  have hdot : u ⬝ᵥ (poissonMatrix P *ᵥ u) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        u (gridEquiv n (i, j, k)) * (poissonMatrix P *ᵥ u) (gridEquiv n (i, j, k)) := by
    rw [dotProduct, ← Equiv.sum_comp (gridEquiv n)]
    simp only [Fintype.sum_prod_type]
  rw [hdot]
  have hterm : ∀ i j k : Fin n,
      u (gridEquiv n (i, j, k)) * (poissonMatrix P *ᵥ u) (gridEquiv n (i, j, k)) =
      P.invDxSq *
        (u (gridEquiv n (i, j, k)) *
          ((P.kXMinus (i, j, k) + P.kXPlus (i, j, k)) * u (gridEquiv n (i, j, k))
           - (if h : 0 < i.val then
               P.kXMinus (i, j, k) * u (gridEquiv n (⟨i.val - 1, by omega⟩, j, k)) else 0)
           - (if h : i.val + 1 < n then
               P.kXPlus (i, j, k) * u (gridEquiv n (⟨i.val + 1, h⟩, j, k)) else 0)) +
         u (gridEquiv n (i, j, k)) *
          ((P.kYMinus (i, j, k) + P.kYPlus (i, j, k)) * u (gridEquiv n (i, j, k))
           - (if h : 0 < j.val then
               P.kYMinus (i, j, k) * u (gridEquiv n (i, ⟨j.val - 1, by omega⟩, k)) else 0)
           - (if h : j.val + 1 < n then
               P.kYPlus (i, j, k) * u (gridEquiv n (i, ⟨j.val + 1, h⟩, k)) else 0)) +
         u (gridEquiv n (i, j, k)) *
          ((P.kZMinus (i, j, k) + P.kZPlus (i, j, k)) * u (gridEquiv n (i, j, k))
           - (if h : 0 < k.val then
               P.kZMinus (i, j, k) * u (gridEquiv n (i, j, ⟨k.val - 1, by omega⟩)) else 0)
           - (if h : k.val + 1 < n then
               P.kZPlus (i, j, k) * u (gridEquiv n (i, j, ⟨k.val + 1, h⟩)) else 0))) := by
    intro i j k
    rw [poissonMatrix_mulVec_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hX : ∑ j : Fin n, ∑ k : Fin n,
      P.kMin * gradEnergy1D (fun i ↦ u (gridEquiv n (i, j, k))) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        u (gridEquiv n (i, j, k)) *
          ((P.kXMinus (i, j, k) + P.kXPlus (i, j, k)) * u (gridEquiv n (i, j, k))
           - (if h : 0 < i.val then
               P.kXMinus (i, j, k) * u (gridEquiv n (⟨i.val - 1, by omega⟩, j, k)) else 0)
           - (if h : i.val + 1 < n then
               P.kXPlus (i, j, k) * u (gridEquiv n (⟨i.val + 1, h⟩, j, k)) else 0)) := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          u (gridEquiv n (i, j, k)) *
            ((P.kXMinus (i, j, k) + P.kXPlus (i, j, k)) * u (gridEquiv n (i, j, k))
             - (if h : 0 < i.val then
                 P.kXMinus (i, j, k) * u (gridEquiv n (⟨i.val - 1, by omega⟩, j, k)) else 0)
             - (if h : i.val + 1 < n then
                 P.kXPlus (i, j, k) * u (gridEquiv n (⟨i.val + 1, h⟩, j, k)) else 0))) =
        ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
          u (gridEquiv n (i, j, k)) *
            ((P.kXMinus (i, j, k) + P.kXPlus (i, j, k)) * u (gridEquiv n (i, j, k))
             - (if h : 0 < i.val then
                 P.kXMinus (i, j, k) * u (gridEquiv n (⟨i.val - 1, by omega⟩, j, k)) else 0)
             - (if h : i.val + 1 < n then
                 P.kXPlus (i, j, k) * u (gridEquiv n (⟨i.val + 1, h⟩, j, k)) else 0)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [tridiag1D_quadForm (fun i ↦ P.kXMinus (i, j, k)) (fun i ↦ P.kXPlus (i, j, k))
      (fun r hr ↦ P.kXPlus_eq_kXMinus_succ r j k hr)
      (fun i ↦ u (gridEquiv n (i, j, k)))]
    exact weightedEnergy1D_ge _ _ P.kMin
      (fun i ↦ (P.kFace_ge_kMin_all (i, j, k)).1)
      (fun i ↦ (P.kFace_ge_kMin_all (i, j, k)).2.1) _
  have hY : ∑ i : Fin n, ∑ k : Fin n,
      P.kMin * gradEnergy1D (fun j ↦ u (gridEquiv n (i, j, k))) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        u (gridEquiv n (i, j, k)) *
          ((P.kYMinus (i, j, k) + P.kYPlus (i, j, k)) * u (gridEquiv n (i, j, k))
           - (if h : 0 < j.val then
               P.kYMinus (i, j, k) * u (gridEquiv n (i, ⟨j.val - 1, by omega⟩, k)) else 0)
           - (if h : j.val + 1 < n then
               P.kYPlus (i, j, k) * u (gridEquiv n (i, ⟨j.val + 1, h⟩, k)) else 0)) := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          u (gridEquiv n (i, j, k)) *
            ((P.kYMinus (i, j, k) + P.kYPlus (i, j, k)) * u (gridEquiv n (i, j, k))
             - (if h : 0 < j.val then
                 P.kYMinus (i, j, k) * u (gridEquiv n (i, ⟨j.val - 1, by omega⟩, k)) else 0)
             - (if h : j.val + 1 < n then
                 P.kYPlus (i, j, k) * u (gridEquiv n (i, ⟨j.val + 1, h⟩, k)) else 0))) =
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          u (gridEquiv n (i, j, k)) *
            ((P.kYMinus (i, j, k) + P.kYPlus (i, j, k)) * u (gridEquiv n (i, j, k))
             - (if h : 0 < j.val then
                 P.kYMinus (i, j, k) * u (gridEquiv n (i, ⟨j.val - 1, by omega⟩, k)) else 0)
             - (if h : j.val + 1 < n then
                 P.kYPlus (i, j, k) * u (gridEquiv n (i, ⟨j.val + 1, h⟩, k)) else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [tridiag1D_quadForm (fun j ↦ P.kYMinus (i, j, k)) (fun j ↦ P.kYPlus (i, j, k))
      (fun r hr ↦ P.kYPlus_eq_kYMinus_succ i r k hr)
      (fun j ↦ u (gridEquiv n (i, j, k)))]
    exact weightedEnergy1D_ge _ _ P.kMin
      (fun j ↦ (P.kFace_ge_kMin_all (i, j, k)).2.2.1)
      (fun j ↦ (P.kFace_ge_kMin_all (i, j, k)).2.2.2.1) _
  have hZ : ∑ i : Fin n, ∑ j : Fin n,
      P.kMin * gradEnergy1D (fun k ↦ u (gridEquiv n (i, j, k))) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        u (gridEquiv n (i, j, k)) *
          ((P.kZMinus (i, j, k) + P.kZPlus (i, j, k)) * u (gridEquiv n (i, j, k))
           - (if h : 0 < k.val then
               P.kZMinus (i, j, k) * u (gridEquiv n (i, j, ⟨k.val - 1, by omega⟩)) else 0)
           - (if h : k.val + 1 < n then
               P.kZPlus (i, j, k) * u (gridEquiv n (i, j, ⟨k.val + 1, h⟩)) else 0)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [tridiag1D_quadForm (fun k ↦ P.kZMinus (i, j, k)) (fun k ↦ P.kZPlus (i, j, k))
      (fun r hr ↦ P.kZPlus_eq_kZMinus_succ i j r hr)
      (fun k ↦ u (gridEquiv n (i, j, k)))]
    exact weightedEnergy1D_ge _ _ P.kMin
      (fun k ↦ (P.kFace_ge_kMin_all (i, j, k)).2.2.2.2.1)
      (fun k ↦ (P.kFace_ge_kMin_all (i, j, k)).2.2.2.2.2) _
  have hsum_le := add_le_add (add_le_add hX hY) hZ
  have hmul := mul_le_mul_of_nonneg_left hsum_le P.invDxSq_nonneg
  have hlhs : P.kMin * discreteGradEnergy n P.L u =
      P.invDxSq *
        ((∑ j : Fin n, ∑ k : Fin n, P.kMin * gradEnergy1D (fun i ↦ u (gridEquiv n (i, j, k)))) +
         (∑ i : Fin n, ∑ k : Fin n, P.kMin * gradEnergy1D (fun j ↦ u (gridEquiv n (i, j, k)))) +
         (∑ i : Fin n, ∑ j : Fin n,
           P.kMin * gradEnergy1D (fun k ↦ u (gridEquiv n (i, j, k))))) := by
    unfold discreteGradEnergy
    rw [P.invDxSq_eq]
    simp only [← Finset.mul_sum]
    ring
  rw [hlhs]
  exact hmul

/-- Concrete Rayleigh lower bound `uᵀ G u ≥ (3 k_min / L²) · (uᵀ u)` combining
`poissonMatrix_quadForm_ge` and `discrete_poincare_3d`. -/
theorem poissonMatrix_quadForm_ge_const {n : ℕ} (P : Poisson3DParams n)
    (u : Fin (n ^ 3) → ℝ) :
    (3 * P.kMin / P.L ^ 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (poissonMatrix P *ᵥ u) := by
  have hpoinc := discrete_poincare_3d P.hL u
  have hquad := poissonMatrix_quadForm_ge P u
  have hdot_sq : u ⬝ᵥ u = ∑ a : Fin (n ^ 3), u a ^ 2 := by
    simp only [dotProduct, sq]
  have hL2 : 0 < P.L ^ 2 := sq_pos_of_pos P.hL
  have h1 : (3 / P.L ^ 2) * (u ⬝ᵥ u) ≤ discreteGradEnergy n P.L u := by
    rw [hdot_sq]
    have : 3 * ∑ a : Fin (n ^ 3), u a ^ 2 ≤ P.L ^ 2 * discreteGradEnergy n P.L u := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hL2]
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt P.hkMin_pos)
  calc
    (3 * P.kMin / P.L ^ 2) * (u ⬝ᵥ u) = P.kMin * ((3 / P.L ^ 2) * (u ⬝ᵥ u)) := by ring
    _ ≤ P.kMin * discreteGradEnergy n P.L u := h2
    _ ≤ u ⬝ᵥ (poissonMatrix P *ᵥ u) := hquad

/-- For any real symmetric matrix `A` satisfying `c · (uᵀ u) ≤ uᵀ A u`, every eigenvalue of `A` is
at least `c` (Rayleigh quotient lower bound, `main.tex:498-516`). -/
theorem isHermitian_eigenvalue_ge_of_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ u : ι → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)) (i : ι) :
    c ≤ hA.eigenvalues i := by
  let v : ι → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := hA.eigenvectorBasis.orthonormal.1 i
    have hinner : @inner ℝ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [v, star_trivial, dotProduct_comm] using hinner
  have heig : hA.eigenvalues i = v ⬝ᵥ (A *ᵥ v) := by
    simpa [v, star_trivial] using hA.eigenvalues_eq i
  have hq := hc v
  rw [hv_norm, mul_one, ← heig] at hq
  exact hq

/-- Positive definiteness of the 3D heterogeneous Poisson matrix `G` (`main.tex:203, 492`). -/
theorem poissonMatrix_posDef {n : ℕ} (P : Poisson3DParams n) :
    (poissonMatrix P).PosDef := by
  have hH := poissonMatrix_isHermitian P
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  have hconst_pos : 0 < 3 * P.kMin / P.L ^ 2 := by
    have h1 := P.hkMin_pos
    have h2 := P.hL
    positivity
  exact lt_of_lt_of_le hconst_pos
    (isHermitian_eigenvalue_ge_of_quadForm hH (poissonMatrix_quadForm_ge_const P) i)

/-- If a real symmetric matrix `A` has all eigenvalues bounded below by `c > 0`, then `A` is
invertible and `‖A⁻¹‖ ≤ c⁻¹` (`main.tex:519`). -/
theorem l2_opNorm_inv_le_of_eigenvalues_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (heig : ∀ i : ι, c ≤ hA.eigenvalues i) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ c⁻¹ := by
  have hpos : ∀ i, 0 < hA.eigenvalues i := fun i ↦ lt_of_lt_of_le hc (heig i)
  have hdet_ne : A.det ≠ 0 := by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt (hpos i)
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hunit, ?_⟩
  set U : Matrix ι ι ℝ := hA.eigenvectorUnitary.1
  set D : Matrix ι ι ℝ := Matrix.diagonal hA.eigenvalues
  set Dinv : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)
  have hA_eq : A = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have hUstarU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hUUstar : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact mul_inv_cancel₀ (ne_of_gt (hpos i))
  have hA_mul : A * (U * Dinv * Uᴴ) = 1 := by
    calc
      A * (U * Dinv * Uᴴ) = U * D * (Uᴴ * U) * Dinv * Uᴴ := by
        rw [hA_eq]; simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * Uᴴ := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hUUstar]
  have hAinv_eq : A⁻¹ = U * Dinv * Uᴴ := by
    have hmul_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet_ne)
    calc
      A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * (U * Dinv * Uᴴ)) := by rw [hA_mul]
      _ = (A⁻¹ * A) * (U * Dinv * Uᴴ) := (Matrix.mul_assoc _ _ _).symm
      _ = U * Dinv * Uᴴ := by rw [hmul_inv, Matrix.one_mul]
  have hU_le : ‖U‖ ≤ 1 := by
    have hmul : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hUstarU] at hmul
    have hle : ‖U‖ * ‖U‖ ≤ 1 := by rw [← hmul]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUstar_le : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hDinv_le : ‖Dinv‖ ≤ c⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (le_of_lt hc))]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos i))]
    exact inv_anti₀ hc (heig i)
  calc
    ‖A⁻¹‖ = ‖U * Dinv * Uᴴ‖ := by rw [hAinv_eq]
    _ ≤ ‖U * Dinv‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖Dinv‖) * ‖Uᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * c⁻¹) * 1 := by gcongr
    _ = c⁻¹ := by ring

/-- **Appendix A Theorem (`main.tex:491-520`, parametric Poincaré form)**: given any discrete
Poincaré constant `C > 0` satisfying `∑ u_a² ≤ C² · ‖∇_d u‖²`, every eigenvalue of `G` satisfies
`λ_i(G) ≥ k_min / C²`, and `‖G⁻¹‖ ≤ C² / k_min`. -/
theorem poissonMatrix_inv_l2_opNorm_le_of_poincare {n : ℕ} (P : Poisson3DParams n) {C : ℝ}
    (hC : 0 < C)
    (hpoinc : ∀ u : Fin (n ^ 3) → ℝ,
      ∑ a : Fin (n ^ 3), u a ^ 2 ≤ C ^ 2 * discreteGradEnergy n P.L u) :
    IsUnit (poissonMatrix P) ∧ ‖(poissonMatrix P)⁻¹‖ ≤ C ^ 2 / P.kMin := by
  have hconst_pos : 0 < P.kMin / C ^ 2 := div_pos P.hkMin_pos (sq_pos_of_pos hC)
  have hquad : ∀ u : Fin (n ^ 3) → ℝ,
      (P.kMin / C ^ 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (poissonMatrix P *ᵥ u) := by
    intro u
    have hdot_sq : u ⬝ᵥ u = ∑ a : Fin (n ^ 3), u a ^ 2 := by simp only [dotProduct, sq]
    have h1 : (1 / C ^ 2) * (u ⬝ᵥ u) ≤ discreteGradEnergy n P.L u := by
      rw [hdot_sq, one_div, inv_mul_le_iff₀ (sq_pos_of_pos hC)]
      exact hpoinc u
    calc
      (P.kMin / C ^ 2) * (u ⬝ᵥ u) = P.kMin * ((1 / C ^ 2) * (u ⬝ᵥ u)) := by ring
      _ ≤ P.kMin * discreteGradEnergy n P.L u :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt P.hkMin_pos)
      _ ≤ u ⬝ᵥ (poissonMatrix P *ᵥ u) := poissonMatrix_quadForm_ge P u
  have heig := fun i ↦ isHermitian_eigenvalue_ge_of_quadForm (poissonMatrix_isHermitian P) hquad i
  have ⟨hunit, hnorm⟩ :=
    l2_opNorm_inv_le_of_eigenvalues_ge (poissonMatrix_isHermitian P) hconst_pos heig
  refine ⟨hunit, ?_⟩
  simpa [inv_div] using hnorm

/-- **Appendix A Theorem (`main.tex:491-520`, unconditional explicit bound)**: for every `n`,
the 3D heterogeneous Poisson matrix `G` is invertible and satisfies
`‖G⁻¹‖ ≤ L² / (3 k_min) = O(1)` independent of the grid dimension `N = n³`. -/
theorem poissonMatrix_inv_l2_opNorm_le {n : ℕ} (P : Poisson3DParams n) :
    IsUnit (poissonMatrix P) ∧ ‖(poissonMatrix P)⁻¹‖ ≤ P.L ^ 2 / (3 * P.kMin) := by
  have hC : 0 < P.L / Real.sqrt 3 := div_pos P.hL (Real.sqrt_pos.mpr (by norm_num))
  have hCsq : (P.L / Real.sqrt 3) ^ 2 = P.L ^ 2 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have ⟨hunit, hnorm⟩ := poissonMatrix_inv_l2_opNorm_le_of_poincare P hC fun u ↦ by
    rw [hCsq]
    exact discrete_poincare_3d P.hL u
  refine ⟨hunit, ?_⟩
  rw [hCsq, div_div, mul_comm 3 P.kMin] at hnorm
  simpa [mul_comm] using hnorm

/-- **Section 5 Effective Condition Number Scaling (`main.tex:307-308`)**: for the rescaled matrix
`G' = G / (a_max · n²)`, the effective condition number `κ = ‖(G')⁻¹‖` satisfies
`‖(G')⁻¹‖ ≤ 4 (k_max / k_min) · n² = 4 (k_max / k_min) · N^{2/3} = O(N^{2/3})`. -/
theorem normalizedPoissonMatrix_inv_l2_opNorm_le {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) :
    IsUnit (normalizedPoissonMatrix P) ∧
      ‖(normalizedPoissonMatrix P)⁻¹‖ ≤ 4 * (P.kMax / P.kMin) * (n : ℝ) ^ 2 := by
  have ⟨hunit, hinv_le⟩ := poissonMatrix_inv_l2_opNorm_le P
  have hscale_pos : 0 < P.aMax * (n : ℝ) ^ 2 := by
    have h1 := P.aMax_pos hn
    have h2 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hscale_ne : P.aMax * (n : ℝ) ^ 2 ≠ 0 := ne_of_gt hscale_pos
  have hdet_ne : (poissonMatrix P).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv_eq : (normalizedPoissonMatrix P)⁻¹ = (P.aMax * (n : ℝ) ^ 2) • (poissonMatrix P)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [normalizedPoissonMatrix_eq, smul_mul_smul_comm, inv_mul_cancel₀ hscale_ne, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)]
  have hunit' : IsUnit (normalizedPoissonMatrix P) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, normalizedPoissonMatrix_eq,
      Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hscale_ne)) hdet_ne
  refine ⟨hunit', ?_⟩
  rw [hinv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hscale_pos]
  calc
    (P.aMax * (n : ℝ) ^ 2) * ‖(poissonMatrix P)⁻¹‖
      ≤ (P.aMax * (n : ℝ) ^ 2) * (P.L ^ 2 / (3 * P.kMin)) :=
        mul_le_mul_of_nonneg_left hinv_le (le_of_lt hscale_pos)
    _ = 4 * (P.kMax / P.kMin) * (n : ℝ) ^ 2 := by
        rw [P.aMax_eq]
        have hLne : P.L ≠ 0 := ne_of_gt P.hL
        have hkMinne : P.kMin ≠ 0 := ne_of_gt P.hkMin_pos
        field_simp
        ring

end Papers.arxiv_2508_07125
