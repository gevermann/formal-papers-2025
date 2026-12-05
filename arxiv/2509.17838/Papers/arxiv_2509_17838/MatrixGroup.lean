module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2509_17838.Involutions

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# The Matrix Group $\mathcal{M}(n)$ and Subgroup $\mathcal{M}_0(n)$

Formalization of Sections 3--4 of Bhat, Cobeli, Iwai, Ye, and Zaharescu, *Twisted aughts of
alternating involutions* (`arXiv:2509.17838v1`), under standard Lean axioms. Indices use 0-based
`Fin n` matching 1-based `1..n` via `j ↦ (j : ℕ) + 1` (`eqDefMsih`, `LemmaMsihMultiplication`,
`SectionMnM0n`, `SectionPrior`).
-/

@[expose] public section

namespace Papers.arxiv_2509_17838

open Matrix
open scoped Nat

private lemma neg_one_pow_sq (m : ℕ) : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp
private lemma neg_one_pow_mul_succ (m : ℕ) : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, neg_one_pow_sq, one_mul]
private lemma neg_one_pow_cancel (a b c : ℕ) :
    (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ (b + c) = (-1 : ℤ) ^ (a + c) := by
  rw [← pow_add, show a + b + (b + c) = a + c + 2 * b by omega, pow_add, pow_mul]; simp
private lemma neg_one_pow_cancel_left1 (a b c : ℕ) :
    (-1 : ℤ) ^ (a + b + 1) * (-1 : ℤ) ^ (b + c) = (-1 : ℤ) ^ (a + c + 1) := by
  rw [← pow_add, show a + b + 1 + (b + c) = a + c + 1 + 2 * b by omega, pow_add, pow_mul]; simp
private lemma neg_one_pow_cancel_right1 (a b c : ℕ) :
    (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ (b + c + 1) = (-1 : ℤ) ^ (a + c + 1) := by
  rw [← pow_add, show a + b + (b + c + 1) = a + c + 1 + 2 * b by omega, pow_add, pow_mul]; simp
private lemma neg_one_pow_cancel_both1 (a b c : ℕ) :
    (-1 : ℤ) ^ (a + b + 1) * (-1 : ℤ) ^ (b + c + 1) = (-1 : ℤ) ^ (a + c) := by
  rw [← pow_add, show a + b + 1 + (b + c + 1) = a + c + 2 * (b + 1) by omega, pow_add, pow_mul]
  simp
private lemma neg_one_pow_ne_neg (m : ℕ) : (-1 : ℤ) ^ m ≠ (-1 : ℤ) ^ (m + 1) := by
  rw [pow_succ]; exact fun _ ↦ pow_ne_zero m (by decide) (by omega : (-1 : ℤ) ^ m = 0)

/-! ### Left multiplication by $K_j$ and the matrix family $M(\sigma, h, \epsilon)$ -/

/-- Multiplying any matrix `M` on the left by $K_j$ leaves all rows $i \neq j$ intact. -/
theorem involutionK_mul_apply_of_ne {n : ℕ} {j i k : Fin n} (hij : i ≠ j)
    (M : Matrix (Fin n) (Fin n) ℤ) : (involutionK n j * M) i k = M i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [involutionK_apply, hij]
  · exact fun l _ hli ↦ by simp [involutionK_apply, hij, hli.symm]

/-- Entrywise formula for row `j` of $K_j M$. -/
theorem involutionK_mul_apply_self {n : ℕ} (j k : Fin n) (M : Matrix (Fin n) (Fin n) ℤ) :
    (involutionK n j * M) j k = ∑ l : Fin n, (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1) * M l k := by
  rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ ↦ by simp [involutionK_apply]

/-- The permutation-sign matrix $M(\sigma, h, 0)$ (independent of $h$). -/
def matMZero (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun (j k : Fin n) ↦ if k = σ j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ)) else 0

theorem matMZero_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    matMZero n σ =
      Matrix.of fun (j k : Fin n) ↦ if k = σ j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ)) else 0 := rfl
@[simp, grind =] theorem matMZero_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (j k : Fin n) :
    matMZero n σ j k = if k = σ j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ)) else 0 := rfl

/-- The matrix $M(\sigma, h, \epsilon)$ of Section 3 (`eqDefMsih`). -/
def matM (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun (j k : Fin n) ↦
    if ε = 1 ∧ j = h then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1)
    else if k = σ j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ)) else 0

theorem matM_def (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matM n σ h ε = Matrix.of fun (j k : Fin n) ↦
      if ε = 1 ∧ j = h then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1)
      else if k = σ j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ)) else 0 := rfl
@[simp, grind =] theorem matM_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2)
    (j k : Fin n) :
    matM n σ h ε j k =
      if ε = 1 ∧ j = h then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ) + 1)
      else if k = σ j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ)) else 0 := rfl

/-- For $\epsilon = 0$, $M(\sigma, h, 0)$ coincides with `matMZero n σ`. -/
theorem matM_zero_eq_matMZero (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    matM n σ h 0 = matMZero n σ := by ext j k; simp
/-- For $\epsilon = 0$, $M(\sigma, u, 0) = M(\sigma, v, 0)$ is independent of the row index. -/
theorem matM_zero_indep (n : ℕ) (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    matM n σ u 0 = matM n σ v 0 := by rw [matM_zero_eq_matMZero, matM_zero_eq_matMZero]
/-- Row `h` of $M(\sigma, h, 1)$ has entries $(-1)^{h + k + 1}$. -/
theorem matM_one_apply_self (n : ℕ) (σ : Equiv.Perm (Fin n)) (h k : Fin n) :
    matM n σ h 1 h k = (-1 : ℤ) ^ ((h : ℕ) + (k : ℕ) + 1) := by simp
/-- Rows $j \neq h$ of $M(\sigma, h, 1)$ have single nonzero entry at column $\sigma(j)$. -/
theorem matM_one_apply_of_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {h j : Fin n} (hj : j ≠ h)
    (k : Fin n) :
    matM n σ h 1 j k = if k = σ j then (-1 : ℤ) ^ ((j : ℕ) + (k : ℕ)) else 0 := by simp [hj]

private lemma stdCol_mul_altRow_eq_sum (n : ℕ) (h : Fin n) :
    stdCol n h * altRow n h =
      ∑ k : Fin n, (-1 : ℤ) ^ ((h : ℕ) + (k : ℕ) + 1) • (stdCol n h * (stdCol n k)ᵀ) := by
  ext i m; rw [stdCol_mul_altRow_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, stdCol_mul_stdCol_transpose, Matrix.single_apply]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · by_cases him : i = h <;> simp [him, Ne.symm]
  · exact fun k _ hkm ↦ by simp [hkm]

private lemma matMZero_eq_sum (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    matMZero n σ =
      ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + (σ j : ℕ)) • (stdCol n j * (stdCol n (σ j))ᵀ) := by
  ext i m; rw [matMZero_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, stdCol_mul_stdCol_transpose, Matrix.single_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · by_cases hm : m = σ i <;> simp [hm, Ne.symm]
  · exact fun j _ hji ↦ by simp [hji]

/-- Decomposition `eqDefMsih2`:
$M(\sigma, h, \epsilon) = M(\sigma, h, 0) + \epsilon ((-1)^{h + \sigma(h) + 1}
\mathbf{e}_h \mathbf{e}_{\sigma(h)}^T + \mathbf{e}_h \mathbf{r}_h)$. -/
theorem matM_eq_zero_add (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matM n σ h ε = matM n σ h 0 + (ε : ℤ) •
      ((-1 : ℤ) ^ ((h : ℕ) + (σ h : ℕ) + 1) • (stdCol n h * (stdCol n (σ h))ᵀ) +
        stdCol n h * altRow n h) := by
  fin_cases ε
  · simp
  · ext j k; simp only [Fin.isValue, Nat.cast_one, one_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, stdCol_mul_stdCol_transpose, Matrix.single_apply, stdCol_mul_altRow_apply]
    by_cases hj : j = h
    · subst hj; by_cases hk : k = σ j <;>
        simp [hk, Ne.symm, pow_succ (-1 : ℤ) ((j : ℕ) + (σ j : ℕ))]
    · simp [hj, Ne.symm hj]

/-- Sum formula `eqDefMsih` for $M(\sigma, h, \epsilon)$. -/
theorem matM_eq_sum (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matM n σ h ε =
      ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + (σ j : ℕ)) • (stdCol n j * (stdCol n (σ j))ᵀ) +
        (ε : ℤ) • ((-1 : ℤ) ^ ((h : ℕ) + (σ h : ℕ) + 1) • (stdCol n h * (stdCol n (σ h))ᵀ) +
          ∑ k : Fin n, (-1 : ℤ) ^ ((h : ℕ) + (k : ℕ) + 1) • (stdCol n h * (stdCol n k)ᵀ)) := by
  rw [matM_eq_zero_add, matM_zero_eq_matMZero, matMZero_eq_sum, stdCol_mul_altRow_eq_sum]

/-- Each generator $K_h$ equals $M(\mathrm{id}, h, 1)$. -/
theorem involutionK_eq_matM (n : ℕ) (h : Fin n) : involutionK n h = matM n 1 h 1 := by
  ext j k; by_cases hj : j = h
  · subst hj; simp [involutionK_apply]
  · by_cases hk : j = k
    · subst hk; simp [involutionK_apply, hj, ← two_mul, pow_mul]
    · simp [involutionK_apply, hj, hk, Ne.symm]

/-- $M(\mathrm{id}, h, 0) = I_n$ (`matMZero n 1 = 1`). -/
theorem matMZero_one (n : ℕ) : matMZero n 1 = 1 := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [← two_mul, pow_mul]
  · simp [hjk, Ne.symm]
/-- $M(\mathrm{id}, h, 0) = I_n$. -/
theorem matM_one_zero (n : ℕ) (h : Fin n) : matM n 1 h 0 = 1 := by
  rw [matM_zero_eq_matMZero, matMZero_one]

/-! ### Multiplication Law (`LemmaMsihMultiplication`) -/

/-- The permutation $\eta$ appearing in `eqMultiplication00D` (`eqeta`):
$\eta = (\tau \sigma) \cdot (u, \sigma^{-1}(v))$. -/
def etaPerm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) : Equiv.Perm (Fin n) :=
  (τ * σ) * Equiv.swap u (σ⁻¹ v)

theorem etaPerm_def {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    etaPerm σ τ u v = (τ * σ) * Equiv.swap u (σ⁻¹ v) := rfl
@[simp] theorem etaPerm_apply {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v j : Fin n) :
    etaPerm σ τ u v j = if j = u then (τ * σ) (σ⁻¹ v)
      else if j = σ⁻¹ v then (τ * σ) u else (τ * σ) j := by
  rw [etaPerm_def, Equiv.Perm.mul_apply]; split_ifs with h1 h2
  · subst h1; simp
  · subst h2; simp
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- First branch of `eqeta`: `etaPerm σ τ u v j = (τ * σ) j` for
$j \notin \{u, \sigma^{-1}(v)\}$. -/
theorem etaPerm_apply_of_ne_of_ne {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {u v j : Fin n}
    (hju : j ≠ u) (hjv : j ≠ σ⁻¹ v) : etaPerm σ τ u v j = (τ * σ) j := by
  rw [etaPerm_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hju),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hjv)]
/-- Second branch of `eqeta`: `etaPerm σ τ u v (σ⁻¹ v) = (τ * σ) u`. -/
theorem etaPerm_apply_inv {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    etaPerm σ τ u v (σ⁻¹ v) = (τ * σ) u := by
  rw [etaPerm_apply]; by_cases huv : σ⁻¹ v = u
  · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd huv hc), huv]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc huv),
      ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)]
/-- Third branch of `eqeta`: `etaPerm σ τ u v u = τ v`. -/
theorem etaPerm_apply_self {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    etaPerm σ τ u v u = τ v := by simp [etaPerm_apply, Equiv.Perm.mul_apply]

private lemma sum_matM_row_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {u j : Fin n} (hju : j ≠ u)
    {ε : Fin 2} {B : Matrix (Fin n) (Fin n) ℤ} {k : Fin n} :
    ∑ l : Fin n, matM n σ u ε j l * B l k =
      (-1 : ℤ) ^ ((j : ℕ) + (σ j : ℕ)) * B (σ j) k := by
  rw [Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _)]
  · simp [hju]
  · exact fun l _ hl ↦ by simp [hju, hl]

/-- Multiplication of two $\epsilon = 0$ matrices. -/
theorem matMZero_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    matMZero n σ * matMZero n τ = matMZero n (τ * σ) := by
  ext j k; rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _)]
  · by_cases hk : k = τ (σ j) <;> simp [hk, neg_one_pow_cancel]
  · exact fun l _ hl ↦ by simp [hl]

/-- Multiplication formula `eqMultiplication00A`. -/
theorem matM_zero_mul_zero (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v w : Fin n) :
    matM n σ u 0 * matM n τ v 0 = matM n (τ * σ) w 0 := by
  simp_rw [matM_zero_eq_matMZero, matMZero_mul]

/-- Multiplication formula `eqMultiplication00B`. -/
theorem matM_one_mul_zero (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    matM n σ u 1 * matM n τ v 0 = matM n (τ * σ) u 1 := by
  ext j k; rw [Matrix.mul_apply]
  by_cases hju : j = u
  · subst hju; rw [Finset.sum_eq_single_of_mem (τ⁻¹ k) (Finset.mem_univ _)]
    · simp [neg_one_pow_cancel_left1]
    · exact fun l _ hl ↦ by simp [show k ≠ τ l from fun h ↦ hl (h ▸ (τ.symm_apply_apply l).symm)]
  · rw [sum_matM_row_ne σ hju]
    by_cases hk : k = τ (σ j) <;> simp [hju, hk, neg_one_pow_cancel]

/-- Multiplication formula `eqMultiplication00C`. -/
theorem matM_zero_mul_one (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    matM n σ u 0 * matM n τ v 1 = matM n (τ * σ) (σ⁻¹ v) 1 := by
  ext j k; rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _)]
  · by_cases hjv : j = σ⁻¹ v
    · have hjv' : j = σ.symm v := hjv; simp [hjv', neg_one_pow_cancel_right1]
    · have hjv' : j ≠ σ.symm v := hjv
      have hsv : σ j ≠ v := fun h ↦ hjv (h ▸ (σ.symm_apply_apply j).symm)
      by_cases hk : k = τ (σ j) <;> simp [hjv', hsv, hk, neg_one_pow_cancel]
  · exact fun l _ hl ↦ by simp [hl]

private lemma sum_matM_one_self_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v k : Fin n) :
    ∑ l : Fin n, matM n σ u 1 u l * matM n τ v 1 l k =
      if k = τ v then (-1 : ℤ) ^ ((u : ℕ) + (k : ℕ)) else 0 := by
  simp only [matM_one_apply_self]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hv : (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ) + 1) * matM n τ v 1 v k =
      (-1 : ℤ) ^ ((u : ℕ) + (k : ℕ)) := by simp [neg_one_pow_cancel_both1]
  rw [hv]; by_cases hk : k = τ v
  · subst hk; suffices h : ∑ l ∈ Finset.univ.erase v,
        (-1 : ℤ) ^ ((u : ℕ) + (l : ℕ) + 1) * matM n τ v 1 l (τ v) = 0 by
      rw [h, add_zero, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)]
    exact Finset.sum_eq_zero fun l hl ↦ by
      have hlv := (Finset.mem_erase.mp hl).1
      simp [hlv, show τ v ≠ τ l from fun h ↦ hlv (τ.injective h.symm)]
  · have hkmem : τ⁻¹ k ∈ Finset.univ.erase v :=
      Finset.mem_erase.mpr ⟨fun h ↦ hk (h ▸ (τ.apply_symm_apply k).symm), Finset.mem_univ _⟩
    rw [Finset.sum_eq_single_of_mem (τ⁻¹ k) hkmem]
    · rw [matM_one_apply_of_ne τ (Finset.mem_erase.mp hkmem).1, show τ (τ⁻¹ k) = k by simp,
        ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), neg_one_pow_cancel_left1, pow_succ,
        eq_comm, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hk)]; ring
    · exact fun l hl hlk ↦ by
        have hlv := (Finset.mem_erase.mp hl).1
        simp [hlv, show k ≠ τ l from fun h ↦ hlk (h ▸ (τ.symm_apply_apply l).symm)]

/-- Case 1 of `eqMultiplication00D`: when $\sigma^{-1}(v) = u$,
$M(\sigma, u, 1) M(\tau, v, 1) = M(\tau\sigma, w, 0)$. -/
theorem matM_one_mul_one_of_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {u v : Fin n}
    (huv : σ⁻¹ v = u) (w : Fin n) :
    matM n σ u 1 * matM n τ v 1 = matM n (τ * σ) w 0 := by
  have hsu : σ u = v := huv ▸ σ.apply_symm_apply v
  ext j k; rw [Matrix.mul_apply]; by_cases hju : j = u
  · subst hju; rw [sum_matM_one_self_mul, matM_apply]; simp [hsu]
  · rw [sum_matM_row_ne σ hju]
    have hsv : σ j ≠ v := fun h ↦ hju (by rw [← huv, ← h]; exact (σ.symm_apply_apply j).symm)
    by_cases hk : k = τ (σ j) <;> simp [hsv, hk, neg_one_pow_cancel]

/-- Case 2 of `eqMultiplication00D`: when $\sigma^{-1}(v) \neq u$,
$M(\sigma, u, 1) M(\tau, v, 1) = M(\eta, \sigma^{-1}(v), 1)$. -/
theorem matM_one_mul_one_of_ne {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {u v : Fin n}
    (huv : σ⁻¹ v ≠ u) :
    matM n σ u 1 * matM n τ v 1 = matM n (etaPerm σ τ u v) (σ⁻¹ v) 1 := by
  ext j k; rw [Matrix.mul_apply]; by_cases hjv : j = σ⁻¹ v
  · rw [sum_matM_row_ne σ (fun h ↦ huv (hjv ▸ h))]
    have hjv' : j = σ.symm v := hjv; simp [hjv', neg_one_pow_cancel_right1]
  · by_cases hju : j = u
    · subst hju; have hjv' : j ≠ σ.symm v := hjv
      rw [sum_matM_one_self_mul, matM_apply, etaPerm_apply_self]; simp [hjv']
    · rw [sum_matM_row_ne σ hju]
      have hjv' : j ≠ σ.symm v := hjv
      have hsv : σ j ≠ v := fun h ↦ hjv (h ▸ (σ.symm_apply_apply j).symm)
      have heta : etaPerm σ τ u v j = τ (σ j) := etaPerm_apply_of_ne_of_ne σ τ hju hjv
      by_cases hk : k = τ (σ j) <;> simp [hjv', hsv, heta, hk, neg_one_pow_cancel]

/-- Unified statement of `eqMultiplication00D`. -/
theorem matM_one_mul_one {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v w : Fin n) :
    matM n σ u 1 * matM n τ v 1 =
      if σ⁻¹ v = u then matM n (τ * σ) w 0 else matM n (etaPerm σ τ u v) (σ⁻¹ v) 1 := by
  split_ifs with huv
  · exact matM_one_mul_one_of_eq huv w
  · exact matM_one_mul_one_of_ne huv

/-! ### Units, the group $\mathcal{M}(n)$, subgroup $\mathcal{M}_0(n)$, and cardinalities -/

/-- The matrix `matMZero n σ` as an element of `GL (Fin n) ℤ`. -/
def matMZeroUnit (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) ℤ :=
  ⟨matMZero n σ, matMZero n σ⁻¹,
    by rw [matMZero_mul, inv_mul_cancel, matMZero_one],
    by rw [matMZero_mul, mul_inv_cancel, matMZero_one]⟩

@[simp, grind =] theorem matMZeroUnit_val (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (matMZeroUnit n σ : Matrix (Fin n) (Fin n) ℤ) = matMZero n σ := rfl
@[simp] theorem matMZeroUnit_one (n : ℕ) : matMZeroUnit n 1 = 1 := Units.ext (matMZero_one n)
theorem matMZeroUnit_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    matMZeroUnit n σ * matMZeroUnit n τ = matMZeroUnit n (τ * σ) := Units.ext (matMZero_mul n σ τ)
theorem matMZeroUnit_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (matMZeroUnit n σ)⁻¹ = matMZeroUnit n σ⁻¹ := Units.ext rfl

/-- Explicit inverse matrix for `matM n σ h ε`. -/
def matMInv (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    Matrix (Fin n) (Fin n) ℤ :=
  if ε = 0 then matM n σ⁻¹ h 0 else matM n σ⁻¹ (σ h) 1

theorem matM_mul_matMInv (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matM n σ h ε * matMInv n σ h ε = 1 := by
  fin_cases ε
  · simp [matMInv, matM_zero_mul_zero n σ σ⁻¹ h h h, matM_one_zero]
  · change matM n σ h 1 * matMInv n σ h 1 = 1; simp only [matMInv, one_ne_zero, ↓reduceIte]
    rw [matM_one_mul_one_of_eq (σ.symm_apply_apply h) h, inv_mul_cancel, matM_one_zero]

theorem matMInv_mul_matM (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matMInv n σ h ε * matM n σ h ε = 1 := by
  fin_cases ε
  · simp [matMInv, matM_zero_mul_zero n σ⁻¹ σ h h h, matM_one_zero]
  · change matMInv n σ h 1 * matM n σ h 1 = 1; simp only [matMInv, one_ne_zero, ↓reduceIte]
    have hinv : (σ⁻¹)⁻¹ h = σ h := by change (σ.symm).symm h = σ h; simp
    rw [matM_one_mul_one_of_eq hinv h, mul_inv_cancel, matM_one_zero]

/-- The matrix `matM n σ h ε` as an element of `GL (Fin n) ℤ`. -/
def matMUnit (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    Matrix.GeneralLinearGroup (Fin n) ℤ :=
  ⟨matM n σ h ε, matMInv n σ h ε, matM_mul_matMInv n σ h ε, matMInv_mul_matM n σ h ε⟩

theorem matMUnit_def (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matMUnit n σ h ε =
      ⟨matM n σ h ε, matMInv n σ h ε, matM_mul_matMInv n σ h ε, matMInv_mul_matM n σ h ε⟩ := rfl
@[simp, grind =] theorem matMUnit_val (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    (matMUnit n σ h ε : Matrix (Fin n) (Fin n) ℤ) = matM n σ h ε := rfl
theorem matMUnit_zero_eq_matMZeroUnit (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    matMUnit n σ h 0 = matMZeroUnit n σ := Units.ext (matM_zero_eq_matMZero n σ h)
theorem involutionKUnit_eq_matMUnit (n : ℕ) (h : Fin n) :
    involutionKUnit n h = matMUnit n 1 h 1 := Units.ext (involutionK_eq_matM n h)
theorem matMUnit_zero_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    (matMUnit n σ h 0)⁻¹ = matMUnit n σ⁻¹ h 0 := Units.ext (by simp [matMUnit, matMInv])
theorem matMUnit_one_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    (matMUnit n σ h 1)⁻¹ = matMUnit n σ⁻¹ (σ h) 1 := Units.ext (by simp [matMUnit, matMInv])
theorem matMUnit_one_mul_zero (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    matMUnit n σ u 1 * matMUnit n τ v 0 = matMUnit n (τ * σ) u 1 :=
  Units.ext (matM_one_mul_zero n σ τ u v)
theorem matMUnit_zero_mul_one (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n) :
    matMUnit n σ u 0 * matMUnit n τ v 1 = matMUnit n (τ * σ) (σ⁻¹ v) 1 :=
  Units.ext (matM_zero_mul_one n σ τ u v)
theorem matMUnit_one_mul_one_of_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {u v : Fin n}
    (huv : σ⁻¹ v = u) (w : Fin n) :
    matMUnit n σ u 1 * matMUnit n τ v 1 = matMUnit n (τ * σ) w 0 :=
  Units.ext (matM_one_mul_one_of_eq huv w)
theorem matMUnit_one_mul_one_of_ne {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {u v : Fin n}
    (huv : σ⁻¹ v ≠ u) :
    matMUnit n σ u 1 * matMUnit n τ v 1 = matMUnit n (etaPerm σ τ u v) (σ⁻¹ v) 1 :=
  Units.ext (matM_one_mul_one_of_ne huv)

/-- The subgroup $\mathcal{M}_0(n) \le \mathrm{GL}(n, \mathbb{Z})$. -/
def groupM0 (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) where
  carrier := { A | ∃ σ : Equiv.Perm (Fin n), A = matMZeroUnit n σ }
  mul_mem' := by rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨τ * σ, matMZeroUnit_mul n σ τ⟩
  one_mem' := ⟨1, (matMZeroUnit_one n).symm⟩
  inv_mem' := by rintro _ ⟨σ, rfl⟩; exact ⟨σ⁻¹, matMZeroUnit_inv n σ⟩

/-- The subgroup $\mathcal{M}(n) \le \mathrm{GL}(n, \mathbb{Z})$. -/
def groupM (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) where
  carrier := { A | (∃ σ : Equiv.Perm (Fin n), A = matMZeroUnit n σ) ∨
      ∃ σ : Equiv.Perm (Fin n), ∃ h : Fin n, A = matMUnit n σ h 1 }
  mul_mem' := by
    rintro _ _ (⟨σ, rfl⟩ | ⟨σ, u, rfl⟩) (⟨τ, rfl⟩ | ⟨τ, v, rfl⟩)
    · exact Or.inl ⟨τ * σ, matMZeroUnit_mul n σ τ⟩
    · rw [← matMUnit_zero_eq_matMZeroUnit n σ v, matMUnit_zero_mul_one]
      exact Or.inr ⟨τ * σ, σ⁻¹ v, rfl⟩
    · rw [← matMUnit_zero_eq_matMZeroUnit n τ u, matMUnit_one_mul_zero]
      exact Or.inr ⟨τ * σ, u, rfl⟩
    · by_cases huv : σ⁻¹ v = u
      · rw [matMUnit_one_mul_one_of_eq huv u, matMUnit_zero_eq_matMZeroUnit]
        exact Or.inl ⟨τ * σ, rfl⟩
      · rw [matMUnit_one_mul_one_of_ne huv]; exact Or.inr ⟨etaPerm σ τ u v, σ⁻¹ v, rfl⟩
  one_mem' := Or.inl ⟨1, (matMZeroUnit_one n).symm⟩
  inv_mem' := by
    rintro _ (⟨σ, rfl⟩ | ⟨σ, h, rfl⟩)
    · exact Or.inl ⟨σ⁻¹, matMZeroUnit_inv n σ⟩
    · rw [matMUnit_one_inv]; exact Or.inr ⟨σ⁻¹, σ h, rfl⟩

/-- The subgroup $\mathscr{G}_n(K) = \langle K_1, \dots, K_n \rangle \le
\mathrm{GL}(n, \mathbb{Z})$. -/
def genGroupK (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) :=
  Subgroup.closure (Set.range (involutionKUnit n))

theorem matMUnit_mem_groupM (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) :
    matMUnit n σ h ε ∈ groupM n := by
  fin_cases ε <;>
    [exact Or.inl ⟨σ, matMUnit_zero_eq_matMZeroUnit n σ h⟩; exact Or.inr ⟨σ, h, rfl⟩]

theorem mem_groupM0_iff {n : ℕ} [NeZero n] {A : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    A ∈ groupM0 n ↔ ∃ σ h, A = matMUnit n σ h 0 :=
  ⟨fun ⟨σ, h⟩ ↦ ⟨σ, 0, h.trans (matMUnit_zero_eq_matMZeroUnit n σ 0).symm⟩,
   fun ⟨σ, h, hA⟩ ↦ ⟨σ, hA.trans (matMUnit_zero_eq_matMZeroUnit n σ h)⟩⟩

theorem mem_groupM_iff {n : ℕ} [NeZero n] {A : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    A ∈ groupM n ↔ ∃ σ h ε, A = matMUnit n σ h ε := by
  refine ⟨?_, fun ⟨σ, h, ε, hA⟩ ↦ hA ▸ matMUnit_mem_groupM n σ h ε⟩
  rintro (⟨σ, rfl⟩ | ⟨σ, h, rfl⟩)
  · exact ⟨σ, 0, 0, (matMUnit_zero_eq_matMZeroUnit n σ 0).symm⟩
  · exact ⟨σ, h, 1, rfl⟩

theorem involutionKUnit_mem_groupM (n : ℕ) (j : Fin n) : involutionKUnit n j ∈ groupM n := by
  rw [involutionKUnit_eq_matMUnit]; exact matMUnit_mem_groupM n 1 j 1
theorem groupM0_le_groupM (n : ℕ) : groupM0 n ≤ groupM n := fun _ ⟨σ, hσ⟩ ↦ Or.inl ⟨σ, hσ⟩
theorem genGroupK_le_groupM (n : ℕ) : genGroupK n ≤ groupM n := by
  rw [genGroupK, Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; exact involutionKUnit_mem_groupM n j

/-- Injectivity of `matMZero n`. -/
theorem matMZero_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : matMZero n σ = matMZero n τ) :
    σ = τ := by
  refine Equiv.ext fun j ↦ ?_
  have hjk : (-1 : ℤ) ^ ((j : ℕ) + (σ j : ℕ)) = matMZero n τ j (σ j) := by
    simpa using congrFun (congrFun h j) (σ j)
  rw [matMZero_apply] at hjk; by_contra hne
  rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne)] at hjk
  exact pow_ne_zero ((j : ℕ) + (σ j : ℕ)) (by decide) hjk

/-- Distinctness of `matM n σ u 0` in the permutation parameter $\sigma$. -/
theorem matM_zero_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {u v : Fin n}
    (h : matM n σ u 0 = matM n τ v 0) : σ = τ := by
  rw [matM_zero_eq_matMZero, matM_zero_eq_matMZero] at h; exact matMZero_inj h

/-- No matrix with $\epsilon = 0$ equals a matrix with $\epsilon = 1$. -/
theorem matM_zero_ne_one {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {u v : Fin n} :
    matM n σ u 0 ≠ matM n τ v 1 := by
  intro h; have hentry := congrFun (congrFun h v) (σ v)
  simp only [matM_apply, Fin.isValue, zero_ne_one, false_and, ↓reduceIte, true_and] at hentry
  exact neg_one_pow_ne_neg ((v : ℕ) + (σ v : ℕ)) hentry

/-- Distinctness of `matM n σ u 1` in both $(\sigma, u)$. -/
theorem matM_one_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {u v : Fin n}
    (h : matM n σ u 1 = matM n τ v 1) : σ = τ ∧ u = v := by
  by_cases hn1 : n ≤ 1
  · have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by have := a.2; have := b.2; omega)⟩
    exact ⟨Subsingleton.elim σ τ, Subsingleton.elim u v⟩
  · have huv : u = v := by
      by_contra hne
      have ⟨k, hk⟩ : ∃ k : Fin n, k ≠ τ u := if h0 : τ u = ⟨0, by omega⟩ then
          ⟨⟨1, by omega⟩, fun hc ↦ by simp [h0, Fin.ext_iff] at hc⟩
        else ⟨⟨0, by omega⟩, Ne.symm h0⟩
      have hrow := congrFun (congrFun h u) k
      simp only [matM_apply, Fin.isValue, true_and, ↓reduceIte, hne, hk] at hrow
      exact pow_ne_zero ((u : ℕ) + (k : ℕ) + 1) (by decide) hrow
    subst huv; refine ⟨?_, rfl⟩
    have hne : ∀ j : Fin n, j ≠ u → σ j = τ j := by
      intro j hj; have hje := congrFun (congrFun h j) (σ j)
      simp only [matM_apply, Fin.isValue, true_and, hj, ↓reduceIte] at hje
      by_contra hst; split_ifs at hje with hc
      · exact hst hc
      · exact pow_ne_zero ((j : ℕ) + (σ j : ℕ)) (by decide) hje
    refine Equiv.ext fun j ↦ ?_; by_cases hj : j = u
    · subst hj; obtain ⟨i, hi⟩ := σ.surjective (τ j); by_cases hij : i = j
      · exact hij ▸ hi
      · exact absurd (τ.injective (hi.symm.trans (hne i hij))).symm hij
    · exact hne j hj

/-- Group homomorphism $S_n \to \mathcal{M}_0(n)$ sending
$\sigma \mapsto M(\sigma^{-1}, 0, 0)$. -/
def permHomGroupM0 (n : ℕ) : Equiv.Perm (Fin n) →* groupM0 n where
  toFun σ := ⟨matMZeroUnit n σ⁻¹, ⟨σ⁻¹, rfl⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' σ τ := Subtype.ext (by
    change matMZeroUnit n (σ * τ)⁻¹ = matMZeroUnit n σ⁻¹ * matMZeroUnit n τ⁻¹
    rw [_root_.mul_inv_rev, matMZeroUnit_mul])

theorem permHomGroupM0_bijective (n : ℕ) : Function.Bijective (permHomGroupM0 n) := by
  refine ⟨fun σ τ h ↦ ?_, fun ⟨A, σ, hσ⟩ ↦ ⟨σ⁻¹, Subtype.ext (by simp [permHomGroupM0, hσ])⟩⟩
  have hval := congrArg (fun x : groupM0 n ↦
    ((x : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) h
  dsimp [permHomGroupM0] at hval; simpa using matMZero_inj hval

/-- Isomorphism $S_n \xrightarrow{\sim} \mathcal{M}_0(n)$ mapping
$\sigma \mapsto M(\sigma^{-1}, 0, 0)$. -/
noncomputable def perm_mulEquiv_groupM0 (n : ℕ) : Equiv.Perm (Fin n) ≃* groupM0 n :=
  MulEquiv.ofBijective (permHomGroupM0 n) (permHomGroupM0_bijective n)

@[simp] theorem perm_mulEquiv_groupM0_apply_val (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) :
    ((perm_mulEquiv_groupM0 n σ : groupM0 n) : Matrix.GeneralLinearGroup (Fin n) ℤ) =
      matMUnit n σ⁻¹ 0 0 :=
  (matMUnit_zero_eq_matMZeroUnit n σ⁻¹ 0).symm

/-- Bijection $S_n \sqcup (S_n \times \{0, \dots, n-1\}) \to \mathcal{M}(n)$. -/
def groupMEquivFun (n : ℕ) : Equiv.Perm (Fin n) ⊕ (Equiv.Perm (Fin n) × Fin n) → groupM n
  | Sum.inl σ => ⟨matMZeroUnit n σ, Or.inl ⟨σ, rfl⟩⟩
  | Sum.inr p => ⟨matMUnit n p.1 p.2 1, Or.inr ⟨p.1, p.2, rfl⟩⟩

theorem groupMEquivFun_bijective (n : ℕ) : Function.Bijective (groupMEquivFun n) := by
  refine ⟨?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · rintro (σ | ⟨σ, u⟩) (τ | ⟨τ, v⟩) h <;>
      have hval := congrArg (fun x : groupM n ↦
        ((x : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) h
    · exact congrArg Sum.inl (matMZero_inj hval)
    · dsimp [groupMEquivFun] at hval; rw [← matM_zero_eq_matMZero n σ v] at hval
      exact False.elim (matM_zero_ne_one hval)
    · dsimp [groupMEquivFun] at hval; rw [← matM_zero_eq_matMZero n τ u] at hval
      exact False.elim (matM_zero_ne_one hval.symm)
    · obtain ⟨rfl, rfl⟩ := matM_one_inj hval; rfl
  · rcases hA with ⟨σ, rfl⟩ | ⟨σ, h, rfl⟩ <;>
      [exact ⟨Sum.inl σ, rfl⟩; exact ⟨Sum.inr (σ, h), rfl⟩]

noncomputable instance instFiniteGroupM0 (n : ℕ) : Finite (groupM0 n) :=
  Finite.of_surjective (permHomGroupM0 n) (permHomGroupM0_bijective n).surjective
noncomputable instance instFiniteGroupM (n : ℕ) : Finite (groupM n) :=
  Finite.of_surjective (groupMEquivFun n) (groupMEquivFun_bijective n).surjective
noncomputable instance instFiniteGenGroupK (n : ℕ) : Finite (genGroupK n) :=
  Finite.of_injective (Subgroup.inclusion (genGroupK_le_groupM n))
    (Subgroup.inclusion_injective _)

/-- Cardinality $\#\mathcal{M}_0(n) = n!$. -/
theorem natCard_groupM0 (n : ℕ) : Nat.card (groupM0 n) = n ! := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (permHomGroupM0_bijective n)),
    Nat.card_perm, Nat.card_fin]
/-- Cardinality $\#\mathcal{M}(n) = (n + 1)!$. -/
theorem natCard_groupM (n : ℕ) : Nat.card (groupM n) = (n + 1)! := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (groupMEquivFun_bijective n)), Nat.card_sum,
    Nat.card_prod, Nat.card_perm, Nat.card_fin, Nat.factorial_succ]; ring
/-- Cardinality bound $\#\mathscr{G}_n(K) \le (n + 1)!$. -/
theorem natCard_genGroupK_le (n : ℕ) : Nat.card (genGroupK n) ≤ (n + 1)! := by
  rw [← natCard_groupM n]
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (genGroupK_le_groupM n))

private lemma neg_one_pow_mem_triple (m : ℕ) :
    (-1 : ℤ) ^ m = -1 ∨ (-1 : ℤ) ^ m = 0 ∨ (-1 : ℤ) ^ m = 1 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inr (Or.inr (by rw [← two_mul, pow_mul]; simp))
  · exact Or.inl (by rw [pow_add, pow_mul]; simp)

/-- Every entry of `matM n σ h ε` lies in $\{-1, 0, 1\}$. -/
theorem matM_entry_mem (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) (ε : Fin 2) (j k : Fin n) :
    matM n σ h ε j k = -1 ∨ matM n σ h ε j k = 0 ∨ matM n σ h ε j k = 1 := by
  rw [matM_apply]; split_ifs <;> [exact neg_one_pow_mem_triple _;
    exact neg_one_pow_mem_triple _; exact Or.inr (Or.inl rfl)]

/-- Every entry of a matrix in $\mathscr{G}_n(K)$ lies in $\{-1, 0, 1\}$. -/
theorem genGroupK_entry_mem {n : ℕ} {g : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hg : g ∈ genGroupK n) (j k : Fin n) :
    (g : Matrix (Fin n) (Fin n) ℤ) j k = -1 ∨
      (g : Matrix (Fin n) (Fin n) ℤ) j k = 0 ∨ (g : Matrix (Fin n) (Fin n) ℤ) j k = 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.2)⟩
  obtain ⟨σ, h, ε, rfl⟩ := mem_groupM_iff.mp (genGroupK_le_groupM n hg)
  exact matM_entry_mem n σ h ε j k

/-- Coarse entry-counting bound $\#\mathscr{G}_n(K) \le 3^{n^2}$. -/
theorem natCard_genGroupK_le_pow (n : ℕ) : Nat.card (genGroupK n) ≤ 3 ^ (n * n) := by
  refine (natCard_genGroupK_le n).trans ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ m, m + 2 ≤ 3 ^ (2 * m + 1) := fun m ↦ by
      induction m with
      | zero => decide
      | succ m ihm =>
        calc m + 3 ≤ 3 ^ (2 * m + 1) * 9 := by omega
          _ = 3 ^ (2 * (m + 1) + 1) := by ring
    calc (n + 2)! = (n + 2) * (n + 1)! := Nat.factorial_succ (n + 1)
      _ ≤ 3 ^ (2 * n + 1) * 3 ^ (n * n) := Nat.mul_le_mul (hstep n) ih
      _ = 3 ^ ((n + 1) * (n + 1)) := by
        rw [← pow_add, show 2 * n + 1 + n * n = (n + 1) * (n + 1) by ring]

/-! ### Structural properties, nested tower, and $D_{2 \cdot 12}$ comparison -/

/-- Distinct generators $K_j, K_\ell$ do not commute on matrices. -/
theorem involutionK_not_commute {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    involutionK n j * involutionK n l ≠ involutionK n l * involutionK n j := by
  intro h; have he := congrFun (congrFun h j) l
  rw [involutionK_mul_of_ne hjl, involutionK_mul_of_ne hjl.symm] at he
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    stdCol_mul_stdCol_transpose, Matrix.single_apply, stdCol_mul_altRow_apply, hjl, hjl.symm,
    ↓reduceIte, and_self, and_false, false_and, mul_one, mul_zero, sub_zero, zero_add,
    add_zero] at he
  exact neg_one_pow_ne_neg ((j : ℕ) + (l : ℕ)) he

/-- Distinct generators $K_j, K_\ell$ do not commute in `GL (Fin n) ℤ`. -/
theorem involutionKUnit_not_commute {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    involutionKUnit n j * involutionKUnit n l ≠ involutionKUnit n l * involutionKUnit n j :=
  fun h ↦ involutionK_not_commute hjl (congrArg Units.val h)

/-- For $n \ge 2$, the group $\mathcal{M}(n)$ is non-abelian. -/
theorem groupM_not_abelian {n : ℕ} (hn : 2 ≤ n) : ∃ a b : groupM n, a * b ≠ b * a := by
  let j0 : Fin n := ⟨0, by omega⟩; let j1 : Fin n := ⟨1, by omega⟩
  exact ⟨⟨involutionKUnit n j0, involutionKUnit_mem_groupM n j0⟩,
    ⟨involutionKUnit n j1, involutionKUnit_mem_groupM n j1⟩,
    fun h ↦ involutionKUnit_not_commute (by simp [j0, j1, Fin.ext_iff]) (congrArg Subtype.val h)⟩

/-- For $n \ge 2$, $\mathcal{M}_0(n)$ is not a normal subgroup of $\mathcal{M}(n)$. -/
theorem groupM0_subgroupOf_not_normal {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((groupM0 n).subgroupOf (groupM n)).Normal := by
  intro hnorm; let j0 : Fin n := ⟨0, by omega⟩; let j1 : Fin n := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap j0 j1
  let g : groupM n := ⟨matMUnit n 1 j0 1, matMUnit_mem_groupM n 1 j0 1⟩
  let x : groupM n := ⟨matMUnit n σ j0 0, matMUnit_mem_groupM n σ j0 0⟩
  have hconj := hnorm.conj_mem x ⟨σ, matMUnit_zero_eq_matMZeroUnit n σ j0⟩ g
  have hinv : g.1⁻¹ = matMUnit n 1 j0 1 := by
    change (matMUnit n 1 j0 1)⁻¹ = _; rw [matMUnit_one_inv]; simp
  have hprod : g.1 * x.1 * g.1⁻¹ = matMUnit n (etaPerm σ 1 j0 j0) (σ⁻¹ j0) 1 := by
    change (matMUnit n 1 j0 1 * matMUnit n σ j0 0) * g.1⁻¹ = _
    rw [hinv, matMUnit_one_mul_zero, mul_one]
    exact matMUnit_one_mul_one_of_ne (by simp [σ, j0, j1, Fin.ext_iff])
  obtain ⟨τ, hτ⟩ := hconj; have hmat := congrArg Units.val (hprod.symm.trans hτ)
  rw [matMUnit_val, matMZeroUnit_val, ← matM_zero_eq_matMZero n τ j0] at hmat
  exact matM_zero_ne_one hmat.symm

/-- For $n \ge 2$, $\mathcal{M}_0(n)$ is not normal in $\mathrm{GL}(n, \mathbb{Z})$. -/
theorem groupM0_not_normal {n : ℕ} (hn : 2 ≤ n) : ¬ (groupM0 n).Normal := fun hnorm ↦
  groupM0_subgroupOf_not_normal hn ⟨fun m hm g ↦ hnorm.conj_mem m hm g.1⟩

/-- Extension of $\sigma \in S_n$ to $S_{n+1}$ fixing `Fin.last n`. -/
def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j ↦ (σ j).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun j ↦ (σ⁻¹ j).castSucc)
  left_inv := Fin.lastCases (by simp) (fun j ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun j ↦ by simp)

@[simp] theorem liftPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPerm σ j.castSucc = (σ j).castSucc := by simp [liftPerm]
@[simp] theorem liftPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPerm σ (Fin.last n) = Fin.last n := by simp [liftPerm]
@[simp] theorem liftPerm_one (n : ℕ) : liftPerm (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.ext (Fin.lastCases (by simp) (fun j ↦ by simp))
theorem liftPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    liftPerm (τ * σ) = liftPerm τ * liftPerm σ :=
  Equiv.ext (Fin.lastCases (by simp) (fun j ↦ by simp))
theorem liftPerm_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (liftPerm σ)⁻¹ = liftPerm σ⁻¹ :=
  (eq_inv_of_mul_eq_one_left (by rw [← liftPerm_mul, inv_mul_cancel, liftPerm_one])).symm

theorem liftPerm_swap {n : ℕ} (u v : Fin n) :
    liftPerm (Equiv.swap u v) = Equiv.swap u.castSucc v.castSucc := by
  refine Equiv.ext (Fin.lastCases ?_ (fun j ↦ ?_))
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last u).symm
      (Fin.castSucc_ne_last v).symm]
  · by_cases hju : j = u; · subst hju; simp
    · by_cases hjv : j = v; · subst hjv; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hju hjv, Equiv.swap_apply_of_ne_of_ne
          ((Fin.castSucc_injective n).ne hju) ((Fin.castSucc_injective n).ne hjv)]

/-- Matrix lifting $\mathrm{Mat}_n(\mathbb{Z}) \to \mathrm{Mat}_{n+1}(\mathbb{Z})$ for
$\mathcal{M}(n)$. -/
def liftMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i k ↦
    Fin.lastCases (if k = Fin.last n then 1 else 0)
      (fun j ↦ Fin.lastCases
        (if ∑ l : Fin n, M j l * (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1) = (n : ℤ) then
          (-1 : ℤ) ^ ((j : ℕ) + n + 1) else 0)
        (fun l ↦ M j l) k) i

@[simp] theorem liftMatrix_castSucc_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j l : Fin n) : liftMatrix M j.castSucc l.castSucc = M j l := by simp [liftMatrix]
@[simp] theorem liftMatrix_last_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    liftMatrix M (Fin.last n) (Fin.last n) = 1 := by simp [liftMatrix]

private lemma sum_alt_matMZero {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ l : Fin n, matMZero n σ j l * (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1) = -1 := by
  rw [Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _)] <;> simp [neg_one_pow_mul_succ]

theorem liftMatrix_matMZero (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    liftMatrix (matMZero n σ) = matMZero (n + 1) (liftPerm σ) := by
  ext i k; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> refine Fin.lastCases ?_ (fun l ↦ ?_) k
  · simp
  · simp [liftMatrix, Fin.castSucc_ne_last, Ne.symm]
  · simp only [liftMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      sum_alt_matMZero]
    simp [show (-1 : ℤ) ≠ (n : ℤ) by omega, Fin.castSucc_ne_last, Ne.symm]
  · simp [Fin.castSucc_inj]

private lemma sum_alt_matM_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (h j : Fin n) :
    ∑ l : Fin n, matM n σ h 1 j l * (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1) =
      if j = h then (n : ℤ) else -1 := by
  by_cases hj : j = h
  · subst hj; simp [neg_one_pow_sq]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hj),
      Finset.sum_eq_single_of_mem (σ j) (Finset.mem_univ _)]
    · simp [hj, neg_one_pow_mul_succ]
    · exact fun l _ hl ↦ by simp [hj, hl]

theorem liftMatrix_matM_one (n : ℕ) (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    liftMatrix (matM n σ h 1) = matM (n + 1) (liftPerm σ) h.castSucc 1 := by
  ext i k; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> refine Fin.lastCases ?_ (fun l ↦ ?_) k
  · simp [liftMatrix, Fin.castSucc_ne_last, Ne.symm]
  · simp [liftMatrix, Fin.castSucc_ne_last, Ne.symm]
  · simp only [liftMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [show (∑ l : Fin n, matM n σ h 1 j l * (-1 : ℤ) ^ ((j : ℕ) + (l : ℕ) + 1)) =
      if j = h then (n : ℤ) else -1 from sum_alt_matM_one σ h j, matM_apply]
    by_cases hj : j = h <;>
      simp [hj, show (-1 : ℤ) ≠ (n : ℤ) by omega, Fin.castSucc_ne_last, Ne.symm]
  · simp [Fin.castSucc_inj]

theorem liftMatrix_mul_of_mem {n : ℕ} {A B : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hA : A ∈ groupM n) (hB : B ∈ groupM n) :
    liftMatrix (A : Matrix (Fin n) (Fin n) ℤ) * liftMatrix (B : Matrix (Fin n) (Fin n) ℤ) =
      liftMatrix ((A * B : Matrix.GeneralLinearGroup (Fin n) ℤ) :
        Matrix (Fin n) (Fin n) ℤ) := by
  rcases hA with ⟨σ, rfl⟩ | ⟨σ, u, rfl⟩ <;> rcases hB with ⟨τ, rfl⟩ | ⟨τ, v, rfl⟩
  · simp [liftMatrix_matMZero, matMZero_mul, liftPerm_mul]
  · rw [matMZeroUnit_val, matMUnit_val, Units.val_mul, matMZeroUnit_val, matMUnit_val,
      liftMatrix_matMZero, liftMatrix_matM_one, ← matM_zero_eq_matMZero n σ v,
      ← matM_zero_eq_matMZero (n + 1) (liftPerm σ) v.castSucc, matM_zero_mul_one,
      matM_zero_mul_one, liftMatrix_matM_one, liftPerm_mul, liftPerm_inv, liftPerm_castSucc]
  · rw [matMUnit_val, matMZeroUnit_val, Units.val_mul, matMUnit_val, matMZeroUnit_val,
      liftMatrix_matM_one, liftMatrix_matMZero, ← matM_zero_eq_matMZero n τ u,
      ← matM_zero_eq_matMZero (n + 1) (liftPerm τ) u.castSucc, matM_one_mul_zero,
      matM_one_mul_zero, liftMatrix_matM_one, liftPerm_mul]
  · simp only [matMUnit_val, Units.val_mul, liftMatrix_matM_one]
    by_cases huv : σ⁻¹ v = u
    · have huv' : (liftPerm σ)⁻¹ v.castSucc = u.castSucc := by
        rw [liftPerm_inv, liftPerm_castSucc, huv]
      rw [matM_one_mul_one_of_eq huv u, matM_one_mul_one_of_eq huv' u.castSucc,
        matM_zero_eq_matMZero, matM_zero_eq_matMZero, liftMatrix_matMZero, liftPerm_mul]
    · have huv' : (liftPerm σ)⁻¹ v.castSucc ≠ u.castSucc := by
        rw [liftPerm_inv, liftPerm_castSucc]; exact (Fin.castSucc_injective n).ne huv
      rw [matM_one_mul_one_of_ne huv, matM_one_mul_one_of_ne huv', liftMatrix_matM_one]
      simp [etaPerm, liftPerm_mul, liftPerm_inv, liftPerm_swap]

/-- Injective tower embedding $\mathcal{M}(n) \hookrightarrow \mathcal{M}(n + 1)$ sending
$K_j \mapsto K_j$ (`j.castSucc`). -/
def groupMEmbed (n : ℕ) : groupM n →* groupM (n + 1) where
  toFun a := ⟨⟨liftMatrix (a.1 : Matrix (Fin n) (Fin n) ℤ),
    liftMatrix ((a.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ),
    by rw [liftMatrix_mul_of_mem a.2 (inv_mem a.2), mul_inv_cancel, Units.val_one,
        ← matMZero_one n, liftMatrix_matMZero, liftPerm_one, matMZero_one],
    by rw [liftMatrix_mul_of_mem (inv_mem a.2) a.2, inv_mul_cancel, Units.val_one,
        ← matMZero_one n, liftMatrix_matMZero, liftPerm_one, matMZero_one]⟩,
    (by rcases a.2 with ⟨σ, hσ⟩ | ⟨σ, h, hσ⟩
        · exact Or.inl ⟨liftPerm σ, Units.ext (by simp [hσ, liftMatrix_matMZero])⟩
        · exact Or.inr ⟨liftPerm σ, h.castSucc, Units.ext (by simp [hσ, liftMatrix_matM_one])⟩)⟩
  map_one' := Subtype.ext (Units.ext (by
    change liftMatrix (1 : Matrix (Fin n) (Fin n) ℤ) = 1
    rw [← matMZero_one n, liftMatrix_matMZero, liftPerm_one, matMZero_one]))
  map_mul' a b := Subtype.ext (Units.ext (liftMatrix_mul_of_mem a.2 b.2).symm)

/-- `groupMEmbed n` is injective for every $n \in \mathbb{N}$. -/
theorem groupMEmbed_injective (n : ℕ) : Function.Injective (groupMEmbed n) := fun a b hab ↦ by
  ext j k; simpa [groupMEmbed] using congrArg (fun x : groupM (n + 1) ↦
    ((x : Matrix.GeneralLinearGroup (Fin (n + 1)) ℤ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) j.castSucc k.castSucc) hab
/-- `groupMEmbed n` maps $K_j \in \mathcal{M}(n)$ to $K_j \in \mathcal{M}(n+1)$. -/
theorem groupMEmbed_involutionKUnit (n : ℕ) (j : Fin n) :
    groupMEmbed n ⟨involutionKUnit n j, involutionKUnit_mem_groupM n j⟩ =
      ⟨involutionKUnit (n + 1) j.castSucc, involutionKUnit_mem_groupM (n + 1) j.castSucc⟩ :=
  Subtype.ext (Units.ext (by
    change liftMatrix (involutionK n j) = involutionK (n + 1) j.castSucc
    rw [involutionK_eq_matM, liftMatrix_matM_one, liftPerm_one, involutionK_eq_matM]))
/-- The tower inclusion $\mathcal{M}(n) < \mathcal{M}(n+1)$ is strict. -/
theorem groupMEmbed_range_lt_top (n : ℕ) : (groupMEmbed n).range < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  obtain ⟨a, ha⟩ := htop.symm ▸ Subgroup.mem_top (⟨involutionKUnit (n + 1) (Fin.last n),
    involutionKUnit_mem_groupM (n + 1) (Fin.last n)⟩ : groupM (n + 1))
  have hdiag := congrArg (fun x : groupM (n + 1) ↦ ((x : Matrix.GeneralLinearGroup
    (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (Fin.last n) (Fin.last n)) ha
  change liftMatrix (a.1 : Matrix (Fin n) (Fin n) ℤ) (Fin.last n) (Fin.last n) =
      involutionK (n + 1) (Fin.last n) (Fin.last n) (Fin.last n) at hdiag
  rw [liftMatrix_last_last, involutionK_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
    show (Fin.last n : ℕ) + (Fin.last n : ℕ) + 1 = 2 * n + 1 by simp; omega,
    pow_add, pow_mul] at hdiag
  norm_num at hdiag

/-- $\#\mathcal{M}(3) = 24$. -/
theorem natCard_groupM_three : Nat.card (groupM 3) = 24 := by rw [natCard_groupM 3]; rfl

private lemma fin3_eq_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
  have := Fin.val_ne_of_ne hxa; have := Fin.val_ne_of_ne hxb
  have := a.2; have := b.2; have := c.2; have := x.2; exact Fin.ext (by omega)
private lemma fin3_perm_fix_sq {σ : Equiv.Perm (Fin 3)} {u : Fin 3} (hu : σ u = u) :
    σ * σ = 1 := by
  refine Equiv.ext fun i ↦ ?_
  by_cases hi : i = u; · subst hi; simp [hu]
  · by_cases hsi : σ i = i; · simp [hsi]
    · exact fin3_eq_of_ne (fun h ↦ hi (σ.injective (h.symm.trans hu.symm))) (Ne.symm hi) hsi
        (fun h ↦ hi (σ.injective ((σ.injective (h.trans hu.symm)).trans hu.symm)))
        (fun h ↦ hsi (σ.injective h))
private lemma fin3_perm_two_sq {σ : Equiv.Perm (Fin 3)} {u : Fin 3} (h1 : σ u ≠ u)
    (h2 : σ (σ u) = u) : σ * σ = 1 := by
  refine Equiv.ext fun i ↦ ?_
  by_cases hiu : i = u; · subst hiu; simp [h2]
  · by_cases his : i = σ u; · subst his; simp [h2]
    · simp [fin3_eq_of_ne (Ne.symm h1) (Ne.symm hiu) (Ne.symm his)
        (fun h ↦ his (σ.injective (h.trans h2.symm))) (fun h ↦ hiu (σ.injective h))]
private lemma fin3_perm_three_cycle {σ : Equiv.Perm (Fin 3)} {u : Fin 3} (h1 : σ u ≠ u)
    (h2 : σ (σ u) ≠ u) : σ (σ (σ u)) = u :=
  fin3_eq_of_ne (fun h ↦ h1 (σ.injective h.symm)) h1 h2
    (fun h ↦ h2 (σ.injective h)) (fun h ↦ h1 (σ.injective (σ.injective h)))
private lemma fin3_perm_pow_eq_one (σ : Equiv.Perm (Fin 3)) : σ ^ 2 = 1 ∨ σ ^ 3 = 1 := by
  by_cases h0 : σ 0 = 0
  · exact Or.inl (by rw [pow_two]; exact fin3_perm_fix_sq h0)
  · by_cases h00 : σ (σ 0) = 0
    · exact Or.inl (by rw [pow_two]; exact fin3_perm_two_sq h0 h00)
    · right; have h03 := fin3_perm_three_cycle h0 h00; refine Equiv.ext fun i ↦ ?_
      by_cases hi0 : i = 0; · subst hi0; simp [pow_succ, h03]
      · by_cases his : i = σ 0; · subst his; simp [pow_succ, h03]
        · rw [fin3_eq_of_ne (Ne.symm h0) (Ne.symm h00) (fun h ↦ h0 (σ.injective h.symm)) hi0 his]
          simp [pow_succ, h03]
private lemma fin3_matM_one_pow {σ : Equiv.Perm (Fin 3)} {u : Fin 3} :
    (matMUnit 3 σ u 1) ^ 2 = 1 ∨ (matMUnit 3 σ u 1) ^ 3 = 1 ∨ (matMUnit 3 σ u 1) ^ 4 = 1 := by
  by_cases h1 : σ u = u
  · left; rw [pow_two, matMUnit_one_mul_one_of_eq (σ.symm_apply_eq.mpr h1.symm) u,
      fin3_perm_fix_sq h1, matMUnit_zero_eq_matMZeroUnit, matMZeroUnit_one]
  · by_cases h2 : σ (σ u) = u
    · right; left; have hinv : σ⁻¹ u = σ u := σ.symm_apply_eq.mpr h2.symm
      have hsq_perm : σ * σ = 1 := fin3_perm_two_sq h1 h2
      have heta : etaPerm σ σ u u = σ := by
        rw [etaPerm_def, hsq_perm, one_mul, hinv]; refine Equiv.ext fun i ↦ ?_
        by_cases hiu : i = u; · subst hiu; simp
        · by_cases his : i = σ u; · subst his; simp [h2]
          · rw [Equiv.swap_apply_of_ne_of_ne hiu his]
            exact (fin3_eq_of_ne (Ne.symm h1) (Ne.symm hiu) (Ne.symm his)
              (fun h ↦ his (σ.injective (h.trans h2.symm))) (fun h ↦ hiu (σ.injective h))).symm
      rw [pow_succ, pow_two, matMUnit_one_mul_one_of_ne (by rw [hinv]; exact h1), heta, hinv,
        matMUnit_one_mul_one_of_eq hinv u, hsq_perm, matMUnit_zero_eq_matMZeroUnit,
        matMZeroUnit_one]
    · right; right; have h3 := fin3_perm_three_cycle h1 h2
      have hinv : σ⁻¹ u = σ (σ u) := σ.symm_apply_eq.mpr h3.symm
      have hfix : etaPerm σ σ u u (σ⁻¹ u) = σ⁻¹ u := by
        rw [etaPerm_apply_inv, Equiv.Perm.mul_apply, hinv]
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two,
        matMUnit_one_mul_one_of_ne (by rw [hinv]; exact h2), matMUnit_one_mul_one_of_eq
        ((etaPerm σ σ u u).symm_apply_eq.mpr hfix.symm) (σ⁻¹ u), fin3_perm_fix_sq hfix,
        matMUnit_zero_eq_matMZeroUnit, matMZeroUnit_one]

/-- Every element of $\mathcal{M}(3)$ satisfies $g^2 = 1$, $g^3 = 1$, or $g^4 = 1$. -/
theorem groupM_three_pow_eq_one (g : groupM 3) : g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 4 = 1 := by
  obtain ⟨val, (⟨σ, rfl⟩ | ⟨σ, u, rfl⟩)⟩ := g
  · rcases fin3_perm_pow_eq_one σ with h | h
    · exact Or.inl (Subtype.ext (by
        change matMZeroUnit 3 σ ^ 2 = 1; rw [pow_two, matMZeroUnit_mul, ← pow_two, h,
          matMZeroUnit_one]))
    · exact Or.inr (Or.inl (Subtype.ext (by
        change matMZeroUnit 3 σ ^ 3 = 1; rw [pow_succ, pow_two, matMZeroUnit_mul,
          matMZeroUnit_mul, ← pow_two, ← pow_succ', h, matMZeroUnit_one])))
  · rcases fin3_matM_one_pow (σ := σ) (u := u) with h | h | h <;>
      [exact Or.inl (Subtype.ext h); exact Or.inr (Or.inl (Subtype.ext h));
       exact Or.inr (Or.inr (Subtype.ext h))]

/-- Every element of $\mathcal{M}(3)$ has order at most $4$. -/
theorem groupM_three_orderOf_le (g : groupM 3) : orderOf g ≤ 4 := by
  rcases groupM_three_pow_eq_one g with h | h | h <;>
    exact (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h)).trans (by decide)

/-- $\mathcal{M}(3) \not\cong D_{2 \cdot 12}$ because $D_{2 \cdot 12}$ has an element of
order $12$. -/
theorem not_nonempty_groupM_three_mulEquiv_dihedral :
    ¬ Nonempty (groupM 3 ≃* DihedralGroup 12) := by
  rintro ⟨e⟩
  have hord : orderOf (e.symm (DihedralGroup.r 1)) = 12 := by
    rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one]
  have := groupM_three_orderOf_le (e.symm (DihedralGroup.r 1)); omega

/-- Each palindromic product $K_j K_\ell K_j$ is an involution. -/
theorem involutionKUnit_braid_sq {n : ℕ} (j l : Fin n) :
    (involutionKUnit n j * involutionKUnit n l * involutionKUnit n j) ^ 2 = 1 := by
  rw [pow_two]; simp only [mul_assoc]
  rw [← mul_assoc (involutionKUnit n j) (involutionKUnit n j), involutionKUnit_sq, one_mul,
    ← mul_assoc (involutionKUnit n l) (involutionKUnit n l), involutionKUnit_sq, one_mul,
    involutionKUnit_sq]

/-- Each distance-4 product $(K_k K_j K_k) K_\ell$ ($j, k, \ell$ distinct) is an involution. -/
theorem involutionKUnit_dist4_sq {n : ℕ} {j k l : Fin n} (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    (involutionKUnit n k * involutionKUnit n j * involutionKUnit n k *
        involutionKUnit n l) ^ 2 = 1 := by
  have hswap : Equiv.swap k j l = l := Equiv.swap_apply_of_ne_of_ne hkl.symm hjl.symm
  have h1 : involutionKUnit n k * involutionKUnit n j = matMUnit n (Equiv.swap k j) j 1 := by
    rw [involutionKUnit_eq_matMUnit, involutionKUnit_eq_matMUnit,
      matMUnit_one_mul_one_of_ne (by simpa using hjk)]; simp [etaPerm]
  have h2 : involutionKUnit n k * involutionKUnit n j * involutionKUnit n k *
      involutionKUnit n l = matMUnit n (Equiv.swap k j) l 1 := by
    rw [h1, involutionKUnit_eq_matMUnit, matMUnit_one_mul_one_of_eq (by simp) l,
      one_mul, involutionKUnit_eq_matMUnit, matMUnit_zero_mul_one, one_mul]; simp [hswap]
  rw [h2, pow_two, matMUnit_one_mul_one_of_eq (by simp [hswap]) l, Equiv.swap_mul_self,
    matMUnit_zero_eq_matMZeroUnit, matMZeroUnit_one]

end Papers.arxiv_2509_17838
