module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.LinearSanitization

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polyhedral Geometry and Tight Constraints for Zero-Margin LPs (Section 4)

This module formalizes the Cramer vertex bounds and **Lemma `lem:tight-constraint`** (Lemma 36 of
Kaplan et al., `main.tex:1122-1141`) underlying Section 4 of `arXiv:2507.10946`:

* Section 4 parameters (`cramerBound`, `zeroMarginEta`, `zeroMarginRho`, `boxBound`).
* Determinant bounds, basic feasible solutions, and Cramer vertex bounds
  (`abs_det_le_factorial_mul_pow`, `exists_basic_nonneg_solution`,
  `exists_bounded_solution_of_int_system`).
* **Lemma `lem:tight-constraint`**: proved unconditionally via
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` and basic feasible dual solutions
  (`tight_constraint_lemma_free`, `tight_constraint_lemma`, `tight_constraint_generalLP`).
* Integer-bounded row and subspace predicates (`IsIntBoundedRow`, `IsIntSpanSubspace`) and basis
  extraction (`exists_int_basis_of_isIntSpanSubspace`).
-/

open scoped RealInnerProductSpace Matrix

public section

namespace Papers.arxiv_2507_10946

/-! ### Coordinate Lemmas for `homogenizePoint` -/

/-- Last coordinate of `homogenizePoint x` is `1`. -/
theorem homogenizePoint_ofLp_last {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (homogenizePoint x).ofLp (Fin.last d) = 1 := by
  have h1 := inner_homogenizeRow_homogenizePoint (0 : EuclideanSpace ℝ (Fin d)) 1 x
  have heq : homogenizeRow (0 : EuclideanSpace ℝ (Fin d)) 1 =
      EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [homogenizeRow_ofLp_last, EuclideanSpace.single]
    · intro j
      simp [homogenizeRow_ofLp_castSucc, EuclideanSpace.single, Fin.castSucc_ne_last j]
  rw [heq, inner_zero_left, sub_zero, PiLp.inner_apply, Finset.sum_eq_single (Fin.last d)] at h1
  · simpa [EuclideanSpace.single] using h1
  · intro b _ hne
    simp [EuclideanSpace.single, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Initial coordinates of `homogenizePoint x` are `x.ofLp j`. -/
theorem homogenizePoint_ofLp_castSucc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (homogenizePoint x).ofLp j.castSucc = x.ofLp j := by
  have h1 := inner_homogenizeRow_homogenizePoint (EuclideanSpace.single j (-1 : ℝ)) 0 x
  have heq : homogenizeRow (EuclideanSpace.single j (-1 : ℝ)) 0 =
      EuclideanSpace.single j.castSucc (1 : ℝ) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [homogenizeRow_ofLp_last, EuclideanSpace.single, (Fin.castSucc_ne_last j).symm]
    · intro r
      rw [homogenizeRow_ofLp_castSucc]
      simp only [EuclideanSpace.single, PiLp.single_apply]
      by_cases hr : r = j
      · subst hr; simp
      · have hne : r.castSucc ≠ j.castSucc := fun h ↦ hr (Fin.castSucc_injective d h)
        simp [hr, hne]
  have hinner : ⟪EuclideanSpace.single j (-1 : ℝ), x⟫ = -x.ofLp j := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro b _ hne
      simp [EuclideanSpace.single, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq, hinner, zero_sub, neg_neg, PiLp.inner_apply, Finset.sum_eq_single j.castSucc] at h1
  · simpa [EuclideanSpace.single] using h1
  · intro b _ hne
    simp [EuclideanSpace.single, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 4 Parameters and Elementary Bounds -/

/-- The Cramer vertex bound `((d + 1) U)^{d + 1}`. -/
@[expose] noncomputable def cramerBound (d U : ℕ) : ℝ :=
  (((d : ℝ) + 1) * (U : ℝ)) ^ (d + 1)

/-- The slack parameter `η = 1 / (2 (d + 1) ((d + 1) U)^{d + 1})` (Algorithm 3, Line 2). -/
@[expose] noncomputable def zeroMarginEta (d U : ℕ) : ℝ :=
  1 / (2 * ((d : ℝ) + 1) * cramerBound d U)

/-- The target margin parameter `ρ = η³` (Algorithm 3, Line 2). -/
@[expose] noncomputable def zeroMarginRho (d U : ℕ) : ℝ :=
  (zeroMarginEta d U) ^ 3

/-- Public upper bounding box `2 ((d + 1) U)^{d + 1}` strictly dominating every Cramer vertex. -/
@[expose] noncomputable def boxBound (d U : ℕ) : ℝ :=
  2 * cramerBound d U

theorem cramerBound_eq_pow (d U : ℕ) :
    cramerBound d U = (((d : ℝ) + 1) * (U : ℝ)) ^ (d + 1) := by rfl

theorem zeroMarginEta_eq_inv (d U : ℕ) :
    zeroMarginEta d U = 1 / (2 * ((d : ℝ) + 1) * cramerBound d U) := by rfl

theorem boxBound_eq_two_mul (d U : ℕ) :
    boxBound d U = 2 * cramerBound d U := by rfl

/-- `1 ≤ cramerBound d U` whenever `1 ≤ U`. -/
theorem one_le_cramerBound {d U : ℕ} (hU : 1 ≤ U) : 1 ≤ cramerBound d U := by
  unfold cramerBound
  have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (U : ℝ) := by
    have hU' : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
    nlinarith
  exact one_le_pow₀ h1

/-- `0 < cramerBound d U` whenever `1 ≤ U`. -/
theorem cramerBound_pos {d U : ℕ} (hU : 1 ≤ U) : 0 < cramerBound d U :=
  lt_of_lt_of_le zero_lt_one (one_le_cramerBound hU)

/-- `0 < zeroMarginEta d U` whenever `1 ≤ U`. -/
theorem zeroMarginEta_pos {d U : ℕ} (hU : 1 ≤ U) : 0 < zeroMarginEta d U := by
  unfold zeroMarginEta
  have hcb := cramerBound_pos (d := d) hU
  positivity

/-- `zeroMarginEta d U ≤ 1 / 2` whenever `1 ≤ U`. -/
theorem zeroMarginEta_le_half {d U : ℕ} (hU : 1 ≤ U) : zeroMarginEta d U ≤ 1 / 2 := by
  unfold zeroMarginEta
  have hcb := one_le_cramerBound (d := d) hU
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hden : (2 : ℝ) ≤ 2 * ((d : ℝ) + 1) * cramerBound d U := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- `0 < zeroMarginRho d U` whenever `1 ≤ U`. -/
theorem zeroMarginRho_pos {d U : ℕ} (hU : 1 ≤ U) : 0 < zeroMarginRho d U :=
  pow_pos (zeroMarginEta_pos hU) 3

/-- `zeroMarginRho d U ≤ 1` whenever `1 ≤ U`. -/
theorem zeroMarginRho_le_one {d U : ℕ} (hU : 1 ≤ U) : zeroMarginRho d U ≤ 1 := by
  unfold zeroMarginRho
  have h1 : zeroMarginEta d U ≤ 1 := (zeroMarginEta_le_half hU).trans (by norm_num)
  exact pow_le_one₀ (zeroMarginEta_pos hU).le h1

/-- `zeroMarginRho d U ≤ zeroMarginEta d U / (cramerBound d U) ^ 2` (`main.tex:1172`). -/
theorem zeroMarginRho_le_div_cramerBound_sq {d U : ℕ} (hU : 1 ≤ U) :
    zeroMarginRho d U ≤ zeroMarginEta d U / (cramerBound d U) ^ 2 := by
  unfold zeroMarginRho
  have hη : 0 < zeroMarginEta d U := zeroMarginEta_pos hU
  have hcb : 0 < cramerBound d U := cramerBound_pos hU
  have hsq : (zeroMarginEta d U) ^ 2 ≤ 1 / (cramerBound d U) ^ 2 := by
    rw [zeroMarginEta, div_pow, one_pow]
    refine one_div_le_one_div_of_le (sq_pos_of_pos hcb) ?_
    have hd1 : (1 : ℝ) ≤ 2 * ((d : ℝ) + 1) := by linarith
    have hmul : cramerBound d U ≤ 2 * ((d : ℝ) + 1) * cramerBound d U := by nlinarith
    exact pow_le_pow_left₀ hcb.le hmul 2
  calc (zeroMarginEta d U) ^ 3 = zeroMarginEta d U * (zeroMarginEta d U) ^ 2 := by ring
    _ ≤ zeroMarginEta d U * (1 / (cramerBound d U) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hη.le
    _ = zeroMarginEta d U / (cramerBound d U) ^ 2 := by ring

/-- Logarithmic bound `log (2 / ρ) ≤ 16 d log (2 d U)` for `d ≥ 1, U ≥ 1`. -/
theorem log_two_div_zeroMarginRho_le {d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U) :
    Real.log (2 / zeroMarginRho d U) ≤ 16 * (d : ℝ) * Real.log (2 * (d : ℝ) * (U : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hU1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
  set B : ℝ := 2 * (d : ℝ) * (U : ℝ)
  have hB2 : 2 ≤ B := by dsimp only [B]; nlinarith
  have hBpos : 0 < B := by linarith
  have hd_le : (d : ℝ) + 1 ≤ B := by dsimp only [B]; nlinarith
  have hdu_le : ((d : ℝ) + 1) * (U : ℝ) ≤ B := by dsimp only [B]; nlinarith
  have hcb_le : cramerBound d U ≤ B ^ (2 * d) := by
    unfold cramerBound
    calc (((d : ℝ) + 1) * (U : ℝ)) ^ (d + 1)
        ≤ B ^ (d + 1) := pow_le_pow_left₀ (by positivity) hdu_le (d + 1)
      _ ≤ B ^ (2 * d) := pow_le_pow_right₀ (by linarith) (by omega)
  have hη_inv : (zeroMarginEta d U)⁻¹ ≤ B ^ (2 * d + 2) := by
    rw [zeroMarginEta, one_div, inv_inv]
    calc 2 * ((d : ℝ) + 1) * cramerBound d U
        ≤ B * B * B ^ (2 * d) := by
          refine mul_le_mul (mul_le_mul hB2 hd_le (by positivity) hBpos.le) hcb_le
            (cramerBound_pos hU).le (by positivity)
      _ = B ^ (2 * d + 2) := by ring
  have h2_div : 2 / zeroMarginRho d U ≤ B ^ (16 * d) := by
    rw [zeroMarginRho, div_eq_mul_inv, ← inv_pow]
    have hη_nn : 0 ≤ (zeroMarginEta d U)⁻¹ := inv_nonneg.mpr (zeroMarginEta_pos hU).le
    calc 2 * (zeroMarginEta d U)⁻¹ ^ 3
        ≤ B * (B ^ (2 * d + 2)) ^ 3 :=
          mul_le_mul hB2 (pow_le_pow_left₀ hη_nn hη_inv 3) (pow_nonneg hη_nn 3) hBpos.le
      _ = B ^ (6 * d + 7) := by ring
      _ ≤ B ^ (16 * d) := pow_le_pow_right₀ (by linarith) (by omega)
  have hρpos : 0 < zeroMarginRho d U := zeroMarginRho_pos hU
  calc Real.log (2 / zeroMarginRho d U)
      ≤ Real.log (B ^ (16 * d)) := Real.log_le_log (by positivity) h2_div
    _ = ((16 * d : ℕ) : ℝ) * Real.log B := Real.log_pow B (16 * d)
    _ = 16 * (d : ℝ) * Real.log B := by push_cast; ring

/-- `2 * d! ≤ (d + 1)^d` for every `d ≥ 1`. -/
theorem two_mul_factorial_le_succ_pow (d : ℕ) (hd : 1 ≤ d) :
    2 * (d.factorial : ℝ) ≤ ((d : ℝ) + 1) ^ d := by
  induction d with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · norm_num
    · have ihm := ih (by omega)
      have hfac : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : ((m : ℝ) + 2) ^ (m + 1) ≤ ((m : ℝ) + 3) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (m + 1)
      have hgoal : (((m + 1 + 1 : ℕ) : ℝ) + 1) ^ (m + 1 + 1) =
          ((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (m + 1) := by
        rw [pow_succ']; push_cast; ring
      have hih' : 2 * ((m + 1).factorial : ℝ) ≤ ((m : ℝ) + 2) ^ (m + 1) := by
        have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
        rwa [← hcast]
      rw [hgoal, hfac]
      calc 2 * (((m : ℝ) + 2) * ((m + 1).factorial : ℝ))
          = ((m : ℝ) + 2) * (2 * ((m + 1).factorial : ℝ)) := by ring
        _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 2) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hih' (by positivity)
        _ ≤ ((m : ℝ) + 3) * ((m : ℝ) + 3) ^ (m + 1) :=
            mul_le_mul (by linarith) hpow (by positivity) (by positivity)

/-- `k! * U^k ≤ cramerBound d U` whenever `k ≤ d + 1` and `1 ≤ U`. -/
theorem factorial_mul_pow_le_cramerBound {k d U : ℕ} (hk : k ≤ d + 1) (hU : 1 ≤ U) :
    (k.factorial : ℝ) * (U : ℝ) ^ k ≤ cramerBound d U := by
  unfold cramerBound
  have hU1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
  have hfac : (k.factorial : ℝ) ≤ ((d : ℝ) + 1) ^ k := by
    have hnat : k.factorial ≤ (d + 1) ^ k := by
      have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      exact h1.trans (Nat.pow_le_pow_left hk k)
    exact_mod_cast hnat
  calc (k.factorial : ℝ) * (U : ℝ) ^ k
      ≤ ((d : ℝ) + 1) ^ k * (U : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (((d : ℝ) + 1) * (U : ℝ)) ^ k := (mul_pow _ _ _).symm
    _ ≤ (((d : ℝ) + 1) * (U : ℝ)) ^ (d + 1) :=
        pow_le_pow_right₀ (by nlinarith) hk

/-! ### Determinant Bounds and Basic Feasible Solutions -/

/-- Hadamard-free Leibniz determinant bound: `|det M| ≤ n! * U^n` if `|M i j| ≤ U`. -/
theorem abs_det_le_factorial_mul_pow {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {U : ℝ} (hU : 0 ≤ U) (hM : ∀ i j, |M i j| ≤ U) :
    |M.det| ≤ ((Fintype.card n).factorial : ℝ) * U ^ Fintype.card n := by
  rw [Matrix.det_apply]
  have hsmul : ∀ σ : Equiv.Perm n,
      Equiv.Perm.sign σ • ∏ i : n, M (σ i) i = (Equiv.Perm.sign σ : ℝ) * ∏ i : n, M (σ i) i :=
    fun σ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  simp_rw [hsmul]
  calc |∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i : n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm n, |(Equiv.Perm.sign σ : ℝ) * ∏ i : n, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm n, U ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        have hprod : ∀ s : Finset n, ∏ i ∈ s, |M (σ i) i| ≤ ∏ _i ∈ s, U := by
          intro s
          refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hM (σ a) a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hU
        calc ∏ i : n, |M (σ i) i|
            ≤ ∏ _i : n, U := hprod Finset.univ
          _ = U ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]
    _ = ((Fintype.card n).factorial : ℝ) * U ^ Fintype.card n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- A nonsingular integer square matrix has `|det M| ≥ 1` over `ℝ`. -/
theorem one_le_abs_det_int {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (hdet : (M.map ((↑) : ℤ → ℝ)).det ≠ 0) :
    (1 : ℝ) ≤ |(M.map ((↑) : ℤ → ℝ)).det| := by
  have hcast : (M.map ((↑) : ℤ → ℝ)).det = (M.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det M).symm
  rw [hcast] at hdet ⊢
  have hne : M.det ≠ 0 := by exact_mod_cast hdet
  have h1 : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hne
  exact_mod_cast h1

/-- Basic feasible solution lemma: if `M *ᵥ x = r` has a nonnegative solution `x ≥ 0`, then
it has a nonnegative solution whose active columns `{M.col j | x j ≠ 0}` are linearly
independent. -/
theorem exists_basic_nonneg_solution {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (r : ι → ℝ) (hfeas : ∃ x : κ → ℝ, 0 ≤ x ∧ M *ᵥ x = r) :
    ∃ x : κ → ℝ, 0 ≤ x ∧ M *ᵥ x = r ∧
      LinearIndependent ℝ (fun j : {j : κ // x j ≠ 0} ↦ M.col j.1) := by
  classical
  suffices h : ∀ (n : ℕ) (x : κ → ℝ),
      (Finset.univ.filter (fun j : κ ↦ x j ≠ 0)).card ≤ n →
      0 ≤ x → M *ᵥ x = r →
      ∃ x' : κ → ℝ, 0 ≤ x' ∧ M *ᵥ x' = r ∧
        LinearIndependent ℝ (fun j : {j : κ // x' j ≠ 0} ↦ M.col j.1) by
    obtain ⟨x, hx0, hxr⟩ := hfeas
    exact h (Finset.univ.filter (fun j : κ ↦ x j ≠ 0)).card x le_rfl hx0 hxr
  intro n
  induction n with
  | zero =>
    intro x hcard hx0 hxr
    refine ⟨x, hx0, hxr, ?_⟩
    have hemp : IsEmpty {j : κ // x j ≠ 0} := by
      refine ⟨fun ⟨j, hj⟩ ↦ ?_⟩
      have hmem : j ∈ Finset.univ.filter (fun j : κ ↦ x j ≠ 0) := by simp [hj]
      have hpos : 0 < (Finset.univ.filter (fun j : κ ↦ x j ≠ 0)).card :=
        Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    exact Fintype.linearIndependent_iff.mpr fun _ _ i ↦ IsEmpty.elim hemp i
  | succ n ih =>
    intro x hcard hx0 hxr
    by_cases hli : LinearIndependent ℝ (fun j : {j : κ // x j ≠ 0} ↦ M.col j.1)
    · exact ⟨x, hx0, hxr, hli⟩
    · rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨c, hc_sum, ⟨j0, hj0⟩⟩ := hli
      let w : κ → ℝ := fun j ↦ if h : x j ≠ 0 then c ⟨j, h⟩ else 0
      have hMw : M *ᵥ w = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hcol : ∑ j : {j : κ // x j ≠ 0}, c j * M i j.1 = 0 := by
          have := congr_fun hc_sum i
          simpa [Finset.sum_apply, Matrix.col_apply, smul_eq_mul] using this
        calc ∑ j : κ, M i j * w j
            = ∑ j ∈ Finset.univ.filter (fun j : κ ↦ x j ≠ 0), M i j * w j := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
              have h0 : x j = 0 := by simpa using hnot
              simp [w, h0]
          _ = ∑ j : {j : κ // x j ≠ 0}, c j * M i j.1 := by
              refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
                (fun j hj ↦ by
                  have hne : x j ≠ 0 := (Finset.mem_filter.mp hj).2
                  simp [w, hne, mul_comm])
          _ = 0 := hcol
      -- Flip `w` if necessary so that some coordinate in `supp x` has `w j > 0`
      have hpos_ex : ∃ w' : κ → ℝ, M *ᵥ w' = 0 ∧ (∀ j, x j = 0 → w' j = 0) ∧
          ∃ j : κ, x j ≠ 0 ∧ 0 < w' j := by
        rcases lt_or_gt_of_ne hj0 with hlt | hgt
        · refine ⟨-w, by rw [Matrix.mulVec_neg, hMw, neg_zero],
            fun j hj ↦ by simp [w, hj],
            j0.1, j0.2, by simp [w, j0.2, hlt]⟩
        · exact ⟨w, hMw, fun j hj ↦ by simp [w, hj], j0.1, j0.2, by simp [w, j0.2, hgt]⟩
      obtain ⟨w', hMw', hw'_supp, j_pos, hj_pos_ne, hj_pos_w⟩ := hpos_ex
      set S := Finset.univ.filter (fun j : κ ↦ x j ≠ 0)
      set P := S.filter (fun j : κ ↦ 0 < w' j)
      have hPne : P.Nonempty := ⟨j_pos, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos_ne⟩, hj_pos_w⟩⟩
      obtain ⟨j_min, hj_min_mem, hj_min_le⟩ :=
        Finset.exists_min_image P (fun j ↦ x j / w' j) hPne
      have hj_min_ne : x j_min ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj_min_mem).1).2
      have hj_min_w : 0 < w' j_min := (Finset.mem_filter.mp hj_min_mem).2
      have hj_min_x : 0 < x j_min := lt_of_le_of_ne (hx0 j_min) (Ne.symm hj_min_ne)
      set t : ℝ := x j_min / w' j_min
      have ht_pos : 0 < t := div_pos hj_min_x hj_min_w
      let x' : κ → ℝ := x - t • w'
      have hx'0 : 0 ≤ x' := by
        intro j
        change 0 ≤ x j - t * w' j
        by_cases hxj : x j = 0
        · simp [hxj, hw'_supp j hxj]
        · by_cases hwj : 0 < w' j
          · have hmem : j ∈ P := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩, hwj⟩
            have hle : t ≤ x j / w' j := hj_min_le j hmem
            have hmul : t * w' j ≤ x j := (le_div_iff₀ hwj).mp hle
            linarith
          · push Not at hwj
            have hmul : t * w' j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hwj
            have hxj0 : 0 ≤ x j := hx0 j
            linarith
      have hx'r : M *ᵥ x' = r := by
        simp [x', Matrix.mulVec_sub, Matrix.mulVec_smul, hxr, hMw']
      have hsub_le : Finset.univ.filter (fun j : κ ↦ x' j ≠ 0) ⊆ S := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hxj ↦ hj ?_⟩
        simp [x', hxj, hw'_supp j hxj]
      have hsub : Finset.univ.filter (fun j : κ ↦ x' j ≠ 0) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset hsub_le]
        refine ⟨j_min, (Finset.mem_filter.mp hj_min_mem).1, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, x', Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, t]
        rw [div_mul_cancel₀ _ hj_min_w.ne', sub_self]
      have hcard' : (Finset.univ.filter (fun j : κ ↦ x' j ≠ 0)).card ≤ n := by
        have hlt := Finset.card_lt_card hsub
        omega
      exact ih x' hcard' hx'0 hx'r

/-- Cramer-formula consequence of `exists_basic_nonneg_solution`: extracts a nonsingular square
submatrix `M_sub` of size `|S| ≤ |ι|` supported on `S = {j | x j ≠ 0}` and expresses `x` via
`M_sub.updateCol`. -/
theorem exists_cramer_nonneg_solution {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (r : ι → ℝ) (hfeas : ∃ x : κ → ℝ, 0 ≤ x ∧ M *ᵥ x = r) :
    ∃ (x : κ → ℝ) (S : Finset κ) (e : S ↪ ι),
      (∀ j, j ∈ S ↔ x j ≠ 0) ∧ 0 ≤ x ∧ M *ᵥ x = r ∧
      (M.submatrix e Subtype.val).det ≠ 0 ∧
      ∀ j : S,
        (M.submatrix e Subtype.val).det * x j.1 =
          ((M.submatrix e Subtype.val).updateCol j (fun i ↦ r (e i))).det := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x, hx0, hxr, hli⟩ := exists_basic_nonneg_solution M r hfeas
  set S : Finset κ := Finset.univ.filter (fun j : κ ↦ x j ≠ 0)
  have hS : ∀ j, j ∈ S ↔ x j ≠ 0 := fun j ↦ by simp [S]
  let B : Matrix S ι ℝ := (M.submatrix id Subtype.val)ᵀ
  have hli_S : LinearIndependent ℝ (fun j : S ↦ M.col j.1) := by
    let eqv : S ≃ {j : κ // x j ≠ 0} :=
      { toFun := fun j ↦ ⟨j.1, (hS j.1).mp j.2⟩
        invFun := fun j ↦ ⟨j.1, (hS j.1).mpr j.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact hli.comp eqv eqv.injective
  have hli_row : LinearIndependent ℝ B.row := by
    have hrow : B.row = fun j : S ↦ M.col j.1 := by ext j i; rfl
    rwa [hrow]
  obtain ⟨e, he_det⟩ := (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero).mp hli_row
  have hsub_det : (M.submatrix e Subtype.val).det ≠ 0 := by
    have htr : (M.submatrix e Subtype.val)ᵀ = B.submatrix id e := by
      ext j i; rfl
    rwa [← Matrix.det_transpose, htr]
  refine ⟨x, S, e, hS, hx0, hxr, hsub_det, fun j ↦ ?_⟩
  set A := M.submatrix e Subtype.val
  let xS : S → ℝ := fun k ↦ x k.1
  let rS : S → ℝ := fun i ↦ r (e i)
  have hAx : A *ᵥ xS = rS := by
    ext i
    have hri := congr_fun hxr (e i)
    simp only [Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, xS, rS] at hri ⊢
    rw [← hri]
    symm
    calc ∑ k : κ, M (e i) k * x k
        = ∑ k ∈ S, M (e i) k * x k := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
          have h0 : x k = 0 := by simpa [S] using hk
          simp [h0]
      _ = ∑ k : S, M (e i) k.1 * x k.1 := by
          refine Finset.sum_bij (fun k hk ↦ ⟨k, hk⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨k, hk⟩ _ ↦ ⟨k, hk, rfl⟩)
            (fun _ _ ↦ rfl)
  have hcr : A.det • xS = A.cramer rS := by
    have h1 : A *ᵥ (A.det • xS) = A *ᵥ (A.cramer rS) := by
      rw [Matrix.mulVec_smul, hAx, Matrix.mulVec_cramer]
    have hinj : Function.Injective A.mulVec := by
      intro u v huv
      have hsub0 : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      have hmul := congrArg (fun w ↦ A.adjugate *ᵥ w) hsub0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
          Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      have h0 : u - v = 0 := (smul_eq_zero.mp hmul).resolve_left hsub_det
      exact sub_eq_zero.mp h0
    exact hinj h1
  have hj_eq := congr_fun hcr j
  simpa [Pi.smul_apply, smul_eq_mul, xS, Matrix.cramer_apply] using hj_eq

/-! ### Cramer Vertex Bound for General Integer LPs -/

/-- Cramer vertex bound (`main.tex:1099-1104`): any feasible integer LP
`{A x ≤ b, C x = g, x ≥ 0}` with entries bounded by `U ≥ 1` has a feasible solution satisfying
`0 ≤ x_j ≤ cramerBound d U` for all `j : Fin d`. -/
theorem exists_bounded_solution_of_int_system {m k d U : ℕ} (hU : 1 ≤ U)
    (A : Matrix (Fin m) (Fin d) ℤ) (b : Fin m → ℤ)
    (C : Matrix (Fin k) (Fin d) ℤ) (g : Fin k → ℤ)
    (hA : ∀ i j, |A i j| ≤ (U : ℤ)) (hb : ∀ i, |b i| ≤ (U : ℤ))
    (hC : ∀ i j, |C i j| ≤ (U : ℤ)) (hg : ∀ i, |g i| ≤ (U : ℤ))
    (hfeas : ∃ x : Fin d → ℝ, 0 ≤ x ∧
      (A.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b i : ℝ)) ∧
      (C.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (g i : ℝ))) :
    ∃ x : Fin d → ℝ, 0 ≤ x ∧
      (A.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b i : ℝ)) ∧
      (C.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (g i : ℝ)) ∧
      ∀ j : Fin d, x j ≤ cramerBound d U := by
  classical
  -- Stack all half-space rows `[A; C; -C; -I_d]` with integer rows bounded by `U`
  let ι := Fin m ⊕ Fin k ⊕ Fin d
  let rowZ : ι → Fin d → ℤ := fun s j ↦
    match s with
    | Sum.inl i => A i j
    | Sum.inr (Sum.inl i) => C i j
    | Sum.inr (Sum.inr r) => if r = j then -1 else 0
  let rhsZ : ι → ℤ := fun s ↦
    match s with
    | Sum.inl i => b i
    | Sum.inr (Sum.inl i) => g i
    | Sum.inr (Sum.inr _) => 0
  let rowR : ι → Fin d → ℝ := fun s j ↦ (rowZ s j : ℝ)
  let rhsR : ι → ℝ := fun s ↦ (rhsZ s : ℝ)
  have hrowZ_bd : ∀ s j, |rowZ s j| ≤ (U : ℤ) := by
    rintro (i | i | r) j
    · exact hA i j
    · exact hC i j
    · dsimp only [rowZ]
      split_ifs
      · simp; omega
      · simp
  have hrhsZ_bd : ∀ s, |rhsZ s| ≤ (U : ℤ) := by
    rintro (i | i | r)
    · exact hb i
    · exact hg i
    · dsimp only [rhsZ]; simp
  let IsFeas (x : Fin d → ℝ) : Prop :=
    0 ≤ x ∧ (A.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b i : ℝ)) ∧
      (C.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (g i : ℝ))
  have hfeas_row : ∀ x, IsFeas x → ∀ s : ι, rowR s ⬝ᵥ x ≤ rhsR s := by
    intro x ⟨hx0, hAx, hCx⟩ s
    rcases s with i | i | r
    · simpa [rowR, rowZ, rhsR, rhsZ, Matrix.mulVec] using hAx i
    · have := congr_fun hCx i
      simp only [rowR, rowZ, rhsR, rhsZ, Matrix.mulVec] at this ⊢
      exact this.le
    · simp only [rowR, rowZ, rhsR, rhsZ, dotProduct, Int.cast_ite, Int.cast_neg, Int.cast_one,
        Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hxr : 0 ≤ x r := hx0 r
      linarith
  have hfeas_of_row : ∀ x, (∀ s : ι, rowR s ⬝ᵥ x ≤ rhsR s) →
      (∀ i : Fin k, rowR (Sum.inr (Sum.inl i)) ⬝ᵥ x = rhsR (Sum.inr (Sum.inl i))) → IsFeas x := by
    intro x hle heq
    refine ⟨fun r ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hr := hle (Sum.inr (Sum.inr r))
      simp only [rowR, rowZ, rhsR, rhsZ, dotProduct, Int.cast_ite, Int.cast_neg, Int.cast_one,
        Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hr
      change 0 ≤ x r
      linarith
    · simpa [rowR, rowZ, rhsR, rhsZ, Matrix.mulVec] using hle (Sum.inl i)
    · simpa [rowR, rowZ, rhsR, rhsZ, Matrix.mulVec] using heq i
  -- Find a vertex `x` whose tight rows span all of `Fin d → ℝ`
  let tightSpan (x : Fin d → ℝ) : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ {v : Fin d → ℝ | ∃ s : ι, rowR s ⬝ᵥ x = rhsR s ∧ rowR s = v}
  have hvertex : ∃ x : Fin d → ℝ, IsFeas x ∧ Module.finrank ℝ (tightSpan x) = d := by
    suffices h : ∀ (r : ℕ) (x : Fin d → ℝ), IsFeas x → d - Module.finrank ℝ (tightSpan x) ≤ r →
        ∃ x' : Fin d → ℝ, IsFeas x' ∧ Module.finrank ℝ (tightSpan x') = d by
      obtain ⟨x, hx⟩ := hfeas
      exact h d x hx (Nat.sub_le d _)
    intro r
    induction r with
    | zero =>
      intro x hx hle
      have hfr_le : Module.finrank ℝ (tightSpan x) ≤ d := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (tightSpan x)
      exact ⟨x, hx, by omega⟩
    | succ r ih =>
      intro x hx hle
      by_cases hfull : Module.finrank ℝ (tightSpan x) = d
      · exact ⟨x, hx, hfull⟩
      · have hfr_lt : Module.finrank ℝ (tightSpan x) < d := by
          have hfr_le : Module.finrank ℝ (tightSpan x) ≤ d := by
            simpa [Module.finrank_pi] using Submodule.finrank_le (tightSpan x)
          omega
        -- Find nonzero `v : Fin d → ℝ` orthogonal to `tightSpan x`
        have hex_v : ∃ v : Fin d → ℝ, v ≠ 0 ∧ ∀ w ∈ tightSpan x, w ⬝ᵥ v = 0 := by
          set bW := Module.finBasis ℝ (tightSpan x)
          let M : Matrix (Fin (Module.finrank ℝ (tightSpan x))) (Fin d) ℝ :=
            fun i j ↦ (bW i : Fin d → ℝ) j
          have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M.mulVecLin) := by
            have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
            have hdom : Module.finrank ℝ (Fin d → ℝ) = d := by simp
            have hrng : Module.finrank ℝ (LinearMap.range M.mulVecLin) ≤
                Module.finrank ℝ (tightSpan x) := by
              simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range M.mulVecLin)
            omega
          have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun h0 ↦ by
            rw [h0, finrank_bot] at hker_pos; omega
          obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
          refine ⟨v, hv_ne, fun w hw ↦ ?_⟩
          have hw_exp : w = ∑ i, bW.repr ⟨w, hw⟩ i • (bW i : Fin d → ℝ) := by
            have h1 := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
            simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
          rw [hw_exp]
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi : (M *ᵥ v) i = 0 := congr_fun (LinearMap.mem_ker.mp hv_ker) i
          have hmi : ∑ j : Fin d, (bW i : Fin d → ℝ) j * v j = 0 := hi
          calc ∑ j : Fin d, (bW.repr ⟨w, hw⟩ i * (bW i : Fin d → ℝ) j) * v j
              = bW.repr ⟨w, hw⟩ i * ∑ j : Fin d, (bW i : Fin d → ℝ) j * v j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = bW.repr ⟨w, hw⟩ i * 0 := by rw [hmi]
            _ = 0 := mul_zero _
        obtain ⟨v0, hv0_ne, hv0_orth⟩ := hex_v
        have hex_neg : ∃ v : Fin d → ℝ, (∀ w ∈ tightSpan x, w ⬝ᵥ v = 0) ∧
            ∃ j : Fin d, v j < 0 := by
          have hj : ∃ j : Fin d, v0 j ≠ 0 := Function.ne_iff.mp hv0_ne
          obtain ⟨j, hj⟩ := hj
          rcases lt_or_gt_of_ne hj with hlt | hgt
          · exact ⟨v0, hv0_orth, j, hlt⟩
          · refine ⟨-v0, fun w hw ↦ by rw [dotProduct_neg, hv0_orth w hw, neg_zero], j, by
              simp [hgt]⟩
        obtain ⟨v, hv_orth, j_neg, hj_neg⟩ := hex_neg
        have hrow_orth : ∀ s : ι, rowR s ⬝ᵥ x = rhsR s → rowR s ⬝ᵥ v = 0 := fun s hs ↦
          hv_orth (rowR s) (Submodule.subset_span ⟨s, hs, rfl⟩)
        set Q := Finset.univ.filter (fun s : ι ↦ 0 < rowR s ⬝ᵥ v)
        have hQne : Q.Nonempty := by
          refine ⟨Sum.inr (Sum.inr j_neg), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp only [rowR, rowZ, dotProduct, Int.cast_ite, Int.cast_neg, Int.cast_one,
            Int.cast_zero, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          linarith
        obtain ⟨s0, hs0_mem, hs0_min⟩ :=
          Finset.exists_min_image Q (fun s ↦ (rhsR s - rowR s ⬝ᵥ x) / (rowR s ⬝ᵥ v)) hQne
        have hs0_pos : 0 < rowR s0 ⬝ᵥ v := (Finset.mem_filter.mp hs0_mem).2
        have hs0_slack : 0 < rhsR s0 - rowR s0 ⬝ᵥ x := by
          have hle_s0 := hfeas_row x hx s0
          have hne_s0 : rowR s0 ⬝ᵥ x ≠ rhsR s0 := fun heq ↦
            hs0_pos.ne' (hrow_orth s0 heq)
          linarith [lt_of_le_of_ne hle_s0 hne_s0]
        set t : ℝ := (rhsR s0 - rowR s0 ⬝ᵥ x) / (rowR s0 ⬝ᵥ v)
        have ht_pos : 0 < t := div_pos hs0_slack hs0_pos
        let x' : Fin d → ℝ := x + t • v
        have hx'_row : ∀ s : ι, rowR s ⬝ᵥ x' ≤ rhsR s := by
          intro s
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          by_cases hpos : 0 < rowR s ⬝ᵥ v
          · have hmem : s ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
            have hle_t : t ≤ (rhsR s - rowR s ⬝ᵥ x) / (rowR s ⬝ᵥ v) := hs0_min s hmem
            have hmul : t * (rowR s ⬝ᵥ v) ≤ rhsR s - rowR s ⬝ᵥ x := (le_div_iff₀ hpos).mp hle_t
            linarith
          · push Not at hpos
            have hmul : t * (rowR s ⬝ᵥ v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hpos
            linarith [hfeas_row x hx s]
        have hx'_eq : ∀ i : Fin k,
            rowR (Sum.inr (Sum.inl i)) ⬝ᵥ x' = rhsR (Sum.inr (Sum.inl i)) := by
          intro i
          have htight : rowR (Sum.inr (Sum.inl i)) ⬝ᵥ x = rhsR (Sum.inr (Sum.inl i)) := by
            simpa [rowR, rowZ, rhsR, rhsZ, Matrix.mulVec] using congr_fun hx.2.2 i
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, htight,
              hrow_orth (Sum.inr (Sum.inl i)) htight, mul_zero, add_zero]
        have hx'_feas : IsFeas x' := hfeas_of_row x' hx'_row hx'_eq
        have hspan_le : tightSpan x ≤ tightSpan x' := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨s, hs, rfl⟩
          refine Submodule.subset_span ⟨s, ?_, rfl⟩
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hs, hrow_orth s hs, mul_zero, add_zero]
        have hs0_in : rowR s0 ∈ tightSpan x' := by
          refine Submodule.subset_span ⟨s0, ?_, rfl⟩
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          dsimp only [t]
          rw [div_mul_cancel₀ _ hs0_pos.ne']
          ring
        have hs0_notin : rowR s0 ∉ tightSpan x := fun hmem ↦ hs0_pos.ne' (hv_orth _ hmem)
        have hlt_span : tightSpan x < tightSpan x' :=
          lt_of_le_of_ne hspan_le fun heq ↦ hs0_notin (heq ▸ hs0_in)
        have hfr_gt : Module.finrank ℝ (tightSpan x) < Module.finrank ℝ (tightSpan x') :=
          Submodule.finrank_strictMono hlt_span
        exact ih x' hx'_feas (by omega)
  obtain ⟨x, hx, hfr⟩ := hvertex
  -- Extract `d` linearly independent tight integer rows via `TauCeti`'s lemma
  have hex_li : ∃ v : Fin d → Fin d → ℝ, LinearIndependent ℝ v ∧
      ∀ i, v i ∈ {w : Fin d → ℝ | ∃ s : ι, rowR s ⬝ᵥ x = rhsR s ∧ rowR s = w} :=
    (Submodule.le_finrank_span_iff_exists_linearIndependent (𝕜 := ℝ)).mp hfr.ge
  obtain ⟨v, hv_li, hv_mem⟩ := hex_li
  choose s_of hs_tight hs_eq using hv_mem
  let Bz : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j ↦ rowZ (s_of i) j
  let B : Matrix (Fin d) (Fin d) ℝ := Bz.map ((↑) : ℤ → ℝ)
  let rZ : Fin d → ℤ := fun i ↦ rhsZ (s_of i)
  let rR : Fin d → ℝ := fun i ↦ (rZ i : ℝ)
  have hB_apply : ∀ i j, B i j = (rowZ (s_of i) j : ℝ) := fun i j ↦ rfl
  have hB_row : B.row = v := by
    ext i j
    change B i j = v i j
    rw [hB_apply]
    exact congr_fun (hs_eq i) j
  have hB_det : B.det ≠ 0 := by
    have hli_row : LinearIndependent ℝ B.row := hB_row.symm ▸ hv_li
    obtain ⟨e, he⟩ := (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero).mp hli_row
    intro h0
    have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp e.injective
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective e hbij
    have hsub : B.submatrix id e = B.submatrix id σ := rfl
    rw [hsub, Matrix.det_permute', h0, mul_zero] at he
    exact he rfl
  have hBx : B *ᵥ x = rR := by
    ext i
    have hti := hs_tight i
    simpa [Matrix.mulVec, dotProduct, hB_apply, rR, rZ, rowR, rhsR] using hti
  have hcr : B.det • x = B.cramer rR := by
    have h1 : B *ᵥ (B.det • x) = B *ᵥ (B.cramer rR) := by
      rw [Matrix.mulVec_smul, hBx, Matrix.mulVec_cramer]
    have hinj : Function.Injective B.mulVec := by
      intro u w huw
      have h0 : B *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
      have hmul := congrArg (fun z ↦ B.adjugate *ᵥ z) h0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
          Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hB_det)
    exact hinj h1
  refine ⟨x, hx.1, hx.2.1, hx.2.2, fun j ↦ ?_⟩
  have hdet1 : (1 : ℝ) ≤ |B.det| := one_le_abs_det_int Bz hB_det
  have hj_eq : B.det * x j = (B.updateCol j rR).det := by
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using congr_fun hcr j
  have hnum : |(B.updateCol j rR).det| ≤ (d.factorial : ℝ) * (U : ℝ) ^ d := by
    have hbd := abs_det_le_factorial_mul_pow (B.updateCol j rR) (U := (U : ℝ)) (by positivity)
      (fun i l ↦ by
        by_cases hlj : l = j
        · subst hlj
          simp only [Matrix.updateCol_self, rR, rZ]
          exact_mod_cast hrhsZ_bd (s_of i)
        · rw [Matrix.updateCol_ne hlj, hB_apply]
          exact_mod_cast hrowZ_bd (s_of i) l)
    simpa [Fintype.card_fin] using hbd
  calc x j ≤ |x j| := le_abs_self _
    _ ≤ |B.det| * |x j| := le_mul_of_one_le_left (abs_nonneg _) hdet1
    _ = |B.det * x j| := (abs_mul _ _).symm
    _ = |(B.updateCol j rR).det| := by rw [hj_eq]
    _ ≤ (d.factorial : ℝ) * (U : ℝ) ^ d := hnum
    _ ≤ cramerBound d U := factorial_mul_pow_le_cramerBound (Nat.le_succ d) hU

/-! ### Lemma `lem:tight-constraint` (Kaplan et al. Lemma 36, `main.tex:1122-1141`) -/

/-- Free-variable version of Lemma `lem:tight-constraint`: if an integer system
`A₁ x ≤ b₁, A₂ x = b₂ + η₂` (entries `≤ U`, `|η₂ i| ≤ zeroMarginEta d U`) is feasible, then
`A₁ x ≤ b₁, A₂ x = b₂` is feasible. -/
theorem tight_constraint_lemma_free {m₁ m₂ d U : ℕ} (hU : 1 ≤ U)
    (A₁ : Matrix (Fin m₁) (Fin d) ℤ) (b₁ : Fin m₁ → ℤ)
    (A₂ : Matrix (Fin m₂) (Fin d) ℤ) (b₂ : Fin m₂ → ℤ)
    (hA₁ : ∀ i j, |A₁ i j| ≤ (U : ℤ)) (hb₁ : ∀ i, |b₁ i| ≤ (U : ℤ))
    (hA₂ : ∀ i j, |A₂ i j| ≤ (U : ℤ)) (hb₂ : ∀ i, |b₂ i| ≤ (U : ℤ))
    (η₂ : Fin m₂ → ℝ) (hη₂ : ∀ i, |η₂ i| ≤ zeroMarginEta d U)
    (hfeas : ∃ x : Fin d → ℝ,
      (A₁.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b₁ i : ℝ)) ∧
      (A₂.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b₂ i : ℝ)) + η₂) :
    ∃ x : Fin d → ℝ,
      (A₁.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b₁ i : ℝ)) ∧
      (A₂.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b₂ i : ℝ)) := by
  classical
  -- Rewrite `A₁ x ≤ b₁ ∧ A₂ x = b₂` as `M *ᵥ x ≤ r` with `M = [A₁; A₂; -A₂]`, `r = [b₁; b₂; -b₂]`
  let ι := Fin m₁ ⊕ Fin m₂ ⊕ Fin m₂
  let Mz : Matrix ι (Fin d) ℤ := Matrix.of fun s j ↦
    match s with
    | Sum.inl i => A₁ i j
    | Sum.inr (Sum.inl i) => A₂ i j
    | Sum.inr (Sum.inr i) => -A₂ i j
  let rz : ι → ℤ := fun s ↦
    match s with
    | Sum.inl i => b₁ i
    | Sum.inr (Sum.inl i) => b₂ i
    | Sum.inr (Sum.inr i) => -b₂ i
  let M : Matrix ι (Fin d) ℝ := Mz.map ((↑) : ℤ → ℝ)
  let r : ι → ℝ := fun s ↦ (rz s : ℝ)
  have hM_apply : ∀ s j, M s j = (Mz s j : ℝ) := fun _ _ ↦ rfl
  have hMz_bd : ∀ s j, |Mz s j| ≤ (U : ℤ) := by
    rintro (i | i | i) j
    · exact hA₁ i j
    · exact hA₂ i j
    · simpa [Mz] using hA₂ i j
  have hrz_bd : ∀ s, |rz s| ≤ (U : ℤ) := by
    rintro (i | i | i)
    · exact hb₁ i
    · exact hb₂ i
    · simpa [rz] using hb₂ i
  by_contra hnot
  have hnot_le : ¬ ∃ x : Fin d → ℝ, M *ᵥ x ≤ r := by
    rintro ⟨x, hx⟩
    apply hnot
    refine ⟨x, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have h1 := hx (Sum.inl i)
      simpa [Matrix.mulVec, dotProduct, hM_apply, Mz, r, rz] using h1
    · have h1 : ((A₂.map ((↑) : ℤ → ℝ)) *ᵥ x) i ≤ (b₂ i : ℝ) := by
        simpa [Matrix.mulVec, dotProduct, hM_apply, Mz, r, rz] using hx (Sum.inr (Sum.inl i))
      have h2 : -((A₂.map ((↑) : ℤ → ℝ)) *ᵥ x) i ≤ -(b₂ i : ℝ) := by
        have hraw := hx (Sum.inr (Sum.inr i))
        simp only [Matrix.mulVec, dotProduct, hM_apply, Mz, r, rz, Matrix.of_apply, Int.cast_neg,
          neg_mul, Finset.sum_neg_distrib] at hraw
        simpa [Matrix.mulVec, dotProduct] using hraw
      linarith
  -- Apply CslibFrontier's Farkas Lemma!
  obtain ⟨y0, hy0_nn, hy0_mul, hy0_dot⟩ := (Matrix.not_exists_mulVec_le_iff M r).mp hnot_le
  -- Normalize `y0` so that `(-r) ⬝ᵥ y = 1`
  have hneg_pos : 0 < -(y0 ⬝ᵥ r) := by linarith
  let y1 : ι → ℝ := (-(y0 ⬝ᵥ r))⁻¹ • y0
  -- Form the `(d + 1) × |ι|` dual constraint matrix `D *ᵥ y = e_last`
  let Dz : Matrix (Fin (d + 1)) ι ℤ := Matrix.of fun k s ↦
    Fin.lastCases (-rz s) (fun j ↦ Mz s j) k
  let D : Matrix (Fin (d + 1)) ι ℝ := Dz.map ((↑) : ℤ → ℝ)
  have hD_apply : ∀ k s, D k s = (Dz k s : ℝ) := fun _ _ ↦ rfl
  let eLast : Fin (d + 1) → ℝ := fun k ↦ if k = Fin.last d then 1 else 0
  have hDz_bd : ∀ k s, |Dz k s| ≤ (U : ℤ) := by
    intro k s
    refine Fin.lastCases ?_ ?_ k
    · simpa [Dz] using hrz_bd s
    · intro j; simpa [Dz] using hMz_bd s j
  have hD_y1 : D *ᵥ y1 = eLast := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · change ∑ s : ι, D (Fin.last d) s * y1 s = if Fin.last d = Fin.last d then 1 else 0
      simp only [hD_apply, Dz, Matrix.of_apply, Fin.lastCases_last, Int.cast_neg, neg_mul,
        Finset.sum_neg_distrib, ↓reduceIte, y1, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ s : ι, (rz s : ℝ) * ((-(y0 ⬝ᵥ r))⁻¹ * y0 s)) =
          (-(y0 ⬝ᵥ r))⁻¹ * (y0 ⬝ᵥ r) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [r]; ring
      rw [hsum, ← mul_neg, inv_mul_cancel₀ hneg_pos.ne']
    · intro j
      change ∑ s : ι, D j.castSucc s * y1 s = if j.castSucc = Fin.last d then 1 else 0
      simp only [hD_apply, Dz, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.castSucc_ne_last, ↓reduceIte, y1, Pi.smul_apply, smul_eq_mul]
      have h0 := congr_fun hy0_mul j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h0
      have hsum : (∑ s : ι, (Mz s j : ℝ) * ((-(y0 ⬝ᵥ r))⁻¹ * y0 s)) =
          (-(y0 ⬝ᵥ r))⁻¹ * (∑ s : ι, y0 s * M s j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hM_apply]; ring
      rw [hsum, h0, mul_zero]
  have hy1_nn : 0 ≤ y1 := fun s ↦ mul_nonneg (inv_nonneg.mpr hneg_pos.le) (hy0_nn s)
  -- Extract a basic feasible dual vector `y` with Cramer bounds
  obtain ⟨y, S, e, hS, hy_nn, hDy, hsub_det, hcr⟩ :=
    exists_cramer_nonneg_solution D eLast ⟨y1, hy1_nn, hD_y1⟩
  set Bz := Dz.submatrix e Subtype.val
  set B := D.submatrix e Subtype.val
  have hB_eq : B = Bz.map ((↑) : ℤ → ℝ) := rfl
  have hdet_ge1 : (1 : ℝ) ≤ |B.det| := one_le_abs_det_int Bz (hB_eq ▸ hsub_det)
  have hcard_le : Fintype.card S ≤ d + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  -- Scale by `|B.det| ≥ 1` to obtain the bounded dual certificate `z`
  let z : ι → ℝ := |B.det| • y
  have hz_nn : 0 ≤ z := fun s ↦ mul_nonneg (abs_nonneg _) (hy_nn s)
  have hz_mul : z ᵥ* M = 0 := by
    ext j
    have hDyj := congr_fun hDy j.castSucc
    simp only [Matrix.mulVec, dotProduct, hD_apply, Dz, Matrix.of_apply, Fin.lastCases_castSucc,
      eLast, Fin.castSucc_ne_last, ↓reduceIte] at hDyj
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, z, Pi.smul_apply, smul_eq_mul, hM_apply]
    calc ∑ s : ι, |B.det| * y s * (Mz s j : ℝ)
        = |B.det| * ∑ s : ι, (Mz s j : ℝ) * y s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = |B.det| * 0 := by rw [hDyj]
      _ = 0 := mul_zero _
  have hz_dot : z ⬝ᵥ r ≤ -1 := by
    have hDyl := congr_fun hDy (Fin.last d)
    simp only [Matrix.mulVec, dotProduct, hD_apply, Dz, Matrix.of_apply, Fin.lastCases_last,
      Int.cast_neg, neg_mul, Finset.sum_neg_distrib, eLast, ↓reduceIte] at hDyl
    have hyr : y ⬝ᵥ r = -1 := by
      have : -(y ⬝ᵥ r) = 1 := by
        simpa [dotProduct, r, mul_comm] using hDyl
      linarith
    have hzr : z ⬝ᵥ r = -|B.det| := by
      rw [smul_dotProduct, smul_eq_mul, hyr, mul_neg_one]
    linarith
  have hz_entry_bd : ∀ s : S, z s.1 ≤ cramerBound d U := by
    intro s
    have hnum : |(B.updateCol s (fun i ↦ eLast (e i))).det| ≤
        ((Fintype.card S).factorial : ℝ) * (U : ℝ) ^ Fintype.card S := by
      refine abs_det_le_factorial_mul_pow _ (U := (U : ℝ)) (by positivity) fun i l ↦ ?_
      by_cases hls : l = s
      · subst hls
        simp only [Matrix.updateCol_self, eLast]
        split_ifs
        · simp only [abs_one, Nat.one_le_cast]; exact hU
        · simp
      · rw [Matrix.updateCol_ne hls]
        change |D (e i) l.1| ≤ (U : ℝ)
        rw [hD_apply]
        exact_mod_cast hDz_bd (e i) l.1
    calc z s.1 = |B.det| * y s.1 := rfl
      _ = |B.det| * |y s.1| := by rw [abs_of_nonneg (hy_nn s.1)]
      _ = |B.det * y s.1| := (abs_mul _ _).symm
      _ = |(B.updateCol s (fun i ↦ eLast (e i))).det| := by rw [hcr s]
      _ ≤ ((Fintype.card S).factorial : ℝ) * (U : ℝ) ^ Fintype.card S := hnum
      _ ≤ cramerBound d U := factorial_mul_pow_le_cramerBound hcard_le hU
  have hz_sum_bd : ∑ s : ι, z s ≤ ((d : ℝ) + 1) * cramerBound d U := by
    calc ∑ s : ι, z s
        = ∑ s ∈ S, z s := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
          have h0 : y s = 0 := by
            by_contra hne
            exact hs ((hS s).mpr hne)
          simp [z, h0]
      _ = ∑ s : S, z s.1 := by
          refine Finset.sum_bij (fun s hs ↦ ⟨s, hs⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨s, hs⟩ _ ↦ ⟨s, hs, rfl⟩)
            (fun _ _ ↦ rfl)
      _ ≤ ∑ _s : S, cramerBound d U := Finset.sum_le_sum fun s _ ↦ hz_entry_bd s
      _ = (Fintype.card S : ℝ) * cramerBound d U := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * cramerBound d U := by
          refine mul_le_mul_of_nonneg_right ?_ (cramerBound_pos hU).le
          exact_mod_cast hcard_le
  -- Now contradict feasibility of the perturbed system `A₁ x ≤ b₁, A₂ x = b₂ + η₂`
  obtain ⟨x, hx1, hx2⟩ := hfeas
  have hpert : ∀ s : ι, (M *ᵥ x) s ≤ r s + zeroMarginEta d U := by
    rintro (i | i | i)
    · have h1 : (M *ᵥ x) (Sum.inl i) ≤ r (Sum.inl i) := by
        simpa [Matrix.mulVec, dotProduct, hM_apply, Mz, r, rz] using hx1 i
      linarith [zeroMarginEta_pos (d := d) hU]
    · have h2 : (M *ᵥ x) (Sum.inr (Sum.inl i)) = (b₂ i : ℝ) + η₂ i := by
        simpa [Matrix.mulVec, dotProduct, hM_apply, Mz] using congr_fun hx2 i
      rw [h2]
      have := (abs_le.mp (hη₂ i)).2
      dsimp only [r, rz]; linarith
    · have h2 : (M *ᵥ x) (Sum.inr (Sum.inr i)) = -((b₂ i : ℝ) + η₂ i) := by
        have hx2i := congr_fun hx2 i
        have hneg : (M *ᵥ x) (Sum.inr (Sum.inr i)) = -((A₂.map ((↑) : ℤ → ℝ)) *ᵥ x) i := by
          simp only [Matrix.mulVec, dotProduct, hM_apply, Mz, Matrix.of_apply, Int.cast_neg,
            neg_mul, Finset.sum_neg_distrib, Matrix.map_apply]
        rw [hneg, hx2i, Pi.add_apply]
      rw [h2]
      have := (abs_le.mp (hη₂ i)).1
      dsimp only [r, rz]; push_cast; linarith
  have hzero : 0 = z ⬝ᵥ (M *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, hz_mul, zero_dotProduct]
  have hle_contra : z ⬝ᵥ (M *ᵥ x) ≤ -1 / 2 := by
    calc z ⬝ᵥ (M *ᵥ x)
        = ∑ s : ι, z s * (M *ᵥ x) s := rfl
      _ ≤ ∑ s : ι, z s * (r s + zeroMarginEta d U) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpert s) (hz_nn s)
      _ = z ⬝ᵥ r + (∑ s : ι, z s) * zeroMarginEta d U := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, dotProduct]
      _ ≤ -1 + (((d : ℝ) + 1) * cramerBound d U) * zeroMarginEta d U := by
          refine add_le_add hz_dot (mul_le_mul_of_nonneg_right hz_sum_bd
            (zeroMarginEta_pos hU).le)
      _ = -1 / 2 := by
          unfold zeroMarginEta
          have hcb : cramerBound d U ≠ 0 := (cramerBound_pos hU).ne'
          have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
          field_simp; ring
  linarith

/-- **Lemma `lem:tight-constraint`** (Lemma 36 of Kaplan et al., `main.tex:1122-1141`):
for integer matrices `A₁, A₂` and integer vectors `b₁, b₂` with entries bounded by `U ≥ 1` in
absolute value, and `0 ≤ η₂ i ≤ 1 / (2 (d + 1) ((d + 1) U)^{d + 1})`, if
`{A₁ x ≤ b₁, A₂ x = b₂ + η₂, x ≥ 0}` is feasible, then `{A₁ x ≤ b₁, A₂ x = b₂, x ≥ 0}` is
feasible. -/
theorem tight_constraint_lemma {m₁ m₂ d U : ℕ} (hU : 1 ≤ U)
    (A₁ : Matrix (Fin m₁) (Fin d) ℤ) (b₁ : Fin m₁ → ℤ)
    (A₂ : Matrix (Fin m₂) (Fin d) ℤ) (b₂ : Fin m₂ → ℤ)
    (hA₁ : ∀ i j, |A₁ i j| ≤ (U : ℤ)) (hb₁ : ∀ i, |b₁ i| ≤ (U : ℤ))
    (hA₂ : ∀ i j, |A₂ i j| ≤ (U : ℤ)) (hb₂ : ∀ i, |b₂ i| ≤ (U : ℤ))
    (η₂ : Fin m₂ → ℝ) (hη₂_nn : ∀ i, 0 ≤ η₂ i)
    (hη₂_ub : ∀ i, η₂ i ≤ zeroMarginEta d U)
    (hfeas : ∃ x : Fin d → ℝ, 0 ≤ x ∧
      (A₁.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b₁ i : ℝ)) ∧
      (A₂.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b₂ i : ℝ)) + η₂) :
    ∃ x : Fin d → ℝ, 0 ≤ x ∧
      (A₁.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b₁ i : ℝ)) ∧
      (A₂.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b₂ i : ℝ)) := by
  let A₁' : Matrix (Fin (m₁ + d)) (Fin d) ℤ := Matrix.of fun i j ↦
    if h : i.1 < m₁ then A₁ ⟨i.1, h⟩ j else if i.1 - m₁ = j.1 then -1 else 0
  let b₁' : Fin (m₁ + d) → ℤ := fun i ↦
    if h : i.1 < m₁ then b₁ ⟨i.1, h⟩ else 0
  have hA₁'_map : ∀ i j, (A₁'.map ((↑) : ℤ → ℝ)) i j = (A₁' i j : ℝ) := fun _ _ ↦ rfl
  have hA₁' : ∀ i j, |A₁' i j| ≤ (U : ℤ) := by
    intro i j; dsimp only [A₁', Matrix.of_apply]; split_ifs with h1 h2
    · exact hA₁ ⟨i.1, h1⟩ j
    · simp; omega
    · simp
  have hb₁' : ∀ i, |b₁' i| ≤ (U : ℤ) := by
    intro i; dsimp only [b₁']; split_ifs with h1
    · exact hb₁ ⟨i.1, h1⟩
    · simp
  have hη₂_abs : ∀ i, |η₂ i| ≤ zeroMarginEta d U := fun i ↦ by
    rw [abs_of_nonneg (hη₂_nn i)]; exact hη₂_ub i
  obtain ⟨x, hx0, hx1, hx2⟩ := hfeas
  have hfeas' : ∃ x : Fin d → ℝ,
      (A₁'.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b₁' i : ℝ)) ∧
      (A₂.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b₂ i : ℝ)) + η₂ := by
    refine ⟨x, fun i ↦ ?_, hx2⟩
    by_cases h : i.1 < m₁
    · simpa [Matrix.mulVec, dotProduct, hA₁'_map, A₁', b₁', h] using hx1 ⟨i.1, h⟩
    · have hlt : i.1 - m₁ < d := by omega
      let r : Fin d := ⟨i.1 - m₁, hlt⟩
      have hsum : ((A₁'.map ((↑) : ℤ → ℝ)) *ᵥ x) i = -x r := by
        simp only [Matrix.mulVec, dotProduct, hA₁'_map, A₁', Matrix.of_apply, h, ↓reduceDIte]
        have hcond : ∀ j : Fin d, (if i.1 - m₁ = j.1 then (-1 : ℤ) else 0) =
            if r = j then -1 else 0 := fun j ↦ by
          by_cases heq : r = j
          · subst heq; simp [r]
          · have hne : i.1 - m₁ ≠ j.1 := fun h1 ↦ heq (Fin.ext h1)
            simp [heq, hne]
        simp_rw [hcond]
        simp [Int.cast_ite, ite_mul, Finset.sum_ite_eq]
      rw [hsum]
      simp only [b₁', h, ↓reduceDIte, Int.cast_zero]
      have hxr : 0 ≤ x r := hx0 r
      linarith
  obtain ⟨x', hx'1, hx'2⟩ := tight_constraint_lemma_free hU A₁' b₁' A₂ b₂ hA₁' hb₁' hA₂ hb₂
    η₂ hη₂_abs hfeas'
  refine ⟨x', fun r ↦ ?_, fun i ↦ ?_, hx'2⟩
  · let i : Fin (m₁ + d) := ⟨m₁ + r.1, by omega⟩
    have hnot : ¬ i.1 < m₁ := by dsimp only [i]; omega
    have hle := hx'1 i
    have hsum : ((A₁'.map ((↑) : ℤ → ℝ)) *ᵥ x') i = -x' r := by
      simp only [Matrix.mulVec, dotProduct, hA₁'_map, A₁', Matrix.of_apply, hnot, ↓reduceDIte]
      have hcond : ∀ j : Fin d, (if i.1 - m₁ = j.1 then (-1 : ℤ) else 0) =
          if r = j then -1 else 0 := fun j ↦ by
        have hsub : i.1 - m₁ = r.1 := by dsimp only [i]; omega
        rw [hsub]
        by_cases heq : r = j
        · subst heq; simp
        · have hne : r.1 ≠ j.1 := fun h1 ↦ heq (Fin.ext h1)
          simp [heq, hne]
      simp_rw [hcond]
      simp [Int.cast_ite, ite_mul, Finset.sum_ite_eq]
    rw [hsum] at hle
    simp only [b₁', hnot, ↓reduceDIte, Int.cast_zero] at hle
    change 0 ≤ x' r
    linarith
  · let i' : Fin (m₁ + d) := ⟨i.1, by omega⟩
    have hlt : i'.1 < m₁ := i.2
    simpa [Matrix.mulVec, dotProduct, hA₁'_map, A₁', b₁', i', hlt] using hx'1 i'

/-! ### Integer-Bounded Rows, Subspaces, and Algorithm 3 Helper Wrapper -/

/-- A real constraint `(a, b)` in `ℝᵈ × ℝ` has integer entries bounded by `U` in absolute value. -/
@[expose] def IsIntBoundedRow {d : ℕ} (U : ℕ) (ab : EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  ∃ (aZ : Fin d → ℤ) (bZ : ℤ),
    (∀ j, ab.1.ofLp j = (aZ j : ℝ)) ∧ ab.2 = (bZ : ℝ) ∧
    (∀ j, |aZ j| ≤ (U : ℤ)) ∧ |bZ| ≤ (U : ℤ)

/-- A homogeneous vector `v ∈ ℝᵈ⁺¹` has integer coordinates bounded by `U` in absolute value. -/
@[expose] def IsIntBoundedHomVec {d : ℕ} (U : ℕ) (v : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
  ∃ vZ : Fin (d + 1) → ℤ, (∀ i, v.ofLp i = (vZ i : ℝ)) ∧ ∀ i, |vZ i| ≤ (U : ℤ)

/-- `eqToHomVec ab` is integer-bounded by `U` whenever `ab` is integer-bounded by `U`. -/
theorem isIntBoundedHomVec_eqToHomVec {d U : ℕ} {ab : EuclideanSpace ℝ (Fin d) × ℝ}
    (h : IsIntBoundedRow U ab) : IsIntBoundedHomVec U (eqToHomVec ab) := by
  obtain ⟨aZ, bZ, ha, hb, haU, hbU⟩ := h
  refine ⟨Fin.snoc (fun j ↦ -aZ j) bZ, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.lastCases ?_ ?_ i
    · rw [eqToHomVec_eq_homogenizeRow, homogenizeRow_ofLp_last, Fin.snoc_last, hb]
    · intro j
      rw [eqToHomVec_eq_homogenizeRow, homogenizeRow_ofLp_castSucc, Fin.snoc_castSucc, ha j]
      simp
  · refine Fin.lastCases ?_ ?_ i
    · simpa using hbU
    · intro j; simpa using haU j

/-- Every row of `intLPToGeneralLP P` is integer-bounded by `U` if `P` has entries `≤ U`. -/
theorem isIntBoundedRow_of_intLP {d U : ℕ} {P : IntLP d}
    (hU : ∀ ab ∈ P, (∀ j, |ab.1 j| ≤ (U : ℤ)) ∧ |ab.2| ≤ (U : ℤ))
    {ab : EuclideanSpace ℝ (Fin d) × ℝ} (hab : ab ∈ intLPToGeneralLP P) :
    IsIntBoundedRow U ab := by
  rw [intLPToGeneralLP_eq_map, List.mem_map] at hab
  obtain ⟨⟨aZ, bZ⟩, hmem, rfl⟩ := hab
  obtain ⟨ha, hb⟩ := hU (aZ, bZ) hmem
  exact ⟨aZ, bZ, fun j ↦ intVecToEuclidean_ofLp aZ j, rfl, ha, hb⟩

/-- A subspace `W ≤ ℝᵈ⁺¹` is spanned by integer-bounded homogeneous normal vectors (`≤ U`). -/
@[expose] def IsIntSpanSubspace {d : ℕ} (U : ℕ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) : Prop :=
  ∃ T : Set (EuclideanSpace ℝ (Fin (d + 1))),
    W = Submodule.span ℝ T ∧ ∀ v ∈ T, IsIntBoundedHomVec U v

/-- `⊥` is an integer-spanned subspace. -/
theorem isIntSpanSubspace_bot {d U : ℕ} :
    IsIntSpanSubspace U (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :=
  ⟨∅, by simp, fun _ h ↦ False.elim h⟩

/-- `IsIntSpanSubspace` is closed under subspace join `⊔`. -/
theorem IsIntSpanSubspace.sup {d U : ℕ}
    {W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    (h₁ : IsIntSpanSubspace U W₁) (h₂ : IsIntSpanSubspace U W₂) :
    IsIntSpanSubspace U (W₁ ⊔ W₂) := by
  obtain ⟨T₁, rfl, hT₁⟩ := h₁
  obtain ⟨T₂, rfl, hT₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, (Submodule.span_union T₁ T₂).symm, ?_⟩
  rintro v (hv | hv)
  · exact hT₁ v hv
  · exact hT₂ v hv

/-- Public coordinate equation `x_j = 0` spans an integer-bounded subspace for `1 ≤ U`. -/
theorem isIntSpanSubspace_coord_zero {d U : ℕ} (hU : 1 ≤ U) (j : Fin d) :
    IsIntSpanSubspace U (Submodule.span ℝ {eqToHomVec (EuclideanSpace.single j (1 : ℝ), 0)}) := by
  refine ⟨{eqToHomVec (EuclideanSpace.single j (1 : ℝ), 0)}, rfl, ?_⟩
  rintro _ rfl
  refine isIntBoundedHomVec_eqToHomVec ⟨fun r ↦ if r = j then 1 else 0, 0, fun r ↦ ?_, by simp,
    fun r ↦ by
      dsimp only
      split_ifs
      · norm_num; exact_mod_cast hU
      · simp,
    by simp⟩
  simp only [EuclideanSpace.single, PiLp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Extract an integer-bounded basis matrix `(A', b')` for any `IsIntSpanSubspace U W`, together
with an invertible change-of-basis matrix `M` relating `Module.finBasis ℝ W` to `(A', b')`. -/
theorem exists_int_basis_of_isIntSpanSubspace {d U : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))} (hW : IsIntSpanSubspace U W) :
    ∃ (A' : Matrix (Fin (Module.finrank ℝ W)) (Fin d) ℤ)
      (b' : Fin (Module.finrank ℝ W) → ℤ)
      (M : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ),
      M.det ≠ 0 ∧
      (∀ i j, |A' i j| ≤ (U : ℤ)) ∧ (∀ i, |b' i| ≤ (U : ℤ)) ∧
      (∀ i : Fin (Module.finrank ℝ W), ∀ j : Fin d,
        -((Module.finBasis ℝ W i : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc) =
          ∑ l, M i l * (A' l j : ℝ)) ∧
      (∀ i : Fin (Module.finrank ℝ W),
        (Module.finBasis ℝ W i : EuclideanSpace ℝ (Fin (d + 1))).ofLp (Fin.last d) =
          ∑ l, M i l * (b' l : ℝ)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        (∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0) ↔
          (A'.map ((↑) : ℤ → ℝ)) *ᵥ x.ofLp = fun i ↦ (b' i : ℝ)) := by
  classical
  obtain ⟨T, hWT, hTU⟩ := hW
  set k := Module.finrank ℝ W
  have hle : k ≤ Module.finrank ℝ (Submodule.span ℝ T) := by rw [← hWT]
  obtain ⟨v, hv_li, hv_mem⟩ :=
    (Submodule.le_finrank_span_iff_exists_linearIndependent (𝕜 := ℝ)).mp hle
  have hv_inW : ∀ i : Fin k, v i ∈ W := fun i ↦ by
    rw [hWT]; exact Submodule.subset_span (hv_mem i)
  let vW : Fin k → W := fun i ↦ ⟨v i, hv_inW i⟩
  have hvW_li : LinearIndependent ℝ vW := by
    refine LinearIndependent.of_comp W.subtype ?_
    exact hv_li
  have hvW_span : Submodule.span ℝ (Set.range vW) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hvW_li, Fintype.card_fin]
  let b0 : Module.Basis (Fin k) ℝ W := Module.Basis.mk hvW_li hvW_span.ge
  let b1 : Module.Basis (Fin k) ℝ W := Module.finBasis ℝ W
  -- Integer representation of `v i`
  choose vZ hvZ_eq hvZ_bd using fun i ↦ hTU (v i) (hv_mem i)
  let A' : Matrix (Fin k) (Fin d) ℤ := Matrix.of fun i j ↦ -vZ i j.castSucc
  let b' : Fin k → ℤ := fun i ↦ vZ i (Fin.last d)
  have hA'_map : ∀ i j, (A'.map ((↑) : ℤ → ℝ)) i j = -(vZ i j.castSucc : ℝ) := fun i j ↦ by
    change ((-vZ i j.castSucc : ℤ) : ℝ) = -(vZ i j.castSucc : ℝ); simp
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i l ↦ b0.repr (b1 i) l
  let MInv : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i l ↦ b1.repr (b0 i) l
  have hM_inv : M * MInv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, M, MInv, Matrix.of_apply]
    have hsum_apply : ∀ (s : Finset (Fin k)) (f : Fin k → Fin k →₀ ℝ),
        (∑ l ∈ s, f l) j = ∑ l ∈ s, f l j := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha _ => simp
    have h1 := congr_arg (fun z ↦ b1.repr z j) (b0.sum_repr (b1 i))
    rw [map_sum, hsum_apply] at h1
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply] at h1
    rw [← h1]
  have hM_det : M.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hM_inv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨A', b', M, hM_det, fun i j ↦ by simpa [A'] using hvZ_bd i j.castSucc,
    fun i ↦ hvZ_bd i (Fin.last d), fun i j ↦ ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · have hrep := (b0.sum_repr (b1 i)).symm
    have hval := congrArg (fun z : W ↦ (z : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc) hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [hval, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbl : (b0 l : EuclideanSpace ℝ (Fin (d + 1))) = v l := by simp [b0, vW]
    rw [hbl, hvZ_eq l j.castSucc]
    simp [M, A']
  · have hrep := (b0.sum_repr (b1 i)).symm
    have hval := congrArg
      (fun z : W ↦ (z : EuclideanSpace ℝ (Fin (d + 1))).ofLp (Fin.last d)) hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbl : (b0 l : EuclideanSpace ℝ (Fin (d + 1))) = v l := by simp [b0, vW]
    rw [hbl, hvZ_eq l (Fin.last d)]
    simp [M, b']
  · constructor
    · intro horth
      ext i
      have hi := horth (v i) (hv_inW i)
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc] at hi
      simp only [homogenizePoint_ofLp_castSucc, homogenizePoint_ofLp_last,
        RCLike.inner_apply, conj_trivial] at hi
      simp only [Matrix.mulVec, dotProduct, hA'_map, b', neg_mul, Finset.sum_neg_distrib]
      have hsum : ∑ j : Fin d, (vZ i j.castSucc : ℝ) * x.ofLp j =
          ∑ j : Fin d, x.ofLp j * (v i).ofLp j.castSucc :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hvZ_eq i j.castSucc, mul_comm]
      rw [hsum, ← hvZ_eq i (Fin.last d)]
      linarith
    · intro heq w hw
      have hw_rep := (b0.sum_repr ⟨w, hw⟩).symm
      have hw_val : w = ∑ i : Fin k, b0.repr ⟨w, hw⟩ i • v i := by
        have := congrArg Subtype.val hw_rep
        simpa [b0, vW] using this
      rw [hw_val, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left]
      have hi := congr_fun heq i
      simp only [Matrix.mulVec, dotProduct, hA'_map, b', neg_mul, Finset.sum_neg_distrib] at hi
      have hinner : ⟪v i, homogenizePoint x⟫ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
        simp only [homogenizePoint_ofLp_castSucc, homogenizePoint_ofLp_last,
          RCLike.inner_apply, conj_trivial, hvZ_eq]
        have hsum : ∑ j : Fin d, x.ofLp j * (vZ i j.castSucc : ℝ) =
            ∑ j : Fin d, (vZ i j.castSucc : ℝ) * x.ofLp j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        linarith
      rw [hinner, mul_zero]

/-- `GeneralLP` + `Submodule` wrapper of the Cramer vertex bound. -/
theorem exists_bounded_solution_generalLP {d U : ℕ} (hU : 1 ≤ U)
    (P : GeneralLP d) (hP : ∀ ab ∈ P, IsIntBoundedRow U ab)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (hW : IsIntSpanSubspace U W)
    (hfeas : ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x.ofLp j) ∧ (∀ ab ∈ P, ⟪ab.1, x⟫ ≤ ab.2) ∧
      (∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0)) :
    ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x.ofLp j) ∧ (∀ j, x.ofLp j ≤ cramerBound d U) ∧
      (∀ ab ∈ P, ⟪ab.1, x⟫ ≤ ab.2) ∧
      (∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0) := by
  classical
  obtain ⟨A', b', _, _, hA'U, hb'U, _, _, hWeq⟩ := exists_int_basis_of_isIntSpanSubspace hW
  choose aZ bZ haZ hbZ haZU hbZU using fun i : Fin P.length ↦ hP (P.get i) (List.get_mem P i)
  let A : Matrix (Fin P.length) (Fin d) ℤ := Matrix.of fun i j ↦ aZ i j
  let b : Fin P.length → ℤ := fun i ↦ bZ i
  have hA_map : ∀ i j, (A.map ((↑) : ℤ → ℝ)) i j = (aZ i j : ℝ) := fun _ _ ↦ rfl
  have hinner_eq : ∀ (i : Fin P.length) (x : EuclideanSpace ℝ (Fin d)),
      ⟪(P.get i).1, x⟫ = ((A.map ((↑) : ℤ → ℝ)) *ᵥ x.ofLp) i := fun i x ↦ by
    rw [PiLp.inner_apply]
    simp only [Matrix.mulVec, dotProduct, hA_map, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [haZ i j, mul_comm]
  obtain ⟨x0, hx0_nn, hx0_P, hx0_W⟩ := hfeas
  have hsys : ∃ x : Fin d → ℝ, 0 ≤ x ∧
      (A.map ((↑) : ℤ → ℝ)) *ᵥ x ≤ (fun i ↦ (b i : ℝ)) ∧
      (A'.map ((↑) : ℤ → ℝ)) *ᵥ x = (fun i ↦ (b' i : ℝ)) := by
    refine ⟨x0.ofLp, hx0_nn, fun i ↦ ?_, (hWeq x0).mp hx0_W⟩
    change ((A.map ((↑) : ℤ → ℝ)) *ᵥ x0.ofLp) i ≤ (bZ i : ℝ)
    rw [← hinner_eq i x0, ← hbZ i]
    exact hx0_P (P.get i) (List.get_mem P i)
  obtain ⟨xv, hxv_nn, hxv_A, hxv_C, hxv_bd⟩ :=
    exists_bounded_solution_of_int_system hU A b A' b' haZU hbZU hA'U hb'U hsys
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 xv
  refine ⟨x, hxv_nn, hxv_bd, fun ab hab ↦ ?_, (hWeq x).mpr hxv_C⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hab
  rw [hinner_eq i x, hbZ i]
  exact hxv_A i

/-- `GeneralLP` + `Submodule` wrapper of Lemma `lem:tight-constraint` for Algorithm 3:
handles private inequalities `P₁`, nearly-tight constraints `P₂`, existing equality subspace `W`,
and relaxed nonnegativity `x_j ≥ -η`, yielding a genuine nonnegative solution `x* ≥ 0` that also
zeros every coordinate with `x_j < 0`. -/
theorem tight_constraint_generalLP {d U : ℕ} (hU : 1 ≤ U)
    (P₁ P₂ : GeneralLP d)
    (hP₁ : ∀ ab ∈ P₁, IsIntBoundedRow U ab)
    (hP₂ : ∀ ab ∈ P₂, IsIntBoundedRow U ab)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (hW : IsIntSpanSubspace U W)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx₁ : ∀ ab ∈ P₁, ⟪ab.1, x⟫ ≤ ab.2)
    (hx₂ : ∀ ab ∈ P₂, ab.2 ≤ ⟪ab.1, x⟫ ∧ ⟪ab.1, x⟫ ≤ ab.2 + zeroMarginEta d U)
    (hxW : ∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0)
    (hx_neg : ∀ j : Fin d, -zeroMarginEta d U ≤ x.ofLp j) :
    ∃ x' : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x'.ofLp j) ∧
      (∀ j, x.ofLp j < 0 → x'.ofLp j = 0) ∧
      (∀ ab ∈ P₁, ⟪ab.1, x'⟫ ≤ ab.2) ∧
      (∀ ab ∈ P₂, ⟪ab.1, x'⟫ = ab.2) ∧
      (∀ w ∈ W, ⟪w, homogenizePoint x'⟫ = 0) := by
  classical
  set k := Module.finrank ℝ W
  obtain ⟨A', b', _, _, hA'U, hb'U, _, _, hWeq⟩ := exists_int_basis_of_isIntSpanSubspace hW
  choose a1Z b1Z ha1 hb1 ha1U hb1U using fun i : Fin P₁.length ↦ hP₁ (P₁.get i) (List.get_mem P₁ i)
  choose a2Z b2Z ha2 hb2 ha2U hb2U using fun i : Fin P₂.length ↦ hP₂ (P₂.get i) (List.get_mem P₂ i)
  -- Stack `A₁_full = [P₁; (-e_j for x_j ≥ 0)]` and `A₂_full = [P₂; A'; (-e_j for x_j < 0)]`
  let negIdx := (Finset.univ.filter fun j : Fin d ↦ x.ofLp j < 0).toList
  let posIdx := (Finset.univ.filter fun j : Fin d ↦ 0 ≤ x.ofLp j).toList
  let A₁ : Matrix (Fin (P₁.length + posIdx.length)) (Fin d) ℤ := Matrix.of fun i j ↦
    if h : i.1 < P₁.length then a1Z ⟨i.1, h⟩ j
    else if posIdx.get ⟨i.1 - P₁.length, by omega⟩ = j then -1 else 0
  let b₁ : Fin (P₁.length + posIdx.length) → ℤ := fun i ↦
    if h : i.1 < P₁.length then b1Z ⟨i.1, h⟩ else 0
  let A₂ : Matrix (Fin (P₂.length + k + negIdx.length)) (Fin d) ℤ := Matrix.of fun i j ↦
    if h1 : i.1 < P₂.length then a2Z ⟨i.1, h1⟩ j
    else if h2 : i.1 < P₂.length + k then A' ⟨i.1 - P₂.length, by omega⟩ j
    else if negIdx.get ⟨i.1 - P₂.length - k, by omega⟩ = j then -1 else 0
  let b₂ : Fin (P₂.length + k + negIdx.length) → ℤ := fun i ↦
    if h1 : i.1 < P₂.length then b2Z ⟨i.1, h1⟩
    else if h2 : i.1 < P₂.length + k then b' ⟨i.1 - P₂.length, by omega⟩
    else 0
  have hA₁_map : ∀ i j, (A₁.map ((↑) : ℤ → ℝ)) i j = (A₁ i j : ℝ) := fun _ _ ↦ rfl
  have hA₂_map : ∀ i j, (A₂.map ((↑) : ℤ → ℝ)) i j = (A₂ i j : ℝ) := fun _ _ ↦ rfl
  let η₂ : Fin (P₂.length + k + negIdx.length) → ℝ := fun i ↦
    if h1 : i.1 < P₂.length then ⟪(P₂.get ⟨i.1, h1⟩).1, x⟫ - (P₂.get ⟨i.1, h1⟩).2
    else if h2 : i.1 < P₂.length + k then 0
    else -x.ofLp (negIdx.get ⟨i.1 - P₂.length - k, by omega⟩)
  have hA₁U : ∀ i j, |A₁ i j| ≤ (U : ℤ) := fun i j ↦ by
    dsimp only [A₁, Matrix.of_apply]; split_ifs with h1 h2
    · exact ha1U ⟨i.1, h1⟩ j
    · simp; omega
    · simp
  have hb₁U : ∀ i, |b₁ i| ≤ (U : ℤ) := fun i ↦ by
    dsimp only [b₁]; split_ifs with h1
    · exact hb1U ⟨i.1, h1⟩
    · simp
  have hA₂U : ∀ i j, |A₂ i j| ≤ (U : ℤ) := fun i j ↦ by
    dsimp only [A₂, Matrix.of_apply]; split_ifs with h1 h2 h3
    · exact ha2U ⟨i.1, h1⟩ j
    · exact hA'U ⟨i.1 - P₂.length, by omega⟩ j
    · simp; omega
    · simp
  have hb₂U : ∀ i, |b₂ i| ≤ (U : ℤ) := fun i ↦ by
    dsimp only [b₂]; split_ifs with h1 h2
    · exact hb2U ⟨i.1, h1⟩
    · exact hb'U ⟨i.1 - P₂.length, by omega⟩
    · simp
  have hη₂_bd : ∀ i, |η₂ i| ≤ zeroMarginEta d U := fun i ↦ by
    dsimp only [η₂]; split_ifs with h1 h2
    · obtain ⟨hl, hu⟩ := hx₂ (P₂.get ⟨i.1, h1⟩) (List.get_mem P₂ _)
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp [(zeroMarginEta_pos (d := d) hU).le]
    · set j := negIdx.get ⟨i.1 - P₂.length - k, by omega⟩
      have hj_mem : j ∈ negIdx := List.get_mem negIdx _
      have hj_lt : x.ofLp j < 0 := by
        simpa [negIdx] using hj_mem
      rw [abs_of_nonneg (by linarith)]
      linarith [hx_neg j]
  have hx_feas : (A₁.map ((↑) : ℤ → ℝ)) *ᵥ x.ofLp ≤ (fun i ↦ (b₁ i : ℝ)) ∧
      (A₂.map ((↑) : ℤ → ℝ)) *ᵥ x.ofLp = (fun i ↦ (b₂ i : ℝ)) + η₂ := by
    refine ⟨fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [Matrix.mulVec, dotProduct, hA₁_map, A₁, b₁, Matrix.of_apply]
      split_ifs with h1
      · have hsum : ∑ j : Fin d, (a1Z ⟨i.1, h1⟩ j : ℝ) * x.ofLp j =
            ⟪(P₁.get ⟨i.1, h1⟩).1, x⟫ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial]
          rw [ha1 ⟨i.1, h1⟩ j, mul_comm]
        rw [hsum, ← hb1 ⟨i.1, h1⟩]
        exact hx₁ _ (List.get_mem P₁ _)
      · set r := posIdx.get ⟨i.1 - P₁.length, by omega⟩
        have hr_mem : r ∈ posIdx := List.get_mem posIdx _
        have hr_nn : 0 ≤ x.ofLp r := by
          simpa [posIdx] using hr_mem
        have hsum : ∑ j : Fin d, ((if r = j then (-1 : ℤ) else 0 : ℤ) : ℝ) * x.ofLp j =
            -x.ofLp r := by
          simp [Int.cast_ite, ite_mul, Finset.sum_ite_eq]
        rw [hsum]; simp; linarith
    · simp only [Matrix.mulVec, dotProduct, hA₂_map, A₂, b₂, η₂, Matrix.of_apply, Pi.add_apply]
      split_ifs with h1 h2
      · have hsum : ∑ j : Fin d, (a2Z ⟨i.1, h1⟩ j : ℝ) * x.ofLp j =
            ⟪(P₂.get ⟨i.1, h1⟩).1, x⟫ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial]
          rw [ha2 ⟨i.1, h1⟩ j, mul_comm]
        rw [hsum, ← hb2 ⟨i.1, h1⟩]; ring
      · have hW' := congr_fun ((hWeq x).mp hxW) ⟨i.1 - P₂.length, by omega⟩
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hW'
      · set r := negIdx.get ⟨i.1 - P₂.length - k, by omega⟩
        have hsum : ∑ j : Fin d, ((if r = j then (-1 : ℤ) else 0 : ℤ) : ℝ) * x.ofLp j =
            -x.ofLp r := by
          simp [Int.cast_ite, ite_mul, Finset.sum_ite_eq]
        rw [hsum]; simp
  obtain ⟨x'v, hx'1, hx'2⟩ :=
    tight_constraint_lemma_free hU A₁ b₁ A₂ b₂ hA₁U hb₁U hA₂U hb₂U η₂ hη₂_bd ⟨x.ofLp, hx_feas⟩
  let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x'v
  have hx'_neg : ∀ j : Fin d, x.ofLp j < 0 → x'.ofLp j = 0 := by
    intro j hj
    have hmem : j ∈ negIdx := by simp [negIdx, hj]
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
    let i : Fin (P₂.length + k + negIdx.length) := ⟨P₂.length + k + idx.1, by omega⟩
    have h1 : ¬ i.1 < P₂.length := by dsimp only [i]; omega
    have h2 : ¬ i.1 < P₂.length + k := by dsimp only [i]; omega
    have hi := congr_fun hx'2 i
    have hidx' : negIdx.get ⟨i.1 - P₂.length - k, by omega⟩ = j := by
      have : (⟨i.1 - P₂.length - k, by omega⟩ : Fin negIdx.length) = idx :=
        Fin.ext (by dsimp only [i]; omega)
      rw [this, hidx]
    simp only [Matrix.mulVec, dotProduct, hA₂_map, A₂, b₂, Matrix.of_apply, h1, h2, ↓reduceDIte,
      hidx', Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul, neg_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    change x'v j = 0
    linarith
  refine ⟨x', fun j ↦ ?_, hx'_neg, fun ab hab ↦ ?_, fun ab hab ↦ ?_,
    (hWeq x').mpr (funext fun r ↦ ?_)⟩
  · by_cases hj : x.ofLp j < 0
    · rw [hx'_neg j hj]
    · push Not at hj
      have hmem : j ∈ posIdx := by simp [posIdx, hj]
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
      let i : Fin (P₁.length + posIdx.length) := ⟨P₁.length + idx.1, by omega⟩
      have h1 : ¬ i.1 < P₁.length := by dsimp only [i]; omega
      have hidx' : posIdx.get ⟨i.1 - P₁.length, by omega⟩ = j := by
        have : (⟨i.1 - P₁.length, by omega⟩ : Fin posIdx.length) = idx :=
          Fin.ext (by dsimp only [i]; omega)
        rw [this, hidx]
      have hi := hx'1 i
      simp only [Matrix.mulVec, dotProduct, hA₁_map, A₁, b₁, Matrix.of_apply, h1, ↓reduceDIte,
        hidx', Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      change 0 ≤ x'v j
      linarith
  · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hab
    let i : Fin (P₁.length + posIdx.length) := ⟨idx.1, by omega⟩
    have hi := hx'1 i
    have h1 : i.1 < P₁.length := idx.2
    simp only [Matrix.mulVec, dotProduct, hA₁_map, A₁, b₁, Matrix.of_apply, h1, ↓reduceDIte] at hi
    have hidx_eq : (⟨i.1, h1⟩ : Fin P₁.length) = idx := Fin.ext rfl
    rw [hidx_eq] at hi
    rw [PiLp.inner_apply, hb1 idx]
    have hsum : ∑ j : Fin d, ⟪(P₁.get idx).1.ofLp j, x'.ofLp j⟫ =
        ∑ j : Fin d, (a1Z idx j : ℝ) * x'v j :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        rw [ha1 idx j, mul_comm]
    rw [hsum]; exact hi
  · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hab
    let i : Fin (P₂.length + k + negIdx.length) := ⟨idx.1, by omega⟩
    have hi := congr_fun hx'2 i
    have h1 : i.1 < P₂.length := idx.2
    simp only [Matrix.mulVec, dotProduct, hA₂_map, A₂, b₂, Matrix.of_apply, h1, ↓reduceDIte] at hi
    have hidx_eq : (⟨i.1, h1⟩ : Fin P₂.length) = idx := Fin.ext rfl
    rw [hidx_eq] at hi
    rw [PiLp.inner_apply, hb2 idx]
    have hsum : ∑ j : Fin d, ⟪(P₂.get idx).1.ofLp j, x'.ofLp j⟫ =
        ∑ j : Fin d, (a2Z idx j : ℝ) * x'v j :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        rw [ha2 idx j, mul_comm]
    rw [hsum]; exact hi
  · let i : Fin (P₂.length + k + negIdx.length) := ⟨P₂.length + r.1, by omega⟩
    have h1 : ¬ i.1 < P₂.length := by dsimp only [i]; omega
    have h2 : i.1 < P₂.length + k := by dsimp only [i]; omega
    have hi := congr_fun hx'2 i
    have hr' : (⟨i.1 - P₂.length, by omega⟩ : Fin k) = r := Fin.ext (by dsimp only [i]; omega)
    simpa [Matrix.mulVec, dotProduct, hA₂_map, A₂, b₂, Matrix.of_apply, h1, h2, hr', x'] using hi


end Papers.arxiv_2507_10946
