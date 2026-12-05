module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14674.ZetaEight
public import Papers.arxiv_2508_14674.CircuitSynthesis

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Exact Synthesis of `U_2(ℛ_8)` over Clifford+`T`

This module formalizes the `1`-qubit exact synthesis theorem for `U_2(ℛ_8)` over the
Clifford+`T` gate set `{H, S, T_8}` (Giles & Selinger), used as the base case and bottom-right
`2 × 2` block in Section 6 (`thm:gsone`) of `arXiv:2508.14674`.

## Main definitions

* `Papers.arxiv_2508_14674.matS2`: `Fin 2`-indexed phase gate `S = diag(1, i)`.
* `Papers.arxiv_2508_14674.matT8`: `Fin 2`-indexed gate `T_8 = diag(1, ζ_8)`.
* `Papers.arxiv_2508_14674.IsGenU2`: membership in `{H, S, T_8}`.

## Main results

* `Papers.arxiv_2508_14674.u2_factor_isGenU2`: every `V ∈ U_2(ℛ_8)` factors as a product of
  generators in `{H, S, T_8}`.
* `Papers.arxiv_2508_14674.list_prod_isGenU2_hasExactRep`: every product of `{H, S, T_8}` has an
  ancilla-free `1`-qubit exact circuit representation over `𝒢_8`.
-/

public section

namespace Papers.arxiv_2508_14674

open Matrix

/-- `Fin 2`-indexed phase gate `S = diag(1, i)`. -/
@[expose] def matS2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.I]

/-- Entrywise formula for `matS2`. -/
theorem matS2_apply (i j : Fin 2) :
    matS2 i j = Matrix.diagonal ![1, Complex.I] i j := rfl

/-- `Fin 2`-indexed `T_8 = diag(1, ζ_8)` gate. -/
@[expose] noncomputable def matT8 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, zeta 8]

/-- Entrywise formula for `matT8`. -/
theorem matT8_apply (i j : Fin 2) :
    matT8 i j = Matrix.diagonal ![1, zeta 8] i j := rfl

/-- Generating set `{H, S, T_8}` of `U_2(ℛ_8)`. -/
@[expose] def IsGenU2 (G : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  G = matH ∨ G = matS2 ∨ G = matT8

private theorem matH_mem_u8 : matH ∈ unitaryMatrices (ringR 8) 2 := by
  rw [mem_unitaryMatrices_iff]
  refine ⟨matH_mem_unitaryGroup, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [matH_apply]
  · simpa using inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num)
  · simpa using inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num)
  · simpa using inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num)
  · exact mul_mem (inv_sqrt_two_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num))
      (neg_mem (one_mem _))

private theorem matS2_mem_u8 : matS2 ∈ unitaryMatrices (ringR 8) 2 := by
  rw [mem_unitaryMatrices_iff]
  refine ⟨?_, fun i j => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matS2, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def]
  · fin_cases i <;> fin_cases j <;>
      simp [matS2, I_mem_ringR_of_eight_dvd (dvd_refl 8) (by norm_num)]

private theorem matT8_mem_u8 : matT8 ∈ unitaryMatrices (ringR 8) 2 := by
  rw [mem_unitaryMatrices_iff]
  refine ⟨?_, fun i j => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    have hzz : zeta 8 * (starRingEnd ℂ) (zeta 8) = 1 := by
      rw [← RCLike.star_def, mul_comm]; exact star_zeta_eight_mul
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matT8, Matrix.mul_apply, Matrix.star_apply, hzz]
  · fin_cases i <;> fin_cases j <;> simp [matT8, zeta_mem_ringR 8]

private theorem isGenU2_mem {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : IsGenU2 G) :
    G ∈ unitaryMatrices (ringR 8) 2 := by
  rcases hG with rfl | rfl | rfl
  · exact matH_mem_u8
  · exact matS2_mem_u8
  · exact matT8_mem_u8

/-- Closure of `unitaryMatrices R n` under matrix multiplication. -/
theorem unitaryMatrices_mul {R : Subring ℂ} {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ unitaryMatrices R n) (hB : B ∈ unitaryMatrices R n) :
    A * B ∈ unitaryMatrices R n := by
  rw [mem_unitaryMatrices_iff] at hA hB ⊢
  refine ⟨Submonoid.mul_mem _ hA.1 hB.1, fun i j => ?_⟩
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA.2 i k) (hB.2 k j)

/-- The identity matrix belongs to `unitaryMatrices R n`. -/
theorem unitaryMatrices_one (R : Subring ℂ) (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryMatrices R n := by
  rw [mem_unitaryMatrices_iff]
  refine ⟨one_mem _, fun i j => ?_⟩
  rw [Matrix.one_apply]
  split_ifs <;> [exact one_mem _; exact zero_mem _]

private theorem list_prod_isGenU2_mem {L : List (Matrix (Fin 2) (Fin 2) ℂ)}
    (hL : ∀ G ∈ L, IsGenU2 G) : L.prod ∈ unitaryMatrices (ringR 8) 2 := by
  induction L with
  | nil => exact unitaryMatrices_one (ringR 8) 2
  | cons G L ih =>
    rw [List.prod_cons]
    exact unitaryMatrices_mul (isGenU2_mem (hL G List.mem_cons_self))
      (ih fun F hF => hL F (List.mem_cons_of_mem G hF))

/-- Every product of `{H, S, T_8}` has an ancilla-free `1`-qubit exact representation over `𝒢_8`. -/
theorem list_prod_isGenU2_hasExactRep {L : List (Matrix (Fin 2) (Fin 2) ℂ)}
    (hL : ∀ G ∈ L, IsGenU2 G) : HasExactRepWithAncillas 8 1 0 L.prod := by
  induction L with
  | nil => exact ⟨[], exactRepWithAncillas_one 8 1 0⟩
  | cons G L ih =>
    rw [List.prod_cons]
    have hG : HasExactRepWithAncillas 8 1 0 G := by
      rcases hL G List.mem_cons_self with rfl | rfl | rfl
      · exact hasExactRepWithAncillas_zero_oneQubit_H
      · exact hasExactRepWithAncillas_zero_oneQubit_S
      · exact hasExactRepWithAncillas_zero_oneQubit_T8
    exact hasExactRepWithAncillas_mul (ih fun F hF => hL F (List.mem_cons_of_mem G hF)) hG

private theorem matH_conjTranspose_fin2 : matHᴴ = matH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matH_apply, Matrix.conjTranspose_apply]

private theorem matS2_conjTranspose : matS2ᴴ = matS2 * matS2 * matS2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matS2, Matrix.conjTranspose_apply, Matrix.mul_apply]

private theorem matT8_pow_apply (r : ℕ) (i j : Fin 2) :
    (matT8 ^ r) i j = if i = j then (if i = 0 then 1 else zeta 8 ^ r) else 0 := by
  induction r generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [ih i 0, ih i 1]
    fin_cases i <;> fin_cases j <;> simp [matT8, pow_succ]

private theorem matT8_conjTranspose : matT8ᴴ = matT8 ^ 7 := by
  have h7 : star (zeta 8) = zeta 8 ^ 7 := by
    rw [star_zeta_eight, show zeta 8 ^ 7 = zeta 8 ^ 4 * zeta 8 ^ 3 by ring, zeta_eight_pow_four]
    ring
  ext i j
  rw [Matrix.conjTranspose_apply, matT8_pow_apply]
  fin_cases i <;> fin_cases j <;> simp [matT8, h7]

private theorem isGenU2_conjTranspose_prod {L : List (Matrix (Fin 2) (Fin 2) ℂ)}
    (hL : ∀ G ∈ L, IsGenU2 G) :
    ∃ K : List (Matrix (Fin 2) (Fin 2) ℂ), (∀ G ∈ K, IsGenU2 G) ∧ K.prod = L.prodᴴ := by
  induction L with
  | nil => exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp⟩
  | cons G L ih =>
    obtain ⟨K, hK, hKeq⟩ := ih fun F hF => hL F (List.mem_cons_of_mem G hF)
    have hG_inv : ∃ J : List (Matrix (Fin 2) (Fin 2) ℂ), (∀ F ∈ J, IsGenU2 F) ∧ J.prod = Gᴴ := by
      rcases hL G List.mem_cons_self with rfl | rfl | rfl
      · exact ⟨[matH], by simp [IsGenU2], by simp [matH_conjTranspose_fin2]⟩
      · exact ⟨[matS2, matS2, matS2], by simp [IsGenU2], by
          simp [matS2_conjTranspose, mul_assoc]⟩
      · exact ⟨List.replicate 7 matT8, fun F hF => by
          rw [List.mem_replicate.mp hF |>.2]; exact Or.inr (Or.inr rfl), by
          rw [List.prod_replicate, matT8_conjTranspose]⟩
    obtain ⟨J, hJ, hJeq⟩ := hG_inv
    refine ⟨K ++ J, fun F hF => ?_, ?_⟩
    · rcases List.mem_append.mp hF with h | h
      · exact hK F h
      · exact hJ F h
    · rw [List.prod_append, hKeq, hJeq, List.prod_cons, Matrix.conjTranspose_mul]

private theorem matX_eq_prod_U2 : matX = [matH, matS2, matS2, matH].prod := by
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← sq, ← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hS2 : matS2 * matS2 = Matrix.diagonal ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matS2, Matrix.mul_apply]
  rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc matS2 matS2 matH, hS2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX_apply, matH_apply, Matrix.mul_apply, hmul] <;> norm_num

/-- Matrix-vector multiplication preserves membership in `ℛ_8`. -/
theorem mulVec_mem_ringR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    (hA : ∀ i j, A i j ∈ ringR 8) (hv : ∀ i, v i ∈ ringR 8) (i : Fin n) :
    (A *ᵥ v) i ∈ ringR 8 := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_mem fun k _ => mul_mem (hA i k) (hv k)

/-- Unitary matrices preserve unit vectors. -/
theorem isUnitVec_mulVec_of_unitary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin n → ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ) (hv : IsUnitVec v) :
    IsUnitVec (A *ᵥ v) := by
  rw [isUnitVec_iff] at hv ⊢
  have hAtA : Aᴴ * A = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  calc ∑ i : Fin n, star ((A *ᵥ v) i) * (A *ᵥ v) i
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, star (A i j * v j) * (A i k * v k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, star_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ k : Fin n, (∑ i : Fin n, star (A i j) * A i k) * (star (v j) * v k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul]; ring
    _ = ∑ j : Fin n, ∑ k : Fin n, (if j = k then (1 : ℂ) else 0) * (star (v j) * v k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hjk := congrFun (congrFun hAtA j) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hjk
        rw [hjk]
    _ = ∑ j : Fin n, star (v j) * v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
    _ = 1 := hv

/-- Applying `matH * matT8 ^ ℓ` to a 2-vector cleared by `(√2)^k` whose entries satisfy
`res8 (w 0) = res8 (ζ_8^ℓ * w 1)` keeps all entries in `ℤ[ζ_8]` after clearing by `(√2)^k`. -/
private theorem matH_matT8_pow_cleared {v : Fin 2 → ℂ} {k ℓ : ℕ}
    (hk : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v i ∈ cycloInt 8)
    (hres : res8 ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 0, hk 0⟩ =
            res8 (zeta8Elem ^ ℓ * ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 1, hk 1⟩)) :
    let v' := (matH * matT8 ^ ℓ) *ᵥ v
    ∀ i : Fin 2, ∃ w : cycloInt 8,
      (w : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) ^ k * v' i ∧
      sqrtTwoElem * w =
        if i = 0 then ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 0, hk 0⟩ +
            zeta8Elem ^ ℓ * ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 1, hk 1⟩
        else ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 0, hk 0⟩ -
            zeta8Elem ^ ℓ * ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 1, hk 1⟩ := by
  intro v'
  set u₀ : cycloInt 8 := ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 0, hk 0⟩
  set u₁ : cycloInt 8 := zeta8Elem ^ ℓ * ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ k * v 1, hk 1⟩
  obtain ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩ := sqrtTwoElem_dvd_add_sub_of_res8_eq hres
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hv'_val : ∀ i : Fin 2, v' i =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v 0 + (if i = 0 then 1 else -1) * (zeta 8 ^ ℓ * v 1)) := by
    intro i
    simp only [v', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      matT8_pow_apply, matH_apply]
    fin_cases i <;> simp <;> ring
  intro i
  fin_cases i
  · refine ⟨w₀, ?_, hw₀.symm⟩
    apply mul_left_cancel₀ hne
    have hval := congrArg Subtype.val hw₀.symm
    push_cast [sqrtTwoElem_coe, u₀, u₁, zeta8Elem_coe] at hval
    change ((Real.sqrt 2 : ℝ) : ℂ) * (w₀ : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) ^ k * v' 0)
    rw [hval, hv'_val 0]
    simp only [↓reduceIte, one_mul, Complex.ofReal_inv]
    field_simp [hne]
  · refine ⟨w₁, ?_, hw₁.symm⟩
    apply mul_left_cancel₀ hne
    have hval := congrArg Subtype.val hw₁.symm
    push_cast [sqrtTwoElem_coe, u₀, u₁, zeta8Elem_coe] at hval
    change ((Real.sqrt 2 : ℝ) : ℂ) * (w₁ : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) ^ k * v' 1)
    rw [hval, hv'_val 1]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Complex.ofReal_inv]
    field_simp [hne]; ring

/-- Every unit vector `v ∈ ℛ_8^2` can be mapped to `e_0` by a product of `{H, S, T_8}`. -/
private theorem reduce_vec2 (v : Fin 2 → ℂ) (hunit : IsUnitVec v)
    (hv : ∀ i, v i ∈ ringR 8) :
    ∃ L : List (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ G ∈ L, IsGenU2 G) ∧ L.prod *ᵥ v = ![1, 0] := by
  suffices h : ∀ k : ℕ, ∀ (v : Fin 2 → ℂ) (hunit : IsUnitVec v) (hv : ∀ i, v i ∈ ringR 8),
      sdeVec8 v hv = k →
      ∃ L : List (Matrix (Fin 2) (Fin 2) ℂ),
        (∀ G ∈ L, IsGenU2 G) ∧ L.prod *ᵥ v = ![1, 0] from h (sdeVec8 v hv) v hunit hv rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hunit hv hsde
    rcases k with _ | k'
    · obtain ⟨j₀, r, hr, hv_eq⟩ := sdeVec8_eq_zero_unit_vec hunit hv hsde
      let L_swap : List (Matrix (Fin 2) (Fin 2) ℂ) :=
        if j₀ = 0 then [] else [matH, matS2, matS2, matH]
      have hL_swap : ∀ G ∈ L_swap, IsGenU2 G := by
        intro G hG
        dsimp only [L_swap] at hG
        split_ifs at hG with hj0
        · cases hG
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
          rcases hG with rfl | rfl | rfl | rfl <;> simp [IsGenU2]
      have hv1 : L_swap.prod *ᵥ v = ![zeta 8 ^ r, 0] := by
        ext i
        by_cases hj0 : j₀ = 0
        · subst hj0
          simp only [L_swap, ↓reduceIte, List.prod_nil, Matrix.one_mulVec, hv_eq]
          fin_cases i <;> simp
        · have hj1 : j₀ = 1 := by omega
          subst hj1
          have hL1 : L_swap = [matH, matS2, matS2, matH] := by simp [L_swap]
          rw [hL1, ← matX_eq_prod_U2]
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, hv_eq, matX_apply]
      let L_phase_1 : List (Matrix (Fin 2) (Fin 2) ℂ) :=
        [matH, matS2, matS2, matH] ++ [matT8] ++ [matH, matS2, matS2, matH]
      have hL_p1 : ∀ G ∈ L_phase_1, IsGenU2 G := by
        intro G hG
        simp only [L_phase_1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
        rcases hG with ((rfl | rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl | rfl) <;>
          simp [IsGenU2]
      have hP1_prod : L_phase_1.prod = Matrix.diagonal ![zeta 8, 1] := by
        simp only [L_phase_1, List.prod_append, List.prod_singleton, ← matX_eq_prod_U2]
        ext i j; fin_cases i <;> fin_cases j <;> simp [matX_apply, matT8, Matrix.mul_apply]
      let L_phase : List (Matrix (Fin 2) (Fin 2) ℂ) :=
        (List.replicate (8 - r) L_phase_1).flatten
      have hL_phase : ∀ G ∈ L_phase, IsGenU2 G := by
        intro G hG
        rcases List.mem_flatten.mp hG with ⟨sub, hsub, hGsub⟩
        rw [(List.mem_replicate.mp hsub).2] at hGsub
        exact hL_p1 G hGsub
      have hP_prod : L_phase.prod = Matrix.diagonal ![zeta 8 ^ (8 - r), 1] := by
        have hflat : ∀ n : ℕ, (List.replicate n L_phase_1).flatten.prod =
            Matrix.diagonal ![zeta 8 ^ n, 1] := by
          intro n; induction n with
          | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, List.prod_append, hP1_prod, ihn]
            ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_succ']
        exact hflat (8 - r)
      refine ⟨L_phase ++ L_swap, fun G hG => ?_, ?_⟩
      · rcases List.mem_append.mp hG with h | h
        · exact hL_phase G h
        · exact hL_swap G h
      · rw [List.prod_append, ← Matrix.mulVec_mulVec, hv1, hP_prod]
        ext i; fin_cases i
        · change ((Matrix.diagonal ![zeta 8 ^ (8 - r), 1]) *ᵥ ![zeta 8 ^ r, 0]) 0 = 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
            ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
            ← pow_add, Nat.sub_add_cancel (le_of_lt hr), zeta_pow_self (n := 8) (by norm_num)]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hk_spec : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v i ∈ cycloInt 8 := fun i => by
        rw [← hsde]; exact sdeVec8_spec v hv i
      let w : Fin 2 → cycloInt 8 := fun i => ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v i, hk_spec i⟩
      obtain ⟨hA_even, hB_even⟩ := res8_parity_of_unit_vec hunit (by omega) hk_spec
      have hcard_pair : ∀ (P : Fin 2 → Prop) [DecidablePred P],
          Even (Finset.univ.filter P).card → (P 0 ↔ P 1) := by
        intro P _ hev
        have hle : (Finset.univ.filter P).card ≤ 2 := by
          simpa using Finset.card_le_univ (Finset.univ.filter P)
        rcases hev with ⟨m, hm⟩
        have h02 : (Finset.univ.filter P).card = 0 ∨ (Finset.univ.filter P).card = 2 := by omega
        rcases h02 with h0 | h2
        · have hempty := Finset.card_eq_zero.mp h0
          constructor <;> intro hp <;> exfalso
          · exact Finset.notMem_empty 0 (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          · exact Finset.notMem_empty 1 (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        · have hall := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h2)
          have h0p : P 0 := (Finset.mem_filter.mp (hall.symm ▸ Finset.mem_univ 0)).2
          have h1p : P 1 := (Finset.mem_filter.mp (hall.symm ▸ Finset.mem_univ 1)).2
          exact ⟨fun _ => h1p, fun _ => h0p⟩
      have hA_iff := hcard_pair (fun i : Fin 2 => res8 (w i) = (true, true)) hA_even
      have hB_iff := hcard_pair (fun i : Fin 2 =>
        res8 (w i) = (true, false) ∨ res8 (w i) = (false, true)) hB_even
      have hstep_ih : ∀ (S : List (Matrix (Fin 2) (Fin 2) ℂ)), (∀ G ∈ S, IsGenU2 G) →
          ∀ (hS_cl : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * (S.prod *ᵥ v) i ∈ cycloInt 8),
          (∀ i, res8 ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * (S.prod *ᵥ v) i, hS_cl i⟩ =
            (false, false)) →
          ∃ L : List (Matrix (Fin 2) (Fin 2) ℂ),
            (∀ G ∈ L, IsGenU2 G) ∧ L.prod *ᵥ v = ![1, 0] := by
        intro S hS hS_cl hS_ff
        have hS_mem := list_prod_isGenU2_mem hS
        have hv'_unit := isUnitVec_mulVec_of_unitary (mem_unitaryMatrices_iff.mp hS_mem).1 hunit
        have hv'_mem : ∀ i, (S.prod *ᵥ v) i ∈ ringR 8 :=
          mulVec_mem_ringR (mem_unitaryMatrices_iff.mp hS_mem).2 hv
        have hsde_le : sdeVec8 (S.prod *ᵥ v) hv'_mem ≤ k' :=
          sdeVec8_le_pred_of_dvd (S.prod *ᵥ v) hv'_mem (by omega) hS_cl fun i =>
            (res8_eq_ff_iff _).mp (hS_ff i)
        obtain ⟨L', hL', hL'eq⟩ := ih (sdeVec8 (S.prod *ᵥ v) hv'_mem) (by omega)
          (S.prod *ᵥ v) hv'_unit hv'_mem rfl
        refine ⟨L' ++ S, fun G hG => ?_, ?_⟩
        · rcases List.mem_append.mp hG with h | h
          · exact hL' G h
          · exact hS G h
        · rw [List.prod_append, ← Matrix.mulVec_mulVec, hL'eq]
      let stepList (ℓ : ℕ) : List (Matrix (Fin 2) (Fin 2) ℂ) := matH :: List.replicate ℓ matT8
      have hstepList_gen : ∀ ℓ, ∀ G ∈ stepList ℓ, IsGenU2 G := fun ℓ G hG => by
        rcases List.mem_cons.mp hG with rfl | hG'
        · exact Or.inl rfl
        · rw [(List.mem_replicate.mp hG').2]; exact Or.inr (Or.inr rfl)
      have hstepList_prod : ∀ ℓ, (stepList ℓ).prod = matH * matT8 ^ ℓ := fun ℓ => by
        simp [stepList]
      have hB_case : (res8 (w 0) = (true, false) ∨ res8 (w 0) = (false, true)) →
          ∃ L : List (Matrix (Fin 2) (Fin 2) ℂ),
            (∀ G ∈ L, IsGenU2 G) ∧ L.prod *ᵥ v = ![1, 0] := by
        intro hr0B
        have hr1 : res8 (w 1) = (true, false) ∨ res8 (w 1) = (false, true) := hB_iff.mp hr0B
        obtain ⟨ℓ, _, hmod⟩ := exists_zeta8_pow_mod2Vec8_of_tf_ft hr0B hr1
        have hres_eq : res8 (w 0) = res8 (zeta8Elem ^ ℓ * w 1) := by
          rw [res8_of_mod2Vec8 (w 0), res8_of_mod2Vec8 (zeta8Elem ^ ℓ * w 1)]
          rcases hmod with hm | hm
          · rw [hm]
          · rw [hm]
            cases (mod2Vec8 (w 0)).1 <;> cases (mod2Vec8 (w 0)).2.1 <;>
              cases (mod2Vec8 (w 0)).2.2.1 <;> cases (mod2Vec8 (w 0)).2.2.2 <;> rfl
        have hcl := matH_matT8_pow_cleared hk_spec hres_eq
        choose w' hw'_val hw'_eq using hcl
        have hv1_cl : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ).prod *ᵥ v) i ∈
            cycloInt 8 := fun i => by rw [hstepList_prod, ← hw'_val i]; exact (w' i).2
        rcases hmod with hm | hm
        · have hff := res8_div_sqrtTwo_eq_ff_of_mod2Vec8_eq hm.symm (hw'_eq 0) (hw'_eq 1)
          refine hstep_ih (stepList ℓ) (hstepList_gen ℓ) hv1_cl fun i => ?_
          have heq : (⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ).prod *ᵥ v) i,
              hv1_cl i⟩ : cycloInt 8) = w' i := Subtype.ext (by
            change ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ).prod *ᵥ v) i = (w' i : ℂ)
            rw [hstepList_prod, hw'_val i])
          rw [heq]; fin_cases i <;> [exact hff.1; exact hff.2]
        · have htt := res8_div_sqrtTwo_eq_tt_of_mod2Vec8_compl hm (hw'_eq 0) (hw'_eq 1)
          obtain ⟨ℓ₂, _, hm₂⟩ := exists_zeta8_pow_mod2Vec8_eq_of_tt htt.1 htt.2
          let v₁ := (stepList ℓ).prod *ᵥ v
          have hv1_eq : ∀ i, (⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v₁ i, hv1_cl i⟩ :
              cycloInt 8) = w' i := fun i => Subtype.ext (by
            change ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ).prod *ᵥ v) i = (w' i : ℂ)
            rw [hstepList_prod, hw'_val i])
          have hres₂ : res8 ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v₁ 0, hv1_cl 0⟩ =
              res8 (zeta8Elem ^ ℓ₂ * ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * v₁ 1, hv1_cl 1⟩) := by
            rw [hv1_eq 0, hv1_eq 1, res8_of_mod2Vec8 (w' 0), res8_of_mod2Vec8, hm₂]
          have hcl₂ := matH_matT8_pow_cleared hv1_cl hres₂
          choose w'' hw''_val hw''_eq using hcl₂
          have hS2_gen : ∀ G ∈ stepList ℓ₂ ++ stepList ℓ, IsGenU2 G := fun G hG => by
            rcases List.mem_append.mp hG with h | h <;> exact hstepList_gen _ G h
          have hS2_cl : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) *
              ((stepList ℓ₂ ++ stepList ℓ).prod *ᵥ v) i ∈ cycloInt 8 := fun i => by
            rw [List.prod_append, ← Matrix.mulVec_mulVec]
            change ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ₂).prod *ᵥ v₁) i ∈ cycloInt 8
            rw [hstepList_prod, ← hw''_val i]
            exact (w'' i).2
          have hw0_eq : sqrtTwoElem * w'' 0 = w' 0 + zeta8Elem ^ ℓ₂ * w' 1 := by
            simpa [v₁, hv1_eq 0, hv1_eq 1] using hw''_eq 0
          have hw1_eq : sqrtTwoElem * w'' 1 = w' 0 - zeta8Elem ^ ℓ₂ * w' 1 := by
            simpa [v₁, hv1_eq 0, hv1_eq 1] using hw''_eq 1
          have hff₂ := res8_div_sqrtTwo_eq_ff_of_mod2Vec8_eq hm₂.symm hw0_eq hw1_eq
          refine hstep_ih (stepList ℓ₂ ++ stepList ℓ) hS2_gen hS2_cl fun i => ?_
          have heq : (⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) *
              ((stepList ℓ₂ ++ stepList ℓ).prod *ᵥ v) i, hS2_cl i⟩ : cycloInt 8) = w'' i :=
            Subtype.ext (by
              change ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) *
                ((stepList ℓ₂ ++ stepList ℓ).prod *ᵥ v) i = (w'' i : ℂ)
              rw [List.prod_append, ← Matrix.mulVec_mulVec]
              change ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ₂).prod *ᵥ v₁) i = (w'' i : ℂ)
              rw [hstepList_prod]
              exact (hw''_val i).symm)
          rw [heq]; fin_cases i <;> [exact hff₂.1; exact hff₂.2]
      cases hr0 : res8 (w 0) with
      | mk b₀ b₁ =>
        cases b₀ <;> cases b₁
        · have hr1 : res8 (w 1) = (false, false) := by
            cases h1 : res8 (w 1) with
            | mk c₀ c₁ =>
              cases c₀ <;> cases c₁
              · rfl
              · exfalso; have := hB_iff.mpr (Or.inr h1); simp [hr0] at this
              · exfalso; have := hB_iff.mpr (Or.inl h1); simp [hr0] at this
              · exfalso; have := hA_iff.mpr h1; simp [hr0] at this
          have hle : sdeVec8 v hv ≤ k' := sdeVec8_le_pred_of_dvd v hv (by omega) hk_spec fun i => by
            rw [← res8_eq_ff_iff]; fin_cases i <;> [exact hr0; exact hr1]
          omega
        · exact hB_case (Or.inr hr0)
        · exact hB_case (Or.inl hr0)
        · have hr1 : res8 (w 1) = (true, true) := hA_iff.mp hr0
          obtain ⟨ℓ, _, hm⟩ := exists_zeta8_pow_mod2Vec8_eq_of_tt hr0 hr1
          have hres_eq : res8 (w 0) = res8 (zeta8Elem ^ ℓ * w 1) := by
            rw [res8_of_mod2Vec8 (w 0), res8_of_mod2Vec8 (zeta8Elem ^ ℓ * w 1), hm]
          have hcl := matH_matT8_pow_cleared hk_spec hres_eq
          choose w' hw'_val hw'_eq using hcl
          have hv1_cl : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ).prod *ᵥ v) i ∈
              cycloInt 8 := fun i => by rw [hstepList_prod, ← hw'_val i]; exact (w' i).2
          have hff := res8_div_sqrtTwo_eq_ff_of_mod2Vec8_eq hm.symm (hw'_eq 0) (hw'_eq 1)
          refine hstep_ih (stepList ℓ) (hstepList_gen ℓ) hv1_cl fun i => ?_
          have heq : (⟨((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ).prod *ᵥ v) i,
              hv1_cl i⟩ : cycloInt 8) = w' i := Subtype.ext (by
            change ((Real.sqrt 2 : ℝ) : ℂ) ^ (k' + 1) * ((stepList ℓ).prod *ᵥ v) i = (w' i : ℂ)
            rw [hstepList_prod, hw'_val i])
          rw [heq]; fin_cases i <;> [exact hff.1; exact hff.2]

/-- Every element `u ∈ ℛ_8` of norm `1` (`star u * u = 1`) is a power `ζ_8^r` (`r < 8`). -/
private theorem ringR8_unit_eq_zeta_pow {u : ℂ} (hu : u ∈ ringR 8) (hnorm : star u * u = 1) :
    ∃ r : ℕ, r < 8 ∧ u = zeta 8 ^ r := by
  let v : Fin 1 → ℂ := fun _ => u
  have hv : ∀ i, v i ∈ ringR 8 := fun _ => hu
  have hunit : IsUnitVec v := isUnitVec_iff.mpr (by simpa [v] using hnorm)
  have hsde0 : sdeVec8 v hv = 0 := by
    by_contra hne
    have hk1 : 1 ≤ sdeVec8 v hv := Nat.pos_of_ne_zero hne
    have hspec : ∀ i, ((Real.sqrt 2 : ℝ) : ℂ) ^ sdeVec8 v hv * v i ∈ cycloInt 8 :=
      sdeVec8_spec v hv
    obtain ⟨hA, hB⟩ := res8_parity_of_unit_vec hunit hk1 hspec
    have h0card : ∀ (P : Fin 1 → Prop) [DecidablePred P], Even (Finset.univ.filter P).card →
        ¬ P 0 := by
      intro P _ ⟨m, hm⟩ hp
      have hle : (Finset.univ.filter P).card ≤ 1 := by
        simpa using Finset.card_le_univ (Finset.univ.filter P)
      have hpos : 0 < (Finset.univ.filter P).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      omega
    have hnA := h0card _ hA
    have hnB := h0card _ hB
    have hff : res8 ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ sdeVec8 v hv * v 0, hspec 0⟩ = (false, false) := by
      cases h : res8 ⟨((Real.sqrt 2 : ℝ) : ℂ) ^ sdeVec8 v hv * v 0, hspec 0⟩ with
      | mk x y => cases x <;> cases y <;> simp_all
    have hle := sdeVec8_le_pred_of_dvd v hv hk1 hspec fun i => by
      rw [Fin.eq_zero i, ← res8_eq_ff_iff]; exact hff
    omega
  obtain ⟨j₀, r, hr, heq⟩ := sdeVec8_eq_zero_unit_vec hunit hv hsde0
  refine ⟨r, hr, ?_⟩
  have h0 := heq 0
  rw [Fin.eq_zero j₀] at h0
  simpa [v] using h0

/-- Every `V ∈ U_2(ℛ_8)` factors as a product of `{H, S, T_8}`. -/
theorem u2_factor_isGenU2 {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryMatrices (ringR 8) 2) :
    ∃ L : List (Matrix (Fin 2) (Fin 2) ℂ), (∀ G ∈ L, IsGenU2 G) ∧ V = L.prod := by
  have hV_unit := (mem_unitaryMatrices_iff.mp hV).1
  have hV_mem := (mem_unitaryMatrices_iff.mp hV).2
  let v : Fin 2 → ℂ := fun i => V i 0
  have hv_unit : IsUnitVec v := by
    rw [isUnitVec_iff]
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hV_unit) 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, v] using h
  obtain ⟨L₁, hL₁, hL₁v⟩ := reduce_vec2 v hv_unit (fun i => hV_mem i 0)
  let M := L₁.prod * V
  have hM_mem : M ∈ unitaryMatrices (ringR 8) 2 :=
    unitaryMatrices_mul (list_prod_isGenU2_mem hL₁) hV
  have hM_col0 : ∀ i : Fin 2, M i 0 = if i = 0 then 1 else 0 := fun i => by
    have h := congrFun hL₁v i
    fin_cases i <;> simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, v] using h
  have hM01 : M 0 1 = 0 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
      (mem_unitaryMatrices_iff.mp hM_mem).1) 0) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, hM_col0] using h
  have hM11_norm : star (M 1 1) * M 1 1 = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
      (mem_unitaryMatrices_iff.mp hM_mem).1) 1) 1
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hM01, star_zero, zero_mul,
      zero_add, Matrix.one_apply, ↓reduceIte] at h
    exact h
  obtain ⟨r, _, hr_eq⟩ := ringR8_unit_eq_zeta_pow
    ((mem_unitaryMatrices_iff.mp hM_mem).2 1 1) hM11_norm
  have hM_eq : M = matT8 ^ r := by
    ext i j; rw [matT8_pow_apply]
    fin_cases i <;> fin_cases j <;> simp [hM_col0, hM01, hr_eq]
  obtain ⟨K, hK, hKeq⟩ := isGenU2_conjTranspose_prod hL₁
  refine ⟨K ++ List.replicate r matT8, fun G hG => ?_, ?_⟩
  · rcases List.mem_append.mp hG with h | h
    · exact hK G h
    · rw [(List.mem_replicate.mp h).2]; exact Or.inr (Or.inr rfl)
  · rw [List.prod_append, hKeq, List.prod_replicate, ← hM_eq]
    have hL₁_u : L₁.prodᴴ * L₁.prod = 1 := by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryMatrices_iff.mp (list_prod_isGenU2_mem hL₁)).1
    calc V = 1 * V := (one_mul V).symm
      _ = (L₁.prodᴴ * L₁.prod) * V := by rw [hL₁_u]
      _ = L₁.prodᴴ * M := by rw [mul_assoc]

end Papers.arxiv_2508_14674

end
