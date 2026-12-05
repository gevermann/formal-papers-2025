module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "MacWilliams Theory over Zk and nu-functions over Lattices", arXiv:2504.17589 (v1),
   https://arxiv.org/abs/2504.17589v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17589.Defs
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Matrix and Polynomial-Ring MacWilliams Identities

Matrix Poisson summation and the MacWilliams identities for `m`-tuple support enumerators over
`ZMod k` (Theorem 2) and complete weight enumerators over finitely generated quotient rings
`AdjoinRoot g` for monic `g : Polynomial (ZMod k)` (Theorem 3).

## Main declarations

* `Papers.arxiv_2504_17589.matrixCodeIndicator`: characteristic function of a matrix code in
  `Matrix (Fin m) (Fin n) (ZMod k)`.
* `Papers.arxiv_2504_17589.indicator_dualBlockCode_eq`: indicator of `dualBlockCode` as the
  normalized matrix Fourier transform of the indicator of `blockCode` (Lemma 2.2).
* `Papers.arxiv_2504_17589.matrix_poisson_summation`: Poisson summation over `blockCode` and
  `dualBlockCode` in `Matrix (Fin m) (Fin n) (ZMod k)` (Lemma 2.3).
* `Papers.arxiv_2504_17589.mTuple_macWilliams_identity` and
  `Papers.arxiv_2504_17589.mTuple_macWilliams_poly`: MacWilliams identity for the `m`-tuple
  support enumerator over `ZMod k` (Theorem 2).
* `Papers.arxiv_2504_17589.completeWeightEnum` and
  `Papers.arxiv_2504_17589.polyRing_complete_weightEnumerator_macWilliams`: complete weight
  enumerator and its MacWilliams identity over `AdjoinRoot g` (Theorem 3).

## Source correspondence

* `main.tex` lines 70–93 (Section 1.1, Theorems 2 and 3,
  Equations (1.5) and (1.6)).
* `main.tex` lines 199–335 (Section 2, Lemmas 2.2 and 2.3, proofs of
  Theorems 2 and 3).
-/

public section

namespace Papers.arxiv_2504_17589

open scoped BigOperators Matrix

section MatrixMacWilliams

variable (k : ℕ) [NeZero k]

/-- Indicator function `χ_C` of a matrix code `C ≤ Matrix (Fin m) (Fin n) (ZMod k)`. -/
noncomputable def matrixCodeIndicator {m n : ℕ}
    (C : Submodule (ZMod k) (Matrix (Fin m) (Fin n) (ZMod k)))
    (x : Matrix (Fin m) (Fin n) (ZMod k)) : ℂ :=
  by classical exact if x ∈ C then 1 else 0

omit [NeZero k] in
@[simp]
theorem matrixCodeIndicator_apply {m n : ℕ}
    (C : Submodule (ZMod k) (Matrix (Fin m) (Fin n) (ZMod k)))
    (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixCodeIndicator k C x = by classical exact if x ∈ C then 1 else 0 := by
  unfold matrixCodeIndicator
  rfl

omit [NeZero k] in
private lemma dualBlockCode_eq_blockCode {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) :
    dualBlockCode k C = blockCode k (fun i ↦ (C i).euclideanDual) :=
  Submodule.ext fun x ↦
    (mem_dualBlockCode k C x).trans (mem_blockCode k (fun i ↦ (C i).euclideanDual) x).symm

private lemma zmodAddChar_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod k) :
    zmodAddChar k (∑ i ∈ s, f i) = ∏ i ∈ s, zmodAddChar k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private def blockCodeEquivPi {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) :
    blockCode k C ≃ ∀ i : Fin m, C i where
  toFun x i := ⟨x.1 i, (mem_blockCode k C x.1).mp x.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, (mem_blockCode k C _).mpr fun i ↦ (f i).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

omit [NeZero k] in
/-- Cardinality of a product block code `C₁ × ⋯ × Cₘ`. -/
theorem natCard_blockCode {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) :
    Nat.card (blockCode k C) = ∏ i : Fin m, Nat.card (C i) := by
  rw [Nat.card_congr (blockCodeEquivPi k C), Nat.card_pi]

omit [NeZero k] in
/-- Cardinality of the dual product block code `C₁⊥ × ⋯ × Cₘ⊥`. -/
theorem natCard_dualBlockCode {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) :
    Nat.card (dualBlockCode k C) = ∏ i : Fin m, Nat.card (C i).euclideanDual := by
  rw [dualBlockCode_eq_blockCode]
  exact natCard_blockCode k (fun i ↦ (C i).euclideanDual)

omit [NeZero k] in
private lemma matrixCodeIndicator_blockCode_eq_prod {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k))
    (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixCodeIndicator k (blockCode k C) x =
      ∏ i : Fin m, codeIndicator k (C i) (x i) := by
  classical
  rw [matrixCodeIndicator_apply]
  by_cases hx : x ∈ blockCode k C
  · have hrows : ∀ i : Fin m, x i ∈ C i := (mem_blockCode k C x).mp hx
    simp [hx, hrows]
  · rw [mem_blockCode, not_forall] at hx
    rcases hx with ⟨i₀, hi₀⟩
    rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hi₀ ((mem_blockCode k C x).mp hmem i₀))]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

/-- Lemma 2.2: `χ_{\underline{C}⊥}(x) = |\underline{C}|⁻¹ * FT(χ_{\underline{C}})(x)`. -/
theorem indicator_dualBlockCode_eq {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k))
    (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixCodeIndicator k (dualBlockCode k C) x =
      (∏ i : Fin m, (Nat.card (C i) : ℂ))⁻¹ *
        matrixFourierTransform k (matrixCodeIndicator k (blockCode k C)) x := by
  have hdual : matrixCodeIndicator k (dualBlockCode k C) x =
      ∏ i : Fin m, codeIndicator k (C i).euclideanDual (x i) := by
    rw [dualBlockCode_eq_blockCode]
    exact matrixCodeIndicator_blockCode_eq_prod k (fun i ↦ (C i).euclideanDual) x
  rw [hdual]
  simp_rw [indicator_euclideanDual_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  congr 1
  simp_rw [vecFourierTransform_apply]
  rw [Fintype.prod_sum
    (fun i (ξ : Fin n → ZMod k) ↦ codeIndicator k (C i) ξ * zmodAddChar k (x i ⬝ᵥ ξ))]
  rw [matrixFourierTransform_apply]
  refine Finset.sum_congr rfl fun (ξ : Matrix (Fin m) (Fin n) (ZMod k)) _ ↦ ?_
  rw [matrixCodeIndicator_blockCode_eq_prod, Finset.prod_mul_distrib]
  congr 1
  rw [matrixPairing_eq_sum_rows, zmodAddChar_sum]

/-- Lemma 2.3: Poisson summation formula over `blockCode` and `dualBlockCode`. -/
theorem matrix_poisson_summation {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k))
    [Fintype (blockCode k C)] [Fintype (dualBlockCode k C)]
    (f : Matrix (Fin m) (Fin n) (ZMod k) → ℂ) :
    ∑ x : dualBlockCode k C, f x =
      (∏ i : Fin m, (Nat.card (C i) : ℂ))⁻¹ *
        ∑ x : blockCode k C, matrixFourierTransform k f x := by
  classical
  have hlhs : ∑ x : dualBlockCode k C, f x =
      ∑ x : Matrix (Fin m) (Fin n) (ZMod k),
        matrixCodeIndicator k (dualBlockCode k C) x * f x := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ dualBlockCode k C))
      (fun _ ↦ by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [matrixCodeIndicator_apply]
    by_cases hx : x ∈ dualBlockCode k C <;> simp [hx]
  have hrhs : ∑ x : blockCode k C, matrixFourierTransform k f x =
      ∑ x : Matrix (Fin m) (Fin n) (ZMod k),
        matrixCodeIndicator k (blockCode k C) x * matrixFourierTransform k f x := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ blockCode k C))
      (fun _ ↦ by simp) (matrixFourierTransform k f), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [matrixCodeIndicator_apply]
    by_cases hx : x ∈ blockCode k C <;> simp [hx]
  rw [hlhs, hrhs]
  simp_rw [indicator_dualBlockCode_eq, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [matrixFourierTransform_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [matrixPairing_comm k ξ x]
  ring

private def matrixColEquiv {m n : ℕ} :
    (Fin n → (Fin m → ZMod k)) ≃ Matrix (Fin m) (Fin n) (ZMod k) where
  toFun c i j := c j i
  invFun M j i := M i j
  left_inv _ := rfl
  right_inv _ := rfl

private lemma col_weight_char_sum {m : ℕ} (z : ℂ) (u : Fin m → ZMod k) :
    (∑ v : Fin m → ZMod k,
      z ^ (by classical exact if v = 0 then 0 else 1) * zmodAddChar k (u ⬝ᵥ v)) =
      by classical exact if u = 0 then 1 + ((k : ℂ) ^ m - 1) * z else 1 - z := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m → ZMod k))]
  simp only [reduceIte, pow_zero, dotProduct_zero, AddChar.map_zero_eq_one, mul_one]
  have herase : ∑ v ∈ Finset.univ.erase (0 : Fin m → ZMod k),
      z ^ (if v = 0 then 0 else 1) * zmodAddChar k (u ⬝ᵥ v) =
      z * ((∑ v : Fin m → ZMod k, zmodAddChar k (u ⬝ᵥ v)) - 1) := by
    have h1 : ∑ v ∈ Finset.univ.erase (0 : Fin m → ZMod k),
        z ^ (if v = 0 then 0 else 1) * zmodAddChar k (u ⬝ᵥ v) =
        ∑ v ∈ Finset.univ.erase (0 : Fin m → ZMod k), z * zmodAddChar k (u ⬝ᵥ v) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
      simp [hv0]
    rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin m → ZMod k))]
    simp
  rw [herase, AddChar.sum_apply_dotProduct (zmodAddChar_isPrimitive k) u]
  by_cases hu : u = 0
  · simp only [hu, reduceIte, ZMod.card, Fintype.card_fin]
    ring
  · simp only [hu, reduceIte]
    ring

/-- Matrix Fourier transform of `ξ ↦ z ^ effectiveWeight k ξ`. -/
theorem matrixFourierTransform_effectiveWeight {m n : ℕ} (z : ℂ)
    (hz : 1 + ((k : ℂ) ^ m - 1) * z ≠ 0) (x : Matrix (Fin m) (Fin n) (ZMod k)) :
    matrixFourierTransform k (fun ξ ↦ z ^ effectiveWeight k ξ) x =
      (1 + ((k : ℂ) ^ m - 1) * z) ^ n *
        ((1 - z) / (1 + ((k : ℂ) ^ m - 1) * z)) ^ effectiveWeight k x := by
  classical
  rw [matrixFourierTransform_apply, ← Equiv.sum_comp (matrixColEquiv k)]
  have hpow_sum : ∀ (s : Finset (Fin n)) (g : Fin n → ℕ),
      z ^ (∑ j ∈ s, g j) = ∏ j ∈ s, z ^ g j := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, pow_add, ih]
  have hterm : ∀ c : Fin n → (Fin m → ZMod k),
      z ^ effectiveWeight k (matrixColEquiv k c) *
        zmodAddChar k (matrixPairing k x (matrixColEquiv k c)) =
      ∏ j : Fin n,
        (z ^ (if c j = 0 then 0 else 1) * zmodAddChar k ((fun i ↦ x i j) ⬝ᵥ c j)) := by
    intro c
    rw [effectiveWeight_eq_sum, hpow_sum, matrixPairing_eq_sum_cols, zmodAddChar_sum,
      ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun j (v : Fin m → ZMod k) ↦
      z ^ (if v = 0 then 0 else 1) * zmodAddChar k ((fun i ↦ x i j) ⬝ᵥ v))]
  simp_rw [col_weight_char_sum]
  let S := Finset.univ.filter fun j : Fin n ↦ (fun i : Fin m ↦ x i j) ≠ 0
  have hS_card : S.card = effectiveWeight k x := by
    rw [effectiveWeight_eq_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (fun i : Fin m ↦ x i j) = 0 <;> simp [hj]
  have hw_le : effectiveWeight k x ≤ n := by
    rw [← hS_card]
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun j : Fin n ↦ (fun i : Fin m ↦ x i j) ≠ 0)
    simpa using hle
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin n ↦ (fun i : Fin m ↦ x i j) ≠ 0)]
  have hp1 : (∏ j ∈ S, if (fun i : Fin m ↦ x i j) = 0 then
      1 + ((k : ℂ) ^ m - 1) * z else 1 - z) = (1 - z) ^ effectiveWeight k x := by
    have hcongr : ∀ j ∈ S, (if (fun i : Fin m ↦ x i j) = 0 then
        1 + ((k : ℂ) ^ m - 1) * z else 1 - z) = 1 - z := by
      intro j hj
      have hjne : (fun i : Fin m ↦ x i j) ≠ 0 := (Finset.mem_filter.mp hj).2
      simp [hjne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hS_card]
  have hp2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(fun i : Fin m ↦ x i j) ≠ 0),
      if (fun i : Fin m ↦ x i j) = 0 then
        1 + ((k : ℂ) ^ m - 1) * z else 1 - z) =
      (1 + ((k : ℂ) ^ m - 1) * z) ^ (n - effectiveWeight k x) := by
    have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(fun i : Fin m ↦ x i j) ≠ 0),
        (if (fun i : Fin m ↦ x i j) = 0 then
          1 + ((k : ℂ) ^ m - 1) * z else 1 - z) = 1 + ((k : ℂ) ^ m - 1) * z := by
      intro j hj
      have hjeq : (fun i : Fin m ↦ x i j) = 0 := not_not.mp (Finset.mem_filter.mp hj).2
      simp [hjeq]
    have hcard_compl : (Finset.univ.filter (fun j : Fin n ↦ ¬(fun i : Fin m ↦ x i j) ≠ 0)).card =
        n - effectiveWeight k x := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n ↦ (fun i : Fin m ↦ x i j) ≠ 0)
      rw [Finset.card_univ, Fintype.card_fin, hS_card] at hsum
      omega
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_compl]
  rw [hp1, hp2]
  set d := 1 + ((k : ℂ) ^ m - 1) * z
  have hpow : d ^ n = d ^ effectiveWeight k x * d ^ (n - effectiveWeight k x) := by
    rw [← pow_add, Nat.add_sub_of_le hw_le]
  rw [hpow, div_pow, mul_assoc (d ^ effectiveWeight k x), mul_comm (d ^ (n - effectiveWeight k x)),
    ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hz), mul_comm]

/-- Theorem 2 (`m`-tuple MacWilliams identity, rational form, Equation (1.5)): for any `m` linear
codes `C₁, …, Cₘ ≤ (Fin n → ZMod k)` and `z : ℂ` with `1 + (k^m - 1)z ≠ 0`,
`W_{\underline{C}⊥}^{(m)}(z) =
  |\underline{C}|⁻¹ (1 + (k^m - 1)z)^n W_{\underline{C}}^{(m)}((1 - z)/(1 + (k^m - 1)z))`. -/
theorem mTuple_macWilliams_identity {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) {z : ℂ}
    (hz : 1 + ((k : ℂ) ^ m - 1) * z ≠ 0) :
    mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) z =
      (∏ i : Fin m, (Nat.card (C i) : ℂ))⁻¹ * (1 + ((k : ℂ) ^ m - 1) * z) ^ n *
        mTupleWeightEnumerator k C ((1 - z) / (1 + ((k : ℂ) ^ m - 1) * z)) := by
  classical
  have hlhs : mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) z =
      ∑ x : dualBlockCode k C, z ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) := by
    rw [mTupleWeightEnumerator_eq_sum]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun x ↦
        (mem_blockCode k (fun i ↦ (C i).euclideanDual) x).trans (mem_dualBlockCode k C x).symm)
      (fun x ↦ z ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)))
      (fun x ↦ z ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)))
      fun _ ↦ rfl
  rw [hlhs, matrix_poisson_summation k C (fun ξ ↦ z ^ effectiveWeight k ξ)]
  simp_rw [matrixFourierTransform_effectiveWeight k z hz]
  rw [← Finset.mul_sum, ← mul_assoc, mTupleWeightEnumerator_eq_sum]

private lemma mTuple_macWilliams_cleared_complex {m n : ℕ}
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) [Fintype (blockCode k C)] (z : ℂ) :
    (∏ i : Fin m, (Nat.card (C i) : ℂ)) *
        mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) z =
      ∑ x : blockCode k C,
        (1 - z) ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) *
          (1 + ((k : ℂ) ^ m - 1) * z) ^
            (n - effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k))) := by
  classical
  have : Fintype (blockCode k (fun i ↦ (C i).euclideanDual)) := Fintype.ofFinite _
  let lhsP : Polynomial ℂ :=
    (∏ i : Fin m, (Nat.card (C i) : Polynomial ℂ)) *
      mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) Polynomial.X
  let rhsP : Polynomial ℂ :=
    ∑ x : blockCode k C,
      (1 - Polynomial.X) ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) *
        (1 + ((k : Polynomial ℂ) ^ m - 1) * Polynomial.X) ^
          (n - effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)))
  have heval_l : ∀ w : ℂ, lhsP.eval w =
      (∏ i : Fin m, (Nat.card (C i) : ℂ)) *
        mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) w := by
    intro w
    dsimp only [lhsP]
    rw [mTupleWeightEnumerator_eq_sum, mTupleWeightEnumerator_eq_sum]
    simp only [← Polynomial.coe_evalRingHom, map_mul, map_prod, map_sum]
    simp
  have heval_r : ∀ w : ℂ, rhsP.eval w =
      ∑ x : blockCode k C,
        (1 - w) ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) *
          (1 + ((k : ℂ) ^ m - 1) * w) ^
            (n - effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k))) := by
    intro w
    dsimp only [rhsP]
    simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow, map_sub, map_add, map_one]
    simp
  have hinf : Set.Infinite {w : ℂ | 1 + ((k : ℂ) ^ m - 1) * w ≠ 0} := by
    by_cases hc : (k : ℂ) ^ m - 1 = 0
    · have huniv : {w : ℂ | 1 + ((k : ℂ) ^ m - 1) * w ≠ 0} = Set.univ := by
        ext w
        simp [hc]
      rw [huniv]
      exact Set.infinite_univ
    · have hcompl : {w : ℂ | 1 + ((k : ℂ) ^ m - 1) * w ≠ 0}ᶜ ⊆ {-((k : ℂ) ^ m - 1)⁻¹} := by
        intro w hw
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hw
        simp only [Set.mem_singleton_iff]
        have hmul : ((k : ℂ) ^ m - 1) * w = -1 := eq_neg_of_add_eq_zero_right hw
        have hinv : w = ((k : ℂ) ^ m - 1)⁻¹ * -1 :=
          (eq_inv_mul_iff_mul_eq₀ hc).mpr (by simpa [mul_comm] using hmul)
        simpa using hinv
      have hsdiff : (Set.univ \ {w : ℂ | 1 + ((k : ℂ) ^ m - 1) * w ≠ 0}ᶜ).Infinite :=
        Set.Infinite.sdiff Set.infinite_univ (Set.Finite.subset (Set.finite_singleton _) hcompl)
      simpa [Set.sdiff_compl] using hsdiff
  have heq_poly : lhsP = rhsP := by
    refine Polynomial.eq_of_infinite_eval_eq lhsP rhsP (hinf.mono fun w hw ↦ ?_)
    change lhsP.eval w = rhsP.eval w
    rw [heval_l, heval_r, mTuple_macWilliams_identity k C hw]
    have hcard_ne : (∏ i : Fin m, (Nat.card (C i) : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Nat.card_eq_fintype_card]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, mTupleWeightEnumerator_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hw_le : effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) ≤ n := by
      rw [effectiveWeight_eq_sum]
      calc
        ∑ j : Fin n, (if (fun i : Fin m ↦ (x : Matrix (Fin m) (Fin n) (ZMod k)) i j) = 0 then
            0 else 1) ≤ ∑ _j : Fin n, 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs <;> omega
        _ = n := by simp
    set wt := effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k))
    set d := 1 + ((k : ℂ) ^ m - 1) * w
    have hpow : d ^ n = d ^ wt * d ^ (n - wt) := by
      rw [← pow_add, Nat.add_sub_of_le hw_le]
    rw [hpow, div_pow, mul_assoc (d ^ wt), mul_comm (d ^ (n - wt)), ← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hw), mul_comm]
  rw [← heval_l z, ← heval_r z, heq_poly]

/-- Theorem 2 (`m`-tuple MacWilliams identity, polynomial form over any commutative ring `R`). -/
theorem mTuple_macWilliams_poly {m n : ℕ} {R : Type*} [CommRing R]
    (C : Fin m → Submodule (ZMod k) (Fin n → ZMod k)) [Fintype (blockCode k C)] :
    (∏ i : Fin m, (Nat.card (C i) : Polynomial R)) *
        mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) Polynomial.X =
      ∑ x : blockCode k C,
        (1 - Polynomial.X) ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) *
          (1 + ((k : Polynomial R) ^ m - 1) * Polynomial.X) ^
            (n - effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k))) := by
  classical
  have : Fintype (blockCode k (fun i ↦ (C i).euclideanDual)) := Fintype.ofFinite _
  let lhsZ : Polynomial ℤ :=
    (∏ i : Fin m, (Nat.card (C i) : Polynomial ℤ)) *
      mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) Polynomial.X
  let rhsZ : Polynomial ℤ :=
    ∑ x : blockCode k C,
      (1 - Polynomial.X) ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) *
        (1 + ((k : Polynomial ℤ) ^ m - 1) * Polynomial.X) ^
          (n - effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)))
  have heqZ : lhsZ = rhsZ := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    apply Polynomial.funext
    intro z
    have hmap_l : (lhsZ.map (Int.castRingHom ℂ)).eval z =
        (∏ i : Fin m, (Nat.card (C i) : ℂ)) *
          mTupleWeightEnumerator k (fun i ↦ (C i).euclideanDual) z := by
      dsimp only [lhsZ]
      rw [mTupleWeightEnumerator_eq_sum, mTupleWeightEnumerator_eq_sum, Polynomial.eval_map]
      simp only [← Polynomial.coe_eval₂RingHom, map_mul, map_prod, map_sum]
      simp
    have hmap_r : (rhsZ.map (Int.castRingHom ℂ)).eval z =
        ∑ x : blockCode k C,
          (1 - z) ^ effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k)) *
            (1 + ((k : ℂ) ^ m - 1) * z) ^
              (n - effectiveWeight k (x : Matrix (Fin m) (Fin n) (ZMod k))) := by
      dsimp only [rhsZ]
      rw [Polynomial.eval_map]
      simp only [← Polynomial.coe_eval₂RingHom, map_sum, map_mul, map_pow, map_sub, map_add,
        map_one]
      simp
    rw [hmap_l, hmap_r, mTuple_macWilliams_cleared_complex]
  have hpush := congrArg (Polynomial.map (Int.castRingHom R)) heqZ
  simpa [lhsZ, rhsZ, mTupleWeightEnumerator_eq_sum, Polynomial.map_prod, Polynomial.map_sum]
    using hpush

end MatrixMacWilliams

section PolyRingMacWilliams

variable (k : ℕ) [NeZero k]

/-- Coefficient vector `(a₀, …, a_{t-1}) ∈ (Fin t → ZMod k)` of an element `a : AdjoinRoot g`
with respect to the power basis `{1, ξ, …, ξ^{t-1}}`. -/
noncomputable def coeffVec {g : Polynomial (ZMod k)} (hg : g.Monic)
    (a : AdjoinRoot g) : Fin g.natDegree → ZMod k :=
  fun r ↦ (AdjoinRoot.powerBasisAux' hg).repr a r

omit [NeZero k] in
@[simp]
theorem coeffVec_apply {g : Polynomial (ZMod k)} (hg : g.Monic)
    (a : AdjoinRoot g) (r : Fin g.natDegree) :
    coeffVec k hg a r = (AdjoinRoot.powerBasisAux' hg).repr a r := by
  unfold coeffVec
  rfl

/-- Base-`k` digit vector `(l₀, …, l_{t-1}) ∈ (Fin t → ZMod k)` of `l : Fin (k ^ t)`. -/
def baseKDigits (t : ℕ) (l : Fin (k ^ t)) : Fin t → ZMod k :=
  fun r ↦ ((l.val / k ^ r.val : ℕ) : ZMod k)

omit [NeZero k] in
@[simp]
theorem baseKDigits_apply (t : ℕ) (l : Fin (k ^ t)) (r : Fin t) :
    baseKDigits k t l r = ((l.val / k ^ r.val : ℕ) : ZMod k) := by
  unfold baseKDigits
  rfl

private lemma baseK_sum_lt : ∀ (t : ℕ) (c : Fin t → ZMod k),
    ∑ r : Fin t, (c r).val * k ^ r.val < k ^ t
  | 0, _ => by simp
  | d + 1, c => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : (c (Fin.last d)).val ≤ k - 1 := Nat.le_pred_of_lt (ZMod.val_lt _)
    have hhead : ∑ i : Fin d, (c i.castSucc).val * k ^ i.val < k ^ d :=
      baseK_sum_lt d (fun i ↦ c i.castSucc)
    have hmul : (c (Fin.last d)).val * k ^ d ≤ (k - 1) * k ^ d :=
      Nat.mul_le_mul_right _ hlast
    have hstep : k ^ d + (k - 1) * k ^ d = k ^ (d + 1) := by
      cases k with
      | zero => exact False.elim (NeZero.ne 0 rfl)
      | succ k' => simp [pow_succ', add_mul, one_mul]; ring
    omega

private lemma baseKDigits_sum_eq : ∀ (t : ℕ) (l : Fin (k ^ t)),
    ∑ r : Fin t, (baseKDigits k t l r).val * k ^ r.val = l.val
  | 0, l => by
    have hl0 : l.val = 0 := Nat.lt_one_iff.mp (by simpa using l.isLt)
    simp [hl0]
  | d + 1, l => by
    rw [Fin.sum_univ_castSucc]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hkd_pos : 0 < k ^ d := pow_pos hk_pos d
    have hl_lt : l.val < k ^ d * k := by simpa [pow_succ] using l.isLt
    have hdiv_lt : l.val / k ^ d < k := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hl_lt)
    have hlast : (baseKDigits k (d + 1) l (Fin.last d)).val = l.val / k ^ d := by
      simp [baseKDigits, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    let l₀ : Fin (k ^ d) := ⟨l.val % k ^ d, Nat.mod_lt _ hkd_pos⟩
    have hprefix : ∀ i : Fin d,
        baseKDigits k (d + 1) l i.castSucc = baseKDigits k d l₀ i := by
      intro i
      simp only [baseKDigits, Fin.val_castSucc, l₀]
      have hdecomp : d = i.val + (d - i.val) := (Nat.add_sub_of_le (Nat.le_of_lt i.isLt)).symm
      have hpow : k ^ d = k ^ i.val * k ^ (d - i.val) := by
        conv_lhs => rw [hdecomp, pow_add]
      have hdiv_mod : l.val % k ^ d / k ^ i.val = (l.val / k ^ i.val) % k ^ (d - i.val) := by
        rw [hpow, Nat.mod_mul_right_div_self]
      have hk_dvd : k ∣ k ^ (d - i.val) := dvd_pow_self k (by omega)
      have hmod_k : ((l.val % k ^ d / k ^ i.val) % k) = (l.val / k ^ i.val) % k := by
        rw [hdiv_mod, Nat.mod_mod_of_dvd _ hk_dvd]
      rw [← ZMod.natCast_mod (l.val % k ^ d / k ^ i.val), ← ZMod.natCast_mod (l.val / k ^ i.val),
        hmod_k]
    have hhead : ∑ i : Fin d, (baseKDigits k (d + 1) l i.castSucc).val * k ^ i.val =
        l.val % k ^ d := by
      simp_rw [hprefix]
      exact baseKDigits_sum_eq d l₀
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hhead, hlast, Nat.mod_add_div']

private lemma baseKDigits_of_sum : ∀ (t : ℕ) (c : Fin t → ZMod k) (r : Fin t),
    baseKDigits k t ⟨∑ j : Fin t, (c j).val * k ^ j.val, baseK_sum_lt k t c⟩ r = c r
  | 0, _, r => Fin.elim0 r
  | d + 1, c, r => by
    simp only [baseKDigits]
    rw [Fin.sum_univ_castSucc]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    refine Fin.lastCases ?_ ?_ r
    · simp only [Fin.val_last, Fin.val_castSucc]
      have hhead : ∑ i : Fin d, (c i.castSucc).val * k ^ i.val < k ^ d :=
        baseK_sum_lt k d (fun i ↦ c i.castSucc)
      have hdiv : ((∑ i : Fin d, (c i.castSucc).val * k ^ i.val) +
          (c (Fin.last d)).val * k ^ d) / k ^ d = (c (Fin.last d)).val := by
        rw [Nat.add_mul_div_right _ _ (pow_pos hk_pos d), Nat.div_eq_of_lt hhead, zero_add]
      rw [hdiv, ZMod.natCast_zmod_val]
    · intro i
      simp only [Fin.val_castSucc, Fin.val_last]
      have hdecomp : d = i.val + (d - i.val) := (Nat.add_sub_of_le (Nat.le_of_lt i.isLt)).symm
      have hpow : k ^ d = k ^ (d - i.val) * k ^ i.val := by
        conv_lhs => rw [hdecomp, pow_add, mul_comm]
      have hlast_mul : (c (Fin.last d)).val * k ^ d =
          ((c (Fin.last d)).val * k ^ (d - i.val)) * k ^ i.val := by
        rw [hpow, mul_assoc]
      rw [hlast_mul, Nat.add_mul_div_right _ _ (pow_pos hk_pos i.val), Nat.cast_add]
      have hih := baseKDigits_of_sum d (fun j ↦ c j.castSucc) i
      simp only [baseKDigits] at hih
      have hzero : (((c (Fin.last d)).val * k ^ (d - i.val) : ℕ) : ZMod k) = 0 := by
        have hk_dvd : k ∣ k ^ (d - i.val) := dvd_pow_self k (by omega)
        rw [ZMod.natCast_eq_zero_iff]
        exact dvd_mul_of_dvd_right hk_dvd _
      rw [hih, hzero, add_zero]

private def baseKDigitsEquiv (t : ℕ) : Fin (k ^ t) ≃ (Fin t → ZMod k) where
  toFun := baseKDigits k t
  invFun c := ⟨∑ r : Fin t, (c r).val * k ^ r.val, baseK_sum_lt k t c⟩
  left_inv l := Fin.ext (baseKDigits_sum_eq k t l)
  right_inv c := funext fun r ↦ baseKDigits_of_sum k t c r

private noncomputable def coeffVecLinearEquiv {g : Polynomial (ZMod k)} (hg : g.Monic) :
    AdjoinRoot g ≃ₗ[ZMod k] (Fin g.natDegree → ZMod k) :=
  (AdjoinRoot.powerBasisAux' hg).repr.trans (Finsupp.linearEquivFunOnFinite _ _ _)

omit [NeZero k] in
private lemma coeffVec_zero {g : Polynomial (ZMod k)} (hg : g.Monic) :
    coeffVec k hg (0 : AdjoinRoot g) = 0 :=
  map_zero (coeffVecLinearEquiv k hg)

omit [NeZero k] in
private lemma coeffVec_add {g : Polynomial (ZMod k)} (hg : g.Monic) (a b : AdjoinRoot g) :
    coeffVec k hg (a + b) = coeffVec k hg a + coeffVec k hg b :=
  map_add (coeffVecLinearEquiv k hg) a b

omit [NeZero k] in
private lemma coeffVec_neg {g : Polynomial (ZMod k)} (hg : g.Monic) (a : AdjoinRoot g) :
    coeffVec k hg (-a) = -coeffVec k hg a :=
  map_neg (coeffVecLinearEquiv k hg) a

/-- Base-`k` integer index `u(a) ∈ Fin (k ^ g.natDegree)` of `a : AdjoinRoot g`. -/
noncomputable def digitIndex {g : Polynomial (ZMod k)} (hg : g.Monic)
    (a : AdjoinRoot g) : Fin (k ^ g.natDegree) :=
  (baseKDigitsEquiv k g.natDegree).symm (coeffVec k hg a)

@[simp]
theorem baseKDigits_digitIndex {g : Polynomial (ZMod k)} (hg : g.Monic)
    (a : AdjoinRoot g) :
    baseKDigits k g.natDegree (digitIndex k hg a) = coeffVec k hg a :=
  (baseKDigitsEquiv k g.natDegree).apply_symm_apply _

private noncomputable def adjoinRootDigitEquiv {g : Polynomial (ZMod k)} (hg : g.Monic) :
    AdjoinRoot g ≃ Fin (k ^ g.natDegree) :=
  (coeffVecLinearEquiv k hg).toEquiv.trans (baseKDigitsEquiv k g.natDegree).symm

/-- Number of coordinates `i : Fin n` of `x : Fin n → AdjoinRoot g` with
`digitIndex k hg (x i) = j`. -/
noncomputable def coordCount {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (x : Fin n → AdjoinRoot g) (j : Fin (k ^ g.natDegree)) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n ↦ digitIndex k hg (x i) = j).card

/-- Complete weight enumerator `W_C(z)` of an additive code `C ≤ (Fin n → AdjoinRoot g)`. -/
noncomputable def completeWeightEnum {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (C : AddSubgroup (Fin n → AdjoinRoot g)) (z : Fin (k ^ g.natDegree) → ℂ) : ℂ := by
  classical
  have : Finite (AdjoinRoot g) := Finite.of_equiv _ (adjoinRootDigitEquiv k hg).symm
  have : Fintype C := Fintype.ofFinite C
  exact ∑ x : C, ∏ j : Fin (k ^ g.natDegree), z j ^ coordCount k hg (x : Fin n → AdjoinRoot g) j

/-- Dual code `C⊥` in `Fin n → AdjoinRoot g` with respect to the coefficient-vector dot-product
pairing `∑ i, coeffVec k hg (x i) ⬝ᵥ coeffVec k hg (y i) = 0`. -/
noncomputable def polyRingDualCode {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (C : AddSubgroup (Fin n → AdjoinRoot g)) : AddSubgroup (Fin n → AdjoinRoot g) where
  carrier := {x | ∀ y ∈ C, ∑ i : Fin n, coeffVec k hg (x i) ⬝ᵥ coeffVec k hg (y i) = 0}
  zero_mem' y _ := by simp [coeffVec_zero k hg]
  add_mem' {x₁ x₂} hx₁ hx₂ y hy := by
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    simp only [Pi.add_apply, coeffVec_add k hg, add_dotProduct, Finset.sum_add_distrib]
    rw [hx₁ y hy, hx₂ y hy, add_zero]
  neg_mem' {x} hx y hy := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp only [Pi.neg_apply, coeffVec_neg k hg, neg_dotProduct, Finset.sum_neg_distrib]
    rw [hx y hy, neg_zero]

omit [NeZero k] in
@[simp]
theorem mem_polyRingDualCode {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (C : AddSubgroup (Fin n → AdjoinRoot g)) (x : Fin n → AdjoinRoot g) :
    x ∈ polyRingDualCode k hg C ↔
      ∀ y ∈ C, ∑ i : Fin n, coeffVec k hg (x i) ⬝ᵥ coeffVec k hg (y i) = 0 := by
  unfold polyRingDualCode
  rfl

private noncomputable def polyWordEquivVec {g : Polynomial (ZMod k)} (hg : g.Monic) (n : ℕ) :
    (Fin n → AdjoinRoot g) ≃+ (Fin (n * g.natDegree) → ZMod k) where
  toFun x p := coeffVec k hg (x (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
  invFun v i := (coeffVecLinearEquiv k hg).symm fun r ↦ v (finProdFinEquiv (i, r))
  left_inv x := funext fun i ↦ by
    apply (coeffVecLinearEquiv k hg).injective
    ext r
    change (coeffVecLinearEquiv k hg)
      ((coeffVecLinearEquiv k hg).symm fun s ↦
        coeffVec k hg (x (finProdFinEquiv.symm (finProdFinEquiv (i, s))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (i, s))).2) r = coeffVec k hg (x i) r
    simp
  right_inv v := funext fun p ↦ by
    have h1 : (coeffVecLinearEquiv k hg)
        ((coeffVecLinearEquiv k hg).symm fun r ↦
          v (finProdFinEquiv ((finProdFinEquiv.symm p).1, r))) (finProdFinEquiv.symm p).2 =
        v (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)) := by
      rw [LinearEquiv.apply_symm_apply]
    change (coeffVecLinearEquiv k hg)
      ((coeffVecLinearEquiv k hg).symm fun r ↦
        v (finProdFinEquiv ((finProdFinEquiv.symm p).1, r))) (finProdFinEquiv.symm p).2 = v p
    rw [h1, Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' x y := funext fun p ↦ by
    change coeffVec k hg (x (finProdFinEquiv.symm p).1 + y (finProdFinEquiv.symm p).1)
      (finProdFinEquiv.symm p).2 =
      coeffVec k hg (x (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2 +
      coeffVec k hg (y (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
    rw [coeffVec_add k hg, Pi.add_apply]

omit [NeZero k] in
private lemma polyWordEquivVec_dotProduct {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (x y : Fin n → AdjoinRoot g) :
    polyWordEquivVec k hg n x ⬝ᵥ polyWordEquivVec k hg n y =
      ∑ i : Fin n, coeffVec k hg (x i) ⬝ᵥ coeffVec k hg (y i) := by
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change coeffVec k hg (x (finProdFinEquiv.symm (finProdFinEquiv (i, r))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, r))).2 *
    coeffVec k hg (y (finProdFinEquiv.symm (finProdFinEquiv (i, r))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, r))).2 = _
  simp

private noncomputable def pushCodeSubmodule {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (C : AddSubgroup (Fin n → AdjoinRoot g)) :
    Submodule (ZMod k) (Fin (n * g.natDegree) → ZMod k) :=
  AddSubgroup.toZModSubmodule k (C.map (polyWordEquivVec k hg n).toAddMonoidHom)

private lemma completeWeightEnum_eq_sum {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (C : AddSubgroup (Fin n → AdjoinRoot g)) (inst : Fintype C)
    (z : Fin (k ^ g.natDegree) → ℂ) :
    completeWeightEnum k hg C z =
      @Finset.sum C ℂ _ (@Finset.univ C inst)
        (fun x ↦ ∏ j : Fin (k ^ g.natDegree),
          z j ^ coordCount k hg (x : Fin n → AdjoinRoot g) j) := by
  dsimp only [completeWeightEnum]
  congr 1
  congr 1
  exact Subsingleton.elim _ _

private lemma prod_coordCount_eq {g : Polynomial (ZMod k)} (hg : g.Monic) {n : ℕ}
    (x : Fin n → AdjoinRoot g) (w : Fin (k ^ g.natDegree) → ℂ) :
    ∏ j : Fin (k ^ g.natDegree), w j ^ coordCount k hg x j =
      ∏ i : Fin n, w (digitIndex k hg (x i)) := by
  classical
  have hfib := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin (k ^ g.natDegree))))
    (g := fun i : Fin n ↦ digitIndex k hg (x i))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i : Fin n ↦ w (digitIndex k hg (x i)))
  rw [← hfib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ digitIndex k hg (x i) = j),
      w (digitIndex k hg (x i)) = w j := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const, coordCount]

/-- Theorem 3 (Complete weight enumerator MacWilliams identity over `R = AdjoinRoot g`,
Equation (1.6)): for monic `g : Polynomial (ZMod k)` of degree `t = g.natDegree` and an additive
code `C ≤ (Fin n → AdjoinRoot g)`,
`W_{C⊥}(z) = |C|⁻¹ W_C(l ↦ ∑_{r=0}^{k^t - 1} exp(2π i <τ(l), τ(r)> / k) z_r)`. -/
theorem polyRing_complete_weightEnumerator_macWilliams {g : Polynomial (ZMod k)}
    (hg : g.Monic) {n : ℕ} (C : AddSubgroup (Fin n → AdjoinRoot g))
    (z : Fin (k ^ g.natDegree) → ℂ) :
    completeWeightEnum k hg (polyRingDualCode k hg C) z =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum k hg C (fun l ↦
          ∑ r : Fin (k ^ g.natDegree),
            Complex.exp (2 * Real.pi * Complex.I *
              (((baseKDigits k g.natDegree l ⬝ᵥ
                baseKDigits k g.natDegree r).val : ℂ) / k)) * z r) := by
  classical
  have : Finite (AdjoinRoot g) := Finite.of_equiv _ (adjoinRootDigitEquiv k hg).symm
  have : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ (adjoinRootDigitEquiv k hg).symm
  have instC : Fintype C := Fintype.ofFinite C
  have instDual : Fintype (polyRingDualCode k hg C) := Fintype.ofFinite _
  let φ := polyWordEquivVec k hg n
  let C' := pushCodeSubmodule k hg C
  have hmemC' : ∀ v : Fin (n * g.natDegree) → ZMod k, v ∈ C' ↔ φ.symm v ∈ C := by
    intro v
    change v ∈ AddSubgroup.toZModSubmodule k (C.map φ.toAddMonoidHom) ↔ φ.symm v ∈ C
    simp only [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ by simpa [← hxv] using hx,
      fun hv ↦ ⟨φ.symm v, hv, φ.apply_symm_apply v⟩⟩
  have hmemDual : ∀ v : Fin (n * g.natDegree) → ZMod k,
      v ∈ C'.euclideanDual ↔ φ.symm v ∈ polyRingDualCode k hg C := by
    intro v
    rw [Submodule.mem_euclideanDual]
    constructor
    · intro hv y hy
      have hvy := hv (φ y) ((hmemC' (φ y)).mpr (by simp [hy]))
      have hdot := polyWordEquivVec_dotProduct k hg (φ.symm v) y
      have hφv : φ (φ.symm v) = v := φ.apply_symm_apply v
      rw [hφv, dotProduct_comm] at hdot
      rw [← hdot, hvy]
    · intro hv w hw
      have hwC : φ.symm w ∈ C := (hmemC' w).mp hw
      have hvy := hv (φ.symm w) hwC
      have hdot := polyWordEquivVec_dotProduct k hg (φ.symm v) (φ.symm w)
      rw [φ.apply_symm_apply, φ.apply_symm_apply, dotProduct_comm] at hdot
      rw [hdot, hvy]
  let eC : C ≃ C' :=
    { toFun := fun x ↦ ⟨φ x.1, (hmemC' (φ x.1)).mpr (by simp [x.2])⟩
      invFun := fun v ↦ ⟨φ.symm v.1, (hmemC' v.1).mp v.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  let eDual : polyRingDualCode k hg C ≃ C'.euclideanDual :=
    { toFun := fun x ↦ ⟨φ x.1, (hmemDual (φ x.1)).mpr (by simp [x.2])⟩
      invFun := fun v ↦ ⟨φ.symm v.1, (hmemDual v.1).mp v.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  let F : (Fin (n * g.natDegree) → ZMod k) → ℂ := fun v ↦
    ∏ j : Fin (k ^ g.natDegree), z j ^ coordCount k hg (φ.symm v) j
  have hlhs : completeWeightEnum k hg (polyRingDualCode k hg C) z =
      ∑ v : C'.euclideanDual, F v := by
    rw [completeWeightEnum_eq_sum k hg _ instDual, ← Equiv.sum_comp eDual]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [F, eDual]
  rw [hlhs, vec_poisson_summation k C' F, Nat.card_congr eC]
  congr 1
  rw [← Equiv.sum_comp eC, completeWeightEnum_eq_sum k hg _ instC]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hft : vecFourierTransform k F (φ x.1) =
      ∏ i : Fin n,
        ∑ r : Fin (k ^ g.natDegree),
          Complex.exp (2 * Real.pi * Complex.I *
            (((baseKDigits k g.natDegree (digitIndex k hg (x.1 i)) ⬝ᵥ
              baseKDigits k g.natDegree r).val : ℂ) / k)) * z r := by
    rw [vecFourierTransform_apply, ← Equiv.sum_comp φ.toEquiv]
    have hterm : ∀ y : Fin n → AdjoinRoot g,
        F (φ y) * zmodAddChar k (φ x.1 ⬝ᵥ φ y) =
        ∏ i : Fin n,
          (z (digitIndex k hg (y i)) *
            zmodAddChar k (coeffVec k hg (x.1 i) ⬝ᵥ coeffVec k hg (y i))) := by
      intro y
      have hF : F (φ y) = ∏ i : Fin n, z (digitIndex k hg (y i)) := by
        dsimp only [F]
        rw [φ.symm_apply_apply]
        exact prod_coordCount_eq k hg y z
      rw [hF, polyWordEquivVec_dotProduct, zmodAddChar_sum, ← Finset.prod_mul_distrib]
    calc
      ∑ y : Fin n → AdjoinRoot g, F (φ y) * zmodAddChar k (φ x.1 ⬝ᵥ φ y)
        = ∑ y : Fin n → AdjoinRoot g,
            ∏ i : Fin n,
              (z (digitIndex k hg (y i)) *
                zmodAddChar k (coeffVec k hg (x.1 i) ⬝ᵥ coeffVec k hg (y i))) :=
          Finset.sum_congr rfl fun y _ ↦ hterm y
      _ = ∏ i : Fin n,
            ∑ a : AdjoinRoot g,
              z (digitIndex k hg a) *
                zmodAddChar k (coeffVec k hg (x.1 i) ⬝ᵥ coeffVec k hg a) :=
          (Fintype.prod_sum
            (fun i (a : AdjoinRoot g) ↦
              z (digitIndex k hg a) *
                zmodAddChar k (coeffVec k hg (x.1 i) ⬝ᵥ coeffVec k hg a))).symm
      _ = ∏ i : Fin n,
            ∑ r : Fin (k ^ g.natDegree),
              Complex.exp (2 * Real.pi * Complex.I *
                (((baseKDigits k g.natDegree (digitIndex k hg (x.1 i)) ⬝ᵥ
                  baseKDigits k g.natDegree r).val : ℂ) / k)) * z r := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Equiv.sum_comp (adjoinRootDigitEquiv k hg).symm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hidx : digitIndex k hg ((adjoinRootDigitEquiv k hg).symm r) = r := by
            change (baseKDigitsEquiv k g.natDegree).symm
              ((coeffVecLinearEquiv k hg)
                ((coeffVecLinearEquiv k hg).symm ((baseKDigitsEquiv k g.natDegree) r))) = r
            rw [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply]
          have hcoeff_y : coeffVec k hg ((adjoinRootDigitEquiv k hg).symm r) =
              baseKDigits k g.natDegree r := by
            rw [← baseKDigits_digitIndex k hg, hidx]
          have hcoeff_x : coeffVec k hg (x.1 i) =
              baseKDigits k g.natDegree (digitIndex k hg (x.1 i)) :=
            (baseKDigits_digitIndex k hg (x.1 i)).symm
          rw [hidx, hcoeff_y, hcoeff_x, zmodAddChar_apply, mul_comm, mul_div_assoc]
  change vecFourierTransform k F (φ x.1) = _
  rw [hft, ← prod_coordCount_eq k hg x.1
    (fun l ↦ ∑ r : Fin (k ^ g.natDegree),
      Complex.exp (2 * Real.pi * Complex.I *
        (((baseKDigits k g.natDegree l ⬝ᵥ
          baseKDigits k g.natDegree r).val : ℂ) / k)) * z r)]

end PolyRingMacWilliams

end Papers.arxiv_2504_17589
