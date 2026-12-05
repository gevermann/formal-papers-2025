module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Papers.arxiv_2511_04775.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Inputization
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rectangular Matrix Multiplication Circuit Complexity and Exponents

Develops the rectangular matrix multiplication circuit complexity `rectMatMulSize` and exponent
`rectOmega K γ₁ γ₂ γ₃` (`main.tex:332`), bridging to
`Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`, establishing continuity, monotonicity,
block recursion, square-tiling bounds, and the unique balancing exponent $x \in (0, 1)$ of
Theorem 1.2 (`main.tex:218`).

## Main results

* `Papers.arxiv_2511_04775.rectMatMulSize_le_trivial`, `mul_le_rectMatMulSize`,
  `left_mul_le_rectMatMulSize_add`, `rectMatMulSize_mono`, `rectMatMulSize_tiling`: circuit-size
  bounds and block tiling.
* `Papers.arxiv_2511_04775.rectOmega_one_one_one`: exact agreement with
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`.
* `Papers.arxiv_2511_04775.admissibleRectExponent_of_rank`: rectangular block recursion.
* `Papers.arxiv_2511_04775.exists_rectMatMulSize_le_square_omega`: square-tiling bound.
* `Papers.arxiv_2511_04775.exists_unique_plus2k_exponent`: existence and uniqueness of the
  balancing exponent $x \in (0, 1)$ in Theorem 1.2 (`main.tex:218`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Circuits Cslib.Tensor Finset

/-! ### Rectangular arithmetic circuits: trivial bound, padding, lower bound, and tiling -/

section RectCircuits

variable {K : Type*}

private def rectLeftMatrix {n₁ n₂ n₃ : ℕ} (x : Fin (n₁ * n₂ + n₂ * n₃) → K) :
    Matrix (Fin n₁) (Fin n₂) K :=
  Matrix.of fun i j => x (Fin.castAdd (n₂ * n₃) (finProdFinEquiv (i, j)))

private def rectRightMatrix {n₁ n₂ n₃ : ℕ} (x : Fin (n₁ * n₂ + n₂ * n₃) → K) :
    Matrix (Fin n₂) (Fin n₃) K :=
  Matrix.of fun i j => x (Fin.natAdd (n₁ * n₂) (finProdFinEquiv (i, j)))

private theorem rectLeftMatrix_inputs {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K) :
    rectLeftMatrix (n₃ := n₃) (rectMatrixInputs K A B) = A := by
  ext i j
  simp only [rectLeftMatrix, Matrix.of_apply, rectMatrixInputs_eq_append, Fin.append_left,
    rectEntry_apply, Equiv.symm_apply_apply]

private theorem rectRightMatrix_inputs {n₁ n₂ n₃ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K) :
    rectRightMatrix (n₁ := n₁) (rectMatrixInputs K A B) = B := by
  ext i j
  simp only [rectRightMatrix, Matrix.of_apply, rectMatrixInputs_eq_append, Fin.append_right,
    rectEntry_apply, Equiv.symm_apply_apply]

private theorem rectMatrixInputs_left_right {n₁ n₂ n₃ : ℕ} (x : Fin (n₁ * n₂ + n₂ * n₃) → K) :
    rectMatrixInputs K (rectLeftMatrix (n₃ := n₃) x) (rectRightMatrix (n₁ := n₁) x) = x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [rectMatrixInputs_eq_append, Fin.append_left, rectEntry_apply, rectLeftMatrix,
      Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  · simp only [rectMatrixInputs_eq_append, Fin.append_right, rectEntry_apply, rectRightMatrix,
      Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem rectLeftMatrix_mem_inputs {n₁ n₂ n₃ : ℕ} (i : Fin n₁) (j : Fin n₂) :
    (fun x : Fin (n₁ * n₂ + n₂ * n₃) → K => rectLeftMatrix (n₃ := n₃) x i j) ∈
      inputs (n₁ * n₂ + n₂ * n₃) :=
  ⟨Fin.castAdd (n₂ * n₃) (finProdFinEquiv (i, j)), rfl⟩

private theorem rectRightMatrix_mem_inputs {n₁ n₂ n₃ : ℕ} (i : Fin n₂) (j : Fin n₃) :
    (fun x : Fin (n₁ * n₂ + n₂ * n₃) → K => rectRightMatrix (n₁ := n₁) x i j) ∈
      inputs (n₁ * n₂ + n₂ * n₃) :=
  ⟨Fin.natAdd (n₁ * n₂) (finProdFinEquiv (i, j)), rfl⟩

variable [CommSemiring K]

private def rectMatMulFun (n₁ n₂ n₃ : ℕ) (t : Fin (n₁ * n₃))
    (x : Fin (n₁ * n₂ + n₂ * n₃) → K) : K :=
  rectEntry K (rectLeftMatrix (n₃ := n₃) x * rectRightMatrix (n₁ := n₁) x) t

private theorem exists_computesRectMatMul_of_synthesis {n₁ n₂ n₃ cost : ℕ}
    (h : Synthesis (arithInterpretation K) (inputs (n₁ * n₂ + n₂ * n₃))
      (Set.range (rectMatMulFun (K := K) n₁ n₂ n₃)) cost) :
    ∃ C : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃),
      ComputesRectMatMul K C ∧ C.size ≤ cost := by
  obtain ⟨C, hC, hsize⟩ := h.exists_circuit_outputs
  refine ⟨C, fun A B => ?_, hsize⟩
  rw [hC]
  funext t
  simp only [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs]

private theorem rect_synthesis_zero {m : ℕ} {s : Set ((Fin m → K) → K)} :
    Synthesis (arithInterpretation K) s {fun _ => (0 : K)} 1 :=
  Synthesis.arith_const (constant := id) (0 : K)

private theorem rect_synthesis_const_mul {m : ℕ} {s : Set ((Fin m → K) → K)} (a : K)
    {f : (Fin m → K) → K} (hf : f ∈ s) :
    Synthesis (arithInterpretation K) s {fun x => a * f x} 2 :=
  Synthesis.combine (Synthesis.arith_const (constant := id) a) (Synthesis.of_mem hf)
    (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))

/-- Trivial schoolbook circuit for `n₁ × n₂ × n₃` matrix multiplication of size at most
`2 * n₁ * n₂ * n₃ + 1`. -/
theorem exists_rectMatMul_trivial (n₁ n₂ n₃ : ℕ) :
    ∃ C : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃),
      ComputesRectMatMul K C ∧ C.size ≤ 2 * n₁ * n₂ * n₃ + 1 := by
  refine exists_computesRectMatMul_of_synthesis (K := K) ?_
  have h0 : (fun _ => (0 : K)) ∈ inputs (n₁ * n₂ + n₂ * n₃) ∪ {fun _ => (0 : K)} :=
    Set.mem_union_right _ rfl
  have hentry (t : Fin (n₁ * n₃)) :
      Synthesis (arithInterpretation K) (inputs (n₁ * n₂ + n₂ * n₃) ∪ {fun _ => (0 : K)})
        {rectMatMulFun (K := K) n₁ n₂ n₃ t} (n₂ * 2) := by
    have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin n₂))
      (fun j x => rectLeftMatrix (n₃ := n₃) x (finProdFinEquiv.symm t).1 j *
        rectRightMatrix (n₁ := n₁) x j (finProdFinEquiv.symm t).2) (fun _ => 1) h0 fun j _ =>
      Synthesis.arith_mul (Set.mem_union_left _ (rectLeftMatrix_mem_inputs _ _))
        (Set.mem_union_left _ (rectRightMatrix_mem_inputs _ _))
    refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by simp)
    funext x
    simp only [rectMatMulFun, rectEntry_apply, Matrix.mul_apply]
  have := rect_synthesis_zero.trans (Synthesis.family _ _ hentry)
  refine this.mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hring : n₁ * n₃ * (n₂ * 2) = 2 * n₁ * n₂ * n₃ := by ring
  omega

/-- Upper bound `rectMatMulSize K n₁ n₂ n₃ ≤ 2 * n₁ * n₂ * n₃ + 1`. -/
theorem rectMatMulSize_le_trivial (n₁ n₂ n₃ : ℕ) :
    rectMatMulSize K n₁ n₂ n₃ ≤ 2 * n₁ * n₂ * n₃ + 1 :=
  Nat.sInf_le (exists_rectMatMul_trivial (K := K) n₁ n₂ n₃)

/-- An optimal arithmetic circuit achieving `rectMatMulSize K n₁ n₂ n₃` exists. -/
theorem exists_circuit_rectMatMulSize (n₁ n₂ n₃ : ℕ) :
    ∃ C : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃),
      ComputesRectMatMul K C ∧ C.size ≤ rectMatMulSize K n₁ n₂ n₃ :=
  Nat.sInf_mem (s := { s : ℕ | ∃ C : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃),
    ComputesRectMatMul K C ∧ C.size ≤ s })
    ⟨2 * n₁ * n₂ * n₃ + 1, exists_rectMatMul_trivial (K := K) n₁ n₂ n₃⟩

/-- Upper bound on `rectMatMulSize` from any valid circuit. -/
theorem rectMatMulSize_le_of_circuit {n₁ n₂ n₃ s : ℕ}
    {C : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃)}
    (hC : ComputesRectMatMul K C) (hs : C.size ≤ s) :
    rectMatMulSize K n₁ n₂ n₃ ≤ s :=
  Nat.sInf_le ⟨C, hC, hs⟩

private def rectPadMatrix {m n : ℕ} (M N : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin M) (Fin N) K :=
  Matrix.of fun i j => if h : i.val < m ∧ j.val < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

private theorem rectPadMatrix_castLE {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N)
    (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    rectPadMatrix M N A (Fin.castLE hm i) (Fin.castLE hn j) = A i j := by
  rw [rectPadMatrix, Matrix.of_apply, dite_eq_left ⟨i.isLt, j.isLt⟩]
  rfl

private theorem rectPadMatrix_mul {n₁ n₂ n₃ N₁ N₂ N₃ : ℕ}
    (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂) (h₃ : n₃ ≤ N₃)
    (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K)
    (i : Fin n₁) (k : Fin n₃) :
    (rectPadMatrix N₁ N₂ A * rectPadMatrix N₂ N₃ B) (Fin.castLE h₁ i) (Fin.castLE h₃ k) =
      (A * B) i k := by
  simp only [Matrix.mul_apply]
  symm
  calc ∑ j : Fin n₂, A i j * B j k
      = ∑ j : Fin n₂, rectPadMatrix N₁ N₂ A (Fin.castLE h₁ i) (Fin.castLE h₂ j) *
          rectPadMatrix N₂ N₃ B (Fin.castLE h₂ j) (Fin.castLE h₃ k) := by
        simp only [rectPadMatrix_castLE]
    _ = ∑ j ∈ (Finset.univ : Finset (Fin n₂)).map (Fin.castLEEmb h₂),
          rectPadMatrix N₁ N₂ A (Fin.castLE h₁ i) j *
            rectPadMatrix N₂ N₃ B j (Fin.castLE h₃ k) := by
        rw [Finset.sum_map]
        rfl
    _ = ∑ j : Fin N₂, rectPadMatrix N₁ N₂ A (Fin.castLE h₁ i) j *
          rectPadMatrix N₂ N₃ B j (Fin.castLE h₃ k) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hjn : ¬ j.val < n₂ := fun h =>
          hj (Finset.mem_map.2 ⟨⟨j.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [rectPadMatrix, hjn]

/-- Zero-padding monotonicity of `rectMatMulSize`. -/
theorem rectMatMulSize_mono {n₁ n₂ n₃ N₁ N₂ N₃ : ℕ}
    (h₁ : n₁ ≤ N₁) (h₂ : n₂ ≤ N₂) (h₃ : n₃ ≤ N₃) :
    rectMatMulSize K n₁ n₂ n₃ ≤ rectMatMulSize K N₁ N₂ N₃ + 1 := by
  classical
  obtain ⟨C, hC, hCs⟩ := exists_circuit_rectMatMulSize (K := K) N₁ N₂ N₃
  suffices h : ∃ C' : Circuit (arithSignature K) (n₁ * n₂ + n₂ * n₃) (n₁ * n₃),
      ComputesRectMatMul K C' ∧ C'.size ≤ C.size + 1 by
    obtain ⟨C', hC', hC's⟩ := h
    exact rectMatMulSize_le_of_circuit hC' (hC's.trans (Nat.add_le_add_right hCs 1))
  refine exists_computesRectMatMul_of_synthesis (K := K) ?_
  let g : Fin (N₁ * N₂ + N₂ * N₃) → (Fin (n₁ * n₂ + n₂ * n₃) → K) → K := fun idx x =>
    rectMatrixInputs K (rectPadMatrix N₁ N₂ (rectLeftMatrix (n₃ := n₃) x))
      (rectPadMatrix N₂ N₃ (rectRightMatrix (n₁ := n₁) x)) idx
  have hg : ∀ idx, g idx ∈ inputs (n₁ * n₂ + n₂ * n₃) ∪ {fun _ => (0 : K)} := by
    intro idx
    refine Fin.addCases (fun idx => ?_) (fun idx => ?_) idx
    · by_cases h : (finProdFinEquiv.symm idx).1.val < n₁ ∧ (finProdFinEquiv.symm idx).2.val < n₂
      · refine Set.mem_union_left _ ?_
        convert rectLeftMatrix_mem_inputs (K := K) (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
          ⟨_, h.1⟩ ⟨_, h.2⟩ using 1
        funext x
        simp only [g, rectMatrixInputs_eq_append, Fin.append_left, rectEntry_apply, rectPadMatrix,
          Matrix.of_apply, dite_eq_left h]
      · exact Or.inr (funext fun x => by
          simp only [g, rectMatrixInputs_eq_append, Fin.append_left, rectEntry_apply, rectPadMatrix,
            Matrix.of_apply, dite_eq_right h])
    · by_cases h : (finProdFinEquiv.symm idx).1.val < n₂ ∧ (finProdFinEquiv.symm idx).2.val < n₃
      · refine Set.mem_union_left _ ?_
        convert rectRightMatrix_mem_inputs (K := K) (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
          ⟨_, h.1⟩ ⟨_, h.2⟩ using 1
        funext x
        simp only [g, rectMatrixInputs_eq_append, Fin.append_right, rectEntry_apply, rectPadMatrix,
          Matrix.of_apply, dite_eq_left h]
      · exact Or.inr (funext fun x => by
          simp only [g, rectMatrixInputs_eq_append, Fin.append_right, rectEntry_apply,
            rectPadMatrix, Matrix.of_apply, dite_eq_right h])
  have := rect_synthesis_zero.comp (Synthesis.circuit (I := arithInterpretation K) C g hg)
  refine this.mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨t, rfl⟩
  refine Set.mem_union_right _ ⟨finProdFinEquiv
    (Fin.castLE h₁ (finProdFinEquiv.symm t).1, Fin.castLE h₃ (finProdFinEquiv.symm t).2), ?_⟩
  funext x
  beta_reduce
  have h1 : (fun idx => g idx x) =
      rectMatrixInputs K (rectPadMatrix N₁ N₂ (rectLeftMatrix (n₃ := n₃) x))
        (rectPadMatrix N₂ N₃ (rectRightMatrix (n₁ := n₁) x)) := rfl
  rw [h1, hC]
  simp only [rectMatMulFun, rectEntry_apply, Equiv.symm_apply_apply]
  exact rectPadMatrix_mul h₁ h₂ h₃ _ _ _ _

/-- Output-size lower bound: when `1 ≤ n₂` and `K` is nontrivial, `n₁ * n₃ ≤ rectMatMulSize`. -/
theorem mul_le_rectMatMulSize [Nontrivial K] {n₁ n₂ n₃ : ℕ} (h₂ : 1 ≤ n₂) :
    n₁ * n₃ ≤ rectMatMulSize K n₁ n₂ n₃ := by
  obtain ⟨C, hC, hCs⟩ := exists_circuit_rectMatMulSize (K := K) n₁ n₂ n₃
  have h0 : Fin n₂ := ⟨0, h₂⟩
  have hinj : Function.Injective (rectMatMulFun (K := K) n₁ n₂ n₃) := by
    intro t t' htt'
    by_contra hne
    have key (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K) :
        rectEntry K (A * B) t = rectEntry K (A * B) t' := by
      simpa [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs] using
        congrFun htt' (rectMatrixInputs K A B)
    let A : Matrix (Fin n₁) (Fin n₂) K :=
      Matrix.of fun a b => if a = (finProdFinEquiv.symm t).1 ∧ b = h0 then 1 else 0
    let B : Matrix (Fin n₂) (Fin n₃) K :=
      Matrix.of fun b c => if b = h0 ∧ c = (finProdFinEquiv.symm t).2 then 1 else 0
    have hAB := key A B
    have hlhs : rectEntry K (A * B) t = 1 := by
      simp [rectEntry_apply, Matrix.mul_apply, A, B]
    have hrhs : rectEntry K (A * B) t' = 0 := by
      have hne' : finProdFinEquiv.symm t' ≠ finProdFinEquiv.symm t :=
        fun h => hne (finProdFinEquiv.symm.injective h).symm
      simp only [rectEntry_apply, Matrix.mul_apply, A, B, Matrix.of_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : (finProdFinEquiv.symm t').1 = (finProdFinEquiv.symm t).1 ∧ j = h0
      · have h2 : (finProdFinEquiv.symm t').2 ≠ (finProdFinEquiv.symm t).2 := fun heq =>
          hne' (Prod.ext h1.1 heq)
        have h1' : ¬ (j = h0 ∧ (finProdFinEquiv.symm t').2 = (finProdFinEquiv.symm t).2) :=
          fun h => h2 h.2
        rw [ite_eq_left h1, ite_eq_right h1', mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [hlhs, hrhs] at hAB
    exact one_ne_zero hAB
  have hne_in : ∀ t (idx : Fin (n₁ * n₂ + n₂ * n₃)),
      rectMatMulFun (K := K) n₁ n₂ n₃ t ≠ fun x => x idx := by
    intro t idx h
    have key (A : Matrix (Fin n₁) (Fin n₂) K) (B : Matrix (Fin n₂) (Fin n₃) K) :
        rectEntry K (A * B) t = rectMatrixInputs K A B idx := by
      simpa [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs] using
        congrFun h (rectMatrixInputs K A B)
    revert key
    refine Fin.addCases (fun i => ?_) (fun i => ?_) idx <;> intro key
    · have := key (Matrix.of fun _ _ => 1) 0
      simp only [Matrix.mul_zero, rectEntry_apply, Matrix.zero_apply, rectMatrixInputs_eq_append,
        Fin.append_left, Matrix.of_apply] at this
      exact zero_ne_one this
    · have := key 0 (Matrix.of fun _ _ => 1)
      simp only [Matrix.zero_mul, rectEntry_apply, Matrix.zero_apply, rectMatrixInputs_eq_append,
        Fin.append_right, Matrix.of_apply] at this
      exact zero_ne_one this
  have hcomp : C.Computes (arithInterpretation K)
      fun x t => rectMatMulFun (K := K) n₁ n₂ n₃ t x := fun x => by
    rw [← rectMatrixInputs_left_right x, hC]
    funext t
    simp [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs]
  have hcard := (card_nonInputComponents_le_ecomplexity (arithInterpretation K)
    fun x t => rectMatMulFun (K := K) n₁ n₂ n₃ t x).trans (ecomplexity_le_of_computes C hcomp)
  rw [card_nonInputComponents_eq hinj hne_in] at hcard
  have hle : n₁ * n₃ ≤ C.size := by exact_mod_cast hcard
  exact hle.trans hCs

/-- Left-input lower bound: when `1 ≤ n₃` and `K` is nontrivial, every entry of the left matrix
lies in `C.inputSupport`, so `n₁ * n₂ ≤ n₁ * n₃ + rectMatMulSize K n₁ n₂ n₃`. -/
theorem left_mul_le_rectMatMulSize_add [Nontrivial K] {n₁ n₂ n₃ : ℕ} (h₃ : 1 ≤ n₃) :
    n₁ * n₂ ≤ n₁ * n₃ + rectMatMulSize K n₁ n₂ n₃ := by
  classical
  obtain ⟨C, hC, hCs⟩ := exists_circuit_rectMatMulSize (K := K) n₁ n₂ n₃
  have hcard : C.inputSupport.card ≤ n₁ * n₃ + C.size := by
    simpa using C.card_inputSupport_le_size C.fanInAtMost_two_arith
  have hsub : (Finset.univ : Finset (Fin (n₁ * n₂))).map (Fin.castAddEmb (n₂ * n₃)) ⊆
      C.inputSupport := by
    intro idx hidx
    rw [Finset.mem_map] at hidx
    obtain ⟨t, -, rfl⟩ := hidx
    by_contra hmem
    set i0 : Fin n₁ := (finProdFinEquiv.symm t).1
    set j0 : Fin n₂ := (finProdFinEquiv.symm t).2
    set k0 : Fin n₃ := ⟨0, h₃⟩
    let A0 : Matrix (Fin n₁) (Fin n₂) K := 0
    let A1 : Matrix (Fin n₁) (Fin n₂) K := Matrix.of fun i j => if i = i0 ∧ j = j0 then 1 else 0
    let B : Matrix (Fin n₂) (Fin n₃) K := Matrix.of fun j k => if j = j0 ∧ k = k0 then 1 else 0
    have hdep := C.dependsOn_eval (arithInterpretation K)
    have hagree : ∀ w ∈ (C.inputSupport : Set (Fin (n₁ * n₂ + n₂ * n₃))),
        rectMatrixInputs K A0 B w = rectMatrixInputs K A1 B w := by
      intro w hw
      have hwne : w ≠ Fin.castAddEmb (n₂ * n₃) t := fun heq => hmem (heq ▸ hw)
      revert hwne
      refine Fin.addCases (fun s hwne => ?_) (fun s _ => ?_) w
      · have hst : s ≠ t := fun heq => hwne (by rw [heq]; rfl)
        have hpair : finProdFinEquiv.symm s ≠ (i0, j0) := fun heq =>
          hst (finProdFinEquiv.symm.injective (by simpa [i0, j0] using heq))
        simp only [rectMatrixInputs_eq_append, Fin.append_left, rectEntry_apply, A0, A1,
          Matrix.zero_apply, Matrix.of_apply]
        have hnot : ¬ ((finProdFinEquiv.symm s).1 = i0 ∧ (finProdFinEquiv.symm s).2 = j0) :=
          fun h => hpair (Prod.ext h.1 h.2)
        rw [ite_eq_right hnot]
      · simp [rectMatrixInputs_eq_append, Fin.append_right]
    have heq := congrFun (hdep hagree) (finProdFinEquiv (i0, k0))
    rw [hC A0 B, hC A1 B] at heq
    have h0 : rectEntry K (A0 * B) (finProdFinEquiv (i0, k0)) = 0 := by
      simp [rectEntry_apply, A0]
    have h1 : rectEntry K (A1 * B) (finProdFinEquiv (i0, k0)) = 1 := by
      simp [rectEntry_apply, Matrix.mul_apply, A1, B]
    rw [h0, h1] at heq
    exact zero_ne_one heq
  have hle : n₁ * n₂ ≤ C.inputSupport.card := by
    simpa [Finset.card_map] using Finset.card_le_card hsub
  omega

/-- Rectangular block step: a rank-`r` bilinear algorithm for `p₁ × p₂ × p₃` matrices composes
with a circuit for `m₁ × m₂ × m₃` matrices. -/
theorem rectMatMulSize_block_mul {p₁ p₂ p₃ m₁ m₂ m₃ r : ℕ}
    (hr : Tensor.Rank r (Tensor.mm p₁ p₂ p₃ : Tensor K _ _ _)) :
    rectMatMulSize K (p₁ * m₁) (p₂ * m₂) (p₃ * m₃) ≤
      r * rectMatMulSize K m₁ m₂ m₃ +
        3 * r * (p₁ * p₂ * (m₁ * m₂) + p₂ * p₃ * (m₂ * m₃) + p₁ * p₃ * (m₁ * m₃)) + 1 := by
  classical
  obtain ⟨C, hC, hCs⟩ := exists_circuit_rectMatMulSize (K := K) m₁ m₂ m₃
  obtain ⟨α, β, γ, hid0⟩ := hr
  have hid : ∀ (A : Fin p₁ × Fin p₂ → K) (B : Fin p₂ × Fin p₃ → K) (c : Fin p₁ × Fin p₃),
      ∑ j : Fin p₂, A (c.1, j) * B (j, c.2) =
        ∑ ν : Fin r, γ c ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y)) := by
    intro A B c
    have h := congrFun (congrArg (fun T : Tensor K _ _ _ => T.bil A B) hid0) c
    simp only [bil_restrict, bil_mm] at h
    have hunit : ∀ (u w : Fin r → K) (ν : Fin r),
        (unit r : Tensor K _ _ _).bil u w ν = u ν * w ν := fun u w ν => by
      simp [Tensor.bil, unit_apply, ite_and, ite_mul, Finset.sum_ite_eq']
    simpa [hunit, Matrix.mulVec, dotProduct] using h.symm
  let encA (ν : Fin r) (A : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K) :
      Matrix (Fin m₁) (Fin m₂) K :=
    Matrix.of fun a l => ∑ p : Fin p₁ × Fin p₂,
      α ν p * A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l))
  let encB (ν : Fin r) (B : Matrix (Fin (p₂ * m₂)) (Fin (p₃ * m₃)) K) :
      Matrix (Fin m₂) (Fin m₃) K :=
    Matrix.of fun l b => ∑ q : Fin p₂ × Fin p₃,
      β ν q * B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b))
  have hmul_eq : ∀ (A : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
      (B : Matrix (Fin (p₂ * m₂)) (Fin (p₃ * m₃)) K)
      (i : Fin p₁) (k : Fin p₃) (a : Fin m₁) (b : Fin m₃),
      (A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
        ∑ ν : Fin r, γ (i, k) ν * (encA ν A * encB ν B) a b := by
    intro A B i k a b
    have h1 : (A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
        ∑ l : Fin m₂, ∑ j : Fin p₂,
          A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, l)) *
            B (finProdFinEquiv (j, l)) (finProdFinEquiv (k, b)) := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have h2 : ∀ ν, (encA ν A * encB ν B) a b =
        ∑ l : Fin m₂,
          (∑ p : Fin p₁ × Fin p₂,
            α ν p * A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l))) *
          (∑ q : Fin p₂ × Fin p₃,
            β ν q * B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b))) := fun ν => by
      simp only [Matrix.mul_apply, encA, encB, Matrix.of_apply]
    simp only [h1, h2]
    conv_rhs => enter [2, ν]; rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ =>
      hid (fun p => A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l)))
        (fun q => B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b))) (i, k)
  let N := p₁ * m₁ * (p₂ * m₂) + p₂ * m₂ * (p₃ * m₃)
  let encIn (ν : Fin r) (idx : Fin (m₁ * m₂ + m₂ * m₃)) (x : Fin N → K) : K :=
    rectMatrixInputs K (encA ν (rectLeftMatrix (n₃ := p₃ * m₃) x))
      (encB ν (rectRightMatrix (n₁ := p₁ * m₁) x)) idx
  let blkP (ν : Fin r) (t : Fin (m₁ * m₃)) (x : Fin N → K) : K :=
    rectEntry K (encA ν (rectLeftMatrix (n₃ := p₃ * m₃) x) *
      encB ν (rectRightMatrix (n₁ := p₁ * m₁) x)) t
  have hsyn : Synthesis (arithInterpretation K) (inputs N)
      (Set.range (rectMatMulFun (K := K) (p₁ * m₁) (p₂ * m₂) (p₃ * m₃)))
      (r * C.size +
        3 * r * (p₁ * p₂ * (m₁ * m₂) + p₂ * p₃ * (m₂ * m₃) + p₁ * p₃ * (m₁ * m₃)) + 1) := by
    let s₀ := inputs N (U := K)
    let s₁ : Set ((Fin N → K) → K) := {fun _ => 0}
    let s₂L := Set.range fun p : Fin r × Fin (m₁ * m₂) =>
      encIn p.1 (Fin.castAdd (m₂ * m₃) p.2)
    let s₂R := Set.range fun p : Fin r × Fin (m₂ * m₃) =>
      encIn p.1 (Fin.natAdd (m₁ * m₂) p.2)
    let s₃ := ⋃ ν : Fin r, Set.range (blkP ν)
    have S₀ : Synthesis (arithInterpretation K) s₀ s₁ 1 := rect_synthesis_zero
    have h0_1 : (fun _ => (0 : K)) ∈ s₀ ∪ s₁ := Set.mem_union_right _ rfl
    have S₁L : Synthesis (arithInterpretation K) (s₀ ∪ s₁) s₂L
        (∑ _p : Fin r × Fin (m₁ * m₂), ∑ _q : Fin p₁ × Fin p₂, (2 + 1)) := by
      refine Synthesis.family _ _ fun ⟨ν, idx⟩ => ?_
      have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin p₁ × Fin p₂))
        (fun q x => α ν q * rectLeftMatrix (n₃ := p₃ * m₃) x
          (finProdFinEquiv (q.1, (finProdFinEquiv.symm idx).1))
          (finProdFinEquiv (q.2, (finProdFinEquiv.symm idx).2)))
        (fun _ => 2) h0_1 fun q _ =>
          rect_synthesis_const_mul (α ν q) (Set.mem_union_left _ (rectLeftMatrix_mem_inputs _ _))
      refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext x
      simp only [encIn, rectMatrixInputs_eq_append, Fin.append_left, rectEntry_apply, encA,
        Matrix.of_apply]
    have h0_2 : (fun _ => (0 : K)) ∈ s₀ ∪ (s₁ ∪ s₂L) :=
      Or.inr (Or.inl rfl)
    have S₁R : Synthesis (arithInterpretation K) (s₀ ∪ (s₁ ∪ s₂L)) s₂R
        (∑ _p : Fin r × Fin (m₂ * m₃), ∑ _q : Fin p₂ × Fin p₃, (2 + 1)) := by
      refine Synthesis.family _ _ fun ⟨ν, idx⟩ => ?_
      have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin p₂ × Fin p₃))
        (fun q x => β ν q * rectRightMatrix (n₁ := p₁ * m₁) x
          (finProdFinEquiv (q.1, (finProdFinEquiv.symm idx).1))
          (finProdFinEquiv (q.2, (finProdFinEquiv.symm idx).2)))
        (fun _ => 2) h0_2 fun q _ =>
          rect_synthesis_const_mul (β ν q) (Set.mem_union_left _ (rectRightMatrix_mem_inputs _ _))
      refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext x
      simp only [encIn, rectMatrixInputs_eq_append, Fin.append_right, rectEntry_apply, encB,
        Matrix.of_apply]
    have henc : ∀ ν idx, encIn ν idx ∈ s₀ ∪ (s₁ ∪ s₂L ∪ s₂R) := fun ν idx =>
      Fin.addCases
        (fun j => Or.inr (Or.inl (Or.inr ⟨(ν, j), rfl⟩)))
        (fun j => Or.inr (Or.inr ⟨(ν, j), rfl⟩)) idx
    have S₂ : Synthesis (arithInterpretation K) (s₀ ∪ (s₁ ∪ s₂L ∪ s₂R)) s₃
        (∑ _ν : Fin r, C.size) := by
      refine Synthesis.iUnion _ _ fun ν => ?_
      have := Synthesis.circuit (I := arithInterpretation K) C (encIn ν) (henc ν)
      refine this.mono Set.Subset.rfl (le_of_eq ?_) le_rfl
      congr 1 with t x : 2
      simp only [blkP]
      rw [← congrFun (hC (encA ν (rectLeftMatrix (n₃ := p₃ * m₃) x))
        (encB ν (rectRightMatrix (n₁ := p₁ * m₁) x))) t]
    have h0_3 : (fun _ => (0 : K)) ∈ s₀ ∪ (s₁ ∪ s₂L ∪ s₂R ∪ s₃) :=
      Or.inr (Or.inl (Or.inl (Or.inl rfl)))
    have hbp : ∀ ν t, blkP ν t ∈ s₀ ∪ (s₁ ∪ s₂L ∪ s₂R ∪ s₃) := fun ν t =>
      Or.inr (Or.inr (Set.mem_iUnion.2 ⟨ν, t, rfl⟩))
    have S₃ : Synthesis (arithInterpretation K) (s₀ ∪ (s₁ ∪ s₂L ∪ s₂R ∪ s₃))
        (Set.range (rectMatMulFun (K := K) (p₁ * m₁) (p₂ * m₂) (p₃ * m₃)))
        (∑ _t : Fin (p₁ * m₁ * (p₃ * m₃)), ∑ _ν : Fin r, (2 + 1)) := by
      refine Synthesis.family _ _ fun t => ?_
      have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin r))
        (fun ν x => γ ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1,
            (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1) ν *
          blkP ν (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2,
            (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2)) x)
        (fun _ => 2) h0_3 fun ν _ => rect_synthesis_const_mul _ (hbp ν _)
      refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext x
      simp only [rectMatMulFun, blkP, rectEntry_apply, Equiv.symm_apply_apply]
      conv_lhs =>
        rw [← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).1,
          ← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).2]
      exact hmul_eq _ _ _ _ _ _
    have hcomp := (((S₀.comp S₁L).comp S₁R).comp S₂).comp S₃
    refine hcomp.mono Set.Subset.rfl Set.subset_union_right ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have hring :
        1 + r * (m₁ * m₂) * (p₁ * p₂ * (2 + 1)) + r * (m₂ * m₃) * (p₂ * p₃ * (2 + 1)) +
          r * C.size + p₁ * m₁ * (p₃ * m₃) * (r * (2 + 1)) =
        r * C.size +
          3 * r * (p₁ * p₂ * (m₁ * m₂) + p₂ * p₃ * (m₂ * m₃) + p₁ * p₃ * (m₁ * m₃)) + 1 := by
      ring
    exact hring.le
  obtain ⟨C', hC', hC's⟩ := exists_computesRectMatMul_of_synthesis hsyn
  refine rectMatMulSize_le_of_circuit hC' (hC's.trans ?_)
  have := Nat.mul_le_mul_left r hCs
  omega

/-- Block tiling: multiplying `(p₁ * m₁) × (p₂ * m₂) × (p₃ * m₃)` via `p₁ * p₂ * p₃` calls to
`m₁ × m₂ × m₃`. -/
theorem rectMatMulSize_tiling (p₁ p₂ p₃ m₁ m₂ m₃ : ℕ) :
    rectMatMulSize K (p₁ * m₁) (p₂ * m₂) (p₃ * m₃) ≤
      p₁ * p₂ * p₃ * rectMatMulSize K m₁ m₂ m₃ +
        3 * (p₁ * p₂ * p₃) * (p₁ * p₂ * (m₁ * m₂) + p₂ * p₃ * (m₂ * m₃) + p₁ * p₃ * (m₁ * m₃)) +
        1 :=
  rectMatMulSize_block_mul (K := K) (Tensor.rank_mm p₁ p₂ p₃)

/-- Lightweight additive block tiling: `p₁ * p₂ * p₃` copies of `m₁ × m₂ × m₃` with
`O(p₁ p₂ p₃ m₁ m₃)` additions. -/
theorem rectMatMulSize_tiling_tight (p₁ p₂ p₃ m₁ m₂ m₃ : ℕ) :
    rectMatMulSize K (p₁ * m₁) (p₂ * m₂) (p₃ * m₃) ≤
      p₁ * p₂ * p₃ * rectMatMulSize K m₁ m₂ m₃ + p₁ * p₃ * (m₁ * m₃) * p₂ + 1 := by
  classical
  obtain ⟨C, hC, hCs⟩ := exists_circuit_rectMatMulSize (K := K) m₁ m₂ m₃
  let N := p₁ * m₁ * (p₂ * m₂) + p₂ * m₂ * (p₃ * m₃)
  let blkA (i : Fin p₁) (j : Fin p₂) (A : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K) :
      Matrix (Fin m₁) (Fin m₂) K :=
    Matrix.of fun a l => A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, l))
  let blkB (j : Fin p₂) (k : Fin p₃) (B : Matrix (Fin (p₂ * m₂)) (Fin (p₃ * m₃)) K) :
      Matrix (Fin m₂) (Fin m₃) K :=
    Matrix.of fun l b => B (finProdFinEquiv (j, l)) (finProdFinEquiv (k, b))
  let blkIn (i : Fin p₁) (j : Fin p₂) (k : Fin p₃) (idx : Fin (m₁ * m₂ + m₂ * m₃))
      (x : Fin N → K) : K :=
    rectMatrixInputs K (blkA i j (rectLeftMatrix (n₃ := p₃ * m₃) x))
      (blkB j k (rectRightMatrix (n₁ := p₁ * m₁) x)) idx
  let blkOut (i : Fin p₁) (j : Fin p₂) (k : Fin p₃) (t : Fin (m₁ * m₃)) (x : Fin N → K) : K :=
    rectEntry K (blkA i j (rectLeftMatrix (n₃ := p₃ * m₃) x) *
      blkB j k (rectRightMatrix (n₁ := p₁ * m₁) x)) t
  have hsyn : Synthesis (arithInterpretation K) (inputs N)
      (Set.range (rectMatMulFun (K := K) (p₁ * m₁) (p₂ * m₂) (p₃ * m₃)))
      (p₁ * p₂ * p₃ * C.size + p₁ * p₃ * (m₁ * m₃) * p₂ + 1) := by
    let s₀ := inputs N (U := K)
    let s₁ : Set ((Fin N → K) → K) := {fun _ => 0}
    let s₂ := ⋃ p : Fin p₁ × Fin p₂ × Fin p₃, Set.range (blkOut p.1 p.2.1 p.2.2)
    have S₀ : Synthesis (arithInterpretation K) s₀ s₁ 1 := rect_synthesis_zero
    have hbin : ∀ i j k idx, blkIn i j k idx ∈ s₀ ∪ s₁ := fun i j k idx =>
      Fin.addCases
        (fun idx => Set.mem_union_left _ (by
          simpa only [blkIn, rectMatrixInputs_eq_append, Fin.append_left, rectEntry_apply, blkA,
            Matrix.of_apply]
            using rectLeftMatrix_mem_inputs (K := K) (n₁ := p₁ * m₁) (n₂ := p₂ * m₂)
              (n₃ := p₃ * m₃) (finProdFinEquiv (i, (finProdFinEquiv.symm idx).1))
              (finProdFinEquiv (j, (finProdFinEquiv.symm idx).2))))
        (fun idx => Set.mem_union_left _ (by
          simpa only [blkIn, rectMatrixInputs_eq_append, Fin.append_right, rectEntry_apply, blkB,
            Matrix.of_apply]
            using rectRightMatrix_mem_inputs (K := K) (n₁ := p₁ * m₁) (n₂ := p₂ * m₂)
              (n₃ := p₃ * m₃) (finProdFinEquiv (j, (finProdFinEquiv.symm idx).1))
              (finProdFinEquiv (k, (finProdFinEquiv.symm idx).2)))) idx
    have S₁ : Synthesis (arithInterpretation K) (s₀ ∪ s₁) s₂
        (∑ _p : Fin p₁ × Fin p₂ × Fin p₃, C.size) := by
      refine Synthesis.iUnion _ _ fun ⟨i, j, k⟩ => ?_
      have := Synthesis.circuit (I := arithInterpretation K) C (blkIn i j k) (hbin i j k)
      refine this.mono Set.Subset.rfl (le_of_eq ?_) le_rfl
      congr 1 with t x : 2
      simp only [blkOut]
      rw [← congrFun (hC (blkA i j (rectLeftMatrix (n₃ := p₃ * m₃) x))
        (blkB j k (rectRightMatrix (n₁ := p₁ * m₁) x))) t]
    have h0_2 : (fun _ => (0 : K)) ∈ s₀ ∪ (s₁ ∪ s₂) := Or.inr (Or.inl rfl)
    have hbo : ∀ i j k t, blkOut i j k t ∈ s₀ ∪ (s₁ ∪ s₂) := fun i j k t =>
      Or.inr (Or.inr (Set.mem_iUnion.2 ⟨(i, j, k), t, rfl⟩))
    have S₂ : Synthesis (arithInterpretation K) (s₀ ∪ (s₁ ∪ s₂))
        (Set.range (rectMatMulFun (K := K) (p₁ * m₁) (p₂ * m₂) (p₃ * m₃)))
        (∑ _t : Fin (p₁ * m₁ * (p₃ * m₃)), ∑ _j : Fin p₂, (0 + 1)) := by
      refine Synthesis.family _ _ fun t => ?_
      have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin p₂))
        (fun j x => blkOut (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1 j
          (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1
          (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2,
            (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2)) x)
        (fun _ => 0) h0_2 fun j _ => Synthesis.of_mem (hbo _ _ _ _)
      refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
      funext x
      simp only [rectMatMulFun, blkOut, rectEntry_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
        blkA, blkB, Matrix.of_apply]
      conv_lhs =>
        rw [← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).1,
          ← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).2]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hcomp := (S₀.comp S₁).comp S₂
    refine hcomp.mono Set.Subset.rfl Set.subset_union_right ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    have hring : 1 + p₁ * (p₂ * p₃) * C.size + p₁ * m₁ * (p₃ * m₃) * (p₂ * (0 + 1)) =
        p₁ * p₂ * p₃ * C.size + p₁ * p₃ * (m₁ * m₃) * p₂ + 1 := by ring
    exact hring.le
  obtain ⟨C', hC', hC's⟩ := exists_computesRectMatMul_of_synthesis hsyn
  refine rectMatMulSize_le_of_circuit hC' (hC's.trans ?_)
  have := Nat.mul_le_mul_left (p₁ * p₂ * p₃) hCs
  omega

end RectCircuits

/-! ### Rectangular exponent `rectOmega` and calculus -/

section ExponentTheory

variable {K : Type*} [CommSemiring K]

/-- `AdmissibleRectExponent` is monotone in `τ`. -/
theorem AdmissibleRectExponent.mono {γ₁ γ₂ γ₃ τ τ' : ℝ}
    (h : AdmissibleRectExponent K γ₁ γ₂ γ₃ τ) (hτ : τ ≤ τ') :
    AdmissibleRectExponent K γ₁ γ₂ γ₃ τ' := by
  intro ε hε
  obtain ⟨c, hc, hC⟩ := h ε hε
  refine ⟨c, hc, fun n hn => (hC n hn).trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

private theorem ceil_rpow_le_two_mul {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ γ := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hn) hγ
  have hlt : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) < (n : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

/-- Trivial cubic-like admissibility `γ₁ + γ₂ + γ₃` for circuit exponents. -/
theorem admissibleRectExponent_sum {γ₁ γ₂ γ₃ : ℝ} (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (h₃ : 0 ≤ γ₃) :
    AdmissibleRectExponent K γ₁ γ₂ γ₃ (γ₁ + γ₂ + γ₃) := by
  intro ε hε
  refine ⟨17, by norm_num, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc1 := ceil_rpow_le_two_mul h₁ hn
  have hc2 := ceil_rpow_le_two_mul h₂ hn
  have hc3 := ceil_rpow_le_two_mul h₃ hn
  have htriv : (rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤
      2 * (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) + 1 := by
    exact_mod_cast rectMatMulSize_le_trivial (K := K) _ _ _
  have hprod : (n : ℝ) ^ γ₁ * (n : ℝ) ^ γ₂ * (n : ℝ) ^ γ₃ = (n : ℝ) ^ (γ₁ + γ₂ + γ₃) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
  have hle : (n : ℝ) ^ (γ₁ + γ₂ + γ₃) ≤ (n : ℝ) ^ (γ₁ + γ₂ + γ₃ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (γ₁ + γ₂ + γ₃ + ε) :=
    Real.one_le_rpow hn1 (by linarith)
  have hbound : 2 * (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤
      16 * (n : ℝ) ^ (γ₁ + γ₂ + γ₃) := by
    have hmul : (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤
        (2 * (n : ℝ) ^ γ₁) * (2 * (n : ℝ) ^ γ₂) * (2 * (n : ℝ) ^ γ₃) := by gcongr
    nlinarith [hmul, hprod]
  linarith

/-- Every admissible exponent is at least `γ₁ + γ₂` (for nontrivial `K`). -/
theorem left_add_le_of_admissibleRectExponent [Nontrivial K] {γ₁ γ₂ γ₃ τ : ℝ}
    (h : AdmissibleRectExponent K γ₁ γ₂ γ₃ τ) :
    γ₁ + γ₂ ≤ τ := by
  by_contra hlt
  set ε : ℝ := (γ₁ + γ₂ - τ) / 2 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨c, hc, hC⟩ := h ε hε0
  have hle : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ε ≤ 2 * c := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2pos : 1 ≤ ⌈(n : ℝ) ^ γ₂⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 γ₂)).ne'
    have h3pos : 1 ≤ ⌈(n : ℝ) ^ γ₃⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 γ₃)).ne'
    have hlb1 := mul_le_rectMatMulSize (K := K) (n₁ := ⌈(n : ℝ) ^ γ₁⌉₊) (n₃ := ⌈(n : ℝ) ^ γ₃⌉₊)
      h2pos
    have hlb2 := left_mul_le_rectMatMulSize_add (K := K) (n₁ := ⌈(n : ℝ) ^ γ₁⌉₊)
      (n₂ := ⌈(n : ℝ) ^ γ₂⌉₊) h3pos
    have hsz : (⌈(n : ℝ) ^ γ₁⌉₊ * ⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) ≤ 2 * c * (n : ℝ) ^ (τ + ε) := by
      have hnat : ⌈(n : ℝ) ^ γ₁⌉₊ * ⌈(n : ℝ) ^ γ₂⌉₊ ≤
          2 * rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ := by omega
      have hR : (⌈(n : ℝ) ^ γ₁⌉₊ * ⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) ≤
          2 * (rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) := by
        exact_mod_cast hnat
      linarith [hC n hn]
    have hceil : (n : ℝ) ^ (γ₁ + γ₂) ≤ (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₂⌉₊ : ℝ) := by
      rw [Real.rpow_add hn0]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    have hexp : ε + (τ + ε) = γ₁ + γ₂ := by rw [hε]; ring
    have hmul : (n : ℝ) ^ ε * (n : ℝ) ^ (τ + ε) ≤ (2 * c) * (n : ℝ) ^ (τ + ε) := by
      rw [← Real.rpow_add hn0, hexp]
      exact hceil.trans hsz
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn0 _)
  set n : ℕ := ⌈(2 * c) ^ (1 / ε)⌉₊ + 1
  have hcn : (2 * c) ^ (1 / ε) < (n : ℝ) := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hgt : 2 * c < (n : ℝ) ^ ε := by
    calc 2 * c = ((2 * c) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one]
      _ < (n : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) hcn hε0
  exact absurd (hle n (by omega)) (not_le.mpr hgt)

/-- `rectOmega K γ₁ γ₂ γ₃` is bounded below by `γ₁ + γ₂` for `γ₁, γ₂, γ₃ ≥ 0`. -/
theorem left_add_le_rectOmega [Nontrivial K] {γ₁ γ₂ γ₃ : ℝ} (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂)
    (h₃ : 0 ≤ γ₃) : γ₁ + γ₂ ≤ rectOmega K γ₁ γ₂ γ₃ :=
  le_csInf ⟨γ₁ + γ₂ + γ₃, admissibleRectExponent_sum h₁ h₂ h₃⟩
    fun _ hτ => left_add_le_of_admissibleRectExponent hτ

/-- Every admissible exponent is at least `γ₁ + γ₃` (for nontrivial `K`). -/
theorem add_le_of_admissibleRectExponent [Nontrivial K] {γ₁ γ₂ γ₃ τ : ℝ}
    (h : AdmissibleRectExponent K γ₁ γ₂ γ₃ τ) :
    γ₁ + γ₃ ≤ τ := by
  by_contra hlt
  set ε : ℝ := (γ₁ + γ₃ - τ) / 2 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨c, hc, hC⟩ := h ε hε0
  have hle : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ε ≤ c := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2pos : 1 ≤ ⌈(n : ℝ) ^ γ₂⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 γ₂)).ne'
    have hmul_nat : ⌈(n : ℝ) ^ γ₁⌉₊ * ⌈(n : ℝ) ^ γ₃⌉₊ ≤
        rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ :=
      mul_le_rectMatMulSize (K := K) h2pos
    have hsz : (⌈(n : ℝ) ^ γ₁⌉₊ * ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤ c * (n : ℝ) ^ (τ + ε) :=
      (by exact_mod_cast hmul_nat :
        (⌈(n : ℝ) ^ γ₁⌉₊ * ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤
          (rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ)).trans (hC n hn)
    have hceil : (n : ℝ) ^ (γ₁ + γ₃) ≤ (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) := by
      rw [Real.rpow_add hn0]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    have hexp : ε + (τ + ε) = γ₁ + γ₃ := by rw [hε]; ring
    have hmul : (n : ℝ) ^ ε * (n : ℝ) ^ (τ + ε) ≤ c * (n : ℝ) ^ (τ + ε) := by
      rw [← Real.rpow_add hn0, hexp]
      exact hceil.trans hsz
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn0 _)
  set n : ℕ := ⌈c ^ (1 / ε)⌉₊ + 1
  have hcn : c ^ (1 / ε) < (n : ℝ) := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hgt : c < (n : ℝ) ^ ε := by
    calc c = (c ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul hc.le, one_div_mul_cancel hε0.ne', Real.rpow_one]
      _ < (n : ℝ) ^ ε := Real.rpow_lt_rpow (Real.rpow_nonneg hc.le _) hcn hε0
  exact absurd (hle n (by omega)) (not_le.mpr hgt)

/-- `rectOmega K γ₁ γ₂ γ₃` is bounded below by `γ₁ + γ₃` for `γ₁, γ₂, γ₃ ≥ 0`. -/
theorem add_le_rectOmega [Nontrivial K] {γ₁ γ₂ γ₃ : ℝ} (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (h₃ : 0 ≤ γ₃) :
    γ₁ + γ₃ ≤ rectOmega K γ₁ γ₂ γ₃ :=
  le_csInf ⟨γ₁ + γ₂ + γ₃, admissibleRectExponent_sum h₁ h₂ h₃⟩
    fun _ hτ => add_le_of_admissibleRectExponent hτ

/-- `rectOmega` is at most any admissible exponent. -/
theorem rectOmega_le_of_admissible [Nontrivial K] {γ₁ γ₂ γ₃ τ : ℝ}
    (h : AdmissibleRectExponent K γ₁ γ₂ γ₃ τ) :
    rectOmega K γ₁ γ₂ γ₃ ≤ τ :=
  csInf_le ⟨γ₁ + γ₃, fun _ hτ => add_le_of_admissibleRectExponent hτ⟩ h

/-- If `rectOmega K γ₁ γ₂ γ₃ < τ`, then `τ` is an admissible exponent (and gives a concrete
`c * n ^ τ` circuit size bound). -/
theorem exists_rectMatMulSize_le_of_rectOmega_lt {γ₁ γ₂ γ₃ τ : ℝ}
    (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (h₃ : 0 ≤ γ₃) (hτ : rectOmega K γ₁ γ₂ γ₃ < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ) ≤
        c * (n : ℝ) ^ τ := by
  have hne : { σ : ℝ | AdmissibleRectExponent K γ₁ γ₂ γ₃ σ }.Nonempty :=
    ⟨γ₁ + γ₂ + γ₃, admissibleRectExponent_sum h₁ h₂ h₃⟩
  obtain ⟨σ, hσ, hστ⟩ := exists_lt_of_csInf_lt hne hτ
  obtain ⟨c, hc, hC⟩ := hσ (τ - σ) (by linarith)
  refine ⟨c, hc, fun n hn => ?_⟩
  simpa only [add_sub_cancel] using hC n hn

/-- Exact agreement `rectOmega K 1 1 1 = Cslib.Circuits.Arithmetic.MatrixMultiplication.omega K`. -/
theorem rectOmega_one_one_one :
    rectOmega K 1 1 1 = Cslib.Circuits.Arithmetic.MatrixMultiplication.omega K := by
  have hiff : ∀ τ : ℝ, AdmissibleRectExponent K 1 1 1 τ ↔
      Cslib.Circuits.Arithmetic.MatrixMultiplication.AdmissibleExponent K τ := by
    intro τ
    constructor
    · intro h ε hε
      obtain ⟨c, hc, hC⟩ := h ε hε
      refine ⟨c, hc, fun n hn => ?_⟩
      have hceil : ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ = n := by simp
      obtain ⟨C, hCm, hCs⟩ := exists_circuit_rectMatMulSize (K := K) n n n
      have hbound : (C.size : ℝ) ≤ c * (n : ℝ) ^ (τ + ε) :=
        (Nat.cast_le.mpr hCs).trans (by simpa [hceil] using hC n hn)
      exact ⟨C, hCm, hbound⟩
    · intro h ε hε
      obtain ⟨c, hc, hC⟩ := h ε hε
      refine ⟨c, hc, fun n hn => ?_⟩
      obtain ⟨C, hCm, hCs⟩ := hC n hn
      have hceil : ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ = n := by simp
      rw [hceil]
      exact (Nat.cast_le.mpr (rectMatMulSize_le_of_circuit hCm le_rfl)).trans hCs
  change sInf { τ : ℝ | AdmissibleRectExponent K 1 1 1 τ } =
    sInf { τ : ℝ | Cslib.Circuits.Arithmetic.MatrixMultiplication.AdmissibleExponent K τ }
  congr 1
  ext τ
  exact hiff τ

/-- Monotonicity of `rectOmega` in the three dimension exponents. -/
theorem rectOmega_mono [Nontrivial K] {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) :
    rectOmega K a₁ a₂ a₃ ≤ rectOmega K b₁ b₂ b₃ := by
  refine le_csInf ⟨b₁ + b₂ + b₃, admissibleRectExponent_sum (ha₁.trans h₁) (ha₂.trans h₂)
    (ha₃.trans h₃)⟩ fun τ hτ => ?_
  refine rectOmega_le_of_admissible ?_
  intro ε hε
  obtain ⟨c, hc, hC⟩ := hτ ε hε
  refine ⟨c + 1, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm₁ : ⌈(n : ℝ) ^ a₁⌉₊ ≤ ⌈(n : ℝ) ^ b₁⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn1 h₁)
  have hm₂ : ⌈(n : ℝ) ^ a₂⌉₊ ≤ ⌈(n : ℝ) ^ b₂⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn1 h₂)
  have hm₃ : ⌈(n : ℝ) ^ a₃⌉₊ ≤ ⌈(n : ℝ) ^ b₃⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn1 h₃)
  have hstep : (rectMatMulSize K ⌈(n : ℝ) ^ a₁⌉₊ ⌈(n : ℝ) ^ a₂⌉₊ ⌈(n : ℝ) ^ a₃⌉₊ : ℝ) ≤
      (rectMatMulSize K ⌈(n : ℝ) ^ b₁⌉₊ ⌈(n : ℝ) ^ b₂⌉₊ ⌈(n : ℝ) ^ b₃⌉₊ : ℝ) + 1 := by
    exact_mod_cast rectMatMulSize_mono (K := K) hm₁ hm₂ hm₃
  have hτ0 : 0 ≤ τ := by
    have := add_le_of_admissibleRectExponent hτ
    linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (τ + ε) := Real.one_le_rpow hn1 (by linarith)
  linarith [hC n hn]

/-- 1-Lipschitz upper bound on `rectOmega` when increasing all three exponents by `δ₁, δ₂, δ₃ ≥ 0`
(via block tiling). -/
theorem rectOmega_add_le_tiling [Nontrivial K] {a₁ a₂ a₃ δ₁ δ₂ δ₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃) :
    rectOmega K (a₁ + δ₁) (a₂ + δ₂) (a₃ + δ₃) ≤
      rectOmega K a₁ a₂ a₃ + (δ₁ + δ₂ + δ₃) := by
  have hle : ∀ τ, AdmissibleRectExponent K a₁ a₂ a₃ τ →
      rectOmega K (a₁ + δ₁) (a₂ + δ₂) (a₃ + δ₃) ≤ τ + (δ₁ + δ₂ + δ₃) := by
    intro τ hτ
    have hlb : a₁ + a₃ ≤ τ := add_le_of_admissibleRectExponent hτ
    refine rectOmega_le_of_admissible ?_
    intro ε hε
    obtain ⟨c, hc, hC⟩ := hτ ε hε
    refine ⟨8 * c + 34, by positivity, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    set p₁ := ⌈(n : ℝ) ^ δ₁⌉₊
    set p₂ := ⌈(n : ℝ) ^ δ₂⌉₊
    set p₃ := ⌈(n : ℝ) ^ δ₃⌉₊
    set m₁ := ⌈(n : ℝ) ^ a₁⌉₊
    set m₂ := ⌈(n : ℝ) ^ a₂⌉₊
    set m₃ := ⌈(n : ℝ) ^ a₃⌉₊
    have hmul₁ : ⌈(n : ℝ) ^ (a₁ + δ₁)⌉₊ ≤ p₁ * m₁ := by
      refine Nat.ceil_le.mpr ?_
      rw [Real.rpow_add hn0, mul_comm, Nat.cast_mul]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    have hmul₂ : ⌈(n : ℝ) ^ (a₂ + δ₂)⌉₊ ≤ p₂ * m₂ := by
      refine Nat.ceil_le.mpr ?_
      rw [Real.rpow_add hn0, mul_comm, Nat.cast_mul]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    have hmul₃ : ⌈(n : ℝ) ^ (a₃ + δ₃)⌉₊ ≤ p₃ * m₃ := by
      refine Nat.ceil_le.mpr ?_
      rw [Real.rpow_add hn0, mul_comm, Nat.cast_mul]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    have hmono := rectMatMulSize_mono (K := K) hmul₁ hmul₂ hmul₃
    have htile := rectMatMulSize_tiling_tight (K := K) p₁ p₂ p₃ m₁ m₂ m₃
    have hcomb : (rectMatMulSize K ⌈(n : ℝ) ^ (a₁ + δ₁)⌉₊ ⌈(n : ℝ) ^ (a₂ + δ₂)⌉₊
        ⌈(n : ℝ) ^ (a₃ + δ₃)⌉₊ : ℝ) ≤
        (p₁ : ℝ) * p₂ * p₃ * (rectMatMulSize K m₁ m₂ m₃ : ℝ) +
          (p₁ : ℝ) * p₃ * ((m₁ : ℝ) * m₃) * p₂ + 2 := by
      have : rectMatMulSize K ⌈(n : ℝ) ^ (a₁ + δ₁)⌉₊ ⌈(n : ℝ) ^ (a₂ + δ₂)⌉₊
          ⌈(n : ℝ) ^ (a₃ + δ₃)⌉₊ ≤
          p₁ * p₂ * p₃ * rectMatMulSize K m₁ m₂ m₃ + p₁ * p₃ * (m₁ * m₃) * p₂ + 2 := by omega
      exact_mod_cast this
    have hp₁ := ceil_rpow_le_two_mul hδ₁ hn
    have hp₂ := ceil_rpow_le_two_mul hδ₂ hn
    have hp₃ := ceil_rpow_le_two_mul hδ₃ hn
    have hm₁ := ceil_rpow_le_two_mul ha₁ hn
    have hm₃ := ceil_rpow_le_two_mul ha₃ hn
    have hpprod : (p₁ : ℝ) * p₂ * p₃ ≤ 8 * (n : ℝ) ^ (δ₁ + δ₂ + δ₃) := by
      have h1 : (p₁ : ℝ) * p₂ * p₃ ≤ (2 * (n : ℝ) ^ δ₁) * (2 * (n : ℝ) ^ δ₂) *
          (2 * (n : ℝ) ^ δ₃) := by gcongr
      have h2 : (n : ℝ) ^ δ₁ * (n : ℝ) ^ δ₂ * (n : ℝ) ^ δ₃ = (n : ℝ) ^ (δ₁ + δ₂ + δ₃) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      nlinarith
    have hmprod : (m₁ : ℝ) * m₃ ≤ 4 * (n : ℝ) ^ (τ + ε) := by
      have h1 : (m₁ : ℝ) * m₃ ≤ (2 * (n : ℝ) ^ a₁) * (2 * (n : ℝ) ^ a₃) := by gcongr
      have h2 : (n : ℝ) ^ a₁ * (n : ℝ) ^ a₃ = (n : ℝ) ^ (a₁ + a₃) := by
        rw [← Real.rpow_add hn0]
      have h3 : (n : ℝ) ^ (a₁ + a₃) ≤ (n : ℝ) ^ (τ + ε) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      nlinarith
    have hpow : (n : ℝ) ^ (δ₁ + δ₂ + δ₃) * (n : ℝ) ^ (τ + ε) =
        (n : ℝ) ^ (τ + (δ₁ + δ₂ + δ₃) + ε) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have h1pow : (1 : ℝ) ≤ (n : ℝ) ^ (τ + (δ₁ + δ₂ + δ₃) + ε) :=
      Real.one_le_rpow hn1 (by linarith)
    have hterm1 : (p₁ : ℝ) * p₂ * p₃ * (rectMatMulSize K m₁ m₂ m₃ : ℝ) ≤
        8 * c * (n : ℝ) ^ (τ + (δ₁ + δ₂ + δ₃) + ε) := by
      calc (p₁ : ℝ) * p₂ * p₃ * (rectMatMulSize K m₁ m₂ m₃ : ℝ)
          ≤ (8 * (n : ℝ) ^ (δ₁ + δ₂ + δ₃)) * (c * (n : ℝ) ^ (τ + ε)) := by
            gcongr; exact hC n hn
        _ = 8 * c * ((n : ℝ) ^ (δ₁ + δ₂ + δ₃) * (n : ℝ) ^ (τ + ε)) := by ring
        _ = 8 * c * (n : ℝ) ^ (τ + (δ₁ + δ₂ + δ₃) + ε) := by rw [hpow]
    have hterm2 : (p₁ : ℝ) * p₃ * ((m₁ : ℝ) * m₃) * p₂ ≤
        32 * (n : ℝ) ^ (τ + (δ₁ + δ₂ + δ₃) + ε) := by
      calc (p₁ : ℝ) * p₃ * ((m₁ : ℝ) * m₃) * p₂
          = ((p₁ : ℝ) * p₂ * p₃) * ((m₁ : ℝ) * m₃) := by ring
        _ ≤ (8 * (n : ℝ) ^ (δ₁ + δ₂ + δ₃)) * (4 * (n : ℝ) ^ (τ + ε)) := by gcongr
        _ = 32 * ((n : ℝ) ^ (δ₁ + δ₂ + δ₃) * (n : ℝ) ^ (τ + ε)) := by ring
        _ = 32 * (n : ℝ) ^ (τ + (δ₁ + δ₂ + δ₃) + ε) := by rw [hpow]
    linarith
  have hsub : rectOmega K (a₁ + δ₁) (a₂ + δ₂) (a₃ + δ₃) - (δ₁ + δ₂ + δ₃) ≤
      rectOmega K a₁ a₂ a₃ := by
    refine le_csInf ⟨a₁ + a₂ + a₃, admissibleRectExponent_sum ha₁ ha₂ ha₃⟩ fun τ hτ => ?_
    linarith [hle τ hτ]
  linarith

/-- Continuity of `rectOmega` on `[0, ∞)^3` in any continuous 1D parameter path. -/
theorem continuousOn_rectOmega_comp [Nontrivial K] {f₁ f₂ f₃ : ℝ → ℝ} {s : Set ℝ}
    (hf₁ : ContinuousOn f₁ s) (hf₂ : ContinuousOn f₂ s) (hf₃ : ContinuousOn f₃ s)
    (hnn₁ : ∀ x ∈ s, 0 ≤ f₁ x) (hnn₂ : ∀ x ∈ s, 0 ≤ f₂ x) (hnn₃ : ∀ x ∈ s, 0 ≤ f₃ x) :
    ContinuousOn (fun x => rectOmega K (f₁ x) (f₂ x) (f₃ x)) s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have h1 := Metric.continuousOn_iff.mp hf₁ x hx (ε / 4) (by linarith)
  have h2 := Metric.continuousOn_iff.mp hf₂ x hx (ε / 4) (by linarith)
  have h3 := Metric.continuousOn_iff.mp hf₃ x hx (ε / 4) (by linarith)
  obtain ⟨δ₁, hδ₁, hd₁⟩ := h1
  obtain ⟨δ₂, hδ₂, hd₂⟩ := h2
  obtain ⟨δ₃, hδ₃, hd₃⟩ := h3
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun y hy hxy => ?_⟩
  have hxy₁ : |f₁ y - f₁ x| < ε / 4 := by
    simpa [Real.dist_eq] using hd₁ y hy (lt_of_lt_of_le hxy (min_le_left _ _))
  have hxy₂ : |f₂ y - f₂ x| < ε / 4 := by
    simpa [Real.dist_eq] using hd₂ y hy
      (lt_of_lt_of_le hxy ((min_le_right _ _).trans (min_le_left _ _)))
  have hxy₃ : |f₃ y - f₃ x| < ε / 4 := by
    simpa [Real.dist_eq] using hd₃ y hy
      (lt_of_lt_of_le hxy ((min_le_right _ _).trans (min_le_right _ _)))
  have hstep : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
      rectOmega K b₁ b₂ b₃ ≤ rectOmega K a₁ a₂ a₃ + |b₁ - a₁| + |b₂ - a₂| + |b₃ - a₃| := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
    have hm := rectOmega_mono (K := K) hb₁ hb₂ hb₃
      (show b₁ ≤ a₁ + |b₁ - a₁| by linarith [le_abs_self (b₁ - a₁)])
      (show b₂ ≤ a₂ + |b₂ - a₂| by linarith [le_abs_self (b₂ - a₂)])
      (show b₃ ≤ a₃ + |b₃ - a₃| by linarith [le_abs_self (b₃ - a₃)])
    have ht := rectOmega_add_le_tiling (K := K) ha₁ ha₂ ha₃ (abs_nonneg (b₁ - a₁))
      (abs_nonneg (b₂ - a₂)) (abs_nonneg (b₃ - a₃))
    linarith
  have hub := hstep (f₁ x) (f₂ x) (f₃ x) (f₁ y) (f₂ y) (f₃ y)
    (hnn₁ x hx) (hnn₂ x hx) (hnn₃ x hx) (hnn₁ y hy) (hnn₂ y hy) (hnn₃ y hy)
  have hlb := hstep (f₁ y) (f₂ y) (f₃ y) (f₁ x) (f₂ x) (f₃ x)
    (hnn₁ y hy) (hnn₂ y hy) (hnn₃ y hy) (hnn₁ x hx) (hnn₂ x hx) (hnn₃ x hx)
  rw [abs_sub_comm (f₁ x), abs_sub_comm (f₂ x), abs_sub_comm (f₃ x)] at hlb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Rectangular block recursion (`admissibleRectExponent_of_rank`): a rank-`r` bilinear algorithm
for `p₁ × p₂ × p₃` matrices with `D ^ γᵢ ≤ pᵢ` and `r ≤ D ^ τ` (where `D > 1` and
`max (p₁ p₂, p₂ p₃, p₁ p₃) < D ^ τ`) yields `AdmissibleRectExponent K γ₁ γ₂ γ₃ τ`. -/
theorem admissibleRectExponent_of_rank {p₁ p₂ p₃ r : ℕ} {D γ₁ γ₂ γ₃ τ : ℝ}
    (hD : 1 < D) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃)
    (hp₁ : D ^ γ₁ ≤ p₁) (hp₂ : D ^ γ₂ ≤ p₂) (hp₃ : D ^ γ₃ ≤ p₃)
    (hr : Tensor.Rank r (Tensor.mm p₁ p₂ p₃ : Tensor K _ _ _))
    (hrD : (r : ℝ) ≤ D ^ τ)
    (hdom₁ : (p₁ * p₂ : ℝ) ≤ D ^ τ) (hdom₂ : (p₂ * p₃ : ℝ) ≤ D ^ τ)
    (hdom₃ : (p₁ * p₃ : ℝ) ≤ D ^ τ) :
    AdmissibleRectExponent K γ₁ γ₂ γ₃ τ := by
  have hD0 : 0 < D := by linarith
  have hτ0 : 0 ≤ τ := by
    have h1 : (1 : ℝ) ≤ p₁ := (Real.one_le_rpow hD.le hγ₁).trans hp₁
    have h2 : (1 : ℝ) ≤ p₂ := (Real.one_le_rpow hD.le hγ₂).trans hp₂
    have hle : (1 : ℝ) ≤ D ^ τ := by nlinarith
    by_contra hlt
    push Not at hlt
    have : D ^ τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hD hlt
    linarith
  intro ε hε
  set R : ℝ := D ^ (τ + ε) with hR
  have hRgt : D ^ τ < R := Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
  have hrR : (r : ℝ) < R := hrD.trans_lt hRgt
  have hR1 : 1 ≤ R := Real.one_le_rpow hD.le (by linarith)
  have hR0 : 0 < R := by linarith
  have hRr : 0 < R - r := by linarith
  set M : ℝ := (9 * r + 1) * R / (R - r) + 3 with hM
  have hM3 : 3 ≤ M := le_add_of_nonneg_left (div_nonneg (by positivity) hRr.le)
  have hM0 : 0 < M := by linarith
  have hMR : (9 * r + 1) * R ≤ M * (R - r) := by
    rw [hM, add_mul _ (3 : ℝ), div_mul_cancel₀ _ hRr.ne']
    linarith
  have step : ∀ j : ℕ, (rectMatMulSize K (p₁ ^ j) (p₂ ^ j) (p₃ ^ j) : ℝ) ≤ M * R ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      have htriv : (rectMatMulSize K 1 1 1 : ℝ) ≤ 3 := by
        exact_mod_cast rectMatMulSize_le_trivial (K := K) 1 1 1
      linarith
    | succ j ih =>
      have hblk := rectMatMulSize_block_mul (K := K) (m₁ := p₁ ^ j) (m₂ := p₂ ^ j) (m₃ := p₃ ^ j) hr
      have hblkR : (rectMatMulSize K (p₁ ^ (j + 1)) (p₂ ^ (j + 1)) (p₃ ^ (j + 1)) : ℝ) ≤
          (r : ℝ) * (rectMatMulSize K (p₁ ^ j) (p₂ ^ j) (p₃ ^ j) : ℝ) +
          3 * r * ((p₁ : ℝ) * p₂ * ((p₁ : ℝ) ^ j * (p₂ : ℝ) ^ j) +
            (p₂ : ℝ) * p₃ * ((p₂ : ℝ) ^ j * (p₃ : ℝ) ^ j) +
            (p₁ : ℝ) * p₃ * ((p₁ : ℝ) ^ j * (p₃ : ℝ) ^ j)) + 1 := by
        rw [pow_succ' p₁ j, pow_succ' p₂ j, pow_succ' p₃ j]
        exact_mod_cast hblk
      have hd1 : (p₁ : ℝ) * p₂ * ((p₁ : ℝ) ^ j * (p₂ : ℝ) ^ j) ≤ R ^ (j + 1) := by
        rw [show (p₁ : ℝ) * p₂ * ((p₁ : ℝ) ^ j * (p₂ : ℝ) ^ j) = ((p₁ : ℝ) * p₂) ^ (j + 1) by
          rw [mul_pow, pow_succ', pow_succ']; ring]
        exact pow_le_pow_left₀ (by positivity) (hdom₁.trans hRgt.le) _
      have hd2 : (p₂ : ℝ) * p₃ * ((p₂ : ℝ) ^ j * (p₃ : ℝ) ^ j) ≤ R ^ (j + 1) := by
        rw [show (p₂ : ℝ) * p₃ * ((p₂ : ℝ) ^ j * (p₃ : ℝ) ^ j) = ((p₂ : ℝ) * p₃) ^ (j + 1) by
          rw [mul_pow, pow_succ', pow_succ']; ring]
        exact pow_le_pow_left₀ (by positivity) (hdom₂.trans hRgt.le) _
      have hd3 : (p₁ : ℝ) * p₃ * ((p₁ : ℝ) ^ j * (p₃ : ℝ) ^ j) ≤ R ^ (j + 1) := by
        rw [show (p₁ : ℝ) * p₃ * ((p₁ : ℝ) ^ j * (p₃ : ℝ) ^ j) = ((p₁ : ℝ) * p₃) ^ (j + 1) by
          rw [mul_pow, pow_succ', pow_succ']; ring]
        exact pow_le_pow_left₀ (by positivity) (hdom₃.trans hRgt.le) _
      have h1pow : (1 : ℝ) ≤ R ^ (j + 1) := one_le_pow₀ hR1
      have h3 : (r : ℝ) * (rectMatMulSize K (p₁ ^ j) (p₂ ^ j) (p₃ ^ j) : ℝ) ≤
          r * (M * R ^ j) := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg r)
      have h4 : (r : ℝ) * (M * R ^ j) + (9 * r + 1) * R ^ (j + 1) ≤ M * R ^ (j + 1) := by
        have := mul_le_mul_of_nonneg_left hMR (pow_nonneg hR0.le j)
        rw [pow_succ]
        nlinarith
      nlinarith
  refine ⟨M * D ^ (τ + ε) + 1, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  set j : ℕ := ⌈Real.log (n : ℝ) / Real.log D⌉₊ with hj
  have hnj : (n : ℝ) ≤ D ^ j := by
    have hlog_le : Real.log (n : ℝ) ≤ (j : ℝ) * Real.log D := by
      have := Nat.le_ceil (Real.log (n : ℝ) / Real.log D)
      exact (div_le_iff₀ hlogD).mp this
    rw [← Real.rpow_natCast, ← Real.log_le_log_iff hn0 (Real.rpow_pos_of_pos hD0 _),
      Real.log_rpow hD0]
    exact hlog_le
  have hjn : D ^ j ≤ D * (n : ℝ) := by
    have hlt : (j : ℝ) < Real.log (n : ℝ) / Real.log D + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hn1) hlogD.le)
    have hmul : (j : ℝ) * Real.log D < Real.log (n : ℝ) + Real.log D := by
      have := (mul_lt_mul_iff_left₀ hlogD).mpr hlt
      rw [add_mul, div_mul_cancel₀ _ hlogD.ne', one_mul] at this
      exact this
    rw [← Real.rpow_natCast, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hD0 _) (by positivity),
      Real.log_rpow hD0, Real.log_mul hD0.ne' hn0.ne']
    linarith
  have hle_p : ∀ {p : ℕ} {γ : ℝ}, 0 ≤ γ → D ^ γ ≤ p → ⌈(n : ℝ) ^ γ⌉₊ ≤ p ^ j := by
    intro p γ hγ hp
    refine Nat.ceil_le.mpr ?_
    calc (n : ℝ) ^ γ ≤ (D ^ j) ^ γ := Real.rpow_le_rpow hn0.le hnj hγ
      _ = (D ^ γ) ^ j := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
          Real.rpow_natCast]
      _ ≤ (p : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hp j
      _ = ((p ^ j : ℕ) : ℝ) := by push_cast; rfl
  have hmono := rectMatMulSize_mono (K := K) (hle_p hγ₁ hp₁) (hle_p hγ₂ hp₂) (hle_p hγ₃ hp₃)
  have hRj : R ^ j = (D ^ j) ^ (τ + ε) := by
    rw [hR, ← Real.rpow_natCast D j, ← Real.rpow_mul hD0.le, mul_comm, Real.rpow_mul hD0.le,
      Real.rpow_natCast]
  have hRle : R ^ j ≤ (D * n) ^ (τ + ε) := by
    rw [hRj]
    exact Real.rpow_le_rpow (pow_nonneg hD0.le j) hjn (by linarith)
  have hn_pow : (1 : ℝ) ≤ (n : ℝ) ^ (τ + ε) := Real.one_le_rpow hn1 (by linarith)
  calc (rectMatMulSize K ⌈(n : ℝ) ^ γ₁⌉₊ ⌈(n : ℝ) ^ γ₂⌉₊ ⌈(n : ℝ) ^ γ₃⌉₊ : ℝ)
      ≤ (rectMatMulSize K (p₁ ^ j) (p₂ ^ j) (p₃ ^ j) : ℝ) + 1 := by exact_mod_cast hmono
    _ ≤ M * R ^ j + 1 := by linarith [step j]
    _ ≤ M * (D * n) ^ (τ + ε) + 1 := by nlinarith [hRle, hM0]
    _ = M * D ^ (τ + ε) * (n : ℝ) ^ (τ + ε) + 1 := by
      rw [Real.mul_rpow hD0.le hn0.le]; ring
    _ ≤ (M * D ^ (τ + ε) + 1) * (n : ℝ) ^ (τ + ε) := by nlinarith [hn_pow]

/-- Square-tiling bound on `rectMatMulSize` using an admissible square exponent `ω`. -/
theorem exists_rectMatMulSize_le_square_omega {F : Type*} [Field F] {ω : ℝ}
    (hω : Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F < ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ n₃ →
      (rectMatMulSize F n₁ n₂ n₃ : ℝ) ≤
        C * ((n₁ : ℝ) * n₂ * n₃ / (min n₁ (min n₂ n₃) : ℕ) ^ 3) *
          ((min n₁ (min n₂ n₃) : ℕ) : ℝ) ^ ω := by
  have hω' : rectOmega F 1 1 1 < ω := by rwa [rectOmega_one_one_one]
  obtain ⟨c, hc, hC⟩ := exists_rectMatMulSize_le_of_rectOmega_lt (K := F) (γ₁ := 1) (γ₂ := 1)
    (γ₃ := 1) (by norm_num) (by norm_num) (by norm_num) hω'
  have hω2 : 2 ≤ ω :=
    (Cslib.Circuits.Arithmetic.MatrixMultiplication.two_le_of_admissibleExponent
      (K := F) (τ := ω) (fun ε hε => by
        refine ⟨c, hc, fun n hn => ?_⟩
        obtain ⟨C, hCm, hCs⟩ := exists_circuit_rectMatMulSize (K := F) n n n
        have h1 : (C.size : ℝ) ≤ c * (n : ℝ) ^ ω :=
          (Nat.cast_le.mpr hCs).trans (by simpa using hC n hn)
        have h2 : (n : ℝ) ^ ω ≤ (n : ℝ) ^ (ω + ε) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
        exact ⟨C, hCm, h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)⟩))
  refine ⟨8 * (c + 3), by positivity, fun n₁ n₂ n₃ h₁ h₂ h₃ => ?_⟩
  set s : ℕ := min n₁ (min n₂ n₃)
  have hs1 : 1 ≤ s := le_min h₁ (le_min h₂ h₃)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hs_le1 : s ≤ n₁ := min_le_left _ _
  have hs_le2 : s ≤ n₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hs_le3 : s ≤ n₃ := (min_le_right _ _).trans (min_le_right _ _)
  set p₁ : ℕ := (n₁ + s - 1) / s
  set p₂ : ℕ := (n₂ + s - 1) / s
  set p₃ : ℕ := (n₃ + s - 1) / s
  have hcov : ∀ {a : ℕ}, s ≤ a → a ≤ ((a + s - 1) / s) * s ∧
      (((a + s - 1) / s : ℕ) : ℝ) ≤ 2 * (a : ℝ) / s := fun {a} hsa => by
    constructor
    · have hlt := Nat.lt_div_mul_add (a := a + s - 1) (b := s) (by omega)
      omega
    · have hle : ((a + s - 1) / s) * s ≤ a + s - 1 := Nat.div_mul_le_self _ _
      have hR : (((a + s - 1) / s : ℕ) : ℝ) * s ≤ a + s := by
        have : ((a + s - 1) / s) * s ≤ a + s := by omega
        exact_mod_cast this
      rw [le_div_iff₀ hs0]
      have hsaR : (s : ℝ) ≤ a := by exact_mod_cast hsa
      linarith
  have hc1 := hcov hs_le1
  have hc2 := hcov hs_le2
  have hc3 := hcov hs_le3
  have hmono := rectMatMulSize_mono (K := F) hc1.1 hc2.1 hc3.1
  have htile := rectMatMulSize_tiling_tight (K := F) p₁ p₂ p₃ s s s
  have hsq : (rectMatMulSize F s s s : ℝ) ≤ c * (s : ℝ) ^ ω := by
    simpa using hC s hs1
  have hs2 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ ω := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) (by push_cast; linarith)
  have hp1 : (1 : ℝ) ≤ p₁ := Nat.one_le_cast.mpr (Nat.div_pos (by omega) (by omega))
  have hp2 : (1 : ℝ) ≤ p₂ := Nat.one_le_cast.mpr (Nat.div_pos (by omega) (by omega))
  have hp3 : (1 : ℝ) ≤ p₃ := Nat.one_le_cast.mpr (Nat.div_pos (by omega) (by omega))
  have h1s : (1 : ℝ) ≤ (s : ℝ) ^ ω := Real.one_le_rpow (by exact_mod_cast hs1) (by linarith)
  have hcomb : (rectMatMulSize F n₁ n₂ n₃ : ℝ) ≤
      (p₁ : ℝ) * p₂ * p₃ * (c + 3) * (s : ℝ) ^ ω := by
    have hnat : rectMatMulSize F n₁ n₂ n₃ ≤
        p₁ * p₂ * p₃ * rectMatMulSize F s s s + p₁ * p₃ * (s * s) * p₂ + 2 :=
      hmono.trans (Nat.add_le_add_right htile 1)
    have hR : (rectMatMulSize F n₁ n₂ n₃ : ℝ) ≤
        (p₁ : ℝ) * p₂ * p₃ * (rectMatMulSize F s s s : ℝ) +
          (p₁ : ℝ) * p₃ * ((s : ℝ) * s) * p₂ + 2 := by exact_mod_cast hnat
    have h2le : (2 : ℝ) ≤ 2 * ((p₁ : ℝ) * p₂ * p₃ * (s : ℝ) ^ ω) := by
      have h12 : (1 : ℝ) ≤ (p₁ : ℝ) * p₂ := by nlinarith
      have : (1 : ℝ) ≤ (p₁ : ℝ) * p₂ * p₃ := by nlinarith
      nlinarith
    have hs_mul : (s : ℝ) * s = (s : ℝ) ^ 2 := by ring
    nlinarith [hsq, hs2, h2le, hs_mul,
      show (0 : ℝ) ≤ (p₁ : ℝ) * p₂ * p₃ by positivity]
  have hpprod : (p₁ : ℝ) * p₂ * p₃ ≤ 8 * ((n₁ : ℝ) * n₂ * n₃ / (s : ℝ) ^ 3) := by
    calc (p₁ : ℝ) * p₂ * p₃ ≤ (2 * (n₁ : ℝ) / s) * (2 * (n₂ : ℝ) / s) * (2 * (n₃ : ℝ) / s) := by
          gcongr
          · exact hc1.2
          · exact hc2.2
          · exact hc3.2
      _ = 8 * ((n₁ : ℝ) * n₂ * n₃ / (s : ℝ) ^ 3) := by field_simp; ring
  calc (rectMatMulSize F n₁ n₂ n₃ : ℝ)
      ≤ ((p₁ : ℝ) * p₂ * p₃) * ((c + 3) * (s : ℝ) ^ ω) := by linarith
    _ ≤ (8 * ((n₁ : ℝ) * n₂ * n₃ / (s : ℝ) ^ 3)) * ((c + 3) * (s : ℝ) ^ ω) := by
        gcongr
    _ = 8 * (c + 3) * ((n₁ : ℝ) * n₂ * n₃ / (s : ℝ) ^ 3) * (s : ℝ) ^ ω := by ring

/-- Exact value `rectOmega K a 0 c = a + c` for `a, c ≥ 0` and nontrivial `K`. -/
theorem rectOmega_zero_mid [Nontrivial K] {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    rectOmega K a 0 c = a + c := by
  apply le_antisymm
  · have hsum := admissibleRectExponent_sum (K := K) ha le_rfl hc
    simpa only [add_zero] using rectOmega_le_of_admissible hsum
  · exact add_le_rectOmega ha le_rfl hc

/-- Existence and uniqueness of the balancing exponent $x \in (0, 1)$ solving
$1 + x = \omega(1 - \frac{k-1}{k+1} x, 1 - x, \frac{k}{k+1} x)$ in Theorem 1.2 (`main.tex:218`)
for every $k \ge 2$. -/
theorem exists_unique_plus2k_exponent {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) :
    ∃! x : ℝ, 0 < x ∧ x < 1 ∧
      1 + x = rectOmega F (1 - ((k : ℝ) - 1) / ((k : ℝ) + 1) * x) (1 - x)
        ((k : ℝ) / ((k : ℝ) + 1) * x) := by
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let f₁ : ℝ → ℝ := fun x => 1 - ((k : ℝ) - 1) / ((k : ℝ) + 1) * x
  let f₂ : ℝ → ℝ := fun x => 1 - x
  let f₃ : ℝ → ℝ := fun x => (k : ℝ) / ((k : ℝ) + 1) * x
  let g : ℝ → ℝ := fun x => rectOmega F (f₁ x) (f₂ x) (f₃ x) - (1 + x)
  have hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f₁ x ∧ 0 ≤ f₂ x ∧ 0 ≤ f₃ x := by
    intro x ⟨hx0, hx1⟩
    refine ⟨?_, by simp only [f₂]; linarith, by simp only [f₃]; positivity⟩
    simp only [f₁]
    have hfrac : ((k : ℝ) - 1) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk0]; linarith
    nlinarith
  have hstrict : StrictAntiOn g (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hΔ : 0 < y - x := sub_pos.mpr hxy
    have hnx := hf_nn x hx
    have hny := hf_nn y hy
    have hm := rectOmega_mono (K := F) hny.1 hny.2.1 hny.2.2
      (show f₁ y ≤ f₁ x by
        simp only [f₁]
        have : 0 ≤ ((k : ℝ) - 1) / ((k : ℝ) + 1) := div_nonneg (by linarith) hk0.le
        nlinarith)
      (show f₂ y ≤ f₂ x by simp only [f₂]; linarith)
      (show f₃ y ≤ f₃ x + (k : ℝ) / ((k : ℝ) + 1) * (y - x) by
        simp only [f₃]; ring_nf; rfl)
    have ht := rectOmega_add_le_tiling (K := F) hnx.1 hnx.2.1 hnx.2.2
      (δ₁ := 0) (δ₂ := 0) (δ₃ := (k : ℝ) / ((k : ℝ) + 1) * (y - x))
      le_rfl le_rfl (by positivity)
    simp only [add_zero, zero_add] at ht
    have hlt_frac : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one hk0).mpr (by linarith)
    simp only [g]
    nlinarith
  have hg0 : 0 < g 0 := by
    have h2 : (1 : ℝ) + 1 ≤ rectOmega F 1 1 0 :=
      left_add_le_rectOmega (K := F) (γ₁ := 1) (γ₂ := 1) (γ₃ := 0)
        (by norm_num) (by norm_num) le_rfl
    simp only [g, f₁, f₂, f₃, mul_zero, sub_zero, add_zero]
    linarith
  have hg1 : g 1 < 0 := by
    have hval : rectOmega F (f₁ 1) (f₂ 1) (f₃ 1) = f₁ 1 + f₃ 1 := by
      have hf2 : f₂ 1 = 0 := by simp [f₂]
      rw [hf2]
      exact rectOmega_zero_mid (hf_nn 1 ⟨by norm_num, le_rfl⟩).1
        (hf_nn 1 ⟨by norm_num, le_rfl⟩).2.2
    simp only [g]
    rw [hval]
    simp only [f₁, f₃, mul_one]
    have hsum : 1 - ((k : ℝ) - 1) / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) =
        ((k : ℝ) + 2) / ((k : ℝ) + 1) := by field_simp; ring
    rw [hsum]
    have : ((k : ℝ) + 2) / ((k : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ hk0]; linarith
    linarith
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_rectOmega_comp
      (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop))
      (fun x hx => (hf_nn x hx).1) (fun x hx => (hf_nn x hx).2.1)
      (fun x hx => (hf_nn x hx).2.2)).sub (Continuous.continuousOn (by fun_prop))
  have hzero : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hg1.le, hg0.le⟩
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hzero
  have hx0 : 0 < x := lt_of_le_of_ne hxIcc.1 fun h => by rw [← h] at hgx; linarith
  have hx1 : x < 1 := lt_of_le_of_ne hxIcc.2 fun h => by rw [h] at hgx; linarith
  refine ⟨x, ⟨hx0, hx1, by simp only [g] at hgx; linarith⟩, ?_⟩
  intro y ⟨hy0, hy1, hyeq⟩
  have hgy : g y = 0 := by simp only [g]; linarith
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0.le, hy1.le⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · exact absurd (hstrict hyIcc hxIcc hlt) (by linarith)
  · rfl
  · exact absurd (hstrict hxIcc hyIcc hgt) (by linarith)

end ExponentTheory

end Papers.arxiv_2511_04775
