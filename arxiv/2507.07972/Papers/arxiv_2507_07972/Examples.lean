module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2507_07972.Packing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Paper Benchmark Operations, Running Examples, and Joint Non-Vacuity Witnesses
(Listings 1–5, Figures 2–6, Table 1, and Section 6.2.3 of `arXiv:2507.07972`)

This module instantiates the general EinHops framework on the concrete einsum expressions,
running examples, level budgets, and slot-capacity configurations presented in
`main.tex`:

- Listing 2 / Table 1 unary operations: transpose (`"ij->ji"`), full sum (`"ij->"`), column sum
  (`"ij->j"`), and row sum (`"ij->i"`).
- Listing 3 / Table 1 matrix-vector product (`"ij,j->i"`), proving equivalence to `Matrix.mulVec`.
- Listing 5 / Section 4.4 / Figure 6 matrix-matrix multiplication (`"ij,jk->ik"`), proving
  equivalence to `Matrix.mul`, verifying the exact broadcast layout `"jik"`, power-of-two padded
  shapes `(4,8)` and `(8,2)`, stride `8`, `log₂(8) = 3` reduction rotations, level `3`, and exact
  end-to-end EinHops execution on the Listing 5 `arange` matrices.
- Listing 1 / Table 1 batched matrix multiplication (`"bij,bjk->bik"`).
- Listing 4 / Section 6.2.3 multi-head self-attention scores (`"bthd,bThd->bhtT"`), verifying exact
  slot capacity `2 * 8 * 8 * 8 * 16 = 16384 = 2^14` slots for `(b=2, t=T=5, h=8, d=16)`.
- Table 1 ternary and 5-D operations: 3-way Hadamard (`"ij,ij,ij->ij"`, depth `2`), chained matrix
  multiplication (`"ij,jk,kl->il"`, depth `4`), bilinear transform (`"ik,jkl,il->ij"`, depth `4`),
  and 5-D tensor contraction (`"pqrs,tuqvr->pstuv"`, 4096 slots).
- Figure 4 bottom sharpness witness showing inner expansion `(4,1) → (4,2)` strictly requires a
  non-identity slot permutation (moving slot `1` to slot `2`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

open Matrix

/-! ### Helper Constructors for 1-D and 2-D Axis-Labeled Tensors -/

/-- Construct an `AxisVal` on a 1-axis list `[a]` from a single index `x : Fin (dim a)`. -/
public def val1 {α : Type*} [DecidableEq α] {dim : α → ℕ} (a : α) (x : Fin (dim a)) :
    AxisVal dim [a] :=
  fun b ↦ by
    have h : b.1 = a := List.mem_singleton.mp (List.mem_toFinset.mp b.2)
    exact Fin.cast (by rw [h]) x

/-- Construct an `AxisVal` on a 2-axis list `[a, b]` (`a ≠ b`) from coordinates `(x, y)`. -/
public def val2 {α : Type*} [DecidableEq α] {dim : α → ℕ} {a b : α} (_hab : a ≠ b)
    (x : Fin (dim a)) (y : Fin (dim b)) : AxisVal dim [a, b] :=
  fun c ↦
    if h1 : c.1 = a then Fin.cast (by rw [h1]) x
    else
      have h2 : c.1 = b := by
        have hm := List.mem_toFinset.mp c.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hm.resolve_left h1
      Fin.cast (by rw [h2]) y

/-- View a `Matrix (Fin m) (Fin n) R` as a 2-D `Tensor` on axes `[a, b]`. -/
public def matrixToTensor {α R : Type*} [DecidableEq α] {dim : α → ℕ}
    (a b : α) (M : Matrix (Fin (dim a)) (Fin (dim b)) R) : Tensor dim [a, b] R :=
  fun x ↦ M (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩)
    (x ⟨b, List.mem_toFinset.mpr (List.mem_cons_of_mem a List.mem_cons_self)⟩)

/-- View a vector `Fin (dim a) → R` as a 1-D `Tensor` on axis `[a]`. -/
public def vecToTensor {α R : Type*} [DecidableEq α] {dim : α → ℕ}
    (a : α) (v : Fin (dim a) → R) : Tensor dim [a] R :=
  fun x ↦ v (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩)

/-! ### Unary Matrix Operations (Listing 2 & Table 1, `main.tex:283–286, 541–544`) -/

/-- Einsum spec for matrix transpose `"ij -> ji"` (`main.tex:283, 541`). -/
@[expose]
public def transposeSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := ['j', 'i']
  opAxes_nodup _ := by decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨0, by decide⟩

/-- Einsum spec for full matrix sum `"ij ->"` (`main.tex:284, 542`). -/
@[expose]
public def matSumSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := []
  opAxes_nodup _ := by decide
  outAxes_nodup := by decide
  outAxes_subset _ ha := absurd ha List.not_mem_nil

/-- Einsum spec for column sum `"ij -> j"` (`main.tex:285, 543`). -/
@[expose]
public def colSumSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := ['j']
  opAxes_nodup _ := by decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide⟩

/-- Einsum spec for row sum `"ij -> i"` (`main.tex:286, 544`). -/
@[expose]
public def rowSumSpec : EinsumSpec Char 1 where
  opAxes _ := ['i', 'j']
  outAxes := ['i']
  opAxes_nodup _ := by decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide⟩

/-- Evaluating `"ij -> ji"` on a matrix recovers `Matrix.transpose` (`main.tex:283`). -/
public theorem evalEinsum_transpose {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (M : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R)
    (j : Fin (dim 'j')) (i : Fin (dim 'i')) :
    evalEinsum transposeSpec dim (fun _ ↦ matrixToTensor 'i' 'j' M)
        (val2 (by decide : 'j' ≠ 'i') j i) = Mᵀ j i := by
  have hev := evalEinsum_apply transposeSpec dim
    (fun _ : Fin 1 ↦ (matrixToTensor 'i' 'j' M : Tensor dim ['i', 'j'] R))
    (val2 (by decide : 'j' ≠ 'i') j i)
  refine hev.trans ?_
  have hC : contractAxes transposeSpec = [] := by
    rw [contractAxes_eq, allAxes_eq]
    decide
  have hnoC : ∀ c : Char, c ∉ contractAxes transposeSpec := fun c hc ↦ by
    rw [hC] at hc
    exact List.not_mem_nil hc
  let c0 : AxisVal dim (contractAxes transposeSpec) :=
    fun a ↦ absurd (List.mem_toFinset.mp a.2) (hnoC a.1)
  rw [Finset.sum_eq_single c0]
  · rw [Fin.prod_univ_one]
    unfold matrixToTensor
    have hr₁ := restrictVal_apply (opAxes_subset_broadcast transposeSpec 0)
      (joinVal c0 (val2 (by decide : 'j' ≠ 'i') j i))
      ⟨'i', List.mem_toFinset.mpr List.mem_cons_self⟩
    have hr₂ := restrictVal_apply (opAxes_subset_broadcast transposeSpec 0)
      (joinVal c0 (val2 (by decide : 'j' ≠ 'i') j i))
      ⟨'j', List.mem_toFinset.mpr (List.mem_cons_of_mem 'i' List.mem_cons_self)⟩
    have hj₁ := joinVal_apply_right c0 (val2 (by decide : 'j' ≠ 'i') j i)
      ⟨'i', List.mem_toFinset.mpr (opAxes_subset_broadcast transposeSpec 0 'i' List.mem_cons_self)⟩
      (hnoC 'i')
    have hj₂ := joinVal_apply_right c0 (val2 (by decide : 'j' ≠ 'i') j i)
      ⟨'j', List.mem_toFinset.mpr
        (opAxes_subset_broadcast transposeSpec 0 'j' (List.mem_cons_of_mem 'i' List.mem_cons_self))⟩
      (hnoC 'j')
    have h1 : restrictVal (opAxes_subset_broadcast transposeSpec 0)
        (joinVal c0 (val2 (by decide : 'j' ≠ 'i') j i))
        ⟨'i', List.mem_toFinset.mpr List.mem_cons_self⟩ = i :=
      hr₁.trans (hj₁.trans rfl)
    have h2 : restrictVal (opAxes_subset_broadcast transposeSpec 0)
        (joinVal c0 (val2 (by decide : 'j' ≠ 'i') j i))
        ⟨'j', List.mem_toFinset.mpr (List.mem_cons_of_mem 'i' List.mem_cons_self)⟩ = j :=
      hr₂.trans (hj₂.trans rfl)
    change M (restrictVal (opAxes_subset_broadcast transposeSpec 0)
        (joinVal c0 (val2 (by decide : 'j' ≠ 'i') j i))
        ⟨'i', List.mem_toFinset.mpr List.mem_cons_self⟩)
      (restrictVal (opAxes_subset_broadcast transposeSpec 0)
        (joinVal c0 (val2 (by decide : 'j' ≠ 'i') j i))
        ⟨'j', List.mem_toFinset.mpr (List.mem_cons_of_mem 'i' List.mem_cons_self)⟩) = M i j
    rw [h1, h2]
  · intro c _ hne
    exfalso
    apply hne
    ext a
    exact absurd (List.mem_toFinset.mp a.2) (hnoC a.1)
  · intro hmem
    exact absurd (Finset.mem_univ c0) hmem

/-- Column sum `"ij -> j"` keeps input axes `['i', 'j']` aligned as `broadcastAxes` (outer
contraction, NOP alignment, `main.tex:459, 543`), whereas row sum `"ij -> i"` requires transposing
to `['j', 'i']` (`main.tex:462, 544`). -/
public theorem colSum_vs_rowSum_layout :
    broadcastAxes colSumSpec = ['i', 'j'] ∧
      colSumSpec.opAxes 0 <:+ broadcastAxes colSumSpec ∧
      einHopsMultDepth colSumSpec = 1 ∧
      broadcastAxes rowSumSpec = ['j', 'i'] ∧
      ¬ (rowSumSpec.opAxes 0 <:+ broadcastAxes rowSumSpec) ∧
      einHopsMultDepth rowSumSpec = 2 := by
  have hcolC : contractAxes colSumSpec = ['i'] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hrowC : contractAxes rowSumSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hcolB : broadcastAxes colSumSpec = ['i', 'j'] := by rw [broadcastAxes_eq, hcolC]; rfl
  have hrowB : broadcastAxes rowSumSpec = ['j', 'i'] := by rw [broadcastAxes_eq, hrowC]; rfl
  have hd1 : treeMulDepth 1 = 0 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  refine ⟨hcolB, ?_, ?_, hrowB, ?_, ?_⟩
  · rw [hcolB]; decide
  · rw [einHopsMultDepth_eq, hcolB, hcolC, hd1]; decide
  · rw [hrowB]; decide
  · rw [einHopsMultDepth_eq, hrowB, hrowC, hd1]; decide

/-! ### Matrix-Vector & Matrix-Matrix Multiplication (Listings 3, 5 & Section 4.4) -/

/-- Einsum spec for matrix-vector product `"ij, j -> i"` (`main.tex:309`). -/
@[expose]
public def matVecSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['i', 'j'] else ['j']
  outAxes := ['i']
  opAxes_nodup _ := by split_ifs <;> decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, by decide⟩

/-- Einsum spec for matrix-matrix multiplication `"ij, jk -> ik"`
(`main.tex:401, 484, 546`). -/
@[expose]
public def matMulSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['i', 'j'] else ['j', 'k']
  outAxes := ['i', 'k']
  opAxes_nodup _ := by split_ifs <;> decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem sum_axisVal_singleton {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    {dim : α → ℕ} {C : List α} {a : α} (hC : C = [a]) (f : AxisVal dim C → R) :
    (∑ c : AxisVal dim C, f c) =
      ∑ x : Fin (dim a), f (fun b ↦ Fin.cast (by
        have hmem : ∀ u, u ∈ C → u = a := fun u hu ↦ by
          rw [hC, List.mem_singleton] at hu
          exact hu
        rw [hmem b.1 (List.mem_toFinset.mp b.2)]) x) := by
  have hmem : ∀ u, u ∈ C → u = a := fun u hu ↦ by
    rw [hC, List.mem_singleton] at hu
    exact hu
  let e : Fin (dim a) ≃ AxisVal dim C :=
    { toFun := fun x b ↦ Fin.cast (by rw [hmem b.1 (List.mem_toFinset.mp b.2)]) x
      invFun := fun c ↦ c ⟨a, List.mem_toFinset.mpr (by rw [hC]; exact List.mem_singleton.mpr rfl)⟩
      left_inv := fun x ↦ by
        simp only [Fin.cast_eq_self]
      right_inv := fun c ↦ by
        ext b
        have hb : b.1 = a := hmem b.1 (List.mem_toFinset.mp b.2)
        rcases b with ⟨bval, hbmem⟩
        dsimp only at hb ⊢
        subst hb
        rfl }
  exact (Equiv.sum_comp e f).symm

/-- Pair of operand tensors for `"ij, j -> i"`. -/
public def matVecOps {R : Type*} (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R) (v : Fin (dim 'j') → R) :
    (r : Fin 2) → Tensor dim (matVecSpec.opAxes r) R
  | ⟨0, _⟩ => matrixToTensor 'i' 'j' A
  | ⟨1, _⟩ => vecToTensor 'j' v

/-- Pair of operand tensors for `"ij, jk -> ik"`. -/
public def matMulOps {R : Type*} (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R)
    (B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) R) :
    (r : Fin 2) → Tensor dim (matMulSpec.opAxes r) R
  | ⟨0, _⟩ => matrixToTensor 'i' 'j' A
  | ⟨1, _⟩ => matrixToTensor 'j' 'k' B

/-- Evaluating `"ij, j -> i"` recovers `Matrix.mulVec` (`A *ᵥ v`, `main.tex:309`). -/
public theorem evalEinsum_matVec {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R) (v : Fin (dim 'j') → R)
    (i : Fin (dim 'i')) :
    evalEinsum matVecSpec dim (matVecOps dim A v) (val1 'i' i) = (A *ᵥ v) i := by
  have hev := evalEinsum_apply matVecSpec dim (matVecOps dim A v) (val1 'i' i)
  refine hev.trans ?_
  have hC : contractAxes matVecSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  rw [sum_axisVal_singleton hC]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two]
  have hjC : 'j' ∈ contractAxes matVecSpec := by rw [hC]; exact List.mem_singleton.mpr rfl
  have hiNC : 'i' ∉ contractAxes matVecSpec := by rw [hC]; decide
  set c : AxisVal dim (contractAxes matVecSpec) := fun b ↦ Fin.cast (by
    have hmem : ∀ u, u ∈ contractAxes matVecSpec → u = 'j' := fun u hu ↦ by
      rw [hC, List.mem_singleton] at hu; exact hu
    rw [hmem b.1 (List.mem_toFinset.mp b.2)]) j
  have hAi : restrictVal (opAxes_subset_broadcast matVecSpec 0) (joinVal c (val1 'i' i))
      ⟨'i', List.mem_toFinset.mpr List.mem_cons_self⟩ = i :=
    (restrictVal_apply (opAxes_subset_broadcast matVecSpec 0) (joinVal c (val1 'i' i)) _).trans
      ((joinVal_apply_right c (val1 'i' i) _ hiNC).trans rfl)
  have hAj : restrictVal (opAxes_subset_broadcast matVecSpec 0) (joinVal c (val1 'i' i))
      ⟨'j', List.mem_toFinset.mpr (List.mem_cons_of_mem 'i' List.mem_cons_self)⟩ = j :=
    (restrictVal_apply (opAxes_subset_broadcast matVecSpec 0) (joinVal c (val1 'i' i)) _).trans
      ((joinVal_apply_left c (val1 'i' i) _ hjC).trans rfl)
  have hvj : restrictVal (opAxes_subset_broadcast matVecSpec 1) (joinVal c (val1 'i' i))
      ⟨'j', List.mem_toFinset.mpr List.mem_cons_self⟩ = j :=
    (restrictVal_apply (opAxes_subset_broadcast matVecSpec 1) (joinVal c (val1 'i' i)) _).trans
      ((joinVal_apply_left c (val1 'i' i) _ hjC).trans rfl)
  change A (restrictVal (opAxes_subset_broadcast matVecSpec 0) (joinVal c (val1 'i' i))
        ⟨'i', List.mem_toFinset.mpr List.mem_cons_self⟩)
      (restrictVal (opAxes_subset_broadcast matVecSpec 0) (joinVal c (val1 'i' i))
        ⟨'j', List.mem_toFinset.mpr (List.mem_cons_of_mem 'i' List.mem_cons_self)⟩) *
    v (restrictVal (opAxes_subset_broadcast matVecSpec 1) (joinVal c (val1 'i' i))
        ⟨'j', List.mem_toFinset.mpr List.mem_cons_self⟩) = A i j * v j
  rw [hAi, hAj, hvj]

/-- Evaluating `"ij, jk -> ik"` recovers standard matrix multiplication `A * B`
(`main.tex:401, 484`). -/
public theorem evalEinsum_matMul {R : Type*} [CommSemiring R] (dim : Char → ℕ)
    (A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) R)
    (B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) R)
    (i : Fin (dim 'i')) (k : Fin (dim 'k')) :
    evalEinsum matMulSpec dim (matMulOps dim A B)
        (val2 (by decide : 'i' ≠ 'k') i k) = (A * B) i k := by
  have hev := evalEinsum_apply matMulSpec dim (matMulOps dim A B)
    (val2 (by decide : 'i' ≠ 'k') i k)
  refine hev.trans ?_
  have hC : contractAxes matMulSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  rw [sum_axisVal_singleton hC]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two]
  have hjC : 'j' ∈ contractAxes matMulSpec := by rw [hC]; exact List.mem_singleton.mpr rfl
  have hiNC : 'i' ∉ contractAxes matMulSpec := by rw [hC]; decide
  have hkNC : 'k' ∉ contractAxes matMulSpec := by rw [hC]; decide
  set y : AxisVal dim matMulSpec.outAxes := val2 (by decide : 'i' ≠ 'k') i k
  set c : AxisVal dim (contractAxes matMulSpec) := fun b ↦ Fin.cast (by
    have hmem : ∀ u, u ∈ contractAxes matMulSpec → u = 'j' := fun u hu ↦ by
      rw [hC, List.mem_singleton] at hu; exact hu
    rw [hmem b.1 (List.mem_toFinset.mp b.2)]) j
  have hAi : restrictVal (opAxes_subset_broadcast matMulSpec 0) (joinVal c y)
      ⟨'i', List.mem_toFinset.mpr List.mem_cons_self⟩ = i :=
    (restrictVal_apply (opAxes_subset_broadcast matMulSpec 0) (joinVal c y) _).trans
      ((joinVal_apply_right c y _ hiNC).trans rfl)
  have hAj : restrictVal (opAxes_subset_broadcast matMulSpec 0) (joinVal c y)
      ⟨'j', List.mem_toFinset.mpr (List.mem_cons_of_mem 'i' List.mem_cons_self)⟩ = j :=
    (restrictVal_apply (opAxes_subset_broadcast matMulSpec 0) (joinVal c y) _).trans
      ((joinVal_apply_left c y _ hjC).trans rfl)
  have hBj : restrictVal (opAxes_subset_broadcast matMulSpec 1) (joinVal c y)
      ⟨'j', List.mem_toFinset.mpr List.mem_cons_self⟩ = j :=
    (restrictVal_apply (opAxes_subset_broadcast matMulSpec 1) (joinVal c y) _).trans
      ((joinVal_apply_left c y _ hjC).trans rfl)
  have hBk : restrictVal (opAxes_subset_broadcast matMulSpec 1) (joinVal c y)
      ⟨'k', List.mem_toFinset.mpr (List.mem_cons_of_mem 'j' List.mem_cons_self)⟩ = k :=
    (restrictVal_apply (opAxes_subset_broadcast matMulSpec 1) (joinVal c y) _).trans
      ((joinVal_apply_right c y _ hkNC).trans rfl)
  change A (restrictVal (opAxes_subset_broadcast matMulSpec 0) (joinVal c y)
        ⟨'i', List.mem_toFinset.mpr List.mem_cons_self⟩)
      (restrictVal (opAxes_subset_broadcast matMulSpec 0) (joinVal c y)
        ⟨'j', List.mem_toFinset.mpr (List.mem_cons_of_mem 'i' List.mem_cons_self)⟩) *
    B (restrictVal (opAxes_subset_broadcast matMulSpec 1) (joinVal c y)
        ⟨'j', List.mem_toFinset.mpr List.mem_cons_self⟩)
      (restrictVal (opAxes_subset_broadcast matMulSpec 1) (joinVal c y)
        ⟨'k', List.mem_toFinset.mpr (List.mem_cons_of_mem 'j' List.mem_cons_self)⟩) =
      A i j * B j k
  rw [hAi, hAj, hBj, hBk]

/-- Section 4.4 / Listing 5 / Figure 6 running example (`main.tex:399–401, 483–496`):
`(4,5) × (5,2) → (4,2)` padded to `(4,8)` and `(8,2)` uses broadcast order `"jik"` (`64 = 2^6`
slots), contraction stride `8`, `log₂(8) = 3` reduction rotations, multiplicative depth `3`,
and `einHopsEval` computes the exact Listing 5 matrix product (with entry `(0,0) = 95`). -/
public theorem section4_4_running_example :
    let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else if c = 'j' then 5 else 2
    let exp : Char → ℕ := fun c ↦ if c = 'i' then 2 else if c = 'j' then 3 else 1
    broadcastAxes matMulSpec = ['j', 'i', 'k'] ∧
      shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes matMulSpec) = 64 ∧
      axisStride (fun a ↦ 2 ^ exp a) (broadcastAxes matMulSpec) 'j' = 8 ∧
      reduceRotCount exp (contractAxes matMulSpec) = 3 ∧
      einHopsMultDepth matMulSpec = 3 ∧
      (∀ (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes matMulSpec) ≤ 2 ^ 6),
        let A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) ℤ :=
          Matrix.of fun i j ↦ (5 * i.val + j.val + 1 : ℤ)
        let B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) ℤ :=
          Matrix.of fun j k ↦ (2 * j.val + k.val + 1 : ℤ)
        let out := einHopsEval matMulSpec exp 6 8 8 hfit
          (fun r ↦ packTensor (fun a _ ↦ Nat.two_pow_pos (exp a))
            (zeroPadTensor (matMulOps dim A B r)))
        ∀ (i : Fin (dim 'i')) (k : Fin (dim 'k')),
          unpackTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (by decide) out
            (embedVal (by intro a; dsimp only [dim, exp]; split_ifs <;> omega)
              (val2 (by decide : 'i' ≠ 'k') i k)) = (A * B) i k) ∧
      ((Matrix.of fun (i : Fin 4) (j : Fin 5) ↦ (5 * i.val + j.val + 1 : ℤ)) *
        (Matrix.of fun (j : Fin 5) (k : Fin 2) ↦ (2 * j.val + k.val + 1 : ℤ))) 0 0 = 95 := by
  dsimp only
  have hC : contractAxes matMulSpec = ['j'] := by rw [contractAxes_eq, allAxes_eq]; decide
  have hB : broadcastAxes matMulSpec = ['j', 'i', 'k'] := by rw [broadcastAxes_eq, hC]; rfl
  have hd2 : treeMulDepth 2 = 1 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  refine ⟨hB, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · rw [hB]; decide
  · rw [hB, axisStride_cons]; decide
  · rw [reduceRotCount_eq, hC]; decide
  · rw [einHopsMultDepth_eq, hB, hC, hd2]; decide
  · intro hfit i k
    let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else if c = 'j' then 5 else 2
    let exp : Char → ℕ := fun c ↦ if c = 'i' then 2 else if c = 'j' then 3 else 1
    let A : Matrix (Fin (dim 'i')) (Fin (dim 'j')) ℤ :=
      Matrix.of fun i j ↦ (5 * i.val + j.val + 1 : ℤ)
    let B : Matrix (Fin (dim 'j')) (Fin (dim 'k')) ℤ :=
      Matrix.of fun j k ↦ (2 * j.val + k.val + 1 : ℤ)
    have hpad : ∀ a, dim a ≤ 2 ^ exp a := fun a ↦ by
      dsimp only [dim, exp]
      split_ifs <;> omega
    have h1 := einHopsEval_unpack_logical (by decide : 1 ≤ 2) matMulSpec exp hpad hfit
      (by decide : 2 ^ 6 ≤ 8 * 8) (matMulOps dim A B) (val2 (by decide : 'i' ≠ 'k') i k)
    exact h1.trans (evalEinsum_matMul dim A B i k)

/-! ### Batched MatMul, Multi-Head Attention, Ternary Ops, and 5-D Contraction (Table 1 & §6.2.3) -/

/-- Einsum spec for batched matrix multiplication `"bij, bjk -> bik"` (`main.tex:174, 551`). -/
@[expose]
public def batchedMatMulSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['b', 'i', 'j'] else ['b', 'j', 'k']
  outAxes := ['b', 'i', 'k']
  opAxes_nodup _ := by split_ifs <;> decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Einsum spec for multi-head self-attention scores `"bthd, bThd -> bhtT"`
(`main.tex:347, 604`). -/
@[expose]
public def mhaScoresSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['b', 't', 'h', 'd'] else ['b', 'T', 'h', 'd']
  outAxes := ['b', 'h', 't', 'T']
  opAxes_nodup _ := by split_ifs <;> decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Einsum spec for 3-way Hadamard product `"ij, ij, ij -> ij"` (`main.tex:552`). -/
@[expose]
public def hadamard3Spec : EinsumSpec Char 3 where
  opAxes _ := ['i', 'j']
  outAxes := ['i', 'j']
  opAxes_nodup _ := by decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨0, by decide⟩

/-- Einsum spec for chained matrix multiplication `"ij, jk, kl -> il"` (`main.tex:553`). -/
@[expose]
public def chainedMatMulSpec : EinsumSpec Char 3 where
  opAxes r := if r.val = 0 then ['i', 'j'] else if r.val = 1 then ['j', 'k'] else ['k', 'l']
  outAxes := ['i', 'l']
  opAxes_nodup _ := by split_ifs <;> decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

/-- Einsum spec for bilinear transform `"ik, jkl, il -> ij"` (`main.tex:554`). -/
@[expose]
public def bilinearSpec : EinsumSpec Char 3 where
  opAxes r :=
    if r.val = 0 then ['i', 'k'] else if r.val = 1 then ['j', 'k', 'l'] else ['i', 'l']
  outAxes := ['i', 'j']
  opAxes_nodup _ := by split_ifs <;> decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- Einsum spec for 5-D tensor contraction `"pqrs, tuqvr -> pstuv"` (`main.tex:202, 555`). -/
@[expose]
public def tensorContract5DSpec : EinsumSpec Char 2 where
  opAxes r := if r.val = 0 then ['p', 'q', 'r', 's'] else ['t', 'u', 'q', 'v', 'r']
  outAxes := ['p', 's', 't', 'u', 'v']
  opAxes_nodup _ := by split_ifs <;> decide
  outAxes_nodup := by decide
  outAxes_subset a ha := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩

/-- Table 1 & Section 6.1/6.2.3 resource verification (`main.tex:551–555, 590, 604`):
- `batchedMatMulSpec` has depth `3` and contract axis `['j']`.
- `mhaScoresSpec` with `(b=2, t=5, T=5, h=8, d=16)` padded to `(2, 8, 8, 8, 16)` fits in exactly
  `16384 = 2^14` slots with depth `3` and `log₂(16) = 4` reduction rotations.
- `hadamard3Spec` needs no BSGS alignment or final mask and runs in depth `2 ≤ 3`.
- `chainedMatMulSpec` and `bilinearSpec` both have exact multiplicative depth `4`.
- `tensorContract5DSpec` with Table 1 input shapes `(2, 4, 8, 8)` and `(1, 4, 4, 2, 8)` fits in
  `4096 ≤ 16384 = 2^14` slots with depth `3`. -/
public theorem table1_and_mha_configurations :
    let expMha : Char → ℕ := fun c ↦
      if c = 'b' then 1 else if c = 't' then 3 else if c = 'T' then 3
      else if c = 'h' then 3 else 4
    let exp5D : Char → ℕ := fun c ↦
      if c = 'p' then 1 else if c = 'q' then 2 else if c = 'r' then 3
      else if c = 's' then 3 else if c = 't' then 0 else if c = 'u' then 2 else 1
    einHopsMultDepth batchedMatMulSpec = 3 ∧
      einHopsMultDepth mhaScoresSpec = 3 ∧
      shapeProd (fun a ↦ 2 ^ expMha a) (broadcastAxes mhaScoresSpec) = 16384 ∧
      reduceRotCount expMha (contractAxes mhaScoresSpec) = 4 ∧
      einHopsMultDepth hadamard3Spec = 2 ∧
      einHopsMultDepth chainedMatMulSpec = 4 ∧
      einHopsMultDepth bilinearSpec = 4 ∧
      einHopsMultDepth tensorContract5DSpec = 3 ∧
      shapeProd (fun a ↦ 2 ^ exp5D a) (broadcastAxes tensorContract5DSpec) = 4096 := by
  dsimp only
  have hd2 : treeMulDepth 2 = 1 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  have hd3 : treeMulDepth 3 = 2 := by rw [treeMulDepth_eq_clog (by decide)]; decide
  have hbmC : contractAxes batchedMatMulSpec = ['j'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hbmB : broadcastAxes batchedMatMulSpec = ['j', 'b', 'i', 'k'] := by
    rw [broadcastAxes_eq, hbmC]; rfl
  have hmhaC : contractAxes mhaScoresSpec = ['d'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hmhaB : broadcastAxes mhaScoresSpec = ['d', 'b', 'h', 't', 'T'] := by
    rw [broadcastAxes_eq, hmhaC]; rfl
  have hhadC : contractAxes hadamard3Spec = [] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hhadB : broadcastAxes hadamard3Spec = ['i', 'j'] := by
    rw [broadcastAxes_eq, hhadC]; rfl
  have hchC : contractAxes chainedMatMulSpec = ['j', 'k'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hchB : broadcastAxes chainedMatMulSpec = ['j', 'k', 'i', 'l'] := by
    rw [broadcastAxes_eq, hchC]; rfl
  have hbilC : contractAxes bilinearSpec = ['k', 'l'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have hbilB : broadcastAxes bilinearSpec = ['k', 'l', 'i', 'j'] := by
    rw [broadcastAxes_eq, hbilC]; rfl
  have h5dC : contractAxes tensorContract5DSpec = ['q', 'r'] := by
    rw [contractAxes_eq, allAxes_eq]; decide
  have h5dB : broadcastAxes tensorContract5DSpec = ['q', 'r', 'p', 's', 't', 'u', 'v'] := by
    rw [broadcastAxes_eq, h5dC]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [einHopsMultDepth_eq, hbmB, hbmC, hd2]; decide
  · rw [einHopsMultDepth_eq, hmhaB, hmhaC, hd2]; decide
  · rw [hmhaB]; decide
  · rw [reduceRotCount_eq, hmhaC]; decide
  · rw [einHopsMultDepth_eq, hhadB, hhadC, hd3]; decide
  · rw [einHopsMultDepth_eq, hchB, hchC, hd3]; decide
  · rw [einHopsMultDepth_eq, hbilB, hbilC, hd3]; decide
  · rw [einHopsMultDepth_eq, h5dB, h5dC, hd2]; decide
  · rw [h5dB]; decide

/-- Figure 4 (bottom) sharpness witness (`main.tex:429, 445`):
inserting an inner dimension `(4, 1) → (4, 2)` (axis list `['i'] ↦ ['i', 'j']` with `dim i = 4`,
`dim j = 2`) strides existing elements by `2` — mapping source slot `1` to target slot `2 ≠ 1`
and leaving target slot `1` as a placeholder (`none`) — so a non-identity slot-alignment matrix
is strictly required (unlike outer expansion `outerExpand_eq_nop`). -/
public theorem inner_expand_requires_permutation :
    let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else 2
    let hsub : ∀ a ∈ (['i'] : List Char), a ∈ (['i', 'j'] : List Char) := fun a ha ↦ by
      rw [List.mem_singleton] at ha
      subst ha
      decide
    let hpos₁ : ∀ a ∈ (['i'] : List Char), 0 < dim a := fun a ha ↦ by
      rw [List.mem_singleton] at ha
      subst ha
      decide
    let hpos₂ : ∀ a ∈ (['i', 'j'] : List Char), 0 < dim a := fun a ha ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    expandAlignSrc hsub hpos₁ hpos₂ (S := 8) (by decide) ⟨2, by decide⟩ = some ⟨1, by decide⟩ ∧
      expandAlignSrc hsub hpos₁ hpos₂ (S := 8) (by decide) ⟨1, by decide⟩ = none := by
  dsimp only
  let dim : Char → ℕ := fun c ↦ if c = 'i' then 4 else 2
  let hsub : ∀ a ∈ (['i'] : List Char), a ∈ (['i', 'j'] : List Char) := fun a ha ↦ by
    rw [List.mem_singleton] at ha; subst ha; decide
  let hpos₁ : ∀ a ∈ (['i'] : List Char), 0 < dim a := fun a ha ↦ by
    rw [List.mem_singleton] at ha; subst ha; decide
  let hpos₂ : ∀ a ∈ (['i', 'j'] : List Char), 0 < dim a := fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> decide
  constructor
  · rw [expandAlignSrc_eq_some_of_zero hsub hpos₁ hpos₂ _ ⟨2, by decide⟩ (by decide)]
    · congr 1
      apply Fin.ext
      dsimp only
      rw [flatIdx_cons, flatIdx_nil, shapeProd_nil, mul_one, add_zero, restrictVal_apply,
        unflatVal_cons_head]
      decide
    · intro a hna
      have ha : a.1 = 'j' := by
        have hm := List.mem_toFinset.mp a.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hm.resolve_left (fun h ↦ hna (by rw [h]; exact List.mem_singleton.mpr rfl))
      have hne : a.1 ≠ 'i' := by rw [ha]; decide
      rw [unflatVal_cons_tail dim 'i' ['j'] hpos₂ 2 a hne]
      have hcast : (⟨a.1, List.mem_toFinset.mpr
          ((List.mem_cons.mp (List.mem_toFinset.mp a.2)).resolve_left hne)⟩ :
          (['j'] : List Char).toFinset) =
          ⟨'j', List.mem_toFinset.mpr List.mem_cons_self⟩ := Subtype.ext ha
      rw [hcast, unflatVal_cons_head]
      decide
  · apply expandAlignSrc_eq_none_of_nonzero hsub hpos₁ hpos₂ _ ⟨1, by decide⟩
      ⟨'j', List.mem_toFinset.mpr (by decide)⟩ (by decide)
    rw [unflatVal_cons_tail dim 'i' ['j'] hpos₂ 1
      ⟨'j', List.mem_toFinset.mpr (by decide)⟩ (by decide)]
    rw [unflatVal_cons_head]
    decide

end Papers.arxiv_2507_07972
