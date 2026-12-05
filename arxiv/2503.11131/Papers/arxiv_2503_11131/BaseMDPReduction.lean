module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11131.BalancedCode
public import Papers.arxiv_2503_11131.LinearAlgebraPolyTime
public import Papers.arxiv_2503_11131.TensorRank

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Quadratic-Equations to Distinguished-Coordinate MDP Reduction (`arXiv:2503.11131`)

This module formalizes the core base reduction of Section 4 and Appendix B of `arXiv:2503.11131`:
from homogeneous quadratic equations with a distinguished coordinate (`DistHomQuadEqPromise F`) to
distinguished-coordinate gap minimum distance (`DistGapMDP F (1 + 2 / (3 * |F| + 1))`).

## Construction

Given a homogeneous quadratic system `sys` in `n` variables over a finite field `F` of size `q`:

1. Pad by two dummy variables (`n' = n + 2`) with constraints `X_{n, n} = 0` and
   `X_{n + 1, n + 1} = 0`. The symmetric rank-2 matrix `e_n e_{n+1}ᵀ + e_{n+1} e_nᵀ` guarantees
   that both the output subspace `V` and its zero-last-coordinate slice `{w ∈ V | w_last = 0}`
   are unconditionally nontrivial without introducing any rank-1 solutions.
2. Construct the `(1 / (9 * q))`-balanced code generator matrix `C = balancedCodeMatrix F (18 * q)
   (n + 2)` of blocklength `N = Q ^ 2` (`Q = q ^ m`, `18 * q * (n + 2) ≤ Q ≤ 18 * q ^ 2 * (n + 2)`).
3. Compute a linearly independent basis `B` of the linear solution space
   `{X ∈ F ^ (n' × n') | Q_ℓ(X) = 0, X_{n, n} = 0, X_{n+1, n+1} = 0, Xᵀ = X}` via
   `nonzeroKernelBasisList`, and map each `X ∈ B` to `flat(C * X * Cᵀ) ++ [X_{n-1, n-1}]`.

## Main results

- `quadEqToBaseDistMDP`: the polynomial-time base reduction (`main.tex:335-363, 452-468`).
- `quadEqToBaseDistMDP_yes`, `quadEqToBaseDistMDP_no`: completeness and soundness with gap
  `baseGapFactor F = 1 + 2 / (3 * |F| + 1)`.
- `quadEqToBaseDistMDP_zero_last_spec`: nontriviality and distance lower bound on the
  zero-last-coordinate direction subspace `{w ∈ V | w_last = 0}` used for Remark 14 (`GapRNC`).
- `computableInPolyTime_quadEqToBaseDistMDP`: deterministic polynomial-time computability.
-/

public section

namespace Papers.arxiv_2503_11131

open scoped Matrix

open Finset Submodule

private lemma getD_of_lt_b {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma getD_of_le_b {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private lemma getD_append_left_b {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [getD_of_lt_b (l₁ ++ l₂) d (by simp; omega), List.getElem_append_left hi,
    getD_of_lt_b l₁ d hi]

private lemma getD_append_right_b {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h : i < (l₁ ++ l₂).length
  · rw [getD_of_lt_b (l₁ ++ l₂) d h, List.getElem_append_right hi,
      getD_of_lt_b l₂ d (by simp at h; omega)]
  · rw [getD_of_le_b (l₁ ++ l₂) d (by omega), getD_of_le_b l₂ d (by simp at h; omega)]

private lemma flatMap_getD_of_const_len {α β : Type*} (L : List α) (f : α → List β) (d : β)
    (b : ℕ) (hb : ∀ a ∈ L, (f a).length = b) :
    ∀ {p q : ℕ} (hp : p < L.length), q < b →
      (L.flatMap f).getD (p * b + q) d = (f (L[p]'hp)).getD q d := by
  induction L with
  | nil => intro p _ hp _; exact absurd hp (Nat.not_lt_zero p)
  | cons a L ih =>
    intro p q hp hq
    rw [List.flatMap_cons]
    have ha : (f a).length = b := hb a List.mem_cons_self
    cases p with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [getD_append_left_b _ _ _ (by omega)]
    | succ p' =>
      have hle : (f a).length ≤ (p' + 1) * b + q := by rw [ha, Nat.succ_mul]; omega
      rw [getD_append_right_b _ _ _ hle, ha,
        show (p' + 1) * b + q - b = p' * b + q by rw [Nat.succ_mul]; omega]
      exact ih (fun a' ha' => hb a' (List.mem_cons_of_mem _ ha')) (by simpa using hp) hq

/-! ### Base reduction definitions -/

/-- Base constant inapproximability gap `1 + 2 / (3 * |F| + 1)` achieved before tensoring
(`main.tex:363`). -/
noncomputable def baseGapFactor (F : Type) [Fintype F] : ℝ :=
  1 + 2 / (3 * (Fintype.card F : ℝ) + 1)

/-- Unfolding formula for `baseGapFactor`. -/
theorem baseGapFactor_eq (F : Type) [Fintype F] :
    baseGapFactor F = 1 + 2 / (3 * (Fintype.card F : ℝ) + 1) := by
  rfl

/-- `1 < baseGapFactor F` for every finite field `F`. -/
theorem one_lt_baseGapFactor (F : Type) [Field F] [Fintype F] : 1 < baseGapFactor F := by
  unfold baseGapFactor
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hden : (0 : ℝ) < 3 * (Fintype.card F : ℝ) + 1 := by linarith
  linarith [div_pos (show (0 : ℝ) < 2 by norm_num) hden]

/-- Flatten a quadratic equation matrix `M` (`n × n`) into a row constraint on `(n + 2) × (n + 2)`
matrices padded with zeros on the two dummy indices `n` and `n + 1`. -/
@[expose] def padQuadRow {F : Type*} [Zero F] (n : ℕ) (M : List (List F)) : List F :=
  let n' := n + 2
  (List.range n').flatMap fun i =>
    (List.range n').map fun j =>
      if i < n ∧ j < n then (M.getD i []).getD j 0 else 0

/-- Parity-check rows enforcing `Q_ℓ(X) = 0`, `X_{n,n} = 0`, `X_{n+1,n+1} = 0`, and `Xᵀ = X` on
flattened `(n + 2) × (n + 2)` matrices `X`. -/
@[expose] def baseConstraintRows {F : Type} [Ring F] (sys : QuadEqSystem F) : List (List F) :=
  let n := sys.numVars
  let n' := n + 2
  let eqRows := sys.equations.map (padQuadRow n)
  let dummyRows : List (List F) :=
    [ (List.range (n' * n')).map fun idx => if idx == n * n' + n then (1 : F) else 0,
      (List.range (n' * n')).map fun idx =>
        if idx == (n + 1) * n' + (n + 1) then (1 : F) else 0 ]
  let symRows : List (List F) :=
    (List.range n').flatMap fun i =>
      (List.range n').map fun j =>
        (List.range (n' * n')).map fun idx =>
          (if idx == i * n' + j then (1 : F) else 0) -
            (if idx == j * n' + i then (1 : F) else 0)
  eqRows ++ dummyRows ++ symRows

/-- Apply the linear transformation `X ↦ flat(C * X * Cᵀ) ++ [X_{lastOrig, lastOrig}]` to a
flattened row-major `n' × n'` matrix `xList`, given code matrix row list `C`. -/
@[expose] def mapKernelVec {F : Type*} [Ring F] (n' lastOrig : ℕ) (C : List (List F))
    (xList : List F) : List F :=
  let CX : List (List F) := C.map fun crow =>
    (List.range n').map fun j =>
      (List.range n').foldl
        (fun acc k => acc + crow.getD k 0 * xList.getD (k * n' + j) 0) 0
  let flatProd : List F := CX.flatMap fun cxRow => C.map fun crow => listDot cxRow crow
  flatProd ++ [xList.getD (lastOrig * n' + lastOrig) 0]

/-- **Base reduction (`main.tex:335-363, 452-468`)** from homogeneous quadratic equations to
distinguished-coordinate gap MDP with gap `baseGapFactor F = 1 + 2 / (3 * |F| + 1)`. -/
@[expose] noncomputable def quadEqToBaseDistMDP (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (sys : QuadEqSystem F) : GapMDPInstance F :=
  let n := sys.numVars
  let n' := n + 2
  let lastOrig := n - 1
  let q := Fintype.card F
  let C := balancedCodeMatrix F (18 * q) n'
  let N := C.length
  let rows := baseConstraintRows sys
  let B := nonzeroKernelBasisList F (n' * n') rows
  let basis := B.map (mapKernelVec n' lastOrig C)
  let u := (q - 1) * (N / q)
  ⟨⟨N * N + 1, basis⟩, u * u + 1⟩

/-! ### Matrix flattening and linear-algebra correspondence -/

/-- Unflatten a length-`(n' * n')` vector into an `n' × n'` matrix via row-major indexing. -/
private def unflattenMat {F : Type*} (n' : ℕ) (v : Fin (n' * n') → F) :
    Matrix (Fin n') (Fin n') F :=
  fun i j => v (finProdFinEquiv (i, j))

/-- Flatten an `n' × n'` matrix into a length-`(n' * n')` vector via row-major indexing. -/
private def flattenMat {F : Type*} {n' : ℕ} (X : Matrix (Fin n') (Fin n') F) :
    Fin (n' * n') → F :=
  fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private lemma finProdFinEquiv_val {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i, j)).val = i.val * b + j.val := by
  change j.val + b * i.val = i.val * b + j.val
  ring

private lemma unflatten_flatten {F : Type*} {n' : ℕ} (X : Matrix (Fin n') (Fin n') F) :
    unflattenMat n' (flattenMat X) = X := by
  ext i j
  simp [unflattenMat, flattenMat]

private lemma flatten_unflatten {F : Type*} {n' : ℕ} (v : Fin (n' * n') → F) :
    flattenMat (unflattenMat n' v) = v := by
  ext k
  simp only [unflattenMat, flattenMat, Prod.mk.eta, Equiv.apply_symm_apply]

private lemma foldl_add_range {F : Type*} [Semiring F] (f : ℕ → F) :
    ∀ (m : ℕ) (acc : F),
      (List.range m).foldl (fun s k => s + f k) acc = acc + ∑ k : Fin m, f k.val
  | 0, acc => by simp
  | m + 1, acc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_add_range f m acc, Fin.sum_univ_castSucc, add_assoc]
    rfl

private lemma length_mapKernelVec {F : Type*} [Ring F] (n' lastOrig : ℕ)
    (C : List (List F)) (xList : List F) :
    (mapKernelVec n' lastOrig C xList).length = C.length * C.length + 1 := by
  simp only [mapKernelVec, List.length_append, List.length_singleton, List.length_flatMap,
    List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The linear map `X ↦ flat(C * X * Cᵀ) ++ [X_{lastOrig, lastOrig}]` as an `F`-linear map on
flattened `n' × n'` vectors. -/
private def phiLin {F : Type*} [CommRing F] {N n' : ℕ} (C : Matrix (Fin N) (Fin n') F)
    (lastOrig : Fin n') : (Fin (n' * n') → F) →ₗ[F] (Fin (N * N + 1) → F) where
  toFun v idx :=
    if h : idx.val < N * N then
      let p := finProdFinEquiv.symm ⟨idx.val, h⟩
      (C * unflattenMat n' v * Cᵀ) p.1 p.2
    else
      unflattenMat n' v lastOrig lastOrig
  map_add' u v := by
    ext idx
    have hunf : unflattenMat n' (u + v) = unflattenMat n' u + unflattenMat n' v := rfl
    by_cases h : idx.val < N * N <;>
      simp only [h, ↓reduceDIte, hunf, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
        Pi.add_apply]
  map_smul' a v := by
    ext idx
    have hunf : unflattenMat n' (a • v) = a • unflattenMat n' v := rfl
    by_cases h : idx.val < N * N <;>
      simp only [h, ↓reduceDIte, hunf, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul, Pi.smul_apply, RingHom.id_apply]

private lemma phiLin_injective {F : Type*} [Field F] {N n' : ℕ} {C : Matrix (Fin N) (Fin n') F}
    (hC : Function.Injective C.mulVecLin) (lastOrig : Fin n') :
    Function.Injective (phiLin C lastOrig) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hmat0 : C * unflattenMat n' v * Cᵀ = 0 := by
    ext a b
    have hidx : (finProdFinEquiv (a, b)).val < N * N := (finProdFinEquiv (a, b)).isLt
    have h0 := congrFun hv ⟨(finProdFinEquiv (a, b)).val, by omega⟩
    simp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, hidx, ↓reduceDIte, Fin.eta,
      Equiv.symm_apply_apply, Pi.zero_apply] at h0
    exact h0
  have hrk : (unflattenMat n' v).rank = 0 := by
    rw [← rank_mul_mul_transpose_eq hC, hmat0, Matrix.rank_zero]
  have hX0 : unflattenMat n' v = 0 := by
    have hbot : LinearMap.range (unflattenMat n' v).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.1 hrk
    ext i j
    have hcol : (unflattenMat n' v).col j ∈ LinearMap.range (unflattenMat n' v).mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      ext r
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
    rw [hbot, Submodule.mem_bot] at hcol
    exact congrFun hcol i
  rw [← flatten_unflatten v, hX0]
  rfl

private lemma vecOfList_mapKernelVec {F : Type*} [CommRing F] {N n' : ℕ}
    {C : List (List F)} (hClen : C.length = N) (hCrows : ∀ r ∈ C, r.length = n')
    (lastOrig : Fin n') (xList : List F) :
    vecOfList (N * N + 1) (mapKernelVec n' lastOrig.val C xList) =
      phiLin (matOfList N n' C) lastOrig (vecOfList (n' * n') xList) := by
  set Cm := matOfList N n' C
  set X := unflattenMat n' (vecOfList (n' * n') xList)
  have hX_apply : ∀ (i j : Fin n'), X i j = xList.getD (i.val * n' + j.val) 0 := fun i j => by
    simp only [X, unflattenMat, vecOfList_apply, finProdFinEquiv_val]
  let CX : List (List F) := C.map fun crow =>
    (List.range n').map fun j =>
      (List.range n').foldl
        (fun acc k => acc + crow.getD k 0 * xList.getD (k * n' + j) 0) 0
  have hCX_len : CX.length = N := by simp [CX, hClen]
  have hCX_row_len : ∀ r ∈ CX, r.length = n' := by
    intro r hr
    simp only [CX, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  have hCX_entry : ∀ (a : Fin N) (j : Fin n'),
      (CX[a.val]'(by omega)).getD j.val 0 = (Cm * X) a j := fun a j => by
    have hlt : j.val < (CX[a.val]'(by omega)).length := by
      rw [hCX_row_len _ (List.getElem_mem _)]; exact j.isLt
    rw [getD_of_lt_b _ _ hlt]
    simp only [CX, List.getElem_map, List.getElem_range]
    rw [foldl_add_range _ n' 0, zero_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hX_apply k j]
    congr 1
    simp only [Cm, matOfList_apply]
    rw [getD_of_lt_b C [] (by rw [hClen]; exact a.isLt)]
  have hdot_CX : ∀ (a b : Fin N),
      listDot (CX[a.val]'(by omega)) (C[b.val]'(by omega)) = (Cm * X * Cmᵀ) a b := fun a b => by
    have hrow_b : (C[b.val]'(by omega)).length = n' := hCrows _ (List.getElem_mem _)
    rw [listDot_eq_dotProduct_right hrow_b, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [vecOfList_apply, hCX_entry a j, Matrix.transpose_apply, Cm, matOfList_apply]
    rw [getD_of_lt_b C [] (by rw [hClen]; exact b.isLt)]
  ext idx
  simp only [vecOfList_apply, mapKernelVec, phiLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hflat_len : (CX.flatMap fun cxRow => C.map fun crow => listDot cxRow crow).length =
      N * N := by
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
      smul_eq_mul, hCX_len, hClen]
  by_cases hlt : idx.val < N * N
  · simp only [hlt, ↓reduceDIte]
    change ((CX.flatMap fun cxRow => C.map fun crow => listDot cxRow crow) ++
      [xList.getD (lastOrig.val * n' + lastOrig.val) 0]).getD idx.val 0 = _
    rw [getD_append_left_b _ _ _ (by omega)]
    set p := finProdFinEquiv.symm ⟨idx.val, hlt⟩
    have hidx_eq : idx.val = p.1.val * N + p.2.val := by
      have h1 : finProdFinEquiv p = ⟨idx.val, hlt⟩ := Equiv.apply_symm_apply _ _
      have := congrArg Fin.val h1
      rw [finProdFinEquiv_val] at this
      exact this.symm
    rw [hidx_eq]
    have hsub := flatMap_getD_of_const_len CX (fun cxRow => C.map fun crow => listDot cxRow crow)
      (0 : F) N (fun _ _ => by simp [hClen]) (p := p.1.val) (q := p.2.val) (by omega) p.2.isLt
    rw [hsub, getD_of_lt_b _ _ (by simp [hClen]), List.getElem_map, hdot_CX p.1 p.2]
  · simp only [hlt, ↓reduceDIte]
    have heq : idx.val = N * N := by omega
    change ((CX.flatMap fun cxRow => C.map fun crow => listDot cxRow crow) ++
      [xList.getD (lastOrig.val * n' + lastOrig.val) 0]).getD idx.val 0 = X lastOrig lastOrig
    rw [getD_append_right_b _ _ _ (by omega), hflat_len, heq, Nat.sub_self, List.getD_cons_zero]
    exact (hX_apply lastOrig lastOrig).symm

private lemma hammingNorm_phiLin_eq {F : Type*} [CommRing F] [DecidableEq F] {N n' : ℕ}
    (C : Matrix (Fin N) (Fin n') F) (lastOrig : Fin n') (v : Fin (n' * n') → F) :
    hammingNorm (phiLin C lastOrig v) =
      matrixHammingWeight (C * unflattenMat n' v * Cᵀ) +
        if unflattenMat n' v lastOrig lastOrig ≠ 0 then 1 else 0 := by
  have hsplit : hammingNorm (phiLin C lastOrig v) =
      (Finset.univ.filter fun idx : Fin (N * N) =>
        phiLin C lastOrig v idx.castSucc ≠ 0).card +
      if phiLin C lastOrig v (Fin.last (N * N)) ≠ 0 then 1 else 0 := by
    simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_castSucc]
  rw [hsplit]
  congr 1
  · rw [matrixHammingWeight_eq_hammingNorm]
    simp only [hammingNorm]
    refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_filter] at hidx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, idx.isLt,
        ↓reduceDIte, Fin.eta] using hidx.2
    · intro _ _ _ _ h; exact finProdFinEquiv.symm.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc,
        (finProdFinEquiv p).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] using hp.2
  · simp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last, lt_self_iff_false,
      ↓reduceDIte]

private lemma phiLin_last {F : Type*} [CommRing F] {N n' : ℕ}
    (C : Matrix (Fin N) (Fin n') F) (lastOrig : Fin n') (v : Fin (n' * n') → F) :
    phiLin C lastOrig v ⟨N * N, Nat.lt_succ_self (N * N)⟩ =
      unflattenMat n' v lastOrig lastOrig := by
  simp [phiLin]

/-! ### Characterization of the kernel of `baseConstraintRows` -/

private theorem dotProduct_baseConstraintRows_iff {F : Type} [Field F]
    (sys : QuadEqSystem F) (X : Matrix (Fin (sys.numVars + 2)) (Fin (sys.numVars + 2)) F) :
    (∀ a ∈ baseConstraintRows sys,
      vecOfList ((sys.numVars + 2) * (sys.numVars + 2)) a ⬝ᵥ flattenMat X = 0) ↔
    (∀ M ∈ sys.equations,
      evalQuadMatrix (matOfList sys.numVars sys.numVars M)
        (fun i j => X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0) ∧
    X ⟨sys.numVars, by omega⟩ ⟨sys.numVars, by omega⟩ = 0 ∧
    X ⟨sys.numVars + 1, by omega⟩ ⟨sys.numVars + 1, by omega⟩ = 0 ∧
    Xᵀ = X := by
  let n := sys.numVars
  let n' := n + 2
  have hsum_flat : ∀ (r : List F),
      vecOfList (n' * n') r ⬝ᵥ flattenMat X =
        ∑ i : Fin n', ∑ j : Fin n', r.getD (i.val * n' + j.val) 0 * X i j := by
    intro r
    rw [dotProduct]
    have hbij : ∑ k : Fin (n' * n'), vecOfList (n' * n') r k * flattenMat X k =
        ∑ p : Fin n' × Fin n',
          vecOfList (n' * n') r (finProdFinEquiv p) * flattenMat X (finProdFinEquiv p) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun k => by simp only [Equiv.apply_symm_apply])
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [vecOfList_apply, flattenMat, Equiv.symm_apply_apply, finProdFinEquiv_val]
  have hpad : ∀ M : List (List F),
      vecOfList (n' * n') (padQuadRow n M) ⬝ᵥ flattenMat X =
        evalQuadMatrix (matOfList n n M)
          (fun i j => X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
    intro M
    rw [hsum_flat]
    refine Eq.trans ?_ (evalQuadMatrix_eq (matOfList n n M) _).symm
    have hget : ∀ (i j : Fin n'),
        (padQuadRow n M).getD (i.val * n' + j.val) 0 =
          if i.val < n ∧ j.val < n then (M.getD i.val []).getD j.val 0 else 0 := fun i j => by
      have hsub := flatMap_getD_of_const_len (List.range n')
        (fun a => (List.range n').map fun b => if a < n ∧ b < n then (M.getD a []).getD b 0 else 0)
        (0 : F) n' (fun _ _ => by simp) (p := i.val) (q := j.val) (by simp) j.isLt
      change ((List.range n').flatMap _).getD (i.val * n' + j.val) 0 = _
      rw [hsub, List.getElem_range, getD_of_lt_b _ _ (by simp), List.getElem_map,
        List.getElem_range]
    simp_rw [hget]
    have h1 : ∀ i : Fin n',
        (∑ j : Fin n', (if i.val < n ∧ j.val < n then (M.getD i.val []).getD j.val 0 else 0) *
          X i j) =
        if i.val < n then
          ∑ j : Fin n, (M.getD i.val []).getD j.val 0 * X i ⟨j.val, by omega⟩
        else 0 := by
      intro i
      by_cases hi : i.val < n
      · simp only [hi, true_and, ↓reduceIte]
        have hstep : ∀ j : Fin n',
            (if j.val < n then (M.getD i.val []).getD j.val 0 else 0) * X i j =
              if j.val < n then (M.getD i.val []).getD j.val 0 *
                X i ⟨j.val, j.isLt⟩ else 0 := fun j => by split_ifs <;> simp
        simp_rw [hstep]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.1 hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, by simp [j.isLt], rfl⟩)
          (fun _ _ => rfl)
      · simp [hi]
    simp_rw [h1]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, by omega⟩, by simp [i.isLt], rfl⟩)
      (fun i _ => by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [matOfList_apply])
  have hsingle : ∀ (a b : Fin n'),
      vecOfList (n' * n')
        ((List.range (n' * n')).map fun idx => if idx == a.val * n' + b.val then (1 : F) else 0) ⬝ᵥ
        flattenMat X = X a b := by
    intro a b
    rw [hsum_flat]
    have hget : ∀ (i j : Fin n'),
        ((List.range (n' * n')).map fun idx =>
          if idx == a.val * n' + b.val then (1 : F) else 0).getD (i.val * n' + j.val) 0 =
        if i = a ∧ j = b then 1 else 0 := fun i j => by
      have hlt : i.val * n' + j.val < n' * n' := by
        rw [← finProdFinEquiv_val]; exact (finProdFinEquiv (i, j)).isLt
      rw [getD_of_lt_b _ _ (by simp only [List.length_map, List.length_range]; exact hlt),
        List.getElem_map, List.getElem_range]
      have hiff : (i.val * n' + j.val == a.val * n' + b.val) = true ↔ i = a ∧ j = b := by
        rw [beq_iff_eq, ← finProdFinEquiv_val, ← finProdFinEquiv_val, ← Fin.ext_iff,
          finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
      by_cases h : i = a ∧ j = b
      · rw [hiff.2 h]; simp [h]
      · have hf : (i.val * n' + j.val == a.val * n' + b.val) = false :=
          Bool.eq_false_iff.2 fun ht => h (hiff.1 ht)
        simp [hf, h]
    simp_rw [hget]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hsym_row : ∀ (a b : Fin n'),
      vecOfList (n' * n')
        ((List.range (n' * n')).map fun idx =>
          (if idx == a.val * n' + b.val then (1 : F) else 0) -
            (if idx == b.val * n' + a.val then (1 : F) else 0)) ⬝ᵥ
        flattenMat X = X a b - X b a := by
    intro a b
    have hvec : vecOfList (n' * n')
        ((List.range (n' * n')).map fun idx =>
          (if idx == a.val * n' + b.val then (1 : F) else 0) -
            (if idx == b.val * n' + a.val then (1 : F) else 0)) =
        vecOfList (n' * n')
          ((List.range (n' * n')).map fun idx =>
            if idx == a.val * n' + b.val then (1 : F) else 0) -
        vecOfList (n' * n')
          ((List.range (n' * n')).map fun idx =>
            if idx == b.val * n' + a.val then (1 : F) else 0) := by
      ext k
      simp only [vecOfList_apply, Pi.sub_apply]
      rw [getD_of_lt_b _ _ (by simp), getD_of_lt_b _ _ (by simp), getD_of_lt_b _ _ (by simp),
        List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_range]
    rw [hvec, sub_dotProduct, hsingle a b, hsingle b a]
  simp only [baseConstraintRows, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap, List.mem_range]
  constructor
  · intro hall
    refine ⟨fun M hM => ?_, ?_, ?_, ?_⟩
    · rw [← hpad M]
      exact hall _ (Or.inl (Or.inl ⟨M, hM, rfl⟩))
    · rw [← hsingle ⟨n, by omega⟩ ⟨n, by omega⟩]
      exact hall _ (Or.inl (Or.inr (Or.inl rfl)))
    · rw [← hsingle ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩]
      exact hall _ (Or.inl (Or.inr (Or.inr rfl)))
    · ext i j
      rw [Matrix.transpose_apply]
      have hsub := hall _ (Or.inr ⟨j.val, j.isLt, i.val, i.isLt, rfl⟩)
      rw [hsym_row j i] at hsub
      exact sub_eq_zero.1 hsub
  · rintro ⟨heqs, hd1, hd2, hsym⟩ a ha
    rcases ha with (⟨M, hM, rfl⟩ | (rfl | rfl)) | ⟨i, hi, j, hj, rfl⟩
    · rw [hpad M]; exact heqs M hM
    · rw [hsingle ⟨n, by omega⟩ ⟨n, by omega⟩]; exact hd1
    · rw [hsingle ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩]; exact hd2
    · rw [hsym_row ⟨i, hi⟩ ⟨j, hj⟩]
      have h := congrFun (congrFun hsym ⟨j, hj⟩) ⟨i, hi⟩
      rw [Matrix.transpose_apply] at h
      rw [h, sub_self]

/-! ### Well-formedness, completeness, soundness, and zero-last direction bound -/

private lemma balancedCodeMatrix_mulVecLin_injective (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (n' : ℕ) (hn' : 1 ≤ n') :
    let q := Fintype.card F
    let m := balancedDegParam q (18 * q) n'
    let Q := q ^ m
    Function.Injective (matOfList (Q * Q) n' (balancedCodeMatrix F (18 * q) n')).mulVecLin := by
  intro q m Q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨_, hRn_le, _, _, _, hCwt⟩ :=
    balancedCodeMatrix_spec F (R := 18 * q) (n := n') (by omega) hn'
  change 18 * q * n' ≤ Q at hRn_le
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hlb : (Q - (n' - 1)) * ((q - 1) * Q) ≤ q * hammingNorm (matOfList (Q * Q) n'
      (balancedCodeMatrix F (18 * q) n') *ᵥ x) := (hCwt x hx0).1
  have hzero : hammingNorm (matOfList (Q * Q) n' (balancedCodeMatrix F (18 * q) n') *ᵥ x) = 0 := by
    change hammingNorm ((matOfList (Q * Q) n' _).mulVecLin x) = 0
    rw [hx, hammingNorm_zero]
  rw [hzero, mul_zero] at hlb
  have hQ_gt : n' ≤ Q := le_trans (by nlinarith : n' ≤ 18 * q * n') hRn_le
  have hpos : 0 < (Q - (n' - 1)) * ((q - 1) * Q) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  omega

/-- Exact subspace characterization of `quadEqToBaseDistMDP F sys`. -/
private theorem quadEqToBaseDistMDP_subspace (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (sys : QuadEqSystem F) :
    let n := sys.numVars
    let n' := n + 2
    let q := Fintype.card F
    let m := balancedDegParam q (18 * q) n'
    let Q := q ^ m
    let N := Q * Q
    let C := matOfList N n' (balancedCodeMatrix F (18 * q) n')
    let lastOrig : Fin n' := ⟨n - 1, by omega⟩
    let g := quadEqToBaseDistMDP F sys
    (∃ hdim : g.mdp.dim = N * N + 1,
      g.mdp.IsWellFormed ∧
      g.threshold = ((q - 1) * (N / q)) ^ 2 + 1 ∧
      ∀ v : Fin (N * N + 1) → F,
        (v ∘ finCongr hdim ∈ g.mdp.toSubspace) ↔
          ∃ X : Matrix (Fin n') (Fin n') F,
            (∀ M ∈ sys.equations,
              evalQuadMatrix (matOfList n n M)
                (fun i j => X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0) ∧
            X ⟨n, by omega⟩ ⟨n, by omega⟩ = 0 ∧
            X ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ = 0 ∧
            Xᵀ = X ∧
            v = phiLin C lastOrig (flattenMat X)) := by
  let n := sys.numVars
  let n' := n + 2
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let m := balancedDegParam q (18 * q) n'
  let Q := q ^ m
  let N := Q * Q
  let Clist := balancedCodeMatrix F (18 * q) n'
  let C := matOfList N n' Clist
  let lastOrig : Fin n' := ⟨n - 1, by omega⟩
  obtain ⟨_, _, _, hClen, hCrows, _⟩ :=
    balancedCodeMatrix_spec F (R := 18 * q) (n := n') (by omega) (by omega)
  change Clist.length = N at hClen
  have hCinj : Function.Injective C.mulVecLin :=
    balancedCodeMatrix_mulVecLin_injective F n' (by omega)
  let rows := baseConstraintRows sys
  let B := nonzeroKernelBasisList F (n' * n') rows
  obtain ⟨hB_len, hB_li, hB_span⟩ := nonzeroKernelBasisList_spec F (n' * n') rows
  have hdim : (quadEqToBaseDistMDP F sys).mdp.dim = N * N + 1 := by
    change Clist.length * Clist.length + 1 = N * N + 1
    rw [hClen]
  have hthresh : (quadEqToBaseDistMDP F sys).threshold = ((q - 1) * (N / q)) ^ 2 + 1 := by
    change (q - 1) * (Clist.length / q) * ((q - 1) * (Clist.length / q)) + 1 =
      ((q - 1) * (N / q)) ^ 2 + 1
    rw [hClen, sq]
  have hbasis_eq : (quadEqToBaseDistMDP F sys).mdp.basis =
      B.map (mapKernelVec n' lastOrig.val Clist) := rfl
  have hvec_match : ∀ i : Fin (quadEqToBaseDistMDP F sys).mdp.basis.length,
      (quadEqToBaseDistMDP F sys).mdp.basisVec i ∘ (finCongr hdim).symm =
        phiLin C lastOrig (vecOfList (n' * n') (B[i.val]'(by simpa [hbasis_eq] using i.isLt))) := by
    intro i
    have hbi : (quadEqToBaseDistMDP F sys).mdp.basis[i.val] =
        mapKernelVec n' lastOrig.val Clist (B[i.val]'(by simpa [hbasis_eq] using i.isLt)) := by
      simp [hbasis_eq]
    have h1 : (quadEqToBaseDistMDP F sys).mdp.basisVec i ∘ (finCongr hdim).symm =
        vecOfList (N * N + 1) ((quadEqToBaseDistMDP F sys).mdp.basis[i.val]) := by
      ext k; rfl
    rw [h1, hbi]
    exact vecOfList_mapKernelVec hClen hCrows lastOrig _
  have hwf : (quadEqToBaseDistMDP F sys).mdp.IsWellFormed := by
    rw [MDPInstance.isWellFormed_iff]
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [hbasis_eq, List.mem_map] at hv
      obtain ⟨xList, _, rfl⟩ := hv
      rw [length_mapKernelVec, hClen, hdim]
    · have hinj_phi : Function.Injective (phiLin C lastOrig) := phiLin_injective hCinj lastOrig
      have hli_phi : LinearIndependent F
          (fun i : Fin B.length => phiLin C lastOrig (vecOfList (n' * n') B[i.val])) :=
        hB_li.map' (phiLin C lastOrig) (LinearMap.ker_eq_bot.2 hinj_phi)
      have heq_len : (quadEqToBaseDistMDP F sys).mdp.basis.length = B.length := by
        simp [hbasis_eq]
      have hcomp_li : LinearIndependent F
          (fun i : Fin (quadEqToBaseDistMDP F sys).mdp.basis.length =>
            (quadEqToBaseDistMDP F sys).mdp.basisVec i ∘ (finCongr hdim).symm) := by
        have hfn : (fun i : Fin (quadEqToBaseDistMDP F sys).mdp.basis.length =>
            (quadEqToBaseDistMDP F sys).mdp.basisVec i ∘ (finCongr hdim).symm) =
            (fun j : Fin B.length => phiLin C lastOrig (vecOfList (n' * n') B[j.val])) ∘
              finCongr heq_len := by
          ext i k
          exact congrFun (hvec_match i) k
        rw [hfn]
        exact hli_phi.comp (finCongr heq_len) (finCongr heq_len).injective
      have hinj_pre : Function.Injective (LinearMap.funLeft F F (finCongr hdim)) := fun f g h =>
        funext fun k => by have := congrFun h ((finCongr hdim).symm k); simpa using this
      have hmap := hcomp_li.map' (LinearMap.funLeft F F (finCongr hdim))
        (LinearMap.ker_eq_bot.2 hinj_pre)
      have hfn2 : (LinearMap.funLeft F F (finCongr hdim) ∘
          fun i : Fin (quadEqToBaseDistMDP F sys).mdp.basis.length =>
            (quadEqToBaseDistMDP F sys).mdp.basisVec i ∘ (finCongr hdim).symm) =
          (quadEqToBaseDistMDP F sys).mdp.basisVec := by
        ext i k; simp [LinearMap.funLeft_apply]
      rwa [hfn2] at hmap
  refine ⟨hdim, hwf, hthresh, fun v => ?_⟩
  have hsub_map : (quadEqToBaseDistMDP F sys).mdp.toSubspace.map
      (LinearMap.funLeft F F (finCongr hdim).symm) =
      (Submodule.span F (Set.range fun i : Fin B.length => vecOfList (n' * n') B[i.val])).map
        (phiLin C lastOrig) := by
    rw [MDPInstance.toSubspace_eq, LinearMap.map_span, LinearMap.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    have heq_len : (quadEqToBaseDistMDP F sys).mdp.basis.length = B.length := by simp [hbasis_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨finCongr heq_len i, (hvec_match i).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨(finCongr heq_len).symm j, ?_⟩
      exact hvec_match ((finCongr heq_len).symm j)
  have hmem_iff : v ∘ finCongr hdim ∈ (quadEqToBaseDistMDP F sys).mdp.toSubspace ↔
      v ∈ (quadEqToBaseDistMDP F sys).mdp.toSubspace.map
        (LinearMap.funLeft F F (finCongr hdim).symm) := by
    constructor
    · intro hv
      refine Submodule.mem_map.2 ⟨v ∘ finCongr hdim, hv, ?_⟩
      ext k; simp [LinearMap.funLeft_apply]
    · intro hv
      obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.1 hv
      have : v ∘ finCongr hdim = w := by
        ext k
        have := congrFun hweq (finCongr hdim k)
        simpa [LinearMap.funLeft_apply] using this.symm
      rwa [this]
  rw [hmem_iff, hsub_map, hB_span, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ∀ a ∈ rows, vecOfList (n' * n') a ⬝ᵥ flattenMat (unflattenMat n' x) = 0 := by
      rw [flatten_unflatten]; exact hx
    have h4 := (dotProduct_baseConstraintRows_iff sys (unflattenMat n' x)).1 hx'
    exact ⟨unflattenMat n' x, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, by rw [flatten_unflatten]⟩
  · rintro ⟨X, heqs, hd1, hd2, hsym, rfl⟩
    refine ⟨flattenMat X, ?_, rfl⟩
    exact (dotProduct_baseConstraintRows_iff sys X).2 ⟨heqs, hd1, hd2, hsym⟩

/-- Exact real-arithmetic gap inequality: with `R = 18 * q`, `Q = q ^ m`, `m ≥ 1`,
`18 * q * n' ≤ Q`, `n' ≥ 2`, `q ≥ 2`, `Q₀ = q ^ (m - 1)`, `u = (q - 1) * Q₀ * Q`,
`d = (Q - (n' - 1)) * ((q - 1) * Q₀)`, we have
`(1 + 2 / (3 * q + 1)) * (u ^ 2 + 1) < (1 + 1 / q) * d ^ 2`. -/
private lemma base_gap_ineq {q m n' : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hn' : 2 ≤ n')
    (hQ_ge : 18 * q * n' ≤ q ^ m) :
    let Q := q ^ m
    let Q₀ := q ^ (m - 1)
    let u := (q - 1) * Q₀ * Q
    let d := (Q - (n' - 1)) * ((q - 1) * Q₀)
    (1 + 2 / (3 * (q : ℝ) + 1)) * ((u : ℝ) ^ 2 + 1) <
      (1 + 1 / (q : ℝ)) * (d : ℝ) ^ 2 := by
  set Q := q ^ m
  set Q₀ := q ^ (m - 1)
  set u := (q - 1) * Q₀ * Q
  set d := (Q - (n' - 1)) * ((q - 1) * Q₀)
  have hQ_eq : Q = q * Q₀ := by
    change q ^ m = q * q ^ (m - 1)
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hQ0_ge : 36 ≤ Q₀ := by
    have : q * 36 ≤ q * Q₀ := by
      calc q * 36 = 18 * q * 2 := by ring
        _ ≤ 18 * q * n' := Nat.mul_le_mul_left _ hn'
        _ ≤ Q := hQ_ge
        _ = q * Q₀ := hQ_eq
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hQ_ge36 : 36 * q ≤ Q := by
    rw [hQ_eq, mul_comm 36 q]; exact Nat.mul_le_mul_left q hQ0_ge
  have hu_ge : 36 * 36 * q ≤ u := by
    have hq1 : 1 ≤ q - 1 := by omega
    calc 36 * 36 * q = 1 * 36 * (36 * q) := by ring
      _ ≤ (q - 1) * Q₀ * Q :=
          Nat.mul_le_mul (Nat.mul_le_mul hq1 hQ0_ge) hQ_ge36
  have h18 : (18 * q - 1) * u ≤ 18 * q * d := by
    have hsub : (18 * q - 1) * Q ≤ 18 * q * (Q - (n' - 1)) := by
      have h1 : 18 * q * (n' - 1) ≤ Q := by
        calc 18 * q * (n' - 1) ≤ 18 * q * n' := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ ≤ Q := hQ_ge
      have hle : n' - 1 ≤ Q :=
        le_trans (le_trans (Nat.sub_le n' 1) (by nlinarith : n' ≤ 18 * q * n')) hQ_ge
      zify [hle, show 1 ≤ 18 * q by omega] at h1 ⊢
      nlinarith
    calc (18 * q - 1) * u = ((18 * q - 1) * Q) * ((q - 1) * Q₀) := by dsimp only [u]; ring
      _ ≤ (18 * q * (Q - (n' - 1))) * ((q - 1) * Q₀) := Nat.mul_le_mul_right _ hsub
      _ = 18 * q * d := by dsimp only [d]; ring
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have huR : (1296 : ℝ) * (q : ℝ) ≤ (u : ℝ) := by
    have : (36 * 36 * q : ℕ) ≤ u := hu_ge
    exact_mod_cast this
  have h18R : (18 * (q : ℝ) - 1) * (u : ℝ) ≤ 18 * (q : ℝ) * (d : ℝ) := by
    have h1 : (((18 * q - 1) * u : ℕ) : ℝ) ≤ ((18 * q * d : ℕ) : ℝ) := by exact_mod_cast h18
    rw [Nat.cast_mul (18 * q - 1) u, Nat.cast_sub (by omega : 1 ≤ 18 * q),
      Nat.cast_mul 18 q, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_mul (18 * q) d, Nat.cast_mul 18 q, Nat.cast_ofNat] at h1
    exact h1
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hden : (0 : ℝ) < 3 * (q : ℝ) + 1 := by linarith
  have h18pos : (0 : ℝ) < 18 * (q : ℝ) := by linarith
  have hd_ge : (1 - 1 / (18 * (q : ℝ))) * (u : ℝ) ≤ (d : ℝ) := by
    have hmul : 18 * (q : ℝ) * ((1 - 1 / (18 * (q : ℝ))) * (u : ℝ)) =
        (18 * (q : ℝ) - 1) * (u : ℝ) := by field_simp
    nlinarith
  have hd_sq : (1 - 1 / (9 * (q : ℝ))) * (u : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (1 - 1 / (18 * (q : ℝ))) * (u : ℝ) := by
      have : 1 / (18 * (q : ℝ)) ≤ 1 := by rw [div_le_one h18pos]; linarith
      nlinarith
    have hsq1 : ((1 - 1 / (18 * (q : ℝ))) * (u : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    have hsq2 : (1 - 1 / (9 * (q : ℝ))) * (u : ℝ) ^ 2 ≤
        ((1 - 1 / (18 * (q : ℝ))) * (u : ℝ)) ^ 2 := by
      have hid : ((1 - 1 / (18 * (q : ℝ))) * (u : ℝ)) ^ 2 -
          (1 - 1 / (9 * (q : ℝ))) * (u : ℝ) ^ 2 =
          ((u : ℝ) / (18 * (q : ℝ))) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg ((u : ℝ) / (18 * (q : ℝ)))]
    linarith
  -- Multiply both sides by `9 * q ^ 2 * (3 * q + 1) > 0` to clear all denominators
  have hmult : (0 : ℝ) < 9 * (q : ℝ) ^ 2 * (3 * (q : ℝ) + 1) := by positivity
  have hlhs : 9 * (q : ℝ) ^ 2 * (3 * (q : ℝ) + 1) *
      ((1 + 2 / (3 * (q : ℝ) + 1)) * ((u : ℝ) ^ 2 + 1)) =
      9 * (q : ℝ) ^ 2 * (3 * (q : ℝ) + 3) * ((u : ℝ) ^ 2 + 1) := by
    field_simp
    ring
  have hrhs : 9 * (q : ℝ) ^ 2 * (3 * (q : ℝ) + 1) *
      ((1 + 1 / (q : ℝ)) * ((1 - 1 / (9 * (q : ℝ))) * (u : ℝ) ^ 2)) =
      ((q : ℝ) + 1) * (9 * (q : ℝ) - 1) * (3 * (q : ℝ) + 1) * (u : ℝ) ^ 2 := by
    field_simp
  have hdiff : ((q : ℝ) + 1) * (9 * (q : ℝ) - 1) * (3 * (q : ℝ) + 1) * (u : ℝ) ^ 2 -
      9 * (q : ℝ) ^ 2 * (3 * (q : ℝ) + 3) * ((u : ℝ) ^ 2 + 1) =
      (6 * (q : ℝ) ^ 2 + 5 * (q : ℝ) - 1) * (u : ℝ) ^ 2 -
        27 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) := by ring
  have hpos_diff : 0 < (6 * (q : ℝ) ^ 2 + 5 * (q : ℝ) - 1) * (u : ℝ) ^ 2 -
      27 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) := by
    have hu_sq : (q : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by nlinarith
    have hu_sq2 : (100 : ℝ) * (q : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hstep1 : 9 * (q : ℝ) ^ 2 * (3 * (q : ℝ) + 1) *
      ((1 + 2 / (3 * (q : ℝ) + 1)) * ((u : ℝ) ^ 2 + 1)) <
      9 * (q : ℝ) ^ 2 * (3 * (q : ℝ) + 1) *
        ((1 + 1 / (q : ℝ)) * ((1 - 1 / (9 * (q : ℝ))) * (u : ℝ) ^ 2)) := by
    rw [hlhs, hrhs]; linarith
  have hstep2 : (1 + 2 / (3 * (q : ℝ) + 1)) * ((u : ℝ) ^ 2 + 1) <
      (1 + 1 / (q : ℝ)) * ((1 - 1 / (9 * (q : ℝ))) * (u : ℝ) ^ 2) :=
    lt_of_mul_lt_mul_left hstep1 hmult.le
  have h1q_pos : (0 : ℝ) < 1 + 1 / (q : ℝ) := by positivity
  nlinarith

/-- The dummy rank-2 symmetric matrix `e_n e_{n+1}ᵀ + e_{n+1} e_nᵀ` lies in the kernel of
`baseConstraintRows sys`, is nonzero, and has `(lastOrig, lastOrig)` entry `0`. -/
private def dummyMatrix (F : Type*) [Zero F] [One F] (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) F :=
  fun i j => if (i.val = n ∧ j.val = n + 1) ∨ (i.val = n + 1 ∧ j.val = n) then 1 else 0

private lemma dummyMatrix_spec (F : Type) [Field F] (sys : QuadEqSystem F) :
    let n := sys.numVars
    let E := dummyMatrix F n
    E ≠ 0 ∧
    (∀ M ∈ sys.equations,
      evalQuadMatrix (matOfList n n M)
        (fun i j => E ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0) ∧
    E ⟨n, by omega⟩ ⟨n, by omega⟩ = 0 ∧
    E ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ = 0 ∧
    Eᵀ = E ∧
    (0 < n → E ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0) := by
  let n := sys.numVars
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun (congrFun h0 ⟨n, by omega⟩) ⟨n + 1, by omega⟩
    simp [dummyMatrix, n] at this
  · intro M _
    refine (evalQuadMatrix_eq _ _).trans ?_
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    have hE0 : dummyMatrix F n ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
      simp only [dummyMatrix]
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    rw [hE0, mul_zero]
  · simp [dummyMatrix]
  · simp [dummyMatrix]
  · ext i j
    simp only [Matrix.transpose_apply, dummyMatrix]
    congr 1
    exact propext ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
  · intro hn
    simp only [dummyMatrix]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- The ambient dimension of `quadEqToBaseDistMDP F sys` is always at least `2`. -/
theorem quadEqToBaseDistMDP_dim_ge (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (sys : QuadEqSystem F) :
    2 ≤ (quadEqToBaseDistMDP F sys).mdp.dim := by
  obtain ⟨hdim, _, _, _⟩ := quadEqToBaseDistMDP_subspace F sys
  rw [hdim]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hQ : 1 ≤ (Fintype.card F) ^ (balancedDegParam (Fintype.card F)
      (18 * Fintype.card F) (sys.numVars + 2)) :=
    Nat.one_le_pow _ _ (by omega)
  have hN : 1 ≤ (Fintype.card F ^ balancedDegParam (Fintype.card F)
      (18 * Fintype.card F) (sys.numVars + 2)) *
      (Fintype.card F ^ balancedDegParam (Fintype.card F)
      (18 * Fintype.card F) (sys.numVars + 2)) := Nat.mul_pos hQ hQ
  have hNN : 1 ≤ _ := Nat.mul_pos hN hN
  omega

private abbrev baseCodeQ (F : Type) [Fintype F] (n : ℕ) : ℕ :=
  (Fintype.card F) ^ balancedDegParam (Fintype.card F) (18 * Fintype.card F) (n + 2)

private abbrev baseCodeN (F : Type) [Fintype F] (n : ℕ) : ℕ :=
  baseCodeQ F n * baseCodeQ F n

private noncomputable abbrev baseCodeMat (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) : Matrix (Fin (baseCodeN F n)) (Fin (n + 2)) F :=
  matOfList (baseCodeN F n) (n + 2) (balancedCodeMatrix F (18 * Fintype.card F) (n + 2))

/-- `quadEqToBaseDistMDP F sys` is unconditionally well-formed and nontrivial for every input
system `sys`. -/
theorem quadEqToBaseDistMDP_nontrivial (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (sys : QuadEqSystem F) :
    (quadEqToBaseDistMDP F sys).mdp.IsNontrivial := by
  let n := sys.numVars
  let n' := n + 2
  let N := baseCodeN F n
  let C := baseCodeMat F n
  let lastOrig : Fin n' := ⟨n - 1, by omega⟩
  obtain ⟨hdim, hwf, _, hsub⟩ := quadEqToBaseDistMDP_subspace F sys
  have hCinj : Function.Injective C.mulVecLin :=
    balancedCodeMatrix_mulVecLin_injective F n' (by omega)
  obtain ⟨hEne, hEeqs, hEd1, hEd2, hEsym, _⟩ := dummyMatrix_spec F sys
  rw [MDPInstance.isNontrivial_iff]
  refine ⟨hwf, (Submodule.ne_bot_iff _).2 ?_⟩
  let v : Fin (N * N + 1) → F := phiLin C lastOrig (flattenMat (dummyMatrix F n))
  refine ⟨v ∘ finCongr hdim, (hsub v).2 ⟨dummyMatrix F n, hEeqs, hEd1, hEd2, hEsym, rfl⟩, ?_⟩
  intro h0
  have hv0 : v = 0 := by
    ext k
    have := congrFun h0 ((finCongr hdim).symm k)
    simpa using this
  have hfl0 : flattenMat (dummyMatrix F n) = 0 := by
    apply phiLin_injective hCinj lastOrig
    rw [map_zero]
    exact hv0
  apply hEne
  rw [← unflatten_flatten (dummyMatrix F n), hfl0]
  rfl

private lemma hammingNorm_comp_finCongr {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ}
    (h : m = n) (v : Fin n → F) :
    hammingNorm (v ∘ finCongr h) = hammingNorm v := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i _ => finCongr h i)
    (fun i hi => by rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩)
    (fun _ _ _ _ heq => (finCongr h).injective heq)
    (fun j hj => ⟨(finCongr h).symm j, by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj.2,
      Equiv.apply_symm_apply _ _⟩)

/-- **Completeness of `quadEqToBaseDistMDP` (`main.tex:351, 461-462`)**: YES instances of
`DistHomQuadEqPromise F` map to YES instances of `DistGapMDP F (baseGapFactor F)`. -/
theorem quadEqToBaseDistMDP_yes (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Set.MapsTo (quadEqToBaseDistMDP F) (DistHomQuadEqPromise F).yes
      (DistGapMDP F (baseGapFactor F) (one_lt_baseGapFactor F).le).yes := by
  intro sys hsys
  rw [mem_distHomQuadEqPromise_yes] at hsys
  obtain ⟨hn_pos, x, _, _, hx_last, hsat⟩ := hsys
  rw [QuadEqSystem.satisfiedBy_iff] at hsat
  obtain ⟨hdim, _, hthresh, hsub⟩ := quadEqToBaseDistMDP_subspace F sys
  let n := sys.numVars
  let n' := n + 2
  let q := Fintype.card F
  let Q := baseCodeQ F n
  let N := baseCodeN F n
  let C := baseCodeMat F n
  let lastOrig : Fin n' := ⟨n - 1, by omega⟩
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let m := balancedDegParam q (18 * q) n'
  obtain ⟨hm1, _, _, _, _, hCwt⟩ :=
    balancedCodeMatrix_spec F (R := 18 * q) (n := n') (by omega) (by omega)
  let x' : Fin n' → F := fun i => if h : i.val < n then x ⟨i.val, h⟩ else 0
  have hx'_ne : x' ≠ 0 := by
    intro h0
    have := congrFun h0 lastOrig
    have hlt : n - 1 < n := by omega
    simp only [x', lastOrig, hlt, ↓reduceDIte, Pi.zero_apply] at this
    rw [hx_last] at this
    exact one_ne_zero this
  let X : Matrix (Fin n') (Fin n') F := Matrix.vecMulVec x' x'
  have hXeqs : ∀ M ∈ sys.equations,
      evalQuadMatrix (matOfList n n M)
        (fun i j => X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
    intro M hM
    have hsubX : (fun i j : Fin n => X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
        Matrix.vecMulVec x x := by
      ext i j
      simp [X, x', i.isLt, j.isLt, Matrix.vecMulVec_apply]
    rw [hsubX]
    exact hsat M hM
  have hXd1 : X ⟨n, by omega⟩ ⟨n, by omega⟩ = 0 := by simp [X, x', Matrix.vecMulVec_apply]
  have hXd2 : X ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ = 0 := by
    simp [X, x', Matrix.vecMulVec_apply]
  have hXsym : Xᵀ = X := by
    ext i j
    simp [X, Matrix.vecMulVec_apply, mul_comm]
  let v : Fin (N * N + 1) → F := phiLin C lastOrig (flattenMat X)
  have hv_mem : v ∘ finCongr hdim ∈ (quadEqToBaseDistMDP F sys).mdp.toSubspace :=
    (hsub v).2 ⟨X, hXeqs, hXd1, hXd2, hXsym, rfl⟩
  have hpos_dim : 0 < (quadEqToBaseDistMDP F sys).mdp.dim := by
    have := quadEqToBaseDistMDP_dim_ge F sys; omega
  have hv_last : (v ∘ finCongr hdim)
      ⟨(quadEqToBaseDistMDP F sys).mdp.dim - 1, Nat.sub_lt hpos_dim Nat.one_pos⟩ = 1 := by
    have hidx : finCongr hdim
        ⟨(quadEqToBaseDistMDP F sys).mdp.dim - 1, Nat.sub_lt hpos_dim Nat.one_pos⟩ =
        ⟨N * N, Nat.lt_succ_self (N * N)⟩ := by
      ext; simp only [hdim, Nat.add_sub_cancel]; rfl
    rw [Function.comp_apply, hidx]
    change phiLin C lastOrig (flattenMat X) ⟨N * N, Nat.lt_succ_self (N * N)⟩ = 1
    rw [phiLin_last, unflatten_flatten]
    have hlt : n - 1 < n := by omega
    simp only [X, x', lastOrig, hlt, ↓reduceDIte, Matrix.vecMulVec_apply]
    change x ⟨sys.numVars - 1, _⟩ * x ⟨sys.numVars - 1, _⟩ = 1
    rw [hx_last, one_mul]
  have hv_ne : v ∘ finCongr hdim ≠ 0 := fun h0 =>
    one_ne_zero (by rw [← hv_last, h0]; rfl)
  -- Weight upper bound: `hammingNorm (v ∘ finCongr hdim) ≤ u ^ 2 + 1`
  have hQ_eq : Q = q * q ^ (m - 1) := by
    change q ^ m = q * q ^ (m - 1)
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  have hN_div : N / q = q ^ (m - 1) * Q := by
    have hN_eq : N = q * (q ^ (m - 1) * Q) := by
      change Q * Q = q * (q ^ (m - 1) * Q)
      nth_rw 1 [hQ_eq]
      ring
    rw [hN_eq, Nat.mul_div_cancel_left _ (by omega)]
  have hCx_le : hammingNorm (C *ᵥ x') ≤ (q - 1) * (N / q) := by
    have hub := (hCwt x' hx'_ne).2
    have hmul_eq : Q * ((q - 1) * Q) = q * ((q - 1) * (N / q)) := by
      rw [hN_div]
      nth_rw 1 [hQ_eq]
      ring
    rw [hmul_eq] at hub
    exact Nat.le_of_mul_le_mul_left hub (by omega)
  have hmat_prod : C * X * Cᵀ = Matrix.vecMulVec (C *ᵥ x') (C *ᵥ x') := by
    rw [show X = Matrix.vecMulVec x' x' from rfl, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    ext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rfl
  have hnorm_v : hammingNorm (v ∘ finCongr hdim) ≤ (quadEqToBaseDistMDP F sys).threshold := by
    rw [hammingNorm_comp_finCongr hdim v, show v = phiLin C lastOrig (flattenMat X) from rfl,
      hammingNorm_phiLin_eq, unflatten_flatten, hmat_prod, matrixHammingWeight_vecMulVec, hthresh,
      sq]
    have h1 : hammingNorm (C *ᵥ x') * hammingNorm (C *ᵥ x') ≤
        ((q - 1) * (N / q)) * ((q - 1) * (N / q)) := Nat.mul_le_mul hCx_le hCx_le
    have h2 : (if X lastOrig lastOrig ≠ 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    change hammingNorm (C *ᵥ x') * hammingNorm (C *ᵥ x') +
        (if X lastOrig lastOrig ≠ 0 then 1 else 0) ≤
      ((q - 1) * (N / q)) * ((q - 1) * (N / q)) + 1
    omega
  rw [distGapMDP_eq, mem_distGapMDPWithFactor_yes]
  exact ⟨quadEqToBaseDistMDP_nontrivial F sys, hpos_dim, v ∘ finCongr hdim, hv_mem, hv_ne,
    hnorm_v, hv_last⟩

/-- Rank-2 weight lower bound shared by both the soundness analysis (`quadEqToBaseDistMDP_no`) and
the zero-last-coordinate direction subspace bound (`quadEqToBaseDistMDP_zero_last_spec`). -/
private lemma weight_gt_baseGap_of_rank_ge_two (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (sys : QuadEqSystem F)
    (X : Matrix (Fin (sys.numVars + 2)) (Fin (sys.numVars + 2)) F)
    (hrk : 2 ≤ X.rank) :
    baseGapFactor F * ((quadEqToBaseDistMDP F sys).threshold : ℝ) <
      (hammingNorm (phiLin (baseCodeMat F sys.numVars)
        ⟨sys.numVars - 1, by omega⟩ (flattenMat X)) : ℝ) := by
  let n := sys.numVars
  let n' := n + 2
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let m := balancedDegParam q (18 * q) n'
  let Q := q ^ m
  let Q₀ := q ^ (m - 1)
  let N := Q * Q
  let C := matOfList N n' (balancedCodeMatrix F (18 * q) n')
  let lastOrig : Fin n' := ⟨n - 1, by omega⟩
  obtain ⟨_, _, hthresh, _⟩ := quadEqToBaseDistMDP_subspace F sys
  obtain ⟨hm1, hRn_le, _, _, _, hCwt⟩ :=
    balancedCodeMatrix_spec F (R := 18 * q) (n := n') (by omega) (by omega)
  have hQ_eq : Q = q * Q₀ := by
    change q ^ m = q * q ^ (m - 1)
    rw [← pow_succ', Nat.sub_add_cancel hm1]
  have hN_div : N / q = Q₀ * Q := by
    have hN_eq : N = q * (Q₀ * Q) := by
      change Q * Q = q * (Q₀ * Q)
      nth_rw 1 [hQ_eq]
      ring
    rw [hN_eq, Nat.mul_div_cancel_left _ (by omega)]
  set d := (Q - (n' - 1)) * ((q - 1) * Q₀)
  have hd_bound : ∀ u ∈ LinearMap.range C.mulVecLin, u ≠ 0 → d ≤ hammingNorm u := by
    rintro _ ⟨x, rfl⟩ hx0
    have hx : x ≠ 0 := fun h => hx0 (by simp [h])
    have hlb := (hCwt x hx).1
    have hmul_eq : (Q - (n' - 1)) * ((q - 1) * Q) = q * d := by
      dsimp only [d]
      nth_rw 2 [hQ_eq]
      ring
    rw [hmul_eq] at hlb
    exact Nat.le_of_mul_le_mul_left hlb (by omega)
  have hCinj : Function.Injective C.mulVecLin :=
    balancedCodeMatrix_mulVecLin_injective F n' (by omega)
  have hrk' : 2 ≤ (C * X * Cᵀ).rank := by
    rwa [rank_mul_mul_transpose_eq hCinj X]
  have hwt_mat := matrixHammingWeight_ge_of_rank_ge_two_of_bound hd_bound
    (mul_mul_transpose_mem_matrixTensorCode C X) hrk'
  have hnorm_ge : (matrixHammingWeight (C * X * Cᵀ) : ℝ) ≤
      (hammingNorm (phiLin C lastOrig (flattenMat X)) : ℝ) := by
    rw [hammingNorm_phiLin_eq, unflatten_flatten]
    exact_mod_cast Nat.le_add_right _ _
  have hgap := base_gap_ineq (q := q) (m := m) (n' := n') hq2 hm1 (by omega) hRn_le
  dsimp only at hgap
  have hth_eq : ((quadEqToBaseDistMDP F sys).threshold : ℝ) =
      (((q - 1) * Q₀ * Q : ℕ) : ℝ) ^ 2 + 1 := by
    rw [hthresh, hN_div]
    have hmul : (q - 1) * (Q₀ * Q) = (q - 1) * Q₀ * Q := by ring
    rw [hmul]
    push_cast
    rfl
  rw [hth_eq]
  change (1 + 2 / (3 * (q : ℝ) + 1)) * ((((q - 1) * Q₀ * Q : ℕ) : ℝ) ^ 2 + 1) < _
  linarith

/-- **Soundness of `quadEqToBaseDistMDP` (`main.tex:353-363, 464-468`)**: NO instances of
`DistHomQuadEqPromise F` map to NO instances of `DistGapMDP F (baseGapFactor F)`. -/
theorem quadEqToBaseDistMDP_no (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Set.MapsTo (quadEqToBaseDistMDP F) (DistHomQuadEqPromise F).no
      (DistGapMDP F (baseGapFactor F) (one_lt_baseGapFactor F).le).no := by
  intro sys hsys
  rw [mem_distHomQuadEqPromise_no] at hsys
  obtain ⟨hn_pos, hnosol⟩ := hsys
  set n := sys.numVars
  set n' := n + 2
  set q := Fintype.card F
  set m := balancedDegParam q (18 * q) n'
  set Q := q ^ m
  set N := Q * Q
  set C := matOfList N n' (balancedCodeMatrix F (18 * q) n')
  set lastOrig : Fin n' := ⟨n - 1, by omega⟩
  obtain ⟨hdim, _, _, hsub⟩ := quadEqToBaseDistMDP_subspace F sys
  have hpos_dim : 0 < (quadEqToBaseDistMDP F sys).mdp.dim := by
    have := quadEqToBaseDistMDP_dim_ge F sys; omega
  rw [distGapMDP_eq, mem_distGapMDPWithFactor_no]
  refine ⟨quadEqToBaseDistMDP_nontrivial F sys, hpos_dim, fun w hw hw0 => ?_⟩
  let v : Fin (N * N + 1) → F := w ∘ (finCongr hdim).symm
  have hvw : v ∘ finCongr hdim = w := by ext k; simp [v]
  obtain ⟨X, hXeqs, hXd1, hXd2, hXsym, hv_eq⟩ := (hsub v).1 (hvw.symm ▸ hw)
  have hXne : X ≠ 0 := by
    intro hX0
    apply hw0
    rw [← hvw, hv_eq, hX0]
    ext k
    change phiLin C lastOrig (flattenMat (0 : Matrix (Fin n') (Fin n') F)) (finCongr hdim k) = 0
    have hfl0 : flattenMat (0 : Matrix (Fin n') (Fin n') F) = 0 := rfl
    rw [hfl0, map_zero, Pi.zero_apply]
  have hrk_pos : 1 ≤ X.rank := by
    by_contra h0
    have hrk0 : X.rank = 0 := by omega
    have hbot : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hrk0
    apply hXne
    ext i j
    have hcol : X.col j ∈ LinearMap.range X.mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      ext r
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
    rw [hbot, Submodule.mem_bot] at hcol
    exact congrFun hcol i
  have hrk2 : 2 ≤ X.rank := by
    by_contra hlt2
    have hrk1 : X.rank = 1 := by omega
    obtain ⟨α, u, hα0, hu0, rfl⟩ := symmetric_rank_one_eq_smul_vecMulVec hXsym hrk1
    have hun : u ⟨n, by omega⟩ = 0 := by
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hXd1
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 hXd1).resolve_left hα0)
    have hun1 : u ⟨n + 1, by omega⟩ = 0 := by
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hXd2
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 hXd2).resolve_left hα0)
    let x : Fin n → F := fun i => u ⟨i.val, by omega⟩
    have hx0 : x ≠ 0 := by
      intro h0
      apply hu0
      ext i
      by_cases hi : i.val < n
      · exact congrFun h0 ⟨i.val, hi⟩
      · have : i.val = n ∨ i.val = n + 1 := by omega
        rcases this with h | h
        · convert hun using 1; exact congrArg u (Fin.ext h)
        · convert hun1 using 1; exact congrArg u (Fin.ext h)
    refine hnosol x hx0 ?_
    rw [QuadEqSystem.satisfiedBy_iff]
    intro M hM
    have hEq := hXeqs M hM
    have hfact : evalQuadMatrix (matOfList n n M)
        (fun i j => (α • Matrix.vecMulVec u u) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
        α * evalQuadMatrix (matOfList n n M) (Matrix.vecMulVec x x) :=
      evalQuadMatrix_smul (matOfList n n M) (Matrix.vecMulVec x x) α
    rw [hfact] at hEq
    exact (mul_eq_zero.1 hEq).resolve_left hα0
  have hnorm_eq : hammingNorm w = hammingNorm v := by
    rw [← hvw]
    exact hammingNorm_comp_finCongr hdim v
  rw [hnorm_eq, hv_eq]
  exact weight_gt_baseGap_of_rank_ge_two F sys X hrk2

/-- **Direction-subspace specification for Remark 14 (`GapRNC`)**: whenever `sys` has
`0 < sys.numVars` and every nonzero solution `x` to `sys` satisfies `x_{n - 1} ≠ 0` (which holds
unconditionally for `circuitToQuadEq F c`), the zero-last-coordinate slice
`W = {w ∈ V | w_last = 0}` of `quadEqToBaseDistMDP F sys` is nontrivial and every nonzero `w ∈ W`
has Hamming weight strictly greater than `baseGapFactor F * threshold` (hence strictly greater
than `threshold`). -/
theorem quadEqToBaseDistMDP_zero_last_spec (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {sys : QuadEqSystem F} (hn_pos : 0 < sys.numVars)
    (hlast_nz : ∀ x : Fin sys.numVars → F, x ≠ 0 → sys.SatisfiedBy x →
      x ⟨sys.numVars - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ ≠ 0) :
    let g := quadEqToBaseDistMDP F sys
    let hpos : 0 < g.mdp.dim :=
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (quadEqToBaseDistMDP_dim_ge F sys)
    let last : Fin g.mdp.dim := ⟨g.mdp.dim - 1, Nat.sub_lt hpos Nat.one_pos⟩
    (∃ w ∈ g.mdp.toSubspace, w ≠ 0 ∧ w last = 0) ∧
    (∀ w ∈ g.mdp.toSubspace, w ≠ 0 → w last = 0 →
      baseGapFactor F * (g.threshold : ℝ) < (hammingNorm w : ℝ)) := by
  let n := sys.numVars
  let n' := n + 2
  let N := baseCodeN F n
  let C := baseCodeMat F n
  let lastOrig : Fin n' := ⟨n - 1, by omega⟩
  obtain ⟨hdim, _, _, hsub⟩ := quadEqToBaseDistMDP_subspace F sys
  have hCinj : Function.Injective C.mulVecLin :=
    balancedCodeMatrix_mulVecLin_injective F n' (by omega)
  have hpos : 0 < (quadEqToBaseDistMDP F sys).mdp.dim := by
    have := quadEqToBaseDistMDP_dim_ge F sys; omega
  have hlast_idx : finCongr hdim
      ⟨(quadEqToBaseDistMDP F sys).mdp.dim - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
      ⟨N * N, Nat.lt_succ_self (N * N)⟩ := by
    ext
    simp only [hdim, Nat.add_sub_cancel]
    rfl
  constructor
  · obtain ⟨hEne, hEeqs, hEd1, hEd2, hEsym, hElast⟩ := dummyMatrix_spec F sys
    let v : Fin (N * N + 1) → F := phiLin C lastOrig (flattenMat (dummyMatrix F n))
    refine ⟨v ∘ finCongr hdim, (hsub v).2 ⟨dummyMatrix F n, hEeqs, hEd1, hEd2, hEsym, rfl⟩,
      ?_, ?_⟩
    · intro h0
      have hv0 : v = 0 := by
        ext k
        have := congrFun h0 ((finCongr hdim).symm k)
        simpa using this
      have hfl0 : flattenMat (dummyMatrix F n) = 0 := by
        apply phiLin_injective hCinj lastOrig
        rw [map_zero]; exact hv0
      apply hEne
      rw [← unflatten_flatten (dummyMatrix F n), hfl0]; rfl
    · rw [Function.comp_apply, hlast_idx]
      change phiLin C lastOrig (flattenMat (dummyMatrix F n)) ⟨N * N, Nat.lt_succ_self (N * N)⟩ = 0
      rw [phiLin_last, unflatten_flatten]
      exact hElast hn_pos
  · intro w hw hw0 hwlast
    let v : Fin (N * N + 1) → F := w ∘ (finCongr hdim).symm
    have hvw : v ∘ finCongr hdim = w := by ext k; simp [v]
    obtain ⟨X, hXeqs, hXd1, hXd2, hXsym, hv_eq⟩ := (hsub v).1 (hvw.symm ▸ hw)
    have hXlast : X lastOrig lastOrig = 0 := by
      have h1 : v ⟨N * N, Nat.lt_succ_self (N * N)⟩ = 0 := by
        rw [← hlast_idx]
        simpa [v] using hwlast
      rw [hv_eq, phiLin_last, unflatten_flatten] at h1
      exact h1
    have hXne : X ≠ 0 := by
      intro hX0
      apply hw0
      rw [← hvw, hv_eq, hX0]
      ext k
      have hfl0 : flattenMat (0 : Matrix (Fin n') (Fin n') F) = 0 := rfl
      change phiLin C lastOrig (flattenMat 0) (finCongr hdim k) = 0
      rw [hfl0, map_zero, Pi.zero_apply]
    have hrk_pos : 1 ≤ X.rank := by
      by_contra h0
      have hrk0 : X.rank = 0 := by omega
      have hbot : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hrk0
      apply hXne
      ext i j
      have hcol : X.col j ∈ LinearMap.range X.mulVecLin := by
        refine ⟨Pi.single j 1, ?_⟩
        ext r
        simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
      rw [hbot, Submodule.mem_bot] at hcol
      exact congrFun hcol i
    have hrk2 : 2 ≤ X.rank := by
      by_contra hlt2
      have hrk1 : X.rank = 1 := by omega
      obtain ⟨α, u, hα0, hu0, rfl⟩ := symmetric_rank_one_eq_smul_vecMulVec hXsym hrk1
      have hun : u ⟨n, by omega⟩ = 0 := by
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hXd1
        exact mul_self_eq_zero.1 ((mul_eq_zero.1 hXd1).resolve_left hα0)
      have hun1 : u ⟨n + 1, by omega⟩ = 0 := by
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hXd2
        exact mul_self_eq_zero.1 ((mul_eq_zero.1 hXd2).resolve_left hα0)
      let x : Fin n → F := fun i => u ⟨i.val, by omega⟩
      have hx0 : x ≠ 0 := by
        intro h0
        apply hu0
        ext i
        by_cases hi : i.val < n
        · exact congrFun h0 ⟨i.val, hi⟩
        · have : i.val = n ∨ i.val = n + 1 := by omega
          rcases this with h | h
          · convert hun using 1; exact congrArg u (Fin.ext h)
          · convert hun1 using 1; exact congrArg u (Fin.ext h)
      have hxsat : sys.SatisfiedBy x := by
        rw [QuadEqSystem.satisfiedBy_iff]
        intro M hM
        have hEq := hXeqs M hM
        have hfact : evalQuadMatrix (matOfList n n M)
            (fun i j => (α • Matrix.vecMulVec u u) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
            α * evalQuadMatrix (matOfList n n M) (Matrix.vecMulVec x x) :=
          evalQuadMatrix_smul (matOfList n n M) (Matrix.vecMulVec x x) α
        rw [hfact] at hEq
        exact (mul_eq_zero.1 hEq).resolve_left hα0
      have hxlast_ne := hlast_nz x hx0 hxsat
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hXlast
      have hu_last0 : u lastOrig = 0 :=
        mul_self_eq_zero.1 ((mul_eq_zero.1 hXlast).resolve_left hα0)
      exact hxlast_ne hu_last0
    have hnorm_eq : hammingNorm w = hammingNorm v := by
      rw [← hvw]
      exact hammingNorm_comp_finCongr hdim v
    rw [hnorm_eq, hv_eq]
    exact weight_gt_baseGap_of_rank_ge_two F sys X hrk2

end Papers.arxiv_2503_11131
