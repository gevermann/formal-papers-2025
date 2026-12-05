module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Negar Neda, Austin Ebel,
   Nandan Kumar Jha, Brandon Reagen, "Network and Compiler Optimizations for Efficient Linear
   Algebra Kernels in Private Transformer Inference", arXiv:2512.11135,
   https://arxiv.org/abs/2512.11135. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2512_11135.CKKS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row-Based and Packed-Row CKKS Matrix-Vector Products

Formalizes Section 3.1 (`main.tex:284-289, 313-321`, Figure 1 middle) of Garimella, Neda, Ebel,
Jha, and Reagen, *Network and Compiler Optimizations for Efficient Linear Algebra Kernels in
Private Transformer Inference* (`arXiv:2512.11135`):

- **Rotate-and-sum (`rotSum`)**: `k = log₂ n` power-of-two cyclic shifts sum all `n = 2^k` slots
  into every slot (`rotSum_full_eq_sum`, `main.tex:314-316`).
- **Row-based method (`rowMethodMulVec`, `rowMethodProg`)**: binary-mask consolidation yields
  exact `A *ᵥ x` (`rowMethodMulVec_eq_mulVec`, `evalProg_rowMethodProg`), requiring exactly
  `n * log₂ n` rotations (`rotCount_rowMethodProg`), `log₂ n` distinct power-of-two rotation keys
  (`rotKeys_rowMethodProg_card`), `2n` PT-CT multiplications (`ptMulCount_rowMethodProg`), and
  multiplicative depth `2` (`multDepth_rowMethodProg`, `main.tex:287, 318`).
- **Packed-row variant (`packedRow_block_head_eq_mulVec`)**: packing `r` rows of width `d = 2^a`
  into `n ≥ r * d` slots computes all `r` dot products in parallel using `a = log₂ d` rotations
  (`main.tex:320`).
-/

public section

namespace Papers.arxiv_2512_11135

open scoped BigOperators Matrix

/-! ### Section 3.1: Rotate-and-Sum, Row-Based Method, and Packed-Row Dot Products -/

/-- Recursive power-of-two rotate-and-sum (`main.tex:314-316`): step `t` adds the vector to its
left cyclic shift by `2^t`. -/
@[expose] def rotSum {n : ℕ} {R : Type*} [Add R] (v : Fin n → R) : ℕ → (Fin n → R)
  | 0 => v
  | t + 1 => rotSum v t + cyclicRot (rotSum v t) ((2 ^ t : ℕ) : ℤ)

/-- After `t` rotate-and-sum iterations, slot `j` holds the sum of the `2^t` contiguous cyclic
slots `j, j + 1, ..., j + 2^t - 1 (mod n)`. -/
theorem rotSum_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (v : Fin n → R) (t : ℕ) (j : Fin n) :
    rotSum v t j = ∑ r : Fin (2 ^ t), v (cyclicIndex j (r.val : ℤ)) := by
  induction t generalizing j with
  | zero =>
    simp [rotSum]
  | succ t ih =>
    simp only [rotSum, Pi.add_apply, cyclicRot_apply_index]
    rw [ih j, ih (cyclicIndex j ((2 ^ t : ℕ) : ℤ))]
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    let e : Fin (2 ^ t) ⊕ Fin (2 ^ t) ≃ Fin (2 ^ (t + 1)) :=
      finSumFinEquiv.trans (finCongr hpow.symm)
    symm
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hval : (e (Sum.inr r)).val = 2 ^ t + r.val := by
      simp [e, finSumFinEquiv, Nat.add_comm]
    rw [hval, Nat.cast_add, cyclicIndex_add_shift]

/-- For `n = 2^k` slots, `k = log₂ n` rotate-and-sum steps replicate the full slot sum `∑ c, v c`
into every slot `j` (`main.tex:314-316`). -/
theorem rotSum_full_eq_sum {k : ℕ} {R : Type*} [AddCommMonoid R]
    (v : Fin (2 ^ k) → R) (j : Fin (2 ^ k)) :
    rotSum v k j = ∑ c : Fin (2 ^ k), v c := by
  rw [rotSum_apply]
  exact Fintype.sum_equiv (cyclicIndexEquiv j) _ v fun _ ↦ by simp

/-- Row-based matrix-vector multiplication (`main.tex:314-316`): multiply each row `A i` with `x`,
sum slots via `k` rotate-and-sum steps, and consolidate via binary masks `Pi.single i 1`. -/
@[expose] def rowMethodMulVec {k : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (x : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  ∑ i : Fin (2 ^ k), (Pi.single i (1 : R) : Fin (2 ^ k) → R) * rotSum (A i * x) k

/-- Exact correctness of the row-based CKKS matrix-vector product (`main.tex:314-316`):
`rowMethodMulVec A x = A *ᵥ x`. -/
theorem rowMethodMulVec_eq_mulVec {k : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (x : Fin (2 ^ k) → R) :
    rowMethodMulVec A x = A *ᵥ x := by
  funext j
  unfold rowMethodMulVec
  rw [Finset.sum_apply]
  have hterm : ∀ i : Fin (2 ^ k),
      ((Pi.single i (1 : R) : Fin (2 ^ k) → R) * rotSum (A i * x) k) j =
        if i = j then (A *ᵥ x) j else 0 := by
    intro i
    rw [Pi.mul_apply, rotSum_full_eq_sum]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.mulVec, dotProduct]
    · simp [hij]
  simp_rw [hterm]
  simp

/-- Pack `r` rows of a `r × d` matrix contiguously into the first `r * d` slots of an `n`-slot
vector (`main.tex:320`, Gazelle-style packed row encoding). -/
@[expose] def packedRows {r d n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin r) (Fin d) R) (hd : 0 < d) : Fin n → R :=
  fun s ↦
    if hs : s.val < r * d then
      A ⟨s.val / d, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ ⟨s.val % d, Nat.mod_lt _ hd⟩
    else 0

/-- Replicate a `d`-element vector `r` times across the first `r * d` slots of an `n`-slot vector
(`main.tex:320`). -/
@[expose] def packedVec {d n : ℕ} {R : Type*} [Zero R]
    (x : Fin d → R) (r : ℕ) (hd : 0 < d) : Fin n → R :=
  fun s ↦
    if s.val < r * d then x ⟨s.val % d, Nat.mod_lt _ hd⟩ else 0

/-- Parallel packed-row dot-product correctness (`main.tex:320`): packing `r` rows of width
`d = 2^a` into `n ≥ r * d` slots and performing a single `a`-step rotate-and-sum computes all `r`
dot products `(A *ᵥ x) row` simultaneously at slot offsets `row * d`. -/
theorem packedRow_block_head_eq_mulVec {r a n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin r) (Fin (2 ^ a)) R) (x : Fin (2 ^ a) → R)
    (h : r * 2 ^ a ≤ n) (row : Fin r) :
    rotSum (packedRows (n := n) A (Nat.two_pow_pos a) *
      packedVec (n := n) x r (Nat.two_pow_pos a)) a
      ⟨row.val * 2 ^ a, lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right row.isLt (Nat.two_pow_pos a)) h⟩ = (A *ᵥ x) row := by
  have hd : 0 < 2 ^ a := Nat.two_pow_pos a
  rw [rotSum_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlt : row.val * 2 ^ a + c.val < r * 2 ^ a := by
    have h1 : (row.val + 1) * 2 ^ a ≤ r * 2 ^ a := Nat.mul_le_mul_right _ row.isLt
    have h2 : row.val * 2 ^ a + c.val < (row.val + 1) * 2 ^ a := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left c.isLt _
    exact lt_of_lt_of_le h2 h1
  have hltn : row.val * 2 ^ a + c.val < n := lt_of_lt_of_le hlt h
  have hidx : (cyclicIndex ⟨row.val * 2 ^ a, lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right row.isLt hd) h⟩ (c.val : ℤ)).val = row.val * 2 ^ a + c.val := by
    rw [cyclicIndex_natCast]
    exact Nat.mod_eq_of_lt hltn
  have hdiv : (row.val * 2 ^ a + c.val) / 2 ^ a = row.val := by
    rw [Nat.mul_comm row.val, Nat.mul_add_div hd, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (row.val * 2 ^ a + c.val) % 2 ^ a = c.val := by
    rw [Nat.mul_comm row.val, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [Pi.mul_apply, packedRows, packedVec, hidx, hlt, dite_true, ite_true]
  congr 1
  · congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  · congr 1
    exact Fin.ext hmod

/-! ### Compiled Straight-Line CKKS Program for the Row-Based Method -/

/-- Straight-line CKKS subprogram performing `t` power-of-two rotate-and-sum steps starting from
register `startReg` (writing `2 * t` new instructions starting at `startReg + 1`). -/
@[expose] def rotSumProg {R : Type*} {n numInputs : ℕ} (startReg : ℕ) :
    ℕ → SimdProg R n numInputs
  | 0 => []
  | t + 1 =>
    rotSumProg startReg t ++
      [SimdInst.rot ((2 ^ t : ℕ) : ℤ) (startReg + 2 * t),
       SimdInst.add (startReg + 2 * t) (startReg + 2 * t + 1)]

/-- Length of `rotSumProg startReg t` is `2 * t`. -/
@[simp] theorem rotSumProg_length {R : Type*} {n numInputs : ℕ} (startReg t : ℕ) :
    (rotSumProg (R := R) (n := n) (numInputs := numInputs) startReg t).length = 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [rotSumProg, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Rotation count of `rotSumProg startReg t` is `t`. -/
@[simp] theorem rotCount_rotSumProg {R : Type*} {n numInputs : ℕ} (startReg t : ℕ) :
    rotCount (rotSumProg (R := R) (n := n) (numInputs := numInputs) startReg t) = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rotSumProg, ih]

/-- PT-CT multiplication count of `rotSumProg` is `0`. -/
@[simp] theorem ptMulCount_rotSumProg {R : Type*} {n numInputs : ℕ} (startReg t : ℕ) :
    ptMulCount (rotSumProg (R := R) (n := n) (numInputs := numInputs) startReg t) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rotSumProg, ih]

/-- CT-CT multiplication count of `rotSumProg` is `0`. -/
@[simp] theorem ctMulCount_rotSumProg {R : Type*} {n numInputs : ℕ} (startReg t : ℕ) :
    ctMulCount (rotSumProg (R := R) (n := n) (numInputs := numInputs) startReg t) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rotSumProg, ih]

/-- Distinct rotation keys of `rotSumProg startReg t` are `{2^i mod n | i < t}`. -/
theorem rotKeys_rotSumProg {R : Type*} {n numInputs : ℕ} (startReg t : ℕ) :
    rotKeys (rotSumProg (R := R) (n := n) (numInputs := numInputs) startReg t) =
      (Finset.range t).image (fun i ↦ ((2 ^ i : ℕ) : ℤ) % (n : ℤ)) := by
  induction t with
  | zero => simp [rotSumProg]
  | succ t ih =>
    simp only [rotSumProg, rotKeys_append, ih, rotKeys_cons_rot, rotKeys_cons_add, rotKeys_nil,
      Finset.range_add_one, Finset.image_insert]
    rw [Finset.union_comm, Finset.insert_union, Finset.empty_union]

/-- `rotSumProg` is well-formed starting from register offset `startReg + 1`. -/
theorem simdProgWF_rotSumProg {R : Type*} {n numInputs : ℕ} (startReg t : ℕ) :
    SimdProgWF (startReg + 1)
      (rotSumProg (R := R) (n := n) (numInputs := numInputs) startReg t) := by
  induction t with
  | zero => exact simdProgWF_nil _
  | succ t ih =>
    rw [rotSumProg, simdProgWF_append]
    refine ⟨ih, ?_⟩
    rw [rotSumProg_length]
    exact SimdProgWF.cons_rot (by omega)
      (SimdProgWF.cons_add (by omega) (by omega) (simdProgWF_nil _))

/-- Executing `rotSumProg startReg t` writes `rotSum (regs startReg) t` into register
`startReg + 2 * t`. -/
theorem execFrom_rotSumProg {R : Type*} [Add R] [Mul R] {n numInputs : ℕ}
    (inputs : Fin numInputs → Fin n → R) (regs : ℕ → Fin n → R) (startReg t : ℕ) :
    execFrom inputs (startReg + 1) regs (rotSumProg startReg t) (startReg + 2 * t) =
      rotSum (regs startReg) t := by
  induction t with
  | zero => simp [rotSumProg, rotSum]
  | succ t ih =>
    rw [rotSumProg, execFrom_append, rotSumProg_length]
    have hidx1 : startReg + 1 + 2 * t = startReg + 2 * t + 1 := by omega
    have hidx2 : startReg + 2 * (t + 1) = startReg + 2 * t + 2 := by omega
    rw [hidx1, hidx2]
    simp only [execFrom_cons, execFrom_nil, execInst_rot, execInst_add]
    have hne : startReg + 2 * t ≠ startReg + 2 * t + 1 := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self, ih]
    rfl

/-- `rotSumProg` preserves multiplicative depth (`depth = depths startReg`). -/
theorem depthFrom_rotSumProg {R : Type*} {n numInputs : ℕ}
    (depths : ℕ → ℕ) (startReg t : ℕ) :
    depthFrom (startReg + 1) depths
      (rotSumProg (R := R) (n := n) (numInputs := numInputs) startReg t) (startReg + 2 * t) =
      depths startReg := by
  induction t with
  | zero => simp [rotSumProg]
  | succ t ih =>
    rw [rotSumProg, depthFrom_append, rotSumProg_length]
    have hidx1 : startReg + 1 + 2 * t = startReg + 2 * t + 1 := by omega
    have hidx2 : startReg + 2 * (t + 1) = startReg + 2 * t + 2 := by omega
    rw [hidx1, hidx2]
    simp only [depthFrom_cons, depthFrom_nil, depthInst_rot, depthInst_add]
    have hne : startReg + 2 * t ≠ startReg + 2 * t + 1 := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self, ih, max_self]

/-- Subprogram computing the masked dot product for row `i`, starting at `base` (input `x` in
register `0`, length `2 * k + 2`). -/
@[expose] def rowBlockProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (base : ℕ) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (i : Fin (2 ^ k)) :
    SimdProg R (2 ^ k) 1 :=
  [SimdInst.ptMul (A i) 0] ++ rotSumProg base k ++
    [SimdInst.ptMul (Pi.single i (1 : R)) (base + 2 * k)]

/-- Accumulating subprogram computing the sum of masked row dot products for rows `0, ..., m`. -/
@[expose] def rowAccumProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    (m : ℕ) → m < 2 ^ k → SimdProg R (2 ^ k) 1
  | 0, hm => rowBlockProg 1 A ⟨0, hm⟩
  | m + 1, hm =>
    let prev := rowAccumProg A m (by omega)
    let base := 1 + prev.length
    prev ++ rowBlockProg base A ⟨m + 1, hm⟩ ++ [SimdInst.add (base - 1) (base + 2 * k + 1)]

/-- Full compiled straight-line CKKS program for the row-based matrix-vector product on a
`2^k × 2^k` matrix (`main.tex:287, 314-318`). -/
@[expose] def rowMethodProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) : SimdProg R (2 ^ k) 1 :=
  [SimdInst.input 0] ++ rowAccumProg A (2 ^ k - 1) (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)

private theorem rowBlockProg_length {k : ℕ} {R : Type*} [Zero R] [One R]
    (base : ℕ) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (i : Fin (2 ^ k)) :
    (rowBlockProg base A i).length = 2 * k + 2 := by
  simp [rowBlockProg]

private theorem rowAccumProg_length {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    (rowAccumProg A m hm).length = (m + 1) * (2 * k + 2) + m := by
  induction m with
  | zero => simp [rowAccumProg, rowBlockProg_length]
  | succ m ih =>
    simp only [rowAccumProg, List.length_append, rowBlockProg_length, List.length_singleton,
      ih (by omega)]
    ring

private theorem rowAccumProg_pos {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    0 < (rowAccumProg A m hm).length := by
  rw [rowAccumProg_length]
  positivity

private theorem rowAccumProg_rotCount {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    rotCount (rowAccumProg A m hm) = (m + 1) * k := by
  induction m with
  | zero => simp [rowAccumProg, rowBlockProg]
  | succ m ih =>
    simp only [rowAccumProg, rotCount_append, rowBlockProg, rotCount_cons_ptMul, rotCount_cons_add,
      rotCount_nil, rotCount_rotSumProg, ih (by omega)]
    ring

private theorem rowAccumProg_ptMulCount {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    ptMulCount (rowAccumProg A m hm) = 2 * (m + 1) := by
  induction m with
  | zero => simp [rowAccumProg, rowBlockProg]
  | succ m ih =>
    simp only [rowAccumProg, ptMulCount_append, rowBlockProg, ptMulCount_cons_ptMul,
      ptMulCount_cons_add, ptMulCount_nil, ptMulCount_rotSumProg, ih (by omega)]
    ring

private theorem rowAccumProg_ctMulCount {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    ctMulCount (rowAccumProg A m hm) = 0 := by
  induction m with
  | zero => simp [rowAccumProg, rowBlockProg]
  | succ m ih =>
    simp [rowAccumProg, rowBlockProg, ih (by omega)]

private theorem rowAccumProg_rotKeys {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    rotKeys (rowAccumProg A m hm) =
      (Finset.range k).image (fun i ↦ ((2 ^ i : ℕ) : ℤ) % ((2 ^ k : ℕ) : ℤ)) := by
  induction m with
  | zero =>
    simp [rowAccumProg, rowBlockProg, rotKeys_rotSumProg]
  | succ m ih =>
    simp [rowAccumProg, rowBlockProg, rotKeys_rotSumProg, ih (by omega)]

private theorem simdProgWF_rowBlockProg {k : ℕ} {R : Type*} [Zero R] [One R]
    {base : ℕ} (hb : 0 < base) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (i : Fin (2 ^ k)) :
    SimdProgWF base (rowBlockProg base A i) := by
  unfold rowBlockProg
  rw [simdProgWF_append, simdProgWF_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact SimdProgWF.cons_ptMul hb (simdProgWF_nil _)
  · simpa [List.length_singleton] using
      simdProgWF_rotSumProg (R := R) (n := 2 ^ k) (numInputs := 1) base k
  · simp only [List.length_append, List.length_singleton, rotSumProg_length]
    exact SimdProgWF.cons_ptMul (by omega) (simdProgWF_nil _)

private theorem simdProgWF_rowAccumProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    SimdProgWF 1 (rowAccumProg A m hm) := by
  induction m with
  | zero => exact simdProgWF_rowBlockProg (by omega) A ⟨0, hm⟩
  | succ m ih =>
    simp only [rowAccumProg]
    rw [simdProgWF_append, simdProgWF_append]
    have hpos := rowAccumProg_pos A m (by omega)
    refine ⟨⟨ih (by omega), simdProgWF_rowBlockProg (by omega) A ⟨m + 1, hm⟩⟩, ?_⟩
    simp only [List.length_append, rowBlockProg_length]
    exact SimdProgWF.cons_add (by omega) (by omega) (simdProgWF_nil _)

private theorem execFrom_rowBlockProg {k : ℕ} {R : Type*} [CommSemiring R]
    (inputs : Fin 1 → Fin (2 ^ k) → R) (base : ℕ)
    (regs : ℕ → Fin (2 ^ k) → R) (h0 : regs 0 = inputs 0)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (i : Fin (2 ^ k)) :
    execFrom inputs base regs (rowBlockProg base A i) (base + 2 * k + 1) =
      (Pi.single i (1 : R) : Fin (2 ^ k) → R) * rotSum (A i * inputs 0) k := by
  unfold rowBlockProg
  rw [execFrom_append, execFrom_append]
  simp only [List.length_append, List.length_singleton, rotSumProg_length]
  have h1 : execFrom inputs base regs [SimdInst.ptMul (A i) 0] =
      Function.update regs base (A i * inputs 0) := by
    simp [h0]
  rw [h1]
  have hmid := execFrom_rotSumProg inputs (Function.update regs base (A i * inputs 0)) base k
  rw [Function.update_self] at hmid
  have hidx : base + (1 + 2 * k) = base + 2 * k + 1 := by omega
  rw [hidx]
  simp only [execFrom_cons, execFrom_nil, execInst_ptMul, Function.update_self, hmid]

private theorem depthFrom_rowBlockProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (base : ℕ) (depths : ℕ → ℕ) (h0 : depths 0 = 0)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (i : Fin (2 ^ k)) :
    depthFrom base depths (rowBlockProg base A i) (base + 2 * k + 1) = 2 := by
  unfold rowBlockProg
  rw [depthFrom_append, depthFrom_append]
  simp only [List.length_append, List.length_singleton, rotSumProg_length]
  have h1 : depthFrom base depths ([SimdInst.ptMul (A i) 0] : SimdProg R (2 ^ k) 1) =
      Function.update depths base 1 := by
    simp [h0]
  rw [h1]
  have hmid := depthFrom_rotSumProg (R := R) (n := 2 ^ k) (numInputs := 1)
    (Function.update depths base 1) base k
  rw [Function.update_self] at hmid
  have hidx : base + (1 + 2 * k) = base + 2 * k + 1 := by omega
  rw [hidx]
  simp only [depthFrom_cons, depthFrom_nil, depthInst_ptMul, Function.update_self, hmid]

private theorem execFrom_rowAccumProg {k : ℕ} {R : Type*} [CommSemiring R]
    (inputs : Fin 1 → Fin (2 ^ k) → R) (regs : ℕ → Fin (2 ^ k) → R) (h0 : regs 0 = inputs 0)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    execFrom inputs 1 regs (rowAccumProg A m hm) (rowAccumProg A m hm).length =
      ∑ i : Fin (m + 1),
        (Pi.single (⟨i.val, by omega⟩ : Fin (2 ^ k)) (1 : R) : Fin (2 ^ k) → R) *
          rotSum (A ⟨i.val, by omega⟩ * inputs 0) k := by
  induction m with
  | zero =>
    simp only [rowAccumProg, rowBlockProg_length]
    rw [Fin.sum_univ_one]
    have hidx : 2 * k + 2 = 1 + 2 * k + 1 := by omega
    rw [hidx]
    exact execFrom_rowBlockProg inputs 1 regs h0 A ⟨0, hm⟩
  | succ m ih =>
    simp only [rowAccumProg]
    set prev := rowAccumProg A m (by omega)
    set base := 1 + prev.length
    have hpos : 0 < prev.length := rowAccumProg_pos A m (by omega)
    have hlen : (prev ++ rowBlockProg base A ⟨m + 1, hm⟩ ++
        [SimdInst.add (base - 1) (base + 2 * k + 1)]).length = base + 2 * k + 2 := by
      simp only [List.length_append, rowBlockProg_length, List.length_singleton, base]
      omega
    rw [hlen, execFrom_append, execFrom_append]
    set r₁ := execFrom inputs 1 regs prev
    have hr₁0 : r₁ 0 = inputs 0 := by
      dsimp only [r₁]
      rw [execFrom_eq_of_lt inputs 1 regs prev (by omega), h0]
    have hprev_val : r₁ (base - 1) =
        ∑ i : Fin (m + 1),
          (Pi.single (⟨i.val, by omega⟩ : Fin (2 ^ k)) (1 : R) : Fin (2 ^ k) → R) *
            rotSum (A ⟨i.val, by omega⟩ * inputs 0) k := by
      have hsub : base - 1 = prev.length := by omega
      rw [hsub]
      exact ih (by omega)
    have hmid_len : 1 + (prev ++ rowBlockProg base A ⟨m + 1, hm⟩).length = base + 2 * k + 2 := by
      simp only [List.length_append, rowBlockProg_length, base]
      omega
    rw [hmid_len]
    set r₂ := execFrom inputs base r₁ (rowBlockProg base A ⟨m + 1, hm⟩)
    have hr₂_prev : r₂ (base - 1) = r₁ (base - 1) := by
      dsimp only [r₂]
      exact execFrom_eq_of_lt inputs base r₁ _ (by omega)
    have hr₂_cur : r₂ (base + 2 * k + 1) =
        (Pi.single (⟨m + 1, hm⟩ : Fin (2 ^ k)) (1 : R) : Fin (2 ^ k) → R) *
          rotSum (A ⟨m + 1, hm⟩ * inputs 0) k :=
      execFrom_rowBlockProg inputs base r₁ hr₁0 A ⟨m + 1, hm⟩
    simp only [execFrom_cons, execFrom_nil, execInst_add, Function.update_self, hr₂_prev, hr₂_cur,
      hprev_val]
    symm
    rw [Fin.sum_univ_castSucc]
    rfl

private theorem depthFrom_rowAccumProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (depths : ℕ → ℕ) (h0 : depths 0 = 0)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (m : ℕ) (hm : m < 2 ^ k) :
    depthFrom 1 depths (rowAccumProg A m hm) (rowAccumProg A m hm).length = 2 := by
  induction m with
  | zero =>
    simp only [rowAccumProg, rowBlockProg_length]
    have hidx : 2 * k + 2 = 1 + 2 * k + 1 := by omega
    rw [hidx]
    exact depthFrom_rowBlockProg 1 depths h0 A ⟨0, hm⟩
  | succ m ih =>
    simp only [rowAccumProg]
    set prev := rowAccumProg A m (by omega)
    set base := 1 + prev.length
    have hpos : 0 < prev.length := rowAccumProg_pos A m (by omega)
    have hlen : (prev ++ rowBlockProg base A ⟨m + 1, hm⟩ ++
        [SimdInst.add (base - 1) (base + 2 * k + 1)]).length = base + 2 * k + 2 := by
      simp only [List.length_append, rowBlockProg_length, List.length_singleton, base]
      omega
    rw [hlen, depthFrom_append, depthFrom_append]
    set d₁ := depthFrom 1 depths prev
    have hd₁0 : d₁ 0 = 0 := by
      dsimp only [d₁]
      rw [depthFrom_eq_of_lt 1 depths prev (by omega), h0]
    have hprev_d : d₁ (base - 1) = 2 := by
      have hsub : base - 1 = prev.length := by omega
      rw [hsub]
      exact ih (by omega)
    have hmid_len : 1 + (prev ++ rowBlockProg base A ⟨m + 1, hm⟩).length = base + 2 * k + 2 := by
      simp only [List.length_append, rowBlockProg_length, base]
      omega
    rw [hmid_len]
    set d₂ := depthFrom base d₁ (rowBlockProg base A ⟨m + 1, hm⟩)
    have hd₂_prev : d₂ (base - 1) = 2 := by
      dsimp only [d₂]
      rw [depthFrom_eq_of_lt base d₁ _ (by omega), hprev_d]
    have hd₂_cur : d₂ (base + 2 * k + 1) = 2 :=
      depthFrom_rowBlockProg base d₁ hd₁0 A ⟨m + 1, hm⟩
    simp only [depthFrom_cons, depthFrom_nil, depthInst_add, Function.update_self, hd₂_prev,
      hd₂_cur, max_self]

/-- `rowMethodProg` is well-formed. -/
theorem simdProgWF_rowMethodProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    SimdProgWF 0 (rowMethodProg A) := by
  unfold rowMethodProg
  rw [simdProgWF_append]
  exact ⟨SimdProgWF.cons_input (simdProgWF_nil _), simdProgWF_rowAccumProg A _ _⟩

/-- Exact semantic correctness of the compiled row-based CKKS program (`main.tex:314-316`):
evaluating `rowMethodProg A` on input ciphertext `x` yields `A *ᵥ x`. -/
theorem evalProg_rowMethodProg {k : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) (x : Fin (2 ^ k) → R) :
    evalProg ![x] (rowMethodProg A) = A *ᵥ x := by
  rw [evalProg_eq_execFrom]
  unfold rowMethodProg
  rw [execFrom_append]
  simp only [List.length_append, List.length_singleton, Nat.zero_add, Nat.add_sub_cancel_left]
  have hreg0 : execFrom ![x] 0 (fun _ ↦ 0) [SimdInst.input 0] 0 =
      (![x] : Fin 1 → Fin (2 ^ k) → R) 0 := by
    simp
  rw [execFrom_rowAccumProg ![x] _ hreg0 A]
  rw [← rowMethodMulVec_eq_mulVec]
  unfold rowMethodMulVec
  let e : Fin (2 ^ k - 1 + 1) ≃ Fin (2 ^ k) := finCongr (Nat.sub_add_cancel (Nat.two_pow_pos k))
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Exact rotation count of the row-based CKKS program (`main.tex:287, 318`):
`n * log₂ n = 2^k * k`. -/
theorem rotCount_rowMethodProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    rotCount (rowMethodProg A) = 2 ^ k * k := by
  unfold rowMethodProg
  rw [rotCount_append, rowAccumProg_rotCount]
  simp [Nat.sub_add_cancel (Nat.two_pow_pos k)]

/-- Distinct rotation keys of the row-based CKKS program (`main.tex:287, 318`): only the `k`
power-of-two shifts `2^0, ..., 2^{k-1}` are required (`O(log n)` rotation-key memory). -/
theorem rotKeys_rowMethodProg_card {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    (rotKeys (rowMethodProg A)).card = k := by
  unfold rowMethodProg
  rw [rotKeys_append, rowAccumProg_rotKeys]
  simp only [rotKeys_cons_input, rotKeys_nil, Finset.empty_union]
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hmod_i : ((2 ^ i : ℕ) : ℤ) % ((2 ^ k : ℕ) : ℤ) = (2 ^ i : ℤ) := by
    have hlt : (2 ^ i : ℕ) < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
  have hmod_j : ((2 ^ j : ℕ) : ℤ) % ((2 ^ k : ℕ) : ℤ) = (2 ^ j : ℤ) := by
    have hlt : (2 ^ j : ℕ) < 2 ^ k := Nat.pow_lt_pow_right (by omega) hj
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
  dsimp only at hij
  rw [hmod_i, hmod_j] at hij
  have hnat : (2 ^ i : ℕ) = 2 ^ j := by exact_mod_cast hij
  exact Nat.pow_right_injective (by omega) hnat

/-- Exact PT-CT multiplication count of the row-based CKKS program: `2 * 2^k = 2n`. -/
theorem ptMulCount_rowMethodProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    ptMulCount (rowMethodProg A) = 2 * 2 ^ k := by
  unfold rowMethodProg
  rw [ptMulCount_append, rowAccumProg_ptMulCount]
  simp [Nat.sub_add_cancel (Nat.two_pow_pos k)]

/-- The row-based CKKS program uses zero CT-CT multiplications. -/
theorem ctMulCount_rowMethodProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    ctMulCount (rowMethodProg A) = 0 := by
  unfold rowMethodProg
  rw [ctMulCount_append, rowAccumProg_ctMulCount]
  simp

/-- Exact multiplicative level consumption of the row-based CKKS program (`main.tex:287, 318`):
consumes `2` multiplicative levels (1 for row multiply, 1 for mask consolidation). -/
theorem multDepth_rowMethodProg {k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    multDepth (rowMethodProg A) = 2 := by
  rw [multDepth_eq_depthFrom]
  unfold rowMethodProg
  rw [depthFrom_append]
  simp only [List.length_append, List.length_singleton, Nat.zero_add, Nat.add_sub_cancel_left]
  have hd0 : depthFrom 0 (fun _ ↦ 0) ([SimdInst.input 0] : SimdProg R (2 ^ k) 1) 0 = 0 := by
    simp
  exact depthFrom_rowAccumProg _ hd0 A _ _

end Papers.arxiv_2512_11135
