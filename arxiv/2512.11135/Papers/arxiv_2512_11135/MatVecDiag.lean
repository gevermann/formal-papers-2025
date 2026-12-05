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
public import Papers.arxiv_2512_11135.MatVecRow

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Halevi–Shoup Diagonal and Baby-Step Giant-Step (BSGS) Matrix-Vector Products

Formalizes Sections 3.2–3.3 (`main.tex:284-289, 323-333`, Figure 1 right) of Garimella, Neda, Ebel,
Jha, and Reagen, *Network and Compiler Optimizations for Efficient Linear Algebra Kernels in
Private Transformer Inference* (`arXiv:2512.11135`):

- **Halevi–Shoup diagonal method (`main.tex:323-325`)**: generalized wrapping diagonals
  (`wrapDiag`), exact algebraic identity (`haleviShoupMulVec_eq_mulVec`), verification of the
  paper's `4 × 4` example (`diag[1] = [2, 7, 12, 13]`), and compiled CKKS circuit
  `haleviShoupProg` proving `n - 1` rotations and keys, `n` PT-CT multiplications, and
  multiplicative depth `1`.
- **Baby-Step Giant-Step (BSGS) method (`main.tex:287, 326`)**: pre-rotated cleartext diagonals
  (`bsgsDiag`), exact identity (`bsgsMulVec_eq_mulVec`), and compiled circuit `bsgsProg` with
  shared baby-step registers proving `(n₁ - 1) + (n₂ - 1)` rotations and distinct rotation keys
  (`2√n - 2` for `n₁ = n₂ = √n`), `n` PT-CT multiplications, and multiplicative depth `1`.
- **Optimality and comparisons (`main.tex:287, 326, 328-333`)**: AM-GM optimality of
  `n₁ = n₂ = √n`, strict rotation dominance of BSGS over Halevi–Shoup and Row methods, and strict
  multiplicative-depth reduction (`1 < 2`).
-/

public section

namespace Papers.arxiv_2512_11135

open scoped BigOperators Matrix

/-! ### Section 3.2: Halevi–Shoup Diagonal Method -/

/-- The `i`-th generalized (wrapping) diagonal of an `n × n` matrix `A` (`main.tex:324`):
`diag[i]_j = A_{j, (j + i) mod n}`. -/
@[expose] def wrapDiag {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Fin n → R :=
  fun j ↦ A j (cyclicIndex j (i.val : ℤ))

/-- Halevi–Shoup diagonal matrix-vector product (`main.tex:324`):
`∑_{i=0}^{n-1} diag[i] * Rot(x, i)`. -/
@[expose] def haleviShoupMulVec {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) : Fin n → R :=
  ∑ i : Fin n, wrapDiag A i * cyclicRot x (i.val : ℤ)

/-- Exact correctness of the Halevi–Shoup diagonal method (`main.tex:324`):
`haleviShoupMulVec A x = A *ᵥ x`. -/
theorem haleviShoupMulVec_eq_mulVec {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    haleviShoupMulVec A x = A *ᵥ x := by
  funext j
  unfold haleviShoupMulVec wrapDiag
  rw [Finset.sum_apply]
  simp only [Pi.mul_apply, cyclicRot_apply_index, Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv (cyclicIndexEquiv j) _ (fun c ↦ A j c * x c) fun _ ↦ by simp

/-- Concrete verification of the paper's `4 × 4` wrapping-diagonal example (`main.tex:324`):
for the row-major `1..16` matrix `A`, `diag[1] = [2, 7, 12, 13]` and `A *ᵥ [1, 2, 3, 4] =
[30, 70, 110, 150]`. -/
theorem haleviShoup_example_four :
    let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ (4 * i.val + j.val + 1 : ℤ)
    wrapDiag A 1 = ![2, 7, 12, 13] ∧
      haleviShoupMulVec A ![1, 2, 3, 4] = ![30, 70, 110, 150] := by
  constructor
  · funext j
    fin_cases j <;> decide
  · rw [haleviShoupMulVec_eq_mulVec]
    funext j
    fin_cases j <;> decide

/-- Accumulating subprogram for Halevi–Shoup diagonals `0, ..., m` (`n ≥ 1`). -/
@[expose] def haleviShoupAccumProg {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    (m : ℕ) → m < n → SimdProg R n 1
  | 0, hm => [SimdInst.ptMul (wrapDiag A ⟨0, hm⟩) 0]
  | m + 1, hm =>
    let prev := haleviShoupAccumProg A m (by omega)
    let base := 1 + prev.length
    prev ++ [SimdInst.rot ((m + 1 : ℕ) : ℤ) 0, SimdInst.ptMul (wrapDiag A ⟨m + 1, hm⟩) base,
      SimdInst.add (base - 1) (base + 1)]

/-- Full compiled straight-line CKKS program for the Halevi–Shoup diagonal method on an `n × n`
matrix (`n > 0`, `main.tex:324`). -/
@[expose] def haleviShoupProg {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (hn : 0 < n) :
    SimdProg R n 1 :=
  [SimdInst.input 0] ++ haleviShoupAccumProg A (n - 1) (Nat.sub_lt hn Nat.one_pos)

private theorem haleviShoupAccumProg_length {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    (haleviShoupAccumProg A m hm).length = 1 + 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [haleviShoupAccumProg, List.length_append, List.length_cons, List.length_nil,
      ih (by omega)]
    omega

private theorem haleviShoupAccumProg_rotCount {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    rotCount (haleviShoupAccumProg A m hm) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [haleviShoupAccumProg, ih (by omega)]

private theorem haleviShoupAccumProg_ptMulCount {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    ptMulCount (haleviShoupAccumProg A m hm) = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [haleviShoupAccumProg, ih (by omega)]

private theorem haleviShoupAccumProg_ctMulCount {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    ctMulCount (haleviShoupAccumProg A m hm) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [haleviShoupAccumProg, ih (by omega)]

private theorem haleviShoupAccumProg_rotKeys {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    rotKeys (haleviShoupAccumProg A m hm) =
      (Finset.range m).image (fun i ↦ ((i + 1 : ℕ) : ℤ)) := by
  induction m with
  | zero => simp [haleviShoupAccumProg]
  | succ m ih =>
    simp only [haleviShoupAccumProg, rotKeys_append, ih (by omega), rotKeys_cons_rot,
      rotKeys_cons_ptMul, rotKeys_cons_add, rotKeys_nil, Finset.range_add_one, Finset.image_insert]
    have hmod : ((m + 1 : ℕ) : ℤ) % (n : ℤ) = ((m + 1 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hm)
    rw [hmod, Finset.union_comm, Finset.insert_union, Finset.empty_union]

private theorem simdProgWF_haleviShoupAccumProg {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    SimdProgWF 1 (haleviShoupAccumProg A m hm) := by
  induction m with
  | zero => exact SimdProgWF.cons_ptMul (by omega) (simdProgWF_nil _)
  | succ m ih =>
    simp only [haleviShoupAccumProg]
    rw [simdProgWF_append]
    refine ⟨ih (by omega), ?_⟩
    rw [haleviShoupAccumProg_length]
    exact SimdProgWF.cons_rot (by omega)
      (SimdProgWF.cons_ptMul (by omega)
        (SimdProgWF.cons_add (by omega) (by omega) (simdProgWF_nil _)))

private theorem execFrom_haleviShoupAccumProg {n : ℕ} {R : Type*} [CommSemiring R]
    (inputs : Fin 1 → Fin n → R) (regs : ℕ → Fin n → R) (h0 : regs 0 = inputs 0)
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    execFrom inputs 1 regs (haleviShoupAccumProg A m hm) (haleviShoupAccumProg A m hm).length =
      ∑ i : Fin (m + 1),
        wrapDiag A ⟨i.val, by omega⟩ * cyclicRot (inputs 0) (i.val : ℤ) := by
  induction m with
  | zero =>
    simp [haleviShoupAccumProg, h0]
  | succ m ih =>
    simp only [haleviShoupAccumProg]
    set prev := haleviShoupAccumProg A m (by omega)
    set base := 1 + prev.length
    have hlen_p : prev.length = 1 + 3 * m := haleviShoupAccumProg_length A m (by omega)
    have hlen : (prev ++ [SimdInst.rot ((m + 1 : ℕ) : ℤ) 0,
        SimdInst.ptMul (wrapDiag A ⟨m + 1, hm⟩) base,
        SimdInst.add (base - 1) (base + 1)]).length = base + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil, base]
      omega
    rw [hlen, execFrom_append]
    set r₁ := execFrom inputs 1 regs prev
    have hr₁0 : r₁ 0 = inputs 0 := by
      dsimp only [r₁]
      rw [execFrom_eq_of_lt inputs 1 regs prev (by omega), h0]
    have hprev_val : r₁ (base - 1) =
        ∑ i : Fin (m + 1),
          wrapDiag A ⟨i.val, by omega⟩ * cyclicRot (inputs 0) (i.val : ℤ) := by
      have hsub : base - 1 = prev.length := by omega
      rw [hsub]
      exact ih (by omega)
    have hbase : 1 + prev.length = base := rfl
    rw [hbase]
    simp only [execFrom_cons, execFrom_nil, execInst_rot, execInst_ptMul, execInst_add]
    have hne1 : base - 1 ≠ base + 1 := by omega
    have hne2 : base - 1 ≠ base := by omega
    rw [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_self, Function.update_self, hr₁0, hprev_val]
    symm
    rw [Fin.sum_univ_castSucc]
    rfl

private theorem depthFrom_haleviShoupAccumProg {n : ℕ} {R : Type*}
    (depths : ℕ → ℕ) (h0 : depths 0 = 0)
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : m < n) :
    depthFrom 1 depths (haleviShoupAccumProg A m hm) (haleviShoupAccumProg A m hm).length = 1 := by
  induction m with
  | zero =>
    simp [haleviShoupAccumProg, h0]
  | succ m ih =>
    simp only [haleviShoupAccumProg]
    set prev := haleviShoupAccumProg A m (by omega)
    set base := 1 + prev.length
    have hlen_p : prev.length = 1 + 3 * m := haleviShoupAccumProg_length A m (by omega)
    have hlen : (prev ++ [SimdInst.rot ((m + 1 : ℕ) : ℤ) 0,
        SimdInst.ptMul (wrapDiag A ⟨m + 1, hm⟩) base,
        SimdInst.add (base - 1) (base + 1)]).length = base + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil, base]
      omega
    rw [hlen, depthFrom_append]
    set d₁ := depthFrom 1 depths prev
    have hd₁0 : d₁ 0 = 0 := by
      dsimp only [d₁]
      rw [depthFrom_eq_of_lt 1 depths prev (by omega), h0]
    have hprev_d : d₁ (base - 1) = 1 := by
      have hsub : base - 1 = prev.length := by omega
      rw [hsub]
      exact ih (by omega)
    have hbase : 1 + prev.length = base := rfl
    rw [hbase]
    simp only [depthFrom_cons, depthFrom_nil, depthInst_rot, depthInst_ptMul, depthInst_add]
    have hne1 : base - 1 ≠ base + 1 := by omega
    have hne2 : base - 1 ≠ base := by omega
    rw [Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_self, Function.update_self, hd₁0, hprev_d, max_self]

/-- `haleviShoupProg` is well-formed. -/
theorem simdProgWF_haleviShoupProg {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (hn : 0 < n) : SimdProgWF 0 (haleviShoupProg A hn) := by
  unfold haleviShoupProg
  rw [simdProgWF_append]
  exact ⟨SimdProgWF.cons_input (simdProgWF_nil _), simdProgWF_haleviShoupAccumProg A _ _⟩

/-- Exact semantic correctness of the Halevi–Shoup CKKS program (`main.tex:324`). -/
theorem evalProg_haleviShoupProg {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (hn : 0 < n) (x : Fin n → R) :
    evalProg ![x] (haleviShoupProg A hn) = A *ᵥ x := by
  rw [evalProg_eq_execFrom]
  unfold haleviShoupProg
  rw [execFrom_append]
  simp only [List.length_append, List.length_singleton, Nat.zero_add, Nat.add_sub_cancel_left]
  have hreg0 : execFrom ![x] 0 (fun _ ↦ 0) [SimdInst.input 0] 0 =
      (![x] : Fin 1 → Fin n → R) 0 := by
    simp
  rw [execFrom_haleviShoupAccumProg ![x] _ hreg0 A]
  rw [← haleviShoupMulVec_eq_mulVec]
  unfold haleviShoupMulVec
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Exact rotation count of Halevi–Shoup (`main.tex:324`): `n - 1`. -/
theorem rotCount_haleviShoupProg {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (hn : 0 < n) :
    rotCount (haleviShoupProg A hn) = n - 1 := by
  unfold haleviShoupProg
  rw [rotCount_append, haleviShoupAccumProg_rotCount]
  simp

/-- Exact distinct rotation-key count of Halevi–Shoup (`main.tex:324`): `n - 1`. -/
theorem rotKeys_haleviShoupProg_card {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (hn : 0 < n) : (rotKeys (haleviShoupProg A hn)).card = n - 1 := by
  unfold haleviShoupProg
  rw [rotKeys_append, haleviShoupAccumProg_rotKeys]
  simp only [rotKeys_cons_input, rotKeys_nil, Finset.empty_union]
  have hinj : Function.Injective (fun i : ℕ ↦ ((i + 1 : ℕ) : ℤ)) := by
    intro a b h
    have hnat : a + 1 = b + 1 := Int.ofNat.inj h
    omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Exact PT-CT multiplication count of Halevi–Shoup: `n`. -/
theorem ptMulCount_haleviShoupProg {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (hn : 0 < n) : ptMulCount (haleviShoupProg A hn) = n := by
  unfold haleviShoupProg
  rw [ptMulCount_append, haleviShoupAccumProg_ptMulCount]
  simp [Nat.sub_add_cancel hn]

/-- Exact multiplicative depth of Halevi–Shoup (`main.tex:324`): `1` level. -/
theorem multDepth_haleviShoupProg {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (hn : 0 < n) : multDepth (haleviShoupProg A hn) = 1 := by
  rw [multDepth_eq_depthFrom]
  unfold haleviShoupProg
  rw [depthFrom_append]
  simp only [List.length_append, List.length_singleton, Nat.zero_add, Nat.add_sub_cancel_left]
  have hd0 : depthFrom 0 (fun _ ↦ 0) ([SimdInst.input 0] : SimdProg R n 1) 0 = 0 := by
    simp
  exact depthFrom_haleviShoupAccumProg _ hd0 A _ _

/-! ### Section 3.2: Baby-Step Giant-Step (BSGS) Diagonal Algorithm -/

/-- Pre-rotated cleartext diagonal for BSGS (`main.tex:326`): for giant-step index `k : Fin n₂`
and baby-step index `j : Fin n₁`, `diag[k * n₁ + j]` is pre-rotated in cleartext by `-(k * n₁)`. -/
@[expose] def bsgsDiag {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (j : Fin n₁) :
    Fin (n₁ * n₂) → R :=
  have hlt : k.val * n₁ + j.val < n₁ * n₂ := by
    have h1 : (k.val + 1) * n₁ ≤ n₂ * n₁ := Nat.mul_le_mul_right n₁ k.isLt
    have h2 : k.val * n₁ + j.val < (k.val + 1) * n₁ := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt _
    rw [Nat.mul_comm n₂ n₁] at h1
    exact lt_of_lt_of_le h2 h1
  cyclicRot (wrapDiag A ⟨k.val * n₁ + j.val, hlt⟩) (-((k.val * n₁ : ℕ) : ℤ))

/-- Baby-Step Giant-Step matrix-vector product (`main.tex:287, 326`):
`∑_{k=0}^{n₂-1} Rot(∑_{j=0}^{n₁-1} bsgsDiag(k, j) * Rot(x, j), k * n₁)`. -/
@[expose] def bsgsMulVec {n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (x : Fin (n₁ * n₂) → R) :
    Fin (n₁ * n₂) → R :=
  ∑ k : Fin n₂,
    cyclicRot (∑ j : Fin n₁, bsgsDiag A k j * cyclicRot x (j.val : ℤ)) ((k.val * n₁ : ℕ) : ℤ)

/-- Exact correctness of the BSGS diagonal algorithm (`main.tex:287, 326`):
for any factorization `n = n₁ * n₂`, `bsgsMulVec A x = A *ᵥ x`. -/
theorem bsgsMulVec_eq_mulVec {n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (x : Fin (n₁ * n₂) → R) :
    bsgsMulVec A x = A *ᵥ x := by
  rw [← haleviShoupMulVec_eq_mulVec]
  unfold bsgsMulVec haleviShoupMulVec
  have hinner : ∀ k : Fin n₂,
      cyclicRot (∑ j : Fin n₁, bsgsDiag A k j * cyclicRot x (j.val : ℤ))
        ((k.val * n₁ : ℕ) : ℤ) =
      ∑ j : Fin n₁,
        wrapDiag A ⟨k.val * n₁ + j.val, by
          have h1 : (k.val + 1) * n₁ ≤ n₂ * n₁ := Nat.mul_le_mul_right n₁ k.isLt
          have h2 : k.val * n₁ + j.val < (k.val + 1) * n₁ := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left j.isLt _
          rw [Nat.mul_comm n₂ n₁] at h1
          exact lt_of_lt_of_le h2 h1⟩ *
          cyclicRot x ((k.val * n₁ + j.val : ℕ) : ℤ) := by
    intro k
    rw [cyclicRot_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cyclicRot_mul, bsgsDiag, cyclicRot_neg_cancel, cyclicRot_add_shift]
    congr 2
    push_cast
    ring
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type']
  let e : Fin n₂ × Fin n₁ ≃ Fin (n₁ * n₂) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n₂ n₁))
  exact Fintype.sum_equiv e _ _ fun p ↦ by
    have hval : (e p).val = p.1.val * n₁ + p.2.val := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      ring
    have hfin : (⟨p.1.val * n₁ + p.2.val, by
      have h1 : (p.1.val + 1) * n₁ ≤ n₂ * n₁ := Nat.mul_le_mul_right n₁ p.1.isLt
      have h2 : p.1.val * n₁ + p.2.val < (p.1.val + 1) * n₁ := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left p.2.isLt _
      rw [Nat.mul_comm n₂ n₁] at h1
      exact lt_of_lt_of_le h2 h1⟩ : Fin (n₁ * n₂)) = e p := Fin.ext hval.symm
    rw [hfin, hval]

/-- Concrete verification of the paper's `4 × 4` BSGS example (`main.tex:326`, `n₁ = n₂ = 2`). -/
theorem bsgs_example_four :
    let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
      Matrix.of fun i j ↦ (4 * i.val + j.val + 1 : ℤ)
    bsgsMulVec A ![1, 2, 3, 4] = ![30, 70, 110, 150] := by
  intro A
  rw [bsgsMulVec_eq_mulVec]
  funext j
  fin_cases j <;> decide

/-! ### Compiled Straight-Line CKKS Program for BSGS with Shared Baby-Step Registers -/

/-- Baby-step precomputation subprogram computing `Rot(x, 1), ..., Rot(x, m)` into registers
`1, ..., m` (reading `x` from register `0`, depth `0`). -/
@[expose] def bsgsBabyProg {n : ℕ} {R : Type*} : ℕ → SimdProg R n 1
  | 0 => []
  | m + 1 => bsgsBabyProg m ++ [SimdInst.rot ((m + 1 : ℕ) : ℤ) 0]

/-- Inner sum subprogram for giant step `k`, reading precomputed baby steps `0, ..., m` directly
from registers `0, ..., m` (zero rotations!). -/
@[expose] def bsgsInnerProg {n₁ n₂ : ℕ} {R : Type*} (base : ℕ)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) :
    (m : ℕ) → m < n₁ → SimdProg R (n₁ * n₂) 1
  | 0, hm => [SimdInst.ptMul (bsgsDiag A k ⟨0, hm⟩) 0]
  | m + 1, hm =>
    let prev := bsgsInnerProg base A k m (by omega)
    let curBase := base + prev.length
    prev ++ [SimdInst.ptMul (bsgsDiag A k ⟨m + 1, hm⟩) (m + 1),
      SimdInst.add (curBase - 1) curBase]

/-- Giant-step accumulation subprogram computing giant steps `0, ..., m` (assuming baby steps
`0, ..., n₁ - 1` live in registers `0, ..., n₁ - 1`). -/
@[expose] def bsgsGiantProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) :
    (m : ℕ) → m < n₂ → SimdProg R (n₁ * n₂) 1
  | 0, hm => bsgsInnerProg n₁ A ⟨0, hm⟩ (n₁ - 1) (Nat.sub_lt hn₁ Nat.one_pos)
  | m + 1, hm =>
    let prev := bsgsGiantProg A hn₁ m (by omega)
    let base := n₁ + prev.length
    let inner := bsgsInnerProg base A ⟨m + 1, hm⟩ (n₁ - 1) (Nat.sub_lt hn₁ Nat.one_pos)
    let innerEnd := base + inner.length - 1
    prev ++ inner ++
      [SimdInst.rot (((m + 1) * n₁ : ℕ) : ℤ) innerEnd,
       SimdInst.add (base - 1) (base + inner.length)]

/-- Full compiled straight-line CKKS program for the BSGS matrix-vector product
(`main.tex:287, 326`) for `n = n₁ * n₂` (`n₁, n₂ > 0`). -/
@[expose] def bsgsProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    SimdProg R (n₁ * n₂) 1 :=
  [SimdInst.input 0] ++ bsgsBabyProg (n₁ - 1) ++
    bsgsGiantProg A hn₁ (n₂ - 1) (Nat.sub_lt hn₂ Nat.one_pos)

private theorem bsgsBabyProg_length {n : ℕ} {R : Type*} (m : ℕ) :
    (bsgsBabyProg (n := n) (R := R) m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsBabyProg, ih]

private theorem bsgsBabyProg_rotCount {n : ℕ} {R : Type*} (m : ℕ) :
    rotCount (bsgsBabyProg (n := n) (R := R) m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsBabyProg, ih]

private theorem bsgsBabyProg_ptMulCount {n : ℕ} {R : Type*} (m : ℕ) :
    ptMulCount (bsgsBabyProg (n := n) (R := R) m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsBabyProg, ih]

private theorem bsgsBabyProg_ctMulCount {n : ℕ} {R : Type*} (m : ℕ) :
    ctMulCount (bsgsBabyProg (n := n) (R := R) m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsBabyProg, ih]

private theorem bsgsBabyProg_rotKeys {n : ℕ} {R : Type*} (m : ℕ) (hm : m < n) :
    rotKeys (bsgsBabyProg (n := n) (R := R) m) =
      (Finset.range m).image (fun j ↦ ((j + 1 : ℕ) : ℤ)) := by
  induction m with
  | zero => simp [bsgsBabyProg]
  | succ m ih =>
    simp only [bsgsBabyProg, rotKeys_append, ih (by omega), rotKeys_cons_rot, rotKeys_nil,
      Finset.range_add_one, Finset.image_insert]
    have hmod : ((m + 1 : ℕ) : ℤ) % (n : ℤ) = ((m + 1 : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hm)
    rw [hmod, Finset.union_comm, Finset.insert_union, Finset.empty_union]

private theorem simdProgWF_bsgsBabyProg {n : ℕ} {R : Type*} (m : ℕ) :
    SimdProgWF 1 (bsgsBabyProg (n := n) (R := R) m) := by
  induction m with
  | zero => exact simdProgWF_nil _
  | succ m ih =>
    rw [bsgsBabyProg, simdProgWF_append]
    refine ⟨ih, ?_⟩
    rw [bsgsBabyProg_length]
    exact SimdProgWF.cons_rot (by omega) (simdProgWF_nil _)

private theorem execFrom_bsgsBabyProg {n : ℕ} {R : Type*} [Add R] [Mul R]
    (inputs : Fin 1 → Fin n → R) (regs : ℕ → Fin n → R) (h0 : regs 0 = inputs 0)
    (m : ℕ) :
    ∀ j ≤ m, execFrom inputs 1 regs (bsgsBabyProg m) j = cyclicRot (inputs 0) (j : ℤ) := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [bsgsBabyProg, h0]
  | succ m ih =>
    intro j hj
    rw [bsgsBabyProg, execFrom_append, bsgsBabyProg_length]
    set r₁ := execFrom inputs 1 regs (bsgsBabyProg m)
    have hr₁0 : r₁ 0 = inputs 0 := by
      simpa using ih 0 (by omega)
    by_cases hjm : j ≤ m
    · rw [execFrom_eq_of_lt inputs (1 + m) r₁ _ (by omega)]
      exact ih j hjm
    · have hjeq : j = 1 + m := by omega
      rw [hjeq]
      simp only [execFrom_cons, execFrom_nil, execInst_rot, Function.update_self, hr₁0]
      congr 1
      omega

private theorem depthFrom_bsgsBabyProg {n : ℕ} {R : Type*}
    (depths : ℕ → ℕ) (h0 : depths 0 = 0) (m : ℕ) :
    ∀ j ≤ m, depthFrom 1 depths (bsgsBabyProg (n := n) (R := R) m) j = 0 := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [bsgsBabyProg, h0]
  | succ m ih =>
    intro j hj
    rw [bsgsBabyProg, depthFrom_append, bsgsBabyProg_length]
    set d₁ := depthFrom 1 depths (bsgsBabyProg (n := n) (R := R) m)
    have hd₁0 : d₁ 0 = 0 := ih 0 (by omega)
    by_cases hjm : j ≤ m
    · rw [depthFrom_eq_of_lt (1 + m) d₁ _ (by omega)]
      exact ih j hjm
    · have hjeq : j = 1 + m := by omega
      rw [hjeq]
      simp [hd₁0]

private theorem bsgsInnerProg_length {n₁ n₂ : ℕ} {R : Type*} (base : ℕ)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    (bsgsInnerProg base A k m hm).length = 1 + 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bsgsInnerProg, List.length_append, List.length_cons, List.length_nil, ih (by omega)]
    omega

private theorem bsgsInnerProg_rotCount {n₁ n₂ : ℕ} {R : Type*} (base : ℕ)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    rotCount (bsgsInnerProg base A k m hm) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsInnerProg, ih (by omega)]

private theorem bsgsInnerProg_ptMulCount {n₁ n₂ : ℕ} {R : Type*} (base : ℕ)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    ptMulCount (bsgsInnerProg base A k m hm) = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsInnerProg, ih (by omega)]

private theorem bsgsInnerProg_ctMulCount {n₁ n₂ : ℕ} {R : Type*} (base : ℕ)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    ctMulCount (bsgsInnerProg base A k m hm) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsInnerProg, ih (by omega)]

private theorem bsgsInnerProg_rotKeys {n₁ n₂ : ℕ} {R : Type*} (base : ℕ)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    rotKeys (bsgsInnerProg base A k m hm) = ∅ := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bsgsInnerProg, ih (by omega)]

private theorem simdProgWF_bsgsInnerProg {n₁ n₂ : ℕ} {R : Type*} {base : ℕ} (hb : n₁ ≤ base)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    SimdProgWF base (bsgsInnerProg base A k m hm) := by
  induction m with
  | zero =>
    exact SimdProgWF.cons_ptMul (by omega) (simdProgWF_nil _)
  | succ m ih =>
    simp only [bsgsInnerProg]
    rw [simdProgWF_append]
    refine ⟨ih (by omega), ?_⟩
    rw [bsgsInnerProg_length]
    exact SimdProgWF.cons_ptMul (by omega)
      (SimdProgWF.cons_add (by omega) (by omega) (simdProgWF_nil _))

private theorem execFrom_bsgsInnerProg {n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (inputs : Fin 1 → Fin (n₁ * n₂) → R) {base : ℕ} (hb : n₁ ≤ base)
    (regs : ℕ → Fin (n₁ * n₂) → R)
    (hbaby : ∀ j < n₁, regs j = cyclicRot (inputs 0) (j : ℤ))
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    execFrom inputs base regs (bsgsInnerProg base A k m hm)
      (base + (bsgsInnerProg base A k m hm).length - 1) =
      ∑ j : Fin (m + 1), bsgsDiag A k ⟨j.val, by omega⟩ * cyclicRot (inputs 0) (j.val : ℤ) := by
  induction m with
  | zero =>
    simp only [bsgsInnerProg, List.length_singleton, Nat.add_sub_cancel, execFrom_cons,
      execFrom_nil, execInst_ptMul, Function.update_self]
    rw [Fin.sum_univ_one, hbaby 0 (by omega)]
    rfl
  | succ m ih =>
    simp only [bsgsInnerProg]
    set prev := bsgsInnerProg base A k m (by omega)
    have hlen_p : prev.length = 1 + 2 * m := bsgsInnerProg_length base A k m (by omega)
    set curBase := base + prev.length
    have hlen : base + (prev ++ [SimdInst.ptMul (bsgsDiag A k ⟨m + 1, hm⟩) (m + 1),
        SimdInst.add (curBase - 1) curBase]).length - 1 = curBase + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, curBase]
      omega
    rw [hlen, execFrom_append]
    set r₁ := execFrom inputs base regs prev
    have hr₁_baby : r₁ (m + 1) = cyclicRot (inputs 0) ((m + 1 : ℕ) : ℤ) := by
      dsimp only [r₁]
      rw [execFrom_eq_of_lt inputs base regs prev (by omega), hbaby (m + 1) hm]
    have hr₁_prev : r₁ (curBase - 1) =
        ∑ j : Fin (m + 1),
          bsgsDiag A k ⟨j.val, by omega⟩ * cyclicRot (inputs 0) (j.val : ℤ) :=
      ih (by omega)
    have hcb : base + prev.length = curBase := rfl
    rw [hcb]
    simp only [execFrom_cons, execFrom_nil, execInst_ptMul, execInst_add]
    have hne : curBase - 1 ≠ curBase := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self,
      hr₁_baby, hr₁_prev]
    symm
    rw [Fin.sum_univ_castSucc]
    rfl

private theorem depthFrom_bsgsInnerProg {n₁ n₂ : ℕ} {R : Type*}
    {base : ℕ} (hb : n₁ ≤ base) (depths : ℕ → ℕ)
    (hbaby : ∀ j < n₁, depths j = 0)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (k : Fin n₂) (m : ℕ) (hm : m < n₁) :
    depthFrom base depths (bsgsInnerProg base A k m hm)
      (base + (bsgsInnerProg base A k m hm).length - 1) = 1 := by
  induction m with
  | zero =>
    simp only [bsgsInnerProg, List.length_singleton, Nat.add_sub_cancel, depthFrom_cons,
      depthFrom_nil, depthInst_ptMul, Function.update_self]
    rw [hbaby 0 (by omega)]
  | succ m ih =>
    simp only [bsgsInnerProg]
    set prev := bsgsInnerProg base A k m (by omega)
    have hlen_p : prev.length = 1 + 2 * m := bsgsInnerProg_length base A k m (by omega)
    set curBase := base + prev.length
    have hlen : base + (prev ++ [SimdInst.ptMul (bsgsDiag A k ⟨m + 1, hm⟩) (m + 1),
        SimdInst.add (curBase - 1) curBase]).length - 1 = curBase + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, curBase]
      omega
    rw [hlen, depthFrom_append]
    set d₁ := depthFrom base depths prev
    have hd₁_baby : d₁ (m + 1) = 0 := by
      dsimp only [d₁]
      rw [depthFrom_eq_of_lt base depths prev (by omega), hbaby (m + 1) hm]
    have hd₁_prev : d₁ (curBase - 1) = 1 := ih (by omega)
    have hcb : base + prev.length = curBase := rfl
    rw [hcb]
    simp only [depthFrom_cons, depthFrom_nil, depthInst_ptMul, depthInst_add]
    have hne : curBase - 1 ≠ curBase := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self,
      hd₁_baby, hd₁_prev, max_self]

private theorem bsgsGiantProg_pos {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    0 < (bsgsGiantProg A hn₁ m hm).length := by
  induction m with
  | zero =>
    simp only [bsgsGiantProg, bsgsInnerProg_length]
    omega
  | succ m ih =>
    simp only [bsgsGiantProg, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem bsgsGiantProg_rotCount {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    rotCount (bsgsGiantProg A hn₁ m hm) = m := by
  induction m with
  | zero => exact bsgsInnerProg_rotCount n₁ A ⟨0, hm⟩ _ _
  | succ m ih =>
    simp [bsgsGiantProg, bsgsInnerProg_rotCount, ih (by omega)]

private theorem bsgsGiantProg_ptMulCount {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    ptMulCount (bsgsGiantProg A hn₁ m hm) = (m + 1) * n₁ := by
  induction m with
  | zero =>
    simp [bsgsGiantProg, bsgsInnerProg_ptMulCount, Nat.sub_add_cancel hn₁]
  | succ m ih =>
    simp only [bsgsGiantProg, ptMulCount_append, bsgsInnerProg_ptMulCount, ptMulCount_cons_rot,
      ptMulCount_cons_add, ptMulCount_nil, ih (by omega), Nat.sub_add_cancel hn₁]
    ring

private theorem bsgsGiantProg_ctMulCount {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    ctMulCount (bsgsGiantProg A hn₁ m hm) = 0 := by
  induction m with
  | zero => exact bsgsInnerProg_ctMulCount n₁ A ⟨0, hm⟩ _ _
  | succ m ih =>
    simp [bsgsGiantProg, bsgsInnerProg_ctMulCount, ih (by omega)]

private theorem bsgsGiantProg_rotKeys {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    rotKeys (bsgsGiantProg A hn₁ m hm) =
      (Finset.range m).image (fun k ↦ (((k + 1) * n₁ : ℕ) : ℤ)) := by
  induction m with
  | zero => simp [bsgsGiantProg, bsgsInnerProg_rotKeys]
  | succ m ih =>
    simp only [bsgsGiantProg, rotKeys_append, bsgsInnerProg_rotKeys, Finset.union_empty,
      ih (by omega), rotKeys_cons_rot, rotKeys_cons_add, rotKeys_nil, Finset.range_add_one,
      Finset.image_insert]
    have hlt : (m + 1) * n₁ < n₁ * n₂ := by
      rw [Nat.mul_comm n₁ n₂]
      exact Nat.mul_lt_mul_of_pos_right hm hn₁
    have hmod : (((m + 1) * n₁ : ℕ) : ℤ) % ((n₁ * n₂ : ℕ) : ℤ) = (((m + 1) * n₁ : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)
    rw [hmod, Finset.union_comm, Finset.insert_union, Finset.empty_union]

private theorem simdProgWF_bsgsGiantProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    SimdProgWF n₁ (bsgsGiantProg A hn₁ m hm) := by
  induction m with
  | zero => exact simdProgWF_bsgsInnerProg (le_refl n₁) A ⟨0, hm⟩ _ _
  | succ m ih =>
    simp only [bsgsGiantProg]
    rw [simdProgWF_append, simdProgWF_append]
    have hpos := bsgsGiantProg_pos A hn₁ m (by omega)
    have hinner_len : 0 < (bsgsInnerProg (n₁ + (bsgsGiantProg A hn₁ m (by omega)).length)
        A ⟨m + 1, hm⟩ (n₁ - 1) (Nat.sub_lt hn₁ Nat.one_pos)).length := by
      rw [bsgsInnerProg_length]
      omega
    refine ⟨⟨ih (by omega), simdProgWF_bsgsInnerProg (by omega) A ⟨m + 1, hm⟩ _ _⟩, ?_⟩
    rw [List.length_append]
    exact SimdProgWF.cons_rot (by omega)
      (SimdProgWF.cons_add (by omega) (by omega) (simdProgWF_nil _))

private theorem execFrom_bsgsGiantProg {n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (inputs : Fin 1 → Fin (n₁ * n₂) → R)
    (regs : ℕ → Fin (n₁ * n₂) → R)
    (hbaby : ∀ j < n₁, regs j = cyclicRot (inputs 0) (j : ℤ))
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    execFrom inputs n₁ regs (bsgsGiantProg A hn₁ m hm)
      (n₁ + (bsgsGiantProg A hn₁ m hm).length - 1) =
      ∑ k : Fin (m + 1),
        cyclicRot (∑ j : Fin n₁, bsgsDiag A ⟨k.val, by omega⟩ j * cyclicRot (inputs 0) (j.val : ℤ))
          ((k.val * n₁ : ℕ) : ℤ) := by
  induction m with
  | zero =>
    simp only [bsgsGiantProg]
    rw [Fin.sum_univ_one, execFrom_bsgsInnerProg inputs (le_refl n₁) regs hbaby A ⟨0, hm⟩]
    simp only [Fin.val_zero, Nat.zero_mul, Nat.cast_zero, cyclicRot_zero]
    let e : Fin (n₁ - 1 + 1) ≃ Fin n₁ := finCongr (Nat.sub_add_cancel hn₁)
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  | succ m ih =>
    simp only [bsgsGiantProg]
    set prev := bsgsGiantProg A hn₁ m (by omega)
    set base := n₁ + prev.length
    set inner := bsgsInnerProg base A ⟨m + 1, hm⟩ (n₁ - 1) (Nat.sub_lt hn₁ Nat.one_pos)
    have hpos_p : 0 < prev.length := bsgsGiantProg_pos A hn₁ m (by omega)
    have hpos_i : 0 < inner.length := by
      simp only [inner, bsgsInnerProg_length]
      omega
    have hlen : n₁ + (prev ++ inner ++
        [SimdInst.rot (((m + 1) * n₁ : ℕ) : ℤ) (base + inner.length - 1),
         SimdInst.add (base - 1) (base + inner.length)]).length - 1 = base + inner.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, base]
      omega
    rw [hlen, execFrom_append, execFrom_append]
    set r₁ := execFrom inputs n₁ regs prev
    have hr₁_baby : ∀ j < n₁, r₁ j = cyclicRot (inputs 0) (j : ℤ) := by
      intro j hj
      dsimp only [r₁]
      rw [execFrom_eq_of_lt inputs n₁ regs prev hj, hbaby j hj]
    have hr₁_prev : r₁ (base - 1) =
        ∑ k : Fin (m + 1),
          cyclicRot (∑ j : Fin n₁,
            bsgsDiag A ⟨k.val, by omega⟩ j * cyclicRot (inputs 0) (j.val : ℤ))
            ((k.val * n₁ : ℕ) : ℤ) :=
      ih (by omega)
    have hmid_len : n₁ + (prev ++ inner).length = base + inner.length := by
      simp only [List.length_append, base]
      omega
    rw [hmid_len]
    set r₂ := execFrom inputs base r₁ inner
    have hr₂_prev : r₂ (base - 1) = r₁ (base - 1) := by
      dsimp only [r₂]
      exact execFrom_eq_of_lt inputs base r₁ inner (by omega)
    have hr₂_cur : r₂ (base + inner.length - 1) =
        ∑ j : Fin n₁, bsgsDiag A ⟨m + 1, hm⟩ j * cyclicRot (inputs 0) (j.val : ℤ) := by
      have h := execFrom_bsgsInnerProg inputs (Nat.le_add_right n₁ prev.length) r₁ hr₁_baby
        A ⟨m + 1, hm⟩ (n₁ - 1) (Nat.sub_lt hn₁ Nat.one_pos)
      dsimp only [r₂, inner, base]
      rw [h]
      let e : Fin (n₁ - 1 + 1) ≃ Fin n₁ := finCongr (Nat.sub_add_cancel hn₁)
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    simp only [execFrom_cons, execFrom_nil, execInst_rot, execInst_add]
    have hne : base - 1 ≠ base + inner.length := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self,
      hr₂_prev, hr₂_cur, hr₁_prev]
    symm
    rw [Fin.sum_univ_castSucc]
    rfl

private theorem depthFrom_bsgsGiantProg {n₁ n₂ : ℕ} {R : Type*}
    (depths : ℕ → ℕ) (hbaby : ∀ j < n₁, depths j = 0)
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (m : ℕ) (hm : m < n₂) :
    depthFrom n₁ depths (bsgsGiantProg A hn₁ m hm)
      (n₁ + (bsgsGiantProg A hn₁ m hm).length - 1) = 1 := by
  induction m with
  | zero =>
    exact depthFrom_bsgsInnerProg (le_refl n₁) depths hbaby A ⟨0, hm⟩ _ _
  | succ m ih =>
    simp only [bsgsGiantProg]
    set prev := bsgsGiantProg A hn₁ m (by omega)
    set base := n₁ + prev.length
    set inner := bsgsInnerProg base A ⟨m + 1, hm⟩ (n₁ - 1) (Nat.sub_lt hn₁ Nat.one_pos)
    have hpos_p : 0 < prev.length := bsgsGiantProg_pos A hn₁ m (by omega)
    have hpos_i : 0 < inner.length := by
      simp only [inner, bsgsInnerProg_length]
      omega
    have hlen : n₁ + (prev ++ inner ++
        [SimdInst.rot (((m + 1) * n₁ : ℕ) : ℤ) (base + inner.length - 1),
         SimdInst.add (base - 1) (base + inner.length)]).length - 1 = base + inner.length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, base]
      omega
    rw [hlen, depthFrom_append, depthFrom_append]
    set d₁ := depthFrom n₁ depths prev
    have hd₁_baby : ∀ j < n₁, d₁ j = 0 := by
      intro j hj
      dsimp only [d₁]
      rw [depthFrom_eq_of_lt n₁ depths prev hj, hbaby j hj]
    have hd₁_prev : d₁ (base - 1) = 1 := ih (by omega)
    have hmid_len : n₁ + (prev ++ inner).length = base + inner.length := by
      simp only [List.length_append, base]
      omega
    rw [hmid_len]
    set d₂ := depthFrom base d₁ inner
    have hd₂_prev : d₂ (base - 1) = 1 := by
      dsimp only [d₂]
      rw [depthFrom_eq_of_lt base d₁ inner (by omega), hd₁_prev]
    have hd₂_cur : d₂ (base + inner.length - 1) = 1 :=
      depthFrom_bsgsInnerProg (by omega) d₁ hd₁_baby A ⟨m + 1, hm⟩ _ _
    simp only [depthFrom_cons, depthFrom_nil, depthInst_rot, depthInst_add]
    have hne : base - 1 ≠ base + inner.length := by omega
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self,
      hd₂_prev, hd₂_cur, max_self]

/-- `bsgsProg` is well-formed. -/
theorem simdProgWF_bsgsProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    SimdProgWF 0 (bsgsProg A hn₁ hn₂) := by
  unfold bsgsProg
  rw [simdProgWF_append, simdProgWF_append]
  refine ⟨⟨SimdProgWF.cons_input (simdProgWF_nil _), simdProgWF_bsgsBabyProg (n₁ - 1)⟩, ?_⟩
  simp only [List.length_append, List.length_singleton, bsgsBabyProg_length, Nat.zero_add]
  rw [Nat.add_comm 1 (n₁ - 1), Nat.sub_add_cancel hn₁]
  exact simdProgWF_bsgsGiantProg A hn₁ _ _

/-- Exact semantic correctness of the compiled BSGS CKKS program (`main.tex:287, 326`):
evaluating `bsgsProg A` on input `x` computes `A *ᵥ x`. -/
theorem evalProg_bsgsProg {n₁ n₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (x : Fin (n₁ * n₂) → R) :
    evalProg ![x] (bsgsProg A hn₁ hn₂) = A *ᵥ x := by
  rw [evalProg_eq_execFrom]
  unfold bsgsProg
  rw [execFrom_append, execFrom_append]
  simp only [List.length_append, List.length_singleton, bsgsBabyProg_length, Nat.zero_add]
  have h1 : 1 + (n₁ - 1) = n₁ := by omega
  rw [h1]
  have hreg0 : execFrom ![x] 0 (fun _ ↦ 0) [SimdInst.input 0] 0 =
      (![x] : Fin 1 → Fin (n₁ * n₂) → R) 0 := by
    simp
  have hbaby : ∀ j < n₁,
      execFrom ![x] 1 (execFrom ![x] 0 (fun _ ↦ 0) [SimdInst.input 0]) (bsgsBabyProg (n₁ - 1)) j =
        cyclicRot ((![x] : Fin 1 → Fin (n₁ * n₂) → R) 0) (j : ℤ) := by
    intro j hj
    exact execFrom_bsgsBabyProg ![x] _ hreg0 (n₁ - 1) j (by omega)
  rw [execFrom_bsgsGiantProg ![x] _ hbaby A hn₁]
  rw [← bsgsMulVec_eq_mulVec]
  unfold bsgsMulVec
  let e : Fin (n₂ - 1 + 1) ≃ Fin n₂ := finCongr (Nat.sub_add_cancel hn₂)
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Exact rotation count of the compiled BSGS CKKS program (`main.tex:287, 326`):
`(n₁ - 1) + (n₂ - 1)` rotations (baby steps + giant steps). -/
theorem rotCount_bsgsProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    rotCount (bsgsProg A hn₁ hn₂) = (n₁ - 1) + (n₂ - 1) := by
  unfold bsgsProg
  rw [rotCount_append, rotCount_append, bsgsBabyProg_rotCount, bsgsGiantProg_rotCount]
  simp

/-- Exact distinct rotation-key count of BSGS (`main.tex:287, 326`):
`(n₁ - 1) + (n₂ - 1)` distinct keys (`O(√n)` when `n₁ = n₂ = √n`). -/
theorem rotKeys_bsgsProg_card {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (rotKeys (bsgsProg A hn₁ hn₂)).card = (n₁ - 1) + (n₂ - 1) := by
  unfold bsgsProg
  have hlt : n₁ - 1 < n₁ * n₂ := by
    have hle : n₁ ≤ n₁ * n₂ := Nat.le_mul_of_pos_right n₁ hn₂
    omega
  rw [rotKeys_append, rotKeys_append, bsgsBabyProg_rotKeys (n₁ - 1) hlt, bsgsGiantProg_rotKeys]
  simp only [rotKeys_cons_input, rotKeys_nil, Finset.empty_union]
  have hdisj : Disjoint
      ((Finset.range (n₁ - 1)).image (fun j ↦ ((j + 1 : ℕ) : ℤ)))
      ((Finset.range (n₂ - 1)).image (fun k ↦ (((k + 1) * n₁ : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨j, hj, rfl⟩
    rcases hx2 with ⟨k, _, heq⟩
    rw [Finset.mem_range] at hj
    have hnat : (k + 1) * n₁ = j + 1 := Int.ofNat.inj heq
    have hge : n₁ ≤ (k + 1) * n₁ := Nat.le_mul_of_pos_left n₁ (Nat.succ_pos k)
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hinj1 : Function.Injective (fun j : ℕ ↦ ((j + 1 : ℕ) : ℤ)) := by
    intro a b h
    have hnat : a + 1 = b + 1 := Int.ofNat.inj h
    omega
  have hinj2 : Function.Injective (fun k : ℕ ↦ (((k + 1) * n₁ : ℕ) : ℤ)) := by
    intro a b h
    have hnat : (a + 1) * n₁ = (b + 1) * n₁ := Int.ofNat.inj h
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hn₁ hnat)
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_range, Finset.card_range]

/-- Exact PT-CT multiplication count of BSGS: `n₁ * n₂ = n`. -/
theorem ptMulCount_bsgsProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    ptMulCount (bsgsProg A hn₁ hn₂) = n₁ * n₂ := by
  unfold bsgsProg
  rw [ptMulCount_append, ptMulCount_append, bsgsBabyProg_ptMulCount, bsgsGiantProg_ptMulCount]
  simp [Nat.sub_add_cancel hn₂, Nat.mul_comm]

/-- BSGS uses zero CT-CT multiplications. -/
theorem ctMulCount_bsgsProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    ctMulCount (bsgsProg A hn₁ hn₂) = 0 := by
  unfold bsgsProg
  rw [ctMulCount_append, ctMulCount_append, bsgsBabyProg_ctMulCount, bsgsGiantProg_ctMulCount]
  simp

/-- Exact multiplicative depth of BSGS (`main.tex:287`): consumes `1` multiplicative level. -/
theorem multDepth_bsgsProg {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    multDepth (bsgsProg A hn₁ hn₂) = 1 := by
  rw [multDepth_eq_depthFrom]
  unfold bsgsProg
  rw [depthFrom_append, depthFrom_append]
  simp only [List.length_append, List.length_singleton, bsgsBabyProg_length, Nat.zero_add]
  have h1 : 1 + (n₁ - 1) = n₁ := by omega
  rw [h1]
  have hd0 : depthFrom 0 (fun _ ↦ 0) ([SimdInst.input 0] : SimdProg R (n₁ * n₂) 1) 0 = 0 := by
    simp
  have hbaby : ∀ j < n₁,
      depthFrom 1
        (depthFrom 0 (fun _ ↦ 0) ([SimdInst.input 0] : SimdProg R (n₁ * n₂) 1))
        (bsgsBabyProg (n := n₁ * n₂) (R := R) (n₁ - 1)) j = 0 := by
    intro j hj
    exact depthFrom_bsgsBabyProg _ hd0 (n₁ - 1) j (by omega)
  exact depthFrom_bsgsGiantProg _ hbaby A hn₁ _ _

/-! ### Section 3.3: Complexity Optimality and Comparison of Row, Halevi–Shoup, and BSGS -/

/-- When `n = m^2` (`n₁ = n₂ = m ≥ 1`), BSGS uses `2m - 2 = 2√n - 2` rotations and rotation keys
(`main.tex:287, 326`). -/
theorem bsgs_square_rotCount {m : ℕ} {R : Type*}
    (A : Matrix (Fin (m * m)) (Fin (m * m)) R) (hm : 0 < m) :
    rotCount (bsgsProg A hm hm) = 2 * m - 2 := by
  rw [rotCount_bsgsProg]
  omega

/-- AM-GM lower bound showing `n₁ = n₂ = √n` minimizes the BSGS rotation count `n₁ + n₂ - 2`
over all factorizations `n₁ * n₂ = n` (`main.tex:326`). -/
theorem bsgs_amgm_lower_bound (n₁ n₂ : ℕ) :
    4 * (n₁ * n₂) ≤ (n₁ + n₂) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((n₁ : ℤ) - (n₂ : ℤ))]

/-- BSGS strictly reduces rotations compared to Halevi–Shoup whenever `n₁ ≥ 2` and `n₂ ≥ 2`
(`main.tex:326`). -/
theorem bsgs_rotCount_lt_haleviShoup {n₁ n₂ : ℕ} {R : Type*}
    (A : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    rotCount (bsgsProg A (by omega) (by omega)) <
      rotCount (haleviShoupProg A (Nat.mul_pos (by omega) (by omega))) := by
  rw [rotCount_bsgsProg, rotCount_haleviShoupProg]
  have h : (n₁ - 1) * (n₂ - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have hexp : n₁ * n₂ = (n₁ - 1) * (n₂ - 1) + (n₁ - 1) + (n₂ - 1) + 1 := by
    zify [show 1 ≤ n₁ by omega, show 1 ≤ n₂ by omega]
    ring
  omega

/-- BSGS strictly reduces rotations compared to the row method for every power-of-two dimension
`n = 2^k` with `k ≥ 1`, using balanced factors `n₁ = 2^(k/2)` and `n₂ = 2^(k - k/2)`
(`main.tex:287, 328-333`). -/
theorem bsgs_rotCount_lt_row (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (k / 2) - 1) + (2 ^ (k - k / 2) - 1) < 2 ^ k * k := by
  have ha : 0 < 2 ^ (k / 2) := Nat.two_pow_pos _
  have hb : 0 < 2 ^ (k - k / 2) := Nat.two_pow_pos _
  have hprod : 2 ^ (k / 2) * 2 ^ (k - k / 2) = 2 ^ k := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]
  have hle : 2 ^ (k / 2) + 2 ^ (k - k / 2) ≤ 2 ^ (k / 2) * 2 ^ (k - k / 2) + 1 := by
    have hnonneg : (2 ^ (k / 2) - 1) * (2 ^ (k - k / 2) - 1) ≥ 0 := Nat.zero_le _
    zify [ha, hb] at hnonneg ⊢
    nlinarith
  have hk1 : 2 ^ k ≤ 2 ^ k * k := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- BSGS strictly reduces multiplicative level consumption compared to the row method (`1 < 2`,
`main.tex:287, 318`). -/
theorem bsgs_multDepth_lt_row {m k : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin (m * m)) (Fin (m * m)) R) (hm : 0 < m)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :
    multDepth (bsgsProg A hm hm) < multDepth (rowMethodProg B) := by
  rw [multDepth_bsgsProg, multDepth_rowMethodProg]
  omega

end Papers.arxiv_2512_11135
