module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00664.CirculantAction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

/-!
# Cost-Instrumented Evaluation Algorithms and Complexity Bounds

Concrete cost-instrumented evaluation algorithms for Sections 3.1–3.2 of `arXiv:2505.00664v4`
over any semiring `R`, under standard Lean axioms:
- Theorem 28 (`\label{thm:setup}`, L621): `evalTupleDenseCosted`, `setup_cost_dense_isBigO`.
- Corollary 29 (L629): `evalTupleSparseCosted`, `evalTupleSparse_of_poly`,
  `setup_cost_sparse_isBigO`.
- Theorem 30 (`\label{thm:postsetup}`, L639): `evalCirculantExpCosted`, `postSetup_cost_isBigO`.
-/

public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators Asymptotics

section CostPrimitives

/-- Exact matrix-level operation counts for an algorithm over `m × m` matrices. -/
@[ext] structure MatCost where
  /-- Number of `m × m` matrix multiplications. -/
  matMuls : ℕ
  /-- Number of scalar-by-matrix multiplications. -/
  scalarMatMuls : ℕ
  /-- Number of `m × m` matrix additions. -/
  matAdds : ℕ
  deriving DecidableEq, Repr

/-- Zero operation cost. -/
@[expose] def MatCost.zero : MatCost := ⟨0, 0, 0⟩
/-- The zero cost has zero matrix multiplications. -/
@[simp] theorem MatCost.zero_matMuls : MatCost.zero.matMuls = 0 := rfl
/-- The zero cost has zero scalar-by-matrix multiplications. -/
@[simp] theorem MatCost.zero_scalarMatMuls : MatCost.zero.scalarMatMuls = 0 := rfl
/-- The zero cost has zero matrix additions. -/
@[simp] theorem MatCost.zero_matAdds : MatCost.zero.matAdds = 0 := rfl

/-- Componentwise addition of matrix operation counts. -/
@[expose] def MatCost.add (c₁ c₂ : MatCost) : MatCost :=
  ⟨c₁.matMuls + c₂.matMuls, c₁.scalarMatMuls + c₂.scalarMatMuls, c₁.matAdds + c₂.matAdds⟩
/-- Matrix multiplication count of `MatCost.add`. -/
@[simp] theorem MatCost.add_matMuls (c₁ c₂ : MatCost) :
    (c₁.add c₂).matMuls = c₁.matMuls + c₂.matMuls := rfl
/-- Scalar-by-matrix multiplication count of `MatCost.add`. -/
@[simp] theorem MatCost.add_scalarMatMuls (c₁ c₂ : MatCost) :
    (c₁.add c₂).scalarMatMuls = c₁.scalarMatMuls + c₂.scalarMatMuls := rfl
/-- Matrix addition count of `MatCost.add`. -/
@[simp] theorem MatCost.add_matAdds (c₁ c₂ : MatCost) :
    (c₁.add c₂).matAdds = c₁.matAdds + c₂.matAdds := rfl

/-- Total number of semiring operations in `R` for `m × m` matrices. -/
@[expose] def MatCost.ringOps (c : MatCost) (m : ℕ) : ℕ :=
  c.matMuls * (m ^ 3 + m ^ 2 * (m - 1)) + c.scalarMatMuls * m ^ 2 + c.matAdds * m ^ 2

private lemma mul_sub_one_add_cube_le (m : ℕ) : m ^ 3 + m ^ 2 * (m - 1) ≤ 2 * m ^ 3 := by
  have : m ^ 2 * (m - 1) ≤ m ^ 3 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.sub_le m 1)
  omega

/-- Upper bound on semiring operations in terms of `matMuls`, `scalarMatMuls`, and `matAdds`. -/
theorem MatCost.ringOps_le (c : MatCost) (m : ℕ) :
    c.ringOps m ≤ c.matMuls * (2 * m ^ 3) + (c.scalarMatMuls + c.matAdds) * m ^ 2 := by
  have h1 := Nat.mul_le_mul_left c.matMuls (mul_sub_one_add_cube_le m)
  rw [MatCost.ringOps]; nlinarith

/-- A value of type `α` paired with its exact `MatCost` execution cost. -/
structure Costed (α : Type*) where
  /-- Output value of the computation. -/
  val : α
  /-- Matrix operation cost incurred while producing `val`. -/
  cost : MatCost

/-- Instrumented `m × m` matrix multiplication. -/
@[expose] def matMulCosted {R : Type*} [Semiring R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) : Costed (Matrix (Fin m) (Fin m) R) := ⟨A * B, ⟨1, 0, 0⟩⟩
/-- Instrumented scalar-by-matrix multiplication. -/
@[expose] def scalarMatMulCosted {R : Type*} [Semiring R] {m : ℕ}
    (c : R) (A : Matrix (Fin m) (Fin m) R) : Costed (Matrix (Fin m) (Fin m) R) :=
  ⟨Matrix.scalar (Fin m) c * A, ⟨0, 1, 0⟩⟩
/-- Instrumented `m × m` matrix addition. -/
@[expose] def matAddCosted {R : Type*} [Semiring R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) : Costed (Matrix (Fin m) (Fin m) R) := ⟨A + B, ⟨0, 0, 1⟩⟩

/-- Cost-instrumented product of a list of matrices using `l.length - 1` matrix multiplications. -/
def listProdCosted {R : Type*} [Semiring R] {m : ℕ} :
    List (Matrix (Fin m) (Fin m) R) → Costed (Matrix (Fin m) (Fin m) R)
  | [] => ⟨1, MatCost.zero⟩
  | [a] => ⟨a, MatCost.zero⟩
  | a :: b :: t =>
    let r := listProdCosted (b :: t); let p := matMulCosted a r.val; ⟨p.val, r.cost.add p.cost⟩
/-- `listProdCosted l` evaluates to `l.prod`. -/
theorem listProdCosted_val {R : Type*} [Semiring R] {m : ℕ}
    (l : List (Matrix (Fin m) (Fin m) R)) : (listProdCosted l).val = l.prod := by
  fun_induction listProdCosted l <;>
    first | (simp; done) | (dsimp +zetaDelta only; simp [matMulCosted, List.prod_cons, *])
/-- `listProdCosted l` uses `l.length - 1` matrix multiplications and no other operations. -/
theorem listProdCosted_cost {R : Type*} [Semiring R] {m : ℕ}
    (l : List (Matrix (Fin m) (Fin m) R)) : (listProdCosted l).cost = ⟨l.length - 1, 0, 0⟩ := by
  fun_induction listProdCosted l <;>
    first | rfl | (dsimp +zetaDelta only; ext <;> simp [matMulCosted, *])

/-- Cost-instrumented sum of a list of matrices using `l.length - 1` matrix additions. -/
def listSumCosted {R : Type*} [Semiring R] {m : ℕ} :
    List (Matrix (Fin m) (Fin m) R) → Costed (Matrix (Fin m) (Fin m) R)
  | [] => ⟨0, MatCost.zero⟩
  | [a] => ⟨a, MatCost.zero⟩
  | a :: b :: t =>
    let r := listSumCosted (b :: t); let s := matAddCosted a r.val; ⟨s.val, r.cost.add s.cost⟩
/-- `listSumCosted l` evaluates to `l.sum`. -/
theorem listSumCosted_val {R : Type*} [Semiring R] {m : ℕ}
    (l : List (Matrix (Fin m) (Fin m) R)) : (listSumCosted l).val = l.sum := by
  fun_induction listSumCosted l <;>
    first | (simp; done) | (dsimp +zetaDelta only; simp [matAddCosted, List.sum_cons, *])
/-- `listSumCosted l` uses `l.length - 1` matrix additions and no other operations. -/
theorem listSumCosted_cost {R : Type*} [Semiring R] {m : ℕ}
    (l : List (Matrix (Fin m) (Fin m) R)) : (listSumCosted l).cost = ⟨0, 0, l.length - 1⟩ := by
  fun_induction listSumCosted l <;>
    first | rfl | (dsimp +zetaDelta only; ext <;> simp [matAddCosted, *])

private def sumMatCosts : List MatCost → MatCost
  | [] => MatCost.zero
  | c :: cs => c.add (sumMatCosts cs)
private lemma sumMatCosts_eq {α : Type*} (l : List α) (f : α → MatCost) (M S A : ℕ)
    (hf : ∀ x ∈ l, f x = ⟨M, S, A⟩) :
    sumMatCosts (l.map f) = ⟨l.length * M, l.length * S, l.length * A⟩ := by
  induction l with
  | nil => simp [sumMatCosts]; rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumMatCosts, hf x (by simp),
      ih fun y hy ↦ hf y (by simp [hy]), List.length_cons, Nat.succ_mul]
    ext <;> simp [Nat.add_comm]
private lemma sumMatCosts_le {α : Type*} (l : List α) (f : α → MatCost) (M S A : ℕ)
    (hf : ∀ x ∈ l, (f x).matMuls ≤ M ∧ (f x).scalarMatMuls ≤ S ∧ (f x).matAdds ≤ A) :
    (sumMatCosts (l.map f)).matMuls ≤ l.length * M ∧
      (sumMatCosts (l.map f)).scalarMatMuls ≤ l.length * S ∧
      (sumMatCosts (l.map f)).matAdds ≤ l.length * A := by
  induction l with
  | nil => simp [sumMatCosts]
  | cons x xs ih =>
    have hx := hf x (by simp); have hxs := ih fun y hy ↦ hf y (by simp [hy])
    simp only [List.map_cons, sumMatCosts, MatCost.add_matMuls, MatCost.add_scalarMatMuls,
      MatCost.add_matAdds, List.length_cons, Nat.succ_mul]; omega
private lemma isBigO_nat_of_eventually_le {α : Type*} [Preorder α] [IsDirectedOrder α] [Nonempty α]
    {f g : α → ℕ} (C : ℕ) (a₀ : α) (h : ∀ x, a₀ ≤ x → f x ≤ C * g x) :
    (fun x ↦ (f x : ℝ)) =O[Filter.atTop] (fun x ↦ (g x : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, Filter.eventually_atTop.mpr ⟨a₀, fun x hx ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h x hx

end CostPrimitives

section Theorem28DenseSetup

/-- Compute `M ^ 0, M ^ 1, ..., M ^ h` sequentially using `h - 1` matrix multiplications. -/
def matPowersCosted {R : Type*} [Semiring R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    (h : ℕ) → Costed (Fin (h + 1) → Matrix (Fin m) (Fin m) R)
  | 0 => ⟨![1], MatCost.zero⟩
  | 1 => ⟨![1, M], MatCost.zero⟩
  | h + 2 =>
    let p := matPowersCosted M (h + 1); let nxt := matMulCosted (p.val (Fin.last (h + 1))) M
    ⟨Fin.snoc p.val nxt.val, p.cost.add nxt.cost⟩
/-- Entry `t` of `matPowersCosted M h` equals `M ^ t.1`. -/
theorem matPowersCosted_val {R : Type*} [Semiring R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    ∀ (h : ℕ) (t : Fin (h + 1)), (matPowersCosted M h).val t = M ^ t.1
  | 0, t => by fin_cases t; simp [matPowersCosted]
  | 1, t => by fin_cases t <;> simp [matPowersCosted]
  | h + 2, t => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp only [matPowersCosted, matMulCosted, Fin.snoc_last, Fin.val_last]
      rw [matPowersCosted_val M (h + 1) (Fin.last (h + 1)), Fin.val_last, ← pow_succ]
    · simpa [matPowersCosted, Fin.snoc_castSucc] using matPowersCosted_val M (h + 1) i
/-- `matPowersCosted M h` uses `h - 1` matrix multiplications and no other operations. -/
theorem matPowersCosted_cost {R : Type*} [Semiring R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    ∀ h : ℕ, (matPowersCosted M h).cost = ⟨h - 1, 0, 0⟩
  | 0 | 1 => rfl
  | h + 2 => by
    have ih := matPowersCosted_cost M (h + 1); ext <;> simp [matPowersCosted, matMulCosted, ih]

/-- Evaluate `p ∈ C_R[x]` from precomputed powers `M ^ 0, ..., M ^ h`. -/
def evalPolyFromPowersCosted {R : Type*} [Semiring R] {m h : ℕ}
    (powers : Fin (h + 1) → Matrix (Fin m) (Fin m) R)
    (p : Polynomial (Subsemiring.center R)) : Costed (Matrix (Fin m) (Fin m) R) :=
  let terms := (List.finRange (h + 1)).map fun t ↦ scalarMatMulCosted (p.coeff t.1).1 (powers t)
  let sumRes := listSumCosted (terms.map Costed.val)
  ⟨sumRes.val, (sumMatCosts (terms.map Costed.cost)).add sumRes.cost⟩
private lemma evalPolyFromPowersCosted_val {R : Type*} [Semiring R] {m h : ℕ}
    {M : Matrix (Fin m) (Fin m) R} {powers : Fin (h + 1) → Matrix (Fin m) (Fin m) R}
    (hpows : ∀ t, powers t = M ^ t.1) {p : Polynomial (Subsemiring.center R)}
    (hp : p.natDegree ≤ h) : (evalPolyFromPowersCosted powers p).val = centerPolyEval M p := by
  rw [evalPolyFromPowersCosted, listSumCosted_val, centerPolyEval_eq_sum_range M p hp]
  simp only [List.map_map, Function.comp_def, scalarMatMulCosted]
  rw [← List.sum_toFinset _ (List.nodup_finRange (h + 1)), List.toFinset_finRange,
    ← Fin.sum_univ_eq_sum_range (fun t ↦ Matrix.scalar (Fin m) (p.coeff t).1 * M ^ t) (h + 1)]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [hpows t]
private lemma evalPolyFromPowersCosted_cost {R : Type*} [Semiring R] {m h : ℕ}
    (powers : Fin (h + 1) → Matrix (Fin m) (Fin m) R) (p : Polynomial (Subsemiring.center R)) :
    (evalPolyFromPowersCosted powers p).cost = ⟨0, h + 1, h⟩ := by
  have hs := sumMatCosts_eq (List.finRange (h + 1))
    (fun t ↦ (scalarMatMulCosted (p.coeff t.1).1 (powers t)).cost) 0 1 0 (fun _ _ ↦ rfl)
  simp only [evalPolyFromPowersCosted, List.map_map, Function.comp_def, listSumCosted_cost,
    List.length_map, List.length_finRange, Nat.add_sub_cancel]; rw [hs]; ext <;> simp

/-- Concrete dense setup evaluation: compute powers `M ^ 0, ..., M ^ h` once and evaluate each
`p j` (`j : Fin n`) from those shared powers. -/
def evalTupleDenseCosted {R : Type*} [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (h : ℕ) (p : Fin n → Polynomial (Subsemiring.center R)) :
    Costed (Fin n → Matrix (Fin m) (Fin m) R) :=
  let pows := matPowersCosted M h; let evals := fun j ↦ evalPolyFromPowersCosted pows.val (p j)
  ⟨fun j ↦ (evals j).val,
    pows.cost.add (sumMatCosts ((List.finRange n).map fun j ↦ (evals j).cost))⟩
/-- When every `p j` has degree at most `h`, `evalTupleDenseCosted` evaluates to
`centerPolyEval`. -/
theorem evalTupleDenseCosted_val {R : Type*} [Semiring R] {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) R} {h : ℕ} {p : Fin n → Polynomial (Subsemiring.center R)}
    (hp : ∀ j, (p j).natDegree ≤ h) (j : Fin n) :
    (evalTupleDenseCosted M h p).val j = centerPolyEval M (p j) :=
  evalPolyFromPowersCosted_val (matPowersCosted_val M h) (hp j)
/-- Exact matrix operation cost of `evalTupleDenseCosted M h p`. -/
theorem evalTupleDenseCosted_cost {R : Type*} [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (h : ℕ) (p : Fin n → Polynomial (Subsemiring.center R)) :
    (evalTupleDenseCosted M h p).cost = ⟨h - 1, n * (h + 1), n * h⟩ := by
  have hs := sumMatCosts_eq (List.finRange n)
    (fun j ↦ (evalPolyFromPowersCosted (matPowersCosted M h).val (p j)).cost) 0 (h + 1) h
    (fun j _ ↦ evalPolyFromPowersCosted_cost _ _)
  simp only [evalTupleDenseCosted, matPowersCosted_cost, hs]; ext <;> simp

/-- `evalTupleDenseCosted` uses `h - 1` matrix multiplications. -/
theorem evalTupleDenseCosted_matMuls {R : Type*} [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R)
    (h : ℕ) (p : Fin n → Polynomial (Subsemiring.center R)) :
    (evalTupleDenseCosted M h p).cost.matMuls = h - 1 := by rw [evalTupleDenseCosted_cost]
/-- Scalar-matrix multiplications and matrix additions in `evalTupleDenseCosted` total
`n * (2 * h + 1) * m ^ 2` operations in `R`. -/
theorem evalTupleDenseCosted_otherRingOps {R : Type*} [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (h : ℕ) (p : Fin n → Polynomial (Subsemiring.center R)) :
    (evalTupleDenseCosted M h p).cost.scalarMatMuls * m ^ 2 +
        (evalTupleDenseCosted M h p).cost.matAdds * m ^ 2 = n * (2 * h + 1) * m ^ 2 := by
  rw [evalTupleDenseCosted_cost]; ring

/-- Explicit bound: for `1 ≤ h`, `evalTupleDenseCosted` uses at most
`3 * (h * m ^ 3 + n * h * m ^ 2)` operations in `R`. -/
theorem setup_cost_dense_ringOps_le {R : Type*} [Semiring R] {m n h : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p : Fin n → Polynomial (Subsemiring.center R)) (hh : 1 ≤ h) :
    (evalTupleDenseCosted M h p).cost.ringOps m ≤ 3 * (h * m ^ 3 + n * h * m ^ 2) := by
  have h1 : (evalTupleDenseCosted M h p).cost.ringOps m ≤
      (h - 1) * (2 * m ^ 3) + (n * (h + 1) + n * h) * m ^ 2 := by
    simpa [evalTupleDenseCosted_cost] using (evalTupleDenseCosted M h p).cost.ringOps_le m
  have hmul : (h - 1) * (2 * m ^ 3) ≤ 2 * (h * m ^ 3) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le h 1)).trans_eq (by ring)
  have hadd : (n * (h + 1) + n * h) * m ^ 2 ≤ 3 * (n * h * m ^ 2) :=
    (Nat.mul_le_mul_right _ (by nlinarith : n * (h + 1) + n * h ≤ 3 * (n * h))).trans_eq (by ring)
  omega

/-- Exact ring-operation count of `evalTupleDenseCosted` as a function of `(n, h, m)`. -/
@[expose] noncomputable def denseSetupRingOps (n h m : ℕ) : ℕ :=
  (evalTupleDenseCosted (0 : Matrix (Fin m) (Fin m) ℕ) h (fun _ : Fin n ↦ 0)).cost.ringOps m
/-- The semiring operation count of `evalTupleDenseCosted M h p` equals
`denseSetupRingOps n h m`. -/
theorem evalTupleDenseCosted_ringOps_eq {R : Type*} [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (h : ℕ) (p : Fin n → Polynomial (Subsemiring.center R)) :
    (evalTupleDenseCosted M h p).cost.ringOps m = denseSetupRingOps n h m := by
  simp only [denseSetupRingOps, MatCost.ringOps, evalTupleDenseCosted_cost]

/-- Asymptotic bound: `denseSetupRingOps` is `O(h * m ^ 3 + n * h * m ^ 2)`. -/
theorem setup_cost_dense_isBigO :
    (fun q : ℕ × ℕ × ℕ ↦ (denseSetupRingOps q.1 q.2.1 q.2.2 : ℝ)) =O[Filter.atTop]
    (fun q : ℕ × ℕ × ℕ ↦ ((q.2.1 * q.2.2 ^ 3 + q.1 * q.2.1 * q.2.2 ^ 2 : ℕ) : ℝ)) :=
  isBigO_nat_of_eventually_le 3 (0, 1, 0) fun _ hq ↦
    setup_cost_dense_ringOps_le (0 : Matrix (Fin _) (Fin _) ℕ) (fun _ ↦ 0) hq.2.1

end Theorem28DenseSetup

section Corollary29SparseSetup

/-- Cost-instrumented binary exponentiation for `M ^ e`. -/
def matPowBinCosted {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : ℕ → Costed (Matrix (Fin m) (Fin m) R)
  | 0 => ⟨1, MatCost.zero⟩
  | 1 => ⟨M, MatCost.zero⟩
  | e + 2 =>
    let r := matPowBinCosted M ((e + 2) / 2); let s := matMulCosted r.val r.val
    if (e + 2) % 2 = 0 then ⟨s.val, r.cost.add s.cost⟩
    else let t := matMulCosted s.val M; ⟨t.val, (r.cost.add s.cost).add t.cost⟩
termination_by e => e
decreasing_by omega
/-- `matPowBinCosted M e` evaluates to `M ^ e`. -/
theorem matPowBinCosted_val {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (e : ℕ) : (matPowBinCosted M e).val = M ^ e := by
  fun_induction matPowBinCosted M e with
  | case1 | case2 => simp
  | case3 e r s _ ih =>
    dsimp only [s, r, matMulCosted]
    rw [ih, ← pow_add, (by omega : (e + 2) / 2 + (e + 2) / 2 = e + 2)]
  | case4 e r s _ t ih =>
    dsimp only [t, s, r, matMulCosted]
    rw [ih, ← pow_add, ← pow_succ, (by omega : (e + 2) / 2 + (e + 2) / 2 + 1 = e + 2)]
private lemma nat_log_two_div_two {e : ℕ} (he : 2 ≤ e) : Nat.log 2 (e / 2) + 1 = Nat.log 2 e := by
  have := Nat.log_pos (by decide : 1 < 2) he; have := Nat.log_div_base 2 e; omega
/-- `matPowBinCosted M e` uses at most `2 * Nat.log 2 e` matrix multiplications. -/
theorem matPowBinCosted_cost_matMuls_le {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (e : ℕ) :
    (matPowBinCosted M e).cost.matMuls ≤ 2 * Nat.log 2 e := by
  fun_induction matPowBinCosted M e with
  | case1 | case2 => simp
  | case3 e r s _ ih =>
    dsimp only [s, r]; have := nat_log_two_div_two (by omega : 2 ≤ e + 2)
    change _ ≤ 2 * Nat.log 2 (e + 2); simp only [MatCost.add_matMuls, matMulCosted]; omega
  | case4 e r s _ t ih =>
    dsimp only [t, s, r]; have := nat_log_two_div_two (by omega : 2 ≤ e + 2)
    change _ ≤ 2 * Nat.log 2 (e + 2); simp only [MatCost.add_matMuls, matMulCosted]; omega
private lemma matPowBinCosted_cost_aux {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (e : ℕ) :
    (matPowBinCosted M e).cost.scalarMatMuls = 0 ∧ (matPowBinCosted M e).cost.matAdds = 0 := by
  fun_induction matPowBinCosted M e with
  | case1 | case2 => exact ⟨rfl, rfl⟩
  | case3 _ r s _ ih => dsimp only [s, r, matMulCosted]; simpa using ih
  | case4 _ r s _ t ih => dsimp only [t, s, r, matMulCosted]; simpa using ih
/-- `matPowBinCosted M e` uses zero scalar-by-matrix multiplications. -/
theorem matPowBinCosted_cost_scalarMatMuls {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (e : ℕ) :
    (matPowBinCosted M e).cost.scalarMatMuls = 0 := (matPowBinCosted_cost_aux M e).1
/-- `matPowBinCosted M e` uses zero matrix additions. -/
theorem matPowBinCosted_cost_matAdds {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (e : ℕ) :
    (matPowBinCosted M e).cost.matAdds = 0 := (matPowBinCosted_cost_aux M e).2

/-- Evaluate a sparse `{0, 1}`-coefficient polynomial specified by exponent list `exps`. -/
def evalSparseListCosted {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (exps : List ℕ) : Costed (Matrix (Fin m) (Fin m) R) :=
  let pows := exps.map (matPowBinCosted M); let sumRes := listSumCosted (pows.map Costed.val)
  ⟨sumRes.val, (sumMatCosts (pows.map Costed.cost)).add sumRes.cost⟩

/-- Concrete sparse setup evaluation: evaluate `n` sparse `{0, 1}`-coefficient polynomials
specified by exponent lists `exps : Fin n → List ℕ`. -/
def evalTupleSparseCosted {R : Type*} [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (exps : Fin n → List ℕ) :
    Costed (Fin n → Matrix (Fin m) (Fin m) R) :=
  let evals := fun j ↦ evalSparseListCosted M (exps j)
  ⟨fun j ↦ (evals j).val, sumMatCosts ((List.finRange n).map fun j ↦ (evals j).cost)⟩

/-- Correctness of sparse evaluation: when `C(R) = {0, 1}` and `exps j` lists `(p j).support`
without duplicates, `evalTupleSparseCosted` computes `(centerPolyEval M (p j))_j`. -/
theorem evalTupleSparseCosted_val {R : Type*} [Semiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p : Fin n → Polynomial (Subsemiring.center R))
    (exps : Fin n → List ℕ) (hC : ∀ c ∈ Subsemiring.center R, c = 0 ∨ c = 1)
    (hexps : ∀ j, (exps j).Nodup ∧ ∀ d, d ∈ exps j ↔ d ∈ (p j).support) (j : Fin n) :
    (evalTupleSparseCosted M exps).val j = centerPolyEval M (p j) := by
  have hval : (evalTupleSparseCosted M exps).val j = ((exps j).map fun d ↦ M ^ d).sum := by
    simp only [evalTupleSparseCosted, evalSparseListCosted, listSumCosted_val,
      List.map_map, Function.comp_def, matPowBinCosted_val]
  rw [hval, ← List.sum_toFinset _ (hexps j).1, centerPolyEval_eq_sum]
  have hsupp : (exps j).toFinset = (p j).support := by ext d; simp [(hexps j).2 d]
  rw [hsupp]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rcases hC _ ((p j).coeff d).2 with h0 | h1
  · exact False.elim (Polynomial.mem_support_iff.mp hd (Subtype.ext h0))
  · simp [h1]

/-- Worst-case semiring-operation bound for sparse polynomial tuple evaluation. -/
@[expose] def sparseSetupRingOpsBound (n w h m : ℕ) : ℕ :=
  n * w * (2 * Nat.log 2 h) * (m ^ 3 + m ^ 2 * (m - 1)) + n * w * m ^ 2
/-- Bound on semiring operations used by `evalTupleSparseCosted` in terms of
`sparseSetupRingOpsBound`. -/
theorem evalTupleSparseCosted_ringOps_le_bound {R : Type*} [Semiring R] {m n w h : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (exps : Fin n → List ℕ)
    (hw : ∀ j, (exps j).length ≤ w) (hh : ∀ j, ∀ d ∈ exps j, d ≤ h) :
    (evalTupleSparseCosted M exps).cost.ringOps m ≤ sparseSetupRingOpsBound n w h m := by
  have hcomp : ∀ j, (evalSparseListCosted M (exps j)).cost.matMuls ≤ w * (2 * Nat.log 2 h) ∧
      (evalSparseListCosted M (exps j)).cost.scalarMatMuls ≤ 0 ∧
      (evalSparseListCosted M (exps j)).cost.matAdds ≤ w := fun j ↦ by
    have hpow := sumMatCosts_le (exps j) (fun d ↦ (matPowBinCosted M d).cost)
      (2 * Nat.log 2 h) 0 0 fun d hd ↦ ⟨(matPowBinCosted_cost_matMuls_le M d).trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (hh j d hd))),
        (matPowBinCosted_cost_scalarMatMuls M d).le, (matPowBinCosted_cost_matAdds M d).le⟩
    simp only [evalSparseListCosted, List.map_map, Function.comp_def, MatCost.add_matMuls,
      MatCost.add_scalarMatMuls, MatCost.add_matAdds, listSumCosted_cost, List.length_map]
    have := Nat.mul_le_mul_right (2 * Nat.log 2 h) (hw j); have := hw j; omega
  have htot := sumMatCosts_le (List.finRange n)
    (fun j ↦ (evalSparseListCosted M (exps j)).cost) (w * (2 * Nat.log 2 h)) 0 w (fun j _ ↦ hcomp j)
  simp only [List.length_finRange, mul_zero] at htot; rw [← Nat.mul_assoc] at htot
  simp only [evalTupleSparseCosted, MatCost.ringOps, Nat.eq_zero_of_le_zero htot.2.1,
    zero_mul, add_zero, sparseSetupRingOpsBound]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ htot.1) (Nat.mul_le_mul_right _ htot.2.2)
private lemma sparseSetupRingOpsBound_le {n w h m : ℕ} (hh : 2 ≤ h) (hm : 1 ≤ m) :
    sparseSetupRingOpsBound n w h m ≤ 5 * (n * w * Nat.log 2 h * m ^ 3) := by
  have hlog : 1 ≤ Nat.log 2 h := Nat.log_pos (by decide) hh
  have hm_pow : m ^ 2 ≤ m ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hm
  have ht1 : n * w * (2 * Nat.log 2 h) * (m ^ 3 + m ^ 2 * (m - 1)) ≤
      4 * (n * w * Nat.log 2 h * m ^ 3) :=
    (Nat.mul_le_mul_left _ (mul_sub_one_add_cube_le m)).trans_eq (by ring)
  have ht2 : n * w * m ^ 2 ≤ n * w * Nat.log 2 h * m ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog) hm_pow).trans_eq' (by ring)
  rw [sparseSetupRingOpsBound]; omega

/-- Explicit sparse bound: for `2 ≤ h` and `1 ≤ m`, `evalTupleSparseCosted` uses at most
`5 * (n * w * Nat.log 2 h * m ^ 3)` operations in `R`. -/
theorem evalTupleSparseCosted_ringOps_le {R : Type*} [Semiring R] {m n w h : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (exps : Fin n → List ℕ)
    (hw : ∀ j, (exps j).length ≤ w) (hh : ∀ j, ∀ d ∈ exps j, d ≤ h)
    (hh2 : 2 ≤ h) (hm1 : 1 ≤ m) :
    (evalTupleSparseCosted M exps).cost.ringOps m ≤ 5 * (n * w * Nat.log 2 h * m ^ 3) :=
  (evalTupleSparseCosted_ringOps_le_bound M exps hw hh).trans (sparseSetupRingOpsBound_le hh2 hm1)

/-- Sparse polynomial evaluation bridge: when `C(R) = {0, 1}` and each `p j` has at most `w`
nonzero terms and degree at most `h` (`2 ≤ h`, `1 ≤ m`), sparse evaluation computes
`(centerPolyEval M (p j))_j` within `5 * (n * w * Nat.log 2 h * m ^ 3)` operations in `R`. -/
theorem evalTupleSparse_of_poly {R : Type*} [Semiring R] {m n w h : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (p : Fin n → Polynomial (Subsemiring.center R))
    (hC : ∀ c ∈ Subsemiring.center R, c = 0 ∨ c = 1)
    (hw : ∀ j, (p j).support.card ≤ w) (hh : ∀ j, (p j).natDegree ≤ h)
    (hh2 : 2 ≤ h) (hm1 : 1 ≤ m) :
    ∃ exps : Fin n → List ℕ,
      (∀ j, (evalTupleSparseCosted M exps).val j = centerPolyEval M (p j)) ∧
      (evalTupleSparseCosted M exps).cost.ringOps m ≤ 5 * (n * w * Nat.log 2 h * m ^ 3) := by
  refine ⟨fun k ↦ (p k).support.toList, ?_, ?_⟩
  · exact fun j ↦ evalTupleSparseCosted_val M p (fun k ↦ (p k).support.toList) hC
      (fun k ↦ ⟨(p k).support.nodup_toList, fun d ↦ Finset.mem_toList (a := d)⟩) j
  · exact evalTupleSparseCosted_ringOps_le M (fun k ↦ (p k).support.toList)
      (fun k ↦ (Finset.length_toList (p k).support).le.trans (hw k))
      (fun k d hd ↦
        (Polynomial.le_natDegree_of_mem_supp d (Finset.mem_toList.mp hd)).trans (hh k))
      hh2 hm1

/-- Asymptotic sparse bound: `sparseSetupRingOpsBound` is `O(n * w * log₂ h * m ^ 3)`. -/
theorem setup_cost_sparse_isBigO :
    (fun q : ℕ × ℕ × ℕ × ℕ ↦ (sparseSetupRingOpsBound q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ))
      =O[Filter.atTop]
    (fun q : ℕ × ℕ × ℕ × ℕ ↦ ((q.1 * q.2.1 * Nat.log 2 q.2.2.1 * q.2.2.2 ^ 3 : ℕ) : ℝ)) :=
  isBigO_nat_of_eventually_le 5 (0, 0, 2, 1) fun _ hq ↦
    sparseSetupRingOpsBound_le hq.2.2.1 hq.2.2.2

end Corollary29SparseSetup

section Theorem30PostSetup

/-- Precompute the repeated-squaring table `X ^ (2 ^ 0), ..., X ^ (2 ^ L)` using `L` matrix
multiplications. -/
def sqTableCosted {R : Type*} [Semiring R] {m : ℕ} (X : Matrix (Fin m) (Fin m) R) :
    (L : ℕ) → Costed (Fin (L + 1) → Matrix (Fin m) (Fin m) R)
  | 0 => ⟨![X], MatCost.zero⟩
  | L + 1 =>
    let p := sqTableCosted X L; let sq := matMulCosted (p.val (Fin.last L)) (p.val (Fin.last L))
    ⟨Fin.snoc p.val sq.val, p.cost.add sq.cost⟩
/-- Entry `t` of `sqTableCosted X L` equals `X ^ (2 ^ t.1)`. -/
theorem sqTableCosted_val {R : Type*} [Semiring R] {m : ℕ} (X : Matrix (Fin m) (Fin m) R) :
    ∀ (L : ℕ) (t : Fin (L + 1)), (sqTableCosted X L).val t = X ^ (2 ^ t.1)
  | 0, t => by fin_cases t; simp [sqTableCosted]
  | L + 1, t => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp only [sqTableCosted, matMulCosted, Fin.snoc_last, Fin.val_last]
      rw [sqTableCosted_val X L (Fin.last L), Fin.val_last, ← pow_add]; congr 1; ring
    · simpa [sqTableCosted, Fin.snoc_castSucc] using sqTableCosted_val X L i
/-- `sqTableCosted X L` uses `L` matrix multiplications and no other operations. -/
theorem sqTableCosted_cost {R : Type*} [Semiring R] {m : ℕ} (X : Matrix (Fin m) (Fin m) R) :
    ∀ L : ℕ, (sqTableCosted X L).cost = ⟨L, 0, 0⟩
  | 0 => rfl
  | L + 1 => by have ih := sqTableCosted_cost X L; ext <;> simp [sqTableCosted, matMulCosted, ih]

/-- Compute `X ^ a` from a precomputed squaring table by multiplying the bits set in `a`. -/
def powFromSqTableCosted {R : Type*} [Semiring R] {m L : ℕ}
    (table : Fin (L + 1) → Matrix (Fin m) (Fin m) R) (a : ℕ) :
    Costed (Matrix (Fin m) (Fin m) R) :=
  listProdCosted (((List.finRange (L + 1)).filter fun t ↦ Nat.testBit a t.1).map table)
private lemma list_finRange_filter_testBit_prod {M : Type*} [Monoid M] (L : ℕ) (X : M) (a : ℕ) :
    (((List.finRange (L + 1)).filter (fun t ↦ Nat.testBit a t.1)).map
      (fun t ↦ X ^ (2 ^ t.1))).prod = X ^ (a % 2 ^ (L + 1)) := by
  induction L generalizing X a with
  | zero =>
    rw [List.finRange_succ, List.finRange_zero, List.map_nil]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [Nat.testBit_zero, ha]
  | succ L ih =>
    rw [List.finRange_succ]
    have htail : ((((List.finRange (L + 1)).map Fin.succ).filter (fun t ↦ Nat.testBit a t.1)).map
        (fun t ↦ X ^ (2 ^ t.1))).prod =
      (((List.finRange (L + 1)).filter (fun u ↦ Nat.testBit (a / 2) u.1)).map
        (fun u ↦ (X ^ 2) ^ (2 ^ u.1))).prod := by
      rw [List.filter_map]; congr 1; rw [List.map_map]; congr 1
      · funext u; dsimp only [Function.comp_def, Fin.val_succ]; rw [pow_succ' 2 u.1, pow_mul]
      · congr 1; funext u; simp [Nat.testBit_succ]
    have hmod : a % 2 ^ (L + 2) = a % 2 + 2 * ((a / 2) % 2 ^ (L + 1)) := by
      set P := 2 ^ (L + 1); have hP : 0 < P := pow_pos (by decide) _
      have ha : a = a % 2 + 2 * ((a / 2) % P) + 2 * P * ((a / 2) / P) := by
        linarith [Nat.mod_add_div a 2, Nat.mod_add_div (a / 2) P]
      have hlt : a % 2 + 2 * ((a / 2) % P) < 2 * P := by
        have := Nat.mod_lt a (by decide : 0 < 2); have := Nat.mod_lt (a / 2) hP; omega
      rw [pow_succ', congrArg (· % (2 * P)) ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hbit0 : Nat.testBit a 0 = decide (a % 2 = 1) := by simp [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
    · rw [List.filter_cons, ite_eq_right_iff.mpr (by simp [hbit0, ha0]), htail, ih (X ^ 2) (a / 2),
        hmod, ha0, zero_add, ← pow_mul]
    · rw [List.filter_cons, ite_eq_left_iff.mpr (by simp [hbit0, ha1]), List.map_cons,
        List.prod_cons, htail, ih (X ^ 2) (a / 2), hmod, ha1]; simp [pow_add, pow_mul]
/-- When `table t = X ^ (2 ^ t.1)` and `a < 2 ^ (L + 1)`, `powFromSqTableCosted table a`
evaluates to `X ^ a`. -/
theorem powFromSqTableCosted_val {R : Type*} [Semiring R] {m L : ℕ}
    {table : Fin (L + 1) → Matrix (Fin m) (Fin m) R} {X : Matrix (Fin m) (Fin m) R}
    (htab : ∀ t, table t = X ^ (2 ^ t.1)) {a : ℕ} (ha : a < 2 ^ (L + 1)) :
    (powFromSqTableCosted table a).val = X ^ a := by
  rw [powFromSqTableCosted, listProdCosted_val]
  have hmap : ((List.finRange (L + 1)).filter fun t ↦ Nat.testBit a t.1).map table =
      ((List.finRange (L + 1)).filter fun t ↦ Nat.testBit a t.1).map (fun t ↦ X ^ (2 ^ t.1)) :=
    List.map_congr_left fun t _ ↦ htab t
  rw [hmap, list_finRange_filter_testBit_prod L X a, Nat.mod_eq_of_lt ha]
/-- `powFromSqTableCosted table a` uses at most `L` matrix multiplications. -/
theorem powFromSqTableCosted_cost_matMuls_le {R : Type*} [Semiring R] {m L : ℕ}
    (table : Fin (L + 1) → Matrix (Fin m) (Fin m) R) (a : ℕ) :
    (powFromSqTableCosted table a).cost.matMuls ≤ L := by
  simp only [powFromSqTableCosted, listProdCosted_cost, List.length_map]
  have := (List.length_filter_le (fun t : Fin (L + 1) ↦ Nat.testBit a t.1)
    (List.finRange (L + 1))).trans_eq List.length_finRange; omega
/-- `powFromSqTableCosted table a` uses zero scalar-by-matrix multiplications. -/
theorem powFromSqTableCosted_cost_scalarMatMuls {R : Type*} [Semiring R] {m L : ℕ}
    (table : Fin (L + 1) → Matrix (Fin m) (Fin m) R) (a : ℕ) :
    (powFromSqTableCosted table a).cost.scalarMatMuls = 0 := by
  simp [powFromSqTableCosted, listProdCosted_cost]
/-- `powFromSqTableCosted table a` uses zero matrix additions. -/
theorem powFromSqTableCosted_cost_matAdds {R : Type*} [Semiring R] {m L : ℕ}
    (table : Fin (L + 1) → Matrix (Fin m) (Fin m) R) (a : ℕ) :
    (powFromSqTableCosted table a).cost.matAdds = 0 := by
  simp [powFromSqTableCosted, listProdCosted_cost]

private def circulantCompCosted {R : Type*} [Semiring R] {m n L : ℕ}
    (tables : Fin n → Fin (L + 1) → Matrix (Fin m) (Fin m) R) (row : Fin n → ℕ) :
    Costed (Matrix (Fin m) (Fin m) R) :=
  let pows := (List.finRange n).map fun j ↦ powFromSqTableCosted (tables j) (row j)
  let prodRes := listProdCosted (pows.map Costed.val)
  ⟨prodRes.val, (sumMatCosts (pows.map Costed.cost)).add prodRes.cost⟩

/-- Concrete post-setup evaluation algorithm: precompute squaring tables up to `2 ^ ⌊log₂ k⌋`
for each `w j`, then evaluate `circulantExpAction A w` componentwise. -/
def evalCirculantExpCosted {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R) :
    Costed (Fin n → Matrix (Fin m) (Fin m) R) :=
  let L := Nat.log 2 k; let tables := fun j ↦ sqTableCosted (w j) L
  let preCost := sumMatCosts ((List.finRange n).map fun j ↦ (tables j).cost)
  let comp := fun i ↦ circulantCompCosted (fun j ↦ (tables j).val) (A i)
  ⟨fun i ↦ (comp i).val, preCost.add (sumMatCosts ((List.finRange n).map fun i ↦ (comp i).cost))⟩

/-- Correctness of post-setup evaluation: when every entry of `A` is at most `k`,
`evalCirculantExpCosted A k w` evaluates to `circulantExpAction A w`. -/
theorem evalCirculantExpCosted_val {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R)
    (hA : ∀ i j, A i j ≤ k) : (evalCirculantExpCosted A k w).val = circulantExpAction A w := by
  funext i
  have hpow : ∀ j, (powFromSqTableCosted (sqTableCosted (w j) (Nat.log 2 k)).val
      (A i j)).val = w j ^ A i j := fun j ↦
    powFromSqTableCosted_val (sqTableCosted_val (w j) (Nat.log 2 k))
      ((hA i j).trans_lt (Nat.lt_pow_succ_log_self (by decide) k))
  simp only [evalCirculantExpCosted, circulantCompCosted, listProdCosted_val,
    circulantExpAction_apply, List.map_map, Function.comp_def]
  congr 1; exact List.map_congr_left fun j _ ↦ hpow j
private lemma evalCirculantExpCosted_cost_bounds {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R) :
    let c := (evalCirculantExpCosted A k w).cost
    c.matMuls ≤ n * (n + 1) * Nat.log 2 k + n * (n - 1) ∧
      c.scalarMatMuls ≤ 0 ∧ c.matAdds ≤ 0 := by
  set L := Nat.log 2 k; let tbl := fun j ↦ (sqTableCosted (w j) L).val
  have hpre := sumMatCosts_eq (List.finRange n)
    (fun j ↦ (sqTableCosted (w j) L).cost) L 0 0 (fun j _ ↦ sqTableCosted_cost (w j) L)
  have hcomp : ∀ i : Fin n, (circulantCompCosted tbl (A i)).cost.matMuls ≤ n * L + (n - 1) ∧
      (circulantCompCosted tbl (A i)).cost.scalarMatMuls ≤ 0 ∧
      (circulantCompCosted tbl (A i)).cost.matAdds ≤ 0 := fun i ↦ by
    have hp := sumMatCosts_le (List.finRange n)
      (fun j ↦ (powFromSqTableCosted (tbl j) (A i j)).cost) L 0 0 fun j _ ↦
      ⟨powFromSqTableCosted_cost_matMuls_le _ _, (powFromSqTableCosted_cost_scalarMatMuls _ _).le,
        (powFromSqTableCosted_cost_matAdds _ _).le⟩
    simp only [circulantCompCosted, List.map_map, Function.comp_def, MatCost.add_matMuls,
      MatCost.add_scalarMatMuls, MatCost.add_matAdds, listProdCosted_cost, List.length_map,
      List.length_finRange, mul_zero] at hp ⊢; omega
  have hpost := sumMatCosts_le (List.finRange n)
    (fun i ↦ (circulantCompCosted tbl (A i)).cost) (n * L + (n - 1)) 0 0 (fun i _ ↦ hcomp i)
  simp only [List.length_finRange, mul_zero] at hpre hpost
  simp only [evalCirculantExpCosted, MatCost.add_matMuls, MatCost.add_scalarMatMuls,
    MatCost.add_matAdds]; rw [hpre]
  refine ⟨?_, by rw [zero_add]; exact hpost.2.1, by rw [zero_add]; exact hpost.2.2⟩
  calc n * L + (sumMatCosts _).matMuls
      ≤ n * L + n * (n * L + (n - 1)) := Nat.add_le_add_left hpost.1 _
    _ = n * (n + 1) * L + n * (n - 1) := by ring

/-- `evalCirculantExpCosted A k w` uses at most `n * (n + 1) * Nat.log 2 k + n * (n - 1)`
matrix multiplications. -/
theorem evalCirculantExpCosted_matMuls_le {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R) :
    (evalCirculantExpCosted A k w).cost.matMuls ≤ n * (n + 1) * Nat.log 2 k + n * (n - 1) :=
  (evalCirculantExpCosted_cost_bounds A k w).1
/-- `evalCirculantExpCosted A k w` uses zero scalar-by-matrix multiplications. -/
theorem evalCirculantExpCosted_scalarMatMuls {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R) :
    (evalCirculantExpCosted A k w).cost.scalarMatMuls = 0 :=
  Nat.eq_zero_of_le_zero (evalCirculantExpCosted_cost_bounds A k w).2.1
/-- `evalCirculantExpCosted A k w` uses zero matrix additions. -/
theorem evalCirculantExpCosted_matAdds {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R) :
    (evalCirculantExpCosted A k w).cost.matAdds = 0 :=
  Nat.eq_zero_of_le_zero (evalCirculantExpCosted_cost_bounds A k w).2.2

/-- Worst-case semiring-operation bound for post-setup circulant action evaluation. -/
@[expose] def postSetupRingOpsBound (n k m : ℕ) : ℕ :=
  (n * (n + 1) * Nat.log 2 k + n * (n - 1)) * (m ^ 3 + m ^ 2 * (m - 1))
/-- Bound on semiring operations used by `evalCirculantExpCosted` in terms of
`postSetupRingOpsBound`. -/
theorem evalCirculantExpCosted_ringOps_le_bound {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R) :
    (evalCirculantExpCosted A k w).cost.ringOps m ≤ postSetupRingOpsBound n k m := by
  rw [MatCost.ringOps, evalCirculantExpCosted_scalarMatMuls,
    evalCirculantExpCosted_matAdds, zero_mul, add_zero, add_zero, postSetupRingOpsBound]
  exact Nat.mul_le_mul_right _ (evalCirculantExpCosted_matMuls_le A k w)
private lemma postSetupRingOpsBound_le {n k m : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    postSetupRingOpsBound n k m ≤ 6 * (n ^ 2 * Nat.log 2 k * m ^ 3) := by
  have hlog : 1 ≤ Nat.log 2 k := Nat.log_pos (by decide) hk
  have hmul : n * (n + 1) * Nat.log 2 k + n * (n - 1) ≤ 3 * (n ^ 2 * Nat.log 2 k) := by
    have ht1 : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    have ht2 : n * (n - 1) ≤ n ^ 2 * Nat.log 2 k := by nlinarith [Nat.sub_le n 1]
    nlinarith
  exact (Nat.mul_le_mul hmul (mul_sub_one_add_cube_le m)).trans_eq (by ring)

/-- Explicit post-setup bound: for `1 ≤ n` and `2 ≤ k`, `evalCirculantExpCosted` uses at most
`6 * (n ^ 2 * Nat.log 2 k * m ^ 3)` operations in `R`. -/
theorem evalCirculantExpCosted_ringOps_le {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (w : Fin n → Matrix (Fin m) (Fin m) R)
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (evalCirculantExpCosted A k w).cost.ringOps m ≤ 6 * (n ^ 2 * Nat.log 2 k * m ^ 3) :=
  (evalCirculantExpCosted_ringOps_le_bound A k w).trans (postSetupRingOpsBound_le hn hk)

/-- Asymptotic post-setup bound: `postSetupRingOpsBound` is `O(n ^ 2 * log₂ k * m ^ 3)`. -/
theorem postSetup_cost_isBigO :
    (fun q : ℕ × ℕ × ℕ ↦ (postSetupRingOpsBound q.1 q.2.1 q.2.2 : ℝ)) =O[Filter.atTop]
    (fun q : ℕ × ℕ × ℕ ↦ ((q.1 ^ 2 * Nat.log 2 q.2.1 * q.2.2 ^ 3 : ℕ) : ℝ)) :=
  isBigO_nat_of_eventually_le 6 (1, 2, 0) fun _ hq ↦ postSetupRingOpsBound_le hq.1 hq.2.1

end Theorem30PostSetup

end Papers.arxiv_2505_00664
