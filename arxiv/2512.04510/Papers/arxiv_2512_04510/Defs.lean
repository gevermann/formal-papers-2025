module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Zeguan
   Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky, "Optimal Scaling Quantum Interior Point
   Method for Linear Optimization", arXiv:2512.04510, https://arxiv.org/abs/2512.04510, DOI:
   https://doi.org/10.1109/QCE65121.2025.00044.. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Optimal Scaling QIPM (`arXiv:2512.04510`)

Core mathematical carriers for the standard-form linear optimization problem `(P)` / `(D)`,
the optimal primal-dual set `𝒫𝒟*`, the integer input bit-length `L`, the optimal partition
`(ℬ, 𝒩)`, basic optimal solutions, the saddle-point dual log-barrier Newton system `M`, and the
dual proximity measure `δ(s, μ)` from Sections 1–2 of `arXiv:2512.04510`.

## Main definitions

- `StandardLP`: standard-form real linear program `(A, b, c)` (Eq. `(P)` and `(D)`,
  `main.tex:412-432`).
- `IntLP`: integer-data linear program `(A, b, c)` and its binary input length `inputBitLength`
  `L` (`main.tex:484-488`).
- `StandardLP.optimalSet`: optimal primal-dual set `𝒫𝒟*` (`main.tex:435-437`).
- `StandardLP.optimalPartitionB`, `StandardLP.optimalPartitionN`: optimal partition `(ℬ, 𝒩)`
  (`main.tex:491-494`).
- `StandardLP.IsBasicOptimal`: primal and dual basic optimal solutions (`main.tex:497-499`).
- `StandardLP.newtonMatrix`, `StandardLP.normalMatrix`, `StandardLP.exactDualNewtonY`,
  `StandardLP.exactDualNewtonS`, `StandardLP.dualProximity`: dual log-barrier Newton system
  (Eq. `eq: AS`, `main.tex:519-535`, `605-627`).

## Main results

- `StandardLP.weak_duality`, `StandardLP.strong_duality_nonempty_optimalSet`: weak and strong LP
  duality via `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.
- `StandardLP.optimalPartition_disjoint`: `ℬ ∩ 𝒩 = ∅`.
- `clog_two_eq_natCeil_logb`: exact agreement of `Nat.clog 2 (k + 1)` with `⌈log₂(k + 1)⌉₊`.
-/

public section

namespace Papers.arxiv_2512_04510

open Matrix Finset

/-- Standard-form linear optimization problem over `ℝ`:
primal `(P)` minimizes `c ⬝ᵥ x` subject to `A *ᵥ x = b, 0 ≤ x`;
dual `(D)` maximizes `b ⬝ᵥ y` subject to `Aᵀ *ᵥ y + s = c, 0 ≤ s` (`main.tex:412-432`). -/
@[ext]
structure StandardLP (m n : ℕ) where
  /-- Constraint matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Primal right-hand side `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Objective vector `c ∈ ℝ^n`. -/
  c : Fin n → ℝ

/-- Integer-data linear optimization problem `(A, b, c)` (`main.tex:484-489`). -/
@[ext]
structure IntLP (m n : ℕ) where
  /-- Integer constraint matrix `A ∈ ℤ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℤ
  /-- Integer right-hand side `b ∈ ℤ^m`. -/
  b : Fin m → ℤ
  /-- Integer cost vector `c ∈ ℤ^n`. -/
  c : Fin n → ℤ

/-- Cast an integer LP instance `(A, b, c)` into `StandardLP m n` over `ℝ`. -/
def IntLP.toStandardLP {m n : ℕ} (lp : IntLP m n) : StandardLP m n where
  A := lp.A.map (Int.cast : ℤ → ℝ)
  b := fun i ↦ (lp.b i : ℝ)
  c := fun j ↦ (lp.c j : ℝ)

@[simp]
theorem IntLP.toStandardLP_A {m n : ℕ} (lp : IntLP m n) :
    lp.toStandardLP.A = lp.A.map (Int.cast : ℤ → ℝ) := by rfl

@[simp]
theorem IntLP.toStandardLP_b {m n : ℕ} (lp : IntLP m n) (i : Fin m) :
    lp.toStandardLP.b i = (lp.b i : ℝ) := by rfl

@[simp]
theorem IntLP.toStandardLP_c {m n : ℕ} (lp : IntLP m n) (j : Fin n) :
    lp.toStandardLP.c j = (lp.c j : ℝ) := by rfl

/-- Binary input length `L` of an integer linear program (`main.tex:485-488`):
`L = m*n + m + n + ∑_{i,j} ⌈log₂(|a_{ij}| + 1)⌉ + ∑_j ⌈log₂(|c_j| + 1)⌉ + ∑_i ⌈log₂(|b_i| + 1)⌉`. -/
def IntLP.inputBitLength {m n : ℕ} (lp : IntLP m n) : ℕ :=
  m * n + m + n
    + ∑ i : Fin m, ∑ j : Fin n, Nat.clog 2 ((lp.A i j).natAbs + 1)
    + ∑ j : Fin n, Nat.clog 2 ((lp.c j).natAbs + 1)
    + ∑ i : Fin m, Nat.clog 2 ((lp.b i).natAbs + 1)

theorem IntLP.sum_clog_A_le_inputBitLength {m n : ℕ} (lp : IntLP m n) :
    ∑ i : Fin m, ∑ j : Fin n, Nat.clog 2 ((lp.A i j).natAbs + 1) ≤ lp.inputBitLength := by
  unfold IntLP.inputBitLength
  omega

/-- For every natural number `k`, `Nat.clog 2 (k + 1)` equals `⌈Real.logb 2 (k + 1)⌉₊`. -/
theorem clog_two_eq_natCeil_logb (k : ℕ) :
    Nat.clog 2 (k + 1) = ⌈Real.logb 2 ((k + 1 : ℕ) : ℝ)⌉₊ := by
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hupper : ⌈Real.logb 2 ((k + 1 : ℕ) : ℝ)⌉₊ ≤ Nat.clog 2 (k + 1) := by
    rw [Nat.ceil_le, Real.logb_le_iff_le_rpow h12 hpos, Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (k + 1)
  have hlower : Nat.clog 2 (k + 1) ≤ ⌈Real.logb 2 ((k + 1 : ℕ) : ℝ)⌉₊ := by
    by_cases h0 : Nat.clog 2 (k + 1) = 0
    · omega
    · by_contra hlt
      push Not at hlt
      have hle_pred : ⌈Real.logb 2 ((k + 1 : ℕ) : ℝ)⌉₊ ≤ Nat.clog 2 (k + 1) - 1 := by omega
      have hreal : Real.logb 2 ((k + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (k + 1) - 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle_pred)
      rw [Real.logb_le_iff_le_rpow h12 hpos, Real.rpow_natCast] at hreal
      have hnat : k + 1 ≤ 2 ^ (Nat.clog 2 (k + 1) - 1) := by exact_mod_cast hreal
      have hclog_le : Nat.clog 2 (k + 1) ≤ Nat.clog 2 (k + 1) - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hnat
      omega
  exact le_antisymm hlower hupper

/-- Exact real-logarithm characterization of `IntLP.inputBitLength` matching `main.tex:485-488`. -/
theorem IntLP.inputBitLength_eq_ceil_logb {m n : ℕ} (lp : IntLP m n) :
    lp.inputBitLength =
      m * n + m + n
        + ∑ i : Fin m, ∑ j : Fin n, ⌈Real.logb 2 (|(lp.A i j : ℝ)| + 1)⌉₊
        + ∑ j : Fin n, ⌈Real.logb 2 (|(lp.c j : ℝ)| + 1)⌉₊
        + ∑ i : Fin m, ⌈Real.logb 2 (|(lp.b i : ℝ)| + 1)⌉₊ := by
  have habs (z : ℤ) : |(z : ℝ)| + 1 = ((z.natAbs + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    have hz : |(z : ℝ)| = (z.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hz]
  simp only [IntLP.inputBitLength, habs, ← clog_two_eq_natCeil_logb]

namespace StandardLP

variable {m n : ℕ}

/-- Primal feasibility: `A *ᵥ x = b` and `0 ≤ x` (`main.tex:412-421`). -/
def IsPrimalFeasible (lp : StandardLP m n) (x : Fin n → ℝ) : Prop :=
  lp.A *ᵥ x = lp.b ∧ 0 ≤ x

theorem isPrimalFeasible_iff (lp : StandardLP m n) (x : Fin n → ℝ) :
    lp.IsPrimalFeasible x ↔ lp.A *ᵥ x = lp.b ∧ 0 ≤ x := Iff.rfl

/-- Strict primal feasibility: `A *ᵥ x = b` and `∀ j, 0 < x j`. -/
def IsStrictlyPrimalFeasible (lp : StandardLP m n) (x : Fin n → ℝ) : Prop :=
  lp.A *ᵥ x = lp.b ∧ ∀ j, 0 < x j

theorem isStrictlyPrimalFeasible_iff (lp : StandardLP m n) (x : Fin n → ℝ) :
    lp.IsStrictlyPrimalFeasible x ↔ lp.A *ᵥ x = lp.b ∧ ∀ j, 0 < x j := Iff.rfl

/-- Dual feasibility: `Aᵀ *ᵥ y + s = c` and `0 ≤ s` (`main.tex:423-432`). -/
def IsDualFeasible (lp : StandardLP m n) (y : Fin m → ℝ) (s : Fin n → ℝ) : Prop :=
  lp.Aᵀ *ᵥ y + s = lp.c ∧ 0 ≤ s

theorem isDualFeasible_iff (lp : StandardLP m n) (y : Fin m → ℝ) (s : Fin n → ℝ) :
    lp.IsDualFeasible y s ↔ lp.Aᵀ *ᵥ y + s = lp.c ∧ 0 ≤ s := Iff.rfl

/-- Strict dual feasibility: `Aᵀ *ᵥ y + s = c` and `∀ j, 0 < s j` (`main.tex:565`). -/
def IsStrictlyDualFeasible (lp : StandardLP m n) (y : Fin m → ℝ) (s : Fin n → ℝ) : Prop :=
  lp.Aᵀ *ᵥ y + s = lp.c ∧ ∀ j, 0 < s j

theorem isStrictlyDualFeasible_iff (lp : StandardLP m n) (y : Fin m → ℝ) (s : Fin n → ℝ) :
    lp.IsStrictlyDualFeasible y s ↔ lp.Aᵀ *ᵥ y + s = lp.c ∧ ∀ j, 0 < s j := Iff.rfl

/-- Strictly primal feasible implies primal feasible. -/
theorem IsStrictlyPrimalFeasible.toFeasible {lp : StandardLP m n} {x : Fin n → ℝ}
    (hx : lp.IsStrictlyPrimalFeasible x) : lp.IsPrimalFeasible x :=
  ⟨hx.1, fun j ↦ (hx.2 j).le⟩

/-- Strictly dual feasible implies dual feasible. -/
theorem IsStrictlyDualFeasible.toFeasible {lp : StandardLP m n} {y : Fin m → ℝ} {s : Fin n → ℝ}
    (hys : lp.IsStrictlyDualFeasible y s) : lp.IsDualFeasible y s :=
  ⟨hys.1, fun j ↦ (hys.2 j).le⟩

/-- Optimal primal-dual solution set `𝒫𝒟*` (`main.tex:435-437`). -/
def optimalSet (lp : StandardLP m n) : Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)) :=
  { p | lp.IsPrimalFeasible p.1 ∧ lp.IsDualFeasible p.2.1 p.2.2 ∧ p.1 ⬝ᵥ p.2.2 = 0 }

theorem mem_optimalSet_iff (lp : StandardLP m n)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ) :
    (x, y, s) ∈ lp.optimalSet ↔
      lp.A *ᵥ x = lp.b ∧ lp.Aᵀ *ᵥ y + s = lp.c ∧ x ⬝ᵥ s = 0 ∧ 0 ≤ x ∧ 0 ≤ s := by
  simp only [optimalSet, Set.mem_ofPred_eq, IsPrimalFeasible, IsDualFeasible]
  tauto

/-- Fundamental duality gap identity: for primal feasible `x` and dual feasible `(y, s)`,
`c ⬝ᵥ x - b ⬝ᵥ y = x ⬝ᵥ s`. -/
theorem duality_gap_eq {lp : StandardLP m n} {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ}
    (hAx : lp.A *ᵥ x = lp.b) (hAys : lp.Aᵀ *ᵥ y + s = lp.c) :
    lp.c ⬝ᵥ x - lp.b ⬝ᵥ y = x ⬝ᵥ s := by
  have h1 : lp.c ⬝ᵥ x = (lp.Aᵀ *ᵥ y) ⬝ᵥ x + s ⬝ᵥ x := by
    rw [← hAys, add_dotProduct]
  have h2 : (lp.Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (lp.A *ᵥ x) := by
    rw [← vecMul_transpose, Matrix.transpose_transpose, dotProduct_mulVec]
  rw [h1, h2, hAx, dotProduct_comm y lp.b, dotProduct_comm s x]
  ring

/-- Weak LP duality: `b ⬝ᵥ y ≤ c ⬝ᵥ x` for any primal feasible `x` and dual feasible `(y, s)`. -/
theorem weak_duality {lp : StandardLP m n} {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ}
    (hx : lp.IsPrimalFeasible x) (hys : lp.IsDualFeasible y s) :
    lp.b ⬝ᵥ y ≤ lp.c ⬝ᵥ x := by
  have hgap := duality_gap_eq hx.1 hys.1
  have hnn : 0 ≤ x ⬝ᵥ s := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx.2 j) (hys.2 j)
  linarith

/-- Strong LP duality via `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`:
if both `(P)` and `(D)` are feasible, then `𝒫𝒟*` is nonempty (`main.tex:433-437`). -/
theorem strong_duality_nonempty_optimalSet {lp : StandardLP m n}
    (hP : ∃ x, lp.IsPrimalFeasible x) (hD : ∃ y s, lp.IsDualFeasible y s) :
    lp.optimalSet.Nonempty := by
  obtain ⟨x₀, hx₀A, hx₀⟩ := hP
  obtain ⟨y₀, s₀, hy₀A, hs₀⟩ := hD
  have hD' : ∃ y, lp.Aᵀ *ᵥ y ≤ lp.c :=
    ⟨y₀, fun j ↦ by
      have hj : (lp.Aᵀ *ᵥ y₀) j + s₀ j = lp.c j := congrFun hy₀A j
      have hsn : 0 ≤ s₀ j := hs₀ j
      linarith⟩
  have hP' : ∃ x, 0 ≤ x ∧ x ᵥ* lp.Aᵀ = lp.b :=
    ⟨x₀, hx₀, by simpa [vecMul_transpose] using hx₀A⟩
  obtain ⟨v, ⟨⟨y, hy, hvy⟩, _⟩, ⟨⟨x, ⟨hx, hxA⟩, hvx⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct lp.Aᵀ lp.c lp.b hD' hP'
  refine ⟨(x, y, lp.c - lp.Aᵀ *ᵥ y), ?_⟩
  rw [mem_optimalSet_iff]
  have hAx : lp.A *ᵥ x = lp.b := by simpa [vecMul_transpose] using hxA
  have hAys : lp.Aᵀ *ᵥ y + (lp.c - lp.Aᵀ *ᵥ y) = lp.c := by
    funext j; simp
  have hs : 0 ≤ lp.c - lp.Aᵀ *ᵥ y := fun j ↦ sub_nonneg.mpr (hy j)
  have hgap : x ⬝ᵥ (lp.c - lp.Aᵀ *ᵥ y) = 0 := by
    rw [← duality_gap_eq hAx hAys]
    have h1 : lp.b ⬝ᵥ y = v := hvy
    have h2 : lp.c ⬝ᵥ x = v := by rw [dotProduct_comm]; exact hvx
    linarith
  exact ⟨hAx, hAys, hgap, hx, hs⟩

/-- Characterization of `𝒫𝒟*`: `(x, y, s) ∈ 𝒫𝒟*` iff `x` minimizes `c ⬝ᵥ ·` over primal feasible
vectors and `(y, s)` maximizes `b ⬝ᵥ ·` over dual feasible pairs (`main.tex:433-437`). -/
theorem mem_optimalSet_iff_isOptimal (lp : StandardLP m n)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ)
    (hx : lp.IsPrimalFeasible x) (hys : lp.IsDualFeasible y s) :
    (x, y, s) ∈ lp.optimalSet ↔
      (∀ x', lp.IsPrimalFeasible x' → lp.c ⬝ᵥ x ≤ lp.c ⬝ᵥ x') ∧
      (∀ y' s', lp.IsDualFeasible y' s' → lp.b ⬝ᵥ y' ≤ lp.b ⬝ᵥ y) ∧
      lp.c ⬝ᵥ x = lp.b ⬝ᵥ y := by
  constructor
  · intro hmem
    have hxs : x ⬝ᵥ s = 0 := hmem.2.2
    have heq : lp.c ⬝ᵥ x = lp.b ⬝ᵥ y := by
      linarith [duality_gap_eq hx.1 hys.1]
    refine ⟨fun x' hx' ↦ ?_, fun y' s' hys' ↦ ?_, heq⟩
    · linarith [weak_duality hx' hys]
    · linarith [weak_duality hx hys']
  · rintro ⟨_, _, heq⟩
    refine ⟨hx, hys, ?_⟩
    linarith [duality_gap_eq hx.1 hys.1]

/-- Optimal partition index set `ℬ` (`main.tex:492`). -/
def optimalPartitionB (lp : StandardLP m n) : Set (Fin n) :=
  { j | ∃ x y s, (x, y, s) ∈ lp.optimalSet ∧ 0 < x j }

/-- Optimal partition index set `𝒩` (`main.tex:493`). -/
def optimalPartitionN (lp : StandardLP m n) : Set (Fin n) :=
  { j | ∃ x y s, (x, y, s) ∈ lp.optimalSet ∧ 0 < s j }

/-- Complementarity of the optimal partition: `ℬ ∩ 𝒩 = ∅`. -/
theorem optimalPartition_disjoint (lp : StandardLP m n) :
    Disjoint lp.optimalPartitionB lp.optimalPartitionN := by
  rw [Set.disjoint_left]
  rintro j ⟨x, y, s, hmem, hxj⟩ ⟨x', y', s', hmem', hs'j⟩
  have hval : lp.c ⬝ᵥ x = lp.b ⬝ᵥ y' := by
    have h1 := duality_gap_eq hmem.1.1 hmem.2.1.1
    have h2 := duality_gap_eq hmem'.1.1 hmem'.2.1.1
    have hw1 := weak_duality hmem.1 hmem'.2.1
    have hw2 := weak_duality hmem'.1 hmem.2.1
    linarith [hmem.2.2, hmem'.2.2]
  have hxs' : x ⬝ᵥ s' = 0 := by
    linarith [duality_gap_eq hmem.1.1 hmem'.2.1.1]
  have hterm : x j * s' j = 0 := by
    have hsum : ∑ k : Fin n, x k * s' k = 0 := hxs'
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x k * s' k :=
      fun k _ ↦ mul_nonneg (hmem.1.2 k) (hmem'.2.1.2 k)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
  exact (mul_pos hxj hs'j).ne' hterm

/-- Primal basic condition: no nonzero kernel vector of `A` is supported inside `supp(x)`
(equivalently, the columns of `A` indexed by `{j | x j ≠ 0}` are linearly independent). -/
def IsPrimalBasic (lp : StandardLP m n) (x : Fin n → ℝ) : Prop :=
  ∀ w : Fin n → ℝ, (∀ j, x j = 0 → w j = 0) → lp.A *ᵥ w = 0 → w = 0

theorem isPrimalBasic_iff (lp : StandardLP m n) (x : Fin n → ℝ) :
    lp.IsPrimalBasic x ↔
      ∀ w : Fin n → ℝ, (∀ j, x j = 0 → w j = 0) → lp.A *ᵥ w = 0 → w = 0 := Iff.rfl

/-- Dual basic condition: the columns of `A` indexed by `{j | s j = 0}` span the column space of
`A` (equivalently, any vector in `range(Aᵀ)` vanishing on `{j | s j = 0}` is zero). -/
def IsDualBasic (lp : StandardLP m n) (s : Fin n → ℝ) : Prop :=
  ∀ v : Fin m → ℝ, (∀ j, s j = 0 → (lp.Aᵀ *ᵥ v) j = 0) → lp.Aᵀ *ᵥ v = 0

theorem isDualBasic_iff (lp : StandardLP m n) (s : Fin n → ℝ) :
    lp.IsDualBasic s ↔
      ∀ v : Fin m → ℝ, (∀ j, s j = 0 → (lp.Aᵀ *ᵥ v) j = 0) → lp.Aᵀ *ᵥ v = 0 := Iff.rfl

/-- Basic optimal primal-dual solution `(x*, y*, s*) ∈ 𝒫𝒟*` (`main.tex:497-499`). -/
def IsBasicOptimal (lp : StandardLP m n)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ) : Prop :=
  (x, y, s) ∈ lp.optimalSet ∧ lp.IsPrimalBasic x ∧ lp.IsDualBasic s

theorem isBasicOptimal_iff (lp : StandardLP m n)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ) :
    lp.IsBasicOptimal x y s ↔
      (x, y, s) ∈ lp.optimalSet ∧ lp.IsPrimalBasic x ∧ lp.IsDualBasic s := Iff.rfl

/-- Full row rank condition on `A ∈ ℝ^{m × n}`: `Aᵀ *ᵥ ·` is injective. -/
def HasFullRowRank (lp : StandardLP m n) : Prop :=
  Function.Injective lp.Aᵀ.mulVec

theorem hasFullRowRank_iff (lp : StandardLP m n) :
    lp.HasFullRowRank ↔ Function.Injective lp.Aᵀ.mulVec := Iff.rfl

/-- Perturbed LP `(A, b, c + r)` used in the Section 2.1 inexactness analysis
(`main.tex:588-597`). -/
def perturbCost (lp : StandardLP m n) (r : Fin n → ℝ) : StandardLP m n where
  A := lp.A
  b := lp.b
  c := lp.c + r

@[simp]
theorem perturbCost_A (lp : StandardLP m n) (r : Fin n → ℝ) :
    (lp.perturbCost r).A = lp.A := by rfl

@[simp]
theorem perturbCost_b (lp : StandardLP m n) (r : Fin n → ℝ) :
    (lp.perturbCost r).b = lp.b := by rfl

@[simp]
theorem perturbCost_c (lp : StandardLP m n) (r : Fin n → ℝ) :
    (lp.perturbCost r).c = lp.c + r := by rfl

/-- Refining LP `(A, b, scale • s)` constructed in outer iterative refinement
(`main.tex:761`, Algorithm 3). -/
def refiningLP (lp : StandardLP m n) (scale : ℝ) (s : Fin n → ℝ) : StandardLP m n where
  A := lp.A
  b := lp.b
  c := scale • s

@[simp]
theorem refiningLP_A (lp : StandardLP m n) (scale : ℝ) (s : Fin n → ℝ) :
    (lp.refiningLP scale s).A = lp.A := by rfl

@[simp]
theorem refiningLP_b (lp : StandardLP m n) (scale : ℝ) (s : Fin n → ℝ) :
    (lp.refiningLP scale s).b = lp.b := by rfl

@[simp]
theorem refiningLP_c (lp : StandardLP m n) (scale : ℝ) (s : Fin n → ℝ) :
    (lp.refiningLP scale s).c = scale • s := by rfl

/-- Euclidean `ℓ₂` norm of a vector `v : Fin k → ℝ` via Mathlib's `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def euclidNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖

/-- Squared Euclidean norm equals the sum of squared entries. -/
theorem euclidNorm_sq {k : ℕ} (v : Fin k → ℝ) :
    euclidNorm v ^ 2 = ∑ i : Fin k, (v i) ^ 2 := by
  rw [euclidNorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem euclidNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ euclidNorm v :=
  norm_nonneg _

theorem euclidNorm_eq_sqrt {k : ℕ} (v : Fin k → ℝ) :
    euclidNorm v = √(∑ i : Fin k, (v i) ^ 2) := by
  rw [← euclidNorm_sq, Real.sqrt_sq (euclidNorm_nonneg v)]

theorem euclidNorm_zero {k : ℕ} : euclidNorm (0 : Fin k → ℝ) = 0 := by
  simp [euclidNorm]

theorem euclidNorm_eq_zero {k : ℕ} {v : Fin k → ℝ} : euclidNorm v = 0 ↔ v = 0 := by
  simp only [euclidNorm, norm_eq_zero]
  constructor
  · intro h; funext i; exact congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u.ofLp i) h
  · intro h; subst h; rfl

theorem euclidNorm_add_le {k : ℕ} (u v : Fin k → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v :=
  norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem euclidNorm_sub_le {k : ℕ} (u v : Fin k → ℝ) :
    euclidNorm (u - v) ≤ euclidNorm u + euclidNorm v :=
  norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem euclidNorm_neg {k : ℕ} (v : Fin k → ℝ) : euclidNorm (-v) = euclidNorm v :=
  norm_neg (WithLp.toLp 2 v)

theorem euclidNorm_smul {k : ℕ} (a : ℝ) (v : Fin k → ℝ) :
    euclidNorm (a • v) = |a| * euclidNorm v := by
  simpa [euclidNorm, Real.norm_eq_abs] using norm_smul a (WithLp.toLp 2 v)

theorem abs_apply_le_euclidNorm {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    |v i| ≤ euclidNorm v := by
  have hsq : |v i| ^ 2 ≤ euclidNorm v ^ 2 := by
    rw [sq_abs, euclidNorm_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i), euclidNorm_nonneg v]

/-- Cauchy–Schwarz inequality for `dotProduct` and `euclidNorm`. -/
theorem abs_dotProduct_le_euclidNorm_mul {k : ℕ} (u v : Fin k → ℝ) :
    |u ⬝ᵥ v| ≤ euclidNorm u * euclidNorm v := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have hinner : @inner ℝ _ _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  simpa [hinner, euclidNorm] using h

/-- Saddle-point Newton system matrix `M = [[S², Aᵀ], [A, 0]]`
(Eq. `eq: AS`, `main.tex:519-535`). -/
def newtonMatrix (lp : StandardLP m n) (s : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun j ↦ (s j) ^ 2) lp.Aᵀ lp.A 0

theorem newtonMatrix_eq (lp : StandardLP m n) (s : Fin n → ℝ) :
    lp.newtonMatrix s =
      Matrix.fromBlocks (Matrix.diagonal fun j ↦ (s j) ^ 2) lp.Aᵀ lp.A 0 := by rfl

/-- Dual normal-equations matrix `A S⁻² Aᵀ` (`main.tex:608-609`). -/
noncomputable def normalMatrix (lp : StandardLP m n) (s : Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  lp.A * Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) * lp.Aᵀ

theorem normalMatrix_eq (lp : StandardLP m n) (s : Fin n → ℝ) :
    lp.normalMatrix s = lp.A * Matrix.diagonal (fun j ↦ ((s j) ^ 2)⁻¹) * lp.Aᵀ := by rfl

/-- Dual log-barrier Newton right-hand side `(1 / μ) * (b - μ A S⁻¹ e)` matching `main.tex:608-609`.
(Note: `main.tex:512,529` omits the factor `μ` before `A S⁻¹ e` and the sign in block row 2;
see `dualNewtonGradLiteral` and `README.md` `## Formalization Notes`.) -/
noncomputable def dualNewtonGrad (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) : Fin m → ℝ :=
  (1 / μ) • (lp.b - μ • (lp.A *ᵥ fun j ↦ (s j)⁻¹))

theorem dualNewtonGrad_eq (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) :
    lp.dualNewtonGrad s μ = (1 / μ) • (lp.b - μ • (lp.A *ᵥ fun j ↦ (s j)⁻¹)) := by rfl

/-- Literal RHS `(1 / μ) * (b - A S⁻¹ e)` printed in Eq. `eq: AS` (`main.tex:512,529`). -/
noncomputable def dualNewtonGradLiteral (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) :
    Fin m → ℝ :=
  (1 / μ) • (lp.b - lp.A *ᵥ fun j ↦ (s j)⁻¹)

theorem dualNewtonGradLiteral_eq (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) :
    lp.dualNewtonGradLiteral s μ = (1 / μ) • (lp.b - lp.A *ᵥ fun j ↦ (s j)⁻¹) := by rfl

/-- At `μ = 1`, `dualNewtonGrad` and `dualNewtonGradLiteral` coincide identically. -/
theorem dualNewtonGrad_eq_literal_at_one (lp : StandardLP m n) (s : Fin n → ℝ) :
    lp.dualNewtonGrad s 1 = lp.dualNewtonGradLiteral s 1 := by
  simp [dualNewtonGrad, dualNewtonGradLiteral]

/-- Exact dual Newton direction `Δy = (A S⁻² Aᵀ)⁻¹ (1/μ) (b - μ A S⁻¹ e)` (`main.tex:608`). -/
noncomputable def exactDualNewtonY (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) : Fin m → ℝ :=
  (lp.normalMatrix s)⁻¹ *ᵥ lp.dualNewtonGrad s μ

theorem exactDualNewtonY_eq (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) :
    lp.exactDualNewtonY s μ = (lp.normalMatrix s)⁻¹ *ᵥ lp.dualNewtonGrad s μ := by rfl

/-- Exact dual slack Newton direction `Δs = -Aᵀ Δy` (`main.tex:608-609`). -/
noncomputable def exactDualNewtonS (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  -(lp.Aᵀ *ᵥ lp.exactDualNewtonY s μ)

theorem exactDualNewtonS_eq (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) :
    lp.exactDualNewtonS s μ = -(lp.Aᵀ *ᵥ lp.exactDualNewtonY s μ) := by rfl

/-- Scaled dual Newton step `S⁻¹ Δs`. -/
noncomputable def scaledDualNewtonS (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  fun j ↦ (s j)⁻¹ * lp.exactDualNewtonS s μ j

theorem scaledDualNewtonS_apply (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) (j : Fin n) :
    lp.scaledDualNewtonS s μ j = (s j)⁻¹ * lp.exactDualNewtonS s μ j := by rfl

/-- Dual log-barrier proximity measure `δ(s, μ) = ‖S⁻¹ Δs‖₂` (`main.tex:543,623`). -/
noncomputable def dualProximity (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) : ℝ :=
  euclidNorm (lp.scaledDualNewtonS s μ)

theorem dualProximity_eq (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) :
    lp.dualProximity s μ = euclidNorm (lp.scaledDualNewtonS s μ) := by rfl

theorem dualProximity_nonneg (lp : StandardLP m n) (s : Fin n → ℝ) (μ : ℝ) :
    0 ≤ lp.dualProximity s μ :=
  euclidNorm_nonneg _

/-- Perturbing `c` leaves `dualProximity` invariant as a function of `(s, μ)`. -/
@[simp]
theorem dualProximity_perturbCost (lp : StandardLP m n) (r s : Fin n → ℝ) (μ : ℝ) :
    (lp.perturbCost r).dualProximity s μ = lp.dualProximity s μ := by rfl

end StandardLP

end Papers.arxiv_2512_04510
