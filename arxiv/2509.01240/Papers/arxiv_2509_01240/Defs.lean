module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Hai Le, Thanh Phong Pham, Tuan Thanh
   Nguyen, Kui Cai, Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional
   Codes: A Universal Framework for the Bounded-Weight Constraint", arXiv:2509.01240 (v1),
   https://arxiv.org/abs/2509.01240. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming

/-!
# Preliminary Definitions for Two-Dimensional Bounded-Weight Codes

This module formalizes the preliminary definitions and basic properties from Sections 2 and 3 of
Viet Hai Le, Thanh Phong Pham, Tuan Thanh Nguyen, Kui Cai, and Kees A. Schouhamer Immink,
"From One-Dimensional Codes to Two-Dimensional Codes: A Universal Framework for the
Bounded-Weight Constraint" (`arXiv:2509.01240v1`).

## Main declarations

* `seqConcat`, `bitComplement`: concatenation and bitwise complement of binary sequences, with
  Hamming weight identities (`hammingNorm_seqConcat`, `hammingNorm_bitComplement`).
* `swapPrefix`: prefix-swap operation $\mathrm{Swap}_t(\mathbf{y}, \mathbf{z})$ swapping the
  first $t$ coordinates of two sequences of equal length, together with evaluation lemmas and the
  weight-sum invariant `hammingNorm_swapPrefix_add_symm`.
* `IsBigOSeq`, `IsLittleOSeq`, `IsBigOmegaSeq`, `IsLittleOmegaSeq`: asymptotic growth relations on
  real-valued sequences $f, g : \mathbb{N} \to \mathbb{R}$, including $f = \omega(g)$.
* `IsBoundedWeightSeq`, `boundedWeightSeqSet`: $1\mathrm{D}$ $f$-bounded binary sequences
  $\{\mathbf{x} \in \{0,1\}^n : \mathrm{wt}(\mathbf{x}) \le f(n)\}$.
* `rowMajorFlattenEquiv`, `colMajorFlattenEquiv`, `arrayWeight`: row-major ($\Phi$) and
  column-major array flattenings and total Hamming weight of $m \times n$ binary matrices.
* `boundedWeightArraySet`, `capacity1D`, `capacity2D`, `codeRate2D`, `codeRedundancy2D`,
  `IsCapacityApproaching2D`: the $2\mathrm{D}$ $f$-bounded array set $\mathcal{B}(n; f)$,
  $1\mathrm{D}$ and $2\mathrm{D}$ channel capacities $\mathbf{c}_f$ and $\mathbf{cap}_f$, code
  rate $\mathbf{r}_{\mathcal{C}}$, and redundancy $\mathbf{Re}_{\mathcal{C}}$.
* `IsBoundedWeightEncoder1D`, `IsBoundedWeightEncoder2D`: $1\mathrm{D}$ and $2\mathrm{D}$
  $f$-bounded encoders admitting a left-inverse decoder.
* `redundancyRows`, `payloadRows`: redundancy row count
  $c = \lceil n / f(n) \rceil \lceil \log_2 n + 6 \rceil$ and payload row count $m = n - c$.

## Source correspondence

* `2.tex` (`\label{sec:prelim}`):
  * Line 8: `seqConcat`.
  * Line 11: `bitComplement`, `hammingNorm_bitComplement`.
  * Definition 1 (`\label{def-swap}`, lines 13–20): `swapPrefix`, `swapPrefix_zero`,
    `swapPrefix_of_ge`, `swapPrefix_apply_lt`, `swapPrefix_apply_ge`.
  * Lines 22–26: `IsBigOSeq`, `IsLittleOSeq`, `IsBigOmegaSeq`, `IsLittleOmegaSeq`.
  * Definition 2 (lines 29–32): `IsBoundedWeightSeq`, `boundedWeightSeqSet`.
  * Lines 34–50: `rowMajorFlattenEquiv`, `arrayWeight`, `boundedWeightArraySet`, `capacity1D`,
    `capacity2D`, `codeRate2D`, `codeRedundancy2D`, `IsCapacityApproaching2D`.
  * Definition 3 (`\label{def2}`, lines 58–60): `IsBoundedWeightEncoder2D`.
  * Equation (3) (`\label{eq:new}`, line 144): `redundancyRows`.
* `3.tex` (`\label{mainresult}`):
  * Line 8: `redundancyRows`, `payloadRows`.
  * Line 132: `colMajorFlattenEquiv`.
  * Line 212: `IsBoundedWeightEncoder1D`, `capacity1D`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2509_01240

/-! ### Concatenation, complement, and prefix-swap operations -/

section SequenceOps

/-- Concatenation $\mathbf{x}\mathbf{y}$ of two sequences of lengths $n_1$ and $n_2$. -/
def seqConcat {α : Type*} {n₁ n₂ : ℕ} (x : Fin n₁ → α) (y : Fin n₂ → α) :
    Fin (n₁ + n₂) → α :=
  Fin.append x y

/-- Unfolding lemma for `seqConcat`. -/
theorem seqConcat_def {α : Type*} {n₁ n₂ : ℕ} (x : Fin n₁ → α) (y : Fin n₂ → α) :
    seqConcat x y = Fin.append x y := by
  unfold seqConcat
  rfl

/-- Left-half evaluation of `seqConcat`. -/
@[simp]
theorem seqConcat_castAdd {α : Type*} {n₁ n₂ : ℕ} (x : Fin n₁ → α) (y : Fin n₂ → α)
    (i : Fin n₁) :
    seqConcat x y (Fin.castAdd n₂ i) = x i := by
  rw [seqConcat_def]
  exact Fin.append_left x y i

/-- Right-half evaluation of `seqConcat`. -/
@[simp]
theorem seqConcat_natAdd {α : Type*} {n₁ n₂ : ℕ} (x : Fin n₁ → α) (y : Fin n₂ → α)
    (j : Fin n₂) :
    seqConcat x y (Fin.natAdd n₁ j) = y j := by
  rw [seqConcat_def]
  exact Fin.append_right x y j

/-- Hamming weight of a concatenated sequence equals the sum of the component Hamming weights. -/
@[simp]
theorem hammingNorm_seqConcat {α : Type*} [Zero α] [DecidableEq α] {n₁ n₂ : ℕ}
    (x : Fin n₁ → α) (y : Fin n₂ → α) :
    hammingNorm (seqConcat x y) = hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp

/-- Bitwise complement $\overline{\mathbf{x}}$ of a binary sequence $\mathbf{x} \in \{0,1\}^n$. -/
def bitComplement {n : ℕ} (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ x i + 1

/-- Unfolding lemma for `bitComplement`. -/
theorem bitComplement_def {n : ℕ} (x : Fin n → ZMod 2) :
    bitComplement x = fun i ↦ x i + 1 := by
  unfold bitComplement
  rfl

/-- Pointwise evaluation of `bitComplement`. -/
@[simp]
theorem bitComplement_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    bitComplement x i = x i + 1 := by
  rw [bitComplement_def]

/-- Bitwise complement is an involution. -/
@[simp]
theorem bitComplement_bitComplement {n : ℕ} (x : Fin n → ZMod 2) :
    bitComplement (bitComplement x) = x := by
  ext i
  simp only [bitComplement_apply, add_assoc]
  generalize x i = b
  fin_cases b <;> rfl

/-- The Hamming weight of $\overline{\mathbf{x}}$ equals $n - \mathrm{wt}(\mathbf{x})$. -/
@[simp]
theorem hammingNorm_bitComplement {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm (bitComplement x) = n - hammingNorm x := by
  have hpart : hammingNorm x + hammingNorm (bitComplement x) = n := by
    simp only [hammingNorm, bitComplement_apply, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n,
        ((if x i ≠ 0 then 1 else 0) + (if x i + 1 ≠ 0 then 1 else 0)) = 1 := by
      intro i
      generalize x i = b
      fin_cases b <;> rfl
    simp_rw [h1]
    rw [Finset.sum_const_nat fun _ _ ↦ rfl]
    simp
  omega

/-- Prefix-swap operation $\mathrm{Swap}_t(\mathbf{y}, \mathbf{z})$ replacing the first $t$
entries of $\mathbf{y}$ with the first $t$ entries of $\mathbf{z}$ (Definition 1). -/
def swapPrefix {α : Type*} {n : ℕ} (t : ℕ) (y z : Fin n → α) : Fin n → α :=
  fun i ↦ if i.val < t then z i else y i

/-- Unfolding lemma for `swapPrefix`. -/
theorem swapPrefix_def {α : Type*} {n : ℕ} (t : ℕ) (y z : Fin n → α) :
    swapPrefix t y z = fun i ↦ if i.val < t then z i else y i := by
  unfold swapPrefix
  rfl

/-- Evaluation of `swapPrefix` at an index $i < t$. -/
@[simp]
theorem swapPrefix_apply_lt {α : Type*} {n : ℕ} {t : ℕ} (y z : Fin n → α) {i : Fin n}
    (hi : i.val < t) :
    swapPrefix t y z i = z i := by
  rw [swapPrefix_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Evaluation of `swapPrefix` at an index $t \le i$. -/
@[simp]
theorem swapPrefix_apply_ge {α : Type*} {n : ℕ} {t : ℕ} (y z : Fin n → α) {i : Fin n}
    (hi : t ≤ i.val) :
    swapPrefix t y z i = y i := by
  rw [swapPrefix_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hi)

/-- Swapping $0$ prefix entries leaves the first sequence unchanged. -/
@[simp]
theorem swapPrefix_zero {α : Type*} {n : ℕ} (y z : Fin n → α) :
    swapPrefix 0 y z = y := by
  ext i
  simp

/-- Swapping at least $n$ prefix entries yields the second sequence. -/
@[simp]
theorem swapPrefix_of_ge {α : Type*} {n : ℕ} {t : ℕ} (ht : n ≤ t) (y z : Fin n → α) :
    swapPrefix t y z = z := by
  ext i
  exact swapPrefix_apply_lt y z (Nat.lt_of_lt_of_le i.isLt ht)

/-- Simultaneous prefix-swapping of a pair $(\mathbf{y}, \mathbf{z})$ is an involution. -/
@[simp]
theorem swapPrefix_swapPrefix {α : Type*} {n : ℕ} (t : ℕ) (y z : Fin n → α) :
    swapPrefix t (swapPrefix t y z) (swapPrefix t z y) = y := by
  ext i
  by_cases hi : i.val < t
  · simp [hi]
  · have hge : t ≤ i.val := Nat.not_lt.mp hi
    simp [hge]

/-- Prefix-swapping conserves the sum of Hamming weights of the two sequences. -/
theorem hammingNorm_swapPrefix_add_symm {α : Type*} [Zero α] [DecidableEq α] {n : ℕ}
    (t : ℕ) (y z : Fin n → α) :
    hammingNorm (swapPrefix t y z) + hammingNorm (swapPrefix t z y) =
      hammingNorm y + hammingNorm z := by
  classical
  simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val < t
  · simp [hi, Nat.add_comm]
  · have hge : t ≤ i.val := Nat.not_lt.mp hi
    simp [hge]

end SequenceOps

/-! ### Asymptotic growth relations -/

section Asymptotics

/-- $f = O(g)$ on $\mathbb{N}$: there exist $M > 0$ and $n_0$ such that
$|f(n)| \le M g(n)$ for all $n \ge n_0$. -/
def IsBigOSeq (f g : ℕ → ℝ) : Prop :=
  ∃ M > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, |f n| ≤ M * g n

/-- Characterization lemma for `IsBigOSeq`. -/
theorem isBigOSeq_iff (f g : ℕ → ℝ) :
    IsBigOSeq f g ↔ ∃ M > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, |f n| ≤ M * g n :=
  Iff.rfl

/-- $f = o(g)$ on $\mathbb{N}$: $\lim_{n \to \infty} f(n) / g(n) = 0$. -/
def IsLittleOSeq (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ f n / g n) atTop (nhds 0)

/-- Characterization lemma for `IsLittleOSeq`. -/
theorem isLittleOSeq_iff (f g : ℕ → ℝ) :
    IsLittleOSeq f g ↔ Tendsto (fun n ↦ f n / g n) atTop (nhds 0) :=
  Iff.rfl

/-- $f = \Omega(g)$ on $\mathbb{N}$: there exist $M > 0$ and $n_0$ such that
$f(n) \ge M |g(n)|$ for all $n \ge n_0$. -/
def IsBigOmegaSeq (f g : ℕ → ℝ) : Prop :=
  ∃ M > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, M * |g n| ≤ f n

/-- Characterization lemma for `IsBigOmegaSeq`. -/
theorem isBigOmegaSeq_iff (f g : ℕ → ℝ) :
    IsBigOmegaSeq f g ↔ ∃ M > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, M * |g n| ≤ f n :=
  Iff.rfl

/-- $f = \omega(g)$ on $\mathbb{N}$: $\lim_{n \to \infty} g(n) / f(n) = 0$. -/
def IsLittleOmegaSeq (f g : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ g n / f n) atTop (nhds 0)

/-- Unfolding lemma for `IsLittleOmegaSeq`. -/
theorem isLittleOmegaSeq_def (f g : ℕ → ℝ) :
    IsLittleOmegaSeq f g ↔ Tendsto (fun n ↦ g n / f n) atTop (nhds 0) :=
  Iff.rfl

/-- $f = \omega(g)$ holds if and only if $g = o(f)$. -/
theorem isLittleOmegaSeq_iff_isLittleOSeq (f g : ℕ → ℝ) :
    IsLittleOmegaSeq f g ↔ IsLittleOSeq g f :=
  Iff.rfl

/-- If $f = \omega(g)$ and $f(n) > 0$ eventually, then $g = o(f)$ in Mathlib's
`Asymptotics.IsLittleO` sense. -/
theorem IsLittleOmegaSeq.isLittleO {f g : ℕ → ℝ} (h : IsLittleOmegaSeq f g)
    (hf : ∀ᶠ n in atTop, 0 < f n) :
    g =o[atTop] f := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact h
  · exact hf.mono fun _ hn h0 ↦ absurd h0 (ne_of_gt hn)

end Asymptotics

/-! ### 1D and 2D $f$-bounded codes, capacity, rate, and parameters -/

section BoundedWeightCodes

/-- A binary sequence $\mathbf{x} \in \{0,1\}^n$ is $f$-bounded if
$\mathrm{wt}(\mathbf{x}) \le f(n)$ (Definition 2). -/
def IsBoundedWeightSeq {n : ℕ} (f : ℕ → ℝ) (x : Fin n → ZMod 2) : Prop :=
  (hammingNorm x : ℝ) ≤ f n

/-- Simplification lemma for `IsBoundedWeightSeq`. -/
@[simp]
theorem isBoundedWeightSeq_iff {n : ℕ} (f : ℕ → ℝ) (x : Fin n → ZMod 2) :
    IsBoundedWeightSeq f x ↔ (hammingNorm x : ℝ) ≤ f n :=
  Iff.rfl

/-- The finite set $\mathcal{B}_{1\mathrm{D}}(n; f)$ of all $f$-bounded binary sequences of
length $n$. -/
noncomputable def boundedWeightSeqSet (n : ℕ) (f : ℕ → ℝ) : Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun x ↦ (hammingNorm x : ℝ) ≤ f n

/-- Membership characterization for `boundedWeightSeqSet`. -/
@[simp]
theorem mem_boundedWeightSeqSet {n : ℕ} {f : ℕ → ℝ} {x : Fin n → ZMod 2} :
    x ∈ boundedWeightSeqSet n f ↔ IsBoundedWeightSeq f x := by
  classical
  simp [boundedWeightSeqSet, IsBoundedWeightSeq]

/-- When $0 \le f(n)$, the all-zero sequence is $f$-bounded, so `boundedWeightSeqSet n f` is
nonempty. -/
theorem boundedWeightSeqSet_nonempty {n : ℕ} {f : ℕ → ℝ} (hf : 0 ≤ f n) :
    (boundedWeightSeqSet n f).Nonempty := by
  refine ⟨0, mem_boundedWeightSeqSet.mpr ?_⟩
  simp [IsBoundedWeightSeq, hf]

/-- Row-major flattening equivalence $\Phi : \{0,1\}^{m \times n} \simeq \{0,1\}^{m n}$ reading an
array row by row. -/
def rowMajorFlattenEquiv (m n : ℕ) {α : Type*} :
    Matrix (Fin m) (Fin n) α ≃ (Fin (m * n) → α) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i j := v (finProdFinEquiv (i, j))
  left_inv A := by
    ext i j
    simp
  right_inv v := by
    ext k
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)

/-- Evaluation of `rowMajorFlattenEquiv` at flattened coordinates. -/
@[simp]
theorem rowMajorFlattenEquiv_apply (m n : ℕ) {α : Type*} (A : Matrix (Fin m) (Fin n) α)
    (k : Fin (m * n)) :
    rowMajorFlattenEquiv m n A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  unfold rowMajorFlattenEquiv
  rfl

/-- Evaluation of `(rowMajorFlattenEquiv m n).symm` at matrix coordinates. -/
@[simp]
theorem rowMajorFlattenEquiv_symm_apply (m n : ℕ) {α : Type*} (v : Fin (m * n) → α)
    (i : Fin m) (j : Fin n) :
    (rowMajorFlattenEquiv m n).symm v i j = v (finProdFinEquiv (i, j)) := by
  unfold rowMajorFlattenEquiv
  rfl

/-- Column-major flattening equivalence $\{0,1\}^{m \times n} \simeq \{0,1\}^{m n}$ reading an
array column by column from left to right. -/
def colMajorFlattenEquiv (m n : ℕ) {α : Type*} :
    Matrix (Fin m) (Fin n) α ≃ (Fin (m * n) → α) where
  toFun A k :=
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m n) k)
    A p.2 p.1
  invFun v i j := v (Fin.cast (Nat.mul_comm n m) (finProdFinEquiv (j, i)))
  left_inv A := by
    ext i j
    simp
  right_inv v := by
    ext k
    have h1 := finProdFinEquiv.apply_symm_apply (Fin.cast (Nat.mul_comm m n) k)
    have h2 : Fin.cast (Nat.mul_comm n m)
        (finProdFinEquiv (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m n) k))) = k := by
      rw [h1]
      exact Fin.cast_cast _ _
    exact congrArg v h2

/-- Evaluation of `colMajorFlattenEquiv` at flattened coordinates. -/
@[simp]
theorem colMajorFlattenEquiv_apply (m n : ℕ) {α : Type*} (A : Matrix (Fin m) (Fin n) α)
    (k : Fin (m * n)) :
    colMajorFlattenEquiv m n A k =
      A (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m n) k)).2
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m n) k)).1 := by
  unfold colMajorFlattenEquiv
  rfl

/-- Evaluation of `(colMajorFlattenEquiv m n).symm` at matrix coordinates. -/
@[simp]
theorem colMajorFlattenEquiv_symm_apply (m n : ℕ) {α : Type*} (v : Fin (m * n) → α)
    (i : Fin m) (j : Fin n) :
    (colMajorFlattenEquiv m n).symm v i j =
      v (Fin.cast (Nat.mul_comm n m) (finProdFinEquiv (j, i))) := by
  unfold colMajorFlattenEquiv
  rfl

/-- Total Hamming weight $\mathrm{wt}(A)$ of an $m \times n$ binary matrix. -/
def arrayWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  hammingNorm (rowMajorFlattenEquiv m n A)

/-- Unfolding lemma for `arrayWeight`. -/
theorem arrayWeight_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    arrayWeight A = hammingNorm (rowMajorFlattenEquiv m n A) := by
  unfold arrayWeight
  rfl

/-- Total array weight equals the sum of row Hamming weights. -/
theorem arrayWeight_eq_sum_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    arrayWeight A = ∑ i : Fin m, hammingNorm (A i) := by
  simp only [arrayWeight_def, hammingNorm, Finset.card_filter]
  have hsum :
      (∑ k : Fin (m * n), if rowMajorFlattenEquiv m n A k ≠ 0 then 1 else 0) =
        ∑ p : Fin m × Fin n, if A p.1 p.2 ≠ 0 then 1 else 0 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ by simp
  rw [hsum, Fintype.sum_prod_type]

/-- Total array weight equals the sum of column Hamming weights. -/
theorem arrayWeight_eq_sum_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    arrayWeight A = ∑ j : Fin n, hammingNorm (fun i ↦ A i j) := by
  rw [arrayWeight_eq_sum_rows]
  simp only [hammingNorm, Finset.card_filter]
  exact Finset.sum_comm

/-- Total array weight equals the Hamming weight of its column-major flattening. -/
theorem arrayWeight_eq_hammingNorm_colMajor {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    arrayWeight A = hammingNorm (colMajorFlattenEquiv m n A) := by
  rw [arrayWeight_def]
  let e : Fin (m * n) ≃ Fin (m * n) :=
    (finCongr (Nat.mul_comm m n)).trans
      (finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv))
  have hcomp : colMajorFlattenEquiv m n A = rowMajorFlattenEquiv m n A ∘ e := by
    ext k
    simp [e, colMajorFlattenEquiv_apply, rowMajorFlattenEquiv_apply]
  rw [hcomp]
  exact (Equiv.hammingNorm_comp e (rowMajorFlattenEquiv m n A)).symm

/-- The set $\mathcal{B}(n; f) \subseteq \{0,1\}^{n \times n}$ of $n \times n$ binary arrays
whose rows and columns all have weight at most $f(n)$. -/
noncomputable def boundedWeightArraySet (n : ℕ) (f : ℕ → ℝ) :
    Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  exact Finset.univ.filter fun A ↦
    (∀ i : Fin n, IsBoundedWeightSeq f (A i)) ∧
    (∀ j : Fin n, IsBoundedWeightSeq f (fun i ↦ A i j))

/-- Membership characterization for `boundedWeightArraySet`. -/
@[simp]
theorem mem_boundedWeightArraySet {n : ℕ} {f : ℕ → ℝ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} :
    A ∈ boundedWeightArraySet n f ↔
      (∀ i : Fin n, IsBoundedWeightSeq f (A i)) ∧
      (∀ j : Fin n, IsBoundedWeightSeq f (fun i ↦ A i j)) := by
  classical
  simp [boundedWeightArraySet]

/-- When $0 \le f(n)$, the zero matrix belongs to `boundedWeightArraySet n f`. -/
theorem boundedWeightArraySet_nonempty {n : ℕ} {f : ℕ → ℝ} (hf : 0 ≤ f n) :
    (boundedWeightArraySet n f).Nonempty := by
  refine ⟨0, mem_boundedWeightArraySet.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have h0 : (0 : Matrix (Fin n) (Fin n) (ZMod 2)) i = (0 : Fin n → ZMod 2) := rfl
    rw [isBoundedWeightSeq_iff, h0, hammingNorm_zero, Nat.cast_zero]
    exact hf
  · have h0 : (fun i : Fin n ↦ (0 : Matrix (Fin n) (Fin n) (ZMod 2)) i j) =
        (0 : Fin n → ZMod 2) := rfl
    rw [isBoundedWeightSeq_iff, h0, hammingNorm_zero, Nat.cast_zero]
    exact hf

/-- Rate $\mathbf{r}_{\mathcal{C}} = \frac{1}{n^2} \log_2 |\mathcal{C}|$ of a $2\mathrm{D}$
code $\mathcal{C} \subseteq \{0,1\}^{n \times n}$. -/
noncomputable def codeRate2D (n : ℕ) (C : Finset (Matrix (Fin n) (Fin n) (ZMod 2))) : ℝ :=
  Real.logb 2 (C.card : ℝ) / ((n : ℝ) ^ 2)

/-- Unfolding lemma for `codeRate2D`. -/
theorem codeRate2D_def (n : ℕ) (C : Finset (Matrix (Fin n) (Fin n) (ZMod 2))) :
    codeRate2D n C = Real.logb 2 (C.card : ℝ) / ((n : ℝ) ^ 2) := by
  unfold codeRate2D
  rfl

/-- Redundancy $\mathbf{Re}_{\mathcal{C}} = n^2 - \log_2 |\mathcal{C}|$ (in bits) of a
$2\mathrm{D}$ code $\mathcal{C} \subseteq \{0,1\}^{n \times n}$. -/
noncomputable def codeRedundancy2D (n : ℕ)
    (C : Finset (Matrix (Fin n) (Fin n) (ZMod 2))) : ℝ :=
  (n : ℝ) ^ 2 - Real.logb 2 (C.card : ℝ)

/-- Unfolding lemma for `codeRedundancy2D`. -/
theorem codeRedundancy2D_def (n : ℕ) (C : Finset (Matrix (Fin n) (Fin n) (ZMod 2))) :
    codeRedundancy2D n C = (n : ℝ) ^ 2 - Real.logb 2 (C.card : ℝ) := by
  unfold codeRedundancy2D
  rfl

/-- Channel capacity
$\mathbf{c}_f = \lim_{n \to \infty} \frac{\log_2 |\mathcal{B}_{1\mathrm{D}}(n; f)|}{n}$
of the $1\mathrm{D}$ $f$-bounded constraint. -/
noncomputable def capacity1D (f : ℕ → ℝ) : ℝ :=
  limUnder atTop fun n ↦ Real.logb 2 ((boundedWeightSeqSet n f).card : ℝ) / (n : ℝ)

/-- Unfolding lemma for `capacity1D`. -/
theorem capacity1D_def (f : ℕ → ℝ) :
    capacity1D f = limUnder atTop
      fun n ↦ Real.logb 2 ((boundedWeightSeqSet n f).card : ℝ) / (n : ℝ) := by
  unfold capacity1D
  rfl

/-- Channel capacity $\mathbf{cap}_f = \lim_{n \to \infty} \frac{\log_2 |\mathcal{B}(n; f)|}{n^2}$
of the $2\mathrm{D}$ $f$-bounded constraint. -/
noncomputable def capacity2D (f : ℕ → ℝ) : ℝ :=
  limUnder atTop fun n ↦ Real.logb 2 ((boundedWeightArraySet n f).card : ℝ) / ((n : ℝ) ^ 2)

/-- Unfolding lemma for `capacity2D`. -/
theorem capacity2D_def (f : ℕ → ℝ) :
    capacity2D f = limUnder atTop
      fun n ↦ Real.logb 2 ((boundedWeightArraySet n f).card : ℝ) / ((n : ℝ) ^ 2) := by
  unfold capacity2D
  rfl

/-- A family of $2\mathrm{D}$ $f$-bounded codes $\mathcal{C}_n \subseteq \mathcal{B}(n; f)$ is
capacity-approaching if $\lim_{n \to \infty} \mathbf{r}_{\mathcal{C}_n} = \mathbf{cap}_f$. -/
def IsCapacityApproaching2D (f : ℕ → ℝ)
    (C : ∀ n : ℕ, Finset (Matrix (Fin n) (Fin n) (ZMod 2))) : Prop :=
  (∀ᶠ n in atTop, C n ⊆ boundedWeightArraySet n f) ∧
    Tendsto (fun n ↦ codeRate2D n (C n)) atTop (nhds (capacity2D f))

/-- Characterization lemma for `IsCapacityApproaching2D`. -/
theorem isCapacityApproaching2D_iff (f : ℕ → ℝ)
    (C : ∀ n : ℕ, Finset (Matrix (Fin n) (Fin n) (ZMod 2))) :
    IsCapacityApproaching2D f C ↔
      (∀ᶠ n in atTop, C n ⊆ boundedWeightArraySet n f) ∧
        Tendsto (fun n ↦ codeRate2D n (C n)) atTop (nhds (capacity2D f)) :=
  Iff.rfl

/-- A map $\phi : \{0,1\}^k \to \{0,1\}^n$ is a $1\mathrm{D}$ $f$-bounded encoder if every
codeword $\phi(\mathbf{x})$ is $f$-bounded and there exists a decoder
$\psi : \{0,1\}^n \to \{0,1\}^k$ such that $\psi \circ \phi = \mathrm{id}$. -/
def IsBoundedWeightEncoder1D (n k : ℕ) (f : ℕ → ℝ)
    (enc : (Fin k → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  (∀ x : Fin k → ZMod 2, IsBoundedWeightSeq f (enc x)) ∧
    ∃ dec : (Fin n → ZMod 2) → (Fin k → ZMod 2), Function.LeftInverse dec enc

/-- Characterization lemma for `IsBoundedWeightEncoder1D`. -/
theorem isBoundedWeightEncoder1D_iff (n k : ℕ) (f : ℕ → ℝ)
    (enc : (Fin k → ZMod 2) → (Fin n → ZMod 2)) :
    IsBoundedWeightEncoder1D n k f enc ↔
      (∀ x : Fin k → ZMod 2, IsBoundedWeightSeq f (enc x)) ∧
        ∃ dec : (Fin n → ZMod 2) → (Fin k → ZMod 2), Function.LeftInverse dec enc :=
  Iff.rfl

/-- A map $\mathrm{Enc}_f : \{0,1\}^k \to \{0,1\}^{n \times n}$ is a $2\mathrm{D}$ $f$-bounded
encoder if $\mathrm{Enc}_f(\mathbf{x}) \in \mathcal{B}(n; f)$ for all $\mathbf{x} \in \{0,1\}^k$
and there exists a decoder $\mathrm{Dec}_f : \{0,1\}^{n \times n} \to \{0,1\}^k$ such that
$\mathrm{Dec}_f \circ \mathrm{Enc}_f = \mathrm{id}$ (Definition 3). -/
def IsBoundedWeightEncoder2D (n k : ℕ) (f : ℕ → ℝ)
    (enc : (Fin k → ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ x : Fin k → ZMod 2, enc x ∈ boundedWeightArraySet n f) ∧
    ∃ dec : Matrix (Fin n) (Fin n) (ZMod 2) → (Fin k → ZMod 2), Function.LeftInverse dec enc

/-- Characterization lemma for `IsBoundedWeightEncoder2D`. -/
theorem isBoundedWeightEncoder2D_iff (n k : ℕ) (f : ℕ → ℝ)
    (enc : (Fin k → ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsBoundedWeightEncoder2D n k f enc ↔
      (∀ x : Fin k → ZMod 2, enc x ∈ boundedWeightArraySet n f) ∧
        ∃ dec : Matrix (Fin n) (Fin n) (ZMod 2) → (Fin k → ZMod 2), Function.LeftInverse dec enc :=
  Iff.rfl

/-- The image code $\mathcal{C} = \{\mathrm{Enc}_f(\mathbf{x}) : \mathbf{x} \in \{0,1\}^k\}$
of a $2\mathrm{D}$ $f$-bounded encoder has cardinality $2^k$ and is contained in
$\mathcal{B}(n; f)$. -/
theorem IsBoundedWeightEncoder2D.card_image {n k : ℕ} {f : ℕ → ℝ}
    {enc : (Fin k → ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2)}
    (henc : IsBoundedWeightEncoder2D n k f enc) :
    (Finset.univ.image enc).card = 2 ^ k := by
  rcases (isBoundedWeightEncoder2D_iff n k f enc).mp henc with ⟨_, dec, hinv⟩
  rw [Finset.card_image_of_injective _ hinv.injective]
  simp

/-- The image code of a $2\mathrm{D}$ $f$-bounded encoder is a subset of $\mathcal{B}(n; f)$, and
its rate equals $k / n^2$. -/
theorem IsBoundedWeightEncoder2D.codeRate2D_image {n k : ℕ} {f : ℕ → ℝ}
    {enc : (Fin k → ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2)}
    (henc : IsBoundedWeightEncoder2D n k f enc) :
    Finset.univ.image enc ⊆ boundedWeightArraySet n f ∧
      codeRate2D n (Finset.univ.image enc) = (k : ℝ) / ((n : ℝ) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    exact ((isBoundedWeightEncoder2D_iff n k f enc).mp henc).1 x
  · rw [codeRate2D_def, henc.card_image, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Number of redundancy rows $c = \lceil n / f(n) \rceil \lceil \log_2 n + 6 \rceil$
(Equation (3) / Section 3). -/
noncomputable def redundancyRows (n : ℕ) (f : ℕ → ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) / f n) * Nat.ceil (Real.logb 2 (n : ℝ) + 6)

/-- Unfolding lemma for `redundancyRows`. -/
theorem redundancyRows_def (n : ℕ) (f : ℕ → ℝ) :
    redundancyRows n f = Nat.ceil ((n : ℝ) / f n) * Nat.ceil (Real.logb 2 (n : ℝ) + 6) := by
  unfold redundancyRows
  rfl

/-- Number of payload rows $m = n - c$ encoded using the $1\mathrm{D}$ code. -/
noncomputable def payloadRows (n : ℕ) (f : ℕ → ℝ) : ℕ :=
  n - redundancyRows n f

/-- Unfolding lemma for `payloadRows`. -/
theorem payloadRows_def (n : ℕ) (f : ℕ → ℝ) :
    payloadRows n f = n - redundancyRows n f := by
  unfold payloadRows
  rfl

/-- Whenever $c \le n$, we have $m + c = n$. -/
theorem payloadRows_add_redundancyRows {n : ℕ} {f : ℕ → ℝ} (hc : redundancyRows n f ≤ n) :
    payloadRows n f + redundancyRows n f = n :=
  Nat.sub_add_cancel hc

end BoundedWeightCodes

end Papers.arxiv_2509_01240
