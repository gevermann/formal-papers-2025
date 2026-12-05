module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.toc_v021a009.BinaryConversion
public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.SmallZeros
public import Papers.toc_v021a009.WireReversal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

/-!
# Two-Zero Linear Operators over Commutative Semigroups (Lemma 3.4)

This module formalizes Lemma 3.4 of Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear
Operators*, Theory of Computing, Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`):
every `m × n` `0/1`-matrix with at most two zeroes per row admits a regular circuit of wire size
at most `5 * n + 31 * m` (`≤ 36 * n` for square `n × n` matrices) computing `A x` over every
commutative semigroup, proved via the exact paper induction (`≤ 30 * m` for `m × t` matrices with
exactly two zeroes per row and at least one zero per column).
-/

public section

namespace Papers.toc_v021a009

/-! ## Lemma 3.4: Matrices with at Most Two Zeroes per Row (Commutative Case) -/

/-- Auxiliary regular DAG circuit allowing empty output lists for all-zero submatrix rows during
row/column decompositions of regular circuits. -/
structure RegularDAGOpt (n m : ℕ) where
  /-- Number of internal gates. -/
  numInternal : ℕ
  /-- Ordered nonempty list of input wires for each internal gate. -/
  gateInputs : (g : Fin numInternal) → List (Fin n ⊕ Fin g.val)
  /-- Every internal gate has positive fan-in. -/
  gateInputs_ne_nil : ∀ g, gateInputs g ≠ []
  /-- Ordered (possibly empty) list of input wires for each output gate. -/
  outInputs : Fin m → List (Fin n ⊕ Fin numInternal)

namespace RegularDAGOpt

/-- Total number of wires (edges) in a `RegularDAGOpt`. -/
@[expose] def wireSize {n m : ℕ} (C : RegularDAGOpt n m) : ℕ :=
  (∑ g : Fin C.numInternal, (C.gateInputs g).length) +
    (∑ i : Fin m, (C.outInputs i).length)

theorem wireSize_eq {n m : ℕ} (C : RegularDAGOpt n m) :
    C.wireSize =
      (∑ g : Fin C.numInternal, (C.gateInputs g).length) +
        (∑ i : Fin m, (C.outInputs i).length) := rfl

/-- Number of directed paths from input `j` to internal gate `k`. -/
def internalPathCount {n m : ℕ} (C : RegularDAGOpt n m) (j : Fin n) :
    (k : ℕ) → k < C.numInternal → ℕ
  | k, hk =>
    ((C.gateInputs ⟨k, hk⟩).map fun w ↦
      match w with
      | .inl j' => if j' = j then 1 else 0
      | .inr p => C.internalPathCount j p.val (lt_trans p.isLt hk)).sum
termination_by k _ => k

theorem internalPathCount_eq {n m : ℕ} (C : RegularDAGOpt n m) (j : Fin n)
    (k : ℕ) (hk : k < C.numInternal) :
    C.internalPathCount j k hk =
      ((C.gateInputs ⟨k, hk⟩).map fun w ↦
        match w with
        | .inl j' => if j' = j then 1 else 0
        | .inr p => C.internalPathCount j p.val (lt_trans p.isLt hk)).sum := by
  conv_lhs => rw [internalPathCount]
  rfl

/-- Number of directed paths from input `j` to a wire `Fin n ⊕ Fin C.numInternal`. -/
@[expose] def wirePathCount {n m : ℕ} (C : RegularDAGOpt n m) (j : Fin n) :
    Fin n ⊕ Fin C.numInternal → ℕ
  | .inl j' => if j' = j then 1 else 0
  | .inr g => C.internalPathCount j g.val g.isLt

theorem wirePathCount_inl {n m : ℕ} (C : RegularDAGOpt n m) (j j' : Fin n) :
    C.wirePathCount j (.inl j') = if j' = j then 1 else 0 := rfl

theorem wirePathCount_inr {n m : ℕ} (C : RegularDAGOpt n m) (j : Fin n) (g : Fin C.numInternal) :
    C.wirePathCount j (.inr g) = C.internalPathCount j g.val g.isLt := rfl

/-- Number of directed paths from input `j` to output `i`. -/
@[expose] def outPathCount {n m : ℕ} (C : RegularDAGOpt n m) (i : Fin m) (j : Fin n) : ℕ :=
  ((C.outInputs i).map (C.wirePathCount j)).sum

theorem outPathCount_eq {n m : ℕ} (C : RegularDAGOpt n m) (i : Fin m) (j : Fin n) :
    C.outPathCount i j = ((C.outInputs i).map (C.wirePathCount j)).sum := rfl

/-- Regularity of `C : RegularDAGOpt n m` for a `0/1`-matrix `A`. -/
@[expose] def IsRegularFor {n m : ℕ} (C : RegularDAGOpt n m) (A : Matrix (Fin m) (Fin n) Bool) :
    Prop :=
  ∀ i j, C.outPathCount i j = if A i j then 1 else 0

/-- Convert a regular `RegularDAGOpt` for a matrix with nonempty rows into a
`SemigroupDAGCircuit`. -/
def toSemigroupDAG {n m : ℕ} (C : RegularDAGOpt n m) (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) (hreg : C.IsRegularFor A) : SemigroupDAGCircuit n m where
  numInternal := C.numInternal
  gateInputs := C.gateInputs
  gateInputs_ne_nil := C.gateInputs_ne_nil
  outInputs := C.outInputs
  outInputs_ne_nil := fun i hnil ↦ by
    obtain ⟨j, hj⟩ := hA i
    have hr := hreg i j
    simp [outPathCount, hnil, hj] at hr

theorem wireSize_toSemigroupDAG {n m : ℕ} (C : RegularDAGOpt n m)
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) (hreg : C.IsRegularFor A) :
    (C.toSemigroupDAG A hA hreg).wireSize = C.wireSize := by
  rw [SemigroupDAGCircuit.wireSize_eq]
  rfl

theorem isRegularFor_toSemigroupDAG {n m : ℕ} (C : RegularDAGOpt n m)
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A) (hreg : C.IsRegularFor A) :
    (C.toSemigroupDAG A hA hreg).IsRegularFor A := by
  have hint : ∀ (j : Fin n) (k : ℕ) (hk₁ : k < (C.toSemigroupDAG A hA hreg).numInternal)
      (hk₂ : k < C.numInternal),
      (C.toSemigroupDAG A hA hreg).internalPathCount j k hk₁ = C.internalPathCount j k hk₂ := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk₁ hk₂
      rw [SemigroupDAGCircuit.internalPathCount_eq (C.toSemigroupDAG A hA hreg) j k hk₁,
        internalPathCount_eq C j k hk₂]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hk₁) (lt_trans p.isLt hk₂)
  intro i j
  rw [SemigroupDAGCircuit.outPathCount_eq, ← hreg i j, outPathCount]
  change ((C.outInputs i).map ((C.toSemigroupDAG A hA hreg).wirePathCount j)).sum = _
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  cases w with
  | inl j' => exact SemigroupDAGCircuit.wirePathCount_inl (C.toSemigroupDAG A hA hreg) j j'
  | inr g =>
    rw [SemigroupDAGCircuit.wirePathCount_inr (C.toSemigroupDAG A hA hreg) j g]
    exact hint j g.val g.isLt g.isLt

/-- Embed a `SemigroupDAGCircuit` into `RegularDAGOpt`. -/
def ofSemigroupDAG {n m : ℕ} (C : SemigroupDAGCircuit n m) : RegularDAGOpt n m where
  numInternal := C.numInternal
  gateInputs := C.gateInputs
  gateInputs_ne_nil := C.gateInputs_ne_nil
  outInputs := C.outInputs

theorem wireSize_ofSemigroupDAG {n m : ℕ} (C : SemigroupDAGCircuit n m) :
    (ofSemigroupDAG C).wireSize = C.wireSize := by
  rw [SemigroupDAGCircuit.wireSize_eq]
  rfl

theorem isRegularFor_ofSemigroupDAG {n m : ℕ} (C : SemigroupDAGCircuit n m)
    (A : Matrix (Fin m) (Fin n) Bool) (hreg : C.IsRegularFor A) :
    (ofSemigroupDAG C).IsRegularFor A := by
  have hint : ∀ (j : Fin n) (k : ℕ) (hk₁ : k < (ofSemigroupDAG C).numInternal)
      (hk₂ : k < C.numInternal),
      (ofSemigroupDAG C).internalPathCount j k hk₁ = C.internalPathCount j k hk₂ := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk₁ hk₂
      rw [internalPathCount_eq (ofSemigroupDAG C) j k hk₁,
        SemigroupDAGCircuit.internalPathCount_eq C j k hk₂]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hk₁) (lt_trans p.isLt hk₂)
  intro i j
  rw [← hreg i j, SemigroupDAGCircuit.outPathCount_eq, outPathCount]
  change ((C.outInputs i).map ((ofSemigroupDAG C).wirePathCount j)).sum =
    ((C.outInputs i).map (C.wirePathCount j)).sum
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  cases w with
  | inl j' => exact (SemigroupDAGCircuit.wirePathCount_inl C j j').symm
  | inr g =>
    have h1 : C.wirePathCount j (.inr ⟨g.val, g.isLt⟩) = C.internalPathCount j g.val g.isLt :=
      SemigroupDAGCircuit.wirePathCount_inr C j ⟨g.val, g.isLt⟩
    exact (hint j g.val g.isLt g.isLt).trans h1.symm

/-- Disjoint union of two circuits on partitioned row sets `e : Fin m ≃ Fin m₁ ⊕ Fin m₂`. -/
def rowUnion {n m m₁ m₂ : ℕ} (e : Fin m ≃ Fin m₁ ⊕ Fin m₂)
    (C₁ : RegularDAGOpt n m₁) (C₂ : RegularDAGOpt n m₂) : RegularDAGOpt n m where
  numInternal := C₁.numInternal + C₂.numInternal
  gateInputs := fun g ↦
    if h : g.val < C₁.numInternal then
      C₁.gateInputs ⟨g.val, h⟩
    else
      let k₂ := g.val - C₁.numInternal
      have hk₂ : k₂ < C₂.numInternal := by have := g.isLt; omega
      (C₂.gateInputs ⟨k₂, hk₂⟩).map fun (w : Fin n ⊕ Fin k₂) ↦
        match w with
        | .inl j => .inl j
        | .inr p => .inr ⟨C₁.numInternal + p.val, by have hp := p.isLt; omega⟩
  gateInputs_ne_nil := fun g ↦ by
    split_ifs with h
    · exact C₁.gateInputs_ne_nil _
    · simpa using C₂.gateInputs_ne_nil _
  outInputs := fun i ↦
    match e i with
    | .inl i₁ =>
      (C₁.outInputs i₁).map fun w ↦
        match w with
        | .inl j => .inl j
        | .inr g => .inr ⟨g.val, by have := g.isLt; omega⟩
    | .inr i₂ =>
      (C₂.outInputs i₂).map fun w ↦
        match w with
        | .inl j => .inl j
        | .inr g => .inr ⟨C₁.numInternal + g.val, by have := g.isLt; omega⟩

theorem wireSize_rowUnion {n m m₁ m₂ : ℕ} (e : Fin m ≃ Fin m₁ ⊕ Fin m₂)
    (C₁ : RegularDAGOpt n m₁) (C₂ : RegularDAGOpt n m₂) :
    (rowUnion e C₁ C₂).wireSize = C₁.wireSize + C₂.wireSize := by
  dsimp only [wireSize]
  have hg :
      (∑ g : Fin (rowUnion e C₁ C₂).numInternal, ((rowUnion e C₁ C₂).gateInputs g).length) =
      (∑ g : Fin C₁.numInternal, (C₁.gateInputs g).length) +
      (∑ g : Fin C₂.numInternal, (C₂.gateInputs g).length) := by
    change (∑ g : Fin (C₁.numInternal + C₂.numInternal),
      ((rowUnion e C₁ C₂).gateInputs g).length) = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only [rowUnion]
      simp only [Fin.val_castAdd, g.isLt, ↓reduceDIte]
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hnot : ¬ (C₁.numInternal + g.val < C₁.numInternal) := by omega
      dsimp only [rowUnion]
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, List.length_map]
      have hidx : (⟨C₁.numInternal + g.val - C₁.numInternal,
          by have := g.isLt; omega⟩ : Fin C₂.numInternal) = g :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      exact congrArg (fun g' : Fin C₂.numInternal ↦ (C₂.gateInputs g').length) hidx
  have ho :
      (∑ i : Fin m, ((rowUnion e C₁ C₂).outInputs i).length) =
      (∑ i : Fin m₁, (C₁.outInputs i).length) + (∑ i : Fin m₂, (C₂.outInputs i).length) := by
    let f : Fin m₁ ⊕ Fin m₂ → ℕ :=
      Sum.elim (fun i₁ ↦ (C₁.outInputs i₁).length) (fun i₂ ↦ (C₂.outInputs i₂).length)
    have hsum : (∑ i : Fin m₁, (C₁.outInputs i).length) +
        (∑ i : Fin m₂, (C₂.outInputs i).length) = ∑ x : Fin m₁ ⊕ Fin m₂, f x :=
      (Fintype.sum_sum_type f).symm
    rw [hsum]
    refine Fintype.sum_equiv e _ f fun i ↦ ?_
    dsimp only [rowUnion, f]
    cases e i <;> simp
  rw [hg, ho]; omega

theorem isRegularFor_rowUnion {n m m₁ m₂ : ℕ} (e : Fin m ≃ Fin m₁ ⊕ Fin m₂)
    (A : Matrix (Fin m) (Fin n) Bool)
    (C₁ : RegularDAGOpt n m₁) (C₂ : RegularDAGOpt n m₂)
    (h₁ : C₁.IsRegularFor fun i₁ j ↦ A (e.symm (.inl i₁)) j)
    (h₂ : C₂.IsRegularFor fun i₂ j ↦ A (e.symm (.inr i₂)) j) :
    (rowUnion e C₁ C₂).IsRegularFor A := by
  let U := rowUnion e C₁ C₂
  have hnum : U.numInternal = C₁.numInternal + C₂.numInternal := rfl
  have hint1 : ∀ (j : Fin n) (k : ℕ) (hk : k < C₁.numInternal),
      U.internalPathCount j k (by rw [hnum]; omega) = C₁.internalPathCount j k hk := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [internalPathCount_eq, internalPathCount_eq]
      have hgi : U.gateInputs ⟨k, by rw [hnum]; omega⟩ = C₁.gateInputs ⟨k, hk⟩ := by
        dsimp only [U, rowUnion]
        simp only [hk, ↓reduceDIte]
      rw [hgi]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hk)
  have hint2 : ∀ (j : Fin n) (k : ℕ) (hk : k < C₂.numInternal),
      U.internalPathCount j (C₁.numInternal + k) (by rw [hnum]; omega) =
        C₂.internalPathCount j k hk := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [internalPathCount_eq, internalPathCount_eq]
      have hnot : ¬ (C₁.numInternal + k < C₁.numInternal) := by omega
      have hsub : C₁.numInternal + k - C₁.numInternal = k := Nat.add_sub_cancel_left _ _
      have hgi : U.gateInputs ⟨C₁.numInternal + k, by rw [hnum]; omega⟩ =
          (C₂.gateInputs ⟨k, hk⟩).map fun (w : Fin n ⊕ Fin k) ↦
            match w with
            | .inl j' => .inl j'
            | .inr p => .inr ⟨C₁.numInternal + p.val, by dsimp only; have := p.isLt; omega⟩ := by
        dsimp only [U, rowUnion]
        simp only [hnot, ↓reduceDIte]
        have haux : ∀ (a : ℕ) (ha : a = k) (h1 : a < C₂.numInternal),
            (C₂.gateInputs ⟨a, h1⟩).map (fun (w : Fin n ⊕ Fin a) ↦
              match w with
              | .inl j' => (.inl j' : Fin n ⊕ Fin (C₁.numInternal + k))
              | .inr p => .inr ⟨C₁.numInternal + p.val, by have := p.isLt; omega⟩) =
            (C₂.gateInputs ⟨k, hk⟩).map (fun (w : Fin n ⊕ Fin k) ↦
              match w with
              | .inl j' => (.inl j' : Fin n ⊕ Fin (C₁.numInternal + k))
              | .inr p => .inr ⟨C₁.numInternal + p.val, by have := p.isLt; omega⟩) := by
          rintro _ rfl _; rfl
        exact haux (C₁.numInternal + k - C₁.numInternal) hsub (by omega)
      rw [hgi, List.map_map]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hk)
  intro i j
  rw [outPathCount]
  cases he : e i with
  | inl i₁ =>
    have hi : e.symm (.inl i₁) = i := by rw [← he, Equiv.symm_apply_apply]
    have h1 := h₁ i₁ j
    simp only [hi] at h1
    rw [← h1, outPathCount]
    have ho : U.outInputs i =
        (C₁.outInputs i₁).map fun w ↦
          match w with
          | .inl j' => .inl j'
          | .inr g => .inr ⟨g.val, by rw [hnum]; have := g.isLt; omega⟩ := by
      change (match e i with | .inl i₁ => _ | .inr i₂ => _) = _
      rw [he]
      rfl
    rw [ho, List.map_map]
    congr 1
    refine List.map_congr_left fun w _ ↦ ?_
    cases w with
    | inl _ => rfl
    | inr g => exact hint1 j g.val g.isLt
  | inr i₂ =>
    have hi : e.symm (.inr i₂) = i := by rw [← he, Equiv.symm_apply_apply]
    have h2 := h₂ i₂ j
    simp only [hi] at h2
    rw [← h2, outPathCount]
    have ho : U.outInputs i =
        (C₂.outInputs i₂).map fun w ↦
          match w with
          | .inl j' => .inl j'
          | .inr g => .inr ⟨C₁.numInternal + g.val, by rw [hnum]; have := g.isLt; omega⟩ := by
      change (match e i with | .inl i₁ => _ | .inr i₂ => _) = _
      rw [he]
      rfl
    rw [ho, List.map_map]
    congr 1
    refine List.map_congr_left fun w _ ↦ ?_
    cases w with
    | inl _ => rfl
    | inr g => exact hint2 j g.val g.isLt

/-- Disjoint union of two circuits on partitioned column sets `e : Fin n ≃ Fin n₁ ⊕ Fin n₂`. -/
def colUnion {n n₁ n₂ m : ℕ} (e : Fin n ≃ Fin n₁ ⊕ Fin n₂)
    (C₁ : RegularDAGOpt n₁ m) (C₂ : RegularDAGOpt n₂ m) : RegularDAGOpt n m where
  numInternal := C₁.numInternal + C₂.numInternal
  gateInputs := fun g ↦
    if h : g.val < C₁.numInternal then
      (C₁.gateInputs ⟨g.val, h⟩).map fun (w : Fin n₁ ⊕ Fin g.val) ↦
        match w with
        | .inl j₁ => .inl (e.symm (.inl j₁))
        | .inr p => .inr p
    else
      let k₂ := g.val - C₁.numInternal
      have hk₂ : k₂ < C₂.numInternal := by have := g.isLt; omega
      (C₂.gateInputs ⟨k₂, hk₂⟩).map fun (w : Fin n₂ ⊕ Fin k₂) ↦
        match w with
        | .inl j₂ => .inl (e.symm (.inr j₂))
        | .inr p => .inr ⟨C₁.numInternal + p.val, by have hp := p.isLt; omega⟩
  gateInputs_ne_nil := fun g ↦ by
    split_ifs with h
    · simpa using C₁.gateInputs_ne_nil _
    · simpa using C₂.gateInputs_ne_nil _
  outInputs := fun i ↦
    ((C₁.outInputs i).map fun w ↦
      match w with
      | .inl j₁ => .inl (e.symm (.inl j₁))
      | .inr g => .inr ⟨g.val, by have := g.isLt; omega⟩) ++
    ((C₂.outInputs i).map fun w ↦
      match w with
      | .inl j₂ => .inl (e.symm (.inr j₂))
      | .inr g => .inr ⟨C₁.numInternal + g.val, by have := g.isLt; omega⟩)

theorem wireSize_colUnion {n n₁ n₂ m : ℕ} (e : Fin n ≃ Fin n₁ ⊕ Fin n₂)
    (C₁ : RegularDAGOpt n₁ m) (C₂ : RegularDAGOpt n₂ m) :
    (colUnion e C₁ C₂).wireSize = C₁.wireSize + C₂.wireSize := by
  dsimp only [wireSize]
  have hg :
      (∑ g : Fin (colUnion e C₁ C₂).numInternal, ((colUnion e C₁ C₂).gateInputs g).length) =
      (∑ g : Fin C₁.numInternal, (C₁.gateInputs g).length) +
      (∑ g : Fin C₂.numInternal, (C₂.gateInputs g).length) := by
    change (∑ g : Fin (C₁.numInternal + C₂.numInternal),
      ((colUnion e C₁ C₂).gateInputs g).length) = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only [colUnion]
      simp only [Fin.val_castAdd, g.isLt, ↓reduceDIte, List.length_map]
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hnot : ¬ (C₁.numInternal + g.val < C₁.numInternal) := by omega
      dsimp only [colUnion]
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, List.length_map]
      have hidx : (⟨C₁.numInternal + g.val - C₁.numInternal,
          by have := g.isLt; omega⟩ : Fin C₂.numInternal) = g :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      exact congrArg (fun g' : Fin C₂.numInternal ↦ (C₂.gateInputs g').length) hidx
  have ho :
      (∑ i : Fin m, ((colUnion e C₁ C₂).outInputs i).length) =
      (∑ i : Fin m, (C₁.outInputs i).length) + (∑ i : Fin m, (C₂.outInputs i).length) := by
    dsimp only [colUnion]
    simp only [List.length_append, List.length_map, Finset.sum_add_distrib]
  rw [hg, ho]; omega

theorem isRegularFor_colUnion {n n₁ n₂ m : ℕ} (e : Fin n ≃ Fin n₁ ⊕ Fin n₂)
    (A : Matrix (Fin m) (Fin n) Bool)
    (C₁ : RegularDAGOpt n₁ m) (C₂ : RegularDAGOpt n₂ m)
    (h₁ : C₁.IsRegularFor fun i j₁ ↦ A i (e.symm (.inl j₁)))
    (h₂ : C₂.IsRegularFor fun i j₂ ↦ A i (e.symm (.inr j₂))) :
    (colUnion e C₁ C₂).IsRegularFor A := by
  let U := colUnion e C₁ C₂
  have hnum : U.numInternal = C₁.numInternal + C₂.numInternal := rfl
  have hint1 : ∀ (j : Fin n) (k : ℕ) (hk : k < C₁.numInternal),
      U.internalPathCount j k (by rw [hnum]; omega) =
        match e j with
        | .inl j₁ => C₁.internalPathCount j₁ k hk
        | .inr _ => 0 := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [internalPathCount_eq]
      have hgi : U.gateInputs ⟨k, by rw [hnum]; omega⟩ =
          (C₁.gateInputs ⟨k, hk⟩).map fun (w : Fin n₁ ⊕ Fin k) ↦
            match w with
            | .inl j₁ => .inl (e.symm (.inl j₁))
            | .inr p => .inr p := by
        dsimp only [U, colUnion]
        simp only [hk, ↓reduceDIte]
        exact List.map_congr_left fun w _ ↦ by cases w <;> rfl
      rw [hgi, List.map_map]
      cases hej : e j with
      | inl j₁ =>
        dsimp only
        rw [internalPathCount_eq]
        congr 1
        refine List.map_congr_left fun w _ ↦ ?_
        cases w with
        | inl j₁' =>
          have hiff : e.symm (.inl j₁') = j ↔ j₁' = j₁ := by
            constructor
            · intro h
              have := congrArg e h
              rw [Equiv.apply_symm_apply, hej] at this
              exact Sum.inl.inj this
            · intro h; subst h; rw [← hej, Equiv.symm_apply_apply]
          simp [hiff]
        | inr p =>
          have := ih p.val p.isLt (lt_trans p.isLt hk)
          rw [hej] at this
          exact this
      | inr j₂ =>
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        cases w with
        | inl j₁' =>
          have hne : e.symm (.inl j₁') ≠ j := by
            intro h
            have := congrArg e h
            rw [Equiv.apply_symm_apply, hej] at this
            cases this
          simp [hne]
        | inr p =>
          have := ih p.val p.isLt (lt_trans p.isLt hk)
          rw [hej] at this
          exact this
  have hint2 : ∀ (j : Fin n) (k : ℕ) (hk : k < C₂.numInternal),
      U.internalPathCount j (C₁.numInternal + k) (by rw [hnum]; omega) =
        match e j with
        | .inl _ => 0
        | .inr j₂ => C₂.internalPathCount j₂ k hk := by
    intro j k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [internalPathCount_eq]
      have hnot : ¬ (C₁.numInternal + k < C₁.numInternal) := by omega
      have hsub : C₁.numInternal + k - C₁.numInternal = k := Nat.add_sub_cancel_left _ _
      have hgi : U.gateInputs ⟨C₁.numInternal + k, by rw [hnum]; omega⟩ =
          (C₂.gateInputs ⟨k, hk⟩).map fun (w : Fin n₂ ⊕ Fin k) ↦
            match w with
            | .inl j₂ => .inl (e.symm (.inr j₂))
            | .inr p => .inr ⟨C₁.numInternal + p.val, by dsimp only; have := p.isLt; omega⟩ := by
        dsimp only [U, colUnion]
        simp only [hnot, ↓reduceDIte]
        have haux : ∀ (a : ℕ) (ha : a = k) (h1 : a < C₂.numInternal),
            (C₂.gateInputs ⟨a, h1⟩).map (fun (w : Fin n₂ ⊕ Fin a) ↦
              match w with
              | .inl j₂ => (.inl (e.symm (.inr j₂)) : Fin n ⊕ Fin (C₁.numInternal + k))
              | .inr p => .inr ⟨C₁.numInternal + p.val, by have := p.isLt; omega⟩) =
            (C₂.gateInputs ⟨k, hk⟩).map (fun (w : Fin n₂ ⊕ Fin k) ↦
              match w with
              | .inl j₂ => (.inl (e.symm (.inr j₂)) : Fin n ⊕ Fin (C₁.numInternal + k))
              | .inr p => .inr ⟨C₁.numInternal + p.val, by have := p.isLt; omega⟩) := by
          rintro _ rfl _; rfl
        exact haux (C₁.numInternal + k - C₁.numInternal) hsub (by omega)
      rw [hgi, List.map_map]
      cases hej : e j with
      | inl j₁ =>
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        cases w with
        | inl j₂' =>
          have hne : e.symm (.inr j₂') ≠ j := by
            intro h
            have := congrArg e h
            rw [Equiv.apply_symm_apply, hej] at this
            cases this
          simp [hne]
        | inr p =>
          have := ih p.val p.isLt (lt_trans p.isLt hk)
          rw [hej] at this
          exact this
      | inr j₂ =>
        dsimp only
        rw [internalPathCount_eq]
        congr 1
        refine List.map_congr_left fun w _ ↦ ?_
        cases w with
        | inl j₂' =>
          have hiff : e.symm (.inr j₂') = j ↔ j₂' = j₂ := by
            constructor
            · intro h
              have := congrArg e h
              rw [Equiv.apply_symm_apply, hej] at this
              exact Sum.inr.inj this
            · intro h; subst h; rw [← hej, Equiv.symm_apply_apply]
          simp [hiff]
        | inr p =>
          have := ih p.val p.isLt (lt_trans p.isLt hk)
          rw [hej] at this
          exact this
  intro i j
  rw [outPathCount]
  have hout : U.outInputs i =
      ((C₁.outInputs i).map fun w ↦
        match w with
        | .inl j₁ => .inl (e.symm (.inl j₁))
        | .inr g => .inr ⟨g.val, by rw [hnum]; have := g.isLt; omega⟩) ++
      ((C₂.outInputs i).map fun w ↦
        match w with
        | .inl j₂ => .inl (e.symm (.inr j₂))
        | .inr g => .inr ⟨C₁.numInternal + g.val, by rw [hnum]; have := g.isLt; omega⟩) := rfl
  rw [hout, List.map_append, List.sum_append, List.map_map, List.map_map]
  cases hej : e j with
  | inl j₁ =>
    have hj : e.symm (.inl j₁) = j := by rw [← hej, Equiv.symm_apply_apply]
    have h1 := h₁ i j₁
    simp only [hj] at h1
    have hpart1 :
        ((C₁.outInputs i).map (U.wirePathCount j ∘ fun w ↦
          match w with
          | .inl j₁' => .inl (e.symm (.inl j₁'))
          | .inr g => .inr ⟨g.val, by rw [hnum]; have := g.isLt; omega⟩)).sum =
          C₁.outPathCount i j₁ := by
      rw [outPathCount]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl j₁' =>
        have hiff : e.symm (.inl j₁') = j ↔ j₁' = j₁ := by
          constructor
          · intro h
            have := congrArg e h
            rw [Equiv.apply_symm_apply, hej] at this
            exact Sum.inl.inj this
          · intro h; subst h; exact hj
        simp [wirePathCount, hiff]
      | inr g =>
        have := hint1 j g.val g.isLt
        rw [hej] at this
        exact this
    have hpart2 :
        ((C₂.outInputs i).map (U.wirePathCount j ∘ fun w ↦
          match w with
          | .inl j₂' => .inl (e.symm (.inr j₂'))
          | .inr g => .inr ⟨C₁.numInternal + g.val, by rw [hnum]; have := g.isLt; omega⟩)).sum =
          0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
      cases w with
      | inl j₂' =>
        have hne : e.symm (.inr j₂') ≠ j := by
          intro h; have := congrArg e h; rw [Equiv.apply_symm_apply, hej] at this; cases this
        simp [wirePathCount, hne]
      | inr g =>
        have := hint2 j g.val g.isLt
        rw [hej] at this
        exact this
    rw [hpart1, hpart2, add_zero, h1]
  | inr j₂ =>
    have hj : e.symm (.inr j₂) = j := by rw [← hej, Equiv.symm_apply_apply]
    have h2 := h₂ i j₂
    simp only [hj] at h2
    have hpart1 :
        ((C₁.outInputs i).map (U.wirePathCount j ∘ fun w ↦
          match w with
          | .inl j₁' => .inl (e.symm (.inl j₁'))
          | .inr g => .inr ⟨g.val, by rw [hnum]; have := g.isLt; omega⟩)).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
      cases w with
      | inl j₁' =>
        have hne : e.symm (.inl j₁') ≠ j := by
          intro h; have := congrArg e h; rw [Equiv.apply_symm_apply, hej] at this; cases this
        simp [wirePathCount, hne]
      | inr g =>
        have := hint1 j g.val g.isLt
        rw [hej] at this
        exact this
    have hpart2 :
        ((C₂.outInputs i).map (U.wirePathCount j ∘ fun w ↦
          match w with
          | .inl j₂' => .inl (e.symm (.inr j₂'))
          | .inr g => .inr ⟨C₁.numInternal + g.val, by rw [hnum]; have := g.isLt; omega⟩)).sum =
          C₂.outPathCount i j₂ := by
      rw [outPathCount]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl j₂' =>
        have hiff : e.symm (.inr j₂') = j ↔ j₂' = j₂ := by
          constructor
          · intro h
            have := congrArg e h
            rw [Equiv.apply_symm_apply, hej] at this
            exact Sum.inr.inj this
          · intro h; subst h; exact hj
        simp [wirePathCount, hiff]
      | inr g =>
        have := hint2 j g.val g.isLt
        rw [hej] at this
        exact this
    rw [hpart1, hpart2, zero_add, h2]

/-- Regular circuit computing an all-one `m × k` matrix in `≤ k + m` wires (1 shared gate). -/
def allOnes (k m : ℕ) : RegularDAGOpt k m :=
  if hk : k = 0 then
    { numInternal := 0
      gateInputs := fun g ↦ g.elim0
      gateInputs_ne_nil := fun g ↦ g.elim0
      outInputs := fun _ ↦ [] }
  else
    { numInternal := 1
      gateInputs := fun _ ↦ (List.finRange k).map Sum.inl
      gateInputs_ne_nil := fun _ h ↦ by
        have hl := congrArg List.length h
        simp only [List.length_map, List.length_finRange, List.length_nil] at hl
        exact hk hl
      outInputs := fun _ ↦ [.inr ⟨0, Nat.zero_lt_one⟩] }

theorem wireSize_allOnes_le (k m : ℕ) : (allOnes k m).wireSize ≤ k + m := by
  dsimp only [allOnes]
  split_ifs with hk
  · subst hk; simp [wireSize]
  · simp [wireSize]

theorem isRegularFor_allOnes (k m : ℕ) :
    (allOnes k m).IsRegularFor (fun _ _ ↦ true) := by
  dsimp only [allOnes]
  split_ifs with hk
  · subst hk; intro _ j; exact j.elim0
  · intro i j
    simp only [outPathCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      wirePathCount, ↓reduceIte]
    rw [internalPathCount_eq]
    change (((List.finRange k).map Sum.inl).map fun w ↦ _).sum = 1
    rw [List.map_map]
    have hsum : ∀ (l : List (Fin k)),
        (l.map fun j' ↦ if j' = j then 1 else 0).sum = l.count j := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
        split_ifs <;> omega
    have h1 : ((List.finRange k).map fun x : Fin k ↦ if x = j then 1 else 0).sum =
        (List.finRange k).count j := hsum (List.finRange k)
    change ((List.finRange k).map fun x : Fin k ↦ if x = j then 1 else 0).sum = 1
    rw [h1, List.Nodup.count (List.nodup_finRange k)]
    simp

/-- Helper converting Lemma 3.3 to `RegularDAGOpt` (also handling all-zero rows when `n ≤ 1`). -/
private theorem lemma_3_3_opt {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hz : ∀ i : Fin m, rowZeroCount A i ≤ 1) :
    ∃ C : RegularDAGOpt n m, C.IsRegularFor A ∧ C.wireSize ≤ 4 * n + 2 * m := by
  classical
  let p : Fin m → Prop := fun i ↦ ∃ j : Fin n, A i j = true
  let eRow : Fin m ≃ Fin (Fintype.card {i : Fin m // p i}) ⊕
      Fin (Fintype.card {i : Fin m // ¬ p i}) :=
    (Equiv.sumCompl p).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  let m₁ := Fintype.card {i : Fin m // p i}
  let m₂ := Fintype.card {i : Fin m // ¬ p i}
  have hm_eq : m₁ + m₂ = m := by
    have := Fintype.card_congr eRow
    simp only [Fintype.card_fin, Fintype.card_sum] at this
    exact this.symm
  let A₁ : Matrix (Fin m₁) (Fin n) Bool := fun i₁ j ↦ A (eRow.symm (.inl i₁)) j
  have hA₁ : HasNonemptyRows A₁ := fun i₁ ↦ by
    change p ((Equiv.sumCompl p) (.inl ((Fintype.equivFin _).symm i₁)))
    exact ((Fintype.equivFin _).symm i₁).2
  have hz₁ : ∀ i₁, rowZeroCount A₁ i₁ ≤ 1 := fun i₁ ↦ by
    rw [rowZeroCount_eq]
    have h0 := hz (eRow.symm (.inl i₁))
    rwa [rowZeroCount_eq] at h0
  obtain ⟨C₁dag, _, hreg₁, hsz₁, _⟩ := lemma_3_3_dag.{0} A₁ hA₁ hz₁
  let C₂ : RegularDAGOpt n m₂ :=
    { numInternal := 0
      gateInputs := fun g ↦ g.elim0
      gateInputs_ne_nil := fun g ↦ g.elim0
      outInputs := fun _ ↦ [] }
  have hreg₂ : C₂.IsRegularFor fun i₂ j ↦ A (eRow.symm (.inr i₂)) j := by
    intro i₂ j
    have hnot : ¬ p (eRow.symm (.inr i₂)) := by
      change ¬ p ((Equiv.sumCompl p) (.inr ((Fintype.equivFin _).symm i₂)))
      exact ((Fintype.equivFin _).symm i₂).2
    have hf : A (eRow.symm (.inr i₂)) j = false := by
      by_contra h
      exact hnot ⟨j, Bool.eq_true_of_not_eq_false h⟩
    simp [C₂, outPathCount, hf]
  refine ⟨rowUnion eRow (ofSemigroupDAG C₁dag) C₂,
    isRegularFor_rowUnion eRow A _ _ (isRegularFor_ofSemigroupDAG C₁dag A₁ hreg₁) hreg₂, ?_⟩
  rw [wireSize_rowUnion, wireSize_ofSemigroupDAG]
  have hsz₂ : C₂.wireSize = 0 := by simp [C₂, wireSize]
  omega

/-- Averaging step in Lemma 3.4: for any `m × t` matrix with 2 zeroes per row, some 2-coloring
of the columns splits at least `m / 2` rows (i.e. `2 * |S| ≥ m`). -/
private theorem exists_split_coloring {m t : ℕ} (B : Matrix (Fin m) (Fin t) Bool)
    (hz : ∀ r : Fin m, rowZeroCount B r = 2) :
    ∃ f : Fin t → Bool,
      m ≤ 2 * (Finset.univ.filter fun r : Fin m ↦
        (Finset.univ.filter fun c : Fin t ↦ B r c = false ∧ f c = true).card = 1).card := by
  classical
  let isSplit (f : Fin t → Bool) (r : Fin m) : Prop :=
    (Finset.univ.filter fun c : Fin t ↦ B r c = false ∧ f c = true).card = 1
  have hrow_half : ∀ r : Fin m,
      2 * (Finset.univ.filter fun f : Fin t → Bool ↦ isSplit f r).card =
        Fintype.card (Fin t → Bool) := by
    intro r
    have hcard2 : (Finset.univ.filter fun c : Fin t ↦ B r c = false).card = 2 := by
      rw [← rowZeroCount_eq]; exact hz r
    obtain ⟨c₁, c₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hc₁ : B r c₁ = false := by
      have : c₁ ∈ Finset.univ.filter (fun c : Fin t ↦ B r c = false) := by rw [hpair]; simp
      exact (Finset.mem_filter.mp this).2
    have hc₂ : B r c₂ = false := by
      have : c₂ ∈ Finset.univ.filter (fun c : Fin t ↦ B r c = false) := by rw [hpair]; simp
      exact (Finset.mem_filter.mp this).2
    have hisSplit_iff : ∀ f : Fin t → Bool, isSplit f r ↔ f c₁ ≠ f c₂ := by
      intro f
      have hset : (Finset.univ.filter fun c : Fin t ↦ B r c = false ∧ f c = true) =
          ({c₁, c₂} : Finset (Fin t)).filter (fun c ↦ f c = true) := by
        ext c
        have hmem : B r c = false ↔ c = c₁ ∨ c = c₂ := by
          have := Finset.ext_iff.mp hpair c
          simpa using this
        simp [hmem]
      dsimp only [isSplit]
      rw [hset]
      cases h1 : f c₁ <;> cases h2 : f c₂
      · have : ({c₁, c₂} : Finset (Fin t)).filter (fun c ↦ f c = true) = ∅ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]; rintro (rfl | rfl) <;> simp [h1, h2]
        simp [this]
      · have : ({c₁, c₂} : Finset (Fin t)).filter (fun c ↦ f c = true) = {c₂} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hc⟩
            · simp [h1] at hc
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h2⟩
        simp [this]
      · have : ({c₁, c₂} : Finset (Fin t)).filter (fun c ↦ f c = true) = {c₁} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hc⟩
            · rfl
            · simp [h2] at hc
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩
        simp [this]
      · have : ({c₁, c₂} : Finset (Fin t)).filter (fun c ↦ f c = true) = {c₁, c₂} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro (rfl | rfl) <;> assumption
        simp [this, Finset.card_pair hne]
    let flip : (Fin t → Bool) → (Fin t → Bool) := fun f ↦ Function.update f c₁ (!f c₁)
    have hflip_inv : ∀ f, flip (flip f) = f := by
      intro f; ext c
      by_cases hc : c = c₁
      · subst hc; simp [flip]
      · simp [flip, hc]
    have hflip_swap : ∀ f, isSplit (flip f) r ↔ ¬ isSplit f r := by
      intro f
      rw [hisSplit_iff, hisSplit_iff]
      simp [flip, hne.symm]
    let s := Finset.univ.filter fun f : Fin t → Bool ↦ isSplit f r
    let s' := Finset.univ.filter fun f : Fin t → Bool ↦ ¬ isSplit f r
    have hcard_eq : s.card = s'.card := by
      refine Finset.card_bij (fun f _ ↦ flip f) ?_ ?_ ?_
      · intro f hf
        simp only [s', Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h ↦ (hflip_swap f).mp h (Finset.mem_filter.mp hf).2
      · intro a _ b _ hab
        have := congrArg flip hab
        rwa [hflip_inv, hflip_inv] at this
      · intro f hf
        refine ⟨flip f, ?_, hflip_inv f⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hflip_swap f).mpr (Finset.mem_filter.mp hf).2
    have hadd : s.card + s'.card = Fintype.card (Fin t → Bool) := by
      simpa [s, s'] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin t → Bool))) (p := fun f ↦ isSplit f r)
    change 2 * s.card = Fintype.card (Fin t → Bool)
    omega
  have hsum :
      2 * ∑ f : Fin t → Bool, (Finset.univ.filter fun r : Fin m ↦ isSplit f r).card =
        m * Fintype.card (Fin t → Bool) := by
    have hswap :
        ∑ f : Fin t → Bool, (Finset.univ.filter fun r : Fin m ↦ isSplit f r).card =
          ∑ r : Fin m, (Finset.univ.filter fun f : Fin t → Bool ↦ isSplit f r).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc
      ∑ r : Fin m, 2 * (Finset.univ.filter fun f : Fin t → Bool ↦ isSplit f r).card
          = ∑ _ : Fin m, Fintype.card (Fin t → Bool) :=
            Finset.sum_congr rfl fun r _ ↦ hrow_half r
      _ = m * Fintype.card (Fin t → Bool) := by simp
  by_contra hnone
  push Not at hnone
  have hlt :
      2 * ∑ f : Fin t → Bool, (Finset.univ.filter fun r : Fin m ↦ isSplit f r).card <
        m * Fintype.card (Fin t → Bool) := by
    rw [Finset.mul_sum]
    have hne : (Finset.univ : Finset (Fin t → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
    calc
      ∑ f : Fin t → Bool, 2 * (Finset.univ.filter fun r : Fin m ↦ isSplit f r).card
          < ∑ _ : Fin t → Bool, m := Finset.sum_lt_sum_of_nonempty hne fun f _ ↦ hnone f
      _ = m * Fintype.card (Fin t → Bool) := by simp [mul_comm]
  omega

/-- Core induction of Lemma 3.4: any `m × t` matrix with exactly 2 zeroes in every row and at least
1 zero in every column has a regular circuit of wire size at most `30 * m`. -/
private theorem lemma_3_4_core :
    ∀ (m t : ℕ) (B : Matrix (Fin m) (Fin t) Bool),
      (∀ r : Fin m, rowZeroCount B r = 2) →
      (∀ c : Fin t, ∃ r : Fin m, B r c = false) →
      ∃ C : RegularDAGOpt t m, C.IsRegularFor B ∧ C.wireSize ≤ 30 * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t B hrow2 hcol1
    classical
    by_cases hm : m = 0
    · subst hm
      have ht : t = 0 := by
        by_contra hne
        obtain ⟨r, _⟩ := hcol1 ⟨0, Nat.pos_of_ne_zero hne⟩
        exact r.elim0
      subst ht
      exact ⟨{ numInternal := 0, gateInputs := fun g ↦ g.elim0,
               gateInputs_ne_nil := fun g ↦ g.elim0, outInputs := fun i ↦ i.elim0 },
        fun i ↦ i.elim0, by simp [wireSize]⟩
    · have ht_le : t ≤ 2 * m := by
        have h1 : t ≤ zeroCount B := by
          have hsum : zeroCount B =
              ∑ c : Fin t, (Finset.univ.filter fun r : Fin m ↦ B r c = false).card := by
            rw [zeroCount_eq_sum_rowZeroCount]
            simp_rw [rowZeroCount_eq, Finset.card_filter]
            exact Finset.sum_comm
          rw [hsum]
          calc
            t = ∑ _ : Fin t, 1 := by simp
            _ ≤ ∑ c : Fin t, (Finset.univ.filter fun r : Fin m ↦ B r c = false).card := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              obtain ⟨r, hr⟩ := hcol1 c
              exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        have h2 : zeroCount B = 2 * m := by
          rw [zeroCount_eq_sum_rowZeroCount]
          simp [hrow2, mul_comm]
        omega
      obtain ⟨f, hf⟩ := exists_split_coloring B hrow2
      let pSplit : Fin m → Prop := fun r ↦
        (Finset.univ.filter fun c : Fin t ↦ B r c = false ∧ f c = true).card = 1
      let eRow : Fin m ≃ Fin (Fintype.card {r : Fin m // pSplit r}) ⊕
          Fin (Fintype.card {r : Fin m // ¬ pSplit r}) :=
        (Equiv.sumCompl pSplit).symm.trans
          (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
      let sCard := Fintype.card {r : Fin m // pSplit r}
      let nCard := Fintype.card {r : Fin m // ¬ pSplit r}
      have hcard_sum : sCard + nCard = m := by
        have := Fintype.card_congr eRow
        simp only [Fintype.card_fin, Fintype.card_sum] at this
        exact this.symm
      have hsCard_ge : m ≤ 2 * sCard := by
        have hsc : sCard = (Finset.univ.filter fun r : Fin m ↦ pSplit r).card :=
          Fintype.card_subtype _
        rw [hsc]
        exact hf
      have hnCard_lt : nCard < m := by omega
      have hnCard_half : 2 * nCard ≤ m := by omega
      -- Part 1: S × B_C via column split P = {f = true} ⊔ Q = {f = false}
      let eColPQ : Fin t ≃ Fin (Fintype.card {c : Fin t // f c = true}) ⊕
          Fin (Fintype.card {c : Fin t // ¬ f c = true}) :=
        (Equiv.sumCompl (fun c : Fin t ↦ f c = true)).symm.trans
          (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
      let pCard := Fintype.card {c : Fin t // f c = true}
      let qCard := Fintype.card {c : Fin t // ¬ f c = true}
      have hpq_sum : pCard + qCard = t := by
        have := Fintype.card_congr eColPQ
        simp only [Fintype.card_fin, Fintype.card_sum] at this
        exact this.symm
      let B_S : Matrix (Fin sCard) (Fin t) Bool := fun i c ↦ B (eRow.symm (.inl i)) c
      let B_SP : Matrix (Fin sCard) (Fin pCard) Bool := fun i c ↦ B_S i (eColPQ.symm (.inl c))
      let B_SQ : Matrix (Fin sCard) (Fin qCard) Bool := fun i c ↦ B_S i (eColPQ.symm (.inr c))
      have hsp_eq : ∀ i : Fin sCard, rowZeroCount B_SP i = 1 := by
        intro i
        let r := eRow.symm (.inl i)
        have hrSplit : pSplit r := by
          change pSplit ((Equiv.sumCompl pSplit) (.inl ((Fintype.equivFin _).symm i)))
          exact ((Fintype.equivFin _).symm i).2
        rw [rowZeroCount_eq]
        have hcard_eq : (Finset.univ.filter fun c : Fin pCard ↦ B_SP i c = false).card =
            (Finset.univ.filter fun c : Fin t ↦ B r c = false ∧ f c = true).card := by
          refine Finset.card_bij (fun c _ ↦ eColPQ.symm (.inl c)) ?_ ?_ ?_
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            refine ⟨hc, ?_⟩
            change f ((Equiv.sumCompl (fun c : Fin t ↦ f c = true))
              (.inl ((Fintype.equivFin _).symm c))) = true
            exact ((Fintype.equivFin _).symm c).2
          · intro a _ b _ hab
            exact Sum.inl.inj (eColPQ.symm.injective hab)
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            have hce : eColPQ.symm (.inl ((Fintype.equivFin _) ⟨c, hc.2⟩)) = c := by
              simp [eColPQ]
            refine ⟨(Fintype.equivFin _) ⟨c, hc.2⟩, ?_, hce⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, B_SP, B_S, hce]
            exact hc.1
        rw [hcard_eq, hrSplit]
      have hz_SP : ∀ i, rowZeroCount B_SP i ≤ 1 := fun i ↦ le_of_eq (hsp_eq i)
      have hz_SQ : ∀ i, rowZeroCount B_SQ i ≤ 1 := by
        intro i
        let r := eRow.symm (.inl i)
        have htotal : rowZeroCount B_SP i + rowZeroCount B_SQ i = rowZeroCount B r := by
          rw [rowZeroCount_eq, rowZeroCount_eq, rowZeroCount_eq]
          simp_rw [Finset.card_filter]
          let g : Fin pCard ⊕ Fin qCard → ℕ :=
            Sum.elim (fun c ↦ if B_SP i c = false then 1 else 0)
              (fun c ↦ if B_SQ i c = false then 1 else 0)
          have hsum : (∑ c : Fin pCard, if B_SP i c = false then 1 else 0) +
              (∑ c : Fin qCard, if B_SQ i c = false then 1 else 0) =
              ∑ x : Fin pCard ⊕ Fin qCard, g x := (Fintype.sum_sum_type g).symm
          rw [hsum]
          refine Fintype.sum_equiv eColPQ.symm g _ fun x ↦ ?_
          cases x <;> rfl
        have h1 := hsp_eq i
        have hr2 := hrow2 r
        omega
      obtain ⟨C_SP, hreg_SP, hsz_SP⟩ := lemma_3_3_opt B_SP hz_SP
      obtain ⟨C_SQ, hreg_SQ, hsz_SQ⟩ := lemma_3_3_opt B_SQ hz_SQ
      let C_S := colUnion eColPQ C_SP C_SQ
      have hreg_S : C_S.IsRegularFor B_S :=
        isRegularFor_colUnion eColPQ B_S C_SP C_SQ hreg_SP hreg_SQ
      have hsz_S : C_S.wireSize ≤ 4 * t + 4 * sCard := by
        rw [wireSize_colUnion]; omega
      -- Part 2: N × B_C via column split X (≥1 zero in N) ⊔ Y (all-one in N)
      let B_N : Matrix (Fin nCard) (Fin t) Bool := fun i c ↦ B (eRow.symm (.inr i)) c
      let pColX : Fin t → Prop := fun c ↦ ∃ i : Fin nCard, B_N i c = false
      let eColXY : Fin t ≃ Fin (Fintype.card {c : Fin t // pColX c}) ⊕
          Fin (Fintype.card {c : Fin t // ¬ pColX c}) :=
        (Equiv.sumCompl pColX).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
      let xCard := Fintype.card {c : Fin t // pColX c}
      let yCard := Fintype.card {c : Fin t // ¬ pColX c}
      have hxy_sum : xCard + yCard = t := by
        have := Fintype.card_congr eColXY
        simp only [Fintype.card_fin, Fintype.card_sum] at this
        exact this.symm
      let B_NX : Matrix (Fin nCard) (Fin xCard) Bool := fun i c ↦ B_N i (eColXY.symm (.inl c))
      let B_NY : Matrix (Fin nCard) (Fin yCard) Bool := fun i c ↦ B_N i (eColXY.symm (.inr c))
      have hrow2_NX : ∀ i, rowZeroCount B_NX i = 2 := by
        intro i
        have htotal : rowZeroCount B_NX i + rowZeroCount B_NY i =
            rowZeroCount B (eRow.symm (.inr i)) := by
          rw [rowZeroCount_eq, rowZeroCount_eq, rowZeroCount_eq]
          simp_rw [Finset.card_filter]
          let g : Fin xCard ⊕ Fin yCard → ℕ :=
            Sum.elim (fun c ↦ if B_NX i c = false then 1 else 0)
              (fun c ↦ if B_NY i c = false then 1 else 0)
          have hsum : (∑ c : Fin xCard, if B_NX i c = false then 1 else 0) +
              (∑ c : Fin yCard, if B_NY i c = false then 1 else 0) =
              ∑ x : Fin xCard ⊕ Fin yCard, g x := (Fintype.sum_sum_type g).symm
          rw [hsum]
          refine Fintype.sum_equiv eColXY.symm g _ fun x ↦ ?_
          cases x <;> rfl
        have hy0 : rowZeroCount B_NY i = 0 := by
          rw [rowZeroCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _ hfalse
          have hnot : ¬ pColX (eColXY.symm (.inr c)) := by
            change ¬ pColX ((Equiv.sumCompl pColX) (.inr ((Fintype.equivFin _).symm c)))
            exact ((Fintype.equivFin _).symm c).2
          exact hnot ⟨i, hfalse⟩
        have hr2 := hrow2 (eRow.symm (.inr i))
        omega
      have hcol1_NX : ∀ c : Fin xCard, ∃ i : Fin nCard, B_NX i c = false := fun c ↦ by
        change pColX ((Equiv.sumCompl pColX) (.inl ((Fintype.equivFin _).symm c)))
        exact ((Fintype.equivFin _).symm c).2
      obtain ⟨C_NX, hreg_NX, hsz_NX⟩ := ih nCard hnCard_lt xCard B_NX hrow2_NX hcol1_NX
      let C_NY := allOnes yCard nCard
      have hreg_NY : C_NY.IsRegularFor fun i c ↦ B_N i (eColXY.symm (.inr c)) := by
        have hall : (fun i (c : Fin yCard) ↦ B_N i (eColXY.symm (.inr c))) = fun _ _ ↦ true := by
          funext i c
          have hnot : ¬ pColX (eColXY.symm (.inr c)) := by
            change ¬ pColX ((Equiv.sumCompl pColX) (.inr ((Fintype.equivFin _).symm c)))
            exact ((Fintype.equivFin _).symm c).2
          by_contra hne
          exact hnot ⟨i, Bool.eq_false_iff.mpr hne⟩
        rw [hall]
        exact isRegularFor_allOnes yCard nCard
      let C_N := colUnion eColXY C_NX C_NY
      have hreg_N : C_N.IsRegularFor B_N :=
        isRegularFor_colUnion eColXY B_N C_NX C_NY hreg_NX hreg_NY
      have hsz_N : C_N.wireSize ≤ 30 * nCard + yCard + nCard := by
        rw [wireSize_colUnion]
        have hny : C_NY.wireSize ≤ yCard + nCard := wireSize_allOnes_le yCard nCard
        omega
      refine ⟨rowUnion eRow C_S C_N, isRegularFor_rowUnion eRow B C_S C_N hreg_S hreg_N, ?_⟩
      rw [wireSize_rowUnion]
      omega

end RegularDAGOpt

/-- **Lemma 3.4 (explicit regular DAG)**: any `m × n` `0/1`-matrix with nonempty rows and at most
two zeroes in every row admits a regular `SemigroupDAGCircuit` of wire size at most `5 * n + 31 * m`
(`≤ 36 * n` for square `n × n` matrices) computing `A x` over every commutative semigroup `S`. -/
theorem lemma_3_4_dag {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (hz : ∀ i : Fin m, rowZeroCount A i ≤ 2) :
    ∃ C : SemigroupDAGCircuit n m,
      C.IsRegularFor A ∧
      C.wireSize ≤ 5 * n + 31 * m ∧
      ∀ (S : Type*) [CommSemigroup S], C.ComputesMatrix (S := S) A hA := by
  classical
  let pLe1 : Fin m → Prop := fun i ↦ rowZeroCount A i ≤ 1
  let eRow : Fin m ≃ Fin (Fintype.card {i : Fin m // pLe1 i}) ⊕
      Fin (Fintype.card {i : Fin m // ¬ pLe1 i}) :=
    (Equiv.sumCompl pLe1).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  let m₁ := Fintype.card {i : Fin m // pLe1 i}
  let m₂ := Fintype.card {i : Fin m // ¬ pLe1 i}
  have hm_sum : m₁ + m₂ = m := by
    have := Fintype.card_congr eRow
    simp only [Fintype.card_fin, Fintype.card_sum] at this
    exact this.symm
  let A₁ : Matrix (Fin m₁) (Fin n) Bool := fun i j ↦ A (eRow.symm (.inl i)) j
  let A₂ : Matrix (Fin m₂) (Fin n) Bool := fun i j ↦ A (eRow.symm (.inr i)) j
  have hz₁ : ∀ i, rowZeroCount A₁ i ≤ 1 := fun i ↦ by
    rw [rowZeroCount_eq]
    have h0 : rowZeroCount A (eRow.symm (.inl i)) ≤ 1 := ((Fintype.equivFin _).symm i).2
    rwa [rowZeroCount_eq] at h0
  obtain ⟨C₁, hreg₁, hsz₁⟩ := RegularDAGOpt.lemma_3_3_opt A₁ hz₁
  -- Split columns of A₂ into C₁' (≥ 1 zero in A₂) ⊔ C₀' (all-one in A₂)
  let pCol1 : Fin n → Prop := fun j ↦ ∃ i : Fin m₂, A₂ i j = false
  let eCol : Fin n ≃ Fin (Fintype.card {j : Fin n // pCol1 j}) ⊕
      Fin (Fintype.card {j : Fin n // ¬ pCol1 j}) :=
    (Equiv.sumCompl pCol1).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  let n₁ := Fintype.card {j : Fin n // pCol1 j}
  let n₀ := Fintype.card {j : Fin n // ¬ pCol1 j}
  have hn_sum : n₁ + n₀ = n := by
    have := Fintype.card_congr eCol
    simp only [Fintype.card_fin, Fintype.card_sum] at this
    exact this.symm
  let A₂₁ : Matrix (Fin m₂) (Fin n₁) Bool := fun i j ↦ A₂ i (eCol.symm (.inl j))
  let A₂₀ : Matrix (Fin m₂) (Fin n₀) Bool := fun i j ↦ A₂ i (eCol.symm (.inr j))
  have hrow2 : ∀ i : Fin m₂, rowZeroCount A₂₁ i = 2 := by
    intro i
    have htotal : rowZeroCount A₂₁ i + rowZeroCount A₂₀ i =
        rowZeroCount A (eRow.symm (.inr i)) := by
      rw [rowZeroCount_eq, rowZeroCount_eq, rowZeroCount_eq]
      simp_rw [Finset.card_filter]
      let g : Fin n₁ ⊕ Fin n₀ → ℕ :=
        Sum.elim (fun j ↦ if A₂₁ i j = false then 1 else 0)
          (fun j ↦ if A₂₀ i j = false then 1 else 0)
      have hsum : (∑ j : Fin n₁, if A₂₁ i j = false then 1 else 0) +
          (∑ j : Fin n₀, if A₂₀ i j = false then 1 else 0) =
          ∑ x : Fin n₁ ⊕ Fin n₀, g x := (Fintype.sum_sum_type g).symm
      rw [hsum]
      refine Fintype.sum_equiv eCol.symm g _ fun x ↦ ?_
      cases x <;> rfl
    have h0 : rowZeroCount A₂₀ i = 0 := by
      rw [rowZeroCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hfalse
      have hnot : ¬ pCol1 (eCol.symm (.inr j)) := by
        change ¬ pCol1 ((Equiv.sumCompl pCol1) (.inr ((Fintype.equivFin _).symm j)))
        exact ((Fintype.equivFin _).symm j).2
      exact hnot ⟨i, hfalse⟩
    have hle := hz (eRow.symm (.inr i))
    have hnot1 : ¬ pLe1 (eRow.symm (.inr i)) := by
      change ¬ pLe1 ((Equiv.sumCompl pLe1) (.inr ((Fintype.equivFin _).symm i)))
      exact ((Fintype.equivFin _).symm i).2
    dsimp only [pLe1] at hnot1
    omega
  have hcol1 : ∀ j : Fin n₁, ∃ i : Fin m₂, A₂₁ i j = false := fun j ↦ by
    change pCol1 ((Equiv.sumCompl pCol1) (.inl ((Fintype.equivFin _).symm j)))
    exact ((Fintype.equivFin _).symm j).2
  obtain ⟨C₂₁, hreg₂₁, hsz₂₁⟩ := RegularDAGOpt.lemma_3_4_core m₂ n₁ A₂₁ hrow2 hcol1
  let C₂₀ := RegularDAGOpt.allOnes n₀ m₂
  have hreg₂₀ : C₂₀.IsRegularFor fun i j ↦ A₂ i (eCol.symm (.inr j)) := by
    have hall : (fun i (j : Fin n₀) ↦ A₂ i (eCol.symm (.inr j))) = fun _ _ ↦ true := by
      funext i j
      have hnot : ¬ pCol1 (eCol.symm (.inr j)) := by
        change ¬ pCol1 ((Equiv.sumCompl pCol1) (.inr ((Fintype.equivFin _).symm j)))
        exact ((Fintype.equivFin _).symm j).2
      by_contra hne
      exact hnot ⟨i, Bool.eq_false_iff.mpr hne⟩
    rw [hall]
    exact RegularDAGOpt.isRegularFor_allOnes n₀ m₂
  let C₂ := RegularDAGOpt.colUnion eCol C₂₁ C₂₀
  have hreg₂ : C₂.IsRegularFor A₂ :=
    RegularDAGOpt.isRegularFor_colUnion eCol A₂ C₂₁ C₂₀ hreg₂₁ hreg₂₀
  let Copt := RegularDAGOpt.rowUnion eRow C₁ C₂
  have hregOpt : Copt.IsRegularFor A :=
    RegularDAGOpt.isRegularFor_rowUnion eRow A C₁ C₂ hreg₁ hreg₂
  let C := Copt.toSemigroupDAG A hA hregOpt
  have hregC : C.IsRegularFor A := Copt.isRegularFor_toSemigroupDAG A hA hregOpt
  refine ⟨C, hregC, ?_, fun S _ ↦ hregC.computesMatrix hA⟩
  rw [Copt.wireSize_toSemigroupDAG A hA hregOpt, RegularDAGOpt.wireSize_rowUnion,
    RegularDAGOpt.wireSize_colUnion]
  have hsz₂₀ : C₂₀.wireSize ≤ n₀ + m₂ := RegularDAGOpt.wireSize_allOnes_le n₀ m₂
  omega

/-- **Lemma 3.4**: for any commutative semigroup `S` and any `m × n` `0/1`-matrix `A` with at most
two zeroes in every row, `linearOpComplexity S A hA ≤ 5 * n + 31 * m` (`≤ 36 * n` for square
`n × n` matrices). -/
theorem lemma_3_4 (S : Type*) [CommSemigroup S] {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) (hz : ∀ i : Fin m, rowZeroCount A i ≤ 2) :
    linearOpComplexity S A hA ≤ 5 * n + 31 * m := by
  obtain ⟨C, _, hsz, hcomp⟩ := lemma_3_4_dag A hA hz
  exact (linearOpComplexity_le_of_circuit C (hcomp S)).trans hsz


end Papers.toc_v021a009
