module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Wenig, Paul G. Rump, Mark Blacher,
   Joachim Giesen, "The Syntax and Semantics of einsum", arXiv:2509.20020,
   https://arxiv.org/abs/2509.20020. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Core Definitions: Tensors, Syntax, and Semantics of `einsum`

This module formalizes Sections 2–4 of Maurice Wenig, Paul G. Rump, Mark Blacher, and
Joachim Giesen, *"The Syntax and Semantics of einsum"* (`arXiv:2509.20020`):

- **Section 2 (`sec:terminology`)**: Multi-index positions (`Pos`), tensors (`Tensor`),
  scalars, constant tensors, all-ones tensors, and delta tensors (`Tensor.delta`).
- **Section 3 (`sec:syntax`)**: `einsum` expressions (`EinsumExpr`), used index symbol sets
  (`EinsumExpr.usedSymbols`), syntactic validity constraints I–III (`EinsumExpr.Valid`),
  and uniquely determined per-symbol axis lengths (`EinsumExpr.axisLen`).
- **Section 4 (`sec:semantics`)**: Global positions (`GlobalPos`), index-string projections
  (`proj`), the semantics of `einsum` over an arbitrary commutative semiring
  (`EinsumExpr.eval`), elementwise aggregation (`Tensor.agg`), and α-renaming invariance
  (`EinsumExpr.eval_mapSymbols_of_injOn`).
-/

public section

namespace Papers.arxiv_2509_20020

/-! ### Section 2: Positions and Tensors -/

/-- A multi-index position `(x₁, ..., xₒ) ∈ [d₁] × ... × [dₒ]` for a tensor of shape `shape`
(0-indexed via `Fin`). For `shape = []`, this is a singleton representing the empty tuple `()`. -/
public abbrev Pos (shape : List ℕ) : Type :=
  (k : Fin shape.length) → Fin shape[k]

/-- Cast a multi-index position along a propositional equality of shapes. -/
@[expose] public def Pos.cast {s₁ s₂ : List ℕ} (h : s₁ = s₂) (x : Pos s₁) : Pos s₂ :=
  fun k => Fin.cast (by subst h; rfl) (x (Fin.cast (by subst h; rfl) k))

/-- Casting a position preserves every coordinate's natural-number value. -/
@[simp] theorem Pos.cast_val {s₁ s₂ : List ℕ} (h : s₁ = s₂) (x : Pos s₁) (k : Fin s₂.length) :
    (Pos.cast h x k : ℕ) = (x ⟨k.1, h ▸ k.2⟩ : ℕ) := by
  subst h
  rfl

/-- Casting along `rfl` is the identity. -/
@[simp] theorem Pos.cast_rfl {s : List ℕ} (x : Pos s) : Pos.cast rfl x = x :=
  rfl

/-- Composition of two shape casts. -/
@[simp] theorem Pos.cast_cast {s₁ s₂ s₃ : List ℕ} (h₁ : s₁ = s₂) (h₂ : s₂ = s₃) (x : Pos s₁) :
    Pos.cast h₂ (Pos.cast h₁ x) = Pos.cast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

/-- Two positions of the same shape are equal if all coordinate values agree. -/
theorem Pos.eq_of_val_eq {s : List ℕ} {x y : Pos s}
    (h : ∀ k : Fin s.length, (x k : ℕ) = (y k : ℕ)) : x = y :=
  funext fun k => Fin.ext (h k)

/-- Evaluating a position at equal coordinate indices yields equal natural-number values. -/
theorem Pos.val_congr {s : List ℕ} (x : Pos s) {j k : Fin s.length} (h : (j : ℕ) = (k : ℕ)) :
    (x j : ℕ) = (x k : ℕ) := by
  have hjk : j = k := Fin.ext h
  subst hjk
  rfl

/-- Shape casting is injective. -/
theorem Pos.cast_injective {s₁ s₂ : List ℕ} (h : s₁ = s₂) :
    Function.Injective (Pos.cast h) := by
  subst h
  exact Function.injective_id

/-- Extract the first `s₁.length` coordinates from a position of shape `s₁ ++ s₂`. -/
@[expose] public def Pos.fstHalf {s₁ s₂ : List ℕ} (x : Pos (s₁ ++ s₂)) : Pos s₁ :=
  fun k =>
    have hk : k.1 < (s₁ ++ s₂).length := by
      simp only [List.length_append]
      omega
    Fin.cast (List.getElem_append_left k.2) (x ⟨k.1, hk⟩)

/-- Extract the last `s₂.length` coordinates from a position of shape `s₁ ++ s₂`. -/
@[expose] public def Pos.sndHalf {s₁ s₂ : List ℕ} (x : Pos (s₁ ++ s₂)) : Pos s₂ :=
  fun k =>
    have hk : s₁.length + k.1 < (s₁ ++ s₂).length := by
      simp only [List.length_append]
      omega
    have heq : (s₁ ++ s₂)[s₁.length + k.1] = s₂[k] := by
      rw [List.getElem_append_right (Nat.le_add_right s₁.length k.1)]
      simp only [Nat.add_sub_cancel_left]
      rfl
    Fin.cast heq (x ⟨s₁.length + k.1, hk⟩)

/-- Coordinate value of `Pos.fstHalf`. -/
@[simp] theorem Pos.fstHalf_val {s₁ s₂ : List ℕ} (x : Pos (s₁ ++ s₂)) (k : Fin s₁.length) :
    (Pos.fstHalf x k : ℕ) =
      (x ⟨k.1, by simp only [List.length_append]; omega⟩ : ℕ) :=
  rfl

/-- Coordinate value of `Pos.sndHalf`. -/
@[simp] theorem Pos.sndHalf_val {s₁ s₂ : List ℕ} (x : Pos (s₁ ++ s₂)) (k : Fin s₂.length) :
    (Pos.sndHalf x k : ℕ) =
      (x ⟨s₁.length + k.1, by simp only [List.length_append]; omega⟩ : ℕ) :=
  rfl

/-- Concatenate two positions of shapes `s₁` and `s₂` into a position of shape `s₁ ++ s₂`. -/
@[expose] public def Pos.append {s₁ s₂ : List ℕ} (p : Pos s₁) (q : Pos s₂) : Pos (s₁ ++ s₂) :=
  fun k =>
    if h : k.1 < s₁.length then
      Fin.cast (List.getElem_append_left h).symm (p ⟨k.1, h⟩)
    else
      have hle : s₁.length ≤ k.1 := Nat.le_of_not_lt h
      have hsub : k.1 - s₁.length < s₂.length := by
        have hk := k.2
        simp only [List.length_append] at hk
        omega
      Fin.cast (List.getElem_append_right hle).symm (q ⟨k.1 - s₁.length, hsub⟩)

/-- `Pos.fstHalf` of `Pos.append` recovers the first position. -/
@[simp] theorem Pos.fstHalf_append {s₁ s₂ : List ℕ} (p : Pos s₁) (q : Pos s₂) :
    Pos.fstHalf (Pos.append p q) = p := by
  apply Pos.eq_of_val_eq
  intro k
  simp [Pos.fstHalf, Pos.append, k.2]

/-- `Pos.sndHalf` of `Pos.append` recovers the second position. -/
@[simp] theorem Pos.sndHalf_append {s₁ s₂ : List ℕ} (p : Pos s₁) (q : Pos s₂) :
    Pos.sndHalf (Pos.append p q) = q := by
  apply Pos.eq_of_val_eq
  intro k
  have hnot : ¬ s₁.length + k.1 < s₁.length := Nat.not_lt.mpr (Nat.le_add_right s₁.length k.1)
  simp only [Pos.sndHalf_val, Pos.append, hnot, ↓reduceDIte, Fin.val_cast]
  exact Pos.val_congr q (Nat.add_sub_cancel_left s₁.length k.1)

/-- Splitting and re-appending a position yields the original position. -/
@[simp] theorem Pos.append_fstHalf_sndHalf {s₁ s₂ : List ℕ} (x : Pos (s₁ ++ s₂)) :
    Pos.append (Pos.fstHalf x) (Pos.sndHalf x) = x := by
  apply Pos.eq_of_val_eq
  intro k
  by_cases h : k.1 < s₁.length
  · simp [Pos.append, h]
  · have hle : s₁.length ≤ k.1 := Nat.le_of_not_lt h
    simp only [Pos.append, h, ↓reduceDIte, Fin.val_cast, Pos.sndHalf_val]
    have hidx : (⟨s₁.length + (k.1 - s₁.length), by
        have hk := k.2; simp only [List.length_append] at hk ⊢; omega⟩ :
        Fin (s₁ ++ s₂).length) = k :=
      Fin.ext (Nat.add_sub_of_le hle)
    rw [hidx]

/-- A tensor over a value type `R` is a shape `shape = [d₁, ..., dₒ]` (of order `o = shape.length`)
together with a mapping from multi-index positions `Pos shape` to entries in `R`
(Definition: Tensors, `main.tex:223-230`). -/
public structure Tensor (R : Type*) where
  /-- The list of axis lengths `[d₁, ..., dₒ]`. -/
  shape : List ℕ
  /-- The entry mapping `T : [d₁] × ... × [dₒ] → R`. -/
  entry : Pos shape → R

/-- The order (number of axes) of a tensor. -/
@[expose] public def Tensor.order {R : Type*} (T : Tensor R) : ℕ :=
  T.shape.length

/-- Cast-free extensionality for tensors: two tensors are equal if they have the same shape and
assign the same entry to any two positions with identical coordinate values. -/
theorem Tensor.ext {R : Type*} {T₁ T₂ : Tensor R} (hshape : T₁.shape = T₂.shape)
    (hentry : ∀ (x : Pos T₁.shape) (y : Pos T₂.shape),
      (∀ (k : ℕ) (hk₁ : k < T₁.shape.length) (hk₂ : k < T₂.shape.length),
        (x ⟨k, hk₁⟩ : ℕ) = (y ⟨k, hk₂⟩ : ℕ)) →
      T₁.entry x = T₂.entry y) : T₁ = T₂ := by
  cases T₁ with
  | mk s₁ e₁ =>
    cases T₂ with
    | mk s₂ e₂ =>
      dsimp only at hshape hentry
      subst hshape
      congr 1
      funext x
      exact hentry x x (fun _ _ _ => rfl)

/-- Congruence of tensor entry evaluation across equal tensors and coordinate-equal positions. -/
theorem Tensor.entry_congr {R : Type*} {T₁ T₂ : Tensor R} (hT : T₁ = T₂)
    {x : Pos T₁.shape} {y : Pos T₂.shape}
    (hxy : ∀ (k : ℕ) (hk₁ : k < T₁.shape.length) (hk₂ : k < T₂.shape.length),
      (x ⟨k, hk₁⟩ : ℕ) = (y ⟨k, hk₂⟩ : ℕ)) :
    T₁.entry x = T₂.entry y := by
  subst hT
  congr 1
  exact Pos.eq_of_val_eq fun k => hxy k.1 k.2 k.2

/-- A scalar `c ∈ R` represented as an order-0 tensor `T : { () } → R` (`main.tex:247-250`). -/
@[expose] public def Tensor.scalar {R : Type*} (c : R) : Tensor R where
  shape := []
  entry := fun _ => c

/-- Shape of a scalar tensor is `[]`. -/
@[simp] theorem Tensor.scalar_shape {R : Type*} (c : R) :
    (Tensor.scalar c).shape = [] :=
  rfl

/-- Every entry of `Tensor.scalar c` is `c`. -/
@[simp] theorem Tensor.scalar_entry {R : Type*} (c : R) (x : Pos []) :
    (Tensor.scalar c).entry x = c :=
  rfl

/-- A constant tensor of shape `shape` taking the entry `c` at every position. -/
@[expose] public def Tensor.const {R : Type*} (shape : List ℕ) (c : R) : Tensor R where
  shape := shape
  entry := fun _ => c

/-- Shape of a constant tensor. -/
@[simp] theorem Tensor.const_shape {R : Type*} (shape : List ℕ) (c : R) :
    (Tensor.const shape c).shape = shape :=
  rfl

/-- Every entry of `Tensor.const shape c` is `c`. -/
@[simp] theorem Tensor.const_entry {R : Type*} (shape : List ℕ) (c : R) (x : Pos shape) :
    (Tensor.const shape c).entry x = c :=
  rfl

/-- An all-ones tensor `1_shape` of shape `shape` over a type with `1`. -/
@[expose] public def Tensor.ones {R : Type*} [One R] (shape : List ℕ) : Tensor R :=
  Tensor.const shape 1

/-- Shape of an all-ones tensor. -/
@[simp] theorem Tensor.ones_shape {R : Type*} [One R] (shape : List ℕ) :
    (Tensor.ones (R := R) shape).shape = shape :=
  rfl

/-- Every entry of an all-ones tensor is `1`. -/
@[simp] theorem Tensor.ones_entry {R : Type*} [One R] (shape : List ℕ) (x : Pos shape) :
    (Tensor.ones (R := R) shape).entry x = 1 :=
  rfl

/-- An all-ones vector of length `n`. -/
@[expose] public def Tensor.onesVec {R : Type*} [One R] (n : ℕ) : Tensor R :=
  Tensor.ones [n]

/-- Shape of an all-ones vector of length `n`. -/
@[simp] theorem Tensor.onesVec_shape {R : Type*} [One R] (n : ℕ) :
    (Tensor.onesVec (R := R) n).shape = [n] :=
  rfl

/-- Every entry of an all-ones vector is `1`. -/
@[simp] theorem Tensor.onesVec_entry {R : Type*} [One R] (n : ℕ) (x : Pos [n]) :
    (Tensor.onesVec (R := R) n).entry x = 1 :=
  rfl

/-- The delta tensor `δ_o` of order `2o` and shape `dims ++ dims` over a type with `0` and `1`:
`δ_o(p₁, ..., pₒ, q₁, ..., qₒ) = 1` if `(p₁, ..., pₒ) = (q₁, ..., qₒ)` and `0` otherwise
(Definition: Delta tensors, `main.tex:252-267`). -/
@[expose] public def Tensor.delta {R : Type*} [Zero R] [One R] (dims : List ℕ) : Tensor R where
  shape := dims ++ dims
  entry := fun x => if Pos.fstHalf x = Pos.sndHalf x then 1 else 0

/-- Shape of a delta tensor `δ_o` is `dims ++ dims`. -/
@[simp] theorem Tensor.delta_shape {R : Type*} [Zero R] [One R] (dims : List ℕ) :
    (Tensor.delta (R := R) dims).shape = dims ++ dims :=
  rfl

/-- Entry formula for a delta tensor. -/
@[simp] theorem Tensor.delta_entry {R : Type*} [Zero R] [One R] (dims : List ℕ)
    (x : Pos (dims ++ dims)) :
    (Tensor.delta (R := R) dims).entry x = if Pos.fstHalf x = Pos.sndHalf x then 1 else 0 :=
  rfl

/-- The order-0 delta tensor `δ₀` is the scalar `1` (`main.tex:265`). -/
theorem Tensor.delta_nil {R : Type*} [Zero R] [One R] :
    Tensor.delta (R := R) [] = Tensor.scalar 1 := by
  apply Tensor.ext rfl
  intro x _ _
  have h : Pos.fstHalf (s₁ := []) (s₂ := []) x = Pos.sndHalf (s₁ := []) (s₂ := []) x :=
    funext fun k => Fin.elim0 k
  change (if Pos.fstHalf (s₁ := []) (s₂ := []) x = Pos.sndHalf (s₁ := []) (s₂ := []) x
      then (1 : R) else 0) = 1
  simp only [h, ↓reduceIte]

/-- The order-2 delta tensor `δ₁` (unit matrix of size `n × n`, `main.tex:265`). -/
@[expose] public def Tensor.unitMatrix {R : Type*} [Zero R] [One R] (n : ℕ) : Tensor R :=
  Tensor.delta [n]

/-- Shape of the `n × n` unit matrix `δ₁`. -/
@[simp] theorem Tensor.unitMatrix_shape {R : Type*} [Zero R] [One R] (n : ℕ) :
    (Tensor.unitMatrix (R := R) n).shape = [n, n] :=
  rfl

/-- Entry of the `n × n` unit matrix `δ₁` at `(p, q)`. -/
theorem Tensor.unitMatrix_entry {R : Type*} [Zero R] [One R] (n : ℕ) (x : Pos [n, n]) :
    (Tensor.unitMatrix (R := R) n).entry x =
      if (x ⟨0, by simp⟩ : ℕ) = (x ⟨1, by simp⟩ : ℕ) then 1 else 0 := by
  change (if Pos.fstHalf (s₁ := [n]) (s₂ := [n]) x = Pos.sndHalf (s₁ := [n]) (s₂ := [n]) x
      then (1 : R) else 0) = _
  have hiff : Pos.fstHalf (s₁ := [n]) (s₂ := [n]) x = Pos.sndHalf (s₁ := [n]) (s₂ := [n]) x ↔
      (x ⟨0, by simp⟩ : ℕ) = (x ⟨1, by simp⟩ : ℕ) := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Pos [n] => (f ⟨0, by simp⟩ : ℕ)) h
      exact h0
    · intro h
      apply Pos.eq_of_val_eq
      intro k
      fin_cases k
      exact h
  simp [hiff]

/-- Elementwise aggregation `S ⊕ T` of two tensors with identical shapes
(Definition: Elementwise aggregation, `main.tex:398-403`). -/
@[expose] public def Tensor.agg {R : Type*} [Add R] (S T : Tensor R)
    (h : S.shape = T.shape) : Tensor R where
  shape := S.shape
  entry := fun x => S.entry x + T.entry (Pos.cast h x)

/-- Shape of the elementwise aggregate `S ⊕ T`. -/
@[simp] theorem Tensor.agg_shape {R : Type*} [Add R] (S T : Tensor R) (h : S.shape = T.shape) :
    (S.agg T h).shape = S.shape :=
  rfl

/-- Entry of the elementwise aggregate `S ⊕ T`. -/
@[simp] theorem Tensor.agg_entry {R : Type*} [Add R] (S T : Tensor R) (h : S.shape = T.shape)
    (x : Pos S.shape) :
    (S.agg T h).entry x = S.entry x + T.entry (Pos.cast h x) :=
  rfl

/-! ### Section 3: Syntax of `einsum` Expressions -/

/-- A syntactic `einsum` expression `#(I₁, ..., Iₙ → I; T₁, ..., Tₙ)` over an index symbol type `σ`
and value type `R` (Section 3, `main.tex:269-316`). -/
public structure EinsumExpr (σ R : Type*) where
  /-- The list of pairs `(Iᵢ, Tᵢ)` of input index strings and operand tensors. -/
  inputs : List (List σ × Tensor R)
  /-- The output index string `I`. -/
  outIdx : List σ

/-- The finite set `S = ⋃ᵢ σ(Iᵢ)` of all index symbols appearing in the input strings of an
`einsum` expression. -/
@[expose] public def EinsumExpr.usedSymbols {σ R : Type*} [DecidableEq σ]
    (e : EinsumExpr σ R) : Finset σ :=
  e.inputs.foldr (fun p acc => p.1.toFinset ∪ acc) ∅

/-- Membership characterization for `EinsumExpr.usedSymbols`. -/
theorem EinsumExpr.mem_usedSymbols {σ R : Type*} [DecidableEq σ]
    {e : EinsumExpr σ R} {s : σ} :
    s ∈ e.usedSymbols ↔ ∃ p ∈ e.inputs, s ∈ p.1 := by
  unfold EinsumExpr.usedSymbols
  induction e.inputs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_toFinset, List.mem_cons,
      exists_eq_or_imp, ih]

/-- Every index symbol of an input operand belongs to `usedSymbols`. -/
theorem EinsumExpr.mem_usedSymbols_of_getElem {σ R : Type*} [DecidableEq σ]
    (e : EinsumExpr σ R) (i : Fin e.inputs.length) {s : σ} (hs : s ∈ (e.inputs[i]).1) :
    s ∈ e.usedSymbols :=
  EinsumExpr.mem_usedSymbols.mpr ⟨e.inputs[i], List.getElem_mem i.2, hs⟩

/-- A function `d : σ → ℕ` assigns consistent axis lengths to `inputs` if every operand tensor
`(Iᵢ, Tᵢ)` has shape `Iᵢ.map d`. -/
public abbrev HasAxisLen {σ R : Type*} (inputs : List (List σ × Tensor R)) (d : σ → ℕ) : Prop :=
  ∀ p ∈ inputs, p.2.shape = p.1.map d

/-- Syntactic validity of an `einsum` expression (Section 3, Constraints I, II, and III,
`main.tex:281-316`):
1. `lengths_match`: each input index string `Iᵢ` has length equal to the order of `Tᵢ`;
2. `axis_consistent`: identical index symbols across any input positions correspond to equal
   axis lengths;
3. `out_subset`: every index symbol in the output string `I` appears in at least one input
   string `Iᵢ`. -/
public structure EinsumExpr.Valid {σ R : Type*} (e : EinsumExpr σ R) : Prop where
  /-- Constraint I: each input index string length matches its tensor's order. -/
  lengths_match : ∀ p ∈ e.inputs, p.1.length = p.2.shape.length
  /-- Constraint II: matching index symbols force equal axis lengths. -/
  axis_consistent :
    ∀ (p₁ : List σ × Tensor R) (hp₁ : p₁ ∈ e.inputs)
      (p₂ : List σ × Tensor R) (hp₂ : p₂ ∈ e.inputs)
      (j₁ : Fin p₁.1.length) (j₂ : Fin p₂.1.length),
      p₁.1[j₁] = p₂.1[j₂] →
      p₁.2.shape[j₁.1]'(by rw [← lengths_match p₁ hp₁]; exact j₁.2) =
        p₂.2.shape[j₂.1]'(by rw [← lengths_match p₂ hp₂]; exact j₂.2)
  /-- Constraint III: every output symbol appears in at least one input string. -/
  out_subset : ∀ s ∈ e.outIdx, ∃ p ∈ e.inputs, s ∈ p.1

/-- Constraint III expressed using `Finset` membership in `usedSymbols`. -/
theorem EinsumExpr.Valid.out_subset_usedSymbols {σ R : Type*} [DecidableEq σ]
    {e : EinsumExpr σ R} (he : e.Valid) :
    ∀ s ∈ e.outIdx, s ∈ e.usedSymbols :=
  fun s hs => EinsumExpr.mem_usedSymbols.mpr (he.out_subset s hs)

/-- Any expression admitting an axis-length assignment `d` and satisfying Constraint III is
syntactically valid. -/
theorem EinsumExpr.Valid.of_hasAxisLen {σ R : Type*} {e : EinsumExpr σ R} {d : σ → ℕ}
    (hd : HasAxisLen e.inputs d)
    (hout : ∀ s ∈ e.outIdx, ∃ p ∈ e.inputs, s ∈ p.1) : e.Valid where
  lengths_match := fun p hp => by
    have h := hd p hp
    simp [h]
  axis_consistent := fun p₁ hp₁ p₂ hp₂ j₁ j₂ hsym => by
    have h₁ := hd p₁ hp₁
    have h₂ := hd p₂ hp₂
    have e₁ : p₁.2.shape[j₁.1]'(by rw [h₁, List.length_map]; exact j₁.2) = d p₁.1[j₁] := by
      simp [h₁]
    have e₂ : p₂.2.shape[j₂.1]'(by rw [h₂, List.length_map]; exact j₂.2) = d p₂.1[j₂] := by
      simp [h₂]
    rw [e₁, e₂, hsym]
  out_subset := hout

/-- Auxiliary lookup of the axis length of symbol `s` in a single `(I, T)` pair. -/
private def lookupAxisInPair {σ : Type*} [DecidableEq σ]
    (s : σ) : List σ → List ℕ → Option ℕ
  | [], _ => none
  | _, [] => none
  | a :: as, d :: ds => if a = s then some d else lookupAxisInPair s as ds

private theorem lookupAxisInPair_eq_some {σ : Type*} [DecidableEq σ]
    {s : σ} {I : List σ} {sh : List ℕ} {n : ℕ}
    (h : lookupAxisInPair s I sh = some n) :
    ∃ (j : Fin I.length) (hj : j.1 < sh.length), I[j] = s ∧ sh[j.1] = n := by
  induction I generalizing sh with
  | nil => simp [lookupAxisInPair] at h
  | cons a as ih =>
    cases sh with
    | nil => simp [lookupAxisInPair] at h
    | cons d ds =>
      simp only [lookupAxisInPair] at h
      split at h
      · rename_i heq
        injection h with hdn
        exact ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _, heq, hdn⟩
      · obtain ⟨j, hj, hsym, hval⟩ := ih h
        exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, Nat.succ_lt_succ hj, hsym, hval⟩

private theorem lookupAxisInPair_isSome_of_mem {σ : Type*} [DecidableEq σ]
    {s : σ} {I : List σ} {sh : List ℕ} (hlen : I.length = sh.length) (hs : s ∈ I) :
    (lookupAxisInPair s I sh).isSome := by
  induction I generalizing sh with
  | nil => simp at hs
  | cons a as ih =>
    cases sh with
    | nil => simp at hlen
    | cons d ds =>
      simp only [lookupAxisInPair]
      by_cases heq : a = s
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        have hs' : s ∈ as := by
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact absurd rfl heq
          · exact hmem
        exact ih (Nat.succ.inj hlen) hs'

/-- Auxiliary lookup of the axis length of symbol `s` across an input list. -/
private def lookupAxisInList {σ R : Type*} [DecidableEq σ]
    (s : σ) : List (List σ × Tensor R) → Option ℕ
  | [] => none
  | p :: ps =>
    match lookupAxisInPair s p.1 p.2.shape with
    | some n => some n
    | none => lookupAxisInList s ps

private theorem lookupAxisInList_eq_some {σ R : Type*} [DecidableEq σ]
    {s : σ} {inputs : List (List σ × Tensor R)} {n : ℕ}
    (h : lookupAxisInList s inputs = some n) :
    ∃ p ∈ inputs, ∃ (j : Fin p.1.length) (hj : j.1 < p.2.shape.length),
      p.1[j] = s ∧ p.2.shape[j.1] = n := by
  induction inputs with
  | nil => simp [lookupAxisInList] at h
  | cons p ps ih =>
    simp only [lookupAxisInList] at h
    cases hpair : lookupAxisInPair s p.1 p.2.shape with
    | some m =>
      rw [hpair] at h
      injection h with hmn
      subst hmn
      obtain ⟨j, hj, hsym, hval⟩ := lookupAxisInPair_eq_some hpair
      exact ⟨p, List.mem_cons_self, j, hj, hsym, hval⟩
    | none =>
      rw [hpair] at h
      obtain ⟨q, hq, j, hj, hsym, hval⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem p hq, j, hj, hsym, hval⟩

private theorem lookupAxisInList_isSome_of_mem {σ R : Type*} [DecidableEq σ]
    {s : σ} {inputs : List (List σ × Tensor R)}
    (hlen : ∀ p ∈ inputs, p.1.length = p.2.shape.length)
    (hs : ∃ p ∈ inputs, s ∈ p.1) :
    (lookupAxisInList s inputs).isSome := by
  induction inputs with
  | nil =>
    obtain ⟨_, hp, _⟩ := hs
    simp at hp
  | cons p ps ih =>
    simp only [lookupAxisInList]
    cases hpair : lookupAxisInPair s p.1 p.2.shape with
    | some m => simp
    | none =>
      obtain ⟨q, hq, hsq⟩ := hs
      rcases List.mem_cons.mp hq with rfl | hq'
      · have hsome := lookupAxisInPair_isSome_of_mem (hlen q List.mem_cons_self) hsq
        simp [hpair] at hsome
      · exact ih (fun r hr => hlen r (List.mem_cons_of_mem _ hr)) ⟨q, hq', hsq⟩

/-- The axis-length assignment `d_s` determined by an `einsum` expression (Section 3,
Constraint II, `main.tex:308`). For any valid expression, this is the unique axis length matching
all occurrences of every used symbol `s`. -/
public def EinsumExpr.axisLen {σ R : Type*} [DecidableEq σ]
    (e : EinsumExpr σ R) (s : σ) : ℕ :=
  (lookupAxisInList s e.inputs).getD 0

/-- For every valid `einsum` expression, `e.axisLen` satisfies `HasAxisLen`. -/
theorem EinsumExpr.Valid.hasAxisLen_axisLen {σ R : Type*} [DecidableEq σ]
    {e : EinsumExpr σ R} (he : e.Valid) :
    HasAxisLen e.inputs e.axisLen := by
  intro p hp
  apply List.ext_getElem
  · rw [List.length_map, he.lengths_match p hp]
  · intro k hk₁ hk₂
    have hkI : k < p.1.length := by rw [he.lengths_match p hp]; exact hk₁
    rw [List.getElem_map]
    unfold EinsumExpr.axisLen
    have hsome := lookupAxisInList_isSome_of_mem he.lengths_match
      ⟨p, hp, List.getElem_mem hkI⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨n, hn⟩
    rw [hn, Option.getD_some]
    obtain ⟨q, hq, j, _, hsym, hval⟩ := lookupAxisInList_eq_some hn
    have hcon := he.axis_consistent p hp q hq ⟨k, hkI⟩ j hsym.symm
    exact hcon.trans hval

/-- Any two axis-length assignments `d₁, d₂` for the same input list agree on all used symbols. -/
theorem hasAxisLen_unique {σ R : Type*} {inputs : List (List σ × Tensor R)} {d₁ d₂ : σ → ℕ}
    (h₁ : HasAxisLen inputs d₁) (h₂ : HasAxisLen inputs d₂)
    {s : σ} (hs : ∃ p ∈ inputs, s ∈ p.1) : d₁ s = d₂ s := by
  obtain ⟨p, hp, hsp⟩ := hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsp
  have e₁ := congrArg (fun l : List ℕ => l.getD k 0) (h₁ p hp)
  have e₂ := congrArg (fun l : List ℕ => l.getD k 0) (h₂ p hp)
  have h1' : p.2.shape.getD k 0 = d₁ p.1[k] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hk] using e₁
  have h2' : p.2.shape.getD k 0 = d₂ p.1[k] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hk] using e₂
  exact h1'.symm.trans h2'

/-- Characterization of `EinsumExpr.Valid` via existence of a consistent axis-length function. -/
theorem EinsumExpr.valid_iff_exists_hasAxisLen {σ R : Type*} [DecidableEq σ]
    (e : EinsumExpr σ R) :
    e.Valid ↔ (∃ d : σ → ℕ, HasAxisLen e.inputs d) ∧ (∀ s ∈ e.outIdx, s ∈ e.usedSymbols) := by
  constructor
  · intro he
    exact ⟨⟨e.axisLen, he.hasAxisLen_axisLen⟩, he.out_subset_usedSymbols⟩
  · rintro ⟨⟨d, hd⟩, hout⟩
    exact EinsumExpr.Valid.of_hasAxisLen hd (fun s hs =>
      EinsumExpr.mem_usedSymbols.mp (hout s hs))

/-! ### Section 4: Global Positions, Projections, and `einsum` Semantics -/

/-- The set `𝒳 = ∏_{s ∈ S} [d_s]` of global positions over a finite set of index symbols `S`
(Definition: Global positions and projections, `main.tex:356-361`). -/
public abbrev GlobalPos {σ : Type*} (S : Finset σ) (d : σ → ℕ) : Type _ :=
  (s : S) → Fin (d s.1)

/-- Evaluating a global position at subtype elements with equal underlying symbols yields equal
natural-number values. -/
theorem GlobalPos.val_congr {σ : Type*} {S : Finset σ} {d : σ → ℕ}
    (xhat : GlobalPos S d) {a b : S} (h : a.1 = b.1) :
    (xhat a : ℕ) = (xhat b : ℕ) := by
  have hab : a = b := Subtype.ext h
  subst hab
  rfl

/-- Projection `x̂ : I` of a global position `x̂ ∈ 𝒳` along an index string `I` whose symbols
lie in `S` (Definition: Global positions and projections, `main.tex:360`). -/
@[expose] public def proj {σ : Type*} {S : Finset σ} {d : σ → ℕ}
    (xhat : GlobalPos S d) (I : List σ) (hI : ∀ s ∈ I, s ∈ S) : Pos (I.map d) :=
  fun k =>
    have hk : k.1 < I.length := by simpa only [List.length_map] using k.2
    Fin.cast (List.getElem_map ..).symm (xhat ⟨I[k.1], hI _ (List.getElem_mem hk)⟩)

/-- Natural-number value of the `k`-th coordinate of `proj xhat I hI`. -/
@[simp] theorem proj_val {σ : Type*} {S : Finset σ} {d : σ → ℕ}
    (xhat : GlobalPos S d) (I : List σ) (hI : ∀ s ∈ I, s ∈ S) (k : Fin (I.map d).length) :
    (proj xhat I hI k : ℕ) =
      (xhat ⟨I[k.1]'(by simpa only [List.length_map] using k.2),
        hI _ (List.getElem_mem _)⟩ : ℕ) :=
  rfl

/-- Two global positions have equal projections along `I` iff they agree on every symbol in `I`. -/
theorem proj_eq_proj_iff {σ : Type*} {S₁ S₂ : Finset σ} {d : σ → ℕ}
    (x₁ : GlobalPos S₁ d) (x₂ : GlobalPos S₂ d) (I : List σ)
    (h₁ : ∀ s ∈ I, s ∈ S₁) (h₂ : ∀ s ∈ I, s ∈ S₂) :
    proj x₁ I h₁ = proj x₂ I h₂ ↔
      ∀ (s : σ) (hs : s ∈ I), (x₁ ⟨s, h₁ s hs⟩ : ℕ) = (x₂ ⟨s, h₂ s hs⟩ : ℕ) := by
  constructor
  · intro heq s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have hk' : k < (I.map d).length := by simpa only [List.length_map] using hk
    have hval := congrArg (fun p : Pos (I.map d) => (p ⟨k, hk'⟩ : ℕ)) heq
    simp only [proj_val] at hval
    exact hval
  · intro h
    apply Pos.eq_of_val_eq
    intro k
    have hk : k.1 < I.length := by simpa only [List.length_map] using k.2
    simp only [proj_val]
    exact h I[k.1] (List.getElem_mem hk)

/-- The semantics of an `einsum` expression evaluated using an explicit consistent axis-length
assignment `d` (Definition: The semantics of `einsum`, `main.tex:368-380`). -/
@[expose] public def EinsumExpr.evalWith {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (d : σ → ℕ) (hd : HasAxisLen e.inputs d)
    (hout : ∀ s ∈ e.outIdx, s ∈ e.usedSymbols) : Tensor R where
  shape := e.outIdx.map d
  entry := fun x =>
    ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols d =>
      proj xhat e.outIdx hout = x),
      ∏ i : Fin e.inputs.length,
        (e.inputs[i]).2.entry
          (Pos.cast (hd _ (List.getElem_mem i.2)).symm
            (proj xhat (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs)))

/-- Shape of `EinsumExpr.evalWith`. -/
@[simp] theorem EinsumExpr.evalWith_shape {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (d : σ → ℕ) (hd : HasAxisLen e.inputs d)
    (hout : ∀ s ∈ e.outIdx, s ∈ e.usedSymbols) :
    (e.evalWith d hd hout).shape = e.outIdx.map d :=
  rfl

/-- Entry formula for `EinsumExpr.evalWith`. -/
theorem EinsumExpr.evalWith_entry {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (d : σ → ℕ) (hd : HasAxisLen e.inputs d)
    (hout : ∀ s ∈ e.outIdx, s ∈ e.usedSymbols) (x : Pos (e.outIdx.map d)) :
    (e.evalWith d hd hout).entry x =
      ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols d =>
        proj xhat e.outIdx hout = x),
        ∏ i : Fin e.inputs.length,
          (e.inputs[i]).2.entry
            (Pos.cast (hd _ (List.getElem_mem i.2)).symm
              (proj xhat (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs))) :=
  rfl

/-- `evalWith` is independent of the choice of consistent axis-length function `d`. -/
theorem EinsumExpr.evalWith_eq_evalWith {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) {d₁ d₂ : σ → ℕ}
    (hd₁ : HasAxisLen e.inputs d₁) (hd₂ : HasAxisLen e.inputs d₂)
    (hout : ∀ s ∈ e.outIdx, s ∈ e.usedSymbols) :
    e.evalWith d₁ hd₁ hout = e.evalWith d₂ hd₂ hout := by
  have hdEq : ∀ s ∈ e.usedSymbols, d₁ s = d₂ s := fun s hs =>
    hasAxisLen_unique hd₁ hd₂ (EinsumExpr.mem_usedSymbols.mp hs)
  have hshape : e.outIdx.map d₁ = e.outIdx.map d₂ :=
    List.map_congr_left fun s hs => hdEq s (hout s hs)
  apply Tensor.ext hshape
  intro x y hxy
  dsimp only [EinsumExpr.evalWith]
  refine Finset.sum_bij
    (fun (xhat : GlobalPos e.usedSymbols d₁) _ =>
      fun s : e.usedSymbols => Fin.cast (hdEq s.1 s.2) (xhat s)) ?_ ?_ ?_ ?_
  · intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
    apply Pos.eq_of_val_eq
    intro k
    have hk₁ : k.1 < (e.outIdx.map d₁).length := by rw [hshape]; exact k.2
    have h1 := congrArg (fun p : Pos (e.outIdx.map d₁) => (p ⟨k.1, hk₁⟩ : ℕ)) hxhat
    simp only [proj_val, Fin.val_cast] at h1 ⊢
    exact h1.trans (hxy k.1 hk₁ k.2)
  · intro x₁ _ x₂ _ h
    funext s
    have hs := congrFun h s
    exact Fin.ext (by simpa using congrArg Fin.val hs)
  · intro yhat hyhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
    refine ⟨fun s => Fin.cast (hdEq s.1 s.2).symm (yhat s), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Pos.eq_of_val_eq
      intro k
      have hk₂ : k.1 < (e.outIdx.map d₂).length := by rw [← hshape]; exact k.2
      have h2 := congrArg (fun p : Pos (e.outIdx.map d₂) => (p ⟨k.1, hk₂⟩ : ℕ)) hyhat
      simp only [proj_val, Fin.val_cast] at h2 ⊢
      exact h2.trans (hxy k.1 k.2 hk₂).symm
    · funext s
      exact Fin.ext rfl
  · intro xhat _
    refine Finset.prod_congr rfl fun i _ => ?_
    apply Tensor.entry_congr rfl
    intro k hk₁ hk₂
    simp only [Pos.cast_val, proj_val, Fin.val_cast]

/-- The semantics of a valid `einsum` expression `e` over a commutative semiring `R`
(Definition: The semantics of `einsum`, `main.tex:368-380`). -/
@[expose] public def EinsumExpr.eval {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (he : e.Valid) : Tensor R :=
  e.evalWith e.axisLen he.hasAxisLen_axisLen he.out_subset_usedSymbols

/-- `e.eval he` agrees with `e.evalWith d hd` for any consistent axis-length assignment `d`. -/
theorem EinsumExpr.eval_eq_evalWith {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (he : e.Valid) {d : σ → ℕ} (hd : HasAxisLen e.inputs d) :
    e.eval he = e.evalWith d hd he.out_subset_usedSymbols :=
  e.evalWith_eq_evalWith he.hasAxisLen_axisLen hd he.out_subset_usedSymbols

/-- Shape of the tensor evaluated by an `einsum` expression. -/
theorem EinsumExpr.eval_shape {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (he : e.Valid) :
    (e.eval he).shape = e.outIdx.map e.axisLen :=
  rfl

/-- Shape of `e.eval he` under any consistent axis-length assignment `d`. -/
theorem EinsumExpr.eval_shape_of_hasAxisLen {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (he : e.Valid) {d : σ → ℕ} (hd : HasAxisLen e.inputs d) :
    (e.eval he).shape = e.outIdx.map d := by
  rw [e.eval_eq_evalWith he hd, EinsumExpr.evalWith_shape]

/-- Entry formula for `e.eval he`. -/
theorem EinsumExpr.eval_entry {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (he : e.Valid) (x : Pos (e.outIdx.map e.axisLen)) :
    (e.eval he).entry x =
      ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
        proj xhat e.outIdx he.out_subset_usedSymbols = x),
        ∏ i : Fin e.inputs.length,
          (e.inputs[i]).2.entry
            (Pos.cast (he.hasAxisLen_axisLen _ (List.getElem_mem i.2)).symm
              (proj xhat (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs))) :=
  rfl

/-- Rename every index symbol in an `einsum` expression along `f : σ → τ`. -/
@[expose] public def EinsumExpr.mapSymbols {σ τ R : Type*} (f : σ → τ)
    (e : EinsumExpr σ R) : EinsumExpr τ R where
  inputs := e.inputs.map (fun p => (p.1.map f, p.2))
  outIdx := e.outIdx.map f

/-- The used symbols of `e.mapSymbols f` are the image of `e.usedSymbols` under `f`. -/
theorem EinsumExpr.usedSymbols_mapSymbols {σ τ R : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → τ) (e : EinsumExpr σ R) :
    (e.mapSymbols f).usedSymbols = e.usedSymbols.image f := by
  ext t
  simp only [EinsumExpr.mem_usedSymbols, Finset.mem_image, EinsumExpr.mapSymbols,
    List.mem_map]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, ht⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact ⟨s, ⟨p, hp, hs⟩, rfl⟩
  · rintro ⟨s, ⟨p, hp, hs⟩, rfl⟩
    exact ⟨(p.1.map f, p.2), ⟨p, hp, rfl⟩, List.mem_map_of_mem hs⟩

/-- An injective renaming of used index symbols preserves syntactic validity
(`main.tex:626`). -/
theorem EinsumExpr.Valid.mapSymbols_of_injOn {σ τ R : Type*} [DecidableEq σ]
    {e : EinsumExpr σ R} (he : e.Valid) {f : σ → τ}
    (hf : Set.InjOn f (e.usedSymbols : Set σ)) :
    (e.mapSymbols f).Valid := by
  classical
  let d' : τ → ℕ := fun t =>
    if h : ∃ s ∈ e.usedSymbols, f s = t then e.axisLen h.choose else 0
  have hd'_eq : ∀ s ∈ e.usedSymbols, d' (f s) = e.axisLen s := by
    intro s hs
    have hex : ∃ s' ∈ e.usedSymbols, f s' = f s := ⟨s, hs, rfl⟩
    simp only [d', hex, ↓reduceDIte]
    have hch := hex.choose_spec
    rw [hf hch.1 hs hch.2]
  refine EinsumExpr.Valid.of_hasAxisLen (d := d') ?_ ?_
  · intro q hq
    simp only [EinsumExpr.mapSymbols, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [he.hasAxisLen_axisLen p hp, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    exact (hd'_eq s (EinsumExpr.mem_usedSymbols.mpr ⟨p, hp, hs⟩)).symm
  · intro t ht
    simp only [EinsumExpr.mapSymbols, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨p, hp, hsp⟩ := he.out_subset s hs
    exact ⟨(p.1.map f, p.2), List.mem_map_of_mem hp, List.mem_map_of_mem hsp⟩

/-- α-renaming invariance: renaming all index symbols of a valid `einsum` expression by a map
injective on `e.usedSymbols` produces an identical tensor (`main.tex:626`). -/
theorem EinsumExpr.eval_mapSymbols_of_injOn {σ τ R : Type*} [DecidableEq σ] [DecidableEq τ]
    [CommSemiring R] {e : EinsumExpr σ R} (he : e.Valid) {f : σ → τ}
    (hf : Set.InjOn f (e.usedSymbols : Set σ)) :
    (e.mapSymbols f).eval (he.mapSymbols_of_injOn hf) = e.eval he := by
  classical
  let d' : τ → ℕ := fun t =>
    if h : ∃ s ∈ e.usedSymbols, f s = t then e.axisLen h.choose else 0
  have hd'_eq : ∀ s ∈ e.usedSymbols, d' (f s) = e.axisLen s := by
    intro s hs
    have hex : ∃ s' ∈ e.usedSymbols, f s' = f s := ⟨s, hs, rfl⟩
    simp only [d', hex, ↓reduceDIte]
    have hch := hex.choose_spec
    rw [hf hch.1 hs hch.2]
  have hd' : HasAxisLen (e.mapSymbols f).inputs d' := by
    intro q hq
    simp only [EinsumExpr.mapSymbols, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [he.hasAxisLen_axisLen p hp, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    exact (hd'_eq s (EinsumExpr.mem_usedSymbols.mpr ⟨p, hp, hs⟩)).symm
  rw [(e.mapSymbols f).eval_eq_evalWith (he.mapSymbols_of_injOn hf) hd']
  have hshape : (e.mapSymbols f).outIdx.map d' = e.outIdx.map e.axisLen := by
    simp only [EinsumExpr.mapSymbols, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    exact hd'_eq s (he.out_subset_usedSymbols s hs)
  apply Tensor.ext hshape
  intro x y hxy
  dsimp only [EinsumExpr.eval, EinsumExpr.evalWith]
  refine Finset.sum_bij
    (fun (xhat : GlobalPos (e.mapSymbols f).usedSymbols d') _ =>
      fun s : e.usedSymbols =>
        Fin.cast (hd'_eq s.1 s.2)
          (xhat ⟨f s.1, by rw [e.usedSymbols_mapSymbols]; exact Finset.mem_image_of_mem f s.2⟩))
    ?_ ?_ ?_ ?_
  · intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
    apply Pos.eq_of_val_eq
    intro k
    have hk₁ : k.1 < ((e.mapSymbols f).outIdx.map d').length := by rw [hshape]; exact k.2
    have h1 := congrArg (fun p : Pos ((e.mapSymbols f).outIdx.map d') => (p ⟨k.1, hk₁⟩ : ℕ)) hxhat
    simp only [proj_val, Fin.val_cast] at h1 ⊢
    have hkI : k.1 < e.outIdx.length := by simpa only [List.length_map] using k.2
    have hget : (e.mapSymbols f).outIdx[k.1]'(by simpa [EinsumExpr.mapSymbols] using hkI) =
        f e.outIdx[k.1] := List.getElem_map ..
    have hval : (xhat ⟨f e.outIdx[k.1],
          by rw [e.usedSymbols_mapSymbols]; exact Finset.mem_image_of_mem f
              (he.out_subset_usedSymbols _ (List.getElem_mem hkI))⟩ : ℕ) =
        (x ⟨k.1, hk₁⟩ : ℕ) :=
      (GlobalPos.val_congr xhat hget.symm).trans h1
    exact hval.trans (hxy k.1 hk₁ k.2)
  · intro x₁ _ x₂ _ h
    funext t
    have ht : t.1 ∈ e.usedSymbols.image f := by
      rw [← e.usedSymbols_mapSymbols]; exact t.2
    obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp ht
    have hfun := congrFun h ⟨s, hs⟩
    have hval : (x₁ ⟨f s, by rw [e.usedSymbols_mapSymbols]; exact Finset.mem_image_of_mem f hs⟩ :
          ℕ) =
        (x₂ ⟨f s, by rw [e.usedSymbols_mapSymbols]; exact Finset.mem_image_of_mem f hs⟩ : ℕ) := by
      simpa using congrArg Fin.val hfun
    exact Fin.ext ((GlobalPos.val_congr x₁ hfs.symm).trans
      (hval.trans (GlobalPos.val_congr x₂ hfs)))
  · intro yhat hyhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
    have hpre : ∀ t : (e.mapSymbols f).usedSymbols, ∃ s ∈ e.usedSymbols, f s = t.1 := by
      intro t
      have ht : t.1 ∈ e.usedSymbols.image f := by
        rw [← e.usedSymbols_mapSymbols]; exact t.2
      exact Finset.mem_image.mp ht
    let xhat : GlobalPos (e.mapSymbols f).usedSymbols d' := fun t =>
      have hspec := (hpre t).choose_spec
      have hdeq : e.axisLen (hpre t).choose = d' t.1 := by
        calc e.axisLen (hpre t).choose = d' (f (hpre t).choose) := (hd'_eq _ hspec.1).symm
          _ = d' t.1 := by rw [hspec.2]
      Fin.cast hdeq (yhat ⟨(hpre t).choose, hspec.1⟩)
    have hxhat_eq : ∀ s : e.usedSymbols,
        (xhat ⟨f s.1, by rw [e.usedSymbols_mapSymbols]; exact Finset.mem_image_of_mem f s.2⟩ : ℕ) =
          (yhat s : ℕ) := by
      intro s
      simp only [xhat, Fin.val_cast]
      have hspec := (hpre ⟨f s.1, by
        rw [e.usedSymbols_mapSymbols]; exact Finset.mem_image_of_mem f s.2⟩).choose_spec
      have heqs : (hpre ⟨f s.1, by
        rw [e.usedSymbols_mapSymbols]; exact Finset.mem_image_of_mem f s.2⟩).choose = s.1 :=
        hf hspec.1 s.2 hspec.2
      exact GlobalPos.val_congr yhat heqs
    refine ⟨xhat, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Pos.eq_of_val_eq
      intro k
      have hk₂ : k.1 < (e.outIdx.map e.axisLen).length := by rw [← hshape]; exact k.2
      have hkI : k.1 < e.outIdx.length := by simpa only [List.length_map] using hk₂
      have h2 := congrArg (fun p : Pos (e.outIdx.map e.axisLen) => (p ⟨k.1, hk₂⟩ : ℕ)) hyhat
      simp only [proj_val] at h2 ⊢
      have hget : (e.mapSymbols f).outIdx[k.1]'(by simpa [EinsumExpr.mapSymbols] using hkI) =
          f e.outIdx[k.1] := List.getElem_map ..
      have h1 : (xhat ⟨(e.mapSymbols f).outIdx[k.1]'(by simpa [EinsumExpr.mapSymbols] using hkI),
            (he.mapSymbols_of_injOn hf).out_subset_usedSymbols _ (List.getElem_mem _)⟩ : ℕ) =
          (yhat ⟨e.outIdx[k.1], he.out_subset_usedSymbols _ (List.getElem_mem hkI)⟩ : ℕ) :=
        (GlobalPos.val_congr xhat hget).trans
          (hxhat_eq ⟨e.outIdx[k.1], he.out_subset_usedSymbols _ (List.getElem_mem hkI)⟩)
      exact h1.trans (h2.trans (hxy k.1 k.2 hk₂).symm)
    · funext s
      exact Fin.ext (by simpa [Fin.val_cast] using hxhat_eq s)
  · intro xhat _
    refine Fintype.prod_equiv (finCongr (by simp [EinsumExpr.mapSymbols])) _ _ fun i => ?_
    have hi : i.1 < e.inputs.length := by simpa [EinsumExpr.mapSymbols] using i.2
    have hgetPair :
        (e.mapSymbols f).inputs[i] = ((e.inputs[i.1]'hi).1.map f, (e.inputs[i.1]'hi).2) := by
      change (e.inputs.map (fun p => (p.1.map f, p.2)))[i.1] = _
      exact List.getElem_map ..
    have hT : ((e.mapSymbols f).inputs[i]).2 = (e.inputs[i.1]'hi).2 := by
      rw [hgetPair]
    apply Tensor.entry_congr hT
    intro k hk₁ hk₂
    simp only [Pos.cast_val, proj_val]
    have hkI : k < (e.inputs[i.1]'hi).1.length := by
      rw [he.lengths_match _ (List.getElem_mem hi)]; exact hk₂
    have hkI' : k < ((e.mapSymbols f).inputs[i]).1.length := by
      rw [hgetPair, List.length_map]
      exact hkI
    have hget : ((e.mapSymbols f).inputs[i]).1[k]'hkI' = f (e.inputs[i.1]'hi).1[k] := by
      have h1 : ((e.mapSymbols f).inputs[i]).1 = (e.inputs[i.1]'hi).1.map f := by rw [hgetPair]
      simp only [h1, List.getElem_map]
    exact GlobalPos.val_congr xhat hget

end Papers.arxiv_2509_20020
