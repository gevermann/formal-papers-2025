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

public import Papers.arxiv_2507_07972.Einsum
public import Papers.arxiv_2507_07972.SlotOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# EinHops Row-Major Slot Packing and End-to-End FHE Correctness
(Section 4 of `arXiv:2507.07972`)

This module formalizes the complete slot-level FHE implementation of EinHops
(`main.tex`, Section 4, lines 414–496, and Section 6.1, line 590):

- Row-major linear indexing (`flatIdx`), constructive unflattening (`unflatVal`), strides
  (`axisStride`), and slot packing/unpacking (`packTensor`, `unpackTensor`) into `S = 2^logS`
  CKKS slots.
- Outer dimension expansion is a `nop` on packed slot vectors (`outerExpand_eq_nop`,
  `main.tex:435–437`), whereas arbitrary / inner dimension expansion is realized via a BSGS
  slot-alignment matrix (`bsgs_expand_eq_pack_expandPlace`, `main.tex:428–433`).
- Multi-axis logarithmic rotate-and-sum broadcasting (`broadcastSlotsAxes`, `main.tex:439–451`),
  proving exact equivalence to `broadcastTensor` with zero leakage outside active slots and
  exact rotation count `∑_{a ∈ missing} log₂(D_a)`.
- Outer-contraction logarithmic rotate-and-sum reduction (`reduceSlotsAxes`, `main.tex:456–470`)
  and final binary masking (`outputMask`, `main.tex:476, 495`), proving exact equivalence to
  `reduceTensor`, contiguous output placement in `[0, N_O)`, and the explicit 2-D outer-vs-inner
  reduction contiguity contrast (`outerReduction2D_contiguous` vs `innerReduction2D_strided`,
  `main.tex:459`, Figure 5).
- End-to-end EinHops pipeline `einHopsEval` and its main correctness theorems
  (`einHopsEval_correct`, `einHopsEval_unpack_logical`), multiplicative depth bounds
  (`einHopsMultDepth_le`, matching level 3 for binary ops and level 4 for 3-ary chained matmul /
  bilinear transforms in `main.tex:590`), and logarithmic broadcast/reduction rotation counts.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

/-! ### Row-Major Shape Products, Strides, Flattening, and Unflattening (`main.tex:429, 436`) -/

/-- Total number of elements in a tensor of axis list `axes` and axis dimensions `dim`. -/
@[expose]
public def shapeProd {α : Type*} (dim : α → ℕ) (axes : List α) : ℕ :=
  (axes.map dim).prod

@[simp]
public theorem shapeProd_nil {α : Type*} (dim : α → ℕ) :
    shapeProd dim [] = 1 := by
  rfl

@[simp]
public theorem shapeProd_cons {α : Type*} (dim : α → ℕ) (a : α) (rest : List α) :
    shapeProd dim (a :: rest) = dim a * shapeProd dim rest := by
  simp only [shapeProd, List.map_cons, List.prod_cons]

/-- `shapeProd` multiplies across concatenated axis lists. -/
public theorem shapeProd_append {α : Type*} (dim : α → ℕ) (l₁ l₂ : List α) :
    shapeProd dim (l₁ ++ l₂) = shapeProd dim l₁ * shapeProd dim l₂ := by
  simp only [shapeProd, List.map_append, List.prod_append]

/-- Positivity of `shapeProd` when every axis has positive dimension. -/
public theorem shapeProd_pos {α : Type*} {dim : α → ℕ} {axes : List α}
    (hpos : ∀ a ∈ axes, 0 < dim a) : 0 < shapeProd dim axes := by
  induction axes with
  | nil => simp only [shapeProd_nil, Nat.zero_lt_one]
  | cons a rest ih =>
      rw [shapeProd_cons]
      exact Nat.mul_pos (hpos a List.mem_cons_self)
        (ih fun b hb ↦ hpos b (List.mem_cons_of_mem a hb))

/-- For power-of-two dimensions `dim a = 2 ^ exp a`, `shapeProd` is `2 ^ (axes.map exp).sum`. -/
public theorem shapeProd_pow2 {α : Type*} (exp : α → ℕ) (axes : List α) :
    shapeProd (fun a ↦ 2 ^ exp a) axes = 2 ^ (axes.map exp).sum := by
  induction axes with
  | nil => simp only [shapeProd_nil, List.map_nil, List.sum_nil, pow_zero]
  | cons a rest ih =>
      rw [shapeProd_cons, ih, List.map_cons, List.sum_cons, pow_add]

/-- Divisibility of `shapeProd` for a `Nodup` subset of axes. -/
public theorem shapeProd_dvd_of_subset {α : Type*} (dim : α → ℕ)
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂) :
    shapeProd dim l₁ ∣ shapeProd dim l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      rw [shapeProd_nil]
      exact one_dvd _
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd₁
      have ha₂ : a ∈ l₂ := hsub a List.mem_cons_self
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha₂
      have hsub' : ∀ b ∈ rest, b ∈ pre ++ post := fun b hb ↦ by
        have hb2 : b ∈ pre ++ a :: post := hsub b (List.mem_cons_of_mem a hb)
        rw [List.mem_append, List.mem_cons] at hb2
        rw [List.mem_append]
        rcases hb2 with hpre | rfl | hpost
        · exact Or.inl hpre
        · exact absurd hb hnd₁.1
        · exact Or.inr hpost
      have hdvd_rest := ih hnd₁.2 hsub'
      rw [shapeProd_append] at hdvd_rest
      rw [shapeProd_cons, shapeProd_append, shapeProd_cons]
      have hre : shapeProd dim pre * (dim a * shapeProd dim post) =
          dim a * (shapeProd dim pre * shapeProd dim post) := by ring
      rw [hre]
      exact Nat.mul_dvd_mul_left (dim a) hdvd_rest

/-- Size bound: a `Nodup` subset of positive-dimension axes has `shapeProd ≤` the superset. -/
public theorem shapeProd_le_of_subset {α : Type*} {dim : α → ℕ}
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hpos₂ : ∀ a ∈ l₂, 0 < dim a)
    (hsub : ∀ a ∈ l₁, a ∈ l₂) :
    shapeProd dim l₁ ≤ shapeProd dim l₂ :=
  Nat.le_of_dvd (shapeProd_pos hpos₂) (shapeProd_dvd_of_subset dim hnd₁ hsub)

/-- Row-major stride of axis `a` in `axes`: the product of dimensions strictly following `a`
(`main.tex:429, 450, 495`). -/
public def axisStride {α : Type*} [DecidableEq α] (dim : α → ℕ) : List α → α → ℕ
  | [], _ => 1
  | b :: rest, a => if b = a then shapeProd dim rest else axisStride dim rest a

@[simp]
public theorem axisStride_nil {α : Type*} [DecidableEq α] (dim : α → ℕ) (a : α) :
    axisStride dim [] a = 1 := by
  rfl

@[simp]
public theorem axisStride_cons {α : Type*} [DecidableEq α] (dim : α → ℕ)
    (b : α) (rest : List α) (a : α) :
    axisStride dim (b :: rest) a =
      if b = a then shapeProd dim rest else axisStride dim rest a := by
  rfl

/-- Stride of an axis `a ∈ axes` is positive when all dimensions in `axes` are positive. -/
public theorem axisStride_pos {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ b ∈ axes, 0 < dim b) (a : α) :
    0 < axisStride dim axes a := by
  induction axes with
  | nil => simp only [axisStride, Nat.zero_lt_one]
  | cons b rest ih =>
      simp only [axisStride]
      split_ifs
      · exact shapeProd_pos (fun c hc ↦ hpos c (List.mem_cons_of_mem b hc))
      · exact ih (fun c hc ↦ hpos c (List.mem_cons_of_mem b hc))

/-- The block size `dim a * axisStride dim axes a` divides `shapeProd dim axes` for `a ∈ axes`. -/
public theorem dim_mul_axisStride_dvd_shapeProd {α : Type*} [DecidableEq α] (dim : α → ℕ)
    {axes : List α} {a : α} (ha : a ∈ axes) :
    dim a * axisStride dim axes a ∣ shapeProd dim axes := by
  induction axes with
  | nil => exact absurd ha List.not_mem_nil
  | cons b rest ih =>
      rw [shapeProd_cons]
      simp only [axisStride]
      split_ifs with hba
      · subst hba
        exact dvd_refl _
      · have hmem : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        exact dvd_mul_of_dvd_right (ih hmem) (dim b)

/-- For `axes = pre ++ a :: post` with `a ∉ pre`, `axisStride dim axes a = shapeProd dim post`. -/
public theorem axisStride_append_cons {α : Type*} [DecidableEq α] (dim : α → ℕ)
    {pre post : List α} {a : α} (hnot : a ∉ pre) :
    axisStride dim (pre ++ a :: post) a = shapeProd dim post := by
  induction pre with
  | nil =>
      simp only [List.nil_append, axisStride, ↓reduceIte]
  | cons b rest ih =>
      have hne : b ≠ a := fun h ↦ hnot (h ▸ List.mem_cons_self)
      have hnot' : a ∉ rest := fun h ↦ hnot (List.mem_cons_of_mem b h)
      simp only [List.cons_append, axisStride, hne, ↓reduceIte]
      exact ih hnot'

/-- Row-major linear index of a multi-index `x : AxisVal dim axes` (`main.tex:429, 436`). -/
public def flatIdx {α : Type*} [DecidableEq α] (dim : α → ℕ) :
    (axes : List α) → AxisVal dim axes → ℕ
  | [], _ => 0
  | a :: rest, x =>
      (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val * shapeProd dim rest +
        flatIdx dim rest (restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) x)

@[simp]
public theorem flatIdx_nil {α : Type*} [DecidableEq α] (dim : α → ℕ) (x : AxisVal dim []) :
    flatIdx dim [] x = 0 := by
  rfl

public theorem flatIdx_cons {α : Type*} [DecidableEq α] (dim : α → ℕ) (a : α) (rest : List α)
    (x : AxisVal dim (a :: rest)) :
    flatIdx dim (a :: rest) x =
      (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val * shapeProd dim rest +
        flatIdx dim rest (restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) x) := by
  rfl

/-- `flatIdx` always lies strictly below `shapeProd dim axes`. -/
public theorem flatIdx_lt {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) (x : AxisVal dim axes) :
    flatIdx dim axes x < shapeProd dim axes := by
  induction axes with
  | nil => simp only [flatIdx, shapeProd_nil, Nat.zero_lt_one]
  | cons a rest ih =>
      simp only [flatIdx, shapeProd_cons]
      set s := shapeProd dim rest
      have hx : (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val < dim a :=
        (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).isLt
      have htail : flatIdx dim rest (restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) x) < s :=
        ih (fun b hb ↦ hpos b (List.mem_cons_of_mem a hb)) _
      have hle : (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val + 1 ≤ dim a := hx
      calc (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val * s +
            flatIdx dim rest (restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) x)
          < (x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val * s + s :=
            Nat.add_lt_add_left htail _
        _ = ((x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val + 1) * s := by ring
        _ ≤ dim a * s := Nat.mul_le_mul_right s hle

/-- Row-major flattening of a concatenated axis list `l₁ ++ l₂` decomposes as
`flatIdx l₁ x₁ * shapeProd l₂ + flatIdx l₂ x₂`. -/
public theorem flatIdx_append {α : Type*} [DecidableEq α] (dim : α → ℕ)
    {l₁ l₂ : List α} (hd : l₁.Disjoint l₂) (x₁ : AxisVal dim l₁) (x₂ : AxisVal dim l₂) :
    flatIdx dim (l₁ ++ l₂) (joinVal x₁ x₂) =
      flatIdx dim l₁ x₁ * shapeProd dim l₂ + flatIdx dim l₂ x₂ := by
  induction l₁ with
  | nil =>
      simp only [List.nil_append, flatIdx, zero_mul, zero_add]
      congr 1
      ext a
      rw [joinVal_apply_right x₁ x₂ a List.not_mem_nil]
      rfl
  | cons a rest ih =>
      have hd_rest : rest.Disjoint l₂ := fun b hb ↦ hd (List.mem_cons_of_mem a hb)
      simp only [List.cons_append, flatIdx, shapeProd_append]
      have hhead : (joinVal x₁ x₂ ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val =
          (x₁ ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val := by
        rw [joinVal_apply_left x₁ x₂ _ List.mem_cons_self]
      rw [hhead]
      have htail :
          restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) (joinVal x₁ x₂) =
            joinVal (restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) x₁) x₂ := by
        ext b
        rw [restrictVal_apply]
        by_cases hbr : b.1 ∈ rest
        · have hbc : b.1 ∈ a :: rest := List.mem_cons_of_mem a hbr
          rw [joinVal_apply_left _ _ _ hbc, joinVal_apply_left _ _ _ hbr, restrictVal_apply]
        · have hb2 : b.1 ∈ l₂ :=
            (List.mem_append.mp (List.mem_toFinset.mp b.2)).resolve_left hbr
          have hnbc : b.1 ∉ a :: rest := fun hc ↦ hd hc hb2
          rw [joinVal_apply_right _ _ _ hnbc, joinVal_apply_right _ _ _ hbr]
      rw [htail, ih hd_rest]
      ring

/-- Constructive row-major unflattening of a linear slot index `idx` into `AxisVal dim axes`. -/
public def unflatVal {α : Type*} [DecidableEq α] (dim : α → ℕ) :
    (axes : List α) → (∀ a ∈ axes, 0 < dim a) → ℕ → AxisVal dim axes
  | [], _, _ => fun a ↦ absurd (List.mem_toFinset.mp a.2) List.not_mem_nil
  | a :: rest, hpos, idx => fun b ↦
      let s := shapeProd dim rest
      if hba : b.1 = a then
        have ha : 0 < dim a := hpos a List.mem_cons_self
        have hb : 0 < dim b.1 := by rw [hba]; exact ha
        ⟨(idx / s) % dim b.1, Nat.mod_lt _ hb⟩
      else
        have hmem : b.1 ∈ rest :=
          (List.mem_cons.mp (List.mem_toFinset.mp b.2)).resolve_left hba
        unflatVal dim rest (fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)) (idx % s)
          ⟨b.1, List.mem_toFinset.mpr hmem⟩

/-- Head coordinate of `unflatVal` on `a :: rest`. -/
public theorem unflatVal_cons_head {α : Type*} [DecidableEq α] (dim : α → ℕ) (a : α)
    (rest : List α) (hpos : ∀ c ∈ a :: rest, 0 < dim c) (idx : ℕ) :
    (unflatVal dim (a :: rest) hpos idx
      ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val =
      (idx / shapeProd dim rest) % dim a := by
  simp only [unflatVal, ↓reduceDIte]

/-- Tail coordinate of `unflatVal` on `a :: rest` for `b ≠ a`. -/
public theorem unflatVal_cons_tail {α : Type*} [DecidableEq α] (dim : α → ℕ) (a : α)
    (rest : List α) (hpos : ∀ c ∈ a :: rest, 0 < dim c) (idx : ℕ)
    (b : (a :: rest).toFinset) (hba : b.1 ≠ a) :
    (unflatVal dim (a :: rest) hpos idx b).val =
      (unflatVal dim rest (fun c hc ↦ hpos c (List.mem_cons_of_mem a hc))
        (idx % shapeProd dim rest)
        ⟨b.1, List.mem_toFinset.mpr
          ((List.mem_cons.mp (List.mem_toFinset.mp b.2)).resolve_left hba)⟩).val := by
  simp only [unflatVal, hba, ↓reduceDIte]

/-- `unflatVal` is a left inverse to `flatIdx` on `Nodup` axis lists. -/
public theorem unflatVal_flatIdx {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ a ∈ axes, 0 < dim a) (x : AxisVal dim axes) :
    unflatVal dim axes hpos (flatIdx dim axes x) = x := by
  induction axes with
  | nil =>
      ext a
      exact absurd (List.mem_toFinset.mp a.2) List.not_mem_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)
      set s := shapeProd dim rest
      have hspos : 0 < s := shapeProd_pos hpos_rest
      set xtail := restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) x
      have htail_lt : flatIdx dim rest xtail < s := flatIdx_lt hpos_rest xtail
      ext b
      simp only [unflatVal, flatIdx]
      split_ifs with hba
      · rcases b with ⟨bval, hbmem⟩
        dsimp only at hba ⊢
        subst hba
        have hdiv :
            ((x ⟨bval, List.mem_toFinset.mpr List.mem_cons_self⟩).val * s +
              flatIdx dim rest xtail) / s =
            (x ⟨bval, List.mem_toFinset.mpr List.mem_cons_self⟩).val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hspos,
            Nat.div_eq_of_lt htail_lt, Nat.zero_add]
        rw [hdiv, Nat.mod_eq_of_lt (x ⟨bval, List.mem_toFinset.mpr List.mem_cons_self⟩).isLt]
      · have hmod :
            ((x ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val * s +
              flatIdx dim rest xtail) % s =
            flatIdx dim rest xtail := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htail_lt]
        have hmem : b.1 ∈ rest :=
          (List.mem_cons.mp (List.mem_toFinset.mp b.2)).resolve_left hba
        rw [hmod]
        have hih := congr_arg (fun f ↦ (f ⟨b.1, List.mem_toFinset.mpr hmem⟩).val)
          (ih hnd.2 hpos_rest xtail)
        dsimp only [xtail] at hih
        rw [restrictVal_apply] at hih
        exact hih

/-- `unflatVal` is a right inverse to `flatIdx` for every linear index
`idx < shapeProd dim axes`. -/
public theorem flatIdx_unflatVal {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ a ∈ axes, 0 < dim a)
    {idx : ℕ} (hidx : idx < shapeProd dim axes) :
    flatIdx dim axes (unflatVal dim axes hpos idx) = idx := by
  induction axes generalizing idx with
  | nil =>
      simp only [shapeProd_nil] at hidx
      simp only [flatIdx]
      omega
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)
      set s := shapeProd dim rest
      have hspos : 0 < s := shapeProd_pos hpos_rest
      rw [shapeProd_cons] at hidx
      simp only [flatIdx]
      have hhead : (unflatVal dim (a :: rest) hpos idx
          ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩).val = idx / s := by
        simp only [unflatVal, ↓reduceDIte]
        have hdiv_lt : idx / s < dim a := by
          rw [Nat.div_lt_iff_lt_mul hspos]
          exact hidx
        exact Nat.mod_eq_of_lt hdiv_lt
      have htail :
          restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) (unflatVal dim (a :: rest) hpos idx) =
            unflatVal dim rest hpos_rest (idx % s) := by
        ext b
        have hbmem : b.1 ∈ rest := List.mem_toFinset.mp b.2
        have hne : b.1 ≠ a := fun h ↦ hnd.1 (h ▸ hbmem)
        rw [restrictVal_apply]
        simp only [unflatVal, hne, ↓reduceDIte]
        rfl
      rw [hhead, htail, ih hnd.2 hpos_rest (Nat.mod_lt idx hspos)]
      rw [Nat.mul_comm (idx / s) s]
      exact Nat.div_add_mod idx s

/-- Zeroing out the single coordinate along axis `a` in a multi-index `x`. -/
public def zeroAxis {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes : List α}
    (a : α) (ha : 0 < dim a) (x : AxisVal dim axes) : AxisVal dim axes :=
  fun b ↦ if h : b.1 = a then ⟨0, h ▸ ha⟩ else x b

/-- Zeroing out all coordinates in a list `L` of axes. -/
public def zeroAxes {α : Type*} [DecidableEq α] {dim : α → ℕ} {axes : List α}
    (L : List α) (hpos : ∀ a ∈ L, 0 < dim a) (x : AxisVal dim axes) : AxisVal dim axes :=
  fun b ↦ if h : b.1 ∈ L then ⟨0, hpos b.1 h⟩ else x b

/-- Extracting the coordinate `(x a).val` from the row-major linear index `flatIdx dim axes x`
via integer division by `axisStride` and modulo `dim a`. -/
public theorem flatIdx_div_axisStride_mod {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ b ∈ axes, 0 < dim b)
    (a : axes.toFinset) (x : AxisVal dim axes) :
    (flatIdx dim axes x / axisStride dim axes a.1) % dim a.1 = (x a).val := by
  induction axes with
  | nil => exact absurd (List.mem_toFinset.mp a.2) List.not_mem_nil
  | cons b rest ih =>
      rw [List.nodup_cons] at hnd
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem b hc)
      simp only [flatIdx, axisStride]
      set xtail := restrictVal (fun _ h ↦ List.mem_cons_of_mem b h) x
      split_ifs with hba
      · rcases a with ⟨aval, hamem⟩
        dsimp only at hba ⊢
        subst hba
        have hspos : 0 < shapeProd dim rest := shapeProd_pos hpos_rest
        have hlt : flatIdx dim rest xtail < shapeProd dim rest := flatIdx_lt hpos_rest xtail
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hspos,
          Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt (x _).isLt]
      · have hamem : a.1 ∈ rest :=
          (List.mem_cons.mp (List.mem_toFinset.mp a.2)).resolve_left (Ne.symm hba)
        have hst_pos : 0 < axisStride dim rest a.1 := axisStride_pos hpos_rest a.1
        obtain ⟨k, hk⟩ := dim_mul_axisStride_dvd_shapeProd dim hamem
        have hmul :
            (x ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩).val * shapeProd dim rest =
              ((x ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩).val * k * dim a.1) *
                axisStride dim rest a.1 := by
          rw [hk]
          ring
        rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ hst_pos, Nat.add_mul_mod_self_right]
        have hih := ih hnd.2 hpos_rest ⟨a.1, List.mem_toFinset.mpr hamem⟩ xtail
        dsimp only [xtail] at hih
        rw [restrictVal_apply] at hih
        exact hih

/-- Zeroing coordinate `a` decreases `flatIdx` by exactly `(x a).val * axisStride dim axes a`. -/
public theorem flatIdx_zeroAxis {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ b ∈ axes, 0 < dim b)
    (a : axes.toFinset) (x : AxisVal dim axes) :
    flatIdx dim axes (zeroAxis a.1 (hpos a.1 (List.mem_toFinset.mp a.2)) x) =
      flatIdx dim axes x - (x a).val * axisStride dim axes a.1 := by
  induction axes with
  | nil => exact absurd (List.mem_toFinset.mp a.2) List.not_mem_nil
  | cons b rest ih =>
      rw [List.nodup_cons] at hnd
      have hpos_rest : ∀ c ∈ rest, 0 < dim c := fun c hc ↦ hpos c (List.mem_cons_of_mem b hc)
      simp only [flatIdx, axisStride]
      split_ifs with hba
      · rcases a with ⟨aval, hamem⟩
        dsimp only at hba ⊢
        subst hba
        have hhead : (zeroAxis b (hpos b List.mem_cons_self) x
            ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩).val = 0 := by
          simp only [zeroAxis, ↓reduceDIte]
        have htail :
            restrictVal (fun _ h ↦ List.mem_cons_of_mem b h)
                (zeroAxis b (hpos b List.mem_cons_self) x) =
              restrictVal (fun _ h ↦ List.mem_cons_of_mem b h) x := by
          ext c
          have hne : c.1 ≠ b := fun h ↦ hnd.1 (h ▸ List.mem_toFinset.mp c.2)
          rw [restrictVal_apply, restrictVal_apply]
          simp only [zeroAxis, hne, ↓reduceDIte]
        rw [hhead, zero_mul, zero_add, htail, Nat.add_sub_cancel_left]
      · have hamem : a.1 ∈ rest :=
          (List.mem_cons.mp (List.mem_toFinset.mp a.2)).resolve_left (Ne.symm hba)
        have hhead : (zeroAxis a.1 (hpos a.1 (List.mem_toFinset.mp a.2)) x
            ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩).val =
            (x ⟨b, List.mem_toFinset.mpr List.mem_cons_self⟩).val := by
          simp only [zeroAxis, hba, ↓reduceDIte]
        have htail :
            restrictVal (fun _ h ↦ List.mem_cons_of_mem b h)
                (zeroAxis a.1 (hpos a.1 (List.mem_toFinset.mp a.2)) x) =
              zeroAxis a.1 (hpos_rest a.1 hamem)
                (restrictVal (fun _ h ↦ List.mem_cons_of_mem b h) x) := by
          ext c
          rw [restrictVal_apply]
          simp only [zeroAxis]
          split_ifs
          · rfl
          · rw [restrictVal_apply]
        rw [hhead, htail, ih hnd.2 hpos_rest ⟨a.1, List.mem_toFinset.mpr hamem⟩
          (restrictVal (fun _ h ↦ List.mem_cons_of_mem b h) x)]
        have hxa : (restrictVal (fun _ h ↦ List.mem_cons_of_mem b h) x
            ⟨a.1, List.mem_toFinset.mpr hamem⟩).val = (x a).val := by
          rw [restrictVal_apply]
        have hle : (x a).val * axisStride dim rest a.1 ≤
            flatIdx dim rest (restrictVal (fun _ h ↦ List.mem_cons_of_mem b h) x) := by
          have hcoord := flatIdx_div_axisStride_mod hnd.2 hpos_rest
            ⟨a.1, List.mem_toFinset.mpr hamem⟩
            (restrictVal (fun _ h ↦ List.mem_cons_of_mem b h) x)
          rw [hxa] at hcoord
          rw [← hcoord]
          calc ((flatIdx dim rest _ / axisStride dim rest a.1) % dim a.1) *
                axisStride dim rest a.1
              ≤ (flatIdx dim rest _ / axisStride dim rest a.1) * axisStride dim rest a.1 :=
                Nat.mul_le_mul_right _ (Nat.mod_le _ _)
            _ ≤ flatIdx dim rest _ := Nat.div_mul_le_self _ _
        rw [hxa]
        dsimp only
        omega

/-! ### Row-Major Slot Packing and Unpacking (`main.tex:225, 418, 484`) -/

/-- Pack a tensor `T : Tensor dim axes R` in row-major order into the first `shapeProd dim axes`
slots of an `S`-slot vector, zeroing all unused slots `≥ shapeProd dim axes`. -/
public def packTensor {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S : ℕ}
    (T : Tensor dim axes R) : Fin S → R :=
  fun i ↦
    if i.val < shapeProd dim axes then
      T (unflatVal dim axes hpos i.val)
    else 0

/-- Unpack a tensor `Tensor dim axes R` from an `S`-slot vector by reading slot `flatIdx x`. -/
public def unpackTensor {α R : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S : ℕ}
    (hfit : shapeProd dim axes ≤ S) (v : Fin S → R) : Tensor dim axes R :=
  fun x ↦ v ⟨flatIdx dim axes x, lt_of_lt_of_le (flatIdx_lt hpos x) hfit⟩

/-- Reading `packTensor T` at slot `flatIdx x` recovers `T x`. -/
public theorem packTensor_flatIdx {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ a ∈ axes, 0 < dim a)
    {S : ℕ} (hfit : shapeProd dim axes ≤ S) (T : Tensor dim axes R) (x : AxisVal dim axes) :
    packTensor (S := S) hpos T ⟨flatIdx dim axes x, lt_of_lt_of_le (flatIdx_lt hpos x) hfit⟩ =
      T x := by
  unfold packTensor
  simp only [flatIdx_lt hpos x, ↓reduceIte, unflatVal_flatIdx hnd hpos x]

/-- `packTensor` vanishes on all unused slots `≥ shapeProd dim axes`. -/
public theorem packTensor_eq_zero_of_ge {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S : ℕ}
    (T : Tensor dim axes R) {i : Fin S} (hge : shapeProd dim axes ≤ i.val) :
    packTensor hpos T i = 0 := by
  unfold packTensor
  simp only [not_lt.mpr hge, ↓reduceIte]

/-- Unpacking a packed tensor recovers the original tensor identically. -/
public theorem unpackTensor_packTensor {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes : List α} (hnd : axes.Nodup) (hpos : ∀ a ∈ axes, 0 < dim a)
    {S : ℕ} (hfit : shapeProd dim axes ≤ S) (T : Tensor dim axes R) :
    unpackTensor hpos hfit (packTensor (S := S) hpos T) = T := by
  ext x
  exact packTensor_flatIdx hnd hpos hfit T x

/-- Pointwise `k`-ary product of packed tensors equals packing their Hadamard product (for `k ≥ 1`,
so unused zero slots stay `0`). -/
public theorem prod_packTensor {α R : Type*} [DecidableEq α] [CommSemiring R] {dim : α → ℕ}
    {axes : List α} (hpos : ∀ a ∈ axes, 0 < dim a) {S k : ℕ} (hk : 1 ≤ k)
    (Ts : Fin k → Tensor dim axes R) :
    (fun i : Fin S ↦ ∏ r : Fin k, packTensor hpos (Ts r) i) =
      packTensor hpos (hadamardProd Ts) := by
  ext i
  unfold packTensor
  by_cases hi : i.val < shapeProd dim axes
  · simp only [hi, ↓reduceIte, hadamardProd_apply]
  · simp only [hi, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) rfl

/-! ### Step 1a: Outer Expansion = NOP vs. BSGS Alignment (`main.tex:423–438`) -/

private theorem flatIdx_eq_zero_of_all_zero {α : Type*} [DecidableEq α] (dim : α → ℕ) :
    ∀ (axes : List α) (y : AxisVal dim axes),
      (∀ a : axes.toFinset, (y a).val = 0) → flatIdx dim axes y = 0
  | [], _, _ => rfl
  | a :: rest, y, hall => by
      simp only [flatIdx]
      rw [hall ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩, zero_mul, zero_add]
      exact flatIdx_eq_zero_of_all_zero dim rest
        (restrictVal (fun _ h ↦ List.mem_cons_of_mem a h) y)
        (fun b ↦ by
          rw [restrictVal_apply]
          exact hall _)

/-- Tensor-level expansion placing `T` (shape `axes₁`) into the zero-slice of all missing axes
in `axes₂ ⊇ axes₁` (`main.tex:429, 436`). -/
public def expandPlace {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (T : Tensor dim axes₁ R) : Tensor dim axes₂ R :=
  fun x ↦
    if ∀ a : axes₂.toFinset, a.1 ∉ axes₁ → (x a).val = 0 then
      T (restrictVal hsub x)
    else 0

/-- Outer dimension expansion is a `nop` in FHE (`main.tex:435–437`): prepending outer dimensions
`outerAxes` before `axes₁` leaves the packed slot vector completely unchanged (0 rotations, 0
levels). -/
public theorem outerExpand_eq_nop {α R : Type*} [DecidableEq α] [Zero R] {dim : α → ℕ}
    {outerAxes axes₁ : List α} (hnd : (outerAxes ++ axes₁).Nodup)
    (hpos : ∀ a ∈ outerAxes ++ axes₁, 0 < dim a) {S : ℕ}
    (T : Tensor dim axes₁ R) :
    packTensor (S := S) hpos
        (expandPlace (fun _ h ↦ List.mem_append_right outerAxes h) T) =
      packTensor (S := S) (fun a ha ↦ hpos a (List.mem_append_right outerAxes ha)) T := by
  have hpos₁ : ∀ a ∈ axes₁, 0 < dim a := fun a ha ↦ hpos a (List.mem_append_right outerAxes ha)
  have hposO : ∀ a ∈ outerAxes, 0 < dim a := fun a ha ↦ hpos a (List.mem_append_left axes₁ ha)
  have hd : outerAxes.Disjoint axes₁ :=
    fun _ ha hb ↦ (List.nodup_append.mp hnd).2.2 _ ha _ hb rfl
  have hnd₁ : axes₁.Nodup := (List.nodup_append.mp hnd).2.1
  ext i
  unfold packTensor expandPlace
  by_cases hi₁ : i.val < shapeProd dim axes₁
  · have hi₂ : i.val < shapeProd dim (outerAxes ++ axes₁) := by
      rw [shapeProd_append]
      calc i.val < shapeProd dim axes₁ := hi₁
        _ = 1 * shapeProd dim axes₁ := (one_mul _).symm
        _ ≤ shapeProd dim outerAxes * shapeProd dim axes₁ :=
          Nat.mul_le_mul_right _ (shapeProd_pos hposO)
    simp only [hi₁, hi₂, ↓reduceIte]
    let zO : AxisVal dim outerAxes := fun a ↦ ⟨0, hposO a.1 (List.mem_toFinset.mp a.2)⟩
    let x₁ : AxisVal dim axes₁ := unflatVal dim axes₁ hpos₁ i.val
    have hzO_flat : flatIdx dim outerAxes zO = 0 :=
      flatIdx_eq_zero_of_all_zero dim outerAxes zO (fun _ ↦ rfl)
    have hunflat : unflatVal dim (outerAxes ++ axes₁) hpos i.val = joinVal zO x₁ := by
      have hflat : flatIdx dim (outerAxes ++ axes₁) (joinVal zO x₁) = i.val := by
        rw [flatIdx_append dim hd zO x₁, hzO_flat, zero_mul, zero_add,
          flatIdx_unflatVal hnd₁ hpos₁ hi₁]
      rw [← hflat, unflatVal_flatIdx hnd hpos]
    rw [hunflat]
    have hall : ∀ a : (outerAxes ++ axes₁).toFinset, a.1 ∉ axes₁ → (joinVal zO x₁ a).val = 0 := by
      intro a hna₁
      have haO : a.1 ∈ outerAxes :=
        (List.mem_append.mp (List.mem_toFinset.mp a.2)).resolve_right hna₁
      rw [joinVal_apply_left zO x₁ a haO]
    split_ifs
    rw [restrictVal_joinVal_right hd]
  · simp only [hi₁, ↓reduceIte]
    by_cases hi₂ : i.val < shapeProd dim (outerAxes ++ axes₁)
    · simp only [hi₂, ↓reduceIte]
      have hnot : ¬ ∀ a : (outerAxes ++ axes₁).toFinset, a.1 ∉ axes₁ →
          (unflatVal dim (outerAxes ++ axes₁) hpos i.val a).val = 0 := by
        intro hall
        set x := unflatVal dim (outerAxes ++ axes₁) hpos i.val
        have hxO : flatIdx dim outerAxes
            (restrictVal (fun _ h ↦ List.mem_append_left axes₁ h) x) = 0 := by
          apply flatIdx_eq_zero_of_all_zero
          intro a
          have haO : a.1 ∈ outerAxes := List.mem_toFinset.mp a.2
          rw [restrictVal_apply]
          exact hall ⟨a.1, List.mem_toFinset.mpr (List.mem_append_left axes₁ haO)⟩
            (fun ha₁ ↦ hd haO ha₁)
        have hflat : i.val = flatIdx dim axes₁
            (restrictVal (fun _ h ↦ List.mem_append_right outerAxes h) x) := by
          calc i.val = flatIdx dim (outerAxes ++ axes₁) x :=
                (flatIdx_unflatVal hnd hpos hi₂).symm
            _ = flatIdx dim (outerAxes ++ axes₁)
                  (joinVal (restrictVal (fun _ h ↦ List.mem_append_left axes₁ h) x)
                    (restrictVal (fun _ h ↦ List.mem_append_right outerAxes h) x)) := by
                  rw [joinVal_restrictVal]
            _ = flatIdx dim outerAxes
                  (restrictVal (fun _ h ↦ List.mem_append_left axes₁ h) x) *
                  shapeProd dim axes₁ +
                flatIdx dim axes₁
                  (restrictVal (fun _ h ↦ List.mem_append_right outerAxes h) x) :=
                  flatIdx_append dim hd _ _
            _ = flatIdx dim axes₁
                  (restrictVal (fun _ h ↦ List.mem_append_right outerAxes h) x) := by
                  rw [hxO, zero_mul, zero_add]
        exact hi₁ (hflat ▸ flatIdx_lt hpos₁ _)
      simp only [hnot, ↓reduceIte]
    · simp only [hi₂, ↓reduceIte]

/-- Source-slot lookup map for aligning operand `axes₁` into broadcast shape `axes₂`
(`main.tex:429, 432, 487`). -/
public def expandAlignSrc {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} (hfit₁ : shapeProd dim axes₁ ≤ S) (i : Fin S) : Option (Fin S) :=
  if i.val < shapeProd dim axes₂ then
    let x := unflatVal dim axes₂ hpos₂ i.val
    if ∀ a : axes₂.toFinset, a.1 ∉ axes₁ → (x a).val = 0 then
      some ⟨flatIdx dim axes₁ (restrictVal hsub x),
        lt_of_lt_of_le (flatIdx_lt hpos₁ _) hfit₁⟩
    else none
  else none

/-- Evaluation formula for `expandAlignSrc` on an active slot `i < shapeProd dim axes₂` whose
multi-index `x = unflatVal dim axes₂ hpos₂ i.val` vanishes on all missing axes. -/
public theorem expandAlignSrc_eq_some_of_zero {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} (hfit₁ : shapeProd dim axes₁ ≤ S) (i : Fin S)
    (hi : i.val < shapeProd dim axes₂)
    (hzero : ∀ a : axes₂.toFinset, a.1 ∉ axes₁ →
      (unflatVal dim axes₂ hpos₂ i.val a).val = 0) :
    expandAlignSrc hsub hpos₁ hpos₂ hfit₁ i =
      some ⟨flatIdx dim axes₁ (restrictVal hsub (unflatVal dim axes₂ hpos₂ i.val)),
        lt_of_lt_of_le (flatIdx_lt hpos₁ _) hfit₁⟩ := by
  unfold expandAlignSrc
  simp only [hi, ↓reduceIte]
  split_ifs
  rfl

/-- Evaluation formula for `expandAlignSrc` on a placeholder slot where some missing axis has a
nonzero coordinate. -/
public theorem expandAlignSrc_eq_none_of_nonzero {α : Type*} [DecidableEq α] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} (hfit₁ : shapeProd dim axes₁ ≤ S) (i : Fin S)
    (a : axes₂.toFinset) (hna : a.1 ∉ axes₁)
    (hnz : (unflatVal dim axes₂ hpos₂ i.val a).val ≠ 0) :
    expandAlignSrc hsub hpos₁ hpos₂ hfit₁ i = none := by
  unfold expandAlignSrc
  by_cases hi : i.val < shapeProd dim axes₂
  · simp only [hi, ↓reduceIte]
    split_ifs with hall
    · exact absurd (hall a hna) hnz
    · rfl
  · simp only [hi, ↓reduceIte]

/-- BSGS slot-alignment computes `packTensor (expandPlace T)` identically for every `S ≤ n₁ * n₂`
(`main.tex:428–433, 487`). -/
public theorem bsgs_expand_eq_pack_expandPlace {α R : Type*} [DecidableEq α] [CommSemiring R]
    {dim : α → ℕ} {axes₁ axes₂ : List α} (hnd₁ : axes₁.Nodup)
    (hsub : ∀ a ∈ axes₁, a ∈ axes₂) (hpos₁ : ∀ a ∈ axes₁, 0 < dim a)
    (hpos₂ : ∀ a ∈ axes₂, 0 < dim a) {S : ℕ} [NeZero S]
    (hfit₁ : shapeProd dim axes₁ ≤ S) {n₁ n₂ : ℕ} (hbsgs : S ≤ n₁ * n₂)
    (T : Tensor dim axes₁ R) :
    bsgsMatVec (slotAlignMatrix (expandAlignSrc hsub hpos₁ hpos₂ hfit₁)) n₁ n₂
        (packTensor hpos₁ T) =
      packTensor hpos₂ (expandPlace hsub T) := by
  ext i
  rw [bsgsMatVec_slotAlignMatrix _ hbsgs]
  unfold expandAlignSrc packTensor expandPlace
  by_cases hi : i.val < shapeProd dim axes₂
  · simp only [hi, ↓reduceIte]
    split_ifs with hall
    · simp only [Option.elim_some]
      have hlt := flatIdx_lt hpos₁ (restrictVal hsub (unflatVal dim axes₂ hpos₂ i.val))
      simp only [hlt, ↓reduceIte, unflatVal_flatIdx hnd₁ hpos₁]
    · rfl
  · simp only [hi, ↓reduceIte, Option.elim_none]

/-- Adaptive EinHops operand alignment: executes a `nop` when `axes₁` is a suffix of `axes₂`
(outer-only expansion, `main.tex:435–437`) and BSGS linear transformation otherwise
(`main.tex:428–433`). -/
public def alignOperandSlots {α R : Type*} [DecidableEq α] [CommSemiring R] {dim : α → ℕ}
    {axes₁ axes₂ : List α} (hsub : ∀ a ∈ axes₁, a ∈ axes₂)
    (hpos₁ : ∀ a ∈ axes₁, 0 < dim a) (hpos₂ : ∀ a ∈ axes₂, 0 < dim a)
    {S : ℕ} [NeZero S] (hfit₁ : shapeProd dim axes₁ ≤ S) (n₁ n₂ : ℕ)
    (v : Fin S → R) : Fin S → R :=
  if axes₁ <:+ axes₂ then v
  else bsgsMatVec (slotAlignMatrix (expandAlignSrc hsub hpos₁ hpos₂ hfit₁)) n₁ n₂ v

/-- Both branches of `alignOperandSlots` (outer-expansion NOP and BSGS alignment) produce
`packTensor (expandPlace T)`. -/
public theorem alignOperandSlots_eq_pack_expandPlace {α R : Type*} [DecidableEq α]
    [CommSemiring R] {dim : α → ℕ} {axes₁ axes₂ : List α} (hnd₁ : axes₁.Nodup)
    (hnd₂ : axes₂.Nodup) (hsub : ∀ a ∈ axes₁, a ∈ axes₂) (hpos₁ : ∀ a ∈ axes₁, 0 < dim a)
    (hpos₂ : ∀ a ∈ axes₂, 0 < dim a) {S : ℕ} [NeZero S]
    (hfit₁ : shapeProd dim axes₁ ≤ S) {n₁ n₂ : ℕ} (hbsgs : S ≤ n₁ * n₂)
    (T : Tensor dim axes₁ R) :
    alignOperandSlots hsub hpos₁ hpos₂ hfit₁ n₁ n₂ (packTensor hpos₁ T) =
      packTensor hpos₂ (expandPlace hsub T) := by
  unfold alignOperandSlots
  split_ifs with hsuf
  · rcases hsuf with ⟨outer, rfl⟩
    exact (outerExpand_eq_nop hnd₂ hpos₂ T).symm
  · exact bsgs_expand_eq_pack_expandPlace hnd₁ hsub hpos₁ hpos₂ hfit₁ hbsgs T

/-! ### Step 1b: Multi-Axis Logarithmic Rotate-and-Sum Broadcasting (`main.tex:439–451`) -/

/-- Broadcast along each axis in `toBroadcast` via logarithmic `rotSumDown` (`main.tex:450`). -/
public def broadcastSlotsAxes {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] :
    List α → (Fin S → R) → (Fin S → R)
  | [], v => v
  | a :: rest, v =>
      broadcastSlotsAxes exp axes rest
        (rotSumDown (axisStride (fun b ↦ 2 ^ exp b) axes a) (exp a) v)

/-- Exact number of homomorphic rotations performed by `broadcastSlotsAxes` (`main.tex:450`). -/
public def broadcastRotCount {α : Type*} (exp : α → ℕ) (toBroadcast : List α) : ℕ :=
  (toBroadcast.map exp).sum

/-- Single-axis broadcast theorem on packed tensors: applying `rotSumDown (axisStride a) (exp a)`
copies the `x a = 0` slice across all `2 ^ exp a` coordinates of axis `a` with zero leakage. -/
public theorem rotSumDown_packTensor_zeroSlice {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (exp : α → ℕ) {axes : List α} (hnd : axes.Nodup) {logS : ℕ}
    (hfit : shapeProd (fun b ↦ 2 ^ exp b) axes ≤ 2 ^ logS)
    (a : axes.toFinset)
    {T : Tensor (fun b ↦ 2 ^ exp b) axes R}
    (hslice : ∀ x : AxisVal (fun b ↦ 2 ^ exp b) axes, (x a).val ≠ 0 → T x = 0) :
    rotSumDown (S := 2 ^ logS) (axisStride (fun b ↦ 2 ^ exp b) axes a.1) (exp a.1)
        (packTensor (fun b _ ↦ Nat.two_pow_pos (exp b)) T) =
      packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
        (fun x ↦ T (zeroAxis a.1 (Nat.two_pow_pos (exp a.1)) x)) := by
  let padDim := fun b ↦ 2 ^ exp b
  have hpos : ∀ b ∈ axes, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  have hst_pos : 0 < axisStride padDim axes a.1 := axisStride_pos hpos a.1
  have ha_mem : a.1 ∈ axes := List.mem_toFinset.mp a.2
  have hdvdT : 2 ^ exp a.1 * axisStride padDim axes a.1 ∣ shapeProd padDim axes :=
    dim_mul_axisStride_dvd_shapeProd padDim ha_mem
  have hdvdS : 2 ^ exp a.1 * axisStride padDim axes a.1 ∣ 2 ^ logS := by
    have hpow_tot : shapeProd padDim axes = 2 ^ (axes.map exp).sum := shapeProd_pow2 exp axes
    have hle_exp : (axes.map exp).sum ≤ logS := by
      rw [hpow_tot] at hfit
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hfit
    have htot_dvd : shapeProd padDim axes ∣ 2 ^ logS := by
      rw [hpow_tot]
      exact Nat.pow_dvd_pow 2 hle_exp
    exact dvd_trans hdvdT htot_dvd
  ext i
  rw [rotSumDown_broadcast_block hst_pos hdvdS hdvdT
    (fun j hj ↦ packTensor_eq_zero_of_ge hpos T hj)
    (fun j hj hcoord ↦ by
      unfold packTensor
      simp only [hj, ↓reduceIte]
      apply hslice
      have hEq : (unflatVal padDim axes hpos j.val a).val =
          (j.val / axisStride padDim axes a.1) % 2 ^ exp a.1 := by
        have := flatIdx_div_axisStride_mod hnd hpos a (unflatVal padDim axes hpos j.val)
        rw [flatIdx_unflatVal hnd hpos hj] at this
        exact this.symm
      rw [hEq]
      exact hcoord)]
  by_cases hi : i.val < shapeProd padDim axes
  · simp only [hi, ↓reduceIte]
    set x := unflatVal padDim axes hpos i.val
    have hcoord : (i.val / axisStride padDim axes a.1) % 2 ^ exp a.1 = (x a).val := by
      have := flatIdx_div_axisStride_mod hnd hpos a x
      rw [flatIdx_unflatVal hnd hpos hi] at this
      exact this
    have hflat_zero :
        flatIdx padDim axes (zeroAxis a.1 (Nat.two_pow_pos (exp a.1)) x) =
          i.val - ((i.val / axisStride padDim axes a.1) % 2 ^ exp a.1) *
            axisStride padDim axes a.1 := by
      rw [flatIdx_zeroAxis hnd hpos a x, flatIdx_unflatVal hnd hpos hi, hcoord]
    have hlt_zero : i.val - ((i.val / axisStride padDim axes a.1) % 2 ^ exp a.1) *
        axisStride padDim axes a.1 < shapeProd padDim axes := by
      rw [← hflat_zero]
      exact flatIdx_lt hpos _
    dsimp only [padDim] at hi hlt_zero ⊢
    unfold packTensor
    simp only [hi, hlt_zero, ↓reduceIte]
    rw [← hflat_zero, unflatVal_flatIdx hnd hpos]
  · simp only [hi, ↓reduceIte]
    exact (packTensor_eq_zero_of_ge hpos _ (not_lt.mp hi)).symm

/-- Multi-axis broadcast loop invariant: folding `rotSumDown` over `L` broadcasts the zero-slice
along every axis in `L`. -/
public theorem broadcastSlotsAxes_packTensor {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (exp : α → ℕ) {axes : List α} (hnd : axes.Nodup) {logS : ℕ}
    (hfit : shapeProd (fun b ↦ 2 ^ exp b) axes ≤ 2 ^ logS) :
    ∀ (L : List α) (_hndL : L.Nodup) (_hsubL : ∀ a ∈ L, a ∈ axes)
      (T : Tensor (fun b ↦ 2 ^ exp b) axes R)
      (_hzero : ∀ x : AxisVal (fun b ↦ 2 ^ exp b) axes,
        (∃ a : axes.toFinset, a.1 ∈ L ∧ (x a).val ≠ 0) → T x = 0),
      broadcastSlotsAxes (S := 2 ^ logS) exp axes L
          (packTensor (fun b _ ↦ Nat.two_pow_pos (exp b)) T) =
        packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
          (fun x ↦ T (zeroAxes L (fun b _ ↦ Nat.two_pow_pos (exp b)) x))
  | [], _, _, T, _ => by
      simp only [broadcastSlotsAxes]
      congr 1
  | a :: rest, hndL, hsubL, T, hzero => by
      rw [List.nodup_cons] at hndL
      have ha_mem : a ∈ axes := hsubL a List.mem_cons_self
      have hsub_rest : ∀ b ∈ rest, b ∈ axes := fun b hb ↦ hsubL b (List.mem_cons_of_mem a hb)
      simp only [broadcastSlotsAxes]
      have hstep := rotSumDown_packTensor_zeroSlice exp hnd hfit
        ⟨a, List.mem_toFinset.mpr ha_mem⟩ (T := T)
        (fun x hx ↦ hzero x ⟨⟨a, List.mem_toFinset.mpr ha_mem⟩, List.mem_cons_self, hx⟩)
      rw [hstep]
      have hzero' : ∀ x : AxisVal (fun b ↦ 2 ^ exp b) axes,
          (∃ b : axes.toFinset, b.1 ∈ rest ∧ (x b).val ≠ 0) →
            T (zeroAxis a (Nat.two_pow_pos (exp a)) x) = 0 := by
        rintro x ⟨b, hb_rest, hxb⟩
        apply hzero
        refine ⟨b, List.mem_cons_of_mem a hb_rest, ?_⟩
        have hba : b.1 ≠ a := fun h ↦ hndL.1 (h ▸ hb_rest)
        simp only [zeroAxis, hba, ↓reduceDIte]
        exact hxb
      rw [broadcastSlotsAxes_packTensor exp hnd hfit rest hndL.2 hsub_rest _ hzero']
      congr 1
      ext x
      congr 1
      ext b
      simp only [zeroAxis, zeroAxes]
      by_cases hba : b.1 = a
      · simp only [hba, List.mem_cons_self, ↓reduceDIte]
      · by_cases hbr : b.1 ∈ rest
        · have hmem : b.1 ∈ a :: rest := List.mem_cons_of_mem a hbr
          simp only [hba, hbr, hmem, ↓reduceDIte]
        · have hnmem : b.1 ∉ a :: rest := fun h ↦
            (List.mem_cons.mp h).elim hba hbr
          simp only [hba, hbr, hnmem, ↓reduceDIte]

/-- Broadcasting an aligned operand along `missingAxes spec r` yields the exact packed
`broadcastTensor` (`main.tex:439–451, 487`). -/
public theorem broadcastSlots_expandPlace_eq_pack_broadcastTensor {α R : Type*}
    [DecidableEq α] [AddCommMonoid R] {k : ℕ} (spec : EinsumSpec α k) (exp : α → ℕ)
    {logS : ℕ} (hfit : shapeProd (fun b ↦ 2 ^ exp b) (broadcastAxes spec) ≤ 2 ^ logS)
    (r : Fin k) (T : Tensor (fun b ↦ 2 ^ exp b) (spec.opAxes r) R) :
    broadcastSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (missingAxes spec r)
        (packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
          (expandPlace (opAxes_subset_broadcast spec r) T)) =
      packTensor (fun b _ ↦ Nat.two_pow_pos (exp b))
        (broadcastTensor (opAxes_subset_broadcast spec r) T) := by
  rw [broadcastSlotsAxes_packTensor exp (broadcastAxes_nodup spec) hfit (missingAxes spec r)
    (missingAxes_nodup spec r)
    (fun a ha ↦ ((mem_missingAxes_iff spec r a).mp ha).1)
    (expandPlace (opAxes_subset_broadcast spec r) T)
    (by
      rintro x ⟨a, ha_miss, hxa⟩
      have hna : a.1 ∉ spec.opAxes r := ((mem_missingAxes_iff spec r a.1).mp ha_miss).2
      unfold expandPlace
      have hnot : ¬ ∀ b : (broadcastAxes spec).toFinset, b.1 ∉ spec.opAxes r → (x b).val = 0 :=
        fun hall ↦ hxa (hall a hna)
      simp only [hnot, ↓reduceIte])]
  congr 1
  ext x
  unfold expandPlace
  rw [broadcastTensor_apply]
  have hall : ∀ b : (broadcastAxes spec).toFinset, b.1 ∉ spec.opAxes r →
      (zeroAxes (missingAxes spec r) (fun c _ ↦ Nat.two_pow_pos (exp c)) x b).val = 0 := by
    intro b hnb
    have hb_miss : b.1 ∈ missingAxes spec r :=
      (mem_missingAxes_iff spec r b.1).mpr ⟨List.mem_toFinset.mp b.2, hnb⟩
    simp only [zeroAxes, hb_miss, ↓reduceDIte]
  split_ifs with hcond
  · congr 1
    ext b
    have hb_op : b.1 ∈ spec.opAxes r := List.mem_toFinset.mp b.2
    have hb_nmiss : b.1 ∉ missingAxes spec r := fun h ↦
      ((mem_missingAxes_iff spec r b.1).mp h).2 hb_op
    rw [restrictVal_apply, restrictVal_apply]
    simp only [zeroAxes, hb_nmiss, ↓reduceDIte]
  · exact absurd hall hcond

/-- Broadcast rotation count equals `log₂` of the total broadcast expansion factor
(`main.tex:450`). -/
public theorem broadcastRotCount_eq_log2 {α : Type*} (exp : α → ℕ) (L : List α) :
    broadcastRotCount exp L = Nat.log 2 (shapeProd (fun a ↦ 2 ^ exp a) L) := by
  rw [broadcastRotCount, shapeProd_pow2, Nat.log_pow (by omega : 1 < 2)]

/-! ### Step 3: Outer-Contraction Reduction, Contiguity, and Masking (`main.tex:456–496`) -/

/-- Logarithmic rotate-and-sum reduction over the outer contraction axes `C`
(`main.tex:457, 495`). -/
public def reduceSlotsAxes {α R : Type*} [DecidableEq α] [Add R]
    (exp : α → ℕ) (axes : List α) {S : ℕ} [NeZero S] :
    List α → (Fin S → R) → (Fin S → R)
  | [], v => v
  | c :: rest, v =>
      rotSumUp (axisStride (fun b ↦ 2 ^ exp b) axes c) (exp c)
        (reduceSlotsAxes exp axes rest v)

/-- Exact number of homomorphic rotations performed by `reduceSlotsAxes` (`main.tex:457, 495`). -/
public def reduceRotCount {α : Type*} (exp : α → ℕ) (C : List α) : ℕ :=
  (C.map exp).sum

/-- Formula for `reduceRotCount`. -/
public theorem reduceRotCount_eq {α : Type*} (exp : α → ℕ) (C : List α) :
    reduceRotCount exp C = (C.map exp).sum := by
  rfl

/-- Reduction rotation count equals `log₂` of the total contracted volume (`main.tex:457, 495`). -/
public theorem reduceRotCount_eq_log2 {α : Type*} (exp : α → ℕ) (C : List α) :
    reduceRotCount exp C = Nat.log 2 (shapeProd (fun a ↦ 2 ^ exp a) C) := by
  rw [reduceRotCount, shapeProd_pow2, Nat.log_pow (by omega : 1 < 2)]

/-- Binary indicator mask selecting the contiguous output prefix `[0, N_O)`
(`main.tex:476, 495`). -/
public def outputMask {R : Type*} [Zero R] [One R] {S : ℕ} (N_O : ℕ) : Fin S → R :=
  fun i ↦ if i.val < N_O then 1 else 0

/-- Sequential per-axis outer contraction reduction equals a single outer-block `rotSumUp` with
stride `shapeProd padDim O` and exponent `(C.map exp).sum`. -/
public theorem reduceSlotsAxes_eq_rotSumUp {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (exp : α → ℕ) {S : ℕ} [NeZero S] :
    ∀ (C O : List α), (C ++ O).Nodup → ∀ (v : Fin S → R),
      reduceSlotsAxes exp (C ++ O) C v =
        rotSumUp (shapeProd (fun b ↦ 2 ^ exp b) O) (C.map exp).sum v
  | [], O, _, v => by
      simp only [reduceSlotsAxes, List.map_nil, List.sum_nil, rotSumUp_zero]
  | c :: rest, O, hnd, v => by
      have hnd' : c ∉ rest ++ O ∧ (rest ++ O).Nodup := List.nodup_cons.mp hnd
      have hreduce_tail :
          reduceSlotsAxes exp (c :: rest ++ O) rest v =
            reduceSlotsAxes exp (rest ++ O) rest v := by
        have hnot_rest : c ∉ rest := fun h ↦ hnd'.1 (List.mem_append_left O h)
        clear hnd hnd'
        induction rest generalizing v with
        | nil => rfl
        | cons d ds ih =>
            have hne : c ≠ d := fun h ↦ hnot_rest (h ▸ List.mem_cons_self)
            have hnot_ds : c ∉ ds := fun h ↦ hnot_rest (List.mem_cons_of_mem d h)
            simp only [reduceSlotsAxes, List.cons_append, axisStride, hne, ↓reduceIte]
            congr 1
            have hstep : ∀ L : List α, c ∉ L →
                reduceSlotsAxes exp (c :: (d :: ds ++ O)) L v =
                  reduceSlotsAxes exp (d :: ds ++ O) L v := by
              intro L hncL
              induction L with
              | nil => rfl
              | cons e es ihes =>
                  have hce : c ≠ e := fun h ↦ hncL (h ▸ List.mem_cons_self)
                  simp only [reduceSlotsAxes, axisStride, hce, ↓reduceIte]
                  rw [ihes (fun h ↦ hncL (List.mem_cons_of_mem e h))]
            exact hstep ds hnot_ds
      simp only [reduceSlotsAxes]
      rw [hreduce_tail, reduceSlotsAxes_eq_rotSumUp exp rest O hnd'.2 v]
      have hst : axisStride (fun b ↦ 2 ^ exp b) ((c :: rest) ++ O) c =
          2 ^ (rest.map exp).sum * shapeProd (fun b ↦ 2 ^ exp b) O := by
        simp only [List.cons_append, axisStride, ↓reduceIte, shapeProd_append, shapeProd_pow2]
      rw [hst, rotSumUp_add_exp, List.map_cons, List.sum_cons, Nat.add_comm]

/-- Masked outer-contraction reduction computes `packTensor (reduceTensor P)` contiguously in the
first `shapeProd padDim O` slots and zeros all remaining slots (`main.tex:457–463, 495`). -/
public theorem mask_reduceSlots_eq_pack_reduceTensor {α R : Type*} [DecidableEq α] [CommSemiring R]
    (exp : α → ℕ) {C O : List α} (hnd : (C ++ O).Nodup) {S : ℕ} [NeZero S]
    (hfit : shapeProd (fun b ↦ 2 ^ exp b) (C ++ O) ≤ S)
    (P : Tensor (fun b ↦ 2 ^ exp b) (C ++ O) R) :
    outputMask (S := S) (shapeProd (fun b ↦ 2 ^ exp b) O) *
        reduceSlotsAxes (S := S) exp (C ++ O) C
          (packTensor (S := S) (fun b _ ↦ Nat.two_pow_pos (exp b)) P) =
      packTensor (S := S) (fun b _ ↦ Nat.two_pow_pos (exp b)) (reduceTensor P) := by
  let padDim := fun b ↦ 2 ^ exp b
  have hpos : ∀ b ∈ C ++ O, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  have hposC : ∀ b ∈ C, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  have hposO : ∀ b ∈ O, 0 < padDim b := fun b _ ↦ Nat.two_pow_pos (exp b)
  have hndC : C.Nodup := (List.nodup_append.mp hnd).1
  have hd : C.Disjoint O := fun _ ha hb ↦ (List.nodup_append.mp hnd).2.2 _ ha _ hb rfl
  rw [reduceSlotsAxes_eq_rotSumUp exp C O hnd]
  have hfit_pow : 2 ^ (C.map exp).sum * shapeProd padDim O ≤ S := by
    rw [← shapeProd_pow2 exp C, ← shapeProd_append]
    exact hfit
  ext i
  simp only [Pi.mul_apply, outputMask]
  by_cases hi : i.val < shapeProd padDim O
  · dsimp only [padDim] at hi ⊢
    simp only [hi, ↓reduceIte, one_mul]
    rw [rotSumUp_reduce_block hfit_pow _ i hi]
    unfold packTensor
    simp only [hi, ↓reduceIte, reduceTensor_apply]
    have hpowC : 2 ^ (C.map exp).sum = shapeProd padDim C := (shapeProd_pow2 exp C).symm
    symm
    refine Finset.sum_bij (fun c _ ↦
      (⟨flatIdx padDim C c, hpowC.symm ▸ flatIdx_lt hposC c⟩ : Fin (2 ^ (C.map exp).sum)))
      ?_ ?_ ?_ ?_
    · intro c _
      exact Finset.mem_univ _
    · intro c₁ _ c₂ _ heq
      have hval : flatIdx padDim C c₁ = flatIdx padDim C c₂ := by
        simpa only [Fin.mk.injEq] using heq
      have := congr_arg (unflatVal padDim C hposC) hval
      rwa [unflatVal_flatIdx hndC hposC, unflatVal_flatIdx hndC hposC] at this
    · intro k _
      have hk : k.val < shapeProd padDim C := hpowC ▸ k.isLt
      exact ⟨unflatVal padDim C hposC k.val, Finset.mem_univ _,
        Fin.ext (flatIdx_unflatVal hndC hposC hk)⟩
    · intro c _
      have hflat_join :
          flatIdx padDim (C ++ O) (joinVal c (unflatVal padDim O hposO i.val)) =
            flatIdx padDim C c * shapeProd padDim O + i.val := by
        rw [flatIdx_append padDim hd,
          flatIdx_unflatVal (List.nodup_append.mp hnd).2.1 hposO hi]
      have hlt_tot : flatIdx padDim C c * shapeProd padDim O + i.val <
          shapeProd padDim (C ++ O) := by
        rw [← hflat_join]
        exact flatIdx_lt hpos _
      dsimp only [padDim] at hlt_tot ⊢
      simp only [hlt_tot, ↓reduceIte]
      rw [← hflat_join, unflatVal_flatIdx hnd hpos]
  · dsimp only [padDim] at hi ⊢
    simp only [hi, ↓reduceIte, zero_mul]
    exact (packTensor_eq_zero_of_ge hposO _ (not_lt.mp hi)).symm

/-- Outer 2-D reduction (`"ij->j"`) places every column sum contiguously in slots
`0, 1, …, 2^e₂ - 1` (`main.tex:459`, Figure 5 bottom-left). -/
public theorem outerReduction2D_contiguous {R : Type*} [AddCommMonoid R] {e₁ e₂ S : ℕ} [NeZero S]
    (hfit : 2 ^ e₁ * 2 ^ e₂ ≤ S) (A : Fin (2 ^ e₁) → Fin (2 ^ e₂) → R)
    (v : Fin S → R)
    (hv : ∀ (a : Fin (2 ^ e₁)) (b : Fin (2 ^ e₂)),
      v ⟨a.val * 2 ^ e₂ + b.val, by
        have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
        have : a.val * 2 ^ e₂ + b.val < (a.val + 1) * 2 ^ e₂ := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)⟩ = A a b)
    (b : Fin (2 ^ e₂)) :
    rotSumUp (2 ^ e₂) e₁ v ⟨b.val, lt_of_lt_of_le b.isLt
      (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e₁)) hfit)⟩ =
      ∑ a : Fin (2 ^ e₁), A a b := by
  rw [rotSumUp_reduce_block hfit v _ b.isLt]
  refine Finset.sum_congr rfl fun a _ ↦ hv a b

/-- Inner 2-D reduction (`"ij->i"`) places the `a`-th row sum at strided slot `a * 2^e₂`,
introducing gaps of width `2^e₂ - 1` between adjacent outputs (`main.tex:459`, Figure 5
bottom-right). -/
public theorem innerReduction2D_strided {R : Type*} [AddCommMonoid R] {e₁ e₂ S : ℕ} [NeZero S]
    (hfit : 2 ^ e₁ * 2 ^ e₂ ≤ S) (A : Fin (2 ^ e₁) → Fin (2 ^ e₂) → R)
    (v : Fin S → R)
    (hv : ∀ (a : Fin (2 ^ e₁)) (b : Fin (2 ^ e₂)),
      v ⟨a.val * 2 ^ e₂ + b.val, by
        have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
        have : a.val * 2 ^ e₂ + b.val < (a.val + 1) * 2 ^ e₂ := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)⟩ = A a b)
    (a : Fin (2 ^ e₁)) :
    rotSumUp 1 e₂ v ⟨a.val * 2 ^ e₂, by
      have h0 : 0 < 2 ^ e₂ := Nat.two_pow_pos e₂
      have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
      have : a.val * 2 ^ e₂ < (a.val + 1) * 2 ^ e₂ := by rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)⟩ =
      ∑ b : Fin (2 ^ e₂), A a b := by
  rw [rotSumUp_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [rotUp_apply]
  have hlt : a.val * 2 ^ e₂ + b.val < S := by
    have ha : a.val + 1 ≤ 2 ^ e₁ := a.isLt
    have : a.val * 2 ^ e₂ + b.val < (a.val + 1) * 2 ^ e₂ := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right _ ha) hfit)
  have hfin :
      (⟨(a.val * 2 ^ e₂ + b.val * 1) % S, Nat.mod_lt _ (NeZero.pos S)⟩ : Fin S) =
        ⟨a.val * 2 ^ e₂ + b.val, hlt⟩ := by
    apply Fin.ext
    dsimp only
    rw [mul_one, Nat.mod_eq_of_lt hlt]
  rw [hfin, hv a b]

/-! ### End-to-End EinHops Pipeline, Correctness, and Resource Bounds (`main.tex:481–496, 590`) -/

/-- The complete EinHops FHE slot-space evaluation pipeline (`main.tex:476, 481–496`):
1. Align each packed operand into `broadcastAxes` (NOP for outer-only suffixes, BSGS otherwise).
2. Broadcast each aligned operand across `missingAxes` via `rotSumDown`.
3. Multiply all `k` broadcasted slot vectors via balanced `treeMul`.
4. Reduce over outer `contractAxes` via `rotSumUp`.
5. Multiply by the binary prefix mask `outputMask` whenever contractions occurred. -/
public def einHopsEval {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (spec : EinsumSpec α k) (exp : α → ℕ) (logS n₁ n₂ : ℕ)
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ logS)
    (inputs : Fin k → (Fin (2 ^ logS) → R)) : Fin (2 ^ logS) → R :=
  let padDim := fun a ↦ 2 ^ exp a
  let hpos : ∀ a, 0 < padDim a := fun a ↦ Nat.two_pow_pos (exp a)
  let aligned : Fin k → (Fin (2 ^ logS) → R) := fun r ↦
    alignOperandSlots (opAxes_subset_broadcast spec r)
      (fun a _ ↦ hpos a) (fun a _ ↦ hpos a)
      (le_trans (shapeProd_le_of_subset (spec.opAxes_nodup r)
        (fun a _ ↦ hpos a) (opAxes_subset_broadcast spec r)) hfit)
      n₁ n₂ (inputs r)
  let broadcasted : Fin k → (Fin (2 ^ logS) → R) := fun r ↦
    broadcastSlotsAxes exp (broadcastAxes spec) (missingAxes spec r) (aligned r)
  let prodVec : Fin (2 ^ logS) → R := treeMul (List.ofFn broadcasted)
  let reduced : Fin (2 ^ logS) → R :=
    reduceSlotsAxes exp (broadcastAxes spec) (contractAxes spec) prodVec
  if (contractAxes spec).isEmpty then reduced
  else outputMask (shapeProd padDim spec.outAxes) * reduced

/-- **End-to-End EinHops Correctness Theorem** (`main.tex:115, 196, 418–496`):
executing the EinHops FHE slot-space pipeline (BSGS/NOP alignment → `rotSumDown` broadcast →
`treeMul` SIMD multiplication → `rotSumUp` outer reduction → final binary mask) on zero-padded,
row-major packed operands produces the exact row-major packed encoding of the zero-padded
mathematical einsum result `evalEinsum spec dim ops`. -/
public theorem einHopsEval_correct {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k) {dim : α → ℕ} (exp : α → ℕ)
    (hpad : ∀ a, dim a ≤ 2 ^ exp a) {logS n₁ n₂ : ℕ}
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ logS)
    (hbsgs : 2 ^ logS ≤ n₁ * n₂)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R) :
    einHopsEval spec exp logS n₁ n₂ hfit
        (fun r ↦ packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (ops r))) =
      packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (evalEinsum spec dim ops)) := by
  let padDim := fun a ↦ 2 ^ exp a
  have hpos : ∀ a, 0 < padDim a := fun a ↦ Nat.two_pow_pos (exp a)
  unfold einHopsEval
  dsimp only
  have hbcast : ∀ r : Fin k,
      broadcastSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (missingAxes spec r)
        (alignOperandSlots (opAxes_subset_broadcast spec r)
          (fun a _ ↦ hpos a) (fun a _ ↦ hpos a)
          (le_trans (shapeProd_le_of_subset (spec.opAxes_nodup r)
            (fun a _ ↦ hpos a) (opAxes_subset_broadcast spec r)) hfit)
          n₁ n₂ (packTensor (fun a _ ↦ hpos a) (zeroPadTensor (ops r)))) =
        packTensor (fun a _ ↦ hpos a)
          (broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r))) := by
    intro r
    rw [alignOperandSlots_eq_pack_expandPlace (spec.opAxes_nodup r) (broadcastAxes_nodup spec)
      (opAxes_subset_broadcast spec r) (fun a _ ↦ hpos a) (fun a _ ↦ hpos a) _ hbsgs]
    exact broadcastSlots_expandPlace_eq_pack_broadcastTensor spec exp hfit r
      (zeroPadTensor (ops r))
  simp_rw [hbcast]
  have hprod :
      treeMul (List.ofFn fun r : Fin k ↦
        packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a)
          (broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r)))) =
        packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a)
          (hadamardProd fun r : Fin k ↦
            broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r))) := by
    ext i
    rw [treeMul_ofFn]
    exact congr_fun (prod_packTensor (fun a _ ↦ hpos a) hk _) i
  rw [hprod]
  rw [← evalEinsum_zeroPad spec hpad ops, ← einsum_eq_three_step_decomp spec padDim]
  by_cases hempty : (contractAxes spec).isEmpty
  · simp only [hempty, ↓reduceIte]
    have hnil : contractAxes spec = [] := List.isEmpty_iff.mp hempty
    set P := hadamardProd (fun r : Fin k ↦
      broadcastTensor (opAxes_subset_broadcast spec r) (zeroPadTensor (ops r)))
    have hmask :
        outputMask (S := 2 ^ logS) (shapeProd padDim spec.outAxes) *
            reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
              (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P) =
          reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
            (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P) := by
      have hshape : shapeProd padDim (broadcastAxes spec) = shapeProd padDim spec.outAxes := by
        rw [broadcastAxes_eq, hnil, List.nil_append]
      have hred : reduceSlotsAxes (S := 2 ^ logS) exp (broadcastAxes spec) (contractAxes spec)
          (packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P) =
          packTensor (S := 2 ^ logS) (fun a _ ↦ hpos a) P := by
        rw [hnil]
        rfl
      rw [hred]
      ext i
      simp only [Pi.mul_apply, outputMask]
      by_cases hi : i.val < shapeProd padDim spec.outAxes
      · simp only [hi, ↓reduceIte, one_mul]
      · simp only [hi, ↓reduceIte, zero_mul]
        exact (packTensor_eq_zero_of_ge (fun a _ ↦ hpos a) P (hshape.symm ▸ not_lt.mp hi)).symm
    rw [← hmask]
    exact mask_reduceSlots_eq_pack_reduceTensor exp (broadcastAxes_nodup spec) hfit P
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hempty)]
    exact mask_reduceSlots_eq_pack_reduceTensor exp (broadcastAxes_nodup spec) hfit _

/-- Unpacking the output of `einHopsEval` on any logical output multi-index `y` recovers the
exact mathematical einsum value `evalEinsum spec dim ops y` (`main.tex:185, 495`). -/
public theorem einHopsEval_unpack_logical {α R : Type*} [DecidableEq α] [CommSemiring R] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k) {dim : α → ℕ} (exp : α → ℕ)
    (hpad : ∀ a, dim a ≤ 2 ^ exp a) {logS n₁ n₂ : ℕ}
    (hfit : shapeProd (fun a ↦ 2 ^ exp a) (broadcastAxes spec) ≤ 2 ^ logS)
    (hbsgs : 2 ^ logS ≤ n₁ * n₂)
    (ops : (r : Fin k) → Tensor dim (spec.opAxes r) R)
    (y : AxisVal dim spec.outAxes) :
    unpackTensor (fun a _ ↦ Nat.two_pow_pos (exp a))
        (le_trans (shapeProd_le_of_subset spec.outAxes_nodup
          (fun a _ ↦ Nat.two_pow_pos (exp a))
          (fun _ h ↦ List.mem_append_right _ h)) hfit)
        (einHopsEval spec exp logS n₁ n₂ hfit
          (fun r ↦ packTensor (fun a _ ↦ Nat.two_pow_pos (exp a)) (zeroPadTensor (ops r))))
        (embedVal hpad y) =
      evalEinsum spec dim ops y := by
  rw [einHopsEval_correct hk spec exp hpad hfit hbsgs ops,
    unpackTensor_packTensor spec.outAxes_nodup, zeroPadTensor_embedVal hpad]

/-- Multiplicative level budget of the EinHops pipeline (`main.tex:453, 590`):
at most 1 level if any operand requires BSGS alignment, plus `treeMulDepth k` levels for the
`k`-operand balanced SIMD product tree, plus 1 level for the final binary mask when contracting. -/
public def einHopsMultDepth {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) : ℕ :=
  (if ∃ r : Fin k, ¬ (spec.opAxes r) <:+ broadcastAxes spec then 1 else 0) +
    treeMulDepth k +
    (if (contractAxes spec).isEmpty then 0 else 1)

/-- Formula for `einHopsMultDepth`. -/
public theorem einHopsMultDepth_eq {α : Type*} [DecidableEq α] {k : ℕ} (spec : EinsumSpec α k) :
    einHopsMultDepth spec =
      (if ∃ r : Fin k, ¬ (spec.opAxes r) <:+ broadcastAxes spec then 1 else 0) +
        treeMulDepth k +
        (if (contractAxes spec).isEmpty then 0 else 1) := by
  rfl

/-- General multiplicative level bound: at most `⌈log₂ k⌉ + 2` levels (`main.tex:453, 590`). -/
public theorem einHopsMultDepth_le {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (spec : EinsumSpec α k) :
    einHopsMultDepth spec ≤ Nat.clog 2 k + 2 := by
  unfold einHopsMultDepth
  rw [treeMulDepth_eq_clog hk]
  split_ifs <;> omega

/-- Every binary (`k = 2`) einsum operation executes within at most `3` multiplicative levels
(`main.tex:590`). -/
public theorem einHopsMultDepth_binary {α : Type*} [DecidableEq α] (spec : EinsumSpec α 2) :
    einHopsMultDepth spec ≤ 3 := by
  have h := einHopsMultDepth_le (by decide : 1 ≤ 2) spec
  have hclog : Nat.clog 2 2 = 1 := by decide
  omega

/-- Every ternary (`k = 3`) einsum operation (such as chained matrix multiplication
`"ij,jk,kl->il"` or bilinear transform `"ik,jkl,il->ij"`) executes within at most `4`
multiplicative levels (`main.tex:590`). -/
public theorem einHopsMultDepth_ternary {α : Type*} [DecidableEq α] (spec : EinsumSpec α 3) :
    einHopsMultDepth spec ≤ 4 := by
  have h := einHopsMultDepth_le (by decide : 1 ≤ 3) spec
  have hclog : Nat.clog 2 3 = 2 := by decide
  omega

/-- Pure element-wise / suffix-aligned operations with no contraction (such as `k`-way Hadamard
products `"ij,ij,ij->ij"`) require zero alignment and zero masking levels, consuming only
`Nat.clog 2 k` levels (`main.tex:590`). -/
public theorem einHopsMultDepth_of_aligned_no_contract {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (spec : EinsumSpec α k)
    (haligned : ∀ r : Fin k, spec.opAxes r <:+ broadcastAxes spec)
    (hnocontract : contractAxes spec = []) :
    einHopsMultDepth spec = Nat.clog 2 k := by
  unfold einHopsMultDepth
  have hnoex : ¬ ∃ r : Fin k, ¬ (spec.opAxes r) <:+ broadcastAxes spec := by
    push Not
    exact haligned
  have hempty : (contractAxes spec).isEmpty = true := List.isEmpty_iff.mpr hnocontract
  simp only [hnoex, hempty, ↓reduceIte, treeMulDepth_eq_clog hk, zero_add, add_zero]

end Papers.arxiv_2507_07972
