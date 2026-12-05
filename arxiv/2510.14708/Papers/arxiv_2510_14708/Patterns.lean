module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Xuan Son, Nguyen Quoc Anh, Phat T.
   Tran-Truong, Le Thanh Tuan, Pham Thanh Nghiem, "SLIE: A Secure and Lightweight Cryptosystem
   for Data Sharing in IoT Healthcare Services", arXiv:2510.14708,
   https://arxiv.org/abs/2510.14708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

/-!
# WKD-IBE Pattern Space, Hierarchical Delegation, and Disjoint Slot Partitions

This module formalizes the Wildcard Key Derivation Identity-Based Encryption (WKD-IBE) pattern
space `(ℤ_p* ∪ {⊥})^ℓ` of SLIE (`arXiv:2510.14708`, Section 1 and Section 3.2, `main.tex:101-102`,
`main.tex:147-151`, `main.tex:201`).

## Main definitions

- `Papers.arxiv_2510_14708.WKDPattern`: length-`ℓ` patterns over `(ZMod p)ˣ ∪ {⊥}`, where
  `none` represents a wildcard slot `⊥` and `some u` represents a fixed attribute `u ∈ (ZMod p)ˣ`.
- `Papers.arxiv_2510_14708.WKDPattern.Refines`: the hierarchical pattern-matching and delegation
  partial order (`P₁.Refines P₂` iff every fixed slot of `P₁` agrees with `P₂`).
- `Papers.arxiv_2510_14708.WKDPattern.specialize`: left-priority pattern specialization filling
  wildcard slots of a base pattern from a delegation delta.
- `Papers.arxiv_2510_14708.DepartmentPartition`: pairwise disjoint slot partitions encoding
  multiple concurrent healthcare departments.

## Main results

- `Papers.arxiv_2510_14708.WKDPattern.not_refines_of_strict`: strict hierarchical delegation is
  asymmetric (irreversible).
- `Papers.arxiv_2510_14708.WKDPattern.specialize_comm_of_disjoint`: specializations supported on
  disjoint slot sets commute.
- `Papers.arxiv_2510_14708.WKDPattern.specialize_noncomm_of_conflict` and
  `Papers.arxiv_2510_14708.WKDPattern.exists_noncomm_specialize`: overlapping slot assignments
  with distinct unit values do not commute (for prime `p ≥ 3` and `ℓ ≥ 1`).
- `Papers.arxiv_2510_14708.DepartmentPartition.specialize_comm` and
  `Papers.arxiv_2510_14708.DepartmentPartition.slot_isolation`: concurrent healthcare departments
  encoded as disjoint slot partitions commute and isolate one another's slots.
-/

public section

namespace Papers.arxiv_2510_14708

/-- A WKD-IBE pattern of length `ℓ` over `(ℤ_p* ∪ {⊥})^ℓ` (`main.tex:201`), where `none` denotes a
wildcard slot `⊥` and `some u` denotes a fixed nonzero attribute `u ∈ (ZMod p)ˣ`. -/
abbrev WKDPattern (p ℓ : ℕ) : Type :=
  Fin ℓ → Option (ZMod p)ˣ

namespace WKDPattern

variable {p ℓ : ℕ}

/-- The all-wildcard pattern `(⊥, …, ⊥)` with no fixed slots (top delegation authority). -/
def allWildcard (p ℓ : ℕ) : WKDPattern p ℓ :=
  fun _ ↦ none

/-- Embed a full identity vector `(Fin ℓ → (ZMod p)ˣ)` as a wildcard-free pattern. -/
def ofFull (x : Fin ℓ → (ZMod p)ˣ) : WKDPattern p ℓ :=
  fun i ↦ some (x i)

/-- A pattern fixing a single slot `i` to `u` and leaving all other slots wildcard. -/
def single (i : Fin ℓ) (u : (ZMod p)ˣ) : WKDPattern p ℓ :=
  fun j ↦ if j = i then some u else none

/-- Extract the underlying `ZMod p` scalar of slot `i`, mapping wildcard `none` to `0`. -/
def slotVal (P : WKDPattern p ℓ) (i : Fin ℓ) : ZMod p :=
  match P i with
  | some u => (u : ZMod p)
  | none => 0

/-- The finite set of fixed (non-wildcard) slot indices of `P`. -/
def fixedSlots (P : WKDPattern p ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i ↦ (P i).isSome

/-- The finite set of wildcard (`none`) slot indices of `P`. -/
def wildcardSlots (P : WKDPattern p ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i ↦ (P i).isNone

/-- A pattern is full if it contains no wildcard slots. -/
def IsFull (P : WKDPattern p ℓ) : Prop :=
  ∀ i : Fin ℓ, (P i).isSome

/-- Hierarchical pattern refinement (delegation matching): `P₁.Refines P₂` holds when every fixed
slot of `P₁` has the exact same value in `P₂`, allowing `P₂` to specialize wildcard slots of `P₁`.
-/
def Refines (P₁ P₂ : WKDPattern p ℓ) : Prop :=
  ∀ i : Fin ℓ, ∀ u : (ZMod p)ˣ, P₁ i = some u → P₂ i = some u

/-- Left-priority pattern specialization: fixed slots of `P` are preserved and wildcard slots of `P`
are filled from `δ`. -/
def specialize (P δ : WKDPattern p ℓ) : WKDPattern p ℓ :=
  fun i ↦ (P i).or (δ i)

/-- A pattern `P` is supported inside a slot subset `S` if all of its fixed slots lie in `S`. -/
def SupportedIn (P : WKDPattern p ℓ) (S : Finset (Fin ℓ)) : Prop :=
  P.fixedSlots ⊆ S

/-- Evaluation of `allWildcard` at any slot is `none`. -/
@[simp] theorem allWildcard_apply (i : Fin ℓ) : allWildcard p ℓ i = none := by
  rfl

/-- Evaluation of `ofFull` at slot `i` is `some (x i)`. -/
@[simp] theorem ofFull_apply (x : Fin ℓ → (ZMod p)ˣ) (i : Fin ℓ) :
    ofFull x i = some (x i) := by
  rfl

/-- Evaluation of `single` at its target slot. -/
@[simp] theorem single_apply_same (i : Fin ℓ) (u : (ZMod p)ˣ) :
    single i u i = some u := by
  simp only [single, ↓reduceIte]

/-- Evaluation of `single` away from its target slot. -/
@[simp] theorem single_apply_ne {i j : Fin ℓ} (h : j ≠ i) (u : (ZMod p)ˣ) :
    single i u j = none := by
  simp only [single, h, ↓reduceIte]

/-- Slot-value evaluation on `ofFull`. -/
theorem slotVal_ofFull (x : Fin ℓ → (ZMod p)ˣ) (i : Fin ℓ) :
    (ofFull x).slotVal i = (x i : ZMod p) := by
  rfl

/-- Slot-value evaluation on `allWildcard`. -/
theorem slotVal_allWildcard (i : Fin ℓ) :
    (allWildcard p ℓ).slotVal i = 0 := by
  rfl

/-- Slot-value evaluation when a slot is fixed. -/
@[simp] theorem slotVal_of_eq_some {P : WKDPattern p ℓ} {i : Fin ℓ} {u : (ZMod p)ˣ}
    (h : P i = some u) : P.slotVal i = (u : ZMod p) := by
  simp only [slotVal, h]

/-- Slot-value evaluation when a slot is wildcard. -/
@[simp] theorem slotVal_of_eq_none {P : WKDPattern p ℓ} {i : Fin ℓ} (h : P i = none) :
    P.slotVal i = 0 := by
  simp only [slotVal, h]

/-- Membership in `fixedSlots`. -/
@[simp] theorem mem_fixedSlots {P : WKDPattern p ℓ} {i : Fin ℓ} :
    i ∈ P.fixedSlots ↔ (P i).isSome := by
  simp only [fixedSlots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `wildcardSlots`. -/
@[simp] theorem mem_wildcardSlots {P : WKDPattern p ℓ} {i : Fin ℓ} :
    i ∈ P.wildcardSlots ↔ (P i).isNone := by
  simp only [wildcardSlots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Fixed slots and wildcard slots are disjoint. -/
theorem disjoint_fixedSlots_wildcardSlots (P : WKDPattern p ℓ) :
    Disjoint P.fixedSlots P.wildcardSlots := by
  rw [Finset.disjoint_left]
  intro i hfix hwild
  rw [mem_fixedSlots] at hfix
  rw [mem_wildcardSlots] at hwild
  cases h : P i <;> simp [h] at hfix hwild

/-- Fixed slots and wildcard slots partition all `ℓ` slots. -/
theorem fixedSlots_union_wildcardSlots (P : WKDPattern p ℓ) :
    P.fixedSlots ∪ P.wildcardSlots = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_fixedSlots, mem_wildcardSlots, Finset.mem_univ, iff_true]
  cases P i <;> simp

/-- `single i u` has fixed slot set `{i}`. -/
@[simp] theorem fixedSlots_single (i : Fin ℓ) (u : (ZMod p)ˣ) :
    (single i u).fixedSlots = {i} := by
  ext j
  simp only [mem_fixedSlots, single, Finset.mem_singleton]
  by_cases hji : j = i
  · simp [hji]
  · simp [hji]

/-- `ofFull x` is always a full pattern. -/
theorem isFull_ofFull (x : Fin ℓ → (ZMod p)ˣ) : (ofFull x).IsFull := by
  intro i
  rfl

/-- Characterization of `IsFull`. -/
theorem isFull_iff {P : WKDPattern p ℓ} : P.IsFull ↔ ∀ i : Fin ℓ, (P i).isSome := by
  rfl

/-- Characterization of `Refines`. -/
theorem refines_iff {P₁ P₂ : WKDPattern p ℓ} :
    P₁.Refines P₂ ↔ ∀ i : Fin ℓ, ∀ u : (ZMod p)ˣ, P₁ i = some u → P₂ i = some u := by
  rfl

/-- Characterization of `SupportedIn`. -/
theorem supportedIn_iff {P : WKDPattern p ℓ} {S : Finset (Fin ℓ)} :
    P.SupportedIn S ↔ P.fixedSlots ⊆ S := by
  rfl

/-- Apply a refinement witness at a fixed slot. -/
theorem Refines.apply {P₁ P₂ : WKDPattern p ℓ} (h : P₁.Refines P₂) {i : Fin ℓ} {u : (ZMod p)ˣ}
    (h₁ : P₁ i = some u) : P₂ i = some u :=
  h i u h₁

/-- Evaluation of `specialize` at a fixed slot of the base pattern keeps the base value. -/
@[simp] theorem specialize_of_some {P δ : WKDPattern p ℓ} {i : Fin ℓ} {u : (ZMod p)ˣ}
    (h : P i = some u) : (P.specialize δ) i = some u := by
  simp only [specialize, h, Option.some_or]

/-- Evaluation of `specialize` at a wildcard slot of the base pattern takes the delta value. -/
@[simp] theorem specialize_of_none {P δ : WKDPattern p ℓ} {i : Fin ℓ}
    (h : P i = none) : (P.specialize δ) i = δ i := by
  simp only [specialize, h, Option.none_or]

/-- Refinement is reflexive. -/
theorem refines_refl (P : WKDPattern p ℓ) : P.Refines P :=
  fun _ _ h ↦ h

/-- Refinement is transitive (multi-hop hierarchical delegation). -/
theorem refines_trans {P₁ P₂ P₃ : WKDPattern p ℓ} (h₁₂ : P₁.Refines P₂) (h₂₃ : P₂.Refines P₃) :
    P₁.Refines P₃ :=
  fun i u h ↦ h₂₃ i u (h₁₂ i u h)

/-- Refinement is antisymmetric. -/
theorem refines_antisymm {P₁ P₂ : WKDPattern p ℓ} (h₁₂ : P₁.Refines P₂) (h₂₁ : P₂.Refines P₁) :
    P₁ = P₂ := by
  funext i
  cases h₁ : P₁ i with
  | none =>
    cases h₂ : P₂ i with
    | none => rfl
    | some v =>
      have hcontr : P₁ i = some v := h₂₁ i v h₂
      rw [h₁] at hcontr
      cases hcontr
  | some u => exact (h₁₂ i u h₁).symm

/-- Strict hierarchical delegation is asymmetric (irreversible): if `P₁` strictly refines to `P₂`,
then `P₂` cannot delegate back to `P₁`. -/
theorem not_refines_of_strict {P₁ P₂ : WKDPattern p ℓ} (h₁₂ : P₁.Refines P₂) (hne : P₁ ≠ P₂) :
    ¬ P₂.Refines P₁ :=
  fun h₂₁ ↦ hne (refines_antisymm h₁₂ h₂₁)

/-- The all-wildcard pattern refines to every pattern. -/
theorem allWildcard_refines (P : WKDPattern p ℓ) : (allWildcard p ℓ).Refines P := by
  intro i u h
  rw [allWildcard_apply] at h
  cases h

/-- Refinement preserves fixed slots monotonically. -/
theorem fixedSlots_subset_of_refines {P₁ P₂ : WKDPattern p ℓ} (h : P₁.Refines P₂) :
    P₁.fixedSlots ⊆ P₂.fixedSlots := by
  intro i hi
  rw [mem_fixedSlots] at hi ⊢
  cases h₁ : P₁ i with
  | none => simp [h₁] at hi
  | some u => simp [h i u h₁]

/-- Refinement shrinks wildcard slots antitonicallly. -/
theorem wildcardSlots_subset_of_refines {P₁ P₂ : WKDPattern p ℓ} (h : P₁.Refines P₂) :
    P₂.wildcardSlots ⊆ P₁.wildcardSlots := by
  intro i hi
  rw [mem_wildcardSlots] at hi ⊢
  cases h₁ : P₁ i with
  | none => rfl
  | some u =>
    have h₂ := h i u h₁
    simp [h₂] at hi

/-- A full pattern refines only to itself. -/
theorem eq_of_isFull_of_refines {P₁ P₂ : WKDPattern p ℓ} (hfull : P₁.IsFull)
    (href : P₁.Refines P₂) : P₁ = P₂ := by
  funext i
  cases h₁ : P₁ i with
  | none =>
    have := hfull i
    simp [h₁] at this
  | some u => exact (href i u h₁).symm

/-- Decidability of `Refines` for finite-length WKD-IBE patterns. -/
instance instDecidableRefines (P₁ P₂ : WKDPattern p ℓ) : Decidable (P₁.Refines P₂) :=
  decidable_of_iff (∀ i : Fin ℓ, P₁ i = none ∨ P₂ i = P₁ i) <| by
    constructor
    · intro h i u h₁
      rcases h i with hnone | heq
      · rw [h₁] at hnone
        cases hnone
      · rw [heq, h₁]
    · intro h i
      cases h₁ : P₁ i with
      | none => exact Or.inl rfl
      | some u => exact Or.inr (h i u h₁)

/-- A pattern `P` fails to refine a full pattern `ofFull x` iff some fixed slot disagrees with `x`.
-/
theorem not_refines_ofFull_iff {P : WKDPattern p ℓ} {x : Fin ℓ → (ZMod p)ˣ} :
    ¬ P.Refines (ofFull x) ↔ ∃ i : Fin ℓ, ∃ u : (ZMod p)ˣ, P i = some u ∧ u ≠ x i := by
  constructor
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    intro i u hiu
    simp only [ofFull_apply, Option.some.injEq]
    exact (hall i u hiu).symm
  · rintro ⟨i, u, hiu, hne⟩ href
    have hEq := href i u hiu
    simp only [ofFull_apply, Option.some.injEq] at hEq
    exact hne hEq.symm

/-- Specializing a pattern always yields a refinement of the base pattern. -/
theorem refines_specialize (P δ : WKDPattern p ℓ) : P.Refines (P.specialize δ) := by
  intro i u h
  exact specialize_of_some h

/-- Specialization by `allWildcard` is a right identity. -/
@[simp] theorem specialize_allWildcard (P : WKDPattern p ℓ) :
    P.specialize (allWildcard p ℓ) = P := by
  funext i
  cases h : P i with
  | none => simp [specialize_of_none h]
  | some u => simp [specialize_of_some h]

/-- Specialization from `allWildcard` is a left identity. -/
@[simp] theorem allWildcard_specialize (δ : WKDPattern p ℓ) :
    (allWildcard p ℓ).specialize δ = δ := by
  funext i
  exact specialize_of_none (allWildcard_apply i)

/-- Pattern specialization is associative. -/
theorem specialize_assoc (P δ₁ δ₂ : WKDPattern p ℓ) :
    (P.specialize δ₁).specialize δ₂ = P.specialize (δ₁.specialize δ₂) := by
  funext i
  cases hP : P i <;> cases h₁ : δ₁ i <;>
    simp only [specialize, hP, h₁, Option.some_or, Option.none_or]

/-- `P₁.Refines P₂` iff `P₂` is obtained by specializing `P₁` with some delta pattern. -/
theorem refines_iff_exists_specialize {P₁ P₂ : WKDPattern p ℓ} :
    P₁.Refines P₂ ↔ ∃ δ : WKDPattern p ℓ, P₁.specialize δ = P₂ := by
  constructor
  · intro h
    refine ⟨P₂, ?_⟩
    funext i
    cases h₁ : P₁ i with
    | none => exact specialize_of_none h₁
    | some u => rw [specialize_of_some h₁, h i u h₁]
  · rintro ⟨δ, rfl⟩
    exact refines_specialize P₁ δ

/-- Disjoint-slot commutativity (`main.tex:201`): two specializations supported on disjoint slot
sets commute identically on every base pattern `P`. -/
theorem specialize_comm_of_disjoint (P δ₁ δ₂ : WKDPattern p ℓ)
    (hdisj : Disjoint δ₁.fixedSlots δ₂.fixedSlots) :
    (P.specialize δ₁).specialize δ₂ = (P.specialize δ₂).specialize δ₁ := by
  funext i
  cases hP : P i with
  | some u => simp only [specialize, hP, Option.some_or]
  | none =>
    cases h₁ : δ₁ i with
    | none =>
      cases h₂ : δ₂ i <;> simp only [specialize, hP, h₁, h₂, Option.none_or, Option.some_or]
    | some u =>
      cases h₂ : δ₂ i with
      | none => simp only [specialize, hP, h₁, h₂, Option.none_or, Option.some_or]
      | some v =>
        exfalso
        have hi₁ : i ∈ δ₁.fixedSlots := by simp [mem_fixedSlots, h₁]
        have hi₂ : i ∈ δ₂.fixedSlots := by simp [mem_fixedSlots, h₂]
        exact Finset.disjoint_left.mp hdisj hi₁ hi₂

/-- Overlapping-slot non-commutativity (`main.tex:102`, `main.tex:201`): if a wildcard slot `i` of
`P` receives distinct fixed assignments `u ≠ v` in `δ₁` and `δ₂`, then the two specialization
orders yield distinct patterns. -/
theorem specialize_noncomm_of_conflict {P δ₁ δ₂ : WKDPattern p ℓ} {i : Fin ℓ}
    {u v : (ZMod p)ˣ} (hP : P i = none) (h₁ : δ₁ i = some u) (h₂ : δ₂ i = some v) (hne : u ≠ v) :
    (P.specialize δ₁).specialize δ₂ ≠ (P.specialize δ₂).specialize δ₁ := by
  intro heq
  have hi := congrFun heq i
  have hlhs : ((P.specialize δ₁).specialize δ₂) i = some u := by
    have hstep : (P.specialize δ₁) i = some u := by rw [specialize_of_none hP, h₁]
    exact specialize_of_some hstep
  have hrhs : ((P.specialize δ₂).specialize δ₁) i = some v := by
    have hstep : (P.specialize δ₂) i = some v := by rw [specialize_of_none hP, h₂]
    exact specialize_of_some hstep
  rw [hlhs, hrhs, Option.some.injEq] at hi
  exact hne hi

/-- For any prime `p ≥ 3` and pattern length `ℓ ≥ 1`, there exist two distinct units in `(ZMod p)ˣ`
and hence non-commuting delegations on `allWildcard p ℓ`. -/
theorem exists_noncomm_specialize (hprime : p.Prime) (hp : 3 ≤ p) (hℓ : 1 ≤ ℓ) :
    ∃ δ₁ δ₂ : WKDPattern p ℓ,
      ((allWildcard p ℓ).specialize δ₁).specialize δ₂ ≠
        ((allWildcard p ℓ).specialize δ₂).specialize δ₁ := by
  have : Fact p.Prime := ⟨hprime⟩
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  have htwo_ne : ((2 : ZMod p) ≠ 0) := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let u₁ : (ZMod p)ˣ := 1
  let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) htwo_ne
  have hne : u₁ ≠ u₂ := by
    intro heq
    have hval : (1 : ZMod p) = (2 : ZMod p) := congrArg Units.val heq
    have hzero : (1 : ZMod p) = 0 := by
      have hsub : (2 : ZMod p) - 1 = 1 := by
        rw [show (2 : ZMod p) = 1 + 1 by norm_num, add_sub_cancel_right]
      rw [← hval, sub_self] at hsub
      exact hsub.symm
    exact one_ne_zero hzero
  refine ⟨single i₀ u₁, single i₀ u₂, ?_⟩
  exact specialize_noncomm_of_conflict (i := i₀) (u := u₁) (v := u₂)
    (allWildcard_apply i₀) (single_apply_same i₀ u₁) (single_apply_same i₀ u₂) hne

/-- Combine two patterns of lengths `ℓ₁` and `ℓ₂` into a pattern of length `ℓ₁ + ℓ₂` (used to pair
clinical role slots with time-expiry slots). -/
def append {ℓ₁ ℓ₂ : ℕ} (P₁ : WKDPattern p ℓ₁) (P₂ : WKDPattern p ℓ₂) :
    WKDPattern p (ℓ₁ + ℓ₂) :=
  Fin.addCases P₁ P₂

/-- Evaluating `append` on the left component recovers `P₁`. -/
@[simp] theorem append_castAdd {ℓ₁ ℓ₂ : ℕ} (P₁ : WKDPattern p ℓ₁) (P₂ : WKDPattern p ℓ₂)
    (i : Fin ℓ₁) : (P₁.append P₂) (Fin.castAdd ℓ₂ i) = P₁ i := by
  exact Fin.addCases_left i

/-- Evaluating `append` on the right component recovers `P₂`. -/
@[simp] theorem append_natAdd {ℓ₁ ℓ₂ : ℕ} (P₁ : WKDPattern p ℓ₁) (P₂ : WKDPattern p ℓ₂)
    (j : Fin ℓ₂) : (P₁.append P₂) (Fin.natAdd ℓ₁ j) = P₂ j := by
  exact Fin.addCases_right j

/-- Pattern refinement decomposes componentwise across `append`. -/
theorem append_refines_iff {ℓ₁ ℓ₂ : ℕ} {P₁ Q₁ : WKDPattern p ℓ₁} {P₂ Q₂ : WKDPattern p ℓ₂} :
    (P₁.append P₂).Refines (Q₁.append Q₂) ↔ P₁.Refines Q₁ ∧ P₂.Refines Q₂ := by
  constructor
  · intro h
    refine ⟨fun i u hi ↦ ?_, fun j u hj ↦ ?_⟩
    · simpa only [append_castAdd] using h (Fin.castAdd ℓ₂ i) u (by simpa only [append_castAdd])
    · simpa only [append_natAdd] using h (Fin.natAdd ℓ₁ j) u (by simpa only [append_natAdd])
  · rintro ⟨h₁, h₂⟩ k u hk
    refine Fin.addCases (fun i hi ↦ ?_) (fun j hj ↦ ?_) k hk
    · simpa only [append_castAdd] using h₁ i u (by simpa only [append_castAdd] using hi)
    · simpa only [append_natAdd] using h₂ j u (by simpa only [append_natAdd] using hj)

end WKDPattern

/-- A partition of `ℓ` WKD-IBE pattern slots into pairwise disjoint subsets indexed by concurrent
healthcare departments `κ` (`main.tex:201`). -/
@[ext] structure DepartmentPartition (κ : Type*) (ℓ : ℕ) where
  /-- The subset of pattern slots owned by department `d`. -/
  slots : κ → Finset (Fin ℓ)
  /-- Distinct departments own disjoint slot sets. -/
  pairwise_disjoint : Pairwise fun d₁ d₂ ↦ Disjoint (slots d₁) (slots d₂)

namespace DepartmentPartition

variable {κ : Type*} {p ℓ : ℕ}

/-- Specializations belonging to distinct departments of a `DepartmentPartition` commute on every
base pattern `P`. -/
theorem specialize_comm (D : DepartmentPartition κ ℓ) {d₁ d₂ : κ} (hne : d₁ ≠ d₂)
    (P δ₁ δ₂ : WKDPattern p ℓ) (h₁ : δ₁.SupportedIn (D.slots d₁))
    (h₂ : δ₂.SupportedIn (D.slots d₂)) :
    (P.specialize δ₁).specialize δ₂ = (P.specialize δ₂).specialize δ₁ :=
  WKDPattern.specialize_comm_of_disjoint P δ₁ δ₂
    ((D.pairwise_disjoint hne).mono h₁ h₂)

/-- Cross-department slot isolation: specializing with a delta supported in department `d₁` leaves
every slot owned by any other department `d₂ ≠ d₁` unchanged. -/
theorem slot_isolation (D : DepartmentPartition κ ℓ) {d₁ d₂ : κ} (hne : d₁ ≠ d₂)
    (P δ : WKDPattern p ℓ) (hδ : δ.SupportedIn (D.slots d₁)) {i : Fin ℓ} (hi : i ∈ D.slots d₂) :
    (P.specialize δ) i = P i := by
  have hnot : i ∉ δ.fixedSlots := fun hmem ↦
    Finset.disjoint_left.mp (D.pairwise_disjoint hne) (hδ hmem) hi
  have hnone : δ i = none := by
    cases h : δ i with
    | none => rfl
    | some u =>
      exfalso
      exact hnot (by simp [WKDPattern.mem_fixedSlots, h])
  cases hP : P i with
  | none => rw [WKDPattern.specialize_of_none hP, hnone]
  | some u => rw [WKDPattern.specialize_of_some hP]

end DepartmentPartition

end Papers.arxiv_2510_14708
