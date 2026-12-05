module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Koji Nuida, "Cyclic
   Equalizability of Words and Its Application to Card-Based Cryptography", arXiv:2507.04916
   (v1), https://arxiv.org/abs/2507.04916v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.CyclicEqualizability.Basic

import Mathlib.Data.List.OfFn

/-!
# Cyclic Equality and Simultaneous Insertions

This module formalizes Sections 2 and 3 of Kazumasa Shinagawa and Koji Nuida,
*Cyclic Equalizability of Words and Its Application to Card-Based Cryptography*
(`arXiv:2507.04916v1`), bridging the paper's fixed-length vector notation over finite alphabets
and binary words `{0, 1}` (`Bool`, with `false` = `0` and `true` = `1`) to
`PaperLib.Combinatorics.Words`.

## Main declarations

- `Papers.arxiv_2507_04916.hammingWeight`: Hamming weight $\mathrm{wt}(w)$ of a binary word.
- `Papers.arxiv_2507_04916.CyclicallyEqualPair`,
  `Papers.arxiv_2507_04916.CyclicallyEqualFamily`,
  `Papers.arxiv_2507_04916.cyclicallyEqualPair_equiv`:
  modular cyclic equality on fixed-length word tuples and equivalence with `List.IsRotated`.
- `Papers.arxiv_2507_04916.SimDeltaInsert`, `Papers.arxiv_2507_04916.SingleColDeltaInsert`,
  `Papers.arxiv_2507_04916.CyclicallyEqualizable`:
  simultaneous $\Delta$-insertions, single-column insertions, and $\Delta$-cyclic equalizability.
- `Papers.arxiv_2507_04916.cyclicallyEqualizable_iff_head_nil`,
  `Papers.arxiv_2507_04916.cyclicallyEqual_insertConst`,
  `Papers.arxiv_2507_04916.cyclicallyEqualizable_iff_of_simDeltaInsert`,
  `Papers.arxiv_2507_04916.cyclicallyEqualizable_iff_of_simDeltaDelete`:
  initial-gap normalization, equal-spacing insertion stability, and invariance under simultaneous
  $\Delta$-insertions and $\Delta$-deletions.

## Source correspondence

Formalizes Sections 2–3 of `arXiv:2507.04916v1`:
- Section 2: `CyclicallyEqualPair`, `CyclicallyEqualFamily`,
  `cyclicallyEqualPair_equiv`, `cyclicallyEqualPair_iff_isRotated`.
- Section 2 (, Remark 2.3): `SimDeltaInsert`,
  `SingleColDeltaInsert`, `simDeltaInsert_iff_reflTransGen_singleColDeltaInsert`.
- Section 2:
  `CyclicallyEqualizable`, `cyclicallyEqualizable_iff_head_nil`.
- Section 3:
  `cyclicallyEqual_insertConst`, `cyclicallyEqualizable_iff_of_simDeltaInsert`,
  `cyclicallyEqualizable_iff_of_simDeltaDelete`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_04916

open List

/-! ### Binary Hamming weight and modular cyclic equality -/

section BasicNotations

/-- Hamming weight of a binary word over `Bool` (`false` = `0`, `true` = `1`), equal to the
number of occurrences of `true`. -/
def hammingWeight (w : List Bool) : ℕ := w.countTrue

/-- Defining equation for `hammingWeight`. -/
lemma hammingWeight_def (w : List Bool) : hammingWeight w = w.countTrue := rfl

/-- Characterization of `hammingWeight` in terms of `List.count true`. -/
@[simp, grind =]
lemma hammingWeight_eq_count_true (w : List Bool) : hammingWeight w = w.count true := by
  rw [hammingWeight_def, List.countTrue_def]

/-- Two fixed-length words `w₁, w₂ : Fin n → α` are cyclically equal if there exists an integer
shift `δ` such that `w₂ j = w₁ ((j + δ) mod n)` for every `j : Fin n`. -/
def CyclicallyEqualPair {α : Type*} {n : ℕ} (w₁ w₂ : Fin n → α) : Prop :=
  ∃ δ : ℤ, ∀ j : Fin n,
    w₂ j = w₁ ⟨(((j.1 : ℤ) + δ).emod (n : ℤ)).toNat, Int.ofNat_lt.mp (by
      have h0 : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.zero_lt_of_lt j.2)
      change (((((j.1 : ℤ) + δ) % (n : ℤ)).toNat : ℤ)) < n
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
      exact Int.emod_lt_of_pos _ h0)⟩

/-- Defining equation for `CyclicallyEqualPair`. -/
lemma cyclicallyEqualPair_def {α : Type*} {n : ℕ} (w₁ w₂ : Fin n → α) :
    CyclicallyEqualPair w₁ w₂ =
      ∃ δ : ℤ, ∀ j : Fin n,
        w₂ j = w₁ ⟨(((j.1 : ℤ) + δ).emod (n : ℤ)).toNat, Int.ofNat_lt.mp (by
          have h0 : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.zero_lt_of_lt j.2)
          change (((((j.1 : ℤ) + δ) % (n : ℤ)).toNat : ℤ)) < n
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
          exact Int.emod_lt_of_pos _ h0)⟩ := rfl

/-- Modular cyclic equality `CyclicallyEqualPair` coincides with `List.IsRotated` on `List.ofFn`. -/
theorem cyclicallyEqualPair_iff_isRotated {α : Type*} {n : ℕ} (w₁ w₂ : Fin n → α) :
    CyclicallyEqualPair w₁ w₂ ↔ List.ofFn w₁ ~r List.ofFn w₂ := by
  cases n with
  | zero =>
    constructor
    · intro _; simp [Subsingleton.elim w₁ w₂]
    · intro _; exact ⟨0, fun j ↦ j.elim0⟩
  | succ m =>
    have hm : 0 < (List.ofFn w₁).length := by simp
    rw [List.isRotated_iff_exists_int_getElem hm]
    constructor
    · rintro ⟨δ, hδ⟩
      refine ⟨by simp, δ, fun j hj ↦ ?_⟩
      simp only [List.length_ofFn] at hj
      have h := hδ ⟨j, hj⟩
      simp only [List.length_ofFn, List.getElem_ofFn]
      exact h
    · rintro ⟨_, δ, hδ⟩
      refine ⟨δ, fun j ↦ ?_⟩
      have hj : j.1 < (List.ofFn w₂).length := by rw [List.length_ofFn]; exact j.2
      have h := hδ j.1 hj
      simp only [List.length_ofFn, List.getElem_ofFn] at h
      exact h

/-- Cyclic equality `CyclicallyEqualPair` is an equivalence relation on fixed-length words. -/
theorem cyclicallyEqualPair_equiv {α : Type*} {n : ℕ} :
    Equivalence (CyclicallyEqualPair (α := α) (n := n)) where
  refl w := (cyclicallyEqualPair_iff_isRotated w w).mpr (List.IsRotated.refl _)
  symm h := (cyclicallyEqualPair_iff_isRotated _ _).mpr
    ((cyclicallyEqualPair_iff_isRotated _ _).mp h).symm
  trans h₁ h₂ := (cyclicallyEqualPair_iff_isRotated _ _).mpr
    (((cyclicallyEqualPair_iff_isRotated _ _).mp h₁).trans
      ((cyclicallyEqualPair_iff_isRotated _ _).mp h₂))

/-- Pairwise cyclic equality for a `k`-tuple of fixed-length words `w : Fin k → Fin n → α`. -/
def CyclicallyEqualFamily {α : Type*} {k n : ℕ} (w : Fin k → Fin n → α) : Prop :=
  ∀ i j : Fin k, CyclicallyEqualPair (w i) (w j)

/-- Defining equation for `CyclicallyEqualFamily`. -/
lemma cyclicallyEqualFamily_def {α : Type*} {k n : ℕ} (w : Fin k → Fin n → α) :
    CyclicallyEqualFamily w = ∀ i j : Fin k, CyclicallyEqualPair (w i) (w j) := rfl

/-- Characterization of `CyclicallyEqualFamily` via `List.IsCyclicallyEqual`. -/
@[simp, grind =]
theorem cyclicallyEqualFamily_iff_isCyclicallyEqual {α : Type*} {k n : ℕ}
    (w : Fin k → Fin n → α) :
    CyclicallyEqualFamily w ↔ List.IsCyclicallyEqual (fun i ↦ List.ofFn (w i)) := by
  simp only [cyclicallyEqualFamily_def, List.isCyclicallyEqual_def,
    cyclicallyEqualPair_iff_isRotated]

end BasicNotations

/-! ### Simultaneous $\Delta$-insertions and $\Delta$-cyclic equalizability -/

section InsertionAndEqualizability

/-- Simultaneous $\Delta$-insertion transforming a family `w : Fin k → List α` into `w'`. -/
def SimDeltaInsert {α : Type*} {k : ℕ} (Δ : Set α) (w w' : Fin k → List α) : Prop :=
  List.IsSimInsert Δ w w'

/-- Defining equation for `SimDeltaInsert`. -/
lemma simDeltaInsert_def {α : Type*} {k : ℕ} (Δ : Set α) (w w' : Fin k → List α) :
    SimDeltaInsert Δ w w' = List.IsSimInsert Δ w w' := rfl

/-- Characterization of `SimDeltaInsert` via gap-wise insertion words. -/
@[simp, grind =]
theorem simDeltaInsert_iff {α : Type*} {k : ℕ} {Δ : Set α} {w w' : Fin k → List α} :
    SimDeltaInsert Δ w w' ↔
      ∃ (n : ℕ) (v : Fin k → Fin n → α) (u : Fin (n + 1) → List α),
        (∀ j, ∀ c ∈ u j, c ∈ Δ) ∧
          (∀ i, w i = List.ofFn (v i)) ∧ (∀ i, w' i = List.insertAtGaps u (v i)) :=
  List.isSimInsert_iff

/-- Single-column $\Delta$-insertion inserting one letter `c ∈ Δ` at a common gap position. -/
def SingleColDeltaInsert {α : Type*} {k : ℕ} (Δ : Set α) (w w' : Fin k → List α) : Prop :=
  List.SingleColInsert Δ w w'

/-- Defining equation for `SingleColDeltaInsert`. -/
lemma singleColDeltaInsert_def {α : Type*} {k : ℕ} (Δ : Set α) (w w' : Fin k → List α) :
    SingleColDeltaInsert Δ w w' = List.SingleColInsert Δ w w' := rfl

/-- Characterization of `SingleColDeltaInsert` via gap-wise single-letter insertion. -/
@[simp, grind =]
theorem singleColDeltaInsert_iff {α : Type*} {k : ℕ} {Δ : Set α} {w w' : Fin k → List α} :
    SingleColDeltaInsert Δ w w' ↔
      ∃ (n : ℕ) (v : Fin k → Fin n → α) (r : Fin (n + 1)) (c : α),
        c ∈ Δ ∧ (∀ i, w i = List.ofFn (v i)) ∧
          (∀ i, w' i = List.insertAtGaps (fun j ↦ if j = r then [c] else []) (v i)) :=
  List.singleColInsert_iff

/-- A simultaneous $\Delta$-insertion between uniform-length tuples decomposes into finitely many
single-column $\Delta$-insertions. -/
theorem simDeltaInsert_iff_reflTransGen_singleColDeltaInsert {α : Type*} {k : ℕ} {Δ : Set α}
    {w w' : Fin k → List α} (hlen : ∃ n, ∀ i, (w i).length = n) :
    SimDeltaInsert Δ w w' ↔ Relation.ReflTransGen (SingleColDeltaInsert Δ) w w' :=
  List.isSimInsert_iff_reflTransGen_singleColInsert hlen

/-- A family of words `w : Fin k → List α` is $\Delta$-cyclically equalizable if there exists a
cyclically equal family `w'` obtained from `w` by a simultaneous $\Delta$-insertion. -/
def CyclicallyEqualizable {α : Type*} {k : ℕ} (Δ : Set α) (w : Fin k → List α) : Prop :=
  List.IsCyclicallyEqualizable Δ w

/-- Defining equation for `CyclicallyEqualizable`. -/
lemma cyclicallyEqualizable_def {α : Type*} {k : ℕ} (Δ : Set α) (w : Fin k → List α) :
    CyclicallyEqualizable Δ w = List.IsCyclicallyEqualizable Δ w := rfl

/-- Characterization of `CyclicallyEqualizable` via `List.IsCyclicallyEqualizable`. -/
@[simp, grind =]
theorem cyclicallyEqualizable_iff {α : Type*} {k : ℕ} {Δ : Set α} {w : Fin k → List α} :
    CyclicallyEqualizable Δ w ↔
      ∃ w' : Fin k → List α, SimDeltaInsert Δ w w' ∧ List.IsCyclicallyEqual w' :=
  List.isCyclicallyEqualizable_iff

/-- $\Delta$-cyclic equalizability can always be witnessed with an empty initial gap word
`u 0 = []`. -/
theorem cyclicallyEqualizable_iff_head_nil {α : Type*} {k : ℕ} {Δ : Set α}
    {w : Fin k → List α} :
    CyclicallyEqualizable Δ w ↔
      ∃ (n : ℕ) (v : Fin k → Fin n → α) (u : Fin (n + 1) → List α),
        u 0 = [] ∧ (∀ j, ∀ c ∈ u j, c ∈ Δ) ∧ (∀ i, w i = List.ofFn (v i)) ∧
          List.IsCyclicallyEqual (fun i ↦ List.insertAtGaps u (v i)) := by
  constructor
  · intro h
    have h' := h
    rw [cyclicallyEqualizable_iff] at h'
    rcases h' with ⟨w', hsim, _⟩
    rw [simDeltaInsert_iff] at hsim
    rcases hsim with ⟨n, v, _, _, hw, _⟩
    cases n with
    | zero =>
      refine ⟨0, v, fun _ ↦ [], rfl, fun _ _ hc ↦ (List.not_mem_nil hc).elim, hw, ?_⟩
      have hnil : (fun i ↦ List.insertAtGaps (fun _ : Fin 1 ↦ ([] : List α)) (v i)) =
          fun _ ↦ [] := by
        funext i
        exact List.insertAtGaps_zero _ _
      rw [hnil]
      exact List.IsCyclicallyEqual.refl []
    | succ m =>
      have hlen : ∃ n ≥ 1, ∀ i, (w i).length = n :=
        ⟨m + 1, Nat.succ_le_succ (Nat.zero_le _), fun i ↦ by rw [hw i, List.length_ofFn]⟩
      rcases (List.isCyclicallyEqualizable_iff_head_nil hlen).mp h with
        ⟨n', v', u', _, hu0, hΔ', hw', hcyc'⟩
      exact ⟨n', v', u', hu0, hΔ', hw', hcyc'⟩
  · rintro ⟨n, v, u, _, hΔ, hw, hcyc⟩
    rw [cyclicallyEqualizable_iff]
    exact ⟨fun i ↦ List.insertAtGaps u (v i),
      simDeltaInsert_iff.mpr ⟨n, v, u, hΔ, hw, fun _ ↦ rfl⟩, hcyc⟩

/-- Inserting the same block `c^μ` after every letter preserves pairwise cyclic equality. -/
theorem cyclicallyEqual_insertConst {α : Type*} {k : ℕ} {w : Fin k → List α}
    (hcyc : List.IsCyclicallyEqual w) (c : α) (μ : ℕ) :
    List.IsCyclicallyEqual (fun i ↦ (w i).flatMap (fun a ↦ a :: List.replicate μ c)) :=
  hcyc.insertConst μ c

/-- Simultaneous $\Delta$-insertion preserves $\Delta$-cyclic equalizability. -/
theorem cyclicallyEqualizable_iff_of_simDeltaInsert {α : Type*} {k : ℕ} {Δ : Set α}
    {w w' : Fin k → List α} (h : SimDeltaInsert Δ w w') :
    CyclicallyEqualizable Δ w ↔ CyclicallyEqualizable Δ w' :=
  List.isCyclicallyEqualizable_iff_of_isSimInsert h

/-- Simultaneous $\Delta$-deletion preserves $\Delta$-cyclic equalizability. -/
theorem cyclicallyEqualizable_iff_of_simDeltaDelete {α : Type*} {k : ℕ} {Δ : Set α}
    {w w' : Fin k → List α} (h : SimDeltaInsert Δ w' w) :
    CyclicallyEqualizable Δ w ↔ CyclicallyEqualizable Δ w' :=
  (cyclicallyEqualizable_iff_of_simDeltaInsert h).symm

end InsertionAndEqualizability

end Papers.arxiv_2507_04916
