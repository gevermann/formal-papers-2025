module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357 (v3), https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.MeshPattern.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Largest-Element Slot Insertion for Mesh Pattern Occurrences

Order-preserving largest-element slot-insertion and deletion engine on `Equiv.Perm (Fin n)` under
standard Lean axioms. Inserting `Fin.last n` at slot `s : Fin (n + 1)` into `π'` gives an
equivalence `insertMaxEquiv n : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1))`
with inverse `(maxPos π, eraseMax π)`. Lifting `e' : Fin k ↪o Fin n` across `s.succAboveOrderEmb`
preserves planar mesh boxes at old positions `s.succAbove q'` and places `s` into the top-row box
`(meshBoxX (liftOrderEmb s e') s, Fin.last k)`.

## Main declarations

* `insertMax`, `maxPos`, `eraseMax`, `insertMaxEquiv`: slot insertion, deletion, and slot sums.
* `liftOrderEmb`, `unliftOrderEmb`, `exists_liftOrderEmb_of_notMem_range`,
  `perm_eq_last_of_apply_eq_s`: order-embedding lifting, restriction, and index forcing at `s`.
* `meshBox_liftOrderEmb_succAbove`, `meshBoxY_liftOrderEmb_self`,
  `val_meshBoxX_liftOrderEmb_self`, `liftOrderEmb_isMeshEmbedding_iff`, `oldMeshEmbeddingEquiv`,
  `card_old_meshEmbeddings_eq_meshCount_of_top_row_unshaded`,
  `meshCount_insertMax_of_top_row_unshaded`: mesh-box transition and survival formulas.

## Source correspondence

* Slot-insertion decompositions in `arXiv:2501.00357v3` (`mesh_pattern_123_321-v3.tex`,
  lines 746–1510): Subsections 2.3, 2.4, and 3.2.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics Equiv

/-! ### 1. Largest-element slot insertion, deletion, and equivalence -/

private def predAboveNe {n : ℕ} (p x : Fin (n + 1)) (hx : x ≠ p) : Fin n :=
  if hlt : x.val < p.val then ⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩
  else ⟨x.val - 1, by have hne : x.val ≠ p.val := fun h ↦ hx (Fin.ext h); have := x.isLt; omega⟩

private lemma succAbove_predAboveNe {n : ℕ} (p x : Fin (n + 1)) (hx : x ≠ p) :
    p.succAbove (predAboveNe p x hx) = x := by
  have hne : x.val ≠ p.val := fun h ↦ hx (Fin.ext h)
  by_cases hlt : x.val < p.val
  · have hcs : (predAboveNe p x hx).castSucc = x := by apply Fin.ext; simp [predAboveNe, hlt]
    rw [Fin.succAbove_of_castSucc_lt p _ (hcs.symm ▸ hlt), hcs]
  · have hle : p ≤ (predAboveNe p x hx).castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, predAboveNe, hlt, ↓reduceDIte]; omega
    rw [Fin.succAbove_of_le_castSucc p _ hle]; apply Fin.ext
    simp only [Fin.val_succ, predAboveNe, hlt, ↓reduceDIte]; omega

private lemma predAboveNe_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    predAboveNe p (p.succAbove i) (Fin.succAbove_ne p i) = i :=
  Fin.succAbove_right_injective (succAbove_predAboveNe p (p.succAbove i) (Fin.succAbove_ne p i))

private lemma succAbove_lt_self_iff {n : ℕ} (s : Fin (n + 1)) (i : Fin n) :
    s.succAbove i < s ↔ i.castSucc < s := by
  by_cases h : i.castSucc < s
  · rw [Fin.succAbove_of_castSucc_lt s i h]
  · rw [Fin.succAbove_of_le_castSucc s i (not_lt.mp h)]
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h ⊢; omega

/-- Insert the new maximum value `Fin.last n` into `π' : Perm (Fin n)` at 0-indexed slot `s`. -/
def insertMax {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := s.succAboveCases (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (fun i ↦ (π' i).castSucc)
  invFun := Fin.lastCases s (fun y ↦ s.succAbove (π'.symm y))
  left_inv x := by refine s.succAboveCases ?_ ?_ x <;> simp
  right_inv y := by refine Fin.lastCases ?_ ?_ y <;> simp

theorem insertMax_def {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    ⇑(insertMax s π') =
      s.succAboveCases (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (fun i ↦ (π' i).castSucc) := by rfl
@[simp, grind =] theorem insertMax_self {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    insertMax s π' s = Fin.last n := by simp [insertMax]
@[simp, grind =] theorem insertMax_succAbove {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n))
    (i : Fin n) : insertMax s π' (s.succAbove i) = (π' i).castSucc := by simp [insertMax]
@[simp, grind =] theorem symm_insertMax_last {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    (insertMax s π').symm (Fin.last n) = s := by simp [insertMax]
@[simp, grind =] theorem symm_insertMax_castSucc {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n))
    (y : Fin n) : (insertMax s π').symm y.castSucc = s.succAbove (π'.symm y) := by
  simp [insertMax]
theorem insertMax_zero_zero {n : ℕ} (π' : Perm (Fin n)) :
    insertMax 0 π' 0 = Fin.last n := insertMax_self 0 π'
@[simp, grind =] theorem insertMax_zero_succ {n : ℕ} (π' : Perm (Fin n)) (i : Fin n) :
    insertMax 0 π' i.succ = (π' i).castSucc := by
  simpa using insertMax_succAbove (0 : Fin (n + 1)) π' i
@[simp, grind =] theorem insertMax_last_castSucc {n : ℕ} (π' : Perm (Fin n)) (i : Fin n) :
    insertMax (Fin.last n) π' i.castSucc = (π' i).castSucc := by
  simpa using insertMax_succAbove (Fin.last n) π' i
theorem insertMax_last_last {n : ℕ} (π' : Perm (Fin n)) :
    insertMax (Fin.last n) π' (Fin.last n) = Fin.last n := insertMax_self (Fin.last n) π'

/-- Explicit formula for `insertMax s π' x` at positions strictly to the left of `s`. -/
theorem insertMax_apply_of_lt {n : ℕ} {s x : Fin (n + 1)} (π' : Perm (Fin n)) (hx : x < s) :
    insertMax s π' x = (π' ⟨x.val, lt_of_lt_of_le hx (Nat.le_of_lt_succ s.isLt)⟩).castSucc := by
  let i : Fin n := ⟨x.val, lt_of_lt_of_le hx (Nat.le_of_lt_succ s.isLt)⟩
  have hsi : s.succAbove i = x := Fin.ext (by rw [Fin.succAbove_of_castSucc_lt s i hx]; rfl)
  have h := insertMax_succAbove s π' i; rwa [hsi] at h

/-- Explicit formula for `insertMax s π' x` at positions strictly to the right of `s`. -/
theorem insertMax_apply_of_gt {n : ℕ} {s x : Fin (n + 1)} (π' : Perm (Fin n)) (hx : s < x) :
    insertMax s π' x =
      (π' ⟨x.val - 1, Nat.sub_lt_right_of_lt_add (Nat.one_le_of_lt hx) x.isLt⟩).castSucc := by
  let i : Fin n := ⟨x.val - 1, Nat.sub_lt_right_of_lt_add (Nat.one_le_of_lt hx) x.isLt⟩
  have hle : s ≤ i.castSucc := by simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, i]; omega
  have hsi : s.succAbove i = x := Fin.ext <| by
    rw [Fin.succAbove_of_le_castSucc s i hle]; simp [i]; omega
  have h := insertMax_succAbove s π' i; rwa [hsi] at h

theorem insertMax_succAbove_lt_succAbove_iff {n : ℕ} (s : Fin (n + 1))
    (π' : Perm (Fin n)) (i j : Fin n) :
    insertMax s π' (s.succAbove i) < insertMax s π' (s.succAbove j) ↔ π' i < π' j := by simp
theorem insertMax_succAbove_lt_self {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n))
    (i : Fin n) : insertMax s π' (s.succAbove i) < insertMax s π' s := by
  rw [insertMax_succAbove, insertMax_self]; exact Fin.castSucc_lt_last (π' i)
theorem not_insertMax_self_lt {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n))
    (x : Fin (n + 1)) : ¬ insertMax s π' s < insertMax s π' x := by
  rw [insertMax_self]; exact not_lt_of_ge (Fin.le_last _)
theorem insertMax_lt_self_iff {n : ℕ} {s x : Fin (n + 1)} (π' : Perm (Fin n)) :
    insertMax s π' x < insertMax s π' s ↔ x ≠ s :=
  s.succAboveCases (by simp) (fun i ↦ by simp [Fin.succAbove_ne]) x
@[simp, grind =] theorem insertMax_eq_last_iff {n : ℕ} {s x : Fin (n + 1)} (π' : Perm (Fin n)) :
    insertMax s π' x = Fin.last n ↔ x = s := by
  rw [← insertMax_self s π', (insertMax s π').apply_eq_iff_eq]

/-- The 0-indexed position of the maximum value `Fin.last n` in `π : Perm (Fin (n + 1))`. -/
def maxPos {n : ℕ} (π : Perm (Fin (n + 1))) : Fin (n + 1) := π.symm (Fin.last n)

theorem maxPos_def {n : ℕ} (π : Perm (Fin (n + 1))) : maxPos π = π.symm (Fin.last n) := by rfl
@[simp, grind =] theorem apply_maxPos {n : ℕ} (π : Perm (Fin (n + 1))) :
    π (maxPos π) = Fin.last n := π.apply_symm_apply (Fin.last n)
theorem maxPos_eq_iff {n : ℕ} {π : Perm (Fin (n + 1))} {s : Fin (n + 1)} :
    maxPos π = s ↔ π s = Fin.last n := by rw [maxPos_def, Equiv.symm_apply_eq, eq_comm]
theorem apply_ne_last_of_ne_maxPos {n : ℕ} {π : Perm (Fin (n + 1))} {x : Fin (n + 1)}
    (hx : x ≠ maxPos π) : π x ≠ Fin.last n := fun h ↦ hx (maxPos_eq_iff.mpr h).symm
theorem apply_lt_last_of_ne_maxPos {n : ℕ} {π : Perm (Fin (n + 1))} {x : Fin (n + 1)}
    (hx : x ≠ maxPos π) : π x < Fin.last n :=
  lt_of_le_of_ne (Fin.le_last _) (apply_ne_last_of_ne_maxPos hx)
@[simp] theorem apply_succAbove_maxPos_ne_last {n : ℕ} (π : Perm (Fin (n + 1))) (i : Fin n) :
    π ((maxPos π).succAbove i) ≠ Fin.last n :=
  apply_ne_last_of_ne_maxPos (Fin.succAbove_ne (maxPos π) i)

/-- Standardized permutation in `Perm (Fin n)` obtained from `π` by deleting `Fin.last n`. -/
def eraseMax {n : ℕ} (π : Perm (Fin (n + 1))) : Perm (Fin n) where
  toFun i := (π ((maxPos π).succAbove i)).castPred (apply_succAbove_maxPos_ne_last π i)
  invFun y := predAboveNe (maxPos π) (π.symm y.castSucc) fun h ↦
    Fin.castSucc_ne_last y (π.symm.injective (h.trans (maxPos_def π)))
  left_inv i := by simp [Fin.castSucc_castPred, predAboveNe_succAbove]
  right_inv y := by simp [succAbove_predAboveNe]

theorem eraseMax_def {n : ℕ} (π : Perm (Fin (n + 1))) (i : Fin n) :
    eraseMax π i = (π ((maxPos π).succAbove i)).castPred (apply_succAbove_maxPos_ne_last π i) :=
  by rfl
@[simp, grind =] theorem castSucc_eraseMax_apply {n : ℕ} (π : Perm (Fin (n + 1))) (i : Fin n) :
    (eraseMax π i).castSucc = π ((maxPos π).succAbove i) :=
  Fin.castSucc_castPred (π ((maxPos π).succAbove i)) (apply_succAbove_maxPos_ne_last π i)
@[simp, grind =] theorem val_eraseMax_apply {n : ℕ} (π : Perm (Fin (n + 1))) (i : Fin n) :
    (eraseMax π i).val = (π ((maxPos π).succAbove i)).val := by
  rw [← Fin.val_castSucc, castSucc_eraseMax_apply]
theorem eraseMax_lt_eraseMax_iff {n : ℕ} (π : Perm (Fin (n + 1))) (i j : Fin n) :
    eraseMax π i < eraseMax π j ↔ π ((maxPos π).succAbove i) < π ((maxPos π).succAbove j) := by
  rw [← Fin.castSucc_lt_castSucc_iff, castSucc_eraseMax_apply, castSucc_eraseMax_apply]
@[simp, grind =] theorem maxPos_insertMax {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    maxPos (insertMax s π') = s := symm_insertMax_last s π'
@[simp, grind =] theorem eraseMax_insertMax {n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    eraseMax (insertMax s π') = π' := by
  ext i; have h := castSucc_eraseMax_apply (insertMax s π') i
  rw [maxPos_insertMax, insertMax_succAbove] at h
  exact congrArg Fin.val (Fin.castSucc_inj.mp h)
@[simp, grind =] theorem insertMax_maxPos_eraseMax {n : ℕ} (π : Perm (Fin (n + 1))) :
    insertMax (maxPos π) (eraseMax π) = π := by
  ext x; refine (maxPos π).succAboveCases (by rw [insertMax_self, apply_maxPos])
    (fun i ↦ by rw [insertMax_succAbove, castSucc_eraseMax_apply]) x

/-- Canonical slot-insertion equivalence between `Fin (n + 1) × Perm (Fin n)` and
`Perm (Fin (n + 1))`. -/
def insertMaxEquiv (n : ℕ) : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) where
  toFun p := insertMax p.1 p.2
  invFun π := (maxPos π, eraseMax π)
  left_inv p := Prod.ext (maxPos_insertMax p.1 p.2) (eraseMax_insertMax p.1 p.2)
  right_inv := insertMax_maxPos_eraseMax

theorem insertMaxEquiv_def (n : ℕ) :
    ⇑(insertMaxEquiv n) = fun p : Fin (n + 1) × Perm (Fin n) ↦ insertMax p.1 p.2 := by rfl
@[simp, grind =] theorem insertMaxEquiv_apply {n : ℕ} (p : Fin (n + 1) × Perm (Fin n)) :
    insertMaxEquiv n p = insertMax p.1 p.2 := by rfl
@[simp, grind =] theorem insertMaxEquiv_symm_apply {n : ℕ} (π : Perm (Fin (n + 1))) :
    (insertMaxEquiv n).symm π = (maxPos π, eraseMax π) := by rfl

/-- Counting `π` with `maxPos π = s` satisfying `P` reduces to counting `P (insertMax s π')`. -/
theorem card_filter_maxPos_eq {n : ℕ} (s : Fin (n + 1))
    (P : Perm (Fin (n + 1)) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun π : Perm (Fin (n + 1)) ↦ maxPos π = s ∧ P π).card =
      (Finset.univ.filter fun π' : Perm (Fin n) ↦ P (insertMax s π')).card := by
  refine Finset.card_bij (fun π _ ↦ eraseMax π) ?_ ?_ ?_
  · intro π hπ; rcases (Finset.mem_filter.mp hπ).2 with ⟨hs, hP⟩
    have heq : insertMax s (eraseMax π) = π := hs ▸ insertMax_maxPos_eraseMax π
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hP⟩
  · intro π₁ h₁ π₂ h₂ heq
    have hs₁ := (Finset.mem_filter.mp h₁).2.1; have hs₂ := (Finset.mem_filter.mp h₂).2.1
    calc π₁ = insertMax (maxPos π₁) (eraseMax π₁) := (insertMax_maxPos_eraseMax π₁).symm
      _ = insertMax (maxPos π₂) (eraseMax π₂) := by rw [hs₁, hs₂, heq]
      _ = π₂ := insertMax_maxPos_eraseMax π₂
  · intro π' hπ'
    exact ⟨insertMax s π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, maxPos_insertMax s π',
      (Finset.mem_filter.mp hπ').2⟩, eraseMax_insertMax s π'⟩

/-- Partitioning `Perm (Fin (n + 1))` by `maxPos π` expresses any filtered cardinality as a sum
over slots `s : Fin (n + 1)`. -/
theorem card_filter_univ_perm_succ {n : ℕ} (P : Perm (Fin (n + 1)) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ s : Fin (n + 1),
        (Finset.univ.filter fun π' : Perm (Fin n) ↦ P (insertMax s π')).card := by
  simp_rw [← card_filter_maxPos_eq]; rw [← Finset.card_biUnion]
  · congr 1; ext π; simp
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)

/-! ### 2. Order-embedding lifting and restriction across `s.succAboveOrderEmb` -/

/-- Lift an order-embedding `e' : Fin k ↪o Fin n` into `Fin (n + 1)` avoiding slot `s`. -/
def liftOrderEmb {k n : ℕ} (s : Fin (n + 1)) (e' : Fin k ↪o Fin n) :
    Fin k ↪o Fin (n + 1) := e'.trans s.succAboveOrderEmb

theorem liftOrderEmb_def {k n : ℕ} (s : Fin (n + 1)) (e' : Fin k ↪o Fin n) :
    liftOrderEmb s e' = e'.trans s.succAboveOrderEmb := by rfl
@[simp, grind =] theorem liftOrderEmb_apply {k n : ℕ} (s : Fin (n + 1)) (e' : Fin k ↪o Fin n)
    (t : Fin k) : liftOrderEmb s e' t = s.succAbove (e' t) := by rfl

/-- Lifting order-embeddings across `s.succAboveOrderEmb` is injective. -/
theorem liftOrderEmb_injective {k n : ℕ} (s : Fin (n + 1)) :
    Function.Injective (liftOrderEmb (k := k) s) := by
  intro e₁ e₂ h; ext t
  have ht : s.succAbove (e₁ t) = s.succAbove (e₂ t) := by
    simpa only [liftOrderEmb_apply] using congrArg (fun e : Fin k ↪o Fin (n + 1) ↦ e t) h
  exact congrArg Fin.val (Fin.succAbove_right_injective ht)

theorem notMem_range_liftOrderEmb {k n : ℕ} (s : Fin (n + 1)) (e' : Fin k ↪o Fin n) :
    s ∉ Set.range (liftOrderEmb s e') := by
  rintro ⟨t, ht⟩; rw [liftOrderEmb_apply] at ht; exact Fin.succAbove_ne s (e' t) ht
theorem notMem_map_univ_liftOrderEmb {k n : ℕ} (s : Fin (n + 1)) (e' : Fin k ↪o Fin n) :
    s ∉ Finset.univ.map (liftOrderEmb s e').toEmbedding := by
  rw [Finset.mem_map]; rintro ⟨t, _, ht⟩; change liftOrderEmb s e' t = s at ht
  rw [liftOrderEmb_apply] at ht; exact Fin.succAbove_ne s (e' t) ht
theorem succAbove_mem_map_univ_liftOrderEmb_iff {k n : ℕ} (s : Fin (n + 1))
    (e' : Fin k ↪o Fin n) (q' : Fin n) :
    s.succAbove q' ∈ Finset.univ.map (liftOrderEmb s e').toEmbedding ↔
      q' ∈ Finset.univ.map e'.toEmbedding := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ t, liftOrderEmb s e' t = s.succAbove q') ↔ ∃ t, e' t = q'
  simp only [liftOrderEmb_apply, Fin.succAbove_right_inj]
theorem isOrderIsomorphic_insertMax_liftOrderEmb_iff {k n : ℕ} (s : Fin (n + 1))
    (π' : Perm (Fin n)) (e' : Fin k ↪o Fin n) {β : Type*} [LT β] (b : Fin k → β) :
    IsOrderIsomorphic (fun i ↦ insertMax s π' (liftOrderEmb s e' i)) b ↔
      IsOrderIsomorphic (fun i ↦ π' (e' i)) b := by
  simp only [isOrderIsomorphic_def, liftOrderEmb_apply, insertMax_succAbove_lt_succAbove_iff]

/-- Restrict an order-embedding `e : Fin k ↪o Fin (n + 1)` avoiding `s` to `Fin k ↪o Fin n`. -/
def unliftOrderEmb {k n : ℕ} {s : Fin (n + 1)} (e : Fin k ↪o Fin (n + 1))
    (hs : s ∉ Set.range e) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun t ↦ predAboveNe s (e t) fun h ↦ hs ⟨t, h⟩) fun t₁ t₂ ht ↦ by
    rw [← s.succAbove_lt_succAbove_iff, succAbove_predAboveNe, succAbove_predAboveNe]
    exact e.strictMono ht

@[simp, grind =] theorem succAbove_unliftOrderEmb_apply {k n : ℕ} {s : Fin (n + 1)}
    (e : Fin k ↪o Fin (n + 1)) (hs : s ∉ Set.range e) (t : Fin k) :
    s.succAbove (unliftOrderEmb e hs t) = e t :=
  succAbove_predAboveNe s (e t) fun h ↦ hs ⟨t, h⟩
@[simp, grind =] theorem liftOrderEmb_unliftOrderEmb {k n : ℕ} {s : Fin (n + 1)}
    (e : Fin k ↪o Fin (n + 1)) (hs : s ∉ Set.range e) :
    liftOrderEmb s (unliftOrderEmb e hs) = e := by
  ext t; rw [liftOrderEmb_apply, succAbove_unliftOrderEmb_apply]
@[simp, grind =] theorem unliftOrderEmb_liftOrderEmb {k n : ℕ} (s : Fin (n + 1))
    (e' : Fin k ↪o Fin n) :
    unliftOrderEmb (liftOrderEmb s e') (notMem_range_liftOrderEmb s e') = e' :=
  liftOrderEmb_injective s
    (liftOrderEmb_unliftOrderEmb (liftOrderEmb s e') (notMem_range_liftOrderEmb s e'))

/-- Every order-embedding `e : Fin k ↪o Fin (n + 1)` whose range avoids `s` lifts a unique
`e' : Fin k ↪o Fin n` along `liftOrderEmb s`. -/
theorem exists_liftOrderEmb_of_notMem_range {k n : ℕ} {s : Fin (n + 1)}
    {e : Fin k ↪o Fin (n + 1)} (hs : s ∉ Set.range e) :
    ∃! e' : Fin k ↪o Fin n, liftOrderEmb s e' = e :=
  ⟨unliftOrderEmb e hs, liftOrderEmb_unliftOrderEmb e hs,
    fun _ he' ↦ liftOrderEmb_injective s (he'.trans (liftOrderEmb_unliftOrderEmb e hs).symm)⟩

/-- Dichotomy for `e : Fin k ↪o Fin (n + 1)`: either `e` lifts a unique `e' : Fin k ↪o Fin n`
along `liftOrderEmb s`, or `s` lies in the range of `e`. -/
theorem existsUnique_liftOrderEmb_or_exists_apply_eq {k n : ℕ} (s : Fin (n + 1))
    (e : Fin k ↪o Fin (n + 1)) :
    (∃! e' : Fin k ↪o Fin n, liftOrderEmb s e' = e) ∨ ∃ t : Fin k, e t = s :=
  if hs : s ∈ Set.range e then Or.inr hs else Or.inl (exists_liftOrderEmb_of_notMem_range hs)

/-- If `(insertMax s π') ∘ e` is order-isomorphic to a pattern `τ` and `e t = s`, then `τ.perm t`
must be the largest pattern value `τ.size - 1`. -/
theorem perm_eq_last_of_apply_eq_s {n : ℕ} {τ : PatternPerm} {s : Fin (n + 1)}
    {π' : Perm (Fin n)} {e : Fin τ.size ↪o Fin (n + 1)}
    (hiso : IsOrderIsomorphic (fun i ↦ insertMax s π' (e i)) τ.perm)
    {t : Fin τ.size} (ht : e t = s) :
    τ.perm t = ⟨τ.size - 1, Nat.sub_lt τ.size_pos Nat.one_pos⟩ := by
  let top : Fin τ.size := ⟨τ.size - 1, Nat.sub_lt τ.size_pos Nat.one_pos⟩
  let r : Fin τ.size := τ.perm.symm top
  suffices hr : r = t by rw [← hr]; exact τ.perm.apply_symm_apply top
  by_contra hne
  have her : e r ≠ s := fun heq ↦ hne (e.injective (heq.trans ht.symm))
  have hlt : insertMax s π' (e r) < insertMax s π' (e t) := by
    rw [ht]; exact (insertMax_lt_self_iff π').mpr her
  have hperm : (τ.perm r).val < (τ.perm t).val := (hiso r t).mp hlt
  have htop_val : (τ.perm r).val = τ.size - 1 := congrArg Fin.val (τ.perm.apply_symm_apply top)
  have hisLt := (τ.perm t).isLt; omega

/-- Under `perm123` order-isomorphism in `insertMax s π'`, `e t = s` forces `t = 2`. -/
theorem eq_two_of_perm123_apply_eq_s {n : ℕ} {s : Fin (n + 1)} {π' : Perm (Fin n)}
    {e : Fin PatternPerm.perm123.size ↪o Fin (n + 1)}
    (hiso : IsOrderIsomorphic (fun i ↦ insertMax s π' (e i)) PatternPerm.perm123.perm)
    {t : Fin PatternPerm.perm123.size} (ht : e t = s) : t = ⟨2, by simp⟩ :=
  Fin.ext (congrArg Fin.val (perm_eq_last_of_apply_eq_s hiso ht))
/-- Under `perm321` order-isomorphism in `insertMax s π'`, `e t = s` forces `t = 0`. -/
theorem eq_zero_of_perm321_apply_eq_s {n : ℕ} {s : Fin (n + 1)} {π' : Perm (Fin n)}
    {e : Fin PatternPerm.perm321.size ↪o Fin (n + 1)}
    (hiso : IsOrderIsomorphic (fun i ↦ insertMax s π' (e i)) PatternPerm.perm321.perm)
    {t : Fin PatternPerm.perm321.size} (ht : e t = s) : t = ⟨0, by simp⟩ := by
  have h := congrArg Fin.val (perm_eq_last_of_apply_eq_s hiso ht)
  change (Fin.revPerm t).val = 2 at h; rw [Fin.revPerm_apply, Fin.val_rev] at h
  have ht3 : t.val < 3 := t.isLt; have hsz : PatternPerm.perm321.size = 3 := rfl
  apply Fin.ext; dsimp only; omega
/-- Under `perm12` order-isomorphism in `insertMax s π'`, `e t = s` forces `t = 1`. -/
theorem eq_one_of_perm12_apply_eq_s {n : ℕ} {s : Fin (n + 1)} {π' : Perm (Fin n)}
    {e : Fin PatternPerm.perm12.size ↪o Fin (n + 1)}
    (hiso : IsOrderIsomorphic (fun i ↦ insertMax s π' (e i)) PatternPerm.perm12.perm)
    {t : Fin PatternPerm.perm12.size} (ht : e t = s) : t = ⟨1, by simp⟩ :=
  Fin.ext (congrArg Fin.val (perm_eq_last_of_apply_eq_s hiso ht))
/-- Under `perm21` order-isomorphism in `insertMax s π'`, `e t = s` forces `t = 0`. -/
theorem eq_zero_of_perm21_apply_eq_s {n : ℕ} {s : Fin (n + 1)} {π' : Perm (Fin n)}
    {e : Fin PatternPerm.perm21.size ↪o Fin (n + 1)}
    (hiso : IsOrderIsomorphic (fun i ↦ insertMax s π' (e i)) PatternPerm.perm21.perm)
    {t : Fin PatternPerm.perm21.size} (ht : e t = s) : t = ⟨0, by simp⟩ := by
  have h := congrArg Fin.val (perm_eq_last_of_apply_eq_s hiso ht)
  change (Fin.revPerm t).val = 1 at h; rw [Fin.revPerm_apply, Fin.val_rev] at h
  have ht2 : t.val < 2 := t.isLt; have hsz : PatternPerm.perm21.size = 2 := rfl
  apply Fin.ext; dsimp only; omega

/-- Any mesh embedding of a `123` pattern into `insertMax s π'` containing `s` maps `2 ↦ s`. -/
theorem meshEmbedding_apply_two_of_mem_img_perm123 {n : ℕ} {p : MeshPattern}
    (hp : p.pattern = PatternPerm.perm123) {s : Fin (n + 1)} {π' : Perm (Fin n)}
    (m : Perm.MeshEmbedding p (insertMax s π')) (hm : s ∈ m.img) :
    m ⟨2, by rw [hp]; decide⟩ = s := by
  rcases p with ⟨_, _⟩; dsimp only at hp; subst hp
  rcases Perm.MeshEmbedding.mem_img.mp hm with ⟨t, ht⟩
  rwa [← eq_two_of_perm123_apply_eq_s m.orderIso_values ht]
/-- Any mesh embedding of a `321` pattern into `insertMax s π'` containing `s` maps `0 ↦ s`. -/
theorem meshEmbedding_apply_zero_of_mem_img_perm321 {n : ℕ} {p : MeshPattern}
    (hp : p.pattern = PatternPerm.perm321) {s : Fin (n + 1)} {π' : Perm (Fin n)}
    (m : Perm.MeshEmbedding p (insertMax s π')) (hm : s ∈ m.img) :
    m ⟨0, p.pattern.size_pos⟩ = s := by
  rcases p with ⟨_, _⟩; dsimp only at hp; subst hp
  rcases Perm.MeshEmbedding.mem_img.mp hm with ⟨t, ht⟩
  rwa [← eq_zero_of_perm321_apply_eq_s m.orderIso_values ht]
/-- Any mesh embedding of a `12` pattern into `insertMax s π'` containing `s` maps `1 ↦ s`. -/
theorem meshEmbedding_apply_one_of_mem_img_perm12 {n : ℕ} {p : MeshPattern}
    (hp : p.pattern = PatternPerm.perm12) {s : Fin (n + 1)} {π' : Perm (Fin n)}
    (m : Perm.MeshEmbedding p (insertMax s π')) (hm : s ∈ m.img) :
    m ⟨1, by rw [hp]; decide⟩ = s := by
  rcases p with ⟨_, _⟩; dsimp only at hp; subst hp
  rcases Perm.MeshEmbedding.mem_img.mp hm with ⟨t, ht⟩
  rwa [← eq_one_of_perm12_apply_eq_s m.orderIso_values ht]
/-- Any mesh embedding of a `21` pattern into `insertMax s π'` containing `s` maps `0 ↦ s`. -/
theorem meshEmbedding_apply_zero_of_mem_img_perm21 {n : ℕ} {p : MeshPattern}
    (hp : p.pattern = PatternPerm.perm21) {s : Fin (n + 1)} {π' : Perm (Fin n)}
    (m : Perm.MeshEmbedding p (insertMax s π')) (hm : s ∈ m.img) :
    m ⟨0, p.pattern.size_pos⟩ = s := by
  rcases p with ⟨_, _⟩; dsimp only at hp; subst hp
  rcases Perm.MeshEmbedding.mem_img.mp hm with ⟨t, ht⟩
  rwa [← eq_zero_of_perm21_apply_eq_s m.orderIso_values ht]

/-! ### 3. Universal `meshBox` and `MeshEmbedding` formulas under `insertMax` -/

@[simp, grind =] theorem meshBoxX_liftOrderEmb_succAbove {k n : ℕ} (s : Fin (n + 1))
    (e' : Fin k ↪o Fin n) (q' : Fin n) :
    Perm.meshBoxX (liftOrderEmb s e') (s.succAbove q') = Perm.meshBoxX e' q' := by
  apply Fin.ext; simp [Perm.val_meshBoxX]
@[simp, grind =] theorem meshBoxY_liftOrderEmb_succAbove {k n : ℕ} (s : Fin (n + 1))
    (π' : Perm (Fin n)) (e' : Fin k ↪o Fin n) (q' : Fin n) :
    Perm.meshBoxY (liftOrderEmb s e') (insertMax s π') (s.succAbove q') =
      Perm.meshBoxY e' π' q' := by
  apply Fin.ext; simp [Perm.val_meshBoxY]

/-- Planar mesh box coordinates at `s.succAbove q'` are invariant under `insertMax`. -/
@[simp, grind =] theorem meshBox_liftOrderEmb_succAbove {k n : ℕ} (s : Fin (n + 1))
    (π' : Perm (Fin n)) (e' : Fin k ↪o Fin n) (q' : Fin n) :
    Perm.meshBox (liftOrderEmb s e') (insertMax s π') (s.succAbove q') = Perm.meshBox e' π' q' :=
  Prod.ext (meshBoxX_liftOrderEmb_succAbove s e' q') (meshBoxY_liftOrderEmb_succAbove s π' e' q')

/-- The newly inserted maximum at `s` always lies in the top row `Fin.last k`. -/
@[simp, grind =] theorem meshBoxY_liftOrderEmb_self {k n : ℕ} (s : Fin (n + 1))
    (π' : Perm (Fin n)) (e' : Fin k ↪o Fin n) :
    Perm.meshBoxY (liftOrderEmb s e') (insertMax s π') s = Fin.last k := by
  apply Fin.ext; rw [Perm.val_meshBoxY, Fin.val_last]
  have hfilter : (Finset.univ.filter fun t : Fin k ↦
      insertMax s π' (liftOrderEmb s e' t) < insertMax s π' s) = Finset.univ :=
    Finset.filter_eq_self.mpr fun t _ ↦ by
      rw [liftOrderEmb_apply]; exact insertMax_succAbove_lt_self s π' (e' t)
  rw [hfilter, Finset.card_fin]

/-- Horizontal mesh box coordinate of the inserted maximum `s` relative to `liftOrderEmb s e'`. -/
theorem val_meshBoxX_liftOrderEmb_self {k n : ℕ} (s : Fin (n + 1)) (e' : Fin k ↪o Fin n) :
    (Perm.meshBoxX (liftOrderEmb s e') s).val =
      (Finset.univ.filter fun t : Fin k ↦ (e' t).castSucc < s).card := by
  simp only [Perm.val_meshBoxX, liftOrderEmb_apply, succAbove_lt_self_iff]
theorem lt_val_meshBoxX_liftOrderEmb_self_iff {k n : ℕ} (s : Fin (n + 1))
    (e' : Fin k ↪o Fin n) (t : Fin k) :
    t.val < (Perm.meshBoxX (liftOrderEmb s e') s).val ↔ (e' t).castSucc < s := by
  rw [← Perm.lt_iff_val_lt_meshBoxX, liftOrderEmb_apply, succAbove_lt_self_iff]
theorem meshBoxX_liftOrderEmb_self_eq_last_iff {k n : ℕ} (s : Fin (n + 1)) (e' : Fin k ↪o Fin n) :
    Perm.meshBoxX (liftOrderEmb s e') s = Fin.last k ↔ ∀ t : Fin k, (e' t).castSucc < s := by
  rw [Perm.meshBoxX_eq_iff]; simp only [Fin.val_last, liftOrderEmb_apply, succAbove_lt_self_iff]
  exact ⟨fun ⟨hlt, _⟩ t ↦ hlt t t.isLt, fun h ↦
    ⟨fun t _ ↦ h t, fun t ht ↦ absurd (lt_of_le_of_lt ht t.isLt) (lt_irrefl _)⟩⟩
theorem meshBox_liftOrderEmb_self {k n : ℕ} (s : Fin (n + 1)) (π' : Perm (Fin n))
    (e' : Fin k ↪o Fin n) :
    Perm.meshBox (liftOrderEmb s e') (insertMax s π') s =
      (Perm.meshBoxX (liftOrderEmb s e') s, Fin.last k) :=
  Prod.ext rfl (meshBoxY_liftOrderEmb_self s π' e')
@[simp, grind =] theorem meshBoxX_liftOrderEmb_zero {k n : ℕ} (e' : Fin k ↪o Fin n) :
    Perm.meshBoxX (liftOrderEmb 0 e') 0 = 0 := by
  apply Fin.ext; rw [val_meshBoxX_liftOrderEmb_self]; simp
@[simp, grind =] theorem meshBox_liftOrderEmb_zero {k n : ℕ} (π' : Perm (Fin n))
    (e' : Fin k ↪o Fin n) :
    Perm.meshBox (liftOrderEmb 0 e') (insertMax 0 π') 0 = (0, Fin.last k) := by
  rw [meshBox_liftOrderEmb_self, meshBoxX_liftOrderEmb_zero]
@[simp, grind =] theorem meshBoxX_liftOrderEmb_last {k n : ℕ} (e' : Fin k ↪o Fin n) :
    Perm.meshBoxX (liftOrderEmb (Fin.last n) e') (Fin.last n) = Fin.last k :=
  (meshBoxX_liftOrderEmb_self_eq_last_iff (Fin.last n) e').mpr fun t ↦ Fin.castSucc_lt_last (e' t)
@[simp, grind =] theorem meshBox_liftOrderEmb_last {k n : ℕ} (π' : Perm (Fin n))
    (e' : Fin k ↪o Fin n) :
    Perm.meshBox (liftOrderEmb (Fin.last n) e') (insertMax (Fin.last n) π') (Fin.last n) =
      (Fin.last k, Fin.last k) := by
  rw [meshBox_liftOrderEmb_self, meshBoxX_liftOrderEmb_last]

/-- Relative to any embedding `e` whose range contains `s`, every position `q` has vertical box
coordinate strictly below `Fin.last k`. -/
theorem meshBoxY_lt_last_of_mem_range {k n : ℕ} {s : Fin (n + 1)} (π' : Perm (Fin n))
    {e : Fin k ↪o Fin (n + 1)} (hs : s ∈ Set.range e) (q : Fin (n + 1)) :
    Perm.meshBoxY e (insertMax s π') q < Fin.last k := by
  rcases hs with ⟨t₀, ht₀⟩; rw [Fin.lt_def, Perm.val_meshBoxY, Fin.val_last]
  have hnot : t₀ ∉ Finset.univ.filter (fun u : Fin k ↦ insertMax s π' (e u) < insertMax s π' q) :=
    fun h ↦ not_insertMax_self_lt s π' q (ht₀ ▸ (Finset.mem_filter.mp h).2)
  simpa using Finset.card_lt_card
    ⟨Finset.filter_subset _ _, fun hsub ↦ hnot (hsub (Finset.mem_univ t₀))⟩

/-- Lift `m'` across `insertMax s π'` when the top-row box of `s` is unshaded in `p`. -/
def liftMeshEmbedding {n : ℕ} {p : MeshPattern} (s : Fin (n + 1)) {π' : Perm (Fin n)}
    (m' : Perm.MeshEmbedding p π')
    (hs : (Perm.meshBoxX (liftOrderEmb s m'.toOrderEmbedding) s,
      Fin.last p.pattern.size) ∉ p.shaded) : Perm.MeshEmbedding p (insertMax s π') where
  toOrderEmbedding := liftOrderEmb s m'.toOrderEmbedding
  orderIso_values :=
    (isOrderIsomorphic_insertMax_liftOrderEmb_iff s π' m'.toOrderEmbedding p.pattern.perm).mpr
      m'.orderIso_values
  avoids_shaded := s.succAboveCases (fun _ ↦ by rw [meshBox_liftOrderEmb_self]; exact hs)
    fun q' hq' ↦ by
      rw [meshBox_liftOrderEmb_succAbove]
      exact m'.avoids_shaded q' fun hmem ↦
        hq' ((succAbove_mem_map_univ_liftOrderEmb_iff s m'.toOrderEmbedding q').mpr hmem)

@[simp, grind =] theorem toOrderEmbedding_liftMeshEmbedding {n : ℕ} {p : MeshPattern}
    (s : Fin (n + 1)) {π' : Perm (Fin n)} (m' : Perm.MeshEmbedding p π')
    (hs : (Perm.meshBoxX (liftOrderEmb s m'.toOrderEmbedding) s,
      Fin.last p.pattern.size) ∉ p.shaded) :
    (liftMeshEmbedding s m' hs).toOrderEmbedding = liftOrderEmb s m'.toOrderEmbedding := by rfl
@[simp, grind =] theorem liftMeshEmbedding_apply {n : ℕ} {p : MeshPattern} (s : Fin (n + 1))
    {π' : Perm (Fin n)} (m' : Perm.MeshEmbedding p π')
    (hs : (Perm.meshBoxX (liftOrderEmb s m'.toOrderEmbedding) s,
      Fin.last p.pattern.size) ∉ p.shaded) (i : Fin p.pattern.size) :
    liftMeshEmbedding s m' hs i = s.succAbove (m' i) := by rfl
theorem notMem_img_liftMeshEmbedding {n : ℕ} {p : MeshPattern} (s : Fin (n + 1))
    {π' : Perm (Fin n)} (m' : Perm.MeshEmbedding p π')
    (hs : (Perm.meshBoxX (liftOrderEmb s m'.toOrderEmbedding) s,
      Fin.last p.pattern.size) ∉ p.shaded) : s ∉ (liftMeshEmbedding s m' hs).img := by
  rw [Perm.MeshEmbedding.mem_img]
  rintro ⟨i, hi⟩; rw [liftMeshEmbedding_apply] at hi; exact Fin.succAbove_ne s (m' i) hi

/-- Restrict a mesh embedding `m` into `insertMax s π'` whose range avoids `s` to `π'`. -/
def eraseMaxMeshEmbedding {n : ℕ} {p : MeshPattern} {s : Fin (n + 1)} {π' : Perm (Fin n)}
    (m : Perm.MeshEmbedding p (insertMax s π')) (hs : s ∉ Set.range m.toOrderEmbedding) :
    Perm.MeshEmbedding p π' where
  toOrderEmbedding := unliftOrderEmb m.toOrderEmbedding hs
  orderIso_values := by
    have heq := liftOrderEmb_unliftOrderEmb m.toOrderEmbedding hs
    have hiso := m.orderIso_values; rw [← heq] at hiso
    exact (isOrderIsomorphic_insertMax_liftOrderEmb_iff s π' _ p.pattern.perm).mp hiso
  avoids_shaded q' hq' := by
    have heq := liftOrderEmb_unliftOrderEmb m.toOrderEmbedding hs
    have hnot : s.succAbove q' ∉ Finset.univ.map m.toOrderEmbedding.toEmbedding := by
      rw [← heq, succAbove_mem_map_univ_liftOrderEmb_iff]; exact hq'
    have hav := m.avoids_shaded (s.succAbove q') hnot
    rwa [← heq, meshBox_liftOrderEmb_succAbove] at hav

@[simp, grind =] theorem toOrderEmbedding_eraseMaxMeshEmbedding {n : ℕ} {p : MeshPattern}
    {s : Fin (n + 1)} {π' : Perm (Fin n)} (m : Perm.MeshEmbedding p (insertMax s π'))
    (hs : s ∉ Set.range m.toOrderEmbedding) :
    (eraseMaxMeshEmbedding m hs).toOrderEmbedding = unliftOrderEmb m.toOrderEmbedding hs := by rfl
theorem liftOrderEmb_toOrderEmbedding_eraseMaxMeshEmbedding {n : ℕ}
    {p : MeshPattern} {s : Fin (n + 1)} {π' : Perm (Fin n)}
    (m : Perm.MeshEmbedding p (insertMax s π')) (hs : s ∉ Set.range m.toOrderEmbedding) :
    liftOrderEmb s (eraseMaxMeshEmbedding m hs).toOrderEmbedding = m.toOrderEmbedding := by
  rw [toOrderEmbedding_eraseMaxMeshEmbedding, liftOrderEmb_unliftOrderEmb]
theorem meshBox_self_notMem_shaded_of_notMem_range {n : ℕ} {p : MeshPattern} {s : Fin (n + 1)}
    {π' : Perm (Fin n)} (m : Perm.MeshEmbedding p (insertMax s π'))
    (hs : s ∉ Set.range m.toOrderEmbedding) :
    (Perm.meshBoxX (liftOrderEmb s (eraseMaxMeshEmbedding m hs).toOrderEmbedding) s,
      Fin.last p.pattern.size) ∉ p.shaded := by
  have heq := liftOrderEmb_toOrderEmbedding_eraseMaxMeshEmbedding m hs
  have hnot : s ∉ Finset.univ.map m.toOrderEmbedding.toEmbedding := by
    rw [Finset.mem_map]; rintro ⟨t, _, ht⟩; exact hs ⟨t, ht⟩
  have hav := m.avoids_shaded s hnot; rwa [← heq, meshBox_liftOrderEmb_self] at hav

/-- Survival criterion: `liftOrderEmb s e'` defines a mesh embedding of `p` into `insertMax s π'`
iff `e'` defines one into `π'` and `(meshBoxX (liftOrderEmb s e') s, last)` is unshaded in `p`. -/
theorem liftOrderEmb_isMeshEmbedding_iff {n : ℕ} (p : MeshPattern) (s : Fin (n + 1))
    (π' : Perm (Fin n)) (e' : Fin p.pattern.size ↪o Fin n) :
    (∃ m : Perm.MeshEmbedding p (insertMax s π'), m.toOrderEmbedding = liftOrderEmb s e') ↔
      (∃ m' : Perm.MeshEmbedding p π', m'.toOrderEmbedding = e') ∧
        (Perm.meshBoxX (liftOrderEmb s e') s, Fin.last p.pattern.size) ∉ p.shaded := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨⟨m', hm'⟩, hsh⟩ ↦ ?_⟩
  · have hs : s ∉ Set.range m.toOrderEmbedding := hm ▸ notMem_range_liftOrderEmb s e'
    have he' : (eraseMaxMeshEmbedding m hs).toOrderEmbedding = e' :=
      liftOrderEmb_injective s
        ((liftOrderEmb_toOrderEmbedding_eraseMaxMeshEmbedding m hs).trans hm)
    have hsh := meshBox_self_notMem_shaded_of_notMem_range m hs; rw [he'] at hsh
    exact ⟨⟨eraseMaxMeshEmbedding m hs, he'⟩, hsh⟩
  · subst hm'; exact ⟨liftMeshEmbedding s m' hsh, toOrderEmbedding_liftMeshEmbedding s m' hsh⟩

/-- Equivalence between surviving mesh embeddings in `π'` and old mesh embeddings in
`insertMax s π'` avoiding `s`. -/
def oldMeshEmbeddingEquiv {n : ℕ} (p : MeshPattern) (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    {m' : Perm.MeshEmbedding p π' //
      (Perm.meshBoxX (liftOrderEmb s m'.toOrderEmbedding) s,
        Fin.last p.pattern.size) ∉ p.shaded} ≃
      {m : Perm.MeshEmbedding p (insertMax s π') // s ∉ Set.range m.toOrderEmbedding} where
  toFun m' := ⟨liftMeshEmbedding s m'.1 m'.2, by
    rw [toOrderEmbedding_liftMeshEmbedding]; exact notMem_range_liftOrderEmb s _⟩
  invFun m := ⟨eraseMaxMeshEmbedding m.1 m.2, meshBox_self_notMem_shaded_of_notMem_range m.1 m.2⟩
  left_inv m' := Subtype.ext <| Perm.MeshEmbedding.ext fun i ↦
    congrArg (fun e : Fin p.pattern.size ↪o Fin n ↦ e i) (liftOrderEmb_injective s (by simp))
  right_inv m := Subtype.ext <| Perm.MeshEmbedding.ext fun i ↦
    congrArg (fun e : Fin p.pattern.size ↪o Fin (n + 1) ↦ e i)
      (liftOrderEmb_toOrderEmbedding_eraseMaxMeshEmbedding m.1 m.2)

/-- When the top row `y = Fin.last p.pattern.size` of `p` is unshaded, the old mesh embeddings of
`p` in `insertMax s π'` have cardinality `π'.meshCount p`. -/
theorem card_old_meshEmbeddings_eq_meshCount_of_top_row_unshaded {n : ℕ} {p : MeshPattern}
    (htop : ∀ x : Fin (p.pattern.size + 1), (x, Fin.last p.pattern.size) ∉ p.shaded)
    (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    (((insertMax s π').meshEmbeddings p).filter (fun m ↦ s ∉ m.img)).card = π'.meshCount p := by
  have h1 : (((insertMax s π').meshEmbeddings p).filter (fun m ↦ s ∉ m.img)).card =
      Fintype.card {m : Perm.MeshEmbedding p (insertMax s π') //
        s ∉ Set.range m.toOrderEmbedding} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun m ↦ ⟨m.1, fun ⟨i, hi⟩ ↦ (Finset.mem_filter.mp m.2).2
      (Perm.MeshEmbedding.mem_img.mpr ⟨i, hi⟩)⟩, fun m ↦ ⟨m.1, Finset.mem_filter.mpr
        ⟨Perm.mem_meshEmbeddings _, fun h ↦ m.2 (Perm.MeshEmbedding.mem_img.mp h)⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, ← Fintype.card_congr (oldMeshEmbeddingEquiv p s π'), Perm.meshCount_eq_card]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ htop _)

/-- When the top row of `p` is unshaded, `(insertMax s π').meshCount p` equals `π'.meshCount p`
plus the number of new occurrences containing `s`. -/
theorem meshCount_insertMax_of_top_row_unshaded {n : ℕ} {p : MeshPattern}
    (htop : ∀ x : Fin (p.pattern.size + 1), (x, Fin.last p.pattern.size) ∉ p.shaded)
    (s : Fin (n + 1)) (π' : Perm (Fin n)) :
    (insertMax s π').meshCount p =
      π'.meshCount p + (((insertMax s π').meshEmbeddings p).filter (fun m ↦ s ∈ m.img)).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (insertMax s π').meshEmbeddings p) (fun m ↦ s ∈ m.img)
  have hold := card_old_meshEmbeddings_eq_meshCount_of_top_row_unshaded htop s π'
  rw [Perm.meshCount_def]; omega

/-- When the top row of `p` is unshaded and no occurrence in `insertMax s π'` contains `s`,
inserting the maximum at `s` preserves `meshCount p`. -/
theorem meshCount_insertMax_eq_of_top_row_unshaded_of_forall_notMem {n : ℕ} {p : MeshPattern}
    (htop : ∀ x : Fin (p.pattern.size + 1), (x, Fin.last p.pattern.size) ∉ p.shaded)
    (s : Fin (n + 1)) (π' : Perm (Fin n))
    (hnone : ∀ m : Perm.MeshEmbedding p (insertMax s π'), s ∉ m.img) :
    (insertMax s π').meshCount p = π'.meshCount p := by
  rw [meshCount_insertMax_of_top_row_unshaded htop s π',
    Finset.filter_eq_empty_iff.mpr fun m _ ↦ hnone m, Finset.card_empty, add_zero]

/-- When the top row of `p` is unshaded and a unique occurrence in `insertMax s π'` contains `s`,
inserting the maximum at `s` increments `meshCount p` by `1`. -/
theorem meshCount_insertMax_eq_succ_of_top_row_unshaded_of_existsUnique {n : ℕ} {p : MeshPattern}
    (htop : ∀ x : Fin (p.pattern.size + 1), (x, Fin.last p.pattern.size) ∉ p.shaded)
    (s : Fin (n + 1)) (π' : Perm (Fin n))
    (huniq : ∃! m : Perm.MeshEmbedding p (insertMax s π'), s ∈ m.img) :
    (insertMax s π').meshCount p = π'.meshCount p + 1 := by
  rw [meshCount_insertMax_of_top_row_unshaded htop s π']; rcases huniq with ⟨m₀, hm₀, hsub⟩
  have hsingleton : ((insertMax s π').meshEmbeddings p).filter (fun m ↦ s ∈ m.img) = {m₀} := by
    ext m; simp only [Finset.mem_filter, Perm.mem_meshEmbeddings, true_and, Finset.mem_singleton]
    exact ⟨hsub m, fun h ↦ h ▸ hm₀⟩
  rw [hsingleton, Finset.card_singleton]

end Papers.arxiv_2501_00357
