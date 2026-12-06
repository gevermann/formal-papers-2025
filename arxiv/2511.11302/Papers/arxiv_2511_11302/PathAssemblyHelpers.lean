module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating-Path Operations and Common-Neighbor Helpers for Path Assembly

Provides reusable alternating-path predicates, endpoint extension/concatenation combinators,
inductive alternating-chain builders, and common-neighbor cardinality bounds (`(XY)`, `(CD)`,
`(DD)`, `(AD)`) for Lemma 4.6 and Theorem 4.1 of *Ore-type condition for antidirected Hamilton
cycles in
oriented graphs* (`arXiv:2511.11302`).

## Main declarations

- `Papers.arxiv_2511_11302.IsAltPath`
- `Papers.arxiv_2511_11302.prependVertex`, `Papers.arxiv_2511_11302.appendVertex`,
  `Papers.arxiv_2511_11302.joinAltPaths`, `Papers.arxiv_2511_11302.joinViaOutNeighbor`
- `Papers.arxiv_2511_11302.card_inter_ge_of_subset`
- `Papers.arxiv_2511_11302.exists_bipartite_altPath`,
  `Papers.arxiv_2511_11302.exists_sinkCover_altChain`,
  `Papers.arxiv_2511_11302.exists_partCover_altChain`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4 (Lemma 4.6, properties `(XY)`, `(CD)`, `(DD)`, `(AD)`): path
    gluing, inductive chain builders, and common-neighbor estimates.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section AltPathCore

variable {V : Type*}

/-- An alternating (antidirected) path of length `k ≥ 1` starting with a forward arc
`P 0 → P 1` and alternating `→, ←, →, ←, ...`. -/
structure IsAltPath (D : Digraph V) (k : ℕ) (P : Fin (k + 1) → V) : Prop where
  /-- The path vertices are pairwise distinct. -/
  injective : Function.Injective P
  /-- The path has at least one edge. -/
  one_le_k : 1 ≤ k
  /-- Even steps point forward and odd steps point backward. -/
  step_adj : ∀ i : Fin k,
    if Even i.val then D.Adj (P i.castSucc) (P i.succ) else D.Adj (P i.succ) (P i.castSucc)

/-- Every `D`-proper path in an oriented graph is an `IsAltPath` of odd length. -/
theorem IsAltPath.of_isDProperPath [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {δ : ℝ} {A B C D_part : Finset V} {k : ℕ} {P : Fin (k + 1) → V}
    (hP : IsDProperPath D δ A B C D_part k P) :
    IsAltPath D k P ∧ Odd k := by
  refine ⟨⟨hP.injective, hP.one_le_k, hP.step_adj⟩, ?_⟩
  rw [← Nat.not_even_iff_odd]
  intro hev
  have hodd : ¬ Even (k - 1) := by
    rcases hev with ⟨m, rfl⟩
    have hm : 1 ≤ m := by have := hP.one_le_k; omega
    rintro ⟨r, hr⟩; omega
  have hstep := hP.step_adj ⟨k - 1, by have := hP.one_le_k; omega⟩
  simp only [hodd, ↓reduceIte] at hstep
  have hcast : (⟨k - 1, by have := hP.one_le_k; omega⟩ : Fin k).succ = Fin.last k := by
    ext; simp; have := hP.one_le_k; omega
  rw [hcast] at hstep
  exact hD hP.last_forward hstep

/-- Reversing an `IsAltPath` of even length yields an `IsAltPath` in the same digraph `D`. -/
theorem IsAltPath.rev_of_even {D : Digraph V} {k : ℕ} (hk : Even k)
    {P : Fin (k + 1) → V} (hP : IsAltPath D k P) :
    IsAltPath D k (fun i ↦ P i.rev) where
  injective := hP.injective.comp Fin.rev_injective
  one_le_k := hP.one_le_k
  step_adj i := by
    let j : Fin k := ⟨k - 1 - i.val, by omega⟩
    have hj_cast : j.castSucc = i.succ.rev := by ext; simp [j, Fin.rev]; omega
    have hj_succ : j.succ = i.castSucc.rev := by ext; simp [j, Fin.rev]; omega
    have hstep := hP.step_adj j
    rw [hj_cast, hj_succ] at hstep
    by_cases hi : Even i.val
    · have hj_odd : ¬ Even j.val := by
        rcases hk with ⟨m, hm⟩; rcases hi with ⟨r, hr⟩
        rintro ⟨s, hs⟩; dsimp [j] at hs; omega
      simp only [hi, ↓reduceIte, hj_odd] at hstep ⊢
      exact hstep
    · have hj_ev : Even j.val := by
        have hio : Odd i.val := Nat.not_even_iff_odd.mp hi
        rcases hk with ⟨m, hm⟩; rcases hio with ⟨r, hr⟩
        refine ⟨m - 1 - r, ?_⟩; dsimp [j]; omega
      simp only [hi, ↓reduceIte, hj_ev] at hstep ⊢
      exact hstep

/-- Reversing an `IsAltPath` of odd length yields an `IsAltPath` in `D.reverse`. -/
theorem IsAltPath.rev_of_odd {D : Digraph V} {k : ℕ} (hk : Odd k)
    {P : Fin (k + 1) → V} (hP : IsAltPath D k P) :
    IsAltPath D.reverse k (fun i ↦ P i.rev) where
  injective := hP.injective.comp Fin.rev_injective
  one_le_k := hP.one_le_k
  step_adj i := by
    let j : Fin k := ⟨k - 1 - i.val, by omega⟩
    have hj_cast : j.castSucc = i.succ.rev := by ext; simp [j, Fin.rev]; omega
    have hj_succ : j.succ = i.castSucc.rev := by ext; simp [j, Fin.rev]; omega
    have hstep := hP.step_adj j
    rw [hj_cast, hj_succ] at hstep
    by_cases hi : Even i.val
    · have hj_ev : Even j.val := by
        rcases hk with ⟨m, hm⟩; rcases hi with ⟨r, hr⟩
        refine ⟨m - r, ?_⟩; dsimp [j]; omega
      simp only [hi, ↓reduceIte, hj_ev] at hstep ⊢
      exact hstep
    · have hj_odd : ¬ Even j.val := by
        rcases hk with ⟨m, hm⟩; intro hev; apply hi
        rcases hev with ⟨r, hr⟩; refine ⟨m - r, ?_⟩; dsimp [j] at hr; omega
      simp only [hi, ↓reduceIte, hj_odd] at hstep ⊢
      exact hstep

/-- Any `IsAltPath D k P` yields a digraph copy of `Digraph.orientedPath k (alternatingPathDirs k)`
with the same endpoints and vertex image. -/
theorem IsAltPath.toCopy [DecidableEq V] {D : Digraph V} {k : ℕ} {P : Fin (k + 1) → V}
    (hP : IsAltPath D k P) :
    ∃ f : (Digraph.orientedPath k (alternatingPathDirs k)).Copy D,
      f 0 = P 0 ∧ f (Fin.last k) = P (Fin.last k) ∧ univ.image f = univ.image P := by
  refine ⟨⟨⟨P, fun {i j} hij ↦ ?_⟩, hP.injective⟩, rfl, rfl, rfl⟩
  rw [Digraph.orientedPath_adj] at hij
  rcases hij with ⟨hi, hj, hd⟩ | ⟨hj, hi, hd⟩
  · have hev : Even i.val := by
      rw [alternatingPathDirs_apply, decide_eq_true_eq] at hd
      exact hd
    have hstep := hP.step_adj ⟨i.val, hi⟩
    simp only [hev, ↓reduceIte] at hstep
    have hj_eq : (⟨i.val, hi⟩ : Fin k).succ = j := Fin.ext hj.symm
    rwa [hj_eq] at hstep
  · have hodd : ¬ Even j.val := by
      rw [alternatingPathDirs_apply, decide_eq_false_iff_not] at hd
      exact hd
    have hstep := hP.step_adj ⟨j.val, hj⟩
    simp only [hodd, ↓reduceIte] at hstep
    have hi_eq : (⟨j.val, hj⟩ : Fin k).succ = i := Fin.ext hi.symm
    rwa [hi_eq] at hstep

/-- Prepend a vertex `u` at the front of `P : Fin (k + 1) → V`. -/
@[expose] def prependVertex {k : ℕ} (u : V) (P : Fin (k + 1) → V) : Fin (k + 2) → V :=
  Fin.cases u P

@[simp] theorem prependVertex_zero {k : ℕ} (u : V) (P : Fin (k + 1) → V) :
    prependVertex u P 0 = u := rfl

@[simp] theorem prependVertex_succ {k : ℕ} (u : V) (P : Fin (k + 1) → V) (j : Fin (k + 1)) :
    prependVertex u P j.succ = P j := rfl

@[simp] theorem prependVertex_last {k : ℕ} (u : V) (P : Fin (k + 1) → V) :
    prependVertex u P (Fin.last (k + 1)) = P (Fin.last k) := by
  rw [← Fin.succ_last, prependVertex_succ]

theorem image_prependVertex [DecidableEq V] {k : ℕ} (u : V) (P : Fin (k + 1) → V) :
    univ.image (prependVertex u P) = insert u (univ.image P) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

/-- Prepending an out-neighbor `u` of `P 0` (`D.Adj (P 0) u`) to `IsAltPath D k P` yields
`IsAltPath D.reverse`. -/
theorem IsAltPath.prepend_out {D : Digraph V} {k : ℕ} {P : Fin (k + 1) → V}
    (hP : IsAltPath D k P) {u : V} (hu : ∀ j : Fin (k + 1), P j ≠ u) (hadj : D.Adj (P 0) u) :
    IsAltPath D.reverse (k + 1) (prependVertex u P) where
  injective i j := by
    refine Fin.cases (motive := fun i ↦ prependVertex u P i = prependVertex u P j → i = j)
      (fun h ↦ Fin.cases (motive := fun j ↦ prependVertex u P 0 = prependVertex u P j → 0 = j)
        (fun _ ↦ rfl) (fun j' h' ↦ (hu j' (by simpa using h'.symm)).elim) j h)
      (fun i' h ↦ Fin.cases (motive := fun j ↦ prependVertex u P i'.succ = prependVertex u P j →
        i'.succ = j)
        (fun h' ↦ (hu i' (by simpa using h')).elim)
        (fun j' h' ↦ congrArg Fin.succ (hP.injective (by simpa using h'))) j h) i
  one_le_k := by omega
  step_adj i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change D.Adj (prependVertex u P (0 : Fin (k + 1)).succ) u
      rw [prependVertex_succ]; exact hadj
    · have hstep := hP.step_adj j
      have hpar : Even j.succ.val ↔ ¬ Even j.val := by simp [Nat.even_add_one]
      by_cases hj : Even j.val
      · have hs : ¬ Even j.succ.val := by rw [hpar]; exact not_not.mpr hj
        simp only [hj, ↓reduceIte] at hstep
        simp only [hs, ↓reduceIte, Fin.castSucc_succ, prependVertex_succ, Digraph.reverse_adj]
        exact hstep
      · have hs : Even j.succ.val := hpar.mpr hj
        simp only [hj, ↓reduceIte] at hstep
        simp only [hs, ↓reduceIte, Fin.castSucc_succ, prependVertex_succ, Digraph.reverse_adj]
        exact hstep

/-- Append a vertex `w` at the end of `P : Fin (k + 1) → V`. -/
@[expose] def appendVertex {k : ℕ} (P : Fin (k + 1) → V) (w : V) : Fin (k + 2) → V :=
  Fin.lastCases w P

@[simp] theorem appendVertex_castSucc {k : ℕ} (P : Fin (k + 1) → V) (w : V) (j : Fin (k + 1)) :
    appendVertex P w j.castSucc = P j := by
  simp [appendVertex]

@[simp] theorem appendVertex_last {k : ℕ} (P : Fin (k + 1) → V) (w : V) :
    appendVertex P w (Fin.last (k + 1)) = w := by
  simp [appendVertex]

@[simp] theorem appendVertex_zero {k : ℕ} (P : Fin (k + 1) → V) (w : V) :
    appendVertex P w 0 = P 0 := by
  rw [← Fin.castSucc_zero, appendVertex_castSucc]

theorem image_appendVertex [DecidableEq V] {k : ℕ} (P : Fin (k + 1) → V) (w : V) :
    univ.image (appendVertex P w) = insert w (univ.image P) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases (Or.inl (appendVertex_last P w))
      (fun j ↦ Or.inr ⟨j, (appendVertex_castSucc P w j).symm⟩) i
  · rintro (hx | ⟨j, rfl⟩)
    · exact ⟨Fin.last (k + 1), hx ▸ appendVertex_last P w⟩
    · exact ⟨j.castSucc, appendVertex_castSucc P w j⟩

/-- Appending an out-neighbor `w` to an `IsAltPath` of even length preserves `IsAltPath`. -/
theorem IsAltPath.append_out_of_even {D : Digraph V} {k : ℕ} (hk : Even k)
    {P : Fin (k + 1) → V} (hP : IsAltPath D k P) {w : V} (hw : ∀ j : Fin (k + 1), P j ≠ w)
    (hadj : D.Adj (P (Fin.last k)) w) :
    IsAltPath D (k + 1) (appendVertex P w) where
  injective i j := by
    refine Fin.lastCases (motive := fun i ↦ appendVertex P w i = appendVertex P w j → i = j)
      (fun h ↦ Fin.lastCases
        (motive := fun j ↦ appendVertex P w (Fin.last (k + 1)) = appendVertex P w j →
          Fin.last (k + 1) = j)
        (fun _ ↦ rfl) (fun j' h' ↦ (hw j' (by simpa using h'.symm)).elim) j h)
      (fun i' h ↦ Fin.lastCases
        (motive := fun j ↦ appendVertex P w i'.castSucc = appendVertex P w j → i'.castSucc = j)
        (fun h' ↦ (hw i' (by simpa using h')).elim)
        (fun j' h' ↦ congrArg Fin.castSucc (hP.injective (by simpa using h'))) j h) i
  one_le_k := by omega
  step_adj i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last, hk, ↓reduceIte, appendVertex_castSucc,
        Fin.succ_last, appendVertex_last]
      exact hadj
    · have hstep := hP.step_adj j
      have h2 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [h2, appendVertex_castSucc, appendVertex_castSucc]
      exact hstep

/-- Appending an in-neighbor `w` to an `IsAltPath` of odd length preserves `IsAltPath`. -/
theorem IsAltPath.append_in_of_odd {D : Digraph V} {k : ℕ} (hk : Odd k)
    {P : Fin (k + 1) → V} (hP : IsAltPath D k P) {w : V} (hw : ∀ j : Fin (k + 1), P j ≠ w)
    (hadj : D.Adj w (P (Fin.last k))) :
    IsAltPath D (k + 1) (appendVertex P w) where
  injective i j := by
    refine Fin.lastCases (motive := fun i ↦ appendVertex P w i = appendVertex P w j → i = j)
      (fun h ↦ Fin.lastCases
        (motive := fun j ↦ appendVertex P w (Fin.last (k + 1)) = appendVertex P w j →
          Fin.last (k + 1) = j)
        (fun _ ↦ rfl) (fun j' h' ↦ (hw j' (by simpa using h'.symm)).elim) j h)
      (fun i' h ↦ Fin.lastCases
        (motive := fun j ↦ appendVertex P w i'.castSucc = appendVertex P w j → i'.castSucc = j)
        (fun h' ↦ (hw i' (by simpa using h')).elim)
        (fun j' h' ↦ congrArg Fin.castSucc (hP.injective (by simpa using h'))) j h) i
  one_le_k := by omega
  step_adj i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hodd : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      simp only [Fin.val_last, hodd, ↓reduceIte, appendVertex_castSucc,
        Fin.succ_last, appendVertex_last]
      exact hadj
    · have hstep := hP.step_adj j
      have h2 : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [h2, appendVertex_castSucc, appendVertex_castSucc]
      exact hstep

/-- Concatenate `P₁ : Fin (k₁ + 1) → V` followed by `P₂ : Fin (k₂ + 1) → V`. -/
@[expose] def joinAltPaths {k₁ k₂ : ℕ} (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) :
    Fin (k₁ + k₂ + 2) → V :=
  fun i ↦
    if h : i.val ≤ k₁ then P₁ ⟨i.val, Nat.lt_succ_of_le h⟩
    else P₂ ⟨i.val - (k₁ + 1), by omega⟩

theorem joinAltPaths_of_le {k₁ k₂ : ℕ} (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V)
    {i : Fin (k₁ + k₂ + 2)} (hi : i.val ≤ k₁) :
    joinAltPaths P₁ P₂ i = P₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  simp only [joinAltPaths, hi, ↓reduceDIte]

theorem joinAltPaths_of_gt {k₁ k₂ : ℕ} (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V)
    {i : Fin (k₁ + k₂ + 2)} (hi : k₁ < i.val) :
    joinAltPaths P₁ P₂ i = P₂ ⟨i.val - (k₁ + 1), by omega⟩ := by
  have hnot : ¬ (i.val ≤ k₁) := by omega
  simp only [joinAltPaths, hnot, ↓reduceDIte]

@[simp] theorem joinAltPaths_zero {k₁ k₂ : ℕ} (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) :
    joinAltPaths P₁ P₂ 0 = P₁ 0 :=
  joinAltPaths_of_le P₁ P₂ (by simp)

@[simp] theorem joinAltPaths_last {k₁ k₂ : ℕ} (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) :
    joinAltPaths P₁ P₂ (Fin.last (k₁ + k₂ + 1)) = P₂ (Fin.last k₂) := by
  rw [joinAltPaths_of_gt P₁ P₂ (by simp)]
  congr 1; ext; simp

theorem image_joinAltPaths [DecidableEq V] {k₁ k₂ : ℕ}
    (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) :
    univ.image (joinAltPaths P₁ P₂) = univ.image P₁ ∪ univ.image P₂ := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val ≤ k₁
    · rw [joinAltPaths_of_le P₁ P₂ hi]; exact Or.inl ⟨_, rfl⟩
    · rw [joinAltPaths_of_gt P₁ P₂ (by omega)]; exact Or.inr ⟨_, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨j.val, by omega⟩, joinAltPaths_of_le P₁ P₂ (Nat.le_of_lt_succ j.isLt)⟩
    · refine ⟨⟨k₁ + 1 + j.val, by omega⟩, ?_⟩
      rw [joinAltPaths_of_gt P₁ P₂ (by simp; omega)]
      congr 1; ext; simp

/-- Concatenating `P₁` of odd length with `P₂` via `D.Adj (P₂ 0) (P₁ (Fin.last k₁))` preserves
`IsAltPath`. -/
theorem IsAltPath.join_of_odd [DecidableEq V] {D : Digraph V} {k₁ k₂ : ℕ} (hk₁ : Odd k₁)
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    (hP₁ : IsAltPath D k₁ P₁) (hP₂ : IsAltPath D k₂ P₂)
    (hdisj : Disjoint (univ.image P₁) (univ.image P₂))
    (hadj : D.Adj (P₂ 0) (P₁ (Fin.last k₁))) :
    IsAltPath D (k₁ + k₂ + 1) (joinAltPaths P₁ P₂) where
  injective i j hij := by
    by_cases hi : i.val ≤ k₁ <;> by_cases hj : j.val ≤ k₁
    · rw [joinAltPaths_of_le P₁ P₂ hi, joinAltPaths_of_le P₁ P₂ hj] at hij
      have h1 := congrArg Fin.val (hP₁.injective hij)
      exact Fin.ext h1
    · exfalso
      rw [joinAltPaths_of_le P₁ P₂ hi, joinAltPaths_of_gt P₁ P₂ (by omega)] at hij
      exact disjoint_left.mp hdisj
        (mem_image_of_mem P₁ (mem_univ _)) (hij ▸ mem_image_of_mem P₂ (mem_univ _))
    · exfalso
      rw [joinAltPaths_of_gt P₁ P₂ (by omega), joinAltPaths_of_le P₁ P₂ hj] at hij
      exact disjoint_left.mp hdisj
        (hij ▸ mem_image_of_mem P₁ (mem_univ _)) (mem_image_of_mem P₂ (mem_univ _))
    · rw [joinAltPaths_of_gt P₁ P₂ (by omega), joinAltPaths_of_gt P₁ P₂ (by omega)] at hij
      have h1 := congrArg Fin.val (hP₂.injective hij)
      dsimp at h1
      exact Fin.ext (by omega)
  one_le_k := by omega
  step_adj i := by
    by_cases hlt : i.val < k₁
    · have h1 : i.castSucc.val ≤ k₁ := by simp; omega
      have h2 : i.succ.val ≤ k₁ := by simp; omega
      have hstep := hP₁.step_adj ⟨i.val, hlt⟩
      by_cases hev : Even i.val <;>
        · simp only [hev, ↓reduceIte] at hstep ⊢
          rw [joinAltPaths_of_le P₁ P₂ h1, joinAltPaths_of_le P₁ P₂ h2]
          exact hstep
    · by_cases heq : i.val = k₁
      · have hodd : ¬ Even i.val := by rw [heq]; exact Nat.not_even_iff_odd.mpr hk₁
        have h1 : i.castSucc.val ≤ k₁ := by simp; omega
        have h2 : k₁ < i.succ.val := by simp; omega
        simp only [hodd, ↓reduceIte]
        rw [joinAltPaths_of_le P₁ P₂ h1, joinAltPaths_of_gt P₁ P₂ h2]
        have hidx1 : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
          ext; simp [heq]
        have hidx2 : (⟨i.succ.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 := by
          ext; simp [heq]
        rw [hidx1, hidx2]; exact hadj
      · have hgt : k₁ + 1 ≤ i.val := by omega
        have h1 : k₁ < i.castSucc.val := by simp; omega
        have h2 : k₁ < i.succ.val := by simp; omega
        let j : Fin k₂ := ⟨i.val - (k₁ + 1), by omega⟩
        have hpar : Even i.val ↔ Even j.val := by
          rcases hk₁ with ⟨m, rfl⟩
          dsimp [j]; constructor
          · rintro ⟨r, hr⟩; refine ⟨r - (m + 1), ?_⟩; omega
          · rintro ⟨r, hr⟩; refine ⟨r + (m + 1), ?_⟩; omega
        have hstep := hP₂.step_adj j
        have hc1 : (⟨i.castSucc.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc := by
          ext; simp [j]
        have hc2 : (⟨i.succ.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ := by
          ext; simp [j]; omega
        by_cases hev : Even i.val
        · have hj_ev : Even j.val := hpar.mp hev
          simp only [hev, hj_ev, ↓reduceIte] at hstep ⊢
          rw [joinAltPaths_of_gt P₁ P₂ h1, joinAltPaths_of_gt P₁ P₂ h2, hc1, hc2]
          exact hstep
        · have hj_odd : ¬ Even j.val := fun h ↦ hev (hpar.mpr h)
          simp only [hev, hj_odd, ↓reduceIte] at hstep ⊢
          rw [joinAltPaths_of_gt P₁ P₂ h1, joinAltPaths_of_gt P₁ P₂ h2, hc1, hc2]
          exact hstep

/-- Join `P₁` and `P₂` via a middle vertex `w`: `P₁ ⋯ P₁(last) → w ← P₂(0) ⋯ P₂(last)`. -/
@[expose] def joinViaOutNeighbor {k₁ k₂ : ℕ}
    (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) (w : V) :
    Fin ((k₁ + 1) + k₂ + 2) → V :=
  joinAltPaths (appendVertex P₁ w) P₂

@[simp] theorem joinViaOutNeighbor_zero {k₁ k₂ : ℕ}
    (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) (w : V) :
    joinViaOutNeighbor P₁ P₂ w 0 = P₁ 0 := by
  simp [joinViaOutNeighbor]

@[simp] theorem joinViaOutNeighbor_last {k₁ k₂ : ℕ}
    (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) (w : V) :
    joinViaOutNeighbor P₁ P₂ w (Fin.last ((k₁ + 1) + k₂ + 1)) = P₂ (Fin.last k₂) :=
  joinAltPaths_last (appendVertex P₁ w) P₂

theorem image_joinViaOutNeighbor [DecidableEq V] {k₁ k₂ : ℕ}
    (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V) (w : V) :
    univ.image (joinViaOutNeighbor P₁ P₂ w) = insert w (univ.image P₁) ∪ univ.image P₂ := by
  rw [joinViaOutNeighbor, image_joinAltPaths, image_appendVertex]

/-- Joining `P₁` (of even length) and `P₂` via a common out-neighbor `w` of `P₁ (Fin.last k₁)` and
`P₂ 0` produces an `IsAltPath` of length `k₁ + 1 + k₂ + 1`. -/
theorem IsAltPath.joinVia [DecidableEq V] {D : Digraph V} {k₁ k₂ : ℕ} (hk₁ : Even k₁)
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    (hP₁ : IsAltPath D k₁ P₁) (hP₂ : IsAltPath D k₂ P₂)
    (hdisj : Disjoint (univ.image P₁) (univ.image P₂))
    {w : V} (hw₁ : w ∉ univ.image P₁) (hw₂ : w ∉ univ.image P₂)
    (hadj₁ : D.Adj (P₁ (Fin.last k₁)) w) (hadj₂ : D.Adj (P₂ 0) w) :
    IsAltPath D ((k₁ + 1) + k₂ + 1) (joinViaOutNeighbor P₁ P₂ w) := by
  have h1 : IsAltPath D (k₁ + 1) (appendVertex P₁ w) :=
    hP₁.append_out_of_even hk₁ (fun j h ↦ hw₁ (h ▸ mem_image_of_mem P₁ (mem_univ j))) hadj₁
  have hodd : Odd (k₁ + 1) := hk₁.add_one
  have hdisj' : Disjoint (univ.image (appendVertex P₁ w)) (univ.image P₂) := by
    rw [image_appendVertex, disjoint_insert_left]
    exact ⟨hw₂, hdisj⟩
  have hadj' : D.Adj (P₂ 0) (appendVertex P₁ w (Fin.last (k₁ + 1))) := by
    simpa using hadj₂
  exact h1.join_of_odd hodd hP₂ hdisj' hadj'

end AltPathCore

section CommonNeighbors

variable {V : Type*}

/-- Finset intersection cardinality lower bound inside an ambient finset `U`. -/
theorem card_inter_ge_of_subset {α : Type*} [DecidableEq α] {S₁ S₂ U : Finset α}
    (h₁ : S₁ ⊆ U) (h₂ : S₂ ⊆ U) :
    #S₁ + #S₂ ≤ #(S₁ ∩ S₂) + #U := by
  have hu : #(S₁ ∪ S₂) ≤ #U := card_le_card (union_subset h₁ h₂)
  have hid := card_union_add_card_inter S₁ S₂
  omega

/-- Common out-neighbors in `Y` of two vertices with high out-degree into `Y`. -/
theorem card_commonOutNeighbors_ge [DecidableEq V] (D : Digraph V) (Y : Finset V) (u v : V) :
    outDegreeIn D u Y + outDegreeIn D v Y ≤
      #(outNeighborsIn D u Y ∩ outNeighborsIn D v Y) + #Y := by
  classical
  exact card_inter_ge_of_subset (filter_subset _ Y) (filter_subset _ Y)

/-- Common in-neighbors in `X` of two vertices with high in-degree from `X`. -/
theorem card_commonInNeighbors_ge [DecidableEq V] (D : Digraph V) (X : Finset V) (u v : V) :
    inDegreeIn D u X + inDegreeIn D v X ≤
      #(inNeighborsIn D u X ∩ inNeighborsIn D v X) + #X := by
  classical
  exact card_inter_ge_of_subset (filter_subset _ X) (filter_subset _ X)

end CommonNeighbors

section ChainBuilders

variable {V : Type*} [DecidableEq V]

private lemma injective_vec3 {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  exacts [rfl, absurd hij hab, absurd hij hac,
    absurd hij.symm hab, rfl, absurd hij hbc,
    absurd hij.symm hac, absurd hij.symm hbc, rfl]

/-- Build a bipartite alternating path `U → W ← U → ⋯ ← U` of length `2 * m` (`m ≥ 1`) inside
subsets `U' ⊆ U`, `W' ⊆ W` having minimum out-degree `≥ 2 * m + 2` from `U'` to `W'` and minimum
in-degree `≥ 2 * m + 2` into `U'` from `W'`. -/
theorem exists_bipartite_altPath {D : Digraph V} {U' W' : Finset V} (hdisj : Disjoint U' W')
    (hU_ne : U'.Nonempty) {m : ℕ} (hm : 1 ≤ m)
    (hU_deg : ∀ u ∈ U', 2 * m + 2 ≤ outDegreeIn D u W')
    (hW_deg : ∀ w ∈ W', 2 * m + 2 ≤ inDegreeIn D w U') :
    ∃ P : Fin (2 * m + 1) → V,
      IsAltPath D (2 * m) P ∧ P 0 ∈ U' ∧ P (Fin.last (2 * m)) ∈ U' ∧
      univ.image P ⊆ U' ∪ W' := by
  suffices h : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      ∃ P : Fin (2 * r + 1) → V,
        IsAltPath D (2 * r) P ∧ P 0 ∈ U' ∧ P (Fin.last (2 * r)) ∈ U' ∧
        univ.image P ⊆ U' ∪ W' from h m hm le_rfl
  intro r hr hrm
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨u₀, hu₀⟩ := hU_ne
    have hw_ne : (outNeighborsIn D u₀ W').Nonempty :=
      card_pos.mp (by have := hU_deg u₀ hu₀; rw [outDegreeIn_def] at this; omega)
    obtain ⟨w₁, hw₁⟩ := hw_ne
    obtain ⟨hw₁W, hu₀w₁⟩ := mem_outNeighborsIn_iff.mp hw₁
    have hu₁_ne : (inNeighborsIn D w₁ U' \ {u₀}).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D w₁ U') ≤
          #(inNeighborsIn D w₁ U' \ {u₀}) + #({u₀} : Finset V) :=
        card_le_card_sdiff_add_card
      have h2 := hW_deg w₁ hw₁W
      rw [inDegreeIn_def] at h2
      rw [card_singleton] at h1
      omega
    obtain ⟨u₁, hu₁⟩ := hu₁_ne
    rw [mem_sdiff, mem_singleton, mem_inNeighborsIn_iff] at hu₁
    obtain ⟨⟨hu₁U, hu₁w₁⟩, hu₁_ne₀⟩ := hu₁
    let P : Fin 3 → V := ![u₀, w₁, u₁]
    have hwu₀ : w₁ ≠ u₀ := fun h ↦ disjoint_left.mp hdisj hu₀ (h ▸ hw₁W)
    have hwu₁ : w₁ ≠ u₁ := fun h ↦ disjoint_left.mp hdisj hu₁U (h ▸ hw₁W)
    refine ⟨P, ⟨injective_vec3 hwu₀.symm (Ne.symm hu₁_ne₀) hwu₁, by omega, fun i ↦ ?_⟩,
      hu₀, hu₁U, ?_⟩
    · fin_cases i
      · exact hu₀w₁
      · exact hu₁w₁
    · intro x hx
      rcases mem_image.mp hx with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hu₀, hw₁W, hu₁U]
  | succ r hr ih =>
    obtain ⟨P', hP', hP'0, hP'last, hP'sub⟩ := ih (Nat.le_of_succ_le hrm)
    have hcard_P' : #(univ.image P') = 2 * r + 1 := by
      rw [card_image_of_injective univ hP'.injective, card_univ, Fintype.card_fin]
    let u_last := P' (Fin.last (2 * r))
    have hw_ne : (outNeighborsIn D u_last W' \ univ.image P').Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D u_last W') ≤
          #(outNeighborsIn D u_last W' \ univ.image P') + #(univ.image P') :=
        card_le_card_sdiff_add_card
      have h2 := hU_deg u_last hP'last
      rw [outDegreeIn_def] at h2
      omega
    obtain ⟨w, hw⟩ := hw_ne
    rw [mem_sdiff, mem_outNeighborsIn_iff] at hw
    obtain ⟨⟨hwW, hulast_w⟩, hw_notP'⟩ := hw
    have hu_ne : (inNeighborsIn D w U' \ insert w (univ.image P')).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D w U') ≤
          #(inNeighborsIn D w U' \ insert w (univ.image P')) + #(insert w (univ.image P')) :=
        card_le_card_sdiff_add_card
      have h2 := hW_deg w hwW
      rw [inDegreeIn_def] at h2
      rw [card_insert_of_notMem hw_notP'] at h1
      omega
    obtain ⟨u_next, hu_next⟩ := hu_ne
    rw [mem_sdiff, mem_insert, not_or, mem_inNeighborsIn_iff] at hu_next
    obtain ⟨⟨hu_nextU, hunext_w⟩, hunext_new, hunext_notP'⟩ := hu_next
    have hev : Even (2 * r) := even_two_mul r
    have hodd : Odd (2 * r + 1) := hev.add_one
    have hP1 : IsAltPath D (2 * r + 1) (appendVertex P' w) :=
      hP'.append_out_of_even hev
        (fun j h ↦ hw_notP' (h ▸ mem_image_of_mem P' (mem_univ j))) hulast_w
    have hP2 : IsAltPath D (2 * r + 2) (appendVertex (appendVertex P' w) u_next) :=
      hP1.append_in_of_odd hodd
        (fun j h ↦ by
          have hmem : appendVertex P' w j ∈ univ.image (appendVertex P' w) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hmem
          rcases hmem with hmw | hmem'
          · exact hunext_new (h.symm.trans hmw)
          · exact hunext_notP' (h ▸ hmem'))
        (by simpa using hunext_w)
    let e : Fin (2 * (r + 1) + 1) ≃ Fin (2 * r + 3) := finCongr (by omega)
    let P3 : Fin (2 * (r + 1) + 1) → V := appendVertex (appendVertex P' w) u_next ∘ e
    have hP3 : IsAltPath D (2 * (r + 1)) P3 :=
      { injective := hP2.injective.comp e.injective
        one_le_k := by omega
        step_adj := fun i ↦ by
          have hstep := hP2.step_adj ⟨i.val, by omega⟩
          have hc1 : e i.castSucc = (⟨i.val, by omega⟩ : Fin (2 * r + 2)).castSucc :=
            Fin.ext rfl
          have hc2 : e i.succ = (⟨i.val, by omega⟩ : Fin (2 * r + 2)).succ :=
            Fin.ext rfl
          by_cases hi : Even i.val <;>
            · simp only [hi, ↓reduceIte] at hstep ⊢
              dsimp [P3]; rw [hc1, hc2]; exact hstep }
    have he0 : e 0 = 0 := Fin.ext rfl
    have helast : e (Fin.last (2 * (r + 1))) = Fin.last (2 * r + 2) :=
      Fin.ext (by simp [e]; omega)
    have himg3 : univ.image P3 = univ.image (appendVertex (appendVertex P' w) u_next) := by
      ext x; simp only [P3, Function.comp_apply, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
    refine ⟨P3, hP3, ?_, ?_, ?_⟩
    · dsimp [P3]; rw [he0]; simp [hP'0]
    · dsimp [P3]; rw [helast]; simp [hu_nextU]
    · rw [himg3]
      intro x hx
      rw [image_appendVertex, image_appendVertex, mem_insert, mem_insert] at hx
      rcases hx with rfl | rfl | hx'
      · exact mem_union_left _ hu_nextU
      · exact mem_union_right _ hwW
      · exact hP'sub hx'

/-- Inductively build an alternating path `X Y X (R X Y X)^{#R}` of even length `4 * #R + 2`
covering every vertex of `R` as a sink (`x₁ → r ← x₂`) while avoiding `Used`. -/
theorem exists_sinkCover_altChain {D : Digraph V} {X Y R Used : Finset V}
    (hXY : Disjoint X Y) (hR_XY : Disjoint R (X ∪ Y)) (hUsed : Disjoint Used R)
    (hX_ne : (X \ Used).Nonempty)
    (hR_deg : ∀ r ∈ R, 4 * #R + #Used + 4 ≤ inDegreeIn D r X)
    (hXY_pair : ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      4 * #R + #Used + 4 ≤ #(outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y))
    (hYX_pair : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      4 * #R + #Used + 4 ≤ #(inNeighborsIn D y₁ X ∩ inNeighborsIn D y₂ X)) :
    ∃ (k : ℕ) (P : Fin (k + 1) → V),
      Even k ∧ 2 ≤ k ∧ k ≤ 4 * #R + 2 ∧
      IsAltPath D k P ∧ P 0 ∈ X ∧ P (Fin.last k) ∈ X ∧
      R ⊆ univ.image P ∧ univ.image P ⊆ X ∪ Y ∪ R ∧
      Disjoint (univ.image P) Used := by
  induction R using Finset.induction_on generalizing Used with
  | empty =>
    obtain ⟨x₁, hx₁⟩ := hX_ne
    rw [mem_sdiff] at hx₁
    have hy_ne : (outNeighborsIn D x₁ Y \ Used).Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D x₁ Y) ≤ #(outNeighborsIn D x₁ Y \ Used) + #Used :=
        card_le_card_sdiff_add_card
      have h2 := hXY_pair x₁ hx₁.1 x₁ hx₁.1
      rw [inter_self] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_outNeighborsIn_iff] at hy
    have hx₂_ne : (inNeighborsIn D y X \ insert x₁ Used).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D y X) ≤
          #(inNeighborsIn D y X \ insert x₁ Used) + #(insert x₁ Used) :=
        card_le_card_sdiff_add_card
      have h2 := hYX_pair y hy.1.1 y hy.1.1
      rw [inter_self] at h2
      rw [card_insert_of_notMem hx₁.2] at h1
      omega
    obtain ⟨x₂, hx₂⟩ := hx₂_ne
    rw [mem_sdiff, mem_insert, not_or, mem_inNeighborsIn_iff] at hx₂
    let P : Fin 3 → V := ![x₁, y, x₂]
    have hyx₁ : y ≠ x₁ := fun h ↦ disjoint_left.mp hXY hx₁.1 (h ▸ hy.1.1)
    have hyx₂ : y ≠ x₂ := fun h ↦ disjoint_left.mp hXY hx₂.1.1 (h ▸ hy.1.1)
    refine ⟨2, P, ⟨1, rfl⟩, le_rfl, by simp,
      ⟨injective_vec3 hyx₁.symm (Ne.symm hx₂.2.1) hyx₂, by omega, fun i ↦ ?_⟩,
      hx₁.1, hx₂.1.1, empty_subset _, ?_, ?_⟩
    · fin_cases i
      · exact hy.1.2
      · exact hx₂.1.2
    · intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hx₁.1, hy.1.1, hx₂.1.1]
    · rw [disjoint_left]; intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hx₁.2, hy.2, hx₂.2.2]
  | insert r R' hr_not ih =>
    have hcard_ins : #(insert r R') = #R' + 1 := card_insert_of_notMem hr_not
    have hr_not_Used : r ∉ Used := disjoint_right.mp hUsed (mem_insert_self r R')
    have hR'_XY : Disjoint R' (X ∪ Y) :=
      disjoint_of_subset_left (subset_insert r R') hR_XY
    have hUsed' : Disjoint (insert r Used) R' :=
      disjoint_insert_left.mpr ⟨hr_not, disjoint_of_subset_right (subset_insert r R') hUsed⟩
    have hX_ne' : (X \ insert r Used).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hX_ne
      rw [mem_sdiff] at hx₀
      refine ⟨x₀, mem_sdiff.mpr ⟨hx₀.1, ?_⟩⟩
      rw [mem_insert, not_or]
      exact ⟨fun h ↦ disjoint_left.mp hR_XY (mem_insert_self r R')
        (mem_union_left _ (h ▸ hx₀.1)), hx₀.2⟩
    obtain ⟨k', P', hk'_ev, hk'2, hk'_ub, hP', hP'0, hP'last, hR'_sub, hP'_sub, hP'_disj⟩ :=
      ih hR'_XY hUsed' hX_ne'
        (fun a ha ↦ by
          rw [card_insert_of_notMem hr_not_Used]
          have h := hR_deg a (mem_insert_of_mem ha)
          rw [hcard_ins] at h; omega)
        (fun x₁ hx₁ x₂ hx₂ ↦ by
          rw [card_insert_of_notMem hr_not_Used]
          have h := hXY_pair x₁ hx₁ x₂ hx₂
          rw [hcard_ins] at h; omega)
        (fun y₁ hy₁ y₂ hy₂ ↦ by
          rw [card_insert_of_notMem hr_not_Used]
          have h := hYX_pair y₁ hy₁ y₂ hy₂
          rw [hcard_ins] at h; omega)
    have hcard_P' : #(univ.image P') ≤ 4 * #R' + 3 := by
      rw [card_image_of_injective univ hP'.injective, card_univ, Fintype.card_fin]; omega
    have hr_not_P' : r ∉ univ.image P' :=
      fun h ↦ disjoint_left.mp hP'_disj h (mem_insert_self r Used)
    let U₁ := univ.image P' ∪ insert r Used
    have hU₁_card : #U₁ ≤ 4 * #R' + #Used + 4 := by
      change #(univ.image P' ∪ insert r Used) ≤ 4 * #R' + #Used + 4
      have h1 := card_union_le (univ.image P') (insert r Used)
      rw [card_insert_of_notMem hr_not_Used] at h1
      omega
    have hx₁_ne : (inNeighborsIn D r X \ U₁).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D r X) ≤ #(inNeighborsIn D r X \ U₁) + #U₁ :=
        card_le_card_sdiff_add_card
      have h2 := hR_deg r (mem_insert_self r R')
      rw [inDegreeIn_def, hcard_ins] at h2
      omega
    obtain ⟨x₁, hx₁⟩ := hx₁_ne
    rw [mem_sdiff, mem_inNeighborsIn_iff] at hx₁
    have hx₂_ne : (inNeighborsIn D r X \ insert x₁ U₁).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D r X) ≤
          #(inNeighborsIn D r X \ insert x₁ U₁) + #(insert x₁ U₁) :=
        card_le_card_sdiff_add_card
      have h2 := hR_deg r (mem_insert_self r R')
      rw [inDegreeIn_def, hcard_ins] at h2
      rw [card_insert_of_notMem hx₁.2] at h1
      omega
    obtain ⟨x₂, hx₂⟩ := hx₂_ne
    rw [mem_sdiff, mem_insert, not_or, mem_inNeighborsIn_iff] at hx₂
    let x_end := P' (Fin.last k')
    let U₂ := insert x₂ (insert x₁ U₁)
    have hU₂_card : #U₂ ≤ 4 * #R' + #Used + 6 := by
      change #(insert x₂ (insert x₁ U₁)) ≤ 4 * #R' + #Used + 6
      rw [card_insert_of_notMem (by simp [hx₂.2.1, hx₂.2.2]),
        card_insert_of_notMem hx₁.2]
      omega
    have hy_ne : ((outNeighborsIn D x_end Y ∩ outNeighborsIn D x₁ Y) \ U₂).Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D x_end Y ∩ outNeighborsIn D x₁ Y) ≤
          #((outNeighborsIn D x_end Y ∩ outNeighborsIn D x₁ Y) \ U₂) + #U₂ :=
        card_le_card_sdiff_add_card
      have h2 := hXY_pair x_end hP'last x₁ hx₁.1.1
      rw [hcard_ins] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hy
    obtain ⟨⟨⟨hyY, hxend_y⟩, ⟨_, hx₁_y⟩⟩, hy_notU₂⟩ := hy
    have hP1 : IsAltPath D (k' + 1) (appendVertex P' y) :=
      hP'.append_out_of_even hk'_ev
        (fun j h ↦ hy_notU₂ (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (h ▸ mem_image_of_mem P' (mem_univ j)))))) hxend_y
    have hP2 : IsAltPath D (k' + 2) (appendVertex (appendVertex P' y) x₁) :=
      hP1.append_in_of_odd hk'_ev.add_one
        (fun j h ↦ by
          have hm : appendVertex P' y j ∈ univ.image (appendVertex P' y) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hm
          rcases hm with hmy | hm'
          · exact hy_notU₂ ((hmy.symm.trans h) ▸ mem_insert_of_mem (mem_insert_self x₁ U₁))
          · exact hx₁.2 (mem_union_left _ (h ▸ hm')))
        (by simpa using hx₁_y)
    have hP3 : IsAltPath D (k' + 3) (appendVertex (appendVertex (appendVertex P' y) x₁) r) :=
      hP2.append_out_of_even (hk'_ev.add_one.add_one)
        (fun j h ↦ by
          have hm : appendVertex (appendVertex P' y) x₁ j ∈
              univ.image (appendVertex (appendVertex P' y) x₁) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, image_appendVertex, mem_insert, mem_insert] at hm
          rcases hm with hmx | hmy | hm'
          · exact disjoint_left.mp hR_XY (mem_insert_self r R')
              (mem_union_left _ ((h.symm.trans hmx) ▸ hx₁.1.1))
          · exact disjoint_left.mp hR_XY (mem_insert_self r R')
              (mem_union_right _ ((h.symm.trans hmy) ▸ hyY))
          · exact hr_not_P' (h ▸ hm'))
        (by simpa using hx₁.1.2)
    have hP4 : IsAltPath D (k' + 4)
        (appendVertex (appendVertex (appendVertex (appendVertex P' y) x₁) r) x₂) :=
      hP3.append_in_of_odd (hk'_ev.add_one.add_one.add_one)
        (fun j h ↦ by
          have hm : appendVertex (appendVertex (appendVertex P' y) x₁) r j ∈
              univ.image (appendVertex (appendVertex (appendVertex P' y) x₁) r) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, image_appendVertex, image_appendVertex,
            mem_insert, mem_insert, mem_insert] at hm
          rcases hm with hmr | hmx | hmy | hm'
          · exact disjoint_left.mp hR_XY (mem_insert_self r R')
              (mem_union_left _ ((h.symm.trans hmr) ▸ hx₂.1.1))
          · exact hx₂.2.1 (h.symm.trans hmx)
          · exact hy_notU₂ ((hmy.symm.trans h) ▸ mem_insert_self x₂ _)
          · exact hx₂.2.2 (mem_union_left _ (h ▸ hm')))
        (by
          change D.Adj x₂ (appendVertex (appendVertex (appendVertex P' y) x₁) r
            (Fin.last (k' + 1 + 1 + 1)))
          rw [appendVertex_last]
          exact hx₂.1.2)
    have hQ4_img : univ.image
        (appendVertex (appendVertex (appendVertex (appendVertex P' y) x₁) r) x₂) =
        insert x₂ (insert r (insert x₁ (insert y (univ.image P')))) := by
      rw [image_appendVertex, image_appendVertex, image_appendVertex, image_appendVertex]
    refine ⟨k' + 4, _, ⟨hk'_ev.choose + 2, by have := hk'_ev.choose_spec; omega⟩,
      by omega, by rw [hcard_ins]; omega, hP4, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hP'0]
    · simp [hx₂.1.1]
    · simp only [hQ4_img]
      intro z hz
      rw [mem_insert, mem_insert, mem_insert, mem_insert]
      rcases mem_insert.mp hz with rfl | hz'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hR'_sub hz'))))
    · simp only [hQ4_img]
      intro z hz
      rw [mem_insert, mem_insert, mem_insert, mem_insert] at hz
      rcases hz with rfl | rfl | rfl | rfl | hz'
      · exact mem_union_left _ (mem_union_left _ hx₂.1.1)
      · exact mem_union_right _ (mem_insert_self z R')
      · exact mem_union_left _ (mem_union_left _ hx₁.1.1)
      · exact mem_union_left _ (mem_union_right _ hyY)
      · exact union_subset_union_right (subset_insert r R') (hP'_sub hz')
    · simp only [hQ4_img]
      rw [disjoint_insert_left, disjoint_insert_left, disjoint_insert_left, disjoint_insert_left]
      exact ⟨fun h ↦ hx₂.2.2 (mem_union_right _ (mem_insert_of_mem h)), hr_not_Used,
        fun h ↦ hx₁.2 (mem_union_right _ (mem_insert_of_mem h)),
        fun h ↦ hy_notU₂ (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_right _ (mem_insert_of_mem h)))),
        disjoint_of_subset_right (subset_insert r Used) hP'_disj⟩

/-- Inductively build an alternating path `(X Y)^m X` of even length `2 ≤ k ≤ 2 * #R + 2`
covering `R ⊆ X` while avoiding `Used`. -/
theorem exists_partCover_altChain {D : Digraph V} {X Y R Used : Finset V}
    (hXY : Disjoint X Y) (hRX : R ⊆ X) (hUsed : Disjoint Used R)
    (hX_ne : #R + 2 ≤ #(X \ Used))
    (hXY_pair : ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      2 * #R + #Used + 4 ≤ #(outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y)) :
    ∃ (k : ℕ) (P : Fin (k + 1) → V),
      Even k ∧ 2 ≤ k ∧ k ≤ 2 * #R + 2 ∧
      IsAltPath D k P ∧ P 0 ∈ X ∧ P (Fin.last k) ∈ X ∧
      R ⊆ univ.image P ∧ univ.image P ⊆ X ∪ Y ∧
      Disjoint (univ.image P) Used := by
  induction R using Finset.induction_on generalizing Used with
  | empty =>
    obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ :=
      one_lt_card.mp (by simp only [card_empty, zero_add] at hX_ne; omega : 1 < #(X \ Used))
    rw [mem_sdiff] at hx₁ hx₂
    have hy_ne : ((outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y) \ Used).Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y) ≤
          #((outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y) \ Used) + #Used :=
        card_le_card_sdiff_add_card
      have h2 := hXY_pair x₁ hx₁.1 x₂ hx₂.1
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hy
    let P : Fin 3 → V := ![x₁, y, x₂]
    have hyx₁ : y ≠ x₁ := fun h ↦ disjoint_left.mp hXY hx₁.1 (h ▸ hy.1.1.1)
    have hyx₂ : y ≠ x₂ := fun h ↦ disjoint_left.mp hXY hx₂.1 (h ▸ hy.1.1.1)
    refine ⟨2, P, ⟨1, rfl⟩, le_rfl, by simp,
      ⟨injective_vec3 hyx₁.symm hx₁₂ hyx₂, by omega, fun i ↦ ?_⟩,
      hx₁.1, hx₂.1, empty_subset _, ?_, ?_⟩
    · fin_cases i
      · exact hy.1.1.2
      · exact hy.1.2.2
    · intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hx₁.1, hy.1.1.1, hx₂.1]
    · rw [disjoint_left]; intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hx₁.2, hy.2, hx₂.2]
  | insert r R' hr_not ih =>
    have hcard_ins : #(insert r R') = #R' + 1 := card_insert_of_notMem hr_not
    have hR'X : R' ⊆ X := (subset_insert r R').trans hRX
    have hrX : r ∈ X := hRX (mem_insert_self r R')
    have hr_not_Used : r ∉ Used := disjoint_right.mp hUsed (mem_insert_self r R')
    have hUsed' : Disjoint (insert r Used) R' :=
      disjoint_insert_left.mpr ⟨hr_not, disjoint_of_subset_right (subset_insert r R') hUsed⟩
    have hX_ne' : #R' + 2 ≤ #(X \ insert r Used) := by
      have hsub : X \ Used ⊆ insert r (X \ insert r Used) := by
        intro z hz; simp only [mem_sdiff, mem_insert] at hz ⊢; tauto
      have h1 : #(X \ Used) ≤ #(insert r (X \ insert r Used)) := card_le_card hsub
      have h2 : #(insert r (X \ insert r Used)) ≤ #(X \ insert r Used) + 1 := card_insert_le _ _
      rw [hcard_ins] at hX_ne
      omega
    obtain ⟨k', P', hk'_ev, hk'2, hk'_ub, hP', hP'0, hP'last, hR'_sub, hP'_sub, hP'_disj⟩ :=
      ih hR'X hUsed' hX_ne'
        (fun x₁ hx₁ x₂ hx₂ ↦ by
          rw [card_insert_of_notMem hr_not_Used]
          have h := hXY_pair x₁ hx₁ x₂ hx₂
          rw [hcard_ins] at h; omega)
    have hr_not_P' : r ∉ univ.image P' :=
      fun h ↦ disjoint_left.mp hP'_disj h (mem_insert_self r Used)
    have hcard_P' : #(univ.image P') ≤ 2 * #R' + 3 := by
      rw [card_image_of_injective univ hP'.injective, card_univ, Fintype.card_fin]; omega
    let U₁ := univ.image P' ∪ insert r Used
    have hU₁_card : #U₁ ≤ 2 * #R' + #Used + 4 := by
      change #(univ.image P' ∪ insert r Used) ≤ 2 * #R' + #Used + 4
      have h1 := card_union_le (univ.image P') (insert r Used)
      rw [card_insert_of_notMem hr_not_Used] at h1
      omega
    let x_end := P' (Fin.last k')
    have hy_ne : ((outNeighborsIn D x_end Y ∩ outNeighborsIn D r Y) \ U₁).Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D x_end Y ∩ outNeighborsIn D r Y) ≤
          #((outNeighborsIn D x_end Y ∩ outNeighborsIn D r Y) \ U₁) + #U₁ :=
        card_le_card_sdiff_add_card
      have h2 := hXY_pair x_end hP'last r hrX
      rw [hcard_ins] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hy
    obtain ⟨⟨⟨hyY, hxend_y⟩, ⟨_, hr_y⟩⟩, hy_notU₁⟩ := hy
    have hP1 : IsAltPath D (k' + 1) (appendVertex P' y) :=
      hP'.append_out_of_even hk'_ev
        (fun j h ↦ hy_notU₁ (mem_union_left _ (h ▸ mem_image_of_mem P' (mem_univ j)))) hxend_y
    have hP2 : IsAltPath D (k' + 2) (appendVertex (appendVertex P' y) r) :=
      hP1.append_in_of_odd hk'_ev.add_one
        (fun j h ↦ by
          have hm : appendVertex P' y j ∈ univ.image (appendVertex P' y) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hm
          rcases hm with hmy | hm'
          · exact disjoint_left.mp hXY hrX ((h.symm.trans hmy) ▸ hyY)
          · exact hr_not_P' (h ▸ hm'))
        (by simpa using hr_y)
    have hQ2_img : univ.image (appendVertex (appendVertex P' y) r) =
        insert r (insert y (univ.image P')) := by
      rw [image_appendVertex, image_appendVertex]
    refine ⟨k' + 2, _, ⟨hk'_ev.choose + 1, by have := hk'_ev.choose_spec; omega⟩,
      by omega, by rw [hcard_ins]; omega, hP2, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hP'0]
    · simp [hrX]
    · simp only [hQ2_img]
      intro z hz
      rw [mem_insert, mem_insert]
      rcases mem_insert.mp hz with rfl | hz'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hR'_sub hz'))
    · simp only [hQ2_img]
      intro z hz
      rw [mem_insert, mem_insert] at hz
      rcases hz with rfl | rfl | hz'
      · exact mem_union_left _ hrX
      · exact mem_union_right _ hyY
      · exact hP'_sub hz'
    · simp only [hQ2_img]
      rw [disjoint_insert_left, disjoint_insert_left]
      exact ⟨hr_not_Used, fun h ↦ hy_notU₁ (mem_union_right _ (mem_insert_of_mem h)),
        disjoint_of_subset_right (subset_insert r Used) hP'_disj⟩

end ChainBuilders

end Papers.arxiv_2511_11302
