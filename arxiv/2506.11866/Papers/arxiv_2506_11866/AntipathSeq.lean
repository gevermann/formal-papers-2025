module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.Antipath

import Mathlib.Tactic.FinCases

/-!
# Concrete Antipath Embeddings (`AntipathSeq`) and Rotation Operations

This module defines concrete injective antipath embeddings `AntipathSeq G m` (starting with
`G.Adj (v 0) (v 1)`), bridges them with `(Digraph.antipath true m).Copy G`, establishes one-step
endpoint extensions, and constructs the prefix/suffix reversal operations used in Lemma 8, Lemma 9,
Claim 11, and Lemma 10 of `arXiv:2506.11866`:

1. **`AntipathSeq` core API**: `toCopy`, `ofCopyTrue`, `ofCopyFalseReverse`, `reverseSeqOfOdd`,
   `reverseSeqOfEven`, and `exists_antipathSeq_of_containsSome_odd`.
2. **Endpoint extensions**: `containsSome_succ_of_adj_last`, `containsSome_succ_of_adj_zero`, and
   `containsSome_one_of_isOriented_ne_bot`.
3. **Prefix and suffix flip operations**: `prefixFlipEven`, `suffixFlipEven` for even lengths
   `2 * t`, and `prefixFlipOdd`, `suffixFlipOdd` for odd lengths `2 * s + 1`.

## Main declarations

- `Papers.arxiv_2506_11866.AntipathSeq`
- `Papers.arxiv_2506_11866.AntipathSeq.toCopy`
- `Papers.arxiv_2506_11866.AntipathSeq.ofCopyTrue`
- `Papers.arxiv_2506_11866.AntipathSeq.ofCopyFalseReverse`
- `Papers.arxiv_2506_11866.AntipathSeq.reverseSeqOfOdd`
- `Papers.arxiv_2506_11866.AntipathSeq.reverseSeqOfEven`
- `Papers.arxiv_2506_11866.exists_antipathSeq_of_containsSome_odd`
- `Papers.arxiv_2506_11866.AntipathSeq.containsSome_succ_of_adj_last`
- `Papers.arxiv_2506_11866.AntipathSeq.containsSome_succ_of_adj_zero`
- `Papers.arxiv_2506_11866.containsSome_one_of_isOriented_ne_bot`
- `Papers.arxiv_2506_11866.AntipathSeq.prefixFlipEven`
- `Papers.arxiv_2506_11866.AntipathSeq.suffixFlipEven`
- `Papers.arxiv_2506_11866.AntipathSeq.prefixFlipOdd`
- `Papers.arxiv_2506_11866.AntipathSeq.suffixFlipOdd`

## Source correspondence

- `new_main.tex`:
  - Section 2, Lemma 8, Lemma 9, and Lemma 10
    (`\label{lem:Fsize}`, lines 137–140): `AntipathSeq`, `prefixFlipEven`, `suffixFlipEven`,
    `prefixFlipOdd`, `suffixFlipOdd`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section AntipathSeqAPI

/-- A concrete antipath of length `m` in `G` starting with `G.Adj (v 0) (v 1)` (even-to-odd
arcs go forward `v (2i) → v (2i + 1)`, and odd-to-even arcs go backward
`v (2i + 2) → v (2i + 1)`). -/
structure AntipathSeq {V : Type*} (G : Digraph V) (m : ℕ) where
  /-- The underlying vertex sequence `Fin (m + 1) → V` along the antipath. -/
  toFun : Fin (m + 1) → V
  /-- Vertex injectivity of the antipath embedding. -/
  inj : Injective toFun
  /-- Alternating arc directions along the sequence. -/
  adj_step : ∀ i : Fin m,
    if i.val % 2 = 0 then G.Adj (toFun i.castSucc) (toFun i.succ)
    else G.Adj (toFun i.succ) (toFun i.castSucc)

attribute [coe] AntipathSeq.toFun

/-- Coercion of an `AntipathSeq G m` to its underlying vertex map `Fin (m + 1) → V`. -/
instance instCoeFunAntipathSeq {V : Type*} {G : Digraph V} {m : ℕ} :
    CoeFun (AntipathSeq G m) (fun _ ↦ Fin (m + 1) → V) :=
  ⟨AntipathSeq.toFun⟩

@[simp] theorem AntipathSeq.coe_mk {V : Type*} {G : Digraph V} {m : ℕ} (f : Fin (m + 1) → V)
    (hinj : Injective f)
    (hadj : ∀ i : Fin m, if i.val % 2 = 0 then G.Adj (f i.castSucc) (f i.succ)
      else G.Adj (f i.succ) (f i.castSucc))
    (i : Fin (m + 1)) :
    (AntipathSeq.mk f hinj hadj : Fin (m + 1) → V) i = f i := rfl

/-- Every `AntipathSeq G m` induces a `Copy` of `antipath true m` in `G`. -/
@[expose] def AntipathSeq.toCopy {V : Type*} {G : Digraph V} {m : ℕ} (A : AntipathSeq G m) :
    (antipath true m).Copy G where
  toHom :=
    { toFun := A.toFun
      map_rel' {i j} hij := by
        rw [antipath_def, Digraph.orientedPath_adj] at hij
        rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
        · have hadj := A.adj_step ⟨i.val, hi⟩
          have hev : (⟨i.val, hi⟩ : Fin m).val % 2 = 0 := by
            simpa [antipathDirs_apply] using hd
          simp only [hev, ↓reduceIte] at hadj
          have hcast : (⟨i.val, hi⟩ : Fin m).castSucc = i := by ext; rfl
          have hsucc : (⟨i.val, hi⟩ : Fin m).succ = j := by ext; exact h1.symm
          rwa [hcast, hsucc] at hadj
        · have hadj := A.adj_step ⟨j.val, hj⟩
          have hodd : ¬ (⟨j.val, hj⟩ : Fin m).val % 2 = 0 := by
            intro hev
            simp [antipathDirs_apply, hev] at hd
          simp only [hodd, ↓reduceIte] at hadj
          have hcast : (⟨j.val, hj⟩ : Fin m).castSucc = j := by ext; rfl
          have hsucc : (⟨j.val, hj⟩ : Fin m).succ = i := by ext; exact h1.symm
          rwa [hcast, hsucc] at hadj }
  injective' := A.inj

@[simp] theorem AntipathSeq.toCopy_apply {V : Type*} {G : Digraph V} {m : ℕ}
    (A : AntipathSeq G m) (i : Fin (m + 1)) :
    A.toCopy i = A i := rfl

/-- Every `(antipath true m).Copy G` gives an `AntipathSeq G m`. -/
@[expose] def AntipathSeq.ofCopyTrue {V : Type*} {G : Digraph V} {m : ℕ}
    (f : (antipath true m).Copy G) : AntipathSeq G m where
  toFun := f
  inj := f.injective
  adj_step i := by
    by_cases hev : i.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      apply f.map_adj
      rw [antipath_def, Digraph.orientedPath_adj]
      exact .inl ⟨i.isLt, rfl, by simp [antipathDirs_apply, hev]⟩
    · simp only [hev, ↓reduceIte]
      apply f.map_adj
      rw [antipath_def, Digraph.orientedPath_adj]
      exact .inr ⟨i.isLt, rfl, by simp [antipathDirs_apply, hev]⟩

@[simp] theorem AntipathSeq.ofCopyTrue_apply {V : Type*} {G : Digraph V} {m : ℕ}
    (f : (antipath true m).Copy G) (i : Fin (m + 1)) :
    AntipathSeq.ofCopyTrue f i = f i := rfl

/-- Every `(antipath false m).Copy G` gives an `AntipathSeq G.reverse m`. -/
@[expose] def AntipathSeq.ofCopyFalseReverse {V : Type*} {G : Digraph V} {m : ℕ}
    (f : (antipath false m).Copy G) : AntipathSeq G.reverse m where
  toFun := f
  inj := f.injective
  adj_step i := by
    by_cases hev : i.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      change G.Adj (f i.succ) (f i.castSucc)
      apply f.map_adj
      rw [antipath_def, Digraph.orientedPath_adj]
      exact .inr ⟨i.isLt, rfl, by simp [antipathDirs_apply, hev]⟩
    · simp only [hev, ↓reduceIte]
      change G.Adj (f i.castSucc) (f i.succ)
      apply f.map_adj
      rw [antipath_def, Digraph.orientedPath_adj]
      exact .inl ⟨i.isLt, rfl, by simp [antipathDirs_apply, hev]⟩

@[simp] theorem AntipathSeq.ofCopyFalseReverse_apply {V : Type*} {G : Digraph V} {m : ℕ}
    (f : (antipath false m).Copy G) (i : Fin (m + 1)) :
    AntipathSeq.ofCopyFalseReverse f i = f i := rfl

/-- Reversing the vertex order of an odd-length `AntipathSeq G m` gives an `AntipathSeq` in
`G.reverse`. -/
@[expose] def AntipathSeq.reverseSeqOfOdd {V : Type*} {G : Digraph V} {m : ℕ} (hm : Odd m)
    (A : AntipathSeq G m) : AntipathSeq G.reverse m where
  toFun i := A i.rev
  inj := A.inj.comp Fin.rev_injective
  adj_step i := by
    have hir : i.rev.val < m := by
      rw [Fin.val_rev]; have := i.isLt; omega
    have hstep := A.adj_step ⟨i.rev.val, hir⟩
    have hcast : (⟨i.rev.val, hir⟩ : Fin m).castSucc = i.succ.rev := by
      ext; simp [Fin.val_rev]
    have hsucc : (⟨i.rev.val, hir⟩ : Fin m).succ = i.castSucc.rev := by
      ext; simp [Fin.val_rev]; omega
    rw [hcast, hsucc] at hstep
    obtain ⟨t, rfl⟩ := hm
    have hi_rev : i.rev.val = 2 * t - i.val := by
      rw [Fin.val_rev]; omega
    have hpar : (2 * t - i.val) % 2 = i.val % 2 := by have := i.isLt; omega
    by_cases hev : i.val % 2 = 0
    · have hrev_ev : (⟨i.rev.val, hir⟩ : Fin (2 * t + 1)).val % 2 = 0 := by
        change i.rev.val % 2 = 0
        rw [hi_rev, hpar, hev]
      simp only [hev, ↓reduceIte]
      simp only [hrev_ev, ↓reduceIte] at hstep
      exact hstep
    · have hrev_odd : ¬ (⟨i.rev.val, hir⟩ : Fin (2 * t + 1)).val % 2 = 0 := by
        change ¬ i.rev.val % 2 = 0
        rw [hi_rev, hpar]
        exact hev
      simp only [hev, ↓reduceIte]
      simp only [hrev_odd, ↓reduceIte] at hstep
      exact hstep

@[simp] theorem AntipathSeq.reverseSeqOfOdd_apply {V : Type*} {G : Digraph V} {m : ℕ}
    (hm : Odd m) (A : AntipathSeq G m) (i : Fin (m + 1)) :
    A.reverseSeqOfOdd hm i = A i.rev := rfl

@[simp] theorem AntipathSeq.range_reverseSeqOfOdd {V : Type*} {G : Digraph V} {m : ℕ}
    (hm : Odd m) (A : AntipathSeq G m) :
    Set.range (A.reverseSeqOfOdd hm) = Set.range A := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.rev, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.rev, by simp⟩

/-- Reversing the vertex order of an even-length `AntipathSeq G m` gives an `AntipathSeq` in
`G`. -/
@[expose] def AntipathSeq.reverseSeqOfEven {V : Type*} {G : Digraph V} {m : ℕ} (hm : Even m)
    (A : AntipathSeq G m) : AntipathSeq G m where
  toFun i := A i.rev
  inj := A.inj.comp Fin.rev_injective
  adj_step i := by
    have hir : i.rev.val < m := by
      rw [Fin.val_rev]; have := i.isLt; omega
    have hstep := A.adj_step ⟨i.rev.val, hir⟩
    have hcast : (⟨i.rev.val, hir⟩ : Fin m).castSucc = i.succ.rev := by
      ext; simp [Fin.val_rev]
    have hsucc : (⟨i.rev.val, hir⟩ : Fin m).succ = i.castSucc.rev := by
      ext; simp [Fin.val_rev]; omega
    rw [hcast, hsucc] at hstep
    obtain ⟨t, rfl⟩ := hm
    have hi_rev : i.rev.val = t + t - 1 - i.val := by
      rw [Fin.val_rev]; omega
    have hpar : (t + t - 1 - i.val) % 2 = 1 - i.val % 2 := by have := i.isLt; omega
    by_cases hev : i.val % 2 = 0
    · have hrev_odd : ¬ (⟨i.rev.val, hir⟩ : Fin (t + t)).val % 2 = 0 := by
        change ¬ i.rev.val % 2 = 0
        rw [hi_rev, hpar, hev]
        omega
      simp only [hev, ↓reduceIte]
      simp only [hrev_odd, ↓reduceIte] at hstep
      exact hstep
    · have hrev_ev : (⟨i.rev.val, hir⟩ : Fin (t + t)).val % 2 = 0 := by
        change i.rev.val % 2 = 0
        rw [hi_rev, hpar]
        omega
      simp only [hev, ↓reduceIte]
      simp only [hrev_ev, ↓reduceIte] at hstep
      exact hstep

@[simp] theorem AntipathSeq.reverseSeqOfEven_apply {V : Type*} {G : Digraph V} {m : ℕ}
    (hm : Even m) (A : AntipathSeq G m) (i : Fin (m + 1)) :
    A.reverseSeqOfEven hm i = A i.rev := rfl

@[simp] theorem AntipathSeq.range_reverseSeqOfEven {V : Type*} {G : Digraph V} {m : ℕ}
    (hm : Even m) (A : AntipathSeq G m) :
    Set.range (A.reverseSeqOfEven hm) = Set.range A := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.rev, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.rev, by simp⟩

/-- If `G` contains some antipath of odd length `m`, then `G` admits an `AntipathSeq G m`
(reversing the vertex order of `antipath false m` if needed). -/
theorem exists_antipathSeq_of_containsSome_odd {V : Type*} {G : Digraph V} {m : ℕ} (hm : Odd m)
    (h : ContainsSomeAntipathOfLength G m) : Nonempty (AntipathSeq G m) := by
  obtain ⟨b, ⟨f⟩⟩ := h
  cases b
  · obtain ⟨φ⟩ := antipath_true_iso_antipath_false_of_odd hm
    exact ⟨AntipathSeq.ofCopyTrue (f.comp ⟨φ.toRelEmbedding.toRelHom, φ.injective⟩)⟩
  · exact ⟨AntipathSeq.ofCopyTrue f⟩

/-- Extending `A : AntipathSeq G m` by one arc at the end (`A m → w` when `Even m`, or
`w → A m` when `Odd m`) for `w ∉ range A` yields an antipath of length `m + 1`. -/
theorem AntipathSeq.containsSome_succ_of_adj_last {V : Type*} {G : Digraph V} {m : ℕ}
    (A : AntipathSeq G m) {w : V} (hw : w ∉ Set.range A)
    (hadj : if Even m then G.Adj (A ⟨m, Nat.lt_succ_self m⟩) w
      else G.Adj w (A ⟨m, Nat.lt_succ_self m⟩)) :
    ContainsSomeAntipathOfLength G (m + 1) := by
  let B : AntipathSeq G (m + 1) :=
    { toFun := fun i ↦ if hi : i.val < m + 1 then A ⟨i.val, hi⟩ else w
      inj := fun i j hij ↦ by
        by_cases hi : i.val < m + 1 <;> by_cases hj : j.val < m + 1
        · simp only [hi, hj, ↓reduceDIte] at hij
          have heq := congrArg Fin.val (A.inj hij)
          ext; exact heq
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact absurd ⟨_, hij⟩ hw
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact absurd ⟨_, hij.symm⟩ hw
        · have hi' : i.val = m + 1 := by have := i.isLt; omega
          have hj' : j.val = m + 1 := by have := j.isLt; omega
          ext; omega
      adj_step := fun i ↦ by
        by_cases him : i.val < m
        · have h1 : i.castSucc.val < m + 1 := by simp; omega
          have h2 : i.succ.val < m + 1 := by simp; omega
          simp only [h1, h2, ↓reduceDIte]
          have hstep := A.adj_step ⟨i.val, him⟩
          have hc : (⟨i.val, him⟩ : Fin m).castSucc = ⟨i.castSucc.val, h1⟩ := by ext; rfl
          have hs : (⟨i.val, him⟩ : Fin m).succ = ⟨i.succ.val, h2⟩ := by ext; rfl
          rw [hc, hs] at hstep
          exact hstep
        · have him_eq : i.val = m := by have := i.isLt; omega
          have h1 : i.castSucc.val < m + 1 := by simp; omega
          have h2 : ¬ i.succ.val < m + 1 := by simp; omega
          simp only [h1, h2, ↓reduceDIte]
          have hc : (⟨i.castSucc.val, h1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
            ext; simp [him_eq]
          rw [hc]
          by_cases hev : i.val % 2 = 0
          · have hm_even : Even m := Nat.even_iff.mpr (him_eq ▸ hev)
            simp only [hev, ↓reduceIte]
            simpa [hm_even] using hadj
          · have hm_odd : ¬ Even m := by rw [Nat.even_iff, ← him_eq]; exact hev
            simp only [hev, ↓reduceIte]
            simpa [hm_odd] using hadj }
  exact ⟨true, ⟨B.toCopy⟩⟩

/-- Extending `A : AntipathSeq G m` by one arc `A 0 → w` at the start (`w ∉ range A`) yields an
antipath of length `m + 1`. -/
theorem AntipathSeq.containsSome_succ_of_adj_zero {V : Type*} {G : Digraph V} {m : ℕ}
    (A : AntipathSeq G m) {w : V} (hw : w ∉ Set.range A) (hadj : G.Adj (A 0) w) :
    ContainsSomeAntipathOfLength G (m + 1) := by
  let gFun : Fin (m + 2) → V := fun i ↦
    if hi : i.val = 0 then w else A ⟨i.val - 1, by have := i.isLt; omega⟩
  let f : (antipath false (m + 1)).Copy G :=
    { toHom :=
        { toFun := gFun
          map_rel' := fun {i j} hij ↦ by
            rw [antipath_def, Digraph.orientedPath_adj] at hij
            rcases hij with ⟨hi, h1, hd⟩ | ⟨hj, h1, hd⟩
            · have hi0 : i.val ≠ 0 := by
                intro h0
                simp [antipathDirs_apply, h0] at hd
              have hj0 : j.val ≠ 0 := by omega
              simp only [gFun, hi0, hj0, ↓reduceDIte]
              have hi_pred : i.val - 1 < m := by omega
              have hstep := A.adj_step ⟨i.val - 1, hi_pred⟩
              have hpar : (i.val - 1) % 2 = 0 := by
                have hodd : i.val % 2 ≠ 0 := by
                  intro hev; simp [antipathDirs_apply, hev] at hd
                omega
              simp only [hpar, ↓reduceIte] at hstep
              have hc : (⟨i.val - 1, hi_pred⟩ : Fin m).castSucc =
                  ⟨i.val - 1, by have := i.isLt; omega⟩ := by ext; rfl
              have hs : (⟨i.val - 1, hi_pred⟩ : Fin m).succ =
                  ⟨j.val - 1, by have := j.isLt; omega⟩ := by ext; dsimp; omega
              rwa [hc, hs] at hstep
            · by_cases hj0 : j.val = 0
              · have hi0 : i.val ≠ 0 := by omega
                simp only [gFun, hi0, hj0, ↓reduceDIte]
                have hi1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (m + 1)) = 0 := by
                  ext; dsimp; omega
                rw [hi1]
                exact hadj
              · have hi0 : i.val ≠ 0 := by omega
                simp only [gFun, hi0, hj0, ↓reduceDIte]
                have hj_pred : j.val - 1 < m := by omega
                have hstep := A.adj_step ⟨j.val - 1, hj_pred⟩
                have hpar : ¬ (j.val - 1) % 2 = 0 := by
                  have hev : j.val % 2 = 0 := by
                    by_contra hodd
                    simp [antipathDirs_apply, hodd] at hd
                  omega
                simp only [hpar, ↓reduceIte] at hstep
                have hc : (⟨j.val - 1, hj_pred⟩ : Fin m).castSucc =
                    ⟨j.val - 1, by have := j.isLt; omega⟩ := by ext; rfl
                have hs : (⟨j.val - 1, hj_pred⟩ : Fin m).succ =
                    ⟨i.val - 1, by have := i.isLt; omega⟩ := by ext; dsimp; omega
                rwa [hc, hs] at hstep }
      injective' := fun i j hij ↦ by
        change gFun i = gFun j at hij
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · ext; omega
        · simp only [gFun, hi, hj, ↓reduceDIte] at hij
          exact absurd ⟨_, hij.symm⟩ hw
        · simp only [gFun, hi, hj, ↓reduceDIte] at hij
          exact absurd ⟨_, hij⟩ hw
        · simp only [gFun, hi, hj, ↓reduceDIte] at hij
          have heq := congrArg Fin.val (A.inj hij)
          dsimp only at heq
          ext; omega }
  exact ⟨false, ⟨f⟩⟩

/-- Every nonempty oriented digraph (`G.IsOriented`, `G ≠ ⊥`) contains an antipath of length `1`. -/
theorem containsSome_one_of_isOriented_ne_bot {V : Type*} {G : Digraph V} (hG : G.IsOriented)
    (hne : G ≠ ⊥) : ContainsSomeAntipathOfLength G 1 := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    apply hne
    ext u v
    exact ⟨fun h ↦ absurd h (hnone u v), False.elim⟩
  obtain ⟨u, v, huv⟩ := hex
  have huv_ne : u ≠ v := fun heq ↦ hG.isLoopless u (heq ▸ huv)
  let A : AntipathSeq G 1 :=
    { toFun := fun i ↦ if i.val = 0 then u else v
      inj := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [huv_ne.symm]
      adj_step := fun i ↦ by
        fin_cases i
        simpa using huv }
  exact ⟨true, ⟨A.toCopy⟩⟩

end AntipathSeqAPI

section Flips

/-- Prefix reversal of an even-length antipath `A : AntipathSeq H (2 * t)`: given
`H.Adj (A 0) (A ⟨2 * j.val + 1, _⟩)`, returns `B : AntipathSeq H (2 * t)` with
`Set.range B = Set.range A`, `B 0 = A ⟨2 * j.val, _⟩`, and `B ⟨2 * t, _⟩ = A ⟨2 * t, _⟩`. -/
def AntipathSeq.prefixFlipEven {V : Type*} {H : Digraph V} {t : ℕ}
    (A : AntipathSeq H (2 * t)) (j : Fin t)
    (hadj : H.Adj (A 0) (A ⟨2 * j.val + 1, by omega⟩)) :
    {B : AntipathSeq H (2 * t) // Set.range B = Set.range A ∧
      B 0 = A ⟨2 * j.val, by omega⟩ ∧ B ⟨2 * t, by omega⟩ = A ⟨2 * t, by omega⟩} := by
  let idx : Fin (2 * t + 1) → Fin (2 * t + 1) := fun r ↦
    if hr : r.val ≤ 2 * j.val then ⟨2 * j.val - r.val, by omega⟩ else r
  have hidx_bij : Bijective idx := by
    refine (Fintype.bijective_iff_injective_and_card idx).mpr ⟨fun r₁ r₂ hr ↦ ?_, rfl⟩
    dsimp only [idx] at hr
    by_cases h1 : r₁.val ≤ 2 * j.val <;> by_cases h2 : r₂.val ≤ 2 * j.val
    · simp only [h1, h2, ↓reduceDIte] at hr
      have := congrArg Fin.val hr; dsimp at this; ext; omega
    · simp only [h1, h2, ↓reduceDIte] at hr
      have := congrArg Fin.val hr; dsimp at this; omega
    · simp only [h1, h2, ↓reduceDIte] at hr
      have := congrArg Fin.val hr; dsimp at this; omega
    · simp only [h1, h2, ↓reduceDIte] at hr; exact hr
  let B : AntipathSeq H (2 * t) :=
    { toFun := fun r ↦ A (idx r)
      inj := A.inj.comp hidx_bij.injective
      adj_step := fun r ↦ by
        by_cases hr_lt : r.val < 2 * j.val
        · have h1 : r.castSucc.val ≤ 2 * j.val := by simp; omega
          have h2 : r.succ.val ≤ 2 * j.val := by simp; omega
          dsimp only [idx]
          simp only [h1, h2, ↓reduceDIte]
          have hlt : 2 * j.val - r.val - 1 < 2 * t := by omega
          have hstep := A.adj_step ⟨2 * j.val - r.val - 1, hlt⟩
          have hc : (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * t)).castSucc =
              ⟨2 * j.val - r.succ.val, by omega⟩ := by ext; simp; omega
          have hs : (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * t)).succ =
              ⟨2 * j.val - r.castSucc.val, by omega⟩ := by ext; simp; omega
          rw [hc, hs] at hstep
          by_cases hev : r.val % 2 = 0
          · have hodd : ¬ (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * t)).val % 2 = 0 := by
              change ¬ (2 * j.val - r.val - 1) % 2 = 0; omega
            simp only [hev, ↓reduceIte]
            simp only [hodd, ↓reduceIte] at hstep
            exact hstep
          · have hev' : (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * t)).val % 2 = 0 := by
              change (2 * j.val - r.val - 1) % 2 = 0; omega
            simp only [hev, ↓reduceIte]
            simp only [hev', ↓reduceIte] at hstep
            exact hstep
        · by_cases hr_eq : r.val = 2 * j.val
          · have h1 : r.castSucc.val ≤ 2 * j.val := by simp; omega
            have h2 : ¬ r.succ.val ≤ 2 * j.val := by simp; omega
            have hev : r.val % 2 = 0 := by omega
            simp only [hev, ↓reduceIte]
            dsimp only [idx]
            simp only [h1, h2, ↓reduceDIte]
            have hc : (⟨2 * j.val - r.castSucc.val, by omega⟩ : Fin (2 * t + 1)) = 0 := by
              ext; simp [hr_eq]
            have hs : r.succ = ⟨2 * j.val + 1, by omega⟩ := by ext; simp [hr_eq]
            rw [hc, hs]
            exact hadj
          · have h1 : ¬ r.castSucc.val ≤ 2 * j.val := by simp; omega
            have h2 : ¬ r.succ.val ≤ 2 * j.val := by simp; omega
            dsimp only [idx]
            simp only [h1, h2, ↓reduceDIte]
            exact A.adj_step r }
  refine ⟨B, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨idx r, rfl⟩
    · rintro ⟨x, rfl⟩; obtain ⟨r, hr⟩ := hidx_bij.surjective x; exact ⟨r, congrArg A hr⟩
  · change A (idx 0) = A ⟨2 * j.val, by omega⟩
    dsimp only [idx]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  · change A (idx ⟨2 * t, by omega⟩) = A ⟨2 * t, by omega⟩
    have hgt : ¬ (2 * t ≤ 2 * j.val) := by have := j.isLt; omega
    dsimp only [idx]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hgt)]

/-- Suffix reversal of an even-length antipath `A : AntipathSeq H (2 * t)`: given
`H.Adj (A ⟨2 * t, _⟩) (A ⟨2 * j.val + 1, _⟩)` (`j.val + 1 < t`), returns `C : AntipathSeq H (2 * t)`
with `Set.range C = Set.range A`, `C 0 = A 0`, and `C ⟨2 * t, _⟩ = A ⟨2 * j.val + 2, _⟩`. -/
def AntipathSeq.suffixFlipEven {V : Type*} {H : Digraph V} {t : ℕ}
    (A : AntipathSeq H (2 * t)) (j : Fin t) (hj : j.val + 1 < t)
    (hadj : H.Adj (A ⟨2 * t, by omega⟩) (A ⟨2 * j.val + 1, by omega⟩)) :
    {C : AntipathSeq H (2 * t) // Set.range C = Set.range A ∧
      C 0 = A 0 ∧ C ⟨2 * t, by omega⟩ = A ⟨2 * j.val + 2, by omega⟩} := by
  have heven : Even (2 * t) := ⟨t, by ring⟩
  let Arev := A.reverseSeqOfEven heven
  let j' : Fin t := ⟨t - 1 - j.val, by omega⟩
  have hrev0 : Arev 0 = A ⟨2 * t, by omega⟩ := by
    change A (0 : Fin (2 * t + 1)).rev = A ⟨2 * t, by omega⟩
    rfl
  have hrev_odd : Arev ⟨2 * j'.val + 1, by omega⟩ = A ⟨2 * j.val + 1, by omega⟩ := by
    change A (⟨2 * j'.val + 1, by omega⟩ : Fin (2 * t + 1)).rev = A ⟨2 * j.val + 1, by omega⟩
    congr 1; ext; simp [j']; omega
  have hadj' : H.Adj (Arev 0) (Arev ⟨2 * j'.val + 1, by omega⟩) := by
    rw [hrev0, hrev_odd]; exact hadj
  obtain ⟨B, hrange, hB0, hBlast⟩ := Arev.prefixFlipEven j' hadj'
  let C := B.reverseSeqOfEven heven
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [AntipathSeq.range_reverseSeqOfEven, hrange, AntipathSeq.range_reverseSeqOfEven]
  · change B (0 : Fin (2 * t + 1)).rev = A 0
    have h0rev : (0 : Fin (2 * t + 1)).rev = ⟨2 * t, by omega⟩ := by ext; simp
    rw [h0rev, hBlast]
    change A (⟨2 * t, by omega⟩ : Fin (2 * t + 1)).rev = A 0
    congr 1; ext; simp
  · change B (⟨2 * t, by omega⟩ : Fin (2 * t + 1)).rev = A ⟨2 * j.val + 2, by omega⟩
    have hlast_rev : (⟨2 * t, by omega⟩ : Fin (2 * t + 1)).rev = 0 := by
      ext; simp [Fin.val_rev]
    rw [hlast_rev, hB0]
    change A (⟨2 * j'.val, by omega⟩ : Fin (2 * t + 1)).rev = A ⟨2 * j.val + 2, by omega⟩
    congr 1; ext; simp [Fin.val_rev, j']; omega

/-- Prefix reversal of an odd-length antipath `A : AntipathSeq G (2 * s + 1)`: given `1 ≤ j.val`
and `G.Adj (A 0) (A ⟨2 * j.val + 1, _⟩)`, constructs `B : AntipathSeq G (2 * s + 1)` on the same
vertex set preserving vertex index parities, with `B 0 = A ⟨2 * j.val, _⟩`,
`B ⟨1, _⟩ = A ⟨2 * j.val - 1, _⟩`, and `B ⟨2 * s + 1, _⟩ = A ⟨2 * s + 1, _⟩`. -/
def AntipathSeq.prefixFlipOdd {V : Type*} {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) (j : Fin (s + 1)) (hj : 1 ≤ j.val)
    (hadj : G.Adj (A 0) (A ⟨2 * j.val + 1, by omega⟩)) :
    {B : AntipathSeq G (2 * s + 1) // Set.range B = Set.range A ∧
      (∀ r : Fin (2 * s + 2), ∃ q : Fin (2 * s + 2), q.val % 2 = r.val % 2 ∧ B r = A q) ∧
      B 0 = A ⟨2 * j.val, by omega⟩ ∧
      B ⟨1, by omega⟩ = A ⟨2 * j.val - 1, by omega⟩ ∧
      B ⟨2 * s + 1, by omega⟩ = A ⟨2 * s + 1, by omega⟩} := by
  let idx : Fin (2 * s + 2) → Fin (2 * s + 2) := fun r ↦
    if hr : r.val ≤ 2 * j.val then ⟨2 * j.val - r.val, by omega⟩ else r
  have hidx_bij : Bijective idx := by
    refine (Fintype.bijective_iff_injective_and_card idx).mpr ⟨fun r₁ r₂ hr ↦ ?_, rfl⟩
    dsimp only [idx] at hr
    by_cases h1 : r₁.val ≤ 2 * j.val <;> by_cases h2 : r₂.val ≤ 2 * j.val
    · simp only [h1, h2, ↓reduceDIte] at hr
      have := congrArg Fin.val hr; dsimp at this; ext; omega
    · simp only [h1, h2, ↓reduceDIte] at hr
      have := congrArg Fin.val hr; dsimp at this; omega
    · simp only [h1, h2, ↓reduceDIte] at hr
      have := congrArg Fin.val hr; dsimp at this; omega
    · simp only [h1, h2, ↓reduceDIte] at hr; exact hr
  let B : AntipathSeq G (2 * s + 1) :=
    { toFun := fun r ↦ A (idx r)
      inj := A.inj.comp hidx_bij.injective
      adj_step := fun r ↦ by
        by_cases hr_lt : r.val < 2 * j.val
        · have h1 : r.castSucc.val ≤ 2 * j.val := by simp; omega
          have h2 : r.succ.val ≤ 2 * j.val := by simp; omega
          dsimp only [idx]
          simp only [h1, h2, ↓reduceDIte]
          have hlt : 2 * j.val - r.val - 1 < 2 * s + 1 := by omega
          have hstep := A.adj_step ⟨2 * j.val - r.val - 1, hlt⟩
          have hc : (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * s + 1)).castSucc =
              ⟨2 * j.val - r.succ.val, by omega⟩ := by ext; simp; omega
          have hs : (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * s + 1)).succ =
              ⟨2 * j.val - r.castSucc.val, by omega⟩ := by ext; simp; omega
          rw [hc, hs] at hstep
          by_cases hev : r.val % 2 = 0
          · have hodd : ¬ (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * s + 1)).val % 2 = 0 := by
              change ¬ (2 * j.val - r.val - 1) % 2 = 0; omega
            simp only [hev, ↓reduceIte]
            simp only [hodd, ↓reduceIte] at hstep
            exact hstep
          · have hev' : (⟨2 * j.val - r.val - 1, hlt⟩ : Fin (2 * s + 1)).val % 2 = 0 := by
              change (2 * j.val - r.val - 1) % 2 = 0; omega
            simp only [hev, ↓reduceIte]
            simp only [hev', ↓reduceIte] at hstep
            exact hstep
        · by_cases hr_eq : r.val = 2 * j.val
          · have h1 : r.castSucc.val ≤ 2 * j.val := by simp; omega
            have h2 : ¬ r.succ.val ≤ 2 * j.val := by simp; omega
            have hev : r.val % 2 = 0 := by omega
            simp only [hev, ↓reduceIte]
            dsimp only [idx]
            simp only [h1, h2, ↓reduceDIte]
            have hc : (⟨2 * j.val - r.castSucc.val, by omega⟩ : Fin (2 * s + 2)) = 0 := by
              ext; simp [hr_eq]
            have hs : r.succ = ⟨2 * j.val + 1, by omega⟩ := by ext; simp [hr_eq]
            rw [hc, hs]
            exact hadj
          · have h1 : ¬ r.castSucc.val ≤ 2 * j.val := by simp; omega
            have h2 : ¬ r.succ.val ≤ 2 * j.val := by simp; omega
            dsimp only [idx]
            simp only [h1, h2, ↓reduceDIte]
            exact A.adj_step r }
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨idx r, rfl⟩
    · rintro ⟨x, rfl⟩; obtain ⟨r, hr⟩ := hidx_bij.surjective x; exact ⟨r, congrArg A hr⟩
  · intro r
    refine ⟨idx r, ?_, rfl⟩
    dsimp only [idx]
    split_ifs
    · change (2 * j.val - r.val) % 2 = r.val % 2; omega
    · rfl
  · change A (idx 0) = A ⟨2 * j.val, by omega⟩
    dsimp only [idx]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  · change A (idx ⟨1, by omega⟩) = A ⟨2 * j.val - 1, by omega⟩
    have h1j : 1 ≤ 2 * j.val := by omega
    dsimp only [idx]
    simp only [h1j, ↓reduceDIte]
  · change A (idx ⟨2 * s + 1, by omega⟩) = A ⟨2 * s + 1, by omega⟩
    have hgt : ¬ (2 * s + 1 ≤ 2 * j.val) := by have := j.isLt; omega
    dsimp only [idx]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hgt)]

/-- Suffix reversal of an odd-length antipath `A : AntipathSeq G (2 * s + 1)`: given `j.val < s`
and `G.Adj (A ⟨2 * j.val, _⟩) (A ⟨2 * s + 1, _⟩)`, constructs `C : AntipathSeq G (2 * s + 1)` on the
same vertex set preserving vertex index parities, with `C 0 = A 0`,
`C ⟨2 * s, _⟩ = A ⟨2 * j.val + 2, _⟩`, and `C ⟨2 * s + 1, _⟩ = A ⟨2 * j.val + 1, _⟩`. -/
def AntipathSeq.suffixFlipOdd {V : Type*} {G : Digraph V} {s : ℕ}
    (A : AntipathSeq G (2 * s + 1)) (j : Fin (s + 1)) (hj : j.val < s)
    (hadj : G.Adj (A ⟨2 * j.val, by omega⟩) (A ⟨2 * s + 1, by omega⟩)) :
    {C : AntipathSeq G (2 * s + 1) // Set.range C = Set.range A ∧
      (∀ r : Fin (2 * s + 2), ∃ q : Fin (2 * s + 2), q.val % 2 = r.val % 2 ∧ C r = A q) ∧
      C 0 = A 0 ∧
      C ⟨2 * s, by omega⟩ = A ⟨2 * j.val + 2, by omega⟩ ∧
      C ⟨2 * s + 1, by omega⟩ = A ⟨2 * j.val + 1, by omega⟩} := by
  have hodd : Odd (2 * s + 1) := ⟨s, rfl⟩
  let Arev := A.reverseSeqOfOdd hodd
  let j' : Fin (s + 1) := ⟨s - j.val, by omega⟩
  have hj' : 1 ≤ j'.val := by dsimp [j']; omega
  have hrev0 : Arev 0 = A ⟨2 * s + 1, by omega⟩ := by
    change A (0 : Fin (2 * s + 2)).rev = A ⟨2 * s + 1, by omega⟩
    simp [Fin.last]
  have hrev_even : Arev ⟨2 * j'.val + 1, by omega⟩ = A ⟨2 * j.val, by omega⟩ := by
    change A (⟨2 * j'.val + 1, by omega⟩ : Fin (2 * s + 2)).rev = A ⟨2 * j.val, by omega⟩
    congr 1; ext; simp [Fin.val_rev, j']; omega
  have hadj' : G.reverse.Adj (Arev 0) (Arev ⟨2 * j'.val + 1, by omega⟩) := by
    change G.Adj (Arev ⟨2 * j'.val + 1, by omega⟩) (Arev 0)
    rw [hrev0, hrev_even]
    exact hadj
  obtain ⟨B, hrange, hpar, hB0, hB1, hBlast⟩ := Arev.prefixFlipOdd j' hj' hadj'
  let C : AntipathSeq G (2 * s + 1) :=
    { toFun := fun r ↦ B r.rev
      inj := (B.reverseSeqOfOdd hodd).inj
      adj_step := (B.reverseSeqOfOdd hodd).adj_step }
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · have hC_eq : (C : Fin (2 * s + 2) → V) = (B.reverseSeqOfOdd hodd : Fin (2 * s + 2) → V) := rfl
    change Set.range (C : Fin (2 * s + 2) → V) = Set.range A
    rw [hC_eq, AntipathSeq.range_reverseSeqOfOdd, hrange]
    exact AntipathSeq.range_reverseSeqOfOdd hodd A
  · intro r
    obtain ⟨q, hq_par, hq_eq⟩ := hpar r.rev
    refine ⟨q.rev, ?_, ?_⟩
    · have h1 : q.rev.val = 2 * s + 1 - q.val := by rw [Fin.val_rev]; have := q.isLt; omega
      have h2 : r.rev.val = 2 * s + 1 - r.val := by rw [Fin.val_rev]; have := r.isLt; omega
      omega
    · change B r.rev = A q.rev
      rw [hq_eq]
      rfl
  · change B (0 : Fin (2 * s + 2)).rev = A 0
    have h0rev : (0 : Fin (2 * s + 2)).rev = ⟨2 * s + 1, by omega⟩ := by
      ext; simp
    rw [h0rev, hBlast]
    change A (⟨2 * s + 1, by omega⟩ : Fin (2 * s + 2)).rev = A 0
    congr 1; ext; simp
  · change B (⟨2 * s, by omega⟩ : Fin (2 * s + 2)).rev = A ⟨2 * j.val + 2, by omega⟩
    have hpen : (⟨2 * s, by omega⟩ : Fin (2 * s + 2)).rev = ⟨1, by omega⟩ := by
      ext; simp [Fin.val_rev]
    rw [hpen, hB1]
    change A (⟨2 * j'.val - 1, by omega⟩ : Fin (2 * s + 2)).rev = A ⟨2 * j.val + 2, by omega⟩
    congr 1; ext; simp [Fin.val_rev, j']; omega
  · change B (⟨2 * s + 1, by omega⟩ : Fin (2 * s + 2)).rev = A ⟨2 * j.val + 1, by omega⟩
    have hlast : (⟨2 * s + 1, by omega⟩ : Fin (2 * s + 2)).rev = 0 := by
      ext; simp [Fin.val_rev]
    rw [hlast, hB0]
    change A (⟨2 * j'.val, by omega⟩ : Fin (2 * s + 2)).rev = A ⟨2 * j.val + 1, by omega⟩
    congr 1; ext; simp [Fin.val_rev, j']; omega

end Flips

end Papers.arxiv_2506_11866
