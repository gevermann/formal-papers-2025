module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import Papers.arxiv_2509_25023.Soundness

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Rigid Variadic Nominal Anti-Unification (`VNAU_R`): Alignments and Definition 3

This module formalizes the alignment and specification foundations of Section 5 of Baumgartner and
Kutsia (`arXiv:2509.25023`):

- alignments of head-symbol words, `alignPieces`, rigidity functions (`RigidityFn`), maximality and
  equivariance, and the longest-common-subsequence rigidity function `rlcs` connected directly to
  `Cslib.Algorithms.Lean.EditDistance.lcsLength` from `CslibFrontier`;
- **Definition 3** (`def:r-generalization`): `NoConsecSusp`, `stripSusp`, `splitByRigid`,
  `IsRAlignedWith`, `IsRGeneralization`, and `IsRLGG`.

## Main definitions

- `IsAlignment`, `alignPieces`, `IsMaximalAlignment`, `RigidityFn`, `IsMaximalRigidity`,
  `IsEquivariantRigidity`, `rlcs`.
- `NoConsecSusp`, `stripSusp`, `splitByRigid`, `IsRAlignedWith`, `IsRGeneralization`, `IsRLGG`.

## Main results

- `rlcs_length_eq_lcsLength`, `rlcs_isMaximal`, `rlcs_isEquivariant`.
- `isRGeneralization_to_isABasedGeneralization`.
-/

public section

namespace Papers.arxiv_2509_25023

section Alignments

variable {Atom Func IVar HVar : Type*}

/-! ### Alignments and slicing -/

public theorem hseq_eq_of_alphaEq [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s₁ s₂ : Hedge Atom Func IVar HVar} (h : AlphaEqHedge Δ s₁ s₂) :
    hseq s₁ = hseq s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    have h2 : s₂ = [] := List.eq_nil_of_length_eq_zero (alphaEqHedge_length h).symm
    subst h2; rfl
  | cons r₁ rest₁ ih =>
    rcases s₂ with _ | ⟨r₂, rest₂⟩
    · simp at h
    · rw [alphaEqHedge_cons_cons] at h
      simp [alphaEqElem_headElem h.1, ih h.2]

/-- A 0-based sequence of matched index pairs `(i_k, j_k)` is an *alignment* of head-symbol words
`w₁` and `w₂` iff both index sequences are strictly increasing and each matched pair agrees on a
non-variable (rigid) head symbol (Section 5). -/
public def IsAlignment (w₁ w₂ : List (HeadSym Atom Func IVar HVar))
    (al : List (ℕ × ℕ)) : Prop :=
  (al.map Prod.fst).Pairwise (· < ·) ∧
  (al.map Prod.snd).Pairwise (· < ·) ∧
  ∀ p ∈ al, ∃ (h₁ : p.1 < w₁.length) (h₂ : p.2 < w₂.length),
    w₁[p.1]'h₁ = w₂[p.2]'h₂ ∧ (w₁[p.1]'h₁).isRigid

public theorem isAlignment_iff {w₁ w₂ : List (HeadSym Atom Func IVar HVar)}
    {al : List (ℕ × ℕ)} :
    IsAlignment w₁ w₂ al ↔
      (al.map Prod.fst).Pairwise (· < ·) ∧
      (al.map Prod.snd).Pairwise (· < ·) ∧
      ∀ p ∈ al, ∃ (h₁ : p.1 < w₁.length) (h₂ : p.2 < w₂.length),
        w₁[p.1]'h₁ = w₂[p.2]'h₂ ∧ (w₁[p.1]'h₁).isRigid := Iff.rfl

public theorem isAlignment_nil (w₁ w₂ : List (HeadSym Atom Func IVar HVar)) :
    IsAlignment w₁ w₂ [] := by
  simp [IsAlignment]

public theorem isAlignment_permAct (π : AtomPerm Atom)
    (w₁ w₂ : List (HeadSym Atom Func IVar HVar)) (al : List (ℕ × ℕ)) :
    IsAlignment (w₁.map (permActHeadSym π)) (w₂.map (permActHeadSym π)) al ↔
      IsAlignment w₁ w₂ al := by
  simp only [IsAlignment, List.length_map]
  constructor
  · rintro ⟨hf, hs, hpt⟩
    refine ⟨hf, hs, fun p hp ↦ ?_⟩
    rcases hpt p hp with ⟨h₁, h₂, heq, hrig⟩
    simp only [List.getElem_map] at heq hrig
    exact ⟨h₁, h₂, permActHeadSym_injective π heq, (permActHeadSym_isRigid π _).mp hrig⟩
  · rintro ⟨hf, hs, hpt⟩
    refine ⟨hf, hs, fun p hp ↦ ?_⟩
    rcases hpt p hp with ⟨h₁, h₂, heq, hrig⟩
    refine ⟨h₁, h₂, ?_, ?_⟩
    · simp [heq]
    · simp [(permActHeadSym_isRigid π _).mpr hrig]

/-- Every pair of finite words has only finitely many valid alignments. -/
public theorem finite_isAlignment (w₁ w₂ : List (HeadSym Atom Func IVar HVar)) :
    {al : List (ℕ × ℕ) | IsAlignment w₁ w₂ al}.Finite := by
  classical
  let U : Finset (ℕ × ℕ) := (Finset.range w₁.length) ×ˢ (Finset.range w₂.length)
  let toFin : {al : List (ℕ × ℕ) // IsAlignment w₁ w₂ al} → {s // s ∈ U.powerset} :=
    fun ⟨al, hal⟩ ↦
      ⟨al.toFinset, Finset.mem_powerset.mpr fun p hp ↦ by
        rcases hal.2.2 p (List.mem_toFinset.mp hp) with ⟨h₁, h₂, _, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁, Finset.mem_range.mpr h₂⟩⟩
  have hinj : Function.Injective toFin := by
    intro ⟨al₁, h₁⟩ ⟨al₂, h₂⟩ heq
    apply Subtype.ext
    have hset : al₁.toFinset = al₂.toFinset := congrArg Subtype.val heq
    have hlt : ∀ (l₁ l₂ : List (ℕ × ℕ)),
        (l₁.map Prod.fst).Pairwise (· < ·) → (l₂.map Prod.fst).Pairwise (· < ·) →
        (∀ p, p ∈ l₁ ↔ p ∈ l₂) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ hiff
        rcases l₂ with _ | ⟨p, _⟩
        · rfl
        · exfalso; exact List.not_mem_nil ((hiff p).mpr (List.mem_cons_self ..))
      | cons p₁ t₁ ih =>
        intro l₂ hp₁ hp₂ hiff
        rcases l₂ with _ | ⟨p₂, t₂⟩
        · exfalso; exact List.not_mem_nil ((hiff p₁).mp (List.mem_cons_self ..))
        · simp only [List.map_cons, List.pairwise_cons] at hp₁ hp₂
          have hp12 : p₁ = p₂ := by
            rcases List.mem_cons.mp ((hiff p₁).mp (List.mem_cons_self ..)) with rfl | hm1
            · rfl
            · rcases List.mem_cons.mp ((hiff p₂).mpr (List.mem_cons_self ..)) with rfl | hm2
              · rfl
              · have hlt1 := hp₂.1 p₁.1 (List.mem_map.mpr ⟨p₁, hm1, rfl⟩)
                have hlt2 := hp₁.1 p₂.1 (List.mem_map.mpr ⟨p₂, hm2, rfl⟩)
                omega
          subst p₂
          congr 1
          refine ih t₂ hp₁.2 hp₂.2 (fun q ↦ ?_)
          have hq1 : q ≠ p₁ → (q ∈ t₁ ↔ q ∈ t₂) := fun hne ↦ by
            simpa [hne] using hiff q
          by_cases hqp : q = p₁
          · subst q
            have hn1 : p₁ ∉ t₁ := fun hm ↦
              Nat.lt_irrefl p₁.1 (hp₁.1 p₁.1 (List.mem_map.mpr ⟨p₁, hm, rfl⟩))
            have hn2 : p₁ ∉ t₂ := fun hm ↦
              Nat.lt_irrefl p₁.1 (hp₂.1 p₁.1 (List.mem_map.mpr ⟨p₁, hm, rfl⟩))
            simp [hn1, hn2]
          · exact hq1 hqp
    exact hlt al₁ al₂ h₁.1 h₂.1 (fun p ↦ by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hset])
  have : Finite {al : List (ℕ × ℕ) // IsAlignment w₁ w₂ al} := Finite.of_injective toFin hinj
  exact Set.toFinite _

/-- Interleave the `n + 1` gap slices and `n` matched singleton slices determined by an alignment
`al` starting from offsets `(start₁, start₂)`. -/
public def alignPiecesAux {α : Type*} (start₁ start₂ : ℕ) :
    List (ℕ × ℕ) → List α → List α → List (List α × List α)
  | [], s, q => [(s.drop start₁, q.drop start₂)]
  | (i, j) :: rest, s, q =>
    ((s.drop start₁).take (i - start₁), (q.drop start₂).take (j - start₂)) ::
    ((s.drop i).take 1, (q.drop j).take 1) ::
    alignPiecesAux (i + 1) (j + 1) rest s q

/-- The `2 * al.length + 1` interleaved gap and matched-element pieces `[Z₀, Y₁, Z₁, ..., Yₙ, Zₙ]`
used by rule `Dec-R`. -/
public def alignPieces {α : Type*} (al : List (ℕ × ℕ)) (s q : List α) :
    List (List α × List α) :=
  alignPiecesAux 0 0 al s q

public theorem alignPieces_eq_aux {α : Type*} (al : List (ℕ × ℕ)) (s q : List α) :
    alignPieces al s q = alignPiecesAux 0 0 al s q := by rfl

@[simp] public theorem alignPiecesAux_nil {α : Type*} (start₁ start₂ : ℕ) (s q : List α) :
    alignPiecesAux start₁ start₂ [] s q = [(s.drop start₁, q.drop start₂)] := by rfl

@[simp] public theorem alignPiecesAux_cons {α : Type*} (start₁ start₂ i j : ℕ)
    (rest : List (ℕ × ℕ)) (s q : List α) :
    alignPiecesAux start₁ start₂ ((i, j) :: rest) s q =
      ((s.drop start₁).take (i - start₁), (q.drop start₂).take (j - start₂)) ::
      ((s.drop i).take 1, (q.drop j).take 1) ::
      alignPiecesAux (i + 1) (j + 1) rest s q := by rfl

@[simp] public theorem alignPiecesAux_length {α : Type*} (start₁ start₂ : ℕ)
    (al : List (ℕ × ℕ)) (s q : List α) :
    (alignPiecesAux start₁ start₂ al s q).length = 2 * al.length + 1 := by
  induction al generalizing start₁ start₂ with
  | nil => simp [alignPiecesAux]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp only [alignPiecesAux, List.length_cons, ih]
    omega

@[simp] public theorem alignPieces_length {α : Type*} (al : List (ℕ × ℕ)) (s q : List α) :
    (alignPieces al s q).length = 2 * al.length + 1 :=
  alignPiecesAux_length 0 0 al s q

public theorem alignPiecesAux_map {α β : Type*} (f : α → β) (start₁ start₂ : ℕ)
    (al : List (ℕ × ℕ)) (s q : List α) :
    alignPiecesAux start₁ start₂ al (s.map f) (q.map f) =
      (alignPiecesAux start₁ start₂ al s q).map (fun p ↦ (p.1.map f, p.2.map f)) := by
  induction al generalizing start₁ start₂ with
  | nil => simp [alignPiecesAux, List.map_drop]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp [alignPiecesAux, List.map_take, List.map_drop, ih]

public theorem alignPieces_map {α β : Type*} (f : α → β) (al : List (ℕ × ℕ)) (s q : List α) :
    alignPieces al (s.map f) (q.map f) =
      (alignPieces al s q).map (fun p ↦ (p.1.map f, p.2.map f)) :=
  alignPiecesAux_map f 0 0 al s q

public theorem alignPiecesAux_flatMap_fst {α : Type*} (start₁ start₂ : ℕ)
    (al : List (ℕ × ℕ)) (s q : List α)
    (hpw : (al.map Prod.fst).Pairwise (· < ·))
    (hbnd : ∀ p ∈ al, start₁ ≤ p.1 ∧ p.1 < s.length) :
    (alignPiecesAux start₁ start₂ al s q).flatMap Prod.fst = s.drop start₁ := by
  induction al generalizing start₁ start₂ with
  | nil => simp [alignPiecesAux]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hi := hbnd (i, j) (List.mem_cons_self ..)
    have ih' := ih (i + 1) (j + 1) hpw.2 (fun r hr ↦ by
      have hlt := hpw.1 r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
      have hrb := hbnd r (List.mem_cons_of_mem _ hr)
      exact ⟨by omega, hrb.2⟩)
    simp only [alignPiecesAux, List.flatMap_cons, ih']
    have h1 : (s.drop i).take 1 ++ s.drop (i + 1) = s.drop i := by
      rw [show s.drop (i + 1) = (s.drop i).drop 1 by rw [List.drop_drop, Nat.add_comm]]
      exact List.take_append_drop 1 (s.drop i)
    rw [← List.append_assoc]
    have h2 : s.drop i = (s.drop start₁).drop (i - start₁) := by
      rw [List.drop_drop]; congr 1; omega
    rw [List.append_assoc, h1, h2]
    exact List.take_append_drop (i - start₁) (s.drop start₁)

public theorem alignPiecesAux_flatMap_snd {α : Type*} (start₁ start₂ : ℕ)
    (al : List (ℕ × ℕ)) (s q : List α)
    (hpw : (al.map Prod.snd).Pairwise (· < ·))
    (hbnd : ∀ p ∈ al, start₂ ≤ p.2 ∧ p.2 < q.length) :
    (alignPiecesAux start₁ start₂ al s q).flatMap Prod.snd = q.drop start₂ := by
  induction al generalizing start₁ start₂ with
  | nil => simp [alignPiecesAux]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hj := hbnd (i, j) (List.mem_cons_self ..)
    have ih' := ih (i + 1) (j + 1) hpw.2 (fun r hr ↦ by
      have hlt := hpw.1 r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩)
      have hrb := hbnd r (List.mem_cons_of_mem _ hr)
      exact ⟨by omega, hrb.2⟩)
    simp only [alignPiecesAux, List.flatMap_cons, ih']
    have h1 : (q.drop j).take 1 ++ q.drop (j + 1) = q.drop j := by
      rw [show q.drop (j + 1) = (q.drop j).drop 1 by rw [List.drop_drop, Nat.add_comm]]
      exact List.take_append_drop 1 (q.drop j)
    have h2 : q.drop j = (q.drop start₂).drop (j - start₂) := by
      rw [List.drop_drop]; congr 1; omega
    rw [h1, h2]
    exact List.take_append_drop (j - start₂) (q.drop start₂)

public theorem alignPieces_flatMap_fst {α : Type*} (al : List (ℕ × ℕ)) (s q : List α)
    (hpw : (al.map Prod.fst).Pairwise (· < ·)) (hbnd : ∀ p ∈ al, p.1 < s.length) :
    (alignPieces al s q).flatMap Prod.fst = s := by
  simpa [alignPieces] using alignPiecesAux_flatMap_fst 0 0 al s q hpw
    (fun p hp ↦ ⟨Nat.zero_le _, hbnd p hp⟩)

public theorem alignPieces_flatMap_snd {α : Type*} (al : List (ℕ × ℕ)) (s q : List α)
    (hpw : (al.map Prod.snd).Pairwise (· < ·)) (hbnd : ∀ p ∈ al, p.2 < q.length) :
    (alignPieces al s q).flatMap Prod.snd = q := by
  simpa [alignPieces] using alignPiecesAux_flatMap_snd 0 0 al s q hpw
    (fun p hp ↦ ⟨Nat.zero_le _, hbnd p hp⟩)

public theorem alignPiecesAux_getElem_odd {α : Type*} (start₁ start₂ : ℕ)
    (al : List (ℕ × ℕ)) (s q : List α)
    (hbnd : ∀ p ∈ al, p.1 < s.length ∧ p.2 < q.length)
    (k : ℕ) (hk : k < al.length) :
    (alignPiecesAux start₁ start₂ al s q)[2 * k + 1]'(by rw [alignPiecesAux_length]; omega) =
      ([s[al[k].1]'(hbnd al[k] (List.getElem_mem hk)).1],
       [q[al[k].2]'(hbnd al[k] (List.getElem_mem hk)).2]) := by
  induction al generalizing start₁ start₂ k with
  | nil => simp at hk
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    cases k with
    | zero =>
      have hij := hbnd (i, j) (List.mem_cons_self ..)
      simp only [alignPiecesAux, Nat.mul_zero, Nat.zero_add, List.getElem_cons_succ,
        List.getElem_cons_zero]
      exact Prod.ext (by rw [List.drop_eq_getElem_cons hij.1]; rfl)
        (by rw [List.drop_eq_getElem_cons hij.2]; rfl)
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      simp only [alignPiecesAux, hidx, List.getElem_cons_succ]
      exact ih (i + 1) (j + 1) (fun r hr ↦ hbnd r (List.mem_cons_of_mem _ hr)) k' hk'

public theorem alignPieces_getElem_odd {α : Type*} (al : List (ℕ × ℕ)) (s q : List α)
    (hbnd : ∀ p ∈ al, p.1 < s.length ∧ p.2 < q.length)
    (k : ℕ) (hk : k < al.length) :
    (alignPieces al s q)[2 * k + 1]'(by rw [alignPieces_length]; omega) =
      ([s[al[k].1]'(hbnd al[k] (List.getElem_mem hk)).1],
       [q[al[k].2]'(hbnd al[k] (List.getElem_mem hk)).2]) :=
  alignPiecesAux_getElem_odd 0 0 al s q hbnd k hk

public theorem alignPieces_permActHedge (π : AtomPerm Atom) (al : List (ℕ × ℕ))
    (s q : Hedge Atom Func IVar HVar) :
    alignPieces al (permActHedge π s) (permActHedge π q) =
      (alignPieces al s q).map (fun p ↦ (permActHedge π p.1, permActHedge π p.2)) := by
  simp only [permActHedge_eq_map]
  exact alignPieces_map (permActElem π) al s q

/-! ### Rigidity functions, maximality, equivariance, and `rlcs` via `CslibFrontier` -/

/-- Two head-symbol words share a common rigid (non-variable) head symbol. -/
public def HasRigidMatch (w₁ w₂ : List (HeadSym Atom Func IVar HVar)) : Prop :=
  ∃ c, c ∈ w₁ ∧ c ∈ w₂ ∧ c.isRigid

public theorem hasRigidMatch_iff {w₁ w₂ : List (HeadSym Atom Func IVar HVar)} :
    HasRigidMatch w₁ w₂ ↔ ∃ c, c ∈ w₁ ∧ c ∈ w₂ ∧ c.isRigid := Iff.rfl

/-- An alignment is maximal iff it is valid and no gap between aligned positions shares a common
rigid head symbol. -/
public def IsMaximalAlignment (w₁ w₂ : List (HeadSym Atom Func IVar HVar))
    (al : List (ℕ × ℕ)) : Prop :=
  IsAlignment w₁ w₂ al ∧
  ∀ (k : ℕ) (hk : k ≤ al.length),
    ¬ HasRigidMatch
        ((alignPieces al w₁ w₂)[2 * k]'(by rw [alignPieces_length]; omega)).1
        ((alignPieces al w₁ w₂)[2 * k]'(by rw [alignPieces_length]; omega)).2

public theorem isMaximalAlignment_iff {w₁ w₂ : List (HeadSym Atom Func IVar HVar)}
    {al : List (ℕ × ℕ)} :
    IsMaximalAlignment w₁ w₂ al ↔
      IsAlignment w₁ w₂ al ∧
      ∀ (k : ℕ) (hk : k ≤ al.length),
        ¬ HasRigidMatch
            ((alignPieces al w₁ w₂)[2 * k]'(by rw [alignPieces_length]; omega)).1
            ((alignPieces al w₁ w₂)[2 * k]'(by rw [alignPieces_length]; omega)).2 := Iff.rfl

/-- A *rigidity function* `R` maps every pair of head-symbol words to a set of valid alignments
(Section 5). -/
public structure RigidityFn (Atom Func IVar HVar : Type*) where
  /-- Set of alignments selected by `R` for a pair of head-symbol words. -/
  aligns : List (HeadSym Atom Func IVar HVar) →
           List (HeadSym Atom Func IVar HVar) →
           Set (List (ℕ × ℕ))
  /-- Every selected alignment is a valid alignment of the input words. -/
  valid : ∀ w₁ w₂ al, al ∈ aligns w₁ w₂ → IsAlignment w₁ w₂ al

/-- A rigidity function is *maximal* iff every selected alignment is maximal and every pair of
words sharing a rigid head symbol admits a non-empty selected alignment. -/
public def IsMaximalRigidity (R : RigidityFn Atom Func IVar HVar) : Prop :=
  (∀ w₁ w₂ al, al ∈ R.aligns w₁ w₂ → IsMaximalAlignment w₁ w₂ al) ∧
  (∀ w₁ w₂, HasRigidMatch w₁ w₂ → ∃ al ∈ R.aligns w₁ w₂, al ≠ [])

public theorem isMaximalRigidity_iff {R : RigidityFn Atom Func IVar HVar} :
    IsMaximalRigidity R ↔
      (∀ w₁ w₂ al, al ∈ R.aligns w₁ w₂ → IsMaximalAlignment w₁ w₂ al) ∧
      (∀ w₁ w₂, HasRigidMatch w₁ w₂ → ∃ al ∈ R.aligns w₁ w₂, al ≠ []) := Iff.rfl

/-- A rigidity function is *equivariant* iff it is invariant under atom permutations acting on
head-symbol words. -/
public def IsEquivariantRigidity (R : RigidityFn Atom Func IVar HVar) : Prop :=
  ∀ (π : AtomPerm Atom) (w₁ w₂ : List (HeadSym Atom Func IVar HVar)),
    R.aligns (w₁.map (permActHeadSym π)) (w₂.map (permActHeadSym π)) = R.aligns w₁ w₂

public theorem isEquivariantRigidity_iff {R : RigidityFn Atom Func IVar HVar} :
    IsEquivariantRigidity R ↔
      ∀ (π : AtomPerm Atom) (w₁ w₂ : List (HeadSym Atom Func IVar HVar)),
        R.aligns (w₁.map (permActHeadSym π)) (w₂.map (permActHeadSym π)) = R.aligns w₁ w₂ :=
  Iff.rfl

/-- Filter a head-symbol word to its rigid (non-variable) symbols. -/
public def filterRigid (w : List (HeadSym Atom Func IVar HVar)) :
    List (HeadSym Atom Func IVar HVar) :=
  w.filter fun c ↦ decide c.isRigid

private theorem mem_filterRigid_iff {w : List (HeadSym Atom Func IVar HVar)}
    {c : HeadSym Atom Func IVar HVar} :
    c ∈ filterRigid w ↔ c ∈ w ∧ c.isRigid := by
  simp [filterRigid]

private theorem sublist_of_strictMono_indices {α : Type*} (w : List α) (is : List ℕ)
    (hpw : is.Pairwise (· < ·)) (hbnd : ∀ i ∈ is, i < w.length) :
    List.Sublist (is.attach.map fun ⟨i, hi⟩ ↦ w[i]'(hbnd i hi)) w := by
  have haux : ∀ (start : ℕ) (js : List ℕ)
      (_ : js.Pairwise (· < ·)) (hb' : ∀ i ∈ js, start ≤ i ∧ i < w.length),
      List.Sublist (js.attach.map fun ⟨i, hi⟩ ↦ w[i]'(hb' i hi).2) (w.drop start) := by
    intro start js
    induction js generalizing start with
    | nil => intro _ _; simp
    | cons i rest ih =>
      intro hpw' hb'
      simp only [List.pairwise_cons] at hpw'
      have hi := hb' i (List.mem_cons_self ..)
      have hsub := ih (i + 1) hpw'.2 (fun j hj ↦
        ⟨Nat.succ_le_of_lt (hpw'.1 j hj), (hb' j (List.mem_cons_of_mem _ hj)).2⟩)
      have hdrop : w.drop start =
          (w.drop start).take (i - start) ++ w[i]'hi.2 :: w.drop (i + 1) := by
        have h1 : w.drop i = w[i]'hi.2 :: w.drop (i + 1) := List.drop_eq_getElem_cons hi.2
        have h2 : w.drop i = (w.drop start).drop (i - start) := by
          rw [List.drop_drop]; congr 1; omega
        rw [← h1, h2]
        exact (List.take_append_drop (i - start) (w.drop start)).symm
      rw [hdrop]
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      simp only [List.attach_cons, List.map_cons, List.map_map]
      exact List.Sublist.cons_cons _ (by simpa [Function.comp_def] using hsub)
  simpa using haux 0 is hpw (fun i hi ↦ ⟨Nat.zero_le _, hbnd i hi⟩)

private theorem sublist_filter_of_sublist {α : Type*} {p : α → Bool} {z w : List α}
    (hsub : List.Sublist z w) (hp : ∀ x ∈ z, p x = true) : List.Sublist z (w.filter p) := by
  have h := hsub.filter p
  rwa [List.filter_eq_self.mpr hp] at h

private theorem exists_indices_of_sublist {α : Type*} {z w : List α} (hsub : List.Sublist z w) :
    ∃ (is : List ℕ) (hlen : is.length = z.length),
      is.Pairwise (· < ·) ∧
      ∃ (hbnd : ∀ i ∈ is, i < w.length),
        ∀ (k : ℕ) (hk : k < z.length),
          w[is[k]'(by omega)]'(hbnd _ (List.getElem_mem (by omega))) = z[k] := by
  induction hsub with
  | slnil =>
    exact ⟨[], rfl, List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | @cons a l₁ l₂ _ ih =>
    rcases ih with ⟨is, hlen, hpw, hbnd, hget⟩
    refine ⟨is.map (· + 1), by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hpw.imp fun h ↦ by omega
    · intro j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      have := hbnd i hi
      simp; omega
    · intro k hk
      simp only [List.getElem_map, List.getElem_cons_succ]
      exact hget k hk
  | cons_cons a _ ih =>
    rcases ih with ⟨is, hlen, hpw, hbnd, hget⟩
    refine ⟨0 :: is.map (· + 1), by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hj with ⟨i, _, rfl⟩; omega
      · rw [List.pairwise_map]; exact hpw.imp fun h ↦ by omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · simp
      · rcases List.mem_map.mp hj' with ⟨i, hi, rfl⟩
        have := hbnd i hi; simp; omega
    · intro k hk
      cases k with
      | zero => simp
      | succ k' =>
        have hk' : k' < _ := Nat.lt_of_succ_lt_succ hk
        simp only [List.getElem_cons_succ, List.getElem_map]
        exact hget k' hk'

/-- Every valid alignment of `w₁, w₂` has length bounded by the `CslibFrontier` LCS length of
their rigid head-symbol subsequences. -/
public theorem alignment_length_le_lcsLength [DecidableEq Atom] [DecidableEq Func]
    [DecidableEq IVar] [DecidableEq HVar]
    {w₁ w₂ : List (HeadSym Atom Func IVar HVar)} {al : List (ℕ × ℕ)}
    (hal : IsAlignment w₁ w₂ al) :
    al.length ≤ Cslib.Algorithms.Lean.EditDistance.lcsLength (filterRigid w₁) (filterRigid w₂) := by
  let z : List (HeadSym Atom Func IVar HVar) :=
    al.attach.map fun ⟨p, hp⟩ ↦ w₁[p.1]'(hal.2.2 p hp).choose
  have hz_rig : ∀ c ∈ z, decide c.isRigid = true := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
    exact decide_eq_true (hal.2.2 p hp).choose_spec.choose_spec.2
  have hsub1 : List.Sublist z w₁ := by
    have h := sublist_of_strictMono_indices w₁ (al.map Prod.fst) hal.1 (fun i hi ↦ by
      rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
      exact (hal.2.2 p hp).choose)
    have hz_eq : z = (al.map Prod.fst).attach.map
        (fun ⟨i, hi⟩ ↦ w₁[i]'(by
          rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
          exact (hal.2.2 p hp).choose)) := by
      apply List.ext_getElem (by simp [z])
      intro k h1 h2
      simp [z]
    rwa [hz_eq]
  have hsub2 : List.Sublist z w₂ := by
    have h := sublist_of_strictMono_indices w₂ (al.map Prod.snd) hal.2.1 (fun j hj ↦ by
      rcases List.mem_map.mp hj with ⟨p, hp, rfl⟩
      exact (hal.2.2 p hp).choose_spec.choose)
    have hz_eq : z = (al.map Prod.snd).attach.map
        (fun ⟨j, hj⟩ ↦ w₂[j]'(by
          rcases List.mem_map.mp hj with ⟨p, hp, rfl⟩
          exact (hal.2.2 p hp).choose_spec.choose)) := by
      apply List.ext_getElem (by simp [z])
      intro k h1 h2
      simp only [z, List.getElem_map, List.getElem_attach]
      have hp : al[k]'(by simpa [z] using h1) ∈ al := List.getElem_mem _
      exact (hal.2.2 _ hp).choose_spec.choose_spec.1
    rwa [hz_eq]
  have hz1 : List.Sublist z (filterRigid w₁) := sublist_filter_of_sublist hsub1 hz_rig
  have hz2 : List.Sublist z (filterRigid w₂) := sublist_filter_of_sublist hsub2 hz_rig
  have hle := Cslib.Algorithms.Lean.EditDistance.length_le_lcsLength hz1 hz2
  simpa [z] using hle

/-- There always exists a valid alignment achieving `Cslib.Algorithms.Lean.EditDistance.lcsLength`
on the rigid head-symbol subsequences. -/
public theorem exists_alignment_length_eq_lcsLength [DecidableEq Atom] [DecidableEq Func]
    [DecidableEq IVar] [DecidableEq HVar]
    (w₁ w₂ : List (HeadSym Atom Func IVar HVar)) :
    ∃ al : List (ℕ × ℕ), IsAlignment w₁ w₂ al ∧
      al.length =
        Cslib.Algorithms.Lean.EditDistance.lcsLength (filterRigid w₁) (filterRigid w₂) := by
  let z := Cslib.Algorithms.Lean.EditDistance.lcs (filterRigid w₁) (filterRigid w₂)
  rcases Cslib.Algorithms.Lean.EditDistance.lcs_spec (filterRigid w₁) (filterRigid w₂) with
    ⟨hz1, hz2, hlen⟩
  have hsub1 : List.Sublist z w₁ := hz1.trans (List.filter_sublist)
  have hsub2 : List.Sublist z w₂ := hz2.trans (List.filter_sublist)
  rcases exists_indices_of_sublist hsub1 with ⟨is₁, hl₁, hpw₁, hb₁, hg₁⟩
  rcases exists_indices_of_sublist hsub2 with ⟨is₂, hl₂, hpw₂, hb₂, hg₂⟩
  refine ⟨List.zip is₁ is₂, ?_, by rw [List.length_zip, hl₁, hl₂, min_self]; exact hlen⟩
  have hfst : (List.zip is₁ is₂).map Prod.fst = is₁ := List.map_fst_zip (by omega)
  have hsnd : (List.zip is₁ is₂).map Prod.snd = is₂ := List.map_snd_zip (by omega)
  refine ⟨by rw [hfst]; exact hpw₁, by rw [hsnd]; exact hpw₂, fun p hp ↦ ?_⟩
  rcases List.getElem_of_mem hp with ⟨k, hk, hEq⟩
  have hkz : k < z.length := by simp [List.length_zip, hl₁, hl₂] at hk; omega
  have hpk : p = (is₁[k]'(by omega), is₂[k]'(by omega)) := by
    rw [← hEq, List.getElem_zip]
  rw [hpk]
  have h1 := hb₁ is₁[k] (List.getElem_mem (by omega))
  have h2 := hb₂ is₂[k] (List.getElem_mem (by omega))
  refine ⟨h1, h2, (hg₁ k hkz).trans (hg₂ k hkz).symm, ?_⟩
  rw [hg₁ k hkz]
  exact (mem_filterRigid_iff.mp (hz1.subset (List.getElem_mem hkz))).2

/-- The longest-common-subsequence rigidity function `R_lcs` (Section 5), selecting all non-empty
valid alignments whose length equals `Cslib.Algorithms.Lean.EditDistance.lcsLength` on the rigid
head-symbol subsequences. -/
public def rlcs [DecidableEq Atom] [DecidableEq Func] [DecidableEq IVar] [DecidableEq HVar] :
    RigidityFn Atom Func IVar HVar where
  aligns w₁ w₂ :=
    {al | IsAlignment w₁ w₂ al ∧ al ≠ [] ∧
      al.length = Cslib.Algorithms.Lean.EditDistance.lcsLength (filterRigid w₁) (filterRigid w₂)}
  valid _ _ _ h := h.1

public theorem mem_rlcs_iff [DecidableEq Atom] [DecidableEq Func] [DecidableEq IVar]
    [DecidableEq HVar] {w₁ w₂ : List (HeadSym Atom Func IVar HVar)} {al : List (ℕ × ℕ)} :
    al ∈ rlcs.aligns w₁ w₂ ↔
      IsAlignment w₁ w₂ al ∧ al ≠ [] ∧
      al.length = Cslib.Algorithms.Lean.EditDistance.lcsLength (filterRigid w₁) (filterRigid w₂) :=
  Iff.rfl

public theorem rlcs_length_eq_lcsLength [DecidableEq Atom] [DecidableEq Func]
    [DecidableEq IVar] [DecidableEq HVar]
    {w₁ w₂ : List (HeadSym Atom Func IVar HVar)} {al : List (ℕ × ℕ)}
    (h : al ∈ rlcs.aligns w₁ w₂) :
    al.length = Cslib.Algorithms.Lean.EditDistance.lcsLength (filterRigid w₁) (filterRigid w₂) :=
  h.2.2

private theorem alignPiecesAux_gap_mem {α : Type*} (start₁ start₂ : ℕ)
    (al : List (ℕ × ℕ)) (s q : List α)
    (hpw₁ : (al.map Prod.fst).Pairwise (· < ·)) (hpw₂ : (al.map Prod.snd).Pairwise (· < ·))
    (hbnd : ∀ p ∈ al, start₁ ≤ p.1 ∧ p.1 < s.length ∧ start₂ ≤ p.2 ∧ p.2 < q.length)
    (k : ℕ) (hk : k ≤ al.length)
    {c : α}
    (hc₁ : c ∈ ((alignPiecesAux start₁ start₂ al s q)[2 * k]'(by
      rw [alignPiecesAux_length]; omega)).1)
    (hc₂ : c ∈ ((alignPiecesAux start₁ start₂ al s q)[2 * k]'(by
      rw [alignPiecesAux_length]; omega)).2) :
    ∃ (i j : ℕ) (hi : i < s.length) (hj : j < q.length),
      start₁ ≤ i ∧ start₂ ≤ j ∧ s[i]'hi = c ∧ q[j]'hj = c ∧
      (((al.take k ++ (i, j) :: al.drop k).map Prod.fst).Pairwise (· < ·) ∧
       ((al.take k ++ (i, j) :: al.drop k).map Prod.snd).Pairwise (· < ·)) := by
  induction al generalizing start₁ start₂ k with
  | nil =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp only [alignPiecesAux, Nat.mul_zero, List.getElem_cons_zero] at hc₁ hc₂
    rcases List.getElem_of_mem hc₁ with ⟨a, ha, ha_eq⟩
    rcases List.getElem_of_mem hc₂ with ⟨b, hb, hb_eq⟩
    simp only [List.length_drop, List.getElem_drop] at ha hb ha_eq hb_eq
    exact ⟨start₁ + a, start₂ + b, by omega, by omega, by omega, by omega, ha_eq, hb_eq,
      by simp, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨i₀, j₀⟩
    simp only [List.map_cons, List.pairwise_cons] at hpw₁ hpw₂
    have hp₀ := hbnd (i₀, j₀) (List.mem_cons_self ..)
    cases k with
    | zero =>
      simp only [alignPiecesAux, Nat.mul_zero, List.getElem_cons_zero] at hc₁ hc₂
      rcases List.getElem_of_mem hc₁ with ⟨a, ha, ha_eq⟩
      rcases List.getElem_of_mem hc₂ with ⟨b, hb, hb_eq⟩
      simp only [List.length_take, List.length_drop, List.getElem_take,
        List.getElem_drop] at ha hb ha_eq hb_eq
      have ha_lt : a < i₀ - start₁ := lt_of_lt_of_le ha (min_le_left _ _)
      have hb_lt : b < j₀ - start₂ := lt_of_lt_of_le hb (min_le_left _ _)
      refine ⟨start₁ + a, start₂ + b, by omega, by omega, by omega, by omega, ha_eq, hb_eq, ?_, ?_⟩
      · simp only [List.take_zero, List.drop_zero, List.nil_append, List.map_cons,
          List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hpw₁.1, hpw₁.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := hpw₁.1 x hx'; omega
      · simp only [List.take_zero, List.drop_zero, List.nil_append, List.map_cons,
          List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hpw₂.1, hpw₂.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := hpw₂.1 x hx'; omega
    | succ k' =>
      have hk' : k' ≤ rest.length := by simpa using hk
      have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
      simp only [alignPiecesAux, hidx, List.getElem_cons_succ] at hc₁ hc₂
      rcases ih (i₀ + 1) (j₀ + 1) hpw₁.2 hpw₂.2
        (fun r hr ↦ by
          have h1 := hpw₁.1 r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
          have h2 := hpw₂.1 r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩)
          have hrb := hbnd r (List.mem_cons_of_mem _ hr)
          exact ⟨by omega, hrb.2.1, by omega, hrb.2.2.2⟩) k' hk' hc₁ hc₂ with
        ⟨i, j, hi, hj, hsi, hsj, heq₁, heq₂, hpw₁', hpw₂'⟩
      refine ⟨i, j, hi, hj, by omega, by omega, heq₁, heq₂, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.map_cons,
          List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hpw₁'⟩
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        rcases List.mem_append.mp hr with htk | hdr
        · exact hpw₁.1 r.1 (List.mem_map.mpr ⟨r, List.mem_of_mem_take htk, rfl⟩)
        · rcases List.mem_cons.mp hdr with rfl | hdr'
          · omega
          · exact hpw₁.1 r.1 (List.mem_map.mpr ⟨r, List.mem_of_mem_drop hdr', rfl⟩)
      · simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.map_cons,
          List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hpw₂'⟩
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        rcases List.mem_append.mp hr with htk | hdr
        · exact hpw₂.1 r.2 (List.mem_map.mpr ⟨r, List.mem_of_mem_take htk, rfl⟩)
        · rcases List.mem_cons.mp hdr with rfl | hdr'
          · omega
          · exact hpw₂.1 r.2 (List.mem_map.mpr ⟨r, List.mem_of_mem_drop hdr', rfl⟩)

/-- `rlcs` is a maximal rigidity function. -/
public theorem rlcs_isMaximal [DecidableEq Atom] [DecidableEq Func] [DecidableEq IVar]
    [DecidableEq HVar] :
    IsMaximalRigidity (rlcs (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)) := by
  constructor
  · intro w₁ w₂ al hal
    rcases hal with ⟨hval, _, hlen⟩
    refine ⟨hval, fun k hk ⟨c, hc₁, hc₂, hrig⟩ ↦ ?_⟩
    rcases alignPiecesAux_gap_mem 0 0 al w₁ w₂ hval.1 hval.2.1
      (fun p hp ↦ ⟨Nat.zero_le _, (hval.2.2 p hp).choose, Nat.zero_le _,
        (hval.2.2 p hp).choose_spec.choose⟩) k hk hc₁ hc₂ with
      ⟨i, j, hi, hj, _, _, heq₁, heq₂, hpw₁, hpw₂⟩
    let al' := al.take k ++ (i, j) :: al.drop k
    have hal' : IsAlignment w₁ w₂ al' := by
      refine ⟨hpw₁, hpw₂, fun p hp ↦ ?_⟩
      rcases List.mem_append.mp hp with htk | hdr
      · exact hval.2.2 p (List.mem_of_mem_take htk)
      · rcases List.mem_cons.mp hdr with rfl | hdr'
        · exact ⟨hi, hj, heq₁.trans heq₂.symm, by rwa [heq₁]⟩
        · exact hval.2.2 p (List.mem_of_mem_drop hdr')
    have hle := alignment_length_le_lcsLength hal'
    have hlen' : al'.length = al.length + 1 := by
      simp only [al', List.length_append, List.length_cons, List.length_take, List.length_drop]
      omega
    omega
  · intro w₁ w₂ ⟨c, hc₁, hc₂, hrig⟩
    rcases List.getElem_of_mem hc₁ with ⟨i, hi, heq₁⟩
    rcases List.getElem_of_mem hc₂ with ⟨j, hj, heq₂⟩
    have hal1 : IsAlignment w₁ w₂ [(i, j)] := by
      refine ⟨by simp, by simp, fun p hp ↦ ?_⟩
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hi, hj, heq₁.trans heq₂.symm, by rwa [heq₁]⟩
    have hpos :
        1 ≤ Cslib.Algorithms.Lean.EditDistance.lcsLength (filterRigid w₁) (filterRigid w₂) :=
      alignment_length_le_lcsLength hal1
    rcases exists_alignment_length_eq_lcsLength w₁ w₂ with ⟨al, hal, hlen⟩
    have hne : al ≠ [] := by intro h; subst h; simp at hlen; omega
    exact ⟨al, ⟨hal, hne, hlen⟩, hne⟩

/-- `rlcs` is equivariant under atom permutations. -/
public theorem rlcs_isEquivariant [DecidableEq Atom] [DecidableEq Func] [DecidableEq IVar]
    [DecidableEq HVar] :
    IsEquivariantRigidity (rlcs (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)) := by
  intro π w₁ w₂
  have hlcs_eq :
      Cslib.Algorithms.Lean.EditDistance.lcsLength
        (filterRigid (w₁.map (permActHeadSym π))) (filterRigid (w₂.map (permActHeadSym π))) =
      Cslib.Algorithms.Lean.EditDistance.lcsLength (filterRigid w₁) (filterRigid w₂) := by
    apply le_antisymm
    · rcases exists_alignment_length_eq_lcsLength
        (w₁.map (permActHeadSym π)) (w₂.map (permActHeadSym π)) with ⟨al, hal, hlen⟩
      rw [← hlen]
      exact alignment_length_le_lcsLength ((isAlignment_permAct π w₁ w₂ al).mp hal)
    · rcases exists_alignment_length_eq_lcsLength w₁ w₂ with ⟨al, hal, hlen⟩
      rw [← hlen]
      exact alignment_length_le_lcsLength ((isAlignment_permAct π w₁ w₂ al).mpr hal)
  ext al
  simp only [mem_rlcs_iff, isAlignment_permAct, hlcs_eq]

end Alignments

/-! ### Definition 3: `A`-based `R`-generalizations and `R`-lggs -/

section Def3

variable {Atom Func IVar HVar : Type*}

/-- Predicate asserting that a hedge has no two consecutive suspensions (Definition 3, item 1). -/
public def NoConsecSusp : Hedge Atom Func IVar HVar → Prop
  | [] => True
  | [_] => True
  | r₁ :: r₂ :: rest => ¬ (r₁.isSuspension ∧ r₂.isSuspension) ∧ NoConsecSusp (r₂ :: rest)

@[simp] public theorem noConsecSusp_nil :
    NoConsecSusp ([] : Hedge Atom Func IVar HVar) := by
  rw [NoConsecSusp]; trivial

@[simp] public theorem noConsecSusp_singleton
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    NoConsecSusp [r] := by
  rw [NoConsecSusp]; trivial

public theorem noConsecSusp_cons_cons
    (r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (rest : Hedge Atom Func IVar HVar) :
    NoConsecSusp (r₁ :: r₂ :: rest) ↔
      ¬ (r₁.isSuspension ∧ r₂.isSuspension) ∧ NoConsecSusp (r₂ :: rest) := by
  rw [NoConsecSusp]

/-- Remove all variable suspensions from a hedge, retaining the sequence of rigid (non-suspension)
individual terms (Definition 3, item 2). -/
public def stripSusp : Hedge Atom Func IVar HVar → List (Term Atom Func IVar HVar)
  | [] => []
  | .hvar _ _ :: rest => stripSusp rest
  | .term (.ivar _ _) :: rest => stripSusp rest
  | .term t :: rest => t :: stripSusp rest

@[simp] public theorem stripSusp_nil :
    stripSusp ([] : Hedge Atom Func IVar HVar) = [] := by
  rw [stripSusp]

@[simp] public theorem stripSusp_cons_hvar (π : AtomPerm Atom) (X : HVar)
    (rest : Hedge Atom Func IVar HVar) :
    stripSusp (.hvar π X :: rest) = stripSusp rest := by
  rw [stripSusp]

@[simp] public theorem stripSusp_cons_ivar (π : AtomPerm Atom) (x : IVar)
    (rest : Hedge Atom Func IVar HVar) :
    stripSusp (.term (.ivar π x) :: rest) = stripSusp rest := by
  rw [stripSusp]

@[simp] public theorem stripSusp_cons_atom (a : Atom) (rest : Hedge Atom Func IVar HVar) :
    stripSusp (.term (.atom a) :: rest) = .atom a :: stripSusp rest := by rfl

@[simp] public theorem stripSusp_cons_abs (a : Atom) (t : Term Atom Func IVar HVar)
    (rest : Hedge Atom Func IVar HVar) :
    stripSusp (.term (.abs a t) :: rest) = .abs a t :: stripSusp rest := by rfl

@[simp] public theorem stripSusp_cons_app (f : Func) (s : Hedge Atom Func IVar HVar)
    (rest : Hedge Atom Func IVar HVar) :
    stripSusp (.term (.app f s) :: rest) = .app f s :: stripSusp rest := by rfl

@[simp] public theorem stripSusp_append (w₁ w₂ : Hedge Atom Func IVar HVar) :
    stripSusp (w₁ ++ w₂) = stripSusp w₁ ++ stripSusp w₂ := by
  induction w₁ with
  | nil => simp
  | cons r rest ih =>
    cases r with
    | hvar _ _ => simp [ih]
    | term t => cases t <;> simp [ih]

/-- Split a suspension-separated hedge `w` into the `2 * (stripSusp w).length + 1` alternating gap
and rigid-term slices `[g₀, [t₁], g₁, ..., [tₙ], gₙ]`, where every gap `gₖ` consists solely of
suspensions (length `≤ 1` whenever `NoConsecSusp w`). -/
public def splitByRigidAux (acc : Hedge Atom Func IVar HVar) :
    Hedge Atom Func IVar HVar → List (Hedge Atom Func IVar HVar)
  | [] => [acc]
  | .hvar π X :: rest => splitByRigidAux (acc ++ [.hvar π X]) rest
  | .term (.ivar π x) :: rest => splitByRigidAux (acc ++ [.term (.ivar π x)]) rest
  | .term t :: rest => acc :: [.term t] :: splitByRigidAux [] rest

/-- Split a hedge `w` into the alternating list of suspension gaps and singleton rigid terms
`[g₀, [t₁], g₁, ..., [tₙ], gₙ]`, starting from an empty gap accumulator. -/
public def splitByRigid (w : Hedge Atom Func IVar HVar) : List (Hedge Atom Func IVar HVar) :=
  splitByRigidAux [] w

public theorem splitByRigid_eq_aux (w : Hedge Atom Func IVar HVar) :
    splitByRigid w = splitByRigidAux [] w := by rfl

@[simp] public theorem splitByRigidAux_nil (acc : Hedge Atom Func IVar HVar) :
    splitByRigidAux acc [] = [acc] := by rfl

@[simp] public theorem splitByRigidAux_cons_hvar (acc : Hedge Atom Func IVar HVar)
    (π : AtomPerm Atom) (X : HVar) (rest : Hedge Atom Func IVar HVar) :
    splitByRigidAux acc (.hvar π X :: rest) = splitByRigidAux (acc ++ [.hvar π X]) rest := by rfl

@[simp] public theorem splitByRigidAux_cons_ivar (acc : Hedge Atom Func IVar HVar)
    (π : AtomPerm Atom) (x : IVar) (rest : Hedge Atom Func IVar HVar) :
    splitByRigidAux acc (.term (.ivar π x) :: rest) =
      splitByRigidAux (acc ++ [.term (.ivar π x)]) rest := by rfl

@[simp] public theorem splitByRigidAux_cons_atom (acc : Hedge Atom Func IVar HVar)
    (a : Atom) (rest : Hedge Atom Func IVar HVar) :
    splitByRigidAux acc (.term (.atom a) :: rest) =
      acc :: [.term (.atom a)] :: splitByRigidAux [] rest := by rfl

@[simp] public theorem splitByRigidAux_cons_abs (acc : Hedge Atom Func IVar HVar)
    (a : Atom) (t : Term Atom Func IVar HVar) (rest : Hedge Atom Func IVar HVar) :
    splitByRigidAux acc (.term (.abs a t) :: rest) =
      acc :: [.term (.abs a t)] :: splitByRigidAux [] rest := by rfl

@[simp] public theorem splitByRigidAux_cons_app (acc : Hedge Atom Func IVar HVar)
    (f : Func) (s rest : Hedge Atom Func IVar HVar) :
    splitByRigidAux acc (.term (.app f s) :: rest) =
      acc :: [.term (.app f s)] :: splitByRigidAux [] rest := by rfl

public theorem splitByRigidAux_length (acc w : Hedge Atom Func IVar HVar) :
    (splitByRigidAux acc w).length = 2 * (stripSusp w).length + 1 := by
  induction w generalizing acc with
  | nil => simp [splitByRigidAux]
  | cons r rest ih =>
    cases r with
    | hvar _ _ => simp [splitByRigidAux, ih]
    | term t =>
      cases t with
      | ivar _ _ => simp [splitByRigidAux, ih]
      | atom _ | abs _ _ | app _ _ =>
        simp only [splitByRigidAux, stripSusp, List.length_cons, ih]
        omega

public theorem splitByRigid_length (w : Hedge Atom Func IVar HVar) :
    (splitByRigid w).length = 2 * (stripSusp w).length + 1 :=
  splitByRigidAux_length [] w

public theorem splitByRigidAux_flatMap (acc w : Hedge Atom Func IVar HVar) :
    (splitByRigidAux acc w).flatMap id = acc ++ w := by
  induction w generalizing acc with
  | nil => simp [splitByRigidAux]
  | cons r rest ih =>
    cases r with
    | hvar _ _ => simp [splitByRigidAux, ih, List.append_assoc]
    | term t =>
      cases t with
      | ivar _ _ => simp [splitByRigidAux, ih, List.append_assoc]
      | atom _ | abs _ _ | app _ _ =>
        simp [splitByRigidAux, ih]

public theorem splitByRigid_flatMap (w : Hedge Atom Func IVar HVar) :
    (splitByRigid w).flatMap id = w := by
  simpa [splitByRigid] using splitByRigidAux_flatMap [] w

public theorem splitByRigidAux_even_susp (acc w : Hedge Atom Func IVar HVar)
    (hacc : ∀ r ∈ acc, r.isSuspension) (k : ℕ) (hk : k ≤ (stripSusp w).length) :
    ∀ r ∈ (splitByRigidAux acc w)[2 * k]'(by rw [splitByRigidAux_length]; omega),
      r.isSuspension := by
  induction w generalizing acc k with
  | nil =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa using hk)
    subst hk0; simpa [splitByRigidAux] using hacc
  | cons r rest ih =>
    cases r with
    | hvar π X =>
      simp only [splitByRigidAux]
      exact ih (acc ++ [.hvar π X]) (fun r' hr' ↦ by
        rcases List.mem_append.mp hr' with h1 | h2
        · exact hacc r' h1
        · rcases List.mem_singleton.mp h2 with rfl; trivial) k (by simpa using hk)
    | term t =>
      cases t with
      | ivar π x =>
        simp only [splitByRigidAux]
        exact ih (acc ++ [.term (.ivar π x)]) (fun r' hr' ↦ by
          rcases List.mem_append.mp hr' with h1 | h2
          · exact hacc r' h1
          · rcases List.mem_singleton.mp h2 with rfl; trivial) k (by simpa using hk)
      | atom _ | abs _ _ | app _ _ =>
        cases k with
        | zero => simpa [splitByRigidAux] using hacc
        | succ k' =>
          have hk' : k' ≤ (stripSusp rest).length := by simpa using hk
          have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
          simp only [splitByRigidAux, hidx, List.getElem_cons_succ]
          exact ih [] (fun _ h ↦ (List.not_mem_nil h).elim) k' hk'

public theorem splitByRigidAux_even_len_le_one (acc w : Hedge Atom Func IVar HVar)
    (hacc : ∀ r ∈ acc, r.isSuspension) (hno : NoConsecSusp (acc ++ w))
    (k : ℕ) (hk : k ≤ (stripSusp w).length) :
    ((splitByRigidAux acc w)[2 * k]'(by rw [splitByRigidAux_length]; omega)).length ≤ 1 := by
  have hacc_le : acc.length ≤ 1 := by
    rcases acc with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
    · simp
    · simp
    · rw [List.cons_append, List.cons_append, noConsecSusp_cons_cons] at hno
      exact (hno.1 ⟨hacc a₁ (by simp), hacc a₂ (by simp)⟩).elim
  induction w generalizing acc k with
  | nil =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa using hk)
    subst hk0; simpa [splitByRigidAux] using hacc_le
  | cons r rest ih =>
    cases r with
    | hvar π X =>
      have hno' : NoConsecSusp ((acc ++ [.hvar π X]) ++ rest) := by
        simpa [List.append_assoc] using hno
      have hacc' : ∀ r' ∈ acc ++ [.hvar π X], r'.isSuspension := fun r' hr' ↦ by
        rcases List.mem_append.mp hr' with h1 | h2
        · exact hacc r' h1
        · rcases List.mem_singleton.mp h2 with rfl; trivial
      have hle' : (acc ++ [HedgeElem.hvar π X]).length ≤ 1 := by
        rcases acc with _ | ⟨a₁, rest'⟩
        · simp
        · simp only [List.cons_append] at hno
          rcases rest' with _ | ⟨a₂, rest''⟩
          · rw [List.nil_append, noConsecSusp_cons_cons] at hno
            exact (hno.1 ⟨hacc a₁ (by simp), trivial⟩).elim
          · simp only [List.cons_append, noConsecSusp_cons_cons] at hno
            exact (hno.1 ⟨hacc a₁ (by simp), hacc a₂ (by simp)⟩).elim
      exact ih (acc ++ [.hvar π X]) hacc' hno' k (by simpa using hk) hle'
    | term t =>
      cases t with
      | ivar π x =>
        have hno' : NoConsecSusp ((acc ++ [.term (.ivar π x)]) ++ rest) := by
          simpa [List.append_assoc] using hno
        have hacc' : ∀ r' ∈ acc ++ [.term (.ivar π x)], r'.isSuspension := fun r' hr' ↦ by
          rcases List.mem_append.mp hr' with h1 | h2
          · exact hacc r' h1
          · rcases List.mem_singleton.mp h2 with rfl; trivial
        have hle' : (acc ++ [HedgeElem.term (Term.ivar π x)]).length ≤ 1 := by
          rcases acc with _ | ⟨a₁, rest'⟩
          · simp
          · simp only [List.cons_append] at hno
            rcases rest' with _ | ⟨a₂, rest''⟩
            · rw [List.nil_append, noConsecSusp_cons_cons] at hno
              exact (hno.1 ⟨hacc a₁ (by simp), trivial⟩).elim
            · simp only [List.cons_append, noConsecSusp_cons_cons] at hno
              exact (hno.1 ⟨hacc a₁ (by simp), hacc a₂ (by simp)⟩).elim
        exact ih (acc ++ [.term (.ivar π x)]) hacc' hno' k (by simpa using hk) hle'
      | atom a | abs a _ | app a _ =>
        cases k with
        | zero => simpa [splitByRigidAux] using hacc_le
        | succ k' =>
          have hk' : k' ≤ (stripSusp rest).length := by simpa using hk
          have hno_rest : NoConsecSusp ([] ++ rest) := by
            have htail : ∀ (l₁ l₂ : Hedge Atom Func IVar HVar),
                NoConsecSusp (l₁ ++ l₂) → NoConsecSusp l₂ := by
              intro l₁
              induction l₁ with
              | nil => intro _ h; exact h
              | cons u l₁' ihl =>
                intro l₂ h
                cases h1 : l₁' ++ l₂ with
                | nil =>
                  have h2 : l₂ = [] := (List.append_eq_nil_iff.mp h1).2
                  subst h2; simp
                | cons v vs =>
                  rw [List.cons_append, h1, noConsecSusp_cons_cons] at h
                  exact ihl l₂ (h1 ▸ h.2)
            exact htail (acc ++ [.term _]) rest (by simpa [List.append_assoc] using hno)
          have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
          simp only [splitByRigidAux, hidx, List.getElem_cons_succ]
          exact ih [] (fun _ h ↦ (List.not_mem_nil h).elim) hno_rest k' hk' (by simp)

public theorem splitByRigidAux_odd_eq (acc w : Hedge Atom Func IVar HVar)
    (k : ℕ) (hk : k < (stripSusp w).length) :
    (splitByRigidAux acc w)[2 * k + 1]'(by rw [splitByRigidAux_length]; omega) =
      [.term (stripSusp w)[k]] := by
  induction w generalizing acc k with
  | nil => simp at hk
  | cons r rest ih =>
    cases r with
    | hvar _ _ => exact ih _ k (by simpa using hk)
    | term t =>
      cases t with
      | ivar _ _ => exact ih _ k (by simpa using hk)
      | atom _ | abs _ _ | app _ _ =>
        cases k with
        | zero => simp [splitByRigidAux]
        | succ k' =>
          have hk' : k' < (stripSusp rest).length := by simpa using hk
          have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
          simp only [splitByRigidAux, hidx, List.getElem_cons_succ]
          exact ih [] k' hk'

/-- Inductive structural witness for **Definition 3** (`def:r-generalization`): `σ₁, σ₂` match
`w` to `s, q` modulo `Δ, Δ'` along alignments selected by `R`, with no consecutive suspensions and
recursive rigid alignment inside every matched application and abstraction. -/
public inductive IsRAlignedWith [DecidableEq Atom]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ Δ' : FreshCtx Atom IVar HVar)
    (σ₁ σ₂ : Subst Atom Func IVar HVar) :
    Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar →
    Hedge Atom Func IVar HVar → Prop
  | empty (s q w : Hedge Atom Func IVar HVar) :
      (∀ al ∈ R.aligns (hseq s) (hseq q), al = []) →
      NoConsecSusp w → stripSusp w = [] →
      AlphaEqHedge Δ (σ₁.applyHedge w) s →
      AlphaEqHedge Δ' (σ₂.applyHedge w) q →
      IsRAlignedWith A R Δ Δ' σ₁ σ₂ s q w
  | aligned (s q w : Hedge Atom Func IVar HVar) (al : List (ℕ × ℕ)) :
      al ∈ R.aligns (hseq s) (hseq q) →
      NoConsecSusp w →
      (hlen : (stripSusp w).length = al.length) →
      (∀ (k : ℕ) (hk : k ≤ al.length),
        AlphaEqHedge Δ
          (σ₁.applyHedge ((splitByRigid w)[2 * k]'(by rw [splitByRigid_length, hlen]; omega)))
          ((alignPieces al s q)[2 * k]'(by rw [alignPieces_length]; omega)).1 ∧
        AlphaEqHedge Δ'
          (σ₂.applyHedge ((splitByRigid w)[2 * k]'(by rw [splitByRigid_length, hlen]; omega)))
          ((alignPieces al s q)[2 * k]'(by rw [alignPieces_length]; omega)).2) →
      (∀ (k : ℕ) (hk : k < al.length),
        let t := (stripSusp w)[k]'(by rw [hlen]; exact hk)
        ∃ (hi : al[k].1 < s.length) (hj : al[k].2 < q.length),
          headTerm t = headElem (s[al[k].1]'hi) ∧
          AlphaEqHedge Δ (σ₁.applyHedge [.term t]) [s[al[k].1]'hi] ∧
          AlphaEqHedge Δ' (σ₂.applyHedge [.term t]) [q[al[k].2]'hj] ∧
          (∀ f w_k, t = .app f w_k →
            ∃ s_k q_k, s[al[k].1]'hi = .term (.app f s_k) ∧
              q[al[k].2]'hj = .term (.app f q_k)) ∧
          (∀ a w_k, t = .abs a w_k →
            ∃ b b' s_k q_k, s[al[k].1]'hi = .term (.abs b s_k) ∧
              q[al[k].2]'hj = .term (.abs b' q_k))) →
      (∀ (k : ℕ) (hk : k < al.length) (hi : al[k].1 < s.length) (hj : al[k].2 < q.length)
          (f : Func) (w_k s_k q_k : Hedge Atom Func IVar HVar),
        (stripSusp w)[k]'(by rw [hlen]; exact hk) = .app f w_k →
        s[al[k].1]'hi = .term (.app f s_k) →
        q[al[k].2]'hj = .term (.app f q_k) →
        IsRAlignedWith A R Δ Δ' σ₁ σ₂ s_k q_k w_k) →
      (∀ (k : ℕ) (hk : k < al.length) (hi : al[k].1 < s.length) (hj : al[k].2 < q.length)
          (a b b' : Atom) (w_k s_k q_k : Term Atom Func IVar HVar),
        (stripSusp w)[k]'(by rw [hlen]; exact hk) = .abs a w_k →
        s[al[k].1]'hi = .term (.abs b s_k) →
        q[al[k].2]'hj = .term (.abs b' q_k) →
        IsRAlignedWith A R Δ Δ' σ₁ σ₂
          [.term (permActTerm (AtomPerm.swap a b) s_k)]
          [.term (permActTerm (AtomPerm.swap a b') q_k)]
          [.term w_k]) →
      IsRAlignedWith A R Δ Δ' σ₁ σ₂ s q w

/-- **Definition 3 (`def:r-generalization`)**: An `A`-based term-in-context `G` is an `A`-based
`R`-generalization of `T` and `U` iff it is `A`-based and witnessed by matching substitutions
`σ₁, σ₂` satisfying freshness preservation and `IsRAlignedWith`. -/
public def IsRGeneralization [DecidableEq Atom]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  G.IsBasedOn A ∧
  ∃ σ₁ σ₂ : Subst Atom Func IVar HVar,
    (∀ p ∈ G.ctx, FreshHedge T.ctx p.1 (σ₁.applyVar p.2)) ∧
    (∀ p ∈ G.ctx, FreshHedge U.ctx p.1 (σ₂.applyVar p.2)) ∧
    IsRAlignedWith A R T.ctx U.ctx σ₁ σ₂ T.term U.term G.term

public theorem isRGeneralization_iff [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {T U G : TermInCtx Atom Func IVar HVar} :
    IsRGeneralization A R T U G ↔
      G.IsBasedOn A ∧
      ∃ σ₁ σ₂ : Subst Atom Func IVar HVar,
        (∀ p ∈ G.ctx, FreshHedge T.ctx p.1 (σ₁.applyVar p.2)) ∧
        (∀ p ∈ G.ctx, FreshHedge U.ctx p.1 (σ₂.applyVar p.2)) ∧
        IsRAlignedWith A R T.ctx U.ctx σ₁ σ₂ T.term U.term G.term := Iff.rfl

public theorem isRAlignedWith_alphaEq [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ Δ' : FreshCtx Atom IVar HVar} {σ₁ σ₂ : Subst Atom Func IVar HVar}
    {s q w : Hedge Atom Func IVar HVar}
    (h : IsRAlignedWith A R Δ Δ' σ₁ σ₂ s q w) :
    AlphaEqHedge Δ (σ₁.applyHedge w) s ∧ AlphaEqHedge Δ' (σ₂.applyHedge w) q := by
  cases h with
  | empty _ _ _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
  | aligned _ _ _ al hal _ hlen hgaps hmatch _ _ =>
    have hval := R.valid (hseq s) (hseq q) al hal
    have hbnd : ∀ p ∈ al, p.1 < s.length ∧ p.2 < q.length := fun p hp ↦ by
      rcases hval.2.2 p hp with ⟨h₁, h₂, _, _⟩
      exact ⟨by simpa using h₁, by simpa using h₂⟩
    have hflat_s : (alignPieces al s q).flatMap Prod.fst = s :=
      alignPieces_flatMap_fst al s q hval.1 (fun p hp ↦ (hbnd p hp).1)
    have hflat_q : (alignPieces al s q).flatMap Prod.snd = q :=
      alignPieces_flatMap_snd al s q hval.2.1 (fun p hp ↦ (hbnd p hp).2)
    have hflat_w : (splitByRigid w).flatMap id = w := splitByRigid_flatMap w
    have hlen_eq : (splitByRigid w).length = (alignPieces al s q).length := by
      rw [splitByRigid_length, alignPieces_length, hlen]
    have hpiece : ∀ (m : ℕ) (hm : m < (splitByRigid w).length),
        AlphaEqHedge Δ (σ₁.applyHedge (splitByRigid w)[m])
          ((alignPieces al s q)[m]'(by rw [← hlen_eq]; exact hm)).1 ∧
        AlphaEqHedge Δ' (σ₂.applyHedge (splitByRigid w)[m])
          ((alignPieces al s q)[m]'(by rw [← hlen_eq]; exact hm)).2 := by
      intro m hm
      obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
      · have hk : k ≤ al.length := by rw [splitByRigid_length, hlen] at hm; omega
        exact hgaps k hk
      · have hk : k < al.length := by rw [splitByRigid_length, hlen] at hm; omega
        have hw : (splitByRigid w)[2 * k + 1]'hm =
            [.term ((stripSusp w)[k]'(by rw [hlen]; exact hk))] :=
          splitByRigidAux_odd_eq [] w k (by rw [hlen]; exact hk)
        have hp : (alignPieces al s q)[2 * k + 1]'(by rw [← hlen_eq]; exact hm) =
            ([s[al[k].1]'(hbnd al[k] (List.getElem_mem hk)).1],
             [q[al[k].2]'(hbnd al[k] (List.getElem_mem hk)).2]) :=
          alignPieces_getElem_odd al s q hbnd k hk
        rw [hw, hp]
        rcases hmatch k hk with ⟨_, _, _, h1, h2, _, _⟩
        exact ⟨h1, h2⟩
    have hflatMap_apply : ∀ (σ : Subst Atom Func IVar HVar) (ls : List (Hedge Atom Func IVar HVar)),
        σ.applyHedge (ls.flatMap id) = (ls.map σ.applyHedge).flatMap id := by
      intro σ ls
      induction ls with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, id_eq, Subst.applyHedge_append, List.map_cons, ih]
    have hfold : ∀ (Δ₀ : FreshCtx Atom IVar HVar) (ls₁ ls₂ : List (Hedge Atom Func IVar HVar)),
        (hl : ls₁.length = ls₂.length) →
        (∀ m (hm : m < ls₁.length), AlphaEqHedge Δ₀ ls₁[m] (ls₂[m]'(by rw [← hl]; exact hm))) →
        AlphaEqHedge Δ₀ (ls₁.flatMap id) (ls₂.flatMap id) := by
      intro Δ₀ ls₁
      induction ls₁ with
      | nil =>
        intro ls₂ hl _
        have hnil := List.eq_nil_of_length_eq_zero hl.symm; subst hnil; simp
      | cons a₁ t₁ ih =>
        intro ls₂ hl hpt
        rcases ls₂ with _ | ⟨a₂, t₂⟩; · simp at hl
        simp only [List.flatMap_cons, id_eq]
        exact alphaEqHedge_append (hpt 0 (by simp))
          (ih t₂ (by simpa using hl) (fun m hm ↦ hpt (m + 1) (Nat.add_lt_add_right hm 1)))
    have hfst_map : ((alignPieces al s q).map Prod.fst).flatMap id =
        (alignPieces al s q).flatMap Prod.fst := by
      rw [List.flatMap_map]; rfl
    have hsnd_map : ((alignPieces al s q).map Prod.snd).flatMap id =
        (alignPieces al s q).flatMap Prod.snd := by
      rw [List.flatMap_map]; rfl
    constructor
    · rw [← hflat_w, hflatMap_apply, ← hflat_s, ← hfst_map]
      refine hfold Δ _ _ (by simp [hlen_eq]) (fun m hm ↦ ?_)
      have hm' : m < (splitByRigid w).length := by simpa using hm
      simpa [List.getElem_map] using (hpiece m hm').1
    · rw [← hflat_w, hflatMap_apply, ← hflat_q, ← hsnd_map]
      refine hfold Δ' _ _ (by simp [hlen_eq]) (fun m hm ↦ ?_)
      have hm' : m < (splitByRigid w).length := by simpa using hm
      simpa [List.getElem_map] using (hpiece m hm').2

/-- Every `A`-based `R`-generalization is in particular an `A`-based generalization. -/
public theorem isRGeneralization_to_isABasedGeneralization [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {T U G : TermInCtx Atom Func IVar HVar}
    (h : IsRGeneralization A R T U G) :
    IsABasedGeneralization A T U G := by
  rcases h with ⟨hA, σ₁, σ₂, hf₁, hf₂, hal⟩
  rcases isRAlignedWith_alphaEq hal with ⟨heq₁, heq₂⟩
  rw [isABasedGeneralization_iff, isGeneralization_iff, moreGeneral_iff, moreGeneral_iff]
  exact ⟨hA, ⟨σ₁, hf₁, heq₁⟩, ⟨σ₂, hf₂, heq₂⟩⟩

/-- An `A`-based `R`-lgg of `T` and `U` is a minimal (least general) `A`-based `R`-generalization
under `⪯` (Section 5). -/
public def IsRLGG [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  IsRGeneralization A R T U G ∧
  ∀ G', IsRGeneralization A R T U G' → ¬ StrictlyMoreGeneral G G'

end Def3

end Papers.arxiv_2509_25023
