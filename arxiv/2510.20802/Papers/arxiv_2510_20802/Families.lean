module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.Distinguishability
public import Papers.arxiv_2510_20802.ReverseSymmetry
import Mathlib.Data.Fintype.Option

/-!
# Long-Refinement String Notation, Sporadic Graphs, and Infinite Families

This module defines all graph constructions appearing in Sections 2, 3, 5, and 6 of Sandra Kiefer
and T. Devini de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement*
(`arXiv:2510.20802`), under standard Lean axioms:

* Computable `LRTemplate` constructor `mkLRTemplate` and singleton-permutation isomorphism
  combinators `LRTemplate.isoOfSingEquiv`, `LRTemplate.isoOfNoSing`, `LRTemplate.isoOfOneSing`.
* **Notation 2.2 / 5.1** (`notation:23-intro`, `notation:23`): the `7`-letter long-refinement
  alphabet `LRSymbol` (`{S, X, X_2, 0, 0_2, 1, 1_2}`), `stringTemplate`, `stringGraph`, and all
  `6` even-order (`evenLR23_1..6`, `IsEvenLR23String`) and `5` odd-order (`oddLR23_1..5`,
  `IsOddLR23String`) long-refinement string families for `deg(G) = {2, 3}`.
* **Observation 3.3** (`main.tex:515-521`): degree-2 cone extension `coneGraph` / `coneOverEven5`.
* The `6` infinite `deg(G) = {3, 4}` families of Tables 1–3 (`table1Col1`, `table1Col2`,
  `table2Col1`, `table2Col2`, `table3Col1`, `table3Col2`, `IsInfiniteDeg34Template`).
* The unique `deg(G) = {1, 3}` graph `graphDeg13`, the `16` sporadic `deg(G) = {2, 4}` templates
  `sporadicDeg24 : Fin 16 → LRTemplate` (`0..11` corresponding to the 12 Figures of Theorem 6.4,
  `12` to `fig:d=l-deg34-13A`, and `13..15` to the remaining three sporadic `{2, 4}` graphs), and
  the `15` sporadic `deg(G) = {3, 4}` templates `sporadicDeg34 : Fin 15 → LRTemplate` (`0..6`
  corresponding to the 7 `{3, 4}` Figures of Theorem 6.5 and `7..14` to the remaining eight
  sporadic `{3, 4}` graphs), plus concrete literal table / string witnesses for
  `README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-! ### Isomorphism invariance of `IsLongRefinement` and computable `mkLRTemplate` -/

/-- Graph isomorphisms preserve `IsLongRefinement`. -/
theorem isLongRefinement_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) (hG : IsLongRefinement G) : IsLongRefinement H :=
  (PaperLib.SimpleGraph.isLongRefinement_iff_of_iso e).1 hG

/-- Computable constructor building an `LRTemplate` from explicit index lists, automatically
symmetrizing `k22` and `se` and masking out forbidden `pairK22` / diagonal `singEdge` entries. -/
@[expose] def mkLRTemplate (nP nS a b : ℕ) (intr : List ℕ)
    (k22 sp se : List (ℕ × ℕ)) : LRTemplate where
  nP := nP
  nS := nS
  a := a
  b := b
  internalEdge i := decide (i.1 ∈ intr)
  pairK22 i j :=
    if (i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1) ∨ (i.1 = 0 ∧ (j.1 = a ∨ j.1 = b)) ∨
        (j.1 = 0 ∧ (i.1 = a ∨ i.1 = b)) then false
    else decide ((i.1, j.1) ∈ k22 ∨ (j.1, i.1) ∈ k22)
  singPair s i := decide ((s.1, i.1) ∈ sp)
  singEdge s₁ s₂ :=
    if s₁.1 = s₂.1 then false else decide ((s₁.1, s₂.1) ∈ se ∨ (s₂.1, s₁.1) ∈ se)
  pairK22_symm i j := by
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · simp [or_comm]
  pairK22_clean i j hc := by simp [hc]
  singEdge_symm s₁ s₂ := by
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · simp [or_comm]
  singEdge_irrefl s := by simp

@[simp]
theorem mkLRTemplate_nP (nP nS a b : ℕ) (intr : List ℕ) (k22 sp se : List (ℕ × ℕ)) :
    (mkLRTemplate nP nS a b intr k22 sp se).nP = nP := rfl

@[simp]
theorem mkLRTemplate_nS (nP nS a b : ℕ) (intr : List ℕ) (k22 sp se : List (ℕ × ℕ)) :
    (mkLRTemplate nP nS a b intr k22 sp se).nS = nS := rfl

@[simp]
theorem mkLRTemplate_a (nP nS a b : ℕ) (intr : List ℕ) (k22 sp se : List (ℕ × ℕ)) :
    (mkLRTemplate nP nS a b intr k22 sp se).a = a := rfl

@[simp]
theorem mkLRTemplate_b (nP nS a b : ℕ) (intr : List ℕ) (k22 sp se : List (ℕ × ℕ)) :
    (mkLRTemplate nP nS a b intr k22 sp se).b = b := rfl

theorem mkLRTemplate_intr {nP nS a b : ℕ} {intr : List ℕ} {k22 sp se : List (ℕ × ℕ)}
    {i : ℕ} (hi : i < nP) :
    (mkLRTemplate nP nS a b intr k22 sp se).intr i = decide (i ∈ intr) := by
  simp [LRTemplate.intr_eq_dite, mkLRTemplate, hi]

theorem mkLRTemplate_k22 {nP nS a b : ℕ} {intr : List ℕ} {k22 sp se : List (ℕ × ℕ)}
    {i j : ℕ} (hi : i < nP) (hj : j < nP)
    (hc : ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = a ∨ j = b)) ∨
      (j = 0 ∧ (i = a ∨ i = b)))) :
    (mkLRTemplate nP nS a b intr k22 sp se).k22 i j =
      decide ((i, j) ∈ k22 ∨ (j, i) ∈ k22) := by
  simp only [LRTemplate.k22_eq_dite, mkLRTemplate, hi, hj, and_self, ↓reduceDIte, hc, ↓reduceIte]

theorem mkLRTemplate_sp {nP nS a b : ℕ} {intr : List ℕ} {k22 sp se : List (ℕ × ℕ)}
    (s : Fin nS) {i : ℕ} (hi : i < nP) :
    (mkLRTemplate nP nS a b intr k22 sp se).sp s i = decide ((s.1, i) ∈ sp) := by
  simp [LRTemplate.sp_eq_dite, mkLRTemplate, hi]

theorem mkLRTemplate_singEdge {nP nS a b : ℕ} {intr : List ℕ} {k22 sp se : List (ℕ × ℕ)}
    {s₁ s₂ : Fin nS} (hne : s₁.1 ≠ s₂.1) :
    (mkLRTemplate nP nS a b intr k22 sp se).singEdge s₁ s₂ =
      decide ((s₁.1, s₂.1) ∈ se ∨ (s₂.1, s₁.1) ∈ se) := by
  simp [mkLRTemplate, hne]

/-- Construct an isomorphism `T₁.toGraph ≃g T₂.toGraph` from equal pair parameters and a bijection
`σ : Fin T₁.nS ≃ Fin T₂.nS` on singletons preserving `intr`, `k22`, `sp`, and `singEdge`. -/
def LRTemplate.isoOfSingEquiv {T₁ T₂ : LRTemplate} (hP : T₁.nP = T₂.nP)
    (ha : T₁.a = T₂.a) (hb : T₁.b = T₂.b) (σ : Fin T₁.nS ≃ Fin T₂.nS)
    (hint : ∀ i < T₁.nP, T₁.intr i = T₂.intr i)
    (hk22 : ∀ i < T₁.nP, ∀ j < T₁.nP, T₁.k22 i j = T₂.k22 i j)
    (hsp : ∀ (s : Fin T₁.nS) (i : ℕ), i < T₁.nP → T₁.sp s i = T₂.sp (σ s) i)
    (hse : ∀ s₁ s₂ : Fin T₁.nS, T₁.singEdge s₁ s₂ = T₂.singEdge (σ s₁) (σ s₂)) :
    T₁.toGraph ≃g T₂.toGraph where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr (finCongr hP) (Equiv.refl Bool)) σ
  map_rel_iff' {x y} := by
    have hfc : ∀ k : Fin T₁.nP, (⟨k.1, hP ▸ k.2⟩ : Fin T₂.nP) = k.cast hP :=
      fun _ ↦ Fin.ext rfl
    have hadj : ∀ u v : LRVertex T₁,
        T₂.adjBool
          (Equiv.sumCongr (Equiv.prodCongr (finCongr hP) (Equiv.refl Bool)) σ u)
          (Equiv.sumCongr (Equiv.prodCongr (finCongr hP) (Equiv.refl Bool)) σ v) =
        T₁.adjBool u v := by
      intro u v
      rcases u with ⟨i, β₁⟩ | s₁ <;> rcases v with ⟨j, β₂⟩ | s₂
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply,
          finCongr_apply, Equiv.refl_apply, LRTemplate.adjBool_eq_match, Fin.val_cast, ← ha, ← hb]
        have hi2 : i.1 < T₂.nP := hP ▸ i.2
        have hj2 : j.1 < T₂.nP := hP ▸ j.2
        have hi_eq : T₂.internalEdge (i.cast hP) = T₁.internalEdge i := by
          rw [← hfc i]; simpa [LRTemplate.intr_eq_dite, i.2, hi2] using (hint i.1 i.2).symm
        have hk_eq : T₂.pairK22 (i.cast hP) (j.cast hP) = T₁.pairK22 i j := by
          rw [← hfc i, ← hfc j]
          simpa [LRTemplate.k22_eq_dite, i.2, j.2, hi2, hj2] using (hk22 i.1 i.2 j.1 j.2).symm
        rw [hi_eq, hk_eq]
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.prodCongr_apply,
          Prod.map_apply, finCongr_apply, Equiv.refl_apply, LRTemplate.adjBool_eq_match]
        have hi2 : i.1 < T₂.nP := hP ▸ i.2
        rw [← hfc i]; simpa [LRTemplate.sp_eq_dite, i.2, hi2] using (hsp s₂ i.1 i.2).symm
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.prodCongr_apply,
          Prod.map_apply, finCongr_apply, Equiv.refl_apply, LRTemplate.adjBool_eq_match]
        have hj2 : j.1 < T₂.nP := hP ▸ j.2
        rw [← hfc j]; simpa [LRTemplate.sp_eq_dite, j.2, hj2] using (hsp s₁ j.1 j.2).symm
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, LRTemplate.adjBool_eq_match]
        exact (hse s₁ s₂).symm
    change T₂.adjBool _ _ = true ∧ T₂.adjBool _ _ = true ↔
      T₁.adjBool x y = true ∧ T₁.adjBool y x = true
    rw [hadj x y, hadj y x]

/-- Specialization of `isoOfSingEquiv` when `T₁.nS = 0` and `T₂.nS = 0`. -/
def LRTemplate.isoOfNoSing {T₁ T₂ : LRTemplate} (hP : T₁.nP = T₂.nP)
    (hS₁ : T₁.nS = 0) (hS₂ : T₂.nS = 0) (ha : T₁.a = T₂.a) (hb : T₁.b = T₂.b)
    (hint : ∀ i < T₁.nP, T₁.intr i = T₂.intr i)
    (hk22 : ∀ i < T₁.nP, ∀ j < T₁.nP, T₁.k22 i j = T₂.k22 i j) :
    T₁.toGraph ≃g T₂.toGraph :=
  T₁.isoOfSingEquiv hP ha hb (finCongr (hS₁.trans hS₂.symm)) hint hk22
    (fun s ↦ by exfalso; have := s.2; omega)
    (fun s ↦ by exfalso; have := s.2; omega)

/-- Specialization of `isoOfSingEquiv` when `T₁.nS = 1` and `T₂.nS = 1`. -/
def LRTemplate.isoOfOneSing {T₁ T₂ : LRTemplate} (hP : T₁.nP = T₂.nP)
    (hS₁ : T₁.nS = 1) (hS₂ : T₂.nS = 1) (ha : T₁.a = T₂.a) (hb : T₁.b = T₂.b)
    (hint : ∀ i < T₁.nP, T₁.intr i = T₂.intr i)
    (hk22 : ∀ i < T₁.nP, ∀ j < T₁.nP, T₁.k22 i j = T₂.k22 i j)
    (hsp : ∀ i < T₁.nP, T₁.sp ⟨0, by omega⟩ i = T₂.sp ⟨0, by omega⟩ i) :
    T₁.toGraph ≃g T₂.toGraph :=
  T₁.isoOfSingEquiv hP ha hb (finCongr (hS₁.trans hS₂.symm)) hint hk22
    (fun s i hi ↦ by
      have hs : s = ⟨0, by omega⟩ := Fin.ext (by have := s.2; omega)
      have hcast : finCongr (hS₁.trans hS₂.symm) s = ⟨0, by omega⟩ :=
        Fin.ext (by have := s.2; simp; omega)
      rw [hcast, hs]; exact hsp i hi)
    (fun s₁ s₂ ↦ by
      have h1 : s₁ = s₂ := Fin.ext (by have := s₁.2; have := s₂.2; omega)
      rw [h1, T₁.singEdge_irrefl, T₂.singEdge_irrefl])

/-! ### Notation 2.2 / 5.1: Long-refinement string representation for `deg(G) = {2, 3}` -/

/-- The `7`-letter alphabet `Σ = {S, X, X_2, 0, 0_2, 1, 1_2}` for long-refinement strings
(Notation 2.2, `main.tex:155-170`; Notation 5.1, `main.tex:894-907`). -/
inductive LRSymbol : Type
  | S
  | X
  | X2
  | d0
  | d0_2
  | d1
  | d1_2
  deriving DecidableEq, Repr

/-- Whether an `LRSymbol` indicates adjacency to the unique singleton (`X_2`, `0_2`, `1_2`). -/
@[expose] def LRSymbol.hasSing : LRSymbol → Bool
  | .X2 | .d0_2 | .d1_2 => true
  | _ => false

theorem LRSymbol.hasSing_eq_cases (c : LRSymbol) :
    c.hasSing = match c with | .X2 | .d0_2 | .d1_2 => true | _ => false := by cases c <;> rfl

/-- Whether an `LRSymbol` marks one of the two split pairs `{P_a, P_b}` (`X` or `X_2`). -/
@[expose] def LRSymbol.isX : LRSymbol → Bool
  | .X | .X2 => true
  | _ => false

theorem LRSymbol.isX_eq_cases (c : LRSymbol) :
    c.isX = match c with | .X | .X2 => true | _ => false := by cases c <;> rfl

/-- Indices of `X`/`X_2` letters in a word `w : List LRSymbol`. -/
@[expose] def lrStringXPositions (w : List LRSymbol) : List ℕ :=
  (List.range w.length).filter fun i ↦ match w[i]? with | some c => c.isX | none => false

theorem lrStringXPositions_eq_filter (w : List LRSymbol) :
    lrStringXPositions w =
      (List.range w.length).filter fun i ↦ match w[i]? with | some c => c.isX | none => false := rfl

/-- Internal-edge rule induced by a letter `c : LRSymbol` at position `i` of a word of length
`len`: `S`, `X_2`, and `0_2` have no internal edge; `1` always has an internal edge; and `X`, `0`,
and `1_2` have an internal edge iff `i` is the final pair `len - 1` (compensating for the missing
successor matching `P_i ~ P_{i+1}` so that pair degrees stay in `{2, 3}`). -/
@[expose] def LRSymbol.internalAt (c : LRSymbol) (i len : ℕ) : Bool :=
  match c with
  | .S | .X2 | .d0_2 => false
  | .d1 => true
  | .X | .d0 | .d1_2 => decide (i + 1 = len)

theorem LRSymbol.internalAt_eq_cases (c : LRSymbol) (i len : ℕ) :
    c.internalAt i len =
      match c with
      | .S | .X2 | .d0_2 => false
      | .d1 => true
      | .X | .d0 | .d1_2 => decide (i + 1 = len) := rfl

/-- Syntactic well-formedness of a long-refinement string `w` (`w[0] = S`, exactly two `X`/`X_2`
positions `2 ≤ a < b < |w|`, `S` occurs only at index `0`, and at most one singleton letter). -/
@[expose] def ValidLRString (w : List LRSymbol) : Prop :=
  4 ≤ w.length ∧
  w[0]? = some .S ∧
  (∀ i, 0 < i → i < w.length → w[i]? ≠ some .S) ∧
  (lrStringXPositions w).length = 2 ∧
  (w.filter LRSymbol.hasSing).length ≤ 1

/-- Canonical `LRTemplate` represented by a long-refinement string `w` (`G(Ξ)` in `main.tex:172,
909`). -/
@[expose] def stringTemplate (w : List LRSymbol) : LRTemplate where
  nP := w.length
  nS := if w.any LRSymbol.hasSing then 1 else 0
  a := (lrStringXPositions w)[0]?.getD 0
  b := (lrStringXPositions w)[1]?.getD 0
  internalEdge i := (w[i.1]'i.2).internalAt i.1 w.length
  pairK22 _ _ := false
  singPair _ i := (w[i.1]'i.2).hasSing
  singEdge _ _ := false
  pairK22_symm _ _ := rfl
  pairK22_clean _ _ _ := rfl
  singEdge_symm _ _ := rfl
  singEdge_irrefl _ := rfl

theorem stringTemplate_nP (w : List LRSymbol) : (stringTemplate w).nP = w.length := rfl
theorem stringTemplate_nS (w : List LRSymbol) :
    (stringTemplate w).nS = if w.any LRSymbol.hasSing then 1 else 0 := rfl
theorem stringTemplate_a (w : List LRSymbol) :
    (stringTemplate w).a = (lrStringXPositions w)[0]?.getD 0 := rfl
theorem stringTemplate_b (w : List LRSymbol) :
    (stringTemplate w).b = (lrStringXPositions w)[1]?.getD 0 := rfl
theorem stringTemplate_internalEdge (w : List LRSymbol) (i : Fin (stringTemplate w).nP) :
    (stringTemplate w).internalEdge i = (w[i.1]'i.2).internalAt i.1 w.length := rfl
theorem stringTemplate_pairK22 (w : List LRSymbol) (i j : Fin (stringTemplate w).nP) :
    (stringTemplate w).pairK22 i j = false := rfl
theorem stringTemplate_singPair (w : List LRSymbol) (s : Fin (stringTemplate w).nS)
    (i : Fin (stringTemplate w).nP) :
    (stringTemplate w).singPair s i = (w[i.1]'i.2).hasSing := rfl
theorem stringTemplate_singEdge (w : List LRSymbol) (s₁ s₂ : Fin (stringTemplate w).nS) :
    (stringTemplate w).singEdge s₁ s₂ = false := rfl

/-- The finite simple graph `G(w)` represented by a long-refinement string `w : List LRSymbol`. -/
abbrev stringGraph (w : List LRSymbol) : SimpleGraph (LRVertex (stringTemplate w)) :=
  (stringTemplate w).toGraph

/-- Repeated `k`-fold concatenation `(u)^k` of a token word `u : List LRSymbol`. -/
@[expose] def repeatWord : ℕ → List LRSymbol → List LRSymbol
  | 0, _ => []
  | k + 1, u => u ++ repeatWord k u

theorem repeatWord_zero (u : List LRSymbol) : repeatWord 0 u = [] := rfl
theorem repeatWord_succ (k : ℕ) (u : List LRSymbol) :
    repeatWord (k + 1) u = u ++ repeatWord k u := rfl

/-! ### The 6 even-order and 5 odd-order `{2, 3}` string families (Theorem 6.1 / 2.4) -/

/-- Even family 1: `S 0 1 1 X X` (order `12`). -/
@[expose] def evenLR23_1 : List LRSymbol :=
  [.S, .d0, .d1, .d1, .X, .X]

/-- Even family 2: `S 1^k 0 0 1^k X 1 X 1^k 0` (order `6k + 14`). -/
@[expose] def evenLR23_2 (k : ℕ) : List LRSymbol :=
  [.S] ++ List.replicate k .d1 ++ [.d0, .d0] ++ List.replicate k .d1 ++
    [.X, .d1, .X] ++ List.replicate k .d1 ++ [.d0]

theorem evenLR23_2_eq_word (k : ℕ) :
    evenLR23_2 k = [.S] ++ List.replicate k .d1 ++ [.d0, .d0] ++ List.replicate k .d1 ++
      [.X, .d1, .X] ++ List.replicate k .d1 ++ [.d0] := rfl

/-- Even family 3: `S 1^k 1 1 0 0 1^k X X 1^k 0` (order `6k + 16`). -/
@[expose] def evenLR23_3 (k : ℕ) : List LRSymbol :=
  [.S] ++ List.replicate k .d1 ++ [.d1, .d1, .d0, .d0] ++ List.replicate k .d1 ++
    [.X, .X] ++ List.replicate k .d1 ++ [.d0]

theorem evenLR23_3_eq_word (k : ℕ) :
    evenLR23_3 k = [.S] ++ List.replicate k .d1 ++ [.d1, .d1, .d0, .d0] ++ List.replicate k .d1 ++
      [.X, .X] ++ List.replicate k .d1 ++ [.d0] := rfl

/-- Even family 4: `S 1^k 0 0 1 1^k X X 1^k 1 0` (order `6k + 16`). -/
@[expose] def evenLR23_4 (k : ℕ) : List LRSymbol :=
  [.S] ++ List.replicate k .d1 ++ [.d0, .d0, .d1] ++ List.replicate k .d1 ++
    [.X, .X] ++ List.replicate k .d1 ++ [.d1, .d0]

theorem evenLR23_4_eq_word (k : ℕ) :
    evenLR23_4 k = [.S] ++ List.replicate k .d1 ++ [.d0, .d0, .d1] ++ List.replicate k .d1 ++
      [.X, .X] ++ List.replicate k .d1 ++ [.d1, .d0] := rfl

/-- Even family 5: `S 0 1 1 (0 1 1)^k 0 0 (1 1 0)^k X X (0 1 1)^k 0` (order `18k + 18`). -/
@[expose] def evenLR23_5 (k : ℕ) : List LRSymbol :=
  [.S, .d0, .d1, .d1] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0, .d0] ++
    repeatWord k [.d1, .d1, .d0] ++ [.X, .X] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0]

theorem evenLR23_5_eq_word (k : ℕ) :
    evenLR23_5 k = [.S, .d0, .d1, .d1] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0, .d0] ++
      repeatWord k [.d1, .d1, .d0] ++ [.X, .X] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0] := rfl

/-- Even family 6: `S (0 1 1)^k 0 0 (1 1 0)^k 1 X 0 X 1 (0 1 1)^k 0` (order `18k + 18`). -/
@[expose] def evenLR23_6 (k : ℕ) : List LRSymbol :=
  [.S] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0, .d0] ++
    repeatWord k [.d1, .d1, .d0] ++ [.d1, .X, .d0, .X, .d1] ++
    repeatWord k [.d0, .d1, .d1] ++ [.d0]

theorem evenLR23_6_eq_word (k : ℕ) :
    evenLR23_6 k = [.S] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0, .d0] ++
      repeatWord k [.d1, .d1, .d0] ++ [.d1, .X, .d0, .X, .d1] ++
      repeatWord k [.d0, .d1, .d1] ++ [.d0] := rfl

/-- Odd family 1: `S 1_2 1 1 X X` (order `13`). -/
@[expose] def oddLR23_1 : List LRSymbol :=
  [.S, .d1_2, .d1, .d1, .X, .X]

/-- Odd family 2 base case: `S 0 X 1 X_2` (order `11`). -/
@[expose] def oddLR23_2_base : List LRSymbol :=
  [.S, .d0, .X, .d1, .X2]

/-- Odd family 2 general case: `S 1^k 1 0 1 1^k X 1 X 1^k 1_2` (order `6k + 17`). -/
@[expose] def oddLR23_2 (k : ℕ) : List LRSymbol :=
  [.S] ++ List.replicate k .d1 ++ [.d1, .d0, .d1] ++ List.replicate k .d1 ++
    [.X, .d1, .X] ++ List.replicate k .d1 ++ [.d1_2]

theorem oddLR23_2_eq_word (k : ℕ) :
    oddLR23_2 k = [.S] ++ List.replicate k .d1 ++ [.d1, .d0, .d1] ++ List.replicate k .d1 ++
      [.X, .d1, .X] ++ List.replicate k .d1 ++ [.d1_2] := rfl

/-- Odd family 3 base case: `S 1 1 0 X X_2` (order `13`). -/
@[expose] def oddLR23_3_base : List LRSymbol :=
  [.S, .d1, .d1, .d0, .X, .X2]

/-- Odd family 3 general case: `S 1 1 1^k 1 0 1 1^k X X 1^k 1_2` (order `6k + 19`). -/
@[expose] def oddLR23_3 (k : ℕ) : List LRSymbol :=
  [.S, .d1, .d1] ++ List.replicate k .d1 ++ [.d1, .d0, .d1] ++ List.replicate k .d1 ++
    [.X, .X] ++ List.replicate k .d1 ++ [.d1_2]

theorem oddLR23_3_eq_word (k : ℕ) :
    oddLR23_3 k = [.S, .d1, .d1] ++ List.replicate k .d1 ++ [.d1, .d0, .d1] ++
      List.replicate k .d1 ++ [.X, .X] ++ List.replicate k .d1 ++ [.d1_2] := rfl

/-- Odd family 4: `S 1^k 0 1^k 1 X X 1^k 1_2` (order `6k + 13`). -/
@[expose] def oddLR23_4 (k : ℕ) : List LRSymbol :=
  [.S] ++ List.replicate k .d1 ++ [.d0] ++ List.replicate k .d1 ++
    [.d1, .X, .X] ++ List.replicate k .d1 ++ [.d1_2]

theorem oddLR23_4_eq_word (k : ℕ) :
    oddLR23_4 k = [.S] ++ List.replicate k .d1 ++ [.d0] ++ List.replicate k .d1 ++
      [.d1, .X, .X] ++ List.replicate k .d1 ++ [.d1_2] := rfl

/-- Odd family 5: `S (0 1 1)^k 0 0 (1 1 0)^k X 1_2 X (0 1 1)^k 0` (order `18k + 15`). -/
@[expose] def oddLR23_5 (k : ℕ) : List LRSymbol :=
  [.S] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0, .d0] ++
    repeatWord k [.d1, .d1, .d0] ++ [.X, .d1_2, .X] ++
    repeatWord k [.d0, .d1, .d1] ++ [.d0]

theorem oddLR23_5_eq_word (k : ℕ) :
    oddLR23_5 k = [.S] ++ repeatWord k [.d0, .d1, .d1] ++ [.d0, .d0] ++
      repeatWord k [.d1, .d1, .d0] ++ [.X, .d1_2, .X] ++
      repeatWord k [.d0, .d1, .d1] ++ [.d0] := rfl

/-- Predicate characterizing the `6` even-order `{2, 3}` long-refinement string sets of Theorem 6.1
(`thm:classification23`, `main.tex:1586-1596`). -/
@[expose] def IsEvenLR23String (w : List LRSymbol) : Prop :=
  w = evenLR23_1 ∨
  (∃ k, w = evenLR23_2 k) ∨
  (∃ k, w = evenLR23_3 k) ∨
  (∃ k, w = evenLR23_4 k) ∨
  (∃ k, w = evenLR23_5 k) ∨
  (∃ k, w = evenLR23_6 k)

/-- Predicate characterizing the `5` odd-order `{2, 3}` long-refinement string sets of Theorem 6.1
(`thm:classification23`, `main.tex:1598-1607`). -/
@[expose] def IsOddLR23String (w : List LRSymbol) : Prop :=
  w = oddLR23_1 ∨
  w = oddLR23_2_base ∨ (∃ k, w = oddLR23_2 k) ∨
  w = oddLR23_3_base ∨ (∃ k, w = oddLR23_3 k) ∨
  (∃ k, w = oddLR23_4 k) ∨
  (∃ k, w = oddLR23_5 k)

/-- Combined predicate for all `{2, 3}` long-refinement strings of Theorem 6.1. -/
@[expose] def IsLR23String (w : List LRSymbol) : Prop :=
  IsEvenLR23String w ∨ IsOddLR23String w

/-- Non-LR string `S 1 X 1_2 X` mentioned in Lemma 5.14 (`main.tex:1411, 1479`). -/
@[expose] def stringS1X1_2X : List LRSymbol :=
  [.S, .d1, .X, .d1_2, .X]

/-- Non-LR string `S 1 1 X X` mentioned in Lemma 5.15 (`main.tex:1498`). -/
@[expose] def stringS11XX : List LRSymbol :=
  [.S, .d1, .d1, .X, .X]

/-! ### Observation 3.3: Cone extension over degree-`2` vertices -/

/-- Graph obtained from `G : SimpleGraph V` by inserting a fresh vertex `none : Option V` adjacent
precisely to `{some v | p v = true}` (`main.tex:520`). -/
@[expose] def coneGraph {V : Type*} (G : SimpleGraph V) (p : V → Bool) :
    SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some v => p v = true
    | some v, none => p v = true
    | some u, some v => G.Adj u v
  symm := ⟨by rintro (_ | u) (_ | v) h; exacts [h, h, h, h.symm]⟩
  loopless := ⟨by rintro (_ | v) h; exacts [h, G.loopless.irrefl v h]⟩

instance instDecidableRelConeGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → Bool) : DecidableRel (coneGraph G p).Adj
  | none, none => isFalse not_false
  | none, some v => inferInstanceAs (Decidable (p v = true))
  | some v, none => inferInstanceAs (Decidable (p v = true))
  | some u, some v => inferInstanceAs (Decidable (G.Adj u v))

theorem coneGraph_adj_none_none {V : Type*} (G : SimpleGraph V) (p : V → Bool) :
    (coneGraph G p).Adj none none ↔ False := Iff.rfl

theorem coneGraph_adj_none_some {V : Type*} (G : SimpleGraph V) (p : V → Bool) (v : V) :
    (coneGraph G p).Adj none (some v) ↔ p v = true := Iff.rfl

theorem coneGraph_adj_some_none {V : Type*} (G : SimpleGraph V) (p : V → Bool) (v : V) :
    (coneGraph G p).Adj (some v) none ↔ p v = true := Iff.rfl

theorem coneGraph_adj_some_some {V : Type*} (G : SimpleGraph V) (p : V → Bool) (u v : V) :
    (coneGraph G p).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

/-- Cone extension of `evenLR23_5 k` (`n = 18k + 18`, which has `6k + 8` vertices of degree `2`) by
a fresh vertex adjacent to all degree-`2` vertices, realizing `degreeSet = {3, 6k + 8}` for every
`k : ℕ` (Observation 3.3, `main.tex:515-521`). -/
@[expose] def coneOverEven5 (k : ℕ)
  : SimpleGraph (Option (LRVertex (stringTemplate (evenLR23_5 k)))) :=
  coneGraph (stringGraph (evenLR23_5 k))
    (fun v ↦ decide ((stringGraph (evenLR23_5 k)).degree v = 2))

theorem coneOverEven5_eq_coneGraph (k : ℕ) :
    coneOverEven5 k = coneGraph (stringGraph (evenLR23_5 k))
      (fun v ↦ decide ((stringGraph (evenLR23_5 k)).degree v = 2)) := rfl

/-! ### The 6 infinite `deg(G) = {3, 4}` families (Tables 1, 2, 3) -/

/-- Table 1, Column 1 (`tab:adj-list-d=l-34`, `d = ℓ`, `b = a + 1`, `t = 1`, Layout 1B,
`n = k + 1 ≥ 1`, order `6n + 13 = 6k + 19`). -/
@[expose] def table1Col1 (k : ℕ) : LRTemplate :=
  let n := k + 1
  mkLRTemplate (3 * n + 6) 1 (2 * n + 3) (2 * n + 4)
    (List.range' 1 (n - 1) ++ List.range' (n + 3) n ++ List.range' (2 * n + 5) n)
    [(n + 1, 3 * n + 5)]
    [(0, n), (0, n + 2)]
    []

theorem table1Col1_eq_mk (k : ℕ) :
    table1Col1 k =
      let n := k + 1
      mkLRTemplate (3 * n + 6) 1 (2 * n + 3) (2 * n + 4)
        (List.range' 1 (n - 1) ++ List.range' (n + 3) n ++ List.range' (2 * n + 5) n)
        [(n + 1, 3 * n + 5)] [(0, n), (0, n + 2)] [] := rfl

/-- Table 1, Column 2 (`tab:adj-list-d=l-34`, `d = ℓ`, `b = a + 1`, `t = 1`, Layout 1A + `K_3`,
`n ≥ 0`, order `6n + 13`). -/
@[expose] def table1Col2 (n : ℕ) : LRTemplate :=
  mkLRTemplate (3 * n + 6) 1 (2 * n + 3) (2 * n + 4)
    (List.range' 1 (2 * n + 2) ++ List.range' (2 * n + 5) (n + 1))
    []
    [(0, n + 1), (0, 3 * n + 5)]
    []

theorem table1Col2_eq_mk (n : ℕ) :
    table1Col2 n = mkLRTemplate (3 * n + 6) 1 (2 * n + 3) (2 * n + 4)
      (List.range' 1 (2 * n + 2) ++ List.range' (2 * n + 5) (n + 1))
      [] [(0, n + 1), (0, 3 * n + 5)] [] := rfl

/-- Table 2, Column 1 (`tab:adj-list2-d=l-34`, `d = ℓ + 1`, `b = a + 2`, `t = 1`, Layout 1B,
`ℓ = k + 1 ≥ 1`, order `6ℓ + 11 = 6k + 17`). -/
@[expose] def table2Col1 (k : ℕ) : LRTemplate :=
  let l := k + 1
  mkLRTemplate (3 * l + 5) 1 (2 * l + 2) (2 * l + 4)
    (List.range' 1 (l - 1) ++ List.range' (l + 3) (l - 1) ++ [2 * l + 3] ++
      List.range' (2 * l + 5) (l - 1))
    [(l + 1, 3 * l + 4)]
    [(0, l), (0, l + 2)]
    []

theorem table2Col1_eq_mk (k : ℕ) :
    table2Col1 k =
      let l := k + 1
      mkLRTemplate (3 * l + 5) 1 (2 * l + 2) (2 * l + 4)
        (List.range' 1 (l - 1) ++ List.range' (l + 3) (l - 1) ++ [2 * l + 3] ++
          List.range' (2 * l + 5) (l - 1))
        [(l + 1, 3 * l + 4)] [(0, l), (0, l + 2)] [] := rfl

/-- Table 2, Column 2 (`tab:adj-list2-d=l-34`, `d = ℓ + 1`, `b = a + 2`, `t = 1`, Layout 1A +
`K_3`, `ℓ ≥ 0`, order `6ℓ + 11`; `ℓ = 0` is the base order-`11` member parallel to `S 0 X 1 X_2`,
and `ℓ = k + 1` gives order `6k + 17`). -/
@[expose] def table2Col2 (l : ℕ) : LRTemplate :=
  mkLRTemplate (3 * l + 5) 1 (2 * l + 2) (2 * l + 4)
    (List.range' 1 (2 * l + 1) ++ [2 * l + 3] ++ List.range' (2 * l + 5) l)
    []
    [(0, l + 1), (0, 3 * l + 4)]
    []

theorem table2Col2_eq_mk (l : ℕ) :
    table2Col2 l = mkLRTemplate (3 * l + 5) 1 (2 * l + 2) (2 * l + 4)
      (List.range' 1 (2 * l + 1) ++ [2 * l + 3] ++ List.range' (2 * l + 5) l)
      [] [(0, l + 1), (0, 3 * l + 4)] [] := rfl

/-- Table 3, Column 1 (`tab:adj-list3-d=l-34`, `d = ℓ + 3`, `b = a + 1`, `t = 1`, Layout 1B,
`ℓ = k + 1 ≥ 1`, order `6k + 19`). -/
@[expose] def table3Col1 (k : ℕ) : LRTemplate :=
  let l := k + 1
  mkLRTemplate (3 * l + 6) 1 (2 * l + 4) (2 * l + 5)
    (List.range' 1 (l + 1) ++ List.range' (l + 5) (l - 1) ++ List.range' (2 * l + 6) (l - 1))
    [(l + 3, 3 * l + 5)]
    [(0, l + 2), (0, l + 4)]
    []

theorem table3Col1_eq_mk (k : ℕ) :
    table3Col1 k =
      let l := k + 1
      mkLRTemplate (3 * l + 6) 1 (2 * l + 4) (2 * l + 5)
        (List.range' 1 (l + 1) ++ List.range' (l + 5) (l - 1) ++ List.range' (2 * l + 6) (l - 1))
        [(l + 3, 3 * l + 5)] [(0, l + 2), (0, l + 4)] [] := rfl

/-- Table 3, Column 2 (`tab:adj-list3-d=l-34`, `d = ℓ + 3`, `b = a + 1`, `t = 1`, Layout 1A +
`K_3`, `ℓ ≥ 0`, order `6ℓ + 13`; `ℓ = 0` is the base order-`13` member parallel to `S 1 1 0 X X_2`,
and `ℓ = k + 1` gives order `6k + 19`). -/
@[expose] def table3Col2 (l : ℕ) : LRTemplate :=
  mkLRTemplate (3 * l + 6) 1 (2 * l + 4) (2 * l + 5)
    (List.range' 1 (2 * l + 3) ++ List.range' (2 * l + 6) l)
    []
    [(0, l + 3), (0, 3 * l + 5)]
    []

theorem table3Col2_eq_mk (l : ℕ) :
    table3Col2 l = mkLRTemplate (3 * l + 6) 1 (2 * l + 4) (2 * l + 5)
      (List.range' 1 (2 * l + 3) ++ List.range' (2 * l + 6) l)
      [] [(0, l + 3), (0, 3 * l + 5)] [] := rfl

/-- Membership in the `6` infinite `deg(G) = {3, 4}` `LRTemplate` families of Tables 1–3. -/
@[expose] def IsInfiniteDeg34Template (T : LRTemplate) : Prop :=
  (∃ k, T = table1Col1 k) ∨
  (∃ n, T = table1Col2 n) ∨
  (∃ k, T = table2Col1 k) ∨
  (∃ l, T = table2Col2 l) ∨
  (∃ k, T = table3Col1 k) ∨
  (∃ l, T = table3Col2 l)

/-! ### Sporadic `LRTemplate` catalog (`{1, 3}`, `{2, 4}`, `{3, 4}`) -/

/-- The unique long-refinement graph with `deg(G) = {1, 3}` (Figure `fig:d=l+3l+4-graphs`,
`main.tex:248, 1486, 1633`, order `14`). -/
@[expose] def graphDeg13 : LRTemplate :=
  mkLRTemplate 6 2 4 5 [2, 3, 5] [] [(0, 1)] [(0, 1)]

theorem graphDeg13_eq_mk :
    graphDeg13 = mkLRTemplate 6 2 4 5 [2, 3, 5] [] [(0, 1)] [(0, 1)] := rfl

/-- All `19` sporadic long-refinement graphs with `deg(G) = {2, 4}`:
* `0..11`: the `12` Figure graphs listed in Theorem 6.4 (`thm:deg-24`, `main.tex:1620-1624`)
* `12`: Figure `fig:d=l-deg34-13A` (`d=l-deg24-13A.pdf`, order `13`, `deg(G) = {2, 4}`)
* `13`: the order-`18` graph from `d = ℓ + 1, b = a + 2, t = 1, ℓ = 1` with two singletons
* `14, 15`: the order-`18` and order-`19` graphs from the `c = a - ℓ = 0` (`n_P = 2a + 3 = 9`)
  branch of Lemma 4.9
* `16, 17, 18`: the order-`18`, `21`, and `27` graphs from the `deg(D_0) = 4, s_3 = c` subcase
  of Lemma 5.11 (`lem:Pa+1sing`, `main.tex:1314-1345`). -/
@[expose] def sporadicDeg24 (i : Fin 19) : LRTemplate :=
  match i.1 with
  | 0 => mkLRTemplate 8 1 4 5 [0, 3, 4, 5, 6, 7] [] [(0, 3), (0, 6)] []
  | 1 => mkLRTemplate 6 2 3 4 [0, 2, 3, 4, 5] [] [(0, 5), (1, 2), (1, 5)] []
  | 2 => mkLRTemplate 6 0 2 4 [0, 2, 4, 5] [(1, 5)] [] []
  | 3 => mkLRTemplate 6 1 3 4 [0, 3, 4] [(2, 5)] [(0, 5)] []
  | 4 => mkLRTemplate 8 0 4 5 [0, 4, 5, 7] [(3, 6)] [] []
  | 5 => mkLRTemplate 9 0 4 6 [0, 4, 6, 8] [(3, 7)] [] []
  | 6 => mkLRTemplate 10 1 5 7 [0, 2, 5, 7] [(4, 8)] [(0, 2), (0, 9)] []
  | 7 => mkLRTemplate 13 1 7 9 [0, 2, 4, 7, 9, 12] [(3, 12), (6, 10)] [(0, 2), (0, 4)] []
  | 8 => mkLRTemplate 6 1 3 4 [0, 5] [] [(0, 3), (0, 4)] []
  | 9 => mkLRTemplate 4 2 2 3 [0] [] [(0, 3), (1, 2), (1, 3)] []
  | 10 => mkLRTemplate 7 1 3 5 [0, 3, 4, 5, 6] [] [(0, 4)] []
  | 11 => mkLRTemplate 11 2 6 8 [0, 2, 4, 6, 7, 8, 10] [(3, 10)] [(0, 2), (0, 4), (1, 7)] []
  | 12 => mkLRTemplate 6 1 2 4 [0, 2, 3, 4, 5] [(1, 5)] [(0, 3)] []
  | 13 => mkLRTemplate 8 2 4 6 [0, 2, 4, 5, 6] [] [(0, 2), (0, 7), (1, 5)] []
  | 14 => mkLRTemplate 9 0 3 5 [0, 3, 5, 8] [(2, 6), (4, 8)] [] []
  | 15 => mkLRTemplate 9 1 3 5 [0, 2, 3, 5, 6, 8] [(4, 8)] [(0, 2), (0, 6)] []
  | 16 => mkLRTemplate 7 4 3 5 [3, 5, 6] [] [(0, 0), (1, 4), (2, 4)] [(0, 1), (0, 3), (1, 3)]
  | 17 => mkLRTemplate 8 5 4 6 [2, 4, 6] [] [(0, 0), (1, 5), (2, 5), (4, 2), (4, 7)]
            [(0, 1), (0, 3), (1, 3)]
  | _ => mkLRTemplate 11 5 6 8 [2, 4, 6, 8, 10] [(3, 10)] [(0, 0), (1, 7), (2, 7), (4, 2), (4, 4)]
           [(0, 1), (0, 3), (1, 3)]

theorem sporadicDeg24_eq_cases (i : Fin 19) :
    sporadicDeg24 i =
      match i.1 with
      | 0 => mkLRTemplate 8 1 4 5 [0, 3, 4, 5, 6, 7] [] [(0, 3), (0, 6)] []
      | 1 => mkLRTemplate 6 2 3 4 [0, 2, 3, 4, 5] [] [(0, 5), (1, 2), (1, 5)] []
      | 2 => mkLRTemplate 6 0 2 4 [0, 2, 4, 5] [(1, 5)] [] []
      | 3 => mkLRTemplate 6 1 3 4 [0, 3, 4] [(2, 5)] [(0, 5)] []
      | 4 => mkLRTemplate 8 0 4 5 [0, 4, 5, 7] [(3, 6)] [] []
      | 5 => mkLRTemplate 9 0 4 6 [0, 4, 6, 8] [(3, 7)] [] []
      | 6 => mkLRTemplate 10 1 5 7 [0, 2, 5, 7] [(4, 8)] [(0, 2), (0, 9)] []
      | 7 => mkLRTemplate 13 1 7 9 [0, 2, 4, 7, 9, 12] [(3, 12), (6, 10)] [(0, 2), (0, 4)] []
      | 8 => mkLRTemplate 6 1 3 4 [0, 5] [] [(0, 3), (0, 4)] []
      | 9 => mkLRTemplate 4 2 2 3 [0] [] [(0, 3), (1, 2), (1, 3)] []
      | 10 => mkLRTemplate 7 1 3 5 [0, 3, 4, 5, 6] [] [(0, 4)] []
      | 11 => mkLRTemplate 11 2 6 8 [0, 2, 4, 6, 7, 8, 10] [(3, 10)] [(0, 2), (0, 4), (1, 7)] []
      | 12 => mkLRTemplate 6 1 2 4 [0, 2, 3, 4, 5] [(1, 5)] [(0, 3)] []
      | 13 => mkLRTemplate 8 2 4 6 [0, 2, 4, 5, 6] [] [(0, 2), (0, 7), (1, 5)] []
      | 14 => mkLRTemplate 9 0 3 5 [0, 3, 5, 8] [(2, 6), (4, 8)] [] []
      | 15 => mkLRTemplate 9 1 3 5 [0, 2, 3, 5, 6, 8] [(4, 8)] [(0, 2), (0, 6)] []
      | 16 => mkLRTemplate 7 4 3 5 [3, 5, 6] [] [(0, 0), (1, 4), (2, 4)] [(0, 1), (0, 3), (1, 3)]
      | 17 => mkLRTemplate 8 5 4 6 [2, 4, 6] [] [(0, 0), (1, 5), (2, 5), (4, 2), (4, 7)]
                [(0, 1), (0, 3), (1, 3)]
      | _ => mkLRTemplate 11 5 6 8 [2, 4, 6, 8, 10] [(3, 10)]
               [(0, 0), (1, 7), (2, 7), (4, 2), (4, 4)] [(0, 1), (0, 3), (1, 3)] := rfl

/-- All `18` sporadic long-refinement graphs with `deg(G) = {3, 4}`:
* `0..6`: the `7` `{3, 4}` Figure graphs listed in Theorem 6.5 (`thm:deg-34`, `main.tex:1626-1629`,
  excluding `fig:d=l-deg34-13A` which has `deg(G) = {2, 4}`)
* `7`: the Layout-1B twin of `fig:d=l+2-deg34-15` (Lemma 5.11, order `15`)
* `8, 9`: the order-`10` and order-`11` graphs from `d = ℓ + 2, b = a + 2, t = 0, ℓ = 0`
* `10`: the order-`10` graph from `d = ℓ + 3, b = a + 1, t = 0, ℓ = 0`
* `11..14`: the four `{3, 4}` graphs (orders `14, 15, 18, 19`) from the `c = a - ℓ = 0` branch of
  Lemma 4.9
* `15, 16, 17`: the order-`16`, `21`, and `27` graphs from the `deg(D_0) = 4, s_3 = c` subcase
  of Lemma 5.11 (`lem:Pa+1sing`, `main.tex:1314-1345`). -/
@[expose] def sporadicDeg34 (i : Fin 18) : LRTemplate :=
  match i.1 with
  | 0 => mkLRTemplate 5 1 2 3 [2, 3, 4] [] [(0, 1), (0, 4)] []
  | 1 => mkLRTemplate 5 0 2 3 [0, 4] [(1, 4)] [] []
  | 2 => mkLRTemplate 6 0 2 4 [0, 2, 3, 4, 5] [(1, 5)] [] []
  | 3 => mkLRTemplate 7 2 3 5 [0, 3, 4, 5] [(2, 6)] [(0, 6), (1, 1)] [(0, 1)]
  | 4 => mkLRTemplate 10 1 5 7 [0, 1, 2, 3, 5, 6, 7, 9] [(4, 8)] [(0, 2), (0, 9)] []
  | 5 => mkLRTemplate 13 1 7 9 [0, 1, 2, 4, 5, 7, 8, 9, 11, 12] [(3, 12), (6, 10)]
           [(0, 2), (0, 4)] []
  | 6 => mkLRTemplate 6 3 3 5 [1, 2, 3, 4, 5] [] [(0, 2), (0, 5), (1, 0), (2, 1)] [(1, 2)]
  | 7 => mkLRTemplate 6 3 3 5 [4] [(2, 5)] [(0, 1), (0, 3), (1, 0), (2, 1)] [(1, 2)]
  | 8 => mkLRTemplate 5 0 2 4 [0, 1, 3, 4] [] [] []
  | 9 => mkLRTemplate 5 1 2 4 [1, 4] [] [(0, 0), (0, 3)] []
  | 10 => mkLRTemplate 5 0 3 4 [1, 3] [(2, 4)] [] []
  | 11 => mkLRTemplate 7 0 2 4 [1, 2, 4, 5] [(3, 6)] [] []
  | 12 => mkLRTemplate 7 1 2 4 [2, 4] [(3, 6)] [(0, 1), (0, 5)] []
  | 13 => mkLRTemplate 9 0 3 5 [0, 1, 3, 5, 7, 8] [(2, 6), (4, 8)] [] []
  | 14 => mkLRTemplate 9 1 3 5 [0, 1, 2, 3, 5, 6, 7, 8] [(4, 8)] [(0, 2), (0, 6)] []
  | 15 => mkLRTemplate 5 6 2 4 [2, 4] [] [(0, 0), (1, 3), (2, 3), (4, 4), (5, 1)]
            [(0, 1), (0, 3), (1, 3), (2, 3), (4, 5)]
  | 16 => mkLRTemplate 8 5 4 6 [1, 2, 3, 4, 6, 7] [] [(0, 0), (1, 5), (2, 5), (4, 2), (4, 7)]
            [(0, 1), (0, 3), (1, 3), (2, 3)]
  | _ => mkLRTemplate 11 5 6 8 [1, 2, 4, 5, 6, 8, 9, 10] [(3, 10)]
           [(0, 0), (1, 7), (2, 7), (4, 2), (4, 4)] [(0, 1), (0, 3), (1, 3), (2, 3)]

theorem sporadicDeg34_eq_cases (i : Fin 18) :
    sporadicDeg34 i =
      match i.1 with
      | 0 => mkLRTemplate 5 1 2 3 [2, 3, 4] [] [(0, 1), (0, 4)] []
      | 1 => mkLRTemplate 5 0 2 3 [0, 4] [(1, 4)] [] []
      | 2 => mkLRTemplate 6 0 2 4 [0, 2, 3, 4, 5] [(1, 5)] [] []
      | 3 => mkLRTemplate 7 2 3 5 [0, 3, 4, 5] [(2, 6)] [(0, 6), (1, 1)] [(0, 1)]
      | 4 => mkLRTemplate 10 1 5 7 [0, 1, 2, 3, 5, 6, 7, 9] [(4, 8)] [(0, 2), (0, 9)] []
      | 5 => mkLRTemplate 13 1 7 9 [0, 1, 2, 4, 5, 7, 8, 9, 11, 12] [(3, 12), (6, 10)]
               [(0, 2), (0, 4)] []
      | 6 => mkLRTemplate 6 3 3 5 [1, 2, 3, 4, 5] [] [(0, 2), (0, 5), (1, 0), (2, 1)] [(1, 2)]
      | 7 => mkLRTemplate 6 3 3 5 [4] [(2, 5)] [(0, 1), (0, 3), (1, 0), (2, 1)] [(1, 2)]
      | 8 => mkLRTemplate 5 0 2 4 [0, 1, 3, 4] [] [] []
      | 9 => mkLRTemplate 5 1 2 4 [1, 4] [] [(0, 0), (0, 3)] []
      | 10 => mkLRTemplate 5 0 3 4 [1, 3] [(2, 4)] [] []
      | 11 => mkLRTemplate 7 0 2 4 [1, 2, 4, 5] [(3, 6)] [] []
      | 12 => mkLRTemplate 7 1 2 4 [2, 4] [(3, 6)] [(0, 1), (0, 5)] []
      | 13 => mkLRTemplate 9 0 3 5 [0, 1, 3, 5, 7, 8] [(2, 6), (4, 8)] [] []
      | 14 => mkLRTemplate 9 1 3 5 [0, 1, 2, 3, 5, 6, 7, 8] [(4, 8)] [(0, 2), (0, 6)] []
      | 15 => mkLRTemplate 5 6 2 4 [2, 4] [] [(0, 0), (1, 3), (2, 3), (4, 4), (5, 1)]
                [(0, 1), (0, 3), (1, 3), (2, 3), (4, 5)]
      | 16 => mkLRTemplate 8 5 4 6 [1, 2, 3, 4, 6, 7] [] [(0, 0), (1, 5), (2, 5), (4, 2), (4, 7)]
                [(0, 1), (0, 3), (1, 3), (2, 3)]
      | _ => mkLRTemplate 11 5 6 8 [1, 2, 4, 5, 6, 8, 9, 10] [(3, 10)]
               [(0, 0), (1, 7), (2, 7), (4, 2), (4, 4)] [(0, 1), (0, 3), (1, 3), (2, 3)] := rfl

/-- Literal `k = 0` (`N = 15`) adjacency-list graph from printed Table 2, Column 1
(`tab:adj-list2-d=l-34`, `main.tex:1436-1456`), used in `README.md` `## Formalization Notes` to
witness that the printed `6k + 15` indexing stabilizes in `2 < 14` rounds (`¬ IsLongRefinement`). -/
abbrev literalTable2Col1_0 : SimpleGraph (Fin 15) :=
  graphOfNatEdges 15
    [(0, 3), (0, 4), (0, 7), (0, 8), (1, 3), (1, 9), (1, 10), (2, 4), (2, 11), (2, 12),
     (3, 5), (4, 6), (5, 7), (5, 13), (5, 14), (6, 8), (6, 13), (6, 14),
     (7, 9), (8, 10), (9, 11), (10, 12), (11, 13), (12, 14)]

end Papers.arxiv_2510_20802
