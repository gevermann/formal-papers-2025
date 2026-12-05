module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2510_25209.Defs
public import Papers.arxiv_2510_25209.OneSided
public import Papers.arxiv_2510_25209.TwoSidedSolver

import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Complexity Certificates: Shared Oracle & `\RPMOneSd` (`main.tex:298`)

This module provides the canonical preference-list representation (`PrefTable`), a verified
polynomial-time rectangular maximum bipartite matching oracle (`maxMatchCardFromWord`, built on
`Cslib.Complexity.BipartitePerfectMatching.computableInPolyTime_maximumMatching`), and an
unconditional membership proof in `Cslib.Complexity.P` for Section 4.2 (`main.tex:298`):

- `rpmOneSided_mem_P`: single-agent `\RPMOneSd` belongs to `Cslib.Complexity.P encRPMOneSided`.

## Main definitions

- `PrefTable`, `encPrefTable`, `validPrefTable`, `toOneSided`, `toTwoSided`: canonical
  preference-list encoding of finite bipartite matching instances.
- `paddedMatrixWord`, `maxMatchCardFromWord`, `maxMatchCard`: polynomial-time rectangular
  bipartite maximum matching size oracle.
- `RPMOneSidedInput`, `encRPMOneSided`, `isPerturbedPrefTable`, `RPMOneSidedLanguage`,
  `decideRPMOneSided`.

## Main results

- `maxMatchCard_spec`: exact cardinality specification of `maxMatchCard`.
- `decideRPMOneSided_eq_true_iff`, `rpmOneSided_mem_P`: Section 4.2 (`main.tex:298`).
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Complexity
open Cslib.Complexity.BipartitePerfectMatching
open Turing.MultiTapeTM

/-! ### 1. Canonical Preference-List Representation & Polynomial-Time Matching Oracle -/

/-- A concrete finite bipartite preference instance `(nB, prefs)`: `nB` jobs (`0, …, nB - 1`),
`prefs.length` applicants (`0, …, prefs.length - 1`), and for each applicant `a`, `prefs[a]` is
its strict preference list of distinct jobs `< nB` in order from most to least preferred. -/
abbrev PrefTable := ℕ × List (List ℕ)

/-- Canonical binary encoding of `PrefTable` using unary job indices and framed lists. -/
abbrev encPrefTable : PrefTable ↪ List Bool :=
  encPair encUnary (encList (encList encUnary))

/-- Boolean check that list `L : List ℕ` has head equal to `v` (avoids `Option` `BEq`). -/
def isHeadEq (L : List ℕ) (v : ℕ) : Bool :=
  !(L.isEmpty) && decide (L.headD 0 = v)

/-- Characterization of `isHeadEq L v = true`. -/
theorem isHeadEq_eq_true_iff (L : List ℕ) (v : ℕ) :
    isHeadEq L v = true ↔ L.head? = some v := by
  cases L with
  | nil => simp [isHeadEq]
  | cons x xs => simp [isHeadEq]

/-- Boolean equality on `List ℕ` via length and pointwise `getD` comparisons. -/
def eqNatList (L₁ L₂ : List ℕ) : Bool :=
  decide (L₁.length = L₂.length) &&
    (List.range L₁.length).all fun i => decide (L₁.getD i 0 = L₂.getD i 0)

/-- Characterization of `eqNatList L₁ L₂ = true`. -/
theorem eqNatList_eq_true_iff (L₁ L₂ : List ℕ) :
    eqNatList L₁ L₂ = true ↔ L₁ = L₂ := by
  simp only [eqNatList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, hall⟩
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    have h := hall i hi1
    rwa [List.getD_eq_getElem L₁ 0 hi1, List.getD_eq_getElem L₂ 0 hi2] at h
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩

/-- Check whether `L : List ℕ` has no duplicate entries. -/
def isNodupList (L : List ℕ) : Bool :=
  (List.range L.length).all fun i =>
    (List.range L.length).all fun j =>
      decide (i = j) || decide (L.getD i 0 ≠ L.getD j 0)

/-- Validity predicate for `PrefTable`: every preference list contains distinct jobs `< nB`. -/
def validPrefTable (p : PrefTable) : Bool :=
  p.2.all fun L => L.all (fun b => decide (b < p.1)) && isNodupList L

private lemma isNodupList_eq_true_iff (L : List ℕ) : isNodupList L = true ↔ L.Nodup := by
  simp only [isNodupList, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j heq
    rcases h i.val i.isLt j.val j.isLt with hij | hne
    · exact Fin.ext hij
    · rw [List.getD_eq_getElem L 0 i.isLt, List.getD_eq_getElem L 0 j.isLt] at hne
      exact absurd heq hne
  · intro h i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr ?_
      rw [List.getD_eq_getElem L 0 hi, List.getD_eq_getElem L 0 hj]
      exact fun heq => hij (congrArg Fin.val (h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))

/-- Characterization of `validPrefTable p = true`. -/
theorem validPrefTable_eq_true_iff (p : PrefTable) :
    validPrefTable p = true ↔ ∀ L ∈ p.2, (∀ b ∈ L, b < p.1) ∧ L.Nodup := by
  simp only [validPrefTable, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    isNodupList_eq_true_iff]

/-- Convert a `PrefTable` into a `OneSidedInstance (Fin p.2.length) (Fin p.1)`. -/
def toOneSided (p : PrefTable) : OneSidedInstance (Fin p.2.length) (Fin p.1) where
  adj := fun e => (p.2.getD e.1.val []).any fun x => decide (x = e.2.val)
  rankA := fun a b => (p.2.getD a.val []).idxOf b.val
  strictA := by
    intro a b₁ b₂ h1 h2 heq
    have hm1 : b₁.val ∈ p.2.getD a.val [] := by simpa [List.any_eq_true] using h1
    have hm2 : b₂.val ∈ p.2.getD a.val [] := by simpa [List.any_eq_true] using h2
    have hlt1 : (p.2.getD a.val []).idxOf b₁.val < (p.2.getD a.val []).length :=
      List.idxOf_lt_length_of_mem hm1
    have hlt2 : (p.2.getD a.val []).idxOf b₂.val < (p.2.getD a.val []).length :=
      List.idxOf_lt_length_of_mem hm2
    have hg1 : (p.2.getD a.val [])[(p.2.getD a.val []).idxOf b₁.val]'hlt1 = b₁.val :=
      List.getElem_idxOf hlt1
    have hg2 : (p.2.getD a.val [])[(p.2.getD a.val []).idxOf b₂.val]'hlt2 = b₂.val :=
      List.getElem_idxOf hlt2
    apply Fin.ext
    rw [← hg1, ← hg2]
    congr 1

/-- Convert a `PrefTable` into a `TwoSidedOneTieInstance (Fin p.2.length) (Fin p.1)`. -/
def toTwoSided (p : PrefTable) : TwoSidedOneTieInstance (Fin p.2.length) (Fin p.1) where
  adj := (toOneSided p).adj
  rankA := (toOneSided p).rankA
  strictA := (toOneSided p).strictA

/-- Adjacency characterization of `toOneSided`. -/
theorem toOneSided_adj (p : PrefTable) (e : Fin p.2.length × Fin p.1) :
    (toOneSided p).adj e = ((p.2.getD e.1.val []).any fun x => decide (x = e.2.val)) := by rfl

/-- Rank characterization of `toOneSided`. -/
theorem toOneSided_rankA (p : PrefTable) (a : Fin p.2.length) (b : Fin p.1) :
    (toOneSided p).rankA a b = (p.2.getD a.val []).idxOf b.val := by rfl

/-- Adjacency characterization of `toTwoSided`. -/
theorem toTwoSided_adj (p : PrefTable) (e : Fin p.2.length × Fin p.1) :
    (toTwoSided p).adj e = ((p.2.getD e.1.val []).any fun x => decide (x = e.2.val)) := by rfl

/-- Rank characterization of `toTwoSided`. -/
theorem toTwoSided_rankA (p : PrefTable) (a : Fin p.2.length) (b : Fin p.1) :
    (toTwoSided p).rankA a b = (p.2.getD a.val []).idxOf b.val := by rfl

/-- Build the row-major `N × N` bit matrix for a bipartite edge predicate `edge` restricted to
`u < nL` and `v < nR` (with `N = max nL nR`). -/
def paddedMatrixWord (nL nR : ℕ) (edge : ℕ → ℕ → Bool) : List Bool :=
  let N := max nL nR
  (List.range N).flatMap fun u =>
    (List.range N).map fun v => decide (u < nL) && decide (v < nR) && edge u v

/-- Evaluation of `paddedMatrixWord`. -/
theorem paddedMatrixWord_eq (nL nR : ℕ) (edge : ℕ → ℕ → Bool) :
    paddedMatrixWord nL nR edge =
      (List.range (max nL nR)).flatMap fun u =>
        (List.range (max nL nR)).map fun v => decide (u < nL) && decide (v < nR) && edge u v := by
  rfl

/-- Maximum matching cardinality of the `nL × nR` graph encoded by `w` (padded to `max nL nR`). -/
def maxMatchCardFromWord (nL nR : ℕ) (w : List Bool) : ℕ :=
  let M := maximumMatching w (max nL nR)
  ((List.range nL).filter fun u => M.any fun e => decide (e.1 = u)).length

/-- Maximum matching cardinality of a rectangular `nL × nR` bipartite graph `edge`. -/
def maxMatchCard (nL nR : ℕ) (edge : ℕ → ℕ → Bool) : ℕ :=
  maxMatchCardFromWord nL nR (paddedMatrixWord nL nR edge)

private lemma flatMap_range_getD (N : ℕ) (f : ℕ → ℕ → Bool) (u v : ℕ)
    (hu : u < N) (hv : v < N) :
    ((List.range N).flatMap fun i => (List.range N).map fun j => f i j).getD (v + N * u) false =
      f u v := by
  have hlen : ∀ k, ((List.range k).flatMap fun i => (List.range N).map fun j => f i j).length =
      k * N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih, List.length_map, List.length_range]
      ring
  have hmain : ∀ k, u < k →
      ((List.range k).flatMap fun i => (List.range N).map fun j => f i j).getD (v + N * u) false =
        f u v := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro huk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hlt : u < k
      · have hidx : v + N * u <
            ((List.range k).flatMap fun i => (List.range N).map fun j => f i j).length := by
          rw [hlen k]
          have : N * u + v < N * (u + 1) := by nlinarith
          have : N * (u + 1) ≤ k * N := by nlinarith
          omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hidx, ← List.getD_eq_getElem _ _ hidx]
        exact ih hlt
      · have heq : u = k := by omega
        subst heq
        have hlenK : ((List.range u).flatMap fun i => (List.range N).map fun j => f i j).length =
            u * N := hlen u
        have hlt2 : v + N * u <
            ((List.range u).flatMap fun i => (List.range N).map fun j => f i j).length +
            ((List.range N).map fun j => f u j).length := by
          rw [hlenK, List.length_map, List.length_range]
          nlinarith
        have hge : ((List.range u).flatMap fun i => (List.range N).map fun j => f i j).length ≤
            v + N * u := by
          rw [hlenK]; nlinarith
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; exact hlt2),
          List.getElem_append_right hge, List.getElem_map, List.getElem_range]
        congr 1
        rw [hlenK, Nat.mul_comm u N, Nat.add_sub_cancel]
  exact hmain N hu

/-- Exact cardinality specification of `maxMatchCardFromWord ∘ paddedMatrixWord`. -/
theorem maxMatchCard_spec {nL nR : ℕ} (G : Fin nL × Fin nR → Bool) (edge : ℕ → ℕ → Bool)
    (hAgree : ∀ (u : Fin nL) (v : Fin nR), edge u.val v.val = G (u, v)) :
    ∀ M, IsMaxMatching G M → maxMatchCardFromWord nL nR (paddedMatrixWord nL nR edge) = M.card := by
  classical
  intro M hM
  let N := max nL nR
  let w := paddedMatrixWord nL nR edge
  let Mlist := maximumMatching w N
  let Msq : Finset (Fin N × Fin N) := edgeSet N Mlist
  have hMaxSq : IsMaxMatching (BipartitePerfectMatching.graph w N) Msq :=
    isMaxMatching_maximumMatching w N
  have hGraphEq : ∀ (u v : Fin N),
      BipartitePerfectMatching.graph w N (u, v) =
        (decide (u.val < nL) && decide (v.val < nR) && edge u.val v.val) := by
    intro u v
    exact flatMap_range_getD N (fun i j => decide (i < nL) && decide (j < nR) && edge i j)
      u.val v.val u.isLt v.isLt
  let Mproj : Finset (Fin nL × Fin nR) :=
    (Finset.univ.product Finset.univ).filter fun e : Fin nL × Fin nR =>
      (⟨e.1.val, lt_of_lt_of_le e.1.isLt (le_max_left _ _)⟩,
       ⟨e.2.val, lt_of_lt_of_le e.2.isLt (le_max_right _ _)⟩) ∈ Msq
  have hMproj : IsMatching G Mproj := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have hmem := (Finset.mem_filter.mp he).2
      have hG := hMaxSq.1.1 _ hmem
      rw [hGraphEq] at hG
      simp only [e.1.isLt, e.2.isLt, decide_true, Bool.true_and] at hG
      rwa [← hAgree e.1 e.2]
    · intro u v₁ v₂ h1 h2
      have heq := hMaxSq.1.2.1 _ _ _ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact Fin.ext (congrArg (fun x : Fin N => x.val) heq)
    · intro u₁ u₂ v h1 h2
      have heq := hMaxSq.1.2.2 _ _ _ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact Fin.ext (congrArg (fun x : Fin N => x.val) heq)
  have hMproj_card : Mproj.card = Msq.card := by
    let emb : Fin nL × Fin nR → Fin N × Fin N := fun e =>
      (⟨e.1.val, lt_of_lt_of_le e.1.isLt (le_max_left _ _)⟩,
       ⟨e.2.val, lt_of_lt_of_le e.2.isLt (le_max_right _ _)⟩)
    have hinj : Function.Injective emb := fun e₁ e₂ h =>
      Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h)) (Fin.ext (congrArg (fun p => p.2.val) h))
    have himg : Mproj.image emb = Msq := by
      ext ⟨u, v⟩
      simp only [Finset.mem_image, Mproj, Finset.mem_filter, emb]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        exact heq ▸ hab.2
      · intro huv
        have hG := hMaxSq.1.1 (u, v) huv
        rw [hGraphEq] at hG
        have hu : u.val < nL := of_decide_eq_true ((Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp hG).1).1
        have hv : v.val < nR := of_decide_eq_true ((Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp hG).1).2
        exact ⟨(⟨u.val, hu⟩, ⟨v.val, hv⟩),
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj]
  let Memb : Finset (Fin N × Fin N) :=
    M.image fun e =>
      (⟨e.1.val, lt_of_lt_of_le e.1.isLt (le_max_left _ _)⟩,
       ⟨e.2.val, lt_of_lt_of_le e.2.isLt (le_max_right _ _)⟩)
  have hMemb : IsMatching (BipartitePerfectMatching.graph w N) Memb := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      rw [hGraphEq]
      simp [a.isLt, b.isLt, hAgree a b, hM.1.1 (a, b) hab]
    · intro u v₁ v₂ h1 h2
      obtain ⟨⟨a₁, b₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a₂, b₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
      have ha : a₁ = a₂ := Fin.ext ((congrArg (fun p => p.1.val) he1).trans
        (congrArg (fun p => p.1.val) he2).symm)
      subst ha
      have hb : b₁ = b₂ := hM.1.2.1 a₁ b₁ b₂ hm1 hm2
      subst hb
      exact (congrArg Prod.snd he1).symm.trans (congrArg Prod.snd he2)
    · intro u₁ u₂ v h1 h2
      obtain ⟨⟨a₁, b₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨a₂, b₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
      have hb : b₁ = b₂ := Fin.ext ((congrArg (fun p => p.2.val) he1).trans
        (congrArg (fun p => p.2.val) he2).symm)
      subst hb
      have ha : a₁ = a₂ := hM.1.2.2 a₁ a₂ b₁ hm1 hm2
      subst ha
      exact (congrArg Prod.fst he1).symm.trans (congrArg Prod.fst he2)
  have hMemb_card : Memb.card = M.card := by
    refine Finset.card_image_of_injective _ fun e₁ e₂ h =>
      Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h)) (Fin.ext (congrArg (fun p => p.2.val) h))
  have hEqCard : Msq.card = M.card :=
    le_antisymm (hMproj_card ▸ hM.2 Mproj hMproj) (hMemb_card ▸ hMaxSq.2 Memb hMemb)
  have hListCard : maxMatchCardFromWord nL nR w = (matchedLeft Mproj).card := by
    dsimp only [maxMatchCardFromWord]
    let L := (List.range nL).filter fun u => Mlist.any fun e => decide (e.1 = u)
    have hNodupL : L.Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hNodupL]
    have hbij : L.toFinset = (matchedLeft Mproj).image Fin.val := by
      ext u
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
        decide_eq_true_eq, Finset.mem_image, mem_matchedLeft]
      constructor
      · rintro ⟨hu, ⟨e, heList, he1⟩⟩
        have hlt := lt_of_mem_maximumMatching heList
        have heSq : (⟨e.1, hlt.1⟩, ⟨e.2, hlt.2⟩) ∈ Msq := mem_edgeSet.mpr heList
        have hG := hMaxSq.1.1 _ heSq
        rw [hGraphEq] at hG
        have hv : e.2 < nR := of_decide_eq_true ((Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp hG).1).2
        refine ⟨⟨u, hu⟩, ⟨⟨e.2, hv⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩⟩, rfl⟩
        simpa [he1] using heSq
      · rintro ⟨a, ⟨b, hab⟩, rfl⟩
        have hmemSq : (⟨a.val, lt_of_lt_of_le a.isLt (le_max_left _ _)⟩,
            ⟨b.val, lt_of_lt_of_le b.isLt (le_max_right _ _)⟩) ∈ Msq :=
          (Finset.mem_filter.mp hab).2
        exact ⟨a.isLt, ⟨(a.val, b.val), mem_edgeSet.mp hmemSq, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ Fin.val_injective]
  rw [hListCard, card_matchedLeft hMproj, hMproj_card, hEqCard]

/-- `isHeadEq` is polynomial-time computable. -/
theorem computableInPolyTime_isHeadEq :
    ComputableInPolyTime (fun x : List ℕ × ℕ => isHeadEq x.1 x.2)
      (encPair (encList encUnary) encUnary) encBool := by
  simp only [isHeadEq]
  fun_prop

/-- `eqNatList` is polynomial-time computable. -/
theorem computableInPolyTime_eqNatList :
    ComputableInPolyTime (fun x : List ℕ × List ℕ => eqNatList x.1 x.2)
      (encPair (encList encUnary) (encList encUnary)) encBool := by
  simp only [eqNatList]
  fun_prop

/-- `isNodupList` is polynomial-time computable. -/
theorem computableInPolyTime_isNodupList :
    ComputableInPolyTime (fun L : List ℕ => isNodupList L) (encList encUnary) encBool := by
  simp only [isNodupList]
  fun_prop

/-- `validPrefTable` is polynomial-time computable. -/
theorem computableInPolyTime_validPrefTable :
    ComputableInPolyTime (fun p : PrefTable => validPrefTable p) encPrefTable encBool := by
  have hnd := computableInPolyTime_isNodupList
  simp only [validPrefTable]
  polytime

/-- `maxMatchCardFromWord` is polynomial-time computable. -/
theorem computableInPolyTime_maxMatchCardFromWord :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool => maxMatchCardFromWord x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encUnary encBits)) encUnary := by
  have hmax := computableInPolyTime_maximumMatching
  simp only [maxMatchCardFromWord]
  polytime

/-- Convert a polynomial-time function outputting `encList encBool` to `encBits`. -/
theorem toBits_polyTime {α : Type} {encIn : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f encIn (encList encBool)) :
    ComputableInPolyTime f encIn encBits :=
  (bits_encList_polyTime encBool).2.comp hf

/-- `paddedMatrixWord` is polynomial-time computable for any poly-time dimensions and edge test. -/
theorem computableInPolyTime_paddedMatrixWord {α : Type} {encIn : α ↪ List Bool}
    {nL nR : α → ℕ} {edge : α → ℕ → ℕ → Bool}
    (hnL : ComputableInPolyTime nL encIn encUnary)
    (hnR : ComputableInPolyTime nR encIn encUnary)
    (hedge : ComputableInPolyTime (fun p : α × ℕ × ℕ => edge p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encUnary encUnary)) encBool) :
    ComputableInPolyTime (fun x => paddedMatrixWord (nL x) (nR x) (edge x)) encIn encBits := by
  refine toBits_polyTime ?_
  simp only [paddedMatrixWord_eq]
  have hN : ComputableInPolyTime (fun x => max (nL x) (nR x)) encIn encUnary :=
    ComputableInPolyTime.unary_max' hnL hnR
  have hRangeN : ComputableInPolyTime (fun x => List.range (max (nL x) (nR x)))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hN
  refine ComputableInPolyTime.flatMapWithInput hRangeN ?_
  have hRangeN1 : ComputableInPolyTime (fun p : α × ℕ => List.range (max (nL p.1) (nR p.1)))
      (encPair encIn encUnary) (encList encUnary) :=
    hRangeN.comp (ComputableInPolyTime.fst encIn encUnary)
  refine ComputableInPolyTime.mapWithInput hRangeN1 ?_
  have hnL1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => nL q.1.1)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    hnL.comp ((ComputableInPolyTime.fst encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have hnR1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => nR q.1.1)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    hnR.comp ((ComputableInPolyTime.fst encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have hre : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => (q.1.1, (q.1.2, q.2)))
      (encPair (encPair encIn encUnary) encUnary)
      (encPair encIn (encPair encUnary encUnary)) := by fun_prop
  have hedge1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => edge q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encBool :=
    hedge.comp hre
  have hu : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.1.2 < nL q.1.1))
      (encPair (encPair encIn encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt.comp
      ((by fun_prop : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2)
          (encPair (encPair encIn encUnary) encUnary) encUnary).prod hnL1)
  have hv : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.2 < nR q.1.1))
      (encPair (encPair encIn encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt.comp
      ((by fun_prop : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2)
          (encPair (encPair encIn encUnary) encUnary) encUnary).prod hnR1)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hu.prod hv)).prod hedge1)

/-- Unfolding equation for `maxMatchCard`. -/
theorem maxMatchCard_eq (nL nR : ℕ) (edge : ℕ → ℕ → Bool) :
    maxMatchCard nL nR edge = maxMatchCardFromWord nL nR (paddedMatrixWord nL nR edge) := by rfl

/-- `maxMatchCard` is polynomial-time computable for any poly-time dimensions and edge test. -/
theorem computableInPolyTime_maxMatchCard {α : Type} {encIn : α ↪ List Bool}
    {nL nR : α → ℕ} {edge : α → ℕ → ℕ → Bool}
    (hnL : ComputableInPolyTime nL encIn encUnary)
    (hnR : ComputableInPolyTime nR encIn encUnary)
    (hedge : ComputableInPolyTime (fun p : α × ℕ × ℕ => edge p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encUnary encUnary)) encBool) :
    ComputableInPolyTime (fun x => maxMatchCard (nL x) (nR x) (edge x)) encIn encUnary := by
  have hbeta : ∀ (F : ℕ → ℕ → List Bool → ℕ) (a b : ℕ) (w : List Bool),
      (fun p : ℕ × ℕ × List Bool => F p.1 p.2.1 p.2.2) (a, b, w) = F a b w := fun _ _ _ _ => rfl
  have h := computableInPolyTime_maxMatchCardFromWord.comp'
    (hnL.prod (hnR.prod (computableInPolyTime_paddedMatrixWord hnL hnR hedge)))
  have hEq : (fun x => maxMatchCard (nL x) (nR x) (edge x)) =
      (fun a => (fun x : ℕ × ℕ × List Bool => maxMatchCardFromWord x.1 x.2.1 x.2.2)
        (nL a, nR a, paddedMatrixWord (nL a) (nR a) (edge a))) := by
    funext x
    rw [maxMatchCard_eq, hbeta]
  rw [hEq]
  exact h

/-! ### 2. Section 4.2: `\RPMOneSd` in `P` (`main.tex:298`) -/

/-- Input for single-agent `\RPMOneSd`: `(a₁, I, I')` where `a₁` is the perturbed applicant and
`I, I'` are preference tables. -/
abbrev RPMOneSidedInput := ℕ × PrefTable × PrefTable

/-- Canonical binary encoding of `RPMOneSidedInput`. -/
abbrev encRPMOneSided : RPMOneSidedInput ↪ List Bool :=
  encPair encUnary (encPair encPrefTable encPrefTable)

/-- Check that `p` and `p'` share the same dimensions, adjacency sets, and all preference lists
outside applicant `a₁`. -/
def isPerturbedPrefTable (a₁ : ℕ) (p p' : PrefTable) : Bool :=
  validPrefTable p && validPrefTable p' &&
  decide (p.1 = p'.1) && decide (p.2.length = p'.2.length) && decide (a₁ < p.2.length) &&
  (List.range p.2.length).all fun a =>
    if decide (a = a₁) then
      (List.range p.1).all fun b =>
        let c₁ := (p.2.getD a []).any fun x => decide (x = b)
        let c₂ := (p'.2.getD a []).any fun x => decide (x = b)
        (c₁ && c₂) || (!c₁ && !c₂)
    else
      eqNatList (p.2.getD a []) (p'.2.getD a [])

/-- The decision language for single-agent `\RPMOneSd` (`main.tex:298`): valid single-agent
perturbation triples `(a₁, I, I')` admitting a robust popular matching. -/
def RPMOneSidedLanguage : Set RPMOneSidedInput :=
  { x | ∃ (_ : validPrefTable x.2.1 = true) (_ : validPrefTable x.2.2 = true)
      (hA : x.2.1.2.length = x.2.2.2.length) (hB : x.2.1.1 = x.2.2.1)
      (ha : x.1 < x.2.1.2.length),
      let I := toOneSided x.2.1
      let I' : OneSidedInstance (Fin x.2.1.2.length) (Fin x.2.1.1) :=
        { adj := fun e => (toOneSided x.2.2).adj (Fin.cast hA e.1, Fin.cast hB e.2)
          rankA := fun a b => (toOneSided x.2.2).rankA (Fin.cast hA a) (Fin.cast hB b)
          strictA := fun a b₁ b₂ h1 h2 heq => by
            have h := (toOneSided x.2.2).strictA (Fin.cast hA a) (Fin.cast hB b₁)
              (Fin.cast hB b₂) h1 h2 heq
            exact Fin.ext (congrArg (fun y : Fin x.2.2.1 => y.val) h) }
      OneSidedInstance.PerturbedAt ⟨x.1, ha⟩ I I' ∧
        ∃ M, OneSidedInstance.IsRobustPopular I I' M }

/-- Check if job `b` is an `f`-job of preference table `p`. -/
def isFJobTable (p : PrefTable) (b : ℕ) : Bool :=
  (List.range p.2.length).any fun a => isHeadEq (p.2.getD a []) b

/-- Filtered list of non-`f`-jobs in applicant `a`'s preference list (head is the `r`-job). -/
def rJobList (p : PrefTable) (a : ℕ) : List ℕ :=
  (p.2.getD a []).filter fun b => !(isFJobTable p b)

/-- Reduced bipartite edge predicate matching `OneSidedInstance.robustOneSidedGraph`. -/
def robustOneSidedEdge (p p' : PrefTable) (a v : ℕ) : Bool :=
  if decide (v < p.1) then
    (isHeadEq (p.2.getD a []) v || isHeadEq (rJobList p a) v) &&
    (isHeadEq (p'.2.getD a []) v || isHeadEq (rJobList p' a) v)
  else
    decide (v = p.1 + a) &&
    ((p.2.getD a []).isEmpty || (rJobList p a).isEmpty) &&
    ((p'.2.getD a []).isEmpty || (rJobList p' a).isEmpty)

/-- Polynomial-time decider for single-agent `\RPMOneSd` (`main.tex:298`). -/
def decideRPMOneSided (x : RPMOneSidedInput) : Bool :=
  if isPerturbedPrefTable x.1 x.2.1 x.2.2 then
    decide (maxMatchCard x.2.1.2.length (x.2.1.1 + x.2.1.2.length)
        (robustOneSidedEdge x.2.1 x.2.2) = x.2.1.2.length) &&
    decide (maxMatchCard x.2.1.2.length (x.2.1.1 + x.2.1.2.length)
        (fun a v => (decide (v < x.2.1.1) && (isFJobTable x.2.1 v || isFJobTable x.2.2 v)) &&
          robustOneSidedEdge x.2.1 x.2.2 a v) =
      ((List.range x.2.1.1).filter fun b => isFJobTable x.2.1 b || isFJobTable x.2.2 b).length)
  else false

private lemma head?_eq_some_iff_fJob (p : PrefTable) (hp : validPrefTable p = true)
    (a : Fin p.2.length) (b : Fin p.1) :
    (p.2.getD a.val []).head? = some b.val ↔ (toOneSided p).fJob a = some b := by
  rw [OneSidedInstance.fJob_eq_some_iff]
  generalize hL : p.2.getD a.val [] = L
  have hvalid : (∀ x ∈ L, x < p.1) ∧ L.Nodup := by
    rw [← hL, List.getD_eq_getElem p.2 [] a.isLt]
    exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem a.isLt)
  have hAdj : ∀ b' : Fin p.1, (toOneSided p).adj (a, b') = true ↔ b'.val ∈ L := by
    intro b'; rw [toOneSided_adj, hL]; simp [List.any_eq_true]
  have hRank : ∀ b' : Fin p.1, (toOneSided p).rankA a b' = L.idxOf b'.val := by
    intro b'; rw [toOneSided_rankA, hL]
  cases L with
  | nil => simp [hAdj]
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(hAdj b).mpr List.mem_cons_self, fun b' _ => ?_⟩
      rw [hRank, hRank, List.idxOf_cons_self]
      exact Nat.zero_le _
    · rintro ⟨_, hmin⟩
      have hxLt : x < p.1 := hvalid.1 x List.mem_cons_self
      have hxAdj : (toOneSided p).adj (a, ⟨x, hxLt⟩) = true :=
        (hAdj ⟨x, hxLt⟩).mpr List.mem_cons_self
      have hle := hmin ⟨x, hxLt⟩ hxAdj
      rw [hRank, hRank, List.idxOf_cons_self, Nat.le_zero] at hle
      by_cases hxb : x = b.val
      · exact hxb
      · simp [List.idxOf_cons_ne _ hxb] at hle

private lemma head?_eq_none_iff_fJob (p : PrefTable) (hp : validPrefTable p = true)
    (a : Fin p.2.length) :
    (p.2.getD a.val []).head? = none ↔ (toOneSided p).fJob a = none := by
  rw [OneSidedInstance.fJob_eq_none_iff]
  generalize hL : p.2.getD a.val [] = L
  have hvalid : ∀ x ∈ L, x < p.1 := by
    rw [← hL, List.getD_eq_getElem p.2 [] a.isLt]
    exact ((validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem a.isLt)).1
  have hAdj : ∀ b' : Fin p.1, (toOneSided p).adj (a, b') = true ↔ b'.val ∈ L := by
    intro b'; rw [toOneSided_adj, hL]; simp [List.any_eq_true]
  cases L with
  | nil =>
    simp only [List.head?_nil, true_iff]
    intro b'
    rw [Bool.eq_false_iff]
    exact fun h => nomatch (hAdj b').mp h
  | cons x xs =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_forall]
    have hxLt : x < p.1 := hvalid x List.mem_cons_self
    exact ⟨⟨x, hxLt⟩, by rw [(hAdj ⟨x, hxLt⟩).mpr List.mem_cons_self]; decide⟩

private lemma isFJobTable_eq_true_iff (p : PrefTable) (hp : validPrefTable p = true) (b : Fin p.1) :
    isFJobTable p b.val = true ↔ b ∈ (toOneSided p).fJobs := by
  rw [OneSidedInstance.mem_fJobs_iff]
  simp only [isFJobTable, List.any_eq_true, List.mem_range, isHeadEq_eq_true_iff]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact ⟨⟨a, ha⟩, (head?_eq_some_iff_fJob p hp ⟨a, ha⟩ b).mp heq⟩
  · rintro ⟨a, ha⟩
    exact ⟨a.val, a.isLt, (head?_eq_some_iff_fJob p hp a b).mpr ha⟩

private lemma rJobList_head?_eq_some_iff (p : PrefTable) (hp : validPrefTable p = true)
    (a : Fin p.2.length) (b : Fin p.1) :
    (rJobList p a.val).head? = some b.val ↔ (toOneSided p).rJob a = some b := by
  rw [OneSidedInstance.rJob_eq_some_iff]
  have hvalid : (∀ x ∈ p.2.getD a.val [], x < p.1) ∧ (p.2.getD a.val []).Nodup := by
    rw [List.getD_eq_getElem p.2 [] a.isLt]
    exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem a.isLt)
  have hfilt : ∀ (L : List ℕ) (pred : ℕ → Bool) (x : ℕ),
      (L.filter pred).head? = some x ↔
        x ∈ L ∧ pred x = true ∧ ∀ y ∈ L, pred y = true → L.idxOf x ≤ L.idxOf y := by
    intro L pred x
    induction L with
    | nil => simp
    | cons z zs ih =>
      simp only [List.filter_cons]
      cases hcz : pred z with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨hx, hpx, hmin⟩
          refine ⟨List.mem_cons_of_mem z hx, hpx, fun y hy hpy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyzs
          · exact Bool.noConfusion (hcz.symm.trans hpy)
          · have hzx : z ≠ x := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpx)
            have hzy : z ≠ y := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpy)
            simp only [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy]
            exact Nat.succ_le_succ (hmin y hyzs hpy)
        · rintro ⟨hx, hpx, hmin⟩
          have hzx : z ≠ x := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpx)
          have hxzs : x ∈ zs := (List.mem_cons.mp hx).resolve_left hzx.symm
          refine ⟨hxzs, hpx, fun y hyzs hpy => ?_⟩
          have hzy : z ≠ y := fun h => Bool.noConfusion ((h ▸ hcz).symm.trans hpy)
          have h := hmin y (List.mem_cons_of_mem z hyzs) hpy
          simp only [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy] at h
          omega
      | true =>
        simp only [↓reduceIte, List.head?_cons, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨List.mem_cons_self, hcz, fun _ _ _ => by simp⟩
        · rintro ⟨_, _, hmin⟩
          have hle := hmin z List.mem_cons_self hcz
          simp only [List.idxOf_cons_self, Nat.le_zero] at hle
          by_cases hzx : z = x
          · exact hzx
          · simp [List.idxOf_cons_ne _ hzx] at hle
  rw [rJobList, hfilt]
  simp only [Bool.not_eq_true', toOneSided_adj, toOneSided_rankA]
  constructor
  · rintro ⟨hbMem, hbNotF, hmin⟩
    have hnotF : b ∉ (toOneSided p).fJobs := fun h =>
      Bool.noConfusion (hbNotF.symm.trans ((isFJobTable_eq_true_iff p hp b).mpr h))
    refine ⟨by simpa [List.any_eq_true] using hbMem, hnotF, fun b' hb' hb'NotF => ?_⟩
    have hb'Mem : b'.val ∈ p.2.getD a.val [] := by simpa [List.any_eq_true] using hb'
    have hb'F : isFJobTable p b'.val = false := by
      cases h : isFJobTable p b'.val
      · rfl
      · exact absurd ((isFJobTable_eq_true_iff p hp b').mp h) hb'NotF
    exact hmin b'.val hb'Mem hb'F
  · rintro ⟨hbAdj, hbNotF, hmin⟩
    have hbMem : b.val ∈ p.2.getD a.val [] := by simpa [List.any_eq_true] using hbAdj
    have hbF : isFJobTable p b.val = false := by
      cases h : isFJobTable p b.val
      · rfl
      · exact absurd ((isFJobTable_eq_true_iff p hp b).mp h) hbNotF
    refine ⟨hbMem, hbF, fun y hyMem hyF => ?_⟩
    have hyLt : y < p.1 := hvalid.1 y hyMem
    have hyAdj : ((p.2.getD a.val []).any fun x => decide (x = y)) = true := by
      simpa [List.any_eq_true] using hyMem
    have hyNotF : (⟨y, hyLt⟩ : Fin p.1) ∉ (toOneSided p).fJobs := fun h =>
      Bool.noConfusion (hyF.symm.trans ((isFJobTable_eq_true_iff p hp ⟨y, hyLt⟩).mpr h))
    exact hmin ⟨y, hyLt⟩ hyAdj hyNotF

private lemma rJobList_isEmpty_iff (p : PrefTable) (hp : validPrefTable p = true)
    (a : Fin p.2.length) :
    (rJobList p a.val).isEmpty = true ↔ (toOneSided p).rJob a = none := by
  rw [OneSidedInstance.rJob_eq_none_iff]
  simp only [rJobList, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true']
  have hvalid : ∀ x ∈ p.2.getD a.val [], x < p.1 := by
    rw [List.getD_eq_getElem p.2 [] a.isLt]
    exact ((validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem a.isLt)).1
  constructor
  · intro h b hbAdj
    have hbMem : b.val ∈ p.2.getD a.val [] := by
      simpa [toOneSided_adj, List.any_eq_true] using hbAdj
    have hnotF := h b.val hbMem
    cases hF : isFJobTable p b.val
    · exact absurd hF hnotF
    · exact (isFJobTable_eq_true_iff p hp b).mp hF
  · intro h y hyMem hyF
    have hyLt : y < p.1 := hvalid y hyMem
    have hyAdj : (toOneSided p).adj (a, ⟨y, hyLt⟩) = true := by
      simpa [toOneSided_adj, List.any_eq_true] using hyMem
    exact Bool.noConfusion (hyF.symm.trans ((isFJobTable_eq_true_iff p hp ⟨y, hyLt⟩).mpr
      (h ⟨y, hyLt⟩ hyAdj)))

/-- Specification of `isPerturbedPrefTable`. -/
theorem isPerturbedPrefTable_iff (a₁ : ℕ) (p p' : PrefTable) :
    isPerturbedPrefTable a₁ p p' = true ↔
      ∃ (_ : validPrefTable p = true) (_ : validPrefTable p' = true)
        (hA : p.2.length = p'.2.length) (hB : p.1 = p'.1) (ha : a₁ < p.2.length),
        let I := toOneSided p
        let I' : OneSidedInstance (Fin p.2.length) (Fin p.1) :=
          { adj := fun e => (toOneSided p').adj (Fin.cast hA e.1, Fin.cast hB e.2)
            rankA := fun a b => (toOneSided p').rankA (Fin.cast hA a) (Fin.cast hB b)
            strictA := fun a b₁ b₂ h1 h2 heq => by
              have h := (toOneSided p').strictA (Fin.cast hA a) (Fin.cast hB b₁)
                (Fin.cast hB b₂) h1 h2 heq
              exact Fin.ext (congrArg (fun y : Fin p'.1 => y.val) h) }
        OneSidedInstance.PerturbedAt ⟨a₁, ha⟩ I I' := by
  have hBoolEq : ∀ c₁ c₂ : Bool, ((c₁ && c₂) || (!c₁ && !c₂)) = true ↔ c₁ = c₂ := by
    intro c₁ c₂; cases c₁ <;> cases c₂ <;> decide
  simp only [isPerturbedPrefTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨hp, hp'⟩, hB⟩, hA⟩, ha⟩, hall⟩
    refine ⟨hp, hp', hA, hB, ha, OneSidedInstance.perturbedAt_iff.mpr ⟨?_, ?_⟩⟩
    · funext ⟨a, b⟩
      have h := hall a.val a.isLt
      by_cases haa : a.val = a₁
      · simp only [haa, ↓reduceIte, List.all_eq_true, List.mem_range, hBoolEq] at h
        rw [toOneSided_adj]
        dsimp only
        rw [toOneSided_adj]
        simpa only [haa, Fin.val_cast] using h b.val b.isLt
      · simp only [haa, ↓reduceIte, eqNatList_eq_true_iff] at h
        rw [toOneSided_adj]
        dsimp only
        rw [toOneSided_adj, Fin.val_cast, Fin.val_cast, h]
    · intro a hne
      have hneV : a.val ≠ a₁ := fun h => hne (Fin.ext h)
      have h := hall a.val a.isLt
      simp only [hneV, ↓reduceIte, eqNatList_eq_true_iff] at h
      funext b
      rw [toOneSided_rankA]
      dsimp only
      rw [toOneSided_rankA, Fin.val_cast, Fin.val_cast, h]
  · rintro ⟨hp, hp', hA, hB, ha, hpert⟩
    obtain ⟨hadj, hrank⟩ := OneSidedInstance.perturbedAt_iff.mp hpert
    refine ⟨⟨⟨⟨⟨hp, hp'⟩, hB⟩, hA⟩, ha⟩, fun a haLt => ?_⟩
    by_cases haa : a = a₁
    · simp only [haa, ↓reduceIte, List.all_eq_true, List.mem_range, hBoolEq]
      intro b hbLt
      have h := congrFun hadj (⟨a₁, ha⟩, ⟨b, hbLt⟩)
      rw [toOneSided_adj] at h
      dsimp only at h
      rw [toOneSided_adj] at h
      exact h
    · simp only [haa, ↓reduceIte, eqNatList_eq_true_iff]
      have hne : (⟨a, haLt⟩ : Fin p.2.length) ≠ ⟨a₁, ha⟩ := fun h => haa (congrArg Fin.val h)
      have hL1 : (∀ x ∈ p.2.getD a [], x < p.1) ∧ (p.2.getD a []).Nodup := by
        rw [List.getD_eq_getElem p.2 [] haLt]
        exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem haLt)
      have hL2 : (∀ x ∈ p'.2.getD a [], x < p'.1) ∧ (p'.2.getD a []).Nodup := by
        rw [List.getD_eq_getElem p'.2 [] (hA ▸ haLt)]
        exact (validPrefTable_eq_true_iff p').mp hp' _ (List.getElem_mem (hA ▸ haLt))
      let L₁ := p.2.getD a []
      let L₂ := p'.2.getD a []
      have hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂ := by
        intro x
        constructor
        · intro hx
          have hxLt : x < p.1 := hL1.1 x hx
          have h := congrFun hadj (⟨a, haLt⟩, ⟨x, hxLt⟩)
          have h1 : (toOneSided p).adj (⟨a, haLt⟩, ⟨x, hxLt⟩) = true := by
            simpa [toOneSided_adj, L₁, List.any_eq_true] using hx
          rw [h] at h1
          simpa [toOneSided_adj, L₂, List.any_eq_true] using h1
        · intro hx
          have hxLt : x < p.1 := hB ▸ hL2.1 x hx
          have h := congrFun hadj (⟨a, haLt⟩, ⟨x, hxLt⟩)
          have h2 : (toOneSided p').adj (Fin.cast hA ⟨a, haLt⟩, Fin.cast hB ⟨x, hxLt⟩) =
              true := by
            simpa [toOneSided_adj, L₂, List.any_eq_true] using hx
          rw [← h] at h2
          simpa [toOneSided_adj, L₁, List.any_eq_true] using h2
      have hlenEq : L₁.length = L₂.length := by
        have h1 : L₁.toFinset = L₂.toFinset := by ext x; simp [hmem]
        rw [← List.toFinset_card_of_nodup hL1.2, ← List.toFinset_card_of_nodup hL2.2, h1]
      change L₁ = L₂
      refine List.ext_getElem hlenEq fun i hi1 hi2 => ?_
      have hxMem1 : L₁[i] ∈ L₁ := List.getElem_mem hi1
      have hxLt : L₁[i] < p.1 := hL1.1 _ hxMem1
      have hxMem2 : L₁[i] ∈ L₂ := (hmem _).mp hxMem1
      have hidxEq : L₁.idxOf L₁[i] = L₂.idxOf L₁[i] := by
        have h := congrFun (hrank ⟨a, haLt⟩ hne) ⟨L₁[i], hxLt⟩
        rw [toOneSided_rankA] at h
        dsimp only at h
        rw [toOneSided_rankA] at h
        exact h
      have hidx1 : L₁.idxOf L₁[i] = i := List.Nodup.idxOf_getElem hL1.2 i hi1
      have hidx2 : L₂.idxOf L₁[i] = i := hidxEq.symm.trans hidx1
      have hlt2 : L₂.idxOf L₁[i] < L₂.length := List.idxOf_lt_length_of_mem hxMem2
      have hg : L₂[L₂.idxOf L₁[i]]'hlt2 = L₁[i] := List.getElem_idxOf hlt2
      simpa only [hidx2] using hg.symm

/-- `isPerturbedPrefTable` is polynomial-time computable. -/
theorem computableInPolyTime_isPerturbedPrefTable :
    ComputableInPolyTime (fun x : RPMOneSidedInput => isPerturbedPrefTable x.1 x.2.1 x.2.2)
      encRPMOneSided encBool := by
  simp only [isPerturbedPrefTable, validPrefTable, isNodupList, eqNatList]
  fun_prop

private theorem computableInPolyTime_isFJobTable :
    ComputableInPolyTime (fun x : PrefTable × ℕ => isFJobTable x.1 x.2)
      (encPair encPrefTable encUnary) encBool := by
  simp only [isFJobTable, isHeadEq]
  fun_prop

private theorem computableInPolyTime_rJobList :
    ComputableInPolyTime (fun x : PrefTable × ℕ => rJobList x.1 x.2)
      (encPair encPrefTable encUnary) (encList encUnary) := by
  simp only [rJobList, isFJobTable, isHeadEq]
  fun_prop

private theorem computableInPolyTime_robustOneSidedEdge :
    ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ =>
        robustOneSidedEdge q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair encRPMOneSided (encPair encUnary encUnary)) encBool := by
  let encQ := encPair encRPMOneSided (encPair encUnary encUnary)
  have hR1 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => rJobList q.1.2.1 q.2.1)
      encQ (encList encUnary) :=
    computableInPolyTime_rJobList.comp
      (by fun_prop : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => (q.1.2.1, q.2.1))
        encQ (encPair encPrefTable encUnary))
  have hR2 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => rJobList q.1.2.2 q.2.1)
      encQ (encList encUnary) :=
    computableInPolyTime_rJobList.comp
      (by fun_prop : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => (q.1.2.2, q.2.1))
        encQ (encPair encPrefTable encUnary))
  have hL1 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.1.2.1.2.getD q.2.1 [])
      encQ (encList encUnary) := by fun_prop
  have hL2 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.1.2.2.2.getD q.2.1 [])
      encQ (encList encUnary) := by fun_prop
  have hv : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.2.2) encQ encUnary := by
    fun_prop
  have hH1 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => isHeadEq (q.1.2.1.2.getD q.2.1 []) q.2.2) encQ encBool :=
    computableInPolyTime_isHeadEq.comp (hL1.prod hv)
  have hHR1 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => isHeadEq (rJobList q.1.2.1 q.2.1) q.2.2) encQ encBool :=
    computableInPolyTime_isHeadEq.comp (hR1.prod hv)
  have hH2 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => isHeadEq (q.1.2.2.2.getD q.2.1 []) q.2.2) encQ encBool :=
    computableInPolyTime_isHeadEq.comp (hL2.prod hv)
  have hHR2 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => isHeadEq (rJobList q.1.2.2 q.2.1) q.2.2) encQ encBool :=
    computableInPolyTime_isHeadEq.comp (hR2.prod hv)
  have hThen : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ =>
        (isHeadEq (q.1.2.1.2.getD q.2.1 []) q.2.2 || isHeadEq (rJobList q.1.2.1 q.2.1) q.2.2) &&
        (isHeadEq (q.1.2.2.2.getD q.2.1 []) q.2.2 || isHeadEq (rJobList q.1.2.2 q.2.1) q.2.2))
      encQ encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_or.comp (hH1.prod hHR1)).prod
        (ComputableInPolyTime.bool_or.comp (hH2.prod hHR2)))
  have hE1 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => (q.1.2.1.2.getD q.2.1 []).isEmpty) encQ encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnary).comp' hL1
  have hER1 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => (rJobList q.1.2.1 q.2.1).isEmpty) encQ encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnary).comp' hR1
  have hE2 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => (q.1.2.2.2.getD q.2.1 []).isEmpty) encQ encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnary).comp' hL2
  have hER2 : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => (rJobList q.1.2.2 q.2.1).isEmpty) encQ encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnary).comp' hR2
  have hEq : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => decide (q.2.2 = q.1.2.1.1 + q.2.1)) encQ encBool := by
    fun_prop
  have hElse : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ =>
        decide (q.2.2 = q.1.2.1.1 + q.2.1) &&
        ((q.1.2.1.2.getD q.2.1 []).isEmpty || (rJobList q.1.2.1 q.2.1).isEmpty) &&
        ((q.1.2.2.2.getD q.2.1 []).isEmpty || (rJobList q.1.2.2 q.2.1).isEmpty))
      encQ encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
          (hEq.prod (ComputableInPolyTime.bool_or.comp (hE1.prod hER1)))).prod
        (ComputableInPolyTime.bool_or.comp (hE2.prod hER2)))
  have hCond : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ => decide (q.2.2 < q.1.2.1.1)) encQ encBool := by fun_prop
  have h := ComputableInPolyTime.ite' hCond hThen hElse
  unfold robustOneSidedEdge
  exact h

private theorem computableInPolyTime_decideRPMOneSided :
    ComputableInPolyTime (fun x : RPMOneSidedInput => decideRPMOneSided x)
      encRPMOneSided encBool := by
  let encQ := encPair encRPMOneSided (encPair encUnary encUnary)
  have hQ1 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.1)
      encQ encRPMOneSided := ComputableInPolyTime.fst encRPMOneSided (encPair encUnary encUnary)
  have hQ2 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.2)
      encQ (encPair encUnary encUnary) :=
    ComputableInPolyTime.snd encRPMOneSided (encPair encUnary encUnary)
  have hQp1 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.1.2.1)
      encQ encPrefTable := hQ1.snd'.fst'
  have hQp2 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.1.2.2)
      encQ encPrefTable := hQ1.snd'.snd'
  have hQv : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => q.2.2)
      encQ encUnary := hQ2.snd'
  have hEdge := computableInPolyTime_robustOneSidedEdge
  have hF1 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => isFJobTable q.1.2.1 q.2.2)
      encQ encBool := computableInPolyTime_isFJobTable.comp' (hQp1.prod hQv)
  have hF2 : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => isFJobTable q.1.2.2 q.2.2)
      encQ encBool := computableInPolyTime_isFJobTable.comp' (hQp2.prod hQv)
  have hLt : ComputableInPolyTime (fun q : RPMOneSidedInput × ℕ × ℕ => decide (q.2.2 < q.1.2.1.1))
      encQ encBool := ComputableInPolyTime.unary_lt' hQv hQp1.fst'
  have hReqEdge : ComputableInPolyTime
      (fun q : RPMOneSidedInput × ℕ × ℕ =>
        (decide (q.2.2 < q.1.2.1.1) &&
          (isFJobTable q.1.2.1 q.2.2 || isFJobTable q.1.2.2 q.2.2)) &&
        robustOneSidedEdge q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      encQ encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hLt (ComputableInPolyTime.bool_or.comp' (hF1.prod hF2)))
      hEdge
  have hX : ComputableInPolyTime (fun x : RPMOneSidedInput => x)
      encRPMOneSided encRPMOneSided := ComputableInPolyTime.id'
  have hNB : ComputableInPolyTime (fun x : RPMOneSidedInput => x.2.1.1)
      encRPMOneSided encUnary := hX.snd'.fst'.fst'
  have hNA : ComputableInPolyTime (fun x : RPMOneSidedInput => x.2.1.2.length)
      encRPMOneSided encUnary :=
    (ComputableInPolyTime.length_list (encList encUnary)).comp' hX.snd'.fst'.snd'
  have hNR : ComputableInPolyTime (fun x : RPMOneSidedInput => x.2.1.1 + x.2.1.2.length)
      encRPMOneSided encUnary := ComputableInPolyTime.unary_add' hNB hNA
  have hCardAll : ComputableInPolyTime
      (fun x : RPMOneSidedInput =>
        maxMatchCard x.2.1.2.length (x.2.1.1 + x.2.1.2.length)
          (robustOneSidedEdge x.2.1 x.2.2))
      encRPMOneSided encUnary :=
    computableInPolyTime_maxMatchCard hNA hNR hEdge
  have hCardReq : ComputableInPolyTime
      (fun x : RPMOneSidedInput =>
        maxMatchCard x.2.1.2.length (x.2.1.1 + x.2.1.2.length)
          (fun a v => (decide (v < x.2.1.1) && (isFJobTable x.2.1 v || isFJobTable x.2.2 v)) &&
            robustOneSidedEdge x.2.1 x.2.2 a v))
      encRPMOneSided encUnary :=
    computableInPolyTime_maxMatchCard hNA hNR hReqEdge
  have hRangeB : ComputableInPolyTime (fun x : RPMOneSidedInput => List.range x.2.1.1)
      encRPMOneSided (encList encUnary) := ComputableInPolyTime.range.comp' hNB
  have hReqCount : ComputableInPolyTime
      (fun x : RPMOneSidedInput =>
        ((List.range x.2.1.1).filter fun b =>
          isFJobTable x.2.1 b || isFJobTable x.2.2 b).length)
      encRPMOneSided encUnary := by
    have hP1 : ComputableInPolyTime (fun p : RPMOneSidedInput × ℕ => p.1)
        (encPair encRPMOneSided encUnary) encRPMOneSided :=
      ComputableInPolyTime.fst encRPMOneSided encUnary
    have hP2 : ComputableInPolyTime (fun p : RPMOneSidedInput × ℕ => p.2)
        (encPair encRPMOneSided encUnary) encUnary :=
      ComputableInPolyTime.snd encRPMOneSided encUnary
    have hPred : ComputableInPolyTime
        (fun p : RPMOneSidedInput × ℕ => isFJobTable p.1.2.1 p.2 || isFJobTable p.1.2.2 p.2)
        (encPair encRPMOneSided encUnary) encBool :=
      ComputableInPolyTime.bool_or.comp'
        ((computableInPolyTime_isFJobTable.comp' (hP1.snd'.fst'.prod hP2)).prod
          (computableInPolyTime_isFJobTable.comp' (hP1.snd'.snd'.prod hP2)))
    exact (ComputableInPolyTime.length_list encUnary).comp'
      (ComputableInPolyTime.filterWithInput hRangeB hPred)
  have hEqAll := ComputableInPolyTime.unary_eq' hCardAll hNA
  have hEqReq := ComputableInPolyTime.unary_eq' hCardReq hReqCount
  have hThen := ComputableInPolyTime.bool_and' hEqAll hEqReq
  exact ComputableInPolyTime.ite' computableInPolyTime_isPerturbedPrefTable hThen
    (ComputableInPolyTime.const false)

/-- Correctness of `decideRPMOneSided`. -/
theorem decideRPMOneSided_eq_true_iff (x : RPMOneSidedInput) :
    decideRPMOneSided x = true ↔ x ∈ RPMOneSidedLanguage := by
  classical
  rcases x with ⟨a₁, p, p'⟩
  unfold decideRPMOneSided
  by_cases hpertB : isPerturbedPrefTable a₁ p p' = true
  · simp only [hpertB, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨hp, hp', hA, hB, ha, hpert⟩ := (isPerturbedPrefTable_iff a₁ p p').mp hpertB
    let I := toOneSided p
    let I' : OneSidedInstance (Fin p.2.length) (Fin p.1) :=
      { adj := fun e => (toOneSided p').adj (Fin.cast hA e.1, Fin.cast hB e.2)
        rankA := fun a b => (toOneSided p').rankA (Fin.cast hA a) (Fin.cast hB b)
        strictA := fun a b₁ b₂ h1 h2 heq => by
          have h := (toOneSided p').strictA (Fin.cast hA a) (Fin.cast hB b₁)
            (Fin.cast hB b₂) h1 h2 heq
          exact Fin.ext (congrArg (fun y : Fin p'.1 => y.val) h) }
    have hf'_some : ∀ (a : Fin p.2.length) (b : Fin p.1),
        (p'.2.getD a.val []).head? = some b.val ↔ I'.fJob a = some b := by
      intro a b
      rw [show (p'.2.getD a.val []).head? = (p'.2.getD (Fin.cast hA a).val []).head? from rfl,
        show some b.val = some (Fin.cast hB b).val from rfl,
        head?_eq_some_iff_fJob p' hp' (Fin.cast hA a) (Fin.cast hB b),
        OneSidedInstance.fJob_eq_some_iff, OneSidedInstance.fJob_eq_some_iff]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun b' hb' => h2 (Fin.cast hB b') hb'⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun b' hb' => h2 (Fin.cast hB.symm b') (by
          dsimp only [I']; simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hb')⟩⟩
    have hf'_none : ∀ (a : Fin p.2.length),
        (p'.2.getD a.val []).head? = none ↔ I'.fJob a = none := by
      intro a
      rw [show (p'.2.getD a.val []).head? = (p'.2.getD (Fin.cast hA a).val []).head? from rfl,
        head?_eq_none_iff_fJob p' hp' (Fin.cast hA a),
        OneSidedInstance.fJob_eq_none_iff, OneSidedInstance.fJob_eq_none_iff]
      exact ⟨fun h b => h (Fin.cast hB b), fun h b => by
        have hb := h (Fin.cast hB.symm b)
        dsimp only [I'] at hb
        simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hb⟩
    have hF'_mem : ∀ (b : Fin p.1), isFJobTable p' b.val = true ↔ b ∈ I'.fJobs := by
      intro b
      rw [show b.val = (Fin.cast hB b).val from rfl,
        isFJobTable_eq_true_iff p' hp' (Fin.cast hB b),
        OneSidedInstance.mem_fJobs_iff, OneSidedInstance.mem_fJobs_iff]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨Fin.cast hA.symm a, (hf'_some _ b).mp ?_⟩
        simpa using (head?_eq_some_iff_fJob p' hp' a (Fin.cast hB b)).mpr ha
      · rintro ⟨a, ha⟩
        exact ⟨Fin.cast hA a, (head?_eq_some_iff_fJob p' hp' (Fin.cast hA a) (Fin.cast hB b)).mp
          ((hf'_some a b).mpr ha)⟩
    have hr'_some : ∀ (a : Fin p.2.length) (b : Fin p.1),
        (rJobList p' a.val).head? = some b.val ↔ I'.rJob a = some b := by
      intro a b
      rw [show (rJobList p' a.val).head? = (rJobList p' (Fin.cast hA a).val).head? from rfl,
        show some b.val = some (Fin.cast hB b).val from rfl,
        rJobList_head?_eq_some_iff p' hp' (Fin.cast hA a) (Fin.cast hB b),
        OneSidedInstance.rJob_eq_some_iff, OneSidedInstance.rJob_eq_some_iff]
      have hFb : ∀ x : Fin p.1, Fin.cast hB x ∈ (toOneSided p').fJobs ↔ x ∈ I'.fJobs := by
        intro x; rw [← isFJobTable_eq_true_iff p' hp' (Fin.cast hB x), ← hF'_mem x]; rfl
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => h2 ((hFb b).mpr h), fun b' hb' hnot =>
          h3 (Fin.cast hB b') hb' fun h => hnot ((hFb b').mp h)⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => h2 ((hFb b).mp h), fun b' hb' hnot =>
          h3 (Fin.cast hB.symm b')
            (by dsimp only [I']; simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hb')
            fun h => hnot (by
              have h' := (hFb (Fin.cast hB.symm b')).mpr h
              simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using h')⟩⟩
    have hr'_none : ∀ (a : Fin p.2.length),
        (rJobList p' a.val).isEmpty = true ↔ I'.rJob a = none := by
      intro a
      rw [show (rJobList p' a.val).isEmpty = (rJobList p' (Fin.cast hA a).val).isEmpty from rfl,
        rJobList_isEmpty_iff p' hp' (Fin.cast hA a),
        OneSidedInstance.rJob_eq_none_iff, OneSidedInstance.rJob_eq_none_iff]
      have hFb : ∀ x : Fin p.1, Fin.cast hB x ∈ (toOneSided p').fJobs ↔ x ∈ I'.fJobs := by
        intro x; rw [← isFJobTable_eq_true_iff p' hp' (Fin.cast hB x), ← hF'_mem x]; rfl
      exact ⟨fun h b hb => (hFb b).mp (h (Fin.cast hB b) hb),
        fun h b hb => by
          have hb' : I'.adj (a, Fin.cast hB.symm b) = true := by
            dsimp only [I']; simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using hb
          have h' := (hFb (Fin.cast hB.symm b)).mpr (h (Fin.cast hB.symm b) hb')
          simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using h'⟩
    let eR : Fin p.1 ⊕ Fin p.2.length ≃ Fin (p.1 + p.2.length) := finSumFinEquiv
    let H : Fin p.2.length × Fin (p.1 + p.2.length) → Bool :=
      fun e => OneSidedInstance.robustOneSidedGraph I I' (e.1, eR.symm e.2)
    have hH_agree : ∀ (a : Fin p.2.length) (v : Fin (p.1 + p.2.length)),
        robustOneSidedEdge p p' a.val v.val = H (a, v) := by
      intro a v
      rcases eR.surjective v with ⟨u, rfl⟩
      cases u with
      | inl b =>
        have hval : (eR (Sum.inl b)).val = b.val := by simp [eR, finSumFinEquiv]
        simp only [H, Equiv.symm_apply_apply, robustOneSidedEdge, hval, b.isLt, decide_true,
          ↓reduceIte]
        rw [Bool.eq_iff_iff, OneSidedInstance.robustOneSidedGraph_inl_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true, isHeadEq_eq_true_iff,
          head?_eq_some_iff_fJob p hp a b, rJobList_head?_eq_some_iff p hp a b,
          hf'_some a b, hr'_some a b, I]
      | inr a' =>
        have hval : (eR (Sum.inr a')).val = p.1 + a'.val := by simp [eR, finSumFinEquiv]
        have hnotlt : ¬ (p.1 + a'.val < p.1) := by omega
        simp only [H, Equiv.symm_apply_apply, robustOneSidedEdge, hval, hnotlt, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [Bool.eq_iff_iff, OneSidedInstance.robustOneSidedGraph_inr_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          rJobList_isEmpty_iff p hp a, hr'_none a]
        rw [List.isEmpty_iff, ← List.head?_eq_none_iff, head?_eq_none_iff_fJob p hp a,
          List.isEmpty_iff, ← List.head?_eq_none_iff, hf'_none a]
        constructor
        · rintro ⟨⟨heq, h1⟩, h2⟩
          exact ⟨Fin.ext (by omega), h1, h2⟩
        · rintro ⟨heq, h1, h2⟩
          exact ⟨⟨by rw [congrArg Fin.val heq], h1⟩, h2⟩
    let reqFin : Finset (Fin (p.1 + p.2.length)) :=
      ((I.fJobs ∪ I'.fJobs).image Sum.inl).image eR
    have hReq_mem : ∀ v : Fin (p.1 + p.2.length),
        (decide (v.val < p.1) && (isFJobTable p v.val || isFJobTable p' v.val)) = true ↔
          v ∈ reqFin := by
      intro v
      rcases eR.surjective v with ⟨u, rfl⟩
      cases u with
      | inl b =>
        have hval : (eR (Sum.inl b)).val = b.val := by simp [eR, finSumFinEquiv]
        simp only [hval, b.isLt, decide_true, Bool.true_and, Bool.or_eq_true,
          isFJobTable_eq_true_iff p hp b, hF'_mem b, reqFin, Finset.mem_image, Finset.mem_union]
        constructor
        · intro h; exact ⟨Sum.inl b, ⟨b, h, rfl⟩, rfl⟩
        · rintro ⟨x, ⟨b', hb', rfl⟩, heq⟩
          have : b' = b := Sum.inl.inj (eR.injective heq)
          exact this ▸ hb'
      | inr a' =>
        have hval : (eR (Sum.inr a')).val = p.1 + a'.val := by simp [eR, finSumFinEquiv]
        have hnotlt : ¬ (p.1 + a'.val < p.1) := by omega
        simp only [hval, hnotlt, decide_false, Bool.false_and, Bool.false_eq_true, false_iff,
          reqFin, Finset.mem_image]
        rintro ⟨x, ⟨b', _, rfl⟩, heq⟩
        exact Sum.inl_ne_inr (eR.injective heq)
    have hReqCount :
        ((List.range p.1).filter fun b => isFJobTable p b || isFJobTable p' b).length =
          reqFin.card := by
      let L := (List.range p.1).filter fun b => isFJobTable p b || isFJobTable p' b
      have hnd : L.Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hcard1 : reqFin.card = (I.fJobs ∪ I'.fJobs).card := by
        rw [Finset.card_image_of_injective _ eR.injective,
          Finset.card_image_of_injective _ Sum.inl_injective]
      rw [hcard1]
      have heqS : L.toFinset = (I.fJobs ∪ I'.fJobs).image Fin.val := by
        ext b
        simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true,
          Finset.mem_image, Finset.mem_union]
        constructor
        · rintro ⟨hb, h⟩
          refine ⟨⟨b, hb⟩, ?_, rfl⟩
          rwa [← isFJobTable_eq_true_iff p hp ⟨b, hb⟩, ← hF'_mem ⟨b, hb⟩]
        · rintro ⟨b', hb', rfl⟩
          refine ⟨b'.isLt, ?_⟩
          rwa [isFJobTable_eq_true_iff p hp b', hF'_mem b']
      rw [heqS, Finset.card_image_of_injective _ Fin.val_injective]
    obtain ⟨MA, hMA⟩ := TwoSidedOneTieInstance.exists_isMaxMatching H
    obtain ⟨MB, hMB⟩ := TwoSidedOneTieInstance.exists_isMaxMatching
      (TwoSidedOneTieInstance.restrictRight H reqFin)
    have hCard1 : maxMatchCard p.2.length (p.1 + p.2.length) (robustOneSidedEdge p p') = MA.card :=
      maxMatchCard_spec H (robustOneSidedEdge p p') hH_agree MA hMA
    have hCard2 : maxMatchCard p.2.length (p.1 + p.2.length)
        (fun a v => (decide (v < p.1) && (isFJobTable p v || isFJobTable p' v)) &&
          robustOneSidedEdge p p' a v) = MB.card := by
      refine maxMatchCard_spec (TwoSidedOneTieInstance.restrictRight H reqFin) _ ?_ MB hMB
      intro a v
      rw [TwoSidedOneTieInstance.restrictRight_apply, hH_agree a v]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact hReq_mem v
    rw [hCard1, hCard2, hReqCount]
    have hSatA_iff : MA.card = p.2.length ↔
        ∃ M, IsMatching (OneSidedInstance.robustOneSidedGraph I I') M ∧
          Finset.univ ⊆ matchedLeft M := by
      have hEq1 : MA.card = (Finset.univ : Finset (Fin p.2.length)).card ↔
          TwoSidedOneTieInstance.HasSatLeft H Finset.univ := by
        have hMA' : IsMaxMatching (TwoSidedOneTieInstance.restrictLeft H Finset.univ) MA := by
          have heq : TwoSidedOneTieInstance.restrictLeft H Finset.univ = H := by
            funext e; simp [TwoSidedOneTieInstance.restrictLeft_apply]
          rwa [heq]
        exact (TwoSidedOneTieInstance.hasSatLeft_iff_maxCard_restrict_eq H Finset.univ hMA').symm
      rw [show (MA.card = p.2.length) = (MA.card = (Finset.univ : Finset (Fin p.2.length)).card) by
            simp,
        hEq1, TwoSidedOneTieInstance.hasSatLeft_iff]
      constructor
      · rintro ⟨M, hM, hsat⟩
        refine ⟨M.image (fun e => (e.1, eR.symm e.2)), ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · intro e he
            obtain ⟨⟨a, v⟩, hm, rfl⟩ := Finset.mem_image.mp he
            exact hM.1 (a, v) hm
          · intro u v₁ v₂ h1 h2
            obtain ⟨⟨a₁, w₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨a₂, w₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
            have ha1 : a₁ = u := (Prod.mk.inj he1).1
            have ha2 : a₂ = u := (Prod.mk.inj he2).1
            have hw : w₁ = w₂ := hM.2.1 u w₁ w₂ (ha1 ▸ hm1) (ha2 ▸ hm2)
            rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hw]
          · intro u₁ u₂ v h1 h2
            obtain ⟨⟨a₁, w₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨a₂, w₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
            have hw : w₁ = w₂ := eR.symm.injective
              ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
            exact (Prod.mk.inj he1).1.symm.trans
              ((hM.2.2 a₁ a₂ w₂ (hw ▸ hm1) hm2).trans (Prod.mk.inj he2).1)
        · intro a ha
          obtain ⟨v, hv⟩ := mem_matchedLeft.mp (hsat ha)
          exact mem_matchedLeft.mpr ⟨eR.symm v, Finset.mem_image.mpr ⟨(a, v), hv, rfl⟩⟩
      · rintro ⟨M, hM, hsat⟩
        refine ⟨M.image (fun e => (e.1, eR e.2)), ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · intro e he
            obtain ⟨⟨a, u⟩, hm, rfl⟩ := Finset.mem_image.mp he
            simpa [H] using hM.1 (a, u) hm
          · intro u v₁ v₂ h1 h2
            obtain ⟨⟨a₁, w₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨a₂, w₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
            have ha1 : a₁ = u := (Prod.mk.inj he1).1
            have ha2 : a₂ = u := (Prod.mk.inj he2).1
            have hw : w₁ = w₂ := hM.2.1 u w₁ w₂ (ha1 ▸ hm1) (ha2 ▸ hm2)
            rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hw]
          · intro u₁ u₂ v h1 h2
            obtain ⟨⟨a₁, w₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨a₂, w₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
            have hw : w₁ = w₂ := eR.injective
              ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
            exact (Prod.mk.inj he1).1.symm.trans
              ((hM.2.2 a₁ a₂ w₂ (hw ▸ hm1) hm2).trans (Prod.mk.inj he2).1)
        · intro a ha
          obtain ⟨u, hu⟩ := mem_matchedLeft.mp (hsat ha)
          exact mem_matchedLeft.mpr ⟨eR u, Finset.mem_image.mpr ⟨(a, u), hu, rfl⟩⟩
    have hSatB_iff : MB.card = reqFin.card ↔
        ∃ M, IsMatching (OneSidedInstance.robustOneSidedGraph I I') M ∧
          ((I.fJobs ∪ I'.fJobs).image Sum.inl) ⊆ matchedRight M := by
      have hEq2 : MB.card = reqFin.card ↔
          TwoSidedOneTieInstance.HasSatLeft (flipBip H) reqFin := by
        have hMBflip : IsMaxMatching
            (TwoSidedOneTieInstance.restrictLeft (flipBip H) reqFin) (flipMatching MB) := by
          have heq : TwoSidedOneTieInstance.restrictLeft (flipBip H) reqFin =
              flipBip (TwoSidedOneTieInstance.restrictRight H reqFin) := by
            funext ⟨v, a⟩
            simp [TwoSidedOneTieInstance.restrictLeft_apply,
              TwoSidedOneTieInstance.restrictRight_apply, flipBip_apply]
          rw [heq]
          exact isMaxMatching_flipMatching hMB
        rw [← card_flipMatching MB]
        exact (TwoSidedOneTieInstance.hasSatLeft_iff_maxCard_restrict_eq
          (flipBip H) reqFin hMBflip).symm
      rw [hEq2, TwoSidedOneTieInstance.hasSatLeft_iff]
      constructor
      · rintro ⟨F, hF, hsat⟩
        let M : Finset (Fin p.2.length × (Fin p.1 ⊕ Fin p.2.length)) :=
          F.image fun e => (e.2, eR.symm e.1)
        refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨⟨v, a⟩, hm, rfl⟩ := Finset.mem_image.mp he
          have := hF.1 (v, a) hm
          rwa [flipBip_apply] at this
        · intro u v₁ v₂ h1 h2
          obtain ⟨⟨w₁, a₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨w₂, a₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
          have ha1 : a₁ = u := (Prod.mk.inj he1).1
          have ha2 : a₂ = u := (Prod.mk.inj he2).1
          have hw : w₁ = w₂ := hF.2.2 w₁ w₂ u (ha1 ▸ hm1) (ha2 ▸ hm2)
          rw [← (Prod.mk.inj he1).2, ← (Prod.mk.inj he2).2, hw]
        · intro u₁ u₂ v h1 h2
          obtain ⟨⟨w₁, a₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨w₂, a₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
          have hw : w₁ = w₂ := eR.symm.injective
            ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)
          exact (Prod.mk.inj he1).1.symm.trans
            ((hF.2.1 w₂ a₁ a₂ (hw ▸ hm1) hm2).trans (Prod.mk.inj he2).1)
        · intro u hu
          obtain ⟨a, ha⟩ := mem_matchedLeft.mp (hsat (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
          exact mem_matchedRight.mpr ⟨a, Finset.mem_image.mpr ⟨(eR u, a), ha, by simp⟩⟩
      · rintro ⟨M, hM, hsat⟩
        let F : Finset (Fin (p.1 + p.2.length) × Fin p.2.length) :=
          M.image fun e => (eR e.2, e.1)
        refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨⟨a, u⟩, hm, rfl⟩ := Finset.mem_image.mp he
          rw [flipBip_apply]
          simpa [H] using hM.1 (a, u) hm
        · intro w a₁ a₂ h1 h2
          obtain ⟨⟨x₁, u₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨x₂, u₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
          have hu : u₁ = u₂ := eR.injective
            ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
          exact (Prod.mk.inj he1).2.symm.trans
            ((hM.2.2 x₁ x₂ u₂ (hu ▸ hm1) hm2).trans (Prod.mk.inj he2).2)
        · intro w₁ w₂ a h1 h2
          obtain ⟨⟨x₁, u₁⟩, hm1, he1⟩ := Finset.mem_image.mp h1
          obtain ⟨⟨x₂, u₂⟩, hm2, he2⟩ := Finset.mem_image.mp h2
          have hx1 : x₁ = a := (Prod.mk.inj he1).2
          have hx2 : x₂ = a := (Prod.mk.inj he2).2
          have hu : u₁ = u₂ := hM.2.1 a u₁ u₂ (hx1 ▸ hm1) (hx2 ▸ hm2)
          rw [← (Prod.mk.inj he1).1, ← (Prod.mk.inj he2).1, hu]
        · intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨a, ha⟩ := mem_matchedRight.mp (hsat hu)
          exact mem_matchedLeft.mpr ⟨a, Finset.mem_image.mpr ⟨(a, u), ha, rfl⟩⟩
    rw [hSatA_iff, hSatB_iff, ← OneSidedInstance.exists_robustPopular_oneSided_iff I I']
    exact ⟨fun hrob => ⟨hp, hp', hA, hB, ha, hpert, hrob⟩,
      fun ⟨_, _, _, _, _, _, hrob⟩ => hrob⟩
  · simp only [hpertB, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hp, hp', hA, hB, ha, hpert, _⟩
    exact hpertB ((isPerturbedPrefTable_iff a₁ p p').mpr ⟨hp, hp', hA, hB, ha, hpert⟩)

/-- **Section 4.2 Polynomial-Time Theorem (`main.tex:298`)**:
single-agent `\RPMOneSd` belongs to `Cslib.Complexity.P encRPMOneSided`. -/
theorem rpmOneSided_mem_P : RPMOneSidedLanguage ∈ P encRPMOneSided :=
  ⟨decideRPMOneSided, computableInPolyTime_decideRPMOneSided,
    fun x => (decideRPMOneSided_eq_true_iff x).symm⟩

end Papers.arxiv_2510_25209
