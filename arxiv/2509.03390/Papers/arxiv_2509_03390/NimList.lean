module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Gottlieb, Dawood Khatana, Matjaž
   Krnc, Peter Muršič, Ismael Qureshi, "Row Impartial Terminus", arXiv:2509.03390,
   https://arxiv.org/abs/2509.03390v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_03390/README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.MisereGrundy

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Multi-Heap Nim: Sprague–Grundy, Bouton's Misère Theorem, and CGH Classification

This module formalizes fixed-length multi-heap Nim (`nimVecDigraph k` on `Fin k → ℕ`) and
variable-length finite Nim (`nimDigraph` on `List ℕ`) on top of `Digraph.nimHeap` and
`Digraph.cartSum`, proving the Section 2 Sprague–Grundy, Misère Nim, Conway-pair, and
Conway–Gurvich–Ho (CGH) classification results needed for the core/remnant reduction of Row
Impartial Terminus (`arXiv:2509.03390v1`).

## Main declarations

- `Papers.arxiv_2509_03390.nimVecDigraph`, `nimVecDigraph_wellFounded_flip`,
  `nimVecDigraph_isOutLocallyFinite`, `nimVecDigraph_isSink_iff`, `nimVecSuccIso`,
  `nimVecDigraph_grundy`:
  fixed-length `k`-heap Nim digraph, recursive isomorphism to
  `Digraph.nimHeap.cartSum (nimVecDigraph k)`, and Sprague–Grundy XOR formula.
- `Papers.arxiv_2509_03390.nimDigraph`, `nimDigraph_wellFounded_flip`,
  `nimDigraph_isOutLocallyFinite`, `nimDigraph_isSink_iff`, `nimLenSet`, `nimLenDigraph`,
  `nimVecIsoLen`, `nimDigraph_grundy`, `nimDigraph_isPPosition_iff`,
  `nimDigraph_isNPosition_iff`:
  variable-length finite Nim digraph, length-component isomorphism to `nimVecDigraph k`, and
  Sprague–Grundy XOR / P-position / N-position characterizations.
- `Papers.arxiv_2509_03390.nimAllLeOne`, `nimDigraph_misereGrundy_of_all_le_one`,
  `nimDigraph_conwayPair_of_all_le_one`, `nimDigraph_misereGrundy_of_exists_two_le`,
  `nimDigraph_conwayPair_of_exists_two_le`, `nimDigraph_conwayPair`,
  `nimDigraph_isMiserePPosition_iff`:
  Bouton's Misère Nim theorem and complete Conway-pair classification of `nimDigraph`.
- `Papers.arxiv_2509_03390.nimDigraph_isForced`, `nimDigraph_isMiserable`,
  `nimDigraph_not_isPet`, `nimDigraph_isTame`, `nimLenOneIso`, `nimLenDigraph_one_isForced`,
  `nimLenDigraph_one_isMiserable`, `nimLenDigraph_one_isPet`, `nimLenDigraph_one_isTame`:
  CGH classification of `Nim` (forced and miserable, hence tame, but not pet) and `1-Nim`
  (forced, miserable, pet, and tame).
- `Papers.arxiv_2509_03390.nimDigraph_adj_312_112`, `nimDigraph_grundy_312`,
  `nimDigraph_isPPosition_312`, `nimDigraph_grundy_112`, `nimDigraph_isNPosition_112`,
  `ncard_outNeighborSet_nim312`:
  the Section 2 explicit Nim example `(3, 1, 2) → (1, 1, 2)`.

## Source correspondence

- `main.tex` (`arXiv:2509.03390v1`):
  - Section 2 (`sec:2`, Sprague–Grundy theorem, disjunctive sum, Definition `ex:NIM`):
    `nimVecDigraph`, `nimVecSuccIso`, `nimVecDigraph_grundy`, `nimDigraph`, `nimDigraph_grundy`,
    `nimDigraph_isPPosition_iff`, `nimDigraph_isNPosition_iff`, `nimDigraph_adj_312_112`,
    `nimDigraph_grundy_312`, `nimDigraph_isPPosition_312`, `nimDigraph_grundy_112`,
    `nimDigraph_isNPosition_112`, `ncard_outNeighborSet_nim312`.
  - Section 2 (`sec:cgh`, CGH classification) and Section 4 (Figure 3, `1-Nim` and `Nim`):
    `nimDigraph_conwayPair`, `nimDigraph_isForced`, `nimDigraph_isMiserable`,
    `nimDigraph_not_isPet`, `nimDigraph_isTame`, `nimLenOneIso`, `nimLenDigraph_one_isForced`,
    `nimLenDigraph_one_isMiserable`, `nimLenDigraph_one_isPet`, `nimLenDigraph_one_isTame`.

## Formalization Notes

None for the Nim definitions, Section 2 examples, and CGH properties of `Nim` and `1-Nim`
formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_03390

open Function

/-! ### 1. Fixed-length Nim digraph `nimVecDigraph` and `cartSum` induction -/

section NimVec

/-- The `k`-heap Nim digraph on `Fin k → ℕ`: a legal move reduces a single coordinate strictly
while leaving all other coordinates unchanged. -/
def nimVecDigraph (k : ℕ) : Digraph (Fin k → ℕ) where
  Adj p q := ∃ i : Fin k, q i < p i ∧ ∀ j ≠ i, q j = p j

/-- Definitional unfolding of `nimVecDigraph`. -/
lemma nimVecDigraph_def (k : ℕ) :
    nimVecDigraph k = ⟨fun p q ↦ ∃ i : Fin k, q i < p i ∧ ∀ j ≠ i, q j = p j⟩ := rfl

/-- Adjacency characterization for `nimVecDigraph`. -/
@[simp, grind =]
theorem nimVecDigraph_adj_iff {k : ℕ} {p q : Fin k → ℕ} :
    (nimVecDigraph k).Adj p q ↔ ∃ i : Fin k, q i < p i ∧ ∀ j ≠ i, q j = p j := .rfl

/-- Every move in `nimVecDigraph k` strictly decreases the total heap sum. -/
theorem nimVecDigraph_sum_lt_of_adj {k : ℕ} {p q : Fin k → ℕ}
    (hadj : (nimVecDigraph k).Adj p q) : ∑ i : Fin k, q i < ∑ i : Fin k, p i := by
  obtain ⟨i, hlt, heq⟩ := hadj
  exact Finset.sum_lt_sum (fun j _ ↦ by
    by_cases hj : j = i
    · subst hj; exact hlt.le
    · exact (heq j hj).le) ⟨i, Finset.mem_univ i, hlt⟩

/-- Reverse adjacency of `nimVecDigraph k` is well-founded. -/
theorem nimVecDigraph_wellFounded_flip (k : ℕ) : WellFounded (flip (nimVecDigraph k).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p ↦ ∑ i : Fin k, p i)
    nimVecDigraph_sum_lt_of_adj

/-- `nimVecDigraph k` is out-locally finite. -/
theorem nimVecDigraph_isOutLocallyFinite (k : ℕ) : (nimVecDigraph k).IsOutLocallyFinite := by
  intro p
  classical
  let S : Finset (Fin k → ℕ) :=
    Finset.univ.biUnion fun i : Fin k ↦ (Finset.range (p i)).image (Function.update p i)
  refine S.finite_toSet.subset fun q hq ↦ ?_
  obtain ⟨i, hlt, heq⟩ := hq
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨q i, Finset.mem_range.mpr hlt, ?_⟩⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, heq j hj]

/-- A position `p : Fin k → ℕ` is a sink in `nimVecDigraph k` if and only if all heaps are `0`. -/
@[simp]
theorem nimVecDigraph_isSink_iff {k : ℕ} {p : Fin k → ℕ} :
    (nimVecDigraph k).IsSink p ↔ ∀ i : Fin k, p i = 0 := by
  constructor
  · intro hsink i
    by_contra hne
    have hpos : 0 < p i := Nat.pos_of_ne_zero hne
    have hadj : (nimVecDigraph k).Adj p (Function.update p i 0) :=
      ⟨i, by simpa using hpos, fun j hj ↦ by simp [hj]⟩
    exact hsink _ hadj
  · intro h0 q hq
    obtain ⟨i, hlt, _⟩ := hq
    rw [h0 i] at hlt
    exact Nat.not_lt_zero _ hlt

/-- Every position in `nimVecDigraph 0` is a terminal sink. -/
theorem nimVecDigraph_zero_isSink (p : Fin 0 → ℕ) : (nimVecDigraph 0).IsSink p :=
  nimVecDigraph_isSink_iff.mpr fun i ↦ Fin.elim0 i

/-- Every position in `nimVecDigraph 0` has Grundy value `0`. -/
theorem nimVecDigraph_zero_grundy (p : Fin 0 → ℕ) :
    (nimVecDigraph 0).grundy (nimVecDigraph_wellFounded_flip 0)
      (nimVecDigraph_isOutLocallyFinite 0) p = 0 :=
  Digraph.grundy_eq_zero_of_isSink (nimVecDigraph_zero_isSink p)

/-- Every position in `nimVecDigraph 0` has misère Grundy value `1`. -/
theorem nimVecDigraph_zero_misereGrundy (p : Fin 0 → ℕ) :
    (nimVecDigraph 0).misereGrundy (nimVecDigraph_wellFounded_flip 0)
      (nimVecDigraph_isOutLocallyFinite 0) p = 1 :=
  Digraph.misereGrundy_eq_one_of_isSink (nimVecDigraph_zero_isSink p)

/-- Every position in `nimVecDigraph 0` has Conway pair `(0, 1)`. -/
theorem nimVecDigraph_zero_conwayPair (p : Fin 0 → ℕ) :
    (nimVecDigraph 0).conwayPair (nimVecDigraph_wellFounded_flip 0)
      (nimVecDigraph_isOutLocallyFinite 0) p = (0, 1) :=
  Digraph.conwayPair_eq_of_isSink (nimVecDigraph_zero_isSink p)

/-- Explicit digraph isomorphism between `nimVecDigraph (k + 1)` and the disjunctive sum
`Digraph.nimHeap.cartSum (nimVecDigraph k)`. -/
def nimVecSuccIso (k : ℕ) :
    (nimVecDigraph (k + 1)).Iso (Digraph.nimHeap.cartSum (nimVecDigraph k)) where
  toFun p := (p 0, Fin.tail p)
  invFun x := Fin.cons x.1 x.2
  left_inv p := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv x := Prod.ext rfl (funext fun _ ↦ rfl)
  map_rel_iff' {p q} := by
    change (Digraph.nimHeap.cartSum (nimVecDigraph k)).Adj (p 0, Fin.tail p) (q 0, Fin.tail q) ↔
      (nimVecDigraph k.succ).Adj p q
    simp only [Digraph.cartSum_adj_iff, Digraph.nimHeap_adj_iff, nimVecDigraph_adj_iff]
    constructor
    · rintro (⟨h0, htail⟩ | ⟨h0, i, hi, hrest⟩)
      · refine ⟨0, h0, fun j hj ↦ ?_⟩
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        exact (congrFun htail j').symm
      · refine ⟨i.succ, hi, fun j hj ↦ ?_⟩
        refine Fin.cases (fun _ ↦ h0.symm)
          (fun j' hj' ↦ hrest j' (fun h ↦ hj' (congrArg Fin.succ h))) j hj
    · rintro ⟨i, hi, hrest⟩
      refine Fin.cases
        (fun hi hrest ↦ .inl ⟨hi, funext fun j ↦ (hrest j.succ (Fin.succ_ne_zero j)).symm⟩)
        (fun i' hi hrest ↦ .inr ⟨(hrest 0 (Fin.succ_ne_zero i').symm).symm, i', hi,
          fun j hj ↦ hrest j.succ (fun h ↦ hj (Fin.succ_inj.mp h))⟩) i hi hrest

/-- Sprague–Grundy theorem for `nimVecDigraph k`: the Grundy value of `p : Fin k → ℕ` equals
the bitwise XOR-fold of its coordinates. -/
theorem nimVecDigraph_grundy (k : ℕ) (p : Fin k → ℕ) :
    (nimVecDigraph k).grundy (nimVecDigraph_wellFounded_flip k)
      (nimVecDigraph_isOutLocallyFinite k) p = (List.ofFn p).foldr (· ^^^ ·) 0 := by
  induction k with
  | zero =>
    rw [nimVecDigraph_zero_grundy p, List.ofFn_zero, List.foldr_nil]
  | succ k ih =>
    have hwfSum := Digraph.cartSum_wellFounded_flip Digraph.nimHeap_wellFounded_flip
      (nimVecDigraph_wellFounded_flip k)
    have hfinSum := Digraph.nimHeap_isOutLocallyFinite.cartSum (nimVecDigraph_isOutLocallyFinite k)
    have hiso := (nimVecSuccIso k).grundy_eq
      (nimVecDigraph_wellFounded_flip (k + 1)) (nimVecDigraph_isOutLocallyFinite (k + 1))
      hwfSum hfinSum p
    have hcart : (Digraph.nimHeap.cartSum (nimVecDigraph k)).grundy hwfSum hfinSum
        (nimVecSuccIso k p) =
        Digraph.nimHeap.grundy Digraph.nimHeap_wellFounded_flip
          Digraph.nimHeap_isOutLocallyFinite (p 0) ^^^
          (nimVecDigraph k).grundy (nimVecDigraph_wellFounded_flip k)
            (nimVecDigraph_isOutLocallyFinite k) (Fin.tail p) :=
      Digraph.grundy_cartSum (p 0) (Fin.tail p)
    rw [← hiso, hcart, Digraph.grundy_nimHeap, ih (Fin.tail p), List.ofFn_succ, List.foldr_cons]
    rfl

end NimVec

/-! ### 2. Variable-length finite Nim digraph `nimDigraph` -/

section NimList

/-- The variable-length finite Nim digraph on `List ℕ`: a move from `p` reduces a single
entry `p[i]` to some `c < p[i]`, preserving list length. -/
def nimDigraph : Digraph (List ℕ) where
  Adj p q := ∃ (i : Fin p.length) (c : ℕ), c < p[i] ∧ q = p.set i c

/-- Definitional unfolding of `nimDigraph`. -/
lemma nimDigraph_def :
    nimDigraph = ⟨fun p q ↦ ∃ (i : Fin p.length) (c : ℕ), c < p[i] ∧ q = p.set i c⟩ := rfl

/-- Adjacency characterization for `nimDigraph`. -/
@[simp, grind =]
theorem nimDigraph_adj_iff {p q : List ℕ} :
    nimDigraph.Adj p q ↔ ∃ (i : Fin p.length) (c : ℕ), c < p[i] ∧ q = p.set i c := .rfl

/-- Every move in `nimDigraph` preserves list length. -/
theorem nimDigraph_length_eq_of_adj {p q : List ℕ} (hadj : nimDigraph.Adj p q) :
    q.length = p.length := by
  obtain ⟨i, c, _, rfl⟩ := hadj
  exact List.length_set

/-- Helper: setting an entry of a list strictly below its value strictly decreases `List.sum`. -/
private lemma list_sum_set_lt {p : List ℕ} {i : ℕ} (hi : i < p.length) {c : ℕ}
    (hc : c < p[i]) : (p.set i c).sum < p.sum := by
  induction p generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.sum_cons]
      simp only [List.getElem_cons_zero] at hc
      omega
    | succ i' =>
      simp only [List.set_cons_succ, List.sum_cons]
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getElem_cons_succ] at hc
      have hlt := ih hi hc
      omega

/-- Every move in `nimDigraph` strictly decreases `List.sum`. -/
theorem nimDigraph_sum_lt_of_adj {p q : List ℕ} (hadj : nimDigraph.Adj p q) :
    q.sum < p.sum := by
  obtain ⟨i, c, hc, rfl⟩ := hadj
  exact list_sum_set_lt i.isLt hc

/-- Reverse adjacency of `nimDigraph` is well-founded. -/
theorem nimDigraph_wellFounded_flip : WellFounded (flip nimDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := List.sum) nimDigraph_sum_lt_of_adj

/-- `nimDigraph` is out-locally finite. -/
theorem nimDigraph_isOutLocallyFinite : nimDigraph.IsOutLocallyFinite := by
  intro p
  classical
  let S : Finset (List ℕ) :=
    Finset.univ.biUnion fun i : Fin p.length ↦ (Finset.range p[i]).image fun c ↦ p.set i c
  refine S.finite_toSet.subset fun q hq ↦ ?_
  obtain ⟨i, c, hc, rfl⟩ := hq
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩⟩

/-- A list `p : List ℕ` is a terminal sink in `nimDigraph` if and only if every entry is `0`. -/
@[simp]
theorem nimDigraph_isSink_iff {p : List ℕ} : nimDigraph.IsSink p ↔ ∀ x ∈ p, x = 0 := by
  constructor
  · intro hsink x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_contra hne
    have hpos : 0 < p[i] := Nat.pos_of_ne_zero hne
    exact hsink (p.set i 0) ⟨⟨i, hi⟩, 0, hpos, rfl⟩
  · intro h0 q hq
    obtain ⟨i, c, hc, _⟩ := hq
    have hi : p[i.1] = 0 := h0 _ (List.getElem_mem i.isLt)
    exact absurd hc (hi ▸ Nat.not_lt_zero c)

/-- The empty list `[]` is a sink in `nimDigraph`. -/
theorem nimDigraph_isSink_nil : nimDigraph.IsSink [] :=
  nimDigraph_isSink_iff.mpr fun _ hx ↦ (List.not_mem_nil hx).elim

/-- The empty list `[]` has Grundy value `0` in `nimDigraph`. -/
theorem nimDigraph_grundy_nil :
    nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite [] = 0 :=
  Digraph.grundy_eq_zero_of_isSink nimDigraph_isSink_nil

/-- The empty list `[]` has misère Grundy value `1` in `nimDigraph`. -/
theorem nimDigraph_misereGrundy_nil :
    nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite [] = 1 :=
  Digraph.misereGrundy_eq_one_of_isSink nimDigraph_isSink_nil

/-- The empty list `[]` has Conway pair `(0, 1)` in `nimDigraph`. -/
theorem nimDigraph_conwayPair_nil :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite [] = (0, 1) :=
  Digraph.conwayPair_eq_of_isSink nimDigraph_isSink_nil

/-- The set of `List ℕ` positions of fixed length `k`. -/
def nimLenSet (k : ℕ) : Set (List ℕ) := {p | p.length = k}

/-- Definitional unfolding of `nimLenSet`. -/
lemma nimLenSet_def (k : ℕ) : nimLenSet k = {p | p.length = k} := rfl

/-- Membership characterization for `nimLenSet`. -/
@[simp, grind =]
theorem mem_nimLenSet_iff {k : ℕ} {p : List ℕ} : p ∈ nimLenSet k ↔ p.length = k := .rfl

/-- `nimLenSet k` is forward-closed under `nimDigraph`. -/
theorem nimLenSet_forwardClosed {k : ℕ} {p q : List ℕ} (hp : p ∈ nimLenSet k)
    (hadj : nimDigraph.Adj p q) : q ∈ nimLenSet k :=
  (nimDigraph_length_eq_of_adj hadj).trans hp

/-- The length-`k` component of `nimDigraph`. -/
def nimLenDigraph (k : ℕ) : Digraph (nimLenSet k) := nimDigraph.induce (nimLenSet k)

/-- Definitional unfolding of `nimLenDigraph`. -/
lemma nimLenDigraph_def (k : ℕ) : nimLenDigraph k = nimDigraph.induce (nimLenSet k) := rfl

/-- Reverse adjacency of `nimLenDigraph k` is well-founded. -/
theorem nimLenDigraph_wellFounded_flip (k : ℕ) : WellFounded (flip (nimLenDigraph k).Adj) :=
  Subrelation.wf (r := InvImage (flip nimDigraph.Adj) Subtype.val)
    (fun {_ _} h ↦ Digraph.induce_adj.mp h)
    (InvImage.wf Subtype.val nimDigraph_wellFounded_flip)

/-- `nimLenDigraph k` is out-locally finite. -/
theorem nimLenDigraph_isOutLocallyFinite (k : ℕ) : (nimLenDigraph k).IsOutLocallyFinite :=
  nimDigraph_isOutLocallyFinite.induce (nimLenSet k)

/-- Explicit digraph isomorphism between `nimVecDigraph k` and `nimLenDigraph k`. -/
def nimVecIsoLen (k : ℕ) : (nimVecDigraph k).Iso (nimLenDigraph k) where
  toFun p := ⟨List.ofFn p, List.length_ofFn⟩
  invFun x := fun i ↦ x.1[i.1]'(x.2.symm ▸ i.isLt)
  left_inv p := by
    ext i
    simp
  right_inv x := Subtype.ext <| List.ext_getElem (by simpa using x.2.symm) fun i hi₁ hi₂ ↦ by simp
  map_rel_iff' {p q} := by
    change (nimLenDigraph k).Adj ⟨List.ofFn p, List.length_ofFn⟩ ⟨List.ofFn q, List.length_ofFn⟩ ↔
      (nimVecDigraph k).Adj p q
    simp only [nimLenDigraph_def, Digraph.induce_adj, nimDigraph_adj_iff, nimVecDigraph_adj_iff]
    constructor
    · rintro ⟨i, c, hc, heq⟩
      have hi : i.1 < k := by simpa using i.isLt
      let i' : Fin k := ⟨i.1, hi⟩
      refine ⟨i', ?_, fun j hj ↦ ?_⟩
      · have hget := congrArg (fun l : List ℕ ↦ l[i.1]?) heq
        have h1 : (List.ofFn q)[i.1]? = some (q i') :=
          (List.getElem?_ofFn).trans (dite_eq_left hi)
        have h2 : ((List.ofFn p).set i.1 c)[i.1]? = some c :=
          List.getElem?_set_self i.isLt
        rw [h1, h2, Option.some.injEq] at hget
        rw [← hget] at hc
        simpa [i'] using hc
      · have hget := congrArg (fun l : List ℕ ↦ l[j.1]?) heq
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        have h1 : (List.ofFn q)[j.1]? = some (q j) := by simp
        have h2 : ((List.ofFn p).set i.1 c)[j.1]? = some (p j) := by
          rw [List.getElem?_set_ne hne]
          simp
        rw [h1, h2, Option.some.injEq] at hget
        exact hget
    · rintro ⟨i, hi, hrest⟩
      refine ⟨⟨i.1, by simp⟩, q i, by simpa using hi, ?_⟩
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      by_cases hji : j = i.1
      · subst hji; simp
      · simp only [List.getElem_ofFn, List.getElem_set_ne (Ne.symm hji)]
        exact hrest ⟨j, by simpa using hj₁⟩ (fun h ↦ hji (congrArg Fin.val h))

/-- Sprague–Grundy theorem for `nimDigraph`: the Grundy value of `p : List ℕ` equals the bitwise
XOR-fold `p.foldr (· ^^^ ·) 0`. -/
@[simp]
theorem nimDigraph_grundy (p : List ℕ) :
    nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p =
      p.foldr (· ^^^ ·) 0 := by
  let k := p.length
  let x : nimLenSet k := ⟨p, rfl⟩
  let v : Fin k → ℕ := fun i ↦ p[i.1]
  have hx : nimVecIsoLen k v = x :=
    Subtype.ext <| List.ext_getElem (by simp [nimVecIsoLen, k]; rfl) fun i hi₁ hi₂ ↦ by
      simp [nimVecIsoLen, v]; rfl
  have hind := Digraph.Induce.grundy_eq nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
    (S := nimLenSet k) (fun _ _ ↦ nimLenSet_forwardClosed)
    (nimLenDigraph_wellFounded_flip k) (nimLenDigraph_isOutLocallyFinite k) x
  have hiso := (nimVecIsoLen k).grundy_eq
    (nimVecDigraph_wellFounded_flip k) (nimVecDigraph_isOutLocallyFinite k)
    (nimLenDigraph_wellFounded_flip k) (nimLenDigraph_isOutLocallyFinite k) v
  rw [hx] at hiso
  change (nimLenDigraph k).grundy _ _ x = _ at hind
  rw [← hind, hiso, nimVecDigraph_grundy]
  congr 1
  refine List.ext_getElem (by simp [k]) fun i hi₁ hi₂ ↦ ?_
  simp [v]

/-- A position `p : List ℕ` is a P-position in `nimDigraph` if and only if its XOR-fold is `0`. -/
theorem nimDigraph_isPPosition_iff (p : List ℕ) :
    nimDigraph.IsPPosition nimDigraph_wellFounded_flip p ↔ p.foldr (· ^^^ ·) 0 = 0 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition (hfin := nimDigraph_isOutLocallyFinite),
    nimDigraph_grundy]

/-- A position `p : List ℕ` is an N-position in `nimDigraph` if and only if its XOR-fold is
nonzero. -/
theorem nimDigraph_isNPosition_iff (p : List ℕ) :
    nimDigraph.IsNPosition nimDigraph_wellFounded_flip p ↔ p.foldr (· ^^^ ·) 0 ≠ 0 := by
  rw [← Digraph.grundy_ne_zero_iff_isNPosition (hfin := nimDigraph_isOutLocallyFinite),
    nimDigraph_grundy]

end NimList

/-! ### 3. Bouton's Misère Nim theorem and Conway pairs -/

section MisereNim

/-- Predicate asserting that every heap in `p : List ℕ` has size at most `1`. -/
def nimAllLeOne (p : List ℕ) : Prop := ∀ x ∈ p, x ≤ 1

/-- Definitional unfolding of `nimAllLeOne`. -/
lemma nimAllLeOne_def (p : List ℕ) : nimAllLeOne p = (∀ x ∈ p, x ≤ 1) := rfl

/-- Characterization of `nimAllLeOne`. -/
@[simp, grind =]
theorem nimAllLeOne_iff {p : List ℕ} : nimAllLeOne p ↔ ∀ x ∈ p, x ≤ 1 := .rfl

/-- Helper: when every entry of `p` is `0` or `1`, its XOR-fold equals `p.count 1 % 2`. -/
theorem foldr_xor_eq_count_one_mod_two {p : List ℕ} (hp : nimAllLeOne p) :
    p.foldr (· ^^^ ·) 0 = p.count 1 % 2 := by
  induction p with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ 1 := hp a List.mem_cons_self
    have ht : nimAllLeOne t := fun x hx ↦ hp x (List.mem_cons_of_mem a hx)
    rw [List.foldr_cons, ih ht]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · simp
    · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (t.count 1) with h0 | h1
      · rw [h0, Nat.add_mod, h0]; decide
      · rw [h1, Nat.add_mod, h1]; decide

private lemma list_count_set_zero_of_one {p : List ℕ} {idx : ℕ} (hidx : idx < p.length)
    (hpi : p[idx] = 1) : (p.set idx 0).count 1 + 1 = p.count 1 := by
  induction p generalizing idx with
  | nil => exact absurd hidx (Nat.not_lt_zero idx)
  | cons a t ih =>
    cases idx with
    | zero =>
      change a = 1 at hpi
      subst hpi
      simp
    | succ idx' =>
      have hidx' : idx' < t.length := Nat.succ_lt_succ_iff.mp hidx
      have hrec := ih hidx' (by simpa using hpi)
      simp only [List.set_cons_succ, List.count_cons]
      split_ifs <;> omega

private lemma list_count_set_zero_of_ge_two {p : List ℕ} {idx : ℕ} (hidx : idx < p.length)
    (hpi : 2 ≤ p[idx]) : (p.set idx 0).count 1 = p.count 1 := by
  induction p generalizing idx with
  | nil => exact absurd hidx (Nat.not_lt_zero idx)
  | cons a t ih =>
    cases idx with
    | zero =>
      change 2 ≤ a at hpi
      have ha1 : (a == 1) = false := beq_false_of_ne (by omega)
      simp [List.count_cons, ha1]
    | succ idx' =>
      have hidx' : idx' < t.length := Nat.succ_lt_succ_iff.mp hidx
      have hrec := ih hidx' (by simpa using hpi)
      simp only [List.set_cons_succ, List.count_cons]
      split_ifs <;> omega

private lemma list_count_set_one_of_ge_two {p : List ℕ} {idx : ℕ} (hidx : idx < p.length)
    (hpi : 2 ≤ p[idx]) : (p.set idx 1).count 1 = p.count 1 + 1 := by
  induction p generalizing idx with
  | nil => exact absurd hidx (Nat.not_lt_zero idx)
  | cons a t ih =>
    cases idx with
    | zero =>
      change 2 ≤ a at hpi
      have ha1 : (a == 1) = false := beq_false_of_ne (by omega)
      simp [List.count_cons, ha1]
    | succ idx' =>
      have hidx' : idx' < t.length := Nat.succ_lt_succ_iff.mp hidx
      have hrec := ih hidx' (by simpa using hpi)
      simp only [List.set_cons_succ, List.count_cons]
      split_ifs <;> omega

private lemma nimAllLeOne_of_adj {p q : List ℕ} (hp : nimAllLeOne p)
    (hadj : nimDigraph.Adj p q) : nimAllLeOne q ∧ q.count 1 + 1 = p.count 1 := by
  obtain ⟨i, c, hc, rfl⟩ := hadj
  have hpi : p[i] ≤ 1 := hp _ (List.getElem_mem i.isLt)
  have hpi1 : p[i] = 1 := by omega
  have hc0 : c = 0 := by omega
  subst hc0
  refine ⟨fun x hx ↦ ?_, list_count_set_zero_of_one i.isLt hpi1⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_set] at hj
  by_cases hji : j = i.1
  · subst hji; simp
  · rw [List.getElem_set_ne (Ne.symm hji)]
    exact hp _ (List.getElem_mem hj)

/-- For any Nim position `p` with all heaps at most `1`, the misère Grundy value is `1` when
`p.count 1` is even and `0` when `p.count 1` is odd. -/
theorem nimDigraph_misereGrundy_of_all_le_one {p : List ℕ} (hp : nimAllLeOne p) :
    nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p =
      if p.count 1 % 2 = 0 then 1 else 0 := by
  induction p using nimDigraph_wellFounded_flip.induction with
  | h p ih =>
    by_cases hsink : nimDigraph.IsSink p
    · have hc0 : p.count 1 = 0 := List.count_eq_zero.mpr fun hmem ↦ by
        have := nimDigraph_isSink_iff.mp hsink 1 hmem
        omega
      rw [Digraph.misereGrundy_eq_one_of_isSink hsink, hc0]
      simp
    · refine (Digraph.misereGrundy_eq_iff hsink).mpr ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨hqle, hcnt⟩ := nimAllLeOne_of_adj hp hq
        rw [ih q hq hqle]
        split_ifs <;> omega
      · obtain ⟨q, hq⟩ : ∃ q, nimDigraph.Adj p q := by
          by_contra hnone
          exact hsink fun q hqp ↦ hnone ⟨q, hqp⟩
        obtain ⟨hqle, hcnt⟩ := nimAllLeOne_of_adj hp hq
        have hlt : b = 0 := by split_ifs at hb <;> omega
        subst hlt
        refine ⟨q, hq, ?_⟩
        rw [ih q hq hqle]
        split_ifs at hb ⊢ <;> omega

/-- For any Nim position `p` with all heaps at most `1`, the Conway pair is `(0, 1)` if `p.count 1`
is even and `(1, 0)` if `p.count 1` is odd. -/
theorem nimDigraph_conwayPair_of_all_le_one {p : List ℕ} (hp : nimAllLeOne p) :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p =
      if p.count 1 % 2 = 0 then (0, 1) else (1, 0) := by
  rw [Digraph.conwayPair_def, nimDigraph_grundy, foldr_xor_eq_count_one_mod_two hp,
    nimDigraph_misereGrundy_of_all_le_one hp]
  rcases Nat.mod_two_eq_zero_or_one (p.count 1) with h | h <;> simp [h]

private lemma nimDigraph_misere_normal_option_pair {p : List ℕ} (hp : ∃ x ∈ p, 2 ≤ x)
    {i : Fin p.length} {c : ℕ} (hc : c < p[i]) (hqle : nimAllLeOne (p.set i c)) :
    (∃ q₀, nimDigraph.Adj p q₀ ∧
      nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite q₀ =
        nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
          (p.set i c)) ∧
    (∃ q₁, nimDigraph.Adj p q₁ ∧
      nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite q₁ =
        nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
          (p.set i c)) := by
  have hrest : ∀ j : Fin p.length, j ≠ i → p[j] ≤ 1 := by
    intro j hji
    have hjlt : j.1 < (p.set i c).length := by rw [List.length_set]; exact j.isLt
    have hjmem : (p.set i c)[j.1]'hjlt ∈ p.set i c := List.getElem_mem hjlt
    have hjne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    have hle := hqle _ hjmem
    rwa [List.getElem_set_ne (Ne.symm hjne)] at hle
  have hpi2 : 2 ≤ p[i] := by
    obtain ⟨x, hx, hx2⟩ := hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hji : j = i.1
    · subst hji; exact hx2
    · exfalso
      have hle := hrest ⟨j, hj⟩ (fun h ↦ hji (congrArg Fin.val h))
      change p[j] ≤ 1 at hle
      omega
  let q₀ := p.set i 0
  let q₁ := p.set i 1
  have hq₀_adj : nimDigraph.Adj p q₀ := ⟨i, 0, by omega, rfl⟩
  have hq₁_adj : nimDigraph.Adj p q₁ := ⟨i, 1, by omega, rfl⟩
  have hq₀_le : nimAllLeOne q₀ := fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_set] at hj
    by_cases hji : j = i.1
    · subst hji
      change (p.set i.1 0)[i.1] ≤ 1
      rw [List.getElem_set_self]
      omega
    · change (p.set i.1 0)[j] ≤ 1
      rw [List.getElem_set_ne (Ne.symm hji)]
      exact hrest ⟨j, hj⟩ (fun h ↦ hji (congrArg Fin.val h))
  have hq₁_le : nimAllLeOne q₁ := fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_set] at hj
    by_cases hji : j = i.1
    · subst hji
      change (p.set i.1 1)[i.1] ≤ 1
      rw [List.getElem_set_self]
    · change (p.set i.1 1)[j] ≤ 1
      rw [List.getElem_set_ne (Ne.symm hji)]
      exact hrest ⟨j, hj⟩ (fun h ↦ hji (congrArg Fin.val h))
  have hc01 : c = 0 ∨ c = 1 := by
    have hilt : i.1 < (p.set i c).length := by rw [List.length_set]; exact i.isLt
    have hcmem : (p.set i c)[i.1]'hilt ∈ p.set i c := List.getElem_mem hilt
    have hle := hqle _ hcmem
    rw [List.getElem_set_self] at hle
    omega
  have hcnt0 : q₀.count 1 = p.count 1 := list_count_set_zero_of_ge_two i.isLt hpi2
  have hcnt1 : q₁.count 1 = p.count 1 + 1 := list_count_set_one_of_ge_two i.isLt hpi2
  rcases hc01 with rfl | rfl
  · refine ⟨⟨q₁, hq₁_adj, ?_⟩, ⟨q₁, hq₁_adj, ?_⟩⟩
    · change nimDigraph.grundy _ _ q₁ = nimDigraph.misereGrundy _ _ q₀
      rw [nimDigraph_grundy, foldr_xor_eq_count_one_mod_two hq₁_le, hcnt1,
        nimDigraph_misereGrundy_of_all_le_one hq₀_le, hcnt0]
      rcases Nat.mod_two_eq_zero_or_one (p.count 1) with h | h
      · rw [h, ite_eq_left rfl]; simp [Nat.add_mod, h]
      · rw [h, ite_eq_right one_ne_zero]; simp [Nat.add_mod, h]
    · change nimDigraph.misereGrundy _ _ q₁ = nimDigraph.grundy _ _ q₀
      rw [nimDigraph_grundy, foldr_xor_eq_count_one_mod_two hq₀_le, hcnt0,
        nimDigraph_misereGrundy_of_all_le_one hq₁_le, hcnt1]
      rcases Nat.mod_two_eq_zero_or_one (p.count 1) with h | h
      · have hmod : (p.count 1 + 1) % 2 ≠ 0 := by omega
        rw [h, ite_eq_right hmod]
      · have hmod : (p.count 1 + 1) % 2 = 0 := by omega
        rw [h, ite_eq_left hmod]
  · refine ⟨⟨q₀, hq₀_adj, ?_⟩, ⟨q₀, hq₀_adj, ?_⟩⟩
    · change nimDigraph.grundy _ _ q₀ = nimDigraph.misereGrundy _ _ q₁
      rw [nimDigraph_grundy, foldr_xor_eq_count_one_mod_two hq₀_le, hcnt0,
        nimDigraph_misereGrundy_of_all_le_one hq₁_le, hcnt1]
      rcases Nat.mod_two_eq_zero_or_one (p.count 1) with h | h
      · have hmod : (p.count 1 + 1) % 2 ≠ 0 := by omega
        rw [h, ite_eq_right hmod]
      · have hmod : (p.count 1 + 1) % 2 = 0 := by omega
        rw [h, ite_eq_left hmod]
    · change nimDigraph.misereGrundy _ _ q₀ = nimDigraph.grundy _ _ q₁
      rw [nimDigraph_grundy, foldr_xor_eq_count_one_mod_two hq₁_le, hcnt1,
        nimDigraph_misereGrundy_of_all_le_one hq₀_le, hcnt0]
      rcases Nat.mod_two_eq_zero_or_one (p.count 1) with h | h
      · rw [h, ite_eq_left rfl]; simp [Nat.add_mod, h]
      · rw [h, ite_eq_right one_ne_zero]; simp [Nat.add_mod, h]

/-- Bouton's Misère Nim theorem: if `p` has at least one heap of size at least `2`, then its
misère Grundy value equals its normal Grundy value. -/
theorem nimDigraph_misereGrundy_of_exists_two_le {p : List ℕ} (hp : ∃ x ∈ p, 2 ≤ x) :
    nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p =
      nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p := by
  induction p using nimDigraph_wellFounded_flip.induction with
  | h p ih =>
    have hnsink : ¬ nimDigraph.IsSink p := by
      intro hsink
      obtain ⟨x, hx, hx2⟩ := hp
      have := nimDigraph_isSink_iff.mp hsink x hx
      omega
    have hset :
        nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite ''
            nimDigraph.outNeighborSet p =
          nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite ''
            nimDigraph.outNeighborSet p := by
      ext m
      simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff]
      constructor
      · rintro ⟨q, hqp, rfl⟩
        by_cases hq2 : ∃ y ∈ q, 2 ≤ y
        · exact ⟨q, hqp, (ih q hqp hq2).symm⟩
        · have hqle : nimAllLeOne q := fun y hy ↦ by
            by_contra hy1
            exact hq2 ⟨y, hy, by omega⟩
          obtain ⟨i, c, hc, rfl⟩ := hqp
          obtain ⟨⟨q', hq', hmq'⟩, _⟩ := nimDigraph_misere_normal_option_pair hp hc hqle
          exact ⟨q', hq', hmq'⟩
      · rintro ⟨q, hqp, rfl⟩
        by_cases hq2 : ∃ y ∈ q, 2 ≤ y
        · exact ⟨q, hqp, ih q hqp hq2⟩
        · have hqle : nimAllLeOne q := fun y hy ↦ by
            by_contra hy1
            exact hq2 ⟨y, hy, by omega⟩
          obtain ⟨i, c, hc, rfl⟩ := hqp
          obtain ⟨_, ⟨q', hq', hmq'⟩⟩ := nimDigraph_misere_normal_option_pair hp hc hqle
          exact ⟨q', hq', hmq'⟩
    rw [Digraph.misereGrundy_eq_mex_of_not_isSink hnsink, Digraph.grundy_def]
    exact Nat.mex_congr hset

/-- For any Nim position `p` with at least one heap of size at least `2`, its Conway pair is
`(g, g)` where `g = p.foldr (· ^^^ ·) 0`. -/
theorem nimDigraph_conwayPair_of_exists_two_le {p : List ℕ} (hp : ∃ x ∈ p, 2 ≤ x) :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p =
      (p.foldr (· ^^^ ·) 0, p.foldr (· ^^^ ·) 0) := by
  rw [Digraph.conwayPair_def, nimDigraph_misereGrundy_of_exists_two_le hp, nimDigraph_grundy]

/-- Unified formula for the Conway pair of any position `p : List ℕ` in `nimDigraph`. -/
theorem nimDigraph_conwayPair (p : List ℕ) :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p =
      if ∃ x ∈ p, 2 ≤ x then (p.foldr (· ^^^ ·) 0, p.foldr (· ^^^ ·) 0)
      else if p.count 1 % 2 = 0 then (0, 1) else (1, 0) := by
  by_cases hp : ∃ x ∈ p, 2 ≤ x
  · rw [ite_eq_left hp, nimDigraph_conwayPair_of_exists_two_le hp]
  · rw [ite_eq_right hp]
    have hle : nimAllLeOne p := fun x hx ↦ by
      by_contra hlt
      exact hp ⟨x, hx, by omega⟩
    exact nimDigraph_conwayPair_of_all_le_one hle

/-- Bouton's Misère Nim P-position criterion for `nimDigraph`: `p` is a misère P-position if and
only if either all heaps are at most `1` and `p.count 1` is odd, or some heap is at least `2` and
the XOR-fold of `p` is `0`. -/
theorem nimDigraph_isMiserePPosition_iff (p : List ℕ) :
    nimDigraph.IsMiserePPosition nimDigraph_wellFounded_flip p ↔
      (nimAllLeOne p ∧ p.count 1 % 2 = 1) ∨
        ((∃ x ∈ p, 2 ≤ x) ∧ p.foldr (· ^^^ ·) 0 = 0) := by
  rw [← Digraph.misereGrundy_eq_zero_iff_isMiserePPosition
    (hfin := nimDigraph_isOutLocallyFinite)]
  by_cases hp : ∃ x ∈ p, 2 ≤ x
  · have hnle : ¬ nimAllLeOne p := by
      intro h
      obtain ⟨x, hx, hx2⟩ := hp
      have := h x hx
      omega
    rw [nimDigraph_misereGrundy_of_exists_two_le hp, nimDigraph_grundy]
    constructor
    · intro hz; exact .inr ⟨hp, hz⟩
    · rintro (⟨hle, _⟩ | ⟨_, hz⟩)
      · exact (hnle hle).elim
      · exact hz
  · have hle : nimAllLeOne p := fun x hx ↦ by
      by_contra hlt
      exact hp ⟨x, hx, by omega⟩
    rw [nimDigraph_misereGrundy_of_all_le_one hle]
    simp only [hp, hle, true_and, false_and, or_false]
    split_ifs with h
    · simp [h]
    · simp [show p.count 1 % 2 = 1 by omega]

end MisereNim

/-! ### 4. CGH classification of `nimDigraph` and `1-Nim`, and Section 2 examples -/

section CGHAndExamples

/-- The variable-length finite Nim digraph `nimDigraph` is forced. -/
theorem nimDigraph_isForced :
    nimDigraph.IsForced nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite := by
  intro p q hpq
  have hnot_two : ∀ {r : List ℕ},
      nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite r = (0, 1) ∨
      nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite r = (1, 0) →
      nimAllLeOne r := by
    intro r hr x hx
    by_contra hgt
    rw [nimDigraph_conwayPair_of_exists_two_le ⟨x, hx, by omega⟩] at hr
    rcases hr with h | h
    · have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      omega
    · have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      omega
  constructor
  · intro hp01
    have hple := hnot_two (.inl hp01)
    rw [nimDigraph_conwayPair_of_all_le_one hple] at hp01
    have hpeven : p.count 1 % 2 = 0 := by
      split_ifs at hp01 with h
      · exact h
      · simp at hp01
    obtain ⟨hqle, hcnt⟩ := nimAllLeOne_of_adj hple hpq
    rw [nimDigraph_conwayPair_of_all_le_one hqle]
    have hqodd : q.count 1 % 2 ≠ 0 := by omega
    simp [hqodd]
  · intro hp10
    have hple := hnot_two (.inr hp10)
    rw [nimDigraph_conwayPair_of_all_le_one hple] at hp10
    have hpodd : p.count 1 % 2 ≠ 0 := by
      split_ifs at hp10 with h
      · simp at hp10
      · exact h
    obtain ⟨hqle, hcnt⟩ := nimAllLeOne_of_adj hple hpq
    rw [nimDigraph_conwayPair_of_all_le_one hqle]
    have hqeven : q.count 1 % 2 = 0 := by omega
    simp [hqeven]

/-- The variable-length finite Nim digraph `nimDigraph` is miserable. -/
theorem nimDigraph_isMiserable :
    nimDigraph.IsMiserable nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite := by
  intro p
  by_cases hp2 : ∃ x ∈ p, 2 ≤ x
  · by_cases htwo : ∃ (i₁ i₂ : Fin p.length), i₁ ≠ i₂ ∧ 2 ≤ p[i₁] ∧ 2 ≤ p[i₂]
    · right; left
      intro q hqp
      obtain ⟨j, c, _, rfl⟩ := hqp
      obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := htwo
      have hex : ∃ y ∈ p.set j c, 2 ≤ y := by
        by_cases hj1 : j = i₁
        · have hi₂lt : i₂.1 < (p.set j.1 c).length := by rw [List.length_set]; exact i₂.isLt
          refine ⟨(p.set j.1 c)[i₂.1]'hi₂lt, List.getElem_mem hi₂lt, ?_⟩
          have hne' : j.1 ≠ i₂.1 := fun h ↦ hne (hj1.symm.trans (Fin.ext h))
          rwa [List.getElem_set_ne hne']
        · have hi₁lt : i₁.1 < (p.set j.1 c).length := by rw [List.length_set]; exact i₁.isLt
          refine ⟨(p.set j.1 c)[i₁.1]'hi₁lt, List.getElem_mem hi₁lt, ?_⟩
          have hne' : j.1 ≠ i₁.1 := fun h ↦ hj1 (Fin.ext h)
          rwa [List.getElem_set_ne hne']
      rw [nimDigraph_conwayPair_of_exists_two_le hex]
      exact ⟨fun h ↦ by have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h; omega,
        fun h ↦ by have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h; omega⟩
    · right; right
      obtain ⟨x, hx, hx2⟩ := hp2
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      let i' : Fin p.length := ⟨idx, hidx⟩
      have hpx2 : 2 ≤ p[idx] := hx2
      have hrest : ∀ j : Fin p.length, j ≠ i' → p[j] ≤ 1 := by
        intro j hji
        by_contra hgt
        exact htwo ⟨i', j, hji.symm, hx2, by omega⟩
      let q₀ := p.set idx 0
      let q₁ := p.set idx 1
      have hq₀_adj : nimDigraph.Adj p q₀ := ⟨i', 0, hpx2.trans_lt' (by omega), rfl⟩
      have hq₁_adj : nimDigraph.Adj p q₁ := ⟨i', 1, hpx2.trans_lt' (by omega), rfl⟩
      have hq₀_le : nimAllLeOne q₀ := fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [List.length_set] at hj
        by_cases hji : j = idx
        · subst hji
          change (p.set j 0)[j] ≤ 1
          rw [List.getElem_set_self]
          omega
        · change (p.set idx 0)[j] ≤ 1
          rw [List.getElem_set_ne (Ne.symm hji)]
          exact hrest ⟨j, hj⟩ (fun h ↦ hji (congrArg Fin.val h))
      have hq₁_le : nimAllLeOne q₁ := fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [List.length_set] at hj
        by_cases hji : j = idx
        · subst hji
          change (p.set j 1)[j] ≤ 1
          rw [List.getElem_set_self]
        · change (p.set idx 1)[j] ≤ 1
          rw [List.getElem_set_ne (Ne.symm hji)]
          exact hrest ⟨j, hj⟩ (fun h ↦ hji (congrArg Fin.val h))
      have hcnt0 : q₀.count 1 = p.count 1 := list_count_set_zero_of_ge_two hidx hpx2
      have hcnt1 : q₁.count 1 = p.count 1 + 1 := list_count_set_one_of_ge_two hidx hpx2
      rcases Nat.mod_two_eq_zero_or_one (p.count 1) with h | h
      · refine ⟨⟨q₀, hq₀_adj, ?_⟩, ⟨q₁, hq₁_adj, ?_⟩⟩
        · rw [nimDigraph_conwayPair_of_all_le_one hq₀_le, hcnt0]
          simp [h]
        · rw [nimDigraph_conwayPair_of_all_le_one hq₁_le, hcnt1]
          simp [show (p.count 1 + 1) % 2 ≠ 0 by omega]
      · refine ⟨⟨q₁, hq₁_adj, ?_⟩, ⟨q₀, hq₀_adj, ?_⟩⟩
        · rw [nimDigraph_conwayPair_of_all_le_one hq₁_le, hcnt1]
          simp [show (p.count 1 + 1) % 2 = 0 by omega]
        · rw [nimDigraph_conwayPair_of_all_le_one hq₀_le, hcnt0]
          simp [show p.count 1 % 2 ≠ 0 by omega]
  · left
    have hle : nimAllLeOne p := fun x hx ↦ by
      by_contra hgt
      exact hp2 ⟨x, hx, by omega⟩
    rw [nimDigraph_conwayPair_of_all_le_one hle]
    split_ifs <;> simp

/-- The variable-length finite Nim digraph `nimDigraph` is tame. -/
theorem nimDigraph_isTame :
    nimDigraph.IsTame nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite :=
  nimDigraph_isMiserable.isTame

/-- The position `[2, 2]` has Conway pair `(0, 0)` in `nimDigraph`. -/
@[simp]
theorem nimDigraph_conwayPair_two_two :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite [2, 2] =
      (0, 0) := by
  rw [nimDigraph_conwayPair_of_exists_two_le ⟨2, by simp, le_rfl⟩]
  decide

/-- The variable-length finite Nim digraph `nimDigraph` is not pet, witnessed by `[2, 2]`. -/
theorem nimDigraph_not_isPet :
    ¬ nimDigraph.IsPet nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite := by
  intro hpet
  rcases hpet [2, 2] with h | h | ⟨k, hk, hkk⟩
  · rw [nimDigraph_conwayPair_two_two] at h; exact absurd h (by decide)
  · rw [nimDigraph_conwayPair_two_two] at h; exact absurd h (by decide)
  · rw [nimDigraph_conwayPair_two_two] at hkk
    have h0 := congrArg Prod.fst hkk
    omega

/-- Explicit digraph isomorphism between `1-Nim` (`nimLenDigraph 1`) and `Digraph.nimHeap`. -/
def nimLenOneIso : (nimLenDigraph 1).Iso Digraph.nimHeap where
  toFun x := x.1[0]'(x.2.symm ▸ Nat.zero_lt_one)
  invFun n := ⟨[n], rfl⟩
  left_inv x := by
    ext
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp x.2
    simp [ha]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change Digraph.nimHeap.Adj (x.1[0]'(x.2.symm ▸ Nat.zero_lt_one))
        (y.1[0]'(y.2.symm ▸ Nat.zero_lt_one)) ↔
      (nimLenDigraph 1).Adj x y
    simp only [nimLenDigraph_def, Digraph.induce_adj, nimDigraph_adj_iff, Digraph.nimHeap_adj_iff]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp x.2
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp y.2
    constructor
    · intro hba
      refine ⟨⟨0, by simp [ha]⟩, b, by simpa [ha, hb] using hba, ?_⟩
      simp [ha, hb]
    · rintro ⟨i, c, hc, heq⟩
      have hi : i.1 = 0 := by
        have hlen : x.1.length = 1 := x.2
        have hlt := i.isLt
        omega
      have hset : x.1.set i.1 c = [c] := by simp [ha, hi]
      rw [hset, hb] at heq
      have hbc : b = c := by simpa using heq
      simpa [ha, hb, hi, hbc] using hc

/-- `1-Nim` (`nimLenDigraph 1`) is forced. -/
theorem nimLenDigraph_one_isForced :
    (nimLenDigraph 1).IsForced (nimLenDigraph_wellFounded_flip 1)
      (nimLenDigraph_isOutLocallyFinite 1) :=
  (nimLenOneIso.isForced_iff (nimLenDigraph_wellFounded_flip 1)
    (nimLenDigraph_isOutLocallyFinite 1) Digraph.nimHeap_wellFounded_flip
    Digraph.nimHeap_isOutLocallyFinite).mp Digraph.nimHeap_isForced

/-- `1-Nim` (`nimLenDigraph 1`) is miserable. -/
theorem nimLenDigraph_one_isMiserable :
    (nimLenDigraph 1).IsMiserable (nimLenDigraph_wellFounded_flip 1)
      (nimLenDigraph_isOutLocallyFinite 1) :=
  (nimLenOneIso.isMiserable_iff (nimLenDigraph_wellFounded_flip 1)
    (nimLenDigraph_isOutLocallyFinite 1) Digraph.nimHeap_wellFounded_flip
    Digraph.nimHeap_isOutLocallyFinite).mp Digraph.nimHeap_isMiserable

/-- `1-Nim` (`nimLenDigraph 1`) is pet. -/
theorem nimLenDigraph_one_isPet :
    (nimLenDigraph 1).IsPet (nimLenDigraph_wellFounded_flip 1)
      (nimLenDigraph_isOutLocallyFinite 1) :=
  (nimLenOneIso.isPet_iff (nimLenDigraph_wellFounded_flip 1)
    (nimLenDigraph_isOutLocallyFinite 1) Digraph.nimHeap_wellFounded_flip
    Digraph.nimHeap_isOutLocallyFinite).mp Digraph.nimHeap_isPet

/-- `1-Nim` (`nimLenDigraph 1`) is tame. -/
theorem nimLenDigraph_one_isTame :
    (nimLenDigraph 1).IsTame (nimLenDigraph_wellFounded_flip 1)
      (nimLenDigraph_isOutLocallyFinite 1) :=
  (nimLenOneIso.isTame_iff (nimLenDigraph_wellFounded_flip 1)
    (nimLenDigraph_isOutLocallyFinite 1) Digraph.nimHeap_wellFounded_flip
    Digraph.nimHeap_isOutLocallyFinite).mp Digraph.nimHeap_isTame

/-- Every `k`-heap Nim with `k ≥ 2` fails to be pet, witnessed by
`2 :: 2 :: List.replicate (k - 2) 0`. -/
theorem nimLenDigraph_not_isPet_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ (nimLenDigraph k).IsPet (nimLenDigraph_wellFounded_flip k)
      (nimLenDigraph_isOutLocallyFinite k) := by
  intro hpet
  let p : List ℕ := 2 :: 2 :: List.replicate (k - 2) 0
  have hp_len : p.length = k := by
    dsimp [p]
    rw [List.length_replicate]
    omega
  let x : nimLenSet k := ⟨p, hp_len⟩
  have hcp : (nimLenDigraph k).conwayPair (nimLenDigraph_wellFounded_flip k)
      (nimLenDigraph_isOutLocallyFinite k) x = (0, 0) := by
    have hind := Digraph.Induce.conwayPair_eq nimDigraph_wellFounded_flip
      nimDigraph_isOutLocallyFinite (S := nimLenSet k) (fun _ _ ↦ nimLenSet_forwardClosed)
      (nimLenDigraph_wellFounded_flip k) (nimLenDigraph_isOutLocallyFinite k) x
    change (nimLenDigraph k).conwayPair (nimLenDigraph_wellFounded_flip k)
      (nimLenDigraph_isOutLocallyFinite k) x = _ at hind
    rw [hind, nimDigraph_conwayPair_of_exists_two_le ⟨2, List.mem_cons_self, le_rfl⟩]
    have hfold : p.foldr (· ^^^ ·) 0 = 0 := by
      have hrep : (List.replicate (k - 2) 0).foldr (· ^^^ ·) 0 = 0 := by
        induction k - 2 with
        | zero => rfl
        | succ m ih =>
          rw [List.replicate_succ, List.foldr_cons, ih]
          rfl
      dsimp [p]
      change 2 ^^^ (2 ^^^ (List.replicate (k - 2) 0).foldr (· ^^^ ·) 0) = 0
      rw [hrep]
      decide
    rw [hfold]
  rcases hpet x with h | h | ⟨m, hm, hmm⟩
  · rw [hcp] at h; exact absurd h (by decide)
  · rw [hcp] at h; exact absurd h (by decide)
  · rw [hcp] at hmm
    have h0 := congrArg Prod.fst hmm
    omega

/-- In multi-heap Nim, `[3, 1, 2]` moves to `[1, 1, 2]` in `nimDigraph`. -/
theorem nimDigraph_adj_312_112 : nimDigraph.Adj [3, 1, 2] [1, 1, 2] :=
  ⟨⟨0, by decide⟩, 1, by decide, rfl⟩

/-- The Nim position `[3, 1, 2]` has Grundy value `0`. -/
theorem nimDigraph_grundy_312 :
    nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite [3, 1, 2] = 0 := by
  rw [nimDigraph_grundy]
  decide

/-- The Nim position `[3, 1, 2]` is a P-position. -/
theorem nimDigraph_isPPosition_312 :
    nimDigraph.IsPPosition nimDigraph_wellFounded_flip [3, 1, 2] :=
  (nimDigraph_isPPosition_iff [3, 1, 2]).mpr (by decide)

/-- The Nim position `[1, 1, 2]` has Grundy value `2`. -/
theorem nimDigraph_grundy_112 :
    nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite [1, 1, 2] = 2 := by
  rw [nimDigraph_grundy]
  decide

/-- The Nim position `[1, 1, 2]` is an N-position. -/
theorem nimDigraph_isNPosition_112 :
    nimDigraph.IsNPosition nimDigraph_wellFounded_flip [1, 1, 2] :=
  (nimDigraph_isNPosition_iff [1, 1, 2]).mpr (by decide)

/-- The Nim position `[3, 1, 2]` has exactly `6` legal moves. -/
theorem ncard_outNeighborSet_nim312 :
    (nimDigraph.outNeighborSet [3, 1, 2]).ncard = 6 := by
  have hset : nimDigraph.outNeighborSet [3, 1, 2] =
      ({[0, 1, 2], [1, 1, 2], [2, 1, 2], [3, 0, 2], [3, 1, 0], [3, 1, 1]} : Finset (List ℕ)) := by
    ext q
    simp only [Digraph.mem_outNeighborSet_iff, nimDigraph_adj_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi⟩, c, hc, rfl⟩
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · change c < 3 at hc
        interval_cases c
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
      · change c < 1 at hc
        interval_cases c
        exact .inr (.inr (.inr (.inl rfl)))
      · change c < 2 at hc
        interval_cases c
        · exact .inr (.inr (.inr (.inr (.inl rfl))))
        · exact .inr (.inr (.inr (.inr (.inr rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by decide⟩, 0, by decide, rfl⟩
      · exact ⟨⟨0, by decide⟩, 1, by decide, rfl⟩
      · exact ⟨⟨0, by decide⟩, 2, by decide, rfl⟩
      · exact ⟨⟨1, by decide⟩, 0, by decide, rfl⟩
      · exact ⟨⟨2, by decide⟩, 0, by decide, rfl⟩
      · exact ⟨⟨2, by decide⟩, 1, by decide, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  decide

end CGHAndExamples

end Papers.arxiv_2509_03390
