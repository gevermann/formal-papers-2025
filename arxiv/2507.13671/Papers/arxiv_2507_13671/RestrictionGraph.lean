module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Combinatorics of
   Palindromes", arXiv:2507.13671, https://arxiv.org/abs/2507.13671. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2507_13671.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FinCases

/-!
# Restriction Graphs and Coloring-Reconstruction Equivalence

This module formalizes Section 4 (`Restriction Graphs`, `main.tex:580-880`) of Michael Itzhaki,
*Combinatorics of Palindromes* (`arXiv:2507.13671`):

* Palindromic fingerprints (`def:palf`, `main.tex:599-607`) and their equivalence with Manacher
  arrays.
* The equality graph `G_=(F)` (`d:eqg`, `main.tex:618-621`) and the characterization of its
  connected components (`main.tex:624-629`).
* The restriction graph `G(F)` (`d:rsg`, `main.tex:632-651`) and Observations `ob:all-par` and
  `o:neqres` (`main.tex:657-667`).
* The bijection between proper vertex colorings of `G(F)` and reconstructions of `F` (`l:ctos`,
  `main.tex:672-721`) and Theorem `thm:graph-reconstruction` (`main.tex:590-592`).
* The structural characterization linking connected component minima of `G_=(F)` to palindromic
  independence.
* Verified concrete witness for Example `e:rsg` (`main.tex:769-879`).

## Main definitions

* `Papers.arxiv_2507_13671.palindromicFingerprint`: set of all maximal palindromes `[a, b)` of
  `w` across all `2 * w.length - 1` internal centers (`def:palf`).
* `Papers.arxiv_2507_13671.IsFingerprintReconstruction`: predicate that `T` has length `n` and
  palindromic fingerprint `F`.
* `Papers.arxiv_2507_13671.equalityGraph`: the equality graph `G_=(F)` on `Fin n` (`d:eqg`).
* `Papers.arxiv_2507_13671.restrictionGraph`: the restriction graph `G(F)` on connected
  components of `G_=(F)` (`d:rsg`).
* `Papers.arxiv_2507_13671.coloringToString`, `Papers.arxiv_2507_13671.stringToColoring`:
  mutual inverse maps between proper colorings of `G(F)` and reconstructions of `F` (`l:ctos`).

## Main results

* `Papers.arxiv_2507_13671.isFingerprintReconstruction_iff_sameManacher`: equivalence of
  palindromic fingerprints and Manacher arrays.
* `Papers.arxiv_2507_13671.eq_in_all_reconstructions_iff_same_component`: Observation at
  `main.tex:624-629`.
* `Papers.arxiv_2507_13671.restrictionGraph_vertices_partition`: Observation `ob:all-par`.
* `Papers.arxiv_2507_13671.reconstruction_ne_of_restrictionGraph_adj`: Observation `o:neqres`.
* `Papers.arxiv_2507_13671.coloringEquivReconstruction`: Lemma `l:ctos`.
* `Papers.arxiv_2507_13671.graph_reconstruction_exists`: Theorem `thm:graph-reconstruction`.
* `Papers.arxiv_2507_13671.example_rsg_verified`: concrete verification of Example `e:rsg`
  (`S = 41213121566757`, 8 components, 5-clique, 8-color naive and 5-color optimal strings).
-/

public section

namespace Papers.arxiv_2507_13671

open Cslib.Algorithms.Lean.Palindrome

/-! ### Definition `def:palf`: Palindromic Fingerprint -/

/-- **Definition `def:palf` (Palindromic fingerprint)** (`main.tex:599-607`):
The set of all maximal palindromes of `w`, represented as 0-indexed half-open intervals `(a, b)`
(`0 ≤ a ≤ b ≤ w.length`, matching 1-indexed inclusive `(a + 1, b)`, with zero-length maximal
palindromes `[k, k)` matching `(k + 1, k)`). -/
def palindromicFingerprint {α : Type*} [DecidableEq α] (w : List α) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (2 * w.length - 1)).image fun c =>
    (c / 2 - radius w c, (c + 1) / 2 + radius w c)

/-- A string `T` is a *reconstruction* of a fingerprint `(n, F)` if `T.length = n` and
`palindromicFingerprint T = F` (`def:palf`, `main.tex:606`). -/
def IsFingerprintReconstruction {β : Type*} [DecidableEq β]
    (n : ℕ) (F : Finset (ℕ × ℕ)) (T : List β) : Prop :=
  T.length = n ∧ palindromicFingerprint T = F

theorem mem_palindromicFingerprint_iff {α : Type*} [DecidableEq α] {w : List α} {a b : ℕ} :
    (a, b) ∈ palindromicFingerprint w ↔
      1 ≤ a + b ∧ a + b < 2 * w.length ∧
      a = (a + b) / 2 - radius w (a + b) ∧ b = (a + b + 1) / 2 + radius w (a + b) := by
  simp only [palindromicFingerprint, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨hc1, hc2⟩, ha, hb⟩
    have hrad := radius_le_half w c
    have hsum : a + b = c := by omega
    rw [hsum]
    exact ⟨hc1, by omega, ha.symm, hb.symm⟩
  · rintro ⟨h1, h2, ha, hb⟩
    exact ⟨a + b, ⟨h1, by omega⟩, ha.symm, hb.symm⟩

theorem palindromicFingerprint_mem_spec {α : Type*} [DecidableEq α] {w : List α} {a b : ℕ}
    (h : (a, b) ∈ palindromicFingerprint w) :
    a ≤ b ∧ b ≤ w.length ∧ (w.extract a b).Palindrome ∧
      (0 < a → b < w.length → w[a - 1]? ≠ w[b]?) := by
  rw [mem_palindromicFingerprint_iff] at h
  obtain ⟨h1, h2, ha, hb⟩ := h
  set c := a + b
  have hc : c ≤ 2 * w.length := by omega
  have hrad := (isPalRadius_iff_le_radius (w := w) hc).mpr le_rfl
  have hle_half := radius_le_half w c
  have hadd_le := add_radius_le_length w hc
  have hab : a ≤ b := by omega
  have hbw : b ≤ w.length := by omega
  refine ⟨hab, hbw, ?_, fun ha0 hbn heq => ?_⟩
  · rw [ha, hb]; exact hrad.2.2
  · have hsucc : IsPalRadius w c (radius w c + 1) := by
      rw [isPalRadius_succ_iff hrad (by omega) (by omega)]
      rwa [show c / 2 - radius w c - 1 = a - 1 by omega,
        show (c + 1) / 2 + radius w c = b by omega]
    have := (isPalRadius_iff_le_radius hc).mp hsucc
    omega

/-- Palindromic fingerprints carry the exact same information as Manacher arrays. -/
theorem isFingerprintReconstruction_iff_sameManacher {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : List α} {T : List β} :
    IsFingerprintReconstruction w.length (palindromicFingerprint w) T ↔ SameManacher w T := by
  rw [IsFingerprintReconstruction, sameManacher_iff_radius_eq]
  constructor
  · rintro ⟨hlen, hfp⟩
    refine ⟨hlen.symm, fun c => ?_⟩
    by_cases hc0 : c = 0
    · subst hc0; rw [radius_zero_eq_zero, radius_zero_eq_zero]
    by_cases hc2 : c < 2 * w.length
    · have hmem : (c / 2 - radius w c, (c + 1) / 2 + radius w c) ∈ palindromicFingerprint T := by
        rw [hfp, palindromicFingerprint, Finset.mem_image]
        exact ⟨c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      rw [mem_palindromicFingerprint_iff] at hmem
      have hrad_w := radius_le_half w c
      have hsum : (c / 2 - radius w c) + ((c + 1) / 2 + radius w c) = c := by omega
      rw [hsum] at hmem
      have hrad_T := radius_le_half T c
      omega
    · by_cases hceq : c = 2 * w.length
      · subst hceq
        rw [radius_two_mul_length_eq_zero, ← hlen, radius_two_mul_length_eq_zero]
      · rw [radius_eq_zero_of_length_lt (by omega),
          radius_eq_zero_of_length_lt (by omega)]
  · rintro ⟨hlen, hrad⟩
    refine ⟨hlen.symm, ?_⟩
    simp only [palindromicFingerprint, hlen]
    congr 1
    funext c
    rw [hrad c]

/-! ### Definition `d:eqg`: Equality Graph `G_=(F)` -/

/-- **Definition `d:eqg` (Equality Graph)** (`main.tex:618-621`):
Undirected graph on `Fin n` where distinct indices `i ≠ j` are adjacent iff they are paired
symmetrically inside some maximal palindrome `(a, b) ∈ F`. -/
def equalityGraph (n : ℕ) (F : Finset (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧ ∃ p ∈ F, p.1 ≤ i.1 ∧ i.1 < p.2 ∧ p.1 ≤ j.1 ∧ j.1 < p.2 ∧ i.1 + j.1 + 1 = p.1 + p.2
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, let ⟨p, hp, h1, h2, h3, h4, h5⟩ := h.2; ⟨p, hp, h3, h4, h1, h2, by omega⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For the fingerprint of a string `w`, two distinct indices `i ≠ j` are adjacent in
`equalityGraph` iff the substring spanning `min i j .. max i j` is a palindrome. -/
theorem equalityGraph_adj_iff_palindrome {α : Type*} [DecidableEq α] {w : List α}
    {i j : Fin w.length} :
    (equalityGraph w.length (palindromicFingerprint w)).Adj i j ↔
      i ≠ j ∧ (w.extract (min i.1 j.1) (max i.1 j.1 + 1)).Palindrome := by
  constructor
  · rintro ⟨hne, p, hp, h1, h2, h3, h4, h5⟩
    refine ⟨hne, ?_⟩
    have hspec := palindromicFingerprint_mem_spec hp
    exact hspec.2.2.1.extract_of_le hspec.2.1 (by omega) (by omega) (by omega)
  · rintro ⟨hne, hpal⟩
    refine ⟨hne, ?_⟩
    set c := i.1 + j.1 + 1
    have hc1 : 1 ≤ c := by omega
    have hc2 : c ≤ 2 * w.length - 1 := by omega
    set a := c / 2 - radius w c
    set b := (c + 1) / 2 + radius w c
    have hmem : (a, b) ∈ palindromicFingerprint w := by
      rw [palindromicFingerprint, Finset.mem_image]
      exact ⟨c, Finset.mem_Icc.mpr ⟨hc1, hc2⟩, rfl⟩
    have hrad := (palindrome_extract_iff_le_radius (w := w) (a := min i.1 j.1)
      (b := max i.1 j.1 + 1) (by omega) (by omega)).mp hpal
    have hsum_mm : min i.1 j.1 + (max i.1 j.1 + 1) = c := by omega
    rw [hsum_mm] at hrad
    have hle_half := radius_le_half w c
    exact ⟨(a, b), hmem, by omega, by omega, by omega, by omega, by omega⟩

/-- Every reconstruction `T` of a fingerprint `F` assigns equal characters to adjacent vertices of
`equalityGraph`, and hence is constant on every connected component. -/
theorem reconstruction_eq_of_equalityGraph_reachable {β : Type*} [DecidableEq β]
    {n : ℕ} {F : Finset (ℕ × ℕ)} {T : List β} (hT : IsFingerprintReconstruction n F T)
    {i j : Fin n} (hreach : (equalityGraph n F).Reachable i j) :
    T[i.1]'(by rw [hT.1]; exact i.2) = T[j.1]'(by rw [hT.1]; exact j.2) := by
  obtain ⟨walk⟩ := hreach
  induction walk with
  | nil => rfl
  | @cons u v _ hadj _ ih =>
    have huv : T[u.1]'(by rw [hT.1]; exact u.2) = T[v.1]'(by rw [hT.1]; exact v.2) := by
      obtain ⟨_, p, hp, h1, h2, h3, h4, h5⟩ := hadj
      rw [← hT.2] at hp
      have hspec := palindromicFingerprint_mem_spec hp
      have hidx := (List.palindrome_extract_iff hspec.2.1).mp hspec.2.2.1 u.1 h1 h2
      rw [show p.1 + p.2 - 1 - u.1 = v.1 by omega,
        List.getElem?_eq_getElem (by rw [hT.1]; exact u.2),
        List.getElem?_eq_getElem (by rw [hT.1]; exact v.2)] at hidx
      exact Option.some.inj hidx
    exact huv.trans ih

/-! ### Definition `d:rsg`: Restriction Graph `G(F)` -/

/-- **Definition `d:rsg` (Restriction Graph)** (`main.tex:632-651`):
Undirected simple graph whose vertices are the connected components of `equalityGraph n F`, with an
edge between distinct components `C₁` and `C₂` iff there exist `i ∈ C₁` and `j ∈ C₂` (or vice
versa) such that `(i + 1, j) ∈ F` (meaning `T[i] ≠ T[j]` is forced by maximality of the palindrome
`[i + 1, j)`). -/
def restrictionGraph (n : ℕ) (F : Finset (ℕ × ℕ)) :
    SimpleGraph (equalityGraph n F).ConnectedComponent where
  Adj C₁ C₂ :=
    C₁ ≠ C₂ ∧
      ∃ i j : Fin n,
        (((equalityGraph n F).connectedComponentMk i = C₁ ∧
          (equalityGraph n F).connectedComponentMk j = C₂) ∨
         ((equalityGraph n F).connectedComponentMk i = C₂ ∧
          (equalityGraph n F).connectedComponentMk j = C₁)) ∧
        (i.1 + 1, j.1) ∈ F
  symm := ⟨fun _ _ h => by
    obtain ⟨hne, i, j, hside, hmem⟩ := h
    exact ⟨hne.symm, i, j, hside.symm, hmem⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The vertex set of `restrictionGraph n F` is finite. -/
noncomputable instance instFintypeRestrictionGraphVertex (n : ℕ) (F : Finset (ℕ × ℕ)) :
    Fintype (equalityGraph n F).ConnectedComponent := by
  classical
  exact Quotient.fintype (equalityGraph n F).reachableSetoid

/-- **Observation `ob:all-par`** (`main.tex:657-659`):
The vertices of the restriction graph `G(F)` (connected components of `G_=(F)`) form a partition of
`Fin n`: every index `i : Fin n` lies in a unique component, and every component is nonempty. -/
theorem restrictionGraph_vertices_partition (n : ℕ) (F : Finset (ℕ × ℕ)) :
    (∀ i : Fin n, ∃! C : (equalityGraph n F).ConnectedComponent,
      (equalityGraph n F).connectedComponentMk i = C) ∧
    (∀ C : (equalityGraph n F).ConnectedComponent,
      ∃ i : Fin n, (equalityGraph n F).connectedComponentMk i = C) :=
  ⟨fun i => ⟨(equalityGraph n F).connectedComponentMk i, rfl, fun _ h => h.symm⟩,
   fun C => C.exists_rep⟩

/-- **Observation `o:neqres`** (`main.tex:661-667`):
If two components `C₁, C₂` are adjacent in `restrictionGraph n F`, then every reconstruction `T`
of `F` assigns distinct characters to all `i ∈ C₁` and `j ∈ C₂`. -/
theorem reconstruction_ne_of_restrictionGraph_adj {β : Type*} [DecidableEq β]
    {n : ℕ} {F : Finset (ℕ × ℕ)} {T : List β} (hT : IsFingerprintReconstruction n F T)
    {C₁ C₂ : (equalityGraph n F).ConnectedComponent}
    (hadj : (restrictionGraph n F).Adj C₁ C₂)
    {i j : Fin n}
    (hi : (equalityGraph n F).connectedComponentMk i = C₁)
    (hj : (equalityGraph n F).connectedComponentMk j = C₂) :
    T[i.1]'(by rw [hT.1]; exact i.2) ≠ T[j.1]'(by rw [hT.1]; exact j.2) := by
  obtain ⟨_, u, v, hside, hmem⟩ := hadj
  have hmemT : (u.1 + 1, v.1) ∈ palindromicFingerprint T := hT.2.symm ▸ hmem
  have hspec := palindromicFingerprint_mem_spec hmemT
  have huv_ne : T[u.1]'(by rw [hT.1]; exact u.2) ≠ T[v.1]'(by rw [hT.1]; exact v.2) := by
    have hopt := hspec.2.2.2 (by omega) (by rw [hT.1]; exact v.2)
    rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by rw [hT.1]; exact u.2),
      List.getElem?_eq_getElem (by rw [hT.1]; exact v.2)] at hopt
    exact fun heq => hopt (congrArg some heq)
  rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hru : (equalityGraph n F).Reachable i u :=
      SimpleGraph.ConnectedComponent.exact (hi.trans hu.symm)
    have hrv : (equalityGraph n F).Reachable j v :=
      SimpleGraph.ConnectedComponent.exact (hj.trans hv.symm)
    rw [reconstruction_eq_of_equalityGraph_reachable hT hru,
      reconstruction_eq_of_equalityGraph_reachable hT hrv]
    exact huv_ne
  · have hru : (equalityGraph n F).Reachable j u :=
      SimpleGraph.ConnectedComponent.exact (hj.trans hu.symm)
    have hrv : (equalityGraph n F).Reachable i v :=
      SimpleGraph.ConnectedComponent.exact (hi.trans hv.symm)
    rw [reconstruction_eq_of_equalityGraph_reachable hT hrv,
      reconstruction_eq_of_equalityGraph_reachable hT hru]
    exact huv_ne.symm

/-! ### Lemma `l:ctos` and Theorem `thm:graph-reconstruction` -/

/-- **Coloring to String** (`l:ctos`, `main.tex:673-684`):
Given a proper coloring `ψ` of `restrictionGraph n F`, construct the length-`n` string whose `i`-th
character is `ψ(comp(i))`. -/
def coloringToString {γ : Type*} {n : ℕ} {F : Finset (ℕ × ℕ)}
    (ψ : (restrictionGraph n F).Coloring γ) : List γ :=
  List.ofFn fun i : Fin n => ψ ((equalityGraph n F).connectedComponentMk i)

@[simp]
theorem length_coloringToString {γ : Type*} {n : ℕ} {F : Finset (ℕ × ℕ)}
    (ψ : (restrictionGraph n F).Coloring γ) :
    (coloringToString ψ).length = n := by
  simp only [coloringToString, List.length_ofFn]

theorem getElem_coloringToString {γ : Type*} {n : ℕ} {F : Finset (ℕ × ℕ)}
    (ψ : (restrictionGraph n F).Coloring γ) {i : ℕ} (hi : i < n) :
    (coloringToString ψ)[i]'(by rw [length_coloringToString]; exact hi) =
      ψ ((equalityGraph n F).connectedComponentMk ⟨i, hi⟩) := by
  simp only [coloringToString, List.getElem_ofFn]

/-- The set of symbols occurring in `coloringToString ψ` is exactly the image of `ψ` on the vertex
set of the restriction graph. -/
theorem toFinset_coloringToString {γ : Type*} [DecidableEq γ] {n : ℕ} {F : Finset (ℕ × ℕ)}
    (ψ : (restrictionGraph n F).Coloring γ) :
    (coloringToString ψ).toFinset = Finset.univ.image ψ := by
  ext c
  simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hc
    rw [List.mem_iff_getElem] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have hi' : i < n := by rwa [length_coloringToString] at hi
    rw [getElem_coloringToString ψ hi']
    exact ⟨_, rfl⟩
  · rintro ⟨C, rfl⟩
    obtain ⟨i, rfl⟩ := C.exists_rep
    rw [List.mem_iff_getElem]
    exact ⟨i.1, by rw [length_coloringToString]; exact i.2, getElem_coloringToString ψ i.2⟩

/-- **Coloring to String preserves fingerprint** (`l:ctos`, forward direction, `main.tex:673-685`):
For any valid fingerprint `F = palindromicFingerprint w`, `coloringToString ψ` has the same
Manacher array and palindromic fingerprint as `w`. -/
theorem coloringToString_isReconstruction {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    {w : List α} (ψ : (restrictionGraph w.length (palindromicFingerprint w)).Coloring γ) :
    IsFingerprintReconstruction w.length (palindromicFingerprint w) (coloringToString ψ) := by
  rw [isFingerprintReconstruction_iff_sameManacher, sameManacher_iff_radius_eq]
  refine ⟨(length_coloringToString ψ).symm, fun c => ?_⟩
  by_cases hc0 : c = 0
  · subst hc0; rw [radius_zero_eq_zero, radius_zero_eq_zero]
  by_cases hc2 : c < 2 * w.length
  · set T := coloringToString ψ
    have hTlen : T.length = w.length := length_coloringToString ψ
    have hc_le : c ≤ 2 * w.length := by omega
    have hle : radius w c ≤ radius T c := by
      rw [← isPalRadius_iff_le_radius (by rw [hTlen]; exact hc_le)]
      have hw_rad := (isPalRadius_iff_le_radius (w := w) hc_le).mpr le_rfl
      refine ⟨hw_rad.1, by rw [hTlen]; exact hw_rad.2.1, ?_⟩
      rw [List.palindrome_extract_iff (by rw [hTlen]; exact hw_rad.2.1)]
      intro i hi1 hi2
      set a := c / 2 - radius w c
      set b := (c + 1) / 2 + radius w c
      set j := a + b - 1 - i
      have ha_eq : a = c / 2 - radius w c := rfl
      have hb_eq : b = (c + 1) / 2 + radius w c := rfl
      have hrad_le := hw_rad.1
      have hadd_le := hw_rad.2.1
      have hi_lt : i < w.length := by omega
      have hj_lt : j < w.length := by omega
      rw [List.getElem?_eq_getElem (by rw [hTlen]; exact hi_lt),
        List.getElem?_eq_getElem (by rw [hTlen]; exact hj_lt)]
      congr 1
      rw [getElem_coloringToString ψ hi_lt, getElem_coloringToString ψ hj_lt]
      by_cases hij : i = j
      · congr 2; ext; exact hij
      · congr 1
        apply SimpleGraph.ConnectedComponent.sound
        refine SimpleGraph.Adj.reachable ⟨fun h => hij (congrArg Fin.val h), (a, b), ?_,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
        rw [palindromicFingerprint, Finset.mem_image]
        exact ⟨c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hge : radius T c ≤ radius w c := by
      by_contra hlt
      push Not at hlt
      have hsucc : IsPalRadius T c (radius w c + 1) :=
        isPalRadius_succ_of_lt_radius hlt
      have hl : radius w c < c / 2 := by have := hsucc.1; omega
      have hr : (c + 1) / 2 + radius w c < w.length := by
        have := hsucc.2.1; rw [hTlen] at this; omega
      have hT_rad : IsPalRadius T c (radius w c) := hsucc.mono (Nat.le_succ _)
      have heq_opt := (isPalRadius_succ_iff hT_rad hl (by rw [hTlen]; exact hr)).mp hsucc
      set u_idx := c / 2 - radius w c - 1
      set v_idx := (c + 1) / 2 + radius w c
      have hu_lt : u_idx < w.length := by omega
      have hv_lt : v_idx < w.length := by omega
      rw [List.getElem?_eq_getElem (by rw [hTlen]; exact hu_lt),
        List.getElem?_eq_getElem (by rw [hTlen]; exact hv_lt)] at heq_opt
      have hTeq : T[u_idx]'(by rw [hTlen]; exact hu_lt) =
          T[v_idx]'(by rw [hTlen]; exact hv_lt) := Option.some.inj heq_opt
      rw [getElem_coloringToString ψ hu_lt, getElem_coloringToString ψ hv_lt] at hTeq
      have hfp_mem : (u_idx + 1, v_idx) ∈ palindromicFingerprint w := by
        rw [palindromicFingerprint, Finset.mem_image]
        refine ⟨c, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext
        · dsimp; omega
        · rfl
      have hspec := palindromicFingerprint_mem_spec hfp_mem
      have hw_ne : w[u_idx]'hu_lt ≠ w[v_idx]'hv_lt := by
        have hopt := hspec.2.2.2 (by omega) hv_lt
        rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hu_lt,
          List.getElem?_eq_getElem hv_lt] at hopt
        exact fun heq => hopt (congrArg some heq)
      have hcomp_ne :
          (equalityGraph w.length (palindromicFingerprint w)).connectedComponentMk
            ⟨u_idx, hu_lt⟩ ≠
          (equalityGraph w.length (palindromicFingerprint w)).connectedComponentMk
            ⟨v_idx, hv_lt⟩ := by
        intro heqc
        have hreach := SimpleGraph.ConnectedComponent.exact heqc
        exact hw_ne (reconstruction_eq_of_equalityGraph_reachable ⟨rfl, rfl⟩ hreach)
      have hadj : (restrictionGraph w.length (palindromicFingerprint w)).Adj
          ((equalityGraph w.length (palindromicFingerprint w)).connectedComponentMk
            ⟨u_idx, hu_lt⟩)
          ((equalityGraph w.length (palindromicFingerprint w)).connectedComponentMk
            ⟨v_idx, hv_lt⟩) :=
        ⟨hcomp_ne, ⟨u_idx, hu_lt⟩, ⟨v_idx, hv_lt⟩, Or.inl ⟨rfl, rfl⟩, hfp_mem⟩
      exact ψ.valid hadj hTeq
    exact le_antisymm hle hge
  · by_cases hceq : c = 2 * w.length
    · subst hceq
      have hlen_T := length_coloringToString ψ
      rw [radius_two_mul_length_eq_zero]
      conv_rhs => arg 2; rw [← hlen_T]
      rw [radius_two_mul_length_eq_zero]
    · rw [radius_eq_zero_of_length_lt (by omega),
        radius_eq_zero_of_length_lt (by rw [length_coloringToString]; omega)]

/-- **String to Coloring** (`l:ctos`, converse direction, `main.tex:686-690`):
Every reconstruction `T` of a fingerprint `(n, F)` induces a proper coloring of
`restrictionGraph n F`. -/
def stringToColoring {β : Type*} [DecidableEq β] {n : ℕ} {F : Finset (ℕ × ℕ)}
    (T : List β) (hT : IsFingerprintReconstruction n F T) :
    (restrictionGraph n F).Coloring β :=
  SimpleGraph.Coloring.mk
    (SimpleGraph.ConnectedComponent.lift
      (fun i : Fin n => T[i.1]'(by rw [hT.1]; exact i.2)) fun _ _ h _ =>
      reconstruction_eq_of_equalityGraph_reachable hT ⟨h⟩)
    (fun {C₁ C₂} hadj => by
      obtain ⟨i, rfl⟩ := C₁.exists_rep
      obtain ⟨j, rfl⟩ := C₂.exists_rep
      exact reconstruction_ne_of_restrictionGraph_adj hT hadj rfl rfl)

theorem stringToColoring_apply {β : Type*} [DecidableEq β] {n : ℕ} {F : Finset (ℕ × ℕ)}
    (T : List β) (hT : IsFingerprintReconstruction n F T) (i : Fin n) :
    stringToColoring T hT ((equalityGraph n F).connectedComponentMk i) =
      T[i.1]'(by rw [hT.1]; exact i.2) := by
  unfold stringToColoring
  rfl

/-- **Lemma `l:ctos`** (`main.tex:672-721`):
Bijection between proper colorings of `restrictionGraph w.length (palindromicFingerprint w)` with
colors in `γ` and reconstructions of `palindromicFingerprint w` over alphabet `γ`. -/
def coloringEquivReconstruction {α γ : Type*} [DecidableEq α] [DecidableEq γ] (w : List α) :
    (restrictionGraph w.length (palindromicFingerprint w)).Coloring γ ≃
      { T : List γ // IsFingerprintReconstruction w.length (palindromicFingerprint w) T } where
  toFun ψ := ⟨coloringToString ψ, coloringToString_isReconstruction ψ⟩
  invFun T := stringToColoring T.1 T.2
  left_inv ψ := by
    ext C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h i =>
      change stringToColoring (coloringToString ψ) _
        ((equalityGraph w.length (palindromicFingerprint w)).connectedComponentMk i) = _
      rw [stringToColoring_apply, getElem_coloringToString ψ i.2]
  right_inv T := by
    apply Subtype.ext
    apply List.ext_getElem (by rw [length_coloringToString, T.2.1])
    intro i hi1 hi2
    have hi' : i < w.length := by rwa [length_coloringToString] at hi1
    rw [getElem_coloringToString _ hi', stringToColoring_apply]

/-- **Observation (Connected components of `G_=(F)`)** (`main.tex:624-629`):
For a valid fingerprint `F = palindromicFingerprint w`, every reconstruction `T` of `F` (over `ℕ`)
satisfies `T[i] = T[j]` iff `i` and `j` lie in the same connected component of `equalityGraph`. -/
theorem eq_in_all_reconstructions_iff_same_component {α : Type*} [DecidableEq α]
    {w : List α} (i j : Fin w.length) :
    (∀ (T : List ℕ) (hT : IsFingerprintReconstruction w.length (palindromicFingerprint w) T),
      T[i.1]'(by rw [hT.1]; exact i.2) = T[j.1]'(by rw [hT.1]; exact j.2)) ↔
    (equalityGraph w.length (palindromicFingerprint w)).Reachable i j := by
  classical
  constructor
  · intro hall
    let e := Fintype.equivFin (equalityGraph w.length (palindromicFingerprint w)).ConnectedComponent
    let idCol : (restrictionGraph w.length (palindromicFingerprint w)).Coloring ℕ :=
      SimpleGraph.Coloring.mk (fun C => (e C).1) fun hadj heq =>
        hadj.1 (e.injective (Fin.ext heq))
    have hrec := coloringToString_isReconstruction idCol
    have heq := hall (coloringToString idCol) hrec
    rw [getElem_coloringToString idCol i.2, getElem_coloringToString idCol j.2] at heq
    have hcomp :
        (equalityGraph w.length (palindromicFingerprint w)).connectedComponentMk i =
        (equalityGraph w.length (palindromicFingerprint w)).connectedComponentMk j :=
      e.injective (Fin.ext heq)
    exact SimpleGraph.ConnectedComponent.exact hcomp
  · intro hreach T hT
    exact reconstruction_eq_of_equalityGraph_reachable hT hreach

/-- **Theorem `thm:graph-reconstruction`** (`main.tex:590-592`):
For every valid Manacher array (of any string `w : List α`), there exists a finite simple graph
`G = (V, E)` (namely `restrictionGraph`) such that:
1. Every proper coloring `ψ` of `G` using `k` distinct colors yields a string `T` with the same
   Manacher array as `w` and exactly `k` distinct alphabet symbols;
2. Every string `T` with the same Manacher array as `w` yields a proper coloring of `G` using the
   exact same set of symbols. -/
theorem graph_reconstruction_exists {α : Type*} [DecidableEq α] (w : List α) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ (γ : Type*) [DecidableEq γ] (ψ : G.Coloring γ) (k : ℕ),
        (Finset.univ.image ψ).card = k →
        ∃ T : List γ, SameManacher w T ∧ T.toFinset.card = k) ∧
      (∀ (γ : Type*) [DecidableEq γ] (T : List γ),
        SameManacher w T →
        ∃ ψ : G.Coloring γ, Finset.univ.image ψ = T.toFinset) := by
  refine ⟨(equalityGraph w.length (palindromicFingerprint w)).ConnectedComponent,
    instFintypeRestrictionGraphVertex _ _,
    restrictionGraph w.length (palindromicFingerprint w), ?_, ?_⟩
  · intro γ _ ψ k hcard
    refine ⟨coloringToString ψ,
      isFingerprintReconstruction_iff_sameManacher.mp (coloringToString_isReconstruction ψ), ?_⟩
    rw [toFinset_coloringToString ψ, hcard]
  · intro γ _ T hman
    have hrec := isFingerprintReconstruction_iff_sameManacher.mpr hman
    refine ⟨stringToColoring T hrec, ?_⟩
    have hround := congrArg (fun l => l.toFinset)
      (congrArg Subtype.val ((coloringEquivReconstruction w).right_inv ⟨T, hrec⟩))
    rw [← hround]
    exact (toFinset_coloringToString (stringToColoring T hrec)).symm

/-! ### Component Minima and Palindromic Independence -/

/-- A path in `equalityGraph` between vertices `< M` that visits a maximum vertex `M` can always
bypass `M` via reflection inside the larger palindrome ending at `M`. -/
private theorem equalityGraph_path_avoid_peak {α : Type*} [DecidableEq α] {w : List α}
    {u v M : Fin w.length} (huM : u.1 < M.1) (hvM : v.1 < M.1)
    (h1 : (equalityGraph w.length (palindromicFingerprint w)).Adj u M)
    (h2 : (equalityGraph w.length (palindromicFingerprint w)).Adj M v) :
    u = v ∨
      ∃ x : Fin w.length, x.1 < M.1 ∧
        (u = x ∨ (equalityGraph w.length (palindromicFingerprint w)).Adj u x) ∧
        (x = v ∨ (equalityGraph w.length (palindromicFingerprint w)).Adj x v) := by
  by_cases huv : u = v
  · exact Or.inl huv
  right
  rw [equalityGraph_adj_iff_palindrome] at h1 h2
  have hp1 : (w.extract u.1 (M.1 + 1)).Palindrome := by
    have := h1.2; rwa [min_eq_left (by omega), max_eq_right (by omega)] at this
  have hp2 : (w.extract v.1 (M.1 + 1)).Palindrome := by
    have := h2.2; rwa [min_eq_right (by omega), max_eq_left (by omega)] at this
  have hstep : ∀ (a b : Fin w.length), a.1 < b.1 → b.1 < M.1 →
      (w.extract a.1 (M.1 + 1)).Palindrome → (w.extract b.1 (M.1 + 1)).Palindrome →
      ∃ x : Fin w.length, x.1 < M.1 ∧
        (a = x ∨ (equalityGraph w.length (palindromicFingerprint w)).Adj a x) ∧
        (x = b ∨ (equalityGraph w.length (palindromicFingerprint w)).Adj x b) := by
    intro a b hab hbM hpa hpb
    set x_val := a.1 + M.1 - b.1
    have hx_lt : x_val < w.length := by have := M.2; omega
    refine ⟨⟨x_val, hx_lt⟩, by dsimp only; omega, ?_, ?_⟩
    · have hrefl := hpa.extract_reflect hpb (by have := M.2; omega) (by omega) (by omega) le_rfl
      have heq1 : a.1 + (M.1 + 1) - (M.1 + 1) = a.1 := by omega
      have heq2 : a.1 + (M.1 + 1) - b.1 = x_val + 1 := by omega
      rw [heq1, heq2] at hrefl
      right
      rw [equalityGraph_adj_iff_palindrome]
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, ?_⟩
      simpa only [min_eq_left (show a.1 ≤ x_val by omega),
        max_eq_right (show a.1 ≤ x_val by omega)] using hrefl
    · by_cases hxb : x_val = b.1
      · exact Or.inl (Fin.ext hxb)
      · right
        rw [equalityGraph_adj_iff_palindrome]
        refine ⟨fun h => hxb (congrArg Fin.val h), ?_⟩
        exact hpa.extract_of_le (by have := M.2; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega)
  rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
  · exact hstep u v hlt hvM hp1 hp2
  · obtain ⟨x, hxM, hvx, hxu⟩ := hstep v u hgt huM hp2 hp1
    refine ⟨x, hxM, ?_, ?_⟩
    · rcases hxu with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
    · rcases hvx with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm

/-- **Component minimum = palindromic independence**:
An index `m < w.length` is palindromically dependent in `w` iff there exists a strictly smaller
index `i < m` in the same connected component of `equalityGraph`. -/
theorem isPalindromicallyDependent_iff_exists_lt_reachable {α : Type*} [DecidableEq α]
    {w : List α} {m : Fin w.length} :
    IsPalindromicallyDependent w m.1 ↔
      ∃ i : Fin w.length, i.1 < m.1 ∧
        (equalityGraph w.length (palindromicFingerprint w)).Reachable i m := by
  constructor
  · intro hdep
    rw [isPalindromicallyDependent_iff_exists_ending m.2] at hdep
    obtain ⟨i, him, hpal⟩ := hdep
    refine ⟨⟨i, by omega⟩, him, SimpleGraph.Adj.reachable ?_⟩
    rw [equalityGraph_adj_iff_palindrome]
    refine ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, ?_⟩
    simpa only [min_eq_left (show i ≤ m.1 by omega), max_eq_right (show i ≤ m.1 by omega)]
      using hpal
  · rintro ⟨i, him, hreach⟩
    set G := equalityGraph w.length (palindromicFingerprint w)
    have hmem_append : ∀ {a b c v : Fin w.length} (p : G.Walk a b) (q : G.Walk b c),
        v ∈ (p.append q).support → v ∈ p.support ∨ v ∈ q.support := by
      intro a b c v p q
      induction p with
      | nil => intro hv; exact Or.inr hv
      | cons h rest ihp =>
        intro hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inl (List.mem_cons_self)
        · rcases ihp q hv' with hp | hq
          · exact Or.inl (List.mem_cons_of_mem _ hp)
          · exact Or.inr hq
    have hbounded : ∀ (B : ℕ), m.1 ≤ B →
        (∃ (u : Fin w.length) (p : G.Walk u m), u.1 < m.1 ∧ ∀ v ∈ p.support, v.1 ≤ B) →
        ∃ (u : Fin w.length) (p : G.Walk u m), u.1 < m.1 ∧ ∀ v ∈ p.support, v.1 ≤ m.1 := by
      intro B
      induction B with
      | zero =>
        intro hm0 ⟨u, p, hu, hp⟩
        exact ⟨u, p, hu, fun v hv => by have := hp v hv; omega⟩
      | succ B ih =>
        intro hmB hex
        by_cases hmeq : m.1 = B + 1
        · obtain ⟨u, p, hu, hp⟩ := hex
          exact ⟨u, p, hu, fun v hv => by have := hp v hv; omega⟩
        · apply ih (by omega)
          obtain ⟨u, p, hu, hsupp⟩ := hex
          have helim_len : ∀ (L : ℕ) (a b : Fin w.length) (q : G.Walk a b),
              q.length ≤ L → a.1 ≤ B → b.1 ≤ B → (∀ v ∈ q.support, v.1 ≤ B + 1) →
              ∃ q' : G.Walk a b, ∀ v ∈ q'.support, v.1 ≤ B := by
            intro L
            induction L with
            | zero =>
              intro a b q hlen ha _ _
              cases q with
              | nil =>
                exact ⟨.nil, fun v hv => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
                  rwa [hv]⟩
              | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            | succ L ihL =>
              intro a b q hlen ha hb hsup
              cases q with
              | nil =>
                exact ⟨.nil, fun v hv => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
                  rwa [hv]⟩
              | @cons _ y _ hay rest =>
                simp only [SimpleGraph.Walk.length_cons] at hlen
                have hrest_sup : ∀ v ∈ rest.support, v.1 ≤ B + 1 := fun v hv =>
                  hsup v (List.mem_cons_of_mem a hv)
                by_cases hyB : y.1 ≤ B
                · obtain ⟨q', hq'⟩ := ihL y b rest (by omega) hyB hb hrest_sup
                  exact ⟨.cons hay q', fun v hv => by
                    rcases List.mem_cons.mp hv with rfl | hv'
                    · exact ha
                    · exact hq' v hv'⟩
                · have hy_eq : y.1 = B + 1 := by
                    have := hsup y (List.mem_cons_of_mem a
                      (SimpleGraph.Walk.start_mem_support rest))
                    omega
                  cases rest with
                  | nil => omega
                  | @cons _ w' _ hyw rest2 =>
                    simp only [SimpleGraph.Walk.length_cons] at hlen
                    have hw_le : w'.1 ≤ B := by
                      have hne_yw : y ≠ w' := hyw.ne
                      have := hrest_sup w'
                        (List.mem_cons_of_mem y (SimpleGraph.Walk.start_mem_support rest2))
                      by_contra hnot
                      exact hne_yw (Fin.ext (by omega))
                    obtain ⟨q2, hq2⟩ := ihL w' b rest2 (by omega) hw_le hb
                      (fun v hv => hrest_sup v (List.mem_cons_of_mem y hv))
                    rcases equalityGraph_path_avoid_peak (u := a) (v := w') (M := y)
                        (by omega) (by omega) hay hyw with rfl | ⟨x, hxM, hax, hxw⟩
                    · exact ⟨q2, hq2⟩
                    · have hxB : x.1 ≤ B := by omega
                      have hstep1 : ∃ q1 : G.Walk a x, ∀ v ∈ q1.support, v.1 ≤ B := by
                        rcases hax with rfl | hadj
                        · exact ⟨.nil, fun v hv => by
                            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
                            rwa [hv]⟩
                        · exact ⟨.cons hadj .nil, fun v hv => by
                            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                              List.mem_cons, List.not_mem_nil, or_false] at hv
                            rcases hv with rfl | rfl
                            · exact ha
                            · exact hxB⟩
                      have hstep2 : ∃ q12 : G.Walk x w', ∀ v ∈ q12.support, v.1 ≤ B := by
                        rcases hxw with rfl | hadj
                        · exact ⟨.nil, fun v hv => by
                            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
                            rwa [hv]⟩
                        · exact ⟨.cons hadj .nil, fun v hv => by
                            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                              List.mem_cons, List.not_mem_nil, or_false] at hv
                            rcases hv with rfl | rfl
                            · exact hxB
                            · exact hw_le⟩
                      obtain ⟨q1, hq1⟩ := hstep1
                      obtain ⟨q12, hq12⟩ := hstep2
                      refine ⟨(q1.append q12).append q2, fun v hv => ?_⟩
                      rcases hmem_append (q1.append q12) q2 hv with h12 | h2'
                      · rcases hmem_append q1 q12 h12 with h1' | h2''
                        · exact hq1 v h1'
                        · exact hq12 v h2''
                      · exact hq2 v h2'
          obtain ⟨p', hp'⟩ := helim_len p.length u m p le_rfl (by omega) (by omega) hsupp
          exact ⟨u, p', hu, hp'⟩
    obtain ⟨p₀⟩ := hreach
    obtain ⟨u, p, hu, hsupp⟩ := hbounded w.length (by omega)
      ⟨i, p₀, him, fun v _ => by omega⟩
    have hlast : ∀ (a b : Fin w.length) (q : G.Walk a b), b = m → a.1 < m.1 →
        (∀ v ∈ q.support, v.1 ≤ m.1) → ∃ x : Fin w.length, x.1 < m.1 ∧ G.Adj x m := by
      intro a b q
      induction q with
      | nil => intro hb ha _; subst hb; omega
      | @cons x y z hxy rest ihq =>
        intro hz hx hsup
        by_cases hym : y = m
        · subst hym; exact ⟨x, hx, hxy⟩
        · have hy_lt : y.1 < m.1 := by
            have := hsup y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support rest))
            by_contra hnot
            exact hym (Fin.ext (by omega))
          exact ihq hz hy_lt (fun v hv => hsup v (List.mem_cons_of_mem x hv))
    obtain ⟨x, hxm, hxm_adj⟩ := hlast u m p rfl hu hsupp
    rw [isPalindromicallyDependent_iff_exists_ending m.2]
    rw [equalityGraph_adj_iff_palindrome] at hxm_adj
    refine ⟨x.1, hxm, ?_⟩
    have := hxm_adj.2
    rwa [min_eq_left (by omega), max_eq_right (by omega)] at this

/-! ### Concrete Verification of Example `e:rsg` (`main.tex:769-879`) -/

/-- Source string `S = 41213121566757` from Example `e:rsg` (`main.tex:771`). -/
def exampleRsgString : List ℕ := [4, 1, 2, 1, 3, 1, 2, 1, 5, 6, 6, 7, 5, 7]

/-- Naive 8-color reconstruction `41213121566787` from Example `e:rsg` (`main.tex:877`). -/
def exampleRsgNaive : List ℕ := [4, 1, 2, 1, 3, 1, 2, 1, 5, 6, 6, 7, 8, 7]

/-- Optimal 5-color reconstruction `45253525133212` from Example `e:rsg` (`main.tex:877`). -/
def exampleRsgOptimal : List ℕ := [4, 5, 2, 5, 3, 5, 2, 5, 1, 3, 3, 2, 1, 2]

/-- **Example `e:rsg` verified** (`main.tex:769-879`):
Both `exampleRsgNaive` (8 distinct symbols) and `exampleRsgOptimal` (5 distinct symbols) have the
same Manacher array as `exampleRsgString` (length 14, 7 distinct symbols), and the restriction
graph contains a 5-clique `{1, (2,4,6,8), (3,7), 5, 9}`, so no reconstruction uses fewer than 5
symbols (chromatic number = 5). -/
theorem example_rsg_verified :
    SameManacher exampleRsgString exampleRsgNaive ∧
    SameManacher exampleRsgString exampleRsgOptimal ∧
    exampleRsgString.toFinset.card = 7 ∧
    exampleRsgNaive.toFinset.card = 8 ∧
    exampleRsgOptimal.toFinset.card = 5 ∧
    ∀ (β : Type*) [DecidableEq β] (T : List β),
      SameManacher exampleRsgString T → 5 ≤ T.toFinset.card := by
  have h1 : SameManacher exampleRsgString exampleRsgNaive := by
    rw [sameManacher_iff_palindrome_extract]
    refine ⟨rfl, fun a b hab hb => ?_⟩
    have hb14 : b ≤ 14 := hb
    have ha14 : a ≤ 14 := by omega
    have hall : ∀ (x y : Fin 15), x.1 ≤ y.1 →
        ((exampleRsgString.extract x.1 y.1).reverse = exampleRsgString.extract x.1 y.1 ↔
         (exampleRsgNaive.extract x.1 y.1).reverse = exampleRsgNaive.extract x.1 y.1) := by
      decide
    rw [List.Palindrome.iff_reverse_eq, List.Palindrome.iff_reverse_eq]
    exact hall ⟨a, by omega⟩ ⟨b, by omega⟩ hab
  have h2 : SameManacher exampleRsgString exampleRsgOptimal := by
    rw [sameManacher_iff_palindrome_extract]
    refine ⟨rfl, fun a b hab hb => ?_⟩
    have hb14 : b ≤ 14 := hb
    have ha14 : a ≤ 14 := by omega
    have hall : ∀ (x y : Fin 15), x.1 ≤ y.1 →
        ((exampleRsgString.extract x.1 y.1).reverse = exampleRsgString.extract x.1 y.1 ↔
         (exampleRsgOptimal.extract x.1 y.1).reverse = exampleRsgOptimal.extract x.1 y.1) := by
      decide
    rw [List.Palindrome.iff_reverse_eq, List.Palindrome.iff_reverse_eq]
    exact hall ⟨a, by omega⟩ ⟨b, by omega⟩ hab
  refine ⟨h1, h2, by decide, by decide, by decide, ?_⟩
  intro β _ T hT
  have hlen_ex : exampleRsgString.length = 14 := rfl
  have hlen : T.length = 14 := hT.length_eq.symm.trans hlen_ex
  have hpal := (sameManacher_iff_palindrome_extract.mp hT).2
  have hne_pair : ∀ (a b : ℕ) (ha : a < 14) (hb : b < 14) (hab : a < b),
      (exampleRsgString.extract (a + 1) b).Palindrome →
      ¬ (exampleRsgString.extract a (b + 1)).Palindrome →
      T[a]'(by omega) ≠ T[b]'(by omega) := by
    intro a b ha hb hab hp1 hnp heq
    have hTp1 : (T.extract (a + 1) b).Palindrome :=
      (hpal (a + 1) b (by omega) (by omega)).mp hp1
    have hTp2 : (T.extract a (b + 1)).Palindrome := by
      have := (List.palindrome_extract_sub_one_add_one_iff (l := T) (a := a + 1) (b := b)
        (by omega) (by omega) (by omega)).mpr ⟨hTp1, by
          rw [show a + 1 - 1 = a by omega, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega), heq]⟩
      simpa only [show a + 1 - 1 = a by omega] using this
    exact hnp ((hpal a (b + 1) (by omega) (by omega)).mpr hTp2)
  have heq_13 : T[1]'(by omega) = T[3]'(by omega) := by
    have hTp := (hpal 1 4 (by omega) (by omega)).mp (by decide)
    have hidx := (List.palindrome_extract_iff (by omega)).mp hTp 1 le_rfl (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hidx
    exact Option.some.inj hidx
  have heq_17 : T[1]'(by omega) = T[7]'(by omega) := by
    have hTp := (hpal 1 8 (by omega) (by omega)).mp (by decide)
    have hidx := (List.palindrome_extract_iff (by omega)).mp hTp 1 le_rfl (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hidx
    exact Option.some.inj hidx
  have heq_26 : T[2]'(by omega) = T[6]'(by omega) := by
    have hTp := (hpal 1 8 (by omega) (by omega)).mp (by decide)
    have hidx := (List.palindrome_extract_iff (by omega)).mp hTp 2 (by omega) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hidx
    exact Option.some.inj hidx
  have h01 : T[0]'(by omega) ≠ T[1]'(by omega) :=
    hne_pair 0 1 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h02 : T[0]'(by omega) ≠ T[2]'(by omega) :=
    hne_pair 0 2 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h04 : T[0]'(by omega) ≠ T[4]'(by omega) :=
    hne_pair 0 4 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h08 : T[0]'(by omega) ≠ T[8]'(by omega) :=
    hne_pair 0 8 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h12 : T[1]'(by omega) ≠ T[2]'(by omega) :=
    hne_pair 1 2 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h14 : T[1]'(by omega) ≠ T[4]'(by omega) := by
    rw [heq_13]
    exact hne_pair 3 4 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h18 : T[1]'(by omega) ≠ T[8]'(by omega) := by
    rw [heq_17]
    exact hne_pair 7 8 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h24 : T[2]'(by omega) ≠ T[4]'(by omega) :=
    hne_pair 2 4 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h28 : T[2]'(by omega) ≠ T[8]'(by omega) := by
    rw [heq_26]
    exact hne_pair 6 8 (by omega) (by omega) (by omega) (by decide) (by decide)
  have h48 : T[4]'(by omega) ≠ T[8]'(by omega) :=
    hne_pair 4 8 (by omega) (by omega) (by omega) (by decide) (by decide)
  let idxs : Fin 5 → Fin 14 := fun k => match k.1 with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨1, by omega⟩
    | 2 => ⟨2, by omega⟩
    | 3 => ⟨4, by omega⟩
    | _ => ⟨8, by omega⟩
  let f : Fin 5 → β := fun k => T[(idxs k).1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f, idxs] at hab ⊢
    all_goals first
      | exact absurd hab h01 | exact absurd hab.symm h01
      | exact absurd hab h02 | exact absurd hab.symm h02
      | exact absurd hab h04 | exact absurd hab.symm h04
      | exact absurd hab h08 | exact absurd hab.symm h08
      | exact absurd hab h12 | exact absurd hab.symm h12
      | exact absurd hab h14 | exact absurd hab.symm h14
      | exact absurd hab h18 | exact absurd hab.symm h18
      | exact absurd hab h24 | exact absurd hab.symm h24
      | exact absurd hab h28 | exact absurd hab.symm h28
      | exact absurd hab h48 | exact absurd hab.symm h48
  have hsub : Finset.univ.image f ⊆ T.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

end Papers.arxiv_2507_13671
