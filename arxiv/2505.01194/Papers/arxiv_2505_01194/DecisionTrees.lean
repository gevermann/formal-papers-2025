module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2505_01194.PlanarGeometry

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Decision Trees, Hull/Witness Lists, and Universal Lower Bound (`arXiv:2505.01194`, Sections 2–3)

Formalization of hull lists, witness lists, abstract/oblivious/clairvoyant decision trees (built on
`Cslib.DecisionTree`), comparison-based convex hull algorithms, $V(P, W)$ and $V_{\max}(P)$,
multilinear test functions (Definition 3.1 of Afshani–Barbay–Chan 2009), and the universal lower
bound theorem (`theo:algo_lower_bound`).

## Main definitions

* `Papers.arxiv_2505_01194.PointArray`, `Papers.arxiv_2505_01194.InputArray`: ordered arrays
  $I_P \in \mathbb{I}_P$ representing a planar point set $P$.
* `Papers.arxiv_2505_01194.IsHullList`, `Papers.arxiv_2505_01194.hullLists`: hull lists $H$
  and $\mathrm{HL}(P)$ (`main.tex:228-231`, `main.tex:669-671`).
* `Papers.arxiv_2505_01194.WitnessList`, `Papers.arxiv_2505_01194.IsWitnessList`: witness
  lists $W \in \mathbb{Z}^{n \times 3}$ (`main.tex:231-235`).
* `Papers.arxiv_2505_01194.validInputs`, `Papers.arxiv_2505_01194.vMax`: $V(P, W)$ and
  $V_{\max}(P)$ (`main.tex:367-376`).
* `Papers.arxiv_2505_01194.AbstractDecisionTree`,
  `Papers.arxiv_2505_01194.IsObliviousDecisionTree`,
  `Papers.arxiv_2505_01194.IsClairvoyantDecisionTree`: $\mathcal{T}_n^O$ and $\mathcal{T}_P^C$
  (`main.tex:243-285`).
* `Papers.arxiv_2505_01194.ComparisonAlgorithm`, `Papers.arxiv_2505_01194.IsCorrectAlgorithm`:
  correct comparison-based algorithms $\mathcal{A}$ (`def:correct`, `main.tex:249-253`).
* `Papers.arxiv_2505_01194.IsMultilinearFunction`: multilinear test functions (Definition 3.1 of
  Afshani–Barbay–Chan 2009, `main.tex:300-305`).

## Main results

* `Papers.arxiv_2505_01194.card_hullLists`, `Papers.arxiv_2505_01194.card_hullLists_le`:
  $|\mathrm{HL}(P)| = n! / (n - k)! \le n^k$ (`main.tex:669-671`).
* `Papers.arxiv_2505_01194.minObliviousHeight_le_worstCase`: Observation (`main.tex:265-270`).
* `Papers.arxiv_2505_01194.minClairvoyantHeight_le_universal`: Observation
  (`obs:lower_bound_decision_tree`, `main.tex:287-294`).
* `Papers.arxiv_2505_01194.universal_lower_bound`: Theorem (`theo:algo_lower_bound`,
  `main.tex:379-384`).
-/

public section

namespace Papers.arxiv_2505_01194

open Cslib

/-- An ordered array of `n` planar points. -/
abbrev PointArray (n : ℕ) : Type := Fin n → Point2D

/-- An ordered input array $I_P \in \mathbb{I}_P$ storing the elements of `P` without duplicates. -/
abbrev InputArray (P : Finset Point2D) : Type := Fin P.card ≃ P

/-- View an `InputArray P` as a `PointArray P.card`. -/
@[expose] def InputArray.toPointArray {P : Finset Point2D} (I : InputArray P) :
    PointArray P.card :=
  fun i ↦ (I i).1

/-- Coordinate value of `InputArray.toPointArray`. -/
theorem InputArray.toPointArray_eq_val {P : Finset Point2D} (I : InputArray P) (i : Fin P.card) :
    I.toPointArray i = (I i).1 := rfl

theorem InputArray.toPointArray_injective {P : Finset Point2D} (I : InputArray P) :
    Function.Injective I.toPointArray := fun _ _ h ↦ I.injective (Subtype.ext h)

theorem InputArray.toPointArray_mem {P : Finset Point2D} (I : InputArray P) (i : Fin P.card) :
    I.toPointArray i ∈ P :=
  (I i).2

theorem card_inputArray (P : Finset Point2D) :
    Fintype.card (InputArray P) = Nat.factorial P.card := by
  classical
  have e : P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  calc Fintype.card (InputArray P)
      = Fintype.card (Fin P.card ≃ Fin P.card) :=
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e)
    _ = Nat.factorial P.card := by rw [Fintype.card_perm, Fintype.card_fin]

/-- A witness list $W \in \mathbb{Z}^{n \times 3}$ (`main.tex:231-235`, `main.tex:367-368`). -/
abbrev WitnessList (n : ℕ) : Type := Fin n → ℤ × ℤ × ℤ

/-- Output of a convex hull algorithm on `n` points: a hull list of indices and a witness list. -/
abbrev HullOutput (n : ℕ) : Type := List (Fin n) × WitnessList n

/-- A list of indices `H` is a *hull list* of `I` for `P` if mapping `I` over `H` yields the
canonical clockwise cyclic hull order `canonicalHullOrder P` (`main.tex:230-231`). -/
def IsHullList {n : ℕ} (P : Finset Point2D) (I : PointArray n) (H : List (Fin n)) : Prop :=
  H.map I = canonicalHullOrder P

theorem isHullList_iff {n : ℕ} {P : Finset Point2D} {I : PointArray n} {H : List (Fin n)} :
    IsHullList P I H ↔ H.map I = canonicalHullOrder P := Iff.rfl

/-- The unique hull list associated to an input array `I : InputArray P`. -/
noncomputable def canonicalHullList {P : Finset Point2D} (I : InputArray P) : List (Fin P.card) :=
  (canonicalHullOrder P).attach.map
    fun x ↦ I.symm ⟨x.1, hullVertices_subset P (mem_canonicalHullOrder_iff.mp x.2)⟩

theorem isHullList_canonicalHullList {P : Finset Point2D} (I : InputArray P) :
    IsHullList P I.toPointArray (canonicalHullList I) := by
  rw [isHullList_iff, canonicalHullList, List.map_map]
  have hfn : (I.toPointArray ∘
      fun x : {p // p ∈ canonicalHullOrder P} ↦
        I.symm ⟨x.1, hullVertices_subset P (mem_canonicalHullOrder_iff.mp x.2)⟩) =
      fun x ↦ x.1 := by
    funext x
    simp [InputArray.toPointArray]
  rw [hfn]
  simp

theorem isHullList_unique {P : Finset Point2D} {I : InputArray P} {H : List (Fin P.card)}
    (hH : IsHullList P I.toPointArray H) : H = canonicalHullList I := by
  have h1 := isHullList_canonicalHullList I
  rw [isHullList_iff] at hH h1
  exact List.map_injective_iff.mpr I.toPointArray_injective (hH.trans h1.symm)

theorem canonicalHullList_nodup {P : Finset Point2D} (I : InputArray P) :
    (canonicalHullList I).Nodup := by
  have h := canonicalHullOrder_nodup P
  rw [← isHullList_iff.mp (isHullList_canonicalHullList I)] at h
  exact List.Nodup.of_map _ h

theorem canonicalHullList_length {P : Finset Point2D} (I : InputArray P) :
    (canonicalHullList I).length = (hullVertices P).card := by
  have h := length_canonicalHullOrder P
  rw [← isHullList_iff.mp (isHullList_canonicalHullList I), List.length_map] at h
  exact h

/-- The set $\mathrm{HL}(P)$ of all hull lists realized by inputs in $\mathbb{I}_P$
(`main.tex:669-671`). -/
noncomputable def hullLists (P : Finset Point2D) : Finset (List (Fin P.card)) := by
  classical
  exact Finset.univ.image (canonicalHullList (P := P))

theorem mem_hullLists_iff {P : Finset Point2D} {H : List (Fin P.card)} :
    H ∈ hullLists P ↔ ∃ I : InputArray P, IsHullList P I.toPointArray H := by
  classical
  simp only [hullLists, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I, isHullList_canonicalHullList I⟩
  · rintro ⟨I, hH⟩
    exact ⟨I, (isHullList_unique hH).symm⟩

/-- Exact cardinality of $\mathrm{HL}(P)$: $|\mathrm{HL}(P)| = n! / (n - k)!$ where $n = |P|$ and
$k = |\mathrm{ch}(P)|$ (`main.tex:670`). -/
theorem card_hullLists (P : Finset Point2D) :
    (hullLists P).card = Nat.factorial P.card / Nat.factorial (P.card - (hullVertices P).card) := by
  classical
  let k := (hullVertices P).card
  let n := P.card
  have hkn : k ≤ n := Finset.card_le_card (hullVertices_subset P)
  have hcard_emb : Fintype.card (Fin k ↪ Fin n) = Nat.factorial n / Nat.factorial (n - k) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_div hkn]
  rw [← hcard_emb, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  let toEmb : {H // H ∈ hullLists P} → (Fin k ↪ Fin n) := fun ⟨H, hH⟩ ↦
    let hI := (mem_hullLists_iff.mp hH).choose_spec
    have hlen : H.length = k := by
      rw [isHullList_unique hI]; exact canonicalHullList_length _
    have hnd : H.Nodup := by
      rw [isHullList_unique hI]; exact canonicalHullList_nodup _
    ⟨fun i ↦ H[i.1]'(by omega), fun i j hij ↦ by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨i.1, by omega⟩ : Fin H.length) = ⟨j.1, by omega⟩ :=
        hinj (by simpa using hij)
      exact Fin.ext (Fin.mk.inj hfin)⟩
  refine Equiv.ofBijective toEmb ⟨?_, ?_⟩
  · rintro ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ heq
    apply Subtype.ext
    have hlen₁ : H₁.length = k := by
      rw [isHullList_unique (mem_hullLists_iff.mp hH₁).choose_spec]
      exact canonicalHullList_length _
    have hlen₂ : H₂.length = k := by
      rw [isHullList_unique (mem_hullLists_iff.mp hH₂).choose_spec]
      exact canonicalHullList_length _
    refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_
    have hfun := congr_arg (fun f : Fin k ↪ Fin n ↦ f ⟨i, hlen₁ ▸ hi₁⟩) heq
    exact hfun
  · intro f
    have hlen_c : (canonicalHullOrder P).length = k := length_canonicalHullOrder P
    have hnd_c : (canonicalHullOrder P).Nodup := canonicalHullOrder_nodup P
    let fRange : Finset (Fin n) := Finset.univ.image f
    let fComp : Finset (Fin n) := Finset.univ \ fRange
    let pComp : Finset Point2D := P \ hullVertices P
    have hcard_fRange : fRange.card = k := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hcard_fComp : fComp.card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_fRange]
    have hcard_pComp : pComp.card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hullVertices_subset P)]
    have hcompEquiv : {i : Fin n // i ∈ fComp} ≃ {p : Point2D // p ∈ pComp} :=
      Fintype.equivOfCardEq (by simp [hcard_fComp, hcard_pComp])
    let hullIdx : Fin k ≃ {p : Point2D // p ∈ hullVertices P} :=
      Equiv.ofBijective
        (fun i ↦ ⟨(canonicalHullOrder P)[i.1]'(hlen_c.symm ▸ i.2),
          mem_canonicalHullOrder_iff.mp (List.getElem_mem _)⟩)
        ⟨fun i j hij ↦ by
          have hinj := List.nodup_iff_injective_getElem.mp hnd_c
          have hfin : (⟨i.1, hlen_c.symm ▸ i.2⟩ : Fin (canonicalHullOrder P).length) =
              ⟨j.1, hlen_c.symm ▸ j.2⟩ := hinj (congrArg Subtype.val hij)
          exact Fin.ext (Fin.mk.inj hfin),
         fun ⟨p, hp⟩ ↦ by
          obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (mem_canonicalHullOrder_iff.mpr hp)
          exact ⟨⟨i, hlen_c ▸ hi⟩, Subtype.ext hpi⟩⟩
    let rangeEquiv : {i : Fin n // i ∈ fRange} ≃ Fin k :=
      (Equiv.subtypeEquivRight fun i ↦ by
        simp only [fRange, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]).trans
        (Equiv.ofInjective f f.injective).symm
    let I_fun : Fin n → P := fun i ↦
      if hi : i ∈ fRange then
        ⟨(hullIdx (rangeEquiv ⟨i, hi⟩)).1, hullVertices_subset P (hullIdx (rangeEquiv ⟨i, hi⟩)).2⟩
      else
        have hic : i ∈ fComp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        ⟨(hcompEquiv ⟨i, hic⟩).1, (Finset.mem_sdiff.mp (hcompEquiv ⟨i, hic⟩).2).1⟩
    have hI_inj : Function.Injective I_fun := by
      intro i j hij
      have hval := congrArg Subtype.val hij
      simp only [I_fun] at hval
      split_ifs at hval with hi hj hj
      · have h1 : hullIdx (rangeEquiv ⟨i, hi⟩) = hullIdx (rangeEquiv ⟨j, hj⟩) := Subtype.ext hval
        have h2 := rangeEquiv.injective (hullIdx.injective h1)
        exact congrArg Subtype.val h2
      · have hmem1 : (hullIdx (rangeEquiv ⟨i, hi⟩)).1 ∈ hullVertices P := (hullIdx _).2
        have hmem2 := (Finset.mem_sdiff.mp (hcompEquiv ⟨j,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
        exact absurd (hval ▸ hmem1) hmem2
      · have hmem1 := (Finset.mem_sdiff.mp (hcompEquiv ⟨i,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
        have hmem2 : (hullIdx (rangeEquiv ⟨j, hj⟩)).1 ∈ hullVertices P := (hullIdx _).2
        exact absurd (hval.symm ▸ hmem2) hmem1
      · have h1 : hcompEquiv ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ =
            hcompEquiv ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩ := Subtype.ext hval
        exact congrArg Subtype.val (hcompEquiv.injective h1)
    let I : InputArray P := Equiv.ofBijective I_fun
      ((Fintype.bijective_iff_injective_and_card I_fun).mpr
        ⟨hI_inj, by simp [n]⟩)
    let H : List (Fin n) := List.ofFn f
    have hH_hull : IsHullList P I.toPointArray H := by
      rw [isHullList_iff, List.map_ofFn]
      refine List.ext_getElem (by simp [hlen_c]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn, Function.comp_apply, InputArray.toPointArray, I,
        Equiv.ofBijective_apply, I_fun]
      have hfi : f ⟨i, hlen_c ▸ hi₂⟩ ∈ fRange := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [dite_eq_left hfi]
      have hrf : rangeEquiv ⟨f ⟨i, hlen_c ▸ hi₂⟩, hfi⟩ = ⟨i, hlen_c ▸ hi₂⟩ := by
        apply (Equiv.ofInjective f f.injective).injective
        apply Subtype.ext
        simp [rangeEquiv]
      rw [hrf]
      rfl
    refine ⟨⟨H, mem_hullLists_iff.mpr ⟨I, hH_hull⟩⟩, ?_⟩
    ext i
    simp [toEmb, H]

theorem card_hullLists_le (P : Finset Point2D) :
    (hullLists P).card ≤ P.card ^ (hullVertices P).card := by
  rw [card_hullLists, ← Nat.descFactorial_eq_div (Finset.card_le_card (hullVertices_subset P))]
  exact Nat.descFactorial_le_pow P.card (hullVertices P).card

/-- A witness list $W \in \mathbb{Z}^{n \times 3}$ is valid for `I` on `P` (`main.tex:231-235`) if:
- `W i = (-1, -1, -1)` whenever `I i ∈ hullVertices P`, and
- otherwise `W i = (a, b, c)` for valid indices `a, b, c : Fin n` forming a witness triangle for
  `I i` in `P`. -/
def IsWitnessList {n : ℕ} (P : Finset Point2D) (I : PointArray n) (W : WitnessList n) : Prop :=
  ∀ i : Fin n,
    (I i ∈ hullVertices P → W i = (-1, -1, -1)) ∧
    (I i ∉ hullVertices P →
      ∃ a b c : Fin n, W i = ((a.val : ℤ), (b.val : ℤ), (c.val : ℤ)) ∧
        IsTriangleWitness P (I i) (I a) (I b) (I c))

theorem isWitnessList_iff {n : ℕ} {P : Finset Point2D} {I : PointArray n} {W : WitnessList n} :
    IsWitnessList P I W ↔
      ∀ i : Fin n,
        (I i ∈ hullVertices P → W i = (-1, -1, -1)) ∧
        (I i ∉ hullVertices P →
          ∃ a b c : Fin n, W i = ((a.val : ℤ), (b.val : ℤ), (c.val : ℤ)) ∧
            IsTriangleWitness P (I i) (I a) (I b) (I c)) := Iff.rfl

/-- Every input array `I : InputArray P` for a general-position set `P` admits at least one valid
witness list (consequence of Observation `notMem_frontier_iff_exists_witness`). -/
theorem exists_isWitnessList {P : Finset Point2D} (hP : InGeneralPosition P) (I : InputArray P) :
    ∃ W : WitnessList P.card, IsWitnessList P I.toPointArray W := by
  classical
  have hpt : ∀ i : Fin P.card, ∃ t : ℤ × ℤ × ℤ,
      (I.toPointArray i ∈ hullVertices P → t = (-1, -1, -1)) ∧
      (I.toPointArray i ∉ hullVertices P →
        ∃ a b c : Fin P.card, t = ((a.val : ℤ), (b.val : ℤ), (c.val : ℤ)) ∧
          IsTriangleWitness P (I.toPointArray i) (I.toPointArray a) (I.toPointArray b)
            (I.toPointArray c)) := by
    intro i
    by_cases hmem : I.toPointArray i ∈ hullVertices P
    · exact ⟨(-1, -1, -1), fun _ ↦ rfl, fun h ↦ absurd hmem h⟩
    · have hnf : I.toPointArray i ∉ frontier (convexHullRegion P) := fun hfr ↦
        hmem (mem_hullVertices_iff.mpr ⟨I.toPointArray_mem i, hfr⟩)
      obtain ⟨a, b, c, hw⟩ := (notMem_frontier_iff_exists_witness hP (I.toPointArray_mem i)).mp hnf
      rcases isTriangleWitness_iff.mp hw with ⟨haP, hbP, hcP, hint⟩
      let ia := I.symm ⟨a, haP⟩
      let ib := I.symm ⟨b, hbP⟩
      let ic := I.symm ⟨c, hcP⟩
      refine ⟨((ia.val : ℤ), (ib.val : ℤ), (ic.val : ℤ)), fun h ↦ absurd h hmem, fun _ ↦ ?_⟩
      refine ⟨ia, ib, ic, rfl, isTriangleWitness_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · simpa [InputArray.toPointArray, ia] using haP
      · simpa [InputArray.toPointArray, ib] using hbP
      · simpa [InputArray.toPointArray, ic] using hcP
      · simpa [InputArray.toPointArray, ia, ib, ic] using hint
  exact ⟨fun i ↦ (hpt i).choose, fun i ↦ (hpt i).choose_spec⟩

/-- $V(P, W) := \{ I_P \in \mathbb{I}_P \mid W \text{ is a witness list of } I_P \}$
(`main.tex:367-371`). -/
noncomputable def validInputs (P : Finset Point2D) (W : WitnessList P.card) :
    Finset (InputArray P) := by
  classical
  exact Finset.univ.filter (fun I ↦ IsWitnessList P I.toPointArray W)

theorem mem_validInputs_iff {P : Finset Point2D} {W : WitnessList P.card} {I : InputArray P} :
    I ∈ validInputs P W ↔ IsWitnessList P I.toPointArray W := by
  classical
  simp [validInputs]

/-- $V_{\max}(P) := \max_{W \in \mathbb{Z}^{n \times 3}} |V(P, W)|$ (`main.tex:373-375`). -/
noncomputable def vMax (P : Finset Point2D) : ℕ :=
  sSup (Set.range fun W : WitnessList P.card ↦ (validInputs P W).card)

theorem card_validInputs_le_vMax (P : Finset Point2D) (W : WitnessList P.card) :
    (validInputs P W).card ≤ vMax P := by
  refine le_csSup ?_ ⟨W, rfl⟩
  refine ⟨Nat.factorial P.card, ?_⟩
  rintro _ ⟨W', rfl⟩
  calc (validInputs P W').card ≤ Fintype.card (InputArray P) := Finset.card_le_univ _
    _ = Nat.factorial P.card := card_inputArray P

theorem exists_validInputs_eq_vMax (P : Finset Point2D) :
    ∃ W : WitnessList P.card, (validInputs P W).card = vMax P := by
  have hne : (Set.range fun W : WitnessList P.card ↦ (validInputs P W).card).Nonempty :=
    ⟨(validInputs P (fun _ ↦ (-1, -1, -1))).card, ⟨fun _ ↦ (-1, -1, -1), rfl⟩⟩
  have hbdd : BddAbove (Set.range fun W : WitnessList P.card ↦ (validInputs P W).card) := by
    refine ⟨Nat.factorial P.card, ?_⟩
    rintro _ ⟨W', rfl⟩
    calc (validInputs P W').card ≤ Fintype.card (InputArray P) := Finset.card_le_univ _
      _ = Nat.factorial P.card := card_inputArray P
  exact Nat.sSup_mem hne hbdd

theorem vMax_le_factorial (P : Finset Point2D) : vMax P ≤ Nat.factorial P.card := by
  rcases exists_validInputs_eq_vMax P with ⟨W, hW⟩
  rw [← hW]
  calc (validInputs P W).card ≤ Fintype.card (InputArray P) := Finset.card_le_univ _
    _ = Nat.factorial P.card := card_inputArray P

theorem vMax_pos {P : Finset Point2D} (hP : InGeneralPosition P) : 0 < vMax P := by
  classical
  let e : InputArray P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  obtain ⟨W, hW⟩ := exists_isWitnessList hP e
  have hpos : 0 < (validInputs P W).card :=
    Finset.card_pos.mpr ⟨e, mem_validInputs_iff.mpr hW⟩
  exact hpos.trans_le (card_validInputs_le_vMax P W)

/-! ### Abstract, Oblivious, and Clairvoyant Decision Trees (Built on `Cslib.DecisionTree`) -/

/-- An abstract decision tree (`main.tex:244-245`): binary tree with unlabeled internal nodes
(`Unit`) and leaves storing `(H, W) : HullOutput n`, reusing `Cslib.DecisionTree`. -/
abbrev AbstractDecisionTree (n : ℕ) : Type := DecisionTree Unit (HullOutput n)

/-- The list of all leaf outputs of a decision tree. -/
@[expose] def leavesList {ι β : Type*} : DecisionTree ι β → List β
  | .leaf b => [b]
  | .node _ l r => leavesList l ++ leavesList r

theorem length_leavesList {ι β : Type*} (T : DecisionTree ι β) :
    (leavesList T).length = T.leafCount := by
  induction T with
  | leaf => rfl
  | node _ l r ihl ihr =>
    simp [leavesList, DecisionTree.leafCount, ihl, ihr]

theorem length_leavesList_le_two_pow_depth {ι β : Type*} (T : DecisionTree ι β) :
    (leavesList T).length ≤ 2 ^ T.depth := by
  rw [length_leavesList]
  exact T.leafCount_le_two_pow_depth

/-- An oblivious decision tree $T \in \mathcal{T}_n^O$ (`main.tex:246-247`). -/
def IsObliviousDecisionTree (n : ℕ) (T : AbstractDecisionTree n) : Prop :=
  ∀ (P : Finset Point2D), InGeneralPosition P → ∀ I : Fin n ≃ P,
    ∃ out ∈ leavesList T,
      IsHullList P (fun i ↦ (I i).1) out.1 ∧ IsWitnessList P (fun i ↦ (I i).1) out.2

/-- A clairvoyant decision tree $T \in \mathcal{T}_P^C$ (`main.tex:283-285`). -/
def IsClairvoyantDecisionTree (P : Finset Point2D) (T : AbstractDecisionTree P.card) : Prop :=
  ∀ I : InputArray P,
    ∃ out ∈ leavesList T, IsHullList P I.toPointArray out.1 ∧ IsWitnessList P I.toPointArray out.2

/-- Minimum height across all oblivious decision trees in $\mathcal{T}_n^O$. -/
noncomputable def minObliviousHeight (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ T : AbstractDecisionTree n, IsObliviousDecisionTree n T ∧ T.depth = d}

/-- Minimum height across all clairvoyant decision trees in $\mathcal{T}_P^C$. -/
noncomputable def minClairvoyantHeight (P : Finset Point2D) : ℕ :=
  sInf {d : ℕ | ∃ T : AbstractDecisionTree P.card, IsClairvoyantDecisionTree P T ∧ T.depth = d}

/-- A concrete binary query decision tree on `PointArray n`, where each internal node evaluates a
binary test `q : PointArray n → Bool`. -/
abbrev QueryDecisionTree (n : ℕ) : Type := DecisionTree (PointArray n → Bool) (HullOutput n)

/-- Evaluate a `QueryDecisionTree n` on a point array `I`. -/
@[expose] def evalQuery {n : ℕ} (T : QueryDecisionTree n) (I : PointArray n) : HullOutput n :=
  T.eval (fun q ↦ q I)

/-- Evaluation formula for `evalQuery`. -/
theorem evalQuery_eq_eval {n : ℕ} (T : QueryDecisionTree n) (I : PointArray n) :
    evalQuery T I = T.eval (fun q ↦ q I) := rfl

/-- Number of binary tests performed by `T` along the root-to-leaf path on input `I`. -/
@[expose] def queryPathLength {n : ℕ} (T : QueryDecisionTree n) (I : PointArray n) : ℕ :=
  (T.path (fun q ↦ q I)).length

theorem queryPathLength_leaf {n : ℕ} (b : HullOutput n) (I : PointArray n) :
    queryPathLength (.leaf b) I = 0 := rfl

theorem queryPathLength_node {n : ℕ} (q : PointArray n → Bool) (l r : QueryDecisionTree n)
    (I : PointArray n) :
    queryPathLength (.node q l r) I =
      (if q I then queryPathLength r I else queryPathLength l I) + 1 := by
  simp only [queryPathLength, DecisionTree.path, List.length_cons]
  cases q I <;> rfl

/-- Prune a query decision tree `T` to the inputs in `X`, stripping internal nodes and collapsing
unreachable branches so that the resulting abstract decision tree has depth bounded by the maximum
path length on `X`. -/
noncomputable def pruneTree {n : ℕ} :
    QueryDecisionTree n → Set (PointArray n) → AbstractDecisionTree n
  | .leaf b, _ => .leaf b
  | .node q l r, X => by
    classical
    exact if ∃ x ∈ X, q x = false then
      if ∃ x ∈ X, q x = true then
        .node () (pruneTree l {x ∈ X | q x = false}) (pruneTree r {x ∈ X | q x = true})
      else
        pruneTree l {x ∈ X | q x = false}
    else
      pruneTree r {x ∈ X | q x = true}

theorem evalQuery_mem_leavesList_pruneTree {n : ℕ} (T : QueryDecisionTree n)
    {X : Set (PointArray n)} {I : PointArray n} (hI : I ∈ X) :
    evalQuery T I ∈ leavesList (pruneTree T X) := by
  induction T generalizing X with
  | leaf b => simp [evalQuery, pruneTree, leavesList]
  | node q l r ihl ihr =>
    classical
    unfold pruneTree
    simp only [evalQuery, DecisionTree.eval_node]
    split_ifs with hf ht
    · simp only [leavesList, List.mem_append]
      cases hq : q I
      · exact Or.inl (ihl ⟨hI, hq⟩)
      · exact Or.inr (ihr ⟨hI, hq⟩)
    · have hqf : q I = false := by
        cases hq : q I
        · rfl
        · exact absurd ⟨I, hI, hq⟩ ht
      rw [hqf, Bool.cond_false]
      exact ihl ⟨hI, hqf⟩
    · have hqt : q I = true := by
        cases hq : q I
        · exact absurd ⟨I, hI, hq⟩ hf
        · rfl
      rw [hqt, Bool.cond_true]
      exact ihr ⟨hI, hqt⟩

theorem depth_pruneTree_le {n : ℕ} (T : QueryDecisionTree n) {X : Set (PointArray n)} {M : ℕ}
    (hM : ∀ I ∈ X, queryPathLength T I ≤ M) : (pruneTree T X).depth ≤ M := by
  induction T generalizing X M with
  | leaf b => simp [pruneTree]
  | node q l r ihl ihr =>
    classical
    unfold pruneTree
    split_ifs with hf ht
    · rcases hf with ⟨x₀, hx₀, _⟩
      have hMpos : 1 ≤ M := by
        have hle := hM x₀ hx₀
        rw [queryPathLength_node] at hle
        omega
      simp only [DecisionTree.depth_node]
      have hl : (pruneTree l {x ∈ X | q x = false}).depth ≤ M - 1 := by
        refine ihl (fun I ⟨hIX, hq⟩ ↦ ?_)
        have hle := hM I hIX
        rw [queryPathLength_node, hq] at hle
        simp only [Bool.false_eq_true, ↓reduceIte] at hle
        omega
      have hr : (pruneTree r {x ∈ X | q x = true}).depth ≤ M - 1 := by
        refine ihr (fun I ⟨hIX, hq⟩ ↦ ?_)
        have hle := hM I hIX
        rw [queryPathLength_node, hq] at hle
        simp only [↓reduceIte] at hle
        omega
      omega
    · refine ihl (fun I ⟨hIX, hq⟩ ↦ ?_)
      have hle := hM I hIX
      rw [queryPathLength_node, hq] at hle
      simp only [Bool.false_eq_true, ↓reduceIte] at hle
      omega
    · refine ihr (fun I ⟨hIX, hq⟩ ↦ ?_)
      have hle := hM I hIX
      rw [queryPathLength_node, hq] at hle
      simp only [↓reduceIte] at hle
      omega

/-- A comparison-based convex hull algorithm (`main.tex:238-241`): for each input size `n`, a binary
query decision tree `tree n` together with its running time `runtime n I`, which is at least `n`
(reading the input, `main.tex:386`) and at least the number of binary tests executed along the path
(`main.tex:265-294`). -/
structure ComparisonAlgorithm where
  /-- Binary query decision tree for inputs of size `n`. -/
  tree : (n : ℕ) → QueryDecisionTree n
  /-- Running time $\rho(A, I_P)$ on an input array of size `n`. -/
  runtime : (n : ℕ) → PointArray n → ℕ
  /-- Every algorithm spends at least `n` steps reading its `n` input points. -/
  input_le_runtime : ∀ n I, n ≤ runtime n I
  /-- Each executed binary test takes at least one unit of time. -/
  pathLength_le_runtime : ∀ n I, queryPathLength (tree n) I ≤ runtime n I

/-- **Definition (`def:correct`, `main.tex:249-253`)**: A comparison-based algorithm `A` is
*correct* if for every general-position planar point set `P` and every input ordering
`I : Fin n ≃ P`, `A` outputs a valid hull list and witness list of `I`. -/
def IsCorrectAlgorithm (A : ComparisonAlgorithm) : Prop :=
  ∀ (n : ℕ) (P : Finset Point2D), InGeneralPosition P → ∀ I : Fin n ≃ P,
    let out := evalQuery (A.tree n) (fun i ↦ (I i).1)
    IsHullList P (fun i ↦ (I i).1) out.1 ∧ IsWitnessList P (fun i ↦ (I i).1) out.2

/-- Characterization of `IsCorrectAlgorithm`. -/
theorem isCorrectAlgorithm_iff {A : ComparisonAlgorithm} :
    IsCorrectAlgorithm A ↔
      ∀ (n : ℕ) (P : Finset Point2D), InGeneralPosition P → ∀ I : Fin n ≃ P,
        let out := evalQuery (A.tree n) (fun i ↦ (I i).1)
        IsHullList P (fun i ↦ (I i).1) out.1 ∧ IsWitnessList P (fun i ↦ (I i).1) out.2 := by
  rfl

/-- Universal running time $\mathrm{universal}(A, P) := \max_{I_P \in \mathbb{I}_P} \rho(A, I_P)$
(`main.tex:277-280`). -/
noncomputable def universalRuntime (A : ComparisonAlgorithm) (P : Finset Point2D) : ℕ :=
  Finset.univ.sup (fun I : InputArray P ↦ A.runtime P.card I.toPointArray)

theorem runtime_le_universalRuntime (A : ComparisonAlgorithm) (P : Finset Point2D)
    (I : InputArray P) : A.runtime P.card I.toPointArray ≤ universalRuntime A P :=
  Finset.le_sup (f := fun J : InputArray P ↦ A.runtime P.card J.toPointArray) (Finset.mem_univ I)

theorem universalRuntime_le_iff {A : ComparisonAlgorithm} {P : Finset Point2D} {M : ℕ} :
    universalRuntime A P ≤ M ↔ ∀ I : InputArray P, A.runtime P.card I.toPointArray ≤ M := by
  simp [universalRuntime]

theorem card_le_universalRuntime (A : ComparisonAlgorithm) (P : Finset Point2D) :
    P.card ≤ universalRuntime A P := by
  classical
  let e : InputArray P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  exact (A.input_le_runtime P.card e.toPointArray).trans (runtime_le_universalRuntime A P e)

/-- Worst-case running time $\mathrm{worst\text{-}case}(A, n) := \sup_{P \in \mathbb{P}_n}
\mathrm{universal}(A, P)$ in `ENat` (`main.tex:257-260`). -/
noncomputable def worstCaseRuntime (A : ComparisonAlgorithm) (n : ℕ) : ENat :=
  ⨆ (P : Finset Point2D) (_ : P.card = n) (_ : InGeneralPosition P), (universalRuntime A P : ENat)

/-- Every correct comparison-based algorithm yields an oblivious decision tree in $\mathcal{T}_n^O$
(`def:correct`, `main.tex:252`). -/
theorem IsCorrectAlgorithm.exists_obliviousDecisionTree {A : ComparisonAlgorithm}
    (hA : IsCorrectAlgorithm A) (n : ℕ) :
    ∃ T : AbstractDecisionTree n, IsObliviousDecisionTree n T := by
  let X : Set (PointArray n) :=
    {x | ∃ (P : Finset Point2D), InGeneralPosition P ∧
      ∃ I : Fin n ≃ P, x = fun i ↦ (I i).1}
  refine ⟨pruneTree (A.tree n) X, fun P hgen I ↦ ?_⟩
  have hmem : (fun i ↦ (I i).1) ∈ X := ⟨P, hgen, I, rfl⟩
  exact ⟨evalQuery (A.tree n) (fun i ↦ (I i).1),
    evalQuery_mem_leavesList_pruneTree (A.tree n) hmem, hA n P hgen I⟩

/-- **Observation (Section 2, `main.tex:265-270`)**: For any correct algorithm `A` and input size
`n`, `worstCaseRuntime A n` is lower bounded by `minObliviousHeight n`. -/
theorem minObliviousHeight_le_worstCase {A : ComparisonAlgorithm} (hA : IsCorrectAlgorithm A)
    (n : ℕ) : (minObliviousHeight n : ENat) ≤ worstCaseRuntime A n := by
  cases hw : worstCaseRuntime A n with
  | top => exact le_top
  | coe M =>
    norm_cast
    let X : Set (PointArray n) :=
      {x | ∃ (P : Finset Point2D), InGeneralPosition P ∧
        ∃ I : Fin n ≃ P, x = fun i ↦ (I i).1}
    let T := pruneTree (A.tree n) X
    have hT_obliv : IsObliviousDecisionTree n T := fun P hgen I ↦
      ⟨evalQuery (A.tree n) (fun i ↦ (I i).1),
        evalQuery_mem_leavesList_pruneTree (A.tree n) ⟨P, hgen, I, rfl⟩,
        hA n P hgen I⟩
    have hdepth : T.depth ≤ M := by
      refine depth_pruneTree_le (A.tree n) fun x hx ↦ ?_
      rcases hx with ⟨P, hgen, I, rfl⟩
      have hcard : P.card = n := by
        simpa [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr I).symm
      subst hcard
      have hle_u : (universalRuntime A P : ENat) ≤ (M : ENat) := by
        rw [← hw]
        exact le_iSup_of_le P (le_iSup_of_le rfl (le_iSup_of_le hgen le_rfl))
      have hle_M : universalRuntime A P ≤ M := Nat.cast_le.mp hle_u
      exact (A.pathLength_le_runtime P.card (InputArray.toPointArray I)).trans
        ((runtime_le_universalRuntime A P I).trans hle_M)
    have hmem : T.depth ∈ {d : ℕ | ∃ T' : AbstractDecisionTree n,
        IsObliviousDecisionTree n T' ∧ T'.depth = d} := ⟨T, hT_obliv, rfl⟩
    exact (Nat.sInf_le hmem).trans hdepth

/-- **Observation (`obs:lower_bound_decision_tree`, `main.tex:287-294`)**: For any planar point
set `P` in general position and any correct algorithm `A`, `universalRuntime A P` is lower bounded
by `minClairvoyantHeight P`. -/
theorem minClairvoyantHeight_le_universal {A : ComparisonAlgorithm} (hA : IsCorrectAlgorithm A)
    {P : Finset Point2D} (hP : InGeneralPosition P) :
    minClairvoyantHeight P ≤ universalRuntime A P := by
  let X : Set (PointArray P.card) := Set.range (InputArray.toPointArray (P := P))
  let T := pruneTree (A.tree P.card) X
  have hT_clair : IsClairvoyantDecisionTree P T := fun I ↦
    ⟨evalQuery (A.tree P.card) I.toPointArray,
      evalQuery_mem_leavesList_pruneTree (A.tree P.card) ⟨I, rfl⟩,
      hA P.card P hP I⟩
  have hdepth : T.depth ≤ universalRuntime A P := by
    refine depth_pruneTree_le (A.tree P.card) fun x hx ↦ ?_
    rcases hx with ⟨I, rfl⟩
    exact (A.pathLength_le_runtime P.card I.toPointArray).trans (runtime_le_universalRuntime A P I)
  have hmem : T.depth ∈ {d : ℕ | ∃ T' : AbstractDecisionTree P.card,
      IsClairvoyantDecisionTree P T' ∧ T'.depth = d} := ⟨T, hT_clair, rfl⟩
  exact (Nat.sInf_le hmem).trans hdepth

/-! ### Universal Lower Bound (`theo:algo_lower_bound`, Section 3) -/

/-- Elementary factorial product inequality: `(n! / (n - k)!) ^ 2 ≥ n ^ k` for `k ≤ n`, avoiding
Stirling's approximation for the `k log n` lower bound. -/
theorem sq_descFactorial_ge_pow {n k : ℕ} (hk : k ≤ n) :
    n ^ k ≤ (Nat.descFactorial n k) ^ 2 := by
  have hprod : Nat.descFactorial n k = ∏ j ∈ Finset.range k, (n - j) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih (by omega), mul_comm]
  rw [hprod, sq]
  have hrev : ∏ j ∈ Finset.range k, (n - j) = ∏ j ∈ Finset.range k, (n - (k - 1 - j)) := by
    refine Finset.prod_bij (fun j _ ↦ k - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      congr 1; omega
  conv_rhs => rhs; rw [hrev]
  rw [← Finset.prod_mul_distrib]
  have hpow : n ^ k = ∏ _j ∈ Finset.range k, n := by simp
  rw [hpow]
  refine Finset.prod_le_prod fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have h1 : n - j = (n - k + 1) + (k - 1 - j) := by omega
  have h2 : n - (k - 1 - j) = (n - k + 1) + j := by omega
  -- Product is ((n-k+1) + (k-1-j)) * ((n-k+1) + j) = (n-k+1)*(n-k+1 + k-1) + j*(k-1-j) ≥ 1 * n!
  have hge1 : 1 ≤ n - k + 1 := by omega
  have hsum : (n - k + 1) + (k - 1 - j) + j = n := by omega
  calc n = 1 * n := (one_mul n).symm
    _ ≤ (n - k + 1) * n := Nat.mul_le_mul_right n hge1
    _ = (n - k + 1) * ((n - k + 1) + j + (k - 1 - j)) := by congr 1; omega
    _ ≤ ((n - k + 1) + (k - 1 - j)) * ((n - k + 1) + j) := by
      have : ((n - k + 1) + (k - 1 - j)) * ((n - k + 1) + j) =
          (n - k + 1) * ((n - k + 1) + j + (k - 1 - j)) + (k - 1 - j) * j := by ring
      omega
    _ = (n - j) * (n - (k - 1 - j)) := by rw [← h1, ← h2]

/-- Lower bound on the height of any clairvoyant decision tree via hull lists
(`main.tex:394-397`). -/
theorem hullList_height_lower_bound {P : Finset Point2D} {T : AbstractDecisionTree P.card}
    (hT : IsClairvoyantDecisionTree P T) :
    (hullVertices P).card * Real.logb 2 P.card ≤ 2 * (T.depth : ℝ) := by
  classical
  by_cases hP0 : P.card = 0
  · have hhv : (hullVertices P).card = 0 :=
      Nat.eq_zero_of_le_zero (hP0 ▸ Finset.card_le_card (hullVertices_subset P))
    simp [hhv]
  have hPpos : 0 < P.card := Nat.pos_of_ne_zero hP0
  -- Every H ∈ hullLists P appears as out.1 for some out ∈ leavesList T.
  have hsub : hullLists P ⊆ (leavesList T).toFinset.image Prod.fst := by
    intro H hH
    rcases mem_hullLists_iff.mp hH with ⟨I, hHI⟩
    rcases hT I with ⟨out, hout_mem, hout_hull, _⟩
    have heq : out.1 = H := (isHullList_unique hout_hull).trans (isHullList_unique hHI).symm
    exact Finset.mem_image.mpr ⟨out, List.mem_toFinset.mpr hout_mem, heq⟩
  have hcard_le : (hullLists P).card ≤ 2 ^ T.depth := by
    calc (hullLists P).card
        ≤ ((leavesList T).toFinset.image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ (leavesList T).toFinset.card := Finset.card_image_le
      _ ≤ (leavesList T).length := List.toFinset_card_le _
      _ ≤ 2 ^ T.depth := length_leavesList_le_two_pow_depth T
  have hdesc : P.card ^ (hullVertices P).card ≤ (2 ^ T.depth) ^ 2 := by
    have hk : (hullVertices P).card ≤ P.card := Finset.card_le_card (hullVertices_subset P)
    have h1 := sq_descFactorial_ge_pow hk
    have h2 : Nat.descFactorial P.card (hullVertices P).card = (hullLists P).card := by
      rw [card_hullLists, Nat.descFactorial_eq_div hk]
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_left hcard_le 2)
  have hreal : ((P.card : ℝ) ^ (hullVertices P).card) ≤ (2 : ℝ) ^ (2 * T.depth) := by
    have : (P.card ^ (hullVertices P).card : ℕ) ≤ 2 ^ (2 * T.depth) := by
      simpa [← pow_mul, mul_comm] using hdesc
    exact_mod_cast this
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < (P.card : ℝ) ^ (hullVertices P).card) hreal
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

/-- Lower bound on the height of any clairvoyant decision tree via `vMax P` (`main.tex:398-402`). -/
theorem vMax_height_lower_bound {P : Finset Point2D} (hP : InGeneralPosition P)
    {T : AbstractDecisionTree P.card} (hT : IsClairvoyantDecisionTree P T) :
    Real.logb 2 ((Nat.factorial P.card : ℝ) / (vMax P : ℝ)) ≤ (T.depth : ℝ) := by
  classical
  -- Every I ∈ InputArray P lies in validInputs P out.2 for some out ∈ leavesList T.
  have hcover : (Finset.univ : Finset (InputArray P)) ⊆
      (leavesList T).toFinset.biUnion (fun out ↦ validInputs P out.2) := by
    intro I _
    rcases hT I with ⟨out, hout_mem, _, hout_wit⟩
    exact Finset.mem_biUnion.mpr ⟨out, List.mem_toFinset.mpr hout_mem,
      mem_validInputs_iff.mpr hout_wit⟩
  have hcard : Nat.factorial P.card ≤ 2 ^ T.depth * vMax P := by
    calc Nat.factorial P.card
        = Fintype.card (InputArray P) := (card_inputArray P).symm
      _ = (Finset.univ : Finset (InputArray P)).card := rfl
      _ ≤ ((leavesList T).toFinset.biUnion (fun out ↦ validInputs P out.2)).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ out ∈ (leavesList T).toFinset, (validInputs P out.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _out ∈ (leavesList T).toFinset, vMax P :=
          Finset.sum_le_sum fun out _ ↦ card_validInputs_le_vMax P out.2
      _ = (leavesList T).toFinset.card * vMax P := by simp
      _ ≤ (leavesList T).length * vMax P :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le _)
      _ ≤ 2 ^ T.depth * vMax P :=
          Nat.mul_le_mul_right _ (length_leavesList_le_two_pow_depth T)
  have hvpos : (0 : ℝ) < (vMax P : ℝ) := by exact_mod_cast vMax_pos hP
  have hdiv : (Nat.factorial P.card : ℝ) / (vMax P : ℝ) ≤ (2 : ℝ) ^ T.depth := by
    rw [div_le_iff₀ hvpos]
    exact_mod_cast hcard
  have hpos_num : (0 : ℝ) < (Nat.factorial P.card : ℝ) / (vMax P : ℝ) :=
    div_pos (by exact_mod_cast Nat.factorial_pos P.card) hvpos
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_num hdiv
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

/-- **Theorem (`theo:algo_lower_bound`, Section 3, `main.tex:379-384`)**: For every planar point
set `P` in general position and every correct comparison-based convex hull algorithm `A`,
\[
  n + |\mathrm{ch}(P)| \log_2 n + \log_2 \frac{n!}{V_{\max}(P)} \le 4 \cdot \mathrm{universal}(A,
  P).
\] -/
theorem universal_lower_bound {P : Finset Point2D} (hP : InGeneralPosition P)
    {A : ComparisonAlgorithm} (hA : IsCorrectAlgorithm A) :
    (P.card : ℝ) + (hullVertices P).card * Real.logb 2 P.card +
      Real.logb 2 ((Nat.factorial P.card : ℝ) / (vMax P : ℝ)) ≤
      4 * (universalRuntime A P : ℝ) := by
  have h1 : (P.card : ℝ) ≤ (universalRuntime A P : ℝ) := by
    exact_mod_cast card_le_universalRuntime A P
  -- Obtain a clairvoyant decision tree realizing `minClairvoyantHeight P`.
  have hne : {d : ℕ | ∃ T : AbstractDecisionTree P.card,
      IsClairvoyantDecisionTree P T ∧ T.depth = d}.Nonempty := by
    let X : Set (PointArray P.card) := Set.range (InputArray.toPointArray (P := P))
    let T := pruneTree (A.tree P.card) X
    exact ⟨T.depth, T, fun I ↦ ⟨evalQuery (A.tree P.card) I.toPointArray,
      evalQuery_mem_leavesList_pruneTree (A.tree P.card) ⟨I, rfl⟩,
      hA P.card P hP I⟩, rfl⟩
  obtain ⟨T, hT_clair, hT_depth⟩ := Nat.sInf_mem hne
  have hT_le : (T.depth : ℝ) ≤ (universalRuntime A P : ℝ) := by
    rw [hT_depth]
    exact_mod_cast minClairvoyantHeight_le_universal hA hP
  have h2 := hullList_height_lower_bound hT_clair
  have h3 := vMax_height_lower_bound hP hT_clair
  linarith

/-! ### Prior-Work Multilinear Test Functions (Definition 3.1 of Afshani–Barbay–Chan 2009) -/

/-- **Definition 3.1 of Afshani–Barbay–Chan (2009) (`main.tex:300-305`)**: A function
$f : (\mathbb{R}^d)^c \to \mathbb{R}$ is *multilinear* (affine-multilinear) if fixing any $c - 1$
arguments produces an affine-linear function $\mathbb{R}^d \to \mathbb{R}$. -/
def IsMultilinearFunction (d c : ℕ) (f : (Fin c → EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  ∀ (i : Fin c) (x : Fin c → EuclideanSpace ℝ (Fin d)),
    ∃ g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ v, f (Function.update x i v) = g v

/-- A binary test `q : PointArray n → Bool` is a *multilinear test* of arity `c` if it has the
form `decide (0 < f (I (idx 0), ..., I (idx (c - 1))))` for a multilinear function `f`
(`main.tex:308-310`). -/
def IsMultilinearTest (n c : ℕ) (q : PointArray n → Bool) : Prop :=
  ∃ (f : (Fin c → Point2D) → ℝ) (idx : Fin c → Fin n),
    IsMultilinearFunction 2 c f ∧ ∀ I : PointArray n, q I = decide (0 < f (fun j ↦ I (idx j)))

/-- All internal test predicates appearing in a `DecisionTree`. -/
@[expose] def allQueriesList {ι β : Type*} : DecisionTree ι β → List ι
  | .leaf _ => []
  | .node q l r => q :: (allQueriesList l ++ allQueriesList r)

/-- A comparison-based algorithm runs in the *multilinear decision tree model* with constant arity
`c` (`main.tex:308-310`) if every internal query of `tree n` is a multilinear test of arity `c`. -/
def IsMultilinearAlgorithm (c : ℕ) (A : ComparisonAlgorithm) : Prop :=
  ∀ n, ∀ q ∈ allQueriesList (A.tree n), IsMultilinearTest n c q

end Papers.arxiv_2505_01194
