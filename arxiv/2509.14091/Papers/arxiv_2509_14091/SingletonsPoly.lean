module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import Papers.arxiv_2509_14091.Singletons
public import CslibFrontier.Computability.Complexity.Classes.P

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Algorithms for Singleton and All-but-One-Singleton Games

This module certifies the polynomial-time decision procedures for:

* **Theorem 1 (Singleton Upper Bound, Fijalkow–Horn 2010, `main.tex:195`)**:
  `genReachSingleton_mem_P : GenReachSingleton ∈ P encGame`.
* **Theorem 3 (`\label{thm:genReachSingletons}`, `main.tex:360–362`)**:
  `genReachAllButOneSingleton_mem_P : GenReachAllButOneSingleton ∈ P encGame`.
* Reusable polynomial-time helpers (`singletonAttrBits`, `checkSingletonChainBool`,
  `sortedSingletonVerts`, `uniqueSortedSingletonVerts`) shared with `MostlySingletons` and
  `MaxGenReachTwoPlayer`.
-/

public section

namespace Papers.arxiv_2509_14091

open Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime

/-- Bitvector representing `{v}` on `Fin n`. -/
@[expose]
def singletonBits (n v : ℕ) : List Bool :=
  (List.range n).map fun u => decide (u = v)

/-- `singletonBits` agrees with `finsetToBits` on `{v}`. -/
theorem singletonBits_eq_finsetToBits (G : GenReachGame) (v : Fin G.numVerts) :
    singletonBits G.numVerts v.val = finsetToBits G {v} := by
  refine List.ext_getElem (by rw [length_finsetToBits]; simp [singletonBits]) fun u hu _ => ?_
  simp only [singletonBits, List.length_map, List.length_range] at hu
  rw [getElem_finsetToBits]
  simp [singletonBits, Fin.ext_iff]

/-- Bitvector subset test `A ⊆ B` on lists of length `n`. -/
@[expose]
def subsetBits (n : ℕ) (A B : List Bool) : Bool :=
  (List.range n).all fun u => !A.getD u false || B.getD u false

/-- `subsetBits` decides Finset inclusion on `finsetToBits`. -/
theorem subsetBits_finsetToBits (G : GenReachGame) (A B : Finset (Fin G.numVerts)) :
    subsetBits G.numVerts (finsetToBits G A) (finsetToBits G B) = true ↔ A ⊆ B := by
  simp only [subsetBits, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h u hu
    have hu' := h u.val u.isLt
    rw [getD_finsetToBits, getD_finsetToBits] at hu'
    simpa [hu] using hu'
  · intro h u hu
    rw [getD_finsetToBits G A ⟨u, hu⟩, getD_finsetToBits G B ⟨u, hu⟩]
    by_cases hA : (⟨u, hu⟩ : Fin G.numVerts) ∈ A
    · exact Or.inr (decide_eq_true (h hA))
    · exact Or.inl (decide_eq_false hA)

/-- Pointwise intersection of two bitvectors of length `n`. -/
@[expose]
def interBits (n : ℕ) (A B : List Bool) : List Bool :=
  (List.range n).map fun u => A.getD u false && B.getD u false

/-- `interBits` computes `finsetToBits G (A ∩ B)`. -/
theorem interBits_finsetToBits (G : GenReachGame) (A B : Finset (Fin G.numVerts)) :
    interBits G.numVerts (finsetToBits G A) (finsetToBits G B) = finsetToBits G (A ∩ B) := by
  refine List.ext_getElem (by rw [length_finsetToBits]; simp [interBits]) fun u hu _ => ?_
  simp only [interBits, List.length_map, List.length_range] at hu
  simp only [interBits, List.getElem_map, List.getElem_range]
  rw [getElem_finsetToBits, getD_finsetToBits G A ⟨u, hu⟩, getD_finsetToBits G B ⟨u, hu⟩]
  simp [Finset.mem_inter]

/-- List of vertices `v < G.numVerts` appearing as singleton target sets `{v} ∈ G.targetFamily`. -/
@[expose]
def singletonVertsList (G : GenReachGame) : List ℕ :=
  (List.range G.numVerts).filter fun v =>
    (List.range G.numTargets).any fun i => decide (targetRow G i = singletonBits G.numVerts v)

/-- Membership in `singletonVertsList G` matches `G.singletonTargetVerts`. -/
theorem mem_singletonVertsList_iff (G : GenReachGame) (v : ℕ) :
    v ∈ singletonVertsList G ↔ ∃ hv : v < G.numVerts, ⟨v, hv⟩ ∈ G.singletonTargetVerts := by
  simp only [singletonVertsList, List.mem_filter, List.mem_range, List.any_eq_true,
    decide_eq_true_eq, GenReachGame.mem_singletonTargetVerts, GenReachGame.mem_targetFamily]
  constructor
  · rintro ⟨hv, i, hi, hrow⟩
    refine ⟨hv, ⟨i, hi⟩, ?_⟩
    rw [targetRow_eq_finsetToBits G ⟨i, hi⟩, singletonBits_eq_finsetToBits G ⟨v, hv⟩] at hrow
    ext u
    have hget := congrArg (fun l : List Bool => l.getD u.val false) hrow
    rw [getD_finsetToBits, getD_finsetToBits] at hget
    simp only [GenReachGame.mem_targetSet, Finset.mem_singleton, Bool.decide_eq_true] at hget ⊢
    rw [hget]
    simp
  · rintro ⟨hv, i, hset⟩
    refine ⟨hv, i.val, i.isLt, ?_⟩
    rw [targetRow_eq_finsetToBits G i, singletonBits_eq_finsetToBits G ⟨v, hv⟩, hset]

/-- Executable Eve-attractor of `{v}`. -/
@[expose]
def singletonAttrBits (G : GenReachGame) (v : ℕ) : List Bool :=
  attrBits G (singletonBits G.numVerts v)

/-- `singletonAttrBits G v.val` computes `finsetToBits G (G.attr {v})`. -/
theorem singletonAttrBits_eq (G : GenReachGame) (v : Fin G.numVerts) :
    singletonAttrBits G v.val = finsetToBits G (G.attr {v}) := by
  rw [singletonAttrBits, singletonBits_eq_finsetToBits, attrBits_finsetToBits]

/-- Membership in `singletonVertsList G` by its defining range-filter condition. -/
theorem mem_singletonVertsList_iff_any (G : GenReachGame) (v : ℕ) :
    v ∈ singletonVertsList G ↔
      v < G.numVerts ∧
        ((List.range G.numTargets).any fun i =>
          decide (targetRow G i = singletonBits G.numVerts v)) = true := by
  simp [singletonVertsList]

/-- `singletonVertsList G` has no duplicate vertices. -/
theorem nodup_singletonVertsList (G : GenReachGame) : (singletonVertsList G).Nodup :=
  List.nodup_range.filter _

/-- Popcount of `singletonAttrBits G v.val` equals `(G.attr {v}).card`. -/
theorem popcount_singletonAttrBits (G : GenReachGame) (v : Fin G.numVerts) :
    popcount (singletonAttrBits G v.val) = (G.attr {v}).card := by
  rw [singletonAttrBits_eq G v, popcount_finsetToBits]

/-- Executable check for the singleton total-preorder + start condition. -/
@[expose]
def checkSingletonChainBool (G : GenReachGame) : Bool :=
  let ts := singletonVertsList G
  (ts.all fun t => (singletonAttrBits G t).getD G.start.val false) &&
    (ts.all fun t₁ => ts.all fun t₂ =>
      subsetBits G.numVerts (singletonAttrBits G t₁) (singletonAttrBits G t₂) ||
      subsetBits G.numVerts (singletonAttrBits G t₂) (singletonAttrBits G t₁))

/-- Semantic specification of `checkSingletonChainBool`. -/
theorem checkSingletonChainBool_eq_true_iff (G : GenReachGame) :
    checkSingletonChainBool G = true ↔
      (∀ t ∈ G.singletonTargetVerts, G.start ∈ G.attr {t}) ∧
      (∀ t₁ ∈ G.singletonTargetVerts, ∀ t₂ ∈ G.singletonTargetVerts,
        G.attr {t₁} ⊆ G.attr {t₂} ∨ G.attr {t₂} ⊆ G.attr {t₁}) := by
  simp only [checkSingletonChainBool, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨hs, htot⟩
    refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ => ?_⟩
    · have hmem : t.val ∈ singletonVertsList G :=
        (mem_singletonVertsList_iff G t.val).mpr ⟨t.isLt, ht⟩
      have h := hs t.val hmem
      rwa [singletonAttrBits_eq G t, getD_finsetToBits, decide_eq_true_eq] at h
    · have hm1 : t₁.val ∈ singletonVertsList G :=
        (mem_singletonVertsList_iff G t₁.val).mpr ⟨t₁.isLt, ht₁⟩
      have hm2 : t₂.val ∈ singletonVertsList G :=
        (mem_singletonVertsList_iff G t₂.val).mpr ⟨t₂.isLt, ht₂⟩
      rcases htot t₁.val hm1 t₂.val hm2 with h | h
      · left; rw [singletonAttrBits_eq G t₁, singletonAttrBits_eq G t₂,
          subsetBits_finsetToBits] at h; exact h
      · right; rw [singletonAttrBits_eq G t₁, singletonAttrBits_eq G t₂,
          subsetBits_finsetToBits] at h; exact h
  · rintro ⟨hs, htot⟩
    refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ => ?_⟩
    · obtain ⟨hlt, hmem⟩ := (mem_singletonVertsList_iff G t).mp ht
      rw [singletonAttrBits_eq G ⟨t, hlt⟩, getD_finsetToBits]
      exact decide_eq_true (hs ⟨t, hlt⟩ hmem)
    · obtain ⟨h1, hm1⟩ := (mem_singletonVertsList_iff G t₁).mp ht₁
      obtain ⟨h2, hm2⟩ := (mem_singletonVertsList_iff G t₂).mp ht₂
      rw [singletonAttrBits_eq G ⟨t₁, h1⟩, singletonAttrBits_eq G ⟨t₂, h2⟩,
        subsetBits_finsetToBits, subsetBits_finsetToBits]
      exact htot ⟨t₁, h1⟩ hm1 ⟨t₂, h2⟩ hm2

/-- Sorted list of singleton target vertices of `G` in non-decreasing order of attractor size. -/
@[expose]
def sortedSingletonVerts (G : GenReachGame) : List ℕ :=
  (List.range (G.numVerts + 1)).flatMap fun c =>
    (singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c

/-- Sorted deduplicated representatives of singleton target vertices of `G`, one per distinct
attractor cardinality (giving strictly increasing attractors under `checkSingletonChainBool`). -/
@[expose]
def uniqueSortedSingletonVerts (G : GenReachGame) : List ℕ :=
  (List.range (G.numVerts + 1)).flatMap fun c =>
    ((singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c).take 1

/-- `uniqueSortedSingletonVerts` unfolds to its flatMap of singleton buckets. -/
theorem uniqueSortedSingletonVerts_eq_flatMap (G : GenReachGame) :
    uniqueSortedSingletonVerts G =
      (List.range (G.numVerts + 1)).flatMap fun c =>
        ((singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c).take 1 :=
  rfl

/-- `sortedSingletonVerts G` has the same elements as `singletonVertsList G`. -/
theorem mem_sortedSingletonVerts_iff (G : GenReachGame) (t : ℕ) :
    t ∈ sortedSingletonVerts G ↔ t ∈ singletonVertsList G := by
  simp only [sortedSingletonVerts, List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨_, _, ht, _⟩; exact ht
  · intro ht
    obtain ⟨hlt, _⟩ := (mem_singletonVertsList_iff G t).mp ht
    refine ⟨popcount (singletonAttrBits G t), ?_, ht, rfl⟩
    have hlen : (singletonAttrBits G t).length = G.numVerts := by
      rw [singletonAttrBits_eq G ⟨t, hlt⟩, length_finsetToBits]
    have hpc : popcount (singletonAttrBits G t) ≤ (singletonAttrBits G t).length :=
      List.countP_le_length
    omega

/-- Executable polynomial-time decider for `GenReachSingleton`. -/
@[expose]
def solveSingletonBool (G : GenReachGame) : Bool :=
  allTargetsCardBool 1 G && checkSingletonChainBool G

/-- Semantic soundness and completeness of `solveSingletonBool`. -/
theorem solveSingletonBool_eq_true_iff (G : GenReachGame) :
    solveSingletonBool G = true ↔ G ∈ GenReachSingleton := by
  simp only [solveSingletonBool, Bool.and_eq_true, allTargetsCardBool_eq_true_iff,
    checkSingletonChainBool_eq_true_iff, mem_GenReachSingleton_iff,
    G.allTargetsSingleton_iff]
  refine and_congr_right fun hall => ?_
  have hfam : G.targetFamily = G.singletonTargetVerts.image fun t => {t} := by
    ext F
    simp only [Finset.mem_image, GenReachGame.mem_singletonTargetVerts]
    constructor
    · intro hF
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hall F hF)
      exact ⟨v, hF, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  rw [G.evWinsGenReach_iff, G.evWinsGenReachFrom_iff, hfam,
    G.evWinsGenReach_singletons_iff]

/-- Executable polynomial-time decider for `GenReachAllButOneSingleton` (Theorem 3,
`thm:genReachSingletons`). -/
@[expose]
def solveAllButOneBool (G : GenReachGame) : Bool :=
  let ns := nonSingletonIndices G
  decide (ns.length ≤ 1) && checkSingletonChainBool G &&
    match ns with
    | [] => true
    | i₀ :: _ =>
      let F₀ := targetRow G i₀
      let ts := sortedSingletonVerts G
      (List.range (ts.length + 1)).any fun pos =>
        let src := if pos == 0 then G.start.val else ts.getD (pos - 1) 0
        let Ai := if pos < ts.length then
            singletonAttrBits G (ts.getD pos 0)
          else List.replicate G.numVerts true
        (attrBits G (interBits G.numVerts Ai F₀)).getD src false

/-- Semantic soundness and completeness of `solveAllButOneBool`. -/
theorem solveAllButOneBool_eq_true_iff (G : GenReachGame) :
    solveAllButOneBool G = true ↔ G ∈ GenReachAllButOneSingleton := by
  simp only [solveAllButOneBool, Bool.and_eq_true, decide_eq_true_eq,
    nonSingletonIndices_length_eq_card, checkSingletonChainBool_eq_true_iff,
    mem_GenReachAllButOneSingleton_iff]
  cases hns : nonSingletonIndices G with
  | nil =>
    have h0 : G.nonSingletonTargets.card = 0 := by
      rw [← nonSingletonIndices_length_eq_card, hns]; rfl
    have hall : G.AllTargetsCard 1 := by
      intro F hF
      by_contra hne
      have hmem : F ∈ G.nonSingletonTargets := Finset.mem_filter.mpr ⟨hF, hne⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      simp at hmem
    have hfam : G.targetFamily = G.singletonTargetVerts.image fun t => {t} := by
      ext F
      simp only [Finset.mem_image, GenReachGame.mem_singletonTargetVerts]
      constructor
      · intro hF
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hall F hF)
        exact ⟨v, hF, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    simp only [h0, Nat.zero_le, true_and, and_true]
    rw [G.evWinsGenReach_iff, G.evWinsGenReachFrom_iff, hfam,
      G.evWinsGenReach_singletons_iff]
  | cons i₀ rest =>
    have hlen_ns : G.nonSingletonTargets.card = rest.length + 1 := by
      rw [← nonSingletonIndices_length_eq_card, hns]; rfl
    by_cases hrest : rest.length = 0
    · have hcard1 : G.nonSingletonTargets.card = 1 := by omega
      have hi0_mem : i₀ ∈ nonSingletonIndices G := by rw [hns]; simp
      have hi0_lt : i₀ < G.numTargets :=
        (mem_distinctTargetIndices_iff.mp (List.mem_filter.mp hi0_mem).1).1
      let F₀ := G.targetSet ⟨i₀, hi0_lt⟩
      have hF0_mem : F₀ ∈ G.nonSingletonTargets := by
        rw [G.mem_nonSingletonTargets]
        refine ⟨G.mem_targetFamily.mpr ⟨⟨i₀, hi0_lt⟩, rfl⟩, ?_⟩
        rw [← popcount_targetRow G ⟨i₀, hi0_lt⟩]
        simpa using (List.mem_filter.mp hi0_mem).2
      have hns_eq : G.nonSingletonTargets = {F₀} := by
        obtain ⟨X, hX⟩ := Finset.card_eq_one.mp hcard1
        rw [hX] at hF0_mem ⊢
        rw [Finset.mem_singleton.mp hF0_mem]
      have hfam : G.targetFamily = insert F₀ (G.singletonTargetVerts.image fun t => {t}) := by
        ext F
        simp only [Finset.mem_insert, Finset.mem_image, GenReachGame.mem_singletonTargetVerts]
        constructor
        · intro hF
          by_cases h1 : F.card = 1
          · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inr ⟨v, hF, rfl⟩
          · left
            have : F ∈ G.nonSingletonTargets := Finset.mem_filter.mpr ⟨hF, h1⟩
            rwa [hns_eq, Finset.mem_singleton] at this
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · exact G.mem_targetFamily.mpr ⟨⟨i₀, hi0_lt⟩, rfl⟩
          · exact hv
      have hts_lt : ∀ x ∈ sortedSingletonVerts G, x < G.numVerts := fun x hx =>
        ((mem_singletonVertsList_iff G x).mp ((mem_sortedSingletonVerts_iff G x).mp hx)).1
      let tsFin : List (Fin G.numVerts) :=
        (sortedSingletonVerts G).attach.map fun x => ⟨x.1, hts_lt x.1 x.2⟩
      have htsFin_len : tsFin.length = (sortedSingletonVerts G).length := by simp [tsFin]
      have htsFin_get : ∀ j (hj : j < tsFin.length),
          (tsFin[j]'hj).val = (sortedSingletonVerts G)[j]'(htsFin_len ▸ hj) := fun j hj => by
        simp [tsFin]
      have htsFin_toFinset : tsFin.toFinset = G.singletonTargetVerts := by
        ext v
        simp only [tsFin, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨x, hx, hEq⟩
          have hmem := ((mem_singletonVertsList_iff G x).mp
            ((mem_sortedSingletonVerts_iff G x).mp hx)).2
          rwa [← hEq]
        · intro hv
          exact ⟨v.val, (mem_sortedSingletonVerts_iff G v.val).mpr
            ((mem_singletonVertsList_iff G v.val).mpr ⟨v.isLt, hv⟩), rfl⟩
      have hcard_mono : ∀ a b (ha : a < tsFin.length) (hb : b < tsFin.length), a ≤ b →
          (G.attr {tsFin[a]'ha}).card ≤ (G.attr {tsFin[b]'hb}).card := by
        have hpart : ∀ m,
            let L := (List.range m).flatMap fun c =>
              (singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c
            (∀ x ∈ L, popcount (singletonAttrBits G x) < m) ∧
            (∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j →
              popcount (singletonAttrBits G (L[i]'hi)) ≤
                popcount (singletonAttrBits G (L[j]'hj))) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            dsimp only
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            set L₁ := (List.range m).flatMap fun c =>
              (singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c
            set L₂ := (singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == m
            have hL₂ : ∀ x ∈ L₂, popcount (singletonAttrBits G x) = m := fun x hx =>
              beq_iff_eq.mp (List.mem_filter.mp hx).2
            refine ⟨fun x hx => ?_, fun i j hi hj hij => ?_⟩
            · rcases List.mem_append.mp hx with h1 | h2
              · exact Nat.lt_succ_of_lt (ih.1 x h1)
              · rw [hL₂ x h2]; exact Nat.lt_succ_self m
            · by_cases hi1 : i < L₁.length
              · rw [List.getElem_append_left hi1]
                by_cases hj1 : j < L₁.length
                · rw [List.getElem_append_left hj1]; exact ih.2 i j hi1 hj1 hij
                · rw [List.getElem_append_right (by omega)]
                  have h1 := ih.1 (L₁[i]'hi1) (List.getElem_mem _)
                  have h2 := hL₂ (L₂[j - L₁.length]'(by rw [List.length_append] at hj; omega))
                    (List.getElem_mem _)
                  omega
              · rw [List.getElem_append_right (by omega),
                  List.getElem_append_right (by omega)]
                have h1 := hL₂ (L₂[i - L₁.length]'(by rw [List.length_append] at hi; omega))
                  (List.getElem_mem _)
                have h2 := hL₂ (L₂[j - L₁.length]'(by rw [List.length_append] at hj; omega))
                  (List.getElem_mem _)
                omega
        intro a b ha hb hab
        have hpop := (hpart (G.numVerts + 1)).2 a b (htsFin_len ▸ ha) (htsFin_len ▸ hb) hab
        rw [← popcount_singletonAttrBits G (tsFin[a]'ha),
          ← popcount_singletonAttrBits G (tsFin[b]'hb), htsFin_get a ha, htsFin_get b hb]
        exact hpop
      have hAi_eq : ∀ pos, (if pos < (sortedSingletonVerts G).length then
            singletonAttrBits G ((sortedSingletonVerts G).getD pos 0)
          else List.replicate G.numVerts true) =
          finsetToBits G (if hir : pos < tsFin.length then G.attr {tsFin[pos]'hir}
            else Finset.univ) := by
        intro pos
        by_cases hir : pos < tsFin.length
        · have hir' : pos < (sortedSingletonVerts G).length := htsFin_len ▸ hir
          simp only [hir, hir', ↓reduceIte, ↓reduceDIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir', Option.getD_some,
            ← htsFin_get pos hir, singletonAttrBits_eq]
        · have hir' : ¬ pos < (sortedSingletonVerts G).length := by omega
          simp only [hir, hir', ↓reduceIte, ↓reduceDIte]
          refine List.ext_getElem (by rw [length_finsetToBits]; simp) fun u hu _ => ?_
          rw [getElem_finsetToBits]; simp
      simp only [hcard1, le_refl, true_and]
      constructor
      · rintro ⟨⟨hstart, htot⟩, hany⟩
        have hmono : ∀ i (hi : i + 1 < tsFin.length),
            G.attr {tsFin[i]'(by omega)} ⊆ G.attr {tsFin[i + 1]'hi} := by
          intro i hi
          have h1 : tsFin[i]'(by omega) ∈ G.singletonTargetVerts :=
            htsFin_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
          have h2 : tsFin[i + 1]'hi ∈ G.singletonTargetVerts :=
            htsFin_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
          have hcle := hcard_mono i (i + 1) (by omega) hi (Nat.le_succ i)
          rcases htot _ h1 _ h2 with hsub | hsub
          · exact hsub
          · exact (Finset.eq_of_subset_of_card_le hsub hcle).symm.subset
        have hst' : ∀ i (hi : i < tsFin.length), G.start ∈ G.attr {tsFin[i]'hi} := fun i hi =>
          hstart _ (htsFin_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _))
        rw [G.evWinsGenReach_iff, G.evWinsGenReachFrom_iff, hfam, ← htsFin_toFinset,
          G.evWinsGenReach_allButOne_chain_iff G.start tsFin F₀ hmono hst']
        simp only [List.any_eq_true, List.mem_range] at hany
        obtain ⟨pos, hpos, hbit⟩ := hany
        refine ⟨⟨pos, by omega⟩, ?_⟩
        rw [hAi_eq pos, targetRow_eq_finsetToBits G ⟨i₀, hi0_lt⟩, interBits_finsetToBits,
          attrBits_finsetToBits] at hbit
        by_cases hp0 : pos = 0
        · simp only [hp0, beq_self_eq_true, ↓reduceIte, ↓reduceDIte] at hbit ⊢
          rw [getD_finsetToBits, decide_eq_true_eq] at hbit
          exact hbit
        · have hne : (pos == 0) = false := beq_false_of_ne hp0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hp0, ↓reduceDIte] at hbit ⊢
          have hpm : pos - 1 < (sortedSingletonVerts G).length := by omega
          have hget_src : (sortedSingletonVerts G).getD (pos - 1) 0 =
              (tsFin[pos - 1]'(by omega)).val := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpm, Option.getD_some,
              htsFin_get (pos - 1) (by omega)]
          rw [hget_src, getD_finsetToBits, decide_eq_true_eq] at hbit
          exact hbit
      · intro hwin
        have hsing_win : G.EvWinsGenReachFamilyFrom G.start
            (G.singletonTargetVerts.image fun t => {t}) := by
          obtain ⟨σ, hσ⟩ := hwin
          refine ⟨σ, fun τ F hF => hσ τ F ?_⟩
          rw [hfam]; exact Finset.mem_insert_of_mem hF
        obtain ⟨hstart, htot⟩ := (G.evWinsGenReach_singletons_iff G.start _).mp hsing_win
        refine ⟨⟨hstart, htot⟩, ?_⟩
        have hmono : ∀ i (hi : i + 1 < tsFin.length),
            G.attr {tsFin[i]'(by omega)} ⊆ G.attr {tsFin[i + 1]'hi} := by
          intro i hi
          have h1 : tsFin[i]'(by omega) ∈ G.singletonTargetVerts :=
            htsFin_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
          have h2 : tsFin[i + 1]'hi ∈ G.singletonTargetVerts :=
            htsFin_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _)
          have hcle := hcard_mono i (i + 1) (by omega) hi (Nat.le_succ i)
          rcases htot _ h1 _ h2 with hsub | hsub
          · exact hsub
          · exact (Finset.eq_of_subset_of_card_le hsub hcle).symm.subset
        have hst' : ∀ i (hi : i < tsFin.length), G.start ∈ G.attr {tsFin[i]'hi} := fun i hi =>
          hstart _ (htsFin_toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem _))
        rw [G.evWinsGenReach_iff, G.evWinsGenReachFrom_iff, hfam, ← htsFin_toFinset,
          G.evWinsGenReach_allButOne_chain_iff G.start tsFin F₀ hmono hst'] at hwin
        obtain ⟨⟨pos, hpos⟩, hcond⟩ := hwin
        simp only [List.any_eq_true, List.mem_range]
        refine ⟨pos, by omega, ?_⟩
        rw [hAi_eq pos, targetRow_eq_finsetToBits G ⟨i₀, hi0_lt⟩, interBits_finsetToBits,
          attrBits_finsetToBits]
        by_cases hp0 : pos = 0
        · simp only [hp0, beq_self_eq_true, ↓reduceIte, ↓reduceDIte] at hcond ⊢
          rw [getD_finsetToBits]; exact decide_eq_true hcond
        · have hne : (pos == 0) = false := beq_false_of_ne hp0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hp0, ↓reduceDIte] at hcond ⊢
          have hpm : pos - 1 < (sortedSingletonVerts G).length := by omega
          have hget_src : (sortedSingletonVerts G).getD (pos - 1) 0 =
              (tsFin[pos - 1]'(by omega)).val := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpm, Option.getD_some,
              htsFin_get (pos - 1) (by omega)]
          rw [hget_src, getD_finsetToBits]
          exact decide_eq_true hcond
    · have hgt : ¬ G.nonSingletonTargets.card ≤ 1 := by omega
      simp [hgt]

/-! ### Polynomial-Time Certificates -/

/-- `singletonBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_singletonBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => singletonBits p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  refine mapToBitsWithInput (range.comp (fst encUnary encUnary)) ?_
  exact unary_eq' (snd (encPair encUnary encUnary) encUnary)
    ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))

/-- `subsetBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_subsetBits :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => subsetBits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool := by
  let encP := encPair (encPair encUnary encBits) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encP encUnary :=
    (fst encUnary encBits).comp (fst (encPair encUnary encBits) encBits)
  have hA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) encP encBits :=
    (snd encUnary encBits).comp (fst (encPair encUnary encBits) encBits)
  have hB : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) encP encBits :=
    snd (encPair encUnary encBits) encBits
  refine allWithInput (range.comp hn) ?_
  exact bool_or.comp
    ((bool_not.comp
      (bitsGetDWithInput (hA.comp (fst encP encUnary)) (snd encP encUnary) false)).prod
      (bitsGetDWithInput (hB.comp (fst encP encUnary)) (snd encP encUnary) false))

/-- `interBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_interBits :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => interBits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  let encP := encPair (encPair encUnary encBits) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encP encUnary :=
    (fst encUnary encBits).comp (fst (encPair encUnary encBits) encBits)
  have hA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) encP encBits :=
    (snd encUnary encBits).comp (fst (encPair encUnary encBits) encBits)
  have hB : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) encP encBits :=
    snd (encPair encUnary encBits) encBits
  refine mapToBitsWithInput (range.comp hn) ?_
  exact bool_and.comp
    ((bitsGetDWithInput (hA.comp (fst encP encUnary)) (snd encP encUnary) false).prod
      (bitsGetDWithInput (hB.comp (fst encP encUnary)) (snd encP encUnary) false))

/-- `singletonVertsList` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_singletonVertsList :
    ComputableInPolyTime singletonVertsList encGame (encList encUnary) := by
  refine filterWithInput (range.comp computableInPolyTime_numVerts) ?_
  let encP := encPair encGame encUnary
  have hG : ComputableInPolyTime (fun p : GenReachGame × ℕ => p.1) encP encGame :=
    fst encGame encUnary
  have hv : ComputableInPolyTime (fun p : GenReachGame × ℕ => p.2) encP encUnary :=
    snd encGame encUnary
  refine anyWithInput (range.comp (computableInPolyTime_numTargets.comp hG)) ?_
  have hqG := hG.comp (fst encP encUnary)
  have hqv := hv.comp (fst encP encUnary)
  have hqi := snd encP encUnary
  exact computableInPolyTime_bitsEq.comp
    ((computableInPolyTime_targetRow.comp (hqG.prod hqi)).prod
      (computableInPolyTime_singletonBits.comp ((computableInPolyTime_numVerts.comp hqG).prod hqv)))

/-- `singletonAttrBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_singletonAttrBits :
    ComputableInPolyTime (fun p : GenReachGame × ℕ => singletonAttrBits p.1 p.2)
      (encPair encGame encUnary) encBits :=
  computableInPolyTime_attrBits.comp ((fst encGame encUnary).prod
    (computableInPolyTime_singletonBits.comp
      ((computableInPolyTime_numVerts.comp (fst encGame encUnary)).prod (snd encGame encUnary))))

/-- `checkSingletonChainBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkSingletonChainBool :
    ComputableInPolyTime checkSingletonChainBool encGame encBool := by
  have hts := computableInPolyTime_singletonVertsList
  have h1 : ComputableInPolyTime
      (fun G => (singletonVertsList G).all fun t => (singletonAttrBits G t).getD G.start.val false)
      encGame encBool :=
    allWithInput hts (bitsGetDWithInput computableInPolyTime_singletonAttrBits
      (computableInPolyTime_startVal.comp (fst encGame encUnary)) false)
  have h2 : ComputableInPolyTime
      (fun G => (singletonVertsList G).all fun t₁ => (singletonVertsList G).all fun t₂ =>
        subsetBits G.numVerts (singletonAttrBits G t₁) (singletonAttrBits G t₂) ||
        subsetBits G.numVerts (singletonAttrBits G t₂) (singletonAttrBits G t₁))
      encGame encBool := by
    refine allWithInput hts ?_
    let encP := encPair encGame encUnary
    refine allWithInput (hts.comp (fst encGame encUnary)) ?_
    have hrG := (fst encGame encUnary).comp (fst encP encUnary)
    have hrt1 := (snd encGame encUnary).comp (fst encP encUnary)
    have hrt2 := snd encP encUnary
    have hA1 := computableInPolyTime_singletonAttrBits.comp (hrG.prod hrt1)
    have hA2 := computableInPolyTime_singletonAttrBits.comp (hrG.prod hrt2)
    have hn := computableInPolyTime_numVerts.comp hrG
    exact bool_or.comp
      ((computableInPolyTime_subsetBits.comp ((hn.prod hA1).prod hA2)).prod
        (computableInPolyTime_subsetBits.comp ((hn.prod hA2).prod hA1)))
  exact bool_and.comp (h1.prod h2)

/-- `sortedSingletonVerts` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sortedSingletonVerts :
    ComputableInPolyTime sortedSingletonVerts encGame (encList encUnary) := by
  have hrng := range.comp (unary_add.comp (computableInPolyTime_numVerts.prod (const 1)))
  refine flatMapWithInput hrng ?_
  let encP := encPair encGame encUnary
  refine filterWithInput (computableInPolyTime_singletonVertsList.comp (fst encGame encUnary)) ?_
  have hrG := (fst encGame encUnary).comp (fst encP encUnary)
  have hrc := (snd encGame encUnary).comp (fst encP encUnary)
  have hrt := snd encP encUnary
  exact unary_beq (computableInPolyTime_popcount.comp
    (computableInPolyTime_singletonAttrBits.comp (hrG.prod hrt))) hrc

/-- `uniqueSortedSingletonVerts` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_uniqueSortedSingletonVerts :
    ComputableInPolyTime uniqueSortedSingletonVerts encGame (encList encUnary) := by
  have hrng := range.comp (unary_add.comp (computableInPolyTime_numVerts.prod (const 1)))
  refine flatMapWithInput hrng ?_
  let encP := encPair encGame encUnary
  have hfilt : ComputableInPolyTime
      (fun p : GenReachGame × ℕ =>
        (singletonVertsList p.1).filter fun t => popcount (singletonAttrBits p.1 t) == p.2)
      encP (encList encUnary) := by
    refine filterWithInput (computableInPolyTime_singletonVertsList.comp (fst encGame encUnary)) ?_
    have hrG := (fst encGame encUnary).comp (fst encP encUnary)
    have hrc := (snd encGame encUnary).comp (fst encP encUnary)
    have hrt := snd encP encUnary
    exact unary_beq (computableInPolyTime_popcount.comp
      (computableInPolyTime_singletonAttrBits.comp (hrG.prod hrt))) hrc
  exact listTakeWithInput hfilt (const 1)

/-- **Theorem 1 (Singleton Upper Bound, Fijalkow–Horn 2010, `main.tex:195`)**:
`GenReach` is in `P` when all target sets are singletons. -/
theorem genReachSingleton_mem_P : GenReachSingleton ∈ P encGame := by
  refine ⟨solveSingletonBool, ?_, fun G => (solveSingletonBool_eq_true_iff G).symm⟩
  exact bool_and.comp ((computableInPolyTime_allTargetsCardBool 1).prod
    computableInPolyTime_checkSingletonChainBool)

/-- **Theorem 3 (`\label{thm:genReachSingletons}`, `main.tex:360–362`)**:
`GenReach` is in `P` when all target sets except at most one are singletons. -/
theorem genReachAllButOneSingleton_mem_P : GenReachAllButOneSingleton ∈ P encGame := by
  refine ⟨solveAllButOneBool, ?_, fun G => (solveAllButOneBool_eq_true_iff G).symm⟩
  have hns := computableInPolyTime_nonSingletonIndices
  have hnsLen := (length_list encUnary).comp hns
  have hle1 : ComputableInPolyTime
      (fun G : GenReachGame => decide ((nonSingletonIndices G).length ≤ 1))
      encGame encBool := by
    have h1 := unary_sub' hnsLen (const 1)
    exact (unary_beq h1 (const 0)).of_enc_eq fun G => congrArg encBool (by
      cases h : (nonSingletonIndices G).length with
      | zero => simp [h]
      | succ n => cases n <;> simp [h])
  have hempty := (listIsEmpty' encUnary).comp hns
  have hi0 := listHeadDWithInput hns (const 0)
  have hF0 := computableInPolyTime_targetRow.comp (id'.prod hi0)
  have hts := computableInPolyTime_sortedSingletonVerts
  have htsLen := (length_list encUnary).comp hts
  have hany : ComputableInPolyTime
      (fun G : GenReachGame =>
        (List.range ((sortedSingletonVerts G).length + 1)).any fun pos =>
          let src := if pos == 0 then G.start.val
            else (sortedSingletonVerts G).getD (pos - 1) 0
          let Ai := if pos < (sortedSingletonVerts G).length then
              singletonAttrBits G ((sortedSingletonVerts G).getD pos 0)
            else List.replicate G.numVerts true
          (attrBits G (interBits G.numVerts Ai
            (targetRow G ((nonSingletonIndices G).headD 0)))).getD src false)
      encGame encBool := by
    refine anyWithInput (range.comp (unary_add.comp (htsLen.prod (const 1)))) ?_
    let encP := encPair encGame encUnary
    have hG := fst encGame encUnary
    have hpos := snd encGame encUnary
    have hsrc : ComputableInPolyTime
        (fun p : GenReachGame × ℕ =>
          if p.2 == 0 then p.1.start.val
          else (sortedSingletonVerts p.1).getD (p.2 - 1) 0)
        encP encUnary :=
      ComputableInPolyTime.ite (unary_beq hpos (const 0)) (computableInPolyTime_startVal.comp hG)
        (listGetDWithInput (hts.comp hG) (unary_sub' hpos (const 1)) 0)
    have hlt : ComputableInPolyTime
        (fun p : GenReachGame × ℕ => decide (p.2 < (sortedSingletonVerts p.1).length))
        encP encBool := by
      have hd := unary_sub' (unary_add.comp (hpos.prod (const 1))) (htsLen.comp hG)
      exact (unary_beq hd (const 0)).of_enc_eq fun p => congrArg encBool (by
        by_cases h : p.2 < (sortedSingletonVerts p.1).length <;> simp [h]; omega)
    have hAi : ComputableInPolyTime
        (fun p : GenReachGame × ℕ =>
          if p.2 < (sortedSingletonVerts p.1).length then
            singletonAttrBits p.1 ((sortedSingletonVerts p.1).getD p.2 0)
          else List.replicate p.1.numVerts true)
        encP encBits :=
      (ComputableInPolyTime.ite hlt
        (computableInPolyTime_singletonAttrBits.comp (hG.prod
          (listGetDWithInput (hts.comp hG) hpos 0)))
        ((bitsReplicate true).comp (computableInPolyTime_numVerts.comp hG))).of_enc_eq
        fun p => congrArg encBits (by simp)
    have hInter := computableInPolyTime_interBits.comp
      (((computableInPolyTime_numVerts.comp hG).prod hAi).prod (hF0.comp hG))
    exact bitsGetDWithInput (computableInPolyTime_attrBits.comp (hG.prod hInter)) hsrc false
  have hmatch : ComputableInPolyTime
      (fun G : GenReachGame =>
        match nonSingletonIndices G with
        | [] => true
        | i₀ :: _ =>
          let F₀ := targetRow G i₀
          let ts := sortedSingletonVerts G
          (List.range (ts.length + 1)).any fun pos =>
            let src := if pos == 0 then G.start.val else ts.getD (pos - 1) 0
            let Ai := if pos < ts.length then
                singletonAttrBits G (ts.getD pos 0)
              else List.replicate G.numVerts true
            (attrBits G (interBits G.numVerts Ai F₀)).getD src false)
      encGame encBool :=
    (ComputableInPolyTime.ite hempty (const true) hany).of_enc_eq fun G => congrArg encBool (by
      cases h : nonSingletonIndices G <;> simp [h])
  exact bool_and.comp ((bool_and.comp (hle1.prod computableInPolyTime_checkSingletonChainBool)).prod
    hmatch)

end Papers.arxiv_2509_14091
