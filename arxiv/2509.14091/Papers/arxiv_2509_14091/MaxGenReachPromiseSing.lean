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
public import Papers.arxiv_2509_14091.SingletonsPoly
public import CslibFrontier.Computability.Complexity.Classes.P

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Theorem 10(1): Polynomial-Time Algorithm for `MaxGenReachPromiseSingleton`

This module formalizes Theorem 10(1) (`thm:maxgrp2p`, `main.tex:762, 768–791`): the two-player
`MaxGenReachPromise` problem with singleton target sets belongs to `P`.

Following the proof in `main.tex:768–791`, we define the attractor preorder on singleton target
vertices, assign each attractor SCC its weight (`sccWeight`), and compute the maximum-weight chain
bottom-up by decreasing attractor cardinality (`maxSingDPTable`).
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- A valid attractor-comparable chain of singleton targets above `t`'s attractor class. -/
private def IsAttrChainFrom (G : GenReachGame) (t : Fin G.numVerts)
    (T : Finset (Fin G.numVerts)) : Prop :=
  T ⊆ G.singletonTargetVerts ∧
    (∀ u ∈ T, G.attr {t} ⊆ G.attr {u}) ∧
    (∀ u ∈ T, ∀ v ∈ T, G.attr {u} ⊆ G.attr {v} ∨ G.attr {v} ⊆ G.attr {u})

/-- The number of singleton target vertices in the same attractor SCC as `t`. -/
private noncomputable def sccWeight (G : GenReachGame) (t : Fin G.numVerts) : ℕ :=
  (G.singletonTargetVerts.filter fun u => G.attr {u} = G.attr {t}).card

/-- Maximum cardinality of an attractor-comparable chain of singleton targets above `t`. -/
private noncomputable def maxSingChainVal (G : GenReachGame) (t : Fin G.numVerts) : ℕ :=
  let _ := Classical.decPred (IsAttrChainFrom G t)
  ((Finset.univ : Finset (Finset (Fin G.numVerts))).filter (IsAttrChainFrom G t)).sup Finset.card

private theorem isAttrChainFrom_empty (G : GenReachGame) (t : Fin G.numVerts) :
    IsAttrChainFrom G t ∅ :=
  ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩

private theorem maxSingChainVal_le_numVerts (G : GenReachGame) (t : Fin G.numVerts) :
    maxSingChainVal G t ≤ G.numVerts := by
  classical
  unfold maxSingChainVal
  refine Finset.sup_le fun T _ => ?_
  calc T.card ≤ (Finset.univ : Finset (Fin G.numVerts)).card := Finset.card_le_univ T
    _ = G.numVerts := Fintype.card_fin G.numVerts

private theorem card_le_maxSingChainVal {G : GenReachGame} {t : Fin G.numVerts}
    {T : Finset (Fin G.numVerts)} (hT : IsAttrChainFrom G t T) :
    T.card ≤ maxSingChainVal G t := by
  classical
  unfold maxSingChainVal
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

private theorem exists_chain_card_eq_maxSingChainVal (G : GenReachGame) (t : Fin G.numVerts) :
    ∃ T : Finset (Fin G.numVerts), IsAttrChainFrom G t T ∧ T.card = maxSingChainVal G t := by
  classical
  let chains := (Finset.univ : Finset (Finset (Fin G.numVerts))).filter (IsAttrChainFrom G t)
  have hne : chains.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAttrChainFrom_empty G t⟩⟩
  obtain ⟨T, hTm, hTsup⟩ := Finset.exists_mem_eq_sup chains hne Finset.card
  exact ⟨T, (Finset.mem_filter.mp hTm).2, hTsup.symm⟩

private theorem exists_min_attr_card {G : GenReachGame} {T : Finset (Fin G.numVerts)}
    (hne : T.Nonempty)
    (hchain : ∀ u ∈ T, ∀ v ∈ T, G.attr {u} ⊆ G.attr {v} ∨ G.attr {v} ⊆ G.attr {u}) :
    ∃ t ∈ T, ∀ u ∈ T, G.attr {t} ⊆ G.attr {u} := by
  obtain ⟨t, htT, htmin⟩ := Finset.exists_min_image T (fun u => (G.attr {u}).card) hne
  refine ⟨t, htT, fun u hu => ?_⟩
  rcases hchain t htT u hu with htu | hut
  · exact htu
  · have hle : (G.attr {t}).card ≤ (G.attr {u}).card := htmin u hu
    have heq := Finset.eq_of_subset_of_card_le hut hle
    rw [heq]

private theorem maxSingChainVal_eq_recurrence (G : GenReachGame) (t : Fin G.numVerts) :
    maxSingChainVal G t =
      sccWeight G t +
        (G.singletonTargetVerts.filter fun t' => G.attr {t} ⊂ G.attr {t'}).sup
          (maxSingChainVal G) := by
  classical
  let eqClass := G.singletonTargetVerts.filter fun u => G.attr {u} = G.attr {t}
  let strictAbove := G.singletonTargetVerts.filter fun t' => G.attr {t} ⊂ G.attr {t'}
  apply le_antisymm
  · obtain ⟨T, ⟨hTsub, hTabove, hTchain⟩, hTcard⟩ := exists_chain_card_eq_maxSingChainVal G t
    rw [← hTcard]
    let T_eq := T.filter fun u => G.attr {u} = G.attr {t}
    let T_gt := T.filter fun u => G.attr {t} ⊂ G.attr {u}
    have hsplit : T = T_eq ∪ T_gt := by
      ext u
      simp only [T_eq, T_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        have hsub := hTabove u hu
        by_cases heq : G.attr {u} = G.attr {t}
        · exact Or.inl ⟨hu, heq⟩
        · exact Or.inr ⟨hu, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisj : Disjoint T_eq T_gt := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      exact h2.2 (by rw [h1])
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    refine Nat.add_le_add ?_ ?_
    · exact Finset.card_le_card fun u hu => by
        obtain ⟨huT, hueq⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨hTsub huT, hueq⟩
    · by_cases hne : T_gt.Nonempty
      · have hgt_chain : ∀ u ∈ T_gt, ∀ v ∈ T_gt,
            G.attr {u} ⊆ G.attr {v} ∨ G.attr {v} ⊆ G.attr {u} := fun u hu v hv =>
          hTchain u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
        obtain ⟨t', ht'gt, ht'min⟩ := exists_min_attr_card hne hgt_chain
        have ht'_mem : t' ∈ strictAbove := by
          obtain ⟨ht'T, ht'ss⟩ := Finset.mem_filter.mp ht'gt
          exact Finset.mem_filter.mpr ⟨hTsub ht'T, ht'ss⟩
        have hgt_valid : IsAttrChainFrom G t' T_gt :=
          ⟨fun u hu => hTsub (Finset.mem_filter.mp hu).1, ht'min, hgt_chain⟩
        exact (card_le_maxSingChainVal hgt_valid).trans
          (Finset.le_sup (f := maxSingChainVal G) ht'_mem)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  · change sccWeight G t + strictAbove.sup (maxSingChainVal G) ≤ maxSingChainVal G t
    by_cases hne : strictAbove.Nonempty
    · obtain ⟨t', ht'mem, ht'sup⟩ := Finset.exists_mem_eq_sup strictAbove hne (maxSingChainVal G)
      rw [ht'sup]
      obtain ⟨_, ht'ss⟩ := Finset.mem_filter.mp ht'mem
      obtain ⟨T', ⟨hT'sub, hT'above, hT'chain⟩, hT'card⟩ :=
        exists_chain_card_eq_maxSingChainVal G t'
      have hdisj : Disjoint eqClass T' := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := hT'above u hu2
        exact ht'ss.2 (h2.trans (by rw [h1]))
      have hcomb : IsAttrChainFrom G t (eqClass ∪ T') := by
        refine ⟨Finset.union_subset (Finset.filter_subset _ _) hT'sub, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · rw [(Finset.mem_filter.mp hu1).2]
          · exact ht'ss.1.trans (hT'above u hu2)
        · intro u hu v hv
          rcases Finset.mem_union.mp hu with hu1 | hu2 <;>
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · left; rw [(Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hv1).2]
          · left; rw [(Finset.mem_filter.mp hu1).2]; exact ht'ss.1.trans (hT'above v hv2)
          · right; rw [(Finset.mem_filter.mp hv1).2]; exact ht'ss.1.trans (hT'above u hu2)
          · exact hT'chain u hu2 v hv2
      have hle := card_le_maxSingChainVal hcomb
      rw [Finset.card_union_of_disjoint hdisj, hT'card] at hle
      exact hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty, bot_eq_zero, Nat.add_zero]
      have heq_valid : IsAttrChainFrom G t eqClass := by
        refine ⟨Finset.filter_subset _ _, fun u hu => by rw [(Finset.mem_filter.mp hu).2],
          fun u hu v hv => Or.inl (by rw [(Finset.mem_filter.mp hu).2,
            (Finset.mem_filter.mp hv).2])⟩
      exact card_le_maxSingChainVal heq_valid

private theorem evWinsMaxGenReachPromise_singleton_iff (G : GenReachGame)
    (hSing : G.AllTargetsSingleton) (k : ℕ) :
    G.EvWinsMaxGenReachPromise k ↔
      k = 0 ∨ ∃ t ∈ G.singletonTargetVerts, G.start ∈ G.attr {t} ∧ k ≤ maxSingChainVal G t := by
  classical
  constructor
  · rintro ⟨F', hF'sub, hF'card, hF'win⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      let T : Finset (Fin G.numVerts) :=
        G.singletonTargetVerts.filter fun t => ({t} : Finset _) ∈ F'
      have himg : T.image (fun t : Fin G.numVerts => ({t} : Finset (Fin G.numVerts))) = F' := by
        ext F
        simp only [Finset.mem_image, T, Finset.mem_filter]
        constructor
        · rintro ⟨t, ⟨_, htF'⟩, rfl⟩; exact htF'
        · intro hFF'
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hSing F (hF'sub hFF'))
          refine ⟨t, ⟨G.mem_singletonTargetVerts.mpr ?_, ?_⟩, ht.symm⟩
          · rw [← ht]; exact hF'sub hFF'
          · rwa [← ht]
      have hcard : T.card = F'.card := by
        rw [← himg, Finset.card_image_of_injective _ Finset.singleton_injective]
      rw [← himg, G.evWinsGenReach_singletons_iff] at hF'win
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t, htT, htmin⟩ := exists_min_attr_card hTne hF'win.2
      have hTvalid : IsAttrChainFrom G t T := ⟨Finset.filter_subset _ _, htmin, hF'win.2⟩
      exact ⟨t, (Finset.mem_filter.mp htT).1, hF'win.1 t htT,
        (hcard ▸ hF'card).trans (card_le_maxSingChainVal hTvalid)⟩
  · rintro (rfl | ⟨t, _, htstart, hkle⟩)
    · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _,
        ⟨G.defaultEveStrategy, fun _ _ h => absurd h (Finset.notMem_empty _)⟩⟩
    · obtain ⟨T, ⟨hTsub, hTabove, hTchain⟩, hTcard⟩ := exists_chain_card_eq_maxSingChainVal G t
      refine ⟨T.image fun u => {u}, ?_, ?_, ?_⟩
      · intro F hF
        obtain ⟨u, huT, rfl⟩ := Finset.mem_image.mp hF
        exact G.mem_singletonTargetVerts.mp (hTsub huT)
      · rw [Finset.card_image_of_injective _ Finset.singleton_injective, hTcard]
        exact hkle
      · rw [G.evWinsGenReach_singletons_iff]
        exact ⟨fun u hu => hTabove u hu htstart, hTchain⟩

/-- One bottom-up DP step processing singleton targets whose attractor has cardinality
`G.numVerts - d`. -/
@[expose]
def maxSingDPStep (G : GenReachGame) (table : List ℕ) (d : ℕ) : List ℕ :=
  let c := G.numVerts - d
  let sverts := singletonVertsList G
  (List.range G.numVerts).map fun t =>
    if decide (popcount (singletonAttrBits G t) = c) && decide (t ∈ sverts) then
      let wt := sverts.countP fun u => decide (singletonAttrBits G u = singletonAttrBits G t)
      let best := (List.range G.numVerts).countP fun m =>
        sverts.any fun t' =>
          decide (c < popcount (singletonAttrBits G t')) &&
          subsetBits G.numVerts (singletonAttrBits G t) (singletonAttrBits G t') &&
          decide (m + 1 ≤ table.getD t' 0)
      if decide (wt + best ≤ G.numVerts) then wt + best else G.numVerts
    else
      if decide (table.getD t 0 ≤ G.numVerts) then table.getD t 0 else G.numVerts

/-- The bottom-up DP table mapping each vertex `t` to `maxSingChainVal G t`. -/
@[expose]
def maxSingDPTable (G : GenReachGame) : List ℕ :=
  (List.range (G.numVerts + 1)).foldl (maxSingDPStep G) (List.replicate G.numVerts 0)

/-- Polynomial-time decider for `MaxGenReachPromiseSingleton`. -/
@[expose]
def solveMaxPromiseSingBool (x : MaxGenReachInstance) : Bool :=
  let G := x.game
  let k := x.threshold
  let tbl := maxSingDPTable G
  allTargetsCardBool 1 G &&
    (decide (k = 0) ||
      (singletonVertsList G).any fun t =>
        (singletonAttrBits G t).getD G.start.val false && decide (k ≤ tbl.getD t 0))

private theorem maxSingDPStep_length_and_le (G : GenReachGame) (table : List ℕ) (d : ℕ) :
    (maxSingDPStep G table d).length = G.numVerts ∧
    ∀ x ∈ maxSingDPStep G table d, x ≤ G.numVerts := by
  refine ⟨by simp [maxSingDPStep], fun x hx => ?_⟩
  simp only [maxSingDPStep, List.mem_map, List.mem_range] at hx
  obtain ⟨t, _, rfl⟩ := hx
  split_ifs <;> simp_all

private theorem countP_range_lt_eq (N : ℕ) :
    ∀ M ≤ N, (List.range N).countP (fun m => decide (m < M)) = M := by
  induction N with
  | zero =>
    intro M hM
    have : M = 0 := by omega
    subst this; rfl
  | succ N ih =>
    intro M hMN
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    by_cases hMN' : M ≤ N
    · rw [ih M hMN']
      have hfalse : decide (N < M) = false := decide_eq_false (by omega)
      simp [hfalse]
    · have hEq : M = N + 1 := by omega
      subst hEq
      have hsame : (List.range N).countP (fun m => decide (m < N + 1)) =
          (List.range N).countP (fun m => decide (m < N)) := by
        refine List.countP_congr fun m hm => ?_
        rw [List.mem_range] at hm
        simp [hm, Nat.lt_succ_of_lt hm]
      rw [hsame, ih N le_rfl]
      simp

private theorem maxSingDPTable_getD_eq (G : GenReachGame) :
    ∀ k ≤ G.numVerts + 1,
      let tbl := (List.range k).foldl (maxSingDPStep G) (List.replicate G.numVerts 0)
      tbl.length = G.numVerts ∧
      (∀ x ∈ tbl, x ≤ G.numVerts) ∧
      ∀ t : Fin G.numVerts, t ∈ G.singletonTargetVerts →
        G.numVerts + 1 - k ≤ (G.attr {t}).card →
        tbl.getD t.val 0 = maxSingChainVal G t := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, fun x hx => by simp at hx; omega, fun t _ hcard => ?_⟩
    have hle : (G.attr {t}).card ≤ G.numVerts := by
      calc (G.attr {t}).card ≤ (Finset.univ : Finset (Fin G.numVerts)).card := Finset.card_le_univ _
        _ = G.numVerts := Fintype.card_fin G.numVerts
    omega
  | succ k ih =>
    intro hk1
    obtain ⟨hlen, hle, hih⟩ := ih (by omega)
    set prev := (List.range k).foldl (maxSingDPStep G) (List.replicate G.numVerts 0)
    have hfold : (List.range (k + 1)).foldl (maxSingDPStep G) (List.replicate G.numVerts 0) =
        maxSingDPStep G prev k := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    obtain ⟨hlen', hle'⟩ := maxSingDPStep_length_and_le G prev k
    refine ⟨hlen', hle', fun t ht hcard => ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact t.isLt)]
    simp only [maxSingDPStep, List.getElem_map, List.getElem_range]
    have ht_mem : t.val ∈ singletonVertsList G :=
      (mem_singletonVertsList_iff G t.val).mpr ⟨t.isLt, ht⟩
    have hpop : popcount (singletonAttrBits G t.val) = (G.attr {t}).card :=
      popcount_singletonAttrBits G t
    by_cases heq : (G.attr {t}).card = G.numVerts - k
    · have hcond : (decide (popcount (singletonAttrBits G t.val) = G.numVerts - k) &&
          decide (t.val ∈ singletonVertsList G)) = true := by
        simp [hpop, heq, ht_mem]
      simp only [hcond, ↓reduceIte]
      have hwt : (singletonVertsList G).countP
            (fun u => decide (singletonAttrBits G u = singletonAttrBits G t.val)) =
          sccWeight G t := by
        classical
        rw [List.countP_eq_length_filter]
        have hnd : ((singletonVertsList G).filter fun u =>
            decide (singletonAttrBits G u = singletonAttrBits G t.val)).Nodup :=
          (nodup_singletonVertsList G).filter _
        rw [← List.toFinset_card_of_nodup hnd, sccWeight]
        refine Finset.card_bij
          (fun u hu => ⟨u, ((mem_singletonVertsList_iff G u).mp
            (List.mem_filter.mp (List.mem_toFinset.mp hu)).1).1⟩)
          (fun u hu => ?_)
          (fun u₁ _ u₂ _ h => congrArg Fin.val h)
          (fun u hu => ?_)
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
          obtain ⟨hu_lt, hu_s⟩ := (mem_singletonVertsList_iff G u).mp h1
          have hb : singletonAttrBits G u = singletonAttrBits G t.val := decide_eq_true_iff.mp h2
          rw [singletonAttrBits_eq G ⟨u, hu_lt⟩, singletonAttrBits_eq G t] at hb
          have ha : G.attr {⟨u, hu_lt⟩} = G.attr {t} := by
            ext v
            have hv := congrArg (fun l => l.getD v.val false) hb
            rw [getD_finsetToBits, getD_finsetToBits] at hv
            exact by simpa using congrArg (· = true) hv
          exact Finset.mem_filter.mpr ⟨hu_s, ha⟩
        · obtain ⟨hu_s, hu_a⟩ := Finset.mem_filter.mp hu
          refine ⟨u.val, ?_, rfl⟩
          rw [List.mem_toFinset, List.mem_filter]
          refine ⟨(mem_singletonVertsList_iff G u.val).mpr ⟨u.isLt, hu_s⟩, ?_⟩
          rw [decide_eq_true_eq, singletonAttrBits_eq G u, singletonAttrBits_eq G t, hu_a]
      let strictAbove := G.singletonTargetVerts.filter fun t' => G.attr {t} ⊂ G.attr {t'}
      let M := strictAbove.sup (maxSingChainVal G)
      have hM_le : M ≤ G.numVerts := Finset.sup_le fun t' _ => maxSingChainVal_le_numVerts G t'
      have hbest : (List.range G.numVerts).countP (fun m =>
            (singletonVertsList G).any fun t' =>
              decide (G.numVerts - k < popcount (singletonAttrBits G t')) &&
              subsetBits G.numVerts (singletonAttrBits G t.val) (singletonAttrBits G t') &&
              decide (m + 1 ≤ prev.getD t' 0)) = M := by
        have hpred : ∀ m ∈ List.range G.numVerts,
            ((singletonVertsList G).any fun t' =>
              decide (G.numVerts - k < popcount (singletonAttrBits G t')) &&
              subsetBits G.numVerts (singletonAttrBits G t.val) (singletonAttrBits G t') &&
              decide (m + 1 ≤ prev.getD t' 0)) = true ↔ decide (m < M) = true := by
          intro m _
          rw [List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨t', ht'mem, hcond'⟩
            obtain ⟨ht'lt, ht's⟩ := (mem_singletonVertsList_iff G t').mp ht'mem
            let v : Fin G.numVerts := ⟨t', ht'lt⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
            obtain ⟨⟨hgt, hsubB⟩, hml⟩ := hcond'
            rw [show t' = v.val from rfl, popcount_singletonAttrBits G v] at hgt
            rw [show t' = v.val from rfl, singletonAttrBits_eq G t, singletonAttrBits_eq G v,
              subsetBits_finsetToBits] at hsubB
            have hss : G.attr {t} ⊂ G.attr {v} :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsubB, fun h => by rw [h] at heq; omega⟩
            have hv_mem : v ∈ strictAbove := Finset.mem_filter.mpr ⟨ht's, hss⟩
            have hpv : prev.getD v.val 0 = maxSingChainVal G v := hih v ht's (by omega)
            rw [show t' = v.val from rfl, hpv] at hml
            have hleM : maxSingChainVal G v ≤ M := Finset.le_sup (f := maxSingChainVal G) hv_mem
            omega
          · intro hmM
            have hne : strictAbove.Nonempty := by
              by_contra hemp
              dsimp only [M] at hmM
              rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hmM
              simp at hmM
            obtain ⟨v, hvmem, hvsup⟩ := Finset.exists_mem_eq_sup strictAbove hne (maxSingChainVal G)
            obtain ⟨hvs, hvss⟩ := Finset.mem_filter.mp hvmem
            have hgt : G.numVerts - k < (G.attr {v}).card := by
              have hlt := Finset.card_lt_card hvss
              omega
            have hpv : prev.getD v.val 0 = maxSingChainVal G v := hih v hvs (by omega)
            refine ⟨v.val, (mem_singletonVertsList_iff G v.val).mpr ⟨v.isLt, hvs⟩, ?_⟩
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
              popcount_singletonAttrBits G v, singletonAttrBits_eq G t, singletonAttrBits_eq G v,
              subsetBits_finsetToBits, hpv]
            exact ⟨⟨hgt, hvss.1⟩, by rw [← hvsup]; omega⟩
        rw [List.countP_congr hpred, countP_range_lt_eq G.numVerts M hM_le]
      rw [hwt, hbest]
      have hrec : sccWeight G t + M = maxSingChainVal G t :=
        (maxSingChainVal_eq_recurrence G t).symm
      rw [hrec]
      have hleN : maxSingChainVal G t ≤ G.numVerts := maxSingChainVal_le_numVerts G t
      simp [hleN]
    · have hcond : (decide (popcount (singletonAttrBits G t.val) = G.numVerts - k) &&
          decide (t.val ∈ singletonVertsList G)) = false := by
        simp [hpop, heq]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hprev_eq : prev.getD t.val 0 = maxSingChainVal G t := hih t ht (by omega)
      rw [hprev_eq]
      have hleN : maxSingChainVal G t ≤ G.numVerts := maxSingChainVal_le_numVerts G t
      simp [hleN]

theorem solveMaxPromiseSingBool_eq_true_iff (x : MaxGenReachInstance) :
    solveMaxPromiseSingBool x = true ↔ x ∈ MaxGenReachPromiseSingleton := by
  obtain ⟨G, k⟩ := x
  simp only [solveMaxPromiseSingBool, mem_MaxGenReachPromiseSingleton_iff,
    Bool.and_eq_true, allTargetsCardBool_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true]
  refine and_congr_right fun hSing => ?_
  rw [evWinsMaxGenReachPromise_singleton_iff G hSing k]
  refine or_congr_right ?_
  have htbl := (maxSingDPTable_getD_eq G (G.numVerts + 1) le_rfl).2.2
  constructor
  · rintro ⟨t, htmem, hstart, hkle⟩
    obtain ⟨hlt, hts⟩ := (mem_singletonVertsList_iff G t).mp htmem
    let v : Fin G.numVerts := ⟨t, hlt⟩
    have hst : G.start ∈ G.attr {v} := by
      rw [show t = v.val from rfl, singletonAttrBits_eq G v, getD_finsetToBits] at hstart
      exact decide_eq_true_iff.mp hstart
    have hdp : (maxSingDPTable G).getD v.val 0 = maxSingChainVal G v := htbl v hts (by omega)
    exact ⟨v, hts, hst, by rwa [← hdp]⟩
  · rintro ⟨v, hvs, hst, hkle⟩
    have hdp : (maxSingDPTable G).getD v.val 0 = maxSingChainVal G v := htbl v hvs (by omega)
    refine ⟨v.val, (mem_singletonVertsList_iff G v.val).mpr ⟨v.isLt, hvs⟩, ?_, by rwa [hdp]⟩
    rw [singletonAttrBits_eq G v, getD_finsetToBits]
    exact decide_eq_true hst

private theorem length_encList_encUnary_le (B : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) →
      (encList encUnary l).length ≤ l.length * (2 * B + 4) + 2
  | [], _ => by enc_len
  | a :: tl, h => by
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have htl := length_encList_encUnary_le B tl (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hstep : (encList encUnary (a :: tl)).length ≤
        (encList encUnary tl).length + (2 * a + 4) := by enc_len
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem computableInPolyTime_maxSingDPTable :
    ComputableInPolyTime maxSingDPTable encGame (encList encUnary) := by
  have hinit : ComputableInPolyTime (fun G : GenReachGame => List.replicate G.numVerts 0)
      encGame (encList encUnary) :=
    (mapWithInput (f := fun _ _ => (0 : ℕ)) (range.comp computableInPolyTime_numVerts)
      (const (encIn := encPair encGame encUnary) (encOut := encUnary) 0)).of_enc_eq fun G => by
        refine congrArg (encList encUnary) ?_
        simp
  have hrange : ComputableInPolyTime (fun G : GenReachGame => List.range (G.numVerts + 1))
      encGame (encList encUnary) :=
    range.comp (unary_add.comp (computableInPolyTime_numVerts.prod (const 1)))
  let encStep := encPair (encPair encGame (encList encUnary)) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (GenReachGame × List ℕ) × ℕ => maxSingDPStep q.1.1 q.1.2 q.2)
      encStep (encList encUnary) := by
    have hG : ComputableInPolyTime (fun q : (GenReachGame × List ℕ) × ℕ => q.1.1) encStep encGame :=
      (fst encGame (encList encUnary)).comp (fst (encPair encGame (encList encUnary)) encUnary)
    have htbl : ComputableInPolyTime (fun q : (GenReachGame × List ℕ) × ℕ => q.1.2)
        encStep (encList encUnary) :=
      (snd encGame (encList encUnary)).comp (fst (encPair encGame (encList encUnary)) encUnary)
    have hd : ComputableInPolyTime (fun q : (GenReachGame × List ℕ) × ℕ => q.2) encStep encUnary :=
      snd (encPair encGame (encList encUnary)) encUnary
    have hN := computableInPolyTime_numVerts.comp hG
    refine mapWithInput (range.comp hN) ?_
    let encT := encPair encStep encUnary
    have hq := fst encStep encUnary
    have ht := snd encStep encUnary
    have hGt := hG.comp hq
    have htblt := htbl.comp hq
    have hdt := hd.comp hq
    have hNt := hN.comp hq
    have hct := unary_sub.comp (hNt.prod hdt)
    have hsv := computableInPolyTime_singletonVertsList.comp hGt
    have hat := computableInPolyTime_singletonAttrBits.comp (hGt.prod ht)
    have hpop := computableInPolyTime_popcount.comp hat
    have hcond := bool_and.comp ((unary_eq' hpop hct).prod (decide_mem hsv ht))
    have hwt : ComputableInPolyTime
        (fun p : ((GenReachGame × List ℕ) × ℕ) × ℕ =>
          (singletonVertsList p.1.1.1).countP fun u =>
            decide (singletonAttrBits p.1.1.1 u = singletonAttrBits p.1.1.1 p.2))
        encT encUnary := by
      refine countPWithInput hsv ?_
      have h1 := fst encT encUnary
      have hu := snd encT encUnary
      exact decide_eq' (encB := encBits)
        (computableInPolyTime_singletonAttrBits.comp ((hGt.comp h1).prod hu))
        (hat.comp h1)
    have hbest : ComputableInPolyTime
        (fun p : ((GenReachGame × List ℕ) × ℕ) × ℕ =>
          (List.range p.1.1.1.numVerts).countP fun m =>
            (singletonVertsList p.1.1.1).any fun t' =>
              decide (p.1.1.1.numVerts - p.1.2 < popcount (singletonAttrBits p.1.1.1 t')) &&
              subsetBits p.1.1.1.numVerts
                (singletonAttrBits p.1.1.1 p.2) (singletonAttrBits p.1.1.1 t') &&
              decide (m + 1 ≤ p.1.1.2.getD t' 0))
        encT encUnary := by
      refine countPWithInput (range.comp hNt) ?_
      let encM := encPair encT encUnary
      have h1 := fst encT encUnary
      have hm := snd encT encUnary
      refine anyWithInput (hsv.comp h1) ?_
      have h2 := fst encM encUnary
      have ht' := snd encM encUnary
      have hG2 := (hGt.comp h1).comp h2
      have hN2 := (hNt.comp h1).comp h2
      have hc2 := (hct.comp h1).comp h2
      have hat2 := (hat.comp h1).comp h2
      have hat' := computableInPolyTime_singletonAttrBits.comp (hG2.prod ht')
      have hpop' := computableInPolyTime_popcount.comp hat'
      have h1_lt := unary_lt' hc2 hpop'
      have h2_sub := computableInPolyTime_subsetBits.comp ((hN2.prod hat2).prod hat')
      have h3_le := unary_le' (unary_add.comp ((hm.comp h2).prod (const 1)))
        (listGetDWithInput ((htblt.comp h1).comp h2) ht' 0)
      exact bool_and.comp ((bool_and.comp (h1_lt.prod h2_sub)).prod h3_le)
    have hsum := unary_add.comp (hwt.prod hbest)
    have hthen := ite (unary_le' hsum hNt) hsum hNt
    have hcur := listGetDWithInput htblt ht 0
    have helse := ite (unary_le' hcur hNt) hcur hNt
    exact ite hcond hthen helse
  exact foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := maxSingDPStep) hinit ⟨hrange, hstep, inferInstance, inferInstance⟩
    (growth := fun G => (encGame G).length * (2 * (encGame G).length + 4) + 2)
    ⟨(PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 4))).add (.const 2),
      fun G tbl d _ => by
        obtain ⟨hlen, hle⟩ := maxSingDPStep_length_and_le G tbl d
        have hlen_enc := length_encList_encUnary_le G.numVerts (maxSingDPStep G tbl d) hle
        rw [hlen] at hlen_enc
        have hV : G.numVerts ≤ (encGame G).length := G.numVerts_le_length_encode
        have hmul : G.numVerts * (2 * G.numVerts + 4) ≤
            (encGame G).length * (2 * (encGame G).length + 4) :=
          Nat.mul_le_mul hV (by omega)
        omega⟩

/-- **Theorem 10(1) (`thm:maxgrp2p`, `main.tex:762`)**: `MaxGenReachPromiseSingleton ∈ P`. -/
theorem maxGenReachPromiseSingleton_mem_P :
    MaxGenReachPromiseSingleton ∈ P encMaxGenReach := by
  refine ⟨solveMaxPromiseSingBool, ?_, fun x => (solveMaxPromiseSingBool_eq_true_iff x).symm⟩
  have hG := computableInPolyTime_maxGenReach_game
  have hk := computableInPolyTime_maxGenReach_threshold
  have hsing := (computableInPolyTime_allTargetsCardBool 1).comp hG
  have hk0 := decide_eq' (encB := encNat) hk (const 0)
  have htbl := computableInPolyTime_maxSingDPTable.comp hG
  have hsv := computableInPolyTime_singletonVertsList.comp hG
  have hany : ComputableInPolyTime
      (fun x : MaxGenReachInstance =>
        (singletonVertsList x.game).any fun t =>
          (singletonAttrBits x.game t).getD x.game.start.val false &&
            decide (x.threshold ≤ (maxSingDPTable x.game).getD t 0))
      encMaxGenReach encBool := by
    refine anyWithInput hsv ?_
    have h1 := fst encMaxGenReach encUnary
    have ht := snd encMaxGenReach encUnary
    have hG1 := hG.comp h1
    have hst := bitsGetDWithInput (computableInPolyTime_singletonAttrBits.comp (hG1.prod ht))
      (computableInPolyTime_startVal.comp hG1) false
    have hle := binary_le' (hk.comp h1)
      (unary_to_binary.comp (listGetDWithInput (htbl.comp h1) ht 0))
    exact bool_and.comp (hst.prod hle)
  exact bool_and.comp (hsing.prod (bool_or.comp (hk0.prod hany)))

end Papers.arxiv_2509_14091
