module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.AFCEUpperBound
public import Papers.arxiv_2507_11509.StochHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared DP-Variable LP Infrastructure and `NP`-Completeness for NFCCE

Provides the flat `Nodup` DP-variable index lists (`allIS`, `allISPair`, `allActISPair`), the
polymorphic Bellman `θ`-block emitter (`bellmanThetaBlock`), and the integer LP emitter proving
`NP`-completeness of `NFCCEThreshold` (part of Theorem 2 / `theo:Correlated-NPCom`).
-/

public section

namespace Papers.arxiv_2507_11509

open Finset Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Generic `Nodup` Index Lists and Polymorphic Bellman `θ`-Block -/

private theorem mem_flatten_map_pair {α β : Type*} {L : List α} {f : α → List β}
    {a : α} {b : β} :
    (a, b) ∈ (L.map fun x => (f x).map fun y => (x, y)).flatten ↔ a ∈ L ∧ b ∈ f a := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hab⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨hx, hy⟩
  · rintro ⟨ha, hb⟩
    exact ⟨(f a).map fun y => (a, y), List.mem_map.mpr ⟨a, ha, rfl⟩,
      List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem nodup_flatten_map_pair {α β : Type*} {L : List α} {f : α → List β}
    (hL : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup) :
    ((L.map fun x => (f x).map fun y => (x, y)).flatten).Nodup := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.flatten_cons, List.nodup_append]
    refine ⟨(hf a (List.mem_cons_self ..)).map (fun _ _ h => (Prod.mk.inj h).2),
      ih hL.2 fun x hx => hf x (List.mem_cons_of_mem _ hx), ?_⟩
    intro p1 hp1 p2 hp2 heq
    subst heq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp1
    exact hL.1 (mem_flatten_map_pair.mp hp2).1

theorem sum_fin_list_eq_single {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) {a : α} (ha : a ∈ L) (g : ℕ → ℝ) :
    (∑ k : Fin L.length, (if L[k.1] = a then (1 : ℝ) else 0) * g k.1) = g (L.idxOf a) := by
  have hlt : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
  let k0 : Fin L.length := ⟨L.idxOf a, hlt⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0, List.getElem_idxOf hlt]
  · intro k _ hk
    have hne : L[k.1] ≠ a := by
      intro heq
      apply hk
      apply Fin.ext
      have hget : L[k.1] = L[k0.1] := heq.trans (List.getElem_idxOf hlt).symm
      exact (hL.getElem_inj_iff (i := k.1) (j := k0.1)).mp hget
    simp [hne]
  · intro h; exact absurd (mem_univ k0) h

theorem sum_fin_list_eq_filter_infoSet {α : Type*} [DecidableEq α]
    {G : EFG} (i : Fin G.numPlayers)
    (L : List (α × ℕ)) (hL : L.Nodup) (key : α)
    (hmem : ∀ J : G.InfoSet i, (key, J.1) ∈ L)
    (hiff : ∀ J, (key, J) ∈ L → J ∈ G.infoSetsList i.1)
    (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℝ) :
    (∑ k : Fin L.length,
        (if L[k.1].1 = key ∧ p L[k.1].2 then (1 : ℝ) else 0) * g k.1) =
      ∑ J ∈ univ.filter (fun J : G.InfoSet i => p J.1), g (L.idxOf (key, J.1)) := by
  classical
  have hLsum : (∑ k : Fin L.length,
      (if L[k.1].1 = key ∧ p L[k.1].2 then (1 : ℝ) else 0) * g k.1) =
      ∑ k ∈ univ.filter (fun k : Fin L.length => L[k.1].1 = key ∧ p L[k.1].2), g k.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hLsum]
  symm
  refine Finset.sum_bij
    (fun (J : G.InfoSet i) _ => ⟨L.idxOf (key, J.1), List.idxOf_lt_length_iff.mpr (hmem J)⟩)
    (fun J hJ => ?_) (fun J1 _ J2 _ heq => ?_) (fun k hk => ?_) (fun _ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and] at hJ ⊢
    have hlt : L.idxOf (key, J.1) < L.length := List.idxOf_lt_length_iff.mpr (hmem J)
    rw [List.getElem_idxOf hlt]
    exact ⟨rfl, hJ⟩
  · have hidx : L.idxOf (key, J1.1) = L.idxOf (key, J2.1) := congrArg Fin.val heq
    have hlt1 : L.idxOf (key, J1.1) < L.length := List.idxOf_lt_length_iff.mpr (hmem J1)
    have hlt2 : L.idxOf (key, J2.1) < L.length := List.idxOf_lt_length_iff.mpr (hmem J2)
    have hpair : (key, J1.1) = (key, J2.1) := by
      rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
      congr 1
    exact Subtype.ext (Prod.mk.inj hpair).2
  · simp only [mem_filter, mem_univ, true_and] at hk
    have hmemk : (key, L[k.1].2) ∈ L := by
      have : (key, L[k.1].2) = L[k.1] := Prod.ext hk.1.symm rfl
      rw [this]
      exact List.getElem_mem k.2
    let J : G.InfoSet i := ⟨L[k.1].2, hiff _ hmemk⟩
    refine ⟨J, mem_filter.mpr ⟨mem_univ _, hk.2⟩, ?_⟩
    apply Fin.ext
    have hlt : L.idxOf (key, J.1) < L.length := List.idxOf_lt_length_iff.mpr (hmem J)
    have hget : L[L.idxOf (key, J.1)] = L[k.1] := by
      rw [List.getElem_idxOf hlt]
      exact Prod.ext hk.1.symm rfl
    exact (hL.getElem_inj_iff (i := L.idxOf (key, J.1)) (j := k.1)).mp hget

/-- Polymorphic Bellman `θ`-block: `+1` for each `(key, J)` whose history equals `h`, and `-1` for
`(key, I')`. -/
@[expose] def bellmanThetaBlock {α : Type} [DecidableEq α] (G : EFG) (i : ℕ) (h : List (ℕ × ℕ))
    (key : α) (I' : ℕ) (L : List (α × ℕ)) : List ℤ :=
  L.map fun q =>
    (if decide (q.1 = key) && decide (G.infoSetHistoryFast i q.2 = h) then (1 : ℤ) else 0) -
    (if decide (q = (key, I')) then (1 : ℤ) else 0)

theorem bellmanThetaBlock_sum {α : Type} [DecidableEq α]
    {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers} {L : List (α × ℕ)} (hL : L.Nodup)
    {key : α} (hmem : ∀ J : G.InfoSet i, (key, J.1) ∈ L)
    (hiff : ∀ J, (key, J) ∈ L → J ∈ G.infoSetsList i.1)
    (h : List (ℕ × ℕ)) (I' : G.InfoSet i) (off : ℕ) (x : ℕ → ℝ) :
    ∑ k ∈ Finset.range (bellmanThetaBlock G i.1 h key I'.1 L).length,
      ((bellmanThetaBlock G i.1 h key I'.1 L).getD k 0 : ℝ) * x (off + k) =
      (∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h),
        x (off + L.idxOf (key, J.1))) -
      x (off + L.idxOf (key, I'.1)) := by
  classical
  unfold bellmanThetaBlock
  rw [linIneqSat_sum_map_list_shifted]
  have hsplit : (∑ k : Fin L.length,
      (((if decide (L[k.1].1 = key) && decide (G.infoSetHistoryFast i.1 L[k.1].2 = h)
          then (1 : ℤ) else 0) -
        (if decide (L[k.1] = (key, I'.1)) then (1 : ℤ) else 0) : ℤ) : ℝ) * x (off + k.1)) =
      (∑ k : Fin L.length,
        (if L[k.1].1 = key ∧ G.infoSetHistoryFast i.1 L[k.1].2 = h then (1 : ℝ) else 0) *
          x (off + k.1)) -
      (∑ k : Fin L.length,
        (if L[k.1] = (key, I'.1) then (1 : ℝ) else 0) * x (off + k.1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_sub, sub_mul]
    congr 1
    · by_cases h1 : L[k.1].1 = key ∧ G.infoSetHistoryFast i.1 L[k.1].2 = h
      · simp [h1.1, h1.2]
      · have hbool : (decide (L[k.1].1 = key) && decide (G.infoSetHistoryFast i.1 L[k.1].2 = h)) =
            false := Bool.eq_false_iff.mpr fun ht => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h1 ht
        simp [h1, hbool]
    · by_cases h2 : L[k.1] = (key, I'.1) <;> simp [h2]
  rw [hsplit, sum_fin_list_eq_single L hL (hmem I') (fun k => x (off + k)),
    sum_fin_list_eq_filter_infoSet i L hL key hmem hiff
      (fun J => G.infoSetHistoryFast i.1 J = h) (fun k => x (off + k))]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp [G.infoSetHistoryFast_eq hG J]

theorem computableInPolyTime_bellmanThetaBlock {α : Type} [DecidableEq α]
    {encA : α ↪ List Bool} :
    ComputableInPolyTime
      (fun p : ((EFG × ℕ) × (List (ℕ × ℕ) × (α × ℕ))) × List (α × ℕ) =>
        bellmanThetaBlock p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair
        (encPair (encPair encEFG encUnary)
          (encPair (encList (encPair encNat encUnary)) (encPair encA encNat)))
        (encList (encPair encA encNat)))
      (encList encIntBin) := by
  let encGI := encPair encEFG encUnary
  let encH := encList (encPair encNat encUnary)
  let encKI := encPair encA encNat
  let encLeft := encPair encGI (encPair encH encKI)
  let encL := encList encKI
  let encIn := encPair encLeft encL
  have hL := snd encLeft encL
  have hstep : ComputableInPolyTime
      (fun r : (((EFG × ℕ) × (List (ℕ × ℕ) × (α × ℕ))) × List (α × ℕ)) × (α × ℕ) =>
        (if decide (r.2.1 = r.1.1.2.2.1) &&
              decide (r.1.1.1.1.infoSetHistoryFast r.1.1.1.2 r.2.2 = r.1.1.2.1) then (1 : ℤ)
          else 0) -
        (if decide (r.2 = r.1.1.2.2) then (1 : ℤ) else 0))
      (encPair encIn encKI) encIntBin := by
    let encR := encPair encIn encKI
    have hleft := (fst encLeft encL).comp (fst encIn encKI)
    have hGI := (fst encGI (encPair encH encKI)).comp hleft
    have hG := (fst encEFG encUnary).comp hGI
    have hi := (snd encEFG encUnary).comp hGI
    have hHKI := (snd encGI (encPair encH encKI)).comp hleft
    have hh := (fst encH encKI).comp hHKI
    have hKI := (snd encH encKI).comp hHKI
    have hkey := (fst encA encNat).comp hKI
    have hq := snd encIn encKI
    have hq1 := (fst encA encNat).comp hq
    have hq2 := (snd encA encNat).comp hq
    have hhist := computableInPolyTime_infoSetHistoryFast.comp (hG.prod (hi.prod hq2))
    have hc1 := bool_and' (decide_eq' hq1 hkey) (decide_eq' hhist hh)
    have ht1 : ComputableInPolyTime
        (fun r : _ => if decide (r.2.1 = r.1.1.2.2.1) &&
            decide (r.1.1.1.1.infoSetHistoryFast r.1.1.1.2 r.2.2 = r.1.1.2.1) then
          (1 : ℤ) else 0) (encPair encIn encKI) encIntBin :=
      polyTime_of_eq (ComputableInPolyTime.ite hc1 (const (encOut := encIntBin) (1 : ℤ))
        (const (encOut := encIntBin) (0 : ℤ))) fun _ => rfl
    have ht2 : ComputableInPolyTime
        (fun r : _ => if decide (r.2 = r.1.1.2.2) then (1 : ℤ) else 0)
        (encPair encIn encKI) encIntBin :=
      polyTime_of_eq (ComputableInPolyTime.ite (decide_eq' hq hKI)
        (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))) fun _ => rfl
    exact polyTime_of_eq (intBin_sub' ht1 ht2) fun _ => rfl
  exact polyTime_of_eq (mapWithInput hL hstep) fun _ => rfl

/-- Flat `Nodup` list of all `(i, J)` pairs (`i < G.numPlayers`, `J ∈ G.infoSetsDedup i`). -/
@[expose] def allIS (G : EFG) : List (ℕ × ℕ) :=
  ((List.range G.numPlayers).map fun i => (G.infoSetsDedup i).map fun J => (i, J)).flatten

/-- Flat `Nodup` list of all `((i, I), J)` triples for EFCCE DP variables. -/
@[expose] def allISPair (G : EFG) : List ((ℕ × ℕ) × ℕ) :=
  ((allIS G).map fun p => (G.infoSetsDedup p.1).map fun J => (p, J)).flatten

/-- Flat `Nodup` list of all `((i, I), a)` triples (`a < G.arityFast i I`). -/
@[expose] def allISAct (G : EFG) : List ((ℕ × ℕ) × ℕ) :=
  ((allIS G).map fun p => (List.range (G.arityFast p.1 p.2)).map fun a => (p, a)).flatten

/-- Flat `Nodup` list of all `(((i, I), a), J)` tuples for EFCE DP variables. -/
@[expose] def allActISPair (G : EFG) : List (((ℕ × ℕ) × ℕ) × ℕ) :=
  ((allISAct G).map fun pa => (G.infoSetsDedup pa.1.1).map fun J => (pa, J)).flatten

theorem allIS_nodup (G : EFG) : (allIS G).Nodup :=
  nodup_flatten_map_pair List.nodup_range fun i _ => G.nodup_infoSetsDedup i

theorem mem_allIS_iff (G : EFG) (i J : ℕ) :
    (i, J) ∈ allIS G ↔ i < G.numPlayers ∧ J ∈ G.infoSetsList i := by
  unfold allIS
  rw [mem_flatten_map_pair, List.mem_range, G.mem_infoSetsDedup_iff]

theorem allISPair_nodup (G : EFG) : (allISPair G).Nodup :=
  nodup_flatten_map_pair (allIS_nodup G) fun p _ => G.nodup_infoSetsDedup p.1

theorem mem_allISPair_iff (G : EFG) (i I J : ℕ) :
    ((i, I), J) ∈ allISPair G ↔
      i < G.numPlayers ∧ I ∈ G.infoSetsList i ∧ J ∈ G.infoSetsList i := by
  unfold allISPair
  rw [mem_flatten_map_pair, mem_allIS_iff, G.mem_infoSetsDedup_iff, and_assoc]

theorem allISAct_nodup (G : EFG) : (allISAct G).Nodup :=
  nodup_flatten_map_pair (allIS_nodup G) fun _ _ => List.nodup_range

theorem mem_allISAct_iff (G : EFG) (i I a : ℕ) :
    ((i, I), a) ∈ allISAct G ↔
      i < G.numPlayers ∧ I ∈ G.infoSetsList i ∧ a < G.arityFast i I := by
  unfold allISAct
  rw [mem_flatten_map_pair, mem_allIS_iff, List.mem_range, and_assoc]

theorem allActISPair_nodup (G : EFG) : (allActISPair G).Nodup :=
  nodup_flatten_map_pair (allISAct_nodup G) fun pa _ => G.nodup_infoSetsDedup pa.1.1

theorem mem_allActISPair_iff (G : EFG) (i I a J : ℕ) :
    (((i, I), a), J) ∈ allActISPair G ↔
      i < G.numPlayers ∧ I ∈ G.infoSetsList i ∧ a < G.arityFast i I ∧
        J ∈ G.infoSetsList i := by
  unfold allActISPair
  rw [mem_flatten_map_pair, mem_allISAct_iff, G.mem_infoSetsDedup_iff, and_assoc, and_assoc]

theorem computableInPolyTime_allIS :
    ComputableInPolyTime allIS encEFG (encList (encPair encUnary encNat)) := by
  have hnp := encEFG_numPlayers_polyTime id'
  have hstep : ComputableInPolyTime
      (fun p : EFG × ℕ => (p.1.infoSetsDedup p.2).map fun J => (p.2, J))
      (encPair encEFG encUnary) (encList (encPair encUnary encNat)) := by
    have hIS := computableInPolyTime_infoSetsDedup.comp
      ((fst encEFG encUnary).prod (unary_to_binary.comp (snd encEFG encUnary)))
    exact polyTime_of_eq (mapWithInput hIS
      (((snd encEFG encUnary).comp (fst (encPair encEFG encUnary) encNat)).prod
        (snd (encPair encEFG encUnary) encNat))) fun _ => rfl
  exact polyTime_of_eq (flatMap_map_polyTime (unary_range' hnp) hstep) fun _ => rfl

theorem computableInPolyTime_allISPair :
    ComputableInPolyTime allISPair encEFG (encList (encPair (encPair encUnary encNat) encNat)) := by
  have hstep : ComputableInPolyTime
      (fun q : EFG × (ℕ × ℕ) => (q.1.infoSetsDedup q.2.1).map fun J => (q.2, J))
      (encPair encEFG (encPair encUnary encNat))
      (encList (encPair (encPair encUnary encNat) encNat)) := by
    have hG := fst encEFG (encPair encUnary encNat)
    have hp := snd encEFG (encPair encUnary encNat)
    have hi := (fst encUnary encNat).comp hp
    have hIS : ComputableInPolyTime
        (fun q : EFG × (ℕ × ℕ) => q.1.infoSetsDedup q.2.1)
        (encPair encEFG (encPair encUnary encNat)) (encList encNat) :=
      polyTime_of_eq (computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi)))
        fun _ => rfl
    have hpair : ComputableInPolyTime
        (fun r : (EFG × (ℕ × ℕ)) × ℕ => (r.1.2, r.2))
        (encPair (encPair encEFG (encPair encUnary encNat)) encNat)
        (encPair (encPair encUnary encNat) encNat) :=
      polyTime_of_eq
        ((hp.comp (fst (encPair encEFG (encPair encUnary encNat)) encNat)).prod
          (snd (encPair encEFG (encPair encUnary encNat)) encNat)) fun _ => rfl
    exact mapWithInput (f := fun q J => (q.2, J)) hIS hpair
  exact flatMap_map_polyTime (l := allIS)
    (f := fun G p => (G.infoSetsDedup p.1).map fun J => (p, J))
    computableInPolyTime_allIS hstep

theorem computableInPolyTime_allISAct :
    ComputableInPolyTime allISAct encEFG
      (encList (encPair (encPair encUnary encNat) encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun q : EFG × (ℕ × ℕ) => (List.range (q.1.arityFast q.2.1 q.2.2)).map fun a => (q.2, a))
      (encPair encEFG (encPair encUnary encNat))
      (encList (encPair (encPair encUnary encNat) encUnary)) := by
    have hG := fst encEFG (encPair encUnary encNat)
    have hp := snd encEFG (encPair encUnary encNat)
    have hi := (fst encUnary encNat).comp hp
    have hI := (snd encUnary encNat).comp hp
    have har : ComputableInPolyTime
        (fun q : EFG × (ℕ × ℕ) => q.1.arityFast q.2.1 q.2.2)
        (encPair encEFG (encPair encUnary encNat)) encUnary :=
      polyTime_of_eq (computableInPolyTime_arityFast.comp
        (hG.prod ((unary_to_binary.comp hi).prod hI))) fun _ => rfl
    have hpair : ComputableInPolyTime
        (fun r : (EFG × (ℕ × ℕ)) × ℕ => (r.1.2, r.2))
        (encPair (encPair encEFG (encPair encUnary encNat)) encUnary)
        (encPair (encPair encUnary encNat) encUnary) :=
      polyTime_of_eq
        ((hp.comp (fst (encPair encEFG (encPair encUnary encNat)) encUnary)).prod
          (snd (encPair encEFG (encPair encUnary encNat)) encUnary)) fun _ => rfl
    exact mapWithInput (f := fun q a => (q.2, a)) (unary_range' har) hpair
  exact flatMap_map_polyTime (l := allIS)
    (f := fun G p => (List.range (G.arityFast p.1 p.2)).map fun a => (p, a))
    computableInPolyTime_allIS hstep

theorem computableInPolyTime_allActISPair :
    ComputableInPolyTime allActISPair encEFG
      (encList (encPair (encPair (encPair encUnary encNat) encUnary) encNat)) := by
  have hstep : ComputableInPolyTime
      (fun q : EFG × ((ℕ × ℕ) × ℕ) => (q.1.infoSetsDedup q.2.1.1).map fun J => (q.2, J))
      (encPair encEFG (encPair (encPair encUnary encNat) encUnary))
      (encList (encPair (encPair (encPair encUnary encNat) encUnary) encNat)) := by
    have hG := fst encEFG (encPair (encPair encUnary encNat) encUnary)
    have hpa := snd encEFG (encPair (encPair encUnary encNat) encUnary)
    have hi := (fst encUnary encNat).comp ((fst (encPair encUnary encNat) encUnary).comp hpa)
    have hIS : ComputableInPolyTime
        (fun q : EFG × ((ℕ × ℕ) × ℕ) => q.1.infoSetsDedup q.2.1.1)
        (encPair encEFG (encPair (encPair encUnary encNat) encUnary)) (encList encNat) :=
      polyTime_of_eq (computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi)))
        fun _ => rfl
    have hpair : ComputableInPolyTime
        (fun r : (EFG × ((ℕ × ℕ) × ℕ)) × ℕ => (r.1.2, r.2))
        (encPair (encPair encEFG (encPair (encPair encUnary encNat) encUnary)) encNat)
        (encPair (encPair (encPair encUnary encNat) encUnary) encNat) :=
      polyTime_of_eq
        ((hpa.comp (fst (encPair encEFG (encPair (encPair encUnary encNat) encUnary)) encNat)).prod
          (snd (encPair encEFG (encPair (encPair encUnary encNat) encUnary)) encNat)) fun _ => rfl
    exact mapWithInput (f := fun q J => (q.2, J)) hIS hpair
  exact flatMap_map_polyTime (l := allISAct)
    (f := fun G pa => (G.infoSetsDedup pa.1.1).map fun J => (pa, J))
    computableInPolyTime_allISAct hstep

/-- Support guard for **NFCCE**, whose Carathéodory bound is `|V| * (|P| + 1) + 1`. -/
@[expose] def rawSupportGuardNFCCE (p : EFGInstance × List RawProfile) : Bool :=
  p.1.validBool &&
  decide (p.2.length ≤ p.1.game.nodes.length * (p.1.game.numPlayers + 1) + 1) &&
  p.2.all (rawProfileValid p.1.game)

@[fun_prop]
private theorem computableInPolyTime_rawSupportGuardNFCCE :
    ComputableInPolyTime rawSupportGuardNFCCE
      (encPair encEFGInstance (encList encRawProfile)) encBool := by
  let encIn := encPair encEFGInstance (encList encRawProfile)
  have hI := fst encEFGInstance (encList encRawProfile)
  have hS := snd encEFGInstance (encList encRawProfile)
  have hG := encEFGInstance_game_polyTime hI
  have hval := computableInPolyTime_instanceValidBool.comp hI
  have hSlen := (length encRawProfile).comp hS
  have hN := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hP := encEFG_numPlayers_polyTime hG
  have hB := binary_add' (binary_mul' (unary_to_binary.comp hN)
    (binary_add' (unary_to_binary.comp hP) (const 1))) (const 1)
  have hlenOk := binary_le' (unary_to_binary.comp hSlen) hB
  have hstep : ComputableInPolyTime
      (fun q : (EFGInstance × List RawProfile) × RawProfile =>
        rawProfileValid q.1.1.game q.2)
      (encPair encIn encRawProfile) encBool :=
    polyTime_of_eq (computableInPolyTime_rawProfileValid.comp
      ((encEFGInstance_game_polyTime (hI.comp (fst _ _))).prod (snd _ _))) fun _ => rfl
  exact polyTime_of_eq (bool_and' (bool_and' hval hlenOk) (allWithInput hS hstep)) fun _ => rfl

/-! ### 2. Integer LP Emitter and `NP`-Completeness for NFCCE -/

/-- Scaled `x_r` coefficient in the NFCCE Bellman constraint `(i, h)`. -/
@[expose] def nfcceBellmanXCoeff (G : EFG) (i : ℕ) (h : List (ℕ × ℕ)) (raw : RawProfile) : ℤ :=
  ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v && decide (G.playerHistoryFast i v = h) && rawMatchesNFCCE G raw i v then
      G.scaledLeafPayoff v i
    else 0).sum

/-- Scaled `x_r` coefficient in the NFCCE root inequality for player `i`. -/
@[expose] def nfcceRootXCoeff (G : EFG) (i : ℕ) (raw : RawProfile) : ℤ :=
  ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v then
      (if decide (G.playerHistoryFast i v = []) && rawMatchesNFCCE G raw i v then
        G.scaledLeafPayoff v i else 0) -
      (if rawMatchesNode G raw v then G.scaledLeafPayoff v i else 0)
    else 0).sum

/-- Single Bellman LP row for NFCCE at `(i, I', a')`. -/
@[expose] def nfcceBellmanRow (G : EFG) (S : List RawProfile) (i I' a' : ℕ) : LinearInequality :=
  let h := G.infoSetHistoryFast i I' ++ [(I', a')]
  ⟨(S.map fun raw => nfcceBellmanXCoeff G i h raw) ++
    bellmanThetaBlock G i h i I' (allIS G), 0⟩

/-- Single root LP row for NFCCE at player `i`. -/
@[expose] def nfcceRootRow (G : EFG) (S : List RawProfile) (i : ℕ) : LinearInequality :=
  ⟨(S.map fun raw => nfcceRootXCoeff G i raw) ++
    ((allIS G).map fun q =>
      if decide (q.1 = i) && decide (G.infoSetHistoryFast i q.2 = []) then (1 : ℤ) else 0), 0⟩

/-- Bellman LP rows for NFCCE at `(i, I')`. -/
@[expose] def nfcceRowsI (G : EFG) (S : List RawProfile) (i I' : ℕ) : List LinearInequality :=
  (List.range (G.arityFast i I')).map fun a' => nfcceBellmanRow G S i I' a'

/-- All NFCCE deviation LP rows for player `i`. -/
@[expose] def nfcceRowsP (G : EFG) (S : List RawProfile) (i : ℕ) : List LinearInequality :=
  nfcceRootRow G S i :: ((G.infoSetsDedup i).map fun I' => nfcceRowsI G S i I').flatten

/-- Full integer LP system for **NFCCE**. -/
@[expose] def nfcceRows (inst : EFGInstance) (S : List RawProfile) : List LinearInequality :=
  let G := inst.game
  baseRows inst S ++
  ((List.range G.numPlayers).map fun i => nfcceRowsP G S i).flatten

private theorem nfcceBellmanXCoeff_cast_real {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) (i : Fin G.numPlayers) (h : List (ℕ × ℕ)) :
    (nfcceBellmanXCoeff G i.1 h raw : ℝ) =
      (G.cpDenom : ℝ) *
        ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            G.indHistoryTuple (rawToPureProfile hG raw hraw) (G.nfcceDevHistTuple i v.1) := by
  classical
  unfold nfcceBellmanXCoeff
  rw [list_sum_map_range_cast_real, EFG.leaves_eq, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hleaf : G.isLeaf v.1 = true
  · simp only [hleaf, Bool.true_and, ↓reduceIte]
    rw [G.playerHistoryFast_eq_playerHistory hG.1 v.2]
    by_cases hh : G.playerHistory i.1 v.1 = h
    · simp only [hh, decide_true, Bool.true_and, ↓reduceIte, G.indHistoryTuple_eq_ite]
      have hm := rawMatchesNFCCE_eq_true_iff hG hraw (i := i) v.2
      by_cases hmn : G.matchesHistoryTuple (rawToPureProfile hG raw hraw)
          (G.nfcceDevHistTuple i v.1)
      · simp only [hm.mpr hmn, ↓reduceIte, hmn, mul_one]
        rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]; ring
      · have hmf : rawMatchesNFCCE G raw i.1 v.1 = false :=
          Bool.eq_false_iff.mpr fun ht => hmn (hm.mp ht)
        simp [hmf, hmn]
    · simp [hh]
  · simp [hleaf]

private theorem nfcceRootXCoeff_cast_real {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) (i : Fin G.numPlayers) :
    (nfcceRootXCoeff G i.1 raw : ℝ) =
      (G.cpDenom : ℝ) * (
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            G.indHistoryTuple (rawToPureProfile hG raw hraw) (G.nfcceDevHistTuple i v.1)) -
        (∑ v ∈ G.leaves,
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (rawToPureProfile hG raw hraw) v.1)) := by
  classical
  unfold nfcceRootXCoeff
  rw [list_sum_map_range_cast_real, EFG.leaves_eq, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hleaf : G.isLeaf v.1 = true
  · simp only [hleaf, ↓reduceIte, Int.cast_sub, mul_sub]
    rw [G.playerHistoryFast_eq_playerHistory hG.1 v.2]
    congr 1
    · by_cases hh : G.playerHistory i.1 v.1 = []
      · simp only [hh, decide_true, Bool.true_and, ↓reduceIte, G.indHistoryTuple_eq_ite]
        have hm := rawMatchesNFCCE_eq_true_iff hG hraw (i := i) v.2
        by_cases hmn : G.matchesHistoryTuple (rawToPureProfile hG raw hraw)
            (G.nfcceDevHistTuple i v.1)
        · simp only [hm.mpr hmn, ↓reduceIte, hmn, mul_one]
          rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]; ring
        · have hmf : rawMatchesNFCCE G raw i.1 v.1 = false :=
            Bool.eq_false_iff.mpr fun ht => hmn (hm.mp ht)
          simp [hmf, hmn]
      · simp [hh]
    · rw [G.indNode_eq_ite]
      have hm := rawMatchesNode_eq_true_iff hG hraw v.2
      by_cases hmn : G.matchesNode (rawToPureProfile hG raw hraw) v.1
      · simp only [hm.mpr hmn, ↓reduceIte, hmn, mul_one]
        rw [G.scaledLeafPayoff_cast_real hG v.2 i.1]
      · have hmf : rawMatchesNode G raw v.1 = false :=
          Bool.eq_false_iff.mpr fun ht => hmn (hm.mp ht)
        simp [hmf, hmn]
  · simp [hleaf]

theorem nfcceRows_mem_LPFeasibility_iff {inst : EFGInstance} (hG : inst.game.Valid)
    {S : List RawProfile}
    (hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true) :
    nfcceRows inst S ∈ LPFeasibility ↔
      inst.HasNFCCELPList (S.attach.map fun ⟨raw, hraw⟩ =>
        rawToPureProfile hG raw (by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
          exact hS ⟨k, hk⟩)) := by
  classical
  let G := inst.game
  let L := allIS G
  have hL : L.Nodup := allIS_nodup G
  let SP : List G.PureProfile := S.attach.map fun ⟨raw, hraw⟩ =>
    rawToPureProfile hG raw (by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
      exact hS ⟨k, hk⟩)
  have hSPlen : SP.length = S.length := by simp [SP]
  have hDpos : (0 : ℝ) < (G.cpDenom : ℝ) := by exact_mod_cast G.cpDenom_pos
  have hbell_iff : ∀ (x : ℕ → ℝ) (i : Fin G.numPlayers) (I' : G.InfoSet i) (a' : G.Actions i I'),
      linIneqSat x (nfcceBellmanRow G S i.1 I'.1 a'.1) ↔
        (∑ v ∈ G.leaves.filter (fun v =>
            G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                (G.nfcceDevHistTuple i v.1))) +
        (∑ J ∈ univ.filter (fun J : G.InfoSet i =>
            G.infoSetHistory J = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          x (S.length + L.idxOf (i.1, J.1)) / (G.cpDenom : ℝ)) ≤
        x (S.length + L.idxOf (i.1, I'.1)) / (G.cpDenom : ℝ) := by
    intro x i I' a'
    unfold nfcceBellmanRow; simp only [linIneqSat_iff]
    rw [linIneqSat_sum_append, linIneqSat_sum_map_list, List.length_map, Int.cast_zero,
      G.infoSetHistoryFast_eq hG I']
    have hX : (∑ r : Fin S.length,
        (nfcceBellmanXCoeff G i.1 (G.infoSetHistory I' ++ [(I'.1, a'.1)]) S[r.1] : ℝ) * x r.1) =
        (G.cpDenom : ℝ) *
          ∑ v ∈ G.leaves.filter (fun v =>
              G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.nfcceDevHistTuple i v.1)) := by
      have h1 : ∀ r : Fin S.length,
          (nfcceBellmanXCoeff G i.1 (G.infoSetHistory I' ++ [(I'.1, a'.1)]) S[r.1] : ℝ) * x r.1 =
          (G.cpDenom : ℝ) *
            ∑ v ∈ G.leaves.filter (fun v =>
                G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
              (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
                (x r.1 * G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.nfcceDevHistTuple i v.1)) := fun r => by
        rw [nfcceBellmanXCoeff_cast_real hG (hS r), mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    have hT := bellmanThetaBlock_sum hG hL
      (key := i.1) (fun J => (mem_allIS_iff G i.1 J.1).mpr ⟨i.2, J.2⟩)
      (fun J hJ => ((mem_allIS_iff G i.1 J).mp hJ).2)
      (G.infoSetHistory I' ++ [(I'.1, a'.1)]) I' S.length x
    have hdiv : ∀ s : Finset (G.InfoSet i),
        (∑ J ∈ s, x (S.length + L.idxOf (i.1, J.1))) =
        (G.cpDenom : ℝ) * ∑ J ∈ s, x (S.length + L.idxOf (i.1, J.1)) / (G.cpDenom : ℝ) := by
      intro s; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by field_simp [ne_of_gt hDpos]
    have hdiv1 : x (S.length + L.idxOf (i.1, I'.1)) =
        (G.cpDenom : ℝ) * (x (S.length + L.idxOf (i.1, I'.1)) / (G.cpDenom : ℝ)) := by
      field_simp [ne_of_gt hDpos]
    rw [hdiv, hdiv1] at hT
    rw [hX, hT]
    dsimp only [G]
    constructor <;> intro h <;> nlinarith
  have hroot_iff : ∀ (x : ℕ → ℝ) (i : Fin G.numPlayers),
      linIneqSat x (nfcceRootRow G S i.1) ↔
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                (G.nfcceDevHistTuple i v.1))) +
        (∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = []),
          x (S.length + L.idxOf (i.1, J.1)) / (G.cpDenom : ℝ)) ≤
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ r : Fin S.length, x r.1 * G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1) := by
    intro x i
    unfold nfcceRootRow; simp only [linIneqSat_iff]
    rw [linIneqSat_sum_append, linIneqSat_sum_map_list, linIneqSat_sum_map_list_shifted,
      List.length_map, Int.cast_zero]
    have hX : (∑ r : Fin S.length, (nfcceRootXCoeff G i.1 S[r.1] : ℝ) * x r.1) =
        (G.cpDenom : ℝ) * (
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              (∑ r : Fin S.length, x r.1 *
                G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.nfcceDevHistTuple i v.1))) -
          (∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ r : Fin S.length, x r.1 *
              G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1))) := by
      have h1 : ∀ r : Fin S.length, (nfcceRootXCoeff G i.1 S[r.1] : ℝ) * x r.1 =
          (G.cpDenom : ℝ) * (
            (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
              (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
                (x r.1 * G.indHistoryTuple (rawToPureProfile hG S[r.1] (hS r))
                  (G.nfcceDevHistTuple i v.1))) -
            (∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (x r.1 * G.indNode (rawToPureProfile hG S[r.1] (hS r)) v.1))) := fun r => by
        rw [nfcceRootXCoeff_cast_real hG (hS r), mul_assoc, sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun v _ => by ring
        · refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1; congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    have hT : (∑ k : Fin L.length,
        (((if decide (L[k.1].1 = i.1) && decide (G.infoSetHistoryFast i.1 L[k.1].2 = [])
            then (1 : ℤ) else 0) : ℤ) : ℝ) * x (S.length + k.1)) =
        (G.cpDenom : ℝ) *
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = []),
            x (S.length + L.idxOf (i.1, J.1)) / (G.cpDenom : ℝ) := by
      have heq : (∑ k : Fin L.length,
          (((if decide (L[k.1].1 = i.1) && decide (G.infoSetHistoryFast i.1 L[k.1].2 = [])
              then (1 : ℤ) else 0) : ℤ) : ℝ) * x (S.length + k.1)) =
          ∑ k : Fin L.length,
            (if L[k.1].1 = i.1 ∧ G.infoSetHistoryFast i.1 L[k.1].2 = [] then (1 : ℝ) else 0) *
              x (S.length + k.1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : L[k.1].1 = i.1 ∧ G.infoSetHistoryFast i.1 L[k.1].2 = []
        · simp [h1.1, h1.2]
        · have hb : (decide (L[k.1].1 = i.1) && decide (G.infoSetHistoryFast i.1 L[k.1].2 = [])) =
              false := Bool.eq_false_iff.mpr fun ht => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h1 ht
          simp [h1, hb]
      rw [heq, sum_fin_list_eq_filter_infoSet i L hL i.1
        (fun J => (mem_allIS_iff G i.1 J.1).mpr ⟨i.2, J.2⟩)
        (fun J hJ => ((mem_allIS_iff G i.1 J).mp hJ).2)
        (fun J => G.infoSetHistoryFast i.1 J = []) (fun k => x (S.length + k)), Finset.mul_sum]
      refine Finset.sum_congr ?_ fun J _ => by field_simp [ne_of_gt hDpos]
      ext J; simp [G.infoSetHistoryFast_eq hG J]
    rw [hX, hT]
    constructor <;> intro h <;> nlinarith
  rw [mem_LPFeasibility_iff_exists_real]
  constructor
  · rintro ⟨x, hx⟩
    have hbase := (baseRows_sat_iff hG hS x).mp fun c hc => hx c (List.mem_append_left _ hc)
    let x' : Fin SP.length → ℝ := fun r => x r.1
    let θ : ∀ i : Fin G.numPlayers, G.InfoSet i → ℝ :=
      fun i J => x (S.length + L.idxOf (i.1, J.1)) / (G.cpDenom : ℝ)
    refine ⟨x', θ, fun r => hbase.1 ⟨r.1, hSPlen ▸ r.2⟩, ?_, ?_, fun i => ⟨fun I' a' => ?_, ?_⟩⟩
    · rw [← hbase.2.1]
      exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun _ _ => rfl
    · refine hbase.2.2.trans_eq ?_
      exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
        simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
        rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
    · have hrow : nfcceBellmanRow G S i.1 I'.1 a'.1 ∈ nfcceRows inst S := by
        apply List.mem_append_right
        rw [List.mem_flatten]
        refine ⟨nfcceRowsP G S i.1, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩,
          List.mem_cons_of_mem _ ?_⟩
        rw [List.mem_flatten]
        have ha'_lt : a'.1 < G.arityFast i.1 I'.1 := by
          rw [G.arityFast_eq_arity hG I'.2]; exact a'.2
        exact ⟨nfcceRowsI G S i.1 I'.1,
          List.mem_map.mpr ⟨I'.1, (G.mem_infoSetsDedup_iff i.1 I'.1).mpr I'.2, rfl⟩,
          List.mem_map.mpr ⟨a'.1, List.mem_range.mpr ha'_lt, rfl⟩⟩
      have hb := (hbell_iff x i I' a').mp (hx _ hrow)
      refine (le_of_eq ?_).trans hb
      congr 1; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
      exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
        simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
        rw [attach_map_rawToPureProfile_getElem hG hS r.1 (hSPlen ▸ r.2)]
        exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indHistoryTuple p _)
          (rawToPureProfile_congr hG _ _ (by simp)))
    · have hrow : nfcceRootRow G S i.1 ∈ nfcceRows inst S := by
        apply List.mem_append_right
        rw [List.mem_flatten]
        exact ⟨nfcceRowsP G S i.1, List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩,
          List.mem_cons_self ..⟩
      have hr := (hroot_iff x i).mp (hx _ hrow)
      refine (le_of_eq ?_).trans (hr.trans_eq ?_)
      · congr 1; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 (hSPlen ▸ r.2)]
          exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indHistoryTuple p _)
            (rawToPureProfile_congr hG _ _ (by simp)))
      · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x', Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
  · rintro ⟨x', θ, hx0, hx1, hobj, hdp⟩
    let x : ℕ → ℝ := fun j =>
      if h1 : j < S.length then x' ⟨j, hSPlen.symm ▸ h1⟩
      else if h2 : j - S.length < L.length then
        let q := L[j - S.length]
        if hq : q.1 < G.numPlayers ∧ q.2 ∈ G.infoSetsList q.1 then
          (G.cpDenom : ℝ) * θ ⟨q.1, hq.1⟩ ⟨q.2, hq.2⟩
        else 0
      else 0
    have hx_theta : ∀ (i : Fin G.numPlayers) (J : G.InfoSet i),
        x (S.length + L.idxOf (i.1, J.1)) / (G.cpDenom : ℝ) = θ i J := by
      intro i J
      have hmem : (i.1, J.1) ∈ L := (mem_allIS_iff G i.1 J.1).mpr ⟨i.2, J.2⟩
      have hlt : L.idxOf (i.1, J.1) < L.length := List.idxOf_lt_length_iff.mpr hmem
      have hnot : ¬ (S.length + L.idxOf (i.1, J.1) < S.length) := by omega
      have hsub : S.length + L.idxOf (i.1, J.1) - S.length = L.idxOf (i.1, J.1) := by omega
      have hget : L[S.length + L.idxOf (i.1, J.1) - S.length]'(by omega) = (i.1, J.1) := by
        simp [hsub, List.getElem_idxOf hlt]
      have hval : ∀ q : ℕ × ℕ, q = (i.1, J.1) →
          (if hq : q.1 < G.numPlayers ∧ q.2 ∈ G.infoSetsList q.1 then
            (G.cpDenom : ℝ) * θ ⟨q.1, hq.1⟩ ⟨q.2, hq.2⟩ else 0) / (G.cpDenom : ℝ) = θ i J := by
        rintro _ rfl
        simp only [i.2, J.2, and_self, ↓reduceDIte]
        field_simp [ne_of_gt hDpos]
        rfl
      dsimp only [x]
      rw [dite_eq_right hnot, dite_eq_left (by omega)]
      exact hval _ hget
    refine ⟨x, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hbase | hrest
    · refine (baseRows_sat_iff hG hS x).mpr ⟨fun r => ?_, ?_, ?_⟩ c hbase
      · simp only [x, r.2, ↓reduceDIte]; exact hx0 _
      · rw [← hx1]
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [x, r.2, ↓reduceDIte, finCongr_apply]
          exact congrArg x' (Fin.ext rfl)
      · refine hobj.trans_eq ?_
        exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
          have hr' : r.1 < S.length := hSPlen ▸ r.2
          simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
          exact congrArg₂ (· * ·) rfl (congrArg _ (rawToPureProfile_congr hG _ _ (by simp)))
    · rw [List.mem_flatten] at hrest
      obtain ⟨l1, hl1, hc1⟩ := hrest
      obtain ⟨iN, hiN, rfl⟩ := List.mem_map.mp hl1
      let i : Fin G.numPlayers := ⟨iN, List.mem_range.mp hiN⟩
      rcases List.mem_cons.mp hc1 with rfl | hbell
      · refine (hroot_iff x i).mpr ?_
        simp_rw [hx_theta]
        refine (le_of_eq ?_).trans ((hdp i).2.trans_eq ?_)
        · congr 1; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
          exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
            simp only [finCongr_apply, Fin.val_cast, x, r.2, ↓reduceDIte, Fin.getElem_fin]
            rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
            exact congrArg₂ (· * ·) (congrArg x' (Fin.ext rfl)) rfl
        · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
          exact Finset.sum_equiv (finCongr hSPlen) (fun _ => by simp) fun r _ => by
            have hr' : r.1 < S.length := hSPlen ▸ r.2
            simp only [finCongr_apply, Fin.val_cast, x, hr', ↓reduceDIte, Fin.getElem_fin]
            rw [attach_map_rawToPureProfile_getElem hG hS r.1 hr']
            exact congrArg₂ (· * ·) rfl (congrArg (fun p => G.indNode p v.1)
              (rawToPureProfile_congr hG _ _ (by simp)))
      · rw [List.mem_flatten] at hbell
        obtain ⟨l2, hl2, hc2⟩ := hbell
        obtain ⟨I'N, hI'N, rfl⟩ := List.mem_map.mp hl2
        obtain ⟨a'N, ha'N, rfl⟩ := List.mem_map.mp hc2
        let I' : G.InfoSet i := ⟨I'N, (G.mem_infoSetsDedup_iff iN I'N).mp hI'N⟩
        let a' : G.Actions i I' := ⟨a'N, by
          rw [← G.arityFast_eq_arity hG I'.2]; exact List.mem_range.mp ha'N⟩
        refine (hbell_iff x i I' a').mpr ?_
        simp_rw [hx_theta]
        refine (le_of_eq ?_).trans ((hdp i).1 I' a')
        congr 1; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
        exact Finset.sum_equiv (finCongr hSPlen.symm) (fun _ => by simp) fun r _ => by
          simp only [finCongr_apply, Fin.val_cast, x, r.2, ↓reduceDIte, Fin.getElem_fin]
          rw [attach_map_rawToPureProfile_getElem hG hS r.1 r.2]
          exact congrArg₂ (· * ·) (congrArg x' (Fin.ext rfl)) rfl

private theorem computableInPolyTime_nfcceBellmanXCoeff :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × (ℕ × List (ℕ × ℕ)) =>
        nfcceBellmanXCoeff p.1.1 p.2.1 p.2.2 p.1.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair encUnary (encList (encPair encNat encUnary)))) encIntBin := by
  let encGR := encPair encEFG encRawProfile
  let encIH := encPair encUnary (encList (encPair encNat encUnary))
  let encIn := encPair encGR encIH
  have hGR := fst encGR encIH
  have hG := (fst encEFG encRawProfile).comp hGR
  have hi := (fst encUnary (encList (encPair encNat encUnary))).comp (snd encGR encIH)
  have hh := (snd encUnary (encList (encPair encNat encUnary))).comp (snd encGR encIH)
  have hlen := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × (ℕ × List (ℕ × ℕ))) × ℕ =>
        if q.1.1.1.isLeaf q.2 && decide (q.1.1.1.playerHistoryFast q.1.2.1 q.2 = q.1.2.2) &&
            rawMatchesNFCCE q.1.1.1 q.1.1.2 q.1.2.1 q.2 then
          q.1.1.1.scaledLeafPayoff q.2 q.1.2.1
        else 0)
      (encPair encIn encUnary) encIntBin := by
    have hq1 := fst encIn encUnary
    have hqv := snd encIn encUnary
    have hqG := hG.comp hq1
    have hqi := hi.comp hq1
    have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
    have hph := computableInPolyTime_playerHistoryFast.comp
      (hqG.prod ((unary_to_binary.comp hqi).prod hqv))
    have hheq := decide_eq' hph (hh.comp hq1)
    have hm := computableInPolyTime_rawMatchesNFCCE.comp ((hGR.comp hq1).prod (hqi.prod hqv))
    have hpay := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
    exact polyTime_of_eq
      (ComputableInPolyTime.ite (bool_and' (bool_and' hleaf hheq) hm) hpay (const (0 : ℤ)))
      fun _ => rfl
  exact polyTime_of_eq (intBin_sum.comp (mapWithInput (unary_range' hlen) hstep)) fun _ => rfl

private theorem computableInPolyTime_nfcceRootXCoeff :
    ComputableInPolyTime
      (fun p : (EFG × RawProfile) × ℕ => nfcceRootXCoeff p.1.1 p.2 p.1.2)
      (encPair (encPair encEFG encRawProfile) encUnary) encIntBin := by
  let encGR := encPair encEFG encRawProfile
  let encIn := encPair encGR encUnary
  have hGR := fst encGR encUnary
  have hG := (fst encEFG encRawProfile).comp hGR
  have hi := snd encGR encUnary
  have hlen := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × ℕ) × ℕ =>
        if q.1.1.1.isLeaf q.2 then
          (if decide (q.1.1.1.playerHistoryFast q.1.2 q.2 = []) &&
                rawMatchesNFCCE q.1.1.1 q.1.1.2 q.1.2 q.2 then
            q.1.1.1.scaledLeafPayoff q.2 q.1.2 else 0) -
          (if rawMatchesNode q.1.1.1 q.1.1.2 q.2 then q.1.1.1.scaledLeafPayoff q.2 q.1.2 else 0)
        else 0)
      (encPair encIn encUnary) encIntBin := by
    have hq1 := fst encIn encUnary
    have hqv := snd encIn encUnary
    have hqG := hG.comp hq1
    have hqi := hi.comp hq1
    have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
    have hph := computableInPolyTime_playerHistoryFast.comp
      (hqG.prod ((unary_to_binary.comp hqi).prod hqv))
    have hheq := decide_eq' hph (const ([] : List (ℕ × ℕ)))
    have hm1 := computableInPolyTime_rawMatchesNFCCE.comp ((hGR.comp hq1).prod (hqi.prod hqv))
    have hm2 := computableInPolyTime_rawMatchesNode.comp ((hGR.comp hq1).prod hqv)
    have hpay := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
    have ht1 := ComputableInPolyTime.ite (bool_and' hheq hm1) hpay (const (0 : ℤ))
    have ht2 := ComputableInPolyTime.ite hm2 hpay (const (0 : ℤ))
    exact polyTime_of_eq
      (ComputableInPolyTime.ite hleaf (intBin_sub' ht1 ht2) (const (0 : ℤ))) fun _ => rfl
  exact polyTime_of_eq (intBin_sum.comp (mapWithInput (unary_range' hlen) hstep)) fun _ => rfl

private theorem computableInPolyTime_nfcceBellmanRow :
    ComputableInPolyTime
      (fun p : ((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ =>
        nfcceBellmanRow p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encEFG (encList encRawProfile))
        (encPair encUnary encNat)) encUnary)
      encLinearInequality := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encPI := encPair encUnary encNat
  let encA := encPair encGS encPI
  let encIn := encPair encA encUnary
  have hGS := (fst encGS encPI).comp (fst encA encUnary)
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hS := (snd encEFG (encList encRawProfile)).comp hGS
  have hPI := (snd encGS encPI).comp (fst encA encUnary)
  have hi := (fst encUnary encNat).comp hPI
  have hI' := (snd encUnary encNat).comp hPI
  have ha' := snd encA encUnary
  have hhist0 := computableInPolyTime_infoSetHistoryFast.comp (hG.prod (hi.prod hI'))
  have hpair := listCons_polyTime (hI'.prod ha') (const ([] : List (ℕ × ℕ)))
  have hh := listAppend_polyTime hhist0 hpair
  have hxstep : ComputableInPolyTime
      (fun r : (((EFG × List RawProfile) × (ℕ × ℕ)) × ℕ) × RawProfile =>
        nfcceBellmanXCoeff r.1.1.1.1 r.1.1.2.1
          (r.1.1.1.1.infoSetHistoryFast r.1.1.2.1 r.1.1.2.2 ++ [(r.1.1.2.2, r.1.2)]) r.2)
      (encPair encIn encRawProfile) encIntBin :=
    polyTime_of_eq (computableInPolyTime_nfcceBellmanXCoeff.comp
      (((hG.comp (fst encIn encRawProfile)).prod (snd encIn encRawProfile)).prod
        ((hi.comp (fst encIn encRawProfile)).prod (hh.comp (fst encIn encRawProfile)))))
      fun _ => rfl
  have hxBlock := mapWithInput (encIn := encIn)
    (f := fun p raw => nfcceBellmanXCoeff p.1.1.1 p.1.2.1
      (p.1.1.1.infoSetHistoryFast p.1.2.1 p.1.2.2 ++ [(p.1.2.2, p.2)]) raw) hS hxstep
  have htBlock := (computableInPolyTime_bellmanThetaBlock (encA := encUnary)).comp
    ((((hG.prod hi).prod (hh.prod (hi.prod hI'))).prod (computableInPolyTime_allIS.comp hG)))
  exact polyTime_of_eq
    (encLinearInequality_mk_polyTime (listAppend_polyTime hxBlock htBlock) (const (0 : ℤ)))
    fun _ => rfl

private theorem computableInPolyTime_nfcceRootRow :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ℕ => nfcceRootRow p.1.1 p.1.2 p.2)
      (encPair (encPair encEFG (encList encRawProfile)) encUnary) encLinearInequality := by
  have hG := (fst encEFG (encList encRawProfile)).comp
    (fst (encPair encEFG (encList encRawProfile)) encUnary)
  have hS := (snd encEFG (encList encRawProfile)).comp
    (fst (encPair encEFG (encList encRawProfile)) encUnary)
  have hi := snd (encPair encEFG (encList encRawProfile)) encUnary
  have hxstep : ComputableInPolyTime
      (fun r : ((EFG × List RawProfile) × ℕ) × RawProfile =>
        nfcceRootXCoeff r.1.1.1 r.1.2 r.2)
      (encPair (encPair (encPair encEFG (encList encRawProfile)) encUnary) encRawProfile)
      encIntBin :=
    polyTime_of_eq (computableInPolyTime_nfcceRootXCoeff.comp
      (((hG.comp (fst (encPair (encPair encEFG (encList encRawProfile)) encUnary)
          encRawProfile)).prod
          (snd (encPair (encPair encEFG (encList encRawProfile)) encUnary) encRawProfile)).prod
        (hi.comp (fst (encPair (encPair encEFG (encList encRawProfile)) encUnary) encRawProfile))))
      fun _ => rfl
  have hxBlock := mapWithInput (f := fun p raw => nfcceRootXCoeff p.1.1 p.2 raw) hS hxstep
  have htstep : ComputableInPolyTime
      (fun r : ((EFG × List RawProfile) × ℕ) × (ℕ × ℕ) =>
        if decide (r.2.1 = r.1.2) && decide (r.1.1.1.infoSetHistoryFast r.1.2 r.2.2 = []) then
          (1 : ℤ)
        else 0)
      (encPair (encPair (encPair encEFG (encList encRawProfile)) encUnary)
        (encPair encUnary encNat)) encIntBin := by
    have hr1 := fst (encPair (encPair encEFG (encList encRawProfile)) encUnary)
      (encPair encUnary encNat)
    have hrq := snd (encPair (encPair encEFG (encList encRawProfile)) encUnary)
      (encPair encUnary encNat)
    have hq1 := (fst encUnary encNat).comp hrq
    have hq2 := (snd encUnary encNat).comp hrq
    have hhist := computableInPolyTime_infoSetHistoryFast.comp
      ((hG.comp hr1).prod ((hi.comp hr1).prod hq2))
    have hc := bool_and' (decide_eq' hq1 (hi.comp hr1))
      (decide_eq' hhist (const ([] : List (ℕ × ℕ))))
    exact polyTime_of_eq (ComputableInPolyTime.ite hc (const (1 : ℤ)) (const (0 : ℤ))) fun _ => rfl
  have htBlock := mapWithInput
    (f := fun p q =>
      if decide (q.1 = p.2) && decide (p.1.1.infoSetHistoryFast p.2 q.2 = []) then
        (1 : ℤ)
      else 0)
    (computableInPolyTime_allIS.comp hG) htstep
  exact polyTime_of_eq
    (encLinearInequality_mk_polyTime (listAppend_polyTime hxBlock htBlock) (const (0 : ℤ)))
    fun _ => rfl

private theorem computableInPolyTime_nfcceRowsI :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × (ℕ × ℕ) => nfcceRowsI p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
      (encList encLinearInequality) := by
  have hG := (fst encEFG (encList encRawProfile)).comp
    (fst (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
  have hi := (fst encUnary encNat).comp
    (snd (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
  have hI' := (snd encUnary encNat).comp
    (snd (encPair encEFG (encList encRawProfile)) (encPair encUnary encNat))
  have har := computableInPolyTime_arityFast.comp (hG.prod ((unary_to_binary.comp hi).prod hI'))
  exact polyTime_of_eq
    (mapWithInput (unary_range' har) computableInPolyTime_nfcceBellmanRow) fun _ => rfl

private theorem computableInPolyTime_nfcceRowsPBell :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ℕ =>
        ((p.1.1.infoSetsDedup p.2).map fun I' => nfcceRowsI p.1.1 p.1.2 p.2 I').flatten)
      (encPair (encPair encEFG (encList encRawProfile)) encUnary)
      (encList encLinearInequality) := by
  let encGS := encPair encEFG (encList encRawProfile)
  let encIn := encPair encGS encUnary
  have hGS := fst encGS encUnary
  have hG := (fst encEFG (encList encRawProfile)).comp hGS
  have hi := snd encGS encUnary
  have hIS := computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi))
  have hstep : ComputableInPolyTime
      (fun q : ((EFG × List RawProfile) × ℕ) × ℕ => nfcceRowsI q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encIn encNat) (encList encLinearInequality) :=
    polyTime_of_eq (computableInPolyTime_nfcceRowsI.comp
      ((hGS.comp (fst encIn encNat)).prod
        ((hi.comp (fst encIn encNat)).prod (snd encIn encNat)))) fun _ => rfl
  exact polyTime_of_eq (flatMap_map_polyTime hIS hstep) fun _ => rfl

private theorem computableInPolyTime_nfcceRowsP :
    ComputableInPolyTime
      (fun p : (EFG × List RawProfile) × ℕ => nfcceRowsP p.1.1 p.1.2 p.2)
      (encPair (encPair encEFG (encList encRawProfile)) encUnary)
      (encList encLinearInequality) :=
  polyTime_of_eq
    (listCons_polyTime computableInPolyTime_nfcceRootRow computableInPolyTime_nfcceRowsPBell)
    fun _ => rfl

private def nfcceDevRows (G : EFG) (S : List RawProfile) : List LinearInequality :=
  ((List.range G.numPlayers).map fun i => nfcceRowsP G S i).flatten

private theorem computableInPolyTime_nfcceDevRows :
    ComputableInPolyTime (fun p : EFG × List RawProfile => nfcceDevRows p.1 p.2)
      (encPair encEFG (encList encRawProfile)) (encList encLinearInequality) := by
  have hG := fst encEFG (encList encRawProfile)
  have hnp := encEFG_numPlayers_polyTime hG
  exact polyTime_of_eq (flatMap_map_polyTime (unary_range' hnp) computableInPolyTime_nfcceRowsP)
    fun _ => rfl

theorem computableInPolyTime_nfcceRows :
    ComputableInPolyTime (fun p : EFGInstance × List RawProfile => nfcceRows p.1 p.2)
      (encPair encEFGInstance (encList encRawProfile)) LPFeasibility.encSystem := by
  have hI := fst encEFGInstance (encList encRawProfile)
  have hS := snd encEFGInstance (encList encRawProfile)
  have hdev : ComputableInPolyTime
      (fun p : EFGInstance × List RawProfile => nfcceDevRows p.1.game p.2)
      (encPair encEFGInstance (encList encRawProfile)) (encList encLinearInequality) :=
    polyTime_of_eq
      (computableInPolyTime_nfcceDevRows.comp ((encEFGInstance_game_polyTime hI).prod hS))
      fun _ => rfl
  exact polyTime_of_eq (listAppend_polyTime computableInPolyTime_baseRows hdev) fun _ => rfl

/-- **`NP` membership of `NFCCEThreshold`**. -/
theorem NFCCEThreshold_mem_NP : NFCCEThreshold ∈ NP encEFGInstance := by
  refine mem_NP_of_polyTime_LP (Decoder.list decoder_rawProfile)
    computableInPolyTime_rawSupportGuardNFCCE computableInPolyTime_nfcceRows
    supportWitnessPoly ?_ ?_
  · intro inst S hguard hlp
    simp only [rawSupportGuardNFCCE, Bool.and_eq_true, EFGInstance.validBool_eq_true_iff,
      decide_eq_true_eq, List.all_eq_true] at hguard
    have hS : ∀ r : Fin S.length, rawProfileValid inst.game S[r.1] = true := fun r =>
      hguard.2 S[r.1] (List.getElem_mem r.2)
    have hlist := (nfcceRows_mem_LPFeasibility_iff hguard.1.1.1 hS).mp hlp
    exact ⟨hguard.1.1, (inst.hasNFCCELPList_iff hguard.1.1.1).mpr
      ⟨_, by simpa using hguard.1.2, hlist⟩⟩
  · rintro inst ⟨hV, hmu⟩
    obtain ⟨S, hSlen, hlist⟩ := (inst.hasNFCCELPList_iff hV.1).mp hmu
    let Sraw := S.map (pureProfileToRaw inst.game)
    have hSvalid : ∀ r : Fin Sraw.length, rawProfileValid inst.game Sraw[r.1] = true := fun r => by
      have hr : r.1 < S.length := by simpa [Sraw] using r.2
      simpa [Sraw, List.getElem_map] using rawProfileValid_pureProfileToRaw hV.1 S[r.1]
    refine ⟨Sraw, ?_, ?_, ?_⟩
    · simp only [rawSupportGuardNFCCE, Bool.and_eq_true, EFGInstance.validBool_eq_true_iff,
        decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨hV, by simpa [Sraw] using hSlen⟩, fun raw hraw => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hraw
      exact hSvalid ⟨k, hk⟩
    · rw [nfcceRows_mem_LPFeasibility_iff hV.1 hSvalid,
        attach_map_pureProfileToRaw_eq hV.1 S hSvalid]
      exact hlist
    · have hN : inst.game.nodes.length ≤ (encEFGInstance inst).length :=
        (nodes_length_le_length_encEFG inst.game).trans (encEFGInstance_game_length_le inst)
      have hP : inst.game.numPlayers ≤ (encEFGInstance inst).length :=
        (numPlayers_le_length_encEFG inst.game).trans (encEFGInstance_game_length_le inst)
      exact length_encList_pureProfileToRaw_le_poly hV.1 S hSlen
        (Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right hP 1)) 1)

/-- **Theorem 2 (`theo:Correlated-NPCom`, NFCCE)**: `NFCCEThreshold` is `NP`-complete. -/
theorem NFCCEThreshold_npComplete : NPComplete encEFGInstance NFCCEThreshold :=
  ⟨NFCCEThreshold_mem_NP, NFCCEThreshold_npHard⟩


end Papers.arxiv_2507_11509
