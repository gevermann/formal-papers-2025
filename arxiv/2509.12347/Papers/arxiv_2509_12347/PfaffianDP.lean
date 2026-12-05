module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12347.Pfaffian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clow-Sequence Expansion of Rote's Alternating-Clow DP

This module expands Rote's alternating-clow DP (`clowPfaffianEven`) into the sum over the finite
set `clowSeqsFinset m` of all valid alternating clow sequences
(`clowPfaffianEven_eq_sum_clowSeqsFinset`).
-/

public section

namespace Papers.arxiv_2509_12347

open Finset TauCeti

/-! ### Exact expansion of `clowDP` into `ValidClowSeq` -/

/-- Open clow sequence after `t` completed `A`-steps whose active clow has head `h`. -/
@[ext]
private structure OpenClowSeq (m : ℕ) (h : Fin m) where
  closed : List (Clow m)
  currSteps : List (Fin (2 * m))
  closed_pw : closed.Pairwise (fun c₁ c₂ => c₁.head < c₂.head)
  closed_lt : ∀ c ∈ closed, c.head < h
  curr_lt : ∀ w ∈ currSteps, h < pairIdx w
  deriving DecidableEq

private def OpenClowSeq.endVert {m : ℕ} {h : Fin m} (s : OpenClowSeq m h) : Fin (2 * m) :=
  match s.currSteps.getLast? with
  | none => oddVert h
  | some w => pairMate w

private def OpenClowSeq.close {m : ℕ} {h : Fin m} (s : OpenClowSeq m h) : List (Clow m) :=
  s.closed ++ [⟨h, s.currSteps, s.curr_lt⟩]

private def walkPrefixWeight {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : Fin (2 * m) → List (Fin (2 * m)) → R
  | _, [] => 1
  | u, w :: ws => A u w * pairSign R w * walkPrefixWeight A (pairMate w) ws

private def OpenClowSeq.weight {m : ℕ} {h : Fin m} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (s : OpenClowSeq m h) : R :=
  clowSeqWeight A s.closed * walkPrefixWeight A (oddVert h) s.currSteps

private lemma walkPrefixWeight_append_singleton {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (u : Fin (2 * m)) (ws : List (Fin (2 * m)))
    (w : Fin (2 * m)) :
    walkPrefixWeight A u (ws ++ [w]) =
      walkPrefixWeight A u ws *
        (A (match ws.getLast? with | none => u | some x => pairMate x) w * pairSign R w) := by
  induction ws generalizing u with
  | nil => simp [walkPrefixWeight]
  | cons x xs ih =>
    simp only [List.cons_append, walkPrefixWeight, ih (pairMate x)]
    cases xs with
    | nil => simp [walkPrefixWeight]
    | cons y ys =>
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := by simp
      rw [hlast, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      ring

private lemma walkWeight_eq_walkPrefixWeight_mul {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (u : Fin (2 * m)) (ws : List (Fin (2 * m)))
    (target : Fin (2 * m)) :
    walkWeight A u ws target =
      walkPrefixWeight A u ws *
        A (match ws.getLast? with | none => u | some x => pairMate x) target := by
  induction ws generalizing u with
  | nil => simp [walkWeight_nil, walkPrefixWeight]
  | cons x xs ih =>
    simp only [walkWeight_cons, walkPrefixWeight, ih (pairMate x)]
    cases xs with
    | nil => simp [walkPrefixWeight]
    | cons y ys =>
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := by simp
      rw [hlast, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      ring

private lemma clowSeqWeight_close {m : ℕ} {h : Fin m} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (s : OpenClowSeq m h) :
    clowSeqWeight A s.close = s.weight A * (-A s.endVert (evenVert h)) := by
  simp only [OpenClowSeq.close, clowSeqWeight_append, clowSeqWeight_cons, clowSeqWeight_nil,
    mul_one, Clow.weight_eq_neg_walkWeight, walkWeight_eq_walkPrefixWeight_mul,
    OpenClowSeq.weight, OpenClowSeq.endVert]
  ring

private def OpenClowSeq.extend {m : ℕ} {h : Fin m} (s : OpenClowSeq m h)
    (u : Fin (2 * m)) (hh : h < pairIdx u) : OpenClowSeq m h where
  closed := s.closed
  currSteps := s.currSteps ++ [pairMate u]
  closed_pw := s.closed_pw
  closed_lt := s.closed_lt
  curr_lt w hw := by
    rw [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact s.curr_lt w hw
    · rw [pairIdx_pairMate]; exact hh

private def OpenClowSeq.reopen {m : ℕ} {hp h : Fin m} (hlt : hp < h)
    (s : OpenClowSeq m hp) : OpenClowSeq m h where
  closed := s.close
  currSteps := []
  closed_pw := by
    rw [OpenClowSeq.close, List.pairwise_append]
    exact ⟨s.closed_pw, List.pairwise_singleton _ _, fun c hc d hd => by
      rw [List.mem_singleton.mp hd]; exact s.closed_lt c hc⟩
  closed_lt c hc := by
    rw [OpenClowSeq.close, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact (s.closed_lt c hc).trans hlt
    · exact hlt
  curr_lt _ hw := absurd hw List.not_mem_nil

/-- Finset of all open clow sequences of `t` steps ending at `(h, u)`. -/
private def openSeqsFinset (m : ℕ) : (t : ℕ) → (h : Fin m) → Fin (2 * m) → Finset (OpenClowSeq m h)
  | 0, h, u =>
    if u = oddVert h then
      {⟨[], [], List.Pairwise.nil, fun _ hc => absurd hc List.not_mem_nil,
        fun _ hw => absurd hw List.not_mem_nil⟩}
    else ∅
  | t + 1, h, u =>
    (if hh : h < pairIdx u then
      Finset.univ.biUnion fun v : Fin (2 * m) =>
        (openSeqsFinset m t h v).image fun s => s.extend u hh
    else ∅) ∪
    (if u = oddVert h then
      (Finset.univ.filter fun hp : Fin m => hp < h).attach.biUnion fun hp =>
        Finset.univ.biUnion fun v : Fin (2 * m) =>
          (openSeqsFinset m t hp.1 v).image fun s =>
            s.reopen (Finset.mem_filter.mp hp.2).2
    else ∅)

private lemma mem_openSeqsFinset_iff (m : ℕ) :
    ∀ (t : ℕ) (h : Fin m) (u : Fin (2 * m)) (s : OpenClowSeq m h),
      s ∈ openSeqsFinset m t h u ↔
        (s.closed.map Clow.len).sum + s.currSteps.length = t ∧ s.endVert = u
  | 0, h, u, s => by
    dsimp only [openSeqsFinset]
    split_ifs with hu
    · subst hu
      simp only [Finset.mem_singleton, OpenClowSeq.ext_iff, OpenClowSeq.endVert]
      constructor
      · rintro ⟨h1, h2⟩
        simp [h1, h2]
      · rintro ⟨hsum, -⟩
        have hcs : s.currSteps = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hcl : s.closed = [] := by
          cases hc : s.closed with
          | nil => rfl
          | cons c cs =>
            rw [hc] at hsum
            simp [Clow.len_eq_succ] at hsum
        exact ⟨hcl, hcs⟩
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro hsum
      have hcs : s.currSteps = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [OpenClowSeq.endVert, hcs, Ne.symm hu]
  | t + 1, h, u, s => by
    dsimp only [openSeqsFinset]
    rw [Finset.mem_union]
    constructor
    · rintro (hcont | hopen)
      · split_ifs at hcont with hh
        · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hcont
          obtain ⟨v, s', hs', rfl⟩ := hcont
          obtain ⟨hlen, _⟩ := (mem_openSeqsFinset_iff m t h v s').mp hs'
          refine ⟨?_, ?_⟩
          · simp only [OpenClowSeq.extend, List.length_append, List.length_singleton]; omega
          · simp [OpenClowSeq.endVert, OpenClowSeq.extend, pairMate_pairMate]
        · exact absurd hcont (Finset.notMem_empty _)
      · split_ifs at hopen with hu
        · subst hu
          simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ,
            Finset.mem_image] at hopen
          obtain ⟨⟨hp, hpmem⟩, v, s', hs', rfl⟩ := hopen
          obtain ⟨hlen, _⟩ := (mem_openSeqsFinset_iff m t hp v s').mp hs'
          refine ⟨?_, by simp [OpenClowSeq.endVert, OpenClowSeq.reopen]⟩
          simp only [OpenClowSeq.reopen, OpenClowSeq.close, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton, List.length_nil, Clow.len_eq_succ]
          omega
        · exact absurd hopen (Finset.notMem_empty _)
    · rintro ⟨hlen, hend⟩
      cases hcs : s.currSteps with
      | nil =>
        right
        have hu : u = oddVert h := by
          rw [← hend, OpenClowSeq.endVert, hcs]; rfl
        subst hu
        simp only [↓reduceIte, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ,
          Finset.mem_image]
        have hcl_ne : s.closed ≠ [] := by
          intro h0; rw [h0, hcs] at hlen; simp at hlen
        set pre := s.closed.dropLast
        set c := s.closed.getLast hcl_ne
        have hsplit : s.closed = pre ++ [c] := (List.dropLast_append_getLast hcl_ne).symm
        have hpw : (pre ++ [c]).Pairwise (fun c₁ c₂ => c₁.head < c₂.head) := hsplit ▸ s.closed_pw
        rw [List.pairwise_append] at hpw
        have hc_lt : c.head < h := s.closed_lt c (List.getLast_mem hcl_ne)
        let s' : OpenClowSeq m c.head :=
          ⟨pre, c.steps, hpw.1, fun d hd => hpw.2.2 d hd c List.mem_cons_self, c.head_lt⟩
        refine ⟨⟨c.head, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_lt⟩⟩, s'.endVert, s', ?_, ?_⟩
        · rw [mem_openSeqsFinset_iff]
          refine ⟨?_, rfl⟩
          rw [hsplit, hcs] at hlen
          simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
            List.length_nil, Clow.len_eq_succ] at hlen
          dsimp only [s']; omega
        · ext
          · simp only [OpenClowSeq.reopen, OpenClowSeq.close, s', hsplit]
          · simp [OpenClowSeq.reopen, hcs]
      | cons w₀ ws =>
        left
        have hne : (w₀ :: ws) ≠ [] := List.cons_ne_nil _ _
        set pre := (w₀ :: ws).dropLast
        set wlast := (w₀ :: ws).getLast hne
        have hsplit : w₀ :: ws = pre ++ [wlast] := (List.dropLast_append_getLast hne).symm
        have hu : u = pairMate wlast := by
          rw [← hend, OpenClowSeq.endVert, hcs, List.getLast?_eq_some_getLast hne]
        have hh : h < pairIdx u := by
          rw [hu, pairIdx_pairMate]
          exact s.curr_lt wlast (hcs ▸ List.getLast_mem hne)
        simp only [hh, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        let s' : OpenClowSeq m h :=
          ⟨s.closed, pre, s.closed_pw, s.closed_lt,
            fun w hw => s.curr_lt w (hcs ▸ hsplit ▸ List.mem_append_left _ hw)⟩
        refine ⟨s'.endVert, s', ?_, ?_⟩
        · rw [mem_openSeqsFinset_iff]
          refine ⟨?_, rfl⟩
          rw [hcs, hsplit, List.length_append, List.length_singleton] at hlen
          dsimp only [s']; omega
        · ext
          · rfl
          · simp only [OpenClowSeq.extend, s', hu, pairMate_pairMate, hcs, hsplit]

private lemma clowDP_eq_sum_openSeqsFinset {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    ∀ (t : ℕ) (h : Fin m) (u : Fin (2 * m)),
      clowDP A t h u = ∑ s ∈ openSeqsFinset m t h u, s.weight A
  | 0, h, u => by
    rw [clowDP_zero]
    dsimp only [openSeqsFinset]
    split_ifs <;> simp [OpenClowSeq.weight, clowSeqWeight_nil, walkPrefixWeight]
  | t + 1, h, u => by
    rw [clowDP_succ]
    dsimp only [openSeqsFinset]
    have hdisj_top : Disjoint
        (if hh : h < pairIdx u then
          Finset.univ.biUnion fun v : Fin (2 * m) =>
            (openSeqsFinset m t h v).image fun s => s.extend u hh
        else ∅)
        (if u = oddVert h then
          (Finset.univ.filter fun hp : Fin m => hp < h).attach.biUnion fun hp =>
            Finset.univ.biUnion fun v : Fin (2 * m) =>
              (openSeqsFinset m t hp.1 v).image fun s =>
                s.reopen (Finset.mem_filter.mp hp.2).2
        else ∅) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      split_ifs at hs1 with hh
      · split_ifs at hs2 with hu
        · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hs1
          simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ,
            Finset.mem_image] at hs2
          obtain ⟨_, s₁, _, rfl⟩ := hs1
          obtain ⟨_, _, s₂, _, hEq⟩ := hs2
          have := congrArg OpenClowSeq.currSteps hEq
          simp [OpenClowSeq.extend, OpenClowSeq.reopen] at this
        · exact absurd hs2 (Finset.notMem_empty _)
      · exact absurd hs1 (Finset.notMem_empty _)
    rw [Finset.sum_union hdisj_top]
    congr 1
    · split_ifs with hh
      · have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * m)))
            (fun v => (openSeqsFinset m t h v).image fun s => s.extend u hh) := by
          intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_image] at hs1 hs2
          obtain ⟨s₁, hs₁, rfl⟩ := hs1
          obtain ⟨s₂, hs₂, hEq⟩ := hs2
          have hs_eq : s₁ = s₂ := OpenClowSeq.ext
            (congrArg OpenClowSeq.closed hEq).symm
            (List.append_inj_left' (congrArg OpenClowSeq.currSteps hEq) rfl).symm
          subst hs_eq
          have h1 := ((mem_openSeqsFinset_iff m t h v₁ s₁).mp hs₁).2
          have h2 := ((mem_openSeqsFinset_iff m t h v₂ s₁).mp hs₂).2
          exact hne (h1.symm.trans h2)
        rw [Finset.sum_biUnion hpw]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [clowDP_eq_sum_openSeqsFinset A t h v, Finset.sum_mul, Finset.sum_image]
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hend := ((mem_openSeqsFinset_iff m t h v s).mp hs).2
          simp only [OpenClowSeq.weight, OpenClowSeq.extend, walkPrefixWeight_append_singleton]
          rw [show (match s.currSteps.getLast? with | none => oddVert h | some x => pairMate x) =
            v from hend]
          ring
        · intro s₁ _ s₂ _ hEq
          have h1 := congrArg OpenClowSeq.closed hEq
          have h2 := congrArg OpenClowSeq.currSteps hEq
          simp only [OpenClowSeq.extend] at h1 h2
          exact OpenClowSeq.ext h1 (List.append_inj_left' h2 rfl)
      · simp
    · split_ifs with hu
      · have hpw1 : Set.PairwiseDisjoint
            ((Finset.univ.filter fun hp : Fin m => hp < h).attach :
              Set {hp : Fin m // hp ∈ Finset.univ.filter fun hp : Fin m => hp < h})
            (fun hp => Finset.univ.biUnion fun v : Fin (2 * m) =>
              (openSeqsFinset m t hp.1 v).image fun s =>
                s.reopen (Finset.mem_filter.mp hp.2).2) := by
          intro hp₁ _ hp₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hs1 hs2
          obtain ⟨_, s₁, _, rfl⟩ := hs1
          obtain ⟨_, s₂, _, hEq⟩ := hs2
          have hcl := congrArg OpenClowSeq.closed hEq
          simp only [OpenClowSeq.reopen, OpenClowSeq.close] at hcl
          have hlast := List.append_inj_right' hcl rfl
          have hhead := congrArg Clow.head (List.cons.inj hlast).1
          exact hne (Subtype.ext hhead.symm)
        rw [Finset.sum_biUnion hpw1, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun hp _ => ?_
        have hpw2 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * m)))
            (fun v => (openSeqsFinset m t hp.1 v).image fun s =>
              s.reopen (Finset.mem_filter.mp hp.2).2) := by
          intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_image] at hs1 hs2
          obtain ⟨s₁, hs₁, rfl⟩ := hs1
          obtain ⟨s₂, hs₂, hEq⟩ := hs2
          have hcl := congrArg OpenClowSeq.closed hEq
          simp only [OpenClowSeq.reopen, OpenClowSeq.close] at hcl
          have hpre := List.append_inj_left' hcl rfl
          have hlast := (List.cons.inj (List.append_inj_right' hcl rfl)).1
          have hs_eq : s₁ = s₂ := OpenClowSeq.ext hpre.symm (congrArg Clow.steps hlast).symm
          subst hs_eq
          have h1 := ((mem_openSeqsFinset_iff m t hp.1 v₁ s₁).mp hs₁).2
          have h2 := ((mem_openSeqsFinset_iff m t hp.1 v₂ s₁).mp hs₂).2
          exact hne (h1.symm.trans h2)
        rw [Finset.sum_biUnion hpw2]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [clowDP_eq_sum_openSeqsFinset A t hp.1 v, Finset.sum_mul, Finset.sum_image]
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hend := ((mem_openSeqsFinset_iff m t hp.1 v s).mp hs).2
          simp only [OpenClowSeq.weight, OpenClowSeq.reopen, walkPrefixWeight, mul_one,
            clowSeqWeight_close, hend]
        · intro s₁ _ s₂ _ hEq
          have hcl := congrArg OpenClowSeq.closed hEq
          simp only [OpenClowSeq.reopen, OpenClowSeq.close] at hcl
          exact OpenClowSeq.ext (List.append_inj_left' hcl rfl)
            (congrArg Clow.steps (List.cons.inj (List.append_inj_right' hcl rfl)).1)
      · simp

/-- Finset of all valid clow sequences of total length `m`. -/
def clowSeqsFinset (m : ℕ) : Finset (List (Clow m)) :=
  match m with
  | 0 => {[]}
  | k + 1 =>
    Finset.univ.biUnion fun h : Fin (k + 1) =>
      Finset.univ.biUnion fun v : Fin (2 * (k + 1)) =>
        (openSeqsFinset (k + 1) k h v).image OpenClowSeq.close

lemma mem_clowSeqsFinset_iff (m : ℕ) (cs : List (Clow m)) :
    cs ∈ clowSeqsFinset m ↔ ValidClowSeq m cs := by
  cases m with
  | zero =>
    simp only [clowSeqsFinset, Finset.mem_singleton, validClowSeq_iff]
    constructor
    · rintro rfl; exact ⟨List.Pairwise.nil, rfl⟩
    · rintro ⟨_, hsum⟩
      cases cs with
      | nil => rfl
      | cons c rest => simp [Clow.len_eq_succ] at hsum
  | succ k =>
    simp only [clowSeqsFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      validClowSeq_iff]
    constructor
    · rintro ⟨h, v, s, hs, rfl⟩
      obtain ⟨hlen, _⟩ := (mem_openSeqsFinset_iff (k + 1) k h v s).mp hs
      refine ⟨?_, ?_⟩
      · rw [OpenClowSeq.close, List.pairwise_append]
        exact ⟨s.closed_pw, List.pairwise_singleton _ _, fun c hc d hd => by
          rw [List.mem_singleton.mp hd]; exact s.closed_lt c hc⟩
      · simp only [OpenClowSeq.close, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Clow.len_eq_succ]
        omega
    · rintro ⟨hpw, hsum⟩
      have hne : cs ≠ [] := by
        intro h0; subst h0; simp at hsum
      set pre := cs.dropLast
      set c := cs.getLast hne
      have hsplit : cs = pre ++ [c] := (List.dropLast_append_getLast hne).symm
      rw [hsplit, List.pairwise_append] at hpw
      let s : OpenClowSeq (k + 1) c.head :=
        ⟨pre, c.steps, hpw.1, fun d hd => hpw.2.2 d hd c List.mem_cons_self, c.head_lt⟩
      refine ⟨c.head, s.endVert, s, ?_, ?_⟩
      · rw [mem_openSeqsFinset_iff]
        refine ⟨?_, rfl⟩
        rw [hsplit] at hsum
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Clow.len_eq_succ] at hsum
        dsimp only [s]; omega
      · simp only [OpenClowSeq.close, s, hsplit]

lemma clowPfaffianEven_eq_sum_clowSeqsFinset {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    clowPfaffianEven A = ∑ cs ∈ clowSeqsFinset m, clowSeqWeight A cs := by
  cases m with
  | zero => simp [clowPfaffianEven_zero, clowSeqsFinset, clowSeqWeight_nil]
  | succ k =>
    rw [clowPfaffianEven_succ]
    dsimp only [clowSeqsFinset]
    have hpw1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k + 1)))
        (fun h => Finset.univ.biUnion fun v : Fin (2 * (k + 1)) =>
          (openSeqsFinset (k + 1) k h v).image OpenClowSeq.close) := by
      intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro cs hs1 hs2
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hs1 hs2
      obtain ⟨_, s₁, _, rfl⟩ := hs1
      obtain ⟨_, s₂, _, hEq⟩ := hs2
      have hlast := (List.cons.inj (List.append_inj_right' hEq rfl)).1
      exact hne (congrArg Clow.head hlast).symm
    rw [Finset.sum_biUnion hpw1]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hpw2 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 * (k + 1))))
        (fun v => (openSeqsFinset (k + 1) k h v).image OpenClowSeq.close) := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro cs hs1 hs2
      simp only [Finset.mem_image] at hs1 hs2
      obtain ⟨s₁, hs₁, rfl⟩ := hs1
      obtain ⟨s₂, hs₂, hEq⟩ := hs2
      have hs_eq : s₁ = s₂ := OpenClowSeq.ext (List.append_inj_left' hEq rfl).symm
        (congrArg Clow.steps (List.cons.inj (List.append_inj_right' hEq rfl)).1).symm
      subst hs_eq
      have h1 := ((mem_openSeqsFinset_iff (k + 1) k h v₁ s₁).mp hs₁).2
      have h2 := ((mem_openSeqsFinset_iff (k + 1) k h v₂ s₁).mp hs₂).2
      exact hne (h1.symm.trans h2)
    rw [Finset.sum_biUnion hpw2]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [clowDP_eq_sum_openSeqsFinset A k h v, Finset.sum_mul, Finset.sum_image]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hend := ((mem_openSeqsFinset_iff (k + 1) k h v s).mp hs).2
      rw [clowSeqWeight_close, hend]
    · intro s₁ _ s₂ _ hEq
      exact OpenClowSeq.ext (List.append_inj_left' hEq rfl)
        (congrArg Clow.steps (List.cons.inj (List.append_inj_right' hEq rfl)).1)


end Papers.arxiv_2509_12347
