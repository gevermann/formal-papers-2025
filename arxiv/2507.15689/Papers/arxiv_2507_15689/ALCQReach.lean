module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.Encoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Capped-Sum Reachability Closure for ALCQ Witnessing Functions

This module implements and verifies `reachVectors`, a capped-sum vector reachability closure over
cardinality requirements `(n_k, fillerIdx_k, atLeastIdx_k)` that decides the existence of ALCQ
witnessing functions without mixed-radix division/modulo arithmetic.

## Main definitions

* `Papers.arxiv_2507_15689.encReq`: encoding of a requirement `(n, fillerIdx, atLeastIdx)`.
* `Papers.arxiv_2507_15689.boxCard`, `Papers.arxiv_2507_15689.zeroVec`,
  `Papers.arxiv_2507_15689.mrStep`: box cardinality and one-successor capped increment.
* `Papers.arxiv_2507_15689.reachAdd`, `Papers.arxiv_2507_15689.reachAddFold`,
  `Papers.arxiv_2507_15689.reachRound`, `Papers.arxiv_2507_15689.reachVectors`: iterative
  reachability closure.
* `Papers.arxiv_2507_15689.matchesReach`: checks whether a type bitmask matches a reachable
  capped-sum vector.
* `Papers.arxiv_2507_15689.cappedSumVec`: mathematical capped-sum vector of a finite
  multiplicity function `w : Fin active.length → ℕ`.

## Main results

* `Papers.arxiv_2507_15689.mem_reachVectors_iff`: exact soundness and completeness of
  `reachVectors` whenever `boxCard reqs ≤ pad`.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

/-- Encoding of a cardinality requirement `(n, fillerIdx, atLeastIdx)` with binary threshold `n`
and unary subconcept indices. -/
abbrev encReq : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encUnary encUnary)

/-- Bit-length of an encoded cardinality requirement. -/
theorem length_encReq (r : ℕ × ℕ × ℕ) :
    (encReq r).length =
      2 * (encNat r.1).length + 1 +
        (2 * (encUnary r.2.1).length + 1 + (encUnary r.2.2).length) := by
  simp only [encReq, length_encPair]

/-- Product `∏ (n_k + 1)` of box dimensions for a requirement list `reqs`. -/
def boxCard (reqs : List (ℕ × ℕ × ℕ)) : ℕ :=
  (reqs.map fun req => req.1 + 1).prod

/-- Definitional unfolding of `boxCard`. -/
theorem boxCard_eq (reqs : List (ℕ × ℕ × ℕ)) :
    boxCard reqs = (reqs.map fun req => req.1 + 1).prod := by
  rfl

/-- Zero vector of length `reqs.length`. -/
def zeroVec (reqs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  (List.range reqs.length).map fun _ => 0

/-- Definitional unfolding of `zeroVec`. -/
theorem zeroVec_eq (reqs : List (ℕ × ℕ × ℕ)) :
    zeroVec reqs = (List.range reqs.length).map (fun _ => 0) := by
  rfl

/-- Add one successor of type `t'Mask` to capped-sum vector `s` for requirements `reqs`. -/
def mrStep (reqs : List (ℕ × ℕ × ℕ)) (t'Mask : ℕ) (s : List ℕ) : List ℕ :=
  (List.range reqs.length).map fun k =>
    let req := reqs.getD k (0, 0, 0)
    let cur := s.getD k 0
    if t'Mask.testBit req.2.1 then
      if decide (cur < req.1) then cur + 1 else req.1
    else
      if decide (cur < req.1) then cur else req.1

/-- Definitional unfolding of `mrStep`. -/
theorem mrStep_eq (reqs : List (ℕ × ℕ × ℕ)) (t'Mask : ℕ) (s : List ℕ) :
    mrStep reqs t'Mask s = (List.range reqs.length).map (fun k =>
      let req := reqs.getD k (0, 0, 0)
      let cur := s.getD k 0
      if t'Mask.testBit req.2.1 then
        if decide (cur < req.1) then cur + 1 else req.1
      else
        if decide (cur < req.1) then cur else req.1) := by
  rfl

/-- Append `v` to `acc` when `acc.length < pad` and `v` is not already present. -/
def reachAdd (pad : ℕ) (acc : List (List ℕ)) (v : List ℕ) : List (List ℕ) :=
  if decide (acc.length < pad) && !acc.contains v then acc ++ [v] else acc

/-- Definitional unfolding of `reachAdd`. -/
theorem reachAdd_eq (pad : ℕ) (acc : List (List ℕ)) (v : List ℕ) :
    reachAdd pad acc v =
      (if decide (acc.length < pad) && !acc.contains v then acc ++ [v] else acc) := by
  rfl

/-- Inner fold expanding a single reachable vector `s` by all active types. -/
def reachAddFold (reqs : List (ℕ × ℕ × ℕ)) (pad : ℕ) (active : List ℕ)
    (acc : List (List ℕ)) (s : List ℕ) : List (List ℕ) :=
  active.foldl (fun acc' t' => reachAdd pad acc' (mrStep reqs t' s)) acc

/-- Definitional unfolding of `reachAddFold`. -/
theorem reachAddFold_eq (reqs : List (ℕ × ℕ × ℕ)) (pad : ℕ) (active : List ℕ)
    (acc : List (List ℕ)) (s : List ℕ) :
    reachAddFold reqs pad active acc s =
      active.foldl (fun acc' t' => reachAdd pad acc' (mrStep reqs t' s)) acc := by
  rfl

/-- One round of capped-sum reachability expansion over `reach`. -/
def reachRound (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ)
    (reach : List (List ℕ)) : List (List ℕ) :=
  reach.foldl (reachAddFold reqs pad active) reach

/-- Definitional unfolding of `reachRound`. -/
theorem reachRound_eq (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ)
    (reach : List (List ℕ)) :
    reachRound reqs active pad reach = reach.foldl (reachAddFold reqs pad active) reach := by
  rfl

/-- Full capped-sum reachability closure after `pad` rounds starting from `[zeroVec reqs]`. -/
def reachVectors (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ) : List (List ℕ) :=
  (reachRound reqs active pad)^[pad] [zeroVec reqs]

/-- Definitional unfolding of `reachVectors`. -/
theorem reachVectors_eq (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ) :
    reachVectors reqs active pad = (reachRound reqs active pad)^[pad] [zeroVec reqs] := by
  rfl

/-- Check whether `tMask` matches a reachable capped-sum vector in `reach` for `reqs`. -/
def matchesReach (reqs : List (ℕ × ℕ × ℕ)) (reach : List (List ℕ)) (tMask : ℕ) : Bool :=
  reach.any fun s =>
    (List.range reqs.length).all fun k =>
      let req := reqs.getD k (0, 0, 0)
      tMask.testBit req.2.2 == (s.getD k 0 == req.1)

/-- Definitional unfolding of `matchesReach`. -/
theorem matchesReach_eq (reqs : List (ℕ × ℕ × ℕ)) (reach : List (List ℕ)) (tMask : ℕ) :
    matchesReach reqs reach tMask = (reach.any fun s =>
      (List.range reqs.length).all fun k =>
        let req := reqs.getD k (0, 0, 0)
        tMask.testBit req.2.2 == (s.getD k 0 == req.1)) := by
  rfl

theorem matchesReach_eq_true_iff (reqs : List (ℕ × ℕ × ℕ)) (reach : List (List ℕ)) (tMask : ℕ) :
    matchesReach reqs reach tMask = true ↔
      ∃ s ∈ reach, ∀ k < reqs.length,
        tMask.testBit (reqs.getD k (0, 0, 0)).2.2 =
          (s.getD k 0 == (reqs.getD k (0, 0, 0)).1) := by
  simp [matchesReach]

/-- Capped-sum vector produced by finite multiplicities `w : Fin active.length → ℕ`. -/
def cappedSumVec (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ)
    (w : Fin active.length → ℕ) : List ℕ :=
  (List.range reqs.length).map fun k =>
    let req := reqs.getD k (0, 0, 0)
    min (∑ j : Fin active.length, if active[j.1].testBit req.2.1 then w j else 0) req.1

private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, h]

theorem cappedSumVec_getD (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ)
    (w : Fin active.length → ℕ) {k : ℕ} (hk : k < reqs.length) :
    (cappedSumVec reqs active w).getD k 0 =
      min (∑ j : Fin active.length,
        if active[j.1].testBit (reqs.getD k (0, 0, 0)).2.1 then w j else 0)
        (reqs.getD k (0, 0, 0)).1 := by
  rw [getD_eq_getElem_of_lt _ _ _ (by simp [cappedSumVec, hk])]
  simp [cappedSumVec]

/-- Predicate characterizing vectors inside the requirement box `∏_k [0, n_k]`. -/
def InBox (reqs : List (ℕ × ℕ × ℕ)) (s : List ℕ) : Prop :=
  s.length = reqs.length ∧ ∀ k < reqs.length, s.getD k 0 ≤ (reqs.getD k (0, 0, 0)).1

theorem inBox_iff {reqs : List (ℕ × ℕ × ℕ)} {s : List ℕ} :
    InBox reqs s ↔
      s.length = reqs.length ∧ ∀ k < reqs.length, s.getD k 0 ≤ (reqs.getD k (0, 0, 0)).1 :=
  Iff.rfl

theorem zeroVec_inBox (reqs : List (ℕ × ℕ × ℕ)) : InBox reqs (zeroVec reqs) := by
  refine ⟨by simp [zeroVec], fun k hk => ?_⟩
  rw [getD_eq_getElem_of_lt _ _ _ (by simp [zeroVec, hk])]
  simp [zeroVec]

private theorem zeroVec_eq_cappedSumVec (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) :
    zeroVec reqs = cappedSumVec reqs active (fun _ => 0) := by
  apply List.ext_getElem (by simp [zeroVec, cappedSumVec])
  intro k h1 h2
  simp [zeroVec, cappedSumVec]

theorem mrStep_inBox (reqs : List (ℕ × ℕ × ℕ)) (t' : ℕ) (s : List ℕ) :
    InBox reqs (mrStep reqs t' s) := by
  refine ⟨by simp [mrStep], fun k hk => ?_⟩
  rw [getD_eq_getElem_of_lt _ _ _ (by simp [mrStep, hk])]
  simp only [mrStep, List.getElem_map, List.getElem_range]
  split_ifs with h1 h2 h3
  · simp only [decide_eq_true_eq] at h2; omega
  · exact le_rfl
  · simp only [decide_eq_true_eq] at h3; omega
  · exact le_rfl

private theorem mrStep_cappedSumVec (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ)
    (w : Fin active.length → ℕ) (j₀ : Fin active.length) :
    mrStep reqs active[j₀.1] (cappedSumVec reqs active w) =
      cappedSumVec reqs active (Function.update w j₀ (w j₀ + 1)) := by
  classical
  apply List.ext_getElem (by simp [mrStep, cappedSumVec])
  intro k h1 h2
  have hk : k < reqs.length := by simpa [mrStep] using h1
  simp only [mrStep, List.getElem_map, List.getElem_range, cappedSumVec_getD _ _ _ hk]
  have hRHS : (cappedSumVec reqs active (Function.update w j₀ (w j₀ + 1)))[k] =
      min (∑ j : Fin active.length,
        if active[j.1].testBit (reqs.getD k (0, 0, 0)).2.1 then
          Function.update w j₀ (w j₀ + 1) j else 0) (reqs.getD k (0, 0, 0)).1 := by
    simp [cappedSumVec]
  rw [hRHS]
  set req := reqs.getD k (0, 0, 0)
  have hsum : (∑ j : Fin active.length,
        if active[j.1].testBit req.2.1 then Function.update w j₀ (w j₀ + 1) j else 0) =
      (∑ j : Fin active.length, if active[j.1].testBit req.2.1 then w j else 0) +
        (if active[j₀.1].testBit req.2.1 then 1 else 0) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
    have hrest : (∑ j ∈ Finset.univ.erase j₀,
        if active[j.1].testBit req.2.1 then Function.update w j₀ (w j₀ + 1) j else 0) =
        ∑ j ∈ Finset.univ.erase j₀, if active[j.1].testBit req.2.1 then w j else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    split_ifs <;> omega
  rw [hsum]
  split_ifs with hb hlt hlt2 <;> simp_all <;> omega

private theorem list_prod_map_eq_fintype_prod {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).prod = ∏ k : Fin l.length, f l[k.1] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ, ih]
    rfl

private theorem length_nodup_inBox_le (reqs : List (ℕ × ℕ × ℕ)) {l : List (List ℕ)}
    (hnodup : l.Nodup) (hbox : ∀ s ∈ l, InBox reqs s) : l.length ≤ boxCard reqs := by
  let emb : Fin l.length → ∀ k : Fin reqs.length, Fin (reqs[k.1].1 + 1) := fun i k =>
    let s := l[i.1]
    have hs := hbox s (List.getElem_mem i.2)
    ⟨s.getD k.1 0, Nat.lt_succ_of_le (by
      have := hs.2 k.1 k.2
      rwa [getD_eq_getElem_of_lt _ _ _ k.2] at this)⟩
  have hinj : Function.Injective emb := by
    intro i j hij
    have heq : l[i.1] = l[j.1] := by
      have hi := hbox l[i.1] (List.getElem_mem i.2)
      have hj := hbox l[j.1] (List.getElem_mem j.2)
      apply List.ext_getElem (hi.1.trans hj.1.symm)
      intro k hk1 hk2
      have hk : k < reqs.length := hi.1 ▸ hk1
      have hfk : (emb i ⟨k, hk⟩).val = (emb j ⟨k, hk⟩).val :=
        congrArg Fin.val (congrFun hij ⟨k, hk⟩)
      dsimp only [emb] at hfk
      rwa [getD_eq_getElem_of_lt _ _ _ hk1, getD_eq_getElem_of_lt _ _ _ hk2] at hfk
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hcard := Fintype.card_le_of_injective emb hinj
  simp only [Fintype.card_fin, Fintype.card_pi] at hcard
  rwa [boxCard, list_prod_map_eq_fintype_prod]

private theorem reachAdd_prefix (pad : ℕ) (acc : List (List ℕ)) (v : List ℕ) :
    acc <+: reachAdd pad acc v := by
  unfold reachAdd
  split_ifs
  · exact List.prefix_append acc [v]
  · exact List.prefix_refl acc

private theorem reachAdd_nodup (pad : ℕ) {acc : List (List ℕ)} (hn : acc.Nodup) (v : List ℕ) :
    (reachAdd pad acc v).Nodup := by
  unfold reachAdd
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have hnot : v ∉ acc := fun hm => by
      have hc : acc.contains v = true := List.contains_iff_mem.mpr hm
      rw [h.2] at hc; cases hc
    exact List.nodup_append.mpr ⟨hn, List.nodup_singleton v, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hnot (heq ▸ hx)⟩
  · exact hn

theorem reachAdd_prop (pad : ℕ) {P : List ℕ → Prop} {acc : List (List ℕ)} {v : List ℕ}
    (hacc : ∀ s ∈ acc, P s) (hv : P v) : ∀ s ∈ reachAdd pad acc v, P s := by
  unfold reachAdd
  split_ifs
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hacc s h
    · simp only [List.mem_singleton] at h; exact h ▸ hv
  · exact hacc

theorem reachAdd_length_le (pad : ℕ) (acc : List (List ℕ)) (v : List ℕ) :
    (reachAdd pad acc v).length ≤ max acc.length pad := by
  unfold reachAdd
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_append, List.length_singleton]
    omega
  · exact le_max_left _ _

private theorem reachAdd_mem_of_lt (pad : ℕ) {acc : List (List ℕ)} {v : List ℕ}
    (hlt : acc.length < pad) : v ∈ reachAdd pad acc v := by
  unfold reachAdd
  by_cases hv : v ∈ acc
  · split_ifs
    · exact List.mem_append_left _ hv
    · exact hv
  · have hc : (decide (acc.length < pad) && !acc.contains v) = true := by
      simp [hlt, hv]
    simp only [hc, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

private theorem reachAddFold_inv (reqs : List (ℕ × ℕ × ℕ)) (pad : ℕ) (active : List ℕ)
    (acc : List (List ℕ)) (s : List ℕ) :
    acc <+: reachAddFold reqs pad active acc s ∧
    (acc.Nodup → (reachAddFold reqs pad active acc s).Nodup) ∧
    ((∀ u ∈ acc, InBox reqs u) → ∀ u ∈ reachAddFold reqs pad active acc s, InBox reqs u) ∧
    ((∀ u ∈ acc, ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) →
      (∃ w : Fin active.length → ℕ, s = cappedSumVec reqs active w) →
      ∀ u ∈ reachAddFold reqs pad active acc s,
        ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) := by
  unfold reachAddFold
  suffices h : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ∈ active) (a : List (List ℕ)),
      a <+: l.foldl (fun acc' t' => reachAdd pad acc' (mrStep reqs t' s)) a ∧
      (a.Nodup → (l.foldl (fun acc' t' => reachAdd pad acc' (mrStep reqs t' s)) a).Nodup) ∧
      ((∀ u ∈ a, InBox reqs u) →
        ∀ u ∈ l.foldl (fun acc' t' => reachAdd pad acc' (mrStep reqs t' s)) a, InBox reqs u) ∧
      ((∀ u ∈ a, ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) →
        (∃ w : Fin active.length → ℕ, s = cappedSumVec reqs active w) →
        ∀ u ∈ l.foldl (fun acc' t' => reachAdd pad acc' (mrStep reqs t' s)) a,
          ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) by
    exact h active (fun _ hx => hx) acc
  intro l
  induction l with
  | nil => intro _ a; exact ⟨List.prefix_refl a, id, id, fun h _ => h⟩
  | cons t' ts ih =>
    intro hl a
    have h1 := ih (fun x hx => hl x (List.mem_cons_of_mem t' hx))
      (reachAdd pad a (mrStep reqs t' s))
    refine ⟨(reachAdd_prefix pad a _).trans h1.1,
      fun hn => h1.2.1 (reachAdd_nodup pad hn _),
      fun hb => h1.2.2.1 (reachAdd_prop pad hb (mrStep_inBox reqs t' s)),
      fun hw hs => h1.2.2.2 (reachAdd_prop pad hw ?_) hs⟩
    rcases hs with ⟨w, rfl⟩
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem (hl t' List.mem_cons_self)
    exact ⟨Function.update w ⟨idx, hidx⟩ (w ⟨idx, hidx⟩ + 1),
      by rw [← hEq]; exact mrStep_cappedSumVec reqs active w ⟨idx, hidx⟩⟩

theorem reachAddFold_length_le (reqs : List (ℕ × ℕ × ℕ)) (pad : ℕ) (active : List ℕ)
    (acc : List (List ℕ)) (s : List ℕ) :
    (reachAddFold reqs pad active acc s).length ≤ max acc.length pad := by
  unfold reachAddFold
  induction active generalizing acc with
  | nil => exact le_max_left _ _
  | cons t' ts ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    have h1 := reachAdd_length_le pad acc (mrStep reqs t' s)
    omega

theorem reachRound_length_le (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ)
    (reach : List (List ℕ)) :
    (reachRound reqs active pad reach).length ≤ max reach.length pad := by
  unfold reachRound
  suffices h : ∀ (l : List (List ℕ)) (a : List (List ℕ)),
      (l.foldl (reachAddFold reqs pad active) a).length ≤ max a.length pad from h reach reach
  intro l
  induction l with
  | nil => intro a; exact le_max_left _ _
  | cons s ss ih =>
    intro a
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    have h1 := reachAddFold_length_le reqs pad active a s
    omega

private theorem reachRound_inv (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ)
    (reach : List (List ℕ)) :
    reach <+: reachRound reqs active pad reach ∧
    (reach.Nodup → (reachRound reqs active pad reach).Nodup) ∧
    ((∀ u ∈ reach, InBox reqs u) → ∀ u ∈ reachRound reqs active pad reach, InBox reqs u) ∧
    ((∀ u ∈ reach, ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) →
      ∀ u ∈ reachRound reqs active pad reach,
        ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) := by
  unfold reachRound
  suffices h : ∀ (l : List (List ℕ)) (a : List (List ℕ)),
      a <+: l.foldl (reachAddFold reqs pad active) a ∧
      (a.Nodup → (l.foldl (reachAddFold reqs pad active) a).Nodup) ∧
      ((∀ u ∈ a, InBox reqs u) → ∀ u ∈ l.foldl (reachAddFold reqs pad active) a, InBox reqs u) ∧
      ((∀ u ∈ a, ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) →
        (∀ s ∈ l, ∃ w : Fin active.length → ℕ, s = cappedSumVec reqs active w) →
        ∀ u ∈ l.foldl (reachAddFold reqs pad active) a,
          ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) by
    have h0 := h reach reach
    exact ⟨h0.1, h0.2.1, h0.2.2.1, fun hw => h0.2.2.2 hw hw⟩
  intro l
  induction l with
  | nil => intro a; exact ⟨List.prefix_refl a, id, id, fun h _ => h⟩
  | cons s ss ih =>
    intro a
    have hf := reachAddFold_inv reqs pad active a s
    have h1 := ih (reachAddFold reqs pad active a s)
    exact ⟨hf.1.trans h1.1, fun hn => h1.2.1 (hf.2.1 hn),
      fun hb => h1.2.2.1 (hf.2.2.1 hb),
      fun hw hsl => h1.2.2.2 (hf.2.2.2 hw (hsl s List.mem_cons_self))
        (fun x hx => hsl x (List.mem_cons_of_mem s hx))⟩

theorem reachVectors_iter_inv (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad k : ℕ) :
    ((reachRound reqs active pad)^[k] [zeroVec reqs]).Nodup ∧
    ((reachRound reqs active pad)^[k] [zeroVec reqs]).length ≤ max 1 pad ∧
    (∀ u ∈ (reachRound reqs active pad)^[k] [zeroVec reqs], InBox reqs u) ∧
    (∀ u ∈ (reachRound reqs active pad)^[k] [zeroVec reqs],
      ∃ w : Fin active.length → ℕ, u = cappedSumVec reqs active w) := by
  induction k with
  | zero =>
    refine ⟨List.nodup_singleton _, by simp, fun u hu => ?_, fun u hu => ?_⟩
    · simp only [Function.iterate_zero_apply, List.mem_singleton] at hu
      exact hu ▸ zeroVec_inBox reqs
    · simp only [Function.iterate_zero_apply, List.mem_singleton] at hu
      exact ⟨fun _ => 0, hu.trans (zeroVec_eq_cappedSumVec reqs active)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hr := reachRound_inv reqs active pad ((reachRound reqs active pad)^[k] [zeroVec reqs])
    have hlen := reachRound_length_le reqs active pad
      ((reachRound reqs active pad)^[k] [zeroVec reqs])
    exact ⟨hr.2.1 ih.1, hlen.trans (by omega), hr.2.2.1 ih.2.2.1, hr.2.2.2 ih.2.2.2⟩

private theorem mem_reachRound_mrStep (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ)
    {reach : List (List ℕ)} (hnodup : reach.Nodup) (hbox : ∀ u ∈ reach, InBox reqs u)
    (hpad : boxCard reqs ≤ pad) {s : List ℕ} (hs : s ∈ reach) {t' : ℕ} (ht' : t' ∈ active) :
    mrStep reqs t' s ∈ reachRound reqs active pad reach := by
  have hfoldMem : ∀ (l : List ℕ) (a : List (List ℕ)), a.Nodup → (∀ u ∈ a, InBox reqs u) →
      t' ∈ l →
      mrStep reqs t' s ∈ l.foldl (fun acc' x => reachAdd pad acc' (mrStep reqs x s)) a := by
    intro l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
      intro a hna hba hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with hEq | hxs
      · rw [← hEq]
        have hpref : reachAdd pad a (mrStep reqs t' s) <+:
            xs.foldl (fun acc' y => reachAdd pad acc' (mrStep reqs y s))
              (reachAdd pad a (mrStep reqs t' s)) := by
          clear ih
          suffices hp : ∀ (zs : List ℕ) (b : List (List ℕ)),
              b <+: zs.foldl (fun acc' z => reachAdd pad acc' (mrStep reqs z s)) b from hp xs _
          intro zs
          induction zs with
          | nil => intro b; exact List.prefix_refl b
          | cons z zs' ihz => intro b; exact (reachAdd_prefix pad b _).trans (ihz _)
        by_cases hm : mrStep reqs t' s ∈ a
        · exact hpref.subset ((reachAdd_prefix pad a _).subset hm)
        · have hlen : a.length < pad := by
            have hn' : (mrStep reqs t' s :: a).Nodup := List.nodup_cons.mpr ⟨hm, hna⟩
            have hb' : ∀ u ∈ mrStep reqs t' s :: a, InBox reqs u := fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact mrStep_inBox reqs t' s
              · exact hba u hu'
            have hle := length_nodup_inBox_le reqs hn' hb'
            simp only [List.length_cons] at hle
            omega
          exact hpref.subset (reachAdd_mem_of_lt pad hlen)
      · exact ih (reachAdd pad a (mrStep reqs x s)) (reachAdd_nodup pad hna _)
          (reachAdd_prop pad hba (mrStep_inBox reqs x s)) hxs
  unfold reachRound
  suffices h : ∀ (l : List (List ℕ)) (a : List (List ℕ)), a.Nodup → (∀ u ∈ a, InBox reqs u) →
      s ∈ l → mrStep reqs t' s ∈ l.foldl (reachAddFold reqs pad active) a by
    exact h reach reach hnodup hbox hs
  intro l
  induction l with
  | nil => intro _ _ _ h; cases h
  | cons u us ih =>
    intro a hna hba hmem
    simp only [List.foldl_cons]
    have hinv := reachAddFold_inv reqs pad active a u
    rcases List.mem_cons.mp hmem with hEq | hus
    · rw [← hEq]
      have h1 := hfoldMem active a hna hba ht'
      have hpref : reachAddFold reqs pad active a s <+:
          us.foldl (reachAddFold reqs pad active) (reachAddFold reqs pad active a s) := by
        clear ih
        suffices hp : ∀ (zs : List (List ℕ)) (b : List (List ℕ)),
            b <+: zs.foldl (reachAddFold reqs pad active) b from hp us _
        intro zs
        induction zs with
        | nil => intro b; exact List.prefix_refl b
        | cons z zs' ihz =>
          intro b; exact (reachAddFold_inv reqs pad active b z).1.trans (ihz _)
      exact hpref.subset h1
    · exact ih (reachAddFold reqs pad active a u) (hinv.2.1 hna) (hinv.2.2.1 hba) hus

/-- Exact specification of `reachVectors`: when `boxCard reqs ≤ pad`, `reachVectors` contains
precisely the capped-sum vectors of all finite multiplicities `w : Fin active.length → ℕ`. -/
theorem mem_reachVectors_iff (reqs : List (ℕ × ℕ × ℕ)) (active : List ℕ) (pad : ℕ)
    (hpad : boxCard reqs ≤ pad) (s : List ℕ) :
    s ∈ reachVectors reqs active pad ↔
      ∃ w : Fin active.length → ℕ, s = cappedSumVec reqs active w := by
  have hinv := reachVectors_iter_inv reqs active pad pad
  constructor
  · exact hinv.2.2.2 s
  · rintro ⟨w, rfl⟩
    set reachStep := reachRound reqs active pad
    have hfix : reachStep (reachStep^[pad] [zeroVec reqs]) = reachStep^[pad] [zeroVec reqs] := by
      have hex : ∃ j < pad, reachStep^[j + 1] [zeroVec reqs] = reachStep^[j] [zeroVec reqs] := by
        by_contra hall
        push Not at hall
        have hinc : ∀ k ≤ pad, k + 1 ≤ (reachStep^[k] [zeroVec reqs]).length := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have hpref := (reachRound_inv reqs active pad (reachStep^[k] [zeroVec reqs])).1
            have hne := hall k (by omega)
            rw [Function.iterate_succ_apply'] at hne ⊢
            have hle : (reachStep^[k] [zeroVec reqs]).length ≤
                (reachStep (reachStep^[k] [zeroVec reqs])).length :=
              hpref.length_le
            have hlt : (reachStep^[k] [zeroVec reqs]).length <
                (reachStep (reachStep^[k] [zeroVec reqs])).length := by
              by_contra hge
              have heqLen : (reachStep^[k] [zeroVec reqs]).length =
                  (reachStep (reachStep^[k] [zeroVec reqs])).length := by omega
              exact hne (hpref.eq_of_length heqLen).symm
            omega
        have hpadLen := hinc pad le_rfl
        have hbound : (reachStep^[pad] [zeroVec reqs]).length ≤ boxCard reqs :=
          length_nodup_inBox_le reqs hinv.1 hinv.2.2.1
        omega
      rcases hex with ⟨j, hj, heq⟩
      have hconst : ∀ k, reachStep^[j + k] [zeroVec reqs] = reachStep^[j] [zeroVec reqs] := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [show j + (k + 1) = (j + k) + 1 by omega, Function.iterate_succ_apply', ih,
            ← Function.iterate_succ_apply' reachStep j]
          exact heq
      have h1 := hconst (pad - j)
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hj)] at h1
      rw [h1, ← Function.iterate_succ_apply' reachStep j]
      exact heq
    have hzeroMem : zeroVec reqs ∈ reachVectors reqs active pad := by
      have hpref : ∀ k, [zeroVec reqs] <+: reachStep^[k] [zeroVec reqs] := by
        intro k
        induction k with
        | zero => exact List.prefix_refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (reachRound_inv reqs active pad _).1
      exact (hpref pad).subset List.mem_cons_self
    suffices h : ∀ N (w : Fin active.length → ℕ), (∑ j : Fin active.length, w j) = N →
        cappedSumVec reqs active w ∈ reachVectors reqs active pad by
      exact h (∑ j, w j) w rfl
    intro N
    induction N with
    | zero =>
      intro w hw0
      have hwz : w = fun _ => 0 := by
        funext j
        have hle := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      subst hwz
      rwa [← zeroVec_eq_cappedSumVec reqs active]
    | succ N ih =>
      intro w hwS
      have hexPos : ∃ j₀ : Fin active.length, 0 < w j₀ := by
        by_contra hno
        push Not at hno
        have h0 : (∑ j : Fin active.length, w j) = 0 :=
          Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hno j)
        omega
      rcases hexPos with ⟨j₀, hj₀⟩
      let w' := Function.update w j₀ (w j₀ - 1)
      have hw'Sum : (∑ j : Fin active.length, w' j) = N := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)] at hwS ⊢
        have hrest : (∑ j ∈ Finset.univ.erase j₀, w' j) =
            ∑ j ∈ Finset.univ.erase j₀, w j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [hrest]
        dsimp only [w']
        rw [Function.update_self]
        omega
      have hmem' := ih w' hw'Sum
      have hstepMem : mrStep reqs active[j₀.1] (cappedSumVec reqs active w') ∈
          reachVectors reqs active pad := by
        have h1 := mem_reachRound_mrStep reqs active pad hinv.1 hinv.2.2.1 hpad hmem'
          (List.getElem_mem j₀.2)
        simpa [reachVectors, reachStep, hfix] using h1
      have hupd : Function.update w' j₀ (w' j₀ + 1) = w := by
        funext j
        by_cases h : j = j₀
        · subst h; simp only [w', Function.update_self]; omega
        · simp only [w', Function.update_of_ne h]
      rw [mrStep_cappedSumVec, hupd] at hstepMem
      exact hstepMem

end Papers.arxiv_2507_15689
