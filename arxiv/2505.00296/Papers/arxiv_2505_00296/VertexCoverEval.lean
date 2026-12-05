module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ExactUtils
public import Papers.arxiv_2505_00296.PolyTimeD1
public import Papers.arxiv_2505_00296.RadixCounter
public import Papers.arxiv_2505_00296.MinVertexCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Per-Guess Hungarian Evaluator for the Vertex-Cover XP Algorithm (`vc.tex:20-89`)

This module implements the inner matching subroutine of Algorithm 4 (`vc.tex:68-86`):
- `vcRawCost`, `vcRawCosts`, `vcRawAlloc`, `vcEvalGuess`: constructs the weighted bipartite
  matching instance for a guessed `(φ|_S, C)` pair on a vertex cover `S` and invokes
  `hungarianInstBounded`.
- `vcEvalGuess_sound` and `vcEvalGuess_complete`: exact soundness and completeness for both
  **OHAAN** and **OHHAAN**.
- `computableInPolyTime_vcEvalGuess`: polynomial-time computability on a multi-tape TM.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

/-- Big-M sentinel cost strictly exceeding the total cost of any feasible allocation. -/
@[expose] def vcBigCost (n : ℕ) : ℕ := (n + 2) * (n + 2)

/-- Entry `(a, h)` of the Hungarian cost matrix for vertex cover `S` and guess `(hs, cs)`. -/
@[expose] def vcRawCost (raw : GHAInstance.RawGHA) (S hs : List ℕ) (cs : List Bool)
    (a h : ℕ) : ℕ :=
  let n := raw.1.1
  let m := raw.1.2
  let adjB := raw.2.1
  let prefB := raw.2.2
  let big := vcBigCost n
  let inS := (List.range S.length).any fun idx => decide (S.getD idx 0 = a)
  if inS then
    let matchH := (List.range S.length).any fun idx =>
      decide (S.getD idx 0 = a) && decide (hs.getD idx 0 = h)
    if matchH then if prefB.getD (a * m + h) false then 0 else 1 else big
  else
    let forbid := (List.range S.length).any fun idx =>
      cs.getD idx false &&
      adjB.getD (S.getD idx 0 * n + a) false &&
      !prefB.getD (S.getD idx 0 * m + hs.getD idx 0) false &&
      prefB.getD (S.getD idx 0 * m + h) false
    if forbid then big
    else
      let envOut :=
        !prefB.getD (a * m + h) false &&
        (List.range S.length).any fun idx =>
          adjB.getD (a * n + S.getD idx 0) false &&
          prefB.getD (a * m + hs.getD idx 0) false
      (if envOut then n + 1 else 0) + (if prefB.getD (a * m + h) false then 0 else 1)

/-- Flat `m × m` cost matrix passed to `hungarianInstBounded` in Algorithm 4. -/
@[expose] def vcRawCosts (raw : GHAInstance.RawGHA) (S hs : List ℕ) (cs : List Bool) : List ℕ :=
  let n := raw.1.1
  let m := raw.1.2
  (List.range m).flatMap fun a =>
    (List.range m).map fun h =>
      if decide (a < n) then vcRawCost raw S hs cs a h else 0

/-- Candidate allocation returned by `hungarianInstBounded` for guess `(hs, cs)`. -/
@[expose] def vcRawAlloc (raw : GHAInstance.RawGHA) (S hs : List ℕ) (cs : List Bool) : List ℕ :=
  (hungarianInstBounded raw.1.2 (vcBigCost raw.1.1) (vcRawCosts raw S hs cs)).assignment.take
    raw.1.1

/-- Evaluate a single `(hs, cs)` guess on `(raw, S)`. Returns `some ((envy, happy), alloc)`
whenever the Hungarian assignment avoids all `vcBigCost` forbidden pairs, else `none`. -/
@[expose] def vcEvalGuess (raw : GHAInstance.RawGHA) (S hs : List ℕ) (cs : List Bool) :
    Option ((ℕ × ℕ) × List ℕ) :=
  let n := raw.1.1
  let m := raw.1.2
  let alloc := vcRawAlloc raw S hs cs
  let ok := (List.range n).all fun a =>
    decide (vcRawCost raw S hs cs a (min m (alloc.getD a 0)) < vcBigCost n)
  if ok then some ((rawActualEnvy raw alloc, rawActualHappy raw alloc), alloc)
  else none

private theorem vcRawCost_le_big (raw : GHAInstance.RawGHA) (S hs : List ℕ) (cs : List Bool)
    (a h : ℕ) : vcRawCost raw S hs cs a h ≤ vcBigCost raw.1.1 := by
  unfold vcRawCost vcBigCost
  dsimp only
  split_ifs <;> nlinarith

private theorem vcRawCosts_spec (x : GHAInstance) (S hs : List ℕ) (cs : List Bool)
    (u v : Fin x.numHouses) :
    (vcRawCosts x.toRaw S hs cs).getD (u.val * x.numHouses + v.val) 0 =
      if _ : u.val < x.numAgents then vcRawCost x.toRaw S hs cs u.val v.val else 0 := by
  let f : ℕ → List ℕ := fun a =>
    (List.range x.numHouses).map fun hh =>
      if decide (a < x.toRaw.1.1) then vcRawCost x.toRaw S hs cs a hh else 0
  have hdef : vcRawCosts x.toRaw S hs cs = (List.range x.numHouses).flatMap f := rfl
  rw [hdef]
  have hrow : ∀ a ∈ List.range x.numHouses, (f a).length = x.numHouses := fun a _ => by simp [f]
  have hlen_c : ((List.range x.numHouses).flatMap f).length = x.numHouses * x.numHouses := by
    simp [f, List.length_flatMap]
  have hlt : u.val * x.numHouses + v.val < ((List.range x.numHouses).flatMap f).length := by
    rw [hlen_c]
    have : (u.val + 1) * x.numHouses ≤ x.numHouses * x.numHouses :=
      Nat.mul_le_mul_right x.numHouses u.isLt
    nlinarith [v.isLt]
  rw [List.getD_eq_getElem _ _ hlt,
    getElem_flatMap_const_len (l := List.range x.numHouses) (f := f) (k := x.numHouses)
      hrow (i := u.val) (j := v.val) (by simp) v.isLt]
  simp only [f, List.getElem_map, List.getElem_range]
  change (if decide (u.val < x.numAgents) then vcRawCost x.toRaw S hs cs u.val v.val else 0) = _
  by_cases hu : u.val < x.numAgents <;> simp [hu]

/-- Soundness of `vcEvalGuess`: any returned candidate decodes to a valid allocation with exact
envy and happiness. -/
theorem vcEvalGuess_sound (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (S hs : List ℕ) (cs : List Bool) (e h : ℕ) (l : List ℕ)
    (heval : vcEvalGuess x.toRaw S hs cs = some ((e, h), l)) :
    ∃ hl : ValidAllocList x l,
      envy x.graph x.prefs (allocOfList hl) = e ∧
      happiness x.prefs (allocOfList hl) = h := by
  unfold vcEvalGuess at heval
  dsimp only at heval
  split_ifs at heval with hok
  simp only [Option.some.injEq, Prod.mk.injEq] at heval
  obtain ⟨⟨he_eq, hh_eq⟩, hl_eq⟩ := heval
  have hrect := hungarian_rectangular_optimal hnm
    (fun (a : Fin x.numAgents) (hh : Fin x.numHouses) => vcRawCost x.toRaw S hs cs a.val hh.val)
    (vcBigCost x.numAgents) (fun a hh => vcRawCost_le_big x.toRaw S hs cs a.val hh.val)
    (vcRawCosts x.toRaw S hs cs) (vcRawCosts_spec x S hs cs)
  have hval : ValidAllocList x (vcRawAlloc x.toRaw S hs cs) := ⟨hrect.1, hrect.2.1, hrect.2.2.1⟩
  subst hl_eq
  refine ⟨hval, ?_, ?_⟩
  · rw [← he_eq]; exact (rawActualEnvy_eq hval).symm
  · rw [← hh_eq]; exact (rawActualHappy_eq hval).symm

/-- Completeness of `vcEvalGuess`: for any valid vertex cover `S` and any allocation `ψ`, the
guess `(hs, cs)` encoding `(ψ|_S, ¬IsEnvious ψ)` produces a candidate `(e, h)` that is at least
as good as `(envy ψ, happiness ψ)` under **OHAAN** and **OHHAAN**. -/
theorem vcEvalGuess_complete (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (S : List ℕ) (hS : ValidVertexCoverList x S)
    (ψ : Fin x.numAgents → Fin x.numHouses) (hψ : IsAllocation ψ)
    (hs : List ℕ) (cs : List Bool)
    (hhs : ∀ i : Fin S.length,
      hs.getD i.val 0 = (ψ ⟨S[i.val], hS.1 _ (List.getElem_mem i.isLt)⟩).val)
    (hcs : ∀ i : Fin S.length,
      cs.getD i.val false = decide (¬ IsEnvious x.graph x.prefs ψ
        ⟨S[i.val], hS.1 _ (List.getElem_mem i.isLt)⟩)) :
    ∃ e h l, vcEvalGuess x.toRaw S hs cs = some ((e, h), l) ∧
      (e < envy x.graph x.prefs ψ ∨
        (e = envy x.graph x.prefs ψ ∧ happiness x.prefs ψ ≤ h)) := by
  have hS_in_iff : ∀ a : Fin x.numAgents,
      ((List.range S.length).any fun idx => decide (S.getD idx 0 = a.val)) = true ↔ a.val ∈ S := by
    intro a
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨idx, hidx, heq⟩
      rw [List.getD_eq_getElem S 0 hidx] at heq
      exact heq ▸ List.getElem_mem hidx
    · intro hmem
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      exact ⟨idx, hidx, by rw [List.getD_eq_getElem S 0 hidx]; exact heq⟩
  have hcost_inS : ∀ (i : Fin S.length) (hh : Fin x.numHouses),
      let a : Fin x.numAgents := ⟨S[i.val], hS.1 _ (List.getElem_mem i.isLt)⟩
      vcRawCost x.toRaw S hs cs a.val hh.val =
        if hh = ψ a then (if IsHappy x.prefs (fun _ => hh) a then 0 else 1)
        else vcBigCost x.numAgents := by
    intro i hh a
    have hin : ((List.range S.length).any fun idx => decide (S.getD idx 0 = a.val)) = true :=
      (hS_in_iff a).mpr (List.getElem_mem i.isLt)
    have hmatch : ((List.range S.length).any fun idx =>
        decide (S.getD idx 0 = a.val) && decide (hs.getD idx 0 = hh.val)) = true ↔ hh = ψ a := by
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨idx, hidx, hSidx, hhs_idx⟩
        rw [List.getD_eq_getElem S 0 hidx] at hSidx
        have hfin : (⟨idx, hidx⟩ : Fin S.length) = i :=
          List.nodup_iff_injective_getElem.mp hS.2.1 hSidx
        have hidx_eq : idx = i.val := congrArg Fin.val hfin
        subst hidx_eq
        rw [hhs i] at hhs_idx
        exact Fin.ext hhs_idx.symm
      · intro heq
        refine ⟨i.val, i.isLt, ?_, ?_⟩
        · rw [List.getD_eq_getElem S 0 i.isLt]
        · rw [hhs i, heq]
    unfold vcRawCost
    simp only [GHAInstance.toRaw_eq]
    rw [hin]
    simp only [↓reduceIte]
    by_cases hEq : hh = ψ a
    · have hm' := hmatch.mpr hEq
      rw [hm']
      simp only [↓reduceIte, hEq, isHappy_iff, GHAInstance.mem_prefs_iff, ← x.getD_prefBits a (ψ a)]
    · have hm' : ((List.range S.length).any fun idx =>
          decide (S.getD idx 0 = a.val) && decide (hs.getD idx 0 = hh.val)) = false :=
        Bool.eq_false_iff.mpr fun h => hEq (hmatch.mp h)
      rw [hm']
      simp [hEq]
  have hforbid_iff : ∀ (a : Fin x.numAgents) (hh : Fin x.numHouses),
      ((List.range S.length).any fun idx =>
        cs.getD idx false &&
        x.adjBits.getD (S.getD idx 0 * x.numAgents + a.val) false &&
        !x.prefBits.getD (S.getD idx 0 * x.numHouses + hs.getD idx 0) false &&
        x.prefBits.getD (S.getD idx 0 * x.numHouses + hh.val) false) = true ↔
      ∃ s : Fin x.numAgents, s.val ∈ S ∧ ¬ IsEnvious x.graph x.prefs ψ s ∧
        x.graph.Adj s a ∧ ψ s ∉ x.prefs s ∧ hh ∈ x.prefs s := by
    intro a hh
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨idx, hidx, ⟨⟨⟨hcs_t, hadj_t⟩, hnotp⟩, hp⟩⟩
      let s : Fin x.numAgents := ⟨S[idx], hS.1 _ (List.getElem_mem hidx)⟩
      have hSget : S.getD idx 0 = s.val := List.getD_eq_getElem S 0 hidx
      rw [hSget] at hadj_t hnotp hp
      rw [hhs ⟨idx, hidx⟩] at hnotp
      have hcs' : decide (¬ IsEnvious x.graph x.prefs ψ s) = true :=
        (hcs ⟨idx, hidx⟩).symm.trans hcs_t
      have hne : ¬ IsEnvious x.graph x.prefs ψ s := of_decide_eq_true hcs'
      refine ⟨s, List.getElem_mem hidx, hne, ?_, ?_, ?_⟩
      · change x.adj s a = true; rw [← x.getD_adjBits s a]; exact hadj_t
      · intro hmem
        have ht : x.pref s (ψ s) = true := (GHAInstance.mem_prefs_iff x s (ψ s)).mp hmem
        rw [← x.getD_prefBits s (ψ s)] at ht
        exact Bool.false_ne_true (hnotp.symm.trans ht)
      · rw [GHAInstance.mem_prefs_iff, ← x.getD_prefBits s hh]; exact hp
    · rintro ⟨s, hs_mem, hne, hadj, hnotp, hp⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hs_mem
      have hs_eq : (⟨S[idx], hS.1 _ (List.getElem_mem hidx)⟩ : Fin x.numAgents) = s := Fin.ext hget
      refine ⟨idx, hidx, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [hcs ⟨idx, hidx⟩, hs_eq]; exact decide_eq_true hne
      · rw [List.getD_eq_getElem S 0 hidx, hget, x.getD_adjBits s a]; exact hadj
      · rw [List.getD_eq_getElem S 0 hidx, hget, hhs ⟨idx, hidx⟩, hs_eq]
        rw [x.getD_prefBits s (ψ s)]
        exact Bool.eq_false_iff.mpr fun h => hnotp ((GHAInstance.mem_prefs_iff x s (ψ s)).mpr h)
      · rw [List.getD_eq_getElem S 0 hidx, hget, x.getD_prefBits s hh]
        exact (GHAInstance.mem_prefs_iff x s hh).mp hp
  have henvOut_iff : ∀ (a : Fin x.numAgents) (ha_notS : a.val ∉ S) (hh : Fin x.numHouses)
      (φ : Fin x.numAgents → Fin x.numHouses)
      (hagree : ∀ s : Fin x.numAgents, s.val ∈ S → φ s = ψ s) (hφa : φ a = hh),
      (!x.prefBits.getD (a.val * x.numHouses + hh.val) false &&
        (List.range S.length).any fun idx =>
          x.adjBits.getD (a.val * x.numAgents + S.getD idx 0) false &&
          x.prefBits.getD (a.val * x.numHouses + hs.getD idx 0) false) = true ↔
      IsEnvious x.graph x.prefs φ a := by
    intro a ha_notS hh φ hagree hφa
    rw [isEnvious_iff, hφa]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨hnotp, idx, hidx, hadj_t, hp_t⟩
      let s : Fin x.numAgents := ⟨S[idx], hS.1 _ (List.getElem_mem hidx)⟩
      have hSget : S.getD idx 0 = s.val := List.getD_eq_getElem S 0 hidx
      rw [hSget] at hadj_t
      rw [hhs ⟨idx, hidx⟩] at hp_t
      refine ⟨?_, s, ?_, ?_⟩
      · intro hmem
        have ht : x.pref a hh = true := (GHAInstance.mem_prefs_iff x a hh).mp hmem
        rw [← x.getD_prefBits a hh] at ht
        exact Bool.false_ne_true (hnotp.symm.trans ht)
      · change x.adj a s = true; rw [← x.getD_adjBits a s]; exact hadj_t
      · rw [hagree s (List.getElem_mem hidx), GHAInstance.mem_prefs_iff,
          ← x.getD_prefBits a (ψ s)]
        exact hp_t
    · rintro ⟨hnotp, s, hadj, hp⟩
      have hs_mem : s.val ∈ S := (hS.2.2 a s hadj).resolve_left ha_notS
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hs_mem
      have hs_eq : (⟨S[idx], hS.1 _ (List.getElem_mem hidx)⟩ : Fin x.numAgents) = s := Fin.ext hget
      refine ⟨?_, idx, hidx, ?_, ?_⟩
      · rw [x.getD_prefBits a hh]
        exact Bool.eq_false_iff.mpr fun h => hnotp ((GHAInstance.mem_prefs_iff x a hh).mpr h)
      · rw [List.getD_eq_getElem S 0 hidx, hget, x.getD_adjBits a s]; exact hadj
      · rw [hhs ⟨idx, hidx⟩, hs_eq]
        rw [x.getD_prefBits a (ψ s)]
        rw [hagree s hs_mem] at hp
        exact (GHAInstance.mem_prefs_iff x a (ψ s)).mp hp
  have hsum_formula : ∀ (φ : Fin x.numAgents → Fin x.numHouses),
      (∀ s : Fin x.numAgents, s.val ∈ S → φ s = ψ s) →
      (∀ a : Fin x.numAgents, a.val ∉ S →
        ¬ (∃ s : Fin x.numAgents, s.val ∈ S ∧ ¬ IsEnvious x.graph x.prefs ψ s ∧
            x.graph.Adj s a ∧ ψ s ∉ x.prefs s ∧ φ a ∈ x.prefs s)) →
      ∑ a : Fin x.numAgents, vcRawCost x.toRaw S hs cs a.val (φ a).val =
        (Finset.univ.filter fun a : Fin x.numAgents =>
          a.val ∉ S ∧ IsEnvious x.graph x.prefs φ a).card * (x.numAgents + 1) +
        (x.numAgents - happiness x.prefs φ) := by
    intro φ hagree hnoforb
    have hterm : ∀ a : Fin x.numAgents, vcRawCost x.toRaw S hs cs a.val (φ a).val =
        (if a.val ∉ S ∧ IsEnvious x.graph x.prefs φ a then x.numAgents + 1 else 0) +
        (if ¬ IsHappy x.prefs φ a then 1 else 0) := by
      intro a
      by_cases haS : a.val ∈ S
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem haS
        have ha_eq : (⟨S[idx], hS.1 _ (List.getElem_mem hidx)⟩ : Fin x.numAgents) = a :=
          Fin.ext hget
        have hc := hcost_inS ⟨idx, hidx⟩ (φ a)
        dsimp only at hc
        rw [ha_eq, hget] at hc
        rw [hc]
        simp only [hagree a haS, haS, not_true_eq_false, false_and, ↓reduceIte, zero_add]
        by_cases hh : IsHappy x.prefs φ a
        · have hh' : IsHappy x.prefs (fun _ => ψ a) a := by
            rw [isHappy_iff] at hh ⊢; rwa [← hagree a haS]
          simp [hh, hh']
        · have hh' : ¬ IsHappy x.prefs (fun _ => ψ a) a := by
            rw [isHappy_iff] at hh ⊢; rwa [← hagree a haS]
          simp [hh, hh']
      · have hin : ((List.range S.length).any fun idx => decide (S.getD idx 0 = a.val)) = false :=
          Bool.eq_false_iff.mpr fun h => haS ((hS_in_iff a).mp h)
        have hf : ((List.range S.length).any fun idx =>
            cs.getD idx false &&
            x.adjBits.getD (S.getD idx 0 * x.numAgents + a.val) false &&
            !x.prefBits.getD (S.getD idx 0 * x.numHouses + hs.getD idx 0) false &&
            x.prefBits.getD (S.getD idx 0 * x.numHouses + (φ a).val) false) = false :=
          Bool.eq_false_iff.mpr fun h => hnoforb a haS ((hforbid_iff a (φ a)).mp h)
        unfold vcRawCost
        simp only [GHAInstance.toRaw_eq, hin, hf, Bool.false_eq_true, ↓reduceIte]
        have he := henvOut_iff a haS (φ a) φ hagree rfl
        have h1 : (if (!x.prefBits.getD (a.val * x.numHouses + (φ a).val) false &&
            (List.range S.length).any fun idx =>
              x.adjBits.getD (a.val * x.numAgents + S.getD idx 0) false &&
              x.prefBits.getD (a.val * x.numHouses + hs.getD idx 0) false) = true then
              x.numAgents + 1 else 0) =
            (if a.val ∉ S ∧ IsEnvious x.graph x.prefs φ a then x.numAgents + 1 else 0) := by
          by_cases henv : IsEnvious x.graph x.prefs φ a
          · rw [he.mpr henv]; simp [haS, henv]
          · have hbf : (!x.prefBits.getD (a.val * x.numHouses + (φ a).val) false &&
                (List.range S.length).any fun idx =>
                  x.adjBits.getD (a.val * x.numAgents + S.getD idx 0) false &&
                  x.prefBits.getD (a.val * x.numHouses + hs.getD idx 0) false) = false :=
              Bool.eq_false_iff.mpr fun h => henv (he.mp h)
            rw [hbf]; simp [henv]
        have h2 : (if x.prefBits.getD (a.val * x.numHouses + (φ a).val) false = true
              then 0 else 1) =
            (if ¬ IsHappy x.prefs φ a then 1 else 0) := by
          rw [x.getD_prefBits a (φ a)]
          by_cases hh : IsHappy x.prefs φ a
          · have ht : x.pref a (φ a) = true := (GHAInstance.mem_prefs_iff x a (φ a)).mp hh
            simp [hh, ht]
          · have hf' : x.pref a (φ a) = false :=
              Bool.eq_false_iff.mpr fun h => hh ((GHAInstance.mem_prefs_iff x a (φ a)).mpr h)
            simp [hh, hf']
        exact congrArg₂ (· + ·) h1 h2
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun a : Fin x.numAgents => IsHappy x.prefs φ a)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      rw [happiness_eq_card]
      omega
  have hψ_noforb : ∀ a : Fin x.numAgents, a.val ∉ S →
      ¬ (∃ s : Fin x.numAgents, s.val ∈ S ∧ ¬ IsEnvious x.graph x.prefs ψ s ∧
          x.graph.Adj s a ∧ ψ s ∉ x.prefs s ∧ ψ a ∈ x.prefs s) := by
    rintro a _ ⟨s, _, hne, hadj, hnotp, hp⟩
    exact hne ((isEnvious_iff x.graph x.prefs ψ s).mpr ⟨hnotp, a, hadj, hp⟩)
  have hsum_ψ := hsum_formula ψ (fun _ _ => rfl) hψ_noforb
  have hsum_ψ_lt :
      ∑ a : Fin x.numAgents, vcRawCost x.toRaw S hs cs a.val (ψ a).val < vcBigCost x.numAgents := by
    rw [hsum_ψ]
    have hc1 : (Finset.univ.filter fun a : Fin x.numAgents =>
        a.val ∉ S ∧ IsEnvious x.graph x.prefs ψ a).card ≤ x.numAgents :=
      (Finset.card_filter_le ..).trans_eq (Fintype.card_fin x.numAgents)
    have hsub_le : x.numAgents - happiness x.prefs ψ ≤ x.numAgents := Nat.sub_le _ _
    have hmul : (Finset.univ.filter fun a : Fin x.numAgents =>
        a.val ∉ S ∧ IsEnvious x.graph x.prefs ψ a).card * (x.numAgents + 1) ≤
        x.numAgents * (x.numAgents + 1) := Nat.mul_le_mul_right _ hc1
    unfold vcBigCost
    nlinarith [hmul, hsub_le]
  have hrect := hungarian_rectangular_optimal hnm
    (fun (a : Fin x.numAgents) (hh : Fin x.numHouses) => vcRawCost x.toRaw S hs cs a.val hh.val)
    (vcBigCost x.numAgents) (fun a hh => vcRawCost_le_big x.toRaw S hs cs a.val hh.val)
    (vcRawCosts x.toRaw S hs cs) (vcRawCosts_spec x S hs cs)
  set alloc := vcRawAlloc x.toRaw S hs cs
  have hval_alloc : ValidAllocList x alloc := ⟨hrect.1, hrect.2.1, hrect.2.2.1⟩
  set φ := allocOfList hval_alloc
  have hsum_le : ∑ a : Fin x.numAgents, vcRawCost x.toRaw S hs cs a.val (φ a).val ≤
      ∑ a : Fin x.numAgents, vcRawCost x.toRaw S hs cs a.val (ψ a).val :=
    (hrect.2.2.2 hval_alloc).2 ψ hψ
  have hsum_φ_lt :
      ∑ a : Fin x.numAgents, vcRawCost x.toRaw S hs cs a.val (φ a).val < vcBigCost x.numAgents :=
    lt_of_le_of_lt hsum_le hsum_ψ_lt
  have hcost_φ_lt :
      ∀ a : Fin x.numAgents, vcRawCost x.toRaw S hs cs a.val (φ a).val < vcBigCost x.numAgents := by
    intro a
    have hle : vcRawCost x.toRaw S hs cs a.val (φ a).val ≤
        ∑ b : Fin x.numAgents, vcRawCost x.toRaw S hs cs b.val (φ b).val :=
      Finset.single_le_sum
        (f := fun b : Fin x.numAgents => vcRawCost x.toRaw S hs cs b.val (φ b).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    exact lt_of_le_of_lt hle hsum_φ_lt
  have hok : ((List.range x.numAgents).all fun a =>
      decide (vcRawCost x.toRaw S hs cs a (min x.numHouses (alloc.getD a 0)) <
        vcBigCost x.numAgents)) = true := by
    rw [List.all_eq_true]
    intro a ha
    have ha_lt : a < x.numAgents := List.mem_range.mp ha
    have hlt_len : a < alloc.length := hval_alloc.1.symm ▸ ha_lt
    rw [List.getD_eq_getElem alloc 0 hlt_len, decide_eq_true_eq]
    have hmin : min x.numHouses (alloc[a]'hlt_len) = (φ ⟨a, ha_lt⟩).val :=
      Nat.min_eq_right (Nat.le_of_lt (hval_alloc.2.1 a hlt_len))
    rw [hmin]
    exact hcost_φ_lt ⟨a, ha_lt⟩
  have heval_eq : vcEvalGuess x.toRaw S hs cs =
      some ((envy x.graph x.prefs φ, happiness x.prefs φ), alloc) := by
    unfold vcEvalGuess
    change (if ((List.range x.numAgents).all fun a =>
      decide (vcRawCost x.toRaw S hs cs a (min x.numHouses (alloc.getD a 0)) <
        vcBigCost x.numAgents)) = true then
      some ((rawActualEnvy x.toRaw alloc, rawActualHappy x.toRaw alloc), alloc) else none) = _
    rw [hok]
    simp only [↓reduceIte, rawActualEnvy_eq hval_alloc, rawActualHappy_eq hval_alloc]
    rfl
  have hφ_agree : ∀ s : Fin x.numAgents, s.val ∈ S → φ s = ψ s := by
    intro s hs_mem
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hs_mem
    have hs_eq : (⟨S[idx], hS.1 _ (List.getElem_mem hidx)⟩ : Fin x.numAgents) = s := Fin.ext hget
    have hc := hcost_inS ⟨idx, hidx⟩ (φ s)
    dsimp only at hc
    rw [hs_eq, hget] at hc
    have hlt := hcost_φ_lt s
    rw [hc] at hlt
    by_contra hne
    simp only [hne, ↓reduceIte] at hlt
    exact lt_irrefl _ hlt
  have hφ_noforb : ∀ a : Fin x.numAgents, a.val ∉ S →
      ¬ (∃ s : Fin x.numAgents, s.val ∈ S ∧ ¬ IsEnvious x.graph x.prefs ψ s ∧
          x.graph.Adj s a ∧ ψ s ∉ x.prefs s ∧ φ a ∈ x.prefs s) := by
    intro a haS hex
    have hin : ((List.range S.length).any fun idx => decide (S.getD idx 0 = a.val)) = false :=
      Bool.eq_false_iff.mpr fun h => haS ((hS_in_iff a).mp h)
    have hf := (hforbid_iff a (φ a)).mpr hex
    have hlt := hcost_φ_lt a
    unfold vcRawCost at hlt
    simp only [GHAInstance.toRaw_eq, hin, hf, Bool.false_eq_true, ↓reduceIte] at hlt
    exact lt_irrefl _ hlt
  have henvyS_le :
      (Finset.univ.filter fun a : Fin x.numAgents =>
        a.val ∈ S ∧ IsEnvious x.graph x.prefs φ a).card ≤
      (Finset.univ.filter fun a : Fin x.numAgents =>
        a.val ∈ S ∧ IsEnvious x.graph x.prefs ψ a).card := by
    refine Finset.card_le_card fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨hs.1, ?_⟩
    by_contra hne
    rw [isEnvious_iff] at hs
    obtain ⟨hnotp, a', hadj, hp⟩ := hs.2
    rw [hφ_agree s hs.1] at hnotp
    by_cases ha'S : a'.val ∈ S
    · rw [hφ_agree a' ha'S] at hp
      exact hne ((isEnvious_iff x.graph x.prefs ψ s).mpr ⟨hnotp, a', hadj, hp⟩)
    · exact hφ_noforb a' ha'S ⟨s, hs.1, hne, hadj, hnotp, hp⟩
  have hsum_φ := hsum_formula φ hφ_agree hφ_noforb
  rw [hsum_φ, hsum_ψ] at hsum_le
  set eOutφ := (Finset.univ.filter fun a : Fin x.numAgents =>
    a.val ∉ S ∧ IsEnvious x.graph x.prefs φ a).card
  set eOutψ := (Finset.univ.filter fun a : Fin x.numAgents =>
    a.val ∉ S ∧ IsEnvious x.graph x.prefs ψ a).card
  have hsplit_envy : ∀ χ : Fin x.numAgents → Fin x.numHouses,
      envy x.graph x.prefs χ =
        (Finset.univ.filter fun a : Fin x.numAgents =>
          a.val ∈ S ∧ IsEnvious x.graph x.prefs χ a).card +
        (Finset.univ.filter fun a : Fin x.numAgents =>
          a.val ∉ S ∧ IsEnvious x.graph x.prefs χ a).card := by
    intro χ
    rw [envy_eq_card]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      exact ha2.1 ha1.1
  have heOut_le : eOutφ ≤ eOutψ := by
    by_contra hgt
    have hge : eOutψ + 1 ≤ eOutφ := by omega
    have hmul : (eOutψ + 1) * (x.numAgents + 1) ≤ eOutφ * (x.numAgents + 1) :=
      Nat.mul_le_mul_right (x.numAgents + 1) hge
    have hmul' : eOutψ * (x.numAgents + 1) + (x.numAgents + 1) ≤ eOutφ * (x.numAgents + 1) := by
      simpa [Nat.add_mul] using hmul
    have hnh : x.numAgents - happiness x.prefs ψ ≤ x.numAgents := Nat.sub_le _ _
    omega
  have henvy_le : envy x.graph x.prefs φ ≤ envy x.graph x.prefs ψ := by
    rw [hsplit_envy φ, hsplit_envy ψ]; omega
  refine ⟨envy x.graph x.prefs φ, happiness x.prefs φ, alloc, heval_eq, ?_⟩
  rcases lt_or_eq_of_le henvy_le with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have heOut_eq : eOutφ = eOutψ := by
      rw [hsplit_envy φ, hsplit_envy ψ] at heq; omega
    have hh_le_n : happiness x.prefs φ ≤ x.numAgents :=
      (happiness_le_card x.prefs φ).trans_eq (Fintype.card_fin x.numAgents)
    have hh_ψ_le_n : happiness x.prefs ψ ≤ x.numAgents :=
      (happiness_le_card x.prefs ψ).trans_eq (Fintype.card_fin x.numAgents)
    rw [heOut_eq] at hsum_le
    omega

/-! ## Polynomial-Time Computability of `vcEvalGuess` -/

theorem computableInPolyTime_vcRawCost :
    ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool)) × (ℕ × ℕ) =>
        vcRawCost q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair (encPair GHAInstance.encRawGHA (encList encUnary))
        (encPair (encList encUnary) encBits)) (encPair encUnary encUnary))
      encUnary := by
  let encPairC := encPair (encList encUnary) encBits
  let encRS := encPair GHAInstance.encRawGHA (encList encUnary)
  let encG := encPair encRS encPairC
  let encAH := encPair encUnary encUnary
  let encQ := encPair encG encAH
  have hq_g := ComputableInPolyTime.fst encG encAH
  have hq_ah := ComputableInPolyTime.snd encG encAH
  have hq_rs := (ComputableInPolyTime.fst encRS encPairC).comp hq_g
  have hq_p := (ComputableInPolyTime.snd encRS encPairC).comp hq_g
  have hq_raw := (ComputableInPolyTime.fst GHAInstance.encRawGHA (encList encUnary)).comp hq_rs
  have hq_S := (ComputableInPolyTime.snd GHAInstance.encRawGHA (encList encUnary)).comp hq_rs
  have hq_hs := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hq_p
  have hq_cs := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hq_p
  have hq_a := (ComputableInPolyTime.fst encUnary encUnary).comp hq_ah
  have hq_h := (ComputableInPolyTime.snd encUnary encUnary).comp hq_ah
  have hq_n : ComputableInPolyTime (fun q : ((GHAInstance.RawGHA × List ℕ) ×
      (List ℕ × List Bool)) × (ℕ × ℕ) => q.1.1.1.1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hq_raw
  have hq_m : ComputableInPolyTime (fun q : ((GHAInstance.RawGHA × List ℕ) ×
      (List ℕ × List Bool)) × (ℕ × ℕ) => q.1.1.1.1.2) encQ encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hq_raw
  have hq_adj : ComputableInPolyTime (fun q : ((GHAInstance.RawGHA × List ℕ) ×
      (List ℕ × List Bool)) × (ℕ × ℕ) => q.1.1.1.2.1) encQ encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hq_raw
  have hq_pref : ComputableInPolyTime (fun q : ((GHAInstance.RawGHA × List ℕ) ×
      (List ℕ × List Bool)) × (ℕ × ℕ) => q.1.1.1.2.2) encQ encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))).comp hq_raw
  have hq_n1 := ComputableInPolyTime.unary_add.comp (hq_n.prod (ComputableInPolyTime.const 1))
  have hq_n2 := ComputableInPolyTime.unary_add.comp (hq_n.prod (ComputableInPolyTime.const 2))
  have hq_big := ComputableInPolyTime.unary_mul.comp (hq_n2.prod hq_n2)
  have hq_Srng := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encUnary).comp hq_S)
  have hq_pah := ComputableInPolyTime.bitsGetDWithInput hq_pref
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hq_a.prod hq_m)).prod hq_h)) false
  have hinS : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool)) × (ℕ × ℕ) =>
        (List.range q.1.1.2.length).any fun idx => decide (q.1.1.2.getD idx 0 = q.2.1))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hq_Srng ?_
    have hw_q := ComputableInPolyTime.fst encQ encUnary
    have hw_idx := ComputableInPolyTime.snd encQ encUnary
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.listGetDWithInput (hq_S.comp hw_q) hw_idx 0) (hq_a.comp hw_q)
  have hmatchH : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool)) × (ℕ × ℕ) =>
        (List.range q.1.1.2.length).any fun idx =>
          decide (q.1.1.2.getD idx 0 = q.2.1) && decide (q.1.2.1.getD idx 0 = q.2.2))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hq_Srng ?_
    have hw_q := ComputableInPolyTime.fst encQ encUnary
    have hw_idx := ComputableInPolyTime.snd encQ encUnary
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.listGetDWithInput (hq_S.comp hw_q) hw_idx 0) (hq_a.comp hw_q))
      (ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.listGetDWithInput (hq_hs.comp hw_q) hw_idx 0) (hq_h.comp hw_q))
  have hforbid : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool)) × (ℕ × ℕ) =>
        (List.range q.1.1.2.length).any fun idx =>
          q.1.2.2.getD idx false &&
          q.1.1.1.2.1.getD (q.1.1.2.getD idx 0 * q.1.1.1.1.1 + q.2.1) false &&
          !q.1.1.1.2.2.getD (q.1.1.2.getD idx 0 * q.1.1.1.1.2 + q.1.2.1.getD idx 0) false &&
          q.1.1.1.2.2.getD (q.1.1.2.getD idx 0 * q.1.1.1.1.2 + q.2.2) false)
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hq_Srng ?_
    have hw_q := ComputableInPolyTime.fst encQ encUnary
    have hw_idx := ComputableInPolyTime.snd encQ encUnary
    have hw_s := ComputableInPolyTime.listGetDWithInput (hq_S.comp hw_q) hw_idx 0
    have hw_hsi := ComputableInPolyTime.listGetDWithInput (hq_hs.comp hw_q) hw_idx 0
    have hw_csi := ComputableInPolyTime.bitsGetDWithInput (hq_cs.comp hw_q) hw_idx false
    have hw_adj := ComputableInPolyTime.bitsGetDWithInput (hq_adj.comp hw_q)
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hw_s.prod (hq_n.comp hw_q))).prod (hq_a.comp hw_q)))
      false
    have hw_sm := ComputableInPolyTime.unary_mul.comp (hw_s.prod (hq_m.comp hw_q))
    have hw_p1 := ComputableInPolyTime.bitsGetDWithInput (hq_pref.comp hw_q)
      (ComputableInPolyTime.unary_add.comp (hw_sm.prod hw_hsi)) false
    have hw_p2 := ComputableInPolyTime.bitsGetDWithInput (hq_pref.comp hw_q)
      (ComputableInPolyTime.unary_add.comp (hw_sm.prod (hq_h.comp hw_q))) false
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hw_csi hw_adj)
        (ComputableInPolyTime.bool_not.comp hw_p1))
      hw_p2
  have henvOut_any : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool)) × (ℕ × ℕ) =>
        (List.range q.1.1.2.length).any fun idx =>
          q.1.1.1.2.1.getD (q.2.1 * q.1.1.1.1.1 + q.1.1.2.getD idx 0) false &&
          q.1.1.1.2.2.getD (q.2.1 * q.1.1.1.1.2 + q.1.2.1.getD idx 0) false)
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hq_Srng ?_
    have hw_q := ComputableInPolyTime.fst encQ encUnary
    have hw_idx := ComputableInPolyTime.snd encQ encUnary
    have hw_s := ComputableInPolyTime.listGetDWithInput (hq_S.comp hw_q) hw_idx 0
    have hw_hsi := ComputableInPolyTime.listGetDWithInput (hq_hs.comp hw_q) hw_idx 0
    have hw_adj := ComputableInPolyTime.bitsGetDWithInput (hq_adj.comp hw_q)
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((hq_a.comp hw_q).prod (hq_n.comp hw_q))).prod hw_s))
      false
    have hw_p := ComputableInPolyTime.bitsGetDWithInput (hq_pref.comp hw_q)
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((hq_a.comp hw_q).prod (hq_m.comp hw_q))).prod
          hw_hsi))
      false
    exact ComputableInPolyTime.bool_and' hw_adj hw_p
  have henvOut := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hq_pah)
    henvOut_any
  have hunh : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool)) × (ℕ × ℕ) =>
        if q.1.1.1.2.2.getD (q.2.1 * q.1.1.1.1.2 + q.2.2) false then 0 else 1)
      encQ encUnary :=
    hq_pah.ite (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)
  have hbranch1 := hmatchH.ite hunh hq_big
  have hbranch2 := hforbid.ite hq_big
    (ComputableInPolyTime.unary_add.comp
      ((henvOut.ite hq_n1 (ComputableInPolyTime.const 0)).prod hunh))
  unfold vcRawCost vcBigCost
  exact hinS.ite hbranch1 hbranch2

theorem computableInPolyTime_vcEvalGuess :
    ComputableInPolyTime
      (fun g : (GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool) =>
        vcEvalGuess g.1.1 g.1.2 g.2.1 g.2.2)
      (encPair (encPair GHAInstance.encRawGHA (encList encUnary))
        (encPair (encList encUnary) encBits))
      (encOption (encPair (encPair encUnary encUnary) (encList encNat))) := by
  let encPairC := encPair (encList encUnary) encBits
  let encRS := encPair GHAInstance.encRawGHA (encList encUnary)
  let encG := encPair encRS encPairC
  have hg_rs := ComputableInPolyTime.fst encRS encPairC
  have hg_raw := (ComputableInPolyTime.fst GHAInstance.encRawGHA (encList encUnary)).comp hg_rs
  have hg_n : ComputableInPolyTime (fun g : (GHAInstance.RawGHA × List ℕ) ×
      (List ℕ × List Bool) => g.1.1.1.1) encG encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hg_raw
  have hg_m : ComputableInPolyTime (fun g : (GHAInstance.RawGHA × List ℕ) ×
      (List ℕ × List Bool) => g.1.1.1.2) encG encUnary :=
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))).comp hg_raw
  have hg_nrng := ComputableInPolyTime.range.comp hg_n
  have hg_mrng := ComputableInPolyTime.range.comp hg_m
  have hg_n2 := ComputableInPolyTime.unary_add.comp (hg_n.prod (ComputableInPolyTime.const 2))
  have hg_big : ComputableInPolyTime
      (fun g : (GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool) => vcBigCost g.1.1.1.1)
      encG encUnary :=
    ComputableInPolyTime.unary_mul.comp (hg_n2.prod hg_n2)
  have hcosts : ComputableInPolyTime
      (fun g : (GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool) =>
        vcRawCosts g.1.1 g.1.2 g.2.1 g.2.2)
      encG (encList encNat) := by
    unfold vcRawCosts
    refine ComputableInPolyTime.flatMapWithInput hg_mrng ?_
    let encGA := encPair encG encUnary
    refine ComputableInPolyTime.mapWithInput
      (hg_mrng.comp (ComputableInPolyTime.fst encG encUnary)) ?_
    have hw_g := (ComputableInPolyTime.fst encG encUnary).comp
      (ComputableInPolyTime.fst encGA encUnary)
    have hw_a := (ComputableInPolyTime.snd encG encUnary).comp
      (ComputableInPolyTime.fst encGA encUnary)
    have hw_h := ComputableInPolyTime.snd encGA encUnary
    have hw_c := computableInPolyTime_vcRawCost.comp (hw_g.prod (hw_a.prod hw_h))
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.unary_lt.comp (hw_a.prod (hg_n.comp hw_g))).ite
        hw_c (ComputableInPolyTime.const 0))
  have halloc : ComputableInPolyTime
      (fun g : (GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool) =>
        vcRawAlloc g.1.1 g.1.2 g.2.1 g.2.2)
      encG (encList encNat) := by
    unfold vcRawAlloc
    have hass := computableInPolyTime_hungarianAssignment.comp ((hg_m.prod hg_big).prod hcosts)
    exact ComputableInPolyTime.listTakeWithInput hass hg_n
  have hok : ComputableInPolyTime
      (fun g : (GHAInstance.RawGHA × List ℕ) × (List ℕ × List Bool) =>
        (List.range g.1.1.1.1).all fun a =>
          decide (vcRawCost g.1.1 g.1.2 g.2.1 g.2.2 a
            (min g.1.1.1.2 ((vcRawAlloc g.1.1 g.1.2 g.2.1 g.2.2).getD a 0)) <
              vcBigCost g.1.1.1.1))
      encG encBool := by
    refine ComputableInPolyTime.allWithInput hg_nrng ?_
    have hz_g := ComputableInPolyTime.fst encG encUnary
    have hz_a := ComputableInPolyTime.snd encG encUnary
    have hh_bin := ComputableInPolyTime.listGetDWithInput (halloc.comp hz_g) hz_a 0
    have hh_un := ComputableInPolyTime.binary_min_unary.comp ((hg_m.comp hz_g).prod hh_bin)
    have hc := computableInPolyTime_vcRawCost.comp (hz_g.prod (hz_a.prod hh_un))
    exact ComputableInPolyTime.unary_lt.comp (hc.prod (hg_big.comp hz_g))
  have henv := computableInPolyTime_rawActualEnvy.comp (hg_raw.prod halloc)
  have hhap := computableInPolyTime_rawActualHappy.comp (hg_raw.prod halloc)
  unfold vcEvalGuess
  exact hok.ite
    ((ComputableInPolyTime.optionSome (encPair (encPair encUnary encUnary) (encList encNat))).comp
      ((henv.prod hhap).prod halloc))
    (ComputableInPolyTime.const none)

end Papers.arxiv_2505_00296
