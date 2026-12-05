module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15698.PLCPMove
import Mathlib.Tactic.Linarith

/-!
# The `OptBWTRL` Compressed String Index

Formalization of Section 3.1.2 of `arXiv:2505.15698` (`main.tex:246-256`):
the `OptBWTRL` data structure extending Nishimoto–Tabei's `OptBWTR` with `F(I_{φ, PLCP})`,
`F(I_{φ⁻¹, PLCP})`, `O(k)`-time `ND`/`PD` next/previous different-character arrays, and suffix-array
sample/interval pointers (`SA⁺`, `SA⁻`, `SA⁺_{index}`, `SA⁺_φ`, `SA⁻_{index}`, `SA⁻_φ`), together
with its `O(r)` word-space guarantee and run-boundary interval lemmas used in Section 3.2.

## Main definitions

* `Papers.arxiv_2505_15698.buildND`, `Papers.arxiv_2505_15698.buildPD`: `O(k)`-time
  constructions of the `ND` and `PD` arrays (`main.tex:247, 251`).
* `Papers.arxiv_2505_15698.OptBWTRL`: the complete `OptBWTRL` compressed index structure.
* `Papers.arxiv_2505_15698.buildOptBWTRL`: constructive builder for any sentinel-terminated text.
* `Papers.arxiv_2505_15698.prevInterval`: `O(1)` update of a containing interval when
  decrementing a positive position `sa ↦ sa - 1`.

## Main results

* `Papers.arxiv_2505_15698.isValidND_buildND` and `isValidPD_buildPD`: correctness of `ND`/`PD`.
* `Papers.arxiv_2505_15698.OptBWTRL.wordSpace_le`: `OptBWTRL` uses at most `40 * r` words.
* `Papers.arxiv_2505_15698.OptBWTRL.phiDS_p_saPlusPhi_eq` and `phiInvDS_p_saMinusIdx_eq`:
  exact run-boundary alignment proving `v' = SA⁺_φ[î] - 1` and `y' = SA⁻_{index}[k̂] - 1`
  (`main.tex:268-272`).
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

section OptBWTRLBuild

variable {α : Type*} [LinearOrder α]

/-- Linear-time (`O(k)`) right-to-left construction of the `ND` array (`main.tex:247, 251`):
`ND[i] = min { j > i | lFirst[j] ≠ lFirst[i] }`, or `k` if no such `j` exists. -/
def buildNDList {k : ℕ} (lFirst : Fin k → α) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | m + 1, nextDiff, acc =>
    if hm : m < k then
      let nd_m :=
        if h1 : m + 1 < k then
          if lFirst ⟨m, hm⟩ = lFirst ⟨m + 1, h1⟩ then nextDiff else m + 1
        else k
      buildNDList lFirst m nd_m (nd_m :: acc)
    else buildNDList lFirst m nextDiff acc

/-- `ND[i]` (`0`-based): smallest index `j > i` with `lFirst j ≠ lFirst i`, or `k` if none. -/
def buildND {k : ℕ} (lFirst : Fin k → α) (i : Fin k) : ℕ :=
  (buildNDList lFirst k k [])[i.1]!

/-- Linear-time (`O(k)`) left-to-right construction of the `PD` array (`main.tex:247, 251`):
`PD[i] = max { j < i | lFirst[j] ≠ lFirst[i] }`, or `none` if no such `j` exists. -/
def buildPDList {k : ℕ} (lFirst : Fin k → α) (m : ℕ) (prevDiff : Option (Fin k))
    (acc : List (Option (Fin k))) : List (Option (Fin k)) :=
  if hm : m < k then
    let pd_m : Option (Fin k) :=
      if h0 : 0 < m then
        if lFirst ⟨m, hm⟩ = lFirst ⟨m - 1, by omega⟩ then prevDiff
        else some ⟨m - 1, by omega⟩
      else none
    buildPDList lFirst (m + 1) pd_m (pd_m :: acc)
  else acc.reverse
termination_by k - m

/-- `PD[i]` (`0`-based): largest index `j < i` with `lFirst j ≠ lFirst i`, or `none` if none. -/
def buildPD {k : ℕ} (lFirst : Fin k → α) (i : Fin k) : Option (Fin k) :=
  ((buildPDList lFirst 0 none [])[i.1]?).join

/-- Specification of `ND[i]`: `i < nd i ≤ k`, every `j ∈ [i, nd i)` has `lFirst j = lFirst i`,
and if `nd i < k` then `lFirst (nd i) ≠ lFirst i`. -/
def IsValidND {k : ℕ} (lFirst : Fin k → α) (nd : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, i.1 < nd i ∧ nd i ≤ k ∧
    (∀ j : Fin k, i.1 ≤ j.1 → j.1 < nd i → lFirst j = lFirst i) ∧
    ∀ h : nd i < k, lFirst ⟨nd i, h⟩ ≠ lFirst i

/-- Specification of `PD[i]`: either `pd i = none` and every `j ≤ i` has `lFirst j = lFirst i`,
or `pd i = some p` with `p < i`, `lFirst p ≠ lFirst i`, and every `j ∈ (p, i]` has
`lFirst j = lFirst i`. -/
def IsValidPD {k : ℕ} (lFirst : Fin k → α) (pd : Fin k → Option (Fin k)) : Prop :=
  ∀ i : Fin k, match pd i with
    | none => ∀ j : Fin k, j.1 ≤ i.1 → lFirst j = lFirst i
    | some p => p.1 < i.1 ∧ lFirst p ≠ lFirst i ∧
        ∀ j : Fin k, p.1 < j.1 → j.1 ≤ i.1 → lFirst j = lFirst i

omit [LinearOrder α] in
theorem isValidND_iff {k : ℕ} (lFirst : Fin k → α) (nd : Fin k → ℕ) :
    IsValidND lFirst nd ↔
      ∀ i : Fin k, i.1 < nd i ∧ nd i ≤ k ∧
        (∀ j : Fin k, i.1 ≤ j.1 → j.1 < nd i → lFirst j = lFirst i) ∧
        ∀ h : nd i < k, lFirst ⟨nd i, h⟩ ≠ lFirst i := Iff.rfl

omit [LinearOrder α] in
theorem isValidPD_iff {k : ℕ} (lFirst : Fin k → α) (pd : Fin k → Option (Fin k)) :
    IsValidPD lFirst pd ↔
      ∀ i : Fin k, match pd i with
        | none => ∀ j : Fin k, j.1 ≤ i.1 → lFirst j = lFirst i
        | some p => p.1 < i.1 ∧ lFirst p ≠ lFirst i ∧
            ∀ j : Fin k, p.1 < j.1 → j.1 ≤ i.1 → lFirst j = lFirst i := Iff.rfl

private theorem buildNDList_spec {k : ℕ} (lFirst : Fin k → α) :
    ∀ (m : ℕ) (hm : m ≤ k) (nextDiff : ℕ) (acc : List ℕ) (hlen : acc.length = k - m),
      (∀ t (ht : t < acc.length),
        let i : Fin k := ⟨m + t, by omega⟩
        i.1 < acc[t] ∧ acc[t] ≤ k ∧
          (∀ j : Fin k, i.1 ≤ j.1 → j.1 < acc[t] → lFirst j = lFirst i) ∧
          ∀ h : acc[t] < k, lFirst ⟨acc[t], h⟩ ≠ lFirst i) →
      (∀ (hm' : m < k),
        m < nextDiff ∧ nextDiff ≤ k ∧
          (∀ j : Fin k, m ≤ j.1 → j.1 < nextDiff → lFirst j = lFirst ⟨m, hm'⟩) ∧
          ∀ h : nextDiff < k, lFirst ⟨nextDiff, h⟩ ≠ lFirst ⟨m, hm'⟩) →
      (buildNDList lFirst m nextDiff acc).length = k ∧
        ∀ i : Fin k,
          let v := (buildNDList lFirst m nextDiff acc)[i.1]!
          i.1 < v ∧ v ≤ k ∧
            (∀ j : Fin k, i.1 ≤ j.1 → j.1 < v → lFirst j = lFirst i) ∧
            ∀ h : v < k, lFirst ⟨v, h⟩ ≠ lFirst i := by
  intro m
  induction m with
  | zero =>
    intro _ _ acc hlen hacc _
    rw [buildNDList]
    refine ⟨by omega, fun i => ?_⟩
    have hi : i.1 < acc.length := by omega
    rw [getElem!_pos acc i.1 hi]
    simpa [Nat.zero_add, Fin.eta] using hacc i.1 hi
  | succ m ih =>
    intro hm nextDiff acc hlen hacc hnd_m
    rw [buildNDList]
    have hm_lt : m < k := by omega
    simp only [hm_lt, ↓reduceDIte]
    set nd_m :=
      if h1 : m + 1 < k then
        if lFirst ⟨m, hm_lt⟩ = lFirst ⟨m + 1, h1⟩ then nextDiff else m + 1
      else k
    have hnd_prop : m < nd_m ∧ nd_m ≤ k ∧
        (∀ j : Fin k, m ≤ j.1 → j.1 < nd_m → lFirst j = lFirst ⟨m, hm_lt⟩) ∧
        ∀ h : nd_m < k, lFirst ⟨nd_m, h⟩ ≠ lFirst ⟨m, hm_lt⟩ := by
      simp only [nd_m]
      by_cases h1 : m + 1 < k
      · simp only [h1, ↓reduceDIte]
        obtain ⟨hn1, hn2, hn3, hn4⟩ := hnd_m h1
        by_cases heq : lFirst ⟨m, hm_lt⟩ = lFirst ⟨m + 1, h1⟩
        · simp only [heq, ↓reduceIte]
          refine ⟨by omega, hn2, fun j hj1 hj2 => ?_, fun h => hn4 h⟩
          rcases eq_or_lt_of_le hj1 with rfl | hgt
          · exact heq
          · exact hn3 j (by omega) hj2
        · simp only [heq, ↓reduceIte]
          refine ⟨Nat.lt_succ_self m, by omega, fun j hj1 hj2 => ?_, fun _ => Ne.symm heq⟩
          have : j = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [this]
      · simp only [h1, ↓reduceDIte]
        refine ⟨hm_lt, le_rfl, fun j hj1 _ => ?_, fun h => (lt_irrefl k h).elim⟩
        have : j = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [this]
    refine ih (by omega) nd_m (nd_m :: acc) (by simp [hlen]; omega) (fun t ht => ?_)
      (fun _ => hnd_prop)
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      exact hnd_prop
    | succ t =>
      simp only [List.getElem_cons_succ, List.length_cons] at ht ⊢
      simpa only [show m + (t + 1) = (m + 1) + t by omega] using hacc t (by omega)

/-- `buildND` satisfies `IsValidND` (`main.tex:247`). -/
theorem isValidND_buildND {k : ℕ} (lFirst : Fin k → α) : IsValidND lFirst (buildND lFirst) :=
  (buildNDList_spec lFirst k le_rfl k [] (by simp) (fun _ h => by simp at h)
    (fun h => (lt_irrefl k h).elim)).2

private theorem buildPDList_spec {k : ℕ} (lFirst : Fin k → α) :
    ∀ (m : ℕ) (hm : m ≤ k) (prevDiff : Option (Fin k)) (acc : List (Option (Fin k)))
      (hlen : acc.length = m),
      (∀ t (ht : t < m),
        let v := acc[m - 1 - t]'(by omega)
        match v with
        | none => ∀ j : Fin k, j.1 ≤ t → lFirst j = lFirst ⟨t, by omega⟩
        | some p => p.1 < t ∧ lFirst p ≠ lFirst ⟨t, by omega⟩ ∧
            ∀ j : Fin k, p.1 < j.1 → j.1 ≤ t → lFirst j = lFirst ⟨t, by omega⟩) →
      (∀ (hm0 : 0 < m),
        match prevDiff with
        | none => ∀ j : Fin k, j.1 ≤ m - 1 → lFirst j = lFirst ⟨m - 1, by omega⟩
        | some p => p.1 < m - 1 ∧ lFirst p ≠ lFirst ⟨m - 1, by omega⟩ ∧
            ∀ j : Fin k, p.1 < j.1 → j.1 ≤ m - 1 → lFirst j = lFirst ⟨m - 1, by omega⟩) →
      (buildPDList lFirst m prevDiff acc).length = k ∧
        ∀ i : Fin k,
          match ((buildPDList lFirst m prevDiff acc)[i.1]?).join with
          | none => ∀ j : Fin k, j.1 ≤ i.1 → lFirst j = lFirst i
          | some p => p.1 < i.1 ∧ lFirst p ≠ lFirst i ∧
              ∀ j : Fin k, p.1 < j.1 → j.1 ≤ i.1 → lFirst j = lFirst i := by
  intro m
  have haux : ∀ d (m : ℕ), k - m = d → ∀ (hm : m ≤ k) (prevDiff : Option (Fin k))
      (acc : List (Option (Fin k))) (hlen : acc.length = m),
      (∀ t (ht : t < m),
        let v := acc[m - 1 - t]'(by omega)
        match v with
        | none => ∀ j : Fin k, j.1 ≤ t → lFirst j = lFirst ⟨t, by omega⟩
        | some p => p.1 < t ∧ lFirst p ≠ lFirst ⟨t, by omega⟩ ∧
            ∀ j : Fin k, p.1 < j.1 → j.1 ≤ t → lFirst j = lFirst ⟨t, by omega⟩) →
      (∀ (hm0 : 0 < m),
        match prevDiff with
        | none => ∀ j : Fin k, j.1 ≤ m - 1 → lFirst j = lFirst ⟨m - 1, by omega⟩
        | some p => p.1 < m - 1 ∧ lFirst p ≠ lFirst ⟨m - 1, by omega⟩ ∧
            ∀ j : Fin k, p.1 < j.1 → j.1 ≤ m - 1 → lFirst j = lFirst ⟨m - 1, by omega⟩) →
      (buildPDList lFirst m prevDiff acc).length = k ∧
        ∀ i : Fin k,
          match ((buildPDList lFirst m prevDiff acc)[i.1]?).join with
          | none => ∀ j : Fin k, j.1 ≤ i.1 → lFirst j = lFirst i
          | some p => p.1 < i.1 ∧ lFirst p ≠ lFirst i ∧
              ∀ j : Fin k, p.1 < j.1 → j.1 ≤ i.1 → lFirst j = lFirst i := by
    intro d
    induction d with
    | zero =>
      intro m hd hm prevDiff acc hlen hacc _
      have hmk : m = k := by omega
      subst hmk
      rw [buildPDList]
      simp only [lt_irrefl, ↓reduceDIte, List.length_reverse]
      refine ⟨hlen, fun i => ?_⟩
      have hi : i.1 < acc.reverse.length := by rw [List.length_reverse, hlen]; exact i.2
      rw [List.getElem?_eq_getElem hi, Option.join_some, List.getElem_reverse]
      simpa only [hlen, Fin.eta] using hacc i.1 i.2
    | succ d ih =>
      intro m hd hm prevDiff acc hlen hacc hprev
      have hm_lt : m < k := by omega
      rw [buildPDList]
      simp only [hm_lt, ↓reduceDIte]
      set pd_m : Option (Fin k) :=
        if h0 : 0 < m then
          if lFirst ⟨m, hm_lt⟩ = lFirst ⟨m - 1, by omega⟩ then prevDiff
          else some ⟨m - 1, by omega⟩
        else none
      have hpd_prop : match pd_m with
          | none => ∀ j : Fin k, j.1 ≤ m → lFirst j = lFirst ⟨m, hm_lt⟩
          | some p => p.1 < m ∧ lFirst p ≠ lFirst ⟨m, hm_lt⟩ ∧
              ∀ j : Fin k, p.1 < j.1 → j.1 ≤ m → lFirst j = lFirst ⟨m, hm_lt⟩ := by
        simp only [pd_m]
        by_cases h0 : 0 < m
        · simp only [h0, ↓reduceDIte]
          by_cases heq : lFirst ⟨m, hm_lt⟩ = lFirst ⟨m - 1, by omega⟩
          · simp only [heq, ↓reduceIte]
            have hp := hprev h0
            cases hpd : prevDiff with
            | none =>
              rw [hpd] at hp
              intro j hj
              rcases eq_or_lt_of_le hj with hjm | hlt
              · have : j = ⟨m, hm_lt⟩ := Fin.ext hjm
                rw [this, heq]
              · exact hp j (by omega)
            | some p =>
              rw [hpd] at hp
              obtain ⟨hp1, hp2, hp3⟩ := hp
              refine ⟨by omega, hp2, fun j hj1 hj2 => ?_⟩
              rcases eq_or_lt_of_le hj2 with hjm | hlt
              · have : j = ⟨m, hm_lt⟩ := Fin.ext hjm
                rw [this, heq]
              · exact hp3 j hj1 (by omega)
          · simp only [heq, ↓reduceIte]
            refine ⟨by omega, Ne.symm heq, fun j hj1 hj2 => ?_⟩
            have : j = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
            rw [this]
        · simp only [h0, ↓reduceDIte]
          intro j hj
          have : j = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [this]
      refine ih (m + 1) (by omega) (by omega) pd_m (pd_m :: acc) (by simp [hlen])
        (fun t ht => ?_) (fun _ => ?_)
      · by_cases htm : t = m
        · subst htm
          simp only [Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero]
          exact hpd_prop
        · have ht' : t < m := by omega
          have hidx : m + 1 - 1 - t = (m - 1 - t) + 1 := by omega
          have hget : (pd_m :: acc)[m + 1 - 1 - t]'(by simp [hlen]) =
              acc[m - 1 - t]'(by omega) := by
            simp only [hidx, List.getElem_cons_succ]
          rw [hget]
          exact hacc t ht'
      · simp only [Nat.add_sub_cancel]
        exact hpd_prop
  exact haux (k - m) m rfl

/-- `buildPD` satisfies `IsValidPD` (`main.tex:247`). -/
theorem isValidPD_buildPD {k : ℕ} (lFirst : Fin k → α) : IsValidPD lFirst (buildPD lFirst) :=
  (buildPDList_spec lFirst 0 (Nat.zero_le k) none [] rfl (fun _ h => by omega)
    (fun h => by omega)).2

/-- The `OptBWTRL` compressed string index (`arXiv:2505.15698`, Section 3.1.2, `main.tex:246-256`):
extends Nishimoto–Tabei's `OptBWTR` with `F(I_{φ⁻¹, PLCP})`, `F(I_{φ, PLCP})`, `ND`, `PD`, `SA⁻`,
`SA⁺_φ`, `SA⁻_{index}`, and `SA⁻_φ`. -/
structure OptBWTRL (T : List α) (hT : IsSentinelTerminated T) where
  /-- Move data structure `F(I_{LF})` for `LF` on `B(I_{LF})`. -/
  lfDS : MoveDS T.length 2
  /-- Augmented move data structure `F(I_{φ, PLCP})` computing `φ` and `PLCP`. -/
  phiDS : AugmentedMoveDS T.length 2
  /-- Augmented move data structure `F(I_{φ⁻¹, PLCP})` computing `φ⁻¹` and `PLCP ∘ φ⁻¹`. -/
  phiInvDS : AugmentedMoveDS T.length 2
  /-- BWT character `L_{first}[i] = L[p_i]` constant across each input interval of `B(I_{LF})`. -/
  lFirst : Fin lfDS.seq.k → α
  /-- Next different-character interval `ND[i]`. -/
  nd : Fin lfDS.seq.k → ℕ
  /-- Previous different-character interval `PD[i]`. -/
  pd : Fin lfDS.seq.k → Option (Fin lfDS.seq.k)
  /-- Suffix-array sample `SA⁺[i] = SA[p_i]` at the start of each `B(I_{LF})` interval. -/
  saPlus : Fin lfDS.seq.k → ℕ
  /-- Suffix-array sample `SA⁻[i] = SA[p_{i+1} - 1]` at the end of each `B(I_{LF})` interval. -/
  saMinus : Fin lfDS.seq.k → ℕ
  /-- `SA⁺_{index}[i]`: `B(I_{SA})` interval containing `SA⁺[i]`. -/
  saPlusIdx : Fin lfDS.seq.k → Fin phiInvDS.base.seq.k
  /-- `SA⁺_φ[i]`: `B(I_φ)` interval containing `SA⁺[i]`. -/
  saPlusPhi : Fin lfDS.seq.k → Fin phiDS.base.seq.k
  /-- `SA⁻_{index}[i]`: `B(I_{SA})` interval containing `SA⁻[i]`. -/
  saMinusIdx : Fin lfDS.seq.k → Fin phiInvDS.base.seq.k
  /-- `SA⁻_φ[i]`: `B(I_φ)` interval containing `SA⁻[i]`. -/
  saMinusPhi : Fin lfDS.seq.k → Fin phiDS.base.seq.k
  /-- `B(I_{LF})` represents `LF`. -/
  lf_represents : lfDS.seq.Represents (lfMap (bwtLast T))
  /-- `B(I_{LF})` refines `I_{LF}` (each interval lies inside a single BWT run). -/
  lf_refines : lfDS.seq.IsRefinementOf (lfIntervalSeq T hT)
  /-- `B(I_{LF})` has at most `2 * r` intervals. -/
  lf_k_le : lfDS.seq.k ≤ 2 * numRuns T
  /-- `F(I_{φ, PLCP})` represents `φ` and refines `I_φ`. -/
  phi_represents : phiDS.base.seq.Represents (phi T)
  phi_refines : phiDS.base.seq.IsRefinementOf (phiIntervalSeq T hT)
  phi_k_le : phiDS.base.seq.k ≤ 2 * numRuns T
  phi_extra_eq : ∀ x, phiDS.extra x = plcpVal T (phiDS.base.seq.p x)
  /-- `F(I_{φ⁻¹, PLCP})` represents `φ⁻¹` and refines `I_{SA}`. -/
  phiInv_represents : phiInvDS.base.seq.Represents (phiInv T)
  phiInv_refines : phiInvDS.base.seq.IsRefinementOf (phiInvIntervalSeq T hT)
  phiInv_k_le : phiInvDS.base.seq.k ≤ 2 * numRuns T
  phiInv_extra_eq : ∀ x, phiInvDS.extra x = plcpVal T (phiInv T (phiInvDS.base.seq.p x))
  /-- `lFirst[i]` equals `(bwtLast T)[r]` for every `r` in input interval `i` of `B(I_{LF})`. -/
  lFirst_spec : ∀ (i : Fin lfDS.seq.k) (r : ℕ), lfDS.seq.p i ≤ r → ∀ (h2 : r < lfDS.seq.pEnd i),
    (bwtLast T)[r]'(by rw [length_bwtLast]; exact lt_of_lt_of_le h2 (lfDS.seq.pEnd_le i)) = lFirst i
  /-- `ND` specification. -/
  nd_valid : IsValidND lFirst nd
  /-- `PD` specification. -/
  pd_valid : IsValidPD lFirst pd
  /-- `SA⁺[i] = SA[p_i]`. -/
  saPlus_eq : ∀ i, saPlus i = saVal T (lfDS.seq.p i)
  /-- `SA⁻[i] = SA[p_{i+1} - 1]`. -/
  saMinus_eq : ∀ i, saMinus i = saVal T (lfDS.seq.pEnd i - 1)
  /-- Containing-interval invariants for the four sample index arrays. -/
  saPlusIdx_spec : ∀ i,
    phiInvDS.base.seq.p (saPlusIdx i) ≤ saPlus i ∧ saPlus i < phiInvDS.base.seq.pEnd (saPlusIdx i)
  saPlusPhi_spec : ∀ i,
    phiDS.base.seq.p (saPlusPhi i) ≤ saPlus i ∧ saPlus i < phiDS.base.seq.pEnd (saPlusPhi i)
  saMinusIdx_spec : ∀ i,
    phiInvDS.base.seq.p (saMinusIdx i) ≤ saMinus i ∧
      saMinus i < phiInvDS.base.seq.pEnd (saMinusIdx i)
  saMinusPhi_spec : ∀ i,
    phiDS.base.seq.p (saMinusPhi i) ≤ saMinus i ∧
      saMinus i < phiDS.base.seq.pEnd (saMinusPhi i)

/-- Total space of `OptBWTRL` in words (move data structures plus `9` length-`k` arrays). -/
def OptBWTRL.wordSpace {T : List α} {hT : IsSentinelTerminated T} (idx : OptBWTRL T hT) : ℕ :=
  idx.lfDS.wordSpace + idx.phiDS.wordSpace + idx.phiInvDS.wordSpace + 9 * idx.lfDS.seq.k

/-- Construct the `OptBWTRL` index for any sentinel-terminated text `T` (`main.tex:246-256`). -/
noncomputable def buildOptBWTRL (T : List α) (hT : IsSentinelTerminated T) : OptBWTRL T hT := by
  let lfDS := MoveDS.ofDisjointIntervalSeq 2 le_rfl (lfIntervalSeq T hT)
  let phiDS := phiPlcpMoveDS T hT
  let phiInvDS := phiInvPlcpMoveDS T hT
  let lFirst : Fin lfDS.seq.k → α := fun i =>
    (bwtLast T)[lfDS.seq.p i]'(by rw [length_bwtLast]; exact lfDS.seq.p_lt i)
  have hlf_seq : lfDS.seq = (lfIntervalSeq T hT).balance 2 le_rfl :=
    MoveDS.seq_ofDisjointIntervalSeq 2 le_rfl (lfIntervalSeq T hT)
  have hlf_bal := (lfIntervalSeq T hT).balance_spec 2 le_rfl
  have hphi_spec := phiPlcpMoveDS_spec hT
  have hphiInv_spec := phiInvPlcpMoveDS_spec hT
  have hlf_rep : lfDS.seq.Represents (lfMap (bwtLast T)) := by
    rw [hlf_seq]; exact hlf_bal.1.trans (lfIntervalSeq_represents hT)
  have hlf_ref : lfDS.seq.IsRefinementOf (lfIntervalSeq T hT) := by
    rw [hlf_seq]; exact hlf_bal.2.1
  have hlf_k : lfDS.seq.k ≤ 2 * numRuns T := by
    rw [hlf_seq]
    simpa only [lfIntervalSeq_k] using (lfIntervalSeq T hT).balance_two_k_le
  exact
    { lfDS := lfDS
      phiDS := phiDS
      phiInvDS := phiInvDS
      lFirst := lFirst
      nd := buildND lFirst
      pd := buildPD lFirst
      saPlus := fun i => saVal T (lfDS.seq.p i)
      saMinus := fun i => saVal T (lfDS.seq.pEnd i - 1)
      saPlusIdx := fun i => phiInvDS.base.seq.inputIdx (saVal T (lfDS.seq.p i))
      saPlusPhi := fun i => phiDS.base.seq.inputIdx (saVal T (lfDS.seq.p i))
      saMinusIdx := fun i => phiInvDS.base.seq.inputIdx (saVal T (lfDS.seq.pEnd i - 1))
      saMinusPhi := fun i => phiDS.base.seq.inputIdx (saVal T (lfDS.seq.pEnd i - 1))
      lf_represents := hlf_rep
      lf_refines := hlf_ref
      lf_k_le := hlf_k
      phi_represents := phiPlcpMoveDS_represents hT
      phi_refines := hphi_spec.2.2.1
      phi_k_le := hphi_spec.1
      phi_extra_eq := phiPlcpMoveDS_extra hT
      phiInv_represents := phiInvPlcpMoveDS_represents hT
      phiInv_refines := hphiInv_spec.2.2.1
      phiInv_k_le := hphiInv_spec.1
      phiInv_extra_eq := phiInvPlcpMoveDS_extra hT
      lFirst_spec := fun i r h1 h2 => by
        obtain ⟨hsub1, hsub2⟩ := DisjointIntervalSeq.refinement_interval_subset hlf_ref i
        set a := (lfIntervalSeq T hT).inputIdx (lfDS.seq.p i)
        rw [lfIntervalSeq_p hT a] at hsub1
        rw [lfIntervalSeq_pEnd hT a] at hsub2
        let a' : Fin (numRuns T) := ⟨a.1, by rw [← lfIntervalSeq_k hT]; exact a.2⟩
        change runHeadVal T a' ≤ lfDS.seq.p i at hsub1
        change lfDS.seq.pEnd i ≤ runHeadEnd T a' at hsub2
        have hr_end : r < runHeadEnd T a' := lt_of_lt_of_le h2 hsub2
        have hpi_end : lfDS.seq.p i < runHeadEnd T a' :=
          lt_of_lt_of_le (lfDS.seq.p_lt_pEnd i) hsub2
        have heq_r := bwtLast_eq_on_run (x := a') (r := r) (le_trans hsub1 h1) hr_end
        have heq_p := bwtLast_eq_on_run (x := a') (r := lfDS.seq.p i) hsub1 hpi_end
        exact heq_r.trans heq_p.symm
      nd_valid := isValidND_buildND lFirst
      pd_valid := isValidPD_buildPD lFirst
      saPlus_eq := fun _ => rfl
      saMinus_eq := fun _ => rfl
      saPlusIdx_spec := fun i => phiInvDS.base.seq.inputIdx_spec (saVal_lt T (lfDS.seq.p_lt i))
      saPlusPhi_spec := fun i => phiDS.base.seq.inputIdx_spec (saVal_lt T (lfDS.seq.p_lt i))
      saMinusIdx_spec := fun i => phiInvDS.base.seq.inputIdx_spec (saVal_lt T (by
        have := lfDS.seq.p_lt_pEnd i; have := lfDS.seq.pEnd_le i; omega))
      saMinusPhi_spec := fun i => phiDS.base.seq.inputIdx_spec (saVal_lt T (by
        have := lfDS.seq.p_lt_pEnd i; have := lfDS.seq.pEnd_le i; omega)) }

/-- **Space complexity of `OptBWTRL`** (`main.tex:100, 246-256`): `OptBWTRL` uses at most
`40 * r` words (`O(r)` words). -/
theorem OptBWTRL.wordSpace_le {T : List α} {hT : IsSentinelTerminated T} (idx : OptBWTRL T hT) :
    idx.wordSpace ≤ 40 * numRuns T := by
  have h1 := idx.lf_k_le
  have h2 := idx.phi_k_le
  have h3 := idx.phiInv_k_le
  rw [OptBWTRL.wordSpace, MoveDS.wordSpace_eq, AugmentedMoveDS.wordSpace_eq,
    AugmentedMoveDS.wordSpace_eq]
  omega

/-- Constant-time `PLCP[i]` evaluation from `OptBWTRL.phiDS`. -/
theorem OptBWTRL.evalExtra_phiDS_eq {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) {x : Fin idx.phiDS.base.seq.k} {i : ℕ}
    (h1 : idx.phiDS.base.seq.p x ≤ i) (h2 : i < idx.phiDS.base.seq.pEnd x) :
    idx.phiDS.evalExtra i x = plcpVal T i := by
  rw [AugmentedMoveDS.evalExtra_eq, idx.phi_extra_eq]
  exact (plcp_eq_sub_of_refinement hT idx.phi_refines h1 h2).1.symm

/-- Constant-time `PLCP[φ⁻¹(i)]` evaluation from `OptBWTRL.phiInvDS`. -/
theorem OptBWTRL.evalExtra_phiInvDS_eq {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) {x : Fin idx.phiInvDS.base.seq.k} {i : ℕ}
    (h1 : idx.phiInvDS.base.seq.p x ≤ i) (h2 : i < idx.phiInvDS.base.seq.pEnd x) :
    idx.phiInvDS.evalExtra i x = plcpVal T (phiInv T i) := by
  rw [AugmentedMoveDS.evalExtra_eq, idx.phiInv_extra_eq]
  exact (plcp_phiInv_eq_sub_of_refinement hT idx.phiInv_refines h1 h2).1.symm

/-- Constant-time containing-interval update for `sa ↦ sa - 1`: if `sa > 0` lies in input interval
`u` of `B`, then `sa - 1` lies in `u` (if `sa > B.p u`) or `u - 1` (if `sa = B.p u`). -/
def prevInterval {n : ℕ} (B : DisjointIntervalSeq n) (sa : ℕ) (u : Fin B.k) : Fin B.k :=
  if sa = B.p u then
    if hu : 0 < u.1 then ⟨u.1 - 1, by omega⟩ else u
  else u

theorem prevInterval_spec {n : ℕ} (B : DisjointIntervalSeq n) {sa : ℕ} {u : Fin B.k}
    (hpos : 0 < sa) (h1 : B.p u ≤ sa) (h2 : sa < B.pEnd u) :
    B.p (prevInterval B sa u) ≤ sa - 1 ∧ sa - 1 < B.pEnd (prevInterval B sa u) := by
  rw [prevInterval]
  by_cases heq : sa = B.p u
  · simp only [heq, ↓reduceIte]
    have hu0 : 0 < u.1 := by
      by_contra h0
      have hu_eq : u = ⟨0, B.hk⟩ := Fin.ext (by dsimp only; omega)
      have := B.p_zero
      rw [hu_eq, this] at heq; omega
    simp only [hu0, ↓reduceDIte]
    have hstep : (u.1 - 1) + 1 < B.k := by omega
    have hpEnd : B.pEnd ⟨u.1 - 1, by omega⟩ = B.p u := by
      rw [B.pEnd_of_lt hstep]
      congr 1; ext; dsimp only; omega
    have hlt := B.p_lt_pEnd ⟨u.1 - 1, by omega⟩
    rw [hpEnd] at hlt ⊢
    omega
  · simp only [heq, ↓reduceIte]
    omega

theorem prevInterval_eq_pred_of_eq {n : ℕ} (B : DisjointIntervalSeq n) {sa : ℕ} {u : Fin B.k}
    (heq : sa = B.p u) (hu : 0 < u.1) :
    (prevInterval B sa u).1 = u.1 - 1 := by
  simp only [prevInterval, heq, ↓reduceIte, hu, ↓reduceDIte]

/-- Run-head alignment (`main.tex:268`): whenever interval `i > 0` of `B(I_{LF})` starts a new
character (`L_first[i - 1] ≠ L_first[i]`), `SA⁺[i]` is an exact input start of `B(I_φ)`, so
`prevInterval` yields `v' = SA⁺_φ[i] - 1`. -/
theorem OptBWTRL.phiDS_p_saPlusPhi_eq {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) {i : Fin idx.lfDS.seq.k} (hi0 : 0 < i.1)
    (hne : idx.lFirst ⟨i.1 - 1, by omega⟩ ≠ idx.lFirst i) :
    idx.phiDS.base.seq.p (idx.saPlusPhi i) = idx.saPlus i := by
  have hp_lt : idx.lfDS.seq.p i < T.length := idx.lfDS.seq.p_lt i
  have hprev_end : idx.lfDS.seq.pEnd ⟨i.1 - 1, by omega⟩ = idx.lfDS.seq.p i := by
    rw [idx.lfDS.seq.pEnd_of_lt (x := ⟨i.1 - 1, by omega⟩) (by dsimp only; omega)]
    congr 1; ext; dsimp only; omega
  have hprev_lt := idx.lfDS.seq.p_lt_pEnd ⟨i.1 - 1, by omega⟩
  rw [hprev_end] at hprev_lt
  have hchar_prev := idx.lFirst_spec ⟨i.1 - 1, by omega⟩ (idx.lfDS.seq.p i - 1)
    (by omega) (by rw [hprev_end]; omega)
  have hchar_cur := idx.lFirst_spec i (idx.lfDS.seq.p i) le_rfl (idx.lfDS.seq.p_lt_pEnd i)
  have hhead : idx.lfDS.seq.p i ∈ runHeads (bwtLast T) := by
    rw [mem_runHeads_iff, length_bwtLast]
    refine ⟨hp_lt, Or.inr ?_⟩
    rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
      List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hp_lt)]
    intro hopt
    exact hne (hchar_prev.symm.trans ((Option.some.inj hopt).trans hchar_cur))
  obtain ⟨a, ha⟩ := exists_phiIntervalSeq_p_eq hT hhead
  obtain ⟨y, hy⟩ := (DisjointIntervalSeq.isRefinementOf_iff _ _).mp idx.phi_refines a
  have hy_eq : idx.phiDS.base.seq.p y = idx.saPlus i := by
    rw [hy, ha, idx.saPlus_eq i]
  have hy_uniq := idx.phiDS.base.seq.eq_of_mem_input
    (by rw [hy_eq]) (by rw [← hy_eq]; exact idx.phiDS.base.seq.p_lt_pEnd y)
    (idx.saPlusPhi_spec i).1 (idx.saPlusPhi_spec i).2
  rw [← hy_uniq, hy_eq]

/-- Run-tail alignment (`main.tex:270`): whenever interval `i` of `B(I_{LF})` ends a BWT run
(`L_first[i] ≠ L_first[i + 1]`), `SA⁻[i]` is an exact input start of `B(I_{SA})`, so
`prevInterval` yields `y' = SA⁻_{index}[i] - 1`. -/
theorem OptBWTRL.phiInvDS_p_saMinusIdx_eq {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) {i : Fin idx.lfDS.seq.k} (hi1 : i.1 + 1 < idx.lfDS.seq.k)
    (hne : idx.lFirst i ≠ idx.lFirst ⟨i.1 + 1, hi1⟩) :
    idx.phiInvDS.base.seq.p (idx.saMinusIdx i) = idx.saMinus i := by
  have hpEnd_eq : idx.lfDS.seq.pEnd i = idx.lfDS.seq.p ⟨i.1 + 1, hi1⟩ :=
    idx.lfDS.seq.pEnd_of_lt hi1
  have hp_lt := idx.lfDS.seq.p_lt_pEnd i
  have hnext_lt : idx.lfDS.seq.p ⟨i.1 + 1, hi1⟩ < T.length := idx.lfDS.seq.p_lt ⟨i.1 + 1, hi1⟩
  have hchar_cur := idx.lFirst_spec i (idx.lfDS.seq.pEnd i - 1) (by omega) (by omega)
  have hchar_next := idx.lFirst_spec ⟨i.1 + 1, hi1⟩ (idx.lfDS.seq.p ⟨i.1 + 1, hi1⟩)
    le_rfl (idx.lfDS.seq.p_lt_pEnd ⟨i.1 + 1, hi1⟩)
  have htail : idx.lfDS.seq.pEnd i - 1 ∈ runTails (bwtLast T) := by
    rw [mem_runTails_iff, length_bwtLast]
    refine ⟨by omega, Or.inr ?_⟩
    have hadd : idx.lfDS.seq.pEnd i - 1 + 1 = idx.lfDS.seq.p ⟨i.1 + 1, hi1⟩ := by omega
    rw [hadd, List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
      List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hnext_lt)]
    intro hopt
    exact hne (hchar_cur.symm.trans ((Option.some.inj hopt).trans hchar_next))
  obtain ⟨a, ha⟩ := exists_phiInvIntervalSeq_p_eq hT htail
  obtain ⟨y, hy⟩ := (DisjointIntervalSeq.isRefinementOf_iff _ _).mp idx.phiInv_refines a
  have hy_eq : idx.phiInvDS.base.seq.p y = idx.saMinus i := by
    rw [hy, ha, idx.saMinus_eq i]
  have hy_uniq := idx.phiInvDS.base.seq.eq_of_mem_input
    (by rw [hy_eq]) (by rw [← hy_eq]; exact idx.phiInvDS.base.seq.p_lt_pEnd y)
    (idx.saMinusIdx_spec i).1 (idx.saMinusIdx_spec i).2
  rw [← hy_uniq, hy_eq]

end OptBWTRLBuild

end Papers.arxiv_2505_15698
