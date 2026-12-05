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

public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import Papers.arxiv_2505_15698.SaLcpInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Core Primitives for Long `sa_lcp`-Interval Advancement

Core definitions, exact counting bijections, and dynamic-dictionary invariants for Section 3.2.2
of `arXiv:2505.15698` (`main.tex:259, 274-286`):

* **Augmented matching statistics** (`AugMatchingStats`, `main.tex:259`) with `MS.i`, `MS.w`,
  and `MS.x`.
* **Exact counting bijections**: `leftExt`, `lemOfActive`, `longLEMSet`, `longLEMCount` (`occ`),
  `occStartAt`, `occEndAt`, and their exact identities (`sum_occStartAt_eq_longLEMCount`,
  `sum_occEndAt_eq_longLEMCount`, `occStartAt_succ_eq_nonMatchCount`, `occEndAt_eq_card_lcp_eq`).
* **Diagonal dictionary encoding** over the upstream dynamic dictionary specification
  `Cslib.DataStructure.Dictionary.Dynamic` (`State (P.length + T.length)` and `Dynamic.spec`):
  `diagKey`, `DictInvOn`, shift invariance (`dictInvOn_shift_left`), and the capacity bound
  `card_dom_lt_longLEMCount_of_dictInvOn`.

All indices are `0`-based (`0, …, n - 1` for `T` and `0, …, m - 1` for `P`).
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

section CoreDefs

variable {α : Type*} [LinearOrder α]

/-! ## Augmented Matching Statistics (`main.tex:259`) -/

/-- Matching statistics of `P` with respect to `T`, augmented with the containing input intervals
`MS.i` in `B(I_{LF})`, `MS.w` in `B(I_φ)`, and `MS.x` in `B(I_{SA})` (`main.tex:259`). -/
structure AugMatchingStats {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) (P : List α) where
  /-- Underlying matching statistics `MS`. -/
  base : MatchingStats P T
  /-- `MS[f].i`: `B(I_{LF})` interval containing `MS[f].row`. -/
  i : Fin P.length → Fin idx.lfDS.seq.k
  /-- `MS[f].w`: `B(I_φ)` interval containing `MS[f].suff`. -/
  w : Fin P.length → Fin idx.phiDS.base.seq.k
  /-- `MS[f].x`: `B(I_{SA})` interval containing `MS[f].suff`. -/
  x : Fin P.length → Fin idx.phiInvDS.base.seq.k
  /-- `MS[f].row` lies in input interval `MS[f].i`. -/
  i_mem : ∀ f, idx.lfDS.seq.p (i f) ≤ base.row f ∧ base.row f < idx.lfDS.seq.pEnd (i f)
  /-- `MS[f].suff` lies in input interval `MS[f].w`. -/
  w_mem : ∀ f, idx.phiDS.base.seq.p (w f) ≤ base.suff f ∧
    base.suff f < idx.phiDS.base.seq.pEnd (w f)
  /-- `MS[f].suff` lies in input interval `MS[f].x`. -/
  x_mem : ∀ f, idx.phiInvDS.base.seq.p (x f) ≤ base.suff f ∧
    base.suff f < idx.phiInvDS.base.seq.pEnd (x f)

/-- Construct augmented matching statistics from any `MatchingStats P T`. -/
def AugMatchingStats.ofMatchingStats {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) {P : List α} (ms : MatchingStats P T) : AugMatchingStats idx P where
  base := ms
  i f := idx.lfDS.seq.inputIdx (ms.row f)
  w f := idx.phiDS.base.seq.inputIdx (ms.suff f)
  x f := idx.phiInvDS.base.seq.inputIdx (ms.suff f)
  i_mem f := idx.lfDS.seq.inputIdx_spec (ms.row_lt f)
  w_mem f := idx.phiDS.base.seq.inputIdx_spec (ms.suff_lt f)
  x_mem f := idx.phiInvDS.base.seq.inputIdx_spec (ms.suff_lt f)

/-! ## Interval Step Helper (`nextInterval`) -/

/-- Constant-time containing-interval update for `r ↦ r + 1`: if `r + 1 < n` and `r` lies in input
interval `u` of `B`, then `r + 1` lies in `u` (if `r + 1 < B.pEnd u`) or `u + 1`
(if `r + 1 = B.pEnd u`). -/
def nextInterval {n : ℕ} (B : DisjointIntervalSeq n) (r : ℕ) (u : Fin B.k) : Fin B.k :=
  if r + 1 = B.pEnd u then
    if hu : u.1 + 1 < B.k then ⟨u.1 + 1, hu⟩ else u
  else u

/-- Correctness of `nextInterval`: `r + 1` lies in input interval `nextInterval B r u`. -/
theorem nextInterval_spec {n : ℕ} (B : DisjointIntervalSeq n) {r : ℕ} {u : Fin B.k}
    (hr : r + 1 < n) (h1 : B.p u ≤ r) (h2 : r < B.pEnd u) :
    B.p (nextInterval B r u) ≤ r + 1 ∧ r + 1 < B.pEnd (nextInterval B r u) := by
  rw [nextInterval]
  by_cases heq : r + 1 = B.pEnd u
  · simp only [heq, ↓reduceIte]
    have hu1 : u.1 + 1 < B.k := by
      by_contra hge
      have hpEnd := B.pEnd_of_last hge
      omega
    simp only [hu1, ↓reduceDIte]
    have hp_next : B.p ⟨u.1 + 1, hu1⟩ = B.pEnd u := (B.pEnd_of_lt hu1).symm
    have hlt := B.p_lt_pEnd ⟨u.1 + 1, hu1⟩
    rw [hp_next] at hlt ⊢
    omega
  · simp only [heq, ↓reduceIte]
    omega

/-! ## Long LEM Counting, Left Extension, and Exact Bijections -/

/-- Maximum leftward common-character extension of `(f, s)` in `(P, T)`. -/
def leftExt (P T : List α) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | f + 1, s + 1 =>
    if h : f < P.length ∧ s < T.length then
      if P[f]'h.1 = T[s]'h.2 then leftExt P T f s + 1 else 0
    else 0

/-- `leftExt P T f s ≤ f`. -/
theorem leftExt_le_left (P T : List α) (f s : ℕ) : leftExt P T f s ≤ f := by
  induction f generalizing s with
  | zero => simp [leftExt]
  | succ f ih =>
    cases s with
    | zero => simp [leftExt]
    | succ s =>
      rw [leftExt]
      split_ifs
      · have := ih s; omega
      · omega
      · omega

/-- `leftExt P T f s ≤ s`. -/
theorem leftExt_le_right (P T : List α) (f s : ℕ) : leftExt P T f s ≤ s := by
  induction f generalizing s with
  | zero => simp [leftExt]
  | succ f ih =>
    cases s with
    | zero => simp [leftExt]
    | succ s =>
      rw [leftExt]
      split_ifs
      · have := ih s; omega
      · omega
      · omega

/-- Exact specification of `leftExt P T f s`: the prefix of length `t` matches, the shifted pair
`(f - t, s - t)` is left-maximal, and its `lcpLen` increases by `t`. -/
theorem leftExt_spec (P T : List α) (f s : ℕ) (hf : f ≤ P.length) (hs : s ≤ T.length) :
    let t := leftExt P T f s
    (P.drop (f - t)).take t = (T.drop (s - t)).take t ∧
      (f - t = 0 ∨ s - t = 0 ∨ P[f - t - 1]? ≠ T[s - t - 1]?) ∧
      List.lcpLen (P.drop (f - t)) (T.drop (s - t)) = t + List.lcpLen (P.drop f) (T.drop s) := by
  induction f generalizing s with
  | zero =>
    simp [leftExt]
  | succ f ih =>
    cases s with
    | zero =>
      simp [leftExt]
    | succ s =>
      dsimp only
      rw [leftExt]
      have hlt : f < P.length ∧ s < T.length := ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      by_cases heq : P[f]'hlt.1 = T[s]'hlt.2
      · simp only [heq, ↓reduceIte]
        obtain ⟨htake, hmax, hlcp⟩ := ih s (by omega) (by omega)
        set t := leftExt P T f s
        have htf : t ≤ f := leftExt_le_left P T f s
        have hts : t ≤ s := leftExt_le_right P T f s
        have hfsub : f + 1 - (t + 1) = f - t := by omega
        have hssub : s + 1 - (t + 1) = s - t := by omega
        rw [hfsub, hssub]
        have hdropP : P.drop f = P[f]'hlt.1 :: P.drop (f + 1) := List.drop_eq_getElem_cons hlt.1
        have hdropT : T.drop s = T[s]'hlt.2 :: T.drop (s + 1) := List.drop_eq_getElem_cons hlt.2
        have hlcp_step : List.lcpLen (P.drop f) (T.drop s) =
            1 + List.lcpLen (P.drop (f + 1)) (T.drop (s + 1)) := by
          rw [hdropP, hdropT, heq, List.lcpLen_cons_cons_self]; omega
        refine ⟨?_, hmax, by omega⟩
        rw [List.take_add_one, List.take_add_one, htake, List.getElem?_drop, List.getElem?_drop,
          Nat.sub_add_cancel htf, Nat.sub_add_cancel hts,
          List.getElem?_eq_getElem hlt.1, List.getElem?_eq_getElem hlt.2, heq]
      · simp only [heq, ↓reduceIte, Nat.sub_zero, List.take_zero, Nat.zero_add]
        refine ⟨trivial, Or.inr (Or.inr ?_), trivial⟩
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hlt.1,
          List.getElem?_eq_getElem hlt.2]
        exact fun h => heq (Option.some.inj h)

/-- Canonical `L`-long LEM associated with an active position `(f, s)` where
`L ≤ lcpLen (P.drop f) (T.drop s)`. -/
def lemOfActive (P T : List α) (f s : ℕ) : ℕ × ℕ × ℕ :=
  let t := leftExt P T f s
  (f - t, s - t, t + List.lcpLen (P.drop f) (T.drop s))

/-- `lemOfActive P T f s` produces a valid `L`-long LEM lying on the same diagonal as `(f, s)`
with exclusive pattern end `f + lcpLen (P.drop f) (T.drop s)`. -/
theorem lemOfActive_spec (P T : List α) {L f s : ℕ} (hL : 0 < L)
    (hf : f ≤ P.length) (hs : s ≤ T.length) (hlcp : L ≤ List.lcpLen (P.drop f) (T.drop s)) :
    let m := lemOfActive P T f s
    IsLongLEM P T L m.1 m.2.1 m.2.2 ∧
      m.1 ≤ f ∧ m.2.1 ≤ s ∧ f - m.1 = s - m.2.1 ∧
      m.1 + m.2.2 = f + List.lcpLen (P.drop f) (T.drop s) := by
  obtain ⟨_, hmax, hlcp_ext⟩ := leftExt_spec P T f s hf hs
  set t := leftExt P T f s
  have htf : t ≤ f := leftExt_le_left P T f s
  have hts : t ≤ s := leftExt_le_right P T f s
  have hk_pos : 0 < t + List.lcpLen (P.drop f) (T.drop s) := by omega
  have ⟨hmatch, hrmax⟩ := (isExactMatch_and_rightMax_iff_lcpLen P T hk_pos).mpr hlcp_ext
  dsimp only [lemOfActive]
  refine ⟨(isLongLEM_iff P T L _ _ _).mpr ⟨(isLEM_iff P T _ _ _).mpr ⟨hmatch, hmax, hrmax⟩,
    by omega⟩, by omega, by omega, by omega, by omega⟩

/-- Inverse direction of `lemOfActive`: any `L`-long LEM `(i, i', k)` covering `[f, f + L)` is
recovered uniquely by `lemOfActive P T f (i' + (f - i))`. -/
theorem lemOfActive_eq_of_isLongLEM {P T : List α} {L i i' k f : ℕ}
    (hlem : IsLongLEM P T L i i' k) (hif : i ≤ f) (hfk : f + L ≤ i + k) :
    lemOfActive P T f (i' + (f - i)) = (i, i', k) ∧
      List.lcpLen (P.drop f) (T.drop (i' + (f - i))) = i + k - f := by
  rw [isLongLEM_iff, isLEM_iff] at hlem
  obtain ⟨⟨hmatch, hleft, hright⟩, hLk⟩ := hlem
  have hmatch' := (isExactMatch_iff P T i i' k).mp hmatch
  obtain ⟨hk_pos, hiP, hiT, htake⟩ := hmatch'
  have hlcp_full : List.lcpLen (P.drop i) (T.drop i') = k :=
    (isExactMatch_and_rightMax_iff_lcpLen P T hk_pos).mp ⟨hmatch, hright⟩
  have hstep : ∀ d, d ≤ k →
      leftExt P T (i + d) (i' + d) = d ∧
        List.lcpLen (P.drop (i + d)) (T.drop (i' + d)) = k - d := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.sub_zero, hlcp_full, and_true]
      cases i with
      | zero => simp [leftExt]
      | succ i =>
        cases i' with
        | zero => simp [leftExt]
        | succ i' =>
          rw [leftExt]
          have hlt : i < P.length ∧ i' < T.length := ⟨by omega, by omega⟩
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          have hne : P[i]'hlt.1 ≠ T[i']'hlt.2 := by
            rcases hleft with h0 | h0 | hne
            · omega
            · omega
            · simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hlt.1,
                List.getElem?_eq_getElem hlt.2] at hne
              exact fun heq => hne (congrArg some heq)
          simp only [hne, ↓reduceIte]
    | succ d ih =>
      intro hd
      obtain ⟨hprev_ext, hprev_lcp⟩ := ih (by omega)
      have hp : i + d < P.length := by omega
      have ht : i' + d < T.length := by omega
      have hchar : P[i + d]'hp = T[i' + d]'ht := by
        have hget := congrArg (fun l => l[d]?) htake
        simp only [List.getElem?_take_of_lt (by omega : d < k), List.getElem?_drop,
          List.getElem?_eq_getElem hp, List.getElem?_eq_getElem ht] at hget
        exact Option.some.inj hget
      have hdropP : P.drop (i + d) = P[i + d]'hp :: P.drop (i + d + 1) :=
        List.drop_eq_getElem_cons hp
      have hdropT : T.drop (i' + d) = T[i' + d]'ht :: T.drop (i' + d + 1) :=
        List.drop_eq_getElem_cons ht
      have hlcp_next :
          List.lcpLen (P.drop (i + (d + 1))) (T.drop (i' + (d + 1))) = k - (d + 1) := by
        rw [hdropP, hdropT, hchar, List.lcpLen_cons_cons_self] at hprev_lcp
        simpa only [Nat.add_assoc] using (show List.lcpLen (P.drop (i + d + 1))
          (T.drop (i' + d + 1)) = k - (d + 1) by omega)
      refine ⟨?_, hlcp_next⟩
      change leftExt P T ((i + d) + 1) ((i' + d) + 1) = d + 1
      rw [leftExt]
      have hlt : i + d < P.length ∧ i' + d < T.length := ⟨hp, ht⟩
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [hchar, ↓reduceIte, hprev_ext]
  obtain ⟨hext, hlcp_f⟩ := hstep (f - i) (by omega)
  rw [Nat.add_sub_cancel' hif] at hext hlcp_f
  refine ⟨?_, by omega⟩
  dsimp only [lemOfActive]
  rw [hext, hlcp_f]
  ext <;> dsimp only <;> omega

/-- Decidability of `IsLongLEM` via its finite exact-match and boundary characterization. -/
private local instance instDecidableIsLongLEM (P T : List α) (L i i' k : ℕ) :
    Decidable (IsLongLEM P T L i i' k) :=
  decidable_of_iff
    ((0 < k ∧ i + k ≤ P.length ∧ i' + k ≤ T.length ∧ (P.drop i).take k = (T.drop i').take k) ∧
      (i = 0 ∨ i' = 0 ∨ P[i - 1]? ≠ T[i' - 1]?) ∧
      (i + k = P.length ∨ i' + k = T.length ∨ P[i + k]? ≠ T[i' + k]?) ∧
      L ≤ k)
    (by
      rw [isLongLEM_iff, isLEM_iff, isExactMatch_iff]
      tauto)

/-- Finite set of all `L`-long LEMs `(i, i', k)` of `P` with respect to `T`. -/
def longLEMSet (P T : List α) (L : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (P.length + 1) ×ˢ Finset.range (T.length + 1)) ×ˢ
      Finset.range (P.length + 1)).image (fun p => (p.1.1, p.1.2, p.2))
    |>.filter fun t => IsLongLEM P T L t.1 t.2.1 t.2.2

/-- Membership characterization of `longLEMSet`. -/
theorem mem_longLEMSet_iff {P T : List α} {L i i' k : ℕ} :
    (i, i', k) ∈ longLEMSet P T L ↔ IsLongLEM P T L i i' k := by
  rw [longLEMSet, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rw [isLongLEM_iff, isLEM_iff, isExactMatch_iff] at h
    obtain ⟨⟨⟨_, hiP, hiT, _⟩, _, _⟩, _⟩ := h
    rw [Finset.mem_image]
    refine ⟨((i, i'), k), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega

/-- Total number `occ` of `L`-long LEMs of `P` with respect to `T` (`main.tex:259`). -/
def longLEMCount (P T : List α) (L : ℕ) : ℕ :=
  (longLEMSet P T L).card

/-- Equation lemma for `longLEMCount`. -/
theorem longLEMCount_eq (P T : List α) (L : ℕ) :
    longLEMCount P T L = (longLEMSet P T L).card := by
  rfl

/-- `occ_{start, i}` (`main.tex:275`): number of `L`-long LEMs starting at pattern index `i`. -/
def occStartAt (P T : List α) (L i : ℕ) : ℕ :=
  ((longLEMSet P T L).filter fun t => t.1 = i).card

/-- Equation lemma for `occStartAt`. -/
theorem occStartAt_eq (P T : List α) (L i : ℕ) :
    occStartAt P T L i = ((longLEMSet P T L).filter fun t => t.1 = i).card := by
  rfl

/-- `occ_{end, g}` (`main.tex:275`): number of `L`-long LEMs with exclusive end `i + k = g`. -/
def occEndAt (P T : List α) (L g : ℕ) : ℕ :=
  ((longLEMSet P T L).filter fun t => t.1 + t.2.2 = g).card

/-- Equation lemma for `occEndAt`. -/
theorem occEndAt_eq (P T : List α) (L g : ℕ) :
    occEndAt P T L g = ((longLEMSet P T L).filter fun t => t.1 + t.2.2 = g).card := by
  rfl

/-- `∑_{i=0}^{m} occ_{start, i} = occ` (`main.tex:288`). -/
theorem sum_occStartAt_eq_longLEMCount (P T : List α) (L : ℕ) :
    ∑ i ∈ Finset.range (P.length + 1), occStartAt P T L i = longLEMCount P T L := by
  classical
  rw [longLEMCount]
  have hmaps : ∀ t ∈ longLEMSet P T L, t.1 ∈ Finset.range (P.length + 1) := by
    intro ⟨i, i', k⟩ ht
    have h := mem_longLEMSet_iff.mp ht
    have h1 := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
      ((isLongLEM_iff P T L i i' k).mp h).1).1).2.1
    exact Finset.mem_range.mpr (by dsimp only; omega)
  simpa only [occStartAt] using
    (Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ × ℕ × ℕ => t.1) hmaps).symm

/-- `∑_{g=L}^{m} occ_{end, g} = occ` (`main.tex:288`). -/
theorem sum_occEndAt_eq_longLEMCount (P T : List α) (L : ℕ) :
    ∑ f ∈ Finset.range (P.length + 1 - L), occEndAt P T L (f + L) = longLEMCount P T L := by
  classical
  rw [longLEMCount]
  by_cases hLm : L ≤ P.length
  · have hmaps : ∀ t ∈ longLEMSet P T L,
        t.1 + t.2.2 - L ∈ Finset.range (P.length + 1 - L) := by
      intro ⟨i, i', k⟩ ht
      have h := mem_longLEMSet_iff.mp ht
      have h1 := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
        ((isLongLEM_iff P T L i i' k).mp h).1).1).2.1
      have h2 := ((isLongLEM_iff P T L i i' k).mp h).2
      exact Finset.mem_range.mpr (by dsimp only; omega)
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun t : ℕ × ℕ × ℕ => t.1 + t.2.2 - L) hmaps
    rw [hfib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [occEndAt]
    congr 1; ext ⟨i, i', k⟩
    simp only [Finset.mem_filter, mem_longLEMSet_iff]
    constructor
    · rintro ⟨h, heq⟩
      have hLk := ((isLongLEM_iff P T L i i' k).mp h).2
      exact ⟨h, by omega⟩
    · rintro ⟨h, heq⟩
      have hLk := ((isLongLEM_iff P T L i i' k).mp h).2
      exact ⟨h, by omega⟩
  · have hemp : longLEMSet P T L = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ⟨i, i', k⟩ ht
      have h := mem_longLEMSet_iff.mp ht
      have h1 := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
        ((isLongLEM_iff P T L i i' k).mp h).1).1).2.1
      have h2 := ((isLongLEM_iff P T L i i' k).mp h).2
      omega
    have hzero : P.length + 1 - L = 0 := by omega
    rw [hemp, hzero, Finset.range_zero, Finset.sum_empty, Finset.card_empty]

/-- If `(P.drop f).take L` does not occur in `T`, then `occStartAt P T L f = 0` and
`occEndAt P T L (f + L) = 0`. -/
theorem occStartAt_and_occEndAt_eq_zero_of_no_occ (P T : List α) {L f : ℕ} (hL : 0 < L)
    (hf : f + L ≤ P.length)
    (hno : ∀ r < T.length, ¬ ((P.drop f).take L <+: T.drop (saVal T r))) :
    occStartAt P T L f = 0 ∧ occEndAt P T L (f + L) = 0 := by
  have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
  have hno_lcp : ∀ r < T.length, List.lcpLen (P.drop f) (T.drop (saVal T r)) < L := by
    intro r hr
    by_contra hge
    have hle := List.le_lcpLen_iff.mp (not_lt.mp hge)
    refine hno r hr ?_
    rw [List.prefix_iff_eq_take, hQ_len]
    exact hle.2.2
  constructor
  · rw [occStartAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨i, i', k⟩ ht heq
    dsimp only at heq; subst heq
    have h := mem_longLEMSet_iff.mp ht
    rw [isLongLEM_iff, isLEM_iff] at h
    obtain ⟨⟨hmatch, _, hright⟩, hLk⟩ := h
    have ⟨hk_pos, _, hiT, _⟩ := (isExactMatch_iff P T i i' k).mp hmatch
    have hi'_lt : i' < T.length := by omega
    have hlcp : List.lcpLen (P.drop i) (T.drop i') = k :=
      (isExactMatch_and_rightMax_iff_lcpLen P T hk_pos).mp ⟨hmatch, hright⟩
    have := hno_lcp (isaVal T i') (isaVal_lt T hi'_lt)
    rw [saVal_isaVal T hi'_lt, hlcp] at this
    omega
  · rw [occEndAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨i, i', k⟩ ht hend
    dsimp only at hend
    have h := mem_longLEMSet_iff.mp ht
    have hLk := ((isLongLEM_iff P T L i i' k).mp h).2
    have hiT := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
      ((isLongLEM_iff P T L i i' k).mp h).1).1).2.2.1
    have hif : i ≤ f := by omega
    have hs_lt : i' + (f - i) < T.length := by omega
    have ⟨_, hlcp⟩ := lemOfActive_eq_of_isLongLEM h hif (by omega)
    have := hno_lcp (isaVal T (i' + (f - i))) (isaVal_lt T hs_lt)
    rw [saVal_isaVal T hs_lt, hlcp] at this
    omega

/-- Exact characterization of `occ_{start, 0}` when `[b, e]` is the SA-interval of `P.take L`. -/
theorem occStartAt_zero_eq_card (P T : List α) {L b e : ℕ} (hL : 0 < L)
    (hLP : L ≤ P.length) (hbe : b ≤ e) (he : e < T.length)
    (hsa : ∀ r < T.length, (P.take L <+: T.drop (saVal T r) ↔ b ≤ r ∧ r ≤ e)) :
    occStartAt P T L 0 = e - b + 1 := by
  classical
  rw [occStartAt]
  have hQ_len : (P.take L).length = L := List.length_take_of_le hLP
  have hcard : ((longLEMSet P T L).filter fun t => t.1 = 0).card = (Finset.Icc b e).card := by
    refine (Finset.card_bij
      (fun (r : ℕ) _ => (0, saVal T r, List.lcpLen P (T.drop (saVal T r)))) ?_ ?_ ?_).symm
    · intro r hr
      obtain ⟨hrb, hre⟩ := Finset.mem_Icc.mp hr
      have hr_lt : r < T.length := lt_of_le_of_lt hre he
      have hpref : P.take L <+: T.drop (saVal T r) := (hsa r hr_lt).mpr ⟨hrb, hre⟩
      have hlcp_ge : L ≤ List.lcpLen P (T.drop (saVal T r)) := by
        rw [List.le_lcpLen_iff]
        refine ⟨hLP, by have := hpref.length_le; rwa [hQ_len] at this, ?_⟩
        exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hQ_len])
      have ⟨hmatch, hrmax⟩ :=
        (isExactMatch_and_rightMax_iff_lcpLen P T (i := 0) (i' := saVal T r)
          (by omega : 0 < List.lcpLen P (T.drop (saVal T r)))).mpr (by simp)
      simp only [Finset.mem_filter, mem_longLEMSet_iff, isLongLEM_iff, isLEM_iff]
      exact ⟨⟨⟨hmatch, Or.inl trivial, hrmax⟩, hlcp_ge⟩, trivial⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := congrArg (fun p => p.2.1) heq; dsimp only at h1
      exact saVal_inj T (lt_of_le_of_lt (Finset.mem_Icc.mp hr₁).2 he)
        (lt_of_le_of_lt (Finset.mem_Icc.mp hr₂).2 he) h1
    · intro ⟨i, i', k⟩ ht
      simp only [Finset.mem_filter, mem_longLEMSet_iff] at ht
      obtain ⟨hlem, hi0⟩ := ht
      subst hi0
      rw [isLongLEM_iff, isLEM_iff] at hlem
      obtain ⟨⟨hmatch, _, hright⟩, hLk⟩ := hlem
      have ⟨hk_pos, _, hiT, _⟩ := (isExactMatch_iff P T 0 i' k).mp hmatch
      have hi'_lt : i' < T.length := by omega
      have hlcp : List.lcpLen P (T.drop i') = k := by
        simpa using (isExactMatch_and_rightMax_iff_lcpLen P T hk_pos).mp ⟨hmatch, hright⟩
      set r := isaVal T i'
      have hr_lt : r < T.length := isaVal_lt T hi'_lt
      have hsr : saVal T r = i' := saVal_isaVal T hi'_lt
      have hpref : P.take L <+: T.drop (saVal T r) := by
        rw [hsr]
        have hle := List.le_lcpLen_iff.mp (hlcp ▸ hLk)
        rw [List.prefix_iff_eq_take, hQ_len]
        exact hle.2.2
      obtain ⟨hrb, hre⟩ := (hsa r hr_lt).mp hpref
      exact ⟨r, Finset.mem_Icc.mpr ⟨hrb, hre⟩, by simp only [hsr, hlcp]⟩
  rw [hcard, Nat.card_Icc]; omega

/-- Exact characterization of `occ_{start, f + 1}` via `nonMatchCount` on the SA-interval of
`P[f + 1 .. f + 1 + L)`. -/
theorem occStartAt_succ_eq_nonMatchCount {T : List α} (hT : IsSentinelTerminated T)
    {P : List α} (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) {L f b e : ℕ}
    (hL : 0 < L) (hf : f + 1 + L ≤ P.length) (hbe : b ≤ e) (he : e < T.length)
    (hsa : ∀ r < T.length, ((P.drop (f + 1)).take L <+: T.drop (saVal T r) ↔ b ≤ r ∧ r ≤ e)) :
    occStartAt P T L (f + 1) = nonMatchCount T b e (P[f]'(by omega)) := by
  classical
  rw [occStartAt, nonMatchCount_eq]
  have hcf : P[f]'(by omega) ≠ sentinelChar T hT := hP _ (List.getElem_mem (by omega))
  refine (Finset.card_bij
    (fun (r : ℕ) _ => (f + 1, saVal T r, List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r))))
    ?_ ?_ ?_).symm
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hrb, hre⟩, hne⟩ := hr
    have hr_lt : r < T.length := lt_of_le_of_lt hre he
    simp only [hr_lt, ↓reduceDIte] at hne
    have hpref : (P.drop (f + 1)).take L <+: T.drop (saVal T r) := (hsa r hr_lt).mpr ⟨hrb, hre⟩
    have hlen_Q : ((P.drop (f + 1)).take L).length = L :=
      List.length_take_of_le (by simp; omega)
    have hlcp_ge : L ≤ List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r)) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by have := hpref.length_le; rw [hlen_Q] at this; exact this, ?_⟩
      exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hlen_Q])
    have ⟨hmatch, hrmax⟩ :=
      (isExactMatch_and_rightMax_iff_lcpLen P T (i := f + 1) (i' := saVal T r)
        (by omega : 0 < List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r)))).mpr rfl
    have hleft : f + 1 = 0 ∨ saVal T r = 0 ∨ P[f + 1 - 1]? ≠ T[saVal T r - 1]? := by
      by_cases hs0 : saVal T r = 0
      · exact Or.inr (Or.inl hs0)
      · right; right
        have hs_lt : saVal T r - 1 < T.length := by have := saVal_lt T hr_lt; omega
        rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem hs_lt]
        intro hopt
        have hbw := getElem_bwtLast_eq hT hr_lt
        simp only [hs0, ↓reduceIte] at hbw
        exact hne (hbw.trans (Option.some.inj hopt).symm)
    simp only [Finset.mem_filter, mem_longLEMSet_iff, isLongLEM_iff, isLEM_iff]
    exact ⟨⟨⟨hmatch, hleft, hrmax⟩, hlcp_ge⟩, trivial⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
    have h1 := congrArg (fun t => t.2.1) heq
    dsimp only at h1
    exact saVal_inj T (lt_of_le_of_lt hr₁.1.2 he) (lt_of_le_of_lt hr₂.1.2 he) h1
  · intro ⟨i, i', k⟩ ht
    simp only [Finset.mem_filter, mem_longLEMSet_iff] at ht
    obtain ⟨hlem, hi_eq⟩ := ht
    subst hi_eq
    rw [isLongLEM_iff, isLEM_iff] at hlem
    obtain ⟨⟨hmatch, hleft, hright⟩, hLk⟩ := hlem
    have ⟨hk_pos, _, hiT, _⟩ := (isExactMatch_iff P T (f + 1) i' k).mp hmatch
    have hi'_lt : i' < T.length := by omega
    have hlcp : List.lcpLen (P.drop (f + 1)) (T.drop i') = k :=
      (isExactMatch_and_rightMax_iff_lcpLen P T hk_pos).mp ⟨hmatch, hright⟩
    set r := isaVal T i'
    have hr_lt : r < T.length := isaVal_lt T hi'_lt
    have hsr : saVal T r = i' := saVal_isaVal T hi'_lt
    have hpref : (P.drop (f + 1)).take L <+: T.drop (saVal T r) := by
      rw [hsr]
      have hle := List.le_lcpLen_iff.mp (hlcp ▸ hLk)
      rw [List.prefix_iff_eq_take, List.length_take_of_le (by simp; omega)]
      exact hle.2.2
    obtain ⟨hrb, hre⟩ := (hsa r hr_lt).mp hpref
    have hne : (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr_lt) ≠ P[f]'(by omega) := by
      by_cases hi'0 : i' = 0
      · have hsent := (bwtLast_eq_sentinel_iff hT hr_lt).mpr (hsr.trans hi'0)
        rw [hsent]; exact hcf.symm
      · have hbw := getElem_bwtLast_eq hT hr_lt
        simp only [hsr, hi'0, ↓reduceIte] at hbw
        rcases hleft with h0 | h0 | hdiff
        · omega
        · exact (hi'0 h0).elim
        · rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega)] at hdiff
          rw [hbw]
          exact fun h => hdiff (congrArg some h.symm)
    refine ⟨r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, hr_lt, ↓reduceDIte]
      exact ⟨⟨hrb, hre⟩, hne⟩
    · simp only [hsr, hlcp]

/-- Exact characterization of `occ_{end, f + L}` as the number of SA rows `r` whose suffix has
`lcpLen (P.drop f) (T.drop (SA[r])) = L` (`main.tex:281`). -/
theorem occEndAt_eq_card_lcp_eq (P T : List α) {L f : ℕ} (hL : 0 < L) (hf : f + L ≤ P.length) :
    occEndAt P T L (f + L) =
      ((Finset.range T.length).filter fun r =>
        List.lcpLen (P.drop f) (T.drop (saVal T r)) = L).card := by
  classical
  rw [occEndAt]
  refine (Finset.card_bij (fun (r : ℕ) _ => lemOfActive P T f (saVal T r)) ?_ ?_ ?_).symm
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hsl : saVal T r < T.length := saVal_lt T hr.1
    have hspec := lemOfActive_spec P T hL (by omega) (le_of_lt hsl) (le_of_eq hr.2.symm)
    dsimp only at hspec
    obtain ⟨hlem, _, _, _, hend⟩ := hspec
    rw [Finset.mem_filter]
    refine ⟨mem_longLEMSet_iff.mpr hlem, ?_⟩
    rw [hend, hr.2]
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hs1 : saVal T r₁ < T.length := saVal_lt T hr₁.1
    have hs2 : saVal T r₂ < T.length := saVal_lt T hr₂.1
    have h1 := lemOfActive_spec P T hL (by omega) (le_of_lt hs1) (le_of_eq hr₁.2.symm)
    have h2 := lemOfActive_spec P T hL (by omega) (le_of_lt hs2) (le_of_eq hr₂.2.symm)
    dsimp only at h1 h2
    have hm1 : (lemOfActive P T f (saVal T r₁)).1 = (lemOfActive P T f (saVal T r₂)).1 :=
      congrArg Prod.fst heq
    have hm2 : (lemOfActive P T f (saVal T r₁)).2.1 = (lemOfActive P T f (saVal T r₂)).2.1 :=
      congrArg (fun x => x.2.1) heq
    have hsa_eq : saVal T r₁ = saVal T r₂ := by omega
    exact saVal_inj T hr₁.1 hr₂.1 hsa_eq
  · intro ⟨i, i', k⟩ ht
    simp only [Finset.mem_filter, mem_longLEMSet_iff] at ht
    obtain ⟨hlem, hend⟩ := ht
    have hLk := ((isLongLEM_iff P T L i i' k).mp hlem).2
    have hmatch := ((isLEM_iff P T i i' k).mp ((isLongLEM_iff P T L i i' k).mp hlem).1).1
    have hiT := ((isExactMatch_iff P T i i' k).mp hmatch).2.2.1
    have hif : i ≤ f := by omega
    have hs_lt : i' + (f - i) < T.length := by omega
    obtain ⟨hlem_eq, hlcp_eq⟩ := lemOfActive_eq_of_isLongLEM hlem hif (by omega)
    set r := isaVal T (i' + (f - i))
    have hr_lt : r < T.length := isaVal_lt T hs_lt
    have hsr : saVal T r = i' + (f - i) := saVal_isaVal T hs_lt
    refine ⟨r, ?_, by rw [hsr, hlem_eq]⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hr_lt, by rw [hsr, hlcp_eq]; omega⟩

/-! ## Dynamic Dictionary Encoding and Invariant (`main.tex:277`) -/

/-- Diagonal key `sa + m - f ∈ Fin (m + n)` encoding the signed diagonal `SA[a] - f`
(`main.tex:277`). -/
def diagKey (m n sa f : ℕ) (hsa : sa < n) (hf : f ≤ m) : Fin (m + n) :=
  ⟨sa + m - f, by omega⟩

/-- Value formula for `diagKey`. -/
theorem diagKey_val (m n sa f : ℕ) (hsa : sa < n) (hf : f ≤ m) :
    (diagKey m n sa f hsa hf).1 = sa + m - f := by
  rfl

/-- Shift-invariance of the diagonal key: `diagKey m n (sa - 1) f = diagKey m n sa (f + 1)`. -/
theorem diagKey_pred_eq_succ {m n sa f : ℕ} (hsa0 : 0 < sa) (hsa : sa < n) (hf : f + 1 ≤ m) :
    diagKey m n (sa - 1) f (by omega) (by omega) = diagKey m n sa (f + 1) hsa hf := by
  ext; simp only [diagKey_val]; omega

/-- Injectivity of `sa ↦ diagKey m n sa f` for fixed `f`. -/
theorem diagKey_inj_sa {m n sa₁ sa₂ f : ℕ} (h1 : sa₁ < n) (h2 : sa₂ < n) (hf : f ≤ m)
    (heq : diagKey m n sa₁ f h1 hf = diagKey m n sa₂ f h2 hf) : sa₁ = sa₂ := by
  have := congrArg Fin.val heq
  simp only [diagKey_val] at this
  omega

/-- Count of `.insert` operations in a `Dynamic.Op` trace. -/
def countInserts {U : ℕ} : List (Dynamic.Op U) → ℕ
  | [] => 0
  | .insert _ _ :: os => countInserts os + 1
  | _ :: os => countInserts os

/-- Count of `.query` operations in a `Dynamic.Op` trace. -/
def countQueries {U : ℕ} : List (Dynamic.Op U) → ℕ
  | [] => 0
  | .query _ :: os => countQueries os + 1
  | _ :: os => countQueries os

/-- Count of `.delete` operations in a `Dynamic.Op` trace. -/
def countDeletes {U : ℕ} : List (Dynamic.Op U) → ℕ
  | [] => 0
  | .delete _ :: os => countDeletes os + 1
  | _ :: os => countDeletes os

/-- `countInserts [] = 0`. -/
theorem countInserts_nil {U : ℕ} : countInserts ([] : List (Dynamic.Op U)) = 0 := by rfl

/-- `countQueries [] = 0`. -/
theorem countQueries_nil {U : ℕ} : countQueries ([] : List (Dynamic.Op U)) = 0 := by rfl

/-- `countDeletes [] = 0`. -/
theorem countDeletes_nil {U : ℕ} : countDeletes ([] : List (Dynamic.Op U)) = 0 := by rfl

/-- `countInserts (.insert k v :: os) = countInserts os + 1`. -/
theorem countInserts_cons_insert {U : ℕ} (k : Fin U) (v : ℕ) (os : List (Dynamic.Op U)) :
    countInserts (.insert k v :: os) = countInserts os + 1 := by rfl

/-- `countInserts (.query k :: os) = countInserts os`. -/
theorem countInserts_cons_query {U : ℕ} (k : Fin U) (os : List (Dynamic.Op U)) :
    countInserts (.query k :: os) = countInserts os := by rfl

/-- `countInserts (.delete k :: os) = countInserts os`. -/
theorem countInserts_cons_delete {U : ℕ} (k : Fin U) (os : List (Dynamic.Op U)) :
    countInserts (.delete k :: os) = countInserts os := by rfl

/-- `countQueries (.insert k v :: os) = countQueries os`. -/
theorem countQueries_cons_insert {U : ℕ} (k : Fin U) (v : ℕ) (os : List (Dynamic.Op U)) :
    countQueries (.insert k v :: os) = countQueries os := by rfl

/-- `countQueries (.query k :: os) = countQueries os + 1`. -/
theorem countQueries_cons_query {U : ℕ} (k : Fin U) (os : List (Dynamic.Op U)) :
    countQueries (.query k :: os) = countQueries os + 1 := by rfl

/-- `countQueries (.delete k :: os) = countQueries os`. -/
theorem countQueries_cons_delete {U : ℕ} (k : Fin U) (os : List (Dynamic.Op U)) :
    countQueries (.delete k :: os) = countQueries os := by rfl

/-- `countDeletes (.insert k v :: os) = countDeletes os`. -/
theorem countDeletes_cons_insert {U : ℕ} (k : Fin U) (v : ℕ) (os : List (Dynamic.Op U)) :
    countDeletes (.insert k v :: os) = countDeletes os := by rfl

/-- `countDeletes (.query k :: os) = countDeletes os`. -/
theorem countDeletes_cons_query {U : ℕ} (k : Fin U) (os : List (Dynamic.Op U)) :
    countDeletes (.query k :: os) = countDeletes os := by rfl

/-- `countDeletes (.delete k :: os) = countDeletes os + 1`. -/
theorem countDeletes_cons_delete {U : ℕ} (k : Fin U) (os : List (Dynamic.Op U)) :
    countDeletes (.delete k :: os) = countDeletes os + 1 := by rfl

/-- Additivity of `countInserts` over list append. -/
theorem countInserts_append {U : ℕ} (a b : List (Dynamic.Op U)) :
    countInserts (a ++ b) = countInserts a + countInserts b := by
  induction a with
  | nil => simp [countInserts]
  | cons o os ih => cases o <;> simp [countInserts, ih, Nat.add_right_comm]

/-- Additivity of `countQueries` over list append. -/
theorem countQueries_append {U : ℕ} (a b : List (Dynamic.Op U)) :
    countQueries (a ++ b) = countQueries a + countQueries b := by
  induction a with
  | nil => simp [countQueries]
  | cons o os ih => cases o <;> simp [countQueries, ih, Nat.add_right_comm]

/-- Additivity of `countDeletes` over list append. -/
theorem countDeletes_append {U : ℕ} (a b : List (Dynamic.Op U)) :
    countDeletes (a ++ b) = countDeletes a + countDeletes b := by
  induction a with
  | nil => simp [countDeletes]
  | cons o os ih => cases o <;> simp [countDeletes, ih, Nat.add_right_comm]

/-- Every `Dynamic.Op` trace decomposes cleanly into inserts, queries, and deletes. -/
theorem length_eq_counts {U : ℕ} (ops : List (Dynamic.Op U)) :
    ops.length = countInserts ops + countQueries ops + countDeletes ops := by
  induction ops with
  | nil => simp [countInserts, countQueries, countDeletes]
  | cons o os ih => cases o <;> simp [countInserts, countQueries, countDeletes, ih] <;> omega

/-- Partial dictionary invariant at pattern index `f` over an active set `R ⊆ [0, n)` of SA rows:
`dict` stores **exactly** the diagonal keys `diagKey m n (SA[r]) f` for `r ∈ R`, each mapped to
`f + lcpLen (P.drop f) (T.drop (SA[r]))` (`main.tex:277`). -/
def DictInvOn (P T : List α) (f : ℕ) (hf : f ≤ P.length) (R : ℕ → Prop)
    (dict : Dictionary.State (P.length + T.length)) : Prop :=
  ∀ u : Fin (P.length + T.length),
    (∀ r (hr : r < T.length), R r →
        u = diagKey P.length T.length (saVal T r) f (saVal_lt T hr) hf →
      dict u = some (f + List.lcpLen (P.drop f) (T.drop (saVal T r)))) ∧
    ((∀ r (hr : r < T.length), R r →
        u ≠ diagKey P.length T.length (saVal T r) f (saVal_lt T hr) hf) →
      dict u = none)

/-- Unfolding lemma for `DictInvOn`. -/
theorem dictInvOn_iff (P T : List α) (f : ℕ) (hf : f ≤ P.length) (R : ℕ → Prop)
    (dict : Dictionary.State (P.length + T.length)) :
    DictInvOn P T f hf R dict ↔
      ∀ u : Fin (P.length + T.length),
        (∀ r (hr : r < T.length), R r →
            u = diagKey P.length T.length (saVal T r) f (saVal_lt T hr) hf →
          dict u = some (f + List.lcpLen (P.drop f) (T.drop (saVal T r)))) ∧
        ((∀ r (hr : r < T.length), R r →
            u ≠ diagKey P.length T.length (saVal T r) f (saVal_lt T hr) hf) →
          dict u = none) :=
  Iff.rfl

/-- The empty dictionary satisfies `DictInvOn` over the empty predicate. -/
theorem dictInvOn_empty (P T : List α) (f : ℕ) (hf : f ≤ P.length) :
    DictInvOn P T f hf (fun _ => False) (Dictionary.empty (P.length + T.length)) := by
  intro u
  exact ⟨fun _ _ h => h.elim, fun _ => rfl⟩

/-- Extensional congruence for `DictInvOn` with respect to the active row predicate `R`. -/
theorem dictInvOn_congr {P T : List α} {f : ℕ} {hf : f ≤ P.length} {R₁ R₂ : ℕ → Prop}
    {dict : Dictionary.State (P.length + T.length)}
    (h : DictInvOn P T f hf R₁ dict) (hiff : ∀ r, r < T.length → (R₁ r ↔ R₂ r)) :
    DictInvOn P T f hf R₂ dict := by
  intro u
  exact ⟨fun r hr hR2 hu => (h u).1 r hr ((hiff r hr).mpr hR2) hu,
    fun hno => (h u).2 fun r hr hR1 => hno r hr ((hiff r hr).mp hR1)⟩

/-- If `DictInvOn P T f hf R dict` holds and `R` is empty on `[0, n)`, then `dict` is
`Dictionary.empty`. -/
theorem dictInvOn_eq_empty_of_false {P T : List α} {f : ℕ} {hf : f ≤ P.length} {R : ℕ → Prop}
    {dict : Dictionary.State (P.length + T.length)}
    (h : DictInvOn P T f hf R dict) (hno : ∀ r, r < T.length → ¬ R r) :
    dict = Dictionary.empty (P.length + T.length) := by
  funext u
  exact (h u).2 fun r hr hR => (hno r hr hR).elim

/-- Deleting a single row `r₀` from `dict` preserves `DictInvOn` with `r₀` removed. -/
theorem dictInvOn_delete {P T : List α} {f : ℕ} {hf : f ≤ P.length} {R : ℕ → Prop}
    {dict : Dictionary.State (P.length + T.length)} (hinv : DictInvOn P T f hf R dict)
    {r₀ : ℕ} (hr₀ : r₀ < T.length) :
    DictInvOn P T f hf (fun r => R r ∧ r ≠ r₀)
      (Function.update dict
        (diagKey P.length T.length (saVal T r₀) f (saVal_lt T hr₀) hf) none) := by
  intro u
  set key := diagKey P.length T.length (saVal T r₀) f (saVal_lt T hr₀) hf
  constructor
  · intro t ht ⟨hRt, htr⟩ hu
    have hne_u : u ≠ key := by
      intro hEq
      have h1 := diagKey_inj_sa (saVal_lt T ht) (saVal_lt T hr₀) hf (hu.symm.trans hEq)
      exact htr (saVal_inj T ht hr₀ h1)
    rw [Function.update_of_ne hne_u]
    exact (hinv u).1 t ht hRt hu
  · intro hno
    by_cases huk : u = key
    · subst huk; simp
    · rw [Function.update_of_ne huk]
      refine (hinv u).2 fun t ht hRt hu => ?_
      by_cases htr : t = r₀
      · subst htr; exact huk hu
      · exact hno t ht ⟨hRt, htr⟩ hu

/-- Inserting a single row `r₀` with value `f + lcpLen (P.drop f) (T.drop (SA[r₀]))` preserves
`DictInvOn` with `r₀` added. -/
theorem dictInvOn_insert {P T : List α} {f : ℕ} {hf : f ≤ P.length} {R : ℕ → Prop}
    {dict : Dictionary.State (P.length + T.length)} (hinv : DictInvOn P T f hf R dict)
    {r₀ v : ℕ} (hr₀ : r₀ < T.length)
    (hv : v = f + List.lcpLen (P.drop f) (T.drop (saVal T r₀))) :
    DictInvOn P T f hf (fun r => r = r₀ ∨ R r)
      (Function.update dict (diagKey P.length T.length (saVal T r₀) f (saVal_lt T hr₀) hf)
        (some v)) := by
  intro u
  set key := diagKey P.length T.length (saVal T r₀) f (saVal_lt T hr₀) hf
  constructor
  · intro t ht hRt hu
    by_cases htr : t = r₀
    · subst htr
      rw [hu, Function.update_self, hv]
    · have hne_u : u ≠ key := by
        intro hEq
        have h1 := diagKey_inj_sa (saVal_lt T ht) (saVal_lt T hr₀) hf (hu.symm.trans hEq)
        exact htr (saVal_inj T ht hr₀ h1)
      rw [Function.update_of_ne hne_u]
      exact (hinv u).1 t ht (hRt.resolve_left htr) hu
  · intro hno
    have huk : u ≠ key := fun hEq => hno r₀ hr₀ (Or.inl rfl) hEq
    rw [Function.update_of_ne huk]
    exact (hinv u).2 fun t ht hRt => hno t ht (Or.inr hRt)

/-- **Zero-cost diagonal shift**: if every row `r` in `R1` has `(bwtLast T)[r] = P[f]` (where
`P[f]` is not the sentinel character), then the *exact same* dictionary `dict` satisfies
`DictInvOn` at pattern index `f` over the `LF`-image `{lfMap T r | r ∈ R1}` (`main.tex:277`). -/
theorem dictInvOn_shift_left {T : List α} (hT : IsSentinelTerminated T)
    {P : List α} {f : ℕ} (hf1 : f + 1 ≤ P.length)
    (hcf : P[f]'(by omega) ≠ sentinelChar T hT)
    {R1 : ℕ → Prop} {dict : Dictionary.State (P.length + T.length)}
    (hinv : DictInvOn P T (f + 1) hf1 R1 dict)
    (hchar : ∀ r (hr : r < T.length), R1 r →
      (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = P[f]'(by omega)) :
    DictInvOn P T f (by omega)
      (fun r' => ∃ r, ∃ _ : r < T.length, R1 r ∧ r' = lfMap (bwtLast T) r) dict := by
  have hstep : ∀ r (hr : r < T.length), R1 r →
      0 < saVal T r ∧
      saVal T (lfMap (bwtLast T) r) = saVal T r - 1 ∧
      f + List.lcpLen (P.drop f) (T.drop (saVal T (lfMap (bwtLast T) r))) =
        (f + 1) + List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r)) := by
    intro r hr hRr
    have hbw := getElem_bwtLast_eq hT hr
    have hbc := hchar r hr hRr
    have hsa0 : 0 < saVal T r := by
      by_contra hle
      have h0 : saVal T r = 0 := by omega
      have hsent := (bwtLast_eq_sentinel_iff hT hr).mpr h0
      exact hcf (hbc.symm.trans hsent)
    have hlf_sa : saVal T (lfMap (bwtLast T) r) = saVal T r - 1 := by
      have h := saVal_lfMap_eq hT hr
      have hne : saVal T r ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at h
      exact h
    have hne : saVal T r ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hbw
    have hs1_lt : saVal T r - 1 < T.length := by have := saVal_lt T hr; omega
    have hdropP : P.drop f = P[f]'(by omega) :: P.drop (f + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hdropT : T.drop (saVal T r - 1) = T[saVal T r - 1]'hs1_lt :: T.drop (saVal T r) := by
      have h := List.drop_eq_getElem_cons hs1_lt
      rwa [Nat.sub_add_cancel hsa0] at h
    have hlcp : List.lcpLen (P.drop f) (T.drop (saVal T (lfMap (bwtLast T) r))) =
        1 + List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r)) := by
      rw [hlf_sa, hdropP, hdropT, ← hbw, hbc, List.lcpLen_cons_cons_self]
      omega
    exact ⟨hsa0, hlf_sa, by omega⟩
  intro u
  constructor
  · rintro r' hr' ⟨r, hr, hRr, rfl⟩ hu
    obtain ⟨hsa0, hlf_sa, hlcp_eq⟩ := hstep r hr hRr
    have hs_lt : saVal T r < T.length := saVal_lt T hr
    have hu' : u = diagKey P.length T.length (saVal T r) (f + 1) hs_lt hf1 := by
      rw [hu]
      have h1 : diagKey P.length T.length (saVal T (lfMap (bwtLast T) r)) f
            (saVal_lt T hr') (by omega) =
          diagKey P.length T.length (saVal T r - 1) f (by omega) (by omega) := by
        ext; simp only [diagKey_val, hlf_sa]
      exact h1.trans (diagKey_pred_eq_succ hsa0 hs_lt hf1)
    rw [(hinv u).1 r hr hRr hu', hlcp_eq]
  · intro hno
    refine (hinv u).2 fun r hr hRr hu => ?_
    obtain ⟨hsa0, hlf_sa, _⟩ := hstep r hr hRr
    have hs_lt : saVal T r < T.length := saVal_lt T hr
    have hlf_lt : lfMap (bwtLast T) r < T.length := lfMap_bwtLast_lt' hT hr
    refine hno (lfMap (bwtLast T) r) hlf_lt ⟨r, hr, hRr, rfl⟩ ?_
    rw [hu]
    symm
    have h1 : diagKey P.length T.length (saVal T (lfMap (bwtLast T) r)) f
          (saVal_lt T hlf_lt) (by omega) =
        diagKey P.length T.length (saVal T r - 1) f (by omega) (by omega) := by
      ext; simp only [diagKey_val, hlf_sa]
    exact h1.trans (diagKey_pred_eq_succ hsa0 hs_lt hf1)

/-- Whenever `dict` satisfies `DictInvOn P T f hf R` where every `r` in `R` has
`L ≤ lcpLen (P.drop f) (T.drop (SA[r]))`, and `r₀ < T.length` also satisfies `L ≤ lcpLen` with
`¬ R r₀`, then `(dom dict).card < longLEMCount P T L` (justifying every `.insert` admissibility
for `Dynamic.spec (P.length + T.length) (P.length + 1) occ`). -/
theorem card_dom_lt_longLEMCount_of_dictInvOn {P T : List α} {L f : ℕ} (hL : 0 < L)
    (hf : f ≤ P.length) {R : ℕ → Prop} {dict : Dictionary.State (P.length + T.length)}
    (hinv : DictInvOn P T f hf R dict)
    (hR_lcp : ∀ r, r < T.length → R r → L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)))
    {r₀ : ℕ} (hr₀ : r₀ < T.length) (hnotR : ¬ R r₀)
    (hlcp₀ : L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r₀))) :
    (Dictionary.dom dict).card < longLEMCount P T L := by
  classical
  have hdom_ex : ∀ u ∈ Dictionary.dom dict,
      ∃ r, ∃ hr : r < T.length, R r ∧
        u = diagKey P.length T.length (saVal T r) f (saVal_lt T hr) hf := by
    intro u hu
    rw [Dictionary.mem_dom_iff_isSome] at hu
    by_contra hno
    push Not at hno
    have hnone := (hinv u).2 hno
    simp [hnone] at hu
  let g : Fin (P.length + T.length) → ℕ × ℕ × ℕ := fun u =>
    if h : u.1 + f ≥ P.length ∧ u.1 + f - P.length < T.length then
      lemOfActive P T f (u.1 + f - P.length)
    else (0, 0, 0)
  have hg_diag : ∀ r (hr : r < T.length),
      g (diagKey P.length T.length (saVal T r) f (saVal_lt T hr) hf) =
        lemOfActive P T f (saVal T r) := by
    intro r hr
    have hs := saVal_lt T hr
    have hval : (diagKey P.length T.length (saVal T r) f hs hf).1 = saVal T r + P.length - f :=
      diagKey_val _ _ _ _ _ _
    have hcond : (diagKey P.length T.length (saVal T r) f hs hf).1 + f ≥ P.length ∧
        (diagKey P.length T.length (saVal T r) f hs hf).1 + f - P.length < T.length := by
      omega
    have harg : (diagKey P.length T.length (saVal T r) f hs hf).1 + f - P.length = saVal T r := by
      omega
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hcond), harg]
  let lem₀ := lemOfActive P T f (saVal T r₀)
  have hlem₀_mem : lem₀ ∈ longLEMSet P T L := by
    rw [mem_longLEMSet_iff]
    exact (lemOfActive_spec P T hL hf (le_of_lt (saVal_lt T hr₀)) hlcp₀).1
  have hsub : insert lem₀ ((Dictionary.dom dict).image g) ⊆ longLEMSet P T L := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | himg
    · exact hlem₀_mem
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp himg
      obtain ⟨r, hr, hRr, rfl⟩ := hdom_ex u hu
      rw [hg_diag r hr, mem_longLEMSet_iff]
      exact (lemOfActive_spec P T hL hf (le_of_lt (saVal_lt T hr)) (hR_lcp r hr hRr)).1
  have hnot_in : lem₀ ∉ (Dictionary.dom dict).image g := by
    intro himg
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp himg
    obtain ⟨r, hr, hRr, rfl⟩ := hdom_ex u hu
    rw [hg_diag r hr] at heq
    have h1 := lemOfActive_spec P T hL hf (le_of_lt (saVal_lt T hr)) (hR_lcp r hr hRr)
    have h2 := lemOfActive_spec P T hL hf (le_of_lt (saVal_lt T hr₀)) hlcp₀
    dsimp only at h1 h2
    have hm1 : (lemOfActive P T f (saVal T r)).1 = (lemOfActive P T f (saVal T r₀)).1 :=
      congrArg Prod.fst heq
    have hm2 : (lemOfActive P T f (saVal T r)).2.1 = (lemOfActive P T f (saVal T r₀)).2.1 :=
      congrArg (fun p => p.2.1) heq
    have hsa_eq : saVal T r = saVal T r₀ := by omega
    have hr_eq : r = r₀ := saVal_inj T hr hr₀ hsa_eq
    exact hnotR (hr_eq ▸ hRr)
  have hinj : Set.InjOn g (Dictionary.dom dict : Set _) := by
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨r₁, hr₁, hR₁, rfl⟩ := hdom_ex u₁ hu₁
    obtain ⟨r₂, hr₂, hR₂, rfl⟩ := hdom_ex u₂ hu₂
    rw [hg_diag r₁ hr₁, hg_diag r₂ hr₂] at heq
    have h1 := lemOfActive_spec P T hL hf (le_of_lt (saVal_lt T hr₁)) (hR_lcp r₁ hr₁ hR₁)
    have h2 := lemOfActive_spec P T hL hf (le_of_lt (saVal_lt T hr₂)) (hR_lcp r₂ hr₂ hR₂)
    dsimp only at h1 h2
    have hm1 : (lemOfActive P T f (saVal T r₁)).1 = (lemOfActive P T f (saVal T r₂)).1 :=
      congrArg Prod.fst heq
    have hm2 : (lemOfActive P T f (saVal T r₁)).2.1 = (lemOfActive P T f (saVal T r₂)).2.1 :=
      congrArg (fun p => p.2.1) heq
    have hsa_eq : saVal T r₁ = saVal T r₂ := by omega
    ext; simp only [diagKey_val, hsa_eq]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injOn hinj] at hcard
  rw [longLEMCount]
  omega

/-- State bundle returned by each phase of long `sa_lcp`-interval advancement. -/
structure OutputRes (U : ℕ) where
  /-- Newly outputted `(i, i', k)` long LEM triples. -/
  matchesOut : List (ℕ × ℕ × ℕ)
  /-- Updated dynamic dictionary state. -/
  dict : Dictionary.State U
  /-- Dynamic dictionary operations executed (in execution order). -/
  ops : List (Dynamic.Op U)
  /-- Primitive (non-dictionary) step count. -/
  steps : ℕ

end CoreDefs

end Papers.arxiv_2505_15698
