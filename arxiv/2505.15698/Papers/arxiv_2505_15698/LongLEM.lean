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

public import Papers.arxiv_2505_15698.LongLEMOutput
public import Papers.arxiv_2505_15698.LongLEMExpand
public import Papers.arxiv_2505_15698.RankSelect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long `sa_lcp`-Interval Advancement and Full Long LEM Query Algorithms

Completes Sections 3.2.2, 3.3, and 4 of `arXiv:2505.15698` (`main.tex:258-298`):

* **Long `sa_lcp`-interval advancement** (`advanceLongSaLcp`, `advanceLongSaLcp_spec`,
  `main.tex:274-286`): combines Phase 1 (`outputLongLEMsAt`), `O(r_P)` extension
  (`extendSaLcpByRuns`), the zero-cost diagonal shift (`dictInvOn_shift_left`), the repaired
  `MS[f].len = L` fallback (invoked whenever `P[f..f+L]` is empty, fixing the missed empty-extension
  case in `main.tex:281-283`), and Phase 2 (`expandSaLcpInterval`).
* **Main long LEM query algorithm** (`queryLongLEMs`, `queryLongLEMs_correct`,
  `queryLongLEMs_complexity`, `main.tex:288`): outputs all `L`-long LEMs without duplicates,
  performs exactly `occ` inserts, `occ` queries, and `occ` deletes (`3 * occ` total) forming a
  valid history of `Cslib.DataStructure.Dictionary.Dynamic.spec (m + n) (m + 1) occ` with peak
  dictionary size `≤ occ`, uses `≤ 28 * m + 18 * occ + 6` primitive steps and `≤ 40 * r + occ`
  words of space, and yields both expected `O(m + occ)` (`queryLongLEMs_expected_time`) and
  parametric/deterministic `O(m + occ * t_dict)` (`queryLongLEMs_parametric_time`, specializing
  to `O(m + occ * √(log occ / log log occ))`).
* **Direct query without matching statistics** (`extendIntervalRS`, `queryLongLEMsWithoutMS`,
  `queryLongLEMsWithoutMS_correct`, `queryLongLEMsWithoutMS_complexity`, `main.tex:288, 291`):
  computes length-`L` fallback intervals via `L` calls to `extendSaLcpWithRankSelect`, achieving
  `O(m * L * t_RS + occ)` primitive steps (so `O(m * L * log log_w σ + occ)` expected time).
* **Matching-statistics composition corollaries** (`queryLongLEMs_with_ms_oracle`,
  `queryLongLEMs_uncompressed_linear`, `queryLongLEMs_block_tree`, `main.tex:105, 288, 297`).
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

section LongLEMQuery

variable {α : Type*} [LinearOrder α] {T : List α} {hT : IsSentinelTerminated T}

/-! ## Generic Length-`L` Fallback Witness and Unified Advancement Engine -/

/-- A single witness suffix `(row, suff, i, w, x)` for the length-`L` pattern window
`P[f .. f + L)`, together with its interval pointers in `OptBWTRL`. -/
abbrev FallbackWitness (idx : OptBWTRL T hT) :=
  ℕ × ℕ × Fin idx.lfDS.seq.k × Fin idx.phiDS.base.seq.k × Fin idx.phiInvDS.base.seq.k

/-- Validity of a length-`L` fallback oracle `fb`: whenever every suffix of `T` has
`lcpLen (P.drop f) (T.drop (SA[r])) ≤ L`, `fb f hf` returns `some (r0, sa0, i0, w0, x0)` iff
`(P.drop f).take L` occurs in `T` (in which case `(r0, sa0, i0, w0, x0)` is a valid witness),
using at most `fbSteps` primitive steps. -/
def ValidFallbackOracle (idx : OptBWTRL T hT) (P : List α) (L fbSteps : ℕ)
    (fb : (f : ℕ) → f + L ≤ P.length → Option (FallbackWitness idx) × ℕ) : Prop :=
  ∀ (f : ℕ) (hf : f + L ≤ P.length),
    (∀ r < T.length, List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L) →
    let res := fb f hf
    res.2 ≤ fbSteps ∧
      match res.1 with
      | none => ∀ r < T.length, ¬ ((P.drop f).take L <+: T.drop (saVal T r))
      | some (r0, sa0, i0, w0, x0) =>
        r0 < T.length ∧ sa0 = saVal T r0 ∧
          idx.lfDS.seq.p i0 ≤ r0 ∧ r0 < idx.lfDS.seq.pEnd i0 ∧
          idx.phiDS.base.seq.p w0 ≤ sa0 ∧ sa0 < idx.phiDS.base.seq.pEnd w0 ∧
          idx.phiInvDS.base.seq.p x0 ≤ sa0 ∧ sa0 < idx.phiInvDS.base.seq.pEnd x0 ∧
          (P.drop f).take L <+: T.drop (saVal T r0)

/-- State returned by one step of long `sa_lcp`-interval advancement (`main.tex:274-286`). -/
structure AdvanceRes (idx : OptBWTRL T hT) (U : ℕ) where
  /-- Updated balanced `sa_lcp`-interval for `P[f .. f + L)`, or `none` if it does not occur. -/
  iv : Option (SaLcpInterval idx)
  /-- Newly outputted `L`-long LEMs starting at `f + 1`. -/
  matchesOut : List (ℕ × ℕ × ℕ)
  /-- Updated dynamic dictionary state. -/
  dict : Dictionary.State U
  /-- Dynamic dictionary operations executed during this advancement step. -/
  ops : List (Dynamic.Op U)
  /-- Primitive (non-dictionary) step count for this advancement step. -/
  steps : ℕ

/-- Phase 1 + `O(r_P)` backward extension step of `advanceLongSaLcpCore`. -/
private def advancePhase1 (idx : OptBWTRL T hT) (P : List α) (L f : ℕ)
    (ivPrev : Option (SaLcpInterval idx)) (dict : Dictionary.State (P.length + T.length)) :
    Option (SaLcpInterval idx) × OutputRes (P.length + T.length) :=
  if h1 : f + 1 + L ≤ P.length then
    match ivPrev with
    | none => (none, ⟨[], dict, [], 0⟩)
    | some iv =>
      let c := P[f]'(by omega)
      let out := outputLongLEMsAt idx P (f + 1) (by omega) c iv dict
      let ext := extendSaLcpByRuns idx iv c
      (ext.1, ⟨out.matchesOut, out.dict, out.ops, out.steps + ext.2⟩)
  else
    (none, ⟨[], dict, [], 0⟩)

/-- Unified long `sa_lcp`-interval advancement parameterized by a length-`L` fallback oracle
`fb` (`main.tex:274-286`, incorporating the repaired empty-extension fallback). -/
def advanceLongSaLcpCore (idx : OptBWTRL T hT) (P : List α) (L : ℕ)
    (fb : (f : ℕ) → f + L ≤ P.length → Option (FallbackWitness idx) × ℕ)
    (f : ℕ) (hf : f + L ≤ P.length) (ivPrev : Option (SaLcpInterval idx))
    (dict : Dictionary.State (P.length + T.length)) : AdvanceRes idx (P.length + T.length) :=
  let phase1 := advancePhase1 idx P L f ivPrev dict
  let outRes := phase1.2
  match phase1.1 with
  | some ivHat =>
    let exp := expandSaLcpInterval idx P L f hf ivHat outRes.dict
    ⟨some exp.1, outRes.matchesOut, exp.2.1, outRes.ops ++ exp.2.2.1,
      outRes.steps + exp.2.2.2 + 1⟩
  | none =>
    let fbRes := fb f hf
    match fbRes.1 with
    | none =>
      ⟨none, outRes.matchesOut, outRes.dict, outRes.ops, outRes.steps + fbRes.2 + 1⟩
    | some (r0, sa0, i0, w0, x0) =>
      if hs0 : sa0 < T.length then
        let key0 := diagKey P.length T.length sa0 f hs0 (by omega)
        let op0 : Dynamic.Op (P.length + T.length) := .insert key0 (f + L)
        let dict0 := Function.update outRes.dict key0 (some (f + L))
        let iv0 : SaLcpInterval idx :=
          { b := r0, d := r0, e := r0, saB := sa0, saD := sa0, saE := sa0
            i := i0, j := i0, k := i0, v := w0, w := w0, x := x0, y := x0 }
        let exp := expandSaLcpInterval idx P L f hf iv0 dict0
        ⟨some exp.1, outRes.matchesOut, exp.2.1, outRes.ops ++ (op0 :: exp.2.2.1),
          outRes.steps + fbRes.2 + exp.2.2.2 + 2⟩
      else
        ⟨none, outRes.matchesOut, outRes.dict, outRes.ops, outRes.steps + fbRes.2 + 1⟩

omit [LinearOrder α] in
/-- Helper lemma: `P[f] :: (P.drop (f + 1)).take L = (P.drop f).take (L + 1)`. -/
private theorem cons_take_drop_succ (P : List α) {f L : ℕ} (hf : f < P.length) :
    P[f]'hf :: (P.drop (f + 1)).take L = (P.drop f).take (L + 1) := by
  rw [List.drop_eq_getElem_cons hf, List.take_succ_cons]

/-- Helper lemma: if `c ≠ sentinelChar T hT`, then `c :: Q` prefixes `T.drop (SA[r'])` iff `r'` is
the `LF`-image of a row `r` with `bwtLast[r] = c` whose suffix starts with `Q`. -/
private theorem cons_prefix_iff_exists_lfMap (hT : IsSentinelTerminated T)
    {c : α} (hc : c ≠ sentinelChar T hT) {Q : List α} {r' : ℕ} (hr' : r' < T.length) :
    c :: Q <+: T.drop (saVal T r') ↔
      ∃ r, ∃ hr : r < T.length,
        (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = c ∧
        Q <+: T.drop (saVal T r) ∧ r' = lfMap (bwtLast T) r := by
  constructor
  · intro hpref
    have hs'_lt : saVal T r' < T.length := saVal_lt T hr'
    have hs'_ne_last : saVal T r' ≠ T.length - 1 := by
      intro hlast
      have hdrop : T.drop (saVal T r') = [sentinelChar T hT] := by
        rw [hlast, List.drop_eq_getElem_cons (by have := hT.pos_length; omega),
          show T.length - 1 + 1 = T.length by have := hT.pos_length; omega, List.drop_length]
        have hsent : T[T.length - 1]'(by have := hT.pos_length; omega) = sentinelChar T hT := by
          have := (bwtLast_eq_sentinel_iff hT (isaVal_lt T hT.pos_length)).mpr
            (saVal_isaVal T hT.pos_length)
          have hbw := getElem_bwtLast_eq hT (isaVal_lt T hT.pos_length)
          simp only [saVal_isaVal T hT.pos_length, ↓reduceIte] at hbw
          exact hbw.symm.trans this
        rw [hsent]
      rw [hdrop, List.cons_prefix_cons] at hpref
      exact hc hpref.1
    have hs1_lt : saVal T r' + 1 < T.length := by omega
    let r := isaVal T (saVal T r' + 1)
    have hr : r < T.length := isaVal_lt T hs1_lt
    have hsr : saVal T r = saVal T r' + 1 := saVal_isaVal T hs1_lt
    have hlf_eq : r' = lfMap (bwtLast T) r := by
      refine saVal_inj T hr' (lfMap_bwtLast_lt' hT hr) ?_
      have h := saVal_lfMap_eq hT hr
      have hne : saVal T r ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at h
      omega
    rw [hlf_eq, cons_prefix_drop_saVal_lfMap_iff hT hc hr] at hpref
    exact ⟨r, hr, hpref.1, hpref.2, hlf_eq⟩
  · rintro ⟨r, hr, hbc, hQ, rfl⟩
    exact (cons_prefix_drop_saVal_lfMap_iff hT hc hr).mpr ⟨hbc, hQ⟩

/-- Helper lemma: for any valid SA-interval `[b, e]` of `(P.drop f).take L` and any sub-interval
`[bHat, eHat] ⊆ [b, e]` outside which `lcpLen ≤ L` and inside which `lcpLen > L`, the exact
number of suffixes with `lcpLen = L` equals `(bHat - b) + (e - eHat)`. -/
private theorem occEndAt_eq_expanded_diff (P T : List α) {L f b bHat eHat e : ℕ}
    (hL : 0 < L) (hf : f + L ≤ P.length)
    (hb : b ≤ bHat) (hbe : bHat ≤ eHat) (heHat : eHat ≤ e) (he : e < T.length)
    (hsa : ∀ r < T.length, ((P.drop f).take L <+: T.drop (saVal T r) ↔ b ≤ r ∧ r ≤ e))
    (hin : ∀ r, bHat ≤ r → r ≤ eHat → L < List.lcpLen (P.drop f) (T.drop (saVal T r)))
    (hout : ∀ r, r < T.length → ¬ (bHat ≤ r ∧ r ≤ eHat) →
      List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L) :
    occEndAt P T L (f + L) = (bHat - b) + (e - eHat) := by
  classical
  rw [occEndAt_eq_card_lcp_eq P T hL hf]
  have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
  have hset : ((Finset.range T.length).filter fun r =>
      List.lcpLen (P.drop f) (T.drop (saVal T r)) = L) =
      Finset.Ico b bHat ∪ Finset.Ioc eHat e := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨hr, hlcp⟩
      have hpref : (P.drop f).take L <+: T.drop (saVal T r) := by
        have hle := List.le_lcpLen_iff.mp (le_of_eq hlcp.symm)
        rw [List.prefix_iff_eq_take, hQ_len]
        exact hle.2.2
      obtain ⟨hbr, hre⟩ := (hsa r hr).mp hpref
      have hnot_in : ¬ (bHat ≤ r ∧ r ≤ eHat) := fun h => by have := hin r h.1 h.2; omega
      omega
    · intro hmem
      have hr : r < T.length := by omega
      have hpref : (P.drop f).take L <+: T.drop (saVal T r) := (hsa r hr).mpr (by omega)
      have hlcp_ge : L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by simp; omega, by have := hpref.length_le; rwa [hQ_len] at this, ?_⟩
        exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hQ_len])
      have hlcp_le : List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L := hout r hr (by omega)
      exact ⟨hr, le_antisymm hlcp_le hlcp_ge⟩
  rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun r h1 h2 => by
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega),
    Nat.card_Ico, Nat.card_Ioc]

/-- Helper lemma: when every suffix in `T` has `lcpLen ≤ L` and `[b, e]` is the SA-interval of
`(P.drop f).take L`, `occEndAt P T L (f + L) = e - b + 1`. -/
private theorem occEndAt_eq_interval_card (P T : List α) {L f b e : ℕ}
    (hL : 0 < L) (hf : f + L ≤ P.length) (hbe : b ≤ e) (he : e < T.length)
    (hsa : ∀ r < T.length, ((P.drop f).take L <+: T.drop (saVal T r) ↔ b ≤ r ∧ r ≤ e))
    (hall_le : ∀ r < T.length, List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L) :
    occEndAt P T L (f + L) = e - b + 1 := by
  classical
  rw [occEndAt_eq_card_lcp_eq P T hL hf]
  have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
  have hset : ((Finset.range T.length).filter fun r =>
      List.lcpLen (P.drop f) (T.drop (saVal T r)) = L) = Finset.Icc b e := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hr, hlcp⟩
      have hpref : (P.drop f).take L <+: T.drop (saVal T r) := by
        have hle := List.le_lcpLen_iff.mp (le_of_eq hlcp.symm)
        rw [List.prefix_iff_eq_take, hQ_len]
        exact hle.2.2
      exact (hsa r hr).mp hpref
    · rintro ⟨h1, h2⟩
      have hr : r < T.length := lt_of_le_of_lt h2 he
      have hpref : (P.drop f).take L <+: T.drop (saVal T r) := (hsa r hr).mpr ⟨h1, h2⟩
      have hlcp_ge : L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by simp; omega, by have := hpref.length_le; rwa [hQ_len] at this, ?_⟩
        exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hQ_len])
      exact ⟨hr, le_antisymm (hall_le r hr) hlcp_ge⟩
  rw [hset, Nat.card_Icc]; omega

/-- Predicate capturing the invariant of an optional `SaLcpInterval` and `dict` for
`(P.drop f).take L`. -/
def IntervalDictInv (idx : OptBWTRL T hT) (P : List α) (L f : ℕ) (hf : f + L ≤ P.length)
    (ivOpt : Option (SaLcpInterval idx))
    (dict : Dictionary.State (P.length + T.length)) : Prop :=
  match ivOpt with
  | none =>
    (∀ r < T.length, ¬ ((P.drop f).take L <+: T.drop (saVal T r))) ∧
      dict = Dictionary.empty (P.length + T.length)
  | some iv =>
    iv.Valid idx ((P.drop f).take L) ∧
      DictInvOn P T f (by omega) (fun r => iv.b ≤ r ∧ r ≤ iv.e) dict

/-- Helper lemma: converting `outputLongLEMsAt`'s membership characterization at `f + 1` into
exact `IsLongLEM P T L (f + 1) i' k` characterization. -/
private theorem mem_outputLongLEMsAt_iff_isLongLEM
    {P : List α} (hP : ∀ c ∈ P, c ≠ sentinelChar T hT)
    {L f b e : ℕ} (hL : 0 < L) (hf1 : f + 1 + L ≤ P.length) (he : e < T.length)
    (hsa : ∀ r < T.length,
      ((P.drop (f + 1)).take L <+: T.drop (saVal T r) ↔ b ≤ r ∧ r ≤ e))
    {out : List (ℕ × ℕ × ℕ)}
    (hmem : ∀ x, x ∈ out ↔ ∃ r, (b ≤ r ∧ r ≤ e ∧
      ∃ hr : r < T.length,
        (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ P[f]'(by omega)) ∧
      x = (f + 1, saVal T r, List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r)))) :
    ∀ i i' k, (i, i', k) ∈ out ↔ IsLongLEM P T L i i' k ∧ i = f + 1 := by
  have hcf : P[f]'(by omega) ≠ sentinelChar T hT := hP _ (List.getElem_mem (by omega))
  have hQ_len : ((P.drop (f + 1)).take L).length = L := List.length_take_of_le (by simp; omega)
  intro i i' k
  rw [hmem]
  constructor
  · rintro ⟨r, ⟨hrb, hre, hr_lt, hne⟩, heq⟩
    have hi : i = f + 1 := congrArg Prod.fst heq
    have hi' : i' = saVal T r := congrArg (fun p => p.2.1) heq
    have hk : k = List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r)) :=
      congrArg (fun p => p.2.2) heq
    subst hi; subst hi'; subst hk
    have hpref : (P.drop (f + 1)).take L <+: T.drop (saVal T r) := (hsa r hr_lt).mpr ⟨hrb, hre⟩
    have hlcp_ge : L ≤ List.lcpLen (P.drop (f + 1)) (T.drop (saVal T r)) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by have := hpref.length_le; rwa [hQ_len] at this, ?_⟩
      exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hQ_len])
    have ⟨hmatch, hrmax⟩ := (isExactMatch_and_rightMax_iff_lcpLen P T (i := f + 1)
      (i' := saVal T r) (by omega)).mpr rfl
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
    exact ⟨(isLongLEM_iff P T L _ _ _).mpr
      ⟨(isLEM_iff P T _ _ _).mpr ⟨hmatch, hleft, hrmax⟩, hlcp_ge⟩, rfl⟩
  · rintro ⟨hlem, rfl⟩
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
      rw [List.prefix_iff_eq_take, hQ_len]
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
    exact ⟨r, ⟨hrb, hre, hr_lt, hne⟩, by simp only [hsr, hlcp]⟩

/-- **Main specification of `advanceLongSaLcpCore`** (`main.tex:274-286`):
advances from `f + 1` to `f`, outputs every `L`-long LEM starting at `f + 1` with `Nodup`,
maintains `IntervalDictInv` and `Dynamic.spec` validity with capacity `occ`, executes exactly
`occEndAt (f + L)` inserts and `occStartAt (f + 1)` queries/deletes
(when `f + 1 + L ≤ m`, else `0`),
and uses at most `27 + fbSteps + 13 * occStartAt + 5 * occEndAt` primitive steps. -/
theorem advanceLongSaLcpCore_spec (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) {L fbSteps : ℕ} (hL : 0 < L)
    {fb : (f : ℕ) → f + L ≤ P.length → Option (FallbackWitness idx) × ℕ}
    (hfb : ValidFallbackOracle idx P L fbSteps fb)
    {f : ℕ} (hf : f + L ≤ P.length)
    (ivPrev : Option (SaLcpInterval idx)) (dict : Dictionary.State (P.length + T.length))
    (hprev : if h1 : f + 1 + L ≤ P.length then
        IntervalDictInv idx P L (f + 1) h1 ivPrev dict
      else ivPrev = none ∧ dict = Dictionary.empty (P.length + T.length)) :
    let res := advanceLongSaLcpCore idx P L fb f hf ivPrev dict
    let startCnt := if f + 1 + L ≤ P.length then occStartAt P T L (f + 1) else 0
    IntervalDictInv idx P L f hf res.iv res.dict ∧
      res.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔
        IsLongLEM P T L i i' k ∧ f + 1 + L ≤ P.length ∧ i = f + 1) ∧
      ((Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).run
        dict res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
        dict res.ops ∧
      countInserts res.ops = occEndAt P T L (f + L) ∧
      countQueries res.ops = startCnt ∧
      countDeletes res.ops = startCnt ∧
      res.steps ≤ 27 + fbSteps + 13 * startCnt + 5 * occEndAt P T L (f + L) := by
  let U := P.length + T.length
  let V := P.length + 1
  let occ := longLEMCount P T L
  let startCnt := if f + 1 + L ≤ P.length then occStartAt P T L (f + 1) else 0
  set phase1 := advancePhase1 idx P L f ivPrev dict
  have hphase1 :
      phase1.2.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ phase1.2.matchesOut ↔
        IsLongLEM P T L i i' k ∧ f + 1 + L ≤ P.length ∧ i = f + 1) ∧
      ((Dynamic.spec U V occ).run dict phase1.2.ops).1 = phase1.2.dict ∧
      (Dynamic.spec U V occ).ValidHistory dict phase1.2.ops ∧
      countInserts phase1.2.ops = 0 ∧
      countQueries phase1.2.ops = startCnt ∧
      countDeletes phase1.2.ops = startCnt ∧
      phase1.2.steps ≤ 23 + 13 * startCnt ∧
      (match phase1.1 with
        | none =>
          (∀ r < T.length, List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L) ∧
            phase1.2.dict = Dictionary.empty U
        | some ivHat =>
          ivHat.Valid idx ((P.drop f).take (L + 1)) ∧
            DictInvOn P T f (by omega)
              (fun r => ivHat.b ≤ r ∧ r ≤ ivHat.e) phase1.2.dict) := by
    by_cases h1 : f + 1 + L ≤ P.length
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at hprev
      have hsc : startCnt = occStartAt P T L (f + 1) :=
        ite_eq_left_iff.mpr fun h => (h h1).elim
      cases ivPrev with
      | none =>
        obtain ⟨hno1, hemp⟩ := hprev
        have hstart0 : occStartAt P T L (f + 1) = 0 :=
          (occStartAt_and_occEndAt_eq_zero_of_no_occ P T hL h1 hno1).1
        have hle_L : ∀ r < T.length, List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L := by
          intro r hr
          by_contra hgt
          have hge : L + 1 ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by omega
          have hle := List.le_lcpLen_iff.mp hge
          have hlen_drop : L + 1 ≤ (T.drop (saVal T r)).length := hle.2.1
          have hs1_lt : saVal T r + 1 < T.length := by simp at hlen_drop; omega
          have htake1 : (P.drop (f + 1)).take L = (T.drop (saVal T r + 1)).take L := by
            have hdropP : P.drop f = P[f]'(by omega) :: P.drop (f + 1) :=
              List.drop_eq_getElem_cons (by omega)
            have hdropT :
                T.drop (saVal T r) = T[saVal T r]'(saVal_lt T hr) :: T.drop (saVal T r + 1) :=
              List.drop_eq_getElem_cons (saVal_lt T hr)
            have heq := hle.2.2
            rw [hdropP, hdropT, List.take_succ_cons, List.take_succ_cons] at heq
            exact (List.cons.inj heq).2
          have hpref1 :
              (P.drop (f + 1)).take L <+: T.drop (saVal T (isaVal T (saVal T r + 1))) := by
            rw [saVal_isaVal T hs1_lt, List.prefix_iff_eq_take,
              List.length_take_of_le (by simp; omega)]
            exact htake1
          exact hno1 (isaVal T (saVal T r + 1)) (isaVal_lt T hs1_lt) hpref1
        have hp1_eq : phase1 = (none, ⟨[], dict, [], 0⟩) := by
          dsimp only [phase1, advancePhase1]
          rw [dite_eq_left_of_eq_true (eq_true h1)]
        rw [hp1_eq, hsc]
        dsimp only
        refine ⟨List.nodup_nil, fun i i' k => ?_, rfl, trivial, countInserts_nil,
          by rw [countQueries_nil, hstart0], by rw [countDeletes_nil, hstart0],
          by omega, hle_L, hemp⟩
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hlem _ hi
        subst hi
        have hmem : (f + 1, i', k) ∈ (longLEMSet P T L).filter fun t => t.1 = f + 1 :=
          Finset.mem_filter.mpr ⟨mem_longLEMSet_iff.mpr hlem, rfl⟩
        have hpos : 0 < occStartAt P T L (f + 1) := by
          rw [occStartAt_eq]; exact Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      | some iv =>
        obtain ⟨hiv, hdict⟩ := hprev
        have hcf : P[f]'(by omega) ≠ sentinelChar T hT := hP _ (List.getElem_mem (by omega))
        have hout := outputLongLEMsAt_spec idx P (by omega : f + 1 ≤ P.length) V occ
          (P[f]'(by omega)) hiv dict hdict
        dsimp only at hout
        obtain ⟨hinv_out, hnd_out, hmem_out, hrun_out, hvh_out, hins_out, hqry_out, hdel_out,
          hst_out⟩ := hout
        have hext := extendSaLcpByRuns_spec idx hiv hcf
        dsimp only at hext
        have hnm_eq : occStartAt P T L (f + 1) = nonMatchCount T iv.b iv.e (P[f]'(by omega)) :=
          occStartAt_succ_eq_nonMatchCount hT hP hL h1 hiv.b_le_e hiv.e_lt hiv.saInterval_iff
        have hruns_le : runsInIntervalRange idx.lFirst iv.i iv.k ≤
            2 * nonMatchCount T iv.b iv.e (P[f]'(by omega)) + 1 :=
          runsInIntervalRange_le_two_mul_nonMatch_add_one hiv (P[f]'(by omega))
        have hmem_lem := mem_outputLongLEMsAt_iff_isLongLEM hP hL h1 hiv.e_lt hiv.saInterval_iff
          hmem_out
        let out := outputLongLEMsAt idx P (f + 1) (by omega) (P[f]'(by omega)) iv dict
        let ext := extendSaLcpByRuns idx iv (P[f]'(by omega))
        have hp1_eq :
            phase1 = (ext.1, ⟨out.matchesOut, out.dict, out.ops, out.steps + ext.2⟩) := by
          dsimp only [phase1, advancePhase1]
          rw [dite_eq_left_of_eq_true (eq_true h1)]
        rw [hp1_eq, hsc]
        dsimp only
        refine ⟨hnd_out,
          fun i i' k => (hmem_lem i i' k).trans
            ⟨fun ⟨a, b⟩ => ⟨a, h1, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩,
          hrun_out, hvh_out, hins_out, by rw [hqry_out, hnm_eq], by rw [hdel_out, hnm_eq],
          by dsimp only [out, ext]; omega, ?_⟩
        cases hext_eq : ext.1 with
        | none =>
          rw [hext_eq] at hext
          have hno_ext := hext.1
          rw [cons_take_drop_succ P (by omega)] at hno_ext
          have hle_L : ∀ r < T.length, List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L := by
            intro r hr
            by_contra hgt
            have hle := List.le_lcpLen_iff.mp
              (by omega : L + 1 ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)))
            refine hno_ext r hr ?_
            rw [List.prefix_iff_eq_take, List.length_take_of_le (by simp; omega)]
            exact hle.2.2
          have hemp : out.dict = Dictionary.empty U := by
            refine dictInvOn_eq_empty_of_false hinv_out fun r hr ⟨h1r, h2r, _, hbc⟩ => ?_
            have hlf_lt := lfMap_bwtLast_lt' hT hr
            have hpref_ext : P[f]'(by omega) :: (P.drop (f + 1)).take L <+:
                T.drop (saVal T (lfMap (bwtLast T) r)) :=
              (cons_prefix_drop_saVal_lfMap_iff hT hcf hr).mpr
                ⟨hbc, (hiv.saInterval_iff r hr).mpr ⟨h1r, h2r⟩⟩
            rw [cons_take_drop_succ P (by omega)] at hpref_ext
            exact hno_ext (lfMap (bwtLast T) r) hlf_lt hpref_ext
          exact ⟨hle_L, hemp⟩
        | some ivHat =>
          rw [hext_eq] at hext
          have hivHat : ivHat.Valid idx ((P.drop f).take (L + 1)) := by
            have := hext.1
            rwa [cons_take_drop_succ P (by omega)] at this
          have hshift := dictInvOn_shift_left hT (by omega : f + 1 ≤ P.length) hcf hinv_out
            (fun r hr ⟨_, _, _, hbc⟩ => hbc)
          have hinvHat :
              DictInvOn P T f (by omega) (fun r => ivHat.b ≤ r ∧ r ≤ ivHat.e) out.dict := by
            refine dictInvOn_congr hshift fun r' hr' => ?_
            rw [← hivHat.saInterval_iff r' hr', ← cons_take_drop_succ P (by omega),
              cons_prefix_iff_exists_lfMap hT hcf hr']
            constructor
            · rintro ⟨r, hr, ⟨h1r, h2r, _, hbc⟩, rfl⟩
              exact ⟨r, hr, hbc, (hiv.saInterval_iff r hr).mpr ⟨h1r, h2r⟩, rfl⟩
            · rintro ⟨r, hr, hbc, hpref, rfl⟩
              obtain ⟨h1r, h2r⟩ := (hiv.saInterval_iff r hr).mp hpref
              exact ⟨r, hr, ⟨h1r, h2r, hr, hbc⟩, rfl⟩
          exact ⟨hivHat, hinvHat⟩
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at hprev
      obtain ⟨rfl, hemp⟩ := hprev
      have hsc : startCnt = 0 := ite_eq_right_iff.mpr fun h => (h1 h).elim
      have hle_L : ∀ r < T.length, List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L := by
        intro r _
        have hle := (List.le_lcpLen_iff.mp
          (le_refl (List.lcpLen (P.drop f) (T.drop (saVal T r))))).1
        simp only [List.length_drop] at hle
        omega
      have hp1_eq : phase1 = (none, ⟨[], dict, [], 0⟩) := by
        dsimp only [phase1, advancePhase1]
        rw [dite_eq_right_of_eq_false (eq_false h1)]
      rw [hp1_eq, hsc]
      dsimp only
      exact ⟨List.nodup_nil, fun _ _ _ => by
          simp only [List.not_mem_nil, false_iff, not_and]
          intro _ h; exact (h1 h).elim,
        rfl, trivial, countInserts_nil, countQueries_nil, countDeletes_nil, by omega, hle_L, hemp⟩
  obtain ⟨hp_nd, hp_mem, hp_run, hp_vh, hp_ins, hp_qry, hp_del, hp_steps, hp_state⟩ := hphase1
  -- Now finish Phase 2 on both cases of `phase1.1`.
  dsimp only [advanceLongSaLcpCore]
  change let outRes := phase1.2;
    let res : AdvanceRes idx U := match phase1.1 with
      | some ivHat =>
        let exp := expandSaLcpInterval idx P L f hf ivHat outRes.dict
        ⟨some exp.1, outRes.matchesOut, exp.2.1, outRes.ops ++ exp.2.2.1,
          outRes.steps + exp.2.2.2 + 1⟩
      | none =>
        let fbRes := fb f hf
        match fbRes.1 with
        | none =>
          ⟨none, outRes.matchesOut, outRes.dict, outRes.ops, outRes.steps + fbRes.2 + 1⟩
        | some (r0, sa0, i0, w0, x0) =>
          if hs0 : sa0 < T.length then
            let key0 := diagKey P.length T.length sa0 f hs0 (by omega)
            let op0 : Dynamic.Op U := .insert key0 (f + L)
            let dict0 := Function.update outRes.dict key0 (some (f + L))
            let iv0 : SaLcpInterval idx :=
              { b := r0, d := r0, e := r0, saB := sa0, saD := sa0, saE := sa0
                i := i0, j := i0, k := i0, v := w0, w := w0, x := x0, y := x0 }
            let exp := expandSaLcpInterval idx P L f hf iv0 dict0
            ⟨some exp.1, outRes.matchesOut, exp.2.1, outRes.ops ++ (op0 :: exp.2.2.1),
              outRes.steps + fbRes.2 + exp.2.2.2 + 2⟩
          else
            ⟨none, outRes.matchesOut, outRes.dict, outRes.ops, outRes.steps + fbRes.2 + 1⟩
    IntervalDictInv idx P L f hf res.iv res.dict ∧
      res.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔
        IsLongLEM P T L i i' k ∧ f + 1 + L ≤ P.length ∧ i = f + 1) ∧
      ((Dynamic.spec U V occ).run dict res.ops).1 = res.dict ∧
      (Dynamic.spec U V occ).ValidHistory dict res.ops ∧
      countInserts res.ops = occEndAt P T L (f + L) ∧
      countQueries res.ops = startCnt ∧
      countDeletes res.ops = startCnt ∧
      res.steps ≤ 27 + fbSteps + 13 * startCnt + 5 * occEndAt P T L (f + L)
  cases hp1 : phase1.1 with
  | some ivHat =>
    rw [hp1] at hp_state
    obtain ⟨hivHat, hinvHat⟩ := hp_state
    have hQ_in : ∀ r, ivHat.b ≤ r → r ≤ ivHat.e →
        (P.drop f).take L <+: T.drop (saVal T r) := by
      intro r h1r h2r
      have hpref1 := (hivHat.saInterval_iff r (lt_of_le_of_lt h2r hivHat.e_lt)).mpr ⟨h1r, h2r⟩
      have hsub : (P.drop f).take L <+: (P.drop f).take (L + 1) := by
        rw [List.prefix_iff_eq_take, List.length_take_of_le (by simp; omega),
          List.take_take, Nat.min_eq_left (by omega)]
      exact hsub.trans hpref1
    have houtside : ∀ r, r < T.length → ¬ (ivHat.b ≤ r ∧ r ≤ ivHat.e) →
        List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ L := by
      intro r hr hnot
      by_contra hgt
      have hge : L + 1 ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by omega
      have hle := List.le_lcpLen_iff.mp hge
      have hpref1 : (P.drop f).take (L + 1) <+: T.drop (saVal T r) := by
        rw [List.prefix_iff_eq_take,
          List.length_take_of_le (by have := hle.1; simp at this; omega)]
        exact hle.2.2
      exact hnot ((hivHat.saInterval_iff r hr).mp hpref1)
    have hin_gt : ∀ r, ivHat.b ≤ r → r ≤ ivHat.e →
        L < List.lcpLen (P.drop f) (T.drop (saVal T r)) := by
      intro r h1r h2r
      have hpref1 := (hivHat.saInterval_iff r (lt_of_le_of_lt h2r hivHat.e_lt)).mpr ⟨h1r, h2r⟩
      have hlen1 : ((P.drop f).take (L + 1)).length = L + 1 := by
        by_cases hf1 : f + 1 + L ≤ P.length
        · exact List.length_take_of_le (by simp; omega)
        · exfalso
          have : phase1.1 = none := by
            dsimp only [phase1, advancePhase1]
            rw [dite_eq_right_of_eq_false (eq_false hf1)]
          rw [hp1] at this; cases this
      have hlcp_ge : L + 1 ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by rw [List.length_take] at hlen1; omega,
          by have := hpref1.length_le; rwa [hlen1] at this, ?_⟩
        exact (List.prefix_iff_eq_take.mp hpref1).trans (by rw [hlen1])
      omega
    have hexp := expandSaLcpInterval_spec idx P hL hf ivHat phase1.2.dict
      hivHat.b_le_d hivHat.d_le_e hivHat.e_lt hivHat.saB_eq hivHat.saD_eq hivHat.saE_eq
      hivHat.i_mem hivHat.j_mem hivHat.k_mem hivHat.v_mem hivHat.w_mem hivHat.x_mem hivHat.y_mem
      hQ_in houtside hinvHat
    dsimp only at hexp
    obtain ⟨hiv', hb_le, he_ge, hinv', hrun2, hvh2, hins2, hqry2, hdel2, hst2⟩ := hexp
    set exp := expandSaLcpInterval idx P L f hf ivHat phase1.2.dict
    have hocc_end : occEndAt P T L (f + L) = (ivHat.b - exp.1.b) + (exp.1.e - ivHat.e) :=
      occEndAt_eq_expanded_diff P T hL hf hb_le hivHat.b_le_e he_ge hiv'.e_lt
        hiv'.saInterval_iff hin_gt houtside
    dsimp only
    refine ⟨⟨hiv', hinv'⟩, hp_nd, hp_mem,
      by rw [StateTransitionSpec.run_append, hp_run, hrun2],
      by rw [StateTransitionSpec.validHistory_append, hp_run]; exact ⟨hp_vh, hvh2⟩,
      by rw [countInserts_append, hp_ins, hins2, hocc_end]; omega,
      by rw [countQueries_append, hp_qry, hqry2]; omega,
      by rw [countDeletes_append, hp_del, hdel2]; omega,
      by change phase1.2.steps + exp.2.2.2 + 1 ≤
           27 + fbSteps + 13 * startCnt + 5 * occEndAt P T L (f + L)
         rw [hocc_end]; omega⟩
  | none =>
    rw [hp1] at hp_state
    obtain ⟨hall_le, hemp_dict⟩ := hp_state
    have hfb_spec := hfb f hf hall_le
    dsimp only at hfb_spec
    obtain ⟨hfb_st, hfb_match⟩ := hfb_spec
    dsimp only
    cases hfb_eq : (fb f hf).1 with
    | none =>
      rw [hfb_eq] at hfb_match
      have hocc_end0 : occEndAt P T L (f + L) = 0 :=
        (occStartAt_and_occEndAt_eq_zero_of_no_occ P T hL hf hfb_match).2
      dsimp only
      refine ⟨⟨hfb_match, hemp_dict⟩, hp_nd, hp_mem, hp_run, hp_vh,
        by rw [hp_ins, hocc_end0], hp_qry, hp_del, by omega⟩
    | some w =>
      rcases w with ⟨r0, sa0, i0, w0, x0⟩
      rw [hfb_eq] at hfb_match
      obtain ⟨hr0, hsa0, hi0a, hi0b, hw0a, hw0b, hx0a, hx0b, hQ0⟩ := hfb_match
      have hs0_lt : sa0 < T.length := hsa0 ▸ saVal_lt T hr0
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hs0_lt)]
      have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
      have hlcp0_ge : L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r0)) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by simp; omega, by have := hQ0.length_le; rwa [hQ_len] at this, ?_⟩
        exact (List.prefix_iff_eq_take.mp hQ0).trans (by rw [hQ_len])
      have hlcp0_eq : List.lcpLen (P.drop f) (T.drop (saVal T r0)) = L :=
        le_antisymm (hall_le r0 hr0) hlcp0_ge
      let key0 := diagKey P.length T.length sa0 f hs0_lt (by omega)
      let op0 : Dynamic.Op U := .insert key0 (f + L)
      let dict0 := Function.update phase1.2.dict key0 (some (f + L))
      have hkey0_eq :
          key0 = diagKey P.length T.length (saVal T r0) f (saVal_lt T hr0) (by omega) := by
        ext; simp only [key0, diagKey_val, hsa0]
      have hinv_empty : DictInvOn P T f (by omega) (fun _ => False) phase1.2.dict :=
        hemp_dict ▸ dictInvOn_empty P T f (by omega)
      have hcard_lt : (Dictionary.dom phase1.2.dict).card < occ :=
        card_dom_lt_longLEMCount_of_dictInvOn hL (by omega) hinv_empty
          (fun _ _ h => h.elim) hr0 id hlcp0_ge
      have hval0 : (Dynamic.spec U V occ).valid phase1.2.dict op0 := by
        dsimp only [Dynamic.spec, StateTransitionSpec.ofFn, Dynamic.valid, op0]
        exact ⟨Or.inl hcard_lt, by omega⟩
      have hinv0 : DictInvOn P T f (by omega) (fun r => r0 ≤ r ∧ r ≤ r0) dict0 := by
        have h := dictInvOn_insert hinv_empty (r₀ := r0) (v := f + L) hr0 (by rw [hlcp0_eq])
        rw [← hkey0_eq] at h
        exact dictInvOn_congr h (fun r _ =>
          ⟨fun h' => by
             rcases h' with rfl | hfalse
             · exact ⟨le_rfl, le_rfl⟩
             · exact hfalse.elim,
           fun ⟨h1, h2⟩ => Or.inl (by omega)⟩)
      let iv0 : SaLcpInterval idx :=
        { b := r0, d := r0, e := r0, saB := sa0, saD := sa0, saE := sa0
          i := i0, j := i0, k := i0, v := w0, w := w0, x := x0, y := x0 }
      have hexp := expandSaLcpInterval_spec idx P hL hf iv0 dict0
        le_rfl le_rfl hr0 hsa0 hsa0 hsa0 ⟨hi0a, hi0b⟩ ⟨hi0a, hi0b⟩ ⟨hi0a, hi0b⟩
        ⟨hw0a, hw0b⟩ ⟨hw0a, hw0b⟩ ⟨hx0a, hx0b⟩ ⟨hx0a, hx0b⟩
        (fun r h1 h2 => by
          dsimp only [iv0] at h1 h2; rw [show r = r0 by omega]; exact hQ0)
        (fun r hr _ => hall_le r hr) hinv0
      dsimp only at hexp
      obtain ⟨hiv', hb_le, he_ge, hinv', hrun2, hvh2, hins2, hqry2, hdel2, hst2⟩ := hexp
      dsimp only [iv0] at hb_le he_ge hins2 hst2
      set exp := expandSaLcpInterval idx P L f hf iv0 dict0
      have hocc_end : occEndAt P T L (f + L) = exp.1.e - exp.1.b + 1 :=
        occEndAt_eq_interval_card P T hL hf hiv'.b_le_e hiv'.e_lt hiv'.saInterval_iff hall_le
      have hrun_op0 :
          ((Dynamic.spec U V occ).run phase1.2.dict (op0 :: exp.2.2.1)).1 = exp.2.1 := by
        simp only [StateTransitionSpec.run, Dynamic.spec, op0] at hrun2 ⊢
        exact hrun2
      dsimp only
      refine ⟨⟨hiv', hinv'⟩, hp_nd, hp_mem,
        by rw [StateTransitionSpec.run_append, hp_run, hrun_op0],
        by rw [StateTransitionSpec.validHistory_append, hp_run]; exact ⟨hp_vh, hval0, hvh2⟩,
        by rw [countInserts_append, countInserts_cons_insert, hp_ins, hins2, hocc_end]; omega,
        by rw [countQueries_append, countQueries_cons_insert, hp_qry, hqry2]; omega,
        by rw [countDeletes_append, countDeletes_cons_insert, hp_del, hdel2]; omega,
        by rw [hocc_end]; omega⟩

/-! ## Unified Query Loop (`f = m - L` down to `0`) -/

/-- Backward iteration of `advanceLongSaLcpCore` from `f` down to `0`, followed by `outputAllAtZero`
at `f = 0` (`main.tex:263, 288`). -/
def queryLongLEMsLoopCore (idx : OptBWTRL T hT) (P : List α) (L : ℕ)
    (fb : (f : ℕ) → f + L ≤ P.length → Option (FallbackWitness idx) × ℕ) :
    (f : ℕ) → (hf : f + L ≤ P.length) →
    Option (SaLcpInterval idx) → Dictionary.State (P.length + T.length) →
    OutputRes (P.length + T.length)
  | 0, hf, ivPrev, dict =>
    let adv := advanceLongSaLcpCore idx P L fb 0 hf ivPrev dict
    match adv.iv with
    | none => ⟨adv.matchesOut, adv.dict, adv.ops, adv.steps + 1⟩
    | some iv0 =>
      let fl := outputAllAtZero idx P iv0 adv.dict
      ⟨adv.matchesOut ++ fl.matchesOut, fl.dict, adv.ops ++ fl.ops, adv.steps + fl.steps + 1⟩
  | f + 1, hf, ivPrev, dict =>
    let adv := advanceLongSaLcpCore idx P L fb (f + 1) hf ivPrev dict
    let rest := queryLongLEMsLoopCore idx P L fb f (by omega) adv.iv adv.dict
    ⟨adv.matchesOut ++ rest.matchesOut, rest.dict, adv.ops ++ rest.ops, adv.steps + rest.steps⟩

/-- Top-level long LEM query driver parameterized by a fallback oracle `fb`. -/
def queryLongLEMsCore (idx : OptBWTRL T hT) (P : List α) (L : ℕ)
    (fb : (f : ℕ) → f + L ≤ P.length → Option (FallbackWitness idx) × ℕ) :
    OutputRes (P.length + T.length) :=
  if h : L ≤ P.length then
    queryLongLEMsLoopCore idx P L fb (P.length - L) (by omega) none
      (Dictionary.empty (P.length + T.length))
  else
    ⟨[], Dictionary.empty (P.length + T.length), [], 1⟩

/-- Helper lemma: converting `outputAllAtZero`'s membership into `IsLongLEM P T L 0 i' k`. -/
private theorem mem_outputAllAtZero_iff_isLongLEM {P : List α} {L b e : ℕ}
    (hL : 0 < L) (hLP : L ≤ P.length) (he : e < T.length)
    (hsa : ∀ r < T.length, (P.take L <+: T.drop (saVal T r) ↔ b ≤ r ∧ r ≤ e))
    {out : List (ℕ × ℕ × ℕ)}
    (hmem : ∀ x, x ∈ out ↔ ∃ r, b ≤ r ∧ r ≤ e ∧
      x = (0, saVal T r, List.lcpLen P (T.drop (saVal T r)))) :
    ∀ i i' k, (i, i', k) ∈ out ↔ IsLongLEM P T L i i' k ∧ i = 0 := by
  have hQ_len : (P.take L).length = L := List.length_take_of_le hLP
  intro i i' k
  rw [hmem]
  constructor
  · rintro ⟨r, hrb, hre, heq⟩
    have hi : i = 0 := congrArg Prod.fst heq
    have hi' : i' = saVal T r := congrArg (fun p => p.2.1) heq
    have hk : k = List.lcpLen P (T.drop (saVal T r)) := congrArg (fun p => p.2.2) heq
    subst hi; subst hi'; subst hk
    have hr_lt : r < T.length := lt_of_le_of_lt hre he
    have hpref : P.take L <+: T.drop (saVal T r) := (hsa r hr_lt).mpr ⟨hrb, hre⟩
    have hlcp_ge : L ≤ List.lcpLen P (T.drop (saVal T r)) := by
      rw [List.le_lcpLen_iff]
      refine ⟨hLP, by have := hpref.length_le; rwa [hQ_len] at this, ?_⟩
      exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hQ_len])
    have ⟨hmatch, hrmax⟩ := (isExactMatch_and_rightMax_iff_lcpLen P T (i := 0) (i' := saVal T r)
      (k := List.lcpLen P (T.drop (saVal T r))) (by omega)).mpr (by simp)
    exact ⟨(isLongLEM_iff P T L _ _ _).mpr
      ⟨(isLEM_iff P T _ _ _).mpr ⟨hmatch, Or.inl rfl, hrmax⟩, hlcp_ge⟩, rfl⟩
  · rintro ⟨hlem, rfl⟩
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
    exact ⟨r, hrb, hre, by simp only [hsr, hlcp]⟩

/-- Loop invariant theorem for `queryLongLEMsLoopCore` by induction on `f`. -/
private theorem queryLongLEMsLoopCore_spec (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) {L fbSteps : ℕ} (hL : 0 < L)
    {fb : (f : ℕ) → f + L ≤ P.length → Option (FallbackWitness idx) × ℕ}
    (hfb : ValidFallbackOracle idx P L fbSteps fb) :
    ∀ (f : ℕ) (hf : f + L ≤ P.length)
      (ivPrev : Option (SaLcpInterval idx)) (dict : Dictionary.State (P.length + T.length)),
      (if h1 : f + 1 + L ≤ P.length then
          IntervalDictInv idx P L (f + 1) h1 ivPrev dict
        else ivPrev = none ∧ dict = Dictionary.empty (P.length + T.length)) →
      let res := queryLongLEMsLoopCore idx P L fb f hf ivPrev dict
      let upper := f + 1 + if f + 1 + L ≤ P.length then 1 else 0
      res.dict = Dictionary.empty (P.length + T.length) ∧
        res.matchesOut.Nodup ∧
        (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔ IsLongLEM P T L i i' k ∧ i < upper) ∧
        ((Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).run
          dict res.ops).1 = res.dict ∧
        (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
          dict res.ops ∧
        countInserts res.ops = ∑ j ∈ Finset.range (f + 1), occEndAt P T L (j + L) ∧
        countQueries res.ops = ∑ j ∈ Finset.range upper, occStartAt P T L j ∧
        countDeletes res.ops = ∑ j ∈ Finset.range upper, occStartAt P T L j ∧
        res.steps ≤ (27 + fbSteps) * (f + 1) + 6 +
          13 * countQueries res.ops + 5 * countInserts res.ops := by
  intro f
  induction f with
  | zero =>
    intro hf ivPrev dict hprev
    have hadv := advanceLongSaLcpCore_spec idx hP hL hfb hf ivPrev dict hprev
    dsimp only at hadv
    obtain ⟨hinv0, hnd0, hmem0, hrun0, hvh0, hins0, hqry0, hdel0, hst0⟩ := hadv
    dsimp only [queryLongLEMsLoopCore]
    set adv := advanceLongSaLcpCore idx P L fb 0 hf ivPrev dict
    have hsum_end : ∑ j ∈ Finset.range 1, occEndAt P T L (j + L) = occEndAt P T L (0 + L) := by
      simp
    cases hiv0 : adv.iv with
    | none =>
      rw [hiv0] at hinv0
      obtain ⟨hno0, hemp0⟩ := hinv0
      have hstart0 : occStartAt P T L 0 = 0 :=
        (occStartAt_and_occEndAt_eq_zero_of_no_occ P T hL hf hno0).1
      have hsum_start :
          ∑ j ∈ Finset.range (0 + 1 + if 0 + 1 + L ≤ P.length then 1 else 0),
            occStartAt P T L j =
          (if 0 + 1 + L ≤ P.length then occStartAt P T L 1 else 0) := by
        split_ifs <;> simp [Finset.sum_range_succ, hstart0]
      dsimp only
      refine ⟨hemp0, hnd0, fun i i' k => ?_, hrun0, hvh0,
        by rw [hins0, hsum_end], by rw [hqry0, hsum_start], by rw [hdel0, hsum_start],
        by rw [hins0, hqry0]; omega⟩
      rw [hmem0]
      constructor
      · rintro ⟨hlem, h1, rfl⟩
        exact ⟨hlem, by split_ifs; omega⟩
      · rintro ⟨hlem, hlt⟩
        by_cases hi0 : i = 0
        · exfalso
          subst hi0
          have hmem_s : (0, i', k) ∈ (longLEMSet P T L).filter fun t => t.1 = 0 :=
            Finset.mem_filter.mpr ⟨mem_longLEMSet_iff.mpr hlem, rfl⟩
          have := Finset.card_pos.mpr ⟨_, hmem_s⟩
          rw [← occStartAt_eq] at this; omega
        · split_ifs at hlt with h1
          · exact ⟨hlem, h1, by omega⟩
          · omega
    | some iv0 =>
      rw [hiv0] at hinv0
      obtain ⟨hiv0_val, hdict0⟩ := hinv0
      have hfl := outputAllAtZero_spec idx P (P.length + 1) (longLEMCount P T L) hiv0_val
        adv.dict hdict0
      dsimp only at hfl
      obtain ⟨hemp_fl, hnd_fl, hmem_fl, hrun_fl, hvh_fl, hins_fl, hqry_fl, hdel_fl, hst_fl⟩ :=
        hfl
      set fl := outputAllAtZero idx P iv0 adv.dict
      have hsa0 : ∀ r < T.length,
          (P.take L <+: T.drop (saVal T r) ↔ iv0.b ≤ r ∧ r ≤ iv0.e) := by
        simpa only [List.drop_zero] using hiv0_val.saInterval_iff
      have hstart0 : occStartAt P T L 0 = iv0.e - iv0.b + 1 :=
        occStartAt_zero_eq_card P T hL (by omega) hiv0_val.b_le_e hiv0_val.e_lt hsa0
      have hmem_fl' := mem_outputAllAtZero_iff_isLongLEM hL (by omega) hiv0_val.e_lt hsa0 hmem_fl
      have hdisj : ∀ x ∈ adv.matchesOut, ∀ y ∈ fl.matchesOut, x ≠ y := by
        intro ⟨i₁, j₁, k₁⟩ hx ⟨i₂, j₂, k₂⟩ hy heq
        have h1 := ((hmem0 i₁ j₁ k₁).mp hx).2.2
        have h2 := ((hmem_fl' i₂ j₂ k₂).mp hy).2
        have hi : i₁ = i₂ := congrArg Prod.fst heq
        omega
      have hsum_start :
          ∑ j ∈ Finset.range (0 + 1 + if 0 + 1 + L ≤ P.length then 1 else 0),
            occStartAt P T L j =
          (if 0 + 1 + L ≤ P.length then occStartAt P T L 1 else 0) + occStartAt P T L 0 := by
        split_ifs <;> simp [Finset.sum_range_succ, Nat.add_comm]
      dsimp only
      refine ⟨hemp_fl, List.nodup_append.mpr ⟨hnd0, hnd_fl, hdisj⟩, fun i i' k => ?_,
        by rw [StateTransitionSpec.run_append, hrun0, hrun_fl],
        by rw [StateTransitionSpec.validHistory_append, hrun0]; exact ⟨hvh0, hvh_fl⟩,
        by rw [countInserts_append, hins0, hins_fl, hsum_end]; omega,
        by rw [countQueries_append, hqry0, hqry_fl, hsum_start, hstart0],
        by rw [countDeletes_append, hdel0, hdel_fl, hsum_start, hstart0],
        by change adv.steps + fl.steps + 1 ≤
             (27 + fbSteps) * (0 + 1) + 6 +
               13 * countQueries (adv.ops ++ fl.ops) + 5 * countInserts (adv.ops ++ fl.ops)
           rw [countInserts_append, countQueries_append, hins0, hins_fl, hqry0, hqry_fl]; omega⟩
      rw [List.mem_append, hmem0, hmem_fl']
      constructor
      · rintro (⟨hlem, h1, rfl⟩ | ⟨hlem, rfl⟩)
        · exact ⟨hlem, by split_ifs; omega⟩
        · exact ⟨hlem, by omega⟩
      · rintro ⟨hlem, hlt⟩
        by_cases hi0 : i = 0
        · exact Or.inr ⟨hlem, hi0⟩
        · split_ifs at hlt with h1
          · exact Or.inl ⟨hlem, h1, by omega⟩
          · omega
  | succ f ih =>
    intro hf ivPrev dict hprev
    have hadv := advanceLongSaLcpCore_spec idx hP hL hfb hf ivPrev dict hprev
    dsimp only at hadv
    obtain ⟨hinv1, hnd1, hmem1, hrun1, hvh1, hins1, hqry1, hdel1, hst1⟩ := hadv
    set adv := advanceLongSaLcpCore idx P L fb (f + 1) hf ivPrev dict
    have hprev_next : if h1 : f + 1 + L ≤ P.length then
        IntervalDictInv idx P L (f + 1) h1 adv.iv adv.dict
      else adv.iv = none ∧ adv.dict = Dictionary.empty (P.length + T.length) := by
      rw [dite_eq_left_of_eq_true (eq_true hf)]
      exact hinv1
    have hrest := ih (by omega) adv.iv adv.dict hprev_next
    dsimp only at hrest
    obtain ⟨hemp2, hnd2, hmem2, hrun2, hvh2, hins2, hqry2, hdel2, hst2⟩ := hrest
    set rest := queryLongLEMsLoopCore idx P L fb f (by omega) adv.iv adv.dict
    have hup_f : f + 1 + (if f + 1 + L ≤ P.length then 1 else 0) = f + 2 := by
      rw [ite_eq_left_iff.mpr (fun h => (h hf).elim)]
    have hdisj : ∀ x ∈ adv.matchesOut, ∀ y ∈ rest.matchesOut, x ≠ y := by
      intro ⟨i₁, j₁, k₁⟩ hx ⟨i₂, j₂, k₂⟩ hy heq
      have h1 := ((hmem1 i₁ j₁ k₁).mp hx).2.2
      have h2 := ((hmem2 i₂ j₂ k₂).mp hy).2
      have hi : i₁ = i₂ := congrArg Prod.fst heq
      omega
    have hsum_end :
        ∑ j ∈ Finset.range (f + 1 + 1), occEndAt P T L (j + L) =
        occEndAt P T L (f + 1 + L) + ∑ j ∈ Finset.range (f + 1), occEndAt P T L (j + L) := by
      rw [Finset.sum_range_succ, Nat.add_comm]
    have hsum_start :
        ∑ j ∈ Finset.range (f + 1 + 1 + if f + 1 + 1 + L ≤ P.length then 1 else 0),
          occStartAt P T L j =
        (if f + 1 + 1 + L ≤ P.length then occStartAt P T L (f + 1 + 1) else 0) +
          ∑ j ∈ Finset.range (f + 1 + if f + 1 + L ≤ P.length then 1 else 0),
            occStartAt P T L j := by
      rw [hup_f]
      split_ifs with h2
      · rw [Finset.sum_range_succ, Nat.add_comm]
      · simp
    dsimp only [queryLongLEMsLoopCore]
    refine ⟨hemp2, List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩, fun i i' k => ?_,
      by rw [StateTransitionSpec.run_append, hrun1, hrun2],
      by rw [StateTransitionSpec.validHistory_append, hrun1]; exact ⟨hvh1, hvh2⟩,
      by rw [countInserts_append, hins1, hins2, hsum_end],
      by rw [countQueries_append, hqry1, hqry2, hsum_start],
      by rw [countDeletes_append, hdel1, hdel2, hsum_start],
      by change adv.steps + rest.steps ≤
           (27 + fbSteps) * (f + 1 + 1) + 6 +
             13 * countQueries (adv.ops ++ rest.ops) + 5 * countInserts (adv.ops ++ rest.ops)
         rw [countInserts_append, countQueries_append]
         have hmul : (27 + fbSteps) * (f + 1 + 1) = (27 + fbSteps) + (27 + fbSteps) * (f + 1) := by
           ring
         omega⟩
    rw [List.mem_append, hmem1, hmem2, hup_f]
    constructor
    · rintro (⟨hlem, h2, rfl⟩ | ⟨hlem, hlt⟩)
      · exact ⟨hlem, by split_ifs; omega⟩
      · exact ⟨hlem, by split_ifs <;> omega⟩
    · rintro ⟨hlem, hlt⟩
      by_cases hlt2 : i < f + 2
      · exact Or.inr ⟨hlem, hlt2⟩
      · split_ifs at hlt with h2
        · exact Or.inl ⟨hlem, h2, by omega⟩
        · omega

/-- Master correctness and complexity theorem for `queryLongLEMsCore` with any valid fallback
oracle `fb`. -/
theorem queryLongLEMsCore_spec (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) {L fbSteps : ℕ} (hL : 0 < L)
    {fb : (f : ℕ) → f + L ≤ P.length → Option (FallbackWitness idx) × ℕ}
    (hfb : ValidFallbackOracle idx P L fbSteps fb) :
    let res := queryLongLEMsCore idx P L fb
    let occ := longLEMCount P T L
    res.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔ IsLongLEM P T L i i' k) ∧
      res.matchesOut.length = occ ∧
      res.dict = Dictionary.empty (P.length + T.length) ∧
      ((Dynamic.spec (P.length + T.length) (P.length + 1) occ).run
        (Dictionary.empty (P.length + T.length)) res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) occ).ValidHistory
        (Dictionary.empty (P.length + T.length)) res.ops ∧
      (∀ p, p <+: res.ops →
        (Dictionary.dom (((Dynamic.spec (P.length + T.length) (P.length + 1) occ).run
          (Dictionary.empty (P.length + T.length)) p).1)).card ≤ occ) ∧
      countInserts res.ops = occ ∧
      countQueries res.ops = occ ∧
      countDeletes res.ops = occ ∧
      res.ops.length = 3 * occ ∧
      res.steps ≤ (27 + fbSteps) * P.length + 18 * occ + 6 := by
  have hlen_of_exact : ∀ (out : List (ℕ × ℕ × ℕ)), out.Nodup →
      (∀ i i' k, (i, i', k) ∈ out ↔ IsLongLEM P T L i i' k) →
      out.length = longLEMCount P T L := by
    intro out hnd hmem
    classical
    rw [longLEMCount_eq, ← List.toFinset_card_of_nodup hnd]
    congr 1; ext ⟨i, i', k⟩
    rw [List.mem_toFinset, mem_longLEMSet_iff, hmem]
  have hpeak : ∀ (ops : List (Dynamic.Op (P.length + T.length))),
      (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
        (Dictionary.empty (P.length + T.length)) ops →
      ∀ p, p <+: ops →
        (Dictionary.dom (((Dynamic.spec (P.length + T.length) (P.length + 1)
          (longLEMCount P T L)).run (Dictionary.empty (P.length + T.length)) p).1)).card ≤
          longLEMCount P T L := by
    intro ops hvh p ⟨q, hq⟩
    rw [← hq, StateTransitionSpec.validHistory_append] at hvh
    exact Dynamic.card_dom_run_empty_le hvh.1
  dsimp only [queryLongLEMsCore]
  by_cases hLP : L ≤ P.length
  · rw [dite_eq_left_of_eq_true (eq_true hLP)]
    have hnot1 : ¬ (P.length - L + 1 + L ≤ P.length) := by omega
    have hinit : if h1 : P.length - L + 1 + L ≤ P.length then
        IntervalDictInv idx P L (P.length - L + 1) h1 none (Dictionary.empty (P.length + T.length))
      else (none : Option (SaLcpInterval idx)) = none ∧ Dictionary.empty (P.length + T.length) =
        Dictionary.empty (P.length + T.length) := by
      rw [dite_eq_right_of_eq_false (eq_false hnot1)]
      exact ⟨rfl, rfl⟩
    have hloop := queryLongLEMsLoopCore_spec idx hP hL hfb (P.length - L) (by omega)
      none (Dictionary.empty (P.length + T.length)) hinit
    dsimp only at hloop
    obtain ⟨hemp, hnd, hmem, hrun, hvh, hins, hqry, hdel, hst⟩ := hloop
    have hup : P.length - L + 1 + (if P.length - L + 1 + L ≤ P.length then 1 else 0) =
        P.length + 1 - L := by
      rw [ite_eq_right_iff.mpr (fun h => (hnot1 h).elim)]; omega
    have hmem_all : ∀ i i' k,
        (i, i', k) ∈ (queryLongLEMsLoopCore idx P L fb (P.length - L) (by omega) none
          (Dictionary.empty (P.length + T.length))).matchesOut ↔ IsLongLEM P T L i i' k := by
      intro i i' k
      rw [hmem, hup]
      refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
      have h1 := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
        ((isLongLEM_iff P T L i i' k).mp h).1).1).2.1
      have h2 := ((isLongLEM_iff P T L i i' k).mp h).2
      omega
    have hins_eq : countInserts (queryLongLEMsLoopCore idx P L fb (P.length - L) (by omega) none
        (Dictionary.empty (P.length + T.length))).ops = longLEMCount P T L := by
      rw [hins, show P.length - L + 1 = P.length + 1 - L by omega,
        sum_occEndAt_eq_longLEMCount P T L]
    have hstart_sum : ∑ j ∈ Finset.range (P.length + 1 - L), occStartAt P T L j =
        longLEMCount P T L := by
      rw [← sum_occStartAt_eq_longLEMCount P T L]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      rw [Finset.mem_range] at hj hnot
      rw [occStartAt_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨i, i', k⟩ ht hi
      dsimp only at hi; subst hi
      have h := mem_longLEMSet_iff.mp ht
      have h1 := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
        ((isLongLEM_iff P T L i i' k).mp h).1).1).2.1
      have h2 := ((isLongLEM_iff P T L i i' k).mp h).2
      omega
    have hqry_eq : countQueries (queryLongLEMsLoopCore idx P L fb (P.length - L) (by omega) none
        (Dictionary.empty (P.length + T.length))).ops = longLEMCount P T L := by
      rw [hqry, hup, hstart_sum]
    have hdel_eq : countDeletes (queryLongLEMsLoopCore idx P L fb (P.length - L) (by omega) none
        (Dictionary.empty (P.length + T.length))).ops = longLEMCount P T L := by
      rw [hdel, hup, hstart_sum]
    have hmul_le : (27 + fbSteps) * (P.length - L + 1) ≤ (27 + fbSteps) * P.length :=
      Nat.mul_le_mul_left _ (by omega)
    refine ⟨hnd, hmem_all, hlen_of_exact _ hnd hmem_all, hemp, hrun, hvh, hpeak _ hvh,
      hins_eq, hqry_eq, hdel_eq,
      by rw [length_eq_counts, hins_eq, hqry_eq, hdel_eq]; omega,
      by rw [hins_eq, hqry_eq] at hst; omega⟩
  · rw [dite_eq_right_of_eq_false (eq_false hLP)]
    have hocc0 : longLEMCount P T L = 0 := by
      rw [longLEMCount_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨i, i', k⟩ ht
      have h := mem_longLEMSet_iff.mp ht
      have h1 := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
        ((isLongLEM_iff P T L i i' k).mp h).1).1).2.1
      have h2 := ((isLongLEM_iff P T L i i' k).mp h).2
      omega
    have hmem0 :
        ∀ i i' k, (i, i', k) ∈ ([] : List (ℕ × ℕ × ℕ)) ↔ IsLongLEM P T L i i' k := by
      intro i i' k
      simp only [List.not_mem_nil, false_iff]
      intro h
      have h1 := ((isExactMatch_iff P T i i' k).mp ((isLEM_iff P T i i' k).mp
        ((isLongLEM_iff P T L i i' k).mp h).1).1).2.1
      have h2 := ((isLongLEM_iff P T L i i' k).mp h).2
      omega
    dsimp only
    refine ⟨List.nodup_nil, hmem0, by simp [hocc0], rfl, rfl, trivial,
      hpeak [] trivial, by rw [countInserts_nil, hocc0], by rw [countQueries_nil, hocc0],
      by rw [countDeletes_nil, hocc0], by simp [hocc0], by omega⟩

/-! ## Algorithm 1: Long LEM Query Given Augmented Matching Statistics (`main.tex:259, 283, 288`) -/

/-- `O(1)` length-`L` fallback using `AugMatchingStats` (`main.tex:283`): checks `MS[f].len = L`
and returns `(MS[f].row, MS[f].suff, MS[f].i, MS[f].w, MS[f].x)` in `1` step. -/
def msFallback (idx : OptBWTRL T hT) (P : List α) (ms : AugMatchingStats idx P) (L : ℕ)
    (f : ℕ) (hf : f + L ≤ P.length) : Option (FallbackWitness idx) × ℕ :=
  if hL : 0 < L then
    let idxF : Fin P.length := ⟨f, by omega⟩
    if ms.base.len idxF = L then
      (some (ms.base.row idxF, ms.base.suff idxF, ms.i idxF, ms.w idxF, ms.x idxF), 1)
    else
      (none, 1)
  else (none, 1)

/-- `msFallback` is a valid `O(1)` fallback oracle (`fbSteps = 1`). -/
theorem msFallback_valid (idx : OptBWTRL T hT) (P : List α) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) :
    ValidFallbackOracle idx P L 1 (msFallback idx P ms L) := by
  intro f hf hall_le
  dsimp only [msFallback]
  rw [dite_eq_left_of_eq_true (eq_true hL)]
  let idxF : Fin P.length := ⟨f, by omega⟩
  have hQ_len : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
  by_cases heq : ms.base.len idxF = L
  · rw [ite_eq_left_iff.mpr fun h => (h heq).elim]
    refine ⟨le_rfl, ms.base.row_lt idxF, (ms.base.sa_row idxF).symm, (ms.i_mem idxF).1,
      (ms.i_mem idxF).2, (ms.w_mem idxF).1, (ms.w_mem idxF).2, (ms.x_mem idxF).1,
      (ms.x_mem idxF).2, ?_⟩
    have hlcp : List.lcpLen (P.drop f) (T.drop (saVal T (ms.base.row idxF))) = L := by
      rw [ms.base.sa_row idxF, List.lcpLen_comm, ms.base.lcp_eq idxF, heq]
    have hle := List.le_lcpLen_iff.mp (le_of_eq hlcp.symm)
    rw [List.prefix_iff_eq_take, hQ_len]
    exact hle.2.2
  · rw [ite_eq_right_iff.mpr fun h => (heq h).elim]
    refine ⟨le_rfl, fun r hr hpref => ?_⟩
    have hlcp_ge : L ≤ List.lcpLen (P.drop f) (T.drop (saVal T r)) := by
      rw [List.le_lcpLen_iff]
      refine ⟨by simp; omega, by have := hpref.length_le; rwa [hQ_len] at this, ?_⟩
      exact (List.prefix_iff_eq_take.mp hpref).trans (by rw [hQ_len])
    have hmax : List.lcpLen (P.drop f) (T.drop (saVal T r)) ≤ ms.base.len idxF := by
      rw [ms.base.len_eq idxF]
      exact lcpLen_le_maxSuffixLcp P T f (saVal_lt T hr)
    have hle := hall_le (ms.base.row idxF) (ms.base.row_lt idxF)
    rw [ms.base.sa_row idxF, List.lcpLen_comm, ms.base.lcp_eq idxF] at hle
    exact heq (le_antisymm hle (le_trans hlcp_ge hmax))

/-- **Long `sa_lcp`-interval advancement** (`main.tex:274-286`) given `OptBWTRL` and
`AugMatchingStats`. -/
def advanceLongSaLcp (idx : OptBWTRL T hT) (P : List α) (ms : AugMatchingStats idx P)
    (L f : ℕ) (hf : f + L ≤ P.length) (ivPrev : Option (SaLcpInterval idx))
    (dict : Dictionary.State (P.length + T.length)) : AdvanceRes idx (P.length + T.length) :=
  advanceLongSaLcpCore idx P L (msFallback idx P ms L) f hf ivPrev dict

/-- **Exact specification of `advanceLongSaLcp`** (`main.tex:274-286`): outputs all `L`-long LEMs
starting at `f + 1`, updates the balanced `sa_lcp`-interval to `P[f..f+L)`, executes
`occ_{end, f+L}` inserts and `occ_{start, f+1}` queries/deletes, and uses at most
`28 + 13 * occ_{start, f+1} + 5 * occ_{end, f+L}` primitive steps. -/
theorem advanceLongSaLcp_spec (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L f : ℕ} (hL : 0 < L) (hf : f + L ≤ P.length)
    (ivPrev : Option (SaLcpInterval idx)) (dict : Dictionary.State (P.length + T.length))
    (hprev : if h1 : f + 1 + L ≤ P.length then
        IntervalDictInv idx P L (f + 1) h1 ivPrev dict
      else ivPrev = none ∧ dict = Dictionary.empty (P.length + T.length)) :
    let res := advanceLongSaLcp idx P ms L f hf ivPrev dict
    let startCnt := if f + 1 + L ≤ P.length then occStartAt P T L (f + 1) else 0
    IntervalDictInv idx P L f hf res.iv res.dict ∧
      res.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔
        IsLongLEM P T L i i' k ∧ f + 1 + L ≤ P.length ∧ i = f + 1) ∧
      ((Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).run
        dict res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) (longLEMCount P T L)).ValidHistory
        dict res.ops ∧
      countInserts res.ops = occEndAt P T L (f + L) ∧
      countQueries res.ops = startCnt ∧
      countDeletes res.ops = startCnt ∧
      res.steps ≤ 28 + 13 * startCnt + 5 * occEndAt P T L (f + L) :=
  advanceLongSaLcpCore_spec idx hP hL (msFallback_valid idx P ms hL) hf ivPrev dict hprev

/-- **Main Long LEM Query Algorithm** (`main.tex:259, 288`): given `OptBWTRL` of `T` and
`AugMatchingStats` of `P`, outputs all `L`-long LEMs of `P` with respect to `T`. -/
def queryLongLEMs (idx : OptBWTRL T hT) (P : List α) (ms : AugMatchingStats idx P)
    (L : ℕ) : OutputRes (P.length + T.length) :=
  queryLongLEMsCore idx P L (msFallback idx P ms L)

/-- **Correctness of `queryLongLEMs`** (`main.tex:288`): outputs every `L`-long LEM of `P` with
respect to `T` exactly once (`Nodup`) and leaves the dynamic dictionary empty. -/
theorem queryLongLEMs_correct (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) :
    let res := queryLongLEMs idx P ms L
    res.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔ IsLongLEM P T L i i' k) ∧
      res.dict = Dictionary.empty (P.length + T.length) := by
  have h := queryLongLEMsCore_spec idx hP hL (msFallback_valid idx P ms hL)
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- **Exact complexity and upstream `Dynamic.spec` certificate of `queryLongLEMs`**
(`main.tex:288`):
* `res.matchesOut.length = occ`,
* `res.ops` is a valid history of `Cslib.DataStructure.Dictionary.Dynamic.spec (m+n) (m+1) occ`
  with peak dictionary size `≤ occ` on every prefix,
* exact counts: `occ` inserts, `occ` queries, `occ` deletes (`3 * occ` total dictionary ops),
* primitive steps `≤ 28 * m + 18 * occ + 6`,
* total word space `idx.wordSpace + occ ≤ 40 * numRuns T + occ`. -/
theorem queryLongLEMs_complexity (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) :
    let res := queryLongLEMs idx P ms L
    let occ := longLEMCount P T L
    res.matchesOut.length = occ ∧
      ((Dynamic.spec (P.length + T.length) (P.length + 1) occ).run
        (Dictionary.empty (P.length + T.length)) res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) occ).ValidHistory
        (Dictionary.empty (P.length + T.length)) res.ops ∧
      (∀ p, p <+: res.ops →
        (Dictionary.dom (((Dynamic.spec (P.length + T.length) (P.length + 1) occ).run
          (Dictionary.empty (P.length + T.length)) p).1)).card ≤ occ) ∧
      countInserts res.ops = occ ∧
      countQueries res.ops = occ ∧
      countDeletes res.ops = occ ∧
      res.ops.length = 3 * occ ∧
      res.steps ≤ 28 * P.length + 18 * occ + 6 ∧
      idx.wordSpace + occ ≤ 40 * numRuns T + occ := by
  have h := queryLongLEMsCore_spec idx hP hL (msFallback_valid idx P ms hL)
  have hsp := idx.wordSpace_le
  exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2, by omega⟩

/-- **Expected `O(m + occ)` time bound** (`main.tex:259, 288`): when each dynamic dictionary
operation costs at most `C` (`O(1)` expected time via dynamic hashing), total query time is
`≤ 28 * m + (18 + 3 * C) * occ + 6`. -/
theorem queryLongLEMs_expected_time (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) (C : ℕ) :
    let res := queryLongLEMs idx P ms L
    let occ := longLEMCount P T L
    res.steps + res.ops.length * C ≤ 28 * P.length + (18 + 3 * C) * occ + 6 := by
  have h := queryLongLEMs_complexity idx hP ms hL
  dsimp only at h ⊢
  rw [h.2.2.2.2.2.2.2.1]
  have hst := h.2.2.2.2.2.2.2.2.1
  have hmul : 3 * longLEMCount P T L * C = 3 * C * longLEMCount P T L := by ring
  have hadd : (18 + 3 * C) * longLEMCount P T L =
      18 * longLEMCount P T L + 3 * C * longLEMCount P T L := by ring
  omega

/-- **Parametric / deterministic time bound** (`main.tex:288, 291`): for any real per-operation
dictionary cost `t_dict ≥ 0` (in particular, `t_dict = C * √(log occ / log log occ)` for
deterministic exponential search trees), total query time is
`≤ 28 * m + (18 + 3 * t_dict) * occ + 6`. -/
theorem queryLongLEMs_parametric_time (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) {t_dict : ℝ} :
    let res := queryLongLEMs idx P ms L
    let occ := longLEMCount P T L
    (res.steps : ℝ) + (res.ops.length : ℝ) * t_dict ≤
      28 * (P.length : ℝ) + (18 + 3 * t_dict) * (occ : ℝ) + 6 := by
  have h := queryLongLEMs_complexity idx hP ms hL
  dsimp only at h ⊢
  have hops : (queryLongLEMs idx P ms L).ops.length = 3 * longLEMCount P T L :=
    h.2.2.2.2.2.2.2.1
  have hst : ((queryLongLEMs idx P ms L).steps : ℝ) ≤
      (28 * P.length + 18 * longLEMCount P T L + 6 : ℕ) := by
    exact_mod_cast h.2.2.2.2.2.2.2.2.1
  rw [hops]
  push_cast at hst ⊢
  linarith

/-! ## Algorithm 2: Direct Long LEM Query Without Matching Statistics (`main.tex:288, 291`) -/

/-- Backward-search `SaLcpInterval` computation for an arbitrary string `Q` using `Q.length` calls
to `extendSaLcpWithRankSelect` starting from `SaLcpInterval.emptyString` (`main.tex:288`). -/
def extendIntervalRS (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst) :
    List α → Option (SaLcpInterval idx) × ℕ
  | [] => (some (SaLcpInterval.emptyString idx), 1)
  | c :: Q =>
    let res1 := extendIntervalRS idx rs Q
    match res1.1 with
    | none => (none, res1.2 + 1)
    | some iv =>
      let res2 := extendSaLcpWithRankSelect idx rs iv c
      (res2.1, res1.2 + res2.2 + 1)

/-- Exact specification of `extendIntervalRS`: computes the valid `SaLcpInterval` of `Q` (or `none`
if `Q` does not occur in `T`) in at most `Q.length * (10 * rs.queryTime + 13) + 1` steps. -/
theorem extendIntervalRS_spec (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst) :
    ∀ (Q : List α), (∀ c ∈ Q, c ≠ sentinelChar T hT) →
      let res := extendIntervalRS idx rs Q
      (match res.1 with
        | none => ∀ r < T.length, ¬ (Q <+: T.drop (saVal T r))
        | some iv => iv.Valid idx Q) ∧
      res.2 ≤ Q.length * (10 * rs.queryTime + 13) + 1 := by
  intro Q
  induction Q with
  | nil =>
    intro _
    exact ⟨SaLcpInterval.valid_emptyString idx, by dsimp only [extendIntervalRS]; omega⟩
  | cons c Q ih =>
    intro hQ
    have hc : c ≠ sentinelChar T hT := hQ c (List.mem_cons_self ..)
    have hQ' : ∀ x ∈ Q, x ≠ sentinelChar T hT := fun x hx => hQ x (List.mem_cons_of_mem c hx)
    obtain ⟨h1, hst1⟩ := ih hQ'
    dsimp only [extendIntervalRS]
    cases hres1 : (extendIntervalRS idx rs Q).1 with
    | none =>
      rw [hres1] at h1
      refine ⟨fun r hr hpref => ?_, by dsimp only [List.length_cons]; nlinarith⟩
      obtain ⟨rPrev, hrPrev, _, hQ_prev, _⟩ := (cons_prefix_iff_exists_lfMap hT hc hr).mp hpref
      exact h1 rPrev hrPrev hQ_prev
    | some iv =>
      rw [hres1] at h1
      have h2 := extendSaLcpWithRankSelect_spec idx rs h1 hc
      dsimp only at h2
      refine ⟨h2.1, ?_⟩
      have h2s := h2.2
      dsimp only [List.length_cons]
      nlinarith

/-- Length-`L` fallback oracle without matching statistics (`main.tex:288`): runs
`extendIntervalRS` on `(P.drop f).take L` in `≤ L * (10 * rs.queryTime + 13) + 1` steps. -/
def rsFallback (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst) (P : List α) (L : ℕ)
    (f : ℕ) (_ : f + L ≤ P.length) : Option (FallbackWitness idx) × ℕ :=
  let res := extendIntervalRS idx rs ((P.drop f).take L)
  match res.1 with
  | none => (none, res.2)
  | some iv => (some (iv.d, iv.saD, iv.j, iv.w, iv.x), res.2)

/-- `rsFallback` is a valid fallback oracle with step budget `L * (10 * rs.queryTime + 13) + 1`. -/
theorem rsFallback_valid (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst)
    {P : List α} (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (L : ℕ) :
    ValidFallbackOracle idx P L (L * (10 * rs.queryTime + 13) + 1) (rsFallback idx rs P L) := by
  intro f hf _
  have hQ_mem : ∀ c ∈ (P.drop f).take L, c ≠ sentinelChar T hT :=
    fun c hc => hP c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  have hspec := extendIntervalRS_spec idx rs ((P.drop f).take L) hQ_mem
  dsimp only at hspec
  have hlen : ((P.drop f).take L).length = L := List.length_take_of_le (by simp; omega)
  rw [hlen] at hspec
  dsimp only [rsFallback]
  cases hres : (extendIntervalRS idx rs ((P.drop f).take L)).1 with
  | none =>
    rw [hres] at hspec
    exact ⟨hspec.2, hspec.1⟩
  | some iv =>
    rw [hres] at hspec
    have hiv := hspec.1
    refine ⟨hspec.2, lt_of_le_of_lt hiv.d_le_e hiv.e_lt, hiv.saD_eq, hiv.j_mem.1, hiv.j_mem.2,
      hiv.w_mem.1, hiv.w_mem.2, hiv.x_mem.1, hiv.x_mem.2,
      (hiv.saInterval_iff iv.d (lt_of_le_of_lt hiv.d_le_e hiv.e_lt)).mpr
        ⟨hiv.b_le_d, hiv.d_le_e⟩⟩

/-- **Direct Long LEM Query Algorithm without Matching Statistics** (`main.tex:288, 291`):
uses `RankSelectDS` on `L_{first}` to compute length-`L` fallback intervals on demand in
`O(L * t_RS)` time per window, achieving `O(m * L * t_RS + occ)` expected time (i.e.
`O(m * L * log log_w σ + occ)` when `t_RS = O(log log_w σ)`). -/
def queryLongLEMsWithoutMS (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst)
    (P : List α) (L : ℕ) : OutputRes (P.length + T.length) :=
  queryLongLEMsCore idx P L (rsFallback idx rs P L)

/-- **Correctness of `queryLongLEMsWithoutMS`** (`main.tex:288, 291`). -/
theorem queryLongLEMsWithoutMS_correct (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst)
    {P : List α} (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) {L : ℕ} (hL : 0 < L) :
    let res := queryLongLEMsWithoutMS idx rs P L
    res.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔ IsLongLEM P T L i i' k) ∧
      res.dict = Dictionary.empty (P.length + T.length) := by
  have h := queryLongLEMsCore_spec idx hP hL (rsFallback_valid idx rs hP L)
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- **Complexity of `queryLongLEMsWithoutMS`** (`main.tex:288, 291`): performs exact `3 * occ`
admissible `Dynamic.spec` operations with peak dictionary size `≤ occ`, and uses
`≤ (28 + L * (10 * rs.queryTime + 13)) * m + 18 * occ + 6` primitive steps
(`O(m * L * log log_w σ + occ)` expected time when `rs.queryTime = O(log log_w σ)`). -/
theorem queryLongLEMsWithoutMS_complexity (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst)
    {P : List α} (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) {L : ℕ} (hL : 0 < L) :
    let res := queryLongLEMsWithoutMS idx rs P L
    let occ := longLEMCount P T L
    res.matchesOut.length = occ ∧
      (Dynamic.spec (P.length + T.length) (P.length + 1) occ).ValidHistory
        (Dictionary.empty (P.length + T.length)) res.ops ∧
      res.ops.length = 3 * occ ∧
      res.steps ≤ (28 + L * (10 * rs.queryTime + 13)) * P.length + 18 * occ + 6 := by
  have h := queryLongLEMsCore_spec idx hP hL (rsFallback_valid idx rs hP L)
  refine ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hst := h.2.2.2.2.2.2.2.2.2.2.2
  have hcoeff : 27 + (L * (10 * rs.queryTime + 13) + 1) = 28 + L * (10 * rs.queryTime + 13) := by
    omega
  rwa [hcoeff] at hst

/-! ## Matching-Statistics Composition Corollaries (`main.tex:105, 288, 297`) -/

/-- **General MS-oracle composition** (`main.tex:105, 288, 297`): combining any augmented
matching-statistics computation costing `t_MS` time and `s_MS` space with `queryLongLEMs`
(using an `O(C)`-per-op dynamic dictionary) answers all `L`-long LEM queries in total time
`≤ t_MS + 28 * m + (18 + 3 * C) * occ + 6` and total space `≤ s_MS + 40 * r + occ`. -/
theorem queryLongLEMs_with_ms_oracle (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) (t_MS s_MS C : ℕ) :
    let res := queryLongLEMs idx P ms L
    let occ := longLEMCount P T L
    res.matchesOut.Nodup ∧
      (∀ i i' k, (i, i', k) ∈ res.matchesOut ↔ IsLongLEM P T L i i' k) ∧
      t_MS + (res.steps + res.ops.length * C) ≤
        t_MS + 28 * P.length + (18 + 3 * C) * occ + 6 ∧
      s_MS + (idx.wordSpace + occ) ≤ s_MS + 40 * numRuns T + occ := by
  have hcorr := queryLongLEMs_correct idx hP ms hL
  have htime := queryLongLEMs_expected_time idx hP ms hL C
  have hsp := idx.wordSpace_le
  exact ⟨hcorr.1, hcorr.2.1, by omega, by omega⟩

/-- **Uncompressed `O(m + occ)` expected-time corollary** (`main.tex:288, 297`): when matching
statistics are computed in `t_MS ≤ c_MS * m` time (as in uncompressed string indexes), total
long-LEM query time is `≤ (c_MS + 28) * m + (18 + 3 * C) * occ + 6` (`O(m + occ)`). -/
theorem queryLongLEMs_uncompressed_linear (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) {t_MS c_MS C : ℕ} (htMS : t_MS ≤ c_MS * P.length) :
    let res := queryLongLEMs idx P ms L
    let occ := longLEMCount P T L
    t_MS + (res.steps + res.ops.length * C) ≤
      (c_MS + 28) * P.length + (18 + 3 * C) * occ + 6 := by
  have htime := queryLongLEMs_expected_time idx hP ms hL C
  dsimp only at htime ⊢
  have hmul : (c_MS + 28) * P.length = c_MS * P.length + 28 * P.length := by ring
  omega

/-- **Block-tree compressed-space corollary** (`main.tex:105`): when matching statistics are
computed in `t_MS ≤ c_MS * m * logFactor` time and `s_MS ≤ c_S * delta * logFactor` words
(for `logFactor = ⌈log(n / δ)⌉`), total long-LEM query time is `O(m * log(n / δ) + occ)` and
total space is `O(r + δ * log(n / δ) + occ)`. -/
theorem queryLongLEMs_block_tree (idx : OptBWTRL T hT) {P : List α}
    (hP : ∀ c ∈ P, c ≠ sentinelChar T hT) (ms : AugMatchingStats idx P)
    {L : ℕ} (hL : 0 < L) {t_MS s_MS c_MS c_S delta logFactor C : ℕ}
    (hlog : 1 ≤ logFactor) (htMS : t_MS ≤ c_MS * P.length * logFactor)
    (hsMS : s_MS ≤ c_S * delta * logFactor) :
    let res := queryLongLEMs idx P ms L
    let occ := longLEMCount P T L
    t_MS + (res.steps + res.ops.length * C) ≤
      (c_MS + 28) * P.length * logFactor + (18 + 3 * C) * occ + 6 ∧
      s_MS + (idx.wordSpace + occ) ≤
        c_S * delta * logFactor + 40 * numRuns T + occ := by
  have htime := queryLongLEMs_expected_time idx hP ms hL C
  have hsp := idx.wordSpace_le
  dsimp only at htime ⊢
  have h1 : 28 * P.length ≤ 28 * P.length * logFactor :=
    Nat.le_mul_of_pos_right _ hlog
  have h2 : (c_MS + 28) * P.length * logFactor =
      c_MS * P.length * logFactor + 28 * P.length * logFactor := by ring
  exact ⟨by omega, by omega⟩

end LongLEMQuery

end Papers.arxiv_2505_15698
