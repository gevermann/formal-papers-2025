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

public import Papers.arxiv_2505_15698.OptBWTRL
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Balanced `sa_lcp`-Intervals and Backward Extension

Formalization of Sections 3.2 and 3.2.1 of `arXiv:2505.15698` (`main.tex:258-273`):

* The 13-tuple `SaLcpInterval` `(b, d, e, SA[b], SA[d], SA[e], i, j, k, v, w, x, y)` and its
  validity invariant `SaLcpInterval.Valid`, bridged to `Cslib.Algorithms.Lean.SuffixArray.search`.
* Exact run-count `runsInIntervalRange` (`r_P`), equality with BWT runs intersecting `[b, e]`,
  and the sharp alternation bound `r_P ≤ 2 * nonMatchCount + 1` (`main.tex:279`, sharpened from
  `O(occ_{start, f+1})` to include the additive `+ 1`).
* **Balanced `sa_lcp`-interval extension** (`main.tex:265-273`):
  - `buildExtendedSaLcp`: shared `O(1)` (`< 12` move steps) endpoint update with exact
    run-boundary pointer formulas `v' = SA⁺_φ[î] - 1` and `y' = SA⁻_{index}[k̂] - 1`.
  - `extendSaLcpByRuns`: `O(r_P)`-time (`≤ 3 * r_P + 13` steps) extension using `ND` and `PD`
    (the rank-select `O(t_RS)` variant is in `RankSelect.lean`).

All positions are `0`-based in `[0, n)` (corresponding to `[1, n]` in the paper).
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler
open Finset

section SaLcpDef

variable {α : Type*} [LinearOrder α]

/-- The 13-tuple **balanced `sa_lcp`-interval** (`main.tex:261`):
`(b, d, e, SA[b], SA[d], SA[e], i, j, k, v, w, x, y)` over an `OptBWTRL` index. -/
structure SaLcpInterval {T : List α} {hT : IsSentinelTerminated T} (idx : OptBWTRL T hT) where
  /-- Top SA index `b`. -/
  b : ℕ
  /-- Middle SA index `d ∈ [b, e]`. -/
  d : ℕ
  /-- Bottom SA index `e`. -/
  e : ℕ
  /-- Suffix-array value `SA[b]`. -/
  saB : ℕ
  /-- Suffix-array value `SA[d]`. -/
  saD : ℕ
  /-- Suffix-array value `SA[e]`. -/
  saE : ℕ
  /-- `B(I_{LF})` input interval containing `b`. -/
  i : Fin idx.lfDS.seq.k
  /-- `B(I_{LF})` input interval containing `d`. -/
  j : Fin idx.lfDS.seq.k
  /-- `B(I_{LF})` input interval containing `e`. -/
  k : Fin idx.lfDS.seq.k
  /-- `B(I_φ)` input interval containing `SA[b]`. -/
  v : Fin idx.phiDS.base.seq.k
  /-- `B(I_φ)` input interval containing `SA[d]`. -/
  w : Fin idx.phiDS.base.seq.k
  /-- `B(I_{SA})` input interval containing `SA[d]`. -/
  x : Fin idx.phiInvDS.base.seq.k
  /-- `B(I_{SA})` input interval containing `SA[e]`. -/
  y : Fin idx.phiInvDS.base.seq.k

/-- Validity invariant for a balanced `sa_lcp`-interval of a nonempty-occurrence string `Q` in `T`
(`main.tex:261`). -/
structure SaLcpInterval.Valid {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) (Q : List α) (iv : SaLcpInterval idx) : Prop where
  /-- `b ≤ d`. -/
  b_le_d : iv.b ≤ iv.d
  /-- `d ≤ e`. -/
  d_le_e : iv.d ≤ iv.e
  /-- `e < |T|`. -/
  e_lt : iv.e < T.length
  /-- `[b, e]` is the exact suffix-array interval of `Q`. -/
  saInterval_iff : ∀ r, r < T.length → (Q <+: T.drop (saVal T r) ↔ iv.b ≤ r ∧ r ≤ iv.e)
  /-- `saB = SA[b]`. -/
  saB_eq : iv.saB = saVal T iv.b
  /-- `saD = SA[d]`. -/
  saD_eq : iv.saD = saVal T iv.d
  /-- `saE = SA[e]`. -/
  saE_eq : iv.saE = saVal T iv.e
  /-- `b` lies in input interval `i` of `B(I_{LF})`. -/
  i_mem : idx.lfDS.seq.p iv.i ≤ iv.b ∧ iv.b < idx.lfDS.seq.pEnd iv.i
  /-- `d` lies in input interval `j` of `B(I_{LF})`. -/
  j_mem : idx.lfDS.seq.p iv.j ≤ iv.d ∧ iv.d < idx.lfDS.seq.pEnd iv.j
  /-- `e` lies in input interval `k` of `B(I_{LF})`. -/
  k_mem : idx.lfDS.seq.p iv.k ≤ iv.e ∧ iv.e < idx.lfDS.seq.pEnd iv.k
  /-- `SA[b]` lies in input interval `v` of `B(I_φ)`. -/
  v_mem : idx.phiDS.base.seq.p iv.v ≤ iv.saB ∧ iv.saB < idx.phiDS.base.seq.pEnd iv.v
  /-- `SA[d]` lies in input interval `w` of `B(I_φ)`. -/
  w_mem : idx.phiDS.base.seq.p iv.w ≤ iv.saD ∧ iv.saD < idx.phiDS.base.seq.pEnd iv.w
  /-- `SA[d]` lies in input interval `x` of `B(I_{SA})`. -/
  x_mem : idx.phiInvDS.base.seq.p iv.x ≤ iv.saD ∧ iv.saD < idx.phiInvDS.base.seq.pEnd iv.x
  /-- `SA[e]` lies in input interval `y` of `B(I_{SA})`. -/
  y_mem : idx.phiInvDS.base.seq.p iv.y ≤ iv.saE ∧ iv.saE < idx.phiInvDS.base.seq.pEnd iv.y

namespace SaLcpInterval

variable {T : List α} {hT : IsSentinelTerminated T} {idx : OptBWTRL T hT}

theorem Valid.b_le_e {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q) : iv.b ≤ iv.e :=
  le_trans h.b_le_d h.d_le_e

theorem Valid.i_le_j {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q) : iv.i ≤ iv.j := by
  have hi := idx.lfDS.seq.inputIdx_eq_of_mem h.i_mem.1 h.i_mem.2
  have hj := idx.lfDS.seq.inputIdx_eq_of_mem h.j_mem.1 h.j_mem.2
  rw [← hi, ← hj]
  exact idx.lfDS.seq.inputIdx_mono h.b_le_d (by have := h.d_le_e; have := h.e_lt; omega)

theorem Valid.j_le_k {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q) : iv.j ≤ iv.k := by
  have hj := idx.lfDS.seq.inputIdx_eq_of_mem h.j_mem.1 h.j_mem.2
  have hk := idx.lfDS.seq.inputIdx_eq_of_mem h.k_mem.1 h.k_mem.2
  rw [← hj, ← hk]
  exact idx.lfDS.seq.inputIdx_mono h.d_le_e h.e_lt

theorem Valid.i_le_k {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q) : iv.i ≤ iv.k :=
  le_trans h.i_le_j h.j_le_k

/-- Bridge to `Cslib.Algorithms.Lean.SuffixArray.search`: a valid `SaLcpInterval` for `Q` has
`search T (suffixArray T) Q = (iv.b, iv.e + 1)`. -/
theorem Valid.search_eq {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q) :
    search T (suffixArray T) Q = (iv.b, iv.e + 1) := by
  obtain ⟨hlo_le, hhi_le, hspec⟩ := search_spec (isSuffixArray_suffixArray T) Q
  rw [length_suffixArray] at hhi_le
  set lo := (search T (suffixArray T) Q).1
  set hi := (search T (suffixArray T) Q).2
  have hiff : ∀ r (hr : r < T.length), (lo ≤ r ∧ r < hi) ↔ (iv.b ≤ r ∧ r ≤ iv.e) := by
    intro r hr
    have h1 := hspec r (by rw [length_suffixArray]; exact hr)
    rw [← saVal_eq_getElem T hr] at h1
    exact h1.symm.trans (h.saInterval_iff r hr)
  have hb_in : lo ≤ iv.b ∧ iv.b < hi := (hiff iv.b (by have := h.b_le_e; have := h.e_lt; omega)).mpr
    ⟨le_rfl, h.b_le_e⟩
  have he_in : lo ≤ iv.e ∧ iv.e < hi := (hiff iv.e h.e_lt).mpr ⟨h.b_le_e, le_rfl⟩
  have hlo_ge : iv.b ≤ lo := ((hiff lo (by omega)).mp ⟨le_rfl, by omega⟩).1
  have hhi_le' : hi - 1 ≤ iv.e := ((hiff (hi - 1) (by omega)).mp ⟨by omega, by omega⟩).2
  exact Prod.ext (by omega) (by omega)

/-- The balanced `sa_lcp`-interval `[0, n - 1]` of the empty string `[]` (`O(1)` time). -/
def emptyString (idx : OptBWTRL T hT) : SaLcpInterval idx :=
  let i0 : Fin idx.lfDS.seq.k := ⟨0, idx.lfDS.seq.hk⟩
  let kl : Fin idx.lfDS.seq.k := ⟨idx.lfDS.seq.k - 1, by have := idx.lfDS.seq.hk; omega⟩
  { b := 0
    d := 0
    e := T.length - 1
    saB := idx.saPlus i0
    saD := idx.saPlus i0
    saE := idx.saMinus kl
    i := i0
    j := i0
    k := kl
    v := idx.saPlusPhi i0
    w := idx.saPlusPhi i0
    x := idx.saPlusIdx i0
    y := idx.saMinusIdx kl }

theorem valid_emptyString (idx : OptBWTRL T hT) : (emptyString idx).Valid idx [] := by
  let i0 : Fin idx.lfDS.seq.k := ⟨0, idx.lfDS.seq.hk⟩
  let kl : Fin idx.lfDS.seq.k := ⟨idx.lfDS.seq.k - 1, by have := idx.lfDS.seq.hk; omega⟩
  have hp0 : idx.lfDS.seq.p i0 = 0 := idx.lfDS.seq.p_zero
  have hpEnd_l : idx.lfDS.seq.pEnd kl = T.length :=
    idx.lfDS.seq.pEnd_of_last (by change ¬ (idx.lfDS.seq.k - 1) + 1 < idx.lfDS.seq.k; omega)
  have hpos : 0 < T.length := hT.pos_length
  dsimp only [emptyString]
  refine
    { b_le_d := le_rfl
      d_le_e := Nat.zero_le _
      e_lt := by change T.length - 1 < T.length; omega
      saInterval_iff := fun r hr => by simp only [List.nil_prefix, true_iff]; omega
      saB_eq := by change idx.saPlus i0 = saVal T 0; rw [idx.saPlus_eq, hp0]
      saD_eq := by change idx.saPlus i0 = saVal T 0; rw [idx.saPlus_eq, hp0]
      saE_eq := by change idx.saMinus kl = saVal T (T.length - 1); rw [idx.saMinus_eq, hpEnd_l]
      i_mem := ⟨by change idx.lfDS.seq.p i0 ≤ 0; rw [hp0],
        by change 0 < idx.lfDS.seq.pEnd i0; have := idx.lfDS.seq.p_lt_pEnd i0; omega⟩
      j_mem := ⟨by change idx.lfDS.seq.p i0 ≤ 0; rw [hp0],
        by change 0 < idx.lfDS.seq.pEnd i0; have := idx.lfDS.seq.p_lt_pEnd i0; omega⟩
      k_mem := ⟨by change idx.lfDS.seq.p kl ≤ T.length - 1; have := idx.lfDS.seq.p_lt kl; omega,
        by change T.length - 1 < idx.lfDS.seq.pEnd kl; rw [hpEnd_l]; omega⟩
      v_mem := idx.saPlusPhi_spec i0
      w_mem := idx.saPlusPhi_spec i0
      x_mem := idx.saPlusIdx_spec i0
      y_mem := idx.saMinusIdx_spec kl }

end SaLcpInterval

/-! ## Run Counts (`r_P`) and the Sharp Alternation Bound (`main.tex:279, 285`) -/

/-- Number of maximal same-character runs of `lFirst` intersecting `[i, k]`. -/
def runsInIntervalRange {m : ℕ} (lFirst : Fin m → α) (i k : Fin m) : ℕ :=
  1 + (Finset.univ.filter fun t : Fin m =>
    i.1 < t.1 ∧ t.1 ≤ k.1 ∧ lFirst ⟨t.1 - 1, by omega⟩ ≠ lFirst t).card

/-- Number of BWT runs of `bwtLast T` intersecting the closed SA-interval `[b, e]`. -/
def bwtRunsInRange (T : List α) (b e : ℕ) : ℕ :=
  1 + ((Finset.Icc (b + 1) e).filter fun r => r ∈ runHeads (bwtLast T)).card

/-- Equation lemma for `bwtRunsInRange`. -/
theorem bwtRunsInRange_eq (T : List α) (b e : ℕ) :
    bwtRunsInRange T b e =
      1 + ((Finset.Icc (b + 1) e).filter fun r => r ∈ runHeads (bwtLast T)).card := by
  rfl

/-- Number of SA rows `r ∈ [b, e]` whose BWT symbol differs from `c`. -/
def nonMatchCount (T : List α) (b e : ℕ) (c : α) : ℕ :=
  ((Finset.Icc b e).filter fun r =>
    if hr : r < T.length then (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c
    else False).card

/-- Equation lemma for `nonMatchCount`. -/
theorem nonMatchCount_eq (T : List α) (b e : ℕ) (c : α) :
    nonMatchCount T b e c =
      ((Finset.Icc b e).filter fun r =>
        if hr : r < T.length then (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c
        else False).card := by
  rfl

/-- For any valid `SaLcpInterval`, `runsInIntervalRange idx.lFirst iv.i iv.k` equals the exact
number of BWT runs intersecting `[iv.b, iv.e]`. -/
theorem runsInIntervalRange_eq_bwtRunsInRange {T : List α} {hT : IsSentinelTerminated T}
    {idx : OptBWTRL T hT} {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q) :
    runsInIntervalRange idx.lFirst iv.i iv.k = bwtRunsInRange T iv.b iv.e := by
  rw [runsInIntervalRange, bwtRunsInRange]
  congr 1
  refine Finset.card_bij (fun (t : Fin idx.lfDS.seq.k) _ => idx.lfDS.seq.p t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at ht ⊢
    obtain ⟨hit, htk, hne⟩ := ht
    have hpt_gt : iv.b < idx.lfDS.seq.p t :=
      lt_of_lt_of_le h.i_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt hit)
    have hpt_le : idx.lfDS.seq.p t ≤ iv.e :=
      le_trans (idx.lfDS.seq.p_strictMono.monotone htk) h.k_mem.1
    have hpt_lt : idx.lfDS.seq.p t < T.length := idx.lfDS.seq.p_lt t
    have hprev_end : idx.lfDS.seq.pEnd ⟨t.1 - 1, by omega⟩ = idx.lfDS.seq.p t := by
      rw [idx.lfDS.seq.pEnd_of_lt (x := ⟨t.1 - 1, by omega⟩) (by dsimp only; omega)]
      congr 1; ext; dsimp only; omega
    have hprev_lt := idx.lfDS.seq.p_lt_pEnd ⟨t.1 - 1, by omega⟩
    rw [hprev_end] at hprev_lt
    have hchar_prev := idx.lFirst_spec ⟨t.1 - 1, by omega⟩ (idx.lfDS.seq.p t - 1)
      (by omega) (by rw [hprev_end]; omega)
    have hchar_cur := idx.lFirst_spec t (idx.lfDS.seq.p t) le_rfl (idx.lfDS.seq.p_lt_pEnd t)
    refine ⟨⟨by omega, hpt_le⟩, ?_⟩
    rw [mem_runHeads_iff, length_bwtLast]
    refine ⟨hpt_lt, Or.inr ?_⟩
    rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
      List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hpt_lt)]
    intro hopt
    exact hne (hchar_prev.symm.trans ((Option.some.inj hopt).trans hchar_cur))
  · intro t₁ _ t₂ _ heq
    exact idx.lfDS.seq.p_strictMono.injective heq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hb1, hre⟩, hhead⟩ := hr
    have hr_lt : r < T.length := lt_of_le_of_lt hre h.e_lt
    let t := idx.lfDS.seq.inputIdx r
    obtain ⟨ht1, ht2⟩ := idx.lfDS.seq.inputIdx_spec hr_lt
    change idx.lfDS.seq.p t ≤ r at ht1
    change r < idx.lfDS.seq.pEnd t at ht2
    have hne_prev : (bwtLast T)[r - 1]'(by rw [length_bwtLast]; omega) ≠
        (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr_lt) := by
      have hhd := ((mem_runHeads_iff (bwtLast T)).mp hhead).2.resolve_left (by omega)
      rw [List.getElem?_eq_getElem (by rw [length_bwtLast]; omega),
        List.getElem?_eq_getElem (by rw [length_bwtLast]; exact hr_lt)] at hhd
      intro heq; exact hhd (congrArg some heq)
    have hpt_eq : idx.lfDS.seq.p t = r := by
      by_contra hne
      have h1 : idx.lfDS.seq.p t ≤ r - 1 := by omega
      have h2 : r - 1 < idx.lfDS.seq.pEnd t := by omega
      have hc1 := idx.lFirst_spec t (r - 1) h1 h2
      have hc2 := idx.lFirst_spec t r ht1 ht2
      exact hne_prev (hc1.trans hc2.symm)
    have hit : iv.i.1 < t.1 := by
      by_contra hle
      have hle' : t ≤ iv.i := not_lt.mp hle
      have hpe : idx.lfDS.seq.p t ≤ idx.lfDS.seq.p iv.i := idx.lfDS.seq.p_strictMono.monotone hle'
      have := h.i_mem.1
      omega
    have htk : t.1 ≤ iv.k.1 := by
      have hk_eq := idx.lfDS.seq.inputIdx_eq_of_mem h.k_mem.1 h.k_mem.2
      rw [← hk_eq]
      exact idx.lfDS.seq.inputIdx_mono hre h.e_lt
    have hprev_end : idx.lfDS.seq.pEnd ⟨t.1 - 1, by omega⟩ = r := by
      calc
        idx.lfDS.seq.pEnd ⟨t.1 - 1, by omega⟩
            = idx.lfDS.seq.p ⟨(t.1 - 1) + 1, by omega⟩ :=
              idx.lfDS.seq.pEnd_of_lt (x := ⟨t.1 - 1, by omega⟩) (by dsimp only; omega)
        _ = idx.lfDS.seq.p t := by congr 1; ext; dsimp only; omega
        _ = r := hpt_eq
    have hprev_lt := idx.lfDS.seq.p_lt_pEnd ⟨t.1 - 1, by omega⟩
    rw [hprev_end] at hprev_lt
    have hc_prev := idx.lFirst_spec ⟨t.1 - 1, by omega⟩ (r - 1) (by omega)
      (by rw [hprev_end]; omega)
    have hc_cur := idx.lFirst_spec t r ht1 ht2
    refine ⟨t, ?_, hpt_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hit, htk, fun heq => hne_prev (hc_prev.trans (heq.trans hc_cur.symm))⟩

/-- **Sharp run alternation bound** (`main.tex:279, 285`, with the necessary additive `+ 1`):
the number of BWT runs intersecting `[iv.b, iv.e]` is at most `2 * nonMatchCount + 1`. -/
theorem runsInIntervalRange_le_two_mul_nonMatch_add_one {T : List α} {hT : IsSentinelTerminated T}
    {idx : OptBWTRL T hT} {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q) (c : α) :
    runsInIntervalRange idx.lFirst iv.i iv.k ≤ 2 * nonMatchCount T iv.b iv.e c + 1 := by
  have hik : iv.i.1 ≤ iv.k.1 := h.i_le_k
  let S : Finset (Fin idx.lfDS.seq.k) :=
    Finset.univ.filter fun t =>
      t = iv.i ∨ (iv.i.1 < t.1 ∧ t.1 ≤ iv.k.1 ∧ idx.lFirst ⟨t.1 - 1, by omega⟩ ≠ idx.lFirst t)
  have hS_card : S.card = runsInIntervalRange idx.lFirst iv.i iv.k := by
    let Tset := Finset.univ.filter fun t : Fin idx.lfDS.seq.k =>
      iv.i.1 < t.1 ∧ t.1 ≤ iv.k.1 ∧ idx.lFirst ⟨t.1 - 1, by omega⟩ ≠ idx.lFirst t
    have hSeq : S = insert iv.i Tset := by
      ext t; simp [S, Tset]
    have hnot : iv.i ∉ Tset := by simp [Tset]
    rw [hSeq, Finset.card_insert_of_notMem hnot, runsInIntervalRange]
    change Tset.card + 1 = 1 + Tset.card
    omega
  let Seq := S.filter fun t => idx.lFirst t = c
  let Sne := S.filter fun t => idx.lFirst t ≠ c
  have hpart : S.card = Seq.card + Sne.card := by
    have hu : Seq ∪ Sne = S := by
      ext t; simp only [Seq, Sne, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint Seq Sne := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Seq, Sne, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    rw [← hu, Finset.card_union_of_disjoint hd]
  -- Partition `Seq` into those with `nd t ≤ k` (which inject into `Sne`) and at most one tail.
  let SeqIn := Seq.filter fun t => idx.nd t ≤ iv.k.1
  let SeqOut := Seq.filter fun t => iv.k.1 < idx.nd t
  have hpartEq : Seq.card = SeqIn.card + SeqOut.card := by
    have hu : SeqIn ∪ SeqOut = Seq := by
      ext t; simp only [SeqIn, SeqOut, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro h1; by_cases hle : idx.nd t ≤ iv.k.1
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨h1, by omega⟩
    have hd : Disjoint SeqIn SeqOut := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [SeqIn, SeqOut, Finset.mem_filter] at h1 h2; omega
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hnd := (isValidND_iff _ _).mp idx.nd_valid
  -- Every `t ∈ SeqIn` maps injectively to `⟨nd t, _⟩ ∈ Sne`.
  have hIn_le : SeqIn.card ≤ Sne.card := by
    refine Finset.card_le_card_of_injOn (fun t =>
      if ht : idx.nd t < idx.lfDS.seq.k then ⟨idx.nd t, ht⟩ else iv.i) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, SeqIn, Seq, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨⟨htS, htc⟩, hnd_le⟩ := ht
      have hlt_k : idx.nd t < idx.lfDS.seq.k := lt_of_le_of_lt hnd_le iv.k.2
      simp only [hlt_k, ↓reduceDIte]
      obtain ⟨hnd_gt, _, hnd_same, hnd_diff⟩ := hnd t
      have ht_ge_i : iv.i.1 ≤ t.1 := by rcases htS with rfl | ⟨h1, _, _⟩ <;> omega
      have hprev_eq : idx.lFirst ⟨idx.nd t - 1, by omega⟩ = idx.lFirst t :=
        hnd_same ⟨idx.nd t - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hdiff_t : idx.lFirst ⟨idx.nd t, hlt_k⟩ ≠ idx.lFirst t := hnd_diff hlt_k
      simp only [Finset.mem_coe, Sne, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Or.inr ⟨by omega, hnd_le, ?_⟩, ?_⟩
      · rw [hprev_eq]; exact hdiff_t.symm
      · rw [← htc]; exact hdiff_t
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, SeqIn, Seq, S, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht₁ ht₂
      have hlt₁ : idx.nd t₁ < idx.lfDS.seq.k := lt_of_le_of_lt ht₁.2 iv.k.2
      have hlt₂ : idx.nd t₂ < idx.lfDS.seq.k := lt_of_le_of_lt ht₂.2 iv.k.2
      simp only [hlt₁, hlt₂, ↓reduceDIte] at heq
      have hnd_eq : idx.nd t₁ = idx.nd t₂ := congrArg Fin.val heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ht₂_gt : iv.i.1 < t₂.1 := by
          rcases ht₁.1.1 with rfl | ⟨h1, _, _⟩ <;> omega
        have ht₂_diff : idx.lFirst ⟨t₂.1 - 1, by omega⟩ ≠ idx.lFirst t₂ := by
          rcases ht₂.1.1 with rfl | ⟨_, _, hd⟩
          · omega
          · exact hd
        have hnd₁ := (hnd t₁).2.2.1 ⟨t₂.1 - 1, by omega⟩ (by dsimp only; omega)
          (by have := (hnd t₂).1; dsimp only; omega)
        rw [ht₁.1.2, ← ht₂.1.2] at hnd₁
        exact ht₂_diff hnd₁
      · have ht₁_gt : iv.i.1 < t₁.1 := by
          rcases ht₂.1.1 with rfl | ⟨h1, _, _⟩ <;> omega
        have ht₁_diff : idx.lFirst ⟨t₁.1 - 1, by omega⟩ ≠ idx.lFirst t₁ := by
          rcases ht₁.1.1 with rfl | ⟨_, _, hd⟩
          · omega
          · exact hd
        have hnd₂ := (hnd t₂).2.2.1 ⟨t₁.1 - 1, by omega⟩ (by dsimp only; omega)
          (by have := (hnd t₁).1; dsimp only; omega)
        rw [ht₂.1.2, ← ht₁.1.2] at hnd₂
        exact ht₁_diff hnd₂
  -- At most one element of `Seq` can have `nd t > k`.
  have hOut_le : SeqOut.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
    simp only [SeqOut, Seq, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht₂_gt : iv.i.1 < t₂.1 := by
        rcases ht₁.1.1 with rfl | ⟨h1, _, _⟩ <;> omega
      have ht₂_le : t₂.1 ≤ iv.k.1 := by
        rcases ht₂.1.1 with rfl | ⟨_, h2, _⟩ <;> omega
      have ht₂_diff : idx.lFirst ⟨t₂.1 - 1, by omega⟩ ≠ idx.lFirst t₂ := by
        rcases ht₂.1.1 with rfl | ⟨_, _, hd⟩
        · omega
        · exact hd
      have hsame := (hnd t₁).2.2.1 ⟨t₂.1 - 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega)
      rw [ht₁.1.2, ← ht₂.1.2] at hsame
      exact ht₂_diff hsame
    · have ht₁_gt : iv.i.1 < t₁.1 := by
        rcases ht₂.1.1 with rfl | ⟨h1, _, _⟩ <;> omega
      have ht₁_le : t₁.1 ≤ iv.k.1 := by
        rcases ht₁.1.1 with rfl | ⟨_, h2, _⟩ <;> omega
      have ht₁_diff : idx.lFirst ⟨t₁.1 - 1, by omega⟩ ≠ idx.lFirst t₁ := by
        rcases ht₁.1.1 with rfl | ⟨_, _, hd⟩
        · omega
        · exact hd
      have hsame := (hnd t₂).2.2.1 ⟨t₁.1 - 1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega)
      rw [ht₂.1.2, ← ht₁.1.2] at hsame
      exact ht₁_diff hsame
  -- Each `t ∈ Sne` contributes a distinct row in `[b, e]` with `bwtLast[r] ≠ c`.
  have hSne_le : Sne.card ≤ nonMatchCount T iv.b iv.e c := by
    rw [nonMatchCount]
    refine Finset.card_le_card_of_injOn
      (fun t => if t = iv.i then iv.b else idx.lfDS.seq.p t) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Sne, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨htS, hne⟩ := ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      by_cases hti : t = iv.i
      · subst hti
        simp only [↓reduceIte]
        have hb_lt : iv.b < T.length := lt_of_le_of_lt h.b_le_e h.e_lt
        refine ⟨⟨le_rfl, h.b_le_e⟩, ?_⟩
        simp only [hb_lt, ↓reduceDIte]
        rw [idx.lFirst_spec iv.i iv.b h.i_mem.1 h.i_mem.2]
        exact hne
      · simp only [hti, ↓reduceIte]
        rcases htS with rfl | ⟨hit, htk, _⟩
        · exact (hti rfl).elim
        · have hpt_gt : iv.b < idx.lfDS.seq.p t :=
            lt_of_lt_of_le h.i_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt hit)
          have hpt_le : idx.lfDS.seq.p t ≤ iv.e :=
            le_trans (idx.lfDS.seq.p_strictMono.monotone htk) h.k_mem.1
          have hpt_lt : idx.lfDS.seq.p t < T.length := idx.lfDS.seq.p_lt t
          refine ⟨⟨by omega, hpt_le⟩, ?_⟩
          simp only [hpt_lt, ↓reduceDIte]
          rw [idx.lFirst_spec t (idx.lfDS.seq.p t) le_rfl (idx.lfDS.seq.p_lt_pEnd t)]
          exact hne
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Sne, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      by_cases h1 : t₁ = iv.i <;> by_cases h2 : t₂ = iv.i
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at heq
        rcases ht₂.1 with rfl | ⟨hit, _, _⟩
        · exact (h2 rfl).elim
        · have := lt_of_lt_of_le h.i_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt hit); omega
      · simp only [h1, h2, ↓reduceIte] at heq
        rcases ht₁.1 with rfl | ⟨hit, _, _⟩
        · exact (h1 rfl).elim
        · have := lt_of_lt_of_le h.i_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt hit); omega
      · simp only [h1, h2, ↓reduceIte] at heq
        exact idx.lfDS.seq.p_strictMono.injective heq
  omega

/-! ## Section 3.2.1: Balanced `sa_lcp`-Interval Extension (`main.tex:265-273`) -/

section Extension

variable {T : List α} {hT : IsSentinelTerminated T}

/-- Scan forward from `u` to `k` using `ND` to find the first interval with `lFirst = c`,
tracking the number of run hops. -/
def findFirstCharND (idx : OptBWTRL T hT) (c : α) (u k : Fin idx.lfDS.seq.k) (steps : ℕ) :
    Option (Fin idx.lfDS.seq.k) × ℕ :=
  if idx.lFirst u = c then (some u, steps + 1)
  else
    let nxt := idx.nd u
    if h : nxt ≤ k.1 then
      have hdec : idx.lfDS.seq.k - nxt < idx.lfDS.seq.k - u.1 := by
        have hlt := ((isValidND_iff _ _).mp idx.nd_valid u).1
        have := k.2
        omega
      findFirstCharND idx c ⟨nxt, lt_of_le_of_lt h k.2⟩ k (steps + 1)
    else (none, steps + 1)
termination_by idx.lfDS.seq.k - u.1

/-- Scan backward from `u` to `i` using `PD` to find the last interval with `lFirst = c`,
tracking the number of run hops. -/
def findLastCharPD (idx : OptBWTRL T hT) (c : α) (i u : Fin idx.lfDS.seq.k) (steps : ℕ) :
    Option (Fin idx.lfDS.seq.k) × ℕ :=
  if idx.lFirst u = c then (some u, steps + 1)
  else
    match hpd : idx.pd u with
    | none => (none, steps + 1)
    | some p =>
      if i.1 ≤ p.1 then
        have hdec : p.1 < u.1 := by
          have hp := (isValidPD_iff _ _).mp idx.pd_valid u
          rw [hpd] at hp
          exact hp.1
        findLastCharPD idx c i p (steps + 1)
      else (none, steps + 1)
termination_by u.1

private theorem runsInIntervalRange_sub_nd {idx : OptBWTRL T hT} {u k : Fin idx.lfDS.seq.k}
    (hnd_le : idx.nd u ≤ k.1) :
    runsInIntervalRange idx.lFirst ⟨idx.nd u, lt_of_le_of_lt hnd_le k.2⟩ k + 1 ≤
      runsInIntervalRange idx.lFirst u k := by
  rw [runsInIntervalRange, runsInIntervalRange]
  obtain ⟨hgt, _, hsame, hdiff⟩ := (isValidND_iff _ _).mp idx.nd_valid u
  have hlt_k : idx.nd u < idx.lfDS.seq.k := lt_of_le_of_lt hnd_le k.2
  let nxt : Fin idx.lfDS.seq.k := ⟨idx.nd u, hlt_k⟩
  let A := Finset.univ.filter fun t : Fin idx.lfDS.seq.k =>
    nxt.1 < t.1 ∧ t.1 ≤ k.1 ∧ idx.lFirst ⟨t.1 - 1, by omega⟩ ≠ idx.lFirst t
  let B := Finset.univ.filter fun t : Fin idx.lfDS.seq.k =>
    u.1 < t.1 ∧ t.1 ≤ k.1 ∧ idx.lFirst ⟨t.1 - 1, by omega⟩ ≠ idx.lFirst t
  have hsub : insert nxt A ⊆ B := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htA
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hgt, hnd_le, ?_⟩
      have hp := hsame ⟨nxt.1 - 1, by omega⟩ (by dsimp only [nxt]; omega)
        (by dsimp only [nxt]; omega)
      rw [hp]
      exact (hdiff hlt_k).symm
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at htA ⊢
      exact ⟨by dsimp only [nxt] at htA; omega, htA.2.1, htA.2.2⟩
  have hnot : nxt ∉ A := by simp [A]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  change (1 + A.card) + 1 ≤ 1 + B.card
  omega

private theorem runsInIntervalRange_sub_pd {idx : OptBWTRL T hT} {i u p : Fin idx.lfDS.seq.k}
    (hpd : idx.pd u = some p) (hip : i.1 ≤ p.1) :
    runsInIntervalRange idx.lFirst i p + 1 ≤ runsInIntervalRange idx.lFirst i u := by
  rw [runsInIntervalRange, runsInIntervalRange]
  have hp := (isValidPD_iff _ _).mp idx.pd_valid u
  rw [hpd] at hp
  obtain ⟨hpu, hpne, hpsame⟩ := hp
  have hp1_lt : p.1 + 1 < idx.lfDS.seq.k := by have := u.2; omega
  let q : Fin idx.lfDS.seq.k := ⟨p.1 + 1, hp1_lt⟩
  let A := Finset.univ.filter fun t : Fin idx.lfDS.seq.k =>
    i.1 < t.1 ∧ t.1 ≤ p.1 ∧ idx.lFirst ⟨t.1 - 1, by omega⟩ ≠ idx.lFirst t
  let B := Finset.univ.filter fun t : Fin idx.lfDS.seq.k =>
    i.1 < t.1 ∧ t.1 ≤ u.1 ∧ idx.lFirst ⟨t.1 - 1, by omega⟩ ≠ idx.lFirst t
  have hsub : insert q A ⊆ B := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htA
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by dsimp only [q]; omega, by dsimp only [q]; omega, ?_⟩
      have hq_eq : idx.lFirst q = idx.lFirst u :=
        hpsame q (by dsimp only [q]; omega) (by dsimp only [q]; omega)
      have hprev : idx.lFirst ⟨q.1 - 1, by omega⟩ = idx.lFirst p := by congr 1
      rw [hprev, hq_eq]
      exact hpne
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at htA ⊢
      exact ⟨htA.1, by omega, htA.2.2⟩
  have hnot : q ∉ A := by
    intro hm; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, q] at hm; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  change (1 + A.card) + 1 ≤ 1 + B.card
  omega

/-- Correctness and `O(r_P)` step bound for `findFirstCharND`. -/
theorem findFirstCharND_spec (idx : OptBWTRL T hT) (c : α) (u k : Fin idx.lfDS.seq.k)
    (huk : u.1 ≤ k.1) (steps : ℕ) :
    let res := findFirstCharND idx c u k steps
    (match res.1 with
      | none => ∀ t : Fin idx.lfDS.seq.k, u.1 ≤ t.1 → t.1 ≤ k.1 → idx.lFirst t ≠ c
      | some î => u.1 ≤ î.1 ∧ î.1 ≤ k.1 ∧ idx.lFirst î = c ∧
          ∀ t : Fin idx.lfDS.seq.k, u.1 ≤ t.1 → t.1 < î.1 → idx.lFirst t ≠ c) ∧
      res.2 ≤ steps + runsInIntervalRange idx.lFirst u k := by
  fun_induction findFirstCharND idx c u k steps with
  | case1 u steps heq =>
    refine ⟨⟨le_rfl, huk, heq, fun _ h1 h2 => by omega⟩, ?_⟩
    rw [runsInIntervalRange]; omega
  | case2 u steps hne nxt hle _ ih =>
    obtain ⟨hspec, hsteps⟩ := ih hle
    have hsub := runsInIntervalRange_sub_nd (idx := idx) (u := u) (k := k) hle
    have hsame := ((isValidND_iff _ _).mp idx.nd_valid u).2.2.1
    refine ⟨?_, ?_⟩
    · cases hres : (findFirstCharND idx c ⟨nxt, _⟩ k (steps + 1)).1 with
      | none =>
        rw [hres] at hspec
        intro t ht1 ht2
        by_cases hlt : t.1 < idx.nd u
        · rw [hsame t ht1 hlt]; exact hne
        · exact hspec t (by dsimp only [nxt]; omega) ht2
      | some î =>
        rw [hres] at hspec
        obtain ⟨h1, h2, h3, h4⟩ := hspec
        have hgt := ((isValidND_iff _ _).mp idx.nd_valid u).1
        refine ⟨by dsimp only [nxt] at h1; omega, h2, h3, fun t ht1 ht2 => ?_⟩
        by_cases hlt : t.1 < idx.nd u
        · rw [hsame t ht1 hlt]; exact hne
        · exact h4 t (by dsimp only [nxt]; omega) ht2
    · exact le_trans hsteps (by dsimp only [nxt]; omega)
  | case3 u steps hne hgt =>
    have hsame := ((isValidND_iff _ _).mp idx.nd_valid u).2.2.1
    refine ⟨fun t ht1 ht2 => ?_, by rw [runsInIntervalRange]; omega⟩
    rw [hsame t ht1 (by omega)]; exact hne

/-- Correctness and `O(r_P)` step bound for `findLastCharPD`. -/
theorem findLastCharPD_spec (idx : OptBWTRL T hT) (c : α) (i u : Fin idx.lfDS.seq.k)
    (hiu : i.1 ≤ u.1) (steps : ℕ) :
    let res := findLastCharPD idx c i u steps
    (match res.1 with
      | none => ∀ t : Fin idx.lfDS.seq.k, i.1 ≤ t.1 → t.1 ≤ u.1 → idx.lFirst t ≠ c
      | some kHat => i.1 ≤ kHat.1 ∧ kHat.1 ≤ u.1 ∧ idx.lFirst kHat = c ∧
          ∀ t : Fin idx.lfDS.seq.k, kHat.1 < t.1 → t.1 ≤ u.1 → idx.lFirst t ≠ c) ∧
      res.2 ≤ steps + runsInIntervalRange idx.lFirst i u := by
  fun_induction findLastCharPD idx c i u steps with
  | case1 u steps heq =>
    refine ⟨⟨hiu, le_rfl, heq, fun _ h1 h2 => by omega⟩, ?_⟩
    rw [runsInIntervalRange]; omega
  | case2 u steps hne hpd =>
    have hp := (isValidPD_iff _ _).mp idx.pd_valid u
    rw [hpd] at hp
    refine ⟨fun t _ ht2 => ?_, by rw [runsInIntervalRange]; omega⟩
    rw [hp t ht2]; exact hne
  | case3 u steps hne p hpd hip _ ih =>
    obtain ⟨hspec, hsteps⟩ := ih hip
    have hsub := runsInIntervalRange_sub_pd (idx := idx) hpd hip
    have hp := (isValidPD_iff _ _).mp idx.pd_valid u
    rw [hpd] at hp
    obtain ⟨hpu, _, hpsame⟩ := hp
    refine ⟨?_, by omega⟩
    cases hres : (findLastCharPD idx c i p (steps + 1)).1 with
    | none =>
      rw [hres] at hspec
      intro t ht1 ht2
      by_cases hgt : p.1 < t.1
      · rw [hpsame t hgt ht2]; exact hne
      · exact hspec t ht1 (by omega)
    | some kHat =>
      rw [hres] at hspec
      obtain ⟨h1, h2, h3, h4⟩ := hspec
      refine ⟨h1, by omega, h3, fun t ht1 ht2 => ?_⟩
      by_cases hgt : p.1 < t.1
      · rw [hpsame t hgt ht2]; exact hne
      · exact h4 t ht1 (by omega)
  | case4 u steps hne p hpd hlt =>
    have hp := (isValidPD_iff _ _).mp idx.pd_valid u
    rw [hpd] at hp
    obtain ⟨_, _, hpsame⟩ := hp
    refine ⟨fun t ht1 ht2 => ?_, by rw [runsInIntervalRange]; omega⟩
    rw [hpsame t (by omega) ht2]; exact hne

/-- Choice of replacement middle `c`-interval when `L_first[j] ≠ c` (`main.tex:272`): either a
preceding `c`-interval `ĵ ∈ [i, j)` or a succeeding `c`-interval `ĵ ∈ (j, k]`. -/
inductive MidChoice (k : ℕ)
  /-- Preceding `c`-interval `ĵ < j`. -/
  | pred (jHat : Fin k)
  /-- Succeeding `c`-interval `ĵ > j`. -/
  | succ (jHat : Fin k)

/-- Core `O(1)`-time balanced `sa_lcp`-interval extension builder given the located `c`-intervals
`(iHat, kHat, midChoice)` (`main.tex:268-272`). Returns `(iv', moveSteps)` with `moveSteps < 12`.
-/
def buildExtendedSaLcp (idx : OptBWTRL T hT) (iv : SaLcpInterval idx) (c : α)
    (iHat kHat : Fin idx.lfDS.seq.k) (mid : MidChoice idx.lfDS.seq.k) :
    SaLcpInterval idx × ℕ :=
  -- Top: `(b', saB', i', v')`
  let topRes :=
    if idx.lFirst iv.i = c then
      let (b', i', sb) := idx.lfDS.moveQueryWithSteps iv.b iv.i
      (b', iv.saB - 1, i', prevInterval idx.phiDS.base.seq iv.saB iv.v, sb)
    else
      let (b', i', sb) := idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.p iHat) iHat
      (b', idx.saPlus iHat - 1, i',
        prevInterval idx.phiDS.base.seq (idx.saPlus iHat) (idx.saPlusPhi iHat), sb)
  -- Bottom: `(e', saE', k', y')`
  let botRes :=
    if idx.lFirst iv.k = c then
      let (e', k', se) := idx.lfDS.moveQueryWithSteps iv.e iv.k
      (e', iv.saE - 1, k', prevInterval idx.phiInvDS.base.seq iv.saE iv.y, se)
    else
      let (e', k', se) := idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.pEnd kHat - 1) kHat
      (e', idx.saMinus kHat - 1, k',
        prevInterval idx.phiInvDS.base.seq (idx.saMinus kHat) (idx.saMinusIdx kHat), se)
  -- Middle: `(d', saD', j', w', x')`
  let midRes :=
    if idx.lFirst iv.j = c then
      let (d', j', sd) := idx.lfDS.moveQueryWithSteps iv.d iv.j
      (d', iv.saD - 1, j',
        prevInterval idx.phiDS.base.seq iv.saD iv.w,
        prevInterval idx.phiInvDS.base.seq iv.saD iv.x, sd)
    else
      match mid with
      | .pred jHat =>
        let (d', j', sd) := idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.pEnd jHat - 1) jHat
        (d', idx.saMinus jHat - 1, j',
          prevInterval idx.phiDS.base.seq (idx.saMinus jHat) (idx.saMinusPhi jHat),
          prevInterval idx.phiInvDS.base.seq (idx.saMinus jHat) (idx.saMinusIdx jHat), sd)
      | .succ jHat =>
        let (d', j', sd) := idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.p jHat) jHat
        (d', idx.saPlus jHat - 1, j',
          prevInterval idx.phiDS.base.seq (idx.saPlus jHat) (idx.saPlusPhi jHat),
          prevInterval idx.phiInvDS.base.seq (idx.saPlus jHat) (idx.saPlusIdx jHat), sd)
  ({ b := topRes.1
     d := midRes.1
     e := botRes.1
     saB := topRes.2.1
     saD := midRes.2.1
     saE := botRes.2.1
     i := topRes.2.2.1
     j := midRes.2.2.1
     k := botRes.2.2.1
     v := topRes.2.2.2.1
     w := midRes.2.2.2.1
     x := midRes.2.2.2.2.1
     y := botRes.2.2.2.1 },
   topRes.2.2.2.2 + botRes.2.2.2.2 + midRes.2.2.2.2.2)

/-- Exact run-boundary pointer formulas from `main.tex:268, 270`: when `L_first[i] ≠ c`,
`v' = SA⁺_φ[î] - 1`; when `L_first[k] ≠ c`, `y' = SA⁻_{index}[k̂] - 1`. -/
theorem buildExtendedSaLcp_boundary_pointers {idx : OptBWTRL T hT} {iv : SaLcpInterval idx}
    {c : α} (hc : c ≠ sentinelChar T hT) {iHat kHat : Fin idx.lfDS.seq.k}
    {mid : MidChoice idx.lfDS.seq.k}
    (hi_first : idx.lFirst iv.i ≠ c →
      iv.i.1 < iHat.1 ∧ idx.lFirst iHat = c ∧
        idx.lFirst ⟨iHat.1 - 1, by omega⟩ ≠ idx.lFirst iHat)
    (hk_last : idx.lFirst iv.k ≠ c →
      ∃ hk1 : kHat.1 + 1 < idx.lfDS.seq.k, kHat.1 < iv.k.1 ∧ idx.lFirst kHat = c ∧
        idx.lFirst kHat ≠ idx.lFirst ⟨kHat.1 + 1, hk1⟩) :
    let iv' := (buildExtendedSaLcp idx iv c iHat kHat mid).1
    (idx.lFirst iv.i ≠ c → iv'.v.1 = (idx.saPlusPhi iHat).1 - 1) ∧
      (idx.lFirst iv.k ≠ c → iv'.y.1 = (idx.saMinusIdx kHat).1 - 1) := by
  constructor
  · intro hne
    obtain ⟨hgt, hc_eq, hdiff⟩ := hi_first hne
    have hp_eq := idx.phiDS_p_saPlusPhi_eq (by omega) hdiff
    have hsa_pos : 0 < idx.saPlus iHat := by
      rw [idx.saPlus_eq]
      have hchar := idx.lFirst_spec iHat (idx.lfDS.seq.p iHat) le_rfl (idx.lfDS.seq.p_lt_pEnd iHat)
      rw [hc_eq] at hchar
      have hne0 : saVal T (idx.lfDS.seq.p iHat) ≠ 0 := fun h0 =>
        hc (hchar.symm.trans ((bwtLast_eq_sentinel_iff hT (idx.lfDS.seq.p_lt iHat)).mpr h0))
      omega
    have hu0 : 0 < (idx.saPlusPhi iHat).1 := by
      by_contra h0
      have heq0 : idx.saPlusPhi iHat = ⟨0, idx.phiDS.base.seq.hk⟩ := Fin.ext (by dsimp only; omega)
      have := idx.phiDS.base.seq.p_zero
      rw [heq0, this] at hp_eq; omega
    dsimp only [buildExtendedSaLcp]
    simp only [hne, ↓reduceIte]
    exact prevInterval_eq_pred_of_eq idx.phiDS.base.seq hp_eq.symm hu0
  · intro hne
    obtain ⟨hk1, _, hc_eq, hdiff⟩ := hk_last hne
    have hp_eq := idx.phiInvDS_p_saMinusIdx_eq hk1 hdiff
    have hsa_pos : 0 < idx.saMinus kHat := by
      rw [idx.saMinus_eq]
      have hlt_p := idx.lfDS.seq.p_lt_pEnd kHat
      have hlt_n := idx.lfDS.seq.pEnd_le kHat
      have hchar := idx.lFirst_spec kHat (idx.lfDS.seq.pEnd kHat - 1) (by omega) (by omega)
      rw [hc_eq] at hchar
      have hne0 : saVal T (idx.lfDS.seq.pEnd kHat - 1) ≠ 0 := fun h0 =>
        hc (hchar.symm.trans ((bwtLast_eq_sentinel_iff hT (by omega)).mpr h0))
      omega
    have hu0 : 0 < (idx.saMinusIdx kHat).1 := by
      by_contra h0
      have heq0 : idx.saMinusIdx kHat = ⟨0, idx.phiInvDS.base.seq.hk⟩ :=
        Fin.ext (by dsimp only; omega)
      have := idx.phiInvDS.base.seq.p_zero
      rw [heq0, this] at hp_eq; omega
    dsimp only [buildExtendedSaLcp]
    simp only [hne, ↓reduceIte]
    exact prevInterval_eq_pred_of_eq idx.phiInvDS.base.seq hp_eq.symm hu0

/-- Shared one-endpoint helper for `buildExtendedSaLcp_spec`: proves the `LF` move query, SA
decrement, and `< 4` scan steps for any row `r` in interval `t` carrying `c ≠ $`. -/
private theorem lf_move_step_spec {idx : OptBWTRL T hT} {r : ℕ} {t : Fin idx.lfDS.seq.k}
    {c : α} (hc : c ≠ sentinelChar T hT)
    (ht1 : idx.lfDS.seq.p t ≤ r) (ht2 : r < idx.lfDS.seq.pEnd t) (hlf_c : idx.lFirst t = c) :
    let res := idx.lfDS.moveQueryWithSteps r t
    res.1 = lfMap (bwtLast T) r ∧
      idx.lfDS.seq.p res.2.1 ≤ res.1 ∧ res.1 < idx.lfDS.seq.pEnd res.2.1 ∧
      0 < saVal T r ∧ saVal T r - 1 = saVal T res.1 ∧ res.2.2 < 4 := by
  have hr_lt : r < T.length := lt_of_lt_of_le ht2 (idx.lfDS.seq.pEnd_le t)
  have hmq := idx.lfDS.moveQuery_correct ht1 ht2
  have hst := idx.lfDS.moveQuery_steps_lt ht1 ht2
  have h1 : (idx.lfDS.moveQueryWithSteps r t).1 = lfMap (bwtLast T) r := by
    rw [MoveDS.moveQueryWithSteps_fst, hmq.1, idx.lf_represents.eval_eq hr_lt]
  have hchar : (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr_lt) = c := by
    rw [idx.lFirst_spec t r ht1 ht2, hlf_c]
  have hne0 : saVal T r ≠ 0 := fun h0 =>
    hc (hchar.symm.trans ((bwtLast_eq_sentinel_iff hT hr_lt).mpr h0))
  have hsa : saVal T r - 1 = saVal T (lfMap (bwtLast T) r) := by
    rw [saVal_lfMap_eq hT hr_lt]; simp only [hne0, ↓reduceIte]
  refine ⟨h1,
    by rw [MoveDS.moveQueryWithSteps_fst, MoveDS.moveQueryWithSteps_snd_fst]; exact hmq.2.1,
    by rw [MoveDS.moveQueryWithSteps_fst, MoveDS.moveQueryWithSteps_snd_fst]; exact hmq.2.2,
    by omega, by rw [h1]; exact hsa, hst⟩

/-- Correctness and `< 12` move-step bound for `buildExtendedSaLcp`. -/
theorem buildExtendedSaLcp_spec {idx : OptBWTRL T hT} {Q : List α} {iv : SaLcpInterval idx}
    (h : iv.Valid idx Q) {c : α} (hc : c ≠ sentinelChar T hT)
    {iHat kHat : Fin idx.lfDS.seq.k} {mid : MidChoice idx.lfDS.seq.k}
    (hiHat : iv.i.1 ≤ iHat.1 ∧ iHat.1 ≤ iv.k.1 ∧ idx.lFirst iHat = c ∧
      ∀ t : Fin idx.lfDS.seq.k, iv.i.1 ≤ t.1 → t.1 < iHat.1 → idx.lFirst t ≠ c)
    (hkHat : iv.i.1 ≤ kHat.1 ∧ kHat.1 ≤ iv.k.1 ∧ idx.lFirst kHat = c ∧
      ∀ t : Fin idx.lfDS.seq.k, kHat.1 < t.1 → t.1 ≤ iv.k.1 → idx.lFirst t ≠ c)
    (hmid : idx.lFirst iv.j ≠ c → match mid with
      | .pred jHat => iv.i.1 ≤ jHat.1 ∧ jHat.1 < iv.j.1 ∧ idx.lFirst jHat = c
      | .succ jHat => iv.j.1 < jHat.1 ∧ jHat.1 ≤ iv.k.1 ∧ idx.lFirst jHat = c) :
    let res := buildExtendedSaLcp idx iv c iHat kHat mid
    res.1.Valid idx (c :: Q) ∧ res.2 < 12 := by
  have hb_lt : iv.b < T.length := lt_of_le_of_lt h.b_le_e h.e_lt
  have hd_lt : iv.d < T.length := lt_of_le_of_lt h.d_le_e h.e_lt
  let bHat : ℕ := if idx.lFirst iv.i = c then iv.b else idx.lfDS.seq.p iHat
  let eHat : ℕ := if idx.lFirst iv.k = c then iv.e else idx.lfDS.seq.pEnd kHat - 1
  let dHat : ℕ :=
    if idx.lFirst iv.j = c then iv.d
    else match mid with
      | .pred jHat => idx.lfDS.seq.pEnd jHat - 1
      | .succ jHat => idx.lfDS.seq.p jHat
  have hbHat_lt : bHat < T.length := by
    by_cases hic : idx.lFirst iv.i = c
    · simp only [bHat, hic, ↓reduceIte]; exact hb_lt
    · simp only [bHat, hic, ↓reduceIte]; exact idx.lfDS.seq.p_lt iHat
  have heHat_lt : eHat < T.length := by
    by_cases hkc : idx.lFirst iv.k = c
    · simp only [eHat, hkc, ↓reduceIte]; exact h.e_lt
    · simp only [eHat, hkc, ↓reduceIte]
      have := idx.lfDS.seq.p_lt_pEnd kHat; have := idx.lfDS.seq.pEnd_le kHat; omega
  have hdHat_lt : dHat < T.length := by
    by_cases hjc : idx.lFirst iv.j = c
    · simp only [dHat, hjc, ↓reduceIte]; exact hd_lt
    · simp only [dHat, hjc, ↓reduceIte]
      cases mid with
      | pred jHat =>
        dsimp only
        have := idx.lfDS.seq.p_lt_pEnd jHat; have := idx.lfDS.seq.pEnd_le jHat; omega
      | succ jHat => exact idx.lfDS.seq.p_lt jHat
  have hbHat_prop : iv.b ≤ bHat ∧ bHat ≤ iv.e ∧
      (bwtLast T)[bHat]'(by rw [length_bwtLast]; exact hbHat_lt) = c ∧
      ∀ r (hr : r < T.length), iv.b ≤ r → r < bHat →
        (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c := by
    by_cases hic : idx.lFirst iv.i = c
    · simp only [bHat, hic, ↓reduceIte]
      refine ⟨le_rfl, h.b_le_e, ?_, fun _ _ h1 h2 => by omega⟩
      rw [idx.lFirst_spec iv.i iv.b h.i_mem.1 h.i_mem.2, hic]
    · simp only [bHat, hic, ↓reduceIte]
      have hi_lt : iv.i < iHat := lt_of_le_of_ne hiHat.1 (fun heq => hic (heq ▸ hiHat.2.2.1))
      have hb_lt_p : iv.b < idx.lfDS.seq.p iHat :=
        lt_of_lt_of_le h.i_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt hi_lt)
      have hp_le_e : idx.lfDS.seq.p iHat ≤ iv.e :=
        le_trans (idx.lfDS.seq.p_strictMono.monotone hiHat.2.1) h.k_mem.1
      refine ⟨by omega, hp_le_e, ?_, ?_⟩
      · rw [idx.lFirst_spec iHat (idx.lfDS.seq.p iHat) le_rfl (idx.lfDS.seq.p_lt_pEnd iHat),
          hiHat.2.2.1]
      · intro r hr_lt hr1 hr2
        set t := idx.lfDS.seq.inputIdx r
        obtain ⟨ht1, ht2⟩ := idx.lfDS.seq.inputIdx_spec hr_lt
        rw [idx.lFirst_spec t r ht1 ht2]
        have hti : iv.i.1 ≤ t.1 := by
          rw [← idx.lfDS.seq.inputIdx_eq_of_mem h.i_mem.1 h.i_mem.2]
          exact idx.lfDS.seq.inputIdx_mono hr1 hr_lt
        have ht_lt : t.1 < iHat.1 := by
          by_contra hge
          have hle := idx.lfDS.seq.p_strictMono.monotone (not_lt.mp hge)
          change idx.lfDS.seq.p iHat ≤ idx.lfDS.seq.p t at hle
          change idx.lfDS.seq.p t ≤ r at ht1
          omega
        exact hiHat.2.2.2 t hti ht_lt
  have heHat_prop : iv.b ≤ eHat ∧ eHat ≤ iv.e ∧
      (bwtLast T)[eHat]'(by rw [length_bwtLast]; exact heHat_lt) = c ∧
      ∀ r (hr : r < T.length), eHat < r → r ≤ iv.e →
        (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c := by
    by_cases hkc : idx.lFirst iv.k = c
    · simp only [eHat, hkc, ↓reduceIte]
      refine ⟨h.b_le_e, le_rfl, ?_, fun _ _ h1 h2 => by omega⟩
      rw [idx.lFirst_spec iv.k iv.e h.k_mem.1 h.k_mem.2, hkc]
    · simp only [eHat, hkc, ↓reduceIte]
      have hk_lt : kHat < iv.k := lt_of_le_of_ne hkHat.2.1 (fun heq => hkc (heq ▸ hkHat.2.2.1))
      have hp_lt_pEnd := idx.lfDS.seq.p_lt_pEnd kHat
      have hpEnd_le : idx.lfDS.seq.pEnd kHat ≤ idx.lfDS.seq.p iv.k :=
        idx.lfDS.seq.pEnd_le_p_of_lt hk_lt
      have hb_le : iv.b ≤ idx.lfDS.seq.pEnd kHat - 1 := by
        rcases eq_or_lt_of_le hkHat.1 with heq | hlt
        · have heq' : iv.i = kHat := Fin.ext heq
          rw [← heq']; have := h.i_mem.2; omega
        · have := lt_of_lt_of_le h.i_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt hlt); omega
      have he_ge : idx.lfDS.seq.pEnd kHat - 1 ≤ iv.e := by have := h.k_mem.1; omega
      refine ⟨hb_le, he_ge, ?_, ?_⟩
      · rw [idx.lFirst_spec kHat (idx.lfDS.seq.pEnd kHat - 1) (by omega) (by omega), hkHat.2.2.1]
      · intro r hr_lt hr1 hr2
        set t := idx.lfDS.seq.inputIdx r
        obtain ⟨ht1, ht2⟩ := idx.lfDS.seq.inputIdx_spec hr_lt
        rw [idx.lFirst_spec t r ht1 ht2]
        have htk : t.1 ≤ iv.k.1 := by
          rw [← idx.lfDS.seq.inputIdx_eq_of_mem h.k_mem.1 h.k_mem.2]
          exact idx.lfDS.seq.inputIdx_mono hr2 h.e_lt
        have ht_gt : kHat.1 < t.1 := by
          by_contra hle
          have hle' : t ≤ kHat := not_lt.mp hle
          rcases eq_or_lt_of_le hle' with rfl | hlt'
          · change r < idx.lfDS.seq.pEnd t at ht2; omega
          · have := idx.lfDS.seq.pEnd_le_p_of_lt hlt'
            have := idx.lfDS.seq.p_lt_pEnd kHat
            change r < idx.lfDS.seq.pEnd t at ht2; omega
        exact hkHat.2.2.2 t ht_gt htk
  have hdHat_prop : iv.b ≤ dHat ∧ dHat ≤ iv.e ∧
      (bwtLast T)[dHat]'(by rw [length_bwtLast]; exact hdHat_lt) = c := by
    by_cases hjc : idx.lFirst iv.j = c
    · simp only [dHat, hjc, ↓reduceIte]
      refine ⟨h.b_le_d, h.d_le_e, ?_⟩
      rw [idx.lFirst_spec iv.j iv.d h.j_mem.1 h.j_mem.2, hjc]
    · simp only [dHat, hjc, ↓reduceIte]
      have hm := hmid hjc
      cases mid with
      | pred jHat =>
        obtain ⟨h1, h2, h3⟩ := hm
        have hp_lt := idx.lfDS.seq.p_lt_pEnd jHat
        have hpEnd_le : idx.lfDS.seq.pEnd jHat ≤ idx.lfDS.seq.p iv.j :=
          idx.lfDS.seq.pEnd_le_p_of_lt h2
        have hb_le : iv.b ≤ idx.lfDS.seq.pEnd jHat - 1 := by
          rcases eq_or_lt_of_le h1 with heq | hlt
          · have heq' : iv.i = jHat := Fin.ext heq
            rw [← heq']; have := h.i_mem.2; omega
          · have := lt_of_lt_of_le h.i_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt hlt); omega
        have he_ge : idx.lfDS.seq.pEnd jHat - 1 ≤ iv.e := by
          have := h.j_mem.1; have := h.d_le_e; omega
        refine ⟨hb_le, he_ge, ?_⟩
        rw [idx.lFirst_spec jHat (idx.lfDS.seq.pEnd jHat - 1) (by omega) (by omega), h3]
      | succ jHat =>
        dsimp only
        obtain ⟨h1, h2, h3⟩ := hm
        have hpt_gt : iv.d < idx.lfDS.seq.p jHat :=
          lt_of_lt_of_le h.j_mem.2 (idx.lfDS.seq.pEnd_le_p_of_lt h1)
        have hpt_le : idx.lfDS.seq.p jHat ≤ iv.e :=
          le_trans (idx.lfDS.seq.p_strictMono.monotone h2) h.k_mem.1
        refine ⟨by have := h.b_le_d; omega, hpt_le, ?_⟩
        rw [idx.lFirst_spec jHat (idx.lfDS.seq.p jHat) le_rfl (idx.lfDS.seq.p_lt_pEnd jHat), h3]
  have hb_le_dHat : bHat ≤ dHat := by
    by_contra hgt
    exact hbHat_prop.2.2.2 dHat hdHat_lt hdHat_prop.1 (not_le.mp hgt) hdHat_prop.2.2
  have hd_le_eHat : dHat ≤ eHat := by
    by_contra hgt
    exact heHat_prop.2.2.2 dHat hdHat_lt (not_le.mp hgt) hdHat_prop.2.1 hdHat_prop.2.2
  -- Extract top/bottom/middle move-query & pointer invariants via `lf_move_step_spec`.
  have htop : let res := (buildExtendedSaLcp idx iv c iHat kHat mid).1
      res.b = lfMap (bwtLast T) bHat ∧
        idx.lfDS.seq.p res.i ≤ res.b ∧ res.b < idx.lfDS.seq.pEnd res.i ∧
        res.saB = saVal T res.b ∧
        idx.phiDS.base.seq.p res.v ≤ res.saB ∧ res.saB < idx.phiDS.base.seq.pEnd res.v ∧
        (if idx.lFirst iv.i = c then (idx.lfDS.moveQueryWithSteps iv.b iv.i).2.2
         else (idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.p iHat) iHat).2.2) < 4 := by
    by_cases hic : idx.lFirst iv.i = c
    · dsimp only [buildExtendedSaLcp, bHat]; simp only [hic, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lf_move_step_spec hc h.i_mem.1 h.i_mem.2 hic
      have hv := prevInterval_spec idx.phiDS.base.seq
        (by rw [h.saB_eq]; exact h4) h.v_mem.1 h.v_mem.2
      exact ⟨h1, h2, h3, by rw [h.saB_eq]; exact h5, hv.1, hv.2, h6⟩
    · dsimp only [buildExtendedSaLcp, bHat]; simp only [hic, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        lf_move_step_spec hc le_rfl (idx.lfDS.seq.p_lt_pEnd iHat) hiHat.2.2.1
      have hv := prevInterval_spec idx.phiDS.base.seq (by rw [idx.saPlus_eq]; exact h4)
        (idx.saPlusPhi_spec iHat).1 (idx.saPlusPhi_spec iHat).2
      exact ⟨h1, h2, h3, by rw [idx.saPlus_eq]; exact h5, hv.1, hv.2, h6⟩
  have hbot : let res := (buildExtendedSaLcp idx iv c iHat kHat mid).1
      res.e = lfMap (bwtLast T) eHat ∧
        idx.lfDS.seq.p res.k ≤ res.e ∧ res.e < idx.lfDS.seq.pEnd res.k ∧
        res.saE = saVal T res.e ∧
        idx.phiInvDS.base.seq.p res.y ≤ res.saE ∧ res.saE < idx.phiInvDS.base.seq.pEnd res.y ∧
        (if idx.lFirst iv.k = c then (idx.lfDS.moveQueryWithSteps iv.e iv.k).2.2
         else (idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.pEnd kHat - 1) kHat).2.2) < 4 := by
    by_cases hkc : idx.lFirst iv.k = c
    · dsimp only [buildExtendedSaLcp, eHat]; simp only [hkc, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lf_move_step_spec hc h.k_mem.1 h.k_mem.2 hkc
      have hy := prevInterval_spec idx.phiInvDS.base.seq
        (by rw [h.saE_eq]; exact h4) h.y_mem.1 h.y_mem.2
      exact ⟨h1, h2, h3, by rw [h.saE_eq]; exact h5, hy.1, hy.2, h6⟩
    · dsimp only [buildExtendedSaLcp, eHat]; simp only [hkc, ↓reduceIte]
      have hp_lt := idx.lfDS.seq.p_lt_pEnd kHat
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lf_move_step_spec hc (r := idx.lfDS.seq.pEnd kHat - 1)
        (t := kHat) (by omega) (by omega) hkHat.2.2.1
      have hy := prevInterval_spec idx.phiInvDS.base.seq (by rw [idx.saMinus_eq]; exact h4)
        (idx.saMinusIdx_spec kHat).1 (idx.saMinusIdx_spec kHat).2
      exact ⟨h1, h2, h3, by rw [idx.saMinus_eq]; exact h5, hy.1, hy.2, h6⟩
  have hmid_res : let res := (buildExtendedSaLcp idx iv c iHat kHat mid).1
      res.d = lfMap (bwtLast T) dHat ∧
        idx.lfDS.seq.p res.j ≤ res.d ∧ res.d < idx.lfDS.seq.pEnd res.j ∧
        res.saD = saVal T res.d ∧
        idx.phiDS.base.seq.p res.w ≤ res.saD ∧ res.saD < idx.phiDS.base.seq.pEnd res.w ∧
        idx.phiInvDS.base.seq.p res.x ≤ res.saD ∧ res.saD < idx.phiInvDS.base.seq.pEnd res.x ∧
        (if idx.lFirst iv.j = c then (idx.lfDS.moveQueryWithSteps iv.d iv.j).2.2
         else match mid with
          | .pred jHat => (idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.pEnd jHat - 1) jHat).2.2
          | .succ jHat => (idx.lfDS.moveQueryWithSteps (idx.lfDS.seq.p jHat) jHat).2.2) < 4 := by
    by_cases hjc : idx.lFirst iv.j = c
    · dsimp only [buildExtendedSaLcp, dHat]; simp only [hjc, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lf_move_step_spec hc h.j_mem.1 h.j_mem.2 hjc
      have hw := prevInterval_spec idx.phiDS.base.seq
        (by rw [h.saD_eq]; exact h4) h.w_mem.1 h.w_mem.2
      have hx := prevInterval_spec idx.phiInvDS.base.seq
        (by rw [h.saD_eq]; exact h4) h.x_mem.1 h.x_mem.2
      exact ⟨h1, h2, h3, by rw [h.saD_eq]; exact h5, hw.1, hw.2, hx.1, hx.2, h6⟩
    · have hm := hmid hjc
      cases mid with
      | pred jHat =>
        dsimp only [buildExtendedSaLcp, dHat]; simp only [hjc, ↓reduceIte]
        have hp_lt := idx.lfDS.seq.p_lt_pEnd jHat
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lf_move_step_spec hc (r := idx.lfDS.seq.pEnd jHat - 1)
          (t := jHat) (by omega) (by omega) hm.2.2
        have hw := prevInterval_spec idx.phiDS.base.seq (by rw [idx.saMinus_eq]; exact h4)
          (idx.saMinusPhi_spec jHat).1 (idx.saMinusPhi_spec jHat).2
        have hx := prevInterval_spec idx.phiInvDS.base.seq (by rw [idx.saMinus_eq]; exact h4)
          (idx.saMinusIdx_spec jHat).1 (idx.saMinusIdx_spec jHat).2
        exact ⟨h1, h2, h3, by rw [idx.saMinus_eq]; exact h5, hw.1, hw.2, hx.1, hx.2, h6⟩
      | succ jHat =>
        dsimp only [buildExtendedSaLcp, dHat]; simp only [hjc, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
          lf_move_step_spec hc le_rfl (idx.lfDS.seq.p_lt_pEnd jHat) hm.2.2
        have hw := prevInterval_spec idx.phiDS.base.seq (by rw [idx.saPlus_eq]; exact h4)
          (idx.saPlusPhi_spec jHat).1 (idx.saPlusPhi_spec jHat).2
        have hx := prevInterval_spec idx.phiInvDS.base.seq (by rw [idx.saPlus_eq]; exact h4)
          (idx.saPlusIdx_spec jHat).1 (idx.saPlusIdx_spec jHat).2
        exact ⟨h1, h2, h3, by rw [idx.saPlus_eq]; exact h5, hw.1, hw.2, hx.1, hx.2, h6⟩
  -- Monotonicity `b' ≤ d' ≤ e'` and exact SA-interval characterization for `c :: Q`.
  have hb'_le_d' : lfMap (bwtLast T) bHat ≤ lfMap (bwtLast T) dHat := by
    rcases eq_or_lt_of_le hb_le_dHat with heq | hlt
    · rw [heq]
    · exact le_of_lt (lfMap_strictMono_of_same_char (bwtLast T) hlt
        (by rw [length_bwtLast]; exact hdHat_lt) (hbHat_prop.2.2.1.trans hdHat_prop.2.2.symm))
  have hd'_le_e' : lfMap (bwtLast T) dHat ≤ lfMap (bwtLast T) eHat := by
    rcases eq_or_lt_of_le hd_le_eHat with heq | hlt
    · rw [heq]
    · exact le_of_lt (lfMap_strictMono_of_same_char (bwtLast T) hlt
        (by rw [length_bwtLast]; exact heHat_lt) (hdHat_prop.2.2.trans heHat_prop.2.2.1.symm))
  have he'_lt : lfMap (bwtLast T) eHat < T.length := lfMap_bwtLast_lt' hT heHat_lt
  have hpref_b' : c :: Q <+: T.drop (saVal T (lfMap (bwtLast T) bHat)) :=
    (cons_prefix_drop_saVal_lfMap_iff hT hc hbHat_lt).mpr
      ⟨hbHat_prop.2.2.1, (h.saInterval_iff bHat hbHat_lt).mpr ⟨hbHat_prop.1, hbHat_prop.2.1⟩⟩
  have hpref_e' : c :: Q <+: T.drop (saVal T (lfMap (bwtLast T) eHat)) :=
    (cons_prefix_drop_saVal_lfMap_iff hT hc heHat_lt).mpr
      ⟨heHat_prop.2.2.1, (h.saInterval_iff eHat heHat_lt).mpr ⟨heHat_prop.1, heHat_prop.2.1⟩⟩
  have hinterval : ∀ r', r' < T.length →
      (c :: Q <+: T.drop (saVal T r') ↔
        lfMap (bwtLast T) bHat ≤ r' ∧ r' ≤ lfMap (bwtLast T) eHat) := by
    intro r' hr'
    constructor
    · intro hpref
      obtain ⟨⟨r, hr⟩, hreq⟩ := idx.lfDS.seq.eval_bijective.2 ⟨r', hr'⟩
      have hlf_r : lfMap (bwtLast T) r = r' := by
        have h1 : idx.lfDS.seq.eval r = r' := congrArg Fin.val hreq
        rw [idx.lf_represents.eval_eq hr] at h1
        exact h1
      rw [← hlf_r] at hpref ⊢
      obtain ⟨hchar_r, hQ_r⟩ := (cons_prefix_drop_saVal_lfMap_iff hT hc hr).mp hpref
      obtain ⟨hrb, hre⟩ := (h.saInterval_iff r hr).mp hQ_r
      have hb_le_r : bHat ≤ r := by
        by_contra hlt; exact hbHat_prop.2.2.2 r hr hrb (not_le.mp hlt) hchar_r
      have hr_le_e : r ≤ eHat := by
        by_contra hgt; exact heHat_prop.2.2.2 r hr (not_le.mp hgt) hre hchar_r
      constructor
      · rcases eq_or_lt_of_le hb_le_r with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (lfMap_strictMono_of_same_char (bwtLast T) hlt
            (by rw [length_bwtLast]; exact hr) (hbHat_prop.2.2.1.trans hchar_r.symm))
      · rcases eq_or_lt_of_le hr_le_e with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (lfMap_strictMono_of_same_char (bwtLast T) hlt
            (by rw [length_bwtLast]; exact heHat_lt) (hchar_r.trans heHat_prop.2.2.1.symm))
    · rintro ⟨h1, h2⟩
      exact prefix_drop_saVal_of_between T h1 h2 he'_lt hpref_b' hpref_e'
  refine ⟨{ b_le_d := by rw [htop.1, hmid_res.1]; exact hb'_le_d'
            d_le_e := by rw [hmid_res.1, hbot.1]; exact hd'_le_e'
            e_lt := by rw [hbot.1]; exact he'_lt
            saInterval_iff := fun r' hr' => by rw [htop.1, hbot.1]; exact hinterval r' hr'
            saB_eq := htop.2.2.2.1
            saD_eq := hmid_res.2.2.2.1
            saE_eq := hbot.2.2.2.1
            i_mem := ⟨htop.2.1, htop.2.2.1⟩
            j_mem := ⟨hmid_res.2.1, hmid_res.2.2.1⟩
            k_mem := ⟨hbot.2.1, hbot.2.2.1⟩
            v_mem := ⟨htop.2.2.2.2.1, htop.2.2.2.2.2.1⟩
            w_mem := ⟨hmid_res.2.2.2.2.1, hmid_res.2.2.2.2.2.1⟩
            x_mem := ⟨hmid_res.2.2.2.2.2.2.1, hmid_res.2.2.2.2.2.2.2.1⟩
            y_mem := ⟨hbot.2.2.2.2.1, hbot.2.2.2.2.2.1⟩ }, ?_⟩
  have h1 := htop.2.2.2.2.2.2
  have h2 := hbot.2.2.2.2.2.2
  have h3 := hmid_res.2.2.2.2.2.2.2.2
  dsimp only [buildExtendedSaLcp]
  by_cases hic : idx.lFirst iv.i = c <;>
    by_cases hkc : idx.lFirst iv.k = c <;>
    by_cases hjc : idx.lFirst iv.j = c
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    cases mid <;> exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    cases mid <;> exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    cases mid <;> exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3
  · simp only [hic, hkc, hjc, ↓reduceIte] at h1 h2 h3 ⊢
    cases mid <;> exact Nat.add_lt_add (Nat.add_lt_add h1 h2) h3

/-- **Section 3.2.1 Algorithm 1 (`O(r_P)` balanced `sa_lcp`-interval extension)**:
extends a balanced `sa_lcp`-interval of `Q` to `c :: Q` using `ND` and `PD`, returning
`(Option (SaLcpInterval idx), steps)`. -/
def extendSaLcpByRuns (idx : OptBWTRL T hT) (iv : SaLcpInterval idx) (c : α) :
    Option (SaLcpInterval idx) × ℕ :=
  let (iHatOpt, s1) := findFirstCharND idx c iv.i iv.k 0
  match iHatOpt with
  | none => (none, s1)
  | some iHat =>
    let (kHatOpt, s2) := findLastCharPD idx c iv.i iv.k 0
    match kHatOpt with
    | none => (none, s1 + s2)
    | some kHat =>
      if idx.lFirst iv.j = c then
        let (iv', sm) := buildExtendedSaLcp idx iv c iHat kHat (.succ iHat)
        (some iv', s1 + s2 + sm)
      else
        let (predOpt, s3) :=
          if hj : iv.i.1 < iv.j.1 then
            findLastCharPD idx c iv.i ⟨iv.j.1 - 1, by omega⟩ 0
          else (none, 0)
        match predOpt with
        | some jHat =>
          let (iv', sm) := buildExtendedSaLcp idx iv c iHat kHat (.pred jHat)
          (some iv', s1 + s2 + s3 + sm)
        | none =>
          let (succOpt, s4) :=
            if hj : iv.j.1 < iv.k.1 then
              findFirstCharND idx c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k 0
            else (none, 0)
          match succOpt with
          | some jHat =>
            let (iv', sm) := buildExtendedSaLcp idx iv c iHat kHat (.succ jHat)
            (some iv', s1 + s2 + s3 + s4 + sm)
          | none => (none, s1 + s2 + s3 + s4)

private theorem runsInIntervalRange_mono_left {m : ℕ} (lFirst : Fin m → α) {i₁ i₂ k : Fin m}
    (h12 : i₁.1 ≤ i₂.1) :
    runsInIntervalRange lFirst i₂ k ≤ runsInIntervalRange lFirst i₁ k := by
  rw [runsInIntervalRange, runsInIntervalRange]
  refine Nat.add_le_add_left (Finset.card_le_card fun t ht => ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨by omega, ht.2.1, ht.2.2⟩

private theorem runsInIntervalRange_mono_right {m : ℕ} (lFirst : Fin m → α) {i k₁ k₂ : Fin m}
    (h12 : k₁.1 ≤ k₂.1) :
    runsInIntervalRange lFirst i k₁ ≤ runsInIntervalRange lFirst i k₂ := by
  rw [runsInIntervalRange, runsInIntervalRange]
  refine Nat.add_le_add_left (Finset.card_le_card fun t ht => ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨ht.1, by omega, ht.2.2⟩

private theorem runsInIntervalRange_split {m : ℕ} (lFirst : Fin m → α) {i j k : Fin m}
    (hij : i.1 < j.1) (hjk : j.1 < k.1) :
    runsInIntervalRange lFirst i ⟨j.1 - 1, by omega⟩ +
      runsInIntervalRange lFirst ⟨j.1 + 1, by have := k.2; omega⟩ k ≤
      runsInIntervalRange lFirst i k + 1 := by
  rw [runsInIntervalRange, runsInIntervalRange, runsInIntervalRange]
  let A := Finset.univ.filter fun t : Fin m =>
    i.1 < t.1 ∧ t.1 ≤ j.1 - 1 ∧ lFirst ⟨t.1 - 1, by omega⟩ ≠ lFirst t
  let B := Finset.univ.filter fun t : Fin m =>
    j.1 + 1 < t.1 ∧ t.1 ≤ k.1 ∧ lFirst ⟨t.1 - 1, by omega⟩ ≠ lFirst t
  let C := Finset.univ.filter fun t : Fin m =>
    i.1 < t.1 ∧ t.1 ≤ k.1 ∧ lFirst ⟨t.1 - 1, by omega⟩ ≠ lFirst t
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at htA htB
    omega
  have hsub : A ∪ B ⊆ C := by
    intro t ht
    rcases Finset.mem_union.mp ht with htA | htB
    · simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at htA ⊢
      exact ⟨htA.1, by omega, htA.2.2⟩
    · simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at htB ⊢
      exact ⟨by omega, htB.2.1, htB.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hcard
  change (1 + A.card) + (1 + B.card) ≤ (1 + C.card) + 1
  omega

/-- No `c :: Q` occurrence exists in `T` whenever no interval in `[iv.i, iv.k]` has `lFirst = c`. -/
theorem no_occurrence_of_no_char {idx : OptBWTRL T hT} {Q : List α} {iv : SaLcpInterval idx}
    (h : iv.Valid idx Q) {c : α} (hc : c ≠ sentinelChar T hT)
    (hno : ∀ t : Fin idx.lfDS.seq.k, iv.i.1 ≤ t.1 → t.1 ≤ iv.k.1 → idx.lFirst t ≠ c) :
    ∀ r' < T.length, ¬ (c :: Q <+: T.drop (saVal T r')) := by
  intro r' hr' hpref
  obtain ⟨⟨r, hr⟩, hreq⟩ := idx.lfDS.seq.eval_bijective.2 ⟨r', hr'⟩
  have hlf_r : lfMap (bwtLast T) r = r' := by
    have h1 : idx.lfDS.seq.eval r = r' := congrArg Fin.val hreq
    rwa [idx.lf_represents.eval_eq hr] at h1
  rw [← hlf_r] at hpref
  obtain ⟨hchar, hQ⟩ := (cons_prefix_drop_saVal_lfMap_iff hT hc hr).mp hpref
  obtain ⟨hrb, hre⟩ := (h.saInterval_iff r hr).mp hQ
  set t := idx.lfDS.seq.inputIdx r
  obtain ⟨ht1, ht2⟩ := idx.lfDS.seq.inputIdx_spec hr
  have hti : iv.i.1 ≤ t.1 := by
    rw [← idx.lfDS.seq.inputIdx_eq_of_mem h.i_mem.1 h.i_mem.2]
    exact idx.lfDS.seq.inputIdx_mono hrb hr
  have htk : t.1 ≤ iv.k.1 := by
    rw [← idx.lfDS.seq.inputIdx_eq_of_mem h.k_mem.1 h.k_mem.2]
    exact idx.lfDS.seq.inputIdx_mono hre h.e_lt
  rw [idx.lFirst_spec t r ht1 ht2] at hchar
  exact hno t hti htk hchar

/-- **Correctness and `O(r_P)` time bound of `extendSaLcpByRuns`** (`main.tex:266-273`):
returns `some iv'` valid for `c :: Q` if `c :: Q` occurs in `T`, and `none` otherwise, using at most
`3 * r_P + 13` steps. -/
theorem extendSaLcpByRuns_spec (idx : OptBWTRL T hT) {Q : List α} {iv : SaLcpInterval idx}
    (h : iv.Valid idx Q) {c : α} (hc : c ≠ sentinelChar T hT) :
    let res := extendSaLcpByRuns idx iv c
    (match res.1 with
      | none => ∀ r' < T.length, ¬ (c :: Q <+: T.drop (saVal T r'))
      | some iv' => iv'.Valid idx (c :: Q)) ∧
      res.2 ≤ 3 * runsInIntervalRange idx.lFirst iv.i iv.k + 13 := by
  have hik : iv.i.1 ≤ iv.k.1 := h.i_le_k
  have hij : iv.i.1 ≤ iv.j.1 := h.i_le_j
  have hjk : iv.j.1 ≤ iv.k.1 := h.j_le_k
  have h1 := findFirstCharND_spec idx c iv.i iv.k hik 0
  have h2 := findLastCharPD_spec idx c iv.i iv.k hik 0
  dsimp only [extendSaLcpByRuns] at h1 h2 ⊢
  cases hiOpt : (findFirstCharND idx c iv.i iv.k 0).1 with
  | none =>
    rw [hiOpt] at h1
    exact ⟨no_occurrence_of_no_char h hc h1.1, by dsimp only; omega⟩
  | some iHat =>
    rw [hiOpt] at h1
    dsimp only
    cases hkOpt : (findLastCharPD idx c iv.i iv.k 0).1 with
    | none =>
      rw [hkOpt] at h2
      exact (h2.1 iHat h1.1.1 h1.1.2.1 h1.1.2.2.1).elim
    | some kHat =>
      rw [hkOpt] at h2
      dsimp only
      by_cases hjc : idx.lFirst iv.j = c
      · simp only [hjc, ↓reduceIte]
        have hb := buildExtendedSaLcp_spec h hc h1.1 h2.1 (mid := .succ iHat)
          (fun hne => (hne hjc).elim)
        dsimp only at hb
        exact ⟨hb.1, by omega⟩
      · simp only [hjc, ↓reduceIte]
        by_cases hij_lt : iv.i.1 < iv.j.1
        · simp only [hij_lt, ↓reduceDIte]
          have h3 := findLastCharPD_spec idx c iv.i ⟨iv.j.1 - 1, by omega⟩ (by dsimp only; omega) 0
          dsimp only at h3
          cases hpOpt : (findLastCharPD idx c iv.i ⟨iv.j.1 - 1, by omega⟩ 0).1 with
          | some jHat =>
            rw [hpOpt] at h3
            dsimp only
            have hrun3 := runsInIntervalRange_mono_right idx.lFirst (i := iv.i)
              (k₁ := ⟨iv.j.1 - 1, by omega⟩) (k₂ := iv.k) (by dsimp only; omega)
            have hb := buildExtendedSaLcp_spec h hc h1.1 h2.1 (mid := .pred jHat)
              (fun _ => ⟨h3.1.1, by have := h3.1.2.1; omega, h3.1.2.2.1⟩)
            dsimp only at hb
            exact ⟨hb.1, by omega⟩
          | none =>
            rw [hpOpt] at h3
            dsimp only
            by_cases hjk_lt : iv.j.1 < iv.k.1
            · simp only [hjk_lt, ↓reduceDIte]
              have h4 := findFirstCharND_spec idx c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k
                (by dsimp only; omega) 0
              dsimp only at h4
              cases hsOpt : (findFirstCharND idx c
                  ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k 0).1 with
              | some jHat =>
                rw [hsOpt] at h4
                dsimp only
                have hsplit := runsInIntervalRange_split idx.lFirst hij_lt hjk_lt
                have hb := buildExtendedSaLcp_spec h hc h1.1 h2.1 (mid := .succ jHat)
                  (fun _ => ⟨by have := h4.1.1; omega, h4.1.2.1, h4.1.2.2.1⟩)
                dsimp only at hb
                exact ⟨hb.1, by omega⟩
              | none =>
                rw [hsOpt] at h4
                exfalso
                rcases lt_trichotomy iHat.1 iv.j.1 with hlt | heq | hgt
                · exact h3.1 iHat h1.1.1 (by omega) h1.1.2.2.1
                · exact hjc (Fin.ext heq ▸ h1.1.2.2.1)
                · exact h4.1 iHat (by omega) h1.1.2.1 h1.1.2.2.1
            · exfalso
              have hj_eq_k : iv.j = iv.k := Fin.ext (by omega)
              rcases lt_or_eq_of_le (hj_eq_k ▸ h1.1.2.1) with hlt | heq
              · exact h3.1 iHat h1.1.1 (by omega) h1.1.2.2.1
              · exact hjc (Fin.ext heq ▸ h1.1.2.2.1)
        · simp only [hij_lt, ↓reduceDIte]
          have hi_eq_j : iv.i = iv.j := Fin.ext (by omega)
          by_cases hjk_lt : iv.j.1 < iv.k.1
          · simp only [hjk_lt, ↓reduceDIte]
            have h4 := findFirstCharND_spec idx c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k
              (by dsimp only; omega) 0
            dsimp only at h4
            cases hsOpt : (findFirstCharND idx c
                ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k 0).1 with
            | some jHat =>
              rw [hsOpt] at h4
              dsimp only
              have hrun4 := runsInIntervalRange_mono_left idx.lFirst (i₁ := iv.i)
                (i₂ := ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩) (k := iv.k) (by dsimp only; omega)
              have hb := buildExtendedSaLcp_spec h hc h1.1 h2.1 (mid := .succ jHat)
                (fun _ => ⟨by have := h4.1.1; omega, h4.1.2.1, h4.1.2.2.1⟩)
              dsimp only at hb
              exact ⟨hb.1, by omega⟩
            | none =>
              rw [hsOpt] at h4
              exfalso
              rcases eq_or_lt_of_le (hi_eq_j ▸ h1.1.1) with heq | hgt
              · exact hjc (Fin.ext heq.symm ▸ h1.1.2.2.1)
              · exact h4.1 iHat (by omega) h1.1.2.1 h1.1.2.2.1
          · exfalso
            have hiHat_eq : iHat = iv.j := Fin.ext (by have := h1.1.1; have := h1.1.2.1; omega)
            exact hjc (hiHat_eq ▸ h1.1.2.2.1)

end Extension

end SaLcpDef

end Papers.arxiv_2505_15698
