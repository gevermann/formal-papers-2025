module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Wakiyama, Tomohiro I, Hiroshi
   Sakamoto, "Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic
   Encryption", arXiv:2505.12869, https://arxiv.org/abs/2505.12869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12869.NaivePCwc
import Mathlib.Order.Prod.Lex.Basic

/-!
# Algorithm 3 (Improved pCWC): Definitions and Correctness

Definitions and simulation-correctness proofs for Algorithm 3 (`\label{improved-pcwc}`,
`main.tex:381-399`) and the simulation half of Theorem 2 (`\label{Th2}`, `main.tex:461-494`) of
Koki Wakiyama, Tomohiro I, and Hiroshi Sakamoto, *Outsourced Privacy-Preserving Feature Selection
Based on Fully Homomorphic Encryption* (`arXiv:2505.12869`).

Boolean circuit synthesis (`O(k n log³ n)` gates), space bounds (`O(kn)` words), single-round FHE
execution, and the GSW joint non-vacuity witness live in
`Papers.arxiv_2505_12869.ImprovedPCwcCircuit`.

## Main definitions

- `Papers.arxiv_2505_12869.initSortedRows`, `Papers.arxiv_2505_12869.initPrefixLabels`:
  Phase 1 preprocessing (Lines 1–2 of Algorithm 3: initial sort by `\vec{F}` and prefix-label
  table `L[j][i]`).
- `Papers.arxiv_2505_12869.ImprovedState`, `Papers.arxiv_2505_12869.improvedPCwcStep`,
  `Papers.arxiv_2505_12869.improvedPCwc`: Phases 2–3 of Algorithm 3 (`for t = k, ..., 1`:
  stable sort of `(f_{t+1}, PostL, C, MapL)`, update `PostL`, invert `MapL` via sorting network,
  re-align `(f_t, L[t-1])` via `MapL⁻¹`, evaluate `b_t`, and mask `f_t ← f_t · b_t`).

## Main results

- `Papers.arxiv_2505_12869.improvedPCwc_eq_cwcDescending`: Algorithm 3 simulates plaintext CWC
  (in descending elimination order `t = k, ..., 1`).
- `Papers.arxiv_2505_12869.improvedPCwc_eq_naivePCwc`: Algorithm 3 agrees identically with
  Algorithm 2 (`main.tex:466`).
- `Papers.arxiv_2505_12869.improvedPCwc_padded_eq_cwcDescending`,
  `Papers.arxiv_2505_12869.improvedPCwc_isMinimalConsistent`: padded arbitrary-`n` simulation
  and minimal consistency output.
-/

public section

namespace Papers.arxiv_2505_12869

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Phase 1: Initial Sort and Prefix Labels (`Lines 1–3`, `main.tex:387-389`) -/

/-- Key selector for Line 1 of Algorithm 3: all `k` feature bits of `encodeRow`. -/
@[expose] def initSortKey (k : ℕ) : Fin k → Fin (k + 1) :=
  Fin.castSucc

/-- Sorted row bit strings produced by Line 1 of Algorithm 3. -/
@[expose] noncomputable def initSortedBits {d k : ℕ} (D : Dataset (BitonicSort.arity d) k) :
    Fin (BitonicSort.arity d) → BitString (k + 1) :=
  BitonicSort.sort (fun r : BitString (k + 1) => toLex (r ∘ initSortKey k)) d true
    (fun p => encodeRow (D.row p))

/-- Sorted rows produced by Line 1 of Algorithm 3. -/
@[expose] noncomputable def initSortedRows {d k : ℕ} (D : Dataset (BitonicSort.arity d) k) :
    Fin (BitonicSort.arity d) → Row k :=
  fun p => decodeRow (initSortedBits D p)

/-- Incremental prefix equality flags `eqPrefix[j][p]` on the initially sorted rows for
`0 ≤ j ≤ k` (`main.tex:342-346, 388`). -/
@[expose] def initPrefixEq {d k : ℕ} (rows : Fin (BitonicSort.arity d) → Row k) :
    (j : ℕ) → Fin (BitonicSort.arity d) → Bool
  | 0, _ => true
  | j + 1, p =>
    if hj : j < k then
      if hp : 0 < p.val then
        initPrefixEq rows j p &&
          decide ((rows ⟨p.val - 1, by omega⟩).features ⟨j, hj⟩ = (rows p).features ⟨j, hj⟩)
      else true
    else initPrefixEq rows j p

/-- Base equation for `initPrefixEq` at prefix length `0`. -/
@[simp] theorem initPrefixEq_zero {d k : ℕ} (rows : Fin (BitonicSort.arity d) → Row k)
    (p : Fin (BitonicSort.arity d)) : initPrefixEq rows 0 p = true := rfl

/-- Step equation for `initPrefixEq` at positive row index `p > 0`. -/
theorem initPrefixEq_succ_of_pos {d k : ℕ} (rows : Fin (BitonicSort.arity d) → Row k)
    {j : ℕ} (hj : j < k) {p : Fin (BitonicSort.arity d)} (hp : 0 < p.val) :
    initPrefixEq rows (j + 1) p =
      (initPrefixEq rows j p &&
        decide ((rows ⟨p.val - 1, by omega⟩).features ⟨j, hj⟩ = (rows p).features ⟨j, hj⟩)) := by
  simp [initPrefixEq, hj, hp]

/-- Step equation for `initPrefixEq` at row index `0`. -/
theorem initPrefixEq_succ_of_zero {d k : ℕ} (rows : Fin (BitonicSort.arity d) → Row k)
    {j : ℕ} (hj : j < k) {p : Fin (BitonicSort.arity d)} (hp : p.val = 0) :
    initPrefixEq rows (j + 1) p = true := by
  simp [initPrefixEq, hj, hp]

/-- Prefix feature labels `L[j][i]` (`0 ≤ j ≤ k`) computed in Line 2 of Algorithm 3;
`L[0][i] = 0` represents the empty prefix (`main.tex:388`). -/
@[expose] def initPrefixLabels {d k : ℕ} (rows : Fin (BitonicSort.arity d) → Row k) (j : ℕ) :
    Fin (BitonicSort.arity d) → BitVec d :=
  prefixLabels d (initPrefixEq rows j)

/-- Line 1 produces a permutation of the input dataset rows. -/
theorem initSortedRows_perm {d k : ℕ} (D : Dataset (BitonicSort.arity d) k) :
    (List.ofFn (initSortedRows D)).Perm (List.ofFn D.row) := by
  have hperm : (List.ofFn (initSortedBits D)).Perm (List.ofFn fun p => encodeRow (D.row p)) :=
    BitonicSort.sort_perm (fun r : BitString (k + 1) => toLex (r ∘ initSortKey k)) d true
      (fun p => encodeRow (D.row p))
  have hmap := hperm.map decodeRow
  have h1 : (List.ofFn (initSortedBits D)).map decodeRow = List.ofFn (initSortedRows D) := by
    rw [List.map_ofFn]; rfl
  have h2 : (List.ofFn fun p => encodeRow (D.row p)).map decodeRow = List.ofFn D.row := by
    rw [List.map_ofFn]
    congr 1
    funext p
    exact decodeRow_encodeRow (D.row p)
  rwa [h1, h2] at hmap

/-- Line 1 sorts rows lexicographically by the full feature vector `\vec{F}`. -/
theorem initSortedRows_monotone {d k : ℕ} (D : Dataset (BitonicSort.arity d) k) :
    Monotone (fun p => toLex (initSortedRows D p).features) := by
  have hmono : Monotone (fun p => toLex (initSortedBits D p ∘ initSortKey k)) :=
    BitonicSort.monotone_sort (fun r : BitString (k + 1) => toLex (r ∘ initSortKey k)) d
      (fun p => encodeRow (D.row p))
  intro a b hab
  exact hmono hab

/-- Any prefix of a lexicographically monotone feature table is also lexicographically monotone. -/
theorem initSortedRows_prefix_monotone {d k : ℕ} (D : Dataset (BitonicSort.arity d) k)
    (j : ℕ) (hj : j ≤ k) :
    Monotone (fun p => toLex fun s : Fin j => (initSortedRows D p).features ⟨s.val, by omega⟩) := by
  have hmono := initSortedRows_monotone D
  intro a b hab
  have hle := hmono hab
  rw [le_iff_lt_or_eq] at hle ⊢
  rcases hle with hlt | heq
  · obtain ⟨idx, heq_lt, hlt_at⟩ := hlt
    by_cases hidx : idx.val < j
    · left
      refine ⟨⟨idx.val, hidx⟩, ?_, hlt_at⟩
      intro i hi
      exact heq_lt ⟨i.val, by omega⟩ (by change i.val < idx.val; exact hi)
    · right
      apply toLex.injective.eq_iff.mpr
      funext s
      exact heq_lt ⟨s.val, by omega⟩ (by change s.val < idx.val; omega)
  · right
    have hfun := toLex.injective heq
    apply toLex.injective.eq_iff.mpr
    funext s
    exact congrFun hfun ⟨s.val, by omega⟩

/-- Exact characterization of `initPrefixEq` for `j ≤ k`. -/
theorem initPrefixEq_eq_true_iff {d k : ℕ} (rows : Fin (BitonicSort.arity d) → Row k)
    (j : ℕ) (hj : j ≤ k) (i : ℕ) (hi : i + 1 < BitonicSort.arity d) :
    initPrefixEq rows j ⟨i + 1, hi⟩ = true ↔
      ∀ s : Fin k, s.val < j →
        (rows ⟨i, by omega⟩).features s = (rows ⟨i + 1, hi⟩).features s := by
  induction j with
  | zero => simp [initPrefixEq]
  | succ j ih =>
    have hj' : j < k := by omega
    simp only [initPrefixEq, hj', ↓reduceDIte, Nat.succ_pos', Bool.and_eq_true,
      decide_eq_true_eq, Nat.add_sub_cancel]
    rw [ih (by omega)]
    constructor
    · rintro ⟨hprev, hlast⟩ s hs
      by_cases hslt : s.val < j
      · exact hprev s hslt
      · have hseq : s = ⟨j, hj'⟩ := Fin.ext (by change s.val = j; omega)
        rwa [hseq]
    · intro hall
      exact ⟨fun s hs => hall s (by omega), hall ⟨j, hj'⟩ (by change j < j + 1; omega)⟩

/-- Exact grouping property of `initPrefixLabels`: `L[j][p] = L[j][q]` iff rows `p` and `q` share
the same feature prefix `\vec{F}[..j]` (`main.tex:407`). -/
theorem initPrefixLabels_eq_iff {d k : ℕ} (D : Dataset (BitonicSort.arity d) k)
    (j : ℕ) (hj : j ≤ k) (p q : Fin (BitonicSort.arity d)) :
    initPrefixLabels (initSortedRows D) j p = initPrefixLabels (initSortedRows D) j q ↔
      ∀ s : Fin k, s.val < j →
        (initSortedRows D p).features s = (initSortedRows D q).features s := by
  let κ : Fin (BitonicSort.arity d) → Lex (BitString j) :=
    fun r => toLex fun s : Fin j => (initSortedRows D r).features ⟨s.val, by omega⟩
  have hmono : Monotone κ := initSortedRows_prefix_monotone D j hj
  have hsame : ∀ (i : ℕ) (hi : i + 1 < BitonicSort.arity d),
      initPrefixEq (initSortedRows D) j ⟨i + 1, hi⟩ = true ↔ κ ⟨i, by omega⟩ = κ ⟨i + 1, hi⟩ := by
    intro i hi
    rw [initPrefixEq_eq_true_iff (initSortedRows D) j hj i hi]
    constructor
    · intro h
      apply toLex.injective.eq_iff.mpr
      funext s
      exact h ⟨s.val, by omega⟩ s.isLt
    · intro h s hs
      exact congrFun (toLex.injective h) ⟨s.val, hs⟩
  unfold initPrefixLabels
  rw [prefixLabels_eq_iff d (initPrefixEq (initSortedRows D) j) κ hmono hsame]
  constructor
  · intro h s hs
    exact congrFun (toLex.injective h) ⟨s.val, hs⟩
  · intro h
    apply toLex.injective.eq_iff.mpr
    funext s
    exact h ⟨s.val, by omega⟩ s.isLt

/-! ### Phases 2 & 3: State, Record Layouts, and Algorithm 3 (`improvedPCwc`) -/

/-- State carried across iterations `t = k, ..., 1` of Algorithm 3 (`main.tex:389-396`). -/
@[ext] structure ImprovedState (d k : ℕ) where
  /-- Current masked feature column `f_{t+1}` aligned with `postL` (all-false initially). -/
  prevFeat : Fin (BitonicSort.arity d) → Bool
  /-- Suffix group labels `PostL[1..N]` for `\vec{F}[t+2..]`. -/
  postL : Fin (BitonicSort.arity d) → BitVec d
  /-- Class labels `C[1..N]` aligned with `PostL`. -/
  cls : Fin (BitonicSort.arity d) → Bool
  /-- Row-index permutation `MapL[1..N]` recording original sorted indices in `PostL` order. -/
  mapL : Fin (BitonicSort.arity d) → BitVec d
  /-- Accumulated selection bit vector `b[1..k]`. -/
  bits : Fin k → Bool

/-- Record layout for Line 5 of Algorithm 3 (`width = (1 + d) + (1 + (d + d)) = 3 * d + 2`):
first `1 + d` bits form the stability sort key `(prevFeat p, indexBits p)`; remaining `1 + 2 * d`
bits hold the payload `(cls p, postL p, mapL p)`. -/
@[expose] def packStep5 {d k : ℕ} (st : ImprovedState d k)
    (p : Fin (BitonicSort.arity d)) : BitString ((1 + d) + (1 + (d + d))) :=
  Fin.append
    (Fin.append (fun _ : Fin 1 => st.prevFeat p) (indexBits p))
    (Fin.append (fun _ : Fin 1 => st.cls p)
      (Fin.append (BitString.equivBitVec.symm (st.postL p))
        (BitString.equivBitVec.symm (st.mapL p))))

/-- Extract `f_{t+1}` from a Line 5 record. -/
@[expose] def unpackStep5Feat {d : ℕ} (r : BitString ((1 + d) + (1 + (d + d)))) : Bool :=
  r (Fin.castAdd (1 + (d + d)) (Fin.castAdd d 0))

/-- Extract `C` from a Line 5 record. -/
@[expose] def unpackStep5Cls {d : ℕ} (r : BitString ((1 + d) + (1 + (d + d)))) : Bool :=
  r (Fin.natAdd (1 + d) (Fin.castAdd (d + d) 0))

/-- Extract `PostL` from a Line 5 record. -/
@[expose] def unpackStep5PostL {d : ℕ} (r : BitString ((1 + d) + (1 + (d + d)))) : BitVec d :=
  BitString.equivBitVec fun i : Fin d =>
    r (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.castAdd d i)))

/-- Extract `MapL` from a Line 5 record. -/
@[expose] def unpackStep5MapL {d : ℕ} (r : BitString ((1 + d) + (1 + (d + d)))) : BitVec d :=
  BitString.equivBitVec fun i : Fin d =>
    r (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.natAdd d i)))

@[simp] theorem unpackStep5Feat_pack {d k : ℕ} (st : ImprovedState d k)
    (p : Fin (BitonicSort.arity d)) : unpackStep5Feat (packStep5 st p) = st.prevFeat p := by
  simp [unpackStep5Feat, packStep5, Fin.append_left]

@[simp] theorem unpackStep5Cls_pack {d k : ℕ} (st : ImprovedState d k)
    (p : Fin (BitonicSort.arity d)) : unpackStep5Cls (packStep5 st p) = st.cls p := by
  simp [unpackStep5Cls, packStep5, Fin.append_right, Fin.append_left]

@[simp] theorem unpackStep5PostL_pack {d k : ℕ} (st : ImprovedState d k)
    (p : Fin (BitonicSort.arity d)) : unpackStep5PostL (packStep5 st p) = st.postL p := by
  simp only [unpackStep5PostL, packStep5, Fin.append_right, Fin.append_left]
  exact BitString.equivBitVec_getLsbD (st.postL p)

@[simp] theorem unpackStep5MapL_pack {d k : ℕ} (st : ImprovedState d k)
    (p : Fin (BitonicSort.arity d)) : unpackStep5MapL (packStep5 st p) = st.mapL p := by
  simp only [unpackStep5MapL, packStep5, Fin.append_right]
  exact BitString.equivBitVec_getLsbD (st.mapL p)

theorem packStep5_feat {d k : ℕ} (st : ImprovedState d k) (p : Fin (BitonicSort.arity d))
    (i : Fin 1) :
    packStep5 st p (Fin.castAdd (1 + (d + d)) (Fin.castAdd d i)) = st.prevFeat p := by
  simp [packStep5, Fin.append_left]

theorem packStep5_idx {d k : ℕ} (st : ImprovedState d k) (p : Fin (BitonicSort.arity d))
    (i : Fin d) :
    packStep5 st p (Fin.castAdd (1 + (d + d)) (Fin.natAdd 1 i)) = indexBits p i := by
  simp [packStep5, Fin.append_left, Fin.append_right]

theorem packStep5_cls {d k : ℕ} (st : ImprovedState d k) (p : Fin (BitonicSort.arity d))
    (i : Fin 1) :
    packStep5 st p (Fin.natAdd (1 + d) (Fin.castAdd (d + d) i)) = st.cls p := by
  simp [packStep5, Fin.append_right, Fin.append_left]

theorem packStep5_postL {d k : ℕ} (st : ImprovedState d k) (p : Fin (BitonicSort.arity d))
    (i : Fin d) :
    packStep5 st p (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.castAdd d i))) =
      (st.postL p).getLsbD i.val := by
  rw [packStep5, Fin.append_right, Fin.append_right, Fin.append_left]
  rfl

theorem packStep5_mapL {d k : ℕ} (st : ImprovedState d k) (p : Fin (BitonicSort.arity d))
    (i : Fin d) :
    packStep5 st p (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.natAdd d i))) =
      (st.mapL p).getLsbD i.val := by
  rw [packStep5, Fin.append_right, Fin.append_right, Fin.append_right]
  rfl

/-- Line 5 of Algorithm 3: stably sort `(f_{t+1}, PostL, C, MapL)` by key `f_{t+1}` using the
appended `d`-bit index suffix (`main.tex:391, 499-500`). -/
@[expose] noncomputable def step5Sort {d k : ℕ} (st : ImprovedState d k) :
    Fin (BitonicSort.arity d) → BitString ((1 + d) + (1 + (d + d))) :=
  BitonicSort.sort
    (fun r : BitString ((1 + d) + (1 + (d + d))) => toLex (r ∘ Fin.castAdd (1 + (d + d))))
    d true (packStep5 st)

/-- Adjacent equality test on sorted `(f_{t+1}, PostL)` for Line 6 of Algorithm 3 (`main.tex:392`,
`main.tex:475`). -/
@[expose] def step6SamePost {d : ℕ}
    (feat5 : Fin (BitonicSort.arity d) → Bool)
    (postL5 : Fin (BitonicSort.arity d) → BitVec d)
    (p : Fin (BitonicSort.arity d)) : Bool :=
  if hp : 0 < p.val then
    decide (feat5 ⟨p.val - 1, by omega⟩ = feat5 p) &&
      decide (postL5 ⟨p.val - 1, by omega⟩ = postL5 p)
  else true

theorem step6SamePost_of_pos {d : ℕ} (feat5 : Fin (BitonicSort.arity d) → Bool)
    (postL5 : Fin (BitonicSort.arity d) → BitVec d) {p : Fin (BitonicSort.arity d)}
    (hp : 0 < p.val) :
    step6SamePost feat5 postL5 p =
      (decide (feat5 ⟨p.val - 1, by omega⟩ = feat5 p) &&
        decide (postL5 ⟨p.val - 1, by omega⟩ = postL5 p)) := by
  simp [step6SamePost, hp]

theorem step6SamePost_of_zero {d : ℕ} (feat5 : Fin (BitonicSort.arity d) → Bool)
    (postL5 : Fin (BitonicSort.arity d) → BitVec d) {p : Fin (BitonicSort.arity d)}
    (hp : p.val = 0) :
    step6SamePost feat5 postL5 p = true := by
  simp [step6SamePost, hp]

/-- Record layout for Line 7a (computing `MapL⁻¹`, `main.tex:419`): `(msbBits (mapL p), p)` of
width `d + d`. -/
@[expose] def packStep7a {d : ℕ} (mapL : Fin (BitonicSort.arity d) → BitVec d)
    (p : Fin (BitonicSort.arity d)) : BitString (d + d) :=
  Fin.append (msbBits (mapL p)) (BitString.equivBitVec.symm (BitVec.ofNat d p.val))

theorem packStep7a_key {d : ℕ} (mapL : Fin (BitonicSort.arity d) → BitVec d)
    (p : Fin (BitonicSort.arity d)) (i : Fin d) :
    packStep7a mapL p (Fin.castAdd d i) = (mapL p).getLsbD (d - 1 - i.val) := by
  rw [packStep7a, Fin.append_left]
  rfl

theorem packStep7a_val {d : ℕ} (mapL : Fin (BitonicSort.arity d) → BitVec d)
    (p : Fin (BitonicSort.arity d)) (i : Fin d) :
    packStep7a mapL p (Fin.natAdd d i) = (BitVec.ofNat d p.val).getLsbD i.val := by
  rw [packStep7a, Fin.append_right]
  rfl

/-- Extract the second `d`-bit word (`MapL⁻¹[r]`) from a Line 7a record. -/
@[expose] def unpackStep7aVal {d : ℕ} (r : BitString (d + d)) : BitVec d :=
  BitString.equivBitVec (r ∘ Fin.natAdd d)

@[simp] theorem unpackStep7aVal_pack {d : ℕ} (mapL : Fin (BitonicSort.arity d) → BitVec d)
    (p : Fin (BitonicSort.arity d)) :
    unpackStep7aVal (packStep7a mapL p) = BitVec.ofNat d p.val := by
  have h : packStep7a mapL p ∘ Fin.natAdd d = BitString.equivBitVec.symm (BitVec.ofNat d p.val) :=
    funext fun i => by rw [Function.comp_apply, packStep7a, Fin.append_right]
  simp [unpackStep7aVal, h]

/-- Line 7a: invert permutation `MapL` by sorting `(MapL[p], p)` with key `MapL[p]`
(`main.tex:419`). -/
@[expose] noncomputable def step7aSort {d : ℕ} (mapL : Fin (BitonicSort.arity d) → BitVec d) :
    Fin (BitonicSort.arity d) → BitString (d + d) :=
  BitonicSort.sort (fun r : BitString (d + d) => toLex (r ∘ Fin.castAdd d)) d true
    (packStep7a mapL)

/-- Record layout for Line 7b (aligning `(f_t, L[t-1])` by `MapL⁻¹`, `main.tex:393, 420-421`):
`(msbBits (mapLInv r), origFeat r, origL r)` of width `d + (1 + d)`. -/
@[expose] def packStep7b {d : ℕ}
    (mapLInv : Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : Fin (BitonicSort.arity d) → Bool)
    (origL : Fin (BitonicSort.arity d) → BitVec d)
    (r : Fin (BitonicSort.arity d)) : BitString (d + (1 + d)) :=
  Fin.append (msbBits (mapLInv r))
    (Fin.append (fun _ : Fin 1 => origFeat r) (BitString.equivBitVec.symm (origL r)))

/-- Extract aligned `f_t` from a Line 7b record. -/
@[expose] def unpackStep7bFeat {d : ℕ} (r : BitString (d + (1 + d))) : Bool :=
  r (Fin.natAdd d (Fin.castAdd d 0))

/-- Extract aligned `L[t-1]` from a Line 7b record. -/
@[expose] def unpackStep7bL {d : ℕ} (r : BitString (d + (1 + d))) : BitVec d :=
  BitString.equivBitVec fun i : Fin d => r (Fin.natAdd d (Fin.natAdd 1 i))

@[simp] theorem unpackStep7bFeat_pack {d : ℕ}
    (mapLInv : Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : Fin (BitonicSort.arity d) → Bool)
    (origL : Fin (BitonicSort.arity d) → BitVec d)
    (r : Fin (BitonicSort.arity d)) :
    unpackStep7bFeat (packStep7b mapLInv origFeat origL r) = origFeat r := by
  simp [unpackStep7bFeat, packStep7b, Fin.append_right, Fin.append_left]

@[simp] theorem unpackStep7bL_pack {d : ℕ}
    (mapLInv : Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : Fin (BitonicSort.arity d) → Bool)
    (origL : Fin (BitonicSort.arity d) → BitVec d)
    (r : Fin (BitonicSort.arity d)) :
    unpackStep7bL (packStep7b mapLInv origFeat origL r) = origL r := by
  simp only [unpackStep7bL, packStep7b, Fin.append_right]
  exact BitString.equivBitVec_getLsbD (origL r)

theorem packStep7b_key {d : ℕ} (mapLInv : Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : Fin (BitonicSort.arity d) → Bool)
    (origL : Fin (BitonicSort.arity d) → BitVec d)
    (r : Fin (BitonicSort.arity d)) (i : Fin d) :
    packStep7b mapLInv origFeat origL r (Fin.castAdd (1 + d) i) =
      (mapLInv r).getLsbD (d - 1 - i.val) := by
  rw [packStep7b, Fin.append_left]
  rfl

theorem packStep7b_feat {d : ℕ} (mapLInv : Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : Fin (BitonicSort.arity d) → Bool)
    (origL : Fin (BitonicSort.arity d) → BitVec d)
    (r : Fin (BitonicSort.arity d)) (i : Fin 1) :
    packStep7b mapLInv origFeat origL r (Fin.natAdd d (Fin.castAdd d i)) = origFeat r := by
  rw [packStep7b, Fin.append_right, Fin.append_left]

theorem packStep7b_L {d : ℕ} (mapLInv : Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : Fin (BitonicSort.arity d) → Bool)
    (origL : Fin (BitonicSort.arity d) → BitVec d)
    (r : Fin (BitonicSort.arity d)) (i : Fin d) :
    packStep7b mapLInv origFeat origL r (Fin.natAdd d (Fin.natAdd 1 i)) =
      (origL r).getLsbD i.val := by
  rw [packStep7b, Fin.append_right, Fin.append_right]
  rfl

/-- Line 7b: align `(f_t, L[t-1])` into `PostL` order by sorting with key `MapL⁻¹`
(`main.tex:393`). -/
@[expose] noncomputable def step7bSort {d : ℕ}
    (mapLInv : Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : Fin (BitonicSort.arity d) → Bool)
    (origL : Fin (BitonicSort.arity d) → BitVec d) :
    Fin (BitonicSort.arity d) → BitString (d + (1 + d)) :=
  BitonicSort.sort (fun r : BitString (d + (1 + d)) => toLex (r ∘ Fin.castAdd (1 + d))) d true
    (packStep7b mapLInv origFeat origL)

/-- Line 8 of Algorithm 3 (`main.tex:394`): compute `b_t ∈ {0, 1}` = `μ_bin(F \ {f_t})` from
adjacent pairs of `(L[t-1][π(p)], PostL[p], C[p])`. -/
@[expose] def step8ComputeBt {d : ℕ}
    (alignedL postLNew : Fin (BitonicSort.arity d) → BitVec d)
    (cls5 : Fin (BitonicSort.arity d) → Bool) : Bool :=
  decide (∃ p : Fin (BitonicSort.arity d - 1),
    postLNew ⟨p.val, by omega⟩ = postLNew ⟨p.val + 1, by omega⟩ ∧
      alignedL ⟨p.val, by omega⟩ = alignedL ⟨p.val + 1, by omega⟩ ∧
      cls5 ⟨p.val, by omega⟩ ≠ cls5 ⟨p.val + 1, by omega⟩)

theorem step8ComputeBt_eq_true_iff {d : ℕ}
    (alignedL postLNew : Fin (BitonicSort.arity d) → BitVec d)
    (cls5 : Fin (BitonicSort.arity d) → Bool) :
    step8ComputeBt alignedL postLNew cls5 = true ↔
      ∃ p : Fin (BitonicSort.arity d - 1),
        postLNew ⟨p.val, by omega⟩ = postLNew ⟨p.val + 1, by omega⟩ ∧
          alignedL ⟨p.val, by omega⟩ = alignedL ⟨p.val + 1, by omega⟩ ∧
          cls5 ⟨p.val, by omega⟩ ≠ cls5 ⟨p.val + 1, by omega⟩ := by
  simp [step8ComputeBt]

/-- One complete iteration (Lines 5–9) of Algorithm 3 for feature `t : Fin k`. -/
@[expose] noncomputable def improvedPCwcStep {d k : ℕ}
    (origRows : Fin (BitonicSort.arity d) → Row k)
    (origL : (j : ℕ) → Fin (BitonicSort.arity d) → BitVec d)
    (st : ImprovedState d k) (t : Fin k) : ImprovedState d k :=
  let s5 := step5Sort st
  let feat5 := fun p => unpackStep5Feat (s5 p)
  let cls5 := fun p => unpackStep5Cls (s5 p)
  let postL5 := fun p => unpackStep5PostL (s5 p)
  let mapL5 := fun p => unpackStep5MapL (s5 p)
  let postLNew := prefixLabels d (step6SamePost feat5 postL5)
  let s7a := step7aSort mapL5
  let mapLInv := fun r => unpackStep7aVal (s7a r)
  let s7b := step7bSort mapLInv (fun r => (origRows r).features t) (origL t.val)
  let alignedFeat := fun p => unpackStep7bFeat (s7b p)
  let alignedL := fun p => unpackStep7bL (s7b p)
  let bt := step8ComputeBt alignedL postLNew cls5
  { prevFeat := fun p => alignedFeat p && bt
    postL := postLNew
    cls := cls5
    mapL := mapL5
    bits := fun j => if j = t then bt else st.bits j }

theorem improvedPCwcStep_bits_self {d k : ℕ}
    (origRows : Fin (BitonicSort.arity d) → Row k)
    (origL : (j : ℕ) → Fin (BitonicSort.arity d) → BitVec d)
    (st : ImprovedState d k) (t : Fin k) :
    (improvedPCwcStep origRows origL st t).bits t =
      step8ComputeBt
        (fun p => unpackStep7bL
          (step7bSort
            (fun r => unpackStep7aVal (step7aSort (fun q => unpackStep5MapL (step5Sort st q)) r))
            (fun r => (origRows r).features t) (origL t.val) p))
        (prefixLabels d (step6SamePost
          (fun p => unpackStep5Feat (step5Sort st p))
          (fun p => unpackStep5PostL (step5Sort st p))))
        (fun p => unpackStep5Cls (step5Sort st p)) := by
  simp [improvedPCwcStep]

theorem improvedPCwcStep_bits_ne {d k : ℕ}
    (origRows : Fin (BitonicSort.arity d) → Row k)
    (origL : (j : ℕ) → Fin (BitonicSort.arity d) → BitVec d)
    (st : ImprovedState d k) {t j : Fin k} (hjt : j ≠ t) :
    (improvedPCwcStep origRows origL st t).bits j = st.bits j := by
  simp [improvedPCwcStep, hjt]

/-- Loop of Algorithm 3 for `t = m - 1, m - 2, ..., 0`. -/
@[expose] noncomputable def improvedPCwcLoop {d k : ℕ}
    (origRows : Fin (BitonicSort.arity d) → Row k)
    (origL : (j : ℕ) → Fin (BitonicSort.arity d) → BitVec d)
    (st : ImprovedState d k) : (m : ℕ) → m ≤ k → ImprovedState d k
  | 0, _ => st
  | m + 1, hm =>
    improvedPCwcLoop origRows origL (improvedPCwcStep origRows origL st ⟨m, hm⟩) m (by omega)

/-- Initial state after Lines 1–3 of Algorithm 3 (`main.tex:387-389`). -/
@[expose] noncomputable def improvedInitState {d k : ℕ}
    (D : Dataset (BitonicSort.arity d) k) : ImprovedState d k where
  prevFeat _ := false
  postL _ := 0#d
  cls p := (initSortedRows D p).label
  mapL p := BitVec.ofNat d p.val
  bits _ := false

@[simp] theorem improvedInitState_postL {d k : ℕ} (D : Dataset (BitonicSort.arity d) k)
    (p : Fin (BitonicSort.arity d)) : (improvedInitState D).postL p = 0#d := rfl

@[simp] theorem improvedInitState_mapL {d k : ℕ} (D : Dataset (BitonicSort.arity d) k)
    (p : Fin (BitonicSort.arity d)) :
    (improvedInitState D).mapL p = BitVec.ofNat d p.val := rfl

/-- Algorithm 3 (`\label{improved-pcwc}`, `main.tex:381-399`) on a `2 ^ d`-row, `k`-feature
dataset: returns the selection bit vector `b = (b_1, ..., b_k)`. -/
@[expose] noncomputable def improvedPCwc (d : ℕ) :
    (k : ℕ) → Dataset (BitonicSort.arity d) k → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k' + 1, D =>
    let rows₀ := initSortedRows D
    let L₀ := initPrefixLabels rows₀
    (improvedPCwcLoop rows₀ L₀ (improvedInitState D) (k' + 1) le_rfl).bits

/-! ### Correctness of Algorithm 3 (Theorem 2, Simulation Part) -/

/-- Stability property of Line 5: `step5Sort st` induces a bijection `σ : Fin N ≃ Fin N` such
that `step5Sort st p = packStep5 st (σ p)` and `p < q` implies either `feat5 p < feat5 q` or
`feat5 p = feat5 q ∧ σ p < σ q`. -/
private theorem step5Sort_stable {d k : ℕ} (st : ImprovedState d k) :
    ∃ σ : Fin (BitonicSort.arity d) ≃ Fin (BitonicSort.arity d),
      (∀ p, step5Sort st p = packStep5 st (σ p)) ∧
        ∀ p q, p < q →
          st.prevFeat (σ p) < st.prevFeat (σ q) ∨
            (st.prevFeat (σ p) = st.prevFeat (σ q) ∧ σ p < σ q) := by
  let key : BitString ((1 + d) + (1 + (d + d))) → Lex (BitString (1 + d)) :=
    fun r => toLex (r ∘ Fin.castAdd (1 + (d + d)))
  have hkey_pack : ∀ p, key (packStep5 st p) =
      toLex (Fin.append (fun _ : Fin 1 => st.prevFeat p) (indexBits p)) := fun p => by
    apply toLex.injective.eq_iff.mpr
    funext i
    simp [packStep5, Fin.append_left]
  have hinj : Function.Injective (key ∘ packStep5 st) := by
    intro a b hab
    simp only [Function.comp_apply, hkey_pack] at hab
    have hfun := toLex.injective hab
    have hidx : indexBits a = indexBits b := by
      funext i
      have h := congrFun hfun (Fin.natAdd 1 i)
      simpa [Fin.append_right] using h
    exact indexBits_injective d hidx
  obtain ⟨σ, hσ, hstrict⟩ := bitonicSort_injective_strictMono key (packStep5 st) hinj
  refine ⟨σ, hσ, fun p q hpq => ?_⟩
  have hlt := hstrict hpq
  simp only [Function.comp_apply, hσ, hkey_pack] at hlt
  obtain ⟨idx, heq_lt, hlt_at⟩ := hlt
  refine Fin.addCases (fun i hi_eq hi_lt => ?_) (fun j hj_eq hj_lt => ?_) idx heq_lt hlt_at
  · left
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simpa [Fin.append_left] using hi_lt
  · right
    have hfeat_eq : st.prevFeat (σ p) = st.prevFeat (σ q) := by
      have h0 := hj_eq (Fin.castAdd d 0) (by change 0 < 1 + j.val; omega)
      simpa [Fin.append_left] using h0
    have hidx_lt : toLex (indexBits (σ p)) < toLex (indexBits (σ q)) := by
      refine ⟨j, ?_, ?_⟩
      · intro i hi
        have h := hj_eq (Fin.natAdd 1 i) (by change 1 + i.val < 1 + j.val; omega)
        simpa [Fin.append_right] using h
      · simpa [Fin.append_right] using hj_lt
    exact ⟨hfeat_eq, (toLex_indexBits_lt_iff (σ p) (σ q)).mp hidx_lt⟩

/-- Permutation list invariant for reindexing `List.ofFn` by a bijection `π : Fin N ≃ Fin N`. -/
private theorem list_ofFn_comp_equiv_perm {α : Type*} {N : ℕ} (f : Fin N → α)
    (π : Fin N ≃ Fin N) :
    (List.ofFn (f ∘ π)).Perm (List.ofFn f) := by
  have hfin : (List.finRange N).map π |>.Perm (List.finRange N) := by
    rw [List.perm_iff_count]
    intro a
    have hnodup1 : ((List.finRange N).map π).Nodup :=
      (List.nodup_finRange N).map π.injective
    have hnodup2 : (List.finRange N).Nodup := List.nodup_finRange N
    rw [List.Nodup.count hnodup1, List.Nodup.count hnodup2]
    have hmem1 : a ∈ (List.finRange N).map π :=
      List.mem_map.mpr ⟨π.symm a, List.mem_finRange _, π.apply_symm_apply a⟩
    have hmem2 : a ∈ List.finRange N := List.mem_finRange a
    simp [hmem1, hmem2]
  have hmap := hfin.map f
  simpa only [List.map_map, List.ofFn_eq_map] using hmap

/-- Descending list helper matching `improvedPCwcLoop`. -/
private def descListImp (k : ℕ) : (m : ℕ) → m ≤ k → List (Fin k)
  | 0, _ => []
  | m + 1, hm => ⟨m, hm⟩ :: descListImp k m (by omega)

private theorem descListImp_full (k : ℕ) : descListImp k k le_rfl = (List.finRange k).reverse := by
  have hlen : (descListImp k k le_rfl).length = k := by
    suffices ∀ m (hm : m ≤ k), (descListImp k m hm).length = m from this k le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => simp [descListImp, ih (by omega)]
  have hget : ∀ m (hm : m ≤ k) (i : ℕ) (hi : i < (descListImp k m hm).length),
      ((descListImp k m hm)[i]'hi).val = m - 1 - i := by
    intro m hm
    induction m with
    | zero => intro i hi; simp [descListImp] at hi
    | succ m ih =>
      intro i hi
      cases i with
      | zero => simp [descListImp]
      | succ i =>
        simp only [descListImp, List.getElem_cons_succ]
        rw [ih (by omega) i (by simpa [descListImp] using hi)]
        omega
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    apply Fin.ext
    rw [hget k le_rfl i hi1]
    simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange, Fin.val_cast]

/-- Loop invariant for Algorithm 3 at remaining step count `m ≤ k` and current candidate set `S`. -/
private structure ImprovedInv {d k : ℕ} (D : Dataset (BitonicSort.arity d) k)
    (m : ℕ) (S : Finset (Fin k)) (st : ImprovedState d k) : Prop where
  /-- Current permutation `MapL : Fin N ≃ Fin N` mapping `PostL` positions to sorted rows. -/
  perm : ∃ π : Fin (BitonicSort.arity d) ≃ Fin (BitonicSort.arity d),
    (∀ p, st.mapL p = BitVec.ofNat d (π p).val) ∧
    (∀ p, st.cls p = (initSortedRows D (π p)).label) ∧
    Monotone (fun p => (st.postL p).toNat) ∧
    (∀ p q, st.postL p = st.postL q ↔
      ∀ j : Fin k, m + 1 ≤ j.val →
        (maskRow S (initSortedRows D (π p))).features j =
          (maskRow S (initSortedRows D (π q))).features j) ∧
    (∀ p q, st.postL p = st.postL q → p < q → π p < π q) ∧
    (∀ p, st.prevFeat p =
      if hm : m < k then (maskRow S (initSortedRows D (π p))).features ⟨m, hm⟩ else false)
  /-- All unprocessed features `j < m` remain in `S`. -/
  lo_mem : ∀ j : Fin k, j.val < m → j ∈ S
  /-- Processed decision bits `j ≥ m` record membership in `S`. -/
  bits_spec : ∀ j : Fin k, m ≤ j.val → (st.bits j = true ↔ j ∈ S)

/-- One-step invariant preservation and `b_t` correctness for `improvedPCwcStep`. -/
private theorem improvedPCwcStep_inv {d k : ℕ} (D : Dataset (BitonicSort.arity d) k)
    {m : ℕ} (hm : m + 1 ≤ k) {S : Finset (Fin k)} {st : ImprovedState d k}
    (hinv : ImprovedInv D (m + 1) S st) :
    ImprovedInv D m (cwcStep D S ⟨m, hm⟩)
      (improvedPCwcStep (initSortedRows D) (initPrefixLabels (initSortedRows D)) st ⟨m, hm⟩) := by
  let rows₀ := initSortedRows D
  let L₀ := initPrefixLabels rows₀
  let t : Fin k := ⟨m, hm⟩
  let S' := cwcStep D S t
  obtain ⟨π, hmapL, hcls, hpost_mono, hpost_eq, hstable, hprev⟩ := hinv.perm
  -- Step 1 (Line 5): stable sort by `(st.prevFeat, indexBits)`
  obtain ⟨σ, hσ, hσ_stable⟩ := step5Sort_stable st
  let π' : Fin (BitonicSort.arity d) ≃ Fin (BitonicSort.arity d) := σ.trans π
  let s5 := step5Sort st
  let feat5 := fun p => unpackStep5Feat (s5 p)
  let cls5 := fun p => unpackStep5Cls (s5 p)
  let postL5 := fun p => unpackStep5PostL (s5 p)
  let mapL5 := fun p => unpackStep5MapL (s5 p)
  have hfeat5 : ∀ p, feat5 p = st.prevFeat (σ p) := fun p => by
    simp [feat5, s5, hσ p]
  have hcls5 : ∀ p, cls5 p = (rows₀ (π' p)).label := fun p => by
    simp [cls5, s5, hσ p, hcls, π', rows₀]
  have hpostL5 : ∀ p, postL5 p = st.postL (σ p) := fun p => by
    simp [postL5, s5, hσ p]
  have hmapL5 : ∀ p, mapL5 p = BitVec.ofNat d (π' p).val := fun p => by
    simp [mapL5, s5, hσ p, hmapL, π']
  let κ5 : Fin (BitonicSort.arity d) → Bool ×ₗ ℕ :=
    fun p => toLex (feat5 p, (postL5 p).toNat)
  have hκ5_mono : Monotone κ5 := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [Prod.Lex.toLex_le_toLex]
      rcases hσ_stable a b hlt with hflt | ⟨hfeq, hσlt⟩
      · left; simpa [hfeat5] using hflt
      · right
        exact ⟨by simpa [hfeat5] using hfeq,
          by simpa [hpostL5] using hpost_mono hσlt.le⟩
  have hsame6 : ∀ (i : ℕ) (hi : i + 1 < BitonicSort.arity d),
      step6SamePost feat5 postL5 ⟨i + 1, hi⟩ = true ↔ κ5 ⟨i, by omega⟩ = κ5 ⟨i + 1, hi⟩ := by
    intro i hi
    simp only [step6SamePost, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel, Bool.and_eq_true,
      decide_eq_true_eq, κ5, toLex.injective.eq_iff, Prod.mk.injEq, BitVec.toNat_inj]
  -- Step 2 (Line 6): `postLNew` groups by `(feat5, postL5)` and preserves stability
  let postLNew := prefixLabels d (step6SamePost feat5 postL5)
  have hpostNew_mono : Monotone (fun p => (postLNew p).toNat) :=
    prefixLabels_monotone d _
  have hpostNew_eq_pair : ∀ p q, postLNew p = postLNew q ↔
      feat5 p = feat5 q ∧ postL5 p = postL5 q := fun p q => by
    rw [prefixLabels_eq_iff d _ κ5 hκ5_mono hsame6]
    simp only [κ5, toLex.injective.eq_iff, Prod.mk.injEq, BitVec.toNat_inj]
  have hpostNew_eq_S : ∀ p q, postLNew p = postLNew q ↔
      ∀ j : Fin k, m + 1 ≤ j.val →
        (maskRow S (rows₀ (π' p))).features j = (maskRow S (rows₀ (π' q))).features j := by
    intro p q
    rw [hpostNew_eq_pair p q, hfeat5 p, hfeat5 q, hpostL5 p, hpostL5 q, hpost_eq (σ p) (σ q)]
    rw [hprev (σ p), hprev (σ q)]
    constructor
    · rintro ⟨hf, hrest⟩ j hj
      by_cases hjm : j.val = m + 1
      · have hmlt : m + 1 < k := by omega
        have hj_eq : j = ⟨m + 1, hmlt⟩ := Fin.ext hjm
        simpa [hmlt, hj_eq, π', rows₀] using hf
      · exact hrest j (by omega)
    · intro hall
      refine ⟨?_, fun j hj => hall j (by omega)⟩
      by_cases hmlt : m + 1 < k
      · simp only [hmlt, ↓reduceDIte]
        exact hall ⟨m + 1, hmlt⟩ (by change m + 1 ≤ m + 1; omega)
      · simp only [hmlt, ↓reduceDIte]
  have hstable' : ∀ p q, postLNew p = postLNew q → p < q → π' p < π' q := by
    intro p q heq hpq
    obtain ⟨hfeq, hpeq⟩ := (hpostNew_eq_pair p q).mp heq
    rw [hfeat5 p, hfeat5 q] at hfeq
    rw [hpostL5 p, hpostL5 q] at hpeq
    rcases hσ_stable p q hpq with hflt | ⟨_, hσlt⟩
    · exact absurd hfeq hflt.ne
    · exact hstable (σ p) (σ q) hpeq hσlt
  -- Step 3 (Line 7a): invert `MapL` via sorting network
  let s7a := step7aSort mapL5
  let mapLInv := fun r => unpackStep7aVal (s7a r)
  have hmapLInv : ∀ r, mapLInv r = BitVec.ofNat d (π'.symm r).val := by
    have hkey7a : ∀ p, toLex (packStep7a mapL5 p ∘ Fin.castAdd d) = toLex (indexBits (π' p)) :=
      fun p => by
        apply toLex.injective.eq_iff.mpr
        rw [← msbBits_ofNat_eq_indexBits (π' p)]
        funext i
        simp [packStep7a, Fin.append_left, hmapL5 p]
    intro r
    have hsort := bitonicSort_bijection_eq_symm
      (fun recBits : BitString (d + d) => toLex (recBits ∘ Fin.castAdd d))
      (packStep7a mapL5) π' hkey7a r
    simp only [mapLInv, s7a, step7aSort, hsort, unpackStep7aVal_pack]
  -- Step 4 (Line 7b): align `(f_t, L[m])` into `PostL` order via `MapL⁻¹`
  let s7b := step7bSort mapLInv (fun r => (rows₀ r).features t) (L₀ m)
  let alignedFeat := fun p => unpackStep7bFeat (s7b p)
  let alignedL := fun p => unpackStep7bL (s7b p)
  have h7b_eq : ∀ p, s7b p = packStep7b mapLInv (fun r => (rows₀ r).features t) (L₀ m) (π' p) := by
    have hkey7b : ∀ r, toLex (packStep7b mapLInv (fun r => (rows₀ r).features t) (L₀ m) r ∘
        Fin.castAdd (1 + d)) = toLex (indexBits (π'.symm r)) := fun r => by
      apply toLex.injective.eq_iff.mpr
      rw [← msbBits_ofNat_eq_indexBits (π'.symm r)]
      funext i
      simp [packStep7b, Fin.append_left, hmapLInv r]
    intro p
    simpa [s7b, step7bSort] using bitonicSort_bijection_eq_symm
      (fun recBits : BitString (d + (1 + d)) => toLex (recBits ∘ Fin.castAdd (1 + d)))
      (packStep7b mapLInv (fun r => (rows₀ r).features t) (L₀ m)) π'.symm hkey7b p
  have halignedFeat : ∀ p, alignedFeat p = (rows₀ (π' p)).features t := fun p => by
    simp [alignedFeat, h7b_eq p]
  have halignedL : ∀ p, alignedL p = L₀ m (π' p) := fun p => by
    simp [alignedL, h7b_eq p]
  -- Step 5 (Line 8): `(PostL_new, alignedL)` is monotone and determines equality on `S \ {t}`
  let bt := step8ComputeBt alignedL postLNew cls5
  let κ8 : Fin (BitonicSort.arity d) → ℕ ×ₗ ℕ :=
    fun p => toLex ((postLNew p).toNat, (alignedL p).toNat)
  have hκ8_mono : Monotone κ8 := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [Prod.Lex.toLex_le_toLex]
      rcases eq_or_lt_of_le (hpostNew_mono hab) with heq | hplt
      · right
        refine ⟨heq, ?_⟩
        have hpeq : postLNew a = postLNew b := BitVec.eq_of_toNat_eq heq
        have hπlt : π' a < π' b := hstable' a b hpeq hlt
        rw [halignedL a, halignedL b]
        exact prefixLabels_monotone d _ hπlt.le
      · left; exact hplt
  let maskedPermD : Dataset (BitonicSort.arity d) k :=
    Dataset.ofRows fun p => maskRow S (rows₀ (π' p))
  have hκ8_key : ∀ p q, κ8 p = κ8 q ↔
      ∀ j ∈ (Finset.univ.erase t : Finset (Fin k)),
        maskedPermD.features p j = maskedPermD.features q j := by
    intro p q
    have hL_iff : alignedL p = alignedL q ↔
        ∀ j : Fin k, j.val < m → (rows₀ (π' p)).features j = (rows₀ (π' q)).features j := by
      rw [halignedL p, halignedL q]
      exact initPrefixLabels_eq_iff D m (by omega) (π' p) (π' q)
    simp only [κ8, toLex.injective.eq_iff, Prod.mk.injEq, BitVec.toNat_inj]
    rw [hpostNew_eq_S p q, hL_iff]
    constructor
    · rintro ⟨hhi, hlo⟩ j hj
      have hjne : j.val ≠ m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases hjlt : j.val < m
      · have hjS : j ∈ S := hinv.lo_mem j (by omega)
        simp only [maskedPermD, Dataset.ofRows_features, maskRow_features_of_mem _ hjS]
        exact hlo j hjlt
      · exact hhi j (by omega)
    · intro hall
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have hne : j ≠ t := fun h => by have := congrArg Fin.val h; dsimp [t] at this; omega
        exact hall j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      · have hne : j ≠ t := fun h => by have := congrArg Fin.val h; dsimp [t] at this; omega
        have hjS : j ∈ S := hinv.lo_mem j (by omega)
        have h := hall j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        simpa only [maskedPermD, Dataset.ofRows_features, maskRow_features_of_mem _ hjS] using h
  have hbt_iff : bt = true ↔ ¬ IsConsistent D (S.erase t) := by
    have hperm_rows : (List.ofFn fun p => maskRow S (rows₀ (π' p))).Perm
        (List.ofFn fun p => maskRow S (D.row p)) := by
      have h1 := list_ofFn_comp_equiv_perm (fun r => maskRow S (rows₀ r)) π'
      have h2 := (initSortedRows_perm D).map (maskRow S)
      rw [List.map_ofFn, List.map_ofFn] at h2
      exact h1.trans h2
    have hcons_eq :
        IsConsistent maskedPermD (Finset.univ.erase t) ↔ IsConsistent D (S.erase t) := by
      rw [isConsistent_iff_of_perm hperm_rows, isConsistent_maskRow_erase_iff D.row S t]
      rfl
    rw [← hcons_eq, not_isConsistent_iff_exists_adjacent_of_monotone maskedPermD
      (Finset.univ.erase t) κ8 hκ8_mono hκ8_key]
    simp only [bt, step8ComputeBt, decide_eq_true_eq, κ8, toLex.injective.eq_iff, Prod.mk.injEq,
      BitVec.toNat_inj, maskedPermD, Dataset.ofRows_label, maskRow_label, hcls5, and_assoc]
  -- Step 6 (Line 9): assemble new invariant for `m` and `S'`
  have hmask_gt : ∀ j : Fin k, m + 1 ≤ j.val → ∀ r,
      (maskRow S' r).features j = (maskRow S r).features j := by
    intro j hj r
    have hne : j ≠ t := fun h => by have := congrArg Fin.val h; dsimp [t] at this; omega
    simp only [maskRow_features, S', mem_cwcStep_of_ne D S hne]
  refine ⟨⟨π', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hmapL5
  · exact hcls5
  · exact hpostNew_mono
  · intro p q
    change postLNew p = postLNew q ↔ _
    rw [hpostNew_eq_S p q]
    constructor <;> intro h j hj
    · rw [hmask_gt j hj, hmask_gt j hj]; exact h j hj
    · rw [← hmask_gt j hj, ← hmask_gt j hj]; exact h j hj
  · exact hstable'
  · intro p
    have htS : t ∈ S := hinv.lo_mem t (by change m < m + 1; omega)
    have hlt_m : m < k := by omega
    simp only [hlt_m, ↓reduceDIte]
    change (alignedFeat p && bt) = (maskRow S' (rows₀ (π' p))).features t
    rw [halignedFeat p]
    by_cases hcons : IsConsistent D (S.erase t)
    · have hbt_f : bt = false := by
        cases h : bt
        · rfl
        · exact absurd hcons (hbt_iff.mp h)
      have hS'_eq : S' = S.erase t := cwcStep_of_consistent D hcons
      rw [hbt_f, hS'_eq, Bool.and_false, maskRow_features_of_notMem _ (Finset.notMem_erase t S)]
    · have hbt_t : bt = true := hbt_iff.mpr hcons
      have hS'_eq : S' = S := cwcStep_of_not_consistent D hcons
      rw [hbt_t, hS'_eq, Bool.and_true, maskRow_features_of_mem _ htS]
  · intro j hj
    have hne : j ≠ t := fun h => by have := congrArg Fin.val h; dsimp [t] at this; omega
    exact (mem_cwcStep_of_ne D S hne).mpr (hinv.lo_mem j (by omega))
  · intro j hj
    by_cases hjt : j = t
    · subst hjt
      have htS : t ∈ S := hinv.lo_mem t (by change m < m + 1; omega)
      have hbt_step : (improvedPCwcStep rows₀ L₀ st t).bits t = bt := by
        simp only [improvedPCwcStep, ↓reduceIte]
        rfl
      change (improvedPCwcStep rows₀ L₀ st t).bits t = true ↔ t ∈ S'
      rw [hbt_step, hbt_iff]
      by_cases hcons : IsConsistent D (S.erase t)
      · simp [S', cwcStep_of_consistent D hcons, hcons]
      · simp [S', cwcStep_of_not_consistent D hcons, hcons, htS]
    · have hgt : m + 1 ≤ j.val := by
        have : j.val ≠ m := fun h => hjt (Fin.ext h)
        omega
      have hbit_eq : (improvedPCwcStep rows₀ L₀ st t).bits j = st.bits j := by
        simp [improvedPCwcStep, hjt]
      rw [hbit_eq, hinv.bits_spec j hgt]
      exact (mem_cwcStep_of_ne D S hjt).symm

/-- Full loop invariant induction for `improvedPCwcLoop`. -/
private theorem improvedPCwcLoop_spec {d k : ℕ} (D : Dataset (BitonicSort.arity d) k)
    (m : ℕ) (hm : m ≤ k) (S : Finset (Fin k)) (st : ImprovedState d k)
    (hinv : ImprovedInv D m S st) :
    ∀ j : Fin k,
      (improvedPCwcLoop (initSortedRows D) (initPrefixLabels (initSortedRows D)) st m hm).bits j =
          true ↔ j ∈ cwcFold D (descListImp k m hm) S := by
  induction m generalizing S st with
  | zero =>
    intro j
    simpa [improvedPCwcLoop, descListImp] using hinv.bits_spec j (Nat.zero_le _)
  | succ m ih =>
    simpa [improvedPCwcLoop, descListImp] using
      ih (by omega) (cwcStep D S ⟨m, hm⟩) _ (improvedPCwcStep_inv D hm hinv)

/-- Theorem 2 (simulation part, `main.tex:462`): Algorithm 3 (`improvedPCwc`) simulates plaintext
CWC (in descending elimination order `t = k, ..., 1`). -/
theorem improvedPCwc_eq_cwcDescending (d k : ℕ) (D : Dataset (BitonicSort.arity d) k) :
    bitsToSubset (improvedPCwc d k D) = cwcDescending D := by
  cases k with
  | zero =>
    ext j; exact j.elim0
  | succ k' =>
    ext j
    rw [mem_bitsToSubset, cwcDescending_eq_fold, ← descListImp_full]
    have hinit : ImprovedInv D (k' + 1) Finset.univ (improvedInitState D) := by
      refine ⟨⟨Equiv.refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro p; rfl
      · intro p; rfl
      · intro a b _; exact le_rfl
      · intro p q
        simp only [improvedInitState, true_iff]
        intro s hs; omega
      · intro p q _ hpq; exact hpq
      · intro p
        simp [improvedInitState]
      · intro _ _; exact Finset.mem_univ _
      · intro i hi; omega
    simpa only [improvedPCwc] using
      improvedPCwcLoop_spec D (k' + 1) le_rfl Finset.univ (improvedInitState D) hinit j

/-- Algorithm 3 agrees identically with Algorithm 2 on every power-of-two dataset
(`main.tex:466`). -/
theorem improvedPCwc_eq_naivePCwc (d k : ℕ) (D : Dataset (BitonicSort.arity d) k) :
    improvedPCwc d k D = naivePCwc d k D := by
  rw [← subsetToBits_bitsToSubset (improvedPCwc d k D),
    ← subsetToBits_bitsToSubset (naivePCwc d k D),
    improvedPCwc_eq_cwcDescending, naivePCwc_eq_cwcDescending]

/-- Theorem 2 (simulation on arbitrary dataset size `n` via power-of-two padding):
Algorithm 3 on `padDataset D` produces `cwcDescending D`. -/
theorem improvedPCwc_padded_eq_cwcDescending {n k : ℕ} (D : Dataset n k) :
    bitsToSubset (improvedPCwc (padDepth n) k (decodeDataset (encodePaddedDataset D))) =
      cwcDescending D := by
  rw [improvedPCwc_eq_cwcDescending]
  exact cwcDescending_congr_isConsistent _ D (isConsistent_decode_encodePadded_iff D)

/-- On any consistent dataset, Algorithm 3 outputs a minimal consistent feature subset. -/
theorem improvedPCwc_isMinimalConsistent {n k : ℕ} (D : Dataset n k)
    (hcons : IsConsistent D Finset.univ) :
    IsMinimalConsistent D
      (bitsToSubset (improvedPCwc (padDepth n) k (decodeDataset (encodePaddedDataset D)))) := by
  rw [improvedPCwc_padded_eq_cwcDescending]
  exact cwcDescending_isMinimalConsistent D hcons

end Papers.arxiv_2505_12869
