module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe A. Louza, Arnaud Lefebvre, "In-Place
   BWT and Lyndon Array Construction in Constant Space", arXiv:2512.20869,
   https://arxiv.org/abs/2512.20869. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20869.InPlaceBWT
public import Papers.arxiv_2512_20869.LyndonArray

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# In-Place BWT and Lyndon Array Construction (Section 4 & Appendix A)

Formalization of Section 4 (`main.tex:374-516`), Figures 1--3 (`main.tex:176-196`, `321-367`,
`423-464`), and Appendix A (`main.tex:550-599`) of Felipe A. Louza and Arnaud Lefebvre, *"In-Place
BWT and Lyndon Array Construction in Constant Space"* (`arXiv:2512.20869`).

## Main definitions

* `Papers.arxiv_2512_20869.isaStep5`, `bwtLyndonLocal`: Section 4 algorithm maintaining the
  0-based partial inverse suffix array `ISA(T_s)` via Step 5 (`main.tex:379-415`) followed by
  in-place NSV conversion (`main.tex:467-478`).
* `Papers.arxiv_2512_20869.appendixStep5`, `appendixStep`, `bwtLyndonAppendix`: Appendix A
  algorithm (`main.tex:554-597`) maintaining the globally shifted inverse suffix array
  `LA[i] = s + ISA(T_s)[i - s]`.
* `Papers.arxiv_2512_20869.ConstSpaceState`, `ConstSpaceState.step`: explicit deterministic
  register-and-two-array machine over an arbitrary unbounded `[LinearOrder α]`, using strictly
  `O(1)` extra space (6 scalar registers and finite control) beyond `T` and `LA`.

## Main results

* `Papers.arxiv_2512_20869.lemma_step5_maintains_isa`: Lemma (`main.tex:399-415`) — Step 5
  maintains the exact rank information for all suffixes currently present in `BWT(T_s)`.
* `Papers.arxiv_2512_20869.counterexample_step5_ge_s_banana`: compiling witness showing that
  the literal threshold `ISA[i] ≥ s` in `main.tex:396` (rather than `ISA[i] ≥ r`, as used in the
  proof at `main.tex:411-412`) fails at `s = 0` on `T = BANANA$`.
* `Papers.arxiv_2512_20869.bwtLyndonLocal_correct`, `bwtLyndonAppendix_correct`: end-to-end
  correctness of both Section 4 and Appendix A algorithms for all `T ∈ Σ$` over any `[LinearOrder
  α]`, returning `(bwt T, lyndonArray T)` (`= (bwtLast T, lyndonArray T)`).
* `Papers.arxiv_2512_20869.constSpaceMachine_correct_and_quadratic`: the constant-extra-space
  machine halts in at most `5 * T.length ^ 2` elementary steps over any unbounded ordered alphabet
  `α`, overwriting `T` with `bwt T` (`= bwtLast T`) and `LA` with `lyndonArray T`.
* `Papers.arxiv_2512_20869.figure1_banana_values`, `figure2_and_figure3_banana_step0`: exact
  verification of Figures 1--3 on `T = BANANA$`.
-/

public section

namespace Papers.arxiv_2512_20869

/-! ## Section 4: Step 5 and Lemma (`main.tex:385-415`) -/

/-- **Step 5 (Section 4, `main.tex:395-397` with `≥ r` per proof `main.tex:411-412`)**: set
`ISA[s] = r`, and increment by `1` every entry `ISA[i]` (`s + 1 ≤ i < n`) with `ISA[i] ≥ r`. -/
@[expose] def isaStep5 (isa : List ℕ) (s r : ℕ) : List ℕ :=
  (List.range isa.length).map fun i ↦
    if i = s then r
    else if s + 1 ≤ i then
      let v := isa[i]?.getD 0
      if r ≤ v then v + 1 else v
    else isa[i]?.getD 0

@[simp] theorem length_isaStep5 (isa : List ℕ) (s r : ℕ) :
    (isaStep5 isa s r).length = isa.length := by
  simp [isaStep5]

theorem getElem_isaStep5 (isa : List ℕ) (s r : ℕ) {i : ℕ} (hi : i < isa.length) :
    (isaStep5 isa s r)[i]'(by simpa using hi) =
      if i = s then r
      else if s + 1 ≤ i then
        if r ≤ isa[i] then isa[i] + 1 else isa[i]
      else isa[i] := by
  simp only [isaStep5, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- **Lemma (`main.tex:399-415`)**: Step 5 maintains the exact rank information for all suffixes
currently present in `BWT(T_s)` — if `isa[s + 1 .. n - 1] = ISA(T_{s+1})` and `r = ISA(T_s)[0]`,
then after Step 5, `isa'[s .. n - 1] = ISA(T_s)`. -/
theorem lemma_step5_maintains_isa {α : Type*} [LinearOrder α] {T : List (WithBot α)} {isa : List ℕ}
    {s r : ℕ} (hs : s + 1 < T.length) (hlen : isa.length = T.length)
    (hinv : isa.drop (s + 1) = inverseSuffixArray (T.drop (s + 1)))
    (hr : r = (inverseSuffixArray (T.drop s))[0]'(by simp; omega)) :
    (isaStep5 isa s r).length = T.length ∧
      (isaStep5 isa s r).drop s = inverseSuffixArray (T.drop s) := by
  have hTs : T.drop s = T[s]'(by omega) :: T.drop (s + 1) := List.drop_eq_getElem_cons (by omega)
  refine ⟨by rw [length_isaStep5, hlen], ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_
  have hk_len : k < (T.drop s).length := by simpa [length_inverseSuffixArray] using hk₂
  have hsk_lt : s + k < isa.length := by
    simp only [List.length_drop] at hk_len
    omega
  rw [List.getElem_drop, getElem_isaStep5 isa s r hsk_lt]
  cases k with
  | zero =>
    simp only [Nat.add_zero, ↓reduceIte, hr]
  | succ k =>
    have hne : s + (k + 1) ≠ s := by omega
    have hge : s + 1 ≤ s + (k + 1) := by omega
    simp only [hne, hge, ↓reduceIte]
    have hkW : k < (T.drop (s + 1)).length := by
      simp only [List.length_drop] at hk_len ⊢
      omega
    have hisa_k : isa[s + (k + 1)]'hsk_lt =
        (inverseSuffixArray (T.drop (s + 1)))[k]'(by simpa using hkW) := by
      have hget := congrArg (fun l ↦ l[k]?) hinv
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega : s + 1 + k < isa.length),
        List.getElem?_eq_getElem (by simpa using hkW)] at hget
      have hidx : s + (k + 1) = s + 1 + k := by omega
      simp only [hidx]
      exact Option.some.inj hget
    have hshift := getElem_inverseSuffixArray_cons_succ (T[s]'(by omega)) (T.drop (s + 1)) hkW
    have hshift' : (inverseSuffixArray (T.drop s))[k + 1]'(by simpa using hk_len) =
        if (inverseSuffixArray (T.drop (s + 1)))[k]'(by simpa using hkW) < r then
          (inverseSuffixArray (T.drop (s + 1)))[k]'(by simpa using hkW)
        else
          (inverseSuffixArray (T.drop (s + 1)))[k]'(by simpa using hkW) + 1 := by
      simp only [hr, hTs]
      exact hshift
    rw [hisa_k, hshift']
    split_ifs <;> omega

/-- One iteration (Steps 1--5) of the Section 4 algorithm (`main.tex:379-397`). -/
@[expose] def bwtIsaLocalStep {α : Type*} [LinearOrder α] (A : List (WithBot α)) (isa : List ℕ)
    (s : ℕ) : List (WithBot α) × List ℕ :=
  let (A', r) := bwtStep A s
  (A', isaStep5 isa s r)

/-- Descending loop running Steps 1--5 for `s = k, k - 1, …, 0` (`main.tex:379`). -/
@[expose] def bwtIsaLocalLoop {α : Type*} [LinearOrder α] (A : List (WithBot α)) (isa : List ℕ) :
    ℕ → List (WithBot α) × List ℕ
  | 0 => bwtIsaLocalStep A isa 0
  | k + 1 =>
    let (A', isa') := bwtIsaLocalStep A isa (k + 1)
    bwtIsaLocalLoop A' isa' k

/-- Full Section 4 algorithm (`main.tex:374-478`): initializes `ISA[n - 1] = 0`, executes Steps 1--5
for `s = n - 2, n - 3, …, 0`, and converts `ISA` in place into `LA` via `nsvOverwrite`. -/
@[expose] def bwtLyndonLocal {α : Type*} [LinearOrder α] (T : List (WithBot α)) :
    List (WithBot α) × List ℕ :=
  if T.length ≤ 1 then (T, List.replicate T.length 1)
  else
    let isa₀ := List.replicate T.length 0
    let (B, isa) := bwtIsaLocalLoop T isa₀ (T.length - 2)
    (B, nsvOverwrite isa)

private theorem bwtIsaLocalLoop_correct {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) :
    ∀ k (A : List (WithBot α)) (isa : List ℕ), k + 1 < T.length →
      A.length = T.length → isa.length = T.length →
      A.take (k + 1) = T.take (k + 1) →
      A.drop (k + 1) = bwt (T.drop (k + 1)) →
      isa.drop (k + 1) = inverseSuffixArray (T.drop (k + 1)) →
      bwtIsaLocalLoop A isa k = (bwt T, inverseSuffixArray T)
  | 0, A, isa, hk, hlenA, hlenI, hpref, hsuf, hisa => by
    have ⟨_, hr, _, hdropA⟩ := bwtStep_correct hT hk hlenA hpref hsuf
    have ⟨_, hdropI⟩ := lemma_step5_maintains_isa hk hlenI hisa hr
    simp only [bwtIsaLocalLoop, bwtIsaLocalStep, List.drop_zero] at hdropA hdropI ⊢
    exact Prod.ext hdropA hdropI
  | k + 1, A, isa, hk, hlenA, hlenI, hpref, hsuf, hisa => by
    have ⟨hlenA', hr, hpref', hsuf'⟩ := bwtStep_correct hT hk hlenA hpref hsuf
    have ⟨hlenI', hisa'⟩ := lemma_step5_maintains_isa hk hlenI hisa hr
    exact bwtIsaLocalLoop_correct hT k (bwtStep A (k + 1)).1
      (isaStep5 isa (k + 1) (bwtStep A (k + 1)).2) (by omega) hlenA' hlenI' hpref' hsuf' hisa'

/-- **End-to-end correctness of the Section 4 algorithm (`main.tex:374-478`)**: for any sentineled
string `T ∈ Σ$` over any linearly ordered alphabet `α`, `bwtLyndonLocal T` computes
`(bwt T, lyndonArray T)`. -/
theorem bwtLyndonLocal_correct {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : IsSentineled T) :
    bwtLyndonLocal T = (bwt T, lyndonArray T) := by
  have h2 := hT.two_le_length
  rw [bwtLyndonLocal]
  simp only [show ¬ (T.length ≤ 1) by omega, ↓reduceIte]
  have hloop : bwtIsaLocalLoop T (List.replicate T.length 0) (T.length - 2) =
      (bwt T, inverseSuffixArray T) := by
    refine bwtIsaLocalLoop_correct hT.toHasUniqueEndMarker (T.length - 2) T
      (List.replicate T.length 0) (by omega) rfl (List.length_replicate) rfl ?_ ?_
    · have hidx : T.length - 2 + 1 = T.length - 1 := by omega
      rw [hidx, hT.toHasUniqueEndMarker.drop_singleton, bwt_singleton_bot]
    · have hidx : T.length - 2 + 1 = T.length - 1 := by omega
      rw [hidx, hT.toHasUniqueEndMarker.drop_singleton, inverseSuffixArray_singleton_bot,
        List.drop_replicate]
      have hsub : T.length - (T.length - 1) = 1 := by omega
      rw [hsub]
      rfl
  rw [hloop, nsvOverwrite_inverseSuffixArray]

/-- **Bridge to `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`**: `bwtLyndonLocal T` computes
`(bwtLast T, lyndonArray T)` for every `T ∈ Σ$`. -/
theorem bwtLyndonLocal_eq_bwtLast_lyndonArray {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : IsSentineled T) :
    bwtLyndonLocal T = (bwtLast T, lyndonArray T) := by
  rw [bwtLyndonLocal_correct hT, bwt_eq_bwtLast hT.toHasUniqueEndMarker]

/-! ## Formalization Note 3: literal `ISA[i] ≥ s` in Step 5 (`main.tex:396`) -/

/-- Literal transcription of Step 5 (`main.tex:396`) incrementing entries `ISA[i] ≥ s` instead of
`ISA[i] ≥ r`. -/
@[expose] def isaStep5LiteralGeS (isa : List ℕ) (s r : ℕ) : List ℕ :=
  (List.range isa.length).map fun i ↦
    if i = s then r
    else if s + 1 ≤ i then
      let v := isa[i]?.getD 0
      if s ≤ v then v + 1 else v
    else isa[i]?.getD 0

/-- **Counterexample to literal `ISA[i] ≥ s` in Step 5 (`main.tex:396`) on `T = BANANA$`**:
at `s = 0` (`r = 4`), `isa = [0, 3, 5, 2, 4, 1, 0]` satisfies `isa.drop 1 = ISA(ANANA$)`, and
`isaStep5 isa 0 4 = [4, 3, 6, 2, 5, 1, 0] = ISA(BANANA$)`, whereas literal `ISA[i] ≥ s` increments
every suffix entry (`≥ 0`) and produces `[4, 4, 6, 3, 5, 2, 1] ≠ ISA(BANANA$)`. -/
theorem counterexample_step5_ge_s_banana :
    let T : List (WithBot ℕ) := withSentinel [1, 0, 2, 0, 2, 0]
    let isa : List ℕ := 0 :: inverseSuffixArray (T.drop 1)
    IsSentineled T ∧
      isa.drop 1 = inverseSuffixArray (T.drop 1) ∧
      isaStep5 isa 0 4 = inverseSuffixArray T ∧
      isaStep5LiteralGeS isa 0 4 = [4, 4, 6, 3, 5, 2, 1] ∧
      isaStep5LiteralGeS isa 0 4 ≠ inverseSuffixArray T := by
  intro T isa
  have hT : IsSentineled T := isSentineled_withSentinel (by decide)
  have hsa1 : suffixArray (T.drop 1) = [5, 4, 2, 0, 3, 1] := by
    symm
    rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
    decide
  have hisa1 : inverseSuffixArray (T.drop 1) = [3, 5, 2, 4, 1, 0] := by
    rw [inverseSuffixArray_eq_of_suffixArray hsa1]
    rfl
  have hsa0 : suffixArray T = [6, 5, 3, 1, 0, 4, 2] := by
    symm
    rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
    decide
  have hisa0 : inverseSuffixArray T = [4, 3, 6, 2, 5, 1, 0] := by
    rw [inverseSuffixArray_eq_of_suffixArray hsa0]
    rfl
  have hisa : isa = [0, 3, 5, 2, 4, 1, 0] := by
    change 0 :: inverseSuffixArray (T.drop 1) = _
    rw [hisa1]
  refine ⟨hT, by rfl, ?_, ?_, ?_⟩
  · rw [hisa, hisa0]
    decide
  · rw [hisa]
    decide
  · rw [hisa, hisa0]
    decide

/-! ## Appendix A: Globally shifted ISA variant (`main.tex:554-597`) -/

/-- Base-case initialization of `LA` in Appendix A (`main.tex:559-560`): `LA[n - 2] = n - 1` and
`LA[n - 1] = n - 2`. -/
@[expose] def appendixInitLa (n : ℕ) : List ℕ :=
  ((List.replicate n 0).set (n - 2) (n - 1)).set (n - 1) (n - 2)

/-- Length of `appendixInitLa n` is `n`. -/
@[simp] theorem length_appendixInitLa (n : ℕ) : (appendixInitLa n).length = n := by
  simp [appendixInitLa]

/-- Final entry of `appendixInitLa n` (`n ≥ 2`) is `n - 2`. -/
theorem getElem_appendixInitLa_last {n : ℕ} (hn : 2 ≤ n) :
    (appendixInitLa n)[n - 1]'(by simp; omega) = n - 2 := by
  simp [appendixInitLa]

/-- Penultimate entry of `appendixInitLa n` (`n ≥ 2`) is `n - 1`. -/
theorem getElem_appendixInitLa_penult {n : ℕ} (hn : 2 ≤ n) :
    (appendixInitLa n)[n - 2]'(by simp; omega) = n - 1 := by
  simp only [appendixInitLa, List.getElem_set_of_ne (by omega : n - 1 ≠ n - 2),
    List.getElem_set_self]

/-- Prefix entries of `appendixInitLa n` strictly before `n - 2` are `0`. -/
theorem getElem_appendixInitLa_of_lt {n k : ℕ} (hk : k < n - 2) :
    (appendixInitLa n)[k]'(by simp; omega) = 0 := by
  simp only [appendixInitLa, List.getElem_set_of_ne (by omega : n - 1 ≠ k),
    List.getElem_set_of_ne (by omega : n - 2 ≠ k), List.getElem_replicate]

/-- Step 5 in Appendix A (`main.tex:584-587`): decrement every `LA[i]` (`s + 1 ≤ i < n`) with
`LA[i] ≤ rGlob`, and set `LA[s] = rGlob`. -/
@[expose] def appendixStep5 (la : List ℕ) (s rGlob : ℕ) : List ℕ :=
  (List.range la.length).map fun i ↦
    if i = s then rGlob
    else if s + 1 ≤ i then
      let v := la[i]?.getD 0
      if v ≤ rGlob then v - 1 else v
    else la[i]?.getD 0

@[simp] theorem length_appendixStep5 (la : List ℕ) (s rGlob : ℕ) :
    (appendixStep5 la s rGlob).length = la.length := by
  simp [appendixStep5]

theorem getElem_appendixStep5 (la : List ℕ) (s rGlob : ℕ) {i : ℕ} (hi : i < la.length) :
    (appendixStep5 la s rGlob)[i]'(by simpa using hi) =
      if i = s then rGlob
      else if s + 1 ≤ i then
        if la[i] ≤ rGlob then la[i] - 1 else la[i]
      else la[i] := by
  simp only [appendixStep5, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- **Appendix A shifted-ISA invariant (`main.tex:584-587`)**: if `LA[i] = (s + 1) +
ISA(T_{s+1})[i - (s + 1)]` for all `i ≥ s + 1` and `rGlob = s + ISA(T_s)[0]`, then after
`appendixStep5`, `LA'[i] = s + ISA(T_s)[i - s]` for all `i ≥ s`. -/
theorem appendixStep5_maintains_shifted_isa {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    {la : List ℕ} {s rGlob : ℕ} (hs : s + 1 < T.length) (hlen : la.length = T.length)
    (hinv : ∀ i (hi : i < T.length), s + 1 ≤ i →
      la[i]'(hlen.symm ▸ hi) =
        (s + 1) + (inverseSuffixArray (T.drop (s + 1)))[i - (s + 1)]'(by simp; omega))
    (hr : rGlob = s + (inverseSuffixArray (T.drop s))[0]'(by simp; omega)) :
    (appendixStep5 la s rGlob).length = T.length ∧
      ∀ i (hi : i < T.length), s ≤ i →
        (appendixStep5 la s rGlob)[i]'(by rw [length_appendixStep5, hlen]; exact hi) =
          s + (inverseSuffixArray (T.drop s))[i - s]'(by simp; omega) := by
  have hTs : T.drop s = T[s]'(by omega) :: T.drop (s + 1) := List.drop_eq_getElem_cons (by omega)
  refine ⟨by rw [length_appendixStep5, hlen], fun i hi hsi ↦ ?_⟩
  rw [getElem_appendixStep5 la s rGlob (hlen.symm ▸ hi)]
  rcases Nat.eq_or_lt_of_le hsi with rfl | hlt
  · simp only [↓reduceIte, Nat.sub_self, hr]
  · have hne : i ≠ s := by omega
    have hge : s + 1 ≤ i := by omega
    simp only [hne, hge, ↓reduceIte, hinv i hi hge]
    set k := i - (s + 1)
    have hkW : k < (T.drop (s + 1)).length := by simp only [List.length_drop]; omega
    have his : i - s = k + 1 := by omega
    simp only [his]
    have hshift := getElem_inverseSuffixArray_cons_succ (T[s]'(by omega)) (T.drop (s + 1)) hkW
    have hshift' : (inverseSuffixArray (T.drop s))[k + 1]'(by simp; omega) =
        if (inverseSuffixArray (T.drop (s + 1)))[k]'(by simpa using hkW) <
            (inverseSuffixArray (T.drop s))[0]'(by simp; omega) then
          (inverseSuffixArray (T.drop (s + 1)))[k]'(by simpa using hkW)
        else
          (inverseSuffixArray (T.drop (s + 1)))[k]'(by simpa using hkW) + 1 := by
      simp only [hTs]
      exact hshift
    rw [hshift']
    simp only [hr, show i - (s + 1) = k from rfl]
    split_ifs <;> omega

/-- One iteration (`s`) of the Appendix A loop (`main.tex:562-588`), using the two-loop split-count
global rank `rGlob = s + count(≤ c in A[s+1..p-1]) + count(< c in A[p..n-1])`. -/
@[expose] def appendixStep {α : Type*} [LinearOrder α] (A : List (WithBot α)) (la : List ℕ)
    (s : ℕ) : List (WithBot α) × List ℕ :=
  let c := A[s]?.getD ⊥
  let p := findEndMarker A s
  let rGlob := s + ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ c) +
    (A.drop p).countP (· < c)
  let A₁ := A.set p c
  let A₂ := shiftLeftLoop A₁ s rGlob
  (A₂, appendixStep5 la s rGlob)

/-- First component of `appendixStep A la s` given `findEndMarker A s = p`. -/
theorem appendixStep_fst_of_findEndMarker {α : Type*} [LinearOrder α] {A : List (WithBot α)}
    {la : List ℕ} {s p : ℕ} (hp : findEndMarker A s = p) :
    (appendixStep A la s).1 =
      shiftLeftLoop (A.set p (A[s]?.getD ⊥)) s
        (s + ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ A[s]?.getD ⊥) +
          (A.drop p).countP (· < A[s]?.getD ⊥)) := by
  simp only [appendixStep, hp]

/-- Second component of `appendixStep A la s` given `findEndMarker A s = p`. -/
theorem appendixStep_snd_of_findEndMarker {α : Type*} [LinearOrder α] {A : List (WithBot α)}
    {la : List ℕ} {s p : ℕ} (hp : findEndMarker A s = p) :
    (appendixStep A la s).2 =
      appendixStep5 la s
        (s + ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ A[s]?.getD ⊥) +
          (A.drop p).countP (· < A[s]?.getD ⊥)) := by
  simp only [appendixStep, hp]

/-- One Appendix A iteration agrees with `bwtStep` on the text array and updates `LA` via
`appendixStep5` at the global rank `s + (bwtStep A s).2`. -/
theorem appendixStep_eq {α : Type*} [LinearOrder α] {T A : List (WithBot α)}
    (hT : HasUniqueEndMarker T) {la : List ℕ} {s : ℕ} (hs : s + 1 < T.length)
    (hlenA : A.length = T.length)
    (hpref : A.take (s + 1) = T.take (s + 1))
    (hsuf : A.drop (s + 1) = bwt (T.drop (s + 1))) :
    appendixStep A la s =
      ((bwtStep A s).1, appendixStep5 la s (s + (bwtStep A s).2)) := by
  have hW : HasUniqueEndMarker (T.drop (s + 1)) := hT.drop hs
  have hTs : T.drop s = T[s]'(by omega) :: T.drop (s + 1) := List.drop_eq_getElem_cons (by omega)
  have hc_ne : T[s]'(by omega) ≠ ⊥ := hT.ne_bot_of_lt s (by omega)
  have hAs : A[s]?.getD ⊥ = T[s]'(by omega) := by
    have h1 := congrArg (fun l ↦ l[s]?) hpref
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self s),
      List.getElem?_take_of_lt (Nat.lt_succ_self s),
      List.getElem?_eq_getElem (by omega : s < A.length),
      List.getElem?_eq_getElem (by omega : s < T.length)] at h1
    rw [List.getElem?_eq_getElem (by omega : s < A.length), Option.getD_some]
    exact Option.some.inj h1
  set p₀ := (inverseSuffixArray (T.drop (s + 1)))[0]'(by simp; omega)
  have hp : findEndMarker A s = s + 1 + p₀ := findEndMarker_of_drop_bwt hW hsuf
  have ⟨_, hr_bwt, _, _⟩ := bwtStep_correct hT hs hlenA hpref hsuf
  have hdrop_p : A.drop (findEndMarker A s) = (bwt (T.drop (s + 1))).drop p₀ := by
    rw [hp, ← List.drop_drop, hsuf]
  have hrGlob : s + ((A.drop (s + 1)).take (findEndMarker A s - (s + 1))).countP
      (· ≤ A[s]?.getD ⊥) + (A.drop (findEndMarker A s)).countP (· < A[s]?.getD ⊥) =
      s + (bwtStep A s).2 := by
    rw [hsuf, hp, Nat.add_sub_cancel_left, hAs, ← hp, hdrop_p, hr_bwt]
    have hsplit : (inverseSuffixArray (T.drop s))[0]'(by simp; omega) =
        ((bwt (T.drop (s + 1))).take p₀).countP (· ≤ T[s]'(by omega)) +
          ((bwt (T.drop (s + 1))).drop p₀).countP (· < T[s]'(by omega)) := by
      simp only [hTs]
      exact rank_zero_cons_eq_bwt_split_count hW hc_ne
    omega
  refine Prod.ext ?_ ?_
  · rw [bwtStep_fst_eq_shiftLeftLoop, appendixStep_fst_of_findEndMarker rfl, hrGlob]
  · rw [appendixStep_snd_of_findEndMarker rfl, hrGlob]

/-- Descending loop of Appendix A (`main.tex:562`) for `s = k, k - 1, …, 0`. -/
@[expose] def appendixLoop {α : Type*} [LinearOrder α] (A : List (WithBot α)) (la : List ℕ) :
    ℕ → List (WithBot α) × List ℕ
  | 0 => appendixStep A la 0
  | k + 1 =>
    let (A', la') := appendixStep A la (k + 1)
    appendixLoop A' la' k

/-- Full Appendix A algorithm (`main.tex:554-597`): sets `LA[n - 2] = n - 1`, `LA[n - 1] = n - 2`,
runs `s = n - 3, …, 0`, and converts `LA` in place from `ISA` to `LA` via `nsvOverwrite`. -/
@[expose] def bwtLyndonAppendix {α : Type*} [LinearOrder α] (T : List (WithBot α)) :
    List (WithBot α) × List ℕ :=
  if T.length ≤ 1 then (T, List.replicate T.length 1)
  else if T.length = 2 then (T, nsvOverwrite (appendixInitLa 2))
  else
    let (B, isa) := appendixLoop T (appendixInitLa T.length) (T.length - 3)
    (B, nsvOverwrite isa)

private theorem appendixLoop_correct {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) :
    ∀ k (A : List (WithBot α)) (la : List ℕ) (_hk : k + 1 < T.length)
      (_hlenA : A.length = T.length) (hlenL : la.length = T.length),
      A.take (k + 1) = T.take (k + 1) →
      A.drop (k + 1) = bwt (T.drop (k + 1)) →
      (∀ i (hi : i < T.length), k + 1 ≤ i →
        la[i]'(hlenL.symm ▸ hi) =
          (k + 1) + (inverseSuffixArray (T.drop (k + 1)))[i - (k + 1)]'(by simp; omega)) →
      appendixLoop A la k = (bwt T, inverseSuffixArray T)
  | 0, A, la, hk, hlenA, hlenL, hpref, hsuf, hinv => by
    rw [appendixLoop, appendixStep_eq hT hk hlenA hpref hsuf]
    have ⟨_, hr, _, hdropA⟩ := bwtStep_correct hT hk hlenA hpref hsuf
    have ⟨hlenL', hinv'⟩ := appendixStep5_maintains_shifted_isa (rGlob := 0 + (bwtStep A 0).2)
      hk hlenL hinv (by omega)
    refine Prod.ext (by simpa only [List.drop_zero] using hdropA) ?_
    refine List.ext_getElem (by simp [hlenL]) fun i hi₁ hi₂ ↦ ?_
    have hiT : i < T.length := by simpa [hlenL] using hi₁
    simpa only [Nat.zero_add, Nat.sub_zero, List.drop_zero] using hinv' i hiT (Nat.zero_le i)
  | k + 1, A, la, hk, hlenA, hlenL, hpref, hsuf, hinv => by
    rw [appendixLoop, appendixStep_eq hT hk hlenA hpref hsuf]
    have ⟨hlenA', hr, hpref', hsuf'⟩ := bwtStep_correct hT hk hlenA hpref hsuf
    have ⟨hlenL', hinv'⟩ := appendixStep5_maintains_shifted_isa
      (rGlob := k + 1 + (bwtStep A (k + 1)).2) hk hlenL hinv (by omega)
    exact appendixLoop_correct hT k (bwtStep A (k + 1)).1
      (appendixStep5 la (k + 1) (k + 1 + (bwtStep A (k + 1)).2)) (by omega) hlenA' hlenL'
      hpref' hsuf' hinv'

private theorem drop_two_bwt_and_isa {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : IsSentineled T) :
    bwt (T.drop (T.length - 2)) = T.drop (T.length - 2) ∧
      inverseSuffixArray (T.drop (T.length - 2)) = [1, 0] := by
  have h2 := hT.two_le_length
  have hdrop2 : T.drop (T.length - 2) = [T[T.length - 2]'(by omega), ⊥] :=
    hT.toHasUniqueEndMarker.drop_pair h2
  have hne : T[T.length - 2]'(by omega) ≠ ⊥ := hT.ne_bot_of_lt (T.length - 2) (by omega)
  obtain ⟨c, hc⟩ : ∃ c : α, T[T.length - 2]'(by omega) = (c : WithBot α) := by
    cases h : T[T.length - 2]'(by omega) with
    | bot => exact absurd h hne
    | coe c => exact ⟨c, rfl⟩
  rw [hdrop2, hc]
  exact ⟨bwt_pair_bot c, inverseSuffixArray_pair_bot c⟩

/-- `appendixInitLa T.length` has length `T.length` and satisfies the Appendix A shifted-ISA
invariant on the last two positions `n - 2, n - 1` (`main.tex:560-561`). -/
theorem appendixInitLa_inv {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : IsSentineled T) :
    (appendixInitLa T.length).length = T.length ∧
      ∀ i (hi : i < T.length), T.length - 2 ≤ i →
        (appendixInitLa T.length)[i]'(by simp [appendixInitLa, hi]) =
          (T.length - 2) +
            (inverseSuffixArray (T.drop (T.length - 2)))[i - (T.length - 2)]'(by simp; omega) := by
  have h2 := hT.two_le_length
  have hlen : (appendixInitLa T.length).length = T.length := length_appendixInitLa T.length
  have hisa2 : inverseSuffixArray (T.drop (T.length - 2)) = [1, 0] :=
    (drop_two_bwt_and_isa hT).2
  refine ⟨hlen, fun i hi hge ↦ ?_⟩
  rcases show i = T.length - 2 ∨ i = T.length - 1 by omega with rfl | rfl
  · rw [getElem_appendixInitLa_penult h2]
    simp only [hisa2, Nat.sub_self, List.getElem_cons_zero]
    omega
  · rw [getElem_appendixInitLa_last h2]
    have hsub : T.length - 1 - (T.length - 2) = 1 := by omega
    simp only [hisa2, hsub, List.getElem_cons_succ, List.getElem_cons_zero]
    omega

/-- **End-to-end correctness of the Appendix A algorithm (`main.tex:554-597`)**: for any sentineled
string `T ∈ Σ$` over any linearly ordered alphabet `α`, `bwtLyndonAppendix T` computes
`(bwt T, lyndonArray T)`. -/
theorem bwtLyndonAppendix_correct {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : IsSentineled T) :
    bwtLyndonAppendix T = (bwt T, lyndonArray T) := by
  have h2 := hT.two_le_length
  have ⟨hlenInit, hinvInit⟩ := appendixInitLa_inv hT
  have hbwt2 : bwt (T.drop (T.length - 2)) = T.drop (T.length - 2) := (drop_two_bwt_and_isa hT).1
  rw [bwtLyndonAppendix]
  simp only [show ¬ (T.length ≤ 1) by omega, ↓reduceIte]
  by_cases hlen2 : T.length = 2
  · simp only [hlen2, ↓reduceIte]
    have hbwtT : T = bwt T := by
      have hsub : T.length - 2 = 0 := by omega
      rw [hsub, List.drop_zero] at hbwt2
      exact hbwt2.symm
    have hisaT : appendixInitLa 2 = inverseSuffixArray T := by
      refine List.ext_getElem (by simp [appendixInitLa, hlen2]) fun i hi₁ hi₂ ↦ ?_
      have hiT : i < T.length := by simpa [hlen2] using hi₂
      have h := hinvInit i hiT (by omega)
      simp only [hlen2, Nat.sub_self, Nat.zero_add, Nat.sub_zero, List.drop_zero] at h
      exact h
    rw [← hbwtT, hisaT, nsvOverwrite_inverseSuffixArray]
  · simp only [hlen2, ↓reduceIte]
    have hloop : appendixLoop T (appendixInitLa T.length) (T.length - 3) =
        (bwt T, inverseSuffixArray T) := by
      refine appendixLoop_correct hT.toHasUniqueEndMarker (T.length - 3) T
        (appendixInitLa T.length) (by omega) rfl hlenInit rfl ?_ ?_
      · have hidx : T.length - 3 + 1 = T.length - 2 := by omega
        rw [hidx, hbwt2]
      · intro i hi hge
        have hidx : T.length - 3 + 1 = T.length - 2 := by omega
        simp only [hidx]
        exact hinvInit i hi (by omega)
    rw [hloop, nsvOverwrite_inverseSuffixArray]

/-- **Bridge to `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`**: `bwtLyndonAppendix T` computes
`(bwtLast T, lyndonArray T)` for every `T ∈ Σ$`. -/
theorem bwtLyndonAppendix_eq_bwtLast_lyndonArray {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : IsSentineled T) :
    bwtLyndonAppendix T = (bwtLast T, lyndonArray T) := by
  rw [bwtLyndonAppendix_correct hT, bwt_eq_bwtLast hT.toHasUniqueEndMarker]

/-! ## General ordered alphabet constant-space quadratic-time machine (`main.tex:501-515`) -/

/-- Control phase of the constant-extra-space comparison machine executing Appendix A. -/
inductive ConstSpacePhase where
  /-- Initialize `LA[n - 2] := n - 1`, `LA[n - 1] := n - 2`. -/
  | init
  /-- Begin outer iteration `s`: load `c := T[s]`, `r := s`, `i := s + 1`. -/
  | iterStart
  /-- Step 1 & first half of Step 2: scan `i` until `T[i] = ⊥`, counting `T[i] ≤ c`. -/
  | scanBeforeBot
  /-- Second half of Step 2 & Step 3: scan `i` to `n`, counting `T[i] < c`, then `T[p] := c`. -/
  | scanFromBot
  /-- Step 4: shift `T[s + 1 .. r]` left to `T[s .. r - 1]`, then write `T[r] := ⊥`. -/
  | shiftLeft
  /-- Step 5: decrement `LA[i]` when `LA[i] ≤ r`, then set `LA[s] := r`. -/
  | updateLa
  /-- ISA-to-LA NSV scan: scan `j` from `i + 1` until `LA[j] < LA[i]` or `j = n`. -/
  | nsvScan
  /-- Halted state. -/
  | done
  deriving DecidableEq, Repr

/-- Explicit state of the constant-extra-space in-place BWT + Lyndon array machine over an
arbitrary (possibly unbounded) ordered alphabet `α` (`main.tex:501-515`): stores ONLY the input
array `text : Fin n → WithBot α` (overwritten in place with `BWT`), the output array
`la : Fin n → ℕ` (overwritten in place from shifted `ISA` to `LA`), and `O(1)` extra state
(control phase, 5 scalar index registers `s, i, j, p, r : ℕ`, and 1 symbol register `c`). -/
@[ext] structure ConstSpaceState (α : Type*) (n : ℕ) where
  /-- Input text array `T[0 .. n - 1]`, overwritten in place by `BWT(T)`. -/
  text : Fin n → WithBot α
  /-- Output array `LA[0 .. n - 1]`, holding shifted `ISA` and overwritten in place by `LA(T)`. -/
  la : Fin n → ℕ
  /-- Current finite control phase. -/
  phase : ConstSpacePhase
  /-- Outer loop cursor `s`. -/
  s : ℕ
  /-- Primary inner loop cursor `i`. -/
  i : ℕ
  /-- Secondary inner loop cursor `j` (for NSV scan). -/
  j : ℕ
  /-- Position `p` of end marker `⊥`. -/
  p : ℕ
  /-- Global target rank `r`. -/
  r : ℕ
  /-- Saved symbol `c = T[s]`. -/
  c : WithBot α

/-- Functional array update on `Fin n → β` at index `k` (no-op if `k ≥ n`). -/
@[expose] def updateFin {β : Type*} {n : ℕ} (f : Fin n → β) (k : ℕ) (v : β) : Fin n → β :=
  fun x ↦ if x.val = k then v else f x

/-- Read from `Fin n → β` at index `k` with fallback `d`. -/
@[expose] def readFin {β : Type*} {n : ℕ} (f : Fin n → β) (k : ℕ) (d : β) : β :=
  if hk : k < n then f ⟨k, hk⟩ else d

/-- Initial machine state holding text `T` and arbitrary pre-existing buffer `la₀`. -/
@[expose] def ConstSpaceState.initial {α : Type*} (T : List (WithBot α))
    (la₀ : Fin T.length → ℕ) : ConstSpaceState α T.length where
  text := fun idx ↦ T[idx.val]'idx.isLt
  la := la₀
  phase := .init
  s := 0
  i := 0
  j := 0
  p := 0
  r := 0
  c := ⊥

/-- One elementary transition of the constant-extra-space comparison machine (at most one array
read/write and one symbol comparison per step, 1-to-1 with Appendix A `main.tex:554-597`). -/
@[expose] def ConstSpaceState.step {α : Type*} [LinearOrder α] {n : ℕ}
    (st : ConstSpaceState α n) : ConstSpaceState α n :=
  match st.phase with
  | .init =>
    let la₁ := updateFin (updateFin st.la (n - 2) (n - 1)) (n - 1) (n - 2)
    if n ≤ 2 then
      { st with la := la₁, phase := .nsvScan, i := 0, j := 1 }
    else
      { st with la := la₁, phase := .iterStart, s := n - 3 }
  | .iterStart =>
    { st with
      c := readFin st.text st.s ⊥
      r := st.s
      i := st.s + 1
      phase := .scanBeforeBot }
  | .scanBeforeBot =>
    let x := readFin st.text st.i ⊥
    if x = ⊥ then
      { st with p := st.i, phase := .scanFromBot }
    else
      let r' := if x ≤ st.c then st.r + 1 else st.r
      { st with r := r', i := st.i + 1 }
  | .scanFromBot =>
    if st.i < n then
      let x := readFin st.text st.i ⊥
      let r' := if x < st.c then st.r + 1 else st.r
      { st with r := r', i := st.i + 1 }
    else
      { st with
        text := updateFin st.text st.p st.c
        i := st.s
        phase := .shiftLeft }
  | .shiftLeft =>
    if st.i < st.r then
      let nxt := readFin st.text (st.i + 1) ⊥
      { st with text := updateFin st.text st.i nxt, i := st.i + 1 }
    else
      { st with
        text := updateFin st.text st.r ⊥
        i := st.s + 1
        phase := .updateLa }
  | .updateLa =>
    if st.i < n then
      let v := readFin st.la st.i 0
      let la' := if v ≤ st.r then updateFin st.la st.i (v - 1) else st.la
      { st with la := la', i := st.i + 1 }
    else
      let la' := updateFin st.la st.s st.r
      if st.s = 0 then
        { st with la := la', phase := .nsvScan, i := 0, j := 1 }
      else
        { st with la := la', s := st.s - 1, phase := .iterStart }
  | .nsvScan =>
    if st.i < n then
      if st.j < n then
        if readFin st.la st.j 0 < readFin st.la st.i 0 then
          { st with la := updateFin st.la st.i (st.j - st.i), i := st.i + 1, j := st.i + 2 }
        else
          { st with j := st.j + 1 }
      else
        { st with la := updateFin st.la st.i (n - st.i), i := st.i + 1, j := st.i + 2 }
    else
      { st with phase := .done }
  | .done => st

private theorem ofFn_updateFin {β : Type*} {n : ℕ} (f : Fin n → β) (k : ℕ) (v : β) :
    List.ofFn (updateFin f k v) = (List.ofFn f).set k v := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hin : i < n := by simpa using hi₁
  simp only [List.getElem_ofFn, updateFin]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, List.getElem_set_self]
  · simp only [hik, ↓reduceIte, List.getElem_set_of_ne (Ne.symm hik), List.getElem_ofFn]

private theorem readFin_eq_getElem_ofFn {β : Type*} {n : ℕ} (f : Fin n → β) {k : ℕ} (hk : k < n)
    (d : β) : readFin f k d = (List.ofFn f)[k]'(by simpa using hk) := by
  simp [readFin, hk]

private theorem readFin_eq_getElem?_getD {β : Type*} {n : ℕ} (f : Fin n → β) (k : ℕ) (d : β) :
    readFin f k d = (List.ofFn f)[k]?.getD d := by
  by_cases hk : k < n
  · rw [readFin_eq_getElem_ofFn f hk d, List.getElem?_eq_getElem (by simpa using hk),
      Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [readFin, hk]

private theorem iterate_scanBeforeBot {α : Type*} [LinearOrder α] {n : ℕ}
    (st : ConstSpaceState α n) (p : ℕ) (hp : p < n) (hip : st.i ≤ p)
    (hphase : st.phase = .scanBeforeBot)
    (hno : ∀ k (hk : k < n), st.i ≤ k → k < p → (List.ofFn st.text)[k]'(by simpa using hk) ≠ ⊥)
    (hbot : (List.ofFn st.text)[p]'(by simp; omega) = ⊥) :
    (ConstSpaceState.step^[p - st.i + 1] st) =
      { st with
        p := p
        i := p
        r := st.r + (((List.ofFn st.text).drop st.i).take (p - st.i)).countP (· ≤ st.c)
        phase := .scanFromBot } := by
  generalize hd : p - st.i = d
  induction d generalizing st with
  | zero =>
    have hieq : st.i = p := by omega
    subst hieq
    simp only [Nat.zero_add, Function.iterate_one, ConstSpaceState.step, hphase,
      readFin_eq_getElem_ofFn st.text hp ⊥, hbot, ↓reduceIte, List.take_zero, List.countP_nil,
      Nat.add_zero]
  | succ d ih =>
    have hilt : st.i < n := by omega
    have hne : (List.ofFn st.text)[st.i]'(by simp; omega) ≠ ⊥ := hno st.i hilt le_rfl (by omega)
    have hstep : ConstSpaceState.step st =
        { st with
          r := if (List.ofFn st.text)[st.i]'(by simp; omega) ≤ st.c then st.r + 1 else st.r
          i := st.i + 1 } := by
      simp only [ConstSpaceState.step, hphase, readFin_eq_getElem_ofFn st.text hilt ⊥, hne,
        ↓reduceIte]
    rw [Function.iterate_succ_apply, hstep]
    have hih := ih { st with
        r := if (List.ofFn st.text)[st.i]'(by simp; omega) ≤ st.c then st.r + 1 else st.r
        i := st.i + 1 } (by dsimp; omega) hphase
      (fun k hk hk1 hk2 ↦ hno k hk (by dsimp at hk1; omega) hk2) hbot (by dsimp; omega)
    rw [hih]
    have hdrop : ((List.ofFn st.text).drop st.i).take (d + 1) =
        (List.ofFn st.text)[st.i]'(by simp; omega) ::
          ((List.ofFn st.text).drop (st.i + 1)).take d := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.take_succ_cons]
    simp only [hdrop, List.countP_cons, decide_eq_true_eq]
    congr 1
    split_ifs <;> omega

private theorem iterate_scanFromBot {α : Type*} [LinearOrder α] {n : ℕ}
    (st : ConstSpaceState α n) (hi : st.i ≤ n) (hphase : st.phase = .scanFromBot) :
    (ConstSpaceState.step^[n - st.i + 1] st) =
      { st with
        text := updateFin st.text st.p st.c
        i := st.s
        r := st.r + ((List.ofFn st.text).drop st.i).countP (· < st.c)
        phase := .shiftLeft } := by
  generalize hd : n - st.i = d
  induction d generalizing st with
  | zero =>
    have hieq : st.i = n := by omega
    simp only [Nat.zero_add, Function.iterate_one, ConstSpaceState.step, hphase, hieq, lt_irrefl,
      ↓reduceIte, show (List.ofFn st.text).drop n = [] by simp, List.countP_nil, Nat.add_zero]
  | succ d ih =>
    have hilt : st.i < n := by omega
    have hstep : ConstSpaceState.step st =
        { st with
          r := if (List.ofFn st.text)[st.i]'(by simp; omega) < st.c then st.r + 1 else st.r
          i := st.i + 1 } := by
      simp only [ConstSpaceState.step, hphase, hilt, ↓reduceIte,
        readFin_eq_getElem_ofFn st.text hilt ⊥]
    rw [Function.iterate_succ_apply, hstep]
    have hih := ih { st with
        r := if (List.ofFn st.text)[st.i]'(by simp; omega) < st.c then st.r + 1 else st.r
        i := st.i + 1 } (by dsimp; omega) hphase (by dsimp; omega)
    rw [hih]
    have hdrop : (List.ofFn st.text).drop st.i =
        (List.ofFn st.text)[st.i]'(by simp; omega) :: (List.ofFn st.text).drop (st.i + 1) :=
      List.drop_eq_getElem_cons (by simp; omega)
    simp only [hdrop, List.countP_cons, decide_eq_true_eq]
    congr 1
    split_ifs <;> omega

private theorem iterate_shiftLeft {α : Type*} [LinearOrder α] {n : ℕ}
    (st : ConstSpaceState α n) (hir : st.i ≤ st.r) (hphase : st.phase = .shiftLeft) :
    ∃ st', ConstSpaceState.step^[st.r - st.i + 1] st = st' ∧
      List.ofFn st'.text = shiftLeftLoop (List.ofFn st.text) st.i st.r ∧
      st'.la = st.la ∧ st'.s = st.s ∧ st'.r = st.r ∧ st'.i = st.s + 1 ∧
      st'.phase = .updateLa := by
  generalize hd : st.r - st.i = d
  induction d generalizing st with
  | zero =>
    have hieq : st.i = st.r := by omega
    refine ⟨ConstSpaceState.step st, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ConstSpaceState.step, hphase, hieq, lt_irrefl, ↓reduceIte, ofFn_updateFin]
      rw [shiftLeftLoop_of_ge _ le_rfl]
    · simp [ConstSpaceState.step, hphase, hieq]
    · simp [ConstSpaceState.step, hphase, hieq]
    · simp [ConstSpaceState.step, hphase, hieq]
    · simp [ConstSpaceState.step, hphase, hieq]
    · simp [ConstSpaceState.step, hphase, hieq]
  | succ d ih =>
    have hilt : st.i < st.r := by omega
    have hstep : ConstSpaceState.step st =
        { st with
          text := updateFin st.text st.i ((List.ofFn st.text)[st.i + 1]?.getD ⊥)
          i := st.i + 1 } := by
      simp only [ConstSpaceState.step, hphase, hilt, ↓reduceIte, readFin_eq_getElem?_getD]
    obtain ⟨st', hrun, htxt, hla, hs, hr, hi', hph⟩ := ih
      { st with
        text := updateFin st.text st.i ((List.ofFn st.text)[st.i + 1]?.getD ⊥)
        i := st.i + 1 } (by dsimp; omega) hphase (by dsimp; omega)
    refine ⟨st', ?_, ?_, hla, hs, hr, hi', hph⟩
    · rw [Function.iterate_succ_apply, hstep]
      exact hrun
    · rw [htxt, ofFn_updateFin, shiftLeftLoop_of_lt _ hilt]

private theorem iterate_updateLa {α : Type*} [LinearOrder α] {n : ℕ}
    (st : ConstSpaceState α n) (hsi : st.s + 1 ≤ st.i) (hi : st.i ≤ n)
    (hphase : st.phase = .updateLa) :
    ∃ st', ConstSpaceState.step^[n - st.i + 1] st = st' ∧
      st'.text = st.text ∧
      (∀ k (hk : k < n),
        st'.la ⟨k, hk⟩ =
          if k = st.s then st.r
          else if st.i ≤ k then
            if st.la ⟨k, hk⟩ ≤ st.r then st.la ⟨k, hk⟩ - 1 else st.la ⟨k, hk⟩
          else st.la ⟨k, hk⟩) ∧
      (st.s = 0 → st'.phase = .nsvScan ∧ st'.i = 0 ∧ st'.j = 1) ∧
      (0 < st.s → st'.phase = .iterStart ∧ st'.s = st.s - 1) := by
  generalize hd : n - st.i = d
  induction d generalizing st with
  | zero =>
    have hieq : st.i = n := by omega
    refine ⟨ConstSpaceState.step st, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [ConstSpaceState.step, hphase, hieq, lt_irrefl, ↓reduceIte]
      split_ifs <;> rfl
    · intro k hk
      have hnle : ¬ (n ≤ k) := by omega
      by_cases h0 : st.s = 0 <;> by_cases hks : k = st.s <;>
        simp [ConstSpaceState.step, hphase, hieq, hnle, h0, hks, updateFin]
    · intro hs0
      simp [ConstSpaceState.step, hphase, hieq, hs0]
    · intro hspos
      have hsne : st.s ≠ 0 := by omega
      simp [ConstSpaceState.step, hphase, hieq, hsne]
  | succ d ih =>
    have hilt : st.i < n := by omega
    let v := st.la ⟨st.i, hilt⟩
    let la₁ := if v ≤ st.r then updateFin st.la st.i (v - 1) else st.la
    have hstep : ConstSpaceState.step st = { st with la := la₁, i := st.i + 1 } := by
      simp only [ConstSpaceState.step, hphase, hilt, ↓reduceIte, readFin, ↓reduceDIte, v, la₁]
    obtain ⟨st', hrun, htxt, hla, h0, hpos⟩ := ih { st with la := la₁, i := st.i + 1 }
      (by dsimp; omega) (by dsimp; omega) hphase (by dsimp; omega)
    refine ⟨st', ?_, htxt, ?_, h0, hpos⟩
    · rw [Function.iterate_succ_apply, hstep]
      exact hrun
    · intro k hk
      rw [hla k hk]
      by_cases hks : k = st.s
      · simp only [hks, ↓reduceIte]
      · by_cases hki : k = st.i
        · subst hki
          have hge1 : ¬ (st.i + 1 ≤ st.i) := by omega
          simp only [hks, hge1, le_refl, ↓reduceIte, la₁, v]
          split_ifs with hvr
          · simp [updateFin]
          · rfl
        · by_cases hgt : st.i + 1 ≤ k
          · have hge : st.i ≤ k := by omega
            have hla1 : la₁ ⟨k, hk⟩ = st.la ⟨k, hk⟩ := by
              simp only [la₁]
              split_ifs
              · simp [updateFin, hki]
              · rfl
            simp only [hks, hgt, hge, ↓reduceIte, hla1]
          · have hnge : ¬ (st.i ≤ k) := by omega
            have hla1 : la₁ ⟨k, hk⟩ = st.la ⟨k, hk⟩ := by
              simp only [la₁]
              split_ifs
              · simp [updateFin, hki]
              · rfl
            simp only [hks, hgt, hnge, ↓reduceIte, hla1]

private theorem iterate_nsvScan_inner {α : Type*} [LinearOrder α] {n : ℕ}
    (st : ConstSpaceState α n) (hi : st.i < n) (hj : st.j ≤ n) (hphase : st.phase = .nsvScan) :
    ConstSpaceState.step^[nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j - st.j + 1] st =
      { st with
        la := updateFin st.la st.i (nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j - st.i)
        i := st.i + 1
        j := st.i + 2 } := by
  generalize hd : n - st.j = d
  induction d generalizing st with
  | zero =>
    have hjeq : st.j = n := by omega
    have ht : nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j = n := by
      rw [nsvScan_of_ge (by simp [hjeq]), List.length_ofFn]
    rw [ht]
    simp only [hjeq, Nat.sub_self, Nat.zero_add, Function.iterate_one,
      ConstSpaceState.step, hphase, hi, lt_irrefl, ↓reduceIte]
  | succ d ih =>
    have hjlt : st.j < n := by omega
    by_cases hcmp : st.la ⟨st.j, hjlt⟩ < st.la ⟨st.i, hi⟩
    · have ht : nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j = st.j :=
        nsvScan_of_lt_of_lt (by simpa using hjlt) (by simpa using hcmp)
      simp only [ht, Nat.sub_self, Nat.zero_add, Function.iterate_one, ConstSpaceState.step,
        hphase, hi, hjlt, readFin, ↓reduceDIte, hcmp, ↓reduceIte]
    · have ht : nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j =
          nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) (st.j + 1) :=
        nsvScan_of_lt_of_le (by simpa using hjlt) (by simpa using not_lt.mp hcmp)
      have hle_t : st.j + 1 ≤ nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) (st.j + 1) :=
        le_nsvScan (List.ofFn st.la) _ (st.j + 1) (by simp; omega)
      have hsub : nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j - st.j + 1 =
          (nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) (st.j + 1) - (st.j + 1) + 1) + 1 := by
        rw [ht]; omega
      have hstep : ConstSpaceState.step st = { st with j := st.j + 1 } := by
        simp only [ConstSpaceState.step, hphase, hi, hjlt, readFin, ↓reduceDIte, hcmp, ↓reduceIte]
      rw [hsub, Function.iterate_succ_apply, hstep]
      simpa only [ht] using ih { st with j := st.j + 1 } hi (by dsimp; omega) hphase
        (by dsimp; omega)

private theorem iterate_nsvScan_all {α : Type*} [LinearOrder α] {n : ℕ} :
    ∀ k (st : ConstSpaceState α n), st.i + k = n → st.j = st.i + 1 → st.phase = .nsvScan →
      ∃ t st', t ≤ k * (n + 1) + 1 ∧
        ConstSpaceState.step^[t] st = st' ∧
        st'.phase = .done ∧
        st'.text = st.text ∧
        List.ofFn st'.la = nsvOverwriteLoop (List.ofFn st.la) st.i
  | 0, st, hk, _, hphase => by
    have hin : st.i = n := by omega
    refine ⟨1, ConstSpaceState.step st, by omega, rfl, ?_, ?_, ?_⟩
    · simp [ConstSpaceState.step, hphase, hin]
    · simp [ConstSpaceState.step, hphase, hin]
    · simp only [ConstSpaceState.step, hphase, hin, lt_irrefl, ↓reduceIte]
      rw [nsvOverwriteLoop_of_ge (by simp)]
  | k + 1, st, hk, hj, hphase => by
    have hi : st.i < n := by omega
    have hinner := iterate_nsvScan_inner st hi (by omega) hphase
    set target := nsvScan (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j
    have ht_le : target ≤ n := by
      simpa using nsvScan_le_length (List.ofFn st.la) (st.la ⟨st.i, hi⟩) st.j
    have ht_nsv : target = nsv (List.ofFn st.la) st.i := by
      rw [nsv_eq_nsvScan (by simpa using hi)]
      simp only [target, hj, List.getElem_ofFn]
    set st₁ : ConstSpaceState α n :=
      { st with la := updateFin st.la st.i (target - st.i), i := st.i + 1, j := st.i + 2 }
    obtain ⟨t₂, st', ht₂, hrun₂, hdone, htxt, hla⟩ :=
      iterate_nsvScan_all k st₁ (by simp [st₁]; omega) (by simp [st₁]) hphase
    refine ⟨(target - st.j + 1) + t₂, st', ?_, ?_, hdone, htxt, ?_⟩
    · have : target - st.j + 1 ≤ n + 1 := by omega
      nlinarith
    · rw [Nat.add_comm, Function.iterate_add_apply, hinner]
      exact hrun₂
    · rw [hla]
      simp only [st₁, ofFn_updateFin, ht_nsv]
      conv_rhs => rw [nsvOverwriteLoop_of_lt (by simpa using hi)]

private theorem iterate_outer_one {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) (st : ConstSpaceState α T.length)
    (hs : st.s + 1 < T.length) (hphase : st.phase = .iterStart)
    (hsuf : (List.ofFn st.text).drop (st.s + 1) = bwt (T.drop (st.s + 1))) :
    ∃ t st', t ≤ 3 * T.length + 3 ∧
      ConstSpaceState.step^[t] st = st' ∧
      List.ofFn st'.text = (appendixStep (List.ofFn st.text) (List.ofFn st.la) st.s).1 ∧
      List.ofFn st'.la = (appendixStep (List.ofFn st.text) (List.ofFn st.la) st.s).2 ∧
      (st.s = 0 → st'.phase = .nsvScan ∧ st'.i = 0 ∧ st'.j = 1) ∧
      (0 < st.s → st'.phase = .iterStart ∧ st'.s = st.s - 1) := by
  let A := List.ofFn st.text
  let la := List.ofFn st.la
  have hW : HasUniqueEndMarker (T.drop (st.s + 1)) := hT.drop hs
  set p₀ := (inverseSuffixArray (T.drop (st.s + 1)))[0]'(by simp; omega)
  have hp₀_lt : p₀ < (T.drop (st.s + 1)).length :=
    getElem_inverseSuffixArray_lt (T.drop (st.s + 1)) (by simp; omega)
  have hp_eq : findEndMarker A st.s = st.s + 1 + p₀ := findEndMarker_of_drop_bwt hW hsuf
  set p := findEndMarker A st.s
  have hp_lt : p < T.length := by
    simp only [List.length_drop] at hp₀_lt
    omega
  -- Phase 1: iterStart (1 step)
  set st₁ := ConstSpaceState.step st
  have hst₁ : st₁ =
      { st with
        c := A[st.s]?.getD ⊥
        r := st.s
        i := st.s + 1
        phase := .scanBeforeBot } := by
    simp only [st₁, ConstSpaceState.step, hphase, readFin_eq_getElem?_getD, A]
  -- Phase 2: scanBeforeBot (p - (s + 1) + 1 steps)
  have hno : ∀ k (hk : k < T.length), st.s + 1 ≤ k → k < p →
      A[k]'(by simpa [A] using hk) ≠ ⊥ := by
    intro k hk hk1 hk2 hbot
    have hidx : k - (st.s + 1) < (bwt (T.drop (st.s + 1))).length := by
      rw [length_bwt, List.length_drop]; omega
    have hget : (bwt (T.drop (st.s + 1)))[k - (st.s + 1)]'hidx = ⊥ := by
      have h1 := congrArg (fun l ↦ l[k - (st.s + 1)]?) hsuf
      rw [List.getElem?_drop,
        List.getElem?_eq_getElem (by simp [A]; omega : st.s + 1 + (k - (st.s + 1)) < A.length),
        List.getElem?_eq_getElem hidx] at h1
      have hadd : st.s + 1 + (k - (st.s + 1)) = k := by omega
      simp only [hadd, hbot] at h1
      exact (Option.some.inj h1).symm
    have heq := (getElem_bwt_eq_bot_iff hW hidx).mp hget
    omega
  have hbot : A[p]'(by simp [A]; omega) = ⊥ := by
    have hidx : p₀ < (bwt (T.drop (st.s + 1))).length := by rwa [length_bwt]
    have h1 := congrArg (fun l ↦ l[p₀]?) hsuf
    rw [List.getElem?_drop,
      List.getElem?_eq_getElem (by simp [A]; omega : st.s + 1 + p₀ < A.length),
      List.getElem?_eq_getElem hidx, (getElem_bwt_eq_bot_iff hW hidx).mpr rfl] at h1
    have hadd : p = st.s + 1 + p₀ := hp_eq
    simp only [hadd]
    exact Option.some.inj h1
  have hrun₂ := iterate_scanBeforeBot st₁ p hp_lt (by rw [hst₁]; dsimp; omega) (by rw [hst₁])
    (by rw [hst₁]; exact hno) (by rw [hst₁]; exact hbot)
  set st₂ := ConstSpaceState.step^[p - (st.s + 1) + 1] st₁
  have hst₂ : st₂ =
      { st with
        p := p
        i := p
        c := A[st.s]?.getD ⊥
        r := st.s + ((A.drop (st.s + 1)).take (p - (st.s + 1))).countP (· ≤ A[st.s]?.getD ⊥)
        phase := .scanFromBot } := by
    simpa only [st₂, hst₁] using hrun₂
  -- Phase 3: scanFromBot (n - p + 1 steps)
  have hrun₃ := iterate_scanFromBot st₂ (by rw [hst₂]; dsimp; omega) (by rw [hst₂])
  set st₃ := ConstSpaceState.step^[T.length - p + 1] st₂
  set rGlob := st.s + ((A.drop (st.s + 1)).take (p - (st.s + 1))).countP (· ≤ A[st.s]?.getD ⊥) +
    (A.drop p).countP (· < A[st.s]?.getD ⊥)
  have hst₃ : st₃ =
      { st with
        text := updateFin st.text p (A[st.s]?.getD ⊥)
        p := p
        i := st.s
        c := A[st.s]?.getD ⊥
        r := rGlob
        phase := .shiftLeft } := by
    simpa only [st₃, hst₂, rGlob] using hrun₃
  have hrGlob_lt : rGlob < T.length := by
    have hle1 : ((A.drop (st.s + 1)).take (p - (st.s + 1))).countP (· ≤ A[st.s]?.getD ⊥) ≤
        p - (st.s + 1) :=
      le_trans List.countP_le_length (List.length_take_le _ _)
    have hle2 : (A.drop p).countP (· < A[st.s]?.getD ⊥) ≤ T.length - p := by
      have := List.countP_le_length (l := A.drop p) (p := fun x ↦ decide (x < A[st.s]?.getD ⊥))
      simp only [List.length_drop, List.length_ofFn, A] at this
      exact this
    omega
  -- Phase 4: shiftLeft (rGlob - s + 1 steps)
  obtain ⟨st₄, hrun₄, htxt₄, hla₄, hs₄, hr₄, hi₄, hph₄⟩ :=
    iterate_shiftLeft st₃ (by rw [hst₃]; dsimp; omega) (by rw [hst₃])
  -- Phase 5: updateLa (n - (s + 1) + 1 steps)
  obtain ⟨st₅, hrun₅, htxt₅, hla₅, h0₅, hpos₅⟩ :=
    iterate_updateLa st₄ (by rw [hi₄, hs₄]) (by rw [hi₄, hst₃]; dsimp; omega) hph₄
  have htot : ConstSpaceState.step^[1 + (p - (st.s + 1) + 1) + (T.length - p + 1) +
      (rGlob - st.s + 1) + (T.length - (st.s + 1) + 1)] st = st₅ := by
    have iter_add : ∀ a b (x : ConstSpaceState α T.length),
        ConstSpaceState.step^[a + b] x = ConstSpaceState.step^[b] (ConstSpaceState.step^[a] x) :=
      fun a b x ↦ by rw [Nat.add_comm, Function.iterate_add_apply]
    have h4 : ConstSpaceState.step^[rGlob - st.s + 1] st₃ = st₄ := by
      simpa only [hst₃] using hrun₄
    have h5 : ConstSpaceState.step^[T.length - (st.s + 1) + 1] st₄ = st₅ := by
      simpa only [hi₄, hst₃] using hrun₅
    rw [iter_add _ (T.length - (st.s + 1) + 1), iter_add _ (rGlob - st.s + 1),
      iter_add _ (T.length - p + 1), iter_add 1 (p - (st.s + 1) + 1), Function.iterate_one]
    change ConstSpaceState.step^[T.length - (st.s + 1) + 1]
      (ConstSpaceState.step^[rGlob - st.s + 1] st₃) = st₅
    rw [h4, h5]
  refine ⟨1 + (p - (st.s + 1) + 1) + (T.length - p + 1) + (rGlob - st.s + 1) +
      (T.length - (st.s + 1) + 1),
    st₅, by omega, htot, ?_, ?_, ?_, ?_⟩
  · rw [htxt₅, htxt₄, hst₃, ofFn_updateFin]
    rfl
  · refine List.ext_getElem (by simp [appendixStep, appendixStep5]) fun k hk₁ hk₂ ↦ ?_
    have hkn : k < T.length := by simpa using hk₁
    rw [List.getElem_ofFn, hla₅ k hkn]
    simp only [appendixStep, getElem_appendixStep5 la st.s rGlob (by simpa [la] using hkn),
      hi₄, hs₄, hr₄, hla₄, hst₃, la, List.getElem_ofFn, rGlob, p, A]
  · intro hs0
    exact h0₅ (by rw [hs₄, hst₃]; exact hs0)
  · intro hspos
    simpa only [hs₄, hst₃] using hpos₅ (by rw [hs₄, hst₃]; exact hspos)

private theorem iterate_outer_all {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) :
    ∀ k (st : ConstSpaceState α T.length), st.s = k → k + 1 < T.length →
      st.phase = .iterStart →
      (List.ofFn st.text).take (k + 1) = T.take (k + 1) →
      (List.ofFn st.text).drop (k + 1) = bwt (T.drop (k + 1)) →
      ∃ t st', t ≤ (k + 1) * (3 * T.length + 3) ∧
        ConstSpaceState.step^[t] st = st' ∧
        st'.phase = .nsvScan ∧ st'.i = 0 ∧ st'.j = 1 ∧
        (List.ofFn st'.text, List.ofFn st'.la) =
          appendixLoop (List.ofFn st.text) (List.ofFn st.la) k
  | 0, st, hs0, hk, hph, _, hsuf => by
    obtain ⟨t, st', ht, hrun, htxt, hla, h0, _⟩ :=
      iterate_outer_one hT st (by omega) hph (hs0.symm ▸ hsuf)
    obtain ⟨hph', hi', hj'⟩ := h0 hs0
    refine ⟨t, st', by omega, hrun, hph', hi', hj', ?_⟩
    rw [appendixLoop]
    exact Prod.ext (hs0 ▸ htxt) (hs0 ▸ hla)
  | k + 1, st, hsk, hk, hph, hpref, hsuf => by
    obtain ⟨t₁, st₁, ht₁, hrun₁, htxt₁, hla₁, _, hpos⟩ :=
      iterate_outer_one hT st (by omega) hph (hsk.symm ▸ hsuf)
    obtain ⟨hph₁, hs₁⟩ := hpos (by omega)
    have hstep_eq := appendixStep_eq hT (la := List.ofFn st.la) hk (List.length_ofFn) hpref hsuf
    have ⟨_, _, hpref₁, hsuf₁⟩ := bwtStep_correct hT hk (List.length_ofFn) hpref hsuf
    have htxt₁' : List.ofFn st₁.text = (bwtStep (List.ofFn st.text) (k + 1)).1 := by
      rw [htxt₁, hsk, hstep_eq]
    obtain ⟨t₂, st₂, ht₂, hrun₂, hph₂, hi₂, hj₂, hres₂⟩ :=
      iterate_outer_all hT k st₁ (by omega) (by omega) hph₁ (htxt₁' ▸ hpref₁) (htxt₁' ▸ hsuf₁)
    refine ⟨t₁ + t₂, st₂, ?_, ?_, hph₂, hi₂, hj₂, ?_⟩
    · nlinarith
    · rw [Nat.add_comm, Function.iterate_add_apply, hrun₁]
      exact hrun₂
    · rw [appendixLoop, hres₂, htxt₁, hla₁, hsk]

/-- **Quadratic-time, constant-extra-space theorem over an unbounded ordered alphabet
(`main.tex:501-515`)**: for any linearly ordered alphabet `α` (possibly infinite/unbounded), any
sentineled string `T ∈ Σ$`, and any initial contents `la₀` of the output buffer, the
constant-extra-space machine (`ConstSpaceState`, using only `T`, `LA`, and 6 scalar registers)
halts in `t ≤ 5 * T.length ^ 2` elementary steps with `T` overwritten in place by `bwt T`
(`= bwtLast T`) and `LA` holding `lyndonArray T`. -/
theorem constSpaceMachine_correct_and_quadratic {α : Type*} [LinearOrder α]
    {T : List (WithBot α)} (hT : IsSentineled T) (la₀ : Fin T.length → ℕ) :
    ∃ t ≤ 5 * T.length ^ 2,
      let final := ConstSpaceState.step^[t] (ConstSpaceState.initial T la₀)
      final.phase = .done ∧
        List.ofFn final.text = bwt T ∧
        List.ofFn final.text = bwtLast T ∧
        List.ofFn final.la = lyndonArray T := by
  have h2 := hT.two_le_length
  set st₀ := ConstSpaceState.initial T la₀
  have htxt₀ : List.ofFn st₀.text = T := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [st₀, ConstSpaceState.initial]
  have ⟨hbwt2, hisa2⟩ := drop_two_bwt_and_isa hT
  have hinit_la : ∀ i (hi : i < T.length), T.length - 2 ≤ i →
      (ConstSpaceState.step st₀).la ⟨i, hi⟩ =
        (T.length - 2) +
          (inverseSuffixArray (T.drop (T.length - 2)))[i - (T.length - 2)]'(by simp; omega) := by
    intro i hi hge
    simp only [ConstSpaceState.step, st₀, ConstSpaceState.initial]
    split_ifs <;>
    · rcases show i = T.length - 2 ∨ i = T.length - 1 by omega with rfl | rfl
      · simp only [updateFin, show ¬ (T.length - 2 = T.length - 1) by omega, ↓reduceIte,
          hisa2, Nat.sub_self, List.getElem_cons_zero]
        omega
      · simp only [updateFin, ↓reduceIte, hisa2,
          show T.length - 1 - (T.length - 2) = 1 by omega, List.getElem_cons_succ,
          List.getElem_cons_zero]
        omega
  by_cases hlen2 : T.length = 2
  · set st₁ := ConstSpaceState.step st₀
    have hst₁_ph : st₁.phase = .nsvScan := by
      simp [st₁, ConstSpaceState.step, st₀, ConstSpaceState.initial, hlen2]
    have hst₁_i : st₁.i = 0 := by
      simp [st₁, ConstSpaceState.step, st₀, ConstSpaceState.initial, hlen2]
    have hst₁_j : st₁.j = 1 := by
      simp [st₁, ConstSpaceState.step, st₀, ConstSpaceState.initial, hlen2]
    have hst₁_txt : List.ofFn st₁.text = T := by
      have : st₁.text = st₀.text := by
        simp [st₁, ConstSpaceState.step, st₀, ConstSpaceState.initial, hlen2]
      rw [this, htxt₀]
    have hst₁_la : List.ofFn st₁.la = inverseSuffixArray T := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      have hiT : i < T.length := by simpa using hi₁
      rw [List.getElem_ofFn]
      have h := hinit_la i hiT (by omega)
      simp only [hlen2, Nat.sub_self, Nat.zero_add, Nat.sub_zero, List.drop_zero] at h
      exact h
    obtain ⟨t₂, st', ht₂, hrun₂, hdone, htxt', hla'⟩ :=
      iterate_nsvScan_all T.length st₁ (by omega) (by omega) hst₁_ph
    have htot : ConstSpaceState.step^[1 + t₂] st₀ = st' := by
      rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
      exact hrun₂
    refine ⟨1 + t₂, by nlinarith, ?_⟩
    simp only [htot, hdone, true_and]
    have hbwtT : T = bwt T := by
      have hsub : T.length - 2 = 0 := by omega
      rw [hsub, List.drop_zero] at hbwt2
      exact hbwt2.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [htxt', hst₁_txt, ← hbwtT]
    · rw [htxt', hst₁_txt, ← bwt_eq_bwtLast hT.toHasUniqueEndMarker, ← hbwtT]
    · rw [hla', hst₁_i, hst₁_la]
      exact nsvOverwrite_inverseSuffixArray T
  · set st₁ := ConstSpaceState.step st₀
    have h3 : 3 ≤ T.length := by omega
    have hst₁_ph : st₁.phase = .iterStart := by
      simp [st₁, ConstSpaceState.step, st₀, ConstSpaceState.initial, show ¬ (T.length ≤ 2) by omega]
    have hst₁_s : st₁.s = T.length - 3 := by
      simp [st₁, ConstSpaceState.step, st₀, ConstSpaceState.initial, show ¬ (T.length ≤ 2) by omega]
    have hst₁_txt : List.ofFn st₁.text = T := by
      have : st₁.text = st₀.text := by
        simp [st₁, ConstSpaceState.step, st₀, ConstSpaceState.initial,
          show ¬ (T.length ≤ 2) by omega]
      rw [this, htxt₀]
    obtain ⟨t₁, st₂, ht₁, hrun₁, hph₂, hi₂, hj₂, hres₂⟩ :=
      iterate_outer_all hT.toHasUniqueEndMarker (T.length - 3) st₁ hst₁_s (by omega) hst₁_ph
        (by rw [hst₁_txt])
        (by
          rw [hst₁_txt]
          have hidx : T.length - 3 + 1 = T.length - 2 := by omega
          rw [hidx, hbwt2])
    have hres₂' : (List.ofFn st₂.text, List.ofFn st₂.la) = (bwt T, inverseSuffixArray T) := by
      rw [hres₂, hst₁_txt]
      refine appendixLoop_correct hT.toHasUniqueEndMarker (T.length - 3) T (List.ofFn st₁.la)
        (by omega) rfl List.length_ofFn rfl
        (by
          have hidx : T.length - 3 + 1 = T.length - 2 := by omega
          rw [hidx, hbwt2])
        (fun i hi hge ↦ by
          have hidx : T.length - 3 + 1 = T.length - 2 := by omega
          simp only [List.getElem_ofFn, hidx]
          exact hinit_la i hi (by omega))
    obtain ⟨t₂, st', ht₂, hrun₂, hdone, htxt', hla'⟩ :=
      iterate_nsvScan_all T.length st₂ (by omega) (by omega) hph₂
    have htot : ConstSpaceState.step^[1 + t₁ + t₂] st₀ = st' := by
      rw [Nat.add_comm (1 + t₁) t₂, Function.iterate_add_apply,
        Nat.add_comm 1 t₁, Function.iterate_add_apply, Function.iterate_one, hrun₁]
      exact hrun₂
    have htime : 1 + t₁ + t₂ ≤ 5 * T.length ^ 2 := by
      have hmul : (T.length - 3 + 1) * (3 * T.length + 3) + T.length * (T.length + 1) + 2 ≤
          5 * T.length ^ 2 := by
        have hsub : T.length - 3 + 1 = T.length - 2 := by omega
        rw [hsub]
        zify [h2]
        nlinarith
      omega
    refine ⟨1 + t₁ + t₂, htime, ?_⟩
    simp only [htot, hdone, true_and]
    have htxt₂ : List.ofFn st₂.text = bwt T := congrArg Prod.fst hres₂'
    have hla₂ : List.ofFn st₂.la = inverseSuffixArray T := congrArg Prod.snd hres₂'
    refine ⟨?_, ?_, ?_⟩
    · rw [htxt', htxt₂]
    · rw [htxt', htxt₂, bwt_eq_bwtLast hT.toHasUniqueEndMarker]
    · rw [hla', hi₂, hla₂]
      exact nsvOverwrite_inverseSuffixArray T

/-! ## Concrete verification of Figures 1--3 (`T = BANANA$`) and non-vacuity witnesses -/

/-- The running example `T = BANANA$` (`A = 0`, `B = 1`, `N = 2`, `$ = ⊥`) from Figures 1--3
(`main.tex:176-196`, `321-367`, `423-464`). -/
@[expose] def bananaText : List (WithBot ℕ) :=
  withSentinel [1, 0, 2, 0, 2, 0]

/-- **Figure 1 verification (`fig:matrix`, `main.tex:176-196`)**: verifies all columns (`SA`, `ISA`,
`BWT`, and `LA`) of Figure 1 for `T = BANANA$`, together with the outputs of `inPlaceBwt`,
`bwtLyndonLocal`, and `bwtLyndonAppendix`. -/
theorem figure1_banana_values :
    IsSentineled bananaText ∧
      suffixArray bananaText = [6, 5, 3, 1, 0, 4, 2] ∧
      inverseSuffixArray bananaText = [4, 3, 6, 2, 5, 1, 0] ∧
      bwt bananaText =
        [WithBot.some 0, WithBot.some 2, WithBot.some 2, WithBot.some 1, ⊥,
          WithBot.some 0, WithBot.some 0] ∧
      lyndonArray bananaText = [1, 2, 1, 2, 1, 1, 1] ∧
      bwtLyndonLocal bananaText = (bwt bananaText, lyndonArray bananaText) ∧
      bwtLyndonAppendix bananaText = (bwt bananaText, lyndonArray bananaText) := by
  have hT : IsSentineled bananaText := isSentineled_withSentinel (by decide)
  have hsa : suffixArray bananaText = [6, 5, 3, 1, 0, 4, 2] := by
    symm
    rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
    decide
  have hisa : inverseSuffixArray bananaText = [4, 3, 6, 2, 5, 1, 0] := by
    rw [inverseSuffixArray_eq_of_suffixArray hsa]
    rfl
  have hbwt : bwt bananaText =
      [WithBot.some 0, WithBot.some 2, WithBot.some 2, WithBot.some 1, ⊥,
        WithBot.some 0, WithBot.some 0] := by
    rw [bwt_eq_of_suffixArray hsa]
    rfl
  have hla : lyndonArray bananaText = [1, 2, 1, 2, 1, 1, 1] := by
    decide
  exact ⟨hT, hsa, hisa, hbwt, hla, bwtLyndonLocal_correct hT, bwtLyndonAppendix_correct hT⟩

/-- **Figures 2 and 3 verification (`fig:bwtinplace`, `fig:bwtisa`, `main.tex:321-367`,
`423-464`)**: verifies the `s = 0` transition on `T = BANANA$`, where `p = 4`, `r = 4`, the
partial BWT updates from `ANN$AA` to `ANNB$AA`, and the partial ISA updates from `[3, 5, 2, 4, 1,
0]` to `[4, 3, 6, 2, 5, 1, 0]`. -/
theorem figure2_and_figure3_banana_step0 :
    let A : List (WithBot ℕ) := bananaText.take 1 ++ bwt (bananaText.drop 1)
    let isa : List ℕ := 0 :: inverseSuffixArray (bananaText.drop 1)
    findEndMarker A 0 = 4 ∧
      (bwtStep A 0).2 = 4 ∧
      bwtIsaLocalStep A isa 0 = (bwt bananaText, inverseSuffixArray bananaText) := by
  intro A isa
  have hT : IsSentineled bananaText := isSentineled_withSentinel (by decide)
  have hsa1 : suffixArray (bananaText.drop 1) = [5, 4, 2, 0, 3, 1] := by
    symm
    rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
    decide
  have hbwt1 : bwt (bananaText.drop 1) =
      [WithBot.some 0, WithBot.some 2, WithBot.some 2, ⊥, WithBot.some 0, WithBot.some 0] := by
    rw [bwt_eq_of_suffixArray hsa1]
    rfl
  have hisa1 : inverseSuffixArray (bananaText.drop 1) = [3, 5, 2, 4, 1, 0] := by
    rw [inverseSuffixArray_eq_of_suffixArray hsa1]
    rfl
  have hA : A = [WithBot.some 1, WithBot.some 0, WithBot.some 2, WithBot.some 2, ⊥,
      WithBot.some 0, WithBot.some 0] := by
    change bananaText.take 1 ++ bwt (bananaText.drop 1) = _
    rw [hbwt1]
    rfl
  have htake : A.take 1 = bananaText.take 1 := by rw [hA]; rfl
  have hdrop : A.drop 1 = bwt (bananaText.drop 1) := by rw [hA, hbwt1]; rfl
  have hstep := bwtStep_correct hT.toHasUniqueEndMarker (s := 0) (by decide)
    (by rw [hA]; rfl) htake hdrop
  have hisa_step := lemma_step5_maintains_isa (T := bananaText) (isa := isa) (s := 0) (by decide)
    (by change (0 :: inverseSuffixArray (bananaText.drop 1)).length = _; rw [hisa1]; rfl)
    rfl hstep.2.1
  have hp4 : findEndMarker A 0 = 4 := by
    rw [hA]
    rfl
  have hr4 : (bwtStep A 0).2 = 4 := by
    rw [hstep.2.1]
    simp only [List.drop_zero, figure1_banana_values.2.2.1]
    rfl
  refine ⟨hp4, hr4, Prod.ext ?_ ?_⟩
  · simpa only [bwtIsaLocalStep, List.drop_zero] using hstep.2.2.2
  · simpa only [bwtIsaLocalStep, List.drop_zero] using hisa_step.2

end Papers.arxiv_2512_20869
