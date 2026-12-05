module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.Algo312
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strip-Based `213`-PPM Streaming Algorithm: Definition, Invariant, and State Bound

This internal helper module defines the 4-part streaming algorithm `alg213` for `213-PPM_n` from
Section 5.2 (`sec:ppm:algo-213`, `main.tex:876-916`) of Benjamin Aram Berendsohn, *Permutation
patterns in streams* (`arXiv:2507.11291`), proves its prefix invariant (`alg213_inv_full`), and
establishes its state-space cardinality bound (`card_state213_le`).

## Main definitions

* `stripSize`, `numStrips`, `stripOf`: strip partition of size $\lfloor\sqrt{n}\rfloor+1$.
* `State213`, `alg213`: explicit 4-part streaming algorithm for `213-PPM_n`.
* `InStripI`, `initPart3`, `initPart4`: Part (3) and Part (4) per-strip summaries.

## Main results

* `alg213_inv_full`: exact characterization of the state of `alg213 n` after reading a full
  permutation stream `τ` of length `n`.
* `card_state213_le`: state-space bound $|Q| \le 2^{29 \lfloor\sqrt{n}\rfloor \lceil\log_2 n\rceil}$
  for every $n \ge 2$.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming

/-! ### Strip parameters and slicing helpers -/

/-- Strip size `s = ⌊√n⌋ + 1` so `s ≥ 1` and `n < s * s`. -/
def stripSize (n : ℕ) : ℕ := Nat.sqrt n + 1

/-- Number of strips `m = ⌈n / s⌉`, satisfying `m ≤ s` and `n ≤ m * s`. -/
def numStrips (n : ℕ) : ℕ := (n + stripSize n - 1) / stripSize n

/-- Strip size is strictly positive. -/
theorem stripSize_pos (n : ℕ) : 0 < stripSize n := Nat.succ_pos _

/-- `n < (stripSize n) ^ 2`. -/
theorem lt_stripSize_sq (n : ℕ) : n < stripSize n * stripSize n :=
  Nat.lt_succ_sqrt n

/-- The number of strips is at most `stripSize n`. -/
theorem numStrips_le_stripSize (n : ℕ) : numStrips n ≤ stripSize n := by
  have hs := stripSize_pos n
  have hlt := lt_stripSize_sq n
  have hsub : n + stripSize n - 1 ≤ n + stripSize n := Nat.sub_le _ _
  dsimp only [numStrips]
  have h1 : n + stripSize n - 1 < (stripSize n + 1) * stripSize n := by nlinarith
  have hdiv : (n + stripSize n - 1) / stripSize n < stripSize n + 1 :=
    (Nat.div_lt_iff_lt_mul hs).mpr h1
  omega

/-- All `n` indices are covered by `numStrips n` strips of size `stripSize n`. -/
theorem le_numStrips_mul_stripSize (n : ℕ) : n ≤ numStrips n * stripSize n := by
  have hs := stripSize_pos n
  dsimp only [numStrips]
  have hdiv := Nat.div_add_mod (n + stripSize n - 1) (stripSize n)
  have hmod : (n + stripSize n - 1) % stripSize n < stripSize n := Nat.mod_lt _ hs
  have hmul : stripSize n * ((n + stripSize n - 1) / stripSize n) =
      (n + stripSize n - 1) / stripSize n * stripSize n := mul_comm _ _
  omega

/-- The `i`-th strip of `τ` (indices `[i * s, min ((i + 1) * s) τ.length)`). -/
def stripOf {n : ℕ} (τ : List (Fin n)) (i : ℕ) : List (Fin n) :=
  (τ.drop (i * stripSize n)).take (stripSize n)

/-- Every strip has length at most `stripSize n`. -/
theorem stripOf_length_le {n : ℕ} (τ : List (Fin n)) (i : ℕ) :
    (stripOf τ i).length ≤ stripSize n := by
  simp [stripOf]

/-- Indexing into `stripOf τ i` agrees with indexing into `τ` at `i * stripSize n + k`. -/
theorem stripOf_getElem {n : ℕ} (τ : List (Fin n)) (i k : ℕ)
    (hk : k < (stripOf τ i).length) :
    (stripOf τ i)[k]'hk = τ[i * stripSize n + k]'(by
      simp only [stripOf, List.length_take, List.length_drop] at hk; omega) := by
  simp [stripOf]

/-- Length of `stripOf τ i` equals `min (stripSize n) (τ.length - i * stripSize n)`. -/
theorem stripOf_length {n : ℕ} (τ : List (Fin n)) (i : ℕ) :
    (stripOf τ i).length = min (stripSize n) (τ.length - i * stripSize n) := by
  simp [stripOf]

/-- Membership in `stripOf τ i` via stream indices. -/
theorem mem_stripOf_iff {n : ℕ} {τ : List (Fin n)} {i : ℕ} {x : Fin n} :
    x ∈ stripOf τ i ↔ ∃ (k : ℕ) (_ : k < stripSize n) (hlt : i * stripSize n + k < τ.length),
      τ[i * stripSize n + k]'hlt = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hx
    have hlt : k < stripSize n ∧ i * stripSize n + k < τ.length := by
      simp only [stripOf, List.length_take, List.length_drop] at hk; omega
    exact ⟨k, hlt.1, hlt.2, (stripOf_getElem τ i k hk).symm.trans hkeq⟩
  · rintro ⟨k, hk, hlt, heq⟩
    have hlen : k < (stripOf τ i).length := by
      simp only [stripOf, List.length_take, List.length_drop]; omega
    rw [← heq, ← stripOf_getElem τ i k hlen]
    exact List.getElem_mem hlen

/-- `stripOf τ i` is a `Nodup` list whenever `τ` is `Nodup`. -/
theorem stripOf_nodup {n : ℕ} {τ : List (Fin n)} (hnd : τ.Nodup) (i : ℕ) :
    (stripOf τ i).Nodup :=
  (hnd.drop).take

/-- Membership in `stripOf τ i` implies membership in `τ.drop (i * stripSize n)`. -/
theorem mem_drop_of_mem_stripOf {n : ℕ} {τ : List (Fin n)} {i : ℕ} {x : Fin n}
    (hx : x ∈ stripOf τ i) : x ∈ τ.drop (i * stripSize n) :=
  List.mem_of_mem_take hx

/-- Pattern `213` occurring inside a strip `stripOf τ j` also occurs in `τ`. -/
private theorem containsPattern_pat213_of_stripOf {n : ℕ} {τ : List (Fin n)} {j : ℕ}
    (h : ContainsPattern pat213 (stripOf τ j)) : ContainsPattern pat213 τ := by
  rw [containsPattern_pat213_iff] at h ⊢
  rcases h with ⟨a, b, c, hab, hbc, hba, hac⟩
  have hlt : ∀ p : Fin (stripOf τ j).length, j * stripSize n + p.val < τ.length := fun p ↦ by
    have := p.isLt; simp only [stripOf, List.length_take, List.length_drop] at this; omega
  refine ⟨⟨j * stripSize n + a.val, hlt a⟩, ⟨j * stripSize n + b.val, hlt b⟩,
    ⟨j * stripSize n + c.val, hlt c⟩,
    Fin.mk_lt_mk.mpr (by have : a.val < b.val := hab; omega),
    Fin.mk_lt_mk.mpr (by have : b.val < c.val := hbc; omega), ?_, ?_⟩
  · change τ[j * stripSize n + b.val]'(hlt b) < τ[j * stripSize n + a.val]'(hlt a)
    rw [← stripOf_getElem τ j a.val a.isLt, ← stripOf_getElem τ j b.val b.isLt]
    exact hba
  · change τ[j * stripSize n + a.val]'(hlt a) < τ[j * stripSize n + c.val]'(hlt c)
    rw [← stripOf_getElem τ j a.val a.isLt, ← stripOf_getElem τ j c.val c.isLt]
    exact hac

/-! ### State and transition definition for `alg213` -/

/-- State of the 4-part streaming algorithm for `213`-$\mathrm{PPM}_n$ (`main.tex:885-911`). -/
structure State213 (n : ℕ) where
  /-- Number of stream elements processed so far (`≤ n`). -/
  pos : Fin (n + 1)
  /-- Acceptance flag for Parts (1) and (2). -/
  accepted : Bool
  /-- Part (2) threshold `L`: minimum first coordinate of a decreasing pair in finished strips. -/
  L : Option (Fin n)
  /-- Buffer storing the currently active strip. -/
  buf : Fin (stripSize n) → Option (Fin n)
  /-- Part (3) per-strip triple `(ℓ_j, h_j, k_j)`. -/
  p3 : Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1))
  /-- Part (4) per-strip triple `(ℓ'_j, h'_j, k'_j)`. -/
  p4 : Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1))
  deriving DecidableEq

/-- Equivalence between `State213 n` and its underlying product of finite types. -/
def state213Equiv (n : ℕ) :
    State213 n ≃
      Fin (n + 1) × Bool × Option (Fin n) × (Fin (stripSize n) → Option (Fin n)) ×
        (Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1))) ×
        (Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1))) where
  toFun s := (s.pos, s.accepted, s.L, s.buf, s.p3, s.p4)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `State213 n`. -/
noncomputable instance instFintypeState213 (n : ℕ) : Fintype (State213 n) :=
  Fintype.ofEquiv _ (state213Equiv n).symm

/-- Extract the nonempty prefix of `buf` of length `len ≤ stripSize n`. -/
private def bufToList {n : ℕ} (buf : Fin (stripSize n) → Option (Fin n)) (len : ℕ) :
    List (Fin n) :=
  ((List.finRange (stripSize n)).take len).filterMap buf

/-- Computable Boolean check for `213`-containment in a strip. -/
private def has213Bool {n : ℕ} (xs : List (Fin n)) : Bool :=
  decide (∃ i j m : Fin xs.length, i < j ∧ j < m ∧ xs[j] < xs[i] ∧ xs[i] < xs[m])

private theorem has213Bool_eq_true_iff {n : ℕ} (xs : List (Fin n)) :
    has213Bool xs = true ↔ ContainsPattern pat213 xs := by
  rw [has213Bool, decide_eq_true_eq, containsPattern_pat213_iff]

/-- Part (2) summary of a completed strip `S`: minimum `p` with a decreasing pair `(p, q)` in `S`.
-/
private def part2Min {n : ℕ} (S : List (Fin n)) : Option (Fin n) :=
  let cands : Finset (Fin n) := Finset.univ.filter fun p ↦
    ∃ i j : Fin S.length, i < j ∧ S[i] = p ∧ S[j] < p
  if h : cands.Nonempty then some (cands.min' h) else none

/-- Merge two optional lower bounds `L` by taking the smaller value. -/
private def minOpt {n : ℕ} : Option (Fin n) → Option (Fin n) → Option (Fin n)
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

/-- The predicate `(i, j) ∈ I_S` (`main.tex:897`) for a completed strip `S`: `i < j`, `S[i] < S[j]`,
and some `z : Fin n` with `S[i] < z < S[j]` does not appear in `S`. -/
def InStripI {n : ℕ} (S : List (Fin n)) (i j : Fin S.length) : Prop :=
  i < j ∧ S[i] < S[j] ∧ ∃ z : Fin n, S[i] < z ∧ z < S[j] ∧ z ∉ S

/-- Unfolding lemma for `InStripI`. -/
theorem inStripI_iff {n : ℕ} {S : List (Fin n)} {i j : Fin S.length} :
    InStripI S i j ↔ i < j ∧ S[i] < S[j] ∧ ∃ z : Fin n, S[i] < z ∧ z < S[j] ∧ z ∉ S :=
  Iff.rfl

private instance {n : ℕ} (S : List (Fin n)) (i j : Fin S.length) : Decidable (InStripI S i j) := by
  unfold InStripI; infer_instance

/-- Initialize Part (3) entry `(ℓ, h, k)` from completed strip `S` (`main.tex:902-903`). -/
def initPart3 {n : ℕ} (S : List (Fin n)) : Option (Fin n × Fin n × Fin (n + 1)) :=
  let lows : Finset (Fin n) := Finset.univ.filter fun y ↦
    ∃ i j : Fin S.length, InStripI S i j ∧ S[i] = y
  let highs : Finset (Fin n) := Finset.univ.filter fun y ↦
    ∃ i j : Fin S.length, InStripI S i j ∧ S[j] = y
  if h : lows.Nonempty ∧ highs.Nonempty then
    let ℓ := lows.min' h.1
    let hi := highs.max' h.2
    let cnt := (S.filter fun y ↦ decide (ℓ < y ∧ y < hi)).length
    some (ℓ, hi, ⟨min cnt n, by omega⟩)
  else none

/-- Initialize Part (4) entry `(ℓ', h', k')` from completed strip `S` (`main.tex:907-908`). -/
def initPart4 {n : ℕ} (S : List (Fin n)) : Option (Fin n × Fin n × Fin (n + 1)) :=
  if hne : 0 < S.length then
    let vals : Finset (Fin n) := S.toFinset
    have hvals : vals.Nonempty := ⟨S[0]'hne, List.mem_toFinset.mpr (List.getElem_mem hne)⟩
    let ℓ := vals.min' hvals
    let idxMin := S.idxOf ℓ
    let rightVals := (S.drop (idxMin + 1)).filter fun y ↦ decide (ℓ < y)
    let hi := rightVals.foldl max ℓ
    let cnt := rightVals.length
    some (ℓ, hi, ⟨min cnt n, by omega⟩)
  else none

private def stepPart3 {n : ℕ} (v : Fin n) :
    Option (Fin n × Fin n × Fin (n + 1)) → Option (Fin n × Fin n × Fin (n + 1))
  | none => none
  | some (ℓ, hi, k) =>
    if ℓ < v ∧ v < hi then some (ℓ, hi, ⟨min (k.val + 1) n, by omega⟩)
    else some (ℓ, hi, k)

private def stepPart4 {n : ℕ} (v : Fin n) :
    Option (Fin n × Fin n × Fin (n + 1)) → Option (Fin n × Fin n × Fin (n + 1))
  | none => none
  | some (ℓ, hi, k) =>
    if ℓ < v then some (ℓ, max hi v, ⟨min (k.val + 1) n, by omega⟩)
    else some (ℓ, hi, k)

/-- Explicit 4-part streaming algorithm for `213`-$\mathrm{PPM}_n$ (`main.tex:885-911`). -/
def alg213 (n : ℕ) : Algorithm (State213 n) (Fin n) Bool where
  init :=
    { pos := 0
      accepted := false
      L := none
      buf := fun _ ↦ none
      p3 := fun _ ↦ none
      p4 := fun _ ↦ none }
  update st v :=
    if hpos : st.pos.val < n then
      let s := stripSize n
      let curStrip := st.pos.val / s
      let off := st.pos.val % s
      let acc2 : Bool :=
        match st.L with
        | none => false
        | some l => decide (l < v)
      let p3' : Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1)) := fun j ↦
        if j.val < curStrip then stepPart3 v (st.p3 j) else st.p3 j
      let p4' : Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1)) := fun j ↦
        if j.val < curStrip then stepPart4 v (st.p4 j) else st.p4 j
      let buf' : Fin s → Option (Fin n) := fun j ↦
        if j.val = off then some v else st.buf j
      let nextPos : Fin (n + 1) := ⟨st.pos.val + 1, by omega⟩
      if st.pos.val + 1 = n ∨ (st.pos.val + 1) % s = 0 then
        let S := bufToList buf' (off + 1)
        let acc1 := has213Bool S
        let L' := minOpt st.L (part2Min S)
        let p3'' : Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1)) := fun j ↦
          if j.val = curStrip then initPart3 S else p3' j
        let p4'' : Fin (numStrips n) → Option (Fin n × Fin n × Fin (n + 1)) := fun j ↦
          if j.val = curStrip then initPart4 S else p4' j
        { pos := nextPos
          accepted := st.accepted || acc2 || acc1
          L := L'
          buf := fun _ ↦ none
          p3 := p3''
          p4 := p4'' }
      else
        { pos := nextPos
          accepted := st.accepted || acc2
          L := st.L
          buf := buf'
          p3 := p3'
          p4 := p4' }
    else st
  output st :=
    st.accepted ||
      decide (∃ j : Fin (numStrips n),
        (∃ ℓ hi k, st.p3 j = some (ℓ, hi, k) ∧ k.val + 1 < hi.val - ℓ.val) ∨
        (∃ ℓ hi k, st.p4 j = some (ℓ, hi, k) ∧ k.val < hi.val - ℓ.val))

/-- Characterization of when `(alg213 n).run τ = true`. -/
theorem alg213_run_eq_true_iff {n : ℕ} (τ : List (Fin n)) :
    (alg213 n).run τ = true ↔
      ((alg213 n).state τ).accepted = true ∨
      ∃ j : Fin (numStrips n),
        (∃ ℓ hi k, ((alg213 n).state τ).p3 j = some (ℓ, hi, k) ∧ k.val + 1 < hi.val - ℓ.val) ∨
        (∃ ℓ hi k, ((alg213 n).state τ).p4 j = some (ℓ, hi, k) ∧ k.val < hi.val - ℓ.val) := by
  change (((alg213 n).state τ).accepted ||
    decide (∃ j : Fin (numStrips n),
      (∃ ℓ hi k, ((alg213 n).state τ).p3 j = some (ℓ, hi, k) ∧ k.val + 1 < hi.val - ℓ.val) ∨
      (∃ ℓ hi k, ((alg213 n).state τ).p4 j = some (ℓ, hi, k) ∧ k.val < hi.val - ℓ.val))) = true ↔
    _
  rw [Bool.or_eq_true, decide_eq_true_eq]

/-! ### Specification lemmas for `initPart3`, `initPart4`, and list slices -/

/-- `initPart3 S` is nonempty whenever `InStripI S i j` holds for some pair `(i, j)`. -/
theorem initPart3_ne_none {n : ℕ} {S : List (Fin n)} {i j : Fin S.length} (hI : InStripI S i j) :
    initPart3 S ≠ none := by
  simp only [initPart3]
  have h1 : (Finset.univ.filter fun y ↦
      ∃ a b : Fin S.length, InStripI S a b ∧ S[a] = y).Nonempty :=
    ⟨S[i], Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hI, rfl⟩⟩
  have h2 : (Finset.univ.filter fun y ↦
      ∃ a b : Fin S.length, InStripI S a b ∧ S[b] = y).Nonempty :=
    ⟨S[j], Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hI, rfl⟩⟩
  simp only [h1, h2, and_self, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]

/-- `initPart4 S` is nonempty whenever `0 < S.length`. -/
theorem initPart4_ne_none {n : ℕ} {S : List (Fin n)} (hpos : 0 < S.length) :
    initPart4 S ≠ none := by
  dsimp only [initPart4]; simp [hpos]

/-- Fields and minimality properties of `initPart4 S = some (ℓ, hi, k)`. -/
theorem initPart4_mem {n : ℕ} {S : List (Fin n)} {ℓ hi : Fin n} {k : Fin (n + 1)}
    (h : initPart4 S = some (ℓ, hi, k)) :
    ℓ ∈ S ∧ (∀ y ∈ S, ℓ ≤ y) ∧ S.idxOf ℓ < S.length := by
  dsimp only [initPart4] at h
  by_cases hne : 0 < S.length
  · simp only [hne, ↓reduceDIte] at h
    injection h with hEq
    have hℓ : (S.toFinset.min' ⟨S[0]'hne, List.mem_toFinset.mpr (List.getElem_mem hne)⟩) = ℓ :=
      congrArg Prod.fst hEq
    have hmem : ℓ ∈ S := by
      rw [← hℓ]
      exact List.mem_toFinset.mp (Finset.min'_mem _ _)
    refine ⟨hmem, fun y hy ↦ ?_, List.idxOf_lt_length_of_mem hmem⟩
    rw [← hℓ]
    exact Finset.min'_le _ _ (List.mem_toFinset.mpr hy)
  · simp only [hne, ↓reduceDIte] at h; cases h

/-- Fields and extremal properties of `initPart3 S = some (ℓ, hi, k)`. -/
theorem initPart3_eq_fields {n : ℕ} {S : List (Fin n)} {ℓ hi : Fin n} {k : Fin (n + 1)}
    (h : initPart3 S = some (ℓ, hi, k)) :
    k.val = min ((S.filter fun y ↦ decide (ℓ < y ∧ y < hi)).length) n ∧
    (∃ i₁ i₂ : Fin S.length, InStripI S i₁ i₂ ∧ S[i₁] = ℓ) ∧
    (∀ i₁ i₂ : Fin S.length, InStripI S i₁ i₂ → ℓ ≤ S[i₁]) ∧
    (∃ i₁ i₂ : Fin S.length, InStripI S i₁ i₂ ∧ S[i₂] = hi) ∧
    (∀ i₁ i₂ : Fin S.length, InStripI S i₁ i₂ → S[i₂] ≤ hi) := by
  dsimp only [initPart3] at h
  by_cases hne :
      (Finset.univ.filter fun y ↦ ∃ i j : Fin S.length, InStripI S i j ∧ S[i] = y).Nonempty ∧
      (Finset.univ.filter fun y ↦ ∃ i j : Fin S.length, InStripI S i j ∧ S[j] = y).Nonempty
  · simp only [hne] at h
    injection h with hEq
    have hℓ : ((Finset.univ.filter fun y ↦ ∃ i j : Fin S.length, InStripI S i j ∧ S[i] = y).min'
        hne.1) = ℓ := congrArg Prod.fst hEq
    have hrest := congrArg Prod.snd hEq
    have hhi : ((Finset.univ.filter fun y ↦ ∃ i j : Fin S.length, InStripI S i j ∧ S[j] = y).max'
        hne.2) = hi := congrArg Prod.fst hrest
    have hk := congrArg (fun p ↦ p.2.val) hrest
    dsimp only at hk
    refine ⟨by rw [← hk, hℓ, hhi], ?_, ?_, ?_, ?_⟩
    · have hm := Finset.min'_mem _ hne.1
      rw [hℓ] at hm
      exact (Finset.mem_filter.mp hm).2
    · intro i₁ i₂ hI
      rw [← hℓ]
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, i₂, hI, rfl⟩)
    · have hm := Finset.max'_mem _ hne.2
      rw [hhi] at hm
      exact (Finset.mem_filter.mp hm).2
    · intro i₁ i₂ hI
      rw [← hhi]
      exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, i₂, hI, rfl⟩)
  · simp only [hne, ↓reduceDIte] at h; cases h

private theorem initPart4_eq_fields {n : ℕ} {S : List (Fin n)} {ℓ hi : Fin n} {k : Fin (n + 1)}
    (h : initPart4 S = some (ℓ, hi, k)) :
    let rightVals := (S.drop (S.idxOf ℓ + 1)).filter fun y ↦ decide (ℓ < y)
    hi = rightVals.foldl max ℓ ∧ k.val = min rightVals.length n := by
  dsimp only [initPart4] at h
  by_cases hne : 0 < S.length
  · simp only [hne, ↓reduceDIte] at h
    injection h with hEq
    have hℓ : (S.toFinset.min' ⟨S[0]'hne, List.mem_toFinset.mpr (List.getElem_mem hne)⟩) = ℓ :=
      congrArg Prod.fst hEq
    have hrest := congrArg Prod.snd hEq
    have hhi : (((S.drop (S.idxOf _ + 1)).filter fun y ↦ decide (_ < y)).foldl max _) = hi :=
      congrArg Prod.fst hrest
    have hk := congrArg (fun p ↦ p.2.val) hrest
    dsimp only at hk
    refine ⟨by rw [← hhi, hℓ], by rw [← hk, hℓ]⟩
  · simp only [hne, ↓reduceDIte] at h; cases h

private theorem length_filter_take_drop_le {α : Type*} (p : α → Bool) (L : List α) (a b : ℕ) :
    (((L.drop a).take b).filter p).length ≤ L.length := by
  have h1 := List.length_filter_le p ((L.drop a).take b)
  simp only [List.length_take, List.length_drop] at h1
  omega

private theorem length_filter_append_singleton {α : Type*} (p : α → Bool) (xs : List α) (v : α) :
    ((xs ++ [v]).filter p).length = (xs.filter p).length + if p v then 1 else 0 := by
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil, List.length_append]
  cases p v <;> simp

private theorem foldl_max_filter_append_singleton {α : Type*} [LinearOrder α]
    (p : α → Bool) (xs : List α) (v a : α) :
    ((xs ++ [v]).filter p).foldl max a =
      if p v then max ((xs.filter p).foldl max a) v else (xs.filter p).foldl max a := by
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  cases p v <;> simp

private theorem drop_take_succ {α : Type*} (τ : List α) {a t : ℕ} (hat : a ≤ t)
    (ht : t < τ.length) :
    (τ.drop a).take (t + 1 - a) = (τ.drop a).take (t - a) ++ [τ[t]'ht] := by
  have hsub : t + 1 - a = (t - a) + 1 := by omega
  rw [hsub, List.take_succ_eq_append_getElem (by simp; omega)]
  simp only [List.getElem_drop]
  have hEq : a + (t - a) = t := Nat.add_sub_cancel' hat
  simp only [hEq]

private theorem list_drop_take_drop {α : Type*} (L : List α) (a len d : ℕ) :
    ((L.drop a).take len).drop d = (L.drop (a + d)).take (len - d) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_take]; omega
  · intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_take]
    congr 1; omega

private theorem part2Min_spec_some {n : ℕ} {S : List (Fin n)} {p : Fin n}
    (h : part2Min S = some p) :
    ∃ i₁ i₂ : Fin S.length, i₁ < i₂ ∧ S[i₁] = p ∧ S[i₂] < p := by
  dsimp only [part2Min] at h
  by_cases hne : (Finset.univ.filter fun p ↦
      ∃ i j : Fin S.length, i < j ∧ S[i] = p ∧ S[j] < p).Nonempty
  · simp only [hne, ↓reduceDIte] at h
    injection h with hp
    subst hp
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · simp only [hne, ↓reduceDIte] at h; cases h

private theorem part2Min_spec_le {n : ℕ} {S : List (Fin n)}
    {i₁ i₂ : Fin S.length} (hlt : i₁ < i₂) (hdec : S[i₂] < S[i₁]) :
    ∃ p : Fin n, part2Min S = some p ∧ p ≤ S[i₁] := by
  dsimp only [part2Min]
  have hmem : S[i₁] ∈ Finset.univ.filter fun p ↦
      ∃ a b : Fin S.length, a < b ∧ S[a] = p ∧ S[b] < p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₁, i₂, hlt, rfl, hdec⟩
  have hne : (Finset.univ.filter fun p ↦
      ∃ a b : Fin S.length, a < b ∧ S[a] = p ∧ S[b] < p).Nonempty := ⟨S[i₁], hmem⟩
  simp only [hne, ↓reduceDIte]
  exact ⟨_, rfl, Finset.min'_le _ _ hmem⟩

private theorem minOpt_eq_some {n : ℕ} {a b : Option (Fin n)} {l : Fin n}
    (h : minOpt a b = some l) : a = some l ∨ b = some l := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [minOpt] at h
  · cases h
  · exact Or.inr h
  · exact Or.inl h
  · injection h with hxy
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle] at hxy; exact Or.inl (congrArg some hxy)
    · rw [min_eq_right hle] at hxy; exact Or.inr (congrArg some hxy)

private theorem minOpt_le_left {n : ℕ} {a b : Option (Fin n)} {x : Fin n}
    (ha : a = some x) : ∃ l : Fin n, minOpt a b = some l ∧ l ≤ x := by
  subst ha
  cases b with
  | none => exact ⟨x, rfl, le_rfl⟩
  | some y => exact ⟨min x y, rfl, min_le_left x y⟩

private theorem minOpt_le_right {n : ℕ} {a b : Option (Fin n)} {y : Fin n}
    (hb : b = some y) : ∃ l : Fin n, minOpt a b = some l ∧ l ≤ y := by
  subst hb
  cases a with
  | none => exact ⟨y, rfl, le_rfl⟩
  | some x => exact ⟨min x y, rfl, min_le_right x y⟩

private theorem containsPattern_pat213_of_strip {n : ℕ} {τ : List (Fin n)} {sIdx : ℕ}
    (h : ContainsPattern pat213 (stripOf τ sIdx)) : ContainsPattern pat213 τ := by
  rw [containsPattern_pat213_iff] at h ⊢
  rcases h with ⟨i, j, k, hij, hjk, hji, hik⟩
  have hlt_i : sIdx * stripSize n + i.val < τ.length := by
    have := i.isLt; simp only [stripOf, List.length_take, List.length_drop] at this; omega
  have hlt_j : sIdx * stripSize n + j.val < τ.length := by
    have := j.isLt; simp only [stripOf, List.length_take, List.length_drop] at this; omega
  have hlt_k : sIdx * stripSize n + k.val < τ.length := by
    have := k.isLt; simp only [stripOf, List.length_take, List.length_drop] at this; omega
  refine ⟨⟨sIdx * stripSize n + i.val, hlt_i⟩, ⟨sIdx * stripSize n + j.val, hlt_j⟩,
    ⟨sIdx * stripSize n + k.val, hlt_k⟩,
    Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega),
    Fin.mk_lt_mk.mpr (by have : j.val < k.val := hjk; omega), ?_, ?_⟩
  · simpa only [Fin.getElem_fin, ← stripOf_getElem τ sIdx i.val i.isLt,
      ← stripOf_getElem τ sIdx j.val j.isLt] using hji
  · simpa only [Fin.getElem_fin, ← stripOf_getElem τ sIdx i.val i.isLt,
      ← stripOf_getElem τ sIdx k.val k.isLt] using hik

/-! ### Prefix invariant for `alg213` -/

private def completedStrips (n t : ℕ) : ℕ :=
  if t = n then numStrips n else t / stripSize n

private theorem completedStrips_zero (n : ℕ) : completedStrips n 0 = 0 := by
  dsimp only [completedStrips, numStrips]
  split_ifs with h
  · subst h; simp [stripSize]
  · simp

private theorem completedStrips_succ_of_not_finish {n t : ℕ} (ht : t < n)
    (hnot : ¬ (t + 1 = n ∨ (t + 1) % stripSize n = 0)) :
    completedStrips n t = t / stripSize n ∧
    completedStrips n (t + 1) = t / stripSize n ∧
    (t + 1) / stripSize n = t / stripSize n ∧
    (t + 1) % stripSize n = t % stripSize n + 1 := by
  have hs := stripSize_pos n
  have hne_n : t + 1 ≠ n := fun h ↦ hnot (Or.inl h)
  have hmod_ne : (t + 1) % stripSize n ≠ 0 := fun h ↦ hnot (Or.inr h)
  have hdiv : stripSize n * (t / stripSize n) + t % stripSize n = t := Nat.div_add_mod t _
  have hmod_lt : t % stripSize n < stripSize n := Nat.mod_lt t hs
  have hoff_lt : t % stripSize n + 1 < stripSize n := by
    rcases eq_or_lt_of_le (show t % stripSize n + 1 ≤ stripSize n by omega) with heq | hlt
    · exfalso
      have h1 : (t + 1) % stripSize n = (t % stripSize n + 1) % stripSize n := by
        have ht1 : t + 1 = stripSize n * (t / stripSize n) + (t % stripSize n + 1) := by omega
        rw [ht1, Nat.mul_add_mod]
      rw [heq, Nat.mod_self] at h1
      exact hmod_ne h1
    · exact hlt
  have hq : (t + 1) / stripSize n = t / stripSize n := by
    have : t + 1 = stripSize n * (t / stripSize n) + (t % stripSize n + 1) := by omega
    rw [this, Nat.mul_add_div hs, Nat.div_eq_of_lt hoff_lt, add_zero]
  have hr : (t + 1) % stripSize n = t % stripSize n + 1 := by
    have : t + 1 = stripSize n * (t / stripSize n) + (t % stripSize n + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
  refine ⟨?_, ?_, hq, hr⟩
  · dsimp only [completedStrips]; simp [show t ≠ n by omega]
  · dsimp only [completedStrips]; simp [hne_n, hq]

private theorem completedStrips_succ_of_finish {n t : ℕ} (ht : t < n)
    (hfinish : t + 1 = n ∨ (t + 1) % stripSize n = 0) :
    completedStrips n t = t / stripSize n ∧
    completedStrips n (t + 1) = t / stripSize n + 1 := by
  have hs := stripSize_pos n
  constructor
  · dsimp only [completedStrips]; simp [show t ≠ n by omega]
  · dsimp only [completedStrips]
    rcases hfinish with hlast | hmod
    · simp only [hlast, ↓reduceIte, numStrips]
      have : n + stripSize n - 1 = t + stripSize n := by omega
      rw [this, Nat.add_div_right t hs]
    · by_cases hlast : t + 1 = n
      · simp only [hlast, ↓reduceIte, numStrips]
        have : n + stripSize n - 1 = t + stripSize n := by omega
        rw [this, Nat.add_div_right t hs]
      · simp only [hlast, ↓reduceIte]
        set q := (t + 1) / stripSize n
        have hdiv : stripSize n * q = t + 1 := by
          have := Nat.div_add_mod (t + 1) (stripSize n)
          rw [hmod, add_zero] at this
          exact this
        have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by
          rw [hq0, mul_zero] at hdiv; omega
        have ht_eq : t = stripSize n * (q - 1) + (stripSize n - 1) := by
          have h1 : stripSize n * (q - 1) + stripSize n = stripSize n * q := by
            rw [← mul_add_one, Nat.sub_add_cancel hq_pos]
          omega
        have ht_div : t / stripSize n = q - 1 := by
          rw [ht_eq, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), add_zero]
        omega

private def Inv213 {n : ℕ} (τ : List (Fin n)) (hτ : τ.length = n) (t : ℕ) (ht : t ≤ n)
    (st : State213 n) : Prop :=
  st.pos.val = t ∧
  (∀ j : Fin (stripSize n),
    st.buf j =
      if h : t < n ∧ j.val < t % stripSize n then
        some (τ[(t / stripSize n) * stripSize n + j.val]'(by
          have := Nat.div_add_mod t (stripSize n)
          have hmul : (t / stripSize n) * stripSize n = stripSize n * (t / stripSize n) :=
            mul_comm _ _
          omega))
      else none) ∧
  (∀ l : Fin n, st.L = some l →
    ∃ j < completedStrips n t, ∃ i₁ i₂ : Fin (stripOf τ j).length,
      i₁ < i₂ ∧ (stripOf τ j)[i₁] = l ∧ (stripOf τ j)[i₂] < l) ∧
  (∀ j < completedStrips n t, ∀ i₁ i₂ : Fin (stripOf τ j).length,
    i₁ < i₂ → (stripOf τ j)[i₂] < (stripOf τ j)[i₁] →
    ∃ l : Fin n, st.L = some l ∧ l ≤ (stripOf τ j)[i₁]) ∧
  (st.accepted = true → ContainsPattern pat213 τ) ∧
  (∀ j < completedStrips n t, ContainsPattern pat213 (stripOf τ j) → st.accepted = true) ∧
  (∀ j < completedStrips n t, ∀ i₁ i₂ : Fin (stripOf τ j).length,
    i₁ < i₂ → (stripOf τ j)[i₂] < (stripOf τ j)[i₁] →
    ∀ idx : ℕ, (hidx : idx < t) → (j + 1) * stripSize n ≤ idx →
    (stripOf τ j)[i₁] < τ[idx]'(by omega) → st.accepted = true) ∧
  (∀ j : Fin (numStrips n),
    if j.val < completedStrips n t then
      match initPart3 (stripOf τ j.val) with
      | none => st.p3 j = none
      | some (ℓ, hi, _) =>
        st.p3 j = some (ℓ, hi, ⟨((τ.drop (j.val * stripSize n)).take
          (t - j.val * stripSize n) |>.filter fun y ↦ decide (ℓ < y ∧ y < hi)).length, by
            have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y ∧ y < hi))
              τ (j.val * stripSize n) (t - j.val * stripSize n)
            omega⟩)
    else st.p3 j = none) ∧
  (∀ j : Fin (numStrips n),
    if j.val < completedStrips n t then
      match initPart4 (stripOf τ j.val) with
      | none => st.p4 j = none
      | some (ℓ, _, _) =>
        let idxℓ := j.val * stripSize n + (stripOf τ j.val).idxOf ℓ
        let after := (τ.drop (idxℓ + 1)).take (t - (idxℓ + 1)) |>.filter fun y ↦ decide (ℓ < y)
        st.p4 j = some (ℓ, after.foldl max ℓ, ⟨after.length, by
          dsimp only [after]
          have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y))
            τ (idxℓ + 1) (t - (idxℓ + 1))
          omega⟩)
    else st.p4 j = none)

private theorem bufToList_eq_stripOf {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n)
    {t : ℕ} (ht : t < n)
    (hfinish : t + 1 = n ∨ (t + 1) % stripSize n = 0)
    (buf : Fin (stripSize n) → Option (Fin n))
    (hbuf : ∀ j : Fin (stripSize n),
      buf j =
        if h : t < n ∧ j.val < t % stripSize n then
          some (τ[(t / stripSize n) * stripSize n + j.val]'(by
            have := Nat.div_add_mod t (stripSize n)
            have hmul : (t / stripSize n) * stripSize n = stripSize n * (t / stripSize n) :=
              mul_comm _ _
            omega))
        else none) :
    bufToList (fun j : Fin (stripSize n) ↦
        if j.val = t % stripSize n then some (τ[t]'(by omega)) else buf j)
      (t % stripSize n + 1) = stripOf τ (t / stripSize n) := by
  have hs : 0 < stripSize n := stripSize_pos n
  have hdiv : stripSize n * (t / stripSize n) + t % stripSize n = t := Nat.div_add_mod t _
  have hmul : (t / stripSize n) * stripSize n + t % stripSize n = t := by linarith
  have hoff_lt : t % stripSize n < stripSize n := Nat.mod_lt t hs
  let buf' : Fin (stripSize n) → Option (Fin n) := fun j ↦
    if j.val = t % stripSize n then some (τ[t]'(by omega)) else buf j
  have hbuf'_val : ∀ (j : Fin (stripSize n)) (hj : j.val < t % stripSize n + 1),
      buf' j = some (τ[(t / stripSize n) * stripSize n + j.val]'(by omega)) := by
    intro j hj
    dsimp only [buf']
    by_cases heq : j.val = t % stripSize n
    · simp only [heq, ↓reduceIte]
      congr 2; omega
    · simp only [heq, ↓reduceIte, hbuf j]
      have hlt_j : j.val < t % stripSize n := by omega
      simp only [ht, hlt_j, and_self, ↓reduceDIte]
  have hind : ∀ r : ℕ, r ≤ t % stripSize n + 1 →
      ((List.finRange (stripSize n)).take r).filterMap buf' =
        (τ.drop ((t / stripSize n) * stripSize n)).take r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr_s : r < (List.finRange (stripSize n)).length := by simp; omega
      have hr_drop : r < (τ.drop ((t / stripSize n) * stripSize n)).length := by simp [hτ]; omega
      rw [List.take_succ_eq_append_getElem hr_s, List.filterMap_append, ih (by omega),
        List.take_succ_eq_append_getElem hr_drop]
      congr 1
      have hget : (List.finRange (stripSize n))[r]'hr_s = ⟨r, by omega⟩ := by simp
      rw [hget, List.filterMap_cons, hbuf'_val ⟨r, by omega⟩ (by simp; omega)]
      simp [List.getElem_drop]
  have heq_take := hind (t % stripSize n + 1) le_rfl
  dsimp only [bufToList, stripOf]
  rw [heq_take]
  rcases hfinish with hlast | hmod
  · have hlen_d : (τ.drop ((t / stripSize n) * stripSize n)).length = t % stripSize n + 1 := by
      simp [List.length_drop, hτ]; omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · have hoff_s : t % stripSize n + 1 = stripSize n := by
      have h1 : (t + 1) % stripSize n = (t % stripSize n + 1) % stripSize n := by
        have ht1 : t + 1 = stripSize n * (t / stripSize n) + (t % stripSize n + 1) := by omega
        rw [ht1, Nat.mul_add_mod]
      rw [hmod] at h1
      rcases eq_or_lt_of_le (show t % stripSize n + 1 ≤ stripSize n by omega) with heq | hlt'
      · exact heq
      · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
    rw [hoff_s]

private theorem stripOf_eq_drop_take_of_finish {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n)
    {t : ℕ} (hfinish : t + 1 = n ∨ (t + 1) % stripSize n = 0) :
    stripOf τ (t / stripSize n) =
      (τ.drop ((t / stripSize n) * stripSize n)).take
        ((t + 1) - (t / stripSize n) * stripSize n) := by
  have hs := stripSize_pos n
  have hdiv : stripSize n * (t / stripSize n) + t % stripSize n = t := Nat.div_add_mod t _
  have hmul : (t / stripSize n) * stripSize n + t % stripSize n = t := by linarith
  have hmod_lt : t % stripSize n < stripSize n := Nat.mod_lt t hs
  dsimp only [stripOf]
  rcases hfinish with hlast | hmod
  · have hlen_d : (τ.drop ((t / stripSize n) * stripSize n)).length =
        t + 1 - (t / stripSize n) * stripSize n := by
      simp [List.length_drop, hτ]; omega
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · have hoff_s : t % stripSize n + 1 = stripSize n := by
      have h1 : (t + 1) % stripSize n = (t % stripSize n + 1) % stripSize n := by
        have ht1 : t + 1 = stripSize n * (t / stripSize n) + (t % stripSize n + 1) := by omega
        rw [ht1, Nat.mul_add_mod]
      rw [hmod] at h1
      rcases eq_or_lt_of_le (show t % stripSize n + 1 ≤ stripSize n by omega) with heq | hlt'
      · exact heq
      · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
    congr 1; omega

private theorem stepPart3_maintains {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n)
    {t : ℕ} (ht : t < n) {j : Fin (numStrips n)} (hj : j.val < t / stripSize n)
    {cur : Option (Fin n × Fin n × Fin (n + 1))}
    (hcur : match initPart3 (stripOf τ j.val) with
      | none => cur = none
      | some (ℓ, hi, _) =>
        cur = some (ℓ, hi, ⟨((τ.drop (j.val * stripSize n)).take
          (t - j.val * stripSize n) |>.filter fun y ↦ decide (ℓ < y ∧ y < hi)).length, by
            have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y ∧ y < hi))
              τ (j.val * stripSize n) (t - j.val * stripSize n)
            omega⟩)) :
    match initPart3 (stripOf τ j.val) with
    | none => stepPart3 (τ[t]'(by omega)) cur = none
    | some (ℓ, hi, _) =>
      stepPart3 (τ[t]'(by omega)) cur = some (ℓ, hi, ⟨((τ.drop (j.val * stripSize n)).take
        ((t + 1) - j.val * stripSize n) |>.filter fun y ↦ decide (ℓ < y ∧ y < hi)).length, by
          have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y ∧ y < hi))
            τ (j.val * stripSize n) ((t + 1) - j.val * stripSize n)
          omega⟩) := by
  have hjs_le : j.val * stripSize n ≤ t := by
    have h1 : (j.val + 1) * stripSize n ≤ (t / stripSize n) * stripSize n :=
      Nat.mul_le_mul_right _ hj
    have h2 : (t / stripSize n) * stripSize n ≤ t := Nat.div_mul_le_self t _
    have h3 : j.val * stripSize n ≤ (j.val + 1) * stripSize n :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  cases hinit : initPart3 (stripOf τ j.val) with
  | none => rw [hinit] at hcur; rw [hcur]; rfl
  | some triple =>
    rcases triple with ⟨ℓ, hi, k₀⟩
    rw [hinit] at hcur; rw [hcur]
    dsimp only [stepPart3]
    have hslice := drop_take_succ τ hjs_le (by omega : t < τ.length)
    have hlen_eq := length_filter_append_singleton (fun y ↦ decide (ℓ < y ∧ y < hi))
      ((τ.drop (j.val * stripSize n)).take (t - j.val * stripSize n)) (τ[t]'(by omega))
    have hbound : (((τ.drop (j.val * stripSize n)).take ((t + 1) - j.val * stripSize n)).filter
        fun y ↦ decide (ℓ < y ∧ y < hi)).length ≤ n := by
      have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y ∧ y < hi))
        τ (j.val * stripSize n) ((t + 1) - j.val * stripSize n)
      omega
    by_cases hcond : ℓ < τ[t]'(by omega) ∧ τ[t]'(by omega) < hi
    · simp only [hcond, and_self, ↓reduceIte]
      congr 1; congr 1; congr 1
      apply Fin.ext; dsimp only
      rw [hslice, hlen_eq] at hbound ⊢
      simp only [hcond, and_self, decide_true, ↓reduceIte] at hbound ⊢
      exact Nat.min_eq_left hbound
    · simp only [hcond, ↓reduceIte]
      congr 1; congr 1; congr 1
      apply Fin.ext; dsimp only
      rw [hslice, hlen_eq]
      simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]

private theorem stepPart4_maintains {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n)
    {t : ℕ} (ht : t < n) {j : Fin (numStrips n)} (hj : j.val < t / stripSize n)
    {cur : Option (Fin n × Fin n × Fin (n + 1))}
    (hcur : match initPart4 (stripOf τ j.val) with
      | none => cur = none
      | some (ℓ, _, _) =>
        let idxℓ := j.val * stripSize n + (stripOf τ j.val).idxOf ℓ
        let after := (τ.drop (idxℓ + 1)).take (t - (idxℓ + 1)) |>.filter fun y ↦ decide (ℓ < y)
        cur = some (ℓ, after.foldl max ℓ, ⟨after.length, by
          dsimp only [after]
          have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y))
            τ (idxℓ + 1) (t - (idxℓ + 1))
          omega⟩)) :
    match initPart4 (stripOf τ j.val) with
    | none => stepPart4 (τ[t]'(by omega)) cur = none
    | some (ℓ, _, _) =>
      let idxℓ := j.val * stripSize n + (stripOf τ j.val).idxOf ℓ
      let after :=
        (τ.drop (idxℓ + 1)).take ((t + 1) - (idxℓ + 1)) |>.filter fun y ↦ decide (ℓ < y)
      stepPart4 (τ[t]'(by omega)) cur = some (ℓ, after.foldl max ℓ, ⟨after.length, by
        dsimp only [after]
        have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y))
          τ (idxℓ + 1) ((t + 1) - (idxℓ + 1))
        omega⟩) := by
  cases hinit : initPart4 (stripOf τ j.val) with
  | none => rw [hinit] at hcur; rw [hcur]; rfl
  | some triple =>
    rcases triple with ⟨ℓ, hi₀, k₀⟩
    rw [hinit] at hcur; rw [hcur]
    dsimp only [stepPart4]
    have hidx_lt := (initPart4_mem hinit).2.2
    have hstrip_le := stripOf_length_le τ j.val
    have hjs_le : (j.val + 1) * stripSize n ≤ t := by
      have h1 : (j.val + 1) * stripSize n ≤ (t / stripSize n) * stripSize n :=
        Nat.mul_le_mul_right _ hj
      have h2 : (t / stripSize n) * stripSize n ≤ t := Nat.div_mul_le_self t _
      omega
    have hidxℓ_le : j.val * stripSize n + (stripOf τ j.val).idxOf ℓ + 1 ≤ t := by
      have : (j.val + 1) * stripSize n = j.val * stripSize n + stripSize n := by ring
      omega
    set idxℓ := j.val * stripSize n + (stripOf τ j.val).idxOf ℓ
    have hslice := drop_take_succ τ hidxℓ_le (by omega : t < τ.length)
    have hlen_eq := length_filter_append_singleton (fun y ↦ decide (ℓ < y))
      ((τ.drop (idxℓ + 1)).take (t - (idxℓ + 1))) (τ[t]'(by omega))
    have hmax_eq := foldl_max_filter_append_singleton (fun y ↦ decide (ℓ < y))
      ((τ.drop (idxℓ + 1)).take (t - (idxℓ + 1))) (τ[t]'(by omega)) ℓ
    have hbound : (((τ.drop (idxℓ + 1)).take ((t + 1) - (idxℓ + 1))).filter
        fun y ↦ decide (ℓ < y)).length ≤ n := by
      have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y))
        τ (idxℓ + 1) ((t + 1) - (idxℓ + 1))
      omega
    by_cases hcond : ℓ < τ[t]'(by omega)
    · simp only [hcond, ↓reduceIte]
      refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
      · dsimp only
        rw [hslice, hmax_eq]; simp only [hcond, decide_true, ↓reduceIte]; rfl
      · apply Fin.ext; dsimp only
        rw [hslice, hlen_eq] at hbound ⊢
        simp only [hcond, decide_true, ↓reduceIte] at hbound ⊢
        exact Nat.min_eq_left hbound
    · simp only [hcond, ↓reduceIte]
      refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
      · dsimp only
        rw [hslice, hmax_eq]; simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      · apply Fin.ext; dsimp only
        rw [hslice, hlen_eq]
        simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; rfl

private theorem part2_sound_at_step {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n)
    {t : ℕ} (ht : t < n) {l : Fin n}
    (hL : ∃ j < t / stripSize n, ∃ i₁ i₂ : Fin (stripOf τ j).length,
      i₁ < i₂ ∧ (stripOf τ j)[i₁] = l ∧ (stripOf τ j)[i₂] < l)
    (hlv : l < τ[t]'(by omega)) :
    ContainsPattern pat213 τ := by
  rcases hL with ⟨j, hj, i₁, i₂, hi12, h1, h2⟩
  have hlt1 : j * stripSize n + i₁.val < τ.length := by
    have := i₁.isLt; simp only [stripOf, List.length_take, List.length_drop] at this; omega
  have hlt2 : j * stripSize n + i₂.val < τ.length := by
    have := i₂.isLt; simp only [stripOf, List.length_take, List.length_drop] at this; omega
  have hj_le : (j + 1) * stripSize n ≤ t := by
    have hA : (j + 1) * stripSize n ≤ (t / stripSize n) * stripSize n :=
      Nat.mul_le_mul_right _ hj
    have hB : (t / stripSize n) * stripSize n ≤ t := Nat.div_mul_le_self t _
    omega
  have hi2_lt_s : i₂.val < stripSize n := lt_of_lt_of_le i₂.isLt (stripOf_length_le τ j)
  have hpos2 : j * stripSize n + i₂.val < t := by
    have : (j + 1) * stripSize n = j * stripSize n + stripSize n := by ring
    omega
  rw [containsPattern_pat213_iff]
  refine ⟨⟨j * stripSize n + i₁.val, hlt1⟩, ⟨j * stripSize n + i₂.val, hlt2⟩, ⟨t, by omega⟩,
    Fin.mk_lt_mk.mpr (by have : i₁.val < i₂.val := hi12; omega), Fin.mk_lt_mk.mpr hpos2, ?_, ?_⟩
  · have he1 := stripOf_getElem τ j i₁.val i₁.isLt
    have he2 := stripOf_getElem τ j i₂.val i₂.isLt
    change τ[j * stripSize n + i₂.val]'hlt2 < τ[j * stripSize n + i₁.val]'hlt1
    rw [← he1, ← he2]
    exact h1.symm ▸ h2
  · have he1 := stripOf_getElem τ j i₁.val i₁.isLt
    change τ[j * stripSize n + i₁.val]'hlt1 < τ[t]'(by omega)
    rw [← he1]
    change (stripOf τ j)[i₁] < τ[t]'(by omega)
    rw [h1]
    exact hlv

private theorem alg213_inv_step_not_finish {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n)
    {t : ℕ} (ht : t < n) (hnot : ¬ (t + 1 = n ∨ (t + 1) % stripSize n = 0))
    {st : State213 n} (hinv : Inv213 τ hτ t (by omega) st) :
    Inv213 τ hτ (t + 1) (by omega) ((alg213 n).update st (τ[t]'(by omega))) := by
  rcases st with ⟨pos, accepted, L, buf, p3, p4⟩
  rcases hinv with ⟨hpos, hbuf, hL_sound, hL_comp, hacc_sound, hacc_p1, hacc_p2, hp3, hp4⟩
  dsimp only at hpos hbuf hL_sound hL_comp hacc_sound hacc_p1 hacc_p2 hp3 hp4
  have hpos_eq : pos = ⟨t, Nat.lt_succ_of_lt ht⟩ := Fin.ext hpos
  subst hpos_eq
  obtain ⟨hcs_t, hcs_s, hdiv_s, hmod_s⟩ := completedStrips_succ_of_not_finish ht hnot
  dsimp only [alg213]
  simp only [ht, ↓reduceDIte, hnot, ↓reduceIte]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    by_cases hj : j.val = t % stripSize n
    · simp only [hj, ↓reduceIte]
      have ht1 : t + 1 < n := by
        have : t + 1 ≠ n := fun h ↦ hnot (Or.inl h)
        omega
      have hj1 : t % stripSize n < (t + 1) % stripSize n := by omega
      simp only [ht1, hj1, and_self, ↓reduceDIte]
      congr 2
      have hdiv := Nat.div_add_mod t (stripSize n)
      have hmul : (t / stripSize n) * stripSize n = stripSize n * (t / stripSize n) := mul_comm _ _
      rw [hdiv_s]; omega
    · simp only [hj, ↓reduceIte, hbuf j]
      by_cases hlt : j.val < t % stripSize n
      · have ht1 : t + 1 < n := by
          have : t + 1 ≠ n := fun h ↦ hnot (Or.inl h)
          omega
        have hj1 : j.val < (t + 1) % stripSize n := by omega
        simp only [ht, hlt, ht1, hj1, and_self, ↓reduceDIte]
        congr 2; rw [hdiv_s]
      · have hc1 : ¬ (t < n ∧ j.val < t % stripSize n) := by omega
        have hc2 : ¬ (t + 1 < n ∧ j.val < (t + 1) % stripSize n) := by omega
        simp only [hc1, hc2, ↓reduceDIte]
  · intro l hl; rw [hcs_s, ← hcs_t]; exact hL_sound l hl
  · intro j hj; rw [hcs_s, ← hcs_t] at hj; exact hL_comp j hj
  · intro hacc
    rcases Bool.or_eq_true_iff.mp hacc with h1 | h2
    · exact hacc_sound h1
    · cases hL : L with
      | none => simp [hL] at h2
      | some l =>
        simp only [hL, decide_eq_true_eq] at h2
        have hLs := hL_sound l hL
        rw [hcs_t] at hLs
        exact part2_sound_at_step hτ ht hLs h2
  · intro j hj hpat
    rw [hcs_s, ← hcs_t] at hj
    simp [hacc_p1 j hj hpat]
  · intro j hj i₁ i₂ hi12 hdec idx hidx hge hltv
    rw [hcs_s, ← hcs_t] at hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
    · simp [hacc_p2 j hj i₁ i₂ hi12 hdec idx hlt hge hltv]
    · obtain ⟨l, hL, hle⟩ := hL_comp j hj i₁ i₂ hi12 hdec
      simp only [hL, decide_eq_true_eq, Bool.or_eq_true]
      exact Or.inr (lt_of_le_of_lt hle hltv)
  · intro j
    have hpj := hp3 j
    rw [hcs_s]; rw [hcs_t] at hpj
    by_cases hj : j.val < t / stripSize n
    · simp only [hj, ↓reduceIte] at hpj ⊢
      exact stepPart3_maintains hτ ht hj hpj
    · simp only [hj, ↓reduceIte] at hpj ⊢
      exact hpj
  · intro j
    have hpj := hp4 j
    rw [hcs_s]; rw [hcs_t] at hpj
    by_cases hj : j.val < t / stripSize n
    · simp only [hj, ↓reduceIte] at hpj ⊢
      exact stepPart4_maintains hτ ht hj hpj
    · simp only [hj, ↓reduceIte] at hpj ⊢
      exact hpj

private theorem alg213_inv_step_finish {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n)
    {t : ℕ} (ht : t < n) (hfinish : t + 1 = n ∨ (t + 1) % stripSize n = 0)
    {st : State213 n} (hinv : Inv213 τ hτ t (by omega) st) :
    Inv213 τ hτ (t + 1) (by omega) ((alg213 n).update st (τ[t]'(by omega))) := by
  rcases st with ⟨pos, accepted, L, buf, p3, p4⟩
  rcases hinv with ⟨hpos, hbuf, hL_sound, hL_comp, hacc_sound, hacc_p1, hacc_p2, hp3, hp4⟩
  dsimp only at hpos hbuf hL_sound hL_comp hacc_sound hacc_p1 hacc_p2 hp3 hp4
  have hpos_eq : pos = ⟨t, Nat.lt_succ_of_lt ht⟩ := Fin.ext hpos
  subst hpos_eq
  obtain ⟨hcs_t, hcs_s⟩ := completedStrips_succ_of_finish ht hfinish
  have hS_eq : bufToList (fun j : Fin (stripSize n) ↦
      if j.val = t % stripSize n then some (τ[t]'(by omega)) else buf j)
      (t % stripSize n + 1) = stripOf τ (t / stripSize n) :=
    bufToList_eq_stripOf hτ ht hfinish buf hbuf
  dsimp only [alg213]
  simp only [ht, ↓reduceDIte, hfinish, ↓reduceIte]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hnot_cond : ¬ (t + 1 < n ∧ j.val < (t + 1) % stripSize n) := by
      rcases hfinish with hlast | hmod <;> omega
    simp only [hnot_cond, ↓reduceDIte]
  · intro l hl
    rw [hS_eq] at hl
    rcases minOpt_eq_some hl with h1 | h2
    · obtain ⟨j, hj, rest⟩ := hL_sound l h1
      exact ⟨j, by omega, rest⟩
    · exact ⟨t / stripSize n, by omega, part2Min_spec_some h2⟩
  · intro j hj i₁ i₂ hi12 hdec
    rw [hS_eq]
    rw [hcs_s] at hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · obtain ⟨l, hL, hle⟩ := hL_comp j (by omega) i₁ i₂ hi12 hdec
      obtain ⟨l', hmin, hle'⟩ := minOpt_le_left (b := part2Min (stripOf τ (t / stripSize n))) hL
      exact ⟨l', hmin, le_trans hle' hle⟩
    · obtain ⟨p, hp, hle⟩ := part2Min_spec_le hi12 hdec
      obtain ⟨l', hmin, hle'⟩ := minOpt_le_right (a := L) hp
      exact ⟨l', hmin, le_trans hle' hle⟩
  · intro hacc
    rw [hS_eq] at hacc
    rcases Bool.or_eq_true_iff.mp hacc with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact hacc_sound h1
      · cases hL : L with
        | none => simp [hL] at h2
        | some l =>
          simp only [hL, decide_eq_true_eq] at h2
          have hLs := hL_sound l hL
          rw [hcs_t] at hLs
          exact part2_sound_at_step hτ ht hLs h2
    · exact containsPattern_pat213_of_stripOf ((has213Bool_eq_true_iff _).mp h3)
  · intro j hj hpat
    rw [hS_eq]
    rw [hcs_s] at hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · simp [hacc_p1 j (by omega) hpat]
    · simp [(has213Bool_eq_true_iff _).mpr hpat]
  · intro j hj i₁ i₂ hi12 hdec idx hidx hge hltv
    have hj_lt : j < t / stripSize n := by
      have hs := stripSize_pos n
      have h1 : (j + 1) * stripSize n ≤ t := by omega
      have h2 : (t / stripSize n) * stripSize n + t % stripSize n = t := by
        linarith [Nat.div_add_mod t (stripSize n)]
      have h3 : t % stripSize n < stripSize n := Nat.mod_lt t hs
      nlinarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
    · simp [hacc_p2 j (by omega) i₁ i₂ hi12 hdec idx hlt hge hltv]
    · obtain ⟨l, hL, hle⟩ := hL_comp j (by omega) i₁ i₂ hi12 hdec
      simp only [hL, decide_eq_true_eq, Bool.or_eq_true]
      exact Or.inl (Or.inr (lt_of_le_of_lt hle hltv))
  · intro j
    have hpj := hp3 j
    rw [hS_eq, hcs_s]; rw [hcs_t] at hpj
    by_cases hlt : j.val < t / stripSize n
    · have hne : j.val ≠ t / stripSize n := by omega
      have hlt' : j.val < t / stripSize n + 1 := by omega
      simp only [hlt, ↓reduceIte] at hpj
      simp only [hne, hlt', ↓reduceIte, hlt]
      exact stepPart3_maintains hτ ht hlt hpj
    · by_cases heq : j.val = t / stripSize n
      · simp only [heq, Nat.lt_succ_self, ↓reduceIte]
        have hslice_eq := stripOf_eq_drop_take_of_finish hτ hfinish
        cases hinit : initPart3 (stripOf τ (t / stripSize n)) with
        | none => rfl
        | some triple =>
          rcases triple with ⟨ℓ, hi, k₀⟩
          have hk₀ := (initPart3_eq_fields hinit).1
          refine congrArg some (Prod.ext rfl (Prod.ext rfl ?_))
          apply Fin.ext; dsimp only
          rw [hk₀, ← hslice_eq]
          have hle_n : ((stripOf τ (t / stripSize n)).filter
              fun y ↦ decide (ℓ < y ∧ y < hi)).length ≤ n := by
            have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y ∧ y < hi))
              τ ((t / stripSize n) * stripSize n) (stripSize n)
            dsimp only [stripOf]
            omega
          exact Nat.min_eq_left hle_n
      · have hnot' : ¬ j.val < t / stripSize n + 1 := by omega
        simp only [hlt, ↓reduceIte] at hpj
        simp only [heq, hnot', hlt, ↓reduceIte]
        exact hpj
  · intro j
    have hpj := hp4 j
    rw [hS_eq, hcs_s]; rw [hcs_t] at hpj
    by_cases hlt : j.val < t / stripSize n
    · have hne : j.val ≠ t / stripSize n := by omega
      have hlt' : j.val < t / stripSize n + 1 := by omega
      simp only [hlt, ↓reduceIte] at hpj
      simp only [hne, hlt', ↓reduceIte, hlt]
      exact stepPart4_maintains hτ ht hlt hpj
    · by_cases heq : j.val = t / stripSize n
      · simp only [heq, Nat.lt_succ_self, ↓reduceIte]
        have hslice_eq := stripOf_eq_drop_take_of_finish hτ hfinish
        cases hinit : initPart4 (stripOf τ (t / stripSize n)) with
        | none => rfl
        | some triple =>
          rcases triple with ⟨ℓ, hi₀, k₀⟩
          obtain ⟨hhi₀, hk₀⟩ := initPart4_eq_fields hinit
          have hdrop_eq : (stripOf τ (t / stripSize n)).drop
              ((stripOf τ (t / stripSize n)).idxOf ℓ + 1) =
              (τ.drop ((t / stripSize n) * stripSize n +
                (stripOf τ (t / stripSize n)).idxOf ℓ + 1)).take
                ((t + 1) - ((t / stripSize n) * stripSize n +
                  (stripOf τ (t / stripSize n)).idxOf ℓ + 1)) := by
            rw [hslice_eq, list_drop_take_drop]
            congr 1; omega
          refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
          · dsimp only
            rw [hhi₀, hdrop_eq]
          · apply Fin.ext; dsimp only
            rw [hk₀, hdrop_eq]
            have hle_n : (((τ.drop ((t / stripSize n) * stripSize n +
                (stripOf τ (t / stripSize n)).idxOf ℓ + 1)).take
                ((t + 1) - ((t / stripSize n) * stripSize n +
                  (stripOf τ (t / stripSize n)).idxOf ℓ + 1))).filter
                fun y ↦ decide (ℓ < y)).length ≤ n := by
              have := length_filter_take_drop_le (fun y ↦ decide (ℓ < y)) τ
                ((t / stripSize n) * stripSize n + (stripOf τ (t / stripSize n)).idxOf ℓ + 1)
                ((t + 1) - ((t / stripSize n) * stripSize n +
                  (stripOf τ (t / stripSize n)).idxOf ℓ + 1))
              omega
            exact Nat.min_eq_left hle_n
      · have hnot' : ¬ j.val < t / stripSize n + 1 := by omega
        simp only [hlt, ↓reduceIte] at hpj
        simp only [heq, hnot', hlt, ↓reduceIte]
        exact hpj

private theorem alg213_inv_prefix {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n) :
    ∀ t : ℕ, (ht : t ≤ n) → Inv213 τ hτ t ht ((alg213 n).state (τ.take t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [List.take_zero, Algorithm.state, Algorithm.stateFrom_nil]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; simp [alg213]
    · intro l hl; simp [alg213] at hl
    · intro j hj; rw [completedStrips_zero] at hj; omega
    · intro h; simp [alg213] at h
    · intro j hj; rw [completedStrips_zero] at hj; omega
    · intro j hj; rw [completedStrips_zero] at hj; omega
    · intro j; rw [completedStrips_zero]; simp [alg213]
    · intro j; rw [completedStrips_zero]; simp [alg213]
  | succ t ih =>
    intro hts
    have ht : t < n := by omega
    have hprev := ih (by omega)
    rw [List.take_succ_eq_append_getElem (by omega : t < τ.length), Algorithm.state_append]
    dsimp only [Algorithm.stateFrom]
    by_cases hfinish : t + 1 = n ∨ (t + 1) % stripSize n = 0
    · exact alg213_inv_step_finish hτ ht hfinish hprev
    · exact alg213_inv_step_not_finish hτ ht hfinish hprev

/-- Final-state invariant of `alg213 n` after reading a complete length-`n` stream `τ`. -/
theorem alg213_inv_full {n : ℕ} {τ : List (Fin n)} (hτ : τ.length = n) :
    let st := (alg213 n).state τ
    (st.accepted = true → ContainsPattern pat213 τ) ∧
    (∀ j < numStrips n, ContainsPattern pat213 (stripOf τ j) → st.accepted = true) ∧
    (∀ j < numStrips n, ∀ i₁ i₂ : Fin (stripOf τ j).length,
      i₁ < i₂ → (stripOf τ j)[i₂] < (stripOf τ j)[i₁] →
      ∀ idx : ℕ, (hidx : idx < n) → (j + 1) * stripSize n ≤ idx →
      (stripOf τ j)[i₁] < τ[idx]'(by omega) → st.accepted = true) ∧
    (∀ j : Fin (numStrips n),
      match initPart3 (stripOf τ j.val) with
      | none => st.p3 j = none
      | some (ℓ, hi, _) =>
        st.p3 j = some (ℓ, hi, ⟨((τ.drop (j.val * stripSize n)).filter
          fun y ↦ decide (ℓ < y ∧ y < hi)).length, by
            have := List.length_filter_le (fun y ↦ decide (ℓ < y ∧ y < hi))
              (τ.drop (j.val * stripSize n))
            simp only [List.length_drop] at this
            omega⟩)) ∧
    (∀ j : Fin (numStrips n),
      match initPart4 (stripOf τ j.val) with
      | none => st.p4 j = none
      | some (ℓ, _, _) =>
        let idxℓ := j.val * stripSize n + (stripOf τ j.val).idxOf ℓ
        let after := (τ.drop (idxℓ + 1)).filter fun y ↦ decide (ℓ < y)
        st.p4 j = some (ℓ, after.foldl max ℓ, ⟨after.length, by
          dsimp only [after]
          have := List.length_filter_le (fun y ↦ decide (ℓ < y)) (τ.drop (idxℓ + 1))
          simp only [List.length_drop] at this
          omega⟩)) := by
  have hinv := alg213_inv_prefix hτ n le_rfl
  rw [List.take_of_length_le (by omega)] at hinv
  rcases hinv with ⟨_, _, _, _, hacc_sound, hacc_p1, hacc_p2, hp3, hp4⟩
  have hcs : completedStrips n n = numStrips n := by simp [completedStrips]
  rw [hcs] at hacc_p1 hacc_p2 hp3 hp4
  refine ⟨hacc_sound, hacc_p1, hacc_p2, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hj := hp3 j
    simp only [j.isLt, ↓reduceIte] at hj
    cases hinit : initPart3 (stripOf τ j.val) with
    | none => rw [hinit] at hj; exact hj
    | some triple =>
      rcases triple with ⟨ℓ, hi, k₀⟩
      rw [hinit] at hj
      have htake : (τ.drop (j.val * stripSize n)).take (n - j.val * stripSize n) =
          τ.drop (j.val * stripSize n) :=
        List.take_of_length_le (by simp [List.length_drop, hτ])
      simpa only [htake] using hj
  · have hj := hp4 j
    simp only [j.isLt, ↓reduceIte] at hj
    cases hinit : initPart4 (stripOf τ j.val) with
    | none => rw [hinit] at hj; exact hj
    | some triple =>
      rcases triple with ⟨ℓ, hi₀, k₀⟩
      rw [hinit] at hj
      have htake : (τ.drop (j.val * stripSize n + (stripOf τ j.val).idxOf ℓ + 1)).take
          (n - (j.val * stripSize n + (stripOf τ j.val).idxOf ℓ + 1)) =
          τ.drop (j.val * stripSize n + (stripOf τ j.val).idxOf ℓ + 1) :=
        List.take_of_length_le (by simp [List.length_drop, hτ])
      simpa only [htake] using hj

/-- State-space cardinality bound for `State213 n` when `n ≥ 2`. -/
theorem card_state213_le {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (State213 n) ≤ 2 ^ (29 * Nat.sqrt n * Nat.clog 2 n) := by
  set c := Nat.clog 2 n
  set r := Nat.sqrt n
  set s := stripSize n
  set m := numStrips n
  have hc1 : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
  have hr1 : 1 ≤ r := Nat.sqrt_pos.mpr (by omega)
  have hn_le : n ≤ 2 ^ c := Nat.le_pow_clog (by decide) n
  have hn1_le : n + 1 ≤ 2 ^ (c + 1) := by
    have : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
    rw [pow_succ]; omega
  have hm_le_s : m ≤ s := numStrips_le_stripSize n
  have hs_le_2r : s ≤ 2 * r := by dsimp only [s, stripSize]; omega
  have htriple_le : 1 + n * n * (n + 1) ≤ 2 ^ (3 * c + 2) := by
    have h1 : n * n * (n + 1) ≤ 2 ^ c * 2 ^ c * 2 ^ (c + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul hn_le hn_le) hn1_le
    have h2 : 2 ^ c * 2 ^ c * 2 ^ (c + 1) = 2 ^ (3 * c + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3 : 1 ≤ 2 ^ (3 * c + 1) := Nat.one_le_pow _ 2 (by decide)
    have h4 : 2 ^ (3 * c + 2) = 2 * 2 ^ (3 * c + 1) := by rw [pow_succ]; ring
    omega
  have hcard_eq : Fintype.card (State213 n) =
      (n + 1) * 2 * (n + 1) * (n + 1) ^ s * (1 + n * n * (n + 1)) ^ m *
        (1 + n * n * (n + 1)) ^ m := by
    rw [Fintype.card_congr (state213Equiv n)]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hcard_eq]
  have hpow_le :
      (n + 1) * 2 * (n + 1) * (n + 1) ^ s * (1 + n * n * (n + 1)) ^ m *
        (1 + n * n * (n + 1)) ^ m ≤
      2 ^ (c + 1) * 2 ^ 1 * 2 ^ (c + 1) * (2 ^ (c + 1)) ^ s *
        (2 ^ (3 * c + 2)) ^ m * (2 ^ (3 * c + 2)) ^ m := by
    gcongr
    decide
  have hexp_eq :
      2 ^ (c + 1) * 2 ^ 1 * 2 ^ (c + 1) * (2 ^ (c + 1)) ^ s *
        (2 ^ (3 * c + 2)) ^ m * (2 ^ (3 * c + 2)) ^ m =
      2 ^ (2 * c + 3 + (c + 1) * s + 2 * (3 * c + 2) * m) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  have hexp_le : 2 * c + 3 + (c + 1) * s + 2 * (3 * c + 2) * m ≤ 29 * r * c := by
    have h1 : 2 * c + 3 ≤ 5 * c := by omega
    have h2 : 5 * c ≤ 5 * r * c := by nlinarith
    have h3 : (c + 1) * s + 2 * (3 * c + 2) * m ≤ (7 * c + 5) * s := by nlinarith
    have h4 : (7 * c + 5) * s ≤ (12 * c) * (2 * r) := by nlinarith
    nlinarith
  exact le_trans hpow_le (by rw [hexp_eq]; exact Nat.pow_le_pow_right (by decide) hexp_le)

end Papers.arxiv_2507_11291
