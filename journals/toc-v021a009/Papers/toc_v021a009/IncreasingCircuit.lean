module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a009.IncreasingWords
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix

/-!
# Increasing Circuits and Packing Ranges into Two-Zero Matrices (Section 4.5 & Lemma 4.11)

This module formalizes Section 4.5 and Lemma 4.11 of Kulikov–Mikhailin–Mokhov–Podolskii
(*Complexity of Linear Operators*, Theory of Computing, Vol. 21, Article 9, 2025,
`doi:10.4086/toc.2025.v021a009`) over any idempotent strongly non-commutative congruence `c` on
`FreeSemigroup (Fin n)`:

- **Good variables and `MIN_w` / `MAX_w`** (`HasLeftBoundedPath`, `IsGoodVar`, `minVars`,
  `maxVars`);
- **Claims 4.14–4.16 and Lemma 4.12** (`claim_4_14`, `claim_4_15`, `claim_4_16`, `lemma_4_12`):
  any binary circuit computing `A x` modulo `c` can be transformed into an increasing binary
  circuit of no greater size computing `A x`;
- **Lemma 4.11** (`packRangesMatrix`, `shiftRange`, `lemma_4_11`): packing `m` range queries on
  `Fin n` into an `m × (n + 2)` matrix with **exact two zeroes per row** reduces non-commutative
  range queries to co-sparse linear operators with two zeroes per row.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ## Section 4.5: Context Words, Left-Bounded Paths, and Good Variables -/

/-- Underlying letter list of an optional context word (`[]` for `none`). -/
private def optList {n : ℕ} : Option (FreeSemigroup (Fin n)) → List (Fin n)
  | none => []
  | some U => wordList U

/-- Optional word multiplication `optMul L W R` for left/right context words. -/
private def optMul {n : ℕ} (L : Option (FreeSemigroup (Fin n))) (W : FreeSemigroup (Fin n))
    (R : Option (FreeSemigroup (Fin n))) : FreeSemigroup (Fin n) :=
  let LW := match L with | none => W | some U => U * W
  match R with | none => LW | some V => LW * V

private theorem wordList_optMul {n : ℕ} (L : Option (FreeSemigroup (Fin n)))
    (W : FreeSemigroup (Fin n)) (R : Option (FreeSemigroup (Fin n))) :
    wordList (optMul L W R) = optList L ++ wordList W ++ optList R := by
  cases L <;> cases R <;> simp [optMul, optList, wordList_mul, List.append_assoc]

/-- Left-bounded path from wire `w` to an output wire of `circ` along which `w` is never multiplied
on the left by a wire containing any variable `≥ x`. -/
inductive HasLeftBoundedPath {n m : ℕ} (circ : BinSemigroupCircuit n m) :
    Wire n circ.size → Fin n → Prop where
  | output (i : Fin m) (x : Fin n) : HasLeftBoundedPath circ (circ.outputs i) x
  | leftChild (g : Fin circ.size) (x : Fin n) :
      HasLeftBoundedPath circ (.gate g) x →
      HasLeftBoundedPath circ (liftWire (le_of_lt g.isLt) (progGateLeft circ.program g)) x
  | rightChild (g : Fin circ.size) (x : Fin n) :
      (∀ y ∈ wordVars (progWireWord circ.program
          (liftWire (le_of_lt g.isLt) (progGateLeft circ.program g))), y < x) →
      HasLeftBoundedPath circ (.gate g) x →
      HasLeftBoundedPath circ (liftWire (le_of_lt g.isLt) (progGateRight circ.program g)) x

/-- Variable `x` is *good* at wire `w` of `circ` (Section 4.5). -/
@[expose] def IsGoodVar {n m : ℕ} (circ : BinSemigroupCircuit n m)
    (w : Wire n circ.size) (x : Fin n) : Prop :=
  x ∈ wordVars (progWireWord circ.program w) ∧ HasLeftBoundedPath circ w x

private theorem hasLeftBoundedPath_mono {n m : ℕ} {circ : BinSemigroupCircuit n m}
    {w : Wire n circ.size} {x x' : Fin n} (h : HasLeftBoundedPath circ w x) :
    x ≤ x' → HasLeftBoundedPath circ w x' := by
  induction h with
  | output i _ => intro _; exact .output i x'
  | leftChild g _ _ ih => intro hle; exact .leftChild g x' (ih hle)
  | rightChild g _ hlt _ ih =>
    intro hle
    exact .rightChild g x' (fun y hy ↦ lt_of_lt_of_le (hlt y hy) hle) (ih hle)

/-- Upward closure of good variables in a wire `w` (Section 4.5). -/
theorem isGoodVar_upward {n m : ℕ} {circ : BinSemigroupCircuit n m}
    {w : Wire n circ.size} {x x' : Fin n}
    (hx : IsGoodVar circ w x) (hx' : x' ∈ wordVars (progWireWord circ.program w))
    (hle : x ≤ x') : IsGoodVar circ w x' :=
  ⟨hx', hasLeftBoundedPath_mono hx.2 hle⟩

private theorem exists_context_of_leftBoundedPath {n m : ℕ} {circ : BinSemigroupCircuit n m}
    {w : Wire n circ.size} {x : Fin n} (h : HasLeftBoundedPath circ w x) :
    ∃ (i : Fin m) (L R : Option (FreeSemigroup (Fin n))),
      (∀ U, L = some U → ∀ y ∈ wordVars U, y < x) ∧
      optMul L (progWireWord circ.program w) R = progWireWord circ.program (circ.outputs i) := by
  induction h with
  | output i _ => exact ⟨i, none, none, fun _ h ↦ (by cases h), rfl⟩
  | leftChild g _ _ ih =>
    obtain ⟨i, L, R, hL, heq⟩ := ih
    let Rword := progWireWord circ.program
      (liftWire (le_of_lt g.isLt) (progGateRight circ.program g))
    let R' : Option (FreeSemigroup (Fin n)) :=
      match R with | none => some Rword | some V => some (Rword * V)
    refine ⟨i, L, R', hL, ?_⟩
    rw [← heq, progWireWord_gate circ.program g]
    apply wordList_injective
    cases L <;> cases R <;> simp [optMul, R', Rword, wordList_mul, List.append_assoc]
  | rightChild g _ hlt _ ih =>
    obtain ⟨i, L, R, hL, heq⟩ := ih
    let Lword := progWireWord circ.program
      (liftWire (le_of_lt g.isLt) (progGateLeft circ.program g))
    let L' : Option (FreeSemigroup (Fin n)) :=
      match L with | none => some Lword | some U => some (U * Lword)
    refine ⟨i, L', R, fun U hU y hy ↦ ?_, ?_⟩
    · cases L with
      | none =>
        have : U = Lword := Option.some.inj hU.symm
        rw [this] at hy; exact hlt y hy
      | some U₀ =>
        have : U = U₀ * Lword := Option.some.inj hU.symm
        rw [this, wordVars_mul] at hy
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact hL U₀ rfl y hy1
        · exact hlt y hy2
    · rw [← heq, progWireWord_gate circ.program g]
      apply wordList_injective
      cases L <;> cases R <;> simp [optMul, L', Lword, wordList_mul, List.append_assoc]

/-! ### Prefix Strictly Before First Occurrence of a Letter -/

/-- Split a list at the first occurrence of `x`, returning the prefix strictly before `x`. -/
private def beforeFirst {α : Type*} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: t => if a = x then [] else a :: beforeFirst x t

private theorem beforeFirst_spec {α : Type*} [DecidableEq α] (x : α) :
    ∀ l : List α, x ∈ l →
      x ∉ beforeFirst x l ∧ ∃ suf, l = beforeFirst x l ++ x :: suf
  | [], h => by cases h
  | a :: t, h => by
    by_cases hax : a = x
    · subst hax
      exact ⟨by simp [beforeFirst], t, by simp [beforeFirst]⟩
    · simp only [beforeFirst, hax, ↓reduceIte]
      have ht : x ∈ t := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl hax
        · exact ht
      obtain ⟨hnot, suf, heq⟩ := beforeFirst_spec x t ht
      refine ⟨fun hm ↦ ?_, suf, by rw [List.cons_append, ← heq]⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hax rfl
      · exact hnot hm'

private theorem beforeFirst_append_of_mem {α : Type*} [DecidableEq α] (x : α) (l₁ l₂ : List α)
    (hx : x ∈ l₁) : beforeFirst x (l₁ ++ l₂) = beforeFirst x l₁ := by
  induction l₁ with
  | nil => cases hx
  | cons a t ih =>
    by_cases hax : a = x
    · simp [beforeFirst, hax]
    · simp only [List.cons_append, beforeFirst, hax, ↓reduceIte]
      have ht : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact absurd rfl hax
        · exact ht
      rw [ih ht]

private theorem beforeFirst_append_of_notMem {α : Type*} [DecidableEq α] (x : α) (l₁ l₂ : List α)
    (hx : x ∉ l₁) : beforeFirst x (l₁ ++ l₂) = l₁ ++ beforeFirst x l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    have hax : a ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    have ht : x ∉ t := fun h ↦ hx (List.mem_cons_of_mem a h)
    simp [beforeFirst, hax, ih ht]

private theorem beforeFirst_mem_iff_lt_firstOrder {n : ℕ} (W : FreeSemigroup (Fin n))
    (x : Fin n) (hx : x ∈ wordVars W) (y : Fin n) :
    y ∈ beforeFirst x (wordList W) ↔
      ∃ (p q : ℕ) (hp : p < (firstOrder W).length) (hq : q < (firstOrder W).length),
        (firstOrder W)[p]'hp = y ∧ (firstOrder W)[q]'hq = x ∧ p < q := by
  obtain ⟨hxnot, suf, hsplit⟩ := beforeFirst_spec x (wordList W) ((mem_wordVars W x).mp hx)
  set pre := beforeFirst x (wordList W)
  have hfo : firstOrder W =
      listFirstOrder pre ++
        x :: ((listFirstOrder suf).filter (fun z ↦ decide (z ≠ x ∧ z ∉ pre))) := by
    rw [firstOrder_eq, hsplit, listFirstOrder_append, listFirstOrder_cons, List.filter_cons]
    have hdec : decide (x ∉ pre) = true := decide_eq_true hxnot
    simp only [hdec, ↓reduceIte, List.filter_filter]
    congr 2
    refine List.filter_congr fun z _ ↦ ?_
    simp [Bool.and_comm]
  let L1 := listFirstOrder pre
  let L2 := (listFirstOrder suf).filter (fun z ↦ decide (z ≠ x ∧ z ∉ pre))
  have hfo' : firstOrder W = L1 ++ x :: L2 := hfo
  have hnd : (firstOrder W).Nodup := firstOrder_eq W ▸ nodup_listFirstOrder (wordList W)
  have hx_idx : (firstOrder W)[L1.length]'(by rw [hfo']; simp) = x := by
    simp [hfo']
  constructor
  · intro hy
    have hy1 : y ∈ L1 := (mem_listFirstOrder _ y).mpr hy
    obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hy1
    refine ⟨p, L1.length, by rw [hfo']; simp; omega, by rw [hfo']; simp, ?_, hx_idx, hp⟩
    simp only [hfo', List.getElem_append_left hp, hget]
  · rintro ⟨p, q, hp, hq, hpy, hqx, hpq⟩
    have hqeq : q = L1.length := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have h1 : (⟨q, hq⟩ : Fin (firstOrder W).length) =
          ⟨L1.length, by rw [hfo']; simp⟩ := hinj (hqx.trans hx_idx.symm)
      exact congrArg Fin.val h1
    have hp1 : p < L1.length := by omega
    have hmem1 : y ∈ L1 := by
      rw [← hpy]
      simp only [hfo', List.getElem_append_left hp1]
      exact List.getElem_mem hp1
    exact (mem_listFirstOrder _ y).mp hmem1

private theorem isMaxPrefixWithVars_beforeFirst {n : ℕ} (W : FreeSemigroup (Fin n)) (x : Fin n)
    (hx : x ∈ wordVars W) (hne : beforeFirst x (wordList W) ≠ []) :
    let U := freeSemigroupOfList (beforeFirst x (wordList W)) hne
    IsMaxPrefixWithVars U W (wordVars U).card := by
  obtain ⟨hxnot, suf, hsplit⟩ := beforeFirst_spec x (wordList W) ((mem_wordVars W x).mp hx)
  dsimp only
  set pre := beforeFirst x (wordList W)
  let U := freeSemigroupOfList pre hne
  refine ⟨⟨x :: suf, by rw [wordList_freeSemigroupOfList]; exact hsplit.symm⟩, rfl,
    fun V hVW hcardV ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  rw [wordList_freeSemigroupOfList] at hgt
  have hlenU : pre.length < (wordList V).length := hgt
  have hx_in_V : x ∈ wordList V := by
    obtain ⟨t, ht⟩ := hVW
    have hltW : pre.length < (wordList W).length := by
      rw [hsplit]; simp
    have hgetW : (wordList W)[pre.length]'hltW = x := by
      simp [hsplit]
    have hgetV : (wordList V)[pre.length]'hlenU = x := by
      rw [← hgetW]
      simp [← ht, List.getElem_append_left hlenU]
    rw [← hgetV]
    exact List.getElem_mem hlenU
  have hsub : insert x (wordVars U) ⊆ wordVars V := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzU
    · exact (mem_wordVars V _).mpr hx_in_V
    · rw [mem_wordVars] at hzU ⊢
      rw [wordList_freeSemigroupOfList] at hzU
      obtain ⟨p, hp, hget⟩ := List.getElem_of_mem hzU
      obtain ⟨t, ht⟩ := hVW
      have hpV : p < (wordList V).length := lt_trans hp hlenU
      have hpW : p < (wordList W).length := by rw [hsplit]; simp; omega
      have hgetV : (wordList V)[p]'hpV = z := by
        have h1 : (wordList W)[p]'hpW = z := by simp [hsplit, List.getElem_append_left hp, hget]
        rw [← h1]; simp [← ht, List.getElem_append_left hpV]
      rw [← hgetV]
      exact List.getElem_mem hpV
  have hxnotU : x ∉ wordVars U := by
    rw [mem_wordVars, wordList_freeSemigroupOfList]; exact hxnot
  have hc1 := Finset.card_le_card hsub
  have hcardV' : (wordVars V).card = (wordVars U).card := hcardV
  rw [Finset.card_insert_of_notMem hxnotU, hcardV'] at hc1
  omega

/-- Key reusable corollary of Lemmas 4.6 & 4.7: if `c W (incWord S hS)` (with `c` strongly
non-commutative) and `x ∈ S`, then `beforeFirst x (wordList W)` has strictly decreasing
`listFirstOrder (·.reverse)` and consists exactly of `{y ∈ S | y < x}`. -/
private theorem beforeFirst_con_incWord {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W : FreeSemigroup (Fin n)} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hcon : c W (incWord S hS)) {x : Fin n} (hx : x ∈ S) :
    (∀ y, y ∈ beforeFirst x (wordList W) ↔ y ∈ S ∧ y < x) ∧
    (listFirstOrder (beforeFirst x (wordList W)).reverse).Pairwise (· > ·) := by
  have hvars : wordVars W = S := (stronglyNonCommutative_wordVars_eq hc hcon).trans
    (wordVars_incWord S hS)
  have hxW : x ∈ wordVars W := hvars ▸ hx
  have hfo := lemma_4_7_firstOrder hc hcon
  rw [firstOrder_incWord] at hfo
  have hpw_fo : (firstOrder W).Pairwise (· < ·) := by
    rw [hfo]
    have h := wordList_incWord_pairwise S hS
    rwa [wordList_incWord] at h
  have hmem : ∀ y, y ∈ beforeFirst x (wordList W) ↔ y ∈ S ∧ y < x := by
    intro y
    rw [beforeFirst_mem_iff_lt_firstOrder W x hxW y]
    constructor
    · rintro ⟨p, q, hp, hq, hpy, hqx, hpq⟩
      have hyS : y ∈ S := by
        have : y ∈ firstOrder W := hpy ▸ List.getElem_mem hp
        rw [hfo, Finset.mem_sort] at this; exact this
      have hlt : y < x := by
        rw [← hpy, ← hqx]
        exact List.pairwise_iff_getElem.mp hpw_fo p q hp hq hpq
      exact ⟨hyS, hlt⟩
    · rintro ⟨hyS, hyx⟩
      have hy_fo : y ∈ firstOrder W := by rw [hfo, Finset.mem_sort]; exact hyS
      have hx_fo : x ∈ firstOrder W := by rw [hfo, Finset.mem_sort]; exact hx
      obtain ⟨p, hp, hpy⟩ := List.getElem_of_mem hy_fo
      obtain ⟨q, hq, hqx⟩ := List.getElem_of_mem hx_fo
      refine ⟨p, q, hp, hq, hpy, hqx, ?_⟩
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hqp
      · exact absurd (hpy.symm.trans hqx) (ne_of_lt hyx)
      · have hxy := List.pairwise_iff_getElem.mp hpw_fo q p hq hp hqp
        rw [hqx, hpy] at hxy
        exact absurd (lt_trans hyx hxy) (lt_irrefl y)
  refine ⟨hmem, ?_⟩
  by_cases hne : beforeFirst x (wordList W) = []
  · simp [hne, listFirstOrder_nil]
  · let U := freeSemigroupOfList (beforeFirst x (wordList W)) hne
    have hU_vars : wordVars U = S.filter (· < x) := by
      ext y; rw [mem_wordVars, wordList_freeSemigroupOfList, hmem, Finset.mem_filter]
    have hSlt_ne : (S.filter (· < x)).Nonempty := by
      rw [← hU_vars]; exact wordVars_nonempty U
    let U' := incWord (S.filter (· < x)) hSlt_ne
    have hU'_pre : beforeFirst x (wordList (incWord S hS)) = wordList U' := by
      dsimp only [U']
      rw [wordList_incWord, wordList_incWord]
      refine sort_eq_of_pairwise_lt ?_ fun y ↦ ?_
      · obtain ⟨_, suf, hsplit⟩ := beforeFirst_spec x (S.sort (· ≤ ·))
          ((Finset.mem_sort (· ≤ ·)).mpr hx)
        have hpwS : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
          simpa [wordList_incWord] using wordList_incWord_pairwise S hS
        rw [hsplit, List.pairwise_append] at hpwS
        exact hpwS.1
      · rw [Finset.mem_filter]
        have hmemS := (beforeFirst_mem_iff_lt_firstOrder (incWord S hS) x
          (by rw [wordVars_incWord]; exact hx) y)
        rw [wordList_incWord, firstOrder_incWord] at hmemS
        rw [hmemS]
        have hpwS : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
          simpa [wordList_incWord] using wordList_incWord_pairwise S hS
        constructor
        · rintro ⟨p, q, hp, hq, hpy, hqx, hpq⟩
          refine ⟨(Finset.mem_sort (· ≤ ·)).mp (hpy ▸ List.getElem_mem hp), ?_⟩
          rw [← hpy, ← hqx]
          exact List.pairwise_iff_getElem.mp hpwS p q hp hq hpq
        · rintro ⟨hyS, hyx⟩
          obtain ⟨p, hp, hpy⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hyS)
          obtain ⟨q, hq, hqx⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
          refine ⟨p, q, hp, hq, hpy, hqx, ?_⟩
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hqp
          · exact absurd (hpy.symm.trans hqx) (ne_of_lt hyx)
          · have hxy := List.pairwise_iff_getElem.mp hpwS q p hq hp hqp
            rw [hqx, hpy] at hxy
            exact absurd (lt_trans hyx hxy) (lt_irrefl y)
    have hne' : beforeFirst x (wordList (incWord S hS)) ≠ [] := by
      rw [hU'_pre]; exact wordList_ne_nil U'
    have hU'_eq : freeSemigroupOfList (beforeFirst x (wordList (incWord S hS))) hne' = U' :=
      wordList_injective (by rw [wordList_freeSemigroupOfList, hU'_pre])
    have hmaxU := isMaxPrefixWithVars_beforeFirst W x hxW hne
    have hmaxU' := isMaxPrefixWithVars_beforeFirst (incWord S hS) x
      (by rw [wordVars_incWord]; exact hx) hne'
    rw [hU'_eq] at hmaxU'
    have hcard_eq : (wordVars U).card = (wordVars U').card := by
      rw [hU_vars, wordVars_incWord]
    have hcard_pos : 1 ≤ (wordVars U).card := Finset.card_pos.mpr (wordVars_nonempty U)
    have hUU' : c U U' := lemma_4_6_maxPrefix hc hcon hcard_pos hmaxU (hcard_eq ▸ hmaxU')
    have hlo := lemma_4_7_lastOrder hc hUU'
    rw [lastOrder_eq_firstOrder_reverse, firstOrder_eq, wordList_wordReverse,
      wordList_freeSemigroupOfList, lastOrder_incWord] at hlo
    rw [hlo, List.pairwise_reverse]
    have h := wordList_incWord_pairwise (S.filter (· < x)) hSlt_ne
    rw [wordList_incWord] at h
    exact h.imp fun {a b} hab ↦ hab

/-! ### `MIN_w`, `MAX_w`, and Claims 4.14–4.16 -/

/-- Set `MIN_w` of good variables at wire `w` of `circ`. -/
noncomputable def minVars {n m : ℕ} (circ : BinSemigroupCircuit n m) (w : Wire n circ.size) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦ IsGoodVar circ w x

theorem mem_minVars_iff {n m : ℕ} (circ : BinSemigroupCircuit n m) (w : Wire n circ.size)
    (x : Fin n) : x ∈ minVars circ w ↔ IsGoodVar circ w x := by
  unfold minVars
  simp

/-- Set `MAX_w` of variables whose first occurrence in `progWireWord circ.program w` is at or
before the first occurrence of the largest good variable `max(MIN_w)` (empty if `MIN_w = ∅`). -/
noncomputable def maxVars {n m : ℕ} (circ : BinSemigroupCircuit n m) (w : Wire n circ.size) :
    Finset (Fin n) := by
  classical
  exact if h : (minVars circ w).Nonempty then
    let xk := (minVars circ w).max' h
    insert xk (beforeFirst xk (wordList (progWireWord circ.program w))).toFinset
  else
    ∅

private theorem maxVars_eq_of_nonempty {n m : ℕ} (circ : BinSemigroupCircuit n m)
    (w : Wire n circ.size) (hne : (minVars circ w).Nonempty) :
    maxVars circ w =
      insert ((minVars circ w).max' hne)
        (beforeFirst ((minVars circ w).max' hne)
          (wordList (progWireWord circ.program w))).toFinset := by
  unfold maxVars
  simp only [hne, ↓reduceDIte]

private theorem maxVars_eq_empty_of_not_nonempty {n m : ℕ} (circ : BinSemigroupCircuit n m)
    (w : Wire n circ.size) (hne : ¬ (minVars circ w).Nonempty) :
    maxVars circ w = ∅ := by
  unfold maxVars
  simp only [hne, ↓reduceDIte]

/-- **Claim 4.14**: Every good variable `x_i < x_k = max(MIN_w)` has its first occurrence strictly
before the first occurrence of `x_k` in `w`; consequently `minVars circ w ⊆ maxVars circ w`, every
element of `maxVars circ w` belongs to `Var(w)`, and `minVars circ w` is a suffix of
`maxVars circ w`. -/
theorem claim_4_14 {m n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (circ : BinSemigroupCircuit n m) (hcirc : ComputesMatrixMod circ c A hA)
    (w : Wire n circ.size) :
    minVars circ w ⊆ maxVars circ w ∧
    maxVars circ w ⊆ wordVars (progWireWord circ.program w) ∧
    (∀ a ∈ minVars circ w, ∀ b ∈ maxVars circ w, a ≤ b → b ∈ minVars circ w) := by
  by_cases hne : (minVars circ w).Nonempty
  · let xk := (minVars circ w).max' hne
    have hxk_good : IsGoodVar circ w xk :=
      (mem_minVars_iff circ w xk).mp (Finset.max'_mem (minVars circ w) hne)
    have hmax_eq : maxVars circ w =
        insert xk (beforeFirst xk (wordList (progWireWord circ.program w))).toFinset :=
      maxVars_eq_of_nonempty circ w hne
    have hsub_vars : maxVars circ w ⊆ wordVars (progWireWord circ.program w) := by
      rw [hmax_eq]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hxk_good.1
      · rw [List.mem_toFinset] at hy'
        obtain ⟨_, suf, hsplit⟩ := beforeFirst_spec xk _ ((mem_wordVars _ _).mp hxk_good.1)
        rw [mem_wordVars, hsplit]
        exact List.mem_append_left _ hy'
    have hsub_min : minVars circ w ⊆ maxVars circ w := by
      intro xi hxi
      have hxi_good : IsGoodVar circ w xi := (mem_minVars_iff circ w xi).mp hxi
      rw [hmax_eq]
      by_cases heq : xi = xk
      · subst heq; exact Finset.mem_insert_self xk _
      · apply Finset.mem_insert_of_mem
        rw [List.mem_toFinset]
        have hlt : xi < xk := lt_of_le_of_ne (Finset.le_max' (minVars circ w) xi hxi) heq
        obtain ⟨i, L, R, hL, hctx⟩ := exists_context_of_leftBoundedPath hxi_good.2
        have hcon : c (optMul L (progWireWord circ.program w) R)
            (incWord (Finset.univ.filter fun j ↦ A i j = true)
              (rowFilter_nonempty A i (hA i))) := by
          rw [hctx, ← rowWord_eq_incWord A i (hA i)]
          exact hcirc i
        have hvars_out := (stronglyNonCommutative_wordVars_eq hc hcon).trans
          (wordVars_incWord _ _)
        have hxk_in_out : xk ∈ Finset.univ.filter fun j ↦ A i j = true := by
          rw [← hvars_out, mem_wordVars, wordList_optMul]
          exact List.mem_append_left _ (List.mem_append_right _ ((mem_wordVars _ _).mp hxk_good.1))
        have hxi_in_out : xi ∈ Finset.univ.filter fun j ↦ A i j = true := by
          rw [← hvars_out, mem_wordVars, wordList_optMul]
          exact List.mem_append_left _ (List.mem_append_right _ ((mem_wordVars _ _).mp hxi_good.1))
        have hbf := (beforeFirst_con_incWord hc _ hcon hxk_in_out).1 xi
        have hxi_in_bf :
            xi ∈ beforeFirst xk (wordList (optMul L (progWireWord circ.program w) R)) :=
          hbf.mpr ⟨hxi_in_out, hlt⟩
        rw [wordList_optMul] at hxi_in_bf
        have hxk_not_L : xk ∉ optList L := by
          cases L with
          | none => simp [optList]
          | some U =>
            intro hmem
            have := hL U rfl xk ((mem_wordVars U xk).mpr hmem)
            exact absurd (lt_trans this hlt) (lt_irrefl xk)
        have hxi_not_L : xi ∉ optList L := by
          cases L with
          | none => simp [optList]
          | some U =>
            intro hmem
            exact lt_irrefl xi (hL U rfl xi ((mem_wordVars U xi).mpr hmem))
        rw [List.append_assoc, beforeFirst_append_of_notMem xk _ _ hxk_not_L,
          beforeFirst_append_of_mem xk _ _ ((mem_wordVars _ _).mp hxk_good.1),
          List.mem_append] at hxi_in_bf
        exact hxi_in_bf.resolve_left hxi_not_L
    refine ⟨hsub_min, hsub_vars, fun a ha b hb hab ↦ ?_⟩
    exact (mem_minVars_iff circ w b).mpr
      (isGoodVar_upward ((mem_minVars_iff circ w a).mp ha) (hsub_vars hb) hab)
  · have hmin0 : minVars circ w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hmax0 : maxVars circ w = ∅ := maxVars_eq_empty_of_not_nonempty circ w hne
    simp [hmin0, hmax0]

/-- **Claim 4.15**: At an internal gate `G = F * H` where `x_k = max(MIN_G)` does not occur in `F`,
no variable `a ∈ Var(F)` can lie strictly above a variable `b ∈ MAX_H` without belonging to
`MAX_H`. -/
theorem claim_4_15 {m n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (circ : BinSemigroupCircuit n m) (hcirc : ComputesMatrixMod circ c A hA)
    (g : Fin circ.size) (hneG : (minVars circ (.gate g)).Nonempty)
    (hnotF : (minVars circ (.gate g)).max' hneG ∉
      wordVars (progWireWord circ.program
        (liftWire (le_of_lt g.isLt) (progGateLeft circ.program g)))) :
    let wF := liftWire (le_of_lt g.isLt) (progGateLeft circ.program g)
    let wH := liftWire (le_of_lt g.isLt) (progGateRight circ.program g)
    ∀ a ∈ wordVars (progWireWord circ.program wF),
      ∀ b ∈ maxVars circ wH, b < a → a ∈ maxVars circ wH := by
  dsimp only
  let wF := liftWire (le_of_lt g.isLt) (progGateLeft circ.program g)
  let wH := liftWire (le_of_lt g.isLt) (progGateRight circ.program g)
  let xk := (minVars circ (.gate g)).max' hneG
  have hxk_goodG : IsGoodVar circ (.gate g) xk :=
    (mem_minVars_iff circ (.gate g) xk).mp (Finset.max'_mem (minVars circ (.gate g)) hneG)
  have hG_mul : progWireWord circ.program (.gate g) =
      progWireWord circ.program wF * progWireWord circ.program wH :=
    progWireWord_gate circ.program g
  have hxk_inH : xk ∈ wordVars (progWireWord circ.program wH) := by
    have h1 := hxk_goodG.1
    rw [hG_mul, wordVars_mul] at h1
    exact (Finset.mem_union.mp h1).resolve_left hnotF
  have hF_lt_xk : ∀ y ∈ wordVars (progWireWord circ.program wF), y < xk := by
    intro y hy
    have hyG : y ∈ wordVars (progWireWord circ.program (.gate g)) := by
      rw [hG_mul, wordVars_mul]; exact Finset.mem_union_left _ hy
    by_contra hge
    have hle : xk ≤ y := not_lt.mp hge
    have hy_good : IsGoodVar circ (.gate g) y := isGoodVar_upward hxk_goodG hyG hle
    have hy_le : y ≤ xk := Finset.le_max' (minVars circ (.gate g)) y
      ((mem_minVars_iff circ (.gate g) y).mpr hy_good)
    have heq : y = (minVars circ (.gate g)).max' hneG := le_antisymm hy_le hle
    exact hnotF (heq ▸ hy)
  have hxk_goodH : IsGoodVar circ wH xk :=
    ⟨hxk_inH, .rightChild g xk hF_lt_xk hxk_goodG.2⟩
  have hneH : (minVars circ wH).Nonempty :=
    ⟨xk, (mem_minVars_iff circ wH xk).mpr hxk_goodH⟩
  have hmaxH_eq : (minVars circ wH).max' hneH = xk := by
    apply le_antisymm
    · apply Finset.max'_le
      intro z hz
      have hz_var : z ∈ wordVars (progWireWord circ.program wH) :=
        ((mem_minVars_iff circ wH z).mp hz).1
      have hzG : z ∈ wordVars (progWireWord circ.program (.gate g)) := by
        rw [hG_mul, wordVars_mul]; exact Finset.mem_union_right _ hz_var
      by_contra hgt
      have hz_goodG := isGoodVar_upward hxk_goodG hzG (le_of_lt (not_le.mp hgt))
      have hz_le := Finset.le_max' (minVars circ (.gate g)) z
        ((mem_minVars_iff circ (.gate g) z).mpr hz_goodG)
      exact hgt hz_le
    · exact Finset.le_max' (minVars circ wH) xk ((mem_minVars_iff circ wH xk).mpr hxk_goodH)
  have hmaxVarsH : maxVars circ wH =
      insert xk (beforeFirst xk (wordList (progWireWord circ.program wH))).toFinset := by
    rw [maxVars_eq_of_nonempty circ wH hneH, hmaxH_eq]
  intro a ha b hb hba
  have ha_lt : a < xk := hF_lt_xk a ha
  have hb_lt : b < xk := lt_trans hba ha_lt
  have hb_bfH : b ∈ beforeFirst xk (wordList (progWireWord circ.program wH)) := by
    change b ∈ maxVars circ wH at hb
    rw [hmaxVarsH] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd hb_lt (lt_irrefl _)
    · exact List.mem_toFinset.mp hb'
  by_contra ha_not
  have ha_not_bfH : a ∉ beforeFirst xk (wordList (progWireWord circ.program wH)) := by
    intro hm
    apply ha_not
    change a ∈ maxVars circ wH
    rw [hmaxVarsH]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm)
  obtain ⟨i, L, R, hL, hctx⟩ := exists_context_of_leftBoundedPath hxk_goodG.2
  have hcon : c (optMul L (progWireWord circ.program (.gate g)) R)
      (incWord (Finset.univ.filter fun j ↦ A i j = true) (rowFilter_nonempty A i (hA i))) := by
    rw [hctx, ← rowWord_eq_incWord A i (hA i)]
    exact hcirc i
  have hvars_out := (stronglyNonCommutative_wordVars_eq hc hcon).trans (wordVars_incWord _ _)
  have hxk_in_out : xk ∈ Finset.univ.filter fun j ↦ A i j = true := by
    rw [← hvars_out, mem_wordVars, wordList_optMul]
    exact List.mem_append_left _ (List.mem_append_right _ ((mem_wordVars _ _).mp hxk_goodG.1))
  have hpw := (beforeFirst_con_incWord hc _ hcon hxk_in_out).2
  have hxk_not_L : xk ∉ optList L := by
    cases L with
    | none => simp [optList]
    | some U => intro hm; exact lt_irrefl xk (hL U rfl xk ((mem_wordVars U xk).mpr hm))
  have hbf_split : beforeFirst xk (wordList (optMul L (progWireWord circ.program (.gate g)) R)) =
      (optList L ++ wordList (progWireWord circ.program wF)) ++
        beforeFirst xk (wordList (progWireWord circ.program wH)) := by
    rw [wordList_optMul, hG_mul, wordList_mul]
    have hnot_LF : xk ∉ optList L ++ wordList (progWireWord circ.program wF) := by
      rw [List.mem_append, not_or]
      exact ⟨hxk_not_L, fun hm ↦ hnotF ((mem_wordVars _ _).mpr hm)⟩
    have hassoc : optList L ++
        (wordList (progWireWord circ.program wF) ++ wordList (progWireWord circ.program wH)) ++
        optList R =
        (optList L ++ wordList (progWireWord circ.program wF)) ++
        (wordList (progWireWord circ.program wH) ++ optList R) := by
      simp [List.append_assoc]
    rw [hassoc, beforeFirst_append_of_notMem xk _ _ hnot_LF,
      beforeFirst_append_of_mem xk _ _ ((mem_wordVars _ _).mp hxk_inH)]
  rw [hbf_split, List.reverse_append, listFirstOrder_append] at hpw
  have hb_in : b ∈ listFirstOrder
      (beforeFirst xk (wordList (progWireWord circ.program wH))).reverse := by
    rw [mem_listFirstOrder, List.mem_reverse]; exact hb_bfH
  have ha_in : a ∈ (listFirstOrder (optList L ++
      wordList (progWireWord circ.program wF)).reverse).filter
      (fun z ↦
        decide (z ∉ (beforeFirst xk (wordList (progWireWord circ.program wH))).reverse)) := by
    rw [List.mem_filter, mem_listFirstOrder, List.mem_reverse, List.mem_append, decide_eq_true_eq,
      List.mem_reverse]
    exact ⟨Or.inr ((mem_wordVars _ _).mp ha), ha_not_bfH⟩
  have hgt : b > a := pairwise_rel_of_append hpw hb_in ha_in
  exact absurd (lt_trans hba hgt) (lt_irrefl b)

/-- **Claim 4.16** (strengthened to all of `Var(G) = Var(F) ∪ Var(H)`): at an internal gate
`G = F * H` where `MIN_G ∩ Var(F)` is nonempty with largest element `x_l = max(MIN_F)`, no variable
`b ∈ Var(G)` satisfying `c_0 < b < x_l` for some `c_0 ∈ MAX_F` can be omitted from `MAX_F`. -/
theorem claim_4_16 {m n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (circ : BinSemigroupCircuit n m) (hcirc : ComputesMatrixMod circ c A hA)
    (g : Fin circ.size)
    (hneGF : (minVars circ (.gate g) ∩
      wordVars (progWireWord circ.program
        (liftWire (le_of_lt g.isLt) (progGateLeft circ.program g)))).Nonempty) :
    let wF := liftWire (le_of_lt g.isLt) (progGateLeft circ.program g)
    ∃ hneF : (minVars circ wF).Nonempty,
      let xl := (minVars circ wF).max' hneF
      xl ∈ minVars circ (.gate g) ∧
      (∀ y ∈ wordVars (progWireWord circ.program wF), y ≤ xl) ∧
      (∀ c0 ∈ maxVars circ wF, ∀ b ∈ wordVars (progWireWord circ.program (.gate g)),
        c0 < b → b < xl → b ∈ maxVars circ wF) := by
  dsimp only
  let wF := liftWire (le_of_lt g.isLt) (progGateLeft circ.program g)
  let wH := liftWire (le_of_lt g.isLt) (progGateRight circ.program g)
  have hG_mul : progWireWord circ.program (.gate g) =
      progWireWord circ.program wF * progWireWord circ.program wH :=
    progWireWord_gate circ.program g
  have hGF_sub_minF : minVars circ (.gate g) ∩ wordVars (progWireWord circ.program wF) ⊆
      minVars circ wF := by
    intro y hy
    rw [Finset.mem_inter] at hy
    exact (mem_minVars_iff circ wF y).mpr
      ⟨hy.2, .leftChild g y ((mem_minVars_iff circ (.gate g) y).mp hy.1).2⟩
  have hneF : (minVars circ wF).Nonempty := hneGF.mono hGF_sub_minF
  let xl := (minVars circ wF).max' hneF
  obtain ⟨x0, hx0⟩ := hneGF
  have hx0_goodG : IsGoodVar circ (.gate g) x0 :=
    (mem_minVars_iff circ (.gate g) x0).mp (Finset.mem_inter.mp hx0).1
  have hx0_le_xl : x0 ≤ xl := Finset.le_max' (minVars circ wF) x0 (hGF_sub_minF hx0)
  have hxl_varF : xl ∈ wordVars (progWireWord circ.program wF) :=
    ((mem_minVars_iff circ wF xl).mp (Finset.max'_mem (minVars circ wF) hneF)).1
  have hxl_goodG : IsGoodVar circ (.gate g) xl :=
    isGoodVar_upward hx0_goodG
      (by rw [hG_mul, wordVars_mul]; exact Finset.mem_union_left _ hxl_varF) hx0_le_xl
  have hF_le_xl : ∀ y ∈ wordVars (progWireWord circ.program wF), y ≤ xl := by
    intro y hy
    by_contra hgt
    have hy_goodF : IsGoodVar circ wF y :=
      isGoodVar_upward ((mem_minVars_iff circ wF xl).mp (Finset.max'_mem (minVars circ wF) hneF))
        hy (le_of_lt (not_le.mp hgt))
    have hy_le := Finset.le_max' (minVars circ wF) y ((mem_minVars_iff circ wF y).mpr hy_goodF)
    exact hgt hy_le
  have hmaxVarsF : maxVars circ wF =
      insert xl (beforeFirst xl (wordList (progWireWord circ.program wF))).toFinset :=
    maxVars_eq_of_nonempty circ wF hneF
  refine ⟨hneF, (mem_minVars_iff circ (.gate g) xl).mpr hxl_goodG, hF_le_xl,
    fun c0 hc0 b hb hc0b hbxl ↦ ?_⟩
  by_contra hb_not
  have hc0_bfF : c0 ∈ beforeFirst xl (wordList (progWireWord circ.program wF)) := by
    change c0 ∈ maxVars circ wF at hc0
    rw [hmaxVarsF] at hc0
    rcases Finset.mem_insert.mp hc0 with rfl | hc0'
    · exact absurd (lt_trans hc0b hbxl) (lt_irrefl _)
    · exact List.mem_toFinset.mp hc0'
  have hb_not_bfF : b ∉ beforeFirst xl (wordList (progWireWord circ.program wF)) := by
    intro hm
    apply hb_not
    change b ∈ maxVars circ wF
    rw [hmaxVarsF]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm)
  obtain ⟨i, L, R, hL, hctx⟩ := exists_context_of_leftBoundedPath hxl_goodG.2
  have hcon : c (optMul L (progWireWord circ.program (.gate g)) R)
      (incWord (Finset.univ.filter fun j ↦ A i j = true) (rowFilter_nonempty A i (hA i))) := by
    rw [hctx, ← rowWord_eq_incWord A i (hA i)]
    exact hcirc i
  have hvars_out := (stronglyNonCommutative_wordVars_eq hc hcon).trans (wordVars_incWord _ _)
  have hxl_in_out : xl ∈ Finset.univ.filter fun j ↦ A i j = true := by
    rw [← hvars_out, mem_wordVars, wordList_optMul]
    exact List.mem_append_left _ (List.mem_append_right _ ((mem_wordVars _ _).mp hxl_goodG.1))
  have hb_in_out : b ∈ Finset.univ.filter fun j ↦ A i j = true := by
    rw [← hvars_out, mem_wordVars, wordList_optMul]
    exact List.mem_append_left _ (List.mem_append_right _ ((mem_wordVars _ _).mp hb))
  have hxl_not_L : xl ∉ optList L := by
    cases L with
    | none => simp [optList]
    | some U => intro hm; exact lt_irrefl xl (hL U rfl xl ((mem_wordVars U xl).mpr hm))
  have hbf_split : beforeFirst xl (wordList (optMul L (progWireWord circ.program (.gate g)) R)) =
      optList L ++ beforeFirst xl (wordList (progWireWord circ.program wF)) := by
    rw [wordList_optMul, hG_mul, wordList_mul, List.append_assoc, List.append_assoc,
      beforeFirst_append_of_notMem xl _ _ hxl_not_L,
      beforeFirst_append_of_mem xl _ _ ((mem_wordVars _ _).mp hxl_varF)]
  obtain ⟨hbf_mem, hpw⟩ := beforeFirst_con_incWord hc _ hcon hxl_in_out
  have hb_in_bf :
      b ∈ beforeFirst xl (wordList (optMul L (progWireWord circ.program (.gate g)) R)) :=
    (hbf_mem b).mpr ⟨hb_in_out, hbxl⟩
  rw [hbf_split, List.mem_append] at hb_in_bf
  have hb_in_L : b ∈ optList L := hb_in_bf.resolve_right hb_not_bfF
  rw [hbf_split, List.reverse_append, listFirstOrder_append] at hpw
  have hc0_in : c0 ∈ listFirstOrder
      (beforeFirst xl (wordList (progWireWord circ.program wF))).reverse := by
    rw [mem_listFirstOrder, List.mem_reverse]; exact hc0_bfF
  have hb_in : b ∈ (listFirstOrder (optList L).reverse).filter
      (fun z ↦
        decide (z ∉ (beforeFirst xl (wordList (progWireWord circ.program wF))).reverse)) := by
    rw [List.mem_filter, mem_listFirstOrder, List.mem_reverse, decide_eq_true_eq, List.mem_reverse]
    exact ⟨hb_in_L, hb_not_bfF⟩
  have hgt : c0 > b := pairwise_rel_of_append hpw hc0_in hb_in
  exact absurd (lt_trans hc0b hgt) (lt_irrefl c0)

/-! ## Lemma 4.12: General Binary Circuits to Increasing Binary Circuits -/

/-- **Lemma 4.12**: Any binary circuit `circ` computing `A x` modulo an idempotent strongly
non-commutative congruence `c` can be transformed into an increasing binary circuit `circ'` of size
`≤ circ.size` computing `A x` modulo `c`. -/
theorem lemma_4_12 {m n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) (hidem : IsIdempotentCon c)
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (circ : BinSemigroupCircuit n m) (hcirc : ComputesMatrixMod circ c A hA) :
    ∃ circ' : BinSemigroupCircuit n m,
      circ'.size ≤ circ.size ∧
      IsIncreasingCircuit c circ' ∧
      ComputesMatrixMod circ' c A hA := by
  classical
  have hstep : ∀ (k : ℕ) (hk : k ≤ circ.size),
      ∃ (s' : ℕ) (p' : Program semigroupBinarySig n s'),
        s' ≤ k ∧
        IsIncreasingProg c p' ∧
        ∀ w : Wire n k,
          let w' := liftWire hk w
          (minVars circ w').Nonempty →
          ∃ (P : Finset (Fin n)) (hP : P.Nonempty) (u : Wire n s'),
            minVars circ w' ⊆ P ∧
            P ⊆ maxVars circ w' ∧
            (∀ a ∈ P, ∀ b ∈ maxVars circ w', a ≤ b → b ∈ P) ∧
            c (progWireWord p' u) (incWord P hP) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨0, .empty, le_refl 0, fun u ↦ ?_, fun w hne ↦ ?_⟩
      · cases u with
        | input j =>
          exact ⟨{j}, Finset.singleton_nonempty j,
            by rw [progWireWord_input, incWord_of_singleton]; exact c.refl _⟩
        | gate g => exact g.elim0
      · cases w with
        | gate g => exact g.elim0
        | input j =>
          have hsub := claim_4_14 hc A hA circ hcirc (.input j)
          have hvars : wordVars (progWireWord circ.program (.input j)) = {j} := by
            rw [progWireWord_input, wordVars_of]
          have hmax_eq : maxVars circ (.input j) = {j} := by
            apply Finset.Subset.antisymm (hvars ▸ hsub.2.1)
            obtain ⟨x, hx⟩ := hne
            have hx' : x = j := Finset.mem_singleton.mp (hvars ▸ hsub.2.1 (hsub.1 hx))
            exact Finset.singleton_subset_iff.mpr (hx' ▸ hsub.1 hx)
          refine ⟨{j}, Finset.singleton_nonempty j, .input j, hmax_eq ▸ hsub.1,
            hmax_eq ▸ Finset.Subset.refl _, fun _ _ b hb _ ↦ hmax_eq ▸ hb, ?_⟩
          rw [progWireWord_input, incWord_of_singleton]; exact c.refl _
    | succ k ih =>
      intro hk
      obtain ⟨s', p', hs', hinc_p', hcov⟩ := ih (Nat.le_of_succ_le hk)
      let g : Fin circ.size := ⟨k, hk⟩
      let wG : Wire n circ.size := .gate g
      let wF0 : Wire n k := progGateLeft circ.program g
      let wH0 : Wire n k := progGateRight circ.program g
      let wF : Wire n circ.size := liftWire (le_of_lt g.isLt) wF0
      let wH : Wire n circ.size := liftWire (le_of_lt g.isLt) wH0
      have hG_mul : progWireWord circ.program wG =
          progWireWord circ.program wF * progWireWord circ.program wH :=
        progWireWord_gate circ.program g
      have hfinish : ∀ (s'' : ℕ) (p'' : Program semigroupBinarySig n s''),
          s'' ≤ k + 1 → IsIncreasingProg c p'' →
          (∃ emb : Wire n s' → Wire n s'', ∀ u, progWireWord p'' (emb u) = progWireWord p' u) →
          ((minVars circ wG).Nonempty →
            ∃ (P : Finset (Fin n)) (hP : P.Nonempty) (u : Wire n s''),
              minVars circ wG ⊆ P ∧ P ⊆ maxVars circ wG ∧
              (∀ a ∈ P, ∀ b ∈ maxVars circ wG, a ≤ b → b ∈ P) ∧
              c (progWireWord p'' u) (incWord P hP)) →
          ∃ (s'' : ℕ) (p'' : Program semigroupBinarySig n s''),
            s'' ≤ k + 1 ∧ IsIncreasingProg c p'' ∧
            ∀ w : Wire n (k + 1),
              let w' := liftWire hk w
              (minVars circ w').Nonempty →
              ∃ (P : Finset (Fin n)) (hP : P.Nonempty) (u : Wire n s''),
                minVars circ w' ⊆ P ∧ P ⊆ maxVars circ w' ∧
                (∀ a ∈ P, ∀ b ∈ maxVars circ w', a ≤ b → b ∈ P) ∧
                c (progWireWord p'' u) (incWord P hP) := by
        intro s'' p'' hs'' hinc'' ⟨emb, hemb⟩ hG_wit
        refine ⟨s'', p'', hs'', hinc'', fun w hne ↦ ?_⟩
        cases w with
        | input j =>
          obtain ⟨P, hP, u, h1, h2, h3, h4⟩ := hcov (.input j) hne
          exact ⟨P, hP, emb u, h1, h2, h3, by rw [hemb u]; exact h4⟩
        | gate g0 =>
          refine Fin.lastCases ?_ ?_ g0 hne
          · intro hneG
            exact hG_wit hneG
          · intro g' hne'
            obtain ⟨P, hP, u, h1, h2, h3, h4⟩ := hcov (.gate g') hne'
            exact ⟨P, hP, emb u, h1, h2, h3, by rw [hemb u]; exact h4⟩
      by_cases hneG : (minVars circ wG).Nonempty
      · let xk := (minVars circ wG).max' hneG
        have hxk_goodG : IsGoodVar circ wG xk :=
          (mem_minVars_iff circ wG xk).mp (Finset.max'_mem (minVars circ wG) hneG)
        by_cases hxk_inF : xk ∈ wordVars (progWireWord circ.program wF)
        · have hxk_goodF : IsGoodVar circ wF xk := ⟨hxk_inF, .leftChild g xk hxk_goodG.2⟩
          have hneF : (minVars circ wF).Nonempty :=
            ⟨xk, (mem_minVars_iff circ wF xk).mpr hxk_goodF⟩
          have hmaxF_eq : (minVars circ wF).max' hneF = xk := by
            apply le_antisymm
            · apply Finset.max'_le; intro z hz
              have hzG : z ∈ wordVars (progWireWord circ.program wG) := by
                rw [hG_mul, wordVars_mul]
                exact Finset.mem_union_left _ ((mem_minVars_iff circ wF z).mp hz).1
              by_contra hgt
              have hz_goodG := isGoodVar_upward hxk_goodG hzG (le_of_lt (not_le.mp hgt))
              exact hgt (Finset.le_max' (minVars circ wG) z
                ((mem_minVars_iff circ wG z).mpr hz_goodG))
            · exact Finset.le_max' (minVars circ wF) xk
                ((mem_minVars_iff circ wF xk).mpr hxk_goodF)
          have hmaxVars_eq : maxVars circ wF = maxVars circ wG := by
            rw [maxVars_eq_of_nonempty circ wF hneF, maxVars_eq_of_nonempty circ wG hneG,
              hmaxF_eq]
            change insert xk (beforeFirst xk (wordList (progWireWord circ.program wF))).toFinset =
              insert xk (beforeFirst xk (wordList (progWireWord circ.program wG))).toFinset
            rw [hG_mul, wordList_mul,
              beforeFirst_append_of_mem xk _ _ ((mem_wordVars _ _).mp hxk_inF)]
          have hminG_sub_F : minVars circ wG ⊆ minVars circ wF := by
            intro x hx
            have hx_maxG := (claim_4_14 hc A hA circ hcirc wG).1 hx
            have hx_maxF : x ∈ maxVars circ wF := hmaxVars_eq.symm ▸ hx_maxG
            have hx_varF := (claim_4_14 hc A hA circ hcirc wF).2.1 hx_maxF
            exact (mem_minVars_iff circ wF x).mpr
              ⟨hx_varF, .leftChild g x ((mem_minVars_iff circ wG x).mp hx).2⟩
          obtain ⟨PF, hPF, uF, h1, h2, h3, h4⟩ := hcov wF0 hneF
          exact hfinish s' p' (by omega) hinc_p' ⟨id, fun _ ↦ rfl⟩ fun _ ↦
            ⟨PF, hPF, uF, hminG_sub_F.trans h1, hmaxVars_eq ▸ h2,
              fun a ha b hb hab ↦ h3 a ha b (hmaxVars_eq.symm ▸ hb) hab, h4⟩
        · have hF_lt_xk : ∀ y ∈ wordVars (progWireWord circ.program wF), y < xk := by
            intro y hy
            have hyG : y ∈ wordVars (progWireWord circ.program wG) := by
              rw [hG_mul, wordVars_mul]; exact Finset.mem_union_left _ hy
            by_contra hge
            have hle := not_lt.mp hge
            have hy_good := isGoodVar_upward hxk_goodG hyG hle
            have hy_le := Finset.le_max' (minVars circ wG) y
              ((mem_minVars_iff circ wG y).mpr hy_good)
            have heq : y = xk := le_antisymm hy_le hle
            exact hxk_inF (heq ▸ hy)
          have hxk_inH : xk ∈ wordVars (progWireWord circ.program wH) := by
            have h1 := hxk_goodG.1
            rw [hG_mul, wordVars_mul] at h1
            exact (Finset.mem_union.mp h1).resolve_left hxk_inF
          have hxk_goodH : IsGoodVar circ wH xk :=
            ⟨hxk_inH, .rightChild g xk hF_lt_xk hxk_goodG.2⟩
          have hneH : (minVars circ wH).Nonempty :=
            ⟨xk, (mem_minVars_iff circ wH xk).mpr hxk_goodH⟩
          have hmaxH_eq : (minVars circ wH).max' hneH = xk := by
            apply le_antisymm
            · apply Finset.max'_le; intro z hz
              have hzG : z ∈ wordVars (progWireWord circ.program wG) := by
                rw [hG_mul, wordVars_mul]
                exact Finset.mem_union_right _ ((mem_minVars_iff circ wH z).mp hz).1
              by_contra hgt
              have hz_goodG := isGoodVar_upward hxk_goodG hzG (le_of_lt (not_le.mp hgt))
              exact hgt (Finset.le_max' (minVars circ wG) z
                ((mem_minVars_iff circ wG z).mpr hz_goodG))
            · exact Finset.le_max' (minVars circ wH) xk
                ((mem_minVars_iff circ wH xk).mpr hxk_goodH)
          have hmaxG_eq : maxVars circ wG =
              wordVars (progWireWord circ.program wF) ∪ maxVars circ wH := by
            rw [maxVars_eq_of_nonempty circ wG hneG, maxVars_eq_of_nonempty circ wH hneH,
              hmaxH_eq]
            change insert xk (beforeFirst xk (wordList (progWireWord circ.program wG))).toFinset =
              wordVars (progWireWord circ.program wF) ∪
                insert xk (beforeFirst xk (wordList (progWireWord circ.program wH))).toFinset
            rw [hG_mul, wordList_mul,
              beforeFirst_append_of_notMem xk _ _ (fun hm ↦ hxk_inF ((mem_wordVars _ _).mpr hm))]
            ext y
            simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, Finset.mem_union,
              mem_wordVars]
            tauto
          have h415 := claim_4_15 hc A hA circ hcirc g hneG hxk_inF
          have hminG_notF_to_H : ∀ x ∈ minVars circ wG,
              x ∉ wordVars (progWireWord circ.program wF) → x ∈ minVars circ wH := by
            intro x hx hxF
            have hx_goodG := (mem_minVars_iff circ wG x).mp hx
            have hx_inH : x ∈ wordVars (progWireWord circ.program wH) := by
              have h1 := hx_goodG.1
              rw [hG_mul, wordVars_mul] at h1
              exact (Finset.mem_union.mp h1).resolve_left hxF
            have hF_lt_x : ∀ y ∈ wordVars (progWireWord circ.program wF), y < x := by
              intro y hy
              obtain ⟨i, L, R, hL, hctx⟩ := exists_context_of_leftBoundedPath hx_goodG.2
              have hcon : c (optMul L (progWireWord circ.program wG) R)
                  (incWord (Finset.univ.filter fun j ↦ A i j = true)
                    (rowFilter_nonempty A i (hA i))) := by
                rw [hctx, ← rowWord_eq_incWord A i (hA i)]; exact hcirc i
              have hvars_out := (stronglyNonCommutative_wordVars_eq hc hcon).trans
                (wordVars_incWord _ _)
              have hx_in_out : x ∈ Finset.univ.filter fun j ↦ A i j = true := by
                rw [← hvars_out, mem_wordVars, wordList_optMul]
                exact List.mem_append_left _
                  (List.mem_append_right _ ((mem_wordVars _ _).mp hx_goodG.1))
              have hx_not_L : x ∉ optList L := by
                cases L with
                | none => simp [optList]
                | some U => intro hm; exact lt_irrefl x (hL U rfl x ((mem_wordVars U x).mpr hm))
              have hy_in_bf :
                  y ∈ beforeFirst x (wordList (optMul L (progWireWord circ.program wG) R)) := by
                rw [wordList_optMul, hG_mul, wordList_mul]
                have hnot_LF : x ∉ optList L ++ wordList (progWireWord circ.program wF) := by
                  rw [List.mem_append, not_or]
                  exact ⟨hx_not_L, fun hm ↦ hxF ((mem_wordVars _ _).mpr hm)⟩
                have hassoc : optList L ++
                    (wordList (progWireWord circ.program wF) ++
                      wordList (progWireWord circ.program wH)) ++
                    optList R =
                    (optList L ++ wordList (progWireWord circ.program wF)) ++
                    (wordList (progWireWord circ.program wH) ++ optList R) := by
                  simp [List.append_assoc]
                rw [hassoc, beforeFirst_append_of_notMem x _ _ hnot_LF]
                exact List.mem_append_left _ (List.mem_append_right _ ((mem_wordVars _ _).mp hy))
              exact ((beforeFirst_con_incWord hc _ hcon hx_in_out).1 y |>.mp hy_in_bf).2
            exact (mem_minVars_iff circ wH x).mpr ⟨hx_inH, .rightChild g x hF_lt_x hx_goodG.2⟩
          obtain ⟨PH, hPH, uH, hH1, hH2, hH3, hH4⟩ := hcov wH0 hneH
          have hPH_suf_G : ∀ a ∈ PH, ∀ b ∈ maxVars circ wG, a ≤ b → b ∈ PH := by
            intro a ha b hb hab
            rw [hmaxG_eq] at hb
            rcases Finset.mem_union.mp hb with hbF | hbH
            · by_cases heq : a = b
              · exact heq ▸ ha
              · exact hH3 a ha b (h415 b hbF a (hH2 ha) (lt_of_le_of_ne hab heq)) hab
            · exact hH3 a ha b hbH hab
          by_cases hneGF : (minVars circ wG ∩ wordVars (progWireWord circ.program wF)).Nonempty
          · obtain ⟨hneF, hxl_inG, hF_le_xl, h416⟩ := claim_4_16 hc A hA circ hcirc g hneGF
            let xl := (minVars circ wF).max' hneF
            obtain ⟨PF, hPF, uF, hF1, hF2, hF3, hF4⟩ := hcov wF0 hneF
            have hminG_sub_U : minVars circ wG ⊆ PF ∪ PH := by
              intro x hx
              by_cases hxF : x ∈ wordVars (progWireWord circ.program wF)
              · exact Finset.mem_union_left PH (hF1 ((mem_minVars_iff circ wF x).mpr
                  ⟨hxF, .leftChild g x ((mem_minVars_iff circ wG x).mp hx).2⟩))
              · exact Finset.mem_union_right PF (hH1 (hminG_notF_to_H x hx hxF))
            by_cases hsubFH : PF ⊆ PH
            · exact hfinish s' p' (by omega) hinc_p' ⟨id, fun _ ↦ rfl⟩ fun _ ↦
                ⟨PH, hPH, uH,
                  hminG_sub_U.trans (Finset.union_subset hsubFH (Finset.Subset.refl _)),
                  hH2.trans (hmaxG_eq ▸ Finset.subset_union_right), hPH_suf_G, hH4⟩
            · let fmin := PF.min' hPF
              let hmin := PH.min' hPH
              have hfmin_lt : fmin < hmin := by
                by_contra hge
                have hle : hmin ≤ fmin := not_lt.mp hge
                apply hsubFH
                intro a ha
                have hha : hmin ≤ a := le_trans hle (Finset.min'_le PF a ha)
                have ha_inF : a ∈ wordVars (progWireWord circ.program wF) :=
                  (claim_4_14 hc A hA circ hcirc wF).2.1 (hF2 ha)
                exact hPH_suf_G hmin (Finset.min'_mem PH hPH) a
                  (hmaxG_eq ▸ Finset.mem_union_left _ ha_inF) hha
              have hmatched : IsMatched PF PH := by
                intro a ha b hb hba
                have ha_varF : a ∈ wordVars (progWireWord circ.program wF) :=
                  (claim_4_14 hc A hA circ hcirc wF).2.1 (hF2 ha)
                have hb_varH : b ∈ wordVars (progWireWord circ.program wH) :=
                  (claim_4_14 hc A hA circ hcirc wH).2.1 (hH2 hb)
                have ha_in_PH : a ∈ PH :=
                  hH3 b hb a (h415 a ha_varF b (hH2 hb) hba) (le_of_lt hba)
                have hb_lt_xl : b < xl := lt_of_lt_of_le hba (hF_le_xl a ha_varF)
                have hfmin_lt_b : fmin < b := lt_of_lt_of_le hfmin_lt (Finset.min'_le PH b hb)
                have hb_varG : b ∈ wordVars (progWireWord circ.program wG) := by
                  rw [hG_mul, wordVars_mul]; exact Finset.mem_union_right _ hb_varH
                have hb_maxF : b ∈ maxVars circ wF :=
                  h416 fmin (hF2 (Finset.min'_mem PF hPF)) b hb_varG hfmin_lt_b hb_lt_xl
                have hb_in_PF : b ∈ PF :=
                  hF3 fmin (Finset.min'_mem PF hPF) b hb_maxF (le_of_lt hfmin_lt_b)
                exact ⟨hb_in_PF, ha_in_PH⟩
              let newWires : Fin 2 → Wire n s' := fun i ↦ if i.val = 0 then uF else uH
              let newLine : Line semigroupBinarySig n s' := ⟨.mul, newWires⟩
              have hU_con : c (progWireWord (p'.gate newLine) (.gate (Fin.last s')))
                  (incWord (PF ∪ PH) (hPF.mono Finset.subset_union_left)) := by
                rw [progWireWord_gate_last p' newWires]
                exact c.trans (c.mul hF4 hH4) (incWord_mul_idem hidem hPF hPH hmatched)
              have hinc'' : IsIncreasingProg c (p'.gate newLine) := by
                intro u
                cases u with
                | input j =>
                  exact ⟨{j}, Finset.singleton_nonempty j,
                    by rw [progWireWord_input, incWord_of_singleton]; exact c.refl _⟩
                | gate g0 =>
                  refine Fin.lastCases ?_ ?_ g0
                  · exact ⟨PF ∪ PH, hPF.mono Finset.subset_union_left, hU_con⟩
                  · intro g'
                    obtain ⟨S, hS, hcon⟩ := hinc_p' (.gate g')
                    refine ⟨S, hS, ?_⟩
                    change c (progWireWord (p'.gate newLine) (Wire.gate g').castSucc) (incWord S hS)
                    rwa [progWireWord_gate_castSucc]
              refine hfinish (s' + 1) (p'.gate newLine) (by omega) hinc''
                ⟨Wire.castSucc, fun u ↦ progWireWord_gate_castSucc p' newLine u⟩ fun _ ↦
                ⟨PF ∪ PH, hPF.mono Finset.subset_union_left, .gate (Fin.last s'),
                  hminG_sub_U, ?_, ?_, hU_con⟩
              · rw [hmaxG_eq]
                exact Finset.union_subset
                  (hF2.trans ((claim_4_14 hc A hA circ hcirc wF).2.1.trans
                    Finset.subset_union_left))
                  (hH2.trans Finset.subset_union_right)
              · intro a ha b hb hab
                rcases Finset.mem_union.mp ha with haF | haH
                · by_cases hbx : b < xl
                  · have hfmin_le_a : fmin ≤ a := Finset.min'_le PF a haF
                    by_cases heq : fmin = b
                    · exact Finset.mem_union_left PH (heq ▸ Finset.min'_mem PF hPF)
                    · have hb_varG : b ∈ wordVars (progWireWord circ.program wG) :=
                        (claim_4_14 hc A hA circ hcirc wG).2.1 hb
                      have hb_maxF : b ∈ maxVars circ wF :=
                        h416 fmin (hF2 (Finset.min'_mem PF hPF)) b hb_varG
                          (lt_of_le_of_ne (le_trans hfmin_le_a hab) heq) hbx
                      exact Finset.mem_union_left PH
                        (hF3 fmin (Finset.min'_mem PF hPF) b hb_maxF (le_trans hfmin_le_a hab))
                  · by_cases hb_eq : b = xl
                    · exact Finset.mem_union_left PH
                        (hF1 (hb_eq ▸ Finset.max'_mem (minVars circ wF) hneF))
                    · have hxl_lt_b : xl < b := lt_of_le_of_ne (not_lt.mp hbx) (Ne.symm hb_eq)
                      have hb_varG : b ∈ wordVars (progWireWord circ.program wG) :=
                        (claim_4_14 hc A hA circ hcirc wG).2.1 hb
                      have hb_goodG : IsGoodVar circ wG b :=
                        isGoodVar_upward ((mem_minVars_iff circ wG xl).mp hxl_inG) hb_varG
                          (le_of_lt hxl_lt_b)
                      have hb_notF : b ∉ wordVars (progWireWord circ.program wF) :=
                        fun hm ↦ absurd (hF_le_xl b hm) (not_le.mpr hxl_lt_b)
                      exact Finset.mem_union_right PF (hH1 (hminG_notF_to_H b
                        ((mem_minVars_iff circ wG b).mpr hb_goodG) hb_notF))
                · exact Finset.mem_union_right PF (hPH_suf_G a haH b hb hab)
          · rw [Finset.not_nonempty_iff_eq_empty] at hneGF
            have hminG_sub_H : minVars circ wG ⊆ minVars circ wH := by
              intro x hx
              have hxnotF : x ∉ wordVars (progWireWord circ.program wF) := by
                intro hm
                have : x ∈ minVars circ wG ∩ wordVars (progWireWord circ.program wF) :=
                  Finset.mem_inter.mpr ⟨hx, hm⟩
                rw [hneGF] at this; exact Finset.notMem_empty x this
              exact hminG_notF_to_H x hx hxnotF
            exact hfinish s' p' (by omega) hinc_p' ⟨id, fun _ ↦ rfl⟩ fun _ ↦
              ⟨PH, hPH, uH, hminG_sub_H.trans hH1,
                hH2.trans (hmaxG_eq ▸ Finset.subset_union_right), hPH_suf_G, hH4⟩
      · exact hfinish s' p' (by omega) hinc_p' ⟨id, fun _ ↦ rfl⟩ fun h ↦ absurd h hneG
  obtain ⟨s', p', hs', hinc', hcov⟩ := hstep circ.size (le_refl circ.size)
  have hlift_id : ∀ w : Wire n circ.size, liftWire (le_refl circ.size) w = w := by
    intro w; cases w <;> rfl
  have hout : ∀ i : Fin m, ∃ u : Wire n s', c (progWireWord p' u) (rowWord A i (hA i)) := by
    intro i
    have hvars_out : wordVars (progWireWord circ.program (circ.outputs i)) =
        Finset.univ.filter fun j ↦ A i j = true := by
      have h1 := stronglyNonCommutative_wordVars_eq hc (hcirc i)
      rw [eval_eq_progWireWord] at h1
      rw [h1, rowWord_eq_incWord A i (hA i), wordVars_incWord]
    have hmin_out : minVars circ (circ.outputs i) =
        wordVars (progWireWord circ.program (circ.outputs i)) := by
      ext x
      rw [mem_minVars_iff, IsGoodVar]
      exact ⟨And.left, fun hx ↦ ⟨hx, .output i x⟩⟩
    have hne_out : (minVars circ (circ.outputs i)).Nonempty := by
      rw [hmin_out]; exact wordVars_nonempty _
    obtain ⟨P, hP, u, h1, h2, _, h4⟩ := hcov (circ.outputs i) (by rwa [hlift_id])
    rw [hlift_id] at h1 h2
    have hPeq : P = Finset.univ.filter fun j ↦ A i j = true := by
      apply Finset.Subset.antisymm
      · exact h2.trans ((claim_4_14 hc A hA circ hcirc (circ.outputs i)).2.1.trans
          (le_of_eq hvars_out))
      · rw [← hvars_out, ← hmin_out]; exact h1
    refine ⟨u, ?_⟩
    rw [rowWord_eq_incWord A i (hA i), ← incWord_congr hPeq hP (rowFilter_nonempty A i (hA i))]
    exact h4
  choose outs houts using hout
  exact ⟨{ size := s', program := p', outputs := outs }, hs', hinc', houts⟩

/-! ## Lemma 4.11: Packing Ranges into a Matrix with Exactly Two Zeroes per Row -/

/-- Pack `m` range queries `qs : Fin m → Range n` into an `m × (n + 2)` `0/1`-matrix whose `i`-th
row has zeroes **exclusively** at columns `(qs i).left.val` and `(qs i).right.val + 2`, leaving
the shifted range `[left + 1, right + 1]` as a maximal contiguous range of ones. -/
def packRangesMatrix {m n : ℕ} (qs : Fin m → Range n) : Matrix (Fin m) (Fin (n + 2)) Bool :=
  fun i j ↦ decide (j.val ≠ (qs i).left.val ∧ j.val ≠ (qs i).right.val + 2)

/-- Shift a range `q : Range n` right by `1` inside `Fin (n + 2)`. -/
def shiftRange {n : ℕ} (q : Range n) : Range (n + 2) where
  left := ⟨q.left.val + 1, by have := q.left.isLt; omega⟩
  right := ⟨q.right.val + 1, by have := q.right.isLt; omega⟩
  le := by change q.left.val + 1 ≤ q.right.val + 1; have := q.le; omega

theorem shiftRange_left_val {n : ℕ} (q : Range n) : (shiftRange q).left.val = q.left.val + 1 := by
  rfl

theorem shiftRange_right_val {n : ℕ} (q : Range n) :
    (shiftRange q).right.val = q.right.val + 1 := by
  rfl

theorem packRangesMatrix_rowZeroCount {m n : ℕ} (qs : Fin m → Range n) (i : Fin m) :
    rowZeroCount (packRangesMatrix qs) i = 2 := by
  rw [rowZeroCount_eq]
  let z₁ : Fin (n + 2) := ⟨(qs i).left.val, by have := (qs i).left.isLt; omega⟩
  let z₂ : Fin (n + 2) := ⟨(qs i).right.val + 2, by have := (qs i).right.isLt; omega⟩
  have hne : z₁ ≠ z₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z₁, z₂] at this; have := (qs i).le; omega
  have hset : (Finset.univ.filter fun j : Fin (n + 2) ↦ packRangesMatrix qs i j = false) =
      {z₁, z₂} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, packRangesMatrix,
      decide_eq_false_iff_not, not_and_or, not_not, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, z₁, z₂]
  rw [hset, Finset.card_pair hne]

theorem packRangesMatrix_hasNonemptyRows {m n : ℕ} (qs : Fin m → Range n) :
    HasNonemptyRows (packRangesMatrix qs) := by
  intro i
  refine ⟨⟨(qs i).left.val + 1, by have := (qs i).left.isLt; omega⟩, ?_⟩
  simp only [packRangesMatrix, decide_eq_true_eq]
  have := (qs i).le
  omega

theorem shiftRange_mem_rowRanges_pack {m n : ℕ} (qs : Fin m → Range n) (i : Fin m) :
    shiftRange (qs i) ∈ rowRanges (packRangesMatrix qs) i := by
  rw [mem_rowRanges_iff]
  refine ⟨fun j hl hr ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [packRangesMatrix, decide_eq_true_eq]
    change (qs i).left.val + 1 ≤ j.val at hl
    change j.val ≤ (qs i).right.val + 1 at hr
    omega
  · simp only [packRangesMatrix]
    apply decide_eq_false
    change ¬ ((qs i).left.val + 1 - 1 ≠ (qs i).left.val ∧ _)
    omega
  · simp only [packRangesMatrix]
    apply decide_eq_false
    change ¬ ((qs i).right.val + 1 + 1 ≠ (qs i).left.val ∧
      (qs i).right.val + 1 + 1 ≠ (qs i).right.val + 2)
    omega

/-- **Lemma 4.11**: Given any `m` range queries `qs : Fin m → Range n`, the packed `m × (n + 2)`
matrix `A = packRangesMatrix qs` has **exact two zeroes per row**, and any binary circuit of size
`s` computing `A x` modulo an idempotent strongly non-commutative congruence `c` on `Fin (n + 2)`
yields a range circuit of size `≤ s` computing the shifted ranges `shiftRange ∘ qs` modulo `c`. -/
theorem lemma_4_11 {m n : ℕ} {c : Con (FreeSemigroup (Fin (n + 2)))}
    (hc : IsStronglyNonCommutative c) (hidem : IsIdempotentCon c)
    (qs : Fin m → Range n) (circ : BinSemigroupCircuit (n + 2) m)
    (hcirc : ComputesMatrixMod circ c (packRangesMatrix qs) (packRangesMatrix_hasNonemptyRows qs)) :
    ∃ rc : BinSemigroupCircuit (n + 2) m,
      rc.size ≤ circ.size ∧
      IsRangeCircuit c rc ∧
      ComputesRangesMod rc c (fun i ↦ shiftRange (qs i)) := by
  obtain ⟨circ', hsz', hinc', hcomp'⟩ :=
    lemma_4_12 hc hidem (packRangesMatrix qs) (packRangesMatrix_hasNonemptyRows qs) circ hcirc
  obtain ⟨rc, hsz_rc, hrange_rc, hcomp_rc⟩ :=
    lemma_4_13 hc hidem (packRangesMatrix qs) (packRangesMatrix_hasNonemptyRows qs)
      circ' hcomp' hinc' (fun i ↦ shiftRange (qs i))
      (fun i ↦ ⟨i, shiftRange_mem_rowRanges_pack qs i⟩)
  exact ⟨rc, hsz_rc.trans hsz', hrange_rc, hcomp_rc⟩

end Papers.toc_v021a009
