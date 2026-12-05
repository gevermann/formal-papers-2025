module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.ConceptClass
public import Papers.arxiv_2507_13222.LittlestoneConversion
public import Papers.arxiv_2507_13222.Universal

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import Papers.arxiv_2507_13222.AMReduction
import Papers.arxiv_2507_13222.ClockedHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse-Class Online Learning Upper Bounds (`extensions.tex:132-152`)

Formalizes **Claim `claim:many-mistakes-upper-bound`** and
**Corollary `cor:many-mistakes-upper-bound`** (`extensions.tex:132-152` of `arXiv:2507.13222`):

* `binSearchList`, `sortedInsertNat`, `sortedSparseOnlineLearner`, and
  `sortedSparseQueryComparisons`: the paper's sorted binary-search online learner making at most
  `k(n)` mistakes with at most `Nat.log 2 (k(n) + 1) + 1` key comparisons per round
  (`claim_many_mistakes_upper_bound`), giving `O(n log p(n) + log^2 p(n))` bit comparisons on
  `C_{L,V}` (`cor_many_mistakes_upper_bound`).
* `sparseOnlineLearner` and `claim_many_mistakes_upper_bound_tm`: full `MultiTapeTM`
  `CompOnlineLearner` making at most `k(n)` mistakes in per-round time
  `O(n + (dim(n) + 1) * (k(n) + 1))`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning
open Cslib.MachineLearning.OnlineLearning.MistakeBound
open _root_.Turing _root_.Turing.MultiTapeTM Finset

/-! ### 3. Sparse-class online upper bounds (`claim:many-mistakes-upper-bound`) -/

/-- Sorted binary search over a list of `ℕ` keys, returning `(found, numComparisons)`. -/
@[expose] def binSearchList (xs : List ℕ) (v : ℕ) : Bool × ℕ :=
  if h : xs.length = 0 then (false, 0)
  else
    let mid := xs.length / 2
    have hmid : mid < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    let pivot := xs[mid]
    if v = pivot then (true, 1)
    else if v < pivot then
      let res := binSearchList (xs.take mid) v
      (res.1, res.2 + 1)
    else
      let res := binSearchList (xs.drop (mid + 1)) v
      (res.1, res.2 + 1)
termination_by xs.length
decreasing_by
  · rw [List.length_take]; exact lt_of_le_of_lt (Nat.min_le_left _ _) hmid
  · rw [List.length_drop]; omega

/-- Binary search performs at most `Nat.log 2 xs.length + 1` key comparisons (`0` on `[]`). -/
theorem binSearchList_steps_le (xs : List ℕ) (v : ℕ) :
    (binSearchList xs v).2 ≤ if xs.length = 0 then 0 else Nat.log 2 xs.length + 1 := by
  induction hL : xs.length using Nat.strong_induction_on generalizing xs with
  | ind L ih =>
    by_cases h0 : xs.length = 0
    · unfold binSearchList; simp [h0]
    · unfold binSearchList
      have hL0 : L ≠ 0 := hL ▸ h0
      simp only [h0, hL0, ↓reduceDIte, ↓reduceIte]
      split_ifs with heq hlt
      · simp
      · dsimp only
        have hpos : 0 < L := Nat.pos_of_ne_zero (hL ▸ h0)
        have hmid_lt : L / 2 < L := Nat.div_lt_self hpos (by decide)
        have htk_len : (xs.take (xs.length / 2)).length = L / 2 := by
          rw [List.length_take, hL]; exact Nat.min_eq_left hmid_lt.le
        have hsub := ih (L / 2) hmid_lt (xs.take (xs.length / 2)) htk_len
        by_cases hdiv0 : L / 2 = 0
        · simp only [hdiv0, ↓reduceIte] at hsub; omega
        · simp only [hdiv0, ↓reduceIte] at hsub
          have hL2 : 2 ≤ L := by omega
          have hlog : Nat.log 2 (L / 2) + 1 = Nat.log 2 L := by
            rw [Nat.log_of_one_lt_of_le (by decide) hL2]
          omega
      · dsimp only
        have hpos : 0 < L := Nat.pos_of_ne_zero (hL ▸ h0)
        have hmid_lt : L / 2 < L := Nat.div_lt_self hpos (by decide)
        have hdr_len : (xs.drop (xs.length / 2 + 1)).length = L - (L / 2 + 1) := by
          rw [List.length_drop, hL]
        have hdr_lt : L - (L / 2 + 1) < L := by omega
        have hsub := ih (L - (L / 2 + 1)) hdr_lt (xs.drop (xs.length / 2 + 1)) hdr_len
        by_cases hdr0 : L - (L / 2 + 1) = 0
        · simp only [hdr0, ↓reduceIte] at hsub; omega
        · simp only [hdr0, ↓reduceIte] at hsub
          have hL2 : 2 ≤ L := by omega
          have hle_half : L - (L / 2 + 1) ≤ L / 2 := by omega
          have hmono : Nat.log 2 (L - (L / 2 + 1)) ≤ Nat.log 2 (L / 2) :=
            Nat.log_mono_right hle_half
          have hlog : Nat.log 2 (L / 2) + 1 = Nat.log 2 L := by
            rw [Nat.log_of_one_lt_of_le (by decide) hL2]
          omega

/-- Correctness of `binSearchList` on every strictly sorted list. -/
theorem binSearchList_found_iff {xs : List ℕ} (hsort : xs.Pairwise (· < ·)) (v : ℕ) :
    (binSearchList xs v).1 = true ↔ v ∈ xs := by
  induction hL : xs.length using Nat.strong_induction_on generalizing xs with
  | ind L ih =>
    unfold binSearchList
    split_ifs with h0
    · simp [List.eq_nil_of_length_eq_zero h0]
    · dsimp only
      split_ifs with heq hlt
      · simp only [true_iff]; rw [heq]; exact List.getElem_mem _
      · dsimp only
        have hpos : 0 < L := Nat.pos_of_ne_zero (hL ▸ h0)
        have hmid_lt : xs.length / 2 < xs.length :=
          Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hsort_tk : (xs.take (xs.length / 2)).Pairwise (· < ·) :=
          hsort.sublist (List.take_sublist _ _)
        have htk_lt : (xs.take (xs.length / 2)).length < L := by
          rw [List.length_take]; omega
        rw [ih _ htk_lt hsort_tk rfl]
        constructor
        · exact List.mem_of_mem_take
        · intro hmem
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
          have hj_lt : j < xs.length / 2 := by
            by_contra hge
            have hge' : xs.length / 2 ≤ j := Nat.le_of_not_lt hge
            rcases hge'.eq_or_lt with rfl | hgt
            · exact heq rfl
            · have hlt' : xs[xs.length / 2] < xs[j] :=
                (List.pairwise_iff_getElem.mp hsort) _ _ _ hj hgt
              omega
          have hmem_tk : xs[j] = (xs.take (xs.length / 2))[j]'(by rw [List.length_take]; omega) :=
            by simp
          rw [hmem_tk]
          exact List.getElem_mem _
      · dsimp only
        have hpos : 0 < L := Nat.pos_of_ne_zero (hL ▸ h0)
        have hmid_lt : xs.length / 2 < xs.length :=
          Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hsort_dr : (xs.drop (xs.length / 2 + 1)).Pairwise (· < ·) :=
          hsort.sublist (List.drop_sublist _ _)
        have hdr_lt : (xs.drop (xs.length / 2 + 1)).length < L := by
          rw [List.length_drop]; omega
        rw [ih _ hdr_lt hsort_dr rfl]
        constructor
        · exact List.mem_of_mem_drop
        · intro hmem
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
          have hj_gt : xs.length / 2 < j := by
            by_contra hle
            have hle' : j ≤ xs.length / 2 := Nat.le_of_not_lt hle
            rcases hle'.eq_or_lt with rfl | hltj
            · exact heq rfl
            · have hlt' : xs[j] < xs[xs.length / 2] :=
                (List.pairwise_iff_getElem.mp hsort) _ _ _ hmid_lt hltj
              exact hlt hlt'
          have hmem_dr : xs[j] = (xs.drop (xs.length / 2 + 1))[j - (xs.length / 2 + 1)]'(by
              rw [List.length_drop]; omega) := by
            rw [List.getElem_drop]; congr 1; omega
          rw [hmem_dr]
          exact List.getElem_mem _

/-- Sorted deduplicating insertion into an ascending `List ℕ`. -/
@[expose] def sortedInsertNat (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | a :: as =>
    if v < a then v :: a :: as
    else if v = a then a :: as
    else a :: sortedInsertNat v as

private theorem mem_sortedInsertNat (v x : ℕ) (xs : List ℕ) :
    x ∈ sortedInsertNat v xs ↔ x = v ∨ x ∈ xs := by
  induction xs with
  | nil => simp [sortedInsertNat]
  | cons a as ih =>
    simp only [sortedInsertNat]
    split_ifs with h1 h2
    · simp
    · subst h2; simp [List.mem_cons]
    · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_sortedInsertNat {xs : List ℕ} (hsort : xs.Pairwise (· < ·)) (v : ℕ) :
    (sortedInsertNat v xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [sortedInsertNat]
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hsort
    simp only [sortedInsertNat]
    split_ifs with h1 h2
    · exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h1
        · exact h1.trans (ha y hy), hsort⟩
    · exact hsort
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih has⟩
      rcases (mem_sortedInsertNat v y as).mp hy with rfl | hy
      · omega
      · exact ha y hy

/-- Sorted positive-example table maintained by the binary-search online learner. -/
@[expose] def sortedSparseState (d : ℕ) (h : List ((Fin d → Bool) × Bool)) : List ℕ :=
  h.foldl (fun xs e => if e.2 then sortedInsertNat (BitString.binaryValue (List.ofFn e.1)) xs
    else xs) []

private theorem sortedSparseState_spec (d : ℕ) (h : List ((Fin d → Bool) × Bool)) :
    (sortedSparseState d h).Pairwise (· < ·) ∧
      ∀ v : ℕ, v ∈ sortedSparseState d h ↔
        ∃ x : Fin d → Bool, (x, true) ∈ h ∧ BitString.binaryValue (List.ofFn x) = v := by
  suffices ∀ (xs : List ℕ) (L : List ((Fin d → Bool) × Bool)),
      xs.Pairwise (· < ·) →
      (L.foldl (fun acc e => if e.2 then
        sortedInsertNat (BitString.binaryValue (List.ofFn e.1)) acc else acc) xs).Pairwise (· < ·) ∧
      ∀ v, v ∈ L.foldl (fun acc e => if e.2 then
        sortedInsertNat (BitString.binaryValue (List.ofFn e.1)) acc else acc) xs ↔
          v ∈ xs ∨ ∃ x, (x, true) ∈ L ∧ BitString.binaryValue (List.ofFn x) = v by
    simpa [sortedSparseState] using this [] h List.Pairwise.nil
  intro xs L hxs
  induction L generalizing xs with
  | nil => simp [hxs]
  | cons e rest ih =>
    rcases e with ⟨x, b⟩
    simp only [List.foldl_cons]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := ih xs hxs
      refine ⟨h1.1, fun v => ?_⟩
      rw [h1.2 v]
      simp [List.mem_cons]
    | true =>
      simp only [↓reduceIte]
      have h1 := ih (sortedInsertNat (BitString.binaryValue (List.ofFn x)) xs)
        (pairwise_sortedInsertNat hxs _)
      refine ⟨h1.1, fun v => ?_⟩
      rw [h1.2 v, mem_sortedInsertNat]
      simp only [List.mem_cons, Prod.mk.injEq, and_true]
      constructor
      · rintro ((rfl | hv) | ⟨x', hx', rfl⟩)
        · exact Or.inr ⟨x, Or.inl rfl, rfl⟩
        · exact Or.inl hv
        · exact Or.inr ⟨x', Or.inr hx', rfl⟩
      · rintro (hv | ⟨x', rfl | hx', rfl⟩)
        · exact Or.inl (Or.inr hv)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨x', hx', rfl⟩

/-- Binary-search online learner for sparse classes (`extensions.tex:137-144`): maintains the sorted
list of positive examples seen so far and predicts via `binSearchList`. -/
@[expose] def sortedSparseOnlineLearner (d : ℕ) : OnlineLearner (Fin d → Bool) Bool :=
  fun h x => (binSearchList (sortedSparseState d h) (BitString.binaryValue (List.ofFn x))).1

/-- Number of key comparisons performed by `sortedSparseOnlineLearner d` on query `x` after
history `h`. -/
@[expose] def sortedSparseQueryComparisons (d : ℕ) (h : List ((Fin d → Bool) × Bool))
    (x : Fin d → Bool) : ℕ :=
  (binSearchList (sortedSparseState d h) (BitString.binaryValue (List.ofFn x))).2

private theorem binaryValue_ofFn_injective (d : ℕ) :
    Function.Injective (fun x : Fin d → Bool => BitString.binaryValue (List.ofFn x)) := by
  intro x y hxy
  have h1 : BitString.binaryWord d (BitString.binaryValue (List.ofFn x)) = List.ofFn x := by
    have := binaryWord_binaryValue_eq (List.ofFn x)
    simpa [List.length_ofFn] using this
  have h2 : BitString.binaryWord d (BitString.binaryValue (List.ofFn y)) = List.ofFn y := by
    have := binaryWord_binaryValue_eq (List.ofFn y)
    simpa [List.length_ofFn] using this
  dsimp only at hxy
  have hlist : List.ofFn x = List.ofFn y := by rw [← h1, hxy, h2]
  exact List.ofFn_injective hlist

private theorem length_sortedSparseState_le_of_sparse {d k : ℕ} {f : (Fin d → Bool) → Bool}
    (hf : IsSparse k f) {h : List ((Fin d → Bool) × Bool)}
    (hh : ∀ p ∈ h, f p.1 = p.2) : (sortedSparseState d h).length ≤ k := by
  obtain ⟨hsort, hmem⟩ := sortedSparseState_spec d h
  have hnd : (sortedSparseState d h).Nodup := hsort.imp fun hlt => ne_of_lt hlt
  have hcard_eq : (sortedSparseState d h).toFinset.card = (sortedSparseState d h).length :=
    List.toFinset_card_of_nodup hnd
  let img := (Finset.univ.filter fun x : Fin d → Bool => f x = true).image
    (fun x => BitString.binaryValue (List.ofFn x))
  have hsub : (sortedSparseState d h).toFinset ⊆ img := by
    intro v hv
    rw [List.mem_toFinset] at hv
    obtain ⟨x, hx, rfl⟩ := (hmem v).mp hv
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh _ hx⟩, rfl⟩
  calc (sortedSparseState d h).length = (sortedSparseState d h).toFinset.card := hcard_eq.symm
    _ ≤ img.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun x : Fin d → Bool => f x = true).card := Finset.card_image_le
    _ ≤ k := hf

/-- **Claim `claim:many-mistakes-upper-bound` (sorted binary-search model)**
(`extensions.tex:132-144`): for every `k`-sparse concept family `C` over `{0, 1}^{dim n}`,
`sortedSparseOnlineLearner (dim n)` makes at most `k n` mistakes and performs at most
`Nat.log 2 (k n + 1) + 1` key comparisons (`≤ dim n * (Nat.log 2 (k n + 1) + 1)` bit comparisons)
per round on every realizable history. -/
theorem claim_many_mistakes_upper_bound {dim k : ℕ → ℕ} {C : ConceptFamily dim}
    (hsparse : IsClassSparse C k) (n : ℕ) :
    mistakeBound (sortedSparseOnlineLearner (dim n)) (C n) ≤ (k n : ℕ∞) ∧
      ∀ (h : List ((Fin (dim n) → Bool) × Bool)) (x : Fin (dim n) → Bool),
        OnlineLearning.MistakeBound.Realizable (C n) h →
        sortedSparseQueryComparisons (dim n) h x ≤ Nat.log 2 (k n + 1) + 1 := by
  constructor
  · refine mistakeBound_le_iff.mpr fun S hreal => ?_
    obtain ⟨f, hfC, hfS⟩ := realizable_iff.mp hreal
    have hfsp : IsSparse (k n) f := hsparse n f hfC
    have hstep : ∀ (h T : List ((Fin (dim n) → Bool) × Bool)),
        (∀ p ∈ h, f p.1 = p.2) → (∀ p ∈ T, f p.1 = p.2) →
        mistakesFrom (sortedSparseOnlineLearner (dim n)) h T +
            (sortedSparseState (dim n) h).length ≤
          (sortedSparseState (dim n) (h ++ T)).length := by
      intro h T hh hT
      induction T generalizing h with
      | nil => simp [mistakesFrom_nil]
      | cons p rest ih =>
        rcases p with ⟨x, y⟩
        have hfx : f x = y := hT (x, y) List.mem_cons_self
        have hh' : ∀ q ∈ h ++ [(x, y)], f q.1 = q.2 := by
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hh q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact hfx
        have hih := ih (h ++ [(x, y)]) hh' fun q hq => hT q (List.mem_cons_of_mem _ hq)
        rw [List.append_assoc, List.singleton_append] at hih
        rw [mistakesFrom_cons]
        obtain ⟨hsort, hmem⟩ := sortedSparseState_spec (dim n) h
        have hpred_iff : sortedSparseOnlineLearner (dim n) h x = true ↔
            BitString.binaryValue (List.ofFn x) ∈ sortedSparseState (dim n) h :=
          binSearchList_found_iff hsort _
        have hst_step : sortedSparseState (dim n) (h ++ [(x, y)]) =
            if y then sortedInsertNat (BitString.binaryValue (List.ofFn x))
              (sortedSparseState (dim n) h)
            else sortedSparseState (dim n) h := by
          simp [sortedSparseState, List.foldl_append]
        by_cases hpred : sortedSparseOnlineLearner (dim n) h x = y
        · simp only [hpred, ↓reduceIte, zero_add]
          have hlen_mono : (sortedSparseState (dim n) h).length ≤
              (sortedSparseState (dim n) (h ++ [(x, y)])).length := by
            rw [hst_step]
            cases y with
            | false => exact le_rfl
            | true =>
              simp only [↓reduceIte]
              have hnd1 := hsort.imp fun hlt => ne_of_lt hlt
              have hnd2 := (pairwise_sortedInsertNat hsort
                (BitString.binaryValue (List.ofFn x))).imp fun hlt => ne_of_lt hlt
              rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
              refine Finset.card_le_card fun v hv => ?_
              rw [List.mem_toFinset] at hv ⊢
              exact (mem_sortedInsertNat ..).mpr (Or.inr hv)
          omega
        · simp only [hpred, ↓reduceIte]
          have hy_true : y = true := by
            cases hy : y with
            | true => rfl
            | false =>
              exfalso
              have hpt : sortedSparseOnlineLearner (dim n) h x = true :=
                Bool.eq_true_of_not_eq_false (by simpa [hy] using hpred)
              obtain ⟨x', hx', hbv⟩ := (hmem _).mp (hpred_iff.mp hpt)
              have hxx : x' = x := binaryValue_ofFn_injective (dim n) hbv
              subst hxx
              have := hh _ hx'
              rw [hfx, hy] at this
              exact Bool.false_ne_true this
          have hnotmem : BitString.binaryValue (List.ofFn x) ∉ sortedSparseState (dim n) h := by
            intro hm
            have hpt := hpred_iff.mpr hm
            exact hpred (hpt.trans hy_true.symm)
          have hlen_inc : (sortedSparseState (dim n) h).length + 1 =
              (sortedSparseState (dim n) (h ++ [(x, y)])).length := by
            rw [hst_step, hy_true]; simp only [↓reduceIte]
            have hnd1 := hsort.imp fun hlt => ne_of_lt hlt
            have hnd2 := (pairwise_sortedInsertNat hsort
              (BitString.binaryValue (List.ofFn x))).imp fun hlt => ne_of_lt hlt
            rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
            have hfeq : (sortedInsertNat (BitString.binaryValue (List.ofFn x))
                (sortedSparseState (dim n) h)).toFinset =
                insert (BitString.binaryValue (List.ofFn x))
                  (sortedSparseState (dim n) h).toFinset := by
              ext v; simp [mem_sortedInsertNat]
            rw [hfeq, Finset.card_insert_of_notMem (by simpa using hnotmem)]
          omega
    have h0 := hstep [] S (by simp) hfS
    simp only [sortedSparseState, List.foldl_nil, List.length_nil, add_zero, List.nil_append] at h0
    have hle : mistakes (sortedSparseOnlineLearner (dim n)) S ≤ k n :=
      h0.trans (length_sortedSparseState_le_of_sparse hfsp hfS)
    exact_mod_cast hle
  · intro h x hreal
    obtain ⟨f, hfC, hfh⟩ := realizable_iff.mp hreal
    have hlen : (sortedSparseState (dim n) h).length ≤ k n :=
      length_sortedSparseState_le_of_sparse (hsparse n f hfC) hfh
    have hsteps := binSearchList_steps_le (sortedSparseState (dim n) h)
      (BitString.binaryValue (List.ofFn x))
    dsimp only [sortedSparseQueryComparisons]
    split_ifs at hsteps with h0
    · omega
    · exact hsteps.trans (Nat.add_le_add_right (Nat.log_mono_right (hlen.trans (Nat.le_succ _))) 1)

/-- **Corollary `cor:many-mistakes-upper-bound` (sorted binary-search model)**
(`extensions.tex:150-152`): `sortedSparseOnlineLearner` online-learns `C_{L,V}` with at most
`O(p(n))` mistakes and per-round bit-comparison work `O(n log p(n) + log^2 p(n))`. -/
theorem cor_many_mistakes_upper_bound {t p ℓ : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) :
    ∃ c C : ℕ, ∀ n,
      mistakeBound (sortedSparseOnlineLearner (certDim E ℓ n)) (certConceptClass E V ℓ n) ≤
        ((c * p n + c : ℕ) : ℕ∞) ∧
      ∀ (h : List ((Fin (certDim E ℓ n) → Bool) × Bool)) (x : Fin (certDim E ℓ n) → Bool),
        OnlineLearning.MistakeBound.Realizable (certConceptClass E V ℓ n) h →
        certDim E ℓ n * sortedSparseQueryComparisons (certDim E ℓ n) h x ≤
          C * (n * (Nat.log 2 (p n + 1) + 1) + (Nat.log 2 (p n + 1) + 1) ^ 2 + 1) := by
  obtain ⟨-, -, -, -, -, cp, -, -, hℓ_le, -, -⟩ := hV
  let c : ℕ := E.rateConst * cp
  let C : ℕ := (Nat.log 2 (c + 2) + 4) * (Nat.log 2 (c + 2) + 4)
  refine ⟨c, C, fun n => ?_⟩
  have hmain := claim_many_mistakes_upper_bound (isClassSparse_certConceptClass E V ℓ) n
  have hsp : E.rateConst * ℓ n ≤ c * p n + c := by
    have := Nat.mul_le_mul_left E.rateConst (hℓ_le n)
    dsimp only [c]; nlinarith only [this]
  refine ⟨hmain.1.trans (by exact_mod_cast hsp), fun h x hreal => ?_⟩
  have hcmp := hmain.2 h x hreal
  set LP := Nat.log 2 (p n + 1) + 1
  have hlog_k : Nat.log 2 (E.rateConst * ℓ n + 1) + 1 ≤ (Nat.log 2 (c + 2) + 3) * LP := by
    have h1 : E.rateConst * ℓ n + 1 ≤ (c + 1) * (p n + 1) + 1 := by nlinarith only [hsp]
    have h2 := (Nat.log_mono_right (b := 2) h1).trans (log_mul_le (c + 1) (p n + 1))
    have h3 : Nat.log 2 (p n + 1 + 1) ≤ LP := by
      have hle : p n + 1 + 1 ≤ (p n + 1) * 2 := by omega
      have hlog := Nat.log_mono_right (b := 2) hle
      rw [Nat.log_mul_base (by decide) (Nat.succ_ne_zero (p n))] at hlog
      dsimp only [LP]; omega
    have h4 : Nat.log 2 (c + 1 + 1) = Nat.log 2 (c + 2) := rfl
    have hLP1 : 1 ≤ LP := Nat.succ_pos _
    nlinarith only [h2, h3, h4, hLP1]
  have hkIdx_le : idxBits E ℓ n ≤ (Nat.log 2 (c + 2) + 3) * LP := by
    have hsz : idxBits E ℓ n ≤ Nat.log 2 (E.rateConst * ℓ n + 1) + 1 := by
      rw [idxBits_eq_size, Nat.size_le]
      exact (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide) _)
    exact hsz.trans hlog_k
  have hdim_le : certDim E ℓ n ≤ n + (Nat.log 2 (c + 2) + 3) * LP := by
    rw [certDim_eq_add]; omega
  have hprod := Nat.mul_le_mul hdim_le (hcmp.trans hlog_k)
  have hC_ge1 : (Nat.log 2 (c + 2) + 3) ≤ C := by dsimp only [C]; nlinarith only []
  have hC_ge2 : (Nat.log 2 (c + 2) + 3) ^ 2 ≤ C := by dsimp only [C]; nlinarith only []
  have heq : (n + (Nat.log 2 (c + 2) + 3) * LP) * ((Nat.log 2 (c + 2) + 3) * LP) =
      (Nat.log 2 (c + 2) + 3) * (n * LP) + (Nat.log 2 (c + 2) + 3) ^ 2 * LP ^ 2 := by ring
  have hle_C : (Nat.log 2 (c + 2) + 3) * (n * LP) + (Nat.log 2 (c + 2) + 3) ^ 2 * LP ^ 2 ≤
      C * (n * LP + LP ^ 2 + 1) := by
    have h1 := Nat.mul_le_mul_right (n * LP) hC_ge1
    have h2 := Nat.mul_le_mul_right (LP ^ 2) hC_ge2
    have h3 : C * (n * LP + LP ^ 2 + 1) = C * (n * LP) + C * LP ^ 2 + C := by ring
    linarith only [h1, h2, h3]
  exact hprod.trans (heq ▸ hle_C)

/-- `MultiTapeTM` computational online learner for `k`-sparse classes storing `(k_rem, posList)` as
`frame (encUnary k_rem) ++ encList encBits posList`. -/
@[expose] def sparseOnlineLearner (dim k : ℕ → ℕ) : CompOnlineLearner dim where
  initState := fun n => encPair encUnary (encList encBits) (k n, [])
  predict := fun inp => decide (inp.2 ∈ frames (unframeTail inp.1.2))
  update := fun inp =>
    let st := inp.1.1.2
    let x := inp.1.2
    let kRem := (unframe st).length
    let tail := unframeTail st
    if inp.2 && !decide (x ∈ frames tail) && decide (0 < kRem) then
      frame (encUnary (kRem - 1)) ++ (frame x ++ tail)
    else st

private theorem sparseOnlineLearner_inv {dim k : ℕ → ℕ} (n : ℕ)
    (hist : List (List Bool × Bool)) (hdim : ∀ e ∈ hist, e.1.length = dim n) :
    ∃ (kRem : ℕ) (posList : List (List Bool)),
      (sparseOnlineLearner dim k).runState n hist =
        encPair encUnary (encList encBits) (kRem, posList) ∧
      kRem + posList.length = k n ∧
      posList.Nodup ∧
      (∀ x ∈ posList, x.length = dim n) ∧
      (∀ x ∈ posList, (x, true) ∈ hist) := by
  suffices ∀ (L : List (List Bool × Bool)) (kRem : ℕ) (posList : List (List Bool)),
      kRem + posList.length = k n → posList.Nodup → (∀ x ∈ posList, x.length = dim n) →
      (∀ e ∈ L, e.1.length = dim n) →
      ∃ (kRem' : ℕ) (posList' : List (List Bool)),
        L.foldl (fun st e => (sparseOnlineLearner dim k).update (((n, st), e.1), e.2))
          (encPair encUnary (encList encBits) (kRem, posList)) =
          encPair encUnary (encList encBits) (kRem', posList') ∧
        kRem' + posList'.length = k n ∧
        posList'.Nodup ∧
        (∀ x ∈ posList', x.length = dim n) ∧
        (∀ x ∈ posList', x ∈ posList ∨ (x, true) ∈ L) by
    obtain ⟨kr, pl, hst, hsum, hnd, hlen, hmem⟩ :=
      this hist (k n) [] (by simp) List.nodup_nil (by simp) hdim
    exact ⟨kr, pl, hst, hsum, hnd, hlen, fun x hx => (hmem x hx).resolve_left (by simp)⟩
  intro L
  induction L with
  | nil =>
    intro kRem posList hsum hnd hlen _
    exact ⟨kRem, posList, rfl, hsum, hnd, hlen, fun _ hx => Or.inl hx⟩
  | cons e rest ih =>
    intro kRem posList hsum hnd hlen hL
    rw [List.foldl_cons]
    have hst_simp :
        (sparseOnlineLearner dim k).update
          (((n, encPair encUnary (encList encBits) (kRem, posList)), e.1), e.2) =
        if e.2 && !decide (e.1 ∈ posList) && decide (0 < kRem) then
          encPair encUnary (encList encBits) (kRem - 1, e.1 :: posList)
        else encPair encUnary (encList encBits) (kRem, posList) := by
      have hfr : frames (encList encBits posList) = posList := by
        rw [frames_encList]; exact List.map_id'' (fun _ => rfl) posList
      simp only [sparseOnlineLearner, encPair_apply, unframe_frame_append, unframeTail_frame_append,
        encUnary_apply, List.length_replicate, hfr, encList_cons, encBits_apply]
    rw [hst_simp]
    have hrest : ∀ e' ∈ rest, e'.1.length = dim n :=
      fun e' he' => hL e' (List.mem_cons_of_mem e he')
    split_ifs with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hcond
      obtain ⟨⟨he2, hnotmem⟩, hpos⟩ := hcond
      obtain ⟨kr', pl', hst', hsum', hnd', hlen', hmem'⟩ := ih (kRem - 1) (e.1 :: posList)
        (by simp; omega) (List.nodup_cons.mpr ⟨hnotmem, hnd⟩)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hL e List.mem_cons_self
          · exact hlen x hx) hrest
      refine ⟨kr', pl', hst', hsum', hnd', hlen', fun x hx => ?_⟩
      rcases hmem' x hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (by cases e; simp_all)
        · exact Or.inl hx
      · exact Or.inr (List.mem_cons_of_mem e hx)
    · obtain ⟨kr', pl', hst', hsum', hnd', hlen', hmem'⟩ := ih kRem posList hsum hnd hlen hrest
      exact ⟨kr', pl', hst', hsum', hnd', hlen', fun x hx =>
        (hmem' x hx).imp_right (List.mem_cons_of_mem e)⟩

/-- **Claim `claim:many-mistakes-upper-bound` (`MultiTapeTM` computational model)**:
for every `k`-sparse concept family `C` with unary-computable sparsity bound `k`,
`sparseOnlineLearner dim k` online-learns `C` with at most `k n` mistakes in per-round `MultiTapeTM`
time `O(n + (dim n + 1) * (k n + 1))`. -/
theorem claim_many_mistakes_upper_bound_tm {dim k Tk Sk : ℕ → ℕ} {C : ConceptFamily dim}
    (hsparse : IsClassSparse C k)
    (hk_inO : ComputableInO k encUnary encUnary Tk Sk) {ck : ℕ}
    (hTk : ∀ n, Tk n ≤ ck * (n + (dim n + 1) * (k n + 1)) + ck) :
    (sparseOnlineLearner dim k).LearnsOnline C k ∧
      (sparseOnlineLearner dim k).RunsInTimePerRound (fun n => n + (dim n + 1) * (k n + 1)) := by
  let L := sparseOnlineLearner dim k
  constructor
  · intro n
    refine mistakeBound_le_iff.mpr fun S hreal => ?_
    obtain ⟨f, hfC, hfS⟩ := realizable_iff.mp hreal
    have hfsp : IsSparse (k n) f := hsparse n f hfC
    have hstep : ∀ (h T : List ((Fin (dim n) → Bool) × Bool)),
        (∀ p ∈ h, f p.1 = p.2) → (∀ p ∈ T, f p.1 = p.2) →
        ∀ (kRem : ℕ) (posList : List (List Bool)),
          L.runState n (h.map fun e => (List.ofFn e.1, e.2)) =
            encPair encUnary (encList encBits) (kRem, posList) →
          kRem + posList.length = k n → posList.Nodup →
          (∀ x ∈ posList, x.length = dim n) →
          (∀ x ∈ posList, ∃ x' : Fin (dim n) → Bool, List.ofFn x' = x ∧ f x' = true) →
          mistakesFrom (L.toOnlineLearner n) h T ≤ kRem := by
      intro h T hh hT
      induction T generalizing h with
      | nil => intro _ _ _ _ _ _ _; simp [mistakesFrom_nil]
      | cons p rest ih =>
        intro kRem posList hst hsum hnd hlen hpos
        rcases p with ⟨x, y⟩
        have hfx : f x = y := hT (x, y) List.mem_cons_self
        have hh' : ∀ q ∈ h ++ [(x, y)], f q.1 = q.2 := by
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hh q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact hfx
        have hrest : ∀ q ∈ rest, f q.1 = q.2 := fun q hq => hT q (List.mem_cons_of_mem _ hq)
        have hfr : frames (encList encBits posList) = posList := by
          rw [frames_encList]; exact List.map_id'' (fun _ => rfl) posList
        have hpred_eq : L.toOnlineLearner n h x = decide (List.ofFn x ∈ posList) := by
          change L.predict ((n, L.runState n (h.map fun e => (List.ofFn e.1, e.2))),
            List.ofFn x) = _
          rw [hst]
          simp only [L, sparseOnlineLearner, encPair_apply, unframeTail_frame_append, hfr]
        have hrun_app :
            L.runState n ((h ++ [(x, y)]).map fun e => (List.ofFn e.1, e.2)) =
            if y && !decide (List.ofFn x ∈ posList) && decide (0 < kRem) then
              encPair encUnary (encList encBits) (kRem - 1, List.ofFn x :: posList)
            else encPair encUnary (encList encBits) (kRem, posList) := by
          simp only [List.map_append, List.map_cons, List.map_nil,
            CompOnlineLearner.runState_append, List.foldl_cons, List.foldl_nil]
          rw [hst]
          simp only [L, sparseOnlineLearner, encPair_apply, unframe_frame_append,
            unframeTail_frame_append, encUnary_apply, List.length_replicate, hfr, encList_cons,
            encBits_apply]
        rw [mistakesFrom_cons, hpred_eq]
        by_cases hmem : List.ofFn x ∈ posList
        · have hy_true : y = true := by
            obtain ⟨x', hx', hfx'⟩ := hpos _ hmem
            have hxx : x' = x := List.ofFn_injective hx'
            subst hxx; exact hfx.symm.trans hfx'
          subst hy_true
          simp only [decide_eq_true hmem, ↓reduceIte, zero_add]
          simp only [decide_eq_true hmem, Bool.not_true, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] at hrun_app
          exact ih (h ++ [(x, true)]) hh' hrest kRem posList hrun_app hsum hnd hlen hpos
        · rw [decide_eq_false hmem]
          cases hy : y with
          | false =>
            simp only [↓reduceIte, zero_add]
            simp only [hy, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun_app
            exact ih (h ++ [(x, false)]) (by simpa [hy] using hh') hrest kRem posList hrun_app
              hsum hnd hlen hpos
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hy] at hfx
            have hlt_k : posList.length < k n := by
              let S_pos := Finset.univ.filter fun u : Fin (dim n) → Bool => f u = true
              let img := S_pos.image List.ofFn
              have hsub : insert (List.ofFn x) posList.toFinset ⊆ img := by
                intro w hw
                rcases Finset.mem_insert.mp hw with rfl | hw
                · exact Finset.mem_image.mpr
                    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, rfl⟩
                · rw [List.mem_toFinset] at hw
                  obtain ⟨x', rfl, hfx'⟩ := hpos w hw
                  exact Finset.mem_image.mpr
                    ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx'⟩, rfl⟩
              have h1 : posList.length + 1 ≤ S_pos.card := by
                rw [← List.toFinset_card_of_nodup hnd,
                  ← Finset.card_insert_of_notMem (by simpa using hmem)]
                exact (Finset.card_le_card hsub).trans Finset.card_image_le
              exact lt_of_lt_of_le (by omega : posList.length < S_pos.card) hfsp
            have hkpos : 0 < kRem := by omega
            simp only [hy, decide_eq_false hmem, Bool.not_false, Bool.and_self,
              decide_eq_true hkpos, ↓reduceIte] at hrun_app
            have hih := ih (h ++ [(x, true)]) (by simpa [hy] using hh') hrest
              (kRem - 1) (List.ofFn x :: posList) hrun_app (by simp; omega)
              (List.nodup_cons.mpr ⟨hmem, hnd⟩)
              (fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact List.length_ofFn
                · exact hlen w hw)
              (fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact ⟨x, rfl, hfx⟩
                · exact hpos w hw)
            omega
    have hle : mistakes (L.toOnlineLearner n) S ≤ k n :=
      hstep [] S (by simp) hfS (k n) [] rfl (by simp) List.nodup_nil (by simp) (by simp)
    exact_mod_cast hle
  · -- Per-round `MultiTapeTM` time `O(n + (dim n + 1) * (k n + 1))`
    have hk' : ComputableInO k encUnary encUnary Tk Tk := computableInO_space_le_time hk_inO
    have hInit : ComputableInO L.initState encUnary encBits
        (fun n => n + Tk n + k n) (fun n => n + Tk n + k n) := by
      have hnil := ComputableInO.const (encIn := encUnary) (encMid := encList encBits)
        ([] : List (List Bool))
      have hpair := (ComputableInO.of_eq (f := encPair encUnary (encList encBits))
        (encIn := encPair encUnary (encList encBits)) (encMid := encBits) fun _ => rfl).comp_linear
        (hk'.prod hnil)
      refine hpair.mono 4 (fun n => ?_) (fun n => ?_)
      all_goals simp only [encUnary_apply, List.length_replicate]; omega
    have hPred : ComputableInO L.predict encEvalIn encBool
        (fun inp => (encEvalIn inp).length) (fun inp => (encEvalIn inp).length) := by
      have hst := (ComputableInO.snd encUnary encBits).comp_linear
        (ComputableInO.fst (encPair encUnary encBits) encBits)
      have hx := ComputableInO.snd (encPair encUnary encBits) encBits
      have htail := computableInO_unframeTail.comp_linear hst
      have hfr := computableInDegree_frames.inO_one.comp_linear htail
      have hmem := (computableInO_memList encBits).comp (hx.prod hfr)
      obtain ⟨c_fr, hc_fr⟩ := computableInDegree_frames.2
      refine (hmem.mono (8 * (c_fr + 1)) (fun inp => ?_) (fun inp => ?_)).of_enc_eq fun _ => by
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [Function.comp_apply, decide_eq_true_eq, L, sparseOnlineLearner]
      all_goals
        have h1 : (encList encBits (frames (unframeTail inp.1.2))).length ≤
            c_fr * ((unframeTail inp.1.2).length + 1) := by simpa [encBits_apply] using hc_fr _
        have h2 : (unframeTail inp.1.2).length ≤ inp.1.2.length := length_unframeTail_le _
        have h3 : inp.1.2.length ≤ (encEvalIn inp).length := by
          rw [length_encEvalIn]; omega
        have h4 : inp.2.length ≤ (encEvalIn inp).length := by
          rw [length_encEvalIn]; omega
        simp only [Function.comp_apply, length_encPair, encBits_apply]
        nlinarith only [h1, h2, h3, h4]
    let EUpd := encPair encEvalIn encBool
    have hUpd : ComputableInO L.update EUpd encBits
        (fun inp => (EUpd inp).length) (fun inp => (EUpd inp).length) := by
      have hev := ComputableInO.fst encEvalIn encBool
      have hy := ComputableInO.snd encEvalIn encBool
      have hst := (ComputableInO.snd encUnary encBits).comp_linear
        ((ComputableInO.fst (encPair encUnary encBits) encBits).comp_linear hev)
      have hx := (ComputableInO.snd (encPair encUnary encBits) encBits).comp_linear hev
      have htail := computableInO_unframeTail.comp_linear hst
      have hkRem := ComputableInO.lengthUnary.comp_linear (ComputableInO.unframe' hst)
      have hkPos : ComputableInO (fun inp : ((ℕ × List Bool) × List Bool) × Bool =>
          decide (0 < (unframe inp.1.1.2).length)) EUpd encBool
          (fun inp => (EUpd inp).length) (fun inp => (EUpd inp).length) :=
        (computableInO_headD_bits.comp_linear
          ((ComputableInO.of_eq (f := encUnary) (encIn := encUnary) (encMid := encBits)
            fun _ => rfl).comp_linear hkRem)).of_enc_eq fun inp => by
          simp only [Function.comp_apply, encUnary_apply]
          cases (unframe inp.1.1.2).length <;> rfl
      have hmem := hPred.comp_linear hev
      have hcond := (ComputableInDegree.of_finite
        (encIn := encPair (encPair encBool encBool) encBool) (encMid := encBool)
        (fun b : (Bool × Bool) × Bool => b.1.1 && !b.1.2 && b.2)).inO_one.comp_linear
        ((hy.prod hmem).prod hkPos)
      have hpredK := ComputableInO.unaryPred'.comp_linear hkRem
      have hfrK := ComputableInO.frame'
        ((ComputableInO.of_eq (f := encUnary) (encIn := encUnary) (encMid := encBits)
          fun _ => rfl).comp_linear hpredK)
      have hfrX := ComputableInO.frame' hx
      have hnew := hfrK.append (hfrX.append htail (encOut := encBits)
        (g := fun inp : ((ℕ × List Bool) × List Bool) × Bool =>
          frame inp.1.2 ++ unframeTail inp.1.1.2) fun _ => rfl) (encOut := encBits)
        (g := fun inp => frame (encUnary ((unframe inp.1.1.2).length - 1)) ++
          (frame inp.1.2 ++ unframeTail inp.1.1.2)) fun _ => rfl
      refine (hcond.ite hnew hst).mono 16 (fun inp => ?_) (fun inp => ?_)
      all_goals simp only [Function.comp_apply, EUpd]; split_ifs <;> omega
    refine ⟨32 * (ck + 1) + 32, _, _, _, _, _, _, hInit, hPred, hUpd, ?_, ?_⟩
    · intro n
      have htk := hTk n
      have hk_le : k n ≤ n + (dim n + 1) * (k n + 1) := by nlinarith only []
      have hst0 : (L.initState n).length = 2 * k n + 1 := by
        simp [L, sparseOnlineLearner, encUnary_apply, encList_nil]
      refine ⟨by nlinarith only [htk, hk_le], by nlinarith only [htk, hk_le],
        by rw [hst0]; nlinarith only [hk_le]⟩
    · intro n hist hdim
      obtain ⟨kr, pl, hst, hsum, -, hlen, -⟩ :=
        sparseOnlineLearner_inv (dim := dim) (k := k) n hist hdim
      have hst_len : (L.runState n hist).length ≤ 4 * (dim n + 1) * (k n + 1) := by
        rw [hst, length_encPair, encUnary_apply, List.length_replicate]
        have hpl := length_encList_le encBits pl (b := dim n) fun w hw => (hlen w hw).le
        have h1 : pl.length * (2 * dim n + 1) ≤ k n * (2 * dim n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith only [hsum, hpl, h1]
      refine ⟨by nlinarith only [hst_len], fun x hx => ?_, fun x y hx => ?_⟩
      · have hev : (encEvalIn ((n, L.runState n hist), x)).length ≤
            12 * (n + (dim n + 1) * (k n + 1)) + 12 := by
          rw [length_encEvalIn, hx]
          have hd : dim n ≤ (dim n + 1) * (k n + 1) := by nlinarith only []
          nlinarith only [hst_len, hd]
        dsimp only
        exact ⟨by nlinarith only [hev], by nlinarith only [hev]⟩
      · have hup : (EUpd (((n, L.runState n hist), x), y)).length ≤
            24 * (n + (dim n + 1) * (k n + 1)) + 26 := by
          simp only [EUpd, length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
            encBool_apply, List.length_singleton, hx]
          have hd : dim n ≤ (dim n + 1) * (k n + 1) := by nlinarith only []
          nlinarith only [hst_len, hd]
        dsimp only
        have h32 : 24 ≤ 32 * (ck + 1) + 32 := by omega
        have h26 : 26 ≤ 32 * (ck + 1) + 32 := by omega
        have hbd := hup.trans (Nat.add_le_add (Nat.mul_le_mul_right _ h32) h26)
        exact ⟨hbd, hbd⟩


end Papers.arxiv_2507_13222
