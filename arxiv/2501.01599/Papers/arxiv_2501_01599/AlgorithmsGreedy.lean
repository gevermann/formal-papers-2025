module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.Defs
public import Mathlib.Tactic.Ring

/-!
# Section 4 Algorithmic Correctness: Primitive Root Search & Streaming Greedy Matcher

This module establishes the mathematical correctness of `Fact 4.1` and `Lemma 4.2` of
`"Reflexive Digraph Reconfiguration by Orientation Strings"` (`arXiv:2501.01599`), strictly inside
`namespace Papers.arxiv_2501_01599`:

- `fact_4_1_primitive_root_complexity`: divisor-pair candidate search for `primitivePeriod y` and
  `r = n / s` checks at most `2 * (Nat.sqrt n + 1)` divisors.
- `greedyRepeatCount`, `le_greedyRepeatCount_iff`, and `lemma_4_2_streaming_complexity`: exact
  optimality of the single-pass streaming greedy $*$-subword counter for `Lemma 4.2` Parts (1)-(3).
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### `Fact 4.1`: Primitive Root Search in `O(n^{3/2})` -/

/-- Decidable check whether `d` is a positive cyclic period of `y : ZMod n → OrientationSym`. -/
def isPeriodOf {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (d : ℕ) : Bool :=
  decide (0 < d ∧ d ∣ n ∧ ∀ j : ZMod n, y (j + (d : ZMod n)) = y j)

/-- Divisor-pair candidates `[d, n / d]` generated from `0 < d ≤ Nat.sqrt n` with `d ∣ n`. -/
def periodSearchCandidates (n : ℕ) : List ℕ :=
  ((List.range (Nat.sqrt n + 1)).filter fun d ↦ decide (0 < d ∧ n % d = 0)).flatMap
    fun d ↦ [d, n / d]

/-- **Fact 4.1 (`main.tex:670-677`)**: `periodSearchCandidates n` has length at most
`2 * (Nat.sqrt n + 1)` (yielding `O(n^{3/2})` comparisons total), contains `primitivePeriod y`,
and `primitivePeriod y` is the minimum positive period among all candidates. -/
theorem fact_4_1_primitive_root_complexity {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    (periodSearchCandidates n).length ≤ 2 * (Nat.sqrt n + 1) ∧
    primitivePeriod y ∈ periodSearchCandidates n ∧
    isPeriodOf y (primitivePeriod y) = true ∧
    ∀ d ∈ periodSearchCandidates n, isPeriodOf y d = true → primitivePeriod y ≤ d := by
  have hlen : (periodSearchCandidates n).length ≤ 2 * (Nat.sqrt n + 1) := by
    dsimp only [periodSearchCandidates]
    have hfm : ∀ l : List ℕ, (l.flatMap fun d ↦ [d, n / d]).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [ih]; omega
    rw [hfm]
    exact Nat.mul_le_mul_left 2
      ((List.length_filter_le _ _).trans (by simp [List.length_range]))
  have hdvd : primitivePeriod y ∣ n := by
    let s := primitivePeriod y
    have hs_pos : 0 < s := primitivePeriod_pos y
    have hs_per : ∀ j : ZMod n, y (j + (s : ZMod n)) = y j := primitivePeriod_periodic y
    by_contra hnd
    have hmod_pos : 0 < n % s := Nat.pos_of_ne_zero (fun h0 ↦ hnd (Nat.dvd_of_mod_eq_zero h0))
    have hmod_lt : n % s < s := Nat.mod_lt n hs_pos
    have hq_per : ∀ k : ℕ, ∀ j : ZMod n, y (j + ((k * s : ℕ) : ZMod n)) = y j := by
      intro k
      induction k with
      | zero => intro j; simp
      | succ k ih =>
        intro j
        have hcast : (((k + 1) * s : ℕ) : ZMod n) = ((k * s : ℕ) : ZMod n) + (s : ZMod n) := by
          push_cast; ring
        rw [hcast, ← add_assoc, hs_per, ih]
    have hmod_per : ∀ j : ZMod n, y (j + ((n % s : ℕ) : ZMod n)) = y j := by
      intro j
      have hdiv := Nat.div_add_mod n s
      have hsub : j + ((n % s : ℕ) : ZMod n) + ((n / s * s : ℕ) : ZMod n) = j := by
        have hsum : n % s + n / s * s = n := by rw [add_comm, mul_comm]; exact hdiv
        have hcast : ((n % s : ℕ) : ZMod n) + ((n / s * s : ℕ) : ZMod n) = (n : ZMod n) := by
          rw [← Nat.cast_add, hsum]
        rw [add_assoc, hcast, ZMod.natCast_self, add_zero]
      calc y (j + ((n % s : ℕ) : ZMod n))
          = y (j + ((n % s : ℕ) : ZMod n) + ((n / s * s : ℕ) : ZMod n)) :=
              (hq_per (n / s) (j + ((n % s : ℕ) : ZMod n))).symm
        _ = y j := by rw [hsub]
    dsimp only [s] at hmod_lt
    rw [primitivePeriod_def] at hmod_lt
    exact Nat.find_min _ hmod_lt ⟨hmod_pos, hmod_per⟩
  have hmem : primitivePeriod y ∈ periodSearchCandidates n := by
    let s := primitivePeriod y
    have hs_pos : 0 < s := primitivePeriod_pos y
    have hs_dvd : s ∣ n := hdvd
    dsimp only [periodSearchCandidates]
    rw [List.mem_flatMap]
    by_cases hsq : s ≤ Nat.sqrt n
    · refine ⟨s, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · exact decide_eq_true ⟨hs_pos, Nat.mod_eq_zero_of_dvd hs_dvd⟩
      · exact List.mem_cons_self
    · let d := n / s
      have hd_mul : d * s = n := Nat.div_mul_cancel hs_dvd
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at hd_mul; have := NeZero.pos n; omega
      have hsq_lt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
        simpa [pow_two] using Nat.lt_succ_sqrt' n
      have hs_ge : Nat.sqrt n + 1 ≤ s := by omega
      have hd_le : d ≤ Nat.sqrt n := by
        by_contra hd_gt
        have : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ d * s :=
          Nat.mul_le_mul (by omega) hs_ge
        omega
      refine ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · exact decide_eq_true ⟨hd_pos, Nat.mod_eq_zero_of_dvd ⟨s, by rw [← hd_mul, mul_comm]⟩⟩
      · have hdiv : n / d = s := by
          rw [← hd_mul, mul_comm d s, Nat.mul_div_cancel _ hd_pos]
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hdiv.symm)
  have hper : isPeriodOf y (primitivePeriod y) = true := by
    unfold isPeriodOf
    exact decide_eq_true ⟨primitivePeriod_pos y, hdvd, primitivePeriod_periodic y⟩
  refine ⟨hlen, hmem, hper, fun d _ hd ↦ ?_⟩
  have hd' : 0 < d ∧ d ∣ n ∧ ∀ j : ZMod n, y (j + (d : ZMod n)) = y j := by
    unfold isPeriodOf at hd
    exact of_decide_eq_true hd
  exact Nat.find_min' _ ⟨hd'.1, hd'.2.2⟩

/-! ### `Lemma 4.2`: Streaming Greedy $*$-Subword Matcher -/

/-- Single streaming step of the greedy matcher for `u : ZMod s → OrientationSym`. -/
def greedyRepeatStep {s : ℕ} (u : ZMod s → OrientationSym)
    (c : ℕ) (a : OrientationSym) : ℕ :=
  if (u (c : ZMod s)).leStar a then c + 1 else c

theorem greedyRepeatStep_def {s : ℕ} (u : ZMod s → OrientationSym)
    (c : ℕ) (a : OrientationSym) :
    greedyRepeatStep u c a = if (u (c : ZMod s)).leStar a then c + 1 else c := rfl

/-- Total number of symbols of the periodic stream `t ↦ u (t : ZMod s)` matched greedily
against a finite input stream `L`. -/
def greedyRepeatCount {s : ℕ} (u : ZMod s → OrientationSym)
    (L : List OrientationSym) : ℕ :=
  L.foldl (greedyRepeatStep u) 0

/-- Finite list representation `[x 0, x 1, ..., x (m - 1)]` of `x : ZMod m → OrientationSym`. -/
def cycleStringList {m : ℕ} (x : ZMod m → OrientationSym) : List OrientationSym :=
  List.ofFn fun i : Fin m ↦ x (i.val : ZMod m)

theorem cycleStringList_def {m : ℕ} (x : ZMod m → OrientationSym) :
    cycleStringList x = List.ofFn fun i : Fin m ↦ x (i.val : ZMod m) := rfl

@[simp] theorem length_cycleStringList {m : ℕ} (x : ZMod m → OrientationSym) :
    (cycleStringList x).length = m := by
  simp [cycleStringList]

theorem cycleStringList_getElem {m : ℕ} (x : ZMod m → OrientationSym)
    (i : ℕ) (hi : i < (cycleStringList x).length) :
    (cycleStringList x)[i] = x (i : ZMod m) := by
  simp [cycleStringList]

private lemma foldl_greedyRepeatStep_le {s : ℕ} (u : ZMod s → OrientationSym)
    (L : List OrientationSym) (init : ℕ) :
    L.foldl (greedyRepeatStep u) init ≤ init + L.length := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    dsimp only [greedyRepeatStep]
    split_ifs <;> omega

theorem greedyRepeatCount_le_length {s : ℕ} (u : ZMod s → OrientationSym)
    (L : List OrientationSym) : greedyRepeatCount u L ≤ L.length := by
  simpa [greedyRepeatCount] using foldl_greedyRepeatStep_le u L 0

private lemma greedyRepeatCount_take_succ {s : ℕ} (u : ZMod s → OrientationSym)
    (L : List OrientationSym) (k : ℕ) (hk : k < L.length) :
    greedyRepeatCount u (L.take (k + 1)) =
      greedyRepeatStep u (greedyRepeatCount u (L.take k)) L[k] := by
  dsimp only [greedyRepeatCount]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private lemma greedyRepeatCount_take_mono {s : ℕ} (u : ZMod s → OrientationSym)
    (L : List OrientationSym) {a b : ℕ} (hab : a ≤ b) :
    greedyRepeatCount u (L.take a) ≤ greedyRepeatCount u (L.take b) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hlt : a + d < L.length
    · have := greedyRepeatCount_take_succ u L (a + d) hlt
      rw [← add_assoc, this]
      have hstep : greedyRepeatCount u (L.take (a + d)) ≤
          greedyRepeatStep u (greedyRepeatCount u (L.take (a + d))) L[a + d] := by
        dsimp only [greedyRepeatStep]; split_ifs <;> omega
      exact ih.trans hstep
    · have heq : L.take (a + (d + 1)) = L.take (a + d) :=
        (List.take_of_length_le (by omega)).trans
          (List.take_of_length_le (by omega : L.length ≤ a + d)).symm
      rw [heq]
      exact ih

/-- Exact optimality of the streaming greedy matcher: `N ≤ greedyRepeatCount u (cycleStringList x)`
iff the prefix of length `N` of `t ↦ u (t : ZMod s)` is a $*$-substring of `x`. -/
theorem le_greedyRepeatCount_iff {m s : ℕ} (u : ZMod s → OrientationSym)
    (x : ZMod m → OrientationSym) (N : ℕ) :
    N ≤ greedyRepeatCount u (cycleStringList x) ↔
      SubwordStar (fun t : Fin N ↦ u (t.val : ZMod s)) (fun i : Fin m ↦ x (i.val : ZMod m)) := by
  constructor
  · intro hN
    have hprefix : ∀ k ≤ m, ∃ α : Fin (greedyRepeatCount u ((cycleStringList x).take k)) ↪o Fin k,
        ∀ t, (u (t.val : ZMod s)).leStar (x ((α t).val : ZMod m)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.take_zero, greedyRepeatCount, List.foldl_nil]
        exact ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun t ↦ Fin.elim0 t), fun t ↦ Fin.elim0 t⟩
      | succ k ih =>
        obtain ⟨α, hα⟩ := ih (by omega)
        have hkL : k < (cycleStringList x).length := by simp; omega
        have hsucc := greedyRepeatCount_take_succ u (cycleStringList x) k hkL
        dsimp only [greedyRepeatStep] at hsucc
        have hxk : (cycleStringList x)[k] = x (k : ZMod m) := by simp [cycleStringList]
        rw [hxk] at hsucc
        by_cases hmatch : (u ((greedyRepeatCount u ((cycleStringList x).take k) : ℕ) :
            ZMod s)).leStar (x (k : ZMod m))
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmatch hn)] at hsucc
          let c := greedyRepeatCount u ((cycleStringList x).take k)
          let f : Fin (greedyRepeatCount u ((cycleStringList x).take (k + 1))) → Fin (k + 1) :=
            fun t ↦ if ht : t.val < c then ⟨(α ⟨t.val, ht⟩).val, by omega⟩ else ⟨k, by omega⟩
          have hf_sm : StrictMono f := by
            intro a b hab
            simp only [f]
            split_ifs with ha hb hb
            · exact Fin.lt_def.mpr (Fin.lt_def.mp (α.strictMono (Fin.lt_def.mpr hab)))
            · exact Fin.lt_def.mpr (α ⟨a.val, ha⟩).isLt
            · exfalso; have := b.isLt; omega
            · exfalso; have := a.isLt; have := b.isLt; omega
          refine ⟨OrderEmbedding.ofStrictMono f hf_sm, fun t ↦ ?_⟩
          simp only [OrderEmbedding.coe_ofStrictMono, f]
          split_ifs with ht
          · exact hα ⟨t.val, ht⟩
          · have hteq : t.val = c := by have := t.isLt; omega
            rw [hteq]
            simpa [c] using hmatch
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hmatch)] at hsucc
          refine ⟨OrderEmbedding.ofStrictMono (fun t ↦ ⟨(α ⟨t.val, by omega⟩).val, by omega⟩)
            (fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (α.strictMono (Fin.lt_def.mpr hab)))),
            fun t ↦ hα ⟨t.val, by omega⟩⟩
    obtain ⟨α, hα⟩ := hprefix m le_rfl
    have htake : (cycleStringList x).take m = cycleStringList x := by
      rw [List.take_of_length_le (by simp)]
    have hN' : N ≤ greedyRepeatCount u ((cycleStringList x).take m) := by rwa [htake]
    exact ⟨OrderEmbedding.ofStrictMono (fun t : Fin N ↦ α (Fin.castLE hN' t))
      (fun a b hab ↦ α.strictMono (Fin.lt_def.mpr hab)), fun t ↦ hα (Fin.castLE hN' t)⟩
  · rintro ⟨α, hα⟩
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact Nat.zero_le _
    · have hstep : ∀ t : ℕ, (ht : t < N) →
          t + 1 ≤ greedyRepeatCount u ((cycleStringList x).take ((α ⟨t, ht⟩).val + 1)) := by
        intro t ht
        induction t with
        | zero =>
          have hkL : (α ⟨0, ht⟩).val < (cycleStringList x).length := by simp
          have hsucc := greedyRepeatCount_take_succ u (cycleStringList x) (α ⟨0, ht⟩).val hkL
          have hxk : (cycleStringList x)[(α ⟨0, ht⟩).val] = x ((α ⟨0, ht⟩).val : ZMod m) := by
            simp [cycleStringList]
          rw [hxk] at hsucc
          dsimp only [greedyRepeatStep] at hsucc
          rcases Nat.eq_zero_or_pos
              (greedyRepeatCount u ((cycleStringList x).take (α ⟨0, ht⟩).val)) with hz | hpos
          · rw [hz, Nat.cast_zero] at hsucc
            have h0 := hα ⟨0, ht⟩
            simp only [Nat.cast_zero] at h0
            rw [hsucc, ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)]
          · split_ifs at hsucc <;> omega
        | succ t ih =>
          have ih' := ih (by omega)
          have hmono := greedyRepeatCount_take_mono u (cycleStringList x)
            (Nat.succ_le_of_lt (Fin.lt_def.mp (α.strictMono
              (show (⟨t, by omega⟩ : Fin N) < ⟨t + 1, ht⟩ from
                Fin.lt_def.mpr (Nat.lt_succ_self t)))))
          have hle_prev : t + 1 ≤
              greedyRepeatCount u ((cycleStringList x).take (α ⟨t + 1, ht⟩).val) :=
            ih'.trans hmono
          have hkL : (α ⟨t + 1, ht⟩).val < (cycleStringList x).length := by simp
          have hsucc := greedyRepeatCount_take_succ u (cycleStringList x) (α ⟨t + 1, ht⟩).val hkL
          have hxk : (cycleStringList x)[(α ⟨t + 1, ht⟩).val] =
              x ((α ⟨t + 1, ht⟩).val : ZMod m) := by
            simp [cycleStringList]
          rw [hxk] at hsucc
          dsimp only [greedyRepeatStep] at hsucc
          rcases eq_or_lt_of_le hle_prev with heq | hlt
          · rw [← heq] at hsucc
            have ht1 := hα ⟨t + 1, ht⟩
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ht1 hn)] at hsucc
            omega
          · split_ifs at hsucc <;> omega
      have hlast := hstep (N - 1) (by omega)
      have hmono := greedyRepeatCount_take_mono u (cycleStringList x)
        (show (α ⟨N - 1, by omega⟩).val + 1 ≤ m from (α ⟨N - 1, by omega⟩).isLt)
      have htake : (cycleStringList x).take m = cycleStringList x := by
        rw [List.take_of_length_le (by simp)]
      rw [htake] at hmono
      omega

/-- **Lemma 4.2 (`\label{lem:Complexity}`, `main.tex:682-707`)**: Mathematical correctness of
the streaming greedy counter for:
1. maximal repeat `R` such that `u^R ≤* C`,
2. `maxRepeatR x y`, and
3. membership `i ∈ shiftExtendSet x y w r` (`σ^i(√D)^{w*r} y_{i+1} ≤* C`). -/
theorem lemma_4_2_streaming_complexity {m n s : ℕ} [NeZero n] [NeZero s]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (u : ZMod s → OrientationSym) (hs : primitivePeriod y = s) (R w r : ℕ) :
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    (SubwordStar (repeatStr R u) (fun i : Fin m ↦ x (i.val : ZMod m)) ↔
      R ≤ greedyRepeatCount u (cycleStringList x) / s) ∧
    (maxRepeatR x y =
      Finset.sup Finset.univ (fun i : ZMod s ↦
        greedyRepeatCount (shiftStr i rootY) (cycleStringList x) / s)) ∧
    (∀ i : ZMod s, i ∈ shiftExtendSetWith (s := s) x y w r ↔
      w * r * s + 1 ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x)) := by
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  have h1 : ∀ (v : ZMod s → OrientationSym) (k : ℕ),
      SubwordStar (repeatStr k v) (fun i : Fin m ↦ x (i.val : ZMod m)) ↔
        k ≤ greedyRepeatCount v (cycleStringList x) / s := by
    intro v k
    change SubwordStar (fun t : Fin (k * s) ↦ v (t.val : ZMod s))
      (fun i : Fin m ↦ x (i.val : ZMod m)) ↔ _
    rw [← le_greedyRepeatCount_iff v x (k * s), Nat.le_div_iff_mul_le (NeZero.pos s)]
  refine ⟨h1 u R, ?_, fun i ↦ ?_⟩
  · rw [maxRepeatR_eq_with x y hs, maxRepeatRWith_def]
    apply le_antisymm
    · refine Finset.sup_le fun R' _ ↦ ?_
      split_ifs with hex
      · obtain ⟨i, hi⟩ := hex
        have hle := (h1 (shiftStr i rootY) R').mp hi
        exact hle.trans (Finset.le_sup (f := fun j : ZMod s ↦
          greedyRepeatCount (shiftStr j rootY) (cycleStringList x) / s) (Finset.mem_univ i))
      · exact Nat.zero_le _
    · refine Finset.sup_le fun i _ ↦ ?_
      let R' := greedyRepeatCount (shiftStr i rootY) (cycleStringList x) / s
      have hsub : SubwordStar (repeatStr R' (shiftStr i rootY))
          (fun k : Fin m ↦ x (k.val : ZMod m)) := (h1 (shiftStr i rootY) R').mpr le_rfl
      have hR'_le : R' ≤ m := by
        have hcnt := greedyRepeatCount_le_length (shiftStr i rootY) (cycleStringList x)
        rw [length_cycleStringList] at hcnt
        exact (Nat.div_le_self _ s).trans hcnt
      refine Finset.le_sup_of_le (b := R') (Finset.mem_range.mpr (by omega)) ?_
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨i, hsub⟩ hn]
  · rw [mem_shiftExtendSetWith]
    have hiff : SubwordStar (repeatStrPlusOne (w * r) rootY i)
        (fun k : Fin m ↦ x (k.val : ZMod m)) ↔
        SubwordStar (fun t : Fin (w * r * s + 1) ↦ shiftStr i rootY (t.val : ZMod s))
          (fun k : Fin m ↦ x (k.val : ZMod m)) := by
      constructor <;> rintro ⟨α, hα⟩ <;> refine ⟨α, fun t ↦ ?_⟩
      · have ht := hα t; rwa [repeatStrPlusOne_apply] at ht
      · have ht := hα t; rwa [repeatStrPlusOne_apply]
    rw [hiff, le_greedyRepeatCount_iff (shiftStr i rootY) x (w * r * s + 1)]

end Papers.arxiv_2501_01599
