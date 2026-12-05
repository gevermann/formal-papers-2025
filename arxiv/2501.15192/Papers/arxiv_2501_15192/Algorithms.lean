module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15192.PolyTimeRaw
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card

/-!
# Polynomial-Time Muller Construction for the Automatic Baire Property (Section 4.1)

Formalization of Section 4.1 of Ludwig Staiger, *A Polynomial-Time Algorithm for the Automatic
Baire Property* (`arXiv:2501.15192`), linking the polynomial-time raw algorithms in
`PolyTimeRaw` to their exact reachability, terminal SCC, and `ω`-language semantics.

## Main definitions

* `Papers.arxiv_2501_15192.IsWeakBuchi`: weak deterministic Büchi automaton condition
  (`∀ Z ∈ LOOP_B, Z ⊆ T ∨ Z ∩ T = ∅`, Section 4.2, lines 608–609).
* `Papers.arxiv_2501_15192.mergedFinDA`: quotient deterministic automaton `A₁` collapsing
  each terminal strongly connected component to a single sink state (Section 4.1).
* `Papers.arxiv_2501_15192.baireMullerConstruction`: Section 4.1 algorithm constructing
  Muller automata `(A₁, T₁)` and `(A₂, T₂)` from `(A, T)`.

## Main results

* `Papers.arxiv_2501_15192.hasReach_reachMat_iff`: exact correctness of `reachMat`.
* `Papers.arxiv_2501_15192.baireMullerConstruction_polyTime`: `baireMullerConstruction` is
  computable in polynomial time under `encFinMuller`.
* `Papers.arxiv_2501_15192.baireMullerConstruction_spec`: exact semantic and topological
  correctness of `(A₁, T₁)` and `(A₂, T₂)` (Section 4.1).
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.Automata Cslib.ωSequence Cslib.ωLanguage Cslib.Complexity
open Turing Turing.MultiTapeTM Set Filter

/-! ### Weak Büchi automata -/

/-- A deterministic Büchi automaton `(B, T)` is *weak* (Section 4.2, lines 608–609) if every
loop `Z ∈ LOOP_B` is either contained in `T` or disjoint from `T`. -/
def IsWeakBuchi {S X : Type*} (B : DA.Buchi S X) : Prop :=
  ∀ Z ∈ loopSet B.toDA, Z ⊆ B.accept ∨ Disjoint Z B.accept

theorem isWeakBuchi_iff {S X : Type*} {B : DA.Buchi S X} :
    IsWeakBuchi B ↔ ∀ Z ∈ loopSet B.toDA, Z ⊆ B.accept ∨ Disjoint Z B.accept := by
  rfl

/-! ### Correctness of raw transition lookup and `reachMat` -/

private theorem getElem?_flatMap_range {α : Type*} {m k : ℕ} {f : ℕ → List α}
    (hlen : ∀ i < m, (f i).length = k) {a b : ℕ} (ha : a < m) (hb : b < k) :
    ((List.range m).flatMap f)[a * k + b]? = (f a)[b]? := by
  have haux : ∀ (l : List ℕ) (j : ℕ) (hj : j < l.length),
      (∀ x ∈ l, (f x).length = k) →
      (l.flatMap f)[j * k + b]? = (f (l[j]'hj))[b]? := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j hj hl
      rw [List.flatMap_cons]
      have hx : (f x).length = k := hl x List.mem_cons_self
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem?_append_left (by rw [hx]; exact hb)]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hge : (f x).length ≤ (j' + 1) * k + b := by
          rw [hx, Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem?_append_right hge, hx]
        have hsub : (j' + 1) * k + b - k = j' * k + b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsub]
        exact ih j' (by simp at hj; omega) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  have hlt : a < (List.range m).length := by simp [ha]
  simpa [List.getElem_range] using
    haux (List.range m) a hlt (fun y hy => hlen y (List.mem_range.mp hy))

theorem finDA_transBits_eq_range (B : FinDA) (f : ℕ → ℕ → ℕ)
    (hf : ∀ (s : Fin B.numStates) (x : Fin B.numSymbols), (B.delta s x).val = f s.val x.val) :
    B.transBits =
      (List.range B.numStates).flatMap fun q =>
        (List.range B.numSymbols).flatMap fun x =>
          (List.range B.numStates).map fun t => f q x == t := by
  have hlen : B.transBits.length =
      ((List.range B.numStates).flatMap fun q =>
        (List.range B.numSymbols).flatMap fun x =>
          (List.range B.numStates).map fun t => f q x == t).length := by
    rw [FinDA.length_transBits]
    simp [List.length_flatMap, Nat.mul_assoc]
  apply List.ext_getElem?
  intro k
  by_cases hk : k < B.numStates * B.numSymbols * B.numStates
  · set n := B.numStates
    set r := B.numSymbols
    have hn_pos : 0 < n := B.numStates_pos
    have hr_pos : 0 < r := B.numSymbols_pos
    set t := k % n
    set qx := k / n
    set x := qx % r
    set q := qx / r
    have ht : t < n := Nat.mod_lt k hn_pos
    have hqx : qx < n * r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n]; exact hk)
    have hx : x < r := Nat.mod_lt qx hr_pos
    have hq : q < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm r]; exact hqx)
    have hk_eq : k = (q * r + x) * n + t := by
      have h1 : qx = q * r + x := by rw [Nat.mul_comm]; exact (Nat.div_add_mod qx r).symm
      have h2 : k = qx * n + t := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k n).symm
      rw [h2, h1]
    have hk_eq2 : (q * r + x) * n + t = q * (r * n) + (x * n + t) := by ring
    have hinner : x * n + t < r * n := by
      rw [Nat.mul_comm x]
      exact Nat.mul_add_lt_mul_of_lt_of_lt hx ht
    rw [hk_eq, FinDA.getElem?_transBits B hq hx ht, hk_eq2]
    rw [getElem?_flatMap_range (k := r * n) (fun _ _ => by simp [List.length_flatMap]) hq hinner]
    rw [getElem?_flatMap_range (k := n) (fun _ _ => by simp) hx ht]
    rw [List.getElem?_eq_getElem (by simp [ht])]
    simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, beq_iff_eq, Fin.ext_iff, hf ⟨q, hq⟩ ⟨x, hx⟩]
  · rw [List.getElem?_eq_none (by rw [FinDA.length_transBits]; omega),
      List.getElem?_eq_none (by rw [← hlen, FinDA.length_transBits]; omega)]

private theorem getD_flatMap_range_map {n : ℕ} (f : ℕ → ℕ → Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    ((List.range n).flatMap fun a => (List.range n).map (f a)).getD (u * n + v) false = f u v := by
  have haux : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun a => (List.range n).map (f a)).getD (i * n + v) false =
        f (l[i]'hi) v := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi
      rw [List.flatMap_cons]
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [hv]), List.getElem?_eq_getElem (by simp [hv])]
        simp
      | succ i' =>
        simp only [List.getElem_cons_succ, List.getD_eq_getElem?_getD]
        have hlen : ((List.range n).map (f a)).length = n := by simp
        have hge : ((List.range n).map (f a)).length ≤ (i' + 1) * n + v := by
          rw [hlen, Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem?_append_right hge, hlen,
          show (i' + 1) * n + v - n = i' * n + v by rw [Nat.add_mul, Nat.one_mul]; omega]
        simpa only [List.getD_eq_getElem?_getD] using ih i' (by simp at hi; omega)
  have hlt : u < (List.range n).length := by simp [hu]
  simpa [List.getElem_range] using haux (List.range n) u hlt

private theorem rawTrans_toRaw (A : FinDA) {s x t : ℕ}
    (hs : s < A.numStates) (hx : x < A.numSymbols) (ht : t < A.numStates) :
    rawTrans A.toRaw s x t = decide (A.delta ⟨s, hs⟩ ⟨x, hx⟩ = ⟨t, ht⟩) := by
  rw [rawTrans_eq, rawTB_eq, rawR_eq, rawN_eq, FinDA.toRaw_eq]
  simp only [List.getD_eq_getElem?_getD]
  rw [A.getElem?_transBits hs hx ht]
  rfl

private theorem rawAdj_toRaw (A : FinDA) {u v : ℕ}
    (hu : u < A.numStates) (hv : v < A.numStates) :
    rawAdj A.toRaw u v = true ↔ ∃ x : Fin A.numSymbols, A.delta ⟨u, hu⟩ x = ⟨v, hv⟩ := by
  have hr : rawR A.toRaw = A.numSymbols := by rw [rawR_eq, FinDA.toRaw_eq]
  rw [rawAdj_eq, hr]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨x, hx, htx⟩
    rw [rawTrans_toRaw A hu hx hv] at htx
    exact ⟨⟨x, hx⟩, of_decide_eq_true htx⟩
  · rintro ⟨⟨x, hx⟩, hdx⟩
    refine ⟨x, hx, ?_⟩
    rw [rawTrans_toRaw A hu hx hv]
    simp [hdx]

theorem rawDelta_toRaw (A : FinDA) {s x : ℕ}
    (hs : s < A.numStates) (hx : x < A.numSymbols) :
    rawDelta A.toRaw s x = (A.delta ⟨s, hs⟩ ⟨x, hx⟩).val := by
  have hn : rawN A.toRaw = A.numStates := by rw [rawN_eq, FinDA.toRaw_eq]
  rw [rawDelta_eq, hn]
  cases hfind : (List.range A.numStates).find? (fun t => rawTrans A.toRaw s x t) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (A.delta ⟨s, hs⟩ ⟨x, hx⟩).val
      (List.mem_range.mpr (A.delta ⟨s, hs⟩ ⟨x, hx⟩).isLt)
    rw [rawTrans_toRaw A hs hx (A.delta ⟨s, hs⟩ ⟨x, hx⟩).isLt] at hnone
    simp at hnone
  | some t =>
    have htlt : t < A.numStates := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hdec := List.find?_some (p := fun t => rawTrans A.toRaw s x t) hfind
    rw [rawTrans_toRaw A hs hx htlt] at hdec
    have heq : A.delta ⟨s, hs⟩ ⟨x, hx⟩ = ⟨t, htlt⟩ := of_decide_eq_true hdec
    simp [heq]

private theorem hasReach_iterate_iff (A : FinDA) :
    ∀ k : ℕ, ∀ u v : Fin A.numStates,
      hasReach ((reachStep A.toRaw)^[k] (reachInit A.numStates)) A.numStates u.val v.val = true ↔
        ∃ w : List (Fin A.numSymbols), w.length ≤ k ∧ A.toDA.mtr u w = v := by
  intro k
  induction k with
  | zero =>
    intro u v
    rw [Function.iterate_zero_apply, hasReach_eq, reachInit_eq,
      getD_flatMap_range_map _ u.isLt v.isLt, beq_iff_eq]
    constructor
    · intro h
      exact ⟨[], le_rfl, by rw [FLTS.mtr_nil_eq]; exact Fin.ext h⟩
    · rintro ⟨w, hw, hmtr⟩
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
      subst hnil
      rw [FLTS.mtr_nil_eq] at hmtr
      exact congrArg Fin.val hmtr
  | succ k ih =>
    intro u v
    rw [Function.iterate_succ_apply', hasReach_eq, reachStep_eq]
    have hn : rawN A.toRaw = A.numStates := by rw [rawN_eq, FinDA.toRaw_eq]
    rw [hn, getD_flatMap_range_map _ u.isLt v.isLt]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, ← hasReach_eq]
    constructor
    · rintro (hprev | ⟨w, hw, hreach, hadj⟩)
      · obtain ⟨word, hlen, hmtr⟩ := (ih u v).mp hprev
        exact ⟨word, Nat.le_succ_of_le hlen, hmtr⟩
      · obtain ⟨word, hlen, hmtr⟩ := (ih u ⟨w, hw⟩).mp hreach
        obtain ⟨x, hx⟩ := (rawAdj_toRaw A hw v.isLt).mp hadj
        refine ⟨word ++ [x], by simp; omega, ?_⟩
        rw [FLTS.mtr_append_eq, hmtr, mtr_cons, FLTS.mtr_nil_eq, FinDA.toDA_tr, hx]
    · rintro ⟨word, hlen, hmtr⟩
      by_cases hle : word.length ≤ k
      · exact Or.inl ((ih u v).mpr ⟨word, hle, hmtr⟩)
      · have hne : word ≠ [] := by intro h; subst h; simp at hle
        obtain ⟨pref, x, rfl⟩ : ∃ pref x, word = pref ++ [x] :=
          ⟨word.dropLast, word.getLast hne, (List.dropLast_append_getLast hne).symm⟩
        rw [FLTS.mtr_append_eq, mtr_cons, FLTS.mtr_nil_eq, FinDA.toDA_tr] at hmtr
        refine Or.inr ⟨(A.toDA.mtr u pref).val, (A.toDA.mtr u pref).isLt, ?_, ?_⟩
        · exact (ih u (A.toDA.mtr u pref)).mpr ⟨pref, by simp at hlen; omega, rfl⟩
        · exact (rawAdj_toRaw A (A.toDA.mtr u pref).isLt v.isLt).mpr ⟨x, hmtr⟩

private theorem exists_short_word (A : FinDA) {u v : Fin A.numStates}
    (h : ∃ w : List (Fin A.numSymbols), A.toDA.mtr u w = v) :
    ∃ w : List (Fin A.numSymbols), w.length ≤ A.numStates ∧ A.toDA.mtr u w = v := by
  classical
  let P : ℕ → Prop := fun m => ∃ w : List (Fin A.numSymbols), w.length = m ∧ A.toDA.mtr u w = v
  have hex : ∃ m, P m := by
    obtain ⟨w, hw⟩ := h
    exact ⟨w.length, w, rfl, hw⟩
  let m := Nat.find hex
  obtain ⟨w, hwlen, hwmtr⟩ := Nat.find_spec hex
  refine ⟨w, ?_, hwmtr⟩
  by_contra hgt
  have hlt : A.numStates < m + 1 := by omega
  let f : Fin (m + 1) → Fin A.numStates := fun i => A.toDA.mtr u (w.take i.val)
  have hcard : Fintype.card (Fin A.numStates) < Fintype.card (Fin (m + 1)) := by
    simpa [Fintype.card_fin] using hlt
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have horder : ∃ a b : Fin (m + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
    · exact ⟨i, j, h1, heq⟩
    · exact ⟨j, i, h2, heq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := horder
  let w' := w.take a.val ++ w.drop b.val
  have hw'_len : w'.length < m := by
    simp only [w', List.length_append, List.length_take, List.length_drop, hwlen]
    omega
  have hw'_mtr : A.toDA.mtr u w' = v := by
    rw [FLTS.mtr_append_eq]
    have hfab' : A.toDA.mtr u (w.take a.val) = A.toDA.mtr u (w.take b.val) := hfab
    rw [hfab', ← FLTS.mtr_append_eq, List.take_append_drop, hwmtr]
  exact Nat.find_min hex hw'_len ⟨w', rfl, hw'_mtr⟩

/-- Exact graph-theoretic specification of `reachMat`: bit `(u, v)` is `true` iff `v` is
reachable from `u` in `A`. -/
theorem hasReach_reachMat_iff (A : FinDA) (u v : Fin A.numStates) :
    hasReach (reachMat A.toRaw) A.numStates u.val v.val = true ↔
      ∃ w : List (Fin A.numSymbols), A.toDA.mtr u w = v := by
  rw [reachMat_eq]
  have hn : rawN A.toRaw = A.numStates := by rw [rawN_eq, FinDA.toRaw_eq]
  rw [hn, hasReach_iterate_iff]
  exact ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, exists_short_word A⟩

/-! ### Terminal SCC characterization on `FinDA` -/

theorem isTermState_iff (A : FinDA) (s : Fin A.numStates) :
    isTermState (reachMat A.toRaw) A.numStates A.start.val s.val = true ↔
      ∃ Z ∈ terminalSccSet A.toDA, s ∈ Z := by
  set R := reachMat A.toRaw
  rw [isTermState_eq, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hs0, hall⟩
    obtain ⟨w0, hw0⟩ := (hasReach_reachMat_iff A A.start s).mp hs0
    let Z : Set (Fin A.numStates) := { u | ∃ w : List (Fin A.numSymbols), A.toDA.mtr s w = u }
    have hsZ : s ∈ Z := ⟨[], FLTS.mtr_nil_eq⟩
    have hclosed : ∀ u ∈ Z, ∀ x : Fin A.numSymbols, A.toDA.tr u x ∈ Z := by
      rintro u ⟨w, rfl⟩ x
      exact ⟨w ++ [x], by rw [FLTS.mtr_append_eq, mtr_cons, FLTS.mtr_nil_eq]⟩
    have hback : ∀ u ∈ Z, ∃ w : List (Fin A.numSymbols), A.toDA.mtr u w = s := by
      rintro u ⟨w, rfl⟩
      have h1 : hasReach R A.numStates s.val (A.toDA.mtr s w).val = true :=
        (hasReach_reachMat_iff A s _).mpr ⟨w, rfl⟩
      have h2 := hall (A.toDA.mtr s w).val (List.mem_range.mpr (A.toDA.mtr s w).isLt)
      simp only [h1, Bool.not_true, Bool.false_or] at h2
      exact (hasReach_reachMat_iff A _ s).mp h2
    have hloop : Z ∈ loopSet A.toDA := by
      rw [mem_loopSet_iff_induced]
      refine ⟨⟨w0, by simpa [FinDA.toDA_start, hw0] using hsZ⟩,
        ⟨s, hsZ, ⟨0, A.numSymbols_pos⟩, hclosed s hsZ _⟩, ?_⟩
      intro a ha b hb
      obtain ⟨w₁, hw₁⟩ := hback a ha
      obtain ⟨w₂, hw₂⟩ := hb
      have hpath : A.toDA.mtr a (w₁ ++ w₂) = b := by
        rw [FLTS.mtr_append_eq, hw₁, hw₂]
      have hstay : ∀ (p : List (Fin A.numSymbols)) (q : Fin A.numStates), q ∈ Z →
          Relation.ReflTransGen
            (fun x y => x ∈ Z ∧ y ∈ Z ∧ ∃ c : Fin A.numSymbols, A.toDA.tr x c = y)
            q (A.toDA.mtr q p) := by
        intro p
        induction p with
        | nil => intro q _; rw [FLTS.mtr_nil_eq]
        | cons c cs ih =>
          intro q hq
          rw [mtr_cons]
          exact Relation.ReflTransGen.head ⟨hq, hclosed q hq c, c, rfl⟩ (ih _ (hclosed q hq c))
      simpa [hpath] using hstay (w₁ ++ w₂) a ha
    have hclosed_mtr : ∀ u ∈ Z, ∀ w : List (Fin A.numSymbols), A.toDA.mtr u w ∈ Z := by
      intro u hu w
      induction w generalizing u with
      | nil => simpa [FLTS.mtr_nil_eq] using hu
      | cons c cs ih =>
        rw [mtr_cons]
        exact ih (A.toDA.tr u c) (hclosed u hu c)
    have hterm : Z ∈ terminalSccSet A.toDA :=
      (mem_terminalSccSet_iff_closed hloop).mpr hclosed_mtr
    exact ⟨Z, hterm, hsZ⟩
  · rintro ⟨Z, hZ, hsZ⟩
    have hZloop : Z ∈ loopSet A.toDA := (mem_sccSet.mp (mem_terminalSccSet.mp hZ).1).1
    obtain ⟨u0, hu0⟩ := (mem_loopSet_iff.mp hZloop).1
    obtain ⟨w1, -, hw1, -⟩ := (mem_loopSet_iff.mp hZloop).2 _ hu0 s hsZ
    refine ⟨(hasReach_reachMat_iff A A.start s).mpr ⟨u0 ++ w1, by
      rw [FLTS.mtr_append_eq, ← FinDA.toDA_start, hw1]⟩, fun u hu => ?_⟩
    have hult : u < A.numStates := List.mem_range.mp hu
    cases hsu : hasReach R A.numStates s.val u with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      obtain ⟨w, hw⟩ := (hasReach_reachMat_iff A s ⟨u, hult⟩).mp hsu
      have huZ : ⟨u, hult⟩ ∈ Z := hw ▸ terminalScc_closed hZ hsZ w
      obtain ⟨w', -, hw', -⟩ := (mem_loopSet_iff.mp hZloop).2 ⟨u, hult⟩ huZ s hsZ
      exact (hasReach_reachMat_iff A ⟨u, hult⟩ s).mpr ⟨w', hw'⟩

private theorem terminalScc_eq_reachSet (A : FinDA) {Z : Set (Fin A.numStates)}
    (hZ : Z ∈ terminalSccSet A.toDA) {s : Fin A.numStates} (hs : s ∈ Z) :
    Z = { u : Fin A.numStates | hasReach (reachMat A.toRaw) A.numStates s.val u.val = true } := by
  ext u
  simp only [Set.mem_ofPred_eq, hasReach_reachMat_iff]
  constructor
  · intro hu
    have hZloop := (mem_sccSet.mp (mem_terminalSccSet.mp hZ).1).1
    obtain ⟨w, -, hw, -⟩ := (mem_loopSet_iff.mp hZloop).2 s hs u hu
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact terminalScc_closed hZ hs w

private theorem termRepOf_spec (A : FinDA) {s : Fin A.numStates}
    (hs : isTermState (reachMat A.toRaw) A.numStates A.start.val s.val = true) :
    let R := reachMat A.toRaw
    let rep := termRepOf R A.numStates s.val
    rep < A.numStates ∧
      isTermRep R A.numStates A.start.val rep = true ∧
      hasReach R A.numStates s.val rep = true ∧
      hasReach R A.numStates rep s.val = true := by
  set R := reachMat A.toRaw
  have hself : hasReach R A.numStates s.val s.val = true :=
    (hasReach_reachMat_iff A s s).mpr ⟨[], FLTS.mtr_nil_eq⟩
  have hne : ((List.range A.numStates).find? fun u => hasReach R A.numStates s.val u).isSome := by
    rw [List.find?_isSome]
    exact ⟨s.val, List.mem_range.mpr s.isLt, hself⟩
  obtain ⟨rep, hfind⟩ := Option.isSome_iff_exists.mp hne
  have hrepeq : termRepOf R A.numStates s.val = rep := by simp [termRepOf_eq, hfind]
  have hlt : rep < A.numStates := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hsr : hasReach R A.numStates s.val rep = true :=
    List.find?_some (p := fun u => hasReach R A.numStates s.val u) hfind
  obtain ⟨Z, hZ, hsZ⟩ := (isTermState_iff A s).mp hs
  have hZeq := terminalScc_eq_reachSet A hZ hsZ
  have hrepZ : ⟨rep, hlt⟩ ∈ Z := by rw [hZeq]; exact hsr
  have hZeq' := terminalScc_eq_reachSet A hZ hrepZ
  have hrs : hasReach R A.numStates rep s.val = true := by
    have : s ∈ Z := hsZ
    rwa [hZeq'] at this
  have hrepTerm : isTermState R A.numStates A.start.val rep = true :=
    (isTermState_iff A ⟨rep, hlt⟩).mpr ⟨Z, hZ, hrepZ⟩
  have hmin : (List.range rep).all (fun u => !hasReach R A.numStates rep u) = true := by
    rw [List.all_eq_true]
    intro u hu
    have hult : u < rep := List.mem_range.mp hu
    have hu_n : u < A.numStates := lt_trans hult hlt
    rw [Bool.not_eq_true']
    by_contra hru
    have hru' : hasReach R A.numStates rep u = true := by
      cases h : hasReach R A.numStates rep u <;> simp_all
    have huZ : ⟨u, hu_n⟩ ∈ Z := by rw [hZeq']; exact hru'
    have hsu : hasReach R A.numStates s.val u = true := by
      have : (⟨u, hu_n⟩ : Fin A.numStates) ∈ Z := huZ
      rwa [hZeq] at this
    have hfirst := List.find?_eq_some_iff_append.mp hfind
    rcases hfirst with ⟨-, as, bs, hrange, hnone⟩
    have hlen_as : as.length = rep := by
      have hget := congrArg (fun l => l[as.length]?) hrange
      have has_lt : as.length < (List.range A.numStates).length := by
        rw [hrange]; simp
      rw [List.getElem?_eq_getElem has_lt, List.getElem_range] at hget
      have hget' : some as.length = some rep := by
        simpa only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          using hget
      exact Option.some.inj hget'
    have hu_in_as : u ∈ as := by
      have hget := congrArg (fun l => l[u]?) hrange
      have hu_lt : u < (List.range A.numStates).length := by simp [hu_n]
      rw [List.getElem?_eq_getElem hu_lt, List.getElem_range,
        List.getElem?_append_left (by omega)] at hget
      have : as[u]'(by omega) = u := by
        rw [List.getElem?_eq_getElem (by omega)] at hget
        exact Option.some.inj hget.symm
      rw [← this]
      exact List.getElem_mem (by omega)
    exact absurd hsu (by simpa using hnone u hu_in_as)
  refine ⟨by rwa [hrepeq], ?_, by rwa [hrepeq], by rwa [hrepeq]⟩
  rw [hrepeq, isTermRep_eq, hrepTerm, hmin]
  rfl

theorem termRepOf_eq_of_same_scc (A : FinDA) {Z : Set (Fin A.numStates)}
    (hZ : Z ∈ terminalSccSet A.toDA) {s t : Fin A.numStates} (hs : s ∈ Z) (ht : t ∈ Z) :
    termRepOf (reachMat A.toRaw) A.numStates s.val =
      termRepOf (reachMat A.toRaw) A.numStates t.val := by
  have h1 := terminalScc_eq_reachSet A hZ hs
  have h2 := terminalScc_eq_reachSet A hZ ht
  have heq : ∀ u < A.numStates,
      hasReach (reachMat A.toRaw) A.numStates s.val u =
        hasReach (reachMat A.toRaw) A.numStates t.val u := by
    intro u hu
    apply Bool.eq_iff_iff.mpr
    have hmem : (⟨u, hu⟩ : Fin A.numStates) ∈ Z ↔ (⟨u, hu⟩ : Fin A.numStates) ∈ Z := Iff.rfl
    conv_lhs at hmem => rw [h1]
    conv_rhs at hmem => rw [h2]
    exact hmem
  have hfind_eq :
      (List.range A.numStates).find? (fun u => hasReach (reachMat A.toRaw) A.numStates s.val u) =
      (List.range A.numStates).find?
        (fun u => hasReach (reachMat A.toRaw) A.numStates t.val u) := by
    have hcongr : ∀ l : List ℕ, (∀ u ∈ l, u < A.numStates) →
        l.find? (fun u => hasReach (reachMat A.toRaw) A.numStates s.val u) =
        l.find? (fun u => hasReach (reachMat A.toRaw) A.numStates t.val u) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.find?_cons]
        rw [heq a (hl a List.mem_cons_self)]
        cases hasReach (reachMat A.toRaw) A.numStates t.val a
        · exact ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
        · rfl
    exact hcongr (List.range A.numStates) fun u hu => List.mem_range.mp hu
  have hs_term : isTermState (reachMat A.toRaw) A.numStates A.start.val s.val = true :=
    (isTermState_iff A s).mpr ⟨Z, hZ, hs⟩
  have hself : hasReach (reachMat A.toRaw) A.numStates s.val s.val = true :=
    (hasReach_reachMat_iff A s s).mpr ⟨[], FLTS.mtr_nil_eq⟩
  have hne : ((List.range A.numStates).find?
      fun u => hasReach (reachMat A.toRaw) A.numStates s.val u).isSome := by
    rw [List.find?_isSome]
    exact ⟨s.val, List.mem_range.mpr s.isLt, hself⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hne
  rw [termRepOf_eq, termRepOf_eq, ← hfind_eq, hr]
  rfl

theorem termRepOf_of_isTermRep (A : FinDA) {rep : ℕ} (hlt : rep < A.numStates)
    (hrep : isTermRep (reachMat A.toRaw) A.numStates A.start.val rep = true) :
    termRepOf (reachMat A.toRaw) A.numStates rep = rep := by
  set R := reachMat A.toRaw
  rw [isTermRep_eq, Bool.and_eq_true, List.all_eq_true] at hrep
  obtain ⟨hrep_lt, hrep_is, hsr, hrs⟩ := termRepOf_spec A (s := ⟨rep, hlt⟩) hrep.1
  set r' := termRepOf R A.numStates rep
  have hsr' : hasReach R A.numStates rep r' = true := hsr
  have hrs' : hasReach (reachMat A.toRaw) A.numStates r' rep = true := hrs
  have hge : rep ≤ r' := by
    by_contra hlt'
    have hnot := hrep.2 r' (List.mem_range.mpr (by omega))
    simp [hsr'] at hnot
  have hle : r' ≤ rep := by
    rw [isTermRep_eq, Bool.and_eq_true, List.all_eq_true] at hrep_is
    by_contra hgt'
    have hnot := hrep_is.2 rep (List.mem_range.mpr (by omega))
    simp [hrs'] at hnot
  omega

theorem mem_termReps_iff (A : FinDA) (rep : ℕ) :
    rep ∈ termReps A.toRaw (reachMat A.toRaw) ↔
      rep < A.numStates ∧ isTermRep (reachMat A.toRaw) A.numStates A.start.val rep = true := by
  rw [termReps_eq, rawN_eq, rawStart_eq, FinDA.toRaw_eq, List.mem_filter, List.mem_range]

theorem terminalSccSet_iff_termReps (A : FinDA) (Z : Set (Fin A.numStates)) :
    Z ∈ terminalSccSet A.toDA ↔
      ∃ rep ∈ termReps A.toRaw (reachMat A.toRaw),
        Z = { u : Fin A.numStates | hasReach (reachMat A.toRaw) A.numStates rep u.val = true } := by
  set R := reachMat A.toRaw
  constructor
  · intro hZ
    have hZloop := (mem_sccSet.mp (mem_terminalSccSet.mp hZ).1).1
    obtain ⟨s, hs⟩ := mem_loopSet_nonempty hZloop
    have hsTerm : isTermState R A.numStates A.start.val s.val = true :=
      (isTermState_iff A s).mpr ⟨Z, hZ, hs⟩
    obtain ⟨hlt, hrep, hsr, _⟩ := termRepOf_spec A hsTerm
    have hrepZ : ⟨termRepOf R A.numStates s.val, hlt⟩ ∈ Z := by
      rw [terminalScc_eq_reachSet A hZ hs]
      exact hsr
    exact ⟨termRepOf R A.numStates s.val, (mem_termReps_iff A _).mpr ⟨hlt, hrep⟩,
      terminalScc_eq_reachSet A hZ hrepZ⟩
  · rintro ⟨rep, hrep_mem, rfl⟩
    obtain ⟨hlt, hrep⟩ := (mem_termReps_iff A rep).mp hrep_mem
    have hterm : isTermState R A.numStates A.start.val rep = true := by
      rw [isTermRep_eq, Bool.and_eq_true] at hrep
      exact hrep.1
    obtain ⟨Z, hZ, hrepZ⟩ := (isTermState_iff A ⟨rep, hlt⟩).mp hterm
    rwa [← terminalScc_eq_reachSet A hZ hrepZ]

/-! ### Section 4.1: Quotient automaton `A₁` and `baireMullerConstruction` -/

private theorem quotState_mem_keptStates (A : FinDA) (s : Fin A.numStates) :
    quotState A.toRaw (reachMat A.toRaw) s.val ∈ keptStates A.toRaw (reachMat A.toRaw) := by
  set R := reachMat A.toRaw
  have hn : rawN A.toRaw = A.numStates := by rw [rawN_eq, FinDA.toRaw_eq]
  have hs0 : rawStart A.toRaw = A.start.val := by rw [rawStart_eq, FinDA.toRaw_eq]
  rw [keptStates_eq, quotState_eq, hn, hs0, List.mem_filter, List.mem_range]
  cases hs : isTermState R A.numStates A.start.val s.val with
  | false =>
    simp [s.isLt, hs]
  | true =>
    obtain ⟨hlt, hrep, -, -⟩ := termRepOf_spec A hs
    simp only [↓reduceIte, Bool.or_eq_true]
    exact ⟨hlt, Or.inr hrep⟩

theorem quotIdx_lt_keptStates (A : FinDA) (s : Fin A.numStates) :
    quotIdx A.toRaw (reachMat A.toRaw) s.val < (keptStates A.toRaw (reachMat A.toRaw)).length := by
  rw [quotIdx_eq]
  exact List.idxOf_lt_length_of_mem (quotState_mem_keptStates A s)

theorem keptStates_getElem_lt (A : FinDA)
    (q : Fin (keptStates A.toRaw (reachMat A.toRaw)).length) :
    (keptStates A.toRaw (reachMat A.toRaw))[q.val] < A.numStates := by
  have hmem := List.getElem_mem q.isLt
  generalize (keptStates A.toRaw (reachMat A.toRaw))[q.val] = x at hmem ⊢
  rw [keptStates_eq, rawN_eq, FinDA.toRaw_eq, List.mem_filter, List.mem_range] at hmem
  exact hmem.1

/-- The quotient deterministic automaton `A₁` of Section 4.1 (lines 570–582), merging each
terminal strongly connected component `Z ∈ SCC_A^t` into a single absorbing sink state. -/
@[expose] def mergedFinDA (A : FinDA) : FinDA where
  numStates := (keptStates A.toRaw (reachMat A.toRaw)).length
  numSymbols := A.numSymbols
  start := ⟨quotIdx A.toRaw (reachMat A.toRaw) A.start.val, quotIdx_lt_keptStates A A.start⟩
  numSymbols_pos := A.numSymbols_pos
  delta q x :=
    let s : Fin A.numStates :=
      ⟨(keptStates A.toRaw (reachMat A.toRaw))[q.val], keptStates_getElem_lt A q⟩
    ⟨quotIdx A.toRaw (reachMat A.toRaw) (A.delta s x).val, quotIdx_lt_keptStates A (A.delta s x)⟩

theorem mergedFinDA_numStates (A : FinDA) :
    (mergedFinDA A).numStates = (keptStates A.toRaw (reachMat A.toRaw)).length := by
  rfl

theorem mergedFinDA_numStates_le (A : FinDA) : (mergedFinDA A).numStates ≤ A.numStates := by
  change (keptStates A.toRaw (reachMat A.toRaw)).length ≤ A.numStates
  rw [keptStates_eq, rawN_eq, FinDA.toRaw_eq]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Quotient projection `π : S → S'` mapping every state in a terminal SCC to its unique sink
representative and fixing all other states. -/
def quotMap (A : FinDA) (s : Fin A.numStates) : Fin (mergedFinDA A).numStates :=
  ⟨quotIdx A.toRaw (reachMat A.toRaw) s.val, quotIdx_lt_keptStates A s⟩

theorem quotMap_val (A : FinDA) (s : Fin A.numStates) :
    (quotMap A s).val = quotIdx A.toRaw (reachMat A.toRaw) s.val := by
  rfl

theorem quotMap_delta (A : FinDA) (s : Fin A.numStates) (x : Fin A.numSymbols) :
    (mergedFinDA A).delta (quotMap A s) x = quotMap A (A.delta s x) := by
  set R := reachMat A.toRaw
  set ks := keptStates A.toRaw R
  have hn : rawN A.toRaw = A.numStates := by rw [rawN_eq, FinDA.toRaw_eq]
  have hs0 : rawStart A.toRaw = A.start.val := by rw [rawStart_eq, FinDA.toRaw_eq]
  apply Fin.ext
  change quotIdx A.toRaw R
      (A.delta ⟨ks[quotIdx A.toRaw R s.val]'(quotIdx_lt_keptStates A s), _⟩ x).val =
    quotIdx A.toRaw R (A.delta s x).val
  have hget : ks[quotIdx A.toRaw R s.val]'(quotIdx_lt_keptStates A s) =
      quotState A.toRaw R s.val := by
    simp only [quotIdx_eq]
    exact List.getElem_idxOf (by rw [← quotIdx_eq]; exact quotIdx_lt_keptStates A s)
  cases hs : isTermState R A.numStates A.start.val s.val with
  | false =>
    have hq : quotState A.toRaw R s.val = s.val := by
      rw [quotState_eq, hn, hs0, hs]; rfl
    have hfin : (⟨ks[quotIdx A.toRaw R s.val]'(quotIdx_lt_keptStates A s),
        keptStates_getElem_lt A (quotMap A s)⟩ : Fin A.numStates) = s :=
      Fin.ext (hget.trans hq)
    rw [hfin]
  | true =>
    obtain ⟨Z, hZ, hsZ⟩ := (isTermState_iff A s).mp hs
    have hq : quotState A.toRaw R s.val = termRepOf R A.numStates s.val := by
      rw [quotState_eq, hn, hs0, hs]; rfl
    obtain ⟨hlt, _, hsr, _⟩ := termRepOf_spec A hs
    let repFin : Fin A.numStates := ⟨ks[quotIdx A.toRaw R s.val]'(quotIdx_lt_keptStates A s),
      keptStates_getElem_lt A (quotMap A s)⟩
    have hrep_val : repFin.val = termRepOf R A.numStates s.val := hget.trans hq
    have hrepZ : repFin ∈ Z := by
      rw [terminalScc_eq_reachSet A hZ hsZ]
      change hasReach R A.numStates s.val repFin.val = true
      rw [hrep_val]
      exact hsr
    have hstep1 : A.delta repFin x ∈ Z := by
      simpa [mtr_cons, FLTS.mtr_nil_eq, FinDA.toDA_tr] using terminalScc_closed hZ hrepZ [x]
    have hstep2 : A.delta s x ∈ Z := by
      simpa [mtr_cons, FLTS.mtr_nil_eq, FinDA.toDA_tr] using terminalScc_closed hZ hsZ [x]
    have ht1 : isTermState R A.numStates A.start.val (A.delta repFin x).val = true :=
      (isTermState_iff A (A.delta repFin x)).mpr ⟨Z, hZ, hstep1⟩
    have ht2 : isTermState R A.numStates A.start.val (A.delta s x).val = true :=
      (isTermState_iff A (A.delta s x)).mpr ⟨Z, hZ, hstep2⟩
    have hsame : quotState A.toRaw R (A.delta repFin x).val =
        quotState A.toRaw R (A.delta s x).val := by
      rw [quotState_eq, quotState_eq, hn, hs0, ht1, ht2]
      exact termRepOf_eq_of_same_scc A hZ hstep1 hstep2
    have hlhs : quotIdx A.toRaw R (A.delta repFin x).val =
        List.idxOf (quotState A.toRaw R (A.delta repFin x).val) ks :=
      quotIdx_eq A.toRaw R (A.delta repFin x).val
    have hrhs : quotIdx A.toRaw R (A.delta s x).val =
        List.idxOf (quotState A.toRaw R (A.delta s x).val) ks :=
      quotIdx_eq A.toRaw R (A.delta s x).val
    exact hlhs.trans ((congrArg (fun u => List.idxOf u ks) hsame).trans hrhs.symm)

private theorem mergedFinDA_run (A : FinDA) (ξ : ωSequence (Fin A.numSymbols)) (k : ℕ) :
    (mergedFinDA A).toDA.run ξ k = quotMap A (A.toDA.run ξ k) := by
  induction k with
  | zero =>
    exact (DA.run_zero (da := (mergedFinDA A).toDA) (xs := ξ)).trans
      (by rw [DA.run_zero, FinDA.toDA_start, FinDA.toDA_start]; rfl)
  | succ k ih =>
    refine (DA.run_succ (da := (mergedFinDA A).toDA) (xs := ξ) (n := k)).trans ?_
    rw [ih, FinDA.toDA_tr]
    exact (quotMap_delta A (A.toDA.run ξ k) (ξ k)).trans
      (by rw [DA.run_succ, FinDA.toDA_tr])

private theorem infOcc_mergedFinDA (A : FinDA) (ξ : ωSequence (Fin A.numSymbols)) :
    ((mergedFinDA A).toDA.run ξ).infOcc = quotMap A '' (A.toDA.run ξ).infOcc := by
  ext q
  simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Set.mem_image, mergedFinDA_run]
  constructor
  · intro hfreq
    have hex : ∃ᶠ n in atTop, A.toDA.run ξ n ∈ { s : Fin A.numStates | quotMap A s = q } := hfreq
    rw [frequently_in_finite_type] at hex
    obtain ⟨s, hsq, hsInf⟩ := hex
    exact ⟨s, hsInf, hsq⟩
  · rintro ⟨s, hsInf, rfl⟩
    exact hsInf.mono fun n hn => by rw [hn]

theorem quotMap_eq_rep_iff (A : FinDA) {rep : ℕ}
    (hrep_mem : rep ∈ termReps A.toRaw (reachMat A.toRaw)) (s : Fin A.numStates) :
    quotMap A s = quotMap A ⟨rep, ((mem_termReps_iff A rep).mp hrep_mem).1⟩ ↔
      hasReach (reachMat A.toRaw) A.numStates rep s.val = true := by
  set R := reachMat A.toRaw
  have hn : rawN A.toRaw = A.numStates := by rw [rawN_eq, FinDA.toRaw_eq]
  have hs0 : rawStart A.toRaw = A.start.val := by rw [rawStart_eq, FinDA.toRaw_eq]
  obtain ⟨hlt, hrep⟩ := (mem_termReps_iff A rep).mp hrep_mem
  have hrep_term : isTermState R A.numStates A.start.val rep = true := by
    rw [isTermRep_eq, Bool.and_eq_true] at hrep; exact hrep.1
  obtain ⟨Z, hZ, hrepZ⟩ := (isTermState_iff A ⟨rep, hlt⟩).mp hrep_term
  have hZeq := terminalScc_eq_reachSet A hZ hrepZ
  have hq_rep : quotState A.toRaw R rep = rep := by
    rw [quotState_eq, hn, hs0, hrep_term]
    exact termRepOf_of_isTermRep A hlt hrep
  have hks_inj : ∀ a b, a ∈ keptStates A.toRaw R → b ∈ keptStates A.toRaw R →
      (keptStates A.toRaw R).idxOf a = (keptStates A.toRaw R).idxOf b → a = b := by
    intro a b ha hb hidx
    have hlt_a := List.idxOf_lt_length_of_mem ha
    have hlt_b := List.idxOf_lt_length_of_mem hb
    have h1 := List.getElem_idxOf hlt_a
    have h2 := List.getElem_idxOf hlt_b
    rw [← h1, ← h2]
    congr 1
  constructor
  · intro hqeq
    have hidx : (keptStates A.toRaw R).idxOf (quotState A.toRaw R s.val) =
        (keptStates A.toRaw R).idxOf (quotState A.toRaw R rep) := by
      have hval := congrArg Fin.val hqeq
      simpa only [quotMap, quotIdx_eq] using hval
    have hst_eq := hks_inj _ _ (quotState_mem_keptStates A s)
      (quotState_mem_keptStates A ⟨rep, hlt⟩) hidx
    rw [hq_rep] at hst_eq
    cases hs : isTermState R A.numStates A.start.val s.val with
    | false =>
      rw [quotState_eq, hn, hs0, hs] at hst_eq
      have : s.val = rep := hst_eq
      rw [this] at hs
      exact absurd hrep_term (by simp [hs])
    | true =>
      rw [quotState_eq, hn, hs0, hs] at hst_eq
      simp only [↓reduceIte] at hst_eq
      obtain ⟨_, _, _, hrs⟩ := termRepOf_spec A hs
      rwa [hst_eq] at hrs
  · intro hreach
    have hsZ : s ∈ Z := by rw [hZeq]; exact hreach
    have hs_term : isTermState R A.numStates A.start.val s.val = true :=
      (isTermState_iff A s).mpr ⟨Z, hZ, hsZ⟩
    apply Fin.ext
    simp only [quotMap, quotIdx_eq]
    congr 1
    rw [hq_rep, quotState_eq, hn, hs0, hs_term,
      termRepOf_eq_of_same_scc A hZ hsZ hrepZ, termRepOf_of_isTermRep A hlt hrep]
    rfl

theorem mergedFinDA_toRaw (A : FinDA) :
    (mergedFinDA A).toRaw = rawMergedDA A.toRaw (reachMat A.toRaw) := by
  set R := reachMat A.toRaw
  set ks := keptStates A.toRaw R
  have hr' : rawR A.toRaw = A.numSymbols := by rw [rawR_eq, FinDA.toRaw_eq]
  have hs0 : rawStart A.toRaw = A.start.val := by rw [rawStart_eq, FinDA.toRaw_eq]
  rw [FinDA.toRaw_eq, rawMergedDA_eq, hr', hs0]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change (mergedFinDA A).transBits = _
  refine finDA_transBits_eq_range (mergedFinDA A)
    (fun q x => quotIdx A.toRaw R (rawDelta A.toRaw (ks.getD q 0) x)) ?_
  intro q x
  have hgetD : ks.getD q.val 0 = ks[q.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q.isLt]; rfl
  have hdelta := rawDelta_toRaw A (keptStates_getElem_lt A q) x.isLt
  change quotIdx A.toRaw R (A.delta ⟨ks[q.val], keptStates_getElem_lt A q⟩ x).val =
    quotIdx A.toRaw R (rawDelta A.toRaw (ks.getD q.val 0) x.val)
  rw [hgetD, hdelta]
  rfl

theorem mem_accTermReps_iff (M : FinMuller) (rep : ℕ) :
    rep ∈ accTermReps M.toRaw (reachMat M.da.toRaw) ↔
      rep ∈ termReps M.da.toRaw (reachMat M.da.toRaw) ∧
      { u : Fin M.da.numStates | hasReach (reachMat M.da.toRaw) M.da.numStates rep u.val = true } ∈
        M.toMuller.accept := by
  set R := reachMat M.da.toRaw
  rw [accTermReps_eq, FinMuller.toRaw_eq, List.mem_filter, List.any_eq_true]
  simp only [List.mem_map, FinMuller.mem_toMuller_accept]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hbeq⟩
    have heq : List.ofFn f = termMask R M.da.numStates rep := by
      simpa [rawN_eq, FinDA.toRaw_eq] using hbeq
    refine ⟨f, hf, ?_⟩
    ext u
    have hbit := congrArg (fun l => l[u.val]?) heq
    rw [termMask_eq, List.getElem?_eq_getElem (by simp [u.isLt]),
      List.getElem?_eq_getElem (by simp [u.isLt])] at hbit
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Option.some.injEq] at hbit
    simp [hbit]
  · rintro ⟨f, hf, hZ⟩
    refine ⟨List.ofFn f, ⟨f, hf, rfl⟩, ?_⟩
    rw [beq_iff_eq]
    apply List.ext_getElem (by simp [termMask_eq, rawN_eq, FinDA.toRaw_eq])
    intro i hi _
    have hilt : i < M.da.numStates := by simpa using hi
    simp only [List.getElem_ofFn, termMask_eq, rawN_eq, FinDA.toRaw_eq, List.getElem_map,
      List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    have hmem : (⟨i, hilt⟩ : Fin M.da.numStates) ∈ { s | f s = true } ↔
        (⟨i, hilt⟩ : Fin M.da.numStates) ∈
          { u | hasReach R M.da.numStates rep u.val = true } := by
      rw [hZ]
    exact hmem

/-- **Section 4.1 construction**: Given a finite deterministic Muller automaton `M = (A, T)`,
constructs `(M₁, M₂)` with `M₁ = (A₁, T₁)` accepting the open approximation
`L(A, openTable A T)` and `M₂ = (A, SCC_A^t)` accepting the dense `Π₂` co-meagre set whose
complement covers `L(A, T) Δ L(A₁, T₁)`. -/
@[expose] def baireMullerConstruction (M : FinMuller) : FinMuller × FinMuller :=
  let R := reachMat M.da.toRaw
  let A₁ := mergedFinDA M.da
  let T₁ := (accTermReps M.toRaw R).map fun rep =>
    fun q : Fin A₁.numStates => q.val == quotIdx M.da.toRaw R rep
  let T₂ := (termReps M.da.toRaw R).map fun rep =>
    fun u : Fin M.da.numStates => hasReach R M.da.numStates rep u.val
  (⟨A₁, T₁⟩, ⟨M.da, T₂⟩)

private theorem baireMullerConstruction_toRaw (M : FinMuller) :
    ((baireMullerConstruction M).1.toRaw, (baireMullerConstruction M).2.toRaw) =
      rawBaireMuller M.toRaw := by
  dsimp only [baireMullerConstruction]
  rw [rawBaireMuller_eq]
  have hA₁ := mergedFinDA_toRaw M.da
  have hT₁ : ((accTermReps M.toRaw (reachMat M.da.toRaw)).map fun rep =>
      fun q : Fin (mergedFinDA M.da).numStates =>
        q.val == quotIdx M.da.toRaw (reachMat M.da.toRaw) rep).map List.ofFn =
      (accTermReps M.toRaw (reachMat M.da.toRaw)).map fun rep =>
        (List.range (keptStates M.da.toRaw (reachMat M.da.toRaw)).length).map fun i =>
          i == quotIdx M.da.toRaw (reachMat M.da.toRaw) rep := by
    rw [List.map_map]
    refine List.map_congr_left fun rep _ => ?_
    apply List.ext_getElem (by simp [mergedFinDA])
    intro i hi _
    simp
  have hT₂ : ((termReps M.da.toRaw (reachMat M.da.toRaw)).map fun rep =>
      fun u : Fin M.da.numStates => hasReach (reachMat M.da.toRaw) M.da.numStates rep u.val).map
      List.ofFn = termMasks M.da.toRaw (reachMat M.da.toRaw) := by
    rw [termMasks_eq, List.map_map]
    refine List.map_congr_left fun rep _ => ?_
    apply List.ext_getElem (by simp [termMask_eq, rawN_eq, FinDA.toRaw_eq])
    intro i hi _
    simp [termMask_eq, rawN_eq, FinDA.toRaw_eq]
  have hM1 : M.toRaw.1 = M.da.toRaw := by rw [FinMuller.toRaw_eq]
  rw [hM1]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [FinMuller.toRaw_eq]
    exact Prod.ext hA₁ hT₁
  · dsimp only
    rw [FinMuller.toRaw_eq]
    exact Prod.ext rfl hT₂

/-- **Section 4.1 polynomial-time theorem**: `baireMullerConstruction` is computable in
polynomial time under `encFinMuller`. -/
theorem baireMullerConstruction_polyTime :
    ComputableInPolyTime baireMullerConstruction encFinMuller
      (encPair encFinMuller encFinMuller) := by
  have hraw : ComputableInPolyTime (fun M : FinMuller => rawBaireMuller M.toRaw)
      encFinMuller (encPair encRawMuller encRawMuller) :=
    rawBaireMuller_polyTime.comp
      (ComputableInPolyTime.of_eq (f := FinMuller.toRaw) fun x => by
        rw [encRawMuller_apply, encFinMuller_apply])
  refine hraw.of_enc_eq fun M => ?_
  have h := baireMullerConstruction_toRaw M
  simp only [encPair_apply, encFinMuller_apply, encRawMuller_apply]
  rw [← h]

theorem language_merged_muller (M : FinMuller) :
    ωAcceptor.language (baireMullerConstruction M).1.toMuller =
      mullerLang M.da.toDA (openTable M.da.toDA M.toMuller.accept) := by
  set R := reachMat M.da.toRaw
  apply ωLanguage.ext
  ext (ξ : ωSequence (Fin M.da.numSymbols))
  have hL : ξ ∈ ωAcceptor.language (baireMullerConstruction M).1.toMuller ↔
      ∃ rep ∈ accTermReps M.toRaw R,
        ((mergedFinDA M.da).toDA.run ξ).infOcc =
          { s : Fin (mergedFinDA M.da).numStates |
            (s.val == quotIdx M.da.toRaw R rep) = true } := by
    have h1 : ξ ∈ ωAcceptor.language (baireMullerConstruction M).1.toMuller ↔
        (((baireMullerConstruction M).1.toMuller.toDA).run ξ).infOcc ∈
          (baireMullerConstruction M).1.toMuller.accept := by
      rw [← mullerLang_eq (baireMullerConstruction M).1.toMuller]
      exact mem_mullerLang (A := (baireMullerConstruction M).1.toMuller.toDA)
        (T := (baireMullerConstruction M).1.toMuller.accept) (ξ := ξ)
    rw [h1, FinMuller.toMuller_toDA, FinMuller.mem_toMuller_accept]
    change (∃ f ∈ (accTermReps M.toRaw R).map fun rep =>
        fun q : Fin (mergedFinDA M.da).numStates => q.val == quotIdx M.da.toRaw R rep,
        ((mergedFinDA M.da).toDA.run ξ).infOcc = { s | f s = true }) ↔ _
    simp only [List.mem_map, exists_exists_and_eq_and]
  have hR : ξ ∈ mullerLang M.da.toDA (openTable M.da.toDA M.toMuller.accept) ↔
      ∃ Z ∈ M.toMuller.accept ∩ terminalSccSet M.da.toDA, (M.da.toDA.run ξ).infOcc ⊆ Z := by
    rw [mem_mullerLang, mem_openTable]
  refine hL.trans (Iff.trans ?_ hR.symm)
  rw [infOcc_mergedFinDA]
  constructor
  · rintro ⟨rep, hrep_acc, hinf_eq⟩
    obtain ⟨hrep_mem, hZ_acc⟩ := (mem_accTermReps_iff M rep).mp hrep_acc
    have hZ_term : { u : Fin M.da.numStates | hasReach R M.da.numStates rep u.val = true } ∈
        terminalSccSet M.da.toDA :=
      (terminalSccSet_iff_termReps M.da _).mpr ⟨rep, hrep_mem, rfl⟩
    refine ⟨{ u | hasReach R M.da.numStates rep u.val = true }, ⟨hZ_acc, hZ_term⟩, fun s hs => ?_⟩
    have hq_mem : quotMap M.da s ∈ quotMap M.da '' (M.da.toDA.run ξ).infOcc := ⟨s, hs, rfl⟩
    rw [hinf_eq] at hq_mem
    have hq_eq : quotMap M.da s =
        quotMap M.da ⟨rep, ((mem_termReps_iff M.da rep).mp hrep_mem).1⟩ := by
      apply Fin.ext
      simpa [quotMap, beq_iff_eq] using hq_mem
    exact (quotMap_eq_rep_iff M.da hrep_mem s).mp hq_eq
  · rintro ⟨Z, ⟨hZ_acc, hZ_term⟩, hsub⟩
    obtain ⟨rep, hrep_mem, rfl⟩ := (terminalSccSet_iff_termReps M.da Z).mp hZ_term
    refine ⟨rep, (mem_accTermReps_iff M rep).mpr ⟨hrep_mem, hZ_acc⟩, ?_⟩
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, beq_iff_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hq_eq := (quotMap_eq_rep_iff M.da hrep_mem s).mpr (hsub hs)
      exact congrArg Fin.val hq_eq
    · intro hqval
      obtain ⟨s, hs⟩ := infOcc_nonempty M.da.toDA ξ
      have hq_eq := (quotMap_eq_rep_iff M.da hrep_mem s).mpr (hsub hs)
      refine ⟨s, hs, Fin.ext ?_⟩
      rw [hqval]
      exact congrArg Fin.val hq_eq

private theorem language_second_muller (M : FinMuller) :
    ωAcceptor.language (baireMullerConstruction M).2.toMuller =
      mullerLang M.da.toDA (terminalSccSet M.da.toDA) := by
  set R := reachMat M.da.toRaw
  apply ωLanguage.ext
  ext (ξ : ωSequence (Fin M.da.numSymbols))
  have hL : ξ ∈ ωAcceptor.language (baireMullerConstruction M).2.toMuller ↔
      ∃ rep ∈ termReps M.da.toRaw R,
        (M.da.toDA.run ξ).infOcc =
          { u : Fin M.da.numStates | hasReach R M.da.numStates rep u.val = true } := by
    have h1 : ξ ∈ ωAcceptor.language (baireMullerConstruction M).2.toMuller ↔
        (((baireMullerConstruction M).2.toMuller.toDA).run ξ).infOcc ∈
          (baireMullerConstruction M).2.toMuller.accept := by
      rw [← mullerLang_eq (baireMullerConstruction M).2.toMuller]
      exact mem_mullerLang (A := (baireMullerConstruction M).2.toMuller.toDA)
        (T := (baireMullerConstruction M).2.toMuller.accept) (ξ := ξ)
    rw [h1, FinMuller.toMuller_toDA, FinMuller.mem_toMuller_accept]
    change (∃ f ∈ (termReps M.da.toRaw R).map fun rep =>
        fun u : Fin M.da.numStates => hasReach R M.da.numStates rep u.val,
        (M.da.toDA.run ξ).infOcc = { u | f u = true }) ↔ _
    simp only [List.mem_map, exists_exists_and_eq_and]
  have hR : ξ ∈ mullerLang M.da.toDA (terminalSccSet M.da.toDA) ↔
      (M.da.toDA.run ξ).infOcc ∈ terminalSccSet M.da.toDA :=
    mem_mullerLang (A := M.da.toDA) (T := terminalSccSet M.da.toDA) (ξ := ξ)
  exact hL.trans ((terminalSccSet_iff_termReps M.da _).symm.trans hR.symm)

/-- **Section 4.1 correctness theorem**: On every finite deterministic Muller automaton `M`,
`(M₁, M₂) = baireMullerConstruction M` satisfies:
1. `L(M₁) = L(A, openTable A T)` is open,
2. `L(M₂) = L(A, SCC_A^t)`, so `L(M₂)ᶜ` is a meagre `Σ₂`-set,
3. `L(M) Δ L(M₁) ⊆ L(M₂)ᶜ`,
4. `|S₁| ≤ |S|` and `A₂ = A`. -/
theorem baireMullerConstruction_spec (M : FinMuller) :
    let M₁ := (baireMullerConstruction M).1
    let M₂ := (baireMullerConstruction M).2
    ωAcceptor.language M₁.toMuller =
        mullerLang M.da.toDA (openTable M.da.toDA M.toMuller.accept) ∧
      IsOpen (ωAcceptor.language M₁.toMuller).toSet ∧
      ωAcceptor.language M₂.toMuller = mullerLang M.da.toDA (terminalSccSet M.da.toDA) ∧
      IsMeagre (ωAcceptor.language M₂.toMuller).toSetᶜ ∧
      IsSigma2 (ωAcceptor.language M₂.toMuller).toSetᶜ ∧
      symmDiff (ωAcceptor.language M.toMuller).toSet (ωAcceptor.language M₁.toMuller).toSet ⊆
        (ωAcceptor.language M₂.toMuller).toSetᶜ ∧
      M₁.da.numStates ≤ M.da.numStates ∧ M₂.da = M.da := by
  have : Inhabited (Fin M.da.numSymbols) := ⟨⟨0, M.da.numSymbols_pos⟩⟩
  have hL₁ := language_merged_muller M
  have hL₂ := language_second_muller M
  have hcompl : (mullerLang M.da.toDA (terminalSccSet M.da.toDA)ᶜ).toSet =
      (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ := by
    rw [← mullerLang_compl]; rfl
  have hm := isMeagre_and_isSigma2_mullerLang_compl_terminalScc M.da.toDA
  refine ⟨hL₁, ?_, hL₂, ?_, ?_, ?_, mergedFinDA_numStates_le M.da, rfl⟩
  · rw [hL₁]; exact isOpen_mullerLang_openTable M.da.toDA M.toMuller.accept
  · rw [hL₂]; change IsMeagre (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ
    rw [← hcompl]; exact hm.1
  · rw [hL₂]; change IsSigma2 (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ
    rw [← hcompl]; exact hm.2
  · rw [hL₁, hL₂]
    change symmDiff (ωAcceptor.language M.toMuller).toSet
        (mullerLang M.da.toDA (openTable M.da.toDA M.toMuller.accept)).toSet ⊆
      (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ
    rw [← hcompl, ← mullerLang_eq M.toMuller, FinMuller.toMuller_toDA, mullerLang_symmDiff]
    have hle : mullerLang M.da.toDA
        (symmDiff M.toMuller.accept (openTable M.da.toDA M.toMuller.accept)) ≤
        mullerLang M.da.toDA (terminalSccSet M.da.toDA)ᶜ := by
      rw [mullerLang_le_iff]
      intro Z hZ
      exact ⟨symmDiff_openTable_subset M.da.toDA M.toMuller.accept hZ.1, hZ.2⟩
    exact hle

end Papers.arxiv_2501_15192
