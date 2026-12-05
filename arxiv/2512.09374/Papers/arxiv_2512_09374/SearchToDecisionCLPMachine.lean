module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.SearchToDecisionQReader
public import Papers.arxiv_2512_09374.CatalyticSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Fixed-Cardinality `CLP` Search-to-Decision Machine & Prefix-Fixing Algebra

Defines the implicit-query catalytic machine `fixedCardMachine` (`search.tex:397-401`) combining
catalytic weight-block compression/decompression (`Recompute`) with `O(m)`-query fixed-cardinality
prefix fixing in free virtual scratch RAM, proves its linear-space step computability, and
establishes the fixed-cardinality prefix-fixing equivalence `prefixWeight_le_iff`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 1. Fixed-Cardinality Prefix-Fixing Algebra -/

section FixedCardAlgebra

/-- Hamming weight `∑ i, (if y i then 1 else 0)` of a witness `y : Fin m → Bool`. -/
@[expose] def hammingWeight {m : ℕ} (y : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if y i = true then 1 else 0

theorem hammingWeight_eq {m : ℕ} (y : Fin m → Bool) :
    hammingWeight y = ∑ i : Fin m, if y i = true then 1 else 0 := rfl

/-- Prefix-fixing weight vector at step `j`: penalty `2 * B` for `e < j` with `pref e = false`,
`0` for `e < j` with `pref e = true` or `e = j`, and `1 * B` for `j < e`. -/
@[expose] def prefixFixWeight {m : ℕ} (wIn : Fin m → ℕ) (B j : ℕ) (pref : ℕ → Bool)
    (e : Fin m) : ℕ :=
  let c : ℕ :=
    if j < e.val then 1
    else if e.val < j then if pref e.val then 0 else 2
    else 0
  wIn e + c * B

theorem prefixFixWeight_eq {m : ℕ} (wIn : Fin m → ℕ) (B j : ℕ) (pref : ℕ → Bool)
    (e : Fin m) :
    prefixFixWeight wIn B j pref e =
      wIn e + (if j < e.val then 1 else if e.val < j then
        if pref e.val then 0 else 2 else 0) * B := rfl

/-- **Exact Fixed-Cardinality Prefix-Fixing Equivalence**: when every `y ∈ F` has Hamming weight
`K` and `subsetWeight wIn y < B`, the threshold query `(W_fix, (K - ones - 1) * B + wMin)` holds
iff there is a minimum-`wIn`-weight witness `y ∈ F` extending `pref` on `< j` with `y j = true`. -/
theorem prefixWeight_le_iff {m K B j : ℕ} (hj : j < m) {F : Set (Fin m → Bool)}
    {wIn : Fin m → ℕ} (hcard : ∀ y ∈ F, hammingWeight y = K)
    (hB : ∀ y ∈ F, subsetWeight wIn y < B) (pref : ℕ → Bool)
    (hne : F.Nonempty)
    (hpref_ex : ∃ y ∈ F, (∀ e : Fin m, e.val < j → y e = pref e.val) ∧
      subsetWeight wIn y = minSubsetWeight F wIn) :
    let ones := ∑ i ∈ Finset.range j, if pref i = true then 1 else 0
    let wMin := minSubsetWeight F wIn
    ones + 1 ≤ K →
      ((∃ y ∈ F, subsetWeight (prefixFixWeight wIn B j pref) y ≤ (K - ones - 1) * B + wMin) ↔
        (∃ y ∈ F, (∀ e : Fin m, e.val < j → y e = pref e.val) ∧
          y ⟨j, hj⟩ = true ∧ subsetWeight wIn y = wMin)) := by
  intro ones wMin hK
  obtain ⟨_, hwMin_le⟩ := minSubsetWeight_spec hne (W := wIn)
  obtain ⟨y0, hy0F, _, hy0w⟩ := hpref_ex
  have hwMin_lt : wMin < B := by
    rw [show wMin = subsetWeight wIn y0 from hy0w.symm]; exact hB y0 hy0F
  have hones_eq : ones = (Finset.univ.filter fun e : Fin m => e.val < j ∧
    pref e.val = true).card := by
    unfold ones
    rw [← Finset.card_filter]
    symm
    refine Finset.card_bij (fun e _ => e.val)
      (fun e he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at he ⊢
        exact he)
      (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact ⟨⟨i, by omega⟩, by simp [hi.1, hi.2], rfl⟩)
  -- Decompose any `y ∈ F` into the four disjoint regions `S_t, S_f, {j}, S_hi`.
  have hdecomp : ∀ y ∈ F,
      let St := Finset.univ.filter fun e : Fin m => e.val < j ∧ pref e.val = true
      let Sf := Finset.univ.filter fun e : Fin m => e.val < j ∧ pref e.val = false
      let Shi := Finset.univ.filter fun e : Fin m => j < e.val
      let a := (St.filter fun e => y e = true).card
      let b := (Sf.filter fun e => y e = true).card
      let c := if y ⟨j, hj⟩ = true then 1 else 0
      let d := (Shi.filter fun e => y e = true).card
      a ≤ ones ∧ a + b + c + d = K ∧
      subsetWeight (prefixFixWeight wIn B j pref) y = subsetWeight wIn y + (2 * b + d) * B := by
    intro y hyF St Sf Shi a b c d
    have ha_le : a ≤ ones := by
      rw [hones_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hsplit_sum : ∀ f : Fin m → ℕ,
        (∑ e : Fin m, f e) =
          (∑ e ∈ St, f e) + (∑ e ∈ Sf, f e) + f ⟨j, hj⟩ + (∑ e ∈ Shi, f e) := by
      intro f
      have hdisj1 : Disjoint St Sf := Finset.disjoint_filter.mpr fun e _ h1 h2 => by
        rw [h1.2] at h2; cases h2.2
      have hdisj2 : Disjoint (St ∪ Sf) {⟨j, hj⟩} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union]
        rintro (h | h) <;> simp only [St, Sf, Finset.mem_filter] at h <;> omega
      have hdisj3 : Disjoint ((St ∪ Sf) ∪ {⟨j, hj⟩}) Shi := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Shi, Finset.mem_filter, Finset.mem_univ, true_and] at he2
        simp only [St, Sf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at he1
        rcases he1 with (⟨h, _⟩ | ⟨h, _⟩) | rfl <;> simp_all <;> omega
      have hunion : ((St ∪ Sf) ∪ {⟨j, hj⟩}) ∪ Shi = Finset.univ := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true, St, Sf, Shi]
        rcases lt_trichotomy e.val j with hlt | heq | hgt
        · cases hp : pref e.val
          · exact Or.inl (Or.inl (Or.inr ⟨hlt, rfl⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨hlt, rfl⟩))
        · exact Or.inl (Or.inr (Fin.ext heq))
        · exact Or.inr hgt
      rw [← hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
        Finset.sum_singleton]
    have hcard_eq : a + b + c + d = K := by
      have hk := hcard y hyF
      unfold hammingWeight at hk
      rw [hsplit_sum] at hk
      have hSt : (∑ e ∈ St, if y e = true then 1 else 0) = a := by
        rw [← Finset.sum_filter]; simp [a]
      have hSf : (∑ e ∈ Sf, if y e = true then 1 else 0) = b := by
        rw [← Finset.sum_filter]; simp [b]
      have hShi : (∑ e ∈ Shi, if y e = true then 1 else 0) = d := by
        rw [← Finset.sum_filter]; simp [d]
      rw [hSt, hSf, hShi] at hk; exact hk
    have hw_eq : subsetWeight (prefixFixWeight wIn B j pref) y =
        subsetWeight wIn y + (2 * b + d) * B := by
      unfold prefixFixWeight; dsimp only [subsetWeight_eq]
      have hadd : (∑ e : Fin m, if y e = true then
            wIn e + (if j < e.val then 1 else if e.val < j then if pref e.val then 0 else 2
              else 0) * B else 0) =
          (∑ e : Fin m, if y e = true then wIn e else 0) +
          (∑ e : Fin m, if y e = true then
            (if j < e.val then 1 else if e.val < j then if pref e.val then 0 else 2 else 0)
            else 0) * B := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        cases y e <;> simp
      rw [hadd]; congr 1; congr 1
      rw [hsplit_sum]
      have h1 : (∑ e ∈ St, if y e = true then
          if j < e.val then 1 else if e.val < j then if pref e.val then 0 else 2 else 0 else 0) =
          0 := Finset.sum_eq_zero fun e he => by
        simp only [St, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hngt : ¬ j < e.val := by omega
        simp [hngt, he.1, he.2]
      have h2 : (∑ e ∈ Sf, if y e = true then
          if j < e.val then 1 else if e.val < j then if pref e.val then 0 else 2 else 0 else 0) =
          2 * b := by
        have : ∀ e ∈ Sf, (if y e = true then
            if j < e.val then 1 else if e.val < j then if pref e.val then 0 else 2 else 0 else 0) =
            if y e = true then 2 else 0 := fun e he => by
          simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at he
          have hngt : ¬ j < e.val := by omega
          simp [hngt, he.1, he.2]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have h3 : (if y ⟨j, hj⟩ = true then
          if j < j then 1 else if j < j then if pref j then 0 else 2 else 0 else 0) = 0 := by
        simp
      have h4 : (∑ e ∈ Shi, if y e = true then
          if j < e.val then 1 else if e.val < j then if pref e.val then 0 else 2 else 0 else 0) =
          d := by
        have : ∀ e ∈ Shi, (if y e = true then
            if j < e.val then 1 else if e.val < j then if pref e.val then 0 else 2 else 0 else 0) =
            if y e = true then 1 else 0 := fun e he => by
          simp only [Shi, Finset.mem_filter, Finset.mem_univ, true_and] at he
          simp [he]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, h2, h3, h4]; omega
    exact ⟨ha_le, hcard_eq, hw_eq⟩
  constructor
  · rintro ⟨y, hyF, hyw⟩
    obtain ⟨ha_le, hcard_eq, hw_eq⟩ := hdecomp y hyF
    set St := Finset.univ.filter fun e : Fin m => e.val < j ∧ pref e.val = true
    set Sf := Finset.univ.filter fun e : Fin m => e.val < j ∧ pref e.val = false
    set Shi := Finset.univ.filter fun e : Fin m => j < e.val
    set a := (St.filter fun e => y e = true).card
    set b := (Sf.filter fun e => y e = true).card
    set c := if y ⟨j, hj⟩ = true then 1 else 0
    set d := (Shi.filter fun e => y e = true).card
    have hc_le : c ≤ 1 := by dsimp [c]; split_ifs <;> omega
    have hpen_ge : K - ones - 1 ≤ 2 * b + d := by omega
    have hpen_eq : 2 * b + d = K - ones - 1 := by
      by_contra hne'
      have hge : K - ones ≤ 2 * b + d := by omega
      have hmul : (K - ones) * B ≤ (2 * b + d) * B := Nat.mul_le_mul_right B hge
      have h1 : (K - ones - 1) * B + B = (K - ones) * B := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show K - ones - 1 + 1 = K - ones by omega]
      rw [hw_eq] at hyw; omega
    have ha_eq : a = ones := by omega
    have hb_eq : b = 0 := by omega
    have hc_eq : c = 1 := by omega
    have hyj : y ⟨j, hj⟩ = true := by
      dsimp [c] at hc_eq; cases hy : y ⟨j, hj⟩ <;> simp [hy] at hc_eq; rfl
    have hpref_agree : ∀ e : Fin m, e.val < j → y e = pref e.val := by
      intro e he
      cases hp : pref e.val with
      | true =>
        have hmem : e ∈ St := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hp⟩
        have hsub : St.filter (fun u => y u = true) ⊆ St := Finset.filter_subset _ _
        have hcard_eq' : (St.filter (fun u => y u = true)).card = St.card := by
          rw [← hones_eq]; exact ha_eq
        have hEq := Finset.eq_of_subset_of_card_le hsub hcard_eq'.ge
        have : e ∈ St.filter (fun u => y u = true) := hEq.symm ▸ hmem
        exact (Finset.mem_filter.mp this).2
      | false =>
        have hmem : e ∈ Sf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hp⟩
        cases hye : y e with
        | false => rfl
        | true =>
          have : e ∈ Sf.filter (fun u => y u = true) := Finset.mem_filter.mpr ⟨hmem, hye⟩
          have hpos : 0 < b := Finset.card_pos.mpr ⟨e, this⟩
          omega
    have hyw_eq : subsetWeight wIn y = wMin := by
      rw [hw_eq, hpen_eq] at hyw
      have hge := hwMin_le y hyF
      omega
    exact ⟨y, hyF, hpref_agree, hyj, hyw_eq⟩
  · rintro ⟨y, hyF, hpref_agree, hyj, hyw_eq⟩
    obtain ⟨_, hcard_eq, hw_eq⟩ := hdecomp y hyF
    set St := Finset.univ.filter fun e : Fin m => e.val < j ∧ pref e.val = true
    set Sf := Finset.univ.filter fun e : Fin m => e.val < j ∧ pref e.val = false
    have ha_eq : (St.filter fun e => y e = true).card = ones := by
      rw [hones_eq]; congr 1; ext e
      simp only [St, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro h; rw [hpref_agree e h.1, h.2]
    have hb_eq : (Sf.filter fun e => y e = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [hpref_agree e he.1, he.2]; decide
    have hc_eq : (if y ⟨j, hj⟩ = true then 1 else 0) = 1 := by simp [hyj]
    refine ⟨y, hyF, ?_⟩
    rw [hw_eq, hyw_eq]
    have hpen : 2 * (Sf.filter fun e => y e = true).card +
        ((Finset.univ.filter fun e : Fin m => j < e.val).filter fun e => y e = true).card =
        K - ones - 1 := by omega
    rw [hpen]; omega

end FixedCardAlgebra

/-! ### 2. Fixed-Cardinality `CLP` Outer Machine (`fixedCardMachine`) -/

section FixedCardMachine

/-- 18-register outer state of `fixedCardMachine`. -/
structure FixedCardSt where
  /-- Current control phase of the `CLP` search-to-decision machine. -/
  phase : ℕ
  /-- Bit-length of the encoded input instance. -/
  n : ℕ
  /-- Number of ground elements in the search witness. -/
  m : ℕ
  /-- Bit-width of each input weight entry. -/
  bIn : ℕ
  /-- Fixed witness cardinality `k`. -/
  kVal : ℕ
  /-- High-weight sentinel `Mhi` used during threshold queries. -/
  mhi : ℕ
  /-- Bit-shift power separating successive isolation rounds. -/
  bShiftPow : ℕ
  /-- Step size between consecutive block weight scales. -/
  bStep : ℕ
  /-- Active isolation block index. -/
  blk : ℕ
  /-- Currently inspected ground element index. -/
  e : ℕ
  /-- Binary-search lower bound for minimum witness weight. -/
  lo : ℕ
  /-- Binary-search upper bound for minimum witness weight. -/
  hi : ℕ
  /-- Baseline minimum weight recorded before threshold probing. -/
  w0 : ℕ
  /-- Inner loop index over ground elements or bits. -/
  idx : ℕ
  /-- Integer accumulator for weight or query assembly. -/
  acc : ℕ
  /-- Running power-of-two multiplier for binary decoding. -/
  pow2 : ℕ
  /-- Return phase after completing a decision-oracle query. -/
  retPhase : ℕ
  /-- Current weighted-decision query mode. -/
  qMode : ℕ
  deriving DecidableEq

/-- Fixed-length `List ℕ` serialization of `FixedCardSt`. -/
@[expose] def FixedCardSt.toList (s : FixedCardSt) : List ℕ :=
  [s.phase, s.n, s.m, s.bIn, s.kVal, s.mhi, s.bShiftPow, s.bStep,
   s.blk, s.e, s.lo, s.hi, s.w0, s.idx, s.acc, s.pow2, s.retPhase, s.qMode]

theorem FixedCardSt.toList_eq (s : FixedCardSt) :
    s.toList =
      [s.phase, s.n, s.m, s.bIn, s.kVal, s.mhi, s.bShiftPow, s.bStep,
       s.blk, s.e, s.lo, s.hi, s.w0, s.idx, s.acc, s.pow2, s.retPhase, s.qMode] := rfl

/-- Prefix-free binary encoding of `FixedCardSt`. -/
@[expose] def encFixedCardSt : FixedCardSt ↪ List Bool where
  toFun s := encList encNat s.toList
  inj' a b h := by
    have hl := (encList encNat).injective h
    rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩
    rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩
    simp only [FixedCardSt.toList, List.cons.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩ := hl
    rfl

/-- Extract the active `SearchQParams` for any oracle-issuing state of `fixedCardMachine`. -/
@[expose] def FixedCardSt.toQParams (s : FixedCardSt) : SearchQParams :=
  if s.phase = 2 then
    ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, s.bStep⟩
  else if s.phase = 4 then
    let isC := if s.qMode = 2 ∨ s.qMode = 3 then 1 else 0
    ⟨s.n, s.m, s.bIn, s.blk, isC, s.qMode, s.e, s.w0, (s.lo + s.hi) / 2⟩
  else if s.phase = 6 ∨ s.phase = 13 then
    ⟨s.n, s.m, s.bIn, s.blk, 0, 1, s.e, s.w0, s.w0⟩
  else if s.phase = 9 then
    ⟨s.n, s.m, s.bIn, s.blk, 0, 2, s.e, s.w0, s.w0 - s.acc⟩
  else if s.phase = 22 then
    ⟨s.n, s.m, s.bIn, 0, 0, 5, s.e, s.w0, (s.kVal - s.acc - 1) * s.bStep + s.w0⟩
  else
    ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, 0⟩

theorem FixedCardSt.toQParams_eq (s : FixedCardSt) :
    s.toQParams =
      if s.phase = 2 then ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, s.bStep⟩
      else if s.phase = 4 then
        let isC := if s.qMode = 2 ∨ s.qMode = 3 then 1 else 0
        ⟨s.n, s.m, s.bIn, s.blk, isC, s.qMode, s.e, s.w0, (s.lo + s.hi) / 2⟩
      else if s.phase = 6 ∨ s.phase = 13 then ⟨s.n, s.m, s.bIn, s.blk, 0, 1, s.e, s.w0, s.w0⟩
      else if s.phase = 9 then ⟨s.n, s.m, s.bIn, s.blk, 0, 2, s.e, s.w0, s.w0 - s.acc⟩
      else if s.phase = 22 then
        ⟨s.n, s.m, s.bIn, 0, 0, 5, s.e, s.w0, (s.kVal - s.acc - 1) * s.bStep + s.w0⟩
      else ⟨s.n, s.m, s.bIn, 0, 0, 4, 0, 0, 0⟩ := rfl

/-- Implicit-query catalytic `CLP` machine for fixed-cardinality minimum-weight search
(`search.tex:397-401`). -/
@[simps -isSimp, expose] def fixedCardMachine (mFn bInFn kFn : ℕ → ℕ)
    (bitPos : ℕ × ℕ × ℕ → Option ℕ) :
    CatalyticImplicitOracleMachine FixedCardSt SearchQSt where
  init := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  stepOp s :=
    let bIdx := srchBIdx s.m
    let bCat := srchBCat s.m
    let blkLen := srchBlockLen s.m
    if s.phase = 0 then some (.readInput s.n)
    else if s.phase = 2 then none
    else if s.phase = 4 then if s.lo < s.hi then none else some .nop
    else if s.phase = 6 then if s.e < s.m then none else some (.emitBit true)
    else if s.phase = 7 then
      if s.idx < bCat then some (.readCat (s.blk * blkLen + s.e * bCat + s.idx)) else some .nop
    else if s.phase = 8 then
      if s.idx < s.bIn then
        match bitPos (s.n, s.e, s.idx) with
        | some addr => some (.readInput addr)
        | none => some .nop
      else some .nop
    else if s.phase = 9 then none
    else if s.phase = 10 then
      if s.e < s.m - 1 ∧ s.idx < bCat then
        some (.readCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx))
      else some .nop
    else if s.phase = 11 then
      some (.writeCat (s.blk * blkLen + s.e * bCat + s.idx) (decide (s.lo = 1)))
    else if s.phase = 12 then
      if s.idx < bIdx then
        some (.writeCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx) (decide (s.acc % 2 = 1)))
      else
        some (.writeCat (srchVramPos s.m s.blk) false)
    else if s.phase = 13 then if s.e < s.m then none else some .nop
    else if s.phase = 14 then some (.emitBit (decide (s.lo = 1)))
    else if s.phase = 16 then
      if s.idx < bIdx then some (.readCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx))
      else some .nop
    else if s.phase = 19 then
      if s.e < s.m - 1 ∧ s.idx < bCat then
        some (.readCat (s.blk * blkLen + s.e * bCat + s.idx))
      else some .nop
    else if s.phase = 26 then
      some (.writeCat (s.blk * blkLen + (s.m - 1) * bCat + s.idx) (decide (s.lo = 1)))
    else if s.phase = 27 then
      if s.idx < bCat then
        some (.writeCat (s.blk * blkLen + s.e * bCat + s.idx) (decide (s.acc % 2 = 1)))
      else some .nop
    else if s.phase = 21 then some (.emitBit true)
    else if s.phase = 22 then
      if s.e < s.m ∧ s.acc + 1 ≤ s.kVal then none else some .nop
    else if s.phase = 23 then some (.writeCat (srchVramPos s.m s.e) (decide (s.lo = 1)))
    else if s.phase = 24 then some (.emitBit (decide (s.lo = 1)))
    else if s.phase = 25 then some (.emitBit true)
    else some .nop
  next arg :=
    let s := arg.1
    let rep := arg.2
    let rb : ℕ := if rep.getD false then 1 else 0
    let bIdx := srchBIdx s.m
    let bCat := srchBCat s.m
    let bShift := srchBShift s.m
    let eHi := srchEHi s.m s.bIn
    if s.phase = 0 then
      if rep.isSome then { s with n := s.n + 1 }
      else
        { s with
          phase := 1, m := mFn s.n, bIn := bInFn s.n, kVal := kFn s.n,
          mhi := 1, bShiftPow := 1, bStep := 1, idx := 0 }
    else if s.phase = 1 then
      if s.idx < eHi then
        { s with
          idx := s.idx + 1,
          mhi := 2 * s.mhi,
          bShiftPow := if s.idx < bShift then 2 * s.bShiftPow else s.bShiftPow,
          bStep := if s.idx < s.bIn + bIdx then 2 * s.bStep else s.bStep }
      else { s with phase := 2 }
    else if s.phase = 2 then
      if rb = 1 then
        if s.m = 0 then { s with phase := 25 } else { s with phase := 3, blk := 0 }
      else { s with phase := 99 }
    else if s.phase = 3 then
      { s with phase := 4, lo := 0, hi := s.mhi - 1, qMode := 0, retPhase := 5 }
    else if s.phase = 4 then
      if s.lo < s.hi then
        let mid := (s.lo + s.hi) / 2
        if rb = 1 then { s with hi := mid } else { s with lo := mid + 1 }
      else { s with phase := s.retPhase }
    else if s.phase = 5 then
      { s with phase := 6, w0 := s.lo, e := 0 }
    else if s.phase = 6 then
      if s.e < s.m then
        if rb = 1 then { s with phase := 7, idx := 0, acc := 0, pow2 := 1 }
        else { s with e := s.e + 1 }
      else { s with phase := 13, e := 0 }
    else if s.phase = 7 then
      if s.idx < bCat then
        { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
      else
        { s with phase := 8, idx := 0, acc := s.acc + 1, pow2 := s.bShiftPow }
    else if s.phase = 8 then
      if s.idx < s.bIn then
        { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
      else if s.acc ≤ s.w0 then { s with phase := 9 }
      else { s with phase := 6, e := s.e + 1 }
    else if s.phase = 9 then
      if rb = 1 then { s with phase := 10, idx := 0 }
      else { s with phase := 6, e := s.e + 1 }
    else if s.phase = 10 then
      if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 11, lo := rb }
      else { s with phase := 12, idx := 0, acc := s.e }
    else if s.phase = 11 then
      { s with phase := 10, idx := s.idx + 1 }
    else if s.phase = 12 then
      if s.idx < bIdx then { s with idx := s.idx + 1, acc := s.acc / 2 }
      else if s.blk + 1 < s.m then { s with phase := 3, blk := s.blk + 1 }
      else { s with phase := 20, blk := s.blk + 1 }
    else if s.phase = 13 then
      if s.e < s.m then { s with phase := 14, lo := if rb = 1 then 0 else 1 }
      else { s with phase := 15 }
    else if s.phase = 14 then
      { s with phase := 13, e := s.e + 1 }
    else if s.phase = 15 then
      if s.blk = 0 then { s with phase := 99 }
      else { s with phase := 16, blk := s.blk - 1, idx := 0, acc := 0, pow2 := 1 }
    else if s.phase = 16 then
      if s.idx < bIdx then
        { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
      else
        { s with
          phase := 4, e := s.acc, lo := 0, hi := s.mhi - 1, qMode := 3, retPhase := 17 }
    else if s.phase = 17 then
      { s with phase := 4, w0 := s.lo, lo := 0, hi := s.mhi - 1, qMode := 2, retPhase := 18 }
    else if s.phase = 18 then
      { s with phase := 19, acc := (s.w0 - s.lo) % s.bShiftPow - 1, idx := 0 }
    else if s.phase = 19 then
      if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 26, lo := rb }
      else { s with phase := 27, idx := 0 }
    else if s.phase = 26 then
      { s with phase := 19, idx := s.idx + 1 }
    else if s.phase = 27 then
      if s.idx < bCat then { s with idx := s.idx + 1, acc := s.acc / 2 }
      else { s with phase := 15 }
    else if s.phase = 20 then
      { s with phase := 4, lo := 0, hi := s.bStep - 1, qMode := 4, retPhase := 21 }
    else if s.phase = 21 then
      { s with phase := 22, w0 := s.lo, e := 0, acc := 0 }
    else if s.phase = 22 then
      if s.e < s.m then
        if s.acc + 1 ≤ s.kVal then { s with phase := 23, lo := rb }
        else { s with phase := 23, lo := 0 }
      else { s with phase := 15 }
    else if s.phase = 23 then
      { s with phase := 24 }
    else if s.phase = 24 then
      { s with phase := 22, acc := s.acc + s.lo, e := s.e + 1 }
    else if s.phase = 25 then
      { s with phase := 99 }
    else s
  halted s := decide (s.phase = 99)
  qInit arg := searchQInit bitPos (arg.1.toQParams, arg.2)
  qMachine := searchQMachine
  qOut := searchQOut

/-! ### 3. `ComputableInSpace` for `fixedCardMachine` -/

private theorem budget_fixedCardSt_field {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {g : α → FixedCardSt} (hg : ComputableInSpace g encIn encFixedCardSt Bs) (k : Fin 18) :
    ComputableInSpace (fun x => (g x).toList.getD k.val 0) encIn encNat Bs := by
  have hl : ComputableInSpace (fun x => (g x).toList) encIn (encList encNat) Bs :=
    hg.of_enc_eq fun _ => rfl
  exact ComputableInSpace.budget_getD_const 0 k.val hl

private theorem budget_fixedCardSt_mk {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (f : Fin 18 → α → ℕ) (hf : ∀ i, ComputableInSpace (f i) encIn encNat Bs) :
    ComputableInSpace (fun x => FixedCardSt.mk
      (f 0 x) (f 1 x) (f 2 x) (f 3 x) (f 4 x) (f 5 x) (f 6 x) (f 7 x) (f 8 x)
      (f 9 x) (f 10 x) (f 11 x) (f 12 x) (f 13 x) (f 14 x) (f 15 x) (f 16 x) (f 17 x))
      encIn encFixedCardSt Bs := by
  have hl := ComputableInSpace.budget_listOfFn (enc := encNat) (m := 18) f hf
  exact hl.of_enc_eq fun x => by
    change encList encNat (List.ofFn fun i : Fin 18 => f i x) = _
    rfl

private theorem budget_searchQParams_mk {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (f : Fin 9 → α → ℕ) (hf : ∀ i, ComputableInSpace (f i) encIn encNat Bs) :
    ComputableInSpace (fun x => SearchQParams.mk
      (f 0 x) (f 1 x) (f 2 x) (f 3 x) (f 4 x) (f 5 x) (f 6 x) (f 7 x) (f 8 x))
      encIn encSearchQParams Bs := by
  have hl := ComputableInSpace.budget_listOfFn (enc := encNat) (m := 9) f hf
  exact hl.of_enc_eq fun x => by
    change encList encNat (List.ofFn fun i : Fin 9 => f i x) = _
    rfl

theorem fixedCardSt_toQParams_inSpace :
    ComputableInSpace FixedCardSt.toQParams encFixedCardSt encSearchQParams
      (fun s => (encFixedCardSt s).length) := by
  let Bs : FixedCardSt → ℕ := fun s => (encFixedCardSt s).length
  have hid : ComputableInSpace (id : FixedCardSt → FixedCardSt) encFixedCardSt encFixedCardSt Bs :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have r := fun k : Fin 18 => budget_fixedCardSt_field hid k
  have hph : ComputableInSpace (fun s : FixedCardSt => s.phase) encFixedCardSt encNat Bs :=
    (r 0).of_enc_eq fun _ => rfl
  have hn : ComputableInSpace (fun s : FixedCardSt => s.n) encFixedCardSt encNat Bs :=
    (r 1).of_enc_eq fun _ => rfl
  have hm : ComputableInSpace (fun s : FixedCardSt => s.m) encFixedCardSt encNat Bs :=
    (r 2).of_enc_eq fun _ => rfl
  have hbIn : ComputableInSpace (fun s : FixedCardSt => s.bIn) encFixedCardSt encNat Bs :=
    (r 3).of_enc_eq fun _ => rfl
  have hkVal : ComputableInSpace (fun s : FixedCardSt => s.kVal) encFixedCardSt encNat Bs :=
    (r 4).of_enc_eq fun _ => rfl
  have hbStep : ComputableInSpace (fun s : FixedCardSt => s.bStep) encFixedCardSt encNat Bs :=
    (r 7).of_enc_eq fun _ => rfl
  have hblk : ComputableInSpace (fun s : FixedCardSt => s.blk) encFixedCardSt encNat Bs :=
    (r 8).of_enc_eq fun _ => rfl
  have he : ComputableInSpace (fun s : FixedCardSt => s.e) encFixedCardSt encNat Bs :=
    (r 9).of_enc_eq fun _ => rfl
  have hlo : ComputableInSpace (fun s : FixedCardSt => s.lo) encFixedCardSt encNat Bs :=
    (r 10).of_enc_eq fun _ => rfl
  have hhi : ComputableInSpace (fun s : FixedCardSt => s.hi) encFixedCardSt encNat Bs :=
    (r 11).of_enc_eq fun _ => rfl
  have hw0 : ComputableInSpace (fun s : FixedCardSt => s.w0) encFixedCardSt encNat Bs :=
    (r 12).of_enc_eq fun _ => rfl
  have hacc : ComputableInSpace (fun s : FixedCardSt => s.acc) encFixedCardSt encNat Bs :=
    (r 14).of_enc_eq fun _ => rfl
  have hqm : ComputableInSpace (fun s : FixedCardSt => s.qMode) encFixedCardSt encNat Bs :=
    (r 17).of_enc_eq fun _ => rfl
  have mkP : ∀ (f3 f4 f5 f6 f7 f8 : FixedCardSt → ℕ),
      ComputableInSpace f3 encFixedCardSt encNat Bs →
      ComputableInSpace f4 encFixedCardSt encNat Bs →
      ComputableInSpace f5 encFixedCardSt encNat Bs →
      ComputableInSpace f6 encFixedCardSt encNat Bs →
      ComputableInSpace f7 encFixedCardSt encNat Bs →
      ComputableInSpace f8 encFixedCardSt encNat Bs →
      ComputableInSpace (fun s => SearchQParams.mk s.n s.m s.bIn (f3 s) (f4 s) (f5 s) (f6 s)
        (f7 s) (f8 s)) encFixedCardSt encSearchQParams Bs :=
    fun f3 f4 f5 f6 f7 f8 h3 h4 h5 h6 h7 h8 =>
      budget_searchQParams_mk
        (fun i => match i.val with
          | 0 => fun s => s.n | 1 => fun s => s.m | 2 => fun s => s.bIn
          | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6 | 7 => f7 | _ => f8)
        (fun ⟨i, hi⟩ => match i, hi with
          | 0, _ => hn | 1, _ => hm | 2, _ => hbIn | 3, _ => h3 | 4, _ => h4
          | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8)
  have h2 := mkP _ _ _ _ _ _ (budget_const 0) (budget_const 0) (budget_const 4)
    (budget_const 0) (budget_const 0) hbStep
  have hisC := budget_ite (encB := encNat)
    (budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
      (budget_prod (budget_natEq hqm (budget_const 2)) (budget_natEq hqm (budget_const 3))))
    (budget_const 1) (budget_const 0)
  have hmid := budget_natDiv (budget_natAdd hlo hhi) (budget_const 2)
  have h4 := mkP _ _ _ _ _ _ hblk hisC hqm he hw0 hmid
  have h6 := mkP _ _ _ _ _ _ hblk (budget_const 0) (budget_const 1) he hw0 hw0
  have h9 := mkP _ _ _ _ _ _ hblk (budget_const 0) (budget_const 2) he hw0 (budget_natSub hw0 hacc)
  have hthr22 := budget_natAdd
    (budget_natMul (budget_natPred (budget_natSub hkVal hacc)) hbStep) hw0
  have h22 := mkP _ _ _ _ _ _ (budget_const 0) (budget_const 0) (budget_const 5) he hw0 hthr22
  have hdef := mkP _ _ _ _ _ _ (budget_const 0) (budget_const 0) (budget_const 4)
    (budget_const 0) (budget_const 0) (budget_const 0)
  have h6or13 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 || q.2)
    (budget_prod (budget_natEq hph (budget_const 6)) (budget_natEq hph (budget_const 13)))
  exact (budget_ite (budget_natEq hph (budget_const 2)) h2
    (budget_ite (budget_natEq hph (budget_const 4)) h4
      (budget_ite h6or13 h6
        (budget_ite (budget_natEq hph (budget_const 9)) h9
          (budget_ite (budget_natEq hph (budget_const 22)) h22 hdef))))).of_enc_eq fun s => by
    unfold FixedCardSt.toQParams
    simp only [Bool.or_eq_true, decide_eq_true_eq]

private theorem fixedCardMachine_stepOp_halted_inSpace {mFn bInFn kFn : ℕ → ℕ}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    (hbp : ComputableInSpace bitPos (encPair encNat (encPair encNat encNat))
      (encOption encNat) (fun p => (encPair encNat (encPair encNat encNat) p).length)) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    ComputableInSpace M.stepOp encFixedCardSt (encOption encCatOp)
      (fun s => (encFixedCardSt s).length) ∧
    ComputableInSpace M.halted encFixedCardSt encBool (fun s => (encFixedCardSt s).length) := by
  -- `halted` & `stepOp`:
  let Bs1 : FixedCardSt → ℕ := fun s => (encFixedCardSt s).length
  have hid1 : ComputableInSpace (id : FixedCardSt →
    FixedCardSt) encFixedCardSt encFixedCardSt Bs1 :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have f1 := fun k : Fin 18 => budget_fixedCardSt_field hid1 k
  have hph1 : ComputableInSpace (fun s : FixedCardSt => s.phase) encFixedCardSt encNat Bs1 :=
    (f1 0).of_enc_eq fun _ => rfl
  have hn1 : ComputableInSpace (fun s : FixedCardSt => s.n) encFixedCardSt encNat Bs1 :=
    (f1 1).of_enc_eq fun _ => rfl
  have hm1 : ComputableInSpace (fun s : FixedCardSt => s.m) encFixedCardSt encNat Bs1 :=
    (f1 2).of_enc_eq fun _ => rfl
  have hbIn1 : ComputableInSpace (fun s : FixedCardSt => s.bIn) encFixedCardSt encNat Bs1 :=
    (f1 3).of_enc_eq fun _ => rfl
  have hk1 : ComputableInSpace (fun s : FixedCardSt => s.kVal) encFixedCardSt encNat Bs1 :=
    (f1 4).of_enc_eq fun _ => rfl
  have hblk1 : ComputableInSpace (fun s : FixedCardSt => s.blk) encFixedCardSt encNat Bs1 :=
    (f1 8).of_enc_eq fun _ => rfl
  have he1 : ComputableInSpace (fun s : FixedCardSt => s.e) encFixedCardSt encNat Bs1 :=
    (f1 9).of_enc_eq fun _ => rfl
  have hlo1 : ComputableInSpace (fun s : FixedCardSt => s.lo) encFixedCardSt encNat Bs1 :=
    (f1 10).of_enc_eq fun _ => rfl
  have hhi1 : ComputableInSpace (fun s : FixedCardSt => s.hi) encFixedCardSt encNat Bs1 :=
    (f1 11).of_enc_eq fun _ => rfl
  have hidx1 : ComputableInSpace (fun s : FixedCardSt => s.idx) encFixedCardSt encNat Bs1 :=
    (f1 13).of_enc_eq fun _ => rfl
  have hacc1 : ComputableInSpace (fun s : FixedCardSt => s.acc) encFixedCardSt encNat Bs1 :=
    (f1 14).of_enc_eq fun _ => rfl
  have hhalt : ComputableInSpace (fixedCardMachine mFn bInFn kFn bitPos).halted
      encFixedCardSt encBool Bs1 :=
    (budget_natEq hph1 (budget_const 99)).of_enc_eq fun _ => rfl
  have hstepOp : ComputableInSpace (fixedCardMachine mFn bInFn kFn bitPos).stepOp
      encFixedCardSt (encOption encCatOp) Bs1 := by
    have hbIdx1 := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc hm1))
    have hbCat1 := budget_natSucc hbIdx1
    have hblkLen1 := budget_natMul hm1 hbCat1
    have hbaseE := budget_natAdd (budget_natAdd (budget_natMul hblk1 hblkLen1)
      (budget_natMul he1 hbCat1)) hidx1
    have hbaseM := budget_natAdd (budget_natAdd (budget_natMul hblk1 hblkLen1)
      (budget_natMul (budget_natPred hm1) hbCat1)) hidx1
    have hvramBlk := budget_natAdd (budget_natAdd (budget_natMul hblk1 hblkLen1)
      (budget_natMul (budget_natPred hm1) hbCat1)) hbIdx1
    have hvramE := budget_natAdd (budget_natAdd (budget_natMul he1 hblkLen1)
      (budget_natMul (budget_natPred hm1) hbCat1)) hbIdx1
    have hnop : ComputableInSpace (fun _ : FixedCardSt => some CatOp.nop)
        encFixedCardSt (encOption encCatOp) Bs1 := budget_const (some CatOp.nop)
    have hnone : ComputableInSpace (fun _ : FixedCardSt => (none : Option CatOp))
        encFixedCardSt (encOption encCatOp) Bs1 := budget_const none
    have hbp1 := budget_comp_linear hbp (budget_prod hn1 (budget_prod he1 hidx1))
    have hop8 := budget_ite (budget_natLt hidx1 hbIn1)
      (budget_ite (budget_optionIsSome hbp1)
        (budget_optionSome (ComputableInSpace.budget_catOp_readInput (budget_optionGetD 0 hbp1)))
        hnop)
      hnop
    have hcond10 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_natLt he1 (budget_natPred hm1)) (budget_natLt hidx1 hbCat1))
    have hcond22 := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_natLt he1 hm1)
        (budget_natLt hacc1 hk1))
    have hloB := budget_natEq hlo1 (budget_const 1)
    have haccB := budget_natEq (budget_natMod hacc1 (budget_const 2)) (budget_const 1)
    have hbr :=
      budget_ite (budget_natEq hph1 (budget_const 0))
        (budget_optionSome (ComputableInSpace.budget_catOp_readInput hn1))
      (budget_ite (budget_natEq hph1 (budget_const 2)) hnone
      (budget_ite (budget_natEq hph1 (budget_const 4))
        (budget_ite (budget_natLt hlo1 hhi1) hnone hnop)
      (budget_ite (budget_natEq hph1 (budget_const 6))
        (budget_ite (budget_natLt he1 hm1) hnone (budget_const (some (.emitBit true))))
      (budget_ite (budget_natEq hph1 (budget_const 7))
        (budget_ite (budget_natLt hidx1 hbCat1)
          (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseE)) hnop)
      (budget_ite (budget_natEq hph1 (budget_const 8)) hop8
      (budget_ite (budget_natEq hph1 (budget_const 9)) hnone
      (budget_ite (budget_natEq hph1 (budget_const 10))
        (budget_ite hcond10
          (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseM)) hnop)
      (budget_ite (budget_natEq hph1 (budget_const 11))
        (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseE hloB))
      (budget_ite (budget_natEq hph1 (budget_const 12))
        (budget_ite (budget_natLt hidx1 hbIdx1)
          (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseM haccB))
          (budget_optionSome
            (ComputableInSpace.budget_catOp_writeCat hvramBlk (budget_const false))))
      (budget_ite (budget_natEq hph1 (budget_const 13))
        (budget_ite (budget_natLt he1 hm1) hnone hnop)
      (budget_ite (budget_natEq hph1 (budget_const 14))
        (budget_optionSome (ComputableInSpace.budget_catOp_emitBit hloB))
      (budget_ite (budget_natEq hph1 (budget_const 16))
        (budget_ite (budget_natLt hidx1 hbIdx1)
          (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseM)) hnop)
      (budget_ite (budget_natEq hph1 (budget_const 19))
        (budget_ite hcond10
          (budget_optionSome (ComputableInSpace.budget_catOp_readCat hbaseE)) hnop)
      (budget_ite (budget_natEq hph1 (budget_const 26))
        (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseM hloB))
      (budget_ite (budget_natEq hph1 (budget_const 27))
        (budget_ite (budget_natLt hidx1 hbCat1)
          (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hbaseE haccB)) hnop)
      (budget_ite (budget_natEq hph1 (budget_const 21)) (budget_const (some (.emitBit true)))
      (budget_ite (budget_natEq hph1 (budget_const 22)) (budget_ite hcond22 hnone hnop)
      (budget_ite (budget_natEq hph1 (budget_const 23))
        (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hvramE hloB))
      (budget_ite (budget_natEq hph1 (budget_const 24))
        (budget_optionSome (ComputableInSpace.budget_catOp_emitBit hloB))
      (budget_ite (budget_natEq hph1 (budget_const 25)) (budget_const (some (.emitBit true)))
        hnop))))))))))))))))))))
    refine hbr.of_enc_eq fun s => ?_
    unfold fixedCardMachine; dsimp only [srchVramPos_eq, srchBlockLen_eq, srchBCat_eq, srchBIdx_eq]
    have h8 : (if s.idx < s.bIn then
          match bitPos (s.n, s.e, s.idx) with
          | some addr => some (CatOp.readInput addr) | none => some CatOp.nop
        else some CatOp.nop) =
        (if decide (s.idx < s.bIn) = true then
          if (bitPos (s.n, s.e, s.idx)).isSome = true then
            some (CatOp.readInput ((bitPos (s.n, s.e, s.idx)).getD 0))
          else some CatOp.nop
        else some CatOp.nop) := by
      cases bitPos (s.n, s.e, s.idx) <;> simp
    have hle : (s.acc + 1 ≤ s.kVal) ↔ (s.acc < s.kVal) := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, hle, h8]
  exact ⟨hstepOp, hhalt⟩

private def fixedCardNextBranch (mFn bInFn kFn : ℕ → ℕ) (ph : ℕ)
    (arg : FixedCardSt × Option Bool) : FixedCardSt :=
  let s := arg.1; let rb : ℕ := if arg.2.getD false then 1 else 0
  let bIdx := srchBIdx s.m; let bCat := srchBCat s.m
  let bShift := srchBShift s.m; let eHi := srchEHi s.m s.bIn
  match ph with
  | 0 => if arg.2.isSome then { s with n := s.n + 1 }
         else { s with phase := 1, m := mFn s.n, bIn := bInFn s.n, kVal := kFn s.n,
                       mhi := 1, bShiftPow := 1, bStep := 1, idx := 0 }
  | 1 => if s.idx < eHi then
           { s with idx := s.idx + 1, mhi := 2 * s.mhi,
                    bShiftPow := if s.idx < bShift then 2 * s.bShiftPow else s.bShiftPow,
                    bStep := if s.idx < s.bIn + bIdx then 2 * s.bStep else s.bStep }
         else { s with phase := 2 }
  | 2 => if rb = 1 then (if s.m = 0 then { s with phase := 25 } else { s with phase := 3, blk :=
    0 })
         else { s with phase := 99 }
  | 3 => { s with phase := 4, lo := 0, hi := s.mhi - 1, qMode := 0, retPhase := 5 }
  | 4 => if s.lo < s.hi then
           let mid := (s.lo + s.hi) / 2
           if rb = 1 then { s with hi := mid } else { s with lo := mid + 1 }
         else { s with phase := s.retPhase }
  | 5 => { s with phase := 6, w0 := s.lo, e := 0 }
  | 6 => if s.e < s.m then
           if rb = 1 then { s with phase := 7, idx := 0, acc := 0, pow2 := 1 }
           else { s with e := s.e + 1 }
         else { s with phase := 13, e := 0 }
  | 7 => if s.idx < bCat then
           { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
         else { s with phase := 8, idx := 0, acc := s.acc + 1, pow2 := s.bShiftPow }
  | 8 => if s.idx < s.bIn then
           { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
         else if s.acc ≤ s.w0 then { s with phase := 9 }
         else { s with phase := 6, e := s.e + 1 }
  | 9 => if rb = 1 then { s with phase := 10, idx := 0 }
         else { s with phase := 6, e := s.e + 1 }
  | 10 => if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 11, lo := rb }
          else { s with phase := 12, idx := 0, acc := s.e }
  | 11 => { s with phase := 10, idx := s.idx + 1 }
  | 12 => if s.idx < bIdx then { s with idx := s.idx + 1, acc := s.acc / 2 }
          else if s.blk + 1 < s.m then { s with phase := 3, blk := s.blk + 1 }
          else { s with phase := 20, blk := s.blk + 1 }
  | 13 => if s.e < s.m then { s with phase := 14, lo := if rb = 1 then 0 else 1 }
          else { s with phase := 15 }
  | 14 => { s with phase := 13, e := s.e + 1 }
  | 15 => if s.blk = 0 then { s with phase := 99 }
          else { s with phase := 16, blk := s.blk - 1, idx := 0, acc := 0, pow2 := 1 }
  | 16 => if s.idx < bIdx then
            { s with idx := s.idx + 1, acc := s.acc + rb * s.pow2, pow2 := 2 * s.pow2 }
          else { s with phase := 4, e := s.acc, lo := 0, hi := s.mhi - 1, qMode := 3,
                        retPhase := 17 }
  | 17 => { s with phase := 4, w0 := s.lo, lo := 0, hi := s.mhi - 1, qMode := 2,
                   retPhase := 18 }
  | 18 => { s with phase := 19, acc := (s.w0 - s.lo) % s.bShiftPow - 1, idx := 0 }
  | 19 => if s.e < s.m - 1 ∧ s.idx < bCat then { s with phase := 26, lo := rb }
          else { s with phase := 27, idx := 0 }
  | 20 => { s with phase := 4, lo := 0, hi := s.bStep - 1, qMode := 4, retPhase := 21 }
  | 21 => { s with phase := 22, w0 := s.lo, e := 0, acc := 0 }
  | 22 => if s.e < s.m then
            if s.acc + 1 ≤ s.kVal then { s with phase := 23, lo := rb }
            else { s with phase := 23, lo := 0 }
          else { s with phase := 15 }
  | 23 => { s with phase := 24 }
  | 24 => { s with phase := 22, acc := s.acc + s.lo, e := s.e + 1 }
  | 25 => { s with phase := 99 }
  | 26 => { s with phase := 19, idx := s.idx + 1 }
  | 27 => if s.idx < bCat then { s with idx := s.idx + 1, acc := s.acc / 2 }
          else { s with phase := 15 }
  | _ => s

private theorem mkFixedCardSt_inSpace
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 :
      FixedCardSt × Option Bool → ℕ}
    (h0 : ComputableInSpace u0 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h1 : ComputableInSpace u1 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h2 : ComputableInSpace u2 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h3 : ComputableInSpace u3 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h4 : ComputableInSpace u4 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h5 : ComputableInSpace u5 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h6 : ComputableInSpace u6 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h7 : ComputableInSpace u7 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h8 : ComputableInSpace u8 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h9 : ComputableInSpace u9 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h10 : ComputableInSpace u10 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h11 : ComputableInSpace u11 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h12 : ComputableInSpace u12 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h13 : ComputableInSpace u13 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h14 : ComputableInSpace u14 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h15 : ComputableInSpace u15 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h16 : ComputableInSpace u16 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length))
    (h17 : ComputableInSpace u17 (encPair encFixedCardSt (encOption encBool)) encNat
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length)) :
    ComputableInSpace (fun p => FixedCardSt.mk (u0 p) (u1 p) (u2 p) (u3 p) (u4 p) (u5 p) (u6 p)
      (u7 p) (u8 p) (u9 p) (u10 p) (u11 p) (u12 p) (u13 p) (u14 p) (u15 p) (u16 p) (u17 p))
      (encPair encFixedCardSt (encOption encBool)) encFixedCardSt
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length) :=
  budget_fixedCardSt_mk
    (fun i => match i.val with
      | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | 5 => u5 | 6 => u6 | 7 => u7
      | 8 => u8 | 9 => u9 | 10 => u10 | 11 => u11 | 12 => u12 | 13 => u13 | 14 => u14
      | 15 => u15 | 16 => u16 | _ => u17)
    (fun ⟨i, hi⟩ => match i, hi with
      | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5
      | 6, _ => h6 | 7, _ => h7 | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11
      | 12, _ => h12 | 13, _ => h13 | 14, _ => h14 | 15, _ => h15 | 16, _ => h16
      | 17, _ => h17 | _ + 18, hi => absurd hi (by omega))

private theorem fixedCardNextBranch_lo_inSpace {mFn bInFn kFn : ℕ → ℕ}
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length))
    (ph : ℕ) (hph : ph < 14) :
    ComputableInSpace (fixedCardNextBranch mFn bInFn kFn ph)
      (encPair encFixedCardSt (encOption encBool)) encFixedCardSt
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length) := by
  let enc2 := encPair encFixedCardSt (encOption encBool)
  let Bs2 : FixedCardSt × Option Bool → ℕ := fun p => (enc2 p).length
  have hs2 := ComputableInSpace.fst encFixedCardSt (encOption encBool)
  have hrep2 := ComputableInSpace.snd encFixedCardSt (encOption encBool)
  have hrb := budget_ite (encB := encNat) (budget_optionGetD false hrep2)
    (budget_const 1) (budget_const 0)
  have hsome := budget_optionIsSome hrep2
  have g := fun k : Fin 18 => budget_fixedCardSt_field hs2 k
  have g0 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.phase) enc2 encNat Bs2 :=
    (g 0).of_enc_eq fun _ => rfl
  have g1 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.n) enc2 encNat Bs2 :=
    (g 1).of_enc_eq fun _ => rfl
  have g2 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.m) enc2 encNat Bs2 :=
    (g 2).of_enc_eq fun _ => rfl
  have g3 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.bIn) enc2 encNat Bs2 :=
    (g 3).of_enc_eq fun _ => rfl
  have g4 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.kVal) enc2 encNat Bs2 :=
    (g 4).of_enc_eq fun _ => rfl
  have g5 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.mhi) enc2 encNat Bs2 :=
    (g 5).of_enc_eq fun _ => rfl
  have g6 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.bShiftPow)
      enc2 encNat Bs2 :=
    (g 6).of_enc_eq fun _ => rfl
  have g7 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.bStep) enc2 encNat Bs2 :=
    (g 7).of_enc_eq fun _ => rfl
  have g8 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.blk) enc2 encNat Bs2 :=
    (g 8).of_enc_eq fun _ => rfl
  have g9 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.e) enc2 encNat Bs2 :=
    (g 9).of_enc_eq fun _ => rfl
  have g10 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.lo) enc2 encNat Bs2 :=
    (g 10).of_enc_eq fun _ => rfl
  have g11 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.hi) enc2 encNat Bs2 :=
    (g 11).of_enc_eq fun _ => rfl
  have g12 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.w0) enc2 encNat Bs2 :=
    (g 12).of_enc_eq fun _ => rfl
  have g13 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.idx) enc2 encNat Bs2 :=
    (g 13).of_enc_eq fun _ => rfl
  have g14 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.acc) enc2 encNat Bs2 :=
    (g 14).of_enc_eq fun _ => rfl
  have g15 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.pow2) enc2 encNat Bs2 :=
    (g 15).of_enc_eq fun _ => rfl
  have g16 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.retPhase)
      enc2 encNat Bs2 :=
    (g 16).of_enc_eq fun _ => rfl
  have g17 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.qMode) enc2 encNat Bs2 :=
    (g 17).of_enc_eq fun _ => rfl
  have hbIdx2 := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc g2))
  have hbCat2 := budget_natSucc hbIdx2
  have hbShift2 := budget_natSucc (budget_natAdd hbCat2 hbIdx2)
  have heHi2 := budget_natAdd (budget_natAdd hbIdx2 g3) hbShift2
  match ph with
  | 0 =>
    exact (budget_ite hsome
      (mkFixedCardSt_inSpace g0 (budget_natSucc g1) g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 1) g1
        (budget_comp_linear hmFn g1) (budget_comp_linear hbInFn g1) (budget_comp_linear hkFn g1)
        (budget_const 1) (budget_const 1) (budget_const 1)
        g8 g9 g10 g11 g12 (budget_const 0) g14 g15 g16 g17)).of_enc_eq fun ⟨s, rep⟩ => by
      dsimp [fixedCardNextBranch]; cases rep <;> rfl
  | 1 =>
    exact (budget_ite (budget_natLt g13 heHi2)
      (mkFixedCardSt_inSpace g0 g1 g2 g3 g4
        (budget_natMul (budget_const 2) g5)
        (budget_ite (budget_natLt g13 hbShift2) (budget_natMul (budget_const 2) g6) g6)
        (budget_ite (budget_natLt g13 (budget_natAdd g3 hbIdx2))
          (budget_natMul (budget_const 2) g7) g7)
        g8 g9 g10 g11 g12 (budget_natSucc g13) g14 g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 2) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch, srchEHi_eq, srchBShift_eq, srchBCat_eq, srchBIdx_eq]
      simp only [decide_eq_true_eq]; congr 1
  | 2 =>
    exact (budget_ite (budget_natEq hrb (budget_const 1))
      (budget_ite (budget_natIsZero g2)
        (mkFixedCardSt_inSpace (budget_const 25) g1 g2 g3 g4 g5 g6 g7
          g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)
        (mkFixedCardSt_inSpace (budget_const 3) g1 g2 g3 g4 g5 g6 g7
          (budget_const 0) g9 g10 g11 g12 g13 g14 g15 g16 g17))
      (mkFixedCardSt_inSpace (budget_const 99) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq]
  | 3 =>
    exact (mkFixedCardSt_inSpace (budget_const 4) g1 g2 g3 g4 g5 g6 g7
      g8 g9 (budget_const 0) (budget_natPred g5) g12 g13 g14 g15 (budget_const 5)
      (budget_const 0)).of_enc_eq fun _ => rfl
  | 4 =>
    have hmid := budget_natDiv (budget_natAdd g10 g11) (budget_const 2)
    exact (budget_ite (budget_natLt g10 g11)
      (budget_ite (budget_natEq hrb (budget_const 1))
        (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
          g8 g9 g10 hmid g12 g13 g14 g15 g16 g17)
        (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
          g8 g9 (budget_natSucc hmid) g11 g12 g13 g14 g15 g16 g17))
      (mkFixedCardSt_inSpace g16 g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq]
  | 5 =>
    exact (mkFixedCardSt_inSpace (budget_const 6) g1 g2 g3 g4 g5 g6 g7
      g8 (budget_const 0) g10 g11 g10 g13 g14 g15 g16 g17).of_enc_eq fun _ => rfl
  | 6 =>
    exact (budget_ite (budget_natLt g9 g2)
      (budget_ite (budget_natEq hrb (budget_const 1))
        (mkFixedCardSt_inSpace (budget_const 7) g1 g2 g3 g4 g5 g6 g7
          g8 g9 g10 g11 g12 (budget_const 0) (budget_const 0) (budget_const 1) g16 g17)
        (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
          g8 (budget_natSucc g9) g10 g11 g12 g13 g14 g15 g16 g17))
      (mkFixedCardSt_inSpace (budget_const 13) g1 g2 g3 g4 g5 g6 g7
        g8 (budget_const 0) g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq]
  | 7 =>
    exact (budget_ite (budget_natLt g13 hbCat2)
      (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_natSucc g13) (budget_natAdd g14 (budget_natMul hrb g15))
        (budget_natMul (budget_const 2) g15) g16 g17)
      (mkFixedCardSt_inSpace (budget_const 8) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_const 0)
          (budget_natSucc g14) g6 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch, srchBCat_eq, srchBIdx_eq]
      simp only [decide_eq_true_eq]; congr 1
  | 8 =>
    have hleW := budget_natLt g14 (budget_natSucc g12)
    exact (budget_ite (budget_natLt g13 g3)
      (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_natSucc g13) (budget_natAdd g14 (budget_natMul hrb g15))
        (budget_natMul (budget_const 2) g15) g16 g17)
      (budget_ite hleW
        (mkFixedCardSt_inSpace (budget_const 9) g1 g2 g3 g4 g5 g6 g7
          g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)
        (mkFixedCardSt_inSpace (budget_const 6) g1 g2 g3 g4 g5 g6 g7
          g8 (budget_natSucc g9) g10 g11 g12 g13 g14 g15 g16 g17))).of_enc_eq fun p => by
      have hle : (p.1.acc ≤ p.1.w0) ↔ (p.1.acc < p.1.w0 + 1) := by omega
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq, hle]
  | 9 =>
    exact (budget_ite (budget_natEq hrb (budget_const 1))
      (mkFixedCardSt_inSpace (budget_const 10) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_const 0) g14 g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 6) g1 g2 g3 g4 g5 g6 g7
        g8 (budget_natSucc g9) g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq]
  | 10 =>
    have hc := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_natLt g9 (budget_natPred g2)) (budget_natLt g13 hbCat2))
    exact (budget_ite hc
      (mkFixedCardSt_inSpace (budget_const 11) g1 g2 g3 g4 g5 g6 g7
        g8 g9 hrb g11 g12 g13 g14 g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 12) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_const 0) g9 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch, srchBCat_eq, srchBIdx_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; congr 1
  | 11 =>
    exact (mkFixedCardSt_inSpace (budget_const 10) g1 g2 g3 g4 g5 g6 g7
      g8 g9 g10 g11 g12 (budget_natSucc g13) g14 g15 g16 g17).of_enc_eq fun _ => rfl
  | 12 =>
    exact (budget_ite (budget_natLt g13 hbIdx2)
      (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_natSucc g13) (budget_natDiv g14 (budget_const 2))
        g15 g16 g17)
      (budget_ite (budget_natLt (budget_natSucc g8) g2)
        (mkFixedCardSt_inSpace (budget_const 3) g1 g2 g3 g4 g5 g6 g7
          (budget_natSucc g8) g9 g10 g11 g12 g13 g14 g15 g16 g17)
        (mkFixedCardSt_inSpace (budget_const 20) g1 g2 g3 g4 g5 g6 g7
          (budget_natSucc g8) g9 g10 g11 g12 g13 g14 g15 g16 g17))).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch, srchBIdx_eq]
      simp only [decide_eq_true_eq]; congr 1
  | 13 =>
    exact (budget_ite (budget_natLt g9 g2)
      (mkFixedCardSt_inSpace (budget_const 14) g1 g2 g3 g4 g5 g6 g7
        g8 g9 (budget_ite (budget_natEq hrb (budget_const 1)) (budget_const 0) (budget_const 1))
        g11 g12 g13 g14 g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 15) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq]
  | _ + 14 => exact absurd hph (by omega)

private theorem fixedCardNextBranch_hi_inSpace {mFn bInFn kFn : ℕ → ℕ}
    (ph : ℕ) (hph : 14 ≤ ph) :
    ComputableInSpace (fixedCardNextBranch mFn bInFn kFn ph)
      (encPair encFixedCardSt (encOption encBool)) encFixedCardSt
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length) := by
  let enc2 := encPair encFixedCardSt (encOption encBool)
  let Bs2 : FixedCardSt × Option Bool → ℕ := fun p => (enc2 p).length
  have hs2 := ComputableInSpace.fst encFixedCardSt (encOption encBool)
  have hrep2 := ComputableInSpace.snd encFixedCardSt (encOption encBool)
  have hrb := budget_ite (encB := encNat) (budget_optionGetD false hrep2)
    (budget_const 1) (budget_const 0)
  have hsome := budget_optionIsSome hrep2
  have g := fun k : Fin 18 => budget_fixedCardSt_field hs2 k
  have g0 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.phase) enc2 encNat Bs2 :=
    (g 0).of_enc_eq fun _ => rfl
  have g1 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.n) enc2 encNat Bs2 :=
    (g 1).of_enc_eq fun _ => rfl
  have g2 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.m) enc2 encNat Bs2 :=
    (g 2).of_enc_eq fun _ => rfl
  have g3 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.bIn) enc2 encNat Bs2 :=
    (g 3).of_enc_eq fun _ => rfl
  have g4 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.kVal) enc2 encNat Bs2 :=
    (g 4).of_enc_eq fun _ => rfl
  have g5 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.mhi) enc2 encNat Bs2 :=
    (g 5).of_enc_eq fun _ => rfl
  have g6 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.bShiftPow)
      enc2 encNat Bs2 :=
    (g 6).of_enc_eq fun _ => rfl
  have g7 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.bStep) enc2 encNat Bs2 :=
    (g 7).of_enc_eq fun _ => rfl
  have g8 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.blk) enc2 encNat Bs2 :=
    (g 8).of_enc_eq fun _ => rfl
  have g9 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.e) enc2 encNat Bs2 :=
    (g 9).of_enc_eq fun _ => rfl
  have g10 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.lo) enc2 encNat Bs2 :=
    (g 10).of_enc_eq fun _ => rfl
  have g11 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.hi) enc2 encNat Bs2 :=
    (g 11).of_enc_eq fun _ => rfl
  have g12 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.w0) enc2 encNat Bs2 :=
    (g 12).of_enc_eq fun _ => rfl
  have g13 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.idx) enc2 encNat Bs2 :=
    (g 13).of_enc_eq fun _ => rfl
  have g14 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.acc) enc2 encNat Bs2 :=
    (g 14).of_enc_eq fun _ => rfl
  have g15 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.pow2) enc2 encNat Bs2 :=
    (g 15).of_enc_eq fun _ => rfl
  have g16 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.retPhase)
      enc2 encNat Bs2 :=
    (g 16).of_enc_eq fun _ => rfl
  have g17 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.qMode) enc2 encNat Bs2 :=
    (g 17).of_enc_eq fun _ => rfl
  have hbIdx2 := budget_natSucc (ComputableInSpace.budget_natLog2 (budget_natSucc g2))
  have hbCat2 := budget_natSucc hbIdx2
  have hbShift2 := budget_natSucc (budget_natAdd hbCat2 hbIdx2)
  have heHi2 := budget_natAdd (budget_natAdd hbIdx2 g3) hbShift2
  match ph with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => exact absurd hph (by omega)
  | 14 =>
    exact (mkFixedCardSt_inSpace (budget_const 13) g1 g2 g3 g4 g5 g6 g7
      g8 (budget_natSucc g9) g10 g11 g12 g13 g14 g15 g16 g17).of_enc_eq fun _ => rfl
  | 15 =>
    exact (budget_ite (budget_natIsZero g8)
      (mkFixedCardSt_inSpace (budget_const 99) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 16) g1 g2 g3 g4 g5 g6 g7
        (budget_natPred g8) g9 g10 g11 g12 (budget_const 0) (budget_const 0) (budget_const 1)
        g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq]
  | 16 =>
    exact (budget_ite (budget_natLt g13 hbIdx2)
      (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_natSucc g13) (budget_natAdd g14 (budget_natMul hrb g15))
        (budget_natMul (budget_const 2) g15) g16 g17)
      (mkFixedCardSt_inSpace (budget_const 4) g1 g2 g3 g4 g5 g6 g7
        g8 g14 (budget_const 0) (budget_natPred g5) g12 g13 g14 g15 (budget_const 17)
        (budget_const 3))).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch, srchBIdx_eq]
      simp only [decide_eq_true_eq]; congr 1
  | 17 =>
    exact (mkFixedCardSt_inSpace (budget_const 4) g1 g2 g3 g4 g5 g6 g7
      g8 g9 (budget_const 0) (budget_natPred g5) g10 g13 g14 g15 (budget_const 18)
      (budget_const 2)).of_enc_eq fun _ => rfl
  | 18 =>
    exact (mkFixedCardSt_inSpace (budget_const 19) g1 g2 g3 g4 g5 g6 g7
      g8 g9 g10 g11 g12 (budget_const 0)
      (budget_natPred (budget_natMod (budget_natSub g12 g10) g6)) g15 g16 g17).of_enc_eq
      fun _ => rfl
  | 19 =>
    have hc := budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2)
      (budget_prod (budget_natLt g9 (budget_natPred g2)) (budget_natLt g13 hbCat2))
    exact (budget_ite hc
      (mkFixedCardSt_inSpace (budget_const 26) g1 g2 g3 g4 g5 g6 g7
        g8 g9 hrb g11 g12 g13 g14 g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 27) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_const 0) g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch, srchBCat_eq, srchBIdx_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; congr 1
  | 20 =>
    exact (mkFixedCardSt_inSpace (budget_const 4) g1 g2 g3 g4 g5 g6 g7
      g8 g9 (budget_const 0) (budget_natPred g7) g12 g13 g14 g15 (budget_const 21)
      (budget_const 4)).of_enc_eq fun _ => rfl
  | 21 =>
    exact (mkFixedCardSt_inSpace (budget_const 22) g1 g2 g3 g4 g5 g6 g7
      g8 (budget_const 0) g10 g11 g10 g13 (budget_const 0) g15 g16 g17).of_enc_eq fun _ => rfl
  | 22 =>
    exact (budget_ite (budget_natLt g9 g2)
      (budget_ite (budget_natLt g14 g4)
        (mkFixedCardSt_inSpace (budget_const 23) g1 g2 g3 g4 g5 g6 g7
          g8 g9 hrb g11 g12 g13 g14 g15 g16 g17)
        (mkFixedCardSt_inSpace (budget_const 23) g1 g2 g3 g4 g5 g6 g7
          g8 g9 (budget_const 0) g11 g12 g13 g14 g15 g16 g17))
      (mkFixedCardSt_inSpace (budget_const 15) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun p => by
      have hle : (p.1.acc + 1 ≤ p.1.kVal) ↔ (p.1.acc < p.1.kVal) := by omega
      dsimp [fixedCardNextBranch]; simp only [decide_eq_true_eq, hle]
  | 23 =>
    exact (mkFixedCardSt_inSpace (budget_const 24) g1 g2 g3 g4 g5 g6 g7
      g8 g9 g10 g11 g12 g13 g14 g15 g16 g17).of_enc_eq fun _ => rfl
  | 24 =>
    exact (mkFixedCardSt_inSpace (budget_const 22) g1 g2 g3 g4 g5 g6 g7
      g8 (budget_natSucc g9) g10 g11 g12 g13 (budget_natAdd g14 g10) g15 g16 g17).of_enc_eq
      fun _ => rfl
  | 25 =>
    exact (mkFixedCardSt_inSpace (budget_const 99) g1 g2 g3 g4 g5 g6 g7
      g8 g9 g10 g11 g12 g13 g14 g15 g16 g17).of_enc_eq fun _ => rfl
  | 26 =>
    exact (mkFixedCardSt_inSpace (budget_const 19) g1 g2 g3 g4 g5 g6 g7
      g8 g9 g10 g11 g12 (budget_natSucc g13) g14 g15 g16 g17).of_enc_eq fun _ => rfl
  | 27 =>
    exact (budget_ite (budget_natLt g13 hbCat2)
      (mkFixedCardSt_inSpace g0 g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 (budget_natSucc g13) (budget_natDiv g14 (budget_const 2))
        g15 g16 g17)
      (mkFixedCardSt_inSpace (budget_const 15) g1 g2 g3 g4 g5 g6 g7
        g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)).of_enc_eq fun _ => by
      dsimp [fixedCardNextBranch, srchBCat_eq, srchBIdx_eq]
      simp only [decide_eq_true_eq]; congr 1
  | _ + 28 => exact hs2.of_enc_eq fun _ => rfl

private theorem fixedCardMachine_next_inSpace {mFn bInFn kFn : ℕ → ℕ}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length)) :
    ComputableInSpace (fixedCardMachine mFn bInFn kFn bitPos).next
      (encPair encFixedCardSt (encOption encBool)) encFixedCardSt
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length) := by
  let enc2 := encPair encFixedCardSt (encOption encBool)
  let Bs2 : FixedCardSt × Option Bool → ℕ := fun p => (enc2 p).length
  have hs2 := ComputableInSpace.fst encFixedCardSt (encOption encBool)
  have g0 : ComputableInSpace (fun p : FixedCardSt × Option Bool => p.1.phase) enc2 encNat Bs2 :=
    (budget_fixedCardSt_field hs2 0).of_enc_eq fun _ => rfl
  have hF : ∀ ph : ℕ, ComputableInSpace (fixedCardNextBranch mFn bInFn kFn ph)
      enc2 encFixedCardSt Bs2 := fun ph => by
    by_cases hlt : ph < 14
    · exact fixedCardNextBranch_lo_inSpace hmFn hbInFn hkFn ph hlt
    · exact fixedCardNextBranch_hi_inSpace ph (Nat.le_of_not_lt hlt)
  have hdisp := dispatch (List.range 28) 28 (fixedCardNextBranch mFn bInFn kFn) hF g0
  refine hdisp.of_enc_eq fun ⟨s, rep⟩ => ?_
  have hgetD : (List.range 28).getD s.phase 28 = if s.phase < 28 then s.phase else 28 := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt : s.phase < 28
    · simp [hlt]
    · simp [hlt]
  rw [hgetD]
  unfold fixedCardMachine
  by_cases hlt : s.phase < 28
  · simp only [hlt, ↓reduceIte]
    have : s.phase = 0 ∨ s.phase = 1 ∨ s.phase = 2 ∨ s.phase = 3 ∨ s.phase = 4 ∨
        s.phase = 5 ∨ s.phase = 6 ∨ s.phase = 7 ∨ s.phase = 8 ∨ s.phase = 9 ∨
        s.phase = 10 ∨ s.phase = 11 ∨ s.phase = 12 ∨ s.phase = 13 ∨ s.phase = 14 ∨
        s.phase = 15 ∨ s.phase = 16 ∨ s.phase = 17 ∨ s.phase = 18 ∨ s.phase = 19 ∨
        s.phase = 20 ∨ s.phase = 21 ∨ s.phase = 22 ∨ s.phase = 23 ∨ s.phase = 24 ∨
        s.phase = 25 ∨ s.phase = 26 ∨ s.phase = 27 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h <;> simp [fixedCardNextBranch, h]
  · simp only [hlt, ↓reduceIte, fixedCardNextBranch]
    have hne : ∀ k < 28, s.phase ≠ k := fun k hk => by omega
    simp [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
      hne 8 (by omega), hne 9 (by omega), hne 10 (by omega), hne 11 (by omega),
      hne 12 (by omega), hne 13 (by omega), hne 14 (by omega), hne 15 (by omega),
      hne 16 (by omega), hne 17 (by omega), hne 18 (by omega), hne 19 (by omega),
      hne 20 (by omega), hne 21 (by omega), hne 22 (by omega), hne 23 (by omega),
      hne 24 (by omega), hne 25 (by omega), hne 26 (by omega), hne 27 (by omega)]

/-- Space computability of all components of `fixedCardMachine`. -/
theorem fixedCardMachine_parts_inSpace {mFn bInFn kFn : ℕ → ℕ}
    {bitPos : ℕ × ℕ × ℕ → Option ℕ}
    (hmFn : ComputableInSpace mFn encNat encNat (fun n => (encNat n).length))
    (hbInFn : ComputableInSpace bInFn encNat encNat (fun n => (encNat n).length))
    (hkFn : ComputableInSpace kFn encNat encNat (fun n => (encNat n).length))
    (hbp : ComputableInSpace bitPos (encPair encNat (encPair encNat encNat))
      (encOption encNat) (fun p => (encPair encNat (encPair encNat encNat) p).length)) :
    let M := fixedCardMachine mFn bInFn kFn bitPos
    ComputableInSpace M.stepOp encFixedCardSt (encOption encCatOp)
      (fun s => (encFixedCardSt s).length) ∧
    ComputableInSpace M.next (encPair encFixedCardSt (encOption encBool)) encFixedCardSt
      (fun p => (encPair encFixedCardSt (encOption encBool) p).length) ∧
    ComputableInSpace M.halted encFixedCardSt encBool (fun s => (encFixedCardSt s).length) ∧
    ComputableInSpace M.qInit (encPair encFixedCardSt encNat) encSearchQSt
      (fun p => (encPair encFixedCardSt encNat p).length) ∧
    ComputableInSpace M.qMachine.action encSearchQSt encCatOp
      (fun r => (encSearchQSt r).length) ∧
    ComputableInSpace M.qMachine.next (encPair encSearchQSt (encOption encBool)) encSearchQSt
      (fun p => (encPair encSearchQSt (encOption encBool) p).length) ∧
    ComputableInSpace M.qMachine.halted encSearchQSt encBool
      (fun r => (encSearchQSt r).length) ∧
    ComputableInSpace M.qOut encSearchQSt (encOption encBool)
      (fun r => (encSearchQSt r).length) := by
  obtain ⟨hqA, hqN, hqH, hqO⟩ := searchQMachine_parts_inSpace
  obtain ⟨hstepOp, hhalt⟩ := fixedCardMachine_stepOp_halted_inSpace (mFn := mFn) (bInFn := bInFn)
    (kFn := kFn) hbp
  have hnext := fixedCardMachine_next_inSpace (bitPos := bitPos) hmFn hbInFn hkFn
  have hqI : ComputableInSpace (fixedCardMachine mFn bInFn kFn bitPos).qInit
      (encPair encFixedCardSt encNat) encSearchQSt
      (fun p => (encPair encFixedCardSt encNat p).length) :=
    (budget_comp_linear (searchQInit_inSpace hbp)
      (budget_prod (budget_comp_linear fixedCardSt_toQParams_inSpace
        (ComputableInSpace.fst encFixedCardSt encNat))
        (ComputableInSpace.snd encFixedCardSt encNat))).of_enc_eq fun _ => rfl
  exact ⟨hstepOp, hnext, hhalt, hqI, hqA, hqN, hqH, hqO⟩

end FixedCardMachine

end Papers.arxiv_2512_09374
