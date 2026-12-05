module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493,
   https://arxiv.org/abs/2501.00493, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00493.ComplexityPartialRBA

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Filter-Elimination Algorithm and Lemma `partial-expB1`

Under standard Lean axioms, this module formalizes Steps 3--5 of the filter-elimination decision
algorithm and proves Lemma `partial-expB1` (`example.tex:511-546`) in Section 4 of Płaczek
(`arXiv:2501.00493`): recognizing whether a finite partial structure is a partial residuated
Boolean algebra runs in deterministic exponential time (`2 ^ O(|B|) · poly(|enc(B)|)`, belonging to
both `Cslib.Complexity.E` and `Cslib.Complexity.EXP`).

## Main definitions

- `Papers.arxiv_2501_00493.isPartialPrimeFilterBool`, `Papers.arxiv_2501_00493.relPartialBool`,
  `Papers.arxiv_2501_00493.keepFilterBool`, `Papers.arxiv_2501_00493.filterElimStep`,
  `Papers.arxiv_2501_00493.checkCondSBool`, `Papers.arxiv_2501_00493.stabilizedPrimeFilters`:
  Steps 3--5 of Lemma `partial-expB1`.
- `Papers.arxiv_2501_00493.decideUnitalPartialRBAWithFuel`,
  `Papers.arxiv_2501_00493.decidePartialRBAWithFuel`,
  `Papers.arxiv_2501_00493.UnitalPartialRBALang`, `Papers.arxiv_2501_00493.PartialRBALang`:
  padded polynomial-time verifiers and decision languages for unital and general Definition-3.5
  finite partial residuated Boolean algebras.

## Main results

- `Papers.arxiv_2501_00493.decideUnitalPartialRBAWithFuel_eq_true_iff`,
  `Papers.arxiv_2501_00493.decidePartialRBAWithFuel_eq_true_iff`: soundness and completeness of
  the 5-step filter-elimination algorithm.
- `Papers.arxiv_2501_00493.unitalPartialRBALang_exists_computableInO`,
  `Papers.arxiv_2501_00493.unitalPartialRBALang_mem_E`,
  `Papers.arxiv_2501_00493.unitalPartialRBALang_mem_EXP`,
  `Papers.arxiv_2501_00493.partialRBALang_exists_computableInO`,
  `Papers.arxiv_2501_00493.partialRBALang_mem_E`,
  `Papers.arxiv_2501_00493.partialRBALang_mem_EXP`: Lemma `partial-expB1` (`example.tex:511-514`).
- `Papers.arxiv_2501_00493.not_literalStep2_on_mulNone_boolPartialRBA`: compiling witness for the
  Step 2 unit-multiplication note (`example.tex:526`).
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Linear-exponential padding helper into `Cslib.Complexity.E` -/

/-- General unary-exponential padding into `Cslib.Complexity.E`: if `Ψ` is polynomial-time on
`(b, N)` with `N` in unary, and `L` is computable in unary in polynomial time with
`L b ≤ c * |encB b| + c`, then `{b | Ψ (b, 2 ^ L b) = true} ∈ Cslib.Complexity.E encB`. -/
theorem setOf_mem_E_of_computableInPolyTime_pad_linear {β : Type} {encB : β ↪ List Bool}
    {Ψ : β × ℕ → Bool} (hΨ : ComputableInPolyTime Ψ (encPair encB encUnary) encBool)
    {L : β → ℕ} (hL : ComputableInPolyTime L encB encUnary)
    {c : ℕ} (hLle : ∀ b, L b ≤ c * (encB b).length + c) :
    {b | Ψ (b, 2 ^ L b) = true} ∈ Cslib.Complexity.E encB := by
  obtain ⟨C, D, h⟩ := hΨ.exists_computableInO_pad hL
  let K := D * c + D
  let M := C * 2 ^ (D * c)
  refine Cslib.Complexity.mem_E_iff.mpr
    ⟨K, Cslib.Complexity.DTIME_mono_of_le_mul_add (C := M) (fun _ => le_rfl)
      (Cslib.Complexity.setOf_mem_DTIME_of_computableInO
        (t := fun n => M * 2 ^ (K * n) + M) h fun b => ?_)⟩
  set n := (encB b).length
  have h1 : 2 ^ (D * L b) ≤ 2 ^ (D * c) * 2 ^ (D * c * n) := by
    calc 2 ^ (D * L b) ≤ 2 ^ (D * (c * n + c)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D (hLle b))
      _ = 2 ^ (D * c) * 2 ^ (D * c * n) := by
          rw [← Nat.pow_add]
          congr 1
          ring
  have h2 : (n + 1) ^ D ≤ 2 ^ (D * n) := by
    calc (n + 1) ^ D ≤ (2 ^ n) ^ D := Nat.pow_le_pow_left Nat.lt_two_pow_self D
      _ = 2 ^ (D * n) := by rw [← Nat.pow_mul, Nat.mul_comm]
  calc C * 2 ^ (D * L b) * (n + 1) ^ D
      ≤ C * (2 ^ (D * c) * 2 ^ (D * c * n)) * 2 ^ (D * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C h1) h2
    _ = M * 2 ^ (K * n) := by
        dsimp [M, K]
        rw [← Nat.mul_assoc C, Nat.mul_assoc (C * 2 ^ (D * c)), ← Nat.pow_add]
        congr 2
        ring
    _ ≤ M * 2 ^ (K * n) + M := Nat.le_add_right _ _

/-! ### Steps 3--5 of Lemma `partial-expB1` (`example.tex:529-546`) -/

/-- Step 3 (`example.tex:529-532`): Boolean test checking whether a bitstring `F` of length
`x.card` represents a partial prime filter of `x`. -/
@[expose]
def isPartialPrimeFilterBool (x : EncodedPartialRBA) (F : List Bool) : Bool :=
  let m := x.card
  let elems := List.range m
  (F.length == m) &&
  F.getD x.topIdx false && !(F.getD x.botIdx false) &&
  (elems.all fun a => elems.all fun b =>
    !(leLookup m x.leTable a b && F.getD a false) || F.getD b false) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.infTable a b).elim true fun c =>
      !(F.getD a false && F.getD b false) || F.getD c false) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.supTable a b).elim true fun c =>
      !(F.getD c false) || F.getD a false || F.getD b false)

/-- Boolean test for the ternary partial prime filter relation `relOfPartialRBA` (`ℛ_B(F, G, H)`,
`example.tex:358-365`). -/
@[expose]
def relPartialBool (x : EncodedPartialRBA) (F G H : List Bool) : Bool :=
  let m := x.card
  let elems := List.range m
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.mulTable a b).elim true fun c =>
      !(F.getD a false && G.getD b false) || H.getD c false) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.ldivTable a b).elim true fun c =>
      !(F.getD a false && G.getD c false) || H.getD b false) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.rdivTable b a).elim true fun c =>
      !(F.getD c false && G.getD a false) || H.getD b false)

/-- Step 4.1 (`example.tex:535-536`): test whether `P ∈ ℱ` satisfies `(M⊗)`, `(M\)`, repaired
`(M/)`, and `(M1)` with respect to `ℱ` and `ℐ = {Q ∈ ℱ | 1 ∈ Q}`. -/
@[expose]
def keepFilterBool (x : EncodedPartialRBA) (ℱ : List (List Bool)) (P : List Bool) : Bool :=
  let m := x.card
  let elems := List.range m
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.mulTable a b).elim true fun c =>
      !(P.getD c false) ||
      ℱ.any fun F => ℱ.any fun G => F.getD a false && G.getD b false && relPartialBool x F G P) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.ldivTable a b).elim true fun c =>
      P.getD c false ||
      ℱ.any fun F => ℱ.any fun H =>
        F.getD a false && !(H.getD b false) && relPartialBool x F P H) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.rdivTable b a).elim true fun c =>
      P.getD c false ||
      ℱ.any fun G => ℱ.any fun H =>
        G.getD a false && !(H.getD b false) && relPartialBool x P G H) &&
  (ℱ.any fun G₁ => G₁.getD x.oneIdx false && relPartialBool x P G₁ P) &&
  (ℱ.any fun G₂ => G₂.getD x.oneIdx false && relPartialBool x G₂ P P)

/-- One round of filter elimination `ℱ ↦ {P ∈ ℱ | keepFilterBool x ℱ P}` (`example.tex:535`). -/
@[expose]
def filterElimStep (x : EncodedPartialRBA) (ℱ : List (List Bool)) : List (List Bool) :=
  ℱ.filter (keepFilterBool x ℱ)

/-- Step 5 (`example.tex:540`): separation condition `(S)` on the surviving family `ℱ`. -/
@[expose]
def checkCondSBool (x : EncodedPartialRBA) (ℱ : List (List Bool)) : Bool :=
  let m := x.card
  let elems := List.range m
  elems.all fun a => elems.all fun b =>
    leLookup m x.leTable a b || ℱ.any fun F => F.getD a false && !(F.getD b false)

/-- Enumerate `fuel` subset bitmasks of width `x.card`, then filter to `ℱ₀`. -/
@[expose]
def initialPrimeFilters (x : EncodedPartialRBA) (fuel : ℕ) : List (List Bool) :=
  ((List.range fuel).map fun r => Cslib.BitString.lowBits x.card r).filter
    (isPartialPrimeFilterBool x)

/-- Iterate `filterElimStep x` `ℱ₀.length` times to reach its greatest fixed point inside `ℱ₀`. -/
@[expose]
def stabilizedPrimeFilters (x : EncodedPartialRBA) (fuel : ℕ) : List (List Bool) :=
  let ℱ₀ := initialPrimeFilters x fuel
  (filterElimStep x)^[ℱ₀.length] ℱ₀

/-- Complete 5-step decision procedure of Lemma `partial-expB1` (`example.tex:517-546`) for unital
partial residuated Boolean algebras (`IsPartialRBA ∧ HasUnitMul`), parameterized by unary `fuel`. -/
@[expose]
def decideUnitalPartialRBAWithFuel (p : EncodedPartialRBA × ℕ) : Bool :=
  checkWellFormedBool p.1 &&
  checkPosetBool p.1 &&
  checkTotalNegBool p.1 &&
  checkUnitMulBool p.1 &&
  checkCondSBool p.1 (stabilizedPrimeFilters p.1 p.2)

/-- Complete decision procedure for general Definition-3.5 partial residuated Boolean algebras
(`IsPartialRBA`), combining `checkWeakUnitMulBool` with `decideUnitalPartialRBAWithFuel` on
`unitCompleteEncoded`. -/
@[expose]
def decidePartialRBAWithFuel (p : EncodedPartialRBA × ℕ) : Bool :=
  checkWellFormedBool p.1 &&
  checkWeakUnitMulBool p.1 &&
  decideUnitalPartialRBAWithFuel (unitCompleteEncoded p.1, p.2)

/-! ### Soundness and completeness of filter elimination -/

theorem exists_lt_two_pow_lowBits_eq :
    ∀ (w : List Bool), ∃ r < 2 ^ w.length, Cslib.BitString.lowBits w.length r = w
  | [] => ⟨0, by simp, by simp [Cslib.BitString.lowBits]⟩
  | b :: rest => by
    obtain ⟨r', hr', hlow⟩ := exists_lt_two_pow_lowBits_eq rest
    refine ⟨2 * r' + b.toNat, ?_, ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    · rw [List.length_cons, Cslib.BitString.lowBits, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      have h0 : (2 * r' + b.toNat).testBit 0 = b := by
        cases b <;> simp [Nat.add_comm]
      have hdiv : (2 * r' + b.toNat) / 2 = r' := by
        cases b
        · simp
        · simp; omega
      have hsucc : ((2 * r' + b.toNat).testBit ∘ Nat.succ) = r'.testBit := by
        funext x
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.testBit_succ, hdiv]
      rw [h0, hsucc]
      exact congrArg (b :: ·) hlow

private lemma filter_iterate_fixed {α : Type*} (step : List α → α → Bool) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n →
      (fun cur => cur.filter (step cur)) ((fun cur => cur.filter (step cur))^[n] l) =
        (fun cur => cur.filter (step cur))^[n] l := by
  let f : List α → List α := fun cur => cur.filter (step cur)
  have hfix : ∀ (k : ℕ) (s : List α), f s = s → f^[k] s = s := by
    intro k s hs
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hs]
  intro n
  induction n with
  | zero =>
    intro l hl
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst hnil; rfl
  | succ n ih =>
    intro l hl
    have hlen : (f l).length ≤ l.length := List.length_filter_le _ _
    by_cases heq : (f l).length = l.length
    · have hfl : f l = l := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp heq)
      have hiter : f^[n + 1] l = l := hfix (n + 1) l hfl
      change f (f^[n + 1] l) = f^[n + 1] l
      rw [hiter, hfl]
    · change f (f^[n + 1] l) = f^[n + 1] l
      rw [Function.iterate_succ_apply]
      exact ih (f l) (by omega)

private noncomputable def wordOfPartialPrimeFilter {x : EncodedPartialRBA}
    {hwf : checkWellFormedBool x = true} (F : PartialPrimeFilter (x.toPartialRBA hwf)) :
    List Bool :=
  List.ofFn fun i : Fin x.card => @decide (i ∈ F) (Classical.propDecidable _)

private def partialPrimeFilterOfWord {x : EncodedPartialRBA}
    (hwf : checkWellFormedBool x = true) (F : List Bool)
    (hF : isPartialPrimeFilterBool x F = true) :
    PartialPrimeFilter (x.toPartialRBA hwf) where
  carrier := {i : Fin x.card | F.getD i.1 false = true}
  top_mem := by
    simp only [isPartialPrimeFilterBool, Bool.and_eq_true] at hF
    rcases hF with ⟨⟨⟨⟨⟨_, htop⟩, _⟩, _⟩, _⟩, _⟩
    exact htop
  bot_notMem := by
    simp only [isPartialPrimeFilterBool, Bool.and_eq_true, Bool.not_eq_true'] at hF
    rcases hF with ⟨⟨⟨⟨⟨_, _⟩, hbot⟩, _⟩, _⟩, _⟩
    change ¬ (F.getD x.botIdx false = true)
    rw [hbot]; decide
  mem_of_le {a b} hab ha := by
    simp only [isPartialPrimeFilterBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at hF
    rcases hF with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hle⟩, _⟩, _⟩
    rcases hle a.1 a.2 b.1 b.2 with hfalse | hok
    · exfalso
      have hf0 := hfalse hab
      change F.getD a.1 false = true at ha
      rw [ha] at hf0; cases hf0
    · exact hok
  inf_mem {a b c} ha hb hc := by
    have hf := wf_facts hwf
    have hinf_lt : ∀ d, binOpLookup x.card x.infTable a.1 b.1 = some d → d < x.card :=
      fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd
    have hc' := (toOptFin_eq_some_iff hinf_lt c).mp hc
    simp only [isPartialPrimeFilterBool, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hF
    rcases hF with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hinf⟩, _⟩
    have hi := hinf a.1 a.2 b.1 b.2
    rw [hc'] at hi
    simp only [Option.elim_some, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_imp] at hi
    rcases hi with hfalse | hok
    · exfalso
      change F.getD a.1 false = true at ha
      change F.getD b.1 false = true at hb
      have hf0 := hfalse ha
      rw [hb] at hf0; cases hf0
    · exact hok
  sup_mem {a b c} hc hcF := by
    have hf := wf_facts hwf
    have hsup_lt : ∀ d, binOpLookup x.card x.supTable a.1 b.1 = some d → d < x.card :=
      fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.1 hd
    have hc' := (toOptFin_eq_some_iff hsup_lt c).mp hc
    simp only [isPartialPrimeFilterBool, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hF
    rcases hF with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hsup⟩
    have hs := hsup a.1 a.2 b.1 b.2
    rw [hc'] at hs
    simp only [Option.elim_some, Bool.or_eq_true, Bool.not_eq_true'] at hs
    rcases hs with (hfalse | haF) | hbF
    · exfalso; change F.getD c.1 false = true at hcF; rw [hfalse] at hcF; cases hcF
    · exact Or.inl haF
    · exact Or.inr hbF

private lemma wordOfPartialPrimeFilter_spec {x : EncodedPartialRBA}
    (hwf : checkWellFormedBool x = true) (F : PartialPrimeFilter (x.toPartialRBA hwf)) :
    (wordOfPartialPrimeFilter F).length = x.card ∧
    (∀ i : Fin x.card, (wordOfPartialPrimeFilter F).getD i.1 false = true ↔ i ∈ F) ∧
    isPartialPrimeFilterBool x (wordOfPartialPrimeFilter F) = true := by
  classical
  have hf := wf_facts hwf
  have hlen : (wordOfPartialPrimeFilter F).length = x.card := by simp [wordOfPartialPrimeFilter]
  have hmem : ∀ i : Fin x.card, (wordOfPartialPrimeFilter F).getD i.1 false = true ↔ i ∈ F :=
    fun i => by simp [wordOfPartialPrimeFilter, List.getD_eq_getElem?_getD, i.2]
  refine ⟨hlen, hmem, ?_⟩
  simp only [isPartialPrimeFilterBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨hlen, (hmem (x.toPartialRBA hwf).top).mpr F.top_mem⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true]
    exact fun hbot => F.bot_notMem ((hmem (x.toPartialRBA hwf).bot).mp hbot)
  · intro a ha b hb
    cases hle : leLookup x.card x.leTable a b with
    | false => rfl
    | true =>
      cases haF : (wordOfPartialPrimeFilter F).getD a false with
      | false => rfl
      | true =>
        rw [(hmem ⟨b, hb⟩).mpr (F.mem_of_le (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hle
          ((hmem ⟨a, ha⟩).mp haF))]
        rfl
  · intro a ha b hb
    cases hget : binOpLookup x.card x.infTable a b with
    | none => rfl
    | some c =>
      have hc_lt : c < x.card := tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hget
      simp only [Option.elim_some]
      cases haF : (wordOfPartialPrimeFilter F).getD a false with
      | false => rfl
      | true =>
        cases hbF : (wordOfPartialPrimeFilter F).getD b false with
        | false => rfl
        | true =>
          rw [(hmem ⟨c, hc_lt⟩).mpr (F.inf_mem ((hmem ⟨a, ha⟩).mp haF) ((hmem ⟨b, hb⟩).mp hbF)
            ((toOptFin_eq_some_iff
              (fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd)
              ⟨c, hc_lt⟩).mpr hget))]
          rfl
  · intro a ha b hb
    cases hget : binOpLookup x.card x.supTable a b with
    | none => rfl
    | some c =>
      have hc_lt : c < x.card := tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.1 hget
      simp only [Option.elim_some]
      cases hcF : (wordOfPartialPrimeFilter F).getD c false with
      | false => rfl
      | true =>
        rcases F.sup_mem (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc_lt⟩)
          ((toOptFin_eq_some_iff
            (fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.1 hd)
            ⟨c, hc_lt⟩).mpr hget)
          ((hmem ⟨c, hc_lt⟩).mp hcF) with haF | hbF
        · rw [(hmem ⟨a, ha⟩).mpr haF]; rfl
        · rw [(hmem ⟨b, hb⟩).mpr hbF]; simp

private lemma relPartialBool_iff {x : EncodedPartialRBA} (hwf : checkWellFormedBool x = true)
    {F G H : List Bool} (hF : isPartialPrimeFilterBool x F = true)
    (hG : isPartialPrimeFilterBool x G = true) (hH : isPartialPrimeFilterBool x H = true) :
    relPartialBool x F G H = true ↔
      relOfPartialRBA (x.toPartialRBA hwf)
        (partialPrimeFilterOfWord hwf F hF)
        (partialPrimeFilterOfWord hwf G hG)
        (partialPrimeFilterOfWord hwf H hH) := by
  have hf := wf_facts hwf
  have hmul_lt : ∀ (a b : Fin x.card) c,
      binOpLookup x.card x.mulTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.1 hc
  have hldiv_lt : ∀ (a b : Fin x.card) c,
      binOpLookup x.card x.ldivTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.2.2.1 hc
  have hrdiv_lt : ∀ (a b : Fin x.card) c,
      binOpLookup x.card x.rdivTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.1 hc
  constructor
  · intro hrel
    simp only [relPartialBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrel
    rcases hrel with ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c hc ha hb
      have hm := h1 a.1 a.2 b.1 b.2
      rw [(toOptFin_eq_some_iff (hmul_lt a b) c).mp hc] at hm
      change F.getD a.1 false = true at ha; change G.getD b.1 false = true at hb
      rw [Option.elim_some, ha, hb] at hm
      exact hm
    · intro a b c hc ha hcG
      have hl := h2 a.1 a.2 b.1 b.2
      rw [(toOptFin_eq_some_iff (hldiv_lt a b) c).mp hc] at hl
      change F.getD a.1 false = true at ha; change G.getD c.1 false = true at hcG
      rw [Option.elim_some, ha, hcG] at hl
      exact hl
    · intro a b c hc hcF haG
      have hr := h3 a.1 a.2 b.1 b.2
      rw [(toOptFin_eq_some_iff (hrdiv_lt b a) c).mp hc] at hr
      change F.getD c.1 false = true at hcF; change G.getD a.1 false = true at haG
      rw [Option.elim_some, hcF, haG] at hr
      exact hr
  · rintro ⟨h1, h2, h3⟩
    simp only [relPartialBool, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb
      cases hget : binOpLookup x.card x.mulTable a b with
      | none => rfl
      | some c =>
        have hc_lt := hmul_lt ⟨a, ha⟩ ⟨b, hb⟩ c hget
        simp only [Option.elim_some]
        cases haF : F.getD a false with
        | false => rfl
        | true =>
          cases hbG : G.getD b false with
          | false => rfl
          | true =>
            have hcH := h1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
              ((toOptFin_eq_some_iff (hmul_lt ⟨a, ha⟩ ⟨b, hb⟩) ⟨c, hc_lt⟩).mpr hget) haF hbG
            change H.getD c false = true at hcH; rw [hcH]; rfl
    · intro a ha b hb
      cases hget : binOpLookup x.card x.ldivTable a b with
      | none => rfl
      | some c =>
        have hc_lt := hldiv_lt ⟨a, ha⟩ ⟨b, hb⟩ c hget
        simp only [Option.elim_some]
        cases haF : F.getD a false with
        | false => rfl
        | true =>
          cases hcG : G.getD c false with
          | false => rfl
          | true =>
            have hbH := h2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
              ((toOptFin_eq_some_iff (hldiv_lt ⟨a, ha⟩ ⟨b, hb⟩) ⟨c, hc_lt⟩).mpr hget) haF hcG
            change H.getD b false = true at hbH; rw [hbH]; rfl
    · intro a ha b hb
      cases hget : binOpLookup x.card x.rdivTable b a with
      | none => rfl
      | some c =>
        have hc_lt := hrdiv_lt ⟨b, hb⟩ ⟨a, ha⟩ c hget
        simp only [Option.elim_some]
        cases hcF : F.getD c false with
        | false => rfl
        | true =>
          cases haG : G.getD a false with
          | false => rfl
          | true =>
            have hbH := h3 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
              ((toOptFin_eq_some_iff (hrdiv_lt ⟨b, hb⟩ ⟨a, ha⟩) ⟨c, hc_lt⟩).mpr hget) hcF haG
            change H.getD b false = true at hbH; rw [hbH]; rfl

/-- Exact soundness and completeness of `decideUnitalPartialRBAWithFuel` whenever
`2 ^ x.card ≤ fuel`. -/
theorem decideUnitalPartialRBAWithFuel_eq_true_iff (x : EncodedPartialRBA) (fuel : ℕ)
    (hfuel : 2 ^ x.card ≤ fuel) :
    decideUnitalPartialRBAWithFuel (x, fuel) = true ↔
      ∃ hwf : checkWellFormedBool x = true,
        (x.toPartialRBA hwf).IsPartialRBA ∧ (x.toPartialRBA hwf).HasUnitMul := by
  constructor
  · intro hdec
    simp only [decideUnitalPartialRBAWithFuel, Bool.and_eq_true] at hdec
    rcases hdec with ⟨⟨⟨⟨hwf, hposet⟩, hnegB⟩, hunitB⟩, hS⟩
    have hf := wf_facts hwf
    let B := x.toPartialRBA hwf
    have hlat : B.toPartialBoundedLattice.IsPartialBoundedLattice :=
      (PartialBoundedLattice.isPartialBoundedLattice_iff_isCompatiblePoset _).mpr
        ((checkPosetBool_iff hwf).mp hposet)
    have hneg : B.HasTotalNeg := (checkTotalNegBool_iff hwf).mp hnegB
    have hunit : B.HasUnitMul := (checkUnitMulBool_iff hwf).mp hunitB
    refine ⟨hwf, ?_, hunit⟩
    rw [partialRBA_iff_exists_primeFilters B hneg hunit]
    refine ⟨hlat, ?_⟩
    let ℱ_list := stabilizedPrimeFilters x fuel
    have hfix : filterElimStep x ℱ_list = ℱ_list :=
      filter_iterate_fixed (keepFilterBool x) (initialPrimeFilters x fuel).length
        (initialPrimeFilters x fuel) le_rfl
    have hsub₀ : ∀ w ∈ ℱ_list, isPartialPrimeFilterBool x w = true := by
      have hiter_sub : ∀ t, ∀ w ∈ (filterElimStep x)^[t] (initialPrimeFilters x fuel),
          w ∈ initialPrimeFilters x fuel := by
        intro t
        induction t with
        | zero => exact fun _ hw => hw
        | succ t ih =>
          intro w hw
          rw [Function.iterate_succ_apply'] at hw
          exact ih w (List.mem_of_mem_filter hw)
      exact fun w hw => (List.mem_filter.mp (hiter_sub _ w hw)).2
    have hkeep : ∀ w ∈ ℱ_list, keepFilterBool x ℱ_list w = true := fun w hw => by
      rw [← hfix] at hw; exact (List.mem_filter.mp hw).2
    let ℱ : Set (PartialPrimeFilter B) :=
      {P | ∃ (w : List Bool) (hw : w ∈ ℱ_list),
        partialPrimeFilterOfWord hwf w (hsub₀ w hw) = P}
    let ℐ : Set (PartialPrimeFilter B) := {P ∈ ℱ | B.one ∈ P}
    refine ⟨ℱ, ℐ, fun _ h => h.1, fun _ h => h.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hnot
      simp only [checkCondSBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hS
      rcases hS a.1 a.2 b.1 b.2 with hle | ⟨w, hw, haW, hbW⟩
      · exact absurd hle hnot
      · refine ⟨partialPrimeFilterOfWord hwf w (hsub₀ w hw), ⟨w, hw, rfl⟩, haW, ?_⟩
        change ¬ (w.getD b.1 false = true); rw [hbW]; decide
    · rintro H ⟨wH, hwH, rfl⟩ a b c hc hcH
      have hmul_lt : ∀ d, binOpLookup x.card x.mulTable a.1 b.1 = some d → d < x.card :=
        fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.1 hd
      have hk := hkeep wH hwH
      simp only [keepFilterBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
      have hm := hk.1.1.1.1 a.1 a.2 b.1 b.2
      rw [(toOptFin_eq_some_iff hmul_lt c).mp hc] at hm
      change wH.getD c.1 false = true at hcH
      simp only [Option.elim_some, hcH, Bool.not_true, Bool.false_or, List.any_eq_true,
        Bool.and_eq_true] at hm
      rcases hm with ⟨wF, hwF, wG, hwG, ⟨haF, hbG⟩, hrel⟩
      exact ⟨partialPrimeFilterOfWord hwf wF (hsub₀ wF hwF), ⟨wF, hwF, rfl⟩,
        partialPrimeFilterOfWord hwf wG (hsub₀ wG hwG), ⟨wG, hwG, rfl⟩, haF, hbG,
        (relPartialBool_iff hwf (hsub₀ wF hwF) (hsub₀ wG hwG) (hsub₀ wH hwH)).mp hrel⟩
    · rintro G ⟨wG, hwG, rfl⟩ a b c hc hcG
      have hldiv_lt : ∀ d, binOpLookup x.card x.ldivTable a.1 b.1 = some d → d < x.card :=
        fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.1 hd
      have hk := hkeep wG hwG
      simp only [keepFilterBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
      have hl := hk.1.1.1.2 a.1 a.2 b.1 b.2
      rw [(toOptFin_eq_some_iff hldiv_lt c).mp hc] at hl
      have hcG_false : wG.getD c.1 false = false := Bool.eq_false_iff.mpr hcG
      simp only [Option.elim_some, hcG_false, Bool.false_or, List.any_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at hl
      rcases hl with ⟨wF, hwF, wH, hwH, ⟨haF, hbH⟩, hrel⟩
      refine ⟨partialPrimeFilterOfWord hwf wF (hsub₀ wF hwF), ⟨wF, hwF, rfl⟩,
        partialPrimeFilterOfWord hwf wH (hsub₀ wH hwH), ⟨wH, hwH, rfl⟩, haF, ?_,
        (relPartialBool_iff hwf (hsub₀ wF hwF) (hsub₀ wG hwG) (hsub₀ wH hwH)).mp hrel⟩
      change ¬ (wH.getD b.1 false = true); rw [hbH]; decide
    · rintro F ⟨wF, hwF, rfl⟩ a b c hc hcF
      have hrdiv_lt : ∀ d, binOpLookup x.card x.rdivTable b.1 a.1 = some d → d < x.card :=
        fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.1 hd
      have hk := hkeep wF hwF
      simp only [keepFilterBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
      have hr := hk.1.1.2 a.1 a.2 b.1 b.2
      rw [(toOptFin_eq_some_iff hrdiv_lt c).mp hc] at hr
      have hcF_false : wF.getD c.1 false = false := Bool.eq_false_iff.mpr hcF
      simp only [Option.elim_some, hcF_false, Bool.false_or, List.any_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at hr
      rcases hr with ⟨wG, hwG, wH, hwH, ⟨haG, hbH⟩, hrel⟩
      refine ⟨partialPrimeFilterOfWord hwf wG (hsub₀ wG hwG), ⟨wG, hwG, rfl⟩,
        partialPrimeFilterOfWord hwf wH (hsub₀ wH hwH), ⟨wH, hwH, rfl⟩, haG, ?_,
        (relPartialBool_iff hwf (hsub₀ wF hwF) (hsub₀ wG hwG) (hsub₀ wH hwH)).mp hrel⟩
      change ¬ (wH.getD b.1 false = true); rw [hbH]; decide
    · rintro F ⟨wF, hwF, rfl⟩
      have hk := hkeep wF hwF
      simp only [keepFilterBool, Bool.and_eq_true, List.any_eq_true] at hk
      rcases hk.1.2 with ⟨wG₁, hwG₁, h1G₁, hrel₁⟩
      rcases hk.2 with ⟨wG₂, hwG₂, h1G₂, hrel₂⟩
      exact ⟨partialPrimeFilterOfWord hwf wG₁ (hsub₀ wG₁ hwG₁), ⟨⟨wG₁, hwG₁, rfl⟩, h1G₁⟩,
        partialPrimeFilterOfWord hwf wG₂ (hsub₀ wG₂ hwG₂), ⟨⟨wG₂, hwG₂, rfl⟩, h1G₂⟩,
        (relPartialBool_iff hwf (hsub₀ wF hwF) (hsub₀ wG₁ hwG₁) (hsub₀ wF hwF)).mp hrel₁,
        (relPartialBool_iff hwf (hsub₀ wG₂ hwG₂) (hsub₀ wF hwF) (hsub₀ wF hwF)).mp hrel₂⟩
  · rintro ⟨hwf, hB, hunit⟩
    let B := x.toPartialRBA hwf
    have hf := wf_facts hwf
    have hneg : B.HasTotalNeg := hB.2
    rw [partialRBA_iff_exists_primeFilters B hneg hunit] at hB
    rcases hB with ⟨hlat, ℱ, ℐ, hℐsub, hℐone, hS, hMul, hLDiv, hRDiv, hOne⟩
    have hposet : checkPosetBool x = true :=
      (checkPosetBool_iff hwf).mpr
        ((PartialBoundedLattice.isPartialBoundedLattice_iff_isCompatiblePoset _).mp hlat)
    have hnegB : checkTotalNegBool x = true := (checkTotalNegBool_iff hwf).mpr hneg
    have hunitB : checkUnitMulBool x = true := (checkUnitMulBool_iff hwf).mpr hunit
    simp only [decideUnitalPartialRBAWithFuel, hwf, hposet, hnegB, hunitB, Bool.true_and]
    have hmem₀ : ∀ P : PartialPrimeFilter B,
        wordOfPartialPrimeFilter P ∈ initialPrimeFilters x fuel := by
      intro P
      obtain ⟨hlen, _, hpf⟩ := wordOfPartialPrimeFilter_spec hwf P
      obtain ⟨r, hr, hlow⟩ := exists_lt_two_pow_lowBits_eq (wordOfPartialPrimeFilter P)
      rw [hlen] at hr hlow
      exact List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨r, List.mem_range.mpr (lt_of_lt_of_le hr hfuel), hlow⟩, hpf⟩
    have hrel_words : ∀ P Q R : PartialPrimeFilter B, relOfPartialRBA B P Q R →
        relPartialBool x (wordOfPartialPrimeFilter P) (wordOfPartialPrimeFilter Q)
          (wordOfPartialPrimeFilter R) = true := by
      intro P Q R hrel
      obtain ⟨_, hmemP, hpfP⟩ := wordOfPartialPrimeFilter_spec hwf P
      obtain ⟨_, hmemQ, hpfQ⟩ := wordOfPartialPrimeFilter_spec hwf Q
      obtain ⟨_, hmemR, hpfR⟩ := wordOfPartialPrimeFilter_spec hwf R
      have heqP : partialPrimeFilterOfWord hwf _ hpfP = P := PartialPrimeFilter.ext (Set.ext hmemP)
      have heqQ : partialPrimeFilterOfWord hwf _ hpfQ = Q := PartialPrimeFilter.ext (Set.ext hmemQ)
      have heqR : partialPrimeFilterOfWord hwf _ hpfR = R := PartialPrimeFilter.ext (Set.ext hmemR)
      apply (relPartialBool_iff hwf hpfP hpfQ hpfR).mpr
      rwa [heqP, heqQ, heqR]
    have hstep_inv : ∀ (L : List (List Bool)),
        (∀ P ∈ ℱ, wordOfPartialPrimeFilter P ∈ L) →
        ∀ P ∈ ℱ, keepFilterBool x L (wordOfPartialPrimeFilter P) = true := by
      intro L hL P hPℱ
      obtain ⟨_, hmemP, _⟩ := wordOfPartialPrimeFilter_spec hwf P
      simp only [keepFilterBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        List.any_eq_true]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro a ha b hb
        cases hget : binOpLookup x.card x.mulTable a b with
        | none => rfl
        | some c =>
          have hc_lt : c < x.card := tableEntriesValid_lt hf.2.2.2.2.2.1 hget
          simp only [Option.elim_some, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
          cases hcP : (wordOfPartialPrimeFilter P).getD c false with
          | false => exact Or.inl rfl
          | true =>
            obtain ⟨F, hFℱ, G, hGℱ, haF, hbG, hrel⟩ := hMul P hPℱ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
              ((toOptFin_eq_some_iff (fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.1 hd)
                ⟨c, hc_lt⟩).mpr hget) ((hmemP ⟨c, hc_lt⟩).mp hcP)
            exact Or.inr ⟨wordOfPartialPrimeFilter F, hL F hFℱ, wordOfPartialPrimeFilter G,
              hL G hGℱ, ⟨(wordOfPartialPrimeFilter_spec hwf F).2.1 ⟨a, ha⟩ |>.mpr haF,
                (wordOfPartialPrimeFilter_spec hwf G).2.1 ⟨b, hb⟩ |>.mpr hbG⟩,
              hrel_words F G P hrel⟩
      · intro a ha b hb
        cases hget : binOpLookup x.card x.ldivTable a b with
        | none => rfl
        | some c =>
          have hc_lt : c < x.card := tableEntriesValid_lt hf.2.2.2.2.2.2.2.1 hget
          simp only [Option.elim_some, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
          by_cases hcP : (wordOfPartialPrimeFilter P).getD c false = true
          · exact Or.inl hcP
          · have hcP' : ⟨c, hc_lt⟩ ∉ P := fun h => hcP ((hmemP ⟨c, hc_lt⟩).mpr h)
            obtain ⟨F, hFℱ, H, hHℱ, haF, hbH, hrel⟩ := hLDiv P hPℱ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
              ((toOptFin_eq_some_iff (fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.1 hd)
                ⟨c, hc_lt⟩).mpr hget) hcP'
            have hbH_false : (wordOfPartialPrimeFilter H).getD b false = false :=
              Bool.eq_false_iff.mpr fun h =>
                hbH ((wordOfPartialPrimeFilter_spec hwf H).2.1 ⟨b, hb⟩ |>.mp h)
            exact Or.inr ⟨wordOfPartialPrimeFilter F, hL F hFℱ, wordOfPartialPrimeFilter H,
              hL H hHℱ, ⟨(wordOfPartialPrimeFilter_spec hwf F).2.1 ⟨a, ha⟩ |>.mpr haF,
                by rw [hbH_false]; rfl⟩, hrel_words F P H hrel⟩
      · intro a ha b hb
        cases hget : binOpLookup x.card x.rdivTable b a with
        | none => rfl
        | some c =>
          have hc_lt : c < x.card := tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.1 hget
          simp only [Option.elim_some, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
          by_cases hcP : (wordOfPartialPrimeFilter P).getD c false = true
          · exact Or.inl hcP
          · have hcP' : ⟨c, hc_lt⟩ ∉ P := fun h => hcP ((hmemP ⟨c, hc_lt⟩).mpr h)
            obtain ⟨G, hGℱ, H, hHℱ, haG, hbH, hrel⟩ := hRDiv P hPℱ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
              ((toOptFin_eq_some_iff (fun _ hd => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.1 hd)
                ⟨c, hc_lt⟩).mpr hget) hcP'
            have hbH_false : (wordOfPartialPrimeFilter H).getD b false = false :=
              Bool.eq_false_iff.mpr fun h =>
                hbH ((wordOfPartialPrimeFilter_spec hwf H).2.1 ⟨b, hb⟩ |>.mp h)
            exact Or.inr ⟨wordOfPartialPrimeFilter G, hL G hGℱ, wordOfPartialPrimeFilter H,
              hL H hHℱ, ⟨(wordOfPartialPrimeFilter_spec hwf G).2.1 ⟨a, ha⟩ |>.mpr haG,
                by rw [hbH_false]; rfl⟩, hrel_words P G H hrel⟩
      · obtain ⟨G₁, hG₁ℐ, _, _, hrel₁, _⟩ := hOne P hPℱ
        exact ⟨wordOfPartialPrimeFilter G₁, hL G₁ (hℐsub hG₁ℐ),
          (wordOfPartialPrimeFilter_spec hwf G₁).2.1 B.one |>.mpr (hℐone G₁ hG₁ℐ),
          hrel_words P G₁ P hrel₁⟩
      · obtain ⟨_, _, G₂, hG₂ℐ, _, hrel₂⟩ := hOne P hPℱ
        exact ⟨wordOfPartialPrimeFilter G₂, hL G₂ (hℐsub hG₂ℐ),
          (wordOfPartialPrimeFilter_spec hwf G₂).2.1 B.one |>.mpr (hℐone G₂ hG₂ℐ),
          hrel_words G₂ P P hrel₂⟩
    have hiter_mem : ∀ t, ∀ P ∈ ℱ,
        wordOfPartialPrimeFilter P ∈ (filterElimStep x)^[t] (initialPrimeFilters x fuel) := by
      intro t
      induction t with
      | zero => exact fun P _ => hmem₀ P
      | succ t ih =>
        intro P hP
        rw [Function.iterate_succ_apply']
        exact List.mem_filter.mpr ⟨ih P hP, hstep_inv _ ih P hP⟩
    simp only [checkCondSBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true]
    intro a ha b hb
    by_cases hle : leLookup x.card x.leTable a b = true
    · exact Or.inl hle
    · obtain ⟨F, hFℱ, haF, hbF⟩ := hS ⟨a, ha⟩ ⟨b, hb⟩ hle
      have hbF_false : (wordOfPartialPrimeFilter F).getD b false = false :=
        Bool.eq_false_iff.mpr fun h =>
          hbF ((wordOfPartialPrimeFilter_spec hwf F).2.1 ⟨b, hb⟩ |>.mp h)
      exact Or.inr ⟨wordOfPartialPrimeFilter F, hiter_mem _ F hFℱ,
        (wordOfPartialPrimeFilter_spec hwf F).2.1 ⟨a, ha⟩ |>.mpr haF,
        by rw [hbF_false]; rfl⟩

/-- Exact soundness and completeness of `decidePartialRBAWithFuel` for general Definition-3.5
`IsPartialRBA` whenever `2 ^ x.card ≤ fuel`. -/
theorem decidePartialRBAWithFuel_eq_true_iff (x : EncodedPartialRBA) (fuel : ℕ)
    (hfuel : 2 ^ x.card ≤ fuel) :
    decidePartialRBAWithFuel (x, fuel) = true ↔
      ∃ hwf : checkWellFormedBool x = true, (x.toPartialRBA hwf).IsPartialRBA := by
  constructor
  · intro h
    simp only [decidePartialRBAWithFuel, Bool.and_eq_true] at h
    rcases h with ⟨⟨hwf, hweakB⟩, hunital⟩
    obtain ⟨hwf', heq⟩ := unitCompleteEncoded_spec hwf
    obtain ⟨hwf'', hB_comp, hunit_comp⟩ :=
      (decideUnitalPartialRBAWithFuel_eq_true_iff (unitCompleteEncoded x) fuel hfuel).mp hunital
    have hsub : hwf'' = hwf' := Subsingleton.elim _ _
    subst hsub
    rw [heq] at hB_comp hunit_comp
    exact ⟨hwf, (PartialRBA.isPartialRBA_iff_unitCompletion (x.toPartialRBA hwf)).mpr
      ⟨(checkWeakUnitMulBool_iff hwf).mp hweakB, hB_comp, hunit_comp⟩⟩
  · rintro ⟨hwf, hB⟩
    obtain ⟨hweak, hB_comp, hunit_comp⟩ :=
      (PartialRBA.isPartialRBA_iff_unitCompletion (x.toPartialRBA hwf)).mp hB
    obtain ⟨hwf', heq⟩ := unitCompleteEncoded_spec hwf
    have hunital : decideUnitalPartialRBAWithFuel (unitCompleteEncoded x, fuel) = true :=
      (decideUnitalPartialRBAWithFuel_eq_true_iff (unitCompleteEncoded x) fuel hfuel).mpr
        ⟨hwf', heq ▸ hB_comp, heq ▸ hunit_comp⟩
    simp [decidePartialRBAWithFuel, hwf, (checkWeakUnitMulBool_iff hwf).mpr hweak, hunital]

/-! ### Polynomial-time certificates and Lemma `partial-expB1` (`example.tex:511-514`) -/

private lemma length_encList_filter_le {α : Type*} (enc : α ↪ List Bool) (p : α → Bool)
    (l : List α) : (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp only [encList_cons, List.length_append, length_frame] <;> omega

/-- `decideUnitalPartialRBAWithFuel` is computable in polynomial time on
`encPair encPartialRBA encUnary`. -/
theorem computableInPolyTime_decideUnitalPartialRBAWithFuel :
    ComputableInPolyTime decideUnitalPartialRBAWithFuel
      (encPair encPartialRBA encUnary) encBool := by
  have hinit : ComputableInPolyTime
      (fun p : EncodedPartialRBA × ℕ => initialPrimeFilters p.1 p.2)
      (encPair encPartialRBA encUnary) (encList encBits) := by
    unfold initialPrimeFilters isPartialPrimeFilterBool
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : EncodedPartialRBA × List (List Bool) => filterElimStep q.1 q.2)
      (encPair encPartialRBA (encList encBits)) (encList encBits) := by
    unfold filterElimStep keepFilterBool relPartialBool
    fun_prop
  have hstab : ComputableInPolyTime
      (fun p : EncodedPartialRBA × ℕ => stabilizedPrimeFilters p.1 p.2)
      (encPair encPartialRBA encUnary) (encList encBits) := by
    unfold stabilizedPrimeFilters
    refine iterateWith (par := Prod.fst)
      (count := fun p : EncodedPartialRBA × ℕ => (initialPrimeFilters p.1 p.2).length)
      (init := fun p : EncodedPartialRBA × ℕ => initialPrimeFilters p.1 p.2)
      (step := filterElimStep)
      (fst encPartialRBA encUnary)
      ((length_list encBits).comp hinit)
      hinit hstep
      (bound := fun p => (encList encBits (initialPrimeFilters p.1 p.2)).length)
      hinit.polyBounded_length ?_
    intro p i _
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (length_encList_filter_le encBits _ _).trans (ih (by omega))
  have hcondS : ComputableInPolyTime
      (fun p : EncodedPartialRBA × ℕ => checkCondSBool p.1 (stabilizedPrimeFilters p.1 p.2))
      (encPair encPartialRBA encUnary) encBool := by
    have hS0 : ComputableInPolyTime
        (fun q : EncodedPartialRBA × List (List Bool) => checkCondSBool q.1 q.2)
        (encPair encPartialRBA (encList encBits)) encBool := by
      unfold checkCondSBool; fun_prop
    exact hS0.comp ((fst encPartialRBA encUnary).prod hstab)
  unfold decideUnitalPartialRBAWithFuel
  fun_prop

/-- `decidePartialRBAWithFuel` is computable in polynomial time on
`encPair encPartialRBA encUnary`. -/
theorem computableInPolyTime_decidePartialRBAWithFuel :
    ComputableInPolyTime decidePartialRBAWithFuel
      (encPair encPartialRBA encUnary) encBool := by
  have hunital := computableInPolyTime_decideUnitalPartialRBAWithFuel.comp
    ((computableInPolyTime_unitCompleteEncoded.comp (fst encPartialRBA encUnary)).prod
      (snd encPartialRBA encUnary))
  unfold decidePartialRBAWithFuel
  fun_prop

/-- Language of encoded finite unital partial residuated Boolean algebras
(`IsPartialRBA ∧ HasUnitMul`). -/
def UnitalPartialRBALang : Set EncodedPartialRBA :=
  {x | ∃ hwf : checkWellFormedBool x = true,
    (x.toPartialRBA hwf).IsPartialRBA ∧ (x.toPartialRBA hwf).HasUnitMul}

/-- Language of encoded finite Definition-3.5 partial residuated Boolean algebras
(`IsPartialRBA`). -/
def PartialRBALang : Set EncodedPartialRBA :=
  {x | ∃ hwf : checkWellFormedBool x = true, (x.toPartialRBA hwf).IsPartialRBA}

/-- Lemma 4.1 (`partial-expB1`, `example.tex:511-514`, explicit `2 ^ O(|B|) · poly(|enc(B)|)`
multi-tape Turing-machine bound): `UnitalPartialRBALang` is decided within time and space
`C * 2 ^ (D * x.card) * ((encPartialRBA x).length + 1) ^ D`. -/
theorem unitalPartialRBALang_exists_computableInO :
    ∃ (C D : ℕ),
      (∀ x, x ∈ UnitalPartialRBALang ↔ decideUnitalPartialRBAWithFuel (x, 2 ^ x.card) = true) ∧
      ComputableInO (fun x => decideUnitalPartialRBAWithFuel (x, 2 ^ x.card))
        encPartialRBA encBool
        (fun x => C * 2 ^ (D * x.card) * ((encPartialRBA x).length + 1) ^ D)
        (fun x => C * 2 ^ (D * x.card) * ((encPartialRBA x).length + 1) ^ D) := by
  have hcard : ComputableInPolyTime EncodedPartialRBA.card encPartialRBA encUnary := by fun_prop
  obtain ⟨C, D, hO⟩ :=
    computableInPolyTime_decideUnitalPartialRBAWithFuel.exists_computableInO_pad hcard
  exact ⟨C, D, fun x => (decideUnitalPartialRBAWithFuel_eq_true_iff x (2 ^ x.card) le_rfl).symm,
    hO⟩

/-- Lemma 4.1 (`partial-expB1`, `example.tex:511-514`): `UnitalPartialRBALang` belongs to linear
exponential time `Cslib.Complexity.E`. -/
theorem unitalPartialRBALang_mem_E :
    UnitalPartialRBALang ∈ Cslib.Complexity.E encPartialRBA := by
  have hcard : ComputableInPolyTime EncodedPartialRBA.card encPartialRBA encUnary := by fun_prop
  have hmem := setOf_mem_E_of_computableInPolyTime_pad_linear
    computableInPolyTime_decideUnitalPartialRBAWithFuel hcard (c := 1) fun x => by
      have hle : (encUnary x.card).length ≤ (encPartialRBA x).length :=
        encPartialRBA_card_length_le x
      simp only [encUnary_apply, List.length_replicate] at hle
      omega
  have heq : {x | decideUnitalPartialRBAWithFuel (x, 2 ^ x.card) = true} = UnitalPartialRBALang :=
    Set.ext fun x => decideUnitalPartialRBAWithFuel_eq_true_iff x (2 ^ x.card) le_rfl
  exact heq ▸ hmem

/-- Lemma 4.1 (`partial-expB1`, `example.tex:511-514`): `UnitalPartialRBALang` belongs to
`Cslib.Complexity.EXP`. -/
theorem unitalPartialRBALang_mem_EXP :
    UnitalPartialRBALang ∈ Cslib.Complexity.EXP encPartialRBA :=
  Cslib.Complexity.E_subset_EXP unitalPartialRBALang_mem_E

/-- Lemma 4.1 (`partial-expB1`, general Definition-3.5 form, explicit
`2 ^ O(|B|) · poly(|enc(B)|)` multi-tape Turing-machine bound). -/
theorem partialRBALang_exists_computableInO :
    ∃ (C D : ℕ),
      (∀ x, x ∈ PartialRBALang ↔ decidePartialRBAWithFuel (x, 2 ^ x.card) = true) ∧
      ComputableInO (fun x => decidePartialRBAWithFuel (x, 2 ^ x.card))
        encPartialRBA encBool
        (fun x => C * 2 ^ (D * x.card) * ((encPartialRBA x).length + 1) ^ D)
        (fun x => C * 2 ^ (D * x.card) * ((encPartialRBA x).length + 1) ^ D) := by
  have hcard : ComputableInPolyTime EncodedPartialRBA.card encPartialRBA encUnary := by fun_prop
  obtain ⟨C, D, hO⟩ :=
    computableInPolyTime_decidePartialRBAWithFuel.exists_computableInO_pad hcard
  exact ⟨C, D, fun x => (decidePartialRBAWithFuel_eq_true_iff x (2 ^ x.card) le_rfl).symm, hO⟩

/-- Lemma 4.1 (`partial-expB1`, general Definition-3.5 form): `PartialRBALang` belongs to
`Cslib.Complexity.E`. -/
theorem partialRBALang_mem_E :
    PartialRBALang ∈ Cslib.Complexity.E encPartialRBA := by
  have hcard : ComputableInPolyTime EncodedPartialRBA.card encPartialRBA encUnary := by fun_prop
  have hmem := setOf_mem_E_of_computableInPolyTime_pad_linear
    computableInPolyTime_decidePartialRBAWithFuel hcard (c := 1) fun x => by
      have hle : (encUnary x.card).length ≤ (encPartialRBA x).length :=
        encPartialRBA_card_length_le x
      simp only [encUnary_apply, List.length_replicate] at hle
      omega
  have heq : {x | decidePartialRBAWithFuel (x, 2 ^ x.card) = true} = PartialRBALang :=
    Set.ext fun x => decidePartialRBAWithFuel_eq_true_iff x (2 ^ x.card) le_rfl
  exact heq ▸ hmem

/-- Lemma 4.1 (`partial-expB1`, general Definition-3.5 form): `PartialRBALang` belongs to
`Cslib.Complexity.EXP`. -/
theorem partialRBALang_mem_EXP :
    PartialRBALang ∈ Cslib.Complexity.EXP encPartialRBA :=
  Cslib.Complexity.E_subset_EXP partialRBALang_mem_E

/-! ### Witness for Step 2 unit-multiplication note (`example.tex:526`) -/

/-- Encoding of the 2-element Definition-3.5 `PartialRBA` on `{0, 1}` (Boolean lattice `0 ≤ 1`
with `1 := 1`, `⊤ := 1`, `⊥ := 0`, total complement, and `mul := none` everywhere). -/
def mulNoneBoolEncoded : EncodedPartialRBA where
  card := 2
  mulTable := [none, none, none, none]
  ldivTable := [none, none, none, none]
  rdivTable := [none, none, none, none]
  supTable := [some 0, some 1, some 1, some 1]
  infTable := [some 0, some 0, some 0, some 1]
  negTable := [some 1, some 0]
  oneIdx := 1
  topIdx := 1
  botIdx := 0
  leTable := [true, true, false, true]

/-- Compiling witness for `README.md` `## Formalization Notes`: `mulNoneBoolEncoded` is a genuine
Definition-3.5 partial residuated Boolean algebra (`mulNoneBoolEncoded ∈ PartialRBALang`), yet
literal Step 2 (`checkUnitMulBool`, `example.tex:526`) evaluates to `false` on it because `1 ⊗ a`
is undefined prior to `unitCompletion`. -/
theorem not_literalStep2_on_mulNone_boolPartialRBA :
    mulNoneBoolEncoded ∈ PartialRBALang ∧ checkUnitMulBool mulNoneBoolEncoded = false := by
  refine ⟨?_, rfl⟩
  have hwf : checkWellFormedBool mulNoneBoolEncoded = true := by decide
  refine ⟨hwf, ⟨⟨Bool, inferInstance, ⟨?_⟩⟩, ?_⟩⟩
  · refine
      { toFun := fun i => i.1 == 1
        injective := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all
        map_one := rfl
        map_top := rfl
        map_bot := rfl
        map_mul := fun a b _ hc => by fin_cases a <;> fin_cases b <;> cases hc
        map_ldiv := fun a b _ hc => by fin_cases a <;> fin_cases b <;> cases hc
        map_rdiv := fun a b _ hc => by fin_cases a <;> fin_cases b <;> cases hc
        map_sup := fun a b c hc => by
          fin_cases a <;> fin_cases b <;> fin_cases c <;>
            first | rfl | (exfalso; revert hc; decide +revert)
        map_inf := fun a b c hc => by
          fin_cases a <;> fin_cases b <;> fin_cases c <;>
            first | rfl | (exfalso; revert hc; decide +revert)
        map_neg := fun a c hc => by
          fin_cases a <;> fin_cases c <;>
            first | rfl | (exfalso; revert hc; decide +revert)
        map_le_iff := fun a b => by
          change (a.1 == 1) ≤ (b.1 == 1) ↔ leLookup 2 mulNoneBoolEncoded.leTable a.1 b.1 = true
          fin_cases a <;> fin_cases b <;> decide }
  · intro a
    fin_cases a
    · exact ⟨⟨1, by decide⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨0, by decide⟩, rfl, rfl, rfl⟩

end Papers.arxiv_2501_00493

end
