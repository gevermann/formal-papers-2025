module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.CloitreDensity
public import PaperLib.Computability.AutomaticSequence.SynchronizedSequence

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: General Paperfolding Sequences and Boundary Analysis

This module formalizes Section 7 of Jeffrey Shallit, *Cloitre's Self-Generating
Sequence* (`arXiv:2501.00784v1`), under standard Lean axioms:

1. **Universal `5`-state multi-track DFAO (`genQDFAO`)**:
   the least-significant-digit-first `DFAO` over `Bool × Fin 2` computing the `i`-th entry
   (`1 ≤ i ≤ (paperfoldingWord f).length`) of any finite paperfolding word `paperfoldingWord f`
   (and finite prefixes of `infPaperfolding f`) simultaneously over all `{-1, 1}` unfolding
   instruction words `f`.
2. **General paperfolding sequence hierarchy (`genD`, `genDPrime`, `genEPrime`, `genBSeq`,
   `genGSeq`, `genWSeq`)**:
   extension of the Section 3 sequences to arbitrary unfolding sequences `f : ℕ → {-1, 1}`,
   finite-run alternation `hasFiniteRuns_genDPrime`, `{1, 2}`-run-length closure
   `genBSeq_eq_one_or_two`, and specialization to `1^ω`.
3. **Section 7 boundary counterexamples and sharp repaired bounds**:
   explicit `{-1, 1}` witnesses `altFoldStep` (`f 0 ≠ f 1`, giving `3 * genGSeq f 1 - 2 = -2`)
   and `altFoldPair` (`f 0 ≠ f 1`, achieving sharpness `3 * genGSeq f 2 - 4 = -4`), together with
   the repaired sharp bounds `0 ≤ 3 * genGSeq f n - 2 * n ≤ 4` (for `f 0 = f 1`) and
   `-4 ≤ 3 * genGSeq f n - 2 * n ≤ 0` (for `f 0 ≠ f 1`), yielding `-4 ≤ 3 * genGSeq f n - 2 * n
   ≤ 4` and `lim_{n → ∞} genGSeq f n / n = 2 / 3` for every `f : ℕ → {-1, 1}`.
4. **General inverse sequence `genWSeq` vs OEIS A091960**:
   recurrences for `genWSeq` and explicit counterexamples `altFoldStep` (`f 0 ≠ f 1`) and
   `altFoldThird` (`f 0 = f 1`) showing that `genWSeq f` violates the OEIS A091960 even-index
   recurrence outside the constant `1^ω` regime.

## Main declarations

- `Papers.arxiv_2501_00784.genQDFAO`, `genQDFAO_def`, `genQDFAO_spec`,
  `genQDFAO_infPaperfolding`.
- `Papers.arxiv_2501_00784.genD`, `genDPrime`, `genEPrime`, `genBSeq`, `genGSeq`, `genWSeq`,
  `hasFiniteRuns_genDPrime`, `genBSeq_eq_one_or_two`, `genWSeq_const_one`,
  `genWSeq_two_mul_add_one`.
- `Papers.arxiv_2501_00784.altFoldStep`, `altFoldPair`, `altFoldThird`,
  `altFoldStep_discrepancy_one`, `altFoldPair_discrepancy_two`, `not_genGSeq_bounds_universal`,
  `genGSeq_bounds_of_eq`, `genGSeq_bounds_of_ne`, `genGSeq_bounds`, `genGSeq_tendsto`,
  `altFoldStep_wSeq_two_ne`, `altFoldThird_wSeq_four_ne`.

## Source correspondence

- Section 7 (`cloitre.tex`, lines 591–610): `genQDFAO`, `genQDFAO_spec`,
  `genQDFAO_infPaperfolding`, `genD`, `genDPrime`, `genEPrime`, `genBSeq`, `genGSeq`, `genWSeq`,
  `altFoldStep`, `altFoldPair`, `altFoldThird`, `genGSeq_bounds_of_eq`, `genGSeq_bounds_of_ne`,
  `genGSeq_bounds`, `genGSeq_tendsto`.

## Formalization Notes

- Section 7 (`cloitre.tex`, lines 607–610) asserts that all earlier results, including Theorem
  `\ref{thm1}` (`0 ≤ 3 g_n - 2 n ≤ 4`), hold for an arbitrary paperfolding sequence. When
  `f 0 ≠ f 1` (e.g. `altFoldStep`, `altFoldPair`), `genGSeq f 1 = 0` gives discrepancy `-2` and
  `genGSeq altFoldPair 2 = 0` achieves `-4`. The sharp uniform bounds are `-4 ≤ 3 * genGSeq f n -
  2 * n ≤ 4` (with `0 ≤ ... ≤ 4` when `f 0 = f 1` and `-4 ≤ ... ≤ 0` when `f 0 ≠ f 1`), still
  giving density `2 / 3`. Moreover, `genWSeq f` violates the OEIS A091960 recurrence both when
  `f 0 ≠ f 1` (`altFoldStep`) and when `f 0 = f 1` with `f 2 ≠ f 1` (`altFoldThird`).
-/

public section

namespace Papers.arxiv_2501_00784

private lemma nat_cases_mod_three_gen (n : ℕ) :
    n = 0 ∨ n = 1 ∨ ∃ k : ℕ, n = 3 * k + 2 ∨ n = 3 * k + 3 ∨ n = 3 * k + 4 := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact Or.inl (Nat.lt_one_iff.mp hn0)
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨(n - 2) / 3, ?_⟩)
    have hmod : (n - 2) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

private lemma nat_cases_pos_mod_three (n : ℕ) :
    n = 0 ∨ ∃ k : ℕ, n = 3 * k + 1 ∨ n = 3 * k + 2 ∨ n = 3 * k + 3 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl rfl
  · refine Or.inr ⟨(n - 1) / 3, ?_⟩
    have hmod : (n - 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

/-! ### 1. Universal Multi-Track Automaton for Finite Paperfolding Words -/

/-- Universal `5`-state multi-track least-significant-digit-first `DFAO` over `Bool × Fin 2`
computing `paperfoldingWord f` simultaneously over all `{-1, 1}` unfolding instruction words
`f`. State `0` loops on bit `0` and branches on bit `1` according to the unfolding instruction;
states `1, 2` inspect the next bit to select `3` (`+1` sink) or `4` (`-1` sink). -/
def genQDFAO : TauCeti.DFAO (Bool × Fin 2) (Fin 5) ℤ where
  step s p :=
    match s with
    | 0 => if p.2 = 0 then 0 else if p.1 then 1 else 2
    | 1 => if p.2 = 0 then 3 else 4
    | 2 => if p.2 = 0 then 4 else 3
    | 3 => 3
    | 4 => 4
  start := 0
  output s :=
    match s with
    | 0 => 0
    | 1 => 1
    | 2 => -1
    | 3 => 1
    | 4 => -1

/-- Definitional unfolding of `genQDFAO`. -/
theorem genQDFAO_def :
    genQDFAO =
      { step := fun s p ↦
          match s with
          | 0 => if p.2 = 0 then 0 else if p.1 then 1 else 2
          | 1 => if p.2 = 0 then 3 else 4
          | 2 => if p.2 = 0 then 4 else 3
          | 3 => 3
          | 4 => 4
        start := 0
        output := fun s ↦
          match s with
          | 0 => 0
          | 1 => 1
          | 2 => -1
          | 3 => 1
          | 4 => -1 } := (rfl)

private lemma genQDFAO_evalFrom_three (w : List (Bool × Fin 2)) :
    genQDFAO.evalFrom 3 w = 3 := by
  induction w with
  | nil => exact TauCeti.DFAO.evalFrom_nil genQDFAO 3
  | cons p w ih =>
    rw [TauCeti.DFAO.evalFrom_cons]
    exact ih

private lemma genQDFAO_evalFrom_four (w : List (Bool × Fin 2)) :
    genQDFAO.evalFrom 4 w = 4 := by
  induction w with
  | nil => exact TauCeti.DFAO.evalFrom_nil genQDFAO 4
  | cons p w ih =>
    rw [TauCeti.DFAO.evalFrom_cons]
    exact ih

private lemma genQDFAO_evalFrom_branch {a : ℤ} (ha : a = 1 ∨ a = -1) (f : List ℤ)
    {m : ℕ} (hm : m < 2 ^ f.length) :
    genQDFAO.output
      (genQDFAO.evalFrom (if decide (a = 1) then 1 else 2)
        ((f.map fun x ↦ decide (x = 1)).zip (Computability.paddedDigits 2 m f.length))) =
      if m % 2 = 0 then a else -a := by
  cases f with
  | nil =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    rw [List.length_nil, List.map_nil, List.zip_nil_left, TauCeti.DFAO.evalFrom_nil]
    rcases ha with rfl | rfl <;> simp [genQDFAO]
  | cons b f' =>
    have hm_dig : (Nat.digits 2 m).length ≤ f'.length + 1 :=
      (Nat.digits_length_le_iff (by decide) m).mpr (by simpa using hm)
    have hm_eq : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    have hm_pad : Computability.paddedDigits 2 m (f'.length + 1) =
        Fin.ofNat 2 (m % 2) :: Computability.paddedDigits 2 (m / 2) f'.length := by
      simpa [hm_eq] using Computability.paddedDigits_mul_add (k := 2) (m := m / 2) (r := m % 2)
        (len := f'.length) (by decide) (Nat.mod_lt m (by decide)) (by simpa [hm_eq] using hm_dig)
    rw [List.length_cons, hm_pad, List.map_cons, List.zip_cons_cons, TauCeti.DFAO.evalFrom_cons]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> rcases ha with rfl | rfl
    · have hbr : (if decide ((1 : ℤ) = 1) then (1 : Fin 5) else 2) = 1 := by decide
      have hstep : genQDFAO.step 1 (decide (b = 1), Fin.ofNat 2 (m % 2)) = 3 := by
        simp [genQDFAO, hmod]
      rw [hbr, hstep, genQDFAO_evalFrom_three]
      simp [genQDFAO, hmod]
    · have hbr : (if decide ((-1 : ℤ) = 1) then (1 : Fin 5) else 2) = 2 := by decide
      have hstep : genQDFAO.step 2 (decide (b = 1), Fin.ofNat 2 (m % 2)) = 4 := by
        simp [genQDFAO, hmod]
      rw [hbr, hstep, genQDFAO_evalFrom_four]
      simp [genQDFAO, hmod]
    · have hbr : (if decide ((1 : ℤ) = 1) then (1 : Fin 5) else 2) = 1 := by decide
      have hstep : genQDFAO.step 1 (decide (b = 1), Fin.ofNat 2 (m % 2)) = 4 := by
        simp [genQDFAO, hmod]
      rw [hbr, hstep, genQDFAO_evalFrom_four]
      simp [genQDFAO, hmod]
    · have hbr : (if decide ((-1 : ℤ) = 1) then (1 : Fin 5) else 2) = 2 := by decide
      have hstep : genQDFAO.step 2 (decide (b = 1), Fin.ofNat 2 (m % 2)) = 3 := by
        simp [genQDFAO, hmod]
      rw [hbr, hstep, genQDFAO_evalFrom_three]
      simp [genQDFAO, hmod]

private lemma factorization_two_and_ordCompl_two_mul {m : ℕ} (hm : m ≠ 0) :
    (2 * m).factorization 2 = m.factorization 2 + 1 ∧ ordCompl[2] (2 * m) = ordCompl[2] m := by
  have hu_odd : Odd (ordCompl[2] m) :=
    Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two hm; omega)
  have hu0 : (ordCompl[2] m) ≠ 0 := hu_odd.pos.ne'
  have hnot2 : ¬ 2 ∣ ordCompl[2] m := by have := Nat.odd_iff.mp hu_odd; omega
  have heq : 2 ^ (m.factorization 2 + 1) * ordCompl[2] m = 2 * m := by
    rw [pow_succ', mul_assoc, Nat.ordProj_mul_ordCompl_eq_self m 2]
  have hv : (2 * m).factorization 2 = m.factorization 2 + 1 := by
    rw [← heq, Nat.factorization_mul (by positivity) hu0, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  refine ⟨hv, ?_⟩
  rw [hv, ← heq, Nat.mul_div_cancel_left (ordCompl[2] m) (Nat.two_pow_pos _)]

private lemma factorization_two_and_ordCompl_odd (m : ℕ) :
    (2 * m + 1).factorization 2 = 0 ∧ ordCompl[2] (2 * m + 1) = 2 * m + 1 := by
  have hnot2 : ¬ 2 ∣ (2 * m + 1) := by omega
  have hv : (2 * m + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
  refine ⟨hv, ?_⟩
  rw [hv, pow_zero, Nat.div_one]

/-- **Universal `5`-state paperfolding automaton specification**: for any finite `{-1, 1}` unfolding
word `f : List ℤ` and any position `1 ≤ i ≤ (paperfoldingWord f).length`, `genQDFAO` evaluated on
the zipped unfolding bits and zero-padded least-significant-digit-first binary expansion of `i`
outputs `(paperfoldingWord f)[i - 1]`. -/
theorem genQDFAO_spec {f : List ℤ} (hf : ∀ x ∈ f, x = 1 ∨ x = -1) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ (paperfoldingWord f).length) :
    genQDFAO.output
      (genQDFAO.eval
        ((f.map fun x ↦ decide (x = 1)).zip (Computability.paddedDigits 2 i f.length))) =
      (paperfoldingWord f)[i - 1]'(by omega) := by
  induction f generalizing i with
  | nil =>
    simp at hi2
    omega
  | cons a f ih =>
    have ha : a = 1 ∨ a = -1 := hf a (by simp)
    have hf' : ∀ x ∈ f, x = 1 ∨ x = -1 := fun x hx ↦ hf x (by simp [hx])
    have hi_lt : i < 2 ^ (f.length + 1) := by
      have hlen : (paperfoldingWord (a :: f)).length = 2 ^ (f.length + 1) - 1 := by
        simp [length_paperfoldingWord]
      omega
    have hi_dig : (Nat.digits 2 i).length ≤ f.length + 1 :=
      (Nat.digits_length_le_iff (by decide) i).mpr hi_lt
    have hi_eq : 2 * (i / 2) + i % 2 = i := Nat.div_add_mod i 2
    have hi_pad : Computability.paddedDigits 2 i (f.length + 1) =
        Fin.ofNat 2 (i % 2) :: Computability.paddedDigits 2 (i / 2) f.length := by
      simpa [hi_eq] using Computability.paddedDigits_mul_add (k := 2) (m := i / 2) (r := i % 2)
        (len := f.length) (by decide) (Nat.mod_lt i (by decide)) (by simpa [hi_eq] using hi_dig)
    rw [List.length_cons, hi_pad, List.map_cons, List.zip_cons_cons, TauCeti.DFAO.eval_cons]
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · have hm1 : 1 ≤ i / 2 := by omega
      have hpow_pos : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
      have hm2 : i / 2 ≤ (paperfoldingWord f).length := by
        rw [length_paperfoldingWord]
        rw [pow_succ'] at hi_lt
        omega
      have hi_2m : i = 2 * (i / 2) := by omega
      have hstep0 : genQDFAO.step genQDFAO.start (decide (a = 1), Fin.ofNat 2 (i % 2)) =
          genQDFAO.start := by
        simp [genQDFAO, hmod]
      rw [hstep0, ← TauCeti.DFAO.eval_eq_evalFrom]
      rw [ih hf' hm1 hm2, paperfoldingWord_getElem hm1 hm2, paperfoldingWord_getElem hi1 hi2]
      obtain ⟨hv, hord⟩ := factorization_two_and_ordCompl_two_mul (by omega : i / 2 ≠ 0)
      have hv_rw : i.factorization 2 = (i / 2).factorization 2 + 1 := by
        conv_lhs => rw [hi_2m]
        exact hv
      have hord_rw : ordCompl[2] i = ordCompl[2] (i / 2) := by
        conv_lhs => rw [hi_2m]
        exact hord
      simp only [hord_rw]
      split_ifs <;> simp [hv_rw]
    · have hi_2m1 : i = 2 * (i / 2) + 1 := by omega
      have hm_lt : i / 2 < 2 ^ f.length := by
        rw [pow_succ'] at hi_lt
        omega
      have hstep0 : genQDFAO.step genQDFAO.start (decide (a = 1), Fin.ofNat 2 (i % 2)) =
          if decide (a = 1) then 1 else 2 := by
        simp [genQDFAO, hmod]
      rw [hstep0, genQDFAO_evalFrom_branch ha f hm_lt, paperfoldingWord_getElem hi1 hi2]
      obtain ⟨hv, hord⟩ := factorization_two_and_ordCompl_odd (i / 2)
      have hv_rw : i.factorization 2 = 0 := by rw [hi_2m1]; exact hv
      have hord_rw : (ordCompl[2] i - 1) / 2 = i / 2 := by
        rw [hi_2m1, hord]
        omega
      simp only [hord_rw]
      split_ifs <;> simp [hv_rw]

/-- **Universal automaton evaluation for infinite paperfolding sequences**: for every
`f : ℕ → {-1, 1}` and `1 ≤ i < 2 ^ k`, `genQDFAO` computes `infPaperfolding f i` from the
length-`k` prefix of unfolding instructions and the length-`k` padded binary digits of `i`. -/
theorem genQDFAO_infPaperfolding {f : ℕ → ℤ} (hf : ∀ j, f j = 1 ∨ f j = -1)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k) :
    genQDFAO.output
      (genQDFAO.eval
        ((List.ofFn fun j : Fin k ↦ decide (f j = 1)).zip
          (Computability.paddedDigits 2 i k))) =
      infPaperfolding f i := by
  let fWord : List ℤ := List.ofFn fun j : Fin k ↦ f j
  have hfWord : ∀ x ∈ fWord, x = 1 ∨ x = -1 := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact hf j
  have hlen_f : fWord.length = k := List.length_ofFn
  have hlen_p : i ≤ (paperfoldingWord fWord).length := by
    rw [length_paperfoldingWord, hlen_f]
    omega
  have hmap : fWord.map (fun x ↦ decide (x = 1)) = List.ofFn fun j : Fin k ↦ decide (f j = 1) := by
    simp [fWord]; rfl
  rw [← hmap, ← hlen_f, genQDFAO_spec hfWord hi1 hlen_p]
  refine paperfoldingWord_getElem_eq_infPaperfolding f (fun j hj ↦ ?_) hi1 hlen_p
  simp [fWord]

/-! ### 2. General Paperfolding Sequences `genD`, `genDPrime`, `genEPrime`, `genBSeq`, `genGSeq` -/

/-- First-difference sequence `genD f` of `genQ f` (`genD f 0 = 0`, `genD f 1 = 1`, and
`genD f n = genQ f n - genQ f (n - 1)` for `n ≥ 2`). -/
def genD (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else (genQ f n : ℤ) - (genQ f (n - 1) : ℤ)

/-- Definitional unfolding of `genD`. -/
theorem genD_def (f : ℕ → ℤ) (n : ℕ) :
    genD f n = if n = 0 then 0 else if n = 1 then 1 else (genQ f n : ℤ) - (genQ f (n - 1) : ℤ) :=
  (rfl)

/-- At index `0`, `genD f 0 = 0`. -/
@[simp, grind =]
theorem genD_zero (f : ℕ → ℤ) : genD f 0 = 0 := (rfl)

/-- At index `1`, `genD f 1 = 1`. -/
@[simp, grind =]
theorem genD_one (f : ℕ → ℤ) : genD f 1 = 1 := (rfl)

/-- For `n ≥ 2`, `genD f n = (genQ f n : ℤ) - (genQ f (n - 1) : ℤ)`. -/
theorem genD_eq_sub (f : ℕ → ℤ) {n : ℕ} (hn : 2 ≤ n) :
    genD f n = (genQ f n : ℤ) - (genQ f (n - 1) : ℤ) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [genD_def, h0, h1]

/-- Absolute value sequence `genDPrime f n = |genD f n|`. -/
def genDPrime (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  (genD f n).natAbs

/-- Definitional unfolding of `genDPrime`. -/
theorem genDPrime_def (f : ℕ → ℤ) (n : ℕ) : genDPrime f n = (genD f n).natAbs := (rfl)

/-- At index `0`, `genDPrime f 0 = 0`. -/
@[simp, grind =]
theorem genDPrime_zero (f : ℕ → ℤ) : genDPrime f 0 = 0 := (rfl)

/-- At index `1`, `genDPrime f 1 = 1`. -/
@[simp, grind =]
theorem genDPrime_one (f : ℕ → ℤ) : genDPrime f 1 = 1 := (rfl)

/-- The `n`-th run endpoint `genEPrime f n` of `genDPrime f` (with `genEPrime f 0 = 0`). -/
noncomputable def genEPrime (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.runEnd (genDPrime f) n

/-- Definitional unfolding of `genEPrime`. -/
theorem genEPrime_def (f : ℕ → ℤ) (n : ℕ) :
    genEPrime f n = InfiniteWord.runEnd (genDPrime f) n := (rfl)

/-- At index `0`, `genEPrime f 0 = 0`. -/
@[simp, grind =]
theorem genEPrime_zero (f : ℕ → ℤ) : genEPrime f 0 = 0 :=
  InfiniteWord.runEnd_zero (genDPrime f)

/-- The `n`-th run length `genBSeq f n` of `genDPrime f` (with `genBSeq f 0 = 0`). -/
noncomputable def genBSeq (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  InfiniteWord.runLength (genDPrime f) n

/-- Definitional unfolding of `genBSeq`. -/
theorem genBSeq_def (f : ℕ → ℤ) (n : ℕ) :
    genBSeq f n = InfiniteWord.runLength (genDPrime f) n := (rfl)

/-- At index `0`, `genBSeq f 0 = 0`. -/
@[simp, grind =]
theorem genBSeq_zero (f : ℕ → ℤ) : genBSeq f 0 = 0 :=
  InfiniteWord.runLength_zero (genDPrime f)

/-- For `n + 1`, `genBSeq f (n + 1) = genEPrime f (n + 1) - genEPrime f n`. -/
theorem genBSeq_succ (f : ℕ → ℤ) (n : ℕ) :
    genBSeq f (n + 1) = genEPrime f (n + 1) - genEPrime f n :=
  InfiniteWord.runLength_succ (genDPrime f) n

/-- The prefix count `genGSeq f n` of `1`'s appearing in `genBSeq f 1, ..., genBSeq f n`. -/
noncomputable def genGSeq (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).filter (fun i ↦ genBSeq f i = 1) |>.card

/-- Definitional unfolding of `genGSeq`. -/
theorem genGSeq_def (f : ℕ → ℤ) (n : ℕ) :
    genGSeq f n = ((Finset.Icc 1 n).filter (fun i ↦ genBSeq f i = 1)).card := (rfl)

/-- At index `0`, `genGSeq f 0 = 0`. -/
@[simp, grind =]
theorem genGSeq_zero (f : ℕ → ℤ) : genGSeq f 0 = 0 := by
  simp [genGSeq_def]

/-- Step recurrence for `genGSeq f (n + 1)`. -/
@[simp, grind =]
theorem genGSeq_succ (f : ℕ → ℤ) (n : ℕ) :
    genGSeq f (n + 1) = genGSeq f n + if genBSeq f (n + 1) = 1 then 1 else 0 := by
  classical
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ (Finset.Icc 1 n).filter (fun i ↦ genBSeq f i = 1) := by
    simp
  rw [genGSeq_def, genGSeq_def, hIcc]
  by_cases h1 : genBSeq f (n + 1) = 1
  · rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      Finset.card_insert_of_notMem hnotmem, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), add_zero]

/-- The inverse run-endpoint sequence `genWSeq f n = min {t ≥ 1 : genEPrime f t ≥ n}` (with
`genWSeq f 0 = 0`). -/
noncomputable def genWSeq (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else InfiniteWord.runIndex (genDPrime f) n

/-- Definitional unfolding of `genWSeq`. -/
theorem genWSeq_def (f : ℕ → ℤ) (n : ℕ) :
    genWSeq f n = if n = 0 then 0 else InfiniteWord.runIndex (genDPrime f) n := (rfl)

/-- At index `0`, `genWSeq f 0 = 0`. -/
@[simp, grind =]
theorem genWSeq_zero (f : ℕ → ℤ) : genWSeq f 0 = 0 := (rfl)

/-- For every `n ≥ 1`, `1 ≤ genWSeq f n`. -/
theorem genWSeq_pos (f : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ genWSeq f n := by
  have hn0 : n ≠ 0 := by omega
  rw [genWSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
  exact InfiniteWord.runIndex_pos (genDPrime f) n

/-- Specification `genWSeq f n = min {t ≥ 1 : genEPrime f t ≥ n}` for `n ≥ 1`. -/
theorem genWSeq_eq_sInf (f : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    genWSeq f n = sInf {t : ℕ | 1 ≤ t ∧ n ≤ genEPrime f t} := by
  have hn0 : n ≠ 0 := by omega
  simp only [genWSeq_def, hn0, ↓reduceIte, InfiniteWord.runIndex_def, genEPrime_def]

/-- Every value of `genDPrime f` is `0` or `1`. -/
theorem genDPrime_eq_zero_or_one (f : ℕ → ℤ) (n : ℕ) :
    genDPrime f n = 0 ∨ genDPrime f n = 1 := by
  rcases le_or_gt 2 n with hn | hn
  · rw [genDPrime_def, genD_eq_sub f hn]
    rcases genQ_eq_zero_or_one f n with h1 | h1 <;>
      rcases genQ_eq_zero_or_one f (n - 1) with h2 | h2 <;> simp [h1, h2]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn0 | rfl
    · rcases Nat.lt_one_iff.mp hn0 with rfl
      simp
    · simp

private lemma genDPrime_two_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) : genDPrime f 2 = 0 := by
  have h1 : ∀ g : ℕ → ℤ, genQ g 1 = if g 0 = 1 then 0 else 1 :=
    fun g ↦ genQ_four_mul_add_one g 0
  rw [genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 2),
    show (2 : ℕ) = 2 * 1 by rfl, show 2 * 1 - 1 = 1 by rfl,
    genQ_two_mul, h1, h1, h01]
  rcases hf 1 with h | h <;> simp [h]

private lemma genDPrime_two_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) : genDPrime f 2 = 1 := by
  have h1 : ∀ g : ℕ → ℤ, genQ g 1 = if g 0 = 1 then 0 else 1 :=
    fun g ↦ genQ_four_mul_add_one g 0
  rw [genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 2),
    show (2 : ℕ) = 2 * 1 by rfl, show 2 * 1 - 1 = 1 by rfl,
    genQ_two_mul, h1, h1]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1' | h1' <;> simp_all

private lemma genDPrime_four_mul_add_two {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k : ℕ) :
    genDPrime f (4 * k + 2) = if f 0 = f 1 then k % 2 else 1 - k % 2 := by
  rw [genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 4 * k + 2),
    show 4 * k + 2 - 1 = 4 * k + 1 by omega,
    show 4 * k + 2 = 2 * (2 * k + 1) by ring,
    genQ_two_mul, genQ_two_mul_add_one, genQ_four_mul_add_one]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [h0, h1, hk]

/-- Closed-form value of `genDPrime f (4 * k + 3)` for `f : ℕ → {-1, 1}`. -/
theorem genDPrime_four_mul_add_three {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k : ℕ) :
    genDPrime f (4 * k + 3) = if f 0 = f 1 then 1 - k % 2 else k % 2 := by
  rw [genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 4 * k + 3),
    show 4 * k + 3 - 1 = 2 * (2 * k + 1) by omega,
    genQ_two_mul, genQ_two_mul_add_one, genQ_four_mul_add_three]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [h0, h1, hk]

private lemma genDPrime_four_mul_add_succ {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    {k : ℕ} (hk : 1 ≤ k) : genDPrime f (4 * k) + genDPrime f (4 * k + 1) = 1 := by
  have h4k : genQ f (4 * k) = genQ (fun i ↦ f (i + 1)) (2 * k) := by
    rw [show 4 * k = 2 * (2 * k) by ring, genQ_two_mul]
  have hprev : genQ f (4 * k - 1) = if f 0 = -1 then 0 else 1 := by
    rw [show 4 * k - 1 = 4 * (k - 1) + 3 by omega, genQ_four_mul_add_three]
  have h4k1 : genQ f (4 * k + 1) = if f 0 = 1 then 0 else 1 := genQ_four_mul_add_one f k
  have h4k_pred : genQ f (4 * k + 1 - 1) = genQ (fun i ↦ f (i + 1)) (2 * k) := by
    rw [show 4 * k + 1 - 1 = 4 * k by omega, h4k]
  rw [genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 4 * k),
    genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 4 * k + 1),
    h4k, hprev, h4k1, h4k_pred]
  rcases hf 0 with h0 | h0 <;>
    rcases genQ_eq_zero_or_one (fun i ↦ f (i + 1)) (2 * k) with hq | hq <;>
    simp [h0, hq]

/-- For every `f : ℕ → {-1, 1}` and `m ≥ 1`, `genDPrime f (2 * m) ≠ genDPrime f (2 * m + 1)`. -/
theorem genDPrime_two_mul_ne_succ (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    {m : ℕ} (hm : 1 ≤ m) : genDPrime f (2 * m) ≠ genDPrime f (2 * m + 1) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hsum := genDPrime_four_mul_add_succ hf (by omega : 1 ≤ k)
    rw [show 2 * (2 * k) = 4 * k by ring, show 4 * k + 1 = 4 * k + 1 by rfl]
    omega
  · have h2 := genDPrime_four_mul_add_two hf k
    have h3 := genDPrime_four_mul_add_three hf k
    rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring,
      show 4 * k + 2 + 1 = 4 * k + 3 by ring]
    split_ifs at h2 h3 <;> omega

/-- Every sequence `genDPrime f` (`f : ℕ → {-1, 1}`) has finite runs. -/
theorem hasFiniteRuns_genDPrime (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    InfiniteWord.HasFiniteRuns (genDPrime f) :=
  InfiniteWord.HasFiniteRuns.of_even_ne_odd (fun _ hm ↦ genDPrime_two_mul_ne_succ f hf hm)

/-- At index `1`, `genWSeq f 1 = 1` for every `f : ℕ → ℤ`. -/
@[simp, grind =]
theorem genWSeq_one (f : ℕ → ℤ) : genWSeq f 1 = 1 := by
  simp [genWSeq_def]

/-- Odd-index recurrence `genWSeq f (2 * n + 1) = genWSeq f (2 * n) + 1` for all `n ≥ 1` and
every `f : ℕ → {-1, 1}`. -/
theorem genWSeq_two_mul_add_one (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    {n : ℕ} (hn : 1 ≤ n) : genWSeq f (2 * n + 1) = genWSeq f (2 * n) + 1 := by
  have h2n0 : 2 * n ≠ 0 := by omega
  have h2n10 : 2 * n + 1 ≠ 0 := by omega
  rw [genWSeq_def, genWSeq_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2n10),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2n0)]
  exact InfiniteWord.runIndex_succ_eq_succ (hasFiniteRuns_genDPrime f hf) (by omega)
    (genDPrime_two_mul_ne_succ f hf hn).symm

/-- Even-index step bounds `genWSeq f (2 * n - 1) ≤ genWSeq f (2 * n) ≤ genWSeq f (2 * n - 1) + 1`
for all `n ≥ 1` and every `f : ℕ → {-1, 1}`. -/
theorem genWSeq_two_mul_bounds (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    genWSeq f (2 * n - 1) ≤ genWSeq f (2 * n) ∧
      genWSeq f (2 * n) ≤ genWSeq f (2 * n - 1) + 1 := by
  set m : ℕ := 2 * n - 1
  have hm : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  have hm1 : m + 1 = 2 * n := by omega
  have hm10 : m + 1 ≠ 0 := by omega
  rw [← hm1, genWSeq_def, genWSeq_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hm10)]
  by_cases heq : genDPrime f (m + 1) = genDPrime f m
  · rw [InfiniteWord.runIndex_succ_eq_self (hasFiniteRuns_genDPrime f hf) hm heq]
    omega
  · rw [InfiniteWord.runIndex_succ_eq_succ (hasFiniteRuns_genDPrime f hf) hm heq]
    omega

/-! ### 3. Block Structure of `genEPrime`, `genBSeq`, `genGSeq`, and `genWSeq` -/

/-- Parity-mismatch indicator `genEps f k` controlling the boundary between consecutive
four-element blocks in `genDPrime f`. -/
def genEps (f : ℕ → ℤ) (k : ℕ) : ℕ :=
  if genDPrime f (4 * (k + 1)) = genDPrime f (4 * k + 3) then 0 else 1

/-- Definitional unfolding of `genEps`. -/
theorem genEps_def (f : ℕ → ℤ) (k : ℕ) :
    genEps f k = if genDPrime f (4 * (k + 1)) = genDPrime f (4 * k + 3) then 0 else 1 := (rfl)

/-- Every value of `genEps` is at most `1`. -/
theorem genEps_le_one (f : ℕ → ℤ) (k : ℕ) : genEps f k ≤ 1 := by
  rw [genEps_def]
  split_ifs <;> omega

private lemma genDPrime_four_mul_succ_add_two {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (k : ℕ) : genDPrime f (4 * (k + 1) + 2) = genDPrime f (4 * k + 3) := by
  rw [genDPrime_four_mul_add_two hf (k + 1), genDPrime_four_mul_add_three hf k]
  split_ifs <;> omega

private lemma genDPrime_block_step1 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k : ℕ) :
    genDPrime f (4 * k + 3) ≠ genDPrime f (4 * k + 2) := by
  have h2 := genDPrime_four_mul_add_two hf k
  have h3 := genDPrime_four_mul_add_three hf k
  split_ifs at h2 h3 <;> omega

private lemma genDPrime_block_step2 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k : ℕ) :
    genDPrime f ((4 * k + 4 - genEps f k) + 1) ≠ genDPrime f (4 * k + 3) := by
  have hsum := genDPrime_four_mul_add_succ hf (by omega : 1 ≤ k + 1)
  rw [genEps_def]
  split_ifs with heq
  · rw [Nat.sub_zero, show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by ring]
    omega
  · rw [show 4 * k + 4 - 1 + 1 = 4 * (k + 1) by omega]
    exact heq

private lemma genDPrime_block_step3 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k : ℕ) :
    genDPrime f ((4 * k + 5 - genEps f k) + 1) ≠
      genDPrime f ((4 * k + 4 - genEps f k) + 1) := by
  have hsum := genDPrime_four_mul_add_succ hf (by omega : 1 ≤ k + 1)
  have hnext := genDPrime_four_mul_succ_add_two hf k
  rw [genEps_def]
  split_ifs with heq
  · rw [Nat.sub_zero, Nat.sub_zero,
      show 4 * k + 5 + 1 = 4 * (k + 1) + 2 by ring,
      show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by ring]
    omega
  · rw [show 4 * k + 5 - 1 + 1 = 4 * (k + 1) + 1 by omega,
      show 4 * k + 4 - 1 + 1 = 4 * (k + 1) by omega]
    omega

private lemma genDPrime_block_step4 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k : ℕ) :
    genDPrime f (4 * (k + 1) + 3) ≠ genDPrime f ((4 * k + 5 - genEps f k) + 1) := by
  have hsum := genDPrime_four_mul_add_succ hf (by omega : 1 ≤ k + 1)
  have hnext := genDPrime_four_mul_succ_add_two hf k
  have hstep1 := genDPrime_block_step1 hf (k + 1)
  rw [genEps_def]
  split_ifs with heq
  · rw [Nat.sub_zero, show 4 * k + 5 + 1 = 4 * (k + 1) + 2 by ring]
    exact hstep1
  · rw [show 4 * k + 5 - 1 + 1 = 4 * (k + 1) + 1 by omega]
    rcases genDPrime_eq_zero_or_one f (4 * k + 3) with hd3 | hd3 <;>
      rcases genDPrime_eq_zero_or_one f (4 * (k + 1)) with hd4 | hd4 <;>
      rcases genDPrime_eq_zero_or_one f (4 * (k + 1) + 2) with hd6 | hd6 <;>
      rcases genDPrime_eq_zero_or_one f (4 * (k + 1) + 3) with hd7 | hd7 <;>
      omega

private lemma genDPrime_block_inner1 {f : ℕ → ℤ} (k j : ℕ)
    (hj1 : (4 * k + 2) + 2 ≤ j) (hj2 : j ≤ 4 * k + 4 - genEps f k) :
    genDPrime f j = genDPrime f (4 * k + 3) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk
  · have hj : j = 4 * (k + 1) := by omega
    rw [hj]
    rw [genEps_def] at hk
    split_ifs at hk with heq
    exact heq
  · omega

private lemma genDPrime_block_inner3 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k j : ℕ)
    (hj1 : (4 * k + 5 - genEps f k) + 2 ≤ j) (hj2 : j ≤ 4 * (k + 1) + 2) :
    genDPrime f j = genDPrime f ((4 * k + 5 - genEps f k) + 1) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk
  · omega
  · have hj : j = 4 * (k + 1) + 2 := by omega
    rw [hj, hk, show 4 * k + 5 - 1 + 1 = 4 * (k + 1) + 1 by omega,
      genDPrime_four_mul_succ_add_two hf k]
    have hsum := genDPrime_four_mul_add_succ hf (by omega : 1 ≤ k + 1)
    rw [genEps_def] at hk
    split_ifs at hk with heq
    rcases genDPrime_eq_zero_or_one f (4 * k + 3) with hd3 | hd3 <;>
      rcases genDPrime_eq_zero_or_one f (4 * (k + 1)) with hd4 | hd4 <;>
      omega

private def genEPrimeCand (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if f 0 = f 1 then
      if n = 0 then 1
      else if (n - 1) % 3 = 0 then 4 * ((n - 1) / 3) + 2
      else if (n - 1) % 3 = 1 then 4 * ((n - 1) / 3) + 4 - genEps f ((n - 1) / 3)
      else 4 * ((n - 1) / 3) + 5 - genEps f ((n - 1) / 3)
    else
      if n % 3 = 0 then 4 * (n / 3) + 2
      else if n % 3 = 1 then 4 * (n / 3) + 4 - genEps f (n / 3)
      else 4 * (n / 3) + 5 - genEps f (n / 3)

private lemma genEPrimeCand_eq_one {f : ℕ → ℤ} (h01 : f 0 = f 1) :
    genEPrimeCand f 1 = 1 := by
  simp [genEPrimeCand, h01]

private lemma genEPrimeCand_eq_three_mul_add_two {f : ℕ → ℤ} (h01 : f 0 = f 1) (k : ℕ) :
    genEPrimeCand f (3 * k + 2) = 4 * k + 2 := by
  rw [show 3 * k + 2 = (3 * k + 1) + 1 by ring, genEPrimeCand]
  have hmod : (3 * k) % 3 = 0 := by omega
  have hdiv : (3 * k) / 3 = k := by omega
  simp [h01, hmod, hdiv]

private lemma genEPrimeCand_eq_three_mul_add_three {f : ℕ → ℤ} (h01 : f 0 = f 1) (k : ℕ) :
    genEPrimeCand f (3 * k + 3) = 4 * k + 4 - genEps f k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, genEPrimeCand]
  have hmod : (3 * k + 1) % 3 = 1 := by omega
  have hdiv : (3 * k + 1) / 3 = k := by omega
  simp [h01, hmod, hdiv]

private lemma genEPrimeCand_eq_three_mul_add_four {f : ℕ → ℤ} (h01 : f 0 = f 1) (k : ℕ) :
    genEPrimeCand f (3 * k + 4) = 4 * k + 5 - genEps f k := by
  rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, genEPrimeCand]
  have hmod : (3 * k + 2) % 3 = 2 := by omega
  have hdiv : (3 * k + 2) / 3 = k := by omega
  simp [h01, hmod, hdiv]

private lemma genEPrimeCand_ne_three_mul_add_one {f : ℕ → ℤ} (h01 : f 0 ≠ f 1) (k : ℕ) :
    genEPrimeCand f (3 * k + 1) = 4 * k + 2 := by
  rw [genEPrimeCand]
  have hmod : (3 * k) % 3 = 0 := by omega
  have hdiv : (3 * k) / 3 = k := by omega
  simp [h01, hmod, hdiv]

private lemma genEPrimeCand_ne_three_mul_add_two {f : ℕ → ℤ} (h01 : f 0 ≠ f 1) (k : ℕ) :
    genEPrimeCand f (3 * k + 2) = 4 * k + 4 - genEps f k := by
  rw [show 3 * k + 2 = (3 * k + 1) + 1 by ring, genEPrimeCand]
  have hmod : (3 * k + 1) % 3 = 1 := by omega
  have hdiv : (3 * k + 1) / 3 = k := by omega
  simp [h01, hmod, hdiv]

private lemma genEPrimeCand_ne_three_mul_add_three {f : ℕ → ℤ} (h01 : f 0 ≠ f 1) (k : ℕ) :
    genEPrimeCand f (3 * k + 3) = 4 * k + 5 - genEps f k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, genEPrimeCand]
  have hmod : (3 * k + 2) % 3 = 2 := by omega
  have hdiv : (3 * k + 2) / 3 = k := by omega
  simp [h01, hmod, hdiv]

private lemma genEPrime_eq_cand_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (n : ℕ) : genEPrime f n = genEPrimeCand f n := by
  rw [genEPrime_def]
  refine InfiniteWord.runEnd_eq_of_spec' rfl ?_ ?_ ?_ n
  · intro m
    rcases nat_cases_mod_three_gen m with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
    · simp [genEPrimeCand, h01]
    · rw [genEPrimeCand_eq_one h01, show (1 : ℕ) + 1 = 3 * 0 + 2 by rfl,
        genEPrimeCand_eq_three_mul_add_two h01]
      omega
    · rw [genEPrimeCand_eq_three_mul_add_two h01, genEPrimeCand_eq_three_mul_add_three h01]
      have := genEps_le_one f k
      omega
    · rw [genEPrimeCand_eq_three_mul_add_three h01, genEPrimeCand_eq_three_mul_add_four h01]
      have := genEps_le_one f k
      omega
    · rw [genEPrimeCand_eq_three_mul_add_four h01,
        show 3 * k + 4 + 1 = 3 * (k + 1) + 2 by ring,
        genEPrimeCand_eq_three_mul_add_two h01]
      omega
  · intro m hm
    rcases nat_cases_mod_three_gen m with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · simp [genEPrimeCand, h01, genDPrime_two_of_eq hf h01]
    · cases k with
      | zero =>
        rw [show 3 * 0 + 2 - 1 = 1 by rfl, show 3 * 0 + 2 = 3 * 0 + 2 by rfl,
          genEPrimeCand_eq_three_mul_add_two h01, genEPrimeCand_eq_one h01,
          genDPrime_two_of_eq hf h01, show 4 * 0 + 2 + 1 = 3 by rfl]
        have h3 : genDPrime f 3 = 1 := by
          have h := genDPrime_four_mul_add_three hf 0
          simpa [h01] using h
        omega
      | succ t =>
        rw [show 3 * (t + 1) + 2 - 1 = 3 * t + 4 by omega,
          genEPrimeCand_eq_three_mul_add_two h01, genEPrimeCand_eq_three_mul_add_four h01]
        exact genDPrime_block_step4 hf t
    · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega,
        genEPrimeCand_eq_three_mul_add_three h01, genEPrimeCand_eq_three_mul_add_two h01]
      exact genDPrime_block_step2 hf k
    · rw [show 3 * k + 4 - 1 = 3 * k + 3 by omega,
        genEPrimeCand_eq_three_mul_add_four h01, genEPrimeCand_eq_three_mul_add_three h01]
      exact genDPrime_block_step3 hf k
  · intro m j hm hj1 hj2
    rcases nat_cases_mod_three_gen m with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · simp [genEPrimeCand, h01] at hj1 hj2
      omega
    · cases k with
      | zero =>
        rw [show 3 * 0 + 2 - 1 = 1 by rfl, genEPrimeCand_eq_one h01] at hj1
        rw [show 3 * 0 + 2 = 3 * 0 + 2 by rfl, genEPrimeCand_eq_three_mul_add_two h01] at hj2
        omega
      | succ t =>
        rw [show 3 * (t + 1) + 2 - 1 = 3 * t + 4 by omega,
          genEPrimeCand_eq_three_mul_add_four h01] at hj1 ⊢
        rw [genEPrimeCand_eq_three_mul_add_two h01] at hj2
        exact genDPrime_block_inner3 hf t j hj1 hj2
    · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega,
        genEPrimeCand_eq_three_mul_add_two h01] at hj1 ⊢
      rw [genEPrimeCand_eq_three_mul_add_three h01] at hj2
      exact genDPrime_block_inner1 k j hj1 hj2
    · rw [show 3 * k + 4 - 1 = 3 * k + 3 by omega,
        genEPrimeCand_eq_three_mul_add_three h01] at hj1
      rw [genEPrimeCand_eq_three_mul_add_four h01] at hj2
      omega

private lemma genEPrime_eq_cand_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (n : ℕ) : genEPrime f n = genEPrimeCand f n := by
  rw [genEPrime_def]
  refine InfiniteWord.runEnd_eq_of_spec' rfl ?_ ?_ ?_ n
  · intro m
    rcases nat_cases_pos_mod_three m with rfl | ⟨k, rfl | rfl | rfl⟩
    · rw [show genEPrimeCand f 0 = 0 from rfl, show (0 : ℕ) + 1 = 3 * 0 + 1 by rfl,
        genEPrimeCand_ne_three_mul_add_one h01]
      omega
    · rw [genEPrimeCand_ne_three_mul_add_one h01, genEPrimeCand_ne_three_mul_add_two h01]
      have := genEps_le_one f k
      omega
    · rw [genEPrimeCand_ne_three_mul_add_two h01, genEPrimeCand_ne_three_mul_add_three h01]
      have := genEps_le_one f k
      omega
    · rw [genEPrimeCand_ne_three_mul_add_three h01,
        show 3 * k + 3 + 1 = 3 * (k + 1) + 1 by ring,
        genEPrimeCand_ne_three_mul_add_one h01]
      omega
  · intro m hm
    rcases nat_cases_pos_mod_three m with rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · cases k with
      | zero =>
        rw [show 3 * 0 + 1 - 1 = 0 by rfl, show 3 * 0 + 1 = 3 * 0 + 1 by rfl,
          genEPrimeCand_ne_three_mul_add_one h01, show genEPrimeCand f 0 = 0 from rfl,
          show (0 : ℕ) + 1 = 1 by rfl, genDPrime_one, show 4 * 0 + 2 + 1 = 3 by rfl]
        have h3 : genDPrime f 3 = 0 := by
          have h := genDPrime_four_mul_add_three hf 0
          simpa [h01] using h
        omega
      | succ t =>
        rw [show 3 * (t + 1) + 1 - 1 = 3 * t + 3 by omega,
          genEPrimeCand_ne_three_mul_add_one h01, genEPrimeCand_ne_three_mul_add_three h01]
        exact genDPrime_block_step4 hf t
    · rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega,
        genEPrimeCand_ne_three_mul_add_two h01, genEPrimeCand_ne_three_mul_add_one h01]
      exact genDPrime_block_step2 hf k
    · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega,
        genEPrimeCand_ne_three_mul_add_three h01, genEPrimeCand_ne_three_mul_add_two h01]
      exact genDPrime_block_step3 hf k
  · intro m j hm hj1 hj2
    rcases nat_cases_pos_mod_three m with rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · cases k with
      | zero =>
        rw [show 3 * 0 + 1 - 1 = 0 by rfl, show genEPrimeCand f 0 = 0 from rfl] at hj1 ⊢
        rw [show 3 * 0 + 1 = 3 * 0 + 1 by rfl, genEPrimeCand_ne_three_mul_add_one h01] at hj2
        have hj : j = 2 := by omega
        rw [hj, genDPrime_two_of_ne hf h01]
        simp
      | succ t =>
        rw [show 3 * (t + 1) + 1 - 1 = 3 * t + 3 by omega,
          genEPrimeCand_ne_three_mul_add_three h01] at hj1 ⊢
        rw [genEPrimeCand_ne_three_mul_add_one h01] at hj2
        exact genDPrime_block_inner3 hf t j hj1 hj2
    · rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega,
        genEPrimeCand_ne_three_mul_add_one h01] at hj1 ⊢
      rw [genEPrimeCand_ne_three_mul_add_two h01] at hj2
      exact genDPrime_block_inner1 k j hj1 hj2
    · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega,
        genEPrimeCand_ne_three_mul_add_two h01] at hj1
      rw [genEPrimeCand_ne_three_mul_add_three h01] at hj2
      omega

/-- At index `1`, `genEPrime f 1 = 1` when `f 0 = f 1`. -/
theorem genEPrime_one_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) : genEPrime f 1 = 1 := by
  rw [genEPrime_eq_cand_of_eq hf h01, genEPrimeCand_eq_one h01]

/-- At indices `3 * k + 2`, `genEPrime f (3 * k + 2) = 4 * k + 2` when `f 0 = f 1`. -/
theorem genEPrime_three_mul_add_two_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genEPrime f (3 * k + 2) = 4 * k + 2 := by
  rw [genEPrime_eq_cand_of_eq hf h01, genEPrimeCand_eq_three_mul_add_two h01]

/-- At indices `3 * k + 3`, `genEPrime f (3 * k + 3) = 4 * k + 4 - genEps f k` when
`f 0 = f 1`. -/
theorem genEPrime_three_mul_add_three_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genEPrime f (3 * k + 3) = 4 * k + 4 - genEps f k := by
  rw [genEPrime_eq_cand_of_eq hf h01, genEPrimeCand_eq_three_mul_add_three h01]

/-- At indices `3 * k + 4`, `genEPrime f (3 * k + 4) = 4 * k + 5 - genEps f k` when
`f 0 = f 1`. -/
theorem genEPrime_three_mul_add_four_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genEPrime f (3 * k + 4) = 4 * k + 5 - genEps f k := by
  rw [genEPrime_eq_cand_of_eq hf h01, genEPrimeCand_eq_three_mul_add_four h01]

/-- At indices `3 * k + 1`, `genEPrime f (3 * k + 1) = 4 * k + 2` when `f 0 ≠ f 1`. -/
theorem genEPrime_three_mul_add_one_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genEPrime f (3 * k + 1) = 4 * k + 2 := by
  rw [genEPrime_eq_cand_of_ne hf h01, genEPrimeCand_ne_three_mul_add_one h01]

/-- At indices `3 * k + 2`, `genEPrime f (3 * k + 2) = 4 * k + 4 - genEps f k` when
`f 0 ≠ f 1`. -/
theorem genEPrime_three_mul_add_two_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genEPrime f (3 * k + 2) = 4 * k + 4 - genEps f k := by
  rw [genEPrime_eq_cand_of_ne hf h01, genEPrimeCand_ne_three_mul_add_two h01]

/-- At indices `3 * k + 3`, `genEPrime f (3 * k + 3) = 4 * k + 5 - genEps f k` when
`f 0 ≠ f 1`. -/
theorem genEPrime_three_mul_add_three_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genEPrime f (3 * k + 3) = 4 * k + 5 - genEps f k := by
  rw [genEPrime_eq_cand_of_ne hf h01, genEPrimeCand_ne_three_mul_add_three h01]

/-- At index `1`, `genBSeq f 1 = 1` when `f 0 = f 1`. -/
theorem genBSeq_one_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) : genBSeq f 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, genBSeq_succ, genEPrime_one_of_eq hf h01, genEPrime_zero]

/-- At index `2`, `genBSeq f 2 = 1` when `f 0 = f 1`. -/
theorem genBSeq_two_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) : genBSeq f 2 = 1 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, genBSeq_succ, show 1 + 1 = 3 * 0 + 2 by rfl,
    genEPrime_three_mul_add_two_of_eq hf h01, genEPrime_one_of_eq hf h01]

/-- At indices `3 * k + 3`, `genBSeq f (3 * k + 3) = 2 - genEps f k` when `f 0 = f 1`. -/
theorem genBSeq_three_mul_add_three_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genBSeq f (3 * k + 3) = 2 - genEps f k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, genBSeq_succ,
    genEPrime_three_mul_add_three_of_eq hf h01, genEPrime_three_mul_add_two_of_eq hf h01]
  have := genEps_le_one f k
  omega

/-- At indices `3 * k + 4`, `genBSeq f (3 * k + 4) = 1` when `f 0 = f 1`. -/
theorem genBSeq_three_mul_add_four_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genBSeq f (3 * k + 4) = 1 := by
  rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, genBSeq_succ,
    genEPrime_three_mul_add_four_of_eq hf h01, genEPrime_three_mul_add_three_of_eq hf h01]
  have := genEps_le_one f k
  omega

/-- At indices `3 * k + 5`, `genBSeq f (3 * k + 5) = 1 + genEps f k` when `f 0 = f 1`. -/
theorem genBSeq_three_mul_add_five_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genBSeq f (3 * k + 5) = 1 + genEps f k := by
  rw [show 3 * k + 5 = (3 * k + 4) + 1 by ring, genBSeq_succ,
    show 3 * k + 4 + 1 = 3 * (k + 1) + 2 by ring,
    genEPrime_three_mul_add_two_of_eq hf h01, genEPrime_three_mul_add_four_of_eq hf h01]
  have := genEps_le_one f k
  omega

/-- At index `1`, `genBSeq f 1 = 2` when `f 0 ≠ f 1`. -/
theorem genBSeq_one_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) : genBSeq f 1 = 2 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, genBSeq_succ, show 0 + 1 = 3 * 0 + 1 by rfl,
    genEPrime_three_mul_add_one_of_ne hf h01, genEPrime_zero]

/-- At indices `3 * k + 2`, `genBSeq f (3 * k + 2) = 2 - genEps f k` when `f 0 ≠ f 1`. -/
theorem genBSeq_three_mul_add_two_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genBSeq f (3 * k + 2) = 2 - genEps f k := by
  rw [show 3 * k + 2 = (3 * k + 1) + 1 by ring, genBSeq_succ,
    genEPrime_three_mul_add_two_of_ne hf h01, genEPrime_three_mul_add_one_of_ne hf h01]
  have := genEps_le_one f k
  omega

/-- At indices `3 * k + 3`, `genBSeq f (3 * k + 3) = 1` when `f 0 ≠ f 1`. -/
theorem genBSeq_three_mul_add_three_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genBSeq f (3 * k + 3) = 1 := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, genBSeq_succ,
    genEPrime_three_mul_add_three_of_ne hf h01, genEPrime_three_mul_add_two_of_ne hf h01]
  have := genEps_le_one f k
  omega

/-- At indices `3 * k + 4`, `genBSeq f (3 * k + 4) = 1 + genEps f k` when `f 0 ≠ f 1`. -/
theorem genBSeq_three_mul_add_four_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genBSeq f (3 * k + 4) = 1 + genEps f k := by
  rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, genBSeq_succ,
    show 3 * k + 3 + 1 = 3 * (k + 1) + 1 by ring,
    genEPrime_three_mul_add_one_of_ne hf h01, genEPrime_three_mul_add_three_of_ne hf h01]
  have := genEps_le_one f k
  omega

/-- For every `f : ℕ → {-1, 1}` and `n ≥ 1`, every positive run length `genBSeq f n` is `1` or
`2`. -/
theorem genBSeq_eq_one_or_two (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    {n : ℕ} (hn : 1 ≤ n) : genBSeq f n = 1 ∨ genBSeq f n = 2 := by
  by_cases h01 : f 0 = f 1
  · rcases nat_cases_mod_three_gen n with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · exact Or.inl (genBSeq_one_of_eq hf h01)
    · cases k with
      | zero => exact Or.inl (genBSeq_two_of_eq hf h01)
      | succ t =>
        rw [show 3 * (t + 1) + 2 = 3 * t + 5 by ring, genBSeq_three_mul_add_five_of_eq hf h01]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f t) with ht | ht <;> simp [ht]
    · rw [genBSeq_three_mul_add_three_of_eq hf h01]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk <;> simp [hk]
    · exact Or.inl (genBSeq_three_mul_add_four_of_eq hf h01 k)
  · rcases nat_cases_pos_mod_three n with rfl | ⟨k, rfl | rfl | rfl⟩
    · omega
    · cases k with
      | zero => exact Or.inr (genBSeq_one_of_ne hf h01)
      | succ t =>
        rw [show 3 * (t + 1) + 1 = 3 * t + 4 by ring, genBSeq_three_mul_add_four_of_ne hf h01]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f t) with ht | ht <;> simp [ht]
    · rw [genBSeq_three_mul_add_two_of_ne hf h01]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk <;> simp [hk]
    · exact Or.inl (genBSeq_three_mul_add_three_of_ne hf h01 k)

/-- At index `1`, `genGSeq f 1 = 1` when `f 0 = f 1`. -/
theorem genGSeq_one_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) : genGSeq f 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, genGSeq_succ, genGSeq_zero, genBSeq_one_of_eq hf h01]
  simp

/-- At indices `3 * k + 2`, `genGSeq f (3 * k + 2) = 2 * k + 2` when `f 0 = f 1`. -/
theorem genGSeq_three_mul_add_two_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genGSeq f (3 * k + 2) = 2 * k + 2 := by
  induction k with
  | zero =>
    rw [show 3 * 0 + 2 = 1 + 1 by rfl, genGSeq_succ, genGSeq_one_of_eq hf h01,
      genBSeq_two_of_eq hf h01]
    simp
  | succ k ih =>
    rw [show 3 * (k + 1) + 2 = (3 * k + 4) + 1 by ring, genGSeq_succ,
      show 3 * k + 4 = (3 * k + 3) + 1 by ring, genGSeq_succ,
      show 3 * k + 3 = (3 * k + 2) + 1 by ring, genGSeq_succ, ih,
      show 3 * k + 2 + 1 = 3 * k + 3 by ring, genBSeq_three_mul_add_three_of_eq hf h01,
      show 3 * k + 3 + 1 = 3 * k + 4 by ring, genBSeq_three_mul_add_four_of_eq hf h01,
      show 3 * k + 4 + 1 = 3 * k + 5 by ring, genBSeq_three_mul_add_five_of_eq hf h01]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk <;>
      simp [hk] <;> omega

/-- At indices `3 * k + 3`, `genGSeq f (3 * k + 3) = 2 * k + 2 + genEps f k` when `f 0 = f 1`. -/
theorem genGSeq_three_mul_add_three_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genGSeq f (3 * k + 3) = 2 * k + 2 + genEps f k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, genGSeq_succ,
    genGSeq_three_mul_add_two_of_eq hf h01, genBSeq_three_mul_add_three_of_eq hf h01]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk <;> simp [hk]

/-- At indices `3 * k + 4`, `genGSeq f (3 * k + 4) = 2 * k + 3 + genEps f k` when `f 0 = f 1`. -/
theorem genGSeq_three_mul_add_four_of_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genGSeq f (3 * k + 4) = 2 * k + 3 + genEps f k := by
  rw [show 3 * k + 4 = (3 * k + 3) + 1 by ring, genGSeq_succ,
    genGSeq_three_mul_add_three_of_eq hf h01, genBSeq_three_mul_add_four_of_eq hf h01]
  simp only [↓reduceIte]
  omega

/-- At index `1`, `genGSeq f 1 = 0` when `f 0 ≠ f 1`. -/
theorem genGSeq_one_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) : genGSeq f 1 = 0 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, genGSeq_succ, genGSeq_zero, genBSeq_one_of_ne hf h01]
  simp

/-- At indices `3 * k + 1`, `genGSeq f (3 * k + 1) = 2 * k` when `f 0 ≠ f 1`. -/
theorem genGSeq_three_mul_add_one_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genGSeq f (3 * k + 1) = 2 * k := by
  induction k with
  | zero =>
    simpa using genGSeq_one_of_ne hf h01
  | succ k ih =>
    rw [show 3 * (k + 1) + 1 = (3 * k + 3) + 1 by ring, genGSeq_succ,
      show 3 * k + 3 = (3 * k + 2) + 1 by ring, genGSeq_succ,
      show 3 * k + 2 = (3 * k + 1) + 1 by ring, genGSeq_succ, ih,
      show 3 * k + 1 + 1 = 3 * k + 2 by ring, genBSeq_three_mul_add_two_of_ne hf h01,
      show 3 * k + 2 + 1 = 3 * k + 3 by ring, genBSeq_three_mul_add_three_of_ne hf h01,
      show 3 * k + 3 + 1 = 3 * k + 4 by ring, genBSeq_three_mul_add_four_of_ne hf h01]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk <;>
      simp [hk] <;> omega

/-- At indices `3 * k + 2`, `genGSeq f (3 * k + 2) = 2 * k + genEps f k` when `f 0 ≠ f 1`. -/
theorem genGSeq_three_mul_add_two_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genGSeq f (3 * k + 2) = 2 * k + genEps f k := by
  rw [show 3 * k + 2 = (3 * k + 1) + 1 by ring, genGSeq_succ,
    genGSeq_three_mul_add_one_of_ne hf h01, genBSeq_three_mul_add_two_of_ne hf h01]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (genEps_le_one f k) with hk | hk <;> simp [hk]

/-- At indices `3 * k + 3`, `genGSeq f (3 * k + 3) = 2 * k + 1 + genEps f k` when
`f 0 ≠ f 1`. -/
theorem genGSeq_three_mul_add_three_of_ne {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genGSeq f (3 * k + 3) = 2 * k + 1 + genEps f k := by
  rw [show 3 * k + 3 = (3 * k + 2) + 1 by ring, genGSeq_succ,
    genGSeq_three_mul_add_two_of_ne hf h01, genBSeq_three_mul_add_three_of_ne hf h01]
  simp only [↓reduceIte]
  omega

/-! ### 4. Section 7 Sharp Bounds, Density, and Counterexamples -/

/-- **Repaired Section 7 bounds (`f 0 = f 1` regime)**: when `f : ℕ → {-1, 1}` satisfies
`f 0 = f 1`, `0 ≤ 3 * genGSeq f n - 2 * n ≤ 4` for all `n : ℕ`. -/
theorem genGSeq_bounds_of_eq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (n : ℕ) :
    0 ≤ 3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) ∧
      3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) ≤ 4 := by
  rcases nat_cases_mod_three_gen n with rfl | rfl | ⟨k, rfl | rfl | rfl⟩
  · simp
  · rw [genGSeq_one_of_eq hf h01]
    omega
  · rw [genGSeq_three_mul_add_two_of_eq hf h01]
    omega
  · rw [genGSeq_three_mul_add_three_of_eq hf h01]
    have := genEps_le_one f k
    omega
  · rw [genGSeq_three_mul_add_four_of_eq hf h01]
    have := genEps_le_one f k
    omega

/-- **Repaired Section 7 bounds (`f 0 ≠ f 1` regime)**: when `f : ℕ → {-1, 1}` satisfies
`f 0 ≠ f 1`, `-4 ≤ 3 * genGSeq f n - 2 * n ≤ 0` for all `n : ℕ`. -/
theorem genGSeq_bounds_of_ne (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (n : ℕ) :
    -4 ≤ 3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) ∧
      3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) ≤ 0 := by
  rcases nat_cases_pos_mod_three n with rfl | ⟨k, rfl | rfl | rfl⟩
  · simp
  · rw [genGSeq_three_mul_add_one_of_ne hf h01]
    omega
  · rw [genGSeq_three_mul_add_two_of_ne hf h01]
    have := genEps_le_one f k
    omega
  · rw [genGSeq_three_mul_add_three_of_ne hf h01]
    have := genEps_le_one f k
    omega

/-- **Repaired Section 7 uniform bounds**: for every `f : ℕ → {-1, 1}` and `n : ℕ`,
`-4 ≤ 3 * genGSeq f n - 2 * n ≤ 4`. -/
theorem genGSeq_bounds (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1) (n : ℕ) :
    -4 ≤ 3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) ∧
      3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) ≤ 4 := by
  by_cases h01 : f 0 = f 1
  · have h := genGSeq_bounds_of_eq f hf h01 n
    omega
  · have h := genGSeq_bounds_of_ne f hf h01 n
    omega

private lemma tendsto_four_div_three_mul_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (3 * (n : ℝ))) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) / (3 * ε))
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_lt : (4 : ℝ) / (3 * ε) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
  have hmul : (4 : ℝ) < (3 * ε) * (n : ℝ) := (div_lt_iff₀' (by positivity)).mp hN_lt
  have hdiv : (4 : ℝ) / (3 * (n : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hdiv

/-- **Repaired Section 7 asymptotic density**: for every `f : ℕ → {-1, 1}`,
`genGSeq f n / n → 2 / 3` as `n → ∞`. -/
theorem genGSeq_tendsto (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    Filter.Tendsto (fun n : ℕ ↦ (genGSeq f n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  have hlim := Metric.tendsto_atTop.mp tendsto_four_div_three_mul_atTop
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) hn
  have hnN : N ≤ n := le_trans (le_max_right 1 N) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := genGSeq_bounds f hf n
  have hbm4 : (-4 : ℝ) ≤ 3 * (genGSeq f n : ℝ) - 2 * (n : ℝ) := by exact_mod_cast hb.1
  have hb4 : 3 * (genGSeq f n : ℝ) - 2 * (n : ℝ) ≤ 4 := by exact_mod_cast hb.2
  have habs_num : |3 * (genGSeq f n : ℝ) - 2 * (n : ℝ)| ≤ 4 := abs_le.mpr ⟨hbm4, hb4⟩
  have hdiff : (genGSeq f n : ℝ) / (n : ℝ) - 2 / 3 =
      (3 * (genGSeq f n : ℝ) - 2 * (n : ℝ)) / (3 * (n : ℝ)) := by
    field_simp
  have habs_diff : |(genGSeq f n : ℝ) / (n : ℝ) - 2 / 3| ≤ 4 / (3 * (n : ℝ)) := by
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
    exact div_le_div_of_nonneg_right habs_num (by positivity)
  have hdistN := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdistN
  rw [Real.dist_eq]
  exact lt_of_le_of_lt habs_diff hdistN

/-- Unfolding instruction sequence `altFoldStep` (`-1` at index `1`, `1` elsewhere), giving
`f 0 ≠ f 1`. -/
def altFoldStep (i : ℕ) : ℤ :=
  if i = 1 then -1 else 1

/-- Definitional unfolding of `altFoldStep`. -/
theorem altFoldStep_def (i : ℕ) : altFoldStep i = if i = 1 then -1 else 1 := (rfl)

/-- Every value of `altFoldStep` lies in `{-1, 1}`. -/
theorem altFoldStep_mem (i : ℕ) : altFoldStep i = 1 ∨ altFoldStep i = -1 := by
  rw [altFoldStep_def]
  split_ifs <;> simp

/-- For `altFoldStep`, `genBSeq altFoldStep 1 = 2` and `genGSeq altFoldStep 1 = 0`. -/
theorem altFoldStep_gSeq_one : genGSeq altFoldStep 1 = 0 := by
  have hne : altFoldStep 0 ≠ altFoldStep 1 := by simp [altFoldStep_def]
  exact genGSeq_one_of_ne altFoldStep_mem hne

/-- **Section 7 counterexample (`n = 1`, discrepancy `-2`)**:
`3 * genGSeq altFoldStep 1 - 2 * 1 = -2 < 0`. -/
theorem altFoldStep_discrepancy_one :
    3 * (genGSeq altFoldStep 1 : ℤ) - 2 * (1 : ℤ) = -2 := by
  rw [altFoldStep_gSeq_one]
  norm_num

/-- **Refutation of universal `0 ≤ 3 * genGSeq f n - 2 * n`**: there exist `f : ℕ → {-1, 1}`
and `n : ℕ` violating `0 ≤ 3 * genGSeq f n - 2 * n`. -/
theorem not_genGSeq_bounds_universal :
    ¬ ∀ (f : ℕ → ℤ), (∀ i, f i = 1 ∨ f i = -1) →
      ∀ n : ℕ, 0 ≤ 3 * (genGSeq f n : ℤ) - 2 * (n : ℤ) := by
  intro h
  have h1 := h altFoldStep altFoldStep_mem 1
  simp only [Nat.cast_one] at h1
  rw [altFoldStep_discrepancy_one] at h1
  omega

/-- Unfolding instruction sequence `altFoldPair` (`-1` at indices `1, 2`, `1` elsewhere), showing
sharpness of the lower bound `-4`. -/
def altFoldPair (i : ℕ) : ℤ :=
  if i = 1 ∨ i = 2 then -1 else 1

/-- Definitional unfolding of `altFoldPair`. -/
theorem altFoldPair_def (i : ℕ) :
    altFoldPair i = if i = 1 ∨ i = 2 then -1 else 1 := (rfl)

/-- Every value of `altFoldPair` lies in `{-1, 1}`. -/
theorem altFoldPair_mem (i : ℕ) : altFoldPair i = 1 ∨ altFoldPair i = -1 := by
  rw [altFoldPair_def]
  split_ifs <;> simp

private lemma altFoldPair_genEps_zero : genEps altFoldPair 0 = 0 := by
  have hd3 : genDPrime altFoldPair 3 = 0 := by
    have h01 : altFoldPair 0 ≠ altFoldPair 1 := by simp [altFoldPair_def]
    simpa [h01] using genDPrime_four_mul_add_three altFoldPair_mem 0
  have hq3 : genQ altFoldPair 3 = 1 := by
    have h := genQ_four_mul_add_three altFoldPair 0
    have h0 : altFoldPair 0 ≠ -1 := by simp [altFoldPair_def]
    simpa [h0] using h
  have hq4 : genQ altFoldPair 4 = 1 := by
    rw [show (4 : ℕ) = 2 * (2 * 1) by rfl, genQ_two_mul, genQ_two_mul]
    have h := genQ_four_mul_add_one (fun i ↦ altFoldPair (i + 1 + 1)) 0
    have h2 : altFoldPair (0 + 1 + 1) ≠ 1 := by simp [altFoldPair_def]
    simpa [h2] using h
  have hd4 : genDPrime altFoldPair 4 = 0 := by
    rw [genDPrime_def, genD_eq_sub altFoldPair (by omega : 2 ≤ 4), show (4 : ℕ) - 1 = 3 by rfl,
      hq4, hq3]
    simp
  simp [genEps_def, hd3, hd4]

/-- For `altFoldPair`, `genGSeq altFoldPair 2 = 0`. -/
theorem altFoldPair_gSeq_two : genGSeq altFoldPair 2 = 0 := by
  have hne : altFoldPair 0 ≠ altFoldPair 1 := by simp [altFoldPair_def]
  simpa [altFoldPair_genEps_zero] using genGSeq_three_mul_add_two_of_ne altFoldPair_mem hne 0

/-- **Sharpness of the `-4` lower bound**: `3 * genGSeq altFoldPair 2 - 2 * 2 = -4`. -/
theorem altFoldPair_discrepancy_two :
    3 * (genGSeq altFoldPair 2 : ℤ) - 2 * (2 : ℤ) = -4 := by
  rw [altFoldPair_gSeq_two]
  norm_num

/-! ### 5. General Inverse Sequence `genWSeq` and OEIS A091960 Counterexamples -/

private lemma genDPrime_const_one (m : ℕ) : genDPrime (fun _ ↦ 1) m = dPrime m := by
  rcases lt_trichotomy m 1 with hm0 | rfl | hm2
  · rcases Nat.lt_one_iff.mp hm0 with rfl
    simp
  · simp
  · rw [genDPrime_def, genD_eq_sub _ hm2, dPrime_def, dSeq_eq_sub hm2,
      genQ_const_one, genQ_const_one]

/-- Specializing `genWSeq` to the constant unfolding sequence `1^ω` recovers `wSeq`. -/
@[simp, grind =]
theorem genWSeq_const_one (n : ℕ) : genWSeq (fun _ ↦ 1) n = wSeq n := by
  have hd : genDPrime (fun _ ↦ 1) = dPrime := funext genDPrime_const_one
  rw [genWSeq_def, wSeq_def, hd]

private lemma genWSeq_eq_of_bounds (f : ℕ → ℤ) {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hle : m ≤ genEPrime f t) (hlt : t = 1 ∨ genEPrime f (t - 1) < m) : genWSeq f m = t := by
  have hm0 : m ≠ 0 := by omega
  rw [genWSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
  have hle' : InfiniteWord.runIndex (genDPrime f) m ≤ t :=
    (InfiniteWord.runIndex_le_iff (genDPrime f) m ht).mpr (by simpa [genEPrime_def] using hle)
  have hge' : t ≤ InfiniteWord.runIndex (genDPrime f) m := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact InfiniteWord.runIndex_pos (genDPrime f) m
    · rcases hlt with rfl | hlt
      · omega
      · have ht1 : 1 ≤ t - 1 := by omega
        have hlt1 : t - 1 < InfiniteWord.runIndex (genDPrime f) m :=
          (InfiniteWord.lt_runIndex_iff (genDPrime f) m ht1).mpr
            (by simpa [genEPrime_def] using hlt)
        omega
  exact le_antisymm hle' hge'

/-- At index `2`, `genWSeq f 2 = 2` when `f 0 = f 1` (`f : ℕ → {-1, 1}`). -/
theorem genWSeq_two_of_eq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) : genWSeq f 2 = 2 := by
  refine genWSeq_eq_of_bounds f (by omega) (by omega) ?_ (Or.inr ?_)
  · rw [show (2 : ℕ) = 3 * 0 + 2 by rfl, genEPrime_three_mul_add_two_of_eq hf h01]
  · simp [genEPrime_one_of_eq hf h01]

/-- Closed-form value `genWSeq f (4 * k + 2) = 3 * k + 2` when `f 0 = f 1`. -/
theorem genWSeq_four_mul_add_two_of_eq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genWSeq f (4 * k + 2) = 3 * k + 2 := by
  refine genWSeq_eq_of_bounds f (by omega) (by omega)
    (by rw [genEPrime_three_mul_add_two_of_eq hf h01]) ?_
  cases k with
  | zero => exact Or.inr (by simp [genEPrime_one_of_eq hf h01])
  | succ r =>
    refine Or.inr ?_
    rw [show 3 * (r + 1) + 2 - 1 = 3 * r + 4 by omega,
      genEPrime_three_mul_add_four_of_eq hf h01]
    omega

/-- Closed-form value `genWSeq f (4 * k + 3) = 3 * k + 3` when `f 0 = f 1`. -/
theorem genWSeq_four_mul_add_three_of_eq (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 = f 1) (k : ℕ) : genWSeq f (4 * k + 3) = 3 * k + 3 := by
  refine genWSeq_eq_of_bounds f (by omega) (by omega) ?_ (Or.inr ?_)
  · rw [genEPrime_three_mul_add_three_of_eq hf h01]
    have := genEps_le_one f k
    omega
  · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega, genEPrime_three_mul_add_two_of_eq hf h01]
    omega

/-- At index `2`, `genWSeq f 2 = 1` when `f 0 ≠ f 1` (`f : ℕ → {-1, 1}`). -/
theorem genWSeq_two_of_ne (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) : genWSeq f 2 = 1 := by
  refine genWSeq_eq_of_bounds f (by omega) le_rfl ?_ (Or.inl rfl)
  rw [show (1 : ℕ) = 3 * 0 + 1 by rfl, genEPrime_three_mul_add_one_of_ne hf h01]

/-- Closed-form value `genWSeq f (4 * k + 3) = 3 * k + 2` when `f 0 ≠ f 1`. -/
theorem genWSeq_four_mul_add_three_of_ne (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genWSeq f (4 * k + 3) = 3 * k + 2 := by
  refine genWSeq_eq_of_bounds f (by omega) (by omega) ?_ (Or.inr ?_)
  · rw [genEPrime_three_mul_add_two_of_ne hf h01]
    have := genEps_le_one f k
    omega
  · rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega, genEPrime_three_mul_add_one_of_ne hf h01]
    omega

/-- Closed-form value `genWSeq f (4 * k + 6) = 3 * k + 4` when `f 0 ≠ f 1`. -/
theorem genWSeq_four_mul_add_six_of_ne (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h01 : f 0 ≠ f 1) (k : ℕ) : genWSeq f (4 * k + 6) = 3 * k + 4 := by
  refine genWSeq_eq_of_bounds f (by omega) (by omega) ?_ (Or.inr ?_)
  · rw [show 3 * k + 4 = 3 * (k + 1) + 1 by ring, genEPrime_three_mul_add_one_of_ne hf h01]
    omega
  · rw [show 3 * k + 4 - 1 = 3 * k + 3 by omega, genEPrime_three_mul_add_three_of_ne hf h01]
    omega

/-- **Section 7 counterexample to OEIS A091960 (`f 0 ≠ f 1`)**: for `altFoldStep`,
`genWSeq altFoldStep (2 * 1) = 1 ≠ 2 = genWSeq altFoldStep 1 + genWSeq altFoldStep 1 % 2`. -/
theorem altFoldStep_wSeq_two_ne :
    genWSeq altFoldStep (2 * 1) ≠
      genWSeq altFoldStep (2 * 1 - 1) + genWSeq altFoldStep 1 % 2 := by
  have hne : altFoldStep 0 ≠ altFoldStep 1 := by simp [altFoldStep_def]
  have hw2 : genWSeq altFoldStep 2 = 1 := genWSeq_two_of_ne altFoldStep altFoldStep_mem hne
  simp [hw2]

/-- Unfolding instruction sequence `altFoldThird` (`-1` at index `2`, `1` elsewhere), satisfying
`f 0 = f 1 = 1` yet violating the OEIS A091960 recurrence at `n = 2`. -/
def altFoldThird (i : ℕ) : ℤ :=
  if i = 2 then -1 else 1

/-- Definitional unfolding of `altFoldThird`. -/
theorem altFoldThird_def (i : ℕ) : altFoldThird i = if i = 2 then -1 else 1 := (rfl)

/-- Every value of `altFoldThird` lies in `{-1, 1}`. -/
theorem altFoldThird_mem (i : ℕ) : altFoldThird i = 1 ∨ altFoldThird i = -1 := by
  rw [altFoldThird_def]
  split_ifs <;> simp

/-- At index `0`, `genEps altFoldThird 0 = 1`. -/
theorem altFoldThird_genEps_zero : genEps altFoldThird 0 = 1 := by
  have hd3 : genDPrime altFoldThird 3 = 1 := by
    have h01 : altFoldThird 0 = altFoldThird 1 := by simp [altFoldThird_def]
    simpa [h01] using genDPrime_four_mul_add_three altFoldThird_mem 0
  have hq3 : genQ altFoldThird 3 = 1 := by
    have h := genQ_four_mul_add_three altFoldThird 0
    have h0 : altFoldThird 0 ≠ -1 := by simp [altFoldThird_def]
    simpa [h0] using h
  have hq4 : genQ altFoldThird 4 = 1 := by
    rw [show (4 : ℕ) = 2 * (2 * 1) by rfl, genQ_two_mul, genQ_two_mul]
    have h := genQ_four_mul_add_one (fun i ↦ altFoldThird (i + 1 + 1)) 0
    have h2 : altFoldThird (0 + 1 + 1) ≠ 1 := by simp [altFoldThird_def]
    simpa [h2] using h
  have hd4 : genDPrime altFoldThird 4 = 0 := by
    rw [genDPrime_def, genD_eq_sub altFoldThird (by omega : 2 ≤ 4), show (4 : ℕ) - 1 = 3 by rfl,
      hq4, hq3]
    simp
  simp [genEps_def, hd3, hd4]

/-- **Section 7 counterexample to OEIS A091960 (`f 0 = f 1` regime)**: for `altFoldThird`
(`f 0 = f 1 = 1`), `genWSeq altFoldThird 4 = 4 ≠ 3 = genWSeq altFoldThird 3 +
genWSeq altFoldThird 2 % 2`. -/
theorem altFoldThird_wSeq_four_ne :
    genWSeq altFoldThird (2 * 2) ≠
      genWSeq altFoldThird (2 * 2 - 1) + genWSeq altFoldThird 2 % 2 := by
  have h01 : altFoldThird 0 = altFoldThird 1 := by simp [altFoldThird_def]
  have hw2 : genWSeq altFoldThird 2 = 2 := genWSeq_two_of_eq altFoldThird altFoldThird_mem h01
  have hw3 : genWSeq altFoldThird 3 = 3 :=
    genWSeq_four_mul_add_three_of_eq altFoldThird altFoldThird_mem h01 0
  have hw4 : genWSeq altFoldThird 4 = 4 := by
    refine genWSeq_eq_of_bounds altFoldThird (by omega) (by omega) ?_ (Or.inr ?_)
    · have h4 : genEPrime altFoldThird 4 = 4 := by
        simpa [altFoldThird_genEps_zero] using
          genEPrime_three_mul_add_four_of_eq altFoldThird_mem h01 0
      omega
    · have h3 : genEPrime altFoldThird 3 = 3 := by
        simpa [altFoldThird_genEps_zero] using
          genEPrime_three_mul_add_three_of_eq altFoldThird_mem h01 0
      change genEPrime altFoldThird 3 < 4
      omega
  simp [hw2, hw3, hw4]

end Papers.arxiv_2501_00784
