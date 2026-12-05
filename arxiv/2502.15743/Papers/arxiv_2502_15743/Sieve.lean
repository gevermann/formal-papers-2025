module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah D. Tillman, "How Prime Factors Form
   Fractals", arXiv:2502.15743 (v1), https://arxiv.org/abs/2502.15743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-!
# The Division-Free Prime and Factorization Sieve (Section 2)

Formalization of Section 2 ("The Sieve") of Micah D. Tillman, *How Prime Factors Form Fractals*
(`arXiv:2502.15743v1`), under standard Lean axioms.

## Main declarations

- `sieveStep`, `sieveSeqIter`, `sieveSeq`: division-free Step 2 sequence generator starting from
  `[0]`, concatenating `p` copies end-to-end and incrementing the final entry by `1`.
- `SieveRow`, `SieveTable`, `findNextHeader`, `sieveStepTable`, `runSieve`, `identifiedPrimes`,
  `readFactorization`: sieve table state, next-header selection (Step 1), row insertion
  (Step 3), full execution up to `m`, and prime factorization readout.
- `eratosthenes_selection_iff_prime`: Proposition 1 (general Eratosthenes elimination-to-primality
  implication on `{2, ..., m}`).
- `sieveSeqIter_pos_iff_dvd`, `runSieve_entry_pos_iff_dvd`: Proposition 2 (positive entries in
  row `p` mark all and only multiples of `p`).
- `identifiedPrimes_iff`: Lemma 3 (`p ∈ identifiedPrimes m ↔ p ≤ m ∧ p.Prime`).
- `sieveSeqIter_getElem_eq_padicValNat`, `runSieve_entry_eq_padicValNat`: Proposition 4 (entry
  at row `p`, column `n` equals `padicValNat p n` and `n.factorization p`).
- `readFactorization_runSieve`, `readFactorization_runSieve_prod`: Lemma 5 (column readout
  equals `n.factorization` and reconstructs `n`).
- `sieve_correct`: Theorem 6 (conjunction of Lemma 3 and Lemma 5).

## Source correspondence

- `primefactors.tex`, Section 2 ("The Sieve", lines 70–300):
  Steps 1–4 (`75-93`), table readout (`187-208`), Proposition 1 (`212-214`),
  Proposition 2 (`224-226`), Lemma 3 (`236-238`), Proposition 4 (`246-248`),
  Lemma 5 (`285-287`), Theorem 6 (`293-295`).
-/

public section

namespace Papers.arxiv_2502_15743

/-! ### Step 2 Sequence Generator -/

/-- Increment the final entry of a list of natural numbers by `1` (leaving `[]` unchanged). -/
@[expose] def incLast : List ℕ → List ℕ
  | [] => []
  | [x] => [x + 1]
  | x :: y :: xs => x :: incLast (y :: xs)

@[simp] theorem incLast_nil : incLast [] = [] := rfl
@[simp] theorem incLast_singleton (x : ℕ) : incLast [x] = [x + 1] := rfl
@[simp] theorem incLast_cons_cons (x y : ℕ) (xs : List ℕ) :
    incLast (x :: y :: xs) = x :: incLast (y :: xs) := rfl
@[simp] theorem incLast_length (xs : List ℕ) : (incLast xs).length = xs.length := by
  induction xs with
  | nil => rfl | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]

private theorem incLast_getElem_of_lt {xs : List ℕ} {i : ℕ} (hi : i + 1 < xs.length) :
    (incLast xs)[i]'(by rw [incLast_length]; omega) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases tl with
    | nil => simp at hi
    | cons _ _ =>
      cases i with
      | zero => rfl
      | succ k =>
        simp only [incLast_cons_cons, List.getElem_cons_succ]
        rw [List.length_cons, List.length_cons] at hi
        exact ih (by rw [List.length_cons]; omega)

private theorem incLast_getElem_last {xs : List ℕ} (hne : xs ≠ []) :
    (incLast xs)[xs.length - 1]'(by rw [incLast_length]; cases xs <;> simp at hne ⊢) =
      xs[xs.length - 1]'(by cases xs <;> simp at hne ⊢) + 1 := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons y rest =>
      simp only [incLast_cons_cons, List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
      exact ih (List.cons_ne_nil y rest)

private theorem replicate_flatten_length (p : ℕ) (xs : List ℕ) :
    (List.replicate p xs).flatten.length = p * xs.length := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem replicate_flatten_getElem {p : ℕ} {xs : List ℕ} (hxs : 0 < xs.length)
    {i : ℕ} (hi : i < p * xs.length) :
    (List.replicate p xs).flatten[i]'(by rw [replicate_flatten_length]; exact hi) =
      xs[i % xs.length]'(Nat.mod_lt i hxs) := by
  induction p generalizing i with
  | zero => simp at hi
  | succ p ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt]; congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (Nat.not_lt.mp hlt),
        ih (by rw [Nat.succ_mul] at hi; omega)]
      congr 1; exact (Nat.mod_eq_sub_mod (Nat.not_lt.mp hlt)).symm

/-- One iteration of Step 2: concatenate `p` copies of `xs` and increment the last entry. -/
@[expose] def sieveStep (xs : List ℕ) (p : ℕ) : List ℕ :=
  incLast (List.replicate p xs).flatten

theorem sieveStep_def (xs : List ℕ) (p : ℕ) :
    sieveStep xs p = incLast (List.replicate p xs).flatten := rfl
@[simp] theorem sieveStep_length (xs : List ℕ) (p : ℕ) :
    (sieveStep xs p).length = p * xs.length := by
  rw [sieveStep_def, incLast_length, replicate_flatten_length]

/-- Sequence produced after `j` iterations of Step 2 for base `p`, starting from `[0]`. -/
@[expose] def sieveSeqIter (p : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => sieveStep (sieveSeqIter p j) p

@[simp] theorem sieveSeqIter_zero (p : ℕ) : sieveSeqIter p 0 = [0] := rfl
@[simp] theorem sieveSeqIter_succ (p j : ℕ) :
    sieveSeqIter p (j + 1) = sieveStep (sieveSeqIter p j) p := rfl
theorem sieveSeqIter_length (p j : ℕ) : (sieveSeqIter p j).length = p ^ j := by
  induction j with
  | zero => simp | succ j ih => rw [sieveSeqIter_succ, sieveStep_length, ih, pow_succ']

private def sieveSeqLoop (p m : ℕ) : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | fuel + 1, xs => if m ≤ xs.length then xs else sieveSeqLoop p m fuel (sieveStep xs p)

/-- Step 2 integer sequence for header `p` and bound `m`: iterate `sieveStep` from `[0]`
until the list has at least `m` terms. -/
def sieveSeq (p m : ℕ) : List ℕ := sieveSeqLoop p m m [0]

private theorem sieveSeqLoop_exists_iter {p : ℕ} (hp : 1 < p) (m : ℕ) :
    ∀ (fuel k : ℕ), m ≤ (sieveSeqIter p k).length + fuel →
      ∃ j, sieveSeqLoop p m fuel (sieveSeqIter p k) = sieveSeqIter p j ∧
        m ≤ (sieveSeqIter p j).length
  | 0, k, h => ⟨k, rfl, by omega⟩
  | fuel + 1, k, h => by
    unfold sieveSeqLoop
    split_ifs with hlen
    · exact ⟨k, rfl, hlen⟩
    · have hlen_lt : (sieveSeqIter p k).length < m := Nat.not_le.mp hlen
      have hpos : 0 < (sieveSeqIter p k).length := by
        rw [sieveSeqIter_length]; exact Nat.one_le_pow k p (by omega)
      have hstep_len : (sieveSeqIter p k).length + 1 ≤ (sieveSeqIter p (k + 1)).length := by
        rw [sieveSeqIter_succ, sieveStep_length]; nlinarith
      exact sieveSeqLoop_exists_iter hp m fuel (k + 1) (by omega)

theorem sieveSeq_exists_iter {p : ℕ} (hp : 1 < p) (m : ℕ) :
    ∃ j, sieveSeq p m = sieveSeqIter p j ∧ m ≤ (sieveSeqIter p j).length :=
  sieveSeqLoop_exists_iter hp m m 0 (by simp)

theorem sieveSeq_length_ge {p : ℕ} (hp : 1 < p) (m : ℕ) : m ≤ (sieveSeq p m).length := by
  obtain ⟨j, hseq, hlen⟩ := sieveSeq_exists_iter hp m; rw [hseq]; exact hlen

/-! ### $p$-adic Valuation of `sieveSeqIter` and `sieveSeq` (Propositions 4 & 2) -/

private theorem padicValNat_of_lt_pow {p j r q : ℕ} (hp : 1 < p) (hr1 : 1 ≤ r) (hrj : r < p ^ j) :
    padicValNat p (q * p ^ j + r) = padicValNat p r := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  set k := multiplicity p r
  have hk_dvd : p ^ k ∣ r := (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mpr le_rfl
  have hk_not_dvd : ¬p ^ (k + 1) ∣ r := by
    rw [Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)]; omega
  have hk_lt_j : k < j :=
    (Nat.pow_lt_pow_iff_right hp).mp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hk_dvd) hrj)
  have hle1 : k ≤ multiplicity p (q * p ^ j + r) :=
    (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mp
      (dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) q) hk_dvd)
  have hlt2 : multiplicity p (q * p ^ j + r) < k + 1 := by
    by_contra hge
    have hge' : k + 1 ≤ multiplicity p (q * p ^ j + r) := by omega
    exact hk_not_dvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) q)).mp
      ((Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mpr hge'))
  omega

private theorem multiplicity_pos_iff_dvd {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    0 < multiplicity p n ↔ p ∣ n :=
  ⟨fun h ↦ by simpa using (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mpr h,
   fun h ↦ (Nat.pow_dvd_iff_le_multiplicity (by omega) (by omega)).mp (by rwa [pow_one])⟩

private theorem padicValNat_mul_pow_of_lt {p j o : ℕ} (hp : 1 < p) (ho1 : 1 ≤ o) (hop : o < p) :
    padicValNat p (o * p ^ j) = j := by
  rw [Nat.padicValNat_def, mul_comm, multiplicity_base_pow_mul hp (by omega) j]
  have h0 : multiplicity p o = 0 := by
    by_contra hne
    exact Nat.not_dvd_of_pos_of_lt (by omega) hop
      ((multiplicity_pos_iff_dvd hp ho1).mp (Nat.one_le_iff_ne_zero.mpr hne))
  omega

/-- **Proposition 4** (`primefactors.tex:246-248`, sequence form): after `j` iterations of Step 2
for `p > 1`, the `n`-th entry (`1 ≤ n ≤ p ^ j`) equals `padicValNat p n`. -/
theorem sieveSeqIter_getElem_eq_padicValNat {p : ℕ} (hp : 1 < p) (j : ℕ) {n : ℕ}
    (hn1 : 1 ≤ n) (hnj : n ≤ p ^ j) :
    (sieveSeqIter p j)[n - 1]'(by rw [sieveSeqIter_length]; omega) = padicValNat p n := by
  induction j generalizing n with
  | zero => have : n = 1 := by simp at hnj; omega
            subst this; simp [Nat.padicValNat_def]
  | succ j ih =>
    have hlen_j : (sieveSeqIter p j).length = p ^ j := sieveSeqIter_length p j
    have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p (by omega)
    have hpj1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow (j + 1) p (by omega)
    have hpos_j : 0 < (sieveSeqIter p j).length := by rw [hlen_j]; exact hpj
    have hrep_len : (List.replicate p (sieveSeqIter p j)).flatten.length = p ^ (j + 1) := by
      rw [replicate_flatten_length, hlen_j, pow_succ']
    by_cases hlast : n = p ^ (j + 1)
    · subst hlast
      have hne : (List.replicate p (sieveSeqIter p j)).flatten ≠ [] := fun hnil ↦ by
        rw [hnil, List.length_nil] at hrep_len; omega
      simp only [sieveSeqIter_succ, sieveStep_def]
      have h1 := incLast_getElem_last hne; simp only [hrep_len] at h1
      rw [h1, replicate_flatten_getElem hpos_j (by rw [hlen_j, ← pow_succ']; omega)]
      have hmod : (p ^ (j + 1) - 1) % (sieveSeqIter p j).length = p ^ j - 1 := by
        rw [hlen_j]
        have hdecomp : p ^ (j + 1) - 1 = p ^ j * (p - 1) + (p ^ j - 1) := by
          have hpow : (p - 1 + 1) * p ^ j = p ^ (j + 1) := by
            rw [Nat.sub_add_cancel (by omega), pow_succ']
          rw [Nat.add_mul, one_mul, mul_comm (p - 1)] at hpow; omega
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hget : (sieveSeqIter p j)[(p ^ (j + 1) - 1) % (sieveSeqIter p j).length]'(
          Nat.mod_lt _ hpos_j) = (sieveSeqIter p j)[p ^ j - 1]'(by rw [hlen_j]; omega) := by
        simp only [hmod]
      rw [hget, ih hpj le_rfl, Nat.padicValNat_def, multiplicity_base_pow hp j,
        Nat.padicValNat_def, multiplicity_base_pow hp (j + 1)]
    · have hn_lt : n < p ^ (j + 1) := lt_of_le_of_ne hnj hlast
      simp only [sieveSeqIter_succ, sieveStep_def]
      rw [incLast_getElem_of_lt (by rw [hrep_len]; omega),
        replicate_flatten_getElem hpos_j (by rw [hlen_j, ← pow_succ']; omega)]
      set q := (n - 1) / p ^ j; set rem := (n - 1) % p ^ j
      have hmod_lt : rem < p ^ j := Nat.mod_lt (n - 1) hpj
      have hget : (sieveSeqIter p j)[(n - 1) % (sieveSeqIter p j).length]'(
          Nat.mod_lt _ hpos_j) = (sieveSeqIter p j)[(rem + 1) - 1]'(by rw [hlen_j]; omega) := by
        simp only [hlen_j, rem, Nat.add_sub_cancel]
      rw [hget, ih (Nat.le_add_left 1 rem) (by omega)]
      have hdiv : p ^ j * q + rem = n - 1 := Nat.div_add_mod (n - 1) (p ^ j)
      have hq_lt : q < p := (Nat.div_lt_iff_lt_mul hpj).mpr (by rw [← pow_succ']; omega)
      by_cases hrem_last : rem + 1 = p ^ j
      · have hn_eq : n = (q + 1) * p ^ j := by
          have : p ^ j * q + (rem + 1) = n := by omega
          rw [← this, hrem_last, Nat.succ_mul, mul_comm q (p ^ j)]
        have hq1_lt : q + 1 < p := by
          by_contra hge; have : q + 1 = p := by omega
          rw [this, ← pow_succ'] at hn_eq; exact hlast hn_eq
        rw [hrem_last, hn_eq, padicValNat_mul_pow_of_lt hp (Nat.le_add_left 1 q) hq1_lt,
          Nat.padicValNat_def, multiplicity_base_pow hp j]
      · have hn_eq : n = q * p ^ j + (rem + 1) := by rw [mul_comm q (p ^ j), ← add_assoc]; omega
        rw [hn_eq, padicValNat_of_lt_pow hp (Nat.le_add_left 1 rem) (by omega)]

/-- **Proposition 4** (`primefactors.tex:246-248`, prime factorization form): when `p` is prime,
the `n`-th entry of `sieveSeqIter p j` (`1 ≤ n ≤ p ^ j`) equals `n.factorization p`. -/
theorem sieveSeqIter_getElem_eq_factorization {p : ℕ} (hp : p.Prime) (j : ℕ) {n : ℕ}
    (hn1 : 1 ≤ n) (hnj : n ≤ p ^ j) :
    (sieveSeqIter p j)[n - 1]'(by rw [sieveSeqIter_length]; omega) = n.factorization p := by
  rw [sieveSeqIter_getElem_eq_padicValNat hp.one_lt j hn1 hnj,
    Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

/-- **Proposition 2** (`primefactors.tex:224-226`, sequence form): for `1 < p`, the `n`-th entry
of `sieveSeqIter p j` (`1 ≤ n ≤ p ^ j`) is positive iff `p ∣ n`. -/
theorem sieveSeqIter_pos_iff_dvd {p : ℕ} (hp : 1 < p) (j : ℕ) {n : ℕ}
    (hn1 : 1 ≤ n) (hnj : n ≤ p ^ j) :
    0 < (sieveSeqIter p j)[n - 1]'(by rw [sieveSeqIter_length]; omega) ↔ p ∣ n := by
  rw [sieveSeqIter_getElem_eq_padicValNat hp j hn1 hnj, Nat.padicValNat_def]
  exact multiplicity_pos_iff_dvd hp hn1

theorem sieveSeq_getD_eq_padicValNat {p : ℕ} (hp : 1 < p) (m : ℕ) {n : ℕ}
    (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    (sieveSeq p m).getD (n - 1) 0 = padicValNat p n := by
  obtain ⟨j, hseq, hlen⟩ := sieveSeq_exists_iter hp m
  rw [sieveSeqIter_length] at hlen
  have hlt_len : n - 1 < (sieveSeqIter p j).length := by rw [sieveSeqIter_length]; omega
  rw [hseq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, Option.getD_some]
  exact sieveSeqIter_getElem_eq_padicValNat hp j hn1 (le_trans hnm hlen)

/-! ### Table Construction and Execution -/

/-- A row of the sieve table with leftmost header `header` and column entries `entries`. -/
structure SieveRow where
  /-- Leftmost row header (prime candidate selected in Step 1). -/
  header : ℕ
  /-- Sequence entries placed in columns `1, 2, ..., m` to the right of `header`. -/
  entries : List ℕ
  deriving DecidableEq, Repr
/-- The entry in row `r` at column `n` (`1`-indexed; `0` if out of range). -/
@[expose] def SieveRow.entryAt (r : SieveRow) (n : ℕ) : ℕ := r.entries.getD (n - 1) 0
@[simp] theorem SieveRow.entryAt_apply (r : SieveRow) (n : ℕ) :
    r.entryAt n = r.entries.getD (n - 1) 0 := rfl
/-- The sieve table with column headers `1, 2, ..., bound` and rows `rows`. -/
structure SieveTable where
  /-- Largest column header `m` in the top row of the table. -/
  bound : ℕ
  /-- Accumulated rows of the table, ordered from top to bottom. -/
  rows : List SieveRow
  deriving DecidableEq, Repr
/-- The entry in `t` at row header `p` and column `n` (`0` if absent). -/
@[expose] def SieveTable.entry (t : SieveTable) (p n : ℕ) : ℕ :=
  match t.rows.find? (fun r ↦ r.header == p) with | some r => r.entryAt n | none => 0
theorem SieveTable.entry_def (t : SieveTable) (p n : ℕ) : t.entry p n =
    match t.rows.find? (fun r ↦ r.header == p) with | some r => r.entryAt n | none => 0 := rfl

/-- Step 1 of the sieve: smallest column header `c ∈ {2, ..., t.bound}` whose column entries
in all existing rows of `t` are `0`. -/
@[expose] def findNextHeader (t : SieveTable) : Option ℕ :=
  (List.range' 2 (t.bound - 1)).find? (fun c ↦ t.rows.all (fun r ↦ r.entryAt c == 0))
theorem findNextHeader_def (t : SieveTable) : findNextHeader t =
    (List.range' 2 (t.bound - 1)).find? (fun c ↦ t.rows.all (fun r ↦ r.entryAt c == 0)) := rfl

/-- Execute one iteration (Steps 1–3) of the sieve on `t`, returning `none` at termination. -/
@[expose] def sieveStepTable (t : SieveTable) : Option SieveTable :=
  match findNextHeader t with
  | none => none
  | some p => some ⟨t.bound, t.rows ++ [⟨p, (sieveSeq p t.bound).take t.bound⟩]⟩
theorem sieveStepTable_def (t : SieveTable) : sieveStepTable t = match findNextHeader t with
    | none => none
    | some p => some ⟨t.bound, t.rows ++ [⟨p, (sieveSeq p t.bound).take t.bound⟩]⟩ := rfl

private def runSieveLoop : ℕ → SieveTable → SieveTable
  | 0, t => t
  | fuel + 1, t =>
    match sieveStepTable t with | none => t | some t' => runSieveLoop fuel t'

/-- Run the sieve to completion on the initial table with column headers `1, ..., m`. -/
def runSieve (m : ℕ) : SieveTable := runSieveLoop m ⟨m, []⟩

/-- The list of row headers placed in the leftmost column of `runSieve m`. -/
@[expose] def identifiedPrimes (m : ℕ) : List ℕ := (runSieve m).rows.map SieveRow.header
theorem identifiedPrimes_def (m : ℕ) :
    identifiedPrimes m = (runSieve m).rows.map SieveRow.header := rfl

/-- Read the prime factorization of `n` from column `n` of table `t`: for each row `r` with
positive entry `x` in column `n`, include `r.header ^ x`. -/
@[expose] noncomputable def readFactorization (t : SieveTable) (n : ℕ) : ℕ →₀ ℕ :=
  t.rows.foldl (fun acc r ↦ acc + Finsupp.single r.header (r.entryAt n)) 0
theorem readFactorization_def (t : SieveTable) (n : ℕ) : readFactorization t n =
    t.rows.foldl (fun acc r ↦ acc + Finsupp.single r.header (r.entryAt n)) 0 := rfl

/-! ### Table Invariants and Main Theorems (Propositions 1, 2, 4; Lemmas 3, 5; Theorem 6) -/

private theorem pairwise_lt_range' (s n : ℕ) : (List.range' s n).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun x hx ↦ by rw [List.mem_range'] at hx; omega, ih (s + 1)⟩

private theorem pairwise_lt_length_le :
    ∀ (l : List ℕ) (lo hi : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) →
      l.length ≤ hi + 1 - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: tl, lo, hi, hpair, hbound => by
    have hcons := List.pairwise_cons.mp hpair
    rcases hbound a (by simp) with ⟨hloa, hahi⟩
    have ih := pairwise_lt_length_le tl (a + 1) hi hcons.2 fun x hx ↦
      ⟨by have := hcons.1 x hx; omega, (hbound x (List.mem_cons_of_mem a hx)).2⟩
    simp only [List.length_cons]; omega

private structure ValidSieveTable (m : ℕ) (t : SieveTable) : Prop where
  bound_eq : t.bound = m
  headers_range : ∀ r ∈ t.rows, 2 ≤ r.header ∧ r.header ≤ m
  headers_sorted : (t.rows.map SieveRow.header).Pairwise (· < ·)
  entries_in : ∀ r ∈ t.rows, ∀ n, 1 ≤ n → n ≤ m → r.entryAt n = padicValNat r.header n
  prev_covered : ∀ r ∈ t.rows, ∀ c, 2 ≤ c → c < r.header →
    ∃ r' ∈ t.rows, r'.header < r.header ∧ 0 < r'.entryAt c
  no_earlier_div : ∀ r₁ ∈ t.rows, ∀ r₂ ∈ t.rows, r₁.header < r₂.header →
    r₁.entryAt r₂.header = 0

private theorem validSieveTable_init (m : ℕ) : ValidSieveTable m ⟨m, []⟩ :=
  ⟨rfl, by simp, List.Pairwise.nil, by simp, by simp, by simp⟩

private theorem sieveStepTable_eq_some_iff (t t' : SieveTable) :
    sieveStepTable t = some t' ↔
      ∃ p, findNextHeader t = some p ∧
        t' = ⟨t.bound, t.rows ++ [⟨p, (sieveSeq p t.bound).take t.bound⟩]⟩ := by
  rw [sieveStepTable_def]; cases findNextHeader t <;> simp [eq_comm]

private theorem validSieveTable_step {m : ℕ} {t t' : SieveTable} (ht : ValidSieveTable m t)
    (hstep : sieveStepTable t = some t') : ValidSieveTable m t' := by
  obtain ⟨p, hfind, rfl⟩ := (sieveStepTable_eq_some_iff t t').mp hstep
  rw [findNextHeader_def, List.find?_eq_some_iff_append] at hfind
  rcases hfind with ⟨hp_all, l₁, l₂, hrange_eq, hnot⟩
  have hp_mem : p ∈ List.range' 2 (t.bound - 1) := by rw [hrange_eq]; simp
  rw [List.mem_range', ht.bound_eq] at hp_mem
  rcases hp_mem with ⟨ip, hip, rfl⟩
  have hp_range : 2 ≤ 2 + 1 * ip ∧ 2 + 1 * ip ≤ m := ⟨by omega, by omega⟩
  have hp_zero : ∀ r ∈ t.rows, r.entryAt (2 + 1 * ip) = 0 := fun r hr ↦ by
    simpa using List.all_eq_true.mp hp_all r hr
  have hc_lt : ∀ c, 2 ≤ c → c < 2 + 1 * ip → ∃ r ∈ t.rows, 0 < r.entryAt c := by
    intro c hc2 hcp
    have hc_mem : c ∈ List.range' 2 (t.bound - 1) := by
      rw [List.mem_range', ht.bound_eq]; exact ⟨c - 2, by omega, by omega⟩
    rw [hrange_eq, List.mem_append, List.mem_cons] at hc_mem
    rcases hc_mem with hc1 | rfl | hc2'
    · have hfalse : ∃ r ∈ t.rows, r.entryAt c ≠ 0 := by have := hnot c hc1; simpa using this
      rcases hfalse with ⟨r, hr, hne⟩; exact ⟨r, hr, Nat.pos_of_ne_zero hne⟩
    · exact absurd hcp (lt_irrefl _)
    · have hpairs := pairwise_lt_range' 2 (t.bound - 1)
      rw [hrange_eq, List.pairwise_append] at hpairs
      have := (List.pairwise_cons.mp hpairs.2.1).1 c hc2'; omega
  have hr_lt_p : ∀ r ∈ t.rows, r.header < 2 + 1 * ip := by
    intro r hr; by_contra hge
    have hp_le : 2 + 1 * ip ≤ r.header := Nat.not_lt.mp hge
    by_cases heq : 2 + 1 * ip = r.header
    · have h1 := hp_zero r hr; rw [heq] at h1
      have hr_gt1 : 1 < r.header := by have := (ht.headers_range r hr).1; omega
      have h2 := ht.entries_in r hr r.header (by omega) (ht.headers_range r hr).2
      rw [h1, Nat.padicValNat_def, Nat.multiplicity_self hr_gt1] at h2; omega
    · obtain ⟨r', hr', _, hpos⟩ := ht.prev_covered r hr (2 + 1 * ip) hp_range.1 (by omega)
      have := hp_zero r' hr'; omega
  let newRow : SieveRow := ⟨2 + 1 * ip, (sieveSeq (2 + 1 * ip) t.bound).take t.bound⟩
  have hnew_in : ∀ n, 1 ≤ n → n ≤ m → newRow.entryAt n = padicValNat (2 + 1 * ip) n := by
    intro n hn1 hnm; simp only [newRow, SieveRow.entryAt_apply, ht.bound_eq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), ← List.getD_eq_getElem?_getD]
    exact sieveSeq_getD_eq_padicValNat (by omega) m hn1 hnm
  refine ⟨ht.bound_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ht.headers_range r hr
    · exact hp_range
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨ht.headers_sorted, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_map] at hx; rw [List.mem_singleton] at hy
    rcases hx with ⟨r, hr, rfl⟩; subst hy; exact hr_lt_p r hr
  · intro r hr n hn1 hnm; simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ht.entries_in r hr n hn1 hnm
    · exact hnew_in n hn1 hnm
  · intro r hr c hc2 hcr; simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨r', hr', hlt', hpos'⟩ := ht.prev_covered r hr c hc2 hcr
      exact ⟨r', List.mem_append_left _ hr', hlt', hpos'⟩
    · obtain ⟨r', hr', hpos'⟩ := hc_lt c hc2 hcr
      exact ⟨r', List.mem_append_left _ hr', hr_lt_p r' hr', hpos'⟩
  · intro r₁ hr₁ r₂ hr₂ hlt; simp only [List.mem_append, List.mem_singleton] at hr₁ hr₂
    rcases hr₁ with hr₁ | rfl <;> rcases hr₂ with hr₂ | rfl
    · exact ht.no_earlier_div r₁ hr₁ r₂ hr₂ hlt
    · exact hp_zero r₁ hr₁
    · have := hr_lt_p r₂ hr₂; dsimp only at hlt; omega
    · dsimp only at hlt; omega

private theorem runSieveLoop_valid {m : ℕ} :
    ∀ (fuel : ℕ) (t : SieveTable), ValidSieveTable m t →
      ValidSieveTable m (runSieveLoop fuel t) ∧
        (findNextHeader (runSieveLoop fuel t) = none ∨
          t.rows.length + fuel ≤ (runSieveLoop fuel t).rows.length)
  | 0, t, ht => ⟨ht, Or.inr (by unfold runSieveLoop; omega)⟩
  | fuel + 1, t, ht => by
    unfold runSieveLoop
    cases hstep : sieveStepTable t with
    | none =>
      refine ⟨ht, Or.inl ?_⟩
      rw [sieveStepTable_def] at hstep
      cases hfind : findNextHeader t with
      | none => rfl | some p => rw [hfind] at hstep; simp at hstep
    | some t' =>
      dsimp only
      obtain ⟨p, _, rfl⟩ := (sieveStepTable_eq_some_iff t t').mp hstep
      obtain ⟨hfin, hdone⟩ := runSieveLoop_valid fuel _ (validSieveTable_step ht hstep)
      exact ⟨hfin, hdone.imp_right (fun h ↦ by simp at h; omega)⟩
private theorem runSieve_valid (m : ℕ) : ValidSieveTable m (runSieve m) :=
  (runSieveLoop_valid m ⟨m, []⟩ (validSieveTable_init m)).1
private theorem runSieve_complete (m : ℕ) : findNextHeader (runSieve m) = none := by
  have hval := runSieve_valid m
  rcases (runSieveLoop_valid m ⟨m, []⟩ (validSieveTable_init m)).2 with hnone | hlen
  · exact hnone
  · have hbound := pairwise_lt_length_le ((runSieve m).rows.map SieveRow.header) 2 m
      hval.headers_sorted fun x hx ↦ by
        rw [List.mem_map] at hx; rcases hx with ⟨r, hr, rfl⟩; exact hval.headers_range r hr
    rw [List.length_map] at hbound; change [].length + m ≤ (runSieve m).rows.length at hlen
    by_cases hm : m = 0
    · subst hm; rw [findNextHeader_def, hval.bound_eq]; simp
    · omega
private theorem runSieve_all_covered (m : ℕ) {c : ℕ} (hc2 : 2 ≤ c) (hcm : c ≤ m) :
    ∃ r ∈ (runSieve m).rows, 0 < r.entryAt c := by
  have hnone := runSieve_complete m; have hval := runSieve_valid m
  rw [findNextHeader_def, List.find?_eq_none] at hnone
  have hnot := hnone c (by rw [List.mem_range', hval.bound_eq]; exact ⟨c - 2, by omega, by omega⟩)
  simp only [List.all_eq_true, beq_iff_eq, not_forall] at hnot
  rcases hnot with ⟨r, hr, hne⟩; exact ⟨r, hr, Nat.pos_of_ne_zero hne⟩
private theorem find?_row_of_mem {rows : List SieveRow} (hnodup : (rows.map SieveRow.header).Nodup)
    {r : SieveRow} (hr : r ∈ rows) :
    rows.find? (fun r' ↦ r'.header == r.header) = some r := by
  induction rows with
  | nil => simp at hr
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup; simp only [List.find?_cons]
    rcases List.mem_cons.mp hr with rfl | htl
    · simp
    · have hne : hd.header ≠ r.header := fun heq ↦ hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_eq_false_iff_ne.mpr hne, ih hnodup.2 htl]
private theorem find?_row_of_not_mem {rows : List SieveRow} {p : ℕ}
    (hnot : ∀ r ∈ rows, r.header ≠ p) : rows.find? (fun r ↦ r.header == p) = none := by
  rw [List.find?_eq_none]; intro r hr; simp [hnot r hr]
private theorem runSieve_entry_of_row {m : ℕ} {r : SieveRow} (hr : r ∈ (runSieve m).rows) (n : ℕ) :
    (runSieve m).entry r.header n = r.entryAt n := by
  rw [SieveTable.entry_def, find?_row_of_mem (runSieve_valid m).headers_sorted.nodup hr]
private theorem runSieve_entry_of_not_identified {m p : ℕ} (hp : p ∉ identifiedPrimes m) (n : ℕ) :
    (runSieve m).entry p n = 0 := by
  rw [SieveTable.entry_def, find?_row_of_not_mem]
  intro r hr heq; apply hp; rw [identifiedPrimes_def, List.mem_map]; exact ⟨r, hr, heq⟩

/-- **Proposition 2** (`primefactors.tex:224-226`, table form): for every header `p` identified by
the sieve up to `m`, the positive entries in row `p` mark all and only the multiples of `p` in
`{1, ..., m}`. -/
theorem runSieve_entry_pos_iff_dvd {m p n : ℕ} (hp : p ∈ identifiedPrimes m)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    0 < (runSieve m).entry p n ↔ p ∣ n := by
  rw [identifiedPrimes_def, List.mem_map] at hp; rcases hp with ⟨r, hr, rfl⟩
  have hval := runSieve_valid m
  rw [runSieve_entry_of_row hr n, hval.entries_in r hr n hn1 hnm, Nat.padicValNat_def]
  exact multiplicity_pos_iff_dvd (by have := (hval.headers_range r hr).1; omega) hn1

/-- **Proposition 1** (`primefactors.tex:212-214`): any selection `selected` of integers in
`{2, ..., m}` that selects `n` if and only if `n` is not a multiple of any smaller selected
number selects all and only the primes `p ≤ m`. -/
theorem eratosthenes_selection_iff_prime (m : ℕ) (selected : List ℕ)
    (hsub : ∀ p ∈ selected, 2 ≤ p ∧ p ≤ m)
    (herat : ∀ n, 2 ≤ n → n ≤ m → (n ∈ selected ↔ ∀ p ∈ selected, p < n → ¬p ∣ n)) :
    ∀ p, p ∈ selected ↔ p ≤ m ∧ p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp2 : p < 2
    · exact ⟨fun h ↦ by have := (hsub p h).1; omega, fun ⟨_, hp⟩ ↦ by have := hp.two_le; omega⟩
    · by_cases hpm : m < p
      · exact ⟨fun h ↦ by have := (hsub p h).2; omega, fun ⟨h, _⟩ ↦ by omega⟩
      · have hp_range : 2 ≤ p ∧ p ≤ m := ⟨by omega, by omega⟩
        rw [herat p hp_range.1 hp_range.2]
        refine ⟨fun hnodvd ↦ ⟨hp_range.2, ?_⟩, fun ⟨_, hprime⟩ q hq_mem hq_lt hq_dvd ↦ ?_⟩
        · by_contra hnot_prime
          have hmin_le : p.minFac ≤ p := Nat.minFac_le (by omega)
          have hmin_lt : p.minFac < p := lt_of_le_of_ne hmin_le fun heq ↦
            hnot_prime (Nat.prime_def_minFac.mpr ⟨hp_range.1, heq⟩)
          have hmin_mem : p.minFac ∈ selected :=
            (ih p.minFac hmin_lt).mpr ⟨le_trans hmin_le hp_range.2, Nat.minFac_prime (by omega)⟩
          exact hnodvd p.minFac hmin_mem hmin_lt (Nat.minFac_dvd p)
        · have hq_prime : q.Prime := ((ih q hq_lt).mp hq_mem).2
          rcases hprime.eq_one_or_self_of_dvd q hq_dvd with rfl | rfl
          · exact Nat.not_prime_one hq_prime
          · omega

/-- **Lemma 3** (`primefactors.tex:236-238`): the sieve up to `m` identifies all and only the
primes `p ≤ m`. -/
theorem identifiedPrimes_iff (m p : ℕ) : p ∈ identifiedPrimes m ↔ p ≤ m ∧ p.Prime := by
  have hval := runSieve_valid m
  apply eratosthenes_selection_iff_prime m (identifiedPrimes m)
  · intro q hq; rw [identifiedPrimes_def, List.mem_map] at hq
    rcases hq with ⟨r, hr, rfl⟩; exact hval.headers_range r hr
  · intro n hn2 hnm
    refine ⟨fun hn_mem q hq_mem hq_lt hq_dvd ↦ ?_, fun hnodvd ↦ ?_⟩
    · rw [identifiedPrimes_def, List.mem_map] at hn_mem hq_mem
      rcases hn_mem with ⟨r₂, hr₂, rfl⟩; rcases hq_mem with ⟨r₁, hr₁, rfl⟩
      have hzero := hval.no_earlier_div r₁ hr₁ r₂ hr₂ hq_lt
      have hpos := (runSieve_entry_pos_iff_dvd
        (by rw [identifiedPrimes_def, List.mem_map]; exact ⟨r₁, hr₁, rfl⟩)
        (by omega) hnm).mpr hq_dvd
      rw [runSieve_entry_of_row hr₁ r₂.header] at hpos; omega
    · obtain ⟨r, hr, hpos⟩ := runSieve_all_covered m hn2 hnm
      have hr_mem : r.header ∈ identifiedPrimes m := by
        rw [identifiedPrimes_def, List.mem_map]; exact ⟨r, hr, rfl⟩
      have hdvd : r.header ∣ n := (runSieve_entry_pos_iff_dvd hr_mem (by omega) hnm).mp
        (by rw [runSieve_entry_of_row hr n]; exact hpos)
      have hle : r.header ≤ n := Nat.le_of_dvd (by omega) hdvd
      by_cases heq : r.header = n
      · rw [← heq]; exact hr_mem
      · exact absurd hdvd (hnodvd r.header hr_mem (lt_of_le_of_ne hle heq))

/-- **Proposition 4** (`primefactors.tex:246-248`, table form): for prime `p ≤ m` and
`1 ≤ n ≤ m`, the entry at row `p`, column `n` of `runSieve m` equals `padicValNat p n`. -/
theorem runSieve_entry_eq_padicValNat {m p n : ℕ} (hp : p.Prime) (hpm : p ≤ m)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) : (runSieve m).entry p n = padicValNat p n := by
  have hp_mem : p ∈ identifiedPrimes m := (identifiedPrimes_iff m p).mpr ⟨hpm, hp⟩
  rw [identifiedPrimes_def, List.mem_map] at hp_mem; rcases hp_mem with ⟨r, hr, rfl⟩
  rw [runSieve_entry_of_row hr n]; exact (runSieve_valid m).entries_in r hr n hn1 hnm

/-- **Proposition 4** (`primefactors.tex:246-248`, factorization form): for prime `p ≤ m` and
`1 ≤ n ≤ m`, the entry at row `p`, column `n` of `runSieve m` equals `n.factorization p`. -/
theorem runSieve_entry_eq_factorization {m p n : ℕ} (hp : p.Prime) (hpm : p ≤ m)
    (hn1 : 1 ≤ n) (hnm : n ≤ m) : (runSieve m).entry p n = n.factorization p := by
  rw [runSieve_entry_eq_padicValNat hp hpm hn1 hnm,
    Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

private theorem foldl_single_apply (n p : ℕ) :
    ∀ (rows : List SieveRow) (acc : ℕ →₀ ℕ),
      (rows.map SieveRow.header).Nodup →
      (rows.foldl (fun a r ↦ a + Finsupp.single r.header (r.entryAt n)) acc) p =
        acc p + match rows.find? (fun r ↦ r.header == p) with
          | some r => r.entryAt n | none => 0
  | [], acc, _ => by simp
  | r :: tl, acc, hnodup => by
    rw [List.map_cons, List.nodup_cons] at hnodup; simp only [List.foldl_cons, List.find?_cons]
    rw [foldl_single_apply n p tl _ hnodup.2]; simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases heq : r.header = p
    · subst heq
      have hnone : tl.find? (fun r' ↦ r'.header == r.header) = none :=
        find?_row_of_not_mem (fun r' hr' h' ↦ hnodup.1 (h' ▸ List.mem_map_of_mem hr'))
      simp [hnone]
    · simp [beq_eq_false_iff_ne.mpr heq, heq]

private theorem readFactorization_apply_eq_entry {m : ℕ} (n p : ℕ) :
    readFactorization (runSieve m) n p = (runSieve m).entry p n := by
  rw [readFactorization_def, SieveTable.entry_def,
    foldl_single_apply n p (runSieve m).rows 0 (runSieve_valid m).headers_sorted.nodup]; simp

/-- **Lemma 5** (`primefactors.tex:285-287`, factorization equality): for `1 < n ≤ m`, reading
column `n` of `runSieve m` yields `n.factorization`. -/
theorem readFactorization_runSieve {m n : ℕ} (hn1 : 1 < n) (hnm : n ≤ m) :
    readFactorization (runSieve m) n = n.factorization := by
  ext p; rw [readFactorization_apply_eq_entry n p]
  by_cases hprime : p.Prime
  · by_cases hpm : p ≤ m
    · exact runSieve_entry_eq_factorization hprime hpm (by omega) hnm
    · rw [runSieve_entry_of_not_identified (by rw [identifiedPrimes_iff]; omega) n]
      exact (Nat.factorization_eq_zero_of_lt (by omega)).symm
  · rw [runSieve_entry_of_not_identified (by rw [identifiedPrimes_iff]; tauto) n]
    exact (Nat.factorization_eq_zero_of_not_prime n hprime).symm

/-- **Lemma 5** (`primefactors.tex:285-287`, product reconstruction): for `1 < n ≤ m`, taking
`∏ p ^ x` over the positive entries `x` in column `n` of `runSieve m` reconstructs `n`. -/
theorem readFactorization_runSieve_prod {m n : ℕ} (hn1 : 1 < n) (hnm : n ≤ m) :
    (readFactorization (runSieve m) n).prod (· ^ ·) = n := by
  rw [readFactorization_runSieve hn1 hnm]; exact Nat.prod_factorization_pow_eq_self (by omega)

/-- **Theorem 6** (`primefactors.tex:293-295`): the sieve up to `m` identifies all and only the
primes `p ≤ m` and provides the prime factorization of every integer `1 < n ≤ m`. -/
theorem sieve_correct (m : ℕ) :
    (∀ p, p ∈ identifiedPrimes m ↔ p ≤ m ∧ p.Prime) ∧
      (∀ n, 1 < n → n ≤ m →
        readFactorization (runSieve m) n = n.factorization ∧
          (readFactorization (runSieve m) n).prod (· ^ ·) = n) :=
  ⟨identifiedPrimes_iff m, fun _ hn1 hnm ↦
    ⟨readFactorization_runSieve hn1 hnm, readFactorization_runSieve_prod hn1 hnm⟩⟩

end Papers.arxiv_2502_15743
