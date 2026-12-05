module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.Types
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Pure Inductive Data Types and Lazy Stream Computation: Sections 1.4 and 1.5

This module formalizes the generic inductive list (`List(A)`, `nil`, `cons`, `concat`) of
`arXiv:2505.20848` §1.4 (`main.tex:607–649`) and Turner's lazy co-inductive affine filter-network
sieve of Eratosthenes (`AIntStream`, `intsfm`, `intsfm2`, `filter`, `sieve`, `primesN`, `print2k`,
`main_sa`) of §1.5 (`main.tex:650–760`).

## Main definitions

- `Papers.arxiv_2505_20848.ListSessionState`, `ListAction`, `listConcatLTS`: Demand-driven
  session-calculus LTS for generic linear `concat<A>(a, b, ab)`.
- `Papers.arxiv_2505_20848.intsfm`, `intsfm2`, `streamFilter`, `sieveAt`, `primesN`:
  Co-inductive stream producers and Turner's filter network sieve (`main.tex:665–734`).
- `Papers.arxiv_2505_20848.Print2kState`, `Print2kLabel`, `print2kLTS`: Operational LTS for
  `print2k` and `main_sa` (`main.tex:736–760`), including affine disposal `drop il`.

## Main results

- `Papers.arxiv_2505_20848.listTy_unfold`: One-step inductive unfolding of `List(A)`.
- `Papers.arxiv_2505_20848.listConcatLTS_terminating`,
  `Papers.arxiv_2505_20848.listConcat_deadlock_free`,
  `Papers.arxiv_2505_20848.listConcat_correct`: Generic linear `concat<A>` is deadlock-free,
  strongly normalizing, and yields `xs ++ ys` in `xs.length + 1` demand-driven steps.
- `Papers.arxiv_2505_20848.sieve_primesN_nth`: For every `i : ℕ`, `primesN i` produces
  `i + 2` if `Nat.Prime (i + 2)` and `0` otherwise (`main.tex:684–685`).
- `Papers.arxiv_2505_20848.main_sa_primes_correct`: For every `n ≥ 1`, `main_sa(; n)`
  terminates cleanly by dropping the affine stream and outputs all primes `≤ n` in order,
  `(List.range (n + 1)).filter Nat.Prime`.
- `Papers.arxiv_2505_20848.print2k_diverges_nonpos`: Formalization of `main.tex:760` — because
  `print2k` uses general recursion (`gen_rec`), any non-positive `k ≤ 0` fails to terminate.
-/

public section

namespace Papers.arxiv_2505_20848

universe u

open Cslib

/-! ### Section 1.4: Pure Inductive Linear Lists `List(A)` (`main.tex:607–649`) -/

/-- One-step inductive unfolding of `List(A)` (`main.tex:615–619`) yields
`choice of { | #Nil : close | #Cons : pair A; List(A) }`. -/
theorem listTy_unfold (a : SessTy) :
    SessTy.unfoldMu (.choice [
      ("Nil", .close),
      ("Cons", .send (SessTy.shift 0 1 a) (.tvar 0))
    ]) =
    .choice [
      ("Nil", .close),
      ("Cons", .send (SessTy.substTy 0 (listTy a) (SessTy.shift 0 1 a)) (listTy a))
    ] := by
  rfl

/-- Lazy session-driven state of `concat<A>(a, b, ab)` (`main.tex:631–643`). -/
inductive ListSessionState (α : Type u) : Type u where
  /-- Prefix `a` still to be inspected, suffix `b` to be forwarded on `#Nil`, and elements
  already reconstructed on output session `ab` (in emitted order). -/
  | active (a b emitted : List α)
  /-- Session closed (`#Nil` forwarded `b` to `ab` and waited on `a`). -/
  | closed (result : List α)
deriving DecidableEq, Repr

/-- Observable protocol steps of `concat<A>(a, b, ab)`. -/
inductive ListAction (α : Type u) : Type u where
  /-- `#Cons` branch: received `val` from `a` and emitted `val` on `ab` via `cons`. -/
  | consEmit (val : α)
  /-- `#Nil` branch: `wait a; fwd b ab`, forwarding suffix `b` directly to `ab`. -/
  | nilFwd (suffix : List α)
deriving DecidableEq, Repr

/-- Single demand-driven transition of `concat<A>(a, b, ab)` (`main.tex:634–642`). -/
inductive ListConcatStep {α : Type u} :
    ListSessionState α → ListAction α → ListSessionState α → Prop where
  /-- `#Nil: wait a; fwd b ab`. -/
  | nil (b emitted : List α) :
      ListConcatStep (.active [] b emitted) (.nilFwd b) (.closed (emitted ++ b))
  /-- `#Cons: a -> val; letc lx { concat(a, b, lx) }; cons(val, lx, ab)`. -/
  | cons (val : α) (rest b emitted : List α) :
      ListConcatStep (.active (val :: rest) b emitted) (.consEmit val)
        (.active rest b (emitted ++ [val]))

/-- `Cslib.LTS` for generic linear list concatenation `concat<A>` (§1.4). -/
@[expose] def listConcatLTS (α : Type u) : LTS (ListSessionState α) (ListAction α) where
  Tr := ListConcatStep

/-- Deadlock freedom for `concat<A>`: every non-closed state makes a transition. -/
theorem listConcat_deadlock_free {α : Type u} (s : ListSessionState α) :
    (∃ res, s = .closed res) ∨ ∃ μ s', (listConcatLTS α).Tr s μ s' := by
  cases s with
  | closed res => exact Or.inl ⟨res, rfl⟩
  | active a b emitted =>
    cases a with
    | nil => exact Or.inr ⟨.nilFwd b, .closed (emitted ++ b), .nil b emitted⟩
    | cons v rest =>
      exact Or.inr ⟨.consEmit v, .active rest b (emitted ++ [v]), .cons v rest b emitted⟩

private def listSessionMeasure {α : Type u} : ListSessionState α → ℕ
  | .closed _ => 0
  | .active a _ _ => a.length + 1

private theorem listConcat_step_decreases {α : Type u} {s₁ s₂ : ListSessionState α}
    {μ : ListAction α} (h : (listConcatLTS α).Tr s₁ μ s₂) :
    listSessionMeasure s₂ < listSessionMeasure s₁ := by
  cases h <;> simp [listSessionMeasure]

/-- Termination (`Cslib.LTS.Terminating`) for generic `concat<A>` (`main.tex:631–643`). -/
theorem listConcatLTS_terminating (α : Type u) : (listConcatLTS α).Terminating := by
  refine ⟨⟨fun s ↦ ?_⟩⟩
  suffices h : ∀ n : ℕ, ∀ st : ListSessionState α, listSessionMeasure st = n →
      Relation.SN (listConcatLTS α).UnlabelledTr st from
    h (listSessionMeasure s) s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro st hst
    refine Acc.intro st ?_
    rintro st' ⟨μ, htr⟩
    exact ih (listSessionMeasure st') (hst ▸ listConcat_step_decreases htr) st' rfl

/-- Functional correctness and exact step count (`xs.length + 1`) of demand-driven `concat<A>`:
starting from `.active xs ys []`, `concat<A>` reaches `.closed (xs ++ ys)` in `xs.length + 1`
steps, and every terminal state reachable from `.active xs ys []` is `.closed (xs ++ ys)`. -/
theorem listConcat_correct {α : Type u} (xs ys : List α) :
    (∃ μs : List (ListAction α),
      (listConcatLTS α).MTr (.active xs ys []) μs (.closed (xs ++ ys)) ∧
      μs.length = xs.length + 1) ∧
    (∀ μs st, (listConcatLTS α).MTr (.active xs ys []) μs st →
      (listConcatLTS α).IsTerminal st → st = .closed (xs ++ ys)) := by
  have hreach : ∀ (a b acc : List α),
      ∃ μs : List (ListAction α),
        (listConcatLTS α).MTr (.active a b acc) μs (.closed (acc ++ a ++ b)) ∧
        μs.length = a.length + 1 := by
    intro a
    induction a with
    | nil =>
      intro b acc
      exact ⟨[.nilFwd b], by simpa using LTS.MTr.stepL (ListConcatStep.nil b acc) .refl, rfl⟩
    | cons v rest ih =>
      intro b acc
      obtain ⟨μs, hmtr, hlen⟩ := ih b (acc ++ [v])
      refine ⟨.consEmit v :: μs, .stepL (.cons v rest b acc) ?_, by simp [hlen]⟩
      simpa [List.append_assoc] using hmtr
  have hinv : ∀ (s₁ s₂ : ListSessionState α) (μs : List (ListAction α)),
      (listConcatLTS α).MTr s₁ μs s₂ →
      ∀ total : List α,
        (match s₁ with | .active a b acc => acc ++ a ++ b = total | .closed r => r = total) →
        (match s₂ with | .active a b acc => acc ++ a ++ b = total | .closed r => r = total) := by
    intro s₁ s₂ μs hmtr
    induction hmtr with
    | refl => intro _ h; exact h
    | stepL hstep _ ih =>
      intro total h1
      cases hstep with
      | nil b acc => exact ih total (by simpa using h1)
      | cons v rest b acc => exact ih total (by simpa [List.append_assoc] using h1)
  refine ⟨?_, ?_⟩
  · simpa using hreach xs ys []
  · intro μs st hmtr hterm
    have heq := hinv (.active xs ys []) st μs hmtr (xs ++ ys) (by simp)
    rcases listConcat_deadlock_free st with ⟨res, rfl⟩ | ⟨μ, st', hstep⟩
    · simp only at heq; subst heq; rfl
    · exact absurd hstep (hterm μ st')

/-! ### Section 1.5: Turner's Filter-Network Sieve (`main.tex:650–760`) -/

/-- §1.5 (`main.tex:665–668`): `intsfm(nk; k)` generates the infinite stream
`k, k + 1, k + 2, …`. -/
@[expose] def intsfm (k : ℕ) : ℕ → ℕ :=
  fun i ↦ k + i

/-- §1.5 (`main.tex:676–679`): `intsfm2` generates the stream of integers starting from `2`. -/
@[expose] def intsfm2 : ℕ → ℕ :=
  intsfm 2

/-- §1.5 (`main.tex:689–702`): `filter(fouts, fins; n)` replaces multiples of `n` by `0` and
forwards all other stream values unchanged. -/
@[expose] def streamFilter (n : ℕ) (s : ℕ → ℕ) : ℕ → ℕ :=
  fun i ↦ if s i % n = 0 then 0 else s i

/-- §1.5 (`main.tex:706–719`): Strictly inductive demand-driven evaluation of Turner's
filter-network `sieve(souts, sins)` at stream index `i : ℕ`:
reads head `p = s 0`, outputs `p` at index `0`, and for index `i + 1` either recurses on the tail
(when `p = 0`) or composes a fresh `streamFilter p` in front of the tail (when `p ≠ 0`). -/
@[expose] def sieveAt : ℕ → (ℕ → ℕ) → ℕ
  | 0, s => s 0
  | i + 1, s =>
      let p := s 0
      if p = 0 then sieveAt i (fun j ↦ s (j + 1))
      else sieveAt i (streamFilter p (fun j ↦ s (j + 1)))

/-- §1.5 (`main.tex:730–734`): `primesN` composes `intsfm2` with `sieve`. -/
@[expose] def primesN (i : ℕ) : ℕ :=
  sieveAt i intsfm2

/-- Inductive invariant of the filter pipeline after processing all integers `< m`:
entry `j` holds `m + j` iff no integer `d` with `2 ≤ d < m` divides `m + j`, and `0` otherwise. -/
private def SievedFrom (m : ℕ) (s : ℕ → ℕ) : Prop :=
  2 ≤ m ∧ ∀ j : ℕ, s j = if (∀ d, 2 ≤ d → d < m → ¬ d ∣ (m + j)) then m + j else 0

private theorem no_small_div_iff_prime {m : ℕ} (hm : 2 ≤ m) :
    (∀ d, 2 ≤ d → d < m → ¬ d ∣ m) ↔ Nat.Prime m := by
  constructor
  · intro h
    rw [Nat.prime_def_lt']
    refine ⟨hm, fun d hd2 hdlt hdvd ↦ h d hd2 hdlt hdvd⟩
  · intro hp d hd2 hdlt hdvd
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private theorem sievedFrom_step_prime {m : ℕ} {s : ℕ → ℕ}
    (hs : SievedFrom m s) (hp : ∀ d, 2 ≤ d → d < m → ¬ d ∣ m) :
    SievedFrom (m + 1) (streamFilter m (fun j ↦ s (j + 1))) := by
  have hm := hs.1
  refine ⟨by omega, fun j ↦ ?_⟩
  simp only [streamFilter]
  have htail := hs.2 (j + 1)
  have hadd : m + (j + 1) = m + 1 + j := by omega
  rw [hadd] at htail
  rw [htail]
  by_cases hprev : ∀ d, 2 ≤ d → d < m → ¬ d ∣ (m + 1 + j)
  · have hpos : (if ∀ d, 2 ≤ d → d < m → ¬ d ∣ (m + 1 + j) then m + 1 + j else 0) =
        m + 1 + j := by split_ifs; rfl
    rw [hpos]
    by_cases hdm : m ∣ (m + 1 + j)
    · have hmod : (m + 1 + j) % m = 0 := Nat.mod_eq_zero_of_dvd hdm
      have hfail : ¬ ∀ d, 2 ≤ d → d < m + 1 → ¬ d ∣ (m + 1 + j) := fun hall ↦
        hall m hm (Nat.lt_succ_self m) hdm
      simp only [hmod, ↓reduceIte]
      split_ifs; rfl
    · have hmod : (m + 1 + j) % m ≠ 0 := fun hz ↦ hdm (Nat.dvd_of_mod_eq_zero hz)
      have hok : ∀ d, 2 ≤ d → d < m + 1 → ¬ d ∣ (m + 1 + j) := by
        intro d hd2 hdlt
        by_cases hlt : d < m
        · exact hprev d hd2 hlt
        · have rfl_d : d = m := by omega
          subst rfl_d
          exact hdm
      simp only [hmod, ↓reduceIte]
      split_ifs; rfl
  · have hneg : (if ∀ d, 2 ≤ d → d < m → ¬ d ∣ (m + 1 + j) then m + 1 + j else 0) = 0 := by
      split_ifs; rfl
    rw [hneg]
    simp only [Nat.zero_mod, ↓reduceIte]
    have hfail : ¬ ∀ d, 2 ≤ d → d < m + 1 → ¬ d ∣ (m + 1 + j) := fun hall ↦
      hprev (fun d hd2 hdlt ↦ hall d hd2 (by omega))
    split_ifs; rfl

private theorem sievedFrom_step_composite {m : ℕ} {s : ℕ → ℕ}
    (hs : SievedFrom m s) (hcomp : ¬ ∀ d, 2 ≤ d → d < m → ¬ d ∣ m) :
    SievedFrom (m + 1) (fun j ↦ s (j + 1)) := by
  have hm := hs.1
  refine ⟨by omega, fun j ↦ ?_⟩
  dsimp only
  have htail := hs.2 (j + 1)
  have hadd : m + (j + 1) = m + 1 + j := by omega
  rw [hadd] at htail
  rw [htail]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    apply h2
    intro d hd2 hdlt hdvd
    by_cases hlt : d < m
    · exact h1 d hd2 hlt hdvd
    · have rfl_d : d = m := by omega
      subst rfl_d
      push Not at hcomp
      obtain ⟨k, hk2, hklt, hkdvd⟩ := hcomp
      exact h1 k hk2 hklt (dvd_trans hkdvd hdvd)
  · exact absurd (fun d hd2 hdlt ↦ h3 d hd2 (by omega)) h1
  · rfl

private theorem sieveAt_of_sievedFrom :
    ∀ (i m : ℕ) (s : ℕ → ℕ), SievedFrom m s →
      sieveAt i s = if Nat.Prime (m + i) then m + i else 0 := by
  intro i
  induction i with
  | zero =>
    intro m s hs
    have h0 := hs.2 0
    simp only [sieveAt, add_zero] at h0 ⊢
    rw [h0]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ((no_small_div_iff_prime hs.1).mp h1) h2
    · exact absurd ((no_small_div_iff_prime hs.1).mpr h3) h1
    · rfl
  | succ k ih =>
    intro m s hs
    have h0 := hs.2 0
    simp only [add_zero] at h0
    simp only [sieveAt]
    by_cases hp : ∀ d, 2 ≤ d → d < m → ¬ d ∣ m
    · have hs0 : s 0 = m := by rw [h0]; split_ifs; rfl
      have hne : m ≠ 0 := by have := hs.1; omega
      simp only [hs0, hne, ↓reduceIte]
      have hnext := ih (m + 1) _ (sievedFrom_step_prime hs hp)
      have hadd : m + 1 + k = m + (k + 1) := by omega
      simpa [hadd] using hnext
    · have hs0 : s 0 = 0 := by rw [h0]; split_ifs; rfl
      simp only [hs0, ↓reduceIte]
      have hnext := ih (m + 1) _ (sievedFrom_step_composite hs hp)
      have hadd : m + 1 + k = m + (k + 1) := by omega
      simpa [hadd] using hnext

/-- **Correctness of Turner's Sieve (`arXiv:2505.20848`, §1.5, `main.tex:684–685, 730–734`)**:
For every stream index `i : ℕ`, `primesN i` produces `i + 2` whenever `i + 2` is prime, and `0`
whenever `i + 2` is composite. -/
theorem sieve_primesN_nth (i : ℕ) :
    primesN i = if Nat.Prime (i + 2) then i + 2 else 0 := by
  have hinit : SievedFrom 2 intsfm2 := ⟨le_rfl, fun j ↦ by
    have hvac : ∀ d, 2 ≤ d → d < 2 → ¬ d ∣ (2 + j) := fun d h1 h2 ↦ by omega
    simp only [intsfm2, intsfm]; split_ifs; rfl⟩
  simpa [primesN, add_comm] using sieveAt_of_sievedFrom i 2 intsfm2 hinit

/-! ### Driver `print2k` / `main_sa` and `gen_rec` Non-Termination (`main.tex:736–760`) -/

/-- State of the `print2k(il; k)` driver consuming `primesN` (`main.tex:745–756`). -/
inductive Print2kState : Type where
  /-- Active recursion at counter `k : ℤ`, next stream index `idx : ℕ`, and printed primes. -/
  | running (k : ℤ) (idx : ℕ) (printed : List ℕ)
  /-- Terminated after `k = 1`, printing newline and executing `drop il` on the affine stream. -/
  | dropped (printed : List ℕ)
deriving DecidableEq, Repr

/-- Observable action of `print2k`. -/
inductive Print2kLabel : Type where
  /-- Stream returned `0` (composite); nothing printed, recurse with `k - 1`. -/
  | skip
  /-- Stream returned prime `p > 0`; printed `p`, recurse with `k - 1`. -/
  | emit (p : ℕ)
  /-- Base case `k = 1`: printed newline and dropped the affine stream `il`. -/
  | dropStream
deriving DecidableEq, Repr

/-- Operational transitions of `print2k(il; k)` consuming `primesN` (`main.tex:748–755`). -/
inductive Print2kStep : Print2kState → Print2kLabel → Print2kState → Prop where
  /-- `if (k == 1) then { println(""); drop il }`. -/
  | stop (idx : ℕ) (printed : List ℕ) :
      Print2kStep (.running 1 idx printed) .dropStream (.dropped printed)
  /-- `k ≠ 1`, `il -> n`, `n == 0`: `print2k(il; k - 1)`. -/
  | skipComposite (k : ℤ) (idx : ℕ) (printed : List ℕ) :
      k ≠ 1 → primesN idx = 0 →
      Print2kStep (.running k idx printed) .skip (.running (k - 1) (idx + 1) printed)
  /-- `k ≠ 1`, `il -> n`, `n ≠ 0`: `print(n + " "); print2k(il; k - 1)`. -/
  | emitPrime (k : ℤ) (idx : ℕ) (printed : List ℕ) :
      k ≠ 1 → primesN idx ≠ 0 →
      Print2kStep (.running k idx printed) (.emit (primesN idx))
        (.running (k - 1) (idx + 1) (printed ++ [primesN idx]))

/-- `Cslib.LTS` for `print2k` / `main_sa` (§1.5). -/
@[expose] def print2kLTS : LTS Print2kState Print2kLabel where
  Tr := Print2kStep

/-- Initial state of `main_sa(; n)` (`main.tex:736–741`). -/
@[expose] def mainSaInit (n : ℤ) : Print2kState :=
  .running n 0 []

private theorem range_filter_prime_succ (m : ℕ) :
    (List.range (m + 1)).filter Nat.Prime =
      (List.range m).filter Nat.Prime ++ if Nat.Prime m then [m] else [] := by
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases hp : Nat.Prime m <;> simp [hp]

private theorem print2k_run_nat :
    ∀ (steps idx : ℕ) (acc : List ℕ),
      acc = (List.range (idx + 2)).filter Nat.Prime →
      ∃ μs : List Print2kLabel,
        print2kLTS.MTr (.running (steps + 1 : ℤ) idx acc) μs
          (.dropped ((List.range (idx + steps + 2)).filter Nat.Prime)) := by
  intro steps
  induction steps with
  | zero =>
    intro idx acc hacc
    subst hacc
    exact ⟨[.dropStream], .stepL (.stop idx _) .refl⟩
  | succ r ih =>
    intro idx acc hacc
    have hne : ((r + 1 : ℕ) + 1 : ℤ) ≠ 1 := by omega
    have hnth := sieve_primesN_nth idx
    have hnext_eq : ((r + 1 : ℕ) + 1 : ℤ) - 1 = ((r : ℤ) + 1) := by omega
    have hrange : (List.range (idx + 1 + 2)).filter Nat.Prime =
        (List.range (idx + 2)).filter Nat.Prime ++
          if Nat.Prime (idx + 2) then [idx + 2] else [] := by
      have h3 : idx + 1 + 2 = idx + 2 + 1 := by omega
      rw [h3]
      exact range_filter_prime_succ (idx + 2)
    by_cases hp : Nat.Prime (idx + 2)
    · have hval : primesN idx = idx + 2 := by simp [hnth, hp]
      have hnz : primesN idx ≠ 0 := by omega
      have hstep : print2kLTS.Tr (.running ((r + 1 : ℕ) + 1 : ℤ) idx acc)
          (.emit (primesN idx))
          (.running ((r : ℤ) + 1) (idx + 1) (acc ++ [idx + 2])) := by
        simpa [print2kLTS, hnext_eq, hval] using
          Print2kStep.emitPrime ((r + 1 : ℕ) + 1 : ℤ) idx acc hne hnz
      have hacc' : acc ++ [idx + 2] = (List.range (idx + 1 + 2)).filter Nat.Prime := by
        rw [hrange, hacc]; simp [hp]
      obtain ⟨μs, hmtr⟩ := ih (idx + 1) (acc ++ [idx + 2]) hacc'
      have hidx : idx + 1 + r + 2 = idx + (r + 1) + 2 := by omega
      rw [hidx] at hmtr
      exact ⟨.emit (primesN idx) :: μs, .stepL hstep hmtr⟩
    · have hval : primesN idx = 0 := by simp [hnth, hp]
      have hstep : print2kLTS.Tr (.running ((r + 1 : ℕ) + 1 : ℤ) idx acc)
          .skip (.running ((r : ℤ) + 1) (idx + 1) acc) := by
        simpa [print2kLTS, hnext_eq] using
          Print2kStep.skipComposite ((r + 1 : ℕ) + 1 : ℤ) idx acc hne hval
      have hacc' : acc = (List.range (idx + 1 + 2)).filter Nat.Prime := by
        rw [hrange, hacc]; simp [hp]
      obtain ⟨μs, hmtr⟩ := ih (idx + 1) acc hacc'
      have hidx : idx + 1 + r + 2 = idx + (r + 1) + 2 := by omega
      rw [hidx] at hmtr
      exact ⟨.skip :: μs, .stepL hstep hmtr⟩

private theorem print2k_deterministic {s s₁ s₂ : Print2kState} {μ₁ μ₂ : Print2kLabel}
    (h1 : print2kLTS.Tr s μ₁ s₁) (h2 : print2kLTS.Tr s μ₂ s₂) :
    μ₁ = μ₂ ∧ s₁ = s₂ := by
  cases h1 <;> cases h2 <;> simp_all

/-- **Correctness and Termination of `main_sa(; n)` (`arXiv:2505.20848`, §1.5,
`main.tex:723–756`)**: For every `n ≥ 1`, `main_sa(; n)` is strongly normalizing, drops the
affine stream cleanly, and outputs the exact list of primes up to `n`,
`(List.range (n + 1)).filter Nat.Prime`. -/
theorem main_sa_primes_correct (n : ℕ) (hn : 1 ≤ n) :
    (∃ μs : List Print2kLabel,
      print2kLTS.MTr (mainSaInit (n : ℤ)) μs (.dropped ((List.range (n + 1)).filter Nat.Prime))) ∧
    Relation.SN print2kLTS.UnlabelledTr (mainSaInit (n : ℤ)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 1 := ⟨n - 1, by omega⟩
  have hacc0 : ([] : List ℕ) = (List.range (0 + 2)).filter Nat.Prime := by decide
  have hreach := print2k_run_nat r 0 [] hacc0
  have hadd : (0 + r + 2 : ℕ) = r + 1 + 1 := by omega
  have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by omega
  rw [hadd] at hreach
  have hreach' : ∃ μs : List Print2kLabel,
      print2kLTS.MTr (mainSaInit ((r + 1 : ℕ) : ℤ)) μs
        (.dropped ((List.range (r + 1 + 1)).filter Nat.Prime)) := by
    simpa [mainSaInit, hcast] using hreach
  refine ⟨hreach', ?_⟩
  rcases hreach' with ⟨μs, hmtr⟩
  generalize hs : mainSaInit ((r + 1 : ℕ) : ℤ) = s at hmtr
  generalize ht : Print2kState.dropped ((List.range (r + 1 + 1)).filter Nat.Prime) = t at hmtr
  clear hs
  induction hmtr with
  | refl =>
    subst ht
    refine Acc.intro _ ?_
    rintro st' ⟨μ, hstep⟩
    cases hstep
  | stepL hstep _ ih =>
    refine Acc.intro _ ?_
    rintro st' ⟨μ', hstep'⟩
    obtain ⟨_, rfl⟩ := print2k_deterministic hstep hstep'
    exact ih ht

/-- **General-Recursion Escape Caveat (`arXiv:2505.20848`, §1.5, `main.tex:760`)**:
Because `print2k` uses the unsafe `gen_rec` escape mechanism and checks `k == 1` while
decrementing `k`, any non-positive `k ≤ 0` never terminates (`¬ Relation.SN`). -/
theorem print2k_diverges_nonpos (k : ℤ) (hk : k ≤ 0) (idx : ℕ) (acc : List ℕ) :
    ¬ Relation.SN print2kLTS.UnlabelledTr (.running k idx acc) := by
  intro hsn
  suffices h : ∀ st : Print2kState, Acc (flip print2kLTS.UnlabelledTr) st →
      ∀ k' idx' acc', st = .running k' idx' acc' → k' ≤ 0 → False from
    h _ hsn k idx acc rfl hk
  intro st hacc
  induction hacc with
  | intro st _ ih =>
    intro k' idx' acc' heq hk'
    subst heq
    have hne : k' ≠ 1 := by omega
    by_cases hz : primesN idx' = 0
    · exact ih (.running (k' - 1) (idx' + 1) acc')
        ⟨.skip, Print2kStep.skipComposite k' idx' acc' hne hz⟩
        (k' - 1) (idx' + 1) acc' rfl (by omega)
    · exact ih (.running (k' - 1) (idx' + 1) (acc' ++ [primesN idx']))
        ⟨.emit (primesN idx'), Print2kStep.emitPrime k' idx' acc' hne hz⟩
        (k' - 1) (idx' + 1) (acc' ++ [primesN idx']) rfl (by omega)

end Papers.arxiv_2505_20848
