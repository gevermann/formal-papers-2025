module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Quantitative Automata and Quantitative Properties (Definitions and Basic API)

This module formalizes the core definitions from Section 2 (`sec:definitions` and
`sec:problems`) of Marek Chalupa, Thomas A. Henzinger, Nicolas Mazzocchi, and N. Ege Saraç,
*Automating the Analysis of Quantitative Automata with QuAK* (`arXiv:2501.16088`):

* Finite prefixes, ultimately periodic infinite words (`Cslib.ωSequence`), and quantitative
  properties into nontrivial complete lattices (`CompleteLattice`).
* Quantitative safety (`IsSafe`), safety closure (`safetyClosure`), and quantitative liveness
  (`IsLive`).
* Nondeterministic (and deterministic) total quantitative automata (`QuantAutomaton`),
  transitions, runs, and the seven standard value functions: `valInf`, `valSup`, `valLimInf`,
  `valLimSup`, `valLimInfAvg`, `valLimSupAvg`, and `valDSum`.
* Automaton semantics (`val`, `topVal`, `botVal`), the bounded value domain `Set.Iic (T : EReal)`,
  and the standard decision problems (`IsNonEmpty`, `IsUniversal`, `IsIncluded`, `IsEquiv`,
  `IsConstant`).
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

/-! ### Prefixes, Periodic Words, and Quantitative Properties -/

section Properties

variable {Sym D : Type*}

/-- Indexing into `u ++ω w` for indices `< u.length`. -/
theorem appendωSequence_get_lt (u : List Sym) (w : ωSequence Sym) {i : ℕ} (hi : i < u.length) :
    (u ++ω w) i = u[i] := by
  induction u generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Indexing into `u ++ω w` for indices `≥ u.length`. -/
theorem appendωSequence_get_ge (u : List Sym) (w : ωSequence Sym) {i : ℕ} (hi : u.length ≤ i) :
    (u ++ω w) i = w (i - u.length) := by
  induction u generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      have hj : l.length ≤ j := Nat.le_of_succ_le_succ hi
      simpa [ωSequence.cons_append_ωSequence, Nat.succ_sub_succ] using ih hj

/-- Indexing into `u ++ω w` at `u.length + k`. -/
private theorem appendωSequence_get_add (u : List Sym) (w : ωSequence Sym) (k : ℕ) :
    (u ++ω w) (u.length + k) = w k := by
  rw [appendωSequence_get_ge u w (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Drop of `u ++ω w` by `u.length` equals `w`. -/
theorem drop_appendωSequence_length (u : List Sym) (w : ωSequence Sym) :
    (u ++ω w).drop u.length = w := by
  ext k
  change (u ++ω w) (k + u.length) = w k
  rw [Nat.add_comm]
  exact appendωSequence_get_add u w k

/-- Length of `w.take n` is `n`. -/
theorem length_take_eq (n : ℕ) (w : ωSequence Sym) : (w.take n).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ k ih => rw [ωSequence.take_succ, List.length_cons, ih]

/-- Indexing into `w.take n` at `i < n` equals `w i`. -/
theorem getElem_take_eq (n : ℕ) (w : ωSequence Sym) {i : ℕ} (hi : i < (w.take n).length) :
    (w.take n)[i] = w i := by
  induction n generalizing w i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact ih w.tail (Nat.lt_of_succ_lt_succ hi)

/-- `w.take n ++ω w.drop n = w`. -/
theorem take_append_drop_eq (n : ℕ) (w : ωSequence Sym) :
    w.take n ++ω w.drop n = w := by
  ext i
  by_cases hi : i < n
  · have hlen : i < (w.take n).length := by rwa [length_take_eq]
    rw [appendωSequence_get_lt _ _ hlen, getElem_take_eq]
  · push Not at hi
    have hlen : (w.take n).length ≤ i := by rwa [length_take_eq]
    rw [appendωSequence_get_ge _ _ hlen, length_take_eq]
    change w (i - n + n) = w i
    rw [Nat.sub_add_cancel hi]

/-- Taking `u.length` elements from `u ++ω w` returns `u`. -/
theorem take_appendωSequence_eq (u : List Sym) (w : ωSequence Sym) :
    (u ++ω w).take u.length = u := by
  apply List.ext_getElem
  · exact length_take_eq u.length (u ++ω w)
  · intro i h1 h2
    rw [getElem_take_eq u.length (u ++ω w) h1, appendωSequence_get_lt u w h2]

/-- A finite word `u` is a prefix of an infinite word `w` (`u ≺ w`, `main.tex:263`). -/
def IsPrefix (u : List Sym) (w : ωSequence Sym) : Prop :=
  w.take u.length = u

/-- Characterization of `IsPrefix` via `Cslib.ωSequence.take`. -/
theorem isPrefix_iff (u : List Sym) (w : ωSequence Sym) :
    IsPrefix u w ↔ w.take u.length = u :=
  Iff.rfl

/-- Characterization of `IsPrefix` via `Cslib.ωSequence.appendωSequence`. -/
theorem isPrefix_iff_exists_append (u : List Sym) (w : ωSequence Sym) :
    IsPrefix u w ↔ ∃ w' : ωSequence Sym, u ++ω w' = w := by
  constructor
  · intro h
    refine ⟨w.drop u.length, ?_⟩
    calc
      u ++ω w.drop u.length = w.take u.length ++ω w.drop u.length := by rw [h]
      _ = w := take_append_drop_eq u.length w
  · rintro ⟨w', rfl⟩
    exact take_appendωSequence_eq u w'

/-- Every finite prefix `w.take n` is a prefix of `w`. -/
theorem isPrefix_take (n : ℕ) (w : ωSequence Sym) : IsPrefix (w.take n) w := by
  unfold IsPrefix
  rw [length_take_eq]

/-- The empty word is a prefix of every infinite word. -/
theorem isPrefix_nil (w : ωSequence Sym) : IsPrefix [] w := by
  unfold IsPrefix
  rfl

/-- `u` is a prefix of `u ++ω w'`. -/
theorem isPrefix_append (u : List Sym) (w' : ωSequence Sym) : IsPrefix u (u ++ω w') :=
  (isPrefix_iff_exists_append u (u ++ω w')).2 ⟨w', rfl⟩

/-- If `u` is a prefix of `w`, then `u ++ω w.drop u.length = w`. -/
theorem IsPrefix.append_drop {u : List Sym} {w : ωSequence Sym} (h : IsPrefix u w) :
    u ++ω w.drop u.length = w := by
  calc
    u ++ω w.drop u.length = w.take u.length ++ω w.drop u.length := by rw [h]
    _ = w := take_append_drop_eq u.length w

/-- Infinite repetition `v^ω` of a nonempty finite word `v`. -/
def periodicWord (v : List Sym) (hv : v ≠ []) : ωSequence Sym :=
  ⟨fun i ↦ v[i % v.length]'(Nat.mod_lt i (List.length_pos_of_ne_nil hv))⟩

/-- Indexing into `periodicWord v hv`. -/
theorem periodicWord_apply (v : List Sym) (hv : v ≠ []) (i : ℕ) :
    periodicWord v hv i = v[i % v.length]'(Nat.mod_lt i (List.length_pos_of_ne_nil hv)) := by
  unfold periodicWord
  rfl

/-- `periodicWord [a] _` equals `ωSequence.const a`. -/
theorem periodicWord_singleton (a : Sym) :
    periodicWord [a] (List.cons_ne_nil a []) = ωSequence.const a := by
  ext i
  rw [periodicWord_apply]
  simp

/-- An infinite word is ultimately periodic iff it has the form `u v^ω` with `v ≠ []`
(`main.tex:228,247`). -/
def IsUltimatelyPeriodic (w : ωSequence Sym) : Prop :=
  ∃ (u v : List Sym) (hv : v ≠ []), w = u ++ω periodicWord v hv

/-- Characterization of `IsUltimatelyPeriodic`. -/
theorem isUltimatelyPeriodic_iff (w : ωSequence Sym) :
    IsUltimatelyPeriodic w ↔ ∃ (u v : List Sym) (hv : v ≠ []), w = u ++ω periodicWord v hv :=
  Iff.rfl

/-- Constant words are ultimately periodic. -/
theorem isUltimatelyPeriodic_const (a : Sym) : IsUltimatelyPeriodic (ωSequence.const a) :=
  ⟨[], [a], List.cons_ne_nil a [], by rw [periodicWord_singleton]; rfl⟩

/-- Prepending a finite word preserves ultimate periodicity. -/
theorem IsUltimatelyPeriodic.prepend (u : List Sym) {w : ωSequence Sym}
    (hw : IsUltimatelyPeriodic w) : IsUltimatelyPeriodic (u ++ω w) := by
  rcases hw with ⟨u', v, hv, rfl⟩
  refine ⟨u ++ u', v, hv, ?_⟩
  ext i
  by_cases h1 : i < u.length
  · rw [appendωSequence_get_lt u _ h1,
      appendωSequence_get_lt (u ++ u') _ (lt_of_lt_of_le h1 (by simp))]
    simp [List.getElem_append_left h1]
  · push Not at h1
    rw [appendωSequence_get_ge u _ h1]
    by_cases h2 : i - u.length < u'.length
    · have h12 : i < (u ++ u').length := by simp; omega
      rw [appendωSequence_get_lt u' _ h2, appendωSequence_get_lt (u ++ u') _ h12]
      rw [List.getElem_append_right h1]
    · push Not at h2
      have h12 : (u ++ u').length ≤ i := by simp; omega
      rw [appendωSequence_get_ge u' _ h2, appendωSequence_get_ge (u ++ u') _ h12]
      congr 1
      simp; omega

/-- A quantitative property maps infinite words over `Sym` into a value domain `D`
(`main.tex:265`). -/
abbrev QuantProperty (Sym D : Type*) := ωSequence Sym → D

/-- Quantitative safety (`main.tex:437`): every failed lower-bound hypothesis `v ≰ Φ w`
has a finite prefix witness `u ≺ w` with `v ≰ ⨆ w', Φ (u ++ω w')`. -/
def IsSafe [CompleteLattice D] (Φ : QuantProperty Sym D) : Prop :=
  ∀ w : ωSequence Sym, ∀ v : D, ¬ v ≤ Φ w →
    ∃ u : List Sym, IsPrefix u w ∧ ¬ v ≤ ⨆ w' : ωSequence Sym, Φ (u ++ω w')

/-- Characterization of `IsSafe`. -/
theorem isSafe_iff [CompleteLattice D] (Φ : QuantProperty Sym D) :
    IsSafe Φ ↔ ∀ w : ωSequence Sym, ∀ v : D, ¬ v ≤ Φ w →
      ∃ u : List Sym, IsPrefix u w ∧ ¬ v ≤ ⨆ w' : ωSequence Sym, Φ (u ++ω w') :=
  Iff.rfl

/-- Safety closure of a quantitative property (`main.tex:439`):
`SafetyCl(Φ)(w) = ⨅ (u ≺ w), ⨆ w', Φ (u ++ω w')`. -/
noncomputable def safetyClosure [CompleteLattice D] (Φ : QuantProperty Sym D) :
    QuantProperty Sym D :=
  fun w ↦ ⨅ u : {u : List Sym // IsPrefix u w}, ⨆ w' : ωSequence Sym, Φ (u.1 ++ω w')

/-- Evaluation of `safetyClosure` as an infimum over all prefixes of `w`. -/
theorem safetyClosure_eq [CompleteLattice D] (Φ : QuantProperty Sym D) (w : ωSequence Sym) :
    safetyClosure Φ w =
      ⨅ u : {u : List Sym // IsPrefix u w}, ⨆ w' : ωSequence Sym, Φ (u.1 ++ω w') := by
  unfold safetyClosure
  rfl

/-- Quantitative liveness (`main.tex:445`): for every `w` with `Φ w < ⊤`, there exists
a threshold `v` with `v ≰ Φ w` that cannot be refuted by any finite prefix `u ≺ w`. -/
def IsLive [CompleteLattice D] (Φ : QuantProperty Sym D) : Prop :=
  ∀ w : ωSequence Sym, Φ w < ⊤ →
    ∃ v : D, ¬ v ≤ Φ w ∧ ∀ u : List Sym, IsPrefix u w → v ≤ ⨆ w' : ωSequence Sym, Φ (u ++ω w')

/-- Characterization of `IsLive`. -/
theorem isLive_iff [CompleteLattice D] (Φ : QuantProperty Sym D) :
    IsLive Φ ↔ ∀ w : ωSequence Sym, Φ w < ⊤ →
      ∃ v : D, ¬ v ≤ Φ w ∧
        ∀ u : List Sym, IsPrefix u w → v ≤ ⨆ w' : ωSequence Sym, Φ (u ++ω w') :=
  Iff.rfl

/-- Real-valued safety closure of a bounded real-valued quantitative property
(`main.tex:439`). -/
noncomputable def realSafetyClosure (Φ : ωSequence Sym → ℝ) (w : ωSequence Sym) : ℝ :=
  sInf { y : ℝ | ∃ u : List Sym, IsPrefix u w ∧
    y = sSup { z : ℝ | ∃ w' : ωSequence Sym, z = Φ (u ++ω w') } }

/-- Evaluation of `realSafetyClosure`. -/
theorem realSafetyClosure_eq (Φ : ωSequence Sym → ℝ) (w : ωSequence Sym) :
    realSafetyClosure Φ w = sInf { y : ℝ | ∃ u : List Sym, IsPrefix u w ∧
      y = sSup { z : ℝ | ∃ w' : ωSequence Sym, z = Φ (u ++ω w') } } := by
  unfold realSafetyClosure
  rfl

end Properties

/-! ### Value Functions on Rational Weight Sequences -/

section ValueFunctions

/-- `Inf(x) = ⨅ n, x n` (`main.tex:284`). -/
noncomputable def valInf (x : ωSequence ℚ) : ℝ :=
  ⨅ n : ℕ, (x n : ℝ)

/-- `Sup(x) = ⨆ n, x n` (`main.tex:287`). -/
noncomputable def valSup (x : ωSequence ℚ) : ℝ :=
  ⨆ n : ℕ, (x n : ℝ)

/-- `LimInf(x) = liminf_{n → ∞} x n` (`main.tex:285`). -/
noncomputable def valLimInf (x : ωSequence ℚ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ (x n : ℝ)) atTop

/-- `LimSup(x) = limsup_{n → ∞} x n` (`main.tex:288`). -/
noncomputable def valLimSup (x : ωSequence ℚ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) atTop

/-- Finite prefix average `(1 / n) ∑_{i=0}^{n-1} x_i` used in limit-average value functions. -/
noncomputable def prefixAvg (x : ωSequence ℚ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, (x i : ℝ)) / (n : ℝ)

/-- `LimInfAvg(x) = liminf_{n → ∞} ((1/n) ∑_{i=0}^{n-1} x_i)` (`main.tex:286`). -/
noncomputable def valLimInfAvg (x : ωSequence ℚ) : ℝ :=
  Filter.liminf (prefixAvg x) atTop

/-- `LimSupAvg(x) = limsup_{n → ∞} ((1/n) ∑_{i=0}^{n-1} x_i)` (`main.tex:289`). -/
noncomputable def valLimSupAvg (x : ωSequence ℚ) : ℝ :=
  Filter.limsup (prefixAvg x) atTop

/-- `DSum_λ(x) = ∑'_{i ≥ 0} λ^i x_i` (`main.tex:294`). -/
noncomputable def valDSum (lam : ℚ) (x : ωSequence ℚ) : ℝ :=
  ∑' i : ℕ, (lam : ℝ) ^ i * (x i : ℝ)

/-- A real sequence bounded in `[m, M]` has bounded-below and bounded-above range. -/
theorem isBoundedUnder_of_bounds {f : ℕ → ℝ} {m M : ℝ}
    (hm : ∀ n, m ≤ f n) (hM : ∀ n, f n ≤ M) :
    atTop.IsBoundedUnder (· ≤ ·) f ∧ atTop.IsBoundedUnder (· ≥ ·) f :=
  ⟨⟨M, eventually_map.2 (Eventually.of_forall hM)⟩,
    ⟨m, eventually_map.2 (Eventually.of_forall hm)⟩⟩

/-- Prefix averages of a sequence bounded in `[m, M]` lie in `[m, M]` for all `n ≥ 1`. -/
theorem prefixAvg_mem_Icc {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) {n : ℕ} (hn : 0 < n) :
    m ≤ prefixAvg x n ∧ prefixAvg x n ≤ M := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  unfold prefixAvg
  constructor
  · rw [le_div_iff₀ hn']
    have hsum : ∑ _i ∈ Finset.range n, m ≤ ∑ i ∈ Finset.range n, (x i : ℝ) :=
      Finset.sum_le_sum (fun i _ ↦ hm i)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hsum
  · rw [div_le_iff₀ hn']
    have hsum : ∑ i ∈ Finset.range n, (x i : ℝ) ≤ ∑ _i ∈ Finset.range n, M :=
      Finset.sum_le_sum (fun i _ ↦ hM i)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hsum

/-- `prefixAvg` is eventually bounded above and below for bounded weight sequences. -/
theorem isBoundedUnder_prefixAvg {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    atTop.IsBoundedUnder (· ≤ ·) (prefixAvg x) ∧
      atTop.IsBoundedUnder (· ≥ ·) (prefixAvg x) := by
  constructor
  · refine ⟨M, eventually_map.2 (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM hn).2⟩)⟩
  · refine ⟨m, eventually_map.2 (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM hn).1⟩)⟩

/-- Lower bound `m ≤ valInf x` for a bounded sequence. -/
theorem le_valInf {x : ωSequence ℚ} {m : ℝ} (hm : ∀ n, m ≤ (x n : ℝ)) :
    m ≤ valInf x :=
  le_ciInf hm

/-- `valInf x ≤ x i` for any bounded-below sequence. -/
theorem valInf_le_get {x : ωSequence ℚ} {m : ℝ} (hm : ∀ n, m ≤ (x n : ℝ)) (i : ℕ) :
    valInf x ≤ (x i : ℝ) :=
  ciInf_le ⟨m, Set.forall_mem_range.2 hm⟩ i

/-- Upper bound `valSup x ≤ M` for a bounded sequence. -/
theorem valSup_le {x : ωSequence ℚ} {M : ℝ} (hM : ∀ n, (x n : ℝ) ≤ M) :
    valSup x ≤ M :=
  ciSup_le hM

/-- `x i ≤ valSup x` for any bounded-above sequence. -/
theorem get_le_valSup {x : ωSequence ℚ} {M : ℝ} (hM : ∀ n, (x n : ℝ) ≤ M) (i : ℕ) :
    (x i : ℝ) ≤ valSup x :=
  le_ciSup ⟨M, Set.forall_mem_range.2 hM⟩ i

/-- Evaluation of `valLimInf`. -/
theorem valLimInf_eq (x : ωSequence ℚ) :
    valLimInf x = Filter.liminf (fun n : ℕ ↦ (x n : ℝ)) atTop := by
  unfold valLimInf; rfl

/-- Evaluation of `valLimSup`. -/
theorem valLimSup_eq (x : ωSequence ℚ) :
    valLimSup x = Filter.limsup (fun n : ℕ ↦ (x n : ℝ)) atTop := by
  unfold valLimSup; rfl

/-- Evaluation of `prefixAvg`. -/
theorem prefixAvg_eq (x : ωSequence ℚ) (n : ℕ) :
    prefixAvg x n = (∑ i ∈ Finset.range n, (x i : ℝ)) / (n : ℝ) := by
  unfold prefixAvg; rfl

/-- Evaluation of `valLimInfAvg`. -/
theorem valLimInfAvg_eq (x : ωSequence ℚ) :
    valLimInfAvg x = Filter.liminf (prefixAvg x) atTop := by
  unfold valLimInfAvg; rfl

/-- Evaluation of `valLimSupAvg`. -/
theorem valLimSupAvg_eq (x : ωSequence ℚ) :
    valLimSupAvg x = Filter.limsup (prefixAvg x) atTop := by
  unfold valLimSupAvg; rfl

/-- Evaluation of `valDSum`. -/
theorem valDSum_eq (lam : ℚ) (x : ωSequence ℚ) :
    valDSum lam x = ∑' i : ℕ, (lam : ℝ) ^ i * (x i : ℝ) := by
  unfold valDSum; rfl

/-- `valInf x ≤ valLimInf x` for bounded sequences. -/
theorem valInf_le_valLimInf {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valInf x ≤ valLimInf x := by
  have hb := isBoundedUnder_of_bounds hm hM
  exact Filter.le_liminf_of_le hb.1.isCoboundedUnder_ge
    (Eventually.of_forall fun n ↦ ciInf_le ⟨m, Set.forall_mem_range.2 hm⟩ n)

/-- `valLimInf x ≤ valLimSup x` for bounded sequences. -/
theorem valLimInf_le_valLimSup {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimInf x ≤ valLimSup x := by
  have hb := isBoundedUnder_of_bounds hm hM
  exact Filter.liminf_le_limsup hb.1 hb.2

/-- `valLimSup x ≤ valSup x` for bounded sequences. -/
theorem valLimSup_le_valSup {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimSup x ≤ valSup x := by
  have hb := isBoundedUnder_of_bounds hm hM
  exact Filter.limsup_le_of_le hb.2.isCoboundedUnder_le
    (Eventually.of_forall fun n ↦ le_ciSup ⟨M, Set.forall_mem_range.2 hM⟩ n)

/-- `valLimInfAvg x ≤ valLimSupAvg x` for bounded sequences. -/
theorem valLimInfAvg_le_valLimSupAvg {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimInfAvg x ≤ valLimSupAvg x := by
  have hb := isBoundedUnder_prefixAvg hm hM
  exact Filter.liminf_le_limsup hb.1 hb.2

/-- `m ≤ valLimInfAvg x` and `valLimSupAvg x ≤ M` for bounded sequences. -/
theorem valLimInfAvg_ge_and_valLimSupAvg_le {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    m ≤ valLimInfAvg x ∧ valLimSupAvg x ≤ M := by
  have hb := isBoundedUnder_prefixAvg hm hM
  refine ⟨?_, ?_⟩
  · exact Filter.le_liminf_of_le hb.1.isCoboundedUnder_ge
      (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM hn).1⟩)
  · exact Filter.limsup_le_of_le hb.2.isCoboundedUnder_le
      (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM hn).2⟩)

/-- `valLimInf x ≤ valLimInfAvg x` for bounded sequences. -/
theorem valLimInf_le_valLimInfAvg {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimInf x ≤ valLimInfAvg x := by
  have hb := isBoundedUnder_of_bounds hm hM
  have hba := isBoundedUnder_prefixAvg hm hM
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hlt : ∃ ε > 0, c + ε < valLimInf x := ⟨(valLimInf x - c) / 2, by linarith, by linarith⟩
  rcases hlt with ⟨ε, hε, hcε⟩
  have hev : ∀ᶠ n in atTop, c + ε < (x n : ℝ) := Filter.eventually_lt_of_lt_liminf hcε hb.2
  rcases eventually_atTop.1 hev with ⟨N, hN⟩
  have havg : ∀ᶠ n in atTop, c ≤ prefixAvg x n := by
    let B : ℝ := |m| + |c + ε| + 1
    obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) * B / ε)
    refine eventually_atTop.2 ⟨max (N + 1) (K + 1), fun n hn ↦ ?_⟩
    have hnN : N ≤ n := by omega
    have hn_pos : 0 < n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    have hsplit : ∑ i ∈ Finset.range n, (x i : ℝ) =
        ∑ i ∈ Finset.range N, (x i : ℝ) + ∑ i ∈ Finset.Ico N n, (x i : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hnN]
    have h1 : (N : ℝ) * m ≤ ∑ i ∈ Finset.range N, (x i : ℝ) := by
      have := Finset.sum_le_sum (s := Finset.range N) (fun i _ ↦ hm i)
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have h2 : ((n - N : ℕ) : ℝ) * (c + ε) ≤ ∑ i ∈ Finset.Ico N n, (x i : ℝ) := by
      have hle := Finset.sum_le_sum (s := Finset.Ico N n)
        (fun i hi ↦ le_of_lt (hN i (Finset.mem_Ico.1 hi).1))
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
      exact hle
    have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub hnN
    have hBm : (c + ε) - m ≤ B := by
      have := neg_abs_le m
      have := le_abs_self (c + ε)
      dsimp [B]; linarith
    have hNε : (N : ℝ) * B < (n : ℝ) * ε := by
      have hKn : (K : ℝ) < (n : ℝ) := by exact_mod_cast (show K < n by omega)
      have h1' : (N : ℝ) * B / ε < (n : ℝ) := lt_trans hK hKn
      exact (div_lt_iff₀ hε).1 h1'
    have hsum_ge : (n : ℝ) * c ≤ ∑ i ∈ Finset.range n, (x i : ℝ) := by
      rw [hsplit]
      rw [hcast] at h2
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hNB : (N : ℝ) * ((c + ε) - m) ≤ (N : ℝ) * B :=
        mul_le_mul_of_nonneg_left hBm hN0
      linarith
    unfold prefixAvg
    exact (le_div_iff₀ hn0).2 (by linarith)
  exact Filter.le_liminf_of_le hba.1.isCoboundedUnder_ge havg

/-- `valLimSupAvg x ≤ valLimSup x` for bounded sequences. -/
theorem valLimSupAvg_le_valLimSup {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimSupAvg x ≤ valLimSup x := by
  have hb := isBoundedUnder_of_bounds hm hM
  have hba := isBoundedUnder_prefixAvg hm hM
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hlt : ∃ ε > 0, valLimSup x < c - ε := ⟨(c - valLimSup x) / 2, by linarith, by linarith⟩
  rcases hlt with ⟨ε, hε, hcε⟩
  have hev : ∀ᶠ n in atTop, (x n : ℝ) < c - ε := Filter.eventually_lt_of_limsup_lt hcε hb.1
  rcases eventually_atTop.1 hev with ⟨N, hN⟩
  have havg : ∀ᶠ n in atTop, prefixAvg x n ≤ c := by
    let B : ℝ := |M| + |c - ε| + 1
    obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) * B / ε)
    refine eventually_atTop.2 ⟨max (N + 1) (K + 1), fun n hn ↦ ?_⟩
    have hnN : N ≤ n := by omega
    have hn_pos : 0 < n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    have hsplit : ∑ i ∈ Finset.range n, (x i : ℝ) =
        ∑ i ∈ Finset.range N, (x i : ℝ) + ∑ i ∈ Finset.Ico N n, (x i : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hnN]
    have h1 : ∑ i ∈ Finset.range N, (x i : ℝ) ≤ (N : ℝ) * M := by
      have := Finset.sum_le_sum (s := Finset.range N) (fun i _ ↦ hM i)
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have h2 : ∑ i ∈ Finset.Ico N n, (x i : ℝ) ≤ ((n - N : ℕ) : ℝ) * (c - ε) := by
      have hle := Finset.sum_le_sum (s := Finset.Ico N n)
        (fun i hi ↦ le_of_lt (hN i (Finset.mem_Ico.1 hi).1))
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
      exact hle
    have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub hnN
    have hBM : M - (c - ε) ≤ B := by
      have := le_abs_self M
      have := neg_abs_le (c - ε)
      dsimp [B]; linarith
    have hNε : (N : ℝ) * B < (n : ℝ) * ε := by
      have hKn : (K : ℝ) < (n : ℝ) := by exact_mod_cast (show K < n by omega)
      have h1' : (N : ℝ) * B / ε < (n : ℝ) := lt_trans hK hKn
      exact (div_lt_iff₀ hε).1 h1'
    have hsum_le : ∑ i ∈ Finset.range n, (x i : ℝ) ≤ (n : ℝ) * c := by
      rw [hsplit]
      rw [hcast] at h2
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hNB : (N : ℝ) * (M - (c - ε)) ≤ (N : ℝ) * B :=
        mul_le_mul_of_nonneg_left hBM hN0
      linarith
    unfold prefixAvg
    exact (div_le_iff₀ hn0).2 (by linarith)
  exact Filter.limsup_le_of_le hba.2.isCoboundedUnder_le havg

/-- Summability of discounted weight sequences for `0 < λ < 1` and bounded weights. -/
theorem summable_valDSum {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1)
    {x : ωSequence ℚ} {m M : ℝ} (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    Summable (fun i : ℕ ↦ (lam : ℝ) ^ i * (x i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast le_of_lt h0
  have hr1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  let B : ℝ := max |m| |M|
  have hdom : Summable (fun i : ℕ ↦ (lam : ℝ) ^ i * B) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right B
  refine Summable.of_norm_bounded hdom fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
  have hx : |(x i : ℝ)| ≤ B := by
    rw [abs_le]
    have h1' := neg_abs_le m
    have h2' := le_abs_self M
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans h1' (hm i))
    · exact le_trans (hM i) (le_trans h2' (le_max_right _ _))
  exact mul_le_mul_of_nonneg_left hx (pow_nonneg hr0 i)

/-- Bounds on `valDSum lam x` for `0 < λ < 1` and weights in `[m, M]`. -/
theorem valDSum_mem_Icc {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1)
    {x : ωSequence ℚ} {m M : ℝ} (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    m / (1 - (lam : ℝ)) ≤ valDSum lam x ∧ valDSum lam x ≤ M / (1 - (lam : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast le_of_lt h0
  have hr1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hs := summable_valDSum h0 h1 hm hM
  have hsum_eq : (∑' i : ℕ, (lam : ℝ) ^ i) = (1 - (lam : ℝ))⁻¹ :=
    tsum_geometric_of_lt_one hr0 hr1
  constructor
  · have hle : (∑' i : ℕ, (lam : ℝ) ^ i * m) ≤ ∑' i : ℕ, (lam : ℝ) ^ i * (x i : ℝ) :=
      Summable.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (hm i) (pow_nonneg hr0 i))
        (hg.mul_right m) hs
    rw [tsum_mul_right, hsum_eq, inv_mul_eq_div] at hle
    exact hle
  · have hle : (∑' i : ℕ, (lam : ℝ) ^ i * (x i : ℝ)) ≤ ∑' i : ℕ, (lam : ℝ) ^ i * M :=
      Summable.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (hM i) (pow_nonneg hr0 i))
        hs (hg.mul_right M)
    rw [tsum_mul_right, hsum_eq, inv_mul_eq_div] at hle
    exact hle

/-- Constant sequence evaluation for `valInf`. -/
theorem valInf_const (c : ℚ) : valInf (ωSequence.const c) = (c : ℝ) := by
  unfold valInf
  exact ciInf_const (ι := ℕ) (a := (c : ℝ))

/-- Constant sequence evaluation for `valSup`. -/
theorem valSup_const (c : ℚ) : valSup (ωSequence.const c) = (c : ℝ) := by
  unfold valSup
  exact ciSup_const (ι := ℕ) (a := (c : ℝ))

/-- Constant sequence evaluation for `valLimInf`. -/
theorem valLimInf_const (c : ℚ) : valLimInf (ωSequence.const c) = (c : ℝ) := by
  unfold valLimInf
  exact Filter.liminf_const (c : ℝ)

/-- Constant sequence evaluation for `valLimSup`. -/
theorem valLimSup_const (c : ℚ) : valLimSup (ωSequence.const c) = (c : ℝ) := by
  unfold valLimSup
  exact Filter.limsup_const (c : ℝ)

/-- Constant sequence evaluation for `valLimInfAvg`. -/
theorem valLimInfAvg_const (c : ℚ) : valLimInfAvg (ωSequence.const c) = (c : ℝ) := by
  unfold valLimInfAvg
  have hev : prefixAvg (ωSequence.const c) =ᶠ[atTop] fun _ ↦ (c : ℝ) := by
    refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [prefixAvg, hn0]
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- Constant sequence evaluation for `valLimSupAvg`. -/
theorem valLimSupAvg_const (c : ℚ) : valLimSupAvg (ωSequence.const c) = (c : ℝ) := by
  unfold valLimSupAvg
  have hev : prefixAvg (ωSequence.const c) =ᶠ[atTop] fun _ ↦ (c : ℝ) := by
    refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp [prefixAvg, hn0]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Constant sequence evaluation for `valDSum`. -/
theorem valDSum_const {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) (c : ℚ) :
    valDSum lam (ωSequence.const c) = (c : ℝ) / (1 - (lam : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast le_of_lt h0
  have hr1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  unfold valDSum
  have hfun : (fun i : ℕ ↦ (lam : ℝ) ^ i * ((ωSequence.const c i : ℚ) : ℝ)) =
      fun i : ℕ ↦ (lam : ℝ) ^ i * (c : ℝ) := by
    ext i; rfl
  rw [hfun, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, inv_mul_eq_div]

/-- Prefix-independence of `valLimInf`. -/
theorem valLimInf_drop (x : ωSequence ℚ) (k : ℕ) :
    valLimInf (x.drop k) = valLimInf x := by
  unfold valLimInf
  exact Filter.liminf_nat_add (fun n ↦ (x n : ℝ)) k

/-- Prefix-independence of `valLimSup`. -/
theorem valLimSup_drop (x : ωSequence ℚ) (k : ℕ) :
    valLimSup (x.drop k) = valLimSup x := by
  unfold valLimSup
  exact Filter.limsup_nat_add (fun n ↦ (x n : ℝ)) k

/-- Helper: shifted prefix averages differ from unshifted ones by `o(1)` for bounded `x`. -/
private theorem tendsto_prefixAvg_drop_sub {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ prefixAvg (x.drop k) n - prefixAvg x (n + k)) atTop (nhds 0) := by
  let B : ℝ := max |m| |M|
  have hxB : ∀ i, |(x i : ℝ)| ≤ B := fun i ↦ by
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le m) (hm i)),
      le_trans (hM i) (le_trans (le_abs_self M) (le_max_right _ _))⟩
  have hsum_drop : ∀ n, ∑ i ∈ Finset.range n, (x.drop k i : ℝ) =
      (∑ i ∈ Finset.range (n + k), (x i : ℝ)) - ∑ i ∈ Finset.range k, (x i : ℝ) := by
    intro n
    have h := Finset.sum_range_add (fun i ↦ (x i : ℝ)) k n
    rw [add_comm k n] at h
    have heq : ∑ i ∈ Finset.range n, (x (k + i) : ℝ) =
        ∑ i ∈ Finset.range n, (x.drop k i : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (x (k + i) : ℝ) = (x (i + k) : ℝ)
      rw [Nat.add_comm]
    linarith
  have hbound : ∀ n ≥ 1, |prefixAvg (x.drop k) n - prefixAvg x (n + k)| ≤
      (2 * (k : ℝ) * B) / (n : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hnk0 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
    unfold prefixAvg
    rw [hsum_drop n]
    set S : ℝ := ∑ i ∈ Finset.range (n + k), (x i : ℝ)
    set T : ℝ := ∑ i ∈ Finset.range k, (x i : ℝ)
    have hdiff : (S - T) / (n : ℝ) - S / ((n + k : ℕ) : ℝ) =
        (S * (k : ℝ) / ((n + k : ℕ) : ℝ) - T) / (n : ℝ) := by
      have hcast : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := Nat.cast_add n k
      rw [hcast]
      have hnk' : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
      have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn0
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hn0]
    gcongr
    have hS : |S| ≤ ((n + k : ℕ) : ℝ) * B := by
      calc |S| ≤ ∑ i ∈ Finset.range (n + k), |(x i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (n + k), B := Finset.sum_le_sum fun i _ ↦ hxB i
        _ = ((n + k : ℕ) : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    have hT : |T| ≤ (k : ℝ) * B := by
      calc |T| ≤ ∑ i ∈ Finset.range k, |(x i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range k, B := Finset.sum_le_sum fun i _ ↦ hxB i
        _ = (k : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    have hSk : |S * (k : ℝ) / ((n + k : ℕ) : ℝ)| ≤ (k : ℝ) * B := by
      rw [abs_div, abs_mul, abs_of_pos hnk0, abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
      rw [div_le_iff₀ hnk0]
      calc |S| * (k : ℝ) ≤ (((n + k : ℕ) : ℝ) * B) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg k)
        _ = (k : ℝ) * B * ((n + k : ℕ) : ℝ) := by ring
    calc |S * (k : ℝ) / ((n + k : ℕ) : ℝ) - T|
        ≤ |S * (k : ℝ) / ((n + k : ℕ) : ℝ)| + |T| := abs_sub _ _
      _ ≤ (k : ℝ) * B + (k : ℝ) * B := add_le_add hSk hT
      _ = 2 * (k : ℝ) * B := by ring
  have hzero : Tendsto (fun n : ℕ ↦ (2 * (k : ℝ) * B) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := 2 * (k : ℝ) * B)).mul tendsto_one_div_atTop_nhds_zero_nat
    have heq : (fun n : ℕ ↦ 2 * (k : ℝ) * B * (1 / (n : ℝ))) =
        fun n : ℕ ↦ (2 * (k : ℝ) * B) / (n : ℝ) := by
      ext n; rw [mul_one_div]
    rw [heq, mul_zero] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero.neg) hzero ?_ ?_
  · exact eventually_atTop.2 ⟨1, fun n hn ↦ (abs_le.1 (hbound n hn)).1⟩
  · exact eventually_atTop.2 ⟨1, fun n hn ↦ (abs_le.1 (hbound n hn)).2⟩

/-- Helper: if `f - g → 0` and both are bounded, then `liminf f = liminf g`. -/
private theorem liminf_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hf : atTop.IsBoundedUnder (· ≤ ·) f ∧ atTop.IsBoundedUnder (· ≥ ·) f)
    (hg : atTop.IsBoundedUnder (· ≤ ·) g ∧ atTop.IsBoundedUnder (· ≥ ·) g)
    (hdiff : Tendsto (fun n ↦ f n - g n) atTop (nhds 0)) :
    Filter.liminf f atTop = Filter.liminf g atTop := by
  have hle : ∀ {u v : ℕ → ℝ},
      (atTop.IsBoundedUnder (· ≤ ·) u ∧ atTop.IsBoundedUnder (· ≥ ·) u) →
      (atTop.IsBoundedUnder (· ≤ ·) v ∧ atTop.IsBoundedUnder (· ≥ ·) v) →
      Tendsto (fun n ↦ u n - v n) atTop (nhds 0) →
      Filter.liminf u atTop ≤ Filter.liminf v atTop := by
    intro u v hu hv h
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    let ε : ℝ := (Filter.liminf u atTop - c) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hu_ev : ∀ᶠ n in atTop, c + ε < u n :=
      Filter.eventually_lt_of_lt_liminf (by dsimp [ε]; linarith) hu.2
    have hd_ev : ∀ᶠ n in atTop, u n - v n < ε := by
      refine (eventually_atTop.2 (Metric.tendsto_atTop.1 h ε hε)).mono fun n hn ↦ ?_
      rw [Real.dist_eq, sub_zero] at hn
      exact (abs_lt.1 hn).2
    have hv_ev : ∀ᶠ n in atTop, c ≤ v n :=
      (hu_ev.and hd_ev).mono fun n ⟨h1, h2⟩ ↦ by linarith
    exact Filter.le_liminf_of_le hv.1.isCoboundedUnder_ge hv_ev
  refine le_antisymm (hle hf hg hdiff) (hle hg hf ?_)
  have := hdiff.neg
  simpa using this

/-- Helper: if `f - g → 0` and both are bounded, then `limsup f = limsup g`. -/
private theorem limsup_eq_of_tendsto_sub_zero {f g : ℕ → ℝ}
    (hf : atTop.IsBoundedUnder (· ≤ ·) f ∧ atTop.IsBoundedUnder (· ≥ ·) f)
    (hg : atTop.IsBoundedUnder (· ≤ ·) g ∧ atTop.IsBoundedUnder (· ≥ ·) g)
    (hdiff : Tendsto (fun n ↦ f n - g n) atTop (nhds 0)) :
    Filter.limsup f atTop = Filter.limsup g atTop := by
  have hle : ∀ {u v : ℕ → ℝ},
      (atTop.IsBoundedUnder (· ≤ ·) u ∧ atTop.IsBoundedUnder (· ≥ ·) u) →
      (atTop.IsBoundedUnder (· ≤ ·) v ∧ atTop.IsBoundedUnder (· ≥ ·) v) →
      Tendsto (fun n ↦ u n - v n) atTop (nhds 0) →
      Filter.limsup u atTop ≤ Filter.limsup v atTop := by
    intro u v hu hv h
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    let ε : ℝ := (c - Filter.limsup v atTop) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hv_ev : ∀ᶠ n in atTop, v n < c - ε :=
      Filter.eventually_lt_of_limsup_lt (by dsimp [ε]; linarith) hv.1
    have hd_ev : ∀ᶠ n in atTop, u n - v n < ε := by
      refine (eventually_atTop.2 (Metric.tendsto_atTop.1 h ε hε)).mono fun n hn ↦ ?_
      rw [Real.dist_eq, sub_zero] at hn
      exact (abs_lt.1 hn).2
    have hu_ev : ∀ᶠ n in atTop, u n ≤ c :=
      (hv_ev.and hd_ev).mono fun n ⟨h1, h2⟩ ↦ by linarith
    exact Filter.limsup_le_of_le hu.2.isCoboundedUnder_le hu_ev
  refine le_antisymm (hle hf hg hdiff) (hle hg hf ?_)
  have := hdiff.neg
  simpa using this

/-- Prefix-independence of `valLimInfAvg` for bounded sequences. -/
theorem valLimInfAvg_drop {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) (k : ℕ) :
    valLimInfAvg (x.drop k) = valLimInfAvg x := by
  have hbd := isBoundedUnder_prefixAvg (x := x.drop k)
    (fun n ↦ hm (n + k)) (fun n ↦ hM (n + k))
  have hbs : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ prefixAvg x (n + k)) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ prefixAvg x (n + k)) := by
    refine ⟨⟨M, eventually_map.2
        (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM (by omega)).2⟩)⟩,
      ⟨m, eventually_map.2
        (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM (by omega)).1⟩)⟩⟩
  unfold valLimInfAvg
  rw [liminf_eq_of_tendsto_sub_zero hbd hbs (tendsto_prefixAvg_drop_sub hm hM k)]
  exact Filter.liminf_nat_add (prefixAvg x) k

/-- Prefix-independence of `valLimSupAvg` for bounded sequences. -/
theorem valLimSupAvg_drop {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) (k : ℕ) :
    valLimSupAvg (x.drop k) = valLimSupAvg x := by
  have hbd := isBoundedUnder_prefixAvg (x := x.drop k)
    (fun n ↦ hm (n + k)) (fun n ↦ hM (n + k))
  have hbs : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ prefixAvg x (n + k)) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ prefixAvg x (n + k)) := by
    refine ⟨⟨M, eventually_map.2
        (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM (by omega)).2⟩)⟩,
      ⟨m, eventually_map.2
        (eventually_atTop.2 ⟨1, fun n hn ↦ (prefixAvg_mem_Icc hm hM (by omega)).1⟩)⟩⟩
  unfold valLimSupAvg
  rw [limsup_eq_of_tendsto_sub_zero hbd hbs (tendsto_prefixAvg_drop_sub hm hM k)]
  exact Filter.limsup_nat_add (prefixAvg x) k

/-- Helper: `liminf (-u) = -limsup u` for bounded real sequences. -/
private theorem liminf_neg_real {u : ℕ → ℝ}
    (hbu : atTop.IsBoundedUnder (· ≤ ·) u) (hbl : atTop.IsBoundedUnder (· ≥ ·) u) :
    Filter.liminf (fun n ↦ -u n) atTop = -Filter.limsup u atTop := by
  have hbu_neg : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ -u n) := by
    rcases hbl with ⟨m, hm⟩
    exact ⟨-m, eventually_map.2 ((eventually_map.1 hm).mono fun n hn ↦ neg_le_neg hn)⟩
  have hbl_neg : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ -u n) := by
    rcases hbu with ⟨M, hM⟩
    exact ⟨-M, eventually_map.2 ((eventually_map.1 hM).mono fun n hn ↦ neg_le_neg hn)⟩
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hev : ∀ᶠ n in atTop, c < -u n := Filter.eventually_lt_of_lt_liminf hc hbl_neg
    have hle : Filter.limsup u atTop ≤ -c :=
      Filter.limsup_le_of_le hbl.isCoboundedUnder_le (hev.mono fun n hn ↦ by linarith)
    linarith
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hlt : Filter.limsup u atTop < -c := by linarith
    have hev : ∀ᶠ n in atTop, u n < -c := Filter.eventually_lt_of_limsup_lt hlt hbu
    exact Filter.le_liminf_of_le hbu_neg.isCoboundedUnder_ge
      (hev.mono fun n hn ↦ le_of_lt (by linarith))

/-- Negation duality for `valInf` / `valSup` on sequences bounded above. -/
theorem valInf_neg {x : ωSequence ℚ} {M : ℝ} (hM : ∀ n, (x n : ℝ) ≤ M) :
    valInf (x.map (-·)) = - valSup x := by
  unfold valInf valSup
  have h : (fun n : ℕ ↦ ((x.map (-·) n : ℚ) : ℝ)) = fun n ↦ -(x n : ℝ) := by
    ext n; simp
  rw [h]
  have hbddA : BddAbove (Set.range fun n : ℕ ↦ (x n : ℝ)) :=
    ⟨M, Set.forall_mem_range.2 hM⟩
  have hbddB : BddBelow (Set.range fun n : ℕ ↦ -(x n : ℝ)) :=
    ⟨-M, Set.forall_mem_range.2 fun n ↦ neg_le_neg (hM n)⟩
  apply le_antisymm
  · have hle : ⨆ n : ℕ, (x n : ℝ) ≤ -(⨅ n : ℕ, -(x n : ℝ)) := by
      refine ciSup_le fun n ↦ ?_
      have := ciInf_le hbddB n
      linarith
    linarith
  · refine le_ciInf fun n ↦ ?_
    have := le_ciSup hbddA n
    linarith

/-- Negation duality for `valSup` / `valInf` on sequences bounded below. -/
theorem valSup_neg {x : ωSequence ℚ} {m : ℝ} (hm : ∀ n, m ≤ (x n : ℝ)) :
    valSup (x.map (-·)) = - valInf x := by
  have h := valInf_neg (x := x.map (-·)) (M := -m)
    (fun n ↦ by simp [hm n])
  have hmap : (x.map (-·)).map (-·) = x := by
    ext n; simp
  rw [hmap] at h
  linarith

/-- Negation duality for `valLimInf` / `valLimSup`. -/
theorem valLimInf_neg {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimInf (x.map (-·)) = - valLimSup x := by
  have hb := isBoundedUnder_of_bounds hm hM
  unfold valLimInf valLimSup
  have h : (fun n : ℕ ↦ ((x.map (-·) n : ℚ) : ℝ)) = fun n ↦ -(x n : ℝ) := by
    ext n; simp
  rw [h]
  exact liminf_neg_real hb.1 hb.2

/-- Negation duality for `valLimSup` / `valLimInf`. -/
theorem valLimSup_neg {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimSup (x.map (-·)) = - valLimInf x := by
  have h := valLimInf_neg (x := x.map (-·)) (m := -M) (M := -m)
    (fun n ↦ by simp [hM n]) (fun n ↦ by simp [hm n])
  have hmap : (x.map (-·)).map (-·) = x := by ext n; simp
  rw [hmap] at h
  linarith

/-- Negation duality for `valLimInfAvg` / `valLimSupAvg`. -/
theorem valLimInfAvg_neg {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimInfAvg (x.map (-·)) = - valLimSupAvg x := by
  have hb := isBoundedUnder_prefixAvg hm hM
  unfold valLimInfAvg valLimSupAvg
  have h : prefixAvg (x.map (-·)) = fun n ↦ -prefixAvg x n := by
    ext n
    simp [prefixAvg, Finset.sum_neg_distrib, neg_div]
  rw [h]
  exact liminf_neg_real hb.1 hb.2

/-- Negation duality for `valLimSupAvg` / `valLimInfAvg`. -/
theorem valLimSupAvg_neg {x : ωSequence ℚ} {m M : ℝ}
    (hm : ∀ n, m ≤ (x n : ℝ)) (hM : ∀ n, (x n : ℝ) ≤ M) :
    valLimSupAvg (x.map (-·)) = - valLimInfAvg x := by
  have h := valLimInfAvg_neg (x := x.map (-·)) (m := -M) (M := -m)
    (fun n ↦ by simp [hM n]) (fun n ↦ by simp [hm n])
  have hmap : (x.map (-·)).map (-·) = x := by ext n; simp
  rw [hmap] at h
  linarith

/-- Negation duality for `valDSum`. -/
theorem valDSum_neg (lam : ℚ) (x : ωSequence ℚ) :
    valDSum lam (x.map (-·)) = - valDSum lam x := by
  unfold valDSum
  have h : (fun i : ℕ ↦ (lam : ℝ) ^ i * ((x.map (-·) i : ℚ) : ℝ)) =
      fun i ↦ -((lam : ℝ) ^ i * (x i : ℝ)) := by
    ext i; simp
  rw [h, tsum_neg]

end ValueFunctions

/-! ### Nondeterministic Quantitative Automata and Decision Problems -/

section Automata

/-- A total nondeterministic quantitative automaton `A = (Sym, Q, init, trans)`
(`main.tex:268-272`). Every state-letter pair has a nonempty finite set of `(weight, nextState)`
transitions. -/
@[ext]
structure QuantAutomaton (Sym Q : Type*) where
  /-- Initial state `s ∈ Q`. -/
  init : Q
  /-- Finite transition function `δ : Q × Sym → Finset (ℚ × Q)`. -/
  trans : Q → Sym → Finset (ℚ × Q)
  /-- Totality (completeness): `|δ(q, a)| ≥ 1` for all `q, a`. -/
  total : ∀ q a, (trans q a).Nonempty

variable {Sym Q : Type*}

/-- A transition `(q, a, x, q')` of `A` (`main.tex:269-270`). -/
@[ext]
structure Transition (A : QuantAutomaton Sym Q) where
  /-- Source state. -/
  src : Q
  /-- Input letter. -/
  letter : Sym
  /-- Rational transition weight `γ(t)`. -/
  weight : ℚ
  /-- Target state. -/
  dst : Q
  /-- Membership `(weight, dst) ∈ δ(src, letter)`. -/
  mem_trans : (weight, dst) ∈ A.trans src letter

/-- Determinism (`main.tex:271`): `|δ(q, a)| = 1` for all `q ∈ Q` and `a ∈ Sym`. -/
def QuantAutomaton.IsDeterministic (A : QuantAutomaton Sym Q) : Prop :=
  ∀ q a, (A.trans q a).card = 1

/-- Characterization of `IsDeterministic`. -/
theorem QuantAutomaton.isDeterministic_iff (A : QuantAutomaton Sym Q) :
    A.IsDeterministic ↔ ∀ q a, (A.trans q a).card = 1 :=
  Iff.rfl

/-- Re-initializing an automaton `A` at a state `q`. -/
def QuantAutomaton.withInit (A : QuantAutomaton Sym Q) (q : Q) : QuantAutomaton Sym Q where
  init := q
  trans := A.trans
  total := A.total

/-- Initial state of `A.withInit q`. -/
@[simp]
theorem QuantAutomaton.withInit_init (A : QuantAutomaton Sym Q) (q : Q) :
    (A.withInit q).init = q := by
  unfold QuantAutomaton.withInit
  rfl

/-- Transition function of `A.withInit q`. -/
@[simp]
theorem QuantAutomaton.withInit_trans (A : QuantAutomaton Sym Q) (q r : Q) (a : Sym) :
    (A.withInit q).trans r a = A.trans r a := by
  unfold QuantAutomaton.withInit
  rfl

/-- Re-initializing `A` at `A.init` recovers `A`. -/
@[simp]
theorem QuantAutomaton.withInit_self (A : QuantAutomaton Sym Q) :
    A.withInit A.init = A := by
  ext <;> simp

/-- A run `ρ` of `A` on an infinite word `w` (`main.tex:274-275`). -/
@[ext]
structure Run (A : QuantAutomaton Sym Q) (w : ωSequence Sym) where
  /-- Infinite state sequence starting at `A.init`. -/
  states : ωSequence Q
  /-- Infinite rational weight sequence `γ(ρ)`. -/
  weights : ωSequence ℚ
  /-- Initial state condition `q_0 = s`. -/
  init_eq : states 0 = A.init
  /-- Step transition validity `(x_i, q_{i+1}) ∈ δ(q_i, w_i)`. -/
  step : ∀ i : ℕ, (weights i, states (i + 1)) ∈ A.trans (states i) (w i)

/-- Every total quantitative automaton has at least one run on every infinite word. -/
theorem QuantAutomaton.nonempty_run (A : QuantAutomaton Sym Q) (w : ωSequence Sym) :
    Nonempty (Run A w) := by
  classical
  let next : ℕ → Q × ℚ := Nat.rec
    (A.init, (A.total A.init (w 0)).choose.1)
    (fun i cur ↦
      let q' := (A.total cur.1 (w i)).choose.2
      (q', (A.total q' (w (i + 1))).choose.1))
  have h0 : (next 0).1 = A.init := rfl
  have hstep : ∀ i, ((next i).2, (next (i + 1)).1) ∈ A.trans (next i).1 (w i) := by
    intro i
    cases i with
    | zero =>
      exact (A.total A.init (w 0)).choose_spec
    | succ j =>
      exact (A.total (next (j + 1)).1 (w (j + 1))).choose_spec
  exact ⟨⟨⟨fun i ↦ (next i).1⟩, ⟨fun i ↦ (next i).2⟩, h0, hstep⟩⟩

/-- A deterministic quantitative automaton has a unique run on every infinite word. -/
theorem QuantAutomaton.subsingleton_run {A : QuantAutomaton Sym Q}
    (hdet : A.IsDeterministic) (w : ωSequence Sym) :
    Subsingleton (Run A w) := by
  refine ⟨fun ρ₁ ρ₂ ↦ ?_⟩
  have hstate : ∀ i, ρ₁.states i = ρ₂.states i := by
    intro i
    induction i with
    | zero => rw [ρ₁.init_eq, ρ₂.init_eq]
    | succ k ih =>
      have h1 := ρ₁.step k
      have h2 := ρ₂.step k
      rw [ih] at h1
      have heq := Finset.card_le_one.1 (le_of_eq (hdet (ρ₂.states k) (w k))) _ h1 _ h2
      exact congrArg Prod.snd heq
  have hweight : ∀ i, ρ₁.weights i = ρ₂.weights i := by
    intro i
    have h1 := ρ₁.step i
    have h2 := ρ₂.step i
    rw [hstate i] at h1
    have heq := Finset.card_le_one.1 (le_of_eq (hdet (ρ₂.states i) (w i))) _ h1 _ h2
    exact congrArg Prod.fst heq
  exact Run.ext (DFunLike.ext _ _ hstate) (DFunLike.ext _ _ hweight)

/-- The finite set of all transition weights occurring in `A`. -/
def QuantAutomaton.weightSet [Fintype Sym] [Fintype Q]
    (A : QuantAutomaton Sym Q) : Finset ℚ :=
  (Finset.univ (α := Q × Sym)).biUnion fun p ↦ (A.trans p.1 p.2).image Prod.fst

/-- `A.weightSet` is nonempty whenever `Sym` is nonempty. -/
theorem QuantAutomaton.weightSet_nonempty [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : A.weightSet.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty Sym›
  obtain ⟨⟨x, q'⟩, hx⟩ := A.total A.init a
  refine ⟨x, ?_⟩
  unfold QuantAutomaton.weightSet
  rw [Finset.mem_biUnion]
  exact ⟨(A.init, a), Finset.mem_univ _, Finset.mem_image.2 ⟨(x, q'), hx, rfl⟩⟩

/-- Every weight appearing along any run of `A` belongs to `A.weightSet`. -/
theorem Run.weight_mem_weightSet [Fintype Sym] [Fintype Q]
    {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w) (i : ℕ) :
    ρ.weights i ∈ A.weightSet := by
  unfold QuantAutomaton.weightSet
  rw [Finset.mem_biUnion]
  exact ⟨(ρ.states i, w i), Finset.mem_univ _,
    Finset.mem_image.2 ⟨(ρ.weights i, ρ.states (i + 1)), ρ.step i, rfl⟩⟩

/-- Minimum transition weight of `A`. -/
noncomputable def QuantAutomaton.minWeight [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : ℚ :=
  A.weightSet.min' A.weightSet_nonempty

/-- Maximum transition weight of `A`. -/
noncomputable def QuantAutomaton.maxWeight [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : ℚ :=
  A.weightSet.max' A.weightSet_nonempty

/-- `A.minWeight` belongs to `A.weightSet`. -/
theorem QuantAutomaton.minWeight_mem_weightSet [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : A.minWeight ∈ A.weightSet :=
  Finset.min'_mem A.weightSet A.weightSet_nonempty

/-- `A.maxWeight` belongs to `A.weightSet`. -/
theorem QuantAutomaton.maxWeight_mem_weightSet [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : A.maxWeight ∈ A.weightSet :=
  Finset.max'_mem A.weightSet A.weightSet_nonempty

/-- `A.minWeight ≤ A.maxWeight`. -/
theorem QuantAutomaton.minWeight_le_maxWeight [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : A.minWeight ≤ A.maxWeight :=
  Finset.min'_le A.weightSet A.maxWeight A.maxWeight_mem_weightSet

/-- Every weight in `A.weightSet` is at least `A.minWeight`. -/
theorem QuantAutomaton.minWeight_le_of_mem [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {x : ℚ} (hx : x ∈ A.weightSet) : A.minWeight ≤ x :=
  Finset.min'_le A.weightSet x hx

/-- Every weight in `A.weightSet` is at most `A.maxWeight`. -/
theorem QuantAutomaton.le_maxWeight_of_mem [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {x : ℚ} (hx : x ∈ A.weightSet) : x ≤ A.maxWeight :=
  Finset.le_max' A.weightSet x hx

/-- Re-initializing `A` does not change `weightSet`. -/
@[simp]
theorem QuantAutomaton.weightSet_withInit [Fintype Sym] [Fintype Q]
    (A : QuantAutomaton Sym Q) (q : Q) :
    (A.withInit q).weightSet = A.weightSet := by
  unfold QuantAutomaton.weightSet
  rfl

/-- Re-initializing `A` does not change `minWeight`. -/
@[simp]
theorem QuantAutomaton.minWeight_withInit [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (q : Q) :
    (A.withInit q).minWeight = A.minWeight := by
  unfold QuantAutomaton.minWeight
  simp [QuantAutomaton.weightSet_withInit]

/-- Re-initializing `A` does not change `maxWeight`. -/
@[simp]
theorem QuantAutomaton.maxWeight_withInit [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (q : Q) :
    (A.withInit q).maxWeight = A.maxWeight := by
  unfold QuantAutomaton.maxWeight
  simp [QuantAutomaton.weightSet_withInit]

/-- Any transition weight of `A` belongs to `A.weightSet`. -/
theorem QuantAutomaton.mem_weightSet_of_trans [Fintype Sym] [Fintype Q]
    {A : QuantAutomaton Sym Q} {q q' : Q} {a : Sym} {x : ℚ}
    (h : (x, q') ∈ A.trans q a) : x ∈ A.weightSet := by
  unfold QuantAutomaton.weightSet
  rw [Finset.mem_biUnion]
  exact ⟨(q, a), Finset.mem_univ _, Finset.mem_image.2 ⟨(x, q'), h, rfl⟩⟩

/-- Every transition weight on any run lies between `A.minWeight` and `A.maxWeight`. -/
theorem Run.weight_bounds [Fintype Sym] [Fintype Q] [Nonempty Sym]
    {A : QuantAutomaton Sym Q} {w : ωSequence Sym} (ρ : Run A w) (i : ℕ) :
    (A.minWeight : ℝ) ≤ (ρ.weights i : ℝ) ∧ (ρ.weights i : ℝ) ≤ (A.maxWeight : ℝ) := by
  have hmem := ρ.weight_mem_weightSet i
  constructor
  · exact_mod_cast Finset.min'_le A.weightSet (ρ.weights i) hmem
  · exact_mod_cast Finset.le_max' A.weightSet (ρ.weights i) hmem

/-- Value of an infinite word `w` under a `Val`-automaton `A` (`main.tex:278`):
`A(w) = sup { Val(γ(ρ)) | ρ is a run of A on w }`. -/
noncomputable def QuantAutomaton.val (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) (w : ωSequence Sym) : ℝ :=
  sSup { y : ℝ | ∃ ρ : Run A w, y = f ρ.weights }

/-- Evaluation of `A.val`. -/
theorem QuantAutomaton.val_eq_sSup (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) (w : ωSequence Sym) :
    A.val f w = sSup { y : ℝ | ∃ ρ : Run A w, y = f ρ.weights } := by
  unfold QuantAutomaton.val
  rfl

/-- Top value of `A` (`main.tex:279`): `⊤_A = sup_{w ∈ Sym^ω} A(w)`. -/
noncomputable def QuantAutomaton.topVal (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) : ℝ :=
  sSup (Set.range (A.val f))

/-- Evaluation of `A.topVal`. -/
theorem QuantAutomaton.topVal_eq_sSup (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) :
    A.topVal f = sSup (Set.range (A.val f)) := by
  unfold QuantAutomaton.topVal
  rfl

/-- Bottom value of `A` (`main.tex:279`): `⊥_A = inf_{w ∈ Sym^ω} A(w)`. -/
noncomputable def QuantAutomaton.botVal (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) : ℝ :=
  sInf (Set.range (A.val f))

/-- Evaluation of `A.botVal`. -/
theorem QuantAutomaton.botVal_eq_sInf (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) :
    A.botVal f = sInf (Set.range (A.val f)) := by
  unfold QuantAutomaton.botVal
  rfl

/-- For a deterministic automaton, `A.val f w` equals `f ρ.weights` for its unique run `ρ`. -/
theorem QuantAutomaton.val_eq_of_isDeterministic {A : QuantAutomaton Sym Q}
    (hdet : A.IsDeterministic) (f : ωSequence ℚ → ℝ) {w : ωSequence Sym} (ρ : Run A w) :
    A.val f w = f ρ.weights := by
  unfold QuantAutomaton.val
  have hsub := A.subsingleton_run hdet w
  have hset : { y : ℝ | ∃ ρ' : Run A w, y = f ρ'.weights } = {f ρ.weights} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ρ', rfl⟩
      rw [Subsingleton.elim ρ' ρ]
    · rintro rfl
      exact ⟨ρ, rfl⟩
  rw [hset, csSup_singleton]

/-- Nonemptiness of `A` with respect to a rational threshold `v` (`main.tex:384`). -/
def QuantAutomaton.IsNonEmpty (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (v : ℚ) : Prop :=
  ∃ w : ωSequence Sym, (v : ℝ) ≤ A.val f w

/-- Characterization of `IsNonEmpty`. -/
theorem QuantAutomaton.isNonEmpty_iff (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (v : ℚ) :
    A.IsNonEmpty f v ↔ ∃ w : ωSequence Sym, (v : ℝ) ≤ A.val f w :=
  Iff.rfl

/-- Universality of `A` with respect to a rational threshold `v` (`main.tex:384`). -/
def QuantAutomaton.IsUniversal (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (v : ℚ) : Prop :=
  ∀ w : ωSequence Sym, (v : ℝ) ≤ A.val f w

/-- Characterization of `IsUniversal`. -/
theorem QuantAutomaton.isUniversal_iff (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (v : ℚ) :
    A.IsUniversal f v ↔ ∀ w : ωSequence Sym, (v : ℝ) ≤ A.val f w :=
  Iff.rfl

/-- Inclusion `A ⊑ B` (`main.tex:386`): `A(w) ≤ B(w)` for all `w ∈ Sym^ω`. -/
def QuantAutomaton.IsIncluded {Q₂ : Type*} (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ)
    (B : QuantAutomaton Sym Q₂) : Prop :=
  ∀ w : ωSequence Sym, A.val f w ≤ B.val f w

/-- Characterization of `IsIncluded`. -/
theorem QuantAutomaton.isIncluded_iff {Q₂ : Type*} (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) (B : QuantAutomaton Sym Q₂) :
    A.IsIncluded f B ↔ ∀ w : ωSequence Sym, A.val f w ≤ B.val f w :=
  Iff.rfl

/-- Equivalence `A ≡ B` (`main.tex:386`): `A(w) = B(w)` for all `w ∈ Sym^ω`. -/
def QuantAutomaton.IsEquiv {Q₂ : Type*} (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ)
    (B : QuantAutomaton Sym Q₂) : Prop :=
  ∀ w : ωSequence Sym, A.val f w = B.val f w

/-- Characterization of `IsEquiv`. -/
theorem QuantAutomaton.isEquiv_iff {Q₂ : Type*} (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) (B : QuantAutomaton Sym Q₂) :
    A.IsEquiv f B ↔ ∀ w : ωSequence Sym, A.val f w = B.val f w :=
  Iff.rfl

/-- Constant-function property (`main.tex:387`): `∃ c ∈ ℝ, ∀ w, A(w) = c`. -/
def QuantAutomaton.IsConstant (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) : Prop :=
  ∃ c : ℝ, ∀ w : ωSequence Sym, A.val f w = c

/-- Characterization of `IsConstant`. -/
theorem QuantAutomaton.isConstant_iff (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) :
    A.IsConstant f ↔ ∃ c : ℝ, ∀ w : ωSequence Sym, A.val f w = c :=
  Iff.rfl

/-- Uniform real bounds on a value function over runs of `A`. -/
def ValBoundedOn (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (L U : ℝ) : Prop :=
  ∀ (w : ωSequence Sym) (ρ : Run A w), L ≤ f ρ.weights ∧ f ρ.weights ≤ U

/-- Characterization of `ValBoundedOn`. -/
theorem valBoundedOn_iff (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (L U : ℝ) :
    ValBoundedOn A f L U ↔ ∀ (w : ωSequence Sym) (ρ : Run A w), L ≤ f ρ.weights ∧ f ρ.weights ≤ U :=
  Iff.rfl

/-- All six non-discounted value functions are bounded in `[minWeight A, maxWeight A]`. -/
theorem valBoundedOn_six [Fintype Sym] [Fintype Q] [Nonempty Sym] (A : QuantAutomaton Sym Q) :
    ValBoundedOn A valInf A.minWeight A.maxWeight ∧
    ValBoundedOn A valSup A.minWeight A.maxWeight ∧
    ValBoundedOn A valLimInf A.minWeight A.maxWeight ∧
    ValBoundedOn A valLimSup A.minWeight A.maxWeight ∧
    ValBoundedOn A valLimInfAvg A.minWeight A.maxWeight ∧
    ValBoundedOn A valLimSupAvg A.minWeight A.maxWeight := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w ρ
    have hb := ρ.weight_bounds
    exact ⟨le_valInf (fun i ↦ (hb i).1),
      le_trans (valInf_le_valLimInf (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
        (le_trans (valLimInf_le_valLimSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
          (le_trans (valLimSup_le_valSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
            (valSup_le (fun i ↦ (hb i).2))))⟩
  · intro w ρ
    have hb := ρ.weight_bounds
    exact ⟨le_trans (le_valInf (fun i ↦ (hb i).1))
      (le_trans (valInf_le_valLimInf (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
        (le_trans (valLimInf_le_valLimSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
          (valLimSup_le_valSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)))),
      valSup_le (fun i ↦ (hb i).2)⟩
  · intro w ρ
    have hb := ρ.weight_bounds
    exact ⟨le_trans (le_valInf (fun i ↦ (hb i).1))
        (valInf_le_valLimInf (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)),
      le_trans (valLimInf_le_valLimSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
        (le_trans (valLimSup_le_valSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
          (valSup_le (fun i ↦ (hb i).2)))⟩
  · intro w ρ
    have hb := ρ.weight_bounds
    exact ⟨le_trans (le_valInf (fun i ↦ (hb i).1))
      (le_trans (valInf_le_valLimInf (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
        (valLimInf_le_valLimSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))),
      le_trans (valLimSup_le_valSup (fun i ↦ (hb i).1) (fun i ↦ (hb i).2))
        (valSup_le (fun i ↦ (hb i).2))⟩
  · intro w ρ
    have hb := ρ.weight_bounds
    have havg := valLimInfAvg_ge_and_valLimSupAvg_le (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)
    exact ⟨havg.1,
      le_trans (valLimInfAvg_le_valLimSupAvg (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)) havg.2⟩
  · intro w ρ
    have hb := ρ.weight_bounds
    have havg := valLimInfAvg_ge_and_valLimSupAvg_le (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)
    exact ⟨le_trans havg.1 (valLimInfAvg_le_valLimSupAvg (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)),
      havg.2⟩

/-- `valDSum lam` is uniformly bounded on runs of `A` for `0 < lam < 1`. -/
theorem valBoundedOn_dsum [Fintype Sym] [Fintype Q] [Nonempty Sym] (A : QuantAutomaton Sym Q)
    {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    ValBoundedOn A (valDSum lam)
      ((A.minWeight : ℝ) / (1 - (lam : ℝ))) ((A.maxWeight : ℝ) / (1 - (lam : ℝ))) := by
  intro w ρ
  have hb := ρ.weight_bounds
  exact valDSum_mem_Icc h0 h1 (fun i ↦ (hb i).1) (fun i ↦ (hb i).2)

/-- For a bounded value function, `A.val f w` lies in `[L, U]`. -/
theorem QuantAutomaton.val_mem_Icc {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ} {L U : ℝ}
    (hb : ValBoundedOn A f L U) (w : ωSequence Sym) :
    L ≤ A.val f w ∧ A.val f w ≤ U := by
  obtain ⟨ρ₀⟩ := A.nonempty_run w
  have hne : { y : ℝ | ∃ ρ : Run A w, y = f ρ.weights }.Nonempty := ⟨f ρ₀.weights, ρ₀, rfl⟩
  have hbdd : BddAbove { y : ℝ | ∃ ρ : Run A w, y = f ρ.weights } :=
    ⟨U, by rintro y ⟨ρ, rfl⟩; exact (hb w ρ).2⟩
  refine ⟨le_trans (hb w ρ₀).1 (le_csSup hbdd ⟨ρ₀, rfl⟩),
    csSup_le hne (by rintro y ⟨ρ, rfl⟩; exact (hb w ρ).2)⟩

/-- Any run gives a lower bound on `A.val f w`. -/
theorem QuantAutomaton.le_val_of_run {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ} {L U : ℝ}
    (hb : ValBoundedOn A f L U) {w : ωSequence Sym} (ρ : Run A w) :
    f ρ.weights ≤ A.val f w := by
  have hbdd : BddAbove { y : ℝ | ∃ ρ' : Run A w, y = f ρ'.weights } :=
    ⟨U, by rintro y ⟨ρ', rfl⟩; exact (hb w ρ').2⟩
  exact le_csSup hbdd ⟨ρ, rfl⟩

/-- Upper bound on `A.val f w` from a uniform upper bound over all runs on `w`. -/
theorem QuantAutomaton.val_le_of_forall_run {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ}
    {w : ωSequence Sym} {c : ℝ} (h : ∀ ρ : Run A w, f ρ.weights ≤ c) :
    A.val f w ≤ c := by
  obtain ⟨ρ₀⟩ := A.nonempty_run w
  exact csSup_le ⟨f ρ₀.weights, ρ₀, rfl⟩ (by rintro y ⟨ρ, rfl⟩; exact h ρ)

/-- `A.val f w ≤ A.topVal f` and `A.botVal f ≤ A.val f w`. -/
theorem QuantAutomaton.botVal_le_val_le_topVal {A : QuantAutomaton Sym Q} {f : ωSequence ℚ → ℝ}
    {L U : ℝ} (hb : ValBoundedOn A f L U) (w : ωSequence Sym) :
    A.botVal f ≤ A.val f w ∧ A.val f w ≤ A.topVal f := by
  have hbddA : BddAbove (Set.range (A.val f)) :=
    ⟨U, by rintro _ ⟨w', rfl⟩; exact (A.val_mem_Icc hb w').2⟩
  have hbddB : BddBelow (Set.range (A.val f)) :=
    ⟨L, by rintro _ ⟨w', rfl⟩; exact (A.val_mem_Icc hb w').1⟩
  exact ⟨csInf_le hbddB ⟨w, rfl⟩, le_csSup hbddA ⟨w, rfl⟩⟩

/-- Bounded value domain `(-∞, T]` in `EReal`, a nontrivial complete linear order with `⊤ = T`
(`main.tex:264,267`). -/
noncomputable abbrev AutomatonDomain (T : ℝ) := Set.Iic (T : EReal)

/-- `AutomatonDomain T` is nontrivial for every `T : ℝ` (`⊥ < (T : EReal)`). -/
instance instNontrivialAutomatonDomain (T : ℝ) : Nontrivial (AutomatonDomain T) :=
  ⟨⟨⟨⊥, Set.mem_Iic.2 bot_le⟩, ⟨(T : EReal), Set.mem_Iic.2 le_rfl⟩, by
    intro h
    have h' : (⊥ : EReal) = (T : EReal) := congrArg Subtype.val h
    exact EReal.coe_ne_bot T h'.symm⟩⟩

/-- View a bounded automaton `A` as a quantitative property into the nontrivial complete linear
order `AutomatonDomain (A.topVal f)` with top element `⊤_A` (`main.tex:267,438,446`). -/
noncomputable def QuantAutomaton.toProperty (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ)
    {L U : ℝ} (hb : ValBoundedOn A f L U) : QuantProperty Sym (AutomatonDomain (A.topVal f)) :=
  fun w ↦ ⟨(A.val f w : EReal),
    Set.mem_Iic.2 (EReal.coe_le_coe_iff.2 (A.botVal_le_val_le_topVal hb w).2)⟩

/-- Coercion of `A.toProperty f hb w` to `EReal` equals `(A.val f w : EReal)`. -/
theorem QuantAutomaton.coe_toProperty (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ)
    {L U : ℝ} (hb : ValBoundedOn A f L U) (w : ωSequence Sym) :
    ((A.toProperty f hb w : AutomatonDomain (A.topVal f)) : EReal) = (A.val f w : EReal) := by
  unfold QuantAutomaton.toProperty
  rfl

/-- `realSafetyClosure` of a bounded real property coincides with the lattice `safetyClosure`
in `AutomatonDomain (A.topVal f)`. -/
theorem coe_safetyClosure_toProperty [Nonempty Sym] (A : QuantAutomaton Sym Q)
    (f : ωSequence ℚ → ℝ) {L U : ℝ} (hb : ValBoundedOn A f L U) (w : ωSequence Sym) :
    ((safetyClosure (A.toProperty f hb) w : AutomatonDomain (A.topVal f)) : EReal) =
      (realSafetyClosure (A.val f) w : EReal) := by
  have hne_w : Nonempty (ωSequence Sym) := ⟨ωSequence.const (Classical.arbitrary Sym)⟩
  have hval_bdd : ∀ u : List Sym,
      BddAbove { z : ℝ | ∃ w' : ωSequence Sym, z = A.val f (u ++ω w') } :=
    fun u ↦ ⟨U, by rintro z ⟨w', rfl⟩; exact (A.val_mem_Icc hb _).2⟩
  have hval_ne : ∀ u : List Sym,
      { z : ℝ | ∃ w' : ωSequence Sym, z = A.val f (u ++ω w') }.Nonempty :=
    fun u ↦ ⟨A.val f (u ++ω Classical.arbitrary _), Classical.arbitrary _, rfl⟩
  have hsup_eq : ∀ u : List Sym,
      ((⨆ w' : ωSequence Sym, A.toProperty f hb (u ++ω w') :
        AutomatonDomain (A.topVal f)) : EReal) =
        ((sSup { z : ℝ | ∃ w' : ωSequence Sym, z = A.val f (u ++ω w') } : ℝ) : EReal) := by
    intro u
    rw [Set.Iic.coe_iSup]
    apply le_antisymm
    · refine iSup_le fun w' ↦ EReal.coe_le_coe_iff.2 ?_
      exact le_csSup (hval_bdd u) ⟨w', rfl⟩
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      cases c with
      | bot => exact bot_le
      | top => exact absurd hc (not_lt_of_ge le_top)
      | coe r =>
        have hr : r < sSup { z : ℝ | ∃ w' : ωSequence Sym, z = A.val f (u ++ω w') } :=
          EReal.coe_lt_coe_iff.1 hc
        obtain ⟨z, ⟨w', rfl⟩, hrz⟩ := exists_lt_of_lt_csSup (hval_ne u) hr
        exact le_trans (EReal.coe_le_coe_iff.2 (le_of_lt hrz))
          (le_iSup (fun w'' : ωSequence Sym ↦ (A.val f (u ++ω w'') : EReal)) w')
  have hset_ne : { y : ℝ | ∃ u : List Sym, IsPrefix u w ∧
      y = sSup { z : ℝ | ∃ w' : ωSequence Sym, z = A.val f (u ++ω w') } }.Nonempty :=
    ⟨_, [], isPrefix_nil w, rfl⟩
  have hset_bdd : BddBelow { y : ℝ | ∃ u : List Sym, IsPrefix u w ∧
      y = sSup { z : ℝ | ∃ w' : ωSequence Sym, z = A.val f (u ++ω w') } } :=
    ⟨L, by
      rintro y ⟨u, _, rfl⟩
      obtain ⟨w₀⟩ := hne_w
      exact le_trans (A.val_mem_Icc hb (u ++ω w₀)).1 (le_csSup (hval_bdd u) ⟨w₀, rfl⟩)⟩
  rw [safetyClosure_eq, Set.Iic.coe_iInf]
  have hinf_le_top :
      (⨅ u : {u : List Sym // IsPrefix u w},
        ((⨆ w' : ωSequence Sym, A.toProperty f hb (u.1 ++ω w') :
          AutomatonDomain (A.topVal f)) : EReal)) ≤ (A.topVal f : EReal) := by
    refine iInf_le_of_le ⟨[], isPrefix_nil w⟩ ?_
    exact (⨆ w' : ωSequence Sym, A.toProperty f hb ([] ++ω w')).2
  rw [inf_eq_right.2 hinf_le_top]
  simp_rw [hsup_eq]
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    cases c with
    | top => exact le_top
    | bot => exact absurd hc (not_lt_of_ge bot_le)
    | coe r =>
      have hr : realSafetyClosure (A.val f) w < r := EReal.coe_lt_coe_iff.1 hc
      obtain ⟨y, ⟨u, hu, rfl⟩, hyr⟩ := exists_lt_of_csInf_lt hset_ne hr
      exact le_trans (iInf_le _ ⟨u, hu⟩) (EReal.coe_le_coe_iff.2 (le_of_lt hyr))
  · refine le_iInf fun u ↦ EReal.coe_le_coe_iff.2 ?_
    exact csInf_le hset_bdd ⟨u.1, u.2, rfl⟩

end Automata

end Papers.arxiv_2501_16088
