module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.BravermanMosselPrep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Probability.Independence.Basic

/-!
# Explicit Adaptive Query-Tree Model and List Medians

This module defines an explicit adaptive pairwise-query oracle decision tree (`QueryProg`) that
tracks exact query counts (`QueryProg.actualQueries`, `QueryProg.maxQueries`) and accessed
upper-triangular pair sets (`QueryProg.QueriesIn`), together with measurability and disjoint-pair
independence under `IsNoisyPredictionModel`. It also provides `listMedian` and its majority
localization lemma `listMedian_mem_Icc`.

## Main definitions

- `Papers.arxiv_2502_00841.QueryProg`: adaptive pairwise-query decision tree over `Fin n`.
- `Papers.arxiv_2502_00841.QueryProg.run`: execution on a `QueryMatrix n`.
- `Papers.arxiv_2502_00841.QueryProg.maxQueries`: worst-case query depth on valid matrices.
- `Papers.arxiv_2502_00841.QueryProg.QueriesIn`: static upper bound on queried pairs.
- `Papers.arxiv_2502_00841.listMedian`: lower median of a list of natural numbers.

## Main results

- `Papers.arxiv_2502_00841.QueryProg.actualQueries_le_maxQueries`: worst-case query bound.
- `Papers.arxiv_2502_00841.QueryProg.measurable_run`: measurability of query-program outputs.
- `Papers.arxiv_2502_00841.QueryProg.indepFun_of_disjoint`: disjoint query programs produce
  independent random outputs under `IsNoisyPredictionModel`.
- `Papers.arxiv_2502_00841.listMedian_mem_Icc`: a strict majority inside `[a, b]` forces the
  median into `[a, b]`.
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-! ### Explicit Adaptive Query-Tree Model (`QueryProg`) -/

/-- An adaptive pairwise-query decision tree over `Fin n` returning a value of type `α`.
Every access to a `QueryMatrix n` passes through a `.query u v` node, so query complexity is
enforced structurally rather than informally. -/
inductive QueryProg (n : ℕ) (α : Type*) where
  /-- Terminate and return `a`. -/
  | ret (a : α) : QueryProg n α
  /-- Query `q(a_u, a_v)` and branch on the `ℤ` answer. -/
  | query (u v : Fin n) (k : ℤ → QueryProg n α) : QueryProg n α

namespace QueryProg

variable {n : ℕ} {α β : Type*}

/-- Execute a query program on a concrete query matrix `q`. -/
def run (q : QueryMatrix n) : QueryProg n α → α
  | ret a => a
  | query u v k => (k (q.val u v)).run q

/-- Exact number of pairwise queries executed on `q`. -/
def actualQueries (q : QueryMatrix n) : QueryProg n α → ℕ
  | ret _ => 0
  | query u v k => 1 + (k (q.val u v)).actualQueries q

/-- Worst-case query depth over all valid `QueryMatrix` outcomes `{-1, 0, 1}`. -/
def maxQueries : QueryProg n α → ℕ
  | ret _ => 0
  | query _ _ k => 1 + max (k 1).maxQueries (max (k (-1)).maxQueries (k 0).maxQueries)

/-- Every execution of `p` on any `QueryMatrix` makes at most `p.maxQueries` queries. -/
theorem actualQueries_le_maxQueries (q : QueryMatrix n) (p : QueryProg n α) :
    p.actualQueries q ≤ p.maxQueries := by
  induction p with
  | ret a => simp [actualQueries, maxQueries]
  | query u v k ih =>
    simp only [actualQueries, maxQueries]
    have hval : q.val u v = 1 ∨ q.val u v = -1 ∨ q.val u v = 0 := by
      by_cases h : u = v
      · subst h; exact Or.inr (Or.inr (q.val_self u))
      · rcases q.pm_one u v h with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
    rcases hval with h1 | h1 | h1
    · rw [h1]; have := ih 1; omega
    · rw [h1]; have := ih (-1); omega
    · rw [h1]; have := ih 0; omega

/-- Sequential composition of query programs. -/
def bind : QueryProg n α → (α → QueryProg n β) → QueryProg n β
  | ret a, f => f a
  | query u v k, f => query u v fun z ↦ (k z).bind f

/-- Functorial map on query programs. -/
def map (f : α → β) (p : QueryProg n α) : QueryProg n β :=
  p.bind fun a ↦ ret (f a)

@[simp]
theorem run_ret (q : QueryMatrix n) (a : α) : (ret a : QueryProg n α).run q = a := by
  rfl

@[simp]
theorem run_query (q : QueryMatrix n) (u v : Fin n) (k : ℤ → QueryProg n α) :
    (query u v k).run q = (k (q.val u v)).run q := by
  rfl

@[simp]
theorem maxQueries_ret (a : α) : (ret a : QueryProg n α).maxQueries = 0 := by
  rfl

theorem maxQueries_query (u v : Fin n) (k : ℤ → QueryProg n α) :
    (query u v k).maxQueries =
      1 + max (k 1).maxQueries (max (k (-1)).maxQueries (k 0).maxQueries) := by
  rfl

@[simp]
theorem run_bind (q : QueryMatrix n) (p : QueryProg n α) (f : α → QueryProg n β) :
    (p.bind f).run q = (f (p.run q)).run q := by
  induction p with
  | ret a => rfl
  | query u v k ih => exact ih (q.val u v)

@[simp]
theorem run_map (q : QueryMatrix n) (f : α → β) (p : QueryProg n α) :
    (p.map f).run q = f (p.run q) := by
  simp [map]

theorem actualQueries_bind (q : QueryMatrix n) (p : QueryProg n α) (f : α → QueryProg n β) :
    (p.bind f).actualQueries q = p.actualQueries q + (f (p.run q)).actualQueries q := by
  induction p with
  | ret a => simp [bind, actualQueries]
  | query u v k ih =>
    simp only [bind, actualQueries, run]
    rw [ih (q.val u v)]
    omega

theorem maxQueries_bind_le (p : QueryProg n α) (f : α → QueryProg n β) {B : ℕ}
    (hf : ∀ a, (f a).maxQueries ≤ B) :
    (p.bind f).maxQueries ≤ p.maxQueries + B := by
  induction p with
  | ret a =>
    simp only [bind, maxQueries, zero_add]
    exact hf a
  | query u v k ih =>
    simp only [bind, maxQueries]
    have h1 := ih 1
    have h2 := ih (-1)
    have h3 := ih 0
    omega

theorem maxQueries_map (f : α → β) (p : QueryProg n α) :
    (p.map f).maxQueries = p.maxQueries := by
  induction p with
  | ret a => rfl
  | query u v k ih =>
    simp only [map, bind, maxQueries]
    change 1 + max ((k 1).map f).maxQueries
      (max ((k (-1)).map f).maxQueries ((k 0).map f).maxQueries) = _
    rw [ih 1, ih (-1), ih 0]

/-- Canonical upper-triangular pair associated with distinct indices `u, v : Fin n`. -/
def pairOf {n : ℕ} (u v : Fin n) (h : u ≠ v) : UpperPair n :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- Two canonical upper-triangular pairs coincide iff they come from the same unordered pair. -/
theorem pairOf_eq_iff {u₁ v₁ u₂ v₂ : Fin n} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    pairOf u₁ v₁ h₁ = pairOf u₂ v₂ h₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hval := congrArg Subtype.val heq
    unfold pairOf at hval
    split_ifs at hval
    · exact Or.inl (Prod.mk.inj hval)
    · exact Or.inr (Prod.mk.inj hval)
    · exact Or.inr ⟨(Prod.mk.inj hval).2, (Prod.mk.inj hval).1⟩
    · exact Or.inl ⟨(Prod.mk.inj hval).2, (Prod.mk.inj hval).1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Subtype.ext
      unfold pairOf
      split_ifs with hlt1 hlt2 hlt2
      · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · rfl
      · rfl
      · exact absurd (le_antisymm (not_lt.mp hlt1) (not_lt.mp hlt2)) h₁.symm

/-- `QueriesIn S p` asserts that every query `(u, v)` made by `p` has `u ≠ v` and its canonical
upper-triangular pair lies in `S`. -/
def QueriesIn (S : Finset (UpperPair n)) : QueryProg n α → Prop
  | ret _ => True
  | query u v k => (∃ h : u ≠ v, pairOf u v h ∈ S) ∧ ∀ z, QueriesIn S (k z)

@[simp]
theorem queriesIn_ret (S : Finset (UpperPair n)) (a : α) : QueriesIn S (ret a) := trivial

theorem queriesIn_query {S : Finset (UpperPair n)} {u v : Fin n} {k : ℤ → QueryProg n α}
    (h : ∃ hne : u ≠ v, pairOf u v hne ∈ S) (hk : ∀ z, QueriesIn S (k z)) :
    QueriesIn S (query u v k) := ⟨h, hk⟩

theorem QueriesIn.mono {S₁ S₂ : Finset (UpperPair n)} (hsub : S₁ ⊆ S₂) {p : QueryProg n α}
    (hp : QueriesIn S₁ p) : QueriesIn S₂ p := by
  induction p with
  | ret _ => trivial
  | query u v k ih =>
    exact ⟨let ⟨h, hmem⟩ := hp.1; ⟨h, hsub hmem⟩, fun z ↦ ih z (hp.2 z)⟩

theorem QueriesIn.bind {S : Finset (UpperPair n)} {p : QueryProg n α} {f : α → QueryProg n β}
    (hp : QueriesIn S p) (hf : ∀ a, QueriesIn S (f a)) : QueriesIn S (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | query u v k ih => exact ⟨hp.1, fun z ↦ ih z (hp.2 z)⟩

theorem QueriesIn.map {S : Finset (UpperPair n)} {p : QueryProg n α} (f : α → β)
    (hp : QueriesIn S p) : QueriesIn S (p.map f) :=
  hp.bind fun _ ↦ trivial

/-- A query program with `QueriesIn S p` factors through the restriction of `q` to `S`. -/
def evalOnTable {S : Finset (UpperPair n)} (p : QueryProg n α) (hp : QueriesIn S p)
    (tab : S → ℤ) : α :=
  match p with
  | ret a => a
  | query u v k =>
    let hne : u ≠ v := hp.1.choose
    let hmem : pairOf u v hne ∈ S := hp.1.choose_spec
    let z : ℤ := if u < v then tab ⟨pairOf u v hne, hmem⟩ else -tab ⟨pairOf u v hne, hmem⟩
    evalOnTable (k z) (hp.2 z) tab

private theorem evalOnTable_congr_arg {S : Finset (UpperPair n)} (k : ℤ → QueryProg n α)
    {a b : ℤ} (hab : a = b) (ha : QueriesIn S (k a)) (hb : QueriesIn S (k b)) (tab : S → ℤ) :
    evalOnTable (k a) ha tab = evalOnTable (k b) hb tab := by
  subst hab
  rfl

theorem evalOnTable_eq_run {S : Finset (UpperPair n)} (p : QueryProg n α) (hp : QueriesIn S p)
    (q : QueryMatrix n) :
    evalOnTable p hp (fun r ↦ q.val r.1.1.1 r.1.1.2) = p.run q := by
  induction p with
  | ret a => rfl
  | query u v k ih =>
    unfold evalOnTable run
    dsimp only
    set hne : u ≠ v := hp.1.choose
    have hz : (if u < v then q.val (pairOf u v hne).1.1 (pairOf u v hne).1.2
        else -q.val (pairOf u v hne).1.1 (pairOf u v hne).1.2) = q.val u v := by
      unfold pairOf
      split_ifs with hlt
      · rfl
      · exact (q.antisymm u v).symm
    rw [evalOnTable_congr_arg k hz _ (hp.2 (q.val u v))]
    exact ih (q.val u v) (hp.2 (q.val u v))

/-- Every query program with `QueriesIn S p` produces a measurable random output under
`IsNoisyPredictionModel` for any measurable space structure on `α`. -/
theorem measurable_run {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    {σStar : Equiv.Perm (Fin n)} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ σStar ε q) {S : Finset (UpperPair n)}
    (p : QueryProg n α) (hp : QueriesIn S p) :
    Measurable (fun ω ↦ p.run (q ω)) := by
  have htab : Measurable (fun ω (r : S) ↦ (q ω).val r.1.1.1 r.1.1.2) :=
    measurable_pi_iff.mpr fun r ↦ h.measurable_entry r.1.1.1 r.1.1.2
  have hrew : (fun ω ↦ p.run (q ω)) =
      (fun tab : S → ℤ ↦ evalOnTable p hp tab) ∘ (fun ω (r : S) ↦ (q ω).val r.1.1.1 r.1.1.2) := by
    funext ω
    exact (evalOnTable_eq_run p hp (q ω)).symm
  rw [hrew]
  exact Measurable.of_discrete.comp htab

/-- Two query programs querying disjoint subsets of `UpperPair n` produce independent outputs
under `IsNoisyPredictionModel`. -/
theorem indepFun_of_disjoint {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    {σStar : Equiv.Perm (Fin n)} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ σStar ε q) {S₁ S₂ : Finset (UpperPair n)}
    (hdisj : Disjoint S₁ S₂)
    {p₁ : QueryProg n α} {p₂ : QueryProg n β}
    (hp₁ : QueriesIn S₁ p₁) (hp₂ : QueriesIn S₂ p₂) :
    IndepFun (fun ω ↦ p₁.run (q ω)) (fun ω ↦ p₂.run (q ω)) μ := by
  have hind := h.indep.indepFun_finset S₁ S₂ hdisj (fun r ↦ h.measurable_entry r.1.1 r.1.2)
  have hcomp := hind.comp (φ := evalOnTable p₁ hp₁) (ψ := evalOnTable p₂ hp₂)
    Measurable.of_discrete Measurable.of_discrete
  have h1 : (evalOnTable p₁ hp₁ ∘ fun ω (r : S₁) ↦ (q ω).val r.1.1.1 r.1.1.2) =
      fun ω ↦ p₁.run (q ω) := by
    funext ω; exact evalOnTable_eq_run p₁ hp₁ (q ω)
  have h2 : (evalOnTable p₂ hp₂ ∘ fun ω (r : S₂) ↦ (q ω).val r.1.1.1 r.1.1.2) =
      fun ω ↦ p₂.run (q ω) := by
    funext ω; exact evalOnTable_eq_run p₂ hp₂ (q ω)
  rwa [h1, h2] at hcomp

end QueryProg

/-! ### List Medians -/

/-- Median of a list of natural numbers (`⌊length / 2⌋`-th entry after sorting). -/
def listMedian (l : List ℕ) : ℕ :=
  (l.mergeSort (· ≤ ·)).getD (l.length / 2) 0

private theorem list_filter_length_eq_card {α : Type*} (s : List α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter fun x ↦ decide (p x)).length =
      ((Finset.univ : Finset (Fin s.length)).filter fun i ↦ p s[i.val]).card := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    change _ = ∑ i : Fin (xs.length + 1), if p (x :: xs)[i.val] then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.filter_cons]
    rw [← Finset.card_filter, ← ih]
    by_cases hx : p x
    · simp [hx, add_comm]
    · simp [hx]

/-- If strictly more than `l.length / 2` entries of `l` lie in `[a, b]`, then `listMedian l` lies
in `[a, b]`. -/
theorem listMedian_mem_Icc {l : List ℕ} {a b : ℕ} (hne : 0 < l.length)
    (hmaj : l.length / 2 < (l.filter fun x ↦ decide (a ≤ x ∧ x ≤ b)).length) :
    a ≤ listMedian l ∧ listMedian l ≤ b := by
  let s := l.mergeSort (· ≤ ·)
  have hperm : s.Perm l := List.mergeSort_perm l (· ≤ ·)
  have hslen : s.length = l.length := hperm.length_eq
  have hsort : s.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) l
  have hmid_lt : l.length / 2 < s.length := by omega
  have hmed_eq : listMedian l = s[l.length / 2]'hmid_lt := by
    unfold listMedian
    simp [s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt]
  rw [hmed_eq]
  have hcount : (s.filter fun x ↦ decide (a ≤ x ∧ x ≤ b)).length =
      (l.filter fun x ↦ decide (a ≤ x ∧ x ≤ b)).length :=
    (hperm.filter _).length_eq
  have hcount_gt : l.length / 2 < (s.filter fun x ↦ decide (a ≤ x ∧ x ≤ b)).length := by omega
  have hmono : ∀ i j : Fin s.length, i.val ≤ j.val → s[i.val] ≤ s[j.val] := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq; rw [this]
    · exact List.pairwise_iff_getElem.mp hsort i.val j.val i.isLt j.isLt hlt
  have hfilter_eq_card : (s.filter fun x ↦ decide (a ≤ x ∧ x ≤ b)).length =
      ((Finset.univ : Finset (Fin s.length)).filter fun i ↦ a ≤ s[i.val] ∧ s[i.val] ≤ b).card :=
    list_filter_length_eq_card s (fun x ↦ a ≤ x ∧ x ≤ b)
  constructor
  · by_contra hlt
    push Not at hlt
    have hsub : ((Finset.univ : Finset (Fin s.length)).filter
          fun i ↦ a ≤ s[i.val] ∧ s[i.val] ≤ b) ⊆
        (Finset.univ : Finset (Fin s.length)).filter fun i ↦ l.length / 2 < i.val := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hle
      push Not at hle
      have hsi : s[i.val] ≤ s[l.length / 2]'hmid_lt :=
        hmono i ⟨l.length / 2, hmid_lt⟩ hle
      omega
    have hcard_le : ((Finset.univ : Finset (Fin s.length)).filter
        fun i ↦ l.length / 2 < i.val).card ≤ s.length - (l.length / 2 + 1) := by
      have hinj : Set.InjOn (fun i : Fin s.length ↦ i.val - (l.length / 2 + 1))
          ((Finset.univ : Finset (Fin s.length)).filter fun i ↦ l.length / 2 < i.val) := by
        intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        dsimp only at heq
        exact Fin.ext (by omega)
      have hto : ((Finset.univ : Finset (Fin s.length)).filter fun i ↦ l.length / 2 < i.val).image
          (fun i : Fin s.length ↦ i.val - (l.length / 2 + 1)) ⊆
          Finset.range (s.length - (l.length / 2 + 1)) := by
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by have := i.isLt; omega)
      calc _ = _ := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (s.length - (l.length / 2 + 1))).card := Finset.card_le_card hto
        _ = s.length - (l.length / 2 + 1) := Finset.card_range _
    have hle := (Finset.card_le_card hsub).trans hcard_le
    omega
  · by_contra hgt
    push Not at hgt
    have hsub : ((Finset.univ : Finset (Fin s.length)).filter
          fun i ↦ a ≤ s[i.val] ∧ s[i.val] ≤ b) ⊆
        (Finset.univ : Finset (Fin s.length)).filter fun i ↦ i.val < l.length / 2 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      push Not at hge
      have hsi : s[l.length / 2]'hmid_lt ≤ s[i.val] :=
        hmono ⟨l.length / 2, hmid_lt⟩ i hge
      omega
    have hcard_le : ((Finset.univ : Finset (Fin s.length)).filter
        fun i ↦ i.val < l.length / 2).card ≤ l.length / 2 := by
      have hinj : Set.InjOn (fun i : Fin s.length ↦ i.val)
          ((Finset.univ : Finset (Fin s.length)).filter fun i ↦ i.val < l.length / 2) :=
        fun _ _ _ _ h ↦ Fin.ext h
      have hto : ((Finset.univ : Finset (Fin s.length)).filter fun i ↦ i.val < l.length / 2).image
          (fun i : Fin s.length ↦ i.val) ⊆ Finset.range (l.length / 2) := by
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      calc _ = _ := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (l.length / 2)).card := Finset.card_le_card hto
        _ = l.length / 2 := Finset.card_range _
    have hle := (Finset.card_le_card hsub).trans hcard_le
    omega

end Papers.arxiv_2502_00841
