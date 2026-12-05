module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler,
   "Probabilistic Programming Meets Automata Theory: Exact Inference using Weighted Automata",
   arXiv:2512.13185, https://arxiv.org/abs/2512.13185. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2512_13185.Operations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Commutative Guard DFAs, Automata-Theoretic Product, and Normalization

This module formalizes the automata-theoretic conditioning product and posterior normalization
constructions from Section 3 of Geißler and Winkler (`arXiv:2512.13185`,
`main.tex:678-679, 719`):

- Commutative guard DFAs `GuardDFA V B` over variable increments `V` recognizing valuation
  predicates (`main.tex:719`).
- Automata-theoretic product `guardProd A G` (`A × G`, `main.tex:678`), proved to compute the
  exact Hadamard/conditioning restriction `coeff σ ‖A × G‖ = if G.accepts σ then coeff σ ‖A‖
  else 0` while preserving `IsPGA` and `HasScalarBoundary`.
- Posterior normalization `normalizePGA A` (`main.tex:376, 679`), reweighing initial states by
  `1 / totalMass ‖A‖` and bridged to Mathlib's `PMF.normalize` and `PMF.filter`.
-/

public section

namespace Papers.arxiv_2512_13185

open scoped ENNReal NNReal

universe u v w

/-! ### Commutative Guard DFAs and Automata-Theoretic Product (`main.tex:678, 719`) -/

/-- A commutative deterministic finite automaton over variable increments `V` recognizing a
predicate on valuations `V →₀ ℕ` (used for rectangular guards in `if` and `observe`,
`main.tex:678, 719`). -/
@[ext]
structure GuardDFA (V : Type u) (B : Type w) where
  /-- Initial state of the guard automaton. -/
  start : B
  /-- State transition triggered by incrementing variable `x`. -/
  step : B → V → B
  /-- Acceptance predicate on guard states. -/
  accept : B → Bool
  /-- Commutativity of variable-increment transitions so runs depend only on total counts. -/
  step_comm : ∀ (b : B) (x y : V), step (step b x) y = step (step b y) x

namespace GuardDFA

variable {V : Type u}

/-- Endomorphism of `B` given by stepping on variable `x`. -/
def stepEnd {B : Type w} (G : GuardDFA V B) (x : V) : Function.End B :=
  fun b ↦ G.step b x

/-- Evaluation of `stepEnd`. -/
@[simp]
theorem stepEnd_apply {B : Type w} (G : GuardDFA V B) (x : V) (b : B) :
    G.stepEnd x b = G.step b x := by
  rw [stepEnd]

/-- Any two variable step endomorphisms commute. -/
theorem stepEnd_commute {B : Type w} (G : GuardDFA V B) (x y : V) :
    Commute (G.stepEnd x) (G.stepEnd y) := by
  funext b
  exact G.step_comm b y x

/-- Monoid action of `V →₀ ℕ` on `B` induced by a commutative `GuardDFA`. -/
noncomputable def runEnd {B : Type w} (G : GuardDFA V B) (σ : V →₀ ℕ) : Function.End B :=
  σ.support.noncommProd (fun x ↦ (G.stepEnd x) ^ (σ x))
    (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ x) (σ y))

/-- Running `G` from state `b` on a valuation `σ : V →₀ ℕ`. -/
noncomputable def run {B : Type w} (G : GuardDFA V B) (b : B) (σ : V →₀ ℕ) : B :=
  G.runEnd σ b

/-- Acceptance predicate of `G` on a valuation `σ : V →₀ ℕ`. -/
noncomputable def accepts {B : Type w} (G : GuardDFA V B) (σ : V →₀ ℕ) : Bool :=
  G.accept (G.run G.start σ)

/-- Characterization of `GuardDFA.accepts`. -/
theorem accepts_eq {B : Type w} (G : GuardDFA V B) (σ : V →₀ ℕ) :
    G.accepts σ = G.accept (G.run G.start σ) := by
  rw [accepts]

/-- Running `G` on a single-variable valuation `Finsupp.single x m` applies `(G.stepEnd x) ^ m`. -/
theorem run_single {B : Type w} (G : GuardDFA V B) (b : B) (x : V) (m : ℕ) :
    G.run b (Finsupp.single x m) = ((G.stepEnd x) ^ m) b := by
  classical
  by_cases hm : m = 0
  · subst hm
    have hsupp : (Finsupp.single x 0).support = ∅ := by
      rw [Finsupp.single_zero, Finsupp.support_zero]
    rw [run, runEnd]
    have hprod : (Finsupp.single x 0).support.noncommProd
        (fun y ↦ (G.stepEnd y) ^ (Finsupp.single x 0 y))
        (fun y _ z _ _ ↦ (G.stepEnd_commute y z).pow_pow _ _) = 1 := by
      exact (Finset.noncommProd_congr hsupp (fun _ _ ↦ rfl) _).trans
        (Finset.noncommProd_empty _ _)
    rw [hprod, pow_zero]
  · have hsupp : (Finsupp.single x m).support = {x} := by
      ext y
      simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.single_eq_same, ne_eq, hm, not_false_eq_true]
      · simp only [Finsupp.single_eq_of_ne hy, ne_eq, not_true_eq_false, hy]
    rw [run, runEnd]
    have hprod : (Finsupp.single x m).support.noncommProd
        (fun y ↦ (G.stepEnd y) ^ (Finsupp.single x m y))
        (fun y _ z _ _ ↦ (G.stepEnd_commute y z).pow_pow _ _) = (G.stepEnd x) ^ m := by
      refine (Finset.noncommProd_congr hsupp (fun _ _ ↦ rfl) _).trans ?_
      rw [Finset.noncommProd_singleton, Finsupp.single_eq_same]
    rw [hprod]

/-- Two `GuardDFA`s with identical `step` functions have identical `run` functions. -/
theorem run_congr_step {B : Type w} {G₁ G₂ : GuardDFA V B} (hstep : G₁.step = G₂.step)
    (b : B) (σ : V →₀ ℕ) :
    G₁.run b σ = G₂.run b σ := by
  cases G₁
  cases G₂
  simp only at hstep
  subst hstep
  rfl

/-- Running `G` on the zero valuation fixes the state. -/
@[simp]
theorem run_zero {B : Type w} (G : GuardDFA V B) (b : B) :
    G.run b 0 = b := by
  rw [run, runEnd]
  have hprod : (0 : V →₀ ℕ).support.noncommProd
      (fun x ↦ (G.stepEnd x) ^ ((0 : V →₀ ℕ) x))
      (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow _ _) = 1 :=
    (Finset.noncommProd_congr Finsupp.support_zero (fun _ _ ↦ rfl) _).trans
      (Finset.noncommProd_empty _ _)
  rw [hprod]
  rfl

/-- Running `G` on a single variable increment `Finsupp.single x 1` applies `G.step`. -/
@[simp]
theorem run_single_one {B : Type w} (G : GuardDFA V B) (b : B) (x : V) :
    G.run b (Finsupp.single x 1) = G.step b x := by
  rw [run_single, pow_one, stepEnd_apply]

private lemma noncommProd_subset_of_eq_one {α β : Type*} [Monoid β]
    {s t : Finset α} (hst : s ⊆ t) {f : α → β}
    (comm : (t : Set α).Pairwise (Function.onFun Commute f))
    (h1 : ∀ x ∈ t, x ∉ s → f x = 1) :
    t.noncommProd f comm = s.noncommProd f (comm.mono (by exact_mod_cast hst)) := by
  classical
  have hcard : ∀ n (t : Finset α), (t \ s).card = n →
      ∀ (hst : s ⊆ t) (comm : (t : Set α).Pairwise (Function.onFun Commute f))
        (h1 : ∀ x ∈ t, x ∉ s → f x = 1),
      t.noncommProd f comm = s.noncommProd f (comm.mono (by exact_mod_cast hst)) := by
    intro n
    induction n with
    | zero =>
      intro t h0 hst comm _
      have heq : t = s := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact Finset.Subset.antisymm h0 hst
      exact Finset.noncommProd_congr heq (fun _ _ ↦ rfl) comm
    | succ k ih =>
      intro t hk hst comm h1
      have hne : (t \ s).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      rw [Finset.mem_sdiff] at ha
      let t' := t.erase a
      have ht : insert a t' = t := Finset.insert_erase ha.1
      have ha' : a ∉ t' := Finset.notMem_erase a t
      have hst' : s ⊆ t' := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxa ↦ ha.2 (hxa ▸ hx), hst hx⟩
      have hcard' : (t' \ s).card = k := by
        have hsdiff : t' \ s = (t \ s).erase a := by
          ext x
          simp only [t', Finset.mem_sdiff, Finset.mem_erase]
          tauto
        rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha), hk]
        omega
      refine (Finset.noncommProd_congr ht.symm (fun _ _ ↦ rfl) comm).trans ?_
      refine (Finset.noncommProd_insert_of_notMem t' a f _ ha').trans ?_
      rw [h1 a ha.1 ha.2, one_mul]
      exact ih t' hcard' hst' _ (fun x hx hxs ↦ h1 x (Finset.mem_of_mem_erase hx) hxs)
  exact hcard (t \ s).card t rfl hst comm h1

private lemma runEnd_eq_of_support_subset {B : Type w} (G : GuardDFA V B) (σ : V →₀ ℕ)
    (s : Finset V) (hs : σ.support ⊆ s) :
    G.runEnd σ = s.noncommProd (fun x ↦ (G.stepEnd x) ^ (σ x))
      (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ x) (σ y)) := by
  classical
  rw [runEnd]
  have h1 : ∀ x ∈ s, x ∉ σ.support → (G.stepEnd x) ^ (σ x) = 1 := by
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  exact (noncommProd_subset_of_eq_one hs
    (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ x) (σ y)) h1).symm

/-- `runEnd` is multiplicative in valuations (`runEnd (σ₁ + σ₂) = runEnd σ₂ * runEnd σ₁`). -/
theorem runEnd_add {B : Type w} (G : GuardDFA V B) (σ₁ σ₂ : V →₀ ℕ) :
    G.runEnd (σ₁ + σ₂) = G.runEnd σ₂ * G.runEnd σ₁ := by
  classical
  let s : Finset V := σ₁.support ∪ σ₂.support
  have hs₁ : σ₁.support ⊆ s := Finset.subset_union_left
  have hs₂ : σ₂.support ⊆ s := Finset.subset_union_right
  have hs₁₂ : (σ₁ + σ₂).support ⊆ s := Finsupp.support_add
  rw [runEnd_eq_of_support_subset G (σ₁ + σ₂) s hs₁₂,
    runEnd_eq_of_support_subset G σ₁ s hs₁,
    runEnd_eq_of_support_subset G σ₂ s hs₂]
  have hpow : ∀ x ∈ s,
      (G.stepEnd x) ^ ((σ₁ + σ₂) x) = (G.stepEnd x) ^ (σ₂ x) * (G.stepEnd x) ^ (σ₁ x) := by
    intro x _
    rw [Finsupp.add_apply, add_comm, pow_add]
  have hcongr :
      s.noncommProd (fun x ↦ (G.stepEnd x) ^ ((σ₁ + σ₂) x))
        (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow _ _) =
      s.noncommProd ((fun x ↦ (G.stepEnd x) ^ (σ₂ x)) * (fun x ↦ (G.stepEnd x) ^ (σ₁ x)))
        (Finset.noncommProd_mul_distrib_aux
          (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ₂ x) (σ₂ y))
          (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ₁ x) (σ₁ y))
          (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ₁ x) (σ₂ y))) :=
    Finset.noncommProd_congr rfl hpow _
  rw [hcongr]
  exact Finset.noncommProd_mul_distrib (s := s)
    (fun x ↦ (G.stepEnd x) ^ (σ₂ x))
    (fun x ↦ (G.stepEnd x) ^ (σ₁ x))
    (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ₂ x) (σ₂ y))
    (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ₁ x) (σ₁ y))
    (fun x _ y _ _ ↦ (G.stepEnd_commute x y).pow_pow (σ₁ x) (σ₂ y))

/-- Composition law for `GuardDFA.run`: running `σ₁` then `σ₂` equals running `σ₁ + σ₂`. -/
theorem run_add {B : Type w} (G : GuardDFA V B) (b : B) (σ₁ σ₂ : V →₀ ℕ) :
    G.run (G.run b σ₁) σ₂ = G.run b (σ₁ + σ₂) := by
  simp only [run, runEnd_add]
  rfl

end GuardDFA

section ProductAndNorm

variable {V : Type u}

/-- Automata-theoretic product `A × G` of a weighted automaton `A` with a commutative guard
DFA `G` (`main.tex:678`). -/
noncomputable def guardProd {Q : Type v} {B : Type w}
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) (G : GuardDFA V B) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (Q × B) := by
  classical
  exact
    { trans := fun pb₁ pb₂ ↦
        if pb₂.2 = G.run pb₁.2 (labelInc (A.trans pb₁.1 pb₂.1)) then A.trans pb₁.1 pb₂.1 else 0
      init := fun pb ↦ if pb.2 = G.start then A.init pb.1 else 0
      final := fun pb ↦ if G.accept pb.2 then A.final pb.1 else 0 }

/-- Transition matrix entry of `guardProd A G`. -/
theorem guardProd_trans {Q : Type v} {B : Type w} [DecidableEq B]
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) (G : GuardDFA V B)
    (pb₁ pb₂ : Q × B) :
    (guardProd A G).trans pb₁ pb₂ =
      if pb₂.2 = G.run pb₁.2 (labelInc (A.trans pb₁.1 pb₂.1)) then A.trans pb₁.1 pb₂.1 else 0 := by
  rw [guardProd]
  by_cases h : pb₂.2 = G.run pb₁.2 (labelInc (A.trans pb₁.1 pb₂.1)) <;> simp only [h, ↓reduceIte]

/-- Initial weight entry of `guardProd A G`. -/
theorem guardProd_init {Q : Type v} {B : Type w} [DecidableEq B]
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) (G : GuardDFA V B) (pb : Q × B) :
    (guardProd A G).init pb = if pb.2 = G.start then A.init pb.1 else 0 := by
  rw [guardProd]
  by_cases h : pb.2 = G.start <;> simp only [h, ↓reduceIte]

/-- Final weight entry of `guardProd A G`. -/
theorem guardProd_final {Q : Type v} {B : Type w}
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) (G : GuardDFA V B) (pb : Q × B) :
    (guardProd A G).final pb = if G.accept pb.2 then A.final pb.1 else 0 := by
  rw [guardProd]

/-- `guardProd` preserves admissibility in `admissibleLabels V`. -/
theorem guardProd_isAdmissible {Q : Type v} {B : Type w}
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (G : GuardDFA V B)
    (hA : A.IsAdmissible (admissibleLabels V)) :
    (guardProd A G).IsAdmissible (admissibleLabels V) := by
  classical
  refine WeightedAutomaton.IsAdmissible.mk (fun pb₁ pb₂ ↦ ?_) (fun pb ↦ ?_) (fun pb ↦ ?_)
  · simp only [guardProd]
    split_ifs
    · exact hA.trans_mem pb₁.1 pb₂.1
    · exact zero_mem_admissibleLabels V
  · simp only [guardProd]
    split_ifs
    · exact hA.init_mem pb.1
    · exact zero_mem_admissibleLabels V
  · simp only [guardProd]
    split_ifs
    · exact hA.final_mem pb.1
    · exact zero_mem_admissibleLabels V

/-- `guardProd` preserves `HasScalarBoundary`. -/
theorem guardProd_hasScalarBoundary {Q : Type v} {B : Type w}
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (G : GuardDFA V B)
    (hB : HasScalarBoundary A) :
    HasScalarBoundary (guardProd A G) := by
  classical
  rw [hasScalarBoundary_iff] at hB ⊢
  refine ⟨fun pb ↦ ?_, fun pb ↦ ?_⟩
  · simp only [guardProd]
    split_ifs
    · exact hB.1 pb.1
    · exact ⟨0, by simp only [ENNReal.coe_zero, map_zero]⟩
  · simp only [guardProd]
    split_ifs
    · exact hB.2 pb.1
    · exact ⟨0, by simp only [ENNReal.coe_zero, map_zero]⟩

private lemma guardProd_trans_pow_coeff {Q : Type v} {B : Type w}
    [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq B]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (G : GuardDFA V B)
    (hA : A.IsAdmissible (admissibleLabels V)) (n : ℕ) :
    ∀ (p q : Q) (b₁ b₂ : B) (σ : V →₀ ℕ),
      MvPowerSeries.coeff σ (((guardProd A G).trans ^ n) (p, b₁) (q, b₂)) =
        if b₂ = G.run b₁ σ then MvPowerSeries.coeff σ ((A.trans ^ n) p q) else 0 := by
  classical
  induction n with
  | zero =>
    intro p q b₁ b₂ σ
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases hpq : p = q
    · subst hpq
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [true_and, ↓reduceIte, MvPowerSeries.coeff_one]
        by_cases hσ : σ = 0
        · subst hσ
          simp only [GuardDFA.run_zero, ↓reduceIte]
        · simp only [hσ, ↓reduceIte, ite_self]
      · simp only [hb, and_false, ↓reduceIte, map_zero]
        by_cases hσ : σ = 0
        · subst hσ
          simp only [GuardDFA.run_zero, Ne.symm hb, ↓reduceIte]
        · simp only [MvPowerSeries.coeff_one, hσ, ↓reduceIte, ite_self]
    · simp only [hpq, false_and, ↓reduceIte, map_zero, ite_self]
  | succ k ih =>
    intro p q b₁ b₂ σ
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum,
      Fintype.sum_prod_type]
    have hstep : ∀ (r : Q) (b' : B),
        MvPowerSeries.coeff σ ((guardProd A G).trans (p, b₁) (r, b') *
          ((guardProd A G).trans ^ k) (r, b') (q, b₂)) =
        ∑ τ ∈ Finset.antidiagonal σ,
          if b' = G.run b₁ τ.1 ∧ b₂ = G.run b' τ.2 then
            MvPowerSeries.coeff τ.1 (A.trans p r) * MvPowerSeries.coeff τ.2 ((A.trans ^ k) r q)
          else 0 := by
      intro r b'
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [ih r q b' b₂ τ.2]
      simp only [guardProd]
      have hlabel := admissible_eq_monomial_labelInc (hA.trans_mem p r)
      by_cases hτ1 : τ.1 = labelInc (A.trans p r)
      · rw [hτ1]
        by_cases hb1 : b' = G.run b₁ (labelInc (A.trans p r))
        · subst hb1
          by_cases hb2 : b₂ = G.run (G.run b₁ (labelInc (A.trans p r))) τ.2
          · simp only [hb2, and_self, ↓reduceIte]
          · simp only [hb2, and_false, ↓reduceIte, mul_zero]
        · simp only [hb1, false_and, ↓reduceIte, map_zero, zero_mul]
      · have hcz : MvPowerSeries.coeff τ.1 (A.trans p r) = 0 := by
          rw [hlabel, MvPowerSeries.coeff_monomial]
          simp only [hτ1, ↓reduceIte]
        split_ifs <;> simp only [hcz, map_zero, zero_mul, mul_zero]
    have hsumR : ∀ r : Q,
        (∑ b' : B, MvPowerSeries.coeff σ ((guardProd A G).trans (p, b₁) (r, b') *
          ((guardProd A G).trans ^ k) (r, b') (q, b₂))) =
        if b₂ = G.run b₁ σ then
          MvPowerSeries.coeff σ (A.trans p r * (A.trans ^ k) r q)
        else 0 := by
      intro r
      simp_rw [hstep r]
      rw [Finset.sum_comm, MvPowerSeries.coeff_mul]
      by_cases hb : b₂ = G.run b₁ σ
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        rw [Finset.mem_antidiagonal] at hτ
        rw [Finset.sum_eq_single (G.run b₁ τ.1)]
        · simp only [GuardDFA.run_add, hτ, and_self, ↓reduceIte]
        · intro b' _ hb'
          simp only [hb', false_and, ↓reduceIte]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · simp only [hb, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro τ hτ
        rw [Finset.mem_antidiagonal] at hτ
        apply Finset.sum_eq_zero
        intro b' _
        have hfalse : ¬ (b' = G.run b₁ τ.1 ∧ b₂ = G.run b' τ.2) := by
          rintro ⟨h1, h2⟩
          apply hb
          rw [h2, h1, GuardDFA.run_add, hτ]
        simp only [hfalse, ↓reduceIte]
    simp_rw [hsumR]
    by_cases hb : b₂ = G.run b₁ σ
    · simp only [hb, ↓reduceIte]
    · simp only [hb, ↓reduceIte, Finset.sum_const_zero]

/-- Exact Hadamard-product / conditioning semantics of `guardProd A G` (`main.tex:678`):
`coeff σ ‖A × G‖ = if G.accepts σ then coeff σ ‖A‖ else 0`. -/
theorem guardProd_semantics {Q : Type v} {B : Type w}
    [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq B]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (G : GuardDFA V B)
    (hA : A.IsAdmissible (admissibleLabels V)) (hB : HasScalarBoundary A) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (guardProd A G).semantics =
      if G.accepts σ then MvPowerSeries.coeff σ A.semantics else 0 := by
  classical
  rw [hasScalarBoundary_iff] at hB
  rw [WeightedAutomaton.semantics_eq_omegaSum_pow, WeightedAutomaton.semantics_eq_omegaSum_pow,
    coeff_omegaSum, coeff_omegaSum]
  have hterm : ∀ n : ℕ,
      MvPowerSeries.coeff σ
        (∑ pb₁ : Q × B, ∑ pb₂ : Q × B,
          (guardProd A G).init pb₁ * ((guardProd A G).trans ^ n) pb₁ pb₂ *
            (guardProd A G).final pb₂) =
      if G.accepts σ then
        MvPowerSeries.coeff σ
          (∑ p : Q, ∑ q : Q, A.init p * (A.trans ^ n) p q * A.final q)
      else 0 := by
    intro n
    simp only [map_sum, Fintype.sum_prod_type]
    have hinner : ∀ (p q : Q),
        (∑ b₁ : B, ∑ b₂ : B,
          MvPowerSeries.coeff σ ((guardProd A G).init (p, b₁) *
            ((guardProd A G).trans ^ n) (p, b₁) (q, b₂) * (guardProd A G).final (q, b₂))) =
        if G.accepts σ then
          MvPowerSeries.coeff σ (A.init p * (A.trans ^ n) p q * A.final q)
        else 0 := by
      intro p q
      obtain ⟨r₁, hr₁⟩ := hB.1 p
      obtain ⟨r₂, hr₂⟩ := hB.2 q
      rw [Finset.sum_eq_single G.start]
      · rw [Finset.sum_eq_single (G.run G.start σ)]
        · have hinit : (guardProd A G).init (p, G.start) = MvPowerSeries.C (r₁ : ℝ≥0∞) := by
            simp only [guardProd, ↓reduceIte, hr₁]
          have hfin : (guardProd A G).final (q, G.run G.start σ) =
              if G.accept (G.run G.start σ) = true then MvPowerSeries.C (r₂ : ℝ≥0∞) else 0 := by
            simp only [guardProd, hr₂]
          rw [hinit, hfin, hr₁, hr₂]
          cases hacc : G.accept (G.run G.start σ) with
          | true =>
            have hacc' : G.accepts σ = true := by rw [GuardDFA.accepts_eq, hacc]
            simp only [hacc', ↓reduceIte]
            rw [mul_assoc, MvPowerSeries.coeff_C_mul, mul_comm _ (MvPowerSeries.C (r₂ : ℝ≥0∞)),
              MvPowerSeries.coeff_C_mul, guardProd_trans_pow_coeff G hA n p q G.start _ σ]
            simp only [↓reduceIte]
            rw [mul_assoc, MvPowerSeries.coeff_C_mul, mul_comm _ (MvPowerSeries.C (r₂ : ℝ≥0∞)),
              MvPowerSeries.coeff_C_mul]
          | false =>
            have hacc' : G.accepts σ = false := by rw [GuardDFA.accepts_eq, hacc]
            simp only [hacc', Bool.false_eq_true, ↓reduceIte, mul_zero, map_zero]
        · intro b₂ _ hb₂
          have hinit : (guardProd A G).init (p, G.start) = MvPowerSeries.C (r₁ : ℝ≥0∞) := by
            simp only [guardProd, ↓reduceIte, hr₁]
          have hfin : (guardProd A G).final (q, b₂) =
              if G.accept b₂ = true then MvPowerSeries.C (r₂ : ℝ≥0∞) else 0 := by
            simp only [guardProd, hr₂]
          rw [hinit, hfin]
          cases G.accept b₂ with
          | true =>
            simp only [↓reduceIte]
            rw [mul_assoc, MvPowerSeries.coeff_C_mul, mul_comm _ (MvPowerSeries.C (r₂ : ℝ≥0∞)),
              MvPowerSeries.coeff_C_mul, guardProd_trans_pow_coeff G hA n p q G.start b₂ σ]
            simp only [hb₂, ↓reduceIte, mul_zero]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁ _ hb₁
        apply Finset.sum_eq_zero
        intro b₂ _
        simp only [guardProd, hb₁, ↓reduceIte, zero_mul, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    trans ∑ p : Q, ∑ q : Q,
        ∑ b₁ : B, ∑ b₂ : B,
          MvPowerSeries.coeff σ ((guardProd A G).init (p, b₁) *
            ((guardProd A G).trans ^ n) (p, b₁) (q, b₂) * (guardProd A G).final (q, b₂))
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    · simp_rw [hinner]
      cases G.accepts σ with
      | true => simp only [↓reduceIte]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hterm]
  cases G.accepts σ with
  | true => simp only [↓reduceIte]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, tsum_zero]

/-- `guardProd` preserves `IsPGA` when `A` has scalar boundary weights. -/
theorem guardProd_isPGA {Q : Type v} {B : Type w}
    [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq B]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (G : GuardDFA V B)
    (hA : IsPGA A) (hB : HasScalarBoundary A) :
    IsPGA (guardProd A G) := by
  rw [isPGA_iff] at hA ⊢
  refine ⟨⟨(hA.1.some, G.start)⟩, guardProd_isAdmissible G hA.2.1, ?_⟩
  rw [isPGF_iff, totalMass_eq_tsum]
  refine le_trans ?_ (isPGF_iff.mp hA.2.2)
  rw [totalMass_eq_tsum]
  apply tsum_le_tsum
  intro σ
  dsimp only
  rw [guardProd_semantics G hA.2.1 hB σ]
  split_ifs
  · exact le_rfl
  · exact zero_le

/-! ### Normalization (`main.tex:679`) -/

/-- Posterior normalization `norm(A)` obtained by rescaling initial weights by `1 / totalMass ‖A‖`
(`main.tex:376, 679`). -/
noncomputable def normalizePGA {Q : Type v} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q :=
  scalePGA (totalMass A.semantics).toNNReal⁻¹ A

/-- Semantics of `normalizePGA A` equals scalar multiplication by `(totalMass ‖A‖).toNNReal⁻¹`. -/
theorem normalizePGA_semantics {Q : Type v} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q) :
    (normalizePGA A).semantics =
      MvPowerSeries.C (((totalMass A.semantics).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) * A.semantics := by
  rw [normalizePGA, scalePGA_semantics]

/-- Exact coefficient formula for `normalizePGA A` when `A` is a PGA with nonzero total mass. -/
theorem coeff_normalizePGA {Q : Type v} [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : IsPGA A) (hpos : totalMass A.semantics ≠ 0) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (normalizePGA A).semantics =
      MvPowerSeries.coeff σ A.semantics / totalMass A.semantics := by
  rw [isPGA_iff] at hA
  have hfin : totalMass A.semantics ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (isPGF_iff.mp hA.2.2)
  have hnn : (totalMass A.semantics).toNNReal ≠ 0 := by
    intro h0
    apply hpos
    rw [← ENNReal.coe_toNNReal hfin, h0, ENNReal.coe_zero]
  rw [normalizePGA, scalePGA_semantics, MvPowerSeries.coeff_C_mul, div_eq_mul_inv, mul_comm]
  congr 1
  rw [ENNReal.coe_inv hnn, ENNReal.coe_toNNReal hfin]

/-- Normalized PGA has total probability mass `1` (`IsNormalizedPGF`, `main.tex:679`). -/
theorem normalizePGA_isNormalizedPGF {Q : Type v} [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : IsPGA A) (hpos : totalMass A.semantics ≠ 0) :
    IsNormalizedPGF (normalizePGA A).semantics := by
  have hfin : totalMass A.semantics ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (isPGF_iff.mp ((isPGA_iff).mp hA).2.2)
  rw [isNormalizedPGF_iff, totalMass_eq_tsum]
  simp_rw [coeff_normalizePGA hA hpos, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← totalMass_eq_tsum]
  exact ENNReal.mul_inv_cancel hpos hfin

/-- `normalizePGA` preserves `IsPGA` whenever total probability mass is nonzero. -/
theorem normalizePGA_isPGA {Q : Type v} [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : IsPGA A) (hpos : totalMass A.semantics ≠ 0) :
    IsPGA (normalizePGA A) :=
  (isPGA_iff).mpr ⟨((isPGA_iff).mp hA).1, scalePGA_isAdmissible _ ((isPGA_iff).mp hA).2.1,
    (normalizePGA_isNormalizedPGF hA hpos).isPGF⟩

/-- `normalizePGA` preserves `HasScalarBoundary`. -/
theorem normalizePGA_hasScalarBoundary {Q : Type v} [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (hB : HasScalarBoundary A) :
    HasScalarBoundary (normalizePGA A) :=
  scalePGA_hasScalarBoundary _ hB

/-- Bridge to Mathlib's `PMF.normalize`: the PMF of `normalizePGA A` equals
`PMF.normalize (fun σ ↦ coeff σ ‖A‖)`. -/
theorem normalizePGA_toPMF_eq_normalize {Q : Type v} [Fintype Q] [DecidableEq Q]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q}
    (hA : IsPGA A) (hpos : totalMass A.semantics ≠ 0) :
    (normalizePGA_isNormalizedPGF hA hpos).toPMF =
      PMF.normalize (fun σ ↦ MvPowerSeries.coeff σ A.semantics)
        (by rwa [← totalMass_eq_tsum])
        (by
          rw [← totalMass_eq_tsum]
          exact ne_top_of_le_ne_top ENNReal.one_ne_top (isPGF_iff.mp ((isPGA_iff).mp hA).2.2)) := by
  ext σ
  rw [IsNormalizedPGF.toPMF_apply, coeff_normalizePGA hA hpos, PMF.normalize_apply,
    div_eq_mul_inv, totalMass_eq_tsum]

/-- Conditioning bridge to Mathlib's `PMF.filter`: normalizing `guardProd A G` on a normalized
prior PGA `A` yields the exact `PMF.filter` posterior over `{σ | G.accepts σ = true}`. -/
theorem normalize_guardProd_toPMF_eq_filter {Q : Type v} {B : Type w}
    [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq B]
    {A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q} (G : GuardDFA V B)
    (hA : IsPGA A) (hNorm : IsNormalizedPGF A.semantics) (hB : HasScalarBoundary A)
    (hpos : totalMass (guardProd A G).semantics ≠ 0) :
    (normalizePGA_isNormalizedPGF (guardProd_isPGA G hA hB) hpos).toPMF =
      hNorm.toPMF.filter { σ : V →₀ ℕ | G.accepts σ = true } (by
        by_contra hnone
        push Not at hnone
        apply hpos
        rw [totalMass_eq_tsum]
        trans ∑' _ : V →₀ ℕ, (0 : ℝ≥0∞)
        · refine tsum_congr fun σ ↦ ?_
          rw [guardProd_semantics G ((isPGA_iff).mp hA).2.1 hB σ]
          cases hacc : G.accepts σ with
          | true =>
            simp only [↓reduceIte]
            have hns := hnone σ hacc
            simpa only [PMF.mem_support_iff, IsNormalizedPGF.toPMF_apply, ne_eq, not_not] using hns
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
        · exact tsum_zero) := by
  ext σ
  rw [IsNormalizedPGF.toPMF_apply, coeff_normalizePGA (guardProd_isPGA G hA hB) hpos,
    PMF.filter_apply, div_eq_mul_inv]
  have hind : ∀ τ : V →₀ ℕ,
      ({ x : V →₀ ℕ | G.accepts x = true }.indicator (⇑hNorm.toPMF)) τ =
        MvPowerSeries.coeff τ (guardProd A G).semantics := by
    intro τ
    rw [guardProd_semantics G ((isPGA_iff).mp hA).2.1 hB τ, Set.indicator]
    simp only [Set.mem_ofPred_eq, IsNormalizedPGF.toPMF_apply]
  rw [hind σ]
  congr 2
  rw [totalMass_eq_tsum]
  exact tsum_congr fun τ ↦ (hind τ).symm

end ProductAndNorm

end Papers.arxiv_2512_13185
