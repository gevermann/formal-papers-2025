module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Bayzid, Alexandre Madeira, and Manuel A. Martins, "A Function-Set Framework: General
Properties and Applications to Modal Logic", arXiv:2509.25880 (v1; EPTCS 430, 2025, pp. 1-7;
DOI: 10.4204/EPTCS.430.1), https://arxiv.org/abs/2509.25880v1. Original paper copyright (c) 2025
L. Bayzid, A. Madeira, & M. A. Martins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Order.SuccPred.Int
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2509_25880.Framework

/-!
# Determinability, Determinism, and Iterator Characterization

This module formalizes the core theory of Section 2.1 of Luke Bayzid,
Alexandre Madeira, and Manuel A. Martins, *A Function-Set Framework: General Properties and
Applications to Modal Logic* (arXiv:2509.25880, EPTCS 430, 2025, pp. 1–7). The Alice-and-Bob and
Chess examples from Section 2.1 live in `Papers.arxiv_2509_25880.Examples`, and the sharpness
counterexamples for Theorem 2.2 live in `Papers.arxiv_2509_25880.Counterexamples`.

## Main declarations

- `Papers.arxiv_2509_25880.IsDeterminable`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_exists_orderIso`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_exists_before_imp`,
  `Papers.arxiv_2509_25880.IsDeterministic`,
  `Papers.arxiv_2509_25880.isDeterministic_iff_existsUnique`.
- `Papers.arxiv_2509_25880.activeStates`,
  `Papers.arxiv_2509_25880.consistencyNextStates`,
  `Papers.arxiv_2509_25880.HasIterator`,
  `Papers.arxiv_2509_25880.hasTotalIterator_iff_hasIterator`,
  `Papers.arxiv_2509_25880.hasIterator_iff_exists_total`.
- `Papers.arxiv_2509_25880.orderIso_Ici_apply_bot`,
  `Papers.arxiv_2509_25880.orderIso_Ici_apply_succ`,
  `Papers.arxiv_2509_25880.orderIso_Ici_apply_succ_iterate`,
  `Papers.arxiv_2509_25880.natOrderIsoIci`,
  `Papers.arxiv_2509_25880.iciShiftOrderIso`.
- `Papers.arxiv_2509_25880.hasIterator_of_isDeterminable`,
  `Papers.arxiv_2509_25880.IsPrefixClosed`,
  `Papers.arxiv_2509_25880.isPrefixClosed_of_isClosed`,
  `Papers.arxiv_2509_25880.isDeterminable_of_hasIterator`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_hasIterator`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_hasIterator_nat`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_hasIterator_int`.

## Source correspondence

- Section 2.1, Definition 2 (lines 90–97): `Papers.arxiv_2509_25880.IsDeterminable`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_exists_orderIso`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_exists_before_imp`.
- Section 2.1, determinism remark (line 99): `Papers.arxiv_2509_25880.IsDeterministic`.
- Section 2.1, Definition 3 (lines 113–115): `Papers.arxiv_2509_25880.activeStates`,
  `Papers.arxiv_2509_25880.consistencyNextStates`, `Papers.arxiv_2509_25880.HasIterator`.
- Section 2.1, Theorem 2.1 (lines 116–133):
  `Papers.arxiv_2509_25880.hasIterator_of_isDeterminable`.
- Section 2.1, Theorem 2.2 (lines 135–148):
  `Papers.arxiv_2509_25880.isDeterminable_of_hasIterator`,
  `Papers.arxiv_2509_25880.isDeterminable_iff_hasIterator`.

## Formalization notes

1. **Theorem 2.1 (lines 116–133)**: The source assumes only that $T$ is a countable total order
   while using $t + 1$ and claiming that every monotone bijection $\tau : t^+ \to t'^+$ maps
   $t + 1$ to $t' + 1$. On dense countable total orders such as $\mathbb{Q}$, $t + 1$ is not an
   immediate successor and monotone bijections (e.g., rescaling $[0, 1) \mapsto [1/2, 1)$) need not
   preserve $+ 1$. Equipping `T` with `[SuccOrder T]` (using `Order.succ t`) makes
   `Papers.arxiv_2509_25880.hasIterator_of_isDeterminable` hold unconditionally over any
   `[LinearOrder T] [SuccOrder T]`, without requiring countability or `NoMaxOrder T`.
2. **Theorem 2.2 (lines 135–148)**: The converse as stated omits three necessary hypotheses:
   - `[NoMaxOrder T]`: on `Fin 2`, a closed two-element context can admit a constant iterator while
     failing determinability because `|Set.Ici 0| = 2 ≠ 1 = |Set.Ici 1|`
     (`Papers.arxiv_2509_25880.not_isDeterminable_fin2Witness` in `Counterexamples.lean`).
   - `[IsSuccArchimedean T]`: without successor-archimedeanity (e.g., on
     `Papers.arxiv_2509_25880.TwoCopyInt`, two copies of $\mathbb{Z}$ in lexicographic order), upper
     rays `Set.Ici t` need not be mutually order-isomorphic
     (`twoCopyIntConstContext_not_isDeterminable` in `Counterexamples.lean`).
   - Trajectory prefix-limit closure `Papers.arxiv_2509_25880.IsPrefixClosed`: the inductive
     argument only constructs consistent finite-prefix approximations up to `Order.succ^[n] t`;
     passing to a limit trajectory in `Ω` requires prefix-limit closure
     (`Papers.arxiv_2509_25880.not_isDeterminable_prefixUnclosedWitness` in
     `Counterexamples.lean`).
3. **Determinism remark (line 99)**: `Papers.arxiv_2509_25880.IsDeterministic` formalizes the
   literal unique-future condition `(futureSet Ω ω t).Subsingleton` for all non-minimum `t`
   (`¬ IsBot t`) directly without conjoining `Papers.arxiv_2509_25880.IsDeterminable`;
   `Papers.arxiv_2509_25880.aliceBobContext_not_isDeterministic` refutes determinism under both
   conventions.
-/

public section

namespace Papers.arxiv_2509_25880

universe u v w

/-! ### Determinability and determinism -/

section Determinability

variable {E : Type u} {T : Type v} {S : Type w} [LinearOrder T]

/-- A context `Ω` over a linearly ordered time type `T` is *determinable* if whenever two
instances `ω, ω' ∈ Ω` agree at times `t` and `t'`, there exists a monotone bijection `τ` from
`Set.Ici t` to `Set.Ici t'` identifying `futureSet Ω ω t` with the precomposition image of
`futureSet Ω ω' t'` along `τ`. -/
def IsDeterminable (Ω : Set (E × T → S)) : Prop :=
  ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ (t t' : T), timeCurry ω t = timeCurry ω' t' →
    ∃ τ : Set.Ici t → Set.Ici t', Monotone τ ∧ Function.Bijective τ ∧
      futureSet Ω ω t = (fun f ↦ f ∘ τ) '' futureSet Ω ω' t'

theorem isDeterminable_def (Ω : Set (E × T → S)) :
    IsDeterminable Ω =
      (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ (t t' : T), timeCurry ω t = timeCurry ω' t' →
        ∃ τ : Set.Ici t → Set.Ici t', Monotone τ ∧ Function.Bijective τ ∧
          futureSet Ω ω t = (fun f ↦ f ∘ τ) '' futureSet Ω ω' t') := by
  rfl

@[simp, grind =]
theorem isDeterminable_iff {Ω : Set (E × T → S)} :
    IsDeterminable Ω ↔
      ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ (t t' : T), timeCurry ω t = timeCurry ω' t' →
        ∃ τ : Set.Ici t → Set.Ici t', Monotone τ ∧ Function.Bijective τ ∧
          futureSet Ω ω t = (fun f ↦ f ∘ τ) '' futureSet Ω ω' t' := by
  rfl

/-- Over a linear order, determinability is equivalent to the existence of an order isomorphism
`e : Set.Ici t ≃o Set.Ici t'` matching the corresponding future sets whenever
`timeCurry ω t = timeCurry ω' t'`. -/
theorem isDeterminable_iff_exists_orderIso {Ω : Set (E × T → S)} :
    IsDeterminable Ω ↔
      ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ (t t' : T), timeCurry ω t = timeCurry ω' t' →
        ∃ e : Set.Ici t ≃o Set.Ici t',
          futureSet Ω ω t = (fun f ↦ f ∘ e) '' futureSet Ω ω' t' := by
  constructor
  · intro hΩ ω hω ω' hω' t t' heq
    obtain ⟨τ, hmono, hbij, hfut⟩ := hΩ ω hω ω' hω' t t' heq
    let e : Set.Ici t ≃o Set.Ici t' :=
      StrictMono.orderIsoOfSurjective τ (hmono.strictMono_of_injective hbij.1) hbij.2
    have hcoe : (e : Set.Ici t → Set.Ici t') = τ := rfl
    exact ⟨e, by rw [hcoe]; exact hfut⟩
  · intro hΩ ω hω ω' hω' t t' heq
    obtain ⟨e, hfut⟩ := hΩ ω hω ω' hω' t t' heq
    exact ⟨e, e.monotone, e.bijective, hfut⟩

/-- Determinability is equivalent to placing the monotone map quantifier before the
state-equality implication, since `Set.Ici t'` is always nonempty via `⟨t', le_rfl⟩`. -/
theorem isDeterminable_iff_exists_before_imp {Ω : Set (E × T → S)} :
    IsDeterminable Ω ↔
      ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ (t t' : T), ∃ τ : Set.Ici t → Set.Ici t', Monotone τ ∧
        (timeCurry ω t = timeCurry ω' t' →
          Function.Bijective τ ∧
          futureSet Ω ω t = (fun f ↦ f ∘ τ) '' futureSet Ω ω' t') := by
  classical
  constructor
  · intro hΩ ω hω ω' hω' t t'
    by_cases heq : timeCurry ω t = timeCurry ω' t'
    · obtain ⟨τ, hmono, hbij, hfut⟩ := hΩ ω hω ω' hω' t t' heq
      exact ⟨τ, hmono, fun _ ↦ ⟨hbij, hfut⟩⟩
    · exact ⟨fun _ ↦ ⟨t', le_rfl⟩, monotone_const, fun h ↦ absurd h heq⟩
  · intro hΩ ω hω ω' hω' t t' heq
    obtain ⟨τ, hmono, hrest⟩ := hΩ ω hω ω' hω' t t'
    obtain ⟨hbij, hfut⟩ := hrest heq
    exact ⟨τ, hmono, hbij, hfut⟩

/-- A context `Ω` is *deterministic* if at every non-minimum time `t : T` and every `ω ∈ Ω`, there
is at most one future consistent with `ω` up to time `t`. -/
def IsDeterministic (Ω : Set (E × T → S)) : Prop :=
  ∀ ω ∈ Ω, ∀ t : T, ¬ IsBot t → (futureSet Ω ω t).Subsingleton

theorem isDeterministic_def (Ω : Set (E × T → S)) :
    IsDeterministic Ω =
      (∀ ω ∈ Ω, ∀ t : T, ¬ IsBot t → (futureSet Ω ω t).Subsingleton) := by
  rfl

@[simp, grind =]
theorem isDeterministic_iff {Ω : Set (E × T → S)} :
    IsDeterministic Ω ↔ ∀ ω ∈ Ω, ∀ t : T, ¬ IsBot t → (futureSet Ω ω t).Subsingleton := by
  rfl

/-- Since `futureSet Ω ω t` is nonempty whenever `ω ∈ Ω`, determinism is equivalent to unique
existence of a consistent future at every non-minimum time `t`. -/
theorem isDeterministic_iff_existsUnique {Ω : Set (E × T → S)} :
    IsDeterministic Ω ↔ ∀ ω ∈ Ω, ∀ t : T, ¬ IsBot t → ∃! f, f ∈ futureSet Ω ω t := by
  refine ⟨fun h ω hω t ht ↦
    existsUnique_of_exists_of_unique ⟨_, futureRestrict_mem_futureSet hω t⟩
      (fun f g hf hg ↦ h ω hω t ht hf hg),
    fun h ω hω t ht f hf g hg ↦ (h ω hω t ht).unique hf hg⟩

end Determinability

/-! ### Active states and iterators -/

section Iterator

variable {E : Type u} {T : Type v} {S : Type w}

/-- The set of all active entity-state maps occurring at some time in some instance of `Ω`. -/
def activeStates (Ω : Set (E × T → S)) : Set (E → S) :=
  {a : E → S | ∃ (t : T) (ω : E × T → S), ω ∈ Ω ∧ timeCurry ω t = a}

theorem activeStates_def (Ω : Set (E × T → S)) :
    activeStates Ω = {a : E → S | ∃ (t : T) (ω : E × T → S), ω ∈ Ω ∧ timeCurry ω t = a} := by
  rfl

@[simp, grind =]
theorem mem_activeStates {Ω : Set (E × T → S)} {a : E → S} :
    a ∈ activeStates Ω ↔ ∃ (t : T) (ω : E × T → S), ω ∈ Ω ∧ timeCurry ω t = a := by
  rfl

/-- Every time-slice `timeCurry ω t` of an instance `ω ∈ Ω` belongs to `activeStates Ω`. -/
theorem timeCurry_mem_activeStates {Ω : Set (E × T → S)} {ω : E × T → S} (hω : ω ∈ Ω) (t : T) :
    timeCurry ω t ∈ activeStates Ω := by
  exact ⟨t, ω, hω, rfl⟩

variable [Preorder T] [SuccOrder T]

/-- The set of states at successor time `Order.succ t` across all instances in `Ω` consistent with
`ω` up to time `t`. -/
def consistencyNextStates (Ω : Set (E × T → S)) (ω : E × T → S) (t : T) : Set (E → S) :=
  {b : E → S | ∃ ω' ∈ consistencyContext Ω ω t, timeCurry ω' (Order.succ t) = b}

theorem consistencyNextStates_def (Ω : Set (E × T → S)) (ω : E × T → S) (t : T) :
    consistencyNextStates Ω ω t =
      {b : E → S | ∃ ω' ∈ consistencyContext Ω ω t, timeCurry ω' (Order.succ t) = b} := by
  rfl

@[simp, grind =]
theorem mem_consistencyNextStates {Ω : Set (E × T → S)} {ω : E × T → S} {t : T} {b : E → S} :
    b ∈ consistencyNextStates Ω ω t ↔
      ∃ ω' ∈ consistencyContext Ω ω t, timeCurry ω' (Order.succ t) = b := by
  rfl

/-- Every next state in `consistencyNextStates Ω ω t` is an active state of `Ω`. -/
theorem consistencyNextStates_subset_activeStates (Ω : Set (E × T → S)) (ω : E × T → S)
    (t : T) : consistencyNextStates Ω ω t ⊆ activeStates Ω := by
  rintro b ⟨ω', hω', rfl⟩
  exact timeCurry_mem_activeStates (consistencyContext_subset Ω ω t hω') (Order.succ t)

/-- A context `Ω` *has an iterator* if there is a map `i` from active states of `Ω` to sets of
active states of `Ω` such that `consistencyNextStates Ω ω t` depends only on `timeCurry ω t`. -/
def HasIterator (Ω : Set (E × T → S)) : Prop :=
  ∃ i : activeStates Ω → Set (activeStates Ω),
    ∀ (ω : E × T → S) (hω : ω ∈ Ω) (t : T),
      Subtype.val '' i ⟨timeCurry ω t, timeCurry_mem_activeStates hω t⟩ =
        consistencyNextStates Ω ω t

theorem hasIterator_def (Ω : Set (E × T → S)) :
    HasIterator Ω =
      (∃ i : activeStates Ω → Set (activeStates Ω),
        ∀ (ω : E × T → S) (hω : ω ∈ Ω) (t : T),
          Subtype.val '' i ⟨timeCurry ω t, timeCurry_mem_activeStates hω t⟩ =
            consistencyNextStates Ω ω t) := by
  rfl

@[simp, grind =]
theorem hasIterator_iff {Ω : Set (E × T → S)} :
    HasIterator Ω ↔
      ∃ i : activeStates Ω → Set (activeStates Ω),
        ∀ (ω : E × T → S) (hω : ω ∈ Ω) (t : T),
          Subtype.val '' i ⟨timeCurry ω t, timeCurry_mem_activeStates hω t⟩ =
            consistencyNextStates Ω ω t := by
  rfl

/-- Having an iterator on `activeStates Ω` is equivalent to the existence of a total map
`i : (E → S) → Set (E → S)` preserving `activeStates Ω` and computing `consistencyNextStates`. -/
theorem hasTotalIterator_iff_hasIterator {Ω : Set (E × T → S)} :
    (∃ i : (E → S) → Set (E → S), (∀ a ∈ activeStates Ω, i a ⊆ activeStates Ω) ∧
      ∀ ω ∈ Ω, ∀ t : T, consistencyNextStates Ω ω t = i (timeCurry ω t)) ↔ HasIterator Ω := by
  classical
  constructor
  · rintro ⟨i, -, hi⟩
    refine ⟨fun a ↦ {b : activeStates Ω | b.1 ∈ i a.1}, fun ω hω t ↦ ?_⟩
    ext b
    rw [hi ω hω t]
    constructor
    · rintro ⟨⟨b', _⟩, hb', rfl⟩
      exact hb'
    · intro hb
      exact ⟨⟨b, consistencyNextStates_subset_activeStates Ω ω t (hi ω hω t ▸ hb)⟩, hb, rfl⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun a ↦ if ha : a ∈ activeStates Ω then Subtype.val '' i ⟨a, ha⟩ else ∅, ?_, ?_⟩
    · intro a ha
      simp only [ha, ↓reduceDIte]
      rintro _ ⟨⟨b, hb⟩, -, rfl⟩
      exact hb
    · intro ω hω t
      have ha : timeCurry ω t ∈ activeStates Ω := timeCurry_mem_activeStates hω t
      simp only [ha, ↓reduceDIte]
      exact (hi ω hω t).symm

/-- Having an iterator is equivalent to the existence of a total function `(E → S) → Set (E → S)`
computing `consistencyNextStates Ω ω t` from `timeCurry ω t`. -/
theorem hasIterator_iff_exists_total {Ω : Set (E × T → S)} :
    HasIterator Ω ↔
      ∃ i : (E → S) → Set (E → S),
        ∀ ω ∈ Ω, ∀ t : T, consistencyNextStates Ω ω t = i (timeCurry ω t) := by
  rw [← hasTotalIterator_iff_hasIterator]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, hi⟩
    rintro a ⟨t, ω, hω, rfl⟩
    rw [← hi ω hω t]
    exact consistencyNextStates_subset_activeStates Ω ω t

/-- Having an iterator is equivalent to invariance of `consistencyNextStates Ω ω t` under
equality of current states `timeCurry ω t = timeCurry ω' t'`. -/
theorem hasIterator_iff_eq_of_timeCurry_eq {Ω : Set (E × T → S)} :
    HasIterator Ω ↔
      ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ t t' : T, timeCurry ω t = timeCurry ω' t' →
        consistencyNextStates Ω ω t = consistencyNextStates Ω ω' t' := by
  classical
  rw [hasIterator_iff_exists_total]
  constructor
  · rintro ⟨i, hi⟩ ω hω ω' hω' t t' heq
    rw [hi ω hω t, hi ω' hω' t', heq]
  · intro h
    refine ⟨fun a ↦
      if ha : ∃ ω ∈ Ω, ∃ t : T, timeCurry ω t = a then
        consistencyNextStates Ω ha.choose ha.choose_spec.2.choose
      else ∅, ?_⟩
    intro ω hω t
    have ha : ∃ ω' ∈ Ω, ∃ t' : T, timeCurry ω' t' = timeCurry ω t := ⟨ω, hω, t, rfl⟩
    simp only [ha, ↓reduceDIte]
    exact h ω hω ha.choose ha.choose_spec.1 t ha.choose_spec.2.choose
      ha.choose_spec.2.choose_spec.symm

/-- If `Ω` has an iterator and `timeCurry ω t = timeCurry ω' t'`, then
`consistencyNextStates Ω ω t = consistencyNextStates Ω ω' t'`. -/
theorem HasIterator.consistencyNextStates_eq {Ω : Set (E × T → S)} (hit : HasIterator Ω)
    {ω ω' : E × T → S} (hω : ω ∈ Ω) (hω' : ω' ∈ Ω) {t t' : T}
    (heq : timeCurry ω t = timeCurry ω' t') :
    consistencyNextStates Ω ω t = consistencyNextStates Ω ω' t' :=
  hasIterator_iff_eq_of_timeCurry_eq.mp hit ω hω ω' hω' t t' heq

end Iterator

/-! ### Order-isomorphism helpers on upper rays -/

section OrderIsoHelpers

variable {T : Type v}

/-- Any order isomorphism `Set.Ici t ≃o Set.Ici t'` sends the minimum element `⟨t, le_rfl⟩` to
`⟨t', le_rfl⟩`. -/
theorem orderIso_Ici_apply_bot [PartialOrder T] {t t' : T} (e : Set.Ici t ≃o Set.Ici t') :
    e ⟨t, le_rfl⟩ = ⟨t', le_rfl⟩ := by
  apply le_antisymm
  · have h : (⟨t, le_rfl⟩ : Set.Ici t) ≤ e.symm ⟨t', le_rfl⟩ := (e.symm ⟨t', le_rfl⟩).2
    simpa using (e.monotone h)
  · exact (e ⟨t, le_rfl⟩).2

private lemma orderIso_Ici_succ_of_eq [PartialOrder T] [SuccOrder T] {t t' : T}
    (e : Set.Ici t ≃o Set.Ici t') (x : Set.Ici t) :
    e ⟨Order.succ x.1, x.2.trans (Order.le_succ x.1)⟩ =
      ⟨Order.succ (e x).1, (e x).2.trans (Order.le_succ (e x).1)⟩ := by
  have hmax : IsMax x.1 ↔ IsMax (e x).1 := by
    constructor
    · intro hx z hz
      by_contra hnot
      have hlt : e x < (⟨z, (e x).2.trans hz⟩ : Set.Ici t') := lt_of_le_not_ge hz hnot
      have hes := e.symm.strictMono hlt
      rw [e.symm_apply_apply] at hes
      exact absurd hes (not_lt_of_ge (hx hes.le))
    · intro hx z hz
      by_contra hnot
      have hlt : x < (⟨z, x.2.trans hz⟩ : Set.Ici t) := lt_of_le_not_ge hz hnot
      have hes := e.strictMono hlt
      exact absurd hes (not_lt_of_ge (hx hes.le))
  by_cases hx : IsMax x.1
  · have hx' : IsMax (e x).1 := hmax.mp hx
    apply Subtype.ext
    have hs1 : Order.succ x.1 = x.1 := le_antisymm (hx (Order.le_succ x.1)) (Order.le_succ x.1)
    have hs2 : Order.succ (e x).1 = (e x).1 :=
      le_antisymm (hx' (Order.le_succ (e x).1)) (Order.le_succ (e x).1)
    have heq : (⟨Order.succ x.1, x.2.trans (Order.le_succ x.1)⟩ : Set.Ici t) = x :=
      Subtype.ext hs1
    dsimp only
    rw [heq, hs2]
  · have hx' : ¬ IsMax (e x).1 := mt hmax.mpr hx
    apply le_antisymm
    · have hlt' : e x < ⟨Order.succ (e x).1, (e x).2.trans (Order.le_succ (e x).1)⟩ :=
        Order.lt_succ_of_not_isMax hx'
      have hes : x < e.symm ⟨Order.succ (e x).1, (e x).2.trans (Order.le_succ (e x).1)⟩ := by
        simpa using e.symm.strictMono hlt'
      have hle : (⟨Order.succ x.1, x.2.trans (Order.le_succ x.1)⟩ : Set.Ici t) ≤
          e.symm ⟨Order.succ (e x).1, (e x).2.trans (Order.le_succ (e x).1)⟩ :=
        Order.succ_le_of_lt hes
      simpa using e.monotone hle
    · have hlt : x < ⟨Order.succ x.1, x.2.trans (Order.le_succ x.1)⟩ :=
        Order.lt_succ_of_not_isMax hx
      have hes := e.strictMono hlt
      exact Order.succ_le_of_lt hes

/-- Any order isomorphism `Set.Ici t ≃o Set.Ici t'` between upper rays of a successor order sends
`⟨Order.succ t, Order.le_succ t⟩` to `⟨Order.succ t', Order.le_succ t'⟩`. -/
theorem orderIso_Ici_apply_succ [PartialOrder T] [SuccOrder T] {t t' : T}
    (e : Set.Ici t ≃o Set.Ici t') :
    e ⟨Order.succ t, Order.le_succ t⟩ = ⟨Order.succ t', Order.le_succ t'⟩ := by
  apply Subtype.ext
  have hv := congrArg Subtype.val (orderIso_Ici_succ_of_eq e ⟨t, le_rfl⟩)
  dsimp only at hv
  rw [orderIso_Ici_apply_bot e] at hv
  exact hv

/-- Any order isomorphism `Set.Ici t ≃o Set.Ici t'` intertwines `Order.succ^[n]` for every
`n : ℕ`. -/
theorem orderIso_Ici_apply_succ_iterate [PartialOrder T] [SuccOrder T] {t t' : T}
    (e : Set.Ici t ≃o Set.Ici t') (n : ℕ) :
    e ⟨Order.succ^[n] t, Order.le_succ_iterate n t⟩ =
      ⟨Order.succ^[n] t', Order.le_succ_iterate n t'⟩ := by
  induction n with
  | zero => exact orderIso_Ici_apply_bot e
  | succ n ih =>
    apply Subtype.ext
    have hv := congrArg Subtype.val
      (orderIso_Ici_succ_of_eq e ⟨Order.succ^[n] t, Order.le_succ_iterate n t⟩)
    dsimp only at hv
    have ihv : (e ⟨Order.succ^[n] t, Order.le_succ_iterate n t⟩).1 = Order.succ^[n] t' :=
      congrArg Subtype.val ih
    rw [ihv] at hv
    have hstep : (⟨Order.succ^[n + 1] t, Order.le_succ_iterate (n + 1) t⟩ : Set.Ici t) =
        ⟨Order.succ (Order.succ^[n] t),
          (Order.le_succ_iterate n t).trans (Order.le_succ _)⟩ :=
      Subtype.ext (Function.iterate_succ_apply' Order.succ n t)
    rw [hstep, hv, ← Function.iterate_succ_apply' Order.succ n t']

/-- Canonical order isomorphism `ℕ ≃o Set.Ici t` sending `n ↦ Order.succ^[n] t` when `T` is a
successor-archimedean linear order without maximal elements. -/
noncomputable def natOrderIsoIci [LinearOrder T] [SuccOrder T] [NoMaxOrder T]
    [IsSuccArchimedean T] (t : T) : ℕ ≃o Set.Ici t :=
  StrictMono.orderIsoOfSurjective
    (fun n ↦ ⟨Order.succ^[n] t, Order.le_succ_iterate n t⟩)
    (strictMono_nat_of_lt_succ fun n ↦ by
      change Order.succ^[n] t < Order.succ^[n + 1] t
      rw [Function.iterate_succ_apply']
      exact Order.lt_succ_of_not_isMax (not_isMax _))
    (fun x ↦ by
      obtain ⟨n, hn⟩ := IsSuccArchimedean.exists_succ_iterate_of_le x.2
      exact ⟨n, Subtype.ext hn⟩)

@[simp, grind =]
theorem natOrderIsoIci_apply [LinearOrder T] [SuccOrder T] [NoMaxOrder T] [IsSuccArchimedean T]
    (t : T) (n : ℕ) :
    natOrderIsoIci t n = ⟨Order.succ^[n] t, Order.le_succ_iterate n t⟩ := by
  rfl

/-- Canonical shift order isomorphism `Set.Ici t ≃o Set.Ici t'` induced by `natOrderIsoIci`. -/
noncomputable def iciShiftOrderIso [LinearOrder T] [SuccOrder T] [NoMaxOrder T]
    [IsSuccArchimedean T] (t t' : T) : Set.Ici t ≃o Set.Ici t' :=
  (natOrderIsoIci t).symm.trans (natOrderIsoIci t')

theorem iciShiftOrderIso_def [LinearOrder T] [SuccOrder T] [NoMaxOrder T]
    [IsSuccArchimedean T] (t t' : T) :
    iciShiftOrderIso t t' = (natOrderIsoIci t).symm.trans (natOrderIsoIci t') := by
  rfl

@[simp]
theorem iciShiftOrderIso_symm [LinearOrder T] [SuccOrder T] [NoMaxOrder T]
    [IsSuccArchimedean T] (t t' : T) :
    (iciShiftOrderIso t t').symm = iciShiftOrderIso t' t := by
  ext x
  rfl

@[simp]
theorem iciShiftOrderIso_apply_iterate [LinearOrder T] [SuccOrder T] [NoMaxOrder T]
    [IsSuccArchimedean T] (t t' : T) (n : ℕ) :
    iciShiftOrderIso t t' ⟨Order.succ^[n] t, Order.le_succ_iterate n t⟩ =
      ⟨Order.succ^[n] t', Order.le_succ_iterate n t'⟩ := by
  change natOrderIsoIci t' ((natOrderIsoIci t).symm (natOrderIsoIci t n)) = natOrderIsoIci t' n
  rw [OrderIso.symm_apply_apply]

end OrderIsoHelpers

/-! ### Determinable implies iterator -/

section DeterminableToIterator

variable {E : Type u} {T : Type v} {S : Type w}

/-- Every determinable context over a linearly ordered successor time type admits an iterator. -/
theorem hasIterator_of_isDeterminable [LinearOrder T] [SuccOrder T]
    {Ω : Set (E × T → S)} (hΩ : IsDeterminable Ω) : HasIterator Ω := by
  rw [hasIterator_iff_eq_of_timeCurry_eq]
  intro ω hω ω' hω' t t' heq
  obtain ⟨e, hf⟩ := isDeterminable_iff_exists_orderIso.mp hΩ ω hω ω' hω' t t' heq
  ext b
  simp only [mem_consistencyNextStates]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    have hmem : futureRestrict t ξ ∈ futureSet Ω ω t := ⟨ξ, hξ, rfl⟩
    rw [hf] at hmem
    obtain ⟨_, ⟨ξ', hξ', rfl⟩, hcomp⟩ := hmem
    refine ⟨ξ', hξ', ?_⟩
    have hat := congrFun hcomp ⟨Order.succ t, Order.le_succ t⟩
    simpa [futureRestrict_apply, orderIso_Ici_apply_succ e] using hat
  · rintro ⟨ξ', hξ', rfl⟩
    have hmem : futureRestrict t' ξ' ∘ e ∈ (fun f ↦ f ∘ e) '' futureSet Ω ω' t' :=
      ⟨futureRestrict t' ξ', ⟨ξ', hξ', rfl⟩, rfl⟩
    rw [← hf] at hmem
    obtain ⟨ξ, hξ, hcomp⟩ := hmem
    refine ⟨ξ, hξ, ?_⟩
    have hat := congrFun hcomp ⟨Order.succ t, Order.le_succ t⟩
    simpa [futureRestrict_apply, orderIso_Ici_apply_succ e] using hat

/-- Specialization of `hasIterator_of_isDeterminable` to `T = ℕ`. -/
theorem hasIterator_of_isDeterminable_nat {Ω : Set (E × ℕ → S)} (hΩ : IsDeterminable Ω) :
    HasIterator Ω :=
  hasIterator_of_isDeterminable hΩ

/-- Specialization of `hasIterator_of_isDeterminable` to `T = ℤ`. -/
theorem hasIterator_of_isDeterminable_int {Ω : Set (E × ℤ → S)} (hΩ : IsDeterminable Ω) :
    HasIterator Ω :=
  hasIterator_of_isDeterminable hΩ

end DeterminableToIterator

/-! ### Prefix-limit closure and iterator implies determinable -/

section IteratorToDeterminable

variable {E : Type u} {T : Type v} {S : Type w}

/-- A context `Ω` is *prefix-closed* if any timeline `ω` whose every downward time-ray `{s | s ≤ u}`
agrees with some instance `ω' ∈ Ω` belongs to `Ω`. -/
def IsPrefixClosed [LE T] (Ω : Set (E × T → S)) : Prop :=
  ∀ ω : E × T → S,
    (∀ u : T, ∃ ω' ∈ Ω, ∀ (e : E) (s : T), s ≤ u → ω' (e, s) = ω (e, s)) → ω ∈ Ω

theorem isPrefixClosed_def [LE T] (Ω : Set (E × T → S)) :
    IsPrefixClosed Ω =
      (∀ ω : E × T → S,
        (∀ u : T, ∃ ω' ∈ Ω, ∀ (e : E) (s : T), s ≤ u → ω' (e, s) = ω (e, s)) → ω ∈ Ω) := by
  rfl

@[simp, grind =]
theorem isPrefixClosed_iff [LE T] {Ω : Set (E × T → S)} :
    IsPrefixClosed Ω ↔
      ∀ ω : E × T → S,
        (∀ u : T, ∃ ω' ∈ Ω, ∀ (e : E) (s : T), s ≤ u → ω' (e, s) = ω (e, s)) → ω ∈ Ω := by
  rfl

/-- Every closed subset of the product space `E × T → S` (with discrete state topology on `S`)
over a nonempty linearly ordered time type `T` is prefix-closed. -/
theorem isPrefixClosed_of_isClosed [LinearOrder T] [Nonempty T] [TopologicalSpace S]
    [DiscreteTopology S] {Ω : Set (E × T → S)} (hclosed : IsClosed Ω) : IsPrefixClosed Ω := by
  intro ω hprefix
  refine isClosed_iff_nhds.mp hclosed ω fun U hU ↦ ?_
  rw [nhds_pi, nhds_discrete, Filter.mem_pi_pure] at hU
  obtain ⟨I, hI, hIU⟩ := hU
  obtain ⟨u₀⟩ := ‹Nonempty T›
  let times : Finset T := insert u₀ (hI.toFinset.image Prod.snd)
  let u : T := times.max' (Finset.insert_nonempty _ _)
  obtain ⟨ω', hω'Ω, hω'eq⟩ := hprefix u
  refine ⟨ω', hIU ω' ?_, hω'Ω⟩
  rintro ⟨e, s⟩ hes
  have hsu : s ≤ u := Finset.le_max' times s (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(e, s), hI.mem_toFinset.mpr hes, rfl⟩))
  exact hω'eq e s hsu

private lemma exists_next_step_of_hasIterator [LinearOrder T] [SuccOrder T]
    {Ω : Set (E × T → S)} (hit : HasIterator Ω) {ω ω'' : E × T → S}
    (hω'' : ω'' ∈ Ω) {t t' : T} {n : ℕ} {ξ : E × T → S}
    (hξ : ξ ∈ consistencyContext Ω ω t)
    (hcur : timeCurry ξ (Order.succ^[n] t) = timeCurry ω'' (Order.succ^[n] t')) :
    ∃ ξ' ∈ consistencyContext Ω ξ (Order.succ^[n] t),
      timeCurry ξ' (Order.succ^[n + 1] t) = timeCurry ω'' (Order.succ^[n + 1] t') := by
  have hnext : consistencyNextStates Ω ξ (Order.succ^[n] t) =
      consistencyNextStates Ω ω'' (Order.succ^[n] t') :=
    hit.consistencyNextStates_eq (consistencyContext_subset Ω ω t hξ) hω'' hcur
  have hmem : timeCurry ω'' (Order.succ^[n + 1] t') ∈
      consistencyNextStates Ω ω'' (Order.succ^[n] t') := by
    rw [mem_consistencyNextStates]
    exact ⟨ω'', mem_consistencyContext_self hω'' (Order.succ^[n] t'),
      by rw [Function.iterate_succ_apply']⟩
  rw [← hnext, mem_consistencyNextStates] at hmem
  obtain ⟨ξ', hξ', hξ'eq⟩ := hmem
  refine ⟨ξ', hξ', ?_⟩
  simpa [Function.iterate_succ_apply'] using hξ'eq

private noncomputable def nextPrefixStep [LinearOrder T] [SuccOrder T]
    (Ω : Set (E × T → S)) (hit : HasIterator Ω) (ω ω'' : E × T → S)
    (hω'' : ω'' ∈ Ω) (t t' : T) (n : ℕ) (ξ : E × T → S) : E × T → S := by
  classical
  exact if h : ξ ∈ consistencyContext Ω ω t ∧
      timeCurry ξ (Order.succ^[n] t) = timeCurry ω'' (Order.succ^[n] t') then
    Classical.choose (exists_next_step_of_hasIterator hit hω'' h.1 h.2)
  else ξ

private noncomputable def prefixTower [LinearOrder T] [SuccOrder T]
    (Ω : Set (E × T → S)) (hit : HasIterator Ω) (ω ω'' : E × T → S)
    (hω'' : ω'' ∈ Ω) (t t' : T) : ℕ → (E × T → S)
  | 0 => ω
  | n + 1 => nextPrefixStep Ω hit ω ω'' hω'' t t' n (prefixTower Ω hit ω ω'' hω'' t t' n)

private lemma prefixTower_spec [LinearOrder T] [SuccOrder T]
    {Ω : Set (E × T → S)} (hit : HasIterator Ω) {ω ω'' : E × T → S}
    (hω : ω ∈ Ω) (hω'' : ω'' ∈ Ω) {t t' : T}
    (heq0 : timeCurry ω t = timeCurry ω'' t') (n : ℕ) :
    prefixTower Ω hit ω ω'' hω'' t t' n ∈ consistencyContext Ω ω t ∧
      timeCurry (prefixTower Ω hit ω ω'' hω'' t t' n) (Order.succ^[n] t) =
        timeCurry ω'' (Order.succ^[n] t') := by
  induction n with
  | zero => exact ⟨mem_consistencyContext_self hω t, heq0⟩
  | succ n ih =>
    classical
    dsimp only [prefixTower, nextPrefixStep]
    split_ifs with h
    · have hstep := Classical.choose_spec (exists_next_step_of_hasIterator hit hω'' h.1 h.2)
      exact ⟨consistencyContext_subset_of_mem h.1 (Order.le_succ_iterate n t) hstep.1, hstep.2⟩
    · exact absurd ih h

private lemma prefixTower_step_mem [LinearOrder T] [SuccOrder T]
    {Ω : Set (E × T → S)} (hit : HasIterator Ω) {ω ω'' : E × T → S}
    (hω : ω ∈ Ω) (hω'' : ω'' ∈ Ω) {t t' : T}
    (heq0 : timeCurry ω t = timeCurry ω'' t') (n : ℕ) :
    prefixTower Ω hit ω ω'' hω'' t t' (n + 1) ∈
      consistencyContext Ω (prefixTower Ω hit ω ω'' hω'' t t' n) (Order.succ^[n] t) := by
  classical
  have ih := prefixTower_spec hit hω hω'' heq0 n
  dsimp only [prefixTower, nextPrefixStep]
  split_ifs with h
  · exact (Classical.choose_spec (exists_next_step_of_hasIterator hit hω'' h.1 h.2)).1
  · exact absurd ih h

private lemma prefixTower_agree_of_le [LinearOrder T] [SuccOrder T]
    {Ω : Set (E × T → S)} (hit : HasIterator Ω) {ω ω'' : E × T → S}
    (hω : ω ∈ Ω) (hω'' : ω'' ∈ Ω) {t t' : T}
    (heq0 : timeCurry ω t = timeCurry ω'' t') {m n : ℕ} (hmn : m ≤ n) :
    prefixTower Ω hit ω ω'' hω'' t t' n ∈
      consistencyContext Ω (prefixTower Ω hit ω ω'' hω'' t t' m) (Order.succ^[m] t) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact mem_consistencyContext_self hω _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact mem_consistencyContext_self
        (consistencyContext_subset Ω ω t (prefixTower_spec hit hω hω'' heq0 (n + 1)).1) _
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hsucc := prefixTower_step_mem hit hω hω'' heq0 n
      have hmono : Order.succ^[m] t ≤ Order.succ^[n] t := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn'
        rw [Nat.add_comm, Function.iterate_add_apply]
        exact Order.le_succ_iterate k _
      exact consistencyContext_subset_of_mem (ih hmn') hmono hsucc

private lemma futureRestrict_mem_of_hasIterator
    [LinearOrder T] [SuccOrder T] [NoMaxOrder T] [IsSuccArchimedean T]
    {Ω : Set (E × T → S)} (hclosed : IsPrefixClosed Ω) (hit : HasIterator Ω)
    {ω ω' : E × T → S} (hω : ω ∈ Ω) {t t' : T}
    (heq : timeCurry ω t = timeCurry ω' t')
    {ω'' : E × T → S} (hω'' : ω'' ∈ consistencyContext Ω ω' t') :
    futureRestrict t' ω'' ∘ iciShiftOrderIso t t' ∈ futureSet Ω ω t := by
  classical
  have hω''Ω : ω'' ∈ Ω := consistencyContext_subset Ω ω' t' hω''
  have heq0 : timeCurry ω t = timeCurry ω'' t' := by
    ext e
    exact (congrFun heq e).trans ((mem_consistencyContext.mp hω'').2 e t' le_rfl).symm
  let seq := prefixTower Ω hit ω ω'' hω''Ω t t'
  let ωtilde : E × T → S := fun p ↦
    if hp : t ≤ p.2 then seq ((natOrderIsoIci t).symm ⟨p.2, hp⟩) p else ω p
  have hagree : ∀ (N : ℕ) (e : E) (s : T), s ≤ Order.succ^[N] t →
      seq N (e, s) = ωtilde (e, s) := by
    intro N e s hs
    by_cases hts : t ≤ s
    · simp only [ωtilde, hts, ↓reduceDIte]
      let m : ℕ := (natOrderIsoIci t).symm ⟨s, hts⟩
      have hm_eq : natOrderIsoIci t m = ⟨s, hts⟩ :=
        (natOrderIsoIci t).apply_symm_apply ⟨s, hts⟩
      have hm_val : Order.succ^[m] t = s := congrArg Subtype.val hm_eq
      have hmN : m ≤ N := by
        rw [← (natOrderIsoIci t).le_iff_le]
        exact show natOrderIsoIci t m ≤ natOrderIsoIci t N by rw [hm_eq]; exact hs
      have hcon := prefixTower_agree_of_le hit hω hω''Ω heq0 hmN
      exact (mem_consistencyContext.mp hcon).2 e s hm_val.ge
    · simp only [ωtilde, hts, ↓reduceDIte]
      have hcon := (prefixTower_spec hit hω hω''Ω heq0 N).1
      exact (mem_consistencyContext.mp hcon).2 e s (le_of_not_ge hts)
  have hωtildeΩ : ωtilde ∈ Ω := by
    refine hclosed ωtilde fun u ↦ ?_
    by_cases htu : t ≤ u
    · let N : ℕ := (natOrderIsoIci t).symm ⟨u, htu⟩
      have hNu : Order.succ^[N] t = u :=
        congrArg Subtype.val ((natOrderIsoIci t).apply_symm_apply ⟨u, htu⟩)
      refine ⟨seq N, consistencyContext_subset Ω ω t
        (prefixTower_spec hit hω hω''Ω heq0 N).1, fun e s hsu ↦ ?_⟩
      exact hagree N e s (hsu.trans hNu.ge)
    · refine ⟨seq 0, consistencyContext_subset Ω ω t
        (prefixTower_spec hit hω hω''Ω heq0 0).1, fun e s hsu ↦ ?_⟩
      exact hagree 0 e s (hsu.trans (le_of_not_ge htu))
  have hωtilde_con : ωtilde ∈ consistencyContext Ω ω t :=
    ⟨hωtildeΩ, fun e s hst ↦ (hagree 0 e s hst).symm⟩
  refine ⟨ωtilde, hωtilde_con, ?_⟩
  funext x e
  simp only [Function.comp_apply, futureRestrict_apply, timeCurry_apply]
  let n : ℕ := (natOrderIsoIci t).symm x
  have hxn : natOrderIsoIci t n = x := (natOrderIsoIci t).apply_symm_apply x
  have hx1 : x.1 = Order.succ^[n] t := congrArg Subtype.val hxn.symm
  have hx2 : (iciShiftOrderIso t t' x).1 = Order.succ^[n] t' := rfl
  rw [hx1, hx2]
  have hspec := congrFun (prefixTower_spec hit hω hω''Ω heq0 n).2 e
  simp only [timeCurry_apply] at hspec
  rw [← hspec]
  exact (hagree n e (Order.succ^[n] t) le_rfl).symm

/-- Every prefix-closed context over a successor-archimedean linear order without maximal elements
that admits an iterator is determinable. -/
theorem isDeterminable_of_hasIterator
    [LinearOrder T] [SuccOrder T] [NoMaxOrder T] [IsSuccArchimedean T]
    {Ω : Set (E × T → S)} (hclosed : IsPrefixClosed Ω) (hit : HasIterator Ω) :
    IsDeterminable Ω := by
  rw [isDeterminable_iff_exists_orderIso]
  intro ω hω ω' hω' t t' heq
  refine ⟨iciShiftOrderIso t t', ?_⟩
  ext f
  constructor
  · rintro ⟨ωtilde, hωtilde, rfl⟩
    have hmem : futureRestrict t ωtilde ∘ iciShiftOrderIso t' t ∈ futureSet Ω ω' t' :=
      futureRestrict_mem_of_hasIterator hclosed hit hω' heq.symm hωtilde
    refine ⟨_, hmem, ?_⟩
    funext x
    change futureRestrict t ωtilde ((iciShiftOrderIso t' t) ((iciShiftOrderIso t t') x)) = _
    rw [← iciShiftOrderIso_symm t t', OrderIso.symm_apply_apply]
  · rintro ⟨g, ⟨ω'', hω'', rfl⟩, rfl⟩
    exact futureRestrict_mem_of_hasIterator hclosed hit hω heq hω''

/-- For any prefix-closed context over a successor-archimedean linear order without maximal
elements, determinability is equivalent to admitting an iterator. -/
theorem isDeterminable_iff_hasIterator
    [LinearOrder T] [SuccOrder T] [NoMaxOrder T] [IsSuccArchimedean T]
    {Ω : Set (E × T → S)} (hclosed : IsPrefixClosed Ω) :
    IsDeterminable Ω ↔ HasIterator Ω :=
  ⟨hasIterator_of_isDeterminable, isDeterminable_of_hasIterator hclosed⟩

/-- Characterization of determinability by iterators for prefix-closed contexts over `ℕ`. -/
theorem isDeterminable_iff_hasIterator_nat {Ω : Set (E × ℕ → S)} (hclosed : IsPrefixClosed Ω) :
    IsDeterminable Ω ↔ HasIterator Ω :=
  isDeterminable_iff_hasIterator hclosed

/-- Characterization of determinability by iterators for prefix-closed contexts over `ℤ`. -/
theorem isDeterminable_iff_hasIterator_int {Ω : Set (E × ℤ → S)} (hclosed : IsPrefixClosed Ω) :
    IsDeterminable Ω ↔ HasIterator Ω :=
  isDeterminable_iff_hasIterator hclosed

end IteratorToDeterminable

end Papers.arxiv_2509_25880
