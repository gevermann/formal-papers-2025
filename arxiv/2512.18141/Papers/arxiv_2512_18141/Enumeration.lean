module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Streit, Vijay K. Garg, "Constrained
   Cuts, Flows, and Lattice-Linearity", arXiv:2512.18141, https://arxiv.org/abs/2512.18141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18141.MinCutLattice
public import Papers.arxiv_2512_18141.MinCutExamples

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Irreducible Min-Cuts, Exact Enumeration, and Poset Slicing

Formalizes Section 5 (Applications, `main.tex:1079-1509`) of Robert Streit and Vijay K. Garg,
*"Constrained Cuts, Flows, and Lattice-Linearity"* (`arXiv:2512.18141`):

* **Irreducible count bound** (`main.tex:1136, 1418`): the sublattice of min-cuts satisfying any
  finite conjunction `B_1 ∧ … ∧ B_k` of regular predicates has at most `|V \ {s, t}| ≤ |V|`
  join-irreducible elements.
* **Algorithm 3 (`alg:irreducibles`, `main.tex:1110-1148`)**: computes the exact set of
  join-irreducible min-cuts satisfying a regular predicate `B` via parallel invocations of
  strong-advancement LLP from singleton initial states `{u}`, in `≤ k + 1` rounds for
  `k`-transition `B` (and `≤ 1` round for unconstrained min-cuts, `main.tex:1146-1148`).
* **Algorithm 4 (`alg:enumeration`, `main.tex:1368-1404`), Lemma `lem:ideal` (`main.tex:1430-1437`),
  and Theorem `thm:enum-correct` (`main.tex:1439-1471`)**: documents the three boundary/termination
  bugs in the literal pseudocode (with compiling witnesses `alg4_literal_nontermination_witness`
  and `alg3_literal_includes_bot_witness`), formalizes the repaired terminating ideal-enumeration
  recursion `enumIdeals`, proves the ideal invariant (`lem_ideal`) and recursion depth bound
  `≤ |I|`, and proves via Birkhoff's theorem that `enumerateMinCuts` lists every min-cut
  satisfying `B` **exactly once** (`enumerateMinCuts_nodup`, `mem_enumerateMinCuts_iff`).
* **Algorithm 5 (`alg:slicing`, `main.tex:1474-1508`)**: poset-slicing search `slicingMinCut`
  evaluating an arbitrary predicate `B` over the `R` min-cuts satisfying a regular slice `B_reg`.
* **Joint non-vacuity witness** (`section5_nondegenerate_witness`): instantiates all headline
  theorems simultaneously on a concrete non-degenerate 5-vertex terminal flow network.

## Main definitions

* `Papers.arxiv_2512_18141.leastSatMinCutContaining`,
  `Papers.arxiv_2512_18141.computeIrreducibles`: repaired Algorithm 3 (`alg:irreducibles`).
* `Papers.arxiv_2512_18141.minElements`, `Papers.arxiv_2512_18141.upperIn`,
  `Papers.arxiv_2512_18141.nextAvailable`, `Papers.arxiv_2512_18141.EnumValidState`,
  `Papers.arxiv_2512_18141.enumIdeals`, `Papers.arxiv_2512_18141.enumerateMinCuts`:
  repaired Algorithm 4 (`alg:enumeration`).
* `Papers.arxiv_2512_18141.slicingMinCut`: Algorithm 5 (`alg:slicing`).

## Main results

* `Papers.arxiv_2512_18141.cor_irr_count`: `≤ |V \ {s, t}| ≤ |V|` irreducible count bound
  (`main.tex:1136, 1418`).
* `Papers.arxiv_2512_18141.computeIrreducibles_eq_supIrred`,
  `Papers.arxiv_2512_18141.computeIrreducibles_rounds_le`: correctness and round bound of
  Algorithm 3.
* `Papers.arxiv_2512_18141.lem_ideal_step`, `Papers.arxiv_2512_18141.lem_ideal`:
  **Lemma `lem:ideal`**.
* `Papers.arxiv_2512_18141.enumerateMinCuts_nodup`,
  `Papers.arxiv_2512_18141.mem_enumerateMinCuts_iff`,
  `Papers.arxiv_2512_18141.length_enumerateMinCuts`: **Theorem `thm:enum-correct`**.
* `Papers.arxiv_2512_18141.slicingMinCut_isSome_iff`,
  `Papers.arxiv_2512_18141.slicingMinCut_spec`: correctness of Algorithm 5.
-/

public section

namespace Papers.arxiv_2512_18141

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Finite Conjunctions of Regular Predicates and Irreducible Count Bound -/

/-- A finite conjunction of regular predicates on `Finset ι` is regular
(iterating Lemma `lem:basic-LLP`, `main.tex:519-521`). -/
theorem isRegularFinset_forall_fin {ι : Type*} {k : ℕ}
    (Bs : Fin k → Finset ι → Prop) (hBs : ∀ i, IsRegularFinset (Bs i)) :
    IsRegularFinset (fun X ↦ ∀ i, Bs i X) := by
  refine ⟨?_, ?_⟩
  · intro X hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    obtain ⟨v, hv⟩ := (hBs i).1 X hi
    exact ⟨v, fun Y hXY hiff hY ↦ hv Y hXY hiff (hY i)⟩
  · intro X hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    obtain ⟨v, hv⟩ := (hBs i).2 X hi
    exact ⟨v, fun Y hYX hiff hY ↦ hv Y hYX hiff (hY i)⟩

/-- Any regular predicate on `Finset ι` (with `Finite ι`) is closed under intersection and union,
even when `ι` is empty. -/
theorem isRegularFinset_closed {ι : Type*} [Finite ι] [DecidableEq ι] {B : Finset ι → Prop}
    (hreg : IsRegularFinset B) :
    (∀ X Y, B X → B Y → B (X ∩ Y)) ∧ (∀ X Y, B X → B Y → B (X ∪ Y)) := by
  by_cases hne : Nonempty ι
  · exact isRegularFinset_iff_sublattice.mp hreg
  · rw [not_nonempty_iff] at hne
    refine ⟨fun X Y hX _ ↦ ?_, fun X Y hX _ ↦ ?_⟩
    · have : X ∩ Y = X := Subsingleton.elim _ _
      rwa [this]
    · have : X ∪ Y = X := Subsingleton.elim _ _
      rwa [this]

/-- Noncomputable ring of sets of min-cuts satisfying a regular predicate `B`. -/
noncomputable def regularMinCutsRing {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hst : N.s ≠ N.t) (B : Finset (NonTerm N) → Prop)
    (hreg : IsRegularFinset B) : RingOfSets (NonTerm N) := by
  classical
  exact constrainedMinCutsRing N hst B
    (isRegularFinset_closed hreg).1 (isRegularFinset_closed hreg).2

theorem mem_regularMinCutsRing_iff {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hst : N.s ≠ N.t) (B : Finset (NonTerm N) → Prop)
    (hreg : IsRegularFinset B) (X : Finset (NonTerm N)) :
    X ∈ (regularMinCutsRing N hst B hreg).carrier ↔ cutPred N N.IsMinCut X ∧ B X := by
  classical
  exact mem_constrainedMinCutsRing_iff N hst B _ _ X

/-- The number of non-terminal vertices is at most the total number of vertices. -/
theorem card_nonTerm_le_card {V : Type*} [Fintype V] [DecidableEq V] (N : Network V) :
    Fintype.card (NonTerm N) ≤ Fintype.card V :=
  Fintype.card_subtype_le _

/-- **Irreducible count bound** (`main.tex:1136, 1418`): for any finite `(s, t)`-network `N`
(`N.s ≠ N.t`) and any finite family `Bs : Fin k → Finset (NonTerm N) → Prop` of regular
predicates whose constrained min-cut sublattice `R` is nonempty, the number of strictly
join-irreducible elements of `R` is bounded above by `|V \ {s, t}| ≤ |V|`. -/
theorem cor_irr_count {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (hst : N.s ≠ N.t) {k : ℕ}
    (Bs : Fin k → Finset (NonTerm N) → Prop) (hBs : ∀ i, IsRegularFinset (Bs i))
    (hne : ∃ X : Finset (NonTerm N), cutPred N N.IsMinCut X ∧ ∀ i, Bs i X) :
    let hreg := isRegularFinset_forall_fin Bs hBs
    let R := regularMinCutsRing N hst (fun X ↦ ∀ i, Bs i X) hreg
    Nat.card { X : R.Elem // SupIrred X } ≤ Fintype.card (NonTerm N) ∧
      Nat.card { X : R.Elem // SupIrred X } ≤ Fintype.card V := by
  dsimp only
  let hreg := isRegularFinset_forall_fin Bs hBs
  let R := regularMinCutsRing N hst (fun X ↦ ∀ i, Bs i X) hreg
  have hRne : R.carrier.Nonempty := by
    obtain ⟨X, hX⟩ := hne
    exact ⟨X, (mem_regularMinCutsRing_iff N hst _ hreg X).mpr hX⟩
  have h1 : Nat.card { X : R.Elem // SupIrred X } ≤ Fintype.card (NonTerm N) :=
    card_supIrred_ringOfSets_le hRne
  exact ⟨h1, h1.trans (card_nonTerm_le_card N)⟩

/-! ### Algorithm 3: Computing Irreducible Min-Cuts (`alg:irreducibles`, `main.tex:1110-1148`) -/

/-- Conjoining a `k`-transition predicate `B` with the single-vertex forcing predicate
`B_{∅ ⇒ u}` yields a `(k + 1)`-transition (hence `(k + 2)`-transition, `main.tex:1144`)
predicate. -/
theorem isKTransition_and_implicational_empty {V : Type*}
    {N : Network V} {B : Finset (NonTerm N) → Prop} {k : ℕ}
    (hB : IsKTransition B k) (u : NonTerm N) :
    IsKTransition (fun X ↦ B X ∧ implicationalCut ∅ u X) (k + 1) ∧
      IsKTransition (fun X ↦ B X ∧ implicationalCut ∅ u X) (k + 2) := by
  have h1 : IsKTransition (fun X ↦ B X ∧ implicationalCut ∅ u X) (k + 1) :=
    isKTransition_and hB (isKTransition_one_implicationalCut_empty u)
  exact ⟨h1, fun m x hx ↦ (h1 m x hx).trans (by omega)⟩

/-- Helper invoking strong-advancement LLP from initial state `{u}` to find the least min-cut
satisfying `B` that contains `u` (`main.tex:1126, 1231`). Returns `(result, rounds)`. -/
noncomputable def leastSatMinCutContainingWithRounds {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) (advB : Finset (NonTerm N) → Finset (NonTerm N))
    (u : NonTerm N) : Option (Finset (NonTerm N)) × ℕ := by
  classical
  exact llpSolve (cutPred N N.IsMinCut) B (strongMinCutAdv N f) advB {u}

/-- The least min-cut satisfying `B` that contains `u`, or `none` if none exists. -/
noncomputable def leastSatMinCutContaining {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) (advB : Finset (NonTerm N) → Finset (NonTerm N))
    (u : NonTerm N) : Option (Finset (NonTerm N)) :=
  (leastSatMinCutContainingWithRounds N f B advB u).1

/-- Exact specification of `leastSatMinCutContaining`: returns `some X` iff some min-cut
satisfying `B` contains `u`, in which case `X` is the unique least such cut. -/
theorem leastSatMinCutContaining_spec {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {B : Finset (NonTerm N) → Prop} {advB : Finset (NonTerm N) → Finset (NonTerm N)}
    (hadvB : IsProgressAdv B advB) (u : NonTerm N) :
    match leastSatMinCutContaining N f B advB u with
    | some X =>
        u ∈ X ∧ cutPred N N.IsMinCut X ∧ B X ∧
          ∀ Y, u ∈ Y → cutPred N N.IsMinCut Y → B Y → X ⊆ Y
    | none => ¬ ∃ Y, u ∈ Y ∧ cutPred N N.IsMinCut Y ∧ B Y := by
  classical
  have hcorr := llpSolve_correct
    (isStrongAdv_strongMinCutAdv hst hf).toIsProgressAdv hadvB ({u} : Finset (NonTerm N))
  dsimp only [leastSatMinCutContaining, leastSatMinCutContainingWithRounds]
  cases hres : (llpSolve (cutPred N N.IsMinCut) B (strongMinCutAdv N f) advB {u}).1 with
  | none =>
    rintro ⟨Y, huY, hYmc, hYB⟩
    exact (hcorr.2.1 hres) ⟨Y, Finset.singleton_subset_iff.mpr huY, hYmc, hYB⟩
  | some X =>
    rcases hcorr.1 X hres with ⟨hsub, hXmc, hXB, hleast⟩
    exact ⟨Finset.singleton_subset_iff.mp hsub, hXmc, hXB,
      fun Y huY hYmc hYB ↦ hleast Y (Finset.singleton_subset_iff.mpr huY) hYmc hYB⟩

/-- **Round bound for Algorithm 3 (`main.tex:1143-1148`)**: when `B` is `k`-transition with strong
advancement `advB`, each parallel branch `leastSatMinCutContainingWithRounds` terminates in at
most `k + 1` rounds; for unconstrained min-cuts (`B ≡ True`, `k = 0`), each branch takes at most
`1` round (`O(T_MF)` parallel time). -/
theorem computeIrreducibles_rounds_le {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {B : Finset (NonTerm N) → Prop} {advB : Finset (NonTerm N) → Finset (NonTerm N)}
    {k : ℕ} (hadvB : IsStrongAdv B advB) (hk : IsKTransition B k) (u : NonTerm N) :
    (leastSatMinCutContainingWithRounds N f B advB u).2 ≤ k + 1 := by
  classical
  exact llpLoop_rounds_le_of_kTransition (isStrongAdv_strongMinCutAdv hst hf) hadvB hk _ {u}

/-- **Repaired Algorithm 3 (`alg:irreducibles`, `main.tex:1110-1131`)**: computes the finite set of
strictly join-irreducible min-cuts satisfying `B` by collecting `leastSatMinCutContaining` over all
`u : NonTerm N` (discarding `none`) and excluding the bottom element `X_⊥` (when one exists). -/
noncomputable def computeIrreducibles {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) (advB : Finset (NonTerm N) → Finset (NonTerm N)) :
    Finset (Finset (NonTerm N)) := by
  classical
  exact match (llpConstrainedMinCutStrong N f B advB).1 with
  | none => ∅
  | some Xbot =>
      (Finset.univ.biUnion fun u : NonTerm N ↦
        match leastSatMinCutContaining N f B advB u with
        | none => ∅
        | some X => {X}).erase Xbot

/-- **Exact correctness of Algorithm 3 (`main.tex:1105-1138`)**: for any regular predicate `B` with
progress advancement `advB` and nonempty constrained min-cut sublattice `R`,
`computeIrreducibles N f B advB` equals the exact set of strictly join-irreducible elements
`SupIrred` of `R`. -/
theorem computeIrreducibles_eq_supIrred {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {B : Finset (NonTerm N) → Prop} {advB : Finset (NonTerm N) → Finset (NonTerm N)}
    (hreg : IsRegularFinset B) (hadvB : IsProgressAdv B advB)
    (hne : ∃ X : Finset (NonTerm N), cutPred N N.IsMinCut X ∧ B X)
    (X : Finset (NonTerm N)) :
    X ∈ computeIrreducibles N f B advB ↔
      ∃ (hX : X ∈ (regularMinCutsRing N hst B hreg).carrier),
        SupIrred (⟨X, hX⟩ : (regularMinCutsRing N hst B hreg).Elem) := by
  classical
  let R := regularMinCutsRing N hst B hreg
  have hRne : R.carrier.Nonempty := by
    obtain ⟨Y, hY⟩ := hne
    exact ⟨Y, (mem_regularMinCutsRing_iff N hst B hreg Y).mpr hY⟩
  have hbot_spec := llpConstrainedMinCutStrong_correct hst hf hadvB
  unfold computeIrreducibles
  cases hbot : (llpConstrainedMinCutStrong N f B advB).1 with
  | none =>
    exact absurd hne (hbot_spec.2 hbot)
  | some Xbot =>
    rcases hbot_spec.1 Xbot hbot with ⟨hbot_mc, hbot_B, hbot_least⟩
    have hbot_eq : Xbot = (R.botElem hRne).val := by
      have hbot_mem : Xbot ∈ R.carrier :=
        (mem_regularMinCutsRing_iff N hst B hreg Xbot).mpr ⟨hbot_mc, hbot_B⟩
      have hbm := (mem_regularMinCutsRing_iff N hst B hreg (R.botElem hRne).val).mp
        (R.botElem hRne).mem
      exact Finset.Subset.antisymm (hbot_least _ hbm.1 hbm.2) (R.botElem_le hRne ⟨Xbot, hbot_mem⟩)
    simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hXne, u, hu⟩
      have huspec := leastSatMinCutContaining_spec hst hf hadvB u
      cases hlu : leastSatMinCutContaining N f B advB u with
      | none =>
        rw [hlu] at hu
        exact absurd hu (Finset.notMem_empty X)
      | some Xu =>
        rw [hlu] at hu huspec
        have hXeq : X = Xu := Finset.mem_singleton.mp hu
        subst hXeq
        rcases huspec with ⟨huX, hXmc, hXB, hXleast⟩
        have hXmem : X ∈ R.carrier :=
          (mem_regularMinCutsRing_iff N hst B hreg X).mpr ⟨hXmc, hXB⟩
        refine ⟨hXmem, (isSupIrred_ringOfSets_iff_least_containing hRne ⟨X, hXmem⟩).mpr ?_⟩
        refine ⟨u, Finset.mem_sdiff.mpr ⟨huX, ?_⟩, fun Z hZ huZ ↦ ?_⟩
        · intro huBot
          have hbm := (mem_regularMinCutsRing_iff N hst B hreg (R.botElem hRne).val).mp
            (R.botElem hRne).mem
          have hbot_sub_X : X ⊆ (R.botElem hRne).val := hXleast _ huBot hbm.1 hbm.2
          have hX_eq_bot : X = Xbot :=
            Finset.Subset.antisymm (hbot_eq ▸ hbot_sub_X) (hbot_least X hXmc hXB)
          exact hXne hX_eq_bot
        · have hZm := (mem_regularMinCutsRing_iff N hst B hreg Z).mp hZ
          exact hXleast Z huZ hZm.1 hZm.2
    · rintro ⟨hXmem, hsup⟩
      obtain ⟨u, huDiff, huleast⟩ :=
        (isSupIrred_ringOfSets_iff_least_containing hRne ⟨X, hXmem⟩).mp hsup
      obtain ⟨huX, huNotBot⟩ := Finset.mem_sdiff.mp huDiff
      have hXne : X ≠ Xbot := by
        intro heq
        have huX' : u ∈ X := huX
        rw [heq, hbot_eq] at huX'
        exact huNotBot huX'
      refine ⟨hXne, u, ?_⟩
      have hXm := (mem_regularMinCutsRing_iff N hst B hreg X).mp hXmem
      have huspec := leastSatMinCutContaining_spec hst hf hadvB u
      cases hlu : leastSatMinCutContaining N f B advB u with
      | none =>
        rw [hlu] at huspec
        exact absurd ⟨X, huX, hXm.1, hXm.2⟩ huspec
      | some Xu =>
        rw [hlu] at huspec
        rcases huspec with ⟨huXu, hXumc, hXuB, hXuleast⟩
        have hXu_mem : Xu ∈ R.carrier :=
          (mem_regularMinCutsRing_iff N hst B hreg Xu).mpr ⟨hXumc, hXuB⟩
        have hXeq : X = Xu :=
          Finset.Subset.antisymm (huleast Xu hXu_mem huXu) (hXuleast X huX hXm.1 hXm.2)
        simp [hXeq]

/-- Cardinality bound for Algorithm 3: `computeIrreducibles` outputs at most `|V \ {s, t}|` cuts. -/
theorem card_computeIrreducibles_le {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) (advB : Finset (NonTerm N) → Finset (NonTerm N)) :
    (computeIrreducibles N f B advB).card ≤ Fintype.card (NonTerm N) := by
  classical
  unfold computeIrreducibles
  cases (llpConstrainedMinCutStrong N f B advB).1 with
  | none => simp
  | some Xbot =>
    calc ((Finset.univ.biUnion fun u : NonTerm N ↦
            match leastSatMinCutContaining N f B advB u with
            | none => ∅
            | some X => {X}).erase Xbot).card
        ≤ (Finset.univ.biUnion fun u : NonTerm N ↦
            match leastSatMinCutContaining N f B advB u with
            | none => ∅
            | some X => {X}).card := Finset.card_erase_le
      _ ≤ ∑ u : NonTerm N,
            (match leastSatMinCutContaining N f B advB u with
            | none => (∅ : Finset (Finset (NonTerm N)))
            | some X => {X}).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : NonTerm N, 1 := Finset.sum_le_sum
            (f := fun u : NonTerm N ↦
              (match leastSatMinCutContaining N f B advB u with
              | none => (∅ : Finset (Finset (NonTerm N)))
              | some X => {X}).card)
            fun u _ ↦ by
            cases leastSatMinCutContaining N f B advB u <;> simp
      _ = Fintype.card (NonTerm N) := by simp

/-- **Witness that literal Algorithm 3 includes `X_⊥` when `X_⊥ ≠ ∅`** (`main.tex:1124-1128`):
on `bottleneckPathNet 1` (`s -(2)-> 1 -(1)-> t`) with `B ≡ True`, the unique min-cut is the
nonempty bottom cut `X_⊥ = Finset.univ`. The raw Algorithm 3 loop produces `{X_⊥}` (which is not
strictly join-irreducible), whereas repaired `computeIrreducibles` correctly returns `∅`. -/
theorem alg3_literal_includes_bot_witness :
    let N := bottleneckPathNet 1
    let f := bottleneckPathFlow 1
    let B : Finset (NonTerm N) → Prop := fun _ ↦ True
    let advB : Finset (NonTerm N) → Finset (NonTerm N) := fun _ ↦ ∅
    let u : NonTerm N := ⟨1, by decide, by decide⟩
    IsTerminalNetwork N ∧ N.s ≠ N.t ∧ f.IsMaxFlow ∧
      (llpConstrainedMinCutStrong N f B advB).1 = some Finset.univ ∧
      leastSatMinCutContaining N f B advB u = some Finset.univ ∧
      computeIrreducibles N f B advB = ∅ := by
  let N := bottleneckPathNet 1
  let f := bottleneckPathFlow 1
  let B : Finset (NonTerm N) → Prop := fun _ ↦ True
  let advB : Finset (NonTerm N) → Finset (NonTerm N) := fun _ ↦ ∅
  let u : NonTerm N := ⟨1, by decide, by decide⟩
  have hst : N.s ≠ N.t := bottleneckPathNet_s_ne_t 1
  have hmax : f.IsMaxFlow := bottleneckPathFlow_isMaxFlow 1
  have hadvB : IsProgressAdv B advB :=
    { sound := fun _ _ h ↦ absurd h (Finset.notMem_empty _)
      progress := fun _ h _ ↦ absurd trivial h }
  have hbot : (llpConstrainedMinCutStrong N f B advB).1 = some Finset.univ := by
    have hc := llpConstrainedMinCutStrong_correct hst hmax hadvB
    cases h : (llpConstrainedMinCutStrong N f B advB).1 with
    | none =>
      exact absurd ⟨Finset.univ, (bottleneckPathNet_isMinCut_iff 1 _).mpr rfl, trivial⟩ (hc.2 h)
    | some X =>
      congr 1
      exact (bottleneckPathNet_isMinCut_iff 1 X).mp (hc.1 X h).1
  have hu_res : leastSatMinCutContaining N f B advB u = some Finset.univ := by
    have hc := leastSatMinCutContaining_spec hst hmax hadvB u
    cases h : leastSatMinCutContaining N f B advB u with
    | none =>
      rw [h] at hc
      exact absurd ⟨Finset.univ, Finset.mem_univ u,
        (bottleneckPathNet_isMinCut_iff 1 _).mpr rfl, trivial⟩ hc
    | some X =>
      rw [h] at hc
      congr 1
      exact (bottleneckPathNet_isMinCut_iff 1 X).mp hc.2.1
  have hirr : computeIrreducibles N f B advB = ∅ := by
    have hreg : IsRegularFinset B :=
      ⟨fun _ h ↦ absurd trivial h, fun _ h ↦ absurd trivial h⟩
    have hne : ∃ X : Finset (NonTerm N), cutPred N N.IsMinCut X ∧ B X :=
      ⟨Finset.univ, (bottleneckPathNet_isMinCut_iff 1 _).mpr rfl, trivial⟩
    ext X
    rw [computeIrreducibles_eq_supIrred hst hmax hreg hadvB hne X]
    simp only [Finset.notMem_empty, iff_false, not_exists]
    intro hXmem hsup
    apply hsup.1
    intro Y _
    have hXuniv : X = Finset.univ :=
      (bottleneckPathNet_isMinCut_iff 1 X).mp
        ((mem_regularMinCutsRing_iff N hst B hreg X).mp hXmem).1
    have hYuniv : Y.val = Finset.univ :=
      (bottleneckPathNet_isMinCut_iff 1 Y.val).mp
        ((mem_regularMinCutsRing_iff N hst B hreg Y.val).mp Y.mem).1
    rw [RingOfSets.elem_le_iff]
    change X ⊆ Y.val
    rw [hXuniv, hYuniv]
  exact ⟨bottleneckPathNet_terminal 1, hst, hmax, hbot, hu_res, hirr⟩

/-! ### Ideal Enumeration on Finite Posets (Algorithm 4, Lemma `lem:ideal`, `thm:enum-correct`) -/

/-- **State invariant for Algorithm 4 (`lem:ideal`, `main.tex:1430-1437`)**: `K` is an order ideal
(lower set) of `P`, `K` and `I` are disjoint, and `K ∪ I` is an order ideal of `P`. -/
@[expose] def EnumValidState {P : Type*} [PartialOrder P] [DecidableEq P] (K I : Finset P) : Prop :=
  IsLowerSet (K : Set P) ∧ Disjoint K I ∧ IsLowerSet ((K ∪ I : Finset P) : Set P)

section PosetIdeals

variable {P : Type*} [PartialOrder P] [DecidableEq P]
  [DecidableRel (· ≤ · : P → P → Prop)]

/-- The minimal elements of a finite subset `I` of a poset `P` (`main.tex:1391`). -/
@[expose] def minElements (I : Finset P) : Finset P :=
  I.filter fun x ↦ ∀ y ∈ I, ¬ (y ≤ x ∧ y ≠ x)

/-- The principal upper filter `{y ∈ I | x ≤ y}` of `x` inside `I` (`main.tex:1394`). -/
@[expose] def upperIn (I : Finset P) (x : P) : Finset P :=
  I.filter fun y ↦ x ≤ y

/-- Literal Algorithm 4 line 1399 update `I \ ⋃_{x ∈ X \ L} U_x` (which omits removing `L` from
`I`). -/
@[expose] def alg4LiteralNext (I L : Finset P) : Finset P :=
  I \ ((minElements I \ L).biUnion (upperIn I))

/-- Repaired next-state available set `J` for Algorithm 4 (`main.tex:1399` with `L` removed):
removes both the newly committed minimal elements `L` and the upper filters of all skipped minimal
elements `minElements I \ L`. -/
@[expose] def nextAvailable (I L : Finset P) : Finset P :=
  (I \ L) \ ((minElements I \ L).biUnion (upperIn I))

/-- **Witness to the non-termination and duplicate-listing bugs in literal Algorithm 4**
(`main.tex:1397-1402`):
1. On `I = ∅` with `L = ∅ ⊆ minElements ∅`, the recursive call `(K ∪ ∅, alg4LiteralNext ∅ ∅)`
   equals `(K, ∅)`, causing infinite self-recursion and duplicate listing of `⊔ K`.
2. On a nonempty poset (`I = Finset.univ` over `Fin 1`), taking the nonempty subset
   `L = minElements I` yields `alg4LiteralNext I L = I`, so `(K ∪ L, I)` is preserved on the next
   call (`(K ∪ L) ∪ L = K ∪ L` and `alg4LiteralNext I L = I`), causing infinite recursion and
   duplicate listing of `⊔ (K ∪ L)`. -/
theorem alg4_literal_nontermination_witness :
    ((∅ : Finset (Fin 1)) ⊆ minElements (∅ : Finset (Fin 1)) ∧
      (∅ : Finset (Fin 1)) ∪ ∅ = ∅ ∧
      alg4LiteralNext (∅ : Finset (Fin 1)) ∅ = ∅) ∧
    (let I : Finset (Fin 1) := Finset.univ
     let L : Finset (Fin 1) := minElements I
     L.Nonempty ∧ L ⊆ minElements I ∧
       alg4LiteralNext I L = I ∧
       (L ∪ L = L)) := by
  refine ⟨⟨Finset.empty_subset _, rfl, ?_⟩, ?_⟩
  · ext x; simp [alg4LiteralNext]
  · refine ⟨⟨0, by simp [minElements]⟩, Finset.Subset.rfl, ?_, Finset.union_idempotent _⟩
    ext x; simp [alg4LiteralNext]

/-- Membership characterization of `minElements`. -/
theorem mem_minElements_iff {I : Finset P} {x : P} :
    x ∈ minElements I ↔ x ∈ I ∧ ∀ y ∈ I, ¬ y < x := by
  simp only [minElements, Finset.mem_filter, lt_iff_le_and_ne]

/-- Every minimal element of `I` lies in `I`. -/
theorem minElements_subset (I : Finset P) : minElements I ⊆ I :=
  Finset.filter_subset _ _

/-- `nextAvailable I L` is always a subset of `I`. -/
theorem nextAvailable_subset (I L : Finset P) : nextAvailable I L ⊆ I :=
  Finset.sdiff_subset.trans Finset.sdiff_subset

/-- Removing a nonempty subset `L ⊆ minElements I` strictly decreases `I.card`. -/
theorem card_nextAvailable_lt {I L : Finset P} (hLne : L.Nonempty) (hLsub : L ⊆ minElements I) :
    (nextAvailable I L).card < I.card := by
  obtain ⟨x, hxL⟩ := hLne
  have hxI : x ∈ I := minElements_subset I (hLsub hxL)
  have hxnot : x ∉ nextAvailable I L := fun h ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hxL
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨nextAvailable_subset I L, fun heq ↦ hxnot (heq.symm ▸ hxI)⟩)

/-- **Lemma `lem:ideal` (inductive step)** (`main.tex:1430-1437`): for any valid state `(K, I)` and
any subset `L ⊆ minElements I`, the successor state `(K ∪ L, nextAvailable I L)` preserves
`EnumValidState` (in particular, `K ∪ L` is an order ideal of `P`). -/
theorem lem_ideal_step {K I L : Finset P} (hvalid : EnumValidState K I)
    (hLsub : L ⊆ minElements I) :
    EnumValidState (K ∪ L) (nextAvailable I L) := by
  rcases hvalid with ⟨hKlow, hdisj, hKIlow⟩
  have hLI : L ⊆ I := hLsub.trans (minElements_subset I)
  refine ⟨?_, ?_, ?_⟩
  · intro y z hzy hy
    have hy' : y ∈ K ∪ L := hy
    rcases Finset.mem_union.mp hy' with hyK | hyL
    · exact Finset.mem_union_left L (hKlow hzy hyK)
    · have hyKI : y ∈ (K ∪ I : Finset P) := Finset.mem_union_right K (hLI hyL)
      have hzKI : z ∈ (K ∪ I : Finset P) := hKIlow hzy hyKI
      rcases eq_or_lt_of_le hzy with rfl | hzlt
      · exact Finset.mem_union_right K hyL
      · rcases Finset.mem_union.mp hzKI with hzK | hzI
        · exact Finset.mem_union_left L hzK
        · exact absurd hzlt ((mem_minElements_iff.mp (hLsub hyL)).2 z hzI)
  · rw [Finset.disjoint_left]
    intro x hxKL hxJ
    have hxIL : x ∈ I \ L := (Finset.mem_sdiff.mp hxJ).1
    rcases Finset.mem_union.mp hxKL with hxK | hxL
    · exact (Finset.disjoint_left.mp hdisj) hxK (Finset.mem_sdiff.mp hxIL).1
    · exact (Finset.mem_sdiff.mp hxIL).2 hxL
  · intro y z hzy hy
    have hy' : y ∈ (K ∪ L) ∪ nextAvailable I L := hy
    have hyKI : y ∈ (K ∪ I : Finset P) := by
      rcases Finset.mem_union.mp hy' with hyKL | hyJ
      · rcases Finset.mem_union.mp hyKL with hyK | hyL
        · exact Finset.mem_union_left I hyK
        · exact Finset.mem_union_right K (hLI hyL)
      · exact Finset.mem_union_right K (nextAvailable_subset I L hyJ)
    have hzKI : z ∈ (K ∪ I : Finset P) := hKIlow hzy hyKI
    rcases Finset.mem_union.mp hzKI with hzK | hzI
    · exact Finset.mem_union_left _ (Finset.mem_union_left L hzK)
    · by_cases hzL : z ∈ L
      · exact Finset.mem_union_left _ (Finset.mem_union_right K hzL)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hzI, hzL⟩, ?_⟩)
        intro hbi
        obtain ⟨x, hxML, hxz⟩ := Finset.mem_biUnion.mp hbi
        have hxM := (Finset.mem_sdiff.mp hxML).1
        have hxNotL := (Finset.mem_sdiff.mp hxML).2
        have hxI : x ∈ I := minElements_subset I hxM
        have hxzle : x ≤ z := (Finset.mem_filter.mp hxz).2
        have hxyle : x ≤ y := hxzle.trans hzy
        rcases Finset.mem_union.mp hy' with hyKL | hyJ
        · rcases Finset.mem_union.mp hyKL with hyK | hyL
          · exact (Finset.disjoint_left.mp hdisj) (hKlow hxyle hyK) hxI
          · rcases eq_or_lt_of_le hxyle with rfl | hxylt
            · exact hxNotL hyL
            · exact (mem_minElements_iff.mp (hLsub hyL)).2 x hxI hxylt
        · have hyNotBi := (Finset.mem_sdiff.mp hyJ).2
          have hyI : y ∈ I := nextAvailable_subset I L hyJ
          exact hyNotBi (Finset.mem_biUnion.mpr ⟨x, hxML, Finset.mem_filter.mpr ⟨hyI, hxyle⟩⟩)

/-- **Repaired Algorithm 4 (`listNext`, `main.tex:1387-1403`)**: recursively enumerates all order
ideals `D` of `P` with `K ⊆ D ⊆ K ∪ I` by emitting `K` and recursing over all **nonempty** subsets
`L ⊆ minElements I` with `K' = K ∪ L` and `I' = nextAvailable I L` (strictly decreasing `I.card`).
-/
noncomputable def enumIdeals (K I : Finset P) : List (Finset P) :=
  K :: (((minElements I).powerset.erase ∅).toList.attach.flatMap fun ⟨L, hL⟩ ↦
    have hLmem : L ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL
    have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hLmem).1
    have hLsub : L ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hLmem).2
    have _hdec : (nextAvailable I L).card < I.card := card_nextAvailable_lt hLne hLsub
    enumIdeals (K ∪ L) (nextAvailable I L))
termination_by I.card

/-- Maximum recursion depth of `enumIdeals K I` (`main.tex:1423`). -/
noncomputable def enumIdealsDepth (K I : Finset P) : ℕ :=
  (((minElements I).powerset.erase ∅).toList.attach.map fun ⟨L, hL⟩ ↦
    have hLmem : L ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL
    have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hLmem).1
    have hLsub : L ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hLmem).2
    have _hdec : (nextAvailable I L).card < I.card := card_nextAvailable_lt hLne hLsub
    enumIdealsDepth (K ∪ L) (nextAvailable I L) + 1).foldl max 0
termination_by I.card

private theorem foldl_max_le {α : Type*} (l : List α) (f : α → ℕ) (init bound : ℕ)
    (hinit : init ≤ bound) (hl : ∀ x ∈ l, f x ≤ bound) :
    (l.map f).foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => simpa using hinit
  | cons a tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (max init (f a)) (max_le hinit (hl a List.mem_cons_self))
      fun x hx ↦ hl x (List.mem_cons_of_mem a hx)

/-- **Recursion depth bound (`main.tex:1423`)**: `enumIdealsDepth K I ≤ I.card`. -/
theorem enumIdealsDepth_le (K I : Finset P) : enumIdealsDepth K I ≤ I.card := by
  induction hn : I.card using Nat.strong_induction_on generalizing K I with
  | ind n ih =>
    rw [enumIdealsDepth, ← hn]
    refine foldl_max_le _ _ 0 I.card (Nat.zero_le _) ?_
    rintro ⟨L, hL⟩ _
    have hLmem : L ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL
    have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hLmem).1
    have hLsub : L ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hLmem).2
    have hdec : (nextAvailable I L).card < I.card := card_nextAvailable_lt hLne hLsub
    have hrec := ih (nextAvailable I L).card (hn ▸ hdec) (K ∪ L) (nextAvailable I L) rfl
    dsimp only
    omega

private theorem ideal_branch_iff {K I D L : Finset P} (hvalid : EnumValidState K I)
    (hDlow : IsLowerSet (D : Set P)) (hKD : K ⊆ D) (hDKI : D ⊆ K ∪ I)
    (hLsub : L ⊆ minElements I) :
    (K ∪ L ⊆ D ∧ D ⊆ (K ∪ L) ∪ nextAvailable I L) ↔ L = D ∩ minElements I := by
  rcases hvalid with ⟨_, hdisj, _⟩
  constructor
  · rintro ⟨hKLD, hDsub⟩
    ext x
    simp only [Finset.mem_inter]
    constructor
    · intro hxL
      exact ⟨hKLD (Finset.mem_union_right K hxL), hLsub hxL⟩
    · rintro ⟨hxD, hxM⟩
      have hxI : x ∈ I := minElements_subset I hxM
      have hxNotK : x ∉ K := fun hxK ↦ (Finset.disjoint_left.mp hdisj) hxK hxI
      rcases Finset.mem_union.mp (hDsub hxD) with hxKL | hxJ
      · rcases Finset.mem_union.mp hxKL with hxK | hxL
        · exact absurd hxK hxNotK
        · exact hxL
      · by_contra hxNotL
        have hxNotBi := (Finset.mem_sdiff.mp hxJ).2
        exact hxNotBi (Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hxM, hxNotL⟩, Finset.mem_filter.mpr ⟨hxI, le_rfl⟩⟩)
  · rintro rfl
    refine ⟨Finset.union_subset hKD Finset.inter_subset_left, ?_⟩
    intro y hyD
    rcases Finset.mem_union.mp (hDKI hyD) with hyK | hyI
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyK)
    · by_cases hyM : y ∈ minElements I
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyD, hyM⟩))
      · refine Finset.mem_union_right _
          (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hyI, fun h ↦ hyM (Finset.mem_inter.mp h).2⟩, ?_⟩)
        intro hbi
        obtain ⟨x, hxML, hxy⟩ := Finset.mem_biUnion.mp hbi
        have hxM := (Finset.mem_sdiff.mp hxML).1
        have hxNotInter := (Finset.mem_sdiff.mp hxML).2
        have hxyle : x ≤ y := (Finset.mem_filter.mp hxy).2
        have hxD : x ∈ D := hDlow hxyle hyD
        exact hxNotInter (Finset.mem_inter.mpr ⟨hxD, hxM⟩)

/-- Exact membership and duplicate-freeness of `enumIdeals K I` for any valid state `(K, I)`. -/
theorem enumIdeals_spec {K I : Finset P} (hvalid : EnumValidState K I) :
    (∀ D : Finset P, D ∈ enumIdeals K I ↔ IsLowerSet (D : Set P) ∧ K ⊆ D ∧ D ⊆ K ∪ I) ∧
      (enumIdeals K I).Nodup := by
  induction hn : I.card using Nat.strong_induction_on generalizing K I with
  | ind n ih =>
    have hmem_iff : ∀ D : Finset P,
        D ∈ enumIdeals K I ↔ IsLowerSet (D : Set P) ∧ K ⊆ D ∧ D ⊆ K ∪ I := by
      intro D
      rw [enumIdeals, List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨⟨L, hL⟩, _, hDrec⟩)
        · exact ⟨hvalid.1, Finset.Subset.rfl, Finset.subset_union_left⟩
        · have hLmem : L ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL
          have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hLmem).1
          have hLsub : L ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hLmem).2
          have hdec : (nextAvailable I L).card < I.card := card_nextAvailable_lt hLne hLsub
          have hval' := lem_ideal_step hvalid hLsub
          have hrec := (ih (nextAvailable I L).card (hn ▸ hdec) hval' rfl).1 D |>.mp hDrec
          refine ⟨hrec.1, Finset.subset_union_left.trans hrec.2.1, hrec.2.2.trans ?_⟩
          exact Finset.union_subset
            (Finset.union_subset Finset.subset_union_left
              ((hLsub.trans (minElements_subset I)).trans Finset.subset_union_right))
            ((nextAvailable_subset I L).trans Finset.subset_union_right)
      · rintro ⟨hDlow, hKD, hDKI⟩
        by_cases hDK : D = K
        · exact Or.inl hDK
        · right
          have hdiff_ne : (D \ K).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact hDK (Finset.Subset.antisymm hempty hKD)
          obtain ⟨m, hmDiff, hmMin⟩ := Finset.exists_minimal hdiff_ne
          have hmD : m ∈ D := (Finset.mem_sdiff.mp hmDiff).1
          have hmNotK : m ∉ K := (Finset.mem_sdiff.mp hmDiff).2
          have hmI : m ∈ I := by
            rcases Finset.mem_union.mp (hDKI hmD) with hmK | hmI
            · exact absurd hmK hmNotK
            · exact hmI
          have hmMinI : m ∈ minElements I := by
            rw [mem_minElements_iff]
            refine ⟨hmI, fun y hyI hylt ↦ ?_⟩
            have hyD : y ∈ D := hDlow hylt.le hmD
            have hyNotK : y ∉ K := fun hyK ↦ (Finset.disjoint_left.mp hvalid.2.1) hyK hyI
            exact hylt.not_ge (hmMin (Finset.mem_sdiff.mpr ⟨hyD, hyNotK⟩) hylt.le)
          let LD : Finset P := D ∩ minElements I
          have hLDne : LD.Nonempty := ⟨m, Finset.mem_inter.mpr ⟨hmD, hmMinI⟩⟩
          have hLDsub : LD ⊆ minElements I := Finset.inter_subset_right
          have hLDmem : LD ∈ ((minElements I).powerset.erase ∅).toList :=
            Finset.mem_toList.mpr (Finset.mem_erase.mpr
              ⟨Finset.nonempty_iff_ne_empty.mp hLDne, Finset.mem_powerset.mpr hLDsub⟩)
          refine ⟨⟨LD, hLDmem⟩, List.mem_attach _ _, ?_⟩
          have hdec : (nextAvailable I LD).card < I.card := card_nextAvailable_lt hLDne hLDsub
          have hval' := lem_ideal_step hvalid hLDsub
          rw [(ih (nextAvailable I LD).card (hn ▸ hdec) hval' rfl).1 D]
          exact ⟨hDlow, (ideal_branch_iff hvalid hDlow hKD hDKI hLDsub).mpr rfl⟩
    refine ⟨hmem_iff, ?_⟩
    rw [enumIdeals, List.nodup_cons]
    constructor
    · intro hKmem
      rw [List.mem_flatMap] at hKmem
      obtain ⟨⟨L, hL⟩, _, hKrec⟩ := hKmem
      have hLmem : L ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL
      have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hLmem).1
      have hLsub : L ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hLmem).2
      have hdec : (nextAvailable I L).card < I.card := card_nextAvailable_lt hLne hLsub
      have hval' := lem_ideal_step hvalid hLsub
      have hKLsubK : K ∪ L ⊆ K :=
        ((ih (nextAvailable I L).card (hn ▸ hdec) hval' rfl).1 K |>.mp hKrec).2.1
      obtain ⟨x, hxL⟩ := hLne
      have hxK : x ∈ K := hKLsubK (Finset.mem_union_right K hxL)
      have hxI : x ∈ I := minElements_subset I (hLsub hxL)
      exact (Finset.disjoint_left.mp hvalid.2.1) hxK hxI
    · rw [List.nodup_flatMap]
      constructor
      · rintro ⟨L, hL⟩ _
        have hLmem : L ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL
        have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hLmem).1
        have hLsub : L ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hLmem).2
        have hdec : (nextAvailable I L).card < I.card := card_nextAvailable_lt hLne hLsub
        exact (ih (nextAvailable I L).card (hn ▸ hdec) (lem_ideal_step hvalid hLsub) rfl).2
      · have hnodup_attach : (((minElements I).powerset.erase ∅).toList.attach).Nodup :=
          List.nodup_attach.mpr (Finset.nodup_toList _)
        refine hnodup_attach.imp_of_mem fun {a b} _ _ hne D hD₁ hD₂ ↦ ?_
        rcases a with ⟨L₁, hL₁⟩
        rcases b with ⟨L₂, hL₂⟩
        have hL₁mem : L₁ ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL₁
        have hL₂mem : L₂ ∈ (minElements I).powerset.erase ∅ := Finset.mem_toList.mp hL₂
        have hL₁ne : L₁.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hL₁mem).1
        have hL₂ne : L₂.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hL₂mem).1
        have hL₁sub : L₁ ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hL₁mem).2
        have hL₂sub : L₂ ⊆ minElements I := Finset.mem_powerset.mp (Finset.mem_erase.mp hL₂mem).2
        have hdec₁ := card_nextAvailable_lt hL₁ne hL₁sub
        have hdec₂ := card_nextAvailable_lt hL₂ne hL₂sub
        have hval₁ := lem_ideal_step hvalid hL₁sub
        have hval₂ := lem_ideal_step hvalid hL₂sub
        have h1 := (ih (nextAvailable I L₁).card (hn ▸ hdec₁) hval₁ rfl).1 D |>.mp hD₁
        have h2 := (ih (nextAvailable I L₂).card (hn ▸ hdec₂) hval₂ rfl).1 D |>.mp hD₂
        have hKD : K ⊆ D := Finset.subset_union_left.trans h1.2.1
        have hDKI : D ⊆ K ∪ I := h1.2.2.trans (Finset.union_subset
          (Finset.union_subset Finset.subset_union_left
            ((hL₁sub.trans (minElements_subset I)).trans Finset.subset_union_right))
          ((nextAvailable_subset I L₁).trans Finset.subset_union_right))
        have heq₁ : L₁ = D ∩ minElements I :=
          (ideal_branch_iff hvalid h1.1 hKD hDKI hL₁sub).mp h1.2
        have heq₂ : L₂ = D ∩ minElements I :=
          (ideal_branch_iff hvalid h2.1 hKD hDKI hL₂sub).mp h2.2
        exact hne (Subtype.ext (heq₁.trans heq₂.symm))

end PosetIdeals

/-- The initial state `(∅, Finset.univ)` satisfies `EnumValidState`. -/
theorem enumValidState_init {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] :
    EnumValidState (∅ : Finset P) Finset.univ := by
  refine ⟨by simp [IsLowerSet], Finset.disjoint_empty_left _, ?_⟩
  intro a b _ _
  simp

/-- **Lemma `lem:ideal`** (`main.tex:1430-1437`): every set `D` emitted by
`enumIdeals ∅ Finset.univ` is an order ideal (lower set) of `P`. -/
theorem lem_ideal {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    {D : Finset P} (hD : D ∈ enumIdeals (∅ : Finset P) Finset.univ) :
    IsLowerSet (D : Set P) :=
  ((enumIdeals_spec (P := P) enumValidState_init).1 D |>.mp hD).1

/-- `enumIdeals ∅ Finset.univ` lists every order ideal (lower set) of `P` exactly once. -/
theorem enumIdeals_univ_spec {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (· ≤ · : P → P → Prop)] :
    (∀ D : Finset P, D ∈ enumIdeals (∅ : Finset P) Finset.univ ↔ IsLowerSet (D : Set P)) ∧
      (enumIdeals (∅ : Finset P) Finset.univ).Nodup := by
  have h := enumIdeals_spec (P := P) enumValidState_init
  refine ⟨fun D ↦ ?_, h.2⟩
  rw [h.1 D]
  simp

/-! ### Birkhoff Bridge on Rings of Sets and Exact Enumeration of Constrained Min-Cuts -/

private theorem joinIdeal_mem_ring {γ : Type*} [DecidableEq γ]
    {R : RingOfSets γ} (hne : R.carrier.Nonempty) (D : Finset { X : R.Elem // SupIrred X }) :
    (R.botElem hne).val ∪ D.biUnion (fun x ↦ x.val.val) ∈ R.carrier := by
  induction D using Finset.induction_on with
  | empty =>
    simpa using (R.botElem hne).mem
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, ← Finset.union_assoc, Finset.union_comm (R.botElem hne).val,
      Finset.union_assoc]
    exact R.union_mem a.val.val a.val.mem _ ih

private theorem supIrred_le_union_biUnion {γ : Type*} [DecidableEq γ]
    {R : RingOfSets γ} (hne : R.carrier.Nonempty)
    {x : R.Elem} (hx : SupIrred x) (D : Finset { X : R.Elem // SupIrred X })
    (hle : x.val ⊆ (R.botElem hne).val ∪ D.biUnion (fun y ↦ y.val.val)) :
    ∃ y ∈ D, x ≤ y.val := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.union_empty] at hle
    have hmin : IsMin x := fun Z _ ↦
      (show x ≤ R.botElem hne from hle).trans (R.botElem_le hne Z)
    exact absurd hmin hx.1
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, ← Finset.union_assoc, Finset.union_comm (R.botElem hne).val,
      Finset.union_assoc] at hle
    let rest : R.Elem := ⟨(R.botElem hne).val ∪ s.biUnion (fun y ↦ y.val.val),
      joinIdeal_mem_ring hne s⟩
    have hle_join : x ≤ a.val ⊔ rest := hle
    have hinf_eq : (x ⊓ a.val) ⊔ (x ⊓ rest) = x := by
      rw [← inf_sup_left, inf_eq_left.mpr hle_join]
    rcases hx.2 hinf_eq with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1 ▸ inf_le_right⟩
    · obtain ⟨y, hys, hxy⟩ := ih (h2 ▸ inf_le_right)
      exact ⟨y, Finset.mem_insert_of_mem hys, hxy⟩

private theorem joinIdeal_eq_birkhoff_symm {γ : Type*} [DecidableEq γ]
    {R : RingOfSets γ} (hne : R.carrier.Nonempty)
    (D : Finset { X : R.Elem // SupIrred X })
    (hD : IsLowerSet (D : Set { X : R.Elem // SupIrred X })) :
    let _ : OrderBot R.Elem := R.orderBotElem hne
    (⟨(R.botElem hne).val ∪ D.biUnion (fun x ↦ x.val.val), joinIdeal_mem_ring hne D⟩ : R.Elem) =
      (birkhoffRepresentation R.Elem).symm ⟨(D : Set _), hD⟩ := by
  let _ : OrderBot R.Elem := R.orderBotElem hne
  let a : R.Elem := ⟨(R.botElem hne).val ∪ D.biUnion (fun x ↦ x.val.val), joinIdeal_mem_ring hne D⟩
  apply (birkhoffRepresentation R.Elem).injective
  rw [OrderIso.apply_symm_apply]
  ext x
  change x ∈ birkhoffRepresentation R.Elem a ↔ x ∈ D
  rw [mem_birkhoffRepresentation_iff]
  constructor
  · intro hle
    obtain ⟨y, hyD, hxy⟩ := supIrred_le_union_biUnion hne x.2 D hle
    exact hD hxy hyD
  · intro hxD
    have hsub : x.val.val ⊆ D.biUnion (fun y ↦ y.val.val) :=
      Finset.subset_biUnion_of_mem (fun y : { X : R.Elem // SupIrred X } ↦ y.val.val) hxD
    exact hsub.trans Finset.subset_union_right

/-- **Repaired Algorithm 4 (`alg:enumeration`, `main.tex:1368-1404`)**: enumerates all min-cuts
satisfying a regular predicate `B` (using max-flow `f` and advancement `advB`) by:
1. Computing the least satisfying min-cut `X_⊥` via strong-advancement LLP (returning `[]` when
   the constrained sublattice is empty);
2. Computing the poset `J := computeIrreducibles N f B advB` of strictly join-irreducible min-cuts
   via Algorithm 3;
3. Enumerating all order ideals `D` of `(J, ⊆)` via `enumIdeals ∅ Finset.univ` and mapping each
   ideal `D` to its join `X_⊥ ∪ ⋃_{c ∈ D} c`. -/
noncomputable def enumerateMinCuts {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (f : N.Flow)
    (B : Finset (NonTerm N) → Prop) (advB : Finset (NonTerm N) → Finset (NonTerm N)) :
    List (Finset (NonTerm N)) := by
  classical
  exact match (llpConstrainedMinCutStrong N f B advB).1 with
  | none => []
  | some Xbot =>
      let J := computeIrreducibles N f B advB
      (enumIdeals (P := { c : Finset (NonTerm N) // c ∈ J }) ∅ Finset.univ).map
        fun D ↦ Xbot ∪ D.biUnion Subtype.val

/-- **Theorem `thm:enum-correct` (duplicate-freeness and exactness)** (`main.tex:1439-1471`):
for any finite `(s, t)`-network `N` (`N.s ≠ N.t`), max-flow `f`, and regular predicate `B` with
progress advancement `advB`, `enumerateMinCuts N f B advB` lists every min-cut satisfying `B`
**exactly once** (`Nodup`, exact membership characterization, and exact output length). -/
theorem enumerateMinCuts_correct {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {B : Finset (NonTerm N) → Prop} {advB : Finset (NonTerm N) → Finset (NonTerm N)}
    (hreg : IsRegularFinset B) (hadvB : IsProgressAdv B advB) :
    (enumerateMinCuts N f B advB).Nodup ∧
      (∀ X : Finset (NonTerm N),
        X ∈ enumerateMinCuts N f B advB ↔ cutPred N N.IsMinCut X ∧ B X) := by
  classical
  have hbot_spec := llpConstrainedMinCutStrong_correct hst hf hadvB
  unfold enumerateMinCuts
  cases hbot : (llpConstrainedMinCutStrong N f B advB).1 with
  | none =>
    refine ⟨List.nodup_nil, fun X ↦ ?_⟩
    simp only [List.not_mem_nil, false_iff]
    intro hX
    exact (hbot_spec.2 hbot) ⟨X, hX⟩
  | some Xbot =>
    rcases hbot_spec.1 Xbot hbot with ⟨hbot_mc, hbot_B, hbot_least⟩
    have hne : ∃ X : Finset (NonTerm N), cutPred N N.IsMinCut X ∧ B X := ⟨Xbot, hbot_mc, hbot_B⟩
    let R := regularMinCutsRing N hst B hreg
    have hRne : R.carrier.Nonempty :=
      ⟨Xbot, (mem_regularMinCutsRing_iff N hst B hreg Xbot).mpr ⟨hbot_mc, hbot_B⟩⟩
    have hbot_eq : Xbot = (R.botElem hRne).val := by
      have hbot_mem : Xbot ∈ R.carrier :=
        (mem_regularMinCutsRing_iff N hst B hreg Xbot).mpr ⟨hbot_mc, hbot_B⟩
      have hbm := (mem_regularMinCutsRing_iff N hst B hreg (R.botElem hRne).val).mp
        (R.botElem hRne).mem
      exact Finset.Subset.antisymm (hbot_least _ hbm.1 hbm.2) (R.botElem_le hRne ⟨Xbot, hbot_mem⟩)
    let J := computeIrreducibles N f B advB
    let P₁ := { c : Finset (NonTerm N) // c ∈ J }
    let P₂ := { X : R.Elem // SupIrred X }
    have hJ_iff : ∀ c, c ∈ J ↔ ∃ (hc : c ∈ R.carrier), SupIrred (⟨c, hc⟩ : R.Elem) :=
      computeIrreducibles_eq_supIrred hst hf hreg hadvB hne
    let eP : P₁ ≃o P₂ :=
      { toFun := fun c ↦
          let h := (hJ_iff c.val).mp c.2
          ⟨⟨c.val, h.1⟩, h.2⟩
        invFun := fun x ↦ ⟨x.val.val, (hJ_iff x.val.val).mpr ⟨x.val.mem, x.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (RingOfSets.Elem.ext rfl)
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hmap_biUnion : ∀ D : Finset P₁,
        D.biUnion Subtype.val = (D.map eP.toEquiv.toEmbedding).biUnion (fun x ↦ x.val.val) := by
      intro D
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply,
        exists_exists_and_eq_and]
      rfl
    have hlow_map : ∀ D : Finset P₁,
        IsLowerSet (D : Set P₁) ↔
          IsLowerSet ((D.map eP.toEquiv.toEmbedding : Finset P₂) : Set P₂) := by
      intro D
      constructor
      · intro hD y z hzy hy
        obtain ⟨a, haD, rfl⟩ := Finset.mem_map.mp hy
        have hza : eP.symm z ≤ a := by
          rw [← eP.map_rel_iff]
          simpa using hzy
        have hmem : eP.symm z ∈ D := hD hza haD
        exact Finset.mem_map.mpr ⟨eP.symm z, hmem, by simp⟩
      · intro hD y z hzy hy
        have hy' : eP y ∈ D.map eP.toEquiv.toEmbedding :=
          Finset.mem_map.mpr ⟨y, hy, rfl⟩
        have hz' : eP z ∈ D.map eP.toEquiv.toEmbedding := hD (eP.monotone hzy) hy'
        obtain ⟨w, hwD, hweq⟩ := Finset.mem_map.mp hz'
        exact (eP.injective hweq) ▸ hwD
    have henum := enumIdeals_univ_spec (P := P₁)
    let _ : OrderBot R.Elem := R.orderBotElem hRne
    constructor
    · rw [List.nodup_map_iff_inj_on henum.2]
      intro D₁ hD₁ D₂ hD₂ heq
      have hD₁low : IsLowerSet (D₁ : Set P₁) := (henum.1 D₁).mp hD₁
      have hD₂low : IsLowerSet (D₂ : Set P₁) := (henum.1 D₂).mp hD₂
      let D₁' : Finset P₂ := D₁.map eP.toEquiv.toEmbedding
      let D₂' : Finset P₂ := D₂.map eP.toEquiv.toEmbedding
      have hD₁'low : IsLowerSet (D₁' : Set P₂) := (hlow_map D₁).mp hD₁low
      have hD₂'low : IsLowerSet (D₂' : Set P₂) := (hlow_map D₂).mp hD₂low
      have heq_elem :
          (⟨(R.botElem hRne).val ∪ D₁'.biUnion (fun x ↦ x.val.val),
            joinIdeal_mem_ring hRne D₁'⟩ : R.Elem) =
          ⟨(R.botElem hRne).val ∪ D₂'.biUnion (fun x ↦ x.val.val),
            joinIdeal_mem_ring hRne D₂'⟩ := by
        apply RingOfSets.Elem.ext
        dsimp only
        rw [← hbot_eq, ← hmap_biUnion D₁, ← hmap_biUnion D₂]
        exact heq
      rw [joinIdeal_eq_birkhoff_symm hRne D₁' hD₁'low,
        joinIdeal_eq_birkhoff_symm hRne D₂' hD₂'low] at heq_elem
      have hlower_eq := (birkhoffRepresentation R.Elem).symm.injective heq_elem
      have hD'_eq : D₁' = D₂' := by
        ext y
        have := congrArg (fun I : LowerSet P₂ ↦ y ∈ I) hlower_eq
        simpa using this
      ext c
      have hiff : eP c ∈ D₁' ↔ eP c ∈ D₂' := by rw [hD'_eq]
      simpa [D₁', D₂'] using hiff
    · intro X
      rw [List.mem_map]
      constructor
      · rintro ⟨D, hD, rfl⟩
        have hmemR : Xbot ∪ D.biUnion Subtype.val ∈ R.carrier := by
          rw [hbot_eq, hmap_biUnion D]
          exact joinIdeal_mem_ring hRne (D.map eP.toEquiv.toEmbedding)
        exact (mem_regularMinCutsRing_iff N hst B hreg _).mp hmemR
      · intro hX
        have hXmem : X ∈ R.carrier := (mem_regularMinCutsRing_iff N hst B hreg X).mpr hX
        let I : LowerSet P₂ := birkhoffRepresentation R.Elem ⟨X, hXmem⟩
        let D' : Finset P₂ := Finset.univ.filter fun y : P₂ ↦ y ∈ I
        have hD'low : IsLowerSet (D' : Set P₂) := by
          intro y z hzy hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, I.lower hzy (Finset.mem_filter.mp hy).2⟩
        let D : Finset P₁ := D'.map eP.symm.toEquiv.toEmbedding
        have hDmap : D.map eP.toEquiv.toEmbedding = D' := by
          ext y
          simp [D]
        have hDlow : IsLowerSet (D : Set P₁) := (hlow_map D).mpr (hDmap ▸ hD'low)
        refine ⟨D, (henum.1 D).mpr hDlow, ?_⟩
        have hIeq : (⟨(D' : Set P₂), hD'low⟩ : LowerSet P₂) = I := by
          ext y; simp [D']
        have hsymm := joinIdeal_eq_birkhoff_symm hRne D' hD'low
        dsimp only at hsymm
        rw [hIeq, OrderIso.symm_apply_apply] at hsymm
        have hval := congrArg RingOfSets.Elem.val hsymm
        rw [hbot_eq, hmap_biUnion D, hDmap]
        exact hval

/-- Duplicate-freeness of Algorithm 4 (`thm:enum-correct`, `main.tex:1439-1471`). -/
theorem enumerateMinCuts_nodup {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {B : Finset (NonTerm N) → Prop} {advB : Finset (NonTerm N) → Finset (NonTerm N)}
    (hreg : IsRegularFinset B) (hadvB : IsProgressAdv B advB) :
    (enumerateMinCuts N f B advB).Nodup :=
  (enumerateMinCuts_correct hst hf hreg hadvB).1

/-- Membership characterization of Algorithm 4 (`thm:enum-correct`, `main.tex:1439-1471`). -/
theorem mem_enumerateMinCuts_iff {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {B : Finset (NonTerm N) → Prop} {advB : Finset (NonTerm N) → Finset (NonTerm N)}
    (hreg : IsRegularFinset B) (hadvB : IsProgressAdv B advB) (X : Finset (NonTerm N)) :
    X ∈ enumerateMinCuts N f B advB ↔ cutPred N N.IsMinCut X ∧ B X :=
  (enumerateMinCuts_correct hst hf hreg hadvB).2 X

/-- Exact output length of Algorithm 4: equals the number of min-cuts satisfying `B`
(`main.tex:1439-1471, 1508`). -/
theorem length_enumerateMinCuts {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {B : Finset (NonTerm N) → Prop} {advB : Finset (NonTerm N) → Finset (NonTerm N)}
    (hreg : IsRegularFinset B) (hadvB : IsProgressAdv B advB) :
    (enumerateMinCuts N f B advB).length =
      Nat.card { X : Finset (NonTerm N) // cutPred N N.IsMinCut X ∧ B X } := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← List.toFinset_card_of_nodup (enumerateMinCuts_nodup hst hf hreg hadvB)]
  congr 1
  ext X
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_enumerateMinCuts_iff hst hf hreg hadvB X

/-! ### Algorithm 5: General Constraints via Poset Slicing (`alg:slicing`, `main.tex:1474-1508`) -/

/-- **Algorithm 5 (`alg:slicing`, `main.tex:1474-1494`)**: given a regular slice predicate `Breg`
(with advancement `advReg`) and an arbitrary predicate `B`, enumerates all min-cuts satisfying
`Breg` via Algorithm 4 and returns the first cut satisfying `B`, or `none` if none exists. -/
noncomputable def slicingMinCut {V : Type*} [Fintype V] [DecidableEq V]
    (N : Network V) (f : N.Flow)
    (Breg : Finset (NonTerm N) → Prop) (advReg : Finset (NonTerm N) → Finset (NonTerm N))
    (B : Finset (NonTerm N) → Prop) : Option (Finset (NonTerm N)) := by
  classical
  exact (enumerateMinCuts N f Breg advReg).find? fun X ↦ decide (B X)

/-- Completeness and soundness (`isSome` criterion) of Algorithm 5 (`main.tex:1474-1494`). -/
theorem slicingMinCut_isSome_iff {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {Breg : Finset (NonTerm N) → Prop} {advReg : Finset (NonTerm N) → Finset (NonTerm N)}
    (hreg : IsRegularFinset Breg) (hadvReg : IsProgressAdv Breg advReg)
    (B : Finset (NonTerm N) → Prop) :
    (slicingMinCut N f Breg advReg B).isSome ↔
      ∃ X : Finset (NonTerm N), cutPred N N.IsMinCut X ∧ Breg X ∧ B X := by
  classical
  unfold slicingMinCut
  rw [List.find?_isSome]
  simp only [decide_eq_true_eq, mem_enumerateMinCuts_iff hst hf hreg hadvReg, and_assoc]

/-- Exact specification of Algorithm 5 (`main.tex:1474-1494`): whenever `slicingMinCut` returns
`some X`, `X` is a min-cut satisfying both `Breg` and `B`. -/
theorem slicingMinCut_spec {V : Type*} [Fintype V] [DecidableEq V]
    {N : Network V} (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow)
    {Breg : Finset (NonTerm N) → Prop} {advReg : Finset (NonTerm N) → Finset (NonTerm N)}
    (hreg : IsRegularFinset Breg) (hadvReg : IsProgressAdv Breg advReg)
    {B : Finset (NonTerm N) → Prop} {X : Finset (NonTerm N)}
    (hres : slicingMinCut N f Breg advReg B = some X) :
    cutPred N N.IsMinCut X ∧ Breg X ∧ B X := by
  classical
  unfold slicingMinCut at hres
  have hmem := (mem_enumerateMinCuts_iff hst hf hreg hadvReg X).mp (List.mem_of_find?_eq_some hres)
  have hBdec := List.find?_some (p := fun Y ↦ decide (B Y)) hres
  exact ⟨hmem.1, hmem.2, of_decide_eq_true hBdec⟩

/-! ### Non-Degenerate Joint Witness on a 5-Vertex Network -/

/-- **Unconditional non-degenerate joint witness**: on `parallelPathsNet 3` (a 5-vertex terminal
network with `3` non-terminal vertices `1, 2, 3` and `2^3 = 8` min-cuts), the regular implicational
constraint `Breg := implicationalCut {u₁} u₂` (`u₁ ∈ S → u₂ ∈ S`, `2`-transition with strong
advancement) has `6` satisfying min-cuts (`X_⊥ = ∅`, `3` strictly join-irreducible cuts `{u₂}`,
`{u₃}`, `{u₁, u₂}`), and Algorithm 5 with the non-lattice-linear exact-cardinality constraint
`B(X) := X.card = 2` finds a valid constrained min-cut in `≤ 6` evaluations. -/
theorem section5_nondegenerate_witness :
    let N := parallelPathsNet 3
    let u₁ : NonTerm N := ⟨1, by decide, by decide⟩
    let u₂ : NonTerm N := ⟨2, by decide, by decide⟩
    let Breg : Finset (NonTerm N) → Prop := implicationalCut {u₁} u₂
    let advReg : Finset (NonTerm N) → Finset (NonTerm N) := implicationalCutAdv {u₁} u₂
    let B : Finset (NonTerm N) → Prop := fun X ↦ X.card = 2
    ∃ (f : N.Flow) (X : Finset (NonTerm N)),
      IsTerminalNetwork N ∧ N.s ≠ N.t ∧ f.IsMaxFlow ∧
        IsRegularFinset Breg ∧ IsStrongAdv Breg advReg ∧ IsKTransition Breg 2 ∧
        (llpConstrainedMinCutStrong N f Breg advReg).2 ≤ 3 ∧
        (enumerateMinCuts N f Breg advReg).Nodup ∧
        (enumerateMinCuts N f Breg advReg).length = 6 ∧
        (computeIrreducibles N f Breg advReg).card = 3 ∧
        slicingMinCut N f Breg advReg B = some X ∧
        cutPred N N.IsMinCut X ∧ Breg X ∧ B X := by
  let N := parallelPathsNet 3
  let u₁ : NonTerm N := ⟨1, by decide, by decide⟩
  let u₂ : NonTerm N := ⟨2, by decide, by decide⟩
  let u₃ : NonTerm N := ⟨3, by decide, by decide⟩
  let Breg : Finset (NonTerm N) → Prop := implicationalCut {u₁} u₂
  let advReg : Finset (NonTerm N) → Finset (NonTerm N) := implicationalCutAdv {u₁} u₂
  let B : Finset (NonTerm N) → Prop := fun X ↦ X.card = 2
  have hterm : IsTerminalNetwork N :=
    ⟨fun u ↦ by fin_cases u <;> decide, fun v ↦ by fin_cases v <;> decide⟩
  have hst : N.s ≠ N.t := parallelPathsNet_s_ne_t 3
  obtain ⟨f, hf, _⟩ := fig3_unique_maxFlow 3
  have hreg : IsRegularFinset Breg := isRegularFinset_implicationalCut_singleton u₁ u₂
  have hadv : IsStrongAdv Breg advReg := isStrongAdv_implicationalCutAdv {u₁} u₂
  have hk2 : IsKTransition Breg 2 := isKTransition_two_implicationalCut {u₁} u₂
  have hrounds : (llpConstrainedMinCutStrong N f Breg advReg).2 ≤ 3 :=
    thm_k_trans_strong_advancement hst hf hadv hk2
  have hall_mc : ∀ X : Finset (NonTerm N), cutPred N N.IsMinCut X := fun X ↦
    ⟨isCut_cutOfNonTerm N hst X, fun T hT ↦ by
      rw [parallelPathsNet_cutCapacity 3 (isCut_cutOfNonTerm N hst X),
        parallelPathsNet_cutCapacity 3 hT]⟩
  have hBreg_iff : ∀ X : Finset (NonTerm N), Breg X ↔ (u₁ ∈ X → u₂ ∈ X) := by
    intro X
    change implicationalCut {u₁} u₂ X ↔ _
    rw [implicationalCut_iff, Finset.singleton_subset_iff]
  have hlen : (enumerateMinCuts N f Breg advReg).length = 6 := by
    rw [length_enumerateMinCuts hst hf hreg hadv.toIsProgressAdv]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun X : Finset (NonTerm N) ↦
        cutPred N N.IsMinCut X ∧ Breg X) =
        Finset.univ.filter fun X : Finset (NonTerm N) ↦ u₁ ∈ X → u₂ ∈ X := by
      ext X
      simp [hall_mc X, hBreg_iff X]
    rw [heq]
    decide
  have hne : ∃ X : Finset (NonTerm N), cutPred N N.IsMinCut X ∧ Breg X :=
    ⟨∅, hall_mc ∅, (hBreg_iff ∅).mpr (by simp)⟩
  have hirr_card : (computeIrreducibles N f Breg advReg).card = 3 := by
    have hset : computeIrreducibles N f Breg advReg = {{u₂}, {u₃}, {u₁, u₂}} := by
      ext X
      rw [computeIrreducibles_eq_supIrred hst hf hreg hadv.toIsProgressAdv hne X]
      let R := regularMinCutsRing N hst Breg hreg
      have h0mem : (∅ : Finset (NonTerm N)) ∈ R.carrier :=
        (mem_regularMinCutsRing_iff N hst Breg hreg ∅).mpr
          ⟨hall_mc ∅, (hBreg_iff ∅).mpr (by simp)⟩
      have hRne : R.carrier.Nonempty := ⟨∅, h0mem⟩
      have hRbot : (R.botElem hRne).val = ∅ :=
        Finset.subset_empty.mp (R.botElem_le hRne ⟨∅, h0mem⟩)
      have hRmem : ∀ Z : Finset (NonTerm N), Z ∈ R.carrier ↔ (u₁ ∈ Z → u₂ ∈ Z) := by
        intro Z
        rw [mem_regularMinCutsRing_iff]
        simp [hall_mc Z, hBreg_iff Z]
      constructor
      · rintro ⟨hXmem, hsup⟩
        obtain ⟨u, huDiff, huleast⟩ :=
          (isSupIrred_ringOfSets_iff_least_containing hRne ⟨X, hXmem⟩).mp hsup
        rw [hRbot, Finset.sdiff_empty] at huDiff
        have hu_cases : u = u₁ ∨ u = u₂ ∨ u = u₃ := by
          rcases u with ⟨val, h1, h2⟩
          fin_cases val
          · exact absurd rfl h1
          · exact Or.inl (Subtype.ext rfl)
          · exact Or.inr (Or.inl (Subtype.ext rfl))
          · exact Or.inr (Or.inr (Subtype.ext rfl))
          · exact absurd rfl h2
        rcases hu_cases with rfl | rfl | rfl
        · have hsub1 : X ⊆ {u₁, u₂} :=
            huleast {u₁, u₂} ((hRmem _).mpr (by simp)) (by simp)
          have hu2X : u₂ ∈ X := (hRmem X).mp hXmem huDiff
          have hsub2 : {u₁, u₂} ⊆ X := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hXeq : X = {u₁, u₂} := Finset.Subset.antisymm hsub1 hsub2
          simp [hXeq]
        · have hsub1 : X ⊆ {u₂} := huleast {u₂} ((hRmem _).mpr (by simp)) (by simp)
          have hXeq : X = {u₂} :=
            Finset.Subset.antisymm hsub1 (Finset.singleton_subset_iff.mpr huDiff)
          simp [hXeq]
        · have hsub1 : X ⊆ {u₃} := huleast {u₃} ((hRmem _).mpr (by decide)) (by simp)
          have hXeq : X = {u₃} :=
            Finset.Subset.antisymm hsub1 (Finset.singleton_subset_iff.mpr huDiff)
          simp [hXeq]
      · intro hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        · have hmem : ({u₂} : Finset (NonTerm N)) ∈ R.carrier := (hRmem _).mpr (by simp)
          refine ⟨hmem, (isSupIrred_ringOfSets_iff_least_containing hRne ⟨_, hmem⟩).mpr ?_⟩
          exact ⟨u₂, by simp [hRbot], fun Z _ huZ ↦ Finset.singleton_subset_iff.mpr huZ⟩
        · have hmem : ({u₃} : Finset (NonTerm N)) ∈ R.carrier := (hRmem _).mpr (by decide)
          refine ⟨hmem, (isSupIrred_ringOfSets_iff_least_containing hRne ⟨_, hmem⟩).mpr ?_⟩
          exact ⟨u₃, by simp [hRbot], fun Z _ huZ ↦ Finset.singleton_subset_iff.mpr huZ⟩
        · have hmem : ({u₁, u₂} : Finset (NonTerm N)) ∈ R.carrier := (hRmem _).mpr (by simp)
          refine ⟨hmem, (isSupIrred_ringOfSets_iff_least_containing hRne ⟨_, hmem⟩).mpr ?_⟩
          refine ⟨u₁, by simp [hRbot], fun Z hZ huZ ↦ ?_⟩
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact huZ
          · exact (hRmem Z).mp hZ huZ
    rw [hset]
    decide
  have hsome : (slicingMinCut N f Breg advReg B).isSome := by
    rw [slicingMinCut_isSome_iff hst hf hreg hadv.toIsProgressAdv B]
    exact ⟨{u₁, u₂}, hall_mc _, (hBreg_iff _).mpr (by simp), by decide⟩
  obtain ⟨X, hXres⟩ := Option.isSome_iff_exists.mp hsome
  have hXspec := slicingMinCut_spec hst hf hreg hadv.toIsProgressAdv hXres
  exact ⟨f, X, hterm, hst, hf, hreg, hadv, hk2, hrounds,
    enumerateMinCuts_nodup hst hf hreg hadv.toIsProgressAdv, hlen, hirr_card, hXres,
    hXspec.1, hXspec.2.1, hXspec.2.2⟩

end Papers.arxiv_2512_18141
