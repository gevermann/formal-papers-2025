module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Closure of Distributed Automata under Intersection

This module formalizes Lemma `lem:intersection` (`main.tex:266-270`) of Principato, Esparza,
and Czerner (`arXiv:2504.07339`): for every class
`xywz ∈ {d, D}{a, A}{$, s, S}{f, F}`, distributed automata are closed under intersection,
even when the second automaton is only an `L(A₁)`-distributed automaton.

## Main definitions

* `projNbhdCount`: projects a truncated neighbourhood count along a partial state map.
* `prodStableMachine`: product machine for stable-consensus acceptance (`A`).
* `prodHaltMachine`: halting-preserving product machine with propagating rejection for (`a`).
* `intersectAutomaton`: constructs the `xywz`-distributed automaton recognizing `L(A₁) ∩ L(A₂)`.

## Main results

* `projNbhdCount_eq_nbhdCount`: neighbourhood-count projection identity for capped fiber sums.
* `lem_intersection`: Lemma `lem:intersection` for `A₁` full and `A₂` an `L(A₁)`-automaton.
* `lem_intersection_full`: corollary when both `A₁` and `A₂` are full `xywz`-automata.
-/

public section

namespace Papers.arxiv_2504_07339

universe u v w₁ w₂

/-! ### Neighbourhood Count Projection -/

/-- Auxiliary arithmetic identity: summing counts capped at `β'` and then capping at `β ≤ β'`
equals capping the raw sum at `β`. -/
theorem min_sum_min_eq_min_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) {β β' : ℕ}
    (hβ : β ≤ β') :
    min (∑ i ∈ s, min (a i) β') β = min (∑ i ∈ s, a i) β := by
  apply le_antisymm
  · apply min_le_min_right
    exact Finset.sum_le_sum fun i _ ↦ Nat.min_le_left _ _
  · by_cases hex : ∃ i ∈ s, β' ≤ a i
    · rcases hex with ⟨i, hi, hia⟩
      have hle : β ≤ ∑ j ∈ s, min (a j) β' := by
        calc β ≤ β' := hβ
          _ = min (a i) β' := (Nat.min_eq_right hia).symm
          _ ≤ ∑ j ∈ s, min (a j) β' :=
            Finset.single_le_sum (f := fun j ↦ min (a j) β') (fun _ _ ↦ Nat.zero_le _) hi
      rw [Nat.min_eq_right hle]
      exact Nat.min_le_right _ _
    · push Not at hex
      have hsum : ∑ i ∈ s, min (a i) β' = ∑ i ∈ s, a i :=
        Finset.sum_congr rfl fun i hi ↦ Nat.min_eq_left (Nat.le_of_lt (hex i hi))
      rw [hsum]

/-- Project a neighbourhood count `N : Q' → Fin (β' + 1)` along a partial map `f : Q' → Option Q`
with target counting bound `β`. -/
noncomputable def projNbhdCount {Q' : Type w₁} {Q : Type w₂} (hfin : Finite Q')
    (f : Q' → Option Q) (β β' : ℕ) (N : Q' → Fin (β' + 1)) (q : Q) : Fin (β + 1) :=
  let _ : Fintype Q' := Fintype.ofFinite Q'
  let _ : DecidableEq Q := Classical.decEq Q
  ⟨min (∑ q' ∈ Finset.univ.filter (fun q' ↦ f q' = some q), (N q').val) β,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Numeric value of `projNbhdCount` using any `Fintype` and `DecidableEq` instances. -/
theorem projNbhdCount_val {Q' : Type w₁} {Q : Type w₂} [Fintype Q'] [DecidableEq Q]
    (hfin : Finite Q') (f : Q' → Option Q) (β β' : ℕ) (N : Q' → Fin (β' + 1)) (q : Q) :
    (projNbhdCount hfin f β β' N q).val =
      min (∑ q' ∈ Finset.univ.filter (fun q' ↦ f q' = some q), (N q').val) β := by
  dsimp only [projNbhdCount]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext q'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- If every neighbour `w` of `v` projects via `f (C' w) = some (C w)`, then `projNbhdCount`
recovers `nbhdCount M G C v` exactly whenever `M.beta ≤ M'.beta`. -/
theorem projNbhdCount_eq_nbhdCount {Λ : Type v} {Q' : Type w₁} {Q : Type w₂}
    (M' : DistributedMachine Λ Q') (M : DistributedMachine Λ Q)
    (hβ : M.beta ≤ M'.beta) (f : Q' → Option Q)
    (G : LabelledGraph.{u, v} Λ) (C' : G.V → Q') (C : G.V → Q) (v : G.V)
    (hproj : ∀ w, G.graph.Adj v w → f (C' w) = some (C w)) :
    projNbhdCount M'.finiteQ f M.beta M'.beta (nbhdCount M' G C' v) = nbhdCount M G C v := by
  classical
  have : Finite G.V := G.finiteV
  have : Finite Q' := M'.finiteQ
  let _ : Fintype G.V := Fintype.ofFinite G.V
  let _ : Fintype Q' := Fintype.ofFinite Q'
  funext q
  apply Fin.ext
  dsimp only [projNbhdCount]
  have hterm : ∀ q' : Q',
      (nbhdCount M' G C' v q').val =
        min (Finset.univ.filter fun w : G.V ↦ G.graph.Adj v w ∧ C' w = q').card M'.beta :=
    fun q' ↦ nbhdCount_val_eq_finset_card M' G C' v q'
  simp_rw [hterm]
  rw [min_sum_min_eq_min_sum _ _ hβ, nbhdCount_val_eq_finset_card]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q', hfq', hadj, rfl⟩
      have hcw := hproj w hadj
      rw [hfq'] at hcw
      exact ⟨hadj, Option.some.inj hcw.symm⟩
    · rintro ⟨hadj, hcw⟩
      refine ⟨C' w, ?_, hadj, rfl⟩
      rw [hproj w hadj, hcw]
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact hne (hw₁.2.symm.trans hw₂.2)

/-! ### Stable-Consensus Product Construction (`y = A`) -/

/-- Parallel product of two distributed machines for stable consensus (`main.tex:276-279`). -/
noncomputable def prodStableMachine {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) :
    DistributedMachine Λ (Q₁ × Q₂) where
  beta := max M₁.beta M₂.beta
  beta_pos := lt_of_lt_of_le M₁.beta_pos (le_max_left _ _)
  finiteQ := by
    have := M₁.finiteQ
    have := M₂.finiteQ
    infer_instance
  init l := (M₁.init l, M₂.init l)
  delta q N :=
    have hfin : Finite (Q₁ × Q₂) := by
      have := M₁.finiteQ
      have := M₂.finiteQ
      infer_instance
    let N₁ := projNbhdCount hfin (fun p : Q₁ × Q₂ ↦ some p.1) M₁.beta (max M₁.beta M₂.beta) N
    let N₂ := projNbhdCount hfin (fun p : Q₁ × Q₂ ↦ some p.2) M₂.beta (max M₁.beta M₂.beta) N
    (M₁.delta q.1 N₁, M₂.delta q.2 N₂)
  accept := { p | p.1 ∈ M₁.accept ∧ p.2 ∈ M₂.accept }
  reject := { p | p.1 ∈ M₁.reject ∨ p.2 ∈ M₂.reject }
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    rintro ⟨q₁, q₂⟩ ⟨ha₁, ha₂⟩ (hr₁ | hr₂)
    · exact Set.disjoint_left.mp M₁.disjoint_accept_reject ha₁ hr₁
    · exact Set.disjoint_left.mp M₂.disjoint_accept_reject ha₂ hr₂

/-- Counting bound of `prodStableMachine`. -/
theorem prodStableMachine_beta {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) :
    (prodStableMachine M₁ M₂).beta = max M₁.beta M₂.beta := by rfl

/-- Initial state of `prodStableMachine`. -/
theorem prodStableMachine_init {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) (l : Λ) :
    (prodStableMachine M₁ M₂).init l = (M₁.init l, M₂.init l) := by rfl

/-- Transition function of `prodStableMachine`. -/
theorem prodStableMachine_delta {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) (q : Q₁ × Q₂)
    (N : Q₁ × Q₂ → Fin ((prodStableMachine M₁ M₂).beta + 1)) :
    (prodStableMachine M₁ M₂).delta q N =
      (M₁.delta q.1 (projNbhdCount (prodStableMachine M₁ M₂).finiteQ
          (fun p : Q₁ × Q₂ ↦ some p.1) M₁.beta (prodStableMachine M₁ M₂).beta N),
       M₂.delta q.2 (projNbhdCount (prodStableMachine M₁ M₂).finiteQ
          (fun p : Q₁ × Q₂ ↦ some p.2) M₂.beta (prodStableMachine M₁ M₂).beta N)) := by rfl

/-- Accepting states of `prodStableMachine`. -/
theorem prodStableMachine_mem_accept_iff {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) (p : Q₁ × Q₂) :
    p ∈ (prodStableMachine M₁ M₂).accept ↔ p.1 ∈ M₁.accept ∧ p.2 ∈ M₂.accept := by rfl

/-- Rejecting states of `prodStableMachine`. -/
theorem prodStableMachine_mem_reject_iff {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) (p : Q₁ × Q₂) :
    p ∈ (prodStableMachine M₁ M₂).reject ↔ p.1 ∈ M₁.reject ∨ p.2 ∈ M₂.reject := by rfl

theorem prodStableMachine_inducedRun {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) (i : ℕ) (v : G.V) :
    inducedRun (prodStableMachine M₁ M₂) G σ i v =
      (inducedRun M₁ G σ i v, inducedRun M₂ G σ i v) := by
  induction i generalizing v with
  | zero =>
    simp only [inducedRun_zero, prodStableMachine]
  | succ i ih =>
    rw [inducedRun_succ, inducedRun_succ, inducedRun_succ]
    by_cases hv : v ∈ σ i
    · rw [stepConfig_of_mem _ G hv, stepConfig_of_mem _ G hv, stepConfig_of_mem _ G hv, ih v]
      dsimp only [prodStableMachine]
      have h₁ : projNbhdCount (prodStableMachine M₁ M₂).finiteQ
          (fun p : Q₁ × Q₂ ↦ some p.1) M₁.beta (max M₁.beta M₂.beta)
          (nbhdCount (prodStableMachine M₁ M₂) G
            (inducedRun (prodStableMachine M₁ M₂) G σ i) v) =
          nbhdCount M₁ G (inducedRun M₁ G σ i) v :=
        projNbhdCount_eq_nbhdCount (prodStableMachine M₁ M₂) M₁ (le_max_left _ _)
          (fun p ↦ some p.1) G _ _ v (fun w _ ↦ by rw [ih w])
      have h₂ : projNbhdCount (prodStableMachine M₁ M₂).finiteQ
          (fun p : Q₁ × Q₂ ↦ some p.2) M₂.beta (max M₁.beta M₂.beta)
          (nbhdCount (prodStableMachine M₁ M₂) G
            (inducedRun (prodStableMachine M₁ M₂) G σ i) v) =
          nbhdCount M₂ G (inducedRun M₂ G σ i) v :=
        projNbhdCount_eq_nbhdCount (prodStableMachine M₁ M₂) M₂ (le_max_right _ _)
          (fun p ↦ some p.2) G _ _ v (fun w _ ↦ by rw [ih w])
      exact Prod.ext (congrArg (M₁.delta _) h₁) (congrArg (M₂.delta _) h₂)
    · rw [stepConfig_of_not_mem _ G hv, stepConfig_of_not_mem _ G hv,
        stepConfig_of_not_mem _ G hv, ih v]

/-! ### Halting-Preserving Product Construction (`y = a`) -/

/-- Halting-preserving product machine for `y = a`: `none` is a dedicated absorbing and
propagating rejecting state, while `some (q₁, q₂)` simulates `M₁` and `M₂` in parallel. -/
noncomputable def prodHaltMachine {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) :
    DistributedMachine Λ (Option (Q₁ × Q₂)) where
  beta := max M₁.beta M₂.beta
  beta_pos := lt_of_lt_of_le M₁.beta_pos (le_max_left _ _)
  finiteQ := by
    have := M₁.finiteQ
    have := M₂.finiteQ
    infer_instance
  init l := some (M₁.init l, M₂.init l)
  delta q N :=
    have hfin : Finite (Option (Q₁ × Q₂)) := by
      have := M₁.finiteQ
      have := M₂.finiteQ
      infer_instance
    match q with
    | none => none
    | some (q₁, q₂) =>
      let _ := Classical.propDecidable (q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept)
      let _ := Classical.propDecidable (q₁ ∈ M₁.reject ∨ q₂ ∈ M₂.reject ∨ 0 < (N none).val)
      if q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept then
        some (q₁, q₂)
      else if q₁ ∈ M₁.reject ∨ q₂ ∈ M₂.reject ∨ 0 < (N none).val then
        none
      else
        let N₁ := projNbhdCount hfin (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.fst)
          M₁.beta (max M₁.beta M₂.beta) N
        let N₂ := projNbhdCount hfin (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.snd)
          M₂.beta (max M₁.beta M₂.beta) N
        some (M₁.delta q₁ N₁, M₂.delta q₂ N₂)
  accept := { s | ∃ q₁ q₂, s = some (q₁, q₂) ∧ q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept }
  reject := {none}
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    rintro s ⟨q₁, q₂, rfl, _, _⟩ hr
    cases hr

/-- Counting bound of `prodHaltMachine`. -/
theorem prodHaltMachine_beta {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) :
    (prodHaltMachine M₁ M₂).beta = max M₁.beta M₂.beta := by rfl

/-- Initial state of `prodHaltMachine`. -/
theorem prodHaltMachine_init {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) (l : Λ) :
    (prodHaltMachine M₁ M₂).init l = some (M₁.init l, M₂.init l) := by rfl

/-- Accepting states of `prodHaltMachine`. -/
theorem prodHaltMachine_mem_accept_iff {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) (s : Option (Q₁ × Q₂)) :
    s ∈ (prodHaltMachine M₁ M₂).accept ↔
      ∃ q₁ q₂, s = some (q₁, q₂) ∧ q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept := by rfl

/-- Rejecting states of `prodHaltMachine`. -/
theorem prodHaltMachine_mem_reject_iff {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) (s : Option (Q₁ × Q₂)) :
    s ∈ (prodHaltMachine M₁ M₂).reject ↔ s = none := by rfl

/-- Transition of `prodHaltMachine` on the propagating error state `none`. -/
theorem prodHaltMachine_delta_none {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂)
    (N : Option (Q₁ × Q₂) → Fin ((prodHaltMachine M₁ M₂).beta + 1)) :
    (prodHaltMachine M₁ M₂).delta none N = none := by rfl

/-- Transition of `prodHaltMachine` when both components are accepting. -/
theorem prodHaltMachine_delta_some_acc {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂)
    {q₁ : Q₁} {q₂ : Q₂} (hacc : q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept)
    (N : Option (Q₁ × Q₂) → Fin ((prodHaltMachine M₁ M₂).beta + 1)) :
    (prodHaltMachine M₁ M₂).delta (some (q₁, q₂)) N = some (q₁, q₂) := by
  classical
  simp [prodHaltMachine, hacc]

/-- Transition of `prodHaltMachine` when rejecting or observing a `none` neighbour. -/
theorem prodHaltMachine_delta_some_rej {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂)
    {q₁ : Q₁} {q₂ : Q₂} (hna : ¬ (q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept))
    (N : Option (Q₁ × Q₂) → Fin ((prodHaltMachine M₁ M₂).beta + 1))
    (hrej : q₁ ∈ M₁.reject ∨ q₂ ∈ M₂.reject ∨ 0 < (N none).val) :
    (prodHaltMachine M₁ M₂).delta (some (q₁, q₂)) N = none := by
  classical
  simp only [prodHaltMachine, hna, ↓reduceIte, hrej]

/-- Transition of `prodHaltMachine` on an active non-accepting, non-rejecting pair. -/
theorem prodHaltMachine_delta_some_step {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂)
    {q₁ : Q₁} {q₂ : Q₂} (hna : ¬ (q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept))
    (N : Option (Q₁ × Q₂) → Fin ((prodHaltMachine M₁ M₂).beta + 1))
    (hnotr : ¬ (q₁ ∈ M₁.reject ∨ q₂ ∈ M₂.reject ∨ 0 < (N none).val)) :
    (prodHaltMachine M₁ M₂).delta (some (q₁, q₂)) N =
      some (M₁.delta q₁ (projNbhdCount (prodHaltMachine M₁ M₂).finiteQ
          (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.fst) M₁.beta (prodHaltMachine M₁ M₂).beta N),
        M₂.delta q₂ (projNbhdCount (prodHaltMachine M₁ M₂).finiteQ
          (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.snd) M₂.beta (prodHaltMachine M₁ M₂).beta N)) := by
  classical
  simp only [prodHaltMachine, hna, ↓reduceIte, hnotr]

theorem prodHaltMachine_matchesHalt {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂) :
    MachineMatchesAcc (prodHaltMachine M₁ M₂) .halt := by
  rw [machineMatchesAcc_halt_iff]
  rintro s (⟨q₁, q₂, rfl, ha₁, ha₂⟩ | rfl) N
  · exact prodHaltMachine_delta_some_acc M₁ M₂ ⟨ha₁, ha₂⟩ N
  · exact prodHaltMachine_delta_none M₁ M₂ N

/-- Dual uncorrupted-projection invariant: whenever the halting product is not in the
propagating error state `none`, its two coordinates agree with the exact runs of `M₁` and `M₂`
under the same schedule `σ`. -/
theorem prodHaltMachine_proj_invariant {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    {M₁ : DistributedMachine Λ Q₁} {M₂ : DistributedMachine Λ Q₂}
    (h₁ : MachineMatchesAcc M₁ .halt) (h₂ : MachineMatchesAcc M₂ .halt)
    (G : LabelledGraph.{u, v} Λ) (σ : ℕ → Set G.V) :
    ∀ (i : ℕ) (v : G.V) (q₁ : Q₁) (q₂ : Q₂),
      inducedRun (prodHaltMachine M₁ M₂) G σ i v = some (q₁, q₂) →
      q₁ = inducedRun M₁ G σ i v ∧ q₂ = inducedRun M₂ G σ i v := by
  rw [machineMatchesAcc_halt_iff] at h₁ h₂
  intro i
  induction i with
  | zero =>
    intro v q₁ q₂ heq
    simp only [inducedRun_zero, prodHaltMachine, Option.some.injEq, Prod.mk.injEq] at heq
    rw [inducedRun_zero, inducedRun_zero]
    exact ⟨heq.1.symm, heq.2.symm⟩
  | succ i ih =>
    intro v q₁' q₂' heq
    rw [inducedRun_succ] at heq
    rw [inducedRun_succ, inducedRun_succ]
    by_cases hv : v ∈ σ i
    · rw [stepConfig_of_mem _ G hv] at heq
      rw [stepConfig_of_mem _ G hv, stepConfig_of_mem _ G hv]
      cases hprev : inducedRun (prodHaltMachine M₁ M₂) G σ i v with
      | none =>
        rw [hprev, prodHaltMachine_delta_none] at heq
        cases heq
      | some p =>
        rcases p with ⟨q₁, q₂⟩
        obtain ⟨hq₁, hq₂⟩ := ih v q₁ q₂ hprev
        rw [hprev] at heq
        by_cases hacc : q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept
        · rw [prodHaltMachine_delta_some_acc M₁ M₂ hacc] at heq
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [← hq₁, ← hq₂, h₁ q₁ (Or.inl hacc.1), h₂ q₂ (Or.inl hacc.2)]
          exact ⟨rfl, rfl⟩
        · by_cases hrej : q₁ ∈ M₁.reject ∨ q₂ ∈ M₂.reject ∨
              0 < (nbhdCount (prodHaltMachine M₁ M₂) G
                (inducedRun (prodHaltMachine M₁ M₂) G σ i) v none).val
          · rw [prodHaltMachine_delta_some_rej M₁ M₂ hacc _ hrej] at heq
            cases heq
          · rw [prodHaltMachine_delta_some_step M₁ M₂ hacc _ hrej] at heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            push Not at hrej
            have hno_none : ∀ w, G.graph.Adj v w →
                inducedRun (prodHaltMachine M₁ M₂) G σ i w ≠ none := by
              have hzero : (nbhdCount (prodHaltMachine M₁ M₂) G
                  (inducedRun (prodHaltMachine M₁ M₂) G σ i) v none).val = 0 := by omega
              exact (nbhdCount_eq_zero_iff _ G _ v none).mp hzero
            have hproj₁ : projNbhdCount (prodHaltMachine M₁ M₂).finiteQ
                (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.fst) M₁.beta (prodHaltMachine M₁ M₂).beta
                (nbhdCount (prodHaltMachine M₁ M₂) G
                  (inducedRun (prodHaltMachine M₁ M₂) G σ i) v) =
                nbhdCount M₁ G (inducedRun M₁ G σ i) v := by
              refine projNbhdCount_eq_nbhdCount (prodHaltMachine M₁ M₂) M₁ (le_max_left _ _)
                (fun s ↦ s.map Prod.fst) G _ _ v fun w hadj ↦ ?_
              cases hw : inducedRun (prodHaltMachine M₁ M₂) G σ i w with
              | none => exact (hno_none w hadj hw).elim
              | some pw =>
                rcases pw with ⟨p₁, p₂⟩
                simp only [Option.map_some, (ih w p₁ p₂ hw).1]
            have hproj₂ : projNbhdCount (prodHaltMachine M₁ M₂).finiteQ
                (fun s : Option (Q₁ × Q₂) ↦ s.map Prod.snd) M₂.beta (prodHaltMachine M₁ M₂).beta
                (nbhdCount (prodHaltMachine M₁ M₂) G
                  (inducedRun (prodHaltMachine M₁ M₂) G σ i) v) =
                nbhdCount M₂ G (inducedRun M₂ G σ i) v := by
              refine projNbhdCount_eq_nbhdCount (prodHaltMachine M₁ M₂) M₂ (le_max_right _ _)
                (fun s ↦ s.map Prod.snd) G _ _ v fun w hadj ↦ ?_
              cases hw : inducedRun (prodHaltMachine M₁ M₂) G σ i w with
              | none => exact (hno_none w hadj hw).elim
              | some pw =>
                rcases pw with ⟨p₁, p₂⟩
                simp only [Option.map_some, (ih w p₁ p₂ hw).2]
            rw [← heq.1, ← heq.2, ← hq₁, ← hq₂, hproj₁, hproj₂]
            exact ⟨rfl, rfl⟩
    · rw [stepConfig_of_not_mem _ G hv] at heq
      rw [stepConfig_of_not_mem _ G hv, stepConfig_of_not_mem _ G hv]
      exact ih v q₁' q₂' heq

/-- If `none` occurs at any node and no node ever enters `accept`, then `none` propagates to the
entire connected graph under any schedule. -/
private theorem prodHaltMachine_reject_of_none {Λ : Type v} {Q₁ : Type w₁} {Q₂ : Type w₂}
    (M₁ : DistributedMachine Λ Q₁) (M₂ : DistributedMachine Λ Q₂)
    (G : LabelledGraph.{u, v} Λ) {σ : ℕ → Set G.V} (hsched : IsSchedule G σ)
    (hno_acc : ∀ i v, inducedRun (prodHaltMachine M₁ M₂) G σ i v ∉
      (prodHaltMachine M₁ M₂).accept)
    {i₀ : ℕ} {v₀ : G.V} (hnone : inducedRun (prodHaltMachine M₁ M₂) G σ i₀ v₀ = none) :
    IsRejectingRun (prodHaltMachine M₁ M₂) (inducedRun (prodHaltMachine M₁ M₂) G σ) := by
  classical
  have hhalt := prodHaltMachine_matchesHalt M₁ M₂
  rw [isSchedule_iff] at hsched
  have hwalk : ∀ {u w : G.V} (_p : G.graph.Walk u w),
      (∃ t, ∀ j ≥ t, inducedRun (prodHaltMachine M₁ M₂) G σ j w = none) →
      ∃ t, ∀ j ≥ t, inducedRun (prodHaltMachine M₁ M₂) G σ j u = none := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons a b c hadj _ ih =>
      intro hc
      obtain ⟨tb, htb⟩ := ih hc
      obtain ⟨j, hjb, hsel⟩ := hsched a tb
      have hba : inducedRun (prodHaltMachine M₁ M₂) G σ j b = none := htb j hjb
      have ha_next : inducedRun (prodHaltMachine M₁ M₂) G σ (j + 1) a = none := by
        rw [inducedRun_succ, stepConfig_of_mem _ G hsel]
        cases ha : inducedRun (prodHaltMachine M₁ M₂) G σ j a with
        | none => exact prodHaltMachine_delta_none M₁ M₂ _
        | some pa =>
          rcases pa with ⟨q₁, q₂⟩
          have hna : ¬ (q₁ ∈ M₁.accept ∧ q₂ ∈ M₂.accept) := by
            rintro ⟨h1, h2⟩
            exact hno_acc j a ⟨q₁, q₂, ha, h1, h2⟩
          have hpos : 0 < (nbhdCount (prodHaltMachine M₁ M₂) G
              (inducedRun (prodHaltMachine M₁ M₂) G σ j) a none).val :=
            (nbhdCount_pos_iff _ G _ a none).mpr ⟨b, hadj, hba⟩
          exact prodHaltMachine_delta_some_rej M₁ M₂ hna _ (Or.inr (Or.inr hpos))
      refine ⟨j + 1, fun k hk ↦ ?_⟩
      have hmem : inducedRun (prodHaltMachine M₁ M₂) G σ (j + 1) a ∈
          (prodHaltMachine M₁ M₂).reject := ha_next
      have hst := halting_state_stable hhalt G σ (v := a) (i := j + 1) (Or.inr hmem) k hk
      rw [hst, ha_next]
  have hv0 : ∃ t, ∀ j ≥ t, inducedRun (prodHaltMachine M₁ M₂) G σ j v₀ = none := by
    refine ⟨i₀, fun j hj ↦ ?_⟩
    have hmem : inducedRun (prodHaltMachine M₁ M₂) G σ i₀ v₀ ∈
        (prodHaltMachine M₁ M₂).reject := hnone
    have hst := halting_state_stable hhalt G σ (v := v₀) (i := i₀) (Or.inr hmem) j hj
    rw [hst, hnone]
  have hreach : ∀ v : G.V,
      ∃ t : ℕ, ∀ j ≥ t, inducedRun (prodHaltMachine M₁ M₂) G σ j v = none := fun v ↦
    let ⟨p⟩ := G.connected v v₀
    hwalk p hv0
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  let I := Finset.univ.sup fun v : G.V ↦ (hreach v).choose
  rw [isRejectingRun_iff]
  refine ⟨I, fun j hj v ↦ ?_⟩
  have hv_le : (hreach v).choose ≤ I := Finset.le_sup (f := fun v ↦ (hreach v).choose)
    (Finset.mem_univ v)
  exact (hreach v).choose_spec j (le_trans hv_le hj)

/-! ### Lemma `lem:intersection` (`main.tex:266-270`) -/

/-- Effective intersection automaton for any `xywz` class, allowing `A₂` to be an
`L(A₁)`-distributed automaton (`main.tex:266-270`). -/
noncomputable def intersectAutomaton {Λ : Type v} {cls : AutomatonClass}
    (A₁ : DistributedAutomaton.{u, v} Λ)
    (A₂ : RestrictedAutomaton.{u, v, u} Λ A₁.language)
    (h₁ : A₁.InClass cls) (h₂ : A₂.InClass cls) :
    DistributedAutomaton.{u, v} Λ :=
  match hacc : cls.acc with
  | .stable =>
    { Q := A₁.Q × A₂.Q
      machine := prodStableMachine A₁.machine A₂.machine
      scheduler := stdScheduler cls.sel cls.fair
      consistent := by
        rw [isConsistentOn_iff]
        intro G _
        have hsched₁ : A₁.scheduler = stdScheduler cls.sel cls.fair :=
          ((A₁.inClass_iff cls).mp h₁).2
        have hsched₂ : A₂.scheduler = stdScheduler cls.sel cls.fair :=
          ((A₂.inClass_iff cls).mp h₂).2
        rcases (isConsistentOn_iff _ _ _).mp A₁.consistent G (Set.mem_univ G) with hacc₁ | hrej₁
        · have hG₁ : G ∈ A₁.language :=
            (A₁.mem_language_iff G).mpr ((A₁.accepts_iff G).mpr ⟨Set.mem_univ G, hacc₁⟩)
          rcases (isConsistentOn_iff _ _ _).mp A₂.consistent G hG₁ with hacc₂ | hrej₂
          · left
            intro σ hσ
            rcases (isAcceptingRun_iff _ _).mp (hacc₁ σ (hsched₁.symm ▸ hσ)) with ⟨I₁, hI₁⟩
            rcases (isAcceptingRun_iff _ _).mp (hacc₂ σ (hsched₂.symm ▸ hσ)) with ⟨I₂, hI₂⟩
            rw [isAcceptingRun_iff]
            refine ⟨max I₁ I₂, fun i hi v ↦ ?_⟩
            rw [prodStableMachine_inducedRun]
            exact ⟨hI₁ i (le_trans (le_max_left _ _) hi) v,
              hI₂ i (le_trans (le_max_right _ _) hi) v⟩
          · right
            intro σ hσ
            rcases (isRejectingRun_iff _ _).mp (hrej₂ σ (hsched₂.symm ▸ hσ)) with ⟨I₂, hI₂⟩
            rw [isRejectingRun_iff]
            refine ⟨I₂, fun i hi v ↦ ?_⟩
            rw [prodStableMachine_inducedRun]
            exact Or.inr (hI₂ i hi v)
        · right
          intro σ hσ
          rcases (isRejectingRun_iff _ _).mp (hrej₁ σ (hsched₁.symm ▸ hσ)) with ⟨I₁, hI₁⟩
          rw [isRejectingRun_iff]
          refine ⟨I₁, fun i hi v ↦ ?_⟩
          rw [prodStableMachine_inducedRun]
          exact Or.inl (hI₁ i hi v) }
  | .halt =>
    { Q := Option (A₁.Q × A₂.Q)
      machine := prodHaltMachine A₁.machine A₂.machine
      scheduler := stdScheduler cls.sel cls.fair
      consistent := by
        rw [isConsistentOn_iff]
        intro G _
        have hhalt₁ : MachineMatchesAcc A₁.machine .halt :=
          hacc ▸ ((machineMatchesClass_iff _ _ _).mp ((A₁.inClass_iff cls).mp h₁).1).2
        have hhalt₂ : MachineMatchesAcc A₂.machine .halt :=
          hacc ▸ ((machineMatchesClass_iff _ _ _).mp ((A₂.inClass_iff cls).mp h₂).1).2
        have hsched₁ : A₁.scheduler = stdScheduler cls.sel cls.fair :=
          ((A₁.inClass_iff cls).mp h₁).2
        have hsched₂ : A₂.scheduler = stdScheduler cls.sel cls.fair :=
          ((A₂.inClass_iff cls).mp h₂).2
        have hinv := prodHaltMachine_proj_invariant hhalt₁ hhalt₂ G
        rcases (isConsistentOn_iff _ _ _).mp A₁.consistent G (Set.mem_univ G) with hacc₁ | hrej₁
        · have hG₁ : G ∈ A₁.language :=
            (A₁.mem_language_iff G).mpr ((A₁.accepts_iff G).mpr ⟨Set.mem_univ G, hacc₁⟩)
          rcases (isConsistentOn_iff _ _ _).mp A₂.consistent G hG₁ with hacc₂ | hrej₂
          · left
            intro σ hσ
            have hr₁ := hacc₁ σ (hsched₁.symm ▸ hσ)
            have hr₂ := hacc₂ σ (hsched₂.symm ▸ hσ)
            have hh₁ := (machineMatchesAcc_halt_iff _).mp hhalt₁
            have hh₂ := (machineMatchesAcc_halt_iff _).mp hhalt₂
            have hno_none : ∀ i v, inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i v =
                some (inducedRun A₁.machine G σ i v, inducedRun A₂.machine G σ i v) := by
              intro i
              induction i with
              | zero =>
                intro v
                simp only [inducedRun_zero, prodHaltMachine]
              | succ i ih =>
                intro v
                rw [inducedRun_succ, inducedRun_succ, inducedRun_succ]
                by_cases hv : v ∈ σ i
                · rw [stepConfig_of_mem _ G hv, stepConfig_of_mem _ G hv,
                    stepConfig_of_mem _ G hv, ih v]
                  have hnr₁ := halting_acceptingRun_not_mem_reject hhalt₁ hr₁ i v
                  have hnr₂ := halting_acceptingRun_not_mem_reject hhalt₂ hr₂ i v
                  have hnbhd_none : (nbhdCount (prodHaltMachine A₁.machine A₂.machine) G
                      (inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i) v none).val = 0 :=
                    (nbhdCount_eq_zero_iff _ G _ v none).mpr fun w _ ↦ by rw [ih w]; simp
                  by_cases hya : inducedRun A₁.machine G σ i v ∈ A₁.machine.accept ∧
                      inducedRun A₂.machine G σ i v ∈ A₂.machine.accept
                  · rw [prodHaltMachine_delta_some_acc A₁.machine A₂.machine hya,
                      hh₁ _ (Or.inl hya.1), hh₂ _ (Or.inl hya.2)]
                  · have hnotr : ¬ (inducedRun A₁.machine G σ i v ∈ A₁.machine.reject ∨
                        inducedRun A₂.machine G σ i v ∈ A₂.machine.reject ∨
                        0 < (nbhdCount (prodHaltMachine A₁.machine A₂.machine) G
                          (inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i) v none).val) :=
                      by simp [hnr₁, hnr₂, hnbhd_none]
                    rw [prodHaltMachine_delta_some_step A₁.machine A₂.machine hya _ hnotr]
                    have hp₁ := projNbhdCount_eq_nbhdCount
                      (prodHaltMachine A₁.machine A₂.machine) A₁.machine (le_max_left _ _)
                      (fun s ↦ s.map Prod.fst) G
                      (inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i)
                      (inducedRun A₁.machine G σ i) v fun w _ ↦ by rw [ih w]; rfl
                    have hp₂ := projNbhdCount_eq_nbhdCount
                      (prodHaltMachine A₁.machine A₂.machine) A₂.machine (le_max_right _ _)
                      (fun s ↦ s.map Prod.snd) G
                      (inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i)
                      (inducedRun A₂.machine G σ i) v fun w _ ↦ by rw [ih w]; rfl
                    rw [hp₁, hp₂]
                · rw [stepConfig_of_not_mem _ G hv, stepConfig_of_not_mem _ G hv,
                    stepConfig_of_not_mem _ G hv, ih v]
            rcases (isAcceptingRun_iff _ _).mp hr₁ with ⟨I₁, hI₁⟩
            rcases (isAcceptingRun_iff _ _).mp hr₂ with ⟨I₂, hI₂⟩
            rw [isAcceptingRun_iff]
            refine ⟨max I₁ I₂, fun i hi v ↦ ?_⟩
            exact ⟨_, _, hno_none i v,
              hI₁ i (le_trans (le_max_left _ _) hi) v,
              hI₂ i (le_trans (le_max_right _ _) hi) v⟩
          · right
            intro σ hσ
            have hr₂ := hrej₂ σ (hsched₂.symm ▸ hσ)
            have hsched_σ : IsSchedule G σ := (stdScheduler cls.sel cls.fair).fair_isSchedule G σ hσ
            have hno_acc : ∀ i v, inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i v ∉
                (prodHaltMachine A₁.machine A₂.machine).accept := by
              rintro i v ⟨q₁, q₂, heq, _, ha₂⟩
              have := (hinv σ i v q₁ q₂ heq).2
              exact halting_rejectingRun_not_mem_accept hhalt₂ hr₂ i v (this ▸ ha₂)
            by_cases hex_none : ∃ i v,
                inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i v = none
            · rcases hex_none with ⟨i₀, v₀, hnone⟩
              exact prodHaltMachine_reject_of_none A₁.machine A₂.machine G hsched_σ hno_acc hnone
            · exfalso
              push Not at hex_none
              rcases (isRejectingRun_iff _ _).mp hr₂ with ⟨I₂, hI₂⟩
              obtain ⟨v₀⟩ := G.connected.nonempty
              obtain ⟨j, hj, hsel⟩ := (isSchedule_iff G σ).mp hsched_σ v₀ I₂
              cases hjv : inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ j v₀ with
              | none => exact hex_none j v₀ hjv
              | some p =>
                rcases p with ⟨q₁, q₂⟩
                have hq₂ : q₂ = inducedRun A₂.machine G σ j v₀ := (hinv σ j v₀ q₁ q₂ hjv).2
                have hrj₂ : q₂ ∈ A₂.machine.reject := hq₂ ▸ hI₂ j hj v₀
                have hna : ¬ (q₁ ∈ A₁.machine.accept ∧ q₂ ∈ A₂.machine.accept) := by
                  rintro ⟨_, ha₂⟩
                  exact Set.disjoint_left.mp A₂.machine.disjoint_accept_reject ha₂ hrj₂
                have hnext : inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ (j + 1) v₀ =
                    none := by
                  rw [inducedRun_succ, stepConfig_of_mem _ G hsel, hjv]
                  exact prodHaltMachine_delta_some_rej A₁.machine A₂.machine hna _
                    (Or.inr (Or.inl hrj₂))
                exact hex_none (j + 1) v₀ hnext
        · right
          intro σ hσ
          have hr₁ := hrej₁ σ (hsched₁.symm ▸ hσ)
          have hsched_σ : IsSchedule G σ := (stdScheduler cls.sel cls.fair).fair_isSchedule G σ hσ
          have hno_acc : ∀ i v, inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i v ∉
              (prodHaltMachine A₁.machine A₂.machine).accept := by
            rintro i v ⟨q₁, q₂, heq, ha₁, _⟩
            have := (hinv σ i v q₁ q₂ heq).1
            exact halting_rejectingRun_not_mem_accept hhalt₁ hr₁ i v (this ▸ ha₁)
          by_cases hex_none : ∃ i v,
              inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i v = none
          · rcases hex_none with ⟨i₀, v₀, hnone⟩
            exact prodHaltMachine_reject_of_none A₁.machine A₂.machine G hsched_σ hno_acc hnone
          · exfalso
            push Not at hex_none
            rcases (isRejectingRun_iff _ _).mp hr₁ with ⟨I₁, hI₁⟩
            obtain ⟨v₀⟩ := G.connected.nonempty
            obtain ⟨j, hj, hsel⟩ := (isSchedule_iff G σ).mp hsched_σ v₀ I₁
            cases hjv : inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ j v₀ with
            | none => exact hex_none j v₀ hjv
            | some p =>
              rcases p with ⟨q₁, q₂⟩
              have hq₁ : q₁ = inducedRun A₁.machine G σ j v₀ := (hinv σ j v₀ q₁ q₂ hjv).1
              have hrj₁ : q₁ ∈ A₁.machine.reject := hq₁ ▸ hI₁ j hj v₀
              have hna : ¬ (q₁ ∈ A₁.machine.accept ∧ q₂ ∈ A₂.machine.accept) := by
                rintro ⟨ha₁, _⟩
                exact Set.disjoint_left.mp A₁.machine.disjoint_accept_reject ha₁ hrj₁
              have hnext : inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ (j + 1) v₀ =
                  none := by
                rw [inducedRun_succ, stepConfig_of_mem _ G hsel, hjv]
                exact prodHaltMachine_delta_some_rej A₁.machine A₂.machine hna _ (Or.inl hrj₁)
              exact hex_none (j + 1) v₀ hnext }

theorem intersectAutomaton_inClass {Λ : Type v} {cls : AutomatonClass}
    (A₁ : DistributedAutomaton.{u, v} Λ)
    (A₂ : RestrictedAutomaton.{u, v, u} Λ A₁.language)
    (h₁ : A₁.InClass cls) (h₂ : A₂.InClass cls) :
    (intersectAutomaton A₁ A₂ h₁ h₂).InClass cls := by
  rcases cls with ⟨det, acc, sel, fair⟩
  rw [RestrictedAutomaton.inClass_iff, machineMatchesClass_iff]
  have hdet₁ := ((machineMatchesClass_iff _ _ _).mp ((A₁.inClass_iff _).mp h₁).1).1
  have hdet₂ := ((machineMatchesClass_iff _ _ _).mp ((A₂.inClass_iff _).mp h₂).1).1
  cases acc with
  | stable =>
    refine ⟨⟨?_, machineMatchesAcc_stable _⟩, rfl⟩
    cases det with
    | exist =>
      have hb₁ : A₁.machine.beta = 1 := (machineMatchesDet_exist_iff _).mp hdet₁
      have hb₂ : A₂.machine.beta = 1 := (machineMatchesDet_exist_iff _).mp hdet₂
      rw [machineMatchesDet_exist_iff]
      simp [intersectAutomaton, prodStableMachine, hb₁, hb₂]
    | count =>
      have hb₁ : 1 < A₁.machine.beta := (machineMatchesDet_count_iff _).mp hdet₁
      rw [machineMatchesDet_count_iff]
      exact lt_of_lt_of_le hb₁ (le_max_left _ _)
  | halt =>
    refine ⟨⟨?_, prodHaltMachine_matchesHalt A₁.machine A₂.machine⟩, rfl⟩
    cases det with
    | exist =>
      have hb₁ : A₁.machine.beta = 1 := (machineMatchesDet_exist_iff _).mp hdet₁
      have hb₂ : A₂.machine.beta = 1 := (machineMatchesDet_exist_iff _).mp hdet₂
      rw [machineMatchesDet_exist_iff]
      simp [intersectAutomaton, prodHaltMachine, hb₁, hb₂]
    | count =>
      have hb₁ : 1 < A₁.machine.beta := (machineMatchesDet_count_iff _).mp hdet₁
      rw [machineMatchesDet_count_iff]
      exact lt_of_lt_of_le hb₁ (le_max_left _ _)

/-- **Lemma `lem:intersection`** (`main.tex:266-270`): `intersectAutomaton A₁ A₂` recognizes
`L(A₁) ∩ L(A₂)`, even when `A₂` is only an `L(A₁)`-distributed automaton. -/
theorem lem_intersection {Λ : Type v} {cls : AutomatonClass}
    (A₁ : DistributedAutomaton.{u, v} Λ)
    (A₂ : RestrictedAutomaton.{u, v, u} Λ A₁.language)
    (h₁ : A₁.InClass cls) (h₂ : A₂.InClass cls) :
    (intersectAutomaton A₁ A₂ h₁ h₂).InClass cls ∧
    (intersectAutomaton A₁ A₂ h₁ h₂).language = A₁.language ∩ A₂.language := by
  refine ⟨intersectAutomaton_inClass A₁ A₂ h₁ h₂, ?_⟩
  rcases cls with ⟨det, acc, sel, fair⟩
  ext G
  simp only [Set.mem_inter_iff, RestrictedAutomaton.mem_language_iff]
  have hne : ((stdScheduler.{u, v} sel fair).fair G).Nonempty :=
    stdScheduler_fair_nonempty sel fair G
  have hsched₁ : A₁.scheduler = stdScheduler sel fair := ((A₁.inClass_iff _).mp h₁).2
  have hsched₂ : A₂.scheduler = stdScheduler sel fair := ((A₂.inClass_iff _).mp h₂).2
  have hsch : (intersectAutomaton A₁ A₂ h₁ h₂).scheduler = stdScheduler sel fair :=
    ((RestrictedAutomaton.inClass_iff _ _).mp (intersectAutomaton_inClass A₁ A₂ h₁ h₂)).2
  constructor
  · intro hacc
    have hacc_run : ∀ σ ∈ (stdScheduler sel fair).fair G,
        IsAcceptingRun (intersectAutomaton A₁ A₂ h₁ h₂).machine
          (inducedRun (intersectAutomaton A₁ A₂ h₁ h₂).machine G σ) := by
      have h2 := ((RestrictedAutomaton.accepts_iff _ G).mp hacc).2
      rwa [hsch] at h2
    obtain ⟨σ, hσ⟩ := hne
    have hrun := hacc_run σ hσ
    have hG₁ : A₁.Accepts G := by
      rcases (isConsistentOn_iff _ _ _).mp A₁.consistent G (Set.mem_univ G) with ha₁ | hr₁
      · exact (A₁.accepts_iff G).mpr ⟨Set.mem_univ G, ha₁⟩
      · exfalso
        have hrej₁ := hr₁ σ (hsched₁.symm ▸ hσ)
        cases acc with
        | stable =>
          rcases (isAcceptingRun_iff _ _).mp hrun with ⟨I, hI⟩
          rcases (isRejectingRun_iff _ _).mp hrej₁ with ⟨I₁, hI₁⟩
          obtain ⟨v⟩ := G.connected.nonempty
          have hv := hI (max I I₁) (le_max_left _ _) v
          dsimp only [intersectAutomaton] at hv
          rw [prodStableMachine_inducedRun] at hv
          exact Set.disjoint_left.mp A₁.machine.disjoint_accept_reject hv.1
            (hI₁ (max I I₁) (le_max_right _ _) v)
        | halt =>
          have hhalt₁ : MachineMatchesAcc A₁.machine .halt :=
            ((machineMatchesClass_iff _ _ _).mp ((A₁.inClass_iff _).mp h₁).1).2
          have hhalt₂ : MachineMatchesAcc A₂.machine .halt :=
            ((machineMatchesClass_iff _ _ _).mp ((A₂.inClass_iff _).mp h₂).1).2
          rcases (isAcceptingRun_iff _ _).mp hrun with ⟨I, hI⟩
          obtain ⟨v⟩ := G.connected.nonempty
          rcases hI I le_rfl v with ⟨q₁, q₂, heq, ha₁, _⟩
          have hq₁ := (prodHaltMachine_proj_invariant hhalt₁ hhalt₂ G σ I v q₁ q₂ heq).1
          exact halting_rejectingRun_not_mem_accept hhalt₁ hrej₁ I v (hq₁ ▸ ha₁)
    refine ⟨hG₁, ?_⟩
    have hG₁_mem : G ∈ A₁.language := (A₁.mem_language_iff G).mpr hG₁
    rcases (isConsistentOn_iff _ _ _).mp A₂.consistent G hG₁_mem with ha₂ | hr₂
    · exact (A₂.accepts_iff G).mpr ⟨hG₁_mem, ha₂⟩
    · exfalso
      have hrej₂ := hr₂ σ (hsched₂.symm ▸ hσ)
      cases acc with
      | stable =>
        rcases (isAcceptingRun_iff _ _).mp hrun with ⟨I, hI⟩
        rcases (isRejectingRun_iff _ _).mp hrej₂ with ⟨I₂, hI₂⟩
        obtain ⟨v⟩ := G.connected.nonempty
        have hv := hI (max I I₂) (le_max_left _ _) v
        dsimp only [intersectAutomaton] at hv
        rw [prodStableMachine_inducedRun] at hv
        exact Set.disjoint_left.mp A₂.machine.disjoint_accept_reject hv.2
          (hI₂ (max I I₂) (le_max_right _ _) v)
      | halt =>
        have hhalt₁ : MachineMatchesAcc A₁.machine .halt :=
          ((machineMatchesClass_iff _ _ _).mp ((A₁.inClass_iff _).mp h₁).1).2
        have hhalt₂ : MachineMatchesAcc A₂.machine .halt :=
          ((machineMatchesClass_iff _ _ _).mp ((A₂.inClass_iff _).mp h₂).1).2
        rcases (isAcceptingRun_iff _ _).mp hrun with ⟨I, hI⟩
        obtain ⟨v⟩ := G.connected.nonempty
        rcases hI I le_rfl v with ⟨q₁, q₂, heq, _, ha₂⟩
        have hq₂ := (prodHaltMachine_proj_invariant hhalt₁ hhalt₂ G σ I v q₁ q₂ heq).2
        exact halting_rejectingRun_not_mem_accept hhalt₂ hrej₂ I v (hq₂ ▸ ha₂)
  · rintro ⟨hG₁, hG₂⟩
    rw [RestrictedAutomaton.accepts_iff]
    refine ⟨Set.mem_univ G, ?_⟩
    rcases (isConsistentOn_iff _ _ _).mp (intersectAutomaton A₁ A₂ h₁ h₂).consistent G
        (Set.mem_univ G) with hacc | hrej
    · exact hacc
    · exfalso
      obtain ⟨σ, hσ⟩ := hne
      have hrun := hrej σ (hsch.symm ▸ hσ)
      have hr₁ := ((A₁.accepts_iff G).mp hG₁).2 σ (hsched₁.symm ▸ hσ)
      have hr₂ := ((A₂.accepts_iff G).mp hG₂).2 σ (hsched₂.symm ▸ hσ)
      cases acc with
      | stable =>
        rcases (isRejectingRun_iff _ _).mp hrun with ⟨I, hI⟩
        rcases (isAcceptingRun_iff _ _).mp hr₁ with ⟨I₁, hI₁⟩
        rcases (isAcceptingRun_iff _ _).mp hr₂ with ⟨I₂, hI₂⟩
        obtain ⟨v⟩ := G.connected.nonempty
        set t := max I (max I₁ I₂)
        have hv := hI t (le_max_left _ _) v
        dsimp only [intersectAutomaton] at hv
        rw [prodStableMachine_inducedRun] at hv
        rcases hv with hrv₁ | hrv₂
        · exact Set.disjoint_left.mp A₁.machine.disjoint_accept_reject
            (hI₁ t (le_trans (le_max_left _ _) (le_max_right _ _)) v) hrv₁
        · exact Set.disjoint_left.mp A₂.machine.disjoint_accept_reject
            (hI₂ t (le_trans (le_max_right _ _) (le_max_right _ _)) v) hrv₂
      | halt =>
        have hhalt₁ : MachineMatchesAcc A₁.machine .halt :=
          ((machineMatchesClass_iff _ _ _).mp ((A₁.inClass_iff _).mp h₁).1).2
        have hhalt₂ : MachineMatchesAcc A₂.machine .halt :=
          ((machineMatchesClass_iff _ _ _).mp ((A₂.inClass_iff _).mp h₂).1).2
        have hno_none : ∀ i v,
            inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i v ≠ none := by
          intro i
          induction i with
          | zero => intro v; simp [inducedRun_zero, prodHaltMachine]
          | succ i ih =>
            intro v
            rw [inducedRun_succ]
            by_cases hv : v ∈ σ i
            · rw [stepConfig_of_mem _ G hv]
              cases hprev : inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i v with
              | none => exact (ih v hprev).elim
              | some p =>
                rcases p with ⟨q₁, q₂⟩
                obtain ⟨hq₁, hq₂⟩ :=
                  prodHaltMachine_proj_invariant hhalt₁ hhalt₂ G σ i v q₁ q₂ hprev
                have hnr₁ : q₁ ∉ A₁.machine.reject :=
                  hq₁ ▸ halting_acceptingRun_not_mem_reject hhalt₁ hr₁ i v
                have hnr₂ : q₂ ∉ A₂.machine.reject :=
                  hq₂ ▸ halting_acceptingRun_not_mem_reject hhalt₂ hr₂ i v
                have hnb : (nbhdCount (prodHaltMachine A₁.machine A₂.machine) G
                    (inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i) v none).val = 0 :=
                  (nbhdCount_eq_zero_iff _ G _ v none).mpr fun w _ ↦ ih w
                by_cases hya : q₁ ∈ A₁.machine.accept ∧ q₂ ∈ A₂.machine.accept
                · rw [prodHaltMachine_delta_some_acc A₁.machine A₂.machine hya]
                  simp
                · have hnotr : ¬ (q₁ ∈ A₁.machine.reject ∨ q₂ ∈ A₂.machine.reject ∨
                      0 < (nbhdCount (prodHaltMachine A₁.machine A₂.machine) G
                        (inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ i) v none).val) :=
                    by simp [hnr₁, hnr₂, hnb]
                  rw [prodHaltMachine_delta_some_step A₁.machine A₂.machine hya _ hnotr]
                  simp
            · rw [stepConfig_of_not_mem _ G hv]
              exact ih v
        rcases (isRejectingRun_iff _ _).mp hrun with ⟨I, hI⟩
        obtain ⟨v⟩ := G.connected.nonempty
        exact hno_none I v (hI I le_rfl v)

/-- Restrict a full distributed automaton to any graph class `C`. -/
def DistributedAutomaton.restrict {Λ : Type v} (A : DistributedAutomaton.{u, v} Λ)
    (C : Set (LabelledGraph.{u, v} Λ)) : RestrictedAutomaton.{u, v, u} Λ C where
  Q := A.Q
  machine := A.machine
  scheduler := A.scheduler
  consistent := by
    rw [isConsistentOn_iff]
    intro G _
    exact (isConsistentOn_iff _ _ _).mp A.consistent G (Set.mem_univ G)

theorem DistributedAutomaton.restrict_inClass {Λ : Type v} (A : DistributedAutomaton.{u, v} Λ)
    (C : Set (LabelledGraph.{u, v} Λ)) {cls : AutomatonClass} (h : A.InClass cls) :
    (A.restrict C).InClass cls := by
  rw [RestrictedAutomaton.inClass_iff]
  exact (A.inClass_iff cls).mp h

theorem DistributedAutomaton.restrict_language {Λ : Type v} (A : DistributedAutomaton.{u, v} Λ)
    (C : Set (LabelledGraph.{u, v} Λ)) :
    (A.restrict C).language = C ∩ A.language := by
  ext G
  simp only [Set.mem_inter_iff, RestrictedAutomaton.mem_language_iff,
    RestrictedAutomaton.accepts_iff, DistributedAutomaton.restrict, Set.mem_univ, true_and]

/-- Corollary of Lemma `lem:intersection` when both `A₁` and `A₂` are full `xywz`-automata. -/
theorem lem_intersection_full {Λ : Type v} {cls : AutomatonClass}
    (A₁ A₂ : DistributedAutomaton.{u, v} Λ)
    (h₁ : A₁.InClass cls) (h₂ : A₂.InClass cls) :
    ∃ A : DistributedAutomaton.{u, v} Λ,
      A.InClass cls ∧ A.language = A₁.language ∩ A₂.language := by
  let A₂' := A₂.restrict A₁.language
  have h₂' : A₂'.InClass cls := A₂.restrict_inClass A₁.language h₂
  refine ⟨intersectAutomaton A₁ A₂' h₁ h₂', (lem_intersection A₁ A₂' h₁ h₂').1, ?_⟩
  rw [(lem_intersection A₁ A₂' h₁ h₂').2, A₂.restrict_language A₁.language]
  ext G
  simp only [Set.mem_inter_iff]
  tauto

/-- Direct machine-level specification of `prodStableMachine A₁.machine A₂.machine` obtained from
`lem_intersection` when `acc = .stable`. -/
theorem prodStableMachine_spec {Λ : Type v} {det : Detection} {sel : Selection} {fair : Fairness}
    (A₁ : DistributedAutomaton.{u, v} Λ)
    (A₂ : RestrictedAutomaton.{u, v, u} Λ A₁.language)
    (h₁ : A₁.InClass ⟨det, .stable, sel, fair⟩)
    (h₂ : A₂.InClass ⟨det, .stable, sel, fair⟩) :
    MachineMatchesClass (prodStableMachine A₁.machine A₂.machine) det .stable ∧
    IsConsistentOn (prodStableMachine A₁.machine A₂.machine)
      (stdScheduler.{u, v} sel fair) Set.univ ∧
    ∀ G : LabelledGraph.{u, v} Λ,
      (∀ σ ∈ (stdScheduler.{u, v} sel fair).fair G,
        IsAcceptingRun (prodStableMachine A₁.machine A₂.machine)
          (inducedRun (prodStableMachine A₁.machine A₂.machine) G σ)) ↔
      G ∈ A₁.language ∩ A₂.language := by
  have h := lem_intersection A₁ A₂ h₁ h₂
  refine ⟨((RestrictedAutomaton.inClass_iff _ _).mp h.1).1,
    (intersectAutomaton A₁ A₂ h₁ h₂).consistent, fun G ↦ ?_⟩
  have hmem : G ∈ (intersectAutomaton A₁ A₂ h₁ h₂).language ↔ G ∈ A₁.language ∩ A₂.language := by
    rw [h.2]
  simpa only [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.accepts_iff,
    intersectAutomaton, Set.mem_univ, true_and] using hmem

/-- Direct machine-level specification of `prodHaltMachine A₁.machine A₂.machine` obtained from
`lem_intersection` when `acc = .halt`. -/
theorem prodHaltMachine_spec {Λ : Type v} {det : Detection} {sel : Selection} {fair : Fairness}
    (A₁ : DistributedAutomaton.{u, v} Λ)
    (A₂ : RestrictedAutomaton.{u, v, u} Λ A₁.language)
    (h₁ : A₁.InClass ⟨det, .halt, sel, fair⟩)
    (h₂ : A₂.InClass ⟨det, .halt, sel, fair⟩) :
    MachineMatchesClass (prodHaltMachine A₁.machine A₂.machine) det .halt ∧
    IsConsistentOn (prodHaltMachine A₁.machine A₂.machine)
      (stdScheduler.{u, v} sel fair) Set.univ ∧
    ∀ G : LabelledGraph.{u, v} Λ,
      (∀ σ ∈ (stdScheduler.{u, v} sel fair).fair G,
        IsAcceptingRun (prodHaltMachine A₁.machine A₂.machine)
          (inducedRun (prodHaltMachine A₁.machine A₂.machine) G σ)) ↔
      G ∈ A₁.language ∩ A₂.language := by
  have h := lem_intersection A₁ A₂ h₁ h₂
  refine ⟨((RestrictedAutomaton.inClass_iff _ _).mp h.1).1,
    (intersectAutomaton A₁ A₂ h₁ h₂).consistent, fun G ↦ ?_⟩
  have hmem : G ∈ (intersectAutomaton A₁ A₂ h₁ h₂).language ↔ G ∈ A₁.language ∩ A₂.language := by
    rw [h.2]
  simpa only [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.accepts_iff,
    intersectAutomaton, Set.mem_univ, true_and] using hmem

end Papers.arxiv_2504_07339
