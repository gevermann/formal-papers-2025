module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja,
and Taufik Abrão, "Manifolds in Power Systems Optimization", arXiv:2507.06883 (v1),
https://arxiv.org/abs/2507.06883. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_06883.BackwardForwardSweep

import Mathlib.Tactic.Positivity

/-!
# Branch Reorganization (Algorithm 4), Three-Bus Counterexample, and Topological Repair

This module formalizes Section VI (Algorithm 4 `\label{alg:branch_reorganization}`, line 1704) of
Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja,
and Taufik Abrão, *Manifolds in Power Systems Optimization* (`arXiv:2507.06883v1`), in Lean 4 with
standard axioms:

1. **Algorithm 4 (`\label{alg:branch_reorganization}`) & Positive Invariants**:
   `PowerFlow.reorganizeBranchStep`, `PowerFlow.reorganizeBranchesPass`,
   `PowerFlow.reorganizeBranches`, `PowerFlow.reorganizeBranches_length` (row count preservation),
   `PowerFlow.mem_reorganizeBranches_snd` (substation membership),
   `PowerFlow.reorganizeBranches_sym2_eq` (undirected branch preservation at every row), and
   `PowerFlow.reorganizeBranchesPass_consistent` (endpoint accessibility on connected rows).
2. **Three-Bus Radial Feeder Discrepancy Counterexample**:
   `PowerFlow.threeBusRadialNet` (`[(1, 2), (0, 1)]` with substation `0`, strictly positive
   impedances $R = X = 1$, and strictly positive load demands $6 + 6\mathrm{i}, 4 + 4\mathrm{i}$),
   `PowerFlow.isDistFlowFeasible_threeBusRadialAlloc` (physical DistFlow feasibility of
   $V^* = (10, 6, 4)$ and $I^* = (1 - \mathrm{i}, 2 - 2\mathrm{i})$),
   `PowerFlow.reorganizeBranches_threeBus_unchanged` (Algorithm 4 leaves `[(1, 2), (0, 1)]`
   unchanged), and `PowerFlow.threeBusRadial_bfsCost_pos_on_reorganizeBranches_output`
   (`bfsCost ≥ 4 > 0` on Algorithm 4's output at $V^*$ for every initial buffer `vInit`).
3. **Repaired Topological Reorganization & Exact Recovery**:
   `PowerFlow.reorganizeBranchesTopologicalAux`, `PowerFlow.reorganizeBranchesTopological`,
   `PowerFlow.isRadialSweepOrder_of_reorganizeBranchesTopological` (any matching branch sequence
   produces a valid parent-before-child `PowerFlow.IsRadialSweepOrder`),
   `PowerFlow.reorganizeBranchesTopological_threeBus` (reorders `[(1, 2), (0, 1)]` to
   `[(0, 1), (1, 2)]`), `PowerFlow.isSpanningRadialOrder_threeBusRadialNet_topological`, and
   `PowerFlow.threeBusRadial_bfsCost_eq_zero_on_topological_order` (exact `bfsCost = 0` at $V^*$
   for every initial buffer `vInit`).

## Main declarations

- `PowerFlow.reorganizeBranchStep`, `PowerFlow.reorganizeBranchesPass`,
  `PowerFlow.reorganizeBranches`, `PowerFlow.reorganizeBranches_length`,
  `PowerFlow.mem_reorganizeBranches_snd`, `PowerFlow.reorganizeBranches_sym2_eq`,
  `PowerFlow.reorganizeBranchesPass_consistent`.
- `PowerFlow.threeBusRadialNet`, `PowerFlow.threeBusRadialVoltages`,
  `PowerFlow.threeBusRadialCurrents`, `PowerFlow.threeBusRadialAlloc`,
  `PowerFlow.isDistFlowFeasible_threeBusRadialAlloc`,
  `PowerFlow.reorganizeBranches_threeBus_unchanged`,
  `PowerFlow.threeBusRadial_bfsCost_pos_on_reorganizeBranches_output`.
- `PowerFlow.reorganizeBranchesTopologicalAux`, `PowerFlow.reorganizeBranchesTopological`,
  `PowerFlow.isRadialSweepOrder_of_reorganizeBranchesTopological`,
  `PowerFlow.reorganizeBranchesTopological_threeBus`,
  `PowerFlow.isSpanningRadialOrder_threeBusRadialNet_topological`,
  `PowerFlow.threeBusRadial_bfsCost_eq_zero_on_topological_order`.

## Source correspondence

- `arXiv:2507.06883v1`, Section VI (lines 1701–1731):
  - Algorithm 4 `\label{alg:branch_reorganization}` (lines 1706–1731):
    `PowerFlow.reorganizeBranchStep`, `PowerFlow.reorganizeBranchesPass`,
    `PowerFlow.reorganizeBranches`, `PowerFlow.reorganizeBranches_length`,
    `PowerFlow.mem_reorganizeBranches_snd`, `PowerFlow.reorganizeBranches_sym2_eq`,
    `PowerFlow.reorganizeBranchesPass_consistent`.
  - Line 1704 claim vs. radial ordering counterexample and topological repair:
    `PowerFlow.threeBusRadialNet`, `PowerFlow.reorganizeBranches_threeBus_unchanged`,
    `PowerFlow.threeBusRadial_bfsCost_pos_on_reorganizeBranches_output`,
    `PowerFlow.reorganizeBranchesTopological`,
    `PowerFlow.isRadialSweepOrder_of_reorganizeBranchesTopological`,
    `PowerFlow.reorganizeBranchesTopological_threeBus`,
    `PowerFlow.threeBusRadial_bfsCost_eq_zero_on_topological_order`.

-/

@[expose] public section

namespace Papers.«arxiv_2507_06883».PowerFlow

section Algorithm4

variable {B : Type*}

/-- Single branch row update of Algorithm 4 (`\label{alg:branch_reorganization}`, lines 1722–1727):
given `subAux` and `(u, v)`, if `v ∈ subAux ∧ u ∉ subAux` swap to `(v, u)`; then if sender is in
`subAux` and receiver is not, insert receiver into `subAux`. -/
def reorganizeBranchStep [DecidableEq B] (subAux : Finset B) (br : B × B) :
    (B × B) × Finset B :=
  let br' : B × B := if br.2 ∈ subAux ∧ br.1 ∉ subAux then (br.2, br.1) else br
  let subAux' : Finset B :=
    if br'.1 ∈ subAux ∧ br'.2 ∉ subAux then insert br'.2 subAux else subAux
  (br', subAux')

/-- Single inner pass of Algorithm 4 (lines 1721–1728) scanning a branch list left to right. -/
def reorganizeBranchesPass [DecidableEq B] (branches : List (B × B)) (subAux : Finset B) :
    List (B × B) × Finset B :=
  branches.foldl
    (fun acc br ↦ let step := reorganizeBranchStep acc.2 br; (acc.1 ++ [step.1], step.2))
    ([], subAux)

/-- Algorithm 4 (`\label{alg:branch_reorganization}`, lines 1718–1729): initializes
`subAux ← {sub}` and runs `branches.length` outer passes of `reorganizeBranchesPass`. -/
def reorganizeBranches [DecidableEq B] (branches : List (B × B)) (sub : B) :
    List (B × B) × Finset B :=
  Nat.iterate (fun st ↦ reorganizeBranchesPass st.1 st.2) branches.length (branches, {sub})

private lemma reorganizeBranchStep_snd_subset [DecidableEq B] (subAux : Finset B) (br : B × B) :
    subAux ⊆ (reorganizeBranchStep subAux br).2 := by
  dsimp [reorganizeBranchStep]; split_ifs <;> simp

private lemma reorganizeBranchStep_sym2 [DecidableEq B] (subAux : Finset B) (br : B × B) :
    s((reorganizeBranchStep subAux br).1.1, (reorganizeBranchStep subAux br).1.2) =
      s(br.1, br.2) := by
  rcases br with ⟨u, v⟩
  dsimp [reorganizeBranchStep]
  split_ifs
  · exact Sym2.eq_swap
  · rfl

private lemma reorganizeBranchStep_consistent [DecidableEq B] (subAux : Finset B) (br : B × B) :
    let st := reorganizeBranchStep subAux br
    (br.1 ∈ subAux ∨ br.2 ∈ subAux) → st.1.1 ∈ st.2 ∧ st.1.2 ∈ st.2 := by
  dsimp [reorganizeBranchStep]
  rintro (h1 | h2)
  · have hnot : ¬ (br.2 ∈ subAux ∧ br.1 ∉ subAux) := fun h ↦ h.2 h1
    simp only [hnot, ↓reduceIte]
    by_cases h2' : br.2 ∈ subAux
    · simp [h1, h2']
    · simp only [h1, h2', not_false_eq_true, and_self, ↓reduceIte]
      exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_self _ _⟩
  · by_cases h1' : br.1 ∈ subAux
    · simp [h1', h2]
    · simp only [h1', h2, not_false_eq_true, and_self, ↓reduceIte]
      exact ⟨Finset.mem_insert_of_mem h2, Finset.mem_insert_self _ _⟩

private lemma foldl_reorganizeBranchStep_invariants [DecidableEq B] (branches : List (B × B))
    (pref : List (B × B)) (subAux : Finset B) :
    let res := branches.foldl
      (fun acc br ↦ let step := reorganizeBranchStep acc.2 br; (acc.1 ++ [step.1], step.2))
      (pref, subAux)
    res.1.length = pref.length + branches.length ∧ subAux ⊆ res.2 ∧
      (∀ i (hi : i < pref.length) (hres : i < res.1.length), res.1[i]'hres = pref[i]'hi) ∧
      (∀ i (hi : i < branches.length) (hres : pref.length + i < res.1.length),
        s((res.1[pref.length + i]'hres).1, (res.1[pref.length + i]'hres).2) =
          s((branches[i]'hi).1, (branches[i]'hi).2)) ∧
      (∀ i (hi : i < branches.length) (hres : pref.length + i < res.1.length),
        ((branches[i]'hi).1 ∈ subAux ∨ (branches[i]'hi).2 ∈ subAux) →
        (res.1[pref.length + i]'hres).1 ∈ res.2 ∧
          (res.1[pref.length + i]'hres).2 ∈ res.2) := by
  induction branches generalizing pref subAux with
  | nil =>
    refine ⟨by simp, Finset.Subset.refl _, fun _ _ _ ↦ rfl, fun i hi ↦ by simp at hi,
      fun i hi ↦ by simp at hi⟩
  | cons br₀ tail ih =>
    intro res
    let step := reorganizeBranchStep subAux br₀
    have ih' := ih (pref ++ [step.1]) step.2
    have hres : res = tail.foldl
        (fun acc br ↦ let s := reorganizeBranchStep acc.2 br; (acc.1 ++ [s.1], s.2))
        (pref ++ [step.1], step.2) := rfl
    rcases ih' with ⟨hlen, hsub, hpref, hsym, hidx⟩
    have hlen' : res.1.length = pref.length + (br₀ :: tail).length := by
      rw [hres, hlen]; simp; omega
    have hsub' : subAux ⊆ res.2 := (reorganizeBranchStep_snd_subset subAux br₀).trans hsub
    refine ⟨hlen', hsub', ?_, ?_, ?_⟩
    · intro i hi hres_i
      have h1 := hpref i (by simp; omega) (by rw [← hres]; exact hres_i)
      have hp : (pref ++ [step.1])[i]'(by simp; omega) = pref[i]'hi :=
        List.getElem_append_left hi
      simpa [hres, hp] using h1
    · intro i hi hres_i; cases i with
      | zero =>
        have h1 := hpref pref.length (by simp) (by rw [← hres]; exact hres_i)
        have hp : (pref ++ [step.1])[pref.length]'(by simp) = step.1 := by simp
        have hget : res.1[pref.length + 0]'hres_i = step.1 := by simpa [hres, hp] using h1
        rw [hget]
        exact reorganizeBranchStep_sym2 subAux br₀
      | succ j =>
        have hj : j < tail.length := by simp at hi; omega
        have heq_idx : pref.length + (j + 1) = (pref ++ [step.1]).length + j := by simp; omega
        simpa [hres, heq_idx] using hsym j hj (by rw [← hres, ← heq_idx]; exact hres_i)
    · intro i hi hres_i hconn; cases i with
      | zero =>
        obtain ⟨hc1, hc2⟩ := reorganizeBranchStep_consistent subAux br₀ hconn
        have h1 := hpref pref.length (by simp) (by rw [← hres]; exact hres_i)
        have hp : (pref ++ [step.1])[pref.length]'(by simp) = step.1 := by simp
        have hget : res.1[pref.length + 0]'hres_i = step.1 := by simpa [hres, hp] using h1
        rw [hget]; exact ⟨hsub hc1, hsub hc2⟩
      | succ j =>
        have hj : j < tail.length := by simp at hi; omega
        have hconn' : (tail[j]'hj).1 ∈ step.2 ∨ (tail[j]'hj).2 ∈ step.2 :=
          hconn.elim (fun h ↦ Or.inl (reorganizeBranchStep_snd_subset subAux br₀ h))
            (fun h ↦ Or.inr (reorganizeBranchStep_snd_subset subAux br₀ h))
        have heq_idx : pref.length + (j + 1) = (pref ++ [step.1]).length + j := by simp; omega
        simpa [hres, heq_idx] using hidx j hj (by rw [← hres, ← heq_idx]; exact hres_i) hconn'

private lemma reorganizeBranchesPass_length [DecidableEq B]
    (branches : List (B × B)) (subAux : Finset B) :
    (reorganizeBranchesPass branches subAux).1.length = branches.length := by
  simpa [reorganizeBranchesPass] using
    (foldl_reorganizeBranchStep_invariants branches [] subAux).1

private lemma reorganizeBranchesPass_snd_subset [DecidableEq B]
    (branches : List (B × B)) (subAux : Finset B) :
    subAux ⊆ (reorganizeBranchesPass branches subAux).2 :=
  (foldl_reorganizeBranchStep_invariants branches [] subAux).2.1

private lemma reorganizeBranchesPass_sym2 [DecidableEq B]
    (branches : List (B × B)) (subAux : Finset B) {i : ℕ} (hi : i < branches.length) :
    let brOut := (reorganizeBranchesPass branches subAux).1[i]'(by
      rw [reorganizeBranchesPass_length]; exact hi)
    s(brOut.1, brOut.2) = s((branches[i]'hi).1, (branches[i]'hi).2) := by
  simpa [reorganizeBranchesPass] using
    (foldl_reorganizeBranchStep_invariants branches [] subAux).2.2.2.1 i hi
      (by
        rw [List.length_nil, zero_add]
        exact (reorganizeBranchesPass_length branches subAux).symm ▸ hi)

private lemma iterate_reorganizeBranchesPass_length [DecidableEq B] (branches : List (B × B))
    (sub : B) (k : ℕ) :
    (Nat.iterate (fun st ↦ reorganizeBranchesPass st.1 st.2) k (branches, {sub})).1.length =
      branches.length := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (reorganizeBranchesPass_length _ _).trans ih

private lemma iterate_reorganizeBranchesPass_invariants [DecidableEq B]
    (branches : List (B × B)) (sub : B) :
    ∀ k : ℕ,
      let res := Nat.iterate (fun st ↦ reorganizeBranchesPass st.1 st.2) k (branches, {sub})
      sub ∈ res.2 ∧
        (∀ i (hi : i < branches.length) (hres : i < res.1.length),
          s((res.1[i]'hres).1, (res.1[i]'hres).2) = s((branches[i]'hi).1, (branches[i]'hi).2)) := by
  intro k; induction k with
  | zero => exact ⟨Finset.mem_singleton_self sub, fun _ _ _ ↦ rfl⟩
  | succ n ih =>
    rcases ih with ⟨hsub, hsym⟩; rw [Function.iterate_succ_apply']
    refine ⟨reorganizeBranchesPass_snd_subset _ _ hsub, fun i hi hres ↦ ?_⟩
    have hlen :
        (Nat.iterate (fun st ↦ reorganizeBranchesPass st.1 st.2) n (branches, {sub})).1.length =
          branches.length :=
      iterate_reorganizeBranchesPass_length branches sub n
    have hi' : i < (Nat.iterate (fun st ↦ reorganizeBranchesPass st.1 st.2) n
        (branches, {sub})).1.length := hlen ▸ hi
    exact (reorganizeBranchesPass_sym2 _ _ hi').trans (hsym i hi hi')

/-- **Length Preservation of Algorithm 4 (`\label{alg:branch_reorganization}`)**: the reorganized
branch list has the exact same length as the input list `branches`. -/
theorem reorganizeBranches_length [DecidableEq B] (branches : List (B × B)) (sub : B) :
    (reorganizeBranches branches sub).1.length = branches.length :=
  iterate_reorganizeBranchesPass_length branches sub branches.length

/-- **Substation Accessibility in Algorithm 4**: `sub` always belongs to the final accessible bus
set `(reorganizeBranches branches sub).2`. -/
theorem mem_reorganizeBranches_snd [DecidableEq B] (branches : List (B × B)) (sub : B) :
    sub ∈ (reorganizeBranches branches sub).2 :=
  (iterate_reorganizeBranchesPass_invariants branches sub branches.length).1

/-- **Undirected Edge Preservation of Algorithm 4**: at every index `i`, the output row `(u', v')`
of `reorganizeBranches branches sub` represents the exact same unordered branch `{u, v}` as the
input row `branches[i]`. -/
theorem reorganizeBranches_sym2_eq [DecidableEq B] (branches : List (B × B)) (sub : B)
    {i : ℕ} (hi : i < branches.length) :
    let brOut := (reorganizeBranches branches sub).1[i]'(by
      rw [reorganizeBranches_length]; exact hi)
    s(brOut.1, brOut.2) = s((branches[i]'hi).1, (branches[i]'hi).2) :=
  (iterate_reorganizeBranchesPass_invariants branches sub branches.length).2 i hi
    (by rw [iterate_reorganizeBranchesPass_length]; exact hi)

/-- **Orientation Consistency of Algorithm 4**: on any branch `i` with at least one endpoint in
`subAux`, both endpoints of the resulting row lie in the accessible bus set after the pass. -/
theorem reorganizeBranchesPass_consistent [DecidableEq B]
    (branches : List (B × B)) (subAux : Finset B) {i : ℕ} (hi : i < branches.length)
    (hconn : (branches[i]'hi).1 ∈ subAux ∨ (branches[i]'hi).2 ∈ subAux) :
    let res := reorganizeBranchesPass branches subAux
    (res.1[i]'(by rw [reorganizeBranchesPass_length]; exact hi)).1 ∈ res.2 ∧
      (res.1[i]'(by rw [reorganizeBranchesPass_length]; exact hi)).2 ∈ res.2 := by
  simpa [reorganizeBranchesPass] using
    (foldl_reorganizeBranchStep_invariants branches [] subAux).2.2.2.2 i hi
      (by
        rw [List.length_nil, zero_add]
        exact (reorganizeBranchesPass_length branches subAux).symm ▸ hi)
      hconn

end Algorithm4

section ThreeBusCounterexample

/-- Three-bus radial feeder `Fin 3` with substation `slack = 0`, branch `0 := (1, 2)` and branch
`1 := (0, 1)` listed in child-before-parent order `[(1, 2), (0, 1)]`, strictly positive
resistances $R = 1 > 0$ and reactances $X = 1 > 0$ ($Z = 1 + \mathrm{i}$), nominal voltage
$V_{\mathrm{nom}} = 10$, zero substation demand $S_D(0) = 0$, and positive load demands
$S_D(1) = 6 + 6\mathrm{i}$ and $S_D(2) = 4 + 4\mathrm{i}$. -/
noncomputable def threeBusRadialNet : DistributionNetwork (Fin 3) (Fin 2) where
  sender := ![1, 0]
  receiver := ![2, 1]
  lineR := fun _ ↦ 1
  lineX := fun _ ↦ 1
  lineZ := fun _ ↦ Real.sqrt 2
  demandP := ![0, 6, 4]
  demandQ := ![0, 6, 4]
  minI := fun _ ↦ 0
  maxI := fun _ ↦ 10
  minV := fun _ ↦ 1
  maxV := fun _ ↦ 20

/-- Exact physical AC bus voltage profile $V^* = (10, 6, 4)$ on `threeBusRadialNet`. -/
noncomputable def threeBusRadialVoltages : Fin 3 → ℂ := ![10, 6, 4]

/-- Exact physical AC branch currents $I^*_{12} = 1 - \mathrm{i}$ (line `0`) and
$I^*_{01} = 2 - 2\mathrm{i}$ (line `1`) on `threeBusRadialNet`. -/
noncomputable def threeBusRadialCurrents : Fin 2 → ℂ := ![1 - Complex.I, 2 - 2 * Complex.I]

/-- Physical DistFlow allocation induced by `threeBusRadialVoltages` and `threeBusRadialCurrents`
with substation complex injection $S_0^s = 20 + 20\mathrm{i}$. -/
noncomputable def threeBusRadialAlloc : DistFlowAllocation (Fin 3) (Fin 2) :=
  distFlowOfPhasors threeBusRadialNet threeBusRadialVoltages threeBusRadialCurrents
    ![20 + 20 * Complex.I, 0, 0]

private lemma incomingLines_threeBus_zero : incomingLines threeBusRadialNet 0 = ∅ := by
  ext e; fin_cases e <;> simp [threeBusRadialNet]

private lemma incomingLines_threeBus_one : incomingLines threeBusRadialNet 1 = {1} := by
  ext e; fin_cases e <;> simp [threeBusRadialNet]

private lemma incomingLines_threeBus_two : incomingLines threeBusRadialNet 2 = {0} := by
  ext e; fin_cases e <;> simp [threeBusRadialNet]

private lemma outgoingLines_threeBus_zero : outgoingLines threeBusRadialNet 0 = {1} := by
  ext e; fin_cases e <;> simp [threeBusRadialNet]

private lemma outgoingLines_threeBus_one : outgoingLines threeBusRadialNet 1 = {0} := by
  ext e; fin_cases e <;> simp [threeBusRadialNet]

private lemma outgoingLines_threeBus_two : outgoingLines threeBusRadialNet 2 = ∅ := by
  ext e; fin_cases e <;> simp [threeBusRadialNet]

/-- **Physical Feasibility of the Three-Bus Radial Benchmark**: $V^* = (10, 6, 4)$ and
$I^* = (1 - \mathrm{i}, 2 - 2\mathrm{i})$ yield a genuine `IsDistFlowFeasible` solution
(`\label{FP:eq2}`–`\label{FP:eq7}`) on `threeBusRadialNet`. -/
theorem isDistFlowFeasible_threeBusRadialAlloc :
    IsDistFlowFeasible threeBusRadialNet threeBusRadialAlloc := by
  refine isDistFlowFeasible_distFlowOfPhasors_of_kcl
    (iSub := ![2 - 2 * Complex.I, 0, 0])
    (iLoad := ![0, 1 - Complex.I, 1 - Complex.I]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e; simp [threeBusRadialNet]; norm_num
  · intro e; fin_cases e <;>
      · simp only [threeBusRadialNet, threeBusRadialVoltages, threeBusRadialCurrents]
        norm_num [Complex.ext_iff]
  · intro b; fin_cases b
    · change (∑ e ∈ incomingLines threeBusRadialNet 0, threeBusRadialCurrents e) -
          (∑ e ∈ outgoingLines threeBusRadialNet 0, threeBusRadialCurrents e) +
          ![2 - 2 * Complex.I, 0, 0] 0 = ![0, 1 - Complex.I, 1 - Complex.I] 0
      rw [incomingLines_threeBus_zero, outgoingLines_threeBus_zero]
      simp only [Finset.sum_empty, Finset.sum_singleton, zero_sub, threeBusRadialCurrents,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      apply Complex.ext <;> norm_num
    · change (∑ e ∈ incomingLines threeBusRadialNet 1, threeBusRadialCurrents e) -
          (∑ e ∈ outgoingLines threeBusRadialNet 1, threeBusRadialCurrents e) +
          ![2 - 2 * Complex.I, 0, 0] 1 = ![0, 1 - Complex.I, 1 - Complex.I] 1
      rw [incomingLines_threeBus_one, outgoingLines_threeBus_one]
      simp only [Finset.sum_singleton, threeBusRadialCurrents, Matrix.cons_val_one,
        Matrix.cons_val_zero, add_zero]
      norm_num [Complex.ext_iff]
    · change (∑ e ∈ incomingLines threeBusRadialNet 2, threeBusRadialCurrents e) -
          (∑ e ∈ outgoingLines threeBusRadialNet 2, threeBusRadialCurrents e) +
          ![2 - 2 * Complex.I, 0, 0] 2 = ![0, 1 - Complex.I, 1 - Complex.I] 2
      rw [incomingLines_threeBus_two, outgoingLines_threeBus_two]
      simp [threeBusRadialCurrents]
  · intro b; fin_cases b
    · simp [threeBusRadialVoltages, threeBusRadialNet]
    · simp [threeBusRadialVoltages, threeBusRadialNet]; norm_num [Complex.ext_iff]
    · simp [threeBusRadialVoltages, threeBusRadialNet]; norm_num [Complex.ext_iff]
  · intro b; fin_cases b
    · simp [threeBusRadialVoltages]; norm_num [Complex.ext_iff]
    · simp [threeBusRadialVoltages]
    · simp [threeBusRadialVoltages]
  · intro e; fin_cases e
    · change 0 ≤ ‖(1 - Complex.I : ℂ)‖ ∧ ‖(1 - Complex.I : ℂ)‖ ≤ 10
      have hnorm : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        norm_num
      rw [hnorm]; exact ⟨Real.sqrt_nonneg 2, by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩
    · change 0 ≤ ‖(2 - 2 * Complex.I : ℂ)‖ ∧ ‖(2 - 2 * Complex.I : ℂ)‖ ≤ 10
      have hnorm : ‖(2 - 2 * Complex.I : ℂ)‖ = Real.sqrt 8 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        norm_num
      rw [hnorm]; exact ⟨Real.sqrt_nonneg 8, by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩
  · intro b; fin_cases b
    · change threeBusRadialNet.minV 0 ≤ ‖threeBusRadialVoltages 0‖ ∧
          ‖threeBusRadialVoltages 0‖ ≤ threeBusRadialNet.maxV 0
      have h : ‖threeBusRadialVoltages 0‖ = 10 := by
        simp [threeBusRadialVoltages]
      rw [h]; simp [threeBusRadialNet]; norm_num
    · change threeBusRadialNet.minV 1 ≤ ‖threeBusRadialVoltages 1‖ ∧
          ‖threeBusRadialVoltages 1‖ ≤ threeBusRadialNet.maxV 1
      have h : ‖threeBusRadialVoltages 1‖ = 6 := by
        simp [threeBusRadialVoltages]
      rw [h]; simp [threeBusRadialNet]; norm_num
    · change threeBusRadialNet.minV 2 ≤ ‖threeBusRadialVoltages 2‖ ∧
          ‖threeBusRadialVoltages 2‖ ≤ threeBusRadialNet.maxV 2
      have h : ‖threeBusRadialVoltages 2‖ = 4 := by
        simp [threeBusRadialVoltages]
      rw [h]; simp [threeBusRadialNet]; norm_num

/-- **Algorithm 4 Fixed-Point on Child-Before-Parent List `[(1, 2), (0, 1)]`**: running Algorithm 4
(`reorganizeBranches`) from substation `0 : Fin 3` leaves `[(1, 2), (0, 1)]` unchanged. -/
theorem reorganizeBranches_threeBus_unchanged :
    reorganizeBranches [(1, 2), (0, 1)] (0 : Fin 3) =
      ([(1, 2), (0, 1)], ({0, 1, 2} : Finset (Fin 3))) := by
  have hstep1 : reorganizeBranchStep ({0} : Finset (Fin 3)) (1, 2) = ((1, 2), {0}) := by
    simp [reorganizeBranchStep]
  have hstep2 : reorganizeBranchStep ({0} : Finset (Fin 3)) (0, 1) =
      ((0, 1), ({0, 1} : Finset (Fin 3))) := by
    simp [reorganizeBranchStep, Finset.pair_comm]
  have hpass1 : reorganizeBranchesPass [(1, 2), (0, 1)] ({0} : Finset (Fin 3)) =
      ([(1, 2), (0, 1)], ({0, 1} : Finset (Fin 3))) := by
    simp [reorganizeBranchesPass, hstep1, hstep2]
  have hstep1' : reorganizeBranchStep ({0, 1} : Finset (Fin 3)) (1, 2) =
      ((1, 2), ({0, 1, 2} : Finset (Fin 3))) := by
    simp only [reorganizeBranchStep]
    have hp : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
    simp only [hp]
    congr 1; exact Finset.ext fun y ↦ by fin_cases y <;> simp
  have hstep2' : reorganizeBranchStep ({0, 1, 2} : Finset (Fin 3)) (0, 1) =
      ((0, 1), ({0, 1, 2} : Finset (Fin 3))) := by
    simp [reorganizeBranchStep]
  have hpass2 : reorganizeBranchesPass [(1, 2), (0, 1)] ({0, 1} : Finset (Fin 3)) =
      ([(1, 2), (0, 1)], ({0, 1, 2} : Finset (Fin 3))) := by
    simp [reorganizeBranchesPass, hstep1', hstep2']
  change reorganizeBranchesPass
      (reorganizeBranchesPass [(1, 2), (0, 1)] ({0} : Finset (Fin 3))).1
      (reorganizeBranchesPass [(1, 2), (0, 1)] ({0} : Finset (Fin 3))).2 = _
  rw [hpass1, hpass2]

/-- **Section VI Algorithm 4 Discrepancy Counterexample**: when `threeBusRadialNet` is ordered as
`[(0 : Fin 2), 1]` (the unchanged Algorithm 4 output `[(1, 2), (0, 1)]`), evaluating Algorithm 3
(`bfsCost`) at the exact physical AC solution `x* = bfsLoadState 0 threeBusRadialVoltages` yields
`bfsCost ≥ 4 > 0` **for every initial buffer `vInit : Fin 3 → ℂ`**. -/
theorem threeBusRadial_bfsCost_pos_on_reorganizeBranches_output (vInit : Fin 3 → ℂ) :
    4 ≤ bfsCost threeBusRadialNet 0 10 [(0 : Fin 2), 1] vInit
        (bfsLoadState 0 threeBusRadialVoltages) ∧
      0 < bfsCost threeBusRadialNet 0 10 [(0 : Fin 2), 1] vInit
        (bfsLoadState 0 threeBusRadialVoltages) := by
  classical
  let xStar := bfsLoadState (0 : Fin 3) threeBusRadialVoltages
  have hvStar : bfsBusVoltage 10 xStar = threeBusRadialVoltages :=
    bfsBusVoltage_bfsLoadState (by simp [threeBusRadialVoltages])
  have hi0 : bfsNodalCurrent threeBusRadialNet threeBusRadialVoltages 0 = 0 := by
    simp [bfsComplexDemand_def, threeBusRadialNet]
  have hi1 : bfsNodalCurrent threeBusRadialNet threeBusRadialVoltages 1 = 1 - Complex.I := by
    rw [bfsNodalCurrent_def, bfsComplexDemand_def]
    simp only [threeBusRadialNet, threeBusRadialVoltages, Matrix.cons_val_one]
    apply Complex.ext <;> norm_num
  have hrev : [(0 : Fin 2), 1].reverse = [1, 0] := rfl
  have hstep1 :
      bfsBackwardStepSwitched threeBusRadialNet (fun _ ↦ 1)
        (bfsNodalCurrent threeBusRadialNet threeBusRadialVoltages, 0) 1 =
        (@Function.update (Fin 3) (fun _ ↦ ℂ) (Classical.decEq _)
          (bfsNodalCurrent threeBusRadialNet threeBusRadialVoltages) 0 (1 - Complex.I),
          @Function.update (Fin 2) (fun _ ↦ ℂ) (Classical.decEq _) 0 1 (1 - Complex.I)) := by
    rw [bfsBackwardStepSwitched_def]
    have hs1 : threeBusRadialNet.sender 1 = 0 := by decide
    have hr1 : threeBusRadialNet.receiver 1 = 1 := by decide
    dsimp only
    rw [hs1, hr1, hi0, hi1]
    simp only [Complex.ofReal_one, mul_one, zero_add]
  have hback_line1 :
      (bfsBackwardSweep threeBusRadialNet [(0 : Fin 2), 1] threeBusRadialVoltages).2 1 =
        1 - Complex.I := by
    rw [bfsBackwardSweep_def, bfsBackwardSweepFrom_def, bfsBackwardSweepSwitchedFrom_def, hrev,
      List.foldl_cons, hstep1, List.foldl_cons, List.foldl_nil,
      bfsBackwardStepSwitched_snd_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    simp
  have hforw1 :
      bfsForwardSweep threeBusRadialNet 0 10 [(0 : Fin 2), 1] vInit
        (bfsBackwardSweep threeBusRadialNet [(0 : Fin 2), 1] threeBusRadialVoltages).2 1 =
        10 - (1 + Complex.I) * (1 - Complex.I) := by
    rw [bfsForwardSweep_def, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have h0_ne : (0 : Fin 3) ≠ threeBusRadialNet.receiver 0 := by simp [threeBusRadialNet]
    have hs1 : threeBusRadialNet.sender 1 = 0 := by simp [threeBusRadialNet]
    have hr1 : threeBusRadialNet.receiver 1 = 1 := by simp [threeBusRadialNet]
    have hstep0 :
        bfsForwardStep threeBusRadialNet
            (bfsBackwardSweep threeBusRadialNet [(0 : Fin 2), 1] threeBusRadialVoltages).2
            (@Function.update (Fin 3) (fun _ ↦ ℂ) (Classical.decEq _) vInit 0 10) 0 0 = 10 := by
      rw [bfsForwardStep_of_ne _ _ _ _ h0_ne]
      simp
    have hforw_eq :
        bfsForwardStep threeBusRadialNet
            (bfsBackwardSweep threeBusRadialNet [(0 : Fin 2), 1] threeBusRadialVoltages).2
            (bfsForwardStep threeBusRadialNet
              (bfsBackwardSweep threeBusRadialNet [(0 : Fin 2), 1] threeBusRadialVoltages).2
              (@Function.update (Fin 3) (fun _ ↦ ℂ) (Classical.decEq _) vInit 0 10) 0) 1 1 =
          10 - bfsBranchImpedance threeBusRadialNet 1 * (1 - Complex.I) := by
      rw [← hr1, bfsForwardStep_receiver, hs1, hstep0, hback_line1]
    exact hforw_eq.trans (by simp [bfsBranchImpedance_def, threeBusRadialNet])
  have hres1 :
      bfsVoltageResidual threeBusRadialNet 0 10 [(0 : Fin 2), 1] vInit
        threeBusRadialVoltages 1 = 2 := by
    rw [bfsVoltageResidual_def, hforw1]
    simp only [threeBusRadialVoltages, Matrix.cons_val_one]
    apply Complex.ext <;> norm_num
  have hcost_ge : 4 ≤ bfsCost threeBusRadialNet 0 10 [(0 : Fin 2), 1] vInit xStar := by
    rw [bfsCost_eq_sum_re_sq_add_im_sq]
    let f : Fin 3 → ℝ := fun b ↦
      (bfsVoltageResidual threeBusRadialNet 0 10 [(0 : Fin 2), 1] vInit
        (bfsBusVoltage 10 xStar) b).re ^ 2 +
      (bfsVoltageResidual threeBusRadialNet 0 10 [(0 : Fin 2), 1] vInit
        (bfsBusVoltage 10 xStar) b).im ^ 2
    have hterm : f 1 ≤ ∑ b : Fin 3, f b :=
      Finset.single_le_sum (fun b _ ↦ by positivity) (Finset.mem_univ (1 : Fin 3))
    change f 1 ≤ ∑ b : Fin 3, f b at hterm
    have hf1 : f 1 = 4 := by
      dsimp [f]; rw [hvStar, hres1]; norm_num
    linarith
  exact ⟨hcost_ge, lt_of_lt_of_le (by norm_num) hcost_ge⟩

end ThreeBusCounterexample

section RepairedTopologicalReorganization

variable {B : Type*}

/-- Repaired topological branch reorganization: given remaining edge list `rem`, accessible bus
set `subAux`, and accumulated ordered list `acc`, repeatedly picks the first branch in `rem` with
exactly one endpoint in `subAux` (swapping `(u, v)` to `(v, u)` if `v ∈ subAux ∧ u ∉ subAux`)
and appends the oriented branch at the step its receiver enters `subAux`. -/
def reorganizeBranchesTopologicalAux [DecidableEq B]
    (rem : List (B × B)) (subAux : Finset B) (acc : List (B × B)) :
    List (B × B) × Finset B :=
  match _hfind : rem.find? (fun br ↦ (br.1 ∈ subAux ∧ br.2 ∉ subAux) ∨
      (br.2 ∈ subAux ∧ br.1 ∉ subAux)) with
  | none => (acc, subAux)
  | some br =>
    let br' : B × B := if br.2 ∈ subAux ∧ br.1 ∉ subAux then (br.2, br.1) else br
    let rem' := rem.erase br
    reorganizeBranchesTopologicalAux rem' (insert br'.2 subAux) (acc ++ [br'])
termination_by rem.length
decreasing_by
  have hmem : br ∈ rem := List.mem_of_find?_eq_some _hfind
  exact List.length_erase_of_mem hmem ▸ Nat.pred_lt (List.length_pos_of_mem hmem).ne'

/-- Repaired topological branch reorganization starting from substation `sub : B`. -/
def reorganizeBranchesTopological [DecidableEq B] (branches : List (B × B)) (sub : B) :
    List (B × B) × Finset B :=
  reorganizeBranchesTopologicalAux branches {sub} []

private inductive IsPairSweepOrder (sub : B) : List (B × B) → Finset B → Prop
  | nil : IsPairSweepOrder sub [] {sub}
  | snoc {acc : List (B × B)} {vis : Finset B} {br' : B × B} :
      IsPairSweepOrder sub acc vis →
      br'.1 ∈ vis →
      br'.2 ∉ vis →
      IsPairSweepOrder sub (acc ++ [br']) (by classical exact insert br'.2 vis)

private lemma reorganizeBranchesTopologicalAux_pairOrder [DecidableEq B] (sub : B) :
    ∀ (n : ℕ) (rem : List (B × B)) (subAux : Finset B) (acc : List (B × B)),
      rem.length ≤ n → IsPairSweepOrder sub acc subAux →
      let res := reorganizeBranchesTopologicalAux rem subAux acc
      IsPairSweepOrder sub res.1 res.2 := by
  intro n; induction n with
  | zero =>
    intro rem subAux acc hlen hpair
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil; rw [reorganizeBranchesTopologicalAux]; simp only [List.find?_nil]; exact hpair
  | succ m ih =>
    intro rem subAux acc hlen hpair
    rw [reorganizeBranchesTopologicalAux]
    split
    · exact hpair
    · rename_i br hfind
      let br' : B × B := if br.2 ∈ subAux ∧ br.1 ∉ subAux then (br.2, br.1) else br
      have hpred := List.find?_some hfind; simp only [decide_eq_true_eq] at hpred
      have h1 : br'.1 ∈ subAux ∧ br'.2 ∉ subAux := by
        dsimp [br']; split_ifs with hs
        · exact hs
        · exact hpred.resolve_right hs
      have hmem : br ∈ rem := List.mem_of_find?_eq_some hfind
      have hlen' : (rem.erase br).length ≤ m := by
        rw [List.length_erase_of_mem hmem]
        have hpos : 0 < rem.length := List.length_pos_of_mem hmem; omega
      have hsnoc : IsPairSweepOrder sub (acc ++ [br']) (insert br'.2 subAux) := by
        convert IsPairSweepOrder.snoc hpair h1.1 h1.2
      exact ih (rem.erase br) (insert br'.2 subAux) (acc ++ [br']) hlen' hsnoc

private theorem isRadialSweepOrder_of_isPairSweepOrder {L : Type*}
    (net : DistributionNetwork B L) (sub : B) :
    ∀ {pairs : List (B × B)} {vis : Finset B},
      IsPairSweepOrder sub pairs vis →
      ∀ (order : List L),
        order.map (fun e ↦ (net.sender e, net.receiver e)) = pairs →
        IsRadialSweepOrder net sub order vis := by
  classical intro pairs vis hpair; induction hpair with
  | nil =>
    intro order hmap; have hnil : order = [] := List.map_eq_nil_iff.mp hmap
    subst hnil; exact IsRadialSweepOrder.nil
  | @snoc acc vis' br' hprev hsend hrecv ih =>
    intro order hmap; cases order using List.reverseRecOn with
    | nil => simp at hmap
    | append_singleton ord elast =>
      rw [List.map_append, List.map_singleton] at hmap
      have hlen2 : (ord.map (fun e ↦ (net.sender e, net.receiver e))).length = acc.length := by
        have hl := congrArg List.length hmap
        simp only [List.length_append, List.length_singleton] at hl; omega
      obtain ⟨hord_map, helast_eq⟩ := List.append_inj hmap hlen2
      simp only [List.cons.injEq, and_true] at helast_eq
      have hprev_rad := ih ord hord_map
      have hs_eq : net.sender elast = br'.1 := congrArg Prod.fst helast_eq
      have hr_eq : net.receiver elast = br'.2 := congrArg Prod.snd helast_eq
      have hnot_mem : elast ∉ ord := fun hm ↦
        hrecv (hr_eq ▸ (hprev_rad.endpoints_mem hm).2)
      rw [← hr_eq]
      exact IsRadialSweepOrder.snoc hprev_rad hnot_mem (hs_eq ▸ hsend) (hr_eq ▸ hrecv)

/-- **Topological Radial Sweep Theorem for `reorganizeBranchesTopological`**: on any distribution
network `net : DistributionNetwork B L`, any list `order : List L` whose directed branch pairs
`(net.sender e, net.receiver e)` reproduce `(reorganizeBranchesTopological branches sub).1`
satisfies `IsRadialSweepOrder net sub order (reorganizeBranchesTopological branches sub).2`. -/
theorem isRadialSweepOrder_of_reorganizeBranchesTopological [DecidableEq B] {L : Type*}
    (net : DistributionNetwork B L) (branches : List (B × B)) (sub : B) (order : List L)
    (hmatch : order.map (fun e ↦ (net.sender e, net.receiver e)) =
      (reorganizeBranchesTopological branches sub).1) :
    IsRadialSweepOrder net sub order (reorganizeBranchesTopological branches sub).2 :=
  isRadialSweepOrder_of_isPairSweepOrder net sub
    (reorganizeBranchesTopologicalAux_pairOrder sub branches.length branches {sub} [] le_rfl
      IsPairSweepOrder.nil)
    order hmatch

/-- Concrete parent-before-child topological reorganization of the 3-bus feeder input
`[(1, 2), (0, 1)]`: `reorganizeBranchesTopological` outputs `[(0, 1), (1, 2)]` with visited set
`{0, 1, 2}`. -/
theorem reorganizeBranchesTopological_threeBus :
    reorganizeBranchesTopological [(1, 2), (0, 1)] (0 : Fin 3) =
      ([(0, 1), (1, 2)], ({0, 1, 2} : Finset (Fin 3))) := by
  have hstep1 : reorganizeBranchesTopologicalAux ([(1, 2), (0, 1)] : List (Fin 3 × Fin 3))
      ({0} : Finset (Fin 3)) [] =
      reorganizeBranchesTopologicalAux [(1, 2)] ({0, 1} : Finset (Fin 3)) [(0, 1)] := by
    rw [reorganizeBranchesTopologicalAux]
    have hfind1 : List.find? (fun br : Fin 3 × Fin 3 ↦
        decide ((br.1 ∈ ({0} : Finset (Fin 3)) ∧ br.2 ∉ ({0} : Finset (Fin 3))) ∨
          (br.2 ∈ ({0} : Finset (Fin 3)) ∧ br.1 ∉ ({0} : Finset (Fin 3)))))
        [(1, 2), (0, 1)] = some (0, 1) := by decide
    split
    · rename_i heq; exact False.elim (by cases heq.symm.trans hfind1)
    · rename_i br heq
      have hbr : br = (0, 1) := Option.some.inj (heq.symm.trans hfind1)
      subst hbr
      have hc : ¬ ((1 : Fin 3) ∈ ({0} : Finset (Fin 3)) ∧
          (0 : Fin 3) ∉ ({0} : Finset (Fin 3))) := by decide
      have her : ([(1, 2), (0, 1)] : List (Fin 3 × Fin 3)).erase (0, 1) = [(1, 2)] := by decide
      have hins : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
      dsimp only
      simp only [hc, ↓reduceIte, her]
      have hset : ({(0, 1).2, 0} : Finset (Fin 3)) = {0, 1} := by decide
      rw [hset]
      simp
  have hstep2 : reorganizeBranchesTopologicalAux ([(1, 2)] : List (Fin 3 × Fin 3))
      ({0, 1} : Finset (Fin 3)) [(0, 1)] =
      reorganizeBranchesTopologicalAux [] ({0, 1, 2} : Finset (Fin 3)) [(0, 1), (1, 2)] := by
    rw [reorganizeBranchesTopologicalAux]
    have hfind2 : List.find? (fun br : Fin 3 × Fin 3 ↦
        decide ((br.1 ∈ ({0, 1} : Finset (Fin 3)) ∧ br.2 ∉ ({0, 1} : Finset (Fin 3))) ∨
          (br.2 ∈ ({0, 1} : Finset (Fin 3)) ∧ br.1 ∉ ({0, 1} : Finset (Fin 3)))))
        [(1, 2)] = some (1, 2) := by decide
    split
    · rename_i heq; exact False.elim (by cases heq.symm.trans hfind2)
    · rename_i br heq
      have hbr : br = (1, 2) := Option.some.inj (heq.symm.trans hfind2)
      subst hbr
      have hc : ¬ ((2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) ∧
          (1 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) := by decide
      have her : ([(1, 2)] : List (Fin 3 × Fin 3)).erase (1, 2) = [] := by decide
      dsimp only
      simp only [hc, ↓reduceIte, her]
      have hset : ({(1, 2).2, 0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [hset]
      simp
  have hstep3 : reorganizeBranchesTopologicalAux ([] : List (Fin 3 × Fin 3))
      ({0, 1, 2} : Finset (Fin 3)) [(0, 1), (1, 2)] =
      ([(0, 1), (1, 2)], ({0, 1, 2} : Finset (Fin 3))) := by
    rw [reorganizeBranchesTopologicalAux]; simp
  rw [reorganizeBranchesTopological, hstep1, hstep2, hstep3]

/-- The topological branch order `[1, 0]` (corresponding to `[(0, 1), (1, 2)]` produced by
`reorganizeBranchesTopological`) is a genuine `IsSpanningRadialOrder` on `threeBusRadialNet`
rooted at substation `0`. -/
theorem isSpanningRadialOrder_threeBusRadialNet_topological :
    IsSpanningRadialOrder threeBusRadialNet 0 [(1 : Fin 2), 0] := by
  classical
  have hmatch : [(1 : Fin 2), 0].map (fun e ↦ (threeBusRadialNet.sender e,
      threeBusRadialNet.receiver e)) =
      (reorganizeBranchesTopological [(1, 2), (0, 1)] (0 : Fin 3)).1 := by
    rw [reorganizeBranchesTopological_threeBus]; simp [threeBusRadialNet]
  have hrad := isRadialSweepOrder_of_reorganizeBranchesTopological
    threeBusRadialNet [(1, 2), (0, 1)] 0 [(1 : Fin 2), 0] hmatch
  rw [reorganizeBranchesTopological_threeBus] at hrad
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by ext x; fin_cases x <;> decide
  rw [huniv] at hrad
  exact ⟨hrad, fun e ↦ by fin_cases e <;> simp⟩

/-- **Exact Recovery Under Repaired Topological Reorganization**: evaluating Algorithm 3 (`bfsCost`)
on the repaired topological order `[1, 0]` (`[(0, 1), (1, 2)]`) at `x* = bfsLoadState 0 V*`
achieves exact `bfsCost = 0` for every initial buffer `vInit : Fin 3 → ℂ`. -/
theorem threeBusRadial_bfsCost_eq_zero_on_topological_order (vInit : Fin 3 → ℂ) :
    bfsCost threeBusRadialNet 0 10 [(1 : Fin 2), 0] vInit
        (bfsLoadState 0 threeBusRadialVoltages) = 0 := by
  refine (bfsCost_eq_zero_of_acPhasor_solution
    (iLoad := ![0, 1 - Complex.I, 1 - Complex.I])
    (iLine := threeBusRadialCurrents)
    isSpanningRadialOrder_threeBusRadialNet_topological
    (by simp [threeBusRadialVoltages])
    (fun b ↦ by fin_cases b <;> simp [threeBusRadialVoltages])
    ?_ ?_ ?_ vInit).2.2
  · intro e; fin_cases e <;>
      · simp only [threeBusRadialNet, threeBusRadialVoltages, threeBusRadialCurrents,
          bfsBranchImpedance_def]
        norm_num [Complex.ext_iff]
  · intro b hb; fin_cases b
    · exact False.elim (hb rfl)
    · change (∑ e ∈ incomingLines threeBusRadialNet 1, threeBusRadialCurrents e) -
          (∑ e ∈ outgoingLines threeBusRadialNet 1, threeBusRadialCurrents e) =
          ![0, 1 - Complex.I, 1 - Complex.I] 1
      rw [incomingLines_threeBus_one, outgoingLines_threeBus_one]
      simp only [Finset.sum_singleton, threeBusRadialCurrents, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      norm_num [Complex.ext_iff]
    · change (∑ e ∈ incomingLines threeBusRadialNet 2, threeBusRadialCurrents e) -
          (∑ e ∈ outgoingLines threeBusRadialNet 2, threeBusRadialCurrents e) =
          ![0, 1 - Complex.I, 1 - Complex.I] 2
      rw [incomingLines_threeBus_two, outgoingLines_threeBus_two]
      simp [threeBusRadialCurrents]
  · intro b hb; fin_cases b
    · exact False.elim (hb rfl)
    · change threeBusRadialVoltages 1 * star (![0, 1 - Complex.I, 1 - Complex.I] 1) =
          bfsComplexDemand threeBusRadialNet 1
      simp [threeBusRadialVoltages, bfsComplexDemand_def, threeBusRadialNet, Complex.ext_iff]
    · change threeBusRadialVoltages 2 * star (![0, 1 - Complex.I, 1 - Complex.I] 2) =
          bfsComplexDemand threeBusRadialNet 2
      simp [threeBusRadialVoltages, bfsComplexDemand_def, threeBusRadialNet, Complex.ext_iff]

end RepairedTopologicalReorganization

end Papers.«arxiv_2507_06883».PowerFlow
