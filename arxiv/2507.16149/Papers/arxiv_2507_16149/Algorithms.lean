module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Münch, Stephen Raach, "An Exact
   Solver for Submodular Knapsack Problems", arXiv:2507.16149v1, https://arxiv.org/abs/2507.16149.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.TypeTags
public import Papers.arxiv_2507_16149.Accelerations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style

/-!
# Exactness of the Branch-and-Bound Solvers

This module formalizes and proves exactness (`= inst.optValue`) for all six branch-and-bound
solvers from Sections 2 and 3 of Sabine Münch and Stephen Raach, *An Exact Solver for
Maximizing a Submodular Function Subject to a Knapsack Constraint* (`arXiv:2507.16149v1`):

- **Algorithm 1** (`alg1`, `alg1_exact`, `main.tex:240-262`): basic branch-and-bound with
  `FKV` pruning and greedy candidate ordering.
- **Algorithm 1⁺** (`alg1Plus`, `alg1Plus_exact`, `main.tex:296-324`): enhanced pruning via
  the exact binary knapsack value `KV`.
- **Lazy Evaluations `LE`** (`algLE`, `algLE_exact`, `main.tex:415-418`): `LV` pruning,
  average decision rule, and `u_S`-greedy candidate ordering.
- **Early Pruning `EP`** (`algEP`, `algEP_exact`, `main.tex:505-513`): iterative insertion
  into greedy order w.r.t. `S` from the parent greedy order w.r.t. `S^P`, with early pruning
  (Line `8^EP`) and early no-pruning break (Line `9^EP`).
- **Candidate Reduction `CR`** (`algCR`, `algCR_exact`, `main.tex:566-569`): reduced pruning
  `FKV(S, C(S) \ R(S^P)) ≤ s*` (Line `4^CR`) and child filtering `c_i ∉ R(S)` (Line `7^CR`).
- **Combined `LE+CR`** (`algLECR`, `algLECR_exact`, `main.tex:580`): lazy upper bounds
  combined with candidate reduction.

## Main definitions

- `BnBSpec`, `bnbSearchNode`, `bnbMain`: unified depth-first branch-and-bound framework
  matching the recursive structure of `SearchNode` (`main.tex:248-262`, initialized at
  `s* = -∞`, represented as `⊥ : WithBot ℝ`).
- `earlyPruningLoop`: iterative loop implementing Lines `4^EP`–`10^EP` (`main.tex:505-513`).
- `alg1`, `alg1Plus`, `algLE`, `algEP`, `algCR`, `algLECR`.

## Main results

- `bnbMain_exact`: master exactness theorem for any sound `BnBSpec`.
- `alg1_exact`, `alg1Plus_exact`, `algLE_exact`, `algEP_exact`, `algCR_exact`, `algLECR_exact`.
-/

public section

namespace Papers.arxiv_2507_16149

/-- Children-loop combinator iterating over an ordered candidate list `rem` with strict
cardinality decrease on each suffix `cs.toFinset`. -/
def runChildren {ι : Type*} [DecidableEq ι] (C : Finset ι)
    (step : (c : ι) → c ∈ C → (C' : Finset ι) → C'.card < C.card → ℝ → ℝ) :
    (rem : List ι) → rem.toFinset ⊆ C → rem.Nodup → ℝ → ℝ
  | [], _, _, acc => acc
  | c :: cs, hsub, hnd, acc =>
    have hcC : c ∈ C := hsub (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hc_not_cs : c ∉ cs := (List.nodup_cons.mp hnd).1
    have hcs_sub_erase : cs.toFinset ⊆ C.erase c := by
      intro y hy
      have hy_cs : y ∈ cs := List.mem_toFinset.mp hy
      have hne : y ≠ c := fun hEq ↦ hc_not_cs (hEq ▸ hy_cs)
      exact Finset.mem_erase.mpr ⟨hne, hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem c hy_cs))⟩
    have hcs_sub : cs.toFinset ⊆ C := hcs_sub_erase.trans (Finset.erase_subset c C)
    have hcard : cs.toFinset.card < C.card :=
      (Finset.card_le_card hcs_sub_erase).trans_lt (Finset.card_erase_lt_of_mem hcC)
    let acc' := step c hcC cs.toFinset hcard acc
    runChildren C step cs hcs_sub (List.nodup_cons.mp hnd).2 acc'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Generic Depth-First Branch-and-Bound Framework -/

section GenericBnB

/-- Root candidate set `{ c ∈ I | w_c ≤ B }` of feasible singletons. -/
noncomputable def rootCandidates (inst : SKMInstance ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun c ↦ inst.IsFeasible {c}

/-- Operational specification of a depth-first branch-and-bound solver for `inst : SKMInstance ι`
with auxiliary node state of type `σ`. -/
structure BnBSpec (inst : SKMInstance ι) (σ : Type*) where
  /-- Initial auxiliary state at the root `∅`. -/
  initState : σ
  /-- Pruning test (Line 4 of `SearchNode`). -/
  prune : Finset ι → Finset ι → ℝ → σ → Bool
  /-- Candidate ordering (Line 5 of `SearchNode`). -/
  order : Finset ι → Finset ι → ℝ → σ → List ι
  /-- Child skip predicate (Line 7 of `SearchNode`; `false` unless candidate reduction skips). -/
  skipChild : Finset ι → Finset ι → ℝ → σ → ι → Bool
  /-- State transition when descending from `(S, C, s1, st)` to child `insert c S` with
  candidate set `C'` and current best value `sChild`. -/
  childState : Finset ι → Finset ι → ℝ → σ → ι → Finset ι → ℝ → σ
  /-- `order` returns a duplicate-free list. -/
  order_nodup : ∀ S C s1 st, (order S C s1 st).Nodup
  /-- `order` returns a permutation of `C`. -/
  order_toFinset : ∀ S C s1 st, (order S C s1 st).toFinset = C

/-- Soundness of a branch-and-bound specification `spec` with respect to a node invariant
`Inv : Finset ι → Finset ι → ℝ → σ → Prop`. -/
def BnBSpec.IsSound {inst : SKMInstance ι} {σ : Type*} (spec : BnBSpec inst σ)
    (Inv : Finset ι → Finset ι → ℝ → σ → Prop) : Prop :=
  Inv ∅ (rootCandidates inst) (inst.val ∅) spec.initState ∧
  (∀ ⦃S C : Finset ι⦄ ⦃s1 : ℝ⦄ ⦃st : σ⦄,
    inst.IsFeasible S → Disjoint S C → (∀ c ∈ C, inst.IsFeasible (insert c S)) →
    Inv S C s1 st → spec.prune S C s1 st = true →
    ∀ ⦃X : Finset ι⦄, X ⊆ C → inst.setWeight X ≤ inst.budget - inst.setWeight S →
      inst.val (S ∪ X) ≤ s1) ∧
  (∀ ⦃S C : Finset ι⦄ ⦃s1 : ℝ⦄ ⦃st : σ⦄ ⦃c : ι⦄,
    inst.IsFeasible S → Disjoint S C → (∀ x ∈ C, inst.IsFeasible (insert x S)) →
    Inv S C s1 st → c ∈ C → spec.skipChild S C s1 st c = true →
    ∀ ⦃X : Finset ι⦄, X ⊆ C.erase c →
      inst.setWeight X ≤ inst.budget - inst.setWeight (insert c S) →
      inst.val (insert c S ∪ X) ≤ s1) ∧
  (∀ ⦃S C C' : Finset ι⦄ ⦃s1 sChild : ℝ⦄ ⦃st : σ⦄ ⦃c : ι⦄,
    inst.IsFeasible S → Disjoint S C → (∀ x ∈ C, inst.IsFeasible (insert x S)) →
    Inv S C s1 st → c ∈ C → C' ⊆ C.erase c →
    (∀ y ∈ C', inst.IsFeasible (insert y (insert c S))) →
    s1 ≤ sChild →
    Inv (insert c S) C' sChild (spec.childState S C s1 st c C' sChild))

/-- Update `s* ← max { s*, f(S) }` from `s* : WithBot ℝ` (Line 2 of `SearchNode`,
`main.tex:249`). -/
def updateBest (sStar : WithBot ℝ) (val : ℝ) : ℝ :=
  match sStar with
  | ⊥ => val
  | (r : ℝ) => max r val

/-- Recursive `SearchNode` body on `(S, C, sStar, st)` (`main.tex:248-257`). -/
noncomputable def bnbSearchNode {inst : SKMInstance ι} {σ : Type*}
    (spec : BnBSpec inst σ) (S C : Finset ι) (sStar : WithBot ℝ) (st : σ) : ℝ :=
  let s1 := updateBest sStar (inst.val S)
  if C = ∅ then s1
  else if spec.prune S C s1 st then s1
  else
    let l := spec.order S C s1 st
    have hsub : l.toFinset ⊆ C := (spec.order_toFinset S C s1 st).subset
    have hnd : l.Nodup := spec.order_nodup S C s1 st
    runChildren C
      (fun c _ rem _ acc ↦
        @ite _ (inst.IsFeasible (insert c S) ∧ spec.skipChild S C s1 st c = false)
          (Classical.propDecidable _)
          (let C' :=
            @Finset.filter _ (fun y ↦ inst.IsFeasible (insert y (insert c S)))
              (fun _ ↦ Classical.propDecidable _) rem
          let sChild := max acc (inst.val (insert c S))
          bnbSearchNode spec (insert c S) C' (acc : WithBot ℝ)
            (spec.childState S C s1 st c C' sChild))
          acc)
      l hsub hnd s1
termination_by C.card
decreasing_by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (by assumption)

/-- Top-level `Main` driver initializing `s* ← -∞` (`⊥ : WithBot ℝ`) and invoking
`SearchNode(∅)` (`main.tex:259-261`). -/
noncomputable def bnbMain {inst : SKMInstance ι} {σ : Type*} (spec : BnBSpec inst σ) : ℝ :=
  bnbSearchNode spec ∅ (rootCandidates inst) ⊥ spec.initState

private theorem bnbSearchNode_bounds {inst : SKMInstance ι} {σ : Type*}
    (spec : BnBSpec inst σ) (Inv : Finset ι → Finset ι → ℝ → σ → Prop)
    (hsound : spec.IsSound Inv) :
    ∀ (n : ℕ) (S C : Finset ι) (sStar : WithBot ℝ) (st : σ),
      C.card = n →
      inst.IsFeasible S → Disjoint S C → (∀ c ∈ C, inst.IsFeasible (insert c S)) →
      updateBest sStar (inst.val S) ≤ inst.optValue →
      Inv S C (updateBest sStar (inst.val S)) st →
      updateBest sStar (inst.val S) ≤ bnbSearchNode spec S C sStar st ∧
      bnbSearchNode spec S C sStar st ≤ inst.optValue ∧
      (∀ X : Finset ι, X ⊆ C → inst.setWeight X ≤ inst.budget - inst.setWeight S →
        inst.val (S ∪ X) ≤ bnbSearchNode spec S C sStar st) := by
  obtain ⟨_, hprune_sound, hskipChild_sound, hchildState_inv⟩ := hsound
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S C sStar st hcard hS hdisj hCfeas hs1_le hinv
    classical
    rw [bnbSearchNode]
    set s1 := updateBest sStar (inst.val S)
    have hvalS_le_s1 : inst.val S ≤ s1 := by
      cases sStar with
      | bot => exact le_rfl
      | coe r => exact le_max_right r (inst.val S)
    by_cases hCempty : C = ∅
    · dsimp only
      simp only [hCempty, ↓reduceIte]
      refine ⟨le_rfl, hs1_le, fun X hXsub _ ↦ ?_⟩
      have hX0 : X = ∅ := Finset.subset_empty.mp (hCempty ▸ hXsub)
      rw [hX0, Finset.union_empty]
      exact hvalS_le_s1
    · dsimp only
      simp only [hCempty, ↓reduceIte]
      by_cases hpr : spec.prune S C s1 st = true
      · simp only [s1] at hpr
        simp only [hpr]
        exact ⟨le_rfl, hs1_le, fun X hXsub hXwt ↦
          hprune_sound hS hdisj hCfeas hinv hpr hXsub hXwt⟩
      · simp only [s1] at hpr
        simp only [hpr]
        set l := spec.order S C s1 st
        set step : (c : ι) → c ∈ C → (C' : Finset ι) → C'.card < C.card → ℝ → ℝ :=
          fun c _ rem _ acc ↦
            @ite _ (inst.IsFeasible (insert c S) ∧ spec.skipChild S C s1 st c = false)
              (Classical.propDecidable _)
              (let C' :=
                @Finset.filter _ (fun y ↦ inst.IsFeasible (insert y (insert c S)))
                  (fun _ ↦ Classical.propDecidable _) rem
              let sChild := max acc (inst.val (insert c S))
              bnbSearchNode spec (insert c S) C' (acc : WithBot ℝ)
                (spec.childState S C s1 st c C' sChild))
              acc
        have hstep_props : ∀ (c : ι) (hc : c ∈ C) (rem : Finset ι) (hrem_sub : rem ⊆ C.erase c)
            (hlt : rem.card < C.card) (acc : ℝ),
            s1 ≤ acc → acc ≤ inst.optValue →
            acc ≤ step c hc rem hlt acc ∧ step c hc rem hlt acc ≤ inst.optValue := by
          intro c hc rem hrem_sub hlt acc hs1_acc hacc_le
          dsimp only [step]
          split_ifs with hcond
          · obtain ⟨hS'feas, _⟩ := hcond
            set C' :=
              @Finset.filter _ (fun y ↦ inst.IsFeasible (insert y (insert c S)))
                (fun _ ↦ Classical.propDecidable _) rem
            have hC'_sub_rem : C' ⊆ rem := Finset.filter_subset _ _
            have hC'_sub_erase : C' ⊆ C.erase c := hC'_sub_rem.trans hrem_sub
            have hC'_card : C'.card < n :=
              hcard ▸ (Finset.card_le_card hC'_sub_rem).trans_lt hlt
            have hdisj' : Disjoint (insert c S) C' := by
              refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
              · intro hcC'; exact (Finset.mem_erase.mp (hC'_sub_erase hcC')).1 rfl
              · exact Finset.disjoint_of_subset_right
                  (hC'_sub_erase.trans (Finset.erase_subset c C)) hdisj
            have hC'feas : ∀ y ∈ C', inst.IsFeasible (insert y (insert c S)) :=
              fun y hy ↦ (Finset.mem_filter.mp hy).2
            have hsChild_eq : updateBest (acc : WithBot ℝ) (inst.val (insert c S)) =
                max acc (inst.val (insert c S)) := rfl
            have hsChild_le : max acc (inst.val (insert c S)) ≤ inst.optValue :=
              max_le hacc_le (inst.val_le_optValue hS'feas)
            have hsChild_ge : s1 ≤ max acc (inst.val (insert c S)) :=
              hs1_acc.trans (le_max_left _ _)
            have hinv' := hchildState_inv hS hdisj hCfeas hinv hc hC'_sub_erase hC'feas
              hsChild_ge
            have hrec := ih C'.card hC'_card (insert c S) C' (acc : WithBot ℝ)
              (spec.childState S C s1 st c C' (max acc (inst.val (insert c S))))
              rfl hS'feas hdisj' hC'feas (hsChild_eq ▸ hsChild_le) (hsChild_eq ▸ hinv')
            exact ⟨(le_max_left _ _).trans (hsChild_eq ▸ hrec.1), hrec.2.1⟩
          · exact ⟨le_rfl, hacc_le⟩
        -- Prove monotonicity and upper bound along any suffix of `l`
        have hrun_mono_ub : ∀ (rem : List ι) (hsub : rem.toFinset ⊆ C) (hnd : rem.Nodup)
            (acc : ℝ), s1 ≤ acc → acc ≤ inst.optValue →
            acc ≤ runChildren C step rem hsub hnd acc ∧
              runChildren C step rem hsub hnd acc ≤ inst.optValue := by
          intro rem
          induction rem with
          | nil => intro _ _ acc _ hacc; exact ⟨le_rfl, hacc⟩
          | cons c cs ihrem =>
            intro hsub hnd acc hs1_acc hacc_le
            have hcC : c ∈ C := hsub (List.mem_toFinset.mpr (List.mem_cons_self ..))
            have hc_not_cs : c ∉ cs := (List.nodup_cons.mp hnd).1
            have hcs_erase : cs.toFinset ⊆ C.erase c := by
              intro y hy
              have hy_cs := List.mem_toFinset.mp hy
              exact Finset.mem_erase.mpr
                ⟨fun hEq ↦ hc_not_cs (hEq ▸ hy_cs),
                  hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem c hy_cs))⟩
            have hcs_sub : cs.toFinset ⊆ C := hcs_erase.trans (Finset.erase_subset c C)
            have hcs_lt : cs.toFinset.card < C.card :=
              (Finset.card_le_card hcs_erase).trans_lt (Finset.card_erase_lt_of_mem hcC)
            have h1 := hstep_props c hcC cs.toFinset hcs_erase hcs_lt acc hs1_acc hacc_le
            have h2 := ihrem hcs_sub (List.nodup_cons.mp hnd).2 (step c hcC cs.toFinset hcs_lt acc)
              (hs1_acc.trans h1.1) h1.2
            exact ⟨h1.1.trans h2.1, h2.2⟩
        have hmain_mu := hrun_mono_ub l (spec.order_toFinset S C s1 st).subset
          (spec.order_nodup S C s1 st) s1 le_rfl hs1_le
        refine ⟨hmain_mu.1, hmain_mu.2, fun X hXsub hXwt ↦ ?_⟩
        by_cases hXne : X.Nonempty
        · have hXsub_l : X ⊆ l.toFinset := by
            rwa [spec.order_toFinset S C s1 st]
          have hrun_complete : ∀ (rem : List ι) (hsub : rem.toFinset ⊆ C) (hnd : rem.Nodup)
              (acc : ℝ), s1 ≤ acc → acc ≤ inst.optValue → X ⊆ rem.toFinset →
              inst.val (S ∪ X) ≤ runChildren C step rem hsub hnd acc := by
            intro rem
            induction rem with
            | nil =>
              intro _ _ _ _ _ hXempty
              obtain ⟨x, hx⟩ := hXne
              exact absurd (hXempty hx) (by simp)
            | cons c cs ihrem =>
              intro hsub hnd acc hs1_acc hacc_le hXrem
              have hcC : c ∈ C := hsub (List.mem_toFinset.mpr (List.mem_cons_self ..))
              have hc_not_cs : c ∉ cs := (List.nodup_cons.mp hnd).1
              have hcs_erase : cs.toFinset ⊆ C.erase c := by
                intro y hy
                have hy_cs := List.mem_toFinset.mp hy
                exact Finset.mem_erase.mpr
                  ⟨fun hEq ↦ hc_not_cs (hEq ▸ hy_cs),
                    hsub (List.mem_toFinset.mpr (List.mem_cons_of_mem c hy_cs))⟩
              have hcs_sub : cs.toFinset ⊆ C := hcs_erase.trans (Finset.erase_subset c C)
              have hcs_lt : cs.toFinset.card < C.card :=
                (Finset.card_le_card hcs_erase).trans_lt (Finset.card_erase_lt_of_mem hcC)
              have h1 := hstep_props c hcC cs.toFinset hcs_erase hcs_lt acc hs1_acc hacc_le
              by_cases hcX : c ∈ X
              · have hX'_sub_cs : X.erase c ⊆ cs.toFinset := by
                  intro y hy
                  obtain ⟨hne, hyX⟩ := Finset.mem_erase.mp hy
                  rcases List.mem_cons.mp (List.mem_toFinset.mp (hXrem hyX)) with rfl | hycs
                  · exact absurd rfl hne
                  · exact List.mem_toFinset.mpr hycs
                have hX'_sub_erase : X.erase c ⊆ C.erase c := hX'_sub_cs.trans hcs_erase
                have hS'feas : inst.IsFeasible (insert c S) := hCfeas c hcC
                have hc_not_S : c ∉ S := Finset.disjoint_right.mp hdisj hcC
                have hX'_wt : inst.setWeight (X.erase c) ≤
                    inst.budget - inst.setWeight (insert c S) := by
                  have hXw : inst.weight c + inst.setWeight (X.erase c) = inst.setWeight X := by
                    rw [← inst.setWeight_insert (Finset.notMem_erase c X), Finset.insert_erase hcX]
                  rw [inst.setWeight_insert hc_not_S]
                  linarith
                have hSX_eq : S ∪ X = insert c S ∪ X.erase c := by
                  ext z
                  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  by_cases hzc : z = c
                  · subst hzc; simp [hcX]
                  · simp [hzc]
                have hstep_ge : inst.val (S ∪ X) ≤ step c hcC cs.toFinset hcs_lt acc := by
                  dsimp only [step]
                  by_cases hskip : spec.skipChild S C s1 st c = true
                  · have hcond : ¬ (inst.IsFeasible (insert c S) ∧
                        spec.skipChild S C s1 st c = false) := by simp [hskip]
                    simp only [hcond, ↓reduceIte, hSX_eq]
                    exact (hskipChild_sound hS hdisj hCfeas hinv hcC hskip
                      hX'_sub_erase hX'_wt).trans hs1_acc
                  · have hskip_f : spec.skipChild S C s1 st c = false :=
                      Bool.eq_false_iff.mpr hskip
                    have hcond : inst.IsFeasible (insert c S) ∧
                        spec.skipChild S C s1 st c = false := ⟨hS'feas, hskip_f⟩
                    simp only [hcond]
                    set C' :=
                      @Finset.filter _ (fun y ↦ inst.IsFeasible (insert y (insert c S)))
                        (fun _ ↦ Classical.propDecidable _) cs.toFinset
                    have hC'_sub_rem : C' ⊆ cs.toFinset := Finset.filter_subset _ _
                    have hC'_sub_erase : C' ⊆ C.erase c := hC'_sub_rem.trans hcs_erase
                    have hC'_card : C'.card < n := by
                      have hlt : cs.toFinset.card < C.card :=
                        (Finset.card_le_card hcs_erase).trans_lt (Finset.card_erase_lt_of_mem hcC)
                      exact hcard ▸ (Finset.card_le_card hC'_sub_rem).trans_lt hlt
                    have hdisj' : Disjoint (insert c S) C' := by
                      refine Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩
                      · intro hcC'; exact (Finset.mem_erase.mp (hC'_sub_erase hcC')).1 rfl
                      · exact Finset.disjoint_of_subset_right
                          (hC'_sub_erase.trans (Finset.erase_subset c C)) hdisj
                    have hC'feas : ∀ y ∈ C', inst.IsFeasible (insert y (insert c S)) :=
                      fun y hy ↦ (Finset.mem_filter.mp hy).2
                    have hsChild_eq : updateBest (acc : WithBot ℝ) (inst.val (insert c S)) =
                        max acc (inst.val (insert c S)) := rfl
                    have hsChild_le : max acc (inst.val (insert c S)) ≤ inst.optValue :=
                      max_le hacc_le (inst.val_le_optValue hS'feas)
                    have hsChild_ge : s1 ≤ max acc (inst.val (insert c S)) :=
                      hs1_acc.trans (le_max_left _ _)
                    have hinv' := hchildState_inv hS hdisj hCfeas hinv hcC hC'_sub_erase
                      hC'feas hsChild_ge
                    have hrec := ih C'.card hC'_card (insert c S) C' (acc : WithBot ℝ)
                      (spec.childState S C s1 st c C' (max acc (inst.val (insert c S))))
                      rfl hS'feas hdisj' hC'feas (hsChild_eq ▸ hsChild_le) (hsChild_eq ▸ hinv')
                    have hX'_sub_C' : X.erase c ⊆ C' := by
                      intro y hy
                      refine Finset.mem_filter.mpr ⟨hX'_sub_cs hy, ?_⟩
                      have hy_not_S' : y ∉ insert c S := by
                        intro hmem
                        rcases Finset.mem_insert.mp hmem with rfl | hyS
                        · exact (Finset.mem_erase.mp hy).1 rfl
                        · exact Finset.disjoint_left.mp hdisj hyS (hXsub (Finset.mem_erase.mp hy).2)
                      rw [inst.isFeasible_iff, inst.setWeight_insert hy_not_S']
                      have hy_le : inst.weight y ≤ inst.setWeight (X.erase c) := by
                        have hsub_y : ({y} : Finset ι) ⊆ X.erase c :=
                          Finset.singleton_subset_iff.mpr hy
                        have hm := inst.setWeight_mono hsub_y
                        rwa [inst.setWeight_singleton] at hm
                      linarith
                    rw [hSX_eq]
                    exact hrec.2.2 (X.erase c) hX'_sub_C' hX'_wt
                have htail := (hrun_mono_ub cs hcs_sub (List.nodup_cons.mp hnd).2
                  (step c hcC cs.toFinset hcs_lt acc) (hs1_acc.trans h1.1) h1.2).1
                exact hstep_ge.trans htail
              · have hXsub_cs : X ⊆ cs.toFinset := by
                  intro y hy
                  rcases List.mem_cons.mp (List.mem_toFinset.mp (hXrem hy)) with rfl | hycs
                  · exact absurd hy hcX
                  · exact List.mem_toFinset.mpr hycs
                exact ihrem hcs_sub (List.nodup_cons.mp hnd).2 (step c hcC cs.toFinset hcs_lt acc)
                  (hs1_acc.trans h1.1) h1.2 hXsub_cs
          exact hrun_complete l (spec.order_toFinset S C s1 st).subset
            (spec.order_nodup S C s1 st) s1 le_rfl hs1_le hXsub_l
        · have hX0 : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
          rw [hX0, Finset.union_empty]
          exact hvalS_le_s1.trans hmain_mu.1

/-- **Master Exactness Theorem**: any branch-and-bound solver satisfying `BnBSpec.IsSound` returns
the exact optimal objective value `inst.optValue` (`main.tex:219`, `262`, `296`, `382`, `505`,
`566`). -/
theorem bnbMain_exact {inst : SKMInstance ι} {σ : Type*} (spec : BnBSpec inst σ)
    (Inv : Finset ι → Finset ι → ℝ → σ → Prop) (hsound : spec.IsSound Inv) :
    bnbMain spec = inst.optValue := by
  classical
  unfold bnbMain
  have hC0feas : ∀ c ∈ rootCandidates inst, inst.IsFeasible (insert c ∅) := by
    intro c hc
    unfold rootCandidates at hc
    simpa using (Finset.mem_filter.mp hc).2
  have h0 := bnbSearchNode_bounds spec Inv hsound (rootCandidates inst).card ∅
    (rootCandidates inst) ⊥ spec.initState rfl inst.isFeasible_empty
    (Finset.disjoint_empty_left _) hC0feas (inst.val_le_optValue inst.isFeasible_empty) hsound.1
  apply le_antisymm h0.2.1
  obtain ⟨Xopt, hXopt_feas, hXopt_val⟩ := inst.exists_val_eq_optValue
  rw [← hXopt_val]
  have hXopt_sub : Xopt ⊆ rootCandidates inst := by
    intro c hc
    unfold rootCandidates
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
    exact inst.isFeasible_of_subset (Finset.singleton_subset_iff.mpr hc) hXopt_feas
  have hXopt_wt : inst.setWeight Xopt ≤ inst.budget - inst.setWeight ∅ := by
    rw [SKMInstance.setWeight_empty, sub_zero]
    exact inst.isFeasible_iff.mp hXopt_feas
  simpa using h0.2.2 Xopt hXopt_sub hXopt_wt

end GenericBnB

/-! ## Algorithm 1 and Algorithm 1⁺ (Section 2, `main.tex:240-324`) -/

section BasicAlgorithms

/-- Specification of **Algorithm 1** (`alg1`, `main.tex:240-262`): `FKV` pruning and greedy
candidate ordering. -/
noncomputable def alg1Spec (inst : SKMInstance ι) : BnBSpec inst Unit where
  initState := ()
  prune S C s1 _ := @decide (inst.fkv S C ≤ s1) (Classical.propDecidable _)
  order S C _ _ := inst.greedyListAt S C
  skipChild _ _ _ _ _ := false
  childState _ _ _ _ _ _ _ := ()
  order_nodup S C _ _ := inst.greedyListAt_nodup S C
  order_toFinset S C _ _ := inst.greedyListAt_toFinset S C

/-- **Algorithm 1** (`alg1`, `main.tex:240-262`). -/
noncomputable def alg1 (inst : SKMInstance ι) : ℝ :=
  bnbMain (alg1Spec inst)

/-- **Exactness of Algorithm 1** (`main.tex:219`, `240-262`): Algorithm 1 returns `optValue`. -/
theorem alg1_exact (inst : SKMInstance ι) : alg1 inst = inst.optValue := by
  refine bnbMain_exact (alg1Spec inst) (fun _ _ _ _ ↦ True) ⟨trivial, ?_, ?_, ?_⟩
  · intro S C s1 _ hS _ _ _ hpr X hXsub hXwt
    have hfkv : inst.fkv S C ≤ s1 := of_decide_eq_true hpr
    exact (inst.val_union_le_fkv hS hXsub hXwt).trans hfkv
  · intro _ _ _ _ _ _ _ _ _ _ hskip; cases hskip
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial

/-- Specification of **Algorithm 1⁺** (`main.tex:296-324`): exact `KV` pruning and greedy
candidate ordering. -/
noncomputable def alg1PlusSpec (inst : SKMInstance ι) : BnBSpec inst Unit where
  initState := ()
  prune S C s1 _ := @decide (inst.kv S C ≤ s1) (Classical.propDecidable _)
  order S C _ _ := inst.greedyListAt S C
  skipChild _ _ _ _ _ := false
  childState _ _ _ _ _ _ _ := ()
  order_nodup S C _ _ := inst.greedyListAt_nodup S C
  order_toFinset S C _ _ := inst.greedyListAt_toFinset S C

/-- **Algorithm 1⁺** (`main.tex:296-324`). -/
noncomputable def alg1Plus (inst : SKMInstance ι) : ℝ :=
  bnbMain (alg1PlusSpec inst)

/-- **Exactness of Algorithm 1⁺** (`main.tex:296-324`): Algorithm 1⁺ returns `optValue`. -/
theorem alg1Plus_exact (inst : SKMInstance ι) : alg1Plus inst = inst.optValue := by
  refine bnbMain_exact (alg1PlusSpec inst) (fun _ _ _ _ ↦ True) ⟨trivial, ?_, ?_, ?_⟩
  · intro S C s1 _ hS _ _ _ hpr X hXsub hXwt
    have hkv : inst.kv S C ≤ s1 := of_decide_eq_true hpr
    exact (inst.val_union_le_kv hS hXsub hXwt).trans hkv
  · intro _ _ _ _ _ _ _ _ _ _ hskip; cases hskip
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; trivial

end BasicAlgorithms

/-! ## Accelerated Algorithms: LE, EP, CR, and LE+CR (Section 3) -/

section AcceleratedAlgorithms

/-! ### Lazy Evaluations (`LE`, `main.tex:415-418`) -/

/-- Update a lazy upper-bound vector `u` at child `S'` using the average decision rule
(Definition 12, `main.tex:385-396`). -/
noncomputable def updateLazyBounds (inst : SKMInstance ι) (uParent : ι → ℝ)
    (S' : Finset ι) (sChild : ℝ) (y : ι) : ℝ :=
  if inst.averageDecisionRule (fun _ ↦ sChild) uParent S' y then
    inst.elemMarginalGain y S'
  else
    uParent y

private lemma elemMarginalGain_le_updateLazyBounds (inst : SKMInstance ι) {uParent : ι → ℝ}
    {S S' : Finset ι} (hsub : S ⊆ S') {sChild : ℝ} {y : ι}
    (hu : inst.elemMarginalGain y S ≤ uParent y) :
    inst.elemMarginalGain y S' ≤ updateLazyBounds inst uParent S' sChild y := by
  unfold updateLazyBounds
  split_ifs
  · exact le_rfl
  · exact (inst.elemMarginalGain_le_of_subset hsub y).trans hu

/-- Specification of **Algorithm LE** (`main.tex:415-418`): lazy evaluation scheme driven by
the average decision rule, `LV` pruning (Line `4^LE`), and `u_S`-greedy ordering (Line `5^LE`). -/
noncomputable def algLESpec (inst : SKMInstance ι) : BnBSpec inst (ι → ℝ) where
  initState c := inst.val {c}
  prune S C s1 u := @decide (inst.lv u S C ≤ s1) (Classical.propDecidable _)
  order _ C _ u := inst.lazyGreedyList u C
  skipChild _ _ _ _ _ := false
  childState S _ _ u c _ sChild := updateLazyBounds inst u (insert c S) sChild
  order_nodup _ C _ u := inst.lazyGreedyList_nodup u C
  order_toFinset _ C _ u := inst.lazyGreedyList_toFinset u C

/-- **Algorithm LE** (`main.tex:415-418`). -/
noncomputable def algLE (inst : SKMInstance ι) : ℝ :=
  bnbMain (algLESpec inst)

/-- **Exactness of Algorithm LE** (`main.tex:382`, `415-418`): Algorithm LE returns `optValue`. -/
theorem algLE_exact (inst : SKMInstance ι) : algLE inst = inst.optValue := by
  refine bnbMain_exact (algLESpec inst)
    (fun S C _ u ↦ ∀ c ∈ C, inst.elemMarginalGain c S ≤ u c) ⟨?_, ?_, ?_, ?_⟩
  · intro c _
    rw [inst.elemMarginalGain_empty]
    exact le_rfl
  · intro S C s1 u hS _ _ hinv hpr X hXsub hXwt
    have hlv : inst.lv u S C ≤ s1 := of_decide_eq_true hpr
    exact ((inst.val_union_le_fkv hS hXsub hXwt).trans (inst.fkv_le_lv_of_le hS hinv)).trans hlv
  · intro _ _ _ _ _ _ _ _ _ _ hskip; cases hskip
  · intro S C C' _ sChild u c _ _ _ hinv _ hC'_sub _ _ y hy
    have hyC : y ∈ C := (Finset.erase_subset c C) (hC'_sub hy)
    exact elemMarginalGain_le_updateLazyBounds inst (Finset.subset_insert c S) (hinv y hyC)

/-! ### Early Pruning (`EP`, `main.tex:505-513`) -/

/-- Iterative loop for Lines `4^EP`–`9^EP` of Algorithm EP (`main.tex:505-513`).
Given a node `S`, parent `P`, current best `s1`, already-inserted prefix `acc` (maintained in
greedy order w.r.t. `S`), and remaining suffix `rem` (ordered by a greedy order w.r.t. `P`),
returns `true` if Line `8^EP` triggers early pruning and `false` if Line `9^EP` triggers early
no-pruning or the loop finishes without pruning. -/
noncomputable def earlyPruningLoop (inst : SKMInstance ι) (S P : Finset ι) (s1 : ℝ) :
    List ι → List ι → Bool
  | _, [] => false
  | acc, c :: rest =>
    let acc' := insertDesc (fun x ↦ inst.relMarginalGain x S) c acc
    let W := inst.budget - inst.setWeight S
    @ite _ (W ≤ inst.setWeight acc'.toFinset) (Classical.propDecidable _)
      (@ite _
        (∀ (hj : criticalIndex inst.weight W acc' < acc'.length),
          ∀ next ∈ rest.head?,
            inst.relMarginalGain next P ≤
              inst.relMarginalGain acc'[criticalIndex inst.weight W acc'] S)
        (Classical.propDecidable _)
        (@decide (inst.fkv S acc'.toFinset ≤ s1) (Classical.propDecidable _))
        (earlyPruningLoop inst S P s1 acc' rest))
      (earlyPruningLoop inst S P s1 acc' rest)

private lemma earlyPruningLoop_sound (inst : SKMInstance ι) {S P C : Finset ι}
    (hS : inst.IsFeasible S) (hPS : P ⊆ S) (hCfeas : ∀ c ∈ C, inst.IsFeasible (insert c S))
    (hdisj : Disjoint S C) {s1 : ℝ} :
    ∀ (rem acc : List ι),
      acc.Nodup → rem.Nodup → Disjoint acc.toFinset rem.toFinset →
      acc.toFinset ∪ rem.toFinset = C →
      inst.IsGreedyListAt S acc →
      inst.IsGreedyListAt P rem →
      earlyPruningLoop inst S P s1 acc rem = true →
      inst.fkv S C ≤ s1
  | [], _, _, _, _, _, _, _, hloop => by simp [earlyPruningLoop] at hloop
  | c :: rest, acc, hacc_nd, hrem_nd, hdisj_ar, hunion, hacc_gr, hrem_gr, hloop => by
    classical
    unfold earlyPruningLoop at hloop
    set acc' := insertDesc (fun x ↦ inst.relMarginalGain x S) c acc
    set W := inst.budget - inst.setWeight S
    have hc_not_acc : c ∉ acc := by
      intro hc
      have h1 : c ∈ acc.toFinset := List.mem_toFinset.mpr hc
      have h2 : c ∈ (c :: rest).toFinset := List.mem_toFinset.mpr (List.mem_cons_self ..)
      exact Finset.disjoint_left.mp hdisj_ar h1 h2
    have hacc'_nd : acc'.Nodup := insertDesc_nodup _ hc_not_acc hacc_nd
    have hacc'_fin : acc'.toFinset = insert c acc.toFinset := by
      ext x
      simp only [acc', List.mem_toFinset, (insertDesc_perm _ c acc).mem_iff, List.mem_cons,
        Finset.mem_insert]
    have hacc'_sub : acc'.toFinset ⊆ C := by
      rw [← hunion, hacc'_fin]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxacc
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_self ..))
      · exact Finset.mem_union_left _ hxacc
    have hacc'_gr : inst.IsGreedyListAt S acc' := by
      rw [inst.isGreedyListAt_iff, isGreedyList_iff]
      have hacc_pw : acc.Pairwise fun a b ↦
          inst.relMarginalGain b S ≤ inst.relMarginalGain a S :=
        (isGreedyList_iff.mp (inst.isGreedyListAt_iff.mp hacc_gr)).imp fun hab ↦ by
          simpa only [SKMInstance.relMarginalGain_eq_div] using hab
      exact (insertDesc_pairwise (fun x ↦ inst.relMarginalGain x S) c hacc_pw).imp fun hab ↦ by
        simpa only [SKMInstance.relMarginalGain_eq_div] using hab
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hrem_nd).2
    have hc_not_rest : c ∉ rest := (List.nodup_cons.mp hrem_nd).1
    have hdisj_ar' : Disjoint acc'.toFinset rest.toFinset := by
      rw [hacc'_fin, Finset.disjoint_insert_left]
      refine ⟨by simpa using hc_not_rest, ?_⟩
      refine Finset.disjoint_of_subset_right ?_ hdisj_ar
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem c (List.mem_toFinset.mp hx))
    have hunion' : acc'.toFinset ∪ rest.toFinset = C := by
      rw [← hunion, hacc'_fin]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    have hrest_gr : inst.IsGreedyListAt P rest := by
      rw [inst.isGreedyListAt_iff, isGreedyList_iff]
      exact (List.pairwise_cons.mp (isGreedyList_iff.mp (inst.isGreedyListAt_iff.mp hrem_gr))).2
    dsimp only at hloop
    by_cases hwt : W ≤ inst.setWeight acc'.toFinset
    · simp only [hwt, ↓reduceIte] at hloop
      by_cases hthresh : ∀ (hj : criticalIndex inst.weight W acc' < acc'.length),
          ∀ next ∈ rest.head?,
            inst.relMarginalGain next P ≤
              inst.relMarginalGain acc'[criticalIndex inst.weight W acc'] S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hthresh), decide_eq_true_eq] at hloop
        have hCne : C.Nonempty := ⟨c, hacc'_sub (hacc'_fin ▸ Finset.mem_insert_self c _)⟩
        have hWpos : 0 < W := by
          obtain ⟨x, hx⟩ := hCne
          have hxf := inst.isFeasible_iff.mp (hCfeas x hx)
          rw [inst.setWeight_insert (Finset.disjoint_right.mp hdisj hx)] at hxf
          linarith [inst.weight_pos x]
        have hfkv_eq : inst.fkv S acc'.toFinset = inst.fkv S C := by
          rw [inst.fkv_eq_add_linRelaxVal, inst.fkv_eq_add_linRelaxVal,
            inst.linRelaxVal_eq_fracKnapsackVal, inst.linRelaxVal_eq_fracKnapsackVal]
          congr 1
          refine fracKnapsackVal_eq_of_prefix_threshold hWpos
            (fun x _ ↦ inst.weight_pos x) (fun x _ ↦ inst.elemMarginalGain_nonneg x S)
            hacc'_nd hacc'_sub (inst.isGreedyListAt_iff.mp hacc'_gr) ?_ ?_
          · rwa [← inst.setWeight_eq_sum]
          · intro hj d hd
            obtain ⟨hdC, hd_not_acc'⟩ := Finset.mem_sdiff.mp hd
            have hd_rest : d ∈ rest := by
              rw [← hunion'] at hdC
              rcases Finset.mem_union.mp hdC with h1 | h2
              · exact absurd h1 hd_not_acc'
              · exact List.mem_toFinset.mp h2
            cases rest with
            | nil => cases hd_rest
            | cons next rest' =>
              have h1 : inst.relMarginalGain d S ≤ inst.relMarginalGain d P :=
                inst.relMarginalGain_le_of_subset hPS d
              have h2 : inst.relMarginalGain d P ≤ inst.relMarginalGain next P := by
                have hpw := isGreedyList_iff.mp (inst.isGreedyListAt_iff.mp hrest_gr)
                rcases List.mem_cons.mp hd_rest with rfl | hd'
                · exact le_rfl
                · have hrel := (List.pairwise_cons.mp hpw).1 d hd'
                  simpa only [SKMInstance.relMarginalGain_eq_div] using hrel
              have h3 : inst.relMarginalGain next P ≤
                  inst.relMarginalGain acc'[criticalIndex inst.weight W acc'] S :=
                hthresh hj next (by simp)
              have h4 := (h1.trans h2).trans h3
              simpa only [SKMInstance.relMarginalGain_eq_div] using h4
        rwa [← hfkv_eq]
      · simp only [hthresh, ↓reduceIte] at hloop
        exact earlyPruningLoop_sound inst hS hPS hCfeas hdisj rest acc' hacc'_nd hrest_nd
          hdisj_ar' hunion' hacc'_gr hrest_gr hloop
    · simp only [hwt, ↓reduceIte] at hloop
      exact earlyPruningLoop_sound inst hS hPS hCfeas hdisj rest acc' hacc'_nd hrest_nd
        hdisj_ar' hunion' hacc'_gr hrest_gr hloop

/-- Specification of **Algorithm EP** (`main.tex:505-513`): at root `∅`, uses standard `FKV`
pruning; at `S ≠ ∅`, executes `earlyPruningLoop` starting from the parent's greedy order
restricted to `C(S)`. -/
noncomputable def algEPSpec (inst : SKMInstance ι) :
    BnBSpec inst (Option (Finset ι × List ι)) where
  initState := none
  prune S C s1 st :=
    match st with
    | none => @decide (inst.fkv S C ≤ s1) (Classical.propDecidable _)
    | some (P, lP) => earlyPruningLoop inst S P s1 [] lP
  order S C _ _ := inst.greedyListAt S C
  skipChild _ _ _ _ _ := false
  childState S _ _ _ _ C' _ := some (S, inst.greedyListAt S C')
  order_nodup S C _ _ := inst.greedyListAt_nodup S C
  order_toFinset S C _ _ := inst.greedyListAt_toFinset S C

/-- **Algorithm EP** (`main.tex:505-513`). -/
noncomputable def algEP (inst : SKMInstance ι) : ℝ :=
  bnbMain (algEPSpec inst)

/-- **Exactness of Algorithm EP** (`main.tex:460-513`): Algorithm EP returns `optValue`. -/
theorem algEP_exact (inst : SKMInstance ι) : algEP inst = inst.optValue := by
  refine bnbMain_exact (algEPSpec inst)
    (fun S C _ st ↦ match st with
      | none => True
      | some (P, lP) => P ⊆ S ∧ lP.Nodup ∧ lP.toFinset = C ∧ inst.IsGreedyListAt P lP)
    ⟨trivial, ?_, ?_, ?_⟩
  · intro S C s1 st hS hdisj hCfeas hinv hpr X hXsub hXwt
    cases st with
    | none =>
      have hfkv : inst.fkv S C ≤ s1 := of_decide_eq_true hpr
      exact (inst.val_union_le_fkv hS hXsub hXwt).trans hfkv
    | some pair =>
      rcases pair with ⟨P, lP⟩
      obtain ⟨hPS, hlP_nd, hlP_fin, hlP_gr⟩ := hinv
      have hfkv : inst.fkv S C ≤ s1 :=
        earlyPruningLoop_sound inst hS hPS hCfeas hdisj lP [] List.nodup_nil hlP_nd
          (by simp) (by simpa using hlP_fin)
          (inst.isGreedyListAt_iff.mpr (isGreedyList_iff.mpr List.Pairwise.nil)) hlP_gr hpr
      exact (inst.val_union_le_fkv hS hXsub hXwt).trans hfkv
  · intro _ _ _ _ _ _ _ _ _ _ hskip; cases hskip
  · intro S _ C' _ _ _ c _ _ _ _ _ _ _ _
    exact ⟨Finset.subset_insert c S, inst.greedyListAt_nodup S C',
      inst.greedyListAt_toFinset S C', inst.greedyListAt_isGreedy S C'⟩

/-! ### Candidate Reduction (`CR`, `main.tex:566-569`) and Combined `LE+CR` (`main.tex:580`) -/

/-- Core single-node candidate-reduction bound (`main.tex:540-554`) detached from a fixed tree:
if `f(r | S) + FKV(S, C \ {r}) ≤ s1`, then no feasible extension `insert r S ∪ X` with
`X ⊆ C.erase r` can exceed `s1`. -/
private lemma node_candidateReduction_bound (inst : SKMInstance ι) {S C : Finset ι} {s1 : ℝ}
    {r : ι} (hS : inst.IsFeasible S) (hr_not_S : r ∉ S)
    (hred : inst.elemMarginalGain r S + inst.fkv S (C.erase r) ≤ s1)
    {X : Finset ι} (hXsub : X ⊆ C.erase r)
    (hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight (insert r S)) :
    inst.val (insert r S ∪ X) ≤ s1 := by
  have hwt_le : inst.setWeight X ≤ inst.budget - inst.setWeight S := by
    rw [inst.setWeight_insert hr_not_S] at hXwt
    linarith [inst.weight_pos r]
  have hfSX : inst.val (S ∪ X) ≤ inst.fkv S (C.erase r) :=
    inst.val_union_le_fkv hS hXsub hwt_le
  have hdim : inst.elemMarginalGain r (S ∪ X) ≤ inst.elemMarginalGain r S :=
    inst.elemMarginalGain_le_of_subset Finset.subset_union_left r
  have hEq : insert r S ∪ X = insert r (S ∪ X) := by ext z; simp
  rw [hEq]
  rw [inst.elemMarginalGain_eq_sub] at hdim
  linarith

/-- Reduction set of a node `(S, C)` at threshold `s1` (`main.tex:527-532`). -/
noncomputable def nodeReductionSet (inst : SKMInstance ι) (S C : Finset ι) (s1 : ℝ) : Finset ι := by
  classical
  exact C.filter fun r ↦ inst.elemMarginalGain r S + inst.fkv S (C.erase r) ≤ s1

/-- Specification of **Algorithm CR** (`main.tex:566-569`): reduced pruning
`FKV(S, C(S) \ R(S^P)) ≤ s*` (Line `4^CR`) and child skipping `c_i ∈ R(S)` (Line `7^CR`). -/
noncomputable def algCRSpec (inst : SKMInstance ι) : BnBSpec inst (Finset ι) where
  initState := ∅
  prune S C s1 Rpar := @decide (inst.fkv S (C \ Rpar) ≤ s1) (Classical.propDecidable _)
  order S C _ _ := inst.greedyListAt S C
  skipChild S C s1 _ c :=
    @decide (inst.elemMarginalGain c S + inst.fkv S (C.erase c) ≤ s1) (Classical.propDecidable _)
  childState S C s1 _ _ _ _ := nodeReductionSet inst S C s1
  order_nodup S C _ _ := inst.greedyListAt_nodup S C
  order_toFinset S C _ _ := inst.greedyListAt_toFinset S C

/-- **Algorithm CR** (`main.tex:566-569`). -/
noncomputable def algCR (inst : SKMInstance ι) : ℝ :=
  bnbMain (algCRSpec inst)

/-- **Exactness of Algorithm CR** (`main.tex:540-574`): Algorithm CR returns `optValue`. -/
theorem algCR_exact (inst : SKMInstance ι) : algCR inst = inst.optValue := by
  refine bnbMain_exact (algCRSpec inst)
    (fun S C s1 Rpar ↦
      ∀ r ∈ Rpar, r ∈ C → ∀ X : Finset ι, X ⊆ C.erase r →
        inst.setWeight X ≤ inst.budget - inst.setWeight (insert r S) →
        inst.val (insert r S ∪ X) ≤ s1)
    ⟨(fun r hr ↦ by cases hr), ?_, ?_, ?_⟩
  · intro S C s1 Rpar hS hdisj _ hinv hpr X hXsub hXwt
    have hfkv : inst.fkv S (C \ Rpar) ≤ s1 := of_decide_eq_true hpr
    by_cases hinter : (X ∩ Rpar).Nonempty
    · obtain ⟨r, hr⟩ := hinter
      obtain ⟨hrX, hrR⟩ := Finset.mem_inter.mp hr
      have hrC : r ∈ C := hXsub hrX
      have hr_not_S : r ∉ S := Finset.disjoint_right.mp hdisj hrC
      have hX'_sub : X.erase r ⊆ C.erase r := Finset.erase_subset_erase r hXsub
      have hX'_wt : inst.setWeight (X.erase r) ≤ inst.budget - inst.setWeight (insert r S) := by
        have hXw : inst.weight r + inst.setWeight (X.erase r) = inst.setWeight X := by
          rw [← inst.setWeight_insert (Finset.notMem_erase r X), Finset.insert_erase hrX]
        rw [inst.setWeight_insert hr_not_S]
        linarith
      have hEq : S ∪ X = insert r S ∪ X.erase r := by
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hzr : z = r
        · subst hzr; simp [hrX]
        · simp [hzr]
      rw [hEq]
      exact hinv r hrR hrC (X.erase r) hX'_sub hX'_wt
    · have hdisjXR : Disjoint X Rpar :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
      have hXsub' : X ⊆ C \ Rpar := Finset.subset_sdiff.mpr ⟨hXsub, hdisjXR⟩
      exact (inst.val_union_le_fkv hS hXsub' hXwt).trans hfkv
  · intro S C s1 _ c hS hdisj _ _ hcC hskip X hXsub hXwt
    have hred : inst.elemMarginalGain c S + inst.fkv S (C.erase c) ≤ s1 := of_decide_eq_true hskip
    exact node_candidateReduction_bound inst hS (Finset.disjoint_right.mp hdisj hcC) hred hXsub hXwt
  · intro S C C' s1 sChild _ c hS hdisj _ _ hcC hC'_sub _ hs1_le r hrR hrC' Y hYsub hYwt
    classical
    dsimp only [algCRSpec] at hrR
    unfold nodeReductionSet at hrR
    obtain ⟨hrC, hred⟩ := Finset.mem_filter.mp hrR
    have hrc : r ≠ c := (Finset.mem_erase.mp (hC'_sub hrC')).1
    have hcr : c ≠ r := hrc.symm
    have hr_not_S : r ∉ S := Finset.disjoint_right.mp hdisj hrC
    have hc_not_S : c ∉ S := Finset.disjoint_right.mp hdisj hcC
    have hc_not_Y : c ∉ Y := fun h ↦
      (Finset.mem_erase.mp (hC'_sub (Finset.erase_subset r C' (hYsub h)))).1 rfl
    have hXsub : insert c Y ⊆ C.erase r := by
      refine Finset.insert_subset (Finset.mem_erase.mpr ⟨hcr, hcC⟩) ?_
      intro y hy
      have hy' := hYsub hy
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hy').1,
          (Finset.erase_subset c C) (hC'_sub (Finset.mem_erase.mp hy').2)⟩
    have hXwt : inst.setWeight (insert c Y) ≤ inst.budget - inst.setWeight (insert r S) := by
      have hr_not_cS : r ∉ insert c S := by simp [hrc, hr_not_S]
      rw [inst.setWeight_insert hr_not_cS, inst.setWeight_insert hc_not_S] at hYwt
      rw [inst.setWeight_insert hc_not_Y, inst.setWeight_insert hr_not_S]
      linarith
    have hEq : insert r (insert c S) ∪ Y = insert r S ∪ insert c Y := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hEq]
    exact (node_candidateReduction_bound inst hS hr_not_S hred hXsub hXwt).trans hs1_le

/-- Lazy reduction set of `(S, C)` with upper-bound vector `u` at threshold `s1`
(used in `LE+CR`, `main.tex:580`). -/
noncomputable def lazyReductionSet (inst : SKMInstance ι) (u : ι → ℝ)
    (S C : Finset ι) (s1 : ℝ) : Finset ι := by
  classical
  exact C.filter fun r ↦ u r + inst.lv u S (C.erase r) ≤ s1

/-- Specification of **Algorithm LE+CR** (`main.tex:580`): combines Lazy Evaluations (`LE`)
with Candidate Reduction (`CR`). -/
noncomputable def algLECRSpec (inst : SKMInstance ι) : BnBSpec inst ((ι → ℝ) × Finset ι) where
  initState := (fun c ↦ inst.val {c}, ∅)
  prune S C s1 st := @decide (inst.lv st.1 S (C \ st.2) ≤ s1) (Classical.propDecidable _)
  order _ C _ st := inst.lazyGreedyList st.1 C
  skipChild S C s1 st c :=
    @decide (st.1 c + inst.lv st.1 S (C.erase c) ≤ s1) (Classical.propDecidable _)
  childState S C s1 st c _ sChild :=
    (updateLazyBounds inst st.1 (insert c S) sChild, lazyReductionSet inst st.1 S C s1)
  order_nodup _ C _ st := inst.lazyGreedyList_nodup st.1 C
  order_toFinset _ C _ st := inst.lazyGreedyList_toFinset st.1 C

/-- **Algorithm LE+CR** (`main.tex:580`). -/
noncomputable def algLECR (inst : SKMInstance ι) : ℝ :=
  bnbMain (algLECRSpec inst)

/-- **Exactness of Algorithm LE+CR** (`main.tex:580`): Algorithm LE+CR returns `optValue`. -/
theorem algLECR_exact (inst : SKMInstance ι) : algLECR inst = inst.optValue := by
  refine bnbMain_exact (algLECRSpec inst)
    (fun S C s1 st ↦
      (∀ c ∈ C, inst.elemMarginalGain c S ≤ st.1 c) ∧
      (∀ r ∈ st.2, r ∈ C → ∀ X : Finset ι, X ⊆ C.erase r →
        inst.setWeight X ≤ inst.budget - inst.setWeight (insert r S) →
        inst.val (insert r S ∪ X) ≤ s1))
    ⟨⟨(fun c _ ↦ by rw [inst.elemMarginalGain_empty]; exact le_rfl),
      (fun r hr ↦ by cases hr)⟩, ?_, ?_, ?_⟩
  · intro S C s1 st hS hdisj _ hinv hpr X hXsub hXwt
    have hlv : inst.lv st.1 S (C \ st.2) ≤ s1 := of_decide_eq_true hpr
    by_cases hinter : (X ∩ st.2).Nonempty
    · obtain ⟨r, hr⟩ := hinter
      obtain ⟨hrX, hrR⟩ := Finset.mem_inter.mp hr
      have hrC : r ∈ C := hXsub hrX
      have hr_not_S : r ∉ S := Finset.disjoint_right.mp hdisj hrC
      have hX'_sub : X.erase r ⊆ C.erase r := Finset.erase_subset_erase r hXsub
      have hX'_wt : inst.setWeight (X.erase r) ≤ inst.budget - inst.setWeight (insert r S) := by
        have hXw : inst.weight r + inst.setWeight (X.erase r) = inst.setWeight X := by
          rw [← inst.setWeight_insert (Finset.notMem_erase r X), Finset.insert_erase hrX]
        rw [inst.setWeight_insert hr_not_S]
        linarith
      have hEq : S ∪ X = insert r S ∪ X.erase r := by
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hzr : z = r
        · subst hzr; simp [hrX]
        · simp [hzr]
      rw [hEq]
      exact hinv.2 r hrR hrC (X.erase r) hX'_sub hX'_wt
    · have hdisjXR : Disjoint X st.2 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
      have hXsub' : X ⊆ C \ st.2 := Finset.subset_sdiff.mpr ⟨hXsub, hdisjXR⟩
      have hu_sdiff : ∀ c ∈ C \ st.2, inst.elemMarginalGain c S ≤ st.1 c :=
        fun c hc ↦ hinv.1 c (Finset.sdiff_subset hc)
      exact ((inst.val_union_le_fkv hS hXsub' hXwt).trans (inst.fkv_le_lv_of_le hS hu_sdiff)).trans
        hlv
  · intro S C s1 st c hS hdisj _ hinv hcC hskip X hXsub hXwt
    have hlazy : st.1 c + inst.lv st.1 S (C.erase c) ≤ s1 := of_decide_eq_true hskip
    have hu_er : ∀ y ∈ C.erase c, inst.elemMarginalGain y S ≤ st.1 y :=
      fun y hy ↦ hinv.1 y (Finset.erase_subset c C hy)
    have hred : inst.elemMarginalGain c S + inst.fkv S (C.erase c) ≤ s1 := by
      have h1 := hinv.1 c hcC
      have h2 := inst.fkv_le_lv_of_le hS hu_er
      linarith
    exact node_candidateReduction_bound inst hS (Finset.disjoint_right.mp hdisj hcC) hred hXsub hXwt
  · intro S C C' s1 sChild st c hS hdisj _ hinv hcC hC'_sub _ hs1_le
    classical
    refine ⟨?_, ?_⟩
    · intro y hy
      have hyC : y ∈ C := (Finset.erase_subset c C) (hC'_sub hy)
      exact elemMarginalGain_le_updateLazyBounds inst (Finset.subset_insert c S) (hinv.1 y hyC)
    · intro r hrR hrC' Y hYsub hYwt
      dsimp only [algLECRSpec] at hrR
      unfold lazyReductionSet at hrR
      obtain ⟨hrC, hlazy⟩ := Finset.mem_filter.mp hrR
      have hu_er : ∀ y ∈ C.erase r, inst.elemMarginalGain y S ≤ st.1 y :=
        fun y hy ↦ hinv.1 y (Finset.erase_subset r C hy)
      have hred : inst.elemMarginalGain r S + inst.fkv S (C.erase r) ≤ s1 := by
        have h1 := hinv.1 r hrC
        have h2 := inst.fkv_le_lv_of_le hS hu_er
        linarith
      have hrc : r ≠ c := (Finset.mem_erase.mp (hC'_sub hrC')).1
      have hcr : c ≠ r := hrc.symm
      have hr_not_S : r ∉ S := Finset.disjoint_right.mp hdisj hrC
      have hc_not_S : c ∉ S := Finset.disjoint_right.mp hdisj hcC
      have hc_not_Y : c ∉ Y := fun h ↦
        (Finset.mem_erase.mp (hC'_sub (Finset.erase_subset r C' (hYsub h)))).1 rfl
      have hXsub : insert c Y ⊆ C.erase r := by
        refine Finset.insert_subset (Finset.mem_erase.mpr ⟨hcr, hcC⟩) ?_
        intro y hy
        have hy' := hYsub hy
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hy').1,
            (Finset.erase_subset c C) (hC'_sub (Finset.mem_erase.mp hy').2)⟩
      have hXwt : inst.setWeight (insert c Y) ≤ inst.budget - inst.setWeight (insert r S) := by
        have hr_not_cS : r ∉ insert c S := by simp [hrc, hr_not_S]
        rw [inst.setWeight_insert hr_not_cS, inst.setWeight_insert hc_not_S] at hYwt
        rw [inst.setWeight_insert hc_not_Y, inst.setWeight_insert hr_not_S]
        linarith
      have hEq : insert r (insert c S) ∪ Y = insert r S ∪ insert c Y := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hEq]
      exact (node_candidateReduction_bound inst hS hr_not_S hred hXsub hXwt).trans hs1_le

end AcceleratedAlgorithms

attribute [nolint defsWithUnderscore]
  runChildren rootCandidates
  BnBSpec.initState BnBSpec.prune BnBSpec.order BnBSpec.skipChild BnBSpec.childState
  BnBSpec.IsSound updateBest bnbSearchNode bnbMain
  alg1Spec alg1 alg1PlusSpec alg1Plus updateLazyBounds algLESpec algLE
  earlyPruningLoop algEPSpec algEP nodeReductionSet algCRSpec algCR
  lazyReductionSet algLECRSpec algLECR

end Papers.arxiv_2507_16149
