module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Yves Bouchet, Thibaut Vidal,
   "Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates",
   arXiv:2510.01461, https://arxiv.org/abs/2510.01461. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01461.CoveringConvergence
public import Papers.arxiv_2510_01461.DirectionalAttacks

/-!
# Covering Direct Search Method and Hybrid Directional-Attack Optimization

This module formalizes under standard Lean axioms the Covering Direct Search Method (CDSM), the
hybrid directional-attack plus CDSM optimization algorithm, their cluster-point local optimality
guarantees, and resilience to arbitrary unconstrained or infeasible attack heuristics from Bouchet
and
Vidal, *Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates*
(`arXiv:2510.01461`, Section 4). The sufficient-increase CDSM-skip refinement and joint
nonsmooth ReLU neural network non-vacuity live in `Papers.arxiv_2510_01461.HybridRefinements`.

## Main declarations

- `Papers.arxiv_2510_01461.IsFeasibleTrialSelection`,
  `Papers.arxiv_2510_01461.exists_isFeasibleTrialSelection_of_isCompact`,
  `Papers.arxiv_2510_01461.exists_isFeasibleTrialSelection_of_finite`: best-point selection over
  `T ∩ feasibleSet Φ c` with fallback to the current incumbent `x`.
- `Papers.arxiv_2510_01461.IsCDSMIteration`, `Papers.arxiv_2510_01461.IsCDSMSequence`,
  `Papers.arxiv_2510_01461.IsCDSMRun`, `Papers.arxiv_2510_01461.exists_isCDSMRun`,
  `Papers.arxiv_2510_01461.exists_isCDSMRun_of_finite_poll`,
  `Papers.arxiv_2510_01461.convergence_cdsm`: sequential early-return CDSM iteration, trajectory
  invariants, constructive run existence, and cluster-point local optimality.
- `Papers.arxiv_2510_01461.IsAttackIteration`, `Papers.arxiv_2510_01461.IsHybridSequence`,
  `Papers.arxiv_2510_01461.IsHybridRun`, `Papers.arxiv_2510_01461.exists_isHybridRun`,
  `Papers.arxiv_2510_01461.convergence_hybrid`,
  `Papers.arxiv_2510_01461.clusterPt_hybrid_incumbent_x_alignment`,
  `Papers.arxiv_2510_01461.convergence_hybrid_incumbent_x`,
  `Papers.arxiv_2510_01461.convergence_hybrid_resilient`: directional-attack step, hybrid
  algorithm, cluster-point local optimality, and resilience to unconstrained attack heuristics.

## Source correspondence

- Section 4.1, CDSM, and
  CDSM convergence: `IsFeasibleTrialSelection`,
  `IsCDSMIteration`, `IsCDSMSequence`, `IsCDSMRun`, `exists_isCDSMSequence`,
  `exists_isCDSMRun`, `exists_isCDSMRun_of_finite_poll`, `convergence_cdsm_of_isCDSMSequence`,
  `convergence_cdsm`.
- Section 4.2, Hybrid Algorithm, Hybrid Convergence, and
  infeasible-attack resilience (lines 1156–1163): `IsAttackIteration`, `IsHybridSequence`,
  `IsHybridRun`, `IsHybridSequence.xSharp_mem_feasibleSet`, `IsHybridSequence.x_mem_feasibleSet`,
  `IsHybridSequence.covering_subset_HSharp_succ`, `IsHybridSequence.isMaxOn_HSharp`,
  `exists_isHybridSequence`, `exists_isHybridRun`, `convergence_hybrid`,
  `convergence_hybrid_incumbent_x`, `convergence_hybrid_resilient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01461

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Trial-Set Best-Point Selection -/

section TrialSelection
variable {X : Type*} {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ} {T : Set X} {x t : X}

/-- Best-point trial selection over `T ∩ feasibleSet Φ c` with fallback to incumbent `x`: if
`T ∩ feasibleSet Φ c` is nonempty, `t` belongs to `T ∩ feasibleSet Φ c` and maximizes `f ∘ Φ` on
`T ∩ feasibleSet Φ c`; otherwise `t = x`. -/
def IsFeasibleTrialSelection (Φ : X → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (T : Set X) (x t : X) : Prop :=
  ((T ∩ feasibleSet Φ c).Nonempty →
      t ∈ T ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (T ∩ feasibleSet Φ c) t) ∧
    (T ∩ feasibleSet Φ c = ∅ → t = x)

lemma isFeasibleTrialSelection_def (Φ : X → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (T : Set X) (x t : X) :
    IsFeasibleTrialSelection Φ f c T x t =
      (((T ∩ feasibleSet Φ c).Nonempty →
          t ∈ T ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (T ∩ feasibleSet Φ c) t) ∧
        (T ∩ feasibleSet Φ c = ∅ → t = x)) := by rfl

@[grind =] lemma isFeasibleTrialSelection_iff :
    IsFeasibleTrialSelection Φ f c T x t ↔
      ((T ∩ feasibleSet Φ c).Nonempty →
          t ∈ T ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (T ∩ feasibleSet Φ c) t) ∧
        (T ∩ feasibleSet Φ c = ∅ → t = x) := Iff.rfl

/-- If `x` is feasible and `t` is selected from `T` with fallback `x`, then `t` is feasible. -/
theorem IsFeasibleTrialSelection.mem_feasibleSet
    (hsel : IsFeasibleTrialSelection Φ f c T x t) (hx : x ∈ feasibleSet Φ c) :
    t ∈ feasibleSet Φ c := by
  rcases Set.eq_empty_or_nonempty (T ∩ feasibleSet Φ c) with hemp | hne
  · exact hsel.2 hemp ▸ hx
  · exact (hsel.1 hne).1.2

/-- If `f (Φ x) < f (Φ t)` for a trial selection `t`, then `t` lies in `T ∩ feasibleSet Φ c`. -/
theorem IsFeasibleTrialSelection.mem_inter_of_lt
    (hsel : IsFeasibleTrialSelection Φ f c T x t) (hlt : f (Φ x) < f (Φ t)) :
    t ∈ T ∩ feasibleSet Φ c := by
  rcases Set.eq_empty_or_nonempty (T ∩ feasibleSet Φ c) with hemp | hne
  · exact ((hsel.2 hemp ▸ hlt).false).elim
  · exact (hsel.1 hne).1

/-- Every feasible point in `T` has composite value at most `max (f (Φ x)) (f (Φ t))`. -/
theorem IsFeasibleTrialSelection.le_max
    (hsel : IsFeasibleTrialSelection Φ f c T x t) {y : X} (hy : y ∈ T ∩ feasibleSet Φ c) :
    f (Φ y) ≤ max (f (Φ x)) (f (Φ t)) :=
  ((hsel.1 ⟨y, hy⟩).2 hy).trans (le_max_right _ _)

/-- Every feasible point in `T` has composite value at most `f (Φ t)`. -/
theorem IsFeasibleTrialSelection.le_of_lt
    (hsel : IsFeasibleTrialSelection Φ f c T x t) {y : X} (hy : y ∈ T ∩ feasibleSet Φ c) :
    f (Φ y) ≤ f (Φ t) := (hsel.1 ⟨y, hy⟩).2 hy

/-- If `¬ f (Φ x) < f (Φ t)`, then every `y ∈ T ∩ feasibleSet Φ c` satisfies `f (Φ y) ≤ f (Φ x)`. -/
theorem IsFeasibleTrialSelection.forall_le_of_not_lt
    (hsel : IsFeasibleTrialSelection Φ f c T x t) (hnlt : ¬ f (Φ x) < f (Φ t)) :
    ∀ y ∈ T ∩ feasibleSet Φ c, f (Φ y) ≤ f (Φ x) :=
  fun _ hy ↦ ((hsel.1 ⟨_, hy⟩).2 hy).trans (le_of_not_gt hnlt)

/-- Attainment of `IsFeasibleTrialSelection` when `T ∩ feasibleSet Φ c` is compact and `f ∘ Φ` is
continuous on `T ∩ feasibleSet Φ c`. -/
theorem exists_isFeasibleTrialSelection_of_isCompact [TopologicalSpace X]
    (hcomp : IsCompact (T ∩ feasibleSet Φ c))
    (hcont : ContinuousOn (f ∘ Φ) (T ∩ feasibleSet Φ c)) (x : X) :
    ∃ t : X, IsFeasibleTrialSelection Φ f c T x t := by
  rcases Set.eq_empty_or_nonempty (T ∩ feasibleSet Φ c) with hemp | hne
  · exact ⟨x, fun h ↦ (h.ne_empty hemp).elim, fun _ ↦ rfl⟩
  · obtain ⟨t, ht_mem, ht_max⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨t, fun _ ↦ ⟨ht_mem, ht_max⟩, fun hemp ↦ (hne.ne_empty hemp).elim⟩

/-- Attainment of `IsFeasibleTrialSelection` for any finite trial set `T`, without topological or
continuity assumptions. -/
theorem exists_isFeasibleTrialSelection_of_finite (hfin : T.Finite) (x : X) :
    ∃ t : X, IsFeasibleTrialSelection Φ f c T x t := by
  have hfin_inter : (T ∩ feasibleSet Φ c).Finite := hfin.inter_of_left _
  rcases Set.eq_empty_or_nonempty (T ∩ feasibleSet Φ c) with hemp | hne
  · exact ⟨x, fun h ↦ (h.ne_empty hemp).elim, fun _ ↦ rfl⟩
  · obtain ⟨t, ht_mem, ht_max⟩ := hfin_inter.exists_maximalFor (f ∘ Φ) _ hne
    have hmax : IsMaxOn (f ∘ Φ) (T ∩ feasibleSet Φ c) t := fun y hy ↦
      (le_total (f (Φ y)) (f (Φ t))).elim id fun hle ↦ (ht_max hy hle).ge
    exact ⟨t, fun _ ↦ ⟨ht_mem, hmax⟩, fun hemp ↦ (hne.ne_empty hemp).elim⟩

end TrialSelection

/-! ### 2. Covering Direct Search Method (CDSM) and Cluster-Point Convergence -/

section CDSM

/-- One sequential early-return iteration `iteration_cdsm` of the Covering Direct Search Method
from state `(x, r, H)` with parameter `τ`, returning `(x', r', H')`:
1. `covering` step (`TC = covering x H`): select `tC` via `IsFeasibleTrialSelection`; if
   `f (Φ x) < f (Φ tC)`, return `(tC, r, H ∪ TC)`.
2. `search` step (`TS = search x H`): if `f (Φ tC) ≤ f (Φ x)`, select `tS` via
   `IsFeasibleTrialSelection`; if `f (Φ x) < f (Φ tS)`, return `(tS, r, H ∪ TC ∪ TS)`.
3. `poll` step (`TP = poll x r H`): if `f (Φ tS) ≤ f (Φ x)`, select `tP` via
   `IsFeasibleTrialSelection`; if `f (Φ x) < f (Φ tP)`, return `(tP, τ * r, H ∪ TC ∪ TS ∪ TP)`.
4. `failure` step: if `f (Φ tP) ≤ f (Φ x)`, return `(x, τ⁻¹ * r, H ∪ TC ∪ TS ∪ TP)`. -/
def IsCDSMIteration {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (covering search : X → Set X → Set X)
    (poll : X → ℝ → Set X → Set X) (x : X) (r : ℝ) (H : Set X) (τ : ℝ)
    (x' : X) (r' : ℝ) (H' : Set X) : Prop :=
  ∃ tC : X, IsFeasibleTrialSelection Φ f c (covering x H) x tC ∧
    ((f (Φ x) < f (Φ tC) ∧ x' = tC ∧ r' = r ∧ H' = H ∪ covering x H) ∨
      (f (Φ tC) ≤ f (Φ x) ∧
        ∃ tS : X, IsFeasibleTrialSelection Φ f c (search x H) x tS ∧
          ((f (Φ x) < f (Φ tS) ∧ x' = tS ∧ r' = r ∧ H' = H ∪ covering x H ∪ search x H) ∨
            (f (Φ tS) ≤ f (Φ x) ∧
              ∃ tP : X, IsFeasibleTrialSelection Φ f c (poll x r H) x tP ∧
                ((f (Φ x) < f (Φ tP) ∧ x' = tP ∧ r' = τ * r ∧
                    H' = H ∪ covering x H ∪ search x H ∪ poll x r H) ∨
                  (f (Φ tP) ≤ f (Φ x) ∧ x' = x ∧ r' = τ⁻¹ * r ∧
                    H' = H ∪ covering x H ∪ search x H ∪ poll x r H))))))

lemma isCDSMIteration_def {X : Type*} {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (covering search : X → Set X → Set X)
    (poll : X → ℝ → Set X → Set X) (x : X) (r : ℝ) (H : Set X) (τ : ℝ)
    (x' : X) (r' : ℝ) (H' : Set X) :
    IsCDSMIteration Φ f c covering search poll x r H τ x' r' H' =
      (∃ tC : X, IsFeasibleTrialSelection Φ f c (covering x H) x tC ∧
        ((f (Φ x) < f (Φ tC) ∧ x' = tC ∧ r' = r ∧ H' = H ∪ covering x H) ∨
          (f (Φ tC) ≤ f (Φ x) ∧
            ∃ tS : X, IsFeasibleTrialSelection Φ f c (search x H) x tS ∧
              ((f (Φ x) < f (Φ tS) ∧ x' = tS ∧ r' = r ∧ H' = H ∪ covering x H ∪ search x H) ∨
                (f (Φ tS) ≤ f (Φ x) ∧
                  ∃ tP : X, IsFeasibleTrialSelection Φ f c (poll x r H) x tP ∧
                    ((f (Φ x) < f (Φ tP) ∧ x' = tP ∧ r' = τ * r ∧
                        H' = H ∪ covering x H ∪ search x H ∪ poll x r H) ∨
                      (f (Φ tP) ≤ f (Φ x) ∧ x' = x ∧ r' = τ⁻¹ * r ∧
                        H' = H ∪ covering x H ∪ search x H ∪ poll x r H))))))) := by rfl

section CDSMStep
variable {X : Type*} {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {covering search : X → Set X → Set X} {poll : X → ℝ → Set X → Set X}
  {x x' : X} {r r' τ : ℝ} {H H' : Set X}

@[grind =] lemma isCDSMIteration_iff :
    IsCDSMIteration Φ f c covering search poll x r H τ x' r' H' ↔
      ∃ tC : X, IsFeasibleTrialSelection Φ f c (covering x H) x tC ∧
        ((f (Φ x) < f (Φ tC) ∧ x' = tC ∧ r' = r ∧ H' = H ∪ covering x H) ∨
          (f (Φ tC) ≤ f (Φ x) ∧
            ∃ tS : X, IsFeasibleTrialSelection Φ f c (search x H) x tS ∧
              ((f (Φ x) < f (Φ tS) ∧ x' = tS ∧ r' = r ∧ H' = H ∪ covering x H ∪ search x H) ∨
                (f (Φ tS) ≤ f (Φ x) ∧
                  ∃ tP : X, IsFeasibleTrialSelection Φ f c (poll x r H) x tP ∧
                    ((f (Φ x) < f (Φ tP) ∧ x' = tP ∧ r' = τ * r ∧
                        H' = H ∪ covering x H ∪ search x H ∪ poll x r H) ∨
                      (f (Φ tP) ≤ f (Φ x) ∧ x' = x ∧ r' = τ⁻¹ * r ∧
                        H' = H ∪ covering x H ∪ search x H ∪ poll x r H)))))) := Iff.rfl

/-- `iteration_cdsm` preserves feasibility of the incumbent. -/
theorem IsCDSMIteration.mem_feasibleSet
    (hstep : IsCDSMIteration Φ f c covering search poll x r H τ x' r' H')
    (hx : x ∈ feasibleSet Φ c) : x' ∈ feasibleSet Φ c := by
  rcases hstep with ⟨tC, htC, ⟨_, rfl, _, _⟩ | ⟨_, tS, htS, ⟨_, rfl, _, _⟩ |
    ⟨_, tP, htP, ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩⟩⟩⟩
  exacts [htC.mem_feasibleSet hx, htS.mem_feasibleSet hx, htP.mem_feasibleSet hx, hx]

/-- `iteration_cdsm` preserves strict positivity of the poll step-size parameter when `0 < τ`. -/
theorem IsCDSMIteration.radius_pos
    (hstep : IsCDSMIteration Φ f c covering search poll x r H τ x' r' H')
    (hτ : 0 < τ) (hr : 0 < r) : 0 < r' := by
  rcases hstep with ⟨_, _, ⟨_, _, rfl, _⟩ | ⟨_, _, _, ⟨_, _, rfl, _⟩ |
    ⟨_, _, _, ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩⟩⟩⟩
  exacts [hr, hr, mul_pos hτ hr, mul_pos (inv_pos.mpr hτ) hr]

/-- `iteration_cdsm` never decreases the composite objective `f ∘ Φ`. -/
theorem IsCDSMIteration.objective_mono
    (hstep : IsCDSMIteration Φ f c covering search poll x r H τ x' r' H') :
    f (Φ x) ≤ f (Φ x') := by
  rcases hstep with ⟨_, _, ⟨hlt, rfl, _, _⟩ | ⟨_, _, _, ⟨hlt, rfl, _, _⟩ |
    ⟨_, _, _, ⟨hlt, rfl, _, _⟩ | ⟨_, rfl, _, _⟩⟩⟩⟩
  exacts [hlt.le, hlt.le, hlt.le, le_rfl]

/-- Every branch of `iteration_cdsm` enlarges the trial history by at least `covering x H`. -/
theorem IsCDSMIteration.covering_subset_history
    (hstep : IsCDSMIteration Φ f c covering search poll x r H τ x' r' H') :
    H ∪ covering x H ⊆ H' := by
  rcases hstep with ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩⟩
  exacts [Subset.rfl, Set.subset_union_left,
    Set.subset_union_left.trans Set.subset_union_left,
    Set.subset_union_left.trans Set.subset_union_left]

/-- If `x ∈ H ∩ feasibleSet Φ c` maximizes `f ∘ Φ` over `H ∩ feasibleSet Φ c`, then the output
`(x', H')` of `iteration_cdsm` satisfies `x' ∈ H' ∩ feasibleSet Φ c` and `x'` maximizes `f ∘ Φ`
over `H' ∩ feasibleSet Φ c`. -/
theorem IsCDSMIteration.isMaxOn_history
    (hstep : IsCDSMIteration Φ f c covering search poll x r H τ x' r' H')
    (hx_mem : x ∈ H ∩ feasibleSet Φ c) (hx_max : IsMaxOn (f ∘ Φ) (H ∩ feasibleSet Φ c) x) :
    x' ∈ H' ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (H' ∩ feasibleSet Φ c) x' := by
  rcases hstep with ⟨tC, htC, ⟨hltC, hx', _, hH'⟩ | ⟨hleC, tS, htS, ⟨hltS, hx', _, hH'⟩ |
    ⟨hleS, tP, htP, ⟨hltP, hx', _, hH'⟩ | ⟨hleP, hx', _, hH'⟩⟩⟩⟩ <;> rw [hx', hH']
  · have hm := htC.mem_inter_of_lt hltC
    refine ⟨⟨Or.inr hm.1, hm.2⟩, fun y ⟨hy, hyF⟩ ↦ ?_⟩
    rcases hy with hyH | hyC
    exacts [(hx_max ⟨hyH, hyF⟩).trans hltC.le, htC.le_of_lt ⟨hyC, hyF⟩]
  · have hm := htS.mem_inter_of_lt hltS
    refine ⟨⟨Or.inr hm.1, hm.2⟩, fun y ⟨hy, hyF⟩ ↦ ?_⟩
    rcases hy with (hyH | hyC) | hyS
    exacts [(hx_max ⟨hyH, hyF⟩).trans hltS.le,
      (htC.forall_le_of_not_lt (not_lt_of_ge hleC) y ⟨hyC, hyF⟩).trans hltS.le,
      htS.le_of_lt ⟨hyS, hyF⟩]
  · have hm := htP.mem_inter_of_lt hltP
    refine ⟨⟨Or.inr hm.1, hm.2⟩, fun y ⟨hy, hyF⟩ ↦ ?_⟩
    rcases hy with ((hyH | hyC) | hyS) | hyP
    exacts [(hx_max ⟨hyH, hyF⟩).trans hltP.le,
      (htC.forall_le_of_not_lt (not_lt_of_ge hleC) y ⟨hyC, hyF⟩).trans hltP.le,
      (htS.forall_le_of_not_lt (not_lt_of_ge hleS) y ⟨hyS, hyF⟩).trans hltP.le,
      htP.le_of_lt ⟨hyP, hyF⟩]
  · refine ⟨⟨Or.inl (Or.inl (Or.inl hx_mem.1)), hx_mem.2⟩, fun y ⟨hy, hyF⟩ ↦ ?_⟩
    rcases hy with ((hyH | hyC) | hyS) | hyP
    exacts [hx_max ⟨hyH, hyF⟩, htC.forall_le_of_not_lt (not_lt_of_ge hleC) y ⟨hyC, hyF⟩,
      htS.forall_le_of_not_lt (not_lt_of_ge hleS) y ⟨hyS, hyF⟩,
      htP.forall_le_of_not_lt (not_lt_of_ge hleP) y ⟨hyP, hyF⟩]

/-- Step existence for `IsCDSMIteration` whenever `covering x H ∩ feasibleSet Φ c` and
`poll x r H ∩ feasibleSet Φ c` are compact, `search x H` is finite, and `f ∘ Φ` is continuous on
`feasibleSet Φ c`. -/
theorem exists_isCDSMIteration_of_isCompact [TopologicalSpace X] (τ : ℝ)
    (hcont : ContinuousOn (f ∘ Φ) (feasibleSet Φ c))
    (hC : IsCompact (covering x H ∩ feasibleSet Φ c)) (hS : (search x H).Finite)
    (hP : IsCompact (poll x r H ∩ feasibleSet Φ c)) :
    ∃ (x' : X) (r' : ℝ) (H' : Set X),
      IsCDSMIteration Φ f c covering search poll x r H τ x' r' H' := by
  obtain ⟨tC, htC⟩ := exists_isFeasibleTrialSelection_of_isCompact hC
    (hcont.mono Set.inter_subset_right) x
  rcases lt_or_ge (f (Φ x)) (f (Φ tC)) with hltC | hleC
  · exact ⟨tC, r, H ∪ covering x H, tC, htC, Or.inl ⟨hltC, rfl, rfl, rfl⟩⟩
  · obtain ⟨tS, htS⟩ := exists_isFeasibleTrialSelection_of_finite hS x
    rcases lt_or_ge (f (Φ x)) (f (Φ tS)) with hltS | hleS
    · exact ⟨tS, r, H ∪ covering x H ∪ search x H, tC, htC,
        Or.inr ⟨hleC, tS, htS, Or.inl ⟨hltS, rfl, rfl, rfl⟩⟩⟩
    · obtain ⟨tP, htP⟩ := exists_isFeasibleTrialSelection_of_isCompact hP
        (hcont.mono Set.inter_subset_right) x
      rcases lt_or_ge (f (Φ x)) (f (Φ tP)) with hltP | hleP
      · exact ⟨tP, τ * r, H ∪ covering x H ∪ search x H ∪ poll x r H, tC, htC,
          Or.inr ⟨hleC, tS, htS, Or.inr ⟨hleS, tP, htP, Or.inl ⟨hltP, rfl, rfl, rfl⟩⟩⟩⟩
      · exact ⟨x, τ⁻¹ * r, H ∪ covering x H ∪ search x H ∪ poll x r H, tC, htC,
          Or.inr ⟨hleC, tS, htS, Or.inr ⟨hleS, tP, htP, Or.inr ⟨hleP, rfl, rfl, rfl⟩⟩⟩⟩

end CDSMStep

section CDSMSeq
variable {X : Type*} {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {covering search : X → Set X → Set X} {poll : X → ℝ → Set X → Set X}
  {τ : ℝ} {x : ℕ → X} {r : ℕ → ℝ} {H : ℕ → Set X}

/-- Trajectory recurrence of the Covering Direct Search Method: `1 < τ`, feasible initial point
`x 0 ∈ feasibleSet Φ c`, positive initial radius `0 < r 0`, initial history `H 0 = {x 0}`, and
sequential `IsCDSMIteration` updates for all `k : ℕ`. -/
def IsCDSMSequence (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τ : ℝ) (x : ℕ → X) (r : ℕ → ℝ) (H : ℕ → Set X) : Prop :=
  1 < τ ∧ x 0 ∈ feasibleSet Φ c ∧ 0 < r 0 ∧ H 0 = {x 0} ∧
    ∀ k : ℕ, IsCDSMIteration Φ f c covering search poll
      (x k) (r k) (H k) τ (x (k + 1)) (r (k + 1)) (H (k + 1))

lemma isCDSMSequence_def (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τ : ℝ) (x : ℕ → X) (r : ℕ → ℝ) (H : ℕ → Set X) :
    IsCDSMSequence Φ f c covering search poll τ x r H =
      (1 < τ ∧ x 0 ∈ feasibleSet Φ c ∧ 0 < r 0 ∧ H 0 = {x 0} ∧
        ∀ k : ℕ, IsCDSMIteration Φ f c covering search poll
          (x k) (r k) (H k) τ (x (k + 1)) (r (k + 1)) (H (k + 1))) := by rfl

@[grind =] lemma isCDSMSequence_iff :
    IsCDSMSequence Φ f c covering search poll τ x r H ↔
      1 < τ ∧ x 0 ∈ feasibleSet Φ c ∧ 0 < r 0 ∧ H 0 = {x 0} ∧
        ∀ k : ℕ, IsCDSMIteration Φ f c covering search poll
          (x k) (r k) (H k) τ (x (k + 1)) (r (k + 1)) (H (k + 1)) := Iff.rfl

/-- Full specification of a run of the Covering Direct Search Method on a real normed space `X`,
combining valid `covering`, `search`, and `poll` operators with `IsCDSMSequence`. -/
def IsCDSMRun [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τ : ℝ) (x : ℕ → X) (r : ℕ → ℝ) (H : ℕ → Set X) : Prop :=
  IsCoveringOperator covering ∧ IsSearchOperator search ∧ IsPollOperator poll ∧
    IsCDSMSequence Φ f c covering search poll τ x r H

lemma isCDSMRun_def [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τ : ℝ) (x : ℕ → X) (r : ℕ → ℝ) (H : ℕ → Set X) :
    IsCDSMRun Φ f c covering search poll τ x r H =
      (IsCoveringOperator covering ∧ IsSearchOperator search ∧ IsPollOperator poll ∧
        IsCDSMSequence Φ f c covering search poll τ x r H) := by rfl

@[grind =] lemma isCDSMRun_iff [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsCDSMRun Φ f c covering search poll τ x r H ↔
      IsCoveringOperator covering ∧ IsSearchOperator search ∧ IsPollOperator poll ∧
        IsCDSMSequence Φ f c covering search poll τ x r H := Iff.rfl

/-- Every iterate `x k` of `IsCDSMSequence` belongs to `H k ∩ feasibleSet Φ c` and maximizes
`f ∘ Φ` over `H k ∩ feasibleSet Φ c`. -/
theorem IsCDSMSequence.isMaxOn_history
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) (k : ℕ) :
    x k ∈ H k ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (H k ∩ feasibleSet Φ c) (x k) := by
  rcases hseq with ⟨_, hx0, _, hH0, hstep⟩
  induction k with
  | zero =>
    refine ⟨⟨by simp [hH0], hx0⟩, fun y hy ↦ ?_⟩
    have hyx : y = x 0 := by simpa [hH0] using hy.1
    exact hyx ▸ le_rfl
  | succ k ih => exact (hstep k).isMaxOn_history ih.1 ih.2

/-- Every iterate `x k` of `IsCDSMSequence` is feasible. -/
theorem IsCDSMSequence.mem_feasibleSet
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) (k : ℕ) :
    x k ∈ feasibleSet Φ c := (hseq.isMaxOn_history k).1.2

/-- Every poll step-size `r k` of `IsCDSMSequence` is strictly positive. -/
theorem IsCDSMSequence.radius_pos
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) (k : ℕ) : 0 < r k := by
  rcases hseq with ⟨hτ, _, hr0, _, hstep⟩
  induction k with
  | zero => exact hr0
  | succ k ih => exact (hstep k).radius_pos (zero_lt_one.trans hτ) ih

/-- Every trial history `H k` of `IsCDSMSequence` is nonempty. -/
theorem IsCDSMSequence.history_nonempty
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) (k : ℕ) : (H k).Nonempty :=
  ⟨x k, (hseq.isMaxOn_history k).1.1⟩

/-- Every step of `IsCDSMSequence` enlarges `H k` by at least `covering (x k) (H k)`. -/
theorem IsCDSMSequence.covering_subset_history_succ
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) (k : ℕ) :
    H k ∪ covering (x k) (H k) ⊆ H (k + 1) := (hseq.2.2.2.2 k).covering_subset_history

/-- One-step monotonicity of `f ∘ Φ` along `IsCDSMSequence`. -/
theorem IsCDSMSequence.objective_step_mono
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) (k : ℕ) :
    f (Φ (x k)) ≤ f (Φ (x (k + 1))) := (hseq.2.2.2.2 k).objective_mono

/-- Global monotonicity `k ↦ f (Φ (x k))` along `IsCDSMSequence`. -/
theorem IsCDSMSequence.monotone_objective
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) :
    Monotone (fun k ↦ f (Φ (x k))) := monotone_nat_of_le_succ hseq.objective_step_mono

end CDSMSeq

section CDSMExistenceAndConvergence
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {covering : X → Set X → Set X} {search : X → Set X → Set X}
  {poll : X → ℝ → Set X → Set X}

/-- Constructive sequence existence for `IsCDSMSequence` on a finite-dimensional real normed space
when `poll x r H ∩ feasibleSet Φ c` is compact for all `(x, r, H)`. -/
theorem exists_isCDSMSequence
    (hprob : IsRegularCompositeProblem Φ f c) (hcov : IsCoveringOperator covering)
    (hsearch : IsSearchOperator search)
    (hpoll_comp : ∀ x r H, IsCompact (poll x r H ∩ feasibleSet Φ c))
    {τ : ℝ} (hτ : 1 < τ) {x₀ : X} (hx₀ : x₀ ∈ feasibleSet Φ c) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (x : ℕ → X) (r : ℕ → ℝ) (H : ℕ → Set X),
      x 0 = x₀ ∧ r 0 = r₀ ∧ IsCDSMSequence Φ f c covering search poll τ x r H := by
  classical
  let State := { s : X × ℝ × Set X // s.2.2.Nonempty }
  have hnext : ∀ s : State, ∃ s' : State,
      IsCDSMIteration Φ f c covering search poll
        s.1.1 s.1.2.1 s.1.2.2 τ s'.1.1 s'.1.2.1 s'.1.2.2 := by
    intro s
    have hC_comp : IsCompact (covering s.1.1 s.1.2.2 ∩ feasibleSet Φ c) :=
      (hcov.isCompact s.1.1 s.2).inter_right hprob.isClosed_feasibleSet
    obtain ⟨x', r', H', hiter⟩ := exists_isCDSMIteration_of_isCompact τ
      hprob.continuous_composite.continuousOn hC_comp (hsearch.finite s.1.1 s.1.2.2)
      (hpoll_comp s.1.1 s.1.2.1 s.1.2.2)
    have hH'_ne : H'.Nonempty :=
      s.2.mono (Set.subset_union_left.trans hiter.covering_subset_history)
    exact ⟨⟨(x', r', H'), hH'_ne⟩, hiter⟩
  let step : State → State := fun s ↦ (hnext s).choose
  let sSeq : ℕ → State := fun k ↦ step^[k] ⟨(x₀, r₀, {x₀}), Set.singleton_nonempty x₀⟩
  refine ⟨fun k ↦ (sSeq k).1.1, fun k ↦ (sSeq k).1.2.1, fun k ↦ (sSeq k).1.2.2,
    rfl, rfl, hτ, hx₀, hr₀, rfl, fun k ↦ ?_⟩
  have hsucc : sSeq (k + 1) = step (sSeq k) := Function.iterate_succ_apply' step k _
  dsimp only; rw [hsucc]; exact (hnext (sSeq k)).choose_spec

/-- Constructive existence of a full `IsCDSMRun` when `poll x r H ∩ feasibleSet Φ c` is compact. -/
theorem exists_isCDSMRun
    (hprob : IsRegularCompositeProblem Φ f c) (hcov : IsCoveringOperator covering)
    (hsearch : IsSearchOperator search) (hpoll : IsPollOperator poll)
    (hpoll_comp : ∀ x r H, IsCompact (poll x r H ∩ feasibleSet Φ c))
    {τ : ℝ} (hτ : 1 < τ) {x₀ : X} (hx₀ : x₀ ∈ feasibleSet Φ c) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (x : ℕ → X) (r : ℕ → ℝ) (H : ℕ → Set X),
      x 0 = x₀ ∧ r 0 = r₀ ∧ IsCDSMRun Φ f c covering search poll τ x r H := by
  obtain ⟨x, r, H, hx0, hr0, hseq⟩ :=
    exists_isCDSMSequence hprob hcov hsearch hpoll_comp hτ hx₀ hr₀
  exact ⟨x, r, H, hx0, hr0, hcov, hsearch, hpoll, hseq⟩

/-- Constructive existence of `IsCDSMRun` for any finite-valued `poll` operator (such as
`orthoMadsPoll`, `coordPollEuclidean`, or `coordPollPi`). -/
theorem exists_isCDSMRun_of_finite_poll
    (hprob : IsRegularCompositeProblem Φ f c) (hcov : IsCoveringOperator covering)
    (hsearch : IsSearchOperator search) (hpoll : IsPollOperator poll)
    (hpoll_fin : ∀ x r H, (poll x r H).Finite)
    {τ : ℝ} (hτ : 1 < τ) {x₀ : X} (hx₀ : x₀ ∈ feasibleSet Φ c) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (x : ℕ → X) (r : ℕ → ℝ) (H : ℕ → Set X),
      x 0 = x₀ ∧ r 0 = r₀ ∧ IsCDSMRun Φ f c covering search poll τ x r H :=
  exists_isCDSMRun hprob hcov hsearch hpoll
    (fun x r H ↦ ((hpoll_fin x r H).inter_of_left _).isCompact) hτ hx₀ hr₀

/-- Cluster-point existence and local optimality for any `IsCDSMSequence` driven by an
`IsCoveringOperator` on a regular composite problem. -/
theorem convergence_cdsm_of_isCDSMSequence
    {τ : ℝ} {x : ℕ → X} {r : ℕ → ℝ} {H : ℕ → Set X}
    (hprob : IsRegularCompositeProblem Φ f c) (hcov : IsCoveringOperator covering)
    (hseq : IsCDSMSequence Φ f c covering search poll τ x r H) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop x) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop x → IsLocalSolution Φ f c xStar := by
  have habb := audet_bouchet_bourdin_covering_convergence
    hprob.continuous_composite.continuousOn (isAmple_iff.mp hprob.isAmple_feasibleSet)
    hprob.isCompact_feasibleSet hcov (hseq.mem_feasibleSet 0) (hseq.history_nonempty 0)
    hseq.covering_subset_history_succ (fun k ↦ hseq.isMaxOn_history (k + 1))
  refine ⟨habb.1, fun xStar hxStar ↦ ?_⟩
  obtain ⟨hxF, _, hloc⟩ := habb.2 xStar hxStar
  exact isLocalSolution_iff.mpr ⟨hxF, hloc⟩

/-- Convergence of the Covering Direct Search Method: every run `IsCDSMRun` solving a regular
composite problem on a finite-dimensional real normed space generates an incumbent sequence `x`
admitting at least one cluster point, and every cluster point of `x` is a local solution. -/
theorem convergence_cdsm
    {τ : ℝ} {x : ℕ → X} {r : ℕ → ℝ} {H : ℕ → Set X}
    (hprob : IsRegularCompositeProblem Φ f c)
    (hrun : IsCDSMRun Φ f c covering search poll τ x r H) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop x) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop x → IsLocalSolution Φ f c xStar :=
  convergence_cdsm_of_isCDSMSequence hprob hrun.1 hrun.2.2.2

end CDSMExistenceAndConvergence

end CDSM

/-! ### 3. Hybrid Directional-Attack and CDSM Algorithm, Convergence, and Resilience -/

section Hybrid

/-- One directional-attack step `iteration_attack` from state `(x, r, H)` with parameter `τ`:
1. Form `TA = (fun d ↦ x + d) '' attack x r` and select `tA` via `IsFeasibleTrialSelection`;
2. If `f (Φ x) < f (Φ tA)`, return `(tA, τ * r, H ∪ TA)`;
3. Otherwise (`f (Φ tA) ≤ f (Φ x)`), return `(x, τ⁻¹ * r, H ∪ TA)`. -/
def IsAttackIteration {X : Type*} [Add X] {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (attack : X → ℝ → Set X)
    (x : X) (r : ℝ) (H : Set X) (τ : ℝ) (xSharp : X) (r' : ℝ) (HSharp : Set X) : Prop :=
  let TA : Set X := (fun d ↦ x + d) '' attack x r
  ∃ tA : X, IsFeasibleTrialSelection Φ f c TA x tA ∧
    ((f (Φ x) < f (Φ tA) ∧ xSharp = tA ∧ r' = τ * r ∧ HSharp = H ∪ TA) ∨
      (f (Φ tA) ≤ f (Φ x) ∧ xSharp = x ∧ r' = τ⁻¹ * r ∧ HSharp = H ∪ TA))

lemma isAttackIteration_def {X : Type*} [Add X] {m p : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (attack : X → ℝ → Set X)
    (x : X) (r : ℝ) (H : Set X) (τ : ℝ) (xSharp : X) (r' : ℝ) (HSharp : Set X) :
    IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp =
      (let TA : Set X := (fun d ↦ x + d) '' attack x r
       ∃ tA : X, IsFeasibleTrialSelection Φ f c TA x tA ∧
         ((f (Φ x) < f (Φ tA) ∧ xSharp = tA ∧ r' = τ * r ∧ HSharp = H ∪ TA) ∨
           (f (Φ tA) ≤ f (Φ x) ∧ xSharp = x ∧ r' = τ⁻¹ * r ∧ HSharp = H ∪ TA))) := by rfl

section AttackStep
variable {X : Type*} [Add X] {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {attack : X → ℝ → Set X} {x xSharp : X} {r r' τ : ℝ} {H HSharp : Set X}

@[grind =] lemma isAttackIteration_iff :
    IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp ↔
      let TA : Set X := (fun d ↦ x + d) '' attack x r
      ∃ tA : X, IsFeasibleTrialSelection Φ f c TA x tA ∧
        ((f (Φ x) < f (Φ tA) ∧ xSharp = tA ∧ r' = τ * r ∧ HSharp = H ∪ TA) ∨
          (f (Φ tA) ≤ f (Φ x) ∧ xSharp = x ∧ r' = τ⁻¹ * r ∧ HSharp = H ∪ TA)) := Iff.rfl

/-- `iteration_attack` preserves feasibility of the incumbent even for an arbitrary unconstrained
heuristic `attack : X → ℝ → Set X`, because infeasible trial points are filtered out when forming
`TA ∩ feasibleSet Φ c`. -/
theorem IsAttackIteration.mem_feasibleSet
    (hstep : IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp)
    (hx : x ∈ feasibleSet Φ c) : xSharp ∈ feasibleSet Φ c := by
  rcases hstep with ⟨tA, htA, ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩⟩
  exacts [htA.mem_feasibleSet hx, hx]

/-- `iteration_attack` preserves strict positivity of the attack radius when `0 < τ`. -/
theorem IsAttackIteration.radius_pos
    (hstep : IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp)
    (hτ : 0 < τ) (hr : 0 < r) : 0 < r' := by
  rcases hstep with ⟨_, _, ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩⟩
  exacts [mul_pos hτ hr, mul_pos (inv_pos.mpr hτ) hr]

/-- `iteration_attack` never decreases the composite objective `f ∘ Φ`. -/
theorem IsAttackIteration.objective_mono
    (hstep : IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp) :
    f (Φ x) ≤ f (Φ xSharp) := by
  rcases hstep with ⟨_, _, ⟨hlt, rfl, _, _⟩ | ⟨_, rfl, _, _⟩⟩
  exacts [hlt.le, le_rfl]

/-- `iteration_attack` enlarges the trial history `H` to `H ∪ (fun d ↦ x + d) '' attack x r`. -/
theorem IsAttackIteration.history_subset
    (hstep : IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp) : H ⊆ HSharp := by
  rcases hstep with ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ <;> exact Set.subset_union_left

/-- If `x ∈ H ∩ feasibleSet Φ c` maximizes `f ∘ Φ` over `H ∩ feasibleSet Φ c`, then the output
`(xSharp, HSharp)` of `iteration_attack` satisfies `xSharp ∈ HSharp ∩ feasibleSet Φ c` and
`xSharp` maximizes `f ∘ Φ` over `HSharp ∩ feasibleSet Φ c`. -/
theorem IsAttackIteration.isMaxOn_history
    (hstep : IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp)
    (hx_mem : x ∈ H ∩ feasibleSet Φ c) (hx_max : IsMaxOn (f ∘ Φ) (H ∩ feasibleSet Φ c) x) :
    xSharp ∈ HSharp ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (HSharp ∩ feasibleSet Φ c) xSharp := by
  rcases hstep with ⟨tA, htA, ⟨hltA, hxS, _, hHS⟩ | ⟨hleA, hxS, _, hHS⟩⟩ <;> rw [hxS, hHS]
  · have hm := htA.mem_inter_of_lt hltA
    refine ⟨⟨Or.inr hm.1, hm.2⟩, fun y ⟨hy, hyF⟩ ↦ ?_⟩
    rcases hy with hyH | hyA
    exacts [(hx_max ⟨hyH, hyF⟩).trans hltA.le, htA.le_of_lt ⟨hyA, hyF⟩]
  · refine ⟨⟨Or.inl hx_mem.1, hx_mem.2⟩, fun y ⟨hy, hyF⟩ ↦ ?_⟩
    rcases hy with hyH | hyA
    exacts [hx_max ⟨hyH, hyF⟩, htA.forall_le_of_not_lt (not_lt_of_ge hleA) y ⟨hyA, hyF⟩]

/-- Step existence for `IsAttackIteration` whenever
`((fun d ↦ x + d) '' attack x r) ∩ feasibleSet Φ c` is compact and `f ∘ Φ` is continuous on
`feasibleSet Φ c`. -/
theorem exists_isAttackIteration_of_isCompact [TopologicalSpace X] (τ : ℝ)
    (hcont : ContinuousOn (f ∘ Φ) (feasibleSet Φ c))
    (hA : IsCompact (((fun d ↦ x + d) '' attack x r) ∩ feasibleSet Φ c)) :
    ∃ (xSharp : X) (r' : ℝ) (HSharp : Set X),
      IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp := by
  let TA : Set X := (fun d ↦ x + d) '' attack x r
  obtain ⟨tA, htA⟩ := exists_isFeasibleTrialSelection_of_isCompact hA
    (hcont.mono Set.inter_subset_right) x
  rcases lt_or_ge (f (Φ x)) (f (Φ tA)) with hltA | hleA
  · exact ⟨tA, τ * r, H ∪ TA, tA, htA, Or.inl ⟨hltA, rfl, rfl, rfl⟩⟩
  · exact ⟨x, τ⁻¹ * r, H ∪ TA, tA, htA, Or.inr ⟨hleA, rfl, rfl, rfl⟩⟩

end AttackStep

section HybridSeq
variable {X : Type*} {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X}
  {covering search : X → Set X → Set X} {poll : X → ℝ → Set X → Set X}
  {τA τC : ℝ} {x xS : ℕ → X} {rA rC : ℕ → ℝ} {H HS : ℕ → Set X}

/-- Trajectory recurrence of the hybrid algorithm alternating `iteration_attack` and
`iteration_cdsm` at every iteration `k : ℕ`, formulated for any (possibly heuristic or
constraint-violating) map `attack : X → ℝ → Set X`. -/
def IsHybridSequence [Add X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (attack : X → ℝ → Set X)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τAtck τCdsm : ℝ) (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X) : Prop :=
  1 < τAtck ∧ 1 < τCdsm ∧ x 0 ∈ feasibleSet Φ c ∧ 0 < rAtck 0 ∧ 0 < rCdsm 0 ∧ H 0 = {x 0} ∧
    (∀ k : ℕ, IsAttackIteration Φ f c attack
      (x k) (rAtck k) (H k) τAtck (xSharp k) (rAtck (k + 1)) (HSharp k)) ∧
    (∀ k : ℕ, IsCDSMIteration Φ f c covering search poll
      (xSharp k) (rCdsm k) (HSharp k) τCdsm (x (k + 1)) (rCdsm (k + 1)) (H (k + 1)))

lemma isHybridSequence_def [Add X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (attack : X → ℝ → Set X)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τAtck τCdsm : ℝ) (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X) :
    IsHybridSequence Φ f c attack covering search poll τAtck τCdsm x xSharp rAtck rCdsm H HSharp =
      (1 < τAtck ∧ 1 < τCdsm ∧ x 0 ∈ feasibleSet Φ c ∧ 0 < rAtck 0 ∧ 0 < rCdsm 0 ∧ H 0 = {x 0} ∧
        (∀ k : ℕ, IsAttackIteration Φ f c attack
          (x k) (rAtck k) (H k) τAtck (xSharp k) (rAtck (k + 1)) (HSharp k)) ∧
        (∀ k : ℕ, IsCDSMIteration Φ f c covering search poll
          (xSharp k) (rCdsm k) (HSharp k) τCdsm (x (k + 1)) (rCdsm (k + 1)) (H (k + 1)))) := by
  rfl

@[grind =] lemma isHybridSequence_iff [Add X] :
    IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS ↔
      1 < τA ∧ 1 < τC ∧ x 0 ∈ feasibleSet Φ c ∧ 0 < rA 0 ∧ 0 < rC 0 ∧ H 0 = {x 0} ∧
        (∀ k : ℕ, IsAttackIteration Φ f c attack (x k) (rA k) (H k) τA (xS k) (rA (k + 1)) (HS k)) ∧
        (∀ k : ℕ, IsCDSMIteration Φ f c covering search poll
          (xS k) (rC k) (HS k) τC (x (k + 1)) (rC (k + 1)) (H (k + 1))) := Iff.rfl

/-- Full specification of a run of the hybrid directional-attack and CDSM algorithm on a real
normed space `X`, combining `IsAttackOperator`, `IsCoveringOperator`, `IsSearchOperator`,
`IsPollOperator`, and `IsHybridSequence`. -/
def IsHybridRun [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (attack : X → ℝ → Set X)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τAtck τCdsm : ℝ) (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X) : Prop :=
  IsAttackOperator Φ f c L attack ∧ IsCoveringOperator covering ∧
    IsSearchOperator search ∧ IsPollOperator poll ∧
    IsHybridSequence Φ f c attack covering search poll τAtck τCdsm x xSharp rAtck rCdsm H HSharp

lemma isHybridRun_def [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (attack : X → ℝ → Set X)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τAtck τCdsm : ℝ) (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X) :
    IsHybridRun Φ f c L attack covering search poll τAtck τCdsm x xSharp rAtck rCdsm H HSharp =
      (IsAttackOperator Φ f c L attack ∧ IsCoveringOperator covering ∧
        IsSearchOperator search ∧ IsPollOperator poll ∧
        IsHybridSequence Φ f c attack covering search poll τAtck τCdsm
          x xSharp rAtck rCdsm H HSharp) := by rfl

@[grind =] lemma isHybridRun_iff [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsHybridRun Φ f c L attack covering search poll τA τC x xS rA rC H HS ↔
      IsAttackOperator Φ f c L attack ∧ IsCoveringOperator covering ∧
        IsSearchOperator search ∧ IsPollOperator poll ∧
        IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS := Iff.rfl

/-- Simultaneous inductive invariant for `IsHybridSequence`: for every `k : ℕ`, `x k` maximizes
`f ∘ Φ` over `H k ∩ feasibleSet Φ c` and `xSharp k` maximizes `f ∘ Φ` over
`HSharp k ∩ feasibleSet Φ c` (without requiring `IsAttackOperator` on `attack`). -/
theorem IsHybridSequence.isMaxOn_H_and_HSharp [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) :
    (x k ∈ H k ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (H k ∩ feasibleSet Φ c) (x k)) ∧
      (xS k ∈ HS k ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (HS k ∩ feasibleSet Φ c) (xS k)) := by
  rcases hseq with ⟨_, _, hx0, _, _, hH0, hatck, hcdsm⟩
  induction k with
  | zero =>
    have hx0_max : x 0 ∈ H 0 ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (H 0 ∩ feasibleSet Φ c) (x 0) := by
      refine ⟨⟨by simp [hH0], hx0⟩, fun y hy ↦ ?_⟩
      have hyx : y = x 0 := by simpa [hH0] using hy.1
      exact hyx ▸ le_rfl
    exact ⟨hx0_max, (hatck 0).isMaxOn_history hx0_max.1 hx0_max.2⟩
  | succ k ih =>
    have hx_succ := (hcdsm k).isMaxOn_history ih.2.1 ih.2.2
    exact ⟨hx_succ, (hatck (k + 1)).isMaxOn_history hx_succ.1 hx_succ.2⟩

/-- Every post-CDSM iterate `x k` maximizes `f ∘ Φ` over `H k ∩ feasibleSet Φ c`. -/
theorem IsHybridSequence.isMaxOn_H [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : x k ∈ H k ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (H k ∩ feasibleSet Φ c) (x k) :=
  (hseq.isMaxOn_H_and_HSharp k).1

/-- Every post-attack iterate `xSharp k` maximizes `f ∘ Φ` over `HSharp k ∩ feasibleSet Φ c`. -/
theorem IsHybridSequence.isMaxOn_HSharp [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) :
    xS k ∈ HS k ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (HS k ∩ feasibleSet Φ c) (xS k) :=
  (hseq.isMaxOn_H_and_HSharp k).2

/-- Feasibility resilience of `x k`: `x k ∈ feasibleSet Φ c` holds for all `k : ℕ`. -/
theorem IsHybridSequence.x_mem_feasibleSet [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : x k ∈ feasibleSet Φ c := (hseq.isMaxOn_H k).1.2

/-- Feasibility resilience of `xSharp k`: `xSharp k ∈ feasibleSet Φ c` holds for all `k : ℕ`. -/
theorem IsHybridSequence.xSharp_mem_feasibleSet [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : xS k ∈ feasibleSet Φ c := (hseq.isMaxOn_HSharp k).1.2

/-- Every history `H k` along `IsHybridSequence` is nonempty. -/
theorem IsHybridSequence.H_nonempty [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : (H k).Nonempty := ⟨x k, (hseq.isMaxOn_H k).1.1⟩

/-- Every post-attack history `HSharp k` along `IsHybridSequence` is nonempty. -/
theorem IsHybridSequence.HSharp_nonempty [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : (HS k).Nonempty := ⟨xS k, (hseq.isMaxOn_HSharp k).1.1⟩

/-- Strict positivity of both `rA k` and `rC k` for all `k : ℕ`. -/
theorem IsHybridSequence.radii_pos [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : 0 < rA k ∧ 0 < rC k := by
  rcases hseq with ⟨hτA, hτC, _, hrA0, hrC0, _, hatck, hcdsm⟩
  induction k with
  | zero => exact ⟨hrA0, hrC0⟩
  | succ k ih =>
    exact ⟨(hatck k).radius_pos (zero_lt_one.trans hτA) ih.1,
      (hcdsm k).radius_pos (zero_lt_one.trans hτC) ih.2⟩

/-- Covering-step inclusion `HSharp k ∪ covering (xSharp k) (HSharp k) ⊆ HSharp (k + 1)`. -/
theorem IsHybridSequence.covering_subset_HSharp_succ [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : HS k ∪ covering (xS k) (HS k) ⊆ HS (k + 1) :=
  (hseq.2.2.2.2.2.2.2 k).covering_subset_history.trans (hseq.2.2.2.2.2.2.1 (k + 1)).history_subset

/-- Monotonicity of `f ∘ Φ` across the attack half-step `f (Φ (x k)) ≤ f (Φ (xSharp k))`. -/
theorem IsHybridSequence.objective_le_xSharp [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : f (Φ (x k)) ≤ f (Φ (xS k)) := (hseq.2.2.2.2.2.2.1 k).objective_mono

/-- Monotonicity of `f ∘ Φ` across the CDSM half-step `f (Φ (xSharp k)) ≤ f (Φ (x (k + 1)))`. -/
theorem IsHybridSequence.objective_xSharp_le_succ [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS)
    (k : ℕ) : f (Φ (xS k)) ≤ f (Φ (x (k + 1))) := (hseq.2.2.2.2.2.2.2 k).objective_mono

/-- Monotonicity of `k ↦ f (Φ (x k))` along `IsHybridSequence`. -/
theorem IsHybridSequence.monotone_objective_x [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS) :
    Monotone (fun k ↦ f (Φ (x k))) :=
  monotone_nat_of_le_succ fun k ↦
    (hseq.objective_le_xSharp k).trans (hseq.objective_xSharp_le_succ k)

/-- Monotonicity of `k ↦ f (Φ (xSharp k))` along `IsHybridSequence`. -/
theorem IsHybridSequence.monotone_objective_xSharp [Add X]
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xS rA rC H HS) :
    Monotone (fun k ↦ f (Φ (xS k))) :=
  monotone_nat_of_le_succ fun k ↦
    (hseq.objective_xSharp_le_succ k).trans (hseq.objective_le_xSharp (k + 1))

end HybridSeq

/-- Under `IsAttackOperator Φ f c L attack` with `0 ≤ r`, `iteration_attack` moves the incumbent by
at most `r` (`dist xSharp x ≤ r`). -/
theorem IsAttackIteration.dist_le_of_isAttackOperator {X : Type*} [NormedAddCommGroup X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X}
    (hatck : IsAttackOperator Φ f c L attack) {x xSharp : X} {r r' τ : ℝ} {H HSharp : Set X}
    (hr : 0 ≤ r) (hstep : IsAttackIteration Φ f c attack x r H τ xSharp r' HSharp) :
    dist xSharp x ≤ r := by
  rcases hstep with ⟨tA, htA, ⟨hltA, hxS, _, _⟩ | ⟨_, hxS, _, _⟩⟩ <;> rw [hxS]
  · obtain ⟨⟨d, hd, rfl⟩, _⟩ := htA.mem_inter_of_lt hltA
    have hd_ball := (mem_feasibleAttackSet_iff.mp ((isAttackOperator_iff.mp hatck x hr) hd)).1
    simpa [Metric.mem_closedBall, dist_add_self_left] using hd_ball
  · simp [hr]

section HybridExistenceAndConvergence
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
  {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {attack : X → ℝ → Set X}
  {covering search : X → Set X → Set X} {poll : X → ℝ → Set X → Set X}

/-- Constructive existence of `IsHybridSequence` on a finite-dimensional real normed space whenever
`((fun d ↦ x + d) '' attack x r) ∩ feasibleSet Φ c` and `poll x r H ∩ feasibleSet Φ c` are compact
for all inputs. -/
theorem exists_isHybridSequence
    (hprob : IsRegularCompositeProblem Φ f c) (hcov : IsCoveringOperator covering)
    (hsearch : IsSearchOperator search)
    (hatck_comp : ∀ x r, IsCompact (((fun d ↦ x + d) '' attack x r) ∩ feasibleSet Φ c))
    (hpoll_comp : ∀ x r H, IsCompact (poll x r H ∩ feasibleSet Φ c))
    {τAtck τCdsm : ℝ} (hτA : 1 < τAtck) (hτC : 1 < τCdsm) {x₀ : X} (hx₀ : x₀ ∈ feasibleSet Φ c)
    {rA₀ rC₀ : ℝ} (hrA₀ : 0 < rA₀) (hrC₀ : 0 < rC₀) :
    ∃ (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X),
      x 0 = x₀ ∧ rAtck 0 = rA₀ ∧ rCdsm 0 = rC₀ ∧
        IsHybridSequence Φ f c attack covering search poll
          τAtck τCdsm x xSharp rAtck rCdsm H HSharp := by
  classical
  let State := { s : X × ℝ × ℝ × Set X // s.2.2.2.Nonempty }
  have hAtck : ∀ s : State, ∃ mid : X × ℝ × Set X,
      IsAttackIteration Φ f c attack s.1.1 s.1.2.1 s.1.2.2.2 τAtck mid.1 mid.2.1 mid.2.2 ∧
        mid.2.2.Nonempty := fun s ↦ by
    obtain ⟨xS, rA', HS, hA⟩ := exists_isAttackIteration_of_isCompact
      (H := s.1.2.2.2) τAtck hprob.continuous_composite.continuousOn (hatck_comp s.1.1 s.1.2.1)
    exact ⟨(xS, rA', HS), hA, s.2.mono hA.history_subset⟩
  let midOf : State → X × ℝ × Set X := fun s ↦ (hAtck s).choose
  have hCdsm : ∀ s : State, ∃ next : State,
      IsCDSMIteration Φ f c covering search poll (midOf s).1 s.1.2.2.1 (midOf s).2.2 τCdsm
        next.1.1 next.1.2.2.1 next.1.2.2.2 ∧ next.1.2.1 = (midOf s).2.1 := fun s ↦ by
    have hHS_ne : (midOf s).2.2.Nonempty := (hAtck s).choose_spec.2
    have hC_comp := (hcov.isCompact (midOf s).1 hHS_ne).inter_right hprob.isClosed_feasibleSet
    obtain ⟨x', rC', H', hC⟩ := exists_isCDSMIteration_of_isCompact τCdsm
      hprob.continuous_composite.continuousOn hC_comp (hsearch.finite (midOf s).1 (midOf s).2.2)
      (hpoll_comp (midOf s).1 s.1.2.2.1 (midOf s).2.2)
    exact ⟨⟨(x', (midOf s).2.1, rC', H'),
      hHS_ne.mono (Set.subset_union_left.trans hC.covering_subset_history)⟩, hC, rfl⟩
  let step : State → State := fun s ↦ (hCdsm s).choose
  let sSeq : ℕ → State := fun k ↦ step^[k] ⟨(x₀, rA₀, rC₀, {x₀}), Set.singleton_nonempty x₀⟩
  refine ⟨fun k ↦ (sSeq k).1.1, fun k ↦ (midOf (sSeq k)).1,
    fun k ↦ (sSeq k).1.2.1, fun k ↦ (sSeq k).1.2.2.1,
    fun k ↦ (sSeq k).1.2.2.2, fun k ↦ (midOf (sSeq k)).2.2,
    rfl, rfl, rfl, hτA, hτC, hx₀, hrA₀, hrC₀, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hsucc : sSeq (k + 1) = step (sSeq k) := Function.iterate_succ_apply' step k _
    have hrA_eq : (sSeq (k + 1)).1.2.1 = (midOf (sSeq k)).2.1 := by
      rw [hsucc]; exact (hCdsm (sSeq k)).choose_spec.2
    dsimp only; rw [hrA_eq]; exact (hAtck (sSeq k)).choose_spec.1
  · have hsucc : sSeq (k + 1) = step (sSeq k) := Function.iterate_succ_apply' step k _
    dsimp only; rw [hsucc]; exact (hCdsm (sSeq k)).choose_spec.1

/-- Constructive existence of a full `IsHybridRun` when `attack` and `poll` produce trial sets
whose feasible intersections are compact. -/
theorem exists_isHybridRun
    (hprob : IsRegularCompositeProblem Φ f c) (hatck : IsAttackOperator Φ f c L attack)
    (hcov : IsCoveringOperator covering) (hsearch : IsSearchOperator search)
    (hpoll : IsPollOperator poll)
    (hatck_comp : ∀ x r, IsCompact (((fun d ↦ x + d) '' attack x r) ∩ feasibleSet Φ c))
    (hpoll_comp : ∀ x r H, IsCompact (poll x r H ∩ feasibleSet Φ c))
    {τAtck τCdsm : ℝ} (hτA : 1 < τAtck) (hτC : 1 < τCdsm) {x₀ : X} (hx₀ : x₀ ∈ feasibleSet Φ c)
    {rA₀ rC₀ : ℝ} (hrA₀ : 0 < rA₀) (hrC₀ : 0 < rC₀) :
    ∃ (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X),
      x 0 = x₀ ∧ rAtck 0 = rA₀ ∧ rCdsm 0 = rC₀ ∧
        IsHybridRun Φ f c L attack covering search poll
          τAtck τCdsm x xSharp rAtck rCdsm H HSharp := by
  obtain ⟨x, xSharp, rAtck, rCdsm, H, HSharp, hx0, hrA0, hrC0, hseq⟩ :=
    exists_isHybridSequence hprob hcov hsearch hatck_comp hpoll_comp hτA hτC hx₀ hrA₀ hrC₀
  exact ⟨x, xSharp, rAtck, rCdsm, H, HSharp, hx0, hrA0, hrC0, hatck, hcov, hsearch, hpoll, hseq⟩

/-- Resilient cluster-point convergence of the hybrid algorithm: for ANY unconstrained heuristic
`attack : X → ℝ → Set X` (even without `IsAttackOperator` or when `attack` returns infeasible
directions), every `IsHybridSequence` driven by an `IsCoveringOperator` on a regular composite
problem generates a sequence `xSharp` admitting at least one cluster point, and every cluster point
of `xSharp` is a local solution. -/
theorem convergence_hybrid_resilient {τA τC : ℝ} {x xSharp : ℕ → X} {rA rC : ℕ → ℝ}
    {H HSharp : ℕ → Set X} (hprob : IsRegularCompositeProblem Φ f c)
    (hcov : IsCoveringOperator covering)
    (hseq : IsHybridSequence Φ f c attack covering search poll τA τC x xSharp rA rC H HSharp) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop xSharp) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop xSharp → IsLocalSolution Φ f c xStar := by
  have habb := audet_bouchet_bourdin_covering_convergence
    hprob.continuous_composite.continuousOn (isAmple_iff.mp hprob.isAmple_feasibleSet)
    hprob.isCompact_feasibleSet hcov (hseq.xSharp_mem_feasibleSet 0) (hseq.HSharp_nonempty 0)
    hseq.covering_subset_HSharp_succ (fun k ↦ hseq.isMaxOn_HSharp (k + 1))
  refine ⟨habb.1, fun xStar hxStar ↦ ?_⟩
  obtain ⟨hxF, _, hloc⟩ := habb.2 xStar hxStar
  exact isLocalSolution_iff.mpr ⟨hxF, hloc⟩

/-- Convergence of the hybrid directional-attack and CDSM algorithm: for every `IsHybridRun`
solving a regular composite problem on a finite-dimensional real normed space, the incumbent
sequence `xSharp` admits at least one cluster point, and every cluster point of `xSharp` is a local
solution. -/
theorem convergence_hybrid {τA τC : ℝ} {x xSharp : ℕ → X} {rA rC : ℕ → ℝ} {H HSharp : ℕ → Set X}
    (hprob : IsRegularCompositeProblem Φ f c)
    (hrun : IsHybridRun Φ f c L attack covering search poll τA τC x xSharp rA rC H HSharp) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop xSharp) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop xSharp → IsLocalSolution Φ f c xStar :=
  convergence_hybrid_resilient hprob hrun.2.1 hrun.2.2.2.2

/-- Unconditional cluster-point value alignment for the post-CDSM sequence `x` of `IsHybridRun`:
`x` admits at least one cluster point, and every cluster point `xStar` of `x` is feasible and
attains the same composite objective value `f (Φ xStar) = f (Φ yStar)` as a local-solution cluster
point `yStar` of `xSharp`. -/
theorem clusterPt_hybrid_incumbent_x_alignment {τA τC : ℝ} {x xSharp : ℕ → X} {rA rC : ℕ → ℝ}
    {H HSharp : ℕ → Set X} (hprob : IsRegularCompositeProblem Φ f c)
    (hrun : IsHybridRun Φ f c L attack covering search poll τA τC x xSharp rA rC H HSharp) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop x) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop x →
        xStar ∈ feasibleSet Φ c ∧
          ∃ yStar : X, MapClusterPt yStar Filter.atTop xSharp ∧
            IsLocalSolution Φ f c yStar ∧ f (Φ xStar) = f (Φ yStar) := by
  let hseq := hrun.2.2.2.2
  have hx_mem : ∀ k, x k ∈ feasibleSet Φ c := hseq.x_mem_feasibleSet
  refine ⟨?_, fun xStar hxStar ↦ ?_⟩
  · obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ := hprob.isCompact_feasibleSet.tendsto_subseq hx_mem
    exact ⟨xStar, MapClusterPt.of_comp hφ_mono.tendsto_atTop hφ_lim.mapClusterPt⟩
  · obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxStar.tendsto_subseq
    have hxStar_mem := hprob.isClosed_feasibleSet.mem_of_tendsto hφ_lim
      (Filter.Eventually.of_forall fun j ↦ hx_mem (φ j))
    obtain ⟨yStar, _, ψ, hψ_mono, hψ_lim⟩ :=
      hprob.isCompact_feasibleSet.tendsto_subseq fun j ↦ hseq.xSharp_mem_feasibleSet (φ j)
    have hyStar_cl : MapClusterPt yStar Filter.atTop xSharp :=
      MapClusterPt.of_comp (hφ_mono.comp hψ_mono).tendsto_atTop hψ_lim.mapClusterPt
    have hcont := hprob.continuous_composite
    have hlim_x := (hcont.tendsto xStar).comp (hφ_lim.comp hψ_mono.tendsto_atTop)
    have hlim_y := (hcont.tendsto yStar).comp hψ_lim
    have hle_xy := le_of_tendsto_of_tendsto hlim_x hlim_y
      (Filter.Eventually.of_forall fun j ↦ hseq.objective_le_xSharp (φ (ψ j)))
    have hle_yx := le_of_tendsto_of_tendsto hlim_y (hlim_x.comp (tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun j ↦ (hseq.objective_xSharp_le_succ (φ (ψ j))).trans
        (hseq.monotone_objective_x (Nat.succ_le_of_lt (hφ_mono (hψ_mono (Nat.lt_succ_self j))))))
    exact ⟨hxStar_mem, yStar, hyStar_cl, (convergence_hybrid hprob hrun).2 yStar hyStar_cl,
      le_antisymm hle_xy hle_yx⟩

/-- Cluster-point local optimality for the post-CDSM sequence `x` of `IsHybridRun` whenever the
attack step displacement `dist (x k) (xSharp k)` tends to `0`. -/
theorem convergence_hybrid_incumbent_x {τA τC : ℝ} {x xSharp : ℕ → X} {rA rC : ℕ → ℝ}
    {H HSharp : ℕ → Set X} (hprob : IsRegularCompositeProblem Φ f c)
    (hrun : IsHybridRun Φ f c L attack covering search poll τA τC x xSharp rA rC H HSharp)
    (hdist : Tendsto (fun k ↦ dist (x k) (xSharp k)) Filter.atTop (𝓝 0)) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop x) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop x → IsLocalSolution Φ f c xStar := by
  refine ⟨(clusterPt_hybrid_incumbent_x_alignment hprob hrun).1, fun xStar hxStar ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxStar.tendsto_subseq
  have hS_lim : Tendsto (fun j ↦ xSharp (φ j)) Filter.atTop (𝓝 xStar) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hd0 := hdist.comp hφ_mono.tendsto_atTop
    filter_upwards [Metric.tendsto_nhds.mp hφ_lim (ε / 2) (half_pos hε),
      (tendsto_order.mp hd0).2 (ε / 2) (half_pos hε)] with j hj1 hj2
    dsimp only [Function.comp_apply] at hj1 hj2
    have htri := dist_triangle (xSharp (φ j)) (x (φ j)) xStar
    rw [dist_comm (xSharp (φ j)) (x (φ j))] at htri; linarith
  exact (convergence_hybrid hprob hrun).2 xStar
    (MapClusterPt.of_comp hφ_mono.tendsto_atTop hS_lim.mapClusterPt)

/-- Corollary of `convergence_hybrid_incumbent_x`: under `IsHybridRun`, if `rAtck` tends to `0`,
then every cluster point of `x` is a local solution. -/
theorem convergence_hybrid_incumbent_x_of_tendsto_rAtck {τA τC : ℝ} {x xSharp : ℕ → X}
    {rA rC : ℕ → ℝ} {H HSharp : ℕ → Set X} (hprob : IsRegularCompositeProblem Φ f c)
    (hrun : IsHybridRun Φ f c L attack covering search poll τA τC x xSharp rA rC H HSharp)
    (hr : Tendsto rA Filter.atTop (𝓝 0)) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop x) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop x → IsLocalSolution Φ f c xStar := by
  refine convergence_hybrid_incumbent_x hprob hrun
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hr)
  rw [dist_comm]
  exact (hrun.2.2.2.2.2.2.2.2.2.2.1 k).dist_le_of_isAttackOperator hrun.1
    (hrun.2.2.2.2.radii_pos k).1.le

end HybridExistenceAndConvergence

end Hybrid

end Papers.arxiv_2510_01461
