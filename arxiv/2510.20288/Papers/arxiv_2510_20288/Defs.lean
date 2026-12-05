module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Smoothed Online Metric Matching (`arXiv:2510.20288`)

Core definitions and preliminary reductions from Section 2 of Yingxi Li, Ellen Vitercik, and
Mingwei Yang, *Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric
Distortion* (`arXiv:2510.20288`).

## Main definitions

* `Papers.arxiv_2510_20288.matchingCost`, `optCost`, `IsMinCostMatching`: offline perfect
  matching cost and minimum-cost perfect matching in a metric space.
* `Papers.arxiv_2510_20288.OnlineMatchingAlg`, `SampleOnlineMatchingAlg`: genuine causal
  randomized online metric matching algorithms (with and without single-sample access).
* `Papers.arxiv_2510_20288.IsSmooth`: `σ`-smoothness of a probability measure with respect to
  a reference uniform measure (`main.tex` line 347).
* `Papers.arxiv_2510_20288.IsAlphaHST`, `HSTNode`, `HSTLeaf`: general rooted `α`-HST predicate
  and canonical `Δ`-ary `α`-HST metric space (`def:hst`, `main.tex` lines 392–401).

## Main results

* `Papers.arxiv_2510_20288.stochastic_to_semi`: single-sample reduction from adversarial servers
  to stochastic servers (`lem:stochastic-to-semi`, Theorem 2 in Yang et al. 2024), invariant under
  arbitrary unknown permutations of the sample tuple.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open MeasureTheory

/-! ### Offline Metric Matching -/

section Matching

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Cost of matching requests `R : Fin n → X` to servers `S : Fin n → X` via bijection `π`,
where request `i` is matched to server `π i`. -/
def matchingCost (S R : Fin n → X) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, dist (S (π i)) (R i)

/-- Minimum cost of a perfect matching between servers `S` and requests `R` (`\opt(S, R)`). -/
noncomputable def optCost (S R : Fin n → X) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' Finset.univ_nonempty (matchingCost S R)

/-- Predicate asserting that `π` is a min-cost perfect matching between `S` and `R`. -/
def IsMinCostMatching (S R : Fin n → X) (π : Equiv.Perm (Fin n)) : Prop :=
  matchingCost S R π = optCost S R

lemma matchingCost_eq (S R : Fin n → X) (π : Equiv.Perm (Fin n)) :
    matchingCost S R π = ∑ i : Fin n, dist (S (π i)) (R i) := by rfl

lemma isMinCostMatching_iff (S R : Fin n → X) (π : Equiv.Perm (Fin n)) :
    IsMinCostMatching S R π ↔ matchingCost S R π = optCost S R := by rfl

lemma matchingCost_nonneg (S R : Fin n → X) (π : Equiv.Perm (Fin n)) :
    0 ≤ matchingCost S R π :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

lemma optCost_le_matchingCost (S R : Fin n → X) (π : Equiv.Perm (Fin n)) :
    optCost S R ≤ matchingCost S R π :=
  Finset.inf'_le (matchingCost S R) (Finset.mem_univ π)

lemma le_optCost_iff (S R : Fin n → X) (c : ℝ) :
    c ≤ optCost S R ↔ ∀ π : Equiv.Perm (Fin n), c ≤ matchingCost S R π := by
  simp [optCost, Finset.le_inf'_iff]

lemma optCost_nonneg (S R : Fin n → X) : 0 ≤ optCost S R :=
  (le_optCost_iff S R 0).2 fun π ↦ matchingCost_nonneg S R π

/-- Every pair `(S, R)` admits a min-cost perfect matching. -/
theorem exists_minCostMatching (S R : Fin n → X) :
    ∃ π : Equiv.Perm (Fin n), IsMinCostMatching S R π := by
  obtain ⟨π, -, hπ⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Equiv.Perm (Fin n))) (matchingCost S R)
  exact ⟨π, hπ.symm⟩

/-- Choose the first min-cost perfect matching between `S` and `R` under the canonical enumeration
of `Equiv.Perm (Fin n)`, ensuring `R ↦ chooseMinCostMatching S R` is Borel measurable. -/
noncomputable def chooseMinCostMatching (S R : Fin n → X) : Equiv.Perm (Fin n) := by
  classical
  let e : Equiv.Perm (Fin n) ≃ Fin (Fintype.card (Equiv.Perm (Fin n))) := Fintype.equivFin _
  have hex : ∃ k : ℕ, ∃ hk : k < Fintype.card (Equiv.Perm (Fin n)),
      IsMinCostMatching S R (e.symm ⟨k, hk⟩) := by
    obtain ⟨π, hπ⟩ := exists_minCostMatching S R
    exact ⟨(e π).1, (e π).2, by simpa using hπ⟩
  exact e.symm ⟨Nat.find hex, (Nat.find_spec hex).1⟩

lemma chooseMinCostMatching_spec (S R : Fin n → X) :
    IsMinCostMatching S R (chooseMinCostMatching S R) := by
  classical
  let e : Equiv.Perm (Fin n) ≃ Fin (Fintype.card (Equiv.Perm (Fin n))) := Fintype.equivFin _
  have hex : ∃ k : ℕ, ∃ hk : k < Fintype.card (Equiv.Perm (Fin n)),
      IsMinCostMatching S R (e.symm ⟨k, hk⟩) := by
    obtain ⟨π, hπ⟩ := exists_minCostMatching S R
    exact ⟨(e π).1, (e π).2, by simpa using hπ⟩
  exact (Nat.find_spec hex).2

lemma matchingCost_comp_right (S R : Fin n → X) (π τ : Equiv.Perm (Fin n)) :
    matchingCost S (R ∘ τ) (π * τ) = matchingCost S R π := by
  unfold matchingCost
  refine Fintype.sum_equiv τ _ _ fun i ↦ ?_
  simp [Equiv.Perm.mul_apply]

lemma matchingCost_comp_left (S R : Fin n → X) (π τ : Equiv.Perm (Fin n)) :
    matchingCost (S ∘ τ) R π = matchingCost S R (τ * π) := by
  simp [matchingCost, Equiv.Perm.mul_apply]

lemma optCost_comp_right (S R : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    optCost S (R ∘ τ) = optCost S R := by
  apply le_antisymm
  · rw [le_optCost_iff]
    intro π
    simpa [matchingCost_comp_right] using optCost_le_matchingCost S (R ∘ τ) (π * τ)
  · rw [le_optCost_iff]
    intro π
    have h := optCost_le_matchingCost S R (π * τ⁻¹)
    rw [← matchingCost_comp_right S R (π * τ⁻¹) τ] at h
    simpa [mul_assoc] using h

lemma optCost_comp_left (S R : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    optCost (S ∘ τ) R = optCost S R := by
  apply le_antisymm
  · rw [le_optCost_iff]
    intro π
    have h := optCost_le_matchingCost (S ∘ τ) R (τ⁻¹ * π)
    simpa [matchingCost_comp_left, ← mul_assoc] using h
  · rw [le_optCost_iff]
    intro π
    simpa [matchingCost_comp_left] using optCost_le_matchingCost S R (τ * π)

lemma optCost_comm (S R : Fin n → X) : optCost S R = optCost R S := by
  have hsymm : ∀ (A B : Fin n → X) (π : Equiv.Perm (Fin n)),
      matchingCost A B π = matchingCost B A π⁻¹ := by
    intro A B π
    unfold matchingCost
    refine Fintype.sum_equiv π _ _ fun i ↦ ?_
    simp [dist_comm]
  apply le_antisymm
  · rw [le_optCost_iff]
    intro π
    rw [hsymm]
    exact optCost_le_matchingCost S R π⁻¹
  · rw [le_optCost_iff]
    intro π
    rw [hsymm]
    exact optCost_le_matchingCost R S π⁻¹

/-- Triangle inequality for `matchingCost`. -/
lemma matchingCost_triangle (S T R : Fin n → X) (π₁ π₂ : Equiv.Perm (Fin n)) :
    matchingCost S R (π₁ * π₂) ≤ matchingCost S T π₁ + matchingCost T R π₂ := by
  unfold matchingCost
  have hsum : ∑ i : Fin n, dist (S (π₁ (π₂ i))) (T (π₂ i)) =
      ∑ j : Fin n, dist (S (π₁ j)) (T j) :=
    Fintype.sum_equiv π₂ _ _ fun _ ↦ rfl
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Equiv.Perm.mul_apply] using dist_triangle (S (π₁ (π₂ i))) (T (π₂ i)) (R i)

/-- Continuity of `matchingCost S` in the request tuple `R`. -/
@[fun_prop]
lemma continuous_matchingCost_right (S : Fin n → X) (π : Equiv.Perm (Fin n)) :
    Continuous (fun R : Fin n → X ↦ matchingCost S R π) := by
  unfold matchingCost
  fun_prop

/-- Continuity of `optCost S` in the request tuple `R`. -/
@[fun_prop]
lemma continuous_optCost_right (S : Fin n → X) :
    Continuous (fun R : Fin n → X ↦ optCost S R) := by
  unfold optCost
  classical
  have h : ∀ s : Finset (Equiv.Perm (Fin n)), ∀ hs : s.Nonempty,
      Continuous (fun R : Fin n → X ↦ s.inf' hs (fun π ↦ matchingCost S R π)) := by
    intro s
    refine Finset.induction_on s (fun hs ↦ absurd hs Finset.not_nonempty_empty) ?_
    intro π t hπ ih _
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using continuous_matchingCost_right S π
    · have heq : (fun R : Fin n → X ↦
          (insert π t).inf' (Finset.insert_nonempty π t) (fun σ ↦ matchingCost S R σ)) =
          fun R ↦ min (matchingCost S R π) (t.inf' ht (fun σ ↦ matchingCost S R σ)) := by
        ext R
        exact Finset.inf'_insert ht (fun σ ↦ matchingCost S R σ)
      rw [heq]
      exact (continuous_matchingCost_right S π).min (ih ht)
  exact h Finset.univ Finset.univ_nonempty

/-- For every fixed `S` and permutation `π`, the fiber `{R | chooseMinCostMatching S R = π}` is
Borel measurable. -/
lemma measurableSet_chooseMinCostMatching_eq [MeasurableSpace X] [OpensMeasurableSpace (Fin n → X)]
    (S : Fin n → X) (π : Equiv.Perm (Fin n)) :
    MeasurableSet {R : Fin n → X | chooseMinCostMatching S R = π} := by
  classical
  let e : Equiv.Perm (Fin n) ≃ Fin (Fintype.card (Equiv.Perm (Fin n))) := Fintype.equivFin _
  have hchar : {R : Fin n → X | chooseMinCostMatching S R = π} =
      {R : Fin n → X | matchingCost S R π = optCost S R} ∩
        ⋂ (σ : Equiv.Perm (Fin n)) (_ : (e σ).1 < (e π).1),
          {R : Fin n → X | matchingCost S R σ ≠ optCost S R} := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    have hex : ∃ k : ℕ, ∃ hk : k < Fintype.card (Equiv.Perm (Fin n)),
        IsMinCostMatching S R (e.symm ⟨k, hk⟩) := by
      obtain ⟨σ, hσ⟩ := exists_minCostMatching S R
      exact ⟨(e σ).1, (e σ).2, by simpa using hσ⟩
    have hdef : chooseMinCostMatching S R = e.symm ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := rfl
    constructor
    · intro hEq
      refine ⟨hEq ▸ chooseMinCostMatching_spec S R, fun σ hlt hmin ↦ ?_⟩
      have hfind_eq : Nat.find hex = (e π).1 := by
        have h1 : e (chooseMinCostMatching S R) = e π := congrArg e hEq
        rw [hdef, Equiv.apply_symm_apply] at h1
        exact congrArg Fin.val h1
      have hnot := Nat.find_min hex (hfind_eq ▸ hlt)
      exact hnot ⟨(e σ).2, by simpa using (isMinCostMatching_iff S R σ).2 hmin⟩
    · rintro ⟨hmin, hprev⟩
      have hle : Nat.find hex ≤ (e π).1 :=
        Nat.find_min' hex ⟨(e π).2, by simpa using (isMinCostMatching_iff S R π).2 hmin⟩
      have hge : (e π).1 ≤ Nat.find hex := by
        by_contra hlt
        push Not at hlt
        let σ₀ := e.symm ⟨Nat.find hex, (Nat.find_spec hex).1⟩
        have hlt' : (e σ₀).1 < (e π).1 := by simp [σ₀, hlt]
        exact hprev σ₀ hlt' (Nat.find_spec hex).2
      have heq_idx : (⟨Nat.find hex, (Nat.find_spec hex).1⟩ :
          Fin (Fintype.card (Equiv.Perm (Fin n)))) = e π := Fin.ext (le_antisymm hle hge)
      rw [hdef, heq_idx, Equiv.symm_apply_apply]
  rw [hchar]
  have hclosed : ∀ σ : Equiv.Perm (Fin n),
      MeasurableSet {R : Fin n → X | matchingCost S R σ = optCost S R} := fun σ ↦
    (isClosed_eq (continuous_matchingCost_right S σ) (continuous_optCost_right S)).measurableSet
  refine (hclosed π).inter (MeasurableSet.iInter fun σ ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact (hclosed σ).compl

/-- Expected optimal matching cost `\opt(S, \D)`. -/
noncomputable def expOptCost [MeasurableSpace X]
    (S : Fin n → X) (D : Measure (Fin n → X)) : ℝ :=
  ∫ R, optCost S R ∂D

lemma expOptCost_eq [MeasurableSpace X] (S : Fin n → X) (D : Measure (Fin n → X)) :
    expOptCost S D = ∫ R, optCost S R ∂D := by rfl

/-- Expected optimal matching cost `\opt(\D, \D)` when both servers and requests follow `D`. -/
noncomputable def expOptCostBoth [MeasurableSpace X] (D : Measure (Fin n → X)) : ℝ :=
  ∫ S, expOptCost S D ∂D

lemma expOptCostBoth_eq [MeasurableSpace X] (D : Measure (Fin n → X)) :
    expOptCostBoth D = ∫ S, expOptCost S D ∂D := by rfl

end Matching

/-! ### Causal Randomized Online Metric Matching Algorithms -/

section OnlineAlg

variable {X : Type*} {n : ℕ}

/-- Execute a sequential causal step kernel for the first `k ≤ n` arriving requests, producing
the joint distribution over the irrevocable prefix matching `Fin k → Fin n` and the state. -/
noncomputable def runPrefix {State : Type*}
    (init : (Fin n → X) → PMF State)
    (step : (t : Fin n) → (S : Fin n → X) → State → X → PMF (Fin n × State))
    (S R : Fin n → X) : (k : ℕ) → (k ≤ n) → PMF ((Fin k → Fin n) × State)
  | 0, _ => PMF.map (fun st ↦ (Fin.elim0, st)) (init S)
  | k + 1, hk =>
    (runPrefix init step S R k (Nat.le_of_succ_le hk)).bind fun (m, st) ↦
      PMF.map (fun p : Fin n × State ↦ (Fin.snoc m p.1, p.2)) (step ⟨k, hk⟩ S st (R ⟨k, hk⟩))

lemma runPrefix_zero {State : Type*}
    (init : (Fin n → X) → PMF State)
    (step : (t : Fin n) → (S : Fin n → X) → State → X → PMF (Fin n × State))
    (S R : Fin n → X) (h0 : 0 ≤ n) :
    runPrefix init step S R 0 h0 = PMF.map (fun st ↦ (Fin.elim0, st)) (init S) := by rfl

lemma runPrefix_succ {State : Type*}
    (init : (Fin n → X) → PMF State)
    (step : (t : Fin n) → (S : Fin n → X) → State → X → PMF (Fin n × State))
    (S R : Fin n → X) (k : ℕ) (hk : k + 1 ≤ n) :
    runPrefix init step S R (k + 1) hk =
      (runPrefix init step S R k (Nat.le_of_succ_le hk)).bind fun (m, st) ↦
        PMF.map (fun p : Fin n × State ↦ (Fin.snoc m p.1, p.2))
          (step ⟨k, hk⟩ S st (R ⟨k, hk⟩)) := by rfl

/-- Final distribution over matchings `Fin n → Fin n` produced by a causal online algorithm. -/
noncomputable def runSeq {State : Type*}
    (init : (Fin n → X) → PMF State)
    (step : (t : Fin n) → (S : Fin n → X) → State → X → PMF (Fin n × State))
    (S R : Fin n → X) : PMF (Fin n → Fin n) :=
  PMF.map Prod.fst (runPrefix init step S R n le_rfl)

lemma runSeq_eq {State : Type*}
    (init : (Fin n → X) → PMF State)
    (step : (t : Fin n) → (S : Fin n → X) → State → X → PMF (Fin n × State))
    (S R : Fin n → X) :
    runSeq init step S R = PMF.map Prod.fst (runPrefix init step S R n le_rfl) := by rfl

/-- A genuine causal randomized online metric matching algorithm for `n` servers and `n` requests
in `X`. At step `t`, the algorithm sees only `S`, its internal state from prior steps, and the
arriving request `R t`, and irrevocably chooses an unmatched server index in `Fin n`. -/
structure OnlineMatchingAlg (X : Type*) (n : ℕ) where
  /-- Internal state carried between arrivals. -/
  State : Type*
  /-- Initial randomized state depending only on upfront server locations `S`. -/
  init : (Fin n → X) → PMF State
  /-- Causal online transition at step `t` upon seeing `R t`. -/
  step : (t : Fin n) → (S : Fin n → X) → State → X → PMF (Fin n × State)
  /-- Every execution produces a bijection matching each request to a distinct server. -/
  valid : ∀ S R f, f ∈ (runSeq init step S R).support → Function.Bijective f

/-- Distribution over matchings `Fin n → Fin n` produced by `A` on `(S, R)`. -/
noncomputable def OnlineMatchingAlg.run (A : OnlineMatchingAlg X n) (S R : Fin n → X) :
    PMF (Fin n → Fin n) :=
  runSeq A.init A.step S R

lemma OnlineMatchingAlg.run_eq (A : OnlineMatchingAlg X n) (S R : Fin n → X) :
    A.run S R = runSeq A.init A.step S R := by rfl

/-- Distribution over permutations `Equiv.Perm (Fin n)` produced by `A` on `(S, R)`. -/
noncomputable def OnlineMatchingAlg.runPerm (A : OnlineMatchingAlg X n) (S R : Fin n → X) :
    PMF (Equiv.Perm (Fin n)) :=
  (A.run S R).bindOnSupport fun f hf ↦ PMF.pure (Equiv.ofBijective f (A.valid S R f hf))

lemma OnlineMatchingAlg.runPerm_apply (A : OnlineMatchingAlg X n) (S R : Fin n → X)
    (π : Equiv.Perm (Fin n)) : A.runPerm S R π = A.run S R π := by
  classical
  unfold OnlineMatchingAlg.runPerm
  rw [PMF.bindOnSupport_apply]
  rw [tsum_eq_single (π : Fin n → Fin n)]
  · by_cases h0 : A.run S R π = 0
    · simp [h0]
    · have hmem : (π : Fin n → Fin n) ∈ (A.run S R).support := (PMF.mem_support_iff _ _).2 h0
      have heq : Equiv.ofBijective (π : Fin n → Fin n) (A.valid S R π hmem) = π := by
        ext i; rfl
      simp [h0, heq]
  · intro f hf
    by_cases h0 : A.run S R f = 0
    · simp [h0]
    · have hne : π ≠ Equiv.ofBijective f (A.valid S R f ((PMF.mem_support_iff _ _).2 h0)) := by
        intro heq
        apply hf
        funext i
        have := congrArg (fun e : Equiv.Perm (Fin n) ↦ e i) heq
        exact this.symm
      simp [h0, PMF.pure_apply, hne]

/-- Expected cost `\cost(\calA; S, R)` of online algorithm `A` on server tuple `S` and
request sequence `R`. -/
noncomputable def algCost [PseudoMetricSpace X] (A : OnlineMatchingAlg X n)
    (S R : Fin n → X) : ℝ :=
  ∑ f : Fin n → Fin n, (A.run S R f).toReal * ∑ i : Fin n, dist (S (f i)) (R i)

lemma algCost_eq [PseudoMetricSpace X] (A : OnlineMatchingAlg X n) (S R : Fin n → X) :
    algCost A S R =
      ∑ f : Fin n → Fin n, (A.run S R f).toReal * ∑ i : Fin n, dist (S (f i)) (R i) := by rfl

lemma algCost_zero [PseudoMetricSpace X] (A : OnlineMatchingAlg X 0) (S R : Fin 0 → X) :
    algCost A S R = 0 := by
  simp [algCost]

lemma algCost_nonneg [PseudoMetricSpace X] (A : OnlineMatchingAlg X n) (S R : Fin n → X) :
    0 ≤ algCost A S R :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- `algCost` equals the expectation of `matchingCost` under `A.runPerm S R`. -/
lemma algCost_eq_sum_runPerm [PseudoMetricSpace X] (A : OnlineMatchingAlg X n) (S R : Fin n → X) :
    algCost A S R =
      ∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal * matchingCost S R π := by
  classical
  simp_rw [A.runPerm_apply, matchingCost]
  unfold algCost
  have hsub : ∑ f ∈ Finset.univ.image (fun π : Equiv.Perm (Fin n) ↦ (π : Fin n → Fin n)),
      (A.run S R f).toReal * ∑ i : Fin n, dist (S (f i)) (R i) =
      ∑ f : Fin n → Fin n, (A.run S R f).toReal * ∑ i : Fin n, dist (S (f i)) (R i) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot ↦ ?_
    have h0 : A.run S R f = 0 := by
      by_contra hne
      have hbij := A.valid S R f ((PMF.mem_support_iff _ _).2 hne)
      apply hnot
      exact Finset.mem_image.2 ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
    simp [h0]
  rw [← hsub, Finset.sum_image]
  intro π₁ _ π₂ _ h
  exact Equiv.ext (congrFun h)

lemma optCost_le_algCost [PseudoMetricSpace X] (A : OnlineMatchingAlg X n) (S R : Fin n → X) :
    optCost S R ≤ algCost A S R := by
  rw [algCost_eq_sum_runPerm]
  have hsum_one : ∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal = 1 := by
    have htsum := (A.runPerm S R).tsum_coe
    rw [tsum_fintype] at htsum
    have hne : ∀ π : Equiv.Perm (Fin n), A.runPerm S R π ≠ ⊤ := fun π ↦ PMF.apply_ne_top _ π
    have hto := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun π _ ↦ hne π), ENNReal.toReal_one] at hto
    exact hto
  calc
    optCost S R = (∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal) * optCost S R := by
      rw [hsum_one, one_mul]
    _ = ∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal * optCost S R := by
      rw [Finset.sum_mul]
    _ ≤ ∑ π : Equiv.Perm (Fin n), (A.runPerm S R π).toReal * matchingCost S R π := by
      refine Finset.sum_le_sum fun π _ ↦
        mul_le_mul_of_nonneg_left (optCost_le_matchingCost S R π) ENNReal.toReal_nonneg

/-- Expected cost `\cost(\calA; S, \D)` for adversarial servers `S` and stochastic requests `D`. -/
noncomputable def expAlgCost [PseudoMetricSpace X] [MeasurableSpace X]
    (A : OnlineMatchingAlg X n) (S : Fin n → X) (D : Measure (Fin n → X)) : ℝ :=
  ∫ R, algCost A S R ∂D

lemma expAlgCost_eq [PseudoMetricSpace X] [MeasurableSpace X]
    (A : OnlineMatchingAlg X n) (S : Fin n → X) (D : Measure (Fin n → X)) :
    expAlgCost A S D = ∫ R, algCost A S R ∂D := by rfl

/-- Expected cost `\cost(\calA; \D, \D)` when both servers and requests follow `D`. -/
noncomputable def expAlgCostBoth [PseudoMetricSpace X] [MeasurableSpace X]
    (A : OnlineMatchingAlg X n) (D : Measure (Fin n → X)) : ℝ :=
  ∫ S, expAlgCost A S D ∂D

lemma expAlgCostBoth_eq [PseudoMetricSpace X] [MeasurableSpace X]
    (A : OnlineMatchingAlg X n) (D : Measure (Fin n → X)) :
    expAlgCostBoth A D = ∫ S, expAlgCost A S D ∂D := by rfl

/-- Server-order invariance: the expected cost depends only on the multiset of server locations. -/
@[expose] def ServerPermInvariant [PseudoMetricSpace X] (A : OnlineMatchingAlg X n) : Prop :=
  ∀ (S R : Fin n → X) (τ : Equiv.Perm (Fin n)), algCost A (S ∘ τ) R = algCost A S R

/-- A causal randomized online metric matching algorithm with upfront access to a single sample
tuple `sample : Fin n → X` (one sample from each request distribution, in arbitrary order). -/
structure SampleOnlineMatchingAlg (X : Type*) (n : ℕ) where
  /-- Internal state carried between arrivals. -/
  State : Type*
  /-- Initial randomized state depending on upfront servers `S` and sample points `sample`. -/
  init : (Fin n → X) → (Fin n → X) → PMF State
  /-- Causal online transition at step `t` upon seeing `R t`. -/
  step : (t : Fin n) → (S : Fin n → X) → (sample : Fin n → X) →
    State → X → PMF (Fin n × State)
  /-- Every execution produces a bijection matching each request to a distinct server. -/
  valid : ∀ S sample R f,
    f ∈ (runSeq (fun S' ↦ init S' sample) (fun t S' ↦ step t S' sample) S R).support →
    Function.Bijective f

/-- Specialize a sample-assisted online algorithm to a concrete sample tuple `sample`. -/
def SampleOnlineMatchingAlg.withSample (A : SampleOnlineMatchingAlg X n) (sample : Fin n → X) :
    OnlineMatchingAlg X n where
  State := A.State
  init S := A.init S sample
  step t S := A.step t S sample
  valid S R f hf := A.valid S sample R f hf

/-- Expected cost of a sample-assisted algorithm given servers `S`, request distribution `D`,
and an arbitrary unknown sample-to-distribution correspondence `τ : Equiv.Perm (Fin n)`. -/
noncomputable def expSampleAlgCost [PseudoMetricSpace X] [MeasurableSpace X]
    (A : SampleOnlineMatchingAlg X n) (S : Fin n → X) (D : Measure (Fin n → X))
    (τ : Equiv.Perm (Fin n)) : ℝ :=
  ∫ sample, expAlgCost (A.withSample (sample ∘ τ)) S D ∂D

/-- Remap the server indices chosen by an online algorithm via a server-dependent permutation. -/
private lemma runPrefix_map_perm {State : Type*}
    (init : (Fin n → X) → PMF State)
    (step : (t : Fin n) → (S : Fin n → X) → State → X → PMF (Fin n × State))
    (S T R : Fin n → X) (π : (Fin n → X) → Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    runPrefix (fun _ ↦ init T)
      (fun t S' st r ↦ PMF.map (fun p : Fin n × State ↦ (π S' p.1, p.2)) (step t T st r))
      S R k hk =
      PMF.map (fun p : (Fin k → Fin n) × State ↦ (π S ∘ p.1, p.2))
        (runPrefix init step T R k hk) := by
  induction k with
  | zero =>
    simp only [runPrefix, PMF.map_comp]
    refine congrArg (fun f ↦ PMF.map f (init T)) ?_
    funext st
    refine Prod.ext ?_ rfl
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [runPrefix, ih (Nat.le_of_succ_le hk), PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind (runPrefix init step T R k (Nat.le_of_succ_le hk))) ?_
    funext ⟨m, st⟩
    simp only [Function.comp_apply, PMF.map_comp]
    refine congrArg (fun f ↦ PMF.map f (step ⟨k, hk⟩ T st (R ⟨k, hk⟩))) ?_
    funext ⟨j, st'⟩
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp [Fin.snoc]
    · simp [Fin.snoc]

/-- The sample-assisted online algorithm constructed from `A` in `lem:stochastic-to-semi`
(Theorem 2 in Yang et al. 2024): it computes a min-cost matching `π*` between the real servers `S`
and the sample points `sample`, simulates `A` on virtual servers `sample`, and matches each
arriving request to `π* j` whenever `A` matches it to virtual server `j`. -/
noncomputable def sampleReduceAlg [PseudoMetricSpace X] (A : OnlineMatchingAlg X n) :
    SampleOnlineMatchingAlg X n where
  State := A.State
  init _ sample := A.init sample
  step t S sample st r :=
    PMF.map (fun p : Fin n × A.State ↦ (chooseMinCostMatching S sample p.1, p.2))
      (A.step t sample st r)
  valid S sample R f hf := by
    have hrun : runSeq (fun _ ↦ A.init sample)
        (fun t S' st r ↦
          PMF.map (fun p : Fin n × A.State ↦ (chooseMinCostMatching S' sample p.1, p.2))
            (A.step t sample st r))
        S R =
        PMF.map (fun g ↦ chooseMinCostMatching S sample ∘ g) (A.run sample R) := by
      unfold runSeq OnlineMatchingAlg.run
      rw [runPrefix_map_perm A.init A.step S sample R
        (fun S' ↦ chooseMinCostMatching S' sample) n le_rfl]
      rw [runSeq, PMF.map_comp, PMF.map_comp]
      rfl
    rw [hrun, PMF.mem_support_map_iff] at hf
    rcases hf with ⟨g, hg, rfl⟩
    exact (chooseMinCostMatching S sample).bijective.comp (A.valid sample R g hg)

lemma sampleReduceAlg_runPerm [PseudoMetricSpace X] (A : OnlineMatchingAlg X n)
    (S sample R : Fin n → X) :
    ((sampleReduceAlg A).withSample sample).runPerm S R =
      PMF.map (fun σ ↦ chooseMinCostMatching S sample * σ) (A.runPerm sample R) := by
  ext π
  rw [OnlineMatchingAlg.runPerm_apply, PMF.map_apply]
  have hrun : ((sampleReduceAlg A).withSample sample).run S R =
      PMF.map (fun g ↦ chooseMinCostMatching S sample ∘ g) (A.run sample R) := by
    unfold OnlineMatchingAlg.run runSeq SampleOnlineMatchingAlg.withSample sampleReduceAlg
    simp only
    rw [runPrefix_map_perm A.init A.step S sample R
      (fun S' ↦ chooseMinCostMatching S' sample) n le_rfl]
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hrun, PMF.map_apply]
  set π₀ := chooseMinCostMatching S sample
  rw [tsum_eq_single ((π₀⁻¹ * π : Equiv.Perm (Fin n)) : Fin n → Fin n)]
  · rw [tsum_eq_single (π₀⁻¹ * π)]
    · have heq : (π : Fin n → Fin n) =
          π₀ ∘ ((π₀⁻¹ * π : Equiv.Perm (Fin n)) : Fin n → Fin n) := by
        funext i
        change π i = π₀ (π₀⁻¹ (π i))
        simp
      rw [← heq]
      simp [A.runPerm_apply]
    · intro σ hσ
      have hne : π ≠ π₀ * σ := by
        intro h
        apply hσ
        rw [h, ← mul_assoc, inv_mul_cancel, one_mul]
      simp [hne]
  · intro g hg
    have hne : (π : Fin n → Fin n) ≠ π₀ ∘ g := by
      intro h
      apply hg
      funext i
      have hi : π i = π₀ (g i) := congrFun h i
      change g i = π₀⁻¹ (π i)
      rw [hi]
      simp
    simp [hne]

/-- Deterministic triangle-inequality cost bound for `sampleReduceAlg`. -/
theorem algCost_sampleReduceAlg_le [PseudoMetricSpace X] (A : OnlineMatchingAlg X n)
    (S sample R : Fin n → X) :
    algCost ((sampleReduceAlg A).withSample sample) S R ≤
      optCost S sample + algCost A sample R := by
  classical
  rw [algCost_eq_sum_runPerm, algCost_eq_sum_runPerm, sampleReduceAlg_runPerm]
  set π₀ := chooseMinCostMatching S sample
  have hsum_map :
      ∑ π : Equiv.Perm (Fin n),
          (PMF.map (fun σ ↦ π₀ * σ) (A.runPerm sample R) π).toReal * matchingCost S R π =
        ∑ σ : Equiv.Perm (Fin n), (A.runPerm sample R σ).toReal * matchingCost S R (π₀ * σ) := by
    refine Fintype.sum_equiv (Equiv.mulLeft π₀).symm _ _ fun π ↦ ?_
    have hmap : PMF.map (fun σ ↦ π₀ * σ) (A.runPerm sample R) π =
        A.runPerm sample R (π₀⁻¹ * π) := by
      rw [PMF.map_apply, tsum_eq_single (π₀⁻¹ * π)]
      · simp
      · intro σ hσ
        have hne : π ≠ π₀ * σ := by
          intro h; apply hσ; rw [h, ← mul_assoc, inv_mul_cancel, one_mul]
        simp [hne]
    simp [hmap]
  rw [hsum_map]
  have hsum_one : ∑ σ : Equiv.Perm (Fin n), (A.runPerm sample R σ).toReal = 1 := by
    have htsum := (A.runPerm sample R).tsum_coe
    rw [tsum_fintype] at htsum
    have hto := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun σ _ ↦ PMF.apply_ne_top _ σ), ENNReal.toReal_one] at hto
    exact hto
  calc
    ∑ σ : Equiv.Perm (Fin n), (A.runPerm sample R σ).toReal * matchingCost S R (π₀ * σ)
      ≤ ∑ σ : Equiv.Perm (Fin n),
          (A.runPerm sample R σ).toReal * (matchingCost S sample π₀ + matchingCost sample R σ) := by
        refine Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (matchingCost_triangle S sample R π₀ σ) ENNReal.toReal_nonneg
    _ = (∑ σ : Equiv.Perm (Fin n), (A.runPerm sample R σ).toReal) * matchingCost S sample π₀ +
          ∑ σ : Equiv.Perm (Fin n), (A.runPerm sample R σ).toReal * matchingCost sample R σ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = optCost S sample +
          ∑ σ : Equiv.Perm (Fin n), (A.runPerm sample R σ).toReal * matchingCost sample R σ := by
        rw [hsum_one, one_mul, chooseMinCostMatching_spec S sample]

/-- **Lemma `lem:stochastic-to-semi`** (Theorem 2 in Yang et al. 2024, `main.tex` lines 382–385):
Given a server-permutation-invariant online algorithm `A` and one sample from each request
distribution (in any unknown correspondence `τ`), `sampleReduceAlg A` satisfies
`\cost(\calA'; S, \D) ≤ \opt(S, \D) + \cost(\calA; \D, \D)`. -/
theorem stochastic_to_semi [PseudoMetricSpace X] [MeasurableSpace X]
    (A : OnlineMatchingAlg X n) (hinv : ServerPermInvariant A)
    (S : Fin n → X) (D : Measure (Fin n → X)) [IsProbabilityMeasure D]
    (hopt : Integrable (fun sample ↦ optCost S sample) D)
    (halg_inner : ∀ sample, Integrable (fun R ↦ algCost A sample R) D)
    (halg_outer : Integrable (fun sample ↦ expAlgCost A sample D) D)
    (hred_inner : ∀ sample, Integrable (fun R ↦
        algCost ((sampleReduceAlg A).withSample sample) S R) D)
    (hred_outer : ∀ τ : Equiv.Perm (Fin n),
        Integrable (fun sample ↦ expAlgCost ((sampleReduceAlg A).withSample (sample ∘ τ)) S D) D)
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleReduceAlg A) S D τ ≤ expOptCost S D + expAlgCostBoth A D := by
  have hpt : ∀ sample : Fin n → X,
      expAlgCost ((sampleReduceAlg A).withSample (sample ∘ τ)) S D ≤
        optCost S sample + expAlgCost A sample D := by
    intro sample
    unfold expAlgCost
    have hle : ∀ R, algCost ((sampleReduceAlg A).withSample (sample ∘ τ)) S R ≤
        optCost S sample + algCost A sample R := by
      intro R
      calc
        algCost ((sampleReduceAlg A).withSample (sample ∘ τ)) S R
          ≤ optCost S (sample ∘ τ) + algCost A (sample ∘ τ) R :=
            algCost_sampleReduceAlg_le A S (sample ∘ τ) R
        _ = optCost S sample + algCost A sample R := by
            rw [optCost_comp_right, hinv]
    calc
      ∫ R, algCost ((sampleReduceAlg A).withSample (sample ∘ τ)) S R ∂D
        ≤ ∫ R, (optCost S sample + algCost A sample R) ∂D :=
          integral_mono (hred_inner (sample ∘ τ))
            ((integrable_const (optCost S sample)).add (halg_inner sample)) hle
      _ = optCost S sample + ∫ R, algCost A sample R ∂D := by
          rw [integral_add (integrable_const _) (halg_inner sample), integral_const]
          simp [Measure.real]
  unfold expSampleAlgCost expOptCost expAlgCostBoth
  calc
    ∫ sample, expAlgCost ((sampleReduceAlg A).withSample (sample ∘ τ)) S D ∂D
      ≤ ∫ sample, (optCost S sample + expAlgCost A sample D) ∂D :=
        integral_mono (hred_outer τ) (hopt.add halg_outer) hpt
    _ = (∫ sample, optCost S sample ∂D) + ∫ sample, expAlgCost A sample D ∂D :=
        integral_add hopt halg_outer

end OnlineAlg

/-! ### Smoothness of Distributions (`main.tex` line 347) -/

section Smoothness

/-- A measure `μ` over `X` with reference uniform probability measure `U` is `σ`-smooth
(`σ ∈ (0, 1]`) if `μ(A) ≤ U(A) / σ` for every measurable set `A ⊆ X` (`main.tex` line 347). -/
def IsSmooth {X : Type*} [MeasurableSpace X] (σ : ℝ) (μ U : Measure X) : Prop :=
  0 < σ ∧ σ ≤ 1 ∧ ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal σ⁻¹ * U s

lemma IsSmooth.of_forall {X : Type*} [MeasurableSpace X] {σ : ℝ} {μ U : Measure X}
    (hpos : 0 < σ) (hle : σ ≤ 1)
    (hmeas : ∀ s : Set X, MeasurableSet s → μ s ≤ ENNReal.ofReal σ⁻¹ * U s) :
    IsSmooth σ μ U :=
  ⟨hpos, hle, hmeas⟩

lemma IsSmooth.pos {X : Type*} [MeasurableSpace X] {σ : ℝ} {μ U : Measure X}
    (h : IsSmooth σ μ U) : 0 < σ := h.1

lemma IsSmooth.le_one {X : Type*} [MeasurableSpace X] {σ : ℝ} {μ U : Measure X}
    (h : IsSmooth σ μ U) : σ ≤ 1 := h.2.1

lemma IsSmooth.measure_le {X : Type*} [MeasurableSpace X] {σ : ℝ} {μ U : Measure X}
    (h : IsSmooth σ μ U) {s : Set X} (hs : MeasurableSet s) :
    μ s ≤ ENNReal.ofReal σ⁻¹ * U s := h.2.2 s hs

lemma IsSmooth.measureReal_le {X : Type*} [MeasurableSpace X] {σ : ℝ} {μ U : Measure X}
    [IsFiniteMeasure U] (h : IsSmooth σ μ U) {s : Set X} (hs : MeasurableSet s) :
    μ.real s ≤ U.real s / σ := by
  have hle := h.measure_le hs
  have hfin : ENNReal.ofReal σ⁻¹ * U s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top U s)
  have hto := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 h.pos.le)] at hto
  simpa [Measure.real, div_eq_inv_mul] using hto

end Smoothness

/-! ### Hierarchically Well-Separated Trees (`def:hst`, `main.tex` lines 392–419) -/

section HST

/-- General rooted tree with non-negative edge lengths satisfying the three `α`-HST axioms
of Definition `def:hst` (`main.tex` lines 392–401). -/
structure IsAlphaHST {V : Type*} (α : ℝ) (root : V) (parent : V → Option V)
    (edgeLen : V → ℝ) (depth : V → ℕ) : Prop where
  /-- Separation parameter `α ≥ 1`. -/
  one_le_alpha : 1 ≤ α
  /-- Root has no parent and depth `0`. -/
  parent_root : parent root = none
  depth_root : depth root = 0
  /-- Every non-root vertex has a parent at depth `depth v - 1`. -/
  parent_some_of_ne_root : ∀ v, v ≠ root → ∃ p, parent v = some p ∧ depth v = depth p + 1
  /-- Edge lengths are non-negative. -/
  edgeLen_nonneg : ∀ v, 0 ≤ edgeLen v
  /-- (1) All edges from an internal node `v` to its children have the same length. -/
  children_eq_len : ∀ v c₁ c₂, parent c₁ = some v → parent c₂ = some v → edgeLen c₁ = edgeLen c₂
  /-- (2) Parent edge is `α` times longer than each child edge. -/
  parent_eq_alpha_mul_child : ∀ v p c, parent v = some p → parent c = some v →
    edgeLen v = α * edgeLen c
  /-- (3) All leaf parent-edges have equal length. -/
  leaf_eq_len : ∀ l₁ l₂, (∀ c, parent c ≠ some l₁) → (∀ c, parent c ≠ some l₂) →
    edgeLen l₁ = edgeLen l₂

/-- Canonical vertex type of a complete `Δ`-ary rooted tree of height `h`:
a node at depth `k ∈ {0, ..., h}` (height `h - k`) is a path `Fin k → Fin Δ` from the root. -/
abbrev HSTNode (Δ h : ℕ) : Type :=
  Σ k : Fin (h + 1), (Fin k.1 → Fin Δ)

/-- Depth of an `HSTNode` (distance in edges from the root). -/
@[expose] def HSTNode.depth {Δ h : ℕ} (v : HSTNode Δ h) : ℕ := v.1.1

/-- Height of an `HSTNode` (distance in edges to any leaf in its subtree). -/
@[expose] def HSTNode.height {Δ h : ℕ} (v : HSTNode Δ h) : ℕ := h - v.1.1

lemma HSTNode.height_le {Δ h : ℕ} (v : HSTNode Δ h) : v.height ≤ h :=
  Nat.sub_le h v.1.1

/-- The root node of a `Δ`-ary HST of height `h`. -/
def HSTNode.root (Δ h : ℕ) : HSTNode Δ h :=
  ⟨⟨0, Nat.zero_lt_succ h⟩, Fin.elim0⟩

/-- Parent of a node in a `Δ`-ary HST (`none` at the root). -/
def HSTNode.parent {Δ h : ℕ} (v : HSTNode Δ h) : Option (HSTNode Δ h) :=
  match v with
  | ⟨⟨0, _⟩, _⟩ => none
  | ⟨⟨k + 1, hk⟩, p⟩ =>
    some ⟨⟨k, Nat.lt_of_succ_lt hk⟩, fun i ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩

/-- The `i`-th child of an internal node `v` (`v.depth < h`). -/
def HSTNode.child {Δ h : ℕ} (v : HSTNode Δ h) (hv : v.depth < h) (i : Fin Δ) : HSTNode Δ h :=
  ⟨⟨v.1.1 + 1, Nat.succ_lt_succ hv⟩, Fin.snoc v.2 i⟩

/-- Normalized edge length of the edge `(parent v, v)` in an `α`-HST (root edges have length `1`,
and edges at depth `k ≥ 1` have length `α^{-(k-1)}`). -/
noncomputable def HSTNode.edgeLen {Δ h : ℕ} (α : ℝ) (v : HSTNode Δ h) : ℝ :=
  if v.1.1 = 0 then 0 else α ^ (-((v.1.1 - 1 : ℕ) : ℤ))

/-- The canonical complete `Δ`-ary tree with `HSTNode.edgeLen α` satisfies `IsAlphaHST`
whenever `1 ≤ α` and `Δ ≥ 1` (or `h = 0`). -/
theorem HSTNode.isAlphaHST {Δ h : ℕ} {α : ℝ} (hα : 1 ≤ α) (hΔ : 0 < Δ ∨ h = 0) :
    IsAlphaHST α (HSTNode.root Δ h) HSTNode.parent (HSTNode.edgeLen α) HSTNode.depth where
  one_le_alpha := hα
  parent_root := rfl
  depth_root := rfl
  parent_some_of_ne_root := by
    rintro ⟨⟨k, hk⟩, p⟩ hne
    cases k with
    | zero =>
      exfalso; apply hne
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext i; exact Fin.elim0 i
    | succ k =>
      exact ⟨⟨⟨k, Nat.lt_of_succ_lt hk⟩, fun i ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩, rfl, rfl⟩
  edgeLen_nonneg := by
    intro v
    unfold HSTNode.edgeLen
    split_ifs
    · exact le_rfl
    · exact zpow_nonneg (by linarith) _
  children_eq_len := by
    rintro ⟨⟨kv, hkv⟩, pv⟩ ⟨⟨k₁, hk₁⟩, p₁⟩ ⟨⟨k₂, hk₂⟩, p₂⟩ h₁ h₂
    cases k₁ with
    | zero => simp [HSTNode.parent] at h₁
    | succ k₁ =>
      cases k₂ with
      | zero => simp [HSTNode.parent] at h₂
      | succ k₂ =>
        simp only [HSTNode.parent, Option.some.injEq] at h₁ h₂
        have hk1 : k₁ = kv := congrArg (fun x : HSTNode Δ h ↦ x.1.1) h₁
        have hk2 : k₂ = kv := congrArg (fun x : HSTNode Δ h ↦ x.1.1) h₂
        simp [HSTNode.edgeLen, hk1, hk2]
  parent_eq_alpha_mul_child := by
    rintro ⟨⟨kv, hkv⟩, pv⟩ ⟨⟨kp, hkp⟩, pp⟩ ⟨⟨kc, hkc⟩, pc⟩ hp hc
    cases kv with
    | zero => simp [HSTNode.parent] at hp
    | succ kv =>
      cases kc with
      | zero => simp [HSTNode.parent] at hc
      | succ kc =>
        simp only [HSTNode.parent, Option.some.injEq] at hc
        have hkc_eq : kc = kv + 1 := congrArg (fun x : HSTNode Δ h ↦ x.1.1) hc
        subst hkc_eq
        have hα0 : α ≠ 0 := by linarith
        simp only [HSTNode.edgeLen, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [← zpow_one_add₀ hα0]
        congr 1
        omega
  leaf_eq_len := by
    rintro ⟨⟨k₁, hk₁⟩, p₁⟩ ⟨⟨k₂, hk₂⟩, p₂⟩ hl₁ hl₂
    have hleaf : ∀ (k : ℕ) (hk : k < h + 1) (p : Fin k → Fin Δ),
        (∀ c : HSTNode Δ h, c.parent ≠ some ⟨⟨k, hk⟩, p⟩) → k = h := by
      intro k hk p hl
      by_contra hne
      have hlt : k < h := by omega
      rcases hΔ with hΔpos | rfl
      · let i0 : Fin Δ := ⟨0, hΔpos⟩
        let c : HSTNode Δ h := ⟨⟨k + 1, Nat.succ_lt_succ hlt⟩, Fin.snoc p i0⟩
        apply hl c
        have hpc : c.parent = some (⟨⟨k, hk⟩, p⟩ : HSTNode Δ h) := by
          change some (⟨⟨k, Nat.lt_of_succ_lt (Nat.succ_lt_succ hlt)⟩,
            fun i ↦ (Fin.snoc (α := fun _ ↦ Fin Δ) p i0) ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩ :
              HSTNode Δ h) =
            some ⟨⟨k, hk⟩, p⟩
          congr 1
          refine Sigma.ext rfl (heq_of_eq ?_)
          ext j
          simp [Fin.snoc]
        exact hpc
      · omega
    have hk1 : k₁ = h := hleaf k₁ hk₁ p₁ hl₁
    have hk2 : k₂ = h := hleaf k₂ hk₂ p₂ hl₂
    simp [HSTNode.edgeLen, hk1, hk2]

/-- Leaf space of a normalized `Δ`-ary `α`-HST of height `h` (`1 ≤ α`), equipped with its
exact tree-path metric. -/
@[ext]
structure HSTLeaf (Δ h : ℕ) (α : ℝ) (hα : 1 ≤ α) where
  /-- Child indices along the root-to-leaf path. -/
  coords : Fin h → Fin Δ

section HSTLeafMetric

variable {Δ h : ℕ} {α : ℝ} {hα : 1 ≤ α}

/-- Equivalence between `HSTLeaf Δ h α hα` and `Fin h → Fin Δ`. -/
def HSTLeaf.equivFun : HSTLeaf Δ h α hα ≃ (Fin h → Fin Δ) where
  toFun u := u.coords
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (HSTLeaf Δ h α hα) :=
  Fintype.ofEquiv (Fin h → Fin Δ) HSTLeaf.equivFun.symm

instance : DecidableEq (HSTLeaf Δ h α hα) :=
  fun u v ↦ decidable_of_iff (u.coords = v.coords) ⟨HSTLeaf.ext, congrArg HSTLeaf.coords⟩

/-- Embed a leaf as a depth-`h` `HSTNode`. -/
def HSTLeaf.toNode (u : HSTLeaf Δ h α hα) : HSTNode Δ h :=
  ⟨⟨h, Nat.lt_succ_self h⟩, u.coords⟩

/-- Ancestor `p(u, ℓ)` of leaf `u` at height `ℓ ≤ h` (depth `h - ℓ`). -/
def HSTLeaf.ancestor (u : HSTLeaf Δ h α hα) (ℓ : ℕ) (hℓ : ℓ ≤ h) : HSTNode Δ h :=
  ⟨⟨h - ℓ, by omega⟩, fun i ↦ u.coords ⟨i.1, by omega⟩⟩

lemma HSTLeaf.ancestor_eq (u : HSTLeaf Δ h α hα) (ℓ : ℕ) (hℓ : ℓ ≤ h) :
    u.ancestor ℓ hℓ = ⟨⟨h - ℓ, by omega⟩, fun i ↦ u.coords ⟨i.1, by omega⟩⟩ := by rfl

/-- Predicate: leaf `u` lies in the subtree rooted at node `v`. -/
@[expose] def HSTNode.inSubtree (v : HSTNode Δ h) (u : HSTLeaf Δ h α hα) : Prop :=
  ∀ i : Fin v.1.1, u.coords ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ v.1.2)⟩ = v.2 i

instance (v : HSTNode Δ h) : DecidablePred (v.inSubtree (α := α) (hα := hα)) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- The set `V_j` of all nodes of height `j` in a `Δ`-ary HST of height `h`. -/
def nodesAtHeight (Δ h j : ℕ) : Finset (HSTNode Δ h) :=
  Finset.univ.filter fun v ↦ v.height = j

lemma mem_nodesAtHeight_iff {j : ℕ} {v : HSTNode Δ h} :
    v ∈ nodesAtHeight Δ h j ↔ v.height = j := by
  simp [nodesAtHeight]

/-- Depth of the least common ancestor of two leaves `u` and `v`. -/
def HSTLeaf.lcaDepth (u v : HSTLeaf Δ h α hα) : ℕ :=
  (Finset.range (h + 1)).sup fun d ↦
    if ∀ i : Fin h, i.1 < d → u.coords i = v.coords i then d else 0

/-- Height of the least common ancestor of two leaves `u` and `v` (`L(u, v) ∈ {0, ..., h}`). -/
def HSTLeaf.lcaHeight (u v : HSTLeaf Δ h α hα) : ℕ :=
  h - HSTLeaf.lcaDepth u v

lemma HSTLeaf.lcaHeight_eq (u v : HSTLeaf Δ h α hα) :
    HSTLeaf.lcaHeight u v = h - HSTLeaf.lcaDepth u v := by rfl

lemma HSTLeaf.lcaHeight_le (u v : HSTLeaf Δ h α hα) : HSTLeaf.lcaHeight u v ≤ h :=
  Nat.sub_le h _

lemma HSTLeaf.lcaDepth_le (u v : HSTLeaf Δ h α hα) : HSTLeaf.lcaDepth u v ≤ h := by
  unfold HSTLeaf.lcaDepth
  rw [Finset.sup_le_iff]
  intro d hd
  rw [Finset.mem_range] at hd
  split_ifs <;> omega

lemma HSTLeaf.coords_eq_of_lt_lcaDepth {u v : HSTLeaf Δ h α hα} {i : Fin h}
    (hi : i.1 < HSTLeaf.lcaDepth u v) : u.coords i = v.coords i := by
  classical
  have hmem : ∃ d ∈ Finset.range (h + 1),
      i.1 < (if ∀ j : Fin h, j.1 < d → u.coords j = v.coords j then d else 0) := by
    by_contra hall
    push Not at hall
    have hle : HSTLeaf.lcaDepth u v ≤ i.1 := by
      unfold HSTLeaf.lcaDepth
      exact Finset.sup_le fun d hd ↦ hall d hd
    omega
  rcases hmem with ⟨d, -, hd⟩
  split_ifs at hd with hagree
  · exact hagree i hd
  · omega

lemma HSTLeaf.le_lcaDepth_of_agree {u v : HSTLeaf Δ h α hα} {d : ℕ} (hd : d ≤ h)
    (hagree : ∀ i : Fin h, i.1 < d → u.coords i = v.coords i) :
    d ≤ HSTLeaf.lcaDepth u v := by
  unfold HSTLeaf.lcaDepth
  have hmem : d ∈ Finset.range (h + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hd)
  have hle : (if ∀ i : Fin h, i.1 < d → u.coords i = v.coords i then d else 0) ≤
      (Finset.range (h + 1)).sup fun k ↦
        if ∀ i : Fin h, i.1 < k → u.coords i = v.coords i then k else 0 :=
    Finset.le_sup (f := fun k ↦
      if ∀ i : Fin h, i.1 < k → u.coords i = v.coords i then k else 0) hmem
  split_ifs at hle
  exact hle

lemma HSTLeaf.lcaDepth_self (u : HSTLeaf Δ h α hα) : HSTLeaf.lcaDepth u u = h :=
  le_antisymm (HSTLeaf.lcaDepth_le u u) (HSTLeaf.le_lcaDepth_of_agree le_rfl fun _ _ ↦ rfl)

lemma HSTLeaf.lcaDepth_eq_h_iff (u v : HSTLeaf Δ h α hα) :
    HSTLeaf.lcaDepth u v = h ↔ u = v := by
  constructor
  · intro heq
    apply HSTLeaf.ext
    funext i
    have hi : i.1 < HSTLeaf.lcaDepth u v := by rw [heq]; exact i.2
    exact HSTLeaf.coords_eq_of_lt_lcaDepth hi
  · rintro rfl
    exact HSTLeaf.lcaDepth_self u

lemma HSTLeaf.lcaDepth_comm (u v : HSTLeaf Δ h α hα) :
    HSTLeaf.lcaDepth u v = HSTLeaf.lcaDepth v u := by
  apply le_antisymm
  · exact HSTLeaf.le_lcaDepth_of_agree (HSTLeaf.lcaDepth_le u v)
      fun i hi ↦ (HSTLeaf.coords_eq_of_lt_lcaDepth hi).symm
  · exact HSTLeaf.le_lcaDepth_of_agree (HSTLeaf.lcaDepth_le v u)
      fun i hi ↦ (HSTLeaf.coords_eq_of_lt_lcaDepth hi).symm

lemma HSTLeaf.min_lcaDepth_le (u v w : HSTLeaf Δ h α hα) :
    min (HSTLeaf.lcaDepth u v) (HSTLeaf.lcaDepth v w) ≤ HSTLeaf.lcaDepth u w := by
  refine HSTLeaf.le_lcaDepth_of_agree
    (le_trans (min_le_left _ _) (HSTLeaf.lcaDepth_le u v)) fun i hi ↦ ?_
  have h1 : i.1 < HSTLeaf.lcaDepth u v := lt_of_lt_of_le hi (min_le_left _ _)
  have h2 : i.1 < HSTLeaf.lcaDepth v w := lt_of_lt_of_le hi (min_le_right _ _)
  exact (HSTLeaf.coords_eq_of_lt_lcaDepth h1).trans (HSTLeaf.coords_eq_of_lt_lcaDepth h2)

/-- Tree-path distance between two leaves `u` and `v` in a normalized `Δ`-ary `α`-HST of
height `h`: `2 * ∑_{i = lcaDepth(u, v)}^{h - 1} α^{-i}`. -/
noncomputable def HSTLeaf.hstDist (u v : HSTLeaf Δ h α hα) : ℝ :=
  2 * ∑ i ∈ Finset.Ico (HSTLeaf.lcaDepth u v) h, α ^ (-(i : ℤ))

lemma HSTLeaf.hstDist_self (u : HSTLeaf Δ h α hα) : HSTLeaf.hstDist u u = 0 := by
  simp [HSTLeaf.hstDist, HSTLeaf.lcaDepth_self]

lemma HSTLeaf.hstDist_comm (u v : HSTLeaf Δ h α hα) :
    HSTLeaf.hstDist u v = HSTLeaf.hstDist v u := by
  simp [HSTLeaf.hstDist, HSTLeaf.lcaDepth_comm]

lemma HSTLeaf.hstDist_nonneg (u v : HSTLeaf Δ h α hα) : 0 ≤ HSTLeaf.hstDist u v := by
  unfold HSTLeaf.hstDist
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact zpow_nonneg (by linarith) _

lemma HSTLeaf.hstDist_ultrametric (u v w : HSTLeaf Δ h α hα) :
    HSTLeaf.hstDist u w ≤ max (HSTLeaf.hstDist u v) (HSTLeaf.hstDist v w) := by
  have hmin := HSTLeaf.min_lcaDepth_le u v w
  have hmono : ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ →
      2 * ∑ i ∈ Finset.Ico d₂ h, α ^ (-(i : ℤ)) ≤
        2 * ∑ i ∈ Finset.Ico d₁ h, α ^ (-(i : ℤ)) := by
    intro d₁ d₂ hle
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (by norm_num)
    · exact Finset.Ico_subset_Ico_left hle
    · intro i _ _; exact zpow_nonneg (by linarith) _
  rcases le_total (HSTLeaf.lcaDepth u v) (HSTLeaf.lcaDepth v w) with hle | hle
  · rw [min_eq_left hle] at hmin
    exact le_trans (hmono _ _ hmin) (le_max_left _ _)
  · rw [min_eq_right hle] at hmin
    exact le_trans (hmono _ _ hmin) (le_max_right _ _)

lemma HSTLeaf.hstDist_triangle (u v w : HSTLeaf Δ h α hα) :
    HSTLeaf.hstDist u w ≤ HSTLeaf.hstDist u v + HSTLeaf.hstDist v w := by
  refine le_trans (HSTLeaf.hstDist_ultrametric u v w) (max_le ?_ ?_)
  · linarith [HSTLeaf.hstDist_nonneg v w]
  · linarith [HSTLeaf.hstDist_nonneg u v]

lemma HSTLeaf.eq_of_hstDist_eq_zero {u v : HSTLeaf Δ h α hα} (h0 : HSTLeaf.hstDist u v = 0) :
    u = v := by
  rw [← HSTLeaf.lcaDepth_eq_h_iff]
  by_contra hne
  have hlt : HSTLeaf.lcaDepth u v < h := lt_of_le_of_ne (HSTLeaf.lcaDepth_le u v) hne
  have hmem : HSTLeaf.lcaDepth u v ∈ Finset.Ico (HSTLeaf.lcaDepth u v) h :=
    Finset.mem_Ico.2 ⟨le_rfl, hlt⟩
  have hterm_pos : 0 < α ^ (-(HSTLeaf.lcaDepth u v : ℤ)) := zpow_pos (by linarith) _
  have hsum_pos : 0 < ∑ i ∈ Finset.Ico (HSTLeaf.lcaDepth u v) h, α ^ (-(i : ℤ)) :=
    Finset.sum_pos' (fun i _ ↦ zpow_nonneg (by linarith) _) ⟨_, hmem, hterm_pos⟩
  have hpos : 0 < HSTLeaf.hstDist u v := mul_pos (by norm_num) hsum_pos
  linarith

/-- Canonical `MetricSpace` structure on the leaves of a `Δ`-ary `α`-HST (`1 ≤ α`). -/
noncomputable instance instMetricSpaceHSTLeaf : MetricSpace (HSTLeaf Δ h α hα) where
  dist := HSTLeaf.hstDist
  dist_self := HSTLeaf.hstDist_self
  dist_comm := HSTLeaf.hstDist_comm
  dist_triangle := HSTLeaf.hstDist_triangle
  eq_of_dist_eq_zero h := HSTLeaf.eq_of_hstDist_eq_zero h

lemma HSTLeaf.dist_eq (u v : HSTLeaf Δ h α hα) :
    dist u v = 2 * ∑ i ∈ Finset.Ico (HSTLeaf.lcaDepth u v) h, α ^ (-(i : ℤ)) := by
  change HSTLeaf.hstDist u v = _
  rfl

lemma HSTLeaf.dist_eq_lcaHeight (u v : HSTLeaf Δ h α hα) :
    dist u v = 2 * ∑ i ∈ Finset.Ico (h - HSTLeaf.lcaHeight u v) h, α ^ (-(i : ℤ)) := by
  rw [HSTLeaf.dist_eq, HSTLeaf.lcaHeight, Nat.sub_sub_self (HSTLeaf.lcaDepth_le u v)]

/-- Discrete measurable space on the finite HST leaf set. -/
instance instMeasurableSpaceHSTLeaf : MeasurableSpace (HSTLeaf Δ h α hα) := ⊤

instance instMeasurableSingletonClassHSTLeaf :
    MeasurableSingletonClass (HSTLeaf Δ h α hα) where
  measurableSet_singleton _ := trivial

/-- Number of servers `\hat{s}(v)` located in the subtree rooted at node `v`. -/
def serverCount {n : ℕ} (S : Fin n → HSTLeaf Δ h α hα) (v : HSTNode Δ h) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (S i)).card

/-- Number of requests `\hat{r}(v)` located in the subtree rooted at node `v`. -/
def requestCount {n : ℕ} (R : Fin n → HSTLeaf Δ h α hα) (v : HSTNode Δ h) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i)).card

lemma serverCount_eq_card {n : ℕ} (S : Fin n → HSTLeaf Δ h α hα) (v : HSTNode Δ h) :
    serverCount S v = (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (S i)).card := by rfl

lemma requestCount_eq_card {n : ℕ} (R : Fin n → HSTLeaf Δ h α hα) (v : HSTNode Δ h) :
    requestCount R v = (Finset.univ.filter fun i : Fin n ↦ v.inSubtree (R i)).card := by rfl

lemma serverCount_eq_requestCount {n : ℕ} (S : Fin n → HSTLeaf Δ h α hα) (v : HSTNode Δ h) :
    serverCount S v = requestCount S v := by rfl

/-- Marginal probability `\mu_{\D_i}(v)` that a draw from `μ` falls in subtree `v`. -/
noncomputable def subtreeProb (μ : Measure (HSTLeaf Δ h α hα)) (v : HSTNode Δ h) : ℝ :=
  μ.real {u : HSTLeaf Δ h α hα | v.inSubtree u}

lemma subtreeProb_eq (μ : Measure (HSTLeaf Δ h α hα)) (v : HSTNode Δ h) :
    subtreeProb μ v = μ.real {u : HSTLeaf Δ h α hα | v.inSubtree u} := by rfl

/-- Expected number of requests `\mu_{\D}(v) = ∑_i \mu_{\D_i}(v)` in subtree `v`. -/
noncomputable def subtreeExpected {n : ℕ} (μ : Fin n → Measure (HSTLeaf Δ h α hα))
    (v : HSTNode Δ h) : ℝ :=
  ∑ i : Fin n, subtreeProb (μ i) v

lemma subtreeExpected_eq {n : ℕ} (μ : Fin n → Measure (HSTLeaf Δ h α hα)) (v : HSTNode Δ h) :
    subtreeExpected μ v = ∑ i : Fin n, subtreeProb (μ i) v := by rfl

lemma subtreeExpected_nonneg {n : ℕ} (μ : Fin n → Measure (HSTLeaf Δ h α hα)) (v : HSTNode Δ h) :
    0 ≤ subtreeExpected μ v :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

lemma card_nodesAtHeight {j : ℕ} (hj : j ≤ h) :
    (nodesAtHeight Δ h j).card = Δ ^ (h - j) := by
  let emb : (Fin (h - j) → Fin Δ) ↪ HSTNode Δ h :=
    ⟨fun f ↦ ⟨⟨h - j, by omega⟩, f⟩, fun f₁ f₂ h' ↦ by
      have hsig : (⟨⟨h - j, by omega⟩, f₁⟩ : HSTNode Δ h) = ⟨⟨h - j, by omega⟩, f₂⟩ := h'
      exact eq_of_heq (Sigma.mk.inj hsig).2⟩
  have heq : nodesAtHeight Δ h j = (Finset.univ : Finset (Fin (h - j) → Fin Δ)).map emb := by
    ext ⟨⟨k, hk⟩, p⟩
    rw [mem_nodesAtHeight_iff, Finset.mem_map]
    simp only [HSTNode.height, Finset.mem_univ, true_and, emb]
    constructor
    · intro hkj
      have hk_le : k ≤ h := Nat.le_of_lt_succ hk
      have hk_eq : k = h - j := by omega
      subst hk_eq
      exact ⟨p, rfl⟩
    · rintro ⟨f, hf⟩
      have hk_eq : h - j = k := congrArg (fun x : HSTNode Δ h ↦ x.1.1) hf
      omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma HSTLeaf.ancestor_inSubtree (u : HSTLeaf Δ h α hα) (ℓ : ℕ) (hℓ : ℓ ≤ h) :
    (u.ancestor ℓ hℓ).inSubtree u := by
  intro i
  rfl

lemma HSTLeaf.ancestor_height (u : HSTLeaf Δ h α hα) (ℓ : ℕ) (hℓ : ℓ ≤ h) :
    (u.ancestor ℓ hℓ).height = ℓ := by
  change h - (h - ℓ) = ℓ
  exact Nat.sub_sub_self hℓ

lemma HSTNode.inSubtree_iff_eq_ancestor {v : HSTNode Δ h} {u : HSTLeaf Δ h α hα} :
    v.inSubtree u ↔ u.ancestor v.height v.height_le = v := by
  have hval_eq : ∀ {m k : ℕ} (hm : m = k) (i : Fin m) (j : Fin k), HEq i j → i.1 = j.1 := by
    rintro m k rfl i j h
    rw [eq_of_heq h]
  constructor
  · rcases v with ⟨⟨k, hk⟩, p⟩
    intro hin
    have hk_le : k ≤ h := Nat.le_of_lt_succ hk
    have hsub : h - (h - k) = k := Nat.sub_sub_self hk_le
    unfold HSTLeaf.ancestor HSTNode.height
    refine Sigma.ext (Fin.ext hsub) ?_
    refine Function.hfunext (by simp [hsub]) fun i j hij ↦ ?_
    have hij_val : i.1 = j.1 := hval_eq hsub i j hij
    have hj := hin j
    have heq : (⟨i.1, by omega⟩ : Fin h) = ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩ := Fin.ext hij_val
    simpa [heq] using heq_of_eq hj
  · intro heq
    rw [← heq]
    exact HSTLeaf.ancestor_inSubtree u v.height v.height_le

end HSTLeafMetric

end HST

end Papers.arxiv_2510_20288
