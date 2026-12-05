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

public import Papers.arxiv_2510_01461.HybridAlgorithm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Sufficient-Increase Hybrid Refinement and Nonsmooth ReLU Non-Vacuity

This module formalizes under standard Lean axioms the sufficient-increase CDSM-skip refinement of
the hybrid directional-attack optimization algorithm and joint intended-domain non-vacuity on a
nonsmooth piecewise-linear residual ReLU neural network surrogate from Bouchet and Vidal,
*Optimization by Directional Attacks: Solving Problems with Neural Network Surrogates*
(`arXiv:2510.01461`, Section 4.2, Remark `\label{remark:hybrid_improvements}`).

## Main declarations

- `Papers.arxiv_2510_01461.IsSufficientIncreaseStep`,
  `Papers.arxiv_2510_01461.IsSufficientIncreaseHybridSequence`,
  `Papers.arxiv_2510_01461.exists_isSufficientIncreaseHybridSequence`,
  `Papers.arxiv_2510_01461.finite_sufficientIncreaseSkips`,
  `Papers.arxiv_2510_01461.convergence_hybrid_sufficient_increase`: sufficient-increase CDSM-skip
  refinement, constructive sequence existence, finiteness of skipped CDSM steps, and preserved
  local convergence.
- `Papers.arxiv_2510_01461.optimalSuccessfulAttackOperator`,
  `Papers.arxiv_2510_01461.isCompact_and_isSuccessfulAttackOperator_optimalSuccessful`,
  `Papers.arxiv_2510_01461.reluResSurrogate`, `Papers.arxiv_2510_01461.quadTargetGoal`,
  `Papers.arxiv_2510_01461.quadBoxConstraint`, `Papers.arxiv_2510_01461.reluOptSuccAttack`,
  `Papers.arxiv_2510_01461.joint_nonvacuity_relu_surrogate`: concrete 2D nonsmooth residual ReLU
  neural network problem simultaneously witnessing non-differentiability at `x₀ = 0`, problem
  regularity, successful directional attacks, and convergent CDSM, hybrid, and sufficient-increase
  hybrid runs (with an active CDSM skip at `k = 0`).

## Source correspondence

- Section 4.2, Remark (`\label{remark:hybrid_improvements}`, line 1173):
  `IsSufficientIncreaseStep`, `IsSufficientIncreaseHybridSequence`,
  `exists_isSufficientIncreaseHybridSequence`, `finite_sufficientIncreaseSkips`,
  `convergence_hybrid_sufficient_increase`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01461

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Sufficient-Increase CDSM-Skip Variant -/

section SufficientIncrease
variable {X : Type*} {m p : ℕ}
  {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ} {attack : X → ℝ → Set X}
  {covering search : X → Set X → Set X} {poll : X → ℝ → Set X → Set X}
  {τInc ε τAtck τCdsm : ℝ} {x xSharp : ℕ → X} {rAtck rCdsm : ℕ → ℝ} {H HSharp : ℕ → Set X}

/-- Second half-step of the sufficient-increase hybrid algorithm: if `xSharp` achieves sufficient
increase `f (Φ x) + τInc * |f (Φ x)| + ε ≤ f (Φ xSharp)` over `x`, skip `iteration_cdsm` and keep
`(xSharp, rCdsm, HSharp)`; otherwise execute `iteration_cdsm`. -/
def IsSufficientIncreaseStep
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τInc ε τCdsm : ℝ) (x xSharp : X) (rCdsm : ℝ) (HSharp : Set X)
    (x' : X) (rCdsm' : ℝ) (H' : Set X) : Prop :=
  (f (Φ x) + τInc * |f (Φ x)| + ε ≤ f (Φ xSharp) ∧
      x' = xSharp ∧ rCdsm' = rCdsm ∧ H' = HSharp) ∨
    (¬ (f (Φ x) + τInc * |f (Φ x)| + ε ≤ f (Φ xSharp)) ∧
      IsCDSMIteration Φ f c covering search poll xSharp rCdsm HSharp τCdsm x' rCdsm' H')

lemma isSufficientIncreaseStep_def
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τInc ε τCdsm : ℝ) (x xSharp : X) (rCdsm : ℝ) (HSharp : Set X)
    (x' : X) (rCdsm' : ℝ) (H' : Set X) :
    IsSufficientIncreaseStep Φ f c covering search poll τInc ε τCdsm
      x xSharp rCdsm HSharp x' rCdsm' H' =
      ((f (Φ x) + τInc * |f (Φ x)| + ε ≤ f (Φ xSharp) ∧
          x' = xSharp ∧ rCdsm' = rCdsm ∧ H' = HSharp) ∨
        (¬ (f (Φ x) + τInc * |f (Φ x)| + ε ≤ f (Φ xSharp)) ∧
          IsCDSMIteration Φ f c covering search poll
            xSharp rCdsm HSharp τCdsm x' rCdsm' H')) := by rfl

@[grind =] lemma isSufficientIncreaseStep_iff
    {x₀ xS₀ : X} {rC₀ : ℝ} {HS₀ : Set X} {x' : X} {rC' : ℝ} {H' : Set X} :
    IsSufficientIncreaseStep Φ f c covering search poll τInc ε τCdsm
      x₀ xS₀ rC₀ HS₀ x' rC' H' ↔
      (f (Φ x₀) + τInc * |f (Φ x₀)| + ε ≤ f (Φ xS₀) ∧
          x' = xS₀ ∧ rC' = rC₀ ∧ H' = HS₀) ∨
        (¬ (f (Φ x₀) + τInc * |f (Φ x₀)| + ε ≤ f (Φ xS₀)) ∧
          IsCDSMIteration Φ f c covering search poll
            xS₀ rC₀ HS₀ τCdsm x' rC' H') := Iff.rfl

/-- Trajectory recurrence of the hybrid algorithm with sufficient-increase CDSM skipping
(`0 ≤ τInc`, `0 < ε`). -/
def IsSufficientIncreaseHybridSequence [Add X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (attack : X → ℝ → Set X)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τInc ε τAtck τCdsm : ℝ)
    (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X) : Prop :=
  0 ≤ τInc ∧ 0 < ε ∧ 1 < τAtck ∧ 1 < τCdsm ∧
    x 0 ∈ feasibleSet Φ c ∧ 0 < rAtck 0 ∧ 0 < rCdsm 0 ∧ H 0 = {x 0} ∧
    (∀ k : ℕ, IsAttackIteration Φ f c attack
      (x k) (rAtck k) (H k) τAtck (xSharp k) (rAtck (k + 1)) (HSharp k)) ∧
    (∀ k : ℕ, IsSufficientIncreaseStep Φ f c covering search poll τInc ε τCdsm
      (x k) (xSharp k) (rCdsm k) (HSharp k) (x (k + 1)) (rCdsm (k + 1)) (H (k + 1)))

lemma isSufficientIncreaseHybridSequence_def [Add X]
    (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ) (attack : X → ℝ → Set X)
    (covering search : X → Set X → Set X) (poll : X → ℝ → Set X → Set X)
    (τInc ε τAtck τCdsm : ℝ)
    (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X) :
    IsSufficientIncreaseHybridSequence Φ f c attack covering search poll
      τInc ε τAtck τCdsm x xSharp rAtck rCdsm H HSharp =
      (0 ≤ τInc ∧ 0 < ε ∧ 1 < τAtck ∧ 1 < τCdsm ∧
        x 0 ∈ feasibleSet Φ c ∧ 0 < rAtck 0 ∧ 0 < rCdsm 0 ∧ H 0 = {x 0} ∧
        (∀ k : ℕ, IsAttackIteration Φ f c attack
          (x k) (rAtck k) (H k) τAtck (xSharp k) (rAtck (k + 1)) (HSharp k)) ∧
        (∀ k : ℕ, IsSufficientIncreaseStep Φ f c covering search poll τInc ε τCdsm
          (x k) (xSharp k) (rCdsm k) (HSharp k) (x (k + 1)) (rCdsm (k + 1)) (H (k + 1)))) := by
  rfl

@[grind =] lemma isSufficientIncreaseHybridSequence_iff [Add X] :
    IsSufficientIncreaseHybridSequence Φ f c attack covering search poll
      τInc ε τAtck τCdsm x xSharp rAtck rCdsm H HSharp ↔
      0 ≤ τInc ∧ 0 < ε ∧ 1 < τAtck ∧ 1 < τCdsm ∧
        x 0 ∈ feasibleSet Φ c ∧ 0 < rAtck 0 ∧ 0 < rCdsm 0 ∧ H 0 = {x 0} ∧
        (∀ k : ℕ, IsAttackIteration Φ f c attack
          (x k) (rAtck k) (H k) τAtck (xSharp k) (rAtck (k + 1)) (HSharp k)) ∧
        (∀ k : ℕ, IsSufficientIncreaseStep Φ f c covering search poll τInc ε τCdsm
          (x k) (xSharp k) (rCdsm k) (HSharp k) (x (k + 1)) (rCdsm (k + 1)) (H (k + 1))) := Iff.rfl

/-- Simultaneous history-maximality invariant for `IsSufficientIncreaseHybridSequence`. -/
theorem IsSufficientIncreaseHybridSequence.isMaxOn_H_and_HSharp [Add X]
    (hseq : IsSufficientIncreaseHybridSequence Φ f c attack covering search poll
      τInc ε τAtck τCdsm x xSharp rAtck rCdsm H HSharp) (k : ℕ) :
    (x k ∈ H k ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (H k ∩ feasibleSet Φ c) (x k)) ∧
      (xSharp k ∈ HSharp k ∩ feasibleSet Φ c ∧
        IsMaxOn (f ∘ Φ) (HSharp k ∩ feasibleSet Φ c) (xSharp k)) := by
  rcases hseq with ⟨_, _, _, _, hx0, _, _, hH0, hatck, hstep⟩
  induction k with
  | zero =>
    have hx0_max : x 0 ∈ H 0 ∩ feasibleSet Φ c ∧ IsMaxOn (f ∘ Φ) (H 0 ∩ feasibleSet Φ c) (x 0) := by
      refine ⟨⟨by simp [hH0], hx0⟩, fun y hy ↦ ?_⟩
      have hyx : y = x 0 := by simpa [hH0] using hy.1
      exact hyx ▸ le_rfl
    exact ⟨hx0_max, (hatck 0).isMaxOn_history hx0_max.1 hx0_max.2⟩
  | succ k ih =>
    have hx_succ : x (k + 1) ∈ H (k + 1) ∩ feasibleSet Φ c ∧
        IsMaxOn (f ∘ Φ) (H (k + 1) ∩ feasibleSet Φ c) (x (k + 1)) := by
      rcases hstep k with ⟨_, hx', _, hH'⟩ | ⟨_, hcdsm⟩
      · rw [hx', hH']; exact ih.2
      · exact hcdsm.isMaxOn_history ih.2.1 ih.2.2
    exact ⟨hx_succ, (hatck (k + 1)).isMaxOn_history hx_succ.1 hx_succ.2⟩

/-- Monotonicity `f (Φ (x k)) ≤ f (Φ (xSharp k))` and `f (Φ (xSharp k)) ≤ f (Φ (x (k + 1)))` along
`IsSufficientIncreaseHybridSequence`. -/
theorem IsSufficientIncreaseHybridSequence.objective_step_le [Add X]
    (hseq : IsSufficientIncreaseHybridSequence Φ f c attack covering search poll
      τInc ε τAtck τCdsm x xSharp rAtck rCdsm H HSharp) (k : ℕ) :
    f (Φ (x k)) ≤ f (Φ (xSharp k)) ∧ f (Φ (xSharp k)) ≤ f (Φ (x (k + 1))) := by
  refine ⟨(hseq.2.2.2.2.2.2.2.2.1 k).objective_mono, ?_⟩
  rcases hseq.2.2.2.2.2.2.2.2.2 k with ⟨_, hx', _, _⟩ | ⟨_, hcdsm⟩
  · rw [hx']
  · exact hcdsm.objective_mono

/-- On any regular composite problem, the sufficient-increase condition
`f (Φ (x k)) + τInc * |f (Φ (x k))| + ε ≤ f (Φ (xSharp k))` can hold at only finitely many
iterations `k : ℕ`. -/
theorem finite_sufficientIncreaseSkips [TopologicalSpace X] [Add X]
    (hprob : IsRegularCompositeProblem Φ f c)
    (hseq : IsSufficientIncreaseHybridSequence Φ f c attack covering search poll
      τInc ε τAtck τCdsm x xSharp rAtck rCdsm H HSharp) :
    {k : ℕ | f (Φ (x k)) + τInc * |f (Φ (x k))| + ε ≤ f (Φ (xSharp k))}.Finite := by
  let S : Set ℕ := {k : ℕ | f (Φ (x k)) + τInc * |f (Φ (x k))| + ε ≤ f (Φ (xSharp k))}
  let u : ℕ → ℝ := fun k ↦ f (Φ (x k))
  have hτInc : 0 ≤ τInc := hseq.1
  have hε : 0 < ε := hseq.2.1
  obtain ⟨xMax, hxMax⟩ := hprob.exists_isGlobalSolution
  have hu_bdd : ∀ k : ℕ, u k ≤ f (Φ xMax) := fun k ↦
    (isGlobalSolution_iff.mp hxMax).2 (hseq.isMaxOn_H_and_HSharp k).1.1.2
  have hu_step : ∀ k : ℕ, 0 ≤ u (k + 1) - u k := fun k ↦ by
    have h := hseq.objective_step_le k; dsimp only [u]; linarith [h.1, h.2]
  have hu_jump : ∀ k ∈ S, ε ≤ u (k + 1) - u k := fun k hk ↦ by
    have hk' : f (Φ (x k)) + τInc * |f (Φ (x k))| + ε ≤ f (Φ (xSharp k)) := hk
    have h := hseq.objective_step_le k
    have hnonneg : 0 ≤ τInc * |f (Φ (x k))| := mul_nonneg hτInc (abs_nonneg _)
    change ε ≤ f (Φ (x (k + 1))) - f (Φ (x k)); linarith [hk', h.2, hnonneg]
  by_contra hinf
  rw [Set.not_finite] at hinf
  let M : ℕ := Nat.floor ((f (Φ xMax) - u 0) / ε) + 1
  obtain ⟨F₀, hF₀_sub, hF₀_card⟩ := hinf.exists_subset_card_eq M
  let N : ℕ := F₀.sup id + 1
  have hF₀_range : F₀ ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hcard_mul : (M : ℝ) * ε ≤ f (Φ xMax) - u 0 := by
    calc
      (M : ℝ) * ε = ∑ _k ∈ F₀, ε := by simp [hF₀_card]
      _ ≤ ∑ k ∈ F₀, (u (k + 1) - u k) := Finset.sum_le_sum fun k hk ↦ hu_jump k (hF₀_sub hk)
      _ ≤ ∑ k ∈ Finset.range N, (u (k + 1) - u k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF₀_range fun k _ _ ↦ hu_step k
      _ = u N - u 0 := Finset.sum_range_sub u N
      _ ≤ f (Φ xMax) - u 0 := sub_le_sub_right (hu_bdd N) _
  have hgt : (f (Φ xMax) - u 0) / ε < M := by exact_mod_cast Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ hε).mp hgt]

/-- Preserved local convergence under sufficient-increase CDSM skipping: because `iteration_cdsm`
is skipped at most finitely many times, `xSharp` still admits at least one cluster point and every
cluster point of `xSharp` is a local solution. -/
theorem convergence_hybrid_sufficient_increase [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hprob : IsRegularCompositeProblem Φ f c)
    (hcov : IsCoveringOperator covering)
    (hseq : IsSufficientIncreaseHybridSequence Φ f c attack covering search poll
      τInc ε τAtck τCdsm x xSharp rAtck rCdsm H HSharp) :
    (∃ xStar : X, MapClusterPt xStar Filter.atTop xSharp) ∧
      ∀ xStar : X, MapClusterPt xStar Filter.atTop xSharp → IsLocalSolution Φ f c xStar := by
  have hfin := finite_sufficientIncreaseSkips hprob hseq
  let K₀ : ℕ := hfin.toFinset.sup id + 1
  have hno_skip : ∀ j : ℕ,
      ¬ (f (Φ (x (K₀ + j))) + τInc * |f (Φ (x (K₀ + j)))| + ε ≤ f (Φ (xSharp (K₀ + j)))) := by
    intro j hmem
    have hle : K₀ + j ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
    omega
  let xS' : ℕ → X := fun j ↦ xSharp (K₀ + j)
  let HS' : ℕ → Set X := fun j ↦ HSharp (K₀ + j)
  have hcov_step : ∀ j : ℕ, HS' j ∪ covering (xS' j) (HS' j) ⊆ HS' (j + 1) := by
    intro j
    rcases hseq.2.2.2.2.2.2.2.2.2 (K₀ + j) with ⟨hmem, _⟩ | ⟨_, hcdsm⟩
    · exact (hno_skip j hmem).elim
    · have h1 := hcdsm.covering_subset_history
      have h2 := (hseq.2.2.2.2.2.2.2.2.1 (K₀ + j + 1)).history_subset
      simpa only [xS', HS', Nat.add_assoc] using h1.trans h2
  have habb := audet_bouchet_bourdin_covering_convergence
    hprob.continuous_composite.continuousOn (isAmple_iff.mp hprob.isAmple_feasibleSet)
    hprob.isCompact_feasibleSet hcov (hseq.isMaxOn_H_and_HSharp K₀).2.1.2
    ⟨xS' 0, (hseq.isMaxOn_H_and_HSharp K₀).2.1.1⟩ hcov_step
    (fun j ↦ by
      simpa only [xS', HS', Nat.add_assoc] using (hseq.isMaxOn_H_and_HSharp (K₀ + (j + 1))).2)
  have hshift_eq : Filter.map xS' Filter.atTop = Filter.map xSharp Filter.atTop := by
    have hfun : xS' = xSharp ∘ (fun j ↦ K₀ + j) := rfl
    rw [hfun, ← Filter.map_map]; congr 1; simp_rw [Nat.add_comm K₀]
    exact Filter.map_add_atTop_eq_nat K₀
  have hcl_iff : ∀ xStar : X,
      MapClusterPt xStar Filter.atTop xS' ↔ MapClusterPt xStar Filter.atTop xSharp :=
    fun xStar ↦ by simp only [MapClusterPt, hshift_eq]
  refine ⟨?_, fun xStar hxStar ↦ ?_⟩
  · obtain ⟨xStar, hxStar⟩ := habb.1; exact ⟨xStar, (hcl_iff xStar).mp hxStar⟩
  · obtain ⟨hxF, _, hloc⟩ := habb.2 xStar ((hcl_iff xStar).mpr hxStar)
    exact isLocalSolution_iff.mpr ⟨hxF, hloc⟩

/-- Constructive existence of `IsSufficientIncreaseHybridSequence` on a finite-dimensional real
normed space whenever `((fun d ↦ x + d) '' attack x r) ∩ feasibleSet Φ c` and
`poll x r H ∩ feasibleSet Φ c` are compact for all inputs. -/
theorem exists_isSufficientIncreaseHybridSequence [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X]
    (hprob : IsRegularCompositeProblem Φ f c) (hcov : IsCoveringOperator covering)
    (hsearch : IsSearchOperator search)
    (hatck_comp : ∀ x r, IsCompact (((fun d ↦ x + d) '' attack x r) ∩ feasibleSet Φ c))
    (hpoll_comp : ∀ x r H, IsCompact (poll x r H ∩ feasibleSet Φ c))
    (hτInc : 0 ≤ τInc) (hε : 0 < ε) (hτA : 1 < τAtck) (hτC : 1 < τCdsm)
    {x₀ : X} (hx₀ : x₀ ∈ feasibleSet Φ c) {rA₀ rC₀ : ℝ} (hrA₀ : 0 < rA₀) (hrC₀ : 0 < rC₀) :
    ∃ (x xSharp : ℕ → X) (rAtck rCdsm : ℕ → ℝ) (H HSharp : ℕ → Set X),
      x 0 = x₀ ∧ rAtck 0 = rA₀ ∧ rCdsm 0 = rC₀ ∧
        IsSufficientIncreaseHybridSequence Φ f c attack covering search poll
          τInc ε τAtck τCdsm x xSharp rAtck rCdsm H HSharp := by
  classical
  let State := { s : X × ℝ × ℝ × Set X // s.2.2.2.Nonempty }
  have hAtck : ∀ s : State, ∃ mid : X × ℝ × Set X,
      IsAttackIteration Φ f c attack s.1.1 s.1.2.1 s.1.2.2.2 τAtck mid.1 mid.2.1 mid.2.2 ∧
        mid.2.2.Nonempty := fun s ↦ by
    obtain ⟨xS, rA', HS, hA⟩ := exists_isAttackIteration_of_isCompact
      (H := s.1.2.2.2) τAtck hprob.continuous_composite.continuousOn (hatck_comp s.1.1 s.1.2.1)
    exact ⟨(xS, rA', HS), hA, s.2.mono hA.history_subset⟩
  let midOf : State → X × ℝ × Set X := fun s ↦ (hAtck s).choose
  have hStep : ∀ s : State, ∃ next : State,
      IsSufficientIncreaseStep Φ f c covering search poll τInc ε τCdsm
        s.1.1 (midOf s).1 s.1.2.2.1 (midOf s).2.2 next.1.1 next.1.2.2.1 next.1.2.2.2 ∧
        next.1.2.1 = (midOf s).2.1 := fun s ↦ by
    have hHS_ne : (midOf s).2.2.Nonempty := (hAtck s).choose_spec.2
    by_cases hskip : f (Φ s.1.1) + τInc * |f (Φ s.1.1)| + ε ≤ f (Φ (midOf s).1)
    · exact ⟨⟨((midOf s).1, (midOf s).2.1, s.1.2.2.1, (midOf s).2.2), hHS_ne⟩,
        Or.inl ⟨hskip, rfl, rfl, rfl⟩, rfl⟩
    · have hC_comp := (hcov.isCompact (midOf s).1 hHS_ne).inter_right hprob.isClosed_feasibleSet
      obtain ⟨x', rC', H', hC⟩ := exists_isCDSMIteration_of_isCompact τCdsm
        hprob.continuous_composite.continuousOn hC_comp (hsearch.finite (midOf s).1 (midOf s).2.2)
        (hpoll_comp (midOf s).1 s.1.2.2.1 (midOf s).2.2)
      exact ⟨⟨(x', (midOf s).2.1, rC', H'),
        hHS_ne.mono (Set.subset_union_left.trans hC.covering_subset_history)⟩,
        Or.inr ⟨hskip, hC⟩, rfl⟩
  let step : State → State := fun s ↦ (hStep s).choose
  let sSeq : ℕ → State := fun k ↦ step^[k] ⟨(x₀, rA₀, rC₀, {x₀}), Set.singleton_nonempty x₀⟩
  refine ⟨fun k ↦ (sSeq k).1.1, fun k ↦ (midOf (sSeq k)).1,
    fun k ↦ (sSeq k).1.2.1, fun k ↦ (sSeq k).1.2.2.1,
    fun k ↦ (sSeq k).1.2.2.2, fun k ↦ (midOf (sSeq k)).2.2,
    rfl, rfl, rfl, hτInc, hε, hτA, hτC, hx₀, hrA₀, hrC₀, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hsucc : sSeq (k + 1) = step (sSeq k) := Function.iterate_succ_apply' step k _
    have hrA_eq : (sSeq (k + 1)).1.2.1 = (midOf (sSeq k)).2.1 := by
      rw [hsucc]; exact (hStep (sSeq k)).choose_spec.2
    dsimp only; rw [hrA_eq]; exact (hAtck (sSeq k)).choose_spec.1
  · have hsucc : sSeq (k + 1) = step (sSeq k) := Function.iterate_succ_apply' step k _
    dsimp only; rw [hsucc]; exact (hStep (sSeq k)).choose_spec.1

end SufficientIncrease

/-! ### 2. Joint Intended-Domain Non-Vacuity on a Nonsmooth Residual ReLU Neural Network -/

section NonVacuity

/-- Optimal-successful directional attack operator returning those optimal directional attacks in
direction `gradient f (Φ x)` that strictly decrease the attack loss over the zero displacement. -/
noncomputable def optimalSuccessfulAttackOperator {X : Type*} [PseudoMetricSpace X] [Zero X] [Add X]
    {m p : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (x : X) (r : ℝ) : Set X :=
  optimalAttackSet Φ c L x r (gradient f (Φ x)) ∩
    successfulAttackSet Φ c L x r (gradient f (Φ x))

lemma optimalSuccessfulAttackOperator_def {X : Type*} [PseudoMetricSpace X] [Zero X] [Add X]
    {m p : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ)
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (x : X) (r : ℝ) :
    optimalSuccessfulAttackOperator Φ f c L x r =
      (optimalAttackSet Φ c L x r (gradient f (Φ x)) ∩
        successfulAttackSet Φ c L x r (gradient f (Φ x))) := by rfl

@[simp, grind =] lemma mem_optimalSuccessfulAttackOperator_iff
    {X : Type*} [PseudoMetricSpace X] [Zero X] [Add X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} {x d : X} {r : ℝ} :
    d ∈ optimalSuccessfulAttackOperator Φ f c L x r ↔
      d ∈ optimalAttackSet Φ c L x r (gradient f (Φ x)) ∧
        d ∈ successfulAttackSet Φ c L x r (gradient f (Φ x)) := Iff.rfl

/-- On a finite-dimensional real normed space, for any regular composite problem and any loss `L`
continuous in its first argument, `optimalSuccessfulAttackOperator` is compact-valued and satisfies
`IsSuccessfulAttackOperator` whenever `IsWellSuitedLoss L` holds. -/
theorem isCompact_and_isSuccessfulAttackOperator_optimalSuccessful
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {m p : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin m)} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : EuclideanSpace ℝ (Fin m) → Fin p → ℝ}
    {L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hprob : IsRegularCompositeProblem Φ f c) (hL_ws : IsWellSuitedLoss L)
    (hL_cont : ∀ y₂, Continuous (fun y₁ ↦ L y₁ y₂)) :
    (∀ x r, IsCompact (optimalSuccessfulAttackOperator Φ f c L x r)) ∧
      IsSuccessfulAttackOperator Φ f c L (optimalSuccessfulAttackOperator Φ f c L) := by
  refine ⟨fun x r ↦ ?_, isSuccessfulAttackOperator_iff.mpr
    ⟨hL_ws, fun _ _ _ ↦ Set.inter_subset_right, fun x r _ hne ↦ ?_⟩⟩
  · set u := gradient f (Φ x)
    rcases Set.eq_empty_or_nonempty
      (optimalSuccessfulAttackOperator Φ f c L x r) with hemp | ⟨d₀, hd₀⟩
    · exact hemp ▸ isCompact_empty
    · have heq : optimalSuccessfulAttackOperator Φ f c L x r = optimalAttackSet Φ c L x r u := by
        refine Set.inter_eq_left.mpr fun d hd ↦ ?_
        have hd_opt := mem_optimalAttackSet_iff.mp hd
        have hd₀_opt := mem_optimalAttackSet_iff.mp hd₀.1
        have hd₀_succ := mem_successfulAttackSet_iff.mp hd₀.2
        exact mem_successfulAttackSet_iff.mpr ⟨hd_opt.1, (hd_opt.2 hd₀_opt.1).trans_lt hd₀_succ.2⟩
      rw [heq]
      exact isCompact_optimalAttackSet
        hprob.continuous_surrogate (hL_cont _) hprob.isClosed_feasibleSet
  · set u := gradient f (Φ x)
    obtain ⟨d₀, hd₀⟩ := hne
    have hd₀_succ := mem_successfulAttackSet_iff.mp hd₀
    have hcont_d : ContinuousOn (fun d' ↦ L (diffNN Φ x d') (normalizedDir u))
        (feasibleAttackSet Φ c L x r u) :=
      ((hL_cont _).comp (continuous_diffNN hprob.continuous_surrogate x)).continuousOn
    obtain ⟨dStar, hd_feas, hd_min⟩ :=
      (isCompact_feasibleAttackSet L hprob.isClosed_feasibleSet x r u).exists_isMinOn
        ⟨d₀, hd₀_succ.1⟩ hcont_d
    exact ⟨dStar, mem_optimalAttackSet_iff.mpr ⟨hd_feas, hd_min⟩,
      mem_successfulAttackSet_iff.mpr ⟨hd_feas, (hd_min hd₀_succ.1).trans_lt hd₀_succ.2⟩⟩

/-- Continuous piecewise-linear residual ReLU neural network surrogate
`x ↦ (max (x i) 0 + x i)_i` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def reluResSurrogate (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ max (x i) 0 + x i

lemma reluResSurrogate_def :
    reluResSurrogate = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i ↦ max (x i) 0 + x i := by rfl

@[simp, grind =] lemma reluResSurrogate_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    reluResSurrogate x i = max (x i) 0 + x i := by rfl

/-- Smooth concave quadratic goal `y ↦ -(y 0 - 1) ^ 2 - (y 1 - 1) ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quadTargetGoal (y : EuclideanSpace ℝ (Fin 2)) : ℝ := -(y 0 - 1) ^ 2 - (y 1 - 1) ^ 2

lemma quadTargetGoal_def :
    quadTargetGoal = fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 - 1) ^ 2 - (y 1 - 1) ^ 2 := by rfl

@[simp, grind =] lemma quadTargetGoal_apply (y : EuclideanSpace ℝ (Fin 2)) :
    quadTargetGoal y = -(y 0 - 1) ^ 2 - (y 1 - 1) ^ 2 := by rfl

/-- Componentwise quadratic box constraint `y ↦ ((y i) ^ 2 - 16)_i` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quadBoxConstraint (y : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := fun i ↦ (y i) ^ 2 - 16

lemma quadBoxConstraint_def :
    quadBoxConstraint = fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ (y i) ^ 2 - 16 := by rfl

@[simp, grind =] lemma quadBoxConstraint_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    quadBoxConstraint y i = (y i) ^ 2 - 16 := by rfl

/-- Optimal-successful attack operator for `(reluResSurrogate, quadTargetGoal, quadBoxConstraint)`
with `expConeLoss (1 / 2)`. -/
noncomputable def reluOptSuccAttack :
    EuclideanSpace ℝ (Fin 2) → ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
  optimalSuccessfulAttackOperator reluResSurrogate quadTargetGoal quadBoxConstraint
    (expConeLoss (1 / 2))

lemma reluOptSuccAttack_def :
    reluOptSuccAttack =
      optimalSuccessfulAttackOperator reluResSurrogate quadTargetGoal quadBoxConstraint
        (expConeLoss (1 / 2)) := by rfl

@[simp, grind =] lemma reluOptSuccAttack_apply (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    reluOptSuccAttack x r =
      optimalSuccessfulAttackOperator reluResSurrogate quadTargetGoal quadBoxConstraint
        (expConeLoss (1 / 2)) x r := by rfl

private lemma hasGradientAt_quadTargetGoal (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quadTargetGoal !₂[-2 * (y 0 - 1), -2 * (y 1 - 1)] y := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
  have hh_lt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hident : quadTargetGoal (y + h) - quadTargetGoal y -
      ⟪!₂[-2 * (y 0 - 1), -2 * (y 1 - 1)], h⟫_ℝ = -‖h‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [quadTargetGoal, PiLp.add_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
      conj_trivial]
    ring
  rw [hident, Real.norm_eq_abs, abs_neg, abs_pow, abs_of_nonneg (norm_nonneg h), sq]
  exact mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg h)

private lemma feasibleSet_reluResSurrogate_eq :
    feasibleSet reluResSurrogate quadBoxConstraint =
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-4) 2} := by
  ext x; rw [mem_feasibleSet_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi : (max (x i) 0 + x i) ^ 2 - 16 ≤ 0 := h i
    rcases le_or_gt 0 (x i) with h0 | h0
    · rw [max_eq_left h0] at hi; exact ⟨by linarith, by nlinarith⟩
    · rw [max_eq_right h0.le] at hi; exact ⟨by nlinarith, by linarith⟩
  · have hi := h i; change (max (x i) 0 + x i) ^ 2 - 16 ≤ 0
    rcases le_or_gt 0 (x i) with h0 | h0
    · rw [max_eq_left h0]; nlinarith [hi.1, hi.2]
    · rw [max_eq_right h0.le]; nlinarith [hi.1, hi.2]

private lemma not_differentiableAt_reluResSurrogate_zero :
    ¬ DifferentiableAt ℝ reluResSurrogate 0 := by
  rintro ⟨L₀, hL₀⟩
  have hsurr0 : reluResSurrogate 0 = 0 := by ext i; simp
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one 0
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hL₀).bound (by norm_num : (0 : ℝ) < 1 / 4))
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have hnorm_pos : t • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm,
      mul_one]
    exact half_lt_self hδ
  have hnorm_neg : -(t • e₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hnorm_pos
  have hb_pos : ‖(reluResSurrogate (0 + t • e₀) - reluResSurrogate 0 - L₀ (t • e₀)) 0‖ ≤
      1 / 4 * ‖t • e₀‖ := (PiLp.norm_apply_le _ 0).trans (hbound hnorm_pos)
  have hb_neg : ‖(reluResSurrogate (0 + -(t • e₀)) - reluResSurrogate 0 - L₀ (-(t • e₀))) 0‖ ≤
      1 / 4 * ‖-(t • e₀)‖ := (PiLp.norm_apply_le _ 0).trans (hbound hnorm_neg)
  have hnt : -t ≤ 0 := by linarith
  have hval_pos :
      (reluResSurrogate (0 + t • e₀) - reluResSurrogate 0 - L₀ (t • e₀)) 0 =
        2 * t - t * (L₀ e₀) 0 := by
    rw [zero_add, hsurr0, sub_zero, map_smul]
    simp [e₀, max_eq_left ht_pos.le]; ring
  have hval_neg :
      (reluResSurrogate (0 + -(t • e₀)) - reluResSurrogate 0 - L₀ (-(t • e₀))) 0 =
        -t + t * (L₀ e₀) 0 := by
    rw [zero_add, hsurr0, sub_zero, map_neg, map_smul]
    simp [e₀, max_eq_right hnt]
  rw [hval_pos, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm,
    mul_one] at hb_pos
  rw [hval_neg, Real.norm_eq_abs, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm,
    mul_one] at hb_neg
  linarith [(abs_le.mp hb_pos).1, (abs_le.mp hb_pos).2,
    (abs_le.mp hb_neg).1, (abs_le.mp hb_neg).2, ht_pos]

private lemma isRegularCompositeProblem_reluResSurrogate :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet reluResSurrogate quadBoxConstraint ∧
      IsRegularCompositeProblem reluResSurrogate quadTargetGoal quadBoxConstraint := by
  have hcont_surr : Continuous reluResSurrogate :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).max continuous_const).add
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))
  have hcont_c : Continuous quadBoxConstraint :=
    continuous_pi fun i ↦
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).pow 2).sub continuous_const
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      feasibleSet reluResSurrogate quadBoxConstraint := by
    rw [feasibleSet_reluResSurrogate_eq]; intro i; simp
  refine ⟨h0_feas, isRegularCompositeProblem_iff.mpr ⟨hcont_surr,
    fun y ↦ (hasGradientAt_quadTargetGoal y).differentiableAt, ⟨0, h0_feas⟩, ?_, ?_⟩⟩
  · rw [isAmple_iff]
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Ioo (-4) 2} ∩ {x | x 1 ∈ Set.Ioo (-4) 2}
    have hcoord : ∀ i : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
      fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    have hU_open : IsOpen U :=
      (isOpen_Ioo.preimage (hcoord 0)).inter (isOpen_Ioo.preimage (hcoord 1))
    have hU_sub : U ⊆ interior (feasibleSet reluResSurrogate quadBoxConstraint) := by
      refine interior_maximal (fun z hz ↦ ?_) hU_open
      rw [feasibleSet_reluResSurrogate_eq]; intro i; fin_cases i
      exacts [Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2]
    intro x hx; rw [feasibleSet_reluResSurrogate_eq] at hx
    let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), -1]
    let tSeq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
    have ht_lim : Tendsto tSeq Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hz_lim : Tendsto (fun n : ℕ ↦ (1 - tSeq n) • x + tSeq n • c₀) Filter.atTop (𝓝 x) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).smul_const x).add
        (ht_lim.smul_const c₀)
    refine mem_closure_of_tendsto hz_lim (Filter.Eventually.of_forall fun n ↦ hU_sub ?_)
    have ht_pos : 0 < tSeq n := by dsimp [tSeq]; positivity
    have ht_le : tSeq n ≤ 1 := by
      dsimp [tSeq]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hx0 := hx 0; have hx1 := hx 1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, ht_pos, ht_le]
  · refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6).of_isClosed_subset
      (isClosed_feasibleSet hcont_surr hcont_c) fun x hx ↦ ?_
    rw [feasibleSet_reluResSurrogate_eq] at hx
    have hx0 := hx 0; have hx1 := hx 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 36 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    nlinarith [norm_nonneg x]

private lemma nonempty_reluOptSuccAttack_zero
    (hsucc : IsSuccessfulAttackOperator reluResSurrogate quadTargetGoal quadBoxConstraint
      (expConeLoss (1 / 2)) reluOptSuccAttack) :
    ∀ r ∈ Set.Ioc (0 : ℝ) 2, (reluOptSuccAttack 0 r).Nonempty := by
  rintro r ⟨hr0, hr2⟩
  refine hsucc.nonempty_of_successfulAttackSet_nonempty 0 hr0.le ?_
  have hsurr0 : reluResSurrogate 0 = 0 := by ext i; simp
  have hgrad0 : gradient quadTargetGoal (reluResSurrogate 0) = !₂[(2 : ℝ), 2] := by
    rw [hsurr0]; simpa using (hasGradientAt_quadTargetGoal 0).gradient
  let u : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
  let d : EuclideanSpace ℝ (Fin 2) := (r / 4) • u
  have hu_sq : ‖u‖ ^ 2 = 8 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
  have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u, hu_sq]
  have hd_ball : d ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : (r / 4 * ‖u‖) ^ 2 ≤ r ^ 2 := by nlinarith [hu_sq, hr0]
    nlinarith [norm_nonneg u, hr0]
  have hd_feas : quadBoxConstraint (reluResSurrogate 0 + diffNN reluResSurrogate 0 d) ≤ 0 := by
    rw [add_diffNN_eq, zero_add, ← mem_feasibleSet_iff, feasibleSet_reluResSurrogate_eq]
    intro i; fin_cases i <;> exact ⟨by simp [d, u]; linarith, by simp [d, u]; linarith⟩
  have hdiff_d : diffNN reluResSurrogate 0 d = (r / 2) • u := by
    ext i; fin_cases i <;>
      simp [diffNN_def, d, u, max_eq_left (by positivity : 0 ≤ r / 4 * 2)] <;>
      ring
  refine ⟨d, mem_successfulAttackSet_iff.mpr
    ⟨mem_feasibleAttackSet_iff.mpr ⟨hd_ball, hd_feas⟩, ?_⟩⟩
  rw [hgrad0, diffNN_zero, expConeLoss_zero_left, hdiff_d, expConeLoss_def,
    normalizedDir_of_ne_zero (norm_pos_iff.mp hu_pos), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ r / 2), inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, Real.exp_lt_one_iff]
  have hcancel : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp [hu_pos.ne']
  rw [hcancel]; nlinarith [hu_pos, hr0]

private lemma reluOptSuccAttack_zero_one_skip {d : EuclideanSpace ℝ (Fin 2)}
    (hd : d ∈ reluOptSuccAttack 0 1) :
    quadTargetGoal (reluResSurrogate 0) + (1 / 4 : ℝ) * |quadTargetGoal (reluResSurrogate 0)| +
        1 / 2 ≤ quadTargetGoal (reluResSurrogate (0 + d)) := by
  have hd_opt := mem_optimalAttackSet_iff.mp (mem_optimalSuccessfulAttackOperator_iff.mp hd).1
  have hsurr0 : reluResSurrogate 0 = 0 := by ext i; simp
  have hgrad0 : gradient quadTargetGoal (reluResSurrogate 0) = !₂[(2 : ℝ), 2] := by
    rw [hsurr0]; simpa using (hasGradientAt_quadTargetGoal 0).gradient
  let u : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 2]
  have hu_sq : ‖u‖ ^ 2 = 8 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
  have hu_pos : 0 < ‖u‖ := by nlinarith [norm_nonneg u, hu_sq]
  let d₁ : EuclideanSpace ℝ (Fin 2) := !₂[(7 : ℝ) / 10, 7 / 10]
  have hd₁_feas : d₁ ∈ feasibleAttackSet reluResSurrogate quadBoxConstraint
      (expConeLoss (1 / 2)) 0 1 u := by
    refine mem_feasibleAttackSet_iff.mpr ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖d₁‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [d₁]; norm_num
      nlinarith [norm_nonneg d₁]
    · rw [add_diffNN_eq, zero_add, ← mem_feasibleSet_iff, feasibleSet_reluResSurrogate_eq]
      intro i; fin_cases i <;> exact ⟨by simp [d₁]; norm_num, by simp [d₁]; norm_num⟩
  have hloss_le : expConeLoss (1 / 2) (diffNN reluResSurrogate 0 d) (normalizedDir u) ≤
      expConeLoss (1 / 2) (diffNN reluResSurrogate 0 d₁) (normalizedDir u) := by
    have hmin := hd_opt.2 (by rwa [hgrad0])
    simpa [hgrad0] using hmin
  have hy_eq : diffNN reluResSurrogate 0 d = reluResSurrogate d := by
    rw [diffNN_def, zero_add, hsurr0, sub_zero]
  have hy₁_eq : diffNN reluResSurrogate 0 d₁ = (7 / 10 : ℝ) • u := by
    ext i; fin_cases i <;> simp [diffNN_def, d₁, u, max_eq_left (by norm_num : (0 : ℝ) ≤
      7 / 10)] <;>
      ring
  rw [hy_eq, hy₁_eq, expConeLoss_def, expConeLoss_def, Real.exp_le_exp,
    normalizedDir_of_ne_zero (norm_pos_iff.mp hu_pos)] at hloss_le
  set y : EuclideanSpace ℝ (Fin 2) := reluResSurrogate d
  have hinner_d₁ : ⟪(7 / 10 : ℝ) • u, ‖u‖⁻¹ • u⟫_ℝ = (7 / 10 : ℝ) * ‖u‖ := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne']
  have hnorm_d₁ : ‖(7 / 10 : ℝ) • u‖ = (7 / 10 : ℝ) * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hcone : (7 / 20 : ℝ) * ‖u‖ ≤ ⟪y, ‖u‖⁻¹ • u⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ := by
    linarith [hloss_le, hinner_d₁, hnorm_d₁]
  have hd_norm : ‖d‖ ≤ 1 := by
    have hb := (mem_feasibleAttackSet_iff.mp hd_opt.1).1
    simpa [Metric.mem_closedBall, dist_zero_right] using hb
  have hy_norm : ‖y‖ ≤ 2 := by
    have hsq : ‖y‖ ^ 2 ≤ 4 * ‖d‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have hcomp : ∀ i : Fin 2, (y i) ^ 2 ≤ 4 * (d i) ^ 2 := fun i ↦ by
        change (max (d i) 0 + d i) ^ 2 ≤ 4 * (d i) ^ 2
        rcases le_or_gt 0 (d i) with h0 | h0
        · rw [max_eq_left h0]; nlinarith
        · rw [max_eq_right h0.le]; nlinarith
      linarith [hcomp 0, hcomp 1]
    nlinarith [norm_nonneg y, norm_nonneg d, hd_norm]
  have hy_sum : y 0 + y 1 = (1 / 2 : ℝ) * ‖u‖ * ⟪y, ‖u‖⁻¹ • u⟫_ℝ := by
    rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    field_simp [hu_pos.ne']
  have hgoal_y : quadTargetGoal y = -‖y‖ ^ 2 + 2 * (y 0 + y 1) - 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, quadTargetGoal_apply]; ring
  have hu_lb : (14 / 5 : ℝ) < ‖u‖ := by nlinarith [hu_sq, hu_pos]
  have hgoal_ge : (-1 : ℝ) ≤ quadTargetGoal y := by
    have h1 : (7 / 20 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ * ‖y‖ ≤ ‖u‖ * ⟪y, ‖u‖⁻¹ • u⟫_ℝ := by
      nlinarith [hcone, hu_pos]
    have h2 : -‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ * ‖y‖ ≥ (-4 : ℝ) + ‖u‖ := by
      nlinarith [norm_nonneg y, hy_norm, hu_lb]
    nlinarith [hgoal_y, hy_sum, h1, h2, hu_sq, hu_lb]
  have hgoal0 : quadTargetGoal (reluResSurrogate 0) = -2 := by
    rw [hsurr0, quadTargetGoal_apply]; simp; norm_num
  have h_lhs : (-2 : ℝ) + (1 / 4 : ℝ) * |(-2 : ℝ)| + 1 / 2 = -1 := by norm_num
  rw [zero_add, hgoal0, h_lhs]
  exact hgoal_ge

/-- Joint intended-domain non-vacuity of the hybrid directional-attack and CDSM framework on a
nonsmooth 2D residual ReLU neural network surrogate:
1. `reluResSurrogate` is NOT differentiable at the initial point `x₀ = 0`;
2. `(reluResSurrogate, quadTargetGoal, quadBoxConstraint)` satisfies `IsRegularCompositeProblem`;
3. `reluOptSuccAttack` satisfies `IsSuccessfulAttackOperator` and produces nonempty successful
   attacks at the nonsmooth kink `x₀ = 0` for every radius `r ∈ (0, 2]`;
4. infinite runs of both CDSM (`IsCDSMRun`) and the hybrid algorithm (`IsHybridRun`) exist from
   `x₀ = 0` with `canonicalCoveringOperator`, empty `search`, and `orthoMadsPoll`, and all of their
   cluster points are local solutions;
5. an infinite sufficient-increase hybrid run (`IsSufficientIncreaseHybridSequence` with
   `τInc = 1 / 4`, `ε = 1 / 2`) exists from `x₀ = 0` on which the CDSM-skip triggers at `k = 0`,
   the skip set is finite, and all cluster points of `xSharp` are local solutions. -/
theorem joint_nonvacuity_relu_surrogate :
    let vUnit : Set (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let emptySearch : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) →
      Set (EuclideanSpace ℝ (Fin 2)) := fun _ _ ↦ ∅
    ¬ DifferentiableAt ℝ reluResSurrogate 0 ∧
      IsRegularCompositeProblem reluResSurrogate quadTargetGoal quadBoxConstraint ∧
      IsSuccessfulAttackOperator reluResSurrogate quadTargetGoal quadBoxConstraint
        (expConeLoss (1 / 2)) reluOptSuccAttack ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) 2, (reluOptSuccAttack 0 r).Nonempty) ∧
      (∃ x r H, x 0 = 0 ∧ r 0 = 1 ∧
        IsCDSMRun reluResSurrogate quadTargetGoal quadBoxConstraint
          canonicalCoveringOperator emptySearch (orthoMadsPoll vUnit) 2 x r H ∧
        (∃ xStar, MapClusterPt xStar Filter.atTop x) ∧
        ∀ xStar, MapClusterPt xStar Filter.atTop x →
          IsLocalSolution reluResSurrogate quadTargetGoal quadBoxConstraint xStar) ∧
      (∃ x xSharp rAtck rCdsm H HSharp, x 0 = 0 ∧ rAtck 0 = 1 ∧ rCdsm 0 = 1 ∧
        IsHybridRun reluResSurrogate quadTargetGoal quadBoxConstraint (expConeLoss (1 / 2))
          reluOptSuccAttack canonicalCoveringOperator emptySearch (orthoMadsPoll vUnit)
          2 2 x xSharp rAtck rCdsm H HSharp ∧
        (∃ xStar, MapClusterPt xStar Filter.atTop xSharp) ∧
        ∀ xStar, MapClusterPt xStar Filter.atTop xSharp →
          IsLocalSolution reluResSurrogate quadTargetGoal quadBoxConstraint xStar) ∧
      (∃ x xSharp rAtck rCdsm H HSharp, x 0 = 0 ∧ rAtck 0 = 1 ∧ rCdsm 0 = 1 ∧
        IsSufficientIncreaseHybridSequence reluResSurrogate quadTargetGoal quadBoxConstraint
          reluOptSuccAttack canonicalCoveringOperator emptySearch (orthoMadsPoll vUnit)
          (1 / 4) (1 / 2) 2 2 x xSharp rAtck rCdsm H HSharp ∧
        quadTargetGoal (reluResSurrogate (x 0)) +
            (1 / 4 : ℝ) * |quadTargetGoal (reluResSurrogate (x 0))| + 1 / 2 ≤
          quadTargetGoal (reluResSurrogate (xSharp 0)) ∧
        {k : ℕ | quadTargetGoal (reluResSurrogate (x k)) +
            (1 / 4 : ℝ) * |quadTargetGoal (reluResSurrogate (x k))| + 1 / 2 ≤
          quadTargetGoal (reluResSurrogate (xSharp k))}.Finite ∧
        (∃ xStar, MapClusterPt xStar Filter.atTop xSharp) ∧
        ∀ xStar, MapClusterPt xStar Filter.atTop xSharp →
          IsLocalSolution reluResSurrogate quadTargetGoal quadBoxConstraint xStar) := by
  intro vUnit emptySearch
  obtain ⟨h0_feas, hprob⟩ := isRegularCompositeProblem_reluResSurrogate
  obtain ⟨hcomp_opt, hsucc_opt⟩ := isCompact_and_isSuccessfulAttackOperator_optimalSuccessful
    hprob (isWellSuitedLoss_expConeLoss (by norm_num : (0 : ℝ) < 1 / 2))
    (continuous_expConeLoss_left (1 / 2))
  have hpoll : IsPollOperator (orthoMadsPoll vUnit) :=
    isPollOperator_orthoMadsPoll fun _ ↦ EuclideanSpace.orthonormal_single.norm_eq_one 0
  have hatck_comp : ∀ x r, IsCompact (((fun d ↦ x + d) '' reluOptSuccAttack x r) ∩
      feasibleSet reluResSurrogate quadBoxConstraint) :=
    fun x r ↦ ((hcomp_opt x r).image (continuous_const.add continuous_id)).inter_right
      hprob.isClosed_feasibleSet
  have hpoll_comp : ∀ x r H, IsCompact (orthoMadsPoll vUnit x r H ∩
      feasibleSet reluResSurrogate quadBoxConstraint) :=
    fun x r H ↦ ((orthoMadsPoll_finite vUnit x r H).inter_of_left _).isCompact
  obtain ⟨xC, rC, HC, hxC0, hrC0, hrunC⟩ := exists_isCDSMRun_of_finite_poll
    hprob isCoveringOperator_canonicalCoveringOperator isSearchOperator_empty hpoll
    (orthoMadsPoll_finite vUnit) one_lt_two h0_feas zero_lt_one
  have hconvC := convergence_cdsm hprob hrunC
  obtain ⟨xH, xSH, rAH, rCH, HH, HSH, hxH0, hrA0, hrCH0, hrunH⟩ := exists_isHybridRun
    hprob hsucc_opt.isAttackOperator isCoveringOperator_canonicalCoveringOperator
    isSearchOperator_empty hpoll hatck_comp hpoll_comp
    one_lt_two one_lt_two h0_feas zero_lt_one zero_lt_one
  have hconvH := convergence_hybrid hprob hrunH
  obtain ⟨xS, xSS, rAS, rCS, HS, HSS, hxS0, hrAS0, hrCS0, hseqS⟩ :=
    exists_isSufficientIncreaseHybridSequence hprob isCoveringOperator_canonicalCoveringOperator
      isSearchOperator_empty hatck_comp hpoll_comp (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 2) one_lt_two one_lt_two h0_feas zero_lt_one zero_lt_one
  have hfinS := finite_sufficientIncreaseSkips hprob hseqS
  have hconvS := convergence_hybrid_sufficient_increase hprob
    isCoveringOperator_canonicalCoveringOperator hseqS
  have hne0 := nonempty_reluOptSuccAttack_zero hsucc_opt
  have hskip0 : quadTargetGoal (reluResSurrogate (xS 0)) +
      (1 / 4 : ℝ) * |quadTargetGoal (reluResSurrogate (xS 0))| + 1 / 2 ≤
      quadTargetGoal (reluResSurrogate (xSS 0)) := by
    obtain ⟨d, hd⟩ := hne0 1 ⟨zero_lt_one, by norm_num⟩
    have hd_feas : 0 + d ∈ feasibleSet reluResSurrogate quadBoxConstraint := by
      have hf := (mem_feasibleAttackSet_iff.mp
        (mem_optimalAttackSet_iff.mp (mem_optimalSuccessfulAttackOperator_iff.mp hd).1).1).2
      rwa [add_diffNN_eq, ← mem_feasibleSet_iff] at hf
    have hd_mem_HSS : 0 + d ∈ HSS 0 := by
      have hatck0 := hseqS.2.2.2.2.2.2.2.2.1 0
      rw [hxS0, hrAS0] at hatck0
      rcases isAttackIteration_iff.mp hatck0 with ⟨_, _, ⟨_, _, _, hH⟩ | ⟨_, _, _, hH⟩⟩ <;>
        exact hH ▸ Or.inr ⟨d, hd, rfl⟩
    have hle_max : quadTargetGoal (reluResSurrogate (0 + d)) ≤
        quadTargetGoal (reluResSurrogate (xSS 0)) :=
      (hseqS.isMaxOn_H_and_HSharp 0).2.2 ⟨hd_mem_HSS, hd_feas⟩
    rw [hxS0]
    exact (reluOptSuccAttack_zero_one_skip hd).trans hle_max
  exact ⟨not_differentiableAt_reluResSurrogate_zero, hprob, hsucc_opt, hne0,
    ⟨xC, rC, HC, hxC0, hrC0, hrunC, hconvC.1, hconvC.2⟩,
    ⟨xH, xSH, rAH, rCH, HH, HSH, hxH0, hrA0, hrCH0, hrunH, hconvH.1, hconvH.2⟩,
    ⟨xS, xSS, rAS, rCS, HS, HSS, hxS0, hrAS0, hrCS0, hseqS, hskip0, hfinS, hconvS.1, hconvS.2⟩⟩

end NonVacuity

end Papers.arxiv_2510_01461
