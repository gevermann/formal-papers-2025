module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2502_16830.RidgeBasis
public import PaperLib.Optimization.FirstOrder.ConvexDifferenceAlgebra
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Difference-of-Convex (DC) Optimization Programs and Concrete Network Witness

Difference-of-convex (DC) nonlinear program formulations for the approximate master program, its
capacity-norm-constrained tightening and optimal-value upper bound, continuous row-generation
subproblem relaxations, unconstrained, norm-constrained, and monotonicity-adjusted flow-imbalance
basis-generation programs, monotonicity constraint-generation relaxations, and joint non-vacuity
witnesses on the 2-leg 6-product connecting-flight network from Sections 5.1, 6.2, and Appendix A.1
of `arXiv:2502.16830v1` (Daniel Adelman, Christiane Barz, and Alba V. Olivares-Nadal, *Dynamic
Basis Function Generation for Network Revenue Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».apNonlinearProgram`, `isFeasible_apNonlinearProgram_iff`,
  `isDCProgram_apNonlinearProgram`
- `Papers.«arxiv-2502.16830».normConstrainedAPProgram`, `isFeasible_normConstrainedAPProgram_iff`,
  `optValue_zero_cap_le_of_isFeasible_normConstrainedAPProgram`,
  `isDCProgram_normConstrainedAPProgram`
- `Papers.«arxiv-2502.16830».subproblemRelaxedProgram`, `feasibleSet_subproblemRelaxedProgram_eq`,
  `isDCProgram_subproblemRelaxedProgram`
- `Papers.«arxiv-2502.16830».flowImbalanceProgram`, `normConstrainedFlowImbalanceProgram`,
  `isFeasible_normConstrainedFlowImbalanceProgram_iff`, `isDCProgram_flowImbalanceProgram`,
  `isDCProgram_normConstrainedFlowImbalanceProgram`, `adjustedFlowImbalanceProgram`,
  `isDCProgram_adjustedFlowImbalanceProgram`
- `Papers.«arxiv-2502.16830».monotonicityRelaxedProgram`,
  `feasibleSet_monotonicityRelaxedProgram_eq`, `isDCProgram_monotonicityRelaxedProgram`
- `Papers.«arxiv-2502.16830».dcPrograms_of_convexOn`, `dcPrograms_of_concaveOn`,
  `dcPrograms_expRidgeBasis`, `twoLegFlightNetwork_nonvacuity_witness`,
  `twoLegFlightNetwork_normConstrained_witness`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Appendix A.1 (lines 1033–1055): `apNonlinearProgram`, `subproblemRelaxedProgram`,
  `flowImbalanceProgram`, `normConstrainedFlowImbalanceProgram`, `monotonicityRelaxedProgram`, and
  `isDCProgram_*` / `dcPrograms_*` theorems.
- Section 6.2 (line 804): `normConstrainedAPProgram`, `isFeasible_normConstrainedAPProgram_iff`,
  `optValue_zero_cap_le_of_isFeasible_normConstrainedAPProgram`,
  `isDCProgram_normConstrainedAPProgram`.
- Section 5.1 (line 716): `adjustedFlowImbalanceProgram`,
  `isDCProgram_adjustedFlowImbalanceProgram`.
- Section 6.2 (line 815) and Appendix C.1 (lines 1479–1500):
  `twoLegFlightNetwork_nonvacuity_witness`, `twoLegFlightNetwork_normConstrained_witness`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

/-! ### 1. Difference-of-Convex (DC) Master, Subproblem, and Flow-Imbalance Programs -/

section DCPrograms

variable {ιRes ιProd : Type*} {τ K : ℕ}

private lemma isDC_of_convOrConc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f ∨ ConcaveOn ℝ Set.univ f) :
    Optimization.IsDC f :=
  hf.elim Optimization.ConvexOn.isDC Optimization.ConcaveOn.isDC

private lemma isDC_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) {f : E → ℝ} (hf : Optimization.IsDC f) :
    Optimization.IsDC (fun x ↦ c * f x) := by
  have heq : (fun x ↦ c * f x) = c • f := rfl
  exact heq ▸ hf.smul c

private lemma isDC_mul_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : Optimization.IsDC f) (c : ℝ) :
    Optimization.IsDC (fun x ↦ f x * c) := by
  have heq : (fun x ↦ f x * c) = c • f := funext fun _ ↦ mul_comm _ _
  exact heq ▸ hf.smul c

private lemma isDC_proj {ι : Type*} (i : ι) : Optimization.IsDC (fun x : ι → ℝ ↦ x i) :=
  Optimization.isDC_linearMap (LinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i)

private lemma isDC_approxValue_param [Finite ιRes] (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (K : ℕ) (t : Fin τ) (y : ιRes → ℝ) :
    Optimization.IsDC
      (fun z : (Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ) ↦
        approxValue ψ φ z.1 z.2.1 z.2.2 t y) := by
  cases nonempty_fintype ιRes
  let pXi : ((Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (ι := Fin τ) (φ := fun _ ↦ ℝ) t).comp (LinearMap.fst ℝ _ _)
  let pV : Fin K → ((Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)) →ₗ[ℝ] ℝ :=
    fun k ↦ ((LinearMap.proj (R := ℝ) (ι := Fin K) (φ := fun _ ↦ ℝ) k).comp
      (LinearMap.proj (R := ℝ) (ι := Fin τ) (φ := fun _ ↦ Fin K → ℝ) t)).comp
      ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  let pBeta : Fin K → ((Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)) →ₗ[ℝ]
      (ιRes → ℝ) :=
    fun k ↦ (LinearMap.proj (R := ℝ) (ι := Fin K) (φ := fun _ ↦ ιRes → ℝ) k).comp
      ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  have hmain : Optimization.IsDC
      (fun z ↦ ψ t y + pXi z - ∑ k : Fin K, pV k z * φ y (pBeta k z)) := by
    refine ((Optimization.isDC_const (ψ t y)).add (Optimization.isDC_linearMap pXi)).sub
      (Optimization.isDC_sum Finset.univ fun k _ ↦ ?_)
    exact (Optimization.isDC_linearMap (pV k)).fun_mul
      ((isDC_of_convOrConc (hφ y)).comp_linearMap (pBeta k))
  simpa only [approxValue_apply, pXi, pV, pBeta, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.proj_apply] using hmain

/-- Nonlinear approximate program minimizing `apObj N ψ φ ξ V β` over `(ξ, V, β)` subject to
`0 ≤ apSlack N ψ φ ξ V β t x u` for all `(x, u) ∈ N.feasiblePairs t`. -/
def apNonlinearProgram [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (K : ℕ) :
    Optimization.NonlinearProgram
      ((Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ))
      Empty
      (Σ t : Fin τ, {p // p ∈ N.feasiblePairs t}) where
  obj z := apObj N ψ φ z.1 z.2.1 z.2.2
  eqCon := Empty.elim
  ineqCon q z := apSlack N ψ φ z.1 z.2.1 z.2.2 q.1 q.2.1.1 q.2.1.2

/-- Feasibility for `apNonlinearProgram` is equivalent to `IsAPFeasible`. -/
theorem isFeasible_apNonlinearProgram_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (K : ℕ)
    (z : (Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)) :
    (apNonlinearProgram N ψ φ K).IsFeasible z ↔ IsAPFeasible N ψ φ z.1 z.2.1 z.2.2 := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isAPFeasible_iff]
  exact ⟨fun ⟨_, h⟩ t p hp ↦ h ⟨t, ⟨p, hp⟩⟩, fun h ↦ ⟨fun e ↦ e.elim, fun ⟨t, ⟨p, hp⟩⟩ ↦ h t p hp⟩⟩

/-- When `β ↦ φ x β` is globally convex or concave for every `x`, `apNonlinearProgram` is a DC
nonlinear program in `(ξ, V, β)`. -/
theorem isDCProgram_apNonlinearProgram [Fintype ιRes] [Fintype ιProd] [NeZero τ]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (K : ℕ) : (apNonlinearProgram N ψ φ K).IsDCProgram := by
  rw [Optimization.NonlinearProgram.isDCProgram_iff]
  refine ⟨?_, fun e ↦ e.elim, fun ⟨t, ⟨⟨x, u⟩, _⟩⟩ ↦ ?_⟩
  · simpa only [apNonlinearProgram, apObj_def, discreteApproxValue_def] using
      isDC_approxValue_param ψ hφ K 0 (realVec N.cap)
  · simp only [apNonlinearProgram, apSlack_def, discreteApproxValue_def]
    refine (isDC_approxValue_param ψ hφ K t (realVec x)).sub ?_
    by_cases hlt : t.val + 1 < τ
    · simp only [NRMNetwork.bellmanRHS_of_lt _ _ hlt, discreteApproxValue_def]
      refine (Optimization.isDC_sum Finset.univ fun j _ ↦ ?_).add ?_
      · exact isDC_const_mul (N.arrivalProb t j)
          ((Optimization.isDC_const (N.fare j * (u j : ℝ))).add
            (isDC_approxValue_param ψ hφ K ⟨t.val + 1, hlt⟩ (realVec (N.postSaleState x j u))))
      · exact isDC_const_mul (N.noArrivalProb t)
          (isDC_approxValue_param ψ hφ K ⟨t.val + 1, hlt⟩ (realVec x))
    · simp only [NRMNetwork.bellmanRHS_of_not_lt _ _ hlt]
      exact Optimization.isDC_const _

/-- Norm-constrained nonlinear approximate program minimizing `apObj N ψ φ ξ V β` over `(ξ, V, β)`
subject to `capWeightedNorm N.cap (β k) = 1` for every `k : Fin K` and
`0 ≤ apSlack N ψ φ ξ V β t x u` for all `(x, u) ∈ N.feasiblePairs t`. -/
def normConstrainedAPProgram [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (K : ℕ) :
    Optimization.NonlinearProgram
      ((Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ))
      (Fin K)
      (Σ t : Fin τ, {p // p ∈ N.feasiblePairs t}) where
  obj z := apObj N ψ φ z.1 z.2.1 z.2.2
  eqCon k z := capWeightedNorm N.cap (z.2.2 k) - 1
  ineqCon q z := apSlack N ψ φ z.1 z.2.1 z.2.2 q.1 q.2.1.1 q.2.1.2

@[simp, grind =]
lemma normConstrainedAPProgram_obj [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (K : ℕ)
    (z : (Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)) :
    (normConstrainedAPProgram N ψ φ K).obj z = apObj N ψ φ z.1 z.2.1 z.2.2 := by rfl

/-- Feasibility for `normConstrainedAPProgram` holds if and only if every direction `z.2.2 k` has
unit capacity-weighted norm and `(z.1, z.2.1, z.2.2)` satisfies `IsAPFeasible`. -/
theorem isFeasible_normConstrainedAPProgram_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (K : ℕ)
    (z : (Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)) :
    (normConstrainedAPProgram N ψ φ K).IsFeasible z ↔
      (∀ k : Fin K, capWeightedNorm N.cap (z.2.2 k) = 1) ∧
        IsAPFeasible N ψ φ z.1 z.2.1 z.2.2 := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isAPFeasible_iff]
  simp only [normConstrainedAPProgram, sub_eq_zero]
  exact ⟨fun ⟨heq, h⟩ ↦ ⟨heq, fun t p hp ↦ h ⟨t, ⟨p, hp⟩⟩⟩,
    fun ⟨heq, h⟩ ↦ ⟨heq, fun ⟨t, ⟨p, hp⟩⟩ ↦ h t p hp⟩⟩

private lemma optValue_le_of_isLPFeasible [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} (hp : N.IsValidArrivalProb)
    {v : Fin τ → (ιRes → ℕ) → ℝ} (hv : N.IsLPFeasible v) :
    ∀ (r : ℕ) (t : Fin τ), τ - t.val = r → ∀ x ∈ N.stateSpace t, N.optValue t x ≤ v t x := by
  have hprob := N.isValidArrivalProb_iff.mp hp
  intro r; induction r with
  | zero => intro t htr; have ht := t.isLt; omega
  | succ m ih =>
    intro t htr x hx
    rw [N.optValue_eq_sup', Finset.sup'_le_iff]
    intro u hu
    have hpair : (x, u) ∈ N.feasiblePairs t :=
      N.mem_feasiblePairs_iff.mpr ⟨hx, N.mem_feasibleActions_iff.mp hu⟩
    refine le_trans ?_ (N.isLPFeasible_iff.mp hv t (x, u) hpair)
    by_cases hlt : t.val + 1 < τ
    · rw [N.bellmanRHS_of_lt _ hlt, N.bellmanRHS_of_lt _ hlt]
      let tNext : Fin τ := ⟨t.val + 1, hlt⟩
      have hrem : τ - tNext.val = m := by dsimp [tNext]; omega
      have hgrid : x ∈ N.stateGrid := N.stateSpace_subset_stateGrid t hx
      have hsNext : N.stateSpace tNext = N.stateGrid := N.stateSpace_of_pos (Nat.succ_pos t.val)
      refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
      · have hpost : N.postSaleState x j u ∈ N.stateSpace tNext :=
          hsNext ▸ N.postSaleState_mem_stateGrid hgrid j u
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (ih tNext hrem _ hpost)) (hprob.1 t j)
      · exact mul_le_mul_of_nonneg_left
          (ih tNext hrem x (hsNext ▸ hgrid)) (N.noArrivalProb_nonneg hp t)
    · rw [N.bellmanRHS_of_not_lt _ hlt, N.bellmanRHS_of_not_lt _ hlt]

/-- Under valid arrival probabilities, the objective value of any feasible point `z` of
`normConstrainedAPProgram N ψ φ K` upper-bounds the exact initial optimal value
`N.optValue 0 N.cap`. -/
theorem optValue_zero_cap_le_of_isFeasible_normConstrainedAPProgram
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} (hp : N.IsValidArrivalProb)
    {ψ : Fin τ → (ιRes → ℝ) → ℝ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {K : ℕ}
    {z : (Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)}
    (hz : (normConstrainedAPProgram N ψ φ K).IsFeasible z) :
    N.optValue 0 N.cap ≤ (normConstrainedAPProgram N ψ φ K).obj z := by
  rw [normConstrainedAPProgram_obj, apObj_def]
  have hap : IsAPFeasible N ψ φ z.1 z.2.1 z.2.2 :=
    ((isFeasible_normConstrainedAPProgram_iff N ψ φ K z).mp hz).2
  have hlp : N.IsLPFeasible (discreteApproxValue ψ φ z.1 z.2.1 z.2.2) :=
    (isAPFeasible_iff_isLPFeasible N ψ φ z.1 z.2.1 z.2.2).mp hap
  exact optValue_le_of_isLPFeasible hp hlp (τ - (0 : Fin τ).val) 0 rfl N.cap
    (N.cap_mem_stateSpace 0)

/-- When `β ↦ φ x β` is globally convex or concave for every `x`, `normConstrainedAPProgram` is a
DC nonlinear program in `(ξ, V, β)`. -/
theorem isDCProgram_normConstrainedAPProgram [Fintype ιRes] [Fintype ιProd] [NeZero τ]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (K : ℕ) : (normConstrainedAPProgram N ψ φ K).IsDCProgram := by
  have hap := (Optimization.NonlinearProgram.isDCProgram_iff.mp
    (isDCProgram_apNonlinearProgram N ψ hφ K))
  rw [Optimization.NonlinearProgram.isDCProgram_iff]
  refine ⟨hap.1, fun k ↦ ?_, hap.2.2⟩
  let pCoord (i : ιRes) :
      ((Fin τ → ℝ) × (Fin τ → Fin K → ℝ) × (Fin K → ιRes → ℝ)) →ₗ[ℝ] ℝ :=
    ((LinearMap.proj (R := ℝ) (ι := ιRes) (φ := fun _ ↦ ℝ) i).comp
      (LinearMap.proj (R := ℝ) (ι := Fin K) (φ := fun _ ↦ ιRes → ℝ) k)).comp
      ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  simp only [normConstrainedAPProgram, capWeightedNorm_def]
  refine (Optimization.isDC_sum Finset.univ fun i _ ↦ ?_).sub (Optimization.isDC_const 1)
  simpa only [pCoord, Pi.abs_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.proj_apply] using
    isDC_const_mul (N.cap i : ℝ) (Optimization.isDC_linearMap (pCoord i)).abs

/-- Continuous relaxation of the period-`t` row-generation subproblem over `(x, u) ∈ ℝ^I × ℝ^J`
minimizing `relaxedAPSlack N ψ φ ξ V β t x u` over `N.relaxedFeasiblePairs t`. -/
def subproblemRelaxedProgram [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ)
    (β : Fin K → ιRes → ℝ) (t : Fin τ) :
    Optimization.NonlinearProgram ((ιRes → ℝ) × (ιProd → ℝ)) {_i : ιRes // t.val = 0}
      ((ιRes ⊕ ιRes) ⊕ (ιProd ⊕ ιProd) ⊕ (ιRes × ιProd)) where
  obj p := relaxedAPSlack N ψ φ ξ V β t p.1 p.2
  eqCon i p := p.1 i.1 - (N.cap i.1 : ℝ)
  ineqCon
    | .inl (.inl i) => fun p ↦ p.1 i
    | .inl (.inr i) => fun p ↦ (N.cap i : ℝ) - p.1 i
    | .inr (.inl (.inl j)) => fun p ↦ p.2 j
    | .inr (.inl (.inr j)) => fun p ↦ 1 - p.2 j
    | .inr (.inr (i, j)) => fun p ↦ p.1 i - p.2 j * (N.consumption i j : ℝ)

/-- The feasible set of `subproblemRelaxedProgram` equals `N.relaxedFeasiblePairs t`. -/
theorem feasibleSet_subproblemRelaxedProgram_eq [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ)
    (β : Fin K → ιRes → ℝ) (t : Fin τ) :
    (subproblemRelaxedProgram N ψ φ ξ V β t).feasibleSet = N.relaxedFeasiblePairs t := by
  ext ⟨x, u⟩
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff, NRMNetwork.relaxedFeasiblePairs_def]
  simp only [subproblemRelaxedProgram, Set.mem_ofPred_eq, sub_eq_zero,
    NRMNetwork.mem_convStateGrid_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨?_,
      fun j ↦ ⟨hineq (.inr (.inl (.inl j))), sub_nonneg.mp (hineq (.inr (.inl (.inr j))))⟩,
      fun i j ↦ sub_nonneg.mp (hineq (.inr (.inr (i, j))))⟩
    split_ifs with ht
    · exact fun i ↦ heq ⟨i, ht⟩
    · exact fun i ↦ ⟨hineq (.inl (.inl i)), sub_nonneg.mp (hineq (.inl (.inr i)))⟩
  · rintro ⟨hx, hu, hcap⟩
    have hxconv : ∀ i, 0 ≤ x i ∧ x i ≤ (N.cap i : ℝ) := by
      split_ifs at hx with ht
      · exact fun i ↦ ⟨(hx i).symm ▸ Nat.cast_nonneg _, (hx i).symm ▸ le_rfl⟩
      · exact hx
    refine ⟨fun ⟨i, ht⟩ ↦ by simp only [ht, ↓reduceIte] at hx; exact hx i, fun c ↦ ?_⟩
    rcases c with (i | i) | ((j | j) | ⟨i, j⟩)
    · exact (hxconv i).1
    · exact sub_nonneg.mpr (hxconv i).2
    · exact (hu j).1
    · exact sub_nonneg.mpr (hu j).2
    · exact sub_nonneg.mpr (hcap i j)

private lemma isDC_approxValue_linearMap {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} (hψ : ∀ s, ConcaveOn ℝ Set.univ (ψ s))
    (hφ : ∀ b, ConvexOn ℝ Set.univ (fun x ↦ φ x b) ∨ ConcaveOn ℝ Set.univ (fun x ↦ φ x b))
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (s : Fin τ)
    (L : ((ιRes → ℝ) × (ιProd → ℝ)) →ₗ[ℝ] (ιRes → ℝ)) :
    Optimization.IsDC (fun p ↦ approxValue ψ φ ξ V β s (L p)) := by
  have hmain : Optimization.IsDC
      (fun p ↦ ψ s (L p) + ξ s - ∑ k : Fin K, V s k * φ (L p) (β k)) := by
    refine (((Optimization.ConcaveOn.isDC (hψ s)).comp_linearMap L).add
      (Optimization.isDC_const (ξ s))).sub (Optimization.isDC_sum Finset.univ fun k _ ↦ ?_)
    exact isDC_const_mul (V s k) ((isDC_of_convOrConc (hφ (β k))).comp_linearMap L)
  simpa only [approxValue_apply] using hmain

/-- When `ψ s` is globally concave for every `s` and `x ↦ φ x b` is globally convex or concave
for every `b`, `subproblemRelaxedProgram` is a DC program in `(x, u)` for every `t`. -/
theorem isDCProgram_subproblemRelaxedProgram [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ)
    (β : Fin K → ιRes → ℝ) (t : Fin τ) (hψ : ∀ s, ConcaveOn ℝ Set.univ (ψ s))
    (hφ : ∀ b, ConvexOn ℝ Set.univ (fun x ↦ φ x b) ∨ ConcaveOn ℝ Set.univ (fun x ↦ φ x b)) :
    (subproblemRelaxedProgram N ψ φ ξ V β t).IsDCProgram := by
  rw [Optimization.NonlinearProgram.isDCProgram_iff]
  let pFst : ((ιRes → ℝ) × (ιProd → ℝ)) →ₗ[ℝ] (ιRes → ℝ) := LinearMap.fst ℝ _ _
  let pFstC (i : ιRes) : ((ιRes → ℝ) × (ιProd → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (ι := ιRes) (φ := fun _ ↦ ℝ) i).comp (LinearMap.fst ℝ _ _)
  let pSndC (j : ιProd) : ((ιRes → ℝ) × (ιProd → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (ι := ιProd) (φ := fun _ ↦ ℝ) j).comp (LinearMap.snd ℝ _ _)
  refine ⟨?_, fun ⟨i, _⟩ ↦ (Optimization.isDC_linearMap (pFstC i)).sub
      (Optimization.isDC_const (N.cap i : ℝ)), fun c ↦ ?_⟩
  · let pPost (j : ιProd) : ((ιRes → ℝ) × (ιProd → ℝ)) →ₗ[ℝ] (ιRes → ℝ) :=
      { toFun := fun p ↦ p.1 - p.2 j • N.colVec j
        map_add' := fun p q ↦ by ext i; simp [sub_eq_add_neg]; ring
        map_smul' := fun r p ↦ by ext i; simp [sub_eq_add_neg]; ring }
    simp only [subproblemRelaxedProgram, relaxedAPSlack_def]
    by_cases hlt : t.val + 1 < τ
    · simp only [hlt, ↓reduceDIte]
      refine (isDC_approxValue_linearMap hψ hφ ξ V β t pFst).sub
        ((Optimization.isDC_sum Finset.univ fun j _ ↦ ?_).add ?_)
      · exact isDC_const_mul (N.arrivalProb t j)
          ((isDC_const_mul (N.fare j) (Optimization.isDC_linearMap (pSndC j))).add
            (isDC_approxValue_linearMap hψ hφ ξ V β ⟨t.val + 1, hlt⟩ (pPost j)))
      · exact isDC_const_mul (N.noArrivalProb t)
          (isDC_approxValue_linearMap hψ hφ ξ V β ⟨t.val + 1, hlt⟩ pFst)
    · simp only [hlt, ↓reduceDIte]
      refine (isDC_approxValue_linearMap hψ hφ ξ V β t pFst).sub
        (Optimization.isDC_sum Finset.univ fun j _ ↦ ?_)
      have hterm := isDC_const_mul (N.arrivalProb t j * N.fare j)
        (Optimization.isDC_linearMap (pSndC j))
      simpa only [pSndC, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply,
        mul_assoc] using hterm
  · rcases c with (i | i) | ((j | j) | ⟨i, j⟩)
    · exact Optimization.isDC_linearMap (pFstC i)
    · exact (Optimization.isDC_const (N.cap i : ℝ)).sub (Optimization.isDC_linearMap (pFstC i))
    · exact Optimization.isDC_linearMap (pSndC j)
    · exact (Optimization.isDC_const 1).sub (Optimization.isDC_linearMap (pSndC j))
    · exact (Optimization.isDC_linearMap (pFstC i)).sub
        (isDC_mul_const (Optimization.isDC_linearMap (pSndC j)) (N.consumption i j : ℝ))

/-- Unconstrained flow-imbalance maximization program over `β : ιRes → ℝ`, cast as minimization
of `-weightedFlowImbalanceObj N φ lam β`. -/
noncomputable def flowImbalanceProgram [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    Optimization.NonlinearProgram (ιRes → ℝ) Empty Empty where
  obj β := -weightedFlowImbalanceObj N φ lam β
  eqCon := Empty.elim
  ineqCon := Empty.elim

/-- Capacity-norm constrained flow-imbalance maximization program over `β : ιRes → ℝ` subject
to `capWeightedNorm N.cap β = 1`. -/
noncomputable def normConstrainedFlowImbalanceProgram [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    Optimization.NonlinearProgram (ιRes → ℝ) Unit Empty where
  obj β := -weightedFlowImbalanceObj N φ lam β
  eqCon _ β := capWeightedNorm N.cap β - 1
  ineqCon := Empty.elim

/-- Feasibility for `normConstrainedFlowImbalanceProgram` holds if and only if
`capWeightedNorm N.cap β = 1`. -/
theorem isFeasible_normConstrainedFlowImbalanceProgram_iff [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (β : ιRes → ℝ) :
    (normConstrainedFlowImbalanceProgram N φ lam).IsFeasible β ↔
      capWeightedNorm N.cap β = 1 := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  simp [normConstrainedFlowImbalanceProgram, sub_eq_zero]

private lemma isDC_restrictedFlowImbalance [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (t : Fin τ) :
    Optimization.IsDC (fun β ↦ restrictedFlowImbalance N B φ lam t β) := by
  simp only [restrictedFlowImbalance_def]
  by_cases ht : 0 < t.val
  · simp only [ht, ↓reduceDIte]
    refine (Optimization.isDC_sum _ fun p _ ↦
      isDC_mul_const (isDC_of_convOrConc (hφ (realVec p.1))) (lam t p)).sub
        (Optimization.isDC_sum _ fun p _ ↦ ?_)
    simp only [expectedNextBasis_def]
    refine isDC_mul_const ((Optimization.isDC_sum Finset.univ fun j _ ↦ ?_).add ?_) _
    · exact isDC_const_mul _ (isDC_of_convOrConc (hφ (realVec (N.postSaleState p.1 j p.2))))
    · exact isDC_const_mul _ (isDC_of_convOrConc (hφ (realVec p.1)))
  · simp only [ht, ↓reduceDIte]
    exact (Optimization.isDC_sum _ fun p _ ↦
      isDC_mul_const (isDC_of_convOrConc (hφ (realVec p.1))) (lam t p)).sub
        (isDC_of_convOrConc (hφ (realVec N.cap)))

private lemma isDC_weightedFlowImbalanceObj [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    Optimization.IsDC (fun β ↦ -weightedFlowImbalanceObj N φ lam β) := by
  have hobj : Optimization.IsDC (fun β ↦ weightedFlowImbalanceObj N φ lam β) := by
    simp only [weightedFlowImbalanceObj_def, flowImbalance_def]
    exact Optimization.isDC_sum Finset.univ fun t _ ↦
      isDC_const_mul _ (isDC_restrictedFlowImbalance N N.feasiblePairs hφ lam t).abs
  exact hobj.neg

/-- When `β ↦ φ x β` is globally convex or concave for every `x`, `flowImbalanceProgram` is a DC
program in `β`. -/
theorem isDCProgram_flowImbalanceProgram [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    (flowImbalanceProgram N φ lam).IsDCProgram := by
  rw [Optimization.NonlinearProgram.isDCProgram_iff]
  exact ⟨isDC_weightedFlowImbalanceObj N hφ lam, fun e ↦ e.elim, fun e ↦ e.elim⟩

/-- When `β ↦ φ x β` is globally convex or concave for every `x`,
`normConstrainedFlowImbalanceProgram` is a DC program in `β`. -/
theorem isDCProgram_normConstrainedFlowImbalanceProgram [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    (normConstrainedFlowImbalanceProgram N φ lam).IsDCProgram := by
  rw [Optimization.NonlinearProgram.isDCProgram_iff]
  refine ⟨isDC_weightedFlowImbalanceObj N hφ lam, fun _ ↦ ?_, fun e ↦ e.elim⟩
  simp only [normConstrainedFlowImbalanceProgram, capWeightedNorm_def]
  exact (Optimization.isDC_sum Finset.univ fun i _ ↦
    isDC_const_mul (N.cap i : ℝ) (isDC_proj i).abs).sub (Optimization.isDC_const 1)

/-- Monotonicity-adjusted flow-imbalance maximization program over `β : ιRes → ℝ`, cast as
minimization of `-weightedAdjustedFlowImbalanceObj N B Bmu φ lam mu β`. -/
noncomputable def adjustedFlowImbalanceProgram [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) :
    Optimization.NonlinearProgram (ιRes → ℝ) Empty Empty where
  obj β := -weightedAdjustedFlowImbalanceObj N B Bmu φ lam mu β
  eqCon := Empty.elim
  ineqCon := Empty.elim

/-- When `β ↦ φ x β` is globally convex or concave for every `x`,
`adjustedFlowImbalanceProgram` is a DC program in `β`. -/
theorem isDCProgram_adjustedFlowImbalanceProgram [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    (B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ)))
    (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β) ∨ ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (mu : Fin τ → ιRes × (ιRes → ℕ) → ℝ) :
    (adjustedFlowImbalanceProgram N B Bmu φ lam mu).IsDCProgram := by
  rw [Optimization.NonlinearProgram.isDCProgram_iff]
  refine ⟨?_, fun e ↦ e.elim, fun e ↦ e.elim⟩
  have hadj : ∀ t : Fin τ,
      Optimization.IsDC (fun β ↦ adjustedFlowImbalance N B Bmu φ lam mu t β) := by
    intro t
    simp only [adjustedFlowImbalance_def]
    refine (isDC_restrictedFlowImbalance N B hφ lam t).sub
      (Optimization.isDC_sum (Bmu t) fun q _ ↦ ?_)
    exact isDC_mul_const
      ((isDC_of_convOrConc (hφ (realVec q.2))).sub
        (isDC_of_convOrConc (hφ (realVec (unitStep q.1 q.2)))))
      (mu t q)
  have hobj : Optimization.IsDC (fun β ↦ weightedAdjustedFlowImbalanceObj N B Bmu φ lam mu β) := by
    simp only [weightedAdjustedFlowImbalanceObj_def]
    exact Optimization.isDC_sum Finset.univ fun t _ ↦ isDC_const_mul _ (hadj t).abs
  exact hobj.neg

/-- Continuous relaxation of the monotonicity constraint-generation subproblem over `x ∈ ℝ^I`
minimizing `monoSlack W φ V β t i x` over `{x ∈ N.convStateGrid | x i ≤ N.cap i - 1}`. -/
noncomputable def monotonicityRelaxedProgram (N : NRMNetwork ιRes ιProd τ)
    (W : Fin τ → ιRes → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) (i : ιRes) :
    Optimization.NonlinearProgram (ιRes → ℝ) Empty ((ιRes ⊕ ιRes) ⊕ Unit) where
  obj x := monoSlack W φ V β t i x
  eqCon := Empty.elim
  ineqCon
    | .inl (.inl s) => fun x ↦ x s
    | .inl (.inr s) => fun x ↦ (N.cap s : ℝ) - x s
    | .inr () => fun x ↦ (N.cap i : ℝ) - 1 - x i

/-- The feasible set of `monotonicityRelaxedProgram` is
`{x ∈ N.convStateGrid | x i ≤ (N.cap i : ℝ) - 1}`. -/
theorem feasibleSet_monotonicityRelaxedProgram_eq (N : NRMNetwork ιRes ιProd τ)
    (W : Fin τ → ιRes → ℝ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) (i : ιRes) :
    (monotonicityRelaxedProgram N W φ V β t i).feasibleSet =
      {x ∈ N.convStateGrid | x i ≤ (N.cap i : ℝ) - 1} := by
  ext x
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff]
  simp only [monotonicityRelaxedProgram, Set.mem_ofPred_eq, NRMNetwork.mem_convStateGrid_iff]
  constructor
  · rintro ⟨_, hineq⟩
    exact ⟨fun s ↦ ⟨hineq (.inl (.inl s)), sub_nonneg.mp (hineq (.inl (.inr s)))⟩,
      sub_nonneg.mp (hineq (.inr ()))⟩
  · rintro ⟨hconv, hle⟩
    refine ⟨fun e ↦ e.elim, fun c ↦ ?_⟩
    rcases c with (s | s) | ⟨⟩
    · exact (hconv s).1
    · exact sub_nonneg.mpr (hconv s).2
    · exact sub_nonneg.mpr hle

/-- When `x ↦ φ x b` is globally convex or concave for every `b`, `monotonicityRelaxedProgram` is
a DC program in `x`. -/
theorem isDCProgram_monotonicityRelaxedProgram (N : NRMNetwork ιRes ιProd τ)
    (W : Fin τ → ιRes → ℝ) {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    (hφ : ∀ b, ConvexOn ℝ Set.univ (fun x ↦ φ x b) ∨ ConcaveOn ℝ Set.univ (fun x ↦ φ x b))
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (t : Fin τ) (i : ιRes) :
    (monotonicityRelaxedProgram N W φ V β t i).IsDCProgram := by
  classical
  rw [Optimization.NonlinearProgram.isDCProgram_iff]
  refine ⟨?_, fun e ↦ e.elim, fun c ↦ ?_⟩
  · simp only [monotonicityRelaxedProgram, monoSlack_def]
    refine (Optimization.isDC_const (W t i)).add (Optimization.isDC_sum Finset.univ fun k _ ↦ ?_)
    have hbase := isDC_of_convOrConc (hφ (β k))
    have hshift : Optimization.IsDC (fun x ↦ φ (unitStepReal i x) (β k)) := by
      simpa only [unitStepReal_eq_add_single] using hbase.comp_add_right (Pi.single i (1 : ℝ))
    exact isDC_const_mul (V t k) (hbase.sub hshift)
  · rcases c with (s | s) | ⟨⟩
    · exact isDC_proj s
    · exact (Optimization.isDC_const (N.cap s : ℝ)).sub (isDC_proj s)
    · exact (Optimization.isDC_const ((N.cap i : ℝ) - 1)).sub (isDC_proj i)

/-- Joint DC structure theorem when `φ` is convex in `β` and `x` and `ψ s` is concave in `x`. -/
theorem dcPrograms_of_convexOn [Fintype ιRes] [Fintype ιProd] [NeZero τ]
    (N : NRMNetwork ιRes ιProd τ) {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} (K : ℕ)
    (hφ_param : ∀ x, ConvexOn ℝ Set.univ (fun β ↦ φ x β))
    (hφ_state : ∀ b, ConvexOn ℝ Set.univ (fun x ↦ φ x b))
    (hψ : ∀ s, ConcaveOn ℝ Set.univ (ψ s)) :
    (apNonlinearProgram N ψ φ K).IsDCProgram ∧
      (∀ t ξ V β, (subproblemRelaxedProgram (K := K) N ψ φ ξ V β t).IsDCProgram) ∧
      (∀ lam, (flowImbalanceProgram N φ lam).IsDCProgram) ∧
      (∀ lam, (normConstrainedFlowImbalanceProgram N φ lam).IsDCProgram) ∧
      (∀ W V β t i, (monotonicityRelaxedProgram (K := K) N W φ V β t i).IsDCProgram) :=
  ⟨isDCProgram_apNonlinearProgram N ψ (fun x ↦ Or.inl (hφ_param x)) K,
    fun t ξ V β ↦ isDCProgram_subproblemRelaxedProgram N ξ V β t hψ (fun b ↦ Or.inl (hφ_state b)),
    fun lam ↦ isDCProgram_flowImbalanceProgram N (fun x ↦ Or.inl (hφ_param x)) lam,
    fun lam ↦ isDCProgram_normConstrainedFlowImbalanceProgram N (fun x ↦ Or.inl (hφ_param x)) lam,
    fun W V β t i ↦
      isDCProgram_monotonicityRelaxedProgram N W (fun b ↦ Or.inl (hφ_state b)) V β t i⟩

/-- Joint DC structure theorem when `φ` is concave in `β` and `x` and `ψ s` is concave in `x`. -/
theorem dcPrograms_of_concaveOn [Fintype ιRes] [Fintype ιProd] [NeZero τ]
    (N : NRMNetwork ιRes ιProd τ) {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} (K : ℕ)
    (hφ_param : ∀ x, ConcaveOn ℝ Set.univ (fun β ↦ φ x β))
    (hφ_state : ∀ b, ConcaveOn ℝ Set.univ (fun x ↦ φ x b))
    (hψ : ∀ s, ConcaveOn ℝ Set.univ (ψ s)) :
    (apNonlinearProgram N ψ φ K).IsDCProgram ∧
      (∀ t ξ V β, (subproblemRelaxedProgram (K := K) N ψ φ ξ V β t).IsDCProgram) ∧
      (∀ lam, (flowImbalanceProgram N φ lam).IsDCProgram) ∧
      (∀ lam, (normConstrainedFlowImbalanceProgram N φ lam).IsDCProgram) ∧
      (∀ W V β t i, (monotonicityRelaxedProgram (K := K) N W φ V β t i).IsDCProgram) :=
  ⟨isDCProgram_apNonlinearProgram N ψ (fun x ↦ Or.inr (hφ_param x)) K,
    fun t ξ V β ↦ isDCProgram_subproblemRelaxedProgram N ξ V β t hψ (fun b ↦ Or.inr (hφ_state b)),
    fun lam ↦ isDCProgram_flowImbalanceProgram N (fun x ↦ Or.inr (hφ_param x)) lam,
    fun lam ↦ isDCProgram_normConstrainedFlowImbalanceProgram N (fun x ↦ Or.inr (hφ_param x)) lam,
    fun W V β t i ↦
      isDCProgram_monotonicityRelaxedProgram N W (fun b ↦ Or.inr (hφ_state b)) V β t i⟩

/-- Specialization of the DC structure theorem to exponential ridge basis functions. -/
theorem dcPrograms_expRidgeBasis [Fintype ιRes] [Fintype ιProd] [NeZero τ]
    (N : NRMNetwork ιRes ιProd τ) {ψ : Fin τ → (ιRes → ℝ) → ℝ} (K : ℕ)
    (hψ : ∀ s, ConcaveOn ℝ Set.univ (ψ s)) :
    (apNonlinearProgram N ψ expRidgeBasis K).IsDCProgram ∧
      (∀ t ξ V β, (subproblemRelaxedProgram (K := K) N ψ expRidgeBasis ξ V β t).IsDCProgram) ∧
      (∀ lam, (flowImbalanceProgram N expRidgeBasis lam).IsDCProgram) ∧
      (∀ lam, (normConstrainedFlowImbalanceProgram N expRidgeBasis lam).IsDCProgram) ∧
      (∀ W V β t i,
        (monotonicityRelaxedProgram (K := K) N W expRidgeBasis V β t i).IsDCProgram) :=
  dcPrograms_of_convexOn N K convexOn_expRidgeBasis_param convexOn_expRidgeBasis_state hψ

end DCPrograms

/-! ### 2. Concrete 2-Leg Connecting-Flight Network Non-Vacuity Witnesses -/

section NetworkWitnesses

/-- Non-vacuity witness instantiating exponential bounds and the core DC optimization programs
with joint feasible points on the concrete 2-leg 6-product network `twoLegFlightNetwork`. -/
theorem twoLegFlightNetwork_nonvacuity_witness :
    let β0 := defaultInitBeta twoLegFlightNetwork.cap
    let ψ0 : Fin 10 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    capWeightedNorm twoLegFlightNetwork.cap β0 = 1 ∧
      (∀ t x, x ∈ twoLegFlightNetwork.stateSpace t →
        expRidgeBasis (realVec x) β0 ∈ Set.Icc (1 / Real.exp 1) (Real.exp 1)) ∧
      ((apNonlinearProgram twoLegFlightNetwork ψ0 expRidgeBasis 1).IsDCProgram ∧
        (apNonlinearProgram twoLegFlightNetwork ψ0 expRidgeBasis 1).IsFeasible
          (fun t : Fin 10 ↦ ((10 - t.val : ℕ) : ℝ) * 210, 0, fun _ ↦ β0)) ∧
      (∀ t : Fin 10,
        (subproblemRelaxedProgram twoLegFlightNetwork ψ0 expRidgeBasis
          (fun _ ↦ 0) (0 : Fin 10 → Fin 1 → ℝ) (fun _ ↦ β0) t).IsDCProgram ∧
        (subproblemRelaxedProgram twoLegFlightNetwork ψ0 expRidgeBasis
          (fun _ ↦ 0) (0 : Fin 10 → Fin 1 → ℝ) (fun _ ↦ β0) t).IsFeasible
          (realVec twoLegFlightNetwork.cap, 0)) ∧
      ((normConstrainedFlowImbalanceProgram twoLegFlightNetwork expRidgeBasis
          (fun _ _ ↦ 0)).IsDCProgram ∧
        (normConstrainedFlowImbalanceProgram twoLegFlightNetwork expRidgeBasis
          (fun _ _ ↦ 0)).IsFeasible β0) ∧
      (∀ (t : Fin 10) (i : Fin 2),
        (monotonicityRelaxedProgram twoLegFlightNetwork (fun _ _ ↦ 0) expRidgeBasis
          (0 : Fin 10 → Fin 1 → ℝ) (fun _ ↦ β0) t i).IsDCProgram ∧
        (monotonicityRelaxedProgram twoLegFlightNetwork (fun _ _ ↦ 0) expRidgeBasis
          (0 : Fin 10 → Fin 1 → ℝ) (fun _ ↦ β0) t i).IsFeasible 0) := by
  intro β0 ψ0
  have hcap : ∀ i : Fin 2, 0 < twoLegFlightNetwork.cap i := fun i ↦ by simp
  have hnorm : capWeightedNorm twoLegFlightNetwork.cap β0 = 1 :=
    capWeightedNorm_defaultInitBeta hcap
  have hdc := dcPrograms_expRidgeBasis twoLegFlightNetwork 1
    (fun _ ↦ concaveOn_const (0 : ℝ) convex_univ)
  refine ⟨hnorm, fun t x hx ↦ expRidgeBasis_realVec_mem_Icc hx hnorm.le,
    ⟨hdc.1, ?_⟩, fun t ↦ ⟨hdc.2.1 t _ _ _, ?_⟩, ⟨hdc.2.2.2.1 _, ?_⟩,
    fun t i ↦ ⟨hdc.2.2.2.2 _ _ _ t i, ?_⟩⟩
  · rw [isFeasible_apNonlinearProgram_iff, isAPFeasible_iff]
    rintro t ⟨x, u⟩ hp
    have hu : NRMNetwork.IsBinaryAction u :=
      (twoLegFlightNetwork.isFeasibleAction_iff.mp
        (twoLegFlightNetwork.mem_feasiblePairs_iff.mp hp).2).1
    rw [apSlack_def, discreteApproxValue_def]
    have happrox (s : Fin 10) (y : Fin 2 → ℕ) :
        discreteApproxValue ψ0 expRidgeBasis (fun t : Fin 10 ↦ ((10 - t.val : ℕ) : ℝ) * 210)
          (0 : Fin 10 → Fin 1 → ℝ) (fun _ ↦ β0) s y = ((10 - s.val : ℕ) : ℝ) * 210 := by
      simp [discreteApproxValue_apply, ψ0]
    have hprob := twoLegFlightNetwork.isValidArrivalProb_iff.mp
      twoLegFlightNetwork_isValidArrivalProb
    have hsum_fare : ∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j *
        twoLegFlightNetwork.fare j * (u j : ℝ) ≤ 210 := by
      have hfare : ∀ j : Fin 6, twoLegFlightNetwork.fare j * (u j : ℝ) ≤ 210 := fun j ↦ by
        rcases NRMNetwork.isBinaryAction_iff.mp hu j with h0 | h1
        · simp [h0]
        · simpa [h1] using (twoLegFlightNetwork_fare_bounds j).2
      calc ∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j *
            twoLegFlightNetwork.fare j * (u j : ℝ)
          = ∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j *
              (twoLegFlightNetwork.fare j * (u j : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j * 210 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfare j) (hprob.1 t j)
        _ = (∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j) * 210 := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * 210 := mul_le_mul_of_nonneg_right (hprob.2 t) (by norm_num)
        _ = 210 := one_mul _
    by_cases hlt : t.val + 1 < 10
    · rw [NRMNetwork.bellmanRHS_of_lt _ _ hlt, ← discreteApproxValue_def, happrox t x]
      simp only [happrox ⟨t.val + 1, hlt⟩]
      have hno := twoLegFlightNetwork.noArrivalProb_nonneg twoLegFlightNetwork_isValidArrivalProb t
      have htot := twoLegFlightNetwork.sum_arrivalProb_add_noArrivalProb t
      have hsucc : ((10 - (t.val + 1) : ℕ) : ℝ) + 1 = ((10 - t.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (10 - (t.val + 1)) + 1 = 10 - t.val)
      have hsum_add : ∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j *
            (twoLegFlightNetwork.fare j * (u j : ℝ) + ((10 - (t.val + 1) : ℕ) : ℝ) * 210) =
          (∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j *
            twoLegFlightNetwork.fare j * (u j : ℝ)) +
            (∑ j : Fin 6, twoLegFlightNetwork.arrivalProb t j) *
              (((10 - (t.val + 1) : ℕ) : ℝ) * 210) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_assoc]
      nlinarith
    · rw [NRMNetwork.bellmanRHS_of_not_lt _ _ hlt, ← discreteApproxValue_def, happrox t x]
      have h1 : (1 : ℝ) ≤ ((10 - t.val : ℕ) : ℝ) := by
        have ht : t.val < 10 := t.isLt
        exact_mod_cast (by omega : 1 ≤ 10 - t.val)
      nlinarith
  · rw [← Optimization.NonlinearProgram.mem_feasibleSet_iff,
      feasibleSet_subproblemRelaxedProgram_eq, NRMNetwork.relaxedFeasiblePairs_def]
    refine ⟨?_, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ?_⟩
    · split_ifs
      · exact fun i ↦ realVec_apply twoLegFlightNetwork.cap i
      · exact twoLegFlightNetwork.realVec_mem_convStateGrid twoLegFlightNetwork.cap_mem_stateGrid
    · simp only [Pi.zero_apply, zero_mul, realVec_apply, Nat.cast_nonneg]
  · exact (isFeasible_normConstrainedFlowImbalanceProgram_iff _ _ _ _).mpr hnorm
  · rw [← Optimization.NonlinearProgram.mem_feasibleSet_iff,
      feasibleSet_monotonicityRelaxedProgram_eq, ← realVec_zero (ι := Fin 2)]
    refine ⟨twoLegFlightNetwork.realVec_mem_convStateGrid
      twoLegFlightNetwork.zero_mem_stateGrid, ?_⟩
    simp only [realVec_apply, Pi.zero_apply, Nat.cast_zero, twoLegFlightNetwork_cap]
    norm_num

/-- Non-vacuity witness for `normConstrainedAPProgram`, its optimal-value upper bound, and
`adjustedFlowImbalanceProgram` on `twoLegFlightNetwork`. -/
theorem twoLegFlightNetwork_normConstrained_witness :
    let β0 := defaultInitBeta twoLegFlightNetwork.cap
    let ψ0 : Fin 10 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let z0 : (Fin 10 → ℝ) × (Fin 10 → Fin 1 → ℝ) × (Fin 1 → Fin 2 → ℝ) :=
      (fun t : Fin 10 ↦ ((10 - t.val : ℕ) : ℝ) * 210, 0, fun _ ↦ β0)
    (normConstrainedAPProgram twoLegFlightNetwork ψ0 expRidgeBasis 1).IsDCProgram ∧
      (normConstrainedAPProgram twoLegFlightNetwork ψ0 expRidgeBasis 1).IsFeasible z0 ∧
      twoLegFlightNetwork.optValue 0 twoLegFlightNetwork.cap ≤ 2100 ∧
      (adjustedFlowImbalanceProgram twoLegFlightNetwork
        (defaultInitRows twoLegFlightNetwork) (fun _ ↦ ∅) expRidgeBasis
        (fun _ _ ↦ 0) (fun _ _ ↦ 0)).IsDCProgram := by
  intro β0 ψ0 z0
  have hw := twoLegFlightNetwork_nonvacuity_witness
  have hfeas : (normConstrainedAPProgram twoLegFlightNetwork ψ0 expRidgeBasis 1).IsFeasible z0 :=
    (isFeasible_normConstrainedAPProgram_iff _ _ _ _ _).mpr
      ⟨fun _ ↦ hw.1, (isFeasible_apNonlinearProgram_iff _ _ _ _ _).mp hw.2.2.1.2⟩
  have hub := optValue_zero_cap_le_of_isFeasible_normConstrainedAPProgram
    twoLegFlightNetwork_isValidArrivalProb hfeas
  have hobj : (normConstrainedAPProgram twoLegFlightNetwork ψ0 expRidgeBasis 1).obj z0 = 2100 := by
    simp [z0, apObj_apply, ψ0]; norm_num
  exact ⟨isDCProgram_normConstrainedAPProgram twoLegFlightNetwork ψ0
      (fun x ↦ Or.inl (convexOn_expRidgeBasis_param x)) 1,
    hfeas, hobj ▸ hub,
    isDCProgram_adjustedFlowImbalanceProgram twoLegFlightNetwork _ _
      (fun x ↦ Or.inl (convexOn_expRidgeBasis_param x)) _ _⟩

end NetworkWitnesses

end Papers.arxiv_2502_16830
