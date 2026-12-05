module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13333.NCLSubproblem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Algorithm NCL: Subproblem KKT System, Strong-Stationarity Convergence, and Barrier Limit

Re-exports `Papers.arxiv_2510_13333.NCLSubproblem` and formalizes:
1. **Subproblem & feasibility KKT systems (`NCL.IsSubproblemKKT`,
   `NCL.isSubproblemKKT_iff_isKKTPoint_subproblemNLP`, `NCL.IsFeasibilityKKT`,
   `NCL.isFeasibilityKKT_iff_isKKTPoint_feasibilityNLP`,
   `NCL.isFeasibilityKKT_of_tendsto_subproblemKKT_atTop`)**: `DifferentiableAt`-guarded
   KKT equivalences for `subproblemNLP` and `feasibilityNLP`, plus KKT fallback as `ρ_n → +∞`.
2. **Zero-residual recovery & ALM/NCL limit strong stationarity
   (`NCL.isSubproblemKKT_zero_res_implies_isKKTPoint_toNLP`,
   `NCL.isSubproblemKKT_zero_res_implies_isStronglyStationary`,
   `NCL.isStronglyStationary_of_tendsto_subproblemKKT_hasMPCCLICQ`,
   `NCL.isStronglyStationary_of_tendsto_subproblemKKT_bounded_subseq_hasMPCCLICQ`,
   `NCL.exists_nclSubproblem_globalMin_not_printed_kkt`)**: zero-residual recovery of
   `P.toNLP.IsKKTPoint` and `P.IsStronglyStationary`, limit strong stationarity under
   `HasMPCCLICQ` with a bounded subsequence `‖nu0 (φ n)‖ ≤ M`, and a non-degenerate counterexample
   satisfying `(subproblemNLP P 0 0 1).HasLICQ` where inequality multipliers cannot be omitted.
3. **Central-path barrier complementarity limit (`NCL.IsBarrierComplementarity`,
   `NCL.tendsto_complements_of_barrierComplementarity`)**: convergence to all four complementarity
   systems as `μ → 0`.

## Source correspondence & formalization notes

- `arxiv.tex` (`arXiv:2510.13333v1`), Section IV-A–B
  (`\label{sec:ncl:ncl}`, lines 629–688, Eqs. 12–13; `\label{sec:ncl:newton}`, lines 695–716,
  Eqs. 14–15).
- See `Papers/arxiv_2510_13333/README.md` (`## Formalization Notes`, Item 2) for Eq. `(14)`
  (`\label{eq:kktncl}`, lines 697–709): line 701 omits inequality multipliers
  (`exists_nclSubproblem_globalMin_not_printed_kkt`), and line 703 writes `ν` instead of `ν₀`.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NCL

/-! ### 1. Subproblem KKT System, Feasibility KKT Fallback, and Strong Stationarity -/

section SubproblemKKT

variable {ι₀ ιₚ ιEq : Type*} [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]

/-- Complete KKT stationarity conditions for the NCL subproblem `(w, r, t)` with multipliers
`(lam, xi, nu1, nu2, nu0)`. -/
def IsSubproblemKKT (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) : Prop :=
  (fderiv ℝ P.obj w + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
      (∑ j : ι₀, xi j • MPCC.coordCLM (.inl j)) -
      (∑ k : ιₚ, nu1 k • MPCC.coordCLM (.inr (.inl k))) -
      (∑ k : ιₚ, nu2 k • MPCC.coordCLM (.inr (.inr k))) +
      (∑ k : ιₚ, nu0 k •
        (MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
          MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k)))) = 0) ∧
    (∀ i, lamBar i + ρ * r i - lam i = 0) ∧
    (∀ k, nu0Bar k + ρ * t k - nu0 k = 0) ∧
    (∀ i, P.eqCon i w - r i = 0) ∧
    SCOPF.VecComplements (MPCC.vecW0 w) xi ∧
    SCOPF.VecComplements (fun k ↦ t k - MPCC.vecW1 w k * MPCC.vecW2 w k) nu0 ∧
    SCOPF.VecComplements (MPCC.vecW1 w) nu1 ∧
    SCOPF.VecComplements (MPCC.vecW2 w) nu2

/-- Definitional unfolding of `NCL.IsSubproblemKKT`. -/
theorem isSubproblemKKT_def (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) :
    IsSubproblemKKT P lamBar nu0Bar ρ w r t lam xi nu1 nu2 nu0 =
      ((fderiv ℝ P.obj w + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
          (∑ j : ι₀, xi j • MPCC.coordCLM (.inl j)) -
          (∑ k : ιₚ, nu1 k • MPCC.coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, nu2 k • MPCC.coordCLM (.inr (.inr k))) +
          (∑ k : ιₚ, nu0 k •
            (MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
              MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k)))) = 0) ∧
        (∀ i, lamBar i + ρ * r i - lam i = 0) ∧
        (∀ k, nu0Bar k + ρ * t k - nu0 k = 0) ∧
        (∀ i, P.eqCon i w - r i = 0) ∧
        SCOPF.VecComplements (MPCC.vecW0 w) xi ∧
        SCOPF.VecComplements (fun k ↦ t k - MPCC.vecW1 w k * MPCC.vecW2 w k) nu0 ∧
        SCOPF.VecComplements (MPCC.vecW1 w) nu1 ∧
        SCOPF.VecComplements (MPCC.vecW2 w) nu2) := rfl

private noncomputable def subFstW (ι₀ ιₚ ιEq : Type*) :
    SubproblemSpace ι₀ ιₚ ιEq →L[ℝ] MPCC.VarSpace ι₀ ιₚ :=
  ContinuousLinearMap.fst ℝ (MPCC.VarSpace ι₀ ιₚ) ((ιEq → ℝ) × (ιₚ → ℝ))

private noncomputable def subProjR (ι₀ ιₚ ιEq : Type*) (i : ιEq) :
    SubproblemSpace ι₀ ιₚ ιEq →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιₚ → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (MPCC.VarSpace ι₀ ιₚ) ((ιEq → ℝ) × (ιₚ → ℝ))))

private noncomputable def subProjT (ι₀ ιₚ ιEq : Type*) (k : ιₚ) :
    SubproblemSpace ι₀ ιₚ ιEq →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιₚ → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (MPCC.VarSpace ι₀ ιₚ) ((ιEq → ℝ) × (ιₚ → ℝ))))

private lemma subproblem_stationarity_eq
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq) (w : MPCC.VarSpace ι₀ ιₚ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) :
    fderiv ℝ P.obj w + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
        (∑ j : ι₀, xi j • MPCC.coordCLM (.inl j)) -
        (∑ k : ιₚ, nu1 k • MPCC.coordCLM (.inr (.inl k))) -
        (∑ k : ιₚ, nu2 k • MPCC.coordCLM (.inr (.inr k))) +
        (∑ k : ιₚ, nu0 k •
          (MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
            MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k)))) =
      fderiv ℝ P.obj w - (∑ i : ιEq, (-lam i) • fderiv ℝ (P.eqCon i) w) -
        (∑ j : ι₀, xi j • MPCC.coordCLM (.inl j)) -
        (∑ k : ιₚ, (nu1 k - nu0 k * MPCC.vecW2 w k) • MPCC.coordCLM (.inr (.inl k))) -
        (∑ k : ιₚ, (nu2 k - nu0 k * MPCC.vecW1 w k) • MPCC.coordCLM (.inr (.inr k))) := by
  ext d
  simp only [add_apply, sub_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul, neg_smul,
    sub_smul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ x : ιₚ, nu0 x * (MPCC.vecW2 w x * (MPCC.coordCLM (.inr (.inl x))) d) =
      ∑ x : ιₚ, nu0 x * MPCC.vecW2 w x * (MPCC.coordCLM (.inr (.inl x))) d :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ x : ιₚ, nu0 x * (MPCC.vecW1 w x * (MPCC.coordCLM (.inr (.inr x))) d) =
      ∑ x : ιₚ, nu0 x * MPCC.vecW1 w x * (MPCC.coordCLM (.inr (.inr x))) d :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma hasFDerivAt_sum_sq {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] (z : E) (p : κ → E →L[ℝ] ℝ) :
    HasFDerivAt (fun v ↦ ∑ i : κ, p i v * p i v) (∑ i : κ, (2 * p i z) • p i) z :=
  HasFDerivAt.fun_sum fun i _ ↦ by
    have hp := ((p i).hasFDerivAt (x := z)).mul ((p i).hasFDerivAt (x := z))
    rwa [show p i z • p i + p i z • p i = (2 * p i z) • p i by
      exact ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring] at hp

private lemma sum_mul_sub_eq_zero {κ : Type*} [Fintype κ] (a b c : κ → ℝ)
    (h : ∀ x, a x - b x = 0) : ∑ x : κ, a x * c x - ∑ x : κ, b x * c x = 0 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun x _ ↦ by rw [← sub_mul, h x, zero_mul]

private lemma half_mul_sum_two_mul {κ : Type*} [Fintype κ] (ρ : ℝ) (f g : κ → ℝ) :
    (ρ / 2) * ∑ x : κ, 2 * f x * g x = ∑ x : κ, (ρ * f x) * g x := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact `DifferentiableAt`-guarded equivalence between `IsSubproblemKKT` and
`(subproblemNLP P lamBar nu0Bar ρ).IsKKTPoint`** at arbitrary `(w, r, t)`. -/
theorem isSubproblemKKT_iff_isKKTPoint_subproblemNLP
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (lamBar : ιEq → ℝ) (nu0Bar : ιₚ → ℝ) (ρ : ℝ)
    {w : MPCC.VarSpace ι₀ ιₚ} {r : ιEq → ℝ} {t : ιₚ → ℝ}
    (hObj : DifferentiableAt ℝ P.obj w)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) w)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) :
    IsSubproblemKKT P lamBar nu0Bar ρ w r t lam xi nu1 nu2 nu0 ↔
      (subproblemNLP P lamBar nu0Bar ρ).IsKKTPoint (w, r, t) (-lam)
        (fun idx ↦ match idx with
          | .inl j => xi j
          | .inr (.inl k) => nu1 k
          | .inr (.inr (.inl k)) => nu2 k
          | .inr (.inr (.inr k)) => nu0 k) := by
  let z : SubproblemSpace ι₀ ιₚ ιEq := (w, r, t)
  let fstW := subFstW ι₀ ιₚ ιEq
  let projR := subProjR ι₀ ιₚ ιEq
  let projT := subProjT ι₀ ιₚ ιEq
  have hfd_obj : HasFDerivAt (subproblemNLP P lamBar nu0Bar ρ).obj
      ((fderiv ℝ P.obj w).comp fstW + (∑ i : ιEq, (lamBar i + ρ * r i) • projR i) +
        (∑ k : ιₚ, (nu0Bar k + ρ * t k) • projT k)) z := by
    have htot := (((hObj.hasFDerivAt.comp z (fstW.hasFDerivAt (x := z))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        ((projR i).hasFDerivAt (x := z)).const_mul (lamBar i))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        ((projT k).hasFDerivAt (x := z)).const_mul (nu0Bar k))).add
      (((hasFDerivAt_sum_sq z projR).add (hasFDerivAt_sum_sq z projT)).const_mul (ρ / 2))
    have hlin : fderiv ℝ P.obj w ∘SL fstW + ∑ i : ιEq, (lamBar i) • projR i +
          ∑ k : ιₚ, (nu0Bar k) • projT k +
          (ρ / 2) • (∑ i : ιEq, (2 * projR i z) • projR i +
            ∑ k : ιₚ, (2 * projT k z) • projT k) =
        (fderiv ℝ P.obj w).comp fstW + (∑ i : ιEq, (lamBar i + ρ * r i) • projR i) +
          (∑ k : ιₚ, (nu0Bar k + ρ * t k) • projT k) := by
      refine ContinuousLinearMap.ext fun ⟨dw, dr, dt⟩ ↦ ?_
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, fstW, projR,
        projT, subFstW, subProjR, subProjT, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul, z]
      rw [mul_add, half_mul_sum_two_mul ρ r dr, half_mul_sum_two_mul ρ t dt]
      simp only [add_mul, Finset.sum_add_distrib]; linarith
    rwa [hlin] at htot
  have hfd_eq : ∀ i : ιEq, fderiv ℝ ((subproblemNLP P lamBar nu0Bar ρ).eqCon i) (w, r, t) =
      (fderiv ℝ (P.eqCon i) w).comp fstW - projR i := fun i ↦
    (((hEq i).hasFDerivAt.comp z (fstW.hasFDerivAt (x := z))).sub
      ((projR i).hasFDerivAt (x := z))).fderiv
  have hfd_w0 : ∀ j : ι₀, fderiv ℝ ((subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inl j)) (w, r, t) =
      (MPCC.coordCLM (.inl j)).comp fstW :=
    fun j ↦ (((MPCC.coordCLM (.inl j)).comp fstW).hasFDerivAt (x := z)).fderiv
  have hfd_w1 : ∀ k : ιₚ, fderiv ℝ ((subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inr (.inl k)))
      (w, r, t) = (MPCC.coordCLM (.inr (.inl k))).comp fstW :=
    fun k ↦ (((MPCC.coordCLM (.inr (.inl k))).comp fstW).hasFDerivAt (x := z)).fderiv
  have hfd_w2 : ∀ k : ιₚ,
      fderiv ℝ ((subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inr (.inr (.inl k)))) (w, r, t) =
        (MPCC.coordCLM (.inr (.inr k))).comp fstW :=
    fun k ↦ (((MPCC.coordCLM (.inr (.inr k))).comp fstW).hasFDerivAt (x := z)).fderiv
  have hfd_t : ∀ k : ιₚ,
      fderiv ℝ ((subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inr (.inr (.inr k)))) (w, r, t) =
        projT k - ((MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
          MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k))).comp fstW) := fun k ↦ by
    have hp := (((MPCC.coordCLM (.inr (.inl k))).comp fstW).hasFDerivAt (x := z)).mul
      (((MPCC.coordCLM (.inr (.inr k))).comp fstW).hasFDerivAt (x := z))
    have hd : ((MPCC.coordCLM (.inr (.inl k))).comp fstW) z •
          ((MPCC.coordCLM (.inr (.inr k))).comp fstW) +
        ((MPCC.coordCLM (.inr (.inr k))).comp fstW) z •
          ((MPCC.coordCLM (.inr (.inl k))).comp fstW) =
        (MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
          MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k))).comp fstW := by
      refine ContinuousLinearMap.ext fun ⟨dw, _, _⟩ ↦ ?_
      simp [z, ContinuousLinearMap.comp_apply, fstW, subFstW, add_comm]
    rw [hd] at hp
    have h1 : HasFDerivAt ((subproblemNLP P lamBar nu0Bar ρ).ineqCon (.inr (.inr (.inr k))))
        (projT k - ((MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
          MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k))).comp fstW)) z := by
      convert (projT k).hasFDerivAt.sub hp
      rfl
    exact h1.fderiv
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, isFeasible_subproblemNLP_iff,
    isSubproblemKKT_def]
  constructor
  · rintro ⟨hstatW, hstatR, hstatT, hcr, hcw0, hct, hcw1, hcw2⟩
    refine ⟨⟨hcr, fun k ↦ by linarith [(hct k).1], fun j ↦ (hcw0 j).1,
      fun k ↦ (hcw1 k).1, fun k ↦ (hcw2 k).1⟩,
      by rintro (j | k | k | k); exacts [(hcw0 j).2.1, (hcw1 k).2.1, (hcw2 k).2.1, (hct k).2.1],
      ?_, ?_⟩
    · rintro (j | k | k | k)
      · change xi j * MPCC.vecW0 w j = 0; rw [mul_comm]; exact (hcw0 j).2.2
      · change nu1 k * MPCC.vecW1 w k = 0; rw [mul_comm]; exact (hcw1 k).2.2
      · change nu2 k * MPCC.vecW2 w k = 0; rw [mul_comm]; exact (hcw2 k).2.2
      · change nu0 k * (t k - MPCC.vecW1 w k * MPCC.vecW2 w k) = 0
        rw [mul_comm]; exact (hct k).2.2
    · rw [show fderiv ℝ (subproblemNLP P lamBar nu0Bar ρ).obj (w, r, t) = _ from hfd_obj.fderiv]
      simp only [Fintype.sum_sum_type, hfd_eq, hfd_w0, hfd_w1, hfd_w2, hfd_t, Pi.neg_apply,
        neg_smul, Finset.sum_neg_distrib]
      refine ContinuousLinearMap.ext fun ⟨dw, dr, dt⟩ ↦ ?_
      have hw0_eval := DFunLike.congr_fun hstatW dw
      simp only [add_apply, sub_apply, neg_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, zero_apply, fstW, projR, projT, subFstW, subProjR,
        subProjT, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, smul_eq_mul] at hw0_eval ⊢
      have h1 := sum_mul_sub_eq_zero (fun i ↦ lamBar i + ρ * r i) lam dr hstatR
      have h2 := sum_mul_sub_eq_zero (fun k ↦ nu0Bar k + ρ * t k) nu0 dt hstatT
      simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  · rintro ⟨⟨hcr, ht_le, hw0_le, hw1_le, hw2_le⟩, hnonneg, hcompl, hstat⟩
    rw [show fderiv ℝ (subproblemNLP P lamBar nu0Bar ρ).obj (w, r, t) = _ from hfd_obj.fderiv]
      at hstat
    simp only [Fintype.sum_sum_type, hfd_eq, hfd_w0, hfd_w1, hfd_w2, hfd_t, Pi.neg_apply,
      neg_smul, Finset.sum_neg_distrib] at hstat
    refine ⟨?_, ?_, ?_, hcr,
      fun j ↦ ⟨hw0_le j, hnonneg (.inl j),
        by have hc : xi j * MPCC.vecW0 w j = 0 := hcompl (.inl j); linarith⟩,
      fun k ↦ ⟨sub_nonneg.mpr (ht_le k), hnonneg (.inr (.inr (.inr k))), by
        have hc : nu0 k * (t k - MPCC.vecW1 w k * MPCC.vecW2 w k) = 0 :=
          hcompl (.inr (.inr (.inr k)))
        linarith⟩,
      fun k ↦ ⟨hw1_le k, hnonneg (.inr (.inl k)),
        by have hc : nu1 k * MPCC.vecW1 w k = 0 := hcompl (.inr (.inl k)); linarith⟩,
      fun k ↦ ⟨hw2_le k, hnonneg (.inr (.inr (.inl k))),
        by have hc : nu2 k * MPCC.vecW2 w k = 0 := hcompl (.inr (.inr (.inl k))); linarith⟩⟩
    · ext dw; have hev := DFunLike.congr_fun hstat (dw, 0, 0)
      simp only [add_apply, sub_apply, neg_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, zero_apply, fstW, projR, projT, subFstW, subProjR,
        subProjT, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, Pi.zero_apply, mul_zero, sub_zero, zero_sub, mul_neg,
        Finset.sum_const_zero, Finset.sum_neg_distrib, add_zero, smul_eq_mul] at hev ⊢
      linarith
    · intro i; classical
      have hev := DFunLike.congr_fun hstat (0, Pi.single i 1, 0)
      simp only [add_apply, sub_apply, neg_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, zero_apply, fstW, projR, projT, subFstW, subProjR,
        subProjT, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, map_zero, mul_zero, zero_sub, mul_neg,
        Finset.sum_const_zero, Finset.sum_neg_distrib, zero_add, add_zero, smul_eq_mul] at hev
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp),
        Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)] at hev
      simp only [Pi.single_eq_same, mul_one] at hev; linarith
    · intro k; classical
      have hev := DFunLike.congr_fun hstat (0, 0, Pi.single k 1)
      simp only [add_apply, sub_apply, neg_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, zero_apply, fstW, projR, projT, subFstW, subProjR,
        subProjT, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, map_zero, mul_zero, sub_zero,
        Finset.sum_const_zero, zero_add, add_zero, smul_eq_mul] at hev
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Pi.single_eq_of_ne hlk]) (by simp),
        Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Pi.single_eq_of_ne hlk]) (by simp)] at hev
      simp only [Pi.single_eq_same, mul_one] at hev; linarith

/-- KKT stationarity predicate for the feasibility problem `min ‖r‖² + ‖t‖²` over
`IsSubproblemFeasible P w r t`. -/
def IsFeasibilityKKT (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) : Prop :=
  ((∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
      (∑ j : ι₀, xi j • MPCC.coordCLM (.inl j)) -
      (∑ k : ιₚ, nu1 k • MPCC.coordCLM (.inr (.inl k))) -
      (∑ k : ιₚ, nu2 k • MPCC.coordCLM (.inr (.inr k))) +
      (∑ k : ιₚ, nu0 k •
        (MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
          MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k)))) = 0) ∧
    (∀ i, 2 * r i - lam i = 0) ∧
    (∀ k, 2 * t k - nu0 k = 0) ∧
    (∀ i, P.eqCon i w - r i = 0) ∧
    SCOPF.VecComplements (MPCC.vecW0 w) xi ∧
    SCOPF.VecComplements (fun k ↦ t k - MPCC.vecW1 w k * MPCC.vecW2 w k) nu0 ∧
    SCOPF.VecComplements (MPCC.vecW1 w) nu1 ∧
    SCOPF.VecComplements (MPCC.vecW2 w) nu2

/-- Definitional unfolding of `NCL.IsFeasibilityKKT`. -/
theorem isFeasibilityKKT_def (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    (w : MPCC.VarSpace ι₀ ιₚ) (r : ιEq → ℝ) (t : ιₚ → ℝ)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) :
    IsFeasibilityKKT P w r t lam xi nu1 nu2 nu0 =
      (((∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
          (∑ j : ι₀, xi j • MPCC.coordCLM (.inl j)) -
          (∑ k : ιₚ, nu1 k • MPCC.coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, nu2 k • MPCC.coordCLM (.inr (.inr k))) +
          (∑ k : ιₚ, nu0 k •
            (MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
              MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k)))) = 0) ∧
        (∀ i, 2 * r i - lam i = 0) ∧
        (∀ k, 2 * t k - nu0 k = 0) ∧
        (∀ i, P.eqCon i w - r i = 0) ∧
        SCOPF.VecComplements (MPCC.vecW0 w) xi ∧
        SCOPF.VecComplements (fun k ↦ t k - MPCC.vecW1 w k * MPCC.vecW2 w k) nu0 ∧
        SCOPF.VecComplements (MPCC.vecW1 w) nu1 ∧
        SCOPF.VecComplements (MPCC.vecW2 w) nu2) := rfl

/-- **Exact `DifferentiableAt`-guarded equivalence between `IsFeasibilityKKT` and
`(feasibilityNLP P).IsKKTPoint`** at arbitrary `(w, r, t)`. -/
theorem isFeasibilityKKT_iff_isKKTPoint_feasibilityNLP
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    {w : MPCC.VarSpace ι₀ ιₚ} {r : ιEq → ℝ} {t : ιₚ → ℝ}
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) w)
    (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (nu1 nu2 nu0 : ιₚ → ℝ) :
    IsFeasibilityKKT P w r t lam xi nu1 nu2 nu0 ↔
      (feasibilityNLP P).IsKKTPoint (w, r, t) (-lam)
        (fun idx ↦ match idx with
          | .inl j => xi j
          | .inr (.inl k) => nu1 k
          | .inr (.inr (.inl k)) => nu2 k
          | .inr (.inr (.inr k)) => nu0 k) := by
  let P0 : MPCC.VerticalMPCC ι₀ ιₚ ιEq := { obj := fun _ ↦ 0, eqCon := P.eqCon }
  have hnlp : subproblemNLP P0 0 0 2 = feasibilityNLP P := by
    ext z
    · simp [nclObjective_def, feasibilityObjective_def, P0]
    · rfl
    · rfl
  have hkkt_eq : IsFeasibilityKKT P w r t lam xi nu1 nu2 nu0 ↔
      IsSubproblemKKT P0 0 0 2 w r t lam xi nu1 nu2 nu0 := by
    simp [IsFeasibilityKKT, IsSubproblemKKT, P0]
  rw [hkkt_eq, ← hnlp]
  exact isSubproblemKKT_iff_isKKTPoint_subproblemNLP P0 0 0 2
    (differentiableAt_const 0) hEq lam xi nu1 nu2 nu0

private lemma tendsto_scaled_res_zero {κ : Type*} {ρ : ℕ → ℝ} {a b c : ℕ → κ → ℝ}
    {bS cS : κ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (h0 : ∀ n x, a n x + ρ n * b n x - c n x = 0)
    (ha : Tendsto (fun n x ↦ a n x / ρ n) atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 bS))
    (hc : Tendsto (fun n x ↦ (2 / ρ n) * c n x) atTop (𝓝 cS)) (x : κ) :
    2 * bS x - cS x = 0 := by
  have h1 : Tendsto (fun n ↦ 2 * (a n x / ρ n) + 2 * b n x - (2 / ρ n) * c n x)
      atTop (𝓝 (2 * 0 + 2 * bS x - cS x)) :=
    (((((continuous_apply x).tendsto 0).comp ha).const_mul 2).add
      ((((continuous_apply x).tendsto bS).comp hb).const_mul 2)).sub
      (((continuous_apply x).tendsto cS).comp hc)
  have h2 : (fun n ↦ 2 * (a n x / ρ n) + 2 * b n x - (2 / ρ n) * c n x) =ᶠ[atTop]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hρ.eventually (eventually_gt_atTop 0)] with n hρn
    calc 2 * (a n x / ρ n) + 2 * b n x - (2 / ρ n) * c n x
        = (2 / ρ n) * (a n x + ρ n * b n x - c n x) := by field_simp [hρn.ne']
      _ = 0 := by rw [h0 n x, mul_zero]
  linarith [tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm)]

/-- **KKT stationarity fallback to the feasibility problem as `ρ_n → +∞`**:
if a sequence of NCL subproblem KKT points `(w n, r n, t n) → (wStar, rStar, tStar)` satisfies
`ρ n → +∞`, `lamBar n / ρ n → 0`, `nu0Bar n / ρ n → 0`, and the rescaled multipliers
`(2 / ρ n) • (lam n, xi n, nu1 n, nu2 n, nu0 n)` converge to `(lamS, xiS, nu1S, nu2S, nu0S)`
with `P.obj` and `P.eqCon` $C^1$ at `wStar`, then `(wStar, rStar, tStar)` satisfies
`IsFeasibilityKKT`. -/
theorem isFeasibilityKKT_of_tendsto_subproblemKKT_atTop
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    {lamBar : ℕ → ιEq → ℝ} {nu0Bar : ℕ → ιₚ → ℝ} {ρ : ℕ → ℝ}
    {w : ℕ → MPCC.VarSpace ι₀ ιₚ} {r : ℕ → ιEq → ℝ} {t : ℕ → ιₚ → ℝ}
    {lam : ℕ → ιEq → ℝ} {xi : ℕ → ι₀ → ℝ} {nu1 nu2 nu0 : ℕ → ιₚ → ℝ}
    {wStar : MPCC.VarSpace ι₀ ιₚ} {rStar : ιEq → ℝ} {tStar : ιₚ → ℝ}
    {lamS : ιEq → ℝ} {xiS : ι₀ → ℝ} {nu1S nu2S nu0S : ιₚ → ℝ}
    (hρ : Tendsto ρ atTop atTop)
    (hlamBar : Tendsto (fun n i ↦ lamBar n i / ρ n) atTop (𝓝 0))
    (hnu0Bar : Tendsto (fun n k ↦ nu0Bar n k / ρ n) atTop (𝓝 0))
    (hObj : ContDiffAt ℝ 1 P.obj wStar)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar)
    (hkkt : ∀ n, IsSubproblemKKT P (lamBar n) (nu0Bar n) (ρ n)
      (w n) (r n) (t n) (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n))
    (hw : Tendsto w atTop (𝓝 wStar))
    (hr : Tendsto r atTop (𝓝 rStar))
    (ht : Tendsto t atTop (𝓝 tStar))
    (hlam : Tendsto (fun n i ↦ (2 / ρ n) * lam n i) atTop (𝓝 lamS))
    (hxi : Tendsto (fun n j ↦ (2 / ρ n) * xi n j) atTop (𝓝 xiS))
    (hnu1 : Tendsto (fun n k ↦ (2 / ρ n) * nu1 n k) atTop (𝓝 nu1S))
    (hnu2 : Tendsto (fun n k ↦ (2 / ρ n) * nu2 n k) atTop (𝓝 nu2S))
    (hnu0 : Tendsto (fun n k ↦ (2 / ρ n) * nu0 n k) atTop (𝓝 nu0S)) :
    IsFeasibilityKKT P wStar rStar tStar lamS xiS nu1S nu2S nu0S := by
  have h2ρ : Tendsto (fun n ↦ 2 / ρ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hρ).const_mul 2
  have hcomp_lim : ∀ {a b : ℕ → ℝ} {aS bS : ℝ},
      (∀ n, SCOPF.Complements (a n) (b n)) → Tendsto a atTop (𝓝 aS) →
      Tendsto (fun n ↦ (2 / ρ n) * b n) atTop (𝓝 bS) → SCOPF.Complements aS bS :=
    fun {a b aS bS} hc ha hb ↦ by
      have hb_ev : ∀ᶠ n in atTop, 0 ≤ (2 / ρ n) * b n := by
        filter_upwards [hρ.eventually (eventually_gt_atTop 0)] with n hρn
        exact mul_nonneg (div_nonneg zero_le_two hρn.le) (hc n).2.1
      refine ⟨ge_of_tendsto ha (Eventually.of_forall fun n ↦ (hc n).1),
        ge_of_tendsto hb hb_ev, ?_⟩
      have hm0 : Tendsto (fun n ↦ a n * ((2 / ρ n) * b n)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
          dsimp only; rw [← mul_left_comm, (hc n).2.2, mul_zero])
      exact tendsto_nhds_unique (ha.mul hb) hm0
  have hw0_t : ∀ j, Tendsto (fun n ↦ MPCC.vecW0 (w n) j) atTop (𝓝 (MPCC.vecW0 wStar j)) :=
    fun j ↦ ((MPCC.coordCLM (.inl j)).continuous.tendsto wStar).comp hw
  have hw1_t : ∀ k, Tendsto (fun n ↦ MPCC.vecW1 (w n) k) atTop (𝓝 (MPCC.vecW1 wStar k)) :=
    fun k ↦ ((MPCC.coordCLM (.inr (.inl k))).continuous.tendsto wStar).comp hw
  have hw2_t : ∀ k, Tendsto (fun n ↦ MPCC.vecW2 (w n) k) atTop (𝓝 (MPCC.vecW2 wStar k)) :=
    fun k ↦ ((MPCC.coordCLM (.inr (.inr k))).continuous.tendsto wStar).comp hw
  refine ⟨?_, fun i ↦ tendsto_scaled_res_zero hρ (fun n i ↦ (hkkt n).2.1 i) hlamBar hr hlam i,
    fun k ↦ tendsto_scaled_res_zero hρ (fun n k ↦ (hkkt n).2.2.1 k) hnu0Bar ht hnu0 k, ?_,
    fun j ↦ hcomp_lim (fun n ↦ (hkkt n).2.2.2.2.1 j) (hw0_t j)
      ((continuous_apply j).continuousAt.tendsto.comp hxi),
    fun k ↦ hcomp_lim (fun n ↦ (hkkt n).2.2.2.2.2.1 k)
      (((continuous_apply k).continuousAt.tendsto.comp ht).sub ((hw1_t k).mul (hw2_t k)))
      ((continuous_apply k).continuousAt.tendsto.comp hnu0),
    fun k ↦ hcomp_lim (fun n ↦ (hkkt n).2.2.2.2.2.2.1 k) (hw1_t k)
      ((continuous_apply k).continuousAt.tendsto.comp hnu1),
    fun k ↦ hcomp_lim (fun n ↦ (hkkt n).2.2.2.2.2.2.2 k) (hw2_t k)
      ((continuous_apply k).continuousAt.tendsto.comp hnu2)⟩
  · have hobj_lim : Tendsto (fun n ↦ (2 / ρ n) • fderiv ℝ P.obj (w n)) atTop (𝓝 0) := by
      simpa using h2ρ.smul ((hObj.continuousAt_fderiv one_ne_zero).tendsto.comp hw)
    have heq_lim := tendsto_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).continuousAt.tendsto.comp hlam).smul
        (((hEq i).continuousAt_fderiv one_ne_zero).tendsto.comp hw)
    have hxi_lim := tendsto_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).continuousAt.tendsto.comp hxi).smul_const
        (MPCC.coordCLM (ιₚ := ιₚ) (.inl j))
    have hnu1_lim := tendsto_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).continuousAt.tendsto.comp hnu1).smul_const
        (MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k)))
    have hnu2_lim := tendsto_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).continuousAt.tendsto.comp hnu2).smul_const
        (MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k)))
    have hnu0_lim := tendsto_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).continuousAt.tendsto.comp hnu0).smul
        (((hw2_t k).smul_const (MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k)))).add
          ((hw1_t k).smul_const (MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k)))))
    have htot := ((((hobj_lim.add heq_lim).sub hxi_lim).sub hnu1_lim).sub hnu2_lim).add hnu0_lim
    rw [zero_add] at htot
    have htot0 : Tendsto
        (fun n ↦ (2 / ρ n) • fderiv ℝ P.obj (w n) +
          (∑ i : ιEq, ((2 / ρ n) * lam n i) • fderiv ℝ (P.eqCon i) (w n)) -
          (∑ j : ι₀, ((2 / ρ n) * xi n j) • MPCC.coordCLM (.inl j)) -
          (∑ k : ιₚ, ((2 / ρ n) * nu1 n k) • MPCC.coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, ((2 / ρ n) * nu2 n k) • MPCC.coordCLM (.inr (.inr k))) +
          (∑ k : ιₚ, ((2 / ρ n) * nu0 n k) •
            (MPCC.vecW2 (w n) k • MPCC.coordCLM (.inr (.inl k)) +
              MPCC.vecW1 (w n) k • MPCC.coordCLM (.inr (.inr k))))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        dsimp only; simp_rw [mul_smul, ← Finset.smul_sum]
        rw [← smul_add, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_add, (hkkt n).1, smul_zero])
    exact tendsto_nhds_unique htot htot0
  · intro i
    have h1 : Tendsto (fun n ↦ P.eqCon i (w n) - r n i) atTop (𝓝 (P.eqCon i wStar - rStar i)) :=
      ((hEq i).continuousAt.tendsto.comp hw).sub (((continuous_apply i).tendsto rStar).comp hr)
    have h2 : Tendsto (fun n ↦ P.eqCon i (w n) - r n i) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ((hkkt n).2.2.2.1 i).symm)
    exact tendsto_nhds_unique h1 h2

/-- **Exact KKT stationarity recovery at zero regularization (`r = 0, t = 0`)**:
if `(w, 0, 0, λ, ξ, ν₁, ν₂, ν₀)` satisfies `IsSubproblemKKT`, then `w` is a KKT point of
`P.toNLP` with the same multipliers. -/
theorem isSubproblemKKT_zero_res_implies_isKKTPoint_toNLP
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    {lamBar : ιEq → ℝ} {nu0Bar : ιₚ → ℝ} {ρ : ℝ}
    {w : MPCC.VarSpace ι₀ ιₚ} {lam : ιEq → ℝ} {xi : ι₀ → ℝ} {nu1 nu2 nu0 : ιₚ → ℝ}
    (hkkt : IsSubproblemKKT P lamBar nu0Bar ρ w 0 0 lam xi nu1 nu2 nu0) :
    P.toNLP.IsKKTPoint w (-lam) (fun
      | .inl j => xi j | .inr (.inl k) => nu1 k
      | .inr (.inr (.inl k)) => nu2 k | .inr (.inr (.inr k)) => nu0 k) := by
  rcases hkkt with ⟨hstat, _, _, hcr, hcw0, hct, hcw1, hcw2⟩
  have hfeas : P.IsFeasible w := ⟨fun i ↦ by simpa using hcr i, fun j ↦ (hcw0 j).1,
    (SCOPF.vecComplements_iff_mul_nonpos _ _).mpr ⟨fun k ↦ (hcw1 k).1, fun k ↦ (hcw2 k).1,
      fun k ↦ by simpa using (hct k).1⟩⟩
  refine ⟨(P.toNLP_isFeasible_iff w).mpr hfeas,
    by rintro (j | k | k | k); exacts [(hcw0 j).2.1, (hcw1 k).2.1, (hcw2 k).2.1, (hct k).2.1],
    ?_, ?_⟩
  · rintro (j | k | k | k)
    · rw [MPCC.VerticalMPCC.toNLP_ineqCon_w0, mul_comm]; exact (hcw0 j).2.2
    · rw [MPCC.VerticalMPCC.toNLP_ineqCon_w1, mul_comm]; exact (hcw1 k).2.2
    · rw [MPCC.VerticalMPCC.toNLP_ineqCon_w2, mul_comm]; exact (hcw2 k).2.2
    · rw [MPCC.VerticalMPCC.toNLP_ineqCon_prod, mul_comm]; simpa using (hct k).2.2
  · have hfd0 : ∀ j : ι₀, fderiv ℝ (P.toNLP.ineqCon (.inl j)) w = MPCC.coordCLM (.inl j) :=
      fun j ↦ (MPCC.hasFDerivAt_coord (.inl j) w).fderiv
    have hfd1 : ∀ k : ιₚ, fderiv ℝ (P.toNLP.ineqCon (.inr (.inl k))) w =
        MPCC.coordCLM (.inr (.inl k)) := fun k ↦ (MPCC.hasFDerivAt_coord (.inr (.inl k)) w).fderiv
    have hfd2 : ∀ k : ιₚ, fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inl k)))) w =
        MPCC.coordCLM (.inr (.inr k)) := fun k ↦ (MPCC.hasFDerivAt_coord (.inr (.inr k)) w).fderiv
    have hfdp : ∀ k : ιₚ, fderiv ℝ (P.toNLP.ineqCon (.inr (.inr (.inr k)))) w =
        -(MPCC.vecW2 w k • MPCC.coordCLM (.inr (.inl k)) +
          MPCC.vecW1 w k • MPCC.coordCLM (.inr (.inr k))) :=
      fun k ↦ (MPCC.hasFDerivAt_neg_w1_mul_w2 k w).fderiv
    simp only [Fintype.sum_sum_type, MPCC.VerticalMPCC.toNLP_obj, MPCC.VerticalMPCC.toNLP_eqCon,
      Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hfd0, hfd1, hfd2, hfdp, smul_neg]
    convert hstat using 1; abel

/-- **Exact strong-stationarity recovery at zero regularization (`r = 0, t = 0`)**:
every `IsSubproblemKKT` solution at `(w, 0, 0)` satisfies `P.IsStronglyStationary w` (with
effective multipliers `mu1 k = nu1 k - nu0 k * w₂ k` and `mu2 k = nu2 k - nu0 k * w₁ k`). -/
theorem isSubproblemKKT_zero_res_implies_isStronglyStationary
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    {lamBar : ιEq → ℝ} {nu0Bar : ιₚ → ℝ} {ρ : ℝ}
    {w : MPCC.VarSpace ι₀ ιₚ} {lam : ιEq → ℝ} {xi : ι₀ → ℝ} {nu1 nu2 nu0 : ιₚ → ℝ}
    (hkkt : IsSubproblemKKT P lamBar nu0Bar ρ w 0 0 lam xi nu1 nu2 nu0) :
    P.IsStronglyStationary w := by
  have hfeas := (P.toNLP_isFeasible_iff w).mp
    (isSubproblemKKT_zero_res_implies_isKKTPoint_toNLP P hkkt).1
  rcases hkkt with ⟨hstat, _, _, _, hcw0, _, hcw1, hcw2⟩
  refine ⟨hfeas, lam, xi, fun k ↦ nu1 k - nu0 k * MPCC.vecW2 w k,
    fun k ↦ nu2 k - nu0 k * MPCC.vecW1 w k, ?_, fun j ↦ (SCOPF.complements_comm _ _).mp (hcw0 j),
    ?_, ?_, ?_⟩
  · rw [← hstat, subproblem_stationarity_eq P w lam xi nu1 nu2 nu0]
    simp [neg_smul, sub_neg_eq_add]
  · intro k hk
    dsimp only
    rw [(hcw1 k).right_eq_zero_of_pos hk.1, show MPCC.vecW2 w k = 0 from hk.2, mul_zero,
      sub_zero]
  · intro k hk
    dsimp only
    rw [(hcw2 k).right_eq_zero_of_pos hk.2, show MPCC.vecW1 w k = 0 from hk.1, mul_zero,
      sub_zero]
  · intro k hk
    dsimp only
    rw [show MPCC.vecW1 w k = 0 from hk.1, show MPCC.vecW2 w k = 0 from hk.2, mul_zero,
      sub_zero, sub_zero]
    exact ⟨(hcw1 k).2.1, (hcw2 k).2.1⟩

private lemma sum_subtype_eq_dite {α M : Type*} [AddCommMonoid M] [Fintype α]
    (p : α → Prop) [DecidablePred p] [Fintype {a : α // p a}] (g : ∀ a, p a → M) :
    (∑ a : {a : α // p a}, g a.1 a.2) = ∑ a : α, if ha : p a then g a ha else 0 := by
  have hsub : (∑ a : {a : α // p a}, g a.1 a.2) =
      ∑ a ∈ Finset.univ.filter p, if ha : p a then g a ha else 0 :=
    Finset.sum_bij (fun a _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ by simp [a.2])
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl

private lemma sum_tri_partition_ite {α M : Type*} [AddCommMonoid M] [Fintype α]
    (A B C : Set α) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ C)]
    (huniv : A ∪ B ∪ C = Set.univ) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (f : α → M) :
    (∑ x : α, if x ∈ A then f x else 0) + (∑ x : α, if x ∈ B then f x else 0) +
      (∑ x : α, if x ∈ C then f x else 0) = ∑ x : α, f x := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases (huniv ▸ Set.mem_univ x : x ∈ A ∪ B ∪ C) with (h | h) | h
  · simp [h, Set.disjoint_left.mp hAB h, Set.disjoint_left.mp hAC h]
  · simp [h, Set.disjoint_right.mp hAB h, Set.disjoint_left.mp hBC h]
  · simp [h, Set.disjoint_right.mp hAC h, Set.disjoint_right.mp hBC h]

private lemma sum_union_zero_ite {M : Type*} [AddCommMonoid M]
    (S Z : Set ιₚ) [DecidablePred (· ∈ Z)] [Fintype {k : ιₚ // k ∈ S ∪ Z}] (g : ιₚ → M)
    (cond : ιₚ → Prop) [DecidablePred cond] (hS : ∀ k ∈ S, ¬ cond k) (hZ : ∀ k ∈ Z, cond k) :
    (∑ k : {k : ιₚ // k ∈ S ∪ Z}, if _ : cond k.1 then g k.1 else 0) =
      ∑ k : ιₚ, if k ∈ Z then g k else 0 := by
  classical
  have hsub : (∑ k : {k : ιₚ // k ∈ S ∪ Z}, if _ : cond k.1 then g k.1 else 0) =
      ∑ k : ιₚ, if _ : k ∈ S ∪ Z then (if _ : cond k then g k else 0) else 0 :=
    sum_subtype_eq_dite (· ∈ S ∪ Z) (fun k _ ↦ if _ : cond k then g k else 0)
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkZ : k ∈ Z
  · have h1 : k ∈ S ∪ Z := Or.inr hkZ
    have h2 : cond k := hZ k hkZ
    simp [hkZ, h1, h2]
  · by_cases hkS : k ∈ S
    · have h1 : k ∈ S ∪ Z := Or.inl hkS
      have h2 : ¬ cond k := hS k hkS
      simp [hkZ, h1, h2]
    · have h1 : k ∉ S ∪ Z := fun h ↦ h.elim hkS hkZ
      simp [hkZ, h1]

private lemma tendsto_sum_ite_zero {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
    (p : κ → Prop) [DecidablePred p] (f : ℕ → κ → E)
    (hf : ∀ x, p x → Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ x : κ, if p x then f n x else 0) atTop (𝓝 0) := by
  have hpt : ∀ x, Tendsto (fun n ↦ if p x then f n x else 0) atTop (𝓝 0) := fun x ↦ by
    by_cases hx : p x <;> [simpa [hx] using hf x hx; simp [hx]]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun x _ ↦ hpt x

/-- **Strong stationarity of ALM/NCL limit points under `HasMPCCLICQ` and bounded `ν₀`
(Izmailov–Solodov–Uskov)**:
let `w n → wStar` be primal iterates of NCL subproblem KKT points `(w n, r n, t n)` with
`P.IsFeasible wStar`, `ContDiffAt ℝ 1 P.obj wStar`, `∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar`,
`P.HasMPCCLICQ wStar`, and bounded complementarity-product multipliers `‖nu0 n‖ ≤ M`
(where `nu0 n = nu0Bar n + ρ n • t n`). Then `P.IsStronglyStationary wStar`. -/
theorem isStronglyStationary_of_tendsto_subproblemKKT_hasMPCCLICQ
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    {lamBar : ℕ → ιEq → ℝ} {nu0Bar : ℕ → ιₚ → ℝ} {ρ : ℕ → ℝ}
    {w : ℕ → MPCC.VarSpace ι₀ ιₚ} {r : ℕ → ιEq → ℝ} {t : ℕ → ιₚ → ℝ}
    {lam : ℕ → ιEq → ℝ} {xi : ℕ → ι₀ → ℝ} {nu1 nu2 nu0 : ℕ → ιₚ → ℝ}
    {wStar : MPCC.VarSpace ι₀ ιₚ} {M : ℝ}
    (hwStar : P.IsFeasible wStar) (hObj : ContDiffAt ℝ 1 P.obj wStar)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar) (hlicq : P.HasMPCCLICQ wStar)
    (hkkt : ∀ n, IsSubproblemKKT P (lamBar n) (nu0Bar n) (ρ n)
      (w n) (r n) (t n) (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n))
    (hw : Tendsto w atTop (𝓝 wStar)) (hnu0_bdd : ∀ n, ‖nu0 n‖ ≤ M) :
    P.IsStronglyStationary wStar := by
  classical
  let mu1 : ℕ → ιₚ → ℝ := fun n k ↦ nu1 n k - nu0 n k * MPCC.vecW2 (w n) k
  let mu2 : ℕ → ιₚ → ℝ := fun n k ↦ nu2 n k - nu0 n k * MPCC.vecW1 (w n) k
  have hstat_n : ∀ n,
      (∑ i : ιEq, (-lam n i) • fderiv ℝ (P.eqCon i) (w n)) +
        (∑ j : ι₀, xi n j • MPCC.coordCLM (.inl j)) +
        (∑ k : ιₚ, mu1 n k • MPCC.coordCLM (.inr (.inl k))) +
        (∑ k : ιₚ, mu2 n k • MPCC.coordCLM (.inr (.inr k))) = fderiv ℝ P.obj (w n) := fun n ↦ by
    have h0 := (hkkt n).1
    rw [subproblem_stationarity_eq P (w n) (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n)] at h0
    ext d; have hd := DFunLike.congr_fun h0 d
    simp only [add_apply, sub_apply, zero_apply, mu1, mu2] at hd ⊢; linarith
  have hw0_t : ∀ j, Tendsto (fun n ↦ MPCC.vecW0 (w n) j) atTop (𝓝 (MPCC.vecW0 wStar j)) :=
    fun j ↦ ((MPCC.coordCLM (.inl j)).continuous.tendsto wStar).comp hw
  have hw1_t : ∀ k, Tendsto (fun n ↦ MPCC.vecW1 (w n) k) atTop (𝓝 (MPCC.vecW1 wStar k)) :=
    fun k ↦ ((MPCC.coordCLM (.inr (.inl k))).continuous.tendsto wStar).comp hw
  have hw2_t : ∀ k, Tendsto (fun n ↦ MPCC.vecW2 (w n) k) atTop (𝓝 (MPCC.vecW2 wStar k)) :=
    fun k ↦ ((MPCC.coordCLM (.inr (.inr k))).continuous.tendsto wStar).comp hw
  have hprod_zero : ∀ {g : ℕ → ιₚ → ℝ} {k : ιₚ},
      Tendsto (fun n ↦ g n k) atTop (𝓝 0) → Tendsto (fun n ↦ nu0 n k * g n k) atTop (𝓝 0) :=
    fun {g k} hg ↦ by
      have hle : ∀ n, ‖nu0 n k * g n k‖ ≤ max M 0 * ‖g n k‖ := fun n ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_le_pi_norm (nu0 n) k).trans ((hnu0_bdd n).trans (le_max_left M 0)))
          (norm_nonneg _)
      exact squeeze_zero_norm hle (by simpa [mul_zero] using (hg.norm.const_mul (max M 0)))
  have hmu1_p0_lim : ∀ k ∈ MPCC.VerticalMPCC.indexPosZero wStar,
      Tendsto (fun n ↦ mu1 n k) atTop (𝓝 0) := fun k hk ↦ by
    have hnu1_ev : ∀ᶠ n in atTop, nu1 n k = 0 := by
      filter_upwards [(hw1_t k).eventually (eventually_gt_nhds hk.1)] with n hn
      exact ((hkkt n).2.2.2.2.2.2.1 k).right_eq_zero_of_pos hn
    have hw2_0 : Tendsto (fun n ↦ MPCC.vecW2 (w n) k) atTop (𝓝 0) := by
      have ht := hw2_t k; rwa [show MPCC.vecW2 wStar k = 0 from hk.2] at ht
    exact (by simpa only [neg_zero] using (hprod_zero hw2_0).neg :
        Tendsto (fun n ↦ -(nu0 n k * MPCC.vecW2 (w n) k)) atTop (𝓝 0)).congr'
      (by filter_upwards [hnu1_ev] with n hn; simp [mu1, hn])
  have hmu2_0p_lim : ∀ k ∈ MPCC.VerticalMPCC.indexZeroPos wStar,
      Tendsto (fun n ↦ mu2 n k) atTop (𝓝 0) := fun k hk ↦ by
    have hnu2_ev : ∀ᶠ n in atTop, nu2 n k = 0 := by
      filter_upwards [(hw2_t k).eventually (eventually_gt_nhds hk.2)] with n hn
      exact ((hkkt n).2.2.2.2.2.2.2 k).right_eq_zero_of_pos hn
    have hw1_0 : Tendsto (fun n ↦ MPCC.vecW1 (w n) k) atTop (𝓝 0) := by
      have ht := hw1_t k; rwa [show MPCC.vecW1 wStar k = 0 from hk.1] at ht
    exact (by simpa only [neg_zero] using (hprod_zero hw1_0).neg :
        Tendsto (fun n ↦ -(nu0 n k * MPCC.vecW1 (w n) k)) atTop (𝓝 0)).congr'
      (by filter_upwards [hnu2_ev] with n hn; simp [mu2, hn])
  let R := P.relaxedNLP wStar
  let ActIdx := MPCC.VerticalMPCC.RelaxedEqIdx ι₀ ιₚ ιEq wStar ⊕
    {j : MPCC.VerticalMPCC.RelaxedIneqIdx ι₀ ιₚ wStar // R.ineqCon j wStar = 0}
  let ΦStar : ActIdx → (MPCC.VarSpace ι₀ ιₚ →L[ℝ] ℝ) :=
    Sum.elim (fun i ↦ fderiv ℝ (R.eqCon i) wStar) (fun j ↦ fderiv ℝ (R.ineqCon j.1) wStar)
  have hex_dual : ∀ α : ActIdx, ∃ v : MPCC.VarSpace ι₀ ιₚ,
      ∀ β : ActIdx, ΦStar β v = if β = α then 1 else 0 := fun α ↦ by
    obtain ⟨v, hv⟩ : (Pi.single α (1 : ℝ) : ActIdx → ℝ) ∈ (ContinuousLinearMap.pi ΦStar).range := by
      rw [(R.hasLICQ_iff_range_eq_top wStar).mp hlicq]; trivial
    exact ⟨v, fun β ↦ by simpa [Pi.single_apply] using congr_fun hv β⟩
  choose vDual hvDual using hex_dual
  let Φ : ℕ → ActIdx → (MPCC.VarSpace ι₀ ιₚ →L[ℝ] ℝ) := fun n ↦
    Sum.elim (fun | .orig i => fderiv ℝ (P.eqCon i) (w n)
                  | .w1Zero k => MPCC.coordCLM (.inr (.inl k.1))
                  | .w2Zero k => MPCC.coordCLM (.inr (.inr k.1)))
      (fun ⟨idx, _⟩ ↦ match idx with
        | .w0Nonneg j => MPCC.coordCLM (.inl j) | .w1Nonneg k => MPCC.coordCLM (.inr (.inl k.1))
        | .w2Nonneg k => MPCC.coordCLM (.inr (.inr k.1)))
  have hΦStar_eq : ∀ β : ActIdx, ΦStar β = match β with
      | .inl (.orig i) => fderiv ℝ (P.eqCon i) wStar
      | .inl (.w1Zero k) => MPCC.coordCLM (.inr (.inl k.1))
      | .inl (.w2Zero k) => MPCC.coordCLM (.inr (.inr k.1))
      | .inr ⟨.w0Nonneg j, _⟩ => MPCC.coordCLM (.inl j)
      | .inr ⟨.w1Nonneg k, _⟩ => MPCC.coordCLM (.inr (.inl k.1))
      | .inr ⟨.w2Nonneg k, _⟩ => MPCC.coordCLM (.inr (.inr k.1)) := by
    rintro ((i | k | k) | ⟨j | k | k, _⟩)
    · rfl
    all_goals exact (MPCC.hasFDerivAt_coord _ wStar).fderiv
  have hΦ_lim : ∀ β : ActIdx, Tendsto (fun n ↦ Φ n β) atTop (𝓝 (ΦStar β)) := fun β ↦ by
    rw [hΦStar_eq β]; rcases β with (i | k | k) | ⟨j | k | k, _⟩
    · exact ((hEq i).continuousAt_fderiv one_ne_zero).tendsto.comp hw
    all_goals exact tendsto_const_nhds
  let cAct : ℕ → ActIdx → ℝ := fun n ↦
    Sum.elim (fun | .orig i => -lam n i | .w1Zero k => mu1 n k.1 | .w2Zero k => mu2 n k.1)
      (fun ⟨idx, _⟩ ↦ match idx with
        | .w0Nonneg j => xi n j | .w1Nonneg k => mu1 n k.1 | .w2Nonneg k => mu2 n k.1)
  let rem : ℕ → (MPCC.VarSpace ι₀ ιₚ →L[ℝ] ℝ) := fun n ↦
    (∑ j : ι₀, if MPCC.vecW0 wStar j ≠ 0 then xi n j • MPCC.coordCLM (.inl j) else 0) +
      (∑ k : ιₚ, if k ∈ MPCC.VerticalMPCC.indexPosZero wStar then
        mu1 n k • MPCC.coordCLM (.inr (.inl k)) else 0) +
      (∑ k : ιₚ, if k ∈ MPCC.VerticalMPCC.indexZeroPos wStar then
        mu2 n k • MPCC.coordCLM (.inr (.inr k)) else 0)
  have hrem_lim : Tendsto rem atTop (𝓝 0) := by
    have hr1 : Tendsto (fun n ↦ ∑ j : ι₀,
        if MPCC.vecW0 wStar j ≠ 0 then xi n j • MPCC.coordCLM (ιₚ := ιₚ) (.inl j) else 0)
        atTop (𝓝 0) :=
      tendsto_sum_ite_zero (fun j : ι₀ ↦ MPCC.vecW0 wStar j ≠ 0)
        (fun n j ↦ xi n j • MPCC.coordCLM (ιₚ := ιₚ) (.inl j)) fun j hj ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(hw0_t j).eventually
            (eventually_gt_nhds (lt_of_le_of_ne (hwStar.2.1 j) hj.symm))] with n hn
          simp [((hkkt n).2.2.2.2.1 j).right_eq_zero_of_pos hn]
    have hr2 : Tendsto (fun n ↦ ∑ k : ιₚ,
        if k ∈ MPCC.VerticalMPCC.indexPosZero wStar then
          mu1 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k)) else 0) atTop (𝓝 0) :=
      tendsto_sum_ite_zero (· ∈ MPCC.VerticalMPCC.indexPosZero wStar)
        (fun n k ↦ mu1 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k)))
        fun k hk ↦ by
          simpa using ((hmu1_p0_lim k hk).smul_const (MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k))))
    have hr3 : Tendsto (fun n ↦ ∑ k : ιₚ,
        if k ∈ MPCC.VerticalMPCC.indexZeroPos wStar then
          mu2 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k)) else 0) atTop (𝓝 0) :=
      tendsto_sum_ite_zero (· ∈ MPCC.VerticalMPCC.indexZeroPos wStar)
        (fun n k ↦ mu2 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k)))
        fun k hk ↦ by
          simpa using ((hmu2_0p_lim k hk).smul_const (MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k))))
    simpa only [zero_add] using (hr1.add hr2).add hr3
  have hpart := P.index_partition hwStar
  have hsum_act : ∀ n, (∑ β : ActIdx, cAct n β • Φ n β) + rem n = fderiv ℝ P.obj (w n) := by
    intro n; rw [← hstat_n n, Fintype.sum_sum_type]
    have heq_part : (∑ i : MPCC.VerticalMPCC.RelaxedEqIdx ι₀ ιₚ ιEq wStar,
          cAct n (.inl i) • Φ n (.inl i)) =
        (∑ i : ιEq, (-lam n i) • fderiv ℝ (P.eqCon i) (w n)) +
          (∑ k : ιₚ, if k ∈ MPCC.VerticalMPCC.indexZeroPos wStar then
            mu1 n k • MPCC.coordCLM (.inr (.inl k)) else 0) +
          (∑ k : ιₚ, if k ∈ MPCC.VerticalMPCC.indexPosZero wStar then
            mu2 n k • MPCC.coordCLM (.inr (.inr k)) else 0) := by
      rw [Fintype.sum_equiv (MPCC.VerticalMPCC.relaxedEqIdxEquiv wStar)
        (fun i ↦ cAct n (.inl i) • Φ n (.inl i))
        (fun s ↦ cAct n (.inl ((MPCC.VerticalMPCC.relaxedEqIdxEquiv wStar).symm s)) •
          Φ n (.inl ((MPCC.VerticalMPCC.relaxedEqIdxEquiv wStar).symm s))) fun _ ↦ by simp,
        Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [MPCC.VerticalMPCC.relaxedEqIdxEquiv_symm_inl,
        MPCC.VerticalMPCC.relaxedEqIdxEquiv_symm_inr_inl,
        MPCC.VerticalMPCC.relaxedEqIdxEquiv_symm_inr_inr, cAct, Φ, Sum.elim_inl]
      rw [sum_subtype_eq_dite (· ∈ MPCC.VerticalMPCC.indexZeroPos wStar)
            (fun k _ ↦ mu1 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k))),
          sum_subtype_eq_dite (· ∈ MPCC.VerticalMPCC.indexPosZero wStar)
            (fun k _ ↦ mu2 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k))), add_assoc]
      simp only [dite_eq_ite]
    have hineq_part : (∑ j : {j : MPCC.VerticalMPCC.RelaxedIneqIdx ι₀ ιₚ wStar //
            R.ineqCon j wStar = 0}, cAct n (.inr j) • Φ n (.inr j)) =
        (∑ j : ι₀, if MPCC.vecW0 wStar j = 0 then xi n j • MPCC.coordCLM (.inl j) else 0) +
          (∑ k : ιₚ, if k ∈ MPCC.VerticalMPCC.indexZeroZero wStar then
            mu1 n k • MPCC.coordCLM (.inr (.inl k)) else 0) +
          (∑ k : ιₚ, if k ∈ MPCC.VerticalMPCC.indexZeroZero wStar then
            mu2 n k • MPCC.coordCLM (.inr (.inr k)) else 0) := by
      rw [sum_subtype_eq_dite (fun j ↦ R.ineqCon j wStar = 0)
        (fun j hj ↦ cAct n (.inr ⟨j, hj⟩) • Φ n (.inr ⟨j, hj⟩))]
      refine (Fintype.sum_equiv (MPCC.VerticalMPCC.relaxedIneqIdxEquiv wStar) _
        (fun s ↦ match s with
          | .inl j => if MPCC.vecW0 wStar j = 0 then
              xi n j • MPCC.coordCLM (.inl j) else 0
          | .inr (.inl k) => if _ : MPCC.vecW1 wStar k.1 = 0 then
              mu1 n k.1 • MPCC.coordCLM (.inr (.inl k.1)) else 0
          | .inr (.inr k) => if _ : MPCC.vecW2 wStar k.1 = 0 then
              mu2 n k.1 • MPCC.coordCLM (.inr (.inr k.1)) else 0) ?_).trans ?_
      · rintro (j | k | k)
        · have heq : MPCC.VerticalMPCC.relaxedIneqIdxEquiv wStar (.w0Nonneg j) = .inl j := rfl
          have h0 : R.ineqCon (.w0Nonneg j) wStar = MPCC.vecW0 wStar j := rfl
          rw [heq]; dsimp only; split_ifs <;> first | rfl | (rw [h0] at *; contradiction)
        · have heq :
              MPCC.VerticalMPCC.relaxedIneqIdxEquiv (ι₀ := ι₀) wStar (.w1Nonneg k) =
                .inr (.inl k) := rfl
          have h0 : R.ineqCon (.w1Nonneg k) wStar = MPCC.vecW1 wStar k.1 := rfl
          rw [heq]; dsimp only; split_ifs <;> first | rfl | (rw [h0] at *; contradiction)
        · have heq :
              MPCC.VerticalMPCC.relaxedIneqIdxEquiv (ι₀ := ι₀) wStar (.w2Nonneg k) =
                .inr (.inr k) := rfl
          have h0 : R.ineqCon (.w2Nonneg k) wStar = MPCC.vecW2 wStar k.1 := rfl
          rw [heq]; dsimp only; split_ifs <;> first | rfl | (rw [h0] at *; contradiction)
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        dsimp only
        rw [sum_union_zero_ite (MPCC.VerticalMPCC.indexPosZero wStar)
              (MPCC.VerticalMPCC.indexZeroZero wStar)
              (fun k ↦ mu1 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k)))
              (fun k ↦ MPCC.vecW1 wStar k = 0) (fun k hk ↦ hk.1.ne') (fun k hk ↦ hk.1),
            sum_union_zero_ite (MPCC.VerticalMPCC.indexZeroPos wStar)
              (MPCC.VerticalMPCC.indexZeroZero wStar)
              (fun k ↦ mu2 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k)))
              (fun k ↦ MPCC.vecW2 wStar k = 0) (fun k hk ↦ hk.2.ne') (fun k hk ↦ hk.2), add_assoc]
    rw [heq_part, hineq_part]; dsimp only [rem]
    have hw0_all : (∑ j : ι₀, if MPCC.vecW0 wStar j = 0 then
          xi n j • MPCC.coordCLM (.inl j) else 0) +
        (∑ j : ι₀, if MPCC.vecW0 wStar j ≠ 0 then xi n j • MPCC.coordCLM (.inl j) else 0) =
        ∑ j : ι₀, xi n j • MPCC.coordCLM (ιₚ := ιₚ) (.inl j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp_all
    have hw1_all := sum_tri_partition_ite _ _ _ hpart.1 hpart.2.1 hpart.2.2.1 hpart.2.2.2
      (fun k ↦ mu1 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inl k)))
    have hw2_all := sum_tri_partition_ite _ _ _ hpart.1 hpart.2.1 hpart.2.2.1 hpart.2.2.2
      (fun k ↦ mu2 n k • MPCC.coordCLM (ι₀ := ι₀) (.inr (.inr k)))
    rw [← hw0_all, ← hw1_all, ← hw2_all]; abel
  let matM : ℕ → Matrix ActIdx ActIdx ℝ := fun n α β ↦ Φ n β (vDual α)
  let rhs : ℕ → ActIdx → ℝ := fun n α ↦ (fderiv ℝ P.obj (w n) - rem n) (vDual α)
  let rhsStar : ActIdx → ℝ := fun α ↦ fderiv ℝ P.obj wStar (vDual α)
  have hmat_eq : ∀ n, Matrix.mulVec (matM n) (cAct n) = rhs n := fun n ↦ by
    ext α; simp only [Matrix.mulVec, dotProduct, matM, rhs, sub_apply]
    have hev := DFunLike.congr_fun (hsum_act n) (vDual α)
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul] at hev
    rw [Finset.sum_congr rfl fun β (_ : β ∈ Finset.univ) ↦ mul_comm (Φ n β (vDual α)) (cAct n β)]
    linarith
  have hmat_lim : Tendsto matM atTop (𝓝 (1 : Matrix ActIdx ActIdx ℝ)) := by
    refine tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ ?_
    have h1 : Tendsto (fun n ↦ Φ n β (vDual α)) atTop (𝓝 (ΦStar β (vDual α))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (vDual α)).continuous.tendsto (ΦStar β)).comp (hΦ_lim β)
    rwa [hvDual α β, show (if β = α then (1 : ℝ) else 0) = (1 : Matrix ActIdx ActIdx ℝ) α β by
      rw [Matrix.one_apply]; simp [eq_comm]] at h1
  have hrhs_lim : Tendsto rhs atTop (𝓝 rhsStar) := tendsto_pi_nhds.mpr fun α ↦
    ((ContinuousLinearMap.apply ℝ ℝ (vDual α)).continuous.tendsto _).comp
      (by simpa using ((hObj.continuousAt_fderiv one_ne_zero).tendsto.comp hw).sub hrem_lim)
  have hdet_lim : Tendsto (fun n ↦ Matrix.det (matM n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_id.matrix_det.tendsto (1 : Matrix ActIdx ActIdx ℝ)).comp hmat_lim
  have hadj_lim : Tendsto (fun n ↦ Matrix.adjugate (matM n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_id.matrix_adjugate.tendsto (1 : Matrix ActIdx ActIdx ℝ)).comp hmat_lim
  have hcAct_lim : Tendsto cAct atTop (𝓝 rhsStar) := by
    have hev : cAct =ᶠ[atTop] fun n ↦
        (Matrix.det (matM n))⁻¹ • Matrix.mulVec (Matrix.adjugate (matM n)) (rhs n) := by
      filter_upwards [hdet_lim.eventually (eventually_ne_nhds one_ne_zero)] with n hdet_ne
      calc cAct n = Matrix.mulVec ((matM n)⁻¹ * matM n) (cAct n) := by
              rw [Matrix.nonsing_inv_mul (matM n) (isUnit_iff_ne_zero.mpr hdet_ne),
                Matrix.one_mulVec]
        _ = Matrix.mulVec (matM n)⁻¹ (rhs n) := by rw [← Matrix.mulVec_mulVec, hmat_eq n]
        _ = (Matrix.det (matM n))⁻¹ • Matrix.mulVec (Matrix.adjugate (matM n)) (rhs n) := by
            rw [Matrix.inv_def, Matrix.smul_mulVec]; simp [Ring.inverse, hdet_ne]
    rw [tendsto_congr' hev, tendsto_pi_nhds]; intro α
    have hmul_lim : Tendsto (fun n ↦ ∑ β : ActIdx, Matrix.adjugate (matM n) α β * rhs n β)
        atTop (𝓝 (rhsStar α)) := by
      simpa [Matrix.one_apply] using tendsto_finsetSum Finset.univ fun β _ ↦
        (((continuous_id.matrix_elem α β).tendsto 1).comp hadj_lim).mul
          (((continuous_apply β).tendsto rhsStar).comp hrhs_lim)
    simpa [Matrix.mulVec, dotProduct] using (by simpa using hdet_lim.inv₀ one_ne_zero :
      Tendsto (fun n ↦ (Matrix.det (matM n))⁻¹) atTop (𝓝 1)).mul hmul_lim
  let eqStar : MPCC.VerticalMPCC.RelaxedEqIdx ι₀ ιₚ ιEq wStar → ℝ := fun i ↦ rhsStar (.inl i)
  let inStar : MPCC.VerticalMPCC.RelaxedIneqIdx ι₀ ιₚ wStar → ℝ := fun j ↦
    if hj : R.ineqCon j wStar = 0 then rhsStar (.inr ⟨j, hj⟩) else 0
  rw [P.isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP hwStar]
  refine ⟨eqStar, inStar, P.isFeasible_relaxedNLP hwStar, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : R.ineqCon j wStar = 0
    · simp only [inStar, hj, ↓reduceDIte]
      have hcj := tendsto_pi_nhds.mp hcAct_lim (.inr ⟨j, hj⟩)
      rcases j with j₀ | ⟨k, hk | hk⟩ | ⟨k, hk | hk⟩
      · exact ge_of_tendsto hcj (Eventually.of_forall fun n ↦ ((hkkt n).2.2.2.2.1 j₀).2.1)
      · exact absurd hj hk.1.ne'
      · have hw2_0 : Tendsto (fun n ↦ MPCC.vecW2 (w n) k) atTop (𝓝 0) := by
          have ht := hw2_t k; rwa [show MPCC.vecW2 wStar k = 0 from hk.2] at ht
        exact ge_of_tendsto (by simpa [cAct, mu1] using hcj.add (hprod_zero hw2_0))
          (Eventually.of_forall fun n ↦ ((hkkt n).2.2.2.2.2.2.1 k).2.1)
      · exact absurd hj hk.2.ne'
      · have hw1_0 : Tendsto (fun n ↦ MPCC.vecW1 (w n) k) atTop (𝓝 0) := by
          have ht := hw1_t k; rwa [show MPCC.vecW1 wStar k = 0 from hk.1] at ht
        exact ge_of_tendsto (by simpa [cAct, mu2] using hcj.add (hprod_zero hw1_0))
          (Eventually.of_forall fun n ↦ ((hkkt n).2.2.2.2.2.2.2 k).2.1)
    · simp [inStar, hj]
  · intro j; by_cases hj : R.ineqCon j wStar = 0 <;> [rw [hj, mul_zero]; simp [inStar, hj]]
  · have hact_sum :
        (∑ j : MPCC.VerticalMPCC.RelaxedIneqIdx ι₀ ιₚ wStar,
            inStar j • fderiv ℝ (R.ineqCon j) wStar) =
          ∑ j : {j : MPCC.VerticalMPCC.RelaxedIneqIdx ι₀ ιₚ wStar // R.ineqCon j wStar = 0},
            rhsStar (.inr j) • fderiv ℝ (R.ineqCon j.1) wStar := by
      rw [sum_subtype_eq_dite (fun j ↦ R.ineqCon j wStar = 0)
        (fun j hj ↦ rhsStar (.inr ⟨j, hj⟩) • fderiv ℝ (R.ineqCon j) wStar)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : R.ineqCon j wStar = 0 <;> simp [inStar, hj]
    rw [hact_sum]
    have hcomb_star : (∑ i, eqStar i • fderiv ℝ (R.eqCon i) wStar) +
        (∑ j : {j // R.ineqCon j wStar = 0}, rhsStar (.inr j) • fderiv ℝ (R.ineqCon j.1) wStar) =
        ∑ β : ActIdx, rhsStar β • ΦStar β := by rw [Fintype.sum_sum_type]; rfl
    have heq_fderiv := tendsto_nhds_unique
      (by simpa using (tendsto_finsetSum Finset.univ fun β _ ↦
        (((continuous_apply β).tendsto rhsStar).comp hcAct_lim).smul (hΦ_lim β)).add hrem_lim)
      (((hObj.continuousAt_fderiv one_ne_zero).tendsto.comp hw).congr'
        (Eventually.of_forall fun n ↦ (hsum_act n).symm))
    have hR_obj : R.obj = P.obj := rfl
    rw [hR_obj, sub_sub, hcomb_star, heq_fderiv, sub_self]

/-- **Strong stationarity of ALM/NCL limit points under `HasMPCCLICQ` and a bounded subsequence of
`ν₀` (Izmailov–Solodov–Uskov, `arxiv.tex` lines 629–632)**:
let `w n → wStar` be primal iterates of NCL subproblem KKT points `(w n, r n, t n)` with
`P.IsFeasible wStar`, `ContDiffAt ℝ 1 P.obj wStar`, `∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar`,
`P.HasMPCCLICQ wStar`, and a bounded subsequence `‖nu0 (φ n)‖ ≤ M` for some strictly monotone
`φ : ℕ → ℕ`. Then `P.IsStronglyStationary wStar`. -/
theorem isStronglyStationary_of_tendsto_subproblemKKT_bounded_subseq_hasMPCCLICQ
    (P : MPCC.VerticalMPCC ι₀ ιₚ ιEq)
    {lamBar : ℕ → ιEq → ℝ} {nu0Bar : ℕ → ιₚ → ℝ} {ρ : ℕ → ℝ}
    {w : ℕ → MPCC.VarSpace ι₀ ιₚ} {r : ℕ → ιEq → ℝ} {t : ℕ → ιₚ → ℝ}
    {lam : ℕ → ιEq → ℝ} {xi : ℕ → ι₀ → ℝ} {nu1 nu2 nu0 : ℕ → ιₚ → ℝ}
    {wStar : MPCC.VarSpace ι₀ ιₚ} {M : ℝ}
    (hwStar : P.IsFeasible wStar) (hObj : ContDiffAt ℝ 1 P.obj wStar)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar) (hlicq : P.HasMPCCLICQ wStar)
    (hkkt : ∀ n, IsSubproblemKKT P (lamBar n) (nu0Bar n) (ρ n)
      (w n) (r n) (t n) (lam n) (xi n) (nu1 n) (nu2 n) (nu0 n))
    (hw : Tendsto w atTop (𝓝 wStar))
    (hnu0_subseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ‖nu0 (φ n)‖ ≤ M) :
    P.IsStronglyStationary wStar := by
  obtain ⟨φ, hφ_mono, hφ_bdd⟩ := hnu0_subseq
  exact isStronglyStationary_of_tendsto_subproblemKKT_hasMPCCLICQ P hwStar hObj hEq hlicq
    (fun n ↦ hkkt (φ n)) (hw.comp hφ_mono.tendsto_atTop) hφ_bdd

/-- **Counterexample to omitting inequality multipliers in the NCL subproblem KKT `w`-stationarity
equation on non-degenerate dimensions `(ι₀ = Fin 2, ιₚ = Fin 1, ιEq = Fin 1)`**:
Consider `min w₀ 0` subject to `w₀ 1 - 1 = 0`, `w₀ ≥ 0`, `0 ≤ w₁ ⊥ w₂ ≥ 0` with `ρ = 1`,
`lamBar = 0`, `nu0Bar = 0`. At a global minimizer `w = ((0, 1), 0, 0)`, `r = 0`, `t = 0`:
- `(subproblemNLP P 0 0 1).HasLICQ (w, 0, 0)` holds,
- `IsSubproblemKKT` holds with `lam = 0, xi = (1, 0), nu1 = 0, nu2 = 0, nu0 = 0`,
- yet `fderiv ℝ P.obj w + ∑ i, lam' i • fderiv ℝ (P.eqCon i) w ≠ 0` for every `lam'`. -/
theorem exists_nclSubproblem_globalMin_not_printed_kkt :
    ∃ (P : MPCC.VerticalMPCC (Fin 2) (Fin 1) (Fin 1)) (w : MPCC.VarSpace (Fin 2) (Fin 1)),
      IsSubproblemFeasible P w 0 0 ∧
      (∀ w' r' t', IsSubproblemFeasible P w' r' t' →
        nclObjective P 0 0 1 w 0 0 ≤ nclObjective P 0 0 1 w' r' t') ∧
      IsSubproblemKKT P 0 0 1 w 0 0 0 ![1, 0] 0 0 0 ∧
      (subproblemNLP P 0 0 1).HasLICQ (w, 0, 0) ∧
      ∀ lam' : Fin 1 → ℝ,
        fderiv ℝ P.obj w + (∑ i : Fin 1, lam' i • fderiv ℝ (P.eqCon i) w) ≠ 0 := by
  let P : MPCC.VerticalMPCC (Fin 2) (Fin 1) (Fin 1) :=
    { obj := fun w ↦ MPCC.vecW0 w 0, eqCon := fun _ w ↦ MPCC.vecW0 w 1 - 1 }
  let w : MPCC.VarSpace (Fin 2) (Fin 1) := MPCC.mkVar ![0, 1] ![0] ![0]
  have hf : fderiv ℝ P.obj w = MPCC.coordCLM (.inl 0) :=
    (MPCC.hasFDerivAt_coord (.inl 0) w).fderiv
  refine ⟨P, w, ⟨fun i ↦ by fin_cases i; simp [P, w], fun k ↦ by fin_cases k; simp [w],
    fun j ↦ by fin_cases j <;> simp [w], fun k ↦ by fin_cases k; simp [w],
    fun k ↦ by fin_cases k; simp [w]⟩, ?_, ?_, ?_, ?_⟩
  · intro w' r' t' hfeas'
    rw [nclObjective_def, nclObjective_def]; simp only [zero_dotProduct, add_zero]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((r' ⬝ᵥ r') + (t' ⬝ᵥ t')) :=
      mul_nonneg (by norm_num) (feasibilityObjective_nonneg r' t')
    linarith [hfeas'.2.2.1 0, show P.obj w = 0 by simp [P, w],
      show P.obj w' = MPCC.vecW0 w' 0 from rfl]
  · refine ⟨by rw [hf]; ext d; simp [Fin.sum_univ_two], fun _ ↦ by simp, fun _ ↦ by simp,
      fun i ↦ by fin_cases i; simp [P, w],
      fun j ↦ by fin_cases j <;> simp [SCOPF.complements_iff, w],
      fun k ↦ by fin_cases k; simp [SCOPF.complements_iff, w],
      fun k ↦ by fin_cases k; simp [SCOPF.complements_iff, w],
      fun k ↦ by fin_cases k; simp [SCOPF.complements_iff, w]⟩
  · let z : SubproblemSpace (Fin 2) (Fin 1) (Fin 1) := (w, 0, 0)
    let fstW := subFstW (Fin 2) (Fin 1) (Fin 1)
    let projR := subProjR (Fin 2) (Fin 1) (Fin 1) 0
    let projT := subProjT (Fin 2) (Fin 1) (Fin 1) 0
    have hfd_eq : fderiv ℝ ((subproblemNLP P 0 0 1).eqCon 0) z =
        (MPCC.coordCLM (.inl 1)).comp fstW - projR := by
      have h1 : HasFDerivAt ((subproblemNLP P 0 0 1).eqCon 0)
          ((MPCC.coordCLM (.inl 1)).comp fstW - projR) z :=
        ((((MPCC.coordCLM (.inl 1)).comp fstW).hasFDerivAt (x := z)).sub_const 1).sub
          (projR.hasFDerivAt (x := z))
      exact h1.fderiv
    have hfd_c : ∀ c, fderiv ℝ (fun v : SubproblemSpace (Fin 2) (Fin 1) (Fin 1) ↦
        MPCC.coordCLM c v.1) z = (MPCC.coordCLM c).comp fstW :=
      fun c ↦ (((MPCC.coordCLM c).comp fstW).hasFDerivAt (x := z)).fderiv
    have hfd_t : fderiv ℝ ((subproblemNLP P 0 0 1).ineqCon (.inr (.inr (.inr 0)))) z = projT := by
      have hp := (((MPCC.coordCLM (.inr (.inl 0))).comp fstW).hasFDerivAt (x := z)).mul
        (((MPCC.coordCLM (.inr (.inr 0))).comp fstW).hasFDerivAt (x := z))
      have h0 : (MPCC.coordCLM (.inr (.inl (0 : Fin 1)))).comp fstW z •
            ((MPCC.coordCLM (.inr (.inr (0 : Fin 1)))).comp fstW) +
          (MPCC.coordCLM (.inr (.inr (0 : Fin 1)))).comp fstW z •
            ((MPCC.coordCLM (.inr (.inl (0 : Fin 1)))).comp fstW) = 0 := by
        simp [z, fstW, subFstW, w]
      rw [h0] at hp
      have h1 : HasFDerivAt ((subproblemNLP P 0 0 1).ineqCon (.inr (.inr (.inr 0))))
          (projT - 0) z := by
        convert (projT.hasFDerivAt (x := z)).sub hp
        rfl
      rw [sub_zero] at h1
      exact h1.fderiv
    rw [(subproblemNLP P 0 0 1).hasLICQ_iff_forall_sum_eq_zero z]
    intro μ lamIneq hinact hsum
    have hlam1 : lamIneq (.inl 1) = 0 :=
      hinact (.inl 1) (by
        simp [Optimization.NonlinearProgram.mem_activeSet_iff, subproblemNLP_ineqCon_w0, z, w])
    have heval : ∀ d : SubproblemSpace (Fin 2) (Fin 1) (Fin 1),
        (μ 0 • ((MPCC.coordCLM (.inl 1)).comp fstW - projR) +
          (lamIneq (.inl 0) • ((MPCC.coordCLM (.inl 0)).comp fstW) +
           lamIneq (.inr (.inl 0)) • ((MPCC.coordCLM (.inr (.inl 0))).comp fstW) +
           lamIneq (.inr (.inr (.inl 0))) • ((MPCC.coordCLM (.inr (.inr 0))).comp fstW) +
           lamIneq (.inr (.inr (.inr 0))) • projT)) d = 0 := fun d ↦ by
      have hd := DFunLike.congr_fun hsum d
      simp only [Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_two,
        hfd_eq, hfd_t, hlam1, zero_smul, add_zero] at hd
      have hc0 : fderiv ℝ ((subproblemNLP P 0 0 1).ineqCon (.inl 0)) z =
          (MPCC.coordCLM (.inl 0)).comp fstW := hfd_c (.inl 0)
      have hc1 : fderiv ℝ ((subproblemNLP P 0 0 1).ineqCon (.inr (.inl 0))) z =
          (MPCC.coordCLM (.inr (.inl 0))).comp fstW := hfd_c (.inr (.inl 0))
      have hc2 : fderiv ℝ ((subproblemNLP P 0 0 1).ineqCon (.inr (.inr (.inl 0)))) z =
          (MPCC.coordCLM (.inr (.inr 0))).comp fstW := hfd_c (.inr (.inr 0))
      rw [hc0, hc1, hc2] at hd
      simpa only [add_assoc, zero_apply] using hd
    refine ⟨funext fun i ↦ by
      fin_cases i
      simpa [fstW, projR, projT, subFstW, subProjR, subProjT] using heval (0, fun _ ↦ 1, 0),
      funext fun j ↦ ?_⟩
    rcases j with j | k | k | k
    · fin_cases j
      · simpa [fstW, projR, projT, subFstW, subProjR, subProjT]
          using heval (MPCC.mkVar ![1, 0] ![0] ![0], 0, 0)
      · exact hlam1
    · fin_cases k; simpa [fstW, projR, projT, subFstW, subProjR, subProjT]
        using heval (MPCC.mkVar ![0, 0] ![1] ![0], 0, 0)
    · fin_cases k; simpa [fstW, projR, projT, subFstW, subProjR, subProjT]
        using heval (MPCC.mkVar ![0, 0] ![0] ![1], 0, 0)
    · fin_cases k; simpa [fstW, projR, projT, subFstW, subProjR, subProjT]
        using heval (0, 0, fun _ ↦ 1)
  · intro lam' h0
    have hfeq : ∀ i : Fin 1, fderiv ℝ (P.eqCon i) w = MPCC.coordCLM (.inl 1) := fun i ↦ by
      fin_cases i; exact ((MPCC.hasFDerivAt_coord (.inl 1) w).sub_const 1).fderiv
    rw [hf] at h0; simp_rw [hfeq] at h0
    simpa using DFunLike.congr_fun h0 (MPCC.mkVar ![1, 0] ![0] ![0])

end SubproblemKKT

/-! ### 2. Central-Path Barrier Complementarity Limit -/

section BarrierLimit

/-- Barrier-perturbed interior-point complementarity conditions at parameter `μ` with slack
`s = t - W₁ W₂ e`: `w₀, ξ, s, ν₀, w₁, ν₁, w₂, ν₂ > 0` and
`w₀ ∘ ξ = s ∘ ν₀ = w₁ ∘ ν₁ = w₂ ∘ ν₂ = μ e`. -/
def IsBarrierComplementarity {ι₀ ιₚ : Type*} (μ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (s : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) : Prop :=
  (∀ j, 0 < MPCC.vecW0 w j ∧ 0 < xi j ∧ MPCC.vecW0 w j * xi j = μ) ∧
    (∀ k, 0 < s k ∧ 0 < nu0 k ∧ s k * nu0 k = μ) ∧
    (∀ k, 0 < MPCC.vecW1 w k ∧ 0 < nu1 k ∧ MPCC.vecW1 w k * nu1 k = μ) ∧
    (∀ k, 0 < MPCC.vecW2 w k ∧ 0 < nu2 k ∧ MPCC.vecW2 w k * nu2 k = μ)

/-- Definitional unfolding of `NCL.IsBarrierComplementarity`. -/
theorem isBarrierComplementarity_def {ι₀ ιₚ : Type*} (μ : ℝ)
    (w : MPCC.VarSpace ι₀ ιₚ) (s : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) :
    IsBarrierComplementarity μ w s xi nu0 nu1 nu2 =
      ((∀ j, 0 < MPCC.vecW0 w j ∧ 0 < xi j ∧ MPCC.vecW0 w j * xi j = μ) ∧
        (∀ k, 0 < s k ∧ 0 < nu0 k ∧ s k * nu0 k = μ) ∧
        (∀ k, 0 < MPCC.vecW1 w k ∧ 0 < nu1 k ∧ MPCC.vecW1 w k * nu1 k = μ) ∧
        (∀ k, 0 < MPCC.vecW2 w k ∧ 0 < nu2 k ∧ MPCC.vecW2 w k * nu2 k = μ)) := rfl

/-- Central-path complementarity limit as `μ → 0`: any limit point of interior-point iterates
satisfying `IsBarrierComplementarity (μ n)` satisfies all four complementarity conditions. -/
theorem tendsto_complements_of_barrierComplementarity {ι₀ ιₚ : Type*} [Finite ι₀] [Finite ιₚ]
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    {w : ℕ → MPCC.VarSpace ι₀ ιₚ} {s : ℕ → ιₚ → ℝ} {xi : ℕ → ι₀ → ℝ} {nu0 nu1 nu2 : ℕ → ιₚ → ℝ}
    {wStar : MPCC.VarSpace ι₀ ιₚ} {sStar : ιₚ → ℝ} {xiStar : ι₀ → ℝ}
    {nu0Star nu1Star nu2Star : ιₚ → ℝ}
    (hbar : ∀ n, IsBarrierComplementarity (μ n) (w n) (s n) (xi n) (nu0 n) (nu1 n) (nu2 n))
    (hw : Tendsto w atTop (𝓝 wStar)) (hs : Tendsto s atTop (𝓝 sStar))
    (hxi : Tendsto xi atTop (𝓝 xiStar)) (hnu0 : Tendsto nu0 atTop (𝓝 nu0Star))
    (hnu1 : Tendsto nu1 atTop (𝓝 nu1Star)) (hnu2 : Tendsto nu2 atTop (𝓝 nu2Star)) :
    SCOPF.VecComplements (MPCC.vecW0 wStar) xiStar ∧ SCOPF.VecComplements sStar nu0Star ∧
      SCOPF.VecComplements (MPCC.vecW1 wStar) nu1Star ∧
      SCOPF.VecComplements (MPCC.vecW2 wStar) nu2Star := by
  let _ := Fintype.ofFinite ι₀; let _ := Fintype.ofFinite ιₚ
  have hlim : ∀ {a b : ℕ → ℝ} {aStar bStar : ℝ}, (∀ n, 0 < a n ∧ 0 < b n ∧ a n * b n = μ n) →
      Tendsto a atTop (𝓝 aStar) → Tendsto b atTop (𝓝 bStar) → SCOPF.Complements aStar bStar :=
    fun hab ha hb ↦ ⟨ge_of_tendsto ha (Eventually.of_forall fun n ↦ (hab n).1.le),
      ge_of_tendsto hb (Eventually.of_forall fun n ↦ (hab n).2.1.le),
      tendsto_nhds_unique (ha.mul hb) (by simpa only [funext fun n ↦ (hab n).2.2] using hμ)⟩
  exact ⟨fun j ↦ hlim (fun n ↦ (hbar n).1 j)
      (((MPCC.coordCLM (.inl j)).continuous.tendsto wStar).comp hw)
      ((continuous_apply j).continuousAt.tendsto.comp hxi),
    fun k ↦ hlim (fun n ↦ (hbar n).2.1 k) ((continuous_apply k).continuousAt.tendsto.comp hs)
      ((continuous_apply k).continuousAt.tendsto.comp hnu0),
    fun k ↦ hlim (fun n ↦ (hbar n).2.2.1 k)
      (((MPCC.coordCLM (.inr (.inl k))).continuous.tendsto wStar).comp hw)
      ((continuous_apply k).continuousAt.tendsto.comp hnu1),
    fun k ↦ hlim (fun n ↦ (hbar n).2.2.2 k)
      (((MPCC.coordCLM (.inr (.inr k))).continuous.tendsto wStar).comp hw)
      ((continuous_apply k).continuousAt.tendsto.comp hnu2)⟩

end BarrierLimit

end NCL

end Papers.arxiv_2510_13333
