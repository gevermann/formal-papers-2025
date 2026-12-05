/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson E. Schwertner, Francisco N. C.
   Sobral, "A derivative-free trust-region approach for Low Order-Value Optimization problems",
   arXiv:2511.20783, https://arxiv.org/abs/2511.20783. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions, Standing Assumptions, and Algorithm 1 for Derivative-Free LOVO

Formalizes Section 1–2 and the iteration-classification sets of Section 4 of
Schwertner and Sobral (*A derivative-free trust-region approach for Low Order-Value Optimization
problems*, `arXiv:2511.20783v2`), including:

- LOVO objective `fmin`, active index set `Imin`, and projected-gradient stationarity measure
  `modelStat` using canonical `Optimization.metricProj`.
- Algorithm 1 parameters (`LowderParams`), LOVO problem data (`LovoProblem`), full execution
  trace (`LowderRun`) with criticality, step-acceptance, `Γ`-counter reset, radii adjustment,
  and radii update phases.
- Standing Assumptions 2.2–2.5 (`LovoAssumptions`).
- Iteration invariants (`0 < δ_k ≤ Δ_k`, `x_k ∈ Ω`, `idx_k ∈ Imin x_k`, nonincreasing
  `fmin (x k)`).
- Section 4 index finsets (`critFinset`, `unsuccFinset`, `accAdjFinset`, `accNonAdjFinset`,
  `succAdjFinset`, `succNonAdjFinset`, `succFinset`, `redFinset`, `nonSuccFinset`) and
  constants (`κ_H`, `c₁`, `c₂`, `Δ_min`).
-/

public section

open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2511_20783

section Objective

variable {n r : ℕ} [NeZero r]

/-- Pointwise minimum `f_{min}(x) = min_{i ∈ Fin r} f_i(x)` for the LOVO objective. -/
@[expose] def fmin (f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i x)

lemma fmin_def (f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fmin f x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i x) := rfl

/-- Active index set `I_{min}(x) = { i ∈ Fin r | f_i(x) = f_{min}(x) }`. -/
@[expose] def Imin (f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Fin r) :=
  { i | f i x = fmin f x }

lemma Imin_def (f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Imin f x = { i | f i x = fmin f x } := rfl

@[simp] lemma mem_Imin_iff {f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin r} :
    i ∈ Imin f x ↔ f i x = fmin f x := Iff.rfl

@[simp] lemma fmin_le (f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) : fmin f x ≤ f i x :=
  Finset.inf'_le (fun j ↦ f j x) (Finset.mem_univ i)

theorem exists_fmin_eq (f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ∃ i : Fin r, f i x = fmin f x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ f i x)
  exact ⟨i, hi.symm⟩

theorem Imin_nonempty (f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (Imin f x).Nonempty :=
  exists_fmin_eq f x

theorem fmin_le_of_forall {f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} (h : ∀ i : Fin r, c ≤ f i x) :
    c ≤ fmin f x :=
  (Finset.le_inf'_iff Finset.univ_nonempty (fun i ↦ f i x)).mpr fun i _ ↦ h i

omit [NeZero r] in
private lemma continuous_finset_inf' {f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i : Fin r, Continuous (f i)) (s : Finset (Fin r)) (hs : s.Nonempty) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd rfl (Finset.Nonempty.ne_empty hs)
  | @insert a t hat ih =>
      by_cases ht : t.Nonempty
      · have heq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
            fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) :=
          funext fun x ↦ Finset.inf'_insert (f := fun i ↦ f i x) ht
        rw [heq]; exact (hf a).min (ih ht)
      · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        have heq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) = f a := by
          funext x; subst hte; simp
        rw [heq]; exact hf a

theorem continuous_fmin {f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fmin f) := by
  have heq : fmin f = fun x ↦ (Finset.univ : Finset (Fin r)).inf'
      Finset.univ_nonempty (fun i ↦ f i x) := rfl
  rw [heq]
  exact continuous_finset_inf' hf Finset.univ Finset.univ_nonempty

/-- Projected-gradient stationarity measure `‖P_Ω(x - g) - x‖`. -/
@[expose] noncomputable def modelStat (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖Optimization.metricProj Ω (x - g) - x‖

lemma modelStat_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x g : EuclideanSpace ℝ (Fin n)) :
    modelStat Ω x g = ‖Optimization.metricProj Ω (x - g) - x‖ := rfl

lemma modelStat_nonneg (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x g : EuclideanSpace ℝ (Fin n)) : 0 ≤ modelStat Ω x g := norm_nonneg _

theorem abs_modelStat_sub_le (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x g₁ g₂ : EuclideanSpace ℝ (Fin n)) :
    |modelStat Ω x g₁ - modelStat Ω x g₂| ≤ ‖g₁ - g₂‖ := by
  have h1 : |modelStat Ω x g₁ - modelStat Ω x g₂| ≤
      ‖(Optimization.metricProj Ω (x - g₁) - x) -
        (Optimization.metricProj Ω (x - g₂) - x)‖ :=
    abs_norm_sub_norm_le _ _
  have h2 : (Optimization.metricProj Ω (x - g₁) - x) -
      (Optimization.metricProj Ω (x - g₂) - x) =
      Optimization.metricProj Ω (x - g₁) - Optimization.metricProj Ω (x - g₂) := by abel
  have h3 := (Optimization.lipschitzWith_one_metricProj Ω).norm_sub_le (x - g₁) (x - g₂)
  rw [NNReal.coe_one, one_mul, show (x - g₁) - (x - g₂) = g₂ - g₁ by abel,
    norm_sub_rev g₂ g₁] at h3
  rw [h2] at h1
  exact h1.trans h3

theorem continuous_modelStat (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : Continuous g) :
    Continuous (fun x ↦ modelStat Ω x (g x)) := by
  refine Continuous.norm ?_
  exact ((Optimization.continuous_metricProj Ω).comp (continuous_id.sub hg)).sub continuous_id

end Objective

/-- Problem data for the constrained LOVO problem `min_{x ∈ Ω} f_{min}(x)`. -/
structure LovoProblem (n r : ℕ) [NeZero r] where
  /-- Closed convex nonempty feasible set `Ω ⊆ ℝⁿ`. -/
  Ω : Set (EuclideanSpace ℝ (Fin n))
  /-- Nonemptiness of `Ω`. -/
  Ω_nonempty : Ω.Nonempty
  /-- Closedness of `Ω`. -/
  Ω_closed : IsClosed Ω
  /-- Convexity of `Ω`. -/
  Ω_convex : Convex ℝ Ω
  /-- Component objective functions `f_i : ℝⁿ → ℝ`. -/
  f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ

/-- Parameters for the derivative-free LOVO trust-region algorithm. -/
structure LowderParams where
  /-- Criticality proportionality constant `β > 0`. -/
  β : ℝ
  /-- Initial sample-region radius `δ₀ > 0`. -/
  δ₀ : ℝ
  /-- Initial trust-region radius `Δ₀ ≥ δ₀`. -/
  Δ₀ : ℝ
  /-- Contraction factors `0 < τ₁ ≤ τ₂ < 1`. -/
  τ₁ : ℝ
  /-- Upper criticality contraction factor `τ₂ < 1`. -/
  τ₂ : ℝ
  /-- Standard expansion factor `τ₃ ≥ 1`. -/
  τ₃ : ℝ
  /-- Index-swap adjustment expansion factor `τ₄ ≥ τ₃`. -/
  τ₄ : ℝ
  /-- Step acceptance threshold `0 ≤ η < η₁`. -/
  η : ℝ
  /-- Successful step threshold `η₁ ∈ (0, 1)`. -/
  η₁ : ℝ
  /-- Very successful step threshold `η₂ ≥ η₁`. -/
  η₂ : ℝ
  /-- Index-swap radius adjustment cap `Γ_max ≥ 1`. -/
  Γ_max : ℕ
  β_pos : 0 < β
  δ₀_pos : 0 < δ₀
  δ₀_le_Δ₀ : δ₀ ≤ Δ₀
  τ₁_pos : 0 < τ₁
  τ₁_le_τ₂ : τ₁ ≤ τ₂
  τ₂_lt_one : τ₂ < 1
  one_le_τ₃ : 1 ≤ τ₃
  τ₃_le_τ₄ : τ₃ ≤ τ₄
  η_nonneg : 0 ≤ η
  η_lt_η₁ : η < η₁
  η₁_lt_one : η₁ < 1
  η₁_le_η₂ : η₁ ≤ η₂
  Γ_max_pos : 1 ≤ Γ_max

/-- An execution trace of the derivative-free LOVO trust-region algorithm on a LOVO problem `P`
with parameters `params`, capturing criticality, subproblem step, relative reduction `ρ_k`, step
acceptance, `Γ` reset, radii adjustment (`Γ ≤ Γ_max`), and radii update. -/
structure LowderRun {n r : ℕ} [NeZero r] (P : LovoProblem n r) (params : LowderParams) where
  /-- Sequence of iterates `x_k ∈ Ω`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Active component index `i_k ∈ I_{min}(x_k)`. -/
  idx : ℕ → Fin r
  /-- Sample-region radius `δ_k`. -/
  δ : ℕ → ℝ
  /-- Trust-region radius `Δ_k`. -/
  Δ : ℕ → ℝ
  /-- Consecutive acceptable index-swap adjustment counter `Γ`. -/
  Γ : ℕ → ℕ
  /-- Constant term `b_k` of quadratic model `m_k`. -/
  b : ℕ → ℝ
  /-- Linear gradient term `g_k` of quadratic model `m_k`. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Hessian operator `H_k` of quadratic model `m_k`. -/
  H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  /-- Symmetry of `H_k`. -/
  H_symm : ∀ k u v, ⟪H k u, v⟫_ℝ = ⟪u, H k v⟫_ℝ
  /-- Trial step `d_k`. -/
  d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Relative reduction ratio `ρ_k`. -/
  ρ : ℕ → ℝ
  x_zero_mem : x 0 ∈ P.Ω
  idx_zero_mem : idx 0 ∈ Imin P.f (x 0)
  δ_zero : δ 0 = params.δ₀
  Δ_zero : Δ 0 = params.Δ₀
  Γ_zero : Γ 0 = 0
  step_criticality : ∀ k,
    δ k > params.β * modelStat P.Ω (x k) (g k) →
      x (k + 1) = x k ∧
      idx (k + 1) = idx k ∧
      ρ k = 0 ∧
      d k = 0 ∧
      δ (k + 1) = params.τ₁ * δ k ∧
      params.τ₁ * Δ k ≤ Δ (k + 1) ∧
      Δ (k + 1) ≤ params.τ₂ * Δ k ∧
      Γ (k + 1) = Γ k
  step_noncriticality : ∀ k,
    δ k ≤ params.β * modelStat P.Ω (x k) (g k) →
      x k + d k ∈ P.Ω ∧
      ‖d k‖ ≤ Δ k ∧
      ρ k = (fmin P.f (x k) - fmin P.f (x k + d k)) /
        (Optimization.quadraticModel (b k) (g k) (H k) (x k) (x k) -
          Optimization.quadraticModel (b k) (g k) (H k) (x k) (x k + d k)) ∧
      (if params.η ≤ ρ k then
        x (k + 1) = x k + d k ∧ idx (k + 1) ∈ Imin P.f (x (k + 1))
      else
        x (k + 1) = x k ∧ idx (k + 1) = idx k) ∧
      let Γ_mid := if params.η₁ ≤ ρ k then 0 else Γ k
      if params.η ≤ ρ k ∧ idx (k + 1) ≠ idx k ∧ Γ_mid ≤ params.Γ_max then
        δ (k + 1) = params.τ₄ * δ k ∧
        Δ (k + 1) = params.τ₄ * Δ k ∧
        Γ (k + 1) = Γ_mid + 1
      else
        Γ (k + 1) = Γ_mid ∧
        if ρ k < params.η₁ then
          δ (k + 1) = params.τ₁ * δ k ∧ Δ (k + 1) = params.τ₁ * Δ k
        else if params.η₂ < ρ k ∧ ‖d k‖ = Δ k then
          δ (k + 1) = params.τ₃ * δ k ∧ Δ (k + 1) = params.τ₃ * Δ k
        else
          δ (k + 1) = δ k ∧ Δ (k + 1) = Δ k

section RunConvenience

variable {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}

/-- Quadratic model `m_k` at iteration `k`. -/
@[expose] noncomputable def LowderRun.model (run : LowderRun P params) (k : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.quadraticModel (run.b k) (run.g k) (run.H k) (run.x k) y

lemma LowderRun.model_def (run : LowderRun P params) (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    run.model k y =
      Optimization.quadraticModel (run.b k) (run.g k) (run.H k) (run.x k) y := rfl

/-- Model stationarity measure `π_k = ‖P_Ω(x_k - g_k) - x_k‖`. -/
@[expose] noncomputable def LowderRun.π (run : LowderRun P params) (k : ℕ) : ℝ :=
  modelStat P.Ω (run.x k) (run.g k)

lemma LowderRun.π_def (run : LowderRun P params) (k : ℕ) :
    run.π k = modelStat P.Ω (run.x k) (run.g k) := rfl

lemma LowderRun.π_nonneg (run : LowderRun P params) (k : ℕ) : 0 ≤ run.π k :=
  modelStat_nonneg P.Ω (run.x k) (run.g k)

/-- Component objective stationarity measure `π_k^f = ‖P_Ω(x_k - ∇ f_{i_k}(x_k)) - x_k‖`. -/
@[expose] noncomputable def LowderRun.πf (run : LowderRun P params) (k : ℕ) : ℝ :=
  modelStat P.Ω (run.x k) (∇ (P.f (run.idx k)) (run.x k))

lemma LowderRun.πf_def (run : LowderRun P params) (k : ℕ) :
    run.πf k = modelStat P.Ω (run.x k) (∇ (P.f (run.idx k)) (run.x k)) := rfl

lemma LowderRun.πf_nonneg (run : LowderRun P params) (k : ℕ) : 0 ≤ run.πf k :=
  modelStat_nonneg P.Ω (run.x k) _

/-- Intermediate counter `Γ_mid` after the successful-step reset at iteration `k`. -/
@[expose] noncomputable def LowderRun.Γ_mid (run : LowderRun P params) (k : ℕ) : ℕ :=
  if params.η₁ ≤ run.ρ k then 0 else run.Γ k

lemma LowderRun.Γ_mid_def (run : LowderRun P params) (k : ℕ) :
    run.Γ_mid k = if params.η₁ ≤ run.ρ k then 0 else run.Γ k := rfl

end RunConvenience

/-- Standing problem and model assumptions for the LOVO trust-region run. -/
structure LovoAssumptions {n r : ℕ} [NeZero r] (P : LovoProblem n r) (params : LowderParams)
    (run : LowderRun P params) where
  /-- Open bounded domain `X ⊆ ℝⁿ` covering all trust-region balls. -/
  X : Set (EuclideanSpace ℝ (Fin n))
  X_open : IsOpen X
  X_bdd : Bornology.IsBounded X
  balls_subset : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X
  /-- Continuous differentiability of each `f_i`. -/
  f_contDiff : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)
  /-- Component gradient Lipschitz constants `L_i > 0` on `X`. -/
  L_comp : Fin r → ℝ
  L_comp_pos : ∀ i : Fin r, 0 < L_comp i
  grad_lip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X,
    ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L_comp i * ‖u - v‖
  /-- Lower bounds `M_i` on `Ω`. -/
  M_comp : Fin r → ℝ
  f_bdd_below : ∀ i : Fin r, ∀ x ∈ P.Ω, M_comp i ≤ P.f i x
  /-- Model gradient accuracy constant `κ_g > 0`. -/
  κ_g : ℝ
  κ_g_pos : 0 < κ_g
  grad_error : ∀ k, ∀ x ∈ X ∩ Metric.closedBall (run.x k) (run.δ k),
    ‖∇ (P.f (run.idx k)) x - ∇ (run.model k) x‖ ≤ κ_g * run.δ k
  /-- Sufficient decrease constant `θ > 0`. -/
  θ : ℝ
  θ_pos : 0 < θ
  sufficient_decrease : ∀ k,
    run.δ k ≤ params.β * run.π k →
      run.model k (run.x k) - run.model k (run.x k + run.d k) ≥
        θ * run.π k * min (run.π k / (1 + ‖run.H k‖)) (min (run.Δ k) 1)

/-- Maximum Lipschitz constant `L = max_{i} L_i`. -/
@[expose] def LovoAssumptions.L {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty asm.L_comp

lemma LovoAssumptions.L_def {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    asm.L = Finset.univ.sup' Finset.univ_nonempty asm.L_comp := rfl

theorem LovoAssumptions.L_comp_le_L {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run)
    (i : Fin r) : asm.L_comp i ≤ asm.L :=
  Finset.le_sup' asm.L_comp (Finset.mem_univ i)

theorem LovoAssumptions.L_pos {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    0 < asm.L := by
  have i₀ : Fin r := 0
  exact (asm.L_comp_pos i₀).trans_le (asm.L_comp_le_L i₀)

/-- Global lower bound `M = min_i M_i` on `f_{min}` over `Ω`. -/
@[expose] def LovoAssumptions.M_inf {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty asm.M_comp

lemma LovoAssumptions.M_inf_def {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    asm.M_inf = Finset.univ.inf' Finset.univ_nonempty asm.M_comp := rfl

theorem LovoAssumptions.M_inf_le_fmin {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.Ω) :
    asm.M_inf ≤ fmin P.f x :=
  fmin_le_of_forall fun i ↦ (Finset.inf'_le asm.M_comp (Finset.mem_univ i)).trans
    (asm.f_bdd_below i x hx)

/-- Hessian bound constant `κ_H = 2 κ_g + L + 1`. -/
@[expose] def LovoAssumptions.κ_H {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) : ℝ :=
  2 * asm.κ_g + asm.L + 1

lemma LovoAssumptions.κ_H_def {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    asm.κ_H = 2 * asm.κ_g + asm.L + 1 := rfl

theorem LovoAssumptions.one_lt_κ_H {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    1 < asm.κ_H := by
  unfold LovoAssumptions.κ_H
  linarith [asm.κ_g_pos, asm.L_pos]

/-- Step-quality denominator constant `c₁ = (L + κ_g + κ_H / 2) / θ`. -/
@[expose] noncomputable def LovoAssumptions.c₁ {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) : ℝ :=
  (asm.L + asm.κ_g + asm.κ_H / 2) / asm.θ

lemma LovoAssumptions.c₁_def {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    asm.c₁ = (asm.L + asm.κ_g + asm.κ_H / 2) / asm.θ := rfl

theorem LovoAssumptions.c₁_pos {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    0 < asm.c₁ := by
  unfold LovoAssumptions.c₁
  exact div_pos (by linarith [asm.L_pos, asm.κ_g_pos, asm.one_lt_κ_H]) asm.θ_pos

/-- Stationarity comparison constant `c₂ = 1 / (1 + κ_g β)`. -/
@[expose] noncomputable def LovoAssumptions.c₂ {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) : ℝ :=
  1 / (1 + asm.κ_g * params.β)

lemma LovoAssumptions.c₂_def {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    asm.c₂ = 1 / (1 + asm.κ_g * params.β) := rfl

theorem LovoAssumptions.c₂_pos {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run) :
    0 < asm.c₂ := by
  unfold LovoAssumptions.c₂
  exact one_div_pos.mpr (by nlinarith [asm.κ_g_pos, params.β_pos])

/-- Threshold `Δ_min(ε) = min{ Δ₀, τ₁ min{ ε / κ_H, (1 - η₁) ε / c₁, β ε, 1 } }`. -/
@[expose] noncomputable def LovoAssumptions.Δ_min {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run)
    (ε : ℝ) : ℝ :=
  min params.Δ₀ (params.τ₁ *
    min (ε / asm.κ_H) (min ((1 - params.η₁) * ε / asm.c₁) (min (params.β * ε) 1)))

lemma LovoAssumptions.Δ_min_def {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run)
    (ε : ℝ) :
    asm.Δ_min ε = min params.Δ₀ (params.τ₁ *
      min (ε / asm.κ_H) (min ((1 - params.η₁) * ε / asm.c₁) (min (params.β * ε) 1))) := rfl

theorem LovoAssumptions.Δ_min_pos {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (asm : LovoAssumptions P params run)
    {ε : ℝ} (hε : 0 < ε) : 0 < asm.Δ_min ε := by
  unfold LovoAssumptions.Δ_min
  have h1 : 0 < ε / asm.κ_H := div_pos hε (by linarith [asm.one_lt_κ_H])
  have h2 : 0 < (1 - params.η₁) * ε / asm.c₁ :=
    div_pos (mul_pos (sub_pos.mpr params.η₁_lt_one) hε) asm.c₁_pos
  have h3 : 0 < params.β * ε := mul_pos params.β_pos hε
  have h4 : 0 < params.Δ₀ := lt_of_lt_of_le params.δ₀_pos params.δ₀_le_Δ₀
  exact lt_min h4 (mul_pos params.τ₁_pos (lt_min h1 (lt_min h2 (lt_min h3 zero_lt_one))))

section Invariants

variable {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}

/-- Radii invariant: `0 < δ_k ≤ Δ_k` for every iteration `k`. -/
theorem LowderRun.zero_lt_δ_le_Δ (run : LowderRun P params) (k : ℕ) :
    0 < run.δ k ∧ run.δ k ≤ run.Δ k := by
  induction k with
  | zero =>
      rw [run.δ_zero, run.Δ_zero]
      exact ⟨params.δ₀_pos, params.δ₀_le_Δ₀⟩
  | succ k ih =>
      obtain ⟨hδ_pos, hδ_le_Δ⟩ := ih
      by_cases hcrit : run.δ k > params.β * run.π k
      · obtain ⟨_, _, _, _, hδ1, hΔ1_lo, _, _⟩ := run.step_criticality k hcrit
        rw [hδ1]
        exact ⟨mul_pos params.τ₁_pos hδ_pos,
          (mul_le_mul_of_nonneg_left hδ_le_Δ params.τ₁_pos.le).trans hΔ1_lo⟩
      · have hncrit : run.δ k ≤ params.β * modelStat P.Ω (run.x k) (run.g k) := not_lt.mp hcrit
        obtain ⟨_, _, _, _, hadj⟩ := run.step_noncriticality k hncrit
        dsimp only at hadj
        by_cases ha : params.η ≤ run.ρ k ∧ run.idx (k + 1) ≠ run.idx k ∧
            (if params.η₁ ≤ run.ρ k then 0 else run.Γ k) ≤ params.Γ_max
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hadj
          obtain ⟨hδ1, hΔ1, _⟩ := hadj
          rw [hδ1, hΔ1]
          have hτ₄ : 0 < params.τ₄ :=
            lt_of_lt_of_le (by linarith [params.one_le_τ₃]) params.τ₃_le_τ₄
          exact ⟨mul_pos hτ₄ hδ_pos, mul_le_mul_of_nonneg_left hδ_le_Δ hτ₄.le⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)] at hadj
          obtain ⟨_, hupd⟩ := hadj
          by_cases hρ1 : run.ρ k < params.η₁
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hρ1)] at hupd
            rw [hupd.1, hupd.2]
            exact ⟨mul_pos params.τ₁_pos hδ_pos, mul_le_mul_of_nonneg_left hδ_le_Δ params.τ₁_pos.le⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hρ1)] at hupd
            by_cases hρ2 : params.η₂ < run.ρ k ∧ ‖run.d k‖ = run.Δ k
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hρ2)] at hupd
              rw [hupd.1, hupd.2]
              have hτ₃ : 0 < params.τ₃ := lt_of_lt_of_le zero_lt_one params.one_le_τ₃
              exact ⟨mul_pos hτ₃ hδ_pos, mul_le_mul_of_nonneg_left hδ_le_Δ hτ₃.le⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hρ2)] at hupd
              rw [hupd.1, hupd.2]
              exact ⟨hδ_pos, hδ_le_Δ⟩

lemma LowderRun.δ_pos (run : LowderRun P params) (k : ℕ) : 0 < run.δ k :=
  (run.zero_lt_δ_le_Δ k).1

lemma LowderRun.δ_le_Δ (run : LowderRun P params) (k : ℕ) : run.δ k ≤ run.Δ k :=
  (run.zero_lt_δ_le_Δ k).2

lemma LowderRun.Δ_pos (run : LowderRun P params) (k : ℕ) : 0 < run.Δ k :=
  (run.δ_pos k).trans_le (run.δ_le_Δ k)

/-- Iterate feasibility and active-index invariant: `x_k ∈ Ω` and `i_k ∈ I_{min}(x_k)`. -/
theorem LowderRun.mem_Ω_and_Imin (run : LowderRun P params) (k : ℕ) :
    run.x k ∈ P.Ω ∧ run.idx k ∈ Imin P.f (run.x k) := by
  induction k with
  | zero => exact ⟨run.x_zero_mem, run.idx_zero_mem⟩
  | succ k ih =>
      by_cases hcrit : run.δ k > params.β * run.π k
      · obtain ⟨hx1, hi1, _⟩ := run.step_criticality k hcrit
        rw [hx1, hi1]; exact ih
      · have hncrit : run.δ k ≤ params.β * modelStat P.Ω (run.x k) (run.g k) := not_lt.mp hcrit
        obtain ⟨hfeas, _, _, hacc, _⟩ := run.step_noncriticality k hncrit
        by_cases hρ : params.η ≤ run.ρ k
        · simp only [hρ, ↓reduceIte] at hacc
          obtain ⟨hx1, hi1⟩ := hacc
          rw [hx1] at hi1 ⊢
          exact ⟨hfeas, hi1⟩
        · simp only [hρ, ↓reduceIte] at hacc
          obtain ⟨hx1, hi1⟩ := hacc
          rw [hx1, hi1]; exact ih

lemma LowderRun.x_mem (run : LowderRun P params) (k : ℕ) : run.x k ∈ P.Ω :=
  (run.mem_Ω_and_Imin k).1

lemma LowderRun.idx_mem_Imin (run : LowderRun P params) (k : ℕ) :
    run.idx k ∈ Imin P.f (run.x k) :=
  (run.mem_Ω_and_Imin k).2

lemma LowderRun.f_idx_eq_fmin (run : LowderRun P params) (k : ℕ) :
    P.f (run.idx k) (run.x k) = fmin P.f (run.x k) :=
  run.idx_mem_Imin k

/-- Every non-criticality iteration has `π_k > 0` and strictly positive model decrease. -/
theorem LowderRun.model_drop_pos {run : LowderRun P params}
    (asm : LovoAssumptions P params run) {k : ℕ}
    (hncrit : run.δ k ≤ params.β * run.π k) :
    0 < run.π k ∧ 0 < run.model k (run.x k) - run.model k (run.x k + run.d k) := by
  have hπ_pos : 0 < run.π k := by
    have hδ : 0 < run.δ k := run.δ_pos k
    have hβ : 0 < params.β := params.β_pos
    nlinarith
  have hdrop := asm.sufficient_decrease k hncrit
  have hmin_pos :
      0 < min (run.π k / (1 + ‖run.H k‖)) (min (run.Δ k) 1) := by
    refine lt_min (div_pos hπ_pos (by linarith [norm_nonneg (run.H k)]))
      (lt_min (run.Δ_pos k) zero_lt_one)
  exact ⟨hπ_pos, lt_of_lt_of_le (mul_pos (mul_pos asm.θ_pos hπ_pos) hmin_pos) hdrop⟩

/-- Monotonicity: `f_{min}(x_{k+1}) ≤ f_{min}(x_k)` for all `k`. -/
theorem LowderRun.fmin_antitone_step {run : LowderRun P params}
    (asm : LovoAssumptions P params run) (k : ℕ) :
    fmin P.f (run.x (k + 1)) ≤ fmin P.f (run.x k) := by
  by_cases hcrit : run.δ k > params.β * run.π k
  · obtain ⟨hx1, _⟩ := run.step_criticality k hcrit
    rw [hx1]
  · have hncrit : run.δ k ≤ params.β * run.π k := not_lt.mp hcrit
    obtain ⟨_, _, hρ_eq, hacc, _⟩ := run.step_noncriticality k hncrit
    by_cases hρ : params.η ≤ run.ρ k
    · simp only [hρ, ↓reduceIte] at hacc
      rw [hacc.1]
      have hdrop : 0 < run.model k (run.x k) - run.model k (run.x k + run.d k) :=
        (run.model_drop_pos asm hncrit).2
      have hρ_nonneg : 0 ≤ run.ρ k := params.η_nonneg.trans hρ
      change run.ρ k = (fmin P.f (run.x k) - fmin P.f (run.x k + run.d k)) /
          (run.model k (run.x k) - run.model k (run.x k + run.d k)) at hρ_eq
      have hmul : fmin P.f (run.x k) - fmin P.f (run.x k + run.d k) =
          run.ρ k * (run.model k (run.x k) - run.model k (run.x k + run.d k)) := by
        field_simp [hdrop.ne'] at hρ_eq
        linarith
      nlinarith [mul_nonneg hρ_nonneg hdrop.le]
    · simp only [hρ, ↓reduceIte] at hacc
      rw [hacc.1]

/-- Monotonicity over arbitrary iteration pairs `k ≤ l`. -/
theorem LowderRun.fmin_antitone {run : LowderRun P params}
    (asm : LovoAssumptions P params run) : Antitone (fun k ↦ fmin P.f (run.x k)) :=
  antitone_nat_of_succ_le (fun k ↦ run.fmin_antitone_step asm k)

end Invariants

section IndexSets

variable {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}

/-- Set of acceptable iterations `S = { k ∈ ℕ | ρ_k ≥ η }`. -/
@[expose] def LowderRun.accSet (run : LowderRun P params) : Set ℕ :=
  { k | params.η ≤ run.ρ k }

@[simp] lemma LowderRun.mem_accSet_iff (run : LowderRun P params) {k : ℕ} :
    k ∈ run.accSet ↔ params.η ≤ run.ρ k := Iff.rfl

/-- Set of successful iterations `\overline{S} = { k ∈ ℕ | ρ_k ≥ η₁ }`. -/
@[expose] def LowderRun.succSetAll (run : LowderRun P params) : Set ℕ :=
  { k | params.η₁ ≤ run.ρ k }

@[simp] lemma LowderRun.mem_succSetAll_iff (run : LowderRun P params) {k : ℕ} :
    k ∈ run.succSetAll ↔ params.η₁ ≤ run.ρ k := Iff.rfl

lemma LowderRun.succSetAll_subset_accSet (run : LowderRun P params) :
    run.succSetAll ⊆ run.accSet := fun _ hk ↦
  params.η_lt_η₁.le.trans hk

/-- Subsequence `J(i) = { k ∈ ℕ | idx k = i }`. -/
@[expose] def LowderRun.indexSubseq (run : LowderRun P params) (i : Fin r) : Set ℕ :=
  { k | run.idx k = i }

@[simp] lemma LowderRun.mem_indexSubseq_iff (run : LowderRun P params) {i : Fin r} {k : ℕ} :
    k ∈ run.indexSubseq i ↔ run.idx k = i := Iff.rfl

/-- Non-criticality predicate at iteration `k`. -/
@[expose] def LowderRun.isNonCrit (run : LowderRun P params) (k : ℕ) : Prop :=
  run.δ k ≤ params.β * run.π k

lemma LowderRun.isNonCrit_def (run : LowderRun P params) (k : ℕ) :
    run.isNonCrit k = (run.δ k ≤ params.β * run.π k) := rfl

/-- Radii-adjustment trigger predicate at iteration `k`. -/
@[expose] def LowderRun.isAdjust (run : LowderRun P params) (k : ℕ) : Prop :=
  run.isNonCrit k ∧ params.η ≤ run.ρ k ∧ run.idx (k + 1) ≠ run.idx k ∧
    run.Γ_mid k ≤ params.Γ_max

lemma LowderRun.isAdjust_def (run : LowderRun P params) (k : ℕ) :
    run.isAdjust k = (run.isNonCrit k ∧ params.η ≤ run.ρ k ∧ run.idx (k + 1) ≠ run.idx k ∧
      run.Γ_mid k ≤ params.Γ_max) := rfl

section DecidableIndexSets

/-- Finset of iterations `k < k_ε` in the criticality phase `C_ε`. -/
@[expose] noncomputable def critFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  by classical exact (Finset.range k_ε).filter fun k ↦ run.δ k > params.β * run.π k

@[simp] lemma mem_critFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ critFinset run k_ε ↔ k < k_ε ∧ run.δ k > params.β * run.π k := by
  classical simp [critFinset]

/-- Finset of unsuccessful iterations `U_ε` (`k < k_ε`, non-criticality, `ρ_k < η`). -/
@[expose] noncomputable def unsuccFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range k_ε).filter fun k ↦
      run.δ k ≤ params.β * run.π k ∧ run.ρ k < params.η

@[simp] lemma mem_unsuccFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ unsuccFinset run k_ε ↔ k < k_ε ∧ run.δ k ≤ params.β * run.π k ∧ run.ρ k < params.η := by
  classical simp [unsuccFinset]

/-- Finset of acceptable-adjusted iterations `A_ε^R` (`k < k_ε`, `η ≤ ρ_k < η₁`, adjusted). -/
@[expose] noncomputable def accAdjFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range k_ε).filter fun k ↦
      run.isNonCrit k ∧ params.η ≤ run.ρ k ∧ run.ρ k < params.η₁ ∧ run.isAdjust k

@[simp] lemma mem_accAdjFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ accAdjFinset run k_ε ↔
      k < k_ε ∧ run.isNonCrit k ∧ params.η ≤ run.ρ k ∧ run.ρ k < params.η₁ ∧
        run.isAdjust k := by
  classical simp [accAdjFinset]

/-- Finset of acceptable non-adjusted iterations `A_ε^NR`. -/
@[expose] noncomputable def accNonAdjFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range k_ε).filter fun k ↦
      run.isNonCrit k ∧ params.η ≤ run.ρ k ∧ run.ρ k < params.η₁ ∧ ¬ run.isAdjust k

@[simp] lemma mem_accNonAdjFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ accNonAdjFinset run k_ε ↔
      k < k_ε ∧ run.isNonCrit k ∧ params.η ≤ run.ρ k ∧ run.ρ k < params.η₁ ∧
        ¬ run.isAdjust k := by
  classical simp [accNonAdjFinset]

/-- Finset of successful adjusted iterations `\overline{S}_ε^R`. -/
@[expose] noncomputable def succAdjFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range k_ε).filter fun k ↦
      run.isNonCrit k ∧ params.η₁ ≤ run.ρ k ∧ run.isAdjust k

@[simp] lemma mem_succAdjFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ succAdjFinset run k_ε ↔
      k < k_ε ∧ run.isNonCrit k ∧ params.η₁ ≤ run.ρ k ∧ run.isAdjust k := by
  classical simp [succAdjFinset]

/-- Finset of successful non-adjusted iterations `\overline{S}_ε^NR`. -/
@[expose] noncomputable def succNonAdjFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range k_ε).filter fun k ↦
      run.isNonCrit k ∧ params.η₁ ≤ run.ρ k ∧ ¬ run.isAdjust k

@[simp] lemma mem_succNonAdjFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ succNonAdjFinset run k_ε ↔
      k < k_ε ∧ run.isNonCrit k ∧ params.η₁ ≤ run.ρ k ∧ ¬ run.isAdjust k := by
  classical simp [succNonAdjFinset]

/-- Finset of successful iterations `\overline{S}_ε = \overline{S}_ε^R ∪ \overline{S}_ε^NR`. -/
@[expose] noncomputable def succFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  succAdjFinset run k_ε ∪ succNonAdjFinset run k_ε

@[simp] lemma mem_succFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ succFinset run k_ε ↔ k ∈ succAdjFinset run k_ε ∨ k ∈ succNonAdjFinset run k_ε :=
  Finset.mem_union

/-- Finset of radius-reducing non-successful iterations `R_ε = U_ε ∪ A_ε^NR`. -/
@[expose] noncomputable def redFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  unsuccFinset run k_ε ∪ accNonAdjFinset run k_ε

@[simp] lemma mem_redFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ redFinset run k_ε ↔ k ∈ unsuccFinset run k_ε ∨ k ∈ accNonAdjFinset run k_ε :=
  Finset.mem_union

/-- Finset of non-successful iterations `N_ε = C_ε ∪ R_ε ∪ A_ε^R`. -/
@[expose] noncomputable def nonSuccFinset (run : LowderRun P params) (k_ε : ℕ) : Finset ℕ :=
  critFinset run k_ε ∪ redFinset run k_ε ∪ accAdjFinset run k_ε

@[simp] lemma mem_nonSuccFinset_iff (run : LowderRun P params) (k_ε k : ℕ) :
    k ∈ nonSuccFinset run k_ε ↔
      k ∈ critFinset run k_ε ∨ k ∈ redFinset run k_ε ∨ k ∈ accAdjFinset run k_ε := by
  simp only [nonSuccFinset, Finset.mem_union, or_assoc]

end DecidableIndexSets

/-- `x_* ∈ Ω` is strongly critical if stationary for every active index `i ∈ I_{min}(x_*)`. -/
@[expose] def IsStronglyCritical (P : LovoProblem n r) (xStar : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  xStar ∈ P.Ω ∧ ∀ i ∈ Imin P.f xStar, modelStat P.Ω xStar (∇ (P.f i) xStar) = 0

lemma isStronglyCritical_def (P : LovoProblem n r) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsStronglyCritical P xStar =
      (xStar ∈ P.Ω ∧ ∀ i ∈ Imin P.f xStar, modelStat P.Ω xStar (∇ (P.f i) xStar) = 0) := rfl

/-- `x_* ∈ Ω` is weakly critical if stationary for some active index `i ∈ I_{min}(x_*)`. -/
@[expose] def IsWeaklyCritical (P : LovoProblem n r) (xStar : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  xStar ∈ P.Ω ∧ ∃ i ∈ Imin P.f xStar, modelStat P.Ω xStar (∇ (P.f i) xStar) = 0

lemma isWeaklyCritical_def (P : LovoProblem n r) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsWeaklyCritical P xStar =
      (xStar ∈ P.Ω ∧ ∃ i ∈ Imin P.f xStar, modelStat P.Ω xStar (∇ (P.f i) xStar) = 0) := rfl

end IndexSets

end Papers.arxiv_2511_20783
