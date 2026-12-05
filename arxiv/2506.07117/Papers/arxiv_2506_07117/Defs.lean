module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Yu, Hongjin He, "A Triple-Bregman
   Balanced Primal-Dual Algorithm for Saddle Point Problems", arXiv:2506.07117 (v1),
   https://arxiv.org/abs/2506.07117. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2506.07117/README.md.
-/

public import Papers.arxiv_2506_07117.SaddleGap

/-!
# TBDA, Improved TBDA, and Accelerated TBDA Algorithmic Schemes

This module formalizes the algorithmic recursion definitions, well-posedness on proper real Hilbert
spaces, dynamic parameter schedules, and ergodic average sequences of Algorithms 1, 2, and 3
(`\label{alg1}`, `\label{alg2}`, `\label{alg3}`) from Jintao Yu and Hongjin He, *"A Triple-Bregman
Balanced Primal-Dual Algorithm for Saddle Point Problems"* (`arXiv:2506.07117v1`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.07117».dualSubproblemObj`, `Papers.«arxiv-2506.07117».primalSubproblemObj`,
  `Papers.«arxiv-2506.07117».IsTBDAStep`, `Papers.«arxiv-2506.07117».IsTBDASeq`,
  `Papers.«arxiv-2506.07117».tbdaStep`, `Papers.«arxiv-2506.07117».tbdaSeq`,
  `Papers.«arxiv-2506.07117».isTBDASeq_tbdaSeq`, `Papers.«arxiv-2506.07117».tbdaDissipativeTerm`,
  `Papers.«arxiv-2506.07117».ergodicPrimal`, `Papers.«arxiv-2506.07117».ergodicDual`:
  Triple-Bregman Balanced Primal-Dual Algorithm (TBDA) step relation, executable recursion,
  minimizer existence/uniqueness, dissipative quadratic-Bregman form, and ergodic averages.
- `Papers.«arxiv-2506.07117».improvedBeta`, `Papers.«arxiv-2506.07117».improvedBetaMin`,
  `Papers.«arxiv-2506.07117».IsImprovedTBDASeqWithBeta`,
  `Papers.«arxiv-2506.07117».improvedTimeSum`,
  `Papers.«arxiv-2506.07117».improvedErgodicPrimal`,
  `Papers.«arxiv-2506.07117».improvedErgodicDual`: dynamic dual-weight schedules (both the
  repaired `max` schedule and the printed `min` schedule) and ergodic averages for Improved TBDA.
- `Papers.«arxiv-2506.07117».IsAccelTBDASeq`,
  `Papers.«arxiv-2506.07117».accelErgodicPrimal`,
  `Papers.«arxiv-2506.07117».accelErgodicDual`: geometric-weight Accelerated TBDA recursion and
  ergodic averages.

## Source correspondence

Read against `TBDA_0605.tex` (`arXiv:2506.07117v1`):
- Algorithm 1 (`\label{alg1}`, `\eqref{a}`–`\eqref{d}`, `TBDA_0605.tex:265–280, 562–567, 741`):
  `dualSubproblemObj`, `primalSubproblemObj`, `IsTBDAStep`, `IsTBDASeq`, `tbdaStep`, `tbdaSeq`,
  `isTBDASeq_tbdaSeq`, `tbdaDissipativeTerm`, `ergodicPrimal`, `ergodicDual`.
- Algorithm 2 (`\label{alg2}`, `\eqref{e}`, `\eqref{ubeta}`, `TBDA_0605.tex:779–810`):
  `improvedBeta`, `improvedBetaMin`, `IsImprovedTBDASeqWithBeta`, `improvedTimeSum`,
  `improvedErgodicPrimal`, `improvedErgodicDual`.
- Algorithm 3 (`\label{alg3}`, `TBDA_0605.tex:888–917`): `IsAccelTBDASeq`, `accelErgodicPrimal`,
  `accelErgodicDual`.

## Formalization notes

In Algorithm 2 (`\eqref{ubeta}`, `TBDA_0605.tex:788`), the printed update
`β_{k+1} = min{μ β_k / (μ + ϱ_1), 1 / p}` reverses the inequality needed in `\eqref{eq32}` and
Remark 4.2 (`1 / β_k < 2` stabilizing at `p`); both `improvedBeta` (`max`) and `improvedBetaMin`
(`min`) are defined here so `AcceleratedVariants.lean` proves the sharp repaired rate and
`ErrataCounterexamples.lean` refutes the printed `min` variant. See `README.md#formalization-notes`.
-/

public section

open Filter Set Optimization
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2506_07117

/-! ### Algorithm 1: TBDA step relation, executable recursion, and dissipative term -/

section TBDACore

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Objective of the dual Bregman proximity subproblem:
`y ↦ g y - ⟪A xAnchor, y⟫_ℝ + weight * D_φ(y, yAnchor)`. -/
noncomputable def dualSubproblemObj (g : F → ℝ) (A : E →L[ℝ] F) (φ : F → ℝ) (weight : ℝ)
    (xAnchor : E) (yAnchor y : F) : ℝ :=
  g y - ⟪A xAnchor, y⟫_ℝ + weight * bregmanDivergence φ y yAnchor

theorem dualSubproblemObj_def (g : F → ℝ) (A : E →L[ℝ] F) (φ : F → ℝ) (weight : ℝ)
    (xAnchor : E) (yAnchor : F) :
    dualSubproblemObj g A φ weight xAnchor yAnchor =
      fun y ↦ g y - ⟪A xAnchor, y⟫_ℝ + weight * bregmanDivergence φ y yAnchor := by
  rfl

@[simp, grind =]
theorem dualSubproblemObj_apply (g : F → ℝ) (A : E →L[ℝ] F) (φ : F → ℝ) (weight : ℝ)
    (xAnchor : E) (yAnchor y : F) :
    dualSubproblemObj g A φ weight xAnchor yAnchor y =
      g y - ⟪A xAnchor, y⟫_ℝ + weight * bregmanDivergence φ y yAnchor := by
  rfl

/-- Identification of `dualSubproblemObj` with `Optimization.nonsmoothBregmanProxObj`. -/
theorem dualSubproblemObj_eq_nonsmoothBregmanProxObj (g : F → ℝ) (A : E →L[ℝ] F) (φ : F → ℝ)
    (weight : ℝ) (xAnchor : E) (yAnchor : F) :
    dualSubproblemObj g A φ weight xAnchor yAnchor =
      nonsmoothBregmanProxObj (fun y ↦ g y - ⟪A xAnchor, y⟫_ℝ) φ weight yAnchor := by
  rw [dualSubproblemObj_def, nonsmoothBregmanProxObj_def]

/-- Objective of the primal Bregman proximity subproblem:
`x ↦ f x + ⟪A x, yTilde⟫_ℝ + μ * D_ψ(x, xAnchor)`. -/
noncomputable def primalSubproblemObj (f : E → ℝ) (A : E →L[ℝ] F) (ψ : E → ℝ) (μ : ℝ)
    (yTilde : F) (xAnchor x : E) : ℝ :=
  f x + ⟪A x, yTilde⟫_ℝ + μ * bregmanDivergence ψ x xAnchor

theorem primalSubproblemObj_def (f : E → ℝ) (A : E →L[ℝ] F) (ψ : E → ℝ) (μ : ℝ)
    (yTilde : F) (xAnchor : E) :
    primalSubproblemObj f A ψ μ yTilde xAnchor =
      fun x ↦ f x + ⟪A x, yTilde⟫_ℝ + μ * bregmanDivergence ψ x xAnchor := by
  rfl

@[simp, grind =]
theorem primalSubproblemObj_apply (f : E → ℝ) (A : E →L[ℝ] F) (ψ : E → ℝ) (μ : ℝ)
    (yTilde : F) (xAnchor x : E) :
    primalSubproblemObj f A ψ μ yTilde xAnchor x =
      f x + ⟪A x, yTilde⟫_ℝ + μ * bregmanDivergence ψ x xAnchor := by
  rfl

/-- Identification of `primalSubproblemObj` with `Optimization.nonsmoothBregmanProxObj`. -/
theorem primalSubproblemObj_eq_nonsmoothBregmanProxObj (f : E → ℝ) (A : E →L[ℝ] F) (ψ : E → ℝ)
    (μ : ℝ) (yTilde : F) (xAnchor : E) :
    primalSubproblemObj f A ψ μ yTilde xAnchor =
      nonsmoothBregmanProxObj (fun x ↦ f x + ⟪A x, yTilde⟫_ℝ) ψ μ xAnchor := by
  rw [primalSubproblemObj_def, nonsmoothBregmanProxObj_def]

/-- Single-iteration relation of the Triple-Bregman Balanced Primal-Dual Algorithm (TBDA), pairing
two dual updates (with kernels `φ` and `φ₂` and weights `γ` and `τ`), one primal update (with
kernel `ψ` and weight `μ`), and primal extrapolation by `σ`. -/
def IsTBDAStep (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ)
    (x_k : E) (y_k yTilde_next : F) (x_next xBar_next : E) (y_next : F) : Prop :=
  yTilde_next ∈ Y ∧
    IsMinOn (dualSubproblemObj g A φ γ x_k y_k) Y yTilde_next ∧
    x_next ∈ X ∧
    IsMinOn (primalSubproblemObj f A ψ μ yTilde_next x_k) X x_next ∧
    xBar_next = x_next + σ • (x_next - x_k) ∧
    y_next ∈ Y ∧
    IsMinOn (dualSubproblemObj g A φ₂ τ xBar_next y_k) Y y_next

theorem isTBDAStep_def (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ)
    (x_k : E) (y_k yTilde_next : F) (x_next xBar_next : E) (y_next : F) :
    IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next =
      (yTilde_next ∈ Y ∧
        IsMinOn (dualSubproblemObj g A φ γ x_k y_k) Y yTilde_next ∧
        x_next ∈ X ∧
        IsMinOn (primalSubproblemObj f A ψ μ yTilde_next x_k) X x_next ∧
        xBar_next = x_next + σ • (x_next - x_k) ∧
        y_next ∈ Y ∧
        IsMinOn (dualSubproblemObj g A φ₂ τ xBar_next y_k) Y y_next) := by
  rfl

@[simp, grind =]
theorem isTBDAStep_iff {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F}
    {φ : F → ℝ} {ψ : E → ℝ} {φ₂ : F → ℝ} {σ γ μ τ : ℝ}
    {x_k : E} {y_k yTilde_next : F} {x_next xBar_next : E} {y_next : F} :
    IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next ↔
      yTilde_next ∈ Y ∧
        IsMinOn (dualSubproblemObj g A φ γ x_k y_k) Y yTilde_next ∧
        x_next ∈ X ∧
        IsMinOn (primalSubproblemObj f A ψ μ yTilde_next x_k) X x_next ∧
        xBar_next = x_next + σ • (x_next - x_k) ∧
        y_next ∈ Y ∧
        IsMinOn (dualSubproblemObj g A φ₂ τ xBar_next y_k) Y y_next :=
  Iff.rfl

/-- Infinite iterate trajectory `(x, yTilde, xBar, y)` generated by TBDA from `(x 0, y 0) ∈ X × Y`.
-/
def IsTBDASeq (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ)
    (x : ℕ → E) (yTilde : ℕ → F) (xBar : ℕ → E) (y : ℕ → F) : Prop :=
  x 0 ∈ X ∧ y 0 ∈ Y ∧
    ∀ k : ℕ, IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ
      (x k) (y k) (yTilde (k + 1)) (x (k + 1)) (xBar (k + 1)) (y (k + 1))

theorem isTBDASeq_def (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ)
    (x : ℕ → E) (yTilde : ℕ → F) (xBar : ℕ → E) (y : ℕ → F) :
    IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y =
      (x 0 ∈ X ∧ y 0 ∈ Y ∧
        ∀ k : ℕ, IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ
          (x k) (y k) (yTilde (k + 1)) (x (k + 1)) (xBar (k + 1)) (y (k + 1))) := by
  rfl

@[simp, grind =]
theorem isTBDASeq_iff {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F}
    {φ : F → ℝ} {ψ : E → ℝ} {φ₂ : F → ℝ} {σ γ μ τ : ℝ}
    {x : ℕ → E} {yTilde : ℕ → F} {xBar : ℕ → E} {y : ℕ → F} :
    IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y ↔
      x 0 ∈ X ∧ y 0 ∈ Y ∧
        ∀ k : ℕ, IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ
          (x k) (y k) (yTilde (k + 1)) (x (k + 1)) (xBar (k + 1)) (y (k + 1)) :=
  Iff.rfl

/-- Concrete selector-based TBDA step operator computing
`(yTilde_{k+1}, x_{k+1}, xBar_{k+1}, y_{k+1})` from `(x_k, y_k)`. -/
noncomputable def tbdaStep (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ) (x_k : E) (y_k : F) :
    F × E × E × F :=
  let yTilde_next := nonsmoothBregmanProx Y (fun y ↦ g y - ⟪A x_k, y⟫_ℝ) φ γ y_k
  let x_next := nonsmoothBregmanProx X (fun x ↦ f x + ⟪A x, yTilde_next⟫_ℝ) ψ μ x_k
  let xBar_next := x_next + σ • (x_next - x_k)
  let y_next := nonsmoothBregmanProx Y (fun y ↦ g y - ⟪A xBar_next, y⟫_ℝ) φ₂ τ y_k
  (yTilde_next, x_next, xBar_next, y_next)

/-- Concrete recursive sequence `(x^k, yTilde^k, xBar^k, y^k)` generated by `tbdaStep` from initial
point `(x₀, y₀)`. -/
noncomputable def tbdaSeq (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ) (x₀ : E) (y₀ : F) :
    ℕ → E × F × E × F
  | 0 => (x₀, y₀, x₀, y₀)
  | k + 1 =>
    let prev := tbdaSeq X Y f g A φ ψ φ₂ σ γ μ τ x₀ y₀ k
    let step := tbdaStep X Y f g A φ ψ φ₂ σ γ μ τ prev.1 prev.2.2.2
    (step.2.1, step.1, step.2.2.1, step.2.2.2)

@[simp, grind =]
theorem tbdaSeq_zero (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ) (x₀ : E) (y₀ : F) :
    tbdaSeq X Y f g A φ ψ φ₂ σ γ μ τ x₀ y₀ 0 = (x₀, y₀, x₀, y₀) := by
  rfl

theorem tbdaSeq_succ (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ τ : ℝ) (x₀ : E) (y₀ : F) (k : ℕ) :
    tbdaSeq X Y f g A φ ψ φ₂ σ γ μ τ x₀ y₀ (k + 1) =
      let prev := tbdaSeq X Y f g A φ ψ φ₂ σ γ μ τ x₀ y₀ k
      let step := tbdaStep X Y f g A φ ψ φ₂ σ γ μ τ prev.1 prev.2.2.2
      (step.2.1, step.1, step.2.2.1, step.2.2.2) := by
  rfl

private lemma convexOn_add_inner_left {X : Set E} {f : E → ℝ} (hf : ConvexOn ℝ X f)
    (A : E →L[ℝ] F) (y : F) :
    ConvexOn ℝ X (fun x ↦ f x + ⟪A x, y⟫_ℝ) := by
  have hlin : ConvexOn ℝ X (fun x : E ↦ ⟪A x, y⟫_ℝ) := by
    refine ⟨hf.1, ?_⟩
    intro u _ v _ a b _ _ _
    simp only [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    exact le_rfl
  exact hf.add hlin

private lemma convexOn_sub_inner_right {Y : Set F} {g : F → ℝ} (hg : ConvexOn ℝ Y g)
    (w : F) :
    ConvexOn ℝ Y (fun y ↦ g y - ⟪w, y⟫_ℝ) := by
  have hlin : ConvexOn ℝ Y (fun y : F ↦ -⟪w, y⟫_ℝ) := by
    refine ⟨hg.1, ?_⟩
    intro u _ v _ a b _ _ _
    simp only [inner_add_right, inner_smul_right, smul_eq_mul]
    linarith
  refine (hg.add hlin).congr ?_
  intro y _
  simp [sub_eq_add_neg]

private lemma lowerSemicontinuousOn_sub_inner_right {Y : Set F} {g : F → ℝ}
    (hg : LowerSemicontinuousOn g Y) (w : F) :
    LowerSemicontinuousOn (fun y ↦ g y - ⟪w, y⟫_ℝ) Y := by
  have hneg : Continuous (fun y : F ↦ -⟪w, y⟫_ℝ) := by fun_prop
  have heq : (fun y ↦ g y - ⟪w, y⟫_ℝ) = (fun y ↦ g y + -⟪w, y⟫_ℝ) :=
    funext fun y ↦ sub_eq_add_neg _ _
  rw [heq]
  exact hg.add hneg.continuousOn.lowerSemicontinuousOn

/-- On proper real Hilbert spaces `E` and `F` with nonempty closed convex domains `X, Y`, convex
lower semicontinuous `f, g`, and strongly convex continuous Bregman kernels `φ, ψ, φ₂` with
positive weights `γ, μ, τ > 0`, every subproblem has a unique minimizer and `tbdaSeq` generates a
valid `IsTBDASeq` trajectory from any `(x₀, y₀) ∈ X × Y`. -/
theorem isTBDASeq_tbdaSeq [ProperSpace E] [ProperSpace F] {X : Set E} {Y : Set F}
    (hX_cl : IsClosed X) (hX_cvx : Convex ℝ X) (hY_cl : IsClosed Y) (hY_cvx : Convex ℝ Y)
    {f : E → ℝ} {g : F → ℝ} (hf_cvx : ConvexOn ℝ X f) (hf_lsc : LowerSemicontinuousOn f X)
    (hg_cvx : ConvexOn ℝ Y g) (hg_lsc : LowerSemicontinuousOn g Y) (A : E →L[ℝ] F)
    {φ : F → ℝ} {ψ : E → ℝ} {φ₂ : F → ℝ} {mφ mψ mφ₂ : ℝ}
    (hφ_sc : StrongConvexOn Y mφ φ) (hφ_cont : ContinuousOn φ Y) (hmφ : 0 < mφ)
    (hψ_sc : StrongConvexOn X mψ ψ) (hψ_cont : ContinuousOn ψ X) (hmψ : 0 < mψ)
    (hφ₂_sc : StrongConvexOn Y mφ₂ φ₂) (hφ₂_cont : ContinuousOn φ₂ Y) (hmφ₂ : 0 < mφ₂)
    (σ : ℝ) {γ μ τ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hτ : 0 < τ)
    {x₀ : E} {y₀ : F} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    let seq := tbdaSeq X Y f g A φ ψ φ₂ σ γ μ τ x₀ y₀
    IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ
      (fun k ↦ (seq k).1) (fun k ↦ (seq k).2.1)
      (fun k ↦ (seq k).2.2.1) (fun k ↦ (seq k).2.2.2) := by
  intro seq
  have hX_ne : X.Nonempty := ⟨x₀, hx₀⟩
  have hY_ne : Y.Nonempty := ⟨y₀, hy₀⟩
  refine ⟨hx₀, hy₀, ?_⟩
  intro k
  dsimp [seq]
  rw [tbdaSeq_succ]
  set x_k := (tbdaSeq X Y f g A φ ψ φ₂ σ γ μ τ x₀ y₀ k).1
  set y_k := (tbdaSeq X Y f g A φ ψ φ₂ σ γ μ τ x₀ y₀ k).2.2.2
  have hex_yt : ∃ y ∈ Y, IsMinOn
      (nonsmoothBregmanProxObj (fun y ↦ g y - ⟪A x_k, y⟫_ℝ) φ γ y_k) Y y := by
    obtain ⟨yStar, hyStar, _⟩ := existsUnique_isMinOn_nonsmoothBregmanProxObj hY_ne hY_cl hY_cvx
      y_k (convexOn_sub_inner_right hg_cvx (A x_k))
      (lowerSemicontinuousOn_sub_inner_right hg_lsc (A x_k))
      hφ_sc hφ_cont hmφ hγ
    exact ⟨yStar, hyStar⟩
  set yTilde_next := nonsmoothBregmanProx Y (fun y ↦ g y - ⟪A x_k, y⟫_ℝ) φ γ y_k
  have hyt_mem : yTilde_next ∈ Y := nonsmoothBregmanProx_mem_of_exists hex_yt
  have hyt_min : IsMinOn (dualSubproblemObj g A φ γ x_k y_k) Y yTilde_next := by
    rw [dualSubproblemObj_eq_nonsmoothBregmanProxObj]
    exact isMinOn_nonsmoothBregmanProx_of_exists hex_yt
  have hex_x : ∃ x ∈ X, IsMinOn
      (nonsmoothBregmanProxObj (fun x ↦ f x + ⟪A x, yTilde_next⟫_ℝ) ψ μ x_k) X x := by
    have hcont_lin : Continuous (fun x : E ↦ ⟪A x, yTilde_next⟫_ℝ) := by fun_prop
    obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_nonsmoothBregmanProxObj hX_ne hX_cl hX_cvx
      x_k (convexOn_add_inner_left hf_cvx A yTilde_next)
      (hf_lsc.add hcont_lin.continuousOn.lowerSemicontinuousOn)
      hψ_sc hψ_cont hmψ hμ
    exact ⟨xStar, hxStar⟩
  set x_next := nonsmoothBregmanProx X (fun x ↦ f x + ⟪A x, yTilde_next⟫_ℝ) ψ μ x_k
  have hx_mem : x_next ∈ X := nonsmoothBregmanProx_mem_of_exists hex_x
  have hx_min : IsMinOn (primalSubproblemObj f A ψ μ yTilde_next x_k) X x_next := by
    rw [primalSubproblemObj_eq_nonsmoothBregmanProxObj]
    exact isMinOn_nonsmoothBregmanProx_of_exists hex_x
  set xBar_next := x_next + σ • (x_next - x_k)
  have hex_y : ∃ y ∈ Y, IsMinOn
      (nonsmoothBregmanProxObj (fun y ↦ g y - ⟪A xBar_next, y⟫_ℝ) φ₂ τ y_k) Y y := by
    obtain ⟨yStar, hyStar, _⟩ := existsUnique_isMinOn_nonsmoothBregmanProxObj hY_ne hY_cl hY_cvx
      y_k (convexOn_sub_inner_right hg_cvx (A xBar_next))
      (lowerSemicontinuousOn_sub_inner_right hg_lsc (A xBar_next))
      hφ₂_sc hφ₂_cont hmφ₂ hτ
    exact ⟨yStar, hyStar⟩
  have hy_mem : nonsmoothBregmanProx Y (fun y ↦ g y - ⟪A xBar_next, y⟫_ℝ) φ₂ τ y_k ∈ Y :=
    nonsmoothBregmanProx_mem_of_exists hex_y
  have hy_min : IsMinOn (dualSubproblemObj g A φ₂ τ xBar_next y_k) Y
      (nonsmoothBregmanProx Y (fun y ↦ g y - ⟪A xBar_next, y⟫_ℝ) φ₂ τ y_k) := by
    rw [dualSubproblemObj_eq_nonsmoothBregmanProxObj]
    exact isMinOn_nonsmoothBregmanProx_of_exists hex_y
  exact ⟨hyt_mem, hyt_min, hx_mem, hx_min, rfl, hy_mem, hy_min⟩

/-- Dissipative Bregman-coupling quantity subtracted at iteration `k` during one-step descent and
bounded below by three nonnegative Bregman terms under the TBDA step-size condition. -/
noncomputable def tbdaDissipativeTerm (A : E →L[ℝ] F) (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ)
    (σ γ μ τ : ℝ) (x_k x_next : E) (y_k yTilde_next y_next : F) : ℝ :=
  μ * (1 + σ) * bregmanDivergence ψ x_next x_k +
    μ * σ * bregmanDivergence ψ x_k x_next +
    γ * bregmanDivergence φ y_next yTilde_next +
    γ * bregmanDivergence φ yTilde_next y_k -
    (1 + σ) * ⟪A (x_next - x_k), y_next - yTilde_next⟫_ℝ +
    τ * bregmanDivergence φ₂ y_next y_k -
    γ * bregmanDivergence φ y_next y_k

theorem tbdaDissipativeTerm_def (A : E →L[ℝ] F) (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ)
    (σ γ μ τ : ℝ) (x_k x_next : E) (y_k yTilde_next y_next : F) :
    tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ x_k x_next y_k yTilde_next y_next =
      μ * (1 + σ) * bregmanDivergence ψ x_next x_k +
        μ * σ * bregmanDivergence ψ x_k x_next +
        γ * bregmanDivergence φ y_next yTilde_next +
        γ * bregmanDivergence φ yTilde_next y_k -
        (1 + σ) * ⟪A (x_next - x_k), y_next - yTilde_next⟫_ℝ +
        τ * bregmanDivergence φ₂ y_next y_k -
        γ * bregmanDivergence φ y_next y_k := by
  rfl

/-- Iterate trajectory generated by Algorithm 2 with dynamic second-dual weight `γ * β k`. -/
def IsImprovedTBDASeqWithBeta (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ : ℝ) (β : ℕ → ℝ)
    (x : ℕ → E) (yTilde : ℕ → F) (xBar : ℕ → E) (y : ℕ → F) : Prop :=
  x 0 ∈ X ∧ y 0 ∈ Y ∧
    ∀ k : ℕ, IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ (γ * β k)
      (x k) (y k) (yTilde (k + 1)) (x (k + 1)) (xBar (k + 1)) (y (k + 1))

theorem isImprovedTBDASeqWithBeta_def (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ)
    (A : E →L[ℝ] F) (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ μ : ℝ) (β : ℕ → ℝ)
    (x : ℕ → E) (yTilde : ℕ → F) (xBar : ℕ → E) (y : ℕ → F) :
    IsImprovedTBDASeqWithBeta X Y f g A φ ψ φ₂ σ γ μ β x yTilde xBar y =
      (x 0 ∈ X ∧ y 0 ∈ Y ∧
        ∀ k : ℕ, IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ (γ * β k)
          (x k) (y k) (yTilde (k + 1)) (x (k + 1)) (xBar (k + 1)) (y (k + 1))) := by
  rfl

@[simp, grind =]
theorem isImprovedTBDASeqWithBeta_iff {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ}
    {A : E →L[ℝ] F} {φ : F → ℝ} {ψ : E → ℝ} {φ₂ : F → ℝ} {σ γ μ : ℝ} {β : ℕ → ℝ}
    {x : ℕ → E} {yTilde : ℕ → F} {xBar : ℕ → E} {y : ℕ → F} :
    IsImprovedTBDASeqWithBeta X Y f g A φ ψ φ₂ σ γ μ β x yTilde xBar y ↔
      x 0 ∈ X ∧ y 0 ∈ Y ∧
        ∀ k : ℕ, IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ (γ * β k)
          (x k) (y k) (yTilde (k + 1)) (x (k + 1)) (xBar (k + 1)) (y (k + 1)) :=
  Iff.rfl

/-- Iterate trajectory generated by Accelerated TBDA (Algorithm 3), fixing `μ = ρ₁ / (ω - 1)` and
`τ = ρ₂ / (ω - 1)`. -/
def IsAccelTBDASeq (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ ρ₁ ρ₂ ω : ℝ)
    (x : ℕ → E) (yTilde : ℕ → F) (xBar : ℕ → E) (y : ℕ → F) : Prop :=
  IsTBDASeq X Y f g A φ ψ φ₂ σ γ (ρ₁ / (ω - 1)) (ρ₂ / (ω - 1)) x yTilde xBar y

theorem isAccelTBDASeq_def (X : Set E) (Y : Set F) (f : E → ℝ) (g : F → ℝ) (A : E →L[ℝ] F)
    (φ : F → ℝ) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ γ ρ₁ ρ₂ ω : ℝ)
    (x : ℕ → E) (yTilde : ℕ → F) (xBar : ℕ → E) (y : ℕ → F) :
    IsAccelTBDASeq X Y f g A φ ψ φ₂ σ γ ρ₁ ρ₂ ω x yTilde xBar y =
      IsTBDASeq X Y f g A φ ψ φ₂ σ γ (ρ₁ / (ω - 1)) (ρ₂ / (ω - 1)) x yTilde xBar y := by
  rfl

@[simp, grind =]
theorem isAccelTBDASeq_iff {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ} {A : E →L[ℝ] F}
    {φ : F → ℝ} {ψ : E → ℝ} {φ₂ : F → ℝ} {σ γ ρ₁ ρ₂ ω : ℝ}
    {x : ℕ → E} {yTilde : ℕ → F} {xBar : ℕ → E} {y : ℕ → F} :
    IsAccelTBDASeq X Y f g A φ ψ φ₂ σ γ ρ₁ ρ₂ ω x yTilde xBar y ↔
      IsTBDASeq X Y f g A φ ψ φ₂ σ γ (ρ₁ / (ω - 1)) (ρ₂ / (ω - 1)) x yTilde xBar y :=
  Iff.rfl

end TBDACore

/-! ### Dynamic scalar schedules for Improved TBDA -/

section BetaSchedules

/-- Repaired dynamic dual-weight schedule `β_{k+1} = max (μ * β_k / (μ + ρ₁)) (1 / p)` for
Algorithm 2 (`max` replacing the printed `min` so `β_k / β_{k+1} ≤ (μ + ρ₁) / μ` and `1 / β_k`
stabilizes at `p`). -/
noncomputable def improvedBeta (μ ρ₁ p β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 => max (μ * improvedBeta μ ρ₁ p β₀ k / (μ + ρ₁)) (1 / p)

@[simp, grind =]
theorem improvedBeta_zero (μ ρ₁ p β₀ : ℝ) :
    improvedBeta μ ρ₁ p β₀ 0 = β₀ := by
  rfl

@[simp, grind =]
theorem improvedBeta_succ (μ ρ₁ p β₀ : ℝ) (k : ℕ) :
    improvedBeta μ ρ₁ p β₀ (k + 1) = max (μ * improvedBeta μ ρ₁ p β₀ k / (μ + ρ₁)) (1 / p) := by
  rfl

/-- Verbatim printed dynamic dual-weight schedule `β_{k+1} = min (μ * β_k / (μ + ρ₁)) (1 / p)` from
`\eqref{ubeta}`, retained for the counterexample audit in `ErrataCounterexamples.lean`. -/
noncomputable def improvedBetaMin (μ ρ₁ p β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 => min (μ * improvedBetaMin μ ρ₁ p β₀ k / (μ + ρ₁)) (1 / p)

@[simp, grind =]
theorem improvedBetaMin_zero (μ ρ₁ p β₀ : ℝ) :
    improvedBetaMin μ ρ₁ p β₀ 0 = β₀ := by
  rfl

@[simp, grind =]
theorem improvedBetaMin_succ (μ ρ₁ p β₀ : ℝ) (k : ℕ) :
    improvedBetaMin μ ρ₁ p β₀ (k + 1) =
      min (μ * improvedBetaMin μ ρ₁ p β₀ k / (μ + ρ₁)) (1 / p) := by
  rfl

/-- Cumulative inverse-weight sum `t_N := ∑_{k=1}^N (1 / β_{k-1})` in Algorithm 2. -/
noncomputable def improvedTimeSum (β : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, 1 / β (k - 1)

theorem improvedTimeSum_def (β : ℕ → ℝ) :
    improvedTimeSum β = fun N ↦ ∑ k ∈ Finset.Icc 1 N, 1 / β (k - 1) := by
  rfl

@[simp, grind =]
theorem improvedTimeSum_apply (β : ℕ → ℝ) (N : ℕ) :
    improvedTimeSum β N = ∑ k ∈ Finset.Icc 1 N, 1 / β (k - 1) := by
  rfl

end BetaSchedules

/-! ### Ergodic primal and dual iterates for Algorithms 1, 2, and 3 -/

section ErgodicPrimal

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Ergodic primal iterate `x^N := (1 / (σ + N)) • (σ • x N + ∑_{k=1}^N x k)` of Algorithm 1. -/
noncomputable def ergodicPrimal (σ : ℝ) (x : ℕ → E) (N : ℕ) : E :=
  (1 / (σ + (N : ℝ))) • (σ • x N + ∑ k ∈ Finset.Icc 1 N, x k)

theorem ergodicPrimal_def (σ : ℝ) (x : ℕ → E) :
    ergodicPrimal σ x =
      fun (N : ℕ) ↦ (1 / (σ + (N : ℝ))) • (σ • x N + ∑ k ∈ Finset.Icc 1 N, x k) := by
  rfl

@[simp, grind =]
theorem ergodicPrimal_apply (σ : ℝ) (x : ℕ → E) (N : ℕ) :
    ergodicPrimal σ x N = (1 / (σ + (N : ℝ))) • (σ • x N + ∑ k ∈ Finset.Icc 1 N, x k) := by
  rfl

/-- Ergodic primal iterate `x^N` of Algorithm 2 (`TBDA_0605.tex:809`). -/
noncomputable def improvedErgodicPrimal (σ : ℝ) (β : ℕ → ℝ) (x xBar : ℕ → E) (N : ℕ) : E :=
  (1 / (σ + β 0 * improvedTimeSum β N)) •
    (σ • x 0 + β 0 • ∑ k ∈ Finset.Icc 1 N, (1 / β (k - 1)) • xBar k)

theorem improvedErgodicPrimal_def (σ : ℝ) (β : ℕ → ℝ) (x xBar : ℕ → E) :
    improvedErgodicPrimal σ β x xBar =
      fun N ↦ (1 / (σ + β 0 * improvedTimeSum β N)) •
        (σ • x 0 + β 0 • ∑ k ∈ Finset.Icc 1 N, (1 / β (k - 1)) • xBar k) := by
  rfl

@[simp, grind =]
theorem improvedErgodicPrimal_apply (σ : ℝ) (β : ℕ → ℝ) (x xBar : ℕ → E) (N : ℕ) :
    improvedErgodicPrimal σ β x xBar N =
      (1 / (σ + β 0 * improvedTimeSum β N)) •
        (σ • x 0 + β 0 • ∑ k ∈ Finset.Icc 1 N, (1 / β (k - 1)) • xBar k) := by
  rfl

/-- Geometric-weight ergodic primal iterate `x^N` of Algorithm 3 (`TBDA_0605.tex:917`). -/
noncomputable def accelErgodicPrimal (σ ω : ℝ) (x xBar : ℕ → E) (N : ℕ) : E :=
  (1 / (σ + ∑ k ∈ Finset.Icc 1 N, ω ^ (k - 1))) •
    (σ • x 0 + ∑ k ∈ Finset.Icc 1 N, (ω ^ (k - 1)) • xBar k)

theorem accelErgodicPrimal_def (σ ω : ℝ) (x xBar : ℕ → E) :
    accelErgodicPrimal σ ω x xBar =
      fun N ↦ (1 / (σ + ∑ k ∈ Finset.Icc 1 N, ω ^ (k - 1))) •
        (σ • x 0 + ∑ k ∈ Finset.Icc 1 N, (ω ^ (k - 1)) • xBar k) := by
  rfl

@[simp, grind =]
theorem accelErgodicPrimal_apply (σ ω : ℝ) (x xBar : ℕ → E) (N : ℕ) :
    accelErgodicPrimal σ ω x xBar N =
      (1 / (σ + ∑ k ∈ Finset.Icc 1 N, ω ^ (k - 1))) •
        (σ • x 0 + ∑ k ∈ Finset.Icc 1 N, (ω ^ (k - 1)) • xBar k) := by
  rfl

end ErgodicPrimal

section ErgodicDual

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

/-- Ergodic dual iterate `y^N := (1 / N) • ∑_{k=1}^N yTilde k` of Algorithm 1. -/
noncomputable def ergodicDual (yTilde : ℕ → F) (N : ℕ) : F :=
  (1 / (N : ℝ)) • ∑ k ∈ Finset.Icc 1 N, yTilde k

theorem ergodicDual_def (yTilde : ℕ → F) :
    ergodicDual yTilde = fun (N : ℕ) ↦ (1 / (N : ℝ)) • ∑ k ∈ Finset.Icc 1 N, yTilde k := by
  rfl

@[simp, grind =]
theorem ergodicDual_apply (yTilde : ℕ → F) (N : ℕ) :
    ergodicDual yTilde N = (1 / (N : ℝ)) • ∑ k ∈ Finset.Icc 1 N, yTilde k := by
  rfl

/-- Ergodic dual iterate `y^N` of Algorithm 2 (`TBDA_0605.tex:810`). -/
noncomputable def improvedErgodicDual (β : ℕ → ℝ) (yTilde : ℕ → F) (N : ℕ) : F :=
  (1 / improvedTimeSum β N) • ∑ k ∈ Finset.Icc 1 N, (1 / β (k - 1)) • yTilde k

theorem improvedErgodicDual_def (β : ℕ → ℝ) (yTilde : ℕ → F) :
    improvedErgodicDual β yTilde =
      fun N ↦ (1 / improvedTimeSum β N) • ∑ k ∈ Finset.Icc 1 N, (1 / β (k - 1)) • yTilde k := by
  rfl

@[simp, grind =]
theorem improvedErgodicDual_apply (β : ℕ → ℝ) (yTilde : ℕ → F) (N : ℕ) :
    improvedErgodicDual β yTilde N =
      (1 / improvedTimeSum β N) • ∑ k ∈ Finset.Icc 1 N, (1 / β (k - 1)) • yTilde k := by
  rfl

/-- Geometric-weight ergodic dual iterate `y^N` of Algorithm 3 (`TBDA_0605.tex:917`). -/
noncomputable def accelErgodicDual (ω : ℝ) (yTilde : ℕ → F) (N : ℕ) : F :=
  (1 / (∑ k ∈ Finset.Icc 1 N, ω ^ (k - 1))) • ∑ k ∈ Finset.Icc 1 N, (ω ^ (k - 1)) • yTilde k

theorem accelErgodicDual_def (ω : ℝ) (yTilde : ℕ → F) :
    accelErgodicDual ω yTilde =
      fun N ↦ (1 / (∑ k ∈ Finset.Icc 1 N, ω ^ (k - 1))) •
        ∑ k ∈ Finset.Icc 1 N, (ω ^ (k - 1)) • yTilde k := by
  rfl

@[simp, grind =]
theorem accelErgodicDual_apply (ω : ℝ) (yTilde : ℕ → F) (N : ℕ) :
    accelErgodicDual ω yTilde N =
      (1 / (∑ k ∈ Finset.Icc 1 N, ω ^ (k - 1))) •
        ∑ k ∈ Finset.Icc 1 N, (ω ^ (k - 1)) • yTilde k := by
  rfl

end ErgodicDual

end Papers.arxiv_2506_07117
