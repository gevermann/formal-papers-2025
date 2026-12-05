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

public import Papers.arxiv_2511_20783.Complexity
public import PaperLib.Optimization.NonlinearProgramming.DerivativeFree.InexactInterpError
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Model Gradient Accuracy Bridges and Function-Evaluation Complexity for Derivative-Free LOVO

Formalizes Section 4.3 (Theorem 4.8 and its model-accuracy bridges) of Schwertner and Sobral
(*A derivative-free trust-region approach for Low Order-Value Optimization problems*,
`arXiv:2511.20783v2`):

- Model gradient accuracy bridges via `InexactInterpError` (`κ_g_inexact_linear`,
  `κ_g_inexact_quadratic_determined`, `κ_g_inexact_mfn`), the assumption constructor
  `lovoAssumptionsOfGradError`, and explicit iteration bounds (`teorema_pior_caso_inexact_linear`,
  `teorema_pior_caso_inexact_quadratic_determined`, `teorema_pior_caso_inexact_mfn`).
- Worst-case function-evaluation complexity with explicit varying Lipschitz constant `L ≥ L₀`
  (`L^3` scaling):
  - `teorema_pior_caso_aval_funcoes_linear`: `O((r + n) L^3 n^3 ε^{-2})` for inexact linear models.
  - `teorema_pior_caso_aval_funcoes_quad_determined`: `O((r + n^2) L^3 n^{12} ε^{-2})` for inexact
    determined quadratic models.
  - `teorema_pior_caso_aval_funcoes_quad_mfn_tight`: sharper `O((r + p) L^3 p^6 ε^{-2})` bound
    along `mfnComplexityFilter L₀` for underdetermined MFN quadratic models.
  - `teorema_pior_caso_aval_funcoes_quad_mfn`: `O((r + p) L^3 n^{9/2} p^{15/2} ε^{-2})` bound
    deduced directly from the sharper MFN bound.

All theorems hold under standard Lean axioms.
-/

public section

open Filter Asymptotics
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_20783

section ModelBridgesAndEvalComplexity

/-- Gradient error constant `κ_g = L + (n + 1) Λ (L / 2 + κ)` for inexact linear interpolation
on an `AffineBasis`. -/
@[expose] noncomputable def κ_g_lin (n : ℕ) (L Λ κ : ℝ) : ℝ :=
  L + ((n : ℝ) + 1) * Λ * (L / 2 + κ)

lemma κ_g_lin_def (n : ℕ) (L Λ κ : ℝ) :
    κ_g_lin n L Λ κ = L + ((n : ℝ) + 1) * Λ * (L / 2 + κ) := rfl

lemma κ_g_lin_pos (n : ℕ) {L Λ κ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) :
    0 < κ_g_lin n L Λ κ := by rw [κ_g_lin_def]; positivity

private lemma κ_g_lin_ge_L (n : ℕ) {L Λ κ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) :
    L ≤ κ_g_lin n L Λ κ := by
  rw [κ_g_lin_def]
  have : 0 ≤ ((n : ℝ) + 1) * Λ * (L / 2 + κ) := by positivity
  linarith

/-- Gradient error constant for inexact quadratic interpolation on `q_pts` poised nodes without
an external `κ_B` hypothesis (`κ_B = 4 q_pts Λ (L / 2 + κ)`). -/
@[expose] noncomputable def κ_g_quad (q_pts : ℕ) (L Λ κ : ℝ) : ℝ :=
  let κ_B := 4 * (q_pts : ℝ) * Λ * (L / 2 + κ)
  L + (q_pts : ℝ) * Λ * ((L + κ_B) / 2 + κ) + κ_B

lemma κ_g_quad_def (q_pts : ℕ) (L Λ κ : ℝ) :
    κ_g_quad q_pts L Λ κ =
      let κ_B := 4 * (q_pts : ℝ) * Λ * (L / 2 + κ)
      L + (q_pts : ℝ) * Λ * ((L + κ_B) / 2 + κ) + κ_B := rfl

lemma κ_g_quad_pos (q_pts : ℕ) {L Λ κ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) :
    0 < κ_g_quad q_pts L Λ κ := by rw [κ_g_quad_def]; dsimp only; positivity

private lemma κ_g_quad_ge_L (q_pts : ℕ) {L Λ κ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) :
    L ≤ κ_g_quad q_pts L Λ κ := by
  rw [κ_g_quad_def]; dsimp only
  have : 0 ≤ (q_pts : ℝ) * Λ * ((L + 4 * (q_pts : ℝ) * Λ * (L / 2 + κ)) / 2 + κ) +
      4 * (q_pts : ℝ) * Λ * (L / 2 + κ) := by positivity
  linarith

/-- Total function evaluation bound `(q_pts + r) * iterComplexityBound params L θ ΔF κ_g ε`. -/
@[expose] noncomputable def evalComplexityBound (params : LowderParams) (q_pts r : ℕ)
    (L θ ΔF κ_g ε : ℝ) : ℝ :=
  ((q_pts + r : ℕ) : ℝ) * iterComplexityBound params L θ ΔF κ_g ε

lemma evalComplexityBound_def (params : LowderParams) (q_pts r : ℕ) (L θ ΔF κ_g ε : ℝ) :
    evalComplexityBound params q_pts r L θ ΔF κ_g ε =
      ((q_pts + r : ℕ) : ℝ) * iterComplexityBound params L θ ΔF κ_g ε := rfl

private lemma diff_and_lip_on_closedBall {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} (run : LowderRun P params) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) {L : ℝ}
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L * ‖u - v‖)
    (k : ℕ) :
    (∀ y ∈ Metric.closedBall (run.x k) (run.δ k), DifferentiableAt ℝ (P.f (run.idx k)) y) ∧
    (∀ u ∈ Metric.closedBall (run.x k) (run.δ k), ∀ v ∈ Metric.closedBall (run.x k) (run.δ k),
      ‖∇ (P.f (run.idx k)) u - ∇ (P.f (run.idx k)) v‖ ≤ L * ‖u - v‖) :=
  ⟨fun _ _ ↦ ((hf _).differentiable one_ne_zero).differentiableAt, fun u hu v hv ↦
    hlip _ u (hballs k (Metric.closedBall_subset_closedBall (run.δ_le_Δ k) hu))
      v (hballs k (Metric.closedBall_subset_closedBall (run.δ_le_Δ k) hv))⟩

/-- Model gradient accuracy bridge for inexact linear interpolation models on a `Λ`-poised
`AffineBasis` (`n + 1` points). -/
theorem κ_g_inexact_linear {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} (run : LowderRun P params) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) {L Λ κ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L * ‖u - v‖)
    (b : ℕ → AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n))) (hH : ∀ k, run.H k = 0)
    (hnodes : ∀ k (i : Fin (n + 1)), b k i ∈ Metric.closedBall (run.x k) (run.δ k))
    (hpoised : ∀ k, PaperLib.Optimization.IsLinearLambdaPoised (b k) (run.x k) (run.δ k) Λ)
    (hinterp : ∀ k (i : Fin (n + 1)),
      |run.model k (b k i) - P.f (run.idx k) (b k i)| ≤ κ * (run.δ k) ^ 2) :
    0 < κ_g_lin n L Λ κ ∧
      ∀ k, ∀ x ∈ X ∩ Metric.closedBall (run.x k) (run.δ k),
        ‖∇ (P.f (run.idx k)) x - ∇ (run.model k) x‖ ≤ κ_g_lin n L Λ κ * run.δ k := by
  refine ⟨κ_g_lin_pos n hL hΛ hκ, fun k x hx ↦ ?_⟩
  have hmodel : run.model k = Optimization.quadraticModel (run.b k) (run.g k) 0 (run.x k) := by
    funext y; rw [run.model_def, hH k]
  rw [hmodel]
  obtain ⟨hdiff, hlip_ball⟩ := diff_and_lip_on_closedBall run hballs hf hlip k
  have hinterp' : ∀ i : Fin (n + 1),
      |Optimization.quadraticModel (run.b k) (run.g k) 0 (run.x k) (b k i) -
        P.f (run.idx k) (b k i)| ≤ κ * (run.δ k) ^ 2 := fun i ↦ by
    simpa only [← hmodel] using hinterp k i
  have hbd := PaperLib.Optimization.norm_grad_sub_inexact_linear (run.δ_pos k) hΛ hL.le hκ
    hdiff hlip_ball (hnodes k) (hpoised k) hinterp' hx.2
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← κ_g_lin_def] using hbd

/-- Model gradient accuracy bridge for inexact determined quadratic interpolation models on a
`Λ`-poised `P_2^n`-unisolvent stencil of size `n (n + 3) / 2 + 1`. -/
theorem κ_g_inexact_quadratic_determined {n r : ℕ} [NeZero r] {m : Type*} [Fintype m]
    [DecidableEq m] {P : LovoProblem n r} {params : LowderParams} (run : LowderRun P params)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) {L Λ κ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L * ‖u - v‖)
    (hcard : Fintype.card m = n * (n + 3) / 2 + 1)
    (c : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin n)) (H_mat : ℕ → Matrix.SymmFrobenius (Fin n))
    (hmodel : ∀ k, run.model k = Optimization.quadraticModel (c k) (g k)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (H_mat k).toMatrix) (run.x k))
    (nodes : ℕ → m → EuclideanSpace ℝ (Fin n))
    (hunis : ∀ k, PaperLib.Optimization.IsQuadUnisolvent (run.x k) (nodes k))
    (hnodes : ∀ k (i : m), nodes k i ∈ Metric.closedBall (run.x k) (run.δ k))
    (hlag : ∀ k (i : m), ∃ (c_i : ℝ) (g_i : EuclideanSpace ℝ (Fin n))
      (H_i : Matrix.SymmFrobenius (Fin n)),
      (∀ j : m, Optimization.quadraticModel c_i g_i
        (Matrix.toEuclideanCLM (𝕜 := ℝ) H_i.toMatrix) (run.x k) (nodes k j) =
        if j = i then 1 else 0) ∧
      ∀ x ∈ Metric.closedBall (run.x k) (run.δ k),
        |Optimization.quadraticModel c_i g_i
          (Matrix.toEuclideanCLM (𝕜 := ℝ) H_i.toMatrix) (run.x k) x| ≤ Λ)
    (hinterp : ∀ k (i : m),
      |run.model k (nodes k i) - P.f (run.idx k) (nodes k i)| ≤ κ * (run.δ k) ^ 2) :
    0 < κ_g_quad (n * (n + 3) / 2 + 1) L Λ κ ∧
      ∀ k, ∀ x ∈ X ∩ Metric.closedBall (run.x k) (run.δ k),
        ‖∇ (P.f (run.idx k)) x - ∇ (run.model k) x‖ ≤
          κ_g_quad (n * (n + 3) / 2 + 1) L Λ κ * run.δ k := by
  refine ⟨κ_g_quad_pos _ hL hΛ hκ, fun k x hx ↦ ?_⟩
  rw [hmodel k]
  obtain ⟨hdiff, hlip_ball⟩ := diff_and_lip_on_closedBall run hballs hf hlip k
  have hinterp' : ∀ i : m,
      |Optimization.quadraticModel (c k) (g k)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (H_mat k).toMatrix) (run.x k) (nodes k i) -
        P.f (run.idx k) (nodes k i)| ≤ κ * (run.δ k) ^ 2 := fun i ↦ by
    simpa only [← hmodel k] using hinterp k i
  have hbd := PaperLib.Optimization.norm_grad_sub_inexact_quadratic_determined
    (run.δ_pos k) hΛ hL.le hκ (by simpa only [Fintype.card_fin] using hcard)
    (hunis k) hdiff hlip_ball (hnodes k) (hlag k) hinterp' hx.2
  dsimp only at hbd; rw [hcard] at hbd
  simpa only [← κ_g_quad_def] using hbd

/-- Model gradient accuracy bridge for inexact underdetermined minimum Frobenius norm (MFN)
quadratic interpolation models on a `Λ`-poised stencil of `p + 1` points. -/
theorem κ_g_inexact_mfn {n r p : ℕ} [NeZero r] {m : Type*} [Fintype m] [DecidableEq m]
    {P : LovoProblem n r} {params : LowderParams} (run : LowderRun P params)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) {L Λ κ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L * ‖u - v‖)
    (hcard : Fintype.card m = p + 1)
    (nodes : ℕ → m → EuclideanSpace ℝ (Fin n)) (vals : ℕ → m → ℝ)
    (hmodel : ∀ k,
      run.model k = PaperLib.Optimization.mfnInterpQuadratic (run.x k) (nodes k) (vals k))
    (hnodes : ∀ k (i : m), nodes k i ∈ Metric.closedBall (run.x k) (run.δ k))
    (hpoised : ∀ k, PaperLib.Optimization.IsLambdaPoised (run.x k) (nodes k) (run.δ k) Λ)
    (hvals : ∀ k (i : m), |vals k i - P.f (run.idx k) (nodes k i)| ≤ κ * (run.δ k) ^ 2) :
    0 < κ_g_quad (p + 1) L Λ κ ∧
      ∀ k, ∀ x ∈ X ∩ Metric.closedBall (run.x k) (run.δ k),
        ‖∇ (P.f (run.idx k)) x - ∇ (run.model k) x‖ ≤ κ_g_quad (p + 1) L Λ κ * run.δ k := by
  refine ⟨κ_g_quad_pos _ hL hΛ hκ, fun k x hx ↦ ?_⟩
  rw [hmodel k]
  obtain ⟨hdiff, hlip_ball⟩ := diff_and_lip_on_closedBall run hballs hf hlip k
  have hbd := PaperLib.Optimization.norm_grad_sub_inexact_mfn (vals k)
    (run.δ_pos k) hΛ hL.le hκ hdiff hlip_ball (hnodes k) (hpoised k) (hvals k) hx.2
  dsimp only at hbd; rw [hcard] at hbd
  simpa only [← κ_g_quad_def] using hbd

/-- Explicit `LovoAssumptions` constructor from a verified `grad_error` bound, linking the
inexact interpolation gradient bounds directly to `teorema_pior_caso_explicit`. -/
noncomputable def lovoAssumptionsOfGradError {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX_open : IsOpen X) (hX_bdd : Bornology.IsBounded X)
    (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) (L_comp : Fin r → ℝ) (hL_pos : ∀ i, 0 < L_comp i)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L_comp i * ‖u - v‖)
    (M_comp : Fin r → ℝ) (hf_bdd : ∀ i : Fin r, ∀ x ∈ P.Ω, M_comp i ≤ P.f i x)
    (κ_g : ℝ) (hκ_g : 0 < κ_g)
    (hgrad : ∀ k, ∀ x ∈ X ∩ Metric.closedBall (run.x k) (run.δ k),
      ‖∇ (P.f (run.idx k)) x - ∇ (run.model k) x‖ ≤ κ_g * run.δ k)
    (θ : ℝ) (hθ : 0 < θ)
    (hsuff : ∀ k, run.δ k ≤ params.β * run.π k →
      run.model k (run.x k) - run.model k (run.x k + run.d k) ≥
        θ * run.π k * min (run.π k / (1 + ‖run.H k‖)) (min (run.Δ k) 1)) :
    LovoAssumptions P params run where
  X := X; X_open := hX_open; X_bdd := hX_bdd; balls_subset := hballs; f_contDiff := hf
  L_comp := L_comp; L_comp_pos := hL_pos; grad_lip := hlip; M_comp := M_comp
  f_bdd_below := hf_bdd; κ_g := κ_g; κ_g_pos := hκ_g; grad_error := hgrad
  θ := θ; θ_pos := hθ; sufficient_decrease := hsuff

private lemma sup_lip_on_X {n r : ℕ} [NeZero r] {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin r → EuclideanSpace ℝ (Fin n) → ℝ} (L_comp : Fin r → ℝ) (hL_pos : ∀ i, 0 < L_comp i)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (f i) u - ∇ (f i) v‖ ≤ L_comp i * ‖u - v‖) :
    let L := Finset.univ.sup' Finset.univ_nonempty L_comp
    0 < L ∧ ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (f i) u - ∇ (f i) v‖ ≤ L * ‖u - v‖ :=
  ⟨(hL_pos 0).trans_le (Finset.le_sup' L_comp (Finset.mem_univ 0)), fun i u hu v hv ↦
    (hlip i u hu v hv).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L_comp (Finset.mem_univ i)) (norm_nonneg _))⟩

/-- Explicit iteration bound under inexact linear interpolation models. -/
theorem teorema_pior_caso_inexact_linear {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} {run : LowderRun P params} (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX_open : IsOpen X) (hX_bdd : Bornology.IsBounded X)
    (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) (L_comp : Fin r → ℝ) (hL_pos : ∀ i, 0 < L_comp i)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L_comp i * ‖u - v‖)
    (M_comp : Fin r → ℝ) (hf_bdd : ∀ i : Fin r, ∀ x ∈ P.Ω, M_comp i ≤ P.f i x)
    (θ : ℝ) (hθ : 0 < θ)
    (hsuff : ∀ k, run.δ k ≤ params.β * run.π k →
      run.model k (run.x k) - run.model k (run.x k + run.d k) ≥
        θ * run.π k * min (run.π k / (1 + ‖run.H k‖)) (min (run.Δ k) 1))
    {Λ κ : ℝ} (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ)
    (b : ℕ → AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n))) (hH : ∀ k, run.H k = 0)
    (hnodes : ∀ k (i : Fin (n + 1)), b k i ∈ Metric.closedBall (run.x k) (run.δ k))
    (hpoised : ∀ k, PaperLib.Optimization.IsLinearLambdaPoised (b k) (run.x k) (run.δ k) Λ)
    (hinterp : ∀ k (i : Fin (n + 1)),
      |run.model k (b k i) - P.f (run.idx k) (b k i)| ≤ κ * (run.δ k) ^ 2)
    {ε : ℝ} (hε : 0 < ε) {k_ε : ℕ} (hπf : ∀ k < k_ε, ε ≤ run.πf k) :
    let L := Finset.univ.sup' Finset.univ_nonempty L_comp
    let M_inf := Finset.univ.inf' Finset.univ_nonempty M_comp
    (k_ε : ℝ) ≤ iterComplexityBound params L θ (fmin P.f (run.x 0) - M_inf)
      (κ_g_lin n L Λ κ) ε := by
  obtain ⟨hL, hlipL⟩ := sup_lip_on_X L_comp hL_pos hlip
  obtain ⟨hκ_pos, hgrad⟩ :=
    κ_g_inexact_linear run hballs hf hL hΛ hκ hlipL b hH hnodes hpoised hinterp
  exact teorema_pior_caso_explicit (lovoAssumptionsOfGradError X hX_open hX_bdd hballs hf
    L_comp hL_pos hlip M_comp hf_bdd _ hκ_pos hgrad θ hθ hsuff) hε hπf

/-- Explicit iteration bound under inexact determined quadratic interpolation models. -/
theorem teorema_pior_caso_inexact_quadratic_determined {n r : ℕ} [NeZero r] {m : Type*}
    [Fintype m] [DecidableEq m] {P : LovoProblem n r} {params : LowderParams}
    {run : LowderRun P params} (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX_open : IsOpen X) (hX_bdd : Bornology.IsBounded X)
    (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) (L_comp : Fin r → ℝ) (hL_pos : ∀ i, 0 < L_comp i)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L_comp i * ‖u - v‖)
    (M_comp : Fin r → ℝ) (hf_bdd : ∀ i : Fin r, ∀ x ∈ P.Ω, M_comp i ≤ P.f i x)
    (θ : ℝ) (hθ : 0 < θ)
    (hsuff : ∀ k, run.δ k ≤ params.β * run.π k →
      run.model k (run.x k) - run.model k (run.x k + run.d k) ≥
        θ * run.π k * min (run.π k / (1 + ‖run.H k‖)) (min (run.Δ k) 1))
    {Λ κ : ℝ} (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (hcard : Fintype.card m = n * (n + 3) / 2 + 1)
    (c : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin n)) (H_mat : ℕ → Matrix.SymmFrobenius (Fin n))
    (hmodel : ∀ k, run.model k = Optimization.quadraticModel (c k) (g k)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (H_mat k).toMatrix) (run.x k))
    (nodes : ℕ → m → EuclideanSpace ℝ (Fin n))
    (hunis : ∀ k, PaperLib.Optimization.IsQuadUnisolvent (run.x k) (nodes k))
    (hnodes : ∀ k (i : m), nodes k i ∈ Metric.closedBall (run.x k) (run.δ k))
    (hlag : ∀ k (i : m), ∃ (c_i : ℝ) (g_i : EuclideanSpace ℝ (Fin n))
      (H_i : Matrix.SymmFrobenius (Fin n)),
      (∀ j : m, Optimization.quadraticModel c_i g_i
        (Matrix.toEuclideanCLM (𝕜 := ℝ) H_i.toMatrix) (run.x k) (nodes k j) =
        if j = i then 1 else 0) ∧
      ∀ x ∈ Metric.closedBall (run.x k) (run.δ k),
        |Optimization.quadraticModel c_i g_i
          (Matrix.toEuclideanCLM (𝕜 := ℝ) H_i.toMatrix) (run.x k) x| ≤ Λ)
    (hinterp : ∀ k (i : m),
      |run.model k (nodes k i) - P.f (run.idx k) (nodes k i)| ≤ κ * (run.δ k) ^ 2)
    {ε : ℝ} (hε : 0 < ε) {k_ε : ℕ} (hπf : ∀ k < k_ε, ε ≤ run.πf k) :
    let L := Finset.univ.sup' Finset.univ_nonempty L_comp
    let M_inf := Finset.univ.inf' Finset.univ_nonempty M_comp
    (k_ε : ℝ) ≤ iterComplexityBound params L θ (fmin P.f (run.x 0) - M_inf)
      (κ_g_quad (n * (n + 3) / 2 + 1) L Λ κ) ε := by
  obtain ⟨hL, hlipL⟩ := sup_lip_on_X L_comp hL_pos hlip
  obtain ⟨hκ_pos, hgrad⟩ := κ_g_inexact_quadratic_determined run hballs hf hL hΛ hκ hlipL
    hcard c g H_mat hmodel nodes hunis hnodes hlag hinterp
  exact teorema_pior_caso_explicit (lovoAssumptionsOfGradError X hX_open hX_bdd hballs hf
    L_comp hL_pos hlip M_comp hf_bdd _ hκ_pos hgrad θ hθ hsuff) hε hπf

/-- Explicit iteration bound under inexact underdetermined MFN quadratic interpolation models. -/
theorem teorema_pior_caso_inexact_mfn {n r p : ℕ} [NeZero r] {m : Type*} [Fintype m]
    [DecidableEq m] {P : LovoProblem n r} {params : LowderParams} {run : LowderRun P params}
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX_open : IsOpen X) (hX_bdd : Bornology.IsBounded X)
    (hballs : ∀ k, Metric.closedBall (run.x k) (run.Δ k) ⊆ X)
    (hf : ∀ i : Fin r, ContDiff ℝ 1 (P.f i)) (L_comp : Fin r → ℝ) (hL_pos : ∀ i, 0 < L_comp i)
    (hlip : ∀ i : Fin r, ∀ u ∈ X, ∀ v ∈ X, ‖∇ (P.f i) u - ∇ (P.f i) v‖ ≤ L_comp i * ‖u - v‖)
    (M_comp : Fin r → ℝ) (hf_bdd : ∀ i : Fin r, ∀ x ∈ P.Ω, M_comp i ≤ P.f i x)
    (θ : ℝ) (hθ : 0 < θ)
    (hsuff : ∀ k, run.δ k ≤ params.β * run.π k →
      run.model k (run.x k) - run.model k (run.x k + run.d k) ≥
        θ * run.π k * min (run.π k / (1 + ‖run.H k‖)) (min (run.Δ k) 1))
    {Λ κ : ℝ} (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (hcard : Fintype.card m = p + 1)
    (nodes : ℕ → m → EuclideanSpace ℝ (Fin n)) (vals : ℕ → m → ℝ)
    (hmodel : ∀ k,
      run.model k = PaperLib.Optimization.mfnInterpQuadratic (run.x k) (nodes k) (vals k))
    (hnodes : ∀ k (i : m), nodes k i ∈ Metric.closedBall (run.x k) (run.δ k))
    (hpoised : ∀ k, PaperLib.Optimization.IsLambdaPoised (run.x k) (nodes k) (run.δ k) Λ)
    (hvals : ∀ k (i : m), |vals k i - P.f (run.idx k) (nodes k i)| ≤ κ * (run.δ k) ^ 2)
    {ε : ℝ} (hε : 0 < ε) {k_ε : ℕ} (hπf : ∀ k < k_ε, ε ≤ run.πf k) :
    let L := Finset.univ.sup' Finset.univ_nonempty L_comp
    let M_inf := Finset.univ.inf' Finset.univ_nonempty M_comp
    (k_ε : ℝ) ≤ iterComplexityBound params L θ (fmin P.f (run.x 0) - M_inf)
      (κ_g_quad (p + 1) L Λ κ) ε := by
  obtain ⟨hL, hlipL⟩ := sup_lip_on_X L_comp hL_pos hlip
  obtain ⟨hκ_pos, hgrad⟩ :=
    κ_g_inexact_mfn run hballs hf hL hΛ hκ hlipL hcard nodes vals hmodel hnodes hpoised hvals
  exact teorema_pior_caso_explicit (lovoAssumptionsOfGradError X hX_open hX_bdd hballs hf
    L_comp hL_pos hlip M_comp hf_bdd _ hκ_pos hgrad θ hθ hsuff) hε hπf

private lemma eventually_Ioi_zero_le_one : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ≤ 1 :=
  ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le

private lemma κ_g_quad_le {L₀ L Λ κ : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ)
    {q_pts : ℕ} (hq : 1 ≤ q_pts) :
    κ_g_quad q_pts L Λ κ ≤
      (1 + 5 * Λ * (1 / 2 + κ / L₀) + 2 * Λ ^ 2 * (1 / 2 + κ / L₀)) * L * (q_pts : ℝ) ^ 2 := by
  have hL_pos : 0 < L := hL₀.trans_le hL
  have hq1 : (1 : ℝ) ≤ (q_pts : ℝ) := by exact_mod_cast hq
  have hq2 : (q_pts : ℝ) ≤ (q_pts : ℝ) ^ 2 := by nlinarith
  have hq12 : (1 : ℝ) ≤ (q_pts : ℝ) ^ 2 := by nlinarith
  have hκ_le : κ ≤ (κ / L₀) * L := by
    calc κ = (κ / L₀) * L₀ := (div_mul_cancel₀ κ hL₀.ne').symm
      _ ≤ (κ / L₀) * L := mul_le_mul_of_nonneg_left hL (div_nonneg hκ hL₀.le)
  have hLκ : L / 2 + κ ≤ (1 / 2 + κ / L₀) * L := by
    calc L / 2 + κ ≤ L / 2 + (κ / L₀) * L := add_le_add le_rfl hκ_le
      _ = (1 / 2 + κ / L₀) * L := by ring
  rw [κ_g_quad_def]; dsimp only
  have hrewrite :
      L + (q_pts : ℝ) * Λ * ((L + 4 * (q_pts : ℝ) * Λ * (L / 2 + κ)) / 2 + κ) +
          4 * (q_pts : ℝ) * Λ * (L / 2 + κ) =
        L + 5 * Λ * (L / 2 + κ) * (q_pts : ℝ) +
          2 * Λ ^ 2 * (L / 2 + κ) * (q_pts : ℝ) ^ 2 := by
    ring
  rw [hrewrite]
  have h1 : L ≤ L * (q_pts : ℝ) ^ 2 := le_mul_of_one_le_right hL_pos.le hq12
  have h2 : 5 * Λ * (L / 2 + κ) * (q_pts : ℝ) ≤
      5 * Λ * ((1 / 2 + κ / L₀) * L) * (q_pts : ℝ) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hLκ (by positivity)) hq2 (by positivity) (by positivity)
  have h3 : 2 * Λ ^ 2 * (L / 2 + κ) * (q_pts : ℝ) ^ 2 ≤
      2 * Λ ^ 2 * ((1 / 2 + κ / L₀) * L) * (q_pts : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLκ (by positivity)) (by positivity)
  calc L + 5 * Λ * (L / 2 + κ) * (q_pts : ℝ) + 2 * Λ ^ 2 * (L / 2 + κ) * (q_pts : ℝ) ^ 2
      ≤ L * (q_pts : ℝ) ^ 2 + 5 * Λ * ((1 / 2 + κ / L₀) * L) * (q_pts : ℝ) ^ 2 +
          2 * Λ ^ 2 * ((1 / 2 + κ / L₀) * L) * (q_pts : ℝ) ^ 2 :=
        add_le_add (add_le_add h1 h2) h3
    _ = (1 + 5 * Λ * (1 / 2 + κ / L₀) + 2 * Λ ^ 2 * (1 / 2 + κ / L₀)) * L * (q_pts : ℝ) ^ 2 := by
        ring

/-- Filter on `((ℕ × ℕ × ℕ) × ℝ) × ℝ` encoding `(((n, p, r), L), ε)` with `1 ≤ n < p < n(n+3)/2`,
`1 ≤ r`, `L₀ ≤ L`, and `ε → 0^+` for underdetermined MFN quadratic evaluation complexity. -/
@[expose] def mfnComplexityFilter (L₀ : ℝ) : Filter (((ℕ × ℕ × ℕ) × ℝ) × ℝ) :=
  ((Filter.principal
      { t : ℕ × ℕ × ℕ |
        1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.1 * (t.1 + 3) / 2 ∧ 1 ≤ t.2.2 }) ×ˢ
    Filter.principal (Set.Ici L₀)) ×ˢ
    nhdsWithin 0 (Set.Ioi 0)

lemma mfnComplexityFilter_def (L₀ : ℝ) :
    mfnComplexityFilter L₀ =
      ((Filter.principal
          { t : ℕ × ℕ × ℕ |
            1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.1 * (t.1 + 3) / 2 ∧ 1 ≤ t.2.2 }) ×ˢ
        Filter.principal (Set.Ici L₀)) ×ˢ
        nhdsWithin 0 (Set.Ioi 0) := rfl

/-- Non-emptiness (`NeBot`) of `mfnComplexityFilter L₀`. -/
theorem neBot_mfnComplexityFilter (L₀ : ℝ) : Filter.NeBot (mfnComplexityFilter L₀) := by
  have hS : Filter.NeBot (Filter.principal
      { t : ℕ × ℕ × ℕ |
        1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.1 * (t.1 + 3) / 2 ∧ 1 ≤ t.2.2 }) :=
    Filter.principal_neBot_iff.mpr ⟨(2, 3, 1), ⟨by decide, by decide, by decide, by decide⟩⟩
  have hL : Filter.NeBot (Filter.principal (Set.Ici L₀)) :=
    Filter.principal_neBot_iff.mpr ⟨L₀, le_rfl⟩
  exact Filter.prod_neBot.mpr ⟨Filter.prod_neBot.mpr ⟨hS, hL⟩, inferInstance⟩

private lemma eval_isBigO_of_kappa_bound {α : Type*} {F : Filter ((α × ℝ) × ℝ)}
    (params : LowderParams) {θ ΔF L₀ : ℝ} (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hL₀ : 0 < L₀)
    (eval_fn r_fn : α → ℕ) (κ_fn : α → ℝ → ℝ) (g_fn base_ev : α → ℝ) (M_g C_ev : ℝ)
    (hCev : 0 < C_ev)
    (hL_ge : ∀ᶠ x in F, L₀ ≤ x.1.2)
    (hL_le_κ : ∀ᶠ x in F, x.1.2 ≤ κ_fn x.1.1 x.1.2)
    (hκ_le : ∀ᶠ x in F, κ_fn x.1.1 x.1.2 ≤ M_g * x.1.2 * g_fn x.1.1)
    (hg_ge : ∀ᶠ x in F, 1 ≤ g_fn x.1.1)
    (hev_le : ∀ᶠ x in F, ((eval_fn x.1.1 + r_fn x.1.1 : ℕ) : ℝ) ≤ C_ev * base_ev x.1.1)
    (hε0 : ∀ᶠ x in F, 0 < x.2) (hε1 : ∀ᶠ x in F, x.2 ≤ 1) :
    (fun x : (α × ℝ) × ℝ ↦
      evalComplexityBound params (eval_fn x.1.1) (r_fn x.1.1) x.1.2 θ ΔF (κ_fn x.1.1 x.1.2) x.2)
      =O[F]
      (fun x : (α × ℝ) × ℝ ↦ base_ev x.1.1 * x.1.2 ^ 3 * (g_fn x.1.1) ^ 3 * x.2 ^ (-2 : ℤ)) := by
  obtain ⟨C_it, _, hit⟩ := exists_bound_iterComplexityBound params hθ hΔF hL₀
  refine Asymptotics.IsBigO.of_bound (C_ev * C_it * M_g ^ 3) ?_
  filter_upwards [hL_ge, hL_le_κ, hκ_le, hg_ge, hev_le, hε0, hε1]
    with x hxL_ge hxL_le_κ hxκ_le hxg hxe hxε0 hxε1
  set U := M_g * x.1.2 * g_fn x.1.1
  have hxL_pos : 0 < x.1.2 := hL₀.trans_le hxL_ge
  have hxκ_pos : 0 < κ_fn x.1.1 x.1.2 := hxL_pos.trans_le hxL_le_κ
  have hL_le_U : x.1.2 ≤ U := hxL_le_κ.trans hxκ_le
  have hit_U : iterComplexityBound params x.1.2 θ ΔF U x.2 ≤
      C_it * (U * U ^ 2 * x.2 ^ (-2 : ℤ)) := by
    have hbd := hit (hxL_ge.trans hL_le_U) hxL_pos hxε0 hxε1
    rwa [max_eq_left hL_le_U] at hbd
  have hit_ub := (iterComplexityBound_mono params hxL_pos.le le_rfl hθ le_rfl hΔF le_rfl
    hxκ_pos.le hxκ_le hxε0).trans hit_U
  have hit_x := iterComplexityBound_nonneg (L := x.1.2) params hθ hΔF hxκ_pos.le hxε0
  have hbase_nn : 0 ≤ base_ev x.1.1 := by
    have : (0 : ℝ) ≤ ((eval_fn x.1.1 + r_fn x.1.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hg_nn : 0 ≤ g_fn x.1.1 := zero_le_one.trans hxg
  rw [evalComplexityBound_def, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hit_x),
    Real.norm_of_nonneg (by positivity)]
  calc ((eval_fn x.1.1 + r_fn x.1.1 : ℕ) : ℝ) *
          iterComplexityBound params x.1.2 θ ΔF (κ_fn x.1.1 x.1.2) x.2
      ≤ (C_ev * base_ev x.1.1) * (C_it * (U * U ^ 2 * x.2 ^ (-2 : ℤ))) :=
        mul_le_mul hxe hit_ub hit_x (mul_nonneg hCev.le hbase_nn)
    _ = C_ev * C_it * M_g ^ 3 *
          (base_ev x.1.1 * x.1.2 ^ 3 * (g_fn x.1.1) ^ 3 * x.2 ^ (-2 : ℤ)) := by
        dsimp only [U]; ring

/-- Worst-case function evaluation complexity is `O((r + n) L^3 n^3 ε^{-2})` uniformly for
`1 ≤ n`, `1 ≤ r`, `L₀ ≤ L`, and `ε → 0^+` for inexact linear interpolation models
(`n + 1` points). -/
theorem teorema_pior_caso_aval_funcoes_linear (params : LowderParams)
    {θ ΔF Λ κ L₀ : ℝ} (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (hL₀ : 0 < L₀) :
    (fun x : ((ℕ × ℕ) × ℝ) × ℝ ↦
      evalComplexityBound params (x.1.1.1 + 1) x.1.1.2 x.1.2 θ ΔF
        (κ_g_lin x.1.1.1 x.1.2 Λ κ) x.2)
      =O[((Filter.principal (Set.Ici (1 : ℕ)) ×ˢ Filter.principal (Set.Ici (1 : ℕ))) ×ˢ
          Filter.principal (Set.Ici L₀)) ×ˢ nhdsWithin 0 (Set.Ioi 0)]
      (fun x : ((ℕ × ℕ) × ℝ) × ℝ ↦
        ((x.1.1.2 : ℝ) + (x.1.1.1 : ℝ)) * x.1.2 ^ 3 * (x.1.1.1 : ℝ) ^ 3 * x.2 ^ (-2 : ℤ)) := by
  let F : Filter (((ℕ × ℕ) × ℝ) × ℝ) :=
    ((Filter.principal (Set.Ici (1 : ℕ)) ×ˢ Filter.principal (Set.Ici (1 : ℕ))) ×ˢ
      Filter.principal (Set.Ici L₀)) ×ˢ nhdsWithin 0 (Set.Ioi 0)
  let M_g : ℝ := 1 + 2 * Λ * (1 / 2 + κ / L₀)
  have hn1 : ∀ᶠ x in F, 1 ≤ x.1.1.1 :=
    (((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inl _).prod_inl _).prod_inl _
  have hL_ge : ∀ᶠ x in F, L₀ ≤ x.1.2 :=
    ((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inr _).prod_inl _
  refine eval_isBigO_of_kappa_bound (α := ℕ × ℕ) (F := F) params hθ hΔF hL₀
    (fun p ↦ p.1 + 1) (fun p ↦ p.2) (fun p L ↦ κ_g_lin p.1 L Λ κ)
    (fun p ↦ (p.1 : ℝ)) (fun p ↦ (p.2 : ℝ) + (p.1 : ℝ)) M_g 2 zero_lt_two hL_ge
    (hL_ge.mono fun _ hxL ↦ κ_g_lin_ge_L _ (hL₀.trans_le hxL) hΛ hκ) ?_
    (hn1.mono fun _ hx ↦ by exact_mod_cast hx) ?_
    ((eventually_nhdsWithin_of_forall fun _ hx ↦ hx).prod_inr _)
    (eventually_Ioi_zero_le_one.prod_inr _)
  · filter_upwards [hn1, hL_ge] with x hx hxL
    have hn : (1 : ℝ) ≤ (x.1.1.1 : ℝ) := by exact_mod_cast hx
    have hL_pos : 0 < x.1.2 := hL₀.trans_le hxL
    have hκ_le : κ ≤ (κ / L₀) * x.1.2 := by
      calc κ = (κ / L₀) * L₀ := (div_mul_cancel₀ κ hL₀.ne').symm
        _ ≤ (κ / L₀) * x.1.2 := mul_le_mul_of_nonneg_left hxL (div_nonneg hκ hL₀.le)
    have hLκ : x.1.2 / 2 + κ ≤ (1 / 2 + κ / L₀) * x.1.2 := by
      calc x.1.2 / 2 + κ ≤ x.1.2 / 2 + (κ / L₀) * x.1.2 := add_le_add le_rfl hκ_le
        _ = (1 / 2 + κ / L₀) * x.1.2 := by ring
    rw [κ_g_lin_def]
    have h1 : x.1.2 ≤ x.1.2 * (x.1.1.1 : ℝ) := le_mul_of_one_le_right hL_pos.le hn
    have h2 : ((x.1.1.1 : ℝ) + 1) * Λ * (x.1.2 / 2 + κ) ≤
        (2 * (x.1.1.1 : ℝ)) * Λ * ((1 / 2 + κ / L₀) * x.1.2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hΛ) hLκ (by positivity) (by positivity)
    calc x.1.2 + ((x.1.1.1 : ℝ) + 1) * Λ * (x.1.2 / 2 + κ)
        ≤ x.1.2 * (x.1.1.1 : ℝ) + (2 * (x.1.1.1 : ℝ)) * Λ * ((1 / 2 + κ / L₀) * x.1.2) :=
          add_le_add h1 h2
      _ = M_g * x.1.2 * (x.1.1.1 : ℝ) := by dsimp only [M_g]; ring
  · exact hn1.mono fun x hxn ↦ by
      exact_mod_cast (by omega : x.1.1.1 + 1 + x.1.1.2 ≤ 2 * (x.1.1.2 + x.1.1.1))

/-- Worst-case function evaluation complexity is `O((r + n^2) L^3 n^{12} ε^{-2})` uniformly for
`1 ≤ n`, `1 ≤ r`, `L₀ ≤ L`, and `ε → 0^+` for inexact determined quadratic interpolation models
(`n(n+3)/2 + 1` points). -/
theorem teorema_pior_caso_aval_funcoes_quad_determined (params : LowderParams)
    {θ ΔF Λ κ L₀ : ℝ} (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (hL₀ : 0 < L₀) :
    (fun x : ((ℕ × ℕ) × ℝ) × ℝ ↦
      evalComplexityBound params (x.1.1.1 * (x.1.1.1 + 3) / 2 + 1) x.1.1.2 x.1.2 θ ΔF
        (κ_g_quad (x.1.1.1 * (x.1.1.1 + 3) / 2 + 1) x.1.2 Λ κ) x.2)
      =O[((Filter.principal (Set.Ici (1 : ℕ)) ×ˢ Filter.principal (Set.Ici (1 : ℕ))) ×ˢ
          Filter.principal (Set.Ici L₀)) ×ˢ nhdsWithin 0 (Set.Ioi 0)]
      (fun x : ((ℕ × ℕ) × ℝ) × ℝ ↦
        ((x.1.1.2 : ℝ) + (x.1.1.1 : ℝ) ^ 2) * x.1.2 ^ 3 * (x.1.1.1 : ℝ) ^ 12 *
          x.2 ^ (-2 : ℤ)) := by
  let F : Filter (((ℕ × ℕ) × ℝ) × ℝ) :=
    ((Filter.principal (Set.Ici (1 : ℕ)) ×ˢ Filter.principal (Set.Ici (1 : ℕ))) ×ˢ
      Filter.principal (Set.Ici L₀)) ×ˢ nhdsWithin 0 (Set.Ioi 0)
  let C_q : ℝ := 1 + 5 * Λ * (1 / 2 + κ / L₀) + 2 * Λ ^ 2 * (1 / 2 + κ / L₀)
  let M_q : ℝ := 9 * C_q
  have hn1 : ∀ᶠ x in F, 1 ≤ x.1.1.1 :=
    (((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inl _).prod_inl _).prod_inl _
  have hL_ge : ∀ᶠ x in F, L₀ ≤ x.1.2 :=
    ((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inr _).prod_inl _
  have hκ_ev : ∀ᶠ x in F,
      κ_g_quad (x.1.1.1 * (x.1.1.1 + 3) / 2 + 1) x.1.2 Λ κ ≤
        M_q * x.1.2 * (x.1.1.1 : ℝ) ^ 4 := by
    filter_upwards [hn1, hL_ge] with x hx hxL
    have hdiv : x.1.1.1 * (x.1.1.1 + 3) / 2 ≤ 2 * x.1.1.1 ^ 2 :=
      Nat.div_le_of_le_mul (by nlinarith)
    have hxsq : 1 ≤ x.1.1.1 ^ 2 := by nlinarith
    have hq_real : ((x.1.1.1 * (x.1.1.1 + 3) / 2 + 1 : ℕ) : ℝ) ≤ 3 * (x.1.1.1 : ℝ) ^ 2 := by
      exact_mod_cast (by omega : x.1.1.1 * (x.1.1.1 + 3) / 2 + 1 ≤ 3 * x.1.1.1 ^ 2)
    have hsq : ((x.1.1.1 * (x.1.1.1 + 3) / 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (x.1.1.1 : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hq_real 2).trans_eq (by ring)
    have hC_q : 0 ≤ C_q := by dsimp only [C_q]; positivity
    calc κ_g_quad (x.1.1.1 * (x.1.1.1 + 3) / 2 + 1) x.1.2 Λ κ
        ≤ C_q * x.1.2 * ((x.1.1.1 * (x.1.1.1 + 3) / 2 + 1 : ℕ) : ℝ) ^ 2 :=
          κ_g_quad_le hL₀ hxL hΛ hκ (by omega)
      _ ≤ C_q * x.1.2 * (9 * (x.1.1.1 : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hC_q (hL₀.trans_le hxL).le)
      _ = M_q * x.1.2 * (x.1.1.1 : ℝ) ^ 4 := by dsimp only [M_q]; ring
  have hev_ev : ∀ᶠ x in F,
      ((x.1.1.1 * (x.1.1.1 + 3) / 2 + 1 + x.1.1.2 : ℕ) : ℝ) ≤
        3 * ((x.1.1.2 : ℝ) + (x.1.1.1 : ℝ) ^ 2) := by
    refine hn1.mono fun x hx ↦ ?_
    have hdiv : x.1.1.1 * (x.1.1.1 + 3) / 2 ≤ 2 * x.1.1.1 ^ 2 :=
      Nat.div_le_of_le_mul (by nlinarith)
    have hxsq : 1 ≤ x.1.1.1 ^ 2 := by nlinarith
    exact_mod_cast
      (by omega : x.1.1.1 * (x.1.1.1 + 3) / 2 + 1 + x.1.1.2 ≤ 3 * (x.1.1.2 + x.1.1.1 ^ 2))
  have hbase :
      (fun x : ((ℕ × ℕ) × ℝ) × ℝ ↦
        evalComplexityBound params (x.1.1.1 * (x.1.1.1 + 3) / 2 + 1) x.1.1.2 x.1.2 θ ΔF
          (κ_g_quad (x.1.1.1 * (x.1.1.1 + 3) / 2 + 1) x.1.2 Λ κ) x.2)
        =O[F]
        (fun x : ((ℕ × ℕ) × ℝ) × ℝ ↦
          ((x.1.1.2 : ℝ) + (x.1.1.1 : ℝ) ^ 2) * x.1.2 ^ 3 * ((x.1.1.1 : ℝ) ^ 4) ^ 3 *
            x.2 ^ (-2 : ℤ)) :=
    eval_isBigO_of_kappa_bound (α := ℕ × ℕ) (F := F) params hθ hΔF hL₀
      (fun p ↦ p.1 * (p.1 + 3) / 2 + 1) (fun p ↦ p.2)
      (fun p L ↦ κ_g_quad (p.1 * (p.1 + 3) / 2 + 1) L Λ κ) (fun p ↦ (p.1 : ℝ) ^ 4)
      (fun p ↦ (p.2 : ℝ) + (p.1 : ℝ) ^ 2) M_q 3 (by norm_num) hL_ge
      (hL_ge.mono fun _ hxL ↦ κ_g_quad_ge_L _ (hL₀.trans_le hxL) hΛ hκ) hκ_ev
      (hn1.mono fun _ hx ↦ one_le_pow₀ (by exact_mod_cast hx)) hev_ev
      ((eventually_nhdsWithin_of_forall fun _ hx ↦ hx).prod_inr _)
      (eventually_Ioi_zero_le_one.prod_inr _)
  exact hbase.congr_right fun _ ↦ by ring

/-- Tight worst-case function evaluation complexity `O((r + p) L^3 p^6 ε^{-2})` along
`mfnComplexityFilter L₀` for `p + 1`-point inexact underdetermined MFN quadratic models, via
`Optimization.norm_grad_sub_inexact_mfn`. -/
theorem teorema_pior_caso_aval_funcoes_quad_mfn_tight (params : LowderParams)
    {θ ΔF Λ κ L₀ : ℝ} (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (hL₀ : 0 < L₀) :
    (fun x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ ↦
      evalComplexityBound params (x.1.1.2.1 + 1) x.1.1.2.2 x.1.2 θ ΔF
        (κ_g_quad (x.1.1.2.1 + 1) x.1.2 Λ κ) x.2)
      =O[mfnComplexityFilter L₀]
      (fun x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ ↦
        ((x.1.1.2.2 : ℝ) + (x.1.1.2.1 : ℝ)) * x.1.2 ^ 3 * (x.1.1.2.1 : ℝ) ^ 6 *
          x.2 ^ (-2 : ℤ)) := by
  let C_q : ℝ := 1 + 5 * Λ * (1 / 2 + κ / L₀) + 2 * Λ ^ 2 * (1 / 2 + κ / L₀)
  let M_mfn : ℝ := 4 * C_q
  have hS : ∀ᶠ x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ in mfnComplexityFilter L₀,
      1 ≤ x.1.1.1 ∧ x.1.1.1 < x.1.1.2.1 ∧ x.1.1.2.1 < x.1.1.1 * (x.1.1.1 + 3) / 2 ∧
        1 ≤ x.1.1.2.2 :=
    ((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inl _).prod_inl _
  have hL_ge : ∀ᶠ x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ in mfnComplexityFilter L₀, L₀ ≤ x.1.2 :=
    ((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inr _).prod_inl _
  have hp1 := hS.mono fun _ h ↦ (lt_of_le_of_lt h.1 h.2.1).le
  have hbase :
      (fun x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ ↦
        evalComplexityBound params (x.1.1.2.1 + 1) x.1.1.2.2 x.1.2 θ ΔF
          (κ_g_quad (x.1.1.2.1 + 1) x.1.2 Λ κ) x.2)
        =O[mfnComplexityFilter L₀]
        (fun x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ ↦
          ((x.1.1.2.2 : ℝ) + (x.1.1.2.1 : ℝ)) * x.1.2 ^ 3 * ((x.1.1.2.1 : ℝ) ^ 2) ^ 3 *
            x.2 ^ (-2 : ℤ)) := by
    refine eval_isBigO_of_kappa_bound (α := ℕ × ℕ × ℕ) (F := mfnComplexityFilter L₀) params
      hθ hΔF hL₀ (fun t ↦ t.2.1 + 1) (fun t ↦ t.2.2) (fun t L ↦ κ_g_quad (t.2.1 + 1) L Λ κ)
      (fun t ↦ (t.2.1 : ℝ) ^ 2) (fun t ↦ (t.2.2 : ℝ) + (t.2.1 : ℝ)) M_mfn 2 zero_lt_two hL_ge
      (hL_ge.mono fun _ hxL ↦ κ_g_quad_ge_L _ (hL₀.trans_le hxL) hΛ hκ) ?_
      (hp1.mono fun _ hx ↦ one_le_pow₀ (by exact_mod_cast hx)) ?_
      ((eventually_nhdsWithin_of_forall fun _ hx ↦ hx).prod_inr _)
      (eventually_Ioi_zero_le_one.prod_inr _)
    · filter_upwards [hp1, hL_ge] with x hx hxL
      have hp1_le : ((x.1.1.2.1 + 1 : ℕ) : ℝ) ≤ 2 * (x.1.1.2.1 : ℝ) := by
        exact_mod_cast (by omega : x.1.1.2.1 + 1 ≤ 2 * x.1.1.2.1)
      have hsq : ((x.1.1.2.1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (x.1.1.2.1 : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hp1_le 2).trans_eq (by ring)
      have hC_q : 0 ≤ C_q := by dsimp only [C_q]; positivity
      calc κ_g_quad (x.1.1.2.1 + 1) x.1.2 Λ κ
          ≤ C_q * x.1.2 * ((x.1.1.2.1 + 1 : ℕ) : ℝ) ^ 2 := κ_g_quad_le hL₀ hxL hΛ hκ (by omega)
        _ ≤ C_q * x.1.2 * (4 * (x.1.1.2.1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg hC_q (hL₀.trans_le hxL).le)
        _ = M_mfn * x.1.2 * (x.1.1.2.1 : ℝ) ^ 2 := by dsimp only [M_mfn]; ring
    · exact hp1.mono fun x hx ↦ by
        exact_mod_cast (by omega : x.1.1.2.1 + 1 + x.1.1.2.2 ≤ 2 * (x.1.1.2.2 + x.1.1.2.1))
  exact hbase.congr_right fun _ ↦ by ring

/-- Worst-case function evaluation complexity `O((r + p) L^3 n^{9/2} p^{15/2} ε^{-2})` along
`mfnComplexityFilter L₀` for underdetermined MFN quadratic models (`1 ≤ n < p < n(n+3)/2`),
deduced directly from `teorema_pior_caso_aval_funcoes_quad_mfn_tight`. -/
theorem teorema_pior_caso_aval_funcoes_quad_mfn (params : LowderParams)
    {θ ΔF Λ κ L₀ : ℝ} (hθ : 0 < θ) (hΔF : 0 ≤ ΔF) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (hL₀ : 0 < L₀) :
    (fun x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ ↦
      evalComplexityBound params (x.1.1.2.1 + 1) x.1.1.2.2 x.1.2 θ ΔF
        (κ_g_quad (x.1.1.2.1 + 1) x.1.2 Λ κ) x.2)
      =O[mfnComplexityFilter L₀]
      (fun x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ ↦
        ((x.1.1.2.2 : ℝ) + (x.1.1.2.1 : ℝ)) * x.1.2 ^ 3 * (x.1.1.1 : ℝ) ^ ((9 : ℝ) / 2) *
          (x.1.1.2.1 : ℝ) ^ ((15 : ℝ) / 2) * x.2 ^ (-2 : ℤ)) := by
  refine (teorema_pior_caso_aval_funcoes_quad_mfn_tight params hθ hΔF hΛ hκ hL₀).trans
    (Asymptotics.IsBigO.of_bound 1 ?_)
  have hS : ∀ᶠ x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ in mfnComplexityFilter L₀,
      1 ≤ x.1.1.1 ∧ x.1.1.1 < x.1.1.2.1 ∧ x.1.1.2.1 < x.1.1.1 * (x.1.1.1 + 3) / 2 ∧
        1 ≤ x.1.1.2.2 :=
    ((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inl _).prod_inl _
  have hL_ge : ∀ᶠ x : ((ℕ × ℕ × ℕ) × ℝ) × ℝ in mfnComplexityFilter L₀, L₀ ≤ x.1.2 :=
    ((Filter.eventually_principal.mpr fun _ h ↦ h).prod_inr _).prod_inl _
  filter_upwards [hS, hL_ge, (eventually_nhdsWithin_of_forall fun _ hx ↦ hx).prod_inr _]
    with x ⟨hx_n, hx_np, _, _⟩ hxL hx_ε0
  have hL_pos : 0 < x.1.2 := hL₀.trans_le hxL
  have hn_ge : (1 : ℝ) ≤ (x.1.1.1 : ℝ) := by exact_mod_cast hx_n
  have hp_ge : (1 : ℝ) ≤ (x.1.1.2.1 : ℝ) := by exact_mod_cast (lt_of_le_of_lt hx_n hx_np).le
  have hp_rpow : (x.1.1.2.1 : ℝ) ^ 6 ≤ (x.1.1.2.1 : ℝ) ^ ((15 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (x.1.1.2.1 : ℝ) 6]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge (by norm_num)
  have hp6_le :
      (x.1.1.2.1 : ℝ) ^ 6 ≤
        (x.1.1.1 : ℝ) ^ ((9 : ℝ) / 2) * (x.1.1.2.1 : ℝ) ^ ((15 : ℝ) / 2) :=
    hp_rpow.trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hn_ge (by norm_num)))
  rw [one_mul, Real.norm_of_nonneg (by positivity :
      0 ≤ ((x.1.1.2.2 : ℝ) + (x.1.1.2.1 : ℝ)) * x.1.2 ^ 3 * (x.1.1.2.1 : ℝ) ^ 6 *
        x.2 ^ (-2 : ℤ)),
    Real.norm_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hp6_le
    (by positivity : 0 ≤ ((x.1.1.2.2 : ℝ) + (x.1.1.2.1 : ℝ)) * x.1.2 ^ 3)
  exact (mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ x.2 ^ (-2 : ℤ))).trans_eq
    (by ring)

end ModelBridgesAndEvalComplexity

end Papers.arxiv_2511_20783
