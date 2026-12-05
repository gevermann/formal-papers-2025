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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2506_07117.Defs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Section 3.3: Global Convergence and Ergodic `O(1 / N)` Rate of TBDA

Formalizes Section 3.3 (`\label{le1}`, `\label{th2}`, `\label{remark3}`, Theorem 3.4 `\eqref{eq22}`,
and Remark 3.5) of Jintao Yu and Hongjin He, *"A Triple-Bregman Balanced Primal-Dual Algorithm for
Saddle Point Problems"* (`arXiv:2506.07117v1`), under standard Lean axioms.

## Main declarations

- `tbda_one_step_descent_sharp`, `tbda_one_step_descent`: Lemma 3.1 (`\label{le1}`, `\eqref{eq12}`).
- `tbdaLyapunov`, `tbda_asymptotic_regularity`, `tbda_global_convergence`,
  `tbda_global_convergence_of_strongConvex`: Theorem 3.2 (`\label{th2}`, `\eqref{eq19}`,
  `\eqref{eq16}`) on proper real Hilbert spaces.
- `opNorm_adjoint_comp_self_eq_sq`, `tbdaDissipativeTerm_euclidean`, `euclidean_step_size_case_I`,
  `euclidean_step_size_case_IIa`, `euclidean_step_size_case_IIb`: Remark 3.3 (`\label{remark3}`).
- `tbda_ergodic_convergence_rate`, `tbda_ergodic_convergence_rate_of_eqs`,
  `tbda_ergodic_convergence_rate_euclidean`: Theorem 3.4 (`\eqref{eq22}`) and Remark 3.5.

## Source correspondence

Read against `TBDA_0605.tex` (`arXiv:2506.07117v1`): Lemma 3.1
(`TBDA_0605.tex:473–569`), Theorem 3.2 (`TBDA_0605.tex:572–635`), Remark 3.3
(`TBDA_0605.tex:641–735`), and Theorem 3.4 / Remark 3.5 (`TBDA_0605.tex:737–770`).

## Formalization notes

Theorem 3.4 (`\eqref{eq22}`, `TBDA_0605.tex:737–751`) omits a step-size hypothesis ensuring
nonnegativity of the dissipative term subtracted in Lemma 3.1 when summing `\eqref{eq12}`
(`\eqref{eq23}`); `tbda_ergodic_convergence_rate` makes `∀ k < N, 0 ≤ tbdaDissipativeTerm ...`
explicit, discharged in `tbda_ergodic_convergence_rate_of_eqs` and
`tbda_ergodic_convergence_rate_euclidean` under `\eqref{eqs}` and Remark 3.3 `\eqref{c6}`. See
`README.md#formalization-notes`.
-/

public section

open Filter Set Optimization
open scoped Asymptotics BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2506_07117

private lemma convexOn_add_inner_zero_sub {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set E}
    {f ψ : E → ℝ} (hf : ConvexOn ℝ X f) (A : E →L[ℝ] F) (y : F) :
    ConvexOn ℝ X (fun x ↦ (f x + ⟪A x, y⟫_ℝ) - 0 * ψ x) := by
  have hlin : ConvexOn ℝ X (fun x : E ↦ ⟪A x, y⟫_ℝ) := ⟨hf.1, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]; rfl⟩
  exact (hf.add hlin).congr fun _ _ ↦ by simp

private lemma convexOn_sub_inner_zero_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Set F} {g φ : F → ℝ} (hg : ConvexOn ℝ Y g) (w : F) :
    ConvexOn ℝ Y (fun y ↦ (g y - ⟪w, y⟫_ℝ) - 0 * φ y) := by
  have hlin : ConvexOn ℝ Y (fun y : F ↦ -⟪w, y⟫_ℝ) := ⟨hg.1, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [inner_add_right, inner_smul_right, smul_eq_mul]; linarith⟩
  exact (hg.add hlin).congr fun _ _ ↦ by simp [sub_eq_add_neg]

private lemma bregmanDivergence_nonneg_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {s : Set H} {φ : H → ℝ} (hφ_cvx : ConvexOn ℝ s φ) (hφ_d : Differentiable ℝ φ)
    {x y : H} (hx : x ∈ s) (hy : y ∈ s) : 0 ≤ bregmanDivergence φ x y := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt hφ_cvx.1
    (fun z _ ↦ (hφ_d z).hasFDerivAt.hasFDerivWithinAt)).mp hφ_cvx x hx y hy
  rw [bregmanDivergence_def]; linarith

private lemma isTBDASeq_mem {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Set E} {Y : Set F} {f ψ : E → ℝ}
    {g φ φ₂ : F → ℝ} {A : E →L[ℝ] F} {σ γ μ τ : ℝ} {x xBar : ℕ → E} {yTilde y : ℕ → F}
    (hseq : IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y) (k : ℕ) :
    x k ∈ X ∧ y k ∈ Y ∧ yTilde (k + 1) ∈ Y := by
  rcases isTBDASeq_iff.mp hseq with ⟨hx0, hy0, hstep⟩
  refine ⟨?_, ?_, (isTBDAStep_iff.mp (hstep k)).1⟩
  · cases k with | zero => exact hx0 | succ n => exact (isTBDAStep_iff.mp (hstep n)).2.2.1
  · cases k with | zero => exact hy0 | succ n => exact (isTBDAStep_iff.mp (hstep n)).2.2.2.2.2.1

private lemma uniform_avg_Icc_mem_and_le {H : Type*} [AddCommGroup H] [Module ℝ H] {s : Set H}
    {h : H → ℝ} (hh : ConvexOn ℝ s h) {u : ℕ → H} {N : ℕ} (hN : 0 < N)
    (hu : ∀ k ∈ Finset.Icc 1 N, u k ∈ s) : (1 / (N : ℝ)) • (∑ k ∈ Finset.Icc 1 N, u k) ∈ s ∧
      (N : ℝ) * h ((1 / (N : ℝ)) • ∑ k ∈ Finset.Icc 1 N, u k) ≤ ∑ k ∈ Finset.Icc 1 N, h (u k) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw0 : ∀ k ∈ Finset.Icc 1 N, (0 : ℝ) ≤ 1 / (N : ℝ) := fun _ _ ↦ by positivity
  have hw1 : ∑ _k ∈ Finset.Icc 1 N, (1 / (N : ℝ)) = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul,
      mul_one_div_cancel hN_pos.ne']
  have hsm := (Finset.smul_sum (r := 1 / (N : ℝ)) (s := Finset.Icc 1 N) (f := u)).symm
  have hj := mul_le_mul_of_nonneg_left (hh.map_sum_le hw0 hw1 hu) hN_pos.le
  simp only [hsm, smul_eq_mul, ← Finset.mul_sum] at hj
  rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at hj
  exact ⟨hsm ▸ hh.1.sum_mem hw0 hw1 hu, hj⟩

private lemma norm_sub_sq_le_two_mul_add {H : Type*} [SeminormedAddCommGroup H] (a b c : H) :
    ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a b c) 2
  nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖)]

section EuclideanStepSizes

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Euclidean specialization `\eqref{con1}` (`TBDA_0605.tex:646–648`) of `tbdaDissipativeTerm`. -/
theorem tbdaDissipativeTerm_euclidean (A : E →L[ℝ] F) (σ γ μ τ : ℝ) (x_k x_next : E)
    (y_k yTilde_next y_next : F) :
    tbdaDissipativeTerm A (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) σ γ μ τ x_k x_next y_k yTilde_next y_next =
      (γ / 2) * ‖y_next - yTilde_next‖ ^ 2 + (γ / 2) * ‖yTilde_next - y_k‖ ^ 2 +
        (τ / 2 - γ / 2) * ‖y_next - y_k‖ ^ 2 + (μ * (1 + 2 * σ) / 2) * ‖x_next - x_k‖ ^ 2 -
        (1 + σ) * ⟪A (x_next - x_k), y_next - yTilde_next⟫_ℝ := by
  rw [tbdaDissipativeTerm_def]; simp only [bregmanDivergence_half_norm_sq, norm_sub_rev x_k x_next]
  ring

private lemma exists_pos_c_of_dual_quad_lb (A : E →L[ℝ] F) {θ σ γ μ p q : ℝ} (hσ : 0 ≤ σ)
    (hp : 0 < p) (hq : 0 < q) (hgap : (1 + σ) ^ 2 * ‖A‖ ^ 2 < p * (μ * (1 + 2 * σ)))
    (hdual : ∀ y_k yTilde y_next : F, (p / 2) * ‖y_next - yTilde‖ ^ 2 +
      (q / 2) * ‖yTilde - y_k‖ ^ 2 ≤ (γ / 2) * ‖y_next - yTilde‖ ^ 2 +
      (γ / 2) * ‖yTilde - y_k‖ ^ 2 + ((θ * γ) / 2 - γ / 2) * ‖y_next - y_k‖ ^ 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ (x_k x_next : E) (y_k yTilde_next y_next : F),
      c₁ * bregmanDivergence (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x_next x_k +
        c₂ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) y_next yTilde_next +
        c₃ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) yTilde_next y_k ≤
      tbdaDissipativeTerm A (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) σ γ μ (θ * γ) x_k x_next y_k yTilde_next y_next := by
  set lb : ℝ := (1 + σ) ^ 2 * ‖A‖ ^ 2 / p
  have hlb_nn : 0 ≤ lb := by dsimp [lb]; positivity
  have hlb_lt : lb < μ * (1 + 2 * σ) := (div_lt_iff₀ hp).mpr (by linarith)
  set α : ℝ := (lb + μ * (1 + 2 * σ)) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hc2_pos : 0 < p - ‖A‖ ^ 2 * (1 + σ) ^ 2 / α := by
    have hlt : lb < α := by dsimp [α]; linarith
    rw [sub_pos, div_lt_iff₀ hα_pos]; dsimp [lb] at hlt; rw [div_lt_iff₀ hp] at hlt; linarith
  refine ⟨μ * (1 + 2 * σ) - α, by dsimp [α]; linarith, p - ‖A‖ ^ 2 * (1 + σ) ^ 2 / α, hc2_pos,
    q, hq, fun x_k x_next y_k yTilde y_next ↦ ?_⟩
  rw [tbdaDissipativeTerm_euclidean]; simp only [bregmanDivergence_half_norm_sq]
  have hcs := mul_le_mul_of_nonneg_left ((real_inner_le_norm (A (x_next - x_k))
    (y_next - yTilde)).trans (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)))
    (show 0 ≤ 1 + σ by linarith)
  have hyoung : (1 + σ) * (‖A‖ * ‖x_next - x_k‖ * ‖y_next - yTilde‖) ≤
      (α / 2) * ‖x_next - x_k‖ ^ 2 +
        (‖A‖ ^ 2 * (1 + σ) ^ 2 / α) * ((1 / 2 : ℝ) * ‖y_next - yTilde‖ ^ 2) := by
    rw [← sub_nonneg, show (α / 2) * ‖x_next - x_k‖ ^ 2 +
      (‖A‖ ^ 2 * (1 + σ) ^ 2 / α) * ((1 / 2 : ℝ) * ‖y_next - yTilde‖ ^ 2) -
      (1 + σ) * (‖A‖ * ‖x_next - x_k‖ * ‖y_next - yTilde‖) =
      (α * ‖x_next - x_k‖ - ‖A‖ * (1 + σ) * ‖y_next - yTilde‖) ^ 2 / (2 * α) by
        field_simp; ring]; positivity
  linarith [hdual y_k yTilde y_next]

/-- Remark 3.3, Case I (`\eqref{eq:rem1-3}`, `\eqref{c6}`, `TBDA_0605.tex:676–693, 728`). -/
theorem euclidean_step_size_case_I (A : E →L[ℝ] F) {θ σ γ μ : ℝ} (hθ1 : 1 / 2 < θ) (hθ2 : θ < 1)
    (hσ : 0 ≤ σ) (hγ : 0 < γ) :
    (‖A‖ ^ 2 ≤ (1 + σ) ^ 2 / ((1 + 2 * σ) * (2 * θ - 1)) * ‖A‖ ^ 2 ∧
      (A ≠ 0 → ‖A‖ ^ 2 < (1 + σ) ^ 2 / ((1 + 2 * σ) * (2 * θ - 1)) * ‖A‖ ^ 2)) ∧
      ((1 + σ) ^ 2 / ((1 + 2 * σ) * (2 * θ - 1)) * ‖A‖ ^ 2 < μ * γ →
        ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ (x_k x_next : E) (y_k yTilde_next y_next : F),
          c₁ * bregmanDivergence (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x_next x_k +
            c₂ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) y_next yTilde_next +
            c₃ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) yTilde_next y_k ≤
          tbdaDissipativeTerm A (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
            (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) σ γ μ (θ * γ) x_k x_next y_k yTilde_next y_next) := by
  have hden : 0 < (1 + 2 * σ) * (2 * θ - 1) := mul_pos (by linarith) (by linarith)
  have hgt : 1 < (1 + σ) ^ 2 / ((1 + 2 * σ) * (2 * θ - 1)) :=
    (one_lt_div hden).mpr (by nlinarith [sq_nonneg σ])
  refine ⟨⟨by nlinarith [sq_nonneg ‖A‖], fun hA ↦ ?_⟩, fun hcond ↦ ?_⟩
  · have hAsq : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA); nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hden] at hcond
    refine exists_pos_c_of_dual_quad_lb A hσ (p := γ * (2 * θ - 1)) (q := γ * (2 * θ - 1))
      (mul_pos hγ (by linarith)) (mul_pos hγ (by linarith)) (by linarith) fun y_k yTilde y_next ↦ ?_
    linarith [mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul_add y_next yTilde y_k)
      (show 0 ≤ (1 - θ) * γ / 2 by nlinarith)]

/-- Remark 3.3, Case IIa (`\eqref{c2}`, `\eqref{c6}`, `TBDA_0605.tex:707–718, 729`). -/
theorem euclidean_step_size_case_IIa (A : E →L[ℝ] F) {θ σ γ μ : ℝ} (hθ1 : 1 ≤ θ) (hθ2 : θ < 2)
    (hσ : 0 ≤ σ) (hγ : 0 < γ) :
    ((2 / 3 : ℝ) * ‖A‖ ^ 2 ≤ 2 * (1 + σ) ^ 2 / ((θ + 1) * (1 + 2 * σ)) * ‖A‖ ^ 2 ∧
      (A ≠ 0 → (2 / 3 : ℝ) * ‖A‖ ^ 2 < 2 * (1 + σ) ^ 2 / ((θ + 1) * (1 + 2 * σ)) * ‖A‖ ^ 2)) ∧
      (2 * (1 + σ) ^ 2 / ((θ + 1) * (1 + 2 * σ)) * ‖A‖ ^ 2 < μ * γ →
        ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ (x_k x_next : E) (y_k yTilde_next y_next : F),
          c₁ * bregmanDivergence (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x_next x_k +
            c₂ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) y_next yTilde_next +
            c₃ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) yTilde_next y_k ≤
          tbdaDissipativeTerm A (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
            (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) σ γ μ (θ * γ) x_k x_next y_k yTilde_next y_next) := by
  have hden : 0 < (θ + 1) * (1 + 2 * σ) := mul_pos (by linarith) (by linarith)
  have hgt : (2 / 3 : ℝ) < 2 * (1 + σ) ^ 2 / ((θ + 1) * (1 + 2 * σ)) :=
    (lt_div_iff₀ hden).mpr (by nlinarith [sq_nonneg σ])
  refine ⟨⟨by nlinarith [sq_nonneg ‖A‖], fun hA ↦ ?_⟩, fun hcond ↦ ?_⟩
  · have hAsq : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA); nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hden] at hcond
    refine exists_pos_c_of_dual_quad_lb A hσ (p := (θ + 1) * γ / 2) (q := (2 - θ) * γ)
      (by positivity) (mul_pos (by linarith) hγ) (by linarith) fun y_k yTilde y_next ↦ ?_
    have htri := norm_sub_sq_le_two_mul_add y_next y_k yTilde
    rw [norm_sub_rev y_k yTilde] at htri
    linarith [mul_le_mul_of_nonneg_left htri (show 0 ≤ (θ - 1) * γ / 4 by nlinarith)]

/-- Remark 3.3, Case IIb (`\eqref{c1}`, `\eqref{c6}`, `TBDA_0605.tex:720–723, 730`). -/
theorem euclidean_step_size_case_IIb (A : E →L[ℝ] F) {θ σ γ μ : ℝ} (hθ : 2 ≤ θ) (hσ : 0 ≤ σ)
    (hγ : 0 < γ) :
    (2 / 3 : ℝ) * ‖A‖ ^ 2 ≤ 2 * (1 + σ) ^ 2 / (3 + 6 * σ) * ‖A‖ ^ 2 ∧
      (2 * (1 + σ) ^ 2 / (3 + 6 * σ) * ‖A‖ ^ 2 < μ * γ →
        ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∀ (x_k x_next : E) (y_k yTilde_next y_next : F),
          c₁ * bregmanDivergence (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x_next x_k +
            c₂ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) y_next yTilde_next +
            c₃ * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) yTilde_next y_k ≤
          tbdaDissipativeTerm A (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
            (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) σ γ μ (θ * γ) x_k x_next y_k yTilde_next y_next) := by
  have hden : 0 < 3 + 6 * σ := by linarith
  have hge : (2 / 3 : ℝ) ≤ 2 * (1 + σ) ^ 2 / (3 + 6 * σ) :=
    (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg σ])
  refine ⟨by nlinarith [sq_nonneg ‖A‖], fun hcond ↦ ?_⟩
  have hμ : 0 < μ := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hcond) hγ.le
  set r : ℝ := 2 * (1 + σ) ^ 2 * ‖A‖ ^ 2 / (μ * γ * (1 + 2 * σ))
  have hr_lt3 : r < 3 := by
    dsimp [r]; rw [div_lt_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden] at hcond; linarith
  set θ' : ℝ := max 1 ((r + 1) / 2)
  have hθ'2 : θ' < 2 := max_lt (by norm_num) (by linarith)
  have hcond' : 2 * (1 + σ) ^ 2 / ((θ' + 1) * (1 + 2 * σ)) * ‖A‖ ^ 2 < μ * γ := by
    have hr_lt : r < θ' + 1 := by
      have h := le_max_right 1 ((r + 1) / 2); dsimp [θ'] at h ⊢; linarith
    dsimp [r] at hr_lt; rw [div_lt_iff₀ (by positivity)] at hr_lt
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos (by linarith [le_max_left 1 ((r + 1) / 2)])
      (by linarith))]; linarith
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, heqs'⟩ :=
    (euclidean_step_size_case_IIa A (le_max_left _ _) hθ'2 hσ hγ).2 hcond'
  refine ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, fun x_k x_next y_k yTilde y_next ↦ (heqs' x_k x_next y_k
    yTilde y_next).trans ?_⟩
  have hθ'_le : θ' ≤ θ := hθ'2.le.trans hθ
  rw [tbdaDissipativeTerm_euclidean, tbdaDissipativeTerm_euclidean]
  linarith [mul_le_mul_of_nonneg_right (show θ' * γ / 2 - γ / 2 ≤ θ * γ / 2 - γ / 2 by nlinarith)
    (sq_nonneg ‖y_next - y_k‖)]

end EuclideanStepSizes

section OneStepAndErgodic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Sharp Lemma 3.1 (`\label{le1}`, `TBDA_0605.tex:562–567`) retaining `tbdaDissipativeTerm`. -/
theorem tbda_one_step_descent_sharp {X : Set E} {Y : Set F} {f ψ : E → ℝ} {g φ φ₂ : F → ℝ}
    {A : E →L[ℝ] F} {σ γ μ τ : ℝ} {xHat x_k x_next xBar_next : E} {yHat y_k yTilde_next y_next : F}
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hφ₂ : Differentiable ℝ φ₂) (hσ : 0 ≤ σ) (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y) (hx_k : x_k ∈ X)
    (hstep : IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next) :
    τ * bregmanDivergence φ₂ yHat y_next + μ * bregmanDivergence ψ xHat x_next +
        dualGap g A xHat yHat yTilde_next + (σ + 1) * primalGap f A xHat yHat x_next ≤
      τ * bregmanDivergence φ₂ yHat y_k + μ * bregmanDivergence ψ xHat x_k +
        σ * primalGap f A xHat yHat x_k -
        tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ x_k x_next y_k yTilde_next y_next := by
  rcases isTBDAStep_iff.mp hstep with ⟨hyt_m, hyt_min, hx_m, hx_min, hxBar_eq, hy_m, hy_min⟩
  rw [dualSubproblemObj_eq_nonsmoothBregmanProxObj] at hyt_min hy_min
  rw [primalSubproblemObj_eq_nonsmoothBregmanProxObj] at hx_min
  have h1 := nonsmoothBregmanProxObj_three_point_le hg.1 hyt_m hy_m hyt_min
    (convexOn_sub_inner_zero_sub hg (A x_k)) (hφ yTilde_next) (hφ yTilde_next)
  have h2 := nonsmoothBregmanProxObj_three_point_le hg.1 hy_m hyHat hy_min
    (convexOn_sub_inner_zero_sub hg (A xBar_next)) (hφ₂ y_next) (hφ₂ y_next)
  have h3a := nonsmoothBregmanProxObj_three_point_le hf.1 hx_m hxHat hx_min
    (convexOn_add_inner_zero_sub hf A yTilde_next) (hψ x_next) (hψ x_next)
  have h3b0 := nonsmoothBregmanProxObj_three_point_le hf.1 hx_m hx_k hx_min
    (convexOn_add_inner_zero_sub hf A yTilde_next) (hψ x_next) (hψ x_next)
  simp only [zero_mul, add_zero, bregmanDivergence_self, zero_sub] at h1 h2 h3a h3b0
  have h3b := mul_le_mul_of_nonneg_left h3b0 hσ
  have hinner : (g yTilde_next - ⟪A x_k, yTilde_next⟫_ℝ - (g y_next - ⟪A x_k, y_next⟫_ℝ)) +
      (g y_next - ⟪A xBar_next, y_next⟫_ℝ - (g yHat - ⟪A xBar_next, yHat⟫_ℝ)) +
      (f x_next + ⟪A x_next, yTilde_next⟫_ℝ - (f xHat + ⟪A xHat, yTilde_next⟫_ℝ)) +
      σ * (f x_next + ⟪A x_next, yTilde_next⟫_ℝ - (f x_k + ⟪A x_k, yTilde_next⟫_ℝ)) =
      dualGap g A xHat yHat yTilde_next + (σ + 1) * primalGap f A xHat yHat x_next -
        σ * primalGap f A xHat yHat x_k - (1 + σ) * ⟪A (x_next - x_k), y_next - yTilde_next⟫_ℝ := by
    rw [hxBar_eq, dualGap_apply, primalGap_apply, primalGap_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_smul_left,
      inner_sub_right, inner_neg_right, RCLike.conj_to_real]
    rw [real_inner_comm yTilde_next (A xHat), real_inner_comm yHat (A xHat)]; ring
  rw [tbdaDissipativeTerm_def]; linarith

/-- Lemma 3.1 (`\label{le1}`, `\eqref{eq12}`, `TBDA_0605.tex:473–480`). -/
theorem tbda_one_step_descent {X : Set E} {Y : Set F} {f ψ : E → ℝ} {g φ φ₂ : F → ℝ}
    {A : E →L[ℝ] F} {σ γ μ τ : ℝ} {xHat x_k x_next xBar_next : E} {yHat y_k yTilde_next y_next : F}
    (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hφ_cvx : ConvexOn ℝ Y φ) (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (hφ₂ : Differentiable ℝ φ₂) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ)
    (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y) (hx_k : x_k ∈ X) (hy_k : y_k ∈ Y)
    (hstep : IsTBDAStep X Y f g A φ ψ φ₂ σ γ μ τ x_k y_k yTilde_next x_next xBar_next y_next) :
    τ * bregmanDivergence φ₂ yHat y_next + μ * bregmanDivergence ψ xHat x_next +
        dualGap g A xHat yHat yTilde_next + (σ + 1) * primalGap f A xHat yHat x_next ≤
      τ * bregmanDivergence φ₂ yHat y_k + μ * bregmanDivergence ψ xHat x_k +
        σ * primalGap f A xHat yHat x_k -
        (τ * bregmanDivergence φ₂ y_next y_k - γ * bregmanDivergence φ y_next y_k) -
        (μ * (1 + σ) * bregmanDivergence ψ x_next x_k + μ * σ * bregmanDivergence ψ x_k x_next +
          γ * bregmanDivergence φ y_next yTilde_next -
          (1 + σ) * ⟪A (x_next - x_k), y_next - yTilde_next⟫_ℝ) := by
  have hsharp := tbda_one_step_descent_sharp hf hg hφ hψ hφ₂ hσ hxHat hyHat hx_k hstep
  have hnn := mul_nonneg hγ (bregmanDivergence_nonneg_of_convexOn hφ_cvx hφ
    (isTBDAStep_iff.mp hstep).1 hy_k)
  rw [tbdaDissipativeTerm_def] at hsharp; linarith

/-- TBDA Lyapunov energy `a_k` (`\eqref{eq20}`, `TBDA_0605.tex:598`). -/
noncomputable def tbdaLyapunov (f : E → ℝ) (A : E →L[ℝ] F) (ψ : E → ℝ) (φ₂ : F → ℝ)
    (σ μ τ : ℝ) (xHat : E) (yHat : F) (x_k : E) (y_k : F) : ℝ :=
  τ * bregmanDivergence φ₂ yHat y_k + μ * bregmanDivergence ψ xHat x_k +
    σ * primalGap f A xHat yHat x_k

/-- Unapplied definitional equality for `tbdaLyapunov`. -/
theorem tbdaLyapunov_def (f : E → ℝ) (A : E →L[ℝ] F) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ μ τ : ℝ)
    (xHat : E) (yHat : F) : tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat = fun x_k y_k ↦
      τ * bregmanDivergence φ₂ yHat y_k + μ * bregmanDivergence ψ xHat x_k +
        σ * primalGap f A xHat yHat x_k := by rfl

/-- Pointwise evaluation of `tbdaLyapunov`. -/
@[simp, grind =]
theorem tbdaLyapunov_apply (f : E → ℝ) (A : E →L[ℝ] F) (ψ : E → ℝ) (φ₂ : F → ℝ) (σ μ τ : ℝ)
    (xHat : E) (yHat : F) (x_k : E) (y_k : F) :
    tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat x_k y_k = τ * bregmanDivergence φ₂ yHat y_k +
      μ * bregmanDivergence ψ xHat x_k + σ * primalGap f A xHat yHat x_k := by rfl

/-- Lyapunov descent (`\eqref{eq19}`), monotonicity, and asymptotic Bregman / primal-gap regularity
(`\eqref{eq16}`, `TBDA_0605.tex:591–611`) on real Hilbert spaces `E, F` under `\eqref{eqs}`. -/
theorem tbda_asymptotic_regularity {X : Set E} {Y : Set F} {f ψ : E → ℝ} {g φ φ₂ : F → ℝ}
    {A : E →L[ℝ] F} {σ γ μ τ c₁ c₂ c₃ : ℝ} {xHat : E} {yHat : F} {x xBar : ℕ → E}
    {yTilde y : ℕ → F} (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hφ_cvx : ConvexOn ℝ Y φ)
    (hφ : Differentiable ℝ φ) (hψ_cvx : ConvexOn ℝ X ψ) (hψ : Differentiable ℝ ψ)
    (hφ₂_cvx : ConvexOn ℝ Y φ₂) (hφ₂ : Differentiable ℝ φ₂) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ)
    (hτ : 0 ≤ τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat)
    (hseq : IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y)
    (heqs : ∀ k, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
      c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
      c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
      tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ (x k) (x (k + 1)) (y k) (yTilde (k + 1)) (y (k + 1))) :
    (∀ k, dualGap g A xHat yHat (yTilde (k + 1)) + primalGap f A xHat yHat (x (k + 1)) +
        tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x (k + 1)) (y (k + 1)) ≤
      tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x k) (y k) -
        (c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
          c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
          c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k))) ∧
      Antitone (fun k ↦ tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x k) (y k)) ∧
      (∀ k, 0 ≤ tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x k) (y k)) ∧
      Tendsto (fun k ↦ bregmanDivergence φ (yTilde (k + 1)) (y k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ bregmanDivergence ψ (x (k + 1)) (x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ bregmanDivergence φ (y (k + 1)) (yTilde (k + 1))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ primalGap f A xHat yHat (x k)) atTop (𝓝 0) := by
  obtain ⟨hP_nn, hD_nn⟩ := (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxHat hyHat).mp hsad
  have hm := isTBDASeq_mem hseq
  let a : ℕ → ℝ := fun k ↦ tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x k) (y k)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp [a]; rw [tbdaLyapunov_apply]
    linarith [mul_nonneg hτ (bregmanDivergence_nonneg_of_convexOn hφ₂_cvx hφ₂ hyHat (hm k).2.1),
      mul_nonneg hμ (bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ hxHat (hm k).1),
      mul_nonneg hσ (hP_nn (x k) (hm k).1)]
  have hdesc : ∀ k, dualGap g A xHat yHat (yTilde (k + 1)) + primalGap f A xHat yHat (x (k + 1)) +
      a (k + 1) ≤ a k - (c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
        c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
        c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k)) := fun k ↦ by
    have h0 := tbda_one_step_descent_sharp hf hg hφ hψ hφ₂ hσ hxHat hyHat (hm k).1
      ((isTBDASeq_iff.mp hseq).2.2 k)
    dsimp [a]; simp only [tbdaLyapunov_apply]; linarith [heqs k]
  have hd1 := fun k ↦ bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ (hm (k + 1)).1 (hm k).1
  have hd2 := fun k ↦ bregmanDivergence_nonneg_of_convexOn hφ_cvx hφ (hm (k + 1)).2.1 (hm k).2.2
  have hd3 := fun k ↦ bregmanDivergence_nonneg_of_convexOn hφ_cvx hφ (hm k).2.2 (hm k).2.1
  have hP1 := fun k ↦ hP_nn (x (k + 1)) (hm (k + 1)).1
  have hD1 := fun k ↦ hD_nn (yTilde (k + 1)) (hm k).2.2
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
    linarith [hdesc k, hD1 k, hP1 k, mul_nonneg hc₁.le (hd1 k), mul_nonneg hc₂.le (hd2 k),
      mul_nonneg hc₃.le (hd3 k)]
  have ha_lim : Tendsto a atTop (𝓝 (⨅ k, a k)) :=
    tendsto_atTop_ciInf ha_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact ha_nn k⟩
  have hdiff_lim : Tendsto (fun k ↦ a k - a (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using ha_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr ha_lim)
  have hsqz : ∀ {u : ℕ → ℝ} {c : ℝ}, 0 < c → (∀ k, 0 ≤ u k) →
      (∀ k, c * u k ≤ a k - a (k + 1)) → Tendsto u atTop (𝓝 0) := by
    intro u c hc hu hle
    have hub : ∀ k, u k ≤ (a k - a (k + 1)) / c := fun k ↦
      (le_div_iff₀ hc).mpr (by linarith [hle k])
    exact squeeze_zero hu hub (by simpa using hdiff_lim.div_const c)
  exact ⟨hdesc, ha_anti, ha_nn,
    hsqz hc₃ hd3 fun k ↦ by
      linarith [hdesc k, hD1 k, hP1 k, mul_nonneg hc₁.le (hd1 k), mul_nonneg hc₂.le (hd2 k)],
    hsqz hc₁ hd1 fun k ↦ by
      linarith [hdesc k, hD1 k, hP1 k, mul_nonneg hc₂.le (hd2 k), mul_nonneg hc₃.le (hd3 k)],
    hsqz hc₂ hd2 fun k ↦ by
      linarith [hdesc k, hD1 k, hP1 k, mul_nonneg hc₁.le (hd1 k), mul_nonneg hc₃.le (hd3 k)],
    (tendsto_add_atTop_iff_nat 1).mp (hsqz zero_lt_one hP1 fun k ↦ by
      linarith [hdesc k, hD1 k, mul_nonneg hc₁.le (hd1 k), mul_nonneg hc₂.le (hd2 k),
        mul_nonneg hc₃.le (hd3 k)])⟩

/-- Operator-norm identity `‖A.adjoint.comp A‖ = ‖A‖ ^ 2` for Remark 3.3 (`\eqref{c6}`). -/
theorem opNorm_adjoint_comp_self_eq_sq (A : E →L[ℝ] F) : ‖A.adjoint.comp A‖ = ‖A‖ ^ 2 := by
  refine le_antisymm ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
    (by rw [LinearIsometryEquiv.norm_map, sq])) ?_
  have hbound : ‖A‖ ≤ Real.sqrt ‖A.adjoint.comp A‖ :=
    ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg _) fun x ↦ by
      have hsq : ‖A x‖ ^ 2 ≤ (Real.sqrt ‖A.adjoint.comp A‖ * ‖x‖) ^ 2 := calc
        ‖A x‖ ^ 2 = ⟪(A.adjoint.comp A) x, x⟫_ℝ := by
          simpa using A.apply_norm_sq_eq_inner_adjoint_left x
        _ ≤ ‖A.adjoint.comp A‖ * ‖x‖ * ‖x‖ := (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((A.adjoint.comp A).le_opNorm x) (norm_nonneg x))
        _ = (Real.sqrt ‖A.adjoint.comp A‖ * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  exact (pow_le_pow_left₀ (norm_nonneg A) hbound 2).trans_eq (Real.sq_sqrt (norm_nonneg _))

/-- Theorem 3.4 (`\eqref{eq22}`, `TBDA_0605.tex:737–766`): `1 / N` ergodic primal-dual gap rate. -/
theorem tbda_ergodic_convergence_rate {X : Set E} {Y : Set F} {f ψ : E → ℝ} {g φ φ₂ : F → ℝ}
    {A : E →L[ℝ] F} {σ γ μ τ : ℝ} (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hφ : Differentiable ℝ φ) (hψ_cvx : ConvexOn ℝ X ψ) (hψ : Differentiable ℝ ψ)
    (hφ₂_cvx : ConvexOn ℝ Y φ₂) (hφ₂ : Differentiable ℝ φ₂) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ)
    (hτ : 0 ≤ τ) {xHat : E} {yHat : F} (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat) {x xBar : ℕ → E}
    {yTilde y : ℕ → F} (hseq : IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y) {N : ℕ}
    (hN : 0 < N) (hdiss : ∀ k < N, 0 ≤ tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ (x k) (x (k + 1)) (y k)
      (yTilde (k + 1)) (y (k + 1))) :
    ergodicPrimal σ x N ∈ X ∧ ergodicDual yTilde N ∈ Y ∧
      primalDualGap f g A xHat yHat (ergodicPrimal σ x N) (ergodicDual yTilde N) ≤
        (1 / (N : ℝ)) * (μ * bregmanDivergence ψ xHat (x 0) +
          τ * bregmanDivergence φ₂ yHat (y 0) + σ * primalGap f A xHat yHat (x 0)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσN_pos : 0 < σ + (N : ℝ) := by linarith
  have hm := isTBDASeq_mem hseq
  obtain ⟨hP_nn, -⟩ := (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxHat hyHat).mp hsad
  have hyt_Icc : ∀ k ∈ Finset.Icc 1 N, yTilde k ∈ Y := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.mp hk).1; rw [show k = (k - 1) + 1 by omega]; exact (hm (k - 1)).2.2
  obtain ⟨hyErg_mem, hD_jensen⟩ :=
    uniform_avg_Icc_mem_and_le (convexOn_dualGap hg A xHat yHat) hN hyt_Icc
  rw [← ergodicDual_apply] at hyErg_mem hD_jensen
  have hP_cvx := convexOn_primalGap hf A xHat yHat
  obtain ⟨hxAvg_mem, hP_avg⟩ := uniform_avg_Icc_mem_and_le hP_cvx hN (fun k _ ↦ (hm k).1)
  set xAvg : E := (1 / (N : ℝ)) • ∑ k ∈ Finset.Icc 1 N, x k
  have hxErg_eq : ergodicPrimal σ x N =
      (σ / (σ + (N : ℝ))) • x N + ((N : ℝ) / (σ + (N : ℝ))) • xAvg := by
    rw [ergodicPrimal_apply, smul_add, smul_smul, smul_smul, one_div_mul_eq_div,
      show ((N : ℝ) / (σ + (N : ℝ))) * (1 / (N : ℝ)) = 1 / (σ + (N : ℝ)) by field_simp]
  have hab : σ / (σ + (N : ℝ)) + (N : ℝ) / (σ + (N : ℝ)) = 1 := by
    rw [← add_div, div_self hσN_pos.ne']
  have hxErg_mem : ergodicPrimal σ x N ∈ X := hxErg_eq ▸ hf.1 (hm N).1 hxAvg_mem
    (div_nonneg hσ hσN_pos.le) (div_nonneg hN_pos.le hσN_pos.le) hab
  have hP_erg1 := mul_le_mul_of_nonneg_left (hP_cvx.2 (hm N).1 hxAvg_mem (div_nonneg hσ hσN_pos.le)
    (div_nonneg hN_pos.le hσN_pos.le) hab) hσN_pos.le
  simp only [← hxErg_eq, smul_eq_mul] at hP_erg1
  rw [show (σ + (N : ℝ)) * ((σ / (σ + (N : ℝ))) * primalGap f A xHat yHat (x N) +
      ((N : ℝ) / (σ + (N : ℝ))) * primalGap f A xHat yHat xAvg) =
      σ * primalGap f A xHat yHat (x N) + (N : ℝ) * primalGap f A xHat yHat xAvg by
    field_simp] at hP_erg1
  let V : ℕ → ℝ := fun k ↦ tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x k) (y k)
  have hsum_le : (∑ k ∈ Finset.Icc 1 N, dualGap g A xHat yHat (yTilde k)) +
      ∑ k ∈ Finset.Icc 1 N, primalGap f A xHat yHat (x k) ≤ V 0 - V N := by
    rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext; simp, ← Finset.sum_add_distrib,
      Finset.sum_Ico_eq_sum_range]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
      (by simpa [sub_eq_neg_add] using Finset.sum_range_sub' V N)
    have hdesc := tbda_one_step_descent_sharp hf hg hφ hψ hφ₂ hσ hxHat hyHat (hm k).1
      ((isTBDASeq_iff.mp hseq).2.2 k)
    dsimp [V]; simp only [add_comm 1 k, tbdaLyapunov_apply]
    linarith [hdiss k (Finset.mem_range.mp hk)]
  dsimp [V] at hsum_le; rw [tbdaLyapunov_apply, tbdaLyapunov_apply] at hsum_le
  refine ⟨hxErg_mem, hyErg_mem, ?_⟩
  rw [primalDualGap_apply, one_div_mul_eq_div, le_div_iff₀ hN_pos]
  linarith [mul_nonneg hσ (hP_nn _ hxErg_mem),
    mul_nonneg hμ (bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ hxHat (hm N).1),
    mul_nonneg hτ (bregmanDivergence_nonneg_of_convexOn hφ₂_cvx hφ₂ hyHat (hm N).2.1)]

/-- Theorem 3.4 (`\eqref{eq22}`) and Remark 3.5 (`TBDA_0605.tex:737–770`) under `\eqref{eqs}`. -/
theorem tbda_ergodic_convergence_rate_of_eqs {X : Set E} {Y : Set F} {f ψ : E → ℝ} {g φ φ₂ : F → ℝ}
    {A : E →L[ℝ] F} {σ γ μ τ c₁ c₂ c₃ : ℝ} (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g)
    (hφ_cvx : ConvexOn ℝ Y φ) (hφ : Differentiable ℝ φ) (hψ_cvx : ConvexOn ℝ X ψ)
    (hψ : Differentiable ℝ ψ) (hφ₂_cvx : ConvexOn ℝ Y φ₂) (hφ₂ : Differentiable ℝ φ₂)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hτ : 0 ≤ τ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    {xHat : E} {yHat : F} (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat) {x xBar : ℕ → E}
    {yTilde y : ℕ → F} (hseq : IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y)
    (heqs : ∀ k, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
      c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
      c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
      tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ (x k) (x (k + 1)) (y k) (yTilde (k + 1)) (y (k + 1))) :
    (∀ N > 0, ergodicPrimal σ x N ∈ X ∧ ergodicDual yTilde N ∈ Y ∧
      primalDualGap f g A xHat yHat (ergodicPrimal σ x N) (ergodicDual yTilde N) ≤
        (1 / (N : ℝ)) * (μ * bregmanDivergence ψ xHat (x 0) +
          τ * bregmanDivergence φ₂ yHat (y 0) + σ * primalGap f A xHat yHat (x 0))) ∧
      (fun N : ℕ ↦ primalDualGap f g A xHat yHat (ergodicPrimal σ x N) (ergodicDual yTilde N))
        =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ primalDualGap f g A xHat yHat (ergodicPrimal σ x N)
        (ergodicDual yTilde N)) atTop (𝓝 0) := by
  have hm := isTBDASeq_mem hseq
  have hdiss : ∀ k, 0 ≤ tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ (x k) (x (k + 1)) (y k)
      (yTilde (k + 1)) (y (k + 1)) := fun k ↦ by
    linarith [heqs k,
      mul_nonneg hc₁ (bregmanDivergence_nonneg_of_convexOn hψ_cvx hψ (hm (k + 1)).1 (hm k).1),
      mul_nonneg hc₂ (bregmanDivergence_nonneg_of_convexOn hφ_cvx hφ (hm (k + 1)).2.1 (hm k).2.2),
      mul_nonneg hc₃ (bregmanDivergence_nonneg_of_convexOn hφ_cvx hφ (hm k).2.2 (hm k).2.1)]
  have hrate := fun N (hN : 0 < N) ↦ tbda_ergodic_convergence_rate hf hg hφ hψ_cvx hψ hφ₂_cvx hφ₂
    hσ hμ hτ hxHat hyHat hsad hseq hN (fun k _ ↦ hdiss k)
  let C : ℝ := μ * bregmanDivergence ψ xHat (x 0) +
    τ * bregmanDivergence φ₂ yHat (y 0) + σ * primalGap f A xHat yHat (x 0)
  have hbigO : (fun N : ℕ ↦ primalDualGap f g A xHat yHat (ergodicPrimal σ x N)
      (ergodicDual yTilde N)) =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    obtain ⟨hxE, hyE, hle⟩ := hrate N hN
    have hinv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    rw [Real.norm_of_nonneg (primalDualGap_nonneg_of_isSaddlePointOn hxHat hyHat hsad hxE hyE),
      Real.norm_of_nonneg hinv_nn, mul_comm (max C 0)]
    exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left C 0) hinv_nn)
  exact ⟨hrate, hbigO, hbigO.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat⟩

/-- Euclidean corollary of Theorem 3.4 (`\eqref{eq22}`) and Remark 3.5 under Remark 3.3
`\eqref{c6}` (`τ = θ * γ`). -/
theorem tbda_ergodic_convergence_rate_euclidean {X : Set E} {Y : Set F} {f : E → ℝ} {g : F → ℝ}
    {A : E →L[ℝ] F} {θ σ γ μ : ℝ} (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ Y g) (hσ : 0 ≤ σ)
    (hγ : 0 < γ)
    (hparam :
      (1 / 2 < θ ∧ θ < 1 ∧ (1 + σ) ^ 2 / ((1 + 2 * σ) * (2 * θ - 1)) * ‖A‖ ^ 2 < μ * γ) ∨
        (1 ≤ θ ∧ θ < 2 ∧ 2 * (1 + σ) ^ 2 / ((θ + 1) * (1 + 2 * σ)) * ‖A‖ ^ 2 < μ * γ) ∨
        (2 ≤ θ ∧ 2 * (1 + σ) ^ 2 / (3 + 6 * σ) * ‖A‖ ^ 2 < μ * γ))
    {xHat : E} {yHat : F} (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat) {x xBar : ℕ → E}
    {yTilde y : ℕ → F} (hseq : IsTBDASeq X Y f g A (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      σ γ μ (θ * γ) x yTilde xBar y) :
    (∀ N > 0, ergodicPrimal σ x N ∈ X ∧ ergodicDual yTilde N ∈ Y ∧
      primalDualGap f g A xHat yHat (ergodicPrimal σ x N) (ergodicDual yTilde N) ≤
        (1 / (N : ℝ)) * (μ * bregmanDivergence (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) xHat (x 0) +
          (θ * γ) * bregmanDivergence (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) yHat (y 0) +
          σ * primalGap f A xHat yHat (x 0))) ∧
      (fun N : ℕ ↦ primalDualGap f g A xHat yHat (ergodicPrimal σ x N) (ergodicDual yTilde N))
        =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ primalDualGap f g A xHat yHat (ergodicPrimal σ x N)
        (ergodicDual yTilde N)) atTop (𝓝 0) := by
  have hθ_pos : 0 < θ := by rcases hparam with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -⟩ <;> linarith
  have hμ_pos : 0 < μ := by
    have h2θ : 0 < 2 * θ - 1 := by rcases hparam with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -⟩ <;> linarith
    rcases hparam with ⟨-, -, hc⟩ | ⟨-, -, hc⟩ | ⟨-, hc⟩ <;>
      exact pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hc) hγ.le
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, heqs⟩ := hparam.elim
    (fun ⟨h1, h2, hc⟩ ↦ (euclidean_step_size_case_I A h1 h2 hσ hγ).2 hc)
    (·.elim (fun ⟨h1, h2, hc⟩ ↦ (euclidean_step_size_case_IIa A h1 h2 hσ hγ).2 hc)
      fun ⟨h1, hc⟩ ↦ (euclidean_step_size_case_IIb A h1 hσ hγ).2 hc)
  have hφ_cvx := strongConvexOn_zero.mp ((strongConvexOn_half_norm_sq hg.1).mono zero_le_one)
  have hψ_cvx := strongConvexOn_zero.mp ((strongConvexOn_half_norm_sq hf.1).mono zero_le_one)
  exact tbda_ergodic_convergence_rate_of_eqs hf hg hφ_cvx
    (fun y ↦ (hasFDerivAt_half_norm_sq y).differentiableAt) hψ_cvx
    (fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt) hφ_cvx
    (fun y ↦ (hasFDerivAt_half_norm_sq y).differentiableAt)
    hσ hμ_pos.le (mul_pos hθ_pos hγ).le hc₁.le hc₂.le hc₃.le hxHat hyHat hsad hseq
    (fun k ↦ heqs (x k) (x (k + 1)) (y k) (yTilde (k + 1)) (y (k + 1)))

end OneStepAndErgodic

private lemma tendsto_norm_sub_zero_of_bregmanDivergence_tendsto_zero {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H] {φ : H → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_sc : StrictConvexOn ℝ Set.univ φ) {u v : ℕ → H} (hv_bdd : Bornology.IsBounded (Set.range v))
    (hbd : Tendsto (fun k ↦ bregmanDivergence φ (u k) (v k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖u k - v k‖) atTop (𝓝 0) := by
  have hφ_diff := hφ_cd.differentiable one_ne_zero
  have hφ_pos := (strictConvexOn_univ_iff_bregmanDivergence_pos hφ_diff).mp hφ_sc
  have hφ_nn := (convexOn_univ_iff_bregmanDivergence_nonneg hφ_diff).mp hφ_sc.convexOn
  rw [Metric.tendsto_nhds]; intro ε hε
  suffices ∀ᶠ k in atTop, ‖u k - v k‖ < ε by
    filter_upwards [this] with k hk; simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ ‖u k - v k‖ := by
    simpa [not_lt] using Filter.not_eventually.mp hnot
  let S : Set (H × H) := closure (Set.range v) ×ˢ Metric.sphere (0 : H) ε
  have hS_comp : IsCompact S := (Metric.isCompact_of_isClosed_isBounded isClosed_closure
    hv_bdd.closure).prod (isCompact_sphere 0 ε)
  have hmk_S : ∀ k, ε ≤ ‖u k - v k‖ → (v k, (ε / ‖u k - v k‖) • (u k - v k)) ∈ S := fun k hk ↦ by
    have hpos := lt_of_lt_of_le hε hk
    exact ⟨subset_closure ⟨k, rfl⟩, by rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (div_nonneg hε.le hpos.le), div_mul_cancel₀ _ hpos.ne']⟩
  obtain ⟨k₀, hk₀⟩ := hfreq.exists
  let Ψ : H × H → ℝ := fun p ↦ bregmanDivergence φ (p.1 + p.2) p.1
  have hΨ_cont : Continuous Ψ := by
    have heq : Ψ = fun p : H × H ↦ φ (p.1 + p.2) - φ p.1 - fderiv ℝ φ p.1 p.2 := by
      ext p; simp [Ψ, bregmanDivergence_def]
    rw [heq]; exact ((hφ_cd.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hφ_cd.continuous.comp continuous_fst)).sub
      (((hφ_cd.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd)
  obtain ⟨pStar, hpStar_S, hpStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨_, hmk_S k₀ hk₀⟩ hΨ_cont.continuousOn
  have hw_ne : pStar.2 ≠ 0 := fun h0 ↦ by
    have hnorm := mem_sphere_zero_iff_norm.mp hpStar_S.2; rw [h0, norm_zero] at hnorm; linarith
  have hδ_pos : 0 < Ψ pStar := hφ_pos (pStar.1 + pStar.2) pStar.1 (by simpa using hw_ne)
  obtain ⟨k, hk_ge, hk_lt⟩ := (hfreq.and_eventually ((tendsto_order.mp hbd).2 _ hδ_pos)).exists
  set t : ℝ := ε / ‖u k - v k‖
  have hmin_k : Ψ pStar ≤ Ψ (v k, t • (u k - v k)) := hpStar_min (hmk_S k hk_ge)
  have hpos := lt_of_lt_of_le hε hk_ge
  have ht_le : t ≤ 1 := (div_le_one hpos).mpr hk_ge
  have hcomb : v k + t • (u k - v k) = (1 - t) • v k + t • u k := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcvx := hφ_sc.convexOn.2 (mem_univ (v k)) (mem_univ (u k)) (sub_nonneg.mpr ht_le)
    (div_pos hε hpos).le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hcvx
  have hbd_t : Ψ (v k, t • (u k - v k)) ≤ t * bregmanDivergence φ (u k) (v k) := by
    dsimp [Ψ]; rw [bregmanDivergence_def, add_sub_cancel_left, map_smul, smul_eq_mul, hcomb,
      bregmanDivergence_def]; linarith
  linarith [hbd_t.trans (mul_le_of_le_one_left (hφ_nn (u k) (v k)) ht_le)]

private lemma tendsto_of_bregman_le_div {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {Φ : H → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (hΦ_sc : StrictConvexOn ℝ Set.univ Φ)
    {z₀ : H} {z : ℕ → H} (hz_bdd : Bornology.IsBounded (Set.range z)) {u : ℕ → ℝ}
    (hle : ∀ k, bregmanDivergence Φ z₀ (z k) ≤ u k) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 z₀) := by
  have hnn := (convexOn_univ_iff_bregmanDivergence_nonneg (hΦ_cd.differentiable one_ne_zero)).mp
    hΦ_sc.convexOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev] using tendsto_norm_sub_zero_of_bregmanDivergence_tendsto_zero hΦ_cd hΦ_sc
    (u := fun _ ↦ z₀) hz_bdd (squeeze_zero (fun k ↦ hnn z₀ (z k)) hle hu)

private lemma tendsto_bregmanDivergence_anchor_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {φ : H → ℝ} (hφ_cd : ContDiff ℝ 1 φ) {z₀ : H} {z : ℕ → H}
    (hz : Tendsto z atTop (𝓝 z₀)) : Tendsto (fun j ↦ bregmanDivergence φ z₀ (z j)) atTop (𝓝 0) := by
  have hcont : Continuous (fun w ↦ bregmanDivergence φ z₀ w) := by
    have heq : (fun w ↦ bregmanDivergence φ z₀ w) =
        fun w ↦ (φ z₀ - φ w) - fderiv ℝ φ w (z₀ - w) := by ext w; rw [bregmanDivergence_def]
    rw [heq]; exact (continuous_const.sub hφ_cd.continuous).sub
      ((hφ_cd.continuous_fderiv one_ne_zero).clm_apply (continuous_const.sub continuous_id))
  simpa [Function.comp_def, bregmanDivergence_self] using (hcont.tendsto z₀).comp hz

private lemma tendsto_fderiv_sub_apply_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Φ : H → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) (w : H) {z₀ : H} {u₁ u₂ : ℕ → H}
    (hu₁ : Tendsto u₁ atTop (𝓝 z₀)) (hu₂ : Tendsto u₂ atTop (𝓝 z₀)) :
    Tendsto (fun j ↦ (fderiv ℝ Φ (u₁ j) - fderiv ℝ Φ (u₂ j)) (w - u₁ j)) atTop (𝓝 0) := by
  have hfd := hΦ_cd.continuous_fderiv one_ne_zero
  have hcont : Continuous (fun p : H × H ↦ (fderiv ℝ Φ p.1 - fderiv ℝ Φ p.2) (w - p.1)) :=
    ((hfd.comp continuous_fst).sub (hfd.comp continuous_snd)).clm_apply
      (continuous_const.sub continuous_fst)
  simpa [Function.comp_def] using (hcont.tendsto (z₀, z₀)).comp (hu₁.prodMk_nhds hu₂)

private lemma lsc_le_of_tendsto {H : Type*} [TopologicalSpace H] {s : Set H} {h : H → ℝ}
    (hh_lsc : LowerSemicontinuousOn h s) {z₀ : H} (hz₀ : z₀ ∈ s) {u : ℕ → H} (hu_mem : ∀ j, u j ∈ s)
    (hu_lim : Tendsto u atTop (𝓝 z₀)) {r : ℕ → ℝ} {L : ℝ} (hle : ∀ j, h (u j) ≤ r j)
    (hr_lim : Tendsto r atTop (𝓝 L)) : h z₀ ≤ L := by
  by_contra hnot; push Not at hnot; set c : ℝ := (L + h z₀) / 2
  have hu_w := tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_mem⟩
  have hev1 : ∀ᶠ j in atTop, c < h (u j) := hu_w (hh_lsc z₀ hz₀ c (by dsimp [c]; linarith))
  have hev2 : ∀ᶠ j in atTop, r j < c := (tendsto_order.mp hr_lim).2 c (by dsimp [c]; linarith)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists; linarith [hle j]

private lemma isBounded_sublevel_bregmanDivergence_of_strongConvex {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {s : Set H} {Φ : H → ℝ} {m : ℝ}
    (hΦ_sc : StrongConvexOn Set.univ m Φ) (hm : 0 < m) (hΦ_diff : Differentiable ℝ Φ)
    (zHat : H) (C : ℝ) : Bornology.IsBounded {z ∈ s | bregmanDivergence Φ zHat z ≤ C} := by
  refine (Metric.isBounded_closedBall (x := zHat) (r := Real.sqrt (2 * max C 0 / m))).subset ?_
  rintro z ⟨_, hzC⟩; rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hq := bregmanDivergence_ge_half_mul_norm_sq hΦ_sc (mem_univ zHat) (mem_univ z) (hΦ_diff z)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hm).mpr (by linarith [le_max_left C 0]))

section GlobalConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

/-- Theorem 3.2 (`\label{th2}`, `TBDA_0605.tex:572–635`): Lyapunov monotonicity, boundedness,
cluster-point optimality, and whole-sequence convergence on proper real Hilbert spaces. -/
theorem tbda_global_convergence {X : Set E} {Y : Set F} {f ψ : E → ℝ} {g φ φ₂ : F → ℝ}
    (hX_cl : IsClosed X) (hY_cl : IsClosed Y) (hf_cvx : ConvexOn ℝ X f)
    (hf_lsc : LowerSemicontinuousOn f X) (hg_cvx : ConvexOn ℝ Y g)
    (hg_lsc : LowerSemicontinuousOn g Y) {A : E →L[ℝ] F} (hφ_cd : ContDiff ℝ 1 φ)
    (hψ_cd : ContDiff ℝ 1 ψ) (hφ₂_cd : ContDiff ℝ 1 φ₂) (hφ_sc : StrictConvexOn ℝ Set.univ φ)
    (hψ_sc : StrictConvexOn ℝ Set.univ ψ) (hφ₂_sc : StrictConvexOn ℝ Set.univ φ₂)
    {σ γ μ τ c₁ c₂ c₃ : ℝ} (hσ : 0 ≤ σ) (hμ : 0 < μ) (hτ : 0 < τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) {xHat : E} {yHat : F} (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat)
    (hψ_bdd : ∀ C, Bornology.IsBounded {z ∈ X | bregmanDivergence ψ xHat z ≤ C})
    (hφ₂_bdd : ∀ C, Bornology.IsBounded {w ∈ Y | bregmanDivergence φ₂ yHat w ≤ C})
    {x xBar : ℕ → E} {yTilde y : ℕ → F}
    (hseq : IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y)
    (heqs : ∀ k, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
      c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
      c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
      tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ (x k) (x (k + 1)) (y k) (yTilde (k + 1)) (y (k + 1))) :
    Antitone (fun k ↦ tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x k) (y k)) ∧
      Bornology.IsBounded (Set.range fun k ↦ (x k, y k)) ∧
      Bornology.IsBounded (Set.range fun k ↦ yTilde (k + 1)) ∧
      (∀ xInf yInf, MapClusterPt (xInf, yInf) atTop (fun k ↦ (x k, y k)) →
        xInf ∈ X ∧ yInf ∈ Y ∧ IsSaddlePointOn X Y (saddleLagrangian f g A) xInf yInf) ∧
      ∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y (saddleLagrangian f g A) xInf yInf ∧
        Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 (xInf, yInf)) := by
  have hm := isTBDASeq_mem hseq
  have hφ_d := hφ_cd.differentiable one_ne_zero
  have hψ_d := hψ_cd.differentiable one_ne_zero
  have hφ₂_d := hφ₂_cd.differentiable one_ne_zero
  have hφ_cvx_Y : ConvexOn ℝ Y φ := hφ_sc.convexOn.subset (subset_univ Y) hg_cvx.1
  have hψ_cvx_X : ConvexOn ℝ X ψ := hψ_sc.convexOn.subset (subset_univ X) hf_cvx.1
  have hφ₂_cvx_Y : ConvexOn ℝ Y φ₂ := hφ₂_sc.convexOn.subset (subset_univ Y) hg_cvx.1
  obtain ⟨-, ha_anti, -, hd3_lim, hd1_lim, -, -⟩ := tbda_asymptotic_regularity hf_cvx hg_cvx
    hφ_cvx_Y hφ_d hψ_cvx_X hψ_d hφ₂_cvx_Y hφ₂_d hσ hμ.le hτ.le hc₁ hc₂ hc₃ hxHat hyHat hsad hseq
    heqs
  obtain ⟨hP_nn, -⟩ := (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxHat hyHat).mp hsad
  have hbd_le : ∀ {x₀ : E} {y₀ : F}, x₀ ∈ X → y₀ ∈ Y → (∀ k, 0 ≤ primalGap f A x₀ y₀ (x k)) → ∀ k,
      bregmanDivergence ψ x₀ (x k) ≤ tbdaLyapunov f A ψ φ₂ σ μ τ x₀ y₀ (x k) (y k) / μ ∧
        bregmanDivergence φ₂ y₀ (y k) ≤ tbdaLyapunov f A ψ φ₂ σ μ τ x₀ y₀ (x k) (y k) / τ := by
    intro x₀ y₀ hx₀ hy₀ hP₀ k; rw [tbdaLyapunov_apply]
    have h1 := mul_nonneg hτ.le
      (bregmanDivergence_nonneg_of_convexOn hφ₂_cvx_Y hφ₂_d hy₀ (hm k).2.1)
    have h2 := mul_nonneg hμ.le (bregmanDivergence_nonneg_of_convexOn hψ_cvx_X hψ_d hx₀ (hm k).1)
    have h3 := mul_nonneg hσ (hP₀ k)
    exact ⟨(le_div_iff₀ hμ).mpr (by linarith), (le_div_iff₀ hτ).mpr (by linarith)⟩
  let a0 : ℝ := tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x 0) (y 0)
  have hbd0 := hbd_le hxHat hyHat fun k ↦ hP_nn (x k) (hm k).1
  have hx_bdd : Bornology.IsBounded (Set.range x) := (hψ_bdd (a0 / μ)).subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨(hm k).1, (hbd0 k).1.trans (div_le_div_of_nonneg_right (ha_anti k.zero_le) hμ.le)⟩)
  have hy_bdd : Bornology.IsBounded (Set.range y) := (hφ₂_bdd (a0 / τ)).subset (by
    rintro _ ⟨k, rfl⟩
    exact ⟨(hm k).2.1, (hbd0 k).2.trans (div_le_div_of_nonneg_right (ha_anti k.zero_le) hτ.le)⟩)
  have hxy_bdd : Bornology.IsBounded (Set.range fun k ↦ (x k, y k)) :=
    (hx_bdd.prod hy_bdd).subset (by rintro _ ⟨k, rfl⟩; exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩)
  have hx_step := tendsto_norm_sub_zero_of_bregmanDivergence_tendsto_zero hψ_cd hψ_sc hx_bdd hd1_lim
  have hyt_step :=
    tendsto_norm_sub_zero_of_bregmanDivergence_tendsto_zero hφ_cd hφ_sc hy_bdd hd3_lim
  have hyt_bdd : Bornology.IsBounded (Set.range fun k ↦ yTilde (k + 1)) :=
    (hy_bdd.add (Metric.isBounded_range_of_tendsto (fun k ↦ yTilde (k + 1) - y k)
      (tendsto_zero_iff_norm_tendsto_zero.mpr hyt_step))).subset (by
        rintro _ ⟨k, rfl⟩
        exact ⟨y k, ⟨k, rfl⟩, yTilde (k + 1) - y k, ⟨k, rfl⟩, add_sub_cancel _ _⟩)
  have hcluster_opt : ∀ xInf yInf, MapClusterPt (xInf, yInf) atTop (fun k ↦ (x k, y k)) →
      xInf ∈ X ∧ yInf ∈ Y ∧ IsSaddlePointOn X Y (saddleLagrangian f g A) xInf yInf := by
    intro xInf yInf hcl
    obtain ⟨φs, hφs_mono, hφs_lim⟩ := MapClusterPt.tendsto_subseq hcl
    rw [Prod.tendsto_iff] at hφs_lim; rcases hφs_lim with ⟨hx_sub, hy_sub⟩
    have hxInf := hX_cl.mem_of_tendsto hx_sub (Eventually.of_forall fun j ↦ (hm (φs j)).1)
    have hyInf := hY_cl.mem_of_tendsto hy_sub (Eventually.of_forall fun j ↦ (hm (φs j)).2.1)
    have hx1_sub : Tendsto (fun j ↦ x (φs j + 1)) atTop (𝓝 xInf) := by
      simpa using hx_sub.add (tendsto_zero_iff_norm_tendsto_zero.mpr
        (hx_step.comp hφs_mono.tendsto_atTop))
    have hyt1_sub : Tendsto (fun j ↦ yTilde (φs j + 1)) atTop (𝓝 yInf) := by
      simpa using hy_sub.add (tendsto_zero_iff_norm_tendsto_zero.mpr
        (hyt_step.comp hφs_mono.tendsto_atTop))
    refine ⟨hxInf, hyInf, (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxInf hyInf).mpr
      ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩⟩
    · have hle_j : ∀ j, f (x (φs j + 1)) ≤ f u + ⟪A u - A (x (φs j + 1)), yTilde (φs j + 1)⟫_ℝ +
          μ * (fderiv ℝ ψ (x (φs j + 1)) - fderiv ℝ ψ (x (φs j))) (u - x (φs j + 1)) := fun j ↦ by
        rcases isTBDAStep_iff.mp ((isTBDASeq_iff.mp hseq).2.2 (φs j)) with
          ⟨-, -, hxm, hxmin, -, -, -⟩
        rw [primalSubproblemObj_eq_nonsmoothBregmanProxObj] at hxmin
        have hv0 := nonsmoothBregmanProxObj_variational_le hf_cvx.1 hxm hu hxmin
          (convexOn_add_inner_zero_sub hf_cvx A (yTilde (φs j + 1)))
          (hψ_d (x (φs j + 1))) (hψ_d (x (φs j + 1)))
        simp only [zero_mul, add_zero] at hv0; rw [inner_sub_left]; linarith
      have hin_l : Tendsto (fun j ↦ ⟪A u - A (x (φs j + 1)), yTilde (φs j + 1)⟫_ℝ) atTop
          (𝓝 ⟪A u - A xInf, yInf⟫_ℝ) :=
        (tendsto_const_nhds.sub ((A.continuous.tendsto xInf).comp hx1_sub)).inner hyt1_sub
      have hfxInf := lsc_le_of_tendsto hf_lsc hxInf (fun j ↦ (hm (φs j + 1)).1) hx1_sub hle_j
        (((tendsto_const_nhds (x := f u)).add hin_l).add
          ((tendsto_fderiv_sub_apply_zero hψ_cd u hx1_sub hx_sub).const_mul μ))
      rw [primalGap_apply, ContinuousLinearMap.adjoint_inner_right, map_sub]; linarith
    · have hle_j : ∀ j, g (yTilde (φs j + 1)) ≤ g v - ⟪A (x (φs j)), v - yTilde (φs j + 1)⟫_ℝ +
          γ * (fderiv ℝ φ (yTilde (φs j + 1)) - fderiv ℝ φ (y (φs j)))
            (v - yTilde (φs j + 1)) := fun j ↦ by
        rcases isTBDAStep_iff.mp ((isTBDASeq_iff.mp hseq).2.2 (φs j)) with
          ⟨hytm, hytmin, -, -, -, -, -⟩
        rw [dualSubproblemObj_eq_nonsmoothBregmanProxObj] at hytmin
        have hv0 := nonsmoothBregmanProxObj_variational_le hg_cvx.1 hytm hv hytmin
          (convexOn_sub_inner_zero_sub hg_cvx (A (x (φs j))))
          (hφ_d (yTilde (φs j + 1))) (hφ_d (yTilde (φs j + 1)))
        simp only [zero_mul, add_zero] at hv0; rw [inner_sub_right]; linarith
      have hin_l : Tendsto (fun j ↦ ⟪A (x (φs j)), v - yTilde (φs j + 1)⟫_ℝ) atTop
          (𝓝 ⟪A xInf, v - yInf⟫_ℝ) :=
        ((A.continuous.tendsto xInf).comp hx_sub).inner (tendsto_const_nhds.sub hyt1_sub)
      have hgyInf := lsc_le_of_tendsto hg_lsc hyInf (fun j ↦ (hm (φs j)).2.2) hyt1_sub hle_j
        (((tendsto_const_nhds (x := g v)).sub hin_l).add
          ((tendsto_fderiv_sub_apply_zero hφ_cd v hyt1_sub hy_sub).const_mul γ))
      rw [dualGap_apply, inner_neg_right, real_inner_comm (A xInf)]; linarith
  have hK_comp := Metric.isCompact_of_isClosed_isBounded isClosed_closure hxy_bdd.closure
  have hmem_cl : Tendsto (fun k ↦ (x k, y k)) atTop
      (𝓟 (closure (Set.range fun k ↦ (x k, y k)))) :=
    tendsto_principal.mpr (Eventually.of_forall fun k ↦ subset_closure ⟨k, rfl⟩)
  obtain ⟨⟨xInf, yInf⟩, -, hcl_pt⟩ := hK_comp hmem_cl
  obtain ⟨hxInf, hyInf, hsad_inf⟩ := hcluster_opt xInf yInf hcl_pt
  obtain ⟨φs, hφs_mono, hφs_lim⟩ := MapClusterPt.tendsto_subseq hcl_pt
  rw [Prod.tendsto_iff] at hφs_lim; rcases hφs_lim with ⟨hx_sub, hy_sub⟩
  obtain ⟨-, ha'_anti, ha'_nn, -, -, -, hP'_lim⟩ := tbda_asymptotic_regularity hf_cvx hg_cvx
    hφ_cvx_Y hφ_d hψ_cvx_X hψ_d hφ₂_cvx_Y hφ₂_d hσ hμ.le hτ.le hc₁ hc₂ hc₃ hxInf hyInf hsad_inf hseq
    heqs
  let a' : ℕ → ℝ := fun k ↦ tbdaLyapunov f A ψ φ₂ σ μ τ xInf yInf (x k) (y k)
  have ha'_lim : Tendsto a' atTop (𝓝 (⨅ k, a' k)) :=
    tendsto_atTop_ciInf ha'_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact ha'_nn k⟩
  have ha'_sub0 : Tendsto (a' ∘ φs) atTop (𝓝 0) := by
    simpa [Function.comp_def, a', tbdaLyapunov_apply] using
      (((tendsto_bregmanDivergence_anchor_zero hφ₂_cd hy_sub).const_mul τ).add
        ((tendsto_bregmanDivergence_anchor_zero hψ_cd hx_sub).const_mul μ)).add
        ((hP'_lim.comp hφs_mono.tendsto_atTop).const_mul σ)
  rw [tendsto_nhds_unique (ha'_lim.comp hφs_mono.tendsto_atTop) ha'_sub0] at ha'_lim
  obtain ⟨hP'_nn, -⟩ := (isSaddlePointOn_saddleLagrangian_iff_gaps_nonneg hxInf hyInf).mp hsad_inf
  have hbd' := hbd_le hxInf hyInf fun k ↦ hP'_nn (x k) (hm k).1
  have hx_lim := tendsto_of_bregman_le_div hψ_cd hψ_sc hx_bdd (fun k ↦ (hbd' k).1)
    (by simpa [a'] using ha'_lim.div_const μ)
  have hy_lim := tendsto_of_bregman_le_div hφ₂_cd hφ₂_sc hy_bdd (fun k ↦ (hbd' k).2)
    (by simpa [a'] using ha'_lim.div_const τ)
  exact ⟨ha_anti, hxy_bdd, hyt_bdd, hcluster_opt,
    xInf, hxInf, yInf, hyInf, hsad_inf, hx_lim.prodMk_nhds hy_lim⟩

/-- Specialization of Theorem 3.2 (`\label{th2}`) to globally strongly convex `C^1` potentials. -/
theorem tbda_global_convergence_of_strongConvex {X : Set E} {Y : Set F} {f ψ : E → ℝ}
    {g φ φ₂ : F → ℝ} (hX_cl : IsClosed X) (hY_cl : IsClosed Y) (hf_cvx : ConvexOn ℝ X f)
    (hf_lsc : LowerSemicontinuousOn f X) (hg_cvx : ConvexOn ℝ Y g)
    (hg_lsc : LowerSemicontinuousOn g Y) {A : E →L[ℝ] F} {mφ mψ mφ₂ : ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hψ_cd : ContDiff ℝ 1 ψ) (hφ₂_cd : ContDiff ℝ 1 φ₂) (hφ_sc : StrongConvexOn Set.univ mφ φ)
    (hmφ : 0 < mφ) (hψ_sc : StrongConvexOn Set.univ mψ ψ) (hmψ : 0 < mψ)
    (hφ₂_sc : StrongConvexOn Set.univ mφ₂ φ₂) (hmφ₂ : 0 < mφ₂) {σ γ μ τ c₁ c₂ c₃ : ℝ}
    (hσ : 0 ≤ σ) (hμ : 0 < μ) (hτ : 0 < τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {xHat : E} {yHat : F} (hxHat : xHat ∈ X) (hyHat : yHat ∈ Y)
    (hsad : IsSaddlePointOn X Y (saddleLagrangian f g A) xHat yHat) {x xBar : ℕ → E}
    {yTilde y : ℕ → F} (hseq : IsTBDASeq X Y f g A φ ψ φ₂ σ γ μ τ x yTilde xBar y)
    (heqs : ∀ k, c₁ * bregmanDivergence ψ (x (k + 1)) (x k) +
      c₂ * bregmanDivergence φ (y (k + 1)) (yTilde (k + 1)) +
      c₃ * bregmanDivergence φ (yTilde (k + 1)) (y k) ≤
      tbdaDissipativeTerm A φ ψ φ₂ σ γ μ τ (x k) (x (k + 1)) (y k) (yTilde (k + 1)) (y (k + 1))) :
    Antitone (fun k ↦ tbdaLyapunov f A ψ φ₂ σ μ τ xHat yHat (x k) (y k)) ∧
      Bornology.IsBounded (Set.range fun k ↦ (x k, y k)) ∧
      Bornology.IsBounded (Set.range fun k ↦ yTilde (k + 1)) ∧
      (∀ xInf yInf, MapClusterPt (xInf, yInf) atTop (fun k ↦ (x k, y k)) →
        xInf ∈ X ∧ yInf ∈ Y ∧ IsSaddlePointOn X Y (saddleLagrangian f g A) xInf yInf) ∧
      ∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y (saddleLagrangian f g A) xInf yInf ∧
        Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 (xInf, yInf)) :=
  tbda_global_convergence hX_cl hY_cl hf_cvx hf_lsc hg_cvx hg_lsc hφ_cd hψ_cd hφ₂_cd
    (hφ_sc.strictConvexOn hmφ) (hψ_sc.strictConvexOn hmψ) (hφ₂_sc.strictConvexOn hmφ₂)
    hσ hμ hτ hc₁ hc₂ hc₃ hxHat hyHat hsad
    (isBounded_sublevel_bregmanDivergence_of_strongConvex hψ_sc hmψ
      (hψ_cd.differentiable one_ne_zero) xHat)
    (isBounded_sublevel_bregmanDivergence_of_strongConvex hφ₂_sc hmφ₂
      (hφ₂_cd.differentiable one_ne_zero) yHat) hseq heqs

end GlobalConvergence

end Papers.arxiv_2506_07117
