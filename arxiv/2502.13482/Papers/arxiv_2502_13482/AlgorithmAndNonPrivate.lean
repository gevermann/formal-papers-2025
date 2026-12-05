/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sarit Khirirat, Peter
   Richtárik, "Smoothed Normalization for Efficient Distributed Private Optimization",
   arXiv:2502.13482 (v1), https://arxiv.org/abs/2502.13482. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13482.ProblemAndCounterexample

import Mathlib.Tactic.Positivity

/-!
# `(DP-)α-NormEC` Algorithm and Non-Private Convergence Analysis

Formalizes Algorithm 1,
Lemma 2,
Theorem 1, Corollary 1 (`\label{corr:norm_ef21_nondp}`,
Eq. `\label{eqn:final_bound_norm21}`), and Appendices D–F from `arXiv:2502.13482v1`, Section 4.

## Main declarations

* `Papers.arxiv_2502_13482.serverNormalize`: server-side normalization $g \mapsto g / \|g\|$
  with $0 / 0 = 0$ (`main.tex:366`, Line 11 of Algorithm 1).
* `Papers.arxiv_2502_13482.NormEcState`, `Papers.arxiv_2502_13482.initNormEcState`,
  `Papers.arxiv_2502_13482.normEcStep`, `Papers.arxiv_2502_13482.normEcIter`,
  `Papers.arxiv_2502_13482.nonPrivateNormEcIter`: Algorithm 1.
* `Papers.arxiv_2502_13482.normEcStep_grad_sub_mem_le_of_le_alpha`,
  `Papers.arxiv_2502_13482.not_normEcStep_oneStep_invariant_without_le_alpha`,
  `Papers.arxiv_2502_13482.normEcIter_error_invariants`: repaired one-step Lemma 2
  (`\label{lemma:norm21_approach2}`, under $\beta \le \alpha$), counterexample showing necessity
  of $\beta \le \alpha$ for the one-step invariant, and the strengthened invariant holding for all
  $k$ under $\beta / (\alpha + R) < 1$ alone.
* `Papers.arxiv_2502_13482.nonPrivateNormEc_descent_step`,
  `Papers.arxiv_2502_13482.theorem_nonPrivateNormEc`: Theorem 1 (`\label{thm:norm_ef21_nondp}`,
  Appendix D).
* `Papers.arxiv_2502_13482.corollary_nonPrivateNormEc_rate`,
  `Papers.arxiv_2502_13482.corollary_nonPrivateNormEc_balanced`,
  `Papers.arxiv_2502_13482.not_corollary_nonPrivateNormEc_of_lt`,
  `Papers.arxiv_2502_13482.not_balanced_beta_lt_alpha_of_one_lt_alpha`: Corollary 1
  (`\label{corr:norm_ef21_nondp}`, Appendix E), Eq. `\label{eqn:final_bound_norm21}`, and
  genuine-carrier counterexamples for $\gamma < \dots$ and $\alpha > 1$ vs $\alpha > \beta$.
* `Papers.arxiv_2502_13482.clip21_comparison_bound`:
  Appendix F algebraic comparison with `Clip21`.

## Source correspondence

* Algorithm 1 (`\label{alg:norm_norm21_dp_v1}`, `main.tex:370-388`): `NormEcState`, `normEcStep`,
  `normEcIter`, `nonPrivateNormEcIter`.
* Lemma 2 (`\label{lemma:norm21_approach2}`, `main.tex:698-719`):
  `normEcStep_grad_sub_mem_le_of_le_alpha`, `not_normEcStep_oneStep_invariant_without_le_alpha`,
  `normEcIter_error_invariants`.
* Theorem 1 (`\label{thm:norm_ef21_nondp}`, `main.tex:397-408`, Appendix D):
  `nonPrivateNormEc_descent_step`, `theorem_nonPrivateNormEc`.
* Corollary 1 (`\label{corr:norm_ef21_nondp}`, `main.tex:413-432`, Appendix E):
  `corollary_nonPrivateNormEc_rate`, `corollary_nonPrivateNormEc_balanced`,
  `not_corollary_nonPrivateNormEc_of_lt`, `not_balanced_beta_lt_alpha_of_one_lt_alpha`.
* Appendix F (`\label{app:compare_norm21_clip21}`, `main.tex:770-790`): `clip21_comparison_bound`.

## Formalization Notes

* Lemma 2 (`\label{lemma:norm21_approach2}`, `main.tex:700`) claims
  $\|\nabla f_i(x^{k+1}) - g_i^{k+1}\| \le R$ in a single step from
  $\|\nabla f_i(x^k) - g_i^k\| \le R$ under $\beta / (\alpha + R) < 1$ without requiring
  $\beta \le \alpha$; when $\beta > \alpha$, $|1 - \beta / (\alpha + r)| r$ can exceed
  $(1 - \beta / (\alpha + R)) R$ for $r < R$ (witnessed on a 2-client smooth objective with
  $R = \max_i \|\nabla f_i(x^0) - g_i^0\|$ by `not_normEcStep_oneStep_invariant_without_le_alpha`).
  Under $\beta \le \alpha$ the one-step bound holds (`normEcStep_grad_sub_mem_le_of_le_alpha`), and
  without $\beta \le \alpha$ the strengthened invariant
  $\|\nabla f_i(x^k) - g_i^k\| \le R + \beta R / (\alpha + R)$ and
  $\|\nabla f_i(x^k) - g_i^{k+1}\| \le R$ (`normEcIter_error_invariants`) still holds for all $k$.
* Corollary 1 (`\label{corr:norm_ef21_nondp}`, `main.tex:415`) writes inequality $\gamma \le \dots$
  rather than equality $\gamma = \dots$ (refuted on `nonPrivateNormEcIter` by
  `not_corollary_nonPrivateNormEc_of_lt`), and `main.tex:423` writes $\alpha > 1$ where
  $\alpha > \beta$ is needed (refuted by `not_balanced_beta_lt_alpha_of_one_lt_alpha`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_13482

/-! ### Server-side normalization ($0 / 0 = 0$) -/

section ServerNormalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Server-side normalization** (`main.tex:366`, Line 11 of Algorithm 1):
$g \mapsto \|g\|^{-1} g$, evaluating to $0$ when $g = 0$ (since $0^{-1} = 0$ in $\mathbb{R}$). -/
noncomputable def serverNormalize (g : E) : E := ‖g‖⁻¹ • g

/-- Unfolding formula for `serverNormalize`. -/
lemma serverNormalize_def (g : E) : serverNormalize g = ‖g‖⁻¹ • g := rfl

@[simp]
lemma serverNormalize_zero : serverNormalize (0 : E) = 0 := by
  simp [serverNormalize_def]

/-- Every server-normalized vector has norm at most $1$: $\|g / \|g\|\| \le 1$. -/
theorem norm_serverNormalize_le_one (g : E) : ‖serverNormalize g‖ ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hpos : 0 < ‖g‖ := norm_pos_iff.2 hg
    rw [serverNormalize_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']

end ServerNormalization

section ServerNormalizationInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product of $g$ with its server normalization: $\langle g, g / \|g\|\rangle = \|g\|$
(including at $g = 0$). -/
@[simp]
theorem inner_self_serverNormalize (g : E) : ⟪g, serverNormalize g⟫ = ‖g‖ := by
  by_cases hg : g = 0
  · simp [hg]
  · have hpos : 0 < ‖g‖ := norm_pos_iff.2 hg
    rw [serverNormalize_def, inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Step 3 inner-product lower bound** (`main.tex:743-746`, `main.tex:867-870`):
for any gradient vector $v$ and server estimator $\hat{g}$,
$\langle v, \mathrm{serverNormalize}(\hat{g})\rangle \ge \|v\| - 2\|v - \hat{g}\|$. -/
theorem norm_sub_two_norm_sub_le_inner_serverNormalize (v gHat : E) :
    ‖v‖ - 2 * ‖v - gHat‖ ≤ ⟪v, serverNormalize gHat⟫ := by
  have hsplit : ⟪v, serverNormalize gHat⟫ = ‖gHat‖ + ⟪v - gHat, serverNormalize gHat⟫ := by
    have hv : v = gHat + (v - gHat) := by abel
    conv_lhs => rw [hv]
    rw [inner_add_left, inner_self_serverNormalize]
  have hcs : -‖v - gHat‖ ≤ ⟪v - gHat, serverNormalize gHat⟫ := by
    have h1 : ⟪-(v - gHat), serverNormalize gHat⟫ ≤ ‖-(v - gHat)‖ * ‖serverNormalize gHat‖ :=
      real_inner_le_norm _ _
    rw [inner_neg_left, norm_neg] at h1
    have h2 : ‖v - gHat‖ * ‖serverNormalize gHat‖ ≤ ‖v - gHat‖ * 1 :=
      mul_le_mul_of_nonneg_left (norm_serverNormalize_le_one gHat) (norm_nonneg _)
    linarith
  have htri : ‖v‖ - ‖v - gHat‖ ≤ ‖gHat‖ := by
    have h := norm_sub_norm_le v (v - gHat)
    simpa [sub_sub_cancel] using h
  linarith

end ServerNormalizationInner

/-! ### Algorithm 1: `(DP-)α-NormEC` -/

section InitAlgorithm1

/-- **State of Algorithm 1 (`(DP-)α-NormEC`)**:
holds the current model iterate $x^k$, local client memory vectors $(g_i^k)_{i \in [1,n]}$, and
server gradient estimator $\hat{g}^k$. -/
@[ext]
structure NormEcState (n : ℕ) (E : Type*) where
  /-- Current global model iterate $x^k$. -/
  x : E
  /-- Local client error-feedback memory vectors $g_i^k$. -/
  g_i : Fin n → E
  /-- Server aggregate gradient estimator $\hat{g}^k$. -/
  gHat : E

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Initial state of Algorithm 1 (`main.tex:374`):
$x^0$, $g_i^0$, and $\hat{g}^0 = \frac{1}{n}\sum_{i=1}^n g_i^0$. -/
noncomputable def initNormEcState {n : ℕ} (x₀ : E) (g₀ : Fin n → E) : NormEcState n E where
  x := x₀
  g_i := g₀
  gHat := (n : ℝ)⁻¹ • ∑ i : Fin n, g₀ i

@[simp]
lemma initNormEcState_x {n : ℕ} (x₀ : E) (g₀ : Fin n → E) :
    (initNormEcState x₀ g₀).x = x₀ := rfl

@[simp]
lemma initNormEcState_g_i {n : ℕ} (x₀ : E) (g₀ : Fin n → E) :
    (initNormEcState x₀ g₀).g_i = g₀ := rfl

@[simp]
lemma initNormEcState_gHat {n : ℕ} (x₀ : E) (g₀ : Fin n → E) :
    (initNormEcState x₀ g₀).gHat = (n : ℝ)⁻¹ • ∑ i : Fin n, g₀ i := rfl

end InitAlgorithm1

section Algorithm1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **One iteration of Algorithm 1 (`\label{alg:norm_norm21_dp_v1}`, `main.tex:376-384`)**:
given noise vector $z^k = (z_1^k, \dots, z_n^k)$ ($z_i^k = 0$ in the non-private setting), updates
$g_i^{k+1} = g_i^k + \beta\,\mathrm{Norm}_\alpha(\nabla f_i(x^k) - g_i^k)$,
$\hat{g}^{k+1} = \hat{g}^k + \frac{\beta}{n}\sum_{i=1}^n (\Delta_i^k + z_i^k)$, and
$x^{k+1} = x^k - \gamma\,\hat{g}^{k+1} / \|\hat{g}^{k+1}\|$. -/
noncomputable def normEcStep {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (z : Fin n → E) (st : NormEcState n E) : NormEcState n E :=
  let Δ : Fin n → E := fun i ↦ smoothedNorm α (gradient (f_i i) st.x - st.g_i i)
  let gNext : Fin n → E := fun i ↦ st.g_i i + β • Δ i
  let gHatNext : E := st.gHat + (β * (n : ℝ)⁻¹) • ∑ i : Fin n, (Δ i + z i)
  { x := st.x - γ • serverNormalize gHatNext
    g_i := gNext
    gHat := gHatNext }

/-- **Full trajectory of Algorithm 1**:
iterates `normEcStep` from `initNormEcState x₀ g₀` with per-round client noise `z k`. -/
noncomputable def normEcIter {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (z : ℕ → Fin n → E) (x₀ : E) (g₀ : Fin n → E) : ℕ → NormEcState n E
  | 0 => initNormEcState x₀ g₀
  | k + 1 => normEcStep α β γ f_i (z k) (normEcIter α β γ f_i z x₀ g₀ k)

/-- **Non-private specialization of Algorithm 1** (`main.tex:380`, $z_i^k = 0$). -/
noncomputable def nonPrivateNormEcIter {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) : ℕ → NormEcState n E :=
  normEcIter α β γ f_i (fun _ _ ↦ 0) x₀ g₀

@[simp]
lemma normEcStep_x {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (z : Fin n → E) (st : NormEcState n E) :
    (normEcStep α β γ f_i z st).x =
      st.x - γ • serverNormalize
        (st.gHat + (β * (n : ℝ)⁻¹) • ∑ i : Fin n,
          (smoothedNorm α (gradient (f_i i) st.x - st.g_i i) + z i)) := rfl

@[simp]
lemma normEcStep_g_i {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (z : Fin n → E) (st : NormEcState n E) (i : Fin n) :
    (normEcStep α β γ f_i z st).g_i i =
      st.g_i i + β • smoothedNorm α (gradient (f_i i) st.x - st.g_i i) := rfl

@[simp]
lemma normEcStep_gHat {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (z : Fin n → E) (st : NormEcState n E) :
    (normEcStep α β γ f_i z st).gHat =
      st.gHat + (β * (n : ℝ)⁻¹) • ∑ i : Fin n,
        (smoothedNorm α (gradient (f_i i) st.x - st.g_i i) + z i) := rfl

@[simp]
lemma normEcIter_zero {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (z : ℕ → Fin n → E) (x₀ : E) (g₀ : Fin n → E) :
    normEcIter α β γ f_i z x₀ g₀ 0 = initNormEcState x₀ g₀ := rfl

@[simp]
lemma normEcIter_succ {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (z : ℕ → Fin n → E) (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    normEcIter α β γ f_i z x₀ g₀ (k + 1) =
      normEcStep α β γ f_i (z k) (normEcIter α β γ f_i z x₀ g₀ k) := rfl

@[simp]
lemma nonPrivateNormEcIter_zero {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) :
    nonPrivateNormEcIter α β γ f_i x₀ g₀ 0 = initNormEcState x₀ g₀ := rfl

@[simp]
lemma nonPrivateNormEcIter_succ {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1) =
      normEcStep α β γ f_i (fun _ ↦ 0) (nonPrivateNormEcIter α β γ f_i x₀ g₀ k) := rfl

/-- Step displacement bound for Algorithm 1: for $\gamma \ge 0$,
$\|(normEcStep\ \alpha\ \beta\ \gamma\ f_i\ z\ st).x - st.x\| \le \gamma$. -/
theorem norm_normEcStep_x_sub_le {n : ℕ} (α β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (f_i : Fin n → E → ℝ) (z : Fin n → E) (st : NormEcState n E) :
    ‖(normEcStep α β γ f_i z st).x - st.x‖ ≤ γ := by
  have hsub : (normEcStep α β γ f_i z st).x - st.x =
      -(γ • serverNormalize
        (st.gHat + (β * (n : ℝ)⁻¹) • ∑ i : Fin n,
          (smoothedNorm α (gradient (f_i i) st.x - st.g_i i) + z i))) := by
    simp only [normEcStep_x]
    abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ]
  exact mul_le_of_le_one_right hγ (norm_serverNormalize_le_one _)

/-- In the non-private setting ($z_i^k = 0$), the server estimator $\hat{g}^k$ coincides
identically with the average of the client memory vectors $\frac{1}{n}\sum_{i=1}^n g_i^k$. -/
theorem nonPrivateNormEcIter_gHat_eq_avg {n : ℕ} (α β γ : ℝ) (f_i : Fin n → E → ℝ)
    (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).gHat =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).g_i i := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [nonPrivateNormEcIter_succ, normEcStep_gHat, normEcStep_g_i, add_zero, ih,
      Finset.sum_add_distrib, smul_add, mul_comm β, mul_smul, Finset.smul_sum]

end Algorithm1

/-! ### Lemma 2, counterexample for $\beta > \alpha$, and strengthened invariant -/

section Lemma2AndInvariants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Repaired Lemma 2 (`\label{lemma:norm21_approach2}`, `main.tex:698-719`)**:
when $\beta \le \alpha$ and $\gamma \le \frac{\beta R}{\alpha + R}\frac{1}{L_{\max}}$ with
$L_{\max} = \max_{i \in [1,n]} L_i > 0$, a single step of Algorithm 1 (with arbitrary noise $z$)
preserves $\max_{i \in [1,n]} \|\nabla f_i(x) - g_i\| \le R$
(note $\beta \le \alpha$ and $R \ge 0$ already ensure $\frac{\beta}{\alpha + R} \le 1$). -/
theorem normEcStep_grad_sub_mem_le_of_le_alpha {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L α β γ R : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hα : 0 < α) (hβ0 : 0 < β) (hβα : β ≤ α) (hγ0 : 0 ≤ γ)
    (z : Fin n → E) (st : NormEcState n E)
    (herr : ∀ i : Fin n, ‖gradient (f_i i) st.x - st.g_i i‖ ≤ R) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    0 < L_max →
    γ ≤ (β * R / (α + R)) / L_max →
    ∀ i : Fin n,
      ‖gradient (f_i i) (normEcStep α β γ f_i z st).x -
          (normEcStep α β γ f_i z st).g_i i‖ ≤ R := by
  intro hne L_max hL_max0 hγ i
  have hL_i : ∀ j : Fin n, L_i j ≤ L_max := fun j ↦
    Finset.le_sup' L_i (Finset.mem_univ j)
  have hγ_mul : γ * L_max ≤ β * R / (α + R) := (le_div_iff₀ hL_max0).1 hγ
  let st' := normEcStep α β γ f_i z st
  have htri : ‖gradient (f_i i) st'.x - st'.g_i i‖ ≤
      ‖gradient (f_i i) st'.x - gradient (f_i i) st.x‖ +
        ‖gradient (f_i i) st.x - st'.g_i i‖ := by
    have hsplit : gradient (f_i i) st'.x - st'.g_i i =
        (gradient (f_i i) st'.x - gradient (f_i i) st.x) +
          (gradient (f_i i) st.x - st'.g_i i) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  have hsmooth : ‖gradient (f_i i) st'.x - gradient (f_i i) st.x‖ ≤ γ * L_max := by
    have h1 := (hf.2.2.2 i).lipschitz st'.x st.x
    have h2 : L_i i * ‖st'.x - st.x‖ ≤ L_max * γ :=
      mul_le_mul (hL_i i) (norm_normEcStep_x_sub_le α β hγ0 f_i z st) (norm_nonneg _)
        hL_max0.le
    linarith [h1, h2]
  have hmem : ‖gradient (f_i i) st.x - st'.g_i i‖ ≤ (1 - β / (α + R)) * R := by
    have hdiff : gradient (f_i i) st.x - st'.g_i i =
        (gradient (f_i i) st.x - st.g_i i) -
          β • smoothedNorm α (gradient (f_i i) st.x - st.g_i i) := by
      simp only [st', normEcStep_g_i]
      abel
    rw [hdiff]
    exact norm_sub_smul_smoothedNorm_le_of_le hα hβ0 hβα (herr i)
  have halg : β * R / (α + R) + (1 - β / (α + R)) * R = R := by ring
  linarith

private lemma norm_euclid_fin1 (c : ℝ) :
    ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ c : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma half_sq_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ x 0)) x := by
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x := by
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * y 0)
        (x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap +
          x 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x :=
      hcoord.mul hcoord
    simpa [sq, two_mul, add_smul] using hmul
  refine (hsq.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, smul_eq_mul]
  ring

private lemma half_sq_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((half_sq_hasFDerivAt x).congr_fderiv (by ext v; simp))).gradient

private lemma half_sq_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      (gradient fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [half_sq_gradient]
    exact half_sq_hasFDerivAt x
  · rw [half_sq_gradient, half_sq_gradient, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]

private lemma half_sq_finiteSum_smooth (n : ℕ) (hn : 0 < n) :
    IsFiniteSumSmoothLowerBounded
      (fun _ : Fin n ↦ fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      0 1 (fun _ ↦ 1) := by
  have hobj : finiteSumObj
      (fun _ : Fin n ↦ fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 := by
    ext y
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [finiteSumObj_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
  refine ⟨hn, fun y ↦ ?_, ?_, fun _ ↦ half_sq_hasLipschitzGrad⟩
  · rw [hobj]; positivity
  · rw [hobj]; exact half_sq_hasLipschitzGrad

/-- **Counterexample to unamended Lemma 2 when $\beta > \alpha$ (`main.tex:700`, `723`)**:
on $n = 2, d = 1$ with $f_i(x) = \frac{1}{2} x^2$ ($L = L_i = L_{\max} = 1$, $f^{\inf} = 0$),
$\alpha = 1$, $x^0 = 0$, $g_0^0 = 2$, and $g_1^0 = 10$, we have exact initial radius
$R = \max_{i \in \{0, 1\}} \|\nabla f_i(x^0) - g_i^0\| = 10$, and choosing $\beta = 10.9$
($\beta / (\alpha + R) = 109 / 110 < 1$) and $\gamma = 109 / 11 = \frac{\beta R}{\alpha + R}
\frac{1}{L_{\max}}$ satisfies every hypothesis of Lemma 2 and Theorem 1 Step 1, yet after one
step $\|\nabla f_0(x^1) - g_0^1\| = 2504 / 165 > 10 = R$. -/
theorem not_normEcStep_oneStep_invariant_without_le_alpha :
    let f_i : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let g₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if i = 0 then (2 : ℝ) else (10 : ℝ)
    let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    let st₁ := normEcStep 1 (109 / 10) (109 / 11) f_i (fun _ ↦ 0) (initNormEcState x₀ g₀)
    IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) ∧
      R = 10 ∧
      (∀ i : Fin 2, ‖gradient (f_i i) x₀ - g₀ i‖ ≤ R) ∧
      (109 / 10 : ℝ) / (1 + R) < 1 ∧
      (109 / 11 : ℝ) ≤ ((109 / 10) * R / (1 + R)) / 1 ∧
      R < ‖gradient (f_i 0) st₁.x - st₁.g_i 0‖ := by
  intro f_i x₀ g₀ R st₁
  have hf_assm : IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) :=
    half_sq_finiteSum_smooth 2 zero_lt_two
  have hdiff0 : gradient (f_i 0) x₀ - g₀ 0 =
      WithLp.toLp 2 fun _ : Fin 1 ↦ (-2 : ℝ) := by
    dsimp only [f_i]
    rw [half_sq_gradient]
    ext j; fin_cases j; simp [x₀, g₀]
  have hdiff1 : gradient (f_i 1) x₀ - g₀ 1 =
      WithLp.toLp 2 fun _ : Fin 1 ↦ (-10 : ℝ) := by
    dsimp only [f_i]
    rw [half_sq_gradient]
    ext j; fin_cases j; simp [x₀, g₀]
  have hn2 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (-2 : ℝ))‖ = 2 := by
    rw [norm_euclid_fin1]; norm_num
  have hn10 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (-10 : ℝ))‖ = 10 := by
    rw [norm_euclid_fin1]; norm_num
  have hR_eq : R = 10 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · change ‖gradient (f_i 0) x₀ - g₀ 0‖ ≤ 10; rw [hdiff0, hn2]; norm_num
      · change ‖gradient (f_i 1) x₀ - g₀ 1‖ ≤ 10; rw [hdiff1, hn10]
    · have h1 := Finset.le_sup' (fun i : Fin 2 ↦ ‖gradient (f_i i) x₀ - g₀ i‖)
        (Finset.mem_univ (1 : Fin 2))
      rwa [hdiff1, hn10] at h1
  have herr0 : ∀ i : Fin 2, ‖gradient (f_i i) x₀ - g₀ i‖ ≤ R := fun i ↦
    Finset.le_sup' (fun k : Fin 2 ↦ ‖gradient (f_i k) x₀ - g₀ k‖) (Finset.mem_univ i)
  have hg1 : st₁.g_i 0 = WithLp.toLp 2 fun _ : Fin 1 ↦ (-79 / 15 : ℝ) := by
    dsimp only [st₁]
    rw [normEcStep_g_i, initNormEcState_x, initNormEcState_g_i, hdiff0, smoothedNorm_def, hn2]
    ext j; fin_cases j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g₀, ↓reduceIte]
    norm_num
  have hgHat1 : st₁.gHat = WithLp.toLp 2 fun _ : Fin 1 ↦ (-427 / 165 : ℝ) := by
    dsimp only [st₁]
    rw [normEcStep_gHat, initNormEcState_gHat, initNormEcState_x, initNormEcState_g_i,
      Fin.sum_univ_two, Fin.sum_univ_two, add_zero, add_zero, hdiff0, hdiff1,
      smoothedNorm_def, smoothedNorm_def, hn2, hn10]
    ext j; fin_cases j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g₀, ↓reduceIte,
      one_ne_zero, Nat.cast_ofNat]
    norm_num
  have hn_gHat1 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (-427 / 165 : ℝ))‖ = 427 / 165 := by
    rw [norm_euclid_fin1]; norm_num
  have hx1 : st₁.x = WithLp.toLp 2 fun _ : Fin 1 ↦ (109 / 11 : ℝ) := by
    ext j; fin_cases j
    have hx_eq : st₁.x = x₀ - (109 / 11 : ℝ) • serverNormalize st₁.gHat := rfl
    rw [hx_eq, hgHat1, serverNormalize_def, hn_gHat1]
    simp only [x₀, PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num
  have hfinal : R < ‖gradient (f_i 0) st₁.x - st₁.g_i 0‖ := by
    have hvec : gradient (f_i 0) st₁.x - st₁.g_i 0 =
        WithLp.toLp 2 fun _ : Fin 1 ↦ (2504 / 165 : ℝ) := by
      dsimp only [f_i]
      rw [half_sq_gradient, hx1, hg1]
      ext j; fin_cases j
      simp only [PiLp.sub_apply]
      norm_num
    rw [hR_eq, hvec, norm_euclid_fin1]
    norm_num
  refine ⟨hf_assm, hR_eq, herr0, ?_, ?_, hfinal⟩ <;> (rw [hR_eq]; norm_num)

/-- **Strengthened error-feedback invariant for Theorems 1 and 2 (`main.tex:450`, `734`, `885`)**:
under ONLY the paper's exact parameter conditions $\beta / (\alpha + R) < 1$ and
$\gamma L_{\max} \le \frac{\beta R}{\alpha + R}$ (with $L_{\max} = \max_{i \in [1,n]} L_i$ and
$R \ge \max_i \|\nabla f_i(x^0) - g_i^0\|$, without requiring $\beta \le \alpha$), for every
iteration $k \in \mathbb{N}$, every client $i \in [1,n]$, and arbitrary noise $(z^k)$:
1. $\|\nabla f_i(x^k) - g_i^k\| \le R + \frac{\beta R}{\alpha + R}$, and
2. $\|\nabla f_i(x^k) - g_i^{k+1}\| \le R$. -/
theorem normEcIter_error_invariants {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L α β γ R : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hα : 0 < α) (hβ0 : 0 < β) (hR0 : 0 ≤ R) (hβR : β / (α + R) < 1)
    (hγ0 : 0 ≤ γ)
    (z : ℕ → Fin n → E) (x₀ : E) (g₀ : Fin n → E)
    (hR_init : ∀ i : Fin n, ‖gradient (f_i i) x₀ - g₀ i‖ ≤ R) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    γ * L_max ≤ β * R / (α + R) →
    ∀ k : ℕ,
      (∀ i : Fin n,
        ‖gradient (f_i i) (normEcIter α β γ f_i z x₀ g₀ k).x -
            (normEcIter α β γ f_i z x₀ g₀ k).g_i i‖ ≤ R + β * R / (α + R)) ∧
      (∀ i : Fin n,
        ‖gradient (f_i i) (normEcIter α β γ f_i z x₀ g₀ k).x -
            (normEcIter α β γ f_i z x₀ g₀ (k + 1)).g_i i‖ ≤ R) := by
  intro hne L_max hγ
  have hL_i : ∀ j : Fin n, L_i j ≤ L_max := fun j ↦
    Finset.le_sup' L_i (Finset.mem_univ j)
  have hstep_bound : ∀ (st : NormEcState n E) (i : Fin n),
      ‖gradient (f_i i) st.x - st.g_i i‖ ≤ R + β * R / (α + R) →
      ‖gradient (f_i i) st.x -
          (st.g_i i + β • smoothedNorm α (gradient (f_i i) st.x - st.g_i i))‖ ≤ R := by
    intro st i hcur
    have hdiff : gradient (f_i i) st.x -
        (st.g_i i + β • smoothedNorm α (gradient (f_i i) st.x - st.g_i i)) =
        (gradient (f_i i) st.x - st.g_i i) -
          β • smoothedNorm α (gradient (f_i i) st.x - st.g_i i) := by abel
    rw [hdiff]
    exact norm_sub_smul_smoothedNorm_le_of_strengthened hα hβ0 hR0 hβR hcur
  intro k
  induction k with
  | zero =>
    have h0 : ∀ i : Fin n,
        ‖gradient (f_i i) (normEcIter α β γ f_i z x₀ g₀ 0).x -
            (normEcIter α β γ f_i z x₀ g₀ 0).g_i i‖ ≤ R + β * R / (α + R) := fun i ↦ by
      simp only [normEcIter_zero, initNormEcState_x, initNormEcState_g_i]
      have hrem : 0 ≤ β * R / (α + R) := by positivity
      linarith [hR_init i]
    exact ⟨h0, fun i ↦ hstep_bound _ i (h0 i)⟩
  | succ k ih =>
    have hk1 : ∀ i : Fin n,
        ‖gradient (f_i i) (normEcIter α β γ f_i z x₀ g₀ (k + 1)).x -
            (normEcIter α β γ f_i z x₀ g₀ (k + 1)).g_i i‖ ≤ R + β * R / (α + R) := by
      intro i
      let stk := normEcIter α β γ f_i z x₀ g₀ k
      let stk1 := normEcIter α β γ f_i z x₀ g₀ (k + 1)
      have htri : ‖gradient (f_i i) stk1.x - stk1.g_i i‖ ≤
          ‖gradient (f_i i) stk1.x - gradient (f_i i) stk.x‖ +
            ‖gradient (f_i i) stk.x - stk1.g_i i‖ := by
        have hsplit : gradient (f_i i) stk1.x - stk1.g_i i =
            (gradient (f_i i) stk1.x - gradient (f_i i) stk.x) +
              (gradient (f_i i) stk.x - stk1.g_i i) := by abel
        rw [hsplit]
        exact norm_add_le _ _
      have hsmooth : ‖gradient (f_i i) stk1.x - gradient (f_i i) stk.x‖ ≤ γ * L_max := by
        have h1 := (hf.2.2.2 i).lipschitz stk1.x stk.x
        have h2 : L_i i * ‖stk1.x - stk.x‖ ≤ L_max * γ :=
          mul_le_mul (hL_i i) (norm_normEcStep_x_sub_le α β hγ0 f_i (z k) stk) (norm_nonneg _)
            ((hf.2.2.2 i).nonneg.trans (hL_i i))
        linarith [h1, h2]
      linarith [ih.2 i]
    exact ⟨hk1, fun i ↦ hstep_bound _ i (hk1 i)⟩

end Lemma2AndInvariants

/-! ### Theorem 1: Non-private convergence of `α-NormEC` -/

section NonPrivateConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Step 3 descent inequality for non-private `α-NormEC`** (`main.tex:742-752`):
for any iteration $k \in \mathbb{N}$ and $\gamma \ge 0$,
$f(x^{k+1}) - f^{\inf} \le (f(x^k) - f^{\inf}) - \gamma \|\nabla f(x^k)\| +
\frac{2\gamma}{n}\sum_{i=1}^n \|\nabla f_i(x^k) - g_i^{k+1}\| + \frac{L\gamma^2}{2}$. -/
theorem nonPrivateNormEc_descent_step {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L α β γ : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hγ0 : 0 ≤ γ) (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    let st := nonPrivateNormEcIter α β γ f_i x₀ g₀ k
    let stNext := nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)
    finiteSumObj f_i stNext.x - f_inf ≤
      (finiteSumObj f_i st.x - f_inf) - γ * ‖gradient (finiteSumObj f_i) st.x‖ +
        2 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) st.x - stNext.g_i i‖) +
        (L / 2) * γ ^ 2 := by
  intro st stNext
  have hsmooth := hf.2.2.1.apply_le_add_inner_add_div_norm_sq st.x stNext.x
  have hdx : stNext.x - st.x = -(γ • serverNormalize stNext.gHat) := by
    simp only [stNext, nonPrivateNormEcIter_succ, normEcStep_x, normEcStep_gHat, st]
    abel
  have hinner : ⟪gradient (finiteSumObj f_i) st.x, stNext.x - st.x⟫ ≤
      -(γ * (‖gradient (finiteSumObj f_i) st.x‖ -
        2 * ‖gradient (finiteSumObj f_i) st.x - stNext.gHat‖)) := by
    rw [hdx, inner_neg_right, inner_smul_right]
    have hlb := norm_sub_two_norm_sub_le_inner_serverNormalize
      (gradient (finiteSumObj f_i) st.x) stNext.gHat
    nlinarith [mul_le_mul_of_nonneg_left hlb hγ0]
  have hnorm_dx : ‖stNext.x - st.x‖ ^ 2 ≤ γ ^ 2 := by
    have h1 : ‖stNext.x - st.x‖ ≤ γ := norm_normEcStep_x_sub_le α β hγ0 f_i (fun _ ↦ 0) st
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hL_nonneg : 0 ≤ L := hf.2.2.1.nonneg
  have hquad : L / 2 * ‖stNext.x - st.x‖ ^ 2 ≤ (L / 2) * γ ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_dx (by positivity)
  have hgHat_eq : stNext.gHat = (n : ℝ)⁻¹ • ∑ i : Fin n, stNext.g_i i :=
    nonPrivateNormEcIter_gHat_eq_avg α β γ f_i x₀ g₀ (k + 1)
  have hgrad_diff : ‖gradient (finiteSumObj f_i) st.x - stNext.gHat‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) st.x - stNext.g_i i‖ := by
    rw [hf.gradient_finiteSumObj st.x, hgHat_eq, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg n))
  have h2γ : 2 * γ * ‖gradient (finiteSumObj f_i) st.x - stNext.gHat‖ ≤
      2 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) st.x - stNext.g_i i‖) :=
    mul_le_mul_of_nonneg_left hgrad_diff (by positivity)
  linarith

/-- **Theorem 1 (`\label{thm:norm_ef21_nondp}`, `main.tex:397-408`, Appendix D)**:
under Assumption 1 (`IsFiniteSumSmoothLowerBounded`), for $\alpha, \beta, \gamma > 0$,
$L_{\max} = \max_{i \in [1,n]} L_i > 0$, $R = \max_{i \in [1,n]} \|\nabla f_i(x^0) - g_i^0\|$,
$\frac{\beta}{\alpha + R} < 1$, and $\gamma \le \frac{\beta R}{\alpha + R}\frac{1}{L_{\max}}$,
the iterates $(x^k)$ of non-private `α-NormEC` satisfy
$\min_{k \in [0,K]} \|\nabla f(x^k)\| \le
\frac{f(x^0) - f^{\inf}}{\gamma (K + 1)} + 2 R + \frac{L}{2}\gamma$. -/
theorem theorem_nonPrivateNormEc {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L α β γ : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hα : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (x₀ : E) (g₀ : Fin n → E) (K : ℕ) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    0 < L_max →
    β / (α + R) < 1 →
    γ ≤ (β * R / (α + R)) / L_max →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ‖gradient (finiteSumObj f_i) (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖) ≤
      (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) + 2 * R + (L / 2) * γ := by
  intro hne L_max R hL_max0 hβR hγ
  have hR_init : ∀ i : Fin n, ‖gradient (f_i i) x₀ - g₀ i‖ ≤ R := fun i ↦
    Finset.le_sup' (fun j ↦ ‖gradient (f_i j) x₀ - g₀ j‖) (Finset.mem_univ i)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR_init ⟨0, hf.1⟩)
  have hγ_mul : γ * L_max ≤ β * R / (α + R) := (le_div_iff₀ hL_max0).1 hγ
  have hinv := normEcIter_error_invariants hf hα hβ0 hR0 hβR hγ0.le
    (fun _ _ ↦ 0) x₀ g₀ hR_init hγ_mul
  let x : ℕ → E := fun k ↦ (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x
  let V : ℕ → ℝ := fun k ↦ finiteSumObj f_i (x k) - f_inf
  have hstep : ∀ k : ℕ,
      γ * ‖gradient (finiteSumObj f_i) (x k)‖ ≤
        (V k - V (k + 1)) + (2 * γ * R + (L / 2) * γ ^ 2) := by
    intro k
    have hdesc := nonPrivateNormEc_descent_step (α := α) (β := β) hf hγ0.le x₀ g₀ k
    have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradient (f_i i) (x k) - (nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).g_i i‖ ≤ R := by
      have h1 : ∑ i : Fin n,
          ‖gradient (f_i i) (x k) - (nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).g_i i‖ ≤
          ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ ↦ (hinv k).2 i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hf.1
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖gradient (f_i i) (x k) - (nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).g_i i‖
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * R) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn_pos.le)
        _ = R := inv_mul_cancel_left₀ hn_pos.ne' R
    have h2γR : 2 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradient (f_i i) (x k) - (nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).g_i i‖) ≤
        2 * γ * R := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    dsimp only [V, x] at hdesc ⊢
    linarith
  have hsum : ∑ k ∈ Finset.range (K + 1), γ * ‖gradient (finiteSumObj f_i) (x k)‖ ≤
      (V 0 - V (K + 1)) + ((K : ℝ) + 1) * (2 * γ * R + (L / 2) * γ ^ 2) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (K + 1)) ↦ hstep k
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' V (K + 1), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hVK1 : 0 ≤ V (K + 1) := sub_nonneg.2 (hf.2.1 (x (K + 1)))
  have hV0 : V 0 = finiteSumObj f_i x₀ - f_inf := rfl
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hγK1_pos : 0 < γ * ((K : ℝ) + 1) := mul_pos hγ0 hK1_pos
  have hsum_grad : γ * ∑ k ∈ Finset.range (K + 1), ‖gradient (finiteSumObj f_i) (x k)‖ ≤
      (finiteSumObj f_i x₀ - f_inf) + ((K : ℝ) + 1) * (2 * γ * R + (L / 2) * γ ^ 2) := by
    rw [Finset.mul_sum]
    linarith
  have hmin_le_avg : (Finset.Iic K).inf' Finset.nonempty_Iic
      (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) * ((K : ℝ) + 1) ≤
      ∑ k ∈ Finset.range (K + 1), ‖gradient (finiteSumObj f_i) (x k)‖ := by
    have hcard : ((Finset.range (K + 1)).card : ℝ) = (K : ℝ) + 1 := by
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    rw [mul_comm, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, ← Finset.mem_Iic] at hk
    exact Finset.inf'_le (fun j ↦ ‖gradient (finiteSumObj f_i) (x j)‖) hk
  have hmul_le : (Finset.Iic K).inf' Finset.nonempty_Iic
      (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) * (γ * ((K : ℝ) + 1)) ≤
      (finiteSumObj f_i x₀ - f_inf) + ((K : ℝ) + 1) * (2 * γ * R + (L / 2) * γ ^ 2) := by
    calc
      (Finset.Iic K).inf' Finset.nonempty_Iic
          (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) * (γ * ((K : ℝ) + 1))
          = γ * ((Finset.Iic K).inf' Finset.nonempty_Iic
              (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) * ((K : ℝ) + 1)) := by ring
      _ ≤ γ * ∑ k ∈ Finset.range (K + 1), ‖gradient (finiteSumObj f_i) (x k)‖ :=
          mul_le_mul_of_nonneg_left hmin_le_avg hγ0.le
      _ ≤ (finiteSumObj f_i x₀ - f_inf) + ((K : ℝ) + 1) * (2 * γ * R + (L / 2) * γ ^ 2) :=
          hsum_grad
  have hdiv : (Finset.Iic K).inf' Finset.nonempty_Iic
      (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) ≤
      ((finiteSumObj f_i x₀ - f_inf) + ((K : ℝ) + 1) * (2 * γ * R + (L / 2) * γ ^ 2)) /
        (γ * ((K : ℝ) + 1)) :=
    (le_div_iff₀ hγK1_pos).2 hmul_le
  have hrhs : ((finiteSumObj f_i x₀ - f_inf) +
      ((K : ℝ) + 1) * (2 * γ * R + (L / 2) * γ ^ 2)) / (γ * ((K : ℝ) + 1)) =
      (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) + 2 * R + (L / 2) * γ := by
    field_simp [hγ0.ne', hK1_pos.ne']
    ring
  dsimp only [x] at hdiv
  linarith [hdiv, hrhs]

end NonPrivateConvergence

/-! ### Corollary 1, Eq. (12), and Appendix F -/

section NonPrivateCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Corollary 1 (`\label{corr:norm_ef21_nondp}`, `main.tex:413-420`, Appendix E)**:
choosing $g_i^0$ with $\max_{i \in [1,n]} \|\nabla f_i(x^0) - g_i^0\| = D (K + 1)^{-1/2}$
($D > 0$), $\alpha > \beta > 0$, $L_{\max} = \max_{i \in [1,n]} L_i > 0$, and
$\gamma = \frac{\beta}{L_{\max}} \frac{D}{\alpha + D} \frac{1}{(K + 1)^{1/2}}$,
non-private `α-NormEC` achieves $\min_{k \in [0,K]} \|\nabla f(x^k)\| \le \frac{C}{(K + 1)^{1/2}}$
with $C = \frac{L_{\max}(\alpha + D)}{\beta D}(f(x^0) - f^{\inf}) + 2 D +
\frac{L}{2}\frac{\beta D}{L_{\max}(\alpha + D)}$. -/
theorem corollary_nonPrivateNormEc_rate {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L α β γ D : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hD : 0 < D) (hβ0 : 0 < β) (hβα : β < α)
    (x₀ : E) (g₀ : Fin n → E) (K : ℕ) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    0 < L_max →
    R = D / Real.sqrt ((K : ℝ) + 1) →
    γ = (β / L_max) * (D / (α + D)) / Real.sqrt ((K : ℝ) + 1) →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ‖gradient (finiteSumObj f_i) (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖) ≤
      ((L_max * (α + D) / (β * D)) * (finiteSumObj f_i x₀ - f_inf) +
        2 * D + (L / 2) * (β * D / (L_max * (α + D)))) / Real.sqrt ((K : ℝ) + 1) := by
  intro hne L_max R hL_max0 hR_eq hγ_eq
  have hα : 0 < α := hβ0.trans hβα
  have hK1_ge_one : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hs_ge_one : (1 : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) := by
    simp
  have hs_pos : 0 < Real.sqrt ((K : ℝ) + 1) := zero_lt_one.trans_le hs_ge_one
  have hs_sq : Real.sqrt ((K : ℝ) + 1) ^ 2 = (K : ℝ) + 1 :=
    Real.sq_sqrt (zero_le_one.trans hK1_ge_one)
  have hR_pos : 0 < R := by
    rw [hR_eq]
    exact div_pos hD hs_pos
  have hγ0 : 0 < γ := by
    rw [hγ_eq]
    positivity
  have hβR : β / (α + R) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hγ_le : γ ≤ (β * R / (α + R)) / L_max := by
    rw [hγ_eq, hR_eq]
    have hden1 : 0 < α + D := by positivity
    have hden2 : 0 < α + D / Real.sqrt ((K : ℝ) + 1) := by positivity
    have hnum_le : (β / L_max) * (D / (α + D)) / Real.sqrt ((K : ℝ) + 1) * L_max ≤
        β * (D / Real.sqrt ((K : ℝ) + 1)) / (α + D / Real.sqrt ((K : ℝ) + 1)) := by
      have h1 : (β / L_max) * (D / (α + D)) / Real.sqrt ((K : ℝ) + 1) * L_max =
          β * D / ((α + D) * Real.sqrt ((K : ℝ) + 1)) := by
        field_simp [hL_max0.ne', hden1.ne', hs_pos.ne']
      have h2 : β * (D / Real.sqrt ((K : ℝ) + 1)) / (α + D / Real.sqrt ((K : ℝ) + 1)) =
          β * D / (α * Real.sqrt ((K : ℝ) + 1) + D) := by
        field_simp [hs_pos.ne', hden2.ne']
      rw [h1, h2]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith
    exact (le_div_iff₀ hL_max0).2 hnum_le
  have hthm := theorem_nonPrivateNormEc hf hα hβ0 hγ0 x₀ g₀ K hL_max0 hβR hγ_le
  have hden1 : 0 < α + D := by positivity
  have halg : (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) + 2 * R + (L / 2) * γ =
      ((L_max * (α + D) / (β * D)) * (finiteSumObj f_i x₀ - f_inf) +
        2 * D + (L / 2) * (β * D / (L_max * (α + D)))) / Real.sqrt ((K : ℝ) + 1) := by
    rw [hγ_eq, hR_eq]
    field_simp [hL_max0.ne', hD.ne', hβ0.ne', hden1.ne', hs_pos.ne']
    rw [hs_sq]
    ring
  rwa [halg] at hthm

/-- **Balanced-$\beta$ specialization of Corollary 1 (`\label{eqn:final_bound_norm21}`, Eq. (12))**:
choosing $\beta = \frac{L_{\max}(\alpha + D)}{D}\sqrt{\frac{2(f(x^0) - f^{\inf})}{L}}$
(with $L > 0$, $L_{\max} = \max_{i \in [1,n]} L_i > 0$, $f(x^0) > f^{\inf}$, and
$\alpha > \beta > 0$) equalizes the two $\beta$-dependent terms in Corollary 1 and yields
$\min_{k \in [0,K]} \|\nabla f(x^k)\| \le
\frac{\sqrt{2 L (f(x^0) - f^{\inf})} + 2 D}{(K + 1)^{1/2}}$. -/
theorem corollary_nonPrivateNormEc_balanced {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L α β γ D : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hL0 : 0 < L) (hD : 0 < D) (hα : 0 < α) (x₀ : E) (g₀ : Fin n → E)
    (hgap : 0 < finiteSumObj f_i x₀ - f_inf) (hβα : β < α) (K : ℕ) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    0 < L_max →
    β = (L_max * (α + D) / D) * Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) →
    R = D / Real.sqrt ((K : ℝ) + 1) →
    γ = (β / L_max) * (D / (α + D)) / Real.sqrt ((K : ℝ) + 1) →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ‖gradient (finiteSumObj f_i) (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖) ≤
      (Real.sqrt (2 * L * (finiteSumObj f_i x₀ - f_inf)) + 2 * D) /
        Real.sqrt ((K : ℝ) + 1) := by
  intro hne L_max R hL_max0 hβ_eq hR_eq hγ_eq
  have hrad_pos : 0 < 2 * (finiteSumObj f_i x₀ - f_inf) / L := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) :=
    Real.sqrt_pos.2 hrad_pos
  have hβ0 : 0 < β := by
    rw [hβ_eq]
    positivity
  have hcorr := corollary_nonPrivateNormEc_rate hf hD hβ0 hβα x₀ g₀ K hL_max0 hR_eq hγ_eq
  have hden1 : 0 < α + D := by positivity
  have hsqrt_sq : Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) ^ 2 =
      2 * (finiteSumObj f_i x₀ - f_inf) / L := Real.sq_sqrt hrad_pos.le
  have hsqrt_L : L * Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) =
      Real.sqrt (2 * L * (finiteSumObj f_i x₀ - f_inf)) := by
    have hL_eq : L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL0.le).symm
    conv_lhs => arg 1; rw [hL_eq]
    rw [← Real.sqrt_mul (sq_nonneg L)]
    congr 1
    field_simp [hL0.ne']
  have hC_eq : (L_max * (α + D) / (β * D)) * (finiteSumObj f_i x₀ - f_inf) +
      2 * D + (L / 2) * (β * D / (L_max * (α + D))) =
      Real.sqrt (2 * L * (finiteSumObj f_i x₀ - f_inf)) + 2 * D := by
    have hterm1 : (L_max * (α + D) / (β * D)) * (finiteSumObj f_i x₀ - f_inf) =
        (L / 2) * Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) := by
      rw [hβ_eq]
      have hmul : Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) *
          Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) =
          2 * (finiteSumObj f_i x₀ - f_inf) / L := by
        rw [← sq, hsqrt_sq]
      calc
        L_max * (α + D) /
            (L_max * (α + D) / D * Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) * D) *
            (finiteSumObj f_i x₀ - f_inf)
            = (finiteSumObj f_i x₀ - f_inf) /
                Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) := by
              field_simp [hL_max0.ne', hden1.ne', hD.ne', hsqrt_pos.ne']
        _ = (L / 2) * Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) := by
              rw [div_eq_iff hsqrt_pos.ne']
              symm
              calc
                (L / 2) * Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) *
                    Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L)
                    = (L / 2) * (Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) *
                        Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L)) := by ring
                _ = (L / 2) * (2 * (finiteSumObj f_i x₀ - f_inf) / L) := by rw [hmul]
                _ = finiteSumObj f_i x₀ - f_inf := by field_simp [hL0.ne']
    have hterm2 : (L / 2) * (β * D / (L_max * (α + D))) =
        (L / 2) * Real.sqrt (2 * (finiteSumObj f_i x₀ - f_inf) / L) := by
      rw [hβ_eq]
      field_simp [hL_max0.ne', hden1.ne', hD.ne']
    rw [hterm1, hterm2]
    linarith [hsqrt_L]
  rwa [hC_eq] at hcorr

/-- **Counterexample to unamended Corollary 1 under strict stepsize inequality
(`\label{corr:norm_ef21_nondp}`, `main.tex:415`)**:
on $n = 2, d = 1$ with $f_i(x) = \frac{1}{2} x^2$ ($L = L_i = L_{\max} = 1$, $f^{\inf} = 0$),
$K = 24$, $D = 1$, $\alpha = 2$, $\beta = 1$ ($\alpha > \beta > 0$), $x^0 = 2$,
$g_i^0 = 9 / 5$ (so $R = \max_i \|\nabla f_i(x^0) - g_i^0\| = 1 / 5 = D / \sqrt{K + 1}$), and
$\gamma = 1 / 1000 < \frac{\beta}{L_{\max}}\frac{D}{\alpha + D}\frac{1}{\sqrt{K + 1}} = 1 / 15$,
every hypothesis of Theorem 1 and unamended Corollary 1 holds, yet the actual iterates of
`nonPrivateNormEcIter` satisfy
$\min_{k \in [0, 24]} \|\nabla f(x^k)\| \ge 1.976 > \frac{49}{30} = \frac{C}{\sqrt{K + 1}}$. -/
theorem not_corollary_nonPrivateNormEc_of_lt :
    let f_i : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)
    let g₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (9 / 5 : ℝ)
    let K : ℕ := 24
    let D : ℝ := 1
    let α : ℝ := 2
    let β : ℝ := 1
    let γ : ℝ := 1 / 1000
    let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    let C : ℝ := (1 * (α + D) / (β * D)) * (finiteSumObj f_i x₀ - 0) +
      2 * D + ((1 : ℝ) / 2) * (β * D / (1 * (α + D)))
    IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) ∧
      R = D / Real.sqrt ((K : ℝ) + 1) ∧
      0 < γ ∧
      γ < (β / 1) * (D / (α + D)) / Real.sqrt ((K : ℝ) + 1) ∧
      β / (α + R) < 1 ∧
      γ ≤ (β * R / (α + R)) / 1 ∧
      C / Real.sqrt ((K : ℝ) + 1) <
        (Finset.Iic K).inf' Finset.nonempty_Iic
          (fun k ↦ ‖gradient (finiteSumObj f_i)
            (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖) := by
  intro f_i x₀ g₀ K D α β γ R C
  have hf_assm : IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) :=
    half_sq_finiteSum_smooth 2 zero_lt_two
  have hsqrt25 : Real.sqrt ((K : ℝ) + 1) = 5 := by
    have h25 : ((K : ℝ) + 1) = 5 ^ 2 := by dsimp [K]; norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  have hdiff : ∀ i : Fin 2, gradient (f_i i) x₀ - g₀ i =
      WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 5 : ℝ) := fun i ↦ by
    ext j; fin_cases j
    simp only [f_i, half_sq_gradient, x₀, g₀, PiLp.sub_apply]
    norm_num
  have hnorm_diff : ∀ i : Fin 2, ‖gradient (f_i i) x₀ - g₀ i‖ = 1 / 5 := fun i ↦ by
    rw [hdiff i, norm_euclid_fin1]; norm_num
  have hR_val : R = 1 / 5 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ (hnorm_diff i).le
    · have h0 := Finset.le_sup' (fun i : Fin 2 ↦ ‖gradient (f_i i) x₀ - g₀ i‖)
        (Finset.mem_univ (0 : Fin 2))
      rwa [hnorm_diff 0] at h0
  have hR_eq : R = D / Real.sqrt ((K : ℝ) + 1) := by
    rw [hR_val, hsqrt25]
  have hf_obj : ∀ x : EuclideanSpace ℝ (Fin 1), finiteSumObj f_i x = (1 / 2 : ℝ) * (x 0) ^ 2 := by
    intro x
    rw [finiteSumObj_def, Fin.sum_univ_two]
    dsimp [f_i]
    ring
  have hgrad_obj : ∀ x : EuclideanSpace ℝ (Fin 1), gradient (finiteSumObj f_i) x = x := by
    intro x
    rw [hf_assm.gradient_finiteSumObj x, Fin.sum_univ_two, half_sq_gradient]
    ext j; fin_cases j
    simp
    ring
  have hx₀_norm : ‖x₀‖ = 2 := by
    dsimp [x₀]; rw [norm_euclid_fin1]; norm_num
  have hdist : ∀ k : ℕ, ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x - x₀‖ ≤ (k : ℝ) * γ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).x -
          (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖ ≤ γ :=
        norm_normEcStep_x_sub_le α β (by dsimp [γ]; norm_num) f_i (fun _ ↦ 0) _
      have htri : ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).x - x₀‖ ≤
          ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).x -
            (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖ +
          ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x - x₀‖ := by
        have hsp : (nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).x - x₀ =
            ((nonPrivateNormEcIter α β γ f_i x₀ g₀ (k + 1)).x -
              (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x) +
            ((nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x - x₀) := by abel
        rw [hsp]; exact norm_add_le _ _
      push_cast
      linarith
  have hC_val : C / Real.sqrt ((K : ℝ) + 1) = 49 / 30 := by
    dsimp [C, α, β, D, x₀]
    rw [hf_obj, hsqrt25]
    simp
    norm_num
  have hinf_gt : C / Real.sqrt ((K : ℝ) + 1) <
      (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ‖gradient (finiteSumObj f_i)
          (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖) := by
    rw [Finset.lt_inf'_iff, hC_val]
    intro k hk
    have hk_le : (k : ℝ) ≤ 24 := by exact_mod_cast Finset.mem_Iic.1 hk
    have hdk : ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x - x₀‖ ≤ 24 * (1 / 1000 : ℝ) := by
      have h1 := hdist k
      dsimp [γ] at h1
      linarith
    have hrev : ‖x₀‖ - ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x - x₀‖ ≤
        ‖(nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x‖ := by
      have h := norm_sub_norm_le x₀ (x₀ - (nonPrivateNormEcIter α β γ f_i x₀ g₀ k).x)
      rw [sub_sub_cancel, norm_sub_rev] at h
      exact h
    rw [hgrad_obj]
    linarith [hx₀_norm]
  refine ⟨hf_assm, hR_eq, by dsimp [γ]; norm_num, ?_, ?_, ?_, hinf_gt⟩
  · rw [hsqrt25]; dsimp [γ, β, D, α]; norm_num
  · rw [hR_val]; dsimp [β, α]; norm_num
  · rw [hR_val]; dsimp [γ, β, α]; norm_num

/-- **Counterexample to replacing $\alpha > \beta$ by $\alpha > 1$ in Eq. (12) (`main.tex:423`)**:
on $n = 2, d = 1$ with $f_i(x) = \frac{1}{2} x^2$ ($L = L_{\max} = 1$, $f^{\inf} = 0$),
$K = 24$, $D = 1$, $\alpha = 2 > 1$, $x^0 = 2$, and $g_i^0 = 9 / 5$ ($R = 1 / 5$), the balanced
parameter $\beta = \frac{L_{\max}(\alpha + D)}{D}\sqrt{\frac{2(f(x^0) - f^{\inf})}{L}} = 6$
violates both $\beta < \alpha$ and Theorem 1's contraction condition $\beta / (\alpha + R) < 1$. -/
theorem not_balanced_beta_lt_alpha_of_one_lt_alpha :
    let f_i : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (2 : ℝ)
    let D : ℝ := 1
    let α : ℝ := 2
    let R : ℝ := 1 / 5
    let β : ℝ := (1 * (α + D) / D) * Real.sqrt (2 * (finiteSumObj f_i x₀ - 0) / 1)
    IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) ∧
      1 < α ∧ ¬ (β < α) ∧ ¬ (β / (α + R) < 1) := by
  intro f_i x₀ D α R β
  have hf_assm : IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) :=
    half_sq_finiteSum_smooth 2 zero_lt_two
  have hf_x0 : finiteSumObj f_i x₀ = 2 := by
    rw [finiteSumObj_def, Fin.sum_univ_two]
    dsimp [f_i, x₀]
    norm_num
  have hβ_val : β = 6 := by
    dsimp [β, α, D]
    rw [hf_x0]
    have h4 : (2 * (2 - (0 : ℝ)) / 1) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq zero_le_two]
    norm_num
  refine ⟨hf_assm, by dsimp [α]; norm_num, ?_, ?_⟩ <;> (rw [hβ_val]; dsimp [α, R]; norm_num)

/-- **Appendix F comparison (`\label{app:compare_norm21_clip21}`, `main.tex:774-785`)**:
for any smooth finite-sum objective (`IsFiniteSumSmoothLowerBounded f_i f_inf L L_i`), iterate
sequence $x : \mathbb{N} \to E$, and horizon $K \in \mathbb{N}$:
1. the minimum gradient norm over $[0, K]$ is bounded by the uniform-iterate average and by the
   root-mean-square gradient norm (`main.tex:776-777`), and
2. with $L_{\max} = \max_{i \in [1,n]} L_i > 0$, $\Delta_f = f(x^0) - f^{\inf} > 0$,
   $C_1 = \max_{i \in [1,n]} \|\nabla f_i(x^0)\|$,
   $C_2 = \max(\max(L, L_{\max})\Delta_f, C_1^2)$, and
   $\tau = \frac{L_{\max}}{\sqrt{2 L}}\sqrt{\Delta_f}$ (`main.tex:780-782`), the `Clip21` rate
   simplifies to $\sqrt{\frac{2 L \Delta_f}{K + 1}} +
   \frac{\sqrt{(1 + \frac{C_1 \sqrt{2 L}}{L_{\max}\sqrt{\Delta_f}}) C_2}}{\sqrt{K + 1}}$
   (`main.tex:785`). -/
theorem clip21_comparison_bound {n : ℕ} {f_i : Fin n → E → ℝ}
    {f_inf L : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hL0 : 0 < L) (x : ℕ → E) (K : ℕ) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let Δ_f : ℝ := finiteSumObj f_i (x 0) - f_inf
    let C₁ : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) (x 0)‖
    let C₂ : ℝ := max (max L L_max * Δ_f) (C₁ ^ 2)
    let τ : ℝ := (L_max / Real.sqrt (2 * L)) * Real.sqrt Δ_f
    0 < L_max →
    0 < Δ_f →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) ≤
      ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ ∧
    ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ ≤
      Real.sqrt (((K : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ ^ 2) ∧
    (L_max * Δ_f) / (τ * Real.sqrt ((K : ℝ) + 1)) +
        Real.sqrt ((1 + C₁ / τ) * C₂) / Real.sqrt ((K : ℝ) + 1) =
      Real.sqrt ((2 * L * Δ_f) / ((K : ℝ) + 1)) +
        Real.sqrt ((1 + (C₁ * Real.sqrt (2 * L)) / (L_max * Real.sqrt Δ_f)) * C₂) /
          Real.sqrt ((K : ℝ) + 1) := by
  intro hne L_max Δ_f C₁ C₂ τ hL_max0 hΔ
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hcard : ((Finset.Iic K).card : ℝ) = (K : ℝ) + 1 := by
    rw [Nat.card_Iic, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · have hle : (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) * ((K : ℝ) + 1) ≤
        ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ := by
      rw [mul_comm, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦
        Finset.inf'_le (fun j ↦ ‖gradient (finiteSumObj f_i) (x j)‖) hk
    calc
      (Finset.Iic K).inf' Finset.nonempty_Iic (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖)
          = ((K : ℝ) + 1)⁻¹ *
              ((Finset.Iic K).inf' Finset.nonempty_Iic
                (fun k ↦ ‖gradient (finiteSumObj f_i) (x k)‖) * ((K : ℝ) + 1)) := by
            field_simp [hK1_pos.ne']
      _ ≤ ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hK1_pos.le)
  · let m : ℝ := ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖
    have hvar : 0 ≤ ∑ k ∈ Finset.Iic K, (‖gradient (finiteSumObj f_i) (x k)‖ - m) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ k ∈ Finset.Iic K, (‖gradient (finiteSumObj f_i) (x k)‖ - m) ^ 2 =
        (∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ ^ 2) -
          ((K : ℝ) + 1) * m ^ 2 := by
      have h1 : ∀ k : ℕ, (‖gradient (finiteSumObj f_i) (x k)‖ - m) ^ 2 =
          ‖gradient (finiteSumObj f_i) (x k)‖ ^ 2 -
            2 * m * ‖gradient (finiteSumObj f_i) (x k)‖ + m ^ 2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard]
      have hsum_m : ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ =
          ((K : ℝ) + 1) * m := by
        dsimp [m]
        field_simp [hK1_pos.ne']
      rw [hsum_m]
      ring
    have hm_sq : m ^ 2 ≤ ((K : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ ^ 2 := by
      have hle_mul : ((K : ℝ) + 1) * m ^ 2 ≤
          ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ ^ 2 := by linarith
      calc
        m ^ 2 = ((K : ℝ) + 1)⁻¹ * (((K : ℝ) + 1) * m ^ 2) := by field_simp [hK1_pos.ne']
        _ ≤ ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Iic K, ‖gradient (finiteSumObj f_i) (x k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hle_mul (inv_nonneg.2 hK1_pos.le)
    exact Real.le_sqrt_of_sq_le hm_sq
  · have hsK_pos : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.2 hK1_pos
    have hs2L_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.2 (by positivity)
    have hsΔ_pos : 0 < Real.sqrt Δ_f := Real.sqrt_pos.2 hΔ
    have hτ_pos : 0 < τ := by dsimp [τ]; positivity
    have hsqΔ : Real.sqrt Δ_f ^ 2 = Δ_f := Real.sq_sqrt hΔ.le
    have hterm1 : (L_max * Δ_f) / (τ * Real.sqrt ((K : ℝ) + 1)) =
        Real.sqrt ((2 * L * Δ_f) / ((K : ℝ) + 1)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        div_eq_div_iff (mul_ne_zero hτ_pos.ne' hsK_pos.ne') hsK_pos.ne']
      have hmul_τ : τ * Real.sqrt (2 * L) * Real.sqrt Δ_f = L_max * Δ_f := by
        dsimp [τ]
        calc
          L_max / Real.sqrt (2 * L) * Real.sqrt Δ_f * Real.sqrt (2 * L) * Real.sqrt Δ_f
              = L_max * (Real.sqrt (2 * L) / Real.sqrt (2 * L)) *
                  (Real.sqrt Δ_f ^ 2) := by ring
          _ = L_max * 1 * Δ_f := by rw [div_self hs2L_pos.ne', hsqΔ]
          _ = L_max * Δ_f := by ring
      calc
        L_max * Δ_f * Real.sqrt ((K : ℝ) + 1)
            = (τ * Real.sqrt (2 * L) * Real.sqrt Δ_f) * Real.sqrt ((K : ℝ) + 1) := by
              rw [hmul_τ]
        _ = Real.sqrt (2 * L) * Real.sqrt Δ_f * (τ * Real.sqrt ((K : ℝ) + 1)) := by ring
    have hterm2 : C₁ / τ = (C₁ * Real.sqrt (2 * L)) / (L_max * Real.sqrt Δ_f) := by
      dsimp [τ]
      field_simp [hs2L_pos.ne', hL_max0.ne', hsΔ_pos.ne']
    rw [hterm1, hterm2]

end NonPrivateCorollaries

end Papers.arxiv_2502_13482
