/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Technical Limit Lemma and Monotone Convergence on Rays

This module formalizes Appendix B (Lemma 5) and the monotone convergence helper used in Section 3.1
of K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes, *"Asymptotic behavior for a general class
of spreading models"* (`arXiv:2511.02437v1`).

## Main declarations

- `Papers.arxiv_2511_02437.not_eventually_le_of_hasDerivAt_add_of_tendsto_zero`
- `Papers.arxiv_2511_02437.not_eventually_le_neg_of_hasDerivAt_add_of_tendsto_zero`
- `Papers.arxiv_2511_02437.not_eventually_le_abs_of_hasDerivAt_add_of_tendsto_zero`
- `Papers.arxiv_2511_02437.tendsto_zero_of_hasDerivAt_add_of_tendsto_zero_of_tendsto`
- `Papers.arxiv_2511_02437.tendsto_zero_of_hasDerivAt_sub_of_tendsto_zero_of_tendsto`
- `Papers.arxiv_2511_02437.exists_lemma_limit_combi_counterexample`
- `Papers.arxiv_2511_02437.exists_tendsto_of_antitoneOn_Ici`

## Source correspondence

- `main.tex`:
  - Appendix B, Lemma 5 (`\label{lemma:limit_combi}`, lines 1864–1880):
    `not_eventually_le_abs_of_hasDerivAt_add_of_tendsto_zero`,
    `tendsto_zero_of_hasDerivAt_add_of_tendsto_zero_of_tendsto`,
    `tendsto_zero_of_hasDerivAt_sub_of_tendsto_zero_of_tendsto`,
    `exists_lemma_limit_combi_counterexample`.
  - Section 3.1, monotone convergence on $[0, \infty)$ (lines 454 & 471):
    `exists_tendsto_of_antitoneOn_Ici`.

## Formalization Notes

- **Appendix B, Lemma 5 (`\label{lemma:limit_combi}`, `main.tex` lines 1864–1880)**:
  Under the stated hypotheses ($y' = f + g$ on $\mathbb{R}_{\ge 0}$, $0 < y < 1$, $g \to 0$, and
  $f \ge 0$ or $f \le 0$), the proof in lines 1869–1879 establishes $\liminf_{t \to \infty} |f(t)|
  = 0$ (`not_eventually_le_abs_of_hasDerivAt_add_of_tendsto_zero`), whereas $\lim_{t \to \infty}
  f(t) = 0$ and $\lim_{t \to \infty} y'(t) = 0$ fail without a convergence or uniform-continuity
  assumption on $f$, witnessed by the smooth counterexample
  `exists_lemma_limit_combi_counterexample`. At the sole call site in the paper (Theorem 1,
  line 482), $f(t) = -O_m(y(t))$ already has a finite limit as $t \to \infty$, so
  `tendsto_zero_of_hasDerivAt_sub_of_tendsto_zero_of_tendsto` applies with zero additional
  hypotheses on Theorem 1.
-/

public section

namespace Papers.arxiv_2511_02437

open Filter Topology

/-- If `y, f, g : ℝ → ℝ` satisfy $y'(t) = f(t) + g(t)$ and $0 < y(t) < 1$ for all $t \ge 0$ with
$\lim_{t \to \infty} g(t) = 0$, then $f(t)$ cannot remain bounded below by $\varepsilon > 0$ on
any ray $[T_0, \infty)$ with $T_0 \ge 0$. -/
theorem not_eventually_le_of_hasDerivAt_add_of_tendsto_zero {y f g : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt y (f t + g t) t)
    (hy : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hg : Tendsto g atTop (𝓝 0)) {ε T₀ : ℝ} (hε : 0 < ε) (hT₀ : 0 ≤ T₀) :
    ¬ ∀ t ≥ T₀, ε ≤ f t := by
  intro hf
  have hg_ev : ∀ᶠ t in atTop, -(ε / 2) < g t :=
    (tendsto_order.mp hg).1 (-(ε / 2)) (by linarith)
  rw [eventually_atTop] at hg_ev
  obtain ⟨T₁, hT₁⟩ := hg_ev
  let T : ℝ := max T₀ T₁
  have hT_nonneg : 0 ≤ T := hT₀.trans (le_max_left T₀ T₁)
  let φ : ℝ → ℝ := fun s ↦ y s - (ε / 2) * s
  have hφ_deriv : ∀ s ≥ T, HasDerivAt φ (f s + g s - ε / 2) s := fun s hs ↦ by
    have hd1 := hderiv s (hT_nonneg.trans hs)
    have hd2 : HasDerivAt (fun τ ↦ (ε / 2) * τ) (ε / 2) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (ε / 2)
    exact hd1.sub hd2
  have hφ_cont : ContinuousOn φ (Set.Ici T) :=
    fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hφ_mono : MonotoneOn φ (Set.Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) hφ_cont
      (fun s hs ↦ (hφ_deriv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs' : T ≤ s := interior_subset hs
    have hf_s : ε ≤ f s := hf s ((le_max_left T₀ T₁).trans hs')
    have hg_s : -(ε / 2) < g s := hT₁ s ((le_max_right T₀ T₁).trans hs')
    linarith
  let Δ : ℝ := 2 / ε
  have hΔ_pos : 0 < Δ := div_pos zero_lt_two hε
  have hle : φ T ≤ φ (T + Δ) :=
    hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hmul : (ε / 2) * Δ = 1 := by dsimp [Δ]; field_simp
  have hstep : y T + 1 ≤ y (T + Δ) := by dsimp [φ] at hle; nlinarith
  have hyT : 0 < y T := (hy T hT_nonneg).1
  have hyTΔ : y (T + Δ) < 1 := (hy (T + Δ) (by linarith)).2
  linarith

/-- If `y, f, g : ℝ → ℝ` satisfy $y'(t) = f(t) + g(t)$ and $0 < y(t) < 1$ for all $t \ge 0$ with
$\lim_{t \to \infty} g(t) = 0$, then $f(t)$ cannot remain bounded above by $-\varepsilon < 0$ on
any ray $[T_0, \infty)$ with $T_0 \ge 0$. -/
theorem not_eventually_le_neg_of_hasDerivAt_add_of_tendsto_zero {y f g : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt y (f t + g t) t)
    (hy : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hg : Tendsto g atTop (𝓝 0)) {ε T₀ : ℝ} (hε : 0 < ε) (hT₀ : 0 ≤ T₀) :
    ¬ ∀ t ≥ T₀, f t ≤ -ε := by
  intro hf
  refine not_eventually_le_of_hasDerivAt_add_of_tendsto_zero
    (y := fun t ↦ 1 - y t) (f := fun t ↦ -f t) (g := fun t ↦ -g t) ?_ ?_ ?_ hε hT₀ ?_
  · intro t ht; simpa only [neg_add_rev, add_comm] using (hderiv t ht).const_sub 1
  · intro t ht; obtain ⟨h1, h2⟩ := hy t ht; exact ⟨by linarith, by linarith⟩
  · simpa only [neg_zero] using hg.neg
  · intro t ht; have := hf t ht; linarith

/-- If $y'(t) = f(t) + g(t)$ and $0 < y(t) < 1$ for all $t \ge 0$, $\lim_{t \to \infty} g(t) = 0$,
and $f$ is either non-negative or non-positive on $[0, \infty)$, then $|f(t)|$ cannot remain
bounded below by $\varepsilon > 0$ on $[T_0, \infty)$ for any $T_0 \ge 0$. -/
theorem not_eventually_le_abs_of_hasDerivAt_add_of_tendsto_zero {y f g : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt y (f t + g t) t)
    (hy : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hg : Tendsto g atTop (𝓝 0))
    (hsign : (∀ t ≥ 0, 0 ≤ f t) ∨ (∀ t ≥ 0, f t ≤ 0))
    {ε T₀ : ℝ} (hε : 0 < ε) (hT₀ : 0 ≤ T₀) :
    ¬ ∀ t ≥ T₀, ε ≤ |f t| := by
  intro habs
  rcases hsign with hpos | hneg
  · refine not_eventually_le_of_hasDerivAt_add_of_tendsto_zero hderiv hy hg hε hT₀ fun t ht ↦ ?_
    have h1 := habs t ht
    rwa [abs_of_nonneg (hpos t (hT₀.trans ht))] at h1
  · refine not_eventually_le_neg_of_hasDerivAt_add_of_tendsto_zero hderiv hy hg hε hT₀ fun t ht ↦ ?_
    have h1 := habs t ht
    rw [abs_of_nonpos (hneg t (hT₀.trans ht))] at h1
    linarith

/-- If $y'(t) = f(t) + g(t)$ and $0 < y(t) < 1$ for all $t \ge 0$ with
$\lim_{t \to \infty} g(t) = 0$ and $\lim_{t \to \infty} f(t) = L$, then $L = 0$,
$\lim_{t \to \infty} f(t) = 0$, and $\lim_{t \to \infty} (f(t) + g(t)) = 0$. -/
theorem tendsto_zero_of_hasDerivAt_add_of_tendsto_zero_of_tendsto {y f g : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt y (f t + g t) t)
    (hy : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hg : Tendsto g atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 L)) :
    L = 0 ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto (fun t ↦ f t + g t) atTop (𝓝 0) := by
  have hL : L = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ t in atTop, f t < L / 2 := (tendsto_order.mp hf).2 (L / 2) (by linarith)
      rw [eventually_atTop] at hev
      obtain ⟨T₁, hT₁⟩ := hev
      refine not_eventually_le_neg_of_hasDerivAt_add_of_tendsto_zero hderiv hy hg
        (ε := -(L / 2)) (T₀ := max T₁ 0) (by linarith) (le_max_right T₁ 0) fun t ht ↦ ?_
      have := hT₁ t ((le_max_left T₁ 0).trans ht); linarith
    · have hev : ∀ᶠ t in atTop, L / 2 < f t := (tendsto_order.mp hf).1 (L / 2) (by linarith)
      rw [eventually_atTop] at hev
      obtain ⟨T₁, hT₁⟩ := hev
      refine not_eventually_le_of_hasDerivAt_add_of_tendsto_zero hderiv hy hg
        (ε := L / 2) (T₀ := max T₁ 0) (by linarith) (le_max_right T₁ 0) fun t ht ↦ ?_
      exact (hT₁ t ((le_max_left T₁ 0).trans ht)).le
  subst hL
  exact ⟨rfl, hf, by simpa only [add_zero] using hf.add hg⟩

/-- If $y'(t) = g(t) - f(t)$ and $0 < y(t) < 1$ for all $t \ge 0$ with
$\lim_{t \to \infty} g(t) = 0$ and $\lim_{t \to \infty} f(t) = L$, then
$\lim_{t \to \infty} f(t) = 0$ and $\lim_{t \to \infty} (g(t) - f(t)) = 0$. -/
theorem tendsto_zero_of_hasDerivAt_sub_of_tendsto_zero_of_tendsto {y f g : ℝ → ℝ} {L : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt y (g t - f t) t)
    (hy : ∀ t ≥ 0, 0 < y t ∧ y t < 1)
    (hg : Tendsto g atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto (fun t ↦ g t - f t) atTop (𝓝 0) := by
  have hderiv' : ∀ t ≥ 0, HasDerivAt y (-f t + g t) t := fun t ht ↦ by
    simpa only [sub_eq_neg_add] using hderiv t ht
  have h := tendsto_zero_of_hasDerivAt_add_of_tendsto_zero_of_tendsto hderiv' hy hg hf.neg
  refine ⟨by simpa only [neg_neg, neg_zero] using h.2.1.neg, ?_⟩
  simpa only [sub_eq_neg_add] using h.2.2

/-- Smooth counterexample showing that $y'(t) = f(t) + g(t)$ and $0 < y(t) < 1$ for all $t \ge 0$
with $\lim_{t \to \infty} g(t) = 0$ and $f(t) \ge 0$ imply neither $\lim_{t \to \infty} f(t) = 0$
nor $\lim_{t \to \infty} y'(t) = 0$ without an additional convergence or uniform-continuity
assumption on $f$. -/
theorem exists_lemma_limit_combi_counterexample :
    ∃ y f g : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt y (f t + g t) t) ∧
      (∀ t ≥ 0, 0 < y t ∧ y t < 1) ∧
      Tendsto g atTop (𝓝 0) ∧
      (∀ t ≥ 0, 0 ≤ f t) ∧
      ¬ Tendsto f atTop (𝓝 0) ∧
      ¬ Tendsto (deriv y) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ f t + g t) atTop (𝓝 0) := by
  let c : ℝ := 2 * Real.pi
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ge : 4 ≤ c := by have := Real.two_le_pi; dsimp [c]; linarith
  let r : ℝ → ℝ := fun t ↦ 1 - (t + 2)⁻¹
  let A : ℝ → ℝ := fun t ↦ 1 - r t * Real.cos t
  let B : ℝ → ℝ := fun t ↦ r t * Real.sin t
  let D : ℝ → ℝ := fun t ↦ A t ^ 2 + B t ^ 2
  let y : ℝ → ℝ := fun t ↦ 1 / 2 + (c * (t + 2))⁻¹ * Real.arctan (B t / A t)
  let f : ℝ → ℝ := fun t ↦ (1 - r t ^ 2) / (2 * c * (t + 2) * D t)
  let g : ℝ → ℝ := fun t ↦
    -(2 * c * (t + 2))⁻¹ + Real.sin t / (c * (t + 2) ^ 3 * D t) -
      (c * (t + 2) ^ 2)⁻¹ * Real.arctan (B t / A t)
  have ht2_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < t + 2 := fun ht ↦ by linarith
  have hr_ge : ∀ {t : ℝ}, 0 ≤ t → 1 / 2 ≤ r t := fun {t} ht ↦ by
    dsimp [r]; linarith [inv_anti₀ zero_lt_two (by linarith : (2 : ℝ) ≤ t + 2)]
  have hr_lt : ∀ {t : ℝ}, 0 ≤ t → r t < 1 := fun {t} ht ↦ by
    dsimp [r]; linarith [inv_pos.mpr (ht2_pos ht)]
  have h1mr : ∀ {t : ℝ}, 0 ≤ t → 1 - r t = (t + 2)⁻¹ := fun _ ↦ by dsimp [r]; ring
  have hA_ge : ∀ {t : ℝ}, 0 ≤ t → (t + 2)⁻¹ ≤ A t := fun {t} ht ↦ by
    have hr0 : 0 ≤ r t := by linarith [hr_ge ht]
    have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one t) hr0
    dsimp [A]; linarith [h1mr ht]
  have hA_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < A t := fun ht ↦
    (inv_pos.mpr (ht2_pos ht)).trans_le (hA_ge ht)
  have hD_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < D t := fun ht ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (hA_pos ht)) (sq_nonneg _)
  have hderiv : ∀ t ≥ 0, HasDerivAt y (f t + g t) t := by
    intro t ht
    have ht2 : t + 2 ≠ 0 := (ht2_pos ht).ne'
    have hA_ne : A t ≠ 0 := (hA_pos ht).ne'
    have hD_ne : D t ≠ 0 := (hD_pos ht).ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hdr : HasDerivAt r (((t + 2) ^ 2)⁻¹) t := by
      have hd1 : HasDerivAt (fun s ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
      have hd2 : HasDerivAt (fun s ↦ (s + 2)⁻¹) (-1 / (t + 2) ^ 2) t := hd1.inv ht2
      exact ((hasDerivAt_const t (1 : ℝ)).sub hd2).congr_deriv (by ring)
    have hdB : HasDerivAt B (((t + 2) ^ 2)⁻¹ * Real.sin t + r t * Real.cos t) t :=
      hdr.mul (Real.hasDerivAt_sin t)
    have hdA : HasDerivAt A (-(((t + 2) ^ 2)⁻¹ * Real.cos t - r t * Real.sin t)) t := by
      have hd_rcos : HasDerivAt (fun s ↦ r s * Real.cos s)
          (((t + 2) ^ 2)⁻¹ * Real.cos t + r t * (-Real.sin t)) t :=
        hdr.mul (Real.hasDerivAt_cos t)
      exact ((hasDerivAt_const t (1 : ℝ)).sub hd_rcos).congr_deriv (by ring)
    have hd_arctan : HasDerivAt (fun s ↦ Real.arctan (B s / A s))
        (1 / (1 + (B t / A t) ^ 2) *
          (((((t + 2) ^ 2)⁻¹ * Real.sin t + r t * Real.cos t) * A t -
            B t * (-(((t + 2) ^ 2)⁻¹ * Real.cos t - r t * Real.sin t))) / A t ^ 2)) t :=
      (hdB.div hdA hA_ne).arctan
    have hd_invc : HasDerivAt (fun s ↦ (c * (s + 2))⁻¹) (-c / (c * (t + 2)) ^ 2) t := by
      have hdc : HasDerivAt (fun s ↦ c * (s + 2)) c t := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id t).add_const 2).const_mul c
      exact hdc.inv (by positivity)
    have hd_y : HasDerivAt y
        (0 + (-c / (c * (t + 2)) ^ 2 * Real.arctan (B t / A t) +
          (c * (t + 2))⁻¹ * (1 / (1 + (B t / A t) ^ 2) *
            (((((t + 2) ^ 2)⁻¹ * Real.sin t + r t * Real.cos t) * A t -
              B t * (-(((t + 2) ^ 2)⁻¹ * Real.cos t - r t * Real.sin t))) / A t ^ 2)))) t :=
      (hasDerivAt_const t (1 / 2 : ℝ)).add (hd_invc.mul hd_arctan)
    refine hd_y.congr_deriv ?_
    have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hD_eq : (1 + (B t / A t) ^ 2) * A t ^ 2 = D t := by dsimp [D]; field_simp
    have hnum_eq :
        (((t + 2) ^ 2)⁻¹ * Real.sin t + r t * Real.cos t) * A t -
          B t * (-(((t + 2) ^ 2)⁻¹ * Real.cos t - r t * Real.sin t)) =
        ((t + 2) ^ 2)⁻¹ * Real.sin t + (1 - r t ^ 2) / 2 - D t / 2 := by
      dsimp [A, B, D]
      linear_combination -(r t ^ 2 / 2) * hsc
    rw [zero_add, div_mul_div_comm, one_mul, hD_eq, hnum_eq]
    dsimp [f, g]
    field_simp
    ring
  have hy : ∀ t ≥ 0, 0 < y t ∧ y t < 1 := by
    intro t ht
    have ht2 := ht2_pos ht
    have hatan_lt : |Real.arctan (B t / A t)| < c / 2 := by
      rw [abs_lt]
      have h1 := Real.neg_pi_div_two_lt_arctan (B t / A t)
      have h2 := Real.arctan_lt_pi_div_two (B t / A t)
      dsimp [c]; constructor <;> linarith
    have hbound : |(c * (t + 2))⁻¹ * Real.arctan (B t / A t)| < 1 / 4 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : (c * (t + 2))⁻¹ * |Real.arctan (B t / A t)| < (c * (t + 2))⁻¹ * (c / 2) :=
        mul_lt_mul_of_pos_left hatan_lt (by positivity)
      have h2 : (c * (t + 2))⁻¹ * (c / 2) ≤ 1 / 4 := by
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have heq : (c * (t + 2))⁻¹ * (c / 2) = (2 * (t + 2))⁻¹ := by field_simp
        rw [heq, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      exact h1.trans_le h2
    rw [abs_lt] at hbound; dsimp [y]; constructor <;> linarith
  have hg : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ 3 * (t + 2)⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have ht2 := ht2_pos ht; have hr0 := hr_ge ht
      have hA0 := hA_pos ht; have hD0 := hD_pos ht
      have hatan : |Real.arctan (B t / A t)| ≤ c := by
        rw [abs_le]; have h1 := Real.neg_pi_div_two_lt_arctan (B t / A t)
        have h2 := Real.arctan_lt_pi_div_two (B t / A t); dsimp [c]; constructor <;> linarith
      have hamgm : 2 * A t * |B t| ≤ D t := by
        have hsq : 0 ≤ (A t - |B t|) ^ 2 := sq_nonneg _
        have habs : |B t| ^ 2 = B t ^ 2 := sq_abs (B t)
        dsimp [D]; linarith
      have hsin_le : |Real.sin t| ≤ (t + 2) * D t := by
        have hB_abs : |B t| = r t * |Real.sin t| := by
          dsimp [B]; rw [abs_mul, abs_of_pos (by linarith)]
        have h1 : (t + 2)⁻¹ * |Real.sin t| ≤ 2 * A t * |B t| := by
          rw [hB_abs]
          have h2 : (t + 2)⁻¹ * (1 / 2) ≤ A t * r t :=
            mul_le_mul (hA_ge ht) hr0 (by norm_num) hA0.le
          nlinarith [abs_nonneg (Real.sin t)]
        exact (inv_mul_le_iff₀ ht2).mp (h1.trans hamgm)
      have hterm1 : |-(2 * c * (t + 2))⁻¹| ≤ (t + 2)⁻¹ := by
        rw [abs_neg, abs_of_pos (by positivity)]; exact inv_anti₀ ht2 (by nlinarith)
      have hterm2 : |Real.sin t / (c * (t + 2) ^ 3 * D t)| ≤ (t + 2)⁻¹ := by
        have hdenom_pos : 0 < c * (t + 2) ^ 3 * D t := by positivity
        rw [abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
        have heq : (t + 2)⁻¹ * (c * (t + 2) ^ 3 * D t) = c * (t + 2) ^ 2 * D t := by field_simp
        have h5 : t + 2 ≤ c * (t + 2) ^ 2 := by nlinarith
        exact hsin_le.trans (by rw [heq]; exact mul_le_mul_of_nonneg_right h5 hD0.le)
      have hterm3 : |(c * (t + 2) ^ 2)⁻¹ * Real.arctan (B t / A t)| ≤ (t + 2)⁻¹ := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have heq : (c * (t + 2) ^ 2)⁻¹ * c = ((t + 2) ^ 2)⁻¹ := by field_simp
        have hinv : (c * (t + 2) ^ 2)⁻¹ * c ≤ (t + 2)⁻¹ := by
          rw [heq]; exact inv_anti₀ ht2 (by nlinarith)
        exact (mul_le_mul_of_nonneg_left hatan (by positivity)).trans hinv
      rw [Real.norm_eq_abs]; dsimp [g]
      have htri1 := abs_sub (-(2 * c * (t + 2))⁻¹ + Real.sin t / (c * (t + 2) ^ 3 * D t))
        ((c * (t + 2) ^ 2)⁻¹ * Real.arctan (B t / A t))
      have htri2 := abs_add_le (-(2 * c * (t + 2))⁻¹) (Real.sin t / (c * (t + 2) ^ 3 * D t))
      linarith
    · have hinv : Tendsto (fun t : ℝ ↦ (t + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id)
      simpa only [mul_zero] using hinv.const_mul (3 : ℝ)
  have hf_nonneg : ∀ t ≥ 0, 0 ≤ f t := by
    intro t ht
    have ht2 := ht2_pos ht; have hr0 := hr_ge ht; have hr1 := hr_lt ht; have hD0 := hD_pos ht
    have h1mr2 : 0 ≤ 1 - r t ^ 2 := by nlinarith
    dsimp [f]; positivity
  have hf0 : ¬ Tendsto f atTop (𝓝 0) := by
    intro hf0
    have hseq : Tendsto (fun n : ℕ ↦ c * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop
    have hfn := hf0.comp hseq
    have hge : ∀ n : ℕ, (2 * c)⁻¹ ≤ f (c * (n : ℝ)) := fun n ↦ by
      let tn : ℝ := c * (n : ℝ)
      have htn : 0 ≤ tn := by positivity
      have hcos : Real.cos tn = 1 := by
        dsimp [tn, c]; simpa [mul_comm] using Real.cos_add_nat_mul_two_pi 0 n
      have hsin : Real.sin tn = 0 := by
        dsimp [tn, c]; simpa [mul_comm] using Real.sin_add_nat_mul_two_pi 0 n
      have hA_tn : A tn = (tn + 2)⁻¹ := by dsimp [A]; rw [hcos, mul_one, h1mr htn]
      have hB_tn : B tn = 0 := by dsimp [B]; rw [hsin, mul_zero]
      have hD_tn : D tn = ((tn + 2)⁻¹) ^ 2 := by dsimp [D]; rw [hA_tn, hB_tn]; ring
      have hf_tn : f tn = (1 + r tn) / (2 * c) := by
        have h1 : 1 - r tn ^ 2 = (1 - r tn) * (1 + r tn) := by ring
        dsimp [f]; rw [h1, h1mr htn, hD_tn]
        have htn2 : tn + 2 ≠ 0 := (ht2_pos htn).ne'; have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp
      change (2 * c)⁻¹ ≤ f tn
      rw [hf_tn, inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [hr_ge htn]
    have hle : (2 * c)⁻¹ ≤ 0 := ge_of_tendsto' hfn hge
    have hpos : 0 < (2 * c)⁻¹ := by positivity
    linarith
  have hfg0 : ¬ Tendsto (fun t ↦ f t + g t) atTop (𝓝 0) := fun hfg ↦
    hf0 (by simpa only [add_sub_cancel_right, sub_zero] using hfg.sub hg)
  have hdy0 : ¬ Tendsto (deriv y) atTop (𝓝 0) := fun hdy ↦ hfg0 <| hdy.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hderiv t ht).deriv
  exact ⟨y, f, g, hderiv, hy, hg, hf_nonneg, hf0, hdy0, hfg0⟩

/-- Any antitone function on $[0, \infty)$ bounded below by $0$ converges to a non-negative limit
as $t \to \infty$. -/
theorem exists_tendsto_of_antitoneOn_Ici {φ : ℝ → ℝ}
    (hanti : AntitoneOn φ (Set.Ici 0)) (hbdd : ∀ t ≥ 0, 0 ≤ φ t) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto φ atTop (𝓝 L) := by
  let ψ : Set.Ici (0 : ℝ) → ℝ := fun x ↦ φ x.1
  have hψ_anti : Antitone ψ := fun a b hab ↦ hanti a.2 b.2 hab
  have hψ_bdd : BddBelow (Set.range ψ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hbdd x.1 x.2⟩
  have hψ_tendsto : Tendsto ψ atTop (𝓝 (⨅ x, ψ x)) := tendsto_atTop_ciInf hψ_anti hψ_bdd
  have hL_nonneg : 0 ≤ ⨅ x, ψ x := le_ciInf fun x ↦ hbdd x.1 x.2
  let toIci : ℝ → Set.Ici (0 : ℝ) := fun t ↦ ⟨max t 0, le_max_right t 0⟩
  have htoIci : Tendsto toIci atTop atTop :=
    tendsto_atTop.mpr fun ⟨b, _⟩ ↦
      (eventually_ge_atTop b).mono fun t ht ↦ Subtype.mk_le_mk.mpr (ht.trans (le_max_left t 0))
  refine ⟨⨅ x, ψ x, hL_nonneg, (hψ_tendsto.comp htoIci).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change φ (max t 0) = φ t; rw [max_eq_left ht]

end Papers.arxiv_2511_02437
