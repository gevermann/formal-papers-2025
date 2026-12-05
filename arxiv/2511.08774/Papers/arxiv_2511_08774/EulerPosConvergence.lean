module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.TubeCover

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete Gronwall Inequalities and Euler Particle-Position Convergence

Formalization in Lean with standard axioms of finite-horizon discrete Gronwall bounds, first-order
Lipschitz Taylor bounds, and Part 1 of Lemma `lemma_euler_cv` (uniform Euler trajectory
convergence `‖x_k(s_i) - x_k^i‖ ≤ C_Φ Δs` on `[⌊t/Δs⌋, ⌊T/Δs⌋]`).

## Main declarations

* `Papers.arxiv_2511_08774.discrete_gronwall_step`: single induction step for quadratic-error
  discrete Gronwall bounds.
* `Papers.arxiv_2511_08774.discrete_gronwall_zero`: finite-horizon discrete Gronwall bound with
  vanishing initial error.
* `Papers.arxiv_2511_08774.discrete_gronwall_linear`: finite-horizon discrete Gronwall bound with
  non-negative initial bound `B₀`.
* `Papers.arxiv_2511_08774.taylor1_norm_le_of_lip`: forward/backward first-order Taylor bounds
  for `C¹` maps with Lipschitz derivative.
* `Papers.arxiv_2511_08774.lemma_euler_cv_pos`: Part 1 of Lemma `lemma_euler_cv` (`C¹` velocity
  field particle-position error bound).

## Source correspondence

Formalizes estimate `(eq_bound_x(s)-x^j)` of Lemma `lemma_euler_cv` (Section 3.3) of
R. Bailo, J. Binard, P. Degond, P. Noble, *A Particle method for stationary transport equations*
(`arXiv:2511.08774v1`).

## Formalization Notes

See `Papers/arxiv_2511_08774/DiscreteScheme.lean` for the backward-step erratum in
`(eq_syst_part_discret)`. `lemma_euler_cv_pos` is stated and proved for the explicit two-sided
trajectory `eulerPos`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval

namespace Papers.arxiv_2511_08774

open TauCeti

section EulerPosConvergence

variable {d : ℕ}

/-- Single induction step for the finite-horizon quadratic-inhomogeneous discrete Gronwall bound. -/
lemma discrete_gronwall_step {α β Δs : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hΔ : 0 ≤ Δs)
    (n : ℕ) :
    (1 + α * Δs) * ((n : ℝ) * β * Δs ^ 2 * Real.exp (α * (n : ℝ) * Δs)) + β * Δs ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * β * Δs ^ 2 * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) := by
  have hexp1 : 1 + α * Δs ≤ Real.exp (α * Δs) := by linarith [Real.add_one_le_exp (α * Δs)]
  have h1 : 0 ≤ (n : ℝ) * β * Δs ^ 2 * Real.exp (α * (n : ℝ) * Δs) := by positivity
  have hexp2 : (1 : ℝ) ≤ Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) :=
    Real.one_le_exp (by positivity)
  have ht1 : (1 + α * Δs) * ((n : ℝ) * β * Δs ^ 2 * Real.exp (α * (n : ℝ) * Δs)) ≤
      (n : ℝ) * β * Δs ^ 2 * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) := by
    calc (1 + α * Δs) * ((n : ℝ) * β * Δs ^ 2 * Real.exp (α * (n : ℝ) * Δs))
        ≤ Real.exp (α * Δs) * ((n : ℝ) * β * Δs ^ 2 * Real.exp (α * (n : ℝ) * Δs)) :=
          mul_le_mul_of_nonneg_right hexp1 h1
      _ = (n : ℝ) * β * Δs ^ 2 * (Real.exp (α * (n : ℝ) * Δs) * Real.exp (α * Δs)) := by ring
      _ = (n : ℝ) * β * Δs ^ 2 * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) := by
          rw [← Real.exp_add]; congr 2; push_cast; ring
  have ht2 : β * Δs ^ 2 ≤ β * Δs ^ 2 * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) := by
    calc β * Δs ^ 2 = (β * Δs ^ 2) * 1 := (mul_one _).symm
      _ ≤ (β * Δs ^ 2) * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
  calc (1 + α * Δs) * ((n : ℝ) * β * Δs ^ 2 * Real.exp (α * (n : ℝ) * Δs)) + β * Δs ^ 2
      ≤ (n : ℝ) * β * Δs ^ 2 * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) +
          β * Δs ^ 2 * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) := add_le_add ht1 ht2
    _ = ((n + 1 : ℕ) : ℝ) * β * Δs ^ 2 * Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δs) := by
        push_cast; ring

/-- Finite-horizon discrete Gronwall inequality for sequences with `e 0 ≤ 0` and quadratic
inhomogeneous step `e (n + 1) ≤ (1 + α * Δs) * e n + β * Δs ^ 2`, avoiding division by `α`. -/
theorem discrete_gronwall_zero {e : ℕ → ℝ} {N : ℕ} {α β Δs : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hΔ : 0 ≤ Δs) (he0 : e 0 ≤ 0)
    (hstep : ∀ n < N, e (n + 1) ≤ (1 + α * Δs) * e n + β * Δs ^ 2) :
    ∀ n ≤ N, e n ≤ (n : ℝ) * β * Δs ^ 2 * Real.exp (α * (n : ℝ) * Δs) := by
  intro n hn
  induction n with
  | zero => simpa using he0
  | succ m ih =>
    have hmN : m < N := hn
    calc e (m + 1) ≤ (1 + α * Δs) * e m + β * Δs ^ 2 := hstep m hmN
      _ ≤ (1 + α * Δs) * ((m : ℝ) * β * Δs ^ 2 * Real.exp (α * (m : ℝ) * Δs)) + β * Δs ^ 2 := by
          gcongr; exact ih hmN.le
      _ ≤ ((m + 1 : ℕ) : ℝ) * β * Δs ^ 2 * Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) :=
          discrete_gronwall_step hα hβ hΔ m

/-- Finite-horizon discrete Gronwall inequality for sequences with `b 0 ≤ B₀` and step
`b (n + 1) ≤ (1 + α * Δs) * b n + γ * Δs`, avoiding division by `α`. -/
theorem discrete_gronwall_linear {b : ℕ → ℝ} {N : ℕ} {α γ Δs B₀ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hΔ : 0 ≤ Δs) (hB₀ : 0 ≤ B₀) (hb0 : b 0 ≤ B₀)
    (hstep : ∀ n < N, b (n + 1) ≤ (1 + α * Δs) * b n + γ * Δs) :
    ∀ n ≤ N, b n ≤ (B₀ + (n : ℝ) * γ * Δs) * Real.exp (α * (n : ℝ) * Δs) := by
  intro n hn
  induction n with
  | zero => simpa using hb0
  | succ m ih =>
    have hmN : m < N := hn
    have hexp1 : 1 + α * Δs ≤ Real.exp (α * Δs) := by linarith [Real.add_one_le_exp (α * Δs)]
    have hexp2 : (1 : ℝ) ≤ Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) :=
      Real.one_le_exp (by positivity)
    have h1 : 0 ≤ (B₀ + (m : ℝ) * γ * Δs) * Real.exp (α * (m : ℝ) * Δs) := by positivity
    calc b (m + 1) ≤ (1 + α * Δs) * b m + γ * Δs := hstep m hmN
      _ ≤ (1 + α * Δs) * ((B₀ + (m : ℝ) * γ * Δs) * Real.exp (α * (m : ℝ) * Δs)) + γ * Δs := by
          gcongr; exact ih hmN.le
      _ ≤ Real.exp (α * Δs) * ((B₀ + (m : ℝ) * γ * Δs) * Real.exp (α * (m : ℝ) * Δs)) +
            γ * Δs * Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hexp1 h1) ?_
          calc γ * Δs = (γ * Δs) * 1 := (mul_one _).symm
            _ ≤ (γ * Δs) * Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) :=
                mul_le_mul_of_nonneg_left hexp2 (by positivity)
      _ = (B₀ + ((m + 1 : ℕ) : ℝ) * γ * Δs) * Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) := by
          have hexp_mul : Real.exp (α * Δs) * Real.exp (α * (m : ℝ) * Δs) =
              Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc Real.exp (α * Δs) * ((B₀ + (m : ℝ) * γ * Δs) * Real.exp (α * (m : ℝ) * Δs)) +
                γ * Δs * Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs)
              = (B₀ + (m : ℝ) * γ * Δs) * (Real.exp (α * Δs) * Real.exp (α * (m : ℝ) * Δs)) +
                  γ * Δs * Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) := by ring
            _ = (B₀ + ((m + 1 : ℕ) : ℝ) * γ * Δs) * Real.exp (α * ((m + 1 : ℕ) : ℝ) * Δs) := by
                rw [hexp_mul]; push_cast; ring

/-- Forward and backward first-order Taylor bounds on `[a, b]` for maps `f : ℝ → E` whose
derivative `df` satisfies one-sided Lipschitz bounds from `a` and `b`. -/
lemma taylor1_norm_le_of_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f df : ℝ → E} {a b M_lip : ℝ} (hab : a ≤ b) (hM : 0 ≤ M_lip)
    (hf : ∀ τ ∈ Icc a b, HasDerivAt f (df τ) τ)
    (hlip_fwd : ∀ τ ∈ Icc a b, ‖df τ - df a‖ ≤ M_lip * (τ - a))
    (hlip_bwd : ∀ τ ∈ Icc a b, ‖df τ - df b‖ ≤ M_lip * (b - τ)) :
    ‖f b - (f a + (b - a) • df a)‖ ≤ M_lip * (b - a) ^ 2 ∧
    ‖f a - (f b - (b - a) • df b)‖ ≤ M_lip * (b - a) ^ 2 := by
  constructor
  · let g : ℝ → E := fun τ ↦ f τ - (f a + (τ - a) • df a)
    have hg_deriv : ∀ τ ∈ Icc a b, HasDerivAt g (df τ - df a) τ := fun τ hτ ↦ by
      convert (hf τ hτ).sub ((hasDerivAt_const τ (f a)).add
        (((hasDerivAt_id' τ).sub_const a).smul_const (df a))) using 1
      simp
    have hg : ∀ τ ∈ Icc a b, DifferentiableAt ℝ g τ := fun τ hτ ↦
      (hg_deriv τ hτ).differentiableAt
    have hg_bd : ∀ τ ∈ Icc a b, ‖deriv g τ‖ ≤ M_lip * (b - a) := fun τ hτ ↦ by
      rw [(hg_deriv τ hτ).deriv]
      exact (hlip_fwd τ hτ).trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hM)
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hg hg_bd
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa [g, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), sq, mul_assoc] using hmvt
  · let h : ℝ → E := fun τ ↦ f τ - (f b + (τ - b) • df b)
    have hh_deriv : ∀ τ ∈ Icc a b, HasDerivAt h (df τ - df b) τ := fun τ hτ ↦ by
      convert (hf τ hτ).sub ((hasDerivAt_const τ (f b)).add
        (((hasDerivAt_id' τ).sub_const b).smul_const (df b))) using 1
      simp
    have hh : ∀ τ ∈ Icc a b, DifferentiableAt ℝ h τ := fun τ hτ ↦
      (hh_deriv τ hτ).differentiableAt
    have hh_bd : ∀ τ ∈ Icc a b, ‖deriv h τ‖ ≤ M_lip * (b - a) := fun τ hτ ↦ by
      rw [(hh_deriv τ hτ).deriv]
      exact (hlip_bwd τ hτ).trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hM)
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hh hh_bd
      ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
    have heq : f a - (f b + (a - b) • df b) = f a - (f b - (b - a) • df b) := by
      rw [show a - b = -(b - a) by ring, neg_smul]
      abel
    simpa [h, heq, Real.norm_eq_abs, abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab), sq, mul_assoc] using hmvt

/-- **Part 1 of Lemma `lemma_euler_cv`** (`C¹` velocity field): for `a ∈ C¹(U) ∩ W^{1,∞}(Φ(Ω_ℓ))`
with `HasIncomingBound` and `-ℓ < t < 0 < T`, there exist `Δ₀ > 0` and `C_Φ > 0` such that for all
`0 < Δs ≤ Δ₀`, `ε : ℝ`, `k ∈ ℤ^{d-1}`, and `⌊t / Δs⌋ ≤ i ≤ ⌊T / Δs⌋`, the discrete Euler
trajectory `eulerPos hd a ε Δs k i` stays in `Φ(Ω_ℓ)` and satisfies
`‖partPos hd U a ε k (gridTime Δs i) - eulerPos hd a ε Δs k i‖ ≤ C_Φ * Δs`. -/
theorem lemma_euler_cv_pos {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {ℓ : ℝ} (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (ha_mem : MemLp a ⊤ (volume.restrict (charFlow hd U a '' omegaTube d ℓ)))
    (hda_mem : MemLp (fderiv ℝ a) ⊤ (volume.restrict (charFlow hd U a '' omegaTube d ℓ)))
    {t T : ℝ} (htℓ : -ℓ < t) (ht0 : t < 0) (h0T : 0 < T) :
    ∃ Δ₀ > 0, ∃ C_Φ > 0, ∀ {Δs : ℝ}, 0 < Δs → Δs ≤ Δ₀ →
      ∀ (ε : ℝ) (k : Fin (d - 1) → ℤ) (i : ℤ), ⌊t / Δs⌋ ≤ i → i ≤ ⌊T / Δs⌋ →
        eulerPos hd a ε Δs k i ∈ charFlow hd U a '' omegaTube d ℓ ∧
        ‖partPos hd U a ε k (gridTime Δs i) - eulerPos hd a ε Δs k i‖ ≤ C_Φ * Δs := by
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha hinc (isOpen_omegaTube ℓ) hΩ
  have hVU : V ⊆ U := by rintro _ ⟨p, hp, rfl⟩; exact charFlow_mem hU ha (hΩ hp)
  obtain ⟨Ma, hMa_nn, hMa⟩ :=
    norm_le_of_continuousOn_memLp_top hV_open (ha.continuousOn.mono hVU) ha_mem
  obtain ⟨Mda, hMda_nn, hMda⟩ := norm_le_of_continuousOn_memLp_top hV_open
    ((ha.continuousOn_fderiv_of_isOpen hU le_rfl).mono hVU) hda_mem
  let t' : ℝ := (-ℓ + t) / 2
  let T' : ℝ := T + 1
  have ht'ℓ : -ℓ < t' := by dsimp only [t']; linarith
  have ht't : t' < t := by dsimp only [t']; linarith
  have ht'0 : t' < 0 := ht't.trans ht0
  have h0T' : 0 < T' := by dsimp only [T']; linarith
  obtain ⟨r, hr_pos, hball_V⟩ :=
    exists_ball_subset_image_omegaTube hU ha hinc hΩ hda_mem ht'ℓ ht'0 h0T'
  let T_span : ℝ := max (-t + 1) T
  have hT_span_pos : 0 < T_span := lt_of_lt_of_le h0T (le_max_right _ _)
  let C_Φ : ℝ := max (T_span * (Mda * Ma) * Real.exp (Mda * T_span)) 1
  have hC_Φ_pos : 0 < C_Φ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let Δ₀ : ℝ := min 1 (min ((t - t') / 2) (min (r / (2 * (Ma + 1))) (r / (2 * C_Φ))))
  have hΔ₀_pos : 0 < Δ₀ := lt_min one_pos (lt_min (by linarith)
    (lt_min (div_pos hr_pos (by linarith)) (div_pos hr_pos (by positivity))))
  refine ⟨Δ₀, hΔ₀_pos, C_Φ, hC_Φ_pos, fun {Δs} hΔ hΔ₀ ε k i hi_low hi_high ↦ ?_⟩
  have hΔ_le1 : Δs ≤ 1 := hΔ₀.trans (min_le_left _ _)
  have hΔ_t' : t' < t - Δs := by
    have : Δs ≤ (t - t') / 2 := hΔ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hMaΔ_lt : Ma * Δs < r := by
    have h1 : Δs ≤ r / (2 * (Ma + 1)) :=
      hΔ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc Ma * Δs ≤ Ma * (r / (2 * (Ma + 1))) := mul_le_mul_of_nonneg_left h1 hMa_nn
      _ < (Ma + 1) * (r / (2 * (Ma + 1))) := mul_lt_mul_of_pos_right (by linarith)
          (div_pos hr_pos (by linarith))
      _ = r / 2 := by field_simp [show Ma + 1 ≠ 0 by linarith]
      _ < r := half_lt_self hr_pos
  have hCΦΔ_lt : C_Φ * Δs < r := by
    have h1 : Δs ≤ r / (2 * C_Φ) :=
      hΔ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc C_Φ * Δs ≤ C_Φ * (r / (2 * C_Φ)) := mul_le_mul_of_nonneg_left h1 hC_Φ_pos.le
      _ = r / 2 := by field_simp [hC_Φ_pos.ne']
      _ < r := half_lt_self hr_pos
  have hmem_V : ∀ {s : ℝ}, -ℓ < s → partPos hd U a ε k s ∈ V := fun {s} hs ↦
    ⟨(s, transverseNode d ε k), mem_omegaTube_iff.mpr hs, (partPos_def hd U a ε k s).symm⟩
  have hpart_d : ∀ {s : ℝ}, -ℓ < s →
      HasDerivAt (partPos hd U a ε k) (a (partPos hd U a ε k s)) s := fun {s} hs ↦
    ((hasDerivAt_charFlow hU ha (hΩ (mem_omegaTube_iff.mpr hs))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ partPos_def hd U a ε k τ)).congr_deriv
      (by rw [partPos_def])
  have hpart_ball_sub : ∀ s ∈ Icc t' T', ball (partPos hd U a ε k s) r ⊆ V := fun s hs ↦ by
    rw [partPos_def]; exact hball_V s hs (transverseNode d ε k)
  have ha_lip_ball : ∀ s ∈ Icc t' T', ∀ x ∈ ball (partPos hd U a ε k s) r,
      ∀ y ∈ ball (partPos hd U a ε k s) r, ‖a x - a y‖ ≤ Mda * ‖x - y‖ :=
    fun s hs x hx y hy ↦
      (convex_ball (partPos hd U a ε k s) r).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (ha.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hVU (hpart_ball_sub s hs hw))))
        (fun w hw ↦ hMda w (hpart_ball_sub s hs hw)) hy hx
  have hstep_taylor : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc t' T' → s₂ ∈ Icc t' T' →
      s₁ ≤ s₂ → s₂ - s₁ ≤ Δs →
      ‖partPos hd U a ε k s₂ - (partPos hd U a ε k s₁ +
          (s₂ - s₁) • a (partPos hd U a ε k s₁))‖ ≤ Mda * Ma * (s₂ - s₁) ^ 2 ∧
      ‖partPos hd U a ε k s₁ - (partPos hd U a ε k s₂ -
          (s₂ - s₁) • a (partPos hd U a ε k s₂))‖ ≤ Mda * Ma * (s₂ - s₁) ^ 2 := by
    intro s₁ s₂ hs₁ hs₂ hs₁₂ _
    have hIcc_sub : Icc s₁ s₂ ⊆ Icc t' T' := fun τ hτ ↦ ⟨hs₁.1.trans hτ.1, hτ.2.trans hs₂.2⟩
    have hbd_I : ∀ τ ∈ Icc s₁ s₂, ‖deriv (partPos hd U a ε k) τ‖ ≤ Ma := fun τ hτ ↦ by
      rw [(hpart_d (ht'ℓ.trans_le (hIcc_sub hτ).1)).deriv]
      exact hMa _ (hmem_V (ht'ℓ.trans_le (hIcc_sub hτ).1))
    have hdiff_I : ∀ τ ∈ Icc s₁ s₂, DifferentiableAt ℝ (partPos hd U a ε k) τ := fun τ hτ ↦
      (hpart_d (ht'ℓ.trans_le (hIcc_sub hτ).1)).differentiableAt
    have hlip1 : ∀ τ ∈ Icc s₁ s₂,
        ‖a (partPos hd U a ε k τ) - a (partPos hd U a ε k s₁)‖ ≤ Mda * Ma * (τ - s₁) := by
      intro τ hτ
      have hdist : ‖partPos hd U a ε k τ - partPos hd U a ε k s₁‖ ≤ Ma * (τ - s₁) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] using
          (convex_Icc s₁ s₂).norm_image_sub_le_of_norm_deriv_le hdiff_I hbd_I ⟨le_rfl, hs₁₂⟩ hτ
      have hτ_ball : partPos hd U a ε k τ ∈ ball (partPos hd U a ε k s₁) r := by
        rw [mem_ball, dist_eq_norm]
        exact hdist.trans_lt ((mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hMa_nn).trans_lt
          hMaΔ_lt)
      calc ‖a (partPos hd U a ε k τ) - a (partPos hd U a ε k s₁)‖
          ≤ Mda * ‖partPos hd U a ε k τ - partPos hd U a ε k s₁‖ :=
            ha_lip_ball s₁ hs₁ _ hτ_ball _ (mem_ball_self hr_pos)
        _ ≤ Mda * (Ma * (τ - s₁)) := mul_le_mul_of_nonneg_left hdist hMda_nn
        _ = Mda * Ma * (τ - s₁) := by ring
    have hlip2 : ∀ τ ∈ Icc s₁ s₂,
        ‖a (partPos hd U a ε k τ) - a (partPos hd U a ε k s₂)‖ ≤ Mda * Ma * (s₂ - τ) := by
      intro τ hτ
      have hdist : ‖partPos hd U a ε k τ - partPos hd U a ε k s₂‖ ≤ Ma * (s₂ - τ) := by
        simpa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hτ.2)] using
          (convex_Icc s₁ s₂).norm_image_sub_le_of_norm_deriv_le hdiff_I hbd_I ⟨hs₁₂, le_rfl⟩ hτ
      have hτ_ball : partPos hd U a ε k τ ∈ ball (partPos hd U a ε k s₂) r := by
        rw [mem_ball, dist_eq_norm]
        exact hdist.trans_lt ((mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hMa_nn).trans_lt
          hMaΔ_lt)
      calc ‖a (partPos hd U a ε k τ) - a (partPos hd U a ε k s₂)‖
          ≤ Mda * ‖partPos hd U a ε k τ - partPos hd U a ε k s₂‖ :=
            ha_lip_ball s₂ hs₂ _ hτ_ball _ (mem_ball_self hr_pos)
        _ ≤ Mda * (Ma * (s₂ - τ)) := mul_le_mul_of_nonneg_left hdist hMda_nn
        _ = Mda * Ma * (s₂ - τ) := by ring
    exact taylor1_norm_le_of_lip (E := CoordinateSpace d) (f := partPos hd U a ε k)
      (df := fun τ ↦ a (partPos hd U a ε k τ)) hs₁₂ (mul_nonneg hMda_nn hMa_nn)
      (fun τ hτ ↦ hpart_d (ht'ℓ.trans_le (hIcc_sub hτ).1)) hlip1 hlip2
  let B : ℕ → ℝ := fun n ↦ (n : ℝ) * (Mda * Ma) * Δs ^ 2 * Real.exp (Mda * (n : ℝ) * Δs)
  have hB_le : ∀ {n : ℕ}, (n : ℝ) * Δs ≤ T_span → B n ≤ C_Φ * Δs := by
    intro n hn
    calc B n = ((n : ℝ) * Δs * (Mda * Ma) * Real.exp (Mda * ((n : ℝ) * Δs))) * Δs := by
          dsimp only [B]; ring
      _ ≤ (T_span * (Mda * Ma) * Real.exp (Mda * T_span)) * Δs := by gcongr
      _ ≤ C_Φ * Δs := mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ.le
  rcases le_total 0 i with hi0 | hi0
  · lift i to ℕ using hi0
    have hfwd : ∀ n : ℕ, (n : ℤ) ≤ ⌊T / Δs⌋ →
        ‖partPos hd U a ε k (gridTime Δs n) - eulerPos hd a ε Δs k n‖ ≤ B n := by
      intro n
      induction n with
      | zero => intro _; simp [B]
      | succ m ih =>
        intro hm1
        have hm : (m : ℤ) ≤ ⌊T / Δs⌋ := (Int.ofNat_le.mpr (Nat.le_succ m)).trans hm1
        have hih := ih hm
        have hm_span : (m : ℝ) * Δs ≤ T_span := by
          simpa only [gridTime_apply, Int.cast_natCast] using
            (gridTime_mem_Icc_of_le_floor hΔ (Int.natCast_nonneg m) hm).2.trans
              (le_max_right (-t + 1) T)
        have hball_m : eulerPos hd a ε Δs k m ∈ ball (partPos hd U a ε k (gridTime Δs m)) r := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]
          exact hih.trans_lt ((hB_le hm_span).trans_lt hCΦΔ_lt)
        have hsm_Icc : gridTime Δs m ∈ Icc t' T' := by
          have := gridTime_mem_Icc_of_le_floor hΔ (Int.natCast_nonneg m) hm
          exact ⟨ht'0.le.trans this.1, this.2.trans (by dsimp only [T']; linarith)⟩
        have hsm1_Icc : gridTime Δs (m + 1 : ℕ) ∈ Icc t' T' := by
          have := gridTime_mem_Icc_of_le_floor hΔ (Int.natCast_nonneg (m + 1)) hm1
          exact ⟨ht'0.le.trans this.1, this.2.trans (by dsimp only [T']; linarith)⟩
        have hsm_diff : gridTime Δs (m + 1 : ℕ) - gridTime Δs m = Δs := by
          push_cast; rw [gridTime_add_one Δs m]; ring
        have htay := (hstep_taylor _ _ hsm_Icc hsm1_Icc (by linarith) hsm_diff.le).1
        rw [hsm_diff] at htay
        have heul_step : eulerPos hd a ε Δs k (m + 1 : ℕ) =
            eulerPos hd a ε Δs k m + Δs • a (eulerPos hd a ε Δs k m) := by
          push_cast; exact eulerPos_add_one_of_nonneg hd a ε Δs k (Int.natCast_nonneg m)
        have hsplit : partPos hd U a ε k (gridTime Δs (m + 1 : ℕ)) -
              eulerPos hd a ε Δs k (m + 1 : ℕ) =
            ((partPos hd U a ε k (gridTime Δs m) - eulerPos hd a ε Δs k m) +
              Δs • (a (partPos hd U a ε k (gridTime Δs m)) - a (eulerPos hd a ε Δs k m))) +
            (partPos hd U a ε k (gridTime Δs (m + 1 : ℕ)) -
              (partPos hd U a ε k (gridTime Δs m) +
                Δs • a (partPos hd U a ε k (gridTime Δs m)))) := by
          rw [heul_step, smul_sub]; abel
        have ha_diff : ‖a (partPos hd U a ε k (gridTime Δs m)) -
            a (eulerPos hd a ε Δs k m)‖ ≤
            Mda * ‖partPos hd U a ε k (gridTime Δs m) - eulerPos hd a ε Δs k m‖ :=
          ha_lip_ball _ hsm_Icc _ (mem_ball_self hr_pos) _ hball_m
        calc ‖partPos hd U a ε k (gridTime Δs (m + 1 : ℕ)) - eulerPos hd a ε Δs k (m + 1 : ℕ)‖
            ≤ ‖(partPos hd U a ε k (gridTime Δs m) - eulerPos hd a ε Δs k m) +
                  Δs • (a (partPos hd U a ε k (gridTime Δs m)) - a (eulerPos hd a ε Δs k m))‖ +
                ‖partPos hd U a ε k (gridTime Δs (m + 1 : ℕ)) -
                  (partPos hd U a ε k (gridTime Δs m) +
                    Δs • a (partPos hd U a ε k (gridTime Δs m)))‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ ≤ (‖partPos hd U a ε k (gridTime Δs m) - eulerPos hd a ε Δs k m‖ +
                Δs * (Mda * ‖partPos hd U a ε k (gridTime Δs m) - eulerPos hd a ε Δs k m‖)) +
                Mda * Ma * Δs ^ 2 := by
              refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) htay
              rw [norm_smul, Real.norm_of_nonneg hΔ.le]
              exact mul_le_mul_of_nonneg_left ha_diff hΔ.le
          _ = (1 + Mda * Δs) * ‖partPos hd U a ε k (gridTime Δs m) - eulerPos hd a ε Δs k m‖ +
                Mda * Ma * Δs ^ 2 := by ring
          _ ≤ (1 + Mda * Δs) * B m + Mda * Ma * Δs ^ 2 := by gcongr
          _ ≤ B (m + 1) := discrete_gronwall_step hMda_nn (mul_nonneg hMda_nn hMa_nn) hΔ.le m
    have hi_span : (i : ℝ) * Δs ≤ T_span := by
      simpa only [gridTime_apply, Int.cast_natCast] using
        (gridTime_mem_Icc_of_le_floor hΔ (Int.natCast_nonneg i) hi_high).2.trans
          (le_max_right (-t + 1) T)
    have hi_Icc : gridTime Δs i ∈ Icc t' T' := by
      have := gridTime_mem_Icc_of_le_floor hΔ (Int.natCast_nonneg i) hi_high
      exact ⟨ht'0.le.trans this.1, this.2.trans (by dsimp only [T']; linarith)⟩
    have hnorm : ‖partPos hd U a ε k (gridTime Δs i) - eulerPos hd a ε Δs k i‖ ≤ C_Φ * Δs :=
      (hfwd i hi_high).trans (hB_le hi_span)
    refine ⟨hpart_ball_sub _ hi_Icc ?_, hnorm⟩
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    exact hnorm.trans_lt hCΦΔ_lt
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hn
    have hbwd : ∀ m : ℕ, ⌊t / Δs⌋ ≤ -(m : ℤ) →
        ‖partPos hd U a ε k (gridTime Δs (-(m : ℤ))) - eulerPos hd a ε Δs k (-(m : ℤ))‖ ≤
          B m := by
      intro m
      induction m with
      | zero => intro _; simp [B]
      | succ p ih =>
        intro hp1
        have hp : ⌊t / Δs⌋ ≤ -(p : ℤ) := hp1.trans (by omega)
        have hih := ih hp
        have hp_span : (p : ℝ) * Δs ≤ T_span := by
          have hs_mem := gridTime_floor_mem_Icc hΔ hp (by omega)
          have h1 : -(gridTime Δs (-(p : ℤ))) ≤ -t + Δs := by linarith [hs_mem.1]
          have h2 : -(gridTime Δs (-(p : ℤ))) = (p : ℝ) * Δs := by
            rw [gridTime_apply]; push_cast; ring
          rw [← h2]
          exact h1.trans (by linarith [hΔ_le1, le_max_left (-t + 1) T])
        have hball_p : eulerPos hd a ε Δs k (-(p : ℤ)) ∈
            ball (partPos hd U a ε k (gridTime Δs (-(p : ℤ)))) r := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]
          exact hih.trans_lt ((hB_le hp_span).trans_lt hCΦΔ_lt)
        have hsp_Icc : gridTime Δs (-(p : ℤ)) ∈ Icc t' T' := by
          have := gridTime_floor_mem_Icc hΔ hp (by omega)
          exact ⟨by linarith [this.1, hΔ_t'], this.2.trans h0T'.le⟩
        have hsp1_Icc : gridTime Δs (-((p + 1 : ℕ) : ℤ)) ∈ Icc t' T' := by
          have := gridTime_floor_mem_Icc hΔ hp1 (by omega)
          exact ⟨by linarith [this.1, hΔ_t'], this.2.trans h0T'.le⟩
        have hsp_diff : gridTime Δs (-(p : ℤ)) - gridTime Δs (-((p + 1 : ℕ) : ℤ)) = Δs := by
          rw [gridTime_apply, gridTime_apply]; push_cast; ring
        have htay := (hstep_taylor _ _ hsp1_Icc hsp_Icc (by linarith) hsp_diff.le).2
        rw [hsp_diff] at htay
        have heul_step : eulerPos hd a ε Δs k (-((p + 1 : ℕ) : ℤ)) =
            eulerPos hd a ε Δs k (-(p : ℤ)) - Δs • a (eulerPos hd a ε Δs k (-(p : ℤ))) := by
          have heq_sub : (-((p + 1 : ℕ) : ℤ)) = -(p : ℤ) - 1 := by omega
          rw [heq_sub]
          exact eulerPos_sub_one_of_nonpos hd a ε Δs k (by omega)
        have hsplit : partPos hd U a ε k (gridTime Δs (-((p + 1 : ℕ) : ℤ))) -
              eulerPos hd a ε Δs k (-((p + 1 : ℕ) : ℤ)) =
            ((partPos hd U a ε k (gridTime Δs (-(p : ℤ))) - eulerPos hd a ε Δs k (-(p : ℤ))) -
              Δs • (a (partPos hd U a ε k (gridTime Δs (-(p : ℤ)))) -
                a (eulerPos hd a ε Δs k (-(p : ℤ))))) +
            (partPos hd U a ε k (gridTime Δs (-((p + 1 : ℕ) : ℤ))) -
              (partPos hd U a ε k (gridTime Δs (-(p : ℤ))) -
                Δs • a (partPos hd U a ε k (gridTime Δs (-(p : ℤ)))))) := by
          rw [heul_step, smul_sub]; abel
        have ha_diff : ‖a (partPos hd U a ε k (gridTime Δs (-(p : ℤ)))) -
            a (eulerPos hd a ε Δs k (-(p : ℤ)))‖ ≤
            Mda * ‖partPos hd U a ε k (gridTime Δs (-(p : ℤ))) -
              eulerPos hd a ε Δs k (-(p : ℤ))‖ :=
          ha_lip_ball _ hsp_Icc _ (mem_ball_self hr_pos) _ hball_p
        calc ‖partPos hd U a ε k (gridTime Δs (-((p + 1 : ℕ) : ℤ))) -
                eulerPos hd a ε Δs k (-((p + 1 : ℕ) : ℤ))‖
            ≤ ‖(partPos hd U a ε k (gridTime Δs (-(p : ℤ))) - eulerPos hd a ε Δs k (-(p : ℤ))) -
                  Δs • (a (partPos hd U a ε k (gridTime Δs (-(p : ℤ)))) -
                    a (eulerPos hd a ε Δs k (-(p : ℤ))))‖ +
                ‖partPos hd U a ε k (gridTime Δs (-((p + 1 : ℕ) : ℤ))) -
                  (partPos hd U a ε k (gridTime Δs (-(p : ℤ))) -
                    Δs • a (partPos hd U a ε k (gridTime Δs (-(p : ℤ)))))‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ ≤ (‖partPos hd U a ε k (gridTime Δs (-(p : ℤ))) - eulerPos hd a ε Δs k (-(p : ℤ))‖ +
                Δs * (Mda * ‖partPos hd U a ε k (gridTime Δs (-(p : ℤ))) -
                  eulerPos hd a ε Δs k (-(p : ℤ))‖)) + Mda * Ma * Δs ^ 2 := by
              refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) htay
              rw [norm_smul, Real.norm_of_nonneg hΔ.le]
              exact mul_le_mul_of_nonneg_left ha_diff hΔ.le
          _ = (1 + Mda * Δs) * ‖partPos hd U a ε k (gridTime Δs (-(p : ℤ))) -
                eulerPos hd a ε Δs k (-(p : ℤ))‖ + Mda * Ma * Δs ^ 2 := by ring
          _ ≤ (1 + Mda * Δs) * B p + Mda * Ma * Δs ^ 2 := by gcongr
          _ ≤ B (p + 1) := discrete_gronwall_step hMda_nn (mul_nonneg hMda_nn hMa_nn) hΔ.le p
    have hn_span : (n : ℝ) * Δs ≤ T_span := by
      have hs_mem := gridTime_floor_mem_Icc hΔ hi_low (by omega)
      have h1 : -(gridTime Δs (-(n : ℤ))) ≤ -t + Δs := by linarith [hs_mem.1]
      have h2 : -(gridTime Δs (-(n : ℤ))) = (n : ℝ) * Δs := by
        rw [gridTime_apply]; push_cast; ring
      rw [← h2]
      exact h1.trans (by linarith [hΔ_le1, le_max_left (-t + 1) T])
    have hn_Icc : gridTime Δs (-(n : ℤ)) ∈ Icc t' T' := by
      have := gridTime_floor_mem_Icc hΔ hi_low (by omega)
      exact ⟨by linarith [this.1, hΔ_t'], this.2.trans h0T'.le⟩
    have hnorm : ‖partPos hd U a ε k (gridTime Δs (-(n : ℤ))) -
        eulerPos hd a ε Δs k (-(n : ℤ))‖ ≤ C_Φ * Δs :=
      (hbwd n hi_low).trans (hB_le hn_span)
    refine ⟨hpart_ball_sub _ hn_Icc ?_, hnorm⟩
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    exact hnorm.trans_lt hCΦΔ_lt

end EulerPosConvergence

end Papers.arxiv_2511_08774
