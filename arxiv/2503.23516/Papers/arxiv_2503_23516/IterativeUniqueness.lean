module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.IterativeDifference

/-!
# Uniqueness for the Iterative Microemulsion Solver

This module formalizes the repaired uniqueness theorems for the homogeneous difference system
`SolvesIterativeDiff` and the Picard-type linear iterative solver `SolvesIterativeStep`, covering
both `0 ≤ g₀` (for every `Δt > 0`, including `g₀ = 0` from Remark 3) and `g₀ ≠ 0` up to and
including the boundary equality `Δt = 3 λ² / (2 |g₀|³ M)`, under standard Lean axioms.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- `iterative_diff_eq_zero_of_nonneg_g0`: triviality of `SolvesIterativeDiff` when `0 ≤ g₀` (for
  all `Δt > 0`).
- `iterative_diff_eq_zero_of_dt_le`: triviality of `SolvesIterativeDiff` when `g₀ ≠ 0` and
  `Δt ≤ 3 λ² / (2 |g₀|³ M)`, including the boundary equality `Δt = 3 λ² / (2 |g₀|³ M)`.
- `iterative_step_unique`: uniqueness of `(φ_next, μ_next, σ_next)` solving `SolvesIterativeStep`
  under either `0 ≤ g₀` or `Δt ≤ 3 λ² / (2 |g₀|³ M)`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516v1`):
- **Section 3.3 (Lemma 3.6 `\label{lem:iterativealgorithm}`, lines 935--1077; Remark 3, lines
  1079--1081)**: `iterative_diff_eq_zero_of_nonneg_g0`, `iterative_diff_eq_zero_of_dt_le`,
  `iterative_step_unique`. See `README.md` (`## Formalization Notes`) for details on the
  boundary-equality repair at `Δt = 3 λ² / (2 |g₀|³ M)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2503_23516

/-! ### Repaired uniqueness of differences and iterative steps -/

section IterativeUniqueness

variable {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]

omit [IsFiniteMeasure (mu.restrict (Omega : Set F))] in
private lemma sigma_eq_zero_of_mul_norm_sq_le {c : ℝ} (hc : 0 < c)
    {Sigma_h : Submodule ℝ (W1p mu Omega 2)} {σ : Sigma_h}
    (hle : c * ‖W1p.value (σ : W1p mu Omega 2)‖ ^ 2 ≤ 0) : σ = 0 := by
  have heq0 : c * ‖W1p.value (σ : W1p mu Omega 2)‖ ^ 2 = 0 :=
    le_antisymm hle (by positivity)
  rw [mul_eq_zero] at heq0
  have hval0 : W1p.value (σ : W1p mu Omega 2) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (heq0.resolve_left hc.ne'))
  exact Subtype.ext (W1p.ext_value (hval0.trans (by
    rw [ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero])))

private lemma eq_zero_of_sigma_eq_zero {g2 g0 lam M dt : ℝ}
    (hM : 0 < M) (hdt : 0 < dt)
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hPhiM : Phi_h ≤ M_h) (hPhiSigma : Phi_h ≤ Sigma_h)
    {φ_n φ_l φ : Phi_h} {μ : M_h} {σ : Sigma_h}
    (hdiff : SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h φ_n φ_l φ μ σ)
    (hσ : σ = 0) :
    φ = 0 ∧ μ = 0 ∧ σ = 0 := by
  by_cases hOmega : mu (Omega : Set F) = 0
  · have hsub : Subsingleton (Lp ℝ 2 (mu.restrict (Omega : Set F))) := ⟨fun u v ↦
      Lp.ext (by
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (Set.subset_univ _)
          (by rw [Measure.restrict_apply_univ]; exact hOmega))⟩
    have hw1p : Subsingleton (W1p mu Omega 2) := ⟨fun u v ↦ W1p.ext_value (hsub.elim _ _)⟩
    exact ⟨Subtype.ext (hw1p.elim _ _), Subtype.ext (hw1p.elim _ _), hσ⟩
  · obtain ⟨hEq1, hEq2, hEq3⟩ := (solvesIterativeDiff_iff_pairing g2 g0 lam M dt
      Phi_h M_h Sigma_h φ_n φ_l φ μ σ).mp hdiff
    have hσ_coe : (σ : W1p mu Omega 2) = 0 := by rw [hσ]; rfl
    have hgrad_φ : W1p.gradient (φ : W1p mu Omega 2) = 0 := by
      have h3 := hEq3 ⟨(φ : W1p mu Omega 2), hPhiSigma φ.2⟩
      change l2Inner (σ : W1p mu Omega 2) (φ : W1p mu Omega 2) -
        l2GradInner (φ : W1p mu Omega 2) (φ : W1p mu Omega 2) = 0 at h3
      rw [hσ_coe, l2Inner_zero_left, l2GradInner_self_eq_norm_sq, zero_sub, neg_eq_zero,
        sq_eq_zero_iff, norm_eq_zero] at h3
      exact h3
    have hφ : φ = 0 := by
      have h1 := hEq1 ⟨(φ : W1p mu Omega 2), hPhiM φ.2⟩
      change (1 / dt) * l2Inner (φ : W1p mu Omega 2) (φ : W1p mu Omega 2) +
        (M / 2) * l2GradInner (μ : W1p mu Omega 2) (φ : W1p mu Omega 2) = 0 at h1
      have hgz : l2GradInner (μ : W1p mu Omega 2) (φ : W1p mu Omega 2) = 0 := by
        rw [l2GradInner_eq_inner, hgrad_φ, inner_zero_right]
      rw [hgz, mul_zero, add_zero, l2Inner_self_eq_norm_sq, mul_eq_zero, one_div, inv_eq_zero,
        or_iff_right hdt.ne', sq_eq_zero_iff, norm_eq_zero] at h1
      exact Subtype.ext (W1p.ext_value (h1.trans (by
        rw [ZeroMemClass.coe_zero, ← W1p.valueL_apply, map_zero])))
    have hφ_coe : (φ : W1p mu Omega 2) = 0 := by rw [hφ]; rfl
    have hgrad_μ : W1p.gradient (μ : W1p mu Omega 2) = 0 := by
      have h1 := hEq1 μ
      rw [hφ_coe, l2Inner_zero_left, mul_zero, zero_add, l2GradInner_self_eq_norm_sq,
        mul_eq_zero, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
        or_iff_right hM.ne', sq_eq_zero_iff, norm_eq_zero] at h1
      exact h1
    obtain ⟨C, hC⟩ : ∃ C : ℝ, W1p.const C = (μ : W1p mu Omega 2) := by
      have hker : (μ : W1p mu Omega 2) ∈
          LinearMap.ker (W1p.gradientL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W1p.gradientL_apply, hgrad_μ]
      rwa [ker_gradientL_eq_constSubmodule hconn, mem_constSubmodule_iff] at hker
    have hC0 : C = 0 := by
      have h2 := hEq2 ⟨W1p.const 1, hconstPhi⟩
      have hinner_const : l2Inner (μ : W1p mu Omega 2) (W1p.const 1) =
          C * mu.real (Omega : Set F) := by
        rw [← hC, l2Inner_const_left, W1p.value_const]
        have hae : ∀ᵐ x ∂mu.restrict (Omega : Set F),
            (Lp.const 2 (mu.restrict (Omega : Set F)) (1 : ℝ)) x = (1 : ℝ) :=
          Lp.coeFn_const 2 (mu.restrict (Omega : Set F)) 1
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
      change (g2 / 4) * iterValPairing (φ_l : W1p mu Omega 2) φ_n φ (W1p.const 1) +
          (1 / 4 : ℝ) * iterGradPairing g2 g0 (φ_l : W1p mu Omega 2) φ_n φ (W1p.const 1) +
          (lam / 2) * l2GradInner (σ : W1p mu Omega 2) (W1p.const 1) -
          (1 / 2 : ℝ) * l2Inner (μ : W1p mu Omega 2) (W1p.const 1) = 0 at h2
      rw [hφ_coe, iterValPairing_zero_left, iterGradPairing_zero_left, hσ_coe,
        l2GradInner_zero_left, hinner_const] at h2
      have hlt := measure_lt_top (mu.restrict (Omega : Set F)) Set.univ
      rw [Measure.restrict_apply_univ] at hlt
      have hmul : C * mu.real (Omega : Set F) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right
        (by rw [measureReal_def]; exact (ENNReal.toReal_pos hOmega hlt.ne).ne')
    exact ⟨hφ, Subtype.ext (by rw [← hC, hC0, const_zero]; rfl), hσ⟩

/-- **Repaired uniqueness (nonnegative `g₀` case, including `g₀ = 0`)**:
when `0 ≤ g₀`, `0 ≤ g₂`, `0 < λ`, `0 < M`, `0 < Δt`, `Ω` is preconnected with `μ(Ω) < ∞`,
`1 ∈ Phi_h`, `Phi_h ≤ M_h`, `Phi_h ≤ Sigma_h`, and `Phi_h ⊆ L^∞(Ω)`, the only solution to
`SolvesIterativeDiff` is `(0, 0, 0)` (with no time-step restriction). -/
theorem iterative_diff_eq_zero_of_nonneg_g0 {g2 g0 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hg0 : 0 ≤ g0) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hPhiM : Phi_h ≤ M_h) (hPhiSigma : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ_n φ_l φ : Phi_h} {μ : M_h} {σ : Sigma_h}
    (hdiff : SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h φ_n φ_l φ μ σ) :
    φ = 0 ∧ μ = 0 ∧ σ = 0 := by
  have he := iterative_diff_energy_identity hPhi hdt.ne' hdiff
  have h1 : 0 ≤ dt * M * ‖W1p.gradient (μ : W1p mu Omega 2)‖ ^ 2 := by positivity
  have h2 : 0 ≤ g2 * ∫ x in (Omega : Set F), W1p.value (φ : W1p mu Omega 2) x ^ 2 *
      (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
        ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) ∂mu :=
    mul_nonneg hg2 (integral_nonneg fun _ ↦ by positivity)
  have h3 : 0 ≤ g2 * ∫ x in (Omega : Set F),
      (W1p.value (φ_l : W1p mu Omega 2) x ^ 2 + W1p.value (φ_n : W1p mu Omega 2) x ^ 2) *
        ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2 ∂mu :=
    mul_nonneg hg2 (integral_nonneg fun _ ↦ by positivity)
  have h4 : 0 ≤ 2 * g0 * ‖W1p.gradient (φ : W1p mu Omega 2)‖ ^ 2 := by positivity
  exact eq_zero_of_sigma_eq_zero hM hdt hconn hconstPhi hPhiM hPhiSigma hdiff
    (sigma_eq_zero_of_mul_norm_sq_le (σ := σ) (by positivity : (0 : ℝ) < 2 * lam) (by linarith))

omit [IsFiniteMeasure (mu.restrict (Omega : Set F))] in
private lemma young_weighted_le {a b u v : ℝ} (ha : 0 < a) (h : 4 * a * b = 1) :
    u * v ≤ a * u ^ 2 + b * v ^ 2 := by
  have hnonneg : 0 ≤ (2 * a * u - v) ^ 2 + (4 * a * b - 1) * v ^ 2 := by
    rw [h, sub_self, zero_mul, add_zero]; exact sq_nonneg _
  nlinarith

/-- **Repaired uniqueness (conditional case `g₀ ≠ 0`, including boundary equality)**:
when `g₀ ≠ 0` and `Δt ≤ 3 λ² / (2 |g₀|³ M)` (including `Δt = 3 λ² / (2 |g₀|³ M)` where the
energy coefficient of `‖∇μ‖²` vanishes), `0 ≤ g₂`, `0 < λ`, `0 < M`, `0 < Δt`, `Ω` is
preconnected with `μ(Ω) < ∞`, `1 ∈ Phi_h`, `Phi_h ≤ M_h`, `Phi_h ≤ Sigma_h`, and
`Phi_h ⊆ L^∞(Ω)`, the only solution to `SolvesIterativeDiff` is `(0, 0, 0)`. -/
theorem iterative_diff_eq_zero_of_dt_le {g2 g0 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hg0 : g0 ≠ 0) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hdt_le : dt ≤ 3 * lam ^ 2 / (2 * |g0| ^ 3 * M))
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hPhiM : Phi_h ≤ M_h) (hPhiSigma : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ_n φ_l φ : Phi_h} {μ : M_h} {σ : Sigma_h}
    (hdiff : SolvesIterativeDiff g2 g0 lam M dt Phi_h M_h Sigma_h φ_n φ_l φ μ σ) :
    φ = 0 ∧ μ = 0 ∧ σ = 0 := by
  have hab : 0 < |g0| := abs_pos.mpr hg0
  obtain ⟨hEq1, _, hEq3⟩ := (solvesIterativeDiff_def g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n φ_l φ μ σ).mp hdiff
  let nφ : ℝ := ‖W1p.value (φ : W1p mu Omega 2)‖
  let dφ : ℝ := ‖W1p.gradient (φ : W1p mu Omega 2)‖
  let dμ : ℝ := ‖W1p.gradient (μ : W1p mu Omega 2)‖
  let nσ : ℝ := ‖W1p.value (σ : W1p mu Omega 2)‖
  have hdφ_le : dφ ^ 2 ≤ (lam / (4 * |g0|)) * nσ ^ 2 + (|g0| / lam) * nφ ^ 2 := by
    have h3 := hEq3 ⟨(φ : W1p mu Omega 2), hPhiSigma φ.2⟩
    change l2Inner (σ : W1p mu Omega 2) (φ : W1p mu Omega 2) -
      l2GradInner (φ : W1p mu Omega 2) (φ : W1p mu Omega 2) = 0 at h3
    rw [l2GradInner_self_eq_norm_sq] at h3
    have hcs : dφ ^ 2 ≤ nσ * nφ := by
      dsimp only [dφ, nσ, nφ]
      rw [show ‖W1p.gradient (φ : W1p mu Omega 2)‖ ^ 2 =
        l2Inner (σ : W1p mu Omega 2) (φ : W1p mu Omega 2) by linarith]
      exact (le_abs_self _).trans (abs_l2Inner_le _ _)
    exact hcs.trans (young_weighted_le (by positivity) (by field_simp [hab.ne', hlam.ne']))
  have hnφ_le : nφ ^ 2 ≤
      (dt ^ 2 * |g0| * M ^ 2 / (4 * lam)) * dμ ^ 2 + (lam / (4 * |g0|)) * dφ ^ 2 := by
    have h1 := hEq1 ⟨(φ : W1p mu Omega 2), hPhiM φ.2⟩
    change (1 / dt) * l2Inner (φ : W1p mu Omega 2) (φ : W1p mu Omega 2) +
      (M / 2) * l2GradInner (μ : W1p mu Omega 2) (φ : W1p mu Omega 2) = 0 at h1
    rw [l2Inner_self_eq_norm_sq] at h1
    have hcs : (1 / dt) * nφ ^ 2 ≤ (M / 2) * (dμ * dφ) := by
      have hsub : (1 / dt) * nφ ^ 2 =
          -(M / 2) * l2GradInner (μ : W1p mu Omega 2) (φ : W1p mu Omega 2) := by
        dsimp only [nφ]; linarith
      calc (1 / dt) * nφ ^ 2
          = (M / 2) * (-l2GradInner (μ : W1p mu Omega 2) (φ : W1p mu Omega 2)) := by
            rw [hsub]; ring
        _ ≤ (M / 2) * |l2GradInner (μ : W1p mu Omega 2) (φ : W1p mu Omega 2)| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) (half_pos hM).le
        _ ≤ (M / 2) * (dμ * dφ) :=
            mul_le_mul_of_nonneg_left (abs_l2GradInner_le _ _) (half_pos hM).le
    have hY2 : (M / 2) * (dμ * dφ) ≤
        (dt * |g0| * M ^ 2 / (4 * lam)) * dμ ^ 2 + (lam / (4 * dt * |g0|)) * dφ ^ 2 := by
      have hY := young_weighted_le (u := M * dμ) (v := dφ / 2)
        (a := dt * |g0| / (4 * lam)) (b := lam / (dt * |g0|))
        (by positivity) (by field_simp [hdt.ne', hab.ne', hlam.ne'])
      rw [show M * dμ * (dφ / 2) = (M / 2) * (dμ * dφ) by ring,
        show dt * |g0| / (4 * lam) * (M * dμ) ^ 2 + lam / (dt * |g0|) * (dφ / 2) ^ 2 =
          (dt * |g0| * M ^ 2 / (4 * lam)) * dμ ^ 2 + (lam / (4 * dt * |g0|)) * dφ ^ 2 by
            ring] at hY
      exact hY
    have hmul := mul_le_mul_of_nonneg_left (hcs.trans hY2) hdt.le
    have hlhs : dt * ((1 / dt) * nφ ^ 2) = nφ ^ 2 := by field_simp [hdt.ne']
    have hrhs : dt * ((dt * |g0| * M ^ 2 / (4 * lam)) * dμ ^ 2 +
          (lam / (4 * dt * |g0|)) * dφ ^ 2) =
        (dt ^ 2 * |g0| * M ^ 2 / (4 * lam)) * dμ ^ 2 + (lam / (4 * |g0|)) * dφ ^ 2 := by
      field_simp [hdt.ne', hab.ne', hlam.ne']
    rwa [hlhs, hrhs] at hmul
  have hgrad_bound : 2 * |g0| * dφ ^ 2 ≤
      (2 / 3 : ℝ) * lam * nσ ^ 2 +
        (2 * dt ^ 2 * |g0| ^ 3 * M ^ 2 / (3 * lam ^ 2)) * dμ ^ 2 := by
    have hstep1 := mul_le_mul_of_nonneg_left hnφ_le (div_nonneg hab.le hlam.le)
    have hsimp : (|g0| / lam) * ((dt ^ 2 * |g0| * M ^ 2 / (4 * lam)) * dμ ^ 2 +
          (lam / (4 * |g0|)) * dφ ^ 2) =
        (dt ^ 2 * |g0| ^ 2 * M ^ 2 / (4 * lam ^ 2)) * dμ ^ 2 + (1 / 4 : ℝ) * dφ ^ 2 := by
      field_simp [hab.ne', hlam.ne']
    rw [hsimp] at hstep1
    have hthree4 : (3 / 4 : ℝ) * dφ ^ 2 ≤
        (lam / (4 * |g0|)) * nσ ^ 2 + (dt ^ 2 * |g0| ^ 2 * M ^ 2 / (4 * lam ^ 2)) * dμ ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hthree4
      (show (0 : ℝ) ≤ (8 / 3 : ℝ) * |g0| by positivity)
    have hl : (8 / 3 : ℝ) * |g0| * ((3 / 4 : ℝ) * dφ ^ 2) = 2 * |g0| * dφ ^ 2 := by ring
    have hr : (8 / 3 : ℝ) * |g0| * ((lam / (4 * |g0|)) * nσ ^ 2 +
          (dt ^ 2 * |g0| ^ 2 * M ^ 2 / (4 * lam ^ 2)) * dμ ^ 2) =
        (2 / 3 : ℝ) * lam * nσ ^ 2 +
          (2 * dt ^ 2 * |g0| ^ 3 * M ^ 2 / (3 * lam ^ 2)) * dμ ^ 2 := by
      field_simp [hab.ne', hlam.ne']; ring
    rwa [hl, hr] at hmul
  have he := iterative_diff_energy_identity hPhi hdt.ne' hdiff
  have hg2_1 : 0 ≤ g2 * ∫ x in (Omega : Set F), W1p.value (φ : W1p mu Omega 2) x ^ 2 *
      (‖W1p.gradient (φ_l : W1p mu Omega 2) x‖ ^ 2 +
        ‖W1p.gradient (φ_n : W1p mu Omega 2) x‖ ^ 2) ∂mu :=
    mul_nonneg hg2 (integral_nonneg fun _ ↦ by positivity)
  have hg2_2 : 0 ≤ g2 * ∫ x in (Omega : Set F),
      (W1p.value (φ_l : W1p mu Omega 2) x ^ 2 + W1p.value (φ_n : W1p mu Omega 2) x ^ 2) *
        ‖W1p.gradient (φ : W1p mu Omega 2) x‖ ^ 2 ∂mu :=
    mul_nonneg hg2 (integral_nonneg fun _ ↦ by positivity)
  have hneg_g0 : -2 * g0 * dφ ^ 2 ≤ 2 * |g0| * dφ ^ 2 := by
    have hg : -g0 ≤ |g0| := neg_le_abs g0
    nlinarith [sq_nonneg dφ]
  have hmain : (dt * M - 2 * dt ^ 2 * |g0| ^ 3 * M ^ 2 / (3 * lam ^ 2)) * dμ ^ 2 +
      (4 / 3 : ℝ) * lam * nσ ^ 2 ≤ 0 := by
    change dt * M * dμ ^ 2 + _ + _ + 2 * lam * nσ ^ 2 = -2 * g0 * dφ ^ 2 at he
    linarith
  have hcoeff_nonneg : 0 ≤ dt * M - 2 * dt ^ 2 * |g0| ^ 3 * M ^ 2 / (3 * lam ^ 2) := by
    have hprod : dt * (2 * |g0| ^ 3 * M) ≤ 3 * lam ^ 2 := (le_div_iff₀ (by positivity)).mp hdt_le
    have hid : dt * M - 2 * dt ^ 2 * |g0| ^ 3 * M ^ 2 / (3 * lam ^ 2) =
        dt * M * (3 * lam ^ 2 - dt * (2 * |g0| ^ 3 * M)) / (3 * lam ^ 2) := by
      field_simp [hlam.ne']
    rw [hid]
    exact div_nonneg (mul_nonneg (mul_nonneg hdt.le hM.le) (by linarith)) (by positivity)
  have hμ_term_nonneg :
      0 ≤ (dt * M - 2 * dt ^ 2 * |g0| ^ 3 * M ^ 2 / (3 * lam ^ 2)) * dμ ^ 2 :=
    mul_nonneg hcoeff_nonneg (sq_nonneg _)
  have hσ := sigma_eq_zero_of_mul_norm_sq_le (σ := σ)
    (by positivity : (0 : ℝ) < (4 / 3 : ℝ) * lam) (by linarith)
  exact eq_zero_of_sigma_eq_zero hM hdt hconn hconstPhi hPhiM hPhiSigma hdiff hσ

/-- **Repaired uniqueness of `SolvesIterativeStep`**:
combines both `0 ≤ g₀` (for all `Δt > 0`, including `g₀ = 0`) and
`Δt ≤ 3 λ² / (2 |g₀|³ M)` (including the boundary equality) over a preconnected open set `Ω` with
`μ(Ω) < ∞`, `1 ∈ Phi_h`, `Phi_h ≤ M_h`, `Phi_h ≤ Sigma_h`, and `Phi_h ⊆ L^∞(Ω)` to deduce
uniqueness of `(φ_next, μ_next, σ_next)`. -/
theorem iterative_step_unique {h0 β g2 g0 lam M dt : ℝ}
    (hg2 : 0 ≤ g2) (hlam : 0 < lam) (hM : 0 < M) (hdt : 0 < dt)
    (hcond : 0 ≤ g0 ∨ dt ≤ 3 * lam ^ 2 / (2 * |g0| ^ 3 * M))
    (hconn : IsPreconnected (Omega : Set F))
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2)}
    (hconstPhi : (W1p.const 1 : W1p mu Omega 2) ∈ Phi_h)
    (hPhiM : Phi_h ≤ M_h) (hPhiSigma : Phi_h ≤ Sigma_h)
    (hPhi : ∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (mu.restrict (Omega : Set F)))
    {φ_n : Phi_h} {μ_n : M_h} {σ_n : Sigma_h} {φ_l : Phi_h}
    {φ₁ φ₂ : Phi_h} {μ₁ μ₂ : M_h} {σ₁ σ₂ : Sigma_h}
    (h1 : SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_l φ₁ μ₁ σ₁)
    (h2 : SolvesIterativeStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n σ_n φ_l φ₂ μ₂ σ₂) :
    φ₁ = φ₂ ∧ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  have hdiff := solvesIterativeDiff_sub_of_solvesIterativeStep hPhi h1 h2
  have hzero : φ₁ - φ₂ = 0 ∧ μ₁ - μ₂ = 0 ∧ σ₁ - σ₂ = 0 := by
    rcases hcond with hg0 | hdt_le
    · exact iterative_diff_eq_zero_of_nonneg_g0 hg2 hg0 hlam hM hdt hconn
        hconstPhi hPhiM hPhiSigma hPhi hdiff
    · by_cases hg0 : g0 = 0
      · exact iterative_diff_eq_zero_of_nonneg_g0 hg2 hg0.ge hlam hM hdt hconn
          hconstPhi hPhiM hPhiSigma hPhi hdiff
      · exact iterative_diff_eq_zero_of_dt_le hg2 hg0 hlam hM hdt hdt_le hconn
          hconstPhi hPhiM hPhiSigma hPhi hdiff
  exact ⟨sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2.1, sub_eq_zero.mp hzero.2.2⟩

end IterativeUniqueness

end Papers.arxiv_2503_23516

end
