module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.Defs
public import Papers.arxiv_2501_08263.AbstractSGD

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Sharp Cocoercive Drift Estimate for Theorem 2

This module supplies the Hilbert-space cocoercive midpoint-ball conditional expectation bound,
conditional Jensen `L¹–L²` inequality, and the homogeneous real-algebraic bound
`sharp_drift_real_bound` that closes Theorem 2 (`theorem:stochastic-local-GDA`, `1_arxiv.tex:458`)
with the exact `+ q / (2 τ)` neighborhood coefficient without splitting the step-size range.

## Main declarations

- `Papers.arxiv_2501_08263.cocoercive_midpoint_ball`: ball reformulation of cocoercivity
  `‖Δ - (L / 2) • u‖ ≤ (L / 2) * ‖u‖`.
- `Papers.arxiv_2501_08263.cocoercive_condExp_norm_le`: conditional expectation norm bound for a
  cocoercive difference `(L / 2) * (‖P[u | m]‖ + P[‖u‖ | m])`.
- `Papers.arxiv_2501_08263.condExp_norm_le_sqrt_condExp_sq`: conditional `L¹ ≤ √L²` bound.
- `Papers.arxiv_2501_08263.driftRms`, `Papers.arxiv_2501_08263.driftSum`,
  `Papers.arxiv_2501_08263.sharp_drift_real_bound`: real-algebraic drift contraction bound.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08263

section HilbertCondExpBounds

/-- Ball reformulation of cocoercivity: if `0 ≤ L` and `‖Δ‖² ≤ L * ⟪Δ, u⟫_ℝ`, then
`‖Δ - (L / 2) • u‖ ≤ (L / 2) * ‖u‖`. -/
theorem cocoercive_midpoint_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℝ} (hL : 0 ≤ L) {Δ u : H} (hcoco : ‖Δ‖ ^ 2 ≤ L * ⟪Δ, u⟫_ℝ) :
    ‖Δ - (L / 2) • u‖ ≤ (L / 2) * ‖u‖ := by
  have hsq : ‖Δ - (L / 2) • u‖ ^ 2 ≤ ((L / 2) * ‖u‖) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Conditional-expectation norm bound for a cocoercive perturbation `Δ` paired with `u`:
`‖P[Δ | m]‖ ≤ (L / 2) * (‖P[u | m]‖ + P[‖u‖ | m])` a.e. -/
theorem cocoercive_condExp_norm_le {Ω H : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (_hm : m ≤ m₀) {L : ℝ} (hL : 0 ≤ L) {Δ u : Ω → H}
    (hΔ : MemLp Δ 2 P) (hu : MemLp u 2 P) (hcoco : ∀ ω, ‖Δ ω‖ ^ 2 ≤ L * ⟪Δ ω, u ω⟫_ℝ) :
    ∀ᵐ ω ∂P, ‖P[Δ | m] ω‖ ≤ (L / 2) * (‖P[u | m] ω‖ + P[fun ω' ↦ ‖u ω'‖ | m] ω) := by
  let r : Ω → H := fun ω ↦ Δ ω - (L / 2) • u ω
  have hΔ_int : Integrable Δ P := memLp_one_iff_integrable.mp (hΔ.mono_exponent one_le_two)
  have hu_int : Integrable u P := memLp_one_iff_integrable.mp (hu.mono_exponent one_le_two)
  have hr_int : Integrable r P := hΔ_int.sub (hu_int.smul (L / 2))
  have hΔ_eq : Δ = r + (L / 2) • u := by
    ext ω; simp [r]
  have hce_add : P[Δ | m] =ᵐ[P] P[r | m] + P[(L / 2) • u | m] := by
    rw [hΔ_eq]
    exact condExp_add hr_int (hu_int.smul (L / 2)) m
  have hce_smul : P[(L / 2) • u | m] =ᵐ[P] (L / 2) • P[u | m] :=
    condExp_smul (L / 2) u m
  have hnorm_r : (fun ω ↦ ‖P[r | m] ω‖) ≤ᵐ[P] P[fun ω ↦ ‖r ω‖ | m] :=
    norm_condExp_le r
  have hmono_r : P[fun ω ↦ ‖r ω‖ | m] ≤ᵐ[P] P[fun ω ↦ (L / 2) * ‖u ω‖ | m] :=
    condExp_mono hr_int.norm (hu_int.norm.const_mul (L / 2)) (ae_of_all P fun ω ↦
      cocoercive_midpoint_ball hL (hcoco ω))
  have hsmul_norm : P[fun ω ↦ (L / 2) * ‖u ω‖ | m] =ᵐ[P]
      fun ω ↦ (L / 2) * P[fun ω' ↦ ‖u ω'‖ | m] ω :=
    condExp_smul_apply m (L / 2) (fun ω ↦ ‖u ω‖)
  filter_upwards [hce_add, hce_smul, hnorm_r, hmono_r, hsmul_norm] with ω ha hs hnr hmr hsn
  have haω : P[Δ | m] ω = P[r | m] ω + P[(L / 2) • u | m] ω := ha
  have hsω : P[(L / 2) • u | m] ω = (L / 2) • P[u | m] ω := hs
  have htri : ‖P[Δ | m] ω‖ ≤ ‖P[r | m] ω‖ + (L / 2) * ‖P[u | m] ω‖ := by
    rw [haω, hsω]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hrω : ‖P[r | m] ω‖ ≤ (L / 2) * P[fun ω' ↦ ‖u ω'‖ | m] ω := by
    calc
      ‖P[r | m] ω‖ ≤ P[fun ω ↦ ‖r ω‖ | m] ω := hnr
      _ ≤ P[fun ω ↦ (L / 2) * ‖u ω‖ | m] ω := hmr
      _ = (L / 2) * P[fun ω' ↦ ‖u ω'‖ | m] ω := hsn
  linarith

/-- Conditional `L¹ ≤ √(L²)` inequality for `L²(P)` Hilbert-space random variables. -/
theorem condExp_norm_le_sqrt_condExp_sq {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [NormedAddCommGroup H] [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {X : Ω → H} (hX : MemLp X 2 P) :
    P[fun ω ↦ ‖X ω‖ | m] ≤ᵐ[P] fun ω ↦ Real.sqrt (P[fun ω' ↦ ‖X ω'‖ ^ 2 | m] ω) := by
  let g : Ω → ℝ := fun ω ↦ ‖X ω‖
  let μ : Ω → ℝ := P[g | m]
  have hg_lp : MemLp g 2 P := hX.norm
  have hμ_sm : StronglyMeasurable[m] μ := stronglyMeasurable_condExp
  have hμ_lp : MemLp μ 2 P := hg_lp.condExp one_le_two
  have hid : (fun ω ↦ g ω ^ 2) =
      fun ω ↦ (g ω - μ ω) ^ 2 + (μ ω ^ 2 + 2 * ⟪g ω - μ ω, μ ω⟫_ℝ) := by
    ext ω
    have hmul : ⟪g ω - μ ω, μ ω⟫_ℝ = (g ω - μ ω) * μ ω := by
      simpa [RCLike.inner_apply] using mul_comm (μ ω) (g ω - μ ω)
    rw [hmul]
    ring
  have hint_diff2 : Integrable (fun ω ↦ (g ω - μ ω) ^ 2) P := by
    have : (fun ω ↦ (g ω - μ ω) ^ 2) = fun ω ↦ ‖g ω - μ ω‖ ^ 2 := by
      ext ω; simp [Real.norm_eq_abs, sq_abs]
    rw [this]
    exact (hg_lp.sub hμ_lp).integrable_norm_pow two_ne_zero
  have hint_μ2 : Integrable (fun ω ↦ μ ω ^ 2) P := by
    have : (fun ω ↦ μ ω ^ 2) = fun ω ↦ ‖μ ω‖ ^ 2 := by
      ext ω; simp [Real.norm_eq_abs, sq_abs]
    rw [this]
    exact hμ_lp.integrable_norm_pow two_ne_zero
  have hint_cross : Integrable (fun ω ↦ 2 * ⟪g ω - μ ω, μ ω⟫_ℝ) P :=
    (integrable_inner_of_memLp_two (hg_lp.sub hμ_lp) hμ_lp).const_mul 2
  have hce_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω ↦ (g ω - μ ω) ^ 2 | m] :=
    condExp_nonneg (ae_of_all P fun ω ↦ sq_nonneg _)
  have hce_cross : P[fun ω ↦ 2 * ⟪g ω - μ ω, μ ω⟫_ℝ | m] =ᵐ[P] 0 := by
    have h0 := condExp_inner_sub_eq_zero hm hg_lp hμ_lp Filter.EventuallyEq.rfl hμ_sm hμ_sm hμ_lp
    have hsm := condExp_smul_apply (P := P) m 2 (fun ω ↦ ⟪g ω - μ ω, μ ω⟫_ℝ)
    filter_upwards [hsm, h0] with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢
    rw [h1, h2, mul_zero]
  have hce_μ2 : P[fun ω ↦ μ ω ^ 2 | m] = fun ω ↦ μ ω ^ 2 := by
    have hnorm := condExp_norm_sq_of_stronglyMeasurable hm hμ_sm hμ_lp
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  have ha1 := condExp_add_apply (P := P) m hint_diff2 (hint_μ2.add hint_cross)
  have ha2 := condExp_add_apply (P := P) m hint_μ2 hint_cross
  have hsq_le : (fun ω ↦ (P[g | m] ω) ^ 2) ≤ᵐ[P] P[fun ω ↦ g ω ^ 2 | m] := by
    filter_upwards [hce_nn, hce_cross, ha1, ha2] with ω hnn hcr h1 h2
    simp only [Pi.zero_apply] at hnn hcr
    change P[fun ω ↦ ‖X ω‖ | m] ω ^ 2 ≤ P[fun ω ↦ g ω ^ 2 | m] ω
    have h1' : P[fun ω ↦ (g ω - μ ω) ^ 2 + (μ ω ^ 2 + 2 * ⟪g ω - μ ω, μ ω⟫_ℝ) | m] ω =
        P[fun ω ↦ (g ω - μ ω) ^ 2 | m] ω +
          P[fun ω ↦ μ ω ^ 2 + 2 * ⟪g ω - μ ω, μ ω⟫_ℝ | m] ω := h1
    have h2' : P[fun ω ↦ μ ω ^ 2 + 2 * ⟪g ω - μ ω, μ ω⟫_ℝ | m] ω =
        P[fun ω ↦ μ ω ^ 2 | m] ω + P[fun ω ↦ 2 * ⟪g ω - μ ω, μ ω⟫_ℝ | m] ω := h2
    rw [hid, h1', h2', hce_μ2, hcr, add_zero]
    change μ ω ^ 2 ≤ P[fun ω ↦ (g ω - μ ω) ^ 2 | m] ω + μ ω ^ 2
    linarith
  filter_upwards [hsq_le] with ω hω
  exact Real.le_sqrt_of_sq_le hω

end HilbertCondExpBounds

section RealSharpDrift

/-- Root-mean-square bound appearing in the coordinate drift sum of Theorem 2. -/
@[expose] noncomputable def driftRms (γ L_max G σ : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt ((γ * (s : ℝ) * G) ^ 2 +
    γ ^ 2 * (s : ℝ) * (1 + 2 * ((s : ℝ) - 1) * ((s : ℝ) + 1) * γ * L_max) * σ ^ 2)

/-- Aggregated coordinate drift sum `∑_{t=1}^{τ-1} (γ t G + γ L_max ∑_{s=1}^{t-1} rms_s + rms_t)`
in the one-round proof of Theorem 2. -/
@[expose] noncomputable def driftSum (τ : ℕ) (γ L_max G σ : ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 τ,
    (γ * (t : ℝ) * G + γ * L_max * ∑ s ∈ Finset.Ico 1 t, driftRms γ L_max G σ s +
      driftRms γ L_max G σ t)

/-- Definitional formula for `driftRms`. -/
theorem driftRms_def (γ L_max G σ : ℝ) (s : ℕ) :
    driftRms γ L_max G σ s =
      Real.sqrt ((γ * (s : ℝ) * G) ^ 2 +
        γ ^ 2 * (s : ℝ) * (1 + 2 * ((s : ℝ) - 1) * ((s : ℝ) + 1) * γ * L_max) * σ ^ 2) :=
  rfl

/-- Definitional formula for `driftSum`. -/
theorem driftSum_def (τ : ℕ) (γ L_max G σ : ℝ) :
    driftSum τ γ L_max G σ =
      ∑ t ∈ Finset.Ico 1 τ,
        (γ * (t : ℝ) * G + γ * L_max * ∑ s ∈ Finset.Ico 1 t, driftRms γ L_max G σ s +
          driftRms γ L_max G σ t) :=
  rfl

/-- Nonnegativity of `driftRms`. -/
theorem driftRms_nonneg (γ L_max G σ : ℝ) (s : ℕ) : 0 ≤ driftRms γ L_max G σ s :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `driftSum` when `0 ≤ γ`, `0 ≤ L_max`, and `0 ≤ G`. -/
theorem driftSum_nonneg (τ : ℕ) {γ L_max G : ℝ} (σ : ℝ)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L_max) (hG : 0 ≤ G) :
    0 ≤ driftSum τ γ L_max G σ := by
  rw [driftSum_def]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have hs1 : 0 ≤ ∑ s ∈ Finset.Ico 1 t, driftRms γ L_max G σ s :=
    Finset.sum_nonneg fun _ _ ↦ driftRms_nonneg γ L_max G σ _
  have hs2 : 0 ≤ driftRms γ L_max G σ t := driftRms_nonneg γ L_max G σ t
  positivity

private lemma mul_sqrt_sq_add_le {y G u : ℝ} (_hy : 0 ≤ y) (_hG : 0 ≤ G) (hu : 0 ≤ u) (s : ℕ) :
    y * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 + (s : ℝ) * u) ≤
      (3 / 5 : ℝ) * (s : ℝ) * y ^ 2 + (5 / 12 : ℝ) * (s : ℝ) * G ^ 2 + (5 / 12 : ℝ) * u := by
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have h1 : 0 ≤ (s : ℝ) * G ^ 2 + u := by positivity
  have hprod : Real.sqrt (s : ℝ) * Real.sqrt ((s : ℝ) * G ^ 2 + u) =
      Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 + (s : ℝ) * u) := by
    rw [← Real.sqrt_mul hs0]
    congr 1
    ring
  have hsq := sq_nonneg (6 * (Real.sqrt (s : ℝ) * y) - 5 * Real.sqrt ((s : ℝ) * G ^ 2 + u))
  have ha2 : (Real.sqrt (s : ℝ) * y) ^ 2 = (s : ℝ) * y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs0]
  have hb2 : (Real.sqrt ((s : ℝ) * G ^ 2 + u)) ^ 2 = (s : ℝ) * G ^ 2 + u :=
    Real.sq_sqrt h1
  have h60 : 60 * (y * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 + (s : ℝ) * u)) ≤
      36 * ((s : ℝ) * y ^ 2) + 25 * ((s : ℝ) * G ^ 2 + u) := by
    have hexp : 2 * (6 * (Real.sqrt (s : ℝ) * y)) * (5 * Real.sqrt ((s : ℝ) * G ^ 2 + u)) =
        60 * (y * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 + (s : ℝ) * u)) := by
      rw [← hprod]
      ring
    nlinarith [hsq, ha2, hb2, hexp]
  linarith

private lemma sum_Ico_one_const {τ : ℕ} (hτ : 1 ≤ τ) :
    ∑ _t ∈ Finset.Ico 1 τ, (1 : ℝ) = (τ : ℝ) - 1 := by
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hτ, Nat.cast_one]

private lemma sum_Ico_one_nat {τ : ℕ} (hτ : 1 ≤ τ) :
    ∑ t ∈ Finset.Ico 1 τ, (t : ℝ) = ((τ : ℝ) - 1) * (τ : ℝ) / 2 := by
  induction τ, hτ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    ring

private lemma sum_Ico_one_sub_one {τ : ℕ} (hτ : 1 ≤ τ) :
    ∑ t ∈ Finset.Ico 1 τ, ((t : ℝ) - 1) = ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2 := by
  induction τ, hτ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    ring

private lemma sum_Ico_one_inner_const {τ : ℕ} (hτ : 1 ≤ τ) :
    ∑ t ∈ Finset.Ico 1 τ, ∑ _s ∈ Finset.Ico 1 t, (1 : ℝ) =
      ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2 := by
  induction τ, hτ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, sum_Ico_one_const hk]
    push_cast
    ring

private lemma sum_Ico_one_inner_nat {τ : ℕ} (hτ : 1 ≤ τ) :
    ∑ t ∈ Finset.Ico 1 τ, ∑ s ∈ Finset.Ico 1 t, (s : ℝ) =
      ((τ : ℝ) - 2) * ((τ : ℝ) - 1) * (τ : ℝ) / 6 := by
  induction τ, hτ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, sum_Ico_one_nat hk]
    push_cast
    ring

private lemma sum_Ico_one_inner_sub_one {τ : ℕ} (hτ : 1 ≤ τ) :
    ∑ t ∈ Finset.Ico 1 τ, ∑ s ∈ Finset.Ico 1 t, ((s : ℝ) - 1) =
      ((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 6 := by
  induction τ, hτ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, sum_Ico_one_sub_one hk]
    push_cast
    ring

private lemma sharp_drift_rms_mul_le {τ : ℕ} {γ L_max G σ y : ℝ}
    (hγ : 0 < γ) (hL : 0 ≤ L_max) (hG : 0 ≤ G) (hy : 0 ≤ y) {s : ℕ} (hs : s ∈ Finset.Ico 1 τ) :
    y * driftRms γ L_max G σ s ≤
      γ * ((3 / 5 : ℝ) * (s : ℝ) * y ^ 2 + (5 / 12 : ℝ) * (s : ℝ) * G ^ 2 +
        (5 / 12 : ℝ) * (1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2) := by
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
  have hst : s < τ := (Finset.mem_Ico.mp hs).2
  have hs_sub : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  have hs1_le : (s : ℝ) + 1 ≤ (τ : ℝ) := by exact_mod_cast hst
  have hmul : ((s : ℝ) + 1) * (γ * L_max) ≤ γ * (τ : ℝ) * L_max := by
    have h1 := mul_le_mul_of_nonneg_right hs1_le (mul_nonneg hγ.le hL)
    linarith
  have hvar_le : 1 + 2 * ((s : ℝ) - 1) * ((s : ℝ) + 1) * γ * L_max ≤
      1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max) := by
    have h2 : 2 * ((s : ℝ) - 1) * (((s : ℝ) + 1) * (γ * L_max)) ≤
        2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max) :=
      mul_le_mul_of_nonneg_left hmul (mul_nonneg zero_le_two hs_sub)
    linarith
  have hrad : (γ * (s : ℝ) * G) ^ 2 +
      γ ^ 2 * (s : ℝ) * (1 + 2 * ((s : ℝ) - 1) * ((s : ℝ) + 1) * γ * L_max) * σ ^ 2 ≤
      γ ^ 2 * ((s : ℝ) ^ 2 * G ^ 2 +
        (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2)) := by
    have hnn : 0 ≤ γ ^ 2 * (s : ℝ) := by positivity
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar_le hnn) (sq_nonneg σ)
    linarith [show (γ * (s : ℝ) * G) ^ 2 = γ ^ 2 * ((s : ℝ) ^ 2 * G ^ 2) by ring,
      show γ ^ 2 * (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2) =
        γ ^ 2 * (s : ℝ) * (1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2 by ring]
  have hsqrt_le : driftRms γ L_max G σ s ≤
      γ * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 +
        (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2)) := by
    calc
      driftRms γ L_max G σ s
          ≤ Real.sqrt (γ ^ 2 * ((s : ℝ) ^ 2 * G ^ 2 +
              (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2))) :=
            Real.sqrt_le_sqrt hrad
      _ = γ * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 +
            (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
  have hxnn : 0 ≤ γ * (τ : ℝ) * L_max := by positivity
  have hu_nn : 0 ≤ (1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2 := by positivity
  have hmul_y : y * driftRms γ L_max G σ s ≤
      γ * (y * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 +
        (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2))) := by
    calc
      y * driftRms γ L_max G σ s
          ≤ y * (γ * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 +
              (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2))) :=
            mul_le_mul_of_nonneg_left hsqrt_le hy
      _ = γ * (y * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 +
              (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2))) := by ring
  have hcore := mul_sqrt_sq_add_le hy hG hu_nn s
  calc
    y * driftRms γ L_max G σ s
        ≤ γ * (y * Real.sqrt ((s : ℝ) ^ 2 * G ^ 2 +
            (s : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2))) := hmul_y
    _ ≤ γ * ((3 / 5 : ℝ) * (s : ℝ) * y ^ 2 + (5 / 12 : ℝ) * (s : ℝ) * G ^ 2 +
          (5 / 12 : ℝ) * ((1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcore hγ.le
    _ = γ * ((3 / 5 : ℝ) * (s : ℝ) * y ^ 2 + (5 / 12 : ℝ) * (s : ℝ) * G ^ 2 +
          (5 / 12 : ℝ) * (1 + 2 * ((s : ℝ) - 1) * (γ * (τ : ℝ) * L_max)) * σ ^ 2) := by ring

private lemma sharp_drift_sum_le {τ : ℕ} (hτ : 2 ≤ τ) {γ L_max G σ y : ℝ}
    (hγ : 0 < γ) (hL : 0 ≤ L_max) (hG : 0 ≤ G) (hy : 0 ≤ y) :
    let x := γ * (τ : ℝ) * L_max
    y * driftSum τ γ L_max G σ ≤
      γ * (((τ : ℝ) - 1) * (τ : ℝ) / 2 * (y * G) +
        ((τ : ℝ) - 1) * (τ : ℝ) * (1 / 2 + ((τ : ℝ) - 2) / (6 * (τ : ℝ)) * x) *
          ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) +
        (5 / 12 : ℝ) * (((τ : ℝ) - 1) +
          x / (τ : ℝ) * (((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2) +
          ((τ : ℝ) - 2) * ((τ : ℝ) - 1) * x +
          x ^ 2 / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3)) * σ ^ 2) := by
  intro x
  have hτ1 : 1 ≤ τ := Nat.one_le_of_lt hτ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by positivity
  have hgl : γ * L_max = x / (τ : ℝ) := by dsimp [x]; field_simp [hτ_pos.ne']
  rw [driftSum, Finset.mul_sum]
  have hterm : ∀ t ∈ Finset.Ico 1 τ,
      y * (γ * (t : ℝ) * G + γ * L_max * ∑ s ∈ Finset.Ico 1 t, driftRms γ L_max G σ s +
        driftRms γ L_max G σ t) ≤
      γ * ((t : ℝ) * (y * G) +
        (x / (τ : ℝ)) * ∑ s ∈ Finset.Ico 1 t,
          ((s : ℝ) * ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) +
            (5 / 12 : ℝ) * (1 + 2 * ((s : ℝ) - 1) * x) * σ ^ 2) +
        ((t : ℝ) * ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) +
          (5 / 12 : ℝ) * (1 + 2 * ((t : ℝ) - 1) * x) * σ ^ 2)) := by
    intro t ht
    have hrt := sharp_drift_rms_mul_le (σ := σ) hγ hL hG hy ht
    have ht_lt : t < τ := (Finset.mem_Ico.mp ht).2
    have hins : ∑ s ∈ Finset.Ico 1 t, y * driftRms γ L_max G σ s ≤
        γ * ∑ s ∈ Finset.Ico 1 t,
          ((s : ℝ) * ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) +
            (5 / 12 : ℝ) * (1 + 2 * ((s : ℝ) - 1) * x) * σ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_mem : s ∈ Finset.Ico 1 τ :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.trans ht_lt⟩
      exact (sharp_drift_rms_mul_le (σ := σ) hγ hL hG hy hs_mem).trans_eq (by ring)
    calc
      y * (γ * (t : ℝ) * G + γ * L_max * ∑ s ∈ Finset.Ico 1 t, driftRms γ L_max G σ s +
          driftRms γ L_max G σ t)
          = γ * ((t : ℝ) * (y * G)) +
            (γ * L_max) * ∑ s ∈ Finset.Ico 1 t, (y * driftRms γ L_max G σ s) +
            y * driftRms γ L_max G σ t := by rw [← Finset.mul_sum]; ring
      _ ≤ γ * ((t : ℝ) * (y * G)) +
            (x / (τ : ℝ)) * (γ * ∑ s ∈ Finset.Ico 1 t,
              ((s : ℝ) * ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) +
                (5 / 12 : ℝ) * (1 + 2 * ((s : ℝ) - 1) * x) * σ ^ 2)) +
            γ * ((3 / 5 : ℝ) * (t : ℝ) * y ^ 2 + (5 / 12 : ℝ) * (t : ℝ) * G ^ 2 +
              (5 / 12 : ℝ) * (1 + 2 * ((t : ℝ) - 1) * x) * σ ^ 2) := by
            rw [← hgl]; gcongr
      _ = γ * ((t : ℝ) * (y * G) +
            (x / (τ : ℝ)) * ∑ s ∈ Finset.Ico 1 t,
              ((s : ℝ) * ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) +
                (5 / 12 : ℝ) * (1 + 2 * ((s : ℝ) - 1) * x) * σ ^ 2) +
            ((t : ℝ) * ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) +
              (5 / 12 : ℝ) * (1 + 2 * ((t : ℝ) - 1) * x) * σ ^ 2)) := by ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_Ico_one_nat hτ1, sum_Ico_one_const hτ1, sum_Ico_one_sub_one hτ1,
    sum_Ico_one_inner_nat hτ1, sum_Ico_one_inner_const hτ1, sum_Ico_one_inner_sub_one hτ1]
  field_simp [hτ_pos.ne']
  ring

private lemma sharp_drift_quad_yG_le {τ : ℕ} (hτ : 2 ≤ τ) {x y G : ℝ}
    (hx_nn : 0 ≤ x) (htau2_x : ((τ : ℝ) - 2) * x ≤ (τ : ℝ) / 2)
    (hG : 0 ≤ G) (hGy : G ≤ y) :
    ((τ : ℝ) - 1) * (τ : ℝ) / 2 * (y * G) +
      ((τ : ℝ) - 1) * (τ : ℝ) * (1 / 2 + ((τ : ℝ) - 2) / (6 * (τ : ℝ)) * x) *
        ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2) ≤
    (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * (τ : ℝ) * y ^ 2 := by
  have hτ2R : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by positivity
  have hy_nn : 0 ≤ y := hG.trans hGy
  have hw_le : 1 / 2 + ((τ : ℝ) - 2) / (6 * (τ : ℝ)) * x ≤ 7 / 12 := by
    have hdiv : ((τ : ℝ) - 2) / (6 * (τ : ℝ)) * x =
        (((τ : ℝ) - 2) * x) / (6 * (τ : ℝ)) := by ring
    rw [hdiv]
    have hle1 : (((τ : ℝ) - 2) * x) / (6 * (τ : ℝ)) ≤ ((τ : ℝ) / 2) / (6 * (τ : ℝ)) :=
      div_le_div_of_nonneg_right htau2_x (by positivity)
    have hle2 : ((τ : ℝ) / 2) / (6 * (τ : ℝ)) = 1 / 12 := by
      field_simp [hτ_pos.ne']
      norm_num
    linarith
  have h787_lt : (787 / 720 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : ((787 / 720 : ℝ) * Real.sqrt 3) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hτ1τ : 0 ≤ ((τ : ℝ) - 1) * (τ : ℝ) := by nlinarith
  have hyG_le : y * G ≤ y ^ 2 := by nlinarith
  have hG2_le : G ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hGy
  have hcomb : (3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2 ≤ (61 / 60 : ℝ) * y ^ 2 := by linarith
  have hw_nn : 0 ≤ 1 / 2 + ((τ : ℝ) - 2) / (6 * (τ : ℝ)) * x := by
    have : (0 : ℝ) ≤ (τ : ℝ) - 2 := by linarith
    positivity
  calc
    ((τ : ℝ) - 1) * (τ : ℝ) / 2 * (y * G) +
        ((τ : ℝ) - 1) * (τ : ℝ) * (1 / 2 + ((τ : ℝ) - 2) / (6 * (τ : ℝ)) * x) *
          ((3 / 5 : ℝ) * y ^ 2 + (5 / 12 : ℝ) * G ^ 2)
        ≤ ((τ : ℝ) - 1) * (τ : ℝ) / 2 * y ^ 2 +
          ((τ : ℝ) - 1) * (τ : ℝ) * (7 / 12) * ((61 / 60 : ℝ) * y ^ 2) := by
          gcongr
    _ = (787 / 720 : ℝ) * (((τ : ℝ) - 1) * (τ : ℝ) * y ^ 2) := by ring
    _ ≤ (2 / Real.sqrt 3) * (((τ : ℝ) - 1) * (τ : ℝ) * y ^ 2) :=
          mul_le_mul_of_nonneg_right h787_lt (by positivity)
    _ = (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * (τ : ℝ) * y ^ 2 := by ring

private lemma sharp_drift_sigma_q_le {τ : ℕ} (hτ : 2 ≤ τ) {x : ℝ}
    (hx_nn : 0 ≤ x) (hx_le1 : x ≤ 1) :
    (5 / 12 : ℝ) * (((τ : ℝ) - 1) +
      x / (τ : ℝ) * (((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2) +
      ((τ : ℝ) - 2) * ((τ : ℝ) - 1) * x +
      x ^ 2 / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3)) ≤
    ((τ : ℝ) - 1) * (τ : ℝ) * (1 / (2 * (τ : ℝ)) + Real.sqrt 3 * x) := by
  have hτ2R : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by positivity
  have hτ1 : 0 ≤ (τ : ℝ) - 1 := by linarith
  have hτ2_nn : 0 ≤ (τ : ℝ) - 2 := by linarith
  have hx2_le : x ^ 2 ≤ x := by nlinarith
  have hterm1 : x / (τ : ℝ) * (((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2) ≤
      ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 4 : ℝ) * x) := by
    have hle : (τ : ℝ) - 2 ≤ (τ : ℝ) ^ 2 / 2 := by nlinarith [hτ2R]
    have hid : ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 4 : ℝ) * x) =
        x / (τ : ℝ) * (((τ : ℝ) ^ 2 / 2) * ((τ : ℝ) - 1) / 2) := by
      field_simp [hτ_pos.ne']
      ring
    rw [hid]
    gcongr
  have hterm2 : ((τ : ℝ) - 2) * ((τ : ℝ) - 1) * x ≤ ((τ : ℝ) - 1) * (τ : ℝ) * x := by
    have : (τ : ℝ) - 2 ≤ (τ : ℝ) := by linarith
    nlinarith [mul_nonneg hτ1 hx_nn]
  have hterm3 : x ^ 2 / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3) ≤
      ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 3 : ℝ) * x) := by
    rcases eq_or_lt_of_le hτ with rfl | hτ3
    · norm_num; positivity
    · have hτ3R : (3 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ3
      have h1 : ((τ : ℝ) - 3) * ((τ : ℝ) - 2) ≤ (τ : ℝ) ^ 2 := by nlinarith
      have h2 : ((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3 ≤
          (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) / 3 := by gcongr
      have hid : ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 3 : ℝ) * x) =
          x / (τ : ℝ) * ((τ : ℝ) ^ 2 * ((τ : ℝ) - 1) / 3) := by
        field_simp [hτ_pos.ne']
      have hx_div : x ^ 2 / (τ : ℝ) ≤ x / (τ : ℝ) :=
        div_le_div_of_nonneg_right hx2_le hτ_pos.le
      have hrhs_nn : 0 ≤ ((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3 := by
        have : 0 ≤ (τ : ℝ) - 3 := by linarith
        positivity
      calc
        x ^ 2 / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3)
            ≤ x / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3) :=
              mul_le_mul_of_nonneg_right hx_div hrhs_nn
        _ ≤ x / (τ : ℝ) * ((τ : ℝ) ^ 2 * ((τ : ℝ) - 1) / 3) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hx_nn hτ_pos.le)
        _ = ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 3 : ℝ) * x) := hid.symm
  have h35 : (5 / 12 : ℝ) * (1 / 4 + 1 + 1 / 3 : ℝ) ≤ Real.sqrt 3 := by
    have hsq : ((5 / 12 : ℝ) * (1 / 4 + 1 + 1 / 3 : ℝ)) ^ 2 ≤ 3 := by norm_num
    exact Real.le_sqrt_of_sq_le hsq
  have h12 : (5 / 12 : ℝ) * ((τ : ℝ) - 1) =
      ((τ : ℝ) - 1) * (τ : ℝ) * ((5 / 12 : ℝ) / (τ : ℝ)) := by
    field_simp [hτ_pos.ne']
  have hmain_s : (5 / 12 : ℝ) * (((τ : ℝ) - 1) +
      x / (τ : ℝ) * (((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2) +
      ((τ : ℝ) - 2) * ((τ : ℝ) - 1) * x +
      x ^ 2 / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3)) ≤
      ((τ : ℝ) - 1) * (τ : ℝ) * ((5 / 12 : ℝ) / (τ : ℝ) +
        (5 / 12 : ℝ) * (1 / 4 + 1 + 1 / 3 : ℝ) * x) := by
    have hsum_le : (τ : ℝ) - 1 + x / (τ : ℝ) * (((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2) +
        ((τ : ℝ) - 2) * ((τ : ℝ) - 1) * x +
        x ^ 2 / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3) ≤
        ((τ : ℝ) - 1) + ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 4 : ℝ) * x) +
          ((τ : ℝ) - 1) * (τ : ℝ) * x + ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 3 : ℝ) * x) := by
      linarith [hterm1, hterm2, hterm3]
    calc
      (5 / 12 : ℝ) * (((τ : ℝ) - 1) +
          x / (τ : ℝ) * (((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 2) +
          ((τ : ℝ) - 2) * ((τ : ℝ) - 1) * x +
          x ^ 2 / (τ : ℝ) * (((τ : ℝ) - 3) * ((τ : ℝ) - 2) * ((τ : ℝ) - 1) / 3))
          ≤ (5 / 12 : ℝ) * (((τ : ℝ) - 1) + ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 4 : ℝ) * x) +
              ((τ : ℝ) - 1) * (τ : ℝ) * x +
              ((τ : ℝ) - 1) * (τ : ℝ) * ((1 / 3 : ℝ) * x)) :=
            mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = ((τ : ℝ) - 1) * (τ : ℝ) * ((5 / 12 : ℝ) / (τ : ℝ) +
            (5 / 12 : ℝ) * (1 / 4 + 1 + 1 / 3 : ℝ) * x) := by
          linarith [h12]
  have hhalf : (5 / 12 : ℝ) / (τ : ℝ) ≤ 1 / (2 * (τ : ℝ)) := by
    have : (5 / 12 : ℝ) ≤ 1 / 2 := by norm_num
    calc
      (5 / 12 : ℝ) / (τ : ℝ) ≤ (1 / 2 : ℝ) / (τ : ℝ) :=
        div_le_div_of_nonneg_right this hτ_pos.le
      _ = 1 / (2 * (τ : ℝ)) := by ring
  exact hmain_s.trans (mul_le_mul_of_nonneg_left
    (add_le_add hhalf (mul_le_mul_of_nonneg_right h35 hx_nn)) (by positivity))

/-- Core real-algebraic contraction bound closing Theorem 2 (`theorem:stochastic-local-GDA`,
`1_arxiv.tex:458`) with the exact `+ q / (2 τ)` neighborhood coefficient. -/
theorem sharp_drift_real_bound {τ : ℕ} (hτ : 1 ≤ τ) {γ L_max μ ℓ D P_ip G σ : ℝ}
    (hγ : 0 < γ) (hL : 0 ≤ L_max) (hμ : 0 < μ) (hμℓ : μ ≤ ℓ)
    (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hQSM : μ * D ^ 2 ≤ P_ip) (hSCO : G ^ 2 ≤ ℓ * P_ip)
    (hstep : γ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * L_max * Real.sqrt (kappa μ ℓ)) ≤ 1) :
    D ^ 2 - 2 * γ * (τ : ℝ) * P_ip + γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2 +
        γ ^ 2 * (τ : ℝ) * (1 + 2 * ((τ : ℝ) - 1) * ((τ : ℝ) + 1) * γ * L_max) * σ ^ 2 +
        γ * L_max * D * driftSum τ γ L_max G σ ≤
      (1 - γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D ^ 2 +
        γ ^ 2 * (τ : ℝ) *
          (1 + ((τ : ℝ) - 1) *
            ((4 + Real.sqrt 3 * qParam L_max μ ℓ) * γ * (τ : ℝ) * L_max +
              qParam L_max μ ℓ / (2 * (τ : ℝ)))) * σ ^ 2 := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le hμ hμℓ
  have hζpos : 0 < zeta τ γ L_max μ ℓ := zeta_pos hτ hγ hL hμ hℓ hstep
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    linarith
  have hstep1 : γ * ℓ * (τ : ℝ) ≤ 1 := by
    have hnn : 0 ≤ 2 * ((τ : ℝ) - 1) * L_max * Real.sqrt (kappa μ ℓ) := by positivity
    nlinarith
  have h2glt : 0 ≤ 2 - γ * ℓ * (τ : ℝ) := by linarith
  rcases Nat.eq_or_lt_of_le hτ with rfl | hτ2
  · simp only [driftSum, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, Nat.cast_one,
      sub_self, zero_mul, mul_one, zeta_def]
    have h1 : γ ^ 2 * G ^ 2 - 2 * γ * P_ip ≤ -γ * (2 - γ * ℓ) * P_ip := by
      have : γ ^ 2 * G ^ 2 ≤ γ ^ 2 * (ℓ * P_ip) := mul_le_mul_of_nonneg_left hSCO (sq_nonneg γ)
      linarith
    have h2 : -γ * (2 - γ * ℓ) * P_ip ≤ -γ * (2 - γ * ℓ) * (μ * D ^ 2) := by
      have h2nn : 0 ≤ γ * (2 - γ * ℓ) := by nlinarith
      nlinarith
    nlinarith
  rcases hL.eq_or_lt with rfl | hLpos
  · simp only [qParam_def, zero_div, mul_zero, zero_mul, add_zero, sub_zero, zeta_def]
    have h1 : γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2 - 2 * γ * (τ : ℝ) * P_ip ≤
        -γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * P_ip := by
      have : γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2 ≤ γ ^ 2 * (τ : ℝ) ^ 2 * (ℓ * P_ip) :=
        mul_le_mul_of_nonneg_left hSCO (by positivity)
      linarith
    have h2 : -γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * P_ip ≤
        -γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * (μ * D ^ 2) := by
      have hnn : 0 ≤ γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) := by positivity
      nlinarith
    nlinarith
  have hτ2R : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ2
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by positivity
  set s_lm : ℝ := Real.sqrt (ℓ * μ)
  have hslm_pos : 0 < s_lm := Real.sqrt_pos.mpr (mul_pos hℓ hμ)
  set D' : ℝ := max D (G / s_lm)
  set y : ℝ := D' * s_lm
  set x : ℝ := γ * (τ : ℝ) * L_max
  set q : ℝ := qParam L_max μ ℓ
  have hDD' : D ≤ D' := le_max_left _ _
  have hD'nn : 0 ≤ D' := hD.trans hDD'
  have hy_nonneg : 0 ≤ y := mul_nonneg hD'nn hslm_pos.le
  have hGy : G ≤ y := by
    calc
      G = (G / s_lm) * s_lm := by rw [div_mul_cancel₀ _ hslm_pos.ne']
      _ ≤ D' * s_lm := mul_le_mul_of_nonneg_right (le_max_right _ _) hslm_pos.le
  have hy2 : y ^ 2 = D' ^ 2 * (ℓ * μ) := by
    rw [show y = D' * s_lm by rfl, mul_pow, Real.sq_sqrt (mul_pos hℓ hμ).le]
  have hkappa1 : 1 ≤ kappa μ ℓ := one_le_kappa hμ hμℓ
  have hsqrt_k1 : 1 ≤ Real.sqrt (kappa μ ℓ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hkappa1
  have h2tau_lm : 2 * ((τ : ℝ) - 1) * γ * L_max ≤ 1 := by
    have hlt : 0 ≤ γ * ℓ * (τ : ℝ) := by positivity
    have h1 : 2 * ((τ : ℝ) - 1) * γ * L_max ≤
        2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ) :=
      le_mul_of_one_le_right (by positivity) hsqrt_k1
    nlinarith
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le1 : x ≤ 1 := by
    have hle : (τ : ℝ) ≤ 2 * ((τ : ℝ) - 1) := by linarith
    have hx_eq : x = γ * L_max * (τ : ℝ) := by dsimp [x]; ring
    nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hγ.le hLpos.le)]
  have htau2_x : ((τ : ℝ) - 2) * x ≤ (τ : ℝ) / 2 := by
    have h1 : (τ : ℝ) - 2 ≤ (τ : ℝ) - 1 := by linarith
    have h2 : 2 * ((τ : ℝ) - 2) * (γ * L_max) ≤ 1 := by
      have : 2 * ((τ : ℝ) - 2) * (γ * L_max) ≤ 2 * ((τ : ℝ) - 1) * (γ * L_max) := by gcongr
      linarith
    have hid : ((τ : ℝ) - 2) * x = (τ : ℝ) * (((τ : ℝ) - 2) * (γ * L_max)) := by
      dsimp [x]; ring
    nlinarith
  have hsqrt_id : Real.sqrt (kappa μ ℓ / 3) * μ = s_lm / Real.sqrt 3 := by
    have hmul : (Real.sqrt (kappa μ ℓ / 3) * μ) ^ 2 = (s_lm / Real.sqrt 3) ^ 2 := by
      dsimp [s_lm]
      rw [mul_pow, div_pow, Real.sq_sqrt (by rw [kappa_def]; positivity),
        Real.sq_sqrt (mul_pos hℓ hμ).le, Real.sq_sqrt (by norm_num), kappa_def]
      field_simp [hμ.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hmul
  have hq_id : q * y ^ 2 = L_max * s_lm * D' ^ 2 := by
    dsimp [q, y]
    rw [qParam_def, mul_pow]
    have hslm_eq : Real.sqrt (ℓ * μ) = s_lm := rfl
    rw [hslm_eq]
    field_simp [hslm_pos.ne']
  have hq_sqrt : 2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) * (γ * (τ : ℝ) * μ) *
      D' ^ 2 = (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2 := by
    calc
      2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) * (γ * (τ : ℝ) * μ) * D' ^ 2
          = 2 * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * L_max * (Real.sqrt (kappa μ ℓ / 3) * μ) *
              D' ^ 2 := by ring
      _ = 2 * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * L_max * (s_lm / Real.sqrt 3) * D' ^ 2 := by
            rw [hsqrt_id]
      _ = (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * (L_max * s_lm * D' ^ 2) := by
            ring
      _ = (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2 := by
            rw [← hq_id]; ring
  have hP_D' : μ * D' ^ 2 ≤ P_ip := by
    rcases le_total D (G / s_lm) with hle | hge
    · have hD'eq : D' = G / s_lm := max_eq_right hle
      have hmu_eq : μ * (G / s_lm) ^ 2 = G ^ 2 / ℓ := by
        dsimp [s_lm]
        rw [div_pow, Real.sq_sqrt (mul_pos hℓ hμ).le]
        field_simp [hℓ.ne', hμ.ne']
      rw [hD'eq, hmu_eq, div_le_iff₀ hℓ]
      linarith
    · have hD'eq : D' = D := max_eq_left hge
      rw [hD'eq]
      exact hQSM
  have hmain_quad : D ^ 2 - 2 * γ * (τ : ℝ) * P_ip + γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2 ≤
      (1 - γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D ^ 2 -
        (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2 := by
    have hP_quad : -2 * γ * (τ : ℝ) * P_ip + γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2 ≤
        -γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * P_ip := by
      have : γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2 ≤ γ ^ 2 * (τ : ℝ) ^ 2 * (ℓ * P_ip) :=
        mul_le_mul_of_nonneg_left hSCO (by positivity)
      linarith
    have hD'2' : -γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * P_ip ≤
        -γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * (μ * D' ^ 2) := by
      have hnn : 0 ≤ γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hP_D' hnn
      linarith
    have hDz : (γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D ^ 2 ≤
        (γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D' ^ 2 := by
      have hnn : 0 ≤ γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ := by positivity
      have hsq : D ^ 2 ≤ D' ^ 2 := sq_le_sq' (by linarith) hDD'
      exact mul_le_mul_of_nonneg_left hsq hnn
    have hsplit_c :
        γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * (μ * D' ^ 2) =
          (γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D' ^ 2 +
            2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) *
              (γ * (τ : ℝ) * μ) * D' ^ 2 := by
      rw [zeta_def]
      ring
    calc
      D ^ 2 - 2 * γ * (τ : ℝ) * P_ip + γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2
          ≤ D ^ 2 + (-γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * P_ip) := by
            linarith [hP_quad]
      _ ≤ D ^ 2 + (-γ * (τ : ℝ) * (2 - γ * ℓ * (τ : ℝ)) * (μ * D' ^ 2)) :=
            add_le_add le_rfl hD'2'
      _ = D ^ 2 - ((γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D' ^ 2 +
            2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) *
              (γ * (τ : ℝ) * μ) * D' ^ 2) := by
            rw [← hsplit_c]; ring
      _ ≤ D ^ 2 - ((γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D ^ 2 +
            2 * ((τ : ℝ) - 1) * γ * L_max * Real.sqrt (kappa μ ℓ / 3) *
              (γ * (τ : ℝ) * μ) * D' ^ 2) :=
            sub_le_sub_left (add_le_add hDz le_rfl) (D ^ 2)
      _ = (1 - γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D ^ 2 -
            (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2 := by
            rw [hq_sqrt]; ring
  have hdrift_nn : 0 ≤ driftSum τ γ L_max G σ := by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    have : 0 ≤ ∑ s ∈ Finset.Ico 1 t, driftRms γ L_max G σ s :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have : 0 ≤ driftRms γ L_max G σ t := Real.sqrt_nonneg _
    positivity
  have hD_drift : γ * L_max * D * driftSum τ γ L_max G σ ≤
      γ * q * (y * driftSum τ γ L_max G σ) := by
    have h1 : γ * L_max * D * driftSum τ γ L_max G σ ≤
        γ * L_max * D' * driftSum τ γ L_max G σ := by gcongr
    have hq_eq : q * y = L_max * D' := by
      dsimp [q, y]
      rw [qParam_def]
      have hslm_eq : Real.sqrt (ℓ * μ) = s_lm := rfl
      rw [hslm_eq]
      field_simp [hslm_pos.ne']
    exact h1.trans_eq (by rw [show γ * L_max * D' * driftSum τ γ L_max G σ =
      γ * (L_max * D') * driftSum τ γ L_max G σ by ring, ← hq_eq]; ring)
  have hy_drift := sharp_drift_sum_le hτ2 (σ := σ) hγ hLpos.le hG hy_nonneg
  have hquad_yG := sharp_drift_quad_yG_le hτ2 hx_nonneg htau2_x hG hGy
  have hsigma_q := sharp_drift_sigma_q_le hτ2 hx_nonneg hx_le1
  have hcomb_drift :
      γ * L_max * D * driftSum τ γ L_max G σ ≤
        (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2 +
          γ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) *
            (q * (Real.sqrt 3 * x + 1 / (2 * (τ : ℝ)))) * σ ^ 2 := by
    have hq_nn : 0 ≤ q := qParam_nonneg hLpos.le
    have hinner : y * driftSum τ γ L_max G σ ≤
        γ * ((2 / Real.sqrt 3) * ((τ : ℝ) - 1) * (τ : ℝ) * y ^ 2 +
          ((τ : ℝ) - 1) * (τ : ℝ) * (1 / (2 * (τ : ℝ)) + Real.sqrt 3 * x) * σ ^ 2) := by
      refine hy_drift.trans (mul_le_mul_of_nonneg_left ?_ hγ.le)
      exact add_le_add hquad_yG (mul_le_mul_of_nonneg_right hsigma_q (sq_nonneg σ))
    calc
      γ * L_max * D * driftSum τ γ L_max G σ ≤ γ * q * (y * driftSum τ γ L_max G σ) := hD_drift
      _ ≤ γ * q * (γ * ((2 / Real.sqrt 3) * ((τ : ℝ) - 1) * (τ : ℝ) * y ^ 2 +
            ((τ : ℝ) - 1) * (τ : ℝ) * (1 / (2 * (τ : ℝ)) + Real.sqrt 3 * x) * σ ^ 2)) := by
            gcongr
      _ = (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2 +
            γ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) *
              (q * (Real.sqrt 3 * x + 1 / (2 * (τ : ℝ)))) * σ ^ 2 := by ring
  have hvar_tau :
      γ ^ 2 * (τ : ℝ) * (1 + 2 * ((τ : ℝ) - 1) * ((τ : ℝ) + 1) * γ * L_max) * σ ^ 2 ≤
        γ ^ 2 * (τ : ℝ) * (1 + ((τ : ℝ) - 1) * (4 * x)) * σ ^ 2 := by
    have h2tau : ((τ : ℝ) + 1) ≤ 2 * (τ : ℝ) := by linarith
    have hx_def : 4 * x = 4 * (γ * (τ : ℝ) * L_max) := rfl
    have hle : 2 * ((τ : ℝ) - 1) * ((τ : ℝ) + 1) * γ * L_max ≤ ((τ : ℝ) - 1) * (4 * x) := by
      rw [hx_def]
      have : 2 * ((τ : ℝ) - 1) * ((τ : ℝ) + 1) * γ * L_max ≤
          2 * ((τ : ℝ) - 1) * (2 * (τ : ℝ)) * γ * L_max := by gcongr
      linarith
    gcongr
  have hsum_all :=
    add_le_add (add_le_add hmain_quad hvar_tau) hcomb_drift
  calc
    D ^ 2 - 2 * γ * (τ : ℝ) * P_ip + γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2 +
        γ ^ 2 * (τ : ℝ) * (1 + 2 * ((τ : ℝ) - 1) * ((τ : ℝ) + 1) * γ * L_max) * σ ^ 2 +
        γ * L_max * D * driftSum τ γ L_max G σ
        = (D ^ 2 - 2 * γ * (τ : ℝ) * P_ip + γ ^ 2 * (τ : ℝ) ^ 2 * G ^ 2) +
            γ ^ 2 * (τ : ℝ) * (1 + 2 * ((τ : ℝ) - 1) * ((τ : ℝ) + 1) * γ * L_max) * σ ^ 2 +
            γ * L_max * D * driftSum τ γ L_max G σ := by ring
    _ ≤ ((1 - γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D ^ 2 -
            (2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2) +
          γ ^ 2 * (τ : ℝ) * (1 + ((τ : ℝ) - 1) * (4 * x)) * σ ^ 2 +
          ((2 / Real.sqrt 3) * ((τ : ℝ) - 1) * γ ^ 2 * (τ : ℝ) * q * y ^ 2 +
            γ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) *
              (q * (Real.sqrt 3 * x + 1 / (2 * (τ : ℝ)))) * σ ^ 2) := hsum_all
    _ = (1 - γ * (τ : ℝ) * μ * zeta τ γ L_max μ ℓ) * D ^ 2 +
          γ ^ 2 * (τ : ℝ) *
            (1 + ((τ : ℝ) - 1) *
              ((4 + Real.sqrt 3 * qParam L_max μ ℓ) * γ * (τ : ℝ) * L_max +
                qParam L_max μ ℓ / (2 * (τ : ℝ)))) * σ ^ 2 := by
          dsimp [x, q]; ring

end RealSharpDrift

end Papers.arxiv_2501_08263

end
