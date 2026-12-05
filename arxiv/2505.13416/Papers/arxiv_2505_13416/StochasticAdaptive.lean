module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13416.AuxiliaryLemmas
public import Papers.arxiv_2505_13416.Examples

import all Papers.arxiv_2505_13416.Defs

/-!
# Stochastic Gluon with Adaptive Stepsizes (`theorem:2`)

This module formalizes Section D.1 (`\label{theorem:2}`, lines 935–1102) of `Gluon`
(`arXiv:2505.13416v1`) under Assumption 1 (`IsLayerwiseL0L1Smooth`) and Assumption 4
(`IsUnbiasedBoundedRelVar`), together with the two repairs to Part 2 (`Errata 3`) and a concrete
joint non-vacuity witness on a two-layer `unScion` LLM parameter space, all under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_13416.stochAdaptive_mom_eq`,
  `Papers.arxiv_2505_13416.ae_relBound_step`,
  `Papers.arxiv_2505_13416.ae_seminorm_sub_X0_bounded`: momentum collapse under `β = 0`, `a.s.`
  adapted relative-variance bound, and `a.s.` iterate boundedness.
* `Papers.arxiv_2505_13416.stochAdaptive_step_descent_ae`,
  `Papers.arxiv_2505_13416.integral_dualNorm_layerGrad_le_stoch`,
  `Papers.arxiv_2505_13416.stochAdaptive_telescoping`: per-step `a.s.` descent, expectation-norm
  inequality, tangent-line Jensen bound, and telescoping sum (`eq:artjnsd32`).
* `Papers.arxiv_2505_13416.stochAdaptive_convergence_part1`,
  `Papers.arxiv_2505_13416.stochAdaptive_convergence_part1_of_pos`: Part 1 of Theorem 7.
* `Papers.arxiv_2505_13416.stochAdaptive_convergence_part2_repaired`,
  `Papers.arxiv_2505_13416.stochAdaptive_convergence_part2_repaired_of_pos`,
  `Papers.arxiv_2505_13416.stochAdaptive_convergence_part2_ae_repaired`,
  `Papers.arxiv_2505_13416.stochAdaptive_convergence_part2_ae_repaired_of_pos`:
  expectation-restored and pathwise almost-sure repairs to Part 2 of Theorem 7.
* `Papers.arxiv_2505_13416.stochAdaptive_joint_nonvacuity`: joint non-vacuity witness on
  two-layer `UnScionLLMParamSpace`.

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`), lines 935–1102.

## Formalization Notes

* Part 2 of Theorem 7 (`arxiv.tex:951, 1092`) omits the expectation around `‖∇_i f(X^k)‖_{(i)⋆}`.
  This module provides both the expectation-restored theorem
  (`stochAdaptive_convergence_part2_repaired`) and the alternative pathwise `a.s.` repair
  (`stochAdaptive_convergence_part2_ae_repaired`).
-/

public section

namespace Papers.arxiv_2505_13416

open MeasureTheory ProbabilityTheory Optimization Set
open scoped InnerProductSpace NNReal ENNReal

/-! ### 1. Trajectory Projections, Measurability, `a.s.` Boundedness, and Integrability -/

section PrivateHelpers

variable {Ω Ξ ι : Type*} [MeasurableSpace Ξ]
  {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
  [∀ i, MeasurableSpace (S i)]
  {N : ∀ i, Seminorm ℝ (S i)} {ξ : ℕ → Ω → Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S}
  {β : ℕ → ℝ} {t : ℕ → Ω → ι → ℝ} {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}

private lemma traj_init (hX : IsStochGluonTrajectory N ξ g_stoch β t X0 M_init X M) (ω : Ω) :
    X 0 ω = X0 := hX.1 ω

private lemma traj_adapted (hX : IsStochGluonTrajectory N ξ g_stoch β t X0 M_init X M) (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}] (X k) := hX.2.1 k

private lemma traj_mom_zero (hX : IsStochGluonTrajectory N ξ g_stoch β t X0 M_init X M)
    (ω : Ω) (i : ι) :
    M 0 ω i = β 0 • M_init i + (1 - β 0) • g_stoch (ξ 0 ω) (X 0 ω) i := hX.2.2.1 ω i

private lemma traj_mom_succ (hX : IsStochGluonTrajectory N ξ g_stoch β t X0 M_init X M)
    (k : ℕ) (ω : Ω) (i : ι) :
    M (k + 1) ω i =
      β (k + 1) • M k ω i + (1 - β (k + 1)) • g_stoch (ξ (k + 1) ω) (X (k + 1) ω) i :=
  hX.2.2.2.1 k ω i

private lemma traj_step_nonneg (hX : IsStochGluonTrajectory N ξ g_stoch β t X0 M_init X M)
    (k : ℕ) (ω : Ω) (i : ι) : 0 ≤ t k ω i := (hX.2.2.2.2 k ω i).1

private lemma traj_lmo (hX : IsStochGluonTrajectory N ξ g_stoch β t X0 M_init X M)
    (k : ℕ) (ω : Ω) (i : ι) :
    IsLinearMinOracle (seminormBall (N i) (X k ω i) (t k ω i)) (M k ω i) (X (k + 1) ω i) :=
  (hX.2.2.2.2 k ω i).2

end PrivateHelpers

section PrivateRelVar

variable {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι]
  {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
  [∀ i, CompleteSpace (S i)] [∀ i, MeasurableSpace (S i)]
  {N : ∀ i, Seminorm ℝ (S i)} {D : Measure Ξ} {f : PiLp 2 S → ℝ}
  {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {ζ : ℝ}

private lemma relVar_meas (hrel : IsUnbiasedBoundedRelVar N D f g_stoch ζ) :
    Measurable (Function.uncurry g_stoch) := by
  rw [isUnbiasedBoundedRelVar_def] at hrel; exact hrel.1

private lemma relVar_zeta_nonneg (hrel : IsUnbiasedBoundedRelVar N D f g_stoch ζ) : 0 ≤ ζ := by
  rw [isUnbiasedBoundedRelVar_def] at hrel; exact hrel.2.1

private lemma relVar_zeta_lt_one (hrel : IsUnbiasedBoundedRelVar N D f g_stoch ζ) : ζ < 1 := by
  rw [isUnbiasedBoundedRelVar_def] at hrel; exact hrel.2.2.1

private lemma relVar_ae (hrel : IsUnbiasedBoundedRelVar N D f g_stoch ζ) (X : PiLp 2 S) :
    ∀ᵐ ξ ∂D, ∀ i : ι,
      dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ≤ ζ * dualNorm (N i) (g_stoch ξ X i) := by
  rw [isUnbiasedBoundedRelVar_def] at hrel; exact hrel.2.2.2.2 X

end PrivateRelVar

/-- When `β = 0`, momentum reduces to the current stochastic gradient
`M k ω i = g_stoch (ξ k ω) (X k ω) i` (`arXiv:2505.13416v1`, Theorem 7, line 936). -/
theorem stochAdaptive_mom_eq {Ω Ξ ι : Type*} [MeasurableSpace Ξ]
    {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, MeasurableSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {ξ : ℕ → Ω → Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S}
    {t : ℕ → Ω → ι → ℝ} {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch (fun _ ↦ 0) t X0 M_init X M)
    (k : ℕ) (ω : Ω) (i : ι) :
    M k ω i = g_stoch (ξ k ω) (X k ω) i := by
  cases k with
  | zero => simpa using traj_mom_zero hX ω i
  | succ k => simpa using traj_mom_succ hX k ω i

/-- Adapted almost-sure relative-variance bound at step `k`: since `X k` is
`blockSigma ξ {m | m < k}`-measurable and `ξ` is i.i.d. under `P`, `ξ k` is independent of `X k`
and `‖g_i - ∇_i f(X^k)‖_{(i)⋆} ≤ ζ ‖g_i‖_{(i)⋆}` holds `P`-almost surely. -/
theorem ae_relBound_step {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
    {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
    [∀ i, FiniteDimensional ℝ (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {ζ : ℝ}
    (hrel : IsUnbiasedBoundedRelVar N D f g_stoch ζ)
    {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
    {β : ℕ → ℝ} {t : ℕ → Ω → ι → ℝ} {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
    (hX : IsStochGluonTrajectory N ξ g_stoch β t X0 M_init X M) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ i : ι,
      dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) ≤
        ζ * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) := by
  have hg_pair : Measurable fun p : PiLp 2 S × Ξ ↦ g_stoch p.2 p.1 :=
    (relVar_meas hrel).comp measurable_swap
  have hP_meas : MeasurableSet
      {p : PiLp 2 S × Ξ | ∀ i : ι,
        dualNorm (N i) (g_stoch p.2 p.1 i - layerGrad f p.1 i) ≤
          ζ * dualNorm (N i) (g_stoch p.2 p.1 i)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hgi : Measurable fun p : PiLp 2 S × Ξ ↦ g_stoch p.2 p.1 i :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) S i).continuous.measurable.comp hg_pair
    have hgradi : Measurable fun p : PiLp 2 S × Ξ ↦ layerGrad f p.1 i :=
      (hsmooth.continuous_layerGrad hN i).measurable.comp measurable_fst
    exact measurableSet_le ((measurable_dualNorm (hN i)).comp (hgi.sub hgradi))
      (measurable_const.mul ((measurable_dualNorm (hN i)).comp hgi))
  exact ae_sample_of_blockSigma_lt hξ (traj_adapted hX k) hP_meas (relVar_ae hrel)

/-! ### 2. Scalar Ratio Convexity & Weighted Cauchy–Schwarz Helpers -/

section RatioHelpers

private noncomputable def quadRatio (a b c t : ℝ) : ℝ :=
  a * t ^ 2 / (b + c * t)

private lemma quadRatio_nonneg {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : 0 ≤ quadRatio a b c t := by
  dsimp [quadRatio]; positivity

private lemma quadRatio_mono {a b c t₁ t₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) : quadRatio a b c t₁ ≤ quadRatio a b c t₂ := by
  dsimp [quadRatio]
  by_cases hb0 : b = 0
  · subst hb0; rw [zero_add, zero_add]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have eq1 : a * t₁ ^ 2 / (c * t₁) = (a / c) * t₁ := by
        by_cases h : t₁ = 0 <;> [simp [h]; field_simp]
      have eq2 : a * t₂ ^ 2 / (c * t₂) = (a / c) * t₂ := by
        by_cases h : t₂ = 0 <;> [simp [h]; field_simp]
      rw [eq1, eq2]
      exact mul_le_mul_of_nonneg_left hle (div_nonneg ha hcpos.le)
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have ht₂ : 0 ≤ t₂ := ht₁.trans hle
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        a * t₂ ^ 2 * (b + c * t₁) - a * t₁ ^ 2 * (b + c * t₂) =
          a * (t₂ - t₁) * (b * (t₂ + t₁) + c * t₁ * t₂) := by ring
    have hnn : 0 ≤ a * (t₂ - t₁) * (b * (t₂ + t₁) + c * t₁ * t₂) :=
      mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hle)) (by positivity)
    linarith

private lemma quadRatio_strictMono {a b c t₁ t₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : 0 < b ∨ 0 < c) (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) :
    quadRatio a b c t₁ < quadRatio a b c t₂ := by
  dsimp [quadRatio]
  rcases hbc with hbpos | hcpos
  · have ht₂ : 0 ≤ t₂ := ht₁.trans hlt.le
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        a * t₂ ^ 2 * (b + c * t₁) - a * t₁ ^ 2 * (b + c * t₂) =
          a * (t₂ - t₁) * (b * (t₂ + t₁) + c * t₁ * t₂) := by ring
    have hpos : 0 < a * (t₂ - t₁) * (b * (t₂ + t₁) + c * t₁ * t₂) :=
      mul_pos (mul_pos ha (sub_pos.mpr hlt))
        (add_pos_of_pos_of_nonneg (mul_pos hbpos (by linarith)) (by positivity))
    linarith
  · by_cases hb0 : b = 0
    · subst hb0; rw [zero_add, zero_add]
      have ht₂ : 0 < t₂ := ht₁.trans_lt hlt
      have eq1 : a * t₁ ^ 2 / (c * t₁) = (a / c) * t₁ := by
        by_cases h : t₁ = 0 <;> [simp [h]; field_simp]
      have eq2 : a * t₂ ^ 2 / (c * t₂) = (a / c) * t₂ := by field_simp
      rw [eq1, eq2]; exact mul_lt_mul_of_pos_left hlt (div_pos ha hcpos)
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have ht₂ : 0 ≤ t₂ := ht₁.trans hlt.le
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff :
          a * t₂ ^ 2 * (b + c * t₁) - a * t₁ ^ 2 * (b + c * t₂) =
            a * (t₂ - t₁) * (b * (t₂ + t₁) + c * t₁ * t₂) := by ring
      have hpos : 0 < a * (t₂ - t₁) * (b * (t₂ + t₁) + c * t₁ * t₂) :=
        mul_pos (mul_pos ha (sub_pos.mpr hlt))
          (add_pos_of_pos_of_nonneg (mul_pos hbpos (by linarith)) (by positivity))
      linarith

private lemma quadRatio_tangent_le {a b c t₀ t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    quadRatio a b c t₀ + (a * t₀ * (2 * b + c * t₀) / (b + c * t₀) ^ 2) * (t - t₀) ≤
      quadRatio a b c t := by
  dsimp [quadRatio]
  by_cases hb0 : b = 0
  · subst hb0; simp only [zero_add, mul_zero]
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      by_cases ht0 : t₀ = 0
      · subst ht0; simp [div_nonneg (mul_nonneg ha (sq_nonneg t)) (mul_nonneg hcpos.le ht)]
      · rw [show a * t₀ ^ 2 / (c * t₀) + a * t₀ * (c * t₀) / (c * t₀) ^ 2 * (t - t₀) =
            (a / c) * t by field_simp; ring]
        by_cases ht_zero : t = 0
        · simp [ht_zero]
        · rw [show a * t ^ 2 / (c * t) = (a / c) * t by field_simp]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hd0 : 0 < b + c * t₀ := by positivity
    have hd : 0 < b + c * t := by positivity
    rw [← sub_nonneg]
    have hid :
        a * t ^ 2 / (b + c * t) -
            (a * t₀ ^ 2 / (b + c * t₀) +
              a * t₀ * (2 * b + c * t₀) / (b + c * t₀) ^ 2 * (t - t₀)) =
          a * b ^ 2 * (t - t₀) ^ 2 / ((b + c * t) * (b + c * t₀) ^ 2) := by
      field_simp; ring
    rw [hid]; positivity

private lemma quadRatio_jensen_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {T : Ω → ℝ} (hT_nn : ∀ ω, 0 ≤ T ω) (hT_int : Integrable T P)
    (hQ_int : Integrable (fun ω ↦ quadRatio a b c (T ω)) P) :
    quadRatio a b c (∫ ω, T ω ∂P) ≤ ∫ ω, quadRatio a b c (T ω) ∂P := by
  set t₀ : ℝ := ∫ ω, T ω ∂P
  have ht₀ : 0 ≤ t₀ := integral_nonneg hT_nn
  set s : ℝ := a * t₀ * (2 * b + c * t₀) / (b + c * t₀) ^ 2
  have hlin_int : Integrable (fun ω ↦ quadRatio a b c t₀ + s * (T ω - t₀)) P :=
    (integrable_const _).add ((hT_int.sub (integrable_const t₀)).const_mul s)
  have hmono := integral_mono hlin_int hQ_int fun ω ↦ quadRatio_tangent_le ha hb hc ht₀ (hT_nn ω)
  have hadd := integral_add (μ := P) (f := fun _ ↦ quadRatio a b c t₀)
    (g := fun ω ↦ s * (T ω - t₀)) (integrable_const _)
    ((hT_int.sub (integrable_const t₀)).const_mul s)
  have hlin_eq : ∫ ω, (quadRatio a b c t₀ + s * (T ω - t₀)) ∂P = quadRatio a b c t₀ := by
    rw [hadd, integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
      integral_sub hT_int (integrable_const t₀), integral_const, smul_eq_mul, probReal_univ,
      one_mul]
    dsimp [t₀]; ring
  linarith

private lemma quadRatio_sum_weighted_le {ι : Type*} [Fintype ι]
    {L0 w g : ι → ℝ} {a c_den : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c_den)
    (hL0 : ∀ i, 0 ≤ L0 i) (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 ≤ g i)
    (hzero : ∀ i, L0 i = 0 → c_den = 0 → g i = 0) :
    quadRatio a (2 * ∑ i : ι, L0 i * w i ^ 2) (2 * c_den) (∑ i : ι, w i * g i) ≤
      ∑ i : ι, quadRatio a (2 * L0 i) (2 * c_den * (w i)⁻¹) (g i) := by
  classical
  by_cases hsum0 : ∑ i : ι, w i * g i = 0
  · rw [hsum0]
    simp only [quadRatio, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div]
    exact Finset.sum_nonneg fun i _ ↦
      quadRatio_nonneg ha (mul_nonneg zero_le_two (hL0 i))
        (mul_nonneg (mul_nonneg zero_le_two hc) (inv_nonneg.mpr (hw i).le)) (hg i)
  · have hsum_pos : 0 < ∑ i : ι, w i * g i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (hg i)) (Ne.symm hsum0)
    let z : ι → ℝ := fun i ↦ 2 * L0 i + 2 * c_den * (w i)⁻¹ * g i
    let Ipos : Finset ι := Finset.univ.filter (fun i ↦ 0 < z i)
    have hnot : ∀ i, i ∉ Ipos → L0 i = 0 ∧ g i = 0 := fun i hi ↦ by
      have hle : z i ≤ 0 := by simpa [Ipos] using hi
      have hz_nn : 0 ≤ z i := by
        dsimp [z]; have := hL0 i; have := (hw i).le; have := hg i; positivity
      have hz0 : z i = 0 := le_antisymm hle hz_nn
      have hL0i : L0 i = 0 := by
        have h1 : 0 ≤ 2 * c_den * (w i)⁻¹ * g i :=
          mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (hw i).le)) (hg i)
        have := hL0 i; dsimp [z] at hz0; linarith
      have hgi : g i = 0 := by
        by_contra hne
        have h2 : 2 * c_den * (w i)⁻¹ * g i = 0 := by dsimp [z] at hz0; linarith [hL0i]
        rcases mul_eq_zero.mp h2 with h2a | h2b
        · rcases mul_eq_zero.mp h2a with h2a1 | hwinv
          · have hc0 : c_den = 0 := by linarith
            exact hne (hzero i hL0i hc0)
          · exact (inv_ne_zero (hw i).ne') hwinv
        · exact hne h2b
      exact ⟨hL0i, hgi⟩
    have hsum_L0 : ∑ i ∈ Ipos, L0 i * w i ^ 2 = ∑ i : ι, L0 i * w i ^ 2 :=
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [(hnot i hi).1]
    have hsum_w : ∑ i ∈ Ipos, w i * g i = ∑ i : ι, w i * g i :=
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [(hnot i hi).2]
    have hsum_q :
        ∑ i ∈ Ipos, quadRatio a (2 * L0 i) (2 * c_den * (w i)⁻¹) (g i) =
          ∑ i : ι, quadRatio a (2 * L0 i) (2 * c_den * (w i)⁻¹) (g i) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        simp [quadRatio, (hnot i hi).2]
    have hz_pos : ∀ i ∈ Ipos, 0 < z i := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hIpos_ne : Ipos.Nonempty := by
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hsum_w; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ipos
      (fun i ↦ Real.sqrt a * g i / Real.sqrt (z i)) (fun i ↦ Real.sqrt (z i) * w i)
    have hrew1 : (∑ i ∈ Ipos, (Real.sqrt a * g i / Real.sqrt (z i)) * (Real.sqrt (z i) * w i)) =
        Real.sqrt a * ∑ i : ι, w i * g i := by
      rw [← hsum_w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsq : Real.sqrt (z i) ≠ 0 := (Real.sqrt_pos.mpr (hz_pos i hi)).ne'
      field_simp
    have hrew2 : (∑ i ∈ Ipos, (Real.sqrt a * g i / Real.sqrt (z i)) ^ 2) =
        ∑ i : ι, quadRatio a (2 * L0 i) (2 * c_den * (w i)⁻¹) (g i) := by
      rw [← hsum_q]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [quadRatio]; rw [div_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt (hz_pos i hi).le]
    have hrew3 : (∑ i ∈ Ipos, (Real.sqrt (z i) * w i) ^ 2) =
        2 * ∑ i : ι, L0 i * w i ^ 2 + 2 * c_den * ∑ i : ι, w i * g i := by
      rw [← hsum_L0, ← hsum_w, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hz_pos i hi).le]
      have hwne : w i ≠ 0 := (hw i).ne'
      dsimp [z]; field_simp
    rw [hrew1, hrew2, hrew3, mul_pow, Real.sq_sqrt ha] at hcs
    have hden_pos : 0 < 2 * ∑ i : ι, L0 i * w i ^ 2 + 2 * c_den * ∑ i : ι, w i * g i := by
      rw [← hrew3]
      exact Finset.sum_pos
        (fun i hi ↦ sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr (hz_pos i hi)) (hw i))) hIpos_ne
    dsimp [quadRatio]
    exact (div_le_iff₀ hden_pos).mpr hcs

private lemma telescoping_to_rate {K : ℕ} (hK : 1 ≤ K) {a b c τ Δ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 0 < b ∨ 0 < c) (hτ : 0 < τ)
    {S : ℕ → ℝ} (htel : ∑ k ∈ Finset.range K, quadRatio a b c (S k) ≤ Δ)
    (hK_ge : b * Δ / (a * τ ^ 2) + c * Δ / (a * τ) ≤ (K : ℝ)) :
    ∃ k < K, S k ≤ τ := by
  by_contra! hgt
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK⟩
  have hlt_sum : ∑ _k ∈ Finset.range K, quadRatio a b c τ <
      ∑ k ∈ Finset.range K, quadRatio a b c (S k) :=
    Finset.sum_lt_sum_of_nonempty hne fun k hk ↦
      quadRatio_strictMono ha hb hc hbc hτ.le (hgt k (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt_sum
  have hden : 0 < b + c * τ := by
    rcases hbc with hbp | hcp
    · positivity
    · have : 0 < c * τ := mul_pos hcp hτ; linarith
  have hq_pos : 0 < quadRatio a b c τ := div_pos (mul_pos ha (sq_pos_of_pos hτ)) hden
  have hlt_div : (K : ℝ) < Δ / quadRatio a b c τ :=
    (lt_div_iff₀ hq_pos).mpr (hlt_sum.trans_le htel)
  have hdiv_eq : Δ / quadRatio a b c τ = b * Δ / (a * τ ^ 2) + c * Δ / (a * τ) := by
    dsimp [quadRatio]; have := hden.ne'; have := ha.ne'; have := hτ.ne'; field_simp
  linarith

end RatioHelpers

/-! ### 3. Boundedness, Integrability, Descent, Telescoping & Theorem 7 -/

section StochAdaptiveCore

variable {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
  {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
  [∀ i, FiniteDimensional ℝ (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
  {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
  {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
  {D : Measure Ξ} {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {ζ : ℝ}
  (hrel : IsUnbiasedBoundedRelVar N D f g_stoch ζ)
  {ξ : ℕ → Ω → Ξ} {P : Measure Ω} (hξ : IsIIDSample ξ D P)
  {X0 M_init : PiLp 2 S} {X M : ℕ → Ω → PiLp 2 S}
  (hX : IsStochGluonTrajectory N ξ g_stoch (fun _ ↦ 0)
    (fun k ω i ↦ stochAdaptiveStepsize N L0 L1 ζ (g_stoch (ξ k ω) (X k ω)) i) X0 M_init X M)

include hN hsmooth hrel hξ hX

omit [∀ i, BorelSpace (S i)] hN hsmooth in
private lemma measurable_stochGrad_traj (k : ℕ) :
    Measurable (fun ω ↦ g_stoch (ξ k ω) (X k ω)) :=
  (relVar_meas hrel).comp
    ((hξ.measurable k).prodMk (measurable_of_blockSigma_lt hξ (traj_adapted hX k)))

/-- Almost-sure boundedness of iterates `X k` around `X0` under the adaptive stepsize rule. -/
theorem ae_seminorm_sub_X0_bounded :
    ∀ k : ℕ, ∃ R : ι → ℝ, (∀ i, 0 ≤ R i) ∧ ∀ᵐ ω ∂P, ∀ i : ι, N i (X k ω i - X0 i) ≤ R i := by
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hζ1 : ζ < 1 := relVar_zeta_lt_one hrel
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, Filter.Eventually.of_forall fun ω i ↦ ?_⟩
    rw [traj_init hX ω, sub_self, map_zero]
  | succ k ih =>
    rcases ih with ⟨R, hR_nn, hR_ae⟩
    let G : ι → ℝ := fun i ↦
      dualNorm (N i) (layerGrad f X0 i) +
        (L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i)) * R i
    have hG_nn : ∀ i, 0 ≤ G i := fun i ↦ by
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f X0 i)
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i; have := hR_nn i
      dsimp [G]; positivity
    let stepBound : ι → ℝ := fun i ↦
      if 0 < L1 i then (1 - ζ) / ((1 + ζ) * L1 i)
      else if 0 < L0 i then G i / L0 i else 0
    have hstep_nn : ∀ i, 0 ≤ stepBound i := fun i ↦ by
      dsimp [stepBound]
      split_ifs with h1 h0
      · exact div_nonneg (sub_nonneg.mpr hζ1.le) (mul_nonneg (by linarith) h1.le)
      · exact div_nonneg (hG_nn i) h0.le
      · exact le_rfl
    refine ⟨fun i ↦ stepBound i + R i, fun i ↦ add_nonneg (hstep_nn i) (hR_nn i), ?_⟩
    filter_upwards [hR_ae, ae_relBound_step hN hsmooth hrel hξ hX k] with ω hωR hωrel i
    have hgrad_le : dualNorm (N i) (layerGrad f (X k ω) i) ≤ G i := by
      have hgr := hsmooth.dualNorm_layerGrad_le hN i X0 (X k ω)
      have hNsym : N i (X0 i - X k ω i) = N i (X k ω i - X0 i) := by
        rw [← neg_sub (X k ω i) (X0 i), map_neg_eq_map]
      have hcoeff : 0 ≤ L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i) := by
        have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
        have := dualNorm_nonneg (N i) (hN i) (layerGrad f X0 i); positivity
      rw [hNsym] at hgr
      exact hgr.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hωR i) hcoeff) _)
    have ht_le :
        stochAdaptiveStepsize N L0 L1 ζ (g_stoch (ξ k ω) (X k ω)) i ≤ stepBound i := by
      rw [stochAdaptiveStepsize_def]
      set gNorm := dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)
      have hgNorm_nn : 0 ≤ gNorm := dualNorm_nonneg (N i) (hN i) _
      dsimp [stepBound]
      split_ifs with h1 h0
      · by_cases hg0 : gNorm = 0
        · rw [hg0, mul_zero, zero_div]
          exact div_nonneg (sub_nonneg.mpr hζ1.le) (mul_nonneg (by linarith) h1.le)
        · have hgpos : 0 < gNorm := lt_of_le_of_ne hgNorm_nn (Ne.symm hg0)
          have hden_pos : 0 < (1 + ζ) * L1 i * gNorm := mul_pos (mul_pos (by linarith) h1) hgpos
          have hdiv := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hζ1.le) hgNorm_nn)
            hden_pos (le_add_of_nonneg_left (hsmooth.L0_nonneg i))
          refine hdiv.trans_eq ?_
          have := h1.ne'; have : 1 + ζ ≠ 0 := by linarith
          field_simp
      · have hL1_eq : L1 i = 0 := le_antisymm (not_lt.mp h1) (hsmooth.L1_nonneg i)
        rw [hL1_eq, mul_zero, zero_mul, add_zero]
        exact div_le_div_of_nonneg_right
          ((dualNorm_rel_bounds_of_sub_le (hN i) (hωrel i)).1.trans hgrad_le) h0.le
      · have hL1_eq : L1 i = 0 := le_antisymm (not_lt.mp h1) (hsmooth.L1_nonneg i)
        have hL0_eq : L0 i = 0 := le_antisymm (not_lt.mp h0) (hsmooth.L0_nonneg i)
        simp [hL1_eq, hL0_eq]
    have hball : N i (X (k + 1) ω i - X k ω i) ≤
        stochAdaptiveStepsize N L0 L1 ζ (g_stoch (ξ k ω) (X k ω)) i :=
      mem_seminormBall_iff.mp (traj_lmo hX k ω i).mem
    have htri : N i (X (k + 1) ω i - X0 i) ≤
        N i (X (k + 1) ω i - X k ω i) + N i (X k ω i - X0 i) := by
      have hsub : X (k + 1) ω i - X0 i = (X (k + 1) ω i - X k ω i) + (X k ω i - X0 i) := by abel
      rw [hsub]; exact map_add_le_add (N i) _ _
    linarith [hωR i]

private lemma ae_dualNorm_layerGrad_bounded (k : ℕ) (i : ι) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᵐ ω ∂P, dualNorm (N i) (layerGrad f (X k ω) i) ≤ G := by
  obtain ⟨R, hR_nn, hR_ae⟩ := ae_seminorm_sub_X0_bounded hN hsmooth hrel hξ hX k
  refine ⟨dualNorm (N i) (layerGrad f X0 i) +
      (L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i)) * R i, ?_, ?_⟩
  · have := dualNorm_nonneg (N i) (hN i) (layerGrad f X0 i)
    have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i; have := hR_nn i; positivity
  · filter_upwards [hR_ae] with ω hω
    have hgr := hsmooth.dualNorm_layerGrad_le hN i X0 (X k ω)
    have hNsym : N i (X0 i - X k ω i) = N i (X k ω i - X0 i) := by
      rw [← neg_sub (X k ω i) (X0 i), map_neg_eq_map]
    have hcoeff : 0 ≤ L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i) := by
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f X0 i); positivity
    rw [hNsym] at hgr
    exact hgr.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hω i) hcoeff) _)

private lemma ae_dualNorm_stochGrad_bounded (k : ℕ) (i : ι) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂P, dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ≤ B := by
  obtain ⟨G, hG_nn, hG_ae⟩ := ae_dualNorm_layerGrad_bounded hN hsmooth hrel hξ hX k i
  have hζ1 : 0 < 1 - ζ := sub_pos.mpr (relVar_zeta_lt_one hrel)
  refine ⟨(1 - ζ)⁻¹ * G, mul_nonneg (inv_nonneg.mpr hζ1.le) hG_nn, ?_⟩
  filter_upwards [hG_ae, ae_relBound_step hN hsmooth hrel hξ hX k] with ω hωG hωrel
  exact (le_inv_mul_iff₀ hζ1).mpr ((dualNorm_rel_bounds_of_sub_le (hN i) (hωrel i)).1.trans hωG)

/-- Integrability of `ω ↦ f (X k ω)` along the adaptive Stochastic Gluon trajectory. -/
theorem integrable_apply_traj (k : ℕ) : Integrable (fun ω ↦ f (X k ω)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨R, _, hR_ae⟩ := ae_seminorm_sub_X0_bounded hN hsmooth hrel hξ hX k
  let Dnorm : ℝ := Real.sqrt (∑ i : ι, (euclidSupOnPrimalUnit (N i) * R i) ^ 2)
  let C : ℝ := |f X0| + ‖gradient f X0‖ * Dnorm +
    (∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i)) / 2 *
      primalSupOnEuclidUnit (N i) ^ 2) * Dnorm ^ 2
  have hcoef_nn : 0 ≤ ∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X0 i)) / 2 *
      primalSupOnEuclidUnit (N i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f X0 i); positivity
  have hmeas : Measurable (fun ω ↦ f (X k ω)) :=
    hsmooth.differentiable.continuous.measurable.comp
      (measurable_of_blockSigma_lt hξ (traj_adapted hX k))
  refine Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable ?_
  filter_upwards [hR_ae] with ω hω
  have hnorm_le : ‖X k ω - X0‖ ≤ Dnorm := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcomp : ‖(X k ω - X0) i‖ ≤ euclidSupOnPrimalUnit (N i) * R i :=
      (norm_le_euclidSupOnPrimalUnit_mul_seminorm (hN i) (X k ω i - X0 i)).trans
        (mul_le_mul_of_nonneg_left (hω i) (euclidSupOnPrimalUnit_nonneg (hN i)))
    exact pow_le_pow_left₀ (norm_nonneg _) hcomp 2
  have hgrowth := abs_apply_le hN hsmooth X0 (X k ω)
  have h1 := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg (gradient f X0))
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hcoef_nn
  rw [Real.norm_eq_abs]; linarith

/-- Integrability of `ω ↦ dualNorm (N i) (layerGrad f (X k ω) i)`. -/
theorem integrable_dualNorm_layerGrad (k : ℕ) (i : ι) :
    Integrable (fun ω ↦ dualNorm (N i) (layerGrad f (X k ω) i)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨G, _, hG_ae⟩ := ae_dualNorm_layerGrad_bounded hN hsmooth hrel hξ hX k i
  have hmeas : Measurable (fun ω ↦ dualNorm (N i) (layerGrad f (X k ω) i)) :=
    (measurable_dualNorm (hN i)).comp ((hsmooth.continuous_layerGrad hN i).measurable.comp
      (measurable_of_blockSigma_lt hξ (traj_adapted hX k)))
  refine Integrable.mono' (integrable_const G) hmeas.aestronglyMeasurable ?_
  filter_upwards [hG_ae] with ω hω
  rwa [Real.norm_of_nonneg (dualNorm_nonneg (N i) (hN i) _)]

/-- Integrability of `ω ↦ dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)`. -/
theorem integrable_dualNorm_stochGrad (k : ℕ) (i : ι) :
    Integrable (fun ω ↦ dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)) P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨B, _, hB_ae⟩ := ae_dualNorm_stochGrad_bounded hN hsmooth hrel hξ hX k i
  have hmeas : Measurable (fun ω ↦ dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)) :=
    (measurable_dualNorm (hN i)).comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) S i).continuous.measurable.comp
        (measurable_stochGrad_traj hrel hξ hX k))
  refine Integrable.mono' (integrable_const B) hmeas.aestronglyMeasurable ?_
  filter_upwards [hB_ae] with ω hω
  rwa [Real.norm_of_nonneg (dualNorm_nonneg (N i) (hN i) _)]

/-- Integrability of `ω ↦ φ_i(‖g_stoch (ξ k ω) (X k ω) i‖_{(i)⋆})`. -/
theorem integrable_stochAdaptive_phi (k : ℕ) (i : ι) :
    Integrable
      (fun ω ↦
        ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
          (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))))
      P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  obtain ⟨B, _, hB_ae⟩ := ae_dualNorm_stochGrad_bounded hN hsmooth hrel hξ hX k i
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have h1ζ : 0 ≤ 1 + ζ := by linarith
  have hc_nn : 0 ≤ 2 * (1 + ζ) * L1 i :=
    mul_nonneg (mul_nonneg zero_le_two h1ζ) (hsmooth.L1_nonneg i)
  have hgNorm_meas : Measurable (fun ω ↦ dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)) :=
    (measurable_dualNorm (hN i)).comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) S i).continuous.measurable.comp
        (measurable_stochGrad_traj hrel hξ hX k))
  have hmeas : Measurable fun ω ↦
      ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
        (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) :=
    (measurable_const.mul (hgNorm_meas.pow_const 2)).div
      (measurable_const.mul (measurable_const.add (measurable_const.mul hgNorm_meas)))
  let C : ℝ := quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * L1 i) B
  refine Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable ?_
  filter_upwards [hB_ae] with ω hω
  set gNorm := dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)
  have hg_nn : 0 ≤ gNorm := dualNorm_nonneg (N i) (hN i) _
  have hmono : quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * L1 i) gNorm ≤ C :=
    quadRatio_mono (sq_nonneg _) (mul_nonneg zero_le_two (hsmooth.L0_nonneg i)) hc_nn hg_nn hω
  have hval :
      ((1 - ζ) ^ 2 * gNorm ^ 2) / (2 * (L0 i + (1 + ζ) * L1 i * gNorm)) =
        quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * L1 i) gNorm := by
    dsimp [quadRatio]; ring_nf
  have hnn : 0 ≤ ((1 - ζ) ^ 2 * gNorm ^ 2) / (2 * (L0 i + (1 + ζ) * L1 i * gNorm)) := by
    rw [hval]
    exact quadRatio_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hsmooth.L0_nonneg i)) hc_nn hg_nn
  rw [Real.norm_of_nonneg hnn, hval]; exact hmono

/-- **Per-step almost-sure descent** (`arXiv:2505.13416v1`, proof of Theorem 7, line 1005). -/
theorem stochAdaptive_step_descent_ae (k : ℕ) :
    ∀ᵐ ω ∂P,
      f (X (k + 1) ω) ≤
        f (X k ω) -
          ∑ i : ι,
            ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
              (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) := by
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  filter_upwards [ae_relBound_step hN hsmooth hrel hξ hX k] with ω hωrel
  have hdesc := apply_le_add_inner_gradient_add_sum hN hsmooth (X k ω) (X (k + 1) ω)
  have hinner_split :
      ⟪gradient f (X k ω), X (k + 1) ω - X k ω⟫_ℝ =
        ∑ i : ι,
          (⟪g_stoch (ξ k ω) (X k ω) i, X (k + 1) ω i - X k ω i⟫_ℝ +
            ⟪layerGrad f (X k ω) i - g_stoch (ξ k ω) (X k ω) i,
              X (k + 1) ω i - X k ω i⟫_ℝ) := by
    rw [inner_gradient_eq_sum_layerGrad]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, ← inner_add_left, add_sub_cancel]
  have hterm : ∀ i : ι,
      ⟪g_stoch (ξ k ω) (X k ω) i, X (k + 1) ω i - X k ω i⟫_ℝ +
          ⟪layerGrad f (X k ω) i - g_stoch (ξ k ω) (X k ω) i,
            X (k + 1) ω i - X k ω i⟫_ℝ +
          (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k ω) i)) / 2 *
            N i (X k ω i - X (k + 1) ω i) ^ 2 ≤
        -(((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
          (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)))) := by
    intro i
    set g := g_stoch (ξ k ω) (X k ω) i
    set t := stochAdaptiveStepsize N L0 L1 ζ (g_stoch (ξ k ω) (X k ω)) i
    have ht_nn : 0 ≤ t := traj_step_nonneg hX k ω i
    have hlmo : IsLinearMinOracle (seminormBall (N i) (X k ω i) t) g (X (k + 1) ω i) := by
      simpa [g, stochAdaptive_mom_eq hX k ω i] using traj_lmo hX k ω i
    have hinner1 : ⟪g, X (k + 1) ω i - X k ω i⟫_ℝ = -t * dualNorm (N i) g :=
      inner_sub_eq_neg_mul_dualNorm (hN i) ht_nn hlmo
    have hball : N i (X (k + 1) ω i - X k ω i) ≤ t := mem_seminormBall_iff.mp hlmo.mem
    have hball_rev : N i (X k ω i - X (k + 1) ω i) ≤ t := by
      rwa [← neg_sub (X (k + 1) ω i) (X k ω i), map_neg_eq_map]
    have hinner2 :
        ⟪layerGrad f (X k ω) i - g, X (k + 1) ω i - X k ω i⟫_ℝ ≤ t * (ζ * dualNorm (N i) g) := by
      have hcs := inner_le_dualNorm_mul (hN i) (layerGrad f (X k ω) i - g)
        (X (k + 1) ω i - X k ω i)
      rw [← neg_sub g (layerGrad f (X k ω) i), dualNorm_neg] at hcs
      have h1 := mul_le_mul (hωrel i) hball (apply_nonneg (N i) _)
        (mul_nonneg hζ0 (dualNorm_nonneg (N i) (hN i) g))
      have hcs' : ⟪layerGrad f (X k ω) i - g, X (k + 1) ω i - X k ω i⟫_ℝ ≤
          dualNorm (N i) (g - layerGrad f (X k ω) i) * N i (X (k + 1) ω i - X k ω i) := by
        simpa [inner_neg_left, neg_sub] using hcs
      linarith [show ζ * dualNorm (N i) g * t = t * (ζ * dualNorm (N i) g) by ring]
    have hgrad_hi : dualNorm (N i) (layerGrad f (X k ω) i) ≤ (1 + ζ) * dualNorm (N i) g :=
      (dualNorm_rel_bounds_of_sub_le (hN i) (hωrel i)).2
    have hsq_le : N i (X k ω i - X (k + 1) ω i) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg (N i) _) hball_rev 2
    have hcoeff_le :
        (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k ω) i)) / 2 ≤
          (L0 i + (1 + ζ) * L1 i * dualNorm (N i) g) / 2 := by
      have hL1 := hsmooth.L1_nonneg i; nlinarith
    have hquad_step :
        -(t * dualNorm (N i) g) + t * (ζ * dualNorm (N i) g) +
            (L0 i + (1 + ζ) * L1 i * dualNorm (N i) g) / 2 * t ^ 2 =
          -(((1 - ζ) ^ 2 * dualNorm (N i) g ^ 2) /
            (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) g))) := by
      dsimp [t]; rw [stochAdaptiveStepsize_def]
      set gNorm := dualNorm (N i) g
      set Dden := L0 i + (1 + ζ) * L1 i * gNorm
      by_cases hD0 : Dden = 0 <;> [simp [hD0]; (field_simp; ring)]
    have hquad_le := mul_le_mul hcoeff_le hsq_le (sq_nonneg _)
      (by have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
          have := dualNorm_nonneg (N i) (hN i) g; positivity)
    linarith
  have hsum_le :
      ⟪gradient f (X k ω), X (k + 1) ω - X k ω⟫_ℝ +
          ∑ i : ι,
            (L0 i + L1 i * dualNorm (N i) (layerGrad f (X k ω) i)) / 2 *
              N i (X k ω i - X (k + 1) ω i) ^ 2 ≤
        -∑ i : ι,
          ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
            (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) := by
    rw [hinner_split, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  linarith

/-- **Expected gradient dual-norm bound** (`arXiv:2505.13416v1`, lines 1020–1025):
`𝔼[‖∇_i f(X^k)‖_{(i)⋆}] ≤ 𝔼[‖∇_i f_{ξ^k}(X^k)‖_{(i)⋆}]`. -/
theorem integral_dualNorm_layerGrad_le_stoch (k : ℕ) (i : ι) :
    ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤
      ∫ ω, dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ∂P := by
  let z : PiLp 2 S → S i := fun u ↦ canonicalUnitBallLMO (N i) (hN i) (-layerGrad f u i)
  have hz_mem : ∀ u, z u ∈ seminormBall (N i) 0 1 := fun u ↦
    (canonicalUnitBallLMO_isLinearMinOracle (hN i) (-layerGrad f u i)).mem
  have hz_eq : ∀ u, ⟪layerGrad f u i, z u⟫_ℝ = dualNorm (N i) (layerGrad f u i) := fun u ↦ by
    have h := (isLinearMinOracle_unitBall_iff (hN i)).mp
      (canonicalUnitBallLMO_isLinearMinOracle (hN i) (-layerGrad f u i))
    rw [inner_neg_left, dualNorm_neg] at h; linarith [h.2]
  let Φ : PiLp 2 S × Ξ → ℝ := fun p ↦ ⟪g_stoch p.2 p.1 i, z p.1⟫_ℝ
  have hg_pair : Measurable fun p : PiLp 2 S × Ξ ↦ g_stoch p.2 p.1 i :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) S i).continuous.measurable.comp
      ((relVar_meas hrel).comp measurable_swap)
  have hz_meas : Measurable fun p : PiLp 2 S × Ξ ↦ z p.1 :=
    (measurable_canonicalUnitBallLMO (hN i)).comp
      (((hsmooth.continuous_layerGrad hN i).measurable.neg).comp measurable_fst)
  have hΦ_meas : Measurable Φ := continuous_inner.measurable.comp (hg_pair.prodMk hz_meas)
  have hΦ_int : Integrable (fun ω ↦ Φ (X k ω, ξ k ω)) P := by
    refine Integrable.mono' (integrable_dualNorm_stochGrad hN hsmooth hrel hξ hX k i) ?_ ?_
    · exact (hΦ_meas.comp ((measurable_of_blockSigma_lt hξ (traj_adapted hX k)).prodMk
        (hξ.measurable k))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hcs := abs_inner_le_dualNorm_mul (hN i) (g_stoch (ξ k ω) (X k ω) i) (z (X k ω))
      have hzm : N i (z (X k ω)) ≤ 1 := mem_seminormBall_zero_iff.mp (hz_mem (X k ω))
      exact hcs.trans (mul_le_of_le_one_right (dualNorm_nonneg (N i) (hN i) _) hzm)
  have hfub := integral_sample_of_blockSigma_lt hξ (traj_adapted hX k) hΦ_meas.aestronglyMeasurable
    hΦ_int
  have hinner_id :
      (∫ ω, (∫ x, Φ (X k ω, x) ∂D) ∂P) = ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hlayer := hrel.integral_layer_eq (X k ω) i
    let ℓ : S i →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (S i) (z (X k ω))
    have hcomm := ℓ.integral_comp_comm hlayer.1
    have hℓ_apply : ∀ v : S i, ℓ v = ⟪v, z (X k ω)⟫_ℝ := fun v ↦ by
      simp [ℓ, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simp only [Φ]
    calc
      ∫ x, ⟪g_stoch x (X k ω) i, z (X k ω)⟫_ℝ ∂D
          = ∫ x, ℓ (g_stoch x (X k ω) i) ∂D := by simp_rw [hℓ_apply]
      _ = ℓ (∫ x, g_stoch x (X k ω) i ∂D) := hcomm
      _ = ⟪layerGrad f (X k ω) i, z (X k ω)⟫_ℝ := by rw [hℓ_apply, hlayer.2]
      _ = dualNorm (N i) (layerGrad f (X k ω) i) := hz_eq (X k ω)
  have hmono : (∫ ω, Φ (X k ω, ξ k ω) ∂P) ≤
      ∫ ω, dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ∂P :=
    integral_mono hΦ_int (integrable_dualNorm_stochGrad hN hsmooth hrel hξ hX k i) fun ω ↦
      inner_le_dualNorm_of_mem_unitBall (hN i) _ (hz_mem (X k ω))
  linarith

/-- **Telescoping inequality (`eq:artjnsd32`, lines 1034–1038)**:
`∑_{k=0}^{K-1} ∑_{i=1}^p φ_i(𝔼[‖∇_i f(X^k)‖_{(i)⋆}]) ≤ f(X⁰) - inf f = Δ⁰`. -/
theorem stochAdaptive_telescoping (hbdd : BddBelow (Set.range f)) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ i : ι,
      ((1 - ζ) ^ 2 * (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ^ 2) /
        (2 * (L0 i + (1 + ζ) * L1 i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) ≤
      initSuboptimality f X0 := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hstep : ∀ k : ℕ,
      ∑ i : ι,
          ((1 - ζ) ^ 2 * (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ^ 2) /
            (2 * (L0 i + (1 + ζ) * L1 i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) ≤
        ∫ ω, f (X k ω) ∂P - ∫ ω, f (X (k + 1) ω) ∂P := by
    intro k
    have hlayer_le : ∀ i : ι,
        ((1 - ζ) ^ 2 * (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ^ 2) /
            (2 * (L0 i + (1 + ζ) * L1 i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) ≤
          ∫ ω,
            ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
              (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) ∂P := by
      intro i
      have ha : 0 ≤ (1 - ζ) ^ 2 := sq_nonneg _
      have hb : 0 ≤ 2 * L0 i := mul_nonneg zero_le_two (hsmooth.L0_nonneg i)
      have hc : 0 ≤ 2 * (1 + ζ) * L1 i :=
        mul_nonneg (mul_nonneg zero_le_two (by linarith)) (hsmooth.L1_nonneg i)
      have hLHS_nn : 0 ≤ ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P :=
        integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _
      have hmono := quadRatio_mono ha hb hc hLHS_nn
        (integral_dualNorm_layerGrad_le_stoch hN hsmooth hrel hξ hX k i)
      have hq1 :
          quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * L1 i)
              (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) =
            ((1 - ζ) ^ 2 * (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ^ 2) /
              (2 * (L0 i + (1 + ζ) * L1 i *
                ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) := by
        dsimp [quadRatio]; ring_nf
      have hq2 :
          (fun ω ↦ quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * L1 i)
              (dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) =
            fun ω ↦
              ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
                (2 * (L0 i + (1 + ζ) * L1 i *
                  dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) := by
        ext ω; dsimp [quadRatio]; ring_nf
      have hjens := quadRatio_jensen_integral ha hb hc
        (fun ω ↦ dualNorm_nonneg (N i) (hN i) (g_stoch (ξ k ω) (X k ω) i))
        (integrable_dualNorm_stochGrad hN hsmooth hrel hξ hX k i)
        (hq2 ▸ integrable_stochAdaptive_phi hN hsmooth hrel hξ hX k i)
      rw [← hq1]; rw [hq2] at hjens
      exact hmono.trans hjens
    have hsum_phi_int :
        Integrable
          (fun ω ↦ ∑ i : ι,
            ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
              (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))))
          P :=
      integrable_finsetSum _ fun i _ ↦ integrable_stochAdaptive_phi hN hsmooth hrel hξ hX k i
    have hdiff_int : Integrable (fun ω ↦ f (X k ω) - f (X (k + 1) ω)) P :=
      (integrable_apply_traj hN hsmooth hrel hξ hX k).sub
        (integrable_apply_traj hN hsmooth hrel hξ hX (k + 1))
    have hae_le :
        ∀ᵐ ω ∂P,
          (∑ i : ι,
            ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
              (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)))) ≤
            f (X k ω) - f (X (k + 1) ω) := by
      filter_upwards [stochAdaptive_step_descent_ae hN hsmooth hrel hξ hX k] with ω hω
      linarith
    have hint_mono := integral_mono_ae hsum_phi_int hdiff_int hae_le
    have hsum_outer := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlayer_le i
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_stochAdaptive_phi hN hsmooth hrel hξ hX k i] at hsum_outer
    rw [integral_sub (integrable_apply_traj hN hsmooth hrel hξ hX k)
      (integrable_apply_traj hN hsmooth hrel hξ hX (k + 1))] at hint_mono
    exact hsum_outer.trans hint_mono
  have htel :
      ∑ k ∈ Finset.range K,
          ∑ i : ι,
            ((1 - ζ) ^ 2 * (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ^ 2) /
              (2 * (L0 i + (1 + ζ) * L1 i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) ≤
        ∫ ω, f (X 0 ω) ∂P - ∫ ω, f (X K ω) ∂P :=
    (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq
      (Finset.sum_range_sub' (fun k ↦ ∫ ω, f (X k ω) ∂P) K)
  have hX0_eq : ∫ ω, f (X 0 ω) ∂P = f X0 := by
    have hfun : (fun ω ↦ f (X 0 ω)) = fun _ ↦ f X0 := funext fun ω ↦ by rw [traj_init hX ω]
    rw [hfun, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hXK_ge : sInf (Set.range f) ≤ ∫ ω, f (X K ω) ∂P := by
    have h := integral_mono (integrable_const (sInf (Set.range f)))
      (integrable_apply_traj hN hsmooth hrel hξ hX K) fun ω ↦ sInf_range_le_apply hbdd (X K ω)
    rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at h
  rw [initSuboptimality_def]; linarith

/-- **Theorem 7, Part 1 (`theorem:2`, lines 935–947, 1044–1071)**:
under Assumptions 1 and 4 with `β = 0` and adaptive stepsizes `stochAdaptiveStepsize`, setting
`K₁ = ⌈2 (∑ i, L⁰_i) Δ⁰ / ((1 - ζ)² ε²) + 2 (1 + ζ) L¹_max Δ⁰ / ((1 - ζ)² ε)⌉`,
there exists `k < max 1 K₁` with `∑ i, 𝔼[‖∇_i f(X^k)‖_{(i)⋆}] ≤ ε`. -/
theorem stochAdaptive_convergence_part1 [Nonempty ι] (hbdd : BddBelow (Set.range f))
    {ε : ℝ} (hε : 0 < ε) :
    let L1_max := (Finset.univ : Finset ι).sup' Finset.univ_nonempty L1
    let K₁ := Nat.ceil
      (2 * (∑ i : ι, L0 i) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε ^ 2) +
        2 * (1 + ζ) * L1_max * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε))
    ∃ k < max 1 K₁, ∑ i : ι, ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤ ε := by
  intro L1_max K₁
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hζ1 : ζ < 1 := relVar_zeta_lt_one hrel
  by_cases hL : (∃ i : ι, 0 < L0 i) ∨ 0 < L1_max
  · let K := max 1 K₁
    have hK : 1 ≤ K := le_max_left 1 K₁
    have htel := stochAdaptive_telescoping hN hsmooth hrel hξ hX hbdd K
    have hL1_le : ∀ i : ι, L1 i ≤ L1_max := fun i ↦ Finset.le_sup' L1 (Finset.mem_univ i)
    have hL1_max_nn : 0 ≤ L1_max := (hsmooth.L1_nonneg (Classical.arbitrary ι)).trans (hL1_le _)
    have hcomb :
        ∑ k ∈ Finset.range K,
            quadRatio ((1 - ζ) ^ 2) (2 * ∑ i : ι, L0 i) (2 * (1 + ζ) * L1_max)
              (∑ i : ι, ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
          initSuboptimality f X0 := by
      refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) htel
      have hzero : ∀ i, L0 i = 0 → (1 + ζ) * L1_max = 0 →
          ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P = 0 := fun i h0 hc0 ↦ by
        have h1m : L1_max = 0 := (mul_eq_zero.mp hc0).resolve_left (by linarith)
        have h1 : L1 i = 0 := le_antisymm ((hL1_le i).trans_eq h1m) (hsmooth.L1_nonneg i)
        simp_rw [layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero hN hsmooth hbdd h0 h1,
          dualNorm_zero, integral_zero]
      have hsum_w := quadRatio_sum_weighted_le (a := (1 - ζ) ^ 2) (c_den := (1 + ζ) * L1_max)
        (w := fun _ : ι ↦ (1 : ℝ)) (g := fun i ↦ ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)
        (sq_nonneg _) (mul_nonneg (by linarith) hL1_max_nn) hsmooth.L0_nonneg (fun _ ↦ zero_lt_one)
        (fun i ↦ integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _) hzero
      simp only [one_pow, mul_one, one_mul, inv_one] at hsum_w
      rw [← mul_assoc 2 (1 + ζ) L1_max] at hsum_w
      refine hsum_w.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      set gi := ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P
      have hgi_nn : 0 ≤ gi := integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _
      by_cases hgi0 : gi = 0
      · simp [quadRatio, hgi0]
      · have hgi_pos : 0 < gi := lt_of_le_of_ne hgi_nn (Ne.symm hgi0)
        have hden_pos : 0 < 2 * (L0 i + (1 + ζ) * L1 i * gi) := by
          by_cases h0 : L0 i = 0
          · by_cases h1 : L1 i = 0
            · exfalso; apply hgi0
              simp_rw [gi, layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero hN hsmooth hbdd h0 h1,
                dualNorm_zero, integral_zero]
            · have h1p : 0 < L1 i := lt_of_le_of_ne (hsmooth.L1_nonneg i) (Ne.symm h1)
              have : 0 < (1 + ζ) * L1 i * gi := by positivity
              linarith [hsmooth.L0_nonneg i]
          · have h0p : 0 < L0 i := lt_of_le_of_ne (hsmooth.L0_nonneg i) (Ne.symm h0)
            have : 0 ≤ (1 + ζ) * L1 i * gi :=
              mul_nonneg (mul_nonneg (by linarith) (hsmooth.L1_nonneg i)) hgi_pos.le
            linarith
        have hden_le : 2 * (L0 i + (1 + ζ) * L1 i * gi) ≤ 2 * L0 i + 2 * (1 + ζ) * L1_max * gi := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL1_le i) (by linarith : 0 ≤ 1 + ζ)) hgi_pos.le
          linarith
        dsimp [quadRatio]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hb : 0 ≤ 2 * ∑ i : ι, L0 i :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ hsmooth.L0_nonneg i)
    have hc : 0 ≤ 2 * (1 + ζ) * L1_max :=
      mul_nonneg (mul_nonneg zero_le_two (by linarith)) hL1_max_nn
    have hbc : 0 < 2 * ∑ i : ι, L0 i ∨ 0 < 2 * (1 + ζ) * L1_max := by
      rcases hL with ⟨i₀, hi₀⟩ | h1p
      · left; exact mul_pos zero_lt_two
          (Finset.sum_pos' (fun i _ ↦ hsmooth.L0_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
      · right; positivity
    have hceil :
        2 * (∑ i : ι, L0 i) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε ^ 2) +
            2 * (1 + ζ) * L1_max * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε) ≤
          (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 K₁)
    exact telescoping_to_rate hK (sq_pos_of_pos (sub_pos.mpr hζ1)) hb hc hbc hε hcomb
      (by linarith [hceil])
  · refine ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 K₁), ?_⟩
    push Not at hL
    have hL0 : ∀ i, L0 i = 0 := fun i ↦ le_antisymm (hL.1 i) (hsmooth.L0_nonneg i)
    have hL1 : ∀ i, L1 i = 0 := fun i ↦
      le_antisymm ((Finset.le_sup' L1 (Finset.mem_univ i)).trans hL.2) (hsmooth.L1_nonneg i)
    have hsum0 : ∑ i : ι, ∫ ω, dualNorm (N i) (layerGrad f (X 0 ω) i) ∂P = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp_rw [layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero hN hsmooth hbdd (hL0 i) (hL1 i),
          dualNorm_zero, integral_zero]
    linarith

/-- Strict `k < K₁` form of Theorem 7 Part 1 when `0 < Δ⁰` and `(∃ i, 0 < L⁰_i) ∨ 0 < L¹_max`. -/
theorem stochAdaptive_convergence_part1_of_pos [Nonempty ι] (hbdd : BddBelow (Set.range f))
    (hΔ : 0 < initSuboptimality f X0)
    (hL : (∃ i : ι, 0 < L0 i) ∨ 0 < (Finset.univ : Finset ι).sup' Finset.univ_nonempty L1)
    {ε : ℝ} (hε : 0 < ε) :
    let L1_max := (Finset.univ : Finset ι).sup' Finset.univ_nonempty L1
    let K₁ := Nat.ceil
      (2 * (∑ i : ι, L0 i) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε ^ 2) +
        2 * (1 + ζ) * L1_max * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε))
    ∃ k < K₁, ∑ i : ι, ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤ ε := by
  intro L1_max K₁
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hζ1 : ζ < 1 := relVar_zeta_lt_one hrel
  have hpos :
      0 < 2 * (∑ i : ι, L0 i) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε ^ 2) +
        2 * (1 + ζ) * L1_max * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε) := by
    have hsum_nn : 0 ≤ ∑ i : ι, L0 i := Finset.sum_nonneg fun i _ ↦ hsmooth.L0_nonneg i
    have hL1m_nn : 0 ≤ L1_max :=
      (hsmooth.L1_nonneg (Classical.arbitrary ι)).trans (Finset.le_sup' L1 (Finset.mem_univ _))
    rcases hL with ⟨i₀, hi₀⟩ | h1p
    · have hsum_pos : 0 < ∑ i : ι, L0 i :=
        Finset.sum_pos' (fun i _ ↦ hsmooth.L0_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
      have h1 : 0 < 2 * (∑ i : ι, L0 i) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε ^ 2) :=
        div_pos (mul_pos (mul_pos zero_lt_two hsum_pos) hΔ)
          (mul_pos (sq_pos_of_pos (sub_pos.mpr hζ1)) (sq_pos_of_pos hε))
      have h2 : 0 ≤ 2 * (1 + ζ) * L1_max * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε) := by
        positivity
      linarith
    · have h1 : 0 ≤ 2 * (∑ i : ι, L0 i) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε ^ 2) := by
        positivity
      have h2 : 0 < 2 * (1 + ζ) * L1_max * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε) :=
        div_pos (mul_pos (mul_pos (mul_pos zero_lt_two (by linarith)) h1p) hΔ)
          (mul_pos (sq_pos_of_pos (sub_pos.mpr hζ1)) hε)
      linarith
  have hK_eq : max 1 K₁ = K₁ := max_eq_right (Nat.ceil_pos.mpr hpos)
  obtain ⟨k, hk, hle⟩ := stochAdaptive_convergence_part1 hN hsmooth hrel hξ hX hbdd hε
  exact ⟨k, lt_of_lt_of_eq hk hK_eq, hle⟩

/-- **Theorem 7, Part 2 (Errata 3 expectation-restored repair, lines 949–960 & 1074–1100)**:
with `hL1 : ∀ i, 0 < L1 i`, `hmInv := p⁻¹ ∑ j, (L¹_j)⁻¹`, and
`K₂ = ⌈2 Δ⁰ (∑ i, L⁰_i / (L¹_i)²) / ((1 - ζ)² ε² hmInv²) + 2 Δ⁰ (1 + ζ) / ((1 - ζ)² ε hmInv)⌉`,
there exists `k < max 1 K₂` with `∑ i, ((L¹_i)⁻¹ / hmInv) * 𝔼[‖∇_i f(X^k)‖_{(i)⋆}] ≤ ε`. -/
theorem stochAdaptive_convergence_part2_repaired [Nonempty ι] (hbdd : BddBelow (Set.range f))
    (hL1 : ∀ i : ι, 0 < L1 i) {ε : ℝ} (hε : 0 < ε) :
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K₂ := Nat.ceil
      (2 * initSuboptimality f X0 * (∑ i : ι, L0 i / L1 i ^ 2) /
          ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
        2 * initSuboptimality f X0 * (1 + ζ) / ((1 - ζ) ^ 2 * ε * hmInv))
    ∃ k < max 1 K₂,
      ∑ i : ι, ((L1 i)⁻¹ / hmInv) * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤ ε := by
  intro hmInv K₂
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hζ1 : ζ < 1 := relVar_zeta_lt_one hrel
  have hhm_pos : 0 < hmInv := by
    have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : 0 < ∑ j : ι, (L1 j)⁻¹ :=
      Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hL1 j)) Finset.univ_nonempty
    exact mul_pos (inv_pos.mpr hcard) hsum
  let K := max 1 K₂
  have hK : 1 ≤ K := le_max_left 1 K₂
  have htel := stochAdaptive_telescoping hN hsmooth hrel hξ hX hbdd K
  have hcomb :
      ∑ k ∈ Finset.range K,
          quadRatio ((1 - ζ) ^ 2) (2 * ∑ i : ι, L0 i / L1 i ^ 2) (2 * (1 + ζ))
            (∑ i : ι, (L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ≤
        initSuboptimality f X0 := by
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) htel
    have hsum_w := quadRatio_sum_weighted_le (a := (1 - ζ) ^ 2) (c_den := 1 + ζ)
      (w := fun i : ι ↦ (L1 i)⁻¹) (g := fun i ↦ ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)
      (sq_nonneg _) (by linarith) hsmooth.L0_nonneg (fun i ↦ inv_pos.mpr (hL1 i))
      (fun i ↦ integral_nonneg fun ω ↦ dualNorm_nonneg (N i) (hN i) _)
      (fun _ _ hc0 ↦ absurd hc0 (by linarith))
    have hL_eq :
        quadRatio ((1 - ζ) ^ 2) (2 * ∑ i : ι, L0 i / L1 i ^ 2) (2 * (1 + ζ))
            (∑ i : ι, (L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) =
          quadRatio ((1 - ζ) ^ 2) (2 * ∑ i : ι, L0 i * (L1 i)⁻¹ ^ 2) (2 * (1 + ζ))
            (∑ i : ι, (L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) := by
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inv_pow, div_eq_mul_inv]
    have hR_eq :
        (∑ i : ι, quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * (L1 i)⁻¹⁻¹)
            (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) =
          ∑ i : ι, ((1 - ζ) ^ 2 * (∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) ^ 2) /
            (2 * (L0 i + (1 + ζ) * L1 i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [quadRatio]; rw [inv_inv]; ring_nf
    rw [hL_eq, ← hR_eq]
    exact hsum_w
  have hb : 0 ≤ 2 * ∑ i : ι, L0 i / L1 i ^ 2 :=
    mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (hsmooth.L0_nonneg i) (sq_nonneg _))
  have hc : 0 < 2 * (1 + ζ) := by linarith
  have hceil :
      (2 * ∑ i : ι, L0 i / L1 i ^ 2) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * (hmInv * ε) ^ 2) +
          (2 * (1 + ζ)) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * (hmInv * ε)) ≤
        (K : ℝ) := by
    have hle :
        2 * initSuboptimality f X0 * (∑ i : ι, L0 i / L1 i ^ 2) /
            ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
          2 * initSuboptimality f X0 * (1 + ζ) / ((1 - ζ) ^ 2 * ε * hmInv) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 K₂)
    convert hle using 1; ring
  obtain ⟨k, hk, hle⟩ := telescoping_to_rate hK (sq_pos_of_pos (sub_pos.mpr hζ1)) hb hc.le
    (Or.inr hc) (mul_pos hhm_pos hε) hcomb hceil
  refine ⟨k, hk, ?_⟩
  have heq :
      (∑ i : ι, ((L1 i)⁻¹ / hmInv) * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) =
        (∑ i : ι, (L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P) / hmInv := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, div_le_iff₀ hhm_pos]
  linarith

/-- Strict `k < K₂` form of `stochAdaptive_convergence_part2_repaired` when `0 < Δ⁰`. -/
theorem stochAdaptive_convergence_part2_repaired_of_pos [Nonempty ι]
    (hbdd : BddBelow (Set.range f)) (hΔ : 0 < initSuboptimality f X0)
    (hL1 : ∀ i : ι, 0 < L1 i) {ε : ℝ} (hε : 0 < ε) :
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K₂ := Nat.ceil
      (2 * initSuboptimality f X0 * (∑ i : ι, L0 i / L1 i ^ 2) /
          ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
        2 * initSuboptimality f X0 * (1 + ζ) / ((1 - ζ) ^ 2 * ε * hmInv))
    ∃ k < K₂,
      ∑ i : ι, ((L1 i)⁻¹ / hmInv) * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤ ε := by
  intro hmInv K₂
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hζ1 : ζ < 1 := relVar_zeta_lt_one hrel
  have hhm_pos : 0 < hmInv := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hL1 j)) Finset.univ_nonempty)
  have hpos :
      0 < 2 * initSuboptimality f X0 * (∑ i : ι, L0 i / L1 i ^ 2) /
            ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
          2 * initSuboptimality f X0 * (1 + ζ) / ((1 - ζ) ^ 2 * ε * hmInv) := by
    have h1 : 0 ≤ 2 * initSuboptimality f X0 * (∑ i : ι, L0 i / L1 i ^ 2) /
        ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hΔ.le)
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (hsmooth.L0_nonneg i) (sq_nonneg _)))
        (by positivity)
    have h2 : 0 < 2 * initSuboptimality f X0 * (1 + ζ) / ((1 - ζ) ^ 2 * ε * hmInv) :=
      div_pos (mul_pos (mul_pos zero_lt_two hΔ) (by linarith))
        (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hζ1)) hε) hhm_pos)
    linarith
  have hK_eq : max 1 K₂ = K₂ := max_eq_right (Nat.ceil_pos.mpr hpos)
  obtain ⟨k, hk, hle⟩ := stochAdaptive_convergence_part2_repaired hN hsmooth hrel hξ hX hbdd hL1 hε
  exact ⟨k, lt_of_lt_of_eq hk hK_eq, hle⟩

/-- **Theorem 7, Part 2 (pathwise almost-sure repair)**:
under `∀ i, 0 < L¹_i`, almost surely there exists `k < max 1 K₂_ae` such that
`∑ i, ((L¹_i)⁻¹ / hmInv) * ‖∇_i f(X^k)‖_{(i)⋆} ≤ ε`, where `K₂_ae` carries `(1 + ζ)²` in both
terms. -/
theorem stochAdaptive_convergence_part2_ae_repaired [Nonempty ι] (hbdd : BddBelow (Set.range f))
    (hL1 : ∀ i : ι, 0 < L1 i) {ε : ℝ} (hε : 0 < ε) :
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K₂_ae := Nat.ceil
      (2 * initSuboptimality f X0 * (1 + ζ) ^ 2 * (∑ i : ι, L0 i / L1 i ^ 2) /
          ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
        2 * initSuboptimality f X0 * (1 + ζ) ^ 2 / ((1 - ζ) ^ 2 * ε * hmInv))
    ∀ᵐ ω ∂P, ∃ k < max 1 K₂_ae,
      ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k ω) i) ≤ ε := by
  intro hmInv K₂_ae
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hζ1 : ζ < 1 := relVar_zeta_lt_one hrel
  have hhm_pos : 0 < hmInv := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hL1 j)) Finset.univ_nonempty)
  let K := max 1 K₂_ae
  have hK : 1 ≤ K := le_max_left 1 K₂_ae
  have hdesc_all : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range K,
      f (X (k + 1) ω) ≤ f (X k ω) - ∑ i : ι,
        ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
          (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) :=
    (ae_ball_iff (Finset.range K).countable_toSet).mpr fun k _ ↦
      stochAdaptive_step_descent_ae hN hsmooth hrel hξ hX k
  have hrel_all : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range K, ∀ i : ι,
      dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i - layerGrad f (X k ω) i) ≤
        ζ * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) :=
    (ae_ball_iff (Finset.range K).countable_toSet).mpr fun k _ ↦
      ae_relBound_step hN hsmooth hrel hξ hX k
  filter_upwards [hdesc_all, hrel_all] with ω hωdesc hωrel
  have ha : 0 < ((1 - ζ) / (1 + ζ)) ^ 2 := sq_pos_of_pos (div_pos (sub_pos.mpr hζ1) (by linarith))
  have hstep : ∀ k ∈ Finset.range K,
      quadRatio (((1 - ζ) / (1 + ζ)) ^ 2) (2 * ∑ i : ι, L0 i / L1 i ^ 2) 2
          (∑ i : ι, (L1 i)⁻¹ * dualNorm (N i) (layerGrad f (X k ω) i)) ≤
        f (X k ω) - f (X (k + 1) ω) := by
    intro k hk
    have hsum_w := quadRatio_sum_weighted_le (a := ((1 - ζ) / (1 + ζ)) ^ 2) (c_den := 1)
      (w := fun i : ι ↦ (L1 i)⁻¹) (g := fun i ↦ dualNorm (N i) (layerGrad f (X k ω) i))
      ha.le zero_le_one hsmooth.L0_nonneg (fun i ↦ inv_pos.mpr (hL1 i))
      (fun i ↦ dualNorm_nonneg (N i) (hN i) _) (fun _ _ hc0 ↦ absurd hc0 one_ne_zero)
    have hlayer_le : ∀ i : ι,
        quadRatio (((1 - ζ) / (1 + ζ)) ^ 2) (2 * L0 i) (2 * 1 * ((L1 i)⁻¹)⁻¹)
            (dualNorm (N i) (layerGrad f (X k ω) i)) ≤
          ((1 - ζ) ^ 2 * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i) ^ 2) /
            (2 * (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i))) := by
      intro i
      set gradNorm := dualNorm (N i) (layerGrad f (X k ω) i)
      set gNorm := dualNorm (N i) (g_stoch (ξ k ω) (X k ω) i)
      have hhi := (dualNorm_rel_bounds_of_sub_le (hN i) (hωrel k hk i)).2
      have hdiv_le : gradNorm / (1 + ζ) ≤ gNorm :=
        (div_le_iff₀ (by linarith : 0 < 1 + ζ)).mpr (by linarith [hhi])
      have hmono := quadRatio_mono (sq_nonneg (1 - ζ))
        (mul_nonneg zero_le_two (hsmooth.L0_nonneg i))
        (mul_nonneg (mul_nonneg zero_le_two (by linarith : 0 ≤ 1 + ζ)) (hsmooth.L1_nonneg i))
        (div_nonneg (dualNorm_nonneg (N i) (hN i) _) (by linarith : 0 ≤ 1 + ζ)) hdiv_le
      have hid1 :
          quadRatio (((1 - ζ) / (1 + ζ)) ^ 2) (2 * L0 i) (2 * 1 * ((L1 i)⁻¹)⁻¹) gradNorm =
            quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * L1 i) (gradNorm / (1 + ζ)) := by
        dsimp [quadRatio]; rw [inv_inv]
        have h1z : 1 + ζ ≠ 0 := by linarith
        rw [show (1 - ζ) ^ 2 * (gradNorm / (1 + ζ)) ^ 2 =
              ((1 - ζ) / (1 + ζ)) ^ 2 * gradNorm ^ 2 by field_simp,
          show 2 * (1 + ζ) * L1 i * (gradNorm / (1 + ζ)) = 2 * 1 * L1 i * gradNorm by field_simp]
      have hid2 :
          quadRatio ((1 - ζ) ^ 2) (2 * L0 i) (2 * (1 + ζ) * L1 i) gNorm =
            ((1 - ζ) ^ 2 * gNorm ^ 2) / (2 * (L0 i + (1 + ζ) * L1 i * gNorm)) := by
        dsimp [quadRatio]; ring_nf
      rw [hid1, ← hid2]; exact hmono
    have hsum1 : ∑ i : ι, L0 i * ((L1 i)⁻¹) ^ 2 = ∑ i : ι, L0 i / L1 i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [hsum1, mul_one] at hsum_w
    have hsum_phi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlayer_le i
    simp only [mul_one] at hsum_phi
    exact hsum_w.trans (hsum_phi.trans (by linarith [hωdesc k hk]))
  have htel :
      ∑ k ∈ Finset.range K,
          quadRatio (((1 - ζ) / (1 + ζ)) ^ 2) (2 * ∑ i : ι, L0 i / L1 i ^ 2) 2
            (∑ i : ι, (L1 i)⁻¹ * dualNorm (N i) (layerGrad f (X k ω) i)) ≤
        initSuboptimality f X0 := by
    have h1 := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub' (fun k ↦ f (X k ω)) K, traj_init hX ω] at h1
    exact h1.trans (sub_le_initSuboptimality hbdd X0 (X K ω))
  have hb : 0 ≤ 2 * ∑ i : ι, L0 i / L1 i ^ 2 :=
    mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (hsmooth.L0_nonneg i) (sq_nonneg _))
  have hceil :
      (2 * ∑ i : ι, L0 i / L1 i ^ 2) * initSuboptimality f X0 /
            (((1 - ζ) / (1 + ζ)) ^ 2 * (hmInv * ε) ^ 2) +
          2 * initSuboptimality f X0 / (((1 - ζ) / (1 + ζ)) ^ 2 * (hmInv * ε)) ≤
        (K : ℝ) := by
    have hle :
        2 * initSuboptimality f X0 * (1 + ζ) ^ 2 * (∑ i : ι, L0 i / L1 i ^ 2) /
            ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
          2 * initSuboptimality f X0 * (1 + ζ) ^ 2 / ((1 - ζ) ^ 2 * ε * hmInv) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 K₂_ae)
    convert hle using 1
    have : 1 + ζ ≠ 0 := by linarith
    field_simp
  obtain ⟨k, hk, hle⟩ := telescoping_to_rate hK ha hb zero_le_two (Or.inr zero_lt_two)
    (mul_pos hhm_pos hε) htel hceil
  refine ⟨k, hk, ?_⟩
  have heq :
      (∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k ω) i)) =
        (∑ i : ι, (L1 i)⁻¹ * dualNorm (N i) (layerGrad f (X k ω) i)) / hmInv := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, div_le_iff₀ hhm_pos]
  linarith

/-- Strict `k < K₂_ae` form of `stochAdaptive_convergence_part2_ae_repaired` when `0 < Δ⁰`. -/
theorem stochAdaptive_convergence_part2_ae_repaired_of_pos [Nonempty ι]
    (hbdd : BddBelow (Set.range f)) (hΔ : 0 < initSuboptimality f X0)
    (hL1 : ∀ i : ι, 0 < L1 i) {ε : ℝ} (hε : 0 < ε) :
    let hmInv := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (L1 j)⁻¹
    let K₂_ae := Nat.ceil
      (2 * initSuboptimality f X0 * (1 + ζ) ^ 2 * (∑ i : ι, L0 i / L1 i ^ 2) /
          ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
        2 * initSuboptimality f X0 * (1 + ζ) ^ 2 / ((1 - ζ) ^ 2 * ε * hmInv))
    ∀ᵐ ω ∂P, ∃ k < K₂_ae,
      ∑ i : ι, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k ω) i) ≤ ε := by
  intro hmInv K₂_ae
  have hζ0 : 0 ≤ ζ := relVar_zeta_nonneg hrel
  have hζ1 : ζ < 1 := relVar_zeta_lt_one hrel
  have hhm_pos : 0 < hmInv := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hL1 j)) Finset.univ_nonempty)
  have hpos :
      0 < 2 * initSuboptimality f X0 * (1 + ζ) ^ 2 * (∑ i : ι, L0 i / L1 i ^ 2) /
            ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
          2 * initSuboptimality f X0 * (1 + ζ) ^ 2 / ((1 - ζ) ^ 2 * ε * hmInv) := by
    have h1 : 0 ≤ 2 * initSuboptimality f X0 * (1 + ζ) ^ 2 * (∑ i : ι, L0 i / L1 i ^ 2) /
        ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hΔ.le) (sq_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (hsmooth.L0_nonneg i) (sq_nonneg _)))
        (by positivity)
    have h2 : 0 < 2 * initSuboptimality f X0 * (1 + ζ) ^ 2 / ((1 - ζ) ^ 2 * ε * hmInv) :=
      div_pos (mul_pos (mul_pos zero_lt_two hΔ) (sq_pos_of_pos (by linarith)))
        (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hζ1)) hε) hhm_pos)
    linarith
  have hK_eq : max 1 K₂_ae = K₂_ae := max_eq_right (Nat.ceil_pos.mpr hpos)
  filter_upwards [stochAdaptive_convergence_part2_ae_repaired hN hsmooth hrel hξ hX hbdd hL1 hε]
    with ω ⟨k, hk, hle⟩
  exact ⟨k, lt_of_lt_of_eq hk hK_eq, hle⟩

end StochAdaptiveCore

/-! ### 4. Joint Non-Vacuity Witness on Two-Layer `unScion` LLM Space -/

section NonVacuityWitness

private lemma nuclearNorm_le_mul_spectralNorm {n : ℕ} (hn : 0 < n)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    Z.nuclearNorm ≤ (n : ℝ) * Z.spectralNorm := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (Fintype.card (Fin n)) := by simpa using ‹NeZero n›
  rw [Matrix.nuclearNorm_eq_sum_singularValues]
  calc
    ∑ i : Fin (Fintype.card (Fin n)), Z.toEuclideanLin.singularValues i
        ≤ ∑ _i : Fin (Fintype.card (Fin n)), Z.toEuclideanLin.singularValues 0 :=
          Finset.sum_le_sum fun i _ ↦ Z.singularValue_antitone (Nat.zero_le i)
    _ = (n : ℝ) * Z.spectralNorm := by
          simp [← Matrix.singularValue_def, Matrix.singularValue_zero_eq_spectralNorm]

private lemma half_norm_sq_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (X : E) :
    HasGradientAt (fun Y : E ↦ (1 / 2 : ℝ) * ‖Y‖ ^ 2) X X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq X).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext Y
  simp [InnerProductSpace.toDual_apply_apply]

private lemma bool_uniform_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Bool → E) :
    ∫ b : Bool, h b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false +
        (1 / 2 : ℝ≥0∞) • Measure.dirac true) =
      (1 / 2 : ℝ) • h false + (1 / 2 : ℝ) • h true := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]

/-- **Joint non-vacuity witness for Theorem 7**: on the concrete two-layer `unScion` LLM space
`UnScionLLMParamSpace ![2, 2] ![2, 2]` with `f(X) = ‖X‖² / 2`, uniform `Bool` i.i.d. noise
`(2/3, 4/3)` (`ζ = 1/2`), `L⁰ = ![2, 2]`, `L¹ = ![1, 1]`, and `X⁰ ≠ 0`, all standing assumptions of
Theorem 7 hold jointly alongside `0 < Δ⁰`, `∀ i, 0 < L⁰_i`, `∀ i, 0 < L¹_i`, and all three
convergence guarantees apply to `stochGluonIter`. -/
theorem stochAdaptive_joint_nonvacuity {ε : ℝ} (hε : 0 < ε) :
    let dims : Fin 2 → ℕ := ![2, 2]
    let N := unScionLLMSeminorm dims dims
    let lmo := unScionLLMUnitBallLMO (q := 1) (m := dims) (n := dims) (by decide) (by decide)
    let f : UnScionLLMParamSpace dims dims → ℝ := fun X ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2
    let D : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ D)
    let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
    let g_stoch : Bool → UnScionLLMParamSpace dims dims → UnScionLLMParamSpace dims dims :=
      fun b X ↦ (if b then (2 / 3 : ℝ) else (4 / 3 : ℝ)) • gradient f X
    let L0 : Fin 2 → ℝ := ![2, 2]
    let L1 : Fin 2 → ℝ := ![1, 1]
    let ζ : ℝ := 1 / 2
    let X0 : UnScionLLMParamSpace dims dims :=
      WithLp.toLp 2 (fun _ : Fin 2 ↦ Matrix.of (fun _ _ ↦ (1 : ℝ)))
    let X := stochGluonIter lmo ξ g_stoch (fun _ ↦ 0)
      (fun _ _ _ g i ↦ stochAdaptiveStepsize N L0 L1 ζ g i) X0 X0
    let M := stochGluonMom lmo ξ g_stoch (fun _ ↦ 0)
      (fun _ _ _ g i ↦ stochAdaptiveStepsize N L0 L1 ζ g i) X0 X0
    let hmInv := (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j : Fin 2, (L1 j)⁻¹
    (∀ i, (N i).IsDefinite) ∧ IsLayerwiseL0L1Smooth N L0 L1 f ∧ BddBelow (Set.range f) ∧
      0 < initSuboptimality f X0 ∧ (∀ i, 0 < L0 i) ∧ (∀ i, 0 < L1 i) ∧
      IsUnbiasedBoundedRelVar N D f g_stoch ζ ∧ IsIIDSample ξ D P ∧
      IsStochGluonTrajectory N ξ g_stoch (fun _ ↦ 0)
        (fun k ω i ↦ stochAdaptiveStepsize N L0 L1 ζ (g_stoch (ξ k ω) (X k ω)) i) X0 X0 X M ∧
      (∃ k < Nat.ceil
          (2 * (∑ i : Fin 2, L0 i) * initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε ^ 2) +
            2 * (1 + ζ) * ((Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty L1) *
              initSuboptimality f X0 / ((1 - ζ) ^ 2 * ε)),
        ∑ i : Fin 2, ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤ ε) ∧
      (∃ k < Nat.ceil
          (2 * initSuboptimality f X0 * (∑ i : Fin 2, L0 i / L1 i ^ 2) /
              ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
            2 * initSuboptimality f X0 * (1 + ζ) / ((1 - ζ) ^ 2 * ε * hmInv)),
        ∑ i : Fin 2, ((L1 i)⁻¹ / hmInv) * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P ≤ ε) ∧
      (∀ᵐ ω ∂P, ∃ k < Nat.ceil
          (2 * initSuboptimality f X0 * (1 + ζ) ^ 2 * (∑ i : Fin 2, L0 i / L1 i ^ 2) /
              ((1 - ζ) ^ 2 * ε ^ 2 * hmInv ^ 2) +
            2 * initSuboptimality f X0 * (1 + ζ) ^ 2 / ((1 - ζ) ^ 2 * ε * hmInv)),
        ∑ i : Fin 2, ((L1 i)⁻¹ / hmInv) * dualNorm (N i) (layerGrad f (X k ω) i) ≤ ε) := by
  intro dims N lmo f D P ξ g_stoch L0 L1 ζ X0 X M hmInv
  have hN : ∀ i, (N i).IsDefinite := isDefinite_unScionLLMSeminorm (by decide) (by decide)
  have hgrad : ∀ Y : UnScionLLMParamSpace dims dims, gradient f Y = Y := fun Y ↦
    (half_norm_sq_hasGradientAt Y).gradient
  have hdim_eq : ∀ i : Fin 2, dims i = 2 := fun i ↦ by fin_cases i <;> rfl
  have hdual_le : ∀ (i : Fin 2) (Z : UnScionLLMLayer dims dims i),
      dualNorm (N i) Z ≤ 2 * N i Z := by
    intro i Z
    fin_cases i
    · change dualNorm (unScionLLMSeminorm dims dims (0 : Fin 1).castSucc) Z ≤
        2 * unScionLLMSeminorm dims dims (0 : Fin 1).castSucc Z
      rw [unScionLLMSeminorm_castSucc, dualNorm_unScionHiddenSeminorm (by decide) (by decide),
        unScionHiddenSeminorm_apply]
      have h0 : dims 0 = 2 := hdim_eq 0
      have hsq : Real.sqrt ((dims (0 : Fin 1).castSucc : ℝ) /
          (dims (0 : Fin 1).castSucc : ℝ)) = 1 := by
        rw [div_self (by change (dims 0 : ℝ) ≠ 0; rw [h0]; norm_num), Real.sqrt_one]
      have hle := nuclearNorm_le_mul_spectralNorm (by rw [h0]; decide : 0 < dims 0) Z
      have hle2 : Z.nuclearNorm ≤ 2 * Z.spectralNorm := by
        simpa [show (dims 0 : ℝ) = 2 by exact_mod_cast h0] using hle
      rw [hsq, one_mul, one_mul]
      exact hle2
    · change dualNorm (unScionLLMSeminorm dims dims (Fin.last 1)) Z ≤
        2 * unScionLLMSeminorm dims dims (Fin.last 1) Z
      rw [unScionLLMSeminorm_last,
        dualNorm_unScionEmbedSeminorm (dims (Fin.last 1)) (by decide),
        unScionEmbedSeminorm_apply]
      have h1 : (dims (Fin.last 1) : ℝ) = 2 := by exact_mod_cast hdim_eq (Fin.last 1)
      have hsum :
          ∑ r : Fin (dims (Fin.last 1)), ∑ c : Fin (dims (Fin.last 1)), |Z r c| ≤
            4 * l1ToLinftySeminorm (dims (Fin.last 1)) (dims (Fin.last 1)) Z := by
        have hle : ∀ r c : Fin (dims (Fin.last 1)),
            |Z r c| ≤ l1ToLinftySeminorm (dims (Fin.last 1)) (dims (Fin.last 1)) Z :=
          abs_entry_le_l1ToLinftySeminorm Z
        calc
          ∑ r : Fin (dims (Fin.last 1)), ∑ c : Fin (dims (Fin.last 1)), |Z r c|
              ≤ ∑ _r : Fin (dims (Fin.last 1)), ∑ _c : Fin (dims (Fin.last 1)),
                  l1ToLinftySeminorm (dims (Fin.last 1)) (dims (Fin.last 1)) Z :=
                Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ hle r c
          _ = (dims (Fin.last 1) : ℝ) * ((dims (Fin.last 1) : ℝ) *
                l1ToLinftySeminorm (dims (Fin.last 1)) (dims (Fin.last 1)) Z) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = 4 * l1ToLinftySeminorm (dims (Fin.last 1)) (dims (Fin.last 1)) Z := by
              rw [h1]; ring
      have hnn : 0 ≤ l1ToLinftySeminorm (dims (Fin.last 1)) (dims (Fin.last 1)) Z :=
        apply_nonneg _ _
      rw [h1]
      linarith
  have hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f := by
    rw [isLayerwiseL0L1Smooth_def]
    refine ⟨fun Y ↦ (half_norm_sq_hasGradientAt Y).differentiableAt,
      fun i ↦ by fin_cases i <;> norm_num [L0, L1], fun i Y Z ↦ ?_⟩
    have hL0_eq : L0 i = 2 := by fin_cases i <;> rfl
    have hL1_eq : L1 i = 1 := by fin_cases i <;> rfl
    simp only [layerGrad_apply, hgrad, hL0_eq, hL1_eq, one_mul]
    have hle := hdual_le i (Y i - Z i)
    have hnn : 0 ≤ dualNorm (N i) (Y i) * N i (Y i - Z i) :=
      mul_nonneg (dualNorm_nonneg (N i) (hN i) _) (apply_nonneg (N i) _)
    linarith
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨Y, rfl⟩; dsimp [f]; positivity⟩
  have hsInf : sInf (Set.range f) = 0 := by
    refine le_antisymm (csInf_le hbdd ⟨0, by simp [f]⟩) (le_csInf (Set.range_nonempty f) ?_)
    rintro _ ⟨Y, rfl⟩; dsimp [f]; positivity
  have hX0_ne : X0 ≠ 0 := by
    intro h0
    have := congrArg (fun Z : UnScionLLMParamSpace dims dims ↦ Z 0 ⟨0, by decide⟩ ⟨0, by decide⟩)
      h0
    norm_num [X0] at this
  have hΔ : 0 < initSuboptimality f X0 := by
    rw [initSuboptimality_def, hsInf, sub_zero]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hX0_ne))
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    dsimp [D]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← two_mul]
    norm_num [ENNReal.mul_inv_cancel]
  have hg_eq : ∀ b Y, g_stoch b Y = (if b then (2 / 3 : ℝ) else (4 / 3 : ℝ)) • Y := fun b Y ↦ by
    simp [g_stoch, hgrad]
  have hrel : IsUnbiasedBoundedRelVar N D f g_stoch ζ := by
    rw [isUnbiasedBoundedRelVar_def]
    have hg_meas : Measurable (Function.uncurry g_stoch) := by
      have heq : Function.uncurry g_stoch =
          fun p : Bool × UnScionLLMParamSpace dims dims ↦
            WithLp.toLp 2 fun i ↦
              (if p.1 then (2 / 3 : ℝ) else (4 / 3 : ℝ)) • p.2 i := by
        ext ⟨b, Y⟩ i r c; cases b <;> simp [hg_eq]
      rw [heq]
      have hcoeff : Measurable (fun b : Bool ↦ if b then (2 / 3 : ℝ) else (4 / 3 : ℝ)) :=
        Measurable.of_discrete
      exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
        (hcoeff.comp measurable_fst).smul
          ((PiLp.proj (p := 2) (𝕜 := ℝ)
              (UnScionLLMLayer dims dims) i).continuous.measurable.comp
            measurable_snd))
    refine ⟨hg_meas, by norm_num [ζ], by norm_num [ζ], fun Y ↦ ⟨Integrable.of_finite, ?_⟩,
      fun Y ↦ ?_⟩
    · dsimp [D]
      rw [bool_uniform_integral, hg_eq, hg_eq, hgrad]
      simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, ← add_smul]
      norm_num
    · refine Filter.Eventually.of_forall fun b i ↦ ?_
      rw [layerGrad_apply, hgrad, hg_eq, PiLp.smul_apply]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ζ]
        rw [show (4 / 3 : ℝ) • Y i - Y i = (1 / 3 : ℝ) • Y i by module,
          dualNorm_smul (hN i), dualNorm_smul (hN i)]
        norm_num
        linarith [dualNorm_nonneg (N i) (hN i) (Y i)]
      · simp only [↓reduceIte, ζ]
        rw [show (2 / 3 : ℝ) • Y i - Y i = (-(1 / 3 : ℝ)) • Y i by module,
          dualNorm_smul (hN i), dualNorm_smul (hN i)]
        norm_num
        linarith [dualNorm_nonneg (N i) (hN i) (Y i)]
  have hξ : IsIIDSample ξ D P := isIIDSample_eval_infinitePi D
  have hstep_meas : ∀ (_ : ℕ) (i : Fin 2), Measurable fun p :
      UnScionLLMParamSpace dims dims × UnScionLLMParamSpace dims dims ×
        UnScionLLMParamSpace dims dims ↦
      stochAdaptiveStepsize N L0 L1 ζ p.2.2 i := by
    intro _ i
    have hnorm : Measurable fun p :
        UnScionLLMParamSpace dims dims × UnScionLLMParamSpace dims dims ×
          UnScionLLMParamSpace dims dims ↦
        dualNorm (N i) (p.2.2 i) :=
      (measurable_dualNorm (hN i)).comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (UnScionLLMLayer dims dims) i).continuous.measurable.comp
          (measurable_snd.comp measurable_snd))
    simp only [stochAdaptiveStepsize_def]
    exact (measurable_const.mul hnorm).div
      (measurable_const.add (measurable_const.mul hnorm))
  have hstep_nonneg : ∀ (_ : ℕ) (_ _ g : UnScionLLMParamSpace dims dims) (i : Fin 2),
      0 ≤ stochAdaptiveStepsize N L0 L1 ζ g i := fun _ _ _ g i ↦ by
    rw [stochAdaptiveStepsize_def]
    have := dualNorm_nonneg (N i) (hN i) (g i)
    have h0 : 0 ≤ L0 i := by fin_cases i <;> norm_num [L0]
    have h1 : 0 ≤ L1 i := by fin_cases i <;> norm_num [L1]
    positivity
  have hX : IsStochGluonTrajectory N ξ g_stoch (fun _ ↦ 0)
      (fun k ω i ↦ stochAdaptiveStepsize N L0 L1 ζ (g_stoch (ξ k ω) (X k ω)) i) X0 X0 X M :=
    isStochGluonTrajectory_stochGluonIter hN (isMeasurableUnitBallLMO_unScionLLM _ _)
      ξ (relVar_meas hrel) (fun _ ↦ 0) hstep_meas hstep_nonneg X0 X0
  have hL0_pos : ∀ i, 0 < L0 i := fun i ↦ by fin_cases i <;> norm_num [L0]
  have hL1_pos : ∀ i, 0 < L1 i := fun i ↦ by fin_cases i <;> norm_num [L1]
  have hpart1 := stochAdaptive_convergence_part1_of_pos hN hsmooth hrel hξ hX hbdd hΔ
    (Or.inl ⟨0, hL0_pos 0⟩) hε
  have hpart2 := stochAdaptive_convergence_part2_repaired_of_pos hN hsmooth hrel hξ hX hbdd hΔ
    hL1_pos hε
  have hpart2_ae := stochAdaptive_convergence_part2_ae_repaired_of_pos hN hsmooth hrel hξ hX hbdd
    hΔ hL1_pos hε
  exact ⟨hN, hsmooth, hbdd, hΔ, hL0_pos, hL1_pos, hrel, hξ, hX, hpart1, hpart2, hpart2_ae⟩

end NonVacuityWitness

end Papers.arxiv_2505_13416
