module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Jasra, Abylay Zhumekenov, "Asymptotic
   Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation",
   arXiv:2504.06603v2, https://arxiv.org/abs/2504.06603v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06603.Defs
public import Papers.arxiv_2504_06603.PoissonStability
public import Papers.arxiv_2504_06603.PoissonPerturbation
public import Papers.arxiv_2504_06603.PoissonPerturbationLemmas
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Coupled Invariant Marginals and General Cross-Moment Difference Bounds

Marginal uniqueness for the coupled invariant measure $\check{\pi}_{(\theta_1, \theta_2), l}$
(`piCoupled_fst_eq`, `piCoupled_snd_eq`) and the general coupled cross-moment difference bound
(`coupled_cross_sq_diff_bound`) used to prove Lemmas A.5 (`\label{lem:av}`) and A.6
(`\label{lem:av1}`) of Ajay Jasra and Abylay Zhumekenov, *Asymptotic Variance in the Central Limit
Theorem for Multilevel Markovian Stochastic Approximation* (`arXiv:2504.06603`).

## Main declarations

* `Papers.«arxiv-2504.06603».piCoupled_fst_eq`
* `Papers.«arxiv-2504.06603».piCoupled_snd_eq`
* `Papers.«arxiv-2504.06603».coupled_cross_sq_diff_bound`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

section Helpers

variable {X : Type*} [MeasurableSpace X]

lemma measurable_poissonSol {κ : Kernel X X} {π : Measure X} {φ : X → ℝ}
    (hφ_meas : Measurable φ) : Measurable (poissonSol κ π φ) := by
  have hfun : poissonSol κ π φ = fun x ↦ ∑' n : ℕ, (markovOpFun (κ ^ n) φ x - ∫ y, φ y ∂π) :=
    funext fun x ↦ poissonSol_def κ π φ x
  rw [hfun]
  exact Measurable.tsum fun n ↦
    (hφ_meas.stronglyMeasurable.integral_kernel).measurable.sub measurable_const

lemma integrable_fst_comp {μ : Measure (X × X)} {f : X → ℝ} (hf : Integrable f μ.fst) :
    Integrable (fun p : X × X ↦ f p.1) μ :=
  (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hf

lemma integrable_snd_comp {μ : Measure (X × X)} {f : X → ℝ} (hf : Integrable f μ.snd) :
    Integrable (fun p : X × X ↦ f p.2) μ :=
  (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hf

lemma integral_fst_comp {μ : Measure (X × X)} {f : X → ℝ} (hf : Measurable f) :
    ∫ p : X × X, f p.1 ∂μ = ∫ x : X, f x ∂μ.fst :=
  (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm

lemma integral_snd_comp {μ : Measure (X × X)} {f : X → ℝ} (hf : Measurable f) :
    ∫ p : X × X, f p.2 ∂μ = ∫ y : X, f y ∂μ.snd :=
  (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm

/-- Elementary Cauchy–Schwarz inequality $\int f g\,d\mu \le (\int f^2\,d\mu)^{1/2}
(\int g^2\,d\mu)^{1/2}$. -/
lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  set A : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  set B : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun ω ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 < t → 2 * ∫ ω, f ω * g ω ∂μ ≤ t * A + t⁻¹ * B := by
    intro t ht
    have hpt : ∀ ω, 2 * (f ω * g ω) ≤ t * (f ω) ^ 2 + t⁻¹ * (g ω) ^ 2 := fun ω ↦ by
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hsti : Real.sqrt t⁻¹ ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht.le)
      have hprod : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
      have hnonneg : 0 ≤ t * (f ω) ^ 2 - 2 * (f ω * g ω) + t⁻¹ * (g ω) ^ 2 := by
        calc 0 ≤ (Real.sqrt t * f ω - Real.sqrt t⁻¹ * g ω) ^ 2 := sq_nonneg _
          _ = Real.sqrt t ^ 2 * (f ω) ^ 2 - 2 * (Real.sqrt t * Real.sqrt t⁻¹) * (f ω * g ω) +
                Real.sqrt t⁻¹ ^ 2 * (g ω) ^ 2 := by ring
          _ = t * (f ω) ^ 2 - 2 * 1 * (f ω * g ω) + t⁻¹ * (g ω) ^ 2 := by rw [hst, hsti, hprod]
          _ = t * (f ω) ^ 2 - 2 * (f ω * g ω) + t⁻¹ * (g ω) ^ 2 := by ring
      linarith
    calc 2 * ∫ ω, f ω * g ω ∂μ
        = ∫ ω, 2 * (f ω * g ω) ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (t * (f ω) ^ 2 + t⁻¹ * (g ω) ^ 2) ∂μ :=
          integral_mono (hfg.const_mul 2) ((hf2.const_mul t).add (hg2.const_mul t⁻¹)) hpt
      _ = t * A + t⁻¹ * B := by
          rw [integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
            integral_const_mul, integral_const_mul]
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · rw [← hA_eq, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    have hI_pos : 0 < ∫ ω, f ω * g ω ∂μ := hlt
    set t : ℝ := (B + 1) / (∫ ω, f ω * g ω ∂μ)
    have ht_pos : 0 < t := div_pos (by linarith) hI_pos
    have hq := hquad t ht_pos
    rw [← hA_eq, mul_zero, zero_add] at hq
    have hmul : t⁻¹ * B * (B + 1) = B * (∫ ω, f ω * g ω ∂μ) := by
      dsimp [t]; field_simp [ht_pos.ne', hI_pos.ne', (show B + 1 ≠ 0 by linarith)]
    have hB1_pos : 0 < B + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hq hB1_pos.le]
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · rw [← hB_eq, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have hI_pos : 0 < ∫ ω, f ω * g ω ∂μ := hlt
      set t : ℝ := (∫ ω, f ω * g ω ∂μ) / A
      have ht_pos : 0 < t := div_pos hI_pos hA_pos
      have hq := hquad t ht_pos
      rw [← hB_eq, mul_zero, add_zero] at hq
      have hmul : t * A = ∫ ω, f ω * g ω ∂μ := div_mul_cancel₀ _ hA_pos.ne'
      linarith
    · set t : ℝ := Real.sqrt B / Real.sqrt A
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      have ht_pos : 0 < t := div_pos hsB hsA
      have hq := hquad t ht_pos
      have htA : t * A = Real.sqrt A * Real.sqrt B := by
        calc (Real.sqrt B / Real.sqrt A) * A
            = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
              rw [Real.mul_self_sqrt hA0]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsA.ne']
      have htiB : t⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        calc (Real.sqrt B / Real.sqrt A)⁻¹ * B
            = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
              rw [inv_div, Real.mul_self_sqrt hB0]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsB.ne']
      linarith

/-- Uniform $V_{\theta, l}^{1/2}$-bound on $H_l(\theta, x)$ for all $(\theta, l, x)$ from
`(A1)(5)`. -/
lemma HLevel_rpow_half_bound {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M) :
    ∃ MH > 0, ∀ θ l x, |M.HLevel θ l x| ≤ MH * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
  set MH : ℝ := hA1.C5 * max 1 (Real.sqrt hA1.C5)
  have hMH_pos : 0 < MH := mul_pos hA1.C5_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨MH, hMH_pos, fun θ l x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · calc |M.HLevel θ 0 x|
        ≤ hA1.C5 * Real.sqrt (hA1.V_level θ 0 x) := hA1.H_zero_bound θ x
      _ = hA1.C5 * 1 * (hA1.V_level θ 0 x) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ ≤ MH * (hA1.V_level θ 0 x) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hA1.C5_pos.le)
            (Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ 0).one_le x)).le _)
  · have hV_prev0 : 0 ≤ hA1.V_level θ (l - 1) x :=
      (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le x)).le
    have hV_l0 : 0 ≤ hA1.V_level θ l x :=
      (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le x)).le
    calc |M.HLevel θ l x|
        ≤ hA1.C5 * Real.sqrt (hA1.V_level θ (l - 1) x) := hA1.H_level_bound θ l x hl
      _ ≤ hA1.C5 * Real.sqrt (hA1.C5 * hA1.V_level θ l x) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hA1.V_prev_le_V_level θ l x hl))
            hA1.C5_pos.le
      _ = (hA1.C5 * Real.sqrt hA1.C5) * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_mul hA1.C5_pos.le]; simp_rw [Real.sqrt_eq_rpow]; ring
      _ ≤ MH * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hA1.C5_pos.le)
            (Real.rpow_nonneg hV_l0 _)

end Helpers

section MarginalUniqueness

variable {X : Type*} [MeasurableSpace X]

private lemma eq_of_invariant_uniform_ergodic {κ : Kernel X X}
    {π₁ π₂ : Measure X} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hinv₁ : κ.Invariant π₁)
    {W : X → ℝ} (hW_ge1 : ∀ x, 1 ≤ W x) (hW_int₁ : Integrable W π₁)
    {M ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgeom : ∀ {ψ : X → ℝ}, Measurable ψ → ∀ {Cψ : ℝ}, 0 ≤ Cψ →
      (∀ y, |ψ y| ≤ Cψ * W y) →
      ∀ (x : X) (n : ℕ), |markovOpFun (κ ^ n) ψ x - ∫ y, ψ y ∂π₂| ≤ M * Cψ * W x * ρ ^ n) :
    π₁ = π₂ := by
  refine Measure.ext fun s hs ↦ ?_
  let ψ : X → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hψ_meas : Measurable ψ := measurable_const.indicator hs
  have hψ_le : ∀ y, |ψ y| ≤ 1 * W y := fun y ↦ by
    dsimp [ψ]
    by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hy, abs_one, one_mul, hW_ge1 y]
    · simp only [Set.indicator_of_notMem hy, abs_zero, one_mul]
      exact (zero_lt_one.trans_le (hW_ge1 y)).le
  have hψ_int₁ : Integrable ψ π₁ :=
    hW_int₁.mono' hψ_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; simpa using hψ_le y)
  have hint1 : ∫ y, ψ y ∂π₁ = π₁.real s := by
    dsimp [ψ]; rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  have hint2 : ∫ y, ψ y ∂π₂ = π₂.real s := by
    dsimp [ψ]; rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  have hbound_n : ∀ n : ℕ, |π₁.real s - π₂.real s| ≤ (M * ∫ x, W x ∂π₁) * ρ ^ n := by
    intro n
    have hKn_int : Integrable (markovOpFun (κ ^ n) ψ) π₁ := by
      have h' : Integrable ψ (((κ ^ n) ∘ₖ Kernel.const Unit π₁) ()) := by
        rwa [← Measure.comp_eq_comp_const_apply, (hinv₁.pow n).def]
      change Integrable (fun x ↦ ∫ y, ψ y ∂((κ ^ n) x)) π₁
      simpa [Kernel.const_apply] using h'.integral_comp
    have hcomp_eq : ∫ x, markovOpFun (κ ^ n) ψ x ∂π₁ = ∫ y, ψ y ∂π₁ := by
      have h' : Integrable ψ (((κ ^ n) ∘ₖ Kernel.const Unit π₁) ()) := by
        rwa [← Measure.comp_eq_comp_const_apply, (hinv₁.pow n).def]
      have hc := Kernel.integral_comp h'
      simp only [Kernel.const_apply] at hc
      rw [← Measure.comp_eq_comp_const_apply, (hinv₁.pow n).def] at hc
      exact hc.symm
    rw [← hint1, ← hint2, ← hcomp_eq]
    have hsub_eq : ∫ x, markovOpFun (κ ^ n) ψ x ∂π₁ - ∫ y, ψ y ∂π₂ =
        ∫ x, (markovOpFun (κ ^ n) ψ x - ∫ y, ψ y ∂π₂) ∂π₁ := by
      rw [integral_sub hKn_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsub_eq]
    calc |∫ x, (markovOpFun (κ ^ n) ψ x - ∫ y, ψ y ∂π₂) ∂π₁|
        ≤ ∫ x, |markovOpFun (κ ^ n) ψ x - ∫ y, ψ y ∂π₂| ∂π₁ := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * 1 * W x * ρ ^ n ∂π₁ :=
          integral_mono (hKn_int.sub (integrable_const _)).norm
            ((hW_int₁.const_mul (M * 1)).mul_const (ρ ^ n))
            (fun x ↦ hgeom hψ_meas zero_le_one hψ_le x n)
      _ = (M * ∫ x, W x ∂π₁) * ρ ^ n := by
          have hrew : (fun x ↦ M * 1 * W x * ρ ^ n) = fun x ↦ (M * ρ ^ n) * W x := by
            ext x; ring
          rw [hrew, integral_const_mul]; ring
  have htend : Tendsto (fun n : ℕ ↦ (M * ∫ x, W x ∂π₁) * ρ ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (M * ∫ x, W x ∂π₁)
  have hle0 : |π₁.real s - π₂.real s| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound_n)
  have hreal_eq : π₁.real s = π₂.real s := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  rw [measureReal_def, measureReal_def] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top π₁ s) (measure_ne_top π₂ s)).mp hreal_eq

/-- Under `AssumptionsA1`, the first marginal of $\check{\pi}_{(\theta_1, \theta_2), l}$
($l \ge 1$) equals $\pi_{\theta_1, l}$ (`\eqref{eq:coup2}`). -/
theorem piCoupled_fst_eq {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (θ₁ θ₂ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    (M.piCoupled (θ₁, θ₂) l).fst = M.piLevel θ₁ l := by
  have := hA1.isMarkovKernel_KLevel θ₁ l
  have := hA1.isMarkovKernel_KLevel θ₂ (l - 1)
  have := hA1.isMarkovKernel_KCoupled (θ₁, θ₂) l hl
  have := hA1.isProbabilityMeasure_piLevel θ₁ l
  have := hA1.isProbabilityMeasure_piCoupled (θ₁, θ₂) l hl
  have hfst_inv : (M.KLevel θ₁ l).Invariant (M.piCoupled (θ₁, θ₂) l).fst :=
    invariant_fst_of_isKernelCoupling (hA1.isKernelCoupling_KCoupled (θ₁, θ₂) l hl)
      (hA1.invariant_KCoupled (θ₁, θ₂) l hl)
  have hr1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨hW_int, _⟩ := rpow_invariant_integrable_and_le (hA1.drift_level θ₁ l) hr1 hfst_inv
  have hW_int' : Integrable (hA1.V_level θ₁ l) (M.piCoupled (θ₁, θ₂) l).fst := by
    simpa only [Real.rpow_one] using hW_int
  obtain ⟨_, _, ρ₁, ⟨hρ₁0, hρ₁1⟩, hgeom⟩ := uniform_rpow_geometric_ergodic
    (hA1.drift_level 0 0).lam_nonneg (hA1.drift_level 0 0).lam_lt_one
    (hA1.drift_level 0 0).b_nonneg hA1.eps_level_pos hA1.eps_level_lt_one hr1
  exact eq_of_invariant_uniform_ergodic hfst_inv
    (hA1.drift_level θ₁ l).one_le hW_int' hρ₁0.le hρ₁1
    (fun {ψ} hψ {Cψ} hCψ hle x n ↦ by
      simpa only [Real.rpow_one] using hgeom (hA1.doeblin_level θ₁ l) (hA1.drift_level θ₁ l)
        (hA1.invariant_KLevel θ₁ l) hψ hCψ (fun y ↦ by rw [Real.rpow_one]; exact hle y) x n)

/-- Under `AssumptionsA1`, the second marginal of $\check{\pi}_{(\theta_1, \theta_2), l}$
($l \ge 1$) equals $\pi_{\theta_2, l-1}$ (`\eqref{eq:coup2}`). -/
theorem piCoupled_snd_eq {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (θ₁ θ₂ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    (M.piCoupled (θ₁, θ₂) l).snd = M.piLevel θ₂ (l - 1) := by
  have := hA1.isMarkovKernel_KLevel θ₁ l
  have := hA1.isMarkovKernel_KLevel θ₂ (l - 1)
  have := hA1.isMarkovKernel_KCoupled (θ₁, θ₂) l hl
  have := hA1.isProbabilityMeasure_piLevel θ₂ (l - 1)
  have := hA1.isProbabilityMeasure_piCoupled (θ₁, θ₂) l hl
  have hsnd_inv : (M.KLevel θ₂ (l - 1)).Invariant (M.piCoupled (θ₁, θ₂) l).snd :=
    invariant_snd_of_isKernelCoupling (hA1.isKernelCoupling_KCoupled (θ₁, θ₂) l hl)
      (hA1.invariant_KCoupled (θ₁, θ₂) l hl)
  have hr1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨hW_int, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ₂ (l - 1)) hr1 hsnd_inv
  have hW_int' : Integrable (hA1.V_level θ₂ (l - 1)) (M.piCoupled (θ₁, θ₂) l).snd := by
    simpa only [Real.rpow_one] using hW_int
  obtain ⟨_, _, ρ₁, ⟨hρ₁0, hρ₁1⟩, hgeom⟩ := uniform_rpow_geometric_ergodic
    (hA1.drift_level 0 0).lam_nonneg (hA1.drift_level 0 0).lam_lt_one
    (hA1.drift_level 0 0).b_nonneg hA1.eps_level_pos hA1.eps_level_lt_one hr1
  exact eq_of_invariant_uniform_ergodic hsnd_inv
    (hA1.drift_level θ₂ (l - 1)).one_le hW_int' hρ₁0.le hρ₁1
    (fun {ψ} hψ {Cψ} hCψ hle x n ↦ by
      simpa only [Real.rpow_one] using hgeom (hA1.doeblin_level θ₂ (l - 1))
        (hA1.drift_level θ₂ (l - 1)) (hA1.invariant_KLevel θ₂ (l - 1))
        hψ hCψ (fun y ↦ by rw [Real.rpow_one]; exact hle y) x n)

end MarginalUniqueness

section CoupledCrossMoments

variable {X : Type*} [MeasurableSpace X]

/-- General coupled cross-moment difference bound for any family of functions
$F_{\theta, l} : X \to \mathbb{R}$ satisfying $V_{\theta, l}^{1/2}$ growth, level-perturbation,
$D$-Lipschitz, and $\theta$-Hölder bounds, integrated against
$\check{\pi}_{(\theta_1, \theta_2), l}$. -/
lemma coupled_cross_sq_diff_bound {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    {F : ℝ → ℕ → X → ℝ} (hF_meas : ∀ θ l, Measurable (F θ l))
    {CF_sup CF_pert CF_lip CF_hol : ℝ}
    (hCF_sup : 0 < CF_sup) (hCF_pert : 0 < CF_pert) (hCF_lip : 0 < CF_lip) (hCF_hol : 0 < CF_hol)
    (hF_sup : ∀ θ l x, |F θ l x| ≤ CF_sup * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2))
    (hF_pert : ∀ θ l, 1 ≤ l → ∀ (ΔH : ℝ), 0 ≤ ΔH →
      (∀ x, |M.HLevel θ l x - M.HLevel θ (l - 1) x| ≤
        ΔH * (hA1.V_level θ (l - 1) x) ^ ((1 : ℝ) / 2)) →
      ∀ x, |F θ l x - F θ (l - 1) x| ≤
        CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2))
    (hF_lip : ∀ θ l x y, |F θ l x - F θ l y| ≤ CF_lip * hA1.D x y)
    (hF_hol : ∀ θ θ' l x, |F θ l x - F θ' l x| ≤
      CF_hol * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2))
    (hD_symm : ∀ x y, hA1.D y x ≤ hA1.D x y)
    (hD_sq_int : ∀ θ₁ θ₂ l, 1 ≤ l →
      Integrable (fun p : X × X ↦ (hA1.D p.1 p.2) ^ 2) (M.piCoupled (θ₁, θ₂) l)) :
    ∃ C > 0, ∀ (θ₁ θ₂ : ℝ) (l : ℕ), 1 ≤ l →
      ∀ {ΔH : ℝ}, 0 ≤ ΔH →
        (∀ x, |M.HLevel θ₁ l x - M.HLevel θ₁ (l - 1) x| ≤
          ΔH * (hA1.V_level θ₁ (l - 1) x) ^ ((1 : ℝ) / 2)) →
        let MV : ℝ := max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
          (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)))
        let rhs : ℝ := C * MV *
          ((dyadicStep l) ^ hA1.beta + ΔH + |θ₁ - θ₂| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)))
        |∫ p : X × X, ((F θ₁ l p.1) ^ 2 - F θ₁ l p.1 * F θ₂ (l - 1) p.2)
            ∂(M.piCoupled (θ₁, θ₂) l)| ≤ rhs ∧
        |∫ p : X × X, ((F θ₂ (l - 1) p.2) ^ 2 - F θ₁ l p.1 * F θ₂ (l - 1) p.2)
            ∂(M.piCoupled (θ₁, θ₂) l)| ≤ rhs := by
  set C : ℝ := CF_sup * (CF_pert + CF_lip + CF_hol)
  have hC_pos : 0 < C := mul_pos hCF_sup (by linarith)
  refine ⟨C, hC_pos, fun θ₁ θ₂ l hl ΔH hΔH hdiff_H ↦ ?_⟩
  have := hA1.isMarkovKernel_KLevel θ₁ l
  have := hA1.isMarkovKernel_KLevel θ₂ (l - 1)
  have := hA1.isProbabilityMeasure_piLevel θ₁ l
  have := hA1.isProbabilityMeasure_piLevel θ₂ (l - 1)
  have := hA1.isProbabilityMeasure_piCoupled (θ₁, θ₂) l hl
  set πc : Measure (X × X) := M.piCoupled (θ₁, θ₂) l
  have hfst : πc.fst = M.piLevel θ₁ l := piCoupled_fst_eq hA1 θ₁ θ₂ hl
  have hsnd : πc.snd = M.piLevel θ₂ (l - 1) := piCoupled_snd_eq hA1 θ₁ θ₂ hl
  have hr1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨hV1_pi, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ₁ l) hr1 (hA1.invariant_KLevel θ₁ l)
  obtain ⟨hV2_pi, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ₂ (l - 1)) hr1
      (hA1.invariant_KLevel θ₂ (l - 1))
  have hV1_pi' : Integrable (hA1.V_level θ₁ l) (M.piLevel θ₁ l) := by
    simpa only [Real.rpow_one] using hV1_pi
  have hV2_pi' : Integrable (hA1.V_level θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) := by
    simpa only [Real.rpow_one] using hV2_pi
  have hV1_int : Integrable (fun p : X × X ↦ hA1.V_level θ₁ l p.1) πc :=
    integrable_fst_comp (by rw [hfst]; exact hV1_pi')
  have hV2_int : Integrable (fun p : X × X ↦ hA1.V_level θ₂ (l - 1) p.2) πc :=
    integrable_snd_comp (by rw [hsnd]; exact hV2_pi')
  have hI_V1 : ∫ p : X × X, hA1.V_level θ₁ l p.1 ∂πc =
      ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) := by
    rw [integral_fst_comp (hA1.drift_level θ₁ l).measurable, hfst]
  have hI_V2 : ∫ p : X × X, hA1.V_level θ₂ (l - 1) p.2 ∂πc =
      ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) := by
    rw [integral_snd_comp (hA1.drift_level θ₂ (l - 1)).measurable, hsnd]
  have hV1_ge1_int : 1 ≤ ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂(M.piLevel θ₁ l) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) :=
          integral_mono (integrable_const _) hV1_pi' (hA1.drift_level θ₁ l).one_le
  have hV2_ge1_int : 1 ≤ ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂(M.piLevel θ₂ (l - 1)) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) :=
          integral_mono (integrable_const _) hV2_pi' (hA1.drift_level θ₂ (l - 1)).one_le
  set MV : ℝ := max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
    (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)))
  have hMV_ge1 : 1 ≤ MV := le_trans hV1_ge1_int (le_max_left _ _)
  have hsqrt_le_self : ∀ {z : ℝ}, 1 ≤ z → Real.sqrt z ≤ z := fun {z} hz ↦ by
    calc Real.sqrt z ≤ Real.sqrt (z * z) :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_right (zero_le_one.trans hz) hz)
      _ = z := Real.sqrt_mul_self (zero_le_one.trans hz)
  have hsqrt_V1_le : Real.sqrt (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l)) ≤ MV :=
    (Real.sqrt_le_sqrt (le_max_left _ _)).trans (hsqrt_le_self hMV_ge1)
  have hsqrt_V2_le : Real.sqrt (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) ≤ MV :=
    (Real.sqrt_le_sqrt (le_max_right _ _)).trans (hsqrt_le_self hMV_ge1)
  have hhalf_sq : ∀ (θ : ℝ) (k : ℕ) (x : X),
      ((hA1.V_level θ k x) ^ ((1 : ℝ) / 2)) ^ 2 = hA1.V_level θ k x := fun θ k x ↦ by
    rw [← Real.rpow_natCast ((hA1.V_level θ k x) ^ _),
      ← Real.rpow_mul (zero_lt_one.trans_le ((hA1.drift_level θ k).one_le x)).le]
    norm_num
  have hamgm : ∀ (θ : ℝ) (k : ℕ) (θ' : ℝ) (k' : ℕ) (x y : X),
      (hA1.V_level θ k x) ^ ((1 : ℝ) / 2) * (hA1.V_level θ' k' y) ^ ((1 : ℝ) / 2) ≤
        (hA1.V_level θ k x + hA1.V_level θ' k' y) / 2 := fun θ k θ' k' x y ↦ by
    have ha0 : 0 ≤ (hA1.V_level θ k x) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ k).one_le x)).le _
    have hb0 : 0 ≤ (hA1.V_level θ' k' y) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ' k').one_le y)).le _
    have hsq : 0 ≤ ((hA1.V_level θ k x) ^ ((1 : ℝ) / 2) -
        (hA1.V_level θ' k' y) ^ ((1 : ℝ) / 2)) ^ 2 := sq_nonneg _
    have ha2 := hhalf_sq θ k x
    have hb2 := hhalf_sq θ' k' y
    nlinarith
  have hF1_sq_int : Integrable (fun p : X × X ↦ (F θ₁ l p.1) ^ 2) πc :=
    (hV1_int.const_mul (CF_sup ^ 2)).mono'
      (((hF_meas θ₁ l).comp measurable_fst).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc (F θ₁ l p.1) ^ 2 = |F θ₁ l p.1| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hF_sup θ₁ l p.1) 2
          _ = CF_sup ^ 2 * hA1.V_level θ₁ l p.1 := by rw [mul_pow, hhalf_sq])
  have hF2_sq_int : Integrable (fun p : X × X ↦ (F θ₂ (l - 1) p.2) ^ 2) πc :=
    (hV2_int.const_mul (CF_sup ^ 2)).mono'
      (((hF_meas θ₂ (l - 1)).comp measurable_snd).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc (F θ₂ (l - 1) p.2) ^ 2 = |F θ₂ (l - 1) p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hF_sup θ₂ (l - 1) p.2) 2
          _ = CF_sup ^ 2 * hA1.V_level θ₂ (l - 1) p.2 := by rw [mul_pow, hhalf_sq])
  have hF12_int : Integrable (fun p : X × X ↦ F θ₁ l p.1 * F θ₂ (l - 1) p.2) πc :=
    ((hV1_int.add hV2_int).const_mul (CF_sup ^ 2 / 2)).mono'
      (((hF_meas θ₁ l).comp measurable_fst).mul
        ((hF_meas θ₂ (l - 1)).comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |F θ₁ l p.1| * |F θ₂ (l - 1) p.2|
            ≤ (CF_sup * (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) *
                (CF_sup * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul (hF_sup θ₁ l p.1) (hF_sup θ₂ (l - 1) p.2) (abs_nonneg _)
                (mul_nonneg hCF_sup.le (Real.rpow_nonneg
                  (zero_lt_one.trans_le ((hA1.drift_level θ₁ l).one_le p.1)).le _))
          _ = CF_sup ^ 2 * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) *
                (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) := by ring
          _ ≤ CF_sup ^ 2 * ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2) :=
              mul_le_mul_of_nonneg_left (hamgm _ _ _ _ _ _) (sq_nonneg _)
          _ = CF_sup ^ 2 / 2 * (hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) := by ring)
  have hD_sq := hD_sq_int θ₁ θ₂ l hl
  have hD_eq : (fun p : X × X ↦ Real.sqrt ((hA1.D p.1 p.2) ^ 2)) =
      (fun p : X × X ↦ hA1.D p.1 p.2) :=
    funext fun p ↦ Real.sqrt_sq (hA1.D_nonneg p.1 p.2)
  have hD_meas : Measurable (fun p : X × X ↦ hA1.D p.1 p.2) :=
    hD_eq ▸ hA1.measurable_D_sq.sqrt
  have hV1_D_int : Integrable
      (fun p : X × X ↦ (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) πc := by
    have hmeas1 : Measurable
        (fun p : X × X ↦ (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) :=
      (((hA1.drift_level θ₁ l).measurable.pow_const _).comp measurable_fst).mul hD_meas
    refine ((hV1_int.add hD_sq).div_const 2).mono' hmeas1.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hv0 : 0 ≤ (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ₁ l).one_le p.1)).le _
    have hd0 : 0 ≤ hA1.D p.1 p.2 := hA1.D_nonneg p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg hv0 hd0)]
    have hsq : 0 ≤ ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) - hA1.D p.1 p.2) ^ 2 := sq_nonneg _
    have hv2 := hhalf_sq θ₁ l p.1
    dsimp only [Pi.add_apply]
    nlinarith
  have hV2_D_int : Integrable
      (fun p : X × X ↦ (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) πc := by
    have hmeas2 : Measurable
        (fun p : X × X ↦ (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) :=
      (((hA1.drift_level θ₂ (l - 1)).measurable.pow_const _).comp measurable_snd).mul hD_meas
    refine ((hV2_int.add hD_sq).div_const 2).mono' hmeas2.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hv0 : 0 ≤ (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ₂ (l - 1)).one_le p.2)).le _
    have hd0 : 0 ≤ hA1.D p.1 p.2 := hA1.D_nonneg p.1 p.2
    rw [Real.norm_of_nonneg (mul_nonneg hv0 hd0)]
    have hsq : 0 ≤ ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) - hA1.D p.1 p.2) ^ 2 :=
      sq_nonneg _
    have hv2 := hhalf_sq θ₂ (l - 1) p.2
    dsimp only [Pi.add_apply]
    nlinarith
  have hcs1 : ∫ p : X × X, (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2 ∂πc ≤
      MV * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (by simpa only [hhalf_sq] using hV1_int) hD_sq hV1_D_int
    have hrew : ∫ p : X × X, ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) ^ 2 ∂πc =
        ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) := by
      simp_rw [hhalf_sq]; exact hI_V1
    rw [hrew] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hsqrt_V1_le (Real.sqrt_nonneg _))
  have hcs2 : ∫ p : X × X, (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2 ∂πc ≤
      MV * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (by simpa only [hhalf_sq] using hV2_int) hD_sq hV2_D_int
    have hrew : ∫ p : X × X, ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) ^ 2 ∂πc =
        ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) := by
      simp_rw [hhalf_sq]; exact hI_V2
    rw [hrew] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hsqrt_V2_le (Real.sqrt_nonneg _))
  have havg_le : ∫ p : X × X, (hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2 ∂πc ≤ MV := by
    rw [integral_div, integral_add hV1_int hV2_int, hI_V1, hI_V2]
    have h1 := le_max_left (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
      (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)))
    have h2 := le_max_right (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
      (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)))
    dsimp [MV]; linarith
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hth_nn : 0 ≤ |θ₁ - θ₂| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  have hMV_nn : 0 ≤ MV := zero_le_one.trans hMV_ge1
  refine ⟨?_, ?_⟩
  · have hpt1 : ∀ p : X × X,
        |(F θ₁ l p.1) ^ 2 - F θ₁ l p.1 * F θ₂ (l - 1) p.2| ≤
        CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * hA1.V_level θ₁ l p.1 +
          CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2) := by
      intro p
      have hsp : (F θ₁ l p.1) ^ 2 - F θ₁ l p.1 * F θ₂ (l - 1) p.2 =
          F θ₁ l p.1 * ((F θ₁ l p.1 - F θ₁ (l - 1) p.1) +
            (F θ₁ (l - 1) p.1 - F θ₁ (l - 1) p.2) +
            (F θ₁ (l - 1) p.2 - F θ₂ (l - 1) p.2)) := by ring
      rw [hsp, abs_mul]
      have h3 := hF_hol θ₂ θ₁ (l - 1) p.2
      rw [abs_sub_comm θ₂ θ₁, abs_sub_comm (F θ₂ (l - 1) p.2)] at h3
      have hinner :
          |(F θ₁ l p.1 - F θ₁ (l - 1) p.1) + (F θ₁ (l - 1) p.1 - F θ₁ (l - 1) p.2) +
              (F θ₁ (l - 1) p.2 - F θ₂ (l - 1) p.2)| ≤
          CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) +
            CF_lip * hA1.D p.1 p.2 +
            CF_hol * |θ₁ - θ₂| ^ hA1.zeta * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) := by
        have ht1 := (abs_add_le
            ((F θ₁ l p.1 - F θ₁ (l - 1) p.1) + (F θ₁ (l - 1) p.1 - F θ₁ (l - 1) p.2))
            (F θ₁ (l - 1) p.2 - F θ₂ (l - 1) p.2)).trans
          (add_le_add (abs_add_le _ _) (le_refl _))
        have ht2 := add_le_add (add_le_add (hF_pert θ₁ l hl ΔH hΔH hdiff_H p.1)
          (hF_lip θ₁ (l - 1) p.1 p.2)) h3
        exact ht1.trans ht2
      have hm1 := mul_le_mul (hF_sup θ₁ l p.1) hinner (abs_nonneg _)
        (mul_nonneg hCF_sup.le
          (Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ₁ l).one_le p.1)).le _))
      have hm2 :
          (CF_sup * (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) *
            (CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) +
              CF_lip * hA1.D p.1 p.2 +
              CF_hol * |θ₁ - θ₂| ^ hA1.zeta * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) =
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * hA1.V_level θ₁ l p.1 +
            CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
            CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
              ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) *
                (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) := by
        have hv1 := hhalf_sq θ₁ l p.1
        calc _ = CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
                ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) ^ 2 +
              CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
              CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
                ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) *
                  (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) := by ring
          _ = _ := by rw [hv1]
      have hm3 := add_le_add_right
        (mul_le_mul_of_nonneg_left (hamgm θ₁ l θ₂ (l - 1) p.1 p.2)
          (mul_nonneg (mul_nonneg hCF_sup.le hCF_hol.le) hth_nn))
        (CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * hA1.V_level θ₁ l p.1 +
          CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2))
      exact hm1.trans (hm2.trans_le hm3)
    have hdom1 : Integrable (fun p : X × X ↦
        CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * hA1.V_level θ₁ l p.1 +
          CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2)) πc :=
      ((hV1_int.const_mul _).add (hV1_D_int.const_mul _)).add
        (((hV1_int.add hV2_int).div_const 2).const_mul _)
    have hint1_mono := abs_integral_le_integral_abs.trans
      (integral_mono (hF1_sq_int.sub hF12_int).norm hdom1 hpt1)
    have hint1_eq : ∫ p : X × X,
        (CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * hA1.V_level θ₁ l p.1 +
          CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2)) ∂πc =
        CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ∫ p : X × X, hA1.V_level θ₁ l p.1 ∂πc +
          CF_sup * CF_lip *
            ∫ p : X × X, (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2 ∂πc +
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ∫ p : X × X, (hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2 ∂πc := by
      have h12 := integral_add
        (f := fun p : X × X ↦
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * hA1.V_level θ₁ l p.1)
        (g := fun p : X × X ↦
          CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2))
        (hV1_int.const_mul _) (hV1_D_int.const_mul _)
      have h123 := integral_add
        (f := fun p : X × X ↦
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * hA1.V_level θ₁ l p.1 +
            CF_sup * CF_lip * ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2))
        (g := fun p : X × X ↦
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2))
        ((hV1_int.const_mul _).add (hV1_D_int.const_mul _))
        (((hV1_int.add hV2_int).div_const 2).const_mul _)
      rw [h123, h12, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hint1_eq, hI_V1] at hint1_mono
    have hbound1 :
        CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) +
          CF_sup * CF_lip *
            ∫ p : X × X, (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2 ∂πc +
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ∫ p : X × X, (hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2 ∂πc ≤
        C * MV * ((dyadicStep l) ^ hA1.beta + ΔH + |θ₁ - θ₂| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
      have ha := mul_le_mul_of_nonneg_left (le_max_left
        (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
        (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))))
        (mul_nonneg (mul_nonneg hCF_sup.le hCF_pert.le) (add_nonneg hdy_nn hΔH))
      have hb := mul_le_mul_of_nonneg_left hcs1 (mul_nonneg hCF_sup.le hCF_lip.le)
      have hc := mul_le_mul_of_nonneg_left havg_le
        (mul_nonneg (mul_nonneg hCF_sup.le hCF_hol.le) hth_nn)
      have hD_nn : 0 ≤ Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) := Real.sqrt_nonneg _
      have hid :
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * MV +
            CF_sup * CF_lip * (MV * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) +
            CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * MV ≤
          C * MV * ((dyadicStep l) ^ hA1.beta + ΔH + |θ₁ - θ₂| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
        have hCp : CF_sup * CF_pert ≤ C :=
          mul_le_mul_of_nonneg_left (by linarith) hCF_sup.le
        have hCl : CF_sup * CF_lip ≤ C :=
          mul_le_mul_of_nonneg_left (by linarith) hCF_sup.le
        have hCh : CF_sup * CF_hol ≤ C :=
          mul_le_mul_of_nonneg_left (by linarith) hCF_sup.le
        have t1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCp (add_nonneg hdy_nn hΔH)) hMV_nn
        have t2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCl hD_nn) hMV_nn
        have t3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCh hth_nn) hMV_nn
        calc _ = CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * MV +
              CF_sup * CF_lip * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) * MV +
              CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * MV := by ring
          _ ≤ C * ((dyadicStep l) ^ hA1.beta + ΔH) * MV +
              C * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) * MV +
              C * |θ₁ - θ₂| ^ hA1.zeta * MV := add_le_add (add_le_add t1 t2) t3
          _ = _ := by ring
      exact (add_le_add (add_le_add ha hb) hc).trans hid
    exact hint1_mono.trans hbound1
  · have hpt2 : ∀ p : X × X,
        |(F θ₂ (l - 1) p.2) ^ 2 - F θ₁ l p.1 * F θ₂ (l - 1) p.2| ≤
        CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * hA1.V_level θ₂ (l - 1) p.2 +
          CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2) := by
      intro p
      have hsp : (F θ₂ (l - 1) p.2) ^ 2 - F θ₁ l p.1 * F θ₂ (l - 1) p.2 =
          F θ₂ (l - 1) p.2 * ((F θ₂ (l - 1) p.2 - F θ₁ (l - 1) p.2) +
            (F θ₁ (l - 1) p.2 - F θ₁ (l - 1) p.1) +
            (F θ₁ (l - 1) p.1 - F θ₁ l p.1)) := by ring
      rw [hsp, abs_mul]
      have h1 := hF_hol θ₂ θ₁ (l - 1) p.2
      rw [abs_sub_comm θ₂ θ₁] at h1
      have h2 := (hF_lip θ₁ (l - 1) p.2 p.1).trans
        (mul_le_mul_of_nonneg_left (hD_symm p.1 p.2) hCF_lip.le)
      have h3 := hF_pert θ₁ l hl ΔH hΔH hdiff_H p.1
      rw [abs_sub_comm (F θ₁ l p.1)] at h3
      have hinner :
          |(F θ₂ (l - 1) p.2 - F θ₁ (l - 1) p.2) + (F θ₁ (l - 1) p.2 - F θ₁ (l - 1) p.1) +
              (F θ₁ (l - 1) p.1 - F θ₁ l p.1)| ≤
          CF_hol * |θ₁ - θ₂| ^ hA1.zeta * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) +
            CF_lip * hA1.D p.1 p.2 +
            CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
              (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) := by
        have ht1 := (abs_add_le
            ((F θ₂ (l - 1) p.2 - F θ₁ (l - 1) p.2) + (F θ₁ (l - 1) p.2 - F θ₁ (l - 1) p.1))
            (F θ₁ (l - 1) p.1 - F θ₁ l p.1)).trans
          (add_le_add (abs_add_le _ _) (le_refl _))
        exact ht1.trans (add_le_add (add_le_add h1 h2) h3)
      have hm1 := mul_le_mul (hF_sup θ₂ (l - 1) p.2) hinner (abs_nonneg _)
        (mul_nonneg hCF_sup.le
          (Real.rpow_nonneg
            (zero_lt_one.trans_le ((hA1.drift_level θ₂ (l - 1)).one_le p.2)).le _))
      have hm2 :
          (CF_sup * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) *
            (CF_hol * |θ₁ - θ₂| ^ hA1.zeta * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) +
              CF_lip * hA1.D p.1 p.2 +
              CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
                (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) =
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * hA1.V_level θ₂ (l - 1) p.2 +
            CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
            CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
              ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) *
                (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) := by
        have hv2 := hhalf_sq θ₂ (l - 1) p.2
        calc _ = CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
                ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) ^ 2 +
              CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
              CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
                ((hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2) *
                  (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) := by ring
          _ = _ := by rw [hv2]
      have hm3 := add_le_add_right
        (mul_le_mul_of_nonneg_left (hamgm θ₁ l θ₂ (l - 1) p.1 p.2)
          (mul_nonneg (mul_nonneg hCF_sup.le hCF_pert.le) (add_nonneg hdy_nn hΔH)))
        (CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * hA1.V_level θ₂ (l - 1) p.2 +
          CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2))
      exact hm1.trans (hm2.trans_le hm3)
    have hdom2 : Integrable (fun p : X × X ↦
        CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * hA1.V_level θ₂ (l - 1) p.2 +
          CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2)) πc :=
      ((hV2_int.const_mul _).add (hV2_D_int.const_mul _)).add
        (((hV1_int.add hV2_int).div_const 2).const_mul _)
    have hint2_mono := abs_integral_le_integral_abs.trans
      (integral_mono (hF2_sq_int.sub hF12_int).norm hdom2 hpt2)
    have hint2_eq : ∫ p : X × X,
        (CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * hA1.V_level θ₂ (l - 1) p.2 +
          CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2) +
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2)) ∂πc =
        CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ∫ p : X × X, hA1.V_level θ₂ (l - 1) p.2 ∂πc +
          CF_sup * CF_lip *
            ∫ p : X × X, (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2 ∂πc +
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ∫ p : X × X, (hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2 ∂πc := by
      have h12 := integral_add
        (f := fun p : X × X ↦ CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * hA1.V_level θ₂ (l - 1) p.2)
        (g := fun p : X × X ↦
          CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2))
        (hV2_int.const_mul _) (hV2_D_int.const_mul _)
      have h123 := integral_add
        (f := fun p : X × X ↦
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * hA1.V_level θ₂ (l - 1) p.2 +
            CF_sup * CF_lip * ((hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2))
        (g := fun p : X × X ↦
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ((hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2))
        ((hV2_int.const_mul _).add (hV2_D_int.const_mul _))
        (((hV1_int.add hV2_int).div_const 2).const_mul _)
      rw [h123, h12, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hint2_eq, hI_V2] at hint2_mono
    have hbound2 :
        CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta *
            ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) +
          CF_sup * CF_lip *
            ∫ p : X × X, (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2) * hA1.D p.1 p.2 ∂πc +
          CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) *
            ∫ p : X × X, (hA1.V_level θ₁ l p.1 + hA1.V_level θ₂ (l - 1) p.2) / 2 ∂πc ≤
        C * MV * ((dyadicStep l) ^ hA1.beta + ΔH + |θ₁ - θ₂| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
      have ha := mul_le_mul_of_nonneg_left (le_max_right
        (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
        (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))))
        (mul_nonneg (mul_nonneg hCF_sup.le hCF_hol.le) hth_nn)
      have hb := mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hCF_sup.le hCF_lip.le)
      have hc := mul_le_mul_of_nonneg_left havg_le
        (mul_nonneg (mul_nonneg hCF_sup.le hCF_pert.le) (add_nonneg hdy_nn hΔH))
      have hD_nn : 0 ≤ Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) := Real.sqrt_nonneg _
      have hid :
          CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * MV +
            CF_sup * CF_lip * (MV * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) +
            CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * MV ≤
          C * MV * ((dyadicStep l) ^ hA1.beta + ΔH + |θ₁ - θ₂| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)) := by
        have hCp : CF_sup * CF_pert ≤ C :=
          mul_le_mul_of_nonneg_left (by linarith) hCF_sup.le
        have hCl : CF_sup * CF_lip ≤ C :=
          mul_le_mul_of_nonneg_left (by linarith) hCF_sup.le
        have hCh : CF_sup * CF_hol ≤ C :=
          mul_le_mul_of_nonneg_left (by linarith) hCF_sup.le
        have t1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCh hth_nn) hMV_nn
        have t2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCl hD_nn) hMV_nn
        have t3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCp (add_nonneg hdy_nn hΔH)) hMV_nn
        calc _ = CF_sup * CF_hol * |θ₁ - θ₂| ^ hA1.zeta * MV +
              CF_sup * CF_lip * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) * MV +
              CF_sup * CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * MV := by ring
          _ ≤ C * |θ₁ - θ₂| ^ hA1.zeta * MV +
              C * Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) * MV +
              C * ((dyadicStep l) ^ hA1.beta + ΔH) * MV := add_le_add (add_le_add t1 t2) t3
          _ = _ := by ring
      exact (add_le_add (add_le_add ha hb) hc).trans hid
    exact hint2_mono.trans hbound2

end CoupledCrossMoments

end Papers.arxiv_2504_06603
