module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisia Medvedeva, Alessio Franci, Fernando
   Castaños, "Formalizing Neuromorphic Control Systems: A General Proposal and A Rhythmic Case
   Study", arXiv:2506.10203 (v1), https://arxiv.org/abs/2506.10203. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DescribingFunction
public import Papers.arxiv_2506_10203.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Rhythmic Neuromorphic Control Design

This module formalizes Section 3 (Rhythmic Neuromorphic Control Design) of Taisia Medvedeva,
Alessio Franci, and Fernando Castaños, *Formalizing Neuromorphic Control Systems: A General
Proposal and A Rhythmic Case Study* (`arXiv:2506.10203v1`), on top of the canonical definitions
in `Papers.«arxiv-2506.10203».Defs` and `PaperLib.Optimization.Control.DescribingFunction`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2506.10203».mem_actuationEvents_sinusoid_add_period`,
  `Papers.«arxiv-2506.10203».mem_actuationEvents_sinusoid_add_half_period`,
  `Papers.«arxiv-2506.10203».actuationPolarity_sinusoid_add_period`,
  `Papers.«arxiv-2506.10203».actuationPolarity_sinusoid_add_half_period`,
  `Papers.«arxiv-2506.10203».controlSignal_periodic`, and
  `Papers.«arxiv-2506.10203».controlSignal_add_half_period`: fast-timescale periodicity and
  half-wave anti-symmetry of the burst control signal under sinusoidal plant output.
* `Papers.«arxiv-2506.10203».actuationEvents_inter_Icc_finite`,
  `Papers.«arxiv-2506.10203».controlSignal_summable_of_finite_per_period`,
  `Papers.«arxiv-2506.10203».intervalIntegrable_controlSignal_of_finite_per_period`,
  `Papers.«arxiv-2506.10203».intervalIntegrable_controlSignal_mul_cos_of_finite_per_period`, and
  `Papers.«arxiv-2506.10203».intervalIntegrable_controlSignal_mul_sin_of_finite_per_period`:
  finite-support summability and genuine interval integrability from finiteness of actuation
  events per period.
* `Papers.«arxiv-2506.10203».describingFunction_eq_paperLib` and
  `Papers.«arxiv-2506.10203».satisfiesHarmonicBalance_iff_isHarmonicBalanceSol`: bridges to the
  canonical describing-function and harmonic-balance API in
  `PaperLib.Optimization.Control.DescribingFunction`.
* `Papers.«arxiv-2506.10203».fourierA0_eq_zero_of_half_period_antisymm`,
  `Papers.«arxiv-2506.10203».fourierA0_eq_zero`, and
  `Papers.«arxiv-2506.10203».describingFunction_wellDefined`: vanishing DC Fourier component and
  well-definedness of the fast-timescale describing function.
* `Papers.«arxiv-2506.10203».integrableOn_adaptiveImpulseResponse_mul_cexp`,
  `Papers.«arxiv-2506.10203».laplaceTransform_adaptiveImpulseResponse`,
  `Papers.«arxiv-2506.10203».exp_first_order_add`, and
  `Papers.«arxiv-2506.10203».adaptiveImpulseResponse_add`: Laplace transform and multiplicative
  semigroup factorization of the first-order low-pass adaptive impulse response.
* `Papers.arxiv_2506_10203.causalBurstWidth_step_eq`,
  `Papers.arxiv_2506_10203.beta_recursion`,
  `Papers.arxiv_2506_10203.setSignum_sub_comp_of_strictMonoOn`,
  `Papers.arxiv_2506_10203.setSignum_sub_comp_of_strictMono`,
  `Papers.arxiv_2506_10203.beta_recursion_of_strictMonoOn`,
  `Papers.arxiv_2506_10203.beta_recursion_of_strictMono`, and
  `Papers.arxiv_2506_10203.beta_recursion_of_strictMonoOn_witness`: exact discrete-time burst-width
  recursion, its strictly monotonic simplification on arbitrary adaptation event sets, and a
  concrete term-level witness.

## Source correspondence

* Section 3.1, Assumption 1 & Proposition 1 (`main.tex:288-340`):
  `mem_actuationEvents_sinusoid_add_period`, `mem_actuationEvents_sinusoid_add_half_period`,
  `actuationPolarity_sinusoid_add_period`, `actuationPolarity_sinusoid_add_half_period`,
  `controlSignal_periodic`, `controlSignal_add_half_period`,
  `actuationEvents_inter_Icc_finite`, `controlSignal_summable_of_finite_per_period`,
  `intervalIntegrable_controlSignal_of_finite_per_period`,
  `intervalIntegrable_controlSignal_mul_cos_of_finite_per_period`,
  `intervalIntegrable_controlSignal_mul_sin_of_finite_per_period`,
  `describingFunction_eq_paperLib`, `satisfiesHarmonicBalance_iff_isHarmonicBalanceSol`,
  `fourierA0_eq_zero_of_half_period_antisymm`, `fourierA0_eq_zero`,
  `describingFunction_wellDefined`
* Section 3.2, Assumption 3, `eq:low_pass`, `eq:group_h`, `eq:h_1_order`
  (`main.tex:375-397`):
  `integrableOn_adaptiveImpulseResponse_mul_cexp`, `laplaceTransform_adaptiveImpulseResponse`,
  `exp_first_order_add`, `adaptiveImpulseResponse_add`
* Section 3.2, Proposition 2 (`prop:recursion`, `eq:beta_recursion`) and Corollary 1
  (`cor:recusion`, `eq:beta_recursion_2`) (`main.tex:399-429`):
  `causalBurstWidth_step_eq`, `beta_recursion`, `setSignum_sub_comp_of_strictMonoOn`,
  `setSignum_sub_comp_of_strictMono`, `beta_recursion_of_strictMonoOn`,
  `beta_recursion_of_strictMono`, `beta_recursion_of_strictMonoOn_witness`
-/

public section

namespace Papers.arxiv_2506_10203

open Set Filter Topology MeasureTheory

/-! ### Fast-timescale periodicity and half-wave anti-symmetry -/

/-- For a sinusoidal input $y(t) = A \sin(\omega t)$ with $\omega \ne 0$, the actuation event set
is invariant under translation by a full period $2\pi/\omega$. -/
lemma mem_actuationEvents_sinusoid_add_period (g_a : ℝ → ℝ → ℝ) {A ω : ℝ} (hω : ω ≠ 0)
    (τ : ℝ) :
    τ + 2 * Real.pi / ω ∈ actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ↔
      τ ∈ actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) := by
  simp only [mem_actuationEvents_iff, sinusoid_add_period hω, sinusoidDeriv_add_period hω]

/-- For an odd-symmetric actuation trigger and sinusoidal input $y(t) = A \sin(\omega t)$ with
$\omega \ne 0$, the actuation event set is invariant under translation by a half period
$\pi/\omega$. -/
lemma mem_actuationEvents_sinusoid_add_half_period {g_a α_hat_a : ℝ → ℝ → ℝ}
    (hspec : ActuationEventSpec g_a α_hat_a) {A ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    τ + Real.pi / ω ∈ actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ↔
      τ ∈ actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) := by
  simp only [mem_actuationEvents_iff, sinusoid_add_half_period hω,
    sinusoidDeriv_add_half_period hω]
  exact (hspec.zero_symm (sinusoid A ω τ) (sinusoidDeriv A ω τ)).symm

/-- For a sinusoidal input $y(t) = A \sin(\omega t)$ with $\omega \ne 0$, the actuation polarity is
periodic with period $2\pi/\omega$. -/
lemma actuationPolarity_sinusoid_add_period (α_hat_a : ℝ → ℝ → ℝ) {A ω : ℝ} (hω : ω ≠ 0)
    (τ : ℝ) :
    actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω) (τ + 2 * Real.pi / ω) =
      actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω) τ := by
  simp only [actuationPolarity_apply, sinusoid_add_period hω, sinusoidDeriv_add_period hω]

/-- For an odd-symmetric actuation polarity map and sinusoidal input $y(t) = A \sin(\omega t)$ with
$\omega \ne 0$, shifting by a half period $\pi/\omega$ negates the actuation polarity. -/
lemma actuationPolarity_sinusoid_add_half_period {g_a α_hat_a : ℝ → ℝ → ℝ}
    (hspec : ActuationEventSpec g_a α_hat_a) {A ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω) (τ + Real.pi / ω) =
      -actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω) τ := by
  simp only [actuationPolarity_apply, sinusoid_add_half_period hω,
    sinusoidDeriv_add_half_period hω, hspec.polarity_odd]

/-- For a sinusoidal input $y(t) = A \sin(\omega t)$ with $\omega \ne 0$ and constant burst width
$\beta$, the neuromorphic control signal $u(t)$ is periodic with period $2\pi/\omega$. -/
theorem controlSignal_periodic (g_a α_hat_a : ℝ → ℝ → ℝ) {A ω : ℝ} (hω : ω ≠ 0) (β : ℝ) :
    Function.Periodic
      (controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
        (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β))
      (2 * Real.pi / ω) := by
  intro t
  rw [controlSignal_def, controlSignal_def]
  let S := actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω)
  let T := 2 * Real.pi / ω
  have hmem : ∀ τ : ℝ, τ + T ∈ S ↔ τ ∈ S :=
    mem_actuationEvents_sinusoid_add_period g_a hω
  let e : S ≃ S :=
    { toFun := fun x ↦ ⟨x.1 + T, (hmem x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1 - T, (hmem (x.1 - T)).mp (by simp [sub_add_cancel, x.2])⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  rw [← Equiv.tsum_eq e]
  congr 1
  ext x
  simp only [e, Equiv.coe_fn_mk, T]
  rw [actuationPolarity_sinusoid_add_period α_hat_a hω x.1,
    burstPulse_add_right β x.1 t (2 * Real.pi / ω)]

/-- Under odd-symmetric actuation events and polarities, a sinusoidal input
$y(t) = A \sin(\omega t)$ with $\omega \ne 0$ and constant burst width $\beta$ produces a
half-wave anti-symmetric control signal $u(t + \pi/\omega) = -u(t)$. -/
theorem controlSignal_add_half_period {g_a α_hat_a : ℝ → ℝ → ℝ}
    (hspec : ActuationEventSpec g_a α_hat_a) {A ω : ℝ} (hω : ω ≠ 0) (β t : ℝ) :
    controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
        (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β)
        (t + Real.pi / ω) =
      -controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
        (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β) t := by
  rw [controlSignal_def, controlSignal_def]
  let S := actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω)
  let H := Real.pi / ω
  have hmem : ∀ τ : ℝ, τ + H ∈ S ↔ τ ∈ S :=
    mem_actuationEvents_sinusoid_add_half_period hspec hω
  let e : S ≃ S :=
    { toFun := fun x ↦ ⟨x.1 + H, (hmem x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1 - H, (hmem (x.1 - H)).mp (by simp [sub_add_cancel, x.2])⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  rw [← Equiv.tsum_eq e, ← tsum_neg]
  congr 1
  ext x
  simp only [e, Equiv.coe_fn_mk, H]
  rw [actuationPolarity_sinusoid_add_half_period hspec hω x.1,
    burstPulse_add_right β x.1 t (Real.pi / ω), neg_mul]

/-! ### Finite-support summability and interval integrability -/

private lemma mem_actuationEvents_sinusoid_add_int_mul_period (g_a : ℝ → ℝ → ℝ)
    {A ω : ℝ} (hω : ω ≠ 0) (k : ℤ) (τ : ℝ) :
    τ + (k : ℝ) * (2 * Real.pi / ω) ∈
        actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ↔
      τ ∈ actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) := by
  have harg : ω * (τ + (k : ℝ) * (2 * Real.pi / ω)) = ω * τ + (k : ℝ) * (2 * Real.pi) := by
    field_simp [hω]
  have hsin : sinusoid A ω (τ + (k : ℝ) * (2 * Real.pi / ω)) = sinusoid A ω τ := by
    rw [sinusoid_apply, sinusoid_apply, harg, Real.sin_add_int_mul_two_pi]
  have hcos : sinusoidDeriv A ω (τ + (k : ℝ) * (2 * Real.pi / ω)) = sinusoidDeriv A ω τ := by
    rw [sinusoidDeriv_apply, sinusoidDeriv_apply, harg, Real.cos_add_int_mul_two_pi]
  simp only [mem_actuationEvents_iff, hsin, hcos]

/-- If the sinusoidal actuation event set has finitely many events in one period $[0, 2\pi/\omega)$,
then it has finitely many events in every compact interval $[a, b]$. -/
theorem actuationEvents_inter_Icc_finite (g_a : ℝ → ℝ → ℝ) {A ω : ℝ} (hω : 0 < ω)
    (hfin :
      (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Ico 0 (2 * Real.pi / ω)).Finite)
    (a b : ℝ) :
    (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩ Icc a b).Finite := by
  let S := actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω)
  let T := 2 * Real.pi / ω
  have hT : 0 < T := div_pos (by positivity) hω
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  let K : Set ℤ := Icc ⌊a / T⌋ ⌊b / T⌋
  have hK : K.Finite := Set.finite_Icc ⌊a / T⌋ ⌊b / T⌋
  have hU : (⋃ k ∈ K, (fun r : ℝ ↦ r + (k : ℝ) * T) '' (S ∩ Ico 0 T)).Finite :=
    hK.biUnion (fun _ _ ↦ hfin.image _)
  apply hU.subset
  intro τ ⟨hτS, ha, hb⟩
  let k : ℤ := ⌊τ / T⌋
  have hkK : k ∈ K :=
    ⟨Int.floor_mono (div_le_div_of_nonneg_right ha (le_of_lt hT)),
      Int.floor_mono (div_le_div_of_nonneg_right hb (le_of_lt hT))⟩
  have hk_le : (k : ℝ) * T ≤ τ := by
    have h1 : (k : ℝ) ≤ τ / T := Int.floor_le (τ / T)
    exact (le_div_iff₀ hT).mp h1
  have hk_lt : τ < ((k : ℝ) + 1) * T := by
    have h1 : τ / T < (k : ℝ) + 1 := Int.lt_floor_add_one (τ / T)
    exact (div_lt_iff₀ hT).mp h1
  have hr_mem : τ - (k : ℝ) * T ∈ S ∩ Ico 0 T := by
    refine ⟨?_, by linarith, by linarith⟩
    have hshift : τ - (k : ℝ) * T = τ + ((-k : ℤ) : ℝ) * T := by push_cast; ring
    rw [hshift]
    exact (mem_actuationEvents_sinusoid_add_int_mul_period g_a hω_ne (-k) τ).mpr hτS
  exact Set.mem_biUnion hkK ⟨τ - (k : ℝ) * T, hr_mem, by ring⟩

/-- When a sinusoidal actuation event set has finitely many events per period, the burst-pulse
series defining the control signal $u(t)$ has finite support and is therefore summable at every
instant $t \in \mathbb{R}$. -/
theorem controlSignal_summable_of_finite_per_period (g_a α_hat_a : ℝ → ℝ → ℝ)
    {A ω : ℝ} (hω : 0 < ω) (β : ℝ)
    (hfin :
      (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Ico 0 (2 * Real.pi / ω)).Finite)
    (t : ℝ) :
    Summable (fun τ : actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ↦
      actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω) τ *
        burstPulse β τ t) := by
  let S := actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω)
  let f : S → ℝ := fun τ ↦
    actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω) τ * burstPulse β τ t
  have hIcc : (S ∩ Icc (t - max β 0) t).Finite :=
    actuationEvents_inter_Icc_finite g_a hω hfin (t - max β 0) t
  have hsupp : (Function.support f).Finite := by
    have hpre : ((Subtype.val : S → ℝ) ⁻¹' (S ∩ Icc (t - max β 0) t)).Finite :=
      hIcc.preimage Subtype.val_injective.injOn
    apply hpre.subset
    intro τ hτ
    have hbp : burstPulse β τ.1 t ≠ 0 := by
      intro h0
      exact hτ (by simp [f, h0])
    have hmem : τ.1 ≤ t ∧ t ≤ τ.1 + β := by
      by_contra hnot
      exact hbp (burstPulse_of_not_mem hnot)
    refine ⟨τ.2, ?_, hmem.1⟩
    linarith [le_max_left β 0, hmem.2]
  classical
  refine summable_of_ne_finset_zero (s := hsupp.toFinset) ?_
  intro τ hτ
  by_contra hf
  exact hτ ((Set.Finite.mem_toFinset hsupp).mpr hf)

private lemma burstPulse_eq_indicator (β τ : ℝ) :
    burstPulse β τ = (Icc τ (τ + β)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext t
  rw [burstPulse_def, Set.indicator_apply]
  simp [Set.mem_Icc]

private lemma intervalIntegrable_burstPulse (β τ a b : ℝ) :
    IntervalIntegrable (burstPulse β τ) volume a b := by
  rw [burstPulse_eq_indicator]
  have hc : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b := intervalIntegrable_const
  exact ⟨hc.1.indicator measurableSet_Icc, hc.2.indicator measurableSet_Icc⟩

/-- When a sinusoidal actuation event set has finitely many events per period, the neuromorphic
burst control signal $u(t)$ agrees on every compact interval with a finite sum of rectangular
burst pulses and is therefore interval-integrable on every interval $[a, b]$. -/
theorem intervalIntegrable_controlSignal_of_finite_per_period (g_a α_hat_a : ℝ → ℝ → ℝ)
    {A ω : ℝ} (hω : 0 < ω) (β : ℝ)
    (hfin :
      (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Ico 0 (2 * Real.pi / ω)).Finite)
    (a b : ℝ) :
    IntervalIntegrable
      (controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
        (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β))
      volume a b := by
  classical
  let S := actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω)
  let α := actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)
  let I := Icc (min a b - max β 0) (max a b)
  have hF_fin : (S ∩ I).Finite :=
    actuationEvents_inter_Icc_finite g_a hω hfin (min a b - max β 0) (max a b)
  let F : Finset ℝ := hF_fin.toFinset
  let g : ℝ → ℝ := fun t ↦ ∑ τ ∈ F, α τ * burstPulse β τ t
  have hg : IntervalIntegrable g volume a b := by
    have hsum := IntervalIntegrable.sum (f := fun τ t ↦ α τ * burstPulse β τ t) F (fun τ _ ↦
      (intervalIntegrable_burstPulse β τ a b).const_mul (α τ))
    convert hsum using 1
    ext t
    exact (Finset.sum_apply t F (fun τ t ↦ α τ * burstPulse β τ t)).symm
  have heq : ∀ t ∈ uIcc a b, controlSignal S α (fun _ ↦ β) t = g t := by
    intro t ht
    rw [controlSignal_def, tsum_subtype S (fun τ ↦ α τ * burstPulse β τ t)]
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl (fun τ hτ ↦ ?_)
      have hτS : τ ∈ S := ((Set.Finite.mem_toFinset hF_fin).mp hτ).1
      simp [Set.indicator_of_mem hτS]
    · intro τ hτF
      by_cases hτS : τ ∈ S
      · have hnotI : τ ∉ I := by
          intro hτI
          exact hτF ((Set.Finite.mem_toFinset hF_fin).mpr ⟨hτS, hτI⟩)
        have hnot_bp : ¬(τ ≤ t ∧ t ≤ τ + β) := by
          rintro ⟨h1, h2⟩
          apply hnotI
          refine ⟨?_, le_trans h1 ht.2⟩
          linarith [ht.1, le_max_left β 0]
        simp [Set.indicator_of_mem hτS, burstPulse_of_not_mem hnot_bp]
      · simp [Set.indicator_of_notMem hτS]
  exact ⟨hg.1.congr_fun
      (fun t ht ↦ (heq t (Ioc_subset_Icc_self.trans Icc_subset_uIcc ht)).symm) measurableSet_Ioc,
    hg.2.congr_fun
      (fun t ht ↦ (heq t (Ioc_subset_Icc_self.trans Icc_subset_uIcc' ht)).symm) measurableSet_Ioc⟩

/-- Under finitely many actuation events per period, $t \mapsto u(t) \cos(\omega t)$ is
interval-integrable over one period $[0, 2\pi/\omega]$. -/
theorem intervalIntegrable_controlSignal_mul_cos_of_finite_per_period
    (g_a α_hat_a : ℝ → ℝ → ℝ) {A ω : ℝ} (hω : 0 < ω) (β : ℝ)
    (hfin :
      (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Ico 0 (2 * Real.pi / ω)).Finite) :
    IntervalIntegrable
      (fun t ↦
        controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
          (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β) t *
          Real.cos (ω * t))
      volume 0 (2 * Real.pi / ω) := by
  have hu := intervalIntegrable_controlSignal_of_finite_per_period g_a α_hat_a hω β hfin 0
    (2 * Real.pi / ω)
  have hcos : Continuous (fun t : ℝ ↦ Real.cos (ω * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  exact hu.mul_continuousOn hcos.continuousOn

/-- Under finitely many actuation events per period, $t \mapsto u(t) \sin(\omega t)$ is
interval-integrable over one period $[0, 2\pi/\omega]$. -/
theorem intervalIntegrable_controlSignal_mul_sin_of_finite_per_period
    (g_a α_hat_a : ℝ → ℝ → ℝ) {A ω : ℝ} (hω : 0 < ω) (β : ℝ)
    (hfin :
      (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Ico 0 (2 * Real.pi / ω)).Finite) :
    IntervalIntegrable
      (fun t ↦
        controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
          (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β) t *
          Real.sin (ω * t))
      volume 0 (2 * Real.pi / ω) := by
  have hu := intervalIntegrable_controlSignal_of_finite_per_period g_a α_hat_a hω β hfin 0
    (2 * Real.pi / ω)
  have hsin : Continuous (fun t : ℝ ↦ Real.sin (ω * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact hu.mul_continuousOn hsin.continuousOn

/-! ### Bridges to canonical describing-function theory -/

/-- The time-domain describing function $N_\beta(A, \omega) = (b_1 + j a_1) / A$ agrees with the
canonical angle-domain describing function of $\theta \mapsto u(\theta / \omega)$ in
`PaperLib.Optimization.Control.DescribingFunction`. -/
theorem describingFunction_eq_paperLib {ω : ℝ} (hω : 0 < ω) (A : ℝ) (u : ℝ → ℝ)
    (hint : IntervalIntegrable u volume 0 (2 * Real.pi / ω)) :
    describingFunction A ω u =
      Optimization.Control.describingFunction (fun θ ↦ u (θ / ω)) A := by
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hψ : IntervalIntegrable (fun θ ↦ u (θ / ω)) volume 0 (2 * Real.pi) := by
    have hcomp := hint.comp_mul_left (c := ω⁻¹)
    have h0 : (0 : ℝ) / ω⁻¹ = 0 := by simp
    have h2pi : (2 * Real.pi / ω) / ω⁻¹ = 2 * Real.pi := by field_simp [hω_ne]
    rw [h0, h2pi] at hcomp
    simpa [div_eq_inv_mul] using hcomp
  have hsin_sub :
      (∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t * Real.sin (ω * t)) =
        ω⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (θ / ω) * Real.sin θ := by
    have hcomp :=
      intervalIntegral.integral_comp_mul_left (fun θ ↦ u (θ / ω) * Real.sin θ) (a := (0 : ℝ))
        (b := 2 * Real.pi / ω) hω_ne
    have h0 : ω * (0 : ℝ) = 0 := mul_zero ω
    have h2pi : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp [hω_ne]
    rw [h0, h2pi, smul_eq_mul] at hcomp
    have hfun : (fun t ↦ u (ω * t / ω) * Real.sin (ω * t)) = fun t ↦ u t * Real.sin (ω * t) := by
      ext t
      rw [mul_div_cancel_left₀ t hω_ne]
    rw [hfun] at hcomp
    exact hcomp
  have hcos_sub :
      (∫ t in (0 : ℝ)..(2 * Real.pi / ω), u t * Real.cos (ω * t)) =
        ω⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (θ / ω) * Real.cos θ := by
    have hcomp :=
      intervalIntegral.integral_comp_mul_left (fun θ ↦ u (θ / ω) * Real.cos θ) (a := (0 : ℝ))
        (b := 2 * Real.pi / ω) hω_ne
    have h0 : ω * (0 : ℝ) = 0 := mul_zero ω
    have h2pi : ω * (2 * Real.pi / ω) = 2 * Real.pi := by field_simp [hω_ne]
    rw [h0, h2pi, smul_eq_mul] at hcomp
    have hfun : (fun t ↦ u (ω * t / ω) * Real.cos (ω * t)) = fun t ↦ u t * Real.cos (ω * t) := by
      ext t
      rw [mul_div_cancel_left₀ t hω_ne]
    rw [hfun] at hcomp
    exact hcomp
  apply Complex.ext
  · rw [describingFunction_apply, Optimization.Control.re_describingFunction A hψ,
      Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, fourierB1_def, hsin_sub]
    simp only [zero_mul, one_mul, sub_zero, add_zero]
    field_simp [hω_ne]
  · rw [describingFunction_apply, Optimization.Control.im_describingFunction A hψ,
      Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, fourierA1_def, hcos_sub]
    simp only [zero_mul, one_mul, zero_add]
    field_simp [hω_ne]

/-- Equivalence between the positive-feedback harmonic balance equation
$N_\beta(A, \omega) P(j\omega) - 1 = 0$ and the canonical negative-feedback harmonic balance
predicate `Optimization.Control.IsHarmonicBalanceSol` with plant frequency response
$\omega' \mapsto -P(j\omega')$. -/
theorem satisfiesHarmonicBalance_iff_isHarmonicBalanceSol (N : ℝ → ℝ → ℂ) (P : ℂ → ℂ)
    (A ω : ℝ) :
    SatisfiesHarmonicBalance N P A ω ↔
      Optimization.Control.IsHarmonicBalanceSol (fun A' ↦ N A' ω)
        (fun ω' ↦ -P (Complex.I * (ω' : ℂ))) A ω := by
  rw [satisfiesHarmonicBalance_iff, Optimization.Control.isHarmonicBalanceSol_iff]
  constructor <;> intro h <;> linear_combination -h

/-! ### Vanishing DC component and describing-function well-definedness -/

/-- Any signal $u : \mathbb{R} \to \mathbb{R}$ with half-period anti-symmetry
$u(t + \pi/\omega) = -u(t)$ that is integrable on $[0, \pi/\omega]$ has zero average over one full
period $[0, 2\pi/\omega]$, so $a_0 = 0$. -/
theorem fourierA0_eq_zero_of_half_period_antisymm {ω : ℝ} {u : ℝ → ℝ}
    (hanti : ∀ t : ℝ, u (t + Real.pi / ω) = -u t)
    (hint : IntervalIntegrable u volume 0 (Real.pi / ω)) :
    fourierA0 ω u = 0 := by
  rw [fourierA0_def]
  have h2 : (2 * Real.pi / ω : ℝ) = Real.pi / ω + Real.pi / ω := by ring
  have h1 :
      IntervalIntegrable (fun t ↦ u (t + Real.pi / ω)) volume 0 (Real.pi / ω) := by
    have hfun : (fun t ↦ u (t + Real.pi / ω)) = fun t ↦ -u t := funext hanti
    rw [hfun]
    exact hint.neg
  have hint2 : IntervalIntegrable u volume (Real.pi / ω) (2 * Real.pi / ω) := by
    have hsub := h1.comp_sub_right (Real.pi / ω)
    have hfun : (fun x ↦ u (x - Real.pi / ω + Real.pi / ω)) = u := by
      ext x; ring_nf
    rw [hfun] at hsub
    convert hsub using 2; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint hint2
  rw [← hsplit]
  have hshift :
      (∫ t in (Real.pi / ω)..(2 * Real.pi / ω), u t) =
        ∫ t in (0 : ℝ)..(Real.pi / ω), u (t + Real.pi / ω) := by
    have hcomp :=
      intervalIntegral.integral_comp_add_right u (Real.pi / ω) (a := (0 : ℝ))
        (b := Real.pi / ω)
    rw [zero_add, ← h2] at hcomp
    exact hcomp.symm
  rw [hshift]
  have hneg :
      (∫ t in (0 : ℝ)..(Real.pi / ω), u (t + Real.pi / ω)) =
        -∫ t in (0 : ℝ)..(Real.pi / ω), u t := by
    simp_rw [hanti]
    exact intervalIntegral.integral_neg
  rw [hneg, add_neg_cancel, mul_zero]

/-- Under odd-symmetric actuation events and polarities with finitely many events per period, the
fast-timescale neuromorphic control signal $u(t)$ has zero DC Fourier coefficient $a_0 = 0$ over
$[0, 2\pi/\omega]$. -/
theorem fourierA0_eq_zero {g_a α_hat_a : ℝ → ℝ → ℝ} (hspec : ActuationEventSpec g_a α_hat_a)
    {A ω : ℝ} (hω : 0 < ω) (β : ℝ)
    (hfin :
      (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Ico 0 (2 * Real.pi / ω)).Finite) :
    fourierA0 ω
      (controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
        (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β)) = 0 :=
  fourierA0_eq_zero_of_half_period_antisymm
    (controlSignal_add_half_period hspec (ne_of_gt hω) β)
    (intervalIntegrable_controlSignal_of_finite_per_period g_a α_hat_a hω β hfin 0 (Real.pi / ω))

/-- Under odd-symmetric actuation events and polarities with finitely many events per period and
constant burst width $\beta$, a sinusoidal plant output $y(t) = A \sin(\omega t)$ ($A, \omega > 0$)
yields a periodic, half-wave anti-symmetric control signal $u(t)$ whose period, cosine-weighted,
and sine-weighted integrals are all well-defined, whose DC average vanishes ($a_0 = 0$), and whose
describing function $N_\beta(A, \omega) = (b_1 + j a_1) / A$ agrees with the canonical
angle-domain describing function with nonzero denominator $A$. -/
theorem describingFunction_wellDefined {g_a α_hat_a : ℝ → ℝ → ℝ}
    (hspec : ActuationEventSpec g_a α_hat_a) {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) (β : ℝ)
    (hfin :
      (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω) ∩
        Ico 0 (2 * Real.pi / ω)).Finite) :
    let u :=
      controlSignal (actuationEvents g_a (sinusoid A ω) (sinusoidDeriv A ω))
        (actuationPolarity α_hat_a (sinusoid A ω) (sinusoidDeriv A ω)) (fun _ ↦ β)
    Function.Periodic u (2 * Real.pi / ω) ∧
      (∀ t : ℝ, u (t + Real.pi / ω) = -u t) ∧
      IntervalIntegrable u volume 0 (2 * Real.pi / ω) ∧
      IntervalIntegrable (fun t ↦ u t * Real.cos (ω * t)) volume 0 (2 * Real.pi / ω) ∧
      IntervalIntegrable (fun t ↦ u t * Real.sin (ω * t)) volume 0 (2 * Real.pi / ω) ∧
      fourierA0 ω u = 0 ∧
      describingFunction A ω u =
        Optimization.Control.describingFunction (fun θ ↦ u (θ / ω)) A ∧
      (A : ℂ) ≠ 0 := by
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hint :=
    intervalIntegrable_controlSignal_of_finite_per_period g_a α_hat_a hω β hfin 0
      (2 * Real.pi / ω)
  refine ⟨controlSignal_periodic g_a α_hat_a hω_ne β,
    controlSignal_add_half_period hspec hω_ne β,
    hint,
    intervalIntegrable_controlSignal_mul_cos_of_finite_per_period g_a α_hat_a hω β hfin,
    intervalIntegrable_controlSignal_mul_sin_of_finite_per_period g_a α_hat_a hω β hfin,
    fourierA0_eq_zero hspec hω β hfin,
    describingFunction_eq_paperLib hω A _ hint,
    Complex.ofReal_ne_zero.mpr (ne_of_gt hA)⟩

/-! ### First-order low-pass Laplace transform and semigroup factorization -/

private lemma adaptiveImpulseResponse_mul_cexp_eq_on_Ioi (γ c : ℝ) (s : ℂ) :
    ∀ t ∈ Ioi (0 : ℝ),
      (adaptiveImpulseResponse γ c t : ℂ) * Complex.exp (-s * (t : ℂ)) =
        (γ : ℂ) * Complex.exp (-(s + (c : ℂ)) * (t : ℂ)) := by
  intro t ht
  rw [adaptiveImpulseResponse_of_pos γ c ht]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The Laplace integrand $t \mapsto h(t) e^{-s t}$ of the first-order low-pass adaptive impulse
response is integrable on $(0, \infty)$ for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > -c$. -/
theorem integrableOn_adaptiveImpulseResponse_mul_cexp (γ c : ℝ) {s : ℂ} (hs : -c < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ (adaptiveImpulseResponse γ c t : ℂ) * Complex.exp (-s * (t : ℂ)))
      (Ioi 0) volume := by
  have ha : (-(s + (c : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith
  have hint :
      IntegrableOn (fun t : ℝ ↦ (γ : ℂ) * Complex.exp (-(s + (c : ℂ)) * (t : ℂ)))
        (Ioi 0) volume :=
    (integrableOn_exp_mul_complex_Ioi ha 0).const_mul (γ : ℂ)
  exact hint.congr_fun
    (fun t ht ↦ (adaptiveImpulseResponse_mul_cexp_eq_on_Ioi γ c s t ht).symm) measurableSet_Ioi

/-- The one-sided Laplace transform of the first-order low-pass impulse response
$h(t) = \gamma e^{-c t} \mathbf{1}_{t > 0}$ equals the adaptive transfer function
$H(s) = \gamma / (s + c)$ for every $s \in \mathbb{C}$ in the right half-plane
$\mathrm{Re}(s) > -c$. -/
theorem laplaceTransform_adaptiveImpulseResponse (γ c : ℝ) {s : ℂ} (hs : -c < s.re) :
    (∫ t in Ioi (0 : ℝ),
        (adaptiveImpulseResponse γ c t : ℂ) * Complex.exp (-s * (t : ℂ))) =
      adaptiveTransferFunction γ c s := by
  have ha : (-(s + (c : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (adaptiveImpulseResponse_mul_cexp_eq_on_Ioi γ c s)]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_complex_Ioi ha 0,
    adaptiveTransferFunction_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg]
  ring

/-- First-order exponential factorization
$\gamma e^{-c(t_1 + t_2)} = \gamma e^{-c t_1} e^{-c t_2}$. -/
lemma exp_first_order_add (γ c t₁ t₂ : ℝ) :
    γ * Real.exp (-c * (t₁ + t₂)) = γ * Real.exp (-c * t₁) * Real.exp (-c * t₂) := by
  rw [mul_add, Real.exp_add]
  ring

/-- Multiplicative semigroup property of the first-order impulse response $h$:
for $t_1, t_2 > 0$ and $\gamma \ne 0$, $h(t_1 + t_2) = \frac{1}{\gamma} h(t_1) h(t_2)$. -/
theorem adaptiveImpulseResponse_add {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    adaptiveImpulseResponse γ c (t₁ + t₂) =
      (1 / γ) * adaptiveImpulseResponse γ c t₁ * adaptiveImpulseResponse γ c t₂ := by
  have ht₁₂ : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  rw [adaptiveImpulseResponse_of_pos γ c ht₁₂, adaptiveImpulseResponse_of_pos γ c ht₁,
    adaptiveImpulseResponse_of_pos γ c ht₂, exp_first_order_add]
  field_simp [hγ]

/-! ### Slow-timescale burst-width recursion and monotonic simplification -/

/-- Exact one-step recursion for the causal adaptation burst width $\beta(t)$ between consecutive
actuation event instants $t_k < t_{k+1}$ over an arbitrary adaptation event set
$\mathcal{H} \subseteq \mathbb{R}$:
$\beta(t_{k+1}) = \frac{h(t_{k+1} - t_k)}{\gamma} \beta(t_k) +
\sum_{\tau \in \mathcal{H},\, t_k \le \tau < t_{k+1}} \alpha_{\mathrm{h}}(\tau) h(t_{k+1} - \tau)$.
-/
theorem causalBurstWidth_step_eq (H : Set ℝ) (α_h : ℝ → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ)
    {t_k t_next : ℝ} (hlt : t_k < t_next)
    (hsumm :
      Summable (fun τ : (H ∩ Iio t_next : Set ℝ) ↦
        α_h τ * adaptiveImpulseResponse γ c (t_next - τ))) :
    causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_next =
      (adaptiveImpulseResponse γ c (t_next - t_k) / γ) *
          causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k +
        ∑' τ : (H ∩ Ico t_k t_next : Set ℝ),
          α_h τ * adaptiveImpulseResponse γ c (t_next - τ) := by
  rw [causalBurstWidth_def, causalBurstWidth_def]
  let f : ℝ → ℝ := fun τ ↦ α_h τ * adaptiveImpulseResponse γ c (t_next - τ)
  let S₁ : Set ℝ := H ∩ Iio t_k
  let S₂ : Set ℝ := H ∩ Ico t_k t_next
  have hunion : (H ∩ Iio t_next : Set ℝ) = S₁ ∪ S₂ := by
    ext τ
    simp only [S₁, S₂, mem_union, mem_inter_iff, mem_Iio, mem_Ico]
    constructor
    · intro ⟨hH, hτ⟩
      rcases lt_or_ge τ t_k with h1 | h1
      · exact Or.inl ⟨hH, h1⟩
      · exact Or.inr ⟨hH, h1, hτ⟩
    · rintro (⟨hH, h1⟩ | ⟨hH, _, h2⟩)
      · exact ⟨hH, lt_trans h1 hlt⟩
      · exact ⟨hH, h2⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro τ h1 h2
    exact not_lt_of_ge h2.2.1 h1.2
  have hsub₁ : S₁ ⊆ H ∩ Iio t_next := fun τ hτ ↦ ⟨hτ.1, lt_trans hτ.2 hlt⟩
  have hsub₂ : S₂ ⊆ H ∩ Iio t_next := fun τ hτ ↦ ⟨hτ.1, hτ.2.2⟩
  have hsumm₁ : Summable (S₁.indicator f) := by
    have h := hsumm.comp_injective (Set.inclusion_injective hsub₁)
    exact (summable_subtype_iff_indicator (s := S₁) (f := f)).mp h
  have hsumm₂ : Summable (S₂.indicator f) := by
    have h := hsumm.comp_injective (Set.inclusion_injective hsub₂)
    exact (summable_subtype_iff_indicator (s := S₂) (f := f)).mp h
  have hsplit :
      (∑' τ : (H ∩ Iio t_next : Set ℝ), f τ) = (∑' τ : S₁, f τ) + ∑' τ : S₂, f τ := by
    rw [tsum_subtype (H ∩ Iio t_next) f, tsum_subtype S₁ f, tsum_subtype S₂ f, hunion,
      Set.indicator_union_of_disjoint hdisj f]
    exact hsumm₁.tsum_add hsumm₂
  change (∑' τ : (H ∩ Iio t_next : Set ℝ), f τ) =
    (adaptiveImpulseResponse γ c (t_next - t_k) / γ) *
        (∑' τ : S₁, α_h τ * adaptiveImpulseResponse γ c (t_k - τ)) +
      ∑' τ : S₂, f τ
  rw [hsplit]
  congr 1
  rw [← tsum_mul_left]
  congr 1
  ext τ
  have hΔ : 0 < t_next - t_k := sub_pos.mpr hlt
  have hτk : 0 < t_k - τ.1 := sub_pos.mpr τ.2.2
  have hadd : t_next - τ.1 = (t_next - t_k) + (t_k - τ.1) := by ring
  dsimp only [f]
  rw [hadd, adaptiveImpulseResponse_add hγ c hΔ hτk]
  ring

/-- Slow-timescale discrete burst-width recursion: under the adaptation event specification and
first-order low-pass adaptive dynamics, if each adaptation event $\tau \in \mathcal{H}$ samples
the amplitude map $y(\tau) = \hat{A}(\beta(\rho_\tau))$ at the preceding actuation time
$\rho_\tau$, then between consecutive actuation instants $t_k < t_{k+1}$ there exists a selection
$s_\tau \in \mathrm{Sgn}(A^\star - \hat{A}(\beta(\rho_\tau)))$ satisfying the recursion
$\beta(t_{k+1}) = \frac{h(t_{k+1} - t_k)}{\gamma} \beta(t_k) +
\sum_{\tau \in \mathcal{H},\, t_k \le \tau < t_{k+1}} s_\tau h(t_{k+1} - \tau)$. -/
theorem beta_recursion (A H : Set ℝ) (y dy α_h A_hat : ℝ → ℝ)
    (A_star : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ) {t_k t_next : ℝ} (hlt : t_k < t_next)
    (hadapt : AdaptationEventSpec H y dy α_h A_star)
    (hy :
      ∀ τ ∈ H,
        y τ = A_hat (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A τ)))
    (hsumm :
      Summable (fun τ : (H ∩ Iio t_next : Set ℝ) ↦
        α_h τ * adaptiveImpulseResponse γ c (t_next - τ))) :
    ∃ s : ℝ → ℝ,
      (∀ τ ∈ H, t_k ≤ τ ∧ τ < t_next →
        s τ ∈
          setSignum
            (A_star -
              A_hat (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A τ)))) ∧
      causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_next =
        (adaptiveImpulseResponse γ c (t_next - t_k) / γ) *
            causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k +
          ∑' τ : (H ∩ Ico t_k t_next : Set ℝ),
            s τ * adaptiveImpulseResponse γ c (t_next - τ) := by
  refine ⟨α_h, ?_, causalBurstWidth_step_eq H α_h hγ c hlt hsumm⟩
  intro τ hτ _
  rw [← hy τ hτ]
  exact hadapt.polarity_mem τ hτ

/-- If $\hat{A} : \mathbb{R} \to \mathbb{R}$ is strictly increasing on a domain $D \subseteq
\mathbb{R}$ containing $\beta^\star$ with $\hat{A}(\beta^\star) = A^\star$, then
$\mathrm{Sgn}(A^\star - \hat{A}(\beta)) = \mathrm{Sgn}(\beta^\star - \beta)$ for every
$\beta \in D$. -/
lemma setSignum_sub_comp_of_strictMonoOn {A_hat : ℝ → ℝ} {D : Set ℝ}
    (hmono : StrictMonoOn A_hat D) {β_star A_star : ℝ}
    (hβ_star : β_star ∈ D) (hstar : A_hat β_star = A_star)
    {β : ℝ} (hβ : β ∈ D) :
    setSignum (A_star - A_hat β) = setSignum (β_star - β) := by
  rw [← hstar]
  rcases lt_trichotomy β β_star with hlt | rfl | hgt
  · have h1 : 0 < β_star - β := sub_pos.mpr hlt
    have h2 : 0 < A_hat β_star - A_hat β := sub_pos.mpr (hmono hβ hβ_star hlt)
    rw [setSignum_of_gt_zero h2, setSignum_of_gt_zero h1]
  · simp
  · have h1 : β_star - β < 0 := sub_neg.mpr hgt
    have h2 : A_hat β_star - A_hat β < 0 := sub_neg.mpr (hmono hβ_star hβ hgt)
    rw [setSignum_of_lt_zero h2, setSignum_of_lt_zero h1]

/-- If $\hat{A} : \mathbb{R} \to \mathbb{R}$ is globally strictly increasing and
$\hat{A}(\beta^\star) = A^\star$, then
$\mathrm{Sgn}(A^\star - \hat{A}(\beta)) = \mathrm{Sgn}(\beta^\star - \beta)$ for every
$\beta \in \mathbb{R}$. -/
lemma setSignum_sub_comp_of_strictMono {A_hat : ℝ → ℝ} (hmono : StrictMono A_hat)
    {β_star A_star : ℝ} (hstar : A_hat β_star = A_star) (β : ℝ) :
    setSignum (A_star - A_hat β) = setSignum (β_star - β) :=
  setSignum_sub_comp_of_strictMonoOn (hmono.strictMonoOn univ) (mem_univ _) hstar (mem_univ _)

/-- Simplified slow-timescale burst-width recursion under a locally strictly increasing amplitude
map on a domain $D \subseteq \mathbb{R}$: if $\hat{A}$ is strictly increasing on $D$,
$\beta^\star \in D$ satisfies $\hat{A}(\beta^\star) = A^\star$, and the causal burst width at each
preceding actuation event lies in $D$, then the recursion holds with selection
$s_\tau \in \mathrm{Sgn}(\beta^\star - \beta(\rho_\tau))$. -/
theorem beta_recursion_of_strictMonoOn (A H : Set ℝ) (y dy α_h A_hat : ℝ → ℝ)
    {D : Set ℝ} {β_star A_star : ℝ}
    (hmono : StrictMonoOn A_hat D) (hβ_star : β_star ∈ D) (hstar : A_hat β_star = A_star)
    {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ) {t_k t_next : ℝ} (hlt : t_k < t_next)
    (hadapt : AdaptationEventSpec H y dy α_h A_star)
    (hy :
      ∀ τ ∈ H,
        y τ = A_hat (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A τ)))
    (hmemD :
      ∀ τ ∈ H, t_k ≤ τ ∧ τ < t_next →
        causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A τ) ∈ D)
    (hsumm :
      Summable (fun τ : (H ∩ Iio t_next : Set ℝ) ↦
        α_h τ * adaptiveImpulseResponse γ c (t_next - τ))) :
    ∃ s : ℝ → ℝ,
      (∀ τ ∈ H, t_k ≤ τ ∧ τ < t_next →
        s τ ∈
          setSignum
            (β_star -
              causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A τ))) ∧
      causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_next =
        (adaptiveImpulseResponse γ c (t_next - t_k) / γ) *
            causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k +
          ∑' τ : (H ∩ Ico t_k t_next : Set ℝ),
            s τ * adaptiveImpulseResponse γ c (t_next - τ) := by
  obtain ⟨s, hs, hrec⟩ := beta_recursion A H y dy α_h A_hat A_star hγ c hlt hadapt hy hsumm
  refine ⟨s, ?_, hrec⟩
  intro τ hτ hrange
  rw [← setSignum_sub_comp_of_strictMonoOn hmono hβ_star hstar (hmemD τ hτ hrange)]
  exact hs τ hτ hrange

/-- Simplified slow-timescale burst-width recursion under a globally strictly increasing amplitude
map: if $\hat{A}$ is strictly increasing with $\hat{A}(\beta^\star) = A^\star$, then the
burst-width recursion holds with selection
$s_\tau \in \mathrm{Sgn}(\beta^\star - \beta(\rho_\tau))$. -/
theorem beta_recursion_of_strictMono (A H : Set ℝ) (y dy α_h A_hat : ℝ → ℝ)
    {β_star A_star : ℝ} (hmono : StrictMono A_hat) (hstar : A_hat β_star = A_star)
    {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ) {t_k t_next : ℝ} (hlt : t_k < t_next)
    (hadapt : AdaptationEventSpec H y dy α_h A_star)
    (hy :
      ∀ τ ∈ H,
        y τ = A_hat (causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A τ)))
    (hsumm :
      Summable (fun τ : (H ∩ Iio t_next : Set ℝ) ↦
        α_h τ * adaptiveImpulseResponse γ c (t_next - τ))) :
    ∃ s : ℝ → ℝ,
      (∀ τ ∈ H, t_k ≤ τ ∧ τ < t_next →
        s τ ∈
          setSignum
            (β_star -
              causalBurstWidth H α_h (adaptiveImpulseResponse γ c) (precedingEvent A τ))) ∧
      causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_next =
        (adaptiveImpulseResponse γ c (t_next - t_k) / γ) *
            causalBurstWidth H α_h (adaptiveImpulseResponse γ c) t_k +
          ∑' τ : (H ∩ Ico t_k t_next : Set ℝ),
            s τ * adaptiveImpulseResponse γ c (t_next - τ) :=
  beta_recursion_of_strictMonoOn A H y dy α_h A_hat (hmono.strictMonoOn univ) (mem_univ _) hstar
    hγ c hlt hadapt hy (fun _ _ _ ↦ mem_univ _) hsumm

/-- Concrete witness for Corollary 1 (`beta_recursion_of_strictMonoOn`) with locally
strictly increasing amplitude map $\hat{A}(\beta) = \beta^2$ on $D = [0, \infty)$ (which is not
globally monotone on $\mathbb{R}$), desired burst width $\beta^\star = 2$, $A^\star = 4$,
actuation events $\mathcal{A} = \{0, 2\}$, adaptation event $\mathcal{H} = \{1\}$, and
first-order adaptive unit parameters $\gamma = 1$, $c = 1$: the recursion yields a selection
$s$ with $s(1) \in \mathrm{Sgn}(\beta^\star - \beta(0)) = \{1\}$ and exact burst width
$\beta(2) = e^{-1}$. -/
theorem beta_recursion_of_strictMonoOn_witness :
    let A : Set ℝ := {0, 2}
    let H : Set ℝ := {1}
    let y : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / 2
    let dy : ℝ → ℝ := fun t ↦ t - 1
    let α_h : ℝ → ℝ := fun _ ↦ 1
    (∀ t : ℝ, HasDerivAt y (dy t) t) ∧
      ∃ s : ℝ → ℝ,
        (∀ τ ∈ H, 0 ≤ τ ∧ τ < 2 →
          s τ ∈
            setSignum
              (2 - causalBurstWidth H α_h (adaptiveImpulseResponse 1 1) (precedingEvent A τ))) ∧
        causalBurstWidth H α_h (adaptiveImpulseResponse 1 1) 2 =
          (adaptiveImpulseResponse 1 1 (2 - 0) / 1) *
              causalBurstWidth H α_h (adaptiveImpulseResponse 1 1) 0 +
            ∑' τ : (H ∩ Ico (0 : ℝ) 2 : Set ℝ),
              s τ * adaptiveImpulseResponse 1 1 (2 - τ) ∧
        causalBurstWidth H α_h (adaptiveImpulseResponse 1 1) 2 = Real.exp (-1) := by
  dsimp only
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (t - 1) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1) * (s - 1) / 2)
        ((1 * (t - 1) + (t - 1) * 1) / 2) t := (h1.mul h1).div_const 2
    have hfun : (fun s : ℝ ↦ (s - 1) ^ 2 / 2) = (fun s : ℝ ↦ (s - 1) * (s - 1) / 2) := by
      ext s; ring
    have hval' : t - 1 = (1 * (t - 1) + (t - 1) * 1) / 2 := by ring
    rw [hfun, hval']
    exact h2
  have hmono : StrictMonoOn (fun β : ℝ ↦ β ^ 2) (Ici (0 : ℝ)) := by
    intro a ha b hb hab
    rw [mem_Ici] at ha hb
    have hpos : 0 < (b - a) * (b + a) := mul_pos (sub_pos.mpr hab) (by linarith)
    have hsub : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    linarith
  have hρ : precedingEvent ({0, 2} : Set ℝ) 1 = 0 := by
    apply precedingEvent_eq_of_between (t_next := 2) (by simp) _ (by linarith) (by linarith)
    intro r hr hpos
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · linarith
    · exact le_refl 2
  have hempty : (({1} : Set ℝ) ∩ Iio (0 : ℝ)) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    linarith
  have hβ0 : causalBurstWidth ({1} : Set ℝ) (fun _ ↦ 1) (adaptiveImpulseResponse 1 1) 0 = 0 := by
    rw [causalBurstWidth_def,
      tsum_subtype (({1} : Set ℝ) ∩ Iio (0 : ℝ))
        (fun τ ↦ (1 : ℝ) * adaptiveImpulseResponse 1 1 (0 - τ)),
      hempty]
    simp
  have hadapt :
      AdaptationEventSpec ({1} : Set ℝ) (fun t ↦ (t - 1) ^ 2 / 2) (fun t ↦ t - 1)
        (fun _ ↦ 1) 4 := by
    refine ⟨?_, ?_⟩
    · ext τ
      simp [sub_eq_zero]
    · intro τ hτ
      rw [mem_singleton_iff] at hτ
      subst hτ
      have hval4 : (4 : ℝ) - (1 - 1) ^ 2 / 2 = 4 := by ring
      rw [hval4, setSignum_of_gt_zero (by linarith)]
      exact mem_singleton 1
  have hy :
      ∀ τ ∈ ({1} : Set ℝ),
        (τ - 1) ^ 2 / 2 =
          (causalBurstWidth ({1} : Set ℝ) (fun _ ↦ 1) (adaptiveImpulseResponse 1 1)
            (precedingEvent ({0, 2} : Set ℝ) τ)) ^ 2 := by
    intro τ hτ
    rw [mem_singleton_iff] at hτ
    subst hτ
    rw [hρ, hβ0]
    ring
  have hmemD :
      ∀ τ ∈ ({1} : Set ℝ), 0 ≤ τ ∧ τ < 2 →
        causalBurstWidth ({1} : Set ℝ) (fun _ ↦ 1) (adaptiveImpulseResponse 1 1)
          (precedingEvent ({0, 2} : Set ℝ) τ) ∈ Ici (0 : ℝ) := by
    intro τ hτ _
    rw [mem_singleton_iff] at hτ
    subst hτ
    rw [hρ, hβ0]
    exact le_refl 0
  have hsumm :
      Summable (fun τ : (({1} : Set ℝ) ∩ Iio (2 : ℝ) : Set ℝ) ↦
        (1 : ℝ) * adaptiveImpulseResponse 1 1 (2 - τ)) := by
    refine summable_of_ne_finset_zero
      (s := ({⟨1, ⟨mem_singleton 1, mem_Iio.mpr (by linarith : (1 : ℝ) < 2)⟩⟩} :
        Finset (({1} : Set ℝ) ∩ Iio (2 : ℝ) : Set ℝ)))
      (fun τ hτ ↦ ?_)
    exfalso
    apply hτ
    rw [Finset.mem_singleton]
    exact Subtype.ext (mem_singleton_iff.mp τ.2.1)
  obtain ⟨s, hs, hrec⟩ :=
    beta_recursion_of_strictMonoOn ({0, 2} : Set ℝ) ({1} : Set ℝ)
      (fun t ↦ (t - 1) ^ 2 / 2) (fun t ↦ t - 1) (fun _ ↦ 1) (fun β ↦ β ^ 2)
      (D := Ici (0 : ℝ)) (β_star := 2) (A_star := 4)
      hmono (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 2)) (by ring : (2 : ℝ) ^ 2 = 4)
      (γ := 1) one_ne_zero 1
      (t_k := 0) (t_next := 2) (by linarith : (0 : ℝ) < 2) hadapt hy hmemD hsumm
  have hs1 : s 1 = 1 := by
    have hmem := hs 1 (mem_singleton 1) ⟨by linarith, by linarith⟩
    rw [hρ, hβ0, sub_zero, setSignum_of_gt_zero (by linarith : (0 : ℝ) < 2),
      mem_singleton_iff] at hmem
    exact hmem
  have hIco : (({1} : Set ℝ) ∩ Ico (0 : ℝ) 2) = {1} := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_Ico, and_iff_left_iff_imp]
    rintro rfl
    exact ⟨by linarith, by linarith⟩
  have htsum :
      (∑' τ : (({1} : Set ℝ) ∩ Ico (0 : ℝ) 2 : Set ℝ),
        s τ * adaptiveImpulseResponse 1 1 (2 - τ)) = Real.exp (-1) := by
    rw [tsum_subtype (({1} : Set ℝ) ∩ Ico (0 : ℝ) 2)
        (fun τ ↦ s τ * adaptiveImpulseResponse 1 1 (2 - τ)), hIco]
    rw [tsum_eq_single (1 : ℝ)]
    · rw [Set.indicator_of_mem (mem_singleton 1), hs1,
        adaptiveImpulseResponse_of_pos 1 1 (by linarith : (0 : ℝ) < 2 - 1),
        one_mul, one_mul]
      congr 1
      ring
    · intro r hr
      exact Set.indicator_of_notMem (mem_singleton_iff.not.mpr hr) _
  have hval : causalBurstWidth ({1} : Set ℝ) (fun _ ↦ 1) (adaptiveImpulseResponse 1 1) 2 =
      Real.exp (-1) := by
    rw [hrec, hβ0, mul_zero, zero_add, htsum]
  exact ⟨hderiv, s, hs, hrec, hval⟩

end Papers.arxiv_2506_10203
