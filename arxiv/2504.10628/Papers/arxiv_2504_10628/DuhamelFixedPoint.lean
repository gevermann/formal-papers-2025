module

public import Papers.arxiv_2504_10628.PDEEquivalence

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Frequency-Space Bochner Time-Derivative Identity for the Duhamel Operator

This module proves the frequency-space Bochner Fundamental Theorem of Calculus identity
`duhamelUHat_eq_add_intervalIntegral`:
$$\widehat{u}(\cdot, t) = \widehat{u_0} + \int_0^t \partial_s \widehat{u}(\cdot, s)\,ds
\quad \text{in } L^2(\mathbb{R})$$
for every $t \in [0, T]$, using smooth frequency-cutoff approximations `cutLpOp N` together with
Fubini's theorem, scalar complex exponential integration, and $L^2([0, t]; L^2(\mathbb{R}))$
simple-function density.

## Main declarations

* `intervalIntegrable_duhamelUtHat` — interval integrability of $s \mapsto
  \partial_s \widehat{u}(\cdot, s)$ on $[0, t]$ in $L^2(\mathbb{R})$.
* `duhamelUHat_eq_add_intervalIntegral` — exact frequency-space Bochner FTC identity for
  `duhamelUHat`.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Section 2,
  equations.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Frequency Cutoffs and Scalar Exponential Integrals -/

private def cutTent (n : ℕ) (p : ℝ) : ℝ :=
  min 1 (max 0 ((n + 2 : ℝ) - |p|))

private lemma continuous_cutTent (n : ℕ) : Continuous (cutTent n) := by
  unfold cutTent; fun_prop

private lemma cutTent_nonneg (n : ℕ) (p : ℝ) : 0 ≤ cutTent n p :=
  le_min zero_le_one (le_max_left 0 _)

private lemma cutTent_le_one (n : ℕ) (p : ℝ) : cutTent n p ≤ 1 :=
  min_le_left 1 _

private lemma cutTent_eq_one_of_le {n : ℕ} {p : ℝ} (hp : |p| ≤ n + 1) : cutTent n p = 1 := by
  unfold cutTent
  exact min_eq_left (le_max_of_le_right (by linarith))

private lemma cutTent_eq_zero_of_ge {n : ℕ} {p : ℝ} (hp : n + 2 ≤ |p|) : cutTent n p = 0 := by
  unfold cutTent
  have hnonpos : (n + 2 : ℝ) - |p| ≤ 0 := by linarith
  rw [max_eq_left hnonpos, min_eq_right zero_le_one]

private def cutLpOp (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp
    (fun p : ℝ ↦ ((cutTent n p : ℝ) : ℂ))
    (by have := continuous_cutTent n; fun_prop)
    1
    zero_le_one
    (fun p ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (cutTent_nonneg n p)]
      exact cutTent_le_one n p)

private lemma norm_symbol_le_of_abs_le {a b p R : ℝ} (hp : |p| ≤ R) :
    ‖symbol a b p‖ ≤ R ^ 6 + |b| * R + |a| := by
  rw [symbol_def]
  have hre : ‖((-p ^ 6 + a : ℝ) : ℂ)‖ ≤ R ^ 6 + |a| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |-p ^ 6 + a|
        ≤ |-p ^ 6| + |a| := abs_add_le _ _
      _ = |p| ^ 6 + |a| := by rw [abs_neg, abs_pow]
      _ ≤ R ^ 6 + |a| := by gcongr
  have him : ‖((b * p : ℝ) : ℂ) * Complex.I‖ ≤ |b| * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg b)
  calc ‖((-p ^ 6 + a : ℝ) : ℂ) + ((b * p : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((-p ^ 6 + a : ℝ) : ℂ)‖ + ‖((b * p : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ (R ^ 6 + |a|) + |b| * R := add_le_add hre him
    _ = R ^ 6 + |b| * R + |a| := by ring

private def symCutLpOp (n : ℕ) (a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMultLp
    (fun p : ℝ ↦ ((cutTent n p : ℝ) : ℂ) * star (symbol a b p))
    (by
      have hc1 : Continuous (fun p : ℝ ↦ ((cutTent n p : ℝ) : ℂ)) := by
        have := continuous_cutTent n; fun_prop
      have hc2 : Continuous (fun p : ℝ ↦ star (symbol a b p)) := by
        simp_rw [symbol_def]; fun_prop
      exact hc1.mul hc2)
    ((n + 2 : ℝ) ^ 6 + |b| * (n + 2 : ℝ) + |a|)
    (by positivity)
    (fun p ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutTent_nonneg n p), norm_star]
      by_cases hp : |p| ≤ n + 2
      · calc cutTent n p * ‖symbol a b p‖
            ≤ 1 * ‖symbol a b p‖ :=
              mul_le_mul_of_nonneg_right (cutTent_le_one n p) (norm_nonneg _)
          _ = ‖symbol a b p‖ := one_mul _
          _ ≤ (n + 2 : ℝ) ^ 6 + |b| * (n + 2 : ℝ) + |a| :=
              norm_symbol_le_of_abs_le hp
      · push Not at hp
        rw [cutTent_eq_zero_of_ge hp.le, zero_mul]
        positivity)

private lemma coeFn_cutLpOp (n : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(cutLpOp n g) : ℝ → ℂ) =ᵐ[volume] fun p ↦ ((cutTent n p : ℝ) : ℂ) * g p :=
  coeFn_bddMultLp _ _ _ _ _ g

private lemma coeFn_symCutLpOp (n : ℕ) (a b : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(symCutLpOp n a b g) : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ (((cutTent n p : ℝ) : ℂ) * star (symbol a b p)) * g p :=
  coeFn_bddMultLp _ _ _ _ _ g

private lemma intervalIntegral_mul_exp_eq (z : ℂ) (t₀ t₁ : ℝ) :
    ∫ s in t₀..t₁, z * Complex.exp ((s : ℂ) * z) =
      Complex.exp ((t₁ : ℂ) * z) - Complex.exp ((t₀ : ℂ) * z) := by
  have hderiv : ∀ s ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * z))
        (z * Complex.exp ((s : ℂ) * z)) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * z) (1 * z) s :=
      (Complex.ofRealCLM.hasDerivAt).mul_const z
    have h2 := (Complex.hasDerivAt_exp ((s : ℂ) * z)).scomp s h1
    simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h2
  have hcont : Continuous (fun s : ℝ ↦ z * Complex.exp ((s : ℂ) * z)) := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ t₁)

private lemma intervalIntegral_mul_exp_sub_eq (z : ℂ) (r t : ℝ) :
    ∫ s in r..t, z * Complex.exp (((s - r : ℝ) : ℂ) * z) =
      Complex.exp (((t - r : ℝ) : ℂ) * z) - 1 := by
  have heq : (fun s : ℝ ↦ z * Complex.exp (((s - r : ℝ) : ℂ) * z)) =
      fun s : ℝ ↦ Complex.exp ((-(r : ℂ)) * z) * (z * Complex.exp ((s : ℂ) * z)) := by
    ext s
    push_cast
    have harg : ((s : ℂ) - (r : ℂ)) * z = (-(r : ℂ)) * z + (s : ℂ) * z := by ring
    rw [harg, Complex.exp_add]
    ring
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral_mul_exp_eq]
  push_cast
  have h1 : Complex.exp (-(r : ℂ) * z) * Complex.exp ((t : ℂ) * z) =
      Complex.exp (((t : ℂ) - (r : ℂ)) * z) := by
    have harg : ((t : ℂ) - (r : ℂ)) * z = (-(r : ℂ)) * z + (t : ℂ) * z := by ring
    rw [harg, Complex.exp_add]
  have h2 : Complex.exp (-(r : ℂ) * z) * Complex.exp ((r : ℂ) * z) = 1 := by
    have harg : (-(r : ℂ)) * z + (r : ℂ) * z = 0 := by ring
    rw [← Complex.exp_add, harg, Complex.exp_zero]
  rw [mul_sub, h1, h2]

/-! ### 2. Interval Integrability of `duhamelUtHat` -/

private lemma continuous_fourier1DRealLp : Continuous fourier1DRealLp := by
  have heq : fourier1DRealLp =
      fun f ↦ fourier1DLp (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) f) :=
    rfl
  rw [heq]
  exact fourier1DLp.continuous.comp (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).continuous

theorem intervalIntegrable_duhamelUtHat {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    IntervalIntegrable
      (fun s : ℝ ↦ duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) volume 0 t := by
  have hmem := memLp_duhamelUtSlice ha b G G6 hG_int hG6 hG6_int hF u₀ v
  have hint_T : IntegrableOn
      (fun s : ℝ ↦ duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) (Set.Ioc 0 T)
      volume := by
    let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
    have hfin : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
    have hasm : AEStronglyMeasurable
        (fun s : ℝ ↦ duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) μ_t := by
      have heq :
          (fun s : ℝ ↦ duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) =ᵐ[μ_t]
          fun s : ℝ ↦
            fourier1DRealLp (duhamelUtSlice a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
        exact (fourier1DRealLp_duhamelUtSlice ha hs.1.le hs.2 b G G6
          hG_int hG6 hG6_int hF u₀ v).symm
      exact (continuous_fourier1DRealLp.comp_aestronglyMeasurable hmem.aestronglyMeasurable).congr
        heq.symm
    have hmem2 : MemLp
        (fun s : ℝ ↦ duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) 2 μ_t := by
      refine hmem.mono hasm ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      rw [norm_duhamelUtSlice ha hs.1.le hs.2 b G G6 hG_int hG6 hG6_int hF u₀ v]
    exact hmem2.integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  exact hint_T.mono_set (Set.Ioc_subset_Ioc_right htT)

/-! ### 3. Modular Inner-Product Identities Against `cutLpOp N g` -/

private lemma inner_cutLpOp_duhamelUtHat_slice {a T s : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) (N : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪cutLpOp N g, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s⟫_ℂ =
      ⟪symCutLpOp N a b g, semigroupOp a b s ha (u0Hat u₀)⟫_ℂ +
        (∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, duhamelIntegrandU a b ha G hG_int hF T v s r⟫_ℂ) +
        ⟪cutLpOp N g, kernelMultOp G hG_int (forcingFourierSlice hF T v s)⟫_ℂ := by
  have hut_ae := coeFn_duhamelUtHat_ae ha hs0 hsT b G G6 hG_int hG6 hG6_int hF u₀ v
  have hker_ae := coeFn_kernelMultOp G hG_int (forcingFourierSlice hF T v s)
  have hstep1 : ⟪cutLpOp N g, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s⟫_ℂ =
      ⟪symCutLpOp N a b g, duhamelUHat a b ha G hG_int hF T u₀ v s⟫_ℂ +
        ⟪cutLpOp N g, kernelMultOp G hG_int (forcingFourierSlice hF T v s)⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add
      (L2.integrable_inner (symCutLpOp N a b g) _) (L2.integrable_inner (cutLpOp N g) _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cutLpOp N g, coeFn_symCutLpOp N a b g, hut_ae, hker_ae] with
      p hp1 hp2 hp3 hp4
    rw [RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply, hp1, hp2, hp3, hp4]
    simp only [starRingEnd_apply, star_mul, star_star]
    ring
  let L : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := innerSL ℂ (symCutLpOp N a b g)
  have hstep2 : ⟪symCutLpOp N a b g, duhamelUHat a b ha G hG_int hF T u₀ v s⟫_ℂ =
      ⟪symCutLpOp N a b g, semigroupOp a b s ha (u0Hat u₀)⟫_ℂ +
        ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, duhamelIntegrandU a b ha G hG_int hF T v s r⟫_ℂ := by
    rw [duhamelUHat_def, inner_add_right]
    congr 1
    change L (∫ r in (0 : ℝ)..s, duhamelIntegrandU a b ha G hG_int hF T v s r) =
      ∫ r in (0 : ℝ)..s, L (duhamelIntegrandU a b ha G hG_int hF T v s r)
    exact (L.intervalIntegral_comp_comm
      (intervalIntegrable_duhamelIntegrandU ha hs0 hsT b G hG_int hF v)).symm
  rw [hstep1, hstep2]

private lemma integral_inner_symCutLpOp_semigroup_eq {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (u₀ : SpaceH6) (N : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ s in (0 : ℝ)..t, ⟪symCutLpOp N a b g, semigroupOp a b s ha (u0Hat u₀)⟫_ℂ) =
      ⟪cutLpOp N g, semigroupOp a b t ha (u0Hat u₀)⟫_ℂ - ⟪cutLpOp N g, u0Hat u₀⟫_ℂ := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let B : ℝ := (N + 2 : ℝ) ^ 6 + |b| * (N + 2 : ℝ) + |a|
  have hB : 0 ≤ B := by positivity
  let F1 : ℝ → ℝ → ℂ := fun s p ↦
    star ((cutLpOp N g) p) * symbol a b p * Complex.exp ((s : ℂ) * symbol a b p) * u0Hat u₀ p
  have hF1_eq : ∀ s ∈ Set.Ioc 0 t,
      ⟪symCutLpOp N a b g, semigroupOp a b s ha (u0Hat u₀)⟫_ℂ = ∫ p : ℝ, F1 s p := by
    intro s hs
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cutLpOp N g, coeFn_symCutLpOp N a b g,
      coeFn_semigroupOp a b s ha (u0Hat u₀)] with p hp1 hp2 hp3
    rw [RCLike.inner_apply, hp2, hp3, max_eq_right hs.1.le]
    dsimp only [F1]
    rw [hp1]
    simp only [starRingEnd_apply, star_mul, star_star, Complex.real_smul]
    ring
  have hF1_int : Integrable (Function.uncurry F1) (μ_s.prod volume) := by
    have hasm : AEStronglyMeasurable (Function.uncurry F1) (μ_s.prod volume) := by
      have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ star ((cutLpOp N g) q.2))
          (μ_s.prod volume) :=
        (continuous_star.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (cutLpOp N g))).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have h2 : Continuous (fun q : ℝ × ℝ ↦
          symbol a b q.2 * Complex.exp ((q.1 : ℂ) * symbol a b q.2)) := by
        simp_rw [symbol_def]; fun_prop
      have h3 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ u0Hat u₀ q.2) (μ_s.prod volume) :=
        (Lp.aestronglyMeasurable (u0Hat u₀)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact ((h1.mul h2.aestronglyMeasurable).mul h3).congr
        (.of_forall fun _ ↦ by dsimp only [Pi.mul_apply, Function.uncurry, F1]; ring)
    have hdom : Integrable (fun q : ℝ × ℝ ↦ (B * Real.exp (a * T)) * (‖g q.2‖ * ‖u0Hat u₀ q.2‖))
        (μ_s.prod volume) :=
      ((integrable_const (1 : ℝ)).mul_prod
        ((Lp.memLp g).norm.integrable_mul (Lp.memLp (u0Hat u₀)).norm)).const_mul
          (B * Real.exp (a * T)) |>.congr (.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
    refine hdom.mono' hasm ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      filter_upwards [coeFn_cutLpOp N g] with p hp
      dsimp only [Function.uncurry, F1]
      rw [norm_mul, norm_mul, norm_mul, norm_star]
      have hexp : ‖Complex.exp ((s : ℂ) * symbol a b p)‖ ≤ Real.exp (a * T) :=
        norm_exp_mul_symbol_le ha hs.1.le (hs.2.trans htT) b p
      have hχsym : ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ ≤ B * ‖g p‖ := by
        rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutTent_nonneg N p)]
        by_cases hle : |p| ≤ N + 2
        · calc cutTent N p * ‖g p‖ * ‖symbol a b p‖
              ≤ 1 * ‖g p‖ * B := by
                gcongr
                · exact cutTent_le_one N p
                · exact norm_symbol_le_of_abs_le hle
            _ = B * ‖g p‖ := by ring
        · push Not at hle
          rw [cutTent_eq_zero_of_ge hle.le]
          simp [mul_nonneg hB (norm_nonneg (g p))]
      calc ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ * ‖Complex.exp ((s : ℂ) * symbol a b p)‖ *
              ‖u0Hat u₀ p‖
          ≤ (B * ‖g p‖) * Real.exp (a * T) * ‖u0Hat u₀ p‖ := by gcongr
        _ = (B * Real.exp (a * T)) * (‖g p‖ * ‖u0Hat u₀ p‖) := by ring
    · exact measurableSet_le (f := fun q : ℝ × ℝ ↦ ‖Function.uncurry F1 q‖)
        (g := fun q : ℝ × ℝ ↦ (B * Real.exp (a * T)) * (‖g q.2‖ * ‖u0Hat u₀ q.2‖))
        (by dsimp only [Function.uncurry, F1]; simp_rw [symbol_def]; fun_prop) (by fun_prop)
  rw [intervalIntegral.integral_of_le ht0,
    setIntegral_congr_fun measurableSet_Ioc hF1_eq]
  change ∫ s : ℝ, ∫ p : ℝ, F1 s p ∂volume ∂μ_s = _
  rw [MeasureTheory.integral_integral_swap hF1_int, L2.inner_def, L2.inner_def, ← integral_sub
    (L2.integrable_inner (cutLpOp N g) _) (L2.integrable_inner (cutLpOp N g) _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_semigroupOp a b t ha (u0Hat u₀)] with p hp
  have hF1_congr : (∫ s : ℝ, F1 s p ∂μ_s) =
      star ((cutLpOp N g) p) * (Complex.exp ((t : ℂ) * symbol a b p) - 1) * u0Hat u₀ p := by
    have h1 : (∫ s : ℝ, F1 s p ∂μ_s) =
        ∫ s : ℝ, (star ((cutLpOp N g) p) *
          (symbol a b p * Complex.exp ((s : ℂ) * symbol a b p))) * u0Hat u₀ p ∂μ_s := by
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      dsimp only [F1]; ring
    rw [h1, integral_mul_const, integral_const_mul, ← intervalIntegral.integral_of_le ht0,
      intervalIntegral_mul_exp_eq (symbol a b p) 0 t]
    simp
  rw [hF1_congr, RCLike.inner_apply, RCLike.inner_apply, hp, max_eq_right ht0, Complex.real_smul]
  simp only [starRingEnd_apply]
  ring

private lemma integral_inner_symCutLpOp_duhamel_ind_eq {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ))
    {E : Set ℝ} (hE : MeasurableSet E) (h₀ : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ) =
      ⟪cutLpOp N g,
        ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ -
        ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, E.indicator (fun _ ↦ h₀) r⟫_ℂ := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let T_tri : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ t }
  have hT_tri : MeasurableSet T_tri :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  let B : ℝ := (N + 2 : ℝ) ^ 6 + |b| * (N + 2 : ℝ) + |a|
  have hB : 0 ≤ B := by positivity
  let F2 : ℝ → ℝ → ℝ → ℂ := fun s r p ↦
    T_tri.indicator (fun q ↦
      star ((cutLpOp N g) p) * symbol a b p *
        Complex.exp (((q.1 - q.2 : ℝ) : ℂ) * symbol a b p) *
        E.indicator (fun _ ↦ (1 : ℂ)) q.2 * h₀ p) (s, r)
  have hF2_int : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ F2 q.1.1 q.1.2 q.2)
      ((μ_s.prod μ_s).prod volume) := by
    have hset : MeasurableSet { q : (ℝ × ℝ) × ℝ | q.1 ∈ T_tri } := measurable_fst hT_tri
    have heq : (fun q : (ℝ × ℝ) × ℝ ↦ F2 q.1.1 q.1.2 q.2) =
        { q : (ℝ × ℝ) × ℝ | q.1 ∈ T_tri }.indicator
          (fun q ↦ (star ((cutLpOp N g) q.2) * h₀ q.2) *
            (symbol a b q.2 * Complex.exp (((q.1.1 - q.1.2 : ℝ) : ℂ) * symbol a b q.2) *
              E.indicator (fun _ ↦ (1 : ℂ)) q.1.2)) := by
      ext ⟨⟨s, r⟩, p⟩
      by_cases hq : (s, r) ∈ T_tri <;> simp [F2, hq]; ring
    have hasm : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ F2 q.1.1 q.1.2 q.2)
        ((μ_s.prod μ_s).prod volume) := by
      have h1 : AEStronglyMeasurable
          (fun q : (ℝ × ℝ) × ℝ ↦ star ((cutLpOp N g) q.2) * h₀ q.2) ((μ_s.prod μ_s).prod volume) :=
        ((continuous_star.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (cutLpOp N g))).mul
          (Lp.aestronglyMeasurable h₀)).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have h2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          symbol a b q.2 * Complex.exp (((q.1.1 - q.1.2 : ℝ) : ℂ) * symbol a b q.2) *
            E.indicator (fun _ ↦ (1 : ℂ)) q.1.2) := by
        have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
            symbol a b q.2 * Complex.exp (((q.1.1 - q.1.2 : ℝ) : ℂ) * symbol a b q.2)) := by
          simp_rw [symbol_def]; fun_prop
        have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ E.indicator (fun _ ↦ (1 : ℂ)) q.1.2) :=
          measurable_const.indicator ((measurable_snd.comp measurable_fst) hE)
        exact hm1.mul hm2
      rw [heq]
      exact (h1.mul h2.aestronglyMeasurable).indicator hset
    have hdom : Integrable
        (fun q : (ℝ × ℝ) × ℝ ↦ (B * Real.exp (a * T)) * (‖g q.2‖ * ‖h₀ q.2‖))
        ((μ_s.prod μ_s).prod volume) :=
      ((integrable_const (1 : ℝ)).mul_prod
        ((Lp.memLp g).norm.integrable_mul (Lp.memLp h₀).norm)).const_mul
          (B * Real.exp (a * T)) |>.congr (.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
    refine hdom.mono' hasm ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine .of_forall fun ⟨s, r⟩ ↦ ?_
      filter_upwards [coeFn_cutLpOp N g] with p hp
      dsimp only [F2]
      by_cases hq : (s, r) ∈ T_tri
      · simp only [hq, Set.indicator_of_mem, norm_mul, norm_star]
        by_cases hr_mem : r ∈ E
        · simp only [hr_mem, Set.indicator_of_mem, norm_one, mul_one]
          have hexp : ‖Complex.exp (((s - r : ℝ) : ℂ) * symbol a b p)‖ ≤ Real.exp (a * T) :=
            norm_exp_mul_symbol_le ha (sub_nonneg.mpr hq.2.1.le) (by linarith [hq.1, hq.2.2]) b p
          have hχsym : ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ ≤ B * ‖g p‖ := by
            rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutTent_nonneg N p)]
            by_cases hle : |p| ≤ N + 2
            · calc cutTent N p * ‖g p‖ * ‖symbol a b p‖
                  ≤ 1 * ‖g p‖ * B := by
                    gcongr
                    · exact cutTent_le_one N p
                    · exact norm_symbol_le_of_abs_le hle
                _ = B * ‖g p‖ := by ring
            · push Not at hle
              rw [cutTent_eq_zero_of_ge hle.le]
              simp [mul_nonneg hB (norm_nonneg (g p))]
          calc ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ *
                  ‖Complex.exp (((s - r : ℝ) : ℂ) * symbol a b p)‖ * ‖h₀ p‖
              ≤ (B * ‖g p‖) * Real.exp (a * T) * ‖h₀ p‖ := by gcongr
            _ = (B * Real.exp (a * T)) * (‖g p‖ * ‖h₀ p‖) := by ring
        · simp only [hr_mem, not_false_eq_true, Set.indicator_of_notMem, mul_zero, zero_mul,
            norm_zero]
          positivity
      · simp only [hq, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
        positivity
    · have hm_base : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          (star ((cutLpOp N g) q.2) * h₀ q.2) *
            (symbol a b q.2 * Complex.exp (((q.1.1 - q.1.2 : ℝ) : ℂ) * symbol a b q.2) *
              E.indicator (fun _ ↦ (1 : ℂ)) q.1.2)) := by
        have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
            symbol a b q.2 * Complex.exp (((q.1.1 - q.1.2 : ℝ) : ℂ) * symbol a b q.2)) := by
          simp_rw [symbol_def]; fun_prop
        have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ E.indicator (fun _ ↦ (1 : ℂ)) q.1.2) :=
          measurable_const.indicator ((measurable_snd.comp measurable_fst) hE)
        have hm0 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ star ((cutLpOp N g) q.2) * h₀ q.2) :=
          ((continuous_star.measurable.comp
            (((cutLpOp N g) : AEEqFun ℝ ℂ volume).measurable.comp measurable_snd)).mul
            ((h₀ : AEEqFun ℝ ℂ volume).measurable.comp measurable_snd))
        exact (hm0.mul (hm1.mul hm2) : Measurable _)
      have heq_norm : (fun q : (ℝ × ℝ) × ℝ ↦ ‖F2 q.1.1 q.1.2 q.2‖) =
          fun q ↦ ‖({ q : (ℝ × ℝ) × ℝ | q.1 ∈ T_tri }.indicator
            (fun q ↦ (star ((cutLpOp N g) q.2) * h₀ q.2) *
              (symbol a b q.2 * Complex.exp (((q.1.1 - q.1.2 : ℝ) : ℂ) * symbol a b q.2) *
                E.indicator (fun _ ↦ (1 : ℂ)) q.1.2))) q‖ := by
        ext q
        exact congrArg norm (congrFun heq q)
      have hm_f2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ‖F2 q.1.1 q.1.2 q.2‖) := by
        rw [heq_norm]
        exact (hm_base.indicator hset).norm
      have hm_dom : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
          (B * Real.exp (a * T)) * (‖g q.2‖ * ‖h₀ q.2‖)) := by
        have hg_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g q.2) :=
          (g : AEEqFun ℝ ℂ volume).measurable.comp measurable_snd
        have hh_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ h₀ q.2) :=
          (h₀ : AEEqFun ℝ ℂ volume).measurable.comp measurable_snd
        exact measurable_const.mul (hg_m.norm.mul hh_m.norm)
      exact measurableSet_le hm_f2 hm_dom
  have hLHS :
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ) =
        ∫ q : ℝ × ℝ, ∫ p : ℝ, F2 q.1 q.2 p ∂volume ∂(μ_s.prod μ_s) := by
    rw [intervalIntegral.integral_of_le ht0]
    have hprod := MeasureTheory.integral_prod
      (fun q : ℝ × ℝ ↦ ∫ p : ℝ, F2 q.1 q.2 p) hF2_int.integral_prod_left
    change ∫ s in Set.Ioc 0 t, ∫ r in (0 : ℝ)..s,
      ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ =
      ∫ q : ℝ × ℝ, ∫ p : ℝ, F2 q.1 q.2 p ∂volume ∂(μ_s.prod μ_s)
    rw [hprod]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsub : Set.Ioo 0 s ⊆ Set.Ioc 0 t :=
      Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hs.2)
    have heq_r : (fun r : ℝ ↦ ∫ p : ℝ, F2 s r p) =
        (Set.Ioo 0 s).indicator (fun r ↦
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ) := by
      ext r
      by_cases hr : r ∈ Set.Ioo 0 s
      · have hq : (s, r) ∈ T_tri := ⟨hr.1, hr.2, hs.2⟩
        simp only [hr, Set.indicator_of_mem]
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_cutLpOp N g, coeFn_symCutLpOp N a b g,
          coeFn_semigroupOp a b (s - r) ha (E.indicator (fun _ ↦ h₀) r)] with p hp1 hp2 hp3
        rw [RCLike.inner_apply, hp2, hp3, max_eq_right (sub_nonneg.mpr hr.2.le)]
        dsimp only [F2]
        simp only [hq, Set.indicator_of_mem, hp1]
        by_cases hrE : r ∈ E
        · simp only [hrE, Set.indicator_of_mem, mul_one, starRingEnd_apply, star_mul, star_star,
            Complex.real_smul]; ring
        · simp [hrE]
      · have hq : (s, r) ∉ T_tri := fun h ↦ hr ⟨h.1, h.2.1⟩
        simp [hr, F2, hq]
    rw [heq_r, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hLHS, MeasureTheory.integral_integral_swap hF2_int]
  let L_χ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := innerSL ℂ (cutLpOp N g)
  have hint_sem : IntervalIntegrable
      (fun r : ℝ ↦ semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    have hasm_r : AEStronglyMeasurable
        (fun r : ℝ ↦ semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)) μ_s := by
      have heq_r : (fun r : ℝ ↦ semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)) =
          E.indicator (fun r : ℝ ↦ semigroupOp a b (t - r) ha h₀) := by
        ext r; by_cases hr : r ∈ E <;> simp [hr]
      rw [heq_r]
      exact ((continuous_semigroupOp_apply a b ha h₀).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.indicator hE
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := Real.exp (a * T) * ‖h₀‖)).mono' hasm_r ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    by_cases hrE : r ∈ E
    · simp only [hrE, Set.indicator_of_mem]
      exact norm_semigroupOp_le ha (sub_nonneg.mpr hr.2) (by linarith [hr.1]) b h₀
    · rw [Set.indicator_of_notMem hrE, map_zero, norm_zero]
      positivity
  have hcomm : ⟪cutLpOp N g,
      ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ =
      ∫ r in (0 : ℝ)..t,
        ⟪cutLpOp N g, semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ := by
    change L_χ (∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)) =
      ∫ r in (0 : ℝ)..t, L_χ (semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r))
    exact (L_χ.intervalIntegral_comp_comm hint_sem).symm
  have hint_R1 : Integrable
      (fun r : ℝ ↦ ⟪cutLpOp N g, semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ) μ_s :=
    L_χ.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hint_sem)
  have hint_R2 : Integrable (fun r : ℝ ↦ ⟪cutLpOp N g, E.indicator (fun _ ↦ h₀) r⟫_ℂ) μ_s := by
    have heq : (fun r : ℝ ↦ ⟪cutLpOp N g, E.indicator (fun _ ↦ h₀) r⟫_ℂ) =
        E.indicator (fun _ ↦ ⟪cutLpOp N g, h₀⟫_ℂ) := by
      ext r; by_cases hr : r ∈ E <;> simp [hr]
    rw [heq]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hE
  rw [hcomm, intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
    ← integral_sub hint_R1 hint_R2]
  have hR_swap : (∫ r : ℝ,
        (⟪cutLpOp N g, semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)⟫_ℂ -
          ⟪cutLpOp N g, E.indicator (fun _ ↦ h₀) r⟫_ℂ) ∂μ_s) =
      ∫ p : ℝ, ∫ r : ℝ,
        star ((cutLpOp N g) p) * (Complex.exp (((t - r : ℝ) : ℂ) * symbol a b p) - 1) *
          E.indicator (fun _ ↦ (1 : ℂ)) r * h₀ p ∂μ_s ∂volume := by
    let G2 : ℝ → ℝ → ℂ := fun r p ↦
      star ((cutLpOp N g) p) * (Complex.exp (((t - r : ℝ) : ℂ) * symbol a b p) - 1) *
        E.indicator (fun _ ↦ (1 : ℂ)) r * h₀ p
    have hG2_int : Integrable (Function.uncurry G2) (μ_s.prod volume) := by
      have hasm_G2 : AEStronglyMeasurable (Function.uncurry G2) (μ_s.prod volume) := by
        have h1 : AEStronglyMeasurable
            (fun q : ℝ × ℝ ↦ star ((cutLpOp N g) q.2) * h₀ q.2) (μ_s.prod volume) :=
          ((continuous_star.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (cutLpOp N g))).mul
            (Lp.aestronglyMeasurable h₀)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        have h2 : Measurable (fun q : ℝ × ℝ ↦
            (Complex.exp (((t - q.1 : ℝ) : ℂ) * symbol a b q.2) - 1) *
              E.indicator (fun _ ↦ (1 : ℂ)) q.1) := by
          have hm1 : Measurable (fun q : ℝ × ℝ ↦
              Complex.exp (((t - q.1 : ℝ) : ℂ) * symbol a b q.2) - 1) := by
            simp_rw [symbol_def]; fun_prop
          have hm2 : Measurable (fun q : ℝ × ℝ ↦ E.indicator (fun _ ↦ (1 : ℂ)) q.1) :=
            measurable_const.indicator (measurable_fst hE)
          exact hm1.mul hm2
        have heq : Function.uncurry G2 = fun q : ℝ × ℝ ↦
            (star ((cutLpOp N g) q.2) * h₀ q.2) *
              ((Complex.exp (((t - q.1 : ℝ) : ℂ) * symbol a b q.2) - 1) *
                E.indicator (fun _ ↦ (1 : ℂ)) q.1) := by
          ext ⟨r, p⟩; dsimp only [Function.uncurry, G2]; ring
        rw [heq]
        exact h1.mul h2.aestronglyMeasurable
      have hdom_G2 : Integrable
          (fun q : ℝ × ℝ ↦ (Real.exp (a * T) + 1) * (‖(cutLpOp N g) q.2‖ * ‖h₀ q.2‖))
          (μ_s.prod volume) :=
        ((integrable_const (1 : ℝ)).mul_prod
          ((Lp.memLp (cutLpOp N g)).norm.integrable_mul (Lp.memLp h₀).norm)).const_mul
            (Real.exp (a * T) + 1) |>.congr (.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
      refine hdom_G2.mono' hasm_G2 ?_
      rw [Measure.ae_prod_iff_ae_ae]
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ .of_forall fun p ↦ ?_
        dsimp only [Function.uncurry, G2]
        rw [norm_mul, norm_mul, norm_mul, norm_star]
        have hexp : ‖Complex.exp (((t - r : ℝ) : ℂ) * symbol a b p) - 1‖ ≤
            Real.exp (a * T) + 1 := by
          have h1 := norm_exp_mul_symbol_le (T := T) ha (sub_nonneg.mpr hr.2)
            (by linarith [hr.1, htT]) b p
          calc ‖Complex.exp (((t - r : ℝ) : ℂ) * symbol a b p) - 1‖
              ≤ ‖Complex.exp (((t - r : ℝ) : ℂ) * symbol a b p)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ Real.exp (a * T) + 1 := by rw [norm_one]; gcongr
        have hind_le : ‖E.indicator (fun _ ↦ (1 : ℂ)) r‖ ≤ 1 := by
          by_cases hrE : r ∈ E <;> simp [hrE]
        calc ‖(cutLpOp N g) p‖ * ‖Complex.exp (((t - r : ℝ) : ℂ) * symbol a b p) - 1‖ *
                ‖E.indicator (fun _ ↦ (1 : ℂ)) r‖ * ‖h₀ p‖
            ≤ ‖(cutLpOp N g) p‖ * (Real.exp (a * T) + 1) * 1 * ‖h₀ p‖ := by gcongr
          _ = (Real.exp (a * T) + 1) * (‖(cutLpOp N g) p‖ * ‖h₀ p‖) := by ring
      · exact measurableSet_le (f := fun q : ℝ × ℝ ↦ ‖Function.uncurry G2 q‖)
          (g := fun q : ℝ × ℝ ↦ (Real.exp (a * T) + 1) * (‖(cutLpOp N g) q.2‖ * ‖h₀ q.2‖))
          (by dsimp only [Function.uncurry, G2]; simp_rw [symbol_def]; fun_prop) (by fun_prop)
    rw [← MeasureTheory.integral_integral_swap hG2_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [L2.inner_def, L2.inner_def, ← integral_sub
      (L2.integrable_inner (cutLpOp N g) _) (L2.integrable_inner (cutLpOp N g) _)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_semigroupOp a b (t - r) ha (E.indicator (fun _ ↦ h₀) r)] with p hp
    rw [RCLike.inner_apply, RCLike.inner_apply, hp, max_eq_right (sub_nonneg.mpr hr.2),
      Complex.real_smul]
    dsimp only [G2]
    by_cases hrE : r ∈ E
    · simp only [hrE, Set.indicator_of_mem, mul_one, starRingEnd_apply]; ring
    · simp [hrE]
  rw [hR_swap]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have huniv : (μ_s.prod μ_s) Set.univ ≠ ⊤ := by simp [μ_s]
  have hq_int : Integrable (fun q : ℝ × ℝ ↦ F2 q.1 q.2 p) (μ_s.prod μ_s) := by
    have hasm_q : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ F2 q.1 q.2 p) (μ_s.prod μ_s) := by
      have hm : Measurable (fun q : ℝ × ℝ ↦
          star ((cutLpOp N g) p) * symbol a b p *
            Complex.exp (((q.1 - q.2 : ℝ) : ℂ) * symbol a b p) *
            E.indicator (fun _ ↦ (1 : ℂ)) q.2 * h₀ p) := by
        have hm1 : Measurable (fun q : ℝ × ℝ ↦
            Complex.exp (((q.1 - q.2 : ℝ) : ℂ) * symbol a b p)) := by fun_prop
        have hm2 : Measurable (fun q : ℝ × ℝ ↦ E.indicator (fun _ ↦ (1 : ℂ)) q.2) :=
          measurable_const.indicator (measurable_snd hE)
        exact ((measurable_const.mul hm1).mul hm2).mul measurable_const
      exact hm.aestronglyMeasurable.indicator hT_tri
    refine (integrableOn_univ.mp (integrableOn_const (hs := huniv)
      (C := ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ * Real.exp (a * T) * ‖h₀ p‖))).mono' hasm_q ?_
    refine .of_forall fun ⟨s, r⟩ ↦ ?_
    dsimp only [F2]
    by_cases hq : (s, r) ∈ T_tri
    · simp only [hq, Set.indicator_of_mem, norm_mul, norm_star]
      have hexp : ‖Complex.exp (((s - r : ℝ) : ℂ) * symbol a b p)‖ ≤ Real.exp (a * T) :=
        norm_exp_mul_symbol_le ha (sub_nonneg.mpr hq.2.1.le) (by linarith [hq.1, hq.2.2]) b p
      have hind_le : ‖E.indicator (fun _ ↦ (1 : ℂ)) r‖ ≤ 1 := by
        by_cases hrE : r ∈ E <;> simp [hrE]
      calc ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ *
              ‖Complex.exp (((s - r : ℝ) : ℂ) * symbol a b p)‖ *
              ‖E.indicator (fun _ ↦ (1 : ℂ)) r‖ * ‖h₀ p‖
          ≤ ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ * Real.exp (a * T) * 1 * ‖h₀ p‖ := by gcongr
        _ = ‖(cutLpOp N g) p‖ * ‖symbol a b p‖ * Real.exp (a * T) * ‖h₀ p‖ := by ring
    · simp only [hq, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      positivity
  rw [MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ ↦ F2 q.1 q.2 p) hq_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hsub_r : Set.Ioc r t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left hr.1.le
  have heq_s : (fun s : ℝ ↦ F2 s r p) =
      (Set.Ioc r t).indicator (fun s ↦
        (star ((cutLpOp N g) p) * E.indicator (fun _ ↦ (1 : ℂ)) r * h₀ p) *
          (symbol a b p * Complex.exp (((s - r : ℝ) : ℂ) * symbol a b p))) := by
    ext s
    by_cases hs : s ∈ Set.Ioc r t
    · have hq : (s, r) ∈ T_tri := ⟨hr.1, hs.1, hs.2⟩
      simp [hs, F2, hq]; ring
    · have hq : (s, r) ∉ T_tri := fun h ↦ hs ⟨h.2.1, h.2.2⟩
      simp [hs, F2, hq]
  rw [heq_s, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub_r,
    ← intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_const_mul,
    intervalIntegral_mul_exp_sub_eq (symbol a b p) r t]
  ring

private lemma intervalIntegral_norm_le_sqrt_mul_norm {t : ℝ} (ht0 : 0 ≤ t)
    (Ψ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :
    (∫ r in (0 : ℝ)..t, ‖Ψ r‖) ≤ Real.sqrt t * ‖Ψ‖ := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let oneLp : Lp ℝ 2 μ_s := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hone_norm : ‖oneLp‖ = Real.sqrt t := by
    have hsq : ‖oneLp‖ ^ 2 = t := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have heq : (fun r : ℝ ↦ ‖oneLp r‖ ^ 2) =ᵐ[μ_s] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with r hr
        rw [hr]; norm_num
      rw [integral_congr_ae heq, integral_const]
      simp [μ_s, ht0]
    calc ‖oneLp‖ = Real.sqrt (‖oneLp‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt t := by rw [hsq]
  rw [intervalIntegral.integral_of_le ht0]
  let nΦ : Lp ℝ 2 μ_s := (Lp.memLp Ψ).norm.toLp (fun r ↦ ‖Ψ r‖)
  have hnΦ_ae : (⇑nΦ : ℝ → ℝ) =ᵐ[μ_s] fun r ↦ ‖Ψ r‖ := (Lp.memLp Ψ).norm.coeFn_toLp
  have hnΦ_norm : ‖nΦ‖ = ‖Ψ‖ := by
    have hsq : ‖nΦ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hnΦ_ae] with r hr
      rw [hr, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg nΦ, norm_nonneg Ψ]
  have hinner : ∫ r : ℝ, ‖Ψ r‖ ∂μ_s = ⟪oneLp, nΦ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hnΦ_ae] with r h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
  rw [hinner, ← hone_norm, ← hnΦ_norm]
  exact real_inner_le_norm oneLp nΦ

private lemma intervalIntegrable_symCutLpOp_double {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (Ψ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
      ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ) volume 0 t := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let T_tri : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ t }
  have hT_tri : MeasurableSet T_tri :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  let L_Sχ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := innerSL ℂ (symCutLpOp N a b g)
  have hΨ_int : IntervalIntegrable (fun r : ℝ ↦ ‖Ψ r‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact (Lp.memLp Ψ).norm.integrable one_le_two
  have hasm_s : AEStronglyMeasurable
      (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ) μ_s := by
    have h_ind_eq : (fun s : ℝ ↦ ∫ r : ℝ, T_tri.indicator
          (fun q : ℝ × ℝ ↦
            L_Sχ (semigroupOp a b (q.1 - q.2) ha (Ψ q.2))) (s, r) ∂μ_s) =ᵐ[μ_s]
        fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hsub_s : Set.Ioc 0 s ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hs.2
      have heq_r : (fun r : ℝ ↦ T_tri.indicator
            (fun q : ℝ × ℝ ↦
              L_Sχ (semigroupOp a b (q.1 - q.2) ha (Ψ q.2))) (s, r)) =
          (Set.Ioc 0 s).indicator (fun r ↦
            ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ) := by
        ext r
        by_cases hr : r ∈ Set.Ioc 0 s
        · have hq : (s, r) ∈ T_tri := ⟨hr.1, hr.2, hs.2⟩
          simp [hr, hq, L_Sχ]
        · have hq : (s, r) ∉ T_tri := fun h ↦ hr ⟨h.1, h.2.1⟩
          simp [hr, hq]
      dsimp only
      rw [heq_r, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset hsub_s,
        intervalIntegral.integral_of_le hs.1.le]
    have hasm_prod : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ L_Sχ (semigroupOp a b (q.1 - q.2) ha (Ψ q.2)))
        (μ_s.prod μ_s) := by
      have hΨ_snd : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Ψ q.2) (μ_s.prod μ_s) :=
        (Lp.aestronglyMeasurable Ψ).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hpair : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ (q.1 - q.2, Ψ q.2)) (μ_s.prod μ_s) :=
        ((continuous_fst.sub continuous_snd).aestronglyMeasurable).prodMk hΨ_snd
      exact L_Sχ.continuous.comp_aestronglyMeasurable
        ((continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable hpair)
    exact ((hasm_prod.indicator hT_tri).integral_prod_right').congr h_ind_eq
  refine (intervalIntegrable_const
    (c := ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖))).mono_fun'
    (by rwa [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]) ?_
  rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
  have hdom_r : IntervalIntegrable
      (fun r : ℝ ↦ ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ‖Ψ r‖) volume 0 s :=
    (hΨ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs.1.le hs.2))).const_mul _
  calc ‖∫ r in (0 : ℝ)..s, ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖
      ≤ ∫ r in (0 : ℝ)..s, ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ‖Ψ r‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1.le ?_ hdom_r
        refine Eventually.of_forall fun r hr ↦ ?_
        calc ‖⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖
            ≤ ‖symCutLpOp N a b g‖ * ‖semigroupOp a b (s - r) ha (Ψ r)‖ := norm_inner_le_norm _ _
          _ ≤ ‖symCutLpOp N a b g‖ * (Real.exp (a * T) * ‖Ψ r‖) :=
              mul_le_mul_of_nonneg_left
                (norm_semigroupOp_le ha (sub_nonneg.mpr hr.2) (by linarith [hr.1, hs.2]) b (Ψ r))
                (norm_nonneg _)
          _ = ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ‖Ψ r‖ := by ring
    _ = ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ∫ r in (0 : ℝ)..s, ‖Ψ r‖ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ∫ r in (0 : ℝ)..t, ‖Ψ r‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le ht0]
        exact setIntegral_mono_set hΨ_int.1
          (Eventually.of_forall fun r ↦ norm_nonneg (Ψ r))
          (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans hs.2⟩)
    _ ≤ ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_norm_le_sqrt_mul_norm ht0 Ψ) (by positivity)

private lemma intervalIntegrable_semigroup_Lp {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ)
    (Ψ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :
    IntervalIntegrable (fun r : ℝ ↦ semigroupOp a b (t - r) ha (Ψ r)) volume 0 t := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hΨ_int : IntervalIntegrable (fun r : ℝ ↦ ‖Ψ r‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact (Lp.memLp Ψ).norm.integrable one_le_two
  have hasm_r : AEStronglyMeasurable (fun r : ℝ ↦ semigroupOp a b (t - r) ha (Ψ r)) μ_s :=
    (continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable
      (((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk
        (Lp.aestronglyMeasurable Ψ))
  refine (hΨ_int.const_mul (Real.exp (a * T))).mono_fun'
    (by rwa [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]) ?_
  rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
  exact norm_semigroupOp_le ha (sub_nonneg.mpr hr.2) (by linarith [hr.1]) b (Ψ r)

private lemma intervalIntegrable_cutLpOp_inner {t : ℝ} (ht0 : 0 ≤ t) (N : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ))
    (Ψ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :
    IntervalIntegrable (fun r : ℝ ↦ ⟪cutLpOp N g, Ψ r⟫_ℂ) volume 0 t := by
  let L_χ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := innerSL ℂ (cutLpOp N g)
  have hΨ_int : IntervalIntegrable (fun r : ℝ ↦ ‖Ψ r‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact (Lp.memLp Ψ).norm.integrable one_le_two
  refine (hΨ_int.const_mul ‖cutLpOp N g‖).mono_fun' ?_ ?_
  · rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    exact L_χ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Ψ)
  · rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ norm_inner_le_norm _ _

private lemma norm_symCutLpOp_duhamel_diff_le {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (Ψ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :
    ‖(∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ) -
      (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)⟫_ℂ -
        ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ r⟫_ℂ)‖ ≤
      ((t * ‖symCutLpOp N a b g‖ * Real.exp (a * T) +
        ‖cutLpOp N g‖ * Real.exp (a * T) + ‖cutLpOp N g‖) * Real.sqrt t) * ‖Ψ‖ := by
  have hΨ_int : IntervalIntegrable (fun r : ℝ ↦ ‖Ψ r‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact (Lp.memLp Ψ).norm.integrable one_le_two
  have h1_le : ‖∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖ ≤
      t * ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) := by
    have hpt_s : ∀ s ∈ Set.Ioc 0 t,
        ‖∫ r in (0 : ℝ)..s, ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖ ≤
          ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) := by
      intro s hs
      have hdom_r : IntervalIntegrable
          (fun r : ℝ ↦ ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ‖Ψ r‖) volume 0 s :=
        (hΨ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs.1.le hs.2))).const_mul _
      calc ‖∫ r in (0 : ℝ)..s, ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖
          ≤ ∫ r in (0 : ℝ)..s, ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ‖Ψ r‖ := by
            refine intervalIntegral.norm_integral_le_of_norm_le hs.1.le ?_ hdom_r
            refine Eventually.of_forall fun r hr ↦ ?_
            calc ‖⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖
                ≤ ‖symCutLpOp N a b g‖ * ‖semigroupOp a b (s - r) ha (Ψ r)‖ :=
                  norm_inner_le_norm _ _
              _ ≤ ‖symCutLpOp N a b g‖ * (Real.exp (a * T) * ‖Ψ r‖) :=
                  mul_le_mul_of_nonneg_left
                    (norm_semigroupOp_le ha (sub_nonneg.mpr hr.2)
                      (by linarith [hr.1, hs.2]) b (Ψ r))
                    (norm_nonneg _)
              _ = ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ‖Ψ r‖ := by ring
        _ = ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ∫ r in (0 : ℝ)..s, ‖Ψ r‖ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ∫ r in (0 : ℝ)..t, ‖Ψ r‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le ht0]
            exact setIntegral_mono_set hΨ_int.1
              (Eventually.of_forall fun r ↦ norm_nonneg (Ψ r))
              (Eventually.of_forall fun _ h ↦ ⟨h.1, h.2.trans hs.2⟩)
        _ ≤ ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) :=
            mul_le_mul_of_nonneg_left (intervalIntegral_norm_le_sqrt_mul_norm ht0 Ψ)
              (by positivity)
    calc ‖∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖
        ≤ ∫ s in (0 : ℝ)..t, ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) :=
          intervalIntegral.norm_integral_le_of_norm_le ht0
            (Eventually.of_forall hpt_s) intervalIntegrable_const
      _ = t * ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have h2_le : ‖⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)⟫_ℂ‖ ≤
      ‖cutLpOp N g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) := by
    calc ‖⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)⟫_ℂ‖
        ≤ ‖cutLpOp N g‖ * ‖∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖cutLpOp N g‖ * ∫ r in (0 : ℝ)..t, Real.exp (a * T) * ‖Ψ r‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine intervalIntegral.norm_integral_le_of_norm_le ht0 ?_ (hΨ_int.const_mul _)
          exact Eventually.of_forall fun r hr ↦
            norm_semigroupOp_le ha (sub_nonneg.mpr hr.2) (by linarith [hr.1]) b (Ψ r)
      _ = ‖cutLpOp N g‖ * Real.exp (a * T) * ∫ r in (0 : ℝ)..t, ‖Ψ r‖ := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ ‖cutLpOp N g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_norm_le_sqrt_mul_norm ht0 Ψ) (by positivity)
  have h3_le : ‖∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ r⟫_ℂ‖ ≤ ‖cutLpOp N g‖ * (Real.sqrt t * ‖Ψ‖) := by
    calc ‖∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ r⟫_ℂ‖
        ≤ ∫ r in (0 : ℝ)..t, ‖cutLpOp N g‖ * ‖Ψ r‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht0
            (Eventually.of_forall fun r _ ↦ norm_inner_le_norm _ _) (hΨ_int.const_mul _)
      _ = ‖cutLpOp N g‖ * ∫ r in (0 : ℝ)..t, ‖Ψ r‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ ‖cutLpOp N g‖ * (Real.sqrt t * ‖Ψ‖) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_norm_le_sqrt_mul_norm ht0 Ψ) (norm_nonneg _)
  calc ‖(∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ) -
        (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)⟫_ℂ -
          ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ r⟫_ℂ)‖
      ≤ ‖∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
            ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖ +
          ‖⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)⟫_ℂ -
            ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ r⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
            ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖ +
          (‖⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)⟫_ℂ‖ +
            ‖∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ r⟫_ℂ‖) :=
        add_le_add_right (norm_sub_le _ _) _
    _ ≤ t * ‖symCutLpOp N a b g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) +
          (‖cutLpOp N g‖ * Real.exp (a * T) * (Real.sqrt t * ‖Ψ‖) +
            ‖cutLpOp N g‖ * (Real.sqrt t * ‖Ψ‖)) := by linarith
    _ = ((t * ‖symCutLpOp N a b g‖ * Real.exp (a * T) +
          ‖cutLpOp N g‖ * Real.exp (a * T) + ‖cutLpOp N g‖) * Real.sqrt t) * ‖Ψ‖ := by ring

private lemma memLp_simpleFuncIoc (t : ℝ)
    (f : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ))) :
    MemLp f 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  refine MemLp.of_bound f.aestronglyMeasurable (∑ g ∈ f.range, ‖g‖) (.of_forall fun r ↦ ?_)
  exact Finset.single_le_sum (fun g _ ↦ norm_nonneg g) (MeasureTheory.SimpleFunc.mem_range_self f r)

private def simpleFuncToLpIoc (t : ℝ)
    (f : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ))) :
    Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) :=
  (memLp_simpleFuncIoc t f).toLp f

private lemma coeFn_simpleFuncToLpIoc (t : ℝ)
    (f : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ))) :
    (⇑(simpleFuncToLpIoc t f) : ℝ → Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[(volume : Measure ℝ).restrict
      (Set.Ioc 0 t)] f :=
  (memLp_simpleFuncIoc t f).coeFn_toLp

private lemma intervalIntegrable_simpleFunc_double {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (f : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ))) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
      ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (f r)⟫_ℂ) volume 0 t := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hf_ae := coeFn_simpleFuncToLpIoc t f
  have h_eq_lp : (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (f r)⟫_ℂ) =ᵐ[μ_s]
      fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (simpleFuncToLpIoc t f r)⟫_ℂ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hsub_s : Set.Ioc 0 s ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hs.2
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := s) hs.1.le]
    filter_upwards [ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset hsub_s hf_ae)] with r hr hmem_r
    rw [hr hmem_r]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
    (intervalIntegrable_symCutLpOp_double ha ht0 htT b N g
      (simpleFuncToLpIoc t f))).congr h_eq_lp.symm

private lemma intervalIntegrable_simpleFunc_inner_row {a T t s : ℝ} (ha : 0 ≤ a)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ))
    (f : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ))) :
    IntervalIntegrable (fun r : ℝ ↦
      ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (f r)⟫_ℂ) volume 0 s := by
  have hasm_r : AEStronglyMeasurable
      (fun r : ℝ ↦ ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (f r)⟫_ℂ)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 s)) :=
    (innerSL ℂ (symCutLpOp N a b g)).continuous.comp_aestronglyMeasurable
      ((continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable
        (((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk
          f.aestronglyMeasurable))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs0]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ∑ h ∈ f.range, ‖h‖)).mono' hasm_r ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
  calc ‖⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (f r)⟫_ℂ‖
      ≤ ‖symCutLpOp N a b g‖ * ‖semigroupOp a b (s - r) ha (f r)‖ := norm_inner_le_norm _ _
    _ ≤ ‖symCutLpOp N a b g‖ * (Real.exp (a * T) * ‖f r‖) :=
        mul_le_mul_of_nonneg_left
          (norm_semigroupOp_le ha (sub_nonneg.mpr hr.2) (by linarith [hr.1, hst, htT]) b (f r))
          (norm_nonneg _)
    _ ≤ ‖symCutLpOp N a b g‖ * (Real.exp (a * T) * ∑ h ∈ f.range, ‖h‖) := by
        gcongr
        exact Finset.single_le_sum (fun h _ ↦ norm_nonneg h)
          (MeasureTheory.SimpleFunc.mem_range_self f r)
    _ = ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ∑ h ∈ f.range, ‖h‖ := by ring

private lemma integral_inner_symCutLpOp_duhamel_simpleFunc {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (g_fn : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ))) :
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (g_fn r)⟫_ℂ) =
      ⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (g_fn r)⟫_ℂ -
        ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, g_fn r⟫_ℂ := by
  have hf_int_t1 : ∀ f : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ)),
      IntervalIntegrable (fun r : ℝ ↦ semigroupOp a b (t - r) ha (f r)) volume 0 t := by
    intro f
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
      (intervalIntegrable_semigroup_Lp ha ht0 htT b
        (simpleFuncToLpIoc t f))).congr
      ((coeFn_simpleFuncToLpIoc t f).mono fun r hr ↦ by dsimp only; rw [hr])
  have hf_int_t2 : ∀ f : MeasureTheory.SimpleFunc ℝ (Lp ℂ 2 (volume : Measure ℝ)),
      IntervalIntegrable (fun r : ℝ ↦ ⟪cutLpOp N g, f r⟫_ℂ) volume 0 t := by
    intro f
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
      (intervalIntegrable_cutLpOp_inner ht0 N g
        (simpleFuncToLpIoc t f))).congr
      ((coeFn_simpleFuncToLpIoc t f).mono fun r hr ↦ by dsimp only; rw [hr])
  refine MeasureTheory.SimpleFunc.induction
    (fun h₀ E hE ↦ integral_inner_symCutLpOp_duhamel_ind_eq ha ht0 htT b N g hE h₀)
    (fun {f₁ f₂} _ ih₁ ih₂ ↦ ?_) g_fn
  have hLHS_add : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha ((f₁ + f₂) r)⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (f₁ r)⟫_ℂ) +
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (f₂ r)⟫_ℂ) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_simpleFunc_double ha ht0 htT b N g f₁)
      (intervalIntegrable_simpleFunc_double ha ht0 htT b N g f₂)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_simpleFunc_inner_row ha hs.1.le hs.2 htT b N g f₁)
      (intervalIntegrable_simpleFunc_inner_row ha hs.1.le hs.2 htT b N g f₂)]
    refine intervalIntegral.integral_congr_ae (.of_forall fun r _ ↦ ?_)
    simp only [FunLike.coe_add, Pi.add_apply, map_add, inner_add_right]
  have hRHS1_add : ⟪cutLpOp N g,
      ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha ((f₁ + f₂) r)⟫_ℂ =
      ⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (f₁ r)⟫_ℂ +
        ⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (f₂ r)⟫_ℂ := by
    rw [← inner_add_right]
    congr 1
    rw [← intervalIntegral.integral_add (hf_int_t1 f₁) (hf_int_t1 f₂)]
    refine intervalIntegral.integral_congr_ae (.of_forall fun r _ ↦ ?_)
    simp only [FunLike.coe_add, Pi.add_apply, map_add]
  have hRHS2_add : (∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, (f₁ + f₂) r⟫_ℂ) =
      (∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, f₁ r⟫_ℂ) + ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, f₂ r⟫_ℂ := by
    rw [← intervalIntegral.integral_add (hf_int_t2 f₁) (hf_int_t2 f₂)]
    refine intervalIntegral.integral_congr_ae (.of_forall fun r _ ↦ ?_)
    simp only [FunLike.coe_add, Pi.add_apply, inner_add_right]
  rw [hLHS_add, hRHS1_add, hRHS2_add, ih₁, ih₂]
  ring

private lemma sub_integral_inner_symCutLpOp_duhamel {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (Ψ₁ Ψ₂ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :
    ((∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ₁ r)⟫_ℂ) -
        (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ₁ r)⟫_ℂ -
          ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ₁ r⟫_ℂ)) -
      ((∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ₂ r)⟫_ℂ) -
        (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ₂ r)⟫_ℂ -
          ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ₂ r⟫_ℂ)) =
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha ((Ψ₁ - Ψ₂) r)⟫_ℂ) -
        (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha ((Ψ₁ - Ψ₂) r)⟫_ℂ -
          ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, (Ψ₁ - Ψ₂) r⟫_ℂ) := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hsub_ae : (⇑(Ψ₁ - Ψ₂) : ℝ → Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[μ_s]
      fun r ↦ Ψ₁ r - Ψ₂ r := Lp.coeFn_sub Ψ₁ Ψ₂
  have h1 : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha ((Ψ₁ - Ψ₂) r)⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ₁ r)⟫_ℂ) -
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ₂ r)⟫_ℂ) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_symCutLpOp_double ha ht0 htT b N g Ψ₁)
      (intervalIntegrable_symCutLpOp_double ha ht0 htT b N g Ψ₂)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hsub_s : Set.Ioc 0 s ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hs.2
    have hint_r : ∀ Ψ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s,
        IntervalIntegrable (fun r : ℝ ↦
          ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ) volume 0 s := by
      intro Ψ
      have hΨ_int : IntervalIntegrable (fun r : ℝ ↦ ‖Ψ r‖) volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le]
        exact IntegrableOn.mono_set ((Lp.memLp Ψ).norm.integrable one_le_two) hsub_s
      have hasm_r : AEStronglyMeasurable
          (fun r : ℝ ↦ ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ)
          ((volume : Measure ℝ).restrict (Set.Ioc 0 s)) :=
        (innerSL ℂ (symCutLpOp N a b g)).continuous.comp_aestronglyMeasurable
          ((continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable
            (((continuous_const.sub continuous_id).aestronglyMeasurable).prodMk
              ((Lp.aestronglyMeasurable Ψ).mono_measure (Measure.restrict_mono hsub_s le_rfl))))
      refine (hΨ_int.const_mul (‖symCutLpOp N a b g‖ * Real.exp (a * T))).mono_fun'
        (by rwa [Set.uIoc_of_le (a := (0 : ℝ)) (b := s) hs.1.le]) ?_
      rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := s) hs.1.le]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
      calc ‖⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ‖
          ≤ ‖symCutLpOp N a b g‖ * ‖semigroupOp a b (s - r) ha (Ψ r)‖ := norm_inner_le_norm _ _
        _ ≤ ‖symCutLpOp N a b g‖ * (Real.exp (a * T) * ‖Ψ r‖) :=
            mul_le_mul_of_nonneg_left
              (norm_semigroupOp_le ha (sub_nonneg.mpr hr.2) (by linarith [hr.1, hs.2]) b (Ψ r))
              (norm_nonneg _)
        _ = ‖symCutLpOp N a b g‖ * Real.exp (a * T) * ‖Ψ r‖ := by ring
    rw [← intervalIntegral.integral_sub (hint_r Ψ₁) (hint_r Ψ₂)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := s) hs.1.le]
    filter_upwards [ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset hsub_s hsub_ae)] with r hr hmem_r
    rw [hr hmem_r, map_sub, inner_sub_right]
  have h2 : ⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha ((Ψ₁ - Ψ₂) r)⟫_ℂ =
      ⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ₁ r)⟫_ℂ -
        ⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ₂ r)⟫_ℂ := by
    rw [← inner_sub_right]
    congr 1
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_semigroup_Lp ha ht0 htT b Ψ₁)
      (intervalIntegrable_semigroup_Lp ha ht0 htT b Ψ₂)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    filter_upwards [ae_imp_of_ae_restrict hsub_ae] with r hr hmem_r
    rw [hr hmem_r, map_sub]
  have h3 : (∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, (Ψ₁ - Ψ₂) r⟫_ℂ) =
      (∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ₁ r⟫_ℂ) - ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ₂ r⟫_ℂ := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_cutLpOp_inner ht0 N g Ψ₁)
      (intervalIntegrable_cutLpOp_inner ht0 N g Ψ₂)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    filter_upwards [ae_imp_of_ae_restrict hsub_ae] with r hr hmem_r
    rw [hr hmem_r, inner_sub_right]
  rw [h1, h2, h3]
  ring

private lemma integral_inner_symCutLpOp_duhamel_all {a T t : ℝ} (ha : 0 ≤ a)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (b : ℝ) (N : ℕ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (Φ : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Φ r)⟫_ℂ) =
      ⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Φ r)⟫_ℂ -
        ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Φ r⟫_ℂ := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let C_op : ℝ := (t * ‖symCutLpOp N a b g‖ * Real.exp (a * T) +
    ‖cutLpOp N g‖ * Real.exp (a * T) + ‖cutLpOp N g‖) * Real.sqrt t
  have hC_op : 0 ≤ C_op := by dsimp only [C_op]; positivity
  let D : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s → ℂ := fun Ψ ↦
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (Ψ r)⟫_ℂ) -
      (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (Ψ r)⟫_ℂ -
        ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, Ψ r⟫_ℂ)
  have hD_cont : Continuous D := by
    rw [Metric.continuous_iff]
    intro Ψ₀ ε hε
    refine ⟨ε / (C_op + 1), div_pos hε (by linarith), fun Ψ hΨ ↦ ?_⟩
    rw [dist_eq_norm] at hΨ ⊢
    rw [sub_integral_inner_symCutLpOp_duhamel ha ht0 htT b N g Ψ Ψ₀]
    calc ‖D (Ψ - Ψ₀)‖
        ≤ C_op * ‖Ψ - Ψ₀‖ := norm_symCutLpOp_duhamel_diff_le ha ht0 htT b N g (Ψ - Ψ₀)
      _ ≤ C_op * (ε / (C_op + 1)) := mul_le_mul_of_nonneg_left hΨ.le hC_op
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  suffices hzero : D Φ = 0 from sub_eq_zero.mp hzero
  refine (Lp.simpleFunc.denseRange (E := Lp ℂ 2 (volume : Measure ℝ)) (p := 2)
    (μ := μ_s) ENNReal.ofNat_ne_top).induction_on Φ (isClosed_eq hD_cont continuous_const)
    fun sf ↦ ?_
  dsimp only [D]
  obtain ⟨s_fn, hs_fn⟩ := sf.2
  have hsf_ae : (⇑(sf : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s) :
      ℝ → Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[μ_s] s_fn := by
    have h1 : (sf : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s) = simpleFuncToLpIoc t s_fn := by
      rw [Subtype.ext_iff]
      exact hs_fn.symm
    rw [h1]
    exact coeFn_simpleFuncToLpIoc t s_fn
  have hD_congr : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha
          ((sf : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s) r)⟫_ℂ) -
      (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha
          ((sf : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s) r)⟫_ℂ -
        ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g,
          (sf : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s) r⟫_ℂ) =
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (s_fn r)⟫_ℂ) -
      (⟪cutLpOp N g, ∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (s_fn r)⟫_ℂ -
        ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, s_fn r⟫_ℂ) := by
    congr 1
    · refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hsub_s : Set.Ioc 0 s ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hs.2
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := s) hs.1.le]
      filter_upwards [ae_imp_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset hsub_s hsf_ae)] with r hr hmem_r
      rw [hr hmem_r]
    · congr 1
      · congr 1
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
        filter_upwards [ae_imp_of_ae_restrict hsf_ae] with r hr hmem_r
        rw [hr hmem_r]
      · refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
        filter_upwards [ae_imp_of_ae_restrict hsf_ae] with r hr hmem_r
        rw [hr hmem_r]
  rw [hD_congr, integral_inner_symCutLpOp_duhamel_simpleFunc ha ht0 htT b N g s_fn, sub_self]

private lemma memLp_forcingFiltered {T t : ℝ} (htT : t ≤ T) (G : ℝ → ℝ)
    (hG_int : Integrable G volume) {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (v : W162 T) :
    MemLp (fun r : ℝ ↦ kernelMultOp G hG_int (forcingFourierSlice hF T v r)) 2
      ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  let μ_T : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin_T : IsFiniteMeasure μ_T := ⟨by simp [μ_T]⟩
  have hasm_H : AEStronglyMeasurable
      (fun r : ℝ ↦ kernelMultOp G hG_int (forcingFourierSlice hF T v r)) μ_s :=
    ((kernelMultOp G hG_int).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_forcingFourierSlice hF T v)).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  have h1 : MemLp (fun r : ℝ ↦ ‖stripSliceLp T (W162.val v) r‖) 2 μ_T := by
    rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_stripSliceLp T _).norm]
    have heq : (fun r : ℝ ↦ ‖‖stripSliceLp T (W162.val v) r‖‖ ^ 2) =ᵐ[μ_T]
        fun r : ℝ ↦ ∫ x : ℝ, (W162.val v) (x, r) ^ 2 := by
      filter_upwards [ae_coeFn_stripSliceLp T (W162.val v)] with r hr
      rw [Real.norm_of_nonneg (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hr] with x hx
      rw [hx, stripSlice_def, Real.norm_eq_abs, sq_abs]
    exact ((Lp.memLp (W162.val v)).integrable_sq.integral_prod_right).congr heq.symm
  have hdom : MemLp
      (fun r : ℝ ↦ (∫ x : ℝ, |G x|) *
        (hF.k * ‖stripSliceLp T (W162.val v) r‖ + ‖hF.h_memLp.toLp hF.h‖)) 2 μ_s :=
    (((h1.const_mul hF.k).add (memLp_const _)).const_mul _).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl)
  refine hdom.mono hasm_H ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ ?_
  exact ((norm_kernelMultOp_le G hG_int (forcingFourierSlice hF T v r)).trans
    (mul_le_mul_of_nonneg_left (norm_forcingFourierSlice_le hF T v r)
      (integral_nonneg fun _ ↦ abs_nonneg _))).trans (Real.le_norm_self _)

private lemma inner_cutLpOp_duhamelUHat_eq {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) (N : ℕ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪cutLpOp N g,
      u0Hat u₀ + ∫ s in (0 : ℝ)..t, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s⟫_ℂ =
      ⟪cutLpOp N g, duhamelUHat a b ha G hG_int hF T u₀ v t⟫_ℂ := by
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let H : ℝ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun s ↦ kernelMultOp G hG_int (forcingFourierSlice hF T v s)
  have hH_mem : MemLp H 2 μ_s := memLp_forcingFiltered htT G hG_int hF v
  let HLp : Lp (Lp ℂ 2 (volume : Measure ℝ)) 2 μ_s := hH_mem.toLp H
  have hHLp_ae : (⇑HLp : ℝ → Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[μ_s] H := hH_mem.coeFn_toLp
  have hterm2_raw := integral_inner_symCutLpOp_duhamel_all ha ht0 htT b N g HLp
  have h1_H : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, semigroupOp a b (s - r) ha (HLp r)⟫_ℂ) =
      ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, duhamelIntegrandU a b ha G hG_int hF T v s r⟫_ℂ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hsub_s : Set.Ioc 0 s ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hs.2
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := s) hs.1.le]
    filter_upwards [ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset hsub_s hHLp_ae)] with r hr hmem_r
    rw [duhamelIntegrandU_def, hr hmem_r]
  have h2_H : (∫ r in (0 : ℝ)..t, semigroupOp a b (t - r) ha (HLp r)) =
      ∫ r in (0 : ℝ)..t, duhamelIntegrandU a b ha G hG_int hF T v t r := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    filter_upwards [ae_imp_of_ae_restrict hHLp_ae] with r hr hmem_r
    rw [duhamelIntegrandU_def, hr hmem_r]
  have h3_H : (∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, HLp r⟫_ℂ) =
      ∫ r in (0 : ℝ)..t, ⟪cutLpOp N g, H r⟫_ℂ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
    filter_upwards [ae_imp_of_ae_restrict hHLp_ae] with r hr hmem_r
    rw [hr hmem_r]
  rw [h1_H, h2_H, h3_H] at hterm2_raw
  let L_χ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := innerSL ℂ (cutLpOp N g)
  let L_Sχ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ := innerSL ℂ (symCutLpOp N a b g)
  have hint_step1 : IntervalIntegrable
      (fun s : ℝ ↦ ⟪symCutLpOp N a b g, semigroupOp a b s ha (u0Hat u₀)⟫_ℂ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact L_Sχ.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
      ((continuous_semigroupOp_apply a b ha (u0Hat u₀)).intervalIntegrable 0 t))
  have hint_step2 : IntervalIntegrable
      (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
        ⟪symCutLpOp N a b g, duhamelIntegrandU a b ha G hG_int hF T v s r⟫_ℂ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
      (intervalIntegrable_symCutLpOp_double ha ht0 htT b N g HLp)).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hsub_s : Set.Ioc 0 s ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hs.2
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := s) hs.1.le]
    filter_upwards [ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset hsub_s hHLp_ae)] with r hr hmem_r
    rw [duhamelIntegrandU_def, hr hmem_r]
  have hint_step3 : IntervalIntegrable (fun s : ℝ ↦ ⟪cutLpOp N g, H s⟫_ℂ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
      (L_χ.integrable_comp (hH_mem.integrable one_le_two))
  have hcomm_ut : ⟪cutLpOp N g,
      ∫ s in (0 : ℝ)..t, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s⟫_ℂ =
      ∫ s in (0 : ℝ)..t,
        ⟪cutLpOp N g, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s⟫_ℂ := by
    change L_χ (∫ s in (0 : ℝ)..t, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) =
      ∫ s in (0 : ℝ)..t, L_χ (duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s)
    exact (L_χ.intervalIntegral_comp_comm
      (intervalIntegrable_duhamelUtHat ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v)).symm
  have hsum : (∫ s in (0 : ℝ)..t,
        ⟪cutLpOp N g, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s⟫_ℂ) =
      ⟪cutLpOp N g, duhamelUHat a b ha G hG_int hF T u₀ v t⟫_ℂ - ⟪cutLpOp N g, u0Hat u₀⟫_ℂ := by
    have hcongr : (∫ s in (0 : ℝ)..t,
          ⟪cutLpOp N g, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s⟫_ℂ) =
        ∫ s in (0 : ℝ)..t,
          ((⟪symCutLpOp N a b g, semigroupOp a b s ha (u0Hat u₀)⟫_ℂ +
              ∫ r in (0 : ℝ)..s,
                ⟪symCutLpOp N a b g, duhamelIntegrandU a b ha G hG_int hF T v s r⟫_ℂ) +
            ⟪cutLpOp N g, H s⟫_ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (a := (0 : ℝ)) (b := t) ht0]
      refine Eventually.of_forall fun s hs ↦ ?_
      exact inner_cutLpOp_duhamelUtHat_slice ha hs.1.le (hs.2.trans htT) b G G6 hG_int hG6
        hG6_int hF u₀ v N g
    rw [hcongr, intervalIntegral.integral_add (hint_step1.add hint_step2) hint_step3,
      intervalIntegral.integral_add hint_step1 hint_step2,
      integral_inner_symCutLpOp_semigroup_eq ha ht0 htT b u₀ N g, hterm2_raw,
      duhamelUHat_def, inner_add_right]
    ring
  rw [inner_add_right, hcomm_ut, hsum]
  ring

/-! ### 4. Frequency-Space Bochner Time-Derivative Identity -/

theorem duhamelUHat_eq_add_intervalIntegral {a T t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (b : ℝ) (G G6 : ℝ → ℝ) (hG_int : Integrable G volume)
    (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume) {F : ℝ → ℝ → ℝ}
    (hF : Assumption12 F) (u₀ : SpaceH6) (v : W162 T) :
    duhamelUHat a b ha G hG_int hF T u₀ v t =
      u0Hat u₀ + ∫ s in (0 : ℝ)..t, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s := by
  let Δ : Lp ℂ 2 (volume : Measure ℝ) :=
    (u0Hat u₀ + ∫ s in (0 : ℝ)..t, duhamelUtHat a b ha G G6 hG_int hG6 hG6_int hF T u₀ v s) -
      duhamelUHat a b ha G hG_int hF T u₀ v t
  have hzero_N : ∀ N : ℕ, ⟪cutLpOp N Δ, Δ⟫_ℂ = 0 := by
    intro N
    dsimp only [Δ]
    rw [inner_sub_right,
      inner_cutLpOp_duhamelUHat_eq ha ht0 htT b G G6 hG_int hG6 hG6_int hF u₀ v N Δ, sub_self]
  let fn : ℕ → ℝ → ℂ := fun N p ↦ star (((cutTent N p : ℝ) : ℂ) * Δ p) * Δ p
  have hfn_eq : ∀ N : ℕ, ⟪cutLpOp N Δ, Δ⟫_ℂ = ∫ p : ℝ, fn N p := by
    intro N
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cutLpOp N Δ] with p hp
    rw [RCLike.inner_apply, hp]
    dsimp only [fn]
    simp only [starRingEnd_apply]
    ring
  have hdom_int : Integrable (fun p : ℝ ↦ ‖Δ p‖ ^ 2) volume :=
    ((Lp.memLp Δ).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun p ↦ by norm_num)
  have htendsto : Tendsto (fun N : ℕ ↦ ⟪cutLpOp N Δ, Δ⟫_ℂ) atTop (𝓝 ⟪Δ, Δ⟫_ℂ) := by
    simp_rw [hfn_eq]
    rw [L2.inner_def]
    refine tendsto_integral_of_dominated_convergence (fun p : ℝ ↦ ‖Δ p‖ ^ 2)
      (fun N ↦ ?_) hdom_int (fun N ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
    · have hc : Continuous (fun p : ℝ ↦ ((cutTent N p : ℝ) : ℂ)) := by
        have := continuous_cutTent N; fun_prop
      exact ((hc.mul_const (1 : ℂ)).aestronglyMeasurable.congr (.of_forall fun _ ↦ mul_one _) |>.mul
        (Lp.aestronglyMeasurable Δ)).star.mul (Lp.aestronglyMeasurable Δ)
    · dsimp only [fn]
      rw [norm_mul, norm_star, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (cutTent_nonneg N p)]
      calc cutTent N p * ‖Δ p‖ * ‖Δ p‖
          = cutTent N p * ‖Δ p‖ ^ 2 := by ring
        _ ≤ 1 * ‖Δ p‖ ^ 2 := mul_le_mul_of_nonneg_right (cutTent_le_one N p) (sq_nonneg _)
        _ = ‖Δ p‖ ^ 2 := one_mul _
    · dsimp only [fn]
      rw [RCLike.inner_apply, starRingEnd_apply]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Nat.ceil |p|, fun N hN ↦ ?_⟩)
      dsimp only
      have hle : |p| ≤ N + 1 := (Nat.le_ceil |p|).trans (by exact_mod_cast Nat.le_succ_of_le hN)
      rw [cutTent_eq_one_of_le hle]
      simp [mul_comm]
  have hinner_zero : ⟪Δ, Δ⟫_ℂ = 0 :=
    tendsto_nhds_unique htendsto (tendsto_const_nhds.congr fun N ↦ (hzero_N N).symm)
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hinner_zero)).symm

end Papers.arxiv_2504_10628

end
