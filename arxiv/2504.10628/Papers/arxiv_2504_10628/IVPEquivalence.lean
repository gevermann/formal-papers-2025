module

public import Papers.arxiv_2504_10628.DuhamelOperatorEq

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier-Space Duhamel Uniqueness

This file proves the Fourier-space Duhamel uniqueness theorem (`duhamel_uniqueness_fourier`),
showing that any Bochner-primitive curve
$U_{\mathrm{cont}}(t) = \widehat{u_0} + \int_0^t \widehat{u_t}(s)\,ds$ solving the frequency-space
linear evolution equation
$\widehat{u_t}(s) = (-p^6 + ibp + a) U_{\mathrm{cont}}(s) + F_{\mathrm{hat}}(s)$
for almost every $s \in (0, T]$ coincides at every $t \in [0, T]$ with the Duhamel formula.

## Main declarations

* `duhamel_uniqueness_fourier` — Fourier-space Duhamel uniqueness on $[0, T]$.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Sections 1–2:
  * `\label{hf}`, `\label{aux}`: `duhamel_uniqueness_fourier`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open MeasureTheory Complex Filter
open scoped Topology NNReal ENNReal InnerProductSpace

private lemma eq_zero_of_integral_real_test_eq_zero {u : Lp ℝ 2 (volume : Measure ℝ)}
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) χ → HasCompactSupport χ →
      ∫ x : ℝ, u x * χ x = 0) :
    u = 0 := by
  let Ω : TopologicalSpace.Opens ℝ := ⟨Set.univ, isOpen_univ⟩
  have hu_loc : LocallyIntegrableOn (⇑u) Ω volume :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hw : TauCeti.HasWeakLineDerivOn volume Ω (fun _ : ℝ ↦ (0 : ℝ)) (⇑u) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff (locallyIntegrableOn_const (0 : ℝ)) hu_loc]
    intro χ hχ hsupp _
    have h1 : (∫ x : ℝ, χ x • u x) = ∫ x : ℝ, u x * χ x := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [mul_comm]
    rw [h1, h χ hχ hsupp]
    simp
  have hae := hw.ae_eq (TauCeti.hasWeakLineDerivOn_zero (μ := volume) (Ω := Ω) (v := (1 : ℝ)))
  change (⇑u) =ᵐ[volume.restrict Set.univ] 0 at hae
  rw [Measure.restrict_univ] at hae
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℝ 2 volume] with x hx h0
  rw [hx, h0]

private lemma eq_zero_of_integral_complex_test_eq_zero {d : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) χ → HasCompactSupport χ →
      ∫ p : ℝ, d p * (χ p : ℂ) = 0) :
    d = 0 := by
  have hpart : ∀ (T_clm : ℂ →L[ℝ] ℝ), T_clm.compLp d = 0 := by
    intro T_clm
    refine eq_zero_of_integral_real_test_eq_zero fun χ hχ_s hχ_c ↦ ?_
    have hχ_mem2 : MemLp χ 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hχ_s.continuous.aestronglyMeasurable]
      exact ((continuous_pow 2).comp
        (continuous_norm.comp hχ_s.continuous)).integrable_of_hasCompactSupport
        (hχ_c.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
    have hint_c : Integrable (fun p : ℝ ↦ d p * (χ p : ℂ)) volume := by
      have hχc_mem2 : MemLp (fun p : ℝ ↦ (χ p : ℂ)) 2 volume := by
        change MemLp (Complex.ofReal ∘ χ) 2 volume
        rw [memLp_two_iff_integrable_sq_norm
          (Complex.continuous_ofReal.comp hχ_s.continuous).aestronglyMeasurable]
        simpa using (memLp_two_iff_integrable_sq_norm
          hχ_s.continuous.aestronglyMeasurable).mp hχ_mem2
      exact (Lp.memLp d).integrable_mul hχc_mem2
    have h0 := congrArg T_clm (h χ hχ_s hχ_c)
    rw [← T_clm.integral_comp_comm hint_c, map_zero] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [T_clm.coeFn_compLp d] with p hp
    have heq_smul : d p * (χ p : ℂ) = χ p • d p := by
      rw [Complex.real_smul, mul_comm]
    rw [hp, heq_smul, T_clm.map_smul, smul_eq_mul, mul_comm]
  have hre0 : Complex.reCLM.compLp d = 0 := hpart Complex.reCLM
  have him0 : Complex.imCLM.compLp d = 0 := hpart Complex.imCLM
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp d, Complex.imCLM.coeFn_compLp d,
    Lp.ext_iff.mp hre0, Lp.ext_iff.mp him0, Lp.coeFn_zero ℝ 2 volume,
    Lp.coeFn_zero ℂ 2 volume] with p h1 h2 h3 h4 h5 h6
  rw [h6, Pi.zero_apply]
  apply Complex.ext
  · have hre_p : (d p).re = 0 := by
      calc (d p).re = (Complex.reCLM.compLp d) p := by rw [h1, Complex.reCLM_apply]
        _ = (0 : Lp ℝ 2 volume) p := h3
        _ = 0 := by rw [h5, Pi.zero_apply]
    simp [hre_p]
  · have him_p : (d p).im = 0 := by
      calc (d p).im = (Complex.imCLM.compLp d) p := by rw [h2, Complex.imCLM_apply]
        _ = (0 : Lp ℝ 2 volume) p := h4
        _ = 0 := by rw [h5, Pi.zero_apply]
    simp [him_p]

private def freqPairingCLM (ψ : ℝ → ℂ) (hψ : MemLp ψ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ where
  toFun g := ∫ p : ℝ, g p * ψ p
  map_add' g₁ g₂ := by
    have h1 : Integrable (fun p : ℝ ↦ g₁ p * ψ p) volume := (Lp.memLp g₁).integrable_mul hψ
    have h2 : Integrable (fun p : ℝ ↦ g₂ p * ψ p) volume := (Lp.memLp g₂).integrable_mul hψ
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with p hp
    rw [hp, Pi.add_apply, add_mul]
  map_smul' c g := by
    have h1 : Integrable (fun p : ℝ ↦ g p * ψ p) volume := (Lp.memLp g).integrable_mul hψ
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with p hp
    rw [hp, Pi.smul_apply, smul_eq_mul, mul_assoc]
  cont := by
    have hmem_conj : MemLp (fun p : ℝ ↦ star (ψ p)) 2 volume := by
      change MemLp (star ψ) 2 volume
      rw [memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable.star]
      have hsq : (fun p : ℝ ↦ ‖(star ψ) p‖ ^ 2) = fun p : ℝ ↦ ‖ψ p‖ ^ 2 := by ext p; simp
      rw [hsq]
      exact (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ
    have heq : (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ ∫ p : ℝ, g p * ψ p) =
        fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ ⟪hmem_conj.toLp (fun p ↦ star (ψ p)), g⟫_ℂ := by
      ext g
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_conj.coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
    rw [heq]
    exact Continuous.inner continuous_const continuous_id

private lemma l2_pairing_le_norm_mul {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 (volume : Measure ℝ))
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖∫ p : ℝ, g p * ψ p‖ ≤ ‖hψ.toLp ψ‖ * ‖g‖ := by
  have hinner : (∫ p : ℝ, ‖(hψ.toLp ψ) p‖ * ‖g p‖) =
      ⟪(Lp.memLp (hψ.toLp ψ)).norm.toLp (fun p ↦ ‖(hψ.toLp ψ) p‖),
        (Lp.memLp g).norm.toLp (fun p ↦ ‖g p‖)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp (hψ.toLp ψ)).norm.coeFn_toLp,
      (Lp.memLp g).norm.coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  calc ‖∫ p : ℝ, g p * ψ p‖
      ≤ ∫ p : ℝ, ‖g p * ψ p‖ := norm_integral_le_integral_norm _
    _ = ∫ p : ℝ, ‖(hψ.toLp ψ) p‖ * ‖g p‖ := by
        refine integral_congr_ae ?_
        filter_upwards [hψ.coeFn_toLp] with p hp
        rw [hp, norm_mul, mul_comm]
    _ ≤ ‖hψ.toLp ψ‖ * ‖g‖ := by
        rw [hinner]
        calc ⟪(Lp.memLp (hψ.toLp ψ)).norm.toLp (fun p ↦ ‖(hψ.toLp ψ) p‖),
              (Lp.memLp g).norm.toLp (fun p ↦ ‖g p‖)⟫_ℝ
            ≤ ‖(Lp.memLp (hψ.toLp ψ)).norm.toLp (fun p ↦ ‖(hψ.toLp ψ) p‖)‖ *
                ‖(Lp.memLp g).norm.toLp (fun p ↦ ‖g p‖)‖ :=
              (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _))
          _ = ‖hψ.toLp ψ‖ * ‖g‖ := by
              congr 1
              · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                  ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
                refine integral_congr_ae ?_
                filter_upwards [(Lp.memLp (hψ.toLp ψ)).norm.coeFn_toLp] with p hp
                simp [hp]
              · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                  ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
                refine integral_congr_ae ?_
                filter_upwards [(Lp.memLp g).norm.coeFn_toLp] with p hp
                simp [hp]

private lemma continuous_symbol_loc (a b : ℝ) : Continuous (symbol a b) := by
  have heq : symbol a b =
      fun p : ℝ ↦ ((-p ^ 6 + a : ℝ) : ℂ) + ((b * p : ℝ) : ℂ) * Complex.I :=
    funext (symbol_def a b)
  rw [heq]
  fun_prop

private lemma pow_six_nonneg (p : ℝ) : 0 ≤ p ^ 6 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul']; exact sq_nonneg _

private lemma pow_six_le_of_mem_Icc {p R : ℝ} (hp : p ∈ Set.Icc (-R) R) : p ^ 6 ≤ R ^ 6 := by
  calc p ^ 6 ≤ |p ^ 6| := le_abs_self _
    _ = |p| ^ 6 := abs_pow p 6
    _ ≤ R ^ 6 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp) 6

private lemma norm_exp_smul_symbol_le_of_mem_Icc {a b τ R p : ℝ} (hp : p ∈ Set.Icc (-R) R) :
    ‖Complex.exp (τ • symbol a b p)‖ ≤ Real.exp (|τ| * (R ^ 6 + |a|)) := by
  rw [Complex.real_smul, norm_exp_mul_symbol]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -τ * p ^ 6 ≤ |τ| * R ^ 6 :=
    (mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_six_nonneg p)).trans
      (mul_le_mul_of_nonneg_left (pow_six_le_of_mem_Icc hp) (abs_nonneg _))
  have h2 : a * τ ≤ |τ| * |a| := by
    calc a * τ ≤ |a * τ| := le_abs_self _
      _ = |τ| * |a| := by rw [abs_mul, mul_comm]
  linarith

private lemma continuous_freqKer (a b t s : ℝ) {χ : ℝ → ℝ} (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) :
    Continuous (fun p : ℝ ↦ (χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)) := by
  have heq : (fun p : ℝ ↦ (χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)) =
      fun p : ℝ ↦ (χ p : ℂ) * Complex.exp (((t - s : ℝ) : ℂ) * symbol a b p) := by
    funext p; rw [Complex.real_smul]
  rw [heq]
  exact (Complex.continuous_ofReal.comp hχ_s.continuous).mul
    (Complex.continuous_exp.comp (continuous_const.mul (continuous_symbol_loc a b)))

private lemma exists_support_box_and_bound {χ : ℝ → ℝ}
    (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_c : HasCompactSupport χ) :
    ∃ (R M : ℝ), 0 < R ∧ 0 < M ∧ tsupport χ ⊆ Set.Icc (-R) R ∧ ∀ p : ℝ, |χ p| ≤ M := by
  obtain ⟨B, hB⟩ := hχ_c.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max B 1, ?_⟩
  have hR : tsupport χ ⊆ Set.Icc (-(max B 1)) (max B 1) := by
    intro p hp
    have hpB := hB hp
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hpB
    exact abs_le.mp (hpB.trans (le_max_left _ _))
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨p₀, _, hp₀⟩ := hχ_c.isCompact.exists_isMaxOn hne hχ_s.continuous.abs.continuousOn
    refine ⟨|χ p₀| + 1, by positivity, by positivity, hR, fun p ↦ ?_⟩
    by_cases hp : p ∈ tsupport χ
    · have hle : |χ p| ≤ |χ p₀| := hp₀ hp
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; positivity
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, by positivity, zero_lt_one, hR, fun p ↦ ?_⟩
    have hp : p ∉ tsupport χ := by simp [hne]
    rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact zero_le_one

private lemma memLp_freqKer (a b t s : ℝ) {χ : ℝ → ℝ}
    (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_c : HasCompactSupport χ) :
    MemLp (fun p : ℝ ↦ (χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)) 2 volume := by
  obtain ⟨R, M, hR_pos, hM_pos, hR, hM⟩ := exists_support_box_and_bound hχ_s hχ_c
  have hc := continuous_freqKer a b t s hχ_s
  let B : ℝ := (M * Real.exp (|t - s| * (R ^ 6 + |a|))) ^ 2
  have hdom : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ B)) volume :=
    (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine hdom.mono'
    ((continuous_pow 2).comp (continuous_norm.comp hc)).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ Set.Icc (-R) R
  · simp only [hp, Set.indicator_of_mem]
    have hexp := norm_exp_smul_symbol_le_of_mem_Icc (a := a) (b := b) (τ := t - s) hp
    have h1 : ‖(χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)‖ ≤
        M * Real.exp (|t - s| * (R ^ 6 + |a|)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hM p) hexp (norm_nonneg _) hM_pos.le
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have h0 : χ p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hR hm)
    simp [hp, h0]

private lemma memLp_symFreqKer (a b t s : ℝ) {χ : ℝ → ℝ}
    (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_c : HasCompactSupport χ) :
    MemLp (fun p : ℝ ↦
      -symbol a b p * ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p))) 2 volume := by
  obtain ⟨R, M, hR_pos, hM_pos, hR, hM⟩ := exists_support_box_and_bound hχ_s hχ_c
  have hc : Continuous (fun p : ℝ ↦
      -symbol a b p * ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p))) :=
    (continuous_symbol_loc a b).neg.mul (continuous_freqKer a b t s hχ_s)
  let B : ℝ := ((R ^ 6 + |b| * R + |a|) * M * Real.exp (|t - s| * (R ^ 6 + |a|))) ^ 2
  have hdom : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ B)) volume :=
    (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine hdom.mono'
    ((continuous_pow 2).comp (continuous_norm.comp hc)).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ Set.Icc (-R) R
  · simp only [hp, Set.indicator_of_mem]
    have hp_abs : |p| ≤ R := abs_le.mpr hp
    have hsym : ‖-symbol a b p‖ ≤ R ^ 6 + |b| * R + |a| := by
      rw [norm_neg]
      calc ‖symbol a b p‖ = ‖(((-p ^ 6 + a : ℝ) : ℂ) + ((b * p : ℝ) : ℂ) * Complex.I)‖ := by
            rw [symbol_def]
        _ ≤ ‖(((-p ^ 6 + a : ℝ) : ℂ))‖ + ‖((b * p : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |-p ^ 6 + a| + |b * p| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|p ^ 6| + |a|) + |b| * |p| := by
            rw [abs_mul]
            exact add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_neg])) le_rfl
        _ ≤ (R ^ 6 + |a|) + |b| * R := by
            rw [abs_pow]
            have hp6 : |p| ^ 6 ≤ R ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hp_abs 6
            have hbp : |b| * |p| ≤ |b| * R := mul_le_mul_of_nonneg_left hp_abs (abs_nonneg _)
            linarith
        _ = R ^ 6 + |b| * R + |a| := by ring
    have hexp := norm_exp_smul_symbol_le_of_mem_Icc (a := a) (b := b) (τ := t - s) hp
    have h1 : ‖-symbol a b p * ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p))‖ ≤
        (R ^ 6 + |b| * R + |a|) * M * Real.exp (|t - s| * (R ^ 6 + |a|)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul (mul_le_mul hsym (hM p) (abs_nonneg _) (by positivity))
        hexp (norm_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have h0 : χ p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hR hm)
    simp [hp, h0]

private lemma integral_semigroup_ftc {a b t r : ℝ} (p : ℝ) :
    (∫ s in r..t, -symbol a b p * Complex.exp ((t - s : ℝ) • symbol a b p)) =
      1 - Complex.exp ((t - r : ℝ) • symbol a b p) := by
  have hderiv : ∀ s ∈ Set.uIcc r t,
      HasDerivAt (fun τ : ℝ ↦ Complex.exp ((t - τ : ℝ) • symbol a b p))
        (-symbol a b p * Complex.exp ((t - s : ℝ) • symbol a b p)) s := by
    intro s _
    have h1 : HasDerivAt (fun τ : ℝ ↦ ((t - τ : ℝ) : ℂ) * symbol a b p)
        ((-1 : ℂ) * symbol a b p) s := by
      have hs : HasDerivAt (fun τ : ℝ ↦ ((t - τ : ℝ) : ℂ)) (-1 : ℂ) s := by
        have hreal : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1 : ℝ) s := by
          simpa using (hasDerivAt_id s).const_sub t
        simpa using hreal.ofReal_comp
      simpa using hs.mul_const (symbol a b p)
    have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (((t - τ : ℝ) : ℂ) * symbol a b p))
        (Complex.exp (((t - s : ℝ) : ℂ) * symbol a b p) * ((-1 : ℂ) * symbol a b p)) s :=
      h1.cexp
    have h2' : HasDerivAt (fun τ : ℝ ↦ Complex.exp (((t - τ : ℝ) : ℂ) * symbol a b p))
        (-symbol a b p * Complex.exp ((t - s : ℝ) • symbol a b p)) s := by
      convert h2 using 1
      rw [Complex.real_smul]; ring
    convert h2' using 1
  have hcont :
      Continuous (fun s : ℝ ↦ -symbol a b p * Complex.exp ((t - s : ℝ) • symbol a b p)) := by
    have heq : (fun s : ℝ ↦ -symbol a b p * Complex.exp ((t - s : ℝ) • symbol a b p)) =
        fun s : ℝ ↦ -symbol a b p * Complex.exp (((t - s : ℝ) : ℂ) * symbol a b p) := by
      funext s; rw [Complex.real_smul]
    rw [heq]; have := continuous_symbol_loc a b; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable r t)]
  simp [Complex.real_smul]

private lemma norm_neg_symbol_le {a b R p : ℝ} (ha : 0 ≤ a) (hp : |p| ≤ R) :
    ‖-symbol a b p‖ ≤ R ^ 6 + |b| * R + a := by
  rw [norm_neg]
  calc ‖symbol a b p‖ = ‖(((-p ^ 6 + a : ℝ) : ℂ) + ((b * p : ℝ) : ℂ) * Complex.I)‖ := by
        rw [symbol_def]
    _ ≤ ‖(((-p ^ 6 + a : ℝ) : ℂ))‖ + ‖((b * p : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |-p ^ 6 + a| + |b * p| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|p ^ 6| + |a|) + |b| * |p| := by
        rw [abs_mul]
        exact add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_neg])) le_rfl
    _ ≤ (R ^ 6 + a) + |b| * R := by
        rw [abs_pow, abs_of_nonneg ha]
        have hp6 : |p| ^ 6 ≤ R ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hp 6
        have hbp : |b| * |p| ≤ |b| * R := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        linarith
    _ = R ^ 6 + |b| * R + a := by ring

private lemma norm_freqKer_le {a b t s M : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hst : s ≤ t)
    {χ : ℝ → ℝ} (hM : ∀ p : ℝ, |χ p| ≤ M) (p : ℝ) :
    ‖(χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)‖ ≤ M * Real.exp (a * t) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (χ p)).trans (hM p)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.real_smul]
  exact mul_le_mul (hM p)
    (norm_exp_mul_symbol_le (T := t) ha (sub_nonneg.mpr hst) (by linarith) b p)
    (norm_nonneg _) hM_nn

private lemma rect_fubini_semigroup_ftc {a b t r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hrt : r ≤ t)
    {χ : ℝ → ℝ} (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_c : HasCompactSupport χ)
    {R M : ℝ} (hR_pos : 0 < R) (hM_pos : 0 < M)
    (hR : tsupport χ ⊆ Set.Icc (-R) R) (hM : ∀ p : ℝ, |χ p| ≤ M)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ s in r..t, ∫ p : ℝ,
      (-symbol a b p * g p) * ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p))) =
    (∫ p : ℝ, g p * (χ p : ℂ)) -
      ∫ p : ℝ, g p * ((χ p : ℂ) * Complex.exp ((t - r : ℝ) • symbol a b p)) := by
  let ψ_ker : ℝ → ℝ → ℂ := fun s p ↦ (χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)
  let μ_s : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc r t)
  have hfin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let C_sym : ℝ := (R ^ 6 + |b| * R + a) * M * Real.exp (a * t)
  have hC_sym_nn : 0 ≤ C_sym := by dsimp only [C_sym]; positivity
  have hK_int : Integrable (fun q : ℝ × ℝ ↦ (-symbol a b q.2 * g q.2) * ψ_ker q.1 q.2)
      (μ_s.prod volume) := by
    have hasm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        (-symbol a b q.2 * g q.2) * ψ_ker q.1 q.2) (μ_s.prod volume) := by
      have hcont_ψ : Continuous (fun q : ℝ × ℝ ↦ ψ_ker q.1 q.2) := by
        have heq : (fun q : ℝ × ℝ ↦ ψ_ker q.1 q.2) = fun q : ℝ × ℝ ↦
            (χ q.2 : ℂ) * Complex.exp (((t - q.1 : ℝ) : ℂ) * symbol a b q.2) := by
          funext q; dsimp only [ψ_ker]; rw [Complex.real_smul]
        rw [heq]
        exact ((Complex.continuous_ofReal.comp hχ_s.continuous).comp continuous_snd).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
              ((continuous_symbol_loc a b).comp continuous_snd)))
      exact (((continuous_symbol_loc a b).neg.comp continuous_snd).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul hcont_ψ.aestronglyMeasurable
    have hdom : Integrable (fun q : ℝ × ℝ ↦
        (1 : ℝ) * ((Set.Icc (-R) R).indicator (fun _ ↦ C_sym) q.2 * ‖g q.2‖))
        (μ_s.prod volume) := by
      have h2 : Integrable (fun p : ℝ ↦
          (Set.Icc (-R) R).indicator (fun _ ↦ C_sym) p * ‖g p‖) volume := by
        have hind : MemLp ((Set.Icc (-R) R).indicator (fun _ ↦ C_sym)) 2 volume := by
          rw [memLp_two_iff_integrable_sq_norm
            (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable]
          have hsq : (fun p : ℝ ↦ ‖(Set.Icc (-R) R).indicator (fun _ ↦ C_sym) p‖ ^ 2) =
              (Set.Icc (-R) R).indicator (fun _ ↦ C_sym ^ 2) := by
            ext p; by_cases hp : p ∈ Set.Icc (-R) R <;> simp [hp]
          rw [hsq]
          exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc
        exact hind.integrable_mul (Lp.memLp g).norm
      exact (integrable_const (1 : ℝ)).mul_prod h2
    refine hdom.mono' hasm ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ .of_forall fun p ↦ ?_
      rw [norm_mul, norm_mul, one_mul]
      by_cases hp : p ∈ Set.Icc (-R) R
      · simp only [hp, Set.indicator_of_mem]
        have hsym_le := norm_neg_symbol_le (b := b) ha (abs_le.mpr hp)
        have hψ_le : ‖ψ_ker s p‖ ≤ M * Real.exp (a * t) :=
          norm_freqKer_le ha (hr0.trans hs.1.le) hs.2 hM p
        calc ‖-symbol a b p‖ * ‖g p‖ * ‖ψ_ker s p‖
            ≤ (R ^ 6 + |b| * R + a) * ‖g p‖ * (M * Real.exp (a * t)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsym_le (norm_nonneg _)) hψ_le
                (norm_nonneg _) (by positivity)
          _ = C_sym * ‖g p‖ := by dsimp only [C_sym]; ring
      · have h0 : χ p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hR hm)
        simp [hp, ψ_ker, h0]
    · have hm1 : Measurable (fun q : ℝ × ℝ ↦
          ‖(-symbol a b q.2 * g q.2) * ψ_ker q.1 q.2‖) := by
        have hcont_ψ : Continuous (fun q : ℝ × ℝ ↦ ψ_ker q.1 q.2) := by
          have heq : (fun q : ℝ × ℝ ↦ ψ_ker q.1 q.2) = fun q : ℝ × ℝ ↦
              (χ q.2 : ℂ) * Complex.exp (((t - q.1 : ℝ) : ℂ) * symbol a b q.2) := by
            funext q; dsimp only [ψ_ker]; rw [Complex.real_smul]
          rw [heq]
          exact ((Complex.continuous_ofReal.comp hχ_s.continuous).comp continuous_snd).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
                ((continuous_symbol_loc a b).comp continuous_snd)))
        exact ((((continuous_symbol_loc a b).neg.comp continuous_snd).measurable.mul
          ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).mul
          hcont_ψ.measurable).norm
      have hm2 : Measurable (fun q : ℝ × ℝ ↦
          (1 : ℝ) * ((Set.Icc (-R) R).indicator (fun _ ↦ C_sym) q.2 * ‖g q.2‖)) :=
        measurable_const.mul ((measurable_const.indicator measurableSet_Icc |>.comp
          measurable_snd).mul ((Lp.stronglyMeasurable g).norm.measurable.comp measurable_snd))
      exact measurableSet_le hm1 hm2
  rw [intervalIntegral.integral_of_le hrt, ← integral_prod _ hK_int,
    integral_prod_symm _ hK_int]
  have h1 : Integrable (fun p : ℝ ↦ g p * (χ p : ℂ)) volume :=
    (Lp.memLp g).integrable_mul (by simpa [ψ_ker] using memLp_freqKer a b t t hχ_s hχ_c)
  have h2 : Integrable (fun p : ℝ ↦ g p * ψ_ker r p) volume :=
    (Lp.memLp g).integrable_mul (memLp_freqKer a b t r hχ_s hχ_c)
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hrt]
  have heq_in : (∫ s in r..t, (-symbol a b p * g p) * ψ_ker s p) =
      (g p * (χ p : ℂ)) *
        ∫ s in r..t, -symbol a b p * Complex.exp ((t - s : ℝ) • symbol a b p) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
    dsimp only [ψ_ker]; ring
  rw [heq_in, integral_semigroup_ftc p]
  dsimp only [ψ_ker]; ring

private def freqSymCLM (a b t : ℝ) {χ : ℝ → ℝ} (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχ_c : HasCompactSupport χ) (s : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
  freqPairingCLM
    (fun p : ℝ ↦ -symbol a b p * ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)))
    (memLp_symFreqKer a b t s hχ_s hχ_c)

private lemma norm_freqSymCLM_le {a b t s R M : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (hR_pos : 0 < R) (hM_pos : 0 < M)
    {χ : ℝ → ℝ} (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_c : HasCompactSupport χ)
    (hR : tsupport χ ⊆ Set.Icc (-R) R) (hM : ∀ p : ℝ, |χ p| ≤ M)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖freqSymCLM a b t hχ_s hχ_c s g‖ ≤
      ((R ^ 6 + |b| * R + a) * M * Real.exp (a * t)) * Real.sqrt (2 * R) * ‖g‖ := by
  let C_sym : ℝ := (R ^ 6 + |b| * R + a) * M * Real.exp (a * t)
  have hC_sym_pos : 0 < C_sym := by dsimp only [C_sym]; positivity
  let kerLp := (memLp_symFreqKer a b t s hχ_s hχ_c).toLp
    (fun p : ℝ ↦ -symbol a b p * ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)))
  have hnorm_le : ‖kerLp‖ ≤ C_sym * Real.sqrt (2 * R) := by
    have hsq : ‖kerLp‖ ^ 2 ≤ (C_sym * Real.sqrt (2 * R)) ^ 2 := by
      have hL := Lp.integral_norm_sq_eq_norm_sq kerLp
      refine hL.symm.trans_le ((integral_mono_ae
        ((Lp.memLp kerLp).norm.integrable_sq.congr (.of_forall fun p ↦ by simp))
        ((integrableOn_const (s := Set.Icc (-R) R) (C := C_sym ^ 2)
          (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc) ?_).trans_eq ?_)
      · filter_upwards [(memLp_symFreqKer a b t s hχ_s hχ_c).coeFn_toLp] with p hp
        change ‖kerLp p‖ ^ 2 ≤ _
        dsimp only [kerLp]
        rw [hp]
        by_cases hmem : p ∈ Set.Icc (-R) R
        · simp only [hmem, Set.indicator_of_mem, norm_mul]
          have h1 := norm_neg_symbol_le (b := b) ha (abs_le.mpr hmem)
          have h2 := norm_freqKer_le (a := a) (b := b) ha hs0 hst hM p
          have hp_le : ‖-symbol a b p‖ *
              ‖(χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)‖ ≤ C_sym := by
            calc ‖-symbol a b p‖ * ‖(χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)‖
                ≤ (R ^ 6 + |b| * R + a) * (M * Real.exp (a * t)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = C_sym := by dsimp only [C_sym]; ring
          rw [← norm_mul]
          exact pow_le_pow_left₀ (by positivity) hp_le 2
        · have h0 : χ p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (hR hm)
          simp [h0, hmem]
      · rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
          Real.volume_Icc, sub_neg_eq_add, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
          show (C_sym * Real.sqrt (2 * R)) ^ 2 = C_sym ^ 2 * Real.sqrt (2 * R) ^ 2 by ring,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * R)]
        dsimp only [C_sym]
        ring
    nlinarith [norm_nonneg kerLp, show 0 ≤ C_sym * Real.sqrt (2 * R) by positivity]
  exact (l2_pairing_le_norm_mul (memLp_symFreqKer a b t s hχ_s hχ_c) g).trans
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))

private lemma continuous_freqSymCLM {a b t : ℝ} (ha : 0 ≤ a) {χ : ℝ → ℝ}
    (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_c : HasCompactSupport χ) :
    Continuous (freqSymCLM a b t hχ_s hχ_c) := by
  obtain ⟨R, M, hR_pos, _, hR, hM⟩ := exists_support_box_and_bound hχ_s hχ_c
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  let C_pre : ℝ := (R ^ 6 + |b| * R + a) * M
  let E_dom : ℝ := Real.exp ((|t - s₀| + 1) * (R ^ 6 + a))
  let B_dom : ℝ := C_pre ^ 2 * (2 * E_dom) ^ 2
  have htend : Tendsto (fun s : ℝ ↦ ∫ p : ℝ,
      ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C_pre ^ 2) p) *
        ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
          Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) (𝓝 s₀) (𝓝 0) := by
    have h0_eq : 𝓝 (0 : ℝ) = 𝓝 (∫ _ : ℝ, (0 : ℝ)) := by simp
    rw [h0_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ B_dom))
      (.of_forall fun s ↦ ?_)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ zero_lt_one) fun s hs ↦
        .of_forall fun p ↦ ?_)
      ((integrableOn_const (C := B_dom) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc)
      (.of_forall fun p ↦ ?_)
    · have hc : Continuous (fun p : ℝ ↦
          ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
            Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) := by
        have heq : (fun p : ℝ ↦ ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
            Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) = fun p : ℝ ↦
            ‖Complex.exp (((t - s : ℝ) : ℂ) * symbol a b p) -
              Complex.exp (((t - s₀ : ℝ) : ℂ) * symbol a b p)‖ ^ 2 := by
          funext p; rw [Complex.real_smul, Complex.real_smul]
        rw [heq]; have := continuous_symbol_loc a b; fun_prop
      exact (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable.mul
        hc.aestronglyMeasurable
    · rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _),
        abs_of_nonneg (sq_nonneg _)]
      by_cases hmem : p ∈ Set.Icc (-R) R
      · simp only [hmem, Set.indicator_of_mem]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hp6_le : p ^ 6 ≤ R ^ 6 := pow_six_le_of_mem_Icc hmem
        have hp6_nn : 0 ≤ p ^ 6 := pow_six_nonneg p
        have hts_le : |t - s| ≤ |t - s₀| + 1 := by
          have htri : |t - s| ≤ |t - s₀| + |s₀ - s| := by
            simpa [sub_add_sub_cancel] using abs_add_le (t - s₀) (s₀ - s)
          rw [abs_sub_comm] at hs
          linarith
        have h1 : ‖Complex.exp ((t - s : ℝ) • symbol a b p)‖ ≤ E_dom := by
          rw [Complex.real_smul, norm_exp_mul_symbol]
          dsimp only [E_dom]
          refine Real.exp_le_exp.mpr ?_
          have hterm1 : -(t - s) * p ^ 6 ≤ (|t - s₀| + 1) * R ^ 6 := by
            calc -(t - s) * p ^ 6 ≤ |t - s| * p ^ 6 :=
                  mul_le_mul_of_nonneg_right (neg_le_abs _) hp6_nn
              _ ≤ (|t - s₀| + 1) * R ^ 6 :=
                  mul_le_mul hts_le hp6_le hp6_nn (by positivity)
          have hterm2 : a * (t - s) ≤ (|t - s₀| + 1) * a := by
            calc a * (t - s) ≤ a * |t - s| := mul_le_mul_of_nonneg_left (le_abs_self _) ha
              _ ≤ a * (|t - s₀| + 1) := mul_le_mul_of_nonneg_left hts_le ha
              _ = (|t - s₀| + 1) * a := by ring
          linarith
        have h2 : ‖Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ≤ E_dom := by
          rw [Complex.real_smul, norm_exp_mul_symbol]
          dsimp only [E_dom]
          refine Real.exp_le_exp.mpr ?_
          have hterm1 : -(t - s₀) * p ^ 6 ≤ (|t - s₀| + 1) * R ^ 6 := by
            calc -(t - s₀) * p ^ 6 ≤ |t - s₀| * p ^ 6 :=
                  mul_le_mul_of_nonneg_right (neg_le_abs _) hp6_nn
              _ ≤ (|t - s₀| + 1) * R ^ 6 :=
                  mul_le_mul (by linarith) hp6_le hp6_nn (by positivity)
          have hterm2 : a * (t - s₀) ≤ (|t - s₀| + 1) * a := by
            calc a * (t - s₀) ≤ a * |t - s₀| := mul_le_mul_of_nonneg_left (le_abs_self _) ha
              _ ≤ a * (|t - s₀| + 1) := mul_le_mul_of_nonneg_left (by linarith) ha
              _ = (|t - s₀| + 1) * a := by ring
          linarith
        have hsub : ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
            Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ≤ 2 * E_dom :=
          (norm_sub_le _ _).trans (by linarith)
        exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
      · simp [hmem]
    · have hc : Continuous (fun s : ℝ ↦
          (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C_pre ^ 2) p *
            ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
              Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) := by
        have heq : (fun s : ℝ ↦
            (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C_pre ^ 2) p *
              ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
                Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) = fun s : ℝ ↦
            (Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C_pre ^ 2) p *
              ‖Complex.exp (((t - s : ℝ) : ℂ) * symbol a b p) -
                Complex.exp (((t - s₀ : ℝ) : ℂ) * symbol a b p)‖ ^ 2 := by
          funext s; rw [Complex.real_smul, Complex.real_smul]
        rw [heq]; have := continuous_symbol_loc a b; fun_prop
      simpa using hc.tendsto s₀
  rw [Metric.tendsto_nhds] at htend
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.mem_nhds_iff.mp (htend ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε)))
  refine ⟨r₀, hr₀_pos, fun s hs ↦ ?_⟩
  have hlt_sq : dist (∫ p : ℝ,
      ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C_pre ^ 2) p) *
        ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
          Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) 0 < (ε / 2) ^ 2 := hr₀_sub hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (sq_nonneg _))] at hlt_sq
  rw [dist_eq_norm]
  have hop_le : ‖freqSymCLM a b t hχ_s hχ_c s - freqSymCLM a b t hχ_s hχ_c s₀‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      let diff_fn : ℝ → ℂ := fun p : ℝ ↦ -symbol a b p *
        ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p) -
         (χ p : ℂ) * Complex.exp ((t - s₀ : ℝ) • symbol a b p))
      have hdiff_mem : MemLp diff_fn 2 volume := by
        have heq : diff_fn = fun p : ℝ ↦
            (-symbol a b p * ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p))) -
            (-symbol a b p * ((χ p : ℂ) * Complex.exp ((t - s₀ : ℝ) • symbol a b p))) := by
          funext p; dsimp only [diff_fn]; ring
        rw [heq]
        exact (memLp_symFreqKer a b t s hχ_s hχ_c).sub (memLp_symFreqKer a b t s₀ hχ_s hχ_c)
      let diffLp := hdiff_mem.toLp diff_fn
      have hnorm_diff_sq : ‖diffLp‖ ^ 2 ≤
          ∫ p : ℝ, ((Set.Icc (-R) R).indicator (fun _ : ℝ ↦ C_pre ^ 2) p) *
            ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
              Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2 := by
        have hL := Lp.integral_norm_sq_eq_norm_sq diffLp
        refine hL.symm.trans_le (integral_mono_ae
          ((Lp.memLp diffLp).norm.integrable_sq.congr (.of_forall fun p ↦ by simp)) ?_ ?_)
        · have hc : Continuous (fun p : ℝ ↦ ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
              Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) := by
            have heq : (fun p : ℝ ↦ ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
                Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2) = fun p : ℝ ↦
                ‖Complex.exp (((t - s : ℝ) : ℂ) * symbol a b p) -
                  Complex.exp (((t - s₀ : ℝ) : ℂ) * symbol a b p)‖ ^ 2 := by
              funext p; rw [Complex.real_smul, Complex.real_smul]
            rw [heq]; have := continuous_symbol_loc a b; fun_prop
          obtain ⟨B2, hB2⟩ :=
            (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hc.continuousOn
          exact ((integrableOn_const (s := Set.Icc (-R) R) (C := C_pre ^ 2 * |B2|)
            (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
            ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable.mul
              hc.aestronglyMeasurable)
            (.of_forall fun p ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              by_cases hp : p ∈ Set.Icc (-R) R
              · simp only [hp, Set.indicator_of_mem]
                rw [abs_of_nonneg (sq_nonneg C_pre), abs_of_nonneg (sq_nonneg _)]
                have hBp : ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
                    Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2 ≤ |B2| := by
                  have hb := hB2 p hp
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hb
                  exact hb.trans (le_abs_self B2)
                exact mul_le_mul_of_nonneg_left hBp (sq_nonneg C_pre)
              · simp [hp])
        · filter_upwards [hdiff_mem.coeFn_toLp] with p hp
          change ‖diffLp p‖ ^ 2 ≤ _
          dsimp only [diffLp]
          rw [hp]
          by_cases hmem : p ∈ Set.Icc (-R) R
          · simp only [hmem, Set.indicator_of_mem]
            have h1 := norm_neg_symbol_le (b := b) ha (abs_le.mpr hmem)
            have h2 : ‖(χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p) -
                (χ p : ℂ) * Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ≤
                M * ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
                  Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ := by
              rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)
            have hprod : ‖diff_fn p‖ ≤ C_pre *
                ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
                  Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ := by
              dsimp only [diff_fn, C_pre]
              rw [norm_mul]
              calc ‖-symbol a b p‖ * ‖_‖
                  ≤ (R ^ 6 + |b| * R + a) * (M * ‖_‖) :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = ((R ^ 6 + |b| * R + a) * M) * ‖_‖ := by ring
            calc ‖diff_fn p‖ ^ 2
                ≤ (C_pre * ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
                    Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hprod 2
              _ = C_pre ^ 2 * ‖Complex.exp ((t - s : ℝ) • symbol a b p) -
                    Complex.exp ((t - s₀ : ℝ) • symbol a b p)‖ ^ 2 := by ring
          · have h0 : χ p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (hR hm)
            simp [diff_fn, h0, hmem]
      have hpair_diff :
          (freqSymCLM a b t hχ_s hχ_c s - freqSymCLM a b t hχ_s hχ_c s₀) g =
          ∫ p : ℝ, g p * diff_fn p := by
        rw [sub_apply]
        dsimp only [freqSymCLM, freqPairingCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk]
        have h1 : Integrable (fun p : ℝ ↦ g p * (-symbol a b p *
            ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)))) volume :=
          (Lp.memLp g).integrable_mul (memLp_symFreqKer a b t s hχ_s hχ_c)
        have h2 : Integrable (fun p : ℝ ↦ g p * (-symbol a b p *
            ((χ p : ℂ) * Complex.exp ((t - s₀ : ℝ) • symbol a b p)))) volume :=
          (Lp.memLp g).integrable_mul (memLp_symFreqKer a b t s₀ hχ_s hχ_c)
        rw [← integral_sub h1 h2]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [diff_fn]; ring
      have hnorm_le := (congrArg norm hpair_diff).trans_le (l2_pairing_le_norm_mul hdiff_mem g)
      have hsq_g : ‖(freqSymCLM a b t hχ_s hχ_c s - freqSymCLM a b t hχ_s hχ_c s₀) g‖ ^ 2 ≤
          ((ε / 2) * ‖g‖) ^ 2 := by
        calc ‖(freqSymCLM a b t hχ_s hχ_c s - freqSymCLM a b t hχ_s hχ_c s₀) g‖ ^ 2
            ≤ (‖diffLp‖ * ‖g‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ = ‖diffLp‖ ^ 2 * ‖g‖ ^ 2 := by ring
          _ ≤ (ε / 2) ^ 2 * ‖g‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (le_trans hnorm_diff_sq hlt_sq.le) (sq_nonneg _)
          _ = ((ε / 2) * ‖g‖) ^ 2 := by ring
      nlinarith [norm_nonneg ((freqSymCLM a b t hχ_s hχ_c s - freqSymCLM a b t hχ_s hχ_c s₀) g),
        show 0 ≤ (ε / 2) * ‖g‖ by positivity]
  linarith

private lemma freq_iterated_integral_comm {a b t : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t)
    {χ : ℝ → ℝ} (hχ_s : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_c : HasCompactSupport χ)
    (ut_hat : ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (hut_0t : IntervalIntegrable ut_hat volume 0 t) :
    (∫ s in (0 : ℝ)..t, ∫ p : ℝ, (ut_hat s) p * (χ p : ℂ)) =
      (∫ r in (0 : ℝ)..t, ∫ p : ℝ,
        (ut_hat r) p * ((χ p : ℂ) * Complex.exp ((t - r : ℝ) • symbol a b p))) +
        ∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (∫ r in (0 : ℝ)..s, ut_hat r) := by
  obtain ⟨R, M, hR_pos, hM_pos, hR, hM⟩ := exists_support_box_and_bound hχ_s hχ_c
  let C_sym : ℝ := (R ^ 6 + |b| * R + a) * M * Real.exp (a * t)
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin_t : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  let T_tri : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ t }
  have hT_tri : MeasurableSet T_tri :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  let K_sr : ℝ × ℝ → ℂ := fun q ↦
    T_tri.indicator (fun q : ℝ × ℝ ↦ freqSymCLM a b t hχ_s hχ_c q.1 (ut_hat q.2)) q
  have hK_sr_int : Integrable K_sr (μ_t.prod μ_t) := by
    have hut_int_μ : Integrable ut_hat μ_t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hut_0t
    let u_mk : ℝ → Lp ℂ 2 (volume : Measure ℝ) := hut_int_μ.1.mk ut_hat
    have hu_mk_sm : StronglyMeasurable u_mk := hut_int_μ.1.stronglyMeasurable_mk
    have hu_mk_ae : ut_hat =ᵐ[μ_t] u_mk := hut_int_μ.1.ae_eq_mk
    let K_mk : ℝ × ℝ → ℂ := fun q ↦
      T_tri.indicator (fun q : ℝ × ℝ ↦ freqSymCLM a b t hχ_s hχ_c q.1 (u_mk q.2)) q
    have hbilin : Continuous (fun p : (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ) ×
        Lp ℂ 2 (volume : Measure ℝ) ↦ p.1 p.2) :=
      (ContinuousLinearMap.id ℂ
        (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ)).isBoundedBilinearMap.continuous
    have hK_mk_sm : StronglyMeasurable K_mk :=
      (hbilin.comp_stronglyMeasurable
        (((continuous_freqSymCLM ha hχ_s hχ_c).comp continuous_fst).stronglyMeasurable.prodMk
          (hu_mk_sm.comp_measurable measurable_snd))).indicator hT_tri
    have hK_eq_ae : K_sr =ᵐ[μ_t.prod μ_t] K_mk := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ_t) (ν := μ_t)).ae_eq_comp
        hu_mk_ae] with q hq
      dsimp only [Function.comp_apply] at hq
      by_cases hq_mem : q ∈ T_tri
      · simp [K_sr, K_mk, hq_mem, hq]
      · simp [K_sr, K_mk, hq_mem]
    have hdom_mk : Integrable (fun q : ℝ × ℝ ↦
        (C_sym * Real.sqrt (2 * R)) * ‖u_mk q.2‖) (μ_t.prod μ_t) :=
      (integrable_const (C_sym * Real.sqrt (2 * R))).mul_prod
        (hut_int_μ.congr hu_mk_ae).norm
    have hK_mk_int : Integrable K_mk (μ_t.prod μ_t) := by
      refine hdom_mk.mono' hK_mk_sm.aestronglyMeasurable ?_
      rw [Measure.ae_prod_iff_ae_ae]
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ ?_
        dsimp only [K_mk]
        by_cases hq : (s, r) ∈ T_tri
        · simp only [hq, Set.indicator_of_mem]
          exact norm_freqSymCLM_le ha hs.1.le hs.2 hR_pos hM_pos hχ_s hχ_c hR hM (u_mk r)
        · simp only [hq, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
          positivity
      · exact hK_mk_sm.norm.measurableSet_le
          (stronglyMeasurable_const.mul (hu_mk_sm.norm.comp_measurable measurable_snd))
    exact hK_mk_int.congr hK_eq_ae.symm
  have hL_fub : (∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (∫ r in (0 : ℝ)..s, ut_hat r)) =
      ∫ q : ℝ × ℝ, K_sr q ∂(μ_t.prod μ_t) := by
    rw [intervalIntegral.integral_of_le ht0, MeasureTheory.integral_prod K_sr hK_sr_int]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    refine .of_forall fun s hs ↦ ?_
    have hut_0s : IntervalIntegrable ut_hat volume 0 s :=
      hut_0t.mono_set
        (by rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le ht0]; exact Set.Icc_subset_Icc_right hs.2)
    rw [← (freqSymCLM a b t hχ_s hχ_c s).intervalIntegral_comp_comm hut_0s,
      intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsub : Set.Ioo 0 s ⊆ Set.Ioc 0 t :=
      Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hs.2)
    have heq_r : (fun r : ℝ ↦ K_sr (s, r)) =
        (Set.Ioo 0 s).indicator (fun r ↦ freqSymCLM a b t hχ_s hχ_c s (ut_hat r)) := by
      ext r
      by_cases hr : r ∈ Set.Ioo 0 s
      · have hq : (s, r) ∈ T_tri := ⟨hr.1, hr.2, hs.2⟩
        simp [K_sr, hr, hq]
      · have hq : (s, r) ∉ T_tri := fun h ↦ hr ⟨h.1, h.2.1⟩
        simp [K_sr, hr, hq]
    dsimp only [μ_t]
    rw [heq_r, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hR_fub : (∫ q : ℝ × ℝ, K_sr q ∂(μ_t.prod μ_t)) =
      (∫ r in (0 : ℝ)..t, ∫ p : ℝ, (ut_hat r) p * (χ p : ℂ)) -
        ∫ r in (0 : ℝ)..t, ∫ p : ℝ,
          (ut_hat r) p * ((χ p : ℂ) * Complex.exp ((t - r : ℝ) • symbol a b p)) := by
    rw [MeasureTheory.integral_prod_symm K_sr hK_sr_int]
    let L_χ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
      freqPairingCLM (fun p : ℝ ↦ (χ p : ℂ))
        (by simpa using memLp_freqKer a b t t hχ_s hχ_c)
    have h1 : IntervalIntegrable (fun r : ℝ ↦ ∫ p : ℝ, (ut_hat r) p * (χ p : ℂ)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
      exact L_χ.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hut_0t)
    have h2 : IntervalIntegrable (fun r : ℝ ↦ ∫ p : ℝ,
        (ut_hat r) p * ((χ p : ℂ) * Complex.exp ((t - r : ℝ) • symbol a b p))) volume 0 t := by
      have hsm_sg : AEStronglyMeasurable
          (fun r : ℝ ↦ L_χ (semigroupOp a b (t - r) ha (ut_hat r))) μ_t :=
        L_χ.continuous.comp_aestronglyMeasurable
          ((continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable
            ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hut_0t).1))
      have hdom : IntervalIntegrable
          (fun r : ℝ ↦ ‖L_χ‖ * (Real.exp (a * t) * ‖ut_hat r‖)) volume 0 t :=
        (hut_0t.norm.const_mul _).const_mul _
      refine hdom.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le ht0]
        refine hsm_sg.congr ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
        change ∫ p : ℝ, (semigroupOp a b (t - r) ha (ut_hat r)) p * (χ p : ℂ) = _
        refine integral_congr_ae ?_
        filter_upwards [coeFn_semigroupOp a b (t - r) ha (ut_hat r)] with p hp
        rw [hp, max_eq_right (sub_nonneg.mpr hr.2)]
        ring
      · rw [Set.uIoc_of_le ht0]
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
        dsimp only
        have heq_r : (∫ p : ℝ, (ut_hat r) p *
            ((χ p : ℂ) * Complex.exp ((t - r : ℝ) • symbol a b p))) =
            L_χ (semigroupOp a b (t - r) ha (ut_hat r)) := by
          change _ = ∫ p : ℝ, (semigroupOp a b (t - r) ha (ut_hat r)) p * (χ p : ℂ)
          refine integral_congr_ae ?_
          filter_upwards [coeFn_semigroupOp a b (t - r) ha (ut_hat r)] with p hp
          rw [hp, max_eq_right (sub_nonneg.mpr hr.2)]
          ring
        rw [heq_r]
        exact (L_χ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_semigroupOp_le ha (sub_nonneg.mpr hr.2) (by linarith [hr.1]) b (ut_hat r)))
          (norm_nonneg _))
    rw [← intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    refine .of_forall fun r hr ↦ ?_
    have hsub : Set.Ioc r t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left hr.1.le
    have heq_s : (fun s : ℝ ↦ K_sr (s, r)) =
        (Set.Ioc r t).indicator (fun s ↦ freqSymCLM a b t hχ_s hχ_c s (ut_hat r)) := by
      ext s
      by_cases hs : s ∈ Set.Ioc r t
      · have hq : (s, r) ∈ T_tri := ⟨hr.1, hs.1, hs.2⟩
        simp [K_sr, hs, hq]
      · have hq : (s, r) ∉ T_tri := fun h ↦ hs ⟨h.2.1, h.2.2⟩
        simp [K_sr, hs, hq]
    dsimp only [μ_t]
    rw [heq_s, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub,
      ← intervalIntegral.integral_of_le hr.2]
    have hreord : (∫ s in r..t, freqSymCLM a b t hχ_s hχ_c s (ut_hat r)) =
        ∫ s in r..t, ∫ p : ℝ,
          (-symbol a b p * (ut_hat r) p) *
            ((χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)) := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
      dsimp only [freqSymCLM, freqPairingCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      ring
    rw [hreord]
    exact rect_fubini_semigroup_ftc ha hr.1.le hr.2 hχ_s hχ_c hR_pos hM_pos hR hM (ut_hat r)
  rw [hL_fub, hR_fub]
  ring

/-- **Duhamel uniqueness in Fourier space**: any Bochner-primitive curve
$U_{\mathrm{cont}}(t) = \widehat{u_0} + \int_0^t \widehat{u_t}(s)\,ds$ solving the frequency-space
linear evolution equation
$\widehat{u_t}(s) = (-p^6 + ibp + a) U_{\mathrm{cont}}(s) + F_{\mathrm{hat}}(s)$
for almost every $s \in (0, T]$ coincides at every $t \in [0, T]$ with the Duhamel formula. -/
theorem duhamel_uniqueness_fourier {a b T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (u₀ : SpaceH6) (U_cont ut_hat F_hat : ℝ → Lp ℂ 2 (volume : Measure ℝ))
    (hut_int : IntervalIntegrable ut_hat volume 0 T)
    (hF_int : IntervalIntegrable F_hat volume 0 T)
    (hU_eq : ∀ t ∈ Set.Icc 0 T, U_cont t = u0Hat u₀ + ∫ s in (0 : ℝ)..t, ut_hat s)
    (hU_ode : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      (⇑(ut_hat s) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ symbol a b p * U_cont s p + F_hat s p) :
    ∀ t ∈ Set.Icc 0 T,
      U_cont t =
        semigroupOp a b t ha (u0Hat u₀) +
          ∫ s in (0 : ℝ)..t, semigroupOp a b (t - s) ha (F_hat s) := by
  intro t ht
  rw [← sub_eq_zero]
  refine eq_zero_of_integral_complex_test_eq_zero fun χ hχ_s hχ_c ↦ ?_
  obtain ⟨R, M, hR_pos, hM_pos, hR, hM⟩ := exists_support_box_and_bound hχ_s hχ_c
  let C_sym : ℝ := (R ^ 6 + |b| * R + a) * M * Real.exp (a * t)
  let ψ_ker : ℝ → ℝ → ℂ := fun s p ↦
    (χ p : ℂ) * Complex.exp ((t - s : ℝ) • symbol a b p)
  let L_χ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
    freqPairingCLM (fun p : ℝ ↦ (χ p : ℂ)) (by simpa [ψ_ker] using memLp_freqKer a b t t hχ_s hχ_c)
  have hsub_0t : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc_right ht.2
  have hut_0t : IntervalIntegrable ut_hat volume 0 t := hut_int.mono_set hsub_0t
  have hF_0t : IntervalIntegrable F_hat volume 0 t := hF_int.mono_set hsub_0t
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have hfin_t : IsFiniteMeasure μ_t := ⟨by simp [μ_t]⟩
  have hRHS_pair :
      L_χ (semigroupOp a b t ha (u0Hat u₀) +
        ∫ s in (0 : ℝ)..t, semigroupOp a b (t - s) ha (F_hat s)) =
      (∫ p : ℝ, (u0Hat u₀) p * ψ_ker 0 p) +
        ∫ s in (0 : ℝ)..t, ∫ p : ℝ, (F_hat s) p * ψ_ker s p := by
    rw [map_add]
    congr 1
    · change ∫ p : ℝ, (semigroupOp a b t ha (u0Hat u₀)) p * (χ p : ℂ) = _
      refine integral_congr_ae ?_
      filter_upwards [coeFn_semigroupOp a b t ha (u0Hat u₀)] with p hp
      rw [hp, max_eq_right ht.1]; dsimp only [ψ_ker]; rw [sub_zero]; ring
    · have hint_F : IntervalIntegrable (fun s : ℝ ↦ semigroupOp a b (t - s) ha (F_hat s))
          volume 0 t := by
        have hasm : AEStronglyMeasurable
            (fun s : ℝ ↦ semigroupOp a b (t - s) ha (F_hat s)) μ_t :=
          (continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable
            ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hF_0t).1)
        have hdom : IntervalIntegrable (fun s : ℝ ↦ Real.exp (a * t) * ‖F_hat s‖) volume 0 t :=
          hF_0t.norm.const_mul _
        refine hdom.mono_fun' (by rwa [Set.uIoc_of_le ht.1]) ?_
        rw [Set.uIoc_of_le ht.1]
        exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          norm_semigroupOp_le ha (sub_nonneg.mpr hs.2) (by linarith [hs.1]) b (F_hat s)
      rw [← L_χ.intervalIntegral_comp_comm hint_F]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht.1]
      refine Eventually.of_forall fun s hs ↦ ?_
      change ∫ p : ℝ, (semigroupOp a b (t - s) ha (F_hat s)) p * (χ p : ℂ) = _
      refine integral_congr_ae ?_
      filter_upwards [coeFn_semigroupOp a b (t - s) ha (F_hat s)] with p hp
      rw [hp, max_eq_right (sub_nonneg.mpr hs.2)]; dsimp only [ψ_ker]; ring
  have hUt_pair : L_χ (U_cont t) =
      (∫ p : ℝ, (u0Hat u₀) p * (χ p : ℂ)) +
        ∫ s in (0 : ℝ)..t, ∫ p : ℝ, (ut_hat s) p * (χ p : ℂ) := by
    rw [hU_eq t ⟨ht.1, ht.2⟩, map_add, ← L_χ.intervalIntegral_comp_comm hut_0t]
    rfl
  change L_χ (U_cont t - (semigroupOp a b t ha (u0Hat u₀) +
    ∫ s in (0 : ℝ)..t, semigroupOp a b (t - s) ha (F_hat s))) = 0
  have hcomm := freq_iterated_integral_comm (b := b) ha ht.1 hχ_s hχ_c ut_hat hut_0t
  rw [map_sub, sub_eq_zero, hUt_pair, hRHS_pair, hcomm]
  have hint_L_u0 : IntervalIntegrable (fun s : ℝ ↦ freqSymCLM a b t hχ_s hχ_c s (u0Hat u₀))
      volume 0 t :=
    ((ContinuousLinearMap.apply ℂ ℂ (u0Hat u₀)).continuous.comp
      (continuous_freqSymCLM ha hχ_s hχ_c)).intervalIntegrable 0 t
  have hint_L_int :
      IntervalIntegrable (fun s : ℝ ↦ freqSymCLM a b t hχ_s hχ_c s (∫ r in (0 : ℝ)..s, ut_hat r))
        volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hsm : AEStronglyMeasurable
        (fun s : ℝ ↦ freqSymCLM a b t hχ_s hχ_c s (∫ r in (0 : ℝ)..s, ut_hat r)) μ_t := by
      have hbilin : Continuous (fun p : (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ) ×
          Lp ℂ 2 (volume : Measure ℝ) ↦ p.1 p.2) :=
        (ContinuousLinearMap.id ℂ
          (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ)).isBoundedBilinearMap.continuous
      have hprim : ContinuousOn (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, ut_hat r) (Set.Ioc 0 t) :=
        ((intervalIntegral.continuousOn_primitive
          (hut_0t.1.congr_set_ae Ioc_ae_eq_Icc.symm)).mono Set.Ioc_subset_Icc_self).congr
          fun s hs ↦ intervalIntegral.integral_of_le hs.1.le
      have hcont_on : ContinuousOn
          (fun s : ℝ ↦ freqSymCLM a b t hχ_s hχ_c s (∫ r in (0 : ℝ)..s, ut_hat r))
          (Set.Ioc 0 t) :=
        hbilin.comp_continuousOn
          ((continuous_freqSymCLM ha hχ_s hχ_c).continuousOn.prodMk hprim)
      exact hcont_on.aestronglyMeasurable measurableSet_Ioc
    have hdom : Integrable (fun _ : ℝ ↦
        (C_sym * Real.sqrt (2 * R)) * ∫ r in (0 : ℝ)..t, ‖ut_hat r‖) μ_t :=
      integrable_const _
    refine hdom.mono' hsm ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    refine (norm_freqSymCLM_le ha hs.1.le hs.2 hR_pos hM_pos hχ_s hχ_c hR hM _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ r in (0 : ℝ)..s, ut_hat r‖
        ≤ ∫ r in (0 : ℝ)..s, ‖ut_hat r‖ := intervalIntegral.norm_integral_le_integral_norm hs.1.le
      _ ≤ ∫ r in (0 : ℝ)..t, ‖ut_hat r‖ := by
          rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le ht.1]
          exact setIntegral_mono_set hut_0t.norm.1 (.of_forall fun _ ↦ norm_nonneg _)
            (ae_of_all _ fun _ h ↦ Set.Ioc_subset_Ioc_right hs.2 h)
  have hint_L_U : IntervalIntegrable (fun s : ℝ ↦ freqSymCLM a b t hχ_s hχ_c s (U_cont s))
      volume 0 t := by
    refine (hint_L_int.add hint_L_u0).congr ?_
    rw [Set.uIoc_of_le ht.1]
    intro s hs
    dsimp only
    rw [← map_add, add_comm, ← hU_eq s ⟨hs.1.le, hs.2.trans ht.2⟩]
  have hL_split :
      (∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (∫ r in (0 : ℝ)..s, ut_hat r)) =
      (∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (U_cont s)) -
        ∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (u0Hat u₀) := by
    rw [← intervalIntegral.integral_sub hint_L_U hint_L_u0]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.1]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [← map_sub, hU_eq s ⟨hs.1.le, hs.2.trans ht.2⟩, add_sub_cancel_left]
  have hL_u0_eq : (∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (u0Hat u₀)) =
      (∫ p : ℝ, (u0Hat u₀) p * (χ p : ℂ)) - ∫ p : ℝ, (u0Hat u₀) p * ψ_ker 0 p := by
    have hreord : (∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (u0Hat u₀)) =
        ∫ s in (0 : ℝ)..t, ∫ p : ℝ, (-symbol a b p * (u0Hat u₀) p) * ψ_ker s p := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
      dsimp only [freqSymCLM, freqPairingCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, ψ_ker]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      ring
    rw [hreord, rect_fubini_semigroup_ftc ha le_rfl ht.1 hχ_s hχ_c hR_pos hM_pos hR hM (u0Hat u₀)]
  rw [hL_split, hL_u0_eq]
  have hint_ut_ker : IntervalIntegrable (fun s : ℝ ↦ ∫ p : ℝ, (ut_hat s) p * ψ_ker s p)
      volume 0 t := by
    have hsm_sg : AEStronglyMeasurable
        (fun s : ℝ ↦ L_χ (semigroupOp a b (t - s) ha (ut_hat s))) μ_t :=
      L_χ.continuous.comp_aestronglyMeasurable
        ((continuous_semigroupOp_uncurry a b ha).comp_aestronglyMeasurable
          ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hut_0t).1))
    have hdom : IntervalIntegrable
        (fun s : ℝ ↦ ‖L_χ‖ * (Real.exp (a * t) * ‖ut_hat s‖)) volume 0 t :=
      (hut_0t.norm.const_mul _).const_mul _
    refine hdom.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le ht.1]
      refine hsm_sg.congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      change ∫ p : ℝ, (semigroupOp a b (t - s) ha (ut_hat s)) p * (χ p : ℂ) = _
      refine integral_congr_ae ?_
      filter_upwards [coeFn_semigroupOp a b (t - s) ha (ut_hat s)] with p hp
      rw [hp, max_eq_right (sub_nonneg.mpr hs.2)]; dsimp only [ψ_ker]; ring
    · rw [Set.uIoc_of_le ht.1]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      dsimp only
      have heq_s : (∫ p : ℝ, (ut_hat s) p * ψ_ker s p) =
          L_χ (semigroupOp a b (t - s) ha (ut_hat s)) := by
        change _ = ∫ p : ℝ, (semigroupOp a b (t - s) ha (ut_hat s)) p * (χ p : ℂ)
        refine integral_congr_ae ?_
        filter_upwards [coeFn_semigroupOp a b (t - s) ha (ut_hat s)] with p hp
        rw [hp, max_eq_right (sub_nonneg.mpr hs.2)]; dsimp only [ψ_ker]; ring
      rw [heq_s]
      exact (L_χ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_semigroupOp_le ha (sub_nonneg.mpr hs.2) (by linarith [hs.1]) b (ut_hat s))
        (norm_nonneg _))
  have hsum_F : (∫ r in (0 : ℝ)..t, ∫ p : ℝ, (ut_hat r) p * ψ_ker r p) +
      (∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (U_cont s)) =
      ∫ s in (0 : ℝ)..t, ∫ p : ℝ, (F_hat s) p * ψ_ker s p := by
    rw [← intervalIntegral.integral_add hint_ut_ker hint_L_U]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
    have hode_t : ∀ᵐ s ∂μ_t, (⇑(ut_hat s) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ symbol a b p * U_cont s p + F_hat s p :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hU_ode
    filter_upwards [hode_t] with s hode_s
    dsimp only [freqSymCLM, freqPairingCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk]
    have h1 : Integrable (fun p : ℝ ↦ (ut_hat s) p * ψ_ker s p) volume :=
      (Lp.memLp (ut_hat s)).integrable_mul (memLp_freqKer a b t s hχ_s hχ_c)
    have h2 : Integrable (fun p : ℝ ↦ (U_cont s) p * (-symbol a b p * ψ_ker s p)) volume :=
      (Lp.memLp (U_cont s)).integrable_mul (memLp_symFreqKer a b t s hχ_s hχ_c)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hode_s] with p hp
    rw [hp]; ring
  calc (∫ p : ℝ, (u0Hat u₀) p * (χ p : ℂ)) +
        ((∫ r in (0 : ℝ)..t, ∫ p : ℝ, (ut_hat r) p * ψ_ker r p) +
          ((∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (U_cont s)) -
            ((∫ p : ℝ, (u0Hat u₀) p * (χ p : ℂ)) - ∫ p : ℝ, (u0Hat u₀) p * ψ_ker 0 p)))
      = (∫ p : ℝ, (u0Hat u₀) p * ψ_ker 0 p) +
          ((∫ r in (0 : ℝ)..t, ∫ p : ℝ, (ut_hat r) p * ψ_ker r p) +
            ∫ s in (0 : ℝ)..t, freqSymCLM a b t hχ_s hχ_c s (U_cont s)) := by ring
    _ = (∫ p : ℝ, (u0Hat u₀) p * ψ_ker 0 p) +
          ∫ s in (0 : ℝ)..t, ∫ p : ℝ, (F_hat s) p * ψ_ker s p := by rw [hsum_F]

end Papers.arxiv_2504_10628

end
