module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import Papers.arxiv_2503_13096.WSGDErrorBounds

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Counterexample to Finite-Endpoint WSGD Accuracy Without Compact Support

Formalizes the smooth compactly supported counterexample showing that `\label{lemgrun}`
(`ex_article.tex`, lines 1168–1175) of Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical
Diffusion: Fractional Derivatives in Transport and Stochastic Systems"* (`arXiv:2503.13096v1`),
fails for finite-endpoint Riemann–Liouville derivatives without $\mathrm{supp}\, u \subseteq [a, b]$
even at interior points $x \in (a, b)$, under standard Lean axioms.

## Source correspondence

* `\label{lemgrun}` (`ex_article.tex`, lines 1168–1175):
  `exists_counterexample_lemgrun_without_support`.

## Formalization notes

* In `\label{lemgrun}` (`ex_article.tex`, lines 1168–1175, `arXiv:2503.13096v1`), stating the
  uniform $\mathcal{O}(h^2)$ WSGD bound for finite-endpoint Riemann–Liouville operators without
  $\mathrm{supp}\, u \subseteq [a, b]$ fails even on $(a, b)$
  (`exists_counterexample_lemgrun_without_support`); see `WSGDErrorBounds.lean` for the whole-line
  Weyl result and the compact-support interval repair.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory NumericalAnalysis Set
open scoped ContDiff FourierTransform SchwartzMap Topology

private lemma norm_I_mul_ofReal_cpow {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    ‖(Complex.I * (θ : ℂ)) ^ (α : ℂ)‖ = |θ| ^ α := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα.ne'), Real.zero_rpow hα.ne']
  · have hz : Complex.I * (θ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
    rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp,
      Real.rpow_def_of_pos (abs_pos.mpr hθ)]
    simp [Complex.log_re]

private lemma intervalIntegral_sub_rpow_iteratedDeriv {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    {A B z : ℝ} (hAB : A ≤ B) (hz : B < z) (hA : ∀ k : ℕ, iteratedDeriv k v A = 0)
    (hB : ∀ k : ℕ, iteratedDeriv k v B = 0) :
    ∀ (n : ℕ) (β : ℝ),
      (∫ s in A..B, (z - s) ^ β * iteratedDeriv n v s) =
        (∏ k ∈ Finset.range n, (β - (k : ℝ))) * ∫ s in A..B, (z - s) ^ (β - (n : ℝ)) * v s
  | 0, β => by simp
  | n + 1, β => by
    have hpos : ∀ s ∈ uIcc A B, 0 < z - s := fun s hs ↦ by
      rw [uIcc_of_le hAB] at hs; linarith [hs.2]
    let g : ℝ → ℝ := fun s ↦ (z - s) ^ β
    let g' : ℝ → ℝ := fun s ↦ -β * (z - s) ^ (β - 1)
    have hg : ∀ s ∈ uIcc A B, HasDerivAt g (g' s) s := fun s hs ↦
      (((hasDerivAt_id s).const_sub z).rpow_const (p := β)
        (Or.inl (hpos s hs).ne')).congr_deriv (by dsimp [g']; ring)
    have hw_diff : Differentiable ℝ (iteratedDeriv n v) :=
      (hv.of_le (by exact_mod_cast le_top :
        ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedDeriv n (by norm_cast; omega)
    have hw : ∀ s ∈ uIcc A B, HasDerivAt (iteratedDeriv n v) (iteratedDeriv (n + 1) v s) s :=
      fun s _ ↦ by rw [iteratedDeriv_succ]; exact (hw_diff s).hasDerivAt
    have hg'_int : IntervalIntegrable g' volume A B :=
      ContinuousOn.intervalIntegrable fun s hs ↦ ContinuousAt.continuousWithinAt
        (continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (hpos s hs).ne')))
    have hw'_int : IntervalIntegrable (iteratedDeriv (n + 1) v) volume A B :=
      (hv.continuous_iteratedDeriv (n + 1)
        (by exact_mod_cast le_top)).continuousOn.intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hw hg'_int hw'_int
    dsimp only [g, g'] at hibp
    have hneg : (∫ s in A..B, -β * (z - s) ^ (β - 1) * iteratedDeriv n v s) =
        -β * ∫ s in A..B, (z - s) ^ (β - 1) * iteratedDeriv n v s := by
      simp_rw [mul_assoc (-β), intervalIntegral.integral_const_mul]
    rw [hibp, hA n, hB n, mul_zero, mul_zero, sub_self, zero_sub, hneg, neg_mul, neg_neg,
      intervalIntegral_sub_rpow_iteratedDeriv hv hAB hz hA hB n (β - 1), ← mul_assoc,
      Finset.prod_range_succ', mul_comm β]
    congr 1
    · rw [Nat.cast_zero, sub_zero]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_; push_cast; ring
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 2; push_cast; ring

private lemma iteratedDeriv_ofReal_eq (k : ℕ) (v : ℝ → ℝ) (s : ℝ) :
    iteratedDeriv k (fun y ↦ (v y : ℂ)) s = ((iteratedDeriv k v s : ℝ) : ℂ) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun y ↦ (v y : ℂ)) = fun y ↦ ((iteratedDeriv k v y : ℝ) : ℂ) from
        funext ih]
    simpa only [fderiv_apply_one_eq_deriv] using
      TauCeti.fderiv_ofReal_comp_apply (iteratedDeriv k v) s 1

private lemma schwartz_weyl_half_int_props {v : ℝ → ℝ} {η : 𝓢(ℝ, ℂ)}
    (hη : (η : ℝ → ℂ) = fun y ↦ (v y : ℂ)) (hv : ContDiff ℝ ∞ v) {A B : ℝ} (hAB : A + 1 ≤ B)
    (hsupp : ∀ y ∉ Ioo (A + 1 / 4) (B - 1 / 4), v y = 0) {m : ℕ} (hm : 2 ≤ m) :
    (∀ z ≤ A, weylComplexDifferintegral (((m : ℝ) - 1 / 2 : ℝ) : ℂ) η z = 0) ∧
      (∀ z > B, weylComplexDifferintegral (((m : ℝ) - 1 / 2 : ℝ) : ℂ) η z =
        (((Real.Gamma (1 / 2))⁻¹ * (∏ k ∈ Finset.range m, (-1 / 2 - (k : ℝ))) *
          ∫ s in A..B, (z - s) ^ (-1 / 2 - (m : ℝ)) * v s : ℝ) : ℂ)) ∧
      Integrable (weylComplexDifferintegral (((m : ℝ) - 1 / 2 : ℝ) : ℂ) η) volume ∧
      Integrable (angularFourier (weylComplexDifferintegral (((m : ℝ) - 1 / 2 : ℝ) : ℂ) η))
        volume := by
  set ν : ℂ := (((m : ℝ) - 1 / 2 : ℝ) : ℂ)
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hν_re : 0 ≤ ν.re := by simp [ν]; linarith
  have hfloor : ⌊ν.re⌋₊ + 1 = m := by
    have hf : ⌊(m : ℝ) - 1 / 2⌋₊ = m - 1 := (Nat.floor_eq_iff (by linarith)).mpr
      ⟨by rw [Nat.cast_sub (by omega)]; push_cast; linarith,
       by rw [Nat.cast_sub (by omega)]; push_cast; linarith⟩
    simp only [ν, Complex.ofReal_re, hf]; omega
  have hν_sub : ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by
    rw [hfloor]; dsimp [ν]; push_cast; ring
  have hzero_lt : ∀ k : ℕ, ∀ s < A + 1 / 4, iteratedDeriv k v s = 0 := fun k s hs ↦ by
    have hev : v =ᶠ[𝓝 s] 0 := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      exact hsupp y fun h ↦ (lt_irrefl _ (hy.trans h.1)).elim
    simpa using hev.iteratedDeriv_eq k
  have hzero_gt : ∀ k : ℕ, ∀ s > B - 1 / 4, iteratedDeriv k v s = 0 := fun k s hs ↦ by
    have hev : v =ᶠ[𝓝 s] 0 := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact hsupp y fun h ↦ (lt_irrefl _ (h.2.trans hy)).elim
    simpa using hev.iteratedDeriv_eq k
  have hzero_out : ∀ k : ℕ, ∀ s ∉ Ioo (A + 1 / 4) (B - 1 / 4), iteratedDeriv k v s = 0 := by
    intro k s hs
    have hcont : Continuous (iteratedDeriv k v) :=
      hv.continuous_iteratedDeriv k (by exact_mod_cast le_top)
    rcases not_and_or.mp hs with hle | hge
    · have hle' : s ≤ A + 1 / 4 := not_lt.mp hle
      rcases hle'.lt_or_eq with hlt | rfl
      · exact hzero_lt k s hlt
      · have hlim : Tendsto (iteratedDeriv k v) (𝓝[<] (A + 1 / 4)) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy using (hzero_lt k y hy).symm)
        exact tendsto_nhds_unique hcont.continuousWithinAt.tendsto hlim
    · have hge' : B - 1 / 4 ≤ s := not_lt.mp hge
      rcases hge'.lt_or_eq with hgt | rfl
      · exact hzero_gt k s hgt
      · have hlim : Tendsto (iteratedDeriv k v) (𝓝[>] (B - 1 / 4)) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with y hy using (hzero_gt k y hy).symm)
        exact tendsto_nhds_unique hcont.continuousWithinAt.tendsto hlim
  have h_le_A : ∀ z ≤ A, weylComplexDifferintegral ν η z = 0 := fun z hz ↦ by
    rw [weylComplexDifferintegral_eq_caputo_schwartz, weylComplexCaputoDeriv_def, hν_sub, hfloor,
      weylComplexIntegral_eq_integral_Iio, hη]
    have h0 : EqOn (fun s : ℝ ↦ ((z - s : ℝ) : ℂ) ^ (-((-1 / 2 : ℝ) : ℂ) - 1) *
        iteratedDeriv m (fun y ↦ (v y : ℂ)) s) (fun _ ↦ (0 : ℂ)) (Iio z) := fun s hs ↦ by
      dsimp only
      rw [iteratedDeriv_ofReal_eq, hzero_out m s (fun h ↦ by linarith [mem_Iio.mp hs, h.1])]
      simp
    rw [setIntegral_congr_fun measurableSet_Iio h0, integral_zero, mul_zero]
  have h_gt_B : ∀ z > B, weylComplexDifferintegral ν η z =
      (((Real.Gamma (1 / 2))⁻¹ * (∏ k ∈ Finset.range m, (-1 / 2 - (k : ℝ))) *
        ∫ s in A..B, (z - s) ^ (-1 / 2 - (m : ℝ)) * v s : ℝ) : ℂ) := fun z hz ↦ by
    rw [weylComplexDifferintegral_eq_caputo_schwartz, weylComplexCaputoDeriv_def, hν_sub, hfloor,
      weylComplexIntegral_eq_integral_Iio, hη,
      show -((-1 / 2 : ℝ) : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show -((-1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, ← integral_indicator measurableSet_Iio]
    have hind : (Iio z).indicator (fun s : ℝ ↦ ((z - s : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) *
          iteratedDeriv m (fun y ↦ (v y : ℂ)) s) =
        (Ioc A B).indicator (fun s : ℝ ↦
          ((((z - s) ^ (-1 / 2 : ℝ) * iteratedDeriv m v s : ℝ) : ℂ))) := by
      ext s
      by_cases hs_in : s ∈ Ioo (A + 1 / 4) (B - 1 / 4)
      · have hs_z : s ∈ Iio z := mem_Iio.mpr (by linarith [hs_in.2])
        have hs_AB : s ∈ Ioc A B := ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
        rw [indicator_of_mem hs_z, indicator_of_mem hs_AB, iteratedDeriv_ofReal_eq,
          ← Complex.ofReal_cpow (by linarith [hs_in.2]), Complex.ofReal_mul]
      · simp [indicator_apply, iteratedDeriv_ofReal_eq, hzero_out m s hs_in]
    rw [hind, integral_indicator measurableSet_Ioc, integral_complex_ofReal,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral_sub_rpow_iteratedDeriv hv (by linarith) hz
        (fun k ↦ hzero_out k A (by simp)) (fun k ↦ hzero_out k B (by simp))]
    push_cast; ring
  have hcont_w : Continuous (weylComplexDifferintegral ν η) := by
    have heq : weylComplexDifferintegral ν η =
        iteratedDeriv m (weylComplexIntegral ((-1 / 2 : ℝ) : ℂ) η) :=
      funext fun y ↦ by rw [weylComplexDifferintegral_of_re_nonneg hν_re, hν_sub, hfloor]
    rw [heq]
    exact (contDiff_weylComplexIntegral_schwartz (by simp; norm_num) η).continuous_iteratedDeriv m
      (by exact_mod_cast le_top)
  have hint_w : Integrable (weylComplexDifferintegral ν η) volume := by
    have h1 : IntegrableOn (weylComplexDifferintegral ν η) (Iic A) volume :=
      (integrableOn_zero (s := Iic A)).congr_fun (fun z hz ↦ (h_le_A z hz).symm) measurableSet_Iic
    have h2 : IntegrableOn (weylComplexDifferintegral ν η) (Ioc A (B + 1)) volume :=
      hcont_w.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h3 : IntegrableOn (weylComplexDifferintegral ν η) (Ioi (B + 1)) volume := by
      obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc A B) hv.continuous.continuousOn
      let C_tail : ℝ := |(Real.Gamma (1 / 2))⁻¹ * (∏ k ∈ Finset.range m, (-1 / 2 - (k : ℝ)))| *
        (max Mv 0 * (B - A))
      have hrpow_int : IntegrableOn (fun z : ℝ ↦ (z - B) ^ (-1 / 2 - (m : ℝ))) (Ioi (B + 1))
          volume := by
        have hi := ((integrableOn_Ioi_rpow_of_lt (a := -1 / 2 - (m : ℝ)) (c := 1)
          (by linarith) zero_lt_one).integrable_indicator measurableSet_Ioi).comp_sub_right B
        refine (integrable_indicator_iff measurableSet_Ioi).mp (hi.congr (ae_of_all _ fun z ↦ ?_))
        simp only [indicator_apply, mem_Ioi]
        split_ifs <;> first | rfl | linarith
      refine (hrpow_int.const_mul C_tail).mono' hcont_w.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [mem_Ioi] at hz
      rw [h_gt_B z (by linarith), Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B)
        (C := (z - B) ^ (-1 / 2 - (m : ℝ)) * max Mv 0)
        (f := fun s ↦ (z - s) ^ (-1 / 2 - (m : ℝ)) * v s) fun s hs ↦ by
          rw [uIoc_of_le (by linarith)] at hs
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _)]
          exact mul_le_mul
            (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by linarith))
            ((hMv s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _)) (abs_nonneg _)
            (Real.rpow_nonneg (by linarith) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ B - A)] at hint_bd
      calc |(Real.Gamma (1 / 2))⁻¹ * ∏ k ∈ Finset.range m, (-1 / 2 - (k : ℝ))| *
              |∫ s in A..B, (z - s) ^ (-1 / 2 - (m : ℝ)) * v s|
          ≤ |(Real.Gamma (1 / 2))⁻¹ * ∏ k ∈ Finset.range m, (-1 / 2 - (k : ℝ))| *
              ((z - B) ^ (-1 / 2 - (m : ℝ)) * max Mv 0 * (B - A)) :=
            mul_le_mul_of_nonneg_left hint_bd (abs_nonneg _)
        _ = C_tail * (z - B) ^ (-1 / 2 - (m : ℝ)) := by dsimp [C_tail]; ring
    have hunion : Iic A ∪ (Ioc A (B + 1) ∪ Ioi (B + 1)) = univ := by
      rw [Ioc_union_Ioi_eq_Ioi (by linarith), Iic_union_Ioi]
    rw [← integrableOn_univ, ← hunion]
    exact h1.union (h2.union h3)
  have hint_F : Integrable (angularFourier (weylComplexDifferintegral ν η)) volume := by
    let g : 𝓢(ℝ, ℂ) := 𝓕 η
    have hg_eq : ∀ k : ℝ, angularFourier (η : ℝ → ℂ) k = g (k / (2 * Real.pi)) := fun k ↦ by
      dsimp only [g]
      rw [angularFourier_eq_fourier, SchwartzMap.fourier_coe]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
    have hg0 : Integrable (fun k : ℝ ↦ ‖g (k / (2 * Real.pi))‖) volume := by
      simpa [div_eq_inv_mul] using
        (g.integrable (μ := volume)).norm.comp_mul_left' (inv_ne_zero hpi_ne)
    have hgm :
        Integrable (fun k : ℝ ↦ ‖k / (2 * Real.pi)‖ ^ m * ‖g (k / (2 * Real.pi))‖) volume := by
      simpa [div_eq_inv_mul] using
        (g.integrable_pow_mul (μ := volume) m).comp_mul_left' (inv_ne_zero hpi_ne)
    refine (hg0.add (hgm.const_mul ((2 * Real.pi) ^ m))).mono'
      (continuous_angularFourier hint_w).aestronglyMeasurable (ae_of_all _ fun k ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [angularFourier_weyl_multiplier_schwartz_of_re_nonneg hν_re hint_w k, norm_mul,
      norm_I_mul_ofReal_cpow (by linarith), hg_eq k]
    rcases le_or_gt |k| 1 with hk1 | hk1
    · have hp1 : |k| ^ ((m : ℝ) - 1 / 2) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg k) hk1 (by linarith)
      nlinarith [norm_nonneg (g (k / (2 * Real.pi))),
        show 0 ≤ (2 * Real.pi) ^ m * (‖k / (2 * Real.pi)‖ ^ m * ‖g (k / (2 * Real.pi))‖) by
          positivity]
    · have hp2 : |k| ^ ((m : ℝ) - 1 / 2) ≤ (2 * Real.pi) ^ m * ‖k / (2 * Real.pi)‖ ^ m := by
        calc |k| ^ ((m : ℝ) - 1 / 2) ≤ |k| ^ (m : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith)
          _ = |k| ^ m := Real.rpow_natCast |k| m
          _ = (2 * Real.pi) ^ m * ‖k / (2 * Real.pi)‖ ^ m := by
              rw [Real.norm_eq_abs, abs_div, abs_of_pos hpi_pos, div_pow,
                mul_div_cancel₀ _ (pow_ne_zero m hpi_pos.ne')]
      nlinarith [norm_nonneg (g (k / (2 * Real.pi)))]
  exact ⟨h_le_A, h_gt_B, hint_w, hint_F⟩

/-- **Smooth compactly supported counterexample without $\mathrm{supp}\, u \subseteq [a, b]$**:
there exists $u \in C_c^\infty(\mathbb{R})$ with $u \in L^1$, $\mathcal{F}[u] \in L^1$,
${}_{\mathrm{LRL}} D_{0, \cdot}^{7/2} u \in L^1$,
$\mathcal{F}[{}_{\mathrm{LRL}} D_{0, \cdot}^{7/2} u] \in L^1$,
${}_{\mathrm{RRL}} D_{\cdot, 1}^{7/2} u \in L^1$, and
$\mathcal{F}[{}_{\mathrm{RRL}} D_{\cdot, 1}^{7/2} u] \in L^1$, yet at $x = 1 / 2 \in (0, 1)$,
${}_{\mathrm{L}} D_{h, 1, 0}^{3/2} u(1 / 2) - {}_{\mathrm{LRL}} D_{0, 1/2}^{3/2} u(1 / 2)$ is not
$\mathcal{O}(h^2)$ as $h \to 0^+$. -/
theorem exists_counterexample_lemgrun_without_support :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ Integrable u volume ∧
      Integrable (angularFourier (fun y ↦ (u y : ℂ))) volume ∧
      Integrable (riemannLiouvilleDerivOrder 4 (7 / 2) 0 u : ℝ → ℝ) volume ∧
      Integrable (angularFourier (fun y ↦
        ((riemannLiouvilleDerivOrder 4 (7 / 2) 0 u y : ℝ) : ℂ))) volume ∧
      Integrable (riemannLiouvilleDerivRightOrder 4 (7 / 2) 1 u : ℝ → ℝ) volume ∧
      Integrable (angularFourier (fun y ↦
        ((riemannLiouvilleDerivRightOrder 4 (7 / 2) 1 u y : ℝ) : ℂ))) volume ∧
      ¬ ∃ M ≥ 0, ∀ ⦃h : ℝ⦄, 0 < h →
        |leftWSGDOp (3 / 2) h 1 0 u (1 / 2) -
          riemannLiouvilleDerivOrder 2 (3 / 2) 0 u (1 / 2)| ≤ M * h ^ 2 := by
  let b : ContDiffBump (-2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let u : ℝ → ℝ := b
  let uc : ℝ → ℂ := fun y ↦ (u y : ℂ)
  have hu_cd : ContDiff ℝ ∞ u := b.contDiff
  have hu_cs : HasCompactSupport u := b.hasCompactSupport
  have hu_int : Integrable u volume := hu_cd.continuous.integrable_of_hasCompactSupport hu_cs
  have hu_zero : ∀ y ∉ Ioo (-5 / 2 : ℝ) (-3 / 2), u y = 0 := fun y hy ↦
    b.zero_of_le_dist (by
      rw [Real.dist_eq]
      rcases not_and_or.mp hy with h1 | h2
      · rw [abs_of_nonpos (by linarith [not_lt.mp h1])]
        change (1 / 2 : ℝ) ≤ _; linarith [not_lt.mp h1]
      · rw [abs_of_nonneg (by linarith [not_lt.mp h2])]
        change (1 / 2 : ℝ) ≤ _; linarith [not_lt.mp h2])
  let φ : 𝓢(ℝ, ℂ) := (hu_cs.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hu_cd)
  have hφ_coe : (φ : ℝ → ℂ) = uc := rfl
  have hF_u : Integrable (angularFourier uc) volume := by
    let g : 𝓢(ℝ, ℂ) := 𝓕 φ
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hg_int : Integrable (fun k : ℝ ↦ g (k / (2 * Real.pi))) volume := by
      simpa [div_eq_inv_mul] using
        (g.integrable (μ := volume)).comp_mul_left' (inv_ne_zero hpi_ne)
    exact hg_int.congr (ae_of_all _ fun k ↦ by
      dsimp only [g]
      rw [← hφ_coe, angularFourier_eq_fourier, SchwartzMap.fourier_coe])
  have hLRL_zero : ∀ (n : ℕ) (γ : ℝ), (riemannLiouvilleDerivOrder n γ 0 u : ℝ → ℝ) = 0 :=
    fun n γ ↦ funext fun x ↦ by
      have hint0 : riemannLiouvilleIntegral ((n : ℝ) - γ) 0 u = 0 := funext fun y ↦ by
        rw [riemannLiouvilleIntegral_def,
          setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
            rw [hu_zero t (fun h ↦ by linarith [ht.1, h.2]), smul_zero]),
          integral_zero]
        rfl
      rw [riemannLiouvilleDerivOrder_def, hint0]; simp
  let v : ℝ → ℝ := fun y ↦ u (-y)
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ
    ((-ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)
    (AntilipschitzWith.of_le_mul_dist (K := 1) fun x y ↦ by simp) φ
  have hψ_coe : (ψ : ℝ → ℂ) = fun y ↦ (v y : ℂ) := funext fun y ↦ by simp [ψ, hφ_coe, uc, v]
  obtain ⟨hψ_le, _, hψ_int4, _⟩ := schwartz_weyl_half_int_props hψ_coe (hu_cd.comp contDiff_neg)
    (A := 1) (B := 3) (by norm_num)
    (fun y hy ↦ hu_zero (-y) (fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩)) (m := 4)
    (by decide)
  have hRRL_eq : (fun x : ℝ ↦ ((riemannLiouvilleDerivRightOrder 4 (7 / 2) 1 u x : ℝ) : ℂ)) =
      weylRightDeriv (7 / 2) uc := funext fun x ↦ by
    have hf4 : ⌊(7 / 2 : ℝ)⌋₊ + 1 = 4 := by
      have hf : ⌊(7 / 2 : ℝ)⌋₊ = 3 :=
        (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      omega
    rcases lt_or_ge x 1 with hlt | hge
    · simpa [hf4] using riemannLiouvilleDerivRightOrder_eq_weylRightDeriv_of_support
        (α := 7 / 2) (by norm_num) hlt fun y hy ↦ hu_zero y (fun h ↦ by linarith [h.2])
    · have h1 : riemannLiouvilleDerivRightOrder 4 (7 / 2) 1 u x = 0 := by
        have hev : riemannLiouvilleIntegralRight (((4 : ℕ) : ℝ) - 7 / 2) 1 u =ᶠ[𝓝 x] 0 := by
          filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < x)] with y hy
          rw [riemannLiouvilleIntegralRight_def,
            setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
              rw [hu_zero t (fun h ↦ by linarith [mem_Ioi.mp hy, ht.1, h.2]), smul_zero]),
            integral_zero]
          rfl
        rw [riemannLiouvilleDerivRightOrder_def, hev.iteratedDeriv_eq 4]; simp
      have h2 : weylRightDeriv (7 / 2) uc x = 0 := by
        rw [weylRightDeriv_def, show (fun y ↦ uc (-y)) = (ψ : ℝ → ℂ) from hψ_coe.symm,
          show ((7 / 2 : ℝ) : ℂ) = ((((4 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) by norm_num]
        exact hψ_le (-x) (by linarith)
      rw [h1, h2, Complex.ofReal_zero]
  have hR_int : Integrable (weylRightDeriv (7 / 2) uc) volume := by
    have heq : weylRightDeriv (7 / 2) uc =
        fun x ↦ weylComplexDifferintegral ((((4 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) ψ (-x) :=
      funext fun x ↦ by rw [weylRightDeriv_def, hψ_coe]; dsimp only [uc, v]; norm_num
    rw [heq]; exact hψ_int4.comp_neg
  have hFR_int : Integrable (angularFourier (weylRightDeriv (7 / 2) uc)) volume := by
    obtain ⟨_, _, _, hF4⟩ := schwartz_weyl_half_int_props hψ_coe (hu_cd.comp contDiff_neg)
      (A := 1) (B := 3) (by norm_num)
      (fun y hy ↦ hu_zero (-y) (fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩)) (m := 4)
      (by decide)
    have hFR : angularFourier (weylRightDeriv (7 / 2) uc) =
        fun k ↦ angularFourier
          (weylComplexDifferintegral ((((4 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) ψ) (-k) := by
      ext k; rw [angularFourier_def, angularFourier_def,
        ← integral_neg_eq_self (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
          weylRightDeriv (7 / 2) uc x) volume]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [weylRightDeriv_def, neg_neg, hψ_coe]
      congr 1
      · congr 1; push_cast; ring
      · dsimp only [uc, v]; norm_num
    rw [hFR]; exact hF4.comp_neg
  obtain ⟨_, hφ_gt2, hφ_int2, _⟩ := schwartz_weyl_half_int_props hφ_coe hu_cd
    (A := -3) (B := -1) (by norm_num)
    (fun y hy ↦ hu_zero y (fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩)) (m := 2) (by decide)
  obtain ⟨_, _, hφ_int4, hφ_F4⟩ := schwartz_weyl_half_int_props hφ_coe hu_cd
    (A := -3) (B := -1) (by norm_num)
    (fun y hy ↦ hu_zero y (fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩)) (m := 4) (by decide)
  refine ⟨u, hu_cd, hu_cs, hu_int, hF_u,
    by rw [hLRL_zero]; exact integrable_zero _ _ _,
    by
      rw [hLRL_zero]
      simp only [Pi.zero_apply, Complex.ofReal_zero]
      rw [show angularFourier (fun _ ↦ (0 : ℂ)) = 0 from funext angularFourier_zero]
      exact integrable_zero _ _ _,
    by
      exact (Complex.reCLM.integrable_comp (hRRL_eq ▸ hR_int)).congr
        (ae_of_all _ fun a ↦ by simp),
    by rw [hRRL_eq]; exact hFR_int, ?_⟩
  rintro ⟨M, hM, h_err⟩
  have hcd_sch : ∀ ν : ℝ, ContDiff ℝ (⌊ν⌋₊ + 1)
      (weylComplexIntegral ((ν : ℂ) - ((⌊ν⌋₊ + 1 : ℕ) : ℂ)) uc) := fun ν ↦ by
    have hlt : ((ν : ℂ) - ((⌊ν⌋₊ + 1 : ℕ) : ℂ)).re < 0 := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
      push_cast; linarith [Nat.lt_floor_add_one ν]
    rw [← hφ_coe]; exact (contDiff_weylComplexIntegral_schwartz hlt φ).of_le (by simp)
  have hw2_eq : weylLeftDeriv (3 / 2) uc =
      weylComplexDifferintegral ((((2 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) φ :=
    funext fun x ↦ by rw [weylLeftDeriv_def, hφ_coe]; norm_num
  have hw4_eq : weylLeftDeriv (3 / 2 + 2) uc =
      weylComplexDifferintegral ((((4 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) φ :=
    funext fun x ↦ by rw [weylLeftDeriv_def, hφ_coe]; norm_num
  obtain ⟨Mw, hMw, h_whole⟩ := exists_uniform_bound_leftWSGDOp_weylLeftDeriv
    (α := 3 / 2) ⟨by norm_num, by norm_num⟩ (p := 1) (q := 0) (by decide)
    hu_cd.continuous hu_int (hcd_sch (3 / 2)) (hw2_eq ▸ hφ_int2) (hcd_sch (3 / 2 + 2))
    (hw4_eq ▸ hφ_int4) (hw4_eq ▸ hφ_F4)
  let val : ℝ := (weylLeftDeriv (3 / 2) uc (1 / 2)).re
  have hval_pos : 0 < val := by
    dsimp [val]; rw [hw2_eq, hφ_gt2 (1 / 2) (by norm_num), Complex.ofReal_re]
    have hprod : (∏ k ∈ Finset.range 2, (-1 / 2 - (k : ℝ))) = 3 / 4 := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]; norm_num
    rw [hprod]
    have hG : 0 < (Real.Gamma (1 / 2))⁻¹ * (3 / 4) :=
      mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))) (by norm_num)
    refine mul_pos hG ?_
    rw [intervalIntegral.integral_of_le (by norm_num)]
    let f_int : ℝ → ℝ := fun s ↦ (1 / 2 - s) ^ (-1 / 2 - (2 : ℝ)) * u s
    have hf_cont : ContinuousOn f_int (Icc (-3) (-1)) :=
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun s hs ↦ Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]))).mul
        hu_cd.continuous.continuousOn
    have hsub_mono := setIntegral_mono_set
      ((hf_cont.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        dsimp [f_int]
        exact mul_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _) (b.nonneg' s))
      (Eventually.of_forall (show Ioc (-9 / 4 : ℝ) (-7 / 4) ⊆ Ioc (-3) (-1) from
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    have hlow : (1 / 2 : ℝ) * 3 ^ (-5 / 2 : ℝ) ≤ ∫ s in Ioc (-9 / 4 : ℝ) (-7 / 4), f_int s := by
      have hconst : ∫ _ in Ioc (-9 / 4 : ℝ) (-7 / 4), (3 : ℝ) ^ (-5 / 2 : ℝ) =
          (1 / 2 : ℝ) * 3 ^ (-5 / 2 : ℝ) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (μ := volume) (by simp))
        ((hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set
          (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)) measurableSet_Ioc fun s hs ↦ ?_
      have hu1 : u s = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by dsimp [b]; linarith [hs.1], by dsimp [b]; linarith [hs.2]⟩)
      dsimp [f_int]
      rw [hu1, mul_one, show -1 / 2 - (2 : ℝ) = -5 / 2 by norm_num]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hs.2]) (by linarith [hs.1]) (by norm_num)
    exact (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).trans_le
      (hlow.trans hsub_mono)
  let h₀ : ℝ := Real.sqrt (val / (2 * (M + Mw + 1)))
  have hh₀_pos : 0 < h₀ := Real.sqrt_pos.mpr (div_pos hval_pos (by positivity))
  have hb1 := h_err hh₀_pos
  rw [congr_fun (hLRL_zero 2 (3 / 2)) (1 / 2), Pi.zero_apply, sub_zero] at hb1
  have hb2 : |leftWSGDOp (3 / 2) h₀ 1 0 u (1 / 2) - val| ≤ Mw * h₀ ^ 2 := by
    have hre : leftWSGDOp (3 / 2) h₀ 1 0 u (1 / 2) - val =
        ((leftWSGDOp (3 / 2) h₀ 1 0 u (1 / 2) : ℂ) - weylLeftDeriv (3 / 2) uc (1 / 2)).re := by
      simp [val]
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans (h_whole hh₀_pos (1 / 2))
  have hsq : h₀ ^ 2 = val / (2 * (M + Mw + 1)) :=
    Real.sq_sqrt (div_pos hval_pos (by positivity)).le
  have h_sum_le : val ≤ (M + Mw) * h₀ ^ 2 := by
    have htri := abs_sub_le val (leftWSGDOp (3 / 2) h₀ 1 0 u (1 / 2)) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_of_pos hval_pos] at htri
    linarith [hb1, hb2]
  have h_lt : (M + Mw) * h₀ ^ 2 < val := by
    rw [hsq, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Papers.arxiv_2503_13096
