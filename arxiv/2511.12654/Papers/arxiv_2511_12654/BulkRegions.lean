module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.BulkRegionsKernel
public import Papers.arxiv_2511_12654.BulkRegionsExteriorKernel
public import Papers.arxiv_2511_12654.BulkRegionsDiagonalKernel
public import Papers.arxiv_2511_12654.ConditionedMixtureLaws
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ginibre Bulk Regions Asymptotics, Diagonal Kernel Bound, and Errata Witnesses

This module formalizes Section 4 (`Ginibre regions`, Parts 1 & 2) of Offer Kopelevitch, *The
Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`), together with the
exact diagonal kernel difference bound (`inner_kernel_diag_diff_le`) and explicit witnesses for
the two mathematical errata in Section 4:

1. `outerSubsetKernel_ground_sub_ginibreKernel_le`: exponential mode-by-mode convergence of
   `ginibreOuterSubsetKernel N R (groundSubset hm).1` to `ginibreKernel N` on `{|z|, |w| > R + ε}`
   for `0 < R < 1` and `1 - R^2 < c ≤ 1` (eliminating the external Rider 2003 citation).
2. `ginibre_regions_interior`, `ginibre_regions_interior_hole`, `ginibre_regions_exterior`:
   `O(log N / N)` bulk asymptotics inside and outside the disk `D(0, R)` and exact vanishing
   inside the hole at `c = 1`.
3. `inner_kernel_diag_diff_le`: the true `O(log N)` diagonal (`z = w`) interior kernel
   perturbation bound via `g_maximum`.
4. `off_diagonal_inner_kernel_counterexample`: `Ω(√N)` witness at `(r, -r)` (`r = √(1 - c) < R`)
   refuting the off-diagonal `O(log N)` step in `GinibreOvercrowdingRMTA2.tex`
   (lines 601–602 and 719).
5. The normalization counterexamples (`ginibre_regions_normalization_counterexample` for Part 2
   and `ginibre_regions_interior_normalization_counterexample` for Part 1) are formalized in
   `BulkRegionsCounterexample`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Measurability, Compact-Support, and Uniform Expectation Helpers -/

private lemma continuous_radial_mode (c : ℝ) (N j : ℕ) :
    Continuous (fun z : ℂ ↦
      Complex.ofReal c * z ^ j *
        Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ))) :=
  (continuous_const.mul (continuous_pow j)).mul
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_normSq)))

private lemma continuous_ginibreBasis (N j : ℕ) : Continuous (ginibreBasis N j) := by
  rw [show ginibreBasis N j = fun z : ℂ ↦
      Complex.ofReal (Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)))) *
        z ^ j * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) from
    funext (ginibreBasis_def N j)]
  exact continuous_radial_mode _ N j

private lemma measurable_uncurry_ginibreKernel (N : ℕ) :
    Measurable (Function.uncurry (ginibreKernel N)) := by
  rw [show Function.uncurry (ginibreKernel N) = fun p : ℂ × ℂ ↦
      ∑ j ∈ Finset.range N, ginibreBasis N j p.1 * starRingEnd ℂ (ginibreBasis N j p.2) from
    funext fun p ↦ ginibreKernel_def N p.1 p.2]
  exact Finset.measurable_sum _ fun j _ ↦
    ((continuous_ginibreBasis N j).comp continuous_fst).measurable.mul
      (Complex.continuous_conj.comp ((continuous_ginibreBasis N j).comp continuous_snd)).measurable

private lemma measurable_uncurry_scaledGinibreKernel (N : ℕ) (α : ℝ) :
    Measurable (Function.uncurry (scaledGinibreKernel N α)) := by
  rw [show Function.uncurry (scaledGinibreKernel N α) = fun p : ℂ × ℂ ↦
      Complex.ofReal (α ^ 2)⁻¹ * Function.uncurry (ginibreKernel N)
        (Complex.ofReal α⁻¹ * p.1, Complex.ofReal α⁻¹ * p.2) from
    funext fun p ↦ scaledGinibreKernel_def N α p.1 p.2]
  exact measurable_const.mul ((measurable_uncurry_ginibreKernel N).comp
    ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)))

private lemma measurable_uncurry_ginibreInnerSubsetKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) :
    Measurable (Function.uncurry (ginibreInnerSubsetKernel N R J)) := by
  have hc : ∀ j : ℕ, Continuous (ginibreInnerMode N j R) := fun j ↦ by
    rw [show ginibreInnerMode N j R = fun z : ℂ ↦
        Complex.ofReal (Real.sqrt ((N : ℝ) ^ (j + 1) /
          (Real.pi * TauCeti.lowerIncompleteGamma (j + 1) (N * R ^ 2)))) *
          z ^ j * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) from
      funext (ginibreInnerMode_def N j R)]
    exact continuous_radial_mode _ N j
  rw [show Function.uncurry (ginibreInnerSubsetKernel N R J) = fun p : ℂ × ℂ ↦
      if ‖p.1‖ < R ∧ ‖p.2‖ < R then ∑ k ∈ Finset.univ \ J,
        ginibreInnerMode N k.1 R p.1 * starRingEnd ℂ (ginibreInnerMode N k.1 R p.2) else 0 from
    funext fun p ↦ ginibreInnerSubsetKernel_def N R J p.1 p.2]
  exact Measurable.ite
    ((measurableSet_lt (continuous_norm.measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (continuous_norm.measurable.comp measurable_snd) measurable_const))
    (Finset.measurable_sum _ fun k _ ↦
      ((hc k.1).comp continuous_fst).measurable.mul
        (Complex.continuous_conj.comp ((hc k.1).comp continuous_snd)).measurable)
    measurable_const

private lemma measurable_uncurry_ginibreOuterSubsetKernel (N : ℕ) (R : ℝ) (J : Finset (Fin N)) :
    Measurable (Function.uncurry (ginibreOuterSubsetKernel N R J)) := by
  have hc : ∀ j : ℕ, Continuous (ginibreOuterMode N j R) := fun j ↦ by
    rw [show ginibreOuterMode N j R = fun z : ℂ ↦
        Complex.ofReal (Real.sqrt ((N : ℝ) ^ (j + 1) /
          (Real.pi * Real.upperIncompleteGamma (j + 1) (N * R ^ 2)))) *
          z ^ j * Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) from
      funext (ginibreOuterMode_def N j R)]
    exact continuous_radial_mode _ N j
  rw [show Function.uncurry (ginibreOuterSubsetKernel N R J) = fun p : ℂ × ℂ ↦
      if R < ‖p.1‖ ∧ R < ‖p.2‖ then ∑ k ∈ J,
        ginibreOuterMode N k.1 R p.1 * starRingEnd ℂ (ginibreOuterMode N k.1 R p.2) else 0 from
    funext fun p ↦ ginibreOuterSubsetKernel_def N R J p.1 p.2]
  exact Measurable.ite
    ((measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_snd)))
    (Finset.measurable_sum _ fun k _ ↦
      ((hc k.1).comp continuous_fst).measurable.mul
        (Complex.continuous_conj.comp ((hc k.1).comp continuous_snd)).measurable)
    measurable_const

private lemma norm_ginibreSubsetExp_le {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) {M_f : ℝ} (hf_bound : ∀ x, ‖f x‖ ≤ M_f) :
    ‖ginibreSubsetExp N k f‖ ≤ M_f := by
  have : IsProbabilityMeasure (ginibreMeasure N) := isProbabilityMeasure_ginibreMeasure hN
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial N k : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.choose_pos hk))
  have hcard : Fintype.card (Fin k ↪ Fin N) = N.descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  let F : (Fin N → ℂ) → ℂ := fun lam ↦ ∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)
  have hF_meas : Measurable F := Finset.measurable_sum _ fun ι _ ↦
    hf_meas.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (ι a))
  have hF_bound : ∀ lam, ‖F lam‖ ≤ (Nat.descFactorial N k : ℝ) * M_f := fun lam ↦ by
    calc ‖∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)‖
        ≤ ∑ ι : Fin k ↪ Fin N, ‖f (lam ∘ ι)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin k ↪ Fin N, M_f := Finset.sum_le_sum fun ι _ ↦ hf_bound (lam ∘ ι)
      _ = (Fintype.card (Fin k ↪ Fin N) : ℝ) * M_f := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.descFactorial N k : ℝ) * M_f := by rw [hcard]
  have hint := Integrable.of_bound (μ := ginibreMeasure N) hF_meas.aestronglyMeasurable
    ((Nat.descFactorial N k : ℝ) * M_f) (Filter.Eventually.of_forall hF_bound)
  have hint_le : ‖∫ lam, F lam ∂(ginibreMeasure N)‖ ≤
      (Nat.descFactorial N k : ℝ) * M_f := by
    calc ‖∫ lam, F lam ∂(ginibreMeasure N)‖
        ≤ ∫ lam, ‖F lam‖ ∂(ginibreMeasure N) := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _lam, ((Nat.descFactorial N k : ℝ) * M_f) ∂(ginibreMeasure N) :=
          integral_mono hint.norm (integrable_const (μ := ginibreMeasure N) _) hF_bound
      _ = (Nat.descFactorial N k : ℝ) * M_f := by
          rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  rw [ginibreSubsetExp_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hdesc_pos.le)]
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hdesc_pos.le)).trans_eq
    (by field_simp [hdesc_pos.ne'])

private lemma compactSupport_ball_radius_lt {k : ℕ} {R : ℝ} (hR : 0 < R)
    {f : (Fin k → ℂ) → ℂ} (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, ‖x a‖ < R}) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ x : Fin k → ℂ, (∃ a : Fin k, r < ‖x a‖) → f x = 0 := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hf_cs.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < R := by
      change (‖x₀‖₊ : ℝ) < R
      rw [Pi.nnNorm_def]
      have hRnn : (0 : NNReal) < ⟨R, hR.le⟩ := hR
      exact_mod_cast (Finset.sup_lt_iff hRnn).mpr fun a _ ↦
        show (‖x₀ a‖₊ : ℝ) < R from hf_supp hx₀ a
    let r : ℝ := max (R / 2) ((‖x₀‖ + R) / 2)
    refine ⟨r, lt_max_of_lt_left (half_pos hR), max_lt (by linarith) (by linarith), ?_⟩
    rintro x ⟨a, ha⟩; by_contra hfx
    have h1 := norm_le_pi_norm x a
    have h2 : ‖x‖ ≤ ‖x₀‖ := hmax (subset_tsupport f (Function.mem_support.mpr hfx))
    linarith [lt_of_lt_of_le (by linarith : ‖x₀‖ < (‖x₀‖ + R) / 2) (le_max_right (R / 2) _)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨R / 2, half_pos hR, by linarith, fun x _ ↦ ?_⟩
    by_contra hfx
    have h := subset_tsupport f (Function.mem_support.mpr hfx)
    rw [hne] at h; exact h

private lemma compactSupport_outer_bound {k : ℕ} {R ε : ℝ} (_hR : 0 < R) (_hε : 0 < ε)
    {f : (Fin k → ℂ) → ℂ} (hf_cs : HasCompactSupport f) :
    ∃ B : ℝ, R + ε < B ∧ ∀ x : Fin k → ℂ, (∃ a : Fin k, B < ‖x a‖) → f x = 0 := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x₀, _, hmax⟩ := hf_cs.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
    let B : ℝ := max (R + ε + 1) (‖x₀‖ + 1)
    refine ⟨B, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    rintro x ⟨a, ha⟩; by_contra hfx
    have h1 := norm_le_pi_norm x a
    have h2 : ‖x‖ ≤ ‖x₀‖ := hmax (subset_tsupport f (Function.mem_support.mpr hfx))
    linarith [lt_of_lt_of_le (by linarith : ‖x₀‖ < ‖x₀‖ + 1) (le_max_right (R + ε + 1) _)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨R + ε + 1, by linarith, fun x _ ↦ ?_⟩
    by_contra hfx
    have h := subset_tsupport f (Function.mem_support.mpr hfx)
    rw [hne] at h; exact h

private lemma choose_pred_div_choose_eq {M_sz k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M_sz) :
    (Nat.choose (M_sz - 1) (k - 1) : ℝ) / (Nat.choose M_sz k : ℝ) = (k : ℝ) / (M_sz : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose M_sz k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkM)
  have hM_pos : (0 : ℝ) < (M_sz : ℝ) := Nat.cast_pos.mpr (hk1.trans hkM)
  have hnat : k * Nat.choose M_sz k = M_sz * Nat.choose (M_sz - 1) (k - 1) := by
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M_sz ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq M' k').symm
  have hreal : (k : ℝ) * (Nat.choose M_sz k : ℝ) =
      (M_sz : ℝ) * (Nat.choose (M_sz - 1) (k - 1) : ℝ) := by exact_mod_cast hnat
  rw [div_eq_div_iff hchoose_pos.ne' hM_pos.ne']; linarith

private lemma ceil_add_le_nat {x : ℝ} {k N : ℕ} (h : Nat.ceil x + k ≤ N) : x ≤ (N : ℝ) :=
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (by omega))

private lemma one_le_log_of_ge3 {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h3 : Real.exp 1 ≤ (N : ℝ) := by
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3

private lemma log_div_ge_inv_of_ge3 {N : ℕ} (hN : 3 ≤ N) :
    (N : ℝ) ^ (-10 : ℤ) ≤ Real.log (N : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow : (N : ℝ) ^ (-10 : ℤ) ≤ (N : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hN_ge1 (by norm_num)
  rw [zpow_neg_one] at hpow
  exact hpow.trans ((div_le_div_of_nonneg_right (one_le_log_of_ge3 hN) hN_pos.le).trans_eq'
    (one_div _))

/-! ### 2. Main Theorem `Ginibre regions` (Parts 1 & 2) and `c = 1` Hole Specialization -/

private lemma condSumExp_zero {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) {R : ℝ} (hR : 0 < R)
    (p : ℂ → Prop) [DecidablePred p] (f : (Fin 0 → ℂ) → ℂ) :
    Complex.ofReal (ginibreProbOuterCount N R m)⁻¹ *
      ∫ lam in outerCountEvent N R m,
        (∑ ι : Fin 0 ↪ Fin N,
          (∏ a : Fin 0, if p (lam (ι a)) then (1 : ℂ) else 0) * f (lam ∘ ι))
      ∂(ginibreMeasure N) = f ![] := by
  have : IsProbabilityMeasure (ginibreMeasure N) := isProbabilityMeasure_ginibreMeasure hN
  have hpos := ginibreProbOuterCount_pos hN hm hR
  have hfun : ∀ lam : Fin N → ℂ, (∑ ι : Fin 0 ↪ Fin N,
      (∏ a : Fin 0, if p (lam (ι a)) then (1 : ℂ) else 0) * f (lam ∘ ι)) = f ![] := fun lam ↦ by
    have hsub : ∀ ι : Fin 0 ↪ Fin N,
        (∏ a : Fin 0, if p (lam (ι a)) then (1 : ℂ) else 0) * f (lam ∘ ι) = f ![] := fun ι ↦ by
      rw [Fin.prod_univ_zero, one_mul]; congr 1; exact Subsingleton.elim _ _
    simp_rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, Nat.descFactorial_zero, one_nsmul]
  simp_rw [hfun, setIntegral_const, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    ← ginibreProbOuterCount_def, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

private lemma condGinibreInnerSubsetExp_zero {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) {R : ℝ}
    (hR : 0 < R) (f : (Fin 0 → ℂ) → ℂ) :
    condGinibreInnerSubsetExp N m 0 R f = f ![] := by
  rw [condGinibreInnerSubsetExp_def, condGinibreInnerSumExp_def, Nat.descFactorial_zero,
    Nat.cast_one, inv_one, Complex.ofReal_one, one_mul]
  exact condSumExp_zero hN hm hR (fun z : ℂ ↦ ‖z‖ < R) f

private lemma condGinibreOuterSumExp_zero {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) {R : ℝ}
    (hR : 0 < R) (f : (Fin 0 → ℂ) → ℂ) :
    condGinibreOuterSumExp N m 0 R f = f ![] := by
  rw [condGinibreOuterSumExp_def]
  exact condSumExp_zero hN hm hR (fun z : ℂ ↦ R < ‖z‖) f

private lemma ginibreSubsetExp_zero {N : ℕ} (hN : 0 < N) (f : (Fin 0 → ℂ) → ℂ) :
    ginibreSubsetExp N 0 f = f ![] := by
  have : IsProbabilityMeasure (ginibreMeasure N) := isProbabilityMeasure_ginibreMeasure hN
  have hfun : ∀ lam : Fin N → ℂ, (∑ ι : Fin 0 ↪ Fin N, f (lam ∘ ι)) = f ![] := fun lam ↦ by
    have hsub : ∀ ι : Fin 0 ↪ Fin N, f (lam ∘ ι) = f ![] := fun _ ↦ by
      congr 1; exact Subsingleton.elim _ _
    simp_rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, Nat.descFactorial_zero, one_nsmul]
  rw [ginibreSubsetExp_def]
  simp_rw [hfun, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    Nat.descFactorial_zero, Nat.cast_one, inv_one, Complex.ofReal_one, one_mul]

private lemma detSubsetExpectation_sub_le_of_exp_ker {N M_pts k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ M_pts) (hN3 : 3 ≤ N) {c_den C_ker ε_ker M_f : ℝ}
    (hc_den : 0 < c_den) (hM_ge : c_den * (N : ℝ) ≤ (M_pts : ℝ))
    (hC_ker : 0 < C_ker) (hε_ker : 0 < ε_ker) (hMf : 0 ≤ M_f)
    {S : Set ℂ} (hS_meas : MeasurableSet S) (hS_fin : MeasureTheory.volume S < ⊤)
    {K₁ K₂ : ℂ → ℂ → ℂ} (hK₁ : Measurable (Function.uncurry K₁))
    (hK₂ : Measurable (Function.uncurry K₂))
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_supp : ∀ x, (∃ a, x a ∉ S) → f x = 0)
    (hf_bd : ∀ x, ‖f x‖ ≤ M_f)
    (hK₂_le : ∀ z ∈ S, ∀ w ∈ S, ‖K₂ z w‖ ≤ (N : ℝ) / Real.pi)
    (hker : ∀ z ∈ S, ∀ w ∈ S, ‖K₁ z w - K₂ z w‖ ≤ C_ker * Real.exp (-ε_ker * (N : ℝ)))
    (hker_N : C_ker * Real.pi ≤ (N : ℝ)) :
    ‖detSubsetExpectation MeasureTheory.volume K₁ M_pts f -
      detSubsetExpectation MeasureTheory.volume K₂ M_pts f‖ ≤
      ((k : ℝ) ^ (k + 1) * (MeasureTheory.volume.real S) ^ k * M_f *
        (2 / Real.pi) ^ (k - 1) * C_ker * ((c_den ^ k)⁻¹)) * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le1 : Real.exp (-ε_ker * (N : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hK_bd : ∀ z ∈ S, ∀ w ∈ S,
      ‖K₁ z w‖ ≤ (2 / Real.pi) * (N : ℝ) ∧ ‖K₂ z w‖ ≤ (2 / Real.pi) * (N : ℝ) ∧
      ‖K₁ z w - K₂ z w‖ ≤ C_ker * Real.exp (-ε_ker * (N : ℝ)) := by
    intro z hz w hw
    have h2 : ‖K₂ z w‖ ≤ (2 / Real.pi) * (N : ℝ) := by
      calc ‖K₂ z w‖ ≤ (N : ℝ) / Real.pi := hK₂_le z hz w hw
        _ ≤ (2 / Real.pi) * (N : ℝ) := by
          rw [show (2 / Real.pi) * (N : ℝ) = 2 * ((N : ℝ) / Real.pi) by ring]
          linarith [div_pos hN_pos Real.pi_pos]
    have hker_le : C_ker * Real.exp (-ε_ker * (N : ℝ)) ≤ (N : ℝ) / Real.pi := by
      calc C_ker * Real.exp (-ε_ker * (N : ℝ)) ≤ C_ker * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 hC_ker.le
        _ = (C_ker * Real.pi) / Real.pi := by field_simp [Real.pi_ne_zero]
        _ ≤ (N : ℝ) / Real.pi := by gcongr
    have h1 : ‖K₁ z w‖ ≤ (2 / Real.pi) * (N : ℝ) := by
      calc ‖K₁ z w‖ = ‖K₂ z w + (K₁ z w - K₂ z w)‖ := by ring_nf
        _ ≤ ‖K₂ z w‖ + ‖K₁ z w - K₂ z w‖ := norm_add_le _ _
        _ ≤ (N : ℝ) / Real.pi + (N : ℝ) / Real.pi :=
            add_le_add (hK₂_le z hz w hw) ((hker z hz w hw).trans hker_le)
        _ = (2 / Real.pi) * (N : ℝ) := by ring
    exact ⟨h1, h2, hker z hz w hw⟩
  have hdet := determinantal_subset_expectation_bound hk1 hkM hS_meas hS_fin hK₁ hK₂ hf_meas
    hf_supp hMf hf_bd (by positivity) (by positivity) hK_bd
  have hM_pow : (2 / Real.pi * (N : ℝ)) ^ (k - 1) / (M_pts : ℝ) ^ k ≤
      (2 / Real.pi) ^ (k - 1) * ((c_den ^ k)⁻¹ * (N : ℝ)⁻¹) := by
    rw [mul_pow, mul_div_assoc]
    have hdiv : (c_den * (N : ℝ)) ^ k ≤ (M_pts : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hM_ge k
    have hN_cancel : (N : ℝ) ^ (k - 1) / (c_den * (N : ℝ)) ^ k = (c_den ^ k)⁻¹ * (N : ℝ)⁻¹ := by
      rw [mul_pow]
      conv_lhs => rhs; arg 2; rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk1).symm, pow_succ]
      field_simp [hN_pos.ne', hc_den.ne']
    calc (2 / Real.pi) ^ (k - 1) * ((N : ℝ) ^ (k - 1) / (M_pts : ℝ) ^ k)
        ≤ (2 / Real.pi) ^ (k - 1) * ((N : ℝ) ^ (k - 1) / (c_den * (N : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hdiv)
            (by positivity)
      _ = (2 / Real.pi) ^ (k - 1) * ((c_den ^ k)⁻¹ * (N : ℝ)⁻¹) := by rw [hN_cancel]
  have hexp_log : (N : ℝ)⁻¹ * Real.exp (-ε_ker * (N : ℝ)) ≤ Real.log (N : ℝ) / (N : ℝ) := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hexp_le1.trans (one_le_log_of_ge3 hN3)) hN_pos.le
  calc ‖detSubsetExpectation MeasureTheory.volume K₁ M_pts f -
        detSubsetExpectation MeasureTheory.volume K₂ M_pts f‖
      ≤ (k : ℝ) ^ (k + 1) * (MeasureTheory.volume.real S) ^ k * M_f *
          ((2 / Real.pi * (N : ℝ)) ^ (k - 1) / (M_pts : ℝ) ^ k) *
          (C_ker * Real.exp (-ε_ker * (N : ℝ))) := hdet.trans_eq (by ring)
    _ ≤ (k : ℝ) ^ (k + 1) * (MeasureTheory.volume.real S) ^ k * M_f *
          ((2 / Real.pi) ^ (k - 1) * ((c_den ^ k)⁻¹ * (N : ℝ)⁻¹)) *
          (C_ker * Real.exp (-ε_ker * (N : ℝ))) := by gcongr
    _ = (k : ℝ) ^ (k + 1) * (MeasureTheory.volume.real S) ^ k * M_f *
          (2 / Real.pi) ^ (k - 1) * C_ker * (c_den ^ k)⁻¹ *
          ((N : ℝ)⁻¹ * Real.exp (-ε_ker * (N : ℝ))) := by ring
    _ ≤ _ := by gcongr

private lemma typical_subsetRegion_diff_le {N M_pts W_sz k : ℕ} (hN : 0 < N)
    (hk : 1 ≤ k) (hkM : k ≤ M_pts) (hM_N : M_pts ≤ N) (hW_le : W_sz ≤ M_pts)
    {R M M_f c_den : ℝ} (hR0 : 0 < R) (hc_den : 0 < c_den)
    (hM_ge : c_den * (N : ℝ) ≤ (M_pts : ℝ)) (isOuter : Bool)
    {W₁ W₂ : Finset (Fin N)} (hW₁ : W₁.card = W_sz) (hW₂ : W₂.card = W_sz)
    {L : ℕ} (hL_le : (L : ℝ) ≤ M * Real.log (N : ℝ))
    (h₁ : (W₁ \ W₂).card ≤ L) (h₂ : (W₂ \ W₁).card ≤ L)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bd : ∀ x, ‖f x‖ ≤ M_f) :
    ‖detSubsetExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W₁) M_pts f -
      detSubsetExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W₂) M_pts f‖ ≤
      (2 * M * (k : ℝ) * M_f / c_den) * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f fun _ ↦ 0)).trans (hf_bd _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_diff := norm_detSumExpectation_subsetRegionKernel_sub_le hN (hkM.trans hM_N) hR0
    isOuter hW₁ hW₂ h₁ h₂ hf_meas hf_bd
  have hchoose_pos : (0 : ℝ) < (Nat.choose M_pts k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkM)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (Nat.descFactorial M_pts k : ℝ) = (k.factorial : ℝ) * (Nat.choose M_pts k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M_pts k
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial M_pts k : ℝ) := by
    rw [hdesc]; exact mul_pos hfac_pos hchoose_pos
  have hchoose_le : (Nat.choose (W_sz - 1) (k - 1) : ℝ) ≤ (Nat.choose (M_pts - 1) (k - 1) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose (k - 1) (Nat.sub_le_sub_right hW_le 1))
  have hratio := choose_pred_div_choose_eq hk hkM
  have hdiv_le : (k : ℝ) / (M_pts : ℝ) ≤ (k : ℝ) / (c_den * (N : ℝ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity) hM_ge
  rw [detSubsetExpectation_def, detSubsetExpectation_def, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hdesc_pos.le)]
  calc (Nat.descFactorial M_pts k : ℝ)⁻¹ *
        ‖detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W₁) f -
          detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W₂) f‖
      ≤ (Nat.descFactorial M_pts k : ℝ)⁻¹ *
          (2 * (L : ℝ) * (Nat.choose (W_sz - 1) (k - 1) : ℝ) * (k.factorial : ℝ) * M_f) :=
        mul_le_mul_of_nonneg_left hsum_diff (inv_nonneg.mpr hdesc_pos.le)
    _ ≤ (Nat.descFactorial M_pts k : ℝ)⁻¹ *
          (2 * (L : ℝ) * (Nat.choose (M_pts - 1) (k - 1) : ℝ) * (k.factorial : ℝ) * M_f) := by
        gcongr
    _ = 2 * (L : ℝ) * ((Nat.choose (M_pts - 1) (k - 1) : ℝ) / (Nat.choose M_pts k : ℝ)) *
          M_f := by
        rw [hdesc]; field_simp [hfac_pos.ne', hchoose_pos.ne']
    _ = 2 * (L : ℝ) * ((k : ℝ) / (M_pts : ℝ)) * M_f := by rw [hratio]
    _ ≤ 2 * (M * Real.log (N : ℝ)) * ((k : ℝ) / (c_den * (N : ℝ))) * M_f := by
        have hlog_nn : 0 ≤ M * Real.log (N : ℝ) := (Nat.cast_nonneg L).trans hL_le
        gcongr
    _ = (2 * M * (k : ℝ) * M_f / c_den) * (Real.log (N : ℝ) / (N : ℝ)) := by ring

private lemma detSubsetExpectation_subsetRegion_norm_le {N M_pts k : ℕ} (hN : 0 < N)
    (hkM : k ≤ M_pts) (hM_N : M_pts ≤ N) {R M_f : ℝ} (hR0 : 0 < R) (isOuter : Bool)
    (W : Finset (Fin N)) (hW : W.card ≤ M_pts) {f : (Fin k → ℂ) → ℂ}
    (hf_meas : Measurable f) (hf_bd : ∀ x, ‖f x‖ ≤ M_f) :
    ‖detSubsetExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W) M_pts f‖ ≤
      M_f := by
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f fun _ ↦ 0)).trans (hf_bd _)
  have hchoose_pos : (0 : ℝ) < (Nat.choose M_pts k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkM)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (Nat.descFactorial M_pts k : ℝ) = (k.factorial : ℝ) * (Nat.choose M_pts k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M_pts k
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial M_pts k : ℝ) := by
    rw [hdesc]; exact mul_pos hfac_pos hchoose_pos
  have hchoose_le : (Nat.choose W.card k : ℝ) ≤ (Nat.choose M_pts k : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose k hW)
  have h1 := norm_detSumExpectation_subsetRegionKernel_le hN (hkM.trans hM_N) hR0 isOuter W
    hf_meas hf_bd
  rw [detSubsetExpectation_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hdesc_pos.le)]
  calc (Nat.descFactorial M_pts k : ℝ)⁻¹ *
        ‖detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W) f‖
      ≤ (Nat.descFactorial M_pts k : ℝ)⁻¹ * ((Nat.choose W.card k : ℝ) * (k.factorial : ℝ) * M_f) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hdesc_pos.le)
    _ ≤ (Nat.descFactorial M_pts k : ℝ)⁻¹ *
          ((Nat.choose M_pts k : ℝ) * (k.factorial : ℝ) * M_f) := by
        gcongr
    _ = M_f := by rw [hdesc]; field_simp [hfac_pos.ne', hchoose_pos.ne']

private lemma norm_condMixture_sub_ref_le {N m : ℕ} (hm : m ≤ N) (hN3 : 3 ≤ N)
    {M K C_typ C_det M_tail : ℝ} (hK : 0 ≤ K)
    (hCtyp : 0 ≤ C_typ) (hCdet : 0 ≤ C_det) (hMtail : 0 ≤ M_tail)
    (w : SubsetOfCard N m → ℝ) (hw_nn : ∀ S, 0 ≤ w S) (hw_sum : ∑ S, w S = 1)
    (htail : ∑ v ∈ Finset.univ \ typicalPartitionSet N m M,
        w ((subsetToPartitionVec hm).symm v) ≤
      K * w (groundSubset hm) * (N : ℝ) ^ (-10 : ℤ))
    (A : SubsetOfCard N m → ℂ) (B : ℂ)
    (htyp : ∀ v ∈ typicalPartitionSet N m M,
      ‖A ((subsetToPartitionVec hm).symm v) - A (groundSubset hm)‖ ≤
        C_typ * (Real.log (N : ℝ) / (N : ℝ)))
    (hdet : ‖A (groundSubset hm) - B‖ ≤ C_det * (Real.log (N : ℝ) / (N : ℝ)))
    (hbd : ∀ S : SubsetOfCard N m, ‖A S - B‖ ≤ M_tail) :
    ‖(∑ S : SubsetOfCard N m, Complex.ofReal (w S) * A S) - B‖ ≤
      (C_typ + C_det + M_tail * K) * (Real.log (N : ℝ) / (N : ℝ)) := by
  let e := subsetToPartitionVec hm
  let J₀ := groundSubset hm
  let g : SubsetOfCard N m → ℂ := fun S ↦ Complex.ofReal (w S) * (A S - B)
  have hsub_eq : (∑ S : SubsetOfCard N m, Complex.ofReal (w S) * A S) - B = ∑ S, g S := by
    have hB : B = ∑ S : SubsetOfCard N m, Complex.ofReal (w S) * B := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_mul]
    rw [hB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by dsimp [g]; ring
  have he_sum : (∑ S : SubsetOfCard N m, g S) =
      ∑ v ∈ typicalPartitionSet N m M, g (e.symm v) +
      ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, g (e.symm v) := by
    calc ∑ S, g S = ∑ v : PartitionVec N m, g (e.symm v) := (Equiv.sum_comp e.symm g).symm
      _ = _ := by
        rw [← Finset.sum_sdiff (Finset.subset_univ (typicalPartitionSet N m M)), add_comm]
  have hlog_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg N)
  have hw_typ_le : ∑ v ∈ typicalPartitionSet N m M, w (e.symm v) ≤ 1 := by
    calc ∑ v ∈ typicalPartitionSet N m M, w (e.symm v)
        ≤ ∑ v : PartitionVec N m, w (e.symm v) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hw_nn _
      _ = ∑ S : SubsetOfCard N m, w S := Equiv.sum_comp e.symm w
      _ = 1 := hw_sum
  have htyp_sum : ‖∑ v ∈ typicalPartitionSet N m M, g (e.symm v)‖ ≤
      (C_typ + C_det) * (Real.log (N : ℝ) / (N : ℝ)) := by
    calc ‖∑ v ∈ typicalPartitionSet N m M, g (e.symm v)‖
        ≤ ∑ v ∈ typicalPartitionSet N m M, ‖g (e.symm v)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ typicalPartitionSet N m M,
            w (e.symm v) * ((C_typ + C_det) * (Real.log (N : ℝ) / (N : ℝ))) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          dsimp [g]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn _)]
          refine mul_le_mul_of_nonneg_left ?_ (hw_nn _)
          calc ‖A (e.symm v) - B‖ ≤ ‖A (e.symm v) - A J₀‖ + ‖A J₀ - B‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ C_typ * (Real.log (N : ℝ) / (N : ℝ)) + C_det * (Real.log (N : ℝ) / (N : ℝ)) :=
                add_le_add (htyp v hv) hdet
            _ = (C_typ + C_det) * (Real.log (N : ℝ) / (N : ℝ)) := by ring
      _ = (∑ v ∈ typicalPartitionSet N m M, w (e.symm v)) *
            ((C_typ + C_det) * (Real.log (N : ℝ) / (N : ℝ))) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((C_typ + C_det) * (Real.log (N : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hw_typ_le (mul_nonneg (add_nonneg hCtyp hCdet) hlog_nn)
      _ = (C_typ + C_det) * (Real.log (N : ℝ) / (N : ℝ)) := one_mul _
  have hwJ₀_le : w J₀ ≤ 1 :=
    (Finset.single_le_sum (fun S _ ↦ hw_nn S) (Finset.mem_univ J₀)).trans_eq hw_sum
  have htail_sum : ‖∑ v ∈ Finset.univ \ typicalPartitionSet N m M, g (e.symm v)‖ ≤
      M_tail * K * (Real.log (N : ℝ) / (N : ℝ)) := by
    calc ‖∑ v ∈ Finset.univ \ typicalPartitionSet N m M, g (e.symm v)‖
        ≤ ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, ‖g (e.symm v)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ Finset.univ \ typicalPartitionSet N m M, w (e.symm v) * M_tail := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          dsimp [g]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn _)]
          exact mul_le_mul_of_nonneg_left (hbd (e.symm v)) (hw_nn _)
      _ = (∑ v ∈ Finset.univ \ typicalPartitionSet N m M, w (e.symm v)) * M_tail :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (K * w J₀ * (N : ℝ) ^ (-10 : ℤ)) * M_tail := mul_le_mul_of_nonneg_right htail hMtail
      _ ≤ (K * 1 * (Real.log (N : ℝ) / (N : ℝ))) * M_tail := by
          have h1 : K * w J₀ ≤ K * 1 := mul_le_mul_of_nonneg_left hwJ₀_le hK
          have h2 : (N : ℝ) ^ (-10 : ℤ) ≤ Real.log (N : ℝ) / (N : ℝ) := log_div_ge_inv_of_ge3 hN3
          gcongr
      _ = M_tail * K * (Real.log (N : ℝ) / (N : ℝ)) := by ring
  rw [hsub_eq, he_sum]
  exact (norm_add_le _ _).trans ((add_le_add htyp_sum htail_sum).trans_eq (by ring))

/-- Theorem `Ginibre regions`, Part 1 (`GinibreOvercrowdingRMTA2.tex`, Section 4):
for `0 < R < 1`, `1 - R^2 < c < 1`, any `k : ℕ`, and any bounded Lipschitz compactly supported
test function `f : (Fin k → ℂ) → ℂ` supported in `{|z| < R}^k`, the conditioned interior
`k`-subset expectation `condGinibreInnerSubsetExp` (normalized by
`((N - N_c).descFactorial k)⁻¹ = (k! * binom(N - N_c, k))⁻¹` over the inner eigenvalues rather than
the literal `binom(N, k)⁻¹` of line 507; see
`ginibre_regions_interior_normalization_counterexample`) converges to the rescaled
size-`(N - N_c)` Ginibre `k`-subset expectation at rate `O(log N / N)`. -/
theorem ginibre_regions_interior {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) (k : ℕ)
    (f : (Fin k → ℂ) → ℂ) (hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f)
    (hf_lip : ∃ L : NNReal, LipschitzWith L f) (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, ‖x a‖ < R}) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ‖condGinibreInnerSubsetExp N (overcrowdingCount c N) k R f -
        scaledGinibreSubsetExp (N - overcrowdingCount c N) k
          (Real.sqrt (((N : ℝ) - (overcrowdingCount c N : ℝ)) / (N : ℝ))) f‖ ≤
        C * (Real.log (N : ℝ) / (N : ℝ)) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc_pos : 0 < c := by nlinarith
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, zero_lt_one, Nat.ceil (1 / (1 - c)) + 3, fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := by omega
    have hm_le : overcrowdingCount c N ≤ N := overcrowdingCount_le_of_le_one hc1.le N
    have hNm_pos : 0 < N - overcrowdingCount c N := by
      have h1 : 1 ≤ (N : ℝ) * (1 - c) := (div_le_iff₀ h1c).mp (ceil_add_le_nat hN)
      have hfl : (overcrowdingCount c N : ℝ) ≤ c * (N : ℝ) := by
        rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
      have hlt : (overcrowdingCount c N : ℝ) < (N : ℝ) := by
        linarith [show (N : ℝ) * (1 - c) = (N : ℝ) - c * (N : ℝ) by ring]
      exact Nat.sub_pos_of_lt (Nat.cast_lt.mp hlt)
    rw [condGinibreInnerSubsetExp_zero hN_pos hm_le hR0 f, scaledGinibreSubsetExp_def,
      ginibreSubsetExp_zero hNm_pos]
    have heq : f ![] =
        f (fun a ↦ Complex.ofReal
          (Real.sqrt (((N : ℝ) - (overcrowdingCount c N : ℝ)) / (N : ℝ))) *
          (![] : Fin 0 → ℂ) a) :=
      congrArg f (Subsingleton.elim _ _)
    rw [← heq, sub_self, norm_zero, one_mul]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg N)
  obtain ⟨M_f, hf_bd⟩ := hf_bound
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f fun _ ↦ 0)).trans (hf_bd _)
  obtain ⟨L, hL⟩ := hf_lip
  have hf_meas : Measurable f := hL.continuous.measurable
  obtain ⟨r, hr0, hr_lt, hr_van⟩ := compactSupport_ball_radius_lt hR0 hf_cs hf_supp
  let S_ball : Set ℂ := Metric.closedBall 0 r
  have hS_meas : MeasurableSet S_ball := measurableSet_closedBall
  have hS_fin : MeasureTheory.volume S_ball < ⊤ := measure_closedBall_lt_top
  have hf_supp_ball : ∀ x : Fin k → ℂ, (∃ a : Fin k, x a ∉ S_ball) → f x = 0 := by
    rintro x ⟨a, ha⟩; refine hr_van x ⟨a, ?_⟩
    simpa [S_ball, Metric.mem_closedBall, dist_zero_right] using ha
  obtain ⟨M₀, hM₀, hsd_all⟩ := set_distribution hR0 hR1 hc0 hc1
  let M : ℝ := M₀ + 1
  have hM : M₀ < M := by dsimp [M]; linarith
  have hM_pos : 0 < M := hM₀.trans hM
  obtain ⟨K, hK, _, _, N_sd, hsd⟩ := hsd_all hM
  obtain ⟨C_ker, hC_ker, ε_ker, hε_ker, N_ker, hker⟩ :=
    innerSubsetKernel_ground_sub_scaled_le hR0 hR1 hc0 hc1
  let C_typ : ℝ := 2 * M * (k : ℝ) * M_f / (1 - c)
  let C_det : ℝ := (k : ℝ) ^ (k + 1) *
    (MeasureTheory.volume.real S_ball) ^ k * M_f * (2 / Real.pi) ^ (k - 1) *
    C_ker * ((1 - c) ^ k)⁻¹
  let M_tail : ℝ := 2 * M_f
  let C : ℝ := C_typ + C_det + M_tail * K + 1
  let N_k : ℕ := Nat.ceil ((k : ℝ) / (1 - c)) + 3
  let N_kerN : ℕ := Nat.ceil (C_ker * Real.pi) + 3
  refine ⟨C, by positivity, max N_sd (max N_ker (max N_k N_kerN)), fun N hN ↦ ?_⟩
  have hN_sd : N_sd ≤ N := (le_max_left _ _).trans hN
  have hN_ker : N_ker ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_k : N_k ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_kerN : N_kerN ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : 3 ≤ N := by dsimp [N_k] at hN_k; omega
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  let m : ℕ := overcrowdingCount c N
  have hm_le : m ≤ N := overcrowdingCount_le_of_le_one hc1.le N
  have hm_fl : (m : ℝ) ≤ c * (N : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
  have hNm_ge : (1 - c) * (N : ℝ) ≤ ((N - m : ℕ) : ℝ) := by rw [Nat.cast_sub hm_le]; linarith
  have hk_Nm : k ≤ N - m := Nat.cast_le.mp
    ((((div_le_iff₀ h1c).mp (ceil_add_le_nat (by dsimp [N_k] at hN_k; omega))).trans_eq
      (mul_comm _ _)).trans hNm_ge)
  have hNm_pos : 0 < N - m := hk_pos.trans_le hk_Nm
  have hm_lt : m < N := by omega
  let α : ℝ := Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))
  have hα_pos : 0 < α := by
    dsimp [α]; rw [← Nat.cast_sub hm_le]
    exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hNm_pos) hN_pos)
  rw [ginibre_inner_conditioned_subset_mixture hN_pos_nat hm_le hk_Nm hR0 hf_meas ⟨M_f, hf_bd⟩,
    scaledGinibreSubsetExp_eq_detSubsetExpectation hNm_pos hk_Nm hα_pos hf_meas ⟨M_f, hf_bd⟩]
  have hw_nn : ∀ S : SubsetOfCard N m, 0 ≤ condSubsetWeight N m R S := fun S ↦ by
    rw [condSubsetWeight_def]
    exact div_nonneg (subsetWeight_pos hN_pos_nat hR0 S.1).le
      (sum_subsetWeight_card_pos hm_le hN_pos_nat hR0).le
  have htyp : ∀ v ∈ typicalPartitionSet N m M,
      ‖detSubsetExpectation MeasureTheory.volume
          (ginibreInnerSubsetKernel N R ((subsetToPartitionVec hm_le).symm v).1) (N - m) f -
        detSubsetExpectation MeasureTheory.volume
          (ginibreInnerSubsetKernel N R (groundSubset hm_le).1) (N - m) f‖ ≤
        C_typ * (Real.log (N : ℝ) / (N : ℝ)) := by
    intro v hv
    let S := (subsetToPartitionVec hm_le).symm v
    let J₀ := groundSubset hm_le
    have hcard := card_sdiff_typical_le hm_le hv
    have hsum_le_L : ∑ j : Fin m, v.1 j ≤ Nat.floor (M * Real.log (N : ℝ)) :=
      Nat.le_floor (by simpa only [Nat.cast_sum] using hcard.2.2.2.2)
    have hL_le : (Nat.floor (M * Real.log (N : ℝ)) : ℝ) ≤ M * Real.log (N : ℝ) :=
      Nat.floor_le (mul_nonneg hM_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
    have hdiff := typical_subsetRegion_diff_le hN_pos_nat hk_pos hk_Nm (Nat.sub_le N m) le_rfl
      hR0 h1c hNm_ge false
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, S.2])
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, J₀.2])
      hL_le (hcard.2.2.1.trans hsum_le_L) (hcard.2.2.2.1.trans hsum_le_L) hf_meas hf_bd
    rwa [subsetRegionKernel_false_compl, subsetRegionKernel_false_compl] at hdiff
  have hdet :
      ‖detSubsetExpectation MeasureTheory.volume
          (ginibreInnerSubsetKernel N R (groundSubset hm_le).1) (N - m) f -
        detSubsetExpectation MeasureTheory.volume (scaledGinibreKernel (N - m) α) (N - m) f‖ ≤
      C_det * (Real.log (N : ℝ) / (N : ℝ)) :=
    detSubsetExpectation_sub_le_of_exp_ker hk_pos hk_Nm hN3 h1c hNm_ge hC_ker hε_ker hMf_nn
      hS_meas hS_fin (measurable_uncurry_ginibreInnerSubsetKernel N R _)
      (measurable_uncurry_scaledGinibreKernel (N - m) α) hf_meas hf_supp_ball hf_bd
      (fun z _ w _ ↦ norm_scaledGinibreKernel_le hN_pos_nat hm_lt z w)
      (fun z hz w hw ↦ hker N hN_ker hm_le z w
        (lt_of_le_of_lt (by simpa [S_ball, Metric.mem_closedBall, dist_zero_right] using hz) hr_lt)
        (lt_of_le_of_lt (by simpa [S_ball, Metric.mem_closedBall, dist_zero_right] using hw) hr_lt))
      (ceil_add_le_nat (by dsimp [N_kerN] at hN_kerN; omega))
  have hbd : ∀ S : SubsetOfCard N m,
      ‖detSubsetExpectation MeasureTheory.volume (ginibreInnerSubsetKernel N R S.1) (N - m) f -
        detSubsetExpectation MeasureTheory.volume (scaledGinibreKernel (N - m) α) (N - m) f‖ ≤
      M_tail := by
    intro S
    have h1 := detSubsetExpectation_subsetRegion_norm_le hN_pos_nat hk_Nm (Nat.sub_le N m) hR0 false
      (Finset.univ \ S.1)
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, S.2]) hf_meas hf_bd
    rw [subsetRegionKernel_false_compl] at h1
    have h2 : ‖detSubsetExpectation MeasureTheory.volume (scaledGinibreKernel (N - m) α)
        (N - m) f‖ ≤ M_f := by
      rw [← scaledGinibreSubsetExp_eq_detSubsetExpectation hNm_pos hk_Nm hα_pos hf_meas
        ⟨M_f, hf_bd⟩, scaledGinibreSubsetExp_def]
      exact norm_ginibreSubsetExp_le hNm_pos hk_Nm
        (hf_meas.comp (measurable_pi_iff.mpr fun a ↦ measurable_const.mul (measurable_pi_apply a)))
        (fun _ ↦ hf_bd _)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2) |>.trans_eq (by dsimp [M_tail]; ring)
  have hmain := norm_condMixture_sub_ref_le hm_le hN3 hK.le (by positivity) (by positivity)
    (by positivity) (condSubsetWeight N m R) hw_nn
    (sum_condSubsetWeight_eq_one hm_le hN_pos_nat hR0)
    (hsd N hN_sd hm_le).1 _ _ htyp hdet hbd
  have hlog_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg N)
  exact hmain.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hlog_nn)

/-- Exact `c = 1` hole specialization of `Ginibre regions`: for `1 ≤ k`, when all `N` eigenvalues
are conditioned to lie outside `D(0, R)`, both the conditioned interior sum expectation and
subset expectation vanish identically. -/
theorem ginibre_regions_interior_hole (R : ℝ) (N k : ℕ) (hk : 1 ≤ k) (f : (Fin k → ℂ) → ℂ) :
    condGinibreInnerSumExp N (overcrowdingCount 1 N) k R f = 0 ∧
      condGinibreInnerSubsetExp N (overcrowdingCount 1 N) k R f = 0 := by
  have hm_eq : overcrowdingCount 1 N = N := by
    rw [overcrowdingCount_def, one_mul, Nat.floor_natCast]
  have hint_zero : ∫ lam in outerCountEvent N R (overcrowdingCount 1 N),
      (∑ ι : Fin k ↪ Fin N,
        (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) * f (lam ∘ ι))
      ∂(ginibreMeasure N) = 0 := by
    have hfun : ∀ lam ∈ outerCountEvent N R (overcrowdingCount 1 N),
        (∑ ι : Fin k ↪ Fin N,
          (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) * f (lam ∘ ι)) = 0 := by
      intro lam hlam
      rw [outerCountEvent_def, Set.mem_ofPred_eq, hm_eq] at hlam
      have huniv : Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hlam)
      refine Finset.sum_eq_zero fun ι _ ↦ ?_
      have hmem : ι ⟨0, hk⟩ ∈ Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖) := by
        rw [huniv]; exact Finset.mem_univ _
      have hgt : R < ‖lam (ι ⟨0, hk⟩)‖ := (Finset.mem_filter.mp hmem).2
      have hprod0 : (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (by simp [not_lt.mpr hgt.le])
      rw [hprod0, zero_mul]
    rw [setIntegral_congr_fun (measurableSet_outerCountEvent N R _) hfun, integral_zero]
  have hsum : condGinibreInnerSumExp N (overcrowdingCount 1 N) k R f = 0 := by
    rw [condGinibreInnerSumExp_def, hint_zero, mul_zero]
  exact ⟨hsum, by rw [condGinibreInnerSubsetExp_def, hsum, mul_zero]⟩

/-- Theorem `Ginibre regions`, Part 2 (`GinibreOvercrowdingRMTA2.tex`, Section 4):
for `0 < R < 1`, `1 - R^2 < c ≤ 1`, `0 < ε`, any `k : ℕ`, and any bounded Lipschitz compactly
supported test function `f : (Fin k → ℂ) → ℂ` supported in `{|z| > R + ε}^k`, the conditioned
exterior expectation normalized by `(N.descFactorial k)⁻¹ = (k! * binom(N, k))⁻¹` converges to the
size-`N` Ginibre `k`-subset expectation at rate `O(log N / N)`. -/
theorem ginibre_regions_exterior {R c ε : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (k : ℕ)
    (f : (Fin k → ℂ) → ℂ) (hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f)
    (hf_lip : ∃ L : NNReal, LipschitzWith L f) (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, R + ε < ‖x a‖}) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ‖Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ *
          condGinibreOuterSumExp N (overcrowdingCount c N) k R f -
        ginibreSubsetExp N k f‖ ≤
        C * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hc_pos : 0 < c := by nlinarith
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, zero_lt_one, 3, fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := by omega
    have hm_le : overcrowdingCount c N ≤ N := overcrowdingCount_le_of_le_one hc1 N
    rw [Nat.descFactorial_zero, Nat.cast_one, inv_one, Complex.ofReal_one, one_mul,
      condGinibreOuterSumExp_zero hN_pos hm_le hR0 f, ginibreSubsetExp_zero hN_pos f,
      sub_self, norm_zero, one_mul]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg N)
  obtain ⟨M_f, hf_bd⟩ := hf_bound
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f fun _ ↦ 0)).trans (hf_bd _)
  obtain ⟨L, hL⟩ := hf_lip
  have hf_meas : Measurable f := hL.continuous.measurable
  obtain ⟨B, _, hB_van⟩ := compactSupport_outer_bound hR0 hε hf_cs
  let S_ann : Set ℂ := {z : ℂ | R + ε < ‖z‖ ∧ ‖z‖ ≤ B}
  have hS_meas : MeasurableSet S_ann :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hS_fin : MeasureTheory.volume S_ann < ⊤ :=
    (measure_mono (fun z hz ↦ Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hz.2))).trans_lt measure_closedBall_lt_top
  have hf_supp_ann : ∀ x : Fin k → ℂ, (∃ a : Fin k, x a ∉ S_ann) → f x = 0 := by
    rintro x ⟨a, ha⟩
    by_cases hgt : R + ε < ‖x a‖
    · refine hB_van x ⟨a, by by_contra hle; exact ha ⟨hgt, not_lt.mp hle⟩⟩
    · by_contra hfx; exact hgt (hf_supp (subset_tsupport f (Function.mem_support.mpr hfx)) a)
  obtain ⟨C_ker, hC_ker, η_ker, hη_ker, N_ker, hker⟩ :=
    outerSubsetKernel_ground_sub_ginibreKernel_le hR0 hR1 hc0 hc1 hε
  let C_det : ℝ := (k : ℝ) ^ (k + 1) *
    (MeasureTheory.volume.real S_ann) ^ k * M_f * (2 / Real.pi) ^ (k - 1) *
    C_ker * ((1 : ℝ) ^ k)⁻¹
  let N_kerN : ℕ := Nat.ceil (C_ker * Real.pi) + 3
  rcases hc1.eq_or_lt with rfl | hc_lt
  · refine ⟨C_det + 1, by positivity, max N_ker (max N_kerN (k + 3)), fun N hN ↦ ?_⟩
    have hN_ker : N_ker ≤ N := (le_max_left _ _).trans hN
    have hN_kerN : N_kerN ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN_k : k + 3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hN3 : 3 ≤ N := by omega
    have hN_pos : 0 < N := by omega
    have hk_N : k ≤ N := by omega
    have hm_eq : overcrowdingCount 1 N = N := by
      rw [overcrowdingCount_def, one_mul, Nat.floor_natCast]
    have hm_le : overcrowdingCount 1 N ≤ N := hm_eq.le
    have hk_m : k ≤ overcrowdingCount 1 N := by rw [hm_eq]; exact hk_N
    have hmix := ginibre_outer_conditioned_mixture hN_pos hm_le hk_m hR0 hf_meas ⟨M_f, hf_bd⟩
    have hsing : ∀ S : SubsetOfCard N (overcrowdingCount 1 N), S = groundSubset hm_le := fun S ↦ by
      apply Subtype.ext
      rw [Finset.eq_univ_of_card S.1 (by rw [S.2, hm_eq, Fintype.card_fin]),
        Finset.eq_univ_of_card (groundSubset hm_le).1
          (by rw [(groundSubset hm_le).2, hm_eq, Fintype.card_fin])]
    have hsum1 :
        (∑ S : SubsetOfCard N (overcrowdingCount 1 N),
          Complex.ofReal (condSubsetWeight N (overcrowdingCount 1 N) R S) *
            detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) f) =
        detSumExpectation MeasureTheory.volume
          (ginibreOuterSubsetKernel N R (groundSubset hm_le).1) f := by
      have hcongr :
          (∑ S : SubsetOfCard N (overcrowdingCount 1 N),
            Complex.ofReal (condSubsetWeight N (overcrowdingCount 1 N) R S) *
              detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) f) =
          ∑ S : SubsetOfCard N (overcrowdingCount 1 N),
            Complex.ofReal (condSubsetWeight N (overcrowdingCount 1 N) R S) *
              detSumExpectation MeasureTheory.volume
                (ginibreOuterSubsetKernel N R (groundSubset hm_le).1) f :=
        Finset.sum_congr rfl fun S _ ↦ by rw [hsing S]
      rw [hcongr, ← Finset.sum_mul, ← Complex.ofReal_sum,
        sum_condSubsetWeight_eq_one hm_le hN_pos hR0, Complex.ofReal_one, one_mul]
    rw [hmix, hsum1, ← detSubsetExpectation_def,
      ginibreSubsetExp_eq_detSubsetExpectation hN_pos hk_N hf_meas ⟨M_f, hf_bd⟩]
    have hdet := detSubsetExpectation_sub_le_of_exp_ker hk_pos hk_N hN3 zero_lt_one
      (by rw [one_mul]) hC_ker hη_ker hMf_nn hS_meas hS_fin
      (measurable_uncurry_ginibreOuterSubsetKernel N R _)
      (measurable_uncurry_ginibreKernel N) hf_meas hf_supp_ann hf_bd
      (fun z _ w _ ↦ norm_ginibreKernel_le N z w)
      (fun z hz w hw ↦ hker N hN_ker hm_le z w hz.1 hw.1)
      (ceil_add_le_nat (by dsimp [N_kerN] at hN_kerN; omega))
    have hlog_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg N)
    exact hdet.trans (mul_le_mul_of_nonneg_right (by dsimp [C_det]; linarith) hlog_nn)
  · obtain ⟨M₀, hM₀, hsd_all⟩ := set_distribution hR0 hR1 hc0 hc_lt
    let M : ℝ := M₀ + 1
    have hM : M₀ < M := by dsimp [M]; linarith
    have hM_pos : 0 < M := hM₀.trans hM
    obtain ⟨K, hK, _, _, N_sd, hsd⟩ := hsd_all hM
    let C_typ : ℝ := 2 * M * (k : ℝ) * M_f
    let M_tail : ℝ := 2 * M_f
    let C : ℝ := C_typ + C_det + M_tail * K + 1
    let N_k : ℕ := Nat.ceil (((k : ℝ) + 1) / c) + 3
    refine ⟨C, by positivity, max N_sd (max N_ker (max N_k N_kerN)), fun N hN ↦ ?_⟩
    have hN_sd : N_sd ≤ N := (le_max_left _ _).trans hN
    have hN_ker : N_ker ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN_k : N_k ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN_kerN : N_kerN ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN3 : 3 ≤ N := by dsimp [N_k] at hN_k; omega
    have hN_pos : 0 < N := by omega
    let m : ℕ := overcrowdingCount c N
    have hm_le : m ≤ N := overcrowdingCount_le_of_le_one hc_lt.le N
    have hk_m : k ≤ m := by
      have h1 : (k : ℝ) + 1 ≤ c * (N : ℝ) :=
        ((div_le_iff₀ hc_pos).mp (ceil_add_le_nat (by dsimp [N_k] at hN_k; omega))).trans_eq
          (mul_comm _ _)
      have h2 : c * (N : ℝ) - 1 < (m : ℝ) := by
        dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
      exact (Nat.cast_lt.mp (by linarith : (k : ℝ) < (m : ℝ))).le
    have hk_N : k ≤ N := hk_m.trans hm_le
    rw [ginibre_outer_conditioned_mixture hN_pos hm_le hk_m hR0 hf_meas ⟨M_f, hf_bd⟩,
      Finset.mul_sum, ginibreSubsetExp_eq_detSubsetExpectation hN_pos hk_N hf_meas ⟨M_f, hf_bd⟩]
    have hmul_rew :
        (∑ S : SubsetOfCard N m,
          Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ *
            (Complex.ofReal (condSubsetWeight N m R S) *
              detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) f)) =
        ∑ S : SubsetOfCard N m,
          Complex.ofReal (condSubsetWeight N m R S) *
            detSubsetExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) N f :=
      Finset.sum_congr rfl fun S _ ↦ by rw [detSubsetExpectation_def]; ring
    rw [hmul_rew]
    have hw_nn : ∀ S : SubsetOfCard N m, 0 ≤ condSubsetWeight N m R S := fun S ↦ by
      rw [condSubsetWeight_def]
      exact div_nonneg (subsetWeight_pos hN_pos hR0 S.1).le
        (sum_subsetWeight_card_pos hm_le hN_pos hR0).le
    have htyp' : ∀ v ∈ typicalPartitionSet N m M,
        ‖detSubsetExpectation MeasureTheory.volume
            (ginibreOuterSubsetKernel N R ((subsetToPartitionVec hm_le).symm v).1) N f -
          detSubsetExpectation MeasureTheory.volume
            (ginibreOuterSubsetKernel N R (groundSubset hm_le).1) N f‖ ≤
          C_typ * (Real.log (N : ℝ) / (N : ℝ)) := by
      intro v hv
      let S := (subsetToPartitionVec hm_le).symm v
      let J₀ := groundSubset hm_le
      have hcard := card_sdiff_typical_le hm_le hv
      have hsum_le_L : ∑ j : Fin m, v.1 j ≤ Nat.floor (M * Real.log (N : ℝ)) :=
        Nat.le_floor (by simpa only [Nat.cast_sum] using hcard.2.2.2.2)
      have hL_le : (Nat.floor (M * Real.log (N : ℝ)) : ℝ) ≤ M * Real.log (N : ℝ) :=
        Nat.floor_le (mul_nonneg hM_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
      have hdiff := typical_subsetRegion_diff_le hN_pos hk_pos hk_N le_rfl hm_le hR0
        zero_lt_one (by rw [one_mul]) true S.2 J₀.2 hL_le (hcard.1.trans hsum_le_L)
        (hcard.2.1.trans hsum_le_L) hf_meas hf_bd
      rw [subsetRegionKernel_true, subsetRegionKernel_true] at hdiff
      exact hdiff.trans_eq (by dsimp [C_typ]; ring)
    have hdet :
        ‖detSubsetExpectation MeasureTheory.volume
            (ginibreOuterSubsetKernel N R (groundSubset hm_le).1) N f -
          detSubsetExpectation MeasureTheory.volume (ginibreKernel N) N f‖ ≤
        C_det * (Real.log (N : ℝ) / (N : ℝ)) :=
      detSubsetExpectation_sub_le_of_exp_ker hk_pos hk_N hN3 zero_lt_one
        (by rw [one_mul]) hC_ker hη_ker hMf_nn hS_meas hS_fin
        (measurable_uncurry_ginibreOuterSubsetKernel N R _)
        (measurable_uncurry_ginibreKernel N) hf_meas hf_supp_ann hf_bd
        (fun z _ w _ ↦ norm_ginibreKernel_le N z w)
        (fun z hz w hw ↦ hker N hN_ker hm_le z w hz.1 hw.1)
        (ceil_add_le_nat (by dsimp [N_kerN] at hN_kerN; omega))
    have hbd : ∀ S : SubsetOfCard N m,
        ‖detSubsetExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) N f -
          detSubsetExpectation MeasureTheory.volume (ginibreKernel N) N f‖ ≤ M_tail := by
      intro S
      have h1 := detSubsetExpectation_subsetRegion_norm_le hN_pos hk_N le_rfl hR0 true S.1
        (S.2.trans_le hm_le) hf_meas hf_bd
      rw [subsetRegionKernel_true] at h1
      have h2 : ‖detSubsetExpectation MeasureTheory.volume (ginibreKernel N) N f‖ ≤ M_f := by
        rw [← ginibreSubsetExp_eq_detSubsetExpectation hN_pos hk_N hf_meas ⟨M_f, hf_bd⟩]
        exact norm_ginibreSubsetExp_le hN_pos hk_N hf_meas hf_bd
      exact (norm_sub_le _ _).trans (add_le_add h1 h2) |>.trans_eq (by dsimp [M_tail]; ring)
    have hmain := norm_condMixture_sub_ref_le hm_le hN3 hK.le (by positivity) (by positivity)
      (by positivity) (condSubsetWeight N m R) hw_nn (sum_condSubsetWeight_eq_one hm_le hN_pos hR0)
      (hsd N hN_sd hm_le).1 _ _ htyp' hdet hbd
    have hlog_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg N)
    exact hmain.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hlog_nn)


end

end Papers.arxiv_2511_12654
