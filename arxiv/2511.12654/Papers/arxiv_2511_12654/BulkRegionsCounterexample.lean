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

public import Papers.arxiv_2511_12654.BulkRegions

/-!
# Ginibre Bulk Regions Normalization Counterexamples

Explicit counterexamples for the subset-normalization mismatch in Section 4 (`Ginibre regions`,
Parts 1 and 2) of Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event*
(`arXiv:2511.12654`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `ginibre_regions_normalization_counterexample`: refutes the `(N_c.descFactorial k)⁻¹`
  (`= (k! * binom(N_c, k))⁻¹`) outer-restricted normalization `condGinibreOuterSubsetExp`
  against the `(N.descFactorial k)⁻¹` normalization `ginibreSubsetExp` (Part 2; at `k = 1`,
  `(N_c.descFactorial 1)⁻¹ = binom(N_c, 1)⁻¹ = N_c⁻¹` vs.
  `(N.descFactorial 1)⁻¹ = binom(N, 1)⁻¹ = N⁻¹`).
* `ginibre_regions_interior_normalization_counterexample`: refutes the `N`-normalized sum
  `(N.descFactorial 1 : ℝ)⁻¹ * condGinibreInnerSumExp` (where
  `(N.descFactorial 1)⁻¹ = binom(N, 1)⁻¹ = N⁻¹`, matching the literal `binom(N, k)⁻¹`
  normalization at `k = 1`) against the `((N - N_c).descFactorial k)⁻¹`-normalized
  `scaledGinibreSubsetExp (N - N_c) 1 √((N - N_c) / N)` (Part 1).
-/

open MeasureTheory Set
open scoped BigOperators Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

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

private lemma ceil_add_le_nat {x : ℝ} {k N : ℕ} (h : Nat.ceil x + k ≤ N) : x ≤ (N : ℝ) :=
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (by omega))

/-! ### 3. Section 4 Normalization Mismatch Witness -/

/-- Explicit witness refuting the `(N_c.descFactorial k)⁻¹` (`= (k! * binom(N_c, k))⁻¹`)
outer-restricted normalization in `Ginibre regions` (Part 2): at `k = 1`, `c = 1 / 2`, `R = 4 / 5`,
with the radial Lipschitz test function `φ(z) = max 0 (1 / 25 - |‖z‖ - 19 / 20|)` supported in
`{9 / 10 < ‖z‖ < 1}`, `condGinibreOuterSubsetExp` (normalized by
`(N_c.descFactorial 1)⁻¹ = binom(N_c, 1)⁻¹ = N_c⁻¹ ≈ 2 N⁻¹`) stays uniformly bounded away from
`ginibreSubsetExp` (normalized by `(N.descFactorial 1)⁻¹ = binom(N, 1)⁻¹ = N⁻¹`). -/
theorem ginibre_regions_normalization_counterexample :
    ∃ (f : (Fin 1 → ℂ) → ℂ),
      (∃ M_f, ∀ x, ‖f x‖ ≤ M_f) ∧
      (∃ L : NNReal, LipschitzWith L f) ∧
      HasCompactSupport f ∧
      tsupport f ⊆ {x : Fin 1 → ℂ | ∀ a : Fin 1, (4 / 5 : ℝ) + 1 / 10 < ‖x a‖} ∧
      ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        δ ≤ ‖condGinibreOuterSubsetExp N (overcrowdingCount (1 / 2) N) 1 (4 / 5) f -
          ginibreSubsetExp N 1 f‖ := by
  let φ : ℂ → ℝ := fun z ↦ max 0 (1 / 25 - |‖z‖ - 19 / 20|)
  let f : (Fin 1 → ℂ) → ℂ := fun x ↦ Complex.ofReal (φ (x 0))
  have hφ_nn : ∀ z : ℂ, 0 ≤ φ z := fun z ↦ le_max_left _ _
  have hφ_le : ∀ z : ℂ, φ z ≤ 1 / 25 := fun z ↦
    max_le (by norm_num) (by linarith [abs_nonneg (‖z‖ - 19 / 20)])
  have hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f := ⟨1 / 25, fun x ↦ by
    dsimp [f]; rw [Complex.norm_real, Real.norm_of_nonneg (hφ_nn _)]; exact hφ_le _⟩
  have hf_lip : ∃ L : NNReal, LipschitzWith L f := by
    refine ⟨1, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖Complex.ofReal (φ (x 0)) - Complex.ofReal (φ (y 0))‖ ≤ ‖x - y‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb.le, sub_zero, abs_of_nonneg ha]
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha.le, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp [ha.le, hb.le]
    have hstep1 : |φ (x 0) - φ (y 0)| ≤ |‖x 0‖ - ‖y 0‖| := by
      refine (hmax_lip _ _).trans ?_
      rw [show (1 / 25 - |‖x 0‖ - 19 / 20|) - (1 / 25 - |‖y 0‖ - 19 / 20|) =
          |‖y 0‖ - 19 / 20| - |‖x 0‖ - 19 / 20| by ring]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq
        (by rw [show (‖y 0‖ - 19 / 20) - (‖x 0‖ - 19 / 20) = -(‖x 0‖ - ‖y 0‖) by ring, abs_neg])
    exact hstep1.trans ((abs_norm_sub_norm_le (x 0) (y 0)).trans (norm_le_pi_norm (x - y) 0))
  have hφ_supp : ∀ z : ℂ, φ z ≠ 0 → 91 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 99 / 100 := fun z hz ↦ by
    have hpos : 0 < 1 / 25 - |‖z‖ - 19 / 20| := by
      by_contra hle; apply hz; exact max_eq_left (not_lt.mp hle)
    obtain ⟨h1, h2⟩ := abs_lt.mp (by linarith : |‖z‖ - 19 / 20| < 1 / 25)
    exact ⟨by linarith, by linarith⟩
  have hf_supp_ball : Function.support f ⊆ Metric.closedBall (0 : Fin 1 → ℂ) 1 := by
    intro x hx
    have hnorm := hφ_supp (x 0) (by simpa [f, Function.mem_support] using hx)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a; rw [Fin.eq_zero a]; linarith
  have hf_cs : HasCompactSupport f :=
    (isCompact_closedBall (0 : Fin 1 → ℂ) 1).of_isClosed_subset (isClosed_tsupport f)
      (closure_minimal hf_supp_ball Metric.isClosed_closedBall)
  have hf_supp : tsupport f ⊆ {x : Fin 1 → ℂ | ∀ a : Fin 1, (4 / 5 : ℝ) + 1 / 10 < ‖x a‖} := by
    have hclosed : IsClosed {x : Fin 1 → ℂ | 91 / 100 ≤ ‖x 0‖} :=
      isClosed_Ici.preimage (continuous_norm.comp (continuous_apply 0))
    have hsub : Function.support f ⊆ {x : Fin 1 → ℂ | 91 / 100 ≤ ‖x 0‖} := fun x hx ↦
      (hφ_supp (x 0) (by simpa [f, Function.mem_support] using hx)).1
    refine (closure_minimal hsub hclosed).trans fun x hx a ↦ ?_
    have hx0 : (91 / 100 : ℝ) ≤ ‖x 0‖ := hx
    rw [Fin.eq_zero a]; linarith
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_cs : HasCompactSupport φ := by
    have hsub : Function.support φ ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [(hφ_supp z hz).2]
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport φ)
      (closure_minimal hsub Metric.isClosed_closedBall)
  have hφ_pos : 0 < ∫ z : ℂ, φ z := by
    refine hφ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφ_cs hφ_nn
      (x := (19 / 20 : ℂ)) ?_
    dsimp [φ]
    rw [show (19 / 20 : ℂ) = Complex.ofReal (19 / 20) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  set I₀ : ℝ := ∫ z : ℂ, φ z
  set c_low : ℝ := (1 / (2 * Real.pi)) * I₀
  have hc_low : 0 < c_low := by positivity
  obtain ⟨C_g, hC_g, A_g, hA_g, hgam⟩ :=
    incomplete_gamma_lower_asymp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  set ψ99 : ℝ := (99 / 100 : ℝ) ^ 2 - 1 - Real.log ((99 / 100 : ℝ) ^ 2)
  have hψ99 : 0 < ψ99 := by
    have hlog_ne : Real.log ((99 / 100 : ℝ) ^ 2) ≠ 0 :=
      Real.log_ne_zero.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (by norm_num)] at hlt
    dsimp [ψ99]; linarith
  obtain ⟨C_ext, hC_ext, N_ext, hext⟩ :=
    ginibre_regions_exterior (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
      (by norm_num : 1 - (4 / 5 : ℝ) ^ 2 < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 10) 1 f hf_bound hf_lip hf_cs hf_supp
  set N_Ag : ℕ := Nat.ceil A_g + 2
  set N_lam : ℕ := Nat.ceil ((10000 / 199 : ℝ) ^ 2) + 2
  set N_psi : ℕ := Nat.ceil (Real.log (2 * (1 + 2 * C_g)) / ψ99) + 2
  set N_err : ℕ := Nat.ceil ((8 * C_ext / c_low) ^ 2) + 2
  refine ⟨f, hf_bound, hf_lip, hf_cs, hf_supp, c_low / 2, half_pos hc_low,
    max N_ext (max (max N_Ag N_lam) (max N_psi N_err)), fun N hN ↦ ?_⟩
  have hN_ext : N_ext ≤ N := (le_max_left _ _).trans hN
  have hN_Ag : N_Ag ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN_lam : N_lam ≤ N :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN_psi : N_psi ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_err : N_err ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN2 : 2 ≤ N := by dsimp [N_Ag] at hN_Ag; omega
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hQ_half : ∀ z : ℂ, 91 / 100 ≤ ‖z‖ → ‖z‖ ≤ 99 / 100 →
      1 / 2 ≤ Real.regularizedUpperGamma (N : ℝ) ((N : ℝ) * ‖z‖ ^ 2) := fun z hz1 hz2 ↦ by
    set lam : ℝ := ‖z‖ ^ 2
    have hlam_lo : 1 / 2 ≤ lam := by
      dsimp [lam]; calc (1 / 2 : ℝ) ≤ (91 / 100) ^ 2 := by norm_num
        _ ≤ ‖z‖ ^ 2 := by gcongr
    have hlam_hi : lam ≤ (99 / 100 : ℝ) ^ 2 := by dsimp [lam]; gcongr
    have hlam_oo : lam ∈ Ioo 0 1 := ⟨by linarith, by nlinarith⟩
    have h1lam : 199 / 10000 ≤ 1 - lam := by dsimp [lam]; nlinarith
    have hprod : 1 ≤ (1 - lam) * Real.sqrt (N : ℝ) := by
      have hsq : (10000 / 199 : ℝ) ^ 2 ≤ (N : ℝ) :=
        ceil_add_le_nat (by dsimp [N_lam] at hN_lam; omega)
      have hrt : (10000 / 199 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hsq
      calc (1 : ℝ) = (199 / 10000) * (10000 / 199) := by norm_num
        _ ≤ (1 - lam) * Real.sqrt (N : ℝ) := by gcongr
    have hNAg : A_g ≤ (N : ℝ) := ceil_add_le_nat (by dsimp [N_Ag] at hN_Ag; omega)
    have hbd := hgam hNAg hlam_oo hlam_lo hprod
    rw [show lam * (N : ℝ) = (N : ℝ) * ‖z‖ ^ 2 by dsimp [lam]; ring] at hbd
    have hM_le :
        Real.exp (-(N : ℝ) * (lam - 1 - Real.log lam)) /
            (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt (N : ℝ)) ≤
          Real.exp (-ψ99 * (N : ℝ)) := by
      have hden : 1 ≤ Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt (N : ℝ) := by
        have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) :=
          Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
        nlinarith [mul_le_mul h2pi hprod zero_le_one (by positivity)]
      have hψ_mono : ψ99 ≤ lam - 1 - Real.log lam := by
        have h1 : Real.log (lam / (99 / 100 : ℝ) ^ 2) ≤ lam / (99 / 100 : ℝ) ^ 2 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hlam_oo.1.ne' (by norm_num)] at h1
        have hdiv_ge :
            (99 / 100 : ℝ) ^ 2 - lam ≤ ((99 / 100 : ℝ) ^ 2 - lam) / (99 / 100 : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by norm_num)]; nlinarith [sub_nonneg.mpr hlam_hi]
        have hlin : lam / (99 / 100 : ℝ) ^ 2 - 1 =
            -(((99 / 100 : ℝ) ^ 2 - lam) / (99 / 100 : ℝ) ^ 2) := by field_simp; ring
        dsimp [ψ99]; linarith
      exact (div_le_self (Real.exp_nonneg _) hden).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hη_le : 1 / (N : ℝ) + 1 / ((N : ℝ) * (1 - lam) ^ 2) ≤ 2 := by
      have h1 : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_real).mpr (Nat.one_le_cast.mpr hN_pos)
      have h2 : 1 ≤ (N : ℝ) * (1 - lam) ^ 2 := by
        have hsq : 1 ≤ ((1 - lam) * Real.sqrt (N : ℝ)) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt hN_real.le] at hsq; linarith
      linarith [(div_le_one (by positivity : 0 < (N : ℝ) * (1 - lam) ^ 2)).mpr h2]
    have h1Q : 1 - Real.regularizedUpperGamma (N : ℝ) ((N : ℝ) * ‖z‖ ^ 2) ≤ 1 / 2 := by
      have hlog : Real.log (2 * (1 + 2 * C_g)) ≤ ψ99 * (N : ℝ) :=
        ((div_le_iff₀ hψ99).mp (ceil_add_le_nat (by dsimp [N_psi] at hN_psi; omega))).trans_eq
          (mul_comm _ _)
      have hexp_le : (1 + 2 * C_g) * Real.exp (-ψ99 * (N : ℝ)) ≤ 1 / 2 := by
        have h2c : 2 * (1 + 2 * C_g) ≤ Real.exp (ψ99 * (N : ℝ)) :=
          (Real.log_le_iff_le_exp (by positivity)).mp hlog
        have hexp_ne : Real.exp (ψ99 * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        rw [show Real.exp (-ψ99 * (N : ℝ)) = (Real.exp (ψ99 * (N : ℝ)))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring]
        calc (1 + 2 * C_g) * (Real.exp (ψ99 * (N : ℝ)))⁻¹
            = (1 / 2) * (2 * (1 + 2 * C_g)) * (Real.exp (ψ99 * (N : ℝ)))⁻¹ := by ring
          _ ≤ (1 / 2) * Real.exp (ψ99 * (N : ℝ)) * (Real.exp (ψ99 * (N : ℝ)))⁻¹ := by gcongr
          _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hexp_ne, mul_one]
      have hbd2 := (abs_le.mp hbd).2
      set M_a := Real.exp (-(N : ℝ) * (lam - 1 - Real.log lam)) /
        (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt (N : ℝ))
      have hMa_nn : 0 ≤ M_a := by positivity
      calc 1 - Real.regularizedUpperGamma (N : ℝ) ((N : ℝ) * ‖z‖ ^ 2)
          ≤ M_a * (1 + C_g * (1 / (N : ℝ) + 1 / ((N : ℝ) * (1 - lam) ^ 2))) := by
            dsimp [M_a]; linarith
        _ ≤ Real.exp (-ψ99 * (N : ℝ)) * (1 + 2 * C_g) := by
            refine mul_le_mul hM_le ?_ (by positivity) (Real.exp_nonneg _)
            have hCη : C_g * (1 / (N : ℝ) + 1 / ((N : ℝ) * (1 - lam) ^ 2)) ≤ C_g * 2 :=
              mul_le_mul_of_nonneg_left hη_le hC_g.le
            linarith
        _ = (1 + 2 * C_g) * Real.exp (-ψ99 * (N : ℝ)) := mul_comm _ _
        _ ≤ 1 / 2 := hexp_le
    linarith
  have hf_meas : Measurable f := hf_lip.choose_spec.continuous.measurable
  have hG_ge : c_low ≤ ‖ginibreSubsetExp N 1 f‖ := by
    rw [ginibreSubsetExp_eq_detSubsetExpectation hN_pos hN_pos hf_meas hf_bound,
      detSubsetExpectation_def, detSumExpectation_def, Nat.descFactorial_one,
      ← MeasureTheory.volume_pi]
    have hdet_eq : ∀ x : Fin 1 → ℂ,
        f x * detCorrelation (ginibreKernel N) x =
          Complex.ofReal (φ (x 0) * ∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2) := by
      intro x
      rw [detCorrelation_def, detKernelMatrix_def, Matrix.det_fin_one, Matrix.of_apply,
        ginibreKernel_def]
      have hsum : (∑ j ∈ Finset.range N,
          ginibreBasis N j (x 0) * starRingEnd ℂ (ginibreBasis N j (x 0))) =
          Complex.ofReal (∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum]; dsimp [f]; rw [← Complex.ofReal_mul]
    simp_rw [hdet_eq]
    have hint_real : Integrable (fun z : ℂ ↦
        φ z * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2)) := by
      refine (hφ_cont.integrable_of_hasCompactSupport hφ_cs |>.bdd_mul (c := 1 / Real.pi) ?_
        (Filter.Eventually.of_forall fun z ↦ ?_)).congr
        (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
      · refine Measurable.aestronglyMeasurable ?_
        refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
        exact ((continuous_ginibreBasis N j).norm.pow 2).measurable
      · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_real.le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        have hsum_le : ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2 ≤ (N : ℝ) / Real.pi := by
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ‖ginibreBasis N j z‖ ^ 2) N]
          exact sum_norm_sq_ginibreBasis_le Finset.univ z
        calc (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2
            ≤ (N : ℝ)⁻¹ * ((N : ℝ) / Real.pi) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_real.le)
          _ = 1 / Real.pi := by field_simp [hN_real.ne']
    have hre_eq : (Complex.ofReal (N : ℝ)⁻¹ * ∫ x : Fin 1 → ℂ,
        Complex.ofReal (φ (x 0) * ∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2)).re =
        ∫ z : ℂ, φ z * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2) := by
      have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
      have hfun_eq : (fun x : Fin 1 → ℂ ↦
          φ (x 0) * ∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2) =
          (fun z : ℂ ↦ φ z * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2) ∘
            (MeasurableEquiv.funUnique (Fin 1) ℂ) := rfl
      have hint_x : Integrable (fun x : Fin 1 → ℂ ↦
          φ (x 0) * ∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2) := by
        rw [hfun_eq]
        refine hmp.integrable_comp_of_integrable ?_
        have hconst := hint_real.const_mul (N : ℝ)
        refine hconst.congr (Filter.Eventually.of_forall fun z ↦ ?_)
        field_simp [hN_real.ne']
      have h_int_eq : (∫ x : Fin 1 → ℂ,
          Complex.ofReal (φ (x 0) * ∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2)) =
          Complex.ofReal (∫ x : Fin 1 → ℂ,
            φ (x 0) * ∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2) := by
        simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_x
      have h_int_eq2 : (∫ x : Fin 1 → ℂ,
          φ (x 0) * ∑ j ∈ Finset.range N, ‖ginibreBasis N j (x 0)‖ ^ 2) =
          ∫ z : ℂ, φ z * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2 :=
        hmp.integral_comp' (fun z : ℂ ↦ φ z * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        h_int_eq, Complex.ofReal_re, h_int_eq2, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    have hpoint : ∀ z : ℂ,
        φ z / (2 * Real.pi) ≤
          φ z * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2) := fun z ↦ by
      by_cases hz0 : φ z = 0
      · simp [hz0]
      · obtain ⟨hz1, hz2⟩ := hφ_supp z hz0
        have hz_pos : 0 < (N : ℝ) * ‖z‖ ^ 2 := by positivity
        have hsum_eq : (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2 =
            (1 / Real.pi) * Real.regularizedUpperGamma (N : ℝ) ((N : ℝ) * ‖z‖ ^ 2) := by
          simp_rw [norm_sq_ginibreBasis, ← Finset.mul_sum, ← Finset.sum_mul,
            show Real.exp (-(N : ℝ) * ‖z‖ ^ 2) = Real.exp (-((N : ℝ) * ‖z‖ ^ 2)) by
              congr 1; ring]
          rw [mul_comm (∑ i ∈ Finset.range N, _), ← series_rep_of_incomplete hN_pos hz_pos]
          field_simp [hN_real.ne', Real.pi_ne_zero]
        rw [hsum_eq, show φ z / (2 * Real.pi) = φ z * ((1 / Real.pi) * (1 / 2)) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hQ_half z hz1 hz2) (by positivity)) (hφ_nn z)
    have hlow_int : c_low ≤
        ∫ z : ℂ, φ z * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2) := by
      have hint_low : Integrable (fun z : ℂ ↦ φ z / (2 * Real.pi)) :=
        (hφ_cont.integrable_of_hasCompactSupport hφ_cs).div_const _
      calc c_low = ∫ z : ℂ, φ z / (2 * Real.pi) := by
            dsimp [c_low, I₀]; rw [integral_div]; ring
        _ ≤ ∫ z : ℂ, φ z * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2) :=
            integral_mono hint_low hint_real hpoint
    exact (hlow_int.trans_eq hre_eq.symm).trans
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hext_bd :
      ‖Complex.ofReal (Nat.descFactorial N 1 : ℝ)⁻¹ *
          condGinibreOuterSumExp N (overcrowdingCount (1 / 2) N) 1 (4 / 5) f -
        ginibreSubsetExp N 1 f‖ ≤ c_low / 4 := by
    have h1 := hext N hN_ext
    have hlog_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_real)
      have h2 : Real.log (Real.sqrt (N : ℝ)) = (1 / 2) * Real.log (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hN_real]
      linarith [Real.sqrt_pos.mpr hN_real]
    have hN_err' : (8 * C_ext / c_low) ^ 2 ≤ (N : ℝ) :=
      ceil_add_le_nat (by dsimp [N_err] at hN_err; omega)
    have hrt : 8 * C_ext / c_low ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hN_err'
    have hC_bd : C_ext * (Real.log (N : ℝ) / (N : ℝ)) ≤ c_low / 4 := by
      calc C_ext * (Real.log (N : ℝ) / (N : ℝ))
          ≤ C_ext * ((2 * Real.sqrt (N : ℝ)) / (N : ℝ)) := by gcongr
        _ = (2 * C_ext) / Real.sqrt (N : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hN_real).ne']
            rw [Real.sq_sqrt hN_real.le]
        _ ≤ (2 * C_ext) / (8 * C_ext / c_low) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hrt
        _ = c_low / 4 := by field_simp [hC_ext.ne', hc_low.ne']; ring
    exact h1.trans hC_bd
  set m : ℕ := overcrowdingCount (1 / 2) N
  have hm_pos : 0 < m := by
    dsimp [m]; rw [overcrowdingCount_def]; apply Nat.floor_pos.mpr
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le_half : (m : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
  have hratio_ge : 1 ≤ (N : ℝ) / (m : ℝ) - 1 := by
    have h2m : 2 * (m : ℝ) ≤ (N : ℝ) := by linarith
    have h2 : 2 ≤ (N : ℝ) / (m : ℝ) := (le_div_iff₀ hm_real).mpr h2m
    linarith
  set E_N := Complex.ofReal (Nat.descFactorial N 1 : ℝ)⁻¹ *
    condGinibreOuterSumExp N m 1 (4 / 5) f
  set G_N := ginibreSubsetExp N 1 f
  have hE_ge : 3 * c_low / 4 ≤ ‖E_N‖ := by
    have h1 : ‖G_N‖ ≤ ‖E_N‖ + ‖E_N - G_N‖ := by
      calc ‖G_N‖ = ‖E_N - (E_N - G_N)‖ := by ring_nf
        _ ≤ ‖E_N‖ + ‖E_N - G_N‖ := norm_sub_le _ _
    linarith
  have hdecomp : condGinibreOuterSubsetExp N m 1 (4 / 5) f - G_N =
      Complex.ofReal ((N : ℝ) / (m : ℝ) - 1) * E_N + (E_N - G_N) := by
    rw [condGinibreOuterSubsetExp_def]
    dsimp only [E_N]
    rw [Nat.descFactorial_one, Nat.descFactorial_one]
    have hcoeff : ((N : ℝ) / (m : ℝ) - 1) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ = (m : ℝ)⁻¹ := by
      field_simp [hN_real.ne', hm_real.ne']; ring
    calc Complex.ofReal (m : ℝ)⁻¹ * condGinibreOuterSumExp N m 1 (4 / 5) f - G_N
        = Complex.ofReal (((N : ℝ) / (m : ℝ) - 1) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹) *
            condGinibreOuterSumExp N m 1 (4 / 5) f - G_N := by rw [hcoeff]
      _ = _ := by rw [Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hterm_ge : 3 * c_low / 4 ≤ ‖Complex.ofReal ((N : ℝ) / (m : ℝ) - 1) * E_N‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc 3 * c_low / 4 = 1 * (3 * c_low / 4) := (one_mul _).symm
      _ ≤ ((N : ℝ) / (m : ℝ) - 1) * ‖E_N‖ :=
          mul_le_mul hratio_ge hE_ge (by positivity) (by linarith)
  have htri : ‖Complex.ofReal ((N : ℝ) / (m : ℝ) - 1) * E_N‖ ≤
      ‖condGinibreOuterSubsetExp N m 1 (4 / 5) f - G_N‖ + ‖E_N - G_N‖ := by
    calc ‖Complex.ofReal ((N : ℝ) / (m : ℝ) - 1) * E_N‖
        = ‖(condGinibreOuterSubsetExp N m 1 (4 / 5) f - G_N) - (E_N - G_N)‖ := by
          rw [hdecomp]; ring_nf
      _ ≤ ‖condGinibreOuterSubsetExp N m 1 (4 / 5) f - G_N‖ + ‖E_N - G_N‖ := norm_sub_le _ _
  linarith

private lemma interior_Q_ge_half {N M : ℕ} (hM_pos : 0 < M) (hM_le_N : (M : ℝ) ≤ (N : ℝ))
    (hM_ge_half : (1 / 2 : ℝ) * (N : ℝ) ≤ (M : ℝ)) (hM2 : 2 ≤ M) {C_g A_g ψ8 : ℝ}
    (hC_g : 0 < C_g) (hψ8 : 0 < ψ8) (hMAg : A_g ≤ (M : ℝ))
    (hlog_le : Real.log (2 * (1 + 2 * C_g)) / ψ8 ≤ (M : ℝ))
    (hψ8_eq : ψ8 = (1 / 8 : ℝ) - 1 - Real.log (1 / 8 : ℝ))
    (hgam : ∀ {a lam : ℝ}, A_g ≤ a → lam ∈ Ioo 0 1 → 1 / 64 ≤ lam → 1 ≤ (1 - lam) * Real.sqrt a →
      |(1 - Real.regularizedUpperGamma a (lam * a)) -
        Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)| ≤
        C_g * (Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)) *
          (1 / a + 1 / (a * (1 - lam) ^ 2))) :
    ∀ z : ℂ, 5 / 32 ≤ ‖z‖ → ‖z‖ ≤ 7 / 32 →
      1 / 2 ≤ Real.regularizedUpperGamma (M : ℝ) ((N : ℝ) * ‖z‖ ^ 2) := by
  intro z hz1 hz2
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  set lam : ℝ := (N : ℝ) * ‖z‖ ^ 2 / (M : ℝ)
  have hlam_lo : 1 / 64 ≤ lam := by
    have h1 : (1 / 64 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
    have hNM : 1 ≤ (N : ℝ) / (M : ℝ) := (one_le_div hM_real).mpr hM_le_N
    dsimp [lam]
    calc (1 / 64 : ℝ) = (1 / 64) * 1 := (mul_one _).symm
      _ ≤ ‖z‖ ^ 2 * ((N : ℝ) / (M : ℝ)) := mul_le_mul h1 hNM zero_le_one (sq_nonneg _)
      _ = (N : ℝ) * ‖z‖ ^ 2 / (M : ℝ) := by ring
  have hlam_hi : lam ≤ 1 / 8 := by
    have hnorm_sq : ‖z‖ ^ 2 ≤ 49 / 1024 := by nlinarith
    have hNM : (N : ℝ) / (M : ℝ) ≤ 2 := (div_le_iff₀ hM_real).mpr (by linarith)
    dsimp [lam]
    calc (N : ℝ) * ‖z‖ ^ 2 / (M : ℝ) = ‖z‖ ^ 2 * ((N : ℝ) / (M : ℝ)) := by ring
      _ ≤ (49 / 1024 : ℝ) * 2 := by gcongr
      _ ≤ 1 / 8 := by norm_num
  have hlam_oo : lam ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have h1lam : 7 / 8 ≤ 1 - lam := by linarith
  have hprod : 1 ≤ (1 - lam) * Real.sqrt (M : ℝ) := by
    have hrt : (8 / 7 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    calc (1 : ℝ) = (7 / 8) * (8 / 7) := by norm_num
      _ ≤ (1 - lam) * Real.sqrt (M : ℝ) := by gcongr
  have hbd := hgam hMAg hlam_oo (by linarith) hprod
  rw [show lam * (M : ℝ) = (N : ℝ) * ‖z‖ ^ 2 by dsimp [lam]; field_simp [hM_real.ne']] at hbd
  have hM_le :
      Real.exp (-(M : ℝ) * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt (M : ℝ)) ≤
        Real.exp (-ψ8 * (M : ℝ)) := by
    have hden : 1 ≤ Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt (M : ℝ) := by
      have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) :=
        Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
      nlinarith [mul_le_mul h2pi hprod zero_le_one (by positivity)]
    have hψ_mono : ψ8 ≤ lam - 1 - Real.log lam := by
      have h1 : Real.log (lam / (1 / 8 : ℝ)) ≤ lam / (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hlam_oo.1.ne' (by norm_num)] at h1
      have hdiv_ge : (1 / 8 : ℝ) - lam ≤ ((1 / 8 : ℝ) - lam) / (1 / 8 : ℝ) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith [sub_nonneg.mpr hlam_hi]
      have hlin : lam / (1 / 8 : ℝ) - 1 = -(((1 / 8 : ℝ) - lam) / (1 / 8 : ℝ)) := by
        field_simp; ring
      rw [hψ8_eq]; linarith
    exact (div_le_self (Real.exp_nonneg _) hden).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hη_le : 1 / (M : ℝ) + 1 / ((M : ℝ) * (1 - lam) ^ 2) ≤ 2 := by
    have h1 : 1 / (M : ℝ) ≤ 1 := (div_le_one hM_real).mpr (Nat.one_le_cast.mpr hM_pos)
    have h2 : 1 ≤ (M : ℝ) * (1 - lam) ^ 2 := by
      have hsq : 1 ≤ ((1 - lam) * Real.sqrt (M : ℝ)) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hM_real.le] at hsq; linarith
    linarith [(div_le_one (by positivity : 0 < (M : ℝ) * (1 - lam) ^ 2)).mpr h2]
  have h1Q : 1 - Real.regularizedUpperGamma (M : ℝ) ((N : ℝ) * ‖z‖ ^ 2) ≤ 1 / 2 := by
    have hlog : Real.log (2 * (1 + 2 * C_g)) ≤ ψ8 * (M : ℝ) :=
      ((div_le_iff₀ hψ8).mp hlog_le).trans_eq (mul_comm _ _)
    have hexp_le : (1 + 2 * C_g) * Real.exp (-ψ8 * (M : ℝ)) ≤ 1 / 2 := by
      have h2c : 2 * (1 + 2 * C_g) ≤ Real.exp (ψ8 * (M : ℝ)) :=
        (Real.log_le_iff_le_exp (by positivity)).mp hlog
      have hexp_ne : Real.exp (ψ8 * (M : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      rw [show Real.exp (-ψ8 * (M : ℝ)) = (Real.exp (ψ8 * (M : ℝ)))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring]
      calc (1 + 2 * C_g) * (Real.exp (ψ8 * (M : ℝ)))⁻¹
          = (1 / 2) * (2 * (1 + 2 * C_g)) * (Real.exp (ψ8 * (M : ℝ)))⁻¹ := by ring
        _ ≤ (1 / 2) * Real.exp (ψ8 * (M : ℝ)) * (Real.exp (ψ8 * (M : ℝ)))⁻¹ := by gcongr
        _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hexp_ne, mul_one]
    have hbd2 := (abs_le.mp hbd).2
    set M_a := Real.exp (-(M : ℝ) * (lam - 1 - Real.log lam)) /
      (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt (M : ℝ))
    have hMa_nn : 0 ≤ M_a := by positivity
    calc 1 - Real.regularizedUpperGamma (M : ℝ) ((N : ℝ) * ‖z‖ ^ 2)
        ≤ M_a * (1 + C_g * (1 / (M : ℝ) + 1 / ((M : ℝ) * (1 - lam) ^ 2))) := by
          dsimp [M_a]; linarith
      _ ≤ Real.exp (-ψ8 * (M : ℝ)) * (1 + 2 * C_g) := by
          refine mul_le_mul hM_le ?_ (by positivity) (Real.exp_nonneg _)
          have hCη : C_g * (1 / (M : ℝ) + 1 / ((M : ℝ) * (1 - lam) ^ 2)) ≤ C_g * 2 :=
            mul_le_mul_of_nonneg_left hη_le hC_g.le
          linarith
      _ = (1 + 2 * C_g) * Real.exp (-ψ8 * (M : ℝ)) := mul_comm _ _
      _ ≤ 1 / 2 := hexp_le
  linarith

private lemma interior_Y_ge {N m : ℕ} (hN_pos : 0 < N) (hm_lt : m < N)
    (hM_ge_half : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - m : ℕ) : ℝ))
    {φ : ℂ → ℝ} (hφ_nn : ∀ z : ℂ, 0 ≤ φ z) (hφ_cont : Continuous φ)
    (hφ_cs : HasCompactSupport φ)
    (hφ_supp : ∀ z : ℂ, φ z ≠ 0 → 5 / 32 ≤ ‖z‖ ∧ ‖z‖ ≤ 7 / 32)
    (hf_bound : ∃ M_f, ∀ x : Fin 1 → ℂ, ‖Complex.ofReal (φ (x 0))‖ ≤ M_f)
    (hf_meas : Measurable (fun x : Fin 1 → ℂ ↦ Complex.ofReal (φ (x 0))))
    (hQ_half : ∀ z : ℂ, 5 / 32 ≤ ‖z‖ → ‖z‖ ≤ 7 / 32 →
      1 / 2 ≤ Real.regularizedUpperGamma ((N - m : ℕ) : ℝ) ((N : ℝ) * ‖z‖ ^ 2)) :
    (1 / (2 * Real.pi)) * (∫ z : ℂ, φ z) ≤
      ‖scaledGinibreSubsetExp (N - m) 1
        (Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ)))
        (fun x : Fin 1 → ℂ ↦ Complex.ofReal (φ (x 0)))‖ := by
  have hM_pos : 0 < N - m := Nat.sub_pos_of_lt hm_lt
  have hM_real : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr hM_pos
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_real_eq : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm_lt.le
  have hM_le_N : ((N - m : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N m)
  have hα_pos : 0 < Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ)) := by
    rw [← hM_real_eq]; exact Real.sqrt_pos.mpr (div_pos hM_real hN_real)
  rw [scaledGinibreSubsetExp_eq_detSubsetExpectation hM_pos hM_pos hα_pos hf_meas hf_bound,
    detSubsetExpectation_def, detSumExpectation_def, Nat.descFactorial_one,
    ← MeasureTheory.volume_pi]
  have hdet_eq : ∀ x : Fin 1 → ℂ,
      Complex.ofReal (φ (x 0)) *
          detCorrelation
            (scaledGinibreKernel (N - m) (Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ)))) x =
        Complex.ofReal
          (φ (x 0) * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2) := by
    intro x
    rw [detCorrelation_def, detKernelMatrix_def, Matrix.det_fin_one, Matrix.of_apply,
      scaledGinibreKernel_eq_sum_ginibreBasis hN_pos hm_lt]
    have hsum : (∑ j ∈ Finset.range (N - m),
        ginibreBasis N j (x 0) * starRingEnd ℂ (ginibreBasis N j (x 0))) =
        Complex.ofReal (∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, ← Complex.ofReal_mul]
  simp_rw [hdet_eq]
  have hint_real : Integrable (fun z : ℂ ↦
      φ z * (((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2)) := by
    refine (hφ_cont.integrable_of_hasCompactSupport hφ_cs |>.bdd_mul (c := 2 / Real.pi) ?_
      (Filter.Eventually.of_forall fun z ↦ ?_)).congr
      (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
    · refine Measurable.aestronglyMeasurable ?_
      refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact ((continuous_ginibreBasis N j).norm.pow 2).measurable
    · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hM_real.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      have hsum_le : ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2 ≤ (N : ℝ) / Real.pi := by
        have hsub : ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2 ≤
            ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N m))
            fun _ _ _ ↦ sq_nonneg _
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ‖ginibreBasis N j z‖ ^ 2) N] at hsub
        exact hsub.trans (sum_norm_sq_ginibreBasis_le Finset.univ z)
      have hNM : ((N - m : ℕ) : ℝ)⁻¹ * (N : ℝ) ≤ 2 := by
        rw [inv_mul_eq_div, div_le_iff₀ hM_real]; linarith
      calc ((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2
          ≤ ((N - m : ℕ) : ℝ)⁻¹ * ((N : ℝ) / Real.pi) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_real.le)
        _ = (((N - m : ℕ) : ℝ)⁻¹ * (N : ℝ)) / Real.pi := by ring
        _ ≤ 2 / Real.pi := div_le_div_of_nonneg_right hNM Real.pi_pos.le
  have hre_eq : (Complex.ofReal ((N - m : ℕ) : ℝ)⁻¹ * ∫ x : Fin 1 → ℂ,
      Complex.ofReal
        (φ (x 0) * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2)).re =
      ∫ z : ℂ,
        φ z * (((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2) := by
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
    have hfun_eq : (fun x : Fin 1 → ℂ ↦
        φ (x 0) * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2) =
        (fun z : ℂ ↦ φ z * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2) ∘
          (MeasurableEquiv.funUnique (Fin 1) ℂ) := rfl
    have hint_x : Integrable (fun x : Fin 1 → ℂ ↦
        φ (x 0) * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2) := by
      rw [hfun_eq]
      refine hmp.integrable_comp_of_integrable ?_
      have hconst := hint_real.const_mul ((N - m : ℕ) : ℝ)
      refine hconst.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      field_simp [hM_real.ne']
    have h_int_eq : (∫ x : Fin 1 → ℂ,
        Complex.ofReal (φ (x 0) * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2)) =
        Complex.ofReal (∫ x : Fin 1 → ℂ,
          φ (x 0) * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_x
    have h_int_eq2 : (∫ x : Fin 1 → ℂ,
        φ (x 0) * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j (x 0)‖ ^ 2) =
        ∫ z : ℂ, φ z * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2 :=
      hmp.integral_comp' (fun z : ℂ ↦ φ z * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      h_int_eq, Complex.ofReal_re, h_int_eq2, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  have hpoint : ∀ z : ℂ,
      φ z / (2 * Real.pi) ≤
        φ z * (((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2) := by
    intro z
    by_cases hz0 : φ z = 0
    · simp [hz0]
    · obtain ⟨hz1, hz2⟩ := hφ_supp z hz0
      have hz_pos : 0 < (N : ℝ) * ‖z‖ ^ 2 := by positivity
      have hsum_eq : ((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2 =
          ((N : ℝ) / ((N - m : ℕ) : ℝ)) * (1 / Real.pi) *
            Real.regularizedUpperGamma ((N - m : ℕ) : ℝ) ((N : ℝ) * ‖z‖ ^ 2) := by
        simp_rw [norm_sq_ginibreBasis, ← Finset.mul_sum, ← Finset.sum_mul,
          show Real.exp (-(N : ℝ) * ‖z‖ ^ 2) = Real.exp (-((N : ℝ) * ‖z‖ ^ 2)) by
            congr 1; ring]
        rw [mul_comm (∑ i ∈ Finset.range (N - m), _), ← series_rep_of_incomplete hM_pos hz_pos]
        field_simp [hM_real.ne', hN_real.ne', Real.pi_ne_zero]
      have hNM_ge : 1 ≤ (N : ℝ) / ((N - m : ℕ) : ℝ) := (one_le_div hM_real).mpr hM_le_N
      have hQ := hQ_half z hz1 hz2
      have hlow_term : 1 / (2 * Real.pi) ≤
          ((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2 := by
        rw [hsum_eq]
        calc 1 / (2 * Real.pi) = 1 * (1 / Real.pi) * (1 / 2) := by ring
          _ ≤ ((N : ℝ) / ((N - m : ℕ) : ℝ)) * (1 / Real.pi) *
                Real.regularizedUpperGamma ((N - m : ℕ) : ℝ) ((N : ℝ) * ‖z‖ ^ 2) := by
              gcongr
      rw [show φ z / (2 * Real.pi) = φ z * (1 / (2 * Real.pi)) by ring]
      exact mul_le_mul_of_nonneg_left hlow_term (hφ_nn z)
  have hlow_int : (1 / (2 * Real.pi)) * (∫ z : ℂ, φ z) ≤
      ∫ z : ℂ,
        φ z * (((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2) := by
    have hint_low : Integrable (fun z : ℂ ↦ φ z / (2 * Real.pi)) :=
      (hφ_cont.integrable_of_hasCompactSupport hφ_cs).div_const _
    calc (1 / (2 * Real.pi)) * (∫ z : ℂ, φ z) = ∫ z : ℂ, φ z / (2 * Real.pi) := by
          rw [integral_div]; ring
      _ ≤ ∫ z : ℂ,
            φ z * (((N - m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2) :=
          integral_mono hint_low hint_real hpoint
  exact (hlow_int.trans_eq hre_eq.symm).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Explicit witness refuting the literal `binom(N, k)⁻¹` normalization in `Ginibre regions`
(Part 1, `GinibreOvercrowdingRMTA2.tex`, line 507) against the true
`((N - N_c).descFactorial k)⁻¹` (`= (k! * binom(N - N_c, k))⁻¹`) inner normalization: at `k = 1`
(where `(N.descFactorial 1)⁻¹ = binom(N, 1)⁻¹ = N⁻¹`), `c = 1 / 2`, `R = 4 / 5`, with the radial
annulus bump `φ(z) = max 0 (1 / 32 - |‖z‖ - 3 / 16|)` supported in `{‖z‖ < 4 / 5}`,
`(N.descFactorial 1 : ℝ)⁻¹ * condGinibreInnerSumExp N N_c 1 R f` stays uniformly separated from
`scaledGinibreSubsetExp (N - N_c) 1 √((N - N_c) / N) f` as `N → ∞`. -/
theorem ginibre_regions_interior_normalization_counterexample :
    ∃ (f : (Fin 1 → ℂ) → ℂ),
      (∃ M_f, ∀ x, ‖f x‖ ≤ M_f) ∧
      (∃ L : NNReal, LipschitzWith L f) ∧
      HasCompactSupport f ∧
      tsupport f ⊆ {x : Fin 1 → ℂ | ∀ a : Fin 1, ‖x a‖ < 4 / 5} ∧
      ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        δ ≤ ‖Complex.ofReal (Nat.descFactorial N 1 : ℝ)⁻¹ *
            condGinibreInnerSumExp N (overcrowdingCount (1 / 2) N) 1 (4 / 5) f -
          scaledGinibreSubsetExp (N - overcrowdingCount (1 / 2) N) 1
            (Real.sqrt (((N : ℝ) - (overcrowdingCount (1 / 2) N : ℝ)) / (N : ℝ))) f‖ := by
  let φ : ℂ → ℝ := fun z ↦ max 0 (1 / 32 - |‖z‖ - 3 / 16|)
  let f : (Fin 1 → ℂ) → ℂ := fun x ↦ Complex.ofReal (φ (x 0))
  have hφ_nn : ∀ z : ℂ, 0 ≤ φ z := fun z ↦ le_max_left _ _
  have hφ_le : ∀ z : ℂ, φ z ≤ 1 / 32 := fun z ↦
    max_le (by norm_num) (by linarith [abs_nonneg (‖z‖ - 3 / 16)])
  have hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f := ⟨1 / 32, fun x ↦ by
    dsimp [f]; rw [Complex.norm_real, Real.norm_of_nonneg (hφ_nn _)]; exact hφ_le _⟩
  have hf_lip : ∃ L : NNReal, LipschitzWith L f := by
    refine ⟨1, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖Complex.ofReal (φ (x 0)) - Complex.ofReal (φ (y 0))‖ ≤ ‖x - y‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb.le, sub_zero, abs_of_nonneg ha]
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha.le, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp [ha.le, hb.le]
    have hstep1 : |φ (x 0) - φ (y 0)| ≤ |‖x 0‖ - ‖y 0‖| := by
      refine (hmax_lip _ _).trans ?_
      rw [show (1 / 32 - |‖x 0‖ - 3 / 16|) - (1 / 32 - |‖y 0‖ - 3 / 16|) =
          |‖y 0‖ - 3 / 16| - |‖x 0‖ - 3 / 16| by ring]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq
        (by rw [show (‖y 0‖ - 3 / 16) - (‖x 0‖ - 3 / 16) = -(‖x 0‖ - ‖y 0‖) by ring, abs_neg])
    exact hstep1.trans ((abs_norm_sub_norm_le (x 0) (y 0)).trans (norm_le_pi_norm (x - y) 0))
  have hφ_supp : ∀ z : ℂ, φ z ≠ 0 → 5 / 32 ≤ ‖z‖ ∧ ‖z‖ ≤ 7 / 32 := fun z hz ↦ by
    have hpos : 0 < 1 / 32 - |‖z‖ - 3 / 16| := by
      by_contra hle; apply hz; exact max_eq_left (not_lt.mp hle)
    obtain ⟨h1, h2⟩ := abs_lt.mp (by linarith : |‖z‖ - 3 / 16| < 1 / 32)
    exact ⟨by linarith, by linarith⟩
  have hf_supp_ball : Function.support f ⊆ Metric.closedBall (0 : Fin 1 → ℂ) (7 / 32) := by
    intro x hx
    have hnorm := hφ_supp (x 0) (by simpa [f, Function.mem_support] using hx)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro a; rw [Fin.eq_zero a]; exact hnorm.2
  have hf_cs : HasCompactSupport f :=
    (isCompact_closedBall (0 : Fin 1 → ℂ) (7 / 32)).of_isClosed_subset (isClosed_tsupport f)
      (closure_minimal hf_supp_ball Metric.isClosed_closedBall)
  have hf_supp : tsupport f ⊆ {x : Fin 1 → ℂ | ∀ a : Fin 1, ‖x a‖ < 4 / 5} := by
    have hsub : tsupport f ⊆ Metric.closedBall (0 : Fin 1 → ℂ) (7 / 32) :=
      closure_minimal hf_supp_ball Metric.isClosed_closedBall
    intro x hx a
    have hmem := hsub hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hmem
    linarith [hmem a]
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_cs : HasCompactSupport φ := by
    have hsub : Function.support φ ⊆ Metric.closedBall (0 : ℂ) (7 / 32) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hφ_supp z hz).2
    exact (isCompact_closedBall (0 : ℂ) (7 / 32)).of_isClosed_subset (isClosed_tsupport φ)
      (closure_minimal hsub Metric.isClosed_closedBall)
  have hφ_pos : 0 < ∫ z : ℂ, φ z := by
    refine hφ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφ_cs hφ_nn
      (x := (3 / 16 : ℂ)) ?_
    dsimp [φ]
    rw [show (3 / 16 : ℂ) = Complex.ofReal (3 / 16) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  set I₀ : ℝ := ∫ z : ℂ, φ z
  set c_low : ℝ := (1 / (2 * Real.pi)) * I₀
  have hc_low : 0 < c_low := by positivity
  obtain ⟨C_g, hC_g, A_g, hA_g, hgam⟩ :=
    incomplete_gamma_lower_asymp (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num : (1 / 64 : ℝ) < 1)
  set ψ8 : ℝ := (1 / 8 : ℝ) - 1 - Real.log (1 / 8 : ℝ)
  have hψ8 : 0 < ψ8 := by
    have hlog_ne : Real.log (1 / 8 : ℝ) ≠ 0 :=
      Real.log_ne_zero.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (by norm_num)] at hlt
    dsimp [ψ8]; linarith
  obtain ⟨C_int, hC_int, N_int, hint⟩ :=
    ginibre_regions_interior (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
      (by norm_num : 1 - (4 / 5 : ℝ) ^ 2 < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      1 f hf_bound hf_lip hf_cs hf_supp
  set N_Ag : ℕ := 2 * Nat.ceil A_g + 4
  set N_psi : ℕ := 2 * Nat.ceil (Real.log (2 * (1 + 2 * C_g)) / ψ8) + 4
  set N_err : ℕ := Nat.ceil ((16 * C_int / c_low) ^ 2) + 4
  refine ⟨f, hf_bound, hf_lip, hf_cs, hf_supp, c_low / 8, by positivity,
    max N_int (max N_Ag (max N_psi N_err)), fun N hN ↦ ?_⟩
  have hN_int : N_int ≤ N := (le_max_left _ _).trans hN
  have hN_Ag : N_Ag ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_psi : N_psi ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_err : N_err ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN4 : 4 ≤ N := by dsimp [N_Ag] at hN_Ag; omega
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set m : ℕ := overcrowdingCount (1 / 2) N
  have hm_le : m ≤ N := overcrowdingCount_le_of_le_one (by norm_num) N
  have hm_fl : (m : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
  have hm_ge_qtr : (1 / 4 : ℝ) * (N : ℝ) ≤ (m : ℝ) := by
    have hlt : (1 / 2 : ℝ) * (N : ℝ) - 1 < (m : ℝ) := by
      dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  set M : ℕ := N - m
  have hM_real_eq : (M : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
  have hM_ge_half : (1 / 2 : ℝ) * (N : ℝ) ≤ (M : ℝ) := by linarith
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N m)
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    exact Nat.cast_le.mp this
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hm_lt : m < N := by omega
  have hQ_half : ∀ z : ℂ, 5 / 32 ≤ ‖z‖ → ‖z‖ ≤ 7 / 32 →
      1 / 2 ≤ Real.regularizedUpperGamma (M : ℝ) ((N : ℝ) * ‖z‖ ^ 2) := by
    have hMAg : A_g ≤ (M : ℝ) := by
      have h1 : A_g ≤ (Nat.ceil A_g : ℝ) := Nat.le_ceil A_g
      have h2 : (2 * Nat.ceil A_g : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show 2 * Nat.ceil A_g ≤ N by dsimp [N_Ag] at hN_Ag; omega)
      linarith
    have hlog_le : Real.log (2 * (1 + 2 * C_g)) / ψ8 ≤ (M : ℝ) := by
      have hceil := Nat.le_ceil (Real.log (2 * (1 + 2 * C_g)) / ψ8)
      have h2 : (2 * Nat.ceil (Real.log (2 * (1 + 2 * C_g)) / ψ8) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show 2 * Nat.ceil (Real.log (2 * (1 + 2 * C_g)) / ψ8) ≤ N by
          dsimp [N_psi] at hN_psi; omega)
      linarith
    exact interior_Q_ge_half hM_pos hM_le_N hM_ge_half hM2 hC_g hψ8 hMAg hlog_le rfl hgam
  set α : ℝ := Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))
  set Y_N := scaledGinibreSubsetExp M 1 α f
  have hf_meas : Measurable f := hf_lip.choose_spec.continuous.measurable
  have hY_ge : c_low ≤ ‖Y_N‖ :=
    interior_Y_ge hN_pos hm_lt hM_ge_half hφ_nn hφ_cont hφ_cs hφ_supp hf_bound hf_meas hQ_half
  set I_N := condGinibreInnerSubsetExp N m 1 (4 / 5) f
  have hint_bd : ‖I_N - Y_N‖ ≤ c_low / 8 := by
    have h1 := hint N hN_int
    have hlog_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_real)
      have h2 : Real.log (Real.sqrt (N : ℝ)) = (1 / 2) * Real.log (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hN_real]
      linarith [Real.sqrt_pos.mpr hN_real]
    have hN_err' : (16 * C_int / c_low) ^ 2 ≤ (N : ℝ) :=
      ceil_add_le_nat (by dsimp [N_err] at hN_err; omega)
    have hrt : 16 * C_int / c_low ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hN_err'
    have hC_bd : C_int * (Real.log (N : ℝ) / (N : ℝ)) ≤ c_low / 8 := by
      calc C_int * (Real.log (N : ℝ) / (N : ℝ))
          ≤ C_int * ((2 * Real.sqrt (N : ℝ)) / (N : ℝ)) := by gcongr
        _ = (2 * C_int) / Real.sqrt (N : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hN_real).ne']
            rw [Real.sq_sqrt hN_real.le]
        _ ≤ (2 * C_int) / (16 * C_int / c_low) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hrt
        _ = c_low / 8 := by field_simp [hC_int.ne', hc_low.ne']; ring
    exact h1.trans hC_bd
  set E_N := Complex.ofReal (Nat.descFactorial N 1 : ℝ)⁻¹ * condGinibreInnerSumExp N m 1 (4 / 5) f
  have hE_eq : E_N = Complex.ofReal ((M : ℝ) / (N : ℝ)) * I_N := by
    dsimp only [E_N, I_N, M]
    rw [condGinibreInnerSubsetExp_def, Nat.descFactorial_one, Nat.descFactorial_one, ← mul_assoc,
      ← Complex.ofReal_mul]
    congr 2
    have hNm_ne : ((N - m : ℕ) : ℝ) ≠ 0 := hM_real.ne'
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hNm_ne, one_mul]
  have hdecomp : E_N - Y_N =
      Complex.ofReal (-((m : ℝ) / (N : ℝ))) * Y_N +
        Complex.ofReal ((M : ℝ) / (N : ℝ)) * (I_N - Y_N) := by
    rw [hE_eq]
    have hmM : ((M : ℝ) / (N : ℝ)) - 1 = -((m : ℝ) / (N : ℝ)) := by
      rw [hM_real_eq]; field_simp [hN_real.ne']; ring
    calc Complex.ofReal ((M : ℝ) / (N : ℝ)) * I_N - Y_N
        = Complex.ofReal ((M : ℝ) / (N : ℝ) - 1) * Y_N +
            Complex.ofReal ((M : ℝ) / (N : ℝ)) * (I_N - Y_N) := by
          rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
      _ = _ := by rw [hmM]
  have hterm1 : c_low / 4 ≤ ‖Complex.ofReal (-((m : ℝ) / (N : ℝ))) * Y_N‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg m) hN_real.le)]
    have hmN : 1 / 4 ≤ (m : ℝ) / (N : ℝ) := (le_div_iff₀ hN_real).mpr hm_ge_qtr
    calc c_low / 4 = (1 / 4) * c_low := by ring
      _ ≤ ((m : ℝ) / (N : ℝ)) * ‖Y_N‖ := mul_le_mul hmN hY_ge hc_low.le (by positivity)
  have hterm2 : ‖Complex.ofReal ((M : ℝ) / (N : ℝ)) * (I_N - Y_N)‖ ≤ c_low / 8 := by
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hM_real.le hN_real.le)]
    have hMN1 : (M : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real).mpr hM_le_N
    calc ((M : ℝ) / (N : ℝ)) * ‖I_N - Y_N‖ ≤ 1 * (c_low / 8) :=
          mul_le_mul hMN1 hint_bd (norm_nonneg _) zero_le_one
      _ = c_low / 8 := one_mul _
  have htri : ‖Complex.ofReal (-((m : ℝ) / (N : ℝ))) * Y_N‖ ≤
      ‖E_N - Y_N‖ + ‖Complex.ofReal ((M : ℝ) / (N : ℝ)) * (I_N - Y_N)‖ := by
    calc ‖Complex.ofReal (-((m : ℝ) / (N : ℝ))) * Y_N‖
        = ‖(E_N - Y_N) - Complex.ofReal ((M : ℝ) / (N : ℝ)) * (I_N - Y_N)‖ := by
          rw [hdecomp]; ring_nf
      _ ≤ ‖E_N - Y_N‖ + ‖Complex.ofReal ((M : ℝ) / (N : ℝ)) * (I_N - Y_N)‖ := norm_sub_le _ _
  linarith

end

end Papers.arxiv_2511_12654
