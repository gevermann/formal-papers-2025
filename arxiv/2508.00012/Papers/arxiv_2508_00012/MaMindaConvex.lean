module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Bohr
   inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings",
   arXiv:2508.00012, https://arxiv.org/abs/2508.00012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00012.Janowski

import Mathlib.Analysis.Complex.TaylorSeries
import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Sharp Harmonic Bohr Inequalities for Ma–Minda Convex Subordination (Section 3)

Section 3.1 of Ahamed–Rahman (`arXiv:2508.00012`, L508–715): sharp Bohr radius `r_{k,Φ}` for
sense-preserving $K$-QC harmonic mappings $F = f + \overline{g}$ on `Metric.ball 0 1` with
`f ≺ h ∈ IsMaMindaConvex Φ`, plus Janowski, order-`α`, and classical convex corollaries.
Repairs: (1) L622 omits `(n!)⁻¹` and misprints `m = 0..n-2` (`Finset.Icc 2 n`); (2) L665 misprints
`z/(1-z)` as `z/(1-z)^2`, L673 misprints `d(h(0), ∂h(𝔻))`; (3) Case I never holds.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_00012

private lemma bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg_mc {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (him : ∀ n : ℕ, 1 ≤ n → (taylorCoeffZero f n).im = 0)
    (hre : ∀ n : ℕ, 1 ≤ n → 0 ≤ (taylorCoeffZero f n).re)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : bohrTailSum f 1 r = (f r).re := by
  have hs : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * (r : ℂ) ^ (n + 1)) (f r) := by
    simpa [Finset.sum_range_one, taylorCoeffZero_zero, hf0] using
      (hasSum_nat_add_iff' (f := fun n : ℕ ↦ taylorCoeffZero f n * (r : ℂ) ^ n) 1).mpr
        (hasSum_taylorCoeffZero_mul_pow hf (mem_ball_zero_iff.mpr <| by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, hr1⟩))
  have hn : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) (f r).re := by
    refine (Complex.reCLM.hasSum hs).congr_fun fun n ↦ ?_
    have hc : taylorCoeffZero f (n + 1) = ((taylorCoeffZero f (n + 1)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact him (n + 1) (Nat.succ_pos n))
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (hre (n + 1) (Nat.succ_pos n)),
      Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [bohrTailSum_apply, hn.tsum_eq]

private lemma harmonicBohrSum_extremal_eq_mc {K : ℝ} (hK : 1 ≤ K) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {lam : ℂ} (hlam : ‖lam‖ = 1) (r : ℝ) :
    harmonicBohrSum f (fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * f z) r =
      (2 * K / (K + 1)) * bohrTailSum f 1 r := by
  rw [harmonicBohrSum_apply, bohrTailSum_const_mul (c := (((K - 1) / (K + 1) : ℝ) : ℂ) * lam)
    one_pos hf 1 r, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), hlam, mul_one,
    ← show 1 + (K - 1) / (K + 1) = 2 * K / (K + 1) by field_simp [(by linarith : K + 1 ≠ 0)]; ring]
  ring

private lemma bohrTailSum_affineNormalize_mc {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hd0 : deriv φ 0 ≠ 0) (r : ℝ) :
    bohrTailSum φ 1 r = ‖deriv φ 0‖ * bohrTailSum (affineNormalize φ) 1 r := by
  have hadd : bohrTailSum (fun z ↦ φ 0 + deriv φ 0 * affineNormalize φ z) 1 r =
      bohrTailSum (fun z ↦ deriv φ 0 * affineNormalize φ z) 1 r := by
    simp only [bohrTailSum_apply, taylorCoeffZero_def]
    exact tsum_congr fun n ↦ by rw [iteratedDeriv_const_add (Nat.succ_pos n)]
  conv_lhs => rw [show φ = fun z ↦ φ 0 + deriv φ 0 * affineNormalize φ z from
    funext fun z ↦ by simp only [affineNormalize_apply]; field_simp [hd0]; ring]
  rw [hadd, bohrTailSum_const_mul one_pos
    (by rw [affineNormalize_def]; exact (hφ.sub_const (φ 0)).div_const (deriv φ 0)) 1 r]

private lemma isSchlicht_affineNormalize_of_injOn_mc {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) :
    IsSchlicht (affineNormalize φ) ∧ deriv φ 0 ≠ 0 := by
  have hd0 := TauCeti.deriv_ne_zero_of_injOn hφ isOpen_ball hφ_inj (mem_ball_self one_pos)
  exact ⟨isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨isNormalizedAnalytic_iff.mpr
    ⟨by rw [affineNormalize_def]; exact (hφ.sub_const (φ 0)).div_const (deriv φ 0),
      affineNormalize_zero φ, deriv_affineNormalize_zero one_pos hφ hd0⟩,
    fun z₁ hz₁ z₂ hz₂ h12 ↦ hφ_inj hz₁ hz₂ (by
      simp only [affineNormalize_apply, div_eq_div_iff hd0 hd0] at h12
      exact sub_left_inj.mp (mul_right_cancel₀ hd0 h12))⟩, hd0⟩

/-! ### Section 3.1: Background Ma–Minda Convex Lemmas (Lemmas 3.1, 3.2, 3.5) -/

/-- **Lemma 3.1 (convex part, Ma–Minda 1992):** existence, ODE, real coefficients, uniqueness. -/
theorem lemma_3_1_convex {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    IsMaMindaConvex Φ (maMindaConvexExtremal Φ) ∧ IsSchlicht (maMindaConvexExtremal Φ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (maMindaConvexExtremal Φ) z ≠ 0 ∧
        1 + z * deriv (deriv (maMindaConvexExtremal Φ)) z /
          deriv (maMindaConvexExtremal Φ) z = Φ z) ∧
      (∀ n : ℕ, (taylorCoeffZero (maMindaConvexExtremal Φ) n).im = 0) ∧
      (∀ {k : ℂ → ℂ}, IsNormalizedAnalytic k →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv k z ≠ 0) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * deriv (deriv k) z / deriv k z = Φ z) →
        Set.EqOn k (maMindaConvexExtremal Φ) (Metric.ball 0 1)) :=
  ⟨hΦ.isMaMindaConvex_maMindaConvexExtremal, hΦ.isSchlicht_maMindaConvexExtremal,
    fun _ hz ↦ ⟨hΦ.isMaMindaConvex_maMindaConvexExtremal.deriv_ne_zero hz,
      hΦ.one_add_mul_deriv_div_maMindaConvexExtremal hz⟩,
    hΦ.taylorCoeffZero_maMindaConvexExtremal_im_eq_zero,
    fun hk hk_ne heq ↦ hΦ.eqOn_maMindaConvexExtremal_of_eq hk hk_ne heq⟩

/-- **Lemma 3.2 (Ma–Minda 1992):** derivative subordination, growth/distortion, rotation
rigidity for `f ∈ IsMaMindaConvex Φ`. -/
theorem lemma_3_2 {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaConvex Φ f) :
    IsSubordinate (deriv f) (deriv (maMindaConvexExtremal Φ)) ∧
      (∀ ⦃r : ℝ⦄ ⦃z : ℂ⦄, r ∈ Set.Ioo (0 : ℝ) 1 → ‖z‖ = r →
        -(maMindaConvexExtremal Φ (-r)).re ≤ ‖f z‖ ∧ ‖f z‖ ≤ (maMindaConvexExtremal Φ r).re) ∧
      (∀ ⦃r : ℝ⦄ ⦃z : ℂ⦄, r ∈ Set.Ioo (0 : ℝ) 1 → ‖z‖ = r →
        (deriv (maMindaConvexExtremal Φ) (-r)).re ≤ ‖deriv f z‖ ∧
          ‖deriv f z‖ ≤ (deriv (maMindaConvexExtremal Φ) r).re) ∧
      ((∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ‖f z‖ = -(maMindaConvexExtremal Φ (-‖z‖)).re ∨
          ‖f z‖ = (maMindaConvexExtremal Φ ‖z‖).re) ↔
        ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
          maMindaConvexExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1)) ∧
      ((∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        ‖deriv f z‖ = (deriv (maMindaConvexExtremal Φ) (-‖z‖)).re ∨
          ‖deriv f z‖ = (deriv (maMindaConvexExtremal Φ) ‖z‖).re) ↔
        ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
          maMindaConvexExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1)) := by
  refine ⟨hf.deriv_isSubordinate_deriv_maMindaConvexExtremal hΦ,
    fun _ _ hr hz ↦ hf.norm_bounds hΦ hr.2 hz, fun _ _ hr hz ↦ hf.norm_deriv_bounds hΦ hr.2 hz,
    hf.norm_eq_iff_rotation hΦ,
    ⟨fun ⟨z, hz, heq⟩ ↦ hf.eqOn_rotation_of_norm_deriv_eq hΦ hz.1 hz.2 heq, fun ⟨θ, hθ⟩ ↦ ?_⟩⟩
  let z₀ : ℂ := (1 / 2 : ℝ) * Complex.exp ((-θ : ℝ) * I)
  have hz₀_n : ‖z₀‖ = 1 / 2 := by rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz₀_m : z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
    ⟨mem_ball_zero_iff.mpr (by linarith), fun h0 ↦ by rw [h0, norm_zero] at hz₀_n; linarith⟩
  have hrot : Complex.exp ((θ : ℂ) * I) * z₀ = ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [z₀]; rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_neg]; simp
  have h12 : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num)
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(θ : ℂ) * I) *
      maMindaConvexExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) _ z₀ :=
    ((hΦ.hasDerivAt_maMindaConvexExtremal (hrot ▸ h12)).comp z₀
      (by simpa using (hasDerivAt_id z₀).const_mul (Complex.exp ((θ : ℂ) * I)))).const_mul _
  have hq : maMindaLogKernel Φ ((1 / 2 : ℝ) : ℂ) =
      ((maMindaLogKernel Φ ((1 / 2 : ℝ) : ℂ)).re : ℂ) := Complex.ext rfl <| by
    rw [Complex.ofReal_im]; exact hΦ.maMindaLogKernel_ofReal_im_eq_zero ⟨by norm_num, by norm_num⟩
  refine ⟨z₀, hz₀_m, Or.inr ?_⟩
  rw [(hθ.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀_m.1)).deriv_eq, hd.deriv, hrot,
    mul_left_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one,
    hz₀_n, (hΦ.hasDerivAt_maMindaConvexExtremal h12).deriv, hq, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.ofReal_re]

/-- **Lemma 3.5 (Arora–Vinayak 2025):** `bohrTailSum f 1 r ≤ bohrTailSum k_Φ 1 r` on `[0, 1/3]`. -/
theorem lemma_3_5 {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaConvex Φ f)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrTailSum f 1 r ≤ bohrTailSum (maMindaConvexExtremal Φ) 1 r :=
  hf.bohrTailSum_one_le_maMindaConvexExtremal hΦ hr

/-! ### Section 3.2: Theorem 3.1 and Problem 3.1 -/

/-- Characteristic function `P_{k,Φ}(r)` governing the Ma–Minda convex harmonic Bohr radius. -/
noncomputable def maMindaConvexBohrFn (K : ℝ) (Φ : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * K / (K + 1)) * bohrTailSum (maMindaConvexExtremal Φ) 1 r -
    negOneExtremalLimit (maMindaConvexExtremal Φ)

/-- Definitional formula for `maMindaConvexBohrFn`. -/
theorem maMindaConvexBohrFn_def (K : ℝ) (Φ : ℂ → ℂ) : maMindaConvexBohrFn K Φ = fun r : ℝ ↦
    (2 * K / (K + 1)) * bohrTailSum (maMindaConvexExtremal Φ) 1 r -
      negOneExtremalLimit (maMindaConvexExtremal Φ) := by rfl

/-- Pointwise evaluation formula for `maMindaConvexBohrFn`. -/
@[simp]
theorem maMindaConvexBohrFn_apply (K : ℝ) (Φ : ℂ → ℂ) (r : ℝ) : maMindaConvexBohrFn K Φ r =
    (2 * K / (K + 1)) * bohrTailSum (maMindaConvexExtremal Φ) 1 r -
      negOneExtremalLimit (maMindaConvexExtremal Φ) := by rfl

private lemma strictMonoOn_maMindaConvexBohrFn {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : StrictMonoOn (maMindaConvexBohrFn K Φ) (Set.Ico (0 : ℝ) 1) := by
  have hk := hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
  have hne : ∃ n : ℕ, 1 ≤ n ∧ taylorCoeffZero (maMindaConvexExtremal Φ) n ≠ 0 := by
    refine ⟨2, by decide, ?_⟩; rw [hΦ.taylorCoeffZero_two_maMindaConvexExtremal]
    exact div_ne_zero hΦ.deriv_zero_ne_zero (by norm_num)
  exact fun _ hr₁ _ hr₂ hlt ↦ sub_lt_sub_right (mul_lt_mul_of_pos_left
    (strictMonoOn_bohrTailSum_one hk hne hr₁ hr₂ hlt) (div_pos (by linarith) (by linarith))) _

private lemma existsUnique_maMindaConvexBohrFn_root {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ maMindaConvexBohrFn K Φ r = 0 := by
  have hL := hΦ.negOneExtremalLimit_maMindaConvexExtremal_bounds
  let c : ℝ := ((K + 1) / (2 * K)) * negOneExtremalLimit (maMindaConvexExtremal Φ)
  have hc1 : c ≤ 1 :=
    (mul_le_of_le_one_left hL.1.le (by rw [div_le_one (by linarith)]; linarith)).trans hL.2.1
  obtain ⟨r, ⟨hm, heq⟩, hu⟩ := hΦ.existsUnique_bohrTailSum_maMindaConvexExtremal_eq
    (mul_pos (div_pos (by linarith) (by linarith)) hL.1) hc1
  have hiff : ∀ x : ℝ, maMindaConvexBohrFn K Φ x = 0 ↔
      bohrTailSum (maMindaConvexExtremal Φ) 1 x = c := fun x ↦ by
    rw [maMindaConvexBohrFn_apply, sub_eq_zero, mul_comm, ← eq_div_iff
      (div_pos (by linarith : 0 < 2 * K) (by linarith : 0 < K + 1)).ne',
      div_eq_mul_inv, inv_div, mul_comm]
  exact ⟨r, ⟨hm, (hiff r).mpr heq⟩, fun r' ⟨hr', he'⟩ ↦ hu r' ⟨hr', (hiff r').mp he'⟩⟩

/-- Ma–Minda convex $K$-QC harmonic Bohr radius `r_{k,Φ} ∈ (0, 1)` (`0` outside domain). -/
noncomputable def maMindaConvexBohrRadius (K : ℝ) (Φ : ℂ → ℂ) : ℝ := by
  classical
  exact if h : 1 ≤ K ∧ IsMaMindaFunction Φ then
    Classical.choose (existsUnique_maMindaConvexBohrFn_root h.1 h.2)
  else 0

/-- Specification of `maMindaConvexBohrRadius K Φ`. -/
theorem maMindaConvexBohrRadius_spec {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    maMindaConvexBohrRadius K Φ ∈ Set.Ioo (0 : ℝ) 1 ∧
      maMindaConvexBohrFn K Φ (maMindaConvexBohrRadius K Φ) = 0 := by
  unfold maMindaConvexBohrRadius; split_ifs with h
  exacts [(Classical.choose_spec (existsUnique_maMindaConvexBohrFn_root h.1 h.2)).1,
    absurd ⟨hK, hΦ⟩ h]

/-- Membership `maMindaConvexBohrRadius K Φ ∈ (0, 1)`. -/
theorem maMindaConvexBohrRadius_mem_Ioo {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : maMindaConvexBohrRadius K Φ ∈ Set.Ioo (0 : ℝ) 1 :=
  (maMindaConvexBohrRadius_spec hK hΦ).1

/-- Uniqueness of the root in `(0, 1)` for `maMindaConvexBohrFn K Φ`. -/
theorem maMindaConvexBohrRadius_unique {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : maMindaConvexBohrFn K Φ r = 0) : r = maMindaConvexBohrRadius K Φ := by
  unfold maMindaConvexBohrRadius; split_ifs with h
  exacts [(Classical.choose_spec (existsUnique_maMindaConvexBohrFn_root h.1 h.2)).2 r ⟨hr, hroot⟩,
    absurd ⟨hK, hΦ⟩ h]

/-- `maMindaConvexBohrFn K Φ r ≤ 0 ↔ r ≤ maMindaConvexBohrRadius K Φ` on `[0, 1)`. -/
theorem maMindaConvexBohrFn_le_zero_iff {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    maMindaConvexBohrFn K Φ r ≤ 0 ↔ r ≤ maMindaConvexBohrRadius K Φ := by
  obtain ⟨hm, hrt⟩ := maMindaConvexBohrRadius_spec hK hΦ
  have hmono := strictMonoOn_maMindaConvexBohrFn hK hΦ
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt; push Not at hgt; linarith [hmono ⟨hm.1.le, hm.2⟩ hr hgt]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    exacts [hrt.le, (hmono hr ⟨hm.1.le, hm.2⟩ hlt).le.trans hrt.le]

/-- `0 < maMindaConvexBohrFn K Φ r ↔ maMindaConvexBohrRadius K Φ < r` on `[0, 1)`. -/
theorem maMindaConvexBohrFn_pos_iff {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < maMindaConvexBohrFn K Φ r ↔ maMindaConvexBohrRadius K Φ < r := by
  rw [← not_le, maMindaConvexBohrFn_le_zero_iff hK hΦ hr, not_le]

/-- Non-vacuity of Case II in Theorem 3.1: `P_{k,Φ}` never tends to `0` as `r → 1⁻`. -/
theorem not_tendsto_maMindaConvexBohrFn_zero {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) : ¬ Tendsto (maMindaConvexBohrFn K Φ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  intro htend; obtain ⟨r₀, ⟨hr₀, heq₀⟩, _⟩ := existsUnique_maMindaConvexBohrFn_root hK hΦ
  have hr₁ : (r₀ + 1) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hmono := strictMonoOn_maMindaConvexBohrFn hK hΦ
  have hpos : 0 < maMindaConvexBohrFn K Φ ((r₀ + 1) / 2) :=
    heq₀ ▸ hmono ⟨hr₀.1.le, hr₀.2⟩ hr₁ (by linarith [hr₀.2])
  linarith [ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₁.2) fun _ hr ↦
    (hmono hr₁ ⟨hr₁.1.trans hr.1.le, hr.2⟩ hr.1).le)]

/-- **Theorem 3.1:** Ma–Minda convex harmonic Bohr inequality on `[0, min (1/3) r_{k,Φ}]`. -/
theorem theorem_3_1 {K : ℝ} {Φ f g h : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hh : IsMaMindaConvex Φ h) (hsub : IsSubordinate f h)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (maMindaConvexBohrRadius K Φ))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hF).1
  have hr3 : r ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hrad : r ≤ maMindaConvexBohrRadius K Φ := hr.2.trans (min_le_right _ _)
  have hfn := (maMindaConvexBohrFn_le_zero_iff hK hΦ
    ⟨hr.1, hrad.trans_lt (maMindaConvexBohrRadius_mem_Ioo hK hΦ).2⟩).mpr hrad
  rw [maMindaConvexBohrFn_apply, sub_nonpos] at hfn
  exact (harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hF hf hg hr.1
    (by linarith [hr3.2])).trans ((mul_le_mul_of_nonneg_left ((hsub.bohrTailSum_one_le hf
      hh.isNormalizedAnalytic.differentiableOn hr3).trans (lemma_3_5 hΦ hh hr3))
      (div_nonneg (by linarith : 0 ≤ 2 * K) (by linarith : 0 ≤ K + 1))).trans
      (hfn.trans (hh.negOneExtremalLimit_le_infDist_frontier hΦ)))

/-- Literal Case I / Case II dichotomy formulation of Theorem 3.1 (L596–600). -/
theorem theorem_3_1_dichotomy {K : ℝ} {Φ f g h : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hh : IsMaMindaConvex Φ h) (hsub : IsSubordinate f h)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    (Tendsto (maMindaConvexBohrFn K Φ) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 3),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
    (¬ Tendsto (maMindaConvexBohrFn K Φ) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (maMindaConvexBohrRadius K Φ)),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) :=
  ⟨fun ht ↦
      absurd ht (not_tendsto_maMindaConvexBohrFn_zero (isQuasiregularHarmonicOn_iff.mp hF).1 hΦ),
    fun _ _ hr ↦ theorem_3_1 hΦ hh hsub hf hg hF hr⟩

/-- **Theorem 3.1 (sharpness):** when `r_{k,Φ} ≤ 1/3` and `k_Φ` has nonneg Taylor coeffs. -/
theorem theorem_3_1_sharp {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hrad_le : maMindaConvexBohrRadius K Φ ≤ 1 / 3)
    (hnn : ∀ n : ℕ, 0 ≤ (taylorCoeffZero (maMindaConvexExtremal Φ) n).re)
    {lam : ℂ} (hlam : ‖lam‖ = 1) {r : ℝ} (hr : r ∈ Set.Ioo (maMindaConvexBohrRadius K Φ) 1) :
    let f := maMindaConvexExtremal Φ; let g := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * f z
    let F := fun z ↦ f z + starRingEnd ℂ (g z)
    IsMaMindaConvex Φ f ∧ IsSubordinate f f ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      min (1 / 3) (maMindaConvexBohrRadius K Φ) = maMindaConvexBohrRadius K Φ ∧
      harmonicBohrSum f g r = (2 * K / (K + 1)) * (maMindaConvexExtremal Φ r).re ∧
      Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) < harmonicBohrSum f g r := by
  dsimp only; have hconv := hΦ.isMaMindaConvex_maMindaConvexExtremal
  have hf_diff := hconv.isNormalizedAnalytic.differentiableOn
  have hr0 : 0 ≤ r := ((maMindaConvexBohrRadius_mem_Ioo hK hΦ).1.trans hr.1).le
  have hbohr := harmonicBohrSum_extremal_eq_mc hK hf_diff hlam r
  have hpos := (maMindaConvexBohrFn_pos_iff hK hΦ ⟨hr0, hr.2⟩).mpr hr.1
  rw [maMindaConvexBohrFn_apply, sub_pos] at hpos
  refine ⟨hconv, IsSubordinate.refl _, hf_diff, (differentiableOn_const _).mul hf_diff,
    isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hf_diff
      hΦ.isSchlicht_maMindaConvexExtremal.injOn hK hlam, min_eq_right hrad_le, ?_, ?_⟩
  · rw [hbohr, bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg_mc hf_diff
      (maMindaConvexExtremal_zero Φ) (fun n _ ↦ hΦ.taylorCoeffZero_maMindaConvexExtremal_im_eq_zero
      n) (fun n _ ↦ hnn n) hr0 hr.2]
  · rw [hΦ.infDist_frontier_maMindaConvexExtremal, hbohr]; exact hpos

/-- **Affirmative resolution of Problem 3.1.** -/
theorem problem_3_1_resolution {K : ℝ} (hK : 1 ≤ K) {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, maMindaConvexBohrFn K Φ r₀ = 0 ∧
      (∀ {f g h : ℂ → ℂ}, IsMaMindaConvex Φ h → IsSubordinate f h →
        DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
        ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) r₀),
          harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
      (r₀ ≤ 1 / 3 → (∀ n : ℕ, 0 ≤ (taylorCoeffZero (maMindaConvexExtremal Φ) n).re) →
        ∀ r ∈ Set.Ioo r₀ 1, ∀ lam : ℂ, ‖lam‖ = 1 →
          let f := maMindaConvexExtremal Φ
          let g := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * f z
          let F := fun z ↦ f z + starRingEnd ℂ (g z)
          IsMaMindaConvex Φ f ∧ IsSubordinate f f ∧ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
            DifferentiableOn ℂ g (Metric.ball 0 1) ∧
            IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
            min (1 / 3) r₀ = r₀ ∧
            harmonicBohrSum f g r = (2 * K / (K + 1)) * (maMindaConvexExtremal Φ r).re ∧
            Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) < harmonicBohrSum f g r) :=
  ⟨maMindaConvexBohrRadius K Φ, (maMindaConvexBohrRadius_spec hK hΦ).1,
    (maMindaConvexBohrRadius_spec hK hΦ).2,
    fun hh hsub hf hg hF r hr ↦ theorem_3_1 hΦ hh hsub hf hg hF (r := r) hr,
    fun hle hnn r hr lam hlam ↦ theorem_3_1_sharp hK hΦ hle hnn (lam := lam) hlam (r := r) hr⟩

/-! ### Section 3.3: Corollary 3.1 (Janowski Convex Class) -/

/-- Repaired Janowski convex Bohr function `P_{A,B,k}(r)` from Corollary 3.1. -/
noncomputable def janowskiConvexBohrFn (A B K r : ℝ) : ℝ :=
  if B = 0 then ((2 * K / (K + 1)) * (Real.exp (A * r) - 1) + (Real.exp (-A) - 1)) / A
  else if A = 0 then (2 * K / (K + 1)) * (r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) *
    r ^ (n + 2)) + Real.log (1 - B) / B
  else (2 * K / (K + 1)) * (r + ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹ * ∏ m ∈ Finset.Icc 2
    (n + 2), |A - ((m : ℝ) - 1) * B|) * r ^ (n + 2)) + ((1 - B) ^ (A / B) - 1) / A

/-- Definitional formula for `janowskiConvexBohrFn`. -/
theorem janowskiConvexBohrFn_def (A B K : ℝ) : janowskiConvexBohrFn A B K = fun r : ℝ ↦
    if B = 0 then ((2 * K / (K + 1)) * (Real.exp (A * r) - 1) + (Real.exp (-A) - 1)) / A
    else if A = 0 then (2 * K / (K + 1)) * (r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) *
      r ^ (n + 2)) + Real.log (1 - B) / B
    else (2 * K / (K + 1)) * (r + ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹ * ∏ m ∈ Finset.Icc 2
      (n + 2), |A - ((m : ℝ) - 1) * B|) * r ^ (n + 2)) + ((1 - B) ^ (A / B) - 1) / A := by rfl

/-- Pointwise evaluation formula for `janowskiConvexBohrFn`. -/
@[simp]
theorem janowskiConvexBohrFn_apply (A B K r : ℝ) : janowskiConvexBohrFn A B K r =
    if B = 0 then ((2 * K / (K + 1)) * (Real.exp (A * r) - 1) + (Real.exp (-A) - 1)) / A
    else if A = 0 then (2 * K / (K + 1)) * (r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) *
      r ^ (n + 2)) + Real.log (1 - B) / B
    else (2 * K / (K + 1)) * (r + ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹ * ∏ m ∈ Finset.Icc 2
      (n + 2), |A - ((m : ℝ) - 1) * B|) * r ^ (n + 2)) + ((1 - B) ^ (A / B) - 1) / A := by rfl

/-- Janowski convex harmonic Bohr radius `R_{A,B,k}` from Corollary 3.1. -/
noncomputable def janowskiConvexBohrRadius (A B K : ℝ) : ℝ :=
  maMindaConvexBohrRadius K (janowskiPhi A B)

/-- Definitional formula for `janowskiConvexBohrRadius`. -/
theorem janowskiConvexBohrRadius_def (A B K : ℝ) :
    janowskiConvexBohrRadius A B K = maMindaConvexBohrRadius K (janowskiPhi A B) := by rfl

/-- Identification `janowskiConvexBohrFn A B K r = maMindaConvexBohrFn K (janowskiPhi A B) r`. -/
theorem janowskiConvexBohrFn_eq_maMindaConvexBohrFn {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) (K : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    janowskiConvexBohrFn A B K r = maMindaConvexBohrFn K (janowskiPhi A B) r := by
  rw [maMindaConvexBohrFn_apply, negOneExtremalLimit_maMindaConvexExtremal_janowskiPhi hB hBA hA]
  by_cases hB0 : B = 0
  · subst hB0; rw [bohrTailSum_maMindaConvexExtremal_janowskiPhi hB hBA hA hr]
    simp only [janowskiConvexBohrFn_apply, ↓reduceIte]; ring
  · by_cases hA0 : A = 0
    · subst hA0; rw [bohrTailSum_maMindaConvexExtremal_janowskiPhi_zero_eq_tsum hB hBA hr]
      simp only [janowskiConvexBohrFn_apply, hB0, ↓reduceIte]; ring
    · rw [bohrTailSum_maMindaConvexExtremal_janowskiPhi hB hBA hA hr]
      simp only [janowskiConvexBohrFn_apply, hB0, hA0, ↓reduceIte, show ∀ n : ℕ,
        (((n + 2).factorial : ℝ)⁻¹ * ∏ m ∈ Finset.Icc 2 (n + 2), |A - ((m : ℝ) - 1) * B|) =
          (∏ m ∈ Finset.Icc 2 (n + 2), |A - ((m : ℝ) - 1) * B|) / ((n + 2).factorial : ℝ)
        from fun n ↦ by rw [div_eq_inv_mul, mul_comm]]; ring

/-- Specification of `janowskiConvexBohrRadius A B K` as the unique root in `(0, 1)`. -/
theorem janowskiConvexBohrRadius_spec {A B K : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hK : 1 ≤ K) :
    janowskiConvexBohrRadius A B K ∈ Set.Ioo (0 : ℝ) 1 ∧
      janowskiConvexBohrFn A B K (janowskiConvexBohrRadius A B K) = 0 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, janowskiConvexBohrFn A B K r = 0 →
        r = janowskiConvexBohrRadius A B K := by
  have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
  obtain ⟨hm, hrt⟩ := maMindaConvexBohrRadius_spec hK hΦ; rw [janowskiConvexBohrRadius_def]
  exact ⟨hm, by rwa [janowskiConvexBohrFn_eq_maMindaConvexBohrFn hB hBA hA K ⟨hm.1.le, hm.2⟩],
    fun r hr hz ↦ maMindaConvexBohrRadius_unique hK hΦ hr
      (by rwa [← janowskiConvexBohrFn_eq_maMindaConvexBohrFn hB hBA hA K ⟨hr.1.le, hr.2⟩])⟩

/-- Non-vacuity of Case II for `janowskiConvexBohrFn A B K`. -/
theorem not_tendsto_janowskiConvexBohrFn_zero {A B K : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) (hK : 1 ≤ K) :
    ¬ Tendsto (janowskiConvexBohrFn A B K) (𝓝[<] (1 : ℝ)) (𝓝 0) := fun ht ↦
  not_tendsto_maMindaConvexBohrFn_zero hK (isMaMindaFunction_janowskiPhi hB hBA hA) <| ht.congr' <|
    Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ hr ↦
      janowskiConvexBohrFn_eq_maMindaConvexBohrFn hB hBA hA K ⟨hr.1.le, hr.2⟩

/-- **Corollary 3.1 (Janowski convex harmonic Bohr inequality).** -/
theorem corollary_3_1 {A B K : ℝ} {f g h : ℂ → ℂ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hh : IsMaMindaConvex (janowskiPhi A B) h) (hsub : IsSubordinate f h)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (janowskiConvexBohrRadius A B K))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
  theorem_3_1 (isMaMindaFunction_janowskiPhi hB hBA hA) hh hsub hf hg hF hr

/-- Literal Case I / Case II dichotomy formulation of Corollary 3.1. -/
theorem corollary_3_1_dichotomy {A B K : ℝ} {f g h : ℂ → ℂ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hh : IsMaMindaConvex (janowskiPhi A B) h) (hsub : IsSubordinate f h)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    (Tendsto (janowskiConvexBohrFn A B K) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 3),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
    (¬ Tendsto (janowskiConvexBohrFn A B K) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (janowskiConvexBohrRadius A B K)),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) :=
  ⟨fun ht ↦ absurd ht
      (not_tendsto_janowskiConvexBohrFn_zero hB hBA hA (isQuasiregularHarmonicOn_iff.mp hF).1),
    fun _ _ hr ↦ corollary_3_1 hB hBA hA hh hsub hf hg hF hr⟩

/-- **Corollary 3.1 (sharpness):** when `R_{A,B,k} ≤ 1/3` and `k_{Φ_{A,B}}` has nonneg coeffs. -/
theorem corollary_3_1_sharp {A B K : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hK : 1 ≤ K) (hrad_le : janowskiConvexBohrRadius A B K ≤ 1 / 3)
    (hnn : ∀ n : ℕ, 0 ≤ (taylorCoeffZero (maMindaConvexExtremal (janowskiPhi A B)) n).re)
    {lam : ℂ} (hlam : ‖lam‖ = 1) {r : ℝ} (hr : r ∈ Set.Ioo (janowskiConvexBohrRadius A B K) 1) :
    let f := maMindaConvexExtremal (janowskiPhi A B)
    let g := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * f z
    let F := fun z ↦ f z + starRingEnd ℂ (g z)
    IsMaMindaConvex (janowskiPhi A B) f ∧ IsSubordinate f f ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      min (1 / 3) (janowskiConvexBohrRadius A B K) = janowskiConvexBohrRadius A B K ∧
      harmonicBohrSum f g r = (2 * K / (K + 1)) * (maMindaConvexExtremal (janowskiPhi A B) r).re ∧
      Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) < harmonicBohrSum f g r :=
  theorem_3_1_sharp hK (isMaMindaFunction_janowskiPhi hB hBA hA) hrad_le hnn hlam hr

/-- Automatic sharpness of Corollary 3.1 when `B ≤ 0` and `R_{A,B,k} ≤ 1/3`. -/
theorem corollary_3_1_sharp_of_nonpos {A B K : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hB0 : B ≤ 0) (hK : 1 ≤ K) (hrad_le : janowskiConvexBohrRadius A B K ≤ 1 / 3)
    {lam : ℂ} (hlam : ‖lam‖ = 1) {r : ℝ} (hr : r ∈ Set.Ioo (janowskiConvexBohrRadius A B K) 1) :
    let f := maMindaConvexExtremal (janowskiPhi A B)
    let g := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * f z
    let F := fun z ↦ f z + starRingEnd ℂ (g z)
    IsMaMindaConvex (janowskiPhi A B) f ∧ IsSubordinate f f ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      min (1 / 3) (janowskiConvexBohrRadius A B K) = janowskiConvexBohrRadius A B K ∧
      harmonicBohrSum f g r = (2 * K / (K + 1)) * (maMindaConvexExtremal (janowskiPhi A B) r).re ∧
      Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) < harmonicBohrSum f g r :=
  corollary_3_1_sharp hB hBA hA hK hrad_le (fun n ↦ match n with
    | 0 => by simp [taylorCoeffZero_zero]
    | k + 1 => (taylorCoeffZero_maMindaConvexExtremal_janowskiPhi_re_pos
        hB hBA hA hB0 (Nat.succ_pos k)).le) hlam hr

/-! ### Section 3.4: Corollary 3.2 (Convex Functions of Order $\alpha$) and Remark L660 -/

/-- Order-`α` convex Bohr function from Corollary 3.2. -/
noncomputable def orderAlphaConvexBohrFn (α K r : ℝ) : ℝ :=
  if α = 1 / 2 then (2 * K / (K + 1)) * Real.log (1 - r) + Real.log 2
  else (2 * K / (K + 1)) * ((1 - (1 - r) ^ (2 * α - 1)) / (2 * α - 1)) +
    (1 - (2 : ℝ) ^ (2 * α - 1)) / (2 * α - 1)

/-- Definitional formula for `orderAlphaConvexBohrFn`. -/
theorem orderAlphaConvexBohrFn_def (α K : ℝ) : orderAlphaConvexBohrFn α K = fun r : ℝ ↦
    if α = 1 / 2 then (2 * K / (K + 1)) * Real.log (1 - r) + Real.log 2
    else (2 * K / (K + 1)) * ((1 - (1 - r) ^ (2 * α - 1)) / (2 * α - 1)) +
      (1 - (2 : ℝ) ^ (2 * α - 1)) / (2 * α - 1) := by rfl

/-- Pointwise evaluation formula for `orderAlphaConvexBohrFn`. -/
@[simp]
theorem orderAlphaConvexBohrFn_apply (α K r : ℝ) : orderAlphaConvexBohrFn α K r =
    if α = 1 / 2 then (2 * K / (K + 1)) * Real.log (1 - r) + Real.log 2
    else (2 * K / (K + 1)) * ((1 - (1 - r) ^ (2 * α - 1)) / (2 * α - 1)) +
      (1 - (2 : ℝ) ^ (2 * α - 1)) / (2 * α - 1) := by rfl

/-- Order-`α` convex harmonic Bohr radius `R_{k,α}` from Corollary 3.2. -/
noncomputable def orderAlphaConvexBohrRadius (α K : ℝ) : ℝ :=
  maMindaConvexBohrRadius K (orderAlphaPhi α)

/-- Definitional formula for `orderAlphaConvexBohrRadius`. -/
theorem orderAlphaConvexBohrRadius_def (α K : ℝ) :
    orderAlphaConvexBohrRadius α K = maMindaConvexBohrRadius K (orderAlphaPhi α) := by rfl

/-- Root equivalence between `orderAlphaConvexBohrFn` and `maMindaConvexBohrFn`. -/
theorem orderAlphaConvexBohrFn_eq_zero_iff {α K r : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    orderAlphaConvexBohrFn α K r = 0 ↔ maMindaConvexBohrFn K (orderAlphaPhi α) r = 0 := by
  rw [maMindaConvexBohrFn_apply, bohrTailSum_maMindaConvexExtremal_orderAlphaPhi hα0 hα1 hr,
    negOneExtremalLimit_maMindaConvexExtremal_orderAlphaPhi hα0 hα1]
  by_cases hh : α = 1 / 2 <;> simp only [orderAlphaConvexBohrFn_apply, hh, ↓reduceIte]
  · rw [show (2 * K / (K + 1)) * Real.log (1 - r) + Real.log 2 =
      -((2 * K / (K + 1)) * -Real.log (1 - r) - Real.log 2) by ring, neg_eq_zero]
  · rw [show (2 * K / (K + 1)) * ((1 - (1 - r) ^ (2 * α - 1)) / (2 * α - 1)) +
        (1 - (2 : ℝ) ^ (2 * α - 1)) / (2 * α - 1) = (2 * K / (K + 1)) *
        ((1 - (1 - r) ^ (2 * α - 1)) / (2 * α - 1)) - ((2 : ℝ) ^ (2 * α - 1) - 1) / (2 * α - 1)
      by ring]

/-- Specification of `orderAlphaConvexBohrRadius α K` as the unique root in `(0, 1)`. -/
theorem orderAlphaConvexBohrRadius_spec {α K : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 1 ≤ K) :
    orderAlphaConvexBohrRadius α K ∈ Set.Ioo (0 : ℝ) 1 ∧
      orderAlphaConvexBohrFn α K (orderAlphaConvexBohrRadius α K) = 0 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, orderAlphaConvexBohrFn α K r = 0 →
        r = orderAlphaConvexBohrRadius α K := by
  have hΦ := isMaMindaFunction_orderAlphaPhi hα0 hα1
  obtain ⟨hm, hrt⟩ := maMindaConvexBohrRadius_spec hK hΦ; rw [orderAlphaConvexBohrRadius_def]
  exact ⟨hm, (orderAlphaConvexBohrFn_eq_zero_iff hα0 hα1 ⟨hm.1.le, hm.2⟩).mpr hrt,
    fun r hr hz ↦ maMindaConvexBohrRadius_unique hK hΦ hr
      ((orderAlphaConvexBohrFn_eq_zero_iff hα0 hα1 ⟨hr.1.le, hr.2⟩).mp hz)⟩

/-- Equivalence between `IsMaMindaConvex (orderAlphaPhi α) h` and `α < Re(1 + z h''/h')`. -/
theorem isMaMindaConvex_orderAlphaPhi_iff_re_gt {α : ℝ} (hα1 : α < 1) {h : ℂ → ℂ} :
    IsMaMindaConvex (orderAlphaPhi α) h ↔
      IsNormalizedAnalytic h ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (1 + z * deriv (deriv h) z / deriv h z).re := by
  let g : ℂ → ℂ := fun z ↦ z * deriv h z
  have hg : ∀ hhA : IsNormalizedAnalytic h, IsNormalizedHolomorphicOn (Metric.ball 0 1) g ∧
      (∀ z : ℂ, dslope g 0 z = deriv h z) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized g z = 1 + z * deriv (deriv h) z / deriv h z := fun hhA ↦ by
    have hh1 := hhA.differentiableOn.deriv isOpen_ball
    have hg0 : HasDerivAt g (deriv h 0) 0 := by
      simpa [g] using (hasDerivAt_id' (0 : ℂ)).fun_mul
        (hh1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hds : ∀ z : ℂ, dslope g 0 z = deriv h z := fun z ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, hg0.deriv]
      · rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 from zero_mul _, sub_zero, sub_zero,
          mul_div_cancel_left₀ _ hz0]
    exact ⟨isNormalizedHolomorphicOn_iff.mpr ⟨differentiableOn_id.mul hh1, zero_mul _,
      hg0.deriv.trans hhA.deriv_zero⟩, hds,
      fun z _ ↦ by rw [logDerivNormalized_def, show dslope g 0 = deriv h from funext hds]⟩
  refine ⟨fun hh ↦ ?_, fun ⟨hhA, hd_ne, hre⟩ ↦ ?_⟩
  · obtain ⟨_, _, hlog⟩ := hg hh.isNormalizedAnalytic
    have hst := isStarlikeOfOrder_iff.mp ((isMaMindaStarlike_orderAlphaPhi_iff_isStarlikeOfOrder
      hα1).mp hh.isMaMindaStarlike_mul_deriv)
    exact ⟨hh.isNormalizedAnalytic, fun _ hz ↦ hh.deriv_ne_zero hz,
      fun z hz ↦ by rw [← hlog z hz]; exact hst.2.2 z hz⟩
  · obtain ⟨hgn, hds, hlog⟩ := hg hhA
    exact isMaMindaConvex_iff.mpr ⟨hhA, hd_ne, (IsStarlikeOfOrder.isMaMindaStarlike_orderAlphaPhi
      (isStarlikeOfOrder_iff.mpr ⟨hgn, fun z hz ↦ by rw [hds z]; exact hd_ne z hz,
        fun z hz ↦ by rw [hlog z hz]; exact hre z hz⟩)).isSubordinate.congr_left hlog⟩

/-- **Corollary 3.2 (order-`α` convex harmonic Bohr inequality).** -/
theorem corollary_3_2 {α K : ℝ} {f g h : ℂ → ℂ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hh : IsMaMindaConvex (orderAlphaPhi α) h)
    (hsub : IsSubordinate f h)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (orderAlphaConvexBohrRadius α K))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
  theorem_3_1 (isMaMindaFunction_orderAlphaPhi hα0 hα1) hh hsub hf hg hF hr

/-- **Corollary 3.2 (sharpness when `R_{k,α} ≤ 1/3`).** -/
theorem corollary_3_2_sharp {α K : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 1 ≤ K)
    (hrad_le : orderAlphaConvexBohrRadius α K ≤ 1 / 3)
    {lam : ℂ} (hlam : ‖lam‖ = 1) {r : ℝ} (hr : r ∈ Set.Ioo (orderAlphaConvexBohrRadius α K) 1) :
    let f := maMindaConvexExtremal (orderAlphaPhi α)
    let g := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * f z
    let F := fun z ↦ f z + starRingEnd ℂ (g z)
    IsMaMindaConvex (orderAlphaPhi α) f ∧ IsSubordinate f f ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      min (1 / 3) (orderAlphaConvexBohrRadius α K) = orderAlphaConvexBohrRadius α K ∧
      harmonicBohrSum f g r = (2 * K / (K + 1)) * (maMindaConvexExtremal (orderAlphaPhi α) r).re ∧
      Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) < harmonicBohrSum f g r :=
  theorem_3_1_sharp hK (isMaMindaFunction_orderAlphaPhi hα0 hα1) hrad_le (fun n ↦ match n with
    | 0 => by simp [taylorCoeffZero_zero]
    | k + 1 => (taylorCoeffZero_maMindaConvexExtremal_orderAlphaPhi_re_pos
        hα0 hα1 (Nat.succ_pos k)).le) hlam hr

/-- **Remark L660 (`Ali–Jain–Ravichandran 2019, Theorem 2.2`):** `K = 1, f = h, g = 0`. -/
theorem remark_L660 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {h : ℂ → ℂ}
    (hh : IsMaMindaConvex (orderAlphaPhi α) h) :
    (∀ r : ℝ, harmonicBohrSum h 0 r = bohrTailSum h 1 r) ∧
      (∀ r : ℝ, orderAlphaConvexBohrFn α 1 r =
        if α = 1 / 2 then Real.log (1 - r) + Real.log 2
        else (2 - (1 - r) ^ (2 * α - 1) - (2 : ℝ) ^ (2 * α - 1)) / (2 * α - 1)) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (orderAlphaConvexBohrRadius α 1)),
        bohrTailSum h 1 r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) := by
  have hΦ := isMaMindaFunction_orderAlphaPhi hα0 hα1
  have hh_diff := hh.isNormalizedAnalytic.differentiableOn
  have hqc := isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hh_diff
    (hh.isSchlicht hΦ.isNormalizedCaratheodory).injOn le_rfl (lam := (1 : ℂ)) norm_one
  rw [show (fun z ↦ h z + starRingEnd ℂ (((((1 - 1) / (1 + 1) : ℝ) : ℂ) * 1) * h z)) =
      fun z ↦ h z + starRingEnd ℂ ((0 : ℂ → ℂ) z) by funext z; simp] at hqc
  refine ⟨fun r ↦ by rw [harmonicBohrSum_apply, bohrTailSum_zero_left, add_zero], fun r ↦ ?_,
    fun r hr ↦ ?_⟩
  · simp only [orderAlphaConvexBohrFn_apply]
    rw [show (2 * (1 : ℝ) / ((1 : ℝ) + 1)) = 1 by norm_num, one_mul, one_mul]
    split_ifs <;> [rfl; ring]
  · have hb := corollary_3_2 hα0 hα1 hh (IsSubordinate.refl h) hh_diff
      (differentiableOn_const (0 : ℂ)) hqc.1 hr
    rwa [harmonicBohrSum_apply, show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl,
      bohrTailSum_zero_left, add_zero] at hb

/-! ### Section 3.5: Corollary 3.3 (Classical Convex Class) and Remark L678 -/

/-- Exact radius `maMindaConvexBohrRadius K cayleyCaratheodoryKernel = (K + 1) / (5 * K + 1)`. -/
theorem maMindaConvexBohrRadius_cayleyCaratheodoryKernel {K : ℝ} (hK : 1 ≤ K) :
    maMindaConvexBohrRadius K cayleyCaratheodoryKernel = (K + 1) / (5 * K + 1) ∧
      maMindaConvexBohrRadius K cayleyCaratheodoryKernel ≤ 1 / 3 := by
  let r₀ : ℝ := (K + 1) / (5 * K + 1)
  have hr₀_pos : 0 < r₀ := div_pos (by linarith) (by linarith)
  have hr₀_le3 : r₀ ≤ 1 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hr₀_lt1 : r₀ < 1 := hr₀_le3.trans_lt (by norm_num)
  have hroot : maMindaConvexBohrFn K cayleyCaratheodoryKernel r₀ = 0 := by
    rw [maMindaConvexBohrFn_apply,
      bohrTailSum_maMindaConvexExtremal_cayleyCaratheodoryKernel ⟨hr₀_pos.le, hr₀_lt1⟩,
      negOneExtremalLimit_maMindaConvexExtremal_cayleyCaratheodoryKernel]
    have h5K : 5 * K + 1 ≠ 0 := by linarith
    have h1mr : 1 - r₀ = 4 * K / (5 * K + 1) := by dsimp only [r₀]; rw [one_sub_div h5K]; ring
    rw [show r₀ / (1 - r₀) = (K + 1) / (4 * K) by
      rw [h1mr]; dsimp only [r₀]; exact div_div_div_cancel_right₀ h5K (K + 1) (4 * K),
      div_mul_div_cancel₀ (by linarith : K + 1 ≠ 0), show (2 * K) / (4 * K) = 1 / 2 from by
        rw [show 2 * K = 1 * (2 * K) by ring, show 4 * K = 2 * (2 * K) by ring,
          mul_div_mul_right _ _ (by linarith : 2 * K ≠ 0)], sub_self]
  have heq := (maMindaConvexBohrRadius_unique hK isMaMindaFunction_cayleyCaratheodoryKernel
    ⟨hr₀_pos, hr₀_lt1⟩ hroot).symm
  exact ⟨heq, heq.symm ▸ hr₀_le3⟩

/-- **Corollary 3.3 (repaired, Ma–Minda convex form):** radius `(K + 1) / (5 * K + 1)`. -/
theorem corollary_3_3 {K : ℝ} {f g h : ℂ → ℂ}
    (hh : IsMaMindaConvex cayleyCaratheodoryKernel h) (hsub : IsSubordinate f h)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) ((K + 1) / (5 * K + 1))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) := by
  obtain ⟨heq, hle⟩ :=
    maMindaConvexBohrRadius_cayleyCaratheodoryKernel (isQuasiregularHarmonicOn_iff.mp hF).1
  exact theorem_3_1 isMaMindaFunction_cayleyCaratheodoryKernel hh hsub hf hg hF
    (by rwa [heq, min_eq_right (heq ▸ hle)])

/-- **Corollary 3.3 (geometric `IsConvexAnalytic` form).** -/
theorem corollary_3_3_isConvexAnalytic {K : ℝ} {f g h : ℂ → ℂ}
    (hh : IsConvexAnalytic h) (hsub : IsSubordinate f h)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) ((K + 1) / (5 * K + 1))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
  corollary_3_3 (IsConvexAnalytic.isMaMindaConvex_cayleyCaratheodoryKernel hh) hsub hf hg hF hr

/-- **Corollary 3.3 (sharpness via `z / (1 - z)`).** -/
theorem corollary_3_3_sharp {K : ℝ} (hK : 1 ≤ K) {lam : ℂ} (hlam : ‖lam‖ = 1) {r : ℝ}
    (hr : r ∈ Set.Ioo ((K + 1) / (5 * K + 1)) 1) :
    let h := fun z : ℂ ↦ z / (1 - z); let g := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
    let F := fun z ↦ h z + starRingEnd ℂ (g z)
    IsMaMindaConvex cayleyCaratheodoryKernel h ∧ IsConvexAnalytic h ∧ IsSubordinate h h ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < harmonicBohrSum h g r := by
  dsimp only; let h : ℂ → ℂ := fun z ↦ z / (1 - z)
  have heq := eqOn_maMindaConvexExtremal_cayleyCaratheodoryKernel
  have hh_mm :=
    isMaMindaFunction_cayleyCaratheodoryKernel.isMaMindaConvex_maMindaConvexExtremal.congr heq
  have hh_conv := isMaMindaConvex_cayleyCaratheodoryKernel_iff.mp hh_mm
  have hh_diff := hh_conv.isNormalizedAnalytic.differentiableOn
  have h0_eq : h 0 = maMindaConvexExtremal cayleyCaratheodoryKernel 0 :=
    (heq (mem_ball_self one_pos)).symm
  have hinf : Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) = 1 / 2 := by
    rw [h0_eq, ← heq.image_eq,
      isMaMindaFunction_cayleyCaratheodoryKernel.infDist_frontier_maMindaConvexExtremal,
      negOneExtremalLimit_maMindaConvexExtremal_cayleyCaratheodoryKernel]
  have htail : bohrTailSum h 1 r = r / (1 - r) := by
    have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hc : bohrTailSum h 1 r =
        bohrTailSum (maMindaConvexExtremal cayleyCaratheodoryKernel) 1 r := by
      simp only [h, bohrTailSum_apply, taylorCoeffZero_def, hev.symm.iteratedDeriv_eq]
    exact hc.trans (bohrTailSum_maMindaConvexExtremal_cayleyCaratheodoryKernel
      ⟨((div_pos (by linarith) (by linarith)).trans hr.1).le, hr.2⟩)
  have hgt : 1 / 2 < (2 * K / (K + 1)) * (r / (1 - r)) := by
    have hK_gt : K + 1 < r * (5 * K + 1) := (div_lt_iff₀ (by linarith)).mp hr.1
    rw [div_mul_div_comm, lt_div_iff₀ (mul_pos (by linarith) (by linarith [hr.2]))]; linarith
  refine ⟨hh_mm, hh_conv, IsSubordinate.refl _, hh_diff, (differentiableOn_const _).mul hh_diff,
    isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hh_diff hh_conv.isSchlicht.injOn hK hlam,
    by rwa [hinf, harmonicBohrSum_extremal_eq_mc hK hh_diff hlam r, htail]⟩

/-- **Remark L678 (normalized vs. general convex functions, Theorem C vs. Corollary 3.3).** -/
theorem remark_L678 :
    (∀ h : ℂ → ℂ, IsMaMindaConvex cayleyCaratheodoryKernel h ↔ IsConvexAnalytic h) ∧
      (∀ {h : ℂ → ℂ}, IsConvexAnalytic h → DifferentiableOn ℂ h (Metric.ball 0 1) ∧
        Set.InjOn h (Metric.ball 0 1) ∧ Convex ℝ (h '' Metric.ball 0 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1) ∧
      (∀ {K r : ℝ} {f g φ : ℂ → ℂ},
        DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.InjOn φ (Metric.ball 0 1) →
        Convex ℝ (φ '' Metric.ball 0 1) → IsSubordinate f φ →
        DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
        r ∈ Set.Icc (0 : ℝ) ((K + 1) / (5 * K + 1)) →
        IsConvexAnalytic (affineNormalize φ) ∧
          harmonicBohrSum f g r ≤ Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1))) := by
  refine ⟨fun _ ↦ isMaMindaConvex_cayleyCaratheodoryKernel_iff, fun hh ↦
    ⟨hh.isNormalizedAnalytic.differentiableOn, hh.isSchlicht.injOn, hh.convex_image_ball,
      hh.isNormalizedAnalytic.map_zero, hh.isNormalizedAnalytic.deriv_zero⟩, ?_⟩
  intro K r f g φ hφ hφ_inj hφ_conv hsub hf hg hF hr
  obtain ⟨hS_norm, hd0⟩ := isSchlicht_affineNormalize_of_injOn_mc hφ hφ_inj
  have hnorm_conv :=
    PaperLib.Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball.mpr
      ⟨hS_norm, by
        rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
        obtain ⟨z, hz, hz_eq⟩ := hφ_conv ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ ha hb hab
        refine ⟨z, hz, ?_⟩; simp only [affineNormalize_apply, Complex.real_smul] at hz_eq ⊢
        have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        rw [hz_eq]; field_simp [hd0]; linear_combination φ 0 * habc⟩
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hF).1
  have hr13 : r ∈ Set.Icc (0 : ℝ) (1 / 3) :=
    ⟨hr.1, hr.2.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)⟩
  have hr1 : r < 1 := hr13.2.trans_lt (by norm_num)
  have hφ_mm := IsConvexAnalytic.isMaMindaConvex_cayleyCaratheodoryKernel hnorm_conv
  have htail := hφ_mm.bohrTailSum_one_le_maMindaConvexExtremal
    isMaMindaFunction_cayleyCaratheodoryKernel hr13
  rw [bohrTailSum_maMindaConvexExtremal_cayleyCaratheodoryKernel ⟨hr.1, hr1⟩] at htail
  have hrad : (2 * K / (K + 1)) * (r / (1 - r)) ≤ 1 / 2 := by
    have hr_le : r * (5 * K + 1) ≤ K + 1 := (le_div_iff₀ (by linarith)).mp hr.2
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith) (by linarith [hr1]))]; linarith
  have hinf :=
    hφ_mm.negOneExtremalLimit_le_infDist_frontier isMaMindaFunction_cayleyCaratheodoryKernel
  rw [affineNormalize_zero,
    negOneExtremalLimit_maMindaConvexExtremal_cayleyCaratheodoryKernel] at hinf
  have hK_nn : 0 ≤ 2 * K / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hb := (harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hF hf hg hr.1
    (by linarith [hr13.2])).trans (mul_le_mul_of_nonneg_left
      (hsub.bohrTailSum_one_le hf hφ hr13) hK_nn)
  rw [bohrTailSum_affineNormalize_mc hφ hd0 r, mul_left_comm] at hb
  have hbd := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left htail hK_nn).trans
    (hrad.trans hinf)) (norm_nonneg (deriv φ 0))
  rw [← infDist_frontier_eq_norm_deriv_mul_affineNormalize hd0 (Metric.ball 0 1)] at hbd
  exact ⟨hnorm_conv, hb.trans hbd⟩

end Papers.arxiv_2508_00012
