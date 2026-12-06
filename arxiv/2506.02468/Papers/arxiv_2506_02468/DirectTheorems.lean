module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02468.DirectApproximation

import Papers.arxiv_2506_02468.CardinalBSpline
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Direct Approximation Theorems and Voronovskaja Asymptotic Formula

Formalization of the main uniform convergence, rate-of-convergence, and Voronovskaja asymptotic
results from Section 2 of Sonawane and Sathish Kumar (`arXiv:2506.02468`), including the
counterexample and sharp repair for Theorem 1 at order `n = 0`.

## Main declarations

* `thm1`: Repaired uniform convergence theorem for `0 < n` on `IsMixedCb d n`.
* `thm1_counterexample_at_zero`: Explicit counterexample showing Theorem 1 fails at `n = 0`
  even for the cardinal B-spline kernel `B_2` and a bounded continuous function.
* `thm2_i`, `thm2_ii`, `thm2_iii`: Little-o rate `o(w⁻ⁿ)`, anisotropic modulus-of-continuity
  estimate, and `O(w⁻⁽ⁿ⁺¹⁾)` rate on `IsMixedCb d (n + 1)`.
* `voronovskajaLimit`, `voronovskajaLimit_def`, `tendsto_wn_succ_mul_centeredError`, `thm3`:
  Voronovskaja-type asymptotic formula for kernels of order `n + 1` with constant discrete
  algebraic moments.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 223–444).

## Formalization notes

* Theorem 1 (`main.tex`, line 224) omits `n ≥ 1`; at `n = 0`, uniform convergence fails on
  `C_b^0` even for `B_2` (`thm1_counterexample_at_zero`).
* Theorem 3 (`main.tex`, line 388) includes an unused `"and not null"` clause on discrete moments
  that would exclude symmetric splines such as `B_2` (`m_1(B_2, u) = 0`); omitted in `thm3`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_02468

private abbrev multiBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range (m + 1))

private lemma integral_one_sub_pow_dt (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / ((m : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ m) 1, sub_self, sub_zero,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_div]

private lemma abs_kernel_box_pow_le {d N : ℕ} {w : ℝ} (hw : 0 < w)
    (g : ℝ → ℝ) (h : Fin d → ℝ → ℝ) {R : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (C : ℕ → (Fin d → ℕ) → ℝ) (hC0 : ∀ l j, l + multiAbs j = N → 0 ≤ C l j)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ))
    (hR : ContinuousOn R (boxInterval w km.1 ×ˢ boxCube w km.2))
    (hpt : ∀ u ∈ boxInterval w km.1, ∀ v ∈ boxCube w km.2,
      |R (u, v)| ≤ ∑ l ∈ Finset.range (N + 1), ∑ j ∈ multiBox d N,
        if l + multiAbs j = N then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * C l j *
          |p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j else 0) :
    |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, R (u, v))| ≤
      ∑ l ∈ Finset.range (N + 1), ∑ j ∈ multiBox d N,
        if l + multiAbs j = N then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          ((2 : ℝ) ^ ((N : ℤ) - (d + 1)) / w ^ N) * C l j * (|g (w * p.1 - km.1)| *
          (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) * (|w * p.1 - km.1| ^ l + 1) *
          ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) else 0 := by
  let term l j (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ := if l + multiAbs j = N then
    (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * C l j * (|p.1 - q.1| ^ l *
      multiPow (fun i ↦ |p.2 i - q.2 i|) j) else 0
  have hct l j : Continuous (term l j) := by
    dsimp only [term]; split_ifs
    · exact continuous_const.mul (((continuous_const.sub continuous_fst).abs.pow l).mul
        (continuous_finsetProd _ fun i _ ↦ ((continuous_const.sub
          ((EuclideanSpace.proj i).continuous.comp continuous_snd)).abs.pow (j i))))
    · exact continuous_const
  have hint := integral_boxCube_mono_abs w km.1 km.2 hR (continuous_finsetSum _ fun l _ ↦
    continuous_finsetSum _ fun j _ ↦ hct l j).continuousOn fun u hu v hv ↦
      (hpt u hu v hv).trans_eq (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [term]; split_ifs <;> [ring; rfl])
  set K := |g (w * p.1 - km.1)| * ∏ i : Fin d, |h i (w * p.2 i - km.2 i)|
  have hK0 : 0 ≤ K := by positivity
  rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity)) hK0).trans ?_
  rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun l _ ↦
    (continuous_finsetSum _ fun j _ ↦ hct l j).continuousOn]
  simp_rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun j _ ↦ (hct _ j).continuousOn,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [term]; split_ifs with hlj
  · set c := (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * C l j
    have hfac1 : (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          c * (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) =
        c * ((∫ u in boxInterval w km.1, |p.1 - u| ^ l) *
          ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j) := by
      simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
    have hmom := mul_le_mul (w_mul_integral_abs_sub_pow_le hw l p.1 km.1)
      (wd_mul_integral_multiPow_abs_le hw j p.2 km.2) (mul_nonneg (by positivity)
        (MeasureTheory.setIntegral_nonneg (measurableSet_boxCube w km.2) fun _ _ ↦
          multiPow_nonneg (fun _ ↦ abs_nonneg _) j)) (by positivity)
    rw [hfac1, pow_succ, show ∀ A B : ℝ, K * (w ^ d * w * (c * (A * B))) =
      (K * c) * ((w * A) * (w ^ d * B)) from fun _ _ ↦ by ring]
    exact (mul_le_mul_of_nonneg_left hmom (mul_nonneg hK0 (mul_nonneg (by positivity)
      (hC0 l j hlj)))).trans_eq (by
      rw [show ∀ a b d' e f g' : ℝ, (K * c) * ((a / b * d') * (e / f * g')) =
          c * ((a * e) / (b * f)) * (K * d' * g') from fun _ _ _ _ _ _ ↦ by ring,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← pow_add,
        show ((l : ℤ) - 1) + ((multiAbs j : ℤ) - d) = (N : ℤ) - (d + 1) by omega, hlj]
      dsimp [c]; ring)
  · simp

section DirectConvergence

/-- Uniform convergence of the Hermite-type sampling Kantorovich operator on `IsMixedCb d n`
for positive order `n > 0`. -/
theorem thm1 {d n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ : IsKernelOfOrder φ n) (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f) :
    Tendsto (fun w ↦ supNorm (fun p ↦ kantorovichHermiteOp d n w φ ψ f p - f p))
      Filter.atTop (𝓝 0) := by
  let C : ℝ := (2 : ℝ) ^ ((n : ℤ) - d) * ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
    if l + multiAbs j = n then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
      supNorm (mixedPartial l j f) * (absMoment φ l + absMoment φ 0) *
      ∏ i : Fin d, (absMoment (ψ i) (j i) + absMoment (ψ i) 0) else 0
  have hpt {w : ℝ} (hw : 0 < w) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      |kantorovichHermiteOp d n w φ ψ f p - f p| ≤ C / w ^ n := by
    rw [← centeredError_eq_kantorovichHermiteOp_sub_of_isMixedCb hw hφ hψ hf p]
    exact (abs_centeredError_le_of_bdd hw hφ.2.2 (fun i ↦ (hψ i).2.2) hf.1
      (fun l j hlj ↦ (hf.2 l j hlj.le).2) p).trans_eq (by dsimp [C]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa [div_eq_mul_inv]
    using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn.ne')).const_mul C)
    (Eventually.of_forall fun _ ↦ supNorm_nonneg _) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
  exact supNorm_le ((abs_nonneg _).trans (hpt hw (0, 0))) (hpt hw)

private def tentAt (m : ℕ) (x : ℝ) : ℝ := max 0 (1 - (2 : ℝ) ^ (m + 1) * |x - (m + 1 : ℝ)|)

private lemma tentAt_eq_zero_of_abs_ge {m : ℕ} {x : ℝ} (hx : 1 / 2 ≤ |x - (m + 1 : ℝ)|) :
    tentAt m x = 0 := max_eq_left <| by
  have : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast Nat.le_self_pow m.succ_ne_zero 2
  nlinarith

private lemma tentAt_eq_zero_of_ne {m k : ℕ} {x : ℝ} (hmk : k ≠ m)
    (hx : |x - (m + 1 : ℝ)| < 1 / 2) : tentAt k x = 0 := by
  refine tentAt_eq_zero_of_abs_ge ?_
  have hz : (1 : ℝ) ≤ |((k : ℤ) - m : ℤ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Int.ofNat_inj.ne.2 hmk))
  push_cast at hz; rw [show (k : ℝ) - m = (x - (m + 1 : ℝ)) - (x - (k + 1 : ℝ)) by ring] at hz
  linarith [abs_sub (x - (m + 1 : ℝ)) (x - (k + 1 : ℝ))]

private lemma tsum_tentAt_le_one (x : ℝ) : (∑' m : ℕ, tentAt m x) ≤ 1 := by
  by_cases hex : ∃ m : ℕ, |x - (m + 1 : ℝ)| < 1 / 2
  · obtain ⟨m, hm⟩ := hex; rw [tsum_eq_single m fun k hk ↦ tentAt_eq_zero_of_ne hk hm]
    exact max_le zero_le_one (sub_le_self 1 (by positivity))
  · push Not at hex; simp only [fun m ↦ tentAt_eq_zero_of_abs_ge (hex m), tsum_zero]; norm_num

private lemma tsum_tentAt_continuous : Continuous fun x : ℝ ↦ ∑' m : ℕ, tentAt m x := by
  rw [continuous_iff_continuousAt]; intro x₀
  have hev : (fun x : ℝ ↦ ∑' m : ℕ, tentAt m x) =ᶠ[𝓝 x₀]
      fun x : ℝ ↦ ∑ m ∈ Finset.range (Nat.ceil (|x₀| + 2)), tentAt m x := by
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with y hy
    refine tsum_eq_sum fun m hm ↦ tentAt_eq_zero_of_abs_ge ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hm_le : |x₀| + 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hm))
    linarith [abs_sub_abs_le_abs_sub y x₀, le_abs_self y, neg_le_abs (y - (m + 1 : ℝ))]
  exact ((continuous_finsetSum _ fun _ _ ↦ continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_id.sub continuous_const).abs))).continuousAt
    ).congr_of_eventuallyEq hev

/-- Counterexample showing uniform convergence fails at order `n = 0` on `IsMixedCb d 0` even
for the symmetric cardinal B-spline kernel `B_2`. -/
theorem thm1_counterexample_at_zero (d : ℕ) :
    ∃ (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsKernelOfOrder φ 0 ∧ (∀ i : Fin d, IsKernelOfOrder (ψ i) 0) ∧ IsMixedCb d 0 f ∧
        ¬ Tendsto (fun w ↦ supNorm (fun p ↦ kantorovichHermiteOp d 0 w φ ψ f p - f p))
          Filter.atTop (𝓝 0) := by
  let B2 : ℝ → ℝ := cardinalBSpline 2
  have hB2_mom : HasMomentSeries B2 0 := HasMomentSeries.of_compactSupport_bounded
    (hasCompactSupport_cardinalBSpline 2) ⟨1, Set.forall_mem_range.2 fun x ↦ abs_le.2
      ⟨by linarith [cardinalBSpline_nonneg 2 x], cardinalBSpline_le_one 2 x⟩⟩ 0
  have hB2_kern : IsKernelOfOrder B2 0 :=
    ⟨fun u ↦ by simpa using hB2_mom.summable_algMoment (r := 0) le_rfl u,
      fun u ↦ sum_cardinalBSpline_eq_one (by norm_num) u, hB2_mom⟩
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ∑' m : ℕ, tentAt m p.1
  have hf_cont : Continuous f := tsum_tentAt_continuous.comp continuous_fst
  have hf_bdd : BddAbove (Set.range fun p ↦ |f p|) := ⟨1, Set.forall_mem_range.2 fun p ↦ abs_le.2
    ⟨by linarith [show 0 ≤ f p from tsum_nonneg fun m ↦ le_max_left (0 : ℝ) _],
      tsum_tentAt_le_one p.1⟩⟩
  have hf_cb : IsMixedCb d 0 f := ⟨contDiff_zero.2 hf_cont, fun l j hlj ↦ by
    obtain rfl : l = 0 := by omega
    have hj0 : j = 0 := funext fun i ↦
      Nat.eq_zero_of_le_zero ((le_multiAbs j i).trans (by omega))
    subst hj0; simpa only [mixedPartial_zero] using ⟨hf_cont, hf_bdd⟩⟩
  refine ⟨B2, fun _ ↦ B2, f, hB2_kern, fun _ ↦ hB2_kern, hf_cb, fun htend ↦ ?_⟩
  obtain ⟨W, hW⟩ := Metric.tendsto_atTop.1 htend (1 / 2) (by norm_num)
  let w : ℝ := max W 6; have hw6 : 6 ≤ w := le_max_right _ _; have hw0 : 0 < w := by linarith
  let m : ℕ := Nat.ceil (8 * w); let c : ℝ := (m + 1 : ℝ); let r : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
  have hm_pow : 8 * w ≤ (2 : ℝ) ^ (m + 1) := (Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.le_succ m).trans (@Nat.lt_two_pow_self (m + 1)).le)
  let pt : ℝ × EuclideanSpace ℝ (Fin d) := (c, 0)
  have hf_pt : f pt = 1 := by
    dsimp [f, pt, c]; rw [tsum_eq_single m fun k hk ↦ tentAt_eq_zero_of_ne hk (by norm_num)]
    simp [tentAt]
  have hterm_le (km : ℤ × (Fin d → ℤ)) : kantorovichTerm d 0 w B2 (fun _ ↦ B2) f pt km ≤
      (B2 (w * pt.1 - km.1) * ∏ i : Fin d, B2 (w * pt.2 i - km.2 i)) * (1 / 4) := by
    rw [kantorovichTerm_def]
    have hK0 : 0 ≤ B2 (w * pt.1 - km.1) * ∏ i : Fin d, B2 (w * pt.2 i - km.2 i) := mul_nonneg
      (cardinalBSpline_nonneg 2 _) (Finset.prod_nonneg fun _ _ ↦ cardinalBSpline_nonneg 2 _)
    by_cases hB0 : B2 (w * pt.1 - km.1) = 0
    · simp [hB0]
    · have hkm_abs : |w * pt.1 - km.1| ≤ 3 / 2 := by
        by_contra! hgt; exact hB0 (cardinalBSpline_eq_zero_of_abs_gt (by norm_num; exact hgt))
      let ind : ℝ → ℝ := (Set.Icc (c - r) (c + r)).indicator fun _ ↦ (1 : ℝ)
      have hpt_f u (hu : u ∈ boxInterval w km.1) : f (u, 0) ≤ ind u := by
        rw [boxInterval_def, Set.mem_Icc] at hu
        have h1 := (div_le_iff₀ hw0).1 hu.1; have h2 := (le_div_iff₀ hw0).1 hu.2
        have h3 := abs_le.1 hkm_abs; dsimp only [pt] at h3
        have huc : |u - c| < 1 / 2 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
        change (∑' k : ℕ, tentAt k u) ≤ ind u
        rw [tsum_eq_single m fun k hk ↦ tentAt_eq_zero_of_ne hk huc]; dsimp [ind]
        by_cases hin : u ∈ Set.Icc (c - r) (c + r)
        · rw [Set.indicator_of_mem hin]; exact max_le zero_le_one (sub_le_self 1 (by positivity))
        · rw [Set.indicator_of_notMem hin, Set.mem_Icc, not_and_or, not_le, not_le] at *
          have hgt : r < |u - c| := by
            rcases hin with h | h <;> linarith [neg_le_abs (u - c), le_abs_self (u - c)]
          have h1 : (2 : ℝ) ^ (m + 1) * r = 1 := by dsimp [r]; rw [← mul_pow]; norm_num
          exact (max_eq_left (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1)])).le
      have hint : Integrable ind :=
        (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
      have h1d : ∫ u in boxInterval w km.1, f (u, 0) ≤ 2 * r :=
        (MeasureTheory.setIntegral_mono_on ((hf_cont.comp
          (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
          (isCompact_boxInterval w km.1)) hint.integrableOn
          (measurableSet_boxInterval w km.1) hpt_f).trans ((MeasureTheory.setIntegral_le_integral
            hint (Eventually.of_forall (Set.indicator_nonneg fun _ _ ↦ zero_le_one))).trans_eq
            (by simp only [ind, integral_indicator measurableSet_Icc, setIntegral_const,
              Real.volume_real_Icc, smul_eq_mul, mul_one, show (c + r) - (c - r) = 2 * r by ring,
              max_eq_left (by positivity : 0 ≤ 2 * r)]))
      refine mul_le_mul_of_nonneg_left ?_ hK0
      simp_rw [show ∀ u v, taylorPoly d 0 f (u, v) pt = f (u, 0) * (1 : ℝ) from fun u v ↦ by
          rw [taylorPoly_zero]; dsimp [f]; ring,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
      rw [pow_succ, show ∀ A B : ℝ, w ^ d * w * (A * B) = w * A * (w ^ d * B) from
        fun _ _ ↦ by ring, setIntegral_boxCube_const hw0 km.2, mul_one]
      exact (mul_le_mul_of_nonneg_left h1d hw0.le).trans ((show w * (2 * r) = (2 * w) /
        (2 : ℝ) ^ (m + 1) by dsimp [r]; rw [inv_pow]; ring).symm ▸ (div_le_div_of_nonneg_left
        (by positivity) (by positivity) hm_pow).trans_eq (by field_simp; norm_num))
  have hop_le : kantorovichHermiteOp d 0 w B2 (fun _ ↦ B2) f pt ≤ 1 / 4 := by
    rw [kantorovichHermiteOp_def]
    refine ((summable_kantorovichTerm_of_isMixedCb hw0 hB2_mom (fun _ ↦ hB2_mom) hf_cb pt
      ).tsum_le_tsum hterm_le ((summable_prod_kernel hB2_mom (fun _ ↦ hB2_mom) w pt.1 pt.2
      ).mul_right (1 / 4 : ℝ))).trans_eq ?_
    rw [tsum_mul_right, tsum_prod_kernel_eq_one hB2_kern (fun _ ↦ hB2_kern) w pt.1 pt.2, one_mul]
  have hbdd_diff : BddAbove (Set.range fun q ↦
      |kantorovichHermiteOp d 0 w B2 (fun _ ↦ B2) f q - f q|) :=
    ⟨supNorm (kantorovichHermiteOp d 0 w B2 (fun _ ↦ B2) f) + supNorm f,
      Set.forall_mem_range.2 fun q ↦ (abs_sub _ _).trans (add_le_add (abs_le_supNorm
        (bddAbove_kantorovichHermiteOp_of_isMixedCb hw0 hB2_mom (fun _ ↦ hB2_mom) hf_cb) q)
        (abs_le_supNorm hf_bdd q))⟩
  have hlt := hW w (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)] at hlt
  linarith [(show (3 / 4 : ℝ) ≤ |kantorovichHermiteOp d 0 w B2 (fun _ ↦ B2) f pt - f pt| by
    rw [hf_pt, abs_of_nonpos (by linarith)]; linarith).trans (abs_le_supNorm hbdd_diff pt)]

end DirectConvergence

section ConvergenceRates

/-- Little-o uniform convergence rate `‖K_{n,w}^{φ,ψ} f - f‖_∞ = o(w⁻ⁿ)` on `IsMixedCu d n`
for every order `n : ℕ`. -/
theorem thm2_i {d n : ℕ} {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ : IsKernelOfOrder φ n) (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) :
    Tendsto (fun w ↦ w ^ n * supNorm (fun p ↦ kantorovichHermiteOp d n w φ ψ f p - f p))
      Filter.atTop (𝓝 0) := by
  refine (tendsto_supNorm_centeredError hφ.2.2 (fun i ↦ (hψ i).2.2) hf).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
  congr 2; ext p; exact centeredError_eq_kantorovichHermiteOp_sub hw hφ hψ hf p

/-- Quantitative uniform rate of convergence on `IsMixedCu d n` in terms of the anisotropic
modulus of continuity `modulusOfContinuity`. -/
theorem thm2_ii {d n : ℕ} {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ : IsKernelOfOrder φ n) (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ1 : eAbsMoment φ (n + 1) < ∞) (hψ1 : ∀ i : Fin d, eAbsMoment (ψ i) (n + 1) < ∞)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) :
    supNorm (fun p ↦ kantorovichHermiteOp d n w φ ψ f p - f p) ≤
      ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
            if l + multiAbs j = n then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w) *
                (absMoment φ (l + 1) + 2 * absMoment φ l + absMoment φ 1 + 2 * absMoment φ 0) *
                ∏ i : Fin d,
                  (absMoment (ψ i) (j i + 1) + 2 * absMoment (ψ i) (j i) +
                    absMoment (ψ i) 1 + 2 * absMoment (ψ i) 0)
            else 0 := by
  rw [show (fun p ↦ kantorovichHermiteOp d n w φ ψ f p - f p) = centeredError d n w φ ψ f from
    funext fun p ↦ (centeredError_eq_kantorovichHermiteOp_sub hw hφ hψ hf p).symm]
  exact supNorm_centeredError_le_modulusOfContinuity hw hφ.2.2 (fun i ↦ (hψ i).2.2) hφ1 hψ1 hf

/-- Faster `O(w⁻⁽ⁿ⁺¹⁾)` uniform convergence rate on `IsMixedCb d (n + 1)`. -/
theorem thm2_iii {d n : ℕ} {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ : IsKernelOfOrder φ n) (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ1 : eAbsMoment φ (n + 1) < ∞) (hψ1 : ∀ i : Fin d, eAbsMoment (ψ i) (n + 1) < ∞)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d (n + 1) f) :
    supNorm (fun p ↦ kantorovichHermiteOp d n w φ ψ f p - f p) ≤
      ((2 : ℝ) ^ ((n : ℤ) - d) / w ^ (n + 1)) *
        ∑ l ∈ Finset.range (n + 2),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 2)),
            if l + multiAbs j = n + 1 then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                supNorm (mixedPartial l j f) * (absMoment φ l + absMoment φ 0) *
                ∏ i : Fin d, (absMoment (ψ i) (j i) + absMoment (ψ i) 0)
            else 0 := by
  have hφe r (hr : r ≤ n + 1) := eAbsMoment_lt_top_of_le hr hφ1 hφ.2.2.2.2
  have hψe i r (hr : r ≤ n + 1) := eAbsMoment_lt_top_of_le hr (hψ1 i) (hψ i).2.2.2.2
  refine (fun hpt ↦ supNorm_le ((abs_nonneg _).trans (hpt (0, 0))) hpt) fun p ↦ ?_
  have hf_cu := hf.isMixedCu_of_lt; rw [kantorovichHermiteOp_sub_self_eq hw hφ hψ hf_cu p]
  have habs := summable_abs_kantorovichTerm_sub_self_of_isMixedCu hw hφ.2.2 (fun i ↦ (hψ i).2.2)
    hf_cu p
  let B l j (km : ℤ × (Fin d → ℤ)) : ℝ := if l + multiAbs j = n + 1 then
    (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * ((2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - (d + 1))
      / w ^ (n + 1)) * supNorm (mixedPartial l j f) * (|φ (w * p.1 - km.1)| *
      (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) * (|w * p.1 - km.1| ^ l + 1) *
      ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) else 0
  have hBs l j : Summable (B l j) := by dsimp only [B]; split_ifs with hlj; exacts
    [(summable_prod_kernel_abs hlj.le hφe hψe w p.1 p.2).mul_left _, summable_zero]
  have hpt km : |φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
      (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        taylorPoly d n f (u, v) p - f p)| ≤
      ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1), B l j km :=
    abs_kernel_box_pow_le hw φ ψ (fun l j ↦ supNorm (mixedPartial l j f))
      (fun _ _ _ ↦ supNorm_nonneg _) p km ((continuous_taylorPoly_center hf_cu.1 p).sub
      continuous_const).continuousOn fun u _ v _ ↦ hf.abs_taylorPoly_sub_self_le_succ (u, v) p
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using
    habs)).trans ((habs.tsum_le_tsum hpt (summable_sum fun _ _ ↦ summable_sum fun _ _ ↦
      hBs _ _)).trans ?_)
  rw [Summable.tsum_finsetSum fun _ _ ↦ summable_sum fun _ _ ↦ hBs _ _, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [Summable.tsum_finsetSum fun _ _ ↦ hBs _ _, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp only [B]; split_ifs with hlj
  · rw [tsum_mul_left, show ((n + 1 : ℕ) : ℤ) - ((d : ℤ) + 1) = (n : ℤ) - d by omega]
    exact (mul_le_mul_of_nonneg_left (tsum_prod_kernel_abs_le hlj.le hφe hψe w p.1 p.2)
      (mul_nonneg (by positivity) (supNorm_nonneg _))).trans_eq (by ring)
  · simp

end ConvergenceRates

section Voronovskaja

/-- Asymptotic Voronovskaja limit expression for `K_{n,w}^{φ,ψ} f` with discrete kernel
moment sequences `cg` and `ch`. -/
@[nolint defsWithUnderscore]
def voronovskajaLimit (d n : ℕ) (cg : ℕ → ℝ) (ch : Fin d → ℕ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l ∈ Finset.range (n + 2),
    ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 2)),
      if l + multiAbs j = n + 1 then
        ((-1 : ℝ) ^ n / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          (∑ c ∈ Finset.range (l + 1),
            ∑ d' ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (j i + 1)),
              (l.choose c : ℝ) * (multiChoose j d' : ℝ) *
                (cg c / ((l - c + 1 : ℕ) : ℝ)) *
                (∏ i : Fin d, ch i (d' i) / ((j i - d' i + 1 : ℕ) : ℝ))) *
          mixedPartial l j f p
      else 0

/-- Definitional unfolding of `voronovskajaLimit`. -/
theorem voronovskajaLimit_def (d n : ℕ) (cg : ℕ → ℝ) (ch : Fin d → ℕ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    voronovskajaLimit d n cg ch f p =
      ∑ l ∈ Finset.range (n + 2),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 2)),
          if l + multiAbs j = n + 1 then
            ((-1 : ℝ) ^ n / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              (∑ c ∈ Finset.range (l + 1),
                ∑ d' ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (j i + 1)),
                  (l.choose c : ℝ) * (multiChoose j d' : ℝ) *
                    (cg c / ((l - c + 1 : ℕ) : ℝ)) *
                    (∏ i : Fin d, ch i (d' i) / ((j i - d' i + 1 : ℕ) : ℝ))) *
              mixedPartial l j f p
          else 0 := by
  rw [voronovskajaLimit]

private def voroTerm (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) (l : ℕ) (j : Fin d → ℕ) :
    ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
  if l + multiAbs j = n + 1 then ((-1 : ℝ) ^ n / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
    mixedPartial l j f pt * (q.1 - pt.1) ^ l * multiPow (fun i ↦ q.2 i - pt.2 i) j else 0

private lemma continuous_voroTerm (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) (l : ℕ) (j : Fin d → ℕ) :
    Continuous (voroTerm d n f pt l j) := by
  change Continuous fun q ↦ voroTerm d n f pt l j q; simp_rw [voroTerm]; split_ifs
  · exact (continuous_const.mul ((continuous_fst.sub continuous_const).pow l)).mul
      (continuous_finsetProd _ fun i _ ↦ (((EuclideanSpace.proj i).continuous.comp
        continuous_snd).sub continuous_const).pow (j i))
  · exact continuous_const

private def voronovskajaConstPoly (d n : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
  ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1), voroTerm d n f pt l j q

private lemma continuous_voronovskajaConstPoly (d n : ℕ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun q ↦ voronovskajaConstPoly d n f pt q) := by
  simp_rw [voronovskajaConstPoly]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ continuous_voroTerm ..

private lemma cont_seg_mixed {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) {l : ℕ} {j : Fin d → ℕ} (hlj : l + multiAbs j ≤ n + 1)
    (q pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous fun t : ℝ ↦ mixedPartial l j f (q + t • (pt - q)) :=
  (contDiff_zero.1 (mixedPartial_contDiff (m := 0) l j hf (by norm_cast; omega))).comp
    (continuous_const.add (continuous_id.smul continuous_const))

private lemma taylorPoly_sub_self_sub_voronovskajaConstPoly {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (n + 1) f)
    (q pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    (taylorPoly d n f q pt - f pt) - voronovskajaConstPoly d n f pt q =
      - ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1),
        if l + multiAbs j = n + 1 then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          ((n + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n *
            (mixedPartial l j f (q + t • (pt - q)) - mixedPartial l j f pt)) *
          (pt.1 - q.1) ^ l * multiPow (fun i ↦ pt.2 i - q.2 i) j else 0 := by
  rw [taylorPoly_sub_self_eq hf q pt, voronovskajaConstPoly,
    show ∀ A B : ℝ, (-A) - B = -(A + B) from fun _ _ ↦ by ring]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [voroTerm]; split_ifs with hlj
  · have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hint_c : (n + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * mixedPartial l j f pt =
        mixedPartial l j f pt := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_dt]; field_simp
    have hpow1 : (pt.1 - q.1) ^ l = (-1 : ℝ) ^ l * (q.1 - pt.1) ^ l := by
      rw [show pt.1 - q.1 = -(q.1 - pt.1) by ring, neg_pow]
    have hpow2 : multiPow (fun i ↦ pt.2 i - q.2 i) j =
        (-1 : ℝ) ^ multiAbs j * multiPow (fun i ↦ q.2 i - pt.2 i) j := by
      calc multiPow (fun i ↦ pt.2 i - q.2 i) j
          = ∏ i : Fin d, (-1 : ℝ) ^ j i * (q.2 i - pt.2 i) ^ j i := by
            simp only [multiPow_def]; exact Finset.prod_congr rfl fun i _ ↦ by
              rw [show pt.2 i - q.2 i = -(q.2 i - pt.2 i) by ring, neg_pow]
        _ = (-1 : ℝ) ^ multiAbs j * multiPow (fun i ↦ q.2 i - pt.2 i) j := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← multiAbs_def, multiPow_def]
    have hsign : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ l * (-1 : ℝ) ^ multiAbs j) := by
      rw [← pow_add, hlj, pow_succ]; ring
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ n * mixedPartial l j f (q + t • (pt - q))) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow n).mul
        (cont_seg_mixed hf hlj.le q pt)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n * mixedPartial l j f pt) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow n).mul continuous_const).intervalIntegrable 0 1
    rw [show (∫ t in (0 : ℝ)..1, (1 - t) ^ n *
          (mixedPartial l j f (q + t • (pt - q)) - mixedPartial l j f pt)) =
        (∫ t in (0 : ℝ)..1, (1 - t) ^ n * mixedPartial l j f (q + t • (pt - q))) -
          ∫ t in (0 : ℝ)..1, (1 - t) ^ n * mixedPartial l j f pt from
        (intervalIntegral.integral_congr fun t _ ↦ by ring).trans
          (intervalIntegral.integral_sub hi1 hi2), mul_sub, hint_c, hpow1, hpow2, hsign]; ring
  · simp

private lemma abs_R_rem_le_of_seg {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (M : ℕ → (Fin d → ℕ) → ℝ)
    (q pt : ℝ × EuclideanSpace ℝ (Fin d))
    (hM : ∀ l j, l + multiAbs j = n + 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |mixedPartial l j f (q + t • (pt - q)) - mixedPartial l j f pt| ≤ M l j) :
    |(taylorPoly d n f q pt - f pt) - voronovskajaConstPoly d n f pt q| ≤
      ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1),
        if l + multiAbs j = n + 1 then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          M l j * |pt.1 - q.1| ^ l * multiPow (fun i ↦ |pt.2 i - q.2 i|) j else 0 := by
  rw [taylorPoly_sub_self_sub_voronovskajaConstPoly hf q pt, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  split_ifs with hlj
  · have hi1 : IntervalIntegrable (fun t : ℝ ↦ |(1 - t) ^ n *
        (mixedPartial l j f (q + t • (pt - q)) - mixedPartial l j f pt)|) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow n).mul
        ((cont_seg_mixed hf hlj.le q pt).sub continuous_const)).abs.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n * M l j) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow n).mul continuous_const).intervalIntegrable 0 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hb : |(n + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n *
        (mixedPartial l j f (q + t • (pt - q)) - mixedPartial l j f pt)| ≤ M l j := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
        zero_le_one).trans ((intervalIntegral.integral_mono_on zero_le_one hi1 hi2 fun t ht ↦ by
          have h1t : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.2 ht.2) n
          rw [abs_mul, abs_of_nonneg h1t]; exact mul_le_mul_of_nonneg_left (hM l j hlj t ht) h1t
          ).trans_eq (by rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_dt])))
        (by positivity)).trans_eq (by field_simp)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))), abs_pow, abs_multiPow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (by positivity)) (by positivity)) (multiPow_nonneg (fun _ ↦ abs_nonneg _) j)
  · simp

private lemma w_mul_integral_sub_box_pow {w : ℝ} (hw : 0 < w) (k : ℤ) (a : ℕ) :
    w * ∫ u in boxInterval w k, (u - (k : ℝ) / w) ^ a = 1 / (w ^ a * ((a + 1 : ℕ) : ℝ)) := by
  have hw0 := hw.ne'; have ha0 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [setIntegral_boxInterval_eq hw k,
    intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s ^ a) ((k : ℝ) / w), sub_self,
    show ((k : ℝ) + 1) / w - (k : ℝ) / w = 1 / w by ring, integral_pow,
    zero_pow (Nat.succ_ne_zero a), sub_zero, one_div, inv_pow, pow_succ]; push_cast; field_simp

private lemma w_mul_integral_sub_pow_expand {w : ℝ} (hw : 0 < w) (x : ℝ) (k : ℤ) (l : ℕ) :
    w * ∫ u in boxInterval w k, (u - x) ^ l = ∑ c ∈ Finset.range (l + 1), (l.choose c : ℝ) *
      (1 / w ^ l) * (((k : ℝ) - w * x) ^ c / ((l - c + 1 : ℕ) : ℝ)) := by
  have hfun : (fun u : ℝ ↦ (u - x) ^ l) = fun u ↦ ∑ c ∈ Finset.range (l + 1),
      ((l.choose c : ℝ) * ((k : ℝ) / w - x) ^ c) * (u - (k : ℝ) / w) ^ (l - c) := by
    ext u; rw [show u - x = ((k : ℝ) / w - x) + (u - (k : ℝ) / w) by ring, add_pow]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hint (c : ℕ) : IntegrableOn (fun u : ℝ ↦ ((l.choose c : ℝ) * ((k : ℝ) / w - x) ^ c) *
      (u - (k : ℝ) / w) ^ (l - c)) (boxInterval w k) volume := ((continuous_const.mul
    ((continuous_id.sub continuous_const).pow (l - c))).continuousOn).integrableOn_compact
    (isCompact_boxInterval w k)
  rw [hfun, MeasureTheory.integral_finsetSum _ fun c _ ↦ hint c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_; have hw0 := hw.ne'
  rw [MeasureTheory.integral_const_mul, mul_left_comm, w_mul_integral_sub_box_pow hw k (l - c),
    show ((k : ℝ) / w - x) ^ c = ((k : ℝ) - w * x) ^ c / w ^ c by
      rw [← div_pow, show ((k : ℝ) - w * x) / w = (k : ℝ) / w - x by field_simp],
    show (l.choose c : ℝ) * (((k : ℝ) - w * x) ^ c / w ^ c) * (1 / (w ^ (l - c) *
        ((l - c + 1 : ℕ) : ℝ))) = (l.choose c : ℝ) * (1 / (w ^ c * w ^ (l - c))) *
      (((k : ℝ) - w * x) ^ c / ((l - c + 1 : ℕ) : ℝ)) by ring,
    ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))]

private lemma wd_mul_integral_multiPow_sub_expand {d : ℕ} {w : ℝ} (hw : 0 < w)
    (y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) (j : Fin d → ℕ) :
    w ^ d * ∫ v in boxCube w m, multiPow (fun i ↦ v i - y i) j =
      ∑ d' ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (j i + 1)),
        (multiChoose j d' : ℝ) * (1 / w ^ multiAbs j) *
          ∏ i : Fin d, ((m i : ℝ) - w * y i) ^ (d' i) / ((j i - d' i + 1 : ℕ) : ℝ) := by
  simp_rw [multiPow_def]; rw [setIntegral_boxCube_prod w m (fun i r ↦ (r - y i) ^ j i),
    show w ^ d = ∏ _i : Fin d, w by simp, ← Finset.prod_mul_distrib]
  simp_rw [fun i ↦ w_mul_integral_sub_pow_expand hw (y i) (m i) (j i)]
  rw [Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun d' _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Nat.cast_prod, ← multiChoose_def, Finset.prod_div_distrib, Finset.prod_const_one,
    Finset.prod_pow_eq_pow_sum, ← multiAbs_def]

private lemma tsum_voronovskajaConstPoly_eq {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg : HasMomentSeries g (n + 1)) (hh : ∀ i : Fin d, HasMomentSeries (h i) (n + 1))
    (hg_const : ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment g r u = c)
    (hh_const : ∀ i : Fin d, ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment (h i) r u = c)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    Summable (fun km : ℤ × (Fin d → ℤ) ↦
      g (w * pt.1 - km.1) * (∏ i : Fin d, h i (w * pt.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          voronovskajaConstPoly d n f pt (u, v))) ∧
    (∑' km : ℤ × (Fin d → ℤ),
      g (w * pt.1 - km.1) * (∏ i : Fin d, h i (w * pt.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          voronovskajaConstPoly d n f pt (u, v))) =
      (1 / w ^ (n + 1)) * voronovskajaLimit d n
        (fun c ↦ algMoment g c 0) (fun i r ↦ algMoment (h i) r 0) f pt := by
  let coeff l j c d' : ℝ := ((-1 : ℝ) ^ n / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
    mixedPartial l j f pt * (l.choose c : ℝ) * (multiChoose j d' : ℝ) *
    (1 / ((l - c + 1 : ℕ) : ℝ)) * (∏ i : Fin d, ((j i - d' i + 1 : ℕ) : ℝ)⁻¹) * (1 / w ^ (n + 1))
  let kern (c : ℕ) (d' : Fin d → ℕ) (km : ℤ × (Fin d → ℤ)) : ℝ := (((km.1 : ℝ) - w * pt.1) ^ c *
    g (w * pt.1 - km.1)) * ∏ i : Fin d, (((km.2 i : ℝ) - w * pt.2 i) ^ (d' i) *
      h i (w * pt.2 i - km.2 i))
  have hsum_cd {l j c d'} (hlj : l + multiAbs j = n + 1) (hc : c ∈ Finset.range (l + 1))
      (hd' : d' ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (j i + 1))) :
      Summable (kern c d') ∧ (∑' km : ℤ × (Fin d → ℤ), kern c d' km) =
        algMoment g c 0 * ∏ i : Fin d, algMoment (h i) (d' i) 0 := by
    have hc' : c ≤ n + 1 := by have := Finset.mem_range.1 hc; omega
    have hd'' i : d' i ≤ n + 1 := by
      have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hd' i); have := le_multiAbs j i; omega
    have h1 : Summable fun k : ℤ ↦ ‖((k : ℝ) - w * pt.1) ^ c * g (w * pt.1 - k)‖ := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_sub_comm (_ : ℝ) (w * pt.1)] using
        (hg.mono hc').1 (w * pt.1)
    have h2_c i : Summable fun m : ℤ ↦ |((m : ℝ) - w * pt.2 i) ^ (d' i) * h i (w * pt.2 i - m)| :=
      by simpa only [abs_mul, abs_pow, abs_sub_comm (_ : ℝ) (w * pt.2 i)] using
        ((hh i).mono (hd'' i)).1 (w * pt.2 i)
    have h2 : Summable fun m : Fin d → ℤ ↦ ‖∏ i : Fin d, (((m i : ℝ) - w * pt.2 i) ^ (d' i) *
        h i (w * pt.2 i - m i))‖ := by
      simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod h2_c
    refine ⟨summable_mul_of_summable_norm h1 h2, ?_⟩
    rw [← tsum_mul_tsum_of_summable_norm h1 h2, tsum_pi_fintype_prod h2_c]
    simp_rw [← algMoment_def]
    obtain ⟨cg, hcg⟩ := hg_const c hc'; rw [hcg (w * pt.1), ← hcg 0]
    exact congr_arg _ (Finset.prod_congr rfl fun i _ ↦ by
      obtain ⟨ch, hch⟩ := hh_const i (d' i) (hd'' i); rw [hch (w * pt.2 i), ← hch 0])
  let T_piece l j (km : ℤ × (Fin d → ℤ)) : ℝ := if l + multiAbs j = n + 1 then
    ∑ c ∈ Finset.range (l + 1), ∑ d' ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (j i + 1)),
      coeff l j c d' * kern c d' km else 0
  have hT_s l j : Summable (T_piece l j) := by
    dsimp only [T_piece]; split_ifs with hlj
    exacts [summable_sum fun _ hc ↦ summable_sum fun _ hd' ↦ (hsum_cd hlj hc hd').1.mul_left _,
      summable_zero]
  have hbox_eq (km : ℤ × (Fin d → ℤ)) : g (w * pt.1 - km.1) *
      (∏ i : Fin d, h i (w * pt.2 i - km.2 i)) * (w ^ (d + 1) * ∫ u in boxInterval w km.1,
        ∫ v in boxCube w km.2, voronovskajaConstPoly d n f pt (u, v)) =
      ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1), T_piece l j km := by
    simp_rw [voronovskajaConstPoly]
    rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun l _ ↦
      (continuous_finsetSum _ fun j _ ↦ continuous_voroTerm d n f pt l j).continuousOn]
    simp_rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun j _ ↦
      (continuous_voroTerm d n f pt _ j).continuousOn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [T_piece]; simp_rw [voroTerm]; split_ifs with hlj
    · have hfac : (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            ((-1 : ℝ) ^ n / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              mixedPartial l j f pt * (u - pt.1) ^ l * multiPow (fun i ↦ v i - pt.2 i) j) =
          ((-1 : ℝ) ^ n / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * mixedPartial l j f pt *
            ((∫ u in boxInterval w km.1, (u - pt.1) ^ l) *
              ∫ v in boxCube w km.2, multiPow (fun i ↦ v i - pt.2 i) j) := by
        simp_rw [mul_assoc, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
      rw [hfac, pow_succ, show ∀ A B C D : ℝ,
          A * ((w ^ d * w) * (B * (C * D))) = A * B * ((w * C) * (w ^ d * D)) from
          fun _ _ _ _ ↦ by ring, w_mul_integral_sub_pow_expand hw pt.1 km.1 l,
        wd_mul_integral_multiPow_sub_expand hw pt.2 km.2 j, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun
        d' _ ↦ ?_
      dsimp only [coeff, kern]; simp only [div_eq_mul_inv, Finset.prod_mul_distrib]
      rw [← show (w ^ l)⁻¹ * (w ^ multiAbs j)⁻¹ = (w ^ (n + 1))⁻¹ by
        rw [← mul_inv, ← pow_add, hlj]]; ring
    · simp
  refine ⟨(summable_sum fun _ _ ↦ summable_sum fun _ _ ↦ hT_s _ _).congr
    fun km ↦ (hbox_eq km).symm, ?_⟩
  simp_rw [hbox_eq]
  rw [Summable.tsum_finsetSum fun _ _ ↦ summable_sum fun _ _ ↦ hT_s _ _, voronovskajaLimit_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Summable.tsum_finsetSum fun _ _ ↦ hT_s _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [T_piece]; split_ifs with hlj
  · rw [Summable.tsum_finsetSum fun _ hc ↦ summable_sum fun _ hd' ↦
      (hsum_cd hlj hc hd').1.mul_left _]
    simp only [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Summable.tsum_finsetSum fun _ hd' ↦ (hsum_cd hlj hc hd').1.mul_left _]
    refine Finset.sum_congr rfl fun d' hd' ↦ ?_; rw [tsum_mul_left, (hsum_cd hlj hc hd').2]
    dsimp only [coeff]; simp only [div_eq_mul_inv, Finset.prod_mul_distrib]; ring
  · simp

private lemma dist_lt_of_coord_le {d : ℕ} {η : ℝ} (hη : 0 < η)
    {a b : ℝ × EuclideanSpace ℝ (Fin d)} (h1 : |a.1 - b.1| ≤ η / (Real.sqrt d + 2))
    (h2 : ∀ i : Fin d, |a.2 i - b.2 i| ≤ η / (Real.sqrt d + 2)) : dist a b < η := by
  set δ : ℝ := η / (Real.sqrt d + 2); have hδ : 0 < δ := div_pos hη (by positivity)
  refine max_lt (Real.dist_eq a.1 b.1 ▸ h1.trans_lt (div_lt_self hη
    (by linarith [Real.sqrt_nonneg d]))) ?_
  rw [EuclideanSpace.dist_eq]
  have hsq : ∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := (Finset.sum_le_sum
    (g := fun _ ↦ δ ^ 2) fun i _ ↦ by
      rw [Real.dist_eq, sq_le_sq, abs_abs, abs_of_pos hδ]; exact h2 i).trans_eq (by simp)
  calc √(∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2) ≤ √((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsq
    _ < (Real.sqrt d + 2) * δ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ.le]; nlinarith
    _ = η := by dsimp [δ]; field_simp

/-- Voronovskaja-type asymptotic formula for `centeredError d n w g h f pt` under order-`(n + 1)`
moment series, constant algebraic moments up to order `n + 1`, and `IsMixedCb d (n + 1)`. -/
theorem tendsto_wn_succ_mul_centeredError {d n : ℕ} {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg : HasMomentSeries g (n + 1)) (hh : ∀ i : Fin d, HasMomentSeries (h i) (n + 1))
    (hg_const : ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment g r u = c)
    (hh_const : ∀ i : Fin d, ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment (h i) r u = c)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d (n + 1) f)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun w ↦ w ^ (n + 1) * centeredError d n w g h f pt) Filter.atTop
      (𝓝 (voronovskajaLimit d n (fun c ↦ algMoment g c 0) (fun i r ↦ algMoment (h i) r 0)
        f pt)) := by
  let R_rem (p q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
    (taylorPoly d n f q p - f p) - voronovskajaConstPoly d n f p q
  let T_rem (w : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) : ℝ :=
    g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
      (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, R_rem p (u, v))
  have hR_cont p : Continuous (R_rem p) := ((continuous_taylorPoly_center
    (hf.1.of_le (by exact_mod_cast Nat.le_succ n)) p).sub continuous_const).sub
    (continuous_voronovskajaConstPoly d n f p)
  have hge r (hr : r ≤ n + 1) : eAbsMoment g r < ∞ := (hg.mono hr).eAbsMoment_lt_top
  have hhe i r (hr : r ≤ n + 1) : eAbsMoment (h i) r < ∞ := ((hh i).mono hr).eAbsMoment_lt_top
  have hglob w (hw : 0 < w) p (_ : p = pt) km : |T_rem w p km| ≤
      ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1), if l + multiAbs j = n + 1 then
        (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * ((2 : ℝ) ^ ((n + 1 : ℤ) - (d + 1)) /
          w ^ (n + 1)) * (2 * supNorm (mixedPartial l j f)) * (|g (w * p.1 - km.1)| *
          (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) * (|w * p.1 - km.1| ^ l + 1) *
          ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) else 0 :=
    abs_kernel_box_pow_le hw g h (fun l j ↦ 2 * supNorm (mixedPartial l j f))
      (fun _ _ _ ↦ mul_nonneg zero_le_two (supNorm_nonneg _)) p km (hR_cont p).continuousOn
      fun u _ v _ ↦ abs_R_rem_le_of_seg hf.1 (fun l j ↦ 2 * supNorm (mixedPartial l j f))
        (u, v) p fun l j hlj _ _ ↦ (abs_sub _ _).trans ((add_le_add
          (abs_le_supNorm (hf.2 l j hlj.le).2 _) (abs_le_supNorm (hf.2 l j hlj.le).2 p)).trans_eq
          (by ring))
  have hTs w (hw : 0 < w) p (hp : p = pt) : Summable fun km ↦ |T_rem w p km| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hglob w hw p hp) (summable_sum fun _ _ ↦
      summable_sum fun _ _ ↦ by split_ifs with hlj; exacts
        [(summable_prod_kernel_abs hlj.le hge hhe w p.1 p.2).mul_left _, summable_zero])
  have hloc ε₀ (hε₀ : 0 < ε₀) : ∃ δ > 0, ∃ W₀ ≥ (1 : ℝ), ∀ w ≥ W₀, ∀ p, p = pt → ∀ km,
      (|p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧ ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2) →
      |T_rem w p km| ≤ ∑ l ∈ Finset.range (n + 2), ∑ j ∈ multiBox d (n + 1),
        if l + multiAbs j = n + 1 then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          ((2 : ℝ) ^ ((n + 1 : ℤ) - (d + 1)) / w ^ (n + 1)) * ε₀ * (|g (w * p.1 - km.1)| *
          (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) * (|w * p.1 - km.1| ^ l + 1) *
          ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) else 0 := by
    have hex (x : ℕ × (Fin d → ℕ)) : ∃ η > 0, ∀ q, dist q pt < η → x.1 + multiAbs x.2 = n + 1 →
        |mixedPartial x.1 x.2 f q - mixedPartial x.1 x.2 f pt| < ε₀ := by
      by_cases hx : x.1 + multiAbs x.2 = n + 1
      · obtain ⟨η, hη0, hη⟩ := Metric.continuousAt_iff.1
          ((hf.2 x.1 x.2 hx.le).1.continuousAt (x := pt)) ε₀ hε₀
        exact ⟨η, hη0, fun q hq _ ↦ Real.dist_eq _ _ ▸ hη hq⟩
      · exact ⟨1, one_pos, fun _ _ h ↦ absurd h hx⟩
    let s := Finset.range (n + 2) ×ˢ multiBox d (n + 1)
    have hne : s.Nonempty := ⟨(0, 0), by simp [s, multiBox]⟩
    let η : ℝ := s.inf' hne fun x ↦ Classical.choose (hex x)
    have hη : 0 < η := (Finset.lt_inf'_iff hne).2 fun x _ ↦ (Classical.choose_spec (hex x)).1
    let δ : ℝ := η / (Real.sqrt d + 2)
    refine ⟨δ, div_pos hη (by positivity), max 1 (2 / δ), le_max_left _ _,
      fun w hw p hp km hkm ↦ ?_⟩
    rw [hp] at hkm ⊢
    have hw_pos : 0 < w := by linarith [le_max_left (1 : ℝ) (2 / δ)]
    have hw_delta : 1 / w ≤ δ / 2 := (one_div_le_one_div_of_le (by positivity)
      ((le_max_right _ _).trans hw)).trans_eq (by field_simp)
    have hbox {z u : ℝ} {k : ℤ} (hz : z ∈ boxInterval w k) (hk : |u - (k : ℝ) / w| ≤ δ / 2) :
        |z - u| ≤ δ := by
      rw [boxInterval_def, Set.mem_Icc] at hz
      have h1 : |z - (k : ℝ) / w| ≤ 1 / w := abs_le.2
        ⟨by linarith [hz.1, one_div_nonneg.2 hw_pos.le], by linarith [hz.2, add_div (k : ℝ) 1 w]⟩
      linarith [abs_sub_le z ((k : ℝ) / w) u, abs_sub_comm ((k : ℝ) / w) u]
    have hseg {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hab : |a - b| ≤ δ) :
        |(a + t * (b - a)) - b| ≤ δ := by
      rw [show (a + t * (b - a)) - b = (1 - t) * (a - b) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans hab
    refine abs_kernel_box_pow_le hw_pos g h (fun _ _ ↦ ε₀) (fun _ _ _ ↦ hε₀.le) pt km
      (hR_cont pt).continuousOn fun u hu v hv ↦ abs_R_rem_le_of_seg hf.1 (fun _ _ ↦ ε₀)
        (u, v) pt fun l j hlj t ht ↦ ((Classical.choose_spec (hex (l, j))).2 _
          ((dist_lt_of_coord_le (a := (u, v) + t • (pt - (u, v))) (b := pt) hη
            (by simpa [smul_eq_mul] using hseg ht (hbox hu hkm.1))
            (fun i ↦ by simpa [smul_eq_mul] using hseg ht (hbox (hv i) (hkm.2 i)))).trans_le
            (Finset.inf'_le _ (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
              Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2
                (lt_of_le_of_lt ((le_multiAbs j i).trans (by omega)) (Nat.lt_succ_self _))⟩)))
          hlj).le
  have hrem_tend : Tendsto (fun w ↦ w ^ (n + 1) * ∑' km, T_rem w pt km) Filter.atTop (𝓝 0) :=
    Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨W, hW1, hW⟩ := tendsto_wn_mul_tsum_of_kernel_bounds hg hh
        (fun l j ↦ 2 * supNorm (mixedPartial l j f)) (fun _ _ _ ↦ mul_nonneg zero_le_two
        (supNorm_nonneg _)) (fun p ↦ p = pt) T_rem hTs hglob hloc (ε / 2) (half_pos hε)
      exact ⟨W, fun w hw ↦ by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
        exact (hW w hw pt rfl).trans_lt (half_lt_self hε)⟩
  let L := voronovskajaLimit d n (fun c ↦ algMoment g c 0) (fun i r ↦ algMoment (h i) r 0) f pt
  change Tendsto _ _ (𝓝 L); rw [← add_zero L]; refine (hrem_tend.const_add L).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
  obtain ⟨hs_const, hconst_eq⟩ := tsum_voronovskajaConstPoly_eq hw hg hh hg_const hh_const f pt
  have hsplit km : g (w * pt.1 - km.1) * (∏ i : Fin d, h i (w * pt.2 i - km.2 i)) *
      (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        (taylorPoly d n f (u, v) pt - f pt)) = g (w * pt.1 - km.1) *
      (∏ i : Fin d, h i (w * pt.2 i - km.2 i)) * (w ^ (d + 1) * ∫ u in boxInterval w km.1,
        ∫ v in boxCube w km.2, voronovskajaConstPoly d n f pt (u, v)) + T_rem w pt km := by
    simp_rw [show ∀ q, taylorPoly d n f q pt - f pt =
      voronovskajaConstPoly d n f pt q + R_rem pt q from fun q ↦ by dsimp [R_rem]; ring]
    rw [double_boxIntegral_add w km.1 km.2
      (continuous_voronovskajaConstPoly d n f pt).continuousOn (hR_cont pt).continuousOn]
    dsimp [T_rem]; ring
  rw [centeredError_def]; simp_rw [hsplit]
  rw [hs_const.tsum_add (hTs w hw pt rfl).of_abs, mul_add, hconst_eq, ← mul_assoc,
    mul_one_div_cancel (pow_pos hw (n + 1)).ne', one_mul]

/-- Voronovskaja-type asymptotic formula for `kantorovichHermiteOp d n w φ ψ f pt - f pt`.
Omits the source paper's redundant `"and not null"` condition on discrete moments, which is
unused in the proof and would exclude symmetric kernels such as the quadratic B-spline `B_2`
(whose first moment `m_1(B_2, u)` vanishes). -/
theorem thm3 {d n : ℕ} {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ : IsKernelOfOrder φ (n + 1)) (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) (n + 1))
    (hφ_const : ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment φ r u = c)
    (hψ_const : ∀ i : Fin d, ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment (ψ i) r u = c)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d (n + 1) f)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun w ↦ w ^ (n + 1) * (kantorovichHermiteOp d n w φ ψ f pt - f pt)) Filter.atTop
      (𝓝 (voronovskajaLimit d n (fun c ↦ algMoment φ c 0) (fun i r ↦ algMoment (ψ i) r 0)
        f pt)) := by
  refine (tendsto_wn_succ_mul_centeredError hφ.2.2 (fun i ↦ (hψ i).2.2) hφ_const hψ_const hf
    pt).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
  rw [centeredError_eq_kantorovichHermiteOp_sub_of_isMixedCb hw (hφ.mono (Nat.le_succ n))
    (fun i ↦ (hψ i).mono (Nat.le_succ n)) (hf.mono (Nat.le_succ n)) pt]

end Voronovskaja

end Papers.arxiv_2506_02468

end
