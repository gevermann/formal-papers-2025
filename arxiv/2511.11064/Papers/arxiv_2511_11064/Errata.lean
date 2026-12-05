module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Nabadwip Sarkar, Molla
   Basir Ahamed, "Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of
   Stable Harmonic Maps", arXiv:2511.11064, https://arxiv.org/abs/2511.11064. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.DiskAreaParseval
public import PaperLib.Analysis.HarmonicMapping.StableMapping
public import PaperLib.Analysis.UnivalentFunctions.ConvexDistortion
public import PaperLib.Analysis.UnivalentFunctions.SchwarzOrder
public import Papers.arxiv_2511_11064.Defs
public import Papers.arxiv_2511_11064.Section3

import PaperLib.Analysis.HarmonicMapping.RadoCovering
import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Mathematical Discrepancies and Counterexamples (`arXiv:2511.11064`)

Formal refutations, counterexamples, and non-trivial stable harmonic univalent witnesses for
the mathematical discrepancies in Majumder, Sarkar, and Ahamed (`arXiv:2511.11064`), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without
relying on any published megatheorem:

* `erratum_lemma2_2_sharpness_zero`: refutation of the $n = 0$ sharpness claim in
  Lemma 2.2 (`Majumder.tex:181-191`, `\label{L2}`), which asserts sharpness for *"all
  non-negative integers $n$"*, whereas at $n = 0$ we have $\ell(0) = 0$ and every
  normalized harmonic map $f = h + \overline{g} \in \mathcal{H}_0$ satisfies $a_0 = b_0 = 0$.
* `erratum_table3_2_typo`: numerical enclosure proving that the Table 3.2 value `0.386900`
  for $(m, p) = (2, 1)$ (`Majumder.tex:395`, `\label{tab3.2}`) is a printed typo for
  `0.286900` (as shown in `pdf32.pdf`), since `bohrRadius3_2 2 1 ... ∈ (0.2868, 0.2870)`
  and `bohrEq3_2 2 1 (3869 / 10000) > 0`.
* `erratum_table3_4_typo`: numerical enclosure proving that the Table 3.4 value `0.618300`
  for $(s, m, p, q) = (3, 2, 5, 5)$ (`Majumder.tex:634`, `\label{tab3.4}`) is a printed
  typo for `0.618000` (as shown in `pdf34.pdf`), since
  `bohrRadius3_4 3 2 5 5 ... ∈ (0.6179, 0.6181)` and `bohrEq3_4 3 2 5 5 (6183 / 10000) > 0`.
* `erratum_thm4_1_concrete`, `erratum_thm4_1_literal_false`: the literal radius equation in
  Theorem 4.1 (`(1 - \lambda) r^m / (1 - r^m) + \lambda r^m (1 + r^m) / (1 - r^m)^3 - 1/4 = 0`)
  uses the convex growth bound $r^m/(1 - r^m)$ in place of $r^m/(1 - r^m)^2$, and fails for
  `Complex.koebeFun` for all $\lambda \in [0, 1)$ and $m \ge 1$ (explicitly at
  $\lambda = 0, m = 1, r = 1/5$, giving $5/16 > 1/4$).
* `witnessMap`, `witnessMap_isStableHarmonicUnivalent`, `erratum_d2_sign_typo`: the non-analytic
  stable harmonic univalent witness $f(z) = z + \frac{1}{2}\overline{z^2}$ refutes the minus
  sign in the $D^2 f$ series expansion at $z = 1/2$, since
  $D^2 f(1/2) = \frac{1}{2} + 2(\frac{1}{2})^2 = 1$ whereas the minus-sign expansion gives $0$.
* `erratum_thm4_3_mismatch`, `erratum_thm4_4_mismatch`, `erratum_thm4_4_no_root_zero`: the
  statements of Theorems 4.3 and 4.4 sum from $n = 2$ while their radius equations and proofs
  sum from an unspecified $N$, rendering the literal $n = 2$ inequalities false for every
  $N \ge 3$ and $m, p \ge 1$, while for $N = 0$ the Theorem 4.4 equation has no root in $(0, 1)$.
* `erratum_sec5_not_sensePreserving`: the Section 5 claim that $Df$ is sense-preserving on
  $\mathbb{D}$ ($J_{Df} > 0$) fails for the stable harmonic univalent map `witnessMap`, which
  satisfies $J_{D(\mathrm{witnessMap})}(3/4) = -5/4 < 0$ and disk-area ratio
  $S_{4/5}/\pi = -112/625 < 0$.

## Source correspondence

Corresponds to `Majumder.tex`:

* `\label{L2}` (`Majumder.tex:181-191`): `erratum_lemma2_2_sharpness_zero`.
* `\label{tab3.2}` (`Majumder.tex:395`, row `(m, p) = (2, 1)` vs `pdf32.pdf`):
  `erratum_table3_2_typo`.
* `\label{tab3.4}` (`Majumder.tex:634`, row `(s, m, p, q) = (3, 2, 5, 5)` vs `pdf34.pdf`):
  `erratum_table3_4_typo`.
* `\label{Th-4.1}`, `\eqref{rmp5}`: `erratumLitEq4_1`, `erratum_thm4_1_concrete`,
  `erratum_thm4_1_literal_false`.
* `\label{Sec-4}` ($D^2 f$ expansion): `witnessMap`, `witnessMap_isStableHarmonicUnivalent`,
  `erratum_d2_sign_typo`.
* `\label{Th-4.3}`, `\eqref{rmp7}`: `erratumEq4_3`, `erratum_thm4_3_mismatch`.
* `\label{Th-4.4}`, `\eqref{rmp8}`: `erratumEq4_4`, `erratum_thm4_4_mismatch`,
  `erratum_thm4_4_no_root_zero`.
* `\label{Sec-5}` ($J_{f_d} > 0$ claim): `erratum_sec5_not_sensePreserving`.
-/

public section

namespace Papers.arxiv_2511_11064

open Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Self-contained standard-axiom helpers on extremal maps -/

section LocalHelpers

private lemma boundaryDist_koebeFun_local : boundaryDist Complex.koebeFun = 1 / 4 := by
  have hcompl := Complex.nonempty_compl_image_ball_of_isSchlicht Complex.isSchlicht_koebeFun
  rw [boundaryDist_eq_koebeRadius Complex.koebeFun_zero hcompl]
  refine le_antisymm ?_ (Complex.quarter_le_koebeRadius_of_isSchlicht Complex.isSchlicht_koebeFun)
  rw [Complex.koebeRadius_def]
  exact (Metric.infDist_le_dist_of_mem Complex.neg_one_fourth_notMem_image_koebeFun).trans_eq
    (by rw [dist_zero_left, norm_neg]; norm_num)

private lemma boundaryDist_convexHalfPlaneFun_local :
    boundaryDist Complex.convexHalfPlaneFun = 1 / 2 := by
  have hsc := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht
  rw [boundaryDist_eq_koebeRadius hsc.map_zero
    (Complex.nonempty_compl_image_ball_of_isSchlicht hsc)]
  exact Complex.koebeRadius_image_convexHalfPlaneFun

private lemma taylorCoeff_koebeFun_local (n : ℕ) :
    Complex.taylorCoeff Complex.koebeFun n = (n : ℂ) := by
  let c : ℕ → ℂ := fun m ↦ (m : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp_rad : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 (r := (1 / 2 : ℝ≥0)) fun m ↦ ?_
    calc
      ‖p m‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ m = (m : ℝ) * (1 / 2 : ℝ) ^ m := by simp [p, c]
      _ ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
          gcongr; exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      _ = 1 := by rw [← mul_pow]; norm_num
  have hp_ball : HasFPowerSeriesOnBall Complex.koebeFun p 0 (1 / 2 : ℝ≥0) :=
    { r_le := hp_rad
      r_pos := by norm_num
      hasSum := fun {y} hy ↦ by
        have hy_lt : ‖y‖ < 1 / 2 := by
          rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal] at hy
          simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hy
        have hy_ball : y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
        have hsum1 : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * y ^ (k + 1))
            (Complex.koebeFun y) := by
          simpa [Complex.rotatedKoebeFun_zero] using Complex.hasSum_rotatedKoebeFun 0 hy_ball
        have h0 : ∑ k ∈ Finset.range 1, c k * y ^ k = 0 := by simp [c]
        have hsum_shift : HasSum (fun m : ℕ ↦ (fun k : ℕ ↦ c k * y ^ k) (m + 1))
            (Complex.koebeFun (0 + y) - ∑ k ∈ Finset.range 1, c k * y ^ k) := by
          simpa [c, zero_add, h0] using hsum1
        refine ((hasSum_nat_add_iff' 1).mp hsum_shift).congr_fun fun m ↦ ?_
        simp [p, mul_comm] }
  have han : AnalyticAt ℂ Complex.koebeFun 0 :=
    Complex.isSchlicht_koebeFun.differentiableOn.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have heq := han.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_ball.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  simpa [taylorCoeff_eq_div, c] using congrFun heq n

private lemma taylorCoeff_convexHalfPlaneFun_local (n : ℕ) :
    Complex.taylorCoeff Complex.convexHalfPlaneFun n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => rw [Complex.taylorCoeff_zero]; simp [Complex.convexHalfPlaneFun_apply]
  | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, taylorCoeff_eq_div]
      exact Complex.iteratedDeriv_convexHalfPlaneFun_zero_div_factorial (Nat.succ_pos k)

private lemma tailMajorantPair_koebeFun_local (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    tailMajorantPair Complex.koebeFun (fun _ ↦ 0) N t =
      t ^ N * (N + t - N * t) / (1 - t) ^ 2 := by
  rw [tailMajorantPair_apply, ← tsum_tail_mul_pow ht0 ht1 N]
  refine tsum_congr fun n ↦ ?_
  split_ifs <;> [rw [taylorCoeff_koebeFun_local, taylorCoeff_eq_div]; rfl]
  simp

private lemma tailMajorantPair_convexHalfPlaneFun_local {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    tailMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) N t = t ^ N / (1 - t) := by
  rw [tailMajorantPair_apply, ← tsum_tail_pow ht0 ht1 N]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h <;> [skip; rfl]
  rw [taylorCoeff_convexHalfPlaneFun_local, taylorCoeff_eq_div]; simp [show n ≠ 0 by omega]

private lemma one_sub_ne_zero_ball_local {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero

private lemma harmonicD_of_analytic_local {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD f w = w * deriv f w := by
  have heq : Set.EqOn f (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := fun _ _ ↦ by simp
  rw [harmonicD_congr_eqOn isOpen_ball heq hw,
    harmonicD_add_conj (hf w hw).differentiableAt (differentiableAt_const (0 : ℂ))]; simp

private lemma harmonicD2_of_analytic_local {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD2 f w = w * deriv (fun u ↦ u * deriv f u) w := by
  have heq : Set.EqOn f (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := fun _ _ ↦ by simp
  rw [harmonicD2_congr_eqOn isOpen_ball heq hw, harmonicD2_add_conj (hf w hw) analyticAt_const]
  simp

private lemma harmonicScriptD2_eq_harmonicD2_of_analytic {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicScriptD2 f w = harmonicD2 f w := by
  have heq : Set.EqOn f (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := fun _ _ ↦ by simp
  rw [harmonicScriptD2_congr_eqOn isOpen_ball heq hw, harmonicD2_congr_eqOn isOpen_ball heq hw,
    harmonicScriptD2_add_conj (hf w hw) analyticAt_const,
    harmonicD2_add_conj (hf w hw) analyticAt_const]

private lemma harmonicD_koebeFun_local {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD Complex.koebeFun w = w * (1 + w) / (1 - w) ^ 3 := by
  have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  have h1w : 1 - Complex.exp ((0 : ℝ) * Complex.I) * w ≠ 0 := by
    simpa using one_sub_ne_zero_ball_local hw
  have hev : Complex.koebeFun =ᶠ[𝓝 w] Complex.rotatedKoebeFun 0 :=
    Filter.Eventually.of_forall fun z ↦ (Complex.rotatedKoebeFun_zero z).symm
  have hd : deriv Complex.koebeFun w = (1 + w) / (1 - w) ^ 3 := by
    rw [hev.deriv_eq, (Complex.hasDerivAt_rotatedKoebeFun 0 h1w).deriv]; simp
  rw [harmonicD_of_analytic_local hk hw, hd, mul_div_assoc']

private lemma harmonicD2_koebeFun_local {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD2 Complex.koebeFun w = w * (1 + 4 * w + w ^ 2) / (1 - w) ^ 4 := by
  have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  have hev : (fun u ↦ u * deriv Complex.koebeFun u) =ᶠ[𝓝 w]
      fun u ↦ u * (1 + u) / (1 - u) ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    rw [← harmonicD_of_analytic_local hk hu, harmonicD_koebeFun_local hu]
  have hne := one_sub_ne_zero_ball_local hw
  have dnum : HasDerivAt (fun u : ℂ ↦ u * (1 + u)) (1 + 2 * w) w :=
    ((hasDerivAt_id' w).fun_mul ((hasDerivAt_id' w).const_add 1)).congr_deriv (by ring)
  have dden : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ 3) (-3 * (1 - w) ^ 2) w :=
    (((hasDerivAt_id' w).const_sub 1).fun_pow 3).congr_deriv (by ring)
  have hd : HasDerivAt (fun u : ℂ ↦ u * (1 + u) / (1 - u) ^ 3)
      ((1 + 4 * w + w ^ 2) / (1 - w) ^ 4) w := by
    refine (dnum.div dden (pow_ne_zero 3 hne)).congr_deriv ?_; field_simp [hne]; ring
  rw [harmonicD2_of_analytic_local hk hw, hev.deriv_eq, hd.deriv, mul_div_assoc']

private lemma harmonicD_convexHalfPlaneFun_local {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD Complex.convexHalfPlaneFun w = w / (1 - w) ^ 2 := by
  have hl := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticOnNhd
    isOpen_ball
  have hne := one_sub_ne_zero_ball_local hw
  have hd : HasDerivAt Complex.convexHalfPlaneFun ((1 - w) ^ 2)⁻¹ w := by
    rw [Complex.convexHalfPlaneFun_def]
    exact ((hasDerivAt_id' w).div ((hasDerivAt_id' w).const_sub 1) hne).congr_deriv
      (by field_simp [hne]; ring)
  rw [harmonicD_of_analytic_local hl hw, hd.deriv, div_eq_mul_inv]

private lemma harmonicD2_convexHalfPlaneFun_local {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD2 Complex.convexHalfPlaneFun w = w * (1 + w) / (1 - w) ^ 3 := by
  have hl := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticOnNhd
    isOpen_ball
  have hev : (fun u ↦ u * deriv Complex.convexHalfPlaneFun u) =ᶠ[𝓝 w]
      fun u ↦ u / (1 - u) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    rw [← harmonicD_of_analytic_local hl hu, harmonicD_convexHalfPlaneFun_local hu]
  have hne := one_sub_ne_zero_ball_local hw
  have dden : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ 2) (-2 * (1 - w)) w :=
    (((hasDerivAt_id' w).const_sub 1).fun_pow 2).congr_deriv (by ring)
  have hd : HasDerivAt (fun u : ℂ ↦ u / (1 - u) ^ 2) ((1 + w) / (1 - w) ^ 3) w := by
    refine ((hasDerivAt_id' w).div dden (pow_ne_zero 2 hne)).congr_deriv ?_
    field_simp [hne]; ring
  rw [harmonicD2_of_analytic_local hl hw, hev.deriv_eq, hd.deriv, mul_div_assoc']

private lemma div_one_sub_strictMono_local :
    StrictMonoOn (fun t : ℝ ↦ t / (1 - t)) (Ico 0 1) := fun a ha b hb hab ↦ by
  have h1b : 0 < 1 - b := by linarith [hb.2]
  exact (div_le_div_of_nonneg_left ha.1 h1b (by linarith)).trans_lt
    (div_lt_div_of_pos_right hab h1b)

private lemma mul_one_add_div_one_sub_cube_strictMono_local :
    StrictMonoOn (fun t : ℝ ↦ t * (1 + t) / (1 - t) ^ 3) (Ico 0 1) := fun a ha b hb hab ↦ by
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have ha0 : 0 ≤ a * (1 + a) := mul_nonneg ha.1 (by linarith [ha.1])
  exact (div_le_div_of_nonneg_left ha0 (pow_pos h1b 3)
    (pow_le_pow_left₀ h1b.le (by linarith) 3)).trans_lt
    (div_lt_div_of_pos_right (by nlinarith [ha.1, hb.1]) (pow_pos h1b 3))

private lemma mul_poly_div_one_sub_four_strictMono_local :
    StrictMonoOn (fun t : ℝ ↦ t * (1 + 4 * t + t ^ 2) / (1 - t) ^ 4) (Ico 0 1) :=
  fun a ha b hb hab ↦ by
    have h1b : 0 < 1 - b := by linarith [hb.2]
    have hsq : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith [ha.1]) hab
    have hnum : a * (1 + 4 * a + a ^ 2) < b * (1 + 4 * b + b ^ 2) := by
      nlinarith [ha.1, hb.1, sq_nonneg a]
    have ha0 : 0 ≤ a * (1 + 4 * a + a ^ 2) := mul_nonneg ha.1 (by nlinarith [ha.1])
    exact (div_le_div_of_nonneg_left ha0 (pow_pos h1b 4)
      (pow_le_pow_left₀ h1b.le (by linarith) 4)).trans_lt
      (div_lt_div_of_pos_right hnum (pow_pos h1b 4))

private lemma pow_div_one_sub_strictMono_local {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun t : ℝ ↦ t ^ N / (1 - t)) (Ico 0 1) := fun a ha b hb hab ↦ by
  have h1b : 0 < 1 - b := by linarith [hb.2]
  exact (div_le_div_of_nonneg_left (pow_nonneg ha.1 N) h1b (by linarith)).trans_lt
    (div_lt_div_of_pos_right (pow_lt_pow_left₀ hab ha.1 (by omega)) h1b)

private lemma tail_shu_strictMono_local {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun t : ℝ ↦ t ^ N * (N + t - N * t) / (1 - t) ^ 2) (Ico 0 1) :=
  fun a ha b hb hab ↦ by
    have hdecomp : ∀ t : ℝ, 1 - t ≠ 0 →
        t ^ N * (N + t - N * t) / (1 - t) ^ 2 =
          (N : ℝ) * (t ^ N / (1 - t)) + t ^ (N + 1) / (1 - t) ^ 2 := fun t ht ↦ by
      rw [pow_succ]; field_simp [ht]; ring
    dsimp only
    rw [hdecomp a (by linarith [ha.2]), hdecomp b (by linarith [hb.2])]
    have h1 := mul_lt_mul_of_pos_left (pow_div_one_sub_strictMono_local hN ha hb hab)
      (Nat.cast_pos.mpr hN)
    have h1b : 0 < (1 - b) ^ 2 := sq_pos_of_pos (by linarith [hb.2])
    have hden : (1 - b) ^ 2 ≤ (1 - a) ^ 2 := pow_le_pow_left₀ (by linarith [hb.2]) (by linarith) 2
    have h2 := (div_le_div_of_nonneg_left (pow_nonneg ha.1 _) h1b hden).trans_lt
      (div_lt_div_of_pos_right (pow_lt_pow_left₀ hab ha.1 (Nat.succ_ne_zero N)) h1b)
    exact add_lt_add h1 h2

private lemma tendsto_inv_one_sub_pow_atTop {m k : ℕ} (hm : m ≠ 0) (hk : 1 ≤ k) :
    Tendsto (fun r : ℝ ↦ ((1 - r ^ m) ^ k)⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hc : Continuous (fun r : ℝ ↦ (1 - r ^ m) ^ k) := by fun_prop
    exact ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).trans_eq
      (by simp [zero_pow (by omega : k ≠ 0)])
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact pow_pos (sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 hm)) k

end LocalHelpers

/-! ### Non-analytic stable harmonic univalent witness -/

section WitnessMap

/-- Non-analytic stable harmonic univalent witness $f(z) = z + \frac{1}{2}\overline{z^2}$. -/
noncomputable def witnessMap (z : ℂ) : ℂ :=
  z + (1 / 2 : ℂ) * conj (z ^ 2)

/-- Definitional formula for `witnessMap`. -/
theorem witnessMap_def :
    witnessMap = fun z : ℂ ↦ z + (1 / 2 : ℂ) * conj (z ^ 2) := by rfl

/-- Pointwise evaluation formula for `witnessMap`. -/
@[simp, grind =] theorem witnessMap_apply (z : ℂ) :
    witnessMap z = z + (1 / 2 : ℂ) * conj (z ^ 2) := by rfl

private lemma witnessG_deriv_eq : deriv (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ 2) = id := by
  ext z
  exact (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)).congr_deriv (by dsimp; ring)).deriv

private lemma witnessH_taylorCoeff_ge_two {n : ℕ} (hn : 2 ≤ n) :
    Complex.taylorCoeff (fun z : ℂ ↦ z) n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hd2 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by ext; simp
  rw [taylorCoeff_eq_div, iteratedDeriv_succ', deriv_id'', iteratedDeriv_succ', hd2,
    iteratedDeriv_const_zero]
  simp

private lemma witnessG_taylorCoeff_two :
    Complex.taylorCoeff (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ 2) 2 = 1 / 2 := by
  rw [taylorCoeff_eq_div, iteratedDeriv_succ', witnessG_deriv_eq, iteratedDeriv_one, deriv_id]
  norm_num

private lemma witnessG_taylorCoeff_ge_three {n : ℕ} (hn : 3 ≤ n) :
    Complex.taylorCoeff (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ 2) n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  have hd1 : deriv (id : ℂ → ℂ) = fun _ : ℂ ↦ (1 : ℂ) := by ext; simp
  have hd2 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by ext; simp
  rw [taylorCoeff_eq_div, iteratedDeriv_succ', witnessG_deriv_eq, iteratedDeriv_succ', hd1,
    iteratedDeriv_succ', hd2, iteratedDeriv_const_zero]
  simp

/-- Unconditional proof under standard Lean axioms that `witnessMap` is stable harmonic
univalent (`Complex.IsStableHarmonicUnivalent`). -/
theorem witnessMap_isStableHarmonicUnivalent :
    Complex.IsStableHarmonicUnivalent witnessMap := by
  let h : ℂ → ℂ := fun z ↦ z
  let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2
  have hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := analyticOnNhd_id
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)
  have hdg_eq : ∀ z : ℂ, deriv g z = z := fun z ↦ congrFun witnessG_deriv_eq z
  have hfg : Set.EqOn witnessMap (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := fun z _ ↦ by
    simp only [witnessMap_apply, h, g, map_mul, map_div₀, map_one, map_ofNat]
  have hsp : Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := by
    rw [Complex.isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh z hz).differentiableAt) (fun z hz ↦ (hg z hz).differentiableAt)]
    intro z hz; rw [hdg_eq z]; simpa [h] using mem_ball_zero_iff.mp hz
  have hsp_w : Complex.IsSensePreservingOn witnessMap (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : witnessMap =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, hfg⟩
    simpa [Complex.isSensePreservingOn_iff, hev.planarWirtingerDeriv,
      hev.planarWirtingerDerivBar] using hsp z hz
  have hball : ∀ lam : ℂ, ‖lam‖ ≤ 1 →
      Set.InjOn (fun z ↦ h z + lam * g z) (ball (0 : ℂ) 1) := by
    intro lam hlam
    let φ : ℂ → ℂ := fun z ↦ h z + lam * g z
    have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
      (hh.add (analyticOnNhd_const.mul hg)).differentiableOn
    have hφ_d : ∀ z : ℂ, deriv φ z = 1 + lam * z := fun z ↦
      (((hasDerivAt_id' z).fun_add
        (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)).const_mul lam)).congr_deriv (by ring)).deriv
    have hφ_nw : Complex.IsNoshiroWarschawski φ := by
      refine Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
        ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hφ_diff, by simp [φ, h, g], by
          simp [hφ_d]⟩, fun z hz ↦ ?_⟩
      rw [hφ_d z, Complex.add_re, Complex.one_re]
      have hnorm : ‖lam * z‖ < 1 :=
        (norm_mul lam z).le.trans_lt ((mul_le_mul_of_nonneg_right hlam (norm_nonneg z)).trans_lt
          (by simpa using mem_ball_zero_iff.mp hz))
      have hre : -(lam * z).re ≤ ‖lam * z‖ :=
        (le_abs_self _).trans (by simpa using Complex.abs_re_le_norm (-(lam * z)))
      linarith
    exact hφ_nw.isSchlicht.injOn
  exact Complex.isStableHarmonicUnivalent_iff.mpr
    ⟨h, g, hh, hg, rfl, by simp [h], by simp [g], by simpa using hdg_eq 0, hfg, hsp_w,
      (Complex.isStableHarmonicUnivalent_add_conj_iff_forall_ball hh hg hsp).mpr hball⟩

end WitnessMap

/-! ### Errata definitions and formal refutations -/

section ErrataTheorems

/-- Refutation of the `n = 0` sharpness claim for stable harmonic convex coefficient
bounds: `Complex.convexHalfPlaneFun` (`g = 0`) has $a_0 = b_0 = 0$, so none of
`||a_0| - |b_0||`, `max |a_0| |b_0|`, or `|a_0| + |b_0|` attains `1`; in fact every normalized
harmonic map $f = h + \overline{g} \in \mathcal{H}_0$ (`g 0 = 0`) has $a_0 = b_0 = 0$. -/
theorem erratum_lemma2_2_sharpness_zero :
    Complex.IsStableHarmonicConvex Complex.convexHalfPlaneFun ∧
      |‖Complex.taylorCoeff Complex.convexHalfPlaneFun 0‖ -
          ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) 0‖| ≠ 1 ∧
      max ‖Complex.taylorCoeff Complex.convexHalfPlaneFun 0‖
          ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) 0‖ ≠ 1 ∧
      ‖Complex.taylorCoeff Complex.convexHalfPlaneFun 0‖ +
          ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) 0‖ ≠ 1 ∧
      ∀ {f h g : ℂ → ℂ}, Complex.IsNormalizedHarmonic f →
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) → AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
        g 0 = 0 → Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) →
        |‖Complex.taylorCoeff h 0‖ - ‖Complex.taylorCoeff g 0‖| = 0 ∧
          max ‖Complex.taylorCoeff h 0‖ ‖Complex.taylorCoeff g 0‖ = 0 ∧
          ‖Complex.taylorCoeff h 0‖ + ‖Complex.taylorCoeff g 0‖ = 0 := by
  refine ⟨Complex.isStableHarmonicConvex_convexHalfPlaneFun, ?_, ?_, ?_, ?_⟩
  · simp [Complex.taylorCoeff_zero, Complex.convexHalfPlaneFun_apply]
  · simp [Complex.taylorCoeff_zero, Complex.convexHalfPlaneFun_apply]
  · simp [Complex.taylorCoeff_zero, Complex.convexHalfPlaneFun_apply]
  · intro f h g hf hh hg hg0 hfg
    have hh0 : h 0 = 0 := (hf.eqOn_canonical hh hg hg0 hfg).2.1
    simp [Complex.taylorCoeff_zero, hh0, hg0]

/-- Numerical enclosure showing that the printed root value `0.386900` for `(m, p) = (2, 1)`
strictly exceeds the true SHC first-order Bohr radius `bohrRadius3_2 2 1 ... ∈ (0.2868, 0.2870)`. -/
theorem erratum_table3_2_typo :
    let r := bohrRadius3_2 2 1 (by omega) le_rfl
    (2868 / 10000 : ℝ) < r ∧ r < 287 / 1000 ∧ r < 3869 / 10000 ∧
      0 < bohrEq3_2 2 1 (3869 / 10000) := by
  intro r
  have hlo : bohrEq3_2 2 1 (2868 / 10000) < 0 := by
    rw [bohrEq3_2_eq (by norm_num) (by norm_num)]
    norm_num
  have hhi : 0 < bohrEq3_2 2 1 (287 / 1000) := by
    rw [bohrEq3_2_eq (by norm_num) (by norm_num)]
    norm_num
  have hr_lo : (2868 / 10000 : ℝ) < r := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hev : bohrEq3_2 2 1 r = 0 := bohrRadius3_2_eval_eq_zero (by omega) le_rfl
      rw [heq] at hev
      linarith
    · have hpos := bohrRadius3_2_pos_of_gt (by omega) le_rfl hlt (by norm_num)
      linarith
  have hr_hi : r < 287 / 1000 := by
    by_contra! hle
    have hle0 := bohrRadius3_2_le_zero_of_le (by omega) le_rfl (by norm_num) hle
    linarith
  have hr_printed : r < 3869 / 10000 := by linarith
  exact ⟨hr_lo, hr_hi, hr_printed,
    bohrRadius3_2_pos_of_gt (by omega) le_rfl hr_printed (by norm_num)⟩

/-- Numerical enclosure showing that the printed root value `0.618300` for
`(s, m, p, q) = (3, 2, 5, 5)` strictly exceeds the true SHC power-sum Bohr radius
`bohrRadius3_4 3 2 5 5 ... ∈ (0.6179, 0.6181)`. -/
theorem erratum_table3_4_typo :
    let r := bohrRadius3_4 3 2 5 5 (by decide) (by decide) (by decide) (by decide)
    (6179 / 10000 : ℝ) < r ∧ r < 6181 / 10000 ∧ r < 6183 / 10000 ∧
      0 < bohrEq3_4 3 2 5 5 (6183 / 10000) := by
  intro r
  have hlo : bohrEq3_4 3 2 5 5 (6179 / 10000) < 0 := by
    let x : ℝ := 6179 / 10000
    have hx1 : x ^ 2 / (1 - x ^ 2) ^ 2 < 9991 / 10000 := by norm_num [x]
    have hx1_pow : (x ^ 2 / (1 - x ^ 2) ^ 2) ^ 3 < 998 / 1000 :=
      lt_trans (pow_lt_pow_left₀ hx1 (by positivity) (by decide)) (by norm_num)
    have hx5 : x ^ 5 < 1 / 5 :=
      lt_trans (pow_lt_pow_left₀ (by norm_num [x] : x < 2 / 3) (by norm_num [x]) (by decide))
        (by norm_num)
    have hden_pos : 0 < 1 - x ^ 5 := sub_pos.mpr (lt_trans hx5 (by norm_num))
    have hx5_div : x ^ 5 / (1 - x ^ 5) < 1 / 4 := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith [hx5]
    have hx5_nonneg : 0 ≤ x ^ 5 / (1 - x ^ 5) :=
      div_nonneg (pow_nonneg (by norm_num [x]) 5) hden_pos.le
    have hx5_pow : (x ^ 5 / (1 - x ^ 5)) ^ 5 < 1 / 1000 :=
      lt_trans (pow_lt_pow_left₀ hx5_div hx5_nonneg (by decide)) (by norm_num)
    change bohrEq3_4 3 2 5 5 x < 0
    rw [bohrEq3_4_eq]
    linarith
  have hhi : 0 < bohrEq3_4 3 2 5 5 (6181 / 10000) := by
    let y : ℝ := 6181 / 10000
    have hy1 : 1 < y ^ 2 / (1 - y ^ 2) ^ 2 := by norm_num [y]
    have hy1_pow : 1 < (y ^ 2 / (1 - y ^ 2) ^ 2) ^ 3 := one_lt_pow₀ hy1 (by decide)
    have hy5_den : 0 ≤ 1 - y ^ 5 :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num [y]) (by norm_num [y]))
    have hy5_pow : 0 ≤ (y ^ 5 / (1 - y ^ 5)) ^ 5 := by positivity
    change 0 < bohrEq3_4 3 2 5 5 y
    rw [bohrEq3_4_eq]
    linarith
  have hr_lo : (6179 / 10000 : ℝ) < r := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hev : bohrEq3_4 3 2 5 5 r = 0 :=
        bohrRadius3_4_eval_eq_zero (by decide) (by decide) (by decide) (by decide)
      rw [heq] at hev
      linarith
    · have hpos :=
        bohrRadius3_4_pos_of_gt (by decide) (by decide) (by decide) (by decide) hlt (by norm_num)
      linarith
  have hr_hi : r < 6181 / 10000 := by
    by_contra! hle
    have hle0 := bohrRadius3_4_le_zero_of_le
      (by decide) (by decide) (by decide) (by decide) (by norm_num) hle
    linarith
  have hr_printed : r < 6183 / 10000 := by linarith
  exact ⟨hr_lo, hr_hi, hr_printed,
    bohrRadius3_4_pos_of_gt (by decide) (by decide) (by decide) (by decide) hr_printed
      (by norm_num)⟩

/-- Literal Bohr radius equation using the convex-growth bound for the combination operator. -/
noncomputable def erratumLitEq4_1 (lam : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (1 - lam) * r ^ m / (1 - r ^ m) + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 - 1 / 4

/-- Definitional formula for `erratumLitEq4_1`. -/
theorem erratumLitEq4_1_def (lam : ℝ) (m : ℕ) : erratumLitEq4_1 lam m = fun r ↦
    (1 - lam) * r ^ m / (1 - r ^ m) + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 - 1 / 4 := by
  rfl

/-- Pointwise evaluation formula for `erratumLitEq4_1`. -/
@[simp, grind =] theorem erratumLitEq4_1_apply (lam : ℝ) (m : ℕ) (r : ℝ) :
    erratumLitEq4_1 lam m r =
      (1 - lam) * r ^ m / (1 - r ^ m) + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 - 1 / 4 := by
  rfl

/-- Concrete refutation of the literal convex-growth Bohr radius equation at `lam = 0`, `m = 1`,
`r = 1 / 5`, where the equation evaluates to `0` yet `‖F_0^D k(1/5)‖ = 5/16 > 1/4`. -/
theorem erratum_thm4_1_concrete :
    erratumLitEq4_1 0 1 (1 / 5) = 0 ∧
      Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
      Complex.IsSchwarzMapOfOrder 1 id ∧
      ‖(1 / 5 : ℂ)‖ ≤ (1 / 5 : ℝ) ∧
      boundaryDist Complex.koebeFun = 1 / 4 ∧
      ‖harmonicCombD 0 Complex.koebeFun (id (1 / 5 : ℂ))‖ = 5 / 16 ∧
      boundaryDist Complex.koebeFun < ‖harmonicCombD 0 Complex.koebeFun (id (1 / 5 : ℂ))‖ := by
  have heq0 : erratumLitEq4_1 0 1 (1 / 5) = 0 := by rw [erratumLitEq4_1_apply]; norm_num
  have hval : harmonicCombD 0 Complex.koebeFun (id (1 / 5 : ℂ)) = (5 / 16 : ℂ) := by
    rw [id_eq, harmonicCombD_apply, Complex.koebeFun_apply]; norm_num
  have hnorm_val : ‖harmonicCombD 0 Complex.koebeFun (id (1 / 5 : ℂ))‖ = 5 / 16 := by
    rw [hval]; norm_num
  refine ⟨heq0, Complex.isStableHarmonicUnivalent_koebeFun, Complex.isSchwarzMapOfOrder_id,
    by norm_num, boundaryDist_koebeFun_local, hnorm_val, ?_⟩
  rw [boundaryDist_koebeFun_local, hnorm_val]; norm_num

/-- General refutation of the literal convex-growth Bohr radius equation: for every `lam ∈ [0, 1)`
and `1 ≤ m`, the literal equation has a unique root `r ∈ (0, 1)`, yet `Complex.koebeFun` with
`ωm(z) = z^m` violates the claimed Bohr inequality at `z = (r : ℂ)`. -/
theorem erratum_thm4_1_literal_false {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ erratumLitEq4_1 lam m r = 0) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, erratumLitEq4_1 lam m r = 0 →
        Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
          Complex.IsSchwarzMapOfOrder m (fun w : ℂ ↦ w ^ m) ∧
          ‖(r : ℂ)‖ ≤ r ∧
          boundaryDist Complex.koebeFun <
            ‖harmonicCombD lam Complex.koebeFun ((r : ℂ) ^ m)‖ := by
  have hm0 : m ≠ 0 := by omega
  have hcont : ContinuousOn (erratumLitEq4_1 lam m) (Ico 0 1) := by
    simp only [erratumLitEq4_1_def]
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
        sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 hm0).ne'
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
        pow_ne_zero 3 (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 hm0).ne')
  have hmono : StrictMonoOn (erratumLitEq4_1 lam m) (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    simp only [erratumLitEq4_1_apply]
    have hpow : r₁ ^ m < r₂ ^ m := pow_lt_pow_left₀ hr₁₂ hr₁.1 hm0
    have hm₁ : r₁ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₁.1 m, pow_lt_one₀ hr₁.1 hr₁.2 hm0⟩
    have hm₂ : r₂ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₂.1 m, pow_lt_one₀ hr₂.1 hr₂.2 hm0⟩
    have h1 := mul_lt_mul_of_pos_left (div_one_sub_strictMono_local hm₁ hm₂ hpow)
      (sub_pos.mpr hlam1)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_one_add_div_one_sub_cube_strictMono_local hm₁ hm₂ hpow).le hlam0
    have heq1 : ∀ r : ℝ, (1 - lam) * r ^ m / (1 - r ^ m) =
        (1 - lam) * (r ^ m / (1 - r ^ m)) := fun _ ↦ mul_div_assoc _ _ _
    have heq2 : ∀ r : ℝ, lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 =
        lam * (r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3) := fun _ ↦ by ring
    linarith [heq1 r₁, heq1 r₂, heq2 r₁, heq2 r₂]
  have h0 : erratumLitEq4_1 lam m 0 < 0 := by
    rw [erratumLitEq4_1_apply, zero_pow hm0]; norm_num
  have htop : Tendsto (erratumLitEq4_1 lam m) (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun r : ℝ ↦ (1 - lam) * r ^ m) (𝓝[<] 1) (𝓝 (1 - lam)) := by
      have hc : Continuous (fun r : ℝ ↦ (1 - lam) * r ^ m) := by fun_prop
      exact ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).trans_eq
        (by simp)
    have hdiv : Tendsto (fun r : ℝ ↦ (1 - lam) * r ^ m / (1 - r ^ m)) (𝓝[<] 1) atTop := by
      simpa only [div_eq_mul_inv, pow_one] using
        hnum.pos_mul_atTop (sub_pos.mpr hlam1) (tendsto_inv_one_sub_pow_atTop hm0 le_rfl)
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_
      (hdiv.atTop_add (tendsto_const_nhds (x := -(1 / 4 : ℝ))))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1m : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr0 hr.2 hm0)
    have hnonneg : 0 ≤ lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by positivity
    rw [erratumLitEq4_1_apply]; linarith
  refine ⟨existsUnique_root_Ioo_of_continuousOn_strictMono hcont hmono h0 htop, ?_⟩
  intro r hr hroot
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hmem : (r : ℂ) ^ m ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow, hnorm_r]; exact pow_lt_one₀ hr.1.le hr.2 hm0
  have hcomb : harmonicCombD lam Complex.koebeFun ((r : ℂ) ^ m) =
      (((1 - lam) * r ^ m / (1 - r ^ m) ^ 2 +
          lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 : ℝ) : ℂ) := by
    rw [harmonicCombD_apply, Complex.koebeFun_apply, harmonicD_koebeFun_local hmem]
    push_cast; ring
  have hr0 : 0 ≤ r := hr.1.le
  have h1m_pos : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr0 hr.2 hm0)
  have hlam_ge : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
  have hpos_val : 0 ≤ (1 - lam) * r ^ m / (1 - r ^ m) ^ 2 +
      lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by positivity
  have hnorm_comb : ‖harmonicCombD lam Complex.koebeFun ((r : ℂ) ^ m)‖ =
      (1 - lam) * r ^ m / (1 - r ^ m) ^ 2 + lam * r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by
    rw [hcomb, Complex.norm_real, Real.norm_of_nonneg hpos_val]
  have hlt_term : (1 - lam) * r ^ m / (1 - r ^ m) < (1 - lam) * r ^ m / (1 - r ^ m) ^ 2 :=
    div_lt_div_of_pos_left (mul_pos (sub_pos.mpr hlam1) (pow_pos hr.1 m)) (sq_pos_of_pos h1m_pos)
      (by nlinarith [pow_pos hr.1 m])
  refine ⟨Complex.isStableHarmonicUnivalent_koebeFun, Complex.isSchwarzMapOfOrder_pow hm,
    hnorm_r.le, ?_⟩
  rw [boundaryDist_koebeFun_local, hnorm_comb]; rw [erratumLitEq4_1_apply] at hroot; linarith

/-- Explicit refutation of the minus sign in the series formula for $D^2 f$:
for `witnessMap` ($h(z) = z$, $g(z) = \frac{1}{2}z^2$),
$D^2 f(1/2) = \frac{1}{2} + 2\left(\frac{1}{2}\right)^2 = 1$, whereas the paper's minus-sign
formula evaluates to $\frac{1}{2} - 2\left(\frac{1}{2}\right)^2 = 0$. -/
theorem erratum_d2_sign_typo :
    let h : ℂ → ℂ := fun z ↦ z
    let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2
    Complex.IsStableHarmonicUnivalent witnessMap ∧
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      Set.EqOn witnessMap (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      harmonicD2 witnessMap (1 / 2 : ℂ) = (1 / 2 : ℂ) + 2 * (1 / 2 : ℂ) ^ 2 ∧
      (1 / 2 : ℂ) +
          (∑' n : ℕ,
            if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff h n * (1 / 2 : ℂ) ^ n else 0) -
          conj
            (∑' n : ℕ,
              if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff g n * (1 / 2 : ℂ) ^ n else 0) =
        (1 / 2 : ℂ) - 2 * (1 / 2 : ℂ) ^ 2 ∧
      (1 / 2 : ℂ) - 2 * (1 / 2 : ℂ) ^ 2 ≠ harmonicD2 witnessMap (1 / 2 : ℂ) := by
  intro h g
  have hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := analyticOnNhd_id
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)
  have hfg : Set.EqOn witnessMap (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := fun z _ ↦ by
    simp only [witnessMap_apply, h, g, map_mul, map_div₀, map_one, map_ofNat]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hdh : (fun u ↦ u * deriv h u) = fun u ↦ u := by ext u; simp [h]
  have hdg : (fun u ↦ u * deriv g u) = fun u ↦ u ^ 2 := by
    ext u; rw [congrFun witnessG_deriv_eq u, id_eq, sq]
  have hd2_val : harmonicD2 witnessMap (1 / 2 : ℂ) = (1 / 2 : ℂ) + 2 * (1 / 2 : ℂ) ^ 2 := by
    rw [harmonicD2_congr_eqOn isOpen_ball hfg hhalf,
      harmonicD2_add_conj (hh (1 / 2 : ℂ) hhalf) (hg (1 / 2 : ℂ) hhalf), hdh, hdg]
    have hd1 : deriv (fun u : ℂ ↦ u) (1 / 2 : ℂ) = 1 := congrFun deriv_id'' _
    have hd2 : deriv (fun u : ℂ ↦ u ^ 2) (1 / 2 : ℂ) = 2 * (1 / 2 : ℂ) :=
      ((hasDerivAt_pow 2 (1 / 2 : ℂ)).congr_deriv (by ring)).deriv
    rw [hd1, hd2, show (1 / 2 : ℂ) * (2 * (1 / 2 : ℂ)) = (1 / 2 : ℂ) by ring,
      map_div₀, map_one, map_ofNat]
    ring
  have hsum_h :
      (∑' n : ℕ,
          if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff h n * (1 / 2 : ℂ) ^ n else 0) =
        0 := by
    have hzero : ∀ n : ℕ,
        (if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff h n * (1 / 2 : ℂ) ^ n else 0) =
          0 := fun n ↦ by
      split_ifs with hn
      · rw [witnessH_taylorCoeff_ge_two hn]; simp
      · rfl
    simp only [hzero, tsum_zero]
  have hsum_g :
      (∑' n : ℕ,
          if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff g n * (1 / 2 : ℂ) ^ n else 0) =
        2 * (1 / 2 : ℂ) ^ 2 := by
    have hsupp : ∀ n : ℕ, n ∉ Finset.range 3 →
        (if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff g n * (1 / 2 : ℂ) ^ n else 0) =
          0 := by
      intro n hn
      have hn3 : 3 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : 2 ≤ n) hnot,
        witnessG_taylorCoeff_ge_three hn3]
      simp
    rw [tsum_eq_sum hsupp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show ¬(2 ≤ 0) by decide, show ¬(2 ≤ 1) by decide, show (2 ≤ 2) by decide,
      ↓reduceIte, zero_add]
    dsimp only [g]; rw [witnessG_taylorCoeff_two]; ring
  have hminus :
      (1 / 2 : ℂ) +
          (∑' n : ℕ,
            if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff h n * (1 / 2 : ℂ) ^ n else 0) -
          conj
            (∑' n : ℕ,
              if 2 ≤ n then (n : ℂ) ^ 2 * Complex.taylorCoeff g n * (1 / 2 : ℂ) ^ n else 0) =
        (1 / 2 : ℂ) - 2 * (1 / 2 : ℂ) ^ 2 := by
    rw [hsum_h, hsum_g, add_zero, map_mul, map_pow, map_div₀, map_one, map_ofNat]
  refine ⟨witnessMap_isStableHarmonicUnivalent, hh, hg, rfl, by simp [h], by simp [g],
    by rw [congrFun witnessG_deriv_eq 0]; simp, hfg, hd2_val, hminus, ?_⟩
  rw [hd2_val]; norm_num

/-- Second-order stable-univalent Bohr radius equation with explicit tail parameter `N`. -/
noncomputable def erratumEq4_3 (N m p : ℕ) (r : ℝ) : ℝ :=
  r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 +
    r ^ (p * N) * ((N : ℝ) + r ^ p - (N : ℝ) * r ^ p) / (1 - r ^ p) ^ 2 - 1 / 4

/-- Definitional formula for `erratumEq4_3`. -/
theorem erratumEq4_3_def (N m p : ℕ) : erratumEq4_3 N m p = fun r ↦
    r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 +
      r ^ (p * N) * ((N : ℝ) + r ^ p - (N : ℝ) * r ^ p) / (1 - r ^ p) ^ 2 - 1 / 4 := by rfl

/-- Pointwise evaluation formula for `erratumEq4_3`. -/
@[simp, grind =] theorem erratumEq4_3_apply (N m p : ℕ) (r : ℝ) :
    erratumEq4_3 N m p r =
      r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 +
        r ^ (p * N) * ((N : ℝ) + r ^ p - (N : ℝ) * r ^ p) / (1 - r ^ p) ^ 2 - 1 / 4 := by rfl

/-- Refutation of the `n = 2` vs `N` tail-index mismatch for the second-order stable-univalent
bound: for every `N ≥ 3` and `m, p ≥ 1`, the root equation has a unique root `r ∈ (0, 1)`, yet
`Complex.koebeFun` violates the stated `n = 2` inequalities for both `D^2` and `\mathscr{D}^2`
at `z = (r : ℂ)`. -/
theorem erratum_thm4_3_mismatch {N m p : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ erratumEq4_3 N m p r = 0) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, erratumEq4_3 N m p r = 0 →
        Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
          Complex.IsSchwarzMapOfOrder m (fun w : ℂ ↦ w ^ m) ∧
          Complex.IsSchwarzMapOfOrder p (fun w : ℂ ↦ w ^ p) ∧
          ‖(r : ℂ)‖ ≤ r ∧
          boundaryDist Complex.koebeFun <
            ‖harmonicD2 Complex.koebeFun ((r : ℂ) ^ m)‖ +
              tailMajorantPair Complex.koebeFun (fun _ ↦ 0) 2 ‖(r : ℂ) ^ p‖ ∧
          boundaryDist Complex.koebeFun <
            ‖harmonicScriptD2 Complex.koebeFun ((r : ℂ) ^ m)‖ +
              tailMajorantPair Complex.koebeFun (fun _ ↦ 0) 2 ‖(r : ℂ) ^ p‖ := by
  have hm0 : m ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  have hN1 : 1 ≤ N := by omega
  have hcont : ContinuousOn (erratumEq4_3 N m p) (Ico 0 1) := by
    simp only [erratumEq4_3_def]
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
        pow_ne_zero 4 (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 hm0).ne')
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 hp0).ne')
  have hmono : StrictMonoOn (erratumEq4_3 N m p) (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    simp only [erratumEq4_3_apply]
    have h2m : ∀ r : ℝ, r ^ (2 * m) = (r ^ m) ^ 2 := fun r ↦ by rw [mul_comm, pow_mul]
    have hpN : ∀ r : ℝ, r ^ (p * N) = (r ^ p) ^ N := fun r ↦ by rw [pow_mul]
    rw [h2m r₁, h2m r₂, hpN r₁, hpN r₂]
    have hpow_m : ∀ {r : ℝ}, r ∈ Ico 0 1 → r ^ m ∈ Ico (0 : ℝ) 1 := fun hr ↦
      ⟨pow_nonneg hr.1 m, pow_lt_one₀ hr.1 hr.2 hm0⟩
    have hpow_p : ∀ {r : ℝ}, r ∈ Ico 0 1 → r ^ p ∈ Ico (0 : ℝ) 1 := fun hr ↦
      ⟨pow_nonneg hr.1 p, pow_lt_one₀ hr.1 hr.2 hp0⟩
    have h1 := mul_poly_div_one_sub_four_strictMono_local (hpow_m hr₁) (hpow_m hr₂)
      (pow_lt_pow_left₀ hr₁₂ hr₁.1 hm0)
    have h2 := tail_shu_strictMono_local hN1 (hpow_p hr₁) (hpow_p hr₂)
      (pow_lt_pow_left₀ hr₁₂ hr₁.1 hp0)
    linarith
  have h0 : erratumEq4_3 N m p 0 < 0 := by
    have hpN0 : p * N ≠ 0 := mul_ne_zero hp0 (by omega)
    rw [erratumEq4_3_apply, zero_pow hm0, zero_pow hpN0, zero_pow (by omega), zero_pow hp0]
    norm_num
  have htop : Tendsto (erratumEq4_3 N m p) (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun r : ℝ ↦ r ^ m * (1 + 4 * r ^ m + r ^ (2 * m))) (𝓝[<] 1) (𝓝 6) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ m * (1 + 4 * r ^ m + r ^ (2 * m))) := by fun_prop
      exact ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).trans_eq
        (by norm_num)
    have hdiv :
        Tendsto (fun r : ℝ ↦ r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4)
          (𝓝[<] 1) atTop := by
      simpa only [div_eq_mul_inv] using
        hnum.pos_mul_atTop (by norm_num) (tendsto_inv_one_sub_pow_atTop hm0 (by omega))
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_
      (hdiv.atTop_add (tendsto_const_nhds (x := -(1 / 4 : ℝ))))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hrp1 : r ^ p < 1 := pow_lt_one₀ hr0 hr.2 hp0
    have hmid : 0 ≤ (N : ℝ) + r ^ p - (N : ℝ) * r ^ p := by
      have : (N : ℝ) * (1 - r ^ p) ≥ 0 := mul_nonneg (by positivity) (sub_nonneg.mpr hrp1.le)
      linarith [pow_nonneg hr0 p]
    have hnonneg : 0 ≤ r ^ (p * N) * ((N : ℝ) + r ^ p - (N : ℝ) * r ^ p) / (1 - r ^ p) ^ 2 := by
      positivity
    rw [erratumEq4_3_apply]; linarith
  refine ⟨existsUnique_root_Ioo_of_continuousOn_strictMono hcont hmono h0 htop, ?_⟩
  intro r hr hroot
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hnorm_rm : ‖(r : ℂ) ^ m‖ = r ^ m := by rw [norm_pow, hnorm_r]
  have hnorm_rp : ‖(r : ℂ) ^ p‖ = r ^ p := by rw [norm_pow, hnorm_r]
  have hr0 : 0 ≤ r := hr.1.le
  have hrm_lt : r ^ m < 1 := pow_lt_one₀ hr0 hr.2 hm0
  have hrp_lt : r ^ p < 1 := pow_lt_one₀ hr0 hr.2 hp0
  have hmem_m : (r : ℂ) ^ m ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm_rm]; exact hrm_lt
  have h1m : 0 < 1 - r ^ m := sub_pos.mpr hrm_lt
  have hpos_d2 : 0 ≤ r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 := by positivity
  have hnorm_d2 : ‖harmonicD2 Complex.koebeFun ((r : ℂ) ^ m)‖ =
      r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 := by
    have hv : harmonicD2 Complex.koebeFun ((r : ℂ) ^ m) =
        ((r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 : ℝ) : ℂ) := by
      rw [harmonicD2_koebeFun_local hmem_m]; push_cast; rw [← pow_mul, mul_comm m 2]
    rw [hv, Complex.norm_real, Real.norm_of_nonneg hpos_d2]
  have hnorm_sd2 : ‖harmonicScriptD2 Complex.koebeFun ((r : ℂ) ^ m)‖ =
      r ^ m * (1 + 4 * r ^ m + r ^ (2 * m)) / (1 - r ^ m) ^ 4 := by
    have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
    rw [harmonicScriptD2_eq_harmonicD2_of_analytic hk hmem_m, hnorm_d2]
  have hrp0 : 0 ≤ r ^ p := pow_nonneg hr0 p
  have hs_sum : Summable (fun n : ℕ ↦ (n : ℝ) * (r ^ p) ^ n) := by
    simpa using (hasSum_nat_mul_pow hrp0 hrp_lt).summable
  have hs_tail : ∀ k : ℕ, Summable (fun n : ℕ ↦ if k ≤ n then (n : ℝ) * (r ^ p) ^ n else 0) :=
    fun k ↦ hs_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hlt_tail : r ^ (p * N) * ((N : ℝ) + r ^ p - (N : ℝ) * r ^ p) / (1 - r ^ p) ^ 2 <
      tailMajorantPair Complex.koebeFun (fun _ ↦ 0) 2 (r ^ p) := by
    rw [pow_mul, ← tsum_tail_mul_pow hrp0 hrp_lt N, tailMajorantPair_koebeFun_local 2 hrp0 hrp_lt,
      ← tsum_tail_mul_pow hrp0 hrp_lt 2]
    refine (hs_tail N).tsum_lt_tsum (i := 2) (fun n ↦ ?_) ?_ (hs_tail 2)
    · split_ifs with hnN hn2
      · exact le_rfl
      · exfalso; omega
      · positivity
      · exact le_rfl
    · simp only [show ¬N ≤ 2 by omega, ↓reduceIte, le_rfl, Nat.cast_ofNat]
      exact mul_pos zero_lt_two (pow_pos (pow_pos hr.1 p) 2)
  refine ⟨Complex.isStableHarmonicUnivalent_koebeFun, Complex.isSchwarzMapOfOrder_pow hm,
    Complex.isSchwarzMapOfOrder_pow hp, hnorm_r.le, ?_, ?_⟩
  · rw [boundaryDist_koebeFun_local, hnorm_d2, hnorm_rp]
    rw [erratumEq4_3_apply] at hroot; linarith
  · rw [boundaryDist_koebeFun_local, hnorm_sd2, hnorm_rp]
    rw [erratumEq4_3_apply] at hroot; linarith

/-- Second-order convex-harmonic Bohr radius equation with explicit tail parameter `N`. -/
noncomputable def erratumEq4_4 (N m p : ℕ) (r : ℝ) : ℝ :=
  r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ (p * N) / (1 - r ^ p) - 1 / 2

/-- Definitional formula for `erratumEq4_4`. -/
theorem erratumEq4_4_def (N m p : ℕ) : erratumEq4_4 N m p = fun r ↦
    r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ (p * N) / (1 - r ^ p) - 1 / 2 := by rfl

/-- Pointwise evaluation formula for `erratumEq4_4`. -/
@[simp, grind =] theorem erratumEq4_4_apply (N m p : ℕ) (r : ℝ) :
    erratumEq4_4 N m p r =
      r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 + r ^ (p * N) / (1 - r ^ p) - 1 / 2 := by rfl

/-- Refutation of the `n = 2` vs `N` tail-index mismatch for the second-order convex-harmonic
bound: for every `N ≥ 3` and `m, p ≥ 1`, the root equation has a unique root `r ∈ (0, 1)`, yet
`Complex.convexHalfPlaneFun` violates the stated `n = 2` inequalities for both `D^2` and
`\mathscr{D}^2` at `z = (r : ℂ)`. -/
theorem erratum_thm4_4_mismatch {N m p : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ erratumEq4_4 N m p r = 0) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, erratumEq4_4 N m p r = 0 →
        Complex.IsStableHarmonicConvex Complex.convexHalfPlaneFun ∧
          Complex.IsSchwarzMapOfOrder m (fun w : ℂ ↦ w ^ m) ∧
          Complex.IsSchwarzMapOfOrder p (fun w : ℂ ↦ w ^ p) ∧
          ‖(r : ℂ)‖ ≤ r ∧
          boundaryDist Complex.convexHalfPlaneFun <
            ‖harmonicD2 Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ +
              tailMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) 2 ‖(r : ℂ) ^ p‖ ∧
          boundaryDist Complex.convexHalfPlaneFun <
            ‖harmonicScriptD2 Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ +
              tailMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) 2 ‖(r : ℂ) ^ p‖ := by
  have hm0 : m ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  have hN1 : 1 ≤ N := by omega
  have hcont : ContinuousOn (erratumEq4_4 N m p) (Ico 0 1) := by
    simp only [erratumEq4_4_def]
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
        pow_ne_zero 3 (sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 hm0).ne')
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
        sub_ne_zero.mpr (pow_lt_one₀ hr.1 hr.2 hp0).ne'
  have hmono : StrictMonoOn (erratumEq4_4 N m p) (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    simp only [erratumEq4_4_apply]
    have hpN : ∀ r : ℝ, r ^ (p * N) = (r ^ p) ^ N := fun r ↦ by rw [pow_mul]
    rw [hpN r₁, hpN r₂]
    have hpow_m : ∀ {r : ℝ}, r ∈ Ico 0 1 → r ^ m ∈ Ico (0 : ℝ) 1 := fun hr ↦
      ⟨pow_nonneg hr.1 m, pow_lt_one₀ hr.1 hr.2 hm0⟩
    have hpow_p : ∀ {r : ℝ}, r ∈ Ico 0 1 → r ^ p ∈ Ico (0 : ℝ) 1 := fun hr ↦
      ⟨pow_nonneg hr.1 p, pow_lt_one₀ hr.1 hr.2 hp0⟩
    have h1 := mul_one_add_div_one_sub_cube_strictMono_local (hpow_m hr₁) (hpow_m hr₂)
      (pow_lt_pow_left₀ hr₁₂ hr₁.1 hm0)
    have h2 := pow_div_one_sub_strictMono_local hN1 (hpow_p hr₁) (hpow_p hr₂)
      (pow_lt_pow_left₀ hr₁₂ hr₁.1 hp0)
    linarith
  have h0 : erratumEq4_4 N m p 0 < 0 := by
    rw [erratumEq4_4_apply, zero_pow hm0, zero_pow (mul_ne_zero hp0 (by omega)), zero_pow hp0]
    norm_num
  have htop : Tendsto (erratumEq4_4 N m p) (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun r : ℝ ↦ r ^ m * (1 + r ^ m)) (𝓝[<] 1) (𝓝 2) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ m * (1 + r ^ m)) := by fun_prop
      exact ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).trans_eq
        (by norm_num)
    have hdiv :
        Tendsto (fun r : ℝ ↦ r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3) (𝓝[<] 1) atTop := by
      simpa only [div_eq_mul_inv] using
        hnum.pos_mul_atTop two_pos (tendsto_inv_one_sub_pow_atTop hm0 (by omega))
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_
      (hdiv.atTop_add (tendsto_const_nhds (x := -(1 / 2 : ℝ))))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have h1p : 0 < 1 - r ^ p := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 hp0)
    have hnonneg : 0 ≤ r ^ (p * N) / (1 - r ^ p) := div_nonneg (pow_nonneg hr.1.le _) h1p.le
    rw [erratumEq4_4_apply]; linarith
  refine ⟨existsUnique_root_Ioo_of_continuousOn_strictMono hcont hmono h0 htop, ?_⟩
  intro r hr hroot
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hnorm_rm : ‖(r : ℂ) ^ m‖ = r ^ m := by rw [norm_pow, hnorm_r]
  have hnorm_rp : ‖(r : ℂ) ^ p‖ = r ^ p := by rw [norm_pow, hnorm_r]
  have hr0 : 0 ≤ r := hr.1.le
  have hrm_lt : r ^ m < 1 := pow_lt_one₀ hr0 hr.2 hm0
  have hrp_lt : r ^ p < 1 := pow_lt_one₀ hr0 hr.2 hp0
  have hmem_m : (r : ℂ) ^ m ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm_rm]; exact hrm_lt
  have h1m : 0 < 1 - r ^ m := sub_pos.mpr hrm_lt
  have hpos_d2 : 0 ≤ r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by positivity
  have hnorm_d2 : ‖harmonicD2 Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ =
      r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by
    have hv : harmonicD2 Complex.convexHalfPlaneFun ((r : ℂ) ^ m) =
        ((r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 : ℝ) : ℂ) := by
      rw [harmonicD2_convexHalfPlaneFun_local hmem_m]; push_cast; rfl
    rw [hv, Complex.norm_real, Real.norm_of_nonneg hpos_d2]
  have hnorm_sd2 : ‖harmonicScriptD2 Complex.convexHalfPlaneFun ((r : ℂ) ^ m)‖ =
      r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by
    have hl := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn
    rw [harmonicScriptD2_eq_harmonicD2_of_analytic (hl.analyticOnNhd isOpen_ball) hmem_m,
      hnorm_d2]
  have htail2 : tailMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) 2 (r ^ p) =
      (r ^ p) ^ 2 / (1 - r ^ p) :=
    tailMajorantPair_convexHalfPlaneFun_local (by omega) (pow_nonneg hr0 p) hrp_lt
  have hlt_tail : r ^ (p * N) / (1 - r ^ p) < (r ^ p) ^ 2 / (1 - r ^ p) := by
    rw [pow_mul]
    exact div_lt_div_of_pos_right (pow_lt_pow_right_of_lt_one₀ (pow_pos hr.1 p) hrp_lt (by omega))
      (sub_pos.mpr hrp_lt)
  refine ⟨Complex.isStableHarmonicConvex_convexHalfPlaneFun,
    Complex.isSchwarzMapOfOrder_pow hm, Complex.isSchwarzMapOfOrder_pow hp, hnorm_r.le, ?_, ?_⟩
  · rw [boundaryDist_convexHalfPlaneFun_local, hnorm_d2, hnorm_rp, htail2]
    rw [erratumEq4_4_apply] at hroot; linarith
  · rw [boundaryDist_convexHalfPlaneFun_local, hnorm_sd2, hnorm_rp, htail2]
    rw [erratumEq4_4_apply] at hroot; linarith

/-- Non-existence of roots for `erratumEq4_4 0 m p` on `(0, 1)` when `m, p ≥ 1`: at `N = 0`
the value at `0` is `1/2` (rather than `-1/2`) and strictly exceeds `1/2` throughout `(0, 1)`. -/
theorem erratum_thm4_4_no_root_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    erratumEq4_4 0 m p 0 = 1 / 2 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, 1 / 2 < erratumEq4_4 0 m p r ∧ erratumEq4_4 0 m p r ≠ 0 := by
  have hm0 : m ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [erratumEq4_4_apply, mul_zero, pow_zero, zero_pow hm0, zero_pow hp0]; norm_num
  · have hr0 : 0 ≤ r := hr.1.le
    have h1m : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one₀ hr0 hr.2 hm0)
    have hrm_ge : 0 ≤ r ^ m * (1 + r ^ m) / (1 - r ^ m) ^ 3 := by positivity
    have h1p_pos : 0 < 1 - r ^ p := sub_pos.mpr (pow_lt_one₀ hr0 hr.2 hp0)
    have hone_lt : (1 : ℝ) < 1 / (1 - r ^ p) :=
      one_lt_one_div h1p_pos (by linarith [pow_pos hr.1 p])
    rw [erratumEq4_4_apply, mul_zero, pow_zero]
    exact ⟨by linarith, by linarith⟩

/-- Refutation of the claim that `harmonicD f` is sense-preserving on `Metric.ball 0 1`
(and that `S_r / \pi \ge 0`): for the stable harmonic univalent map `witnessMap`, the complex
Jacobian `complexJacobian (harmonicD witnessMap)` is `-5/4 < 0` at `3/4`, and the normalized
disk-area integral `S_{4/5} / \pi` equals `-112/625 < 0`. -/
theorem erratum_sec5_not_sensePreserving :
    Complex.IsStableHarmonicUnivalent witnessMap ∧
      Complex.complexJacobian (harmonicD witnessMap) (3 / 4 : ℂ) = -(5 / 4 : ℝ) ∧
      Complex.complexJacobian (harmonicD witnessMap) (3 / 4 : ℂ) < 0 ∧
      ¬ Complex.IsSensePreservingOn (harmonicD witnessMap) (ball (0 : ℂ) 1) ∧
      Real.pi⁻¹ * ∫ z in ball (0 : ℂ) (4 / 5 : ℝ),
          Complex.complexJacobian (harmonicD witnessMap) z = -(112 / 625 : ℝ) ∧
      Real.pi⁻¹ * ∫ z in ball (0 : ℂ) (4 / 5 : ℝ),
          Complex.complexJacobian (harmonicD witnessMap) z < 0 := by
  let h : ℂ → ℂ := fun z ↦ z
  let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2
  have hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := analyticOnNhd_id
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)
  have hdg_eq : ∀ z : ℂ, deriv g z = z := fun z ↦ congrFun witnessG_deriv_eq z
  have hfg : witnessMap = fun w ↦ h w + conj (g w) := funext fun w ↦ by
    simp only [witnessMap_apply, h, g, map_mul, map_div₀, map_one, map_ofNat]
  have hD_eq : harmonicD witnessMap = fun w ↦ w + conj (-w ^ 2) := funext fun z ↦ by
    rw [hfg, harmonicD_add_conj (by fun_prop : DifferentiableAt ℂ h z) (by fun_prop), hdg_eq z]
    simp [h, map_neg, sub_eq_add_neg, sq]
  have hJ_val : ∀ z : ℂ,
      Complex.complexJacobian (harmonicD witnessMap) z = 1 - 4 * ‖z‖ ^ 2 := fun z ↦ by
    have hd1 : deriv (fun w : ℂ ↦ w) z = 1 := congrFun deriv_id'' z
    have hd2 : deriv (fun w : ℂ ↦ -w ^ 2) z = -(2 * z) :=
      ((hasDerivAt_pow 2 z).neg.congr_deriv (by ring)).deriv
    rw [hD_eq, Complex.complexJacobian_add_conj
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w) z) (by fun_prop),
      hd1, hd2, norm_one, one_pow, norm_neg, norm_mul, Complex.norm_ofNat, mul_pow]
    norm_num
  have hJ34 : Complex.complexJacobian (harmonicD witnessMap) (3 / 4 : ℂ) = -(5 / 4 : ℝ) := by
    rw [hJ_val]; norm_num
  have hnot_sp : ¬ Complex.IsSensePreservingOn (harmonicD witnessMap) (ball (0 : ℂ) 1) := by
    intro hsp
    have hpos := (Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hsp) (3 / 4 : ℂ)
      (by rw [mem_ball_zero_iff]; norm_num)
    linarith
  have hint_eq :
      (∫ z in ball (0 : ℂ) (4 / 5 : ℝ), Complex.complexJacobian (harmonicD witnessMap) z) =
        ∫ z in ball (0 : ℂ) (4 / 5 : ℝ),
          Complex.complexJacobian (fun w ↦ w * deriv h w - conj (w * deriv g w)) z := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    have hev : harmonicD witnessMap =ᶠ[𝓝 z] fun w ↦ w * deriv h w - conj (w * deriv g w) := by
      rw [hD_eq]
      exact Filter.Eventually.of_forall fun w ↦ by
        dsimp only; rw [hdg_eq w]; simp [h, map_neg, sub_eq_add_neg, sq]
    simp only [Complex.complexJacobian_apply, hev.planarWirtingerDeriv,
      hev.planarWirtingerDerivBar]
  have hparse := Complex.setIntegral_ball_complexJacobian_radialDeriv hh hg
    (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
  have ha1 : ‖iteratedDeriv 1 h 0 / ((1).factorial : ℂ)‖ = 1 := by
    rw [iteratedDeriv_one, show deriv h 0 = 1 by simp [h]]; norm_num
  have ha_ge : ∀ n : ℕ, 2 ≤ n → ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ = 0 := fun n hn ↦ by
    rw [← taylorCoeff_eq_div, witnessH_taylorCoeff_ge_two hn, norm_zero]
  have hb1 : ‖iteratedDeriv 1 g 0 / ((1).factorial : ℂ)‖ = 0 := by
    rw [iteratedDeriv_one, hdg_eq 0]; simp
  have hb2 : ‖iteratedDeriv 2 g 0 / ((2).factorial : ℂ)‖ = 1 / 2 := by
    rw [← taylorCoeff_eq_div, witnessG_taylorCoeff_two]; norm_num
  have hb_ge : ∀ n : ℕ, 3 ≤ n → ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ = 0 := fun n hn ↦ by
    rw [← taylorCoeff_eq_div, witnessG_taylorCoeff_ge_three hn, norm_zero]
  have hsum_val : Real.pi⁻¹ * ∫ z in ball (0 : ℂ) (4 / 5 : ℝ),
      Complex.complexJacobian (harmonicD witnessMap) z = -(112 / 625 : ℝ) := by
    rw [hint_eq, hparse]
    have hsupp : ∀ n : ℕ, n ∉ Finset.range 2 →
        (n + 1 : ℝ) ^ 3 *
          (‖iteratedDeriv (n + 1) h 0 / ((n + 1).factorial : ℂ)‖ ^ 2 -
            ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) *
          (4 / 5 : ℝ) ^ (2 * (n + 1)) = 0 := fun n hn ↦ by
      rw [ha_ge (n + 1) (by rw [Finset.mem_range, not_lt] at hn; omega),
        hb_ge (n + 1) (by rw [Finset.mem_range, not_lt] at hn; omega)]
      ring
    rw [tsum_eq_sum hsupp, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add]; rw [ha1, hb1, ha_ge 2 le_rfl, hb2]; norm_num
  exact ⟨witnessMap_isStableHarmonicUnivalent, hJ34, by linarith, hnot_sp, hsum_val, by linarith⟩

end ErrataTheorems

end Papers.arxiv_2511_11064
