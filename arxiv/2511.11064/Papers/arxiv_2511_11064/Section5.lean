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

public import PaperLib.Analysis.HarmonicMapping.DiskAreaParseval
public import Papers.arxiv_2511_11064.Section2

import PaperLib.Analysis.HarmonicMapping.Basic

/-!
# Section 5: Improved Bohr Inequality in Terms of $S_r / \pi$ (`arXiv:2511.11064`)

Formalizes Section 5 of Majumder, Sarkar, and Ahamed (`arXiv:2511.11064`), establishing the
sharp improved Bohr inequality combining the Bohr majorant $M(|\omega_m(z)|)$ with a
nonnegative polynomial $P_k(S_r / \pi)$ in the radial-derivative area ratio
$S_r / \pi = \pi^{-1} \iint_{|z|<r} J_{Df}(z)\,dx\,dy$ for stable harmonic univalent
mappings on the unit disk.

Note that the source paper claims $J_{Df}(z) > 0$ on $\mathbb{D}$ (whence $S_r/\pi \ge 0$),
which is false for general stable harmonic univalent maps (see `Errata.lean`); nevertheless, the
main theorem and its sharpness hold unconditionally without any sense-preserving assumption on
$Df$, because $|S_r/\pi|$ satisfies the sharp upper bound and $x^i \le |x|^i$ for all
$i \ge 1$ regardless of the sign of $S_r/\pi$.

## Main declarations

* `radialDerivAreaRatio`, `hasSum_radialDerivAreaRatio`, `radialDerivAreaRatio_eq_tsum`,
  `abs_radialDerivAreaRatio_le`, `radialDerivAreaRatio_koebeFun`: normalized radial-derivative
  disk-area integral $S_r / \pi$, its Parseval series, sharp $|S_r/\pi|$ bound, and Koebe
  extremal value.
* `areaPoly`, `areaPoly_le_of_abs_le`: polynomial $P_k(t) = \sum_{i=1}^k a_i t^i$ with
  nonnegative coefficients and absolute-value comparison $P_k(x) \le P_k(y)$ for $|x| \le y$.
* `bohrEq5_1`, `existsUnique_root_5_1`, `bohrRadius5_1`: defining equation and unique sharp
  Bohr radius $r_{m,k} \in (0, 1)$.
* `theorem_5_1`, `theorem_5_1_sharpness`: sharp improved Bohr inequality and Koebe sharpness.
* `remark_5_1_i`, `remark_5_1_i_sharpness`, `remark_5_1_ii_of_schwarz`, `remark_5_1_ii`,
  `remark_5_1_ii_sharpness`: specializations for $P_1(t) = t$ and
  $P_k(t) = \frac{16}{9} t + \lambda t^2 + \sum_{i=3}^k a_i t^i$, together with Koebe sharpness.

## Source correspondence

Corresponds to `Majumder.tex` (`\label{Sec-5}`):

* `\label{Qn-5.1}`, `\label{Th-5.1}`, `\label{jk1}`, `\label{Eq-5.4}`:
  `radialDerivAreaRatio`, `areaPoly`, `bohrEq5_1`, `existsUnique_root_5_1`, `bohrRadius5_1`,
  `theorem_5_1`, `theorem_5_1_sharpness`.
* `\label{Eq-5.1}`: `remark_5_1_i`, `remark_5_1_i_sharpness`, `remark_5_1_ii_of_schwarz`,
  `remark_5_1_ii`, `remark_5_1_ii_sharpness`.
-/

public section

namespace Papers.arxiv_2511_11064

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Topology

/-! ### Radial-derivative disk-area ratio $S_r / \pi$ -/

section AreaRatio

/-- Normalized disk-area Jacobian integral $S_r / \pi$ of the radial derivative `harmonicD f`
over `Metric.ball (0 : ℂ) r`. -/
noncomputable def radialDerivAreaRatio (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ z in ball (0 : ℂ) r, Complex.complexJacobian (harmonicD f) z

/-- Definitional formula for `radialDerivAreaRatio`. -/
theorem radialDerivAreaRatio_def (f : ℂ → ℂ) : radialDerivAreaRatio f = fun r ↦
    Real.pi⁻¹ * ∫ z in ball (0 : ℂ) r, Complex.complexJacobian (harmonicD f) z := by rfl

/-- Pointwise evaluation formula for `radialDerivAreaRatio`. -/
@[simp, grind =] theorem radialDerivAreaRatio_apply (f : ℂ → ℂ) (r : ℝ) :
    radialDerivAreaRatio f r =
      Real.pi⁻¹ * ∫ z in ball (0 : ℂ) r, Complex.complexJacobian (harmonicD f) z := by rfl

/-- Parseval `HasSum` representation of `radialDerivAreaRatio f r` for a harmonic mapping
`f = h + \overline{g}` on the open unit disk when `0 ≤ r < 1`. -/
theorem hasSum_radialDerivAreaRatio {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hf : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun n : ℕ ↦
        (n + 1 : ℝ) ^ 3 *
          (‖Complex.taylorCoeff h (n + 1)‖ ^ 2 -
            ‖Complex.taylorCoeff g (n + 1)‖ ^ 2) *
          r ^ (2 * (n + 1)))
      (radialDerivAreaRatio f r) := by
  have hparse := Complex.hasSum_diskArea_complexJacobian_radialDeriv hh hg hr0 hr1
  have hint : (∫ z in ball (0 : ℂ) r,
      Complex.complexJacobian (fun w ↦ w * deriv h w - conj (w * deriv g w)) z) =
      ∫ z in ball (0 : ℂ) r, Complex.complexJacobian (harmonicD f) z := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hball : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := ball_subset_ball hr1.le
    have hev : (fun w ↦ w * deriv h w - conj (w * deriv g w)) =ᶠ[𝓝 z] harmonicD f := by
      filter_upwards [isOpen_ball.mem_nhds (hball hz)] with w hw
      rw [harmonicD_congr_eqOn isOpen_ball hf hw,
        harmonicD_add_conj (hh w hw).differentiableAt (hg w hw).differentiableAt]
    simp only [Complex.complexJacobian_apply, hev.planarWirtingerDeriv,
      hev.planarWirtingerDerivBar]
  rw [hint, ← radialDerivAreaRatio_apply] at hparse
  exact hparse.congr_fun fun n ↦ by simp only [taylorCoeff_eq_div]

/-- Closed `∑'` representation of `radialDerivAreaRatio f r` for `f = h + \overline{g}` when
`0 ≤ r < 1`. -/
theorem radialDerivAreaRatio_eq_tsum {f h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hf : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialDerivAreaRatio f r =
      ∑' n : ℕ,
        (n + 1 : ℝ) ^ 3 *
          (‖Complex.taylorCoeff h (n + 1)‖ ^ 2 -
            ‖Complex.taylorCoeff g (n + 1)‖ ^ 2) *
          r ^ (2 * (n + 1)) :=
  (hasSum_radialDerivAreaRatio hh hg hf hr0 hr1).tsum_eq.symm

private lemma hasSum_succ_pow_five_mul_sq_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) ^ 5 * r ^ (2 * (n + 1)))
      ((r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6) := by
  have hr20 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr21 : r ^ 2 < 1 := by nlinarith
  have h5 := hasSum_nat_pow_five_mul_pow hr20 hr21
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) ^ 5 * (r ^ 2) ^ n) 1).mpr h5
  have h0 : ∑ k ∈ Finset.range 1, (k : ℝ) ^ 5 * (r ^ 2) ^ k = 0 := by simp
  have hr_eq :
      (r ^ 2 + 26 * (r ^ 2) ^ 2 + 66 * (r ^ 2) ^ 3 + 26 * (r ^ 2) ^ 4 + (r ^ 2) ^ 5) /
          (1 - r ^ 2) ^ 6 =
        (r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6 := by ring
  rw [h0, sub_zero, hr_eq] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  push_cast
  rw [← pow_mul]

/-- Sharp absolute-value upper bound on `radialDerivAreaRatio f r` for every stable harmonic
univalent map `f` and `0 ≤ r < 1`, holding unconditionally without assuming `Df` is
sense-preserving. -/
theorem abs_radialDerivAreaRatio_le {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |radialDerivAreaRatio f r| ≤
      (r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shu hf
  let s : ℕ → ℝ := fun n ↦
    (n + 1 : ℝ) ^ 3 *
      (‖Complex.taylorCoeff h (n + 1)‖ ^ 2 - ‖Complex.taylorCoeff g (n + 1)‖ ^ 2) *
      r ^ (2 * (n + 1))
  have hs_sum : HasSum s (radialDerivAreaRatio f r) :=
    hasSum_radialDerivAreaRatio hh hg hfg hr0 hr1
  have hmaj_sum := hasSum_succ_pow_five_mul_sq_pow hr0 hr1
  have hle : ∀ n : ℕ, ‖s n‖ ≤ (n + 1 : ℝ) ^ 5 * r ^ (2 * (n + 1)) := by
    intro n
    have hb := lemma_2_1 hf hh hg hg0 hfg (n + 1)
    have hdiff : |‖Complex.taylorCoeff h (n + 1)‖ - ‖Complex.taylorCoeff g (n + 1)‖| ≤
        (n + 1 : ℝ) := by
      simpa using hb.1.trans (hb.2.1.trans hb.2.2)
    have hsum : ‖Complex.taylorCoeff h (n + 1)‖ + ‖Complex.taylorCoeff g (n + 1)‖ ≤
        (n + 1 : ℝ) := by
      simpa using hb.2.2
    have hsq : |‖Complex.taylorCoeff h (n + 1)‖ ^ 2 - ‖Complex.taylorCoeff g (n + 1)‖ ^ 2| ≤
        (n + 1 : ℝ) ^ 2 := by
      rw [sq_sub_sq, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc
        (‖Complex.taylorCoeff h (n + 1)‖ + ‖Complex.taylorCoeff g (n + 1)‖) *
            |‖Complex.taylorCoeff h (n + 1)‖ - ‖Complex.taylorCoeff g (n + 1)‖|
            ≤ (n + 1 : ℝ) * (n + 1 : ℝ) :=
              mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
        _ = (n + 1 : ℝ) ^ 2 := by ring
    rw [Real.norm_eq_abs]
    dsimp [s]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) ^ 3),
      abs_of_nonneg (pow_nonneg hr0 _)]
    calc
      (n + 1 : ℝ) ^ 3 *
            |‖Complex.taylorCoeff h (n + 1)‖ ^ 2 - ‖Complex.taylorCoeff g (n + 1)‖ ^ 2| *
          r ^ (2 * (n + 1))
          ≤ (n + 1 : ℝ) ^ 3 * (n + 1 : ℝ) ^ 2 * r ^ (2 * (n + 1)) := by gcongr
      _ = (n + 1 : ℝ) ^ 5 * r ^ (2 * (n + 1)) := by ring
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖s n‖) :=
    hmaj_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc
    |radialDerivAreaRatio f r| = ‖∑' n : ℕ, s n‖ := by
      rw [hs_sum.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖s n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (n + 1 : ℝ) ^ 5 * r ^ (2 * (n + 1)) :=
      hnorm_sum.tsum_le_tsum hle hmaj_sum.summable
    _ = (r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6 :=
      hmaj_sum.tsum_eq

/-- Exact evaluation of `radialDerivAreaRatio` on `Complex.koebeFun` for `0 ≤ r < 1`. -/
theorem radialDerivAreaRatio_koebeFun {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialDerivAreaRatio Complex.koebeFun r =
      (r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6 := by
  have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  have hfg : Set.EqOn Complex.koebeFun (fun w ↦ Complex.koebeFun w + conj (0 : ℂ))
      (ball (0 : ℂ) 1) := fun _ _ ↦ by simp
  rw [radialDerivAreaRatio_eq_tsum hk analyticOnNhd_const hfg hr0 hr1,
    ← (hasSum_succ_pow_five_mul_sq_pow hr0 hr1).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hb0 : ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) (n + 1)‖ = 0 := by
    simp [taylorCoeff_eq_div]
  have ha : ‖Complex.taylorCoeff Complex.koebeFun (n + 1)‖ = (n + 1 : ℝ) := by
    rw [taylorCoeff_koebeFun, ← Nat.cast_add_one, Complex.norm_natCast]
  rw [ha, hb0]
  ring

end AreaRatio

/-! ### Area polynomial $P_k(t)$ and Bohr radius equation -/

section PolynomialAndRadius

/-- Polynomial $P_k(t) = \sum_{i=1}^k a_i t^i$ in the radial-derivative area ratio. -/
def areaPoly (k : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, a i * t ^ i

/-- Definitional formula for `areaPoly`. -/
theorem areaPoly_def (k : ℕ) (a : ℕ → ℝ) :
    areaPoly k a = fun t ↦ ∑ i ∈ Finset.Icc 1 k, a i * t ^ i := by rfl

/-- Pointwise evaluation formula for `areaPoly`. -/
@[simp, grind =] theorem areaPoly_apply (k : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    areaPoly k a t = ∑ i ∈ Finset.Icc 1 k, a i * t ^ i := by rfl

/-- Evaluation of `areaPoly` at `0` equals `0`. -/
theorem areaPoly_zero (k : ℕ) (a : ℕ → ℝ) : areaPoly k a 0 = 0 := by
  rw [areaPoly_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by
    have := (Finset.mem_Icc.mp hi).1
    omega
  rw [zero_pow hi0, mul_zero]

/-- Continuity of `areaPoly k a`. -/
theorem continuous_areaPoly (k : ℕ) (a : ℕ → ℝ) : Continuous (areaPoly k a) := by
  simp only [areaPoly_def]
  fun_prop

/-- Nonnegativity of `areaPoly k a t` when `0 ≤ t` and coefficients on `1..k` are nonnegative. -/
theorem areaPoly_nonneg {k : ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ areaPoly k a t := by
  rw [areaPoly_apply]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (pow_nonneg ht i)

/-- Monotonicity of `areaPoly k a` on `[0, ∞)` when coefficients on `1..k` are nonnegative. -/
theorem areaPoly_mono {k : ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : areaPoly k a x ≤ areaPoly k a y := by
  rw [areaPoly_apply, areaPoly_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (ha i hi)

/-- Comparison `areaPoly k a x ≤ areaPoly k a y` whenever `|x| ≤ y` and coefficients on `1..k`
are nonnegative, valid regardless of the sign of `x`. -/
theorem areaPoly_le_of_abs_le {k : ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    {x y : ℝ} (hxy : |x| ≤ y) : areaPoly k a x ≤ areaPoly k a y := by
  rw [areaPoly_apply, areaPoly_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hpow : x ^ i ≤ y ^ i := calc
    x ^ i ≤ |x ^ i| := le_abs_self _
    _ = |x| ^ i := abs_pow x i
    _ ≤ y ^ i := pow_le_pow_left₀ (abs_nonneg x) hxy i
  exact mul_le_mul_of_nonneg_left hpow (ha i hi)

/-- Defining function for the area-polynomial Bohr radius equation. -/
noncomputable def bohrEq5_1 (m k : ℕ) (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  r ^ m / (1 - r ^ m) ^ 2 +
    areaPoly k a ((r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6) -
    1 / 4

/-- Definitional formula for `bohrEq5_1`. -/
theorem bohrEq5_1_def (m k : ℕ) (a : ℕ → ℝ) : bohrEq5_1 m k a = fun r ↦
    r ^ m / (1 - r ^ m) ^ 2 +
      areaPoly k a
        ((r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6) -
      1 / 4 := by rfl

/-- Pointwise evaluation formula for `bohrEq5_1`. -/
@[simp, grind =] theorem bohrEq5_1_apply (m k : ℕ) (a : ℕ → ℝ) (r : ℝ) :
    bohrEq5_1 m k a r =
      r ^ m / (1 - r ^ m) ^ 2 +
        areaPoly k a
          ((r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6) -
        1 / 4 := by rfl

private lemma one_sub_pow_ne_zero_of_mem_Ico {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : 1 - r ^ m ≠ 0 := by
  have hlt : r ^ m < 1 := pow_lt_one₀ hr.1 hr.2 (by omega)
  linarith

private lemma areaRatioMajorant_nonneg {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    0 ≤ (r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6 := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  positivity

private lemma areaRatioMajorant_monoOn :
    MonotoneOn
      (fun r : ℝ ↦ (r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6)
      (Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have h10 : 0 ≤ r₁ ^ 2 := sq_nonneg r₁
  have h11 : r₁ ^ 2 < 1 := by nlinarith [hr₁.1, hr₁.2]
  have h20 : 0 ≤ r₂ ^ 2 := sq_nonneg r₂
  have h21 : r₂ ^ 2 < 1 := by nlinarith [hr₂.1, hr₂.2]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁.1 hr₁₂ 2
  have hs₁ := hasSum_nat_pow_five_mul_pow h10 h11
  have hs₂ := hasSum_nat_pow_five_mul_pow h20 h21
  have heq₁ :
      (r₁ ^ 2 + 26 * r₁ ^ 4 + 66 * r₁ ^ 6 + 26 * r₁ ^ 8 + r₁ ^ 10) / (1 - r₁ ^ 2) ^ 6 =
        ∑' n : ℕ, (n : ℝ) ^ 5 * (r₁ ^ 2) ^ n := by
    rw [hs₁.tsum_eq]
    ring
  have heq₂ :
      (r₂ ^ 2 + 26 * r₂ ^ 4 + 66 * r₂ ^ 6 + 26 * r₂ ^ 8 + r₂ ^ 10) / (1 - r₂ ^ 2) ^ 6 =
        ∑' n : ℕ, (n : ℝ) ^ 5 * (r₂ ^ 2) ^ n := by
    rw [hs₂.tsum_eq]
    ring
  dsimp only
  rw [heq₁, heq₂]
  exact hs₁.summable.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h10 hsq n) (by positivity))
    hs₂.summable

/-- Continuity of `bohrEq5_1 m k a` on `[0, 1)` when `1 ≤ m`. -/
theorem bohrEq5_1_continuousOn {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : ℕ → ℝ) :
    ContinuousOn (bohrEq5_1 m k a) (Ico 0 1) := by
  simp only [bohrEq5_1_def]
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ m / (1 - r ^ m) ^ 2) (Ico 0 1) := by
    refine ContinuousOn.div (continuous_pow m).continuousOn ?_ fun r hr ↦
      pow_ne_zero 2 (one_sub_pow_ne_zero_of_mem_Ico hm hr)
    exact ((continuous_const.sub (continuous_pow m)).pow 2).continuousOn
  have hrat : ContinuousOn
      (fun r : ℝ ↦ (r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6)
      (Ico 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
      pow_ne_zero 6 (one_sub_pow_ne_zero_of_mem_Ico (by omega) hr)
  have h2 : ContinuousOn
      (fun r : ℝ ↦ areaPoly k a
        ((r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6))
      (Ico 0 1) :=
    (continuous_areaPoly k a).comp_continuousOn hrat
  exact (h1.add h2).sub continuousOn_const

/-- Strict monotonicity of `bohrEq5_1 m k a` on `[0, 1)` when `1 ≤ m` and the polynomial
coefficients on `1..k` are nonnegative. -/
theorem bohrEq5_1_strictMonoOn {m k : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) : StrictMonoOn (bohrEq5_1 m k a) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  simp only [bohrEq5_1_apply]
  have hpow_lt : r₁ ^ m < r₂ ^ m := pow_lt_pow_left₀ hr₁₂ hr₁.1 (by omega)
  have hm₁ : r₁ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₁.1 m, pow_lt_one₀ hr₁.1 hr₁.2 (by omega)⟩
  have hm₂ : r₂ ^ m ∈ Ico (0 : ℝ) 1 := ⟨pow_nonneg hr₂.1 m, pow_lt_one₀ hr₂.1 hr₂.2 (by omega)⟩
  have hterm1 : r₁ ^ m / (1 - r₁ ^ m) ^ 2 < r₂ ^ m / (1 - r₂ ^ m) ^ 2 :=
    div_one_sub_sq_strictMono hm₁ hm₂ hpow_lt
  have hterm2 :
      areaPoly k a
          ((r₁ ^ 2 + 26 * r₁ ^ 4 + 66 * r₁ ^ 6 + 26 * r₁ ^ 8 + r₁ ^ 10) / (1 - r₁ ^ 2) ^ 6) ≤
        areaPoly k a
          ((r₂ ^ 2 + 26 * r₂ ^ 4 + 66 * r₂ ^ 6 + 26 * r₂ ^ 8 + r₂ ^ 10) / (1 - r₂ ^ 2) ^ 6) :=
    areaPoly_mono ha (areaRatioMajorant_nonneg hr₁)
      (areaRatioMajorant_monoOn hr₁ hr₂ hr₁₂.le)
  linarith

/-- Value of `bohrEq5_1 m k a` at `0`: `bohrEq5_1 m k a 0 = -(1 / 4)` when `1 ≤ m`. -/
theorem bohrEq5_1_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : ℕ → ℝ) :
    bohrEq5_1 m k a 0 = -(1 / 4) := by
  have hm0 : m ≠ 0 := by omega
  have hrat0 :
      ((0 : ℝ) ^ 2 + 26 * (0 : ℝ) ^ 4 + 66 * (0 : ℝ) ^ 6 + 26 * (0 : ℝ) ^ 8 + (0 : ℝ) ^ 10) /
          (1 - (0 : ℝ) ^ 2) ^ 6 =
        0 := by norm_num
  rw [bohrEq5_1_apply, zero_pow hm0, hrat0, areaPoly_zero]
  norm_num

/-- Divergence of `bohrEq5_1 m k a` to `+∞` as `r → 1⁻` when `1 ≤ m` and coefficients on `1..k`
are nonnegative. -/
theorem bohrEq5_1_tendsto_atTop {m k : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    Tendsto (bohrEq5_1 m k a) (𝓝[<] 1) atTop := by
  have hm_tend : Tendsto (fun r : ℝ ↦ r ^ m) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_pow m : Continuous fun r : ℝ ↦ r ^ m).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact pow_lt_one₀ hr.1.le hr.2 (by omega)
  have hden : Tendsto (fun r : ℝ ↦ (1 - r ^ m) ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ (1 - r ^ m) ^ 2) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hlt : r ^ m < 1 := pow_lt_one₀ hr.1.le hr.2 (by omega)
      exact sq_pos_of_pos (sub_pos.mpr hlt)
  have hinv : Tendsto (fun r : ℝ ↦ ((1 - r ^ m) ^ 2)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hnum : Tendsto (fun r : ℝ ↦ r ^ m) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_iff.mp hm_tend |>.1
  have hdiv : Tendsto (fun r : ℝ ↦ r ^ m / (1 - r ^ m) ^ 2) (𝓝[<] 1) atTop := by
    simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_one hinv
  have hlow : Tendsto (fun r : ℝ ↦ r ^ m / (1 - r ^ m) ^ 2 - 1 / 4) (𝓝[<] 1) atTop :=
    hdiv.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hnonneg :
      0 ≤ areaPoly k a
        ((r ^ 2 + 26 * r ^ 4 + 66 * r ^ 6 + 26 * r ^ 8 + r ^ 10) / (1 - r ^ 2) ^ 6) :=
    areaPoly_nonneg ha (areaRatioMajorant_nonneg ⟨hr.1.le, hr.2⟩)
  rw [bohrEq5_1_apply]
  linarith

/-- Existence and uniqueness of the root in `(0, 1)` of `bohrEq5_1 m k a r = 0`. -/
theorem existsUnique_root_5_1 {m k : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ bohrEq5_1 m k a r = 0 :=
  existsUnique_root_Ioo_of_continuousOn_strictMono
    (bohrEq5_1_continuousOn hm k a)
    (bohrEq5_1_strictMonoOn hm ha)
    (by rw [bohrEq5_1_zero hm k a]; norm_num)
    (bohrEq5_1_tendsto_atTop hm ha)

/-- Unique Bohr radius $r_{m,k} \in (0, 1)$ solving `bohrEq5_1 m k a r = 0`. -/
noncomputable def bohrRadius5_1 (m k : ℕ) (a : ℕ → ℝ) (hm : 1 ≤ m)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) : ℝ :=
  uniqueRootIoo
    (bohrEq5_1_continuousOn hm k a)
    (bohrEq5_1_strictMonoOn hm ha)
    (by rw [bohrEq5_1_zero hm k a]; norm_num)
    (bohrEq5_1_tendsto_atTop hm ha)

/-- The radius `bohrRadius5_1` lies in `(0, 1)`. -/
theorem bohrRadius5_1_mem_Ioo {m k : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    bohrRadius5_1 m k a hm ha ∈ Set.Ioo 0 1 :=
  uniqueRootIoo_mem_Ioo _ _ _ _

/-- `bohrEq5_1` vanishes at `bohrRadius5_1`. -/
theorem bohrRadius5_1_eval_eq_zero {m k : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    bohrEq5_1 m k a (bohrRadius5_1 m k a hm ha) = 0 :=
  uniqueRootIoo_eval_eq_zero _ _ _ _

/-- Uniqueness characterization of `bohrRadius5_1`. -/
theorem bohrRadius5_1_eq_of_eq_zero {m k : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (hzero : bohrEq5_1 m k a r = 0) :
    bohrRadius5_1 m k a hm ha = r :=
  uniqueRootIoo_eq_of_eq_zero _ _ _ _ hr hzero

end PolynomialAndRadius

/-! ### Main Theorem, Sharpness, and Remarks -/

section MainTheorem

/-- Improved Bohr inequality in terms of `areaPoly k a (radialDerivAreaRatio f ‖z‖)` for
stable harmonic univalent mappings `f = h + \overline{g}` (`g 0 = 0`), Schwarz maps
`ωm` of order `m ≥ 1`, and polynomial degree `k ≥ 1`. -/
theorem theorem_5_1 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {m : ℕ} {ωm : ℂ → ℂ} (hωm : Complex.IsSchwarzMapOfOrder m ωm)
    (k : ℕ) (_hk : 1 ≤ k) {a : ℕ → ℝ} (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    {z : ℂ} (hz : ‖z‖ ≤ bohrRadius5_1 m k a hωm.one_le ha) :
    bohrMajorantPair h g ‖ωm z‖ + areaPoly k a (radialDerivAreaRatio f ‖z‖) ≤ boundaryDist f := by
  have hm := hωm.one_le
  have hroot := bohrRadius5_1_mem_Ioo hm ha
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hz1 : ‖z‖ < 1 := hz.trans_lt hroot.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hω_le : ‖ωm z‖ ≤ ‖z‖ ^ m := hωm.norm_le_norm_pow hz_ball
  have hzm_lt : ‖z‖ ^ m < 1 := pow_lt_one₀ hz0 hz1 (by omega)
  have hmaj1 : bohrMajorantPair h g ‖ωm z‖ ≤ ‖z‖ ^ m / (1 - ‖z‖ ^ m) ^ 2 :=
    (bohrMajorantPair_mono hh hg (norm_nonneg _) hω_le hzm_lt).trans
      (bohrMajorantPair_le_of_shu hf hh hg hg0 hfg (pow_nonneg hz0 m) hzm_lt)
  have hmaj2 :
      areaPoly k a (radialDerivAreaRatio f ‖z‖) ≤
        areaPoly k a
          ((‖z‖ ^ 2 + 26 * ‖z‖ ^ 4 + 66 * ‖z‖ ^ 6 + 26 * ‖z‖ ^ 8 + ‖z‖ ^ 10) /
            (1 - ‖z‖ ^ 2) ^ 6) :=
    areaPoly_le_of_abs_le ha (abs_radialDerivAreaRatio_le hf hz0 hz1)
  have heq_le : bohrEq5_1 m k a ‖z‖ ≤ 0 :=
    uniqueRootIoo_le_zero_of_le _ _ _ _ hz0 hz
  have hsum_le :
      bohrMajorantPair h g ‖ωm z‖ + areaPoly k a (radialDerivAreaRatio f ‖z‖) ≤ 1 / 4 := by
    have hadd := add_le_add hmaj1 hmaj2
    rw [bohrEq5_1_apply] at heq_le
    linarith
  exact hsum_le.trans (quarter_le_boundaryDist_of_shu hf)

/-- Sharpness of `theorem_5_1`: for any `r ∈ (bohrRadius5_1 m k a hm ha, 1)`, the inequality
fails for `Complex.koebeFun` (`g = 0`), `ωm z = z ^ m`, and `z = (r : ℂ)`. -/
theorem theorem_5_1_sharpness {m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i)
    {r : ℝ} (hr_gt : bohrRadius5_1 m k a hm ha < r) (hr_lt : r < 1) :
    Complex.IsStableHarmonicUnivalent Complex.koebeFun ∧
      Complex.IsSchwarzMapOfOrder m (fun w : ℂ ↦ w ^ m) ∧
      ‖(r : ℂ)‖ = r ∧
      boundaryDist Complex.koebeFun <
        bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) ‖(r : ℂ) ^ m‖ +
          areaPoly k a (radialDerivAreaRatio Complex.koebeFun ‖(r : ℂ)‖) := by
  have hr0 : 0 < r := (bohrRadius5_1_mem_Ioo hm ha).1.trans hr_gt
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hnorm_rm : ‖(r : ℂ) ^ m‖ = r ^ m := by
    rw [norm_pow, hnorm_r]
  have hrm_lt : r ^ m < 1 := pow_lt_one₀ hr0.le hr_lt (by omega)
  have hpos : 0 < bohrEq5_1 m k a r := uniqueRootIoo_pos_of_gt _ _ _ _ hr_gt hr_lt
  refine ⟨Complex.isStableHarmonicUnivalent_koebeFun, Complex.isSchwarzMapOfOrder_pow hm,
    hnorm_r, ?_⟩
  rw [boundaryDist_koebeFun, hnorm_r, hnorm_rm,
    bohrMajorantPair_koebeFun (pow_nonneg hr0.le m) hrm_lt,
    radialDerivAreaRatio_koebeFun hr0.le hr_lt]
  rw [bohrEq5_1_apply] at hpos
  linarith

/-- First specialization: setting `m = 1` (`ω₁ ∈ B₁`) and `P₁(t) = t` recovers the
linear-area improved Bohr inequality for all order-`1` Schwarz functions. -/
theorem remark_5_1_i {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {ω₁ : ℂ → ℂ} (hω₁ : Complex.IsSchwarzMapOfOrder 1 ω₁) {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius5_1 1 1 (fun _ ↦ 1) le_rfl (fun _ _ ↦ zero_le_one)) :
    bohrMajorantPair h g ‖ω₁ z‖ + radialDerivAreaRatio f ‖z‖ ≤ boundaryDist f := by
  have ha : ∀ i ∈ Finset.Icc 1 1, (0 : ℝ) ≤ (fun _ : ℕ ↦ (1 : ℝ)) i := fun _ _ ↦ zero_le_one
  have hmain := theorem_5_1 hf hh hg hg0 hfg hω₁ 1 le_rfl ha hz
  simpa [areaPoly_apply] using hmain

/-- Sharpness of `remark_5_1_i` at `Complex.koebeFun` and `ω₁ = id`. -/
theorem remark_5_1_i_sharpness {r : ℝ}
    (hr_gt : bohrRadius5_1 1 1 (fun _ ↦ 1) le_rfl (fun _ _ ↦ zero_le_one) < r) (hr_lt : r < 1) :
    boundaryDist Complex.koebeFun <
      bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) ‖(r : ℂ)‖ +
        radialDerivAreaRatio Complex.koebeFun ‖(r : ℂ)‖ := by
  have ha : ∀ i ∈ Finset.Icc 1 1, (0 : ℝ) ≤ (fun _ : ℕ ↦ (1 : ℝ)) i := fun _ _ ↦ zero_le_one
  have hsh := (theorem_5_1_sharpness le_rfl le_rfl ha hr_gt hr_lt).2.2.2
  simpa [areaPoly_apply, pow_one] using hsh

private lemma areaPoly_split_three {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} {a : ℕ → ℝ}
    (ha1 : a 1 = 16 / 9) (ha2 : a 2 = lam) (t : ℝ) :
    areaPoly k a t =
      (16 / 9 : ℝ) * t + lam * t ^ 2 + ∑ i ∈ Finset.Icc 3 k, a i * t ^ i := by
  rw [areaPoly_apply]
  have hsplit1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsplit2 : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp), ha1, ha2]
  ring

/-- Coefficient nonnegativity helper for the second area-polynomial specialization:
`a 1 = 16 / 9`, `a 2 = lam ≥ 0`, and `0 ≤ a i` for `3 ≤ i ≤ k` imply `0 ≤ a i` on
`Finset.Icc 1 k`. -/
theorem remark_5_1_ii_nonneg {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {a : ℕ → ℝ}
    (ha1 : a 1 = 16 / 9) (ha2 : a 2 = lam) (ha3 : ∀ i ∈ Finset.Icc 3 k, 0 ≤ a i) :
    ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i := by
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
  have htri : i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
  rcases htri with rfl | rfl | hi3
  · rw [ha1]; norm_num
  · rw [ha2]; exact hlam
  · exact ha3 i (Finset.mem_Icc.mpr ⟨hi3, hik⟩)

/-- Second specialization with arbitrary order-`1` Schwarz function `ω₁ ∈ B₁`: for `m = 1`,
`3 ≤ k`, `a 1 = 16 / 9`, `a 2 = lam ≥ 0`, and `0 ≤ a i` for `3 ≤ i ≤ k`. -/
theorem remark_5_1_ii_of_schwarz {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {ω₁ : ℂ → ℂ} (hω₁ : Complex.IsSchwarzMapOfOrder 1 ω₁)
    {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) {a : ℕ → ℝ}
    (ha1 : a 1 = 16 / 9) (ha2 : a 2 = lam) (ha3 : ∀ i ∈ Finset.Icc 3 k, 0 ≤ a i)
    {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius5_1 1 k a le_rfl (remark_5_1_ii_nonneg hlam ha1 ha2 ha3)) :
    bohrMajorantPair h g ‖ω₁ z‖ + (16 / 9 : ℝ) * radialDerivAreaRatio f ‖z‖ +
        lam * (radialDerivAreaRatio f ‖z‖) ^ 2 +
        ∑ i ∈ Finset.Icc 3 k, a i * (radialDerivAreaRatio f ‖z‖) ^ i ≤
      boundaryDist f := by
  have hmain := theorem_5_1 hf hh hg hg0 hfg hω₁ k (by omega)
    (remark_5_1_ii_nonneg hlam ha1 ha2 ha3) hz
  rw [areaPoly_split_three hk ha1 ha2] at hmain
  simpa only [add_assoc] using hmain

/-- Second specialization (`\eqref{Eq-5.1}`): for `m = 1`, `ω₁ = id`, `3 ≤ k`, `a 1 = 16 / 9`,
`a 2 = lam ≥ 0`, and `0 ≤ a i` for `3 ≤ i ≤ k`, separating out the
$(16/9)(S_r/\pi) + \lambda(S_r/\pi)^2$ terms. -/
theorem remark_5_1_ii {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1))
    {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam) {a : ℕ → ℝ}
    (ha1 : a 1 = 16 / 9) (ha2 : a 2 = lam) (ha3 : ∀ i ∈ Finset.Icc 3 k, 0 ≤ a i)
    {z : ℂ}
    (hz : ‖z‖ ≤ bohrRadius5_1 1 k a le_rfl (remark_5_1_ii_nonneg hlam ha1 ha2 ha3)) :
    bohrMajorantPair h g ‖z‖ + (16 / 9 : ℝ) * radialDerivAreaRatio f ‖z‖ +
        lam * (radialDerivAreaRatio f ‖z‖) ^ 2 +
        ∑ i ∈ Finset.Icc 3 k, a i * (radialDerivAreaRatio f ‖z‖) ^ i ≤
      boundaryDist f :=
  remark_5_1_ii_of_schwarz hf hh hg hg0 hfg Complex.isSchwarzMapOfOrder_id hk hlam ha1 ha2 ha3 hz

/-- Sharpness of `remark_5_1_ii` at `Complex.koebeFun`. -/
theorem remark_5_1_ii_sharpness {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha1 : a 1 = 16 / 9) (ha2 : a 2 = lam)
    (ha3 : ∀ i ∈ Finset.Icc 3 k, 0 ≤ a i)
    {r : ℝ}
    (hr_gt : bohrRadius5_1 1 k a le_rfl (remark_5_1_ii_nonneg hlam ha1 ha2 ha3) < r)
    (hr_lt : r < 1) :
    boundaryDist Complex.koebeFun <
      bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) ‖(r : ℂ)‖ +
        (16 / 9 : ℝ) * radialDerivAreaRatio Complex.koebeFun ‖(r : ℂ)‖ +
        lam * (radialDerivAreaRatio Complex.koebeFun ‖(r : ℂ)‖) ^ 2 +
        ∑ i ∈ Finset.Icc 3 k, a i * (radialDerivAreaRatio Complex.koebeFun ‖(r : ℂ)‖) ^ i := by
  have hsh := (theorem_5_1_sharpness le_rfl (by omega)
    (remark_5_1_ii_nonneg hlam ha1 ha2 ha3) hr_gt hr_lt).2.2.2
  rw [areaPoly_split_three hk ha1 ha2] at hsh
  simpa only [pow_one, add_assoc] using hsh

end MainTheorem

end Papers.arxiv_2511_11064
