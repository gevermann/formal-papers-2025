module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, "Proof of admissible weights",
   arXiv:2506.18908 (v1), https://arxiv.org/abs/2506.18908. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18908.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2506_18908.DyadicAndRowCol
import Papers.arxiv_2506_18908.LpAndAdmissibility
import Papers.arxiv_2506_18908.PolynomialGrowth
import Papers.arxiv_2506_18908.WeightFunctions

/-!
# Admissibility of Polynomial Weights on Spaces of Polynomial Growth

Formalization of the ball-term, tail-term, $\tau = t^\alpha$ balance, and main
$(p, r)$-admissibility theorems (`BallTailAndBalance` and `MainTheorems`) from Section 4 of Hao Yu's
*"Proof of admissible weights"* (`arXiv:2506.18908v1`).

## Main declarations

- **Ball term, tail term, and $\tau = t^\alpha$ balance (`BallTailAndBalance`)**:
  `admissibleBallTerm_constKernelWeight_le`, `polynomialTailConst_pos`,
  `admissibleTailTerm_polynomialWeight_le`, `exists_admissibleTailTerm_polynomialWeight_le`,
  `rpow_balance_identities`, `inf_admissible_bound_polynomialWeight_exact_theta`,
  `inf_admissible_bound_polynomialWeight_of_growthBound`.
- **Main admissibility theorems (`MainTheorems`)**:
  `exists_isAdmissibleWeightWitness_polynomialWeight_exact_theta`,
  `exists_isAdmissibleWeightWitness_polynomialWeight_of_growthBound`,
  `exists_isAdmissibleWeightWitness_polynomialWeight`,
  `isAdmissibleWeight_polynomialWeight`, `isAdmissibleWeight_polynomialWeight_group`,
  `isAdmissibleWeight_polynomialWeight_groupNorm`,
  `isAdmissibleWeight_polynomialWeight_withWordDist`,
  `isAdmissibleWeight_polynomialWeight_of_hasPolynomialGrowth`,
  `isAdmissibleWeight_polynomialWeight_of_fg_isNilpotent`,
  `isAdmissibleWeight_polynomialWeight_of_finite`.

## Source correspondence

- Section 4, `\label{w3}`, `\label{w end}`, `\label{e3.22}`, `\label{e3.23}`, `\label{w2}`
  (`main.tex` lines 187–228):
  `admissibleBallTerm_constKernelWeight_le`, `polynomialTailConst_pos`,
  `admissibleTailTerm_polynomialWeight_le`, `exists_admissibleTailTerm_polynomialWeight_le`,
  `rpow_balance_identities`, `inf_admissible_bound_polynomialWeight_exact_theta`,
  `inf_admissible_bound_polynomialWeight_of_growthBound`.
- Section 4, Theorem `\label{poly}` (`main.tex` lines 133–137 and proof lines 138–229):
  `exists_isAdmissibleWeightWitness_polynomialWeight_exact_theta`,
  `exists_isAdmissibleWeightWitness_polynomialWeight_of_growthBound`,
  `exists_isAdmissibleWeightWitness_polynomialWeight`,
  `isAdmissibleWeight_polynomialWeight`, `isAdmissibleWeight_polynomialWeight_group`,
  `isAdmissibleWeight_polynomialWeight_groupNorm`,
  `isAdmissibleWeight_polynomialWeight_withWordDist`,
  `isAdmissibleWeight_polynomialWeight_of_hasPolynomialGrowth`,
  `isAdmissibleWeight_polynomialWeight_of_fg_isNilpotent`,
  `isAdmissibleWeight_polynomialWeight_of_finite`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_18908

/-! ### Ball Term $a_{r'}(\tau)$, Tail Term $b_{p'}(\tau)$, and $\tau = t^\alpha$ Balance -/

section BallTailAndBalance

private lemma constKernelWeight_symm (X : Type*) (x y : X) :
    constKernelWeight X x y = constKernelWeight X y x := by
  rw [constKernelWeight_apply, constKernelWeight_apply]

/-- Quantitative upper bound on the ball term $a_{r'}(\tau)$ for `constKernelWeight X`. -/
theorem admissibleBallTerm_constKernelWeight_le {X : Type*} [PseudoMetricSpace X]
    {C d : ℝ} {r : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hr : 1 ≤ r)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ ≤
      ENNReal.ofReal (2 * C ^ ((ENNReal.conjExponent r)⁻¹).toReal *
        τ ^ (d * ((ENNReal.conjExponent r)⁻¹).toReal)) := by
  have hC : 0 < C := hpoly.C_pos
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  let e : ℝ := ((ENNReal.conjExponent r)⁻¹).toReal
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  rw [admissibleBallTerm_of_symm (ENNReal.conjExponent r) (constKernelWeight_symm X) τ]
  have hsup :
      ⨆ x : X, ellpNorm (ENNReal.conjExponent r)
        ((Metric.ball x τ).indicator fun z ↦ constKernelWeight X x z) ≤
        ENNReal.ofReal (C ^ e * τ ^ (d * e)) := by
    refine iSup_le fun x ↦ ?_
    have hfin := hpoly.finite_ball x hτ
    have hnc := hpoly.ncard_ball_le x hτ
    have hind : ((Metric.ball x τ).indicator fun z ↦ constKernelWeight X x z) =
        (Metric.ball x τ).indicator fun _ ↦ (1 : ℝ) := by
      ext z; simp [constKernelWeight_apply]
    rw [hind]
    have h1 := ellpNorm_indicator_const_one_le (one_le_conjExponent' hr) hfin
    have h2 : ((Metric.ball x τ).ncard : ℝ≥0∞) ^ e ≤ (ENNReal.ofReal (C * τ ^ d)) ^ e := by
      refine ENNReal.rpow_le_rpow ?_ he
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hnc
    have h3 : (ENNReal.ofReal (C * τ ^ d)) ^ e = ENNReal.ofReal (C ^ e * τ ^ (d * e)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hτ_pos.le d)) he,
        Real.mul_rpow hC.le (Real.rpow_nonneg hτ_pos.le d), ← Real.rpow_mul hτ_pos.le]
    exact h1.trans (h2.trans_eq h3)
  have hmul := mul_le_mul_right hsup 2
  refine hmul.trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  dsimp [e]
  ring_nf

/-- Positivity of `polynomialTailConst` when $C > 0$, $1 \le p$, and $(p')^{-1} d < s$. -/
theorem polynomialTailConst_pos {C d s : ℝ} {p : ℝ≥0∞} (hC : 0 < C)
    (hp : 1 ≤ p) (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    0 < polynomialTailConst C d s p := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [polynomialTailConst_one]; norm_num
  · rw [polynomialTailConst_of_one_lt C d s hp_lt]
    have hp'_pos : 0 < (ENNReal.conjExponent p).toReal := conjExponent_toReal_pos hp_lt
    have hdps : d < (ENNReal.conjExponent p).toReal * s := by
      rw [ENNReal.toReal_inv] at hs
      exact (inv_mul_lt_iff₀ hp'_pos).mp hs
    have hden : 0 < 1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hdps))
    have hinner : 0 < C * (2 : ℝ) ^ d /
        (1 - (2 : ℝ) ^ (d - (ENNReal.conjExponent p).toReal * s)) := by positivity
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hinner _)

/-- Quantitative upper bound on the tail term $b_{p'}(\tau)$ for `polynomialWeight s` and
`constKernelWeight X`. -/
theorem admissibleTailTerm_polynomialWeight_le {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) {τ : ℝ} (hτ : 1 ≤ τ) :
    admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
      (constKernelWeight X) τ ≤
      ENNReal.ofReal (polynomialTailConst C d s p *
        τ ^ (-(s - d * ((ENNReal.conjExponent p)⁻¹).toReal))) := by
  have hC : 0 < C := hpoly.C_pos
  have hs0 : 0 < s := pos_of_inv_conjExponent_mul_lt hpoly.d_pos hs
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  rw [admissibleTailTerm_of_symm (ENNReal.conjExponent p)
    (isKernelWeight_polynomialWeight hs0.le).symm (constKernelWeight_symm X) τ]
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [polynomialTailConst_one, conjExponent_one_eq_top, ENNReal.inv_top, ENNReal.toReal_zero,
      mul_zero, sub_zero]
    have hsup :
        ⨆ x : X, ellpNorm ∞
          ((Metric.ball x τ)ᶜ.indicator fun z ↦ constKernelWeight X x z *
            (polynomialWeight s x z)⁻¹) ≤
          ENNReal.ofReal (τ ^ (-s)) := by
      refine iSup_le fun x ↦ ?_
      rw [ellpNorm_infty]
      refine iSup_le fun z ↦ ?_
      by_cases hz : z ∈ Metric.ball x τ
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz)]
      · have hz' : z ∈ (Metric.ball x τ)ᶜ := hz
        rw [Set.indicator_of_mem hz', constKernelWeight_apply, one_mul]
        have hkw := isKernelWeight_polynomialWeight (X := X) hs0.le
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hkw.inv_pos x z)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdist : τ ≤ dist x z := by
          rw [dist_comm]; exact not_lt.mp (by simpa [Metric.mem_ball] using hz)
        rw [polynomialWeight_apply, ← Real.rpow_neg (by linarith [dist_nonneg (x := x) (y := z)])]
        exact Real.rpow_le_rpow_of_nonpos hτ_pos (by linarith) (by linarith)
    exact (mul_le_mul_right hsup 2).trans_eq (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)])
  · rw [polynomialTailConst_of_one_lt C d s hp_lt]
    let p' : ℝ≥0∞ := ENNReal.conjExponent p
    have hp'_pos : 0 < p'.toReal := conjExponent_toReal_pos hp_lt
    have hdps : d < p'.toReal * s := by
      have hs' := hs; rw [ENNReal.toReal_inv] at hs'
      exact (inv_mul_lt_iff₀ hp'_pos).mp hs'
    let M : ℝ := C * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (d - p'.toReal * s))
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (d - p'.toReal * s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hdps))
    have hM_pos : 0 < M := by positivity
    have hsup :
        ⨆ x : X, ellpNorm p'
          ((Metric.ball x τ)ᶜ.indicator fun z ↦ constKernelWeight X x z *
            (polynomialWeight s x z)⁻¹) ≤
          ENNReal.ofReal (M ^ ((p'⁻¹).toReal) * τ ^ (-(s - d * ((p'⁻¹).toReal)))) := by
      refine iSup_le fun x ↦ ?_
      rw [ellpNorm_of_ne_zero_of_ne_top (conjExponent_ne_zero hp)
        (conjExponent_ne_top_of_one_lt hp_lt)]
      let g : X → ℝ := (Metric.ball x τ)ᶜ.indicator (fun z ↦ polynomialWeight s x z ^ (-p'.toReal))
      have henorm :
          (fun z : X ↦
            ‖(Metric.ball x τ)ᶜ.indicator
              (fun w ↦ constKernelWeight X x w * (polynomialWeight s x w)⁻¹) z‖ₑ ^ p'.toReal) =
            fun z : X ↦ ENNReal.ofReal (g z) := by
        ext z
        dsimp only [g]
        by_cases hz : z ∈ (Metric.ball x τ)ᶜ
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, constKernelWeight_apply, one_mul]
          have hkw := isKernelWeight_polynomialWeight (X := X) hs0.le
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (hkw.inv_pos x z),
            ENNReal.ofReal_rpow_of_nonneg (hkw.inv_pos x z).le hp'_pos.le,
            Real.inv_rpow (hkw.nonneg x z), ← Real.rpow_neg (hkw.nonneg x z)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz,
            eNorm_zero, ENNReal.zero_rpow_of_pos hp'_pos, ENNReal.ofReal_zero]
      have hg_nonneg : ∀ z : X, 0 ≤ g z := fun z ↦
        Set.indicator_nonneg (fun w _ ↦ polynomialWeight_rpow_nonneg s (-p'.toReal) x w) z
      have hg_sum := summable_polynomialWeight_rpow_compl_ball hpoly hp'_pos hdps x hτ
      have hg_le := tsum_polynomialWeight_rpow_compl_ball_le hpoly hp'_pos hdps x hτ
      rw [henorm, ← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum,
        ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hg_nonneg) (one_div_pos.mpr hp'_pos).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrpow_le : (∑' z : X, g z) ^ (1 / p'.toReal) ≤
          (M * τ ^ (-(p'.toReal * s - d))) ^ (1 / p'.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg hg_nonneg) hg_le (one_div_pos.mpr hp'_pos).le
      refine hrpow_le.trans_eq ?_
      rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hτ_pos.le _),
        ← Real.rpow_mul hτ_pos.le, one_div, ← ENNReal.toReal_inv]
      congr 2
      rw [ENNReal.toReal_inv]
      field_simp [hp'_pos.ne']
    refine (mul_le_mul_right hsup 2).trans_eq ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; dsimp [M, p']; ring

/-- Existential form of the tail bound for $b_{p'}(\tau)$, making $\tau$-independence of the
constant explicit. -/
theorem exists_admissibleTailTerm_polynomialWeight_le {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ τ : ℝ, 1 ≤ τ →
      admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
        (constKernelWeight X) τ ≤
        ENNReal.ofReal (C_tail * τ ^ (-(s - d * ((ENNReal.conjExponent p)⁻¹).toReal))) :=
  ⟨polynomialTailConst C d s p, polynomialTailConst_pos hpoly.C_pos hp hs,
    fun _ hτ ↦ admissibleTailTerm_polynomialWeight_le hpoly hp hs hτ⟩

/-- Exact exponent balance identities for $\tau = t^\alpha$ with
$\alpha = (d / r' + \beta)^{-1}$ and $\theta = d / (d + \beta r')$. -/
theorem rpow_balance_identities {d β r' : ℝ} (hd : 0 < d) (hβ : 0 < β) (hr' : 1 ≤ r') :
    0 < 1 / (d / r' + β) ∧ 0 < d / (d + β * r') ∧ d / (d + β * r') < 1 ∧
      ∀ t : ℝ, 1 ≤ t → 1 ≤ t ^ (1 / (d / r' + β)) ∧
        (t ^ (1 / (d / r' + β))) ^ (d / r') = t ^ (d / (d + β * r')) ∧
        (t ^ (1 / (d / r' + β))) ^ (-β) * t = t ^ (d / (d + β * r')) := by
  have hr'_pos : 0 < r' := zero_lt_one.trans_le hr'
  have hden1 : 0 < d / r' + β := add_pos (div_pos hd hr'_pos) hβ
  have hden2 : 0 < d + β * r' := add_pos hd (mul_pos hβ hr'_pos)
  have hα : 0 < 1 / (d / r' + β) := one_div_pos.mpr hden1
  have hθ0 : 0 < d / (d + β * r') := div_pos hd hden2
  have hθ1 : d / (d + β * r') < 1 :=
    (div_lt_one hden2).mpr (lt_add_of_pos_right d (mul_pos hβ hr'_pos))
  refine ⟨hα, hθ0, hθ1, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hτ : 1 ≤ t ^ (1 / (d / r' + β)) := Real.one_le_rpow ht hα.le
  have hball : (t ^ (1 / (d / r' + β))) ^ (d / r') = t ^ (d / (d + β * r')) := by
    rw [← Real.rpow_mul ht0]; congr 1; field_simp
  have htail : (t ^ (1 / (d / r' + β))) ^ (-β) * t = t ^ (d / (d + β * r')) := by
    rw [← Real.rpow_mul ht0]
    nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht_pos]; congr 1; field_simp; ring
  exact ⟨hτ, hball, htail⟩

/-- Exact-exponent `\label{w2}` infimum bound for $1 < r \le \infty$. -/
theorem inf_admissible_bound_polynomialWeight_exact_theta {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p r : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hr : 1 < r) (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    let θ := d / (d + (s - d * ((ENNReal.conjExponent p)⁻¹).toReal) *
      (ENNReal.conjExponent r).toReal)
    0 < θ ∧ θ < 1 ∧
      ∀ t : ℝ, 1 ≤ t →
        (⨅ (τ : ℝ) (_ : 0 < τ),
          admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ +
            admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
              (constKernelWeight X) τ * ENNReal.ofReal t) ≤
          ENNReal.ofReal ((2 * C ^ ((ENNReal.conjExponent r)⁻¹).toReal +
            polynomialTailConst C d s p) * t ^ θ) := by
  have hd : 0 < d := hpoly.d_pos
  have hC : 0 < C := hpoly.C_pos
  let β : ℝ := s - d * ((ENNReal.conjExponent p)⁻¹).toReal
  have hβ : 0 < β := by dsimp [β]; linarith
  let r' : ℝ := (ENNReal.conjExponent r).toReal
  obtain ⟨_, hθ0, hθ1, hbal⟩ := rpow_balance_identities hd hβ (one_le_conjExponent_toReal hr)
  refine ⟨hθ0, hθ1, fun t ht ↦ ?_⟩
  obtain ⟨hτ1, hball_exp, htail_exp⟩ := hbal t ht
  let τ₀ : ℝ := t ^ (1 / (d / r' + β))
  have hτ0_pos : 0 < τ₀ := zero_lt_one.trans_le hτ1
  have hinf := iInf₂_le (f := fun τ _ ↦
    admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ +
      admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
        (constKernelWeight X) τ * ENNReal.ofReal t) τ₀ hτ0_pos
  have hB : admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ₀ ≤
      ENNReal.ofReal (2 * C ^ ((ENNReal.conjExponent r)⁻¹).toReal *
        t ^ (d / (d + β * r'))) := by
    have hle := admissibleBallTerm_constKernelWeight_le hpoly hr.le hτ1
    have hexp : d * ((ENNReal.conjExponent r)⁻¹).toReal = d / r' := by
      rw [ENNReal.toReal_inv, div_eq_mul_inv]
    rw [hexp] at hle
    exact hle.trans_eq (congrArg ENNReal.ofReal (by rw [hball_exp]))
  have hT :
      admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
        (constKernelWeight X) τ₀ * ENNReal.ofReal t ≤
        ENNReal.ofReal (polynomialTailConst C d s p * t ^ (d / (d + β * r'))) := by
    have hle := admissibleTailTerm_polynomialWeight_le hpoly hp hs hτ1
    calc admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
          (constKernelWeight X) τ₀ * ENNReal.ofReal t
        ≤ ENNReal.ofReal (polynomialTailConst C d s p * τ₀ ^ (-β)) * ENNReal.ofReal t := by gcongr
      _ = ENNReal.ofReal (polynomialTailConst C d s p * t ^ (d / (d + β * r'))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (polynomialTailConst_pos hC hp hs).le
            (Real.rpow_nonneg hτ0_pos.le _))]
          congr 1; dsimp [τ₀]; rw [mul_assoc, htail_exp]
  have hB_nn : 0 ≤ 2 * C ^ ((ENNReal.conjExponent r)⁻¹).toReal * t ^ (d / (d + β * r')) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hC.le _))
      (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hT_nn : 0 ≤ polynomialTailConst C d s p * t ^ (d / (d + β * r')) :=
    mul_nonneg (polynomialTailConst_pos hC hp hs).le (Real.rpow_nonneg (zero_le_one.trans ht) _)
  refine hinf.trans ((add_le_add hB hT).trans_eq ?_)
  rw [← ENNReal.ofReal_add hB_nn hT_nn, ← add_mul]

/-- Full `\label{w2}` infimum bound for all $1 \le p, r \le \infty$ when $(p')^{-1} d < s$. -/
theorem inf_admissible_bound_polynomialWeight_of_growthBound {X : Type*} [PseudoMetricSpace X]
    {C d s : ℝ} {p r : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ t : ℝ, 1 ≤ t →
        (⨅ (τ : ℝ) (_ : 0 < τ),
          admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ +
            admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
              (constKernelWeight X) τ * ENNReal.ofReal t) ≤
          ENNReal.ofReal ((2 * C ^ ((ENNReal.conjExponent r)⁻¹).toReal +
            polynomialTailConst C d s p) * t ^ θ) := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · refine ⟨1 / 2, by norm_num, by norm_num, fun t ht ↦ ?_⟩
    have hC : 0 < C := hpoly.C_pos
    let β : ℝ := s - d * ((ENNReal.conjExponent p)⁻¹).toReal
    have hβ : 0 < β := by dsimp [β]; linarith
    let τ₀ : ℝ := t ^ (1 / β)
    have hτ1 : 1 ≤ τ₀ := Real.one_le_rpow ht (one_div_pos.mpr hβ).le
    have hτ0_pos : 0 < τ₀ := zero_lt_one.trans_le hτ1
    have hinf := iInf₂_le (f := fun τ _ ↦
      admissibleBallTerm (ENNReal.conjExponent 1) (constKernelWeight X) τ +
        admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
          (constKernelWeight X) τ * ENNReal.ofReal t) τ₀ hτ0_pos
    have hB : admissibleBallTerm (ENNReal.conjExponent 1) (constKernelWeight X) τ₀ ≤
        ENNReal.ofReal 2 := by
      simpa [conjExponent_one_eq_top] using
        admissibleBallTerm_constKernelWeight_le hpoly le_rfl hτ1
    have hT :
        admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
          (constKernelWeight X) τ₀ * ENNReal.ofReal t ≤
          ENNReal.ofReal (polynomialTailConst C d s p) := by
      have hle := admissibleTailTerm_polynomialWeight_le hpoly hp hs hτ1
      calc admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
            (constKernelWeight X) τ₀ * ENNReal.ofReal t
          ≤ ENNReal.ofReal (polynomialTailConst C d s p * τ₀ ^ (-β)) * ENNReal.ofReal t := by
            gcongr
        _ = ENNReal.ofReal (polynomialTailConst C d s p) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (polynomialTailConst_pos hC hp hs).le
              (Real.rpow_nonneg hτ0_pos.le _))]
            have ht_pos : 0 < t := zero_lt_one.trans_le ht
            have hpow : (t ^ (1 / β)) ^ (-β) * t = 1 := by
              rw [← Real.rpow_mul (zero_le_one.trans ht),
                show (1 / β) * -β = (-1 : ℝ) by field_simp [hβ.ne'],
                Real.rpow_neg_one, inv_mul_cancel₀ ht_pos.ne']
            congr 1; dsimp [τ₀]; rw [mul_assoc, hpow, mul_one]
    have hsum :
        ENNReal.ofReal 2 + ENNReal.ofReal (polynomialTailConst C d s p) ≤
          ENNReal.ofReal ((2 * C ^ ((ENNReal.conjExponent 1)⁻¹).toReal +
            polynomialTailConst C d s p) * t ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_add (by norm_num) (polynomialTailConst_pos hC hp hs).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [conjExponent_one_eq_top, ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
      have ht_half : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
      have hconst_nn : 0 ≤ 2 + polynomialTailConst C d s p := by
        linarith [polynomialTailConst_pos hC hp hs]
      simpa using mul_le_mul_of_nonneg_left ht_half hconst_nn
    exact hinf.trans ((add_le_add hB hT).trans hsum)
  · obtain ⟨hθ0, hθ1, hbd⟩ := inf_admissible_bound_polynomialWeight_exact_theta hpoly hp hr_lt hs
    exact ⟨_, hθ0, hθ1, hbd⟩

end BallTailAndBalance

/-! ### Main $(p, r)$-Admissibility Theorems -/

section MainTheorems

private lemma mk_polynomialWeight_witness {X : Type*} [PseudoMetricSpace X]
    {C d s θ : ℝ} {p r : ℝ≥0∞} (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hinf : ∀ t : ℝ, 1 ≤ t →
      (⨅ (τ : ℝ) (_ : 0 < τ), admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ +
        admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
          (constKernelWeight X) τ * ENNReal.ofReal t) ≤
        ENNReal.ofReal ((2 * C ^ ((ENNReal.conjExponent r)⁻¹).toReal +
          polynomialTailConst C d s p) * t ^ θ)) :
    ∃ D : ℝ,
      IsAdmissibleWeightWitness p r (polynomialWeight (X := X) s) (constKernelWeight X) D θ := by
  have hs0 : 0 < s := pos_of_inv_conjExponent_mul_lt hpoly.d_pos hs
  let D₁ : ℝ := max 1 ((2 : ℝ) ^ (s - 1))
  let D₂ : ℝ := polynomialRowColBound C d s p
  let D₃ : ℝ := 2 * C ^ ((ENNReal.conjExponent r)⁻¹).toReal + polynomialTailConst C d s p
  let D : ℝ := max D₁ (max D₂ D₃)
  have hD₁ : D₁ ≤ D := le_max_left _ _
  have hD₂ : D₂ ≤ D := (le_max_left D₂ D₃).trans (le_max_right D₁ _)
  have hD₃ : D₃ ≤ D := (le_max_right D₂ D₃).trans (le_max_right D₁ _)
  have hD_pos : 0 < D := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left _ _)) hD₁
  refine ⟨D, instIsKernelWeightConst X, hD_pos, hθ0, hθ1, ?_, ?_, ?_⟩
  · intro x y z
    have hrhs_nn : 0 ≤ polynomialWeight s x z * constKernelWeight X z y +
        constKernelWeight X x z * polynomialWeight s z y := by
      have hw := isKernelWeight_polynomialWeight (X := X) hs0.le
      rw [constKernelWeight_apply, constKernelWeight_apply, mul_one, one_mul]
      exact add_nonneg (hw.nonneg x z) (hw.nonneg z y)
    exact (polynomialWeight_quasiSubmul hs0.le x y z).trans
      (mul_le_mul_of_nonneg_right hD₁ hrhs_nn)
  · exact (row_col_ellpNorm_polynomialWeight_le hpoly hp hs).trans (ENNReal.ofReal_le_ofReal hD₂)
  · intro t ht
    exact (hinf t ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hD₃ (Real.rpow_nonneg (zero_le_one.trans ht) _)))

/-- Explicit witness construction for `polynomialWeight s` under a polynomial growth bound and
$1 < r$, using the exact paper exponent
$\theta = d / (d + (s - d / p') r')$. -/
theorem exists_isAdmissibleWeightWitness_polynomialWeight_exact_theta
    {X : Type*} [PseudoMetricSpace X] {C d s : ℝ} {p r : ℝ≥0∞}
    (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p) (hr : 1 < r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    ∃ D : ℝ, IsAdmissibleWeightWitness p r (polynomialWeight (X := X) s) (constKernelWeight X) D
      (d / (d + (s - d * ((ENNReal.conjExponent p)⁻¹).toReal) *
        (ENNReal.conjExponent r).toReal)) := by
  obtain ⟨hθ0, hθ1, hinf⟩ := inf_admissible_bound_polynomialWeight_exact_theta hpoly hp hr hs
  exact mk_polynomialWeight_witness hpoly hp hs hθ0 hθ1 hinf

/-- Witness construction for `polynomialWeight s` under a polynomial growth bound for all
$1 \le p, r \le \infty$ whenever $(p')^{-1} d < s$. -/
theorem exists_isAdmissibleWeightWitness_polynomialWeight_of_growthBound
    {X : Type*} [PseudoMetricSpace X] {C d s : ℝ} {p r : ℝ≥0∞}
    (hpoly : IsPolynomialGrowthBound X C d) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * d < s) :
    ∃ D θ : ℝ,
      IsAdmissibleWeightWitness p r (polynomialWeight (X := X) s) (constKernelWeight X) D θ := by
  obtain ⟨θ, hθ0, hθ1, hinf⟩ := inf_admissible_bound_polynomialWeight_of_growthBound hpoly hp hr hs
  obtain ⟨D, hw⟩ := mk_polynomialWeight_witness hpoly hp hs hθ0 hθ1 hinf
  exact ⟨D, θ, hw⟩

/-- Explicit admissibility witness for `polynomialWeight s` on any space of polynomial growth
whenever $(p')^{-1} d(X) < s$. -/
theorem exists_isAdmissibleWeightWitness_polynomialWeight
    {X : Type*} [PseudoMetricSpace X] {s : ℝ} {p r : ℝ≥0∞}
    (hX : HasPolynomialGrowth X) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * polynomialGrowthRate X < s) :
    ∃ D θ : ℝ,
      IsAdmissibleWeightWitness p r (polynomialWeight (X := X) s) (constKernelWeight X) D θ := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · obtain ⟨C, d, hCd⟩ := hasPolynomialGrowth_iff.mp hX
    have hs_pos : 0 < s := by simpa [conjExponent_one_eq_top] using hs
    have hs' : ((ENNReal.conjExponent (1 : ℝ≥0∞))⁻¹).toReal * d < s := by
      simpa [conjExponent_one_eq_top] using hs_pos
    exact exists_isAdmissibleWeightWitness_polynomialWeight_of_growthBound hCd le_rfl hr hs'
  · have hinv_pos : 0 < ((ENNReal.conjExponent p)⁻¹).toReal := inv_conjExponent_toReal_pos hp_lt
    have hlt : polynomialGrowthRate X < s / ((ENNReal.conjExponent p)⁻¹).toReal :=
      (lt_div_iff₀' hinv_pos).mpr hs
    obtain ⟨C, d, hCd, hd⟩ := hX.exists_isPolynomialGrowthBound_lt hlt
    have hs' : ((ENNReal.conjExponent p)⁻¹).toReal * d < s := (lt_div_iff₀' hinv_pos).mp hd
    exact exists_isAdmissibleWeightWitness_polynomialWeight_of_growthBound hCd hp hr hs'

/-- Main admissibility theorem `\label{poly}`: on any pseudometric space $X$ of polynomial growth,
`polynomialWeight s` is $(p, r)$-admissible whenever $(p')^{-1} d(X) < s$. -/
theorem isAdmissibleWeight_polynomialWeight
    {X : Type*} [PseudoMetricSpace X] {s : ℝ} {p r : ℝ≥0∞}
    (hX : HasPolynomialGrowth X) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * polynomialGrowthRate X < s) :
    IsAdmissibleWeight p r (polynomialWeight (X := X) s) := by
  have hs0 : 0 ≤ s :=
    (mul_nonneg ENNReal.toReal_nonneg (polynomialGrowthRate_nonneg X)).trans hs.le
  obtain ⟨D, θ, hwit⟩ := exists_isAdmissibleWeightWitness_polynomialWeight hX hp hr hs
  exact isAdmissibleWeight_iff.mpr
    ⟨hp, hr, isKernelWeight_polynomialWeight hs0, constKernelWeight X, D, θ, hwit⟩

/-- Group specialization of `\label{poly}`: on a group with a left-invariant metric of polynomial
growth, `polynomialWeight s` is a left-invariant $(p, r)$-admissible kernel weight whenever
$(p')^{-1} d(G) < s$. -/
theorem isAdmissibleWeight_polynomialWeight_group
    {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] {s : ℝ} {p r : ℝ≥0∞}
    (hG : HasPolynomialGrowth G) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal * polynomialGrowthRate G < s) :
    IsKernelWeight (polynomialWeight (X := G) s) ∧
      IsLeftInvariant (polynomialWeight (X := G) s) ∧
      IsAdmissibleWeight p r (polynomialWeight (X := G) s) := by
  have hs0 : 0 ≤ s :=
    (mul_nonneg ENNReal.toReal_nonneg (polynomialGrowthRate_nonneg G)).trans hs.le
  exact ⟨isKernelWeight_polynomialWeight hs0, isLeftInvariant_polynomialWeight s,
    isAdmissibleWeight_polynomialWeight hG hp hr hs⟩

/-- Specialization of `\label{poly}` to a group `G` equipped with the left-invariant metric
`l.toNormedGroup` induced by any `l : GroupNorm G`. -/
theorem isAdmissibleWeight_polynomialWeight_groupNorm
    {G : Type*} [Group G] (l : GroupNorm G) {s : ℝ} {p r : ℝ≥0∞}
    (hl : @HasPolynomialGrowth G l.toNormedGroup.toPseudoMetricSpace) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal *
      @polynomialGrowthRate G l.toNormedGroup.toPseudoMetricSpace < s) :
    @IsKernelWeight G (@polynomialWeight G l.toNormedGroup.toPseudoMetricSpace s) ∧
      IsLeftInvariant (@polynomialWeight G l.toNormedGroup.toPseudoMetricSpace s) ∧
      @IsAdmissibleWeight G l.toNormedGroup.toPseudoMetricSpace p r
        (@polynomialWeight G l.toNormedGroup.toPseudoMetricSpace s) := by
  let _ : NormedGroup G := l.toNormedGroup
  let _ : IsIsometricSMul G G := isIsometricSMul_of_groupNorm l
  exact isAdmissibleWeight_polynomialWeight_group hl hp hr hs

/-- Specialization of `\label{poly}` to `Group.WithWordDist A` for any generating set
`A : Set G`. -/
theorem isAdmissibleWeight_polynomialWeight_withWordDist
    {G : Type*} [Group G] (A : Set G) [Fact (Subgroup.closure A = ⊤)]
    {s : ℝ} {p r : ℝ≥0∞}
    (hA : HasPolynomialGrowth (Group.WithWordDist A)) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal *
      polynomialGrowthRate (Group.WithWordDist A) < s) :
    IsKernelWeight (polynomialWeight (X := Group.WithWordDist A) s) ∧
      IsLeftInvariant (fun x y : G ↦
        polynomialWeight (X := Group.WithWordDist A) s (.ofGroup x) (.ofGroup y)) ∧
      IsAdmissibleWeight p r (polynomialWeight (X := Group.WithWordDist A) s) := by
  have hs0 : 0 ≤ s :=
    (mul_nonneg ENNReal.toReal_nonneg
      (polynomialGrowthRate_nonneg (Group.WithWordDist A))).trans hs.le
  refine ⟨isKernelWeight_polynomialWeight hs0, ?_,
    isAdmissibleWeight_polynomialWeight hA hp hr hs⟩
  rw [isLeftInvariant_iff]
  intro g x y
  simp [polynomialWeight_apply, Group.dist_withWordDist]

/-- Specialization of `\label{poly}` to `Group.WithWordDist (S : Set G)` for any finitely
generated group of polynomial growth `Group.HasPolynomialGrowth G`. -/
theorem isAdmissibleWeight_polynomialWeight_of_hasPolynomialGrowth
    {G : Type*} [Group G] [Group.HasPolynomialGrowth G] (S : Finset G)
    [Fact (Subgroup.closure (S : Set G) = ⊤)] {s : ℝ} {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal *
      polynomialGrowthRate (Group.WithWordDist (S : Set G)) < s) :
    IsKernelWeight (polynomialWeight (X := Group.WithWordDist (S : Set G)) s) ∧
      IsLeftInvariant (fun x y : G ↦
        polynomialWeight (X := Group.WithWordDist (S : Set G)) s (.ofGroup x) (.ofGroup y)) ∧
      IsAdmissibleWeight p r (polynomialWeight (X := Group.WithWordDist (S : Set G)) s) :=
  isAdmissibleWeight_polynomialWeight_withWordDist (S : Set G)
    (hasPolynomialGrowth_withWordDist_of_hasPolynomialGrowth S) hp hr hs

/-- Wolf–Sun specialization of `\label{poly}`: on any finitely generated nilpotent group `G`
equipped with `Group.WithWordDist (S : Set G)`, `polynomialWeight s` is a left-invariant
$(p, r)$-admissible kernel weight whenever $(p')^{-1} d(G) < s$. -/
theorem isAdmissibleWeight_polynomialWeight_of_fg_isNilpotent
    {G : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G] (S : Finset G)
    [Fact (Subgroup.closure (S : Set G) = ⊤)] {s : ℝ} {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hs : ((ENNReal.conjExponent p)⁻¹).toReal *
      polynomialGrowthRate (Group.WithWordDist (S : Set G)) < s) :
    IsKernelWeight (polynomialWeight (X := Group.WithWordDist (S : Set G)) s) ∧
      IsLeftInvariant (fun x y : G ↦
        polynomialWeight (X := Group.WithWordDist (S : Set G)) s (.ofGroup x) (.ofGroup y)) ∧
      IsAdmissibleWeight p r (polynomialWeight (X := Group.WithWordDist (S : Set G)) s) := by
  have : Group.HasPolynomialGrowth G := Group.HasPolynomialGrowth.of_fg_isNilpotent
  exact isAdmissibleWeight_polynomialWeight_of_hasPolynomialGrowth S hp hr hs

/-- On any finite pseudometric space $X$, `polynomialWeight s` is $(p, r)$-admissible for all
$1 \le p, r \le \infty$ and all $s \ge 0$ (including $s = 0$). -/
theorem isAdmissibleWeight_polynomialWeight_of_finite
    {X : Type*} [PseudoMetricSpace X] [Finite X] {s : ℝ} {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hs : 0 ≤ s) :
    IsAdmissibleWeight p r (polynomialWeight (X := X) s) := by
  let N : ℝ := max (Nat.card X : ℝ) 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN_pos : 0 < N := zero_lt_one.trans_le hN1
  let D : ℝ := max (max 1 ((2 : ℝ) ^ (s - 1))) (2 * N)
  have hD₁ : max 1 ((2 : ℝ) ^ (s - 1)) ≤ D := le_max_left _ _
  have hD₂ : 2 * N ≤ D := le_max_right _ _
  have hD_pos : 0 < D := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left _ _)) hD₁
  have hcard_le : ∀ {q : ℝ≥0∞} {f : X → ℝ}, 1 ≤ q → (∀ x : X, |f x| ≤ 1) →
      ellpNorm q f ≤ ENNReal.ofReal N := by
    intro q f hq hf
    have hdom : ∀ x : X, |f x| ≤ |(Set.univ : Set X).indicator (fun _ ↦ (1 : ℝ)) x| := by
      intro x; simpa using hf x
    have h1 := (ellpNorm_mono hdom).trans
      (ellpNorm_indicator_const_one_le hq (Set.toFinite Set.univ))
    have h2 : ((Set.univ : Set X).ncard : ℝ≥0∞) ^ (q⁻¹).toReal ≤
        (ENNReal.ofReal N) ^ (q⁻¹).toReal := by
      refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
      rw [Set.ncard_univ, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have h3 : (ENNReal.ofReal N) ^ (q⁻¹).toReal ≤ ENNReal.ofReal N := by
      rw [ENNReal.ofReal_rpow_of_nonneg hN_pos.le ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have he : (q⁻¹).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hq)
      exact (Real.rpow_le_rpow_of_exponent_le hN1 he).trans_eq (Real.rpow_one N)
    exact h1.trans (h2.trans h3)
  refine isAdmissibleWeight_iff.mpr
    ⟨hp, hr, isKernelWeight_polynomialWeight hs, constKernelWeight X, D, 1 / 2, ?_⟩
  refine ⟨instIsKernelWeightConst X, hD_pos, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x y z
    have hrhs_nn : 0 ≤ polynomialWeight s x z * constKernelWeight X z y +
        constKernelWeight X x z * polynomialWeight s z y := by
      have hw := isKernelWeight_polynomialWeight (X := X) hs
      rw [constKernelWeight_apply, constKernelWeight_apply, mul_one, one_mul]
      exact add_nonneg (hw.nonneg x z) (hw.nonneg z y)
    exact (polynomialWeight_quasiSubmul hs x y z).trans (mul_le_mul_of_nonneg_right hD₁ hrhs_nn)
  · have hkw := isKernelWeight_polynomialWeight (X := X) hs
    have hrow :
        ⨆ x : X, ellpNorm (ENNReal.conjExponent p)
          (fun z ↦ constKernelWeight X x z * (polynomialWeight s x z)⁻¹) ≤
          ENNReal.ofReal N := by
      refine iSup_le fun x ↦ hcard_le (one_le_conjExponent' hp) fun z ↦ ?_
      rw [constKernelWeight_apply, one_mul, abs_of_pos (hkw.inv_pos x z)]
      exact hkw.inv_le_one x z
    have hcol :
        ⨆ y : X, ellpNorm (ENNReal.conjExponent p)
          (fun z ↦ constKernelWeight X z y * (polynomialWeight s z y)⁻¹) ≤
          ENNReal.ofReal N := by
      refine iSup_le fun y ↦ hcard_le (one_le_conjExponent' hp) fun z ↦ ?_
      rw [constKernelWeight_apply, one_mul, abs_of_pos (hkw.inv_pos z y)]
      exact hkw.inv_le_one z y
    calc _ ≤ ENNReal.ofReal N + ENNReal.ofReal N := add_le_add hrow hcol
      _ = ENNReal.ofReal (2 * N) := by
          rw [← ENNReal.ofReal_add hN_pos.le hN_pos.le, two_mul]
      _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hD₂
  · intro t ht
    obtain ⟨τ₀, hτ₀_pos, hball_univ⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ x y : X, y ∈ Metric.ball x τ₀ := by
      by_cases hne : Nonempty X
      · obtain ⟨R, hR⟩ := (Set.finite_range (fun p : X × X ↦ dist p.1 p.2)).bddAbove
        refine ⟨max R 0 + 1, by positivity, fun x y ↦ ?_⟩
        rw [Metric.mem_ball, dist_comm]
        have hle : dist x y ≤ R := hR ⟨(x, y), rfl⟩
        linarith [le_max_left R 0]
      · refine ⟨1, zero_lt_one, fun x ↦ (hne ⟨x⟩).elim⟩
    have hinf := iInf₂_le (f := fun τ _ ↦
      admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ +
        admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
          (constKernelWeight X) τ * ENNReal.ofReal t) τ₀ hτ₀_pos
    have htail_zero :
        admissibleTailTerm (ENNReal.conjExponent p) (polynomialWeight s)
          (constKernelWeight X) τ₀ = 0 := by
      have hzero : ∀ x : X, (Metric.ball x τ₀)ᶜ = ∅ := fun x ↦
        Set.compl_empty_iff.mpr (Set.eq_univ_iff_forall.mpr (hball_univ x))
      rw [admissibleTailTerm_def]
      simp only [hzero, Set.indicator_empty, ellpNorm_zero_fun (ENNReal.conjExponent p)]
      rw [show (fun _ : X ↦ (0 : ℝ≥0∞)) = fun _ ↦ ⊥ from rfl, iSup_bot, bot_eq_zero, add_zero]
    have hball_le :
        admissibleBallTerm (ENNReal.conjExponent r) (constKernelWeight X) τ₀ ≤
          ENNReal.ofReal (2 * N) := by
      rw [admissibleBallTerm_of_symm (ENNReal.conjExponent r) (constKernelWeight_symm X) τ₀]
      have hsup :
          ⨆ x : X, ellpNorm (ENNReal.conjExponent r)
            ((Metric.ball x τ₀).indicator fun z ↦ constKernelWeight X x z) ≤
            ENNReal.ofReal N := by
        refine iSup_le fun x ↦ hcard_le (one_le_conjExponent' hr) fun z ↦ ?_
        by_cases hz : z ∈ Metric.ball x τ₀ <;> simp [hz, constKernelWeight_apply]
      exact (mul_le_mul_right hsup 2).trans_eq (by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)])
    have ht_half : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
    refine hinf.trans ?_
    rw [htail_zero, zero_mul, add_zero]
    refine hball_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2N : 2 * N ≤ D * 1 := by linarith
    exact h2N.trans (mul_le_mul_of_nonneg_left ht_half hD_pos.le)

end MainTheorems

end Papers.arxiv_2506_18908

end
