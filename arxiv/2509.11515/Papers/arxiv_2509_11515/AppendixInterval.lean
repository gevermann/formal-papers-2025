module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2509_11515.IntervalDefs
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Periodic Interval Multiplier Bounds and Convergence

This module establishes the periodic Fourier coefficient estimates on $I = [0, 2\pi]$, the
continuity and `AddCircle (2 * Real.pi)` Fourier-coefficient bridge for $2\pi$-periodic
extensions, the discrete eigenvalue symbol lower bounds for $\lambda_{a,b}(n) = n^4 - a - i b n$,
finiteness criteria for the multiplier norm $\mathcal{N}_{a,b}$, and the $\ell^\infty(\mathbb{Z})$
multiplier convergence results under uniform kernel convergence $G_m \to G$ in $C(I)$
(`arXiv:2509.11515`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2509_11515.continuous_liftIco_extendZeroIntervalI`,
  `Papers.arxiv_2509_11515.continuous_periodicExtend2Pi`,
  `Papers.arxiv_2509_11515.periodicExtend2Pi_of_mem`: continuity and endpoint-consistent
  evaluation of $2\pi$-periodic lifts on `AddCircle (2 * Real.pi)` and $\mathbb{R}$.
* `Papers.arxiv_2509_11515.intervalFourierCoeff_eq_fourierCoeff`,
  `Papers.arxiv_2509_11515.intervalContFourierCoeff_eq_fourierCoeff`: bridge between
  `intervalFourierCoeff` / `intervalContFourierCoeff` and Mathlib's `fourierCoeff` on
  `AddCircle (2 * Real.pi)`.
* `Papers.arxiv_2509_11515.norm_intervalContFourierCoeff_le_l1`,
  `Papers.arxiv_2509_11515.l1_extendZeroIntervalI_le_norm`,
  `Papers.arxiv_2509_11515.norm_intervalContFourierCoeff_le`: $L^1(I)$ and $C(I)$ upper bounds
  for discrete Fourier coefficients.
* `Papers.arxiv_2509_11515.intervalMultiplierNorm_lt_top_of_pos`,
  `Papers.arxiv_2509_11515.intervalMultiplierNorm_zero_lt_top_iff`: finiteness criteria for
  $\mathcal{N}_{a,b}$ when $a > 0$ and when $a = 0$.
* `Papers.arxiv_2509_11515.intervalLimit_periodic_of_tendsto`,
  `Papers.arxiv_2509_11515.tendsto_intervalMultiplier_of_pos`,
  `Papers.arxiv_2509_11515.tendsto_intervalMultiplier_of_zero`: periodic limit preservation and
  $\ell^\infty(\mathbb{Z})$ multiplier convergence for $a > 0$ and $a = 0$.

## Source correspondence

* Periodic Fourier bounds (`nfnldbi.tex:1410-1427`): `intervalContFourierCoeff_zero`,
  `intervalContFourierCoeff_zero_eq_zero_iff`,
  `norm_intervalContFourierCoeff_le_l1`, `l1_extendZeroIntervalI_le_norm`,
  `norm_intervalContFourierCoeff_le`.
* Lemma A3 (`nfnldbi.tex:1440-1503`): `intervalMultiplierNorm_lt_top_of_pos`,
  `intervalMultiplierNorm_zero_lt_top_iff`.
* Lemma A4 (`nfnldbi.tex:1521-1672`):
  `intervalLimit_periodic_of_tendsto`, `hasIntervalZeroMean_of_tendsto`,
  `tendsto_intervalMultiplier_of_pos`, `tendsto_intervalMultiplier_of_zero`,
  `tendsto_intervalMultiplierNorm_sub_of_pos`, `tendsto_intervalMultiplierNorm_sub_of_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

local instance instFactTwoPiPosAppendix : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Periodic extension, `AddCircle` bridge, and Fourier coefficient bounds -/

@[simp]
theorem extendZeroIntervalI_zero (g : IntervalI → ℝ) :
    extendZeroIntervalI g 0 = g intervalLeft := by
  rw [← coe_intervalLeft, extendZeroIntervalI_coe]

@[simp]
theorem extendZeroIntervalI_two_pi (g : IntervalI → ℝ) :
    extendZeroIntervalI g (2 * Real.pi) = g intervalRight := by
  rw [← coe_intervalRight, extendZeroIntervalI_coe]

/-- Continuity of `extendZeroIntervalI G` restricted to the closed interval $I = [0, 2\pi]$. -/
theorem continuousOn_extendZeroIntervalI (G : C(IntervalI, ℝ)) :
    ContinuousOn (extendZeroIntervalI G) IntervalI := by
  rw [continuousOn_iff_continuous_domRestrict, show IntervalI.domRestrict
    (extendZeroIntervalI G) = G from funext (extendZeroIntervalI_coe G)]
  exact G.continuous

/-- When $G(0) = G(2\pi)$, lifting `extendZeroIntervalI G` to `AddCircle (2 * Real.pi)` yields a
continuous function on the circle. -/
theorem continuous_liftIco_extendZeroIntervalI {G : C(IntervalI, ℝ)}
    (hG : G intervalLeft = G intervalRight) :
    Continuous (AddCircle.liftIco (2 * Real.pi) 0 (extendZeroIntervalI G)) := by
  refine AddCircle.liftIco_zero_continuous ?_ (continuousOn_extendZeroIntervalI G)
  simpa only [extendZeroIntervalI_zero, extendZeroIntervalI_two_pi] using hG

/-- When $G(0) = G(2\pi)$, the $2\pi$-periodic extension `periodicExtend2Pi G` is continuous on
$\mathbb{R}$. -/
theorem continuous_periodicExtend2Pi {G : C(IntervalI, ℝ)}
    (hG : G intervalLeft = G intervalRight) :
    Continuous (periodicExtend2Pi G) := by
  rw [show periodicExtend2Pi G =
      AddCircle.liftIco (2 * Real.pi) 0 (extendZeroIntervalI G) ∘
        (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) from funext (periodicExtend2Pi_def G)]
  exact (continuous_liftIco_extendZeroIntervalI hG).comp continuous_quotient_mk'

/-- The $2\pi$-periodic extension has period $2\pi$ on $\mathbb{R}$. -/
theorem periodic_periodicExtend2Pi (g : IntervalI → ℝ) :
    Function.Periodic (periodicExtend2Pi g) (2 * Real.pi) := fun x ↦ by
  rw [periodicExtend2Pi_def, periodicExtend2Pi_def, AddCircle.coe_add_period]

/-- When $g(0) = g(2\pi)$, `periodicExtend2Pi g` agrees with $g$ on the entire closed interval
$I = [0, 2\pi]$ (including both endpoints). -/
theorem periodicExtend2Pi_of_mem {g : IntervalI → ℝ} (hg : g intervalLeft = g intervalRight)
    {x : ℝ} (hx : x ∈ IntervalI) :
    periodicExtend2Pi g x = g ⟨x, hx⟩ := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · rw [periodicExtend2Pi_def, AddCircle.liftIco_zero_coe_apply ⟨hx.1, hlt⟩,
      extendZeroIntervalI_of_mem g hx]
  · rw [periodicExtend2Pi_def, AddCircle.coe_period,
      show (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) from rfl,
      AddCircle.liftIco_zero_coe_apply ⟨le_rfl, Real.two_pi_pos⟩, extendZeroIntervalI_zero, hg]
    exact congr_arg g (Subtype.ext coe_intervalRight)

@[simp]
theorem periodicExtend2Pi_coe {g : IntervalI → ℝ} (hg : g intervalLeft = g intervalRight)
    (x : IntervalI) :
    periodicExtend2Pi g x = g x :=
  periodicExtend2Pi_of_mem hg x.2

/-- Bridge between `intervalFourierCoeff` and Mathlib's `fourierCoeff` on
`AddCircle (2 * Real.pi)`. -/
theorem intervalFourierCoeff_eq_fourierCoeff (g : ℝ → ℝ) (n : ℤ) :
    intervalFourierCoeff g n =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
          ((AddCircle.liftIco (2 * Real.pi) 0 g z : ℝ) : ℂ)) n := by
  rw [intervalFourierCoeff_def, fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have hint_eq :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (g x : ℂ)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        @fourier (2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) •
          ((AddCircle.liftIco (2 * Real.pi) 0 g (x : AddCircle (2 * Real.pi)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 2 * Real.pi} = 0)]
      with x hx_ne hx_mem
    rw [uIoc_of_le Real.two_pi_pos.le] at hx_mem
    rw [AddCircle.liftIco_zero_coe_apply ⟨hx_mem.1.le, lt_of_le_of_ne hx_mem.2 hx_ne⟩,
      fourier_coe_apply, smul_eq_mul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    exact congr_arg (· * (g x : ℂ)) (congr_arg Complex.exp (by push_cast; field_simp [hpi]))
  rw [hint_eq, Complex.real_smul, Complex.real_smul, ← mul_assoc]
  congr 1
  have hreal : (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 * Real.pi) * (1 / (2 * Real.pi)) := by
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    calc (Real.sqrt (2 * Real.pi))⁻¹
        = Real.sqrt (2 * Real.pi) / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by
          field_simp [hne]
      _ = Real.sqrt (2 * Real.pi) * (1 / (2 * Real.pi)) := by
          rw [Real.mul_self_sqrt Real.two_pi_pos.le, div_eq_mul_one_div]
  exact_mod_cast hreal

/-- Bridge between `intervalContFourierCoeff` and Mathlib's `fourierCoeff` on
`AddCircle (2 * Real.pi)`. -/
theorem intervalContFourierCoeff_eq_fourierCoeff (G : C(IntervalI, ℝ)) (n : ℤ) :
    intervalContFourierCoeff G n =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦
          ((AddCircle.liftIco (2 * Real.pi) 0 (extendZeroIntervalI G) z : ℝ) : ℂ)) n := by
  rw [intervalContFourierCoeff_def, intervalFourierCoeffOnI_def]
  exact intervalFourierCoeff_eq_fourierCoeff (extendZeroIntervalI G) n

/-- Zero-frequency Fourier coefficient $G_0 = \frac{1}{\sqrt{2\pi}} \int_0^{2\pi} G(x)\,dx$. -/
theorem intervalContFourierCoeff_zero (G : C(IntervalI, ℝ)) :
    intervalContFourierCoeff G 0 =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) •
        ((∫ x in (0 : ℝ)..(2 * Real.pi), extendZeroIntervalI G x : ℝ) : ℂ) := by
  rw [intervalContFourierCoeff_def, intervalFourierCoeffOnI_def, intervalFourierCoeff_def]
  congr 1
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  exact intervalIntegral.integral_ofReal

/-- Equivalence between vanishing of $G_0$ and the orthogonality condition
$(G(x), 1)_{L^2(I)} = 0$. -/
theorem intervalContFourierCoeff_zero_eq_zero_iff (G : C(IntervalI, ℝ)) :
    intervalContFourierCoeff G 0 = 0 ↔ HasIntervalZeroMean G := by
  rw [intervalContFourierCoeff_zero, hasIntervalZeroMean_iff, smul_eq_zero,
    or_iff_right (inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne'), Complex.ofReal_eq_zero]

private lemma intervalIntegrable_fourierIntegrand (G : C(IntervalI, ℝ)) (n : ℤ) :
    IntervalIntegrable
      (fun x : ℝ ↦
        Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * (extendZeroIntervalI G x : ℂ))
      volume 0 (2 * Real.pi) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le Real.two_pi_pos.le]
  exact (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_extendZeroIntervalI G))

/-- Linearity of `intervalContFourierCoeff` under subtraction of continuous kernels. -/
theorem intervalContFourierCoeff_sub (G₁ G₂ : C(IntervalI, ℝ)) (n : ℤ) :
    intervalContFourierCoeff (G₁ - G₂) n =
      intervalContFourierCoeff G₁ n - intervalContFourierCoeff G₂ n := by
  rw [intervalContFourierCoeff_def, intervalContFourierCoeff_def, intervalContFourierCoeff_def,
    intervalFourierCoeffOnI_def, intervalFourierCoeffOnI_def, intervalFourierCoeffOnI_def,
    intervalFourierCoeff_def, intervalFourierCoeff_def, intervalFourierCoeff_def, ← smul_sub]
  congr 1
  rw [← intervalIntegral.integral_sub (intervalIntegrable_fourierIntegrand G₁ n)
    (intervalIntegrable_fourierIntegrand G₂ n)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le Real.two_pi_pos.le] at hx
  rw [extendZeroIntervalI_of_mem (⇑(G₁ - G₂)) hx, extendZeroIntervalI_of_mem G₁ hx,
    extendZeroIntervalI_of_mem G₂ hx, ContinuousMap.sub_apply, Complex.ofReal_sub, mul_sub]

/-- Uniform $L^1(I)$ upper bound $|G_n| \le \frac{1}{\sqrt{2\pi}} \|G\|_{L^1(I)}$ for every
$n \in \mathbb{Z}$. -/
theorem norm_intervalContFourierCoeff_le_l1 (G : C(IntervalI, ℝ)) (n : ℤ) :
    ‖intervalContFourierCoeff G n‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), |extendZeroIntervalI G x| := by
  rw [intervalContFourierCoeff_def, intervalFourierCoeffOnI_def, intervalFourierCoeff_def,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq ?_
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [norm_mul, show -(Complex.I * (n : ℂ) * (x : ℂ)) = ((-((n : ℝ) * x) : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- Upper bound $\|G\|_{L^1(I)} \le 2\pi \|G\|_{C(I)}$ for a continuous kernel $G \in C(I)$. -/
theorem l1_extendZeroIntervalI_le_norm (G : C(IntervalI, ℝ)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), |extendZeroIntervalI G x| ≤ 2 * Real.pi * ‖G‖ := by
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ |extendZeroIntervalI G x|) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact continuous_abs.comp_continuousOn (continuousOn_extendZeroIntervalI G)
  have hmono := intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ ‖G‖) Real.two_pi_pos.le hint
    (intervalIntegrable_const (c := ‖G‖)) fun x hx ↦ by
      rw [extendZeroIntervalI_of_mem G hx, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm G ⟨x, hx⟩
  exact hmono.trans_eq (by simp [intervalIntegral.integral_const, smul_eq_mul])

/-- Uniform $C(I)$ upper bound $|G_n| \le \sqrt{2\pi} \|G\|_{C(I)}$ for all $n \in \mathbb{Z}$. -/
theorem norm_intervalContFourierCoeff_le (G : C(IntervalI, ℝ)) (n : ℤ) :
    ‖intervalContFourierCoeff G n‖ ≤ Real.sqrt (2 * Real.pi) * ‖G‖ := by
  have hcalc (r : ℝ) :
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * r) = Real.sqrt (2 * Real.pi) * r := by
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi * r)
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * r := by
          rw [Real.mul_self_sqrt Real.two_pi_pos.le]
          ring
      _ = Real.sqrt (2 * Real.pi) * r := by field_simp [hne]
  exact (norm_intervalContFourierCoeff_le_l1 G n).trans
    ((mul_le_mul_of_nonneg_left (l1_extendZeroIntervalI_le_norm G)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (hcalc ‖G‖))

/-! ### Discrete eigenvalue symbol identities and lower bounds -/

/-- Squared modulus $|\lambda_{a,b}(n)|^2 = (n^4 - a)^2 + b^2 n^2$ of the periodic symbol. -/
theorem norm_sq_intervalSymbol (a b : ℝ) (n : ℤ) :
    ‖intervalSymbol a b n‖ ^ 2 = ((n : ℝ) ^ 4 - a) ^ 2 + b ^ 2 * (n : ℝ) ^ 2 := by
  have hcast : intervalSymbol a b n =
      (((n : ℝ) ^ 4 - a : ℝ) : ℂ) + ((-(b * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    rw [intervalSymbol_apply]
    push_cast
    ring
  rw [Complex.sq_norm, hcast, Complex.normSq_add_mul_I]
  ring

/-- Vanishing of the periodic symbol $\lambda_{0,b}(0) = 0$ at zero frequency when $a = 0$. -/
theorem intervalSymbol_zero_zero (b : ℝ) : intervalSymbol 0 b 0 = 0 := by
  simp [intervalSymbol_apply]

/-- Transport lower bound $|b| |n| \le |\lambda_{a,b}(n)|$ for all $a, b \in \mathbb{R}$ and
$n \in \mathbb{Z}$. -/
theorem abs_mul_abs_le_norm_intervalSymbol (a b : ℝ) (n : ℤ) :
    |b| * |(n : ℝ)| ≤ ‖intervalSymbol a b n‖ := by
  refine (sq_le_sq₀ (mul_nonneg (abs_nonneg b) (abs_nonneg _)) (norm_nonneg _)).mp ?_
  rw [norm_sq_intervalSymbol, mul_pow, sq_abs, sq_abs]
  linarith [sq_nonneg ((n : ℝ) ^ 4 - a)]

/-- Nonzero-mode lower bound $|b| \le |\lambda_{a,b}(n)|$ for all $n \ne 0$. -/
theorem abs_le_norm_intervalSymbol_of_ne_zero (a b : ℝ) {n : ℤ} (hn : n ≠ 0) :
    |b| ≤ ‖intervalSymbol a b n‖ := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact (mul_one |b|).symm.trans_le ((mul_le_mul_of_nonneg_left h1 (abs_nonneg b)).trans
    (abs_mul_abs_le_norm_intervalSymbol a b n))

/-- Uniform positive lower bound $\min(a, |b|) \le |\lambda_{a,b}(n)|$ when $a > 0$. -/
theorem min_le_norm_intervalSymbol {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℤ) :
    min a |b| ≤ ‖intervalSymbol a b n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hsq := norm_sq_intervalSymbol a b 0
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      even_two, Even.neg_pow, mul_zero, add_zero] at hsq
    exact (min_le_left a |b|).trans_eq ((sq_eq_sq₀ (norm_nonneg _) ha.le).mp hsq).symm
  · exact (min_le_right a |b|).trans (abs_le_norm_intervalSymbol_of_ne_zero a b hn)

/-- Existence of a positive uniform lower bound on $|\lambda_{a,b}(n)|$ for $a > 0$, $b \ne 0$. -/
theorem exists_pos_le_norm_intervalSymbol {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ c > 0, ∀ n : ℤ, c ≤ ‖intervalSymbol a b n‖ :=
  ⟨min a |b|, lt_min ha (abs_pos.mpr hb), min_le_norm_intervalSymbol ha b⟩

/-- Nonvanishing of $\lambda_{a,b}(n)$ for all $n \in \mathbb{Z}$ when $a > 0$ and $b \ne 0$. -/
theorem intervalSymbol_ne_zero_of_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (n : ℤ) :
    intervalSymbol a b n ≠ 0 :=
  norm_ne_zero_iff.mp ((lt_min ha (abs_pos.mpr hb)).trans_le
    (min_le_norm_intervalSymbol ha b n)).ne'

/-- Nonvanishing of $\lambda_{a,b}(n)$ for all nonzero modes $n \ne 0$ when $b \ne 0$. -/
theorem intervalSymbol_ne_zero_of_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    intervalSymbol a b n ≠ 0 :=
  norm_ne_zero_iff.mp ((abs_pos.mpr hb).trans_le
    (abs_le_norm_intervalSymbol_of_ne_zero a b hn)).ne'

private lemma enorm_div_eq_div_enorm {w lam : ℂ} (h : lam ≠ 0 ∨ w = 0) :
    ‖w / lam‖ₑ = ‖w‖ₑ / ‖lam‖ₑ := by
  rcases h with hlam | rfl
  · change (‖w / lam‖₊ : ℝ≥0∞) = (‖w‖₊ : ℝ≥0∞) / (‖lam‖₊ : ℝ≥0∞)
    rw [nnNorm_div, ENNReal.coe_div (nnNorm_ne_zero_iff.mpr hlam)]
  · simp

private lemma norm_pow_four_mul_div_intervalSymbol_le {a b : ℝ} (hb : b ≠ 0) (n : ℤ) (z : ℂ)
    (h : intervalSymbol a b n ≠ 0 ∨ z = 0) :
    ‖(n : ℂ) ^ 4 * z / intervalSymbol a b n‖ ≤
      2 * ‖z‖ + |a| * ‖z / intervalSymbol a b n‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hlam : intervalSymbol a b n ≠ 0 := h.resolve_right hz
  have hid : (n : ℂ) ^ 4 * z / intervalSymbol a b n =
      z + (a : ℂ) * (z / intervalSymbol a b n) +
        Complex.I * (b : ℂ) * (n : ℂ) * z / intervalSymbol a b n := by
    have hsym : (n : ℂ) ^ 4 =
        intervalSymbol a b n + (a : ℂ) + Complex.I * (b : ℂ) * (n : ℂ) := by
      rw [intervalSymbol_apply]
      ring
    rw [hsym]
    field_simp [hlam]
  have hthird : ‖Complex.I * (b : ℂ) * (n : ℂ) * z / intervalSymbol a b n‖ ≤ ‖z‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : 0 < ‖intervalSymbol a b n‖ :=
        (abs_pos.mpr hb).trans_le (abs_le_norm_intervalSymbol_of_ne_zero a b hn)
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_intCast, div_le_iff₀ hpos]
      have hbn := abs_mul_abs_le_norm_intervalSymbol a b n
      exact (mul_le_mul_of_nonneg_right hbn (norm_nonneg z)).trans_eq (mul_comm _ _)
  rw [hid]
  calc ‖z + (a : ℂ) * (z / intervalSymbol a b n) +
        Complex.I * (b : ℂ) * (n : ℂ) * z / intervalSymbol a b n‖
      ≤ ‖z + (a : ℂ) * (z / intervalSymbol a b n)‖ +
          ‖Complex.I * (b : ℂ) * (n : ℂ) * z / intervalSymbol a b n‖ := norm_add_le _ _
    _ ≤ (‖z‖ + ‖(a : ℂ) * (z / intervalSymbol a b n)‖) + ‖z‖ :=
        add_le_add (norm_add_le _ _) hthird
    _ = 2 * ‖z‖ + |a| * ‖z / intervalSymbol a b n‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        ring

private lemma iSup_div_le_of_pos (H : C(IntervalI, ℝ)) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    (⨆ n : ℤ, ‖intervalContFourierCoeff H n‖ₑ / ‖intervalSymbol a b n‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * ‖H‖ / min a |b|) ∧
    (⨆ n : ℤ, ‖(n : ℂ) ^ 4 * intervalContFourierCoeff H n‖ₑ / ‖intervalSymbol a b n‖ₑ) ≤
      ENNReal.ofReal (2 * (Real.sqrt (2 * Real.pi) * ‖H‖) +
        |a| * (Real.sqrt (2 * Real.pi) * ‖H‖ / min a |b|)) := by
  have hc_pos : 0 < min a |b| := lt_min ha (abs_pos.mpr hb)
  constructor
  · refine iSup_le fun n ↦ ?_
    have hlam := intervalSymbol_ne_zero_of_pos ha hb n
    rw [← enorm_div_eq_div_enorm (Or.inl hlam), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_div]
    exact div_le_div₀ (by positivity) (norm_intervalContFourierCoeff_le H n) hc_pos
      (min_le_norm_intervalSymbol ha b n)
  · refine iSup_le fun n ↦ ?_
    have hlam := intervalSymbol_ne_zero_of_pos ha hb n
    rw [← enorm_div_eq_div_enorm (Or.inl hlam), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖intervalContFourierCoeff H n / intervalSymbol a b n‖ ≤
        Real.sqrt (2 * Real.pi) * ‖H‖ / min a |b| := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) (norm_intervalContFourierCoeff_le H n) hc_pos
        (min_le_norm_intervalSymbol ha b n)
    refine (norm_pow_four_mul_div_intervalSymbol_le hb n (intervalContFourierCoeff H n)
      (Or.inl hlam)).trans ?_
    gcongr
    exact norm_intervalContFourierCoeff_le H n

private lemma iSup_div_le_of_zero_mean {H : C(IntervalI, ℝ)}
    (hH0 : intervalContFourierCoeff H 0 = 0) {b : ℝ} (hb : b ≠ 0) :
    (⨆ n : ℤ, ‖intervalContFourierCoeff H n‖ₑ / ‖intervalSymbol 0 b n‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * ‖H‖ / |b|) ∧
    (⨆ n : ℤ, ‖(n : ℂ) ^ 4 * intervalContFourierCoeff H n‖ₑ / ‖intervalSymbol 0 b n‖ₑ) ≤
      ENNReal.ofReal (2 * (Real.sqrt (2 * Real.pi) * ‖H‖)) := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  constructor
  · refine iSup_le fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hH0]
    · have hlam := intervalSymbol_ne_zero_of_ne_zero 0 hb hn
      rw [← enorm_div_eq_div_enorm (Or.inl hlam), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_div]
      exact div_le_div₀ (by positivity) (norm_intervalContFourierCoeff_le H n) hb_pos
        (abs_le_norm_intervalSymbol_of_ne_zero 0 b hn)
  · refine iSup_le fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hH0]
    · have hlam := intervalSymbol_ne_zero_of_ne_zero 0 hb hn
      rw [← enorm_div_eq_div_enorm (Or.inl hlam), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hstep := norm_pow_four_mul_div_intervalSymbol_le (a := 0) hb n
        (intervalContFourierCoeff H n) (Or.inl hlam)
      simp only [abs_zero, zero_mul, add_zero] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left (norm_intervalContFourierCoeff_le H n)
        zero_le_two)

/-! ### Finiteness criteria for the periodic multiplier norm $\mathcal{N}_{a,b}$ -/

/-- For any continuous kernel $G \in C(I)$, if $a > 0$ and $b \ne 0$, then
$\mathcal{N}_{a,b} < \infty$. -/
theorem intervalMultiplierNorm_lt_top_of_pos (G : C(IntervalI, ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    intervalMultiplierNorm G a b < ⊤ := by
  obtain ⟨h1, h2⟩ := iSup_div_le_of_pos G ha hb
  rw [intervalMultiplierNorm_def, max_lt_iff]
  exact ⟨lt_of_le_of_lt h1 ENNReal.ofReal_lt_top, lt_of_le_of_lt h2 ENNReal.ofReal_lt_top⟩

/-- For any continuous kernel $G \in C(I)$ and $b \ne 0$, $\mathcal{N}_{0,b} < \infty$ if and
only if the orthogonality relation $(G(x), 1)_{L^2(I)} = 0$ holds. -/
theorem intervalMultiplierNorm_zero_lt_top_iff (G : C(IntervalI, ℝ))
    {b : ℝ} (hb : b ≠ 0) :
    intervalMultiplierNorm G 0 b < ⊤ ↔ HasIntervalZeroMean G := by
  rw [← intervalContFourierCoeff_zero_eq_zero_iff]
  constructor
  · intro hlt
    by_contra h0
    have htop : ‖intervalContFourierCoeff G 0‖ₑ / ‖intervalSymbol 0 b 0‖ₑ = ⊤ := by
      rw [intervalSymbol_zero_zero, eNorm_zero]
      exact ENNReal.div_zero (eNorm_ne_zero.mpr h0)
    have hle : ‖intervalContFourierCoeff G 0‖ₑ / ‖intervalSymbol 0 b 0‖ₑ ≤
        intervalMultiplierNorm G 0 b := by
      rw [intervalMultiplierNorm_def]
      exact (le_iSup (fun n : ℤ ↦ ‖intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol 0 b n‖ₑ)
        0).trans (le_max_left _ _)
    rw [htop] at hle
    exact hlt.not_ge hle
  · intro h0
    obtain ⟨h1, h2⟩ := iSup_div_le_of_zero_mean h0 hb
    rw [intervalMultiplierNorm_def, max_lt_iff]
    exact ⟨lt_of_le_of_lt h1 ENNReal.ofReal_lt_top, lt_of_le_of_lt h2 ENNReal.ofReal_lt_top⟩

/-! ### Convergence of periodic multipliers under uniform kernel convergence -/

/-- Periodic boundary condition $G(0) = G(2\pi)$ is preserved under convergence in $C(I)$. -/
theorem intervalLimit_periodic_of_tendsto {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (hGm_per : ∀ m : ℕ, G_seq m intervalLeft = G_seq m intervalRight)
    (hconv : Tendsto G_seq atTop (nhds G)) :
    G intervalLeft = G intervalRight := by
  have hnorm : Tendsto (fun m : ℕ ↦ ‖G_seq m - G‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hconv
  have hle : ∀ m : ℕ, |G intervalLeft - G intervalRight| ≤ 2 * ‖G_seq m - G‖ := fun m ↦ by
    have hpt (p : IntervalI) : |G_seq m p - G p| ≤ ‖G_seq m - G‖ := by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        ContinuousMap.norm_coe_le_norm (G_seq m - G) p
    have hsplit : G intervalLeft - G intervalRight =
        -(G_seq m intervalLeft - G intervalLeft) + (G_seq m intervalRight - G intervalRight) := by
      linarith [hGm_per m]
    rw [hsplit]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hpt intervalLeft, hpt intervalRight])
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto (by simpa [mul_zero] using hnorm.const_mul 2) (Eventually.of_forall hle)))

/-- Orthogonality condition $(G(x), 1)_{L^2(I)} = 0$ is preserved under convergence in $C(I)$. -/
theorem hasIntervalZeroMean_of_tendsto {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (horth : ∀ m : ℕ, HasIntervalZeroMean (G_seq m))
    (hconv : Tendsto G_seq atTop (nhds G)) :
    HasIntervalZeroMean G := by
  rw [← intervalContFourierCoeff_zero_eq_zero_iff]
  have hnorm : Tendsto (fun m : ℕ ↦ ‖G_seq m - G‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hconv
  have h0_tendsto : Tendsto (fun m : ℕ ↦ ‖intervalContFourierCoeff (G_seq m - G) 0‖)
      atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_intervalContFourierCoeff_le (G_seq m - G) 0)
      (by simpa [mul_zero] using hnorm.const_mul (Real.sqrt (2 * Real.pi)))
  have hconst : (fun m : ℕ ↦ ‖intervalContFourierCoeff (G_seq m - G) 0‖) =
      fun _ : ℕ ↦ ‖intervalContFourierCoeff G 0‖ := by
    ext m
    rw [intervalContFourierCoeff_sub,
      (intervalContFourierCoeff_zero_eq_zero_iff (G_seq m)).mpr (horth m), zero_sub, norm_neg]
  rw [hconst] at h0_tendsto
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h0_tendsto)

private lemma tendsto_max_zero {f g : ℕ → ℝ≥0∞}
    (h : Tendsto (fun m : ℕ ↦ max (f m) (g m)) atTop (nhds 0)) :
    Tendsto f atTop (nhds 0) ∧ Tendsto g atTop (nhds 0) :=
  ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (fun m ↦ le_max_left (f m) (g m)),
   tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (fun m ↦ le_max_right (f m) (g m))⟩

private lemma tendsto_iSup_le_ofReal {f : ℕ → ℝ≥0∞} {B : ℕ → ℝ}
    (hle : ∀ m : ℕ, f m ≤ ENNReal.ofReal (B m)) (hB : Tendsto B atTop (nhds 0)) :
    Tendsto f atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hB) (fun _ ↦ zero_le) hle

private lemma tendsto_iSup_of_enorm_sub {F_seq : ℕ → ℤ → ℝ≥0∞} {F : ℤ → ℝ≥0∞}
    {u_seq : ℕ → ℤ → ℂ} {u : ℤ → ℂ}
    (hF_seq : ∀ m n, F_seq m n = ‖u_seq m n‖ₑ) (hF : ∀ n, F n = ‖u n‖ₑ)
    (hsub : Tendsto (fun m : ℕ ↦ ⨆ n : ℤ, ‖u_seq m n - u n‖ₑ) atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ, F_seq m n) atTop (nhds (⨆ n : ℤ, F n)) := by
  rw [show (fun m : ℕ ↦ ⨆ n : ℤ, F_seq m n) = fun m : ℕ ↦ ⨆ n : ℤ, ‖u_seq m n‖ₑ from
    funext fun m ↦ iSup_congr (hF_seq m),
    show (⨆ n : ℤ, F n) = ⨆ n : ℤ, ‖u n‖ₑ from iSup_congr hF]
  let A : ℝ≥0∞ := ⨆ n : ℤ, ‖u n‖ₑ
  let D : ℕ → ℝ≥0∞ := fun m ↦ ⨆ n : ℤ, ‖u_seq m n - u n‖ₑ
  have hupper : ∀ m : ℕ, (⨆ n : ℤ, ‖u_seq m n‖ₑ) ≤ A + D m := fun m ↦
    iSup_le fun n ↦ by
      have htri : ‖u_seq m n‖ₑ ≤ ‖u n‖ₑ + ‖u_seq m n - u n‖ₑ := by
        simpa [add_comm] using (eNorm_add_le (u n) (u_seq m n - u n)).trans_eq' (by congr 1; ring)
      exact htri.trans (add_le_add (le_iSup (fun k : ℤ ↦ ‖u k‖ₑ) n)
        (le_iSup (fun k : ℤ ↦ ‖u_seq m k - u k‖ₑ) n))
  have hlower : ∀ m : ℕ, A - D m ≤ ⨆ n : ℤ, ‖u_seq m n‖ₑ := fun m ↦
    tsub_le_iff_right.mpr <| iSup_le fun n ↦ by
      have h1 := eNorm_add_le (u_seq m n) (u n - u_seq m n)
      have hrev : ‖u n - u_seq m n‖ₑ = ‖u_seq m n - u n‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
      exact (by simpa [hrev] using h1 : ‖u n‖ₑ ≤ _).trans
        (add_le_add (le_iSup (fun k : ℤ ↦ ‖u_seq m k‖ₑ) n)
          (le_iSup (fun k : ℤ ↦ ‖u_seq m k - u k‖ₑ) n))
  have ht_up : Tendsto (fun m : ℕ ↦ A + D m) atTop (nhds A) := by
    simpa [add_zero] using tendsto_const_nhds.add hsub
  have ht_low : Tendsto (fun m : ℕ ↦ A - D m) atTop (nhds A) := by
    simpa [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hsub (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low ht_up hlower hupper

/-- Pointwise equality between `intervalMultiplierNorm (G₁ - G₂) a b` and the maximum of the two
$\ell^\infty(\mathbb{Z})$ difference norms of divided Fourier modes when $a > 0$, $b \ne 0$. -/
theorem intervalMultiplierNorm_sub_eq_of_pos (G₁ G₂ : C(IntervalI, ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    intervalMultiplierNorm (G₁ - G₂) a b =
      max (⨆ n : ℤ, ‖intervalContFourierCoeff G₁ n / intervalSymbol a b n -
          intervalContFourierCoeff G₂ n / intervalSymbol a b n‖ₑ)
        (⨆ n : ℤ, ‖(n : ℂ) ^ 4 * intervalContFourierCoeff G₁ n / intervalSymbol a b n -
          (n : ℂ) ^ 4 * intervalContFourierCoeff G₂ n / intervalSymbol a b n‖ₑ) := by
  rw [intervalMultiplierNorm_def]
  congr 1 <;> refine iSup_congr fun n ↦ ?_
  · rw [← enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_pos ha hb n)),
      intervalContFourierCoeff_sub, sub_div]
  · rw [← enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_pos ha hb n)),
      intervalContFourierCoeff_sub, mul_sub, sub_div]

/-- Pointwise equality between `intervalMultiplierNorm (G₁ - G₂) 0 b` and the maximum of the two
$\ell^\infty(\mathbb{Z})$ difference norms of divided Fourier modes when both kernels have zero
mean and $b \ne 0$. -/
theorem intervalMultiplierNorm_sub_eq_of_zero {G₁ G₂ : C(IntervalI, ℝ)}
    (h₁ : HasIntervalZeroMean G₁) (h₂ : HasIntervalZeroMean G₂) {b : ℝ} (hb : b ≠ 0) :
    intervalMultiplierNorm (G₁ - G₂) 0 b =
      max (⨆ n : ℤ, ‖intervalContFourierCoeff G₁ n / intervalSymbol 0 b n -
          intervalContFourierCoeff G₂ n / intervalSymbol 0 b n‖ₑ)
        (⨆ n : ℤ, ‖(n : ℂ) ^ 4 * intervalContFourierCoeff G₁ n / intervalSymbol 0 b n -
          (n : ℂ) ^ 4 * intervalContFourierCoeff G₂ n / intervalSymbol 0 b n‖ₑ) := by
  have h10 := (intervalContFourierCoeff_zero_eq_zero_iff G₁).mpr h₁
  have h20 := (intervalContFourierCoeff_zero_eq_zero_iff G₂).mpr h₂
  rw [intervalMultiplierNorm_def]
  congr 1 <;> refine iSup_congr fun n ↦ ?_ <;> rcases eq_or_ne n 0 with rfl | hn
  · simp [intervalContFourierCoeff_sub, h10, h20]
  · rw [← enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_ne_zero 0 hb hn)),
      intervalContFourierCoeff_sub, sub_div]
  · simp [intervalContFourierCoeff_sub, h10, h20]
  · rw [← enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_ne_zero 0 hb hn)),
      intervalContFourierCoeff_sub, mul_sub, sub_div]

/-- Decay $\mathcal{N}_{a,b}(G_m - G) \to 0$ as $G_m \to G$ in $C(I)$ when $a > 0$, $b \ne 0$. -/
theorem tendsto_intervalMultiplierNorm_sub_of_pos
    {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (hG_conv : Tendsto G_seq atTop (nhds G)) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    Tendsto (fun m : ℕ ↦ intervalMultiplierNorm (G_seq m - G) a b) atTop (nhds 0) := by
  have hM : Tendsto (fun m : ℕ ↦ Real.sqrt (2 * Real.pi) * ‖G_seq m - G‖) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hG_conv).const_mul (Real.sqrt (2 * Real.pi))
  have h1 := tendsto_iSup_le_ofReal (fun m ↦ (iSup_div_le_of_pos (G_seq m - G) ha hb).1)
    (by simpa only [zero_div] using hM.div_const (min a |b|))
  have h2 := tendsto_iSup_le_ofReal (fun m ↦ (iSup_div_le_of_pos (G_seq m - G) ha hb).2)
    (by simpa only [mul_zero, zero_div, add_zero] using
      (hM.const_mul 2).add ((hM.div_const (min a |b|)).const_mul |a|))
  simp only [intervalMultiplierNorm_def]
  simpa using h1.max h2

/-- Decay $\mathcal{N}_{0,b}(G_m - G) \to 0$ as $G_m \to G$ in $C(I)$ when $b \ne 0$ and each
$G_m$ satisfies $(G_m, 1)_{L^2(I)} = 0$. -/
theorem tendsto_intervalMultiplierNorm_sub_of_zero
    {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (hG_conv : Tendsto G_seq atTop (nhds G))
    (horth : ∀ m : ℕ, HasIntervalZeroMean (G_seq m)) {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun m : ℕ ↦ intervalMultiplierNorm (G_seq m - G) 0 b) atTop (nhds 0) := by
  have hG_orth : HasIntervalZeroMean G := hasIntervalZeroMean_of_tendsto horth hG_conv
  have hsub0 : ∀ m : ℕ, intervalContFourierCoeff (G_seq m - G) 0 = 0 := fun m ↦ by
    rw [intervalContFourierCoeff_sub,
      (intervalContFourierCoeff_zero_eq_zero_iff (G_seq m)).mpr (horth m),
      (intervalContFourierCoeff_zero_eq_zero_iff G).mpr hG_orth, sub_self]
  have hM : Tendsto (fun m : ℕ ↦ Real.sqrt (2 * Real.pi) * ‖G_seq m - G‖) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hG_conv).const_mul (Real.sqrt (2 * Real.pi))
  have h1 := tendsto_iSup_le_ofReal (fun m ↦ (iSup_div_le_of_zero_mean (hsub0 m) hb).1)
    (by simpa only [zero_div] using hM.div_const |b|)
  have h2 := tendsto_iSup_le_ofReal (fun m ↦ (iSup_div_le_of_zero_mean (hsub0 m) hb).2)
    (by simpa only [mul_zero] using hM.const_mul 2)
  simp only [intervalMultiplierNorm_def]
  simpa using h1.max h2

/-- Under periodic uniform convergence $G_m \to G$ in $C(I)$ with $a > 0$, $b \ne 0$, and
$2\sqrt{\pi} \mathcal{N}_{a,b,m} l \le 1 - \varepsilon$, the limit $G$ is periodic, both
multiplier sequences converge in $\ell^\infty(\mathbb{Z})$ together with their norms, and
$\mathcal{N}_{a,b} < \infty$ satisfies $2\sqrt{\pi} \mathcal{N}_{a,b} l \le 1 - \varepsilon$. -/
theorem tendsto_intervalMultiplier_of_pos
    {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (hGm_per : ∀ m : ℕ, G_seq m intervalLeft = G_seq m intervalRight)
    (hG_conv : Tendsto G_seq atTop (nhds G))
    {a b l ε : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm (G_seq m) a b).toReal * l ≤ 1 - ε) :
    G intervalLeft = G intervalRight ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
        intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖(n : ℂ) ^ 4 * intervalContFourierCoeff (G_seq m) n / intervalSymbol a b n -
        (n : ℂ) ^ 4 * intervalContFourierCoeff G n / intervalSymbol a b n‖ₑ) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖intervalContFourierCoeff (G_seq m) n‖ₑ / ‖intervalSymbol a b n‖ₑ)
      atTop (nhds (⨆ n : ℤ, ‖intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ)) ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖(n : ℂ) ^ 4 * intervalContFourierCoeff (G_seq m) n‖ₑ / ‖intervalSymbol a b n‖ₑ)
      atTop (nhds (⨆ n : ℤ,
        ‖(n : ℂ) ^ 4 * intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol a b n‖ₑ)) ∧
    intervalMultiplierNorm G a b < ⊤ ∧
    2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * l ≤ 1 - ε := by
  have hG_per : G intervalLeft = G intervalRight :=
    intervalLimit_periodic_of_tendsto hGm_per hG_conv
  have hsub := tendsto_intervalMultiplierNorm_sub_of_pos hG_conv ha hb
  simp only [fun m ↦ intervalMultiplierNorm_sub_eq_of_pos (G_seq m) G ha hb] at hsub
  obtain ⟨h530, h531⟩ := tendsto_max_zero hsub
  have h532 := tendsto_iSup_of_enorm_sub
    (fun m n ↦ (enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_pos ha hb n))).symm)
    (fun n ↦ (enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_pos ha hb n))).symm) h530
  have h533 := tendsto_iSup_of_enorm_sub
    (fun m n ↦ (enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_pos ha hb n))).symm)
    (fun n ↦ (enorm_div_eq_div_enorm (Or.inl (intervalSymbol_ne_zero_of_pos ha hb n))).symm) h531
  have hfin : intervalMultiplierNorm G a b < ⊤ :=
    intervalMultiplierNorm_lt_top_of_pos G ha hb
  have hN_conv : Tendsto (fun m : ℕ ↦ intervalMultiplierNorm (G_seq m) a b)
      atTop (nhds (intervalMultiplierNorm G a b)) := by
    simp only [intervalMultiplierNorm_def]
    exact h532.max h533
  have htoReal := (ENNReal.tendsto_toReal hfin.ne).comp hN_conv
  have h534 : 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G a b).toReal * l ≤ 1 - ε :=
    le_of_tendsto ((htoReal.const_mul (2 * Real.sqrt Real.pi)).mul_const l)
      (Eventually.of_forall hsmall)
  exact ⟨hG_per, h530, h531, h532, h533, hfin, h534⟩

/-- Under periodic uniform convergence $G_m \to G$ in $C(I)$ with $a = 0$, $b \ne 0$,
$(G_m, 1)_{L^2(I)} = 0$, and $2\sqrt{\pi} \mathcal{N}_{0,b,m} l \le 1 - \varepsilon$, the limit
$G$ is periodic with zero mean, both multiplier sequences converge in $\ell^\infty(\mathbb{Z})$
together with their norms, and $\mathcal{N}_{0,b} < \infty$ satisfies
$2\sqrt{\pi} \mathcal{N}_{0,b} l \le 1 - \varepsilon$. -/
theorem tendsto_intervalMultiplier_of_zero
    {G_seq : ℕ → C(IntervalI, ℝ)} {G : C(IntervalI, ℝ)}
    (hGm_per : ∀ m : ℕ, G_seq m intervalLeft = G_seq m intervalRight)
    (hG_conv : Tendsto G_seq atTop (nhds G))
    (horth : ∀ m : ℕ, HasIntervalZeroMean (G_seq m))
    {b l ε : ℝ} (hb : b ≠ 0)
    (hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm (G_seq m) 0 b).toReal * l ≤ 1 - ε) :
    G intervalLeft = G intervalRight ∧
    HasIntervalZeroMean G ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖intervalContFourierCoeff (G_seq m) n / intervalSymbol 0 b n -
        intervalContFourierCoeff G n / intervalSymbol 0 b n‖ₑ) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖(n : ℂ) ^ 4 * intervalContFourierCoeff (G_seq m) n / intervalSymbol 0 b n -
        (n : ℂ) ^ 4 * intervalContFourierCoeff G n / intervalSymbol 0 b n‖ₑ) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖intervalContFourierCoeff (G_seq m) n‖ₑ / ‖intervalSymbol 0 b n‖ₑ)
      atTop (nhds (⨆ n : ℤ, ‖intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol 0 b n‖ₑ)) ∧
    Tendsto (fun m : ℕ ↦ ⨆ n : ℤ,
      ‖(n : ℂ) ^ 4 * intervalContFourierCoeff (G_seq m) n‖ₑ / ‖intervalSymbol 0 b n‖ₑ)
      atTop (nhds (⨆ n : ℤ,
        ‖(n : ℂ) ^ 4 * intervalContFourierCoeff G n‖ₑ / ‖intervalSymbol 0 b n‖ₑ)) ∧
    intervalMultiplierNorm G 0 b < ⊤ ∧
    2 * Real.sqrt Real.pi * (intervalMultiplierNorm G 0 b).toReal * l ≤ 1 - ε := by
  have hG_per : G intervalLeft = G intervalRight :=
    intervalLimit_periodic_of_tendsto hGm_per hG_conv
  have hG_orth : HasIntervalZeroMean G :=
    hasIntervalZeroMean_of_tendsto horth hG_conv
  have hGm0 : ∀ m : ℕ, intervalContFourierCoeff (G_seq m) 0 = 0 := fun m ↦
    (intervalContFourierCoeff_zero_eq_zero_iff (G_seq m)).mpr (horth m)
  have hG0 : intervalContFourierCoeff G 0 = 0 :=
    (intervalContFourierCoeff_zero_eq_zero_iff G).mpr hG_orth
  have hsub := tendsto_intervalMultiplierNorm_sub_of_zero hG_conv horth hb
  simp only [fun m ↦ intervalMultiplierNorm_sub_eq_of_zero (horth m) hG_orth hb] at hsub
  obtain ⟨h530, h531⟩ := tendsto_max_zero hsub
  have hor_coeff (H : C(IntervalI, ℝ)) (hH0 : intervalContFourierCoeff H 0 = 0) (n : ℤ) :
      (intervalSymbol 0 b n ≠ 0 ∨ intervalContFourierCoeff H n = 0) ∧
      (intervalSymbol 0 b n ≠ 0 ∨ (n : ℂ) ^ 4 * intervalContFourierCoeff H n = 0) := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨Or.inr hH0, Or.inr (mul_eq_zero_of_right _ hH0)⟩
    · have hlam := intervalSymbol_ne_zero_of_ne_zero 0 hb hn
      exact ⟨Or.inl hlam, Or.inl hlam⟩
  have h532 := tendsto_iSup_of_enorm_sub
    (fun m n ↦ (enorm_div_eq_div_enorm (hor_coeff (G_seq m) (hGm0 m) n).1).symm)
    (fun n ↦ (enorm_div_eq_div_enorm (hor_coeff G hG0 n).1).symm) h530
  have h533 := tendsto_iSup_of_enorm_sub
    (fun m n ↦ (enorm_div_eq_div_enorm (hor_coeff (G_seq m) (hGm0 m) n).2).symm)
    (fun n ↦ (enorm_div_eq_div_enorm (hor_coeff G hG0 n).2).symm) h531
  have hfin : intervalMultiplierNorm G 0 b < ⊤ :=
    (intervalMultiplierNorm_zero_lt_top_iff G hb).mpr hG_orth
  have hN_conv : Tendsto (fun m : ℕ ↦ intervalMultiplierNorm (G_seq m) 0 b)
      atTop (nhds (intervalMultiplierNorm G 0 b)) := by
    simp only [intervalMultiplierNorm_def]
    exact h532.max h533
  have htoReal := (ENNReal.tendsto_toReal hfin.ne).comp hN_conv
  have h534 : 2 * Real.sqrt Real.pi * (intervalMultiplierNorm G 0 b).toReal * l ≤ 1 - ε :=
    le_of_tendsto ((htoReal.const_mul (2 * Real.sqrt Real.pi)).mul_const l)
      (Eventually.of_forall hsmall)
  exact ⟨hG_per, hG_orth, h530, h531, h532, h533, hfin, h534⟩

end Papers.arxiv_2509_11515
