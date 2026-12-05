module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.Characterization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Generalized Bernardi–Libera–Livingston Integral Operator (Theorem 6)

This module formalizes the generalized Bernardi–Libera–Livingston integral operator
$\mathfrak{F}_c$ and Theorem 6 from Section 2 of Altınkaya and Yalçın, *On the inclusion
properties for harmonic error functions* (`arXiv:2510.20710`):

* The branch-cut-free radial integral operator
  `bernardiOp c f z = (c + 1) ∫ u in 0..1, u ^ (c - 1) * f (u * z)` for real $c \ge 0$,
  together with its exact complex path-integral identity
  $\frac{1+c}{z^c} \int_0^z t^{c-1} f(t)\,dt$ for $c \in \mathbb{N}$ ($c \ge 1$) and $z \neq 0$.
* Term-by-term Maclaurin integration on the open unit disk $\mathbb{U} = \mathrm{ball}\ 0\ 1$,
  establishing analyticity, preservation of $\mathcal{A}$ and $\mathcal{H}$, the exact
  coefficient multiplier formulas $a_n \mapsto \frac{c+1}{c+n} a_n$ and
  $b_n \mapsto \frac{c+1}{c+n} b_n$ for $n \ge 1$, and preservation of the alternating-sign form.
* Theorem 6: closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under
  $\mathfrak{F}_c$ for every $c \ge 0$, together with the named specializations to the Bernardi
  operator ($c \in \mathbb{N}$) and the Libera–Livingston operator ($c = 1$).

## Main declarations

* `Papers.arxiv_2510_20710.bernardiOp`: the generalized Bernardi–Libera–Livingston integral
  operator $\mathfrak{F}_c$.
* `Papers.arxiv_2510_20710.bernardiOp_eq_path_integral`: agreement with the complex radial
  path integral $\frac{1+c}{z^c} \int_0^z t^{c-1} f(t)\,dt$ for $c \in \mathbb{N}$, $c \ge 1$.
* `Papers.arxiv_2510_20710.hasSum_bernardiOp_of_differentiableOn`: Maclaurin series expansion
  of `bernardiOp c h` on $\mathbb{U}$.
* `Papers.arxiv_2510_20710.IsInClassH.bernardiOp`,
  `Papers.arxiv_2510_20710.IsInClassH.harmonicCoeffA_bernardiOp`,
  `Papers.arxiv_2510_20710.IsInClassH.harmonicCoeffB_bernardiOp`,
  `Papers.arxiv_2510_20710.HasAlternatingForm.bernardiOp`: preservation of $\mathcal{H}$,
  harmonic Taylor coefficients, and alternating-sign form under $\mathfrak{F}_c$.
* `Papers.arxiv_2510_20710.IsInClassESHBar.bernardiOp`,
  `Papers.arxiv_2510_20710.IsInClassESHBar.bernardiOp_nat`,
  `Papers.arxiv_2510_20710.IsInClassESHBar.liberaLivingstonOp`: Theorem 6 and its Bernardi and
  Libera–Livingston corollaries.

## Source correspondence

Corresponds to equation `(\ref{O})` and Theorem 6 (lines 512–566) of `SA_SY_2023_Harmonik.tex`
(`arXiv:2510.20710`).

## Formalization Notes

None for the statement of Theorem 6, which holds unconditionally for all
$k, \lambda \in \mathbb{N}$, $0 \le \gamma < 1$, and $c \ge 0$ under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

/-! ### Definition and path-integral identity for $\mathfrak{F}_c$ -/

section Definition

/-- The generalized Bernardi–Libera–Livingston integral operator $\mathfrak{F}_c$ in its
branch-cut-free radial integral representation
$\mathfrak{F}_c(f)(z) = (c + 1) \int_0^1 u^{c - 1} f(u z)\,du$. -/
def bernardiOp (c : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((c + 1 : ℝ) : ℂ) *
    ∫ u in (0 : ℝ)..1, (((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * f ((u : ℂ) * z)

/-- Unfolding definition of `bernardiOp`. -/
theorem bernardiOp_def (c : ℝ) (f : ℂ → ℂ) :
    bernardiOp c f = fun z : ℂ ↦
      ((c + 1 : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1, (((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * f ((u : ℂ) * z) := by rfl

/-- Pointwise evaluation of `bernardiOp`. -/
theorem bernardiOp_apply (c : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    bernardiOp c f z =
      ((c + 1 : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1, (((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * f ((u : ℂ) * z) := by rfl

/-- `bernardiOp c f` vanishes at `0` whenever `f 0 = 0`. -/
theorem bernardiOp_zero (c : ℝ) {f : ℂ → ℂ} (hf0 : f 0 = 0) :
    bernardiOp c f 0 = 0 := by
  rw [bernardiOp_apply]
  simp [hf0]

/-- Agreement of `bernardiOp` with the complex radial path integral
$\frac{1 + c}{z^c} \int_0^z t^{c - 1} f(t)\,dt$ for natural parameters `1 ≤ c` and `z ≠ 0`. -/
theorem bernardiOp_eq_path_integral {c : ℕ} (hc : 1 ≤ c) (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    bernardiOp (c : ℝ) f z =
      ((c + 1 : ℂ) / z ^ c) *
        ∫ u in (0 : ℝ)..1, (((u : ℂ) * z) ^ (c - 1) * f ((u : ℂ) * z)) * z := by
  have hc_sub : (c : ℝ) - 1 = ((c - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hc, Nat.cast_one]
  have hzp : z ^ (c - 1) * z = z ^ c := by
    rw [← pow_succ, Nat.sub_add_cancel hc]
  have hcongr :
      ∫ u in (0 : ℝ)..1, (((u : ℂ) * z) ^ (c - 1) * f ((u : ℂ) * z)) * z =
        ∫ u in (0 : ℝ)..1,
          z ^ c * ((((u : ℝ) ^ ((c : ℝ) - 1) : ℝ) : ℂ) * f ((u : ℂ) * z)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hrpow : (u : ℝ) ^ ((c : ℝ) - 1) = u ^ (c - 1) := by
      rw [hc_sub, Real.rpow_natCast]
    calc
      (((u : ℂ) * z) ^ (c - 1) * f ((u : ℂ) * z)) * z
          = ((u : ℂ) ^ (c - 1) * z ^ (c - 1) * f ((u : ℂ) * z)) * z := by rw [mul_pow]
      _ = (z ^ (c - 1) * z) * ((u : ℂ) ^ (c - 1) * f ((u : ℂ) * z)) := by ring
      _ = z ^ c * ((((u : ℝ) ^ ((c : ℝ) - 1) : ℝ) : ℂ) * f ((u : ℂ) * z)) := by
            rw [hzp, hrpow, Complex.ofReal_pow]
  have hzc : z ^ c ≠ 0 := pow_ne_zero c hz
  rw [bernardiOp_apply, hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
    div_mul_cancel₀ _ hzc]
  push_cast
  rfl

/-- Positivity of the Bernardi coefficient multiplier `(c + 1) / (c + n)` for `0 ≤ c` and
`1 ≤ n`. -/
theorem bernardiRatio_pos {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    0 < (c + 1) / (c + (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

/-- Upper bound `(c + 1) / (c + n) ≤ 1` for the Bernardi coefficient multiplier when `0 ≤ c` and
`1 ≤ n`. -/
theorem bernardiRatio_le_one {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (c + 1) / (c + (n : ℝ)) ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (div_le_one (by linarith)).mpr (by linarith)

end Definition

/-! ### Term-by-term Maclaurin integration and preservation of $\mathcal{A}$ and $\mathcal{H}$ -/

section AnalyticAndHarmonic

private lemma summable_norm_taylorCoeffZero_mul_pow_succ {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    Summable (fun m : ℕ ↦ ‖Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1)‖) := by
  have hs := (summable_norm_alShaqsiDarusAnalytic 0 0 hh hz).comp_injective (add_left_injective 1)
  refine hs.congr fun m ↦ ?_
  simp [alShaqsiDarusFactor_succ]

private lemma ofReal_mul_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
  calc
    u * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma hasSum_bernardiIntegrand {c : ℝ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    HasSum
      (fun m : ℕ ↦ Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) *
        (((u : ℝ) ^ (c + (m : ℝ)) : ℝ) : ℂ))
      ((((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)) := by
  have hs := Complex.hasSum_taylorCoeffZero_mul_pow hh (ofReal_mul_mem_ball hz hu)
  have hshift := (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ Complex.taylorCoeffZero h n * ((u : ℂ) * z) ^ n) 1).mpr hs
  rw [Finset.sum_range_one, Complex.taylorCoeffZero_zero, hh0, zero_mul, sub_zero] at hshift
  refine (hshift.mul_left (((u : ℝ) ^ (c - 1) : ℝ) : ℂ)).congr_fun fun m ↦ ?_
  have hrpow : u ^ (c - 1) * u ^ (m + 1) = u ^ (c + (m : ℝ)) := by
    rw [← Real.rpow_natCast u (m + 1), ← Real.rpow_add hu.1]
    congr 1
    push_cast
    ring
  rw [mul_pow, ← Complex.ofReal_pow]
  symm
  calc
    (((u : ℝ) ^ (c - 1) : ℝ) : ℂ) *
        (Complex.taylorCoeffZero h (m + 1) * (((u ^ (m + 1) : ℝ) : ℂ) * z ^ (m + 1)))
        = Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) *
            (((u ^ (c - 1) * u ^ (m + 1) : ℝ) : ℂ)) := by push_cast; ring
    _ = Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) *
          (((u : ℝ) ^ (c + (m : ℝ)) : ℝ) : ℂ) := by rw [hrpow]

private lemma intervalIntegrable_bernardiIntegrand {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    IntervalIntegrable (fun u : ℝ ↦ (((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * h ((u : ℂ) * z))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let M : ℝ := ∑' m : ℕ, ‖Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1)‖
  have hM_int : Integrable (fun _ : ℝ ↦ M) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * h ((u : ℂ) * z))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcont1 : ContinuousOn (fun u : ℝ ↦ (((u : ℝ) ^ (c - 1) : ℝ) : ℂ)) (Set.Ioc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.1.ne')
    have hcont2 : ContinuousOn (fun u : ℝ ↦ h ((u : ℂ) * z)) (Set.Ioc 0 1) :=
      hh.continuousOn.comp
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
        fun _ hu ↦ ofReal_mul_mem_ball hz hu
    exact (hcont1.mul hcont2).aestronglyMeasurable measurableSet_Ioc
  have hsumm := summable_norm_taylorCoeffZero_mul_pow_succ hh hz
  refine hM_int.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun u hu ↦ ?_
  have hsum_u := hasSum_bernardiIntegrand (c := c) hh hh0 hz hu
  have hle_m : ∀ m : ℕ,
      ‖Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) *
          (((u : ℝ) ^ (c + (m : ℝ)) : ℝ) : ℂ)‖ ≤
        ‖Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1)‖ := by
    intro m
    have hexp : 0 ≤ c + (m : ℝ) := by positivity
    have hrpow_nn : 0 ≤ u ^ (c + (m : ℝ)) := Real.rpow_nonneg hu.1.le _
    have hrpow_le : u ^ (c + (m : ℝ)) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hexp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpow_nn]
    exact mul_le_of_le_one_right (norm_nonneg _) hrpow_le
  have hsumm_u : Summable (fun m : ℕ ↦
      ‖Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) *
        (((u : ℝ) ^ (c + (m : ℝ)) : ℝ) : ℂ)‖) :=
    hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_m
  rw [← hsum_u.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm_u).trans (hsumm_u.tsum_le_tsum hle_m hsumm)

/-- Term-by-term Maclaurin series expansion of `bernardiOp c h z` for any analytic function `h`
on the open unit disk with `h 0 = 0` and real parameter `0 ≤ c`. -/
theorem hasSum_bernardiOp_of_differentiableOn {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasSum
      (fun m : ℕ ↦
        (((c + 1) / (c + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1))
      (bernardiOp c h z) := by
  let F : ℕ → ℝ → ℂ := fun m u ↦
    Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) * (((u : ℝ) ^ (c + (m : ℝ)) : ℝ) : ℂ)
  let bound : ℕ → ℝ → ℝ := fun m _ ↦ ‖Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1)‖
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    intro m
    have hcont : ContinuousOn (F m) (Set.uIoc (0 : ℝ) 1) := by
      rw [Set.uIoc_of_le zero_le_one]
      exact continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.1.ne'))
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ m : ℕ, ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → ‖F m u‖ ≤ bound m u := by
    intro m
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hexp : 0 ≤ c + (m : ℝ) := by positivity
    have hrpow_nn : 0 ≤ u ^ (c + (m : ℝ)) := Real.rpow_nonneg hu.1.le _
    have hrpow_le : u ^ (c + (m : ℝ)) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hexp
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpow_nn]
    exact mul_le_of_le_one_right (norm_nonneg _) hrpow_le
  have hbound_summ : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → Summable (fun m : ℕ ↦ bound m u) :=
    Filter.Eventually.of_forall fun _ _ ↦ summable_norm_taylorCoeffZero_mul_pow_succ hh hz
  have hbound_int : IntervalIntegrable (fun u : ℝ ↦ ∑' m : ℕ, bound m u) volume 0 1 := by
    dsimp only [bound]
    exact intervalIntegrable_const
  have hlim : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun m : ℕ ↦ F m u) ((((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * h ((u : ℂ) * z)) := by
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact hasSum_bernardiIntegrand (c := c) hh hh0 hz hu
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound hbound_summ hbound_int hlim
  rw [bernardiOp_apply]
  refine (hsum_int.mul_left ((c + 1 : ℝ) : ℂ)).congr_fun fun m ↦ ?_
  have hint : ∫ u in (0 : ℝ)..1, (u : ℝ) ^ (c + (m : ℝ)) = 1 / (c + ((m + 1 : ℕ) : ℝ)) := by
    have hgt : (-1 : ℝ) < c + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [integral_rpow (Or.inl hgt)]
    have hpos : (0 : ℝ) < c + (m : ℝ) + 1 := by linarith
    rw [Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
    congr 1
    push_cast
    ring
  symm
  calc
    ((c + 1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, F m u
        = ((c + 1 : ℝ) : ℂ) *
            (Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) *
              ∫ u in (0 : ℝ)..1, (((u : ℝ) ^ (c + (m : ℝ)) : ℝ) : ℂ)) := by
          dsimp only [F]
          rw [intervalIntegral.integral_const_mul]
    _ = ((c + 1 : ℝ) : ℂ) *
          (Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) *
            ((∫ u in (0 : ℝ)..1, (u : ℝ) ^ (c + (m : ℝ)) : ℝ) : ℂ)) := by
          rw [intervalIntegral.integral_ofReal]
    _ = (((c + 1) / (c + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.taylorCoeffZero h (m + 1) * z ^ (m + 1) := by
          rw [hint]
          push_cast
          ring

/-- `tsum` Maclaurin series representation of `bernardiOp c h z` on the open unit disk. -/
theorem bernardiOp_eq_tsum_of_differentiableOn {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    bernardiOp c h z =
      ∑' n : ℕ,
        (if n = 0 then 0 else (((c + 1) / (c + (n : ℝ)) : ℝ) : ℂ)) *
          Complex.taylorCoeffZero h n * z ^ n := by
  let g : ℕ → ℂ := fun n ↦
    (if n = 0 then 0 else (((c + 1) / (c + (n : ℝ)) : ℝ) : ℂ)) *
      Complex.taylorCoeffZero h n * z ^ n
  have hshift : HasSum (fun m : ℕ ↦ g (m + 1)) (bernardiOp c h z) := by
    refine (hasSum_bernardiOp_of_differentiableOn hc hh hh0 hz).congr_fun fun m ↦ ?_
    simp [g]
  have hfull : HasSum g (bernardiOp c h z) := by
    rw [← hasSum_nat_add_iff' (f := g) 1]
    simpa [g] using hshift
  exact hfull.tsum_eq.symm

/-- Formal power series of `bernardiOp c h` on the open unit disk when `0 ≤ c` and `h 0 = 0`. -/
theorem hasFPowerSeriesOnBall_bernardiOp {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0) :
    HasFPowerSeriesOnBall (bernardiOp c h)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦
          (if n = 0 then 0 else (((c + 1) / (c + (n : ℝ)) : ℝ) : ℂ)) *
            Complex.taylorCoeffZero h n))
      0 1 := by
  let b : ℕ → ℂ := fun n ↦
    (if n = 0 then 0 else (((c + 1) / (c + (n : ℝ)) : ℝ) : ℂ)) *
      Complex.taylorCoeffZero h n
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ b).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have hsumm_norm : Summable (fun n : ℕ ↦ ‖b n * ((ρ : ℝ) : ℂ) ^ n‖) := by
      have hshift : Summable (fun m : ℕ ↦ ‖b (m + 1) * ((ρ : ℝ) : ℂ) ^ (m + 1)‖) := by
        refine (summable_norm_taylorCoeffZero_mul_pow_succ hh hmem).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun m ↦ ?_
        have hpos := bernardiRatio_pos hc (Nat.succ_pos m)
        have hle := bernardiRatio_le_one hc (Nat.succ_pos m)
        dsimp only [b]
        rw [ite_eq_right (Nat.succ_ne_zero m), mul_assoc, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hpos.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hle
      exact (summable_nat_add_iff 1).mp hshift
    have hlim : Tendsto (fun n : ℕ ↦ ‖b n‖ * (ρ : ℝ) ^ n) atTop (𝓝 0) := by
      refine hsumm_norm.tendsto_atTop_zero.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hmemC := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
    simpa [Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))] using hmemC
  refine (((FormalMultilinearSeries.ofScalars ℂ b).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z hz ↦ ?_
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    have hball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
      simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
    rwa [← hball]
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) b z = bernardiOp c h z
  rw [FormalMultilinearSeries.ofScalars_sum_eq,
    bernardiOp_eq_tsum_of_differentiableOn hc hh hh0 hz_ball]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul]

/-- `bernardiOp c h` is complex analytic on the open unit disk when `0 ≤ c` and `h 0 = 0`. -/
theorem analyticOnNhd_bernardiOp {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0) :
    AnalyticOnNhd ℂ (bernardiOp c h) (Metric.ball 0 1) := by
  have hball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  rw [← hball]
  exact (hasFPowerSeriesOnBall_bernardiOp hc hh hh0).analyticOnNhd

/-- `bernardiOp c h` is complex differentiable on the open unit disk when `0 ≤ c` and
`h 0 = 0`. -/
theorem differentiableOn_bernardiOp {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0) :
    DifferentiableOn ℂ (bernardiOp c h) (Metric.ball 0 1) :=
  (analyticOnNhd_bernardiOp hc hh hh0).differentiableOn

/-- Maclaurin coefficients of `bernardiOp c h` at `0` for every index `1 ≤ n`. -/
theorem taylorCoeffZero_bernardiOp {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeffZero (bernardiOp c h) n =
      (((c + 1) / (c + (n : ℝ)) : ℝ) : ℂ) * Complex.taylorCoeffZero h n := by
  let b : ℕ → ℂ := fun m ↦
    (if m = 0 then 0 else (((c + 1) / (c + (m : ℝ)) : ℝ) : ℂ)) *
      Complex.taylorCoeffZero h m
  have hcoeff : Complex.taylorCoeffZero (bernardiOp c h) n = b n := by
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := bernardiOp c h) (a := b)
      (fun z hz ↦ ?_) n
    rw [← hasSum_nat_add_iff' (f := fun m ↦ b m * z ^ m) 1]
    have hshift : HasSum (fun m : ℕ ↦ b (m + 1) * z ^ (m + 1)) (bernardiOp c h z) := by
      refine (hasSum_bernardiOp_of_differentiableOn hc hh hh0 hz).congr_fun fun m ↦ ?_
      simp [b]
    simpa [b] using hshift
  rw [hcoeff]
  dsimp only [b]
  rw [ite_eq_right (Nat.one_le_iff_ne_zero.mp hn)]

/-- `bernardiOp c` preserves the normalized analytic class $\mathcal{A}$ for `0 ≤ c`. -/
theorem isNormalizedAnalytic_bernardiOp {c : ℝ} (hc : 0 ≤ c) {h : ℂ → ℂ}
    (hh : Complex.IsNormalizedAnalytic h) :
    Complex.IsNormalizedAnalytic (bernardiOp c h) := by
  refine Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_bernardiOp hc hh.differentiableOn hh.map_zero,
      bernardiOp_zero c hh.map_zero, ?_⟩
  have h1 := taylorCoeffZero_bernardiOp hc hh.differentiableOn hh.map_zero (le_refl 1)
  have hne : c + 1 ≠ 0 := by linarith
  rw [Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_one, hh.deriv_zero,
    Nat.cast_one, div_self hne, Complex.ofReal_one, mul_one] at h1
  exact h1

/-- Decomposition of `bernardiOp c f` on the open unit disk into its analytic and conjugate
co-analytic parts for `f ∈ IsInClassH` and `0 ≤ c`. -/
theorem IsInClassH.bernardiOp_eqOn {c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ} (hf : IsInClassH f) :
    Set.EqOn (arxiv_2510_20710.bernardiOp c f)
      (fun z ↦ arxiv_2510_20710.bernardiOp c (analyticPart f) z +
        starRingEnd ℂ (arxiv_2510_20710.bernardiOp c (coanalyticPart f) z))
      (Metric.ball 0 1) := by
  intro z hz
  have hh := hf.isNormalizedAnalytic_analyticPart
  have hg := hf.differentiableOn_coanalyticPart
  have hg0 := hf.coanalyticPart_zero
  have hi_h := intervalIntegrable_bernardiIntegrand hc hh.differentiableOn hh.map_zero hz
  have hi_g := intervalIntegrable_bernardiIntegrand hc hg hg0 hz
  have hi_g_conj : IntervalIntegrable
      (fun u : ℝ ↦ starRingEnd ℂ ((((u : ℝ) ^ (c - 1) : ℝ) : ℂ) *
        coanalyticPart f ((u : ℂ) * z)))
      volume 0 1 := by
    rw [intervalIntegrable_iff] at hi_g ⊢
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hi_g
  have hcongr :
      ∫ u in (0 : ℝ)..1, (((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * f ((u : ℂ) * z) =
        ∫ u in (0 : ℝ)..1,
          ((((u : ℝ) ^ (c - 1) : ℝ) : ℂ) * analyticPart f ((u : ℂ) * z) +
            starRingEnd ℂ ((((u : ℝ) ^ (c - 1) : ℝ) : ℂ) *
              coanalyticPart f ((u : ℂ) * z))) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [hf.eqOn_analyticPart_add_conj (ofReal_mul_mem_ball hz hu), mul_add, map_mul,
      Complex.conj_ofReal]
  dsimp only
  rw [bernardiOp_apply, bernardiOp_apply, bernardiOp_apply, hcongr,
    intervalIntegral.integral_add hi_h hi_g_conj, intervalIntegral.intervalIntegral_conj,
    mul_add, map_mul, Complex.conj_ofReal]

/-- The integral operator `bernardiOp c` preserves the harmonic class $\mathcal{H}$ for
`0 ≤ c`. -/
theorem IsInClassH.bernardiOp {c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ} (hf : IsInClassH f) :
    IsInClassH (arxiv_2510_20710.bernardiOp c f) :=
  ⟨arxiv_2510_20710.bernardiOp c (analyticPart f),
    arxiv_2510_20710.bernardiOp c (coanalyticPart f),
    isNormalizedAnalytic_bernardiOp hc hf.isNormalizedAnalytic_analyticPart,
    differentiableOn_bernardiOp hc hf.differentiableOn_coanalyticPart hf.coanalyticPart_zero,
    bernardiOp_zero c hf.coanalyticPart_zero, hf.bernardiOp_eqOn hc⟩

/-- Analytic Taylor coefficients of `bernardiOp c f` for `f ∈ IsInClassH`, `0 ≤ c`, and
`1 ≤ n`. -/
theorem IsInClassH.harmonicCoeffA_bernardiOp {c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ} (hf : IsInClassH f)
    {n : ℕ} (hn : 1 ≤ n) :
    harmonicCoeffA (arxiv_2510_20710.bernardiOp c f) n =
      (((c + 1) / (c + (n : ℝ)) : ℝ) : ℂ) * harmonicCoeffA f n := by
  rw [harmonicCoeffA_eq_of_eqOn
      (isNormalizedAnalytic_bernardiOp hc hf.isNormalizedAnalytic_analyticPart)
      (differentiableOn_bernardiOp hc hf.differentiableOn_coanalyticPart hf.coanalyticPart_zero)
      (bernardiOp_zero c hf.coanalyticPart_zero) (hf.bernardiOp_eqOn hc) n,
    taylorCoeffZero_bernardiOp hc hf.isNormalizedAnalytic_analyticPart.differentiableOn
      hf.isNormalizedAnalytic_analyticPart.map_zero hn,
    harmonicCoeffA_def]

/-- Co-analytic Taylor coefficients of `bernardiOp c f` for `f ∈ IsInClassH`, `0 ≤ c`, and
`1 ≤ n`. -/
theorem IsInClassH.harmonicCoeffB_bernardiOp {c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ} (hf : IsInClassH f)
    {n : ℕ} (hn : 1 ≤ n) :
    harmonicCoeffB (arxiv_2510_20710.bernardiOp c f) n =
      (((c + 1) / (c + (n : ℝ)) : ℝ) : ℂ) * harmonicCoeffB f n := by
  rw [harmonicCoeffB_eq_of_eqOn
      (isNormalizedAnalytic_bernardiOp hc hf.isNormalizedAnalytic_analyticPart)
      (differentiableOn_bernardiOp hc hf.differentiableOn_coanalyticPart hf.coanalyticPart_zero)
      (bernardiOp_zero c hf.coanalyticPart_zero) (hf.bernardiOp_eqOn hc) n,
    taylorCoeffZero_bernardiOp hc hf.differentiableOn_coanalyticPart hf.coanalyticPart_zero hn,
    harmonicCoeffB_def]

/-- The integral operator `bernardiOp c` preserves the alternating-sign form for `0 ≤ c`. -/
theorem HasAlternatingForm.bernardiOp {c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (halt : HasAlternatingForm f) :
    HasAlternatingForm (arxiv_2510_20710.bernardiOp c f) := by
  have hf := halt.1
  refine ⟨hf.bernardiOp hc, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hn : 1 ≤ m + 2 := by omega
    have hpos := bernardiRatio_pos hc hn
    rw [hf.harmonicCoeffA_bernardiOp hc hn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    conv_lhs => rw [halt.2.1 m]
    push_cast
    ring
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hpos := bernardiRatio_pos hc hn
    rw [hf.harmonicCoeffB_bernardiOp hc hn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    conv_lhs => rw [halt.2.2 m]
    push_cast
    ring

end AnalyticAndHarmonic

/-! ### Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under
$\mathfrak{F}_c$ (Theorem 6) -/

section Closure

/-- Termwise contraction of the weighted coefficient summand under `bernardiOp c` for
`0 ≤ γ < 1`, `0 ≤ c`, and `f ∈ IsInClassH`. -/
theorem IsInClassH.coeffTerm_bernardiOp_le {k lam : ℕ} {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : 0 ≤ c) {f : ℂ → ℂ} (hf : IsInClassH f) (n : ℕ) :
    coeffTerm k lam γ (arxiv_2510_20710.bernardiOp c f) n ≤ coeffTerm k lam γ f n := by
  rcases n with _ | m
  · simp
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hpos := bernardiRatio_pos hc hn
    have hle := bernardiRatio_le_one hc hn
    have hA :
        ‖harmonicCoeffA (arxiv_2510_20710.bernardiOp c f) (m + 1)‖ ≤
          ‖harmonicCoeffA f (m + 1)‖ := by
      rw [hf.harmonicCoeffA_bernardiOp hc hn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    have hB :
        ‖harmonicCoeffB (arxiv_2510_20710.bernardiOp c f) (m + 1)‖ ≤
          ‖harmonicCoeffB f (m + 1)‖ := by
      rw [hf.harmonicCoeffB_bernardiOp hc hn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    rw [coeffTerm_def, coeffTerm_def]
    have hwA := coeffWeightA_nonneg k lam hγ1 (m + 1)
    have hwB := coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)
    gcongr

/-- Preservation of the weighted coefficient sum bound `CoeffSumLeTwo` under `bernardiOp c` for
`0 ≤ γ < 1`, `0 ≤ c`, and `f ∈ IsInClassH`. -/
theorem IsInClassH.coeffSumLeTwo_bernardiOp {k lam : ℕ} {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : 0 ≤ c) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hsum : CoeffSumLeTwo k lam γ f) :
    CoeffSumLeTwo k lam γ (arxiv_2510_20710.bernardiOp c f) := by
  obtain ⟨hsumm, hle_two⟩ := coeffSumLeTwo_iff.mp hsum
  have hle := hf.coeffTerm_bernardiOp_le (k := k) (lam := lam) hγ0 hγ1 hc
  have hsummF : Summable (coeffTerm k lam γ (arxiv_2510_20710.bernardiOp c f)) :=
    hsumm.of_nonneg_of_le (coeffTerm_nonneg k lam hγ0 hγ1 _) hle
  exact coeffSumLeTwo_iff.mpr ⟨hsummF, (hsummF.tsum_le_tsum hle hsumm).trans hle_two⟩

/-- Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under the generalized
Bernardi–Libera–Livingston integral operator $\mathfrak{F}_c$ for every $c \ge 0$. -/
theorem IsInClassESHBar.bernardiOp {k lam : ℕ} {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsInClassESHBar k lam γ f) :
    IsInClassESHBar k lam γ (arxiv_2510_20710.bernardiOp c f) := by
  have halt : HasAlternatingForm f := hf.1
  have hsum : CoeffSumLeTwo k lam γ f :=
    (isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt).mp hf
  exact (isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 (halt.bernardiOp hc)).mpr
    (halt.1.coeffSumLeTwo_bernardiOp hγ0 hγ1 hc hsum)

/-- Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under the Bernardi
integral operator $\mathfrak{F}_c$ for natural parameters $c \in \mathbb{N}$. -/
theorem IsInClassESHBar.bernardiOp_nat {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : ℕ) {f : ℂ → ℂ}
    (hf : IsInClassESHBar k lam γ f) :
    IsInClassESHBar k lam γ (arxiv_2510_20710.bernardiOp (c : ℝ) f) :=
  hf.bernardiOp hγ0 hγ1 (Nat.cast_nonneg c)

/-- Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under the
Libera–Livingston integral operator $\mathfrak{F}_1$. -/
theorem IsInClassESHBar.liberaLivingstonOp {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ}
    (hf : IsInClassESHBar k lam γ f) :
    IsInClassESHBar k lam γ (arxiv_2510_20710.bernardiOp 1 f) :=
  hf.bernardiOp hγ0 hγ1 zero_le_one

end Closure

end Papers.arxiv_2510_20710
