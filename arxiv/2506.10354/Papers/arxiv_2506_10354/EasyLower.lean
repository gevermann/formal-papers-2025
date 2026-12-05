module

public import Papers.arxiv_2506_10354.Basic
public import Papers.arxiv_2506_10354.Variational
import PaperLib.Probability.Distributions.BinomialMedian
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Easy-Regime MLE Suboptimality Lower Bound (`lem:small-ball` and `prop:suboptimality-of-erm-easy`)

Establishes the single-coordinate suboptimality lower bound for the Euclidean projection MLE over
the unit $\ell_p$ ball $\mathsf{B}_p^d$ in the high-noise regime $p \in [\underline{p}(d), 2]$,
$\sigma \ge 10 / (\sqrt{q} d^{1/q})$, $d \ge 45$ (`prop:suboptimality-of-erm-easy`), together with
the Gaussian $\ell_r$-norm small-ball lower bound (`lem:small-ball`).

## Main declarations

- `Papers.«arxiv-2506.10354».small_ball_lpNorm_lower` (Lemma `lem:small-ball`):
  $\mathbb{P}_{\xi \sim \mathsf{N}(0, I_D)}\{\|\xi\|_r \ge (32\mathrm{e})^{-1/2}\sqrt{r} D^{1/r}\}
  \ge 1/2$ for $D \ge 44$ and $r \in [2, 2 \log D]$.
- `Papers.«arxiv-2506.10354».estimatorRisk_mleProj_unitLpBall_single_ge`:
  $\mathcal{R}(\Pi_{\mathsf{B}_p^d}; e_0, \sigma) \ge 1/16$ in the regime of
  Proposition `prop:suboptimality-of-erm-easy`.
- `Papers.«arxiv-2506.10354».mleRisk_unitLpBall_ge_of_lowerP_le` and
  `Papers.«arxiv-2506.10354».mleRisk_unitLpBall_toReal_ge_of_lowerP_le`
  (Proposition `prop:suboptimality-of-erm-easy`):
  $\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \ge 1/16$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`), Section 2.2
(`prop:suboptimality-of-erm-easy`) and Section 4.3 (`sec:proof-prop-easy`, `lem:small-ball`,
`sec:small-ball-proof`). Intermediate quantile/variance slips in `sec:small-ball-proof` and a
dropped factor of $2$ in `2 / \sigma` in `main.tex:1570` are bypassed by pairing the
Birnbaum–Komatsu Gaussian tail lower bound (`two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ`)
with the Kaas–Buhrman binomial median bound (`one_half_lt_binomial_real_Ici_floor`) at threshold
$t = \sqrt{r} / 2$, which yields the sharper small-ball constant $(8\mathrm{e})^{-1/2}$ and
recovers the exact $1/16$ risk bound without modifying the statement constants.
-/

open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_10354

open Convex (lpNorm lpNorm_add_le lpNorm_two_eq)

public section

/-! ### Gaussian Coordinate Tail and Lemma `lem:small-ball` -/

private lemma gaussianReal_real_abs_ge {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} = 2 * ProbabilityTheory.gaussianQ t := by
  have hset : {x : ℝ | t ≤ |x|} = Set.Iic (-t) ∪ Set.Ici t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs', or_comm]
  have hdisj : Disjoint (Set.Iic (-t)) (Set.Ici t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iic, Set.mem_Ici] at hx1 hx2
    linarith
  have hno : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hIci_eq : (gaussianReal 0 1).real (Set.Ici t) = (gaussianReal 0 1).real (Set.Ioi t) := by
    refine le_antisymm ?_ (measureReal_mono Set.Ioi_subset_Ici_self)
    rw [← Set.Ioi_union_left]
    refine (measureReal_union_le _ _).trans_eq ?_
    simp [measureReal_def, measure_singleton]
  have hIic_eq :
      (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Iio (-t)) := by
    refine le_antisymm ?_ (measureReal_mono Set.Iio_subset_Iic_self)
    rw [← Set.Iio_union_right]
    refine (measureReal_union_le _ _).trans_eq ?_
    simp [measureReal_def, measure_singleton]
  have hneg : (gaussianReal 0 1).real (Set.Iio (-t)) = (gaussianReal 0 1).real (Set.Ioi t) := by
    have hmap : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi t = Set.Iio (-t) := by
      ext x
      simp
    conv_rhs => rw [← hmap, map_measureReal_apply measurable_neg measurableSet_Ioi, hpre]
  rw [hset, measureReal_union hdisj measurableSet_Ici, hIci_eq, hIic_eq, hneg,
    ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
  ring

private lemma exp_neg_half_le_gaussianReal_abs_ge {r : ℝ} (hr : 2 ≤ r) :
    Real.exp (-r / 2) ≤ (gaussianReal 0 1).real {x : ℝ | Real.sqrt r / 2 ≤ |x|} := by
  set t : ℝ := Real.sqrt r / 2
  have hr_pos : 0 < r := by linarith
  have ht_pos : 0 < t := by positivity
  rw [gaussianReal_real_abs_ge ht_pos]
  have hb := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ t
  have hrad_le : Real.sqrt (t ^ 2 + 4) + t ≤ 2 * Real.sqrt r := by
    have ht2 : t ^ 2 = r / 4 := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt hr_pos.le]
      norm_num
    have hsq_le : t ^ 2 + 4 ≤ (3 / 2 * Real.sqrt r) ^ 2 := by
      rw [ht2, mul_pow, Real.sq_sqrt hr_pos.le]
      linarith
    have hsqrt_le : Real.sqrt (t ^ 2 + 4) ≤ 3 / 2 * Real.sqrt r :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    dsimp only [t]
    linarith
  have hexp_bound : Real.sqrt (2 * Real.pi) * (2 * Real.sqrt r) < 4 * Real.exp (3 * r / 8) := by
    have hseries := Real.sum_le_exp_of_nonneg (x := 3 * r / 8) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hseries
    have hr2 : 2 * r ≤ r ^ 2 := by nlinarith
    have hrhs_lb : 4 + 33 / 16 * r ≤ 4 * Real.exp (3 * r / 8) := by linarith
    have hrhs_sq : 33 * r ≤ (4 + 33 / 16 * r) ^ 2 := by
      nlinarith [sq_nonneg (4 - 33 / 16 * r)]
    have hlhs_sq : (Real.sqrt (2 * Real.pi) * (2 * Real.sqrt r)) ^ 2 < 33 * r := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr_pos.le]
      nlinarith [Real.pi_lt_four]
    have hlt_sq : (Real.sqrt (2 * Real.pi) * (2 * Real.sqrt r)) ^ 2 <
        (4 * Real.exp (3 * r / 8)) ^ 2 := by
      have hsq_mono : (4 + 33 / 16 * r) ^ 2 ≤ (4 * Real.exp (3 * r / 8)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrhs_lb 2
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  have hden_pos : 0 < Real.sqrt (t ^ 2 + 4) + t := by positivity
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpdf : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-r / 8) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt hr_pos.le]
    ring
  have hle_div : Real.exp (-r / 2) ≤ 4 * gaussianPDFReal 0 1 t / (Real.sqrt (t ^ 2 + 4) + t) := by
    rw [hpdf, le_div_iff₀ hden_pos]
    have hexp_split : Real.exp (-r / 2) = Real.exp (-r / 8) * (Real.exp (3 * r / 8))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    have hexp_pos : 0 < Real.exp (-r / 8) := Real.exp_pos _
    have hmul_le : Real.exp (-r / 2) * (Real.sqrt (t ^ 2 + 4) + t) ≤
        Real.exp (-r / 2) * (2 * Real.sqrt r) :=
      mul_le_mul_of_nonneg_left hrad_le (Real.exp_pos _).le
    have hcmp : Real.exp (-r / 2) * (2 * Real.sqrt r) * Real.sqrt (2 * Real.pi) ≤
        4 * Real.exp (-r / 8) := by
      rw [hexp_split]
      have h1 : Real.exp (-r / 8) * (Real.exp (3 * r / 8))⁻¹ * (2 * Real.sqrt r) *
          Real.sqrt (2 * Real.pi) =
          Real.exp (-r / 8) * ((Real.sqrt (2 * Real.pi) * (2 * Real.sqrt r)) *
            (Real.exp (3 * r / 8))⁻¹) := by ring
      have h2 : Real.sqrt (2 * Real.pi) * (2 * Real.sqrt r) * (Real.exp (3 * r / 8))⁻¹ ≤ 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact hexp_bound.le
      calc Real.exp (-r / 8) * (Real.exp (3 * r / 8))⁻¹ * (2 * Real.sqrt r) *
            Real.sqrt (2 * Real.pi)
          = Real.exp (-r / 8) * ((Real.sqrt (2 * Real.pi) * (2 * Real.sqrt r)) *
              (Real.exp (3 * r / 8))⁻¹) := h1
        _ ≤ Real.exp (-r / 8) * 4 := mul_le_mul_of_nonneg_left h2 hexp_pos.le
        _ = 4 * Real.exp (-r / 8) := mul_comm _ _
    calc Real.exp (-r / 2) * (Real.sqrt (t ^ 2 + 4) + t)
        ≤ Real.exp (-r / 2) * (2 * Real.sqrt r) := hmul_le
      _ = (Real.exp (-r / 2) * (2 * Real.sqrt r) * Real.sqrt (2 * Real.pi)) *
            (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [mul_assoc _ (Real.sqrt (2 * Real.pi)), mul_inv_cancel₀ hsp_pos.ne', mul_one]
      _ ≤ (4 * Real.exp (-r / 8)) * (Real.sqrt (2 * Real.pi))⁻¹ :=
          mul_le_mul_of_nonneg_right hcmp (by positivity)
      _ = 4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-r / 8)) := by ring
  have h2hb : 4 * gaussianPDFReal 0 1 t / (Real.sqrt (t ^ 2 + 4) + t) < 2 * gaussianQ t := by
    rw [show 4 * gaussianPDFReal 0 1 t / (Real.sqrt (t ^ 2 + 4) + t) =
      2 * (2 * gaussianPDFReal 0 1 t / (Real.sqrt (t ^ 2 + 4) + t)) by ring]
    linarith
  exact hle_div.trans h2hb.le

private lemma half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  rcases lt_or_ge x 2 with hlt | hge
  · have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
    linarith
  · linarith [Nat.sub_one_lt_floor x]

private lemma small_ball_lpNorm_lower_sharp {D : ℕ} (hD : 1 ≤ D) {r : ℝ} (hr2 : 2 ≤ r)
    (hr_log : r ≤ 2 * Real.log D) :
    (1 / 2 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin D))).real
      {ξ | (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ ≤
        lpNorm (ENNReal.ofReal r) ξ} := by
  have hr_pos : 0 < r := by linarith
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  set t : ℝ := Real.sqrt r / 2
  have ht_pos : 0 < t := by positivity
  let A : Set ℝ := {x : ℝ | t ≤ |x|}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const continuous_abs.measurable
  set u : ℝ := (gaussianReal 0 1).real A
  let uP : unitInterval := ⟨u, measureReal_nonneg, measureReal_le_one⟩
  let μ : Fin D → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let ν : Measure (Fin D → ℝ) := Measure.pi μ
  let f : ℝ → ℕ := A.indicator (1 : ℝ → ℕ)
  have hf_meas : Measurable f := measurable_const.indicator hA_meas
  let X : Fin D → (Fin D → ℝ) → ℕ := fun i x ↦ f (x i)
  have hindep : iIndepFun X ν := iIndepFun_pi (μ := μ) fun _ ↦ hf_meas.aemeasurable
  have hf_law : HasLaw f (bernoulliMeasure (1 : ℕ) 0 uP) (gaussianReal 0 1) :=
    ProbabilityTheory.hasLaw_indicator_one_bernoulliMeasure (P := gaussianReal 0 1)
      hA_meas.nullMeasurableSet
  have hX_law : ∀ i : Fin D, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 uP) ν := fun i ↦
    hf_law.comp (measurePreserving_eval μ i).hasLaw
  have hsum_law : HasLaw (fun x ↦ ∑ i : Fin D, X i x) Bin(D, uP) ν := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      hindep hX_law
  set s : ℕ := ⌊(D : ℝ) * Real.exp (-r / 2)⌋₊
  have hu_ge : Real.exp (-r / 2) ≤ (uP : ℝ) := exp_neg_half_le_gaussianReal_abs_ge hr2
  have hs_le_floor : s ≤ ⌊(D : ℝ) * (uP : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hu_ge hD_pos.le)
  have hbin_gt : (1 / 2 : ℝ) < Bin(D, uP).real (Set.Ici s) :=
    (one_half_lt_binomial_real_Ici_floor D uP).trans_le
      (measureReal_mono (Set.Ici_subset_Ici.mpr hs_le_floor))
  have hν_gt : (1 / 2 : ℝ) < ν.real {x : Fin D → ℝ | s ≤ ∑ i : Fin D, X i x} := by
    have hlaw_eq := hsum_law.measureReal_eq (p := fun k : ℕ ↦ s ≤ k) measurableSet_Ici
    change ν.real {x : Fin D → ℝ | s ≤ ∑ i : Fin D, X i x} = Bin(D, uP).real (Set.Ici s)
      at hlaw_eq
    linarith
  have hDexp_ge_one : 1 ≤ (D : ℝ) * Real.exp (-r / 2) := by
    have hinv_eq : (D : ℝ)⁻¹ = Real.exp (-Real.log (D : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hD_pos]
    have hexp_ge : (D : ℝ)⁻¹ ≤ Real.exp (-r / 2) := by
      rw [hinv_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (1 : ℝ) = (D : ℝ) * (D : ℝ)⁻¹ := (mul_inv_cancel₀ hD_pos.ne').symm
      _ ≤ (D : ℝ) * Real.exp (-r / 2) := mul_le_mul_of_nonneg_left hexp_ge hD_pos.le
  have hs_lb : (D : ℝ) * Real.exp (-r / 2) / 2 ≤ (s : ℝ) :=
    half_le_floor_of_one_le hDexp_ge_one
  have hpt : ∀ x : Fin D → ℝ, s ≤ ∑ i : Fin D, X i x →
      (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ ≤
        lpNorm (ENNReal.ofReal r) (WithLp.toLp 2 x) := fun x hx ↦ by
    let S : Finset (Fin D) := Finset.univ.filter fun i : Fin D ↦ t ≤ |x i|
    have hcard_eq : ∑ i : Fin D, X i x = S.card := by
      have hterm : ∀ i : Fin D, X i x = if t ≤ |x i| then 1 else 0 := fun i ↦ by
        dsimp [X, f]
        rw [Set.indicator_apply]
        simp [A]
      simp_rw [hterm]
      exact (Finset.card_filter (fun i : Fin D ↦ t ≤ |x i|) Finset.univ).symm
    have hs_card : (s : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_eq ▸ hx
    have hsum_ge : (s : ℝ) * t ^ r ≤ ∑ i : Fin D, |(WithLp.toLp 2 x) i| ^ r := by
      calc (s : ℝ) * t ^ r
          ≤ (S.card : ℝ) * t ^ r :=
            mul_le_mul_of_nonneg_right hs_card (Real.rpow_nonneg ht_pos.le _)
        _ = ∑ _i ∈ S, t ^ r := by simp
        _ ≤ ∑ i ∈ S, |(WithLp.toLp 2 x) i| ^ r := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
            exact Real.rpow_le_rpow ht_pos.le hi hr_pos.le
        _ ≤ ∑ i : Fin D, |(WithLp.toLp 2 x) i| ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hnorm_ge : (s : ℝ) ^ r⁻¹ * t ≤ lpNorm (ENNReal.ofReal r) (WithLp.toLp 2 x) := by
      rw [lpNorm_ofReal hr_pos]
      have hpow := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg s)
        (Real.rpow_nonneg ht_pos.le _)) hsum_ge (inv_nonneg.mpr hr_pos.le)
      rwa [Real.mul_rpow (Nat.cast_nonneg s) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, mul_inv_cancel₀ hr_pos.ne', Real.rpow_one] at hpow
    have hs_rpow : ((D : ℝ) * Real.exp (-r / 2) / 2) ^ r⁻¹ ≤ (s : ℝ) ^ r⁻¹ :=
      Real.rpow_le_rpow (by positivity) hs_lb (inv_nonneg.mpr hr_pos.le)
    have hexp_rpow : (Real.exp (-r / 2)) ^ r⁻¹ = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [← Real.exp_mul, show (-r / 2) * r⁻¹ = -(1 / 2) by field_simp [hr_pos.ne'],
        Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp,
        one_mul]
    have htwo_rpow : (Real.sqrt 2)⁻¹ ≤ (2 : ℝ) ^ (-r⁻¹) := by
      have hle_exp : -(1 / 2 : ℝ) ≤ -r⁻¹ := by
        have hinv : r⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hr_pos).mpr (by linarith)
        linarith
      calc (Real.sqrt 2)⁻¹ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg zero_le_two]
        _ ≤ (2 : ℝ) ^ (-r⁻¹) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
    have hsplit : ((D : ℝ) * Real.exp (-r / 2) / 2) ^ r⁻¹ =
        (D : ℝ) ^ r⁻¹ * (Real.exp (-r / 2)) ^ r⁻¹ * (2 : ℝ) ^ (-r⁻¹) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hD_pos.le (Real.exp_pos _).le, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two]
    have hconst : (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ ≤
        ((D : ℝ) * Real.exp (-r / 2) / 2) ^ r⁻¹ * t := by
      rw [hsplit, hexp_rpow]
      have hsqrt8 : Real.sqrt (8 * Real.exp 1) = 2 * Real.sqrt 2 * Real.sqrt (Real.exp 1) := by
        rw [show (8 : ℝ) * Real.exp 1 = (2 ^ 2 * 2) * Real.exp 1 by norm_num,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two]
      have hleft_eq : (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ =
          ((D : ℝ) ^ r⁻¹ * (Real.sqrt (Real.exp 1))⁻¹ * (Real.sqrt 2)⁻¹) * t := by
        rw [hsqrt8]
        dsimp only [t]
        ring
      rw [hleft_eq]
      refine mul_le_mul_of_nonneg_right ?_ ht_pos.le
      exact mul_le_mul_of_nonneg_left htwo_rpow (by positivity)
    exact hconst.trans ((mul_le_mul_of_nonneg_right hs_rpow ht_pos.le).trans hnorm_ge)
  let B : Set (EuclideanSpace ℝ (Fin D)) :=
    {ξ | (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ ≤
      lpNorm (ENNReal.ofReal r) ξ}
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const
      (continuous_lpNorm (ENNReal.ofReal_pos.mpr hr_pos).ne').measurable
  have hstd_eq : (stdGaussian (EuclideanSpace ℝ (Fin D))).real B =
      ν.real ((WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) ⁻¹' B) := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
      map_measureReal_apply (WithLp.measurable_toLp 2 _) hB_meas]
  rw [hstd_eq]
  refine hν_gt.le.trans (measureReal_mono fun x hx ↦ ?_)
  exact hpt x hx

/-- **Lemma `lem:small-ball`**: for $D \ge 44$, $\xi \sim \mathsf{N}(0, I_D)$, and
$r \in [2, 2 \log D]$,
$$\mathbb{P}\!\left\{\|\xi\|_r \ge \frac{1}{\sqrt{32\mathrm{e}}}\,\sqrt{r}\,D^{1/r}\right\}
\ge \frac{1}{2}.$$ -/
theorem small_ball_lpNorm_lower {D : ℕ} (hD : 44 ≤ D) {r : ℝ} (hr2 : 2 ≤ r)
    (hr_log : r ≤ 2 * Real.log D) :
    (1 / 2 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin D))).real
      {ξ | (1 / Real.sqrt (32 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ ≤
        lpNorm (ENNReal.ofReal r) ξ} := by
  have hle : Real.sqrt (8 * Real.exp 1) ≤ Real.sqrt (32 * Real.exp 1) :=
    Real.sqrt_le_sqrt (by linarith [Real.exp_pos 1])
  refine (small_ball_lpNorm_lower_sharp (by omega) hr2 hr_log).trans (measureReal_mono ?_)
  intro ξ hξ
  have hmono : (1 / Real.sqrt (32 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ ≤
      (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt r * (D : ℝ) ^ r⁻¹ := by
    gcongr
  exact hmono.trans hξ

/-! ### Splitting Coordinate $0$ and Tail Coordinates Under `stdGaussian` -/

private lemma measureReal_stdGaussian_succ_inter {D : ℕ}
    {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set (EuclideanSpace ℝ (Fin D))} (hB : MeasurableSet B) :
    (stdGaussian (EuclideanSpace ℝ (Fin (D + 1)))).real
        {ξ | ξ 0 ∈ A ∧ (WithLp.toLp 2 fun j : Fin D ↦ ξ j.succ) ∈ B} =
      (gaussianReal 0 1).real A * (stdGaussian (EuclideanSpace ℝ (Fin D))).real B := by
  let μ₀ : Measure ℝ := gaussianReal 0 1
  let μ : Fin (D + 1) → Measure ℝ := fun _ ↦ μ₀
  let ν : Measure (Fin (D + 1) → ℝ) := Measure.pi μ
  let νD : Measure (Fin D → ℝ) := Measure.pi fun _ ↦ μ₀
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D + 1) ↦ ℝ) 0
  have hmp_e : MeasurePreserving e ν (μ₀.prod νD) :=
    MeasureTheory.measurePreserving_piFinSuccAbove μ 0
  let B' : Set (Fin D → ℝ) := (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) ⁻¹' B
  have hB'_meas : MeasurableSet B' := hB.preimage (WithLp.measurable_toLp 2 _)
  let S : Set (EuclideanSpace ℝ (Fin (D + 1))) :=
    {ξ | ξ 0 ∈ A ∧ (WithLp.toLp 2 fun j : Fin D ↦ ξ j.succ) ∈ B}
  have hS_meas : MeasurableSet S := by
    have h0 : Measurable fun ξ : EuclideanSpace ℝ (Fin (D + 1)) ↦ ξ 0 :=
      (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
    have htail : Measurable fun ξ : EuclideanSpace ℝ (Fin (D + 1)) ↦
        (WithLp.toLp 2 fun j : Fin D ↦ ξ j.succ) :=
      (WithLp.measurable_toLp 2 _).comp
        (Measurable.of_eval fun j ↦ (measurable_pi_apply j.succ).comp (WithLp.measurable_ofLp 2 _))
    exact (hA.preimage h0).inter (hB.preimage htail)
  have hpre : (WithLp.toLp 2 : (Fin (D + 1) → ℝ) → EuclideanSpace ℝ (Fin (D + 1))) ⁻¹' S =
      e ⁻¹' (A ×ˢ B') := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, S, B', e,
      MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    map_measureReal_apply (WithLp.measurable_toLp 2 _) hS_meas, hpre,
    hmp_e.measureReal_preimage (hA.prod hB'_meas).nullMeasurableSet, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← ProbabilityTheory.map_pi_eq_stdGaussian,
    map_measureReal_apply (WithLp.measurable_toLp 2 _) hB]

/-! ### Proposition `prop:suboptimality-of-erm-easy` -/

/-- **Proposition `prop:suboptimality-of-erm-easy`** (single-coordinate lower bound at
$\theta^\star = e_0$): for $d \ge 45$, $p \in [\underline{p}(d), 2]$, and
$\sigma \ge 10 / (\sqrt{q} d^{1/q})$, the MLE MSE at $e_0$ is at least $1 / 16$. -/
theorem estimatorRisk_mleProj_unitLpBall_single_ge {d : ℕ} (hd : 45 ≤ d) {p : ℝ}
    (hp_lo : lowerP d ≤ p) (hp_hi : p ≤ 2) {σ : ℝ}
    (hσ : 10 / (Real.sqrt (holderConjReal p) * (d : ℝ) ^ (holderConjReal p)⁻¹) ≤ σ) :
    ENNReal.ofReal (1 / 16 : ℝ) ≤
      estimatorRisk (mleProj (unitLpBall d (ENNReal.ofReal p)))
        (EuclideanSpace.single ⟨0, by omega⟩ 1) σ := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hD44 : 44 ≤ D := by omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (D.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos D)
  let θStar : EuclideanSpace ℝ (Fin D.succ) := EuclideanSpace.single ⟨0, Nat.succ_pos D⟩ 1
  let Θ : Set (EuclideanSpace ℝ (Fin D.succ)) := unitLpBall D.succ (ENNReal.ofReal p)
  set q : ℝ := holderConjReal p
  have hp1 : 1 < p := lt_of_lt_of_le (one_lt_lowerP (by omega)) hp_lo
  have hp_pos : 0 < p := by linarith
  have hq2 : 2 ≤ q := two_le_holderConjReal hp1 hp_hi
  have hq_pos : 0 < q := by linarith
  have hpq : p ≤ q := hp_hi.trans hq2
  have hq_le_add : q ≤ 2 + Real.log (D.succ : ℝ) :=
    holderConjReal_le_two_add_log (by omega) hp_lo
  have hq_le_log : q ≤ 2 * Real.log (D : ℝ) := by
    have he2_lt : Real.exp 2 < 9 := by
      have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hD_cast : (D.succ : ℝ) = (D : ℝ) + 1 := by push_cast; ring
    have hquad : 9 * (D.succ : ℝ) ≤ (D : ℝ) ^ 2 := by
      rw [hD_cast]
      have hD44r : (44 : ℝ) ≤ D := by exact_mod_cast hD44
      nlinarith
    have hexp_le : Real.exp 2 ≤ (D : ℝ) ^ 2 / (D.succ : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact (mul_le_mul_of_nonneg_right he2_lt.le hd_pos.le).trans hquad
    have hlog_ge : 2 ≤ Real.log ((D : ℝ) ^ 2 / (D.succ : ℝ)) := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hexp_le
    rw [Real.log_div (pow_ne_zero 2 hD_pos.ne') hd_pos.ne', Real.log_pow,
      Nat.cast_ofNat] at hlog_ge
    linarith
  have hσ_pos : 0 < σ :=
    lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr hq_pos)
      (Real.rpow_pos_of_pos hd_pos _))) hσ
  have htwo_div_σ :
      2 / σ ≤ (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt q * (D : ℝ) ^ q⁻¹ := by
    have h1 : 2 / σ ≤ (1 / 5) * Real.sqrt q * (D.succ : ℝ) ^ q⁻¹ := by
      have hmul := div_le_div_of_nonneg_left zero_le_two
        (div_pos (by norm_num : (0 : ℝ) < 10)
          (mul_pos (Real.sqrt_pos.mpr hq_pos) (Real.rpow_pos_of_pos hd_pos _))) hσ
      linarith
    have hratio : (D.succ : ℝ) ^ q⁻¹ / (D : ℝ) ^ q⁻¹ ≤ Real.sqrt (45 / 44) := by
      rw [← Real.div_rpow hd_pos.le hD_pos.le]
      have hle45 : (D.succ : ℝ) / (D : ℝ) ≤ 45 / 44 := by
        have hD44r : (44 : ℝ) ≤ D := by exact_mod_cast hD44
        have hD_cast : (D.succ : ℝ) = (D : ℝ) + 1 := by push_cast; ring
        rw [hD_cast, div_le_div_iff₀ hD_pos (by norm_num)]
        linarith
      have hge1 : 1 ≤ (D.succ : ℝ) / (D : ℝ) := by
        have hD_cast : (D.succ : ℝ) = (D : ℝ) + 1 := by push_cast; ring
        rw [hD_cast, one_le_div hD_pos]
        linarith
      have hqinv_le : q⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hq_pos).mpr (by linarith)
      calc ((D.succ : ℝ) / (D : ℝ)) ^ q⁻¹
          ≤ ((D.succ : ℝ) / (D : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hqinv_le
        _ ≤ (45 / 44 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle45 (by norm_num)
        _ = Real.sqrt (45 / 44) := (Real.sqrt_eq_rpow _).symm
    have hprod_lt : Real.sqrt (8 * Real.exp 1) * Real.sqrt (45 / 44) ≤ 5 := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.exp_one_lt_d9])
    have hcoeff : (1 / 5 : ℝ) * ((D.succ : ℝ) ^ q⁻¹ / (D : ℝ) ^ q⁻¹) ≤
        1 / Real.sqrt (8 * Real.exp 1) := by
      have hden_pos : 0 < Real.sqrt (8 * Real.exp 1) := Real.sqrt_pos.mpr (by positivity)
      calc (1 / 5 : ℝ) * ((D.succ : ℝ) ^ q⁻¹ / (D : ℝ) ^ q⁻¹)
          ≤ (1 / 5 : ℝ) * Real.sqrt (45 / 44) :=
            mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ ≤ 1 / Real.sqrt (8 * Real.exp 1) := by
            rw [div_eq_mul_inv, one_mul, le_div_iff₀ hden_pos]
            linarith
    have h2 : (1 / 5 : ℝ) * Real.sqrt q * (D.succ : ℝ) ^ q⁻¹ ≤
        (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt q * (D : ℝ) ^ q⁻¹ := by
      have hrewrite : (1 / 5 : ℝ) * Real.sqrt q * (D.succ : ℝ) ^ q⁻¹ =
          ((1 / 5 : ℝ) * ((D.succ : ℝ) ^ q⁻¹ / (D : ℝ) ^ q⁻¹)) *
            (Real.sqrt q * (D : ℝ) ^ q⁻¹) := by
        field_simp [(Real.rpow_pos_of_pos hD_pos q⁻¹).ne']
      rw [hrewrite, mul_assoc (1 / Real.sqrt (8 * Real.exp 1))]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    exact h1.trans h2
  let tail : EuclideanSpace ℝ (Fin D.succ) → EuclideanSpace ℝ (Fin D) :=
    fun ξ ↦ WithLp.toLp 2 fun j : Fin D ↦ ξ j.succ
  let T : ℝ := (1 / Real.sqrt (8 * Real.exp 1)) * Real.sqrt q * (D : ℝ) ^ q⁻¹
  let E : Set (EuclideanSpace ℝ (Fin D.succ)) :=
    {ξ | ξ 0 ≤ 0 ∧ T ≤ lpNorm (ENNReal.ofReal q) (tail ξ)}
  have hE_prob : (1 / 4 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin D.succ))).real E := by
    let A : Set ℝ := Set.Iic 0
    let B : Set (EuclideanSpace ℝ (Fin D)) := {ζ | T ≤ lpNorm (ENNReal.ofReal q) ζ}
    have hB_meas : MeasurableSet B :=
      measurableSet_le measurable_const
        (continuous_lpNorm (ENNReal.ofReal_pos.mpr hq_pos).ne').measurable
    have hsplit : (stdGaussian (EuclideanSpace ℝ (Fin D.succ))).real E =
        (gaussianReal 0 1).real A * (stdGaussian (EuclideanSpace ℝ (Fin D))).real B :=
      measureReal_stdGaussian_succ_inter measurableSet_Iic hB_meas
    have hA_eq : (gaussianReal 0 1).real A = 1 / 2 := by
      rw [show A = Set.Iic 0 from rfl, ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    have hB_ge : (1 / 2 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin D))).real B :=
      small_ball_lpNorm_lower_sharp (by omega) hq2 hq_le_log
    rw [hsplit, hA_eq]
    nlinarith
  have hE_pw : ∀ ξ ∈ E, (1 / 4 : ℝ) ≤ ‖mleProj Θ (θStar + σ • ξ) - θStar‖ ^ 2 := fun ξ hξ ↦ by
    rcases hξ with ⟨hξ0, hξ_tail⟩
    set y : EuclideanSpace ℝ (Fin D.succ) := θStar + σ • ξ
    have htail_ge : 2 ≤ lpNorm (ENNReal.ofReal q) (σ • tail ξ) := by
      rw [lpNorm_smul_of_ne_zero (ENNReal.ofReal_pos.mpr hq_pos).ne', abs_of_pos hσ_pos]
      have h1 : 2 / σ ≤ lpNorm (ENNReal.ofReal q) (tail ξ) := htwo_div_σ.trans hξ_tail
      calc (2 : ℝ) = σ * (2 / σ) := by field_simp [hσ_pos.ne']
        _ ≤ σ * lpNorm (ENNReal.ofReal q) (tail ξ) := mul_le_mul_of_nonneg_left h1 hσ_pos.le
    have hy_tail : ∀ j : Fin D, y j.succ = (σ • tail ξ) j := fun j ↦ by
      have hθj : θStar j.succ = 0 := by simp [θStar]
      change θStar j.succ + σ * ξ j.succ = σ * ξ j.succ
      rw [hθj, zero_add]
    have hy_q : 2 ≤ lpNorm (ENNReal.ofReal q) y := by
      refine htail_ge.trans ?_
      rw [lpNorm_ofReal hq_pos, lpNorm_ofReal hq_pos]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        ?_ (inv_nonneg.mpr hq_pos.le)
      rw [Fin.sum_univ_succ]
      have hsum_tail : ∑ j : Fin D, |(σ • tail ξ) j| ^ q = ∑ j : Fin D, |y j.succ| ^ q :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hy_tail j]
      rw [hsum_tail]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    have hp_e_le_q : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
    have hp_e_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hy_p : 2 ≤ lpNorm (ENNReal.ofReal p) y :=
      hy_q.trans (lpNorm_le_lpNorm_of_le hp_e_ne0 hp_e_le_q y)
    have hy_not_mem : y ∉ Θ := by
      rw [mem_unitLpBall_iff]
      linarith
    have hΘ_cl : IsClosed Θ := by
      rw [show Θ = lpBall D.succ (ENNReal.ofReal p) 1 from unitLpBall_def _ _]
      exact isClosed_lpBall D.succ (ENNReal.ofReal p) 1
    have hproj_mem : mleProj Θ y ∈ Θ := mleProj_mem ⟨0, zero_mem_unitLpBall _⟩ hΘ_cl y
    have hproj_q : lpNorm (ENNReal.ofReal q) (mleProj Θ y) ≤ 1 := by
      have h1 : lpNorm (ENNReal.ofReal p) (mleProj Θ y) ≤ 1 := by
        rwa [mem_unitLpBall_iff] at hproj_mem
      exact (lpNorm_le_lpNorm_of_le hp_e_ne0 hp_e_le_q (mleProj Θ y)).trans h1
    have hlam_ge : 1 ≤ lambdaStar p y := by
      rw [lambdaStar_eq_lpNorm_sub_of_not_mem hp1 hy_not_mem]
      have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
      have htri : lpNorm (ENNReal.ofReal q) y ≤
          lpNorm (ENNReal.ofReal q) (y - mleProj Θ y) +
            lpNorm (ENNReal.ofReal q) (mleProj Θ y) := by
        simpa only [sub_add_cancel] using lpNorm_add_le h1q (y - mleProj Θ y) (mleProj Θ y)
      linarith
    have hy0_le : y 0 ≤ 1 := by
      have hθ0 : θStar 0 = 1 := by simp [θStar, Fin.zero_eta]
      change θStar 0 + σ * ξ 0 ≤ 1
      rw [hθ0]
      nlinarith
    have hcoord_sq : (1 / 4 : ℝ) ≤ (mleProj Θ y 0 - θStar 0) ^ 2 := by
      have hθ0 : θStar 0 = 1 := by simp [θStar, Fin.zero_eta]
      rw [hθ0]
      rcases le_or_gt (y 0) 0 with hy0_neg | hy0_pos
      · have hproj_nonpos : mleProj Θ y 0 ≤ 0 := mleProj_unitLpBall_nonpos_of_nonpos hp1 y hy0_neg
        nlinarith
      · have hproj_abs_le1 : |mleProj Θ y 0| ≤ 1 := by
          have h1 : lpNorm (ENNReal.ofReal p) (mleProj Θ y) ≤ 1 := by
            rwa [mem_unitLpBall_iff] at hproj_mem
          exact (abs_le_lpNorm hp_e_ne0 (mleProj Θ y) 0).trans h1
        have hpow_ge : |mleProj Θ y 0| ≤ |mleProj Θ y 0| ^ (p - 1) := by
          rcases (abs_nonneg (mleProj Θ y 0)).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (sub_pos.mpr hp1).ne']
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hproj_abs_le1
              (by linarith : p - 1 ≤ 1)
        have hfix := abs_eq_abs_mleProj_add_lambdaStar hp1 y 0
        rw [abs_of_pos hy0_pos] at hfix
        have hmul_ge : |mleProj Θ y 0| ≤ lambdaStar p y * |mleProj Θ y 0| ^ (p - 1) := by
          calc |mleProj Θ y 0| ≤ 1 * |mleProj Θ y 0| ^ (p - 1) := by linarith
            _ ≤ lambdaStar p y * |mleProj Θ y 0| ^ (p - 1) :=
                mul_le_mul_of_nonneg_right hlam_ge (Real.rpow_nonneg (abs_nonneg _) _)
        have hproj_le_half : mleProj Θ y 0 ≤ 1 / 2 := by
          have : 2 * |mleProj Θ y 0| ≤ 1 := by linarith
          linarith [le_abs_self (mleProj Θ y 0)]
        nlinarith
    have hnorm_ge : (mleProj Θ y 0 - θStar 0) ^ 2 ≤ ‖mleProj Θ y - θStar‖ ^ 2 := by
      have hcoord : |mleProj Θ y 0 - θStar 0| ≤ ‖mleProj Θ y - θStar‖ := by
        simpa [lpNorm_two_eq, PiLp.sub_apply] using
          abs_le_lpNorm (p := 2) (by norm_num) (mleProj Θ y - θStar) 0
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    exact hcoord_sq.trans hnorm_ge
  have hf_meas : Measurable fun ξ : EuclideanSpace ℝ (Fin D.succ) ↦
      ENNReal.ofReal (‖mleProj Θ (θStar + σ • ξ) - θStar‖ ^ 2) :=
    ((((measurable_mleProj Θ).comp (measurable_const.add
      (measurable_const_smul σ))).sub measurable_const).norm.pow_const 2).ennreal_ofReal
  let μ := stdGaussian (EuclideanSpace ℝ (Fin D.succ))
  rw [estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj Θ) θStar σ]
  calc ENNReal.ofReal (1 / 16 : ℝ)
      = ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal (μ.real E) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hE_prob) _
    _ = ∫⁻ _ in E, ENNReal.ofReal (1 / 4 : ℝ) ∂μ := by
        rw [setLIntegral_const, ofReal_measureReal (measure_ne_top μ E)]
    _ ≤ ∫⁻ ξ in E, ENNReal.ofReal (‖mleProj Θ (θStar + σ • ξ) - θStar‖ ^ 2) ∂μ :=
        setLIntegral_mono_ae hf_meas.aemeasurable
          (ae_of_all _ fun ξ hξ ↦ ENNReal.ofReal_le_ofReal (hE_pw ξ hξ))
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (‖mleProj Θ (θStar + σ • ξ) - θStar‖ ^ 2) ∂μ :=
        setLIntegral_le_lintegral E _

/-- **Proposition `prop:suboptimality-of-erm-easy`** (`ℝ≥0∞` form): for $d \ge 45$,
$p \in [\underline{p}(d), 2]$, and $\sigma \ge 10 / (\sqrt{q} d^{1/q})$,
$\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma) \ge 1 / 16$. -/
theorem mleRisk_unitLpBall_ge_of_lowerP_le {d : ℕ} (hd : 45 ≤ d) {p : ℝ}
    (hp_lo : lowerP d ≤ p) (hp_hi : p ≤ 2) {σ : ℝ}
    (hσ : 10 / (Real.sqrt (holderConjReal p) * (d : ℝ) ^ (holderConjReal p)⁻¹) ≤ σ) :
    ENNReal.ofReal (1 / 16 : ℝ) ≤ mleRisk (unitLpBall d (ENNReal.ofReal p)) σ := by
  have hp_pos : 0 < p := lt_of_lt_of_le (zero_lt_one.trans (one_lt_lowerP (by omega))) hp_lo
  let θStar : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hmem : θStar ∈ unitLpBall d (ENNReal.ofReal p) := by
    rw [mem_unitLpBall_iff, lpNorm_ofReal hp_pos]
    have hsum : ∑ i : Fin d, |θStar i| ^ p = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [θStar]
      · intro j _ hj
        simp [θStar, hj, Real.zero_rpow hp_pos.ne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.one_rpow]
  rw [mleRisk_def, supRisk_def]
  exact (estimatorRisk_mleProj_unitLpBall_single_ge hd hp_lo hp_hi hσ).trans
    (le_iSup₂ (f := fun θ (_ : θ ∈ unitLpBall d (ENNReal.ofReal p)) ↦
      estimatorRisk (mleProj (unitLpBall d (ENNReal.ofReal p))) θ σ) θStar hmem)

private lemma mleRisk_unitLpBall_le_four {d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (σ : ℝ) :
    mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≤ ENNReal.ofReal 4 := by
  let Θ : Set (EuclideanSpace ℝ (Fin d)) := unitLpBall d (ENNReal.ofReal p)
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_le2 : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp2
  have hΘ_cl : IsClosed Θ := by
    rw [show Θ = lpBall d (ENNReal.ofReal p) 1 from unitLpBall_def _ _]
    exact isClosed_lpBall d (ENNReal.ofReal p) 1
  rw [mleRisk_def, supRisk_def]
  refine iSup₂_le fun θ hθ ↦ ?_
  rw [estimatorRisk_def]
  refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])
  have hproj : mleProj Θ y ∈ Θ := mleProj_mem ⟨0, zero_mem_unitLpBall _⟩ hΘ_cl y
  have hnorm_proj : ‖mleProj Θ y‖ ≤ 1 := by
    rw [mem_unitLpBall_iff] at hproj
    exact (norm_le_lpNorm_of_le_two hp_ne0 hp_le2 (mleProj Θ y)).trans hproj
  have hnorm_θ : ‖θ‖ ≤ 1 := by
    rw [mem_unitLpBall_iff] at hθ
    exact (norm_le_lpNorm_of_le_two hp_ne0 hp_le2 θ).trans hθ
  have hdist : ‖mleProj Θ y - θ‖ ≤ 2 :=
    (norm_sub_le (mleProj Θ y) θ).trans (by linarith)
  nlinarith [norm_nonneg (mleProj Θ y - θ)]

/-- **Proposition `prop:suboptimality-of-erm-easy`** (real-valued form): for $d \ge 45$,
$p \in [\underline{p}(d), 2]$, and $\sigma \ge 10 / (\sqrt{q} d^{1/q})$,
$(\mathcal{R}^{\mathsf{MLE}}(\mathsf{B}_p^d, \sigma)).\mathrm{toReal} \ge 1 / 16$. -/
theorem mleRisk_unitLpBall_toReal_ge_of_lowerP_le {d : ℕ} (hd : 45 ≤ d) {p : ℝ}
    (hp_lo : lowerP d ≤ p) (hp_hi : p ≤ 2) {σ : ℝ}
    (hσ : 10 / (Real.sqrt (holderConjReal p) * (d : ℝ) ^ (holderConjReal p)⁻¹) ≤ σ) :
    (1 / 16 : ℝ) ≤ (mleRisk (unitLpBall d (ENNReal.ofReal p)) σ).toReal := by
  have hp_pos : 0 < p := lt_of_lt_of_le (zero_lt_one.trans (one_lt_lowerP (by omega))) hp_lo
  have hfin : mleRisk (unitLpBall d (ENNReal.ofReal p)) σ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mleRisk_unitLpBall_le_four hp_pos hp_hi σ)
  have h := ENNReal.toReal_mono hfin (mleRisk_unitLpBall_ge_of_lowerP_le hd hp_lo hp_hi hσ)
  rwa [ENNReal.toReal_ofReal (by norm_num)] at h

end

end Papers.arxiv_2506_10354
