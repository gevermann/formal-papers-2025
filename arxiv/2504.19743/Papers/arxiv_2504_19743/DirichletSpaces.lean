module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Generalized Hilbert matrix
   operators acting on weighted sequence spaces", arXiv:2504.19743,
   https://arxiv.org/abs/2504.19743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19743.LInftyAndCorollaries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Generalized Hilbert Matrix Operators on Dirichlet-Type Spaces $\mathcal{D}_\lambda$

This module formalizes Section 5 (Theorem 5.1) of the paper:

* `dirichletWeight`: weight sequence $w_\lambda(n) = (n + 1)^{1 - \lambda}$ for
  $\lambda \in \mathbb{R}$.
* `taylorCoeff`: Taylor coefficients $a_n(f) = f^{(n)}(0) / n!$ of an analytic function on the
  open unit disk $\mathbb{D} = \mathrm{ball}(0, 1) \subset \mathbb{C}$.
* `DirichletTypeSpace lam` ($\mathcal{D}_\lambda$): the Banach space of analytic functions
  $f \in \mathcal{H}(\mathbb{D})$ (represented canonically on $\mathbb{C}$ by zero extension
  outside $\mathbb{D}$) whose Taylor coefficients satisfy
  $$\|f\|_{\mathcal{D}_\lambda} =
  \left(\sum_{n=0}^\infty (n + 1)^{1 - \lambda} |a_n|^2\right)^{1/2} < \infty,$$
  together with the canonical isometric isomorphism
  `DirichletTypeSpace.toWeightedSeqLpEquiv :`
  `DirichletTypeSpace lam ≃ₗᵢ[ℂ] WeightedSeqLp (dirichletWeight lam) 2`.
* `DirichletSpace` ($\mathcal{D} = \mathcal{D}_0$) and `HardySpaceH2` ($H^2 = \mathcal{D}_1$):
  the classical Dirichlet and Hardy spaces as special cases $\lambda = 0$ and $\lambda = 1$.
* `dirichletGenHilbertOp` ($H_\mu^\beta$): the generalized Hilbert matrix operator acting on
  Taylor series on $\mathbb{D}$,
  $$H_\mu^\beta(f)(z) = \sum_{n=0}^\infty \left[\sum_{m=0}^\infty \int_{(0,1)}
  \binom{n + m + \beta}{m} t^m (1 - t)^n a_m \, d\mu(t)\right] z^n, \quad z \in \mathbb{D}.$$
* `dirichletGenHilbertOp_bounded_iff`, `norm_dirichletSpace_genHilbertOp_one_eq`, and
  `norm_hardySpaceH2_genHilbertOp_zero_eq` (**Theorem 5.1**):
  - For $\beta > -1$, $H_\mu^\beta$ is well-defined and bounded on $\mathcal{D}_{1 - \beta}$ if and
    only if $\mathcal{C}_\mu(\beta, 2) < \infty$ (via the asymptotic equivalence
    $C_1 (n + 1)^\beta \le (n + 1)_\beta \le C_2 (n + 1)^\beta$ of
    `exists_pochhammerReal_comparable`).
  - When $\beta = 1$ and $\mathcal{C}_\mu(1, 2) < \infty$, $H_\mu^1$ is bounded on
    $\mathcal{D} = \mathcal{D}_0$ with exact norm $\|H_\mu^1\| = \mathcal{C}_\mu(1, 2)$.
  - When $\beta = 0$ and $\mathcal{C}_\mu(0, 2) < \infty$, $H_\mu^0$ is bounded on
    $H^2 = \mathcal{D}_1$ with exact norm $\|H_\mu^0\| = \mathcal{C}_\mu(0, 2)$.

## Source correspondence

* `GH-25-R-2-sub.tex`:
  - Section 5, line 576: `dirichletGenHilbertOp`.
  - Section 5, line 581: `dirichletWeight`, `DirichletTypeSpace`, `DirichletSpace`, `HardySpaceH2`.
  - Section 5, lines 585–594 (Theorem 5.1): `dirichletGenHilbertOp_bounded_iff`,
    `norm_dirichletSpace_genHilbertOp_one_eq`, `norm_hardySpaceH2_genHilbertOp_zero_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_19743

/-! ### Weight and Taylor Series Representation on the Open Unit Disk -/

/-- Sequence weight $w_\lambda(n) = (n + 1)^{1 - \lambda}$ defining the Dirichlet-type space
$\mathcal{D}_\lambda$ (line 581 of the paper). -/
def dirichletWeight (lam : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (1 - lam)

/-- Strict positivity of `dirichletWeight lam n`. -/
theorem dirichletWeight_pos (lam : ℝ) (n : ℕ) : 0 < dirichletWeight lam n :=
  Real.rpow_pos_of_pos (by positivity) _

/-- $n$-th Taylor coefficient $a_n(f) = f^{(n)}(0) / n!$ of a complex function at the origin. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Zero-extended power series on the open unit disk $\mathbb{D} = \mathrm{ball}(0, 1)$
with Taylor coefficients $a : \mathbb{N} \to \mathbb{C}$. -/
def diskPowerSeries (a : ℕ → ℂ) (z : ℂ) : ℂ := by
  classical exact if z ∈ Metric.ball (0 : ℂ) 1 then FormalMultilinearSeries.ofScalarsSum a z else 0

private lemma summable_disk_coeff_mul_rpow {lam : ℝ} {a : ℕ → ℂ}
    (ha : MemWeightedSeqLp (dirichletWeight lam) 2 a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖a n‖ * r ^ n := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have h1 : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ ((1 - lam) / 2) * ‖a n‖) ^ (2 : ℝ) := by
    refine ha.congr fun n ↦ ?_
    have hn : 0 < (n : ℝ) + 1 := by positivity
    rw [dirichletWeight, Real.mul_rpow (Real.rpow_nonneg hn.le _) (norm_nonneg _),
      ← Real.rpow_mul hn.le]
    congr 2; ring
  have h2 : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n) ^ (2 : ℝ) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [← summable_nat_add_iff 1]
      refine (summable_zero (α := ℝ)).congr fun n ↦ ?_
      simp
    · have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hr2_lt1 : r ^ 2 < 1 := by nlinarith
      let q : ℝ := (2 * r ^ 2) / (1 + r ^ 2)
      have hq_pos : 0 < q := by positivity
      have hq_lt1 : q < 1 := by
        dsimp [q]
        rw [div_lt_one (by linarith)]
        linarith
      have hlog : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
      have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(1 - lam)) (-Real.log q)
        (by linarith)
      have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hmul := (h0.comp hshift).mul_const (Real.exp (-Real.log q))
      rw [zero_mul] at hmul
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 - lam)) * q ^ n) atTop (𝓝 0) := by
        refine hmul.congr fun n ↦ ?_
        simp only [Function.comp_apply]
        have hpow : q ^ n = Real.exp (Real.log q * (n : ℝ)) := by
          rw [← Real.rpow_natCast q n, Real.rpow_def_of_pos hq_pos]
        rw [hpow]
        calc
          ((n : ℝ) + 1) ^ (-(1 - lam)) * Real.exp (-(-Real.log q) * ((n : ℝ) + 1)) *
              Real.exp (-Real.log q)
            = ((n : ℝ) + 1) ^ (-(1 - lam)) *
                (Real.exp (-(-Real.log q) * ((n : ℝ) + 1)) * Real.exp (-Real.log q)) := by ring
          _ = ((n : ℝ) + 1) ^ (-(1 - lam)) * Real.exp (Real.log q * (n : ℝ)) := by
              rw [← Real.exp_add]; congr 2; ring
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
      have hgeom : Summable fun n : ℕ ↦ ((1 + r ^ 2) / 2) ^ n :=
        summable_geometric_of_lt_one (by positivity) (by nlinarith)
      let M : ℝ := max 1 (Finset.sup' (Finset.range (N + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun k ↦ ((k : ℝ) + 1) ^ (-(1 - lam)) * q ^ k)
      refine (hgeom.mul_left M).of_nonneg_of_le
        (fun n ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (pow_nonneg hr0 n)) _) fun n ↦ ?_
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hrew : (((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n) ^ (2 : ℝ) =
          ((n : ℝ) + 1) ^ (-(1 - lam)) * (r ^ 2) ^ n := by
        rw [Real.mul_rpow (Real.rpow_nonneg hn.le _) (pow_nonneg hr0 n),
          ← Real.rpow_mul hn.le]
        have hr_pow : (r ^ n) ^ (2 : ℝ) = (r ^ 2) ^ n := by
          rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr0, ← Real.rpow_natCast (r ^ 2) n,
            ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0]
          congr 1; ring
        rw [hr_pow]
        congr 2; ring
      rw [hrew]
      have hbound : ((n : ℝ) + 1) ^ (-(1 - lam)) * q ^ n ≤ M := by
        by_cases hnN : N ≤ n
        · have hd := hN n hnN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg
            (mul_nonneg (Real.rpow_nonneg hn.le _) (pow_nonneg hq_pos.le n))] at hd
          exact hd.le.trans (le_max_left 1 _)
        · push Not at hnN
          have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hnN)
          exact (@Finset.le_sup' ℝ ℕ _ (Finset.range (N + 1))
            (fun k ↦ ((k : ℝ) + 1) ^ (-(1 - lam)) * q ^ k) n hmem).trans
            (le_max_right 1 _)
      have hsplit : (r ^ 2) ^ n = q ^ n * ((1 + r ^ 2) / 2) ^ n := by
        rw [← mul_pow]
        congr 1
        dsimp [q]
        field_simp [(by linarith : (1 : ℝ) + r ^ 2 ≠ 0)]
      calc
        ((n : ℝ) + 1) ^ (-(1 - lam)) * (r ^ 2) ^ n
          = (((n : ℝ) + 1) ^ (-(1 - lam)) * q ^ n) * ((1 + r ^ 2) / 2) ^ n := by
              rw [hsplit]; ring
        _ ≤ M * ((1 + r ^ 2) / 2) ^ n :=
              mul_le_mul_of_nonneg_right hbound (pow_nonneg (by positivity) n)
  let c_bound : ℝ :=
    (∑' n : ℕ, (((n : ℝ) + 1) ^ ((1 - lam) / 2) * ‖a n‖) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
      (∑' n : ℕ, (((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
  refine summable_of_sum_range_le (c := c_bound)
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) fun N ↦ ?_
  have hfg : ∀ n ∈ Finset.range N,
      ‖a n‖ * r ^ n =
        (((n : ℝ) + 1) ^ ((1 - lam) / 2) * ‖a n‖) *
          (((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n) := by
    intro n _
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hcancel : ((n : ℝ) + 1) ^ ((1 - lam) / 2) * ((n : ℝ) + 1) ^ (-(1 - lam) / 2) = 1 := by
      rw [← Real.rpow_add hn]; convert Real.rpow_zero _; ring
    calc
      ‖a n‖ * r ^ n = 1 * (‖a n‖ * r ^ n) := (one_mul _).symm
      _ = (((n : ℝ) + 1) ^ ((1 - lam) / 2) * ((n : ℝ) + 1) ^ (-(1 - lam) / 2)) *
            (‖a n‖ * r ^ n) := by rw [hcancel]
      _ = (((n : ℝ) + 1) ^ ((1 - lam) / 2) * ‖a n‖) *
            (((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n) := by ring
  rw [Finset.sum_congr rfl hfg]
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.range N)
    (fun n ↦ ((n : ℝ) + 1) ^ ((1 - lam) / 2) * ‖a n‖)
    (fun n ↦ ((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n) hpq
  have h1_le : (∑ n ∈ Finset.range N,
      |((n : ℝ) + 1) ^ ((1 - lam) / 2) * ‖a n‖| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      (∑' n : ℕ, (((n : ℝ) + 1) ^ ((1 - lam) / 2) * ‖a n‖) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le
      (h1.sum_le_tsum (Finset.range N) fun n _ ↦ Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)) _)
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _))]
  have h2_le : (∑ n ∈ Finset.range N,
      |((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      (∑' n : ℕ, (((n : ℝ) + 1) ^ (-(1 - lam) / 2) * r ^ n) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le
      (h2.sum_le_tsum (Finset.range N) fun n _ ↦ Real.rpow_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr0 n)) _)
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr0 n))]
  exact hholder.trans (mul_le_mul h1_le h2_le
    (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)) _) _))

private lemma one_le_radius_ofScalars {lam : ℝ} {a : ℕ → ℂ}
    (ha : MemWeightedSeqLp (dirichletWeight lam) 2 a) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr1 ↦ ?_
  have hsumm : Summable fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a n‖ * (r : ℝ) ^ n := by
    simp_rw [FormalMultilinearSeries.ofScalars_norm]
    exact summable_disk_coeff_mul_rpow ha r.coe_nonneg
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_one_iff.mp hr1))
  exact (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable hsumm

theorem analyticOnNhd_diskPowerSeries {lam : ℝ} {a : ℕ → ℂ}
    (ha : MemWeightedSeqLp (dirichletWeight lam) 2 a) :
    AnalyticOnNhd ℂ (diskPowerSeries a) (Metric.ball (0 : ℂ) 1) := by
  have hrad := one_le_radius_ofScalars ha
  have hfps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (𝕜 := ℂ) (E := ℂ) a)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z
    simp only [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_one]
  have han : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (𝕜 := ℂ) (E := ℂ) a)
      (Metric.ball (0 : ℂ) 1) := by
    rw [← heball]
    exact hfps.analyticOnNhd
  refine han.congr Metric.isOpen_ball fun z hz ↦ ?_
  simp only [diskPowerSeries, hz, ↓reduceIte]

theorem taylorCoeff_diskPowerSeries {lam : ℝ} {a : ℕ → ℂ}
    (ha : MemWeightedSeqLp (dirichletWeight lam) 2 a) (n : ℕ) :
    taylorCoeff (diskPowerSeries a) n = a n := by
  have hrad := one_le_radius_ofScalars ha
  have hfps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (𝕜 := ℂ) (E := ℂ) a)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hev : diskPowerSeries a =ᶠ[𝓝 (0 : ℂ)]
      FormalMultilinearSeries.ofScalarsSum (𝕜 := ℂ) (E := ℂ) a := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simp only [diskPowerSeries, hz, ↓reduceIte]
  have hderiv : iteratedDeriv n (diskPowerSeries a) 0 =
      iteratedDeriv n (FormalMultilinearSeries.ofScalarsSum (𝕜 := ℂ) (E := ℂ) a) 0 :=
    hev.iteratedDeriv_eq n
  have hat : AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum (𝕜 := ℂ) (E := ℂ) a) 0 :=
    hfps.analyticAt
  have heq_series := hat.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps.hasFPowerSeriesAt
  have hcoeff := congrFun
    (FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℂ) (E := ℂ) heq_series) n
  rw [taylorCoeff, hderiv]
  exact hcoeff

theorem diskPowerSeries_taylorCoeff_eq {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hsupp : ∀ z : ℂ, z ∉ Metric.ball (0 : ℂ) 1 → f z = 0) :
    diskPowerSeries (taylorCoeff f) = f := by
  ext z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · simp only [diskPowerSeries, hz, ↓reduceIte, FormalMultilinearSeries.ofScalars_sum_eq,
      smul_eq_mul, taylorCoeff]
    have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := hf.differentiableOn
    have htay := Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) hz hdiff
    simp only [sub_zero] at htay
    refine (tsum_congr fun n ↦ ?_).trans htay
    ring
  · simp only [diskPowerSeries, hz, ↓reduceIte, hsupp z hz]

/-! ### Dirichlet-Type Spaces $\mathcal{D}_\lambda$ -/

/-- The Dirichlet-type space $\mathcal{D}_\lambda$ ($\lambda \in \mathbb{R}$) of analytic functions
on the open unit disk $\mathbb{D} = \mathrm{ball}(0, 1) \subset \mathbb{C}$ (represented canonically
on $\mathbb{C}$ by zero extension outside $\mathbb{D}$) with finite norm
$$\|f\|_{\mathcal{D}_\lambda} = \left(\sum_{n=0}^\infty (n + 1)^{1 - \lambda} |a_n|^2\right)^{1/2}
< \infty$$ (Section 5, line 581 of the paper). -/
structure DirichletTypeSpace (lam : ℝ) where
  /-- Underlying complex-valued function (zero-extended outside the open unit disk). -/
  toFun : ℂ → ℂ
  /-- Analyticity on the open unit disk $\mathbb{D} = \mathrm{ball}(0, 1)$. -/
  analytic' : AnalyticOnNhd ℂ toFun (Metric.ball (0 : ℂ) 1)
  /-- Zero extension outside the open unit disk. -/
  support' : ∀ z : ℂ, z ∉ Metric.ball (0 : ℂ) 1 → toFun z = 0
  /-- Square-summability of the Taylor coefficients with weight $(n + 1)^{1 - \lambda}$. -/
  mem' : MemWeightedSeqLp (dirichletWeight lam) 2 (taylorCoeff toFun)

/-- The classical Dirichlet space $\mathcal{D} = \mathcal{D}_0$ ($\lambda = 0$, line 582). -/
abbrev DirichletSpace := DirichletTypeSpace 0

/-- The classical Hardy space $H^2 = \mathcal{D}_1$ ($\lambda = 1$, line 582). -/
abbrev HardySpaceH2 := DirichletTypeSpace 1

namespace DirichletTypeSpace

variable {lam : ℝ}

local instance instFactDirichletWeightPos (lam : ℝ) : Fact (∀ n, 0 < dirichletWeight lam n) :=
  ⟨dirichletWeight_pos lam⟩

local instance instFactTwoGeOne : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

instance : FunLike (DirichletTypeSpace lam) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr

@[ext]
theorem ext {f g : DirichletTypeSpace lam} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

theorem analyticOnNhd (f : DirichletTypeSpace lam) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := f.analytic'

theorem eq_zero_of_not_mem_ball (f : DirichletTypeSpace lam) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 := f.support' z hz

theorem mem_taylorCoeff (f : DirichletTypeSpace lam) :
    MemWeightedSeqLp (dirichletWeight lam) 2 (taylorCoeff f) := f.mem'

/-- Two elements of $\mathcal{D}_\lambda$ agreeing on the open unit disk $\mathbb{D}$ are equal. -/
theorem ext_on_ball {f g : DirichletTypeSpace lam}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g := by
  ext z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.eq_zero_of_not_mem_ball hz, g.eq_zero_of_not_mem_ball hz]

/-- Construct an element of $\mathcal{D}_\lambda$ from a coefficient sequence in
$\ell_{w_\lambda}^2$. -/
def ofSeq (a : WeightedSeqLp (dirichletWeight lam) 2) : DirichletTypeSpace lam where
  toFun := diskPowerSeries a
  analytic' := analyticOnNhd_diskPowerSeries a.mem
  support' z hz := by simp only [diskPowerSeries, hz, ↓reduceIte]
  mem' := by
    have hcoeff : taylorCoeff (diskPowerSeries a) = (a : ℕ → ℂ) := by
      ext n; exact taylorCoeff_diskPowerSeries a.mem n
    rw [hcoeff]
    exact a.mem

/-- Extract the Taylor coefficient sequence of $f \in \mathcal{D}_\lambda$ in
$\ell_{w_\lambda}^2$. -/
def toSeq (f : DirichletTypeSpace lam) : WeightedSeqLp (dirichletWeight lam) 2 :=
  ⟨taylorCoeff f, f.mem'⟩

@[simp]
theorem toSeq_ofSeq (a : WeightedSeqLp (dirichletWeight lam) 2) :
    toSeq (ofSeq a) = a := by
  ext n
  exact taylorCoeff_diskPowerSeries a.mem n

@[simp]
theorem ofSeq_toSeq (f : DirichletTypeSpace lam) :
    ofSeq (toSeq f) = f := by
  ext z
  exact congrFun (diskPowerSeries_taylorCoeff_eq f.analytic' f.support') z

theorem taylorCoeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) : taylorCoeff (f + g) n = taylorCoeff f n + taylorCoeff g n := by
  change iteratedDeriv n (fun x ↦ f x + g x) 0 / (n.factorial : ℂ) =
    iteratedDeriv n f 0 / (n.factorial : ℂ) + iteratedDeriv n g 0 / (n.factorial : ℂ)
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private lemma taylorCoeff_neg {f : ℂ → ℂ} (n : ℕ) :
    taylorCoeff (-f) n = -taylorCoeff f n := by
  change iteratedDeriv n (fun x ↦ -f x) 0 / (n.factorial : ℂ) =
    -(iteratedDeriv n f 0 / (n.factorial : ℂ))
  rw [iteratedDeriv_fun_neg, neg_div]

theorem taylorCoeff_smul (c : ℂ) {f : ℂ → ℂ} (n : ℕ) :
    taylorCoeff (c • f) n = c * taylorCoeff f n := by
  change iteratedDeriv n (fun x ↦ c * f x) 0 / (n.factorial : ℂ) =
    c * (iteratedDeriv n f 0 / (n.factorial : ℂ))
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

instance : Zero (DirichletTypeSpace lam) where
  zero :=
    { toFun := 0
      analytic' := analyticOnNhd_const
      support' := fun _ _ ↦ rfl
      mem' := by
        have h0 : taylorCoeff (0 : ℂ → ℂ) = 0 := by
          ext n; simp [taylorCoeff]
        rw [h0]
        exact (0 : WeightedSeqLp (dirichletWeight lam) 2).mem }

instance : Add (DirichletTypeSpace lam) where
  add f g :=
    { toFun := f.toFun + g.toFun
      analytic' := f.analytic'.add g.analytic'
      support' := fun z hz ↦ by simp [f.support' z hz, g.support' z hz]
      mem' := by
        have h : taylorCoeff (f.toFun + g.toFun) =
            (toSeq f + toSeq g : WeightedSeqLp (dirichletWeight lam) 2) := by
          ext n
          exact taylorCoeff_add (f.analytic' 0 (Metric.mem_ball_self zero_lt_one))
            (g.analytic' 0 (Metric.mem_ball_self zero_lt_one)) n
        rw [h]
        exact (toSeq f + toSeq g).mem }

instance : Neg (DirichletTypeSpace lam) where
  neg f :=
    { toFun := -f.toFun
      analytic' := f.analytic'.neg
      support' := fun z hz ↦ by simp [f.support' z hz]
      mem' := by
        have h : taylorCoeff (-f.toFun) =
            (-toSeq f : WeightedSeqLp (dirichletWeight lam) 2) := by
          ext n; exact taylorCoeff_neg n
        rw [h]
        exact (-toSeq f).mem }

instance : Sub (DirichletTypeSpace lam) where
  sub f g := f + -g

instance : SMul ℂ (DirichletTypeSpace lam) where
  smul c f :=
    { toFun := c • f.toFun
      analytic' := analyticOnNhd_const.mul f.analytic'
      support' := fun z hz ↦ by simp [f.support' z hz]
      mem' := by
        have h : taylorCoeff (c • f.toFun) =
            (c • toSeq f : WeightedSeqLp (dirichletWeight lam) 2) := by
          ext n; exact taylorCoeff_smul c n
        rw [h]
        exact (c • toSeq f).mem }

@[simp] theorem zero_apply (z : ℂ) : (0 : DirichletTypeSpace lam) z = 0 := rfl
@[simp] theorem add_apply (f g : DirichletTypeSpace lam) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp] theorem neg_apply (f : DirichletTypeSpace lam) (z : ℂ) : (-f) z = -f z := rfl
@[simp] theorem sub_apply (f g : DirichletTypeSpace lam) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp] theorem smul_apply (c : ℂ) (f : DirichletTypeSpace lam) (z : ℂ) :
    (c • f) z = c * f z := rfl

instance : AddCommGroup (DirichletTypeSpace lam) where
  add_assoc a b c := by ext z; exact add_assoc (a z) (b z) (c z)
  zero_add a := by ext z; exact zero_add (a z)
  add_zero a := by ext z; exact add_zero (a z)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z; exact neg_add_cancel (a z)
  add_comm a b := by ext z; exact add_comm (a z) (b z)

instance : Module ℂ (DirichletTypeSpace lam) where
  one_smul a := by ext z; exact one_mul (a z)
  mul_smul c d a := by ext z; exact mul_assoc c d (a z)
  smul_zero c := by ext z; exact mul_zero c
  smul_add c a b := by ext z; exact mul_add c (a z) (b z)
  add_smul c d a := by ext z; exact add_mul c d (a z)
  zero_smul a := by ext z; exact zero_mul (a z)

instance : Norm (DirichletTypeSpace lam) where
  norm f := ‖toSeq f‖

theorem norm_def (f : DirichletTypeSpace lam) : ‖f‖ = ‖toSeq f‖ := rfl

/-- Linear equivalence $\mathcal{D}_\lambda \simeq_{\mathbb{C}} \ell_{w_\lambda}^2$ via Taylor
coefficients. -/
def toSeqLinearEquiv : DirichletTypeSpace lam ≃ₗ[ℂ] WeightedSeqLp (dirichletWeight lam) 2 where
  toFun := toSeq
  invFun := ofSeq
  left_inv := ofSeq_toSeq
  right_inv := toSeq_ofSeq
  map_add' f g := by
    ext n
    exact taylorCoeff_add (f.analytic' 0 (Metric.mem_ball_self zero_lt_one))
      (g.analytic' 0 (Metric.mem_ball_self zero_lt_one)) n
  map_smul' c f := by
    ext n
    exact taylorCoeff_smul c n

instance : NormedAddCommGroup (DirichletTypeSpace lam) :=
  NormedAddCommGroup.induced (DirichletTypeSpace lam) (WeightedSeqLp (dirichletWeight lam) 2)
    toSeqLinearEquiv.toAddMonoidHom toSeqLinearEquiv.injective

instance : NormedSpace ℂ (DirichletTypeSpace lam) where
  norm_smul_le c f := by
    change ‖toSeq (c • f)‖ ≤ ‖c‖ * ‖toSeq f‖
    have h : toSeq (c • f) = c • toSeq f := toSeqLinearEquiv.map_smul c f
    rw [h, norm_smul]

/-- Canonical linear isometric isomorphism $\mathcal{D}_\lambda \simeqₗᵢ[\mathbb{C}]
$\ell_{w_\lambda}^2$ mapping $f \in \mathcal{D}_\lambda$ to its Taylor coefficient sequence
$\{f^{(n)}(0)/n!\}_{n=0}^\infty$. -/
def toWeightedSeqLpEquiv :
    DirichletTypeSpace lam ≃ₗᵢ[ℂ] WeightedSeqLp (dirichletWeight lam) 2 where
  toLinearEquiv := toSeqLinearEquiv
  norm_map' _ := rfl

instance : CompleteSpace (DirichletTypeSpace lam) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu' : CauchySeq fun n ↦ toSeq (u n) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨ofSeq a, ?_⟩
    rw [Metric.tendsto_atTop] at ha ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    change dist (toSeq (u n)) (toSeq (ofSeq a)) < ε
    rw [toSeq_ofSeq]
    exact hN n hn

end DirichletTypeSpace

/-! ### Section 5: Generalized Hilbert Matrix Operator $H_\mu^\beta$ on $\mathcal{D}_\lambda$ -/

/-- The generalized Hilbert matrix operator $H_\mu^\beta$ acting on analytic functions on the open
unit disk $\mathbb{D}$ via Taylor coefficients (Section 5, line 576 of the paper):
$$H_\mu^\beta(f)(z) := \sum_{n=0}^\infty \left[\sum_{m=0}^\infty \int_{(0,1)}
\binom{n + m + \beta}{m} t^m (1 - t)^n a_m \, d\mu(t)\right] z^n, \quad z \in \mathbb{D}.$$ -/
def dirichletGenHilbertOp (μ : Measure ℝ) (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  diskPowerSeries (genHilbertOpBeta μ β (taylorCoeff f)) z

/-- Boundedness predicate for $H_\mu^\beta$ acting on $\mathcal{D}_\lambda$: the series defining
each Taylor coefficient $H_\mu^\beta(a)(n)$ converges, $H_\mu^\beta(f) \in \mathcal{D}_\lambda$
for every $f \in \mathcal{D}_\lambda$, and $H_\mu^\beta$ induces a continuous linear operator
$\mathcal{D}_\lambda \to_L \mathcal{D}_\lambda$. -/
def IsBoundedDirichletOp (μ : Measure ℝ) (β lam : ℝ) : Prop :=
  WellDefinedGenHilbertLp μ 0 β (dirichletWeight lam) 2 ∧
    (∀ f : DirichletTypeSpace lam,
      MemWeightedSeqLp (dirichletWeight lam) 2 (genHilbertOpBeta μ β (taylorCoeff f))) ∧
    ∃ T : DirichletTypeSpace lam →L[ℂ] DirichletTypeSpace lam,
      ∀ f : DirichletTypeSpace lam, (T f : ℂ → ℂ) = dirichletGenHilbertOp μ β f

section DirichletTheorem

local instance instFactTwoGeOneSec5 : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

private lemma dirichletWeight_one_sub (β : ℝ) (n : ℕ) :
    dirichletWeight (1 - β) n = ((n : ℝ) + 1) ^ β := by
  rw [dirichletWeight]
  congr 1; ring

private lemma dirichletWeight_zero_eq_pochhammer_one (n : ℕ) :
    dirichletWeight 0 n = pochhammerReal (n : ℝ) 1 := by
  rw [dirichletWeight, sub_zero, Real.rpow_one, pochhammerReal_def]
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have harg : (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) + 1 := rfl
  rw [harg, Real.Gamma_add_one hn1.ne']
  field_simp [(Real.Gamma_pos_of_pos hn1).ne']

private lemma dirichletWeight_one_eq_pochhammer_zero (n : ℕ) :
    dirichletWeight 1 n = pochhammerReal (n : ℝ) 0 := by
  rw [dirichletWeight, sub_self, Real.rpow_zero,
    pochhammerReal_zero (by linarith [Nat.cast_nonneg (α := ℝ) n])]

private lemma memWeightedSeqLp_iff_of_equiv_weights {w₁ w₂ : ℕ → ℝ}
    (hw₁ : ∀ n, 0 < w₁ n) (hw₂ : ∀ n, 0 < w₂ n)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (h1 : ∀ n, C₁ * w₁ n ≤ w₂ n) (h2 : ∀ n, w₂ n ≤ C₂ * w₁ n)
    {p : ℝ} (a : ℕ → ℂ) :
    MemWeightedSeqLp w₁ p a ↔ MemWeightedSeqLp w₂ p a := by
  constructor
  · intro ha
    refine (ha.mul_left C₂).of_nonneg_of_le
      (fun n ↦ mul_nonneg (hw₂ n).le (Real.rpow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
    calc
      w₂ n * ‖a n‖ ^ p ≤ (C₂ * w₁ n) * ‖a n‖ ^ p :=
        mul_le_mul_of_nonneg_right (h2 n) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C₂ * (w₁ n * ‖a n‖ ^ p) := by ring
  · intro ha
    refine (ha.mul_left C₁⁻¹).of_nonneg_of_le
      (fun n ↦ mul_nonneg (hw₁ n).le (Real.rpow_nonneg (norm_nonneg _) _)) fun n ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (h1 n) (inv_nonneg.mpr hC₁.le)
    rw [← mul_assoc, inv_mul_cancel₀ hC₁.ne', one_mul] at hmul
    calc
      w₁ n * ‖a n‖ ^ p ≤ (C₁⁻¹ * w₂ n) * ‖a n‖ ^ p :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C₁⁻¹ * (w₂ n * ‖a n‖ ^ p) := by ring

private lemma isBoundedDirichletOp_iff_weightedSeqLp (μ : Measure ℝ) (β lam : ℝ)
    [Fact (∀ n, 0 < dirichletWeight lam n)] :
    IsBoundedDirichletOp μ β lam ↔
      WellDefinedGenHilbertLp μ 0 β (dirichletWeight lam) 2 ∧
        IsBoundedWeightedLpOp (dirichletWeight lam) (dirichletWeight lam) 2
          (genHilbertOpBeta μ β) := by
  constructor
  · rintro ⟨hwd, hmem_map, T, hT⟩
    have hmap : ∀ a : WeightedSeqLp (dirichletWeight lam) 2,
        MemWeightedSeqLp (dirichletWeight lam) 2 (genHilbertOpBeta μ β a) := by
      intro a
      let f := DirichletTypeSpace.ofSeq a
      have hf_coeff : taylorCoeff f = (a : ℕ → ℂ) := by
        ext n; exact taylorCoeff_diskPowerSeries a.mem n
      have h1 := hmem_map f
      rwa [hf_coeff] at h1
    have hTf : ∀ a : WeightedSeqLp (dirichletWeight lam) 2,
        taylorCoeff (T (DirichletTypeSpace.ofSeq a)) = genHilbertOpBeta μ β a := by
      intro a
      ext n
      have hf_coeff : taylorCoeff (DirichletTypeSpace.ofSeq a) = (a : ℕ → ℂ) := by
        ext k; exact taylorCoeff_diskPowerSeries a.mem k
      have hfn : (T (DirichletTypeSpace.ofSeq a) : ℂ → ℂ) =
          diskPowerSeries (genHilbertOpBeta μ β a) := by
        rw [hT (DirichletTypeSpace.ofSeq a)]
        unfold dirichletGenHilbertOp
        rw [hf_coeff]
      rw [hfn]
      exact taylorCoeff_diskPowerSeries (hmap a) n
    have htoSeq_add : ∀ x y : DirichletTypeSpace lam,
        (DirichletTypeSpace.toSeq (x + y) : ℕ → ℂ) =
          (DirichletTypeSpace.toSeq x : ℕ → ℂ) + (DirichletTypeSpace.toSeq y : ℕ → ℂ) := by
      intro x y
      ext n
      exact DirichletTypeSpace.taylorCoeff_add (x.analytic' 0 (Metric.mem_ball_self zero_lt_one))
        (y.analytic' 0 (Metric.mem_ball_self zero_lt_one)) n
    have htoSeq_smul : ∀ (k : ℂ) (x : DirichletTypeSpace lam),
        (DirichletTypeSpace.toSeq (k • x) : ℕ → ℂ) =
          k • (DirichletTypeSpace.toSeq x : ℕ → ℂ) := by
      intro k x
      ext n
      exact DirichletTypeSpace.taylorCoeff_smul k n
    refine ⟨hwd, ?_, ?_, hmap, ‖T‖, norm_nonneg T, ?_⟩
    · intro a b
      have h_add : DirichletTypeSpace.ofSeq (a + b) =
          DirichletTypeSpace.ofSeq a + DirichletTypeSpace.ofSeq b := by
        apply DirichletTypeSpace.toSeqLinearEquiv.injective
        ext n
        change (DirichletTypeSpace.toSeq (DirichletTypeSpace.ofSeq (a + b)) : ℕ → ℂ) n =
          (DirichletTypeSpace.toSeq (DirichletTypeSpace.ofSeq a +
            DirichletTypeSpace.ofSeq b) : ℕ → ℂ) n
        rw [DirichletTypeSpace.toSeq_ofSeq, htoSeq_add,
          DirichletTypeSpace.toSeq_ofSeq, DirichletTypeSpace.toSeq_ofSeq]
        rfl
      have hseq := congrArg (fun x : DirichletTypeSpace lam ↦
        (DirichletTypeSpace.toSeq x : ℕ → ℂ)) (congrArg T h_add)
      rw [map_add, htoSeq_add] at hseq
      change taylorCoeff (T (DirichletTypeSpace.ofSeq (a + b))) =
        taylorCoeff (T (DirichletTypeSpace.ofSeq a)) +
          taylorCoeff (T (DirichletTypeSpace.ofSeq b)) at hseq
      rw [hTf (a + b), hTf a, hTf b] at hseq
      exact hseq
    · intro c a
      have h_smul : DirichletTypeSpace.ofSeq (c • a) = c • DirichletTypeSpace.ofSeq a := by
        apply DirichletTypeSpace.toSeqLinearEquiv.injective
        ext n
        change (DirichletTypeSpace.toSeq (DirichletTypeSpace.ofSeq (c • a)) : ℕ → ℂ) n =
          (DirichletTypeSpace.toSeq (c • DirichletTypeSpace.ofSeq a) : ℕ → ℂ) n
        rw [DirichletTypeSpace.toSeq_ofSeq, htoSeq_smul, DirichletTypeSpace.toSeq_ofSeq]
        rfl
      have hseq := congrArg (fun x : DirichletTypeSpace lam ↦
        (DirichletTypeSpace.toSeq x : ℕ → ℂ)) (congrArg T h_smul)
      rw [map_smul, htoSeq_smul] at hseq
      change taylorCoeff (T (DirichletTypeSpace.ofSeq (c • a))) =
        c • taylorCoeff (T (DirichletTypeSpace.ofSeq a)) at hseq
      rw [hTf (c • a), hTf a] at hseq
      exact hseq
    · intro a
      let f := DirichletTypeSpace.ofSeq a
      have hnorm_lhs : weightedLpNorm (dirichletWeight lam) 2 (genHilbertOpBeta μ β a) =
          ‖T f‖ := by
        rw [DirichletTypeSpace.norm_def, WeightedSeqLp.norm_def, weightedLpNorm_def,
          weightedLpNorm_def]
        change (∑' n : ℕ, dirichletWeight lam n * ‖genHilbertOpBeta μ β a n‖ ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2) =
          (∑' n : ℕ, dirichletWeight lam n * ‖taylorCoeff (T f) n‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        rw [hTf a]
      have hnorm_rhs : ‖T‖ * ‖f‖ = ‖T‖ * ‖a‖ := by
        congr 1
        rw [DirichletTypeSpace.norm_def, DirichletTypeSpace.toSeq_ofSeq]
      rw [hnorm_lhs, ← hnorm_rhs]
      exact T.le_opNorm f
  · rintro ⟨hwd, hbdd⟩
    have htoSeq_add : ∀ x y : DirichletTypeSpace lam,
        DirichletTypeSpace.toSeq (x + y) =
          DirichletTypeSpace.toSeq x + DirichletTypeSpace.toSeq y := by
      intro x y
      ext n
      exact DirichletTypeSpace.taylorCoeff_add (x.analytic' 0 (Metric.mem_ball_self zero_lt_one))
        (y.analytic' 0 (Metric.mem_ball_self zero_lt_one)) n
    have htoSeq_smul : ∀ (k : ℂ) (x : DirichletTypeSpace lam),
        DirichletTypeSpace.toSeq (k • x) = k • DirichletTypeSpace.toSeq x := by
      intro k x
      ext n
      exact DirichletTypeSpace.taylorCoeff_smul k n
    let T : DirichletTypeSpace lam →L[ℂ] DirichletTypeSpace lam :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ DirichletTypeSpace.ofSeq (hbdd.toCLM (DirichletTypeSpace.toSeq f))
          map_add' := fun f g ↦ by
            rw [htoSeq_add, map_add]
            apply DirichletTypeSpace.toSeqLinearEquiv.injective
            ext n
            change (DirichletTypeSpace.toSeq
              (DirichletTypeSpace.ofSeq (hbdd.toCLM (DirichletTypeSpace.toSeq f) +
                hbdd.toCLM (DirichletTypeSpace.toSeq g))) : ℕ → ℂ) n =
              (DirichletTypeSpace.toSeq
                (DirichletTypeSpace.ofSeq (hbdd.toCLM (DirichletTypeSpace.toSeq f)) +
                  DirichletTypeSpace.ofSeq (hbdd.toCLM (DirichletTypeSpace.toSeq g))) : ℕ → ℂ) n
            rw [DirichletTypeSpace.toSeq_ofSeq, htoSeq_add,
              DirichletTypeSpace.toSeq_ofSeq, DirichletTypeSpace.toSeq_ofSeq]
          map_smul' := fun c f ↦ by
            rw [htoSeq_smul, map_smul, RingHom.id_apply]
            apply DirichletTypeSpace.toSeqLinearEquiv.injective
            ext n
            change (DirichletTypeSpace.toSeq
              (DirichletTypeSpace.ofSeq (c • hbdd.toCLM (DirichletTypeSpace.toSeq f))) : ℕ → ℂ) n =
              (DirichletTypeSpace.toSeq
                (c • DirichletTypeSpace.ofSeq (hbdd.toCLM (DirichletTypeSpace.toSeq f))) : ℕ → ℂ) n
            rw [DirichletTypeSpace.toSeq_ofSeq, htoSeq_smul, DirichletTypeSpace.toSeq_ofSeq] }
        ‖hbdd.toCLM‖
        fun f ↦ by
          change ‖DirichletTypeSpace.ofSeq (hbdd.toCLM (DirichletTypeSpace.toSeq f))‖ ≤
            ‖hbdd.toCLM‖ * ‖f‖
          rw [DirichletTypeSpace.norm_def, DirichletTypeSpace.toSeq_ofSeq]
          exact hbdd.toCLM.le_opNorm (DirichletTypeSpace.toSeq f)
    refine ⟨hwd, fun f ↦ hbdd.2.2.1 (DirichletTypeSpace.toSeq f), T, fun f ↦ ?_⟩
    have hcoeff : (hbdd.toCLM (DirichletTypeSpace.toSeq f) : ℕ → ℂ) =
        genHilbertOpBeta μ β (taylorCoeff f) := by
      ext n
      exact hbdd.toCLM_apply (DirichletTypeSpace.toSeq f) n
    change diskPowerSeries (hbdd.toCLM (DirichletTypeSpace.toSeq f) : ℕ → ℂ) =
      diskPowerSeries (genHilbertOpBeta μ β (taylorCoeff f))
    rw [hcoeff]

private lemma opNorm_eq_weightedSeqLp_opNorm (μ : Measure ℝ) (β lam : ℝ)
    [Fact (∀ n, 0 < dirichletWeight lam n)]
    (hbdd : IsBoundedWeightedLpOp (dirichletWeight lam) (dirichletWeight lam) 2
      (genHilbertOpBeta μ β))
    (T : DirichletTypeSpace lam →L[ℂ] DirichletTypeSpace lam)
    (hT : ∀ f : DirichletTypeSpace lam, (T f : ℂ → ℂ) = dirichletGenHilbertOp μ β f) :
    ‖T‖ = ‖hbdd.toCLM‖ := by
  have htoSeq_T : ∀ f : DirichletTypeSpace lam,
      DirichletTypeSpace.toSeq (T f) = hbdd.toCLM (DirichletTypeSpace.toSeq f) := by
    intro f
    ext n
    change taylorCoeff (T f) n = (hbdd.toCLM (DirichletTypeSpace.toSeq f) : ℕ → ℂ) n
    rw [hT f]
    change taylorCoeff (diskPowerSeries (genHilbertOpBeta μ β (DirichletTypeSpace.toSeq f))) n =
      (hbdd.toCLM (DirichletTypeSpace.toSeq f) : ℕ → ℂ) n
    rw [taylorCoeff_diskPowerSeries (hbdd.2.2.1 (DirichletTypeSpace.toSeq f)) n,
      hbdd.toCLM_apply]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun f ↦ ?_
    have h1 : ‖T f‖ = ‖hbdd.toCLM (DirichletTypeSpace.toSeq f)‖ := by
      rw [DirichletTypeSpace.norm_def, htoSeq_T f]
    have h2 : ‖hbdd.toCLM‖ * ‖f‖ = ‖hbdd.toCLM‖ * ‖DirichletTypeSpace.toSeq f‖ := rfl
    exact h1.trans_le ((hbdd.toCLM.le_opNorm (DirichletTypeSpace.toSeq f)).trans_eq h2.symm)
  · refine ContinuousLinearMap.opNorm_le_bound hbdd.toCLM (norm_nonneg _) fun a ↦ ?_
    let f := DirichletTypeSpace.ofSeq a
    have ha_eq : a = DirichletTypeSpace.toSeq f := (DirichletTypeSpace.toSeq_ofSeq a).symm
    have h1 : ‖hbdd.toCLM a‖ = ‖T f‖ := by
      rw [ha_eq, ← htoSeq_T f, DirichletTypeSpace.norm_def]
    have h2 : ‖T‖ * ‖a‖ = ‖T‖ * ‖f‖ := by
      rw [ha_eq, DirichletTypeSpace.norm_def]
    exact h1.trans_le ((T.le_opNorm f).trans_eq h2.symm)

/-- **Theorem 5.1 (boundedness on $\mathcal{D}_{1 - \beta}$)**: let $\beta > -1$ and let $\mu$ be
a positive finite Borel measure on $(0, 1)$. Then $H_\mu^\beta$ is well-defined and bounded on
$\mathcal{D}_{1 - \beta}$ if and only if
$$\mathcal{C}_\mu(\beta, 2) = \int_{(0,1)} (1 - t)^{-\frac{1}{2}(\beta + 1)}
t^{-\frac{1}{2}(\beta + 1)} \, d\mu(t) < \infty.$$ -/
theorem dirichletGenHilbertOp_bounded_iff {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {β : ℝ} (hβ : -1 < β) :
    IsBoundedDirichletOp μ β (1 - β) ↔ constMeasLp μ β 2 < ⊤ := by
  have : Fact (∀ n, 0 < dirichletWeight (1 - β) n) := ⟨dirichletWeight_pos (1 - β)⟩
  have : Fact (∀ n, 0 < weightAlphaZero β n) :=
    ⟨fun n ↦ pochhammerReal_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have : Fact (∀ n, 0 < weightLp1 0 β 2 n) :=
    ⟨fun n ↦ weightLp1_pos (by norm_num) hβ 2 n⟩
  have : Fact (∀ n, 0 < weightLp2 0 β 2 n) :=
    ⟨fun n ↦ weightLp2_pos hβ (by linarith) 2 n⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hcomp⟩ := exists_pochhammerReal_comparable hβ
  have hw_equiv : ∀ a : ℕ → ℂ,
      MemWeightedSeqLp (dirichletWeight (1 - β)) 2 a ↔
        MemWeightedSeqLp (weightAlphaZero β) 2 a := fun a ↦
    memWeightedSeqLp_iff_of_equiv_weights (dirichletWeight_pos (1 - β))
      (fun n ↦ pochhammerReal_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith [Nat.cast_nonneg (α := ℝ) n])) hC₁
      (fun n ↦ by rw [dirichletWeight_one_sub]; exact (hcomp n).1)
      (fun n ↦ by rw [dirichletWeight_one_sub]; exact (hcomp n).2) a
  have hnorm_equiv : ∀ a : ℕ → ℂ,
      C₁ ^ ((1 : ℝ) / 2) * weightedLpNorm (dirichletWeight (1 - β)) 2 a ≤
        weightedLpNorm (weightAlphaZero β) 2 a ∧
      weightedLpNorm (weightAlphaZero β) 2 a ≤
        C₂ ^ ((1 : ℝ) / 2) * weightedLpNorm (dirichletWeight (1 - β)) 2 a := by
    intro a
    rw [weightedLpNorm_def, weightedLpNorm_def]
    by_cases ha : MemWeightedSeqLp (dirichletWeight (1 - β)) 2 a
    · have ha' : MemWeightedSeqLp (weightAlphaZero β) 2 a := (hw_equiv a).mp ha
      have htsum1 : C₁ * (∑' n : ℕ, dirichletWeight (1 - β) n * ‖a n‖ ^ (2 : ℝ)) ≤
          ∑' n : ℕ, weightAlphaZero β n * ‖a n‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (ha.mul_left C₁) ha'
        have hle : C₁ * dirichletWeight (1 - β) n ≤ weightAlphaZero β n := by
          rw [dirichletWeight_one_sub]; exact (hcomp n).1
        calc
          C₁ * (dirichletWeight (1 - β) n * ‖a n‖ ^ (2 : ℝ))
            = (C₁ * dirichletWeight (1 - β) n) * ‖a n‖ ^ (2 : ℝ) := by ring
          _ ≤ weightAlphaZero β n * ‖a n‖ ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _)
      have htsum2 : (∑' n : ℕ, weightAlphaZero β n * ‖a n‖ ^ (2 : ℝ)) ≤
          C₂ * (∑' n : ℕ, dirichletWeight (1 - β) n * ‖a n‖ ^ (2 : ℝ)) := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) ha' (ha.mul_left C₂)
        have hle : weightAlphaZero β n ≤ C₂ * dirichletWeight (1 - β) n := by
          rw [dirichletWeight_one_sub]; exact (hcomp n).2
        calc
          weightAlphaZero β n * ‖a n‖ ^ (2 : ℝ)
            ≤ (C₂ * dirichletWeight (1 - β) n) * ‖a n‖ ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _)
          _ = C₂ * (dirichletWeight (1 - β) n * ‖a n‖ ^ (2 : ℝ)) := by ring
      have hs1_nn : 0 ≤ ∑' n : ℕ, dirichletWeight (1 - β) n * ‖a n‖ ^ (2 : ℝ) :=
        tsum_nonneg fun n ↦ mul_nonneg (dirichletWeight_pos _ n).le
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hs2_nn : 0 ≤ ∑' n : ℕ, weightAlphaZero β n * ‖a n‖ ^ (2 : ℝ) :=
        tsum_nonneg fun n ↦ mul_nonneg
          (pochhammerReal_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by linarith [Nat.cast_nonneg (α := ℝ) n])).le
          (Real.rpow_nonneg (norm_nonneg _) _)
      refine ⟨?_, ?_⟩
      · rw [← Real.mul_rpow hC₁.le hs1_nn]
        exact Real.rpow_le_rpow (mul_nonneg hC₁.le hs1_nn) htsum1 (by positivity)
      · rw [← Real.mul_rpow hC₂.le hs1_nn]
        exact Real.rpow_le_rpow hs2_nn htsum2 (by positivity)
    · have ha' : ¬ MemWeightedSeqLp (weightAlphaZero β) 2 a :=
        fun h ↦ ha ((hw_equiv a).mpr h)
      rw [memWeightedSeqLp_def] at ha ha'
      rw [tsum_eq_zero_of_not_summable ha, tsum_eq_zero_of_not_summable ha',
        Real.zero_rpow (by positivity), mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hwd_equiv : WellDefinedGenHilbertLp μ 0 β (dirichletWeight (1 - β)) 2 ↔
      WellDefinedGenHilbertLp μ 0 β (weightAlphaZero β) 2 :=
    ⟨fun hwd a ha n ↦ hwd a ((hw_equiv a).mpr ha) n,
     fun hwd a ha n ↦ hwd a ((hw_equiv a).mp ha) n⟩
  have hbdd_equiv :
      IsBoundedWeightedLpOp (dirichletWeight (1 - β)) (dirichletWeight (1 - β)) 2
        (genHilbertOpBeta μ β) ↔
      IsBoundedWeightedLpOp (weightAlphaZero β) (weightAlphaZero β) 2
        (genHilbertOpBeta μ β) := by
    have hC₁_sqrt : 0 < C₁ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hC₁ _
    have hC₂_sqrt : 0 < C₂ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hC₂ _
    constructor
    · rintro ⟨hadd, hsmul, hmap, C, hC0, hC⟩
      refine ⟨fun a b ↦ hadd ⟨a, (hw_equiv a).mpr a.mem⟩ ⟨b, (hw_equiv b).mpr b.mem⟩,
        fun c a ↦ hsmul c ⟨a, (hw_equiv a).mpr a.mem⟩,
        fun a ↦ (hw_equiv _).mp (hmap ⟨a, (hw_equiv a).mpr a.mem⟩),
        C * C₂ ^ ((1 : ℝ) / 2) * (C₁ ^ ((1 : ℝ) / 2))⁻¹, by positivity, fun a ↦ ?_⟩
      let a' : WeightedSeqLp (dirichletWeight (1 - β)) 2 := ⟨a, (hw_equiv a).mpr a.mem⟩
      calc
        weightedLpNorm (weightAlphaZero β) 2 (genHilbertOpBeta μ β a)
          ≤ C₂ ^ ((1 : ℝ) / 2) *
              weightedLpNorm (dirichletWeight (1 - β)) 2 (genHilbertOpBeta μ β a') :=
            (hnorm_equiv _).2
        _ ≤ C₂ ^ ((1 : ℝ) / 2) * (C * weightedLpNorm (dirichletWeight (1 - β)) 2 a') :=
            mul_le_mul_of_nonneg_left (hC a') hC₂_sqrt.le
        _ ≤ C₂ ^ ((1 : ℝ) / 2) *
              (C * ((C₁ ^ ((1 : ℝ) / 2))⁻¹ * weightedLpNorm (weightAlphaZero β) 2 a)) := by
            have h1 : weightedLpNorm (dirichletWeight (1 - β)) 2 a' ≤
                (C₁ ^ ((1 : ℝ) / 2))⁻¹ * weightedLpNorm (weightAlphaZero β) 2 a := by
              rw [le_inv_mul_iff₀ hC₁_sqrt]
              exact (hnorm_equiv a).1
            gcongr
        _ = (C * C₂ ^ ((1 : ℝ) / 2) * (C₁ ^ ((1 : ℝ) / 2))⁻¹) *
              weightedLpNorm (weightAlphaZero β) 2 a := by ring
    · rintro ⟨hadd, hsmul, hmap, C, hC0, hC⟩
      refine ⟨fun a b ↦ hadd ⟨a, (hw_equiv a).mp a.mem⟩ ⟨b, (hw_equiv b).mp b.mem⟩,
        fun c a ↦ hsmul c ⟨a, (hw_equiv a).mp a.mem⟩,
        fun a ↦ (hw_equiv _).mpr (hmap ⟨a, (hw_equiv a).mp a.mem⟩),
        C * C₂ ^ ((1 : ℝ) / 2) * (C₁ ^ ((1 : ℝ) / 2))⁻¹, by positivity, fun a ↦ ?_⟩
      let a' : WeightedSeqLp (weightAlphaZero β) 2 := ⟨a, (hw_equiv a).mp a.mem⟩
      calc
        weightedLpNorm (dirichletWeight (1 - β)) 2 (genHilbertOpBeta μ β a)
          ≤ (C₁ ^ ((1 : ℝ) / 2))⁻¹ *
              weightedLpNorm (weightAlphaZero β) 2 (genHilbertOpBeta μ β a') := by
            rw [le_inv_mul_iff₀ hC₁_sqrt]
            exact (hnorm_equiv _).1
        _ ≤ (C₁ ^ ((1 : ℝ) / 2))⁻¹ * (C * weightedLpNorm (weightAlphaZero β) 2 a') :=
            mul_le_mul_of_nonneg_left (hC a') (inv_nonneg.mpr hC₁_sqrt.le)
        _ ≤ (C₁ ^ ((1 : ℝ) / 2))⁻¹ *
              (C * (C₂ ^ ((1 : ℝ) / 2) * weightedLpNorm (dirichletWeight (1 - β)) 2 a)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hnorm_equiv a).2 hC0) (inv_nonneg.mpr hC₁_sqrt.le)
        _ = (C * C₂ ^ ((1 : ℝ) / 2) * (C₁ ^ ((1 : ℝ) / 2))⁻¹) *
              weightedLpNorm (dirichletWeight (1 - β)) 2 a := by ring
  rw [isBoundedDirichletOp_iff_weightedSeqLp, and_congr hwd_equiv hbdd_equiv]
  exact genHilbertOpBeta_bounded_lp_iff hβ (by norm_num)

/-- **Theorem 5.1 (exact norm on the Dirichlet space $\mathcal{D}$)**: when $\beta = 1$ and
$\mathcal{C}_1(\mu) = \int_{(0,1)} (1 - t)^{-1} t^{-1} \, d\mu(t) < \infty$, $H_\mu^1$ is bounded
on the classical Dirichlet space $\mathcal{D} = \mathcal{D}_0$ and $\|H_\mu^1\|_{\mathcal{D} \to
\mathcal{D}} = \mathcal{C}_1(\mu)$. -/
theorem norm_dirichletSpace_genHilbertOp_one_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    (hfin : constMeasLp μ 1 2 < ⊤) :
    IsBoundedDirichletOp μ 1 0 ∧
      ∀ T : DirichletSpace →L[ℂ] DirichletSpace,
        (∀ f : DirichletSpace, (T f : ℂ → ℂ) = dirichletGenHilbertOp μ 1 f) →
        ‖T‖ = constMeasLpReal μ 1 2 := by
  have hb0 : IsBoundedDirichletOp μ 1 0 := by
    have h := (dirichletGenHilbertOp_bounded_iff (μ := μ) (by norm_num : (-1 : ℝ) < 1)).mpr hfin
    rwa [sub_self] at h
  refine ⟨hb0, fun T hT ↦ ?_⟩
  have : Fact (∀ n, 0 < dirichletWeight 0 n) := ⟨dirichletWeight_pos 0⟩
  have : Fact (∀ n, 0 < weightLp1 0 1 2 n) :=
    ⟨fun n ↦ weightLp1_pos (by norm_num) (by norm_num) 2 n⟩
  have : Fact (∀ n, 0 < weightLp2 0 1 2 n) :=
    ⟨fun n ↦ weightLp2_pos (by norm_num) (by norm_num) 2 n⟩
  obtain ⟨hwd0, hbdd0⟩ := (isBoundedDirichletOp_iff_weightedSeqLp μ 1 0).mp hb0
  have hw_eq1 : dirichletWeight 0 = weightLp1 0 1 2 := by
    ext n
    rw [dirichletWeight_zero_eq_pochhammer_one, weightLp1_zero_left 1 2 n, weightAlphaZero_def]
  have hw_eq2 : dirichletWeight 0 = weightLp2 0 1 2 := by
    ext n
    rw [dirichletWeight_zero_eq_pochhammer_one,
      weightLp2_zero_left (by norm_num : (-1 : ℝ) < 1) 2 n, weightAlphaZero_def]
  have hwd_lp : WellDefinedGenHilbertLp μ 0 1 (weightLp1 0 1 2) 2 := by rwa [← hw_eq1]
  have hbdd_lp : IsBoundedWeightedLpOp (weightLp1 0 1 2) (weightLp2 0 1 2) 2
      (genHilbertOpBeta μ 1) := by
    refine ⟨fun a b ↦ hbdd0.1 ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩
        ⟨(b : ℕ → ℂ), by rw [hw_eq1]; exact b.mem⟩,
      fun c a ↦ hbdd0.2.1 c ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩,
      fun a ↦ by rw [← hw_eq2]; exact hbdd0.2.2.1 ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩,
      hbdd0.2.2.2.choose, hbdd0.2.2.2.choose_spec.1, fun a ↦ ?_⟩
    have h1 := hbdd0.2.2.2.choose_spec.2 ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩
    simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, ← hw_eq2, hw_eq1] at h1 ⊢
    exact h1
  rw [opNorm_eq_weightedSeqLp_opNorm μ 1 0 hbdd0 T hT]
  have hclm : ‖hbdd0.toCLM‖ = ‖hbdd_lp.toCLM‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound hbdd0.toCLM (norm_nonneg _) fun a ↦ ?_
      let a' : WeightedSeqLp (weightLp1 0 1 2) 2 := ⟨a, by rw [← hw_eq1]; exact a.mem⟩
      have ha_norm : ‖a'‖ = ‖a‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq1]
        rfl
      have hmap_norm : ‖hbdd0.toCLM a‖ = ‖hbdd_lp.toCLM a'‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq2,
          IsBoundedWeightedLpOp.toCLM_apply]
        rfl
      rw [hmap_norm, ← ha_norm]
      exact hbdd_lp.toCLM.le_opNorm a'
    · refine ContinuousLinearMap.opNorm_le_bound hbdd_lp.toCLM (norm_nonneg _) fun a ↦ ?_
      let a' : WeightedSeqLp (dirichletWeight 0) 2 := ⟨a, by rw [hw_eq1]; exact a.mem⟩
      have ha_norm : ‖a'‖ = ‖a‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq1]
        rfl
      have hmap_norm : ‖hbdd_lp.toCLM a‖ = ‖hbdd0.toCLM a'‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq2,
          IsBoundedWeightedLpOp.toCLM_apply]
        rfl
      rw [hmap_norm, ← ha_norm]
      exact hbdd0.toCLM.le_opNorm a'
  rw [hclm]
  exact norm_genHilbertOpBeta_lp_eq (by norm_num : (-1 : ℝ) < 1) (by norm_num) hwd_lp hbdd_lp

/-- **Theorem 5.1 (exact norm on the Hardy space $H^2$)**: when $\beta = 0$ and
$\mathcal{C}_0(\mu) = \int_{(0,1)} (1 - t)^{-1/2} t^{-1/2} \, d\mu(t) < \infty$, $H_\mu^0$ is
bounded on the classical Hardy space $H^2 = \mathcal{D}_1$ and $\|H_\mu^0\|_{H^2 \to H^2} =
\mathcal{C}_0(\mu)$. -/
theorem norm_hardySpaceH2_genHilbertOp_zero_eq {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    (hfin : constMeasLp μ 0 2 < ⊤) :
    IsBoundedDirichletOp μ 0 1 ∧
      ∀ T : HardySpaceH2 →L[ℂ] HardySpaceH2,
        (∀ f : HardySpaceH2, (T f : ℂ → ℂ) = dirichletGenHilbertOp μ 0 f) →
        ‖T‖ = constMeasLpReal μ 0 2 := by
  have hb1 : IsBoundedDirichletOp μ 0 1 := by
    have h := (dirichletGenHilbertOp_bounded_iff (μ := μ) (by norm_num : (-1 : ℝ) < 0)).mpr hfin
    rwa [sub_zero] at h
  refine ⟨hb1, fun T hT ↦ ?_⟩
  have : Fact (∀ n, 0 < dirichletWeight 1 n) := ⟨dirichletWeight_pos 1⟩
  have : Fact (∀ n, 0 < weightLp1 0 0 2 n) :=
    ⟨fun n ↦ weightLp1_pos (by norm_num) (by norm_num) 2 n⟩
  have : Fact (∀ n, 0 < weightLp2 0 0 2 n) :=
    ⟨fun n ↦ weightLp2_pos (by norm_num) (by norm_num) 2 n⟩
  obtain ⟨hwd1, hbdd1⟩ := (isBoundedDirichletOp_iff_weightedSeqLp μ 0 1).mp hb1
  have hw_eq1 : dirichletWeight 1 = weightLp1 0 0 2 := by
    ext n
    rw [dirichletWeight_one_eq_pochhammer_zero, weightLp1_zero_left 0 2 n, weightAlphaZero_def]
  have hw_eq2 : dirichletWeight 1 = weightLp2 0 0 2 := by
    ext n
    rw [dirichletWeight_one_eq_pochhammer_zero,
      weightLp2_zero_left (by norm_num : (-1 : ℝ) < 0) 2 n, weightAlphaZero_def]
  have hwd_lp : WellDefinedGenHilbertLp μ 0 0 (weightLp1 0 0 2) 2 := by rwa [← hw_eq1]
  have hbdd_lp : IsBoundedWeightedLpOp (weightLp1 0 0 2) (weightLp2 0 0 2) 2
      (genHilbertOpBeta μ 0) := by
    refine ⟨fun a b ↦ hbdd1.1 ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩
        ⟨(b : ℕ → ℂ), by rw [hw_eq1]; exact b.mem⟩,
      fun c a ↦ hbdd1.2.1 c ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩,
      fun a ↦ by rw [← hw_eq2]; exact hbdd1.2.2.1 ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩,
      hbdd1.2.2.2.choose, hbdd1.2.2.2.choose_spec.1, fun a ↦ ?_⟩
    have h1 := hbdd1.2.2.2.choose_spec.2 ⟨(a : ℕ → ℂ), by rw [hw_eq1]; exact a.mem⟩
    simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, ← hw_eq2, hw_eq1] at h1 ⊢
    exact h1
  rw [opNorm_eq_weightedSeqLp_opNorm μ 0 1 hbdd1 T hT]
  have hclm : ‖hbdd1.toCLM‖ = ‖hbdd_lp.toCLM‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound hbdd1.toCLM (norm_nonneg _) fun a ↦ ?_
      let a' : WeightedSeqLp (weightLp1 0 0 2) 2 := ⟨a, by rw [← hw_eq1]; exact a.mem⟩
      have ha_norm : ‖a'‖ = ‖a‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq1]
        rfl
      have hmap_norm : ‖hbdd1.toCLM a‖ = ‖hbdd_lp.toCLM a'‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq2,
          IsBoundedWeightedLpOp.toCLM_apply]
        rfl
      rw [hmap_norm, ← ha_norm]
      exact hbdd_lp.toCLM.le_opNorm a'
    · refine ContinuousLinearMap.opNorm_le_bound hbdd_lp.toCLM (norm_nonneg _) fun a ↦ ?_
      let a' : WeightedSeqLp (dirichletWeight 1) 2 := ⟨a, by rw [hw_eq1]; exact a.mem⟩
      have ha_norm : ‖a'‖ = ‖a‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq1]
        rfl
      have hmap_norm : ‖hbdd_lp.toCLM a‖ = ‖hbdd1.toCLM a'‖ := by
        simp only [WeightedSeqLp.norm_def, weightedLpNorm_def, hw_eq2,
          IsBoundedWeightedLpOp.toCLM_apply]
        rfl
      rw [hmap_norm, ← ha_norm]
      exact hbdd1.toCLM.le_opNorm a'
  rw [hclm]
  exact norm_genHilbertOpBeta_lp_eq (by norm_num : (-1 : ℝ) < 0) (by norm_num) hwd_lp hbdd_lp

end DirichletTheorem

end Papers.arxiv_2504_19743
