module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2512_22943.Curves

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Analytic.Inverse

/-!
# Real-Analytic Normal Forms for Cusps of Order Two and Three

Formalization of the real-analytic local diffeomorphism normal forms for cusps of orders `(2, 3)`
and `(3, 4)` from Section 1, Example 1 of Alexey Remizov, *A Note on the Legendre Transformation*
(`arXiv:2512.22943v3`, `Legendre.tex`, lines 112–114, citing Bruce and Gaffney 1982), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.cuspOrderTwo_analyticNormalForm`: any real-analytic cusp of order
  `2` at `0` is locally equivalent via a real-analytic local diffeomorphism on
  `EuclideanSpace ℝ (Fin 2)` and a real-analytic reparametrization `τ` (`τ 0 = 0`, `deriv τ 0 ≠ 0`)
  to the normal form `t ↦ !₂[τ t ^ 2, τ t ^ 3]`.
- `Papers.arxiv_2512_22943.cuspOrderThree_analyticNormalForm`: any real-analytic cusp of order
  `3` at `0` is locally equivalent via a real-analytic local diffeomorphism on
  `EuclideanSpace ℝ (Fin 2)` and a real-analytic reparametrization `τ` (`τ 0 = 0`, `deriv τ 0 ≠ 0`)
  to the normal form `t ↦ !₂[τ t ^ 3, τ t ^ 4]`.
- `Papers.arxiv_2512_22943.cuspOrderTwo_analyticNormalForm_witness` and
  `Papers.arxiv_2512_22943.cuspOrderThree_analyticNormalForm_witness`: concrete non-vacuity
  witnesses on non-normal analytic curves.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 1, Example 1, lines 112–114): real-analytic local
  diffeomorphism equivalence to `x = t^n`, `y = t^(n + 1)` for `n = 2` and `n = 3`.

## Formalization Notes

None in Section 1.
-/

public section

noncomputable section

open Filter Topology
open scoped Asymptotics ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2512_22943

/-! ### Power-Series Factoring and Modular Splitting Helpers -/

private lemma eq_zero_of_mul_pow_isLittleO {c : ℝ} {k : ℕ}
    (ho : (fun t : ℝ ↦ c * t ^ k) =o[𝓝 0] (fun t : ℝ ↦ t ^ k)) : c = 0 := by
  by_contra hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (ho.bound (half_pos (abs_pos.mpr hne)))
  have hs := hr (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow] at hs
  have hpow : 0 < |r / 2| ^ k := pow_pos (abs_pos.mpr (half_pos hr_pos).ne') k
  nlinarith [abs_pos.mpr hne]

private lemma isBigO_pow_pow_zero {m n : ℕ} (h : m ≤ n) :
    (fun x : ℝ ↦ x ^ n) =O[𝓝 0] (fun x : ℝ ↦ x ^ m) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact Asymptotics.isBigO_refl _ _
  · exact (Asymptotics.isLittleO_pow_pow hlt).isBigO

private lemma hasSum_ofScalars {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r)
    {t : ℝ} (ht : t ∈ Metric.eball (0 : ℝ) r) :
    HasSum (fun k : ℕ ↦ c k * t ^ k) (f t) := by
  have h := hf.hasSum ht
  simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at h
  simpa [mul_comm] using h

private lemma analyticAt_factor_pow_of_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (n : ℕ) (h0 : ∀ k < n, iteratedDeriv k f 0 = 0) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 = iteratedDeriv n f 0 / n.factorial ∧
      ∀ᶠ t in 𝓝 0, f t = t ^ n * u t := by
  let c : ℕ → ℝ := fun k ↦ iteratedDeriv k f 0 / k.factorial
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 :=
    hf.hasFPowerSeriesAt
  obtain ⟨r, hr⟩ := hp
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  have hr₀_rad : (r₀ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    hr₀_lt.trans_le hr.r_le
  obtain ⟨C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℝ c).norm_mul_pow_le_of_lt_radius hr₀_rad
  let q := FormalMultilinearSeries.ofScalars ℝ (fun k ↦ c (k + n))
  have hr₀_real : 0 < (r₀ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr₀_pos)
  have hq_rad : (r₀ : ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound (C / (r₀ : ℝ) ^ n) fun k ↦ ?_
    have hbd := hC (k + n)
    simp only [FormalMultilinearSeries.ofScalars_norm] at hbd
    simp only [q, FormalMultilinearSeries.ofScalars_norm, le_div_iff₀ (pow_pos hr₀_real n)]
    rw [pow_add] at hbd
    linarith [mul_assoc ‖c (k + n)‖ ((r₀ : ℝ) ^ k) ((r₀ : ℝ) ^ n)]
  have hq_pos : 0 < q.radius := lt_of_lt_of_le hr₀_pos hq_rad
  have hq_ball : HasFPowerSeriesOnBall q.sum q 0 q.radius := q.hasFPowerSeriesOnBall hq_pos
  refine ⟨q.sum, hq_ball.analyticAt, ?_, ?_⟩
  · have hsum0 : HasSum (fun k : ℕ ↦ c (k + n) * (0 : ℝ) ^ k) (q.sum 0) :=
      hasSum_ofScalars hq_ball (Metric.mem_eball_self hq_pos)
    have hsingle : HasSum (fun k : ℕ ↦ c (k + n) * (0 : ℝ) ^ k) (c n) := by
      have h0s : HasSum (fun k : ℕ ↦ c (k + n) * (0 : ℝ) ^ k) (c (0 + n) * (0 : ℝ) ^ 0) :=
        hasSum_single (0 : ℕ) fun k hk ↦ by simp [zero_pow hk]
      simpa using h0s
    exact hsum0.unique hsingle
  · filter_upwards [Metric.eball_mem_nhds (0 : ℝ) (lt_min hr.r_pos hq_pos)] with t ht
    have ht_r : t ∈ Metric.eball (0 : ℝ) r := Metric.eball_subset_eball (min_le_left _ _) ht
    have ht_q : t ∈ Metric.eball (0 : ℝ) q.radius :=
      Metric.eball_subset_eball (min_le_right _ _) ht
    have hft : HasSum (fun m : ℕ ↦ c m * t ^ m) (f t) := hasSum_ofScalars hr ht_r
    have hft_shift : HasSum (fun k : ℕ ↦ c (k + n) * t ^ (k + n)) (f t) := by
      have h0sum : ∑ m ∈ Finset.range n, c m * t ^ m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by simp [c, h0 m (Finset.mem_range.mp hm)]
      simpa [h0sum] using (hasSum_nat_add_iff' n).mpr hft
    have hut : HasSum (fun k : ℕ ↦ c (k + n) * t ^ k) (q.sum t) := hasSum_ofScalars hq_ball ht_q
    have hut_mul : HasSum (fun k : ℕ ↦ c (k + n) * t ^ (k + n)) (t ^ n * q.sum t) := by
      convert hut.mul_left (t ^ n) using 1
      ext k; rw [pow_add]; ring
    exact hft_shift.unique hut_mul

private lemma analyticAt_factor_pow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {n : ℕ} {α : ℝ}
    (ho : (fun s ↦ f s - α * s ^ n) =o[𝓝 0] (fun s ↦ s ^ n)) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 = α ∧ ∀ᶠ t in 𝓝 0, f t = t ^ n * u t := by
  let c : ℕ → ℝ := fun k ↦ iteratedDeriv k f 0 / k.factorial
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 :=
    hf.hasFPowerSeriesAt
  have hps_o : (fun s : ℝ ↦ f s - ∑ k ∈ Finset.range (n + 1), c k * s ^ k) =o[𝓝 0]
      (fun s : ℝ ↦ s ^ n) := by
    have hbig := hp.isBigO_sub_partialSum_pow (n + 1)
    have hps_eq : ∀ s : ℝ, (FormalMultilinearSeries.ofScalars ℝ c).partialSum (n + 1) s =
        ∑ k ∈ Finset.range (n + 1), c k * s ^ k := fun s ↦ by
      simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul]
    have hlittle : (fun s : ℝ ↦ ‖s‖ ^ (n + 1)) =o[𝓝 0] (fun s : ℝ ↦ s ^ n) := by
      simpa [Real.norm_eq_abs, abs_pow] using
        (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self n)).norm_left
    exact (hbig.trans_isLittleO hlittle).congr'
      (Filter.Eventually.of_forall fun s ↦ by simp only [hps_eq, zero_add]) (EventuallyEq.refl _ _)
  let d : ℕ → ℝ := fun k ↦ if k = n then α - c k else -c k
  have hsum_o : (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1), d k * s ^ k) =o[𝓝 0]
      (fun s : ℝ ↦ s ^ n) := by
    refine (hps_o.sub ho).congr' (Filter.Eventually.of_forall fun s ↦ ?_) (EventuallyEq.refl _ _)
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt : ∑ k ∈ Finset.range n, d k * s ^ k = -∑ k ∈ Finset.range n, c k * s ^ k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ n := (Finset.mem_range.mp hk).ne
      simp [d, hne]
    rw [hlt]; simp only [d, ↓reduceIte]; ring
  have hd : ∀ k ≤ n, d k = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hsplit : ∀ s : ℝ, ∑ j ∈ Finset.range (n + 1), d j * s ^ j =
          d k * s ^ k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), d j * s ^ j := fun s ↦ by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ n + 1),
          Finset.sum_eq_zero (fun j hj ↦ by
            rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hk), zero_mul]),
          zero_add, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < n + 1)]
      have hrem_o : (fun s : ℝ ↦ ∑ j ∈ Finset.Ico (k + 1) (n + 1), d j * s ^ j) =o[𝓝 0]
          (fun s : ℝ ↦ s ^ k) :=
        Asymptotics.IsLittleO.fun_sum fun j hj ↦
          (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ)
            (Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1)).const_mul_left _
      have hmain_o : (fun s : ℝ ↦ d k * s ^ k) =o[𝓝 0] (fun s : ℝ ↦ s ^ k) :=
        ((hsum_o.trans_isBigO (isBigO_pow_pow_zero hk)).sub hrem_o).congr'
          (Filter.Eventually.of_forall fun s ↦ by simp [hsplit s]) (EventuallyEq.refl _ _)
      exact eq_zero_of_mul_pow_isLittleO hmain_o
  have hc_lt : ∀ k < n, iteratedDeriv k f 0 = 0 := fun k hk ↦ by
    have hdk := hd k hk.le
    simp only [d, ite_eq_right_iff.mpr fun h ↦ absurd h hk.ne, neg_eq_zero] at hdk
    exact (div_eq_zero_iff.mp hdk).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hcn : c n = α := by
    have hdn := hd n le_rfl
    simp only [d, ↓reduceIte, sub_eq_zero] at hdn
    exact hdn.symm
  obtain ⟨u, hu, hu0, hev⟩ := analyticAt_factor_pow_of_iteratedDeriv hf n hc_lt
  exact ⟨u, hu, hu0.trans hcn, hev⟩

private lemma sum_range_mul_fin {m : ℕ} (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ j : Fin m, g (m * k + j) = ∑ n ∈ Finset.range (m * N), g n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, mul_add, mul_one, Finset.sum_range_add]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j ↦ g (m * N + j)) m

private lemma analyticAt_mod_decomp {m : ℕ} (hm : 1 ≤ m) {η : ℝ → ℝ} (hη : AnalyticAt ℝ η 0) :
    ∃ f : Fin m → ℝ → ℝ, (∀ j, AnalyticAt ℝ (f j) 0) ∧
      ∀ᶠ s in 𝓝 0, η s = ∑ j : Fin m, s ^ (j : ℕ) * f j (s ^ m) := by
  let c : ℕ → ℝ := fun n ↦ iteratedDeriv n η 0 / n.factorial
  have hp : HasFPowerSeriesAt η (FormalMultilinearSeries.ofScalars ℝ c) 0 :=
    hη.hasFPowerSeriesAt
  obtain ⟨r, hr⟩ := hp
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  have hr₀_rad : (r₀ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    hr₀_lt.trans_le hr.r_le
  obtain ⟨C, -, hC⟩ :=
    (FormalMultilinearSeries.ofScalars ℝ c).norm_mul_pow_le_of_lt_radius hr₀_rad
  let q : Fin m → FormalMultilinearSeries ℝ ℝ ℝ := fun j ↦
    FormalMultilinearSeries.ofScalars ℝ (fun k ↦ c (m * k + j))
  have hr₀_nn : 0 < r₀ := ENNReal.coe_pos.mp hr₀_pos
  have hr₀_real : 0 < (r₀ : ℝ) := NNReal.coe_pos.mpr hr₀_nn
  let ρ : ℝ≥0 := r₀ ^ m
  have hρ_pos : (0 : ℝ≥0∞) < ρ := ENNReal.coe_pos.mpr (pow_pos hr₀_nn m)
  have hq_rad : ∀ j : Fin m, (ρ : ℝ≥0∞) ≤ (q j).radius := fun j ↦ by
    refine (q j).le_radius_of_bound (C / (r₀ : ℝ) ^ (j : ℕ)) fun k ↦ ?_
    have hbd := hC (m * k + j)
    simp only [FormalMultilinearSeries.ofScalars_norm] at hbd
    simp only [q, FormalMultilinearSeries.ofScalars_norm, le_div_iff₀ (pow_pos hr₀_real j)]
    rw [pow_add, pow_mul] at hbd
    calc ‖c (m * k + j)‖ * (ρ : ℝ) ^ k * (r₀ : ℝ) ^ (j : ℕ)
        = ‖c (m * k + j)‖ * (((r₀ : ℝ) ^ m) ^ k * (r₀ : ℝ) ^ (j : ℕ)) := by
          simp only [ρ, NNReal.coe_pow]; ring
      _ ≤ C := hbd
  have hq_ball : ∀ j : Fin m, HasFPowerSeriesOnBall (q j).sum (q j) 0 (q j).radius := fun j ↦
    (q j).hasFPowerSeriesOnBall (lt_of_lt_of_le hρ_pos (hq_rad j))
  refine ⟨fun j ↦ (q j).sum, fun j ↦ (hq_ball j).analyticAt, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_real] with s hs
  have hs_nn : ‖s‖₊ < r₀ := NNReal.coe_lt_coe.mp (by simpa [dist_zero_right] using hs)
  have hs_r : s ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact (ENNReal.coe_lt_coe.mpr hs_nn).trans hr₀_lt
  have hsm_q : ∀ j : Fin m, s ^ m ∈ Metric.eball (0 : ℝ) (q j).radius := fun j ↦ by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, nnNorm_pow]
    exact (ENNReal.coe_lt_coe.mpr (pow_lt_pow_left₀ hs_nn (by positivity)
      (by omega : m ≠ 0))).trans_le (hq_rad j)
  have hη_sum : HasSum (fun n : ℕ ↦ c n * s ^ n) (η s) := hasSum_ofScalars hr hs_r
  have h_block : HasSum (fun k : ℕ ↦ ∑ j : Fin m, c (m * k + j) * s ^ (m * k + j))
      (∑ j : Fin m, s ^ (j : ℕ) * (q j).sum (s ^ m)) := by
    refine hasSum_sum fun j _ ↦ ?_
    have hj := (hasSum_ofScalars (hq_ball j) (hsm_q j)).mul_left (s ^ (j : ℕ))
    convert hj using 1
    ext k; rw [pow_add, pow_mul]; ring
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (m * N), c n * s ^ n) atTop (𝓝 (η s)) :=
    hη_sum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun N hN ↦ le_trans hN (Nat.le_mul_of_pos_left N hm)⟩)
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (m * N), c n * s ^ n) atTop
      (𝓝 (∑ j : Fin m, s ^ (j : ℕ) * (q j).sum (s ^ m))) := by
    simpa [sum_range_mul_fin (fun n ↦ c n * s ^ n)] using h_block.tendsto_sum_nat
  exact tendsto_nhds_unique ht1 ht2

/-! ### Local Analytic Roots, 1D Inverse, and Planar Map Helpers -/

private def localRootOne (n : ℕ) (hn : 1 ≤ n) : ℝ → ℝ :=
  have hpw : AnalyticAt ℝ (fun w : ℝ ↦ w ^ n) 1 := analyticAt_id.pow n
  have hpw' : deriv (fun w : ℝ ↦ w ^ n) 1 ≠ 0 := by
    rw [(hasDerivAt_pow n (1 : ℝ)).deriv, one_pow, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  hpw.hasStrictDerivAt.localInverse (fun w ↦ w ^ n) (deriv (fun w ↦ w ^ n) 1) 1 hpw'

private lemma localRootOne_analyticAt (n : ℕ) (hn : 1 ≤ n) :
    AnalyticAt ℝ (localRootOne n hn) 1 := by
  have hpw : AnalyticAt ℝ (fun w : ℝ ↦ w ^ n) 1 := analyticAt_id.pow n
  have hpw' : deriv (fun w : ℝ ↦ w ^ n) 1 ≠ 0 := by
    rw [(hasDerivAt_pow n (1 : ℝ)).deriv, one_pow, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  simpa [localRootOne] using hpw.analyticAt_localInverse hpw'

private lemma localRootOne_one (n : ℕ) (hn : 1 ≤ n) : localRootOne n hn 1 = 1 := by
  have hpw : AnalyticAt ℝ (fun w : ℝ ↦ w ^ n) 1 := analyticAt_id.pow n
  have hpw' : deriv (fun w : ℝ ↦ w ^ n) 1 ≠ 0 := by
    rw [(hasDerivAt_pow n (1 : ℝ)).deriv, one_pow, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  simpa [localRootOne] using (hpw.hasStrictDerivAt.eventually_left_inverse hpw').self_of_nhds

private lemma localRootOne_pow (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ z in 𝓝 (1 : ℝ), localRootOne n hn z ^ n = z := by
  have hpw : AnalyticAt ℝ (fun w : ℝ ↦ w ^ n) 1 := analyticAt_id.pow n
  have hpw' : deriv (fun w : ℝ ↦ w ^ n) 1 ≠ 0 := by
    rw [(hasDerivAt_pow n (1 : ℝ)).deriv, one_pow, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  simpa [localRootOne] using hpw.hasStrictDerivAt.eventually_right_inverse hpw'

private lemma analyticAt_localInverse_zero {S : ℝ → ℝ} (hS : AnalyticAt ℝ S 0) (hS0 : S 0 = 0)
    (hS' : deriv S 0 ≠ 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧ deriv R 0 = (deriv S 0)⁻¹ ∧
      (∀ᶠ t in 𝓝 0, R (S t) = t) ∧ (∀ᶠ s in 𝓝 0, S (R s) = s) := by
  let R := hS.hasStrictDerivAt.localInverse S (deriv S 0) 0 hS'
  refine ⟨R, hS0 ▸ hS.analyticAt_localInverse hS', ?_, ?_,
    hS.hasStrictDerivAt.eventually_left_inverse hS', ?_⟩
  · simpa [R, hS0] using (hS.hasStrictDerivAt.eventually_left_inverse hS').self_of_nhds
  · have hd := hS.hasStrictDerivAt.to_localInverse hS'
    rw [hS0] at hd
    exact hd.hasDerivAt.deriv
  · simpa [R, hS0] using hS.hasStrictDerivAt.eventually_right_inverse hS'

private lemma cusp_reparam_prep {φ ψ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0)
    {n : ℕ} (hn : 1 ≤ n) (hcusp : HasCuspOrderAt (planarCurve φ ψ) n 0) :
    ∃ (α β : ℝ) (S R w : ℝ → ℝ),
      α ≠ 0 ∧ β ≠ 0 ∧
      AnalyticAt ℝ S 0 ∧ S 0 = 0 ∧ deriv S 0 = 1 ∧ (∀ᶠ t in 𝓝 0, α⁻¹ * φ t = S t ^ n) ∧
      AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧ (∀ᶠ t in 𝓝 0, R (S t) = t) ∧
      AnalyticAt ℝ w 0 ∧ w 0 = 1 ∧ (∀ᶠ s in 𝓝 0, β⁻¹ * ψ (R s) = s ^ (n + 1) * w s) := by
  obtain ⟨α, β, hαβ, hoφ, hoψ⟩ := (hasCuspOrderAt_planarCurve_iff φ ψ n 0).mp hcusp
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  simp only [zero_add] at hoφ hoψ
  obtain ⟨u, hu, hu0, hφ_eq⟩ := analyticAt_factor_pow hφ hoφ
  obtain ⟨v, hv, hv0, hψ_eq⟩ := analyticAt_factor_pow hψ hoψ
  let root1 := localRootOne n hn
  let r : ℝ → ℝ := fun t ↦ root1 (α⁻¹ * u t)
  have hr_an : AnalyticAt ℝ r 0 :=
    (localRootOne_analyticAt n hn).comp_of_eq (analyticAt_const.mul hu) (by simp [hu0, hα])
  have hr0 : r 0 = 1 := by
    dsimp [r, root1]; rw [hu0, inv_mul_cancel₀ hα, localRootOne_one n hn]
  have hr_pow : ∀ᶠ t in 𝓝 (0 : ℝ), r t ^ n = α⁻¹ * u t := by
    have h1 : α⁻¹ * u 0 = 1 := by rw [hu0, inv_mul_cancel₀ hα]
    have h := ((analyticAt_const (v := α⁻¹)).mul hu).continuousAt.tendsto
    change Tendsto (fun t ↦ α⁻¹ * u t) (𝓝 0) (𝓝 (α⁻¹ * u 0)) at h
    rw [h1] at h
    exact h.eventually (localRootOne_pow n hn)
  let S : ℝ → ℝ := fun t ↦ t * r t
  have hS_an : AnalyticAt ℝ S 0 := analyticAt_id.mul hr_an
  have hS0 : S 0 = 0 := by simp [S]
  have hS' : deriv S 0 = 1 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).mul hr_an.differentiableAt.hasDerivAt).deriv
    change deriv (fun t ↦ t * r t) 0 = _ at hd
    rw [hd]; simp [hr0]
  have hφ_S : ∀ᶠ t in 𝓝 (0 : ℝ), α⁻¹ * φ t = S t ^ n := by
    filter_upwards [hφ_eq, hr_pow] with t ht hrt
    rw [ht, show S t ^ n = t ^ n * r t ^ n by dsimp [S]; ring, hrt]; ring
  obtain ⟨R, hR_an, hR0, hR', hRS, -⟩ :=
    analyticAt_localInverse_zero hS_an hS0 (by rw [hS']; exact one_ne_zero)
  have hR_o : (fun s ↦ R s - 1 * s ^ 1) =o[𝓝 0] (fun s ↦ s ^ 1) := by
    have hR1 : deriv R 0 = 1 := by rw [hR', hS', inv_one]
    have hd : HasDerivAt R 1 0 := hR1 ▸ hR_an.differentiableAt.hasDerivAt
    simpa [hR0, pow_one, mul_comm] using hd.isLittleO
  obtain ⟨r₁, hr₁_an, hr₁0, hR_fac⟩ := analyticAt_factor_pow hR_an hR_o
  let w : ℝ → ℝ := fun s ↦ β⁻¹ * (r₁ s ^ (n + 1) * v (R s))
  have hw_an : AnalyticAt ℝ w 0 :=
    analyticAt_const.mul ((hr₁_an.pow (n + 1)).mul (hv.comp_of_eq hR_an hR0))
  have hw0 : w 0 = 1 := by simp [w, hr₁0, hR0, hv0, hβ]
  have hψ_R : ∀ᶠ s in 𝓝 (0 : ℝ), β⁻¹ * ψ (R s) = s ^ (n + 1) * w s := by
    have htend : Tendsto R (𝓝 0) (𝓝 0) := by simpa [hR0] using hR_an.continuousAt.tendsto
    have hR_ψ := htend.eventually hψ_eq
    filter_upwards [hR_fac, hR_ψ] with s hRs hψR
    dsimp only [w]
    rw [hψR, hRs, pow_one]; ring
  exact ⟨α, β, S, R, w, hα, hβ, hS_an, hS0, hS', hφ_S, hR_an, hR0, hRS, hw_an, hw0, hψ_R⟩

private def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma planarVec_eq_add_smul (a b : ℝ) :
    !₂[a, b] =
      a • EuclideanSpace.basisFun (Fin 2) ℝ 0 + b • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma planarCurve_continuousAt {φ ψ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 0)
    (hψ : AnalyticAt ℝ ψ 0) : ContinuousAt (planarCurve φ ψ) 0 := by
  have hfun : planarCurve φ ψ = fun t ↦
      φ t • EuclideanSpace.basisFun (Fin 2) ℝ 0 + ψ t • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
    funext fun t ↦ by rw [planarCurve_def]; dsimp only; exact planarVec_eq_add_smul (φ t) (ψ t)
  rw [hfun]
  exact (hφ.continuousAt.smul continuousAt_const).add (hψ.continuousAt.smul continuousAt_const)

private lemma analyticAt_planarVec {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hF : AnalyticAt ℝ F p₀) (hG : AnalyticAt ℝ G p₀) :
    AnalyticAt ℝ (fun p ↦ !₂[F p, G p]) p₀ := by
  have hfun : (fun p ↦ !₂[F p, G p]) = fun p ↦
      F p • EuclideanSpace.basisFun (Fin 2) ℝ 0 + G p • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
    funext fun p ↦ planarVec_eq_add_smul (F p) (G p)
  rw [hfun]
  exact (hF.smul analyticAt_const).add (hG.smul analyticAt_const)

private lemma hasFDerivAt_planarVec {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    {F' G' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hF : HasFDerivAt F F' p₀) (hG : HasFDerivAt G G' p₀) :
    HasFDerivAt (fun p ↦ !₂[F p, G p])
      (F'.smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        G'.smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)) p₀ := by
  have hfun : (fun p ↦ !₂[F p, G p]) = fun p ↦
      F p • EuclideanSpace.basisFun (Fin 2) ℝ 0 + G p • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
    funext fun p ↦ planarVec_eq_add_smul (F p) (G p)
  rw [hfun]
  exact (hF.smul_const _).add (hG.smul_const _)

private lemma hasFDerivAt_div_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {num den : E → ℝ} {num' den' : E →L[ℝ] ℝ} {p₀ : E}
    (hnum : HasFDerivAt num num' p₀) (hden : HasFDerivAt den den' p₀)
    (hnum0 : num p₀ = 0) (hden0 : den p₀ ≠ 0) :
    HasFDerivAt (fun p ↦ num p / den p) ((den p₀)⁻¹ • num') p₀ := by
  have hinv := (hasFDerivAt_inv hden0).comp p₀ hden
  refine ((hnum.mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ div_eq_mul_inv (num p) (den p))).congr_fderiv ?_
  ext p
  simp [hnum0]

/-! ### Real-Analytic Normal Form for Cusps of Order Two -/

private def diagScaleEquiv (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ !₂[α⁻¹ * p 0, β⁻¹ * p 1]
      invFun := fun q ↦ !₂[α * q 0, β * q 1]
      left_inv := fun p ↦ by ext i; fin_cases i <;> simp [hα, hβ]
      right_inv := fun q ↦ by ext i; fin_cases i <;> simp [hα, hβ]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Any real-analytic planar curve with a cusp of order `2` at `0` is brought to the normal form
`t ↦ (τ(t)^2, τ(t)^3)` near `0` by a real-analytic local diffeomorphism on
`EuclideanSpace ℝ (Fin 2)` and a real-analytic local reparametrization `τ` with `τ 0 = 0` and
`deriv τ 0 ≠ 0`. -/
theorem cuspOrderTwo_analyticNormalForm {φ ψ : ℝ → ℝ}
    (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0)
    (hcusp : HasCuspOrderAt (planarCurve φ ψ) 2 0) :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : ℝ → ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      AnalyticAt ℝ Φ 0 ∧ AnalyticAt ℝ Φ.symm 0 ∧
      AnalyticAt ℝ τ 0 ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Φ (planarCurve φ ψ t) = !₂[τ t ^ 2, τ t ^ 3] := by
  obtain ⟨α, β, S, R, w, hα, hβ, hS_an, hS0, hS', hφ_S, -, -, hRS, hw_an, hw0, hψ_R⟩ :=
    cusp_reparam_prep hφ hψ (by decide) hcusp
  obtain ⟨f₂, hf₂_an, hw_decomp⟩ := analyticAt_mod_decomp (m := 2) (by decide) hw_an
  let B : ℝ → ℝ := f₂ 0
  let A₁ : ℝ → ℝ := f₂ 1
  have hB_an : AnalyticAt ℝ B 0 := hf₂_an 0
  have hA₁_an : AnalyticAt ℝ A₁ 0 := hf₂_an 1
  have hB0 : B 0 = 1 := by
    have h0 := hw_decomp.self_of_nhds
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
      zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] at h0
    dsimp only [B]; rw [← h0, hw0]
  have hψ₁_decomp : ∀ᶠ s in 𝓝 (0 : ℝ),
      β⁻¹ * ψ (R s) = (s ^ 2) ^ 2 * A₁ (s ^ 2) + s ^ 3 * B (s ^ 2) := by
    filter_upwards [hψ_R, hw_decomp] with s hψs hws
    rw [hψs, hws, Fin.sum_univ_two]
    dsimp only [B, A₁]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
    ring
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ α⁻¹ * coordProj 0 p
  let A₁F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ F p ^ 2 * A₁ (F p)
  let BF : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ B (F p)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (β⁻¹ * coordProj 1 p - A₁F p) / BF p
  have hF_an : AnalyticAt ℝ F 0 := analyticAt_const.mul ((coordProj 0).analyticAt 0)
  have hF0 : F 0 = 0 := by simp [F]
  have hA₁F_an : AnalyticAt ℝ A₁F 0 := (hF_an.pow 2).mul (hA₁_an.comp_of_eq hF_an hF0)
  have hBF_an : AnalyticAt ℝ BF 0 := hB_an.comp_of_eq hF_an hF0
  have hBF0 : BF 0 = 1 := by simp [BF, hF0, hB0]
  have hG_an : AnalyticAt ℝ G 0 :=
    ((analyticAt_const.mul ((coordProj 1).analyticAt 0)).sub hA₁F_an).div hBF_an
      (by rw [hBF0]; exact one_ne_zero)
  let Φ_fun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[F p, G p]
  have hΦ_an : AnalyticAt ℝ Φ_fun 0 := analyticAt_planarVec hF_an hG_an
  have hΦ0 : Φ_fun 0 = 0 := by ext i; fin_cases i <;> simp [Φ_fun, F, G, A₁F]
  let L := diagScaleEquiv α β hα hβ
  have hF_fd : HasFDerivAt F (α⁻¹ • coordProj 0) 0 := (coordProj 0).hasFDerivAt.const_mul α⁻¹
  have hA₁F_fd : HasFDerivAt A₁F (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have hFsq_fd : HasFDerivAt (fun p ↦ F p ^ 2) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa [hF0] using hF_fd.pow 2
    have hA_diff := (hA₁_an.comp_of_eq hF_an hF0).differentiableAt.hasFDerivAt
    exact (hFsq_fd.mul hA_diff).congr_fderiv (by ext p; simp [hF0])
  have hG_fd : HasFDerivAt G (β⁻¹ • coordProj 1) 0 := by
    have hnum_fd : HasFDerivAt (fun p ↦ β⁻¹ * coordProj 1 p - A₁F p) (β⁻¹ • coordProj 1) 0 :=
      (((coordProj 1).hasFDerivAt.const_mul β⁻¹).sub hA₁F_fd).congr_fderiv (by ext p; simp)
    exact (hasFDerivAt_div_of_zero hnum_fd hBF_an.differentiableAt.hasFDerivAt
      (by simp [A₁F, hF0]) (by rw [hBF0]; exact one_ne_zero)).congr_fderiv
      (by ext p; simp [hBF0])
  have hΦ_fd :
      HasFDerivAt Φ_fun (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    refine (hasFDerivAt_planarVec hF_fd hG_fd).congr_fderiv ?_
    ext p i; fin_cases i <;>
      simp [L, diagScaleEquiv, coordProj, EuclideanSpace.basisFun_apply]
  obtain ⟨Φ, hΦ_coe, h0_src, -, -, hΦ_symm⟩ :=
    hΦ_an.exists_openPartialHomeomorph hΦ_fd.fderiv Filter.univ_mem
  refine ⟨Φ, S, h0_src, ?_, ?_, ?_, hS_an, hS0, by rw [hS']; exact one_ne_zero, ?_⟩
  · simpa [hΦ0] using congrFun hΦ_coe 0
  · exact hΦ_an.congr (EventuallyEq.of_eq hΦ_coe.symm)
  · have h0_tgt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.target := by
      rw [show (0 : EuclideanSpace ℝ (Fin 2)) = Φ 0 by simp [congrFun hΦ_coe 0, hΦ0]]
      exact Φ.map_source h0_src
    exact hΦ_symm 0 h0_tgt
  · have hS_tend : Tendsto S (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [hS0] using hS_an.continuousAt.tendsto
    have hψ_S := hS_tend.eventually hψ₁_decomp
    have hS2_tend : Tendsto (fun t ↦ S t ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun t ↦ S t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (S 0 ^ 2)) :=
        (hS_an.continuousAt.pow 2).tendsto
      rwa [hS0, zero_pow (by decide : 2 ≠ 0)] at ht
    have hB_nz : ∀ᶠ t in 𝓝 (0 : ℝ), B (S t ^ 2) ≠ 0 :=
      hS2_tend.eventually (hB_an.continuousAt.eventually_ne (by rw [hB0]; exact one_ne_zero))
    filter_upwards [hφ_S, hRS, hψ_S, hB_nz] with t hφt hRSt hψSt hBt
    have hψ_val : β⁻¹ * ψ t = (S t ^ 2) ^ 2 * A₁ (S t ^ 2) + S t ^ 3 * B (S t ^ 2) := by
      simpa [hRSt] using hψSt
    have hF_val : F (planarCurve φ ψ t) = S t ^ 2 := by simpa [F, coordProj] using hφt
    have hG_val : G (planarCurve φ ψ t) = S t ^ 3 := by
      dsimp only [G, A₁F, BF]
      rw [hF_val, show coordProj 1 (planarCurve φ ψ t) = ψ t by simp [coordProj], hψ_val]
      field_simp [hBt]; ring
    rw [congrFun hΦ_coe (planarCurve φ ψ t)]
    ext i; fin_cases i
    · exact hF_val
    · exact hG_val

/-! ### Real-Analytic Normal Form for Cusps of Order Three -/

private def shearScaleEquiv (α β μ : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ !₂[α⁻¹ * p 0 + μ * β⁻¹ * p 1, β⁻¹ * p 1]
      invFun := fun q ↦ !₂[α * (q 0 - μ * q 1), β * q 1]
      left_inv := fun p ↦ by
        ext i; fin_cases i
        · simp; field_simp [hα, hβ]; ring
        · simp [hβ]
      right_inv := fun q ↦ by
        ext i; fin_cases i
        · simp; field_simp [hα, hβ]; ring
        · simp [hβ]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Any real-analytic planar curve with a cusp of order `3` at `0` is brought to the normal form
`t ↦ (τ(t)^3, τ(t)^4)` near `0` by a real-analytic local diffeomorphism on
`EuclideanSpace ℝ (Fin 2)` and a real-analytic local reparametrization `τ` with `τ 0 = 0` and
`deriv τ 0 ≠ 0`. -/
theorem cuspOrderThree_analyticNormalForm {φ ψ : ℝ → ℝ}
    (hφ : AnalyticAt ℝ φ 0) (hψ : AnalyticAt ℝ ψ 0)
    (hcusp : HasCuspOrderAt (planarCurve φ ψ) 3 0) :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : ℝ → ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      AnalyticAt ℝ Φ 0 ∧ AnalyticAt ℝ Φ.symm 0 ∧
      AnalyticAt ℝ τ 0 ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Φ (planarCurve φ ψ t) = !₂[τ t ^ 3, τ t ^ 4] := by
  obtain ⟨α, β, S, R, w₂, hα, hβ, hS_an, hS0, hS', hφ_S, -, hR0, hRS, hw₂_an, hw₂0, hψ₂_eq⟩ :=
    cusp_reparam_prep hφ hψ (by decide) hcusp
  let ψ₂ : ℝ → ℝ := fun s ↦ β⁻¹ * ψ (R s)
  let cbrt1 := localRootOne 3 (by decide)
  have hcbrt1_an : AnalyticAt ℝ cbrt1 1 := localRootOne_analyticAt 3 (by decide)
  have hcbrt1_1 : cbrt1 1 = 1 := localRootOne_one 3 (by decide)
  have hcbrt1_cube : ∀ᶠ z in 𝓝 (1 : ℝ), cbrt1 z ^ 3 = z := localRootOne_pow 3 (by decide)
  let μ : ℝ := (3 / 4 : ℝ) * deriv w₂ 0
  let g : ℝ → ℝ := fun s ↦ cbrt1 (1 + μ * s * w₂ s)
  have hg_arg_an : AnalyticAt ℝ (fun s ↦ 1 + μ * s * w₂ s) 0 :=
    analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul hw₂_an)
  have hg_arg0 : (1 + μ * (0 : ℝ) * w₂ 0) = 1 := by simp
  have hg_an : AnalyticAt ℝ g 0 := hcbrt1_an.comp_of_eq hg_arg_an hg_arg0
  have hg0 : g 0 = 1 := by simp [g, hcbrt1_1]
  have hg_cube : ∀ᶠ s in 𝓝 (0 : ℝ), g s ^ 3 = 1 + μ * s * w₂ s :=
    hg_arg_an.continuousAt.tendsto.eventually (by simpa [hg_arg0] using hcbrt1_cube)
  have hg_deriv : deriv g 0 = μ / 3 := by
    have hev_deriv : deriv (fun s ↦ g s ^ 3) 0 = deriv (fun s ↦ 1 + μ * s * w₂ s) 0 :=
      EventuallyEq.deriv_eq hg_cube
    have hd1 : HasDerivAt (fun s ↦ g s ^ 3) (3 * g 0 ^ 2 * deriv g 0) 0 :=
      (hg_an.differentiableAt.hasDerivAt).pow 3
    have hd2 : HasDerivAt (fun s ↦ 1 + μ * s * w₂ s) μ 0 := by
      have hm := (hasDerivAt_id (0 : ℝ)).const_mul μ
      simpa [hw₂0] using (hm.mul hw₂_an.differentiableAt.hasDerivAt).const_add 1
    rw [hd1.deriv, hd2.deriv, hg0] at hev_deriv
    linarith
  let T₀ : ℝ → ℝ := fun s ↦ s * g s
  have hT₀_an : AnalyticAt ℝ T₀ 0 := analyticAt_id.mul hg_an
  have hT₀0 : T₀ 0 = 0 := by simp [T₀]
  have hT₀' : deriv T₀ 0 = 1 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).mul hg_an.differentiableAt.hasDerivAt).deriv
    change deriv (fun s ↦ s * g s) 0 = _ at hd
    rw [hd]; simp [hg0]
  have hT₀_cube : ∀ᶠ s in 𝓝 (0 : ℝ), T₀ s ^ 3 = s ^ 3 + μ * ψ₂ s := by
    filter_upwards [hg_cube, hψ₂_eq] with s hgs hψs
    rw [show T₀ s ^ 3 = s ^ 3 * g s ^ 3 by dsimp [T₀]; ring, hgs]
    dsimp only [ψ₂]; rw [hψs]; ring
  let h_diff : ℝ → ℝ := fun s ↦ w₂ s - g s ^ 4
  have hh_an : AnalyticAt ℝ h_diff 0 := hw₂_an.sub (hg_an.pow 4)
  have hh_lt2 : ∀ k < 2, iteratedDeriv k h_diff 0 = 0 := fun k hk ↦ by
    interval_cases k
    · simp [h_diff, hw₂0, hg0]
    · rw [iteratedDeriv_one]
      have hd : HasDerivAt h_diff (deriv w₂ 0 - 4 * g 0 ^ 3 * deriv g 0) 0 :=
        hw₂_an.differentiableAt.hasDerivAt.sub ((hg_an.differentiableAt.hasDerivAt).pow 4)
      rw [hd.deriv, hg0, hg_deriv]
      dsimp only [μ]; ring
  obtain ⟨q, hq_an, -, hq_eq⟩ := analyticAt_factor_pow_of_iteratedDeriv hh_an 2 hh_lt2
  obtain ⟨R₀, hR₀_an, hR₀0, -, hR₀T₀, hT₀R₀⟩ :=
    analyticAt_localInverse_zero hT₀_an hT₀0 (by rw [hT₀']; exact one_ne_zero)
  obtain ⟨k₀, hk₀_an, -, hk₀_eq⟩ :=
    analyticAt_factor_pow_of_iteratedDeriv hR₀_an 1 (fun k hk ↦ by
      have : k = 0 := by omega
      subst this; simpa using hR₀0)
  let η : ℝ → ℝ := fun u ↦ ψ₂ (R₀ u)
  let η₁ : ℝ → ℝ := fun u ↦ k₀ u ^ 6 * q (R₀ u)
  have hη₁_an : AnalyticAt ℝ η₁ 0 := (hk₀_an.pow 6).mul (hq_an.comp_of_eq hR₀_an hR₀0)
  have hη_eq : ∀ᶠ u in 𝓝 (0 : ℝ), η u = u ^ 4 + u ^ 6 * η₁ u := by
    have hψ_R₀ := hR₀_an.continuousAt.tendsto.eventually (by simpa [hR₀0] using hψ₂_eq)
    have hq_R₀ := hR₀_an.continuousAt.tendsto.eventually (by simpa [hR₀0] using hq_eq)
    filter_upwards [hT₀R₀, hk₀_eq, hψ_R₀, hq_R₀] with u hTu hk u_ψ u_q
    have hψ_sub : ψ₂ (R₀ u) - T₀ (R₀ u) ^ 4 = R₀ u ^ 6 * q (R₀ u) := by
      have huψ : ψ₂ (R₀ u) = R₀ u ^ 4 * w₂ (R₀ u) := u_ψ
      rw [huψ, show T₀ (R₀ u) ^ 4 = R₀ u ^ 4 * g (R₀ u) ^ 4 by dsimp [T₀]; ring]
      have hsub : w₂ (R₀ u) - g (R₀ u) ^ 4 = R₀ u ^ 2 * q (R₀ u) := u_q
      calc R₀ u ^ 4 * w₂ (R₀ u) - R₀ u ^ 4 * g (R₀ u) ^ 4
          = R₀ u ^ 4 * (w₂ (R₀ u) - g (R₀ u) ^ 4) := by ring
        _ = R₀ u ^ 4 * (R₀ u ^ 2 * q (R₀ u)) := by rw [hsub]
        _ = R₀ u ^ 6 * q (R₀ u) := by ring
    dsimp only [η, η₁]
    rw [show ψ₂ (R₀ u) = T₀ (R₀ u) ^ 4 + R₀ u ^ 6 * q (R₀ u) by linarith, hTu, hk, pow_one]
    ring
  obtain ⟨f₃, hf₃_an, hη₁_decomp⟩ := analyticAt_mod_decomp (m := 3) (by decide) hη₁_an
  let A : ℝ → ℝ := f₃ 0
  let B : ℝ → ℝ := f₃ 1
  let C : ℝ → ℝ := f₃ 2
  have hA_an : AnalyticAt ℝ A 0 := hf₃_an 0
  have hB_an : AnalyticAt ℝ B 0 := hf₃_an 1
  have hC_an : AnalyticAt ℝ C 0 := hf₃_an 2
  have hη_decomp : ∀ᶠ u in 𝓝 (0 : ℝ),
      η u = u ^ 4 + (u ^ 3) ^ 2 * A (u ^ 3) + u ^ 4 * (u ^ 3 * B (u ^ 3)) +
        (u ^ 4) ^ 2 * C (u ^ 3) := by
    filter_upwards [hη_eq, hη₁_decomp] with u hηu hη₁u
    rw [hηu, hη₁u, Fin.sum_univ_three]
    dsimp only [A, B, C]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two]
    ring
  let sqrt1 := localRootOne 2 (by decide)
  have hsqrt1_an : AnalyticAt ℝ sqrt1 1 := localRootOne_analyticAt 2 (by decide)
  have hsqrt1_1 : sqrt1 1 = 1 := localRootOne_one 2 (by decide)
  have hsqrt1_sq : ∀ᶠ z in 𝓝 (1 : ℝ), sqrt1 z ^ 2 = z := localRootOne_pow 2 (by decide)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ α⁻¹ * coordProj 0 p + μ * β⁻¹ * coordProj 1 p
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ β⁻¹ * coordProj 1 p
  let α_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + F p * B (F p)
  let β_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ C (F p)
  let γ₀_fn : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ F p ^ 2 * A (F p) - Q p
  let Δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -4 * β_fn p * γ₀_fn p / α_fn p ^ 2
  let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ α_fn p * (1 + sqrt1 (1 + Δ p))
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -2 * γ₀_fn p / D p
  have hF_an : AnalyticAt ℝ F 0 :=
    (analyticAt_const.mul ((coordProj 0).analyticAt 0)).add
      (analyticAt_const.mul ((coordProj 1).analyticAt 0))
  have hQ_an : AnalyticAt ℝ Q 0 := analyticAt_const.mul ((coordProj 1).analyticAt 0)
  have hF0 : F 0 = 0 := by simp [F]
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hα_an : AnalyticAt ℝ α_fn 0 :=
    analyticAt_const.add (hF_an.mul (hB_an.comp_of_eq hF_an hF0))
  have hα0 : α_fn 0 = 1 := by simp [α_fn, hF0]
  have hβ_an : AnalyticAt ℝ β_fn 0 := hC_an.comp_of_eq hF_an hF0
  have hγ₀_an : AnalyticAt ℝ γ₀_fn 0 :=
    ((hF_an.pow 2).mul (hA_an.comp_of_eq hF_an hF0)).sub hQ_an
  have hγ₀0 : γ₀_fn 0 = 0 := by simp [γ₀_fn, hF0, hQ0]
  have hΔ_an : AnalyticAt ℝ Δ 0 :=
    ((analyticAt_const.mul hβ_an).mul hγ₀_an).div (hα_an.pow 2) (by simp [hα0])
  have hΔ0 : Δ 0 = 0 := by simp [Δ, hγ₀0]
  have hsqrt_an : AnalyticAt ℝ (fun p ↦ sqrt1 (1 + Δ p)) 0 :=
    hsqrt1_an.comp_of_eq (analyticAt_const.add hΔ_an) (by simp [hΔ0])
  have hD_an : AnalyticAt ℝ D 0 := hα_an.mul (analyticAt_const.add hsqrt_an)
  have hD0 : D 0 = 2 := by simp [D, hα0, hΔ0, hsqrt1_1]; norm_num
  have hG_an : AnalyticAt ℝ G 0 :=
    (analyticAt_const.mul hγ₀_an).div hD_an (by rw [hD0]; norm_num)
  let Φ_fun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ !₂[F p, G p]
  have hΦ_an : AnalyticAt ℝ Φ_fun 0 := analyticAt_planarVec hF_an hG_an
  have hΦ0 : Φ_fun 0 = 0 := by ext i; fin_cases i <;> simp [Φ_fun, F, G, γ₀_fn, Q]
  have hF_fd : HasFDerivAt F (α⁻¹ • coordProj 0 + (μ * β⁻¹) • coordProj 1) 0 :=
    ((coordProj 0).hasFDerivAt.const_mul α⁻¹).add ((coordProj 1).hasFDerivAt.const_mul (μ * β⁻¹))
  have hγ₀_fd : HasFDerivAt γ₀_fn (-(β⁻¹ • coordProj 1)) 0 := by
    have hFsqA_fd : HasFDerivAt (fun p ↦ F p ^ 2 * A (F p))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      have hFsq_fd : HasFDerivAt (fun p ↦ F p ^ 2) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
        simpa [hF0] using hF_fd.pow 2
      have hA_diff := (hA_an.comp_of_eq hF_an hF0).differentiableAt.hasFDerivAt
      exact (hFsq_fd.mul hA_diff).congr_fderiv (by ext p; simp [hF0])
    have hQ_fd : HasFDerivAt Q (β⁻¹ • coordProj 1) 0 := (coordProj 1).hasFDerivAt.const_mul β⁻¹
    exact (hFsqA_fd.sub hQ_fd).congr_fderiv (by ext p; simp)
  have hG_fd : HasFDerivAt G (β⁻¹ • coordProj 1) 0 := by
    have hnum_fd : HasFDerivAt (fun p ↦ -2 * γ₀_fn p) ((-2 : ℝ) • (-(β⁻¹ • coordProj 1))) 0 :=
      hγ₀_fd.const_mul (-2)
    have hdiv := hasFDerivAt_div_of_zero hnum_fd hD_an.differentiableAt.hasFDerivAt
      (by simp [hγ₀0]) (by rw [hD0]; norm_num)
    refine hdiv.congr_fderiv ?_
    rw [hD0]; ext p; simp
  let L := shearScaleEquiv α β μ hα hβ
  have hΦ_fd :
      HasFDerivAt Φ_fun (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    refine (hasFDerivAt_planarVec hF_fd hG_fd).congr_fderiv ?_
    ext p i; fin_cases i <;>
      simp [L, shearScaleEquiv, coordProj, EuclideanSpace.basisFun_apply]
  obtain ⟨Φ, hΦ_coe, h0_src, -, -, hΦ_symm⟩ :=
    hΦ_an.exists_openPartialHomeomorph hΦ_fd.fderiv Filter.univ_mem
  let τ : ℝ → ℝ := fun t ↦ T₀ (S t)
  have hτ_an : AnalyticAt ℝ τ 0 := hT₀_an.comp_of_eq hS_an hS0
  have hτ0 : τ 0 = 0 := by simp [τ, hS0, hT₀0]
  have hτ' : deriv τ 0 = 1 := by
    have hT₀_at : HasDerivAt T₀ (deriv T₀ 0) (S 0) := by
      rw [hS0]; exact hT₀_an.differentiableAt.hasDerivAt
    have hd := (hT₀_at.comp 0 hS_an.differentiableAt.hasDerivAt).deriv
    change deriv τ 0 = deriv T₀ 0 * deriv S 0 at hd
    rw [hd, hT₀', hS', mul_one]
  refine ⟨Φ, τ, h0_src, ?_, ?_, ?_, hτ_an, hτ0, by rw [hτ']; exact one_ne_zero, ?_⟩
  · simpa [hΦ0] using congrFun hΦ_coe 0
  · exact hΦ_an.congr (EventuallyEq.of_eq hΦ_coe.symm)
  · have h0_tgt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.target := by
      rw [show (0 : EuclideanSpace ℝ (Fin 2)) = Φ 0 by simp [congrFun hΦ_coe 0, hΦ0]]
      exact Φ.map_source h0_src
    exact hΦ_symm 0 h0_tgt
  · have hS_tend : Tendsto S (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [hS0] using hS_an.continuousAt.tendsto
    have hτ_tend : Tendsto τ (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [hτ0] using hτ_an.continuousAt.tendsto
    have hγ0 : planarCurve φ ψ 0 = 0 := by
      have hφ0 : φ 0 = 0 := by
        have h := hφ_S.self_of_nhds; rw [hS0, zero_pow (by decide : 3 ≠ 0)] at h
        exact mul_left_cancel₀ (inv_ne_zero hα) (by simpa using h)
      have hψ0 : ψ 0 = 0 := by
        have h := hψ₂_eq.self_of_nhds; rw [hR0] at h
        exact mul_left_cancel₀ (inv_ne_zero hβ) (by simpa using h)
      rw [planarCurve_def]; ext i; fin_cases i
      · exact hφ0
      · exact hψ0
    have hγ_tend : Tendsto (planarCurve φ ψ) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [hγ0] using (planarCurve_continuousAt hφ hψ).tendsto
    have hT₀_S := hS_tend.eventually hT₀_cube
    have hR₀_S := hS_tend.eventually hR₀T₀
    have hη_τ := hτ_tend.eventually hη_decomp
    have h1Δ_tend : Tendsto (fun p ↦ 1 + Δ p) (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) (𝓝 1) := by
      have ht : Tendsto (fun p ↦ 1 + Δ p) (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) (𝓝 (1 + Δ 0)) :=
        (continuousAt_const.add hΔ_an.continuousAt).tendsto
      rwa [hΔ0, add_zero] at ht
    have hsqrt_γ : ∀ᶠ t in 𝓝 (0 : ℝ),
        sqrt1 (1 + Δ (planarCurve φ ψ t)) ^ 2 = 1 + Δ (planarCurve φ ψ t) :=
      hγ_tend.eventually (h1Δ_tend.eventually hsqrt1_sq)
    have hα_nz : ∀ᶠ t in 𝓝 (0 : ℝ), α_fn (planarCurve φ ψ t) ≠ 0 :=
      hγ_tend.eventually (hα_an.continuousAt.eventually_ne (by rw [hα0]; exact one_ne_zero))
    have hD_nz : ∀ᶠ t in 𝓝 (0 : ℝ), D (planarCurve φ ψ t) ≠ 0 :=
      hγ_tend.eventually (hD_an.continuousAt.eventually_ne (by rw [hD0]; norm_num))
    have hγ_cont : ContinuousAt (planarCurve φ ψ) 0 := planarCurve_continuousAt hφ hψ
    have hfac_cont : ContinuousAt (fun t ↦ β_fn (planarCurve φ ψ t) *
        (G (planarCurve φ ψ t) + τ t ^ 4) + α_fn (planarCurve φ ψ t)) 0 :=
      (((hβ_an.continuousAt.comp_of_eq hγ_cont hγ0).mul
        ((hG_an.continuousAt.comp_of_eq hγ_cont hγ0).add
          (hτ_an.continuousAt.pow 4))).add
        (hα_an.continuousAt.comp_of_eq hγ_cont hγ0))
    have hfac_0 : β_fn (planarCurve φ ψ 0) * (G (planarCurve φ ψ 0) + τ 0 ^ 4) +
        α_fn (planarCurve φ ψ 0) = 1 := by
      rw [hγ0, hτ0]
      simp [G, γ₀_fn, F, Q, hα0]
    have hfac_nz := hfac_cont.eventually_ne (by rw [hfac_0]; exact one_ne_zero)
    filter_upwards [hφ_S, hRS, hT₀_S, hR₀_S, hη_τ, hsqrt_γ, hα_nz, hD_nz, hfac_nz] with
      t hφt hRSt hT₀St hR₀St hητ hsqt hαt hDt hfact
    let p := planarCurve φ ψ t
    have hF_val : F p = τ t ^ 3 := by
      have hψ₂_val : ψ₂ (S t) = β⁻¹ * ψ t := by dsimp only [ψ₂]; rw [hRSt]
      dsimp only [F, p, τ, coordProj]
      simp only [PiLp.proj_apply, planarCurve_apply_zero, planarCurve_apply_one]
      rw [hφt, mul_assoc, ← hψ₂_val, ← hT₀St]
    have hQ_val : Q p = η (τ t) := by
      dsimp only [Q, p, η, τ, coordProj, ψ₂]
      simp only [PiLp.proj_apply, planarCurve_apply_one]
      rw [hR₀St, hRSt]
    have hτ4_quad : β_fn p * (τ t ^ 4) ^ 2 + α_fn p * (τ t ^ 4) + γ₀_fn p = 0 := by
      dsimp only [β_fn, α_fn, γ₀_fn]
      rw [hF_val, hQ_val, hητ]
      ring
    have hG_quad : β_fn p * G p ^ 2 + α_fn p * G p + γ₀_fn p = 0 := by
      let s := sqrt1 (1 + Δ p)
      have h1s : 1 + s ≠ 0 :=
        fun h0 ↦ hDt (by dsimp [D]; change α_fn p * (1 + s) = 0; rw [h0, mul_zero])
      have hsq_clear : α_fn p ^ 2 * s ^ 2 = α_fn p ^ 2 - 4 * β_fn p * γ₀_fn p := by
        have h1 : s ^ 2 = 1 + (-4 * β_fn p * γ₀_fn p / α_fn p ^ 2) := hsqt
        have hmul : ∀ A₀ B₀ C₀ s' : ℝ, A₀ ≠ 0 → s' ^ 2 = 1 + (-4 * B₀ * C₀ / A₀ ^ 2) →
            A₀ ^ 2 * s' ^ 2 = A₀ ^ 2 - 4 * B₀ * C₀ := by
          intro A₀ B₀ C₀ s' hA₀ hs'
          rw [hs']; field_simp [hA₀]; ring
        exact hmul (α_fn p) (β_fn p) (γ₀_fn p) s hαt h1
      have hquad_alg : ∀ A₀ B₀ C₀ s' : ℝ, A₀ ≠ 0 → 1 + s' ≠ 0 →
          A₀ ^ 2 * s' ^ 2 = A₀ ^ 2 - 4 * B₀ * C₀ →
          B₀ * (-2 * C₀ / (A₀ * (1 + s'))) ^ 2 + A₀ * (-2 * C₀ / (A₀ * (1 + s'))) + C₀ = 0 := by
        intro A₀ B₀ C₀ s' hA₀ hs' hsq'
        field_simp [hA₀, hs']
        linear_combination C₀ * hsq'
      exact hquad_alg (α_fn p) (β_fn p) (γ₀_fn p) s hαt h1s hsq_clear
    have hG_eq_τ4 : G p = τ t ^ 4 := by
      have hdiff : (β_fn p * (G p + τ t ^ 4) + α_fn p) * (G p - τ t ^ 4) = 0 := by
        linear_combination hG_quad - hτ4_quad
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfact)
    rw [congrFun hΦ_coe p]
    ext i; fin_cases i
    · exact hF_val
    · exact hG_eq_τ4

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `cuspOrderTwo_analyticNormalForm` on
`(2 * t ^ 2 + t ^ 3, 3 * t ^ 3 + t ^ 4)`. -/
theorem cuspOrderTwo_analyticNormalForm_witness :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : ℝ → ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      AnalyticAt ℝ Φ 0 ∧ AnalyticAt ℝ Φ.symm 0 ∧
      AnalyticAt ℝ τ 0 ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        Φ (planarCurve (fun s ↦ 2 * s ^ 2 + s ^ 3) (fun s ↦ 3 * s ^ 3 + s ^ 4) t) =
          !₂[τ t ^ 2, τ t ^ 3] := by
  refine cuspOrderTwo_analyticNormalForm
    ((analyticAt_const.mul (analyticAt_id.pow 2)).add (analyticAt_id.pow 3))
    ((analyticAt_const.mul (analyticAt_id.pow 3)).add (analyticAt_id.pow 4)) ?_
  rw [hasCuspOrderAt_planarCurve_iff]
  refine ⟨2, 3, by norm_num, ?_, ?_⟩
  · simpa [zero_add] using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)
  · simpa [zero_add] using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 3 < 4)

/-- Non-vacuity witness for `cuspOrderThree_analyticNormalForm` on
`(t ^ 3 + t ^ 4, t ^ 4 + t ^ 5)`. -/
theorem cuspOrderThree_analyticNormalForm_witness :
    ∃ (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (τ : ℝ → ℝ),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Φ.source ∧ Φ 0 = 0 ∧
      AnalyticAt ℝ Φ 0 ∧ AnalyticAt ℝ Φ.symm 0 ∧
      AnalyticAt ℝ τ 0 ∧ τ 0 = 0 ∧ deriv τ 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        Φ (planarCurve (fun s ↦ s ^ 3 + s ^ 4) (fun s ↦ s ^ 4 + s ^ 5) t) =
          !₂[τ t ^ 3, τ t ^ 4] := by
  refine cuspOrderThree_analyticNormalForm
    ((analyticAt_id.pow 3).add (analyticAt_id.pow 4))
    ((analyticAt_id.pow 4).add (analyticAt_id.pow 5)) ?_
  rw [hasCuspOrderAt_planarCurve_iff]
  refine ⟨1, 1, by norm_num, ?_, ?_⟩
  · simpa [zero_add, one_mul] using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 3 < 4)
  · simpa [zero_add, one_mul] using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 4 < 5)

end Papers.arxiv_2512_22943

end
