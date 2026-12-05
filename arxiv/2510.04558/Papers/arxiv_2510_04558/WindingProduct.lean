module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyoji Saito, "Winding quotients for virtual
   period maps of rank 1", arXiv:2510.04558, https://arxiv.org/abs/2510.04558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_04558/README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.Calculus.LogDeriv

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The $q$-shifted factorial, $\mathcal{U}_\pm, \mathcal{U}$, and $\mathcal{V}_\pm, \mathcal{V}$

This module formalizes equations (1)–(6) and Assertion A(ii) from Section 6 of Kyoji Saito's
preprint *Winding quotients for virtual period maps of rank 1* (`arXiv:2510.04558`, CC0 1.0).

Starting from the canonical infinite $q$-shifted factorial `(w; q)_∞ = TauCeti.qPochhammerInf w q`
and the canonical $q$-theta product `TauCeti.qTheta q w`, we establish compact-uniform convergence,
joint two-variable holomorphy on `ℂ × 𝔻` and `ℂˣ × 𝔻`, exact zero loci, termwise logarithmic
differentiation into the infinite sums `windingVPlus`, `windingVMinus`, `windingV`, the formal
relations (4), the involution laws (5), the $q$-quasi-periodicity identities (6), and the
discrepancy counterexample for Appendix equation (2).

## Main declarations

* `Papers.arxiv_2510_04558.hasProdLocallyUniformlyOn_qPochhammerInf`,
  `Papers.arxiv_2510_04558.differentiableOn_qPochhammerInf`,
  `Papers.arxiv_2510_04558.qPochhammerInf_eq_zero_iff`: equation (1), compact-uniform
  convergence, joint holomorphy on `ℂ × 𝔻`, and exact zero divisor.
* `Papers.arxiv_2510_04558.windingUPlus`, `Papers.arxiv_2510_04558.windingUMinus`,
  `Papers.arxiv_2510_04558.windingU`, `Papers.arxiv_2510_04558.windingU_eq_mul`,
  `Papers.arxiv_2510_04558.windingUMinus_eq_div`,
  `Papers.arxiv_2510_04558.differentiableOn_windingU`,
  `Papers.arxiv_2510_04558.appendix_eq2_counterexample`: equation (2), joint holomorphy, and
  Appendix (2) discrepancy witness.
* `Papers.arxiv_2510_04558.windingVPlus`, `Papers.arxiv_2510_04558.windingVMinus`,
  `Papers.arxiv_2510_04558.windingV`, `Papers.arxiv_2510_04558.windingVMinus_eq_tsum_neg`,
  `Papers.arxiv_2510_04558.windingVMinus_eq`, `Papers.arxiv_2510_04558.windingV_eq_add`:
  equations (3) and (4).
* `Papers.arxiv_2510_04558.windingVPlus_eq_neg_mul_logDeriv`,
  `Papers.arxiv_2510_04558.windingVMinus_eq_neg_mul_logDeriv`,
  `Papers.arxiv_2510_04558.windingV_eq_neg_mul_logDeriv`: termwise logarithmic derivative
  identities of equation (3).
* `Papers.arxiv_2510_04558.windingU_eq_neg_mul_inv`,
  `Papers.arxiv_2510_04558.windingU_div_inv`,
  `Papers.arxiv_2510_04558.windingV_add_inv_add_one`: involution identities (5).
* `Papers.arxiv_2510_04558.windingUPlus_eq_mul_shift`,
  `Papers.arxiv_2510_04558.windingUMinus_shift`,
  `Papers.arxiv_2510_04558.windingUMinus_eq_shift_div`,
  `Papers.arxiv_2510_04558.windingU_eq_shift_mul_neg`,
  `Papers.arxiv_2510_04558.windingVPlus_eq_shift_add`,
  `Papers.arxiv_2510_04558.windingVMinus_eq_shift_sub`,
  `Papers.arxiv_2510_04558.windingV_eq_shift_sub_one`: $q$-quasi-periodicity (6) (Assertion
  A(ii)).

## Source correspondence

Formalizes Section 6, equations (1)–(6) and Assertion A(ii), of
`WindMorphism12_5Final.tex` (lines 301–393, 445, 582).

## Formalization Notes

* Line 582 (Appendix display (2)) writes `𝒰(w, q) = (w; q)_∞ · (w⁻¹; q)_∞ / (1 - w)` rather than
  dividing by `1 - w⁻¹` as in line 323. The two expressions differ by `-w⁻¹`, verified concretely
  at `(w, q) = (-2, 1/2)` (`appendix_eq2_counterexample`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2510_04558

/-! ### Equation (1): Compact-uniform convergence, joint holomorphy, and zero locus of `(w; q)_∞` -/

/-- For `‖q‖ < 1`, `(w; q)_∞` equals the infinite product `∏_{m ≥ 0} (1 - w * q ^ m)`. -/
theorem qPochhammerInf_eq_tprod_nat {w q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf w q = ∏' m : ℕ, (1 - w * q ^ m) := by
  have hm : Multipliable fun m : ℕ ↦ 1 - w * q ^ (m + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq w).congr fun n ↦ by rw [mul_comm]
  rw [tprod_eq_zero_mul' hm, pow_zero, mul_one, TauCeti.qPochhammerInf_def]
  congr 1
  exact tprod_congr fun n ↦ by rw [mul_comm (q ^ (n + 1)) w]

/-- On `ℂ × 𝔻`, the infinite product `∏_{m ≥ 0} (1 - w q^m)` converges compact-uniformly to
`TauCeti.qPochhammerInf w q`. -/
theorem hasProdLocallyUniformlyOn_qPochhammerInf :
    HasProdLocallyUniformlyOn
      (fun (m : ℕ) (p : ℂ × ℂ) ↦ 1 - p.1 * p.2 ^ m)
      (fun p : ℂ × ℂ ↦ TauCeti.qPochhammerInf p.1 p.2)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  have hU : IsOpen ((Set.univ : Set ℂ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  refine hasProdLocallyUniformlyOn_of_forall_compact hU fun K hKU hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [hasProdUniformlyOn_iff_tendstoUniformlyOn, tendstoUniformlyOn_empty]
  obtain ⟨p₁, hp₁, hmax_w⟩ := hK.exists_isMaxOn hne (continuousOn_fst.norm)
  obtain ⟨p₂, hp₂, hmax_q⟩ := hK.exists_isMaxOn hne (continuousOn_snd.norm)
  set c : ℝ := ‖p₁.1‖
  set d : ℝ := ‖p₂.2‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd1 : d < 1 := by simpa [Metric.mem_ball, dist_zero_right] using (hKU hp₂).2
  have hsum : Summable fun m : ℕ ↦ c * d ^ m :=
    (summable_geometric_of_lt_one hd0 hd1).mul_left c
  have hprod : HasProdUniformlyOn (fun (m : ℕ) (p : ℂ × ℂ) ↦ 1 + -(p.1 * p.2 ^ m))
      (fun p : ℂ × ℂ ↦ ∏' m : ℕ, (1 + -(p.1 * p.2 ^ m))) K := by
    refine hsum.hasProdUniformlyOn_nat_one_add hK (.of_forall fun m p hp ↦ ?_) fun m ↦ ?_
    · calc ‖-(p.1 * p.2 ^ m)‖ = ‖p.1‖ * ‖p.2‖ ^ m := by simp [norm_pow]
        _ ≤ c * d ^ m := mul_le_mul (hmax_w hp)
            (pow_le_pow_left₀ (norm_nonneg _) (hmax_q hp) m) (pow_nonneg (norm_nonneg _) m)
            (norm_nonneg _)
    · fun_prop
  refine (hprod.congr_right fun p hp ↦ ?_).congr
    (.of_forall fun s p _ ↦ Finset.prod_congr rfl fun m _ ↦ (sub_eq_add_neg _ _).symm)
  have hq : ‖p.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using (hKU hp).2
  rw [qPochhammerInf_eq_tprod_nat hq]
  exact tprod_congr fun m ↦ (sub_eq_add_neg _ _).symm

private lemma norm_fderiv_one_sub_mul_pow_le {w q : ℂ} {M ρ : ℝ} (m : ℕ)
    (hw : ‖w‖ ≤ M) (hq : ‖q‖ ≤ ρ) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) :
    ‖fderiv ℂ (fun p : ℂ × ℂ ↦ 1 - p.1 * p.2 ^ m) (w, q)‖ ≤
      ρ ^ m + M * (m : ℝ) * ρ ^ (m - 1) := by
  let L : ℂ × ℂ →L[ℂ] ℂ :=
    -(q ^ m • ContinuousLinearMap.fst ℂ ℂ ℂ +
      (w * (m : ℂ) * q ^ (m - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hfd : HasFDerivAt (fun p : ℂ × ℂ ↦ 1 - p.1 * p.2 ^ m) L (w, q) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (w, q) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℂ × ℂ ↦ p.2 ^ m)
        (((m : ℂ) * q ^ (m - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) (w, q) := by
      simpa [nsmul_eq_mul] using
        (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (w, q))).pow m
    have hmul := h1.mul h2
    have hsub := (hasFDerivAt_const (1 : ℂ) (w, q)).sub hmul
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [L]
    ring
  rw [hfd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hfst : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hsnd : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  calc ‖L v‖
      = ‖-(q ^ m * v.1 + w * (m : ℂ) * q ^ (m - 1) * v.2)‖ := by
        simp [L, mul_assoc]
    _ = ‖q ^ m * v.1 + w * (m : ℂ) * q ^ (m - 1) * v.2‖ := norm_neg _
    _ ≤ ‖q ^ m * v.1‖ + ‖w * (m : ℂ) * q ^ (m - 1) * v.2‖ := norm_add_le _ _
    _ = ‖q‖ ^ m * ‖v.1‖ + ‖w‖ * (m : ℝ) * ‖q‖ ^ (m - 1) * ‖v.2‖ := by
        simp [norm_pow]
    _ ≤ ρ ^ m * ‖v‖ + M * (m : ℝ) * ρ ^ (m - 1) * ‖v‖ := by
        gcongr
    _ = (ρ ^ m + M * (m : ℝ) * ρ ^ (m - 1)) * ‖v‖ := by ring

/-- The $q$-shifted factorial `(w, q) ↦ (w; q)_∞` is jointly holomorphic on `ℂ × 𝔻`. -/
theorem differentiableOn_qPochhammerInf :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ TauCeti.qPochhammerInf p.1 p.2)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) := by
  intro p₀ hp₀
  have hq₀ : ‖p₀.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp₀.2
  set r : ℝ := (1 - ‖p₀.2‖) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hq₀)
  set ρ : ℝ := ‖p₀.2‖ + r
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp [ρ, r]; linarith
  set M : ℝ := ‖p₀.1‖ + 1
  have hM0 : 0 ≤ M := by positivity
  set s : Set (ℂ × ℂ) := Metric.ball p₀.1 1 ×ˢ Metric.ball p₀.2 r
  have hs_open : IsOpen s := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hs_conn : IsPreconnected s :=
    (convex_ball p₀.1 1).isPreconnected.prod (convex_ball p₀.2 r).isPreconnected
  have hp₀_s : p₀ ∈ s := ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self hr⟩
  have hs_bound : ∀ p ∈ s, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ ρ := fun p hp ↦ by
    have h1 : ‖p.1‖ ≤ M := by
      have : ‖p.1 - p₀.1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
      calc ‖p.1‖ = ‖(p.1 - p₀.1) + p₀.1‖ := by ring_nf
        _ ≤ ‖p.1 - p₀.1‖ + ‖p₀.1‖ := norm_add_le _ _
        _ ≤ M := by linarith
    have h2 : ‖p.2‖ ≤ ρ := by
      have : ‖p.2 - p₀.2‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
      calc ‖p.2‖ = ‖(p.2 - p₀.2) + p₀.2‖ := by ring_nf
        _ ≤ ‖p.2 - p₀.2‖ + ‖p₀.2‖ := norm_add_le _ _
        _ ≤ ρ := by linarith
    exact ⟨h1, h2⟩
  have hlim : Tendsto (fun m : ℕ ↦ M * ρ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul M
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num))
  have hhalf : ∀ k : ℕ, ∀ p ∈ s, ‖p.1 * p.2 ^ (k + N)‖ ≤ 1 / 2 := fun k p hp ↦ by
    obtain ⟨hw, hq⟩ := hs_bound p hp
    calc ‖p.1 * p.2 ^ (k + N)‖ = ‖p.1‖ * ‖p.2‖ ^ (k + N) := by simp [norm_pow]
      _ ≤ M * ρ ^ (k + N) := mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hq _)
          (pow_nonneg (norm_nonneg _) _) hM0
      _ ≤ 1 / 2 := (hN (k + N) (Nat.le_add_left N k)).le
  have hlog_slit : ∀ k : ℕ, ∀ p ∈ s, 1 - p.1 * p.2 ^ (k + N) ∈ Complex.slitPlane := fun k p hp ↦ by
    left
    have hre : (p.1 * p.2 ^ (k + N)).re ≤ 1 / 2 :=
      (Complex.re_le_norm _).trans (hhalf k p hp)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hnorm_ge : ∀ k : ℕ, ∀ p ∈ s, (1 / 2 : ℝ) ≤ ‖1 - p.1 * p.2 ^ (k + N)‖ := fun k p hp ↦ by
    have h := norm_sub_norm_le (1 : ℂ) (p.1 * p.2 ^ (k + N))
    have hle := hhalf k p hp
    simp only [norm_one] at h
    linarith
  let g : ℕ → ℂ × ℂ → ℂ := fun k p ↦ Complex.log (1 - p.1 * p.2 ^ (k + N))
  let u : ℕ → ℝ := fun k ↦ 2 * (ρ ^ (k + N) + M * ((k + N : ℕ) : ℝ) * ρ ^ (k + N - 1))
  have hu : Summable u := by
    have hs1 : Summable fun k : ℕ ↦ ρ ^ (k + N) :=
      (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hρ0 hρ1)
    have hs2 : Summable fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1) := by
      have hρnorm : ‖ρ‖ < 1 := by simpa [Real.norm_of_nonneg hρ0] using hρ1
      have h0 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ρ ^ n := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul] using
          ((hasSum_coe_mul_geometric_of_norm_lt_one hρnorm).summable.add
            (summable_geometric_of_lt_one hρ0 hρ1))
      refine (summable_nat_add_iff 1).mp ?_
      simpa using h0
    have hs3 : Summable fun k : ℕ ↦ M * ((k + N : ℕ) : ℝ) * ρ ^ (k + N - 1) := by
      simpa [mul_assoc] using ((summable_nat_add_iff N).mpr hs2).mul_left M
    exact (hs1.add hs3).mul_left 2
  have hg_fderiv : ∀ k : ℕ, ∀ p ∈ s, HasFDerivAt (g k) (fderiv ℂ (g k) p) p := fun k p hp ↦ by
    have hdiff : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ 1 - q.1 * q.2 ^ (k + N)) p := by fun_prop
    exact ((Complex.differentiableAt_log (hlog_slit k p hp)).comp p hdiff).hasFDerivAt
  have hg_norm : ∀ k : ℕ, ∀ p ∈ s, ‖fderiv ℂ (g k) p‖ ≤ u k := fun k p hp ↦ by
    obtain ⟨hw, hq⟩ := hs_bound p hp
    have h1 : HasDerivAt Complex.log (1 - p.1 * p.2 ^ (k + N))⁻¹ (1 - p.1 * p.2 ^ (k + N)) :=
      Complex.hasDerivAt_log (hlog_slit k p hp)
    have h2 : HasFDerivAt (fun q : ℂ × ℂ ↦ 1 - q.1 * q.2 ^ (k + N))
        (fderiv ℂ (fun q : ℂ × ℂ ↦ 1 - q.1 * q.2 ^ (k + N)) p) p :=
      (show DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ 1 - q.1 * q.2 ^ (k + N)) p by fun_prop).hasFDerivAt
    have hcomp := h1.comp_hasFDerivAt p h2
    change HasFDerivAt (g k) _ p at hcomp
    rw [hcomp.fderiv, norm_smul, norm_inv]
    have hinv : ‖1 - p.1 * p.2 ^ (k + N)‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) (hnorm_ge k p hp)) two_pos]
      simpa using hnorm_ge k p hp
    exact mul_le_mul hinv (norm_fderiv_one_sub_mul_pow_le (k + N) hw hq hM0 hρ0)
      (norm_nonneg _) two_pos.le
  have hg0 : Summable fun k : ℕ ↦ g k p₀ := by
    have hdom : Summable fun k : ℕ ↦ 2 * (M * ρ ^ (k + N)) :=
      ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hρ0 hρ1)).mul_left M
        |>.mul_left 2
    refine hdom.of_norm_bounded fun k ↦ ?_
    have hz : ‖-(p₀.1 * p₀.2 ^ (k + N))‖ ≤ 1 / 2 := by simpa using hhalf k p₀ hp₀_s
    have hlog := Complex.norm_log_one_add_half_le_self hz
    have hle : ‖p₀.1 * p₀.2 ^ (k + N)‖ ≤ M * ρ ^ (k + N) := by
      obtain ⟨hw, hq⟩ := hs_bound p₀ hp₀_s
      calc ‖p₀.1 * p₀.2 ^ (k + N)‖ = ‖p₀.1‖ * ‖p₀.2‖ ^ (k + N) := by simp [norm_pow]
        _ ≤ M * ρ ^ (k + N) := mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hq _)
            (pow_nonneg (norm_nonneg _) _) hM0
    calc ‖g k p₀‖ = ‖Complex.log (1 + -(p₀.1 * p₀.2 ^ (k + N)))‖ := by
          simp [g, sub_eq_add_neg]
      _ ≤ 3 / 2 * ‖-(p₀.1 * p₀.2 ^ (k + N))‖ := hlog
      _ ≤ 2 * ‖p₀.1 * p₀.2 ^ (k + N)‖ := by
          rw [norm_neg]; linarith [norm_nonneg (p₀.1 * p₀.2 ^ (k + N))]
      _ ≤ 2 * (M * ρ ^ (k + N)) := by linarith
  have hsum_diff : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ ∑' k : ℕ, g k p) p₀ :=
    (hasFDerivAt_tsum_of_isPreconnected hu hs_open hs_conn hg_fderiv hg_norm hp₀_s hg0
      hp₀_s).differentiableAt
  have hprod_diff : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ (∏ m ∈ Finset.range N, (1 - p.1 * p.2 ^ m)) *
        Complex.exp (∑' k : ℕ, g k p)) p₀ := by
    have hfin : DifferentiableAt ℂ
        (fun p : ℂ × ℂ ↦ ∏ m ∈ Finset.range N, (1 - p.1 * p.2 ^ m)) p₀ :=
      (HasFDerivAt.finsetProd fun m _ ↦
        (show DifferentiableAt ℂ
          (fun p : ℂ × ℂ ↦ 1 - p.1 * p.2 ^ m) p₀ by fun_prop).hasFDerivAt).differentiableAt
    exact hfin.mul hsum_diff.cexp
  refine (hprod_diff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hs_open.mem_nhds hp₀_s] with p hp
  have hq : ‖p.2‖ < 1 := (hs_bound p hp).2.trans_lt hρ1
  rw [qPochhammerInf_eq_tprod_nat hq]
  have hsg : Summable fun k : ℕ ↦ g k p :=
    summable_of_summable_hasFDerivAt_of_isPreconnected hu hs_open hs_conn hg_fderiv hg_norm
      hp₀_s hg0 hp
  have hexp := hsg.hasSum.cexp
  have hcongr : (fun k : ℕ ↦ Complex.exp (g k p)) = fun k : ℕ ↦ 1 - p.1 * p.2 ^ (k + N) := by
    ext k
    exact Complex.exp_log (Complex.slitPlane_ne_zero (hlog_slit k p hp))
  change HasProd (fun k ↦ Complex.exp (g k p)) (Complex.exp (∑' b : ℕ, g b p)) at hexp
  rw [hcongr] at hexp
  rw [← hexp.tprod_eq,
    Multipliable.prod_mul_tprod_nat_mul' (f := fun m : ℕ ↦ 1 - p.1 * p.2 ^ m) hexp.multipliable]

/-- For `‖q‖ < 1`, the zero locus of `(w; q)_∞` is precisely `⋃_{n ≥ 0} {1 - w q^n = 0}`. -/
theorem qPochhammerInf_eq_zero_iff {w q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf w q = 0 ↔ ∃ n : ℕ, 1 - w * q ^ n = 0 := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact TauCeti.qPochhammerInf_ne_zero hq (fun k hk ↦ hne k (sub_eq_zero.mpr hk.symm)) h0
  · rintro ⟨n, hn⟩
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w (n + 1),
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨n, Nat.lt_succ_self n, (sub_eq_zero.mp hn).symm⟩,
      zero_mul]

/-! ### Equation (2): The infinite product functions `𝒰_+`, `𝒰_-`, and `𝒰` -/

/-- The positive infinite product `𝒰_+(w, q) := (w; q)_∞ = ∏_{m ≥ 0} (1 - w q^m)`. -/
def windingUPlus (w q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf w q

theorem windingUPlus_def (w q : ℂ) : windingUPlus w q = TauCeti.qPochhammerInf w q := by
  rfl

/-- The negative infinite product `𝒰_-(w, q) := (q w⁻¹; q)_∞ = ∏_{m ≥ 1} (1 - w⁻¹ q^m)`,
agreeing with `(w⁻¹; q)_∞ / (1 - w⁻¹)` for `w ≠ 0, 1`. -/
def windingUMinus (w q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (q * w⁻¹) q

theorem windingUMinus_def (w q : ℂ) : windingUMinus w q = TauCeti.qPochhammerInf (q * w⁻¹) q := by
  rfl

/-- The bilateral infinite product `𝒰(w, q) := 𝒰_+(w, q) 𝒰_-(w, q) = θ_q(w)`. -/
def windingU (w q : ℂ) : ℂ :=
  TauCeti.qTheta q w

theorem windingU_def (w q : ℂ) : windingU w q = TauCeti.qTheta q w := by
  rfl

/-- Product expansion `𝒰_-(w, q) = ∏_{n ≥ 0} (1 - w⁻¹ q^{n+1})` for `‖q‖ < 1`. -/
theorem windingUMinus_eq_tprod {w q : ℂ} (hq : ‖q‖ < 1) :
    windingUMinus w q = ∏' n : ℕ, (1 - w⁻¹ * q ^ (n + 1)) := by
  rw [windingUMinus_def, qPochhammerInf_eq_tprod_nat hq]
  exact tprod_congr fun n ↦ by rw [pow_succ']; ring

/-- Away from `w = 0, 1`, `𝒰_-(w, q) = (w⁻¹; q)_∞ / (1 - w⁻¹)`. -/
theorem windingUMinus_eq_div {w q : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) (hq : ‖q‖ < 1) :
    windingUMinus w q = windingUPlus w⁻¹ q / (1 - w⁻¹) := by
  have hmul : (1 - w⁻¹) * w = w - 1 := by
    rw [sub_mul, inv_mul_cancel₀ hw, one_mul]
  have h1 : 1 - w⁻¹ ≠ 0 := fun h ↦
    hw1 (sub_eq_zero.mp (by rw [← hmul, h, zero_mul]))
  rw [windingUPlus_def, TauCeti.qPochhammerInf_eq_mul_shift hq,
    show w⁻¹ * q = q * w⁻¹ by ring, ← windingUMinus_def, mul_div_cancel_left₀ _ h1]

/-- Factorization `𝒰(w, q) = 𝒰_+(w, q) · 𝒰_-(w, q)` for `‖q‖ < 1`. -/
theorem windingU_eq_mul {w q : ℂ} (hq : ‖q‖ < 1) :
    windingU w q = windingUPlus w q * windingUMinus w q := by
  rw [windingU_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq, windingUPlus_def, windingUMinus_def]

/-- Exact zero locus of `𝒰(w, q)` on `ℂˣ × 𝔻ˣ`: `𝒰(w, q) = 0 ↔ ∃ m : ℤ, 1 - w * q ^ m = 0`. -/
theorem windingU_eq_zero_iff {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    windingU w q = 0 ↔ ∃ m : ℤ, 1 - w * q ^ m = 0 := by
  rw [windingU_eq_mul hq, mul_eq_zero, windingUPlus_def, windingUMinus_def,
    qPochhammerInf_eq_zero_iff hq, qPochhammerInf_eq_zero_iff hq]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨(n : ℤ), by simpa using hn⟩
    · refine ⟨-((n + 1 : ℕ) : ℤ), ?_⟩
      have h1 : q * w⁻¹ * q ^ n = 1 := (sub_eq_zero.mp hn).symm
      rw [zpow_neg, zpow_natCast, sub_eq_zero]
      have hqpow : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
      field_simp [hw, hqpow] at h1 ⊢
      rw [pow_succ']
      exact h1
  · rintro ⟨m, hm⟩
    have hm1 : w * q ^ m = 1 := (sub_eq_zero.mp hm).symm
    rcases le_or_gt 0 m with hm0 | hm0
    · left
      refine ⟨m.toNat, ?_⟩
      rw [sub_eq_zero, ← hm1, ← zpow_natCast, Int.toNat_of_nonneg hm0]
    · right
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
      refine ⟨k, ?_⟩
      rw [hk, zpow_neg, zpow_natCast] at hm1
      rw [sub_eq_zero]
      have hqpow : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
      field_simp [hw, hqpow] at hm1 ⊢
      rw [← pow_succ']
      exact hm1

/-- Joint holomorphy of `𝒰_+` on `ℂ × 𝔻`. -/
theorem differentiableOn_windingUPlus :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingUPlus p.1 p.2)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) :=
  differentiableOn_qPochhammerInf

/-- Joint holomorphy of `𝒰_-` on `ℂˣ × 𝔻`. -/
theorem differentiableOn_windingUMinus :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingUMinus p.1 p.2)
      (({0}ᶜ : Set ℂ) ×ˢ Metric.ball (0 : ℂ) 1) := by
  have hmap : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (p.2 * p.1⁻¹, p.2))
      (({0}ᶜ : Set ℂ) ×ˢ Metric.ball (0 : ℂ) 1) := by
    intro p hp
    have hw : p.1 ≠ 0 := hp.1
    exact ((differentiableAt_snd.mul (differentiableAt_fst.inv hw)).prodMk
      differentiableAt_snd).differentiableWithinAt
  have hsub : MapsTo (fun p : ℂ × ℂ ↦ (p.2 * p.1⁻¹, p.2))
      (({0}ᶜ : Set ℂ) ×ˢ Metric.ball (0 : ℂ) 1) (Set.univ ×ˢ Metric.ball (0 : ℂ) 1) :=
    fun _ hp ↦ ⟨Set.mem_univ _, hp.2⟩
  exact differentiableOn_qPochhammerInf.comp hmap hsub

/-- Joint holomorphy of `𝒰` on `ℂˣ × 𝔻`. -/
theorem differentiableOn_windingU :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ windingU p.1 p.2)
      (({0}ᶜ : Set ℂ) ×ˢ Metric.ball (0 : ℂ) 1) := by
  refine ((differentiableOn_windingUPlus.mono
    (Set.prod_mono (Set.subset_univ _) subset_rfl)).mul
    differentiableOn_windingUMinus).congr fun p hp ↦ ?_
  have hq : ‖p.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
  exact windingU_eq_mul hq

/-- Equation (5) involution for `𝒰`: `𝒰(w, q) = -w · 𝒰(w⁻¹, q)` for `w ≠ 0` and `‖q‖ < 1`. -/
theorem windingU_eq_neg_mul_inv {w q : ℂ} (hw : w ≠ 0) (hq : ‖q‖ < 1) :
    windingU w q = -w * windingU w⁻¹ q := by
  simp only [windingU_eq_mul hq, windingUPlus_def, windingUMinus_def, inv_inv]
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq (a := w),
    TauCeti.qPochhammerInf_eq_mul_shift hq (a := w⁻¹)]
  have h1 : 1 - w = -w * (1 - w⁻¹) := by field_simp [hw]; ring
  rw [h1, show w * q = q * w by ring, show w⁻¹ * q = q * w⁻¹ by ring]
  ring

/-- Quotient form of equation (5) for `𝒰`: `𝒰(w, q) / 𝒰(w⁻¹, q) = -w` away from zeros. -/
theorem windingU_div_inv {w q : ℂ} (hw : w ≠ 0) (hq : ‖q‖ < 1) (hU : windingU w⁻¹ q ≠ 0) :
    windingU w q / windingU w⁻¹ q = -w := by
  rw [windingU_eq_neg_mul_inv hw hq, mul_div_cancel_right₀ _ hU]

/-- Equation (6) $q$-quasi-periodicity for `𝒰_+`: `𝒰_+(w, q) = 𝒰_+(q w, q) (1 - w)`. -/
theorem windingUPlus_eq_mul_shift {w q : ℂ} (hq : ‖q‖ < 1) :
    windingUPlus w q = windingUPlus (q * w) q * (1 - w) := by
  rw [windingUPlus_def, windingUPlus_def, TauCeti.qPochhammerInf_eq_mul_shift hq, mul_comm w q]
  ring

/-- Equation (6) $q$-quasi-periodicity for `𝒰_-`: `𝒰_-(q w, q) = (1 - w⁻¹) 𝒰_-(w, q)`. -/
theorem windingUMinus_shift {w q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    windingUMinus (q * w) q = (1 - w⁻¹) * windingUMinus w q := by
  rw [windingUMinus_def, windingUMinus_def,
    show q * (q * w)⁻¹ = w⁻¹ by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul],
    TauCeti.qPochhammerInf_eq_mul_shift hq, show w⁻¹ * q = q * w⁻¹ by ring]

/-- Division form of equation (6) for `𝒰_-`: `𝒰_-(w, q) = 𝒰_-(q w, q) (1 - w⁻¹)⁻¹` for `w ≠ 0, 1`.
-/
theorem windingUMinus_eq_shift_div {w q : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    windingUMinus w q = windingUMinus (q * w) q * (1 - w⁻¹)⁻¹ := by
  have hmul : (1 - w⁻¹) * w = w - 1 := by
    rw [sub_mul, inv_mul_cancel₀ hw, one_mul]
  have h1 : 1 - w⁻¹ ≠ 0 := fun h ↦
    hw1 (sub_eq_zero.mp (by rw [← hmul, h, zero_mul]))
  rw [windingUMinus_shift hq hq0, mul_comm (1 - w⁻¹), mul_assoc, mul_inv_cancel₀ h1, mul_one]

/-- Equation (6) $q$-quasi-periodicity for `𝒰`: `𝒰(w, q) = 𝒰(q w, q) (-w)`. -/
theorem windingU_eq_shift_mul_neg {w q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) :
    windingU w q = windingU (q * w) q * (-w) := by
  rw [windingU_def, windingU_def, TauCeti.qTheta_mul_left hq hq0 hw]
  field_simp [hw]

/-- Discrepancy witness for Appendix display (2) (line 582): at `(w, q) = (-2, 1/2)`, dividing
`(w; q)_∞ · (w⁻¹; q)_∞` by `1 - w` disagrees with `𝒰(w, q)` (the correct denominator is `1 - w⁻¹`,
as in line 323). -/
theorem appendix_eq2_counterexample :
    windingU (-2) (1 / 2) =
        windingUPlus (-2) (1 / 2) * windingUPlus ((-2 : ℂ)⁻¹) (1 / 2) / (1 - (-2 : ℂ)⁻¹) ∧
      windingU (-2) (1 / 2) ≠
        windingUPlus (-2) (1 / 2) * windingUPlus ((-2 : ℂ)⁻¹) (1 / 2) / (1 - (-2 : ℂ)) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hcorrect : windingU (-2) (1 / 2) =
      windingUPlus (-2) (1 / 2) * windingUPlus ((-2 : ℂ)⁻¹) (1 / 2) / (1 - (-2 : ℂ)⁻¹) := by
    rw [windingU_eq_mul hq, windingUMinus_eq_div (by norm_num) (by norm_num) hq, mul_div_assoc]
  refine ⟨hcorrect, ?_⟩
  have hne : windingU (-2) (1 / 2) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := (windingU_eq_zero_iff (by norm_num) (by norm_num) hq).mp h0
    have hre : (1 - (-2 : ℂ) * (1 / 2 : ℂ) ^ m).re = 0 := by rw [hm, Complex.zero_re]
    have hpow : (((1 / 2 : ℂ) ^ m).re) = (1 / 2 : ℝ) ^ m := by
      have : (1 / 2 : ℂ) ^ m = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hpos : 0 < (1 / 2 : ℝ) ^ m := zpow_pos (by norm_num) m
    have h2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [h2] at hre
    simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, hpow] at hre
    linarith
  intro hbad
  have hnum_ne : windingUPlus (-2) (1 / 2) * windingUPlus ((-2 : ℂ)⁻¹) (1 / 2) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hcorrect
    exact hne hcorrect
  have heq : windingUPlus (-2) (1 / 2) * windingUPlus ((-2 : ℂ)⁻¹) (1 / 2) / (1 - (-2 : ℂ)⁻¹) =
      windingUPlus (-2) (1 / 2) * windingUPlus ((-2 : ℂ)⁻¹) (1 / 2) / (1 - (-2 : ℂ)) :=
    hcorrect.symm.trans hbad
  have hden : (1 - (-2 : ℂ)⁻¹ : ℂ) = 1 - (-2 : ℂ) := by
    have h1 : (1 - (-2 : ℂ)⁻¹ : ℂ) ≠ 0 := by norm_num
    have h2 : (1 - (-2 : ℂ) : ℂ) ≠ 0 := by norm_num
    have heq' := (div_eq_div_iff h1 h2).mp heq
    exact (mul_left_cancel₀ hnum_ne (by linear_combination heq')).symm
  norm_num at hden

/-! ### Equations (3)–(6): The quasi-periodic functions `𝒱_+`, `𝒱_-`, and `𝒱` -/

/-- The positive quasi-periodic series `𝒱_+(w, q) := ∑_{m ≥ 0} w q^m / (1 - w q^m)`. -/
def windingVPlus (w q : ℂ) : ℂ :=
  ∑' m : ℕ, w * q ^ m / (1 - w * q ^ m)

theorem windingVPlus_def (w q : ℂ) :
    windingVPlus w q = ∑' m : ℕ, w * q ^ m / (1 - w * q ^ m) := by
  rfl

/-- The negative quasi-periodic series `𝒱_-(w, q) := ∑_{m < 0} 1 / (1 - w q^m)`. -/
def windingVMinus (w q : ℂ) : ℂ :=
  ∑' m : ℕ, 1 / (1 - w * q ^ (-(m + 1 : ℤ)))

theorem windingVMinus_def (w q : ℂ) :
    windingVMinus w q = ∑' m : ℕ, 1 / (1 - w * q ^ (-(m + 1 : ℤ))) := by
  rfl

/-- The bilateral quasi-periodic function `𝒱(w, q) := 𝒱_+(w, q) + 𝒱_-(w, q)`. -/
def windingV (w q : ℂ) : ℂ :=
  windingVPlus w q + windingVMinus w q

theorem windingV_def (w q : ℂ) :
    windingV w q = windingVPlus w q + windingVMinus w q := by
  rfl

/-- Bijective reindexing showing `𝒱_-(w, q) = ∑_{m ∈ ℤ_{< 0}} 1 / (1 - w q^m)`. -/
theorem windingVMinus_eq_tsum_neg (w q : ℂ) :
    windingVMinus w q = ∑' m : {k : ℤ // k < 0}, 1 / (1 - w * q ^ (m : ℤ)) := by
  let e : ℕ ≃ {k : ℤ // k < 0} :=
    { toFun := fun m ↦ ⟨-(m + 1 : ℤ), by omega⟩
      invFun := fun k ↦ (-k.1 - 1).toNat
      left_inv := fun m ↦ by dsimp; zify; rw [Int.toNat_of_nonneg (by omega)]; omega
      right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (by
        dsimp; rw [Int.toNat_of_nonneg (by omega)]; omega) }
  rw [windingVMinus_def, ← e.tsum_eq]
  rfl

/-- Summability of the defining series of `𝒱_+(w, q)` for `‖q‖ < 1`. -/
theorem summable_windingVPlus {w q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ w * q ^ m / (1 - w * q ^ m) := by
  have hlim : Tendsto (fun m : ℕ ↦ ‖w‖ * ‖q‖ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).const_mul ‖w‖
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num))
  rw [← summable_nat_add_iff N]
  have hdom : Summable fun k : ℕ ↦ 2 * (‖w‖ * ‖q‖ ^ (k + N)) :=
    ((summable_nat_add_iff N).mpr
      ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖w‖)).mul_left 2
  refine hdom.of_norm_bounded fun k ↦ ?_
  have hle : ‖w * q ^ (k + N)‖ ≤ 1 / 2 := by
    simpa [norm_mul, norm_pow] using (hN (k + N) (Nat.le_add_left N k)).le
  have hden : (1 / 2 : ℝ) ≤ ‖1 - w * q ^ (k + N)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (w * q ^ (k + N))
    simp only [norm_one] at h
    linarith
  rw [norm_div, norm_mul, norm_pow]
  calc ‖w‖ * ‖q‖ ^ (k + N) / ‖1 - w * q ^ (k + N)‖
      ≤ ‖w‖ * ‖q‖ ^ (k + N) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * (‖w‖ * ‖q‖ ^ (k + N)) := by ring

/-- Algebraic rewrite of the negative summand away from poles for `w ≠ 0`, `q ≠ 0`:
`1 / (1 - w q^{-(m+1)}) = -(w⁻¹ q^{m+1}) / (1 - w⁻¹ q^{m+1})`. -/
theorem neg_term_eq_inv_term {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (m : ℕ)
    (hdiv : 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    1 / (1 - w * q ^ (-(m + 1 : ℤ))) = -(w⁻¹ * q ^ (m + 1)) / (1 - w⁻¹ * q ^ (m + 1)) := by
  have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hzw : q ^ (-(m + 1 : ℤ)) = (q ^ (m + 1))⁻¹ := by
    rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [hzw] at hdiv ⊢
  have h : 1 - w⁻¹ * q ^ (m + 1) ≠ 0 := fun h0 ↦ hdiv (by
    have h1 : w⁻¹ * q ^ (m + 1) = 1 := (sub_eq_zero.mp h0).symm
    rw [sub_eq_zero]
    field_simp [hw, hqpow] at h1 ⊢
    exact h1)
  have hmul : 1 - w * (q ^ (m + 1))⁻¹ = -(w * (q ^ (m + 1))⁻¹) * (1 - w⁻¹ * q ^ (m + 1)) := by
    field_simp [hw, hqpow]
    ring
  rw [hmul]
  field_simp [hw, hqpow, h]

/-- Summability of the defining series of `𝒱_-(w, q)` for `w ≠ 0`, `q ≠ 0`, `‖q‖ < 1`. -/
theorem summable_windingVMinus {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ 1 / (1 - w * q ^ (-(m + 1 : ℤ))) := by
  have hlim : Tendsto (fun m : ℕ ↦ ‖w⁻¹‖ * ‖q‖ ^ (m + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).comp
        (tendsto_add_atTop_nat 1)).const_mul ‖w⁻¹‖
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num))
  have htail := ((summable_nat_add_iff (N + 1)).mpr (summable_windingVPlus (w := w⁻¹) hq)).neg
  rw [← summable_nat_add_iff N]
  refine htail.congr fun k ↦ ?_
  have hlt : ‖w⁻¹ * q ^ (k + N + 1)‖ < 1 / 2 := by
    simpa only [norm_mul, norm_pow, Function.comp_apply] using hN (k + N) (Nat.le_add_left N k)
  have hinv_ne : 1 - w⁻¹ * q ^ (k + N + 1) ≠ 0 := fun h0 ↦ by
    have h1 : w⁻¹ * q ^ (k + N + 1) = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hlt
    linarith
  have hdiv : 1 - w * q ^ (-((k + N) + 1 : ℤ)) ≠ 0 := fun h0 ↦ hinv_ne (by
    have hqpow : q ^ (k + N + 1) ≠ 0 := pow_ne_zero _ hq0
    have hzw : q ^ (-((k + N) + 1 : ℤ)) = (q ^ (k + N + 1))⁻¹ := by
      rw [show (-((k + N) + 1 : ℤ)) = -((k + N + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hzw, sub_eq_zero] at h0
    rw [sub_eq_zero]
    field_simp [hw, hqpow] at h0 ⊢
    exact h0.symm)
  have hterm : 1 / (1 - w * q ^ (-(↑(k + N) + 1 : ℤ))) =
      -(w⁻¹ * q ^ (k + N + 1)) / (1 - w⁻¹ * q ^ (k + N + 1)) := by
    simpa only [Nat.cast_add, add_assoc] using
      neg_term_eq_inv_term hw hq0 (k + N) (by simpa only [Nat.cast_add, add_assoc] using hdiv)
  rw [hterm, neg_div]
  congr 2

/-- Rewriting `𝒱_-(w, q)` as `-∑_{m ≥ 0} w⁻¹ q^{m+1} / (1 - w⁻¹ q^{m+1})` for `w ≠ 0, q ≠ 0`,
`‖q‖ < 1`, away from poles. -/
theorem windingVMinus_eq_tsum_inv {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    windingVMinus w q = ∑' m : ℕ, -(w⁻¹ * q ^ (m + 1)) / (1 - w⁻¹ * q ^ (m + 1)) := by
  exact (((summable_windingVMinus hw hq0 hq).hasSum.congr_fun
    fun m ↦ (neg_term_eq_inv_term hw hq0 m (hdiv m)).symm).tsum_eq).symm

/-- Equation (4): `𝒱_-(w, q) = -𝒱_+(w⁻¹, q) - 1 / (1 - w)` for `w ≠ 0, 1`, `q ≠ 0`,
`‖q‖ < 1`, away from the negative poles `1 - w q^{-(m+1)} = 0`. -/
theorem windingVMinus_eq {w q : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    windingVMinus w q = -windingVPlus w⁻¹ q - 1 / (1 - w) := by
  rw [windingVMinus_eq_tsum_inv hw hq0 hq hdiv, windingVPlus_def,
    (summable_windingVPlus (w := w⁻¹) hq).tsum_eq_zero_add]
  have hneg :
      (∑' m : ℕ, -(w⁻¹ * q ^ (m + 1)) / (1 - w⁻¹ * q ^ (m + 1))) =
        -(∑' m : ℕ, w⁻¹ * q ^ (m + 1) / (1 - w⁻¹ * q ^ (m + 1))) := by
    simp only [neg_div, tsum_neg]
  rw [hneg, pow_zero, mul_one]
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have h2 : 1 - w⁻¹ ≠ 0 := fun h ↦ hw1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  have hterm : w⁻¹ / (1 - w⁻¹) = -1 / (1 - w) := by
    field_simp [hw, h1, h2]
    ring
  rw [hterm]
  ring

/-- Equation (4) decomposition: `𝒱(w, q) = 𝒱_+(w, q) + 𝒱_-(w, q)`. -/
theorem windingV_eq_add (w q : ℂ) :
    windingV w q = windingVPlus w q + windingVMinus w q := by
  rfl

/-- Equation (5) involution for `𝒱`: `𝒱(w, q) + 𝒱(w⁻¹, q) + 1 = 0` for `w ≠ 0, 1`, `q ≠ 0`,
`‖q‖ < 1`, away from the poles `1 - w q^m = 0`. -/
theorem windingV_add_inv_add_one {w q : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) :
    windingV w q + windingV w⁻¹ q + 1 = 0 := by
  have hdiv_neg : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0 := fun m ↦ hdiv (-(m + 1 : ℤ))
  have hdiv_inv_neg : ∀ m : ℕ, 1 - w⁻¹ * q ^ (-(m + 1 : ℤ)) ≠ 0 := fun m h0 ↦ by
    apply hdiv (m + 1 : ℤ)
    have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
    have hzw : q ^ (-(m + 1 : ℤ)) = (q ^ (m + 1))⁻¹ := by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hzw, sub_eq_zero] at h0
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast, sub_eq_zero]
    field_simp [hw, hqpow] at h0 ⊢
    exact h0.symm
  rw [windingV_def, windingV_def, windingVMinus_eq hw hw1 hq0 hq hdiv_neg,
    windingVMinus_eq (inv_ne_zero hw) (inv_ne_one.mpr hw1) hq0 hq hdiv_inv_neg, inv_inv]
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have h2 : 1 - w⁻¹ ≠ 0 := fun h ↦ hw1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  have hsum : 1 / (1 - w) + 1 / (1 - w⁻¹) = 1 := by
    field_simp [hw, h1, h2]
    ring
  linear_combination -hsum

/-- Equation (3) logarithmic derivative for `𝒰_+`: `-w · (∂_w 𝒰_+ / 𝒰_+) = 𝒱_+` away from the zero
divisor `1 - w q^m = 0` (`m ≥ 0`). -/
theorem windingVPlus_eq_neg_mul_logDeriv {w q : ℂ} (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ m ≠ 0) :
    windingVPlus w q = -w * logDeriv (fun z : ℂ ↦ windingUPlus z q) w := by
  have hfun : (fun z : ℂ ↦ windingUPlus z q) = fun z : ℂ ↦ ∏' m : ℕ, (1 - z * q ^ m) := by
    ext z
    exact qPochhammerInf_eq_tprod_nat hq
  rw [hfun]
  have hmlu : MultipliableLocallyUniformlyOn (fun (m : ℕ) (z : ℂ) ↦ 1 - z * q ^ m) Set.univ :=
    ⟨fun z ↦ TauCeti.qPochhammerInf z q,
      hasProdLocallyUniformlyOn_qPochhammerInf.comp (fun z : ℂ ↦ (z, q))
        (fun z _ ↦ ⟨Set.mem_univ z, by simpa [Metric.mem_ball] using hq⟩)
        (continuous_id.prodMk continuous_const).continuousOn⟩
  have hlog_term : ∀ m : ℕ, logDeriv (fun z : ℂ ↦ 1 - z * q ^ m) w = -q ^ m / (1 - w * q ^ m) := by
    intro m
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - z * q ^ m) (-q ^ m) w := by
      have hlin : HasDerivAt (fun z : ℂ ↦ z * q ^ m) (1 * q ^ m) w :=
        (hasDerivAt_id w).mul_const (q ^ m)
      simpa using hlin.const_sub (1 : ℂ)
    rw [logDeriv_apply, hd.deriv]
  have hsum : Summable fun m : ℕ ↦ logDeriv (fun z : ℂ ↦ 1 - z * q ^ m) w := by
    have hlim : Tendsto (fun m : ℕ ↦ ‖w‖ * ‖q‖ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).const_mul ‖w‖
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2 : ℝ) (by norm_num))
    rw [← summable_nat_add_iff N]
    have hdom : Summable fun k : ℕ ↦ 2 * ‖q‖ ^ (k + N) :=
      ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)).mul_left 2
    refine hdom.of_norm_bounded fun k ↦ ?_
    rw [hlog_term, norm_div, norm_neg, norm_pow]
    have hle : ‖w * q ^ (k + N)‖ ≤ 1 / 2 := by
      simpa [norm_mul, norm_pow] using (hN (k + N) (Nat.le_add_left N k)).le
    have hden : (1 / 2 : ℝ) ≤ ‖1 - w * q ^ (k + N)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (w * q ^ (k + N))
      simp only [norm_one] at h
      linarith
    calc ‖q‖ ^ (k + N) / ‖1 - w * q ^ (k + N)‖
        ≤ ‖q‖ ^ (k + N) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 2 * ‖q‖ ^ (k + N) := by ring
  have hnez : (∏' m : ℕ, (1 - w * q ^ m)) ≠ 0 := by
    rw [← qPochhammerInf_eq_tprod_nat hq]
    exact mt (qPochhammerInf_eq_zero_iff hq).mp (by push Not; exact hdiv)
  rw [logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ w) hdiv (fun m ↦ by fun_prop) hsum hmlu hnez,
    ← tsum_mul_left, windingVPlus_def]
  refine tsum_congr fun m ↦ ?_
  rw [hlog_term]
  ring

/-- Equation (6) $q$-quasi-periodicity for `𝒱_+`: `𝒱_+(w, q) = 𝒱_+(q w, q) + w / (1 - w)`
for `‖q‖ < 1`, `w ≠ 1`, away from `{1 - w q^m = 0}` (`m ≥ 0`). -/
theorem windingVPlus_eq_shift_add {w q : ℂ} (hw1 : w ≠ 1) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ m ≠ 0) :
    windingVPlus w q = windingVPlus (q * w) q + w / (1 - w) := by
  by_cases hw0 : w = 0
  · subst hw0
    simp [windingVPlus_def]
  have hdiv_qw : ∀ m : ℕ, 1 - (q * w) * q ^ m ≠ 0 := fun m ↦ by
    rw [show (q * w) * q ^ m = w * q ^ (m + 1) by rw [pow_succ']; ring]
    exact hdiv (m + 1)
  have hU_qw_ne : windingUPlus (q * w) q ≠ 0 := by
    rw [windingUPlus_def]
    exact mt (qPochhammerInf_eq_zero_iff hq).mp (by push Not; exact hdiv_qw)
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hU_diff : DifferentiableAt ℂ (fun z : ℂ ↦ windingUPlus z q) (q * w) := by
    have hcomp := (differentiableOn_windingUPlus (q * w, q)
      ⟨Set.mem_univ _, by simpa [Metric.mem_ball] using hq⟩).differentiableAt
      (((isOpen_univ : IsOpen (Set.univ : Set ℂ)).prod Metric.isOpen_ball).mem_nhds
        ⟨Set.mem_univ _, by simpa [Metric.mem_ball] using hq⟩)
    exact hcomp.comp (q * w) ((differentiableAt_id : DifferentiableAt ℂ id (q * w)).prodMk
      (differentiableAt_const q))
  have hg_diff : DifferentiableAt ℂ (fun z : ℂ ↦ q * z) w :=
    (differentiableAt_const q).mul differentiableAt_id
  have hU_comp_diff : DifferentiableAt ℂ (fun z : ℂ ↦ windingUPlus (q * z) q) w :=
    (hU_diff.comp w hg_diff : DifferentiableAt ℂ ((fun z : ℂ ↦ windingUPlus z q) ∘ (q * ·)) w)
  have h1_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z : ℂ)) w :=
    (differentiableAt_const 1).sub differentiableAt_id
  have hfun : (fun z : ℂ ↦ windingUPlus z q) = fun z : ℂ ↦ windingUPlus (q * z) q * (1 - z) :=
    funext fun z ↦ windingUPlus_eq_mul_shift hq
  have hlog_comp : logDeriv (fun z : ℂ ↦ windingUPlus (q * z) q) w =
      logDeriv (fun z : ℂ ↦ windingUPlus z q) (q * w) * q := by
    rw [logDeriv_fun_comp (f := fun z : ℂ ↦ windingUPlus z q) (g := fun z ↦ q * z) hU_diff hg_diff]
    simp
  have hlog_sub : logDeriv (fun z : ℂ ↦ (1 - z : ℂ)) w = -1 / (1 - w) := by
    have hd : HasDerivAt (fun z : ℂ ↦ (1 - z : ℂ)) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    rw [logDeriv_apply, hd.deriv]
  rw [windingVPlus_eq_neg_mul_logDeriv hq hdiv, hfun,
    logDeriv_fun_mul w hU_qw_ne h1w hU_comp_diff h1_diff, hlog_comp, hlog_sub,
    windingVPlus_eq_neg_mul_logDeriv hq hdiv_qw]
  field_simp [hw0, h1w]
  ring

/-- Equation (6) $q$-quasi-periodicity for `𝒱_-`: `𝒱_-(w, q) = 𝒱_-(q w, q) - 1 / (1 - w)`
for `w ≠ 0, 1`, `q ≠ 0`, `‖q‖ < 1`, away from `{1 - w q^m = 0}` (`m < 0`). -/
theorem windingVMinus_eq_shift_sub {w q : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    windingVMinus w q = windingVMinus (q * w) q - 1 / (1 - w) := by
  have hqw : q * w ≠ 0 := mul_ne_zero hq0 hw
  have hdiv_qw : ∀ m : ℕ, 1 - (q * w) * q ^ (-(m + 1 : ℤ)) ≠ 0 := by
    intro m
    rcases m with _ | k
    · have hpow : q * q ^ (-(1 : ℤ)) = 1 := by
        rw [zpow_neg_one, mul_inv_cancel₀ hq0]
      have heq : (q * w) * q ^ (-((0 : ℕ) + 1 : ℤ)) = w := by
        simp only [Nat.cast_zero, zero_add]
        calc (q * w) * q ^ (-(1 : ℤ)) = w * (q * q ^ (-(1 : ℤ))) := by ring
          _ = w := by rw [hpow, mul_one]
      rw [heq]
      exact sub_ne_zero.mpr (Ne.symm hw1)
    · have heq : (q * w) * q ^ (-((k + 1 : ℕ) + 1 : ℤ)) = w * q ^ (-(k + 1 : ℤ)) := by
        have hz : q * q ^ (-((k + 1 : ℕ) + 1 : ℤ)) = q ^ (-(k + 1 : ℤ)) := by
          rw [← zpow_one_add₀ hq0, show (1 : ℤ) + -((k + 1 : ℕ) + 1 : ℤ) = -(k + 1 : ℤ) by omega]
        calc (q * w) * q ^ (-((k + 1 : ℕ) + 1 : ℤ))
            = w * (q * q ^ (-((k + 1 : ℕ) + 1 : ℤ))) := by ring
          _ = w * q ^ (-(k + 1 : ℤ)) := by rw [hz]
      rw [heq]
      exact hdiv k
  rw [windingVMinus_eq_tsum_inv hw hq0 hq hdiv, windingVMinus_eq_tsum_inv hqw hq0 hq hdiv_qw]
  have hs : Summable fun m : ℕ ↦ -((q * w)⁻¹ * q ^ (m + 1)) / (1 - (q * w)⁻¹ * q ^ (m + 1)) := by
    have h := summable_windingVMinus hqw hq0 hq
    exact h.congr fun m ↦ neg_term_eq_inv_term hqw hq0 m (hdiv_qw m)
  rw [hs.tsum_eq_zero_add]
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have h2 : 1 - w⁻¹ ≠ 0 := fun h ↦ hw1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  have h0 : -((q * w)⁻¹ * q ^ (0 + 1)) / (1 - (q * w)⁻¹ * q ^ (0 + 1)) = 1 / (1 - w) := by
    rw [zero_add, pow_one, mul_inv, mul_comm q⁻¹ w⁻¹, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
    field_simp [hw, h1, h2]
    ring
  have htail :
      (∑' m : ℕ, -((q * w)⁻¹ * q ^ (m + 1 + 1)) / (1 - (q * w)⁻¹ * q ^ (m + 1 + 1))) =
        ∑' m : ℕ, -(w⁻¹ * q ^ (m + 1)) / (1 - w⁻¹ * q ^ (m + 1)) := by
    refine tsum_congr fun m ↦ ?_
    have hqsimp : (q * w)⁻¹ * q ^ (m + 1 + 1) = w⁻¹ * q ^ (m + 1) := by
      rw [pow_succ', mul_inv, mul_comm q⁻¹ w⁻¹, mul_assoc, ← mul_assoc q⁻¹,
        inv_mul_cancel₀ hq0, one_mul]
    rw [hqsimp]
  rw [h0, htail]
  ring

/-- Equation (6) $q$-quasi-periodicity for `𝒱`: `𝒱(w, q) = 𝒱(q w, q) - 1` for `w ≠ 0, 1`,
`q ≠ 0`, `‖q‖ < 1`, away from the poles `1 - w q^m = 0`. -/
theorem windingV_eq_shift_sub_one {w q : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) :
    windingV w q = windingV (q * w) q - 1 := by
  have hdiv_pos : ∀ m : ℕ, 1 - w * q ^ m ≠ 0 := fun m ↦ by simpa using hdiv m
  have hdiv_neg : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0 := fun m ↦ hdiv (-(m + 1 : ℤ))
  rw [windingV_def, windingV_def, windingVPlus_eq_shift_add hw1 hq hdiv_pos,
    windingVMinus_eq_shift_sub hw hw1 hq0 hq hdiv_neg]
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hdiff : w / (1 - w) - 1 / (1 - w) = -1 := by
    field_simp [h1]
    ring
  linear_combination hdiff

/-- Equation (3) logarithmic derivative for `𝒰_-`: `-w · (∂_w 𝒰_- / 𝒰_-) = 𝒱_-` away from the zero
divisor `1 - w q^m = 0` (`m < 0`). -/
theorem windingVMinus_eq_neg_mul_logDeriv {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0) :
    windingVMinus w q = -w * logDeriv (fun z : ℂ ↦ windingUMinus z q) w := by
  have hdiv_inv : ∀ m : ℕ, 1 - w⁻¹ * q ^ (m + 1) ≠ 0 := fun m h0 ↦ by
    apply hdiv m
    have h1 : w⁻¹ * q ^ (m + 1) = 1 := (sub_eq_zero.mp h0).symm
    have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
    rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, sub_eq_zero]
    field_simp [hw, hqpow] at h1 ⊢
    exact h1
  have hfun : (fun z : ℂ ↦ windingUMinus z q) = fun z : ℂ ↦ ∏' m : ℕ, (1 - z⁻¹ * q ^ (m + 1)) := by
    ext z
    exact windingUMinus_eq_tprod hq
  rw [hfun]
  have hmlu : MultipliableLocallyUniformlyOn
      (fun (m : ℕ) (z : ℂ) ↦ 1 - z⁻¹ * q ^ (m + 1)) ({0}ᶜ : Set ℂ) := by
    have h := TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_compl_singleton
      (continuousOn_const (c := q)) (fun _ _ ↦ hq) continuousOn_inv₀
    exact MultipliableLocallyUniformlyOn_congr (fun m z _ ↦ by ring)
      h.multipliableLocallyUniformlyOn
  have hlog_term : ∀ m : ℕ,
      logDeriv (fun z : ℂ ↦ 1 - z⁻¹ * q ^ (m + 1)) w =
        w⁻¹ ^ 2 * q ^ (m + 1) / (1 - w⁻¹ * q ^ (m + 1)) := by
    intro m
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - z⁻¹ * q ^ (m + 1)) (w⁻¹ ^ 2 * q ^ (m + 1)) w := by
      have hinv : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw
      convert (hasDerivAt_const w (1 : ℂ)).sub (hinv.mul_const (q ^ (m + 1))) using 1
      rw [inv_pow]
      ring
    rw [logDeriv_apply, hd.deriv]
  have hsum : Summable fun m : ℕ ↦ logDeriv (fun z : ℂ ↦ 1 - z⁻¹ * q ^ (m + 1)) w := by
    have hs := (summable_windingVMinus hw hq0 hq).congr
      fun m ↦ neg_term_eq_inv_term hw hq0 m (hdiv m)
    have hs' := hs.mul_left (-w⁻¹)
    refine hs'.congr fun m ↦ ?_
    rw [hlog_term]
    ring
  have hnez : (∏' m : ℕ, (1 - w⁻¹ * q ^ (m + 1))) ≠ 0 := by
    rw [← windingUMinus_eq_tprod hq, windingUMinus_def]
    refine mt (qPochhammerInf_eq_zero_iff hq).mp ?_
    push Not
    intro m
    simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hdiv_inv m
  have hd_on : ∀ m : ℕ, DifferentiableOn ℂ (fun z : ℂ ↦ 1 - z⁻¹ * q ^ (m + 1)) ({0}ᶜ : Set ℂ) :=
    fun m ↦ (differentiableOn_const 1).sub
      ((differentiableOn_inv (𝕜 := ℂ)).mul (differentiableOn_const _))
  rw [logDeriv_tprod_eq_tsum isOpen_compl_singleton hw hdiv_inv hd_on hsum hmlu hnez,
    ← tsum_mul_left, windingVMinus_eq_tsum_inv hw hq0 hq hdiv]
  refine tsum_congr fun m ↦ ?_
  rw [hlog_term]
  field_simp [hw]

/-- Equation (3) logarithmic derivative for `𝒰`: `-w · (∂_w 𝒰 / 𝒰) = 𝒱` away from the zero divisor
`1 - w q^m = 0` (`m ∈ ℤ`). -/
theorem windingV_eq_neg_mul_logDeriv {w q : ℂ} (hw : w ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0) :
    windingV w q = -w * logDeriv (fun z : ℂ ↦ windingU z q) w := by
  have hdiv_pos : ∀ m : ℕ, 1 - w * q ^ m ≠ 0 := fun m ↦ by simpa using hdiv m
  have hdiv_neg : ∀ m : ℕ, 1 - w * q ^ (-(m + 1 : ℤ)) ≠ 0 := fun m ↦ hdiv (-(m + 1 : ℤ))
  have hU_fun : (fun z : ℂ ↦ windingU z q) = fun z : ℂ ↦ windingUPlus z q * windingUMinus z q := by
    ext z
    exact windingU_eq_mul hq
  have hUp_ne : windingUPlus w q ≠ 0 := by
    rw [windingUPlus_def]
    exact mt (qPochhammerInf_eq_zero_iff hq).mp (by push Not; exact hdiv_pos)
  have hUm_ne : windingUMinus w q ≠ 0 := by
    intro h0
    have hU0 : windingU w q = 0 := by rw [windingU_eq_mul hq, h0, mul_zero]
    obtain ⟨m, hm⟩ := (windingU_eq_zero_iff hw hq0 hq).mp hU0
    exact hdiv m hm
  have hUp_diff : DifferentiableAt ℂ (fun z : ℂ ↦ windingUPlus z q) w := by
    have hcomp := (differentiableOn_windingUPlus (w, q)
      ⟨Set.mem_univ _, by simpa [Metric.mem_ball] using hq⟩).differentiableAt
      (((isOpen_univ : IsOpen (Set.univ : Set ℂ)).prod Metric.isOpen_ball).mem_nhds
        ⟨Set.mem_univ _, by simpa [Metric.mem_ball] using hq⟩)
    exact hcomp.comp w ((differentiableAt_id : DifferentiableAt ℂ id w).prodMk
      (differentiableAt_const q))
  have hUm_diff : DifferentiableAt ℂ (fun z : ℂ ↦ windingUMinus z q) w := by
    have hcomp := (differentiableOn_windingUMinus (w, q)
      ⟨hw, by simpa [Metric.mem_ball] using hq⟩).differentiableAt
      ((isOpen_compl_singleton.prod Metric.isOpen_ball).mem_nhds
        ⟨hw, by simpa [Metric.mem_ball] using hq⟩)
    exact hcomp.comp w ((differentiableAt_id : DifferentiableAt ℂ id w).prodMk
      (differentiableAt_const q))
  rw [hU_fun, logDeriv_fun_mul w hUp_ne hUm_ne hUp_diff hUm_diff, mul_add,
    ← windingVPlus_eq_neg_mul_logDeriv hq hdiv_pos,
    ← windingVMinus_eq_neg_mul_logDeriv hw hq0 hq hdiv_neg, windingV_def]

end Papers.arxiv_2510_04558

end

