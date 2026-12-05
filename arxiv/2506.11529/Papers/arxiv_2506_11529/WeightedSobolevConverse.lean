module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11529.WeightedSobolevPrimitives

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Converse Characterization $W_2^r \subseteq L_2^r$ (Remark `\ref{Tom}`)

Proves the converse inclusion in Remark `\ref{Tom}`: for every $r \ge 1$ and every function
$f \in W_2^r$, there exists an `intervalMeasure`-a.e. equal representative
$f_{\mathrm{rep}} \in L_2^r$ constructed from the associated Legendre series of $f$ via $r$-fold
zero-anchored integration and low-degree polynomial correction, yielding the equivalence between
$L_2^r$ and $W_2^r$ up to a.e. equality.

## Main declarations

* `Papers.arxiv_2506_11529.exists_ae_eq_memWeightedSobolevL2_of_memWeightedWiener_two`:
  converse inclusion $W_2^r \subseteq L_2^r$ up to `intervalMeasure`-a.e. equality (`\ref{Tom}`).
* `Papers.arxiv_2506_11529.memWeightedWiener_two_iff_exists_ae_eq_memWeightedSobolevL2`:
  equivalence between $f \in W_2^r$ and existence of an `intervalMeasure`-a.e. representative
  in $L_2^r$ (`\ref{Tom}`).

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 1 (lines 160–170, Remark
  `\label{Tom}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_11529

open scoped Polynomial ENNReal
open Filter MeasureTheory

public section

private lemma hasDerivAt_poly_eval (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun z ↦ p.eval z) ((Polynomial.derivative p).eval x) x := by
  simpa using p.hasDerivAt x

/-- Remark `\ref{Tom}` (converse direction): for $r \ge 1$, every function $f \in W_2^r$ admits
an `intervalMeasure`-a.e. representative in $L_2^r$. -/
theorem exists_ae_eq_memWeightedSobolevL2_of_memWeightedWiener_two {r : ℕ} (hr : 1 ≤ r)
    {f : ℝ → ℝ} (hf : MemWeightedWiener 2 (r : ℝ) f) :
    ∃ f_rep : ℝ → ℝ, f_rep =ᵐ[intervalMeasure] f ∧ MemWeightedSobolevL2 r f_rep := by
  obtain ⟨hf2, hsumm_W⟩ := (memWeightedWiener_iff 2 (r : ℝ) f).mp hf
  let d : ℕ → ℝ := fun k ↦
    if r ≤ k then
      Real.sqrt (((k + r).factorial : ℝ) / ((k - r).factorial : ℝ)) * fourierLegendreCoeff f k
    else 0
  have hd_summ : Summable (fun k : ℕ ↦ (d k) ^ 2) := by
    refine ((hsumm_W.mul_left ((2 : ℝ) ^ (2 * r))).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_)
    dsimp [d]; split_ifs with hrk
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
      rw [mul_pow, Real.sq_sqrt (by positivity), wienerWeight_def, max_eq_right hk1,
        Real.rpow_mul (by positivity), Real.rpow_two, Real.rpow_two, Real.rpow_natCast,
        ← pow_mul, sq_abs]
      have hfac := factorial_div_le_two_mul_pow hrk
      rw [mul_pow] at hfac
      calc (((k + r).factorial : ℝ) / ((k - r).factorial : ℝ)) * (fourierLegendreCoeff f k) ^ 2
          ≤ ((2 : ℝ) ^ (2 * r) * (k : ℝ) ^ (2 * r)) * (fourierLegendreCoeff f k) ^ 2 := by gcongr
        _ = _ := by ring
    · rw [zero_pow two_ne_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (wienerWeight_pos _ _ _).le (Real.rpow_nonneg (abs_nonneg _) _))
  let ψ : ℕ → Lp ℝ 2 intervalMeasure := fun k ↦
    (memLp_two_orthonormalAssocLegendre r k).toLp (orthonormalAssocLegendre r k)
  have hcongr : intervalMeasure = volume.restrict (Set.Ioc (-1 : ℝ) 1) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  have hψ_inner : ∀ {k₁ k₂ : ℕ}, r ≤ k₁ → inner ℝ (ψ k₁) (ψ k₂) = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂ hk₁; dsimp [ψ]
    rw [MeasureTheory.L2.inner_toLp, integral_congr_ae (by
      filter_upwards [(memLp_two_orthonormalAssocLegendre r k₁).coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]),
      hcongr, ← intervalIntegral.integral_of_le (by norm_num)]
    exact integral_orthonormalAssocLegendre_mul hk₁
  let S : ℕ → Lp ℝ 2 intervalMeasure := fun N ↦ ∑ k ∈ Finset.Icc r N, d k • ψ k
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hT_cauchy : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (d k) ^ 2) :=
      (hd_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).cauchySeq
    rw [Metric.cauchySeq_iff] at hT_cauchy
    obtain ⟨N₀, hN₀⟩ := hT_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨max N₀ r, fun m hm n hn ↦ ?_⟩
    have hdiff_norm : ∀ {a b : ℕ}, r ≤ a → a ≤ b →
        ‖S b - S a‖ ^ 2 = (∑ k ∈ Finset.range (b + 1), (d k) ^ 2) -
          ∑ k ∈ Finset.range (a + 1), (d k) ^ 2 := by
      intro a b hra hab
      have hsub : S b - S a = ∑ k ∈ Finset.Ioc a b, d k • ψ k := by
        dsimp [S]
        have hIcc : Finset.Icc r b = Finset.Icc r a ∪ Finset.Ioc a b := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        rw [hIcc, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega), add_sub_cancel_left]
      rw [← real_inner_self_eq_norm_sq, hsub, sum_inner]
      have hsum_ioc : ∑ k₁ ∈ Finset.Ioc a b,
          inner ℝ (d k₁ • ψ k₁) (∑ k₂ ∈ Finset.Ioc a b, d k₂ • ψ k₂) =
          ∑ k₁ ∈ Finset.Ioc a b, (d k₁) ^ 2 := by
        refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
        rw [inner_sum]
        have hinner_k₁ : ∀ k₂ ∈ Finset.Ioc a b,
            inner ℝ (d k₁ • ψ k₁) (d k₂ • ψ k₂) = if k₂ = k₁ then d k₁ * d k₁ else 0 :=
          fun k₂ _ ↦ by
            rw [real_inner_smul_left, real_inner_smul_right,
              hψ_inner (by have := (Finset.mem_Ioc.mp hk₁).1; omega)]
            by_cases h12 : k₂ = k₁
            · subst h12; simp
            · simp [h12, Ne.symm h12]
        rw [Finset.sum_congr rfl hinner_k₁,
          Finset.sum_ite_eq' (Finset.Ioc a b) k₁ (fun _ ↦ d k₁ * d k₁),
          ite_eq_left_iff.mpr fun h ↦ absurd hk₁ h, sq]
      rw [hsum_ioc]
      have hunion : Finset.range (b + 1) = Finset.range (a + 1) ∪ Finset.Ioc a b := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
      rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ioc] at hk2; omega), add_sub_cancel_left]
    have hdist_sq : dist (S m) (S n) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev, hdiff_norm (le_trans (le_max_right _ _) hm) hmn]
        exact (le_abs_self _).trans_lt (by
          simpa only [Real.dist_eq] using hN₀ n (le_trans (le_max_left _ _) hn) m
            (le_trans (le_max_left _ _) hm))
      · rw [hdiff_norm (le_trans (le_max_right _ _) hn) hnm]
        exact (le_abs_self _).trans_lt (by
          simpa only [Real.dist_eq] using hN₀ m (le_trans (le_max_left _ _) hm) n
            (le_trans (le_max_left _ _) hn))
    nlinarith [dist_nonneg (x := S m) (y := S n)]
  obtain ⟨H_Lp, hH_tendsto⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  let H : ℝ → ℝ := (H_Lp : ℝ → ℝ)
  have hH2 : MemLp H 2 intervalMeasure := Lp.memLp H_Lp
  have hH_coeff : ∀ k ≥ r, ∫ t in (-1 : ℝ)..1, H t * orthonormalAssocLegendre r k t = d k := by
    intro k hk
    have h_inner_eq :
        inner ℝ H_Lp (ψ k) = ∫ t in (-1 : ℝ)..1, H t * orthonormalAssocLegendre r k t := by
      dsimp [ψ]
      rw [MeasureTheory.L2.inner_toLp,
        congrArg (fun μ ↦ ∫ x, inner ℝ (H x) (orthonormalAssocLegendre r k x) ∂μ) hcongr,
        ← intervalIntegral.integral_of_le (by norm_num)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have h_lim : Tendsto (fun N : ℕ ↦ inner ℝ (S N) (ψ k)) atTop (nhds (inner ℝ H_Lp (ψ k))) :=
      hH_tendsto.inner tendsto_const_nhds
    have h_ev : ∀ N ≥ k, inner ℝ (S N) (ψ k) = d k := fun N hN ↦ by
      dsimp [S]; rw [sum_inner]
      have hterm : ∀ m ∈ Finset.Icc r N,
          inner ℝ (d m • ψ m) (ψ k) = if m = k then d k else 0 := fun m hm ↦ by
        rw [real_inner_smul_left, hψ_inner (Finset.mem_Icc.mp hm).1]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp [hmk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc r N) k (fun _ ↦ d k),
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hN⟩) h]
    rw [← h_inner_eq]
    exact tendsto_nhds_unique h_lim (tendsto_atTop_of_eventually_const (i₀ := k) h_ev)
  let g_r : ℝ → ℝ := (Set.Ioo (-1 : ℝ) 1).indicator
    fun t ↦ (-1 : ℝ) ^ r * (1 - t ^ 2) ^ (-((r : ℝ) / 2)) * H t
  let prim : ℕ → ℝ → ℝ := Nat.rec g_r fun _ prev t ↦ ∫ u in (0 : ℝ)..t, prev u
  let g_tilde : ℕ → ℝ → ℝ := fun j ↦ prim (r - j)
  have hg_r_meas : AEStronglyMeasurable g_r (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (-1 : ℝ) ^ r * (1 - t ^ 2) ^ (-((r : ℝ) / 2)))
        (Set.Ioo (-1 : ℝ) 1) :=
      continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
        fun t ht ↦ Or.inl (by change 1 - t ^ 2 ≠ 0; nlinarith [ht.1, ht.2]))
    have hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      hH2.aestronglyMeasurable.mono_measure (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ((hcont.aestronglyMeasurable measurableSet_Ioo).mul hH_meas).indicator measurableSet_Ioo
  have hg_r_int : IntervalIntegrable (fun t ↦ weightedSobolevWeight r t * (g_r t) ^ 2)
      volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegrable_sq_of_memLp_two hH2)).congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_Ioc_imp_Ioo] with t ht hIoc
    have hIoo := ht hIoc; dsimp [g_r]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [hIoo.1, hIoo.2]
    rw [Set.indicator_of_mem hIoo, weightedSobolevWeight_eq_one_sub_sq_pow, mul_pow, mul_pow,
      ← pow_mul, mul_comm r 2, pow_mul, neg_one_sq, one_pow, one_mul,
      sq ((1 - t ^ 2) ^ (-((r : ℝ) / 2))), ← mul_assoc, ← Real.rpow_natCast (1 - t ^ 2) r,
      ← Real.rpow_add h1t, ← Real.rpow_add h1t]
    have hexp : (r : ℝ) + (-((r : ℝ) / 2) + -((r : ℝ) / 2)) = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  have hg_r_eq : g_tilde r = g_r := by dsimp [g_tilde]; rw [Nat.sub_self]; rfl
  have hg_tilde_props : ∀ d_idx ≤ r,
      AEStronglyMeasurable (g_tilde (r - d_idx)) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) ∧
        IntervalIntegrable
          (fun t ↦ weightedSobolevWeight (r - d_idx) t * (g_tilde (r - d_idx) t) ^ 2)
          volume (-1) 1 := by
    intro d_idx hd_le
    induction d_idx with
    | zero =>
      show AEStronglyMeasurable (g_tilde (r - 0)) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) ∧
        IntervalIntegrable (fun t ↦ weightedSobolevWeight (r - 0) t * (g_tilde (r - 0) t) ^ 2)
          volume (-1) 1
      rw [Nat.sub_zero, hg_r_eq]; exact ⟨hg_r_meas, hg_r_int⟩
    | succ d_idx ih =>
      obtain ⟨hmeas_prev, hint_prev⟩ := ih (by omega)
      have hsub_eq : r - d_idx = (r - (d_idx + 1)) + 1 := by omega
      have hg_eq : g_tilde (r - (d_idx + 1)) =
          fun t ↦ ∫ u in (0 : ℝ)..t, g_tilde (r - d_idx) u := by
        ext t; dsimp [g_tilde]
        rw [show r - (r - (d_idx + 1)) = (r - (r - d_idx)) + 1 by omega]
      rw [hg_eq]
      have hint_prev' : IntervalIntegrable
          (fun t ↦ weightedSobolevWeight ((r - (d_idx + 1)) + 1) t * (g_tilde (r - d_idx) t) ^ 2)
          volume (-1) 1 := by rwa [← hsub_eq]
      exact weighted_sq_integrable_primitive hmeas_prev hint_prev'
  have hg_tilde_meas : ∀ j ≤ r,
      AEStronglyMeasurable (g_tilde j) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := fun j hj ↦ by
    have h := (hg_tilde_props (r - j) (by omega)).1; rwa [Nat.sub_sub_self hj] at h
  have hg_tilde_int : ∀ j ≤ r,
      IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g_tilde j t) ^ 2) volume (-1) 1 :=
    fun j hj ↦ by have h := (hg_tilde_props (r - j) (by omega)).2; rwa [Nat.sub_sub_self hj] at h
  have hg_tilde_ac : ∀ j < r, ∀ η₁ η₂ : ℝ, -1 < η₁ → η₁ < η₂ → η₂ < 1 →
      IntervalIntegrable (g_tilde (j + 1)) volume η₁ η₂ ∧
        ∀ t ∈ Set.Icc η₁ η₂, g_tilde j t - g_tilde j η₁ = ∫ u in η₁..t, g_tilde (j + 1) u := by
    intro j hj η₁ η₂ h1 h12 h2
    have hint_sub : ∀ a b : ℝ, -1 < a → a < 1 → -1 < b → b < 1 →
        IntervalIntegrable (g_tilde (j + 1)) volume a b :=
      fun a b ha1 ha2 hb1 hb2 ↦ intervalIntegrable_on_subinterval_of_weighted_sq
        (hg_tilde_meas (j + 1) (by omega)) (hg_tilde_int (j + 1) (by omega)) ha1 ha2 hb1 hb2
    refine ⟨hint_sub η₁ η₂ h1 (by linarith) (by linarith) h2, fun t ht ↦ ?_⟩
    have hg_eq : ∀ x : ℝ, g_tilde j x = ∫ u in (0 : ℝ)..x, g_tilde (j + 1) u := fun x ↦ by
      dsimp [g_tilde]; rw [show r - j = (r - (j + 1)) + 1 by omega]
    rw [hg_eq t, hg_eq η₁]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 η₁ (by norm_num) (by norm_num) h1 (by linarith))
      (hint_sub η₁ t h1 (by linarith) (by linarith [ht.1]) (by linarith [ht.2]))
    linarith
  have hcoeff_ge : ∀ k ≥ r, fourierLegendreCoeff (g_tilde 0) k = fourierLegendreCoeff f k := by
    intro k hk
    have hibp := ibp_weighted_legendre hk hg_tilde_ac hg_tilde_int hg_tilde_meas
    rw [hg_r_eq] at hibp
    have hassoc := integral_orthonormalAssocLegendre_mul_rpow
      (G := fun t ↦ (-1 : ℝ) ^ r * H t) (g_r := g_r) (r := r) (k := k) fun t ht ↦ by
        dsimp [g_r]; rw [Set.indicator_of_mem ht]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        calc (-1 : ℝ) ^ r * H t
            = (-1 : ℝ) ^ r *
                (((1 - t ^ 2) ^ ((r : ℝ) / 2) * (1 - t ^ 2) ^ (-((r : ℝ) / 2))) * H t) := by
              rw [← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, one_mul]
          _ = _ := by ring
    rw [show (∫ t in (-1 : ℝ)..1, ((-1 : ℝ) ^ r * H t) * orthonormalAssocLegendre r k t) =
          (-1 : ℝ) ^ r * d k by
        rw [show (fun t : ℝ ↦ ((-1 : ℝ) ^ r * H t) * orthonormalAssocLegendre r k t) =
            fun t ↦ (-1 : ℝ) ^ r * (H t * orthonormalAssocLegendre r k t) by ext t; ring,
          intervalIntegral.integral_const_mul, hH_coeff k hk]] at hassoc
    have hsign_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
    have hd_eq : d k = Real.sqrt (((2 * (k : ℝ) + 1) / 2) *
        (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ))) *
        ∫ t in (-1 : ℝ)..1,
          (1 - t ^ 2) ^ r * g_r t * ((Polynomial.derivative^[r]) (Polynomial.legendre k)).eval t :=
      mul_left_cancel₀ hsign_ne (by linarith [hassoc])
    dsimp [d] at hd_eq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hd_eq
    have h1 : (((k + r).factorial : ℝ) / ((k - r).factorial : ℝ)) *
        (∫ t in (-1 : ℝ)..1, g_tilde 0 t * (Polynomial.legendre k).eval t) *
        Real.sqrt (((2 * (k : ℝ) + 1) / 2) *
          (((k - r).factorial : ℝ) / ((k + r).factorial : ℝ))) =
        Real.sqrt (((k + r).factorial : ℝ) / ((k - r).factorial : ℝ)) *
          fourierLegendreCoeff f k := by
      rw [hibp, mul_comm (∫ _ in _.._, _), ← hd_eq]
    have hpos1 : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
    rw [show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring, Real.sqrt_mul hpos1,
      Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)] at h1
    have hne_a : Real.sqrt (((k - r).factorial : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    have hne_b : Real.sqrt (((k + r).factorial : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    have hsq_a : Real.sqrt (((k - r).factorial : ℝ)) ^ 2 = ((k - r).factorial : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hsq_b : Real.sqrt (((k + r).factorial : ℝ)) ^ 2 = ((k + r).factorial : ℝ) :=
      Real.sq_sqrt (by positivity)
    field_simp [hne_a, hne_b] at h1
    rw [hsq_a, hsq_b, show ((k : ℝ) * 2 + 1) / 2 = (k : ℝ) + 1 / 2 by ring] at h1
    have hfac1 : (0 : ℝ) < ((k + r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac2 : (0 : ℝ) < ((k - r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1' : ((k + r).factorial : ℝ) * ((k - r).factorial : ℝ) *
        (Real.sqrt ((k : ℝ) + 1 / 2) *
          ∫ t in (-1 : ℝ)..1, g_tilde 0 t * (Polynomial.legendre k).eval t) =
        ((k + r).factorial : ℝ) * ((k - r).factorial : ℝ) * fourierLegendreCoeff f k := by
      linear_combination h1
    rw [fourierLegendreCoeff_def,
      show (fun t : ℝ ↦ g_tilde 0 t * (orthonormalLegendre k).eval t) =
        fun t ↦ Real.sqrt ((k : ℝ) + 1 / 2) * (g_tilde 0 t * (Polynomial.legendre k).eval t) by
        ext t; rw [orthonormalLegendre_eval]; ring,
      intervalIntegral.integral_const_mul]
    exact mul_left_cancel₀ (mul_ne_zero hfac1.ne' hfac2.ne') h1'
  let c_low : ℕ → ℝ := fun m ↦ fourierLegendreCoeff f m - fourierLegendreCoeff (g_tilde 0) m
  let R : ℝ[X] := ∑ m ∈ Finset.range r, Polynomial.C (c_low m) * orthonormalLegendre m
  let f_rep : ℝ → ℝ := fun t ↦ g_tilde 0 t + R.eval t
  let g : ℕ → ℝ → ℝ := fun j t ↦ g_tilde j t + (Polynomial.derivative^[j] R).eval t
  have hcongr : intervalMeasure = volume.restrict (Set.Ioc (-1 : ℝ) 1) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  have hg0_mem2 : MemLp (g_tilde 0) 2 intervalMeasure := by
    rw [hcongr, memLp_two_iff_integrable_sq (hg_tilde_meas 0 (Nat.zero_le r))]
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hg_tilde_int 0 (Nat.zero_le r))
    have hw0 : (fun t ↦ weightedSobolevWeight 0 t * (g_tilde 0 t) ^ 2) =
        fun t ↦ (g_tilde 0 t) ^ 2 := by
      ext t; rw [weightedSobolevWeight_def]; ring
    rw [hw0] at h0; exact h0
  have hR_mem2 : MemLp (fun t ↦ R.eval t) 2 intervalMeasure :=
    memLp_two_of_continuous R.continuous
  have hf_rep2 : MemLp f_rep 2 intervalMeasure := hg0_mem2.add hR_mem2
  have hg_ac : ∀ j < r, ∀ η₁ η₂ : ℝ, -1 < η₁ → η₁ < η₂ → η₂ < 1 →
      IntervalIntegrable (g (j + 1)) volume η₁ η₂ ∧
        ∀ t ∈ Set.Icc η₁ η₂, g j t - g j η₁ = ∫ u in η₁..t, g (j + 1) u := by
    intro j hj η₁ η₂ h1 h12 h2
    obtain ⟨hint_t, hftc_t⟩ := hg_tilde_ac j hj η₁ η₂ h1 h12 h2
    have hiter : Polynomial.derivative^[j + 1] R =
        Polynomial.derivative^[j] (Polynomial.derivative R) :=
      Function.iterate_succ_apply Polynomial.derivative j R
    have hpoly_int : IntervalIntegrable
        (fun t ↦ (Polynomial.derivative^[j + 1] R).eval t) volume η₁ η₂ :=
      ((Polynomial.derivative^[j + 1] R).continuous).intervalIntegrable _ _
    refine ⟨hint_t.add hpoly_int, fun t ht ↦ ?_⟩
    have hpoly_ftc : (Polynomial.derivative^[j] R).eval t - (Polynomial.derivative^[j] R).eval η₁ =
        ∫ u in η₁..t, (Polynomial.derivative^[j + 1] R).eval u := by
      symm; rw [Function.iterate_succ_apply' Polynomial.derivative j R]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_poly_eval (Polynomial.derivative^[j] R) x)
        (((Polynomial.derivative (Polynomial.derivative^[j] R)).continuous).intervalIntegrable _ _)
    rw [hiter] at hpoly_ftc
    dsimp [g]
    rw [intervalIntegral.integral_add (hint_t.mono_set (by
      rw [Set.uIcc_of_le h12.le] at *; rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2))
      (((Polynomial.derivative^[j] (Polynomial.derivative R)).continuous).intervalIntegrable _ _)]
    linarith [hftc_t t ht, hpoly_ftc]
  have hg_int : ∀ j ≤ r,
      IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g j t) ^ 2) volume (-1) 1 := by
    intro j hj
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    let Q := Polynomial.derivative^[j] R
    have hw_cont : Continuous (weightedSobolevWeight j) := continuous_weightedSobolevWeight j
    have hdom : IntegrableOn (fun t ↦ 2 * (weightedSobolevWeight j t * (g_tilde j t) ^ 2) +
        2 * (weightedSobolevWeight j t * (Q.eval t) ^ 2)) (Set.Ioc (-1 : ℝ) 1) volume :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hg_tilde_int j hj)).const_mul 2).add
        ((((by fun_prop : Continuous fun t : ℝ ↦
          weightedSobolevWeight j t * (Q.eval t) ^ 2).integrableOn_Ioc)).const_mul 2)
    refine hdom.mono' (hw_cont.aestronglyMeasurable.mul
      (((hg_tilde_meas j hj).add Q.continuous.aestronglyMeasurable).pow 2)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hw_nn := weightedSobolevWeight_nonneg j (Set.Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn (sq_nonneg _))]
    have hsq : (g_tilde j t + Q.eval t) ^ 2 ≤ 2 * (g_tilde j t) ^ 2 + 2 * (Q.eval t) ^ 2 := by
      nlinarith [sq_nonneg (g_tilde j t - Q.eval t)]
    dsimp [g, Q]
    calc weightedSobolevWeight j t * (g_tilde j t + Q.eval t) ^ 2
        ≤ weightedSobolevWeight j t * (2 * (g_tilde j t) ^ 2 + 2 * (Q.eval t) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hw_nn
      _ = _ := by ring
  have hcoeff_all : ∀ k : ℕ, fourierLegendreCoeff f_rep k = fourierLegendreCoeff f k := by
    intro k
    have hR_coeff : fourierLegendreCoeff (fun t ↦ R.eval t) k =
        ∑ m ∈ Finset.range r,
          c_low m * fourierLegendreCoeff (fun t ↦ (orthonormalLegendre m).eval t) k := by
      have heval : ∀ t : ℝ, R.eval t =
          ∑ m ∈ Finset.range r, c_low m * (orthonormalLegendre m).eval t := by
        intro t; dsimp [R]
        simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
          map_sum (Polynomial.evalRingHom t)
            (fun m ↦ Polynomial.C (c_low m) * orthonormalLegendre m) (Finset.range r)
      have hcongr_R : fourierLegendreCoeff (fun t ↦ R.eval t) k =
          fourierLegendreCoeff
            (fun t ↦ ∑ m ∈ Finset.range r, c_low m * (orthonormalLegendre m).eval t) k := by
        rw [fourierLegendreCoeff_def, fourierLegendreCoeff_def]; simp_rw [heval]
      rw [hcongr_R, fourierLegendreCoeff_def]
      simp_rw [Finset.sum_mul, mul_assoc]
      refine (intervalIntegral_finset_sum_fun (Finset.range r) _ fun m _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable _ _).trans ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, fourierLegendreCoeff_def]
    rw [fourierLegendreCoeff_add (intervalIntegrable_of_memLp_two hg0_mem2)
      (intervalIntegrable_of_memLp_two hR_mem2), hR_coeff]
    simp_rw [fourierLegendreCoeff_orthonormalLegendre]
    by_cases hkr : k < r
    · rw [show ∑ m ∈ Finset.range r, c_low m * (if m = k then (1 : ℝ) else 0) = c_low k by
        have h1 : ∀ m ∈ Finset.range r, c_low m * (if m = k then (1 : ℝ) else 0) =
            if m = k then c_low k else 0 := fun m _ ↦ by split_ifs with hmk <;> simp [hmk]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range r) k (fun _ ↦ c_low k),
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hkr) h]]
      dsimp [c_low]; ring
    · have hzero : ∑ m ∈ Finset.range r, c_low m * (if m = k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
          simp [hmk]
      rw [hzero, add_zero, hcoeff_ge k (by omega)]
  have hae_eq : f_rep =ᵐ[intervalMeasure] f := by
    let h_diff : ℝ → ℝ := fun t ↦ f_rep t - f t
    have hdiff_mem : MemLp h_diff 2 intervalMeasure := hf_rep2.sub hf2
    have hdiff_coeff : ∀ k : ℕ, fourierLegendreCoeff h_diff k = 0 := fun k ↦ by
      rw [fourierLegendreCoeff_sub (intervalIntegrable_of_memLp_two hf_rep2)
        (intervalIntegrable_of_memLp_two hf2), hcoeff_all k, sub_self]
    have hint_zero : ∫ t in (-1 : ℝ)..1, (h_diff t) ^ 2 = 0 := by
      rw [← tsum_fourierLegendreCoeff_sq_eq_integral_sq hdiff_mem]
      simp [hdiff_coeff]
    rw [intervalIntegral.integral_of_le (by norm_num),
      integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
          (intervalIntegrable_sq_of_memLp_two hdiff_mem))] at hint_zero
    rw [hcongr]
    filter_upwards [hint_zero] with t ht
    have h0 : h_diff t = 0 := sq_eq_zero_iff.mp ht
    dsimp [h_diff] at h0; linarith
  exact ⟨f_rep, hae_eq, (memWeightedSobolevL2_iff r f_rep).mpr ⟨hf_rep2, g, rfl, hg_ac, hg_int⟩⟩

/-- Remark `\ref{Tom}` (full equivalence): for $r \ge 1$, a function $f$ belongs to $W_2^r$ if
and only if it admits an `intervalMeasure`-a.e. representative in $L_2^r$. -/
theorem memWeightedWiener_two_iff_exists_ae_eq_memWeightedSobolevL2 {r : ℕ} (hr : 1 ≤ r)
    (f : ℝ → ℝ) :
    MemWeightedWiener 2 (r : ℝ) f ↔
      ∃ f_rep : ℝ → ℝ, f_rep =ᵐ[intervalMeasure] f ∧ MemWeightedSobolevL2 r f_rep := by
  refine ⟨exists_ae_eq_memWeightedSobolevL2_of_memWeightedWiener_two hr, ?_⟩
  rintro ⟨f_rep, hae, hrep⟩
  have hrepW := memWeightedWiener_two_of_memWeightedSobolevL2 hr hrep
  obtain ⟨hf_rep2, hsumm⟩ := (memWeightedWiener_iff 2 (r : ℝ) f_rep).mp hrepW
  have hf2 : MemLp f 2 intervalMeasure := hf_rep2.ae_eq hae
  rw [memWeightedWiener_iff]
  refine ⟨hf2, hsumm.congr fun k ↦ ?_⟩
  have hcoeff : fourierLegendreCoeff f_rep k = fourierLegendreCoeff f k := by
    rw [fourierLegendreCoeff_def, fourierLegendreCoeff_def,
      intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    have hcongr : intervalMeasure = volume.restrict (Set.Ioc (-1 : ℝ) 1) :=
      (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
    rw [hcongr] at hae
    exact integral_congr_ae (hae.mono fun t ht ↦ by simp [ht])
  simp [hcoeff]

end

end Papers.arxiv_2506_11529
