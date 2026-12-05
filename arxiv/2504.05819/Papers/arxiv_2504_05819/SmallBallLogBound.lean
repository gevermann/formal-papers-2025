module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2504_05819.MultiIndexTaylor
public import TauCeti.Algebra.Polynomial.Splits

/-!
# Univariate Directional Polynomial Factorization and Radial Log-Density Lower Bound

This module formalizes the one-dimensional complex root-factorization and Jensen/log-integral
argument in the proof of Lemma 3.1 (Section 5, eqs. (5.4)–(5.6)): for any directional polynomial
$Q_v(t) = \sum_{|k| < K} \alpha_k \prod_{l=0}^{J-1} (t v_l)^{k_l}$ normalized by $\alpha_0 = 1$
and any radial probability density $q(t)$ on $(0, \infty)$ satisfying $t q(t) \le c_1 J$,
$$\int_0^\infty Q_v(t)^2 q(t)\,dt \ge \exp(-8 c_1 (K - 1)) J^{-(8 c_1 + 2)(K - 1)}.$$

## Main declarations

* `Papers.arxiv_2504_05819.univariateDirPoly`: directional univariate polynomial $Q_v(t)$ over
  $\mathbb{C}$.
* `Papers.arxiv_2504_05819.univariateDirPoly_eval_real`: real evaluation formula for $Q_v(t)$ at
  $t \in \mathbb{R}$.
* `Papers.arxiv_2504_05819.lintegral_dirPoly_sq_mul_density_ge`: lower bound on
  $\int_{(0, \infty)}^- Q_v(t)^2 q(t)\,dt$.

## Source correspondence

* Section 5 (`main.tex`, lines 375–396): all declarations in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators Finset ENNReal NNReal

namespace Papers.arxiv_2504_05819

section SmallBallLogBound

/-- Univariate directional polynomial $Q_v(t) = \sum_{|k| < K} \alpha_k \prod_l (t v_l)^{k_l}$
viewed in $\mathbb{C}[X]$. -/
def univariateDirPoly {J K : ℕ} (α : multiIndexSet J K → ℝ) (v : Fin J → ℝ) :
    Polynomial ℂ :=
  ∑ k : multiIndexSet J K,
    Polynomial.C ((α k : ℂ) * ∏ l : Fin J, (v l : ℂ) ^ (k.1 l)) *
      Polynomial.X ^ (multiIndexDeg k.1)

/-- Definitional unfolding of `univariateDirPoly`. -/
theorem univariateDirPoly_def {J K : ℕ} (α : multiIndexSet J K → ℝ) (v : Fin J → ℝ) :
    univariateDirPoly α v =
      ∑ k : multiIndexSet J K,
        Polynomial.C ((α k : ℂ) * ∏ l : Fin J, (v l : ℂ) ^ (k.1 l)) *
          Polynomial.X ^ (multiIndexDeg k.1) := by
  rfl

private theorem univariateDirPoly_coeff_zero {J K : ℕ} (hK : 1 ≤ K)
    {α : multiIndexSet J K → ℝ} (hα0 : α ⟨0, zero_mem_multiIndexSet hK⟩ = 1) (v : Fin J → ℝ) :
    (univariateDirPoly α v).coeff 0 = 1 := by
  change (Polynomial.lcoeff ℂ 0) (univariateDirPoly α v) = 1
  rw [univariateDirPoly, map_sum, Finset.sum_eq_single ⟨0, zero_mem_multiIndexSet hK⟩]
  · simp [multiIndexDeg_zero, hα0]
  · intro k _ hkne
    have hdeg_ne : multiIndexDeg k.1 ≠ 0 := by
      intro hdeg0
      apply hkne
      ext l
      rw [multiIndexDeg_def, Finset.sum_eq_zero_iff] at hdeg0
      exact hdeg0 l (Finset.mem_univ l)
    simp [Polynomial.coeff_X_pow, Ne.symm hdeg_ne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem univariateDirPoly_natDegree_le {J K : ℕ} (hK : 1 ≤ K)
    (α : multiIndexSet J K → ℝ) (v : Fin J → ℝ) :
    (univariateDirPoly α v).natDegree ≤ K - 1 := by
  rw [univariateDirPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact (mem_multiIndexSet_iff_le_pred hK).mp k.2

private theorem univariateDirPoly_eval_ofReal {J K : ℕ} (α : multiIndexSet J K → ℝ)
    (v : Fin J → ℝ) (t : ℝ) :
    (univariateDirPoly α v).eval (t : ℂ) =
      ((∑ k : multiIndexSet J K, α k * ∏ l : Fin J, (t * v l) ^ (k.1 l) : ℝ) : ℂ) := by
  change (Polynomial.aeval (t : ℂ)) (univariateDirPoly α v) = _
  rw [univariateDirPoly, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, Polynomial.aeval_def, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Algebra.algebraMap_self, RingHom.id_apply, multiIndexDeg_def]
  have hpow : (t : ℂ) ^ (∑ l : Fin J, k.1 l) = ∏ l : Fin J, (t : ℂ) ^ (k.1 l) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hpow, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod :
      (∏ l : Fin J, (v l : ℂ) ^ (k.1 l) * (t : ℂ) ^ (k.1 l)) =
        ((∏ l : Fin J, (t * v l) ^ (k.1 l) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    ring
  rw [hprod, ← Complex.ofReal_mul]

/-- Real evaluation of `univariateDirPoly` at $t \in \mathbb{R}$. -/
theorem univariateDirPoly_eval_real {J K : ℕ} (α : multiIndexSet J K → ℝ)
    (v : Fin J → ℝ) (t : ℝ) :
    ((univariateDirPoly α v).eval (t : ℂ)).re =
      ∑ k : multiIndexSet J K, α k * ∏ l : Fin J, (t * v l) ^ (k.1 l) := by
  rw [univariateDirPoly_eval_ofReal, Complex.ofReal_re]

private theorem univariateDirPoly_eval_sq_ge {J K : ℕ} (hK : 1 ≤ K)
    {α : multiIndexSet J K → ℝ} (hα0 : α ⟨0, zero_mem_multiIndexSet hK⟩ = 1)
    (v : Fin J → ℝ) :
    ∃ R : Multiset ℝ,
      R.card ≤ K - 1 ∧
      (∀ r ∈ R, 0 < r) ∧
      ∀ {y : ℝ}, 0 ≤ y →
        (R.map fun r ↦ |1 - y / r| ^ 2).prod ≤ ((univariateDirPoly α v).eval (y : ℂ)).re ^ 2 := by
  let P := univariateDirPoly α v
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcoeff0 : P.coeff 0 = 1 := univariateDirPoly_coeff_zero hK hα0 v
  have hfact := hsplits.eq_prod_roots_of_coeff_zero_eq_one hcoeff0
  refine ⟨P.roots.map norm, ?_, ?_, fun {y} hy ↦ ?_⟩
  · rw [Multiset.card_map, ← hsplits.natDegree_eq_card_roots]
    exact univariateDirPoly_natDegree_le hK α v
  · intro r hr
    rcases Multiset.mem_map.mp hr with ⟨ζ, hζ, rfl⟩
    rw [norm_pos_iff]
    intro hζ0
    have hroot : P.IsRoot ζ := Polynomial.isRoot_of_mem_roots hζ
    rw [Polynomial.IsRoot.def, hζ0, ← Polynomial.coeff_zero_eq_eval_zero, hcoeff0] at hroot
    exact one_ne_zero hroot
  · have hnorm_sq : ‖P.eval (y : ℂ)‖ ^ 2 = (P.eval (y : ℂ)).re ^ 2 := by
      change ‖(univariateDirPoly α v).eval (y : ℂ)‖ ^ 2 =
        ((univariateDirPoly α v).eval (y : ℂ)).re ^ 2
      rw [univariateDirPoly_eval_ofReal, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have heval_prod : ‖P.eval (y : ℂ)‖ =
        (P.roots.map fun ζ ↦ ‖(1 : ℂ) - ζ⁻¹ * (y : ℂ)‖).prod := by
      conv_lhs => rw [hfact]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.norm_prod, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun ζ _ ↦ by simp [Function.comp_apply]
    change _ ≤ (P.eval (y : ℂ)).re ^ 2
    rw [← hnorm_sq, heval_prod, Multiset.map_map]
    dsimp only [Function.comp_def]
    rw [Multiset.prod_map_pow]
    have hprod_le :
        (Multiset.map (fun x ↦ |1 - y / ‖x‖|) P.roots).prod ≤
          (Multiset.map (fun ζ ↦ ‖(1 : ℂ) - ζ⁻¹ * (y : ℂ)‖) P.roots).prod := by
      refine Multiset.induction_on P.roots (by simp) fun ζ s ih ↦ ?_
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have htri : |1 - y / ‖ζ‖| ≤ ‖(1 : ℂ) - ζ⁻¹ * (y : ℂ)‖ := by
        have hnorm_rhs : ‖ζ⁻¹ * (y : ℂ)‖ = y / ‖ζ‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy, div_eq_inv_mul]
        rw [← (norm_one : ‖(1 : ℂ)‖ = 1), ← hnorm_rhs]
        exact abs_norm_sub_norm_le _ _
      exact mul_le_mul htri ih (Multiset.prod_nonneg fun r hr ↦ by
        rcases Multiset.mem_map.mp hr with ⟨_, _, rfl⟩; exact abs_nonneg _) (norm_nonneg _)
    exact pow_le_pow_left₀ (Multiset.prod_nonneg fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨_, _, rfl⟩; exact abs_nonneg _) hprod_le 2

private theorem intervalIntegral_log_abs_one_sub {J : ℕ} (hJ : 2 ≤ J) :
    (∫ z in (1 - (J : ℝ)⁻¹)..(1 + (J : ℝ)⁻¹), Real.log |1 - z|) =
      -2 * (J : ℝ)⁻¹ * (Real.log J + 1) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJinv_pos : (0 : ℝ) < (J : ℝ)⁻¹ := inv_pos.mpr hJ_pos
  have hleft : (∫ z in (1 - (J : ℝ)⁻¹)..(1 : ℝ), Real.log |1 - z|) =
      (J : ℝ)⁻¹ * Real.log (J : ℝ)⁻¹ - (J : ℝ)⁻¹ := by
    have hcongr : (∫ z in (1 - (J : ℝ)⁻¹)..(1 : ℝ), Real.log |1 - z|) =
        ∫ z in (1 - (J : ℝ)⁻¹)..(1 : ℝ), Real.log (1 - z) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (by linarith)]
      exact Filter.Eventually.of_forall fun z hz ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
    rw [hcongr, intervalIntegral.integral_comp_sub_left Real.log 1]
    simp only [sub_self, sub_sub_cancel, integral_log_from_zero]
  have hright : (∫ z in (1 : ℝ)..(1 + (J : ℝ)⁻¹), Real.log |1 - z|) =
      (J : ℝ)⁻¹ * Real.log (J : ℝ)⁻¹ - (J : ℝ)⁻¹ := by
    have hcongr : (∫ z in (1 : ℝ)..(1 + (J : ℝ)⁻¹), Real.log |1 - z|) =
        ∫ z in (1 : ℝ)..(1 + (J : ℝ)⁻¹), Real.log (z - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (by linarith)]
      exact Filter.Eventually.of_forall fun z hz ↦ by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hz.1)]
    rw [hcongr, intervalIntegral.integral_comp_sub_right Real.log 1]
    simp only [sub_self, add_sub_cancel_left, integral_log_from_zero]
  have hint_l : IntervalIntegrable (fun z ↦ Real.log |1 - z|) volume (1 - (J : ℝ)⁻¹) 1 := by
    have h1 : IntervalIntegrable (fun z ↦ Real.log (1 - z)) volume (1 - (J : ℝ)⁻¹) 1 := by
      simpa using ((intervalIntegral.intervalIntegrable_log'
        (a := 0) (b := (J : ℝ)⁻¹)).comp_sub_left 1).symm
    refine h1.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
      Set.uIoc_of_le (by linarith)]
    exact Filter.Eventually.of_forall fun z hz ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
  have hint_r : IntervalIntegrable (fun z ↦ Real.log |1 - z|) volume 1 (1 + (J : ℝ)⁻¹) := by
    have h1 : IntervalIntegrable (fun z ↦ Real.log (z - 1)) volume 1 (1 + (J : ℝ)⁻¹) := by
      simpa [add_comm] using
        (intervalIntegral.intervalIntegrable_log' (a := 0) (b := (J : ℝ)⁻¹)).comp_sub_right 1
    refine h1.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
      Set.uIoc_of_le (by linarith)]
    exact Filter.Eventually.of_forall fun z hz ↦ by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hz.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r, hleft, hright, Real.log_inv]
  ring

private theorem integral_log_min_one_sub_div_ge {J : ℕ} (hJ : 2 ≤ J) {c₁ r : ℝ}
    (hc₁ : 0 < c₁) (hr : 0 < r) {q : ℝ → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y)
    (hq_int : IntegrableOn q (Ioi 0) volume)
    (hq_one : ∫ y in Ioi (0 : ℝ), q y = 1)
    (hq_bound : ∀ y > 0, y * q y ≤ c₁ * (J : ℝ)) :
    IntegrableOn (fun y ↦ Real.log (min 1 |1 - y / r|) * q y) (Ioi 0) volume ∧
      -4 * c₁ - (4 * c₁ + 1) * Real.log J ≤
        ∫ y in Ioi (0 : ℝ), Real.log (min 1 |1 - y / r|) * q y := by
  have hJ_ge2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJinv_le : (J : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hJ_ge2
  have hJinv_pos : (0 : ℝ) < (J : ℝ)⁻¹ := inv_pos.mpr hJ_pos
  have hlogJ_nonneg : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  let a := r * (1 - (J : ℝ)⁻¹)
  let b := r * (1 + (J : ℝ)⁻¹)
  have ha_pos : 0 < a := mul_pos hr (by linarith)
  have har : a < r := mul_lt_of_lt_one_right hr (by linarith)
  have hrb : r < b := lt_mul_of_one_lt_right hr (by linarith)
  have hab : a < b := lt_trans har hrb
  have hsub : Ioc a b ⊆ Ioi 0 := fun y hy ↦ lt_trans ha_pos hy.1
  have hunion : Ioc a b ∪ (Ioi (0 : ℝ) \ Ioc a b) = Ioi 0 := Set.union_sdiff_cancel hsub
  have h_in_le : ∀ y ∈ Ioc a b, |1 - y / r| ≤ (J : ℝ)⁻¹ := fun y hy ↦ by
    rw [abs_le]
    have h1 : 1 - (J : ℝ)⁻¹ < y / r :=
      (lt_div_iff₀ hr).mpr (by simpa [a, mul_comm] using hy.1)
    have h2 : y / r ≤ 1 + (J : ℝ)⁻¹ :=
      (div_le_iff₀ hr).mpr (by simpa [b, mul_comm] using hy.2)
    constructor <;> linarith
  have h_out_ge : ∀ y ∈ Ioi (0 : ℝ) \ Ioc a b, (J : ℝ)⁻¹ ≤ |1 - y / r| := fun y hy ↦ by
    have hnot : ¬ (a < y ∧ y ≤ b) := by simpa [Ioc] using hy.2
    rcases le_or_gt y a with hya | hya
    · have hyr : y / r ≤ 1 - (J : ℝ)⁻¹ :=
        (div_le_iff₀ hr).mpr (by simpa [a, mul_comm] using hya)
      exact le_trans (by linarith) (le_abs_self _)
    · have hyb : b < y := lt_of_not_ge fun hyb' ↦ hnot ⟨hya, hyb'⟩
      have hyr : 1 + (J : ℝ)⁻¹ < y / r :=
        (lt_div_iff₀ hr).mpr (by simpa [b, mul_comm] using hyb)
      have hsub_ge : (J : ℝ)⁻¹ ≤ y / r - 1 := by linarith
      exact hsub_ge.trans (by rw [abs_sub_comm]; exact le_abs_self (y / r - 1))
  have hint_log_ab : IntegrableOn (fun y ↦ Real.log |1 - y / r|) (Ioc a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hab)]
    have hint_l : IntervalIntegrable (fun y ↦ Real.log |1 - y / r|) volume a r := by
      have h1a : IntervalIntegrable (fun y ↦ Real.log (r - y)) volume a r := by
        simpa [sub_sub_cancel] using
          ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := r - a)).comp_sub_left r).symm
      have h1 : IntervalIntegrable (fun y ↦ Real.log (r - y) - Real.log r) volume a r :=
        h1a.sub intervalIntegrable_const
      refine h1.congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
        Set.uIoc_of_le (le_of_lt har)]
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ r} = 0)] with y hyr hy
      have hpos : 0 < r - y := sub_pos.mpr (lt_of_le_of_ne hy.2 hyr)
      have hquot : 1 - y / r = (r - y) / r := by field_simp [hr.ne']
      rw [hquot, abs_of_pos (div_pos hpos hr), Real.log_div hpos.ne' hr.ne']
    have hint_r : IntervalIntegrable (fun y ↦ Real.log |1 - y / r|) volume r b := by
      have h1a : IntervalIntegrable (fun y ↦ Real.log (y - r)) volume r b := by
        simpa [sub_self, add_sub_cancel] using
          (intervalIntegral.intervalIntegrable_log' (a := 0) (b := b - r)).comp_sub_right r
      have h1 : IntervalIntegrable (fun y ↦ Real.log (y - r) - Real.log r) volume r b :=
        h1a.sub intervalIntegrable_const
      refine h1.congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
        Set.uIoc_of_le (le_of_lt hrb)]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      have hpos : 0 < y - r := sub_pos.mpr hy.1
      have hquot : 1 - y / r = -(y - r) / r := by field_simp [hr.ne']; ring
      rw [hquot, abs_div, abs_neg, abs_of_pos hpos, abs_of_pos hr, Real.log_div hpos.ne' hr.ne']
    exact hint_l.trans hint_r
  have hmeas_log : Measurable fun y : ℝ ↦ Real.log (min 1 |1 - y / r|) :=
    Real.measurable_log.comp
      (measurable_const.min (continuous_const.sub (continuous_id.div_const r)).norm.measurable)
  have hpt_out : ∀ y ∈ Ioi (0 : ℝ) \ Ioc a b,
      (-Real.log J) * q y ≤ Real.log (min 1 |1 - y / r|) * q y := fun y hy ↦ by
    have hmin_ge : (J : ℝ)⁻¹ ≤ min 1 |1 - y / r| := le_min (by linarith) (h_out_ge y hy)
    have hlog_ge : -Real.log J ≤ Real.log (min 1 |1 - y / r|) := by
      rw [← Real.log_inv]
      exact Real.log_le_log hJinv_pos hmin_ge
    exact mul_le_mul_of_nonneg_right hlog_ge (hq_nonneg y)
  have hpt_in : ∀ y ∈ Ioc a b,
      (c₁ * (J : ℝ) / a) * Real.log |1 - y / r| ≤ Real.log (min 1 |1 - y / r|) * q y := by
    intro y hy
    have hy_pos : 0 < y := lt_trans ha_pos hy.1
    have hmin_eq : min 1 |1 - y / r| = |1 - y / r| :=
      min_eq_right (le_trans (h_in_le y hy) (by linarith))
    rw [hmin_eq]
    have hlog_nonpos : Real.log |1 - y / r| ≤ 0 :=
      Real.log_nonpos (abs_nonneg _) (le_trans (h_in_le y hy) (by linarith))
    have h1 : Real.log |1 - y / r| * q y ≥ (y / a) * (Real.log |1 - y / r| * q y) := by
      have hya_ge : 1 ≤ y / a := (one_le_div ha_pos).mpr (le_of_lt hy.1)
      have hprod_nonpos : Real.log |1 - y / r| * q y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hlog_nonpos (hq_nonneg y)
      nlinarith
    have h3 : (Real.log |1 - y / r| / a) * (y * q y) ≥
        (Real.log |1 - y / r| / a) * (c₁ * (J : ℝ)) :=
      mul_le_mul_of_nonpos_left (hq_bound y hy_pos)
        (div_nonpos_of_nonpos_of_nonneg hlog_nonpos (le_of_lt ha_pos))
    have h2 : (y / a) * (Real.log |1 - y / r| * q y) =
        (Real.log |1 - y / r| / a) * (y * q y) := by ring
    have h4 : (Real.log |1 - y / r| / a) * (c₁ * (J : ℝ)) =
        (c₁ * (J : ℝ) / a) * Real.log |1 - y / r| := by ring
    linarith
  have hint_out : IntegrableOn (fun y ↦ Real.log (min 1 |1 - y / r|) * q y)
      (Ioi (0 : ℝ) \ Ioc a b) volume := by
    refine ((hq_int.mono_set Set.sdiff_subset).const_mul (Real.log J)).mono'
      (hmeas_log.aestronglyMeasurable.mul
        (hq_int.mono_set Set.sdiff_subset).aestronglyMeasurable) ?_
    rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioc)]
    filter_upwards with y hy
    have hle0 : Real.log (min 1 |1 - y / r|) ≤ 0 :=
      Real.log_nonpos (le_min zero_le_one (abs_nonneg _)) (min_le_left _ _)
    have h1 := hpt_out y hy
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle0 (hq_nonneg y))]
    linarith
  have hint_in : IntegrableOn (fun y ↦ Real.log (min 1 |1 - y / r|) * q y) (Ioc a b) volume := by
    refine (hint_log_ab.const_mul (-(c₁ * (J : ℝ) / a))).mono'
      (hmeas_log.aestronglyMeasurable.mul (hq_int.mono_set hsub).aestronglyMeasurable) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with y hy
    have hle0 : Real.log (min 1 |1 - y / r|) ≤ 0 :=
      Real.log_nonpos (le_min zero_le_one (abs_nonneg _)) (min_le_left _ _)
    have h1 := hpt_in y hy
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle0 (hq_nonneg y))]
    linarith
  have hlog_int : IntegrableOn (fun y ↦ Real.log (min 1 |1 - y / r|) * q y) (Ioi 0) volume := by
    rw [← hunion]
    exact hint_in.union hint_out
  refine ⟨hlog_int, ?_⟩
  have hsplit :
      (∫ y in Ioi (0 : ℝ), Real.log (min 1 |1 - y / r|) * q y) =
        (∫ y in Ioc a b, Real.log (min 1 |1 - y / r|) * q y) +
          ∫ y in Ioi (0 : ℝ) \ Ioc a b, Real.log (min 1 |1 - y / r|) * q y := by
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioi.diff measurableSet_Ioc) hint_in hint_out
  have houter : -Real.log J ≤ ∫ y in Ioi (0 : ℝ) \ Ioc a b, Real.log (min 1 |1 - y / r|) * q y := by
    have hmono := setIntegral_mono_on ((hq_int.mono_set Set.sdiff_subset).const_mul (-Real.log J))
      hint_out (measurableSet_Ioi.diff measurableSet_Ioc) hpt_out
    rw [MeasureTheory.integral_const_mul] at hmono
    have hmass_le : (∫ y in Ioi (0 : ℝ) \ Ioc a b, q y) ≤ 1 := by
      rw [← hq_one]
      exact setIntegral_mono_set hq_int (Filter.Eventually.of_forall hq_nonneg)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    nlinarith
  have hinner : -4 * c₁ - 4 * c₁ * Real.log J ≤
      ∫ y in Ioc a b, Real.log (min 1 |1 - y / r|) * q y := by
    have hmono := setIntegral_mono_on (hint_log_ab.const_mul (c₁ * (J : ℝ) / a))
      hint_in measurableSet_Ioc hpt_in
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (le_of_lt hab)] at hmono
    have hchange : (∫ y in a..b, Real.log |1 - y / r|) =
        r * ∫ z in (1 - (J : ℝ)⁻¹)..(1 + (J : ℝ)⁻¹), Real.log |1 - z| := by
      have hrew : (∫ y in a..b, Real.log |1 - y / r|) = ∫ y in a..b, Real.log |1 - r⁻¹ * y| :=
        intervalIntegral.integral_congr fun y _ ↦ by simp [div_eq_inv_mul]
      rw [hrew, intervalIntegral.integral_comp_mul_left (fun z ↦ Real.log |1 - z|)
        (inv_ne_zero hr.ne'), inv_inv, smul_eq_mul]
      have ha' : r⁻¹ * a = 1 - (J : ℝ)⁻¹ := by simp only [a]; field_simp [hr.ne']
      have hb' : r⁻¹ * b = 1 + (J : ℝ)⁻¹ := by simp only [b]; field_simp [hr.ne']
      rw [ha', hb']
    rw [hchange, intervalIntegral_log_abs_one_sub hJ] at hmono
    have hcoeff_eq :
        (c₁ * (J : ℝ) / a) * (r * (-2 * (J : ℝ)⁻¹ * (Real.log J + 1))) =
          -(2 * c₁ / (1 - (J : ℝ)⁻¹)) * (Real.log J + 1) := by
      simp only [a]; field_simp [hr.ne', hJ_pos.ne']
    rw [hcoeff_eq] at hmono
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - (J : ℝ)⁻¹ := by linarith
    have hfrac_le : 2 * c₁ / (1 - (J : ℝ)⁻¹) ≤ 4 * c₁ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  linarith

/-- One-dimensional polynomial radial small-ball lower bound (Section 5, eqs. (5.4)–(5.6)). -/
theorem lintegral_dirPoly_sq_mul_density_ge {J K : ℕ} (hJ : 2 ≤ J) (hK : 1 ≤ K)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {α : multiIndexSet J K → ℝ}
    (hα0 : α ⟨0, zero_mem_multiIndexSet hK⟩ = 1) (v : Fin J → ℝ) {q : ℝ → ℝ}
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_one : ∫ y in Ioi (0 : ℝ), q y = 1)
    (hq_bound : ∀ y > 0, y * q y ≤ c₁ * (J : ℝ)) :
    ENNReal.ofReal
        (Real.exp (2 * ((K : ℝ) - 1) * (-4 * c₁ - (4 * c₁ + 1) * Real.log J))) ≤
      ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (((univariateDirPoly α v).eval (y : ℂ)).re ^ 2 * q y) := by
  have hq_int : IntegrableOn q (Ioi 0) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hq_one
    exact zero_ne_one hq_one
  have hJ_ge2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hlogJ_nonneg : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hK1_nonneg : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  set L := -4 * c₁ - (4 * c₁ + 1) * Real.log J
  have hL_nonpos : L ≤ 0 := by nlinarith
  let ν : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (q y))
  have hq_aem : AEMeasurable (fun y ↦ Real.toNNReal (q y)) (volume.restrict (Ioi 0)) :=
    hq_int.aestronglyMeasurable.real_toNNReal.aemeasurable
  have hq_coe : (fun y ↦ ((Real.toNNReal (q y) : ℝ≥0) : ℝ≥0∞)) = fun y ↦ ENNReal.ofReal (q y) := by
    ext y
    rw [Real.toNNReal_of_nonneg (hq_nonneg y)]
    exact (ENNReal.ofReal_eq_coe_nnreal (hq_nonneg y)).symm
  have hq_enn_aem : AEMeasurable (fun y ↦ ((Real.toNNReal (q y) : ℝ≥0) : ℝ≥0∞))
      (volume.restrict (Ioi 0)) := by
    rw [hq_coe]
    exact hq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hν_prob : IsProbabilityMeasure ν := by
    rw [MeasureTheory.isProbabilityMeasure_iff]
    dsimp only [ν]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h_eq : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (q y)) =
        ENNReal.ofReal (∫ y in Ioi (0 : ℝ), q y) :=
      (ofReal_integral_eq_lintegral_ofReal hq_int
        (Filter.Eventually.of_forall hq_nonneg)).symm
    rw [h_eq, hq_one, ENNReal.ofReal_one]
  have hν_int : ∀ {g : ℝ → ℝ}, AEStronglyMeasurable g (volume.restrict (Ioi 0)) →
      IntegrableOn (fun y ↦ g y * q y) (Ioi 0) volume →
      Integrable g ν ∧ ∫ y, g y ∂ν = ∫ y in Ioi (0 : ℝ), g y * q y := by
    intro g hg_meas hgq
    have hg_meas' : AEStronglyMeasurable g ν :=
      (hg_meas.aemeasurable.mono_ac
        (MeasureTheory.withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
    have hfin : HasFiniteIntegral g ν := by
      rw [HasFiniteIntegral]
      dsimp only [ν]
      rw [← hq_coe, MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀ hq_enn_aem hg_meas.eNorm]
      have hcongr : (fun y ↦ ((Real.toNNReal (q y) : ℝ≥0) : ℝ≥0∞) * ‖g y‖ₑ) =
          fun y ↦ ‖g y * q y‖ₑ := by
        ext y
        rw [congrFun hq_coe y, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul,
          abs_of_nonneg (hq_nonneg y), ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      simp only [Pi.mul_apply]
      simp_rw [congrFun hcongr]
      exact hgq.hasFiniteIntegral
    refine ⟨⟨hg_meas', hfin⟩, ?_⟩
    dsimp only [ν]
    rw [← hq_coe, integral_withDensity_eq_integral_smul₀ hq_aem]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hq_nonneg y), mul_comm]
  rcases univariateDirPoly_eval_sq_ge hK hα0 v with ⟨R, hR_card, hR_pos, hR_prod⟩
  let f : ℝ → ℝ := fun y ↦ 2 * (R.map fun r ↦ Real.log (min 1 |1 - y / r|)).sum
  have hf_meas : Measurable f := by
    refine measurable_const.mul (R.induction_on measurable_const fun r s ih ↦ ?_)
    have heq : (fun y : ℝ ↦ ((r ::ₘ s).map fun t ↦ Real.log (min 1 |1 - y / t|)).sum) =
        fun y : ℝ ↦ Real.log (min 1 |1 - y / r|) +
          (s.map fun t ↦ Real.log (min 1 |1 - y / t|)).sum := by
      ext y; simp [Multiset.map_cons, Multiset.sum_cons]
    rw [heq]
    exact (Real.measurable_log.comp
      (measurable_const.min (continuous_const.sub (continuous_id.div_const r)).norm.measurable)).add
      ih
  have hf_nonpos : ∀ y, f y ≤ 0 := fun y ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (R.induction_on (by simp) fun r s ih ↦ ?_)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_nonpos (Real.log_nonpos (le_min zero_le_one (abs_nonneg _)) (min_le_left _ _)) ih
  have hf_term : ∀ r ∈ R,
      IntegrableOn (fun y ↦ Real.log (min 1 |1 - y / r|) * q y) (Ioi 0) volume ∧
      L ≤ ∫ y in Ioi (0 : ℝ), Real.log (min 1 |1 - y / r|) * q y := fun r hr ↦
    integral_log_min_one_sub_div_ge hJ hc₁ (hR_pos r hr) hq_nonneg hq_int hq_one hq_bound
  have hsum_int_gen : ∀ S : Multiset ℝ, (∀ r ∈ S, 0 < r) →
      IntegrableOn (fun y ↦ (S.map fun r ↦ Real.log (min 1 |1 - y / r|) * q y).sum)
        (Ioi 0) volume := by
    intro S
    refine Multiset.induction_on S (fun _ ↦ integrable_zero _ _ _) fun r s ih hS ↦ ?_
    have heq :
        (fun y : ℝ ↦ ((r ::ₘ s).map fun t ↦ Real.log (min 1 |1 - y / t|) * q y).sum) =
          fun y : ℝ ↦ Real.log (min 1 |1 - y / r|) * q y +
            (s.map fun t ↦ Real.log (min 1 |1 - y / t|) * q y).sum := by
      ext y; simp [Multiset.map_cons, Multiset.sum_cons]
    rw [heq]
    exact (integral_log_min_one_sub_div_ge hJ hc₁ (hS r (Multiset.mem_cons_self r s))
      hq_nonneg hq_int hq_one hq_bound).1.add
      (ih fun r' hr' ↦ hS r' (Multiset.mem_cons_of_mem hr'))
  have hfq_int : IntegrableOn (fun y ↦ f y * q y) (Ioi 0) volume := by
    have heq : (fun y ↦ f y * q y) =
        fun y ↦ 2 * (R.map fun r ↦ Real.log (min 1 |1 - y / r|) * q y).sum := by
      ext y; simp [f, Multiset.sum_map_mul_right, mul_assoc]
    rw [heq]
    exact (hsum_int_gen R hR_pos).const_mul 2
  obtain ⟨hf_int, hf_eq⟩ := hν_int hf_meas.aestronglyMeasurable hfq_int
  have hexp_int : Integrable (fun y ↦ Real.exp (f y)) ν := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp hf_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact hf_nonpos y
  have hf_ge : 2 * ((K : ℝ) - 1) * L ≤ ∫ y, f y ∂ν := by
    rw [hf_eq]
    have hsum_int_eq : ∀ S : Multiset ℝ, (∀ r ∈ S, 0 < r) →
        (∫ y in Ioi (0 : ℝ), (S.map fun r ↦ Real.log (min 1 |1 - y / r|) * q y).sum) =
          (S.map fun r ↦ ∫ y in Ioi (0 : ℝ), Real.log (min 1 |1 - y / r|) * q y).sum := by
      intro S
      refine Multiset.induction_on S (fun _ ↦ by simp) fun r s ih hS ↦ ?_
      have heq :
          (fun y : ℝ ↦ ((r ::ₘ s).map fun t ↦ Real.log (min 1 |1 - y / t|) * q y).sum) =
            fun y : ℝ ↦ Real.log (min 1 |1 - y / r|) * q y +
              (s.map fun t ↦ Real.log (min 1 |1 - y / t|) * q y).sum := by
        ext y; simp [Multiset.map_cons, Multiset.sum_cons]
      rw [heq, integral_add
        (integral_log_min_one_sub_div_ge hJ hc₁ (hS r (Multiset.mem_cons_self r s))
          hq_nonneg hq_int hq_one hq_bound).1
        (hsum_int_gen s fun r' hr' ↦ hS r' (Multiset.mem_cons_of_mem hr')),
        ih fun r' hr' ↦ hS r' (Multiset.mem_cons_of_mem hr')]
      simp [Multiset.map_cons, Multiset.sum_cons]
    have hsum_eq : (∫ y in Ioi (0 : ℝ), f y * q y) =
        2 * (R.map fun r ↦ ∫ y in Ioi (0 : ℝ), Real.log (min 1 |1 - y / r|) * q y).sum := by
      have heq : (fun y ↦ f y * q y) =
          fun y ↦ 2 * (R.map fun r ↦ Real.log (min 1 |1 - y / r|) * q y).sum := by
        ext y; simp [f, Multiset.sum_map_mul_right, mul_assoc]
      rw [heq, integral_const_mul, hsum_int_eq R hR_pos]
    rw [hsum_eq]
    have hsum_ge : (R.card : ℝ) * L ≤
        (R.map fun r ↦ ∫ y in Ioi (0 : ℝ), Real.log (min 1 |1 - y / r|) * q y).sum := by
      have hcard : (R.card : ℝ) * L = (R.map fun _ ↦ L).sum := by simp
      rw [hcard]
      exact Multiset.sum_map_le_sum_map _ _ fun r hr ↦ (hf_term r hr).2
    have hR_le_K1 : (R.card : ℝ) ≤ (K : ℝ) - 1 := by
      have h1 : R.card ≤ K - 1 := hR_card
      have h2 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
      rw [← h2]
      exact_mod_cast h1
    nlinarith
  have hjensen : Real.exp (2 * ((K : ℝ) - 1) * L) ≤ ∫ y, Real.exp (f y) ∂ν :=
    (Real.exp_le_exp.mpr hf_ge).trans
      (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hexp_int)
  have hlint_eq : ENNReal.ofReal (∫ y, Real.exp (f y) ∂ν) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (f y) * q y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hexp_int
      (Filter.Eventually.of_forall fun y ↦ Real.exp_nonneg _)]
    have hexp_enn_aem : AEMeasurable (fun y ↦ ENNReal.ofReal (Real.exp (f y)))
        (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.measurable.comp hf_meas).ennreal_ofReal).aemeasurable
    dsimp only [ν]
    rw [← hq_coe, MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀ hq_enn_aem hexp_enn_aem]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    rw [congrFun hq_coe y, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  refine (ENNReal.ofReal_le_ofReal hjensen).trans ?_
  rw [hlint_eq]
  have hae_ne : ∀ᵐ y ∂volume, ∀ r ∈ R, y ≠ r := by
    have hfin : (↑R.toFinset : Set ℝ).Countable := R.toFinset.countable_toSet
    have hnull : volume (↑R.toFinset : Set ℝ) = 0 := hfin.measure_zero volume
    have hset : ({a : ℝ | a ∈ R} : Set ℝ) = ↑R.toFinset := by
      ext a; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset]
    have hae : ∀ᵐ y ∂volume, y ∉ (↑R.toFinset : Set ℝ) :=
      ae_iff.mpr (by simpa only [Finset.mem_coe, Multiset.mem_toFinset, not_not, hset] using hnull)
    filter_upwards [hae] with y hy r hr heq
    exact hy (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (heq ▸ hr)))
  refine setLIntegral_mono_ae' measurableSet_Ioi ?_
  filter_upwards [hae_ne] with y hne hy
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hq_nonneg y))
  have hexp_prod_gen : ∀ S : Multiset ℝ, (∀ r ∈ S, 0 < r) → (∀ r ∈ S, y ≠ r) →
      Real.exp (2 * (S.map fun r ↦ Real.log (min 1 |1 - y / r|)).sum) ≤
        (S.map fun r ↦ |1 - y / r| ^ 2).prod := by
    intro S
    refine Multiset.induction_on S (fun _ _ ↦ by simp) fun r s ih hS hSne ↦ ?_
    have hr_pos : 0 < r := hS r (Multiset.mem_cons_self r s)
    have hyr : y ≠ r := hSne r (Multiset.mem_cons_self r s)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, mul_add, Real.exp_add]
    have hterm_le : Real.exp (2 * Real.log (min 1 |1 - y / r|)) ≤ |1 - y / r| ^ 2 := by
      have hpos_abs : 0 < |1 - y / r| := abs_pos.mpr fun h0 ↦ by
        have : y / r = 1 := by linarith
        exact hyr ((div_eq_one_iff_eq hr_pos.ne').mp this)
      have hpos_min : 0 < min 1 |1 - y / r| := lt_min zero_lt_one hpos_abs
      have h2 : (2 : ℝ) * Real.log (min 1 |1 - y / r|) =
          ((2 : ℕ) : ℝ) * Real.log (min 1 |1 - y / r|) := by norm_num
      rw [h2, Real.exp_nat_mul, Real.exp_log hpos_min]
      exact pow_le_pow_left₀ (le_of_lt hpos_min) (min_le_right _ _) 2
    exact mul_le_mul hterm_le
      (ih (fun r' hr' ↦ hS r' (Multiset.mem_cons_of_mem hr'))
        (fun r' hr' ↦ hSne r' (Multiset.mem_cons_of_mem hr')))
      (Real.exp_nonneg _) (sq_nonneg _)
  exact (hexp_prod_gen R hR_pos hne).trans (hR_prod (le_of_lt hy))

end SmallBallLogBound

end Papers.arxiv_2504_05819
