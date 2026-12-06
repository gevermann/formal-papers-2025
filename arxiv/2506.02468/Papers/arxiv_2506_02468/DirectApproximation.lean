module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02468.KantorovichOperator

import Papers.arxiv_2506_02468.CardinalBSpline
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Centered Remainder Estimates and Convergence Rates

Centered remainder operator (`centeredError`), identifications with `kantorovichHermiteOp - f`
and `kantorovichHermiteOp` (`centeredError_eq_kantorovichHermiteOp_sub`,
`centeredError_eq_kantorovichHermiteOp`, `kantorovichHermiteOp_sub_self_eq_of_isMixedCb`),
pointwise and uniform sup-norm bounds (`abs_centeredError_le_of_bdd`, `abs_centeredError_le`),
general `o(w⁻ᴹ)` convergence criterion (`tendsto_wn_mul_tsum_of_kernel_bounds`), and direct
modulus-of-continuity estimates (`tendsto_supNorm_centeredError`,
`ennreal_supNorm_centeredError_le`, `supNorm_centeredError_le_modulusOfContinuity`).

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 223–444, and
Section 3 centered remainder estimates).

## Formalization Notes

None for the centered remainder lemmas in this module (see `DirectTheorems.lean` for Theorem 1
at `n = 0`).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_02468

private abbrev multiBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range (m + 1))

private abbrev poly4 (t : ℝ) (r : ℕ) : ℝ := t ^ (r + 1) + 2 * t ^ r + t ^ 1 + 2 * t ^ 0

private abbrev momPoly4 (χ : ℝ → ℝ) (r : ℕ) : ℝ :=
  absMoment χ (r + 1) + 2 * absMoment χ r + absMoment χ 1 + 2 * absMoment χ 0

private abbrev eMomPoly4 (χ : ℝ → ℝ) (r : ℕ) : ℝ≥0∞ :=
  eAbsMoment χ (r + 1) + 2 * eAbsMoment χ r + eAbsMoment χ 1 + 2 * eAbsMoment χ 0

section CenteredErrorAndCb

/-- Centered approximation remainder series for `kantorovichHermiteOp` with kernels `g, h`. -/
@[nolint defsWithUnderscore]
def centeredError (d n : ℕ) (w : ℝ) (g : ℝ → ℝ) (h : Fin d → ℝ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' km : ℤ × (Fin d → ℤ),
    g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
      (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        (taylorPoly d n f (u, v) p - f p))

/-- Definitional unfolding of `centeredError`. -/
theorem centeredError_def (d n : ℕ) (w : ℝ) (g : ℝ → ℝ) (h : Fin d → ℝ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    centeredError d n w g h f p =
      ∑' km : ℤ × (Fin d → ℤ),
        g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p)) := by
  rw [centeredError]

private lemma integral_one_sub_pow_local (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / ((m : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ m) 1, sub_self, sub_zero,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_div]

private lemma abs_integral_top_sum_le {d m : ℕ} (u x : ℝ × EuclideanSpace ℝ (Fin d))
    {H : ℕ → (Fin d → ℕ) → ℝ → ℝ} {M : ℕ → (Fin d → ℕ) → ℝ}
    (hcont : ∀ l j, l + multiAbs j = m + 1 → Continuous (H l j))
    (hM : ∀ l j, l + multiAbs j = m + 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1, |H l j t| ≤ M l j) :
    |∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1),
        if l + multiAbs j = m + 1 then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          ((m + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * H l j t) *
          (x.1 - u.1) ^ l * multiPow (fun i ↦ x.2 i - u.2 i) j else 0| ≤
      ∑ l ∈ Finset.range (m + 2), ∑ j ∈ multiBox d (m + 1),
        if l + multiAbs j = m + 1 then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          M l j * |x.1 - u.1| ^ l * multiPow (fun i ↦ |x.2 i - u.2 i|) j else 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  split_ifs with hlj
  · have h1 : Continuous fun t : ℝ ↦ |(1 - t) ^ m * H l j t| :=
      (((continuous_const.sub continuous_id).pow m).mul (hcont l j hlj)).abs
    have h2 : Continuous fun t : ℝ ↦ (1 - t) ^ m * M l j :=
      ((continuous_const.sub continuous_id).pow m).mul continuous_const
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hb : |(m + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * H l j t| ≤ M l j := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
        zero_le_one).trans ((intervalIntegral.integral_mono_on zero_le_one
          (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1) fun t ht ↦ by
            have h1t : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.2 ht.2) m
            rw [abs_mul, abs_of_nonneg h1t]
            exact mul_le_mul_of_nonneg_left (hM l j hlj t ht) h1t).trans_eq
          (by rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_local])))
        (by positivity)).trans_eq (by field_simp)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))), abs_pow, abs_multiPow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (by positivity)) (by positivity)) (multiPow_nonneg (fun _ ↦ abs_nonneg _) j)
  · simp

private lemma abs_taylorPoly_sub_self_le_of_seg {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (M : ℕ → (Fin d → ℕ) → ℝ) (u x : ℝ × EuclideanSpace ℝ (Fin d))
    (hM0 : n = 0 → |f u - f x| ≤ M 0 0)
    (hMs : ∀ l j, 1 ≤ n → l + multiAbs j = n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |mixedPartial l j f u - mixedPartial l j f (u + t • (x - u))| ≤ M l j) :
    |taylorPoly d n f u x - f x| ≤
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
        if l + multiAbs j = n then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * M l j *
          |x.1 - u.1| ^ l * multiPow (fun i ↦ |x.2 i - u.2 i|) j else 0 := by
  cases n with
  | zero =>
    rw [taylorPoly_zero, Finset.range_one, Finset.sum_singleton, Finset.sum_eq_single 0]
    · simpa using hM0 rfl
    · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (funext fun i ↦
        Nat.eq_zero_of_le_zero ((le_multiAbs j i).trans_eq (by omega))) hj
    · exact fun h0 ↦ absurd (Fintype.mem_piFinset.2 fun _ ↦
        Finset.mem_range.2 Nat.zero_lt_one) h0
  | succ m =>
    rw [taylor_integral_top_eq (Nat.succ_pos m) hf u x]
    simpa only [Nat.succ_sub_one, Nat.cast_succ] using abs_integral_top_sum_le (m := m) u x
      (H := fun l j t ↦ mixedPartial l j f u - mixedPartial l j f (u + t • (x - u))) (M := M)
      (fun l j _ ↦ continuous_const.sub ((contDiff_zero.1 (mixedPartial_contDiff (m := 0) l j hf
        (by norm_cast; omega))).comp (continuous_const.add (continuous_id.smul continuous_const))))
      (fun l j hlj t ht ↦ hMs l j (Nat.succ_pos m) hlj t ht)

private lemma abs_taylorPoly_sub_self_le_of_bdd {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (hbdd : ∀ l : ℕ, ∀ j : Fin d → ℕ, l + multiAbs j = n →
      BddAbove (Set.range fun p ↦ |mixedPartial l j f p|))
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    |taylorPoly d n f u x - f x| ≤
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
        if l + multiAbs j = n then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          (2 * supNorm (mixedPartial l j f)) * |x.1 - u.1| ^ l *
          multiPow (fun i ↦ |x.2 i - u.2 i|) j else 0 :=
  abs_taylorPoly_sub_self_le_of_seg hf (fun l j ↦ 2 * supNorm (mixedPartial l j f)) u x
    (fun hn ↦ by
      subst hn; have h0 := hbdd 0 0 (by simp); simp only [mixedPartial_zero] at h0 ⊢
      exact (abs_sub _ _).trans
        ((add_le_add (abs_le_supNorm h0 u) (abs_le_supNorm h0 x)).trans_eq (by ring)))
    (fun l j _ hlj t _ ↦ (abs_sub _ _).trans ((add_le_add (abs_le_supNorm (hbdd l j hlj) u)
      (abs_le_supNorm (hbdd l j hlj) (u + t • (x - u)))).trans_eq (by ring)))

/-- Pointwise remainder bound for `taylorPoly d n f u x - f x` when `f ∈ IsMixedCb d n`. -/
theorem abs_taylorPoly_sub_self_le_of_isMixedCb {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f)
    (u x : ℝ × EuclideanSpace ℝ (Fin d)) :
    |taylorPoly d n f u x - f x| ≤
      ∑ l ∈ Finset.range (n + 1),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
          if l + multiAbs j = n then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
            (2 * supNorm (mixedPartial l j f)) * |x.1 - u.1| ^ l *
            multiPow (fun i ↦ |x.2 i - u.2 i|) j else 0 :=
  abs_taylorPoly_sub_self_le_of_bdd hf.1 (fun l j hlj ↦ (hf.2 l j hlj.le).2) u x

private lemma tsum_prod_eq_mul_of_abs {d : ℕ} {g : ℤ → ℝ} {h : Fin d → ℤ → ℝ}
    (hg : Summable fun k ↦ |g k|) (hh : ∀ i : Fin d, Summable fun m ↦ |h i m|) :
    (∑' km : ℤ × (Fin d → ℤ), g km.1 * ∏ i : Fin d, h i (km.2 i)) =
      (∑' k : ℤ, g k) * ∏ i : Fin d, ∑' m : ℤ, h i m := by
  have hg' : Summable fun k ↦ ‖g k‖ := by simpa only [Real.norm_eq_abs] using hg
  have hh' : Summable fun m : Fin d → ℤ ↦ ‖∏ i : Fin d, h i (m i)‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod hh
  rw [← tsum_mul_tsum_of_summable_norm hg' hh', tsum_pi_fintype_prod hh]

private lemma two_zpow_div_pow_mul_prod {d : ℕ} (w : ℝ) (l : ℕ) (j : Fin d → ℕ) :
    ((2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l) *
        ∏ i : Fin d, ((2 : ℝ) ^ ((j i : ℤ) - 1) / w ^ (j i)) =
      (2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j) := by
  have hzsum (s : Finset (Fin d)) :
      (∏ i ∈ s, (2 : ℝ) ^ ((j i : ℤ) - 1)) = (2 : ℝ) ^ ∑ i ∈ s, ((j i : ℤ) - 1) := by
    induction s using Finset.induction with
    | empty => simp
    | insert _ _ hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (by norm_num)]
  rw [Finset.prod_div_distrib, hzsum, Finset.prod_pow_eq_pow_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← multiAbs_def, div_mul_div_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← pow_add]
  congr 2; rw [multiAbs_def, Nat.cast_sum]; ring

private lemma abs_kernel_box_le {d N : ℕ} {w : ℝ} (hw : 0 < w)
    (g : ℝ → ℝ) (h : Fin d → ℝ → ℝ) {R : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (U : ℕ → ℝ → ℝ) (V : ℕ → Fin d → ℝ → ℝ) (BU : ℕ → ℝ) (BV : ℕ → Fin d → ℝ)
    (c : ℕ → (Fin d → ℕ) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ))
    (hR : ContinuousOn R (boxInterval w km.1 ×ˢ boxCube w km.2))
    (hU_cont : ∀ l, Continuous (U l)) (hV_cont : ∀ r i, Continuous (V r i))
    (hU0 : ∀ l x, 0 ≤ U l x) (hV0 : ∀ r i x, 0 ≤ V r i x)
    (hBU : ∀ l ≤ N, w * ∫ u in boxInterval w km.1, U l u ≤ BU l)
    (hBV : ∀ r i, r ≤ N → w * ∫ r' in boxInterval w (km.2 i), V r i r' ≤ BV r i)
    (hc0 : ∀ l j, l + multiAbs j = N → 0 ≤ c l j)
    (hpt : ∀ u ∈ boxInterval w km.1, ∀ v ∈ boxCube w km.2,
      |R (u, v)| ≤ ∑ l ∈ Finset.range (N + 1), ∑ j ∈ multiBox d N,
        if l + multiAbs j = N then c l j * (U l u * ∏ i : Fin d, V (j i) i (v i)) else 0) :
    |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, R (u, v))| ≤
      ∑ l ∈ Finset.range (N + 1), ∑ j ∈ multiBox d N,
        if l + multiAbs j = N then c l j * (|g (w * p.1 - km.1)| * BU l) *
          ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * BV (j i) i) else 0 := by
  let term l j (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
    if l + multiAbs j = N then c l j * (U l q.1 * ∏ i : Fin d, V (j i) i (q.2 i)) else 0
  have hcont l j : Continuous (term l j) := by
    dsimp [term]; split_ifs
    · exact continuous_const.mul (((hU_cont l).comp continuous_fst).mul
        (continuous_finsetProd _ fun i _ ↦
          (hV_cont (j i) i).comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)))
    · exact continuous_const
  have hint := integral_boxCube_mono_abs w km.1 km.2 hR (continuous_finsetSum _ fun l _ ↦
    continuous_finsetSum _ fun j _ ↦ hcont l j).continuousOn hpt
  have hK0 : 0 ≤ |g (w * p.1 - km.1)| * ∏ i : Fin d, |h i (w * p.2 i - km.2 i)| := by positivity
  have habs : |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, R (u, v))| ≤
      (|g (w * p.1 - km.1)| * ∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          ∑ l ∈ Finset.range (N + 1), ∑ j ∈ multiBox d N, term l j (u, v)) := by
    rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ (d + 1))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity)) hK0
  refine habs.trans ?_
  rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun l _ ↦
    (continuous_finsetSum _ fun j _ ↦ hcont l j).continuousOn]
  simp_rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun j _ ↦ (hcont _ j).continuousOn,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  dsimp [term]; split_ifs with hlj
  · have hfac : (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          c l j * (U l u * ∏ i : Fin d, V (j i) i (v i))) =
        c l j * (∫ u in boxInterval w km.1, U l u) *
          ∏ i : Fin d, ∫ r' in boxInterval w (km.2 i), V (j i) i r' := by
      simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
        setIntegral_boxCube_prod]; ring
    have h1 : 0 ≤ w * ∫ u in boxInterval w km.1, U l u := mul_nonneg hw.le
      (MeasureTheory.setIntegral_nonneg (measurableSet_boxInterval w km.1) fun u _ ↦ hU0 l u)
    have h2 (i : Fin d) : 0 ≤ w * ∫ r' in boxInterval w (km.2 i), V (j i) i r' :=
      mul_nonneg hw.le (MeasureTheory.setIntegral_nonneg
        (measurableSet_boxInterval w (km.2 i)) fun r' _ ↦ hV0 (j i) i r')
    have hbox : w ^ (d + 1) * ((∫ u in boxInterval w km.1, U l u) *
          ∏ i : Fin d, ∫ r' in boxInterval w (km.2 i), V (j i) i r') ≤
        BU l * ∏ i : Fin d, BV (j i) i := by
      rw [show w ^ (d + 1) * ((∫ u in boxInterval w km.1, U l u) *
            ∏ i : Fin d, ∫ r' in boxInterval w (km.2 i), V (j i) i r') =
          (w * ∫ u in boxInterval w km.1, U l u) *
            ∏ i : Fin d, (w * ∫ r' in boxInterval w (km.2 i), V (j i) i r') by
        rw [Finset.prod_mul_distrib, show (∏ _i : Fin d, w) = w ^ d by simp, pow_succ']; ring]
      exact mul_le_mul (hBU l (by omega)) (Finset.prod_le_prod₀ (fun i _ ↦ h2 i)
        fun i _ ↦ hBV (j i) i ((le_multiAbs j i).trans (by omega)))
        (Finset.prod_nonneg fun i _ ↦ h2 i) (h1.trans (hBU l (by omega)))
    rw [hfac, Finset.prod_mul_distrib]
    exact ((mul_le_mul_of_nonneg_left hbox (mul_nonneg hK0 (hc0 l j hlj))).trans_eq'
      (by ring)).trans_eq (by ring)
  · simp

private lemma abs_kernel_box_pow_le {d N : ℕ} {w : ℝ} (hw : 0 < w)
    (g : ℝ → ℝ) (h : Fin d → ℝ → ℝ) {R : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (C : ℕ → (Fin d → ℕ) → ℝ) (hC0 : ∀ l j, l + multiAbs j = N → 0 ≤ C l j)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ))
    (hR : ContinuousOn R (boxInterval w km.1 ×ˢ boxCube w km.2))
    (hpt : ∀ u ∈ boxInterval w km.1, ∀ v ∈ boxCube w km.2,
      |R (u, v)| ≤ ∑ l ∈ Finset.range (N + 1), ∑ j ∈ multiBox d N,
        if l + multiAbs j = N then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * C l j *
          |p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j else 0) :
    |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, R (u, v))| ≤
      ∑ l ∈ Finset.range (N + 1), ∑ j ∈ multiBox d N,
        if l + multiAbs j = N then
          (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
            ((2 : ℝ) ^ ((N : ℤ) - (d + 1)) / w ^ N) * C l j *
            (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
              (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
        else 0 := by
  have hle := abs_kernel_box_le hw g h
    (U := fun l u ↦ |p.1 - u| ^ l) (V := fun r i r' ↦ |p.2 i - r'| ^ r)
    (BU := fun l ↦ (2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * (|w * p.1 - km.1| ^ l + 1))
    (BV := fun r i ↦ (2 : ℝ) ^ ((r : ℤ) - 1) / w ^ r * (|w * p.2 i - km.2 i| ^ r + 1))
    (c := fun l j ↦ (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * C l j) p km hR
    (fun l ↦ (continuous_const.sub continuous_id).abs.pow l)
    (fun _ _ ↦ (continuous_const.sub continuous_id).abs.pow _)
    (fun _ _ ↦ by positivity) (fun _ _ _ ↦ by positivity)
    (fun l _ ↦ w_mul_integral_abs_sub_pow_le hw l p.1 km.1)
    (fun r i _ ↦ w_mul_integral_abs_sub_pow_le hw r (p.2 i) (km.2 i))
    (fun l j hlj ↦ mul_nonneg (by positivity) (hC0 l j hlj))
    (fun u hu v hv ↦ (hpt u hu v hv).trans_eq (Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [rw [multiPow_def]; skip] <;> ring))
  refine hle.trans_eq (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hlj
  · have hpow := two_zpow_div_pow_mul_prod w l j
    rw [hlj, show (l : ℤ) + (multiAbs j : ℤ) - (d + 1 : ℤ) = (N : ℤ) - (d + 1) by omega] at hpow
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hpow]; ring
  · rfl

private lemma tsum_nonneg_box_sum_le {d M : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hge : ∀ r ≤ M, eAbsMoment g r < ∞) (hhe : ∀ i, ∀ r ≤ M, eAbsMoment (h i) r < ∞)
    {F : ℤ × (Fin d → ℤ) → ℝ} (hFs : Summable F)
    (C : ℕ → (Fin d → ℕ) → ℝ) (hC0 : ∀ l j, l + multiAbs j = M → 0 ≤ C l j)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (hpt : ∀ km, F km ≤ ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M,
      if l + multiAbs j = M then
        (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * C l j *
          (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
            (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
      else 0) :
    (∑' km : ℤ × (Fin d → ℤ), F km) ≤
      ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) *
        ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M,
          if l + multiAbs j = M then
            (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * C l j *
              (absMoment g l + absMoment g 0) *
              ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0)
          else 0 := by
  let B l j (km : ℤ × (Fin d → ℤ)) : ℝ :=
    if l + multiAbs j = M then
      (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
        ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * C l j *
        (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
          (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
    else 0
  have hBs l j : Summable (B l j) := by
    dsimp only [B]; split_ifs with hlj
    · exact (summable_prod_kernel_abs hlj.le hge hhe w p.1 p.2).mul_left _
    · exact summable_zero
  refine (hFs.tsum_le_tsum hpt (summable_sum fun l _ ↦ summable_sum fun j _ ↦ hBs l j)).trans ?_
  rw [Summable.tsum_finsetSum fun l _ ↦ summable_sum fun j _ ↦ hBs l j]
  simp_rw [Summable.tsum_finsetSum fun j _ ↦ hBs _ j, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [B]; split_ifs with hlj
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (tsum_prod_kernel_abs_le hlj.le hge hhe w p.1 p.2)
      (mul_nonneg (by positivity) (hC0 l j hlj))).trans_eq (by ring)
  · simp

private lemma summable_abs_centeredTerm_of_bdd {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (hbdd : ∀ l : ℕ, ∀ j : Fin d → ℕ, l + multiAbs j = n →
      BddAbove (Set.range fun p ↦ |mixedPartial l j f p|))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦
      |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p))| := by
  have hge : ∀ r ≤ n, eAbsMoment g r < ∞ := fun r hr ↦ (hg.mono hr).eAbsMoment_lt_top
  have hhe : ∀ i, ∀ r ≤ n, eAbsMoment (h i) r < ∞ := fun i r hr ↦ ((hh i).mono hr).eAbsMoment_lt_top
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun km ↦ abs_kernel_box_pow_le hw g h (fun l j ↦ 2 * supNorm (mixedPartial l j f))
      (fun _ _ _ ↦ mul_nonneg zero_le_two (supNorm_nonneg _)) p km
      ((continuous_taylorPoly_center hf p).sub continuous_const).continuousOn
      fun u _ v _ ↦ abs_taylorPoly_sub_self_le_of_bdd hf hbdd (u, v) p)
    (summable_sum fun l _ ↦ summable_sum fun j _ ↦ ?_)
  split_ifs with hlj
  · exact (summable_prod_kernel_abs hlj.le hge hhe w p.1 p.2).mul_left _
  · exact summable_zero

private lemma abs_centeredError_le_tsum_abs {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (hbdd : ∀ l : ℕ, ∀ j : Fin d → ℕ, l + multiAbs j = n →
      BddAbove (Set.range fun p ↦ |mixedPartial l j f p|))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    |centeredError d n w g h f p| ≤
      ∑' km : ℤ × (Fin d → ℤ),
        |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p))| := by
  have hnorm : Summable fun km : ℤ × (Fin d → ℤ) ↦
      ‖g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p))‖ := by
    simp_rw [Real.norm_eq_abs]; exact summable_abs_centeredTerm_of_bdd hw hg hh hf hbdd p
  simpa only [centeredError_def, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm

/-- Uniform pointwise bound on `|centeredError d n w g h f p|` for bounded top-order partials. -/
theorem abs_centeredError_le_of_bdd {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (hbdd : ∀ l : ℕ, ∀ j : Fin d → ℕ, l + multiAbs j = n →
      BddAbove (Set.range fun p ↦ |mixedPartial l j f p|))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    |centeredError d n w g h f p| ≤
      ((2 : ℝ) ^ ((n : ℤ) - d) / w ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
            if l + multiAbs j = n then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                supNorm (mixedPartial l j f) * (absMoment g l + absMoment g 0) *
                ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0)
            else 0 := by
  have hge : ∀ r ≤ n, eAbsMoment g r < ∞ := fun r hr ↦ (hg.mono hr).eAbsMoment_lt_top
  have hhe : ∀ i, ∀ r ≤ n, eAbsMoment (h i) r < ∞ := fun i r hr ↦ ((hh i).mono hr).eAbsMoment_lt_top
  have htsum := tsum_nonneg_box_sum_le hw hge hhe
    (summable_abs_centeredTerm_of_bdd hw hg hh hf hbdd p)
    (fun l j ↦ 2 * supNorm (mixedPartial l j f))
    (fun _ _ _ ↦ mul_nonneg zero_le_two (supNorm_nonneg _)) p
    fun km ↦ abs_kernel_box_pow_le hw g h (fun l j ↦ 2 * supNorm (mixedPartial l j f))
      (fun _ _ _ ↦ mul_nonneg zero_le_two (supNorm_nonneg _)) p km
      ((continuous_taylorPoly_center hf p).sub continuous_const).continuousOn
      fun u _ v _ ↦ abs_taylorPoly_sub_self_le_of_bdd hf hbdd (u, v) p
  refine ((abs_centeredError_le_tsum_abs hw hg hh hf hbdd p).trans htsum).trans_eq ?_
  have hpow : (2 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - (d + 1)) = (2 : ℝ) ^ ((n : ℤ) - d) := by
    rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> [rw [show ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) *
      ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * (2 * supNorm (mixedPartial l j f)) *
        (absMoment g l + absMoment g 0) *
        ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0)) =
      ((2 * (2 : ℝ) ^ ((n : ℤ) - (d + 1))) / w ^ n) *
        ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * supNorm (mixedPartial l j f) *
          (absMoment g l + absMoment g 0) *
          ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0)) by ring, hpow]; simp]

private lemma kantorovichHermiteOp_eq_centeredError_add {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (habs : Summable fun km : ℤ × (Fin d → ℤ) ↦
      |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p))|) :
    kantorovichHermiteOp d n w g h f p = centeredError d n w g h f p +
      f p * ∑' km : ℤ × (Fin d → ℤ),
        g (w * p.1 - km.1) * ∏ i : Fin d, h i (w * p.2 i - km.2 i) := by
  have h2 : Summable fun km : ℤ × (Fin d → ℤ) ↦
      f p * (g (w * p.1 - km.1) * ∏ i : Fin d, h i (w * p.2 i - km.2 i)) :=
    (summable_prod_kernel (hg.mono (Nat.zero_le n))
      (fun i ↦ (hh i).mono (Nat.zero_le n)) w p.1 p.2).mul_left (f p)
  have hterm (km : ℤ × (Fin d → ℤ)) : kantorovichTerm d n w g h f p km =
      g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p)) +
      f p * (g (w * p.1 - km.1) * ∏ i : Fin d, h i (w * p.2 i - km.2 i)) := by
    rw [kantorovichTerm_def,
      double_boxIntegral_sub w km.1 km.2 (continuous_taylorPoly_center hf p).continuousOn
        continuous_const.continuousOn,
      mul_sub, w_pow_mul_double_boxIntegral_const hw km.1 km.2 (f p)]
    ring
  rw [kantorovichHermiteOp_def]; simp_rw [hterm]
  rw [habs.of_abs.tsum_add h2, tsum_mul_left, centeredError_def]

/-- Identification `centeredError = kantorovichHermiteOp - f` for `IsKernelOfOrder` and
`IsMixedCu`. -/
theorem centeredError_eq_kantorovichHermiteOp_sub {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : IsKernelOfOrder φ n)
    (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    centeredError d n w φ ψ f p = kantorovichHermiteOp d n w φ ψ f p - f p :=
  (kantorovichHermiteOp_sub_self_eq hw hφ hψ hf p).symm

/-- Identification `centeredError = kantorovichHermiteOp` when a kernel factor has zero lattice
sum at `p`. -/
theorem centeredError_eq_kantorovichHermiteOp {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d))
    (hzero : (∑' k : ℤ, g (w * p.1 - k)) = 0 ∨
      ∃ i : Fin d, (∑' m : ℤ, h i (w * p.2 i - m)) = 0) :
    centeredError d n w g h f p = kantorovichHermiteOp d n w g h f p := by
  have hg0 : Summable fun k : ℤ ↦ |g (w * p.1 - k)| := by
    simpa only [pow_zero, one_mul] using (hg.mono (Nat.zero_le n)).1 (w * p.1)
  have hh0 (i : Fin d) : Summable fun m : ℤ ↦ |h i (w * p.2 i - m)| := by
    simpa only [pow_zero, one_mul] using ((hh i).mono (Nat.zero_le n)).1 (w * p.2 i)
  have hprod : (∑' km : ℤ × (Fin d → ℤ),
      g (w * p.1 - km.1) * ∏ i : Fin d, h i (w * p.2 i - km.2 i)) = 0 := by
    rw [tsum_prod_eq_mul_of_abs hg0 hh0]
    rcases hzero with h0 | ⟨i, hi⟩
    · rw [h0, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  rw [kantorovichHermiteOp_eq_centeredError_add hw hg hh hf.1 p
    (summable_abs_kantorovichTerm_sub_self_of_isMixedCu hw hg hh hf p), hprod, mul_zero, add_zero]

/-- Centered approximation error identity for `kantorovichHermiteOp d n w φ ψ f p - f p` on
`IsMixedCb d n`. -/
theorem kantorovichHermiteOp_sub_self_eq_of_isMixedCb {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : IsKernelOfOrder φ n)
    (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ f p - f p =
      ∑' km : ℤ × (Fin d → ℤ),
        φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p)) := by
  rw [kantorovichHermiteOp_eq_centeredError_add hw hφ.2.2 (fun i ↦ (hψ i).2.2) hf.1 p
      (summable_abs_centeredTerm_of_bdd hw hφ.2.2 (fun i ↦ (hψ i).2.2) hf.1
        (fun l j hlj ↦ (hf.2 l j hlj.le).2) p),
    tsum_prod_kernel_eq_one (hφ.mono (Nat.zero_le n)) (fun i ↦ (hψ i).mono (Nat.zero_le n))
      w p.1 p.2,
    mul_one, add_sub_cancel_right, centeredError_def]

/-- Identification `centeredError = kantorovichHermiteOp - f` for `IsKernelOfOrder` and
`IsMixedCb`. -/
theorem centeredError_eq_kantorovichHermiteOp_sub_of_isMixedCb {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : IsKernelOfOrder φ n)
    (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    centeredError d n w φ ψ f p = kantorovichHermiteOp d n w φ ψ f p - f p :=
  (kantorovichHermiteOp_sub_self_eq_of_isMixedCb hw hφ hψ hf p).symm

/-- Uniform pointwise bound on `|centeredError d n w g h f p|` for `f ∈ IsMixedCu d n`. -/
theorem abs_centeredError_le {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    |centeredError d n w g h f p| ≤
      ((2 : ℝ) ^ ((n : ℤ) - d) / w ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
            if l + multiAbs j = n then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                supNorm (mixedPartial l j f) * (absMoment g l + absMoment g 0) *
                ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0)
            else 0 :=
  abs_centeredError_le_of_bdd hw hg hh hf.1 (fun l j hlj ↦ (hf.2 l j hlj).2) p

/-- Global boundedness of `centeredError d n w g h f` for `f ∈ IsMixedCu d n`. -/
theorem bddAbove_centeredError_of_isMixedCu {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) :
    BddAbove (Set.range fun p ↦ |centeredError d n w g h f p|) :=
  ⟨_, Set.forall_mem_range.2 fun p ↦ abs_centeredError_le hw hg hh hf p⟩

end CenteredErrorAndCb

section CenteredConvergenceAndModulus

private lemma tsum_prod_mul_le_of_le {d : ℕ} {g : ℤ → ℝ} {h : Fin d → ℤ → ℝ}
    (hg0 : ∀ k, 0 ≤ g k) (hh0 : ∀ i m, 0 ≤ h i m) (hg : Summable g) (hh : ∀ i, Summable (h i))
    {A : ℝ} {B : Fin d → ℝ} (hA1 : 1 ≤ A) (hB1 : ∀ i, 1 ≤ B i)
    (hAg : (∑' k, g k) ≤ A) (hBh : ∀ i, (∑' m, h i m) ≤ B i) {η : ℝ} (hη : 0 ≤ η)
    (hor : (∑' k, g k) ≤ η ∨ ∃ i₀, (∑' m, h i₀ m) ≤ η) :
    (∑' km : ℤ × (Fin d → ℤ), g km.1 * ∏ i, h i (km.2 i)) ≤ η * (A * ∏ i, B i) := by
  have hg' : Summable fun k ↦ |g k| := by simpa only [abs_of_nonneg (hg0 _)] using hg
  have hh' (i : Fin d) : Summable fun m ↦ |h i m| := by
    simpa only [abs_of_nonneg (hh0 i _)] using hh i
  rw [tsum_prod_eq_mul_of_abs hg' hh']
  have hB0 (i : Fin d) : 0 ≤ B i := zero_le_one.trans (hB1 i)
  have hnn (i : Fin d) : 0 ≤ ∑' m, h i m := tsum_nonneg fun _ ↦ hh0 i _
  rcases hor with hg_le | ⟨i₀, hi₀⟩
  · have hprod : (∏ i : Fin d, ∑' m, h i m) ≤ ∏ i : Fin d, B i :=
      Finset.prod_le_prod₀ (fun i _ ↦ hnn i) fun i _ ↦ hBh i
    exact (mul_le_mul hg_le hprod (Finset.prod_nonneg fun i _ ↦ hnn i) hη).trans
      ((le_mul_of_one_le_right (mul_nonneg hη (Finset.prod_nonneg fun i _ ↦ hB0 i))
        hA1).trans_eq (by ring))
  · rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑' m, h i m) (Finset.mem_univ i₀)]
    have herase : (∏ i ∈ Finset.univ.erase i₀, ∑' m, h i m) ≤ ∏ i : Fin d, B i :=
      (Finset.prod_le_prod₀ (fun i _ ↦ hnn i) fun i _ ↦ hBh i).trans (by
        rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i₀)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ ↦ hB0 i) (hB1 i₀))
    exact (mul_le_mul hAg (mul_le_mul hi₀ herase (Finset.prod_nonneg fun i _ ↦ hnn i) hη)
      (mul_nonneg (hnn i₀) (Finset.prod_nonneg fun i _ ↦ hnn i))
      (zero_le_one.trans hA1)).trans_eq (by ring)

private lemma kernel_add_one_eq (g : ℝ → ℝ) (r : ℕ) (u : ℝ) :
    (fun k : ℤ ↦ |g (u - k)| * (|u - k| ^ r + 1)) =
      fun k : ℤ ↦ |u - k| ^ r * |g (u - k)| + |u - k| ^ 0 * |g (u - k)| :=
  funext fun _ ↦ by simp only [pow_zero, one_mul]; ring

private lemma summable_kernel_add_one {g : ℝ → ℝ} {r n : ℕ} (hr : r ≤ n)
    (hg : HasMomentSeries g n) (u : ℝ) : Summable fun k : ℤ ↦ |g (u - k)| * (|u - k| ^ r + 1) := by
  rw [kernel_add_one_eq]; exact ((hg.mono hr).1 u).add ((hg.mono (Nat.zero_le n)).1 u)

private lemma tsum_kernel_add_one_le {g : ℝ → ℝ} {r n : ℕ} (hr : r ≤ n)
    (hg : HasMomentSeries g n) (u : ℝ) :
    (∑' k : ℤ, |g (u - k)| * (|u - k| ^ r + 1)) ≤ absMoment g r + absMoment g 0 + 1 := by
  rw [kernel_add_one_eq, ((hg.mono hr).1 u).tsum_add ((hg.mono (Nat.zero_le n)).1 u)]
  linarith [(hg.mono hr).tsum_abs_le_absMoment u, (hg.mono (Nat.zero_le n)).tsum_abs_le_absMoment u]

private lemma exists_tail_kernel_add_one {g : ℝ → ℝ} {r n : ℕ} (hr : r ≤ n)
    (hg : HasMomentSeries g n) {η : ℝ} (hη : 0 < η) :
    ∃ W > 0, ∀ t ≥ W, ∀ u : ℝ,
      (∑' k : ℤ, if t ≤ |u - k| then |g (u - k)| * (|u - k| ^ r + 1) else 0) < η := by
  obtain ⟨W₁, hW₁p, hW₁⟩ := (hg.mono hr).tendsto_tail_uniform (η / 2) (half_pos hη)
  obtain ⟨W₀, _, hW₀⟩ := (hg.mono (Nat.zero_le n)).tendsto_tail_uniform (η / 2) (half_pos hη)
  refine ⟨max W₁ W₀, lt_max_of_lt_left hW₁p, fun t ht u ↦ ?_⟩
  have hsub (s : ℕ) (hs : s ≤ n) :
      Summable fun k : ℤ ↦ if t ≤ |u - k| then |u - k| ^ s * |g (u - k)| else 0 :=
    ((hg.mono hs).1 u).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have heq : (fun k : ℤ ↦ if t ≤ |u - k| then |g (u - k)| * (|u - k| ^ r + 1) else 0) =
      fun k : ℤ ↦ (if t ≤ |u - k| then |u - k| ^ r * |g (u - k)| else 0) +
        (if t ≤ |u - k| then |u - k| ^ 0 * |g (u - k)| else 0) := by
    ext k; by_cases hk : t ≤ |u - k| <;> simp [hk, pow_zero]; ring
  rw [heq, (hsub r hr).tsum_add (hsub 0 (Nat.zero_le n))]
  linarith [hW₁ t ((le_max_left _ _).trans ht) u, hW₀ t ((le_max_right _ _).trans ht) u]

private lemma tsum_prod_cut_le_of_add_one {d : ℕ} {gb : ℤ → ℝ} {hb : Fin d → ℤ → ℝ}
    (hgbs : Summable gb) (hhbs : ∀ i, Summable (hb i)) {A : ℝ} {B : Fin d → ℝ}
    (hA1 : 1 ≤ A) (hB1 : ∀ i, 1 ≤ B i) (hAg : (∑' k, gb k) ≤ A) (hBh : ∀ i, (∑' m, hb i m) ≤ B i)
    (g' : ℤ → ℝ) (h' : Fin d → ℤ → ℝ) (hg' : ∀ k, 0 ≤ g' k ∧ g' k ≤ gb k)
    (hh' : ∀ i m, 0 ≤ h' i m ∧ h' i m ≤ hb i m) {η : ℝ} (hη : 0 ≤ η)
    (hor : (∑' k, g' k) ≤ η ∨ ∃ i₀, (∑' m, h' i₀ m) ≤ η) :
    (∑' km : ℤ × (Fin d → ℤ), g' km.1 * ∏ i, h' i (km.2 i)) ≤ η * (A * ∏ i, B i) :=
  have hgs : Summable g' := hgbs.of_nonneg_of_le (fun k ↦ (hg' k).1) (fun k ↦ (hg' k).2)
  have hhs (i : Fin d) : Summable (h' i) :=
    (hhbs i).of_nonneg_of_le (fun m ↦ (hh' i m).1) (fun m ↦ (hh' i m).2)
  tsum_prod_mul_le_of_le (fun k ↦ (hg' k).1) (fun i m ↦ (hh' i m).1) hgs hhs hA1 hB1
    ((hgs.tsum_le_tsum (fun k ↦ (hg' k).2) hgbs).trans hAg)
    (fun i ↦ ((hhs i).tsum_le_tsum (fun m ↦ (hh' i m).2) (hhbs i)).trans (hBh i)) hη hor

private lemma tendsto_tail_prod_uniform {d n : ℕ} {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg : HasMomentSeries g n) (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {l : ℕ} {j : Fin d → ℕ} (hlj : l + multiAbs j ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W ≥ (1 : ℝ), ∀ w ≥ W, ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      (∑' km : ℤ × (Fin d → ℤ),
        if ¬ (|p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧
            ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2)
        then |g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
          (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)
        else 0) < ε := by
  have hge : ∀ r ≤ n, eAbsMoment g r < ∞ := fun r hr ↦ (hg.mono hr).eAbsMoment_lt_top
  have hhe : ∀ i, ∀ r ≤ n, eAbsMoment (h i) r < ∞ := fun i r hr ↦ ((hh i).mono hr).eAbsMoment_lt_top
  let A : ℝ := absMoment g l + absMoment g 0 + 1
  let B : Fin d → ℝ := fun i ↦ absMoment (h i) (j i) + absMoment (h i) 0 + 1
  have hA1 : 1 ≤ A := by linarith [absMoment_nonneg g l, absMoment_nonneg g 0]
  have hB1 (i : Fin d) : 1 ≤ B i := by
    linarith [absMoment_nonneg (h i) (j i), absMoment_nonneg (h i) 0]
  let M : ℝ := A * ∏ i : Fin d, B i
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA1
    (Finset.prod_induction _ (fun x ↦ 1 ≤ x) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le)
      le_rfl fun i _ ↦ hB1 i)
  let η : ℝ := ε / ((d + 2 : ℝ) * M)
  have hη : 0 < η := div_pos hε (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hM1))
  obtain ⟨Wg, hWg_pos, hWg⟩ := exists_tail_kernel_add_one (by omega : l ≤ n) hg hη
  choose Wh hWh_pos hWh using fun i : Fin d ↦
    exists_tail_kernel_add_one (((le_multiAbs j i).trans (Nat.le_add_left _ _)).trans hlj)
      (hh i) hη
  let W_all : ℝ := Wg + ∑ i : Fin d, Wh i
  have hSum0 : 0 ≤ ∑ i : Fin d, Wh i := Finset.sum_nonneg fun i _ ↦ (hWh_pos i).le
  refine ⟨max 1 ((2 / δ) * W_all), le_max_left _ _, fun w hw p ↦ ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hw)
  have hwd : W_all ≤ w * (δ / 2) := by
    have h2 : (2 / δ) * W_all ≤ w := (le_max_right _ _).trans hw
    exact (by field_simp : W_all = ((2 / δ) * W_all) * (δ / 2)).trans_le
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  let gb (k : ℤ) : ℝ := |g (w * p.1 - k)| * (|w * p.1 - k| ^ l + 1)
  let hb (i : Fin d) (m : ℤ) : ℝ := |h i (w * p.2 i - m)| * (|w * p.2 i - m| ^ (j i) + 1)
  let F (km : ℤ × (Fin d → ℤ)) : ℝ := gb km.1 * ∏ i : Fin d, hb i (km.2 i)
  have hgb0 k : 0 ≤ gb k := by dsimp [gb]; positivity
  have hhb0 i m : 0 ≤ hb i m := by dsimp [hb]; positivity
  have hF0 km : 0 ≤ F km := mul_nonneg (hgb0 _) (Finset.prod_nonneg fun i _ ↦ hhb0 i _)
  have hP (km : ℤ × (Fin d → ℤ)) :
      (if ¬ (|p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧
          ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2) then F km else 0) ≤
        (if w * (δ / 2) ≤ |w * p.1 - km.1| then F km else 0) +
          ∑ i₀ : Fin d, if w * (δ / 2) ≤ |w * p.2 i₀ - km.2 i₀| then F km else 0 := by
    by_cases hkm : ¬ (|p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧
        ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
      by_cases h1 : w * (δ / 2) ≤ |w * p.1 - km.1|
      · simp only [h1, ↓reduceIte]
        exact le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hF0 _; rfl])
      · have hnot1 : |p.1 - (km.1 : ℝ) / w| ≤ δ / 2 := not_lt.1 fun hx ↦ h1 <| by
          rw [show w * p.1 - km.1 = w * (p.1 - (km.1 : ℝ) / w) by field_simp,
            abs_mul, abs_of_pos hw_pos]; exact (mul_lt_mul_of_pos_left hx hw_pos).le
        simp only [hnot1, true_and, not_forall, not_le] at hkm; obtain ⟨i₀, hi₀⟩ := hkm
        have hwi₀ : w * (δ / 2) ≤ |w * p.2 i₀ - km.2 i₀| := by
          rw [show w * p.2 i₀ - km.2 i₀ = w * (p.2 i₀ - (km.2 i₀ : ℝ) / w) by field_simp,
            abs_mul, abs_of_pos hw_pos]; exact (mul_lt_mul_of_pos_left hi₀ hw_pos).le
        refine le_add_of_nonneg_of_le (by simp [h1]) (le_trans (by simp [hwi₀])
          (Finset.single_le_sum (f := fun i : Fin d ↦
            if w * (δ / 2) ≤ |w * p.2 i - km.2 i| then F km else 0)
            (fun i _ ↦ by split_ifs <;> [exact hF0 _; exact le_rfl]) (Finset.mem_univ i₀)))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]; positivity
  have hprod_eq (km : ℤ × (Fin d → ℤ)) :
      |g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
        (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1) = F km := by
    dsimp [F, gb, hb]; rw [Finset.prod_mul_distrib]; ring
  simp_rw [hprod_eq]
  have hS_sub {Q : ℤ × (Fin d → ℤ) → Prop} [DecidablePred Q] :
      Summable fun km ↦ if Q km then F km else 0 :=
    ((summable_prod_kernel_abs hlj hge hhe w p.1 p.2).congr hprod_eq).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> [exact hF0 _; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hF0 _])
  have htsum_le := hS_sub.tsum_le_tsum hP (hS_sub.add (summable_sum fun _ _ ↦ hS_sub))
  rw [hS_sub.tsum_add (summable_sum fun _ _ ↦ hS_sub),
    Summable.tsum_finsetSum fun _ _ ↦ hS_sub] at htsum_le
  have hgb_s := summable_kernel_add_one (r := l) (by omega) hg (w * p.1)
  have hhb_s (i : Fin d) := summable_kernel_add_one ((le_multiAbs j i).trans (by omega))
    (hh i) (w * p.2 i)
  have hAg : (∑' k, gb k) ≤ A := tsum_kernel_add_one_le (r := l) (by omega) hg (w * p.1)
  have hBh (i : Fin d) : (∑' m, hb i m) ≤ B i :=
    tsum_kernel_add_one_le ((le_multiAbs j i).trans (by omega)) (hh i) (w * p.2 i)
  have h1_le : (∑' km : ℤ × (Fin d → ℤ), if w * (δ / 2) ≤ |w * p.1 - km.1| then F km else 0) ≤
      η * M := by
    let g1 (k : ℤ) : ℝ := if w * (δ / 2) ≤ |w * p.1 - k| then gb k else 0
    rw [show (fun km : ℤ × (Fin d → ℤ) ↦ if w * (δ / 2) ≤ |w * p.1 - km.1| then F km else 0) =
        fun km ↦ g1 km.1 * ∏ i, hb i (km.2 i) from funext fun km ↦ by
      dsimp [F, g1]; split_ifs <;> simp]
    exact tsum_prod_cut_le_of_add_one hgb_s hhb_s hA1 hB1 hAg hBh g1 hb
      (fun k ↦ by dsimp [g1]; split_ifs <;> [exact ⟨hgb0 k, le_rfl⟩; exact ⟨le_rfl, hgb0 k⟩])
      (fun i m ↦ ⟨hhb0 i m, le_rfl⟩) hη.le
      (Or.inl (hWg (w * (δ / 2)) (by linarith) (w * p.1)).le)
  have h2_le (i₀ : Fin d) : (∑' km : ℤ × (Fin d → ℤ),
      if w * (δ / 2) ≤ |w * p.2 i₀ - km.2 i₀| then F km else 0) ≤ η * M := by
    let h2 (i : Fin d) (m : ℤ) : ℝ :=
      if i = i₀ then (if w * (δ / 2) ≤ |w * p.2 i₀ - m| then hb i₀ m else 0) else hb i m
    have hWh_le : Wh i₀ ≤ w * (δ / 2) := (Finset.single_le_sum (fun i _ ↦ (hWh_pos i).le)
      (Finset.mem_univ i₀)).trans (by linarith [hWg_pos])
    rw [show (fun km : ℤ × (Fin d → ℤ) ↦ if w * (δ / 2) ≤ |w * p.2 i₀ - km.2 i₀| then F km else 0) =
        fun km ↦ gb km.1 * ∏ i, h2 i (km.2 i) from funext fun km ↦ by
      by_cases hkm : w * (δ / 2) ≤ |w * p.2 i₀ - km.2 i₀|
      · have hpeq : (∏ i : Fin d, h2 i (km.2 i)) = ∏ i : Fin d, hb i (km.2 i) :=
          Finset.prod_congr rfl fun i _ ↦ by
            dsimp [h2]; by_cases hi : i = i₀ <;> simp [hi, hkm]
        simp only [hkm, ↓reduceIte, hpeq, F]
      · simp only [hkm, ↓reduceIte]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h2, hkm]), mul_zero]]
    exact tsum_prod_cut_le_of_add_one hgb_s hhb_s hA1 hB1 hAg hBh gb h2 (fun k ↦ ⟨hgb0 k, le_rfl⟩)
      (fun i m ↦ by
        dsimp [h2]; by_cases hi : i = i₀ <;> simp only [hi, ↓reduceIte]
        · split_ifs <;> [exact ⟨hhb0 _ _, le_rfl⟩; exact ⟨le_rfl, hhb0 _ _⟩]
        · exact ⟨hhb0 _ _, le_rfl⟩)
      hη.le (Or.inr ⟨i₀, by
        simp only [h2, ↓reduceIte, hb]; exact (hWh i₀ (w * (δ / 2)) hWh_le (w * p.2 i₀)).le⟩)
  have hfin : (∑ i₀ : Fin d, ∑' km : ℤ × (Fin d → ℤ),
      if w * (δ / 2) ≤ |w * p.2 i₀ - km.2 i₀| then F km else 0) ≤ (d : ℝ) * (η * M) :=
    (Finset.sum_le_sum fun i₀ _ ↦ h2_le i₀).trans_eq (by simp)
  have heq_eps : η * M + (d : ℝ) * (η * M) < ε := by
    have hM0 : M ≠ 0 := (lt_of_lt_of_le zero_lt_one hM1).ne'
    have hd2 : (d + 2 : ℝ) ≠ 0 := by positivity
    calc η * M + (d : ℝ) * (η * M) = ((d + 1 : ℝ) / (d + 2 : ℝ)) * ε := by
          dsimp [η]; field_simp; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) hε
      _ = ε := one_mul ε
  linarith [htsum_le, h1_le, hfin, heq_eps]

private lemma dist_lt_of_coord_le {d : ℕ} {η : ℝ} (hη : 0 < η)
    {a b : ℝ × EuclideanSpace ℝ (Fin d)}
    (h1 : |a.1 - b.1| ≤ η / (Real.sqrt d + 2))
    (h2 : ∀ i : Fin d, |a.2 i - b.2 i| ≤ η / (Real.sqrt d + 2)) : dist a b < η := by
  set δ : ℝ := η / (Real.sqrt d + 2)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hd1 : dist a.1 b.1 < η := Real.dist_eq a.1 b.1 ▸ h1.trans_lt (div_lt_self hη (by
    linarith [Real.sqrt_nonneg d]))
  have hd2 : dist a.2 b.2 < η := by
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2 ≤ (d : ℝ) * δ ^ 2 := calc
      ∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2
        ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.dist_eq, sq_le_sq, abs_abs, abs_of_pos hδ]; exact h2 i
      _ = (d : ℝ) * δ ^ 2 := by simp
    calc √(∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2)
      _ ≤ √((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsq
      _ < (Real.sqrt d + 2) * δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ.le]; nlinarith
      _ = η := by dsimp [δ]; field_simp
  exact max_lt hd1 hd2

/-- General `o(w⁻ᴹ)` convergence criterion for product-kernel series from local/global bounds. -/
theorem tendsto_wn_mul_tsum_of_kernel_bounds {d M : ℕ} {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg : HasMomentSeries g M) (hh : ∀ i : Fin d, HasMomentSeries (h i) M)
    (C : ℕ → (Fin d → ℕ) → ℝ) (hC0 : ∀ l j, l + multiAbs j = M → 0 ≤ C l j)
    (P : ℝ × EuclideanSpace ℝ (Fin d) → Prop)
    (T : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → ℤ × (Fin d → ℤ) → ℝ)
    (hTs : ∀ w, 0 < w → ∀ p, P p → Summable fun km ↦ |T w p km|)
    (hglob : ∀ w, 0 < w → ∀ p, P p → ∀ km, |T w p km| ≤
      ∑ l ∈ Finset.range (M + 1),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (M + 1)),
          if l + multiAbs j = M then
            (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * C l j *
              (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
                (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
          else 0)
    (hloc : ∀ ε₀ > 0, ∃ δ > 0, ∃ W₀ ≥ (1 : ℝ), ∀ w ≥ W₀, ∀ p, P p → ∀ km,
      (|p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧ ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2) →
      |T w p km| ≤
        ∑ l ∈ Finset.range (M + 1),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (M + 1)),
            if l + multiAbs j = M then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * ε₀ *
                (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
                  (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
            else 0) :
    ∀ ε > 0, ∃ W ≥ (1 : ℝ), ∀ w ≥ W, ∀ p, P p → w ^ M * |∑' km, T w p km| ≤ ε := by
  have hge : ∀ r ≤ M, eAbsMoment g r < ∞ := fun r hr ↦ (hg.mono hr).eAbsMoment_lt_top
  have hhe : ∀ i, ∀ r ≤ M, eAbsMoment (h i) r < ∞ := fun i r hr ↦ ((hh i).mono hr).eAbsMoment_lt_top
  intro ε hε
  let K_sum : ℝ := ((2 : ℝ) ^ ((M : ℤ) - (d + 1))) *
    ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M,
      if l + multiAbs j = M then (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
        (absMoment g l + absMoment g 0) *
        ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0) else 0
  have hK_nonneg : 0 ≤ K_sum := mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [refine mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (absMoment_nonneg _ _) (absMoment_nonneg _ _))) (Finset.prod_nonneg fun _ _ ↦
        add_nonneg (absMoment_nonneg _ _) (absMoment_nonneg _ _)); exact le_rfl])
  let ε₀ : ℝ := ε / (2 * (K_sum + 1))
  have hε₀ : 0 < ε₀ := div_pos hε (by linarith)
  obtain ⟨δ, hδ, W₀, hW₀1, huc⟩ := hloc ε₀ hε₀
  have hbox_pos : 0 < ((multiBox d M).card : ℝ) :=
    Nat.cast_pos.2 (Finset.Nonempty.card_pos ⟨0, Fintype.mem_piFinset.2 fun _ ↦
      Finset.mem_range.2 (Nat.succ_pos M)⟩)
  let N_card : ℝ := (M + 1 : ℝ) * (multiBox d M).card
  have hN_pos : 0 < N_card := by positivity
  have htail_lj (l : ℕ) (j : Fin d → ℕ) :
      ∃ W ≥ (1 : ℝ), l + multiAbs j = M → ∀ w ≥ W, ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
        (2 : ℝ) ^ ((M : ℤ) - (d + 1)) * (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          C l j * (∑' km : ℤ × (Fin d → ℤ),
            if ¬ (|p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧
                ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2)
            then |g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
              (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)
            else 0) < ε / (2 * N_card) := by
    by_cases hx : l + multiAbs j = M
    · let c₀ : ℝ := (2 : ℝ) ^ ((M : ℤ) - (d + 1)) *
        (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * C l j
      have hc1 : 0 < c₀ + 1 := by have : 0 ≤ c₀ := mul_nonneg (by positivity) (hC0 l j hx); linarith
      obtain ⟨W, hW1, hW⟩ := tendsto_tail_prod_uniform hg hh hx.le hδ
        (div_pos hε (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hN_pos) hc1))
      refine ⟨W, hW1, fun _ w hw p ↦ ?_⟩
      calc c₀ * _ ≤ (c₀ + 1) * _ := mul_le_mul_of_nonneg_right (by linarith)
            (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
        _ < (c₀ + 1) * (ε / (2 * N_card * (c₀ + 1))) := mul_lt_mul_of_pos_left (hW w hw p) hc1
        _ = ε / (2 * N_card) := by field_simp
    · exact ⟨1, le_rfl, fun h ↦ absurd h hx⟩
  choose W_of hW_ge hW_spec using htail_lj
  let W_tail : ℝ := ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M, W_of l j
  refine ⟨max W₀ W_tail, le_max_of_le_left hW₀1, fun w hw p hp ↦ ?_⟩
  have hw0 : W₀ ≤ w := (le_max_left _ _).trans hw
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one (hW₀1.trans hw0)
  let InW (km : ℤ × (Fin d → ℤ)) : Prop :=
    |p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧ ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2
  classical
  have hTs_p : Summable fun km ↦ |T w p km| := hTs w hw_pos p hp
  have hs_sub (Q : ℤ × (Fin d → ℤ) → Prop) [DecidablePred Q] :
      Summable fun km ↦ if Q km then |T w p km| else 0 :=
    hTs_p.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
  have htri : |∑' km, T w p km| ≤
      (∑' km, if InW km then |T w p km| else 0) + (∑' km, if ¬ InW km then |T w p km| else 0) := by
    have hnorm : Summable fun km ↦ ‖T w p km‖ := by simpa only [Real.norm_eq_abs] using hTs_p
    rw [← Real.norm_eq_abs]; refine (norm_tsum_le_tsum_norm hnorm).trans_eq ?_
    simp only [Real.norm_eq_abs, ← (hs_sub InW).tsum_add (hs_sub fun km ↦ ¬ InW km)]
    exact tsum_congr fun km ↦ by by_cases hkm : InW km <;> simp [hkm]
  have hwn : w ^ M ≠ 0 := (pow_pos hw_pos M).ne'
  have hS1 : w ^ M * (∑' km, if InW km then |T w p km| else 0) ≤ ε / 2 := by
    have hpt1 (km : ℤ × (Fin d → ℤ)) : (if InW km then |T w p km| else 0) ≤
        ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M,
          if l + multiAbs j = M then
            (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * ε₀ *
              (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
                (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
          else 0 := by
      by_cases hkm : InW km
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]; exact huc w hw0 p hp km hkm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hts1 := tsum_nonneg_box_sum_le hw_pos hge hhe (hs_sub InW) (fun _ _ ↦ ε₀)
      (fun _ _ _ ↦ hε₀.le) p hpt1
    have hK_eq : w ^ M * (((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) *
          ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M,
            if l + multiAbs j = M then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * ε₀ *
              (absMoment g l + absMoment g 0) *
              ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0) else 0) = K_sum * ε₀ := by
      dsimp [K_sum]; rw [← mul_assoc, show w ^ M * ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) =
        (2 : ℝ) ^ ((M : ℤ) - (d + 1)) by field_simp, mul_assoc ((2 : ℝ) ^ ((M : ℤ) - (d + 1)))]
      congr 1; simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    calc w ^ M * (∑' km, if InW km then |T w p km| else 0)
      _ ≤ w ^ M * (((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) *
            ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M,
              if l + multiAbs j = M then
                (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * ε₀ *
                (absMoment g l + absMoment g 0) *
                ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0) else 0) :=
          mul_le_mul_of_nonneg_left hts1 (by positivity)
      _ = K_sum * ε₀ := hK_eq
      _ ≤ (K_sum + 1) * ε₀ := mul_le_mul_of_nonneg_right (by linarith) hε₀.le
      _ = ε / 2 := by dsimp [ε₀]; field_simp
  have hS2 : w ^ M * (∑' km, if ¬ InW km then |T w p km| else 0) ≤ ε / 2 := by
    let B2 (l : ℕ) (j : Fin d → ℕ) (km : ℤ × (Fin d → ℤ)) : ℝ :=
      if ¬ InW km ∧ l + multiAbs j = M then
        (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * C l j *
          (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
            (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
      else 0
    have hB0 l j km : 0 ≤ B2 l j km := by
      dsimp [B2]; split_ifs with h
      · exact mul_nonneg (mul_nonneg (by positivity) (hC0 l j h.2)) (mul_nonneg (mul_nonneg
          (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) (by positivity))
          (Finset.prod_nonneg fun _ _ ↦ by positivity))
      · exact le_rfl
    have hB2s l j : Summable (B2 l j) := by
      by_cases hlj : l + multiAbs j = M
      · exact ((summable_prod_kernel_abs hlj.le hge hhe w p.1 p.2).mul_left _).of_nonneg_of_le
          (hB0 l j) fun km ↦ by
            dsimp [B2]; split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg (by positivity) (hC0 l j hlj)) (mul_nonneg (mul_nonneg
                (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
                (by positivity)) (Finset.prod_nonneg fun _ _ ↦ by positivity))
      · simp [B2, hlj]
    have hpt2 km : (if ¬ InW km then |T w p km| else 0) ≤
        ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M, B2 l j km := by
      by_cases hkm : ¬ InW km
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
        exact (hglob w hw_pos p hp km).trans_eq (Finset.sum_congr rfl fun l _ ↦
          Finset.sum_congr rfl fun j _ ↦ by dsimp [B2]; simp [hkm])
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
        exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hB0 l j km
    have hts2 : (∑' km, if ¬ InW km then |T w p km| else 0) ≤
        ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M, ∑' km, B2 l j km := by
      refine ((hs_sub fun km ↦ ¬ InW km).tsum_le_tsum hpt2
        (summable_sum fun _ _ ↦ summable_sum fun _ _ ↦ hB2s _ _)).trans_eq ?_
      rw [Summable.tsum_finsetSum fun _ _ ↦ summable_sum fun _ _ ↦ hB2s _ _]
      exact Finset.sum_congr rfl fun _ _ ↦ Summable.tsum_finsetSum fun _ _ ↦ hB2s _ _
    have hsum_eps : (∑ _l ∈ Finset.range (M + 1), ∑ _j ∈ multiBox d M, ε / (2 * N_card)) =
        ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc]; dsimp only [N_card]; push_cast; field_simp
    calc w ^ M * (∑' km, if ¬ InW km then |T w p km| else 0)
      _ ≤ w ^ M * ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M, ∑' km, B2 l j km :=
          mul_le_mul_of_nonneg_left hts2 (by positivity)
      _ = ∑ l ∈ Finset.range (M + 1), ∑ j ∈ multiBox d M, w ^ M * ∑' km, B2 l j km := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ _l ∈ Finset.range (M + 1), ∑ _j ∈ multiBox d M, ε / (2 * N_card) := by
          refine Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun j hj ↦ ?_
          by_cases hlj : l + multiAbs j = M
          · have hw_lj : W_of l j ≤ w := (Finset.single_le_sum (fun j' _ ↦
              zero_le_one.trans (hW_ge l j')) hj).trans ((Finset.single_le_sum (fun l' _ ↦
              Finset.sum_nonneg fun j' _ ↦ zero_le_one.trans (hW_ge l' j')) hl).trans
              ((le_max_right _ _).trans hw))
            have heq : (fun km ↦ B2 l j km) = fun km ↦
                ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                  ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * C l j) *
                (if ¬ InW km then |g (w * p.1 - km.1)| *
                    (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
                    (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)
                 else 0) := by
              ext km; dsimp [B2]; by_cases hkm : InW km <;> simp [hkm, hlj]
            rw [heq, tsum_mul_left, ← mul_assoc, show w ^ M * ((1 / ((Nat.factorial l : ℝ) *
                (multiFact j : ℝ))) * ((2 : ℝ) ^ ((M : ℤ) - (d + 1)) / w ^ M) * C l j) =
              (2 : ℝ) ^ ((M : ℤ) - (d + 1)) * (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                C l j by field_simp]
            exact (hW_spec l j hlj w hw_lj p).le
          · simp only [B2, hlj, and_false, ↓reduceIte, tsum_zero, mul_zero]; positivity
      _ = ε / 2 := hsum_eps
  linarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ w ^ M)]

/-- Uniform `o(w⁻ⁿ)` convergence of `supNorm (centeredError d n w g h f)` for all `n : ℕ`
(including `n = 0`) under `HasMomentSeries` and `IsMixedCu`. -/
theorem tendsto_supNorm_centeredError {d n : ℕ} {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg : HasMomentSeries g n) (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) :
    Tendsto (fun w ↦ w ^ n * supNorm (centeredError d n w g h f)) Filter.atTop (𝓝 0) := by
  let T (w : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) : ℝ :=
    g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
      (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        (taylorPoly d n f (u, v) p - f p))
  have hloc (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
      ∃ δ > 0, ∃ W₀ ≥ (1 : ℝ), ∀ w ≥ W₀, ∀ p : ℝ × EuclideanSpace ℝ (Fin d), True → ∀ km,
        (|p.1 - (km.1 : ℝ) / w| ≤ δ / 2 ∧ ∀ i : Fin d, |p.2 i - (km.2 i : ℝ) / w| ≤ δ / 2) →
        |T w p km| ≤ ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
          if l + multiAbs j = n then
            (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) * ε₀ *
              (|g (w * p.1 - km.1)| * (∏ i : Fin d, |h i (w * p.2 i - km.2 i)|) *
                (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
          else 0 := by
    let s : Finset (ℕ × (Fin d → ℕ)) := Finset.range (n + 1) ×ˢ multiBox d n
    let η_of (x : ℕ × (Fin d → ℕ)) : ℝ :=
      if h : x.1 + multiAbs x.2 = n then
        Classical.choose (Metric.uniformContinuous_iff.1 (hf.2 x.1 x.2 h).1 ε₀ hε₀) else 1
    have hη_pos x : 0 < η_of x := by
      dsimp [η_of]; split_ifs with hx
      · exact (Classical.choose_spec (Metric.uniformContinuous_iff.1 (hf.2 x.1 x.2 hx).1 ε₀ hε₀)).1
      · exact one_pos
    have hne : s.Nonempty := ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.succ_pos n),
      Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_range.2 (Nat.succ_pos n)⟩⟩
    let η : ℝ := s.inf' hne η_of
    have hη : 0 < η := (Finset.lt_inf'_iff hne).2 fun x _ ↦ hη_pos x
    let δ : ℝ := η / (Real.sqrt d + 2)
    have huc l j (hlj : l + multiAbs j = n) {a b : ℝ × EuclideanSpace ℝ (Fin d)}
        (hab : dist a b < η) : |mixedPartial l j f a - mixedPartial l j f b| < ε₀ := by
      have hmem : (l, j) ∈ s := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
        Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2
          (lt_of_le_of_lt ((le_multiAbs j i).trans (by omega)) (Nat.lt_succ_self n))⟩
      have hspec := (Classical.choose_spec
        (Metric.uniformContinuous_iff.1 (hf.2 l j hlj).1 ε₀ hε₀)).2
      exact Real.dist_eq (mixedPartial l j f a) (mixedPartial l j f b) ▸ hspec
        (hab.trans_le ((Finset.inf'_le _ hmem).trans_eq (by dsimp [η_of]; simp [hlj])))
    refine ⟨δ, div_pos hη (by positivity), max 1 (2 / δ), le_max_left _ _, fun w hw p _ km hkm ↦ ?_⟩
    have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hw)
    have hw_delta : 1 / w ≤ δ / 2 := (one_div_le_one_div_of_le (by positivity)
      ((le_max_right _ _).trans hw)).trans_eq (by field_simp)
    have hbox {z u : ℝ} {k : ℤ} (hz : z ∈ boxInterval w k)
        (hk : |u - (k : ℝ) / w| ≤ δ / 2) : |z - u| ≤ δ := by
      rw [boxInterval_def, Set.mem_Icc] at hz
      have hsplit : ((k : ℝ) + 1) / w = (k : ℝ) / w + 1 / w := add_div _ _ _
      have h1 : |z - (k : ℝ) / w| ≤ 1 / w := abs_le.2
        ⟨by linarith [hz.1, (by positivity : (0 : ℝ) ≤ 1 / w)], by linarith [hz.2, hsplit]⟩
      calc |z - u| ≤ |z - (k : ℝ) / w| + |(k : ℝ) / w - u| := abs_sub_le _ _ _
        _ ≤ 1 / w + δ / 2 := add_le_add h1 (by rw [abs_sub_comm]; exact hk)
        _ ≤ δ := by linarith
    refine abs_kernel_box_pow_le hw_pos g h (fun _ _ ↦ ε₀) (fun _ _ _ ↦ hε₀.le) p km
      ((continuous_taylorPoly_center hf.1 p).sub continuous_const).continuousOn
      fun u hu v hv ↦ abs_taylorPoly_sub_self_le_of_seg hf.1 (fun _ _ ↦ ε₀) (u, v) p
        (fun hn0 ↦ by
          subst hn0; simpa only [mixedPartial_zero] using (huc 0 0 (by simp)
            (dist_lt_of_coord_le hη (hbox hu hkm.1) fun i ↦ hbox (hv i) (hkm.2 i))).le)
        (fun l j _ hlj t ht ↦ by
          have hq1 : |(u, v).1 - ((u, v) + t • (p - (u, v))).1| ≤ δ := by
            simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
              sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
              (by rw [abs_sub_comm]; exact hbox hu hkm.1)
          have hq2 (i : Fin d) : |(u, v).2 i - ((u, v) + t • (p - (u, v))).2 i| ≤ δ := by
            simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, PiLp.add_apply,
              PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_add_cancel_left, abs_neg,
              abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
              (by rw [abs_sub_comm]; exact hbox (hv i) (hkm.2 i))
          exact (huc l j hlj (dist_lt_of_coord_le hη hq1 hq2)).le)
  have hbound := tendsto_wn_mul_tsum_of_kernel_bounds hg hh
    (fun l j ↦ 2 * supNorm (mixedPartial l j f))
    (fun _ _ _ ↦ mul_nonneg zero_le_two (supNorm_nonneg _)) (fun _ ↦ True) T
    (fun w hw p _ ↦ by
      simpa only [T] using summable_abs_centeredTerm_of_bdd hw hg hh hf.1
        (fun l j hlj ↦ (hf.2 l j hlj).2) p)
    (fun w hw p _ km ↦ abs_kernel_box_pow_le hw g h (fun l j ↦ 2 * supNorm (mixedPartial l j f))
      (fun _ _ _ ↦ mul_nonneg zero_le_two (supNorm_nonneg _)) p km
      ((continuous_taylorPoly_center hf.1 p).sub continuous_const).continuousOn
      fun u _ v _ ↦ abs_taylorPoly_sub_self_le_of_bdd hf.1 (fun l j hlj ↦ (hf.2 l j hlj).2)
        (u, v) p)
    hloc
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨W, hW1, hW⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨W, fun w hw ↦ ?_⟩
  have hwn_pos : 0 < w ^ n := pow_pos (lt_of_lt_of_le zero_lt_one (hW1.trans hw)) n
  have hsup : supNorm (centeredError d n w g h f) ≤ (ε / 2) / w ^ n :=
    supNorm_le (by positivity) fun p ↦ (le_div_iff₀' hwn_pos).2 (hW w hw p True.intro)
  have hmul : w ^ n * supNorm (centeredError d n w g h f) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hsup hwn_pos.le).trans_eq (mul_div_cancel₀ _ hwn_pos.ne')
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hwn_pos.le (supNorm_nonneg _))]
  exact hmul.trans_lt (half_lt_self hε)

private lemma ennreal_tsum_pi_fintype_prod {d : ℕ} (g : Fin d → ℤ → ℝ≥0∞) :
    (∑' m : Fin d → ℤ, ∏ i : Fin d, g i (m i)) = ∏ i : Fin d, ∑' r : ℤ, g i r := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)
    rw [← e.tsum_eq]
    have hpt (p : ℤ × (Fin d → ℤ)) :
        (∏ i : Fin (d + 1), g i (e p i)) = g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]; simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [hpt, tsum_prod', Fin.prod_univ_succ, ENNReal.tsum_mul_left, ih fun i ↦ g i.succ,
      ENNReal.tsum_mul_right]

private lemma ennreal_tsum_prod_mul {d : ℕ} (a : ℝ≥0∞) (f : ℤ → ℝ≥0∞) (g : Fin d → ℤ → ℝ≥0∞) :
    (∑' km : ℤ × (Fin d → ℤ), a * (f km.1 * ∏ i : Fin d, g i (km.2 i))) =
      a * (∑' k : ℤ, f k) * ∏ i : Fin d, ∑' r : ℤ, g i r := by
  rw [ENNReal.tsum_mul_left, tsum_prod', mul_assoc]
  simp_rw [ENNReal.tsum_mul_left, ennreal_tsum_pi_fintype_prod, ENNReal.tsum_mul_right]

private lemma add_pow_le_two_zpow_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℕ) :
    (a + b) ^ l ≤ (2 : ℝ) ^ ((l : ℤ) - 1) * (a ^ l + b ^ l) := by
  cases l with
  | zero => norm_num
  | succ k =>
    have hconv : ((2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • b) ^ (k + 1) ≤
        (2 : ℝ)⁻¹ • a ^ (k + 1) + (2 : ℝ)⁻¹ • b ^ (k + 1) :=
      (convexOn_pow (k + 1)).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
        (by positivity) (by positivity) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))
    have hlhs :
        (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ * a + (2 : ℝ)⁻¹ * b) ^ (k + 1) = (a + b) ^ (k + 1) := by
      rw [← mul_pow]; congr 1; ring
    have hrhs : (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ * a ^ (k + 1) + (2 : ℝ)⁻¹ * b ^ (k + 1)) =
        (2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) * (a ^ (k + 1) + b ^ (k + 1)) := by
      rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, zpow_natCast, pow_succ]; ring
    linarith

private lemma w_mul_integral_one_add_mul_abs_sub_pow_le {w : ℝ} (hw : 0 < w) (l : ℕ)
    (x : ℝ) (k : ℤ) :
    w * ∫ u in boxInterval w k, (1 + w * |x - u|) * |x - u| ^ l ≤
      (2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * poly4 |w * x - k| l := by
  set C : ℝ := (2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * poly4 |w * x - k| l
  have hpt : ∀ u ∈ boxInterval w k, (1 + w * |x - u|) * |x - u| ^ l ≤ C := fun u hu ↦ by
    rw [boxInterval_def, Set.mem_Icc] at hu
    have hsplit : ((k : ℝ) + 1) / w = (k : ℝ) / w + 1 / w := add_div _ _ _
    have hku : |((k : ℝ) / w) - u| ≤ 1 / w :=
      abs_le.2 ⟨by linarith [hu.1, hu.2, hsplit], by linarith [hu.1, hu.2, hsplit]⟩
    have htri : |x - u| ≤ |w * x - k| / w + 1 / w := by
      calc |x - u| ≤ |x - (k : ℝ) / w| + |(k : ℝ) / w - u| := abs_sub_le _ _ _
        _ ≤ |w * x - k| / w + 1 / w := by
            rw [show x - (k : ℝ) / w = (w * x - k) / w by field_simp, abs_div, abs_of_pos hw]
            exact add_le_add le_rfl hku
    have h1w : 1 + w * |x - u| ≤ |w * x - k| + 2 := by
      have hm := mul_le_mul_of_nonneg_left htri hw.le
      have hwx : w * (|w * x - k| / w + 1 / w) = |w * x - k| + 1 := by field_simp
      linarith
    have hpow : |x - u| ^ l ≤ (2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * (|w * x - k| ^ l + 1) := by
      refine (pow_le_pow_left₀ (abs_nonneg _) htri l).trans
        ((add_pow_le_two_zpow_local (by positivity) (by positivity) l).trans_eq ?_)
      rw [div_pow, one_div, inv_pow]; field_simp
    refine (mul_le_mul h1w hpow (by positivity) (by positivity)).trans_eq ?_
    dsimp [C, poly4]; rw [pow_succ, pow_one, pow_zero]; ring
  have hint1 : IntegrableOn (fun u : ℝ ↦ (1 + w * |x - u|) * |x - u| ^ l) (boxInterval w k)
      volume := (((continuous_const.add (continuous_const.mul
    (continuous_const.sub continuous_id).abs)).mul ((continuous_const.sub
      continuous_id).abs.pow l)).continuousOn).integrableOn_compact (isCompact_boxInterval w k)
  have hint2 : IntegrableOn (fun _ : ℝ ↦ C) (boxInterval w k) volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_boxInterval w k)
  refine (mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on hint1 hint2
    (measurableSet_boxInterval w k) hpt) hw.le).trans_eq ?_
  rw [show (fun _ : ℝ ↦ C) = fun _ ↦ C * (1 : ℝ) by ext; ring, MeasureTheory.integral_const_mul,
    ← mul_assoc, mul_comm w C, mul_assoc, setIntegral_boxInterval_const hw k, mul_one]

private lemma eAbsMoment_poly4_ge (χ : ℝ → ℝ) (r : ℕ) (u : ℝ) :
    (∑' k : ℤ, ENNReal.ofReal (|χ (u - k)| * poly4 |u - k| r)) ≤ eMomPoly4 χ r := by
  have hrew (k : ℤ) : ENNReal.ofReal (|χ (u - k)| * poly4 |u - k| r) =
      ENNReal.ofReal (|u - k| ^ (r + 1) * |χ (u - k)|) +
        2 * ENNReal.ofReal (|u - k| ^ r * |χ (u - k)|) +
        ENNReal.ofReal (|u - k| ^ 1 * |χ (u - k)|) +
        2 * ENNReal.ofReal (|u - k| ^ 0 * |χ (u - k)|) := by
    rw [show |χ (u - k)| * poly4 |u - k| r = |u - k| ^ (r + 1) * |χ (u - k)| +
          2 * (|u - k| ^ r * |χ (u - k)|) + |u - k| ^ 1 * |χ (u - k)| +
          2 * (|u - k| ^ 0 * |χ (u - k)|) by dsimp [poly4]; ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  simp_rw [hrew, CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left]
  have hsup (a : ℕ) : (∑' k : ℤ, ENNReal.ofReal (|u - k| ^ a * |χ (u - k)|)) ≤
      eAbsMoment χ a := by
    rw [eAbsMoment_def]; exact le_iSup (fun v : ℝ ↦
      ∑' k : ℤ, ENNReal.ofReal (|v - k| ^ a * |χ (v - k)|)) u
  exact add_le_add (add_le_add (add_le_add (hsup (r + 1))
    (mul_le_mul_of_nonneg_left (hsup r) (by positivity))) (hsup 1))
    (mul_le_mul_of_nonneg_left (hsup 0) (by positivity))

private lemma absMoment_poly4_nonneg (χ : ℝ → ℝ) (r : ℕ) : 0 ≤ momPoly4 χ r := by
  have h0 := absMoment_nonneg χ 0; have h1 := absMoment_nonneg χ 1
  have hr := absMoment_nonneg χ r; have hr1 := absMoment_nonneg χ (r + 1); positivity

private lemma ofReal_absMoment_poly4 (χ : ℝ → ℝ) {r n : ℕ} (hr : r ≤ n)
    (hfin : eAbsMoment χ (n + 1) < ∞) (h0 : BddAbove (Set.range fun x ↦ |χ x|)) :
    eMomPoly4 χ r = ENNReal.ofReal (momPoly4 χ r) := by
  have hof (a : ℕ) (ha : a ≤ n + 1) : eAbsMoment χ a = ENNReal.ofReal (absMoment χ a) := by
    rw [absMoment_def, ENNReal.ofReal_toReal (eAbsMoment_lt_top_of_le ha hfin h0).ne]
  have h1 : 0 ≤ absMoment χ (r + 1) := absMoment_nonneg _ _
  have h2 : 0 ≤ 2 * absMoment χ r := mul_nonneg zero_le_two (absMoment_nonneg _ _)
  have h3 : 0 ≤ absMoment χ 1 := absMoment_nonneg _ _
  have h4 : 0 ≤ 2 * absMoment χ 0 := mul_nonneg zero_le_two (absMoment_nonneg _ _)
  dsimp only [eMomPoly4, momPoly4]
  rw [hof (r + 1) (by omega), hof r (by omega), hof 1 (by omega), hof 0 (by omega),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add h1 h2,
    ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4]

/-- Extended-real modulus-of-continuity bound for `supNorm (centeredError d n w g h f)` using
`eAbsMoment` without requiring finiteness of order-`(n + 1)` moments. -/
theorem ennreal_supNorm_centeredError_le {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) :
    ENNReal.ofReal (supNorm (centeredError d n w g h f)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
            if l + multiAbs j = n then
              ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w)) *
                (eAbsMoment g (l + 1) + 2 * eAbsMoment g l +
                  eAbsMoment g 1 + 2 * eAbsMoment g 0) *
                ∏ i : Fin d, (eAbsMoment (h i) (j i + 1) + 2 * eAbsMoment (h i) (j i) +
                  eAbsMoment (h i) 1 + 2 * eAbsMoment (h i) 0)
            else 0 := by
  let R : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) *
    ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
      if l + multiAbs j = n then
        ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
          modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w)) *
          eMomPoly4 g l * ∏ i : Fin d, eMomPoly4 (h i) (j i)
      else 0
  change ENNReal.ofReal (supNorm (centeredError d n w g h f)) ≤ R
  by_cases hR : R = ∞
  · rw [hR]; exact le_top
  let c l j : ℝ := (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
    modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w)
  have hc_nn l j : 0 ≤ c l j := mul_nonneg (by positivity) (modulusOfContinuity_nonneg _ _ _)
  have hpt_bound (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal |centeredError d n w g h f p| ≤ R := by
    have habs_s := summable_abs_centeredTerm_of_bdd hw hg hh hf.1 (fun l j hlj ↦ (hf.2 l j hlj).2) p
    have hts1 : ENNReal.ofReal |centeredError d n w g h f p| ≤
        ∑' km : ℤ × (Fin d → ℤ), ENNReal.ofReal |g (w * p.1 - km.1) *
          (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p))| := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs_s]
      exact ENNReal.ofReal_le_ofReal (abs_centeredError_le_tsum_abs hw hg hh hf.1
        (fun l j hlj ↦ (hf.2 l j hlj).2) p)
    have hkm_le (km : ℤ × (Fin d → ℤ)) :
        |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p))| ≤
        ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
          if l + multiAbs j = n then ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) * c l j *
            ((|g (w * p.1 - km.1)| * poly4 |w * p.1 - km.1| l) *
              ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * poly4 |w * p.2 i - km.2 i| (j i)))
          else 0 := by
      have hbox := abs_kernel_box_le hw g h
        (U := fun l u ↦ (1 + w * |p.1 - u|) * |p.1 - u| ^ l)
        (V := fun r i r' ↦ (1 + w * |p.2 i - r'|) * |p.2 i - r'| ^ r)
        (BU := fun l ↦ (2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * poly4 |w * p.1 - km.1| l)
        (BV := fun r i ↦ (2 : ℝ) ^ ((r : ℤ) - 1) / w ^ r * poly4 |w * p.2 i - km.2 i| r)
        c p km ((continuous_taylorPoly_center hf.1 p).sub continuous_const).continuousOn
        (fun l ↦ (continuous_const.add (continuous_const.mul
          (continuous_const.sub continuous_id).abs)).mul ((continuous_const.sub
            continuous_id).abs.pow l))
        (fun r _ ↦ (continuous_const.add (continuous_const.mul
          (continuous_const.sub continuous_id).abs)).mul ((continuous_const.sub
            continuous_id).abs.pow r))
        (fun _ _ ↦ by positivity) (fun _ _ _ ↦ by positivity)
        (fun l _ ↦ w_mul_integral_one_add_mul_abs_sub_pow_le hw l p.1 km.1)
        (fun r i _ ↦ w_mul_integral_one_add_mul_abs_sub_pow_le hw r (p.2 i) (km.2 i))
        (fun l j _ ↦ hc_nn l j)
        (fun u _ v _ ↦ (abs_taylorPoly_sub_self_le_of_seg hf.1
          (fun l j ↦ modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w) *
            (1 + w * |p.1 - u|) * ∏ i : Fin d, (1 + w * |p.2 i - v i|)) (u, v) p
          (fun hn0 ↦ by
            subst hn0; have h0 := hf.2 0 0 (by simp)
            have hmod := abs_sub_le_modulusOfContinuity h0 (one_div_pos.2 hw)
              (fun _ ↦ one_div_pos.2 hw) u p.1 v p.2
            have hu1 : |u - p.1| / (1 / w) = w * |p.1 - u| := by rw [abs_sub_comm]; field_simp
            have hv1 (i : Fin d) : |v i - p.2 i| / (1 / w) = w * |p.2 i - v i| := by
              rw [abs_sub_comm]; field_simp
            simp only [mixedPartial_zero] at hmod ⊢; simpa only [hu1, hv1] using hmod)
          (fun l j _ hlj t ht ↦ by
            let q := (u, v) + t • (p - (u, v))
            have hmod := abs_sub_le_modulusOfContinuity (hf.2 l j hlj) (one_div_pos.2 hw)
              (fun _ ↦ one_div_pos.2 hw) u q.1 v q.2
            have hq1 : 1 + |u - q.1| / (1 / w) ≤ 1 + w * |p.1 - u| := by
              have hsub : |(u, v).1 - q.1| ≤ |p.1 - u| := by
                simp only [q, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
                  sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg ht.1]
                exact mul_le_of_le_one_left (abs_nonneg _) ht.2
              rw [div_div_eq_mul_div, div_one, mul_comm (|u - q.1|) w]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub hw.le)
            have hq2 (i : Fin d) : 1 + |v i - q.2 i| / (1 / w) ≤ 1 + w * |p.2 i - v i| := by
              have hsub : |(u, v).2 i - q.2 i| ≤ |p.2 i - v i| := by
                simp only [q, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, PiLp.add_apply,
                  PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_add_cancel_left, abs_neg,
                  abs_mul, abs_of_nonneg ht.1]
                exact mul_le_of_le_one_left (abs_nonneg _) ht.2
              rw [div_div_eq_mul_div, div_one, mul_comm (|v i - q.2 i|) w]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub hw.le)
            exact hmod.trans (mul_le_mul (mul_le_mul_of_nonneg_left hq1
              (modulusOfContinuity_nonneg _ _ _)) (Finset.prod_le_prod₀
                (fun _ _ ↦ by positivity) fun i _ ↦ hq2 i) (by positivity)
              (mul_nonneg (modulusOfContinuity_nonneg _ _ _) (by positivity))))).trans_eq
                (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                  split_ifs <;> [dsimp [c]; skip] <;>
                    [rw [multiPow_def, Finset.prod_mul_distrib]; skip] <;> ring))
      refine hbox.trans_eq (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      split_ifs with hlj
      · have hpow := two_zpow_div_pow_mul_prod w l j
        rw [hlj, show (l : ℤ) + (multiAbs j : ℤ) - (d + 1 : ℤ) = (n : ℤ) - (d + 1) by omega]
          at hpow
        rw [← hpow]; simp only [Finset.prod_mul_distrib]; ring
      · rfl
    have hof_km (km : ℤ × (Fin d → ℤ)) :
        ENNReal.ofReal |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p))| ≤
        ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
          if l + multiAbs j = n then
            (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) * ENNReal.ofReal (c l j)) *
              (ENNReal.ofReal (|g (w * p.1 - km.1)| * poly4 |w * p.1 - km.1| l) *
                ∏ i : Fin d, ENNReal.ofReal
                  (|h i (w * p.2 i - km.2 i)| * poly4 |w * p.2 i - km.2 i| (j i)))
          else 0 := by
      have hterm_nn l j : 0 ≤ (if l + multiAbs j = n then
          ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) * c l j *
            ((|g (w * p.1 - km.1)| * poly4 |w * p.1 - km.1| l) *
              ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * poly4 |w * p.2 i - km.2 i| (j i)))
          else 0) := by
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (hc_nn l j))
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
        · exact le_rfl
      refine (ENNReal.ofReal_le_ofReal (hkm_le km)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hterm_nn _ _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hterm_nn l _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · have hm1 : ENNReal.ofReal (((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) * c l j) =
            ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) * ENNReal.ofReal (c l j) :=
          ENNReal.ofReal_mul (by positivity)
        have hm2 : ENNReal.ofReal ((|g (w * p.1 - km.1)| * poly4 |w * p.1 - km.1| l) *
              ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * poly4 |w * p.2 i - km.2 i| (j i))) =
            ENNReal.ofReal (|g (w * p.1 - km.1)| * poly4 |w * p.1 - km.1| l) *
              ∏ i : Fin d, ENNReal.ofReal
                (|h i (w * p.2 i - km.2 i)| * poly4 |w * p.2 i - km.2 i| (j i)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
        rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hc_nn l j)), hm1, hm2]
      · exact ENNReal.ofReal_zero
    have hts2 := CompleteLattice.summable.tsum_le_tsum hof_km CompleteLattice.summable
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable] at hts2
    simp_rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable] at hts2
    refine (hts1.trans hts2).trans ?_
    dsimp [R]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hlj
    · rw [ennreal_tsum_prod_mul
        (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) * ENNReal.ofReal (c l j))
        (fun k : ℤ ↦ ENNReal.ofReal (|g (w * p.1 - k)| * poly4 |w * p.1 - k| l))
        (fun i (m : ℤ) ↦ ENNReal.ofReal (|h i (w * p.2 i - m)| * poly4 |w * p.2 i - m| (j i)))]
      simp only [mul_assoc]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul'
        (eAbsMoment_poly4_ge g l (w * p.1))
        (Finset.prod_le_prod fun i _ ↦ eAbsMoment_poly4_ge (h i) (j i) (w * p.2 i))))
    · simp
  have hsup : supNorm (centeredError d n w g h f) ≤ R.toReal :=
    supNorm_le ENNReal.toReal_nonneg fun p ↦
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        ((hpt_bound p).trans_eq (ENNReal.ofReal_toReal hR).symm)
  exact (ENNReal.ofReal_le_ofReal hsup).trans_eq (ENNReal.ofReal_toReal hR)

/-- Modulus-of-continuity bound for `supNorm (centeredError d n w g h f)` when order-`(n + 1)`
extended absolute moments are finite. -/
theorem supNorm_centeredError_le_modulusOfContinuity {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    (hg1 : eAbsMoment g (n + 1) < ∞) (hh1 : ∀ i : Fin d, eAbsMoment (h i) (n + 1) < ∞)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) :
    supNorm (centeredError d n w g h f) ≤
      ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
            if l + multiAbs j = n then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w) *
                (absMoment g (l + 1) + 2 * absMoment g l +
                  absMoment g 1 + 2 * absMoment g 0) *
                ∏ i : Fin d, (absMoment (h i) (j i + 1) + 2 * absMoment (h i) (j i) +
                  absMoment (h i) 1 + 2 * absMoment (h i) 0)
            else 0 := by
  let term (l : ℕ) (j : Fin d → ℕ) : ℝ :=
    if l + multiAbs j = n then
      (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
        modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w) *
        momPoly4 g l * ∏ i : Fin d, momPoly4 (h i) (j i)
    else 0
  have hterm_nn l j : 0 ≤ term l j := by
    dsimp [term]; split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (modulusOfContinuity_nonneg _ _ _))
        (absMoment_poly4_nonneg g l))
        (Finset.prod_nonneg fun i _ ↦ absMoment_poly4_nonneg (h i) (j i))
    · exact le_rfl
  let rhs : ℝ := ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) *
    ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n, term l j
  have hrhs_nn : 0 ≤ rhs := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn l j)
  have hrew : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℤ) - (d + 1)) / w ^ n) *
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
        (if l + multiAbs j = n then
          ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
            modulusOfContinuity (mixedPartial l j f) (1 / w) (fun _ ↦ 1 / w)) *
            eMomPoly4 g l * ∏ i : Fin d, eMomPoly4 (h i) (j i)
         else 0) = ENNReal.ofReal rhs := by
    dsimp [rhs]; rw [ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hterm_nn _ _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hterm_nn l _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [term]; split_ifs with hlj
    · have hprod : (∏ i : Fin d, eMomPoly4 (h i) (j i)) =
          ENNReal.ofReal (∏ i : Fin d, momPoly4 (h i) (j i)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ absMoment_poly4_nonneg (h i) (j i)]
        exact Finset.prod_congr rfl fun i _ ↦
          ofReal_absMoment_poly4 (h i) ((le_multiAbs j i).trans (by omega)) (hh1 i) (hh i).2.2
      rw [ofReal_absMoment_poly4 g (by omega) hg1 hg.2.2, hprod,
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (modulusOfContinuity_nonneg _ _ _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity)
          (modulusOfContinuity_nonneg _ _ _)) (absMoment_poly4_nonneg g l))]
    · exact ENNReal.ofReal_zero.symm
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1
    ((ennreal_supNorm_centeredError_le hw hg hh hf).trans_eq hrew)

end CenteredConvergenceAndModulus

end Papers.arxiv_2506_02468
