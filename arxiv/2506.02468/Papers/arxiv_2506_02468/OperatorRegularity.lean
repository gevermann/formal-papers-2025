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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularity and Derivative Identities for Hermite-Type Sampling Kantorovich Operators

Compact uniform convergence, continuity, Fréchet differentiability, higher-order `C_b^p`
regularity (Proposition 1), simultaneous `C^n` regularity, and the Leibniz-type mixed-partial
derivative identity (Lemma 1) for `kantorovichHermiteOp`.

## Main declarations

* `summable_kantorovichTerm_of_contDiff_top`, `continuous_kantorovichHermiteOp`.
* `hasFDerivAt_kantorovichHermiteOp`, `differentiable_kantorovichHermiteOp`,
  `fderiv_kantorovichHermiteOp_fst`, `fderiv_kantorovichHermiteOp_snd`.
* `prop1`, `contDiff_kantorovichHermiteOp_of_isMixedCu`, `lemma1`.

## Source correspondence

Corresponds to `main.tex` (Proposition 1 in Section 2, Lemma 1 in
Section 3).

## Formalization Notes

None for the regularity and derivative identities formalized in this module.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2506_02468

private abbrev Pt (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

private abbrev Lat (d : ℕ) := ℤ × (Fin d → ℤ)

private abbrev multiBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range (m + 1))

private abbrev topPairs (d n : ℕ) : Finset (ℕ × (Fin d → ℕ)) :=
  ((Finset.range (n + 1)) ×ˢ multiBox d n).filter fun lj ↦ lj.1 + multiAbs lj.2 = n

private abbrev latticeCube (d N : ℕ) : Finset (Lat d) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N)

private abbrev dirFst (d : ℕ) : Pt d →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))

private abbrev dirSnd (d : ℕ) (i : Fin d) : Pt d →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))

private lemma mem_topPairs {d n : ℕ} {lj : ℕ × (Fin d → ℕ)} :
    lj ∈ topPairs d n ↔ lj.1 + multiAbs lj.2 = n := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ?_⟩
  refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
    Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_⟩, h⟩
  exact lt_of_le_of_lt (le_multiAbs lj.2 i) (by omega)

section BoxIntegralCalculus

private lemma continuous_taylorPoly_uncurry {d n : ℕ} {f : Pt d → ℝ} (hf : ContDiff ℝ n f) :
    Continuous fun pq : Pt d × Pt d ↦ taylorPoly d n f pq.2 pq.1 := by
  simp only [taylorPoly_def]
  refine continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  split_ifs with hlj
  · have hmp : Continuous (mixedPartial l j f) :=
      contDiff_zero.1 (mixedPartial_contDiff (m := 0) l j hf (by norm_cast; omega))
    refine ((continuous_const.mul (hmp.comp continuous_snd)).mul
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).pow l)).mul
      (continuous_finsetProd Finset.univ fun i _ ↦ ?_)
    exact (((EuclideanSpace.proj i).continuous.comp (continuous_snd.comp continuous_fst)).sub
      ((EuclideanSpace.proj i).continuous.comp (continuous_snd.comp continuous_snd))).pow (j i)
  · exact continuous_const

private lemma fderiv_taylorPoly_eq {d n : ℕ} {f : Pt d → ℝ} (hf : ContDiff ℝ n f) (q p : Pt d) :
    fderiv ℝ (fun z ↦ taylorPoly d n f q z) p =
      (if n = 0 then 0 else taylorPoly d (n - 1) (mixedPartial 1 0 f) q p) • dirFst d +
        ∑ i : Fin d, (if n = 0 then 0 else
          taylorPoly d (n - 1) (mixedPartial 0 (Pi.single i 1) f) q p) • dirSnd d i := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', PiLp.proj_apply]
  conv_lhs => rw [prod_euclidean_decomp v]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, fderiv_taylorPoly_fst hf q p,
    fderiv_taylorPoly_snd hf _ q p]
  exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private lemma hasFDerivAt_boxIntegral_taylorPoly {d n : ℕ} (w : ℝ) {f : Pt d → ℝ}
    (hf : ContDiff ℝ n f) (k : ℤ) (m : Fin d → ℤ) (p₀ : Pt d) :
    HasFDerivAt
      (fun p ↦ ∫ u in boxInterval w k, ∫ v in boxCube w m, taylorPoly d n f (u, v) p)
      ((if n = 0 then 0 else ∫ u in boxInterval w k, ∫ v in boxCube w m,
          taylorPoly d (n - 1) (mixedPartial 1 0 f) (u, v) p₀) • dirFst d +
        ∑ i : Fin d, (if n = 0 then 0 else ∫ u in boxInterval w k, ∫ v in boxCube w m,
          taylorPoly d (n - 1) (mixedPartial 0 (Pi.single i 1) f) (u, v) p₀) • dirSnd d i)
      p₀ := by
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, zero_smul, Finset.sum_const_zero, add_zero, taylorPoly_zero]
    exact hasFDerivAt_const _ p₀
  · simp only [ite_eq_right hn]
    let I := boxInterval w k ×ˢ boxCube w m
    have hI_comp : IsCompact I := (isCompact_boxInterval w k).prod (isCompact_boxCube w m)
    have hI_meas : MeasurableSet I :=
      (measurableSet_boxInterval w k).prod (measurableSet_boxCube w m)
    have hf1 := mixedPartial_contDiff (m := (n - 1 : ℕ)) 1 0 hf
      (by simp only [multiAbs_zero, add_zero]; exact_mod_cast (by omega : n - 1 + 1 ≤ n))
    have hf2 (i : Fin d) := mixedPartial_contDiff (m := (n - 1 : ℕ)) 0 (Pi.single i 1) hf
      (by simp only [zero_add, multiAbs_single]; exact_mod_cast (by omega : n - 1 + 1 ≤ n))
    have hint {g : Pt d → ℝ} (hg : Continuous g) : IntegrableOn g I volume :=
      hg.continuousOn.integrableOn_compact hI_comp
    have hprod {g : Pt d → ℝ} (hg : Continuous g) :
        (∫ q in I, g q) = ∫ u in boxInterval w k, ∫ v in boxCube w m, g (u, v) := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod g (by rw [← Measure.volume_eq_prod]; exact hint hg)
    have hF₃ : Continuous fun pq : Pt d × Pt d ↦
        fderiv ℝ (fun y ↦ taylorPoly d n f pq.2 y) pq.1 := by
      simp_rw [fderiv_taylorPoly_eq hf, ite_eq_right hn]
      exact ((continuous_taylorPoly_uncurry hf1).smul continuous_const).add
        (continuous_finsetSum _ fun i _ ↦
          (continuous_taylorPoly_uncurry (hf2 i)).smul continuous_const)
    have hderiv := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
      (F := fun p q ↦ taylorPoly d n f q p)
      (Filter.univ_mem : Set.univ ∈ 𝓝 p₀) hI_comp hI_meas hI_comp.measure_lt_top.ne Subset.rfl
      (continuous_taylorPoly_uncurry hf).continuousOn
      (fun q _ ↦ ((contDiff_taylorPoly d n f q).differentiable (by simp)).differentiableOn)
      hF₃.continuousOn (x₀ := p₀)
    rw [show (fun p ↦ ∫ q in I, taylorPoly d n f q p) =
        fun p ↦ ∫ u in boxInterval w k, ∫ v in boxCube w m, taylorPoly d n f (u, v) p from
      funext fun p ↦ hprod (continuous_taylorPoly_center hf p)] at hderiv
    refine hderiv.congr_fderiv ?_
    simp_rw [fderiv_taylorPoly_eq hf, ite_eq_right hn]
    rw [integral_add ((hint (continuous_taylorPoly_center hf1 p₀)).smul_const _)
      (integrable_finsetSum Finset.univ fun i _ ↦
        (hint (continuous_taylorPoly_center (hf2 i) p₀)).smul_const _),
      _root_.integral_smul_const, hprod (continuous_taylorPoly_center hf1 p₀),
      integral_finsetSum Finset.univ fun i _ ↦
        (hint (continuous_taylorPoly_center (hf2 i) p₀)).smul_const _]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [_root_.integral_smul_const, hprod (continuous_taylorPoly_center (hf2 i) p₀)])

end BoxIntegralCalculus

section CompactUniformConvergence

private lemma tendsto_sum_latticeCube_of_summable {d : ℕ} {f : Lat d → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ km ∈ latticeCube d N, f km) Filter.atTop
      (𝓝 (∑' km : Lat d, f km)) := by
  refine hf.hasSum.comp (Filter.tendsto_atTop_atTop.2 fun S ↦ ?_)
  refine ⟨S.sup (fun km ↦ max km.1.natAbs (Finset.univ.sup fun i ↦ (km.2 i).natAbs)),
    fun N hN km hkm ↦ ?_⟩
  have hle : max km.1.natAbs (Finset.univ.sup fun i ↦ (km.2 i).natAbs) ≤ N :=
    (Finset.le_sup hkm).trans hN
  refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Fintype.mem_piFinset.2 fun i ↦
    Finset.mem_Icc.2 ?_⟩
  · have hk : km.1.natAbs ≤ N := (le_max_left _ _).trans hle
    rcases Int.natAbs_eq km.1 with h | h <;> omega
  · have hi : (km.2 i).natAbs ≤ N :=
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)).trans hle
    rcases Int.natAbs_eq (km.2 i) with h | h <;> omega

private lemma integral_one_sub_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = 1 / (m + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ m) 1, sub_self, sub_zero,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_div]

private lemma abs_taylorPoly_sub_self_le_of_contDiff_top {d n : ℕ} {f : Pt d → ℝ}
    (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    (u x : Pt d) :
    |taylorPoly d n f u x - f x| ≤
      ∑ lj ∈ topPairs d n, (1 / ((Nat.factorial lj.1 : ℝ) * (multiFact lj.2 : ℝ))) *
        (2 * supNorm (mixedPartial lj.1 lj.2 f)) * |x.1 - u.1| ^ lj.1 *
        multiPow (fun i ↦ |x.2 i - u.2 i|) lj.2 := by
  cases n with
  | zero =>
    have htp : topPairs d 0 = {(0, 0)} := by
      ext ⟨l, j⟩; simp only [mem_topPairs, Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨by omega, funext fun i ↦
        Nat.eq_zero_of_le_zero ((le_multiAbs j i).trans (by omega))⟩, fun h ↦ by simp [h.1, h.2]⟩
    have h0 := (hf_top 0 0 (by simp)).2; simp only [mixedPartial_zero] at h0
    rw [taylorPoly_zero, htp, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, multiFact_zero, mul_one, div_one,
      mixedPartial_zero, pow_zero, multiPow_zero_exp]
    exact (abs_sub _ _).trans ((add_le_add (abs_le_supNorm h0 u) (abs_le_supNorm h0 x)).trans_eq
      (by ring))
  | succ m =>
    rw [taylor_integral_top_eq (Nat.succ_pos m) hf_cd u x, Finset.sum_filter, Finset.sum_product]
    dsimp only
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    split_ifs with hlj
    · let H (t : ℝ) := mixedPartial l j f u - mixedPartial l j f (u + t • (x - u))
      have hH_cont : Continuous H := continuous_const.sub ((contDiff_zero.1
        (mixedPartial_contDiff (m := 0) l j hf_cd (by norm_cast; omega))).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ |(1 - t) ^ m * H t|) volume 0 1 :=
        ((continuous_const.sub continuous_id).pow m |>.mul hH_cont).abs.intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ (1 - t) ^ m * (2 * supNorm (mixedPartial l j f))) volume 0 1 :=
        ((continuous_const.sub continuous_id).pow m |>.mul
          continuous_const).intervalIntegrable 0 1
      have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |H t| ≤ 2 * supNorm (mixedPartial l j f) := fun t _ ↦
        (abs_sub _ _).trans ((add_le_add (abs_le_supNorm (hf_top l j hlj).2 u)
          (abs_le_supNorm (hf_top l j hlj).2 (u + t • (x - u)))).trans_eq (by ring))
      have hb : |((m + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m + 1 - 1) * H t| ≤
          2 * supNorm (mixedPartial l j f) := by
        simp only [Nat.succ_sub_one, Nat.cast_succ]; rw [abs_mul, abs_of_nonneg (by positivity)]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        refine (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs
          zero_le_one).trans ((intervalIntegral.integral_mono_on zero_le_one hint1 hint2
            fun t ht ↦ by
              have h1t : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.2 ht.2) m
              rw [abs_mul, abs_of_nonneg h1t]; exact mul_le_mul_of_nonneg_left (hbd t ht) h1t
          ).trans_eq (by rw [intervalIntegral.integral_mul_const, integral_one_sub_pow])))
          (by positivity)).trans_eq (by field_simp)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))), abs_pow, abs_multiPow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))
        (multiPow_nonneg (fun _ ↦ abs_nonneg _) j)
    · simp

private lemma w_pow_mul_double_boxIntegral_pow_le {d : ℕ} {w : ℝ} (hw : 0 < w)
    (l : ℕ) (j : Fin d → ℕ) (p : Pt d) (km : Lat d) :
    w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j) ≤
      ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
        (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1) := by
  have hfac : (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) =
      (∫ u in boxInterval w km.1, |p.1 - u| ^ l) *
        ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j := by
    simp_rw [integral_const_mul, integral_mul_const]
  rw [hfac, show w ^ (d + 1) * ((∫ u in boxInterval w km.1, |p.1 - u| ^ l) *
      ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j) =
      (w * ∫ u in boxInterval w km.1, |p.1 - u| ^ l) *
        (w ^ d * ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j) by
      rw [pow_succ]; ring]
  have h20 : 0 ≤ w ^ d * ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j :=
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_boxCube w km.2)
      fun _ _ ↦ multiPow_nonneg (fun _ ↦ abs_nonneg _) j)
  refine (mul_le_mul (w_mul_integral_abs_sub_pow_le hw l p.1 km.1)
    (wd_mul_integral_multiPow_abs_le hw j p.2 km.2) h20 (by positivity)).trans_eq ?_
  have hz : (2 : ℝ) ^ ((l : ℤ) - 1) * (2 : ℝ) ^ ((multiAbs j : ℤ) - d) =
      (2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  rw [pow_add, ← hz]; ring

private lemma kantorovichTerm_eq_sub_self_add {d n : ℕ} {w : ℝ} (hw : 0 < w)
    (g : ℝ → ℝ) (h : Fin d → ℝ → ℝ) {f : Pt d → ℝ} (hf : ContDiff ℝ n f)
    (p : Pt d) (km : Lat d) :
    kantorovichTerm d n w g h f p km =
      g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p)) +
      f p * (g (w * p.1 - km.1) * ∏ i : Fin d, h i (w * p.2 i - km.2 i)) := by
  rw [kantorovichTerm_def, double_boxIntegral_sub w km.1 km.2
    (continuous_taylorPoly_center hf p).continuousOn continuous_const.continuousOn,
    mul_sub, w_pow_mul_double_boxIntegral_const hw km.1 km.2 (f p)]
  ring

private lemma abs_kantorovichTerm_le_dom {d n : ℕ} {w : ℝ} (hw : 0 < w)
    (g : ℝ → ℝ) (h : Fin d → ℝ → ℝ) {f : Pt d → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    (p : Pt d) (km : Lat d) :
    |kantorovichTerm d n w g h f p km| ≤
      (∑ lj ∈ topPairs d n,
        ((1 / ((Nat.factorial lj.1 : ℝ) * (multiFact lj.2 : ℝ))) *
          (2 * supNorm (mixedPartial lj.1 lj.2 f)) *
          ((2 : ℝ) ^ ((lj.1 + multiAbs lj.2 : ℤ) - (d + 1)) / w ^ (lj.1 + multiAbs lj.2))) *
          ((|g (w * p.1 - km.1)| * (|w * p.1 - km.1| ^ lj.1 + 1)) * ∏ i : Fin d,
            (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ (lj.2 i) + 1)))) +
      |f p| * ((|g (w * p.1 - km.1)| * (|w * p.1 - km.1| ^ 0 + 1)) *
        ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ 0 + 1))) := by
  let c (lj : ℕ × (Fin d → ℕ)) := (1 / ((Nat.factorial lj.1 : ℝ) * (multiFact lj.2 : ℝ))) *
    (2 * supNorm (mixedPartial lj.1 lj.2 f))
  let term (lj : ℕ × (Fin d → ℕ)) (q : Pt d) :=
    c lj * (|p.1 - q.1| ^ lj.1 * multiPow (fun i ↦ |p.2 i - q.2 i|) lj.2)
  have hcont_term (lj : ℕ × (Fin d → ℕ)) : Continuous (term lj) :=
    continuous_const.mul (((continuous_const.sub continuous_fst).abs.pow lj.1).mul
      (continuous_finsetProd _ fun i _ ↦
        ((continuous_const.sub ((EuclideanSpace.proj i).continuous.comp continuous_snd)).abs.pow
          (lj.2 i))))
  have hint := integral_boxCube_mono_abs w km.1 km.2
    ((continuous_taylorPoly_center hf_cd p).sub continuous_const).continuousOn
    (continuous_finsetSum _ fun lj _ ↦ hcont_term lj).continuousOn fun u _ v _ ↦
      (abs_taylorPoly_sub_self_le_of_contDiff_top hf_cd hf_top (u, v) p).trans_eq
        (Finset.sum_congr rfl fun lj _ ↦ by dsimp [term, c]; ring)
  let Kg := |g (w * p.1 - km.1)|; let Kh := ∏ i : Fin d, |h i (w * p.2 i - km.2 i)|
  have hK0 : 0 ≤ Kg * Kh := mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hrem : |g (w * p.1 - km.1) * (∏ i : Fin d, h i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p))| ≤
      ∑ lj ∈ topPairs d n,
        (c lj * ((2 : ℝ) ^ ((lj.1 + multiAbs lj.2 : ℤ) - (d + 1)) /
            w ^ (lj.1 + multiAbs lj.2))) *
          ((Kg * (|w * p.1 - km.1| ^ lj.1 + 1)) * ∏ i : Fin d,
            (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ (lj.2 i) + 1))) := by
    refine le_trans (b := (Kg * Kh) * (w ^ (d + 1) * ∫ u in boxInterval w km.1,
        ∫ v in boxCube w km.2, ∑ lj ∈ topPairs d n, term lj (u, v))) ?_ ?_
    · rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ (d + 1))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity)) hK0
    · rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun lj _ ↦ (hcont_term lj).continuousOn,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun lj _ ↦ ?_; dsimp only [term]
      have hc0 : 0 ≤ c lj :=
        mul_nonneg (by positivity) (mul_nonneg zero_le_two (supNorm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left
        (w_pow_mul_double_boxIntegral_pow_le hw lj.1 lj.2 p km) (mul_nonneg hK0 hc0)
      refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
      · simp_rw [integral_const_mul]; ring
      · rw [Finset.prod_mul_distrib]; ring
  have hker : |f p * (g (w * p.1 - km.1) * ∏ i : Fin d, h i (w * p.2 i - km.2 i))| ≤
      |f p| * ((Kg * (|w * p.1 - km.1| ^ 0 + 1)) *
        ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ 0 + 1))) := by
    rw [abs_mul, abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left (mul_le_mul
      (by simp only [pow_zero]; linarith [abs_nonneg (g (w * p.1 - km.1))])
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
        by simp only [pow_zero]; linarith [abs_nonneg (h i (w * p.2 i - km.2 i))])
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)) (abs_nonneg _)
  rw [kantorovichTerm_eq_sub_self_add hw g h hf_cd p km]
  exact (abs_add_le _ _).trans (add_le_add hrem hker)

/-- Summability of `kantorovichTerm` under `ContDiff ℝ n f` and boundedness of order-`n` mixed
partial derivatives. -/
theorem summable_kantorovichTerm_of_contDiff_top {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦ kantorovichTerm d n w g h f p km := by
  have hterm : ∀ {l : ℕ} {j : Fin d → ℕ}, l + multiAbs j ≤ n → Summable fun km : Lat d ↦
      (|g (w * p.1 - km.1)| * (|w * p.1 - km.1| ^ l + 1)) *
        ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ (j i) + 1)) := by
    intro l j hlj
    convert summable_prod_kernel_abs hlj (fun r hr ↦ (hg.mono hr).eAbsMoment_lt_top)
      (fun i r hr ↦ ((hh i).mono hr).eAbsMoment_lt_top) w p.1 p.2 using 1
    ext km; rw [Finset.prod_mul_distrib]; ring
  refine .of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (abs_kantorovichTerm_le_dom hw g h hf_cd hf_top p) ?_)
  exact (summable_sum fun lj hlj ↦ (hterm (mem_topPairs.1 hlj).le).mul_left _).add
    ((hterm (l := 0) (j := 0) (by simp)).mul_left |f p|)

private lemma tendstoUniformlyOn_mul_of_bdd {α : Type*} {F G : ℕ → α → ℝ} {f g : α → ℝ}
    {s : Set α} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF : TendstoUniformlyOn F f Filter.atTop s) (hG : TendstoUniformlyOn G g Filter.atTop s)
    (hf : ∀ x ∈ s, |f x| ≤ M₁) (hg : ∀ x ∈ s, |g x| ≤ M₂) :
    TendstoUniformlyOn (fun N x ↦ F N x * G N x) (fun x ↦ f x * g x) Filter.atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢; intro ε hε
  filter_upwards [hF (min 1 (ε / (3 * (M₂ + 1)))) (lt_min one_pos (div_pos hε (by positivity))),
    hG (min (ε / 3) (ε / (3 * (M₁ + 1)))) (lt_min (div_pos hε three_pos)
      (div_pos hε (by positivity)))] with N h1 h2 x hx
  have hd1 := h1 x hx; rw [Real.dist_eq, abs_sub_comm] at hd1
  have hd2 := h2 x hx; rw [Real.dist_eq, abs_sub_comm] at hd2
  have t1 : |(F N x - f x) * (G N x - g x)| < ε / 3 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _)
      (hd1.le.trans (min_le_left _ _))).trans_lt (hd2.trans_le (min_le_left _ _))
  have t2 : |(F N x - f x) * g x| < ε / 3 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ((hg x hx).trans (by linarith))
      (abs_nonneg _)).trans_lt ((mul_lt_mul_of_pos_right (hd1.trans_le (min_le_right _ _))
        (by positivity : 0 < M₂ + 1)).trans_eq (by field_simp))
  have t3 : |f x * (G N x - g x)| < ε / 3 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ((hf x hx).trans (by linarith))
      (abs_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left (hd2.trans_le (min_le_right _ _))
        (by positivity : 0 < M₁ + 1)).trans_eq (by field_simp))
  rw [Real.dist_eq, show f x * g x - F N x * G N x =
      -((F N x - f x) * (G N x - g x) + (F N x - f x) * g x + f x * (G N x - g x)) by ring,
    abs_neg]
  have htri := abs_add_le ((F N x - f x) * (G N x - g x) + (F N x - f x) * g x)
    (f x * (G N x - g x))
  linarith [htri, abs_add_le ((F N x - f x) * (G N x - g x)) ((F N x - f x) * g x)]

private lemma tendstoUniformlyOn_finsetProd_of_bdd {α ι : Type*} (S : Finset ι)
    {G : ι → ℕ → α → ℝ} {g : ι → α → ℝ} {s : Set α} {M : ι → ℝ} (hM : ∀ i ∈ S, 0 ≤ M i)
    (hG : ∀ i ∈ S, TendstoUniformlyOn (G i) (g i) Filter.atTop s)
    (hg : ∀ i ∈ S, ∀ x ∈ s, |g i x| ≤ M i) :
    TendstoUniformlyOn (fun N x ↦ ∏ i ∈ S, G i N x) (fun x ↦ ∏ i ∈ S, g i x) Filter.atTop s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (tendsto_const_nhds (x := (1 : ℝ))).tendstoUniformlyOn_const s
  | insert i S hi ih =>
    simp_rw [Finset.prod_insert hi]
    refine tendstoUniformlyOn_mul_of_bdd (hM i (Finset.mem_insert_self i S))
      (Finset.prod_nonneg fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))
      (hG i (Finset.mem_insert_self i S))
      (ih (fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hG j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))
      (hg i (Finset.mem_insert_self i S)) fun x hx ↦ ?_
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦
      hg j (Finset.mem_insert_of_mem hj) x hx

private lemma tendstoUniformlyOn_finsetSum {α ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) {F : ι → ℕ → α → E} {f : ι → α → E} {s : Set α}
    (hF : ∀ i ∈ S, TendstoUniformlyOn (F i) (f i) Filter.atTop s) :
    TendstoUniformlyOn (fun N x ↦ ∑ i ∈ S, F i N x) (fun x ↦ ∑ i ∈ S, f i x) Filter.atTop s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (tendsto_const_nhds (x := (0 : E))).tendstoUniformlyOn_const s
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i S)).fun_add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma tendstoUniformlyOn_1D_kernel_add_one {α : Type*} [TopologicalSpace α] {n r : ℕ}
    (hr : r ≤ n) {χ : ℝ → ℝ} (hχ : HasMomentSeries χ n) {φmap : α → ℝ} (hφmap : Continuous φmap)
    {K : Set α} (hK : IsCompact K) :
    TendstoUniformlyOn
        (fun (N : ℕ) p ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, |χ (φmap p - k)| * (|φmap p - k| ^ r + 1))
        (fun p ↦ ∑' k : ℤ, |χ (φmap p - k)| * (|φmap p - k| ^ r + 1)) Filter.atTop K ∧
      (∀ u : ℝ, |∑' k : ℤ, |χ (u - k)| * (|u - k| ^ r + 1)| ≤ absMoment χ r + absMoment χ 0) ∧
      (∀ u : ℝ, Summable fun k : ℤ ↦ |χ (u - k)| * (|u - k| ^ r + 1)) := by
  have hsum (u : ℝ) : Summable fun k : ℤ ↦ |χ (u - k)| * (|u - k| ^ r + 1) := by
    convert ((hχ.mono hr).1 u).add ((hχ.mono (Nat.zero_le n)).1 u) using 1
    ext k; simp only [pow_zero, one_mul]; ring
  refine ⟨?_, fun u ↦ ?_, hsum⟩
  · have h_r := (((hχ.mono hr).2.1 (φmap '' K) (hK.image hφmap)).comp φmap).mono
      (Set.subset_preimage_image φmap K)
    have h_0 := (((hχ.mono (Nat.zero_le n)).2.1 (φmap '' K) (hK.image hφmap)).comp φmap).mono
      (Set.subset_preimage_image φmap K)
    refine ((h_r.fun_add h_0).congr (Eventually.of_forall fun N p _ ↦ ?_)).congr_right
      fun p _ ↦ ?_
    · dsimp only [Function.comp_apply]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [pow_zero, one_mul]; ring
    · dsimp only [Function.comp_apply]
      rw [← ((hχ.mono hr).1 (φmap p)).tsum_add ((hχ.mono (Nat.zero_le n)).1 (φmap p))]
      exact tsum_congr fun k ↦ by simp only [pow_zero, one_mul]; ring
  · rw [abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity), show
      (fun k : ℤ ↦ |χ (u - k)| * (|u - k| ^ r + 1)) =
        fun k : ℤ ↦ |u - k| ^ r * |χ (u - k)| + |u - k| ^ 0 * |χ (u - k)| from
        funext fun k ↦ by simp only [pow_zero, one_mul]; ring,
      ((hχ.mono hr).1 u).tsum_add ((hχ.mono (Nat.zero_le n)).1 u)]
    exact add_le_add (tsum_abs_le_absMoment_of_eAbsMoment_lt_top (hχ.mono hr).eAbsMoment_lt_top u)
      (tsum_abs_le_absMoment_of_eAbsMoment_lt_top (hχ.mono (Nat.zero_le n)).eAbsMoment_lt_top u)

private lemma tendstoUniformlyOn_latticeCube_kernel_prod {d n l : ℕ} {j : Fin d → ℕ}
    (hl : l ≤ n) (hj : ∀ i, j i ≤ n) {w : ℝ} {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg : HasMomentSeries g n) (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    {K : Set (Pt d)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : Pt d) ↦ ∑ km ∈ latticeCube d N,
        (|g (w * p.1 - km.1)| * (|w * p.1 - km.1| ^ l + 1)) *
          ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ (j i) + 1)))
      (fun p ↦ ∑' km : Lat d, (|g (w * p.1 - km.1)| * (|w * p.1 - km.1| ^ l + 1)) *
        ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ (j i) + 1)))
      Filter.atTop K := by
  have hg1 := tendstoUniformlyOn_1D_kernel_add_one hl hg
    (φmap := fun p : Pt d ↦ w * p.1) (continuous_const.mul continuous_fst) hK
  have hh1 (i : Fin d) := tendstoUniformlyOn_1D_kernel_add_one (hj i) (hh i)
    (φmap := fun p : Pt d ↦ w * p.2 i)
    (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_snd)) hK
  have hunif_prod := tendstoUniformlyOn_finsetProd_of_bdd Finset.univ
    (M := fun i ↦ absMoment (h i) (j i) + absMoment (h i) 0)
    (fun i _ ↦ add_nonneg (absMoment_nonneg _ _) (absMoment_nonneg _ _))
    (fun i _ ↦ (hh1 i).1) (fun i _ p _ ↦ (hh1 i).2.1 (w * p.2 i))
  have hunif_all := tendstoUniformlyOn_mul_of_bdd
    (add_nonneg (absMoment_nonneg _ _) (absMoment_nonneg _ _))
    (Finset.prod_nonneg fun i _ ↦ add_nonneg (absMoment_nonneg _ _) (absMoment_nonneg _ _))
    hg1.1 hunif_prod (fun p _ ↦ hg1.2.1 (w * p.1)) fun p _ ↦ by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ (hh1 i).2.1 (w * p.2 i)
  refine (hunif_all.congr (Eventually.of_forall fun N p _ ↦ ?_)).congr_right fun p _ ↦ ?_
  · rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]; congr 1
    exact (Finset.sum_prod_piFinset (Finset.Icc (-(N : ℤ)) N)
      fun i r ↦ |h i (w * p.2 i - r)| * (|w * p.2 i - r| ^ (j i) + 1)).symm
  · have hs_g : Summable fun k : ℤ ↦ ‖|g (w * p.1 - k)| * (|w * p.1 - k| ^ l + 1)‖ := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ |g (w * p.1 - _)| * (|w * p.1 - _| ^ l + 1))] using hg1.2.2 (w * p.1)
    have hs_h_coord (i : Fin d) : Summable fun r : ℤ ↦
        |(|h i (w * p.2 i - r)| * (|w * p.2 i - r| ^ (j i) + 1))| := by
      simpa only [abs_of_nonneg (by positivity :
        0 ≤ |h i (w * p.2 i - _)| * (|w * p.2 i - _| ^ (j i) + 1))] using (hh1 i).2.2 (w * p.2 i)
    have hs_h : Summable fun m : Fin d → ℤ ↦
        ‖∏ i : Fin d, (|h i (w * p.2 i - m i)| * (|w * p.2 i - m i| ^ (j i) + 1))‖ := by
      simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod hs_h_coord
    rw [← tsum_mul_tsum_of_summable_norm hs_g hs_h, tsum_pi_fintype_prod hs_h_coord]

private lemma tendstoUniformlyOn_of_dominated_latticeCube {d : ℕ}
    {T D : Pt d → Lat d → ℝ} {K : Set (Pt d)}
    (hdom : ∀ p ∈ K, ∀ km, |T p km| ≤ D p km) (hsum : ∀ p ∈ K, Summable (D p))
    (hD : TendstoUniformlyOn (fun (N : ℕ) p ↦ ∑ km ∈ latticeCube d N, D p km)
      (fun p ↦ ∑' km : Lat d, D p km) Filter.atTop K) :
    TendstoUniformlyOn (fun (N : ℕ) p ↦ ∑ km ∈ latticeCube d N, T p km)
      (fun p ↦ ∑' km : Lat d, T p km) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hD ⊢; intro ε hε
  refine (hD ε hε).mono fun N hN p hp ↦ ?_
  have hTp : Summable (T p) :=
    .of_abs ((hsum p hp).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hdom p hp))
  have hcompl (F : Lat d → ℝ) (hF : Summable F) :
      (∑' km : Lat d, F km) - ∑ km ∈ latticeCube d N, F km =
        ∑' km : Lat d, if km ∉ latticeCube d N then F km else 0 := by
    rw [← hF.sum_add_tsum_compl (s := latticeCube d N), add_sub_cancel_left,
      tsum_subtype (↑(latticeCube d N) : Set (Lat d))ᶜ F]
    congr 1; ext km; simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe]
  have hD_nn (km) : 0 ≤ D p km := (abs_nonneg _).trans (hdom p hp km)
  have hD_sub : Summable fun km ↦ if km ∉ latticeCube d N then D p km else 0 :=
    (hsum p hp).of_nonneg_of_le (fun km ↦ by split_ifs <;> simp [hD_nn km])
      fun km ↦ by split_ifs <;> simp [hD_nn km]
  have hT_norm : Summable fun km ↦ ‖if km ∉ latticeCube d N then T p km else 0‖ :=
    hD_sub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun km ↦ by split_ifs <;> simp [hdom p hp km]
  have hle : |(∑' km, T p km) - ∑ km ∈ latticeCube d N, T p km| ≤
      (∑' km, D p km) - ∑ km ∈ latticeCube d N, D p km := by
    rw [hcompl (T p) hTp, hcompl (D p) (hsum p hp), ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hT_norm).trans (hT_norm.tsum_le_tsum (fun km ↦ ?_) hD_sub)
    split_ifs <;> simp [hdom p hp km]
  have hNp := hN p hp
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((hsum p hp).sum_le_tsum _ fun _ _ ↦ hD_nn _))]
    at hNp
  rw [Real.dist_eq]; exact hle.trans_lt hNp

private lemma tendstoUniformlyOn_kantorovichHermiteOp {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n) {f : Pt d → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    {K : Set (Pt d)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (N : ℕ) p ↦ ∑ km ∈ latticeCube d N, kantorovichTerm d n w g h f p km)
      (kantorovichHermiteOp d n w g h f) Filter.atTop K := by
  obtain ⟨M_f, _, hM_f⟩ : ∃ M_f ≥ 0, ∀ p ∈ K, |f p| ≤ M_f := by
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, le_rfl, fun _ ↦ False.elim⟩
    · obtain ⟨M, hM⟩ := hK.bddAbove_image hf_cd.continuous.abs.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun p hp ↦ (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
  let A (l : ℕ) (j : Fin d → ℕ) (p : Pt d) (km : Lat d) :=
    (|g (w * p.1 - km.1)| * (|w * p.1 - km.1| ^ l + 1)) *
      ∏ i : Fin d, (|h i (w * p.2 i - km.2 i)| * (|w * p.2 i - km.2 i| ^ (j i) + 1))
  let c (lj : ℕ × (Fin d → ℕ)) := (1 / ((Nat.factorial lj.1 : ℝ) * (multiFact lj.2 : ℝ))) *
    (2 * supNorm (mixedPartial lj.1 lj.2 f)) *
    ((2 : ℝ) ^ ((lj.1 + multiAbs lj.2 : ℤ) - (d + 1)) / w ^ (lj.1 + multiAbs lj.2))
  let D p km := (∑ lj ∈ topPairs d n, c lj * A lj.1 lj.2 p km) + M_f * A 0 0 p km
  have hdom : ∀ p ∈ K, ∀ km, |kantorovichTerm d n w g h f p km| ≤ D p km := fun p hp km ↦
    (abs_kantorovichTerm_le_dom hw g h hf_cd hf_top p km).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hM_f p hp)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))))
  have hsum_A {l : ℕ} {j : Fin d → ℕ} (hlj : l + multiAbs j ≤ n) (p : Pt d) :
      Summable (A l j p) := by
    convert summable_prod_kernel_abs hlj (fun r hr ↦ (hg.mono hr).eAbsMoment_lt_top)
      (fun i r hr ↦ ((hh i).mono hr).eAbsMoment_lt_top) w p.1 p.2 using 1
    ext km; dsimp [A]; rw [Finset.prod_mul_distrib]; ring
  have hsum_D p : Summable (D p) :=
    (summable_sum fun lj hlj ↦ (hsum_A (mem_topPairs.1 hlj).le p).mul_left _).add
      ((hsum_A (l := 0) (j := 0) (by simp) p).mul_left M_f)
  have hD_unif : TendstoUniformlyOn (fun (N : ℕ) p ↦ ∑ km ∈ latticeCube d N, D p km)
      (fun p ↦ ∑' km : Lat d, D p km) Filter.atTop K := by
    have heqN (N : ℕ) p : (∑ km ∈ latticeCube d N, D p km) =
        (∑ lj ∈ topPairs d n, c lj * ∑ km ∈ latticeCube d N, A lj.1 lj.2 p km) +
        M_f * ∑ km ∈ latticeCube d N, A 0 0 p km := by
      dsimp only [D]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      exact congrArg (· + _) (Finset.sum_congr rfl fun lj _ ↦ by rw [Finset.mul_sum])
    have heqT p : (∑' km : Lat d, D p km) =
        (∑ lj ∈ topPairs d n, c lj * ∑' km : Lat d, A lj.1 lj.2 p km) +
        M_f * ∑' km : Lat d, A 0 0 p km := by
      have h1 := summable_sum fun lj hlj ↦ (hsum_A (mem_topPairs.1 hlj).le p).mul_left (c lj)
      dsimp only [D]; rw [h1.tsum_add ((hsum_A (l := 0) (j := 0) (by simp) p).mul_left M_f),
        tsum_mul_left, Summable.tsum_finsetSum fun lj hlj ↦
          (hsum_A (mem_topPairs.1 hlj).le p).mul_left _]
      exact congrArg (· + _) (Finset.sum_congr rfl fun lj _ ↦ tsum_mul_left)
    simp_rw [heqN, heqT]
    refine TendstoUniformlyOn.fun_add
      (tendstoUniformlyOn_finsetSum _ fun lj hlj ↦
        (uniformContinuous_mul_left' (c lj)).comp_tendstoUniformlyOn
          (tendstoUniformlyOn_latticeCube_kernel_prod (by have := mem_topPairs.1 hlj; omega)
            (fun i ↦ (le_multiAbs lj.2 i).trans (by have := mem_topPairs.1 hlj; omega))
            hg hh hK))
      ((uniformContinuous_mul_left' M_f).comp_tendstoUniformlyOn
        (tendstoUniformlyOn_latticeCube_kernel_prod (Nat.zero_le n) (fun _ ↦ Nat.zero_le n)
          hg hh hK))
  exact (tendstoUniformlyOn_of_dominated_latticeCube hdom (fun p _ ↦ hsum_D p)
    hD_unif).congr_right fun p _ ↦ (kantorovichHermiteOp_def d n w g h f p).symm

/-- Continuity of `kantorovichHermiteOp d n w g h f` when `g, h_i` are continuous kernels with
order-`n` moment series and `f` is `C^n` with bounded continuous top-order mixed partials. -/
theorem continuous_kantorovichHermiteOp {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : HasMomentSeries g n)
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    (hg_cont : Continuous g) (hh_cont : ∀ i : Fin d, Continuous (h i))
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f)) :
    Continuous (kantorovichHermiteOp d n w g h f) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  have hpart (N : ℕ) : Continuous fun p ↦
      ∑ km ∈ latticeCube d N, kantorovichTerm d n w g h f p km := by
    refine continuous_finsetSum _ fun km _ ↦ ?_; simp_rw [kantorovichTerm_def]
    refine ((hg_cont.comp ((continuous_const.mul continuous_fst).sub continuous_const)).mul
      (continuous_finsetProd Finset.univ fun i _ ↦ (hh_cont i).comp
        ((continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_snd)).sub
          continuous_const))).mul (continuous_const.mul (continuous_iff_continuousAt.2 fun p ↦
        (hasFDerivAt_boxIntegral_taylorPoly w hf_cd km.1 km.2 p).continuousAt))
  exact ((tendstoUniformlyOn_kantorovichHermiteOp hw hg hh hf_cd hf_top
    (isCompact_closedBall p₀ 1)).continuousOn
      (Frequently.of_forall fun N ↦ (hpart N).continuousOn)).continuousAt
      (Metric.closedBall_mem_nhds p₀ one_pos)

end CompactUniformConvergence

section FirstDerivative

private lemma hasFDerivAt_kantorovichTerm {d n : ℕ} (w : ℝ) {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ}
    (hg_diff : Differentiable ℝ g) (hh_diff : ∀ i : Fin d, Differentiable ℝ (h i))
    {f : Pt d → ℝ} (hf_cd : ContDiff ℝ n f) (km : Lat d) (p : Pt d) :
    HasFDerivAt (fun z ↦ kantorovichTerm d n w g h f z km)
      ((w * kantorovichTerm d n w (deriv g) h f p km + if n = 0 then 0 else
          kantorovichTerm d (n - 1) w g h (mixedPartial 1 0 f) p km) • dirFst d +
        ∑ i : Fin d, (w * kantorovichTerm d n w g (Function.update h i (deriv (h i))) f p km +
          if n = 0 then 0 else
            kantorovichTerm d (n - 1) w g h (mixedPartial 0 (Pi.single i 1) f) p km) •
          dirSnd d i)
      p := by
  let A (z : Pt d) := g (w * z.1 - km.1)
  let B (z : Pt d) := ∏ i : Fin d, h i (w * z.2 i - km.2 i)
  let I (z : Pt d) := ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, taylorPoly d n f (u, v) z
  let C (z : Pt d) := w ^ (d + 1) * I z
  let dA := w * deriv g (w * p.1 - km.1)
  let dB (i : Fin d) := w * ∏ j : Fin d, Function.update h i (deriv (h i)) j (w * p.2 j - km.2 j)
  let Ifst := if n = 0 then 0 else ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
    taylorPoly d (n - 1) (mixedPartial 1 0 f) (u, v) p
  let Isnd (i : Fin d) := if n = 0 then 0 else
    ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
      taylorPoly d (n - 1) (mixedPartial 0 (Pi.single i 1) f) (u, v) p
  have hA : HasFDerivAt A (dA • dirFst d) p :=
    ((hg_diff (w * p.1 - km.1)).hasDerivAt.comp_hasFDerivAt p
      (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
        (F := EuclideanSpace ℝ (Fin d))).const_mul w).sub_const _)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [dA, dirFst]; ring)
  have hB_coord (i : Fin d) : HasFDerivAt (fun z : Pt d ↦ h i (w * z.2 i - km.2 i))
      ((w * deriv (h i) (w * p.2 i - km.2 i)) • dirSnd d i) p :=
    (((hh_diff i) (w * p.2 i - km.2 i)).hasDerivAt.comp_hasFDerivAt p
      ((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp p
        hasFDerivAt_snd).const_mul w).sub_const _)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [dirSnd]; ring)
  have hB : HasFDerivAt B (∑ i : Fin d, dB i • dirSnd d i) p := by
    refine (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦ hB_coord i).congr_fderiv ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]; congr 1; dsimp only [dB]
    have hprod : (∏ j ∈ Finset.univ.erase i, h j (w * p.2 j - km.2 j)) =
        ∏ j ∈ Finset.univ.erase i, Function.update h i (deriv (h i)) j (w * p.2 j - km.2 j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, hprod]
    ring
  have hC : HasFDerivAt C
      (w ^ (d + 1) • (Ifst • dirFst d + ∑ i : Fin d, Isnd i • dirSnd d i)) p :=
    (hasFDerivAt_boxIntegral_taylorPoly w hf_cd km.1 km.2 p).const_mul (w ^ (d + 1))
  rw [show (fun z ↦ kantorovichTerm d n w g h f z km) = fun z ↦ (A z * B z) * C z from
    funext fun z ↦ by simp only [kantorovichTerm_def, A, B, C, I]]
  refine ((hA.mul hB).mul hC).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Pi.mul_apply,
    dirFst, dirSnd, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', PiLp.proj_apply]
  have hid_fst : A p * B p * (w ^ (d + 1) * Ifst) =
      if n = 0 then 0 else kantorovichTerm d (n - 1) w g h (mixedPartial 1 0 f) p km := by
    by_cases hn : n = 0 <;> simp [hn, Ifst, kantorovichTerm_def, A, B]
  have hid_snd (i : Fin d) : A p * B p * (w ^ (d + 1) * Isnd i) = if n = 0 then 0 else
      kantorovichTerm d (n - 1) w g h (mixedPartial 0 (Pi.single i 1) f) p km := by
    by_cases hn : n = 0 <;> simp [hn, Isnd, kantorovichTerm_def, A, B]
  have hid_ker_fst : C p * (B p * dA) = w * kantorovichTerm d n w (deriv g) h f p km := by
    simp only [kantorovichTerm_def, B, C, I, dA]; ring
  have hid_ker_snd (i : Fin d) : C p * (A p * dB i) =
      w * kantorovichTerm d n w g (Function.update h i (deriv (h i))) f p km := by
    simp only [kantorovichTerm_def, A, C, I, dB]; ring
  rw [← hid_fst, ← hid_ker_fst]; simp_rw [← hid_snd, ← hid_ker_snd]
  simp only [mul_add, Finset.mul_sum, ← mul_assoc]
  simp only [add_mul, Finset.sum_add_distrib]; ac_rfl

private lemma contDiff_mixedPartial_sub {d n : ℕ} {f : Pt d → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    {a : ℕ} {b : Fin d → ℕ} (hab : a + multiAbs b ≤ n) :
    ContDiff ℝ (n - (a + multiAbs b) : ℕ) (mixedPartial a b f) ∧
      ∀ l j, l + multiAbs j = n - (a + multiAbs b) →
        IsContinuousBounded (mixedPartial l j (mixedPartial a b f)) := by
  refine ⟨mixedPartial_contDiff a b hf_cd (by norm_cast; omega), fun l j hlj ↦ ?_⟩
  have hord : l + a + multiAbs (j + b) = n := by rw [multiAbs_add]; omega
  rw [← mixedPartial_add hf_cd (by exact_mod_cast hord.le)]; exact hf_top (l + a) (j + b) hord

private lemma hasMomentSeries_update_deriv {d n : ℕ} {h : Fin d → ℝ → ℝ}
    (hh : ∀ i : Fin d, HasMomentSeries (h i) n)
    (hdh : ∀ i : Fin d, HasMomentSeries (deriv (h i)) n) (i j : Fin d) :
    HasMomentSeries (Function.update h i (deriv (h i)) j) n := by
  rcases eq_or_ne j i with rfl | hj
  · simpa only [Function.update_self] using hdh j
  · simpa only [Function.update_of_ne hj] using hh j

/-- Fréchet differentiability of `kantorovichHermiteOp d n w φ ψ f` with explicit derivative
expressed via `deriv φ`, `deriv (ψ i)`, and order-`(n - 1)` mixed partial derivatives of `f`. -/
theorem hasFDerivAt_kantorovichHermiteOp {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ : HasMomentSeries φ n) (hdφ : HasMomentSeries (deriv φ) n)
    (hψ_diff : ∀ i : Fin d, Differentiable ℝ (ψ i))
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    (hdψ : ∀ i : Fin d, HasMomentSeries (deriv (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (kantorovichHermiteOp d n w φ ψ f)
      ((w * kantorovichHermiteOp d n w (deriv φ) ψ f p +
          if n = 0 then 0 else kantorovichHermiteOp d (n - 1) w φ ψ (mixedPartial 1 0 f) p) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        ∑ i : Fin d,
          (w * kantorovichHermiteOp d n w φ (Function.update ψ i (deriv (ψ i))) f p +
            if n = 0 then 0 else
              kantorovichHermiteOp d (n - 1) w φ ψ (mixedPartial 0 (Pi.single i 1) f) p) •
            ((EuclideanSpace.proj i).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))))
      p := by
  let S (N : ℕ) z := ∑ km ∈ latticeCube d N, kantorovichTerm d n w φ ψ f z km
  let DxN (N : ℕ) z := w * (∑ km ∈ latticeCube d N, kantorovichTerm d n w (deriv φ) ψ f z km) +
    if n = 0 then 0 else
      ∑ km ∈ latticeCube d N, kantorovichTerm d (n - 1) w φ ψ (mixedPartial 1 0 f) z km
  let DyN (i : Fin d) (N : ℕ) z :=
    w * (∑ km ∈ latticeCube d N,
      kantorovichTerm d n w φ (Function.update ψ i (deriv (ψ i))) f z km) +
      if n = 0 then 0 else
        ∑ km ∈ latticeCube d N,
          kantorovichTerm d (n - 1) w φ ψ (mixedPartial 0 (Pi.single i 1) f) z km
  let LN (N : ℕ) z := DxN N z • dirFst d + ∑ i : Fin d, DyN i N z • dirSnd d i
  let L z := (w * kantorovichHermiteOp d n w (deriv φ) ψ f z + if n = 0 then 0 else
      kantorovichHermiteOp d (n - 1) w φ ψ (mixedPartial 1 0 f) z) • dirFst d +
    ∑ i : Fin d, (w * kantorovichHermiteOp d n w φ (Function.update ψ i (deriv (ψ i))) f z +
      if n = 0 then 0 else
        kantorovichHermiteOp d (n - 1) w φ ψ (mixedPartial 0 (Pi.single i 1) f) z) • dirSnd d i
  have hK : IsCompact (Metric.closedBall p 1) := isCompact_closedBall p 1
  have hrem_unif {a : ℕ} {b : Fin d → ℕ} (hab : a + multiAbs b = 1) :
      TendstoUniformlyOn
        (fun (N : ℕ) z ↦ if n = 0 then 0 else
          ∑ km ∈ latticeCube d N, kantorovichTerm d (n - 1) w φ ψ (mixedPartial a b f) z km)
        (fun z ↦ if n = 0 then 0 else
          kantorovichHermiteOp d (n - 1) w φ ψ (mixedPartial a b f) z) Filter.atTop
        (Metric.closedBall p 1) := by
    by_cases hn : n = 0
    · simpa [hn] using (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const _
    · simp only [hn, ↓reduceIte]
      have hfab := contDiff_mixedPartial_sub hf_cd hf_top (a := a) (b := b) (by omega)
      rw [hab] at hfab
      exact tendstoUniformlyOn_kantorovichHermiteOp hw (hφ.mono (Nat.sub_le n 1))
        (fun j ↦ (hψ j).mono (Nat.sub_le n 1)) hfab.1 hfab.2 hK
  have hDx_unif := ((uniformContinuous_mul_left' w).comp_tendstoUniformlyOn
    (tendstoUniformlyOn_kantorovichHermiteOp hw hdφ hψ hf_cd hf_top hK)).fun_add
    (hrem_unif (a := 1) (b := 0) (by simp))
  have hDy_unif (i : Fin d) := ((uniformContinuous_mul_left' w).comp_tendstoUniformlyOn
    (tendstoUniformlyOn_kantorovichHermiteOp hw hφ (hasMomentSeries_update_deriv hψ hdψ i)
      hf_cd hf_top hK)).fun_add (hrem_unif (a := 0) (b := Pi.single i 1) (by simp))
  have hL_unif : TendstoUniformlyOn LN L Filter.atTop (Metric.ball p 1) :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (dirFst d)).uniformContinuous.comp_tendstoUniformlyOn
      hDx_unif |>.fun_add (tendstoUniformlyOn_finsetSum Finset.univ fun i _ ↦
        ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (dirSnd d i)).uniformContinuous.comp_tendstoUniformlyOn (hDy_unif i))).mono
      Metric.ball_subset_closedBall
  have hS_deriv (N : ℕ) (z : Pt d) (_ : z ∈ Metric.ball p 1) : HasFDerivAt (S N) (LN N z) z := by
    refine (HasFDerivAt.fun_sum (u := latticeCube d N) fun km _ ↦
      hasFDerivAt_kantorovichTerm w hφ_diff hψ_diff hf_cd km z).congr_fderiv ?_
    dsimp only [LN, DxN, DyN]; simp only [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·)
      (by rw [← Finset.sum_smul]; congr 1; by_cases hn : n = 0 <;>
        simp only [hn, ↓reduceIte, add_zero, Finset.sum_add_distrib, Finset.mul_sum])
      (by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_smul]; congr 1; by_cases hn : n = 0 <;>
            simp only [hn, ↓reduceIte, add_zero, Finset.sum_add_distrib, Finset.mul_sum])
  have hS_pt (z : Pt d) (_ : z ∈ Metric.ball p 1) :
      Tendsto (fun N : ℕ ↦ S N z) Filter.atTop (𝓝 (kantorovichHermiteOp d n w φ ψ f z)) := by
    rw [kantorovichHermiteOp_def]
    exact tendsto_sum_latticeCube_of_summable
      (summable_kantorovichTerm_of_contDiff_top hw hφ hψ hf_cd hf_top z)
  exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hL_unif hS_deriv hS_pt
    (Metric.mem_ball_self one_pos)

/-- Global differentiability of `kantorovichHermiteOp d n w φ ψ f`. -/
theorem differentiable_kantorovichHermiteOp {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ : HasMomentSeries φ n) (hdφ : HasMomentSeries (deriv φ) n)
    (hψ_diff : ∀ i : Fin d, Differentiable ℝ (ψ i))
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    (hdψ : ∀ i : Fin d, HasMomentSeries (deriv (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f)) :
    Differentiable ℝ (kantorovichHermiteOp d n w φ ψ f) := fun p ↦
  (hasFDerivAt_kantorovichHermiteOp hw hφ_diff hφ hdφ hψ_diff hψ hdψ hf_cd hf_top
    p).differentiableAt

/-- Directional derivative of `kantorovichHermiteOp d n w φ ψ f` along `(1, 0)`. -/
theorem fderiv_kantorovichHermiteOp_fst {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ : HasMomentSeries φ n) (hdφ : HasMomentSeries (deriv φ) n)
    (hψ_diff : ∀ i : Fin d, Differentiable ℝ (ψ i))
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    (hdψ : ∀ i : Fin d, HasMomentSeries (deriv (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (kantorovichHermiteOp d n w φ ψ f) p ((1 : ℝ), 0) =
      w * kantorovichHermiteOp d n w (deriv φ) ψ f p +
        if n = 0 then 0 else kantorovichHermiteOp d (n - 1) w φ ψ (mixedPartial 1 0 f) p := by
  rw [(hasFDerivAt_kantorovichHermiteOp hw hφ_diff hφ hdφ hψ_diff hψ hdψ hf_cd hf_top p).fderiv]
  simp

/-- Directional derivative of `kantorovichHermiteOp d n w φ ψ f` along `(0, e_i)`. -/
theorem fderiv_kantorovichHermiteOp_snd {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ : HasMomentSeries φ n) (hdφ : HasMomentSeries (deriv φ) n)
    (hψ_diff : ∀ i : Fin d, Differentiable ℝ (ψ i))
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    (hdψ : ∀ i : Fin d, HasMomentSeries (deriv (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cd : ContDiff ℝ n f)
    (hf_top : ∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f))
    (i : Fin d) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (kantorovichHermiteOp d n w φ ψ f) p (0, EuclideanSpace.single i 1) =
      w * kantorovichHermiteOp d n w φ (Function.update ψ i (deriv (ψ i))) f p +
        if n = 0 then 0 else
          kantorovichHermiteOp d (n - 1) w φ ψ (mixedPartial 0 (Pi.single i 1) f) p := by
  rw [(hasFDerivAt_kantorovichHermiteOp hw hφ_diff hφ hdφ hψ_diff hψ hdψ hf_cd hf_top p).fderiv]
  simp [PiLp.single_apply]

end FirstDerivative

section HigherRegularity

private lemma contDiff_iteratedDeriv_of_le {m k n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) (hmk : m + k ≤ n) : ContDiff ℝ m (iteratedDeriv k g) := by
  rw [iteratedDeriv_eq_iterate]; exact (hg.of_le (Nat.cast_le.2 hmk)).iterate_deriv' m k

private lemma iteratedDeriv_add_nat (l k : ℕ) (g : ℝ → ℝ) :
    iteratedDeriv l (iteratedDeriv k g) = iteratedDeriv (l + k) g := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma isContinuousBounded_iteratedDeriv_of_mom {m n : ℕ} {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ m g) (hg_mom : HasMomentSeries g n)
    (hg_dmom : ∀ l, 1 ≤ l → l ≤ m → HasMomentSeries (iteratedDeriv l g) n) :
    ∀ q ≤ m, IsContinuousBounded (iteratedDeriv q g) := fun q hqm ↦
  ⟨hg_cd.continuous_iteratedDeriv q (by exact_mod_cast hqm), by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simpa only [iteratedDeriv_zero] using hg_mom.2.2
    · exact (hg_dmom q hq0 hqm).2.2⟩

private lemma isContinuousBounded_iteratedDeriv_deriv {k : ℕ} {g : ℝ → ℝ}
    (hg_bdd : ∀ q ≤ k + 1, IsContinuousBounded (iteratedDeriv q g)) :
    ∀ q ≤ k, IsContinuousBounded (iteratedDeriv q (deriv g)) :=
  fun q hqk ↦ by rw [← iteratedDeriv_succ']; exact hg_bdd (q + 1) (by omega)

private lemma hasMomentSeries_iteratedDeriv_deriv {k n : ℕ} {g : ℝ → ℝ}
    (hg_dmom : ∀ q, 1 ≤ q → q ≤ k + 1 → HasMomentSeries (iteratedDeriv q g) n) :
    ∀ q, 1 ≤ q → q ≤ k → HasMomentSeries (iteratedDeriv q (deriv g)) n :=
  fun q h1 hqk ↦ by rw [← iteratedDeriv_succ']; exact hg_dmom (q + 1) (by omega) (by omega)

private lemma mixedPartial_zero_fun {d m : ℕ} (l : ℕ) (j : Fin d → ℕ) (hlj : l + multiAbs j ≤ m) :
    mixedPartial l j (0 : Pt d → ℝ) = 0 := by
  conv_lhs => rw [show (0 : Pt d → ℝ) = (0 : ℝ) • fun _ : Pt d ↦ (0 : ℝ) from by ext; simp]
  rw [mixedPartial_const_smul l j 0 contDiff_const (n := (m : WithTop ℕ∞))
    (by exact_mod_cast hlj), zero_smul]

private lemma update_deriv_props {d k n : ℕ} {h : Fin d → ℝ → ℝ}
    (hh_cd : ∀ i : Fin d, ContDiff ℝ (k + 1 : ℕ) (h i))
    (hh_bdd : ∀ i : Fin d, ∀ q ≤ k + 1, IsContinuousBounded (iteratedDeriv q (h i)))
    (hh_dmom : ∀ i : Fin d, ∀ q, 1 ≤ q → q ≤ k + 1 → HasMomentSeries (iteratedDeriv q (h i)) n)
    (i : Fin d) :
    (∀ j : Fin d, ContDiff ℝ k (Function.update h i (deriv (h i)) j)) ∧
      (∀ j : Fin d, ∀ q ≤ k,
        IsContinuousBounded (iteratedDeriv q (Function.update h i (deriv (h i)) j))) ∧
      (∀ j : Fin d, ∀ q, 1 ≤ q → q ≤ k →
        HasMomentSeries (iteratedDeriv q (Function.update h i (deriv (h i)) j)) n) := by
  refine ⟨fun j ↦ ?_, fun j q hqk ↦ ?_, fun j q h1 hqk ↦ ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
  · simpa using (contDiff_succ_iff_deriv.1 ((hh_cd j).of_le (by norm_cast))).2.2
  · simpa [hj] using (hh_cd j).of_le (by exact_mod_cast Nat.le_succ k)
  · simpa using isContinuousBounded_iteratedDeriv_deriv (hh_bdd j) q hqk
  · simpa [hj] using hh_bdd j q (by omega)
  · simpa using hasMomentSeries_iteratedDeriv_deriv (hh_dmom j) q h1 hqk
  · simpa [hj] using hh_dmom j q h1 (by omega)

private lemma contDiff_kantorovichHermiteOp_of_contDiff_top {d : ℕ} {w : ℝ} (hw : 0 < w) :
    ∀ m n : ℕ, ∀ {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} {f : Pt d → ℝ},
      ContDiff ℝ m g → (∀ q ≤ m, IsContinuousBounded (iteratedDeriv q g)) →
      HasMomentSeries g n → (∀ q, 1 ≤ q → q ≤ m → HasMomentSeries (iteratedDeriv q g) n) →
      (∀ i : Fin d, ContDiff ℝ m (h i)) →
      (∀ i : Fin d, ∀ q ≤ m, IsContinuousBounded (iteratedDeriv q (h i))) →
      (∀ i : Fin d, HasMomentSeries (h i) n) →
      (∀ i : Fin d, ∀ q, 1 ≤ q → q ≤ m → HasMomentSeries (iteratedDeriv q (h i)) n) →
      ContDiff ℝ n f →
      (∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f)) →
      ContDiff ℝ m (kantorovichHermiteOp d n w g h f) := by
  intro m; induction m with
  | zero =>
    intro n g h f _ hg_bdd hg_mom _ _ hh_bdd hh_mom _ hf_cd hf_top
    exact contDiff_zero.2 (continuous_kantorovichHermiteOp hw hg_mom hh_mom
      (by simpa only [iteratedDeriv_zero] using (hg_bdd 0 le_rfl).1)
      (fun i ↦ by simpa only [iteratedDeriv_zero] using (hh_bdd i 0 le_rfl).1) hf_cd hf_top)
  | succ k ih =>
    intro n g h f hg_cd hg_bdd hg_mom hg_dmom hh_cd hh_bdd hh_mom hh_dmom hf_cd hf_top
    have hg_diff := hg_cd.differentiable (by simp)
    have hh_diff (i : Fin d) := (hh_cd i).differentiable (by simp)
    have hdg_mom : HasMomentSeries (deriv g) n :=
      iteratedDeriv_one (f := g) ▸ hg_dmom 1 le_rfl (Nat.le_add_left 1 k)
    have hdh_mom (i : Fin d) : HasMomentSeries (deriv (h i)) n :=
      iteratedDeriv_one (f := h i) ▸ hh_dmom i 1 le_rfl (Nat.le_add_left 1 k)
    have hgk_cd : ContDiff ℝ k g := hg_cd.of_le (by exact_mod_cast Nat.le_succ k)
    let hgk_bdd (q : ℕ) (hq : q ≤ k) := hg_bdd q (by omega)
    have hhk_cd (i : Fin d) : ContDiff ℝ k (h i) :=
      (hh_cd i).of_le (by exact_mod_cast Nat.le_succ k)
    let hhk_bdd (i : Fin d) (q : ℕ) (hq : q ≤ k) := hh_bdd i q (by omega)
    have hdg_cd : ContDiff ℝ k (deriv g) :=
      (contDiff_succ_iff_deriv.1 (hg_cd.of_le (by norm_cast))).2.2
    have hF1 := ih n hdg_cd (isContinuousBounded_iteratedDeriv_deriv hg_bdd) hdg_mom
      (hasMomentSeries_iteratedDeriv_deriv hg_dmom) hhk_cd hhk_bdd hh_mom
      (fun i q h1 hqk ↦ hh_dmom i q h1 (by omega)) hf_cd hf_top
    have hF2 (i : Fin d) := by
      obtain ⟨hu_cd, hu_bdd, hu_dmom⟩ := update_deriv_props hh_cd hh_bdd hh_dmom i
      exact ih n hgk_cd hgk_bdd hg_mom (fun q h1 hqk ↦ hg_dmom q h1 (by omega)) hu_cd hu_bdd
        (hasMomentSeries_update_deriv hh_mom hdh_mom i) hu_dmom hf_cd hf_top
    have hrem {a : ℕ} {b : Fin d → ℕ} (hab : a + multiAbs b = 1) : ContDiff ℝ k fun p ↦
        if n = 0 then 0 else kantorovichHermiteOp d (n - 1) w g h (mixedPartial a b f) p := by
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact contDiff_const
      · have hfab := contDiff_mixedPartial_sub hf_cd hf_top (a := a) (b := b) (by omega)
        rw [hab] at hfab
        simpa only [hn, ↓reduceIte] using ih (n - 1) hgk_cd hgk_bdd
          (hg_mom.mono (Nat.sub_le n 1))
          (fun q h1 hqk ↦ (hg_dmom q h1 (by omega)).mono (Nat.sub_le n 1)) hhk_cd hhk_bdd
          (fun j ↦ (hh_mom j).mono (Nat.sub_le n 1))
          (fun j q h1 hqk ↦ (hh_dmom j q h1 (by omega)).mono (Nat.sub_le n 1)) hfab.1 hfab.2
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
    refine contDiff_succ_iff_fderiv.2 ⟨differentiable_kantorovichHermiteOp hw hg_diff hg_mom
      hdg_mom hh_diff hh_mom hdh_mom hf_cd hf_top, fun h ↦ by simp at h, ?_⟩
    rw [show fderiv ℝ (kantorovichHermiteOp d n w g h f) = fun p ↦
        (w * kantorovichHermiteOp d n w (deriv g) h f p + if n = 0 then 0 else
          kantorovichHermiteOp d (n - 1) w g h (mixedPartial 1 0 f) p) • dirFst d +
        ∑ i : Fin d, (w * kantorovichHermiteOp d n w g (Function.update h i (deriv (h i))) f p +
          if n = 0 then 0 else
            kantorovichHermiteOp d (n - 1) w g h (mixedPartial 0 (Pi.single i 1) f) p) •
          dirSnd d i from funext fun p ↦ (hasFDerivAt_kantorovichHermiteOp hw hg_diff hg_mom
            hdg_mom hh_diff hh_mom hdh_mom hf_cd hf_top p).fderiv]
    exact ContDiff.add (((contDiff_const.mul hF1).add (hrem (by simp))).smul contDiff_const)
      (ContDiff.sum fun i _ ↦
        ((contDiff_const.mul (hF2 i)).add (hrem (by simp))).smul contDiff_const)

private lemma isMixedCb_zero_const {d m : ℕ} : IsMixedCb d m (0 : Pt d → ℝ) :=
  ⟨contDiff_const, fun l j hlj ↦ by
    rw [mixedPartial_zero_fun (m := m) l j hlj]
    exact ⟨continuous_const, ⟨0, Set.forall_mem_range.2 fun _ ↦ by simp⟩⟩⟩

private lemma isMixedCb_kantorovichHermiteOp_aux {d : ℕ} {w : ℝ} (hw : 0 < w) :
    ∀ m n : ℕ, ∀ {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} {f : Pt d → ℝ},
      ContDiff ℝ m g → (∀ q ≤ m, IsContinuousBounded (iteratedDeriv q g)) →
      HasMomentSeries g n → (∀ q, 1 ≤ q → q ≤ m → HasMomentSeries (iteratedDeriv q g) n) →
      (∀ i : Fin d, ContDiff ℝ m (h i)) →
      (∀ i : Fin d, ∀ q ≤ m, IsContinuousBounded (iteratedDeriv q (h i))) →
      (∀ i : Fin d, HasMomentSeries (h i) n) →
      (∀ i : Fin d, ∀ q, 1 ≤ q → q ≤ m → HasMomentSeries (iteratedDeriv q (h i)) n) →
      IsMixedCb d n f → IsMixedCb d m (kantorovichHermiteOp d n w g h f) := by
  intro m; induction m with
  | zero =>
    intro n g h f _ hg_bdd hg_mom _ _ hh_bdd hh_mom _ hf
    have hcont := continuous_kantorovichHermiteOp hw hg_mom hh_mom
      (by simpa only [iteratedDeriv_zero] using (hg_bdd 0 le_rfl).1)
      (fun i ↦ by simpa only [iteratedDeriv_zero] using (hh_bdd i 0 le_rfl).1)
      hf.1 fun l j hlj ↦ hf.2 l j hlj.le
    refine ⟨contDiff_zero.2 hcont, fun l j hlj ↦ ?_⟩
    obtain ⟨rfl, hj0⟩ : l = 0 ∧ multiAbs j = 0 := ⟨by omega, by omega⟩
    have hj : j = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero ((le_multiAbs j i).trans_eq hj0)
    subst hj; rw [mixedPartial_zero]
    exact ⟨hcont, bddAbove_kantorovichHermiteOp_of_isMixedCb hw hg_mom hh_mom hf⟩
  | succ k ih =>
    intro n g h f hg_cd hg_bdd hg_mom hg_dmom hh_cd hh_bdd hh_mom hh_dmom hf
    let hf_top l j (hlj : l + multiAbs j = n) := hf.2 l j hlj.le
    have hF_cd := contDiff_kantorovichHermiteOp_of_contDiff_top hw (k + 1) n hg_cd hg_bdd hg_mom
      hg_dmom hh_cd hh_bdd hh_mom hh_dmom hf.1 hf_top
    have hg_diff := hg_cd.differentiable (by simp)
    have hh_diff (i : Fin d) := (hh_cd i).differentiable (by simp)
    have hdg_mom : HasMomentSeries (deriv g) n :=
      iteratedDeriv_one (f := g) ▸ hg_dmom 1 le_rfl (Nat.le_add_left 1 k)
    have hdh_mom (i : Fin d) : HasMomentSeries (deriv (h i)) n :=
      iteratedDeriv_one (f := h i) ▸ hh_dmom i 1 le_rfl (Nat.le_add_left 1 k)
    have hgk_cd : ContDiff ℝ k g := hg_cd.of_le (by exact_mod_cast Nat.le_succ k)
    let hgk_bdd (q : ℕ) (hq : q ≤ k) := hg_bdd q (by omega)
    have hhk_cd (i : Fin d) : ContDiff ℝ k (h i) :=
      (hh_cd i).of_le (by exact_mod_cast Nat.le_succ k)
    let hhk_bdd (i : Fin d) (q : ℕ) (hq : q ≤ k) := hh_bdd i q (by omega)
    have hdg_cd : ContDiff ℝ k (deriv g) :=
      (contDiff_succ_iff_deriv.1 (hg_cd.of_le (by norm_cast))).2.2
    have hrem_cb {a : ℕ} {b : Fin d → ℕ} (hab : a + multiAbs b = 1) : IsMixedCb d k
        (if n = 0 then 0 else kantorovichHermiteOp d (n - 1) w g h (mixedPartial a b f)) := by
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact isMixedCb_zero_const
      · have hfab : IsMixedCb d (n - 1) (mixedPartial a b f) := by
          simpa [hab] using hf.mixedPartial (l := a) (j := b) (by omega)
        simpa only [hn, ↓reduceIte] using ih (n - 1) hgk_cd hgk_bdd
          (hg_mom.mono (Nat.sub_le n 1))
          (fun q h1 hqk ↦ (hg_dmom q h1 (by omega)).mono (Nat.sub_le n 1)) hhk_cd hhk_bdd
          (fun j ↦ (hh_mom j).mono (Nat.sub_le n 1))
          (fun j q h1 hqk ↦ (hh_dmom j q h1 (by omega)).mono (Nat.sub_le n 1)) hfab
    have hcb_fst : IsMixedCb d k (mixedPartial 1 0 (kantorovichHermiteOp d n w g h f)) := by
      rw [show mixedPartial 1 0 (kantorovichHermiteOp d n w g h f) =
          w • kantorovichHermiteOp d n w (deriv g) h f + if n = 0 then 0 else
            kantorovichHermiteOp d (n - 1) w g h (mixedPartial 1 0 f) from funext fun p ↦ by
          rw [mixedPartial_succ_fst 0 0, mixedPartial_zero, fderiv_kantorovichHermiteOp_fst hw
            hg_diff hg_mom hdg_mom hh_diff hh_mom hdh_mom hf.1 hf_top p]
          by_cases hn : n = 0 <;> simp [hn]]
      exact (ih n hdg_cd (isContinuousBounded_iteratedDeriv_deriv hg_bdd) hdg_mom
        (hasMomentSeries_iteratedDeriv_deriv hg_dmom) hhk_cd hhk_bdd hh_mom
        (fun i q h1 hqk ↦ hh_dmom i q h1 (by omega)) hf |>.const_smul w).add
        (hrem_cb (a := 1) (b := 0) (by simp))
    have hcb_snd (i : Fin d) : IsMixedCb d k
        (mixedPartial 0 (Pi.single i 1) (kantorovichHermiteOp d n w g h f)) := by
      rw [show mixedPartial 0 (Pi.single i 1) (kantorovichHermiteOp d n w g h f) =
          w • kantorovichHermiteOp d n w g (Function.update h i (deriv (h i))) f +
            if n = 0 then 0 else kantorovichHermiteOp d (n - 1) w g h
              (mixedPartial 0 (Pi.single i 1) f) from funext fun p ↦ by
          have h1 := mixedPartial_succ_snd i hF_cd (by simp) (l := 0) (j := 0) p
          simp only [zero_add, mixedPartial_zero] at h1
          rw [h1, fderiv_kantorovichHermiteOp_snd hw hg_diff hg_mom hdg_mom hh_diff hh_mom
            hdh_mom hf.1 hf_top i p]
          by_cases hn : n = 0 <;> simp [hn]]
      obtain ⟨hu_cd, hu_bdd, hu_dmom⟩ := update_deriv_props hh_cd hh_bdd hh_dmom i
      exact ((ih n hgk_cd hgk_bdd hg_mom (fun q h1 hqk ↦ hg_dmom q h1 (by omega)) hu_cd hu_bdd
        (hasMomentSeries_update_deriv hh_mom hdh_mom i) hu_dmom hf).const_smul w).add
        (hrem_cb (a := 0) (b := Pi.single i 1) (by simp))
    refine ⟨hF_cd, fun l j hlj ↦ ?_⟩
    cases l with
    | succ l' =>
      have hadd := mixedPartial_add (l₁ := l') (l₂ := 1) (j₁ := j) (j₂ := 0) hF_cd
        (by rw [add_zero]; exact_mod_cast (by omega : l' + 1 + multiAbs j ≤ k + 1))
      rw [add_zero] at hadd; rw [hadd]; exact hcb_fst.2 l' j (by omega)
    | zero =>
      by_cases hj0 : multiAbs j = 0
      · have hj : j = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero ((le_multiAbs j i).trans_eq hj0)
        subst hj; rw [mixedPartial_zero]
        exact ⟨hF_cd.continuous, bddAbove_kantorovichHermiteOp_of_isMixedCb hw hg_mom hh_mom hf⟩
      · obtain ⟨i, hi⟩ : ∃ i : Fin d, j i ≠ 0 := by
          by_contra hnone; push Not at hnone; exact hj0 (by simp [multiAbs_def, hnone])
        let j' : Fin d → ℕ := j - Pi.single i 1
        have hjj' : j' + Pi.single i 1 = j := funext fun m ↦ by
          by_cases hm : m = i <;> simp [j', hm, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
        have hj'abs : multiAbs j' + 1 = multiAbs j := by
          conv_rhs => rw [← hjj', multiAbs_add, multiAbs_single]
        have hadd := mixedPartial_add (l₁ := 0) (l₂ := 0) (j₁ := j') (j₂ := Pi.single i 1) hF_cd
          (by rw [zero_add, hjj']; exact_mod_cast hlj)
        rw [zero_add, hjj'] at hadd; rw [hadd]; exact (hcb_snd i).2 0 j' (by omega)

/-- Smoothness and boundedness preservation (`C_b^n → C_b^p`) for `kantorovichHermiteOp` when
`φ, ψ_i ∈ C_b^p(ℝ)` are kernels of order `n` whose derivatives up to order `p` satisfy the
order-`n` moment-series condition. -/
theorem prop1 {d n p : ℕ} {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ p φ) (hφ_bdd : ∀ q ≤ p, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ p (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ p, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ n) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ_mom : ∀ q, 1 ≤ q → q ≤ p → HasMomentSeries (iteratedDeriv q φ) n)
    (hψ_mom : ∀ i : Fin d, ∀ q, 1 ≤ q → q ≤ p → HasMomentSeries (iteratedDeriv q (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f) :
    IsMixedCb d p (kantorovichHermiteOp d n w φ ψ f) :=
  isMixedCb_kantorovichHermiteOp_aux hw p n hφ_cd hφ_bdd hφ_ker.2.2 hφ_mom
    hψ_cd hψ_bdd (fun i ↦ (hψ_ker i).2.2) hψ_mom hf

/-- Simultaneous `C^n` regularity of `kantorovichHermiteOp d n w φ ψ f` when
`f ∈ C^n(ℝ × ℝ^d)`. -/
theorem contDiff_kantorovichHermiteOp_of_isMixedCu {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ n φ) (hφ_bdd : ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ n (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ n) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ_mom : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l φ) n)
    (hψ_mom : ∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) :
    ContDiff ℝ n (kantorovichHermiteOp d n w φ ψ f) :=
  contDiff_kantorovichHermiteOp_of_contDiff_top hw n n hφ_cd hφ_bdd hφ_ker.2.2 hφ_mom
    hψ_cd hψ_bdd (fun i ↦ (hψ_ker i).2.2) hψ_mom hf.1
    fun l j hlj ↦ hf.isContinuousBounded_mixedPartial l j hlj

end HigherRegularity

section Lemma1

private lemma mixedPartial_finset_sum {d m : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → Pt d → ℝ} {l : ℕ} {j : Fin d → ℕ}
    (hF : ∀ x ∈ S, ContDiff ℝ m (F x)) (hm : l + multiAbs j ≤ m) (pt : Pt d) :
    mixedPartial l j (fun p ↦ ∑ x ∈ S, F x p) pt = ∑ x ∈ S, mixedPartial l j (F x) pt := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun (mixedPartial_zero_fun l j hm) pt
  | insert x S hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [show (fun p ↦ F x p + ∑ y ∈ S, F y p) = F x + (fun p ↦ ∑ y ∈ S, F y p) from rfl,
      mixedPartial_fun_add l j (hF x (Finset.mem_insert_self x S))
        (ContDiff.sum fun y hy ↦ hF y (Finset.mem_insert_of_mem hy)) (by exact_mod_cast hm),
      Pi.add_apply, ih fun y hy ↦ hF y (Finset.mem_insert_of_mem hy)]

private lemma sum_choose_pascal (p : ℕ) (T : ℕ → ℝ) :
    (∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) * T (a + 1)) +
        ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) * T a =
      ∑ a ∈ Finset.range (p + 2), ((p + 1).choose a : ℝ) * T a := by
  rw [Finset.sum_range_succ (fun a ↦ (p.choose a : ℝ) * T (a + 1)) p,
    Finset.sum_range_succ' (fun a ↦ (p.choose a : ℝ) * T a) p,
    Finset.sum_range_succ' (fun a ↦ ((p + 1).choose a : ℝ) * T a) (p + 1),
    Finset.sum_range_succ (fun a ↦ ((p + 1).choose (a + 1) : ℝ) * T (a + 1)) p]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_zero_right]
  have hmid : (∑ x ∈ Finset.range p, (p.choose x : ℝ) * T (x + 1)) +
      ∑ x ∈ Finset.range p, (p.choose (x + 1) : ℝ) * T (x + 1) =
      ∑ x ∈ Finset.range p, ((p + 1).choose (x + 1) : ℝ) * T (x + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
  linarith

private lemma hasMomentSeries_iteratedDeriv_mono (m a n' : ℕ) {n : ℕ} {g : ℝ → ℝ}
    (hg_mom : HasMomentSeries g n)
    (hg_dmom : ∀ l, 1 ≤ l → l ≤ m → HasMomentSeries (iteratedDeriv l g) n)
    (ha : a ≤ m) (hn' : n' ≤ n) : HasMomentSeries (iteratedDeriv a g) n' := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simpa only [iteratedDeriv_zero] using hg_mom.mono hn'
  · exact (hg_dmom a ha0 ha).mono hn'

private lemma mixedPartial_fst_kantorovich {d : ℕ} {w : ℝ} (hw : 0 < w) :
    ∀ p n : ℕ, ∀ {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} {f : Pt d → ℝ},
      p ≤ n → ContDiff ℝ p g → HasMomentSeries g n →
      (∀ l, 1 ≤ l → l ≤ p → HasMomentSeries (iteratedDeriv l g) n) →
      (∀ i : Fin d, ContDiff ℝ p (h i)) → (∀ i : Fin d, HasMomentSeries (h i) n) →
      (∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ p → HasMomentSeries (iteratedDeriv l (h i)) n) →
      ContDiff ℝ n f →
      (∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f)) →
      ∀ pt : Pt d, mixedPartial p 0 (kantorovichHermiteOp d n w g h f) pt =
        ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) * w ^ a *
          kantorovichHermiteOp d (n - (p - a)) w (iteratedDeriv a g) h
            (mixedPartial (p - a) 0 f) pt := by
  intro p; induction p with
  | zero => intro n g h f _ _ _ _ _ _ _ _ _ pt; simp [mixedPartial_zero]
  | succ p ih =>
    intro n g h f hpn hg_cd hg_mom hg_dmom hh_cd hh_mom hh_dmom hf_cd hf_top pt
    let F (m a : ℕ) := kantorovichHermiteOp d (n - (m - a)) w (iteratedDeriv a g) h
      (mixedPartial (m - a) 0 f)
    have hih : mixedPartial p 0 (kantorovichHermiteOp d n w g h f) = fun z ↦
        ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) * w ^ a * F p a z :=
      funext fun z ↦ ih n (Nat.le_of_succ_le hpn) (hg_cd.of_le (by exact_mod_cast Nat.le_succ p))
        hg_mom (fun l h1 hlp ↦ hg_dmom l h1 (by omega))
        (fun i ↦ (hh_cd i).of_le (by exact_mod_cast Nat.le_succ p)) hh_mom
        (fun i l h1 hlp ↦ hh_dmom i l h1 (by omega)) hf_cd hf_top z
    rw [mixedPartial_succ_fst p 0, hih]
    have ha_hfd (a : ℕ) (ha : a ∈ Finset.range (p + 1)) :
        HasFDerivAt (fun z ↦ (p.choose a : ℝ) * w ^ a * F p a z)
          (((p.choose a : ℝ) * w ^ a) • fderiv ℝ (F p a) pt) pt ∧
        fderiv ℝ (F p a) pt ((1 : ℝ), 0) = w * F (p + 1) (a + 1) pt + F (p + 1) a pt := by
      have hap : a ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hga_d := hg_cd.differentiable_iteratedDeriv a
        (by exact_mod_cast (by omega : a < p + 1))
      have hga_m := hasMomentSeries_iteratedDeriv_mono (p + 1) a (n - (p - a))
        hg_mom hg_dmom (by omega) (Nat.sub_le n _)
      have hdga_m : HasMomentSeries (deriv (iteratedDeriv a g)) (n - (p - a)) := by
        rw [← iteratedDeriv_succ]
        exact (hg_dmom (a + 1) (by omega) (by omega)).mono (Nat.sub_le n _)
      have hh_d (i : Fin d) := (hh_cd i).differentiable (by simp)
      have hh_m (i : Fin d) := (hh_mom i).mono (Nat.sub_le n (p - a))
      have hdh_m (i : Fin d) : HasMomentSeries (deriv (h i)) (n - (p - a)) :=
        iteratedDeriv_one (f := h i) ▸
          (hh_dmom i 1 le_rfl (Nat.le_add_left 1 p)).mono (Nat.sub_le n _)
      have hfa := contDiff_mixedPartial_sub hf_cd hf_top (a := p - a) (b := 0) (by simp; omega)
      simp only [multiAbs_zero, add_zero] at hfa
      refine ⟨(differentiable_kantorovichHermiteOp hw hga_d hga_m hdga_m hh_d hh_m hdh_m
        hfa.1 hfa.2 pt).hasFDerivAt.const_mul _, ?_⟩
      have hmp := mixedPartial_add (l₁ := 1) (l₂ := p - a) (j₁ := 0) (j₂ := 0) hf_cd
        (by rw [add_zero, multiAbs_zero, add_zero]; exact_mod_cast (by omega : 1 + (p - a) ≤ n))
      rw [add_zero, show 1 + (p - a) = p + 1 - a by omega] at hmp
      dsimp only [F]
      rw [fderiv_kantorovichHermiteOp_fst hw hga_d hga_m hdga_m hh_d hh_m hdh_m hfa.1 hfa.2 pt,
        ite_eq_right (by omega), ← iteratedDeriv_succ,
        show n - (p - a) - 1 = n - (p + 1 - a) by omega, hmp,
        show p - a = p + 1 - (a + 1) by omega]
    rw [fderiv_fun_sum fun a ha ↦ (ha_hfd a ha).1.differentiableAt, _root_.sum_apply]
    refine ((Finset.sum_congr rfl fun a ha ↦ ?_).trans Finset.sum_add_distrib).trans
      ((sum_choose_pascal p (fun a ↦ w ^ a * F (p + 1) a pt)).trans
        (Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm))
    rw [(ha_hfd a ha).1.fderiv, _root_.smul_apply, smul_eq_mul, (ha_hfd a ha).2, pow_succ]; ring

private lemma mixedPartial_snd_single_kantorovich {d : ℕ} {w : ℝ} (hw : 0 < w) (i₀ : Fin d) :
    ∀ r n : ℕ, ∀ {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} {f : Pt d → ℝ},
      r ≤ n → ContDiff ℝ r g → HasMomentSeries g n →
      (∀ l, 1 ≤ l → l ≤ r → HasMomentSeries (iteratedDeriv l g) n) →
      (∀ i : Fin d, ContDiff ℝ r (h i)) → (∀ i : Fin d, HasMomentSeries (h i) n) →
      (∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ r → HasMomentSeries (iteratedDeriv l (h i)) n) →
      ContDiff ℝ n f →
      (∀ l j, l + multiAbs j = n → IsContinuousBounded (mixedPartial l j f)) →
      ∀ pt : Pt d, mixedPartial 0 (Pi.single i₀ r) (kantorovichHermiteOp d n w g h f) pt =
        ∑ b ∈ Finset.range (r + 1), (r.choose b : ℝ) * w ^ b *
          kantorovichHermiteOp d (n - (r - b)) w g
            (Function.update h i₀ (iteratedDeriv b (h i₀)))
            (mixedPartial 0 (Pi.single i₀ (r - b)) f) pt := by
  intro r; induction r with
  | zero =>
    intro n g h f _ _ _ _ _ _ _ _ _ pt
    simp [Pi.single_zero, mixedPartial_zero, Function.update_eq_self]
  | succ r ih =>
    intro n g h f hrn hg_cd hg_mom hg_dmom hh_cd hh_mom hh_dmom hf_cd hf_top pt
    let F (m b : ℕ) := kantorovichHermiteOp d (n - (m - b)) w g
      (Function.update h i₀ (iteratedDeriv b (h i₀))) (mixedPartial 0 (Pi.single i₀ (m - b)) f)
    have hF_cd := contDiff_kantorovichHermiteOp_of_contDiff_top hw (r + 1) n hg_cd
      (isContinuousBounded_iteratedDeriv_of_mom hg_cd hg_mom hg_dmom) hg_mom hg_dmom hh_cd
      (fun i ↦ isContinuousBounded_iteratedDeriv_of_mom (hh_cd i) (hh_mom i) (hh_dmom i))
      hh_mom hh_dmom hf_cd hf_top
    have hih : mixedPartial 0 (Pi.single i₀ r) (kantorovichHermiteOp d n w g h f) = fun z ↦
        ∑ b ∈ Finset.range (r + 1), (r.choose b : ℝ) * w ^ b * F r b z :=
      funext fun z ↦ ih n (Nat.le_of_succ_le hrn) (hg_cd.of_le (by exact_mod_cast Nat.le_succ r))
        hg_mom (fun l h1 hlr ↦ hg_dmom l h1 (by omega))
        (fun i ↦ (hh_cd i).of_le (by exact_mod_cast Nat.le_succ r)) hh_mom
        (fun i l h1 hlr ↦ hh_dmom i l h1 (by omega)) hf_cd hf_top z
    have hsingle : (Pi.single i₀ (r + 1) : Fin d → ℕ) = Pi.single i₀ r + Pi.single i₀ 1 := by
      ext i; by_cases hi : i = i₀ <;> simp [hi]
    rw [hsingle, mixedPartial_succ_snd i₀ hF_cd (by simp), hih]
    have hb_hfd (b : ℕ) (hb : b ∈ Finset.range (r + 1)) :
        HasFDerivAt (fun z ↦ (r.choose b : ℝ) * w ^ b * F r b z)
          (((r.choose b : ℝ) * w ^ b) • fderiv ℝ (F r b) pt) pt ∧
        fderiv ℝ (F r b) pt (0, EuclideanSpace.single i₀ 1) =
          w * F (r + 1) (b + 1) pt + F (r + 1) b pt := by
      have hbr : b ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      have hg_d := hg_cd.differentiable (by simp)
      have hdg_m : HasMomentSeries (deriv g) (n - (r - b)) :=
        iteratedDeriv_one (f := g) ▸
          (hg_dmom 1 le_rfl (Nat.le_add_left 1 r)).mono (Nat.sub_le n _)
      have hhb_d (i : Fin d) :
          Differentiable ℝ (Function.update h i₀ (iteratedDeriv b (h i₀)) i) := by
        rcases eq_or_ne i i₀ with rfl | hi
        · simpa using (hh_cd i).differentiable_iteratedDeriv b
            (by exact_mod_cast (by omega : b < r + 1))
        · simpa [hi] using (hh_cd i).differentiable (by simp)
      have hhb_m (i : Fin d) :
          HasMomentSeries (Function.update h i₀ (iteratedDeriv b (h i₀)) i) (n - (r - b)) := by
        rcases eq_or_ne i i₀ with rfl | hi
        · simpa using hasMomentSeries_iteratedDeriv_mono (r + 1) b (n - (r - b)) (hh_mom i)
            (hh_dmom i) (by omega) (Nat.sub_le n _)
        · simpa [hi] using (hh_mom i).mono (Nat.sub_le n _)
      have hdhb_m (i : Fin d) : HasMomentSeries
          (deriv (Function.update h i₀ (iteratedDeriv b (h i₀)) i)) (n - (r - b)) := by
        rcases eq_or_ne i i₀ with rfl | hi
        · simpa [← iteratedDeriv_succ] using
            (hh_dmom i (b + 1) (by omega) (by omega)).mono (Nat.sub_le n _)
        · simpa [hi, ← iteratedDeriv_one] using
            (hh_dmom i 1 le_rfl (Nat.le_add_left 1 r)).mono (Nat.sub_le n _)
      have hfb := contDiff_mixedPartial_sub hf_cd hf_top (a := 0) (b := Pi.single i₀ (r - b))
        (by simp; omega)
      simp only [zero_add, multiAbs_single] at hfb
      refine ⟨(differentiable_kantorovichHermiteOp hw hg_d (hg_mom.mono (Nat.sub_le n _)) hdg_m
        hhb_d hhb_m hdhb_m hfb.1 hfb.2 pt).hasFDerivAt.const_mul _, ?_⟩
      have hsng : (Pi.single i₀ 1 : Fin d → ℕ) + Pi.single i₀ (r - b) =
          Pi.single i₀ (r + 1 - b) := by ext i; by_cases hi : i = i₀ <;> simp [hi]; omega
      have hmp := mixedPartial_add (l₁ := 0) (l₂ := 0) (j₁ := Pi.single i₀ 1)
        (j₂ := Pi.single i₀ (r - b)) hf_cd (by
          rw [add_zero, hsng, zero_add, multiAbs_single]
          exact_mod_cast (by omega : r + 1 - b ≤ n))
      rw [add_zero, hsng] at hmp
      dsimp only [F]
      rw [fderiv_kantorovichHermiteOp_snd hw hg_d (hg_mom.mono (Nat.sub_le n _)) hdg_m hhb_d
        hhb_m hdhb_m hfb.1 hfb.2 i₀ pt, ite_eq_right (by omega), Function.update_self,
        Function.update_idem, ← iteratedDeriv_succ, hmp,
        show n - (r - b) - 1 = n - (r + 1 - b) by omega,
        show r - b = r + 1 - (b + 1) by omega]
    rw [fderiv_fun_sum fun b hb ↦ (hb_hfd b hb).1.differentiableAt, _root_.sum_apply]
    refine ((Finset.sum_congr rfl fun b hb ↦ ?_).trans Finset.sum_add_distrib).trans
      ((sum_choose_pascal r (fun b ↦ w ^ b * F (r + 1) b pt)).trans
        (Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm))
    rw [(hb_hfd b hb).1.fderiv, _root_.smul_apply, smul_eq_mul, (hb_hfd b hb).2, pow_succ]; ring

/-- Leibniz-type mixed partial derivative identity for `kantorovichHermiteOp` for all
`p + |q| ≤ n` when `f ∈ C^n(ℝ × ℝ^d)`. -/
theorem lemma1 {d n : ℕ} {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ n φ) (hφ_bdd : ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q φ))
    (hψ_cd : ∀ i : Fin d, ContDiff ℝ n (ψ i))
    (hψ_bdd : ∀ i : Fin d, ∀ q ≤ n, IsContinuousBounded (iteratedDeriv q (ψ i)))
    (hφ_ker : IsKernelOfOrder φ n) (hψ_ker : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    (hφ_mom : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l φ) n)
    (hψ_mom : ∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l (ψ i)) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    {p : ℕ} {q : Fin d → ℕ} (hpq : p + multiAbs q ≤ n)
    (pt : ℝ × EuclideanSpace ℝ (Fin d)) :
    mixedPartial p q (kantorovichHermiteOp d n w φ ψ f) pt =
      ∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (q i + 1)),
          (p.choose a : ℝ) * (multiChoose q b : ℝ) * w ^ (a + multiAbs b) *
            kantorovichHermiteOp d (n - (p + multiAbs q - a - multiAbs b)) w
              (iteratedDeriv a φ) (fun i ↦ iteratedDeriv (b i) (ψ i))
              (mixedPartial (p - a) (q - b) f) pt := by
  let hf_top l j (hlj : l + multiAbs j = n) := hf.isContinuousBounded_mixedPartial l j hlj
  have hF_cd := contDiff_kantorovichHermiteOp_of_isMixedCu hw hφ_cd hφ_bdd hψ_cd hψ_bdd
    hφ_ker hψ_ker hφ_mom hψ_mom hf
  have haux : ∀ k ≤ d, ∀ q' : Fin d → ℕ, (∀ i : Fin d, k ≤ i.1 → q' i = 0) →
      p + multiAbs q' ≤ n → ∀ pt' : Pt d,
        mixedPartial p q' (kantorovichHermiteOp d n w φ ψ f) pt' =
          ∑ a ∈ Finset.range (p + 1),
            ∑ b ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (q' i + 1)),
              (p.choose a : ℝ) * (multiChoose q' b : ℝ) * w ^ (a + multiAbs b) *
                kantorovichHermiteOp d (n - (p + multiAbs q' - a - multiAbs b)) w
                  (iteratedDeriv a φ) (fun i ↦ iteratedDeriv (b i) (ψ i))
                  (mixedPartial (p - a) (q' - b) f) pt' := by
    intro k; induction k with
    | zero =>
      intro _ q' hq' hpq' pt'
      have hq0 : q' = 0 := funext fun i ↦ hq' i (Nat.zero_le i.1)
      subst hq0; rw [multiAbs_zero, add_zero] at hpq'
      have hpi : Fintype.piFinset (fun _ : Fin d ↦ Finset.range 1) = {0} := by
        ext b; simp [funext_iff]
      change _ = ∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range 1), _
      rw [hpi]; simp only [Finset.sum_singleton, multiAbs_zero, add_zero, multiChoose_self,
        Nat.cast_one, mul_one, Pi.zero_apply, iteratedDeriv_zero]
      exact mixedPartial_fst_kantorovich hw p n hpq' (hφ_cd.of_le (by exact_mod_cast hpq'))
        hφ_ker.2.2 (fun l h1 hl ↦ hφ_mom l h1 (hl.trans hpq'))
        (fun i ↦ (hψ_cd i).of_le (by exact_mod_cast hpq')) (fun i ↦ (hψ_ker i).2.2)
        (fun i l h1 hl ↦ hψ_mom i l h1 (hl.trans hpq')) hf.1 hf_top pt'
    | succ k ih =>
      intro hk q' hq' hpq' pt'
      let i₀ : Fin d := ⟨k, hk⟩; let q₀ : Fin d → ℕ := Function.update q' i₀ 0
      have hq₀_supp i (hi : k ≤ i.1) : q₀ i = 0 := by
        rcases eq_or_ne i i₀ with rfl | heq
        · simp [q₀]
        · dsimp only [q₀]; rw [Function.update_of_ne heq]
          exact hq' i (by have : i.1 ≠ k := fun h ↦ heq (Fin.ext h); omega)
      have hq_split : q' = q₀ + Pi.single i₀ (q' i₀) := by
        ext i; by_cases hi : i = i₀ <;> simp [q₀, hi]
      have hq_abs : multiAbs q' = multiAbs q₀ + q' i₀ := by
        conv_lhs => rw [hq_split, multiAbs_add, multiAbs_single]
      have hpq₀ : p + multiAbs q₀ ≤ n := by omega
      have hstep1 : mixedPartial p q' (kantorovichHermiteOp d n w φ ψ f) pt' =
          mixedPartial 0 (Pi.single i₀ (q' i₀))
            (mixedPartial p q₀ (kantorovichHermiteOp d n w φ ψ f)) pt' := by
        have hadd := mixedPartial_add (l₁ := 0) (l₂ := p) (j₁ := Pi.single i₀ (q' i₀)) (j₂ := q₀)
          hF_cd (by rw [zero_add, add_comm _ q₀, ← hq_split]; exact_mod_cast hpq')
        rw [zero_add, add_comm _ q₀, ← hq_split] at hadd; exact congrFun hadd pt'
      let box₀ := (Finset.range (p + 1)) ×ˢ
        (Fintype.piFinset (fun i : Fin d ↦ Finset.range (q₀ i + 1)))
      let summand (x : ℕ × (Fin d → ℕ)) (z : Pt d) : ℝ :=
        ((p.choose x.1 : ℝ) * (multiChoose q₀ x.2 : ℝ) * w ^ (x.1 + multiAbs x.2)) *
          kantorovichHermiteOp d (n - (p + multiAbs q₀ - x.1 - multiAbs x.2)) w
            (iteratedDeriv x.1 φ) (fun i ↦ iteratedDeriv (x.2 i) (ψ i))
            (mixedPartial (p - x.1) (q₀ - x.2) f) z
      have hih_fn : mixedPartial p q₀ (kantorovichHermiteOp d n w φ ψ f) =
          fun z ↦ ∑ x ∈ box₀, summand x z := by
        ext z; rw [Finset.sum_product]; exact ih (Nat.le_of_lt hk) q₀ hq₀_supp hpq₀ z
      have hmem (x : ℕ × (Fin d → ℕ)) (hx : x ∈ box₀) : x.1 ≤ p ∧ x.2 ≤ q₀ ∧ x.2 i₀ = 0 := by
        rw [Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset] at hx
        have h2 : ∀ i, x.2 i ≤ q₀ i := fun i ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (hx.2 i))
        exact ⟨Nat.lt_succ_iff.1 hx.1, h2, Nat.eq_zero_of_le_zero (by simpa [q₀] using h2 i₀)⟩
      have hterm_prop (x : ℕ × (Fin d → ℕ)) (hx : x ∈ box₀) :
          ContDiff ℝ (q' i₀ : ℕ) (summand x) ∧
          mixedPartial 0 (Pi.single i₀ (q' i₀)) (summand x) pt' =
            ∑ c' ∈ Finset.range (q' i₀ + 1),
              (p.choose x.1 : ℝ) * (multiChoose q' (Function.update x.2 i₀ c') : ℝ) *
                w ^ (x.1 + multiAbs (Function.update x.2 i₀ c')) *
                kantorovichHermiteOp d
                  (n - (p + multiAbs q' - x.1 - multiAbs (Function.update x.2 i₀ c'))) w
                  (iteratedDeriv x.1 φ)
                  (fun i ↦ iteratedDeriv (Function.update x.2 i₀ c' i) (ψ i))
                  (mixedPartial (p - x.1) (q' - Function.update x.2 i₀ c') f) pt' := by
        obtain ⟨hx1, hx2, hxi₀⟩ := hmem x hx
        have hx2abs : multiAbs x.2 ≤ multiAbs q₀ := Finset.sum_le_sum fun j _ ↦ hx2 j
        have hx2i (i : Fin d) : x.2 i ≤ multiAbs q₀ := (le_multiAbs x.2 i).trans hx2abs
        let n' := n - (p + multiAbs q₀ - x.1 - multiAbs x.2)
        have hqn' : q' i₀ ≤ n' := by dsimp [n']; omega
        have hφa_cd := contDiff_iteratedDeriv_of_le hφ_cd (m := q' i₀) (k := x.1) (by omega)
        have hφa_mom := hasMomentSeries_iteratedDeriv_mono n x.1 n' hφ_ker.2.2 hφ_mom (by omega)
          (Nat.sub_le n _)
        have hφa_dmom l (h1 : 1 ≤ l) (hlq : l ≤ q' i₀) :
            HasMomentSeries (iteratedDeriv l (iteratedDeriv x.1 φ)) n' :=
          iteratedDeriv_add_nat l x.1 φ ▸
            (hφ_mom (l + x.1) (by omega) (by omega)).mono (Nat.sub_le n _)
        have hψx_cd (i : Fin d) := contDiff_iteratedDeriv_of_le (hψ_cd i) (m := q' i₀)
          (k := x.2 i) (by have := hx2i i; omega)
        have hψx_mom (i : Fin d) := hasMomentSeries_iteratedDeriv_mono n (x.2 i) n'
          (hψ_ker i).2.2 (hψ_mom i) (by have := hx2i i; omega) (Nat.sub_le n _)
        have hψx_dmom (i : Fin d) l (h1 : 1 ≤ l) (hlq : l ≤ q' i₀) :
            HasMomentSeries (iteratedDeriv l (iteratedDeriv (x.2 i) (ψ i))) n' :=
          iteratedDeriv_add_nat l (x.2 i) (ψ i) ▸
            (hψ_mom i (l + x.2 i) (by omega) (by have := hx2i i; omega)).mono (Nat.sub_le n _)
        have hfx := contDiff_mixedPartial_sub hf.1 hf_top (a := p - x.1) (b := q₀ - x.2)
          (by rw [multiAbs_sub hx2]; omega)
        rw [show n - ((p - x.1) + multiAbs (q₀ - x.2)) = n' by
          rw [multiAbs_sub hx2]; dsimp [n']; omega] at hfx
        have hF_cd_x := contDiff_kantorovichHermiteOp_of_contDiff_top hw (q' i₀) n' hφa_cd
          (fun l hl ↦ by rw [iteratedDeriv_add_nat]; exact hφ_bdd (l + x.1) (by omega))
          hφa_mom hφa_dmom hψx_cd (fun i l hl ↦ by
            rw [iteratedDeriv_add_nat]; exact hψ_bdd i (l + x.2 i) (by have := hx2i i; omega))
          hψx_mom hψx_dmom hfx.1 hfx.2
        refine ⟨contDiff_const.mul hF_cd_x, ?_⟩
        let coeff : ℝ := (p.choose x.1 : ℝ) * (multiChoose q₀ x.2 : ℝ) * w ^ (x.1 + multiAbs x.2)
        rw [show summand x = coeff • kantorovichHermiteOp d n' w (iteratedDeriv x.1 φ)
              (fun i ↦ iteratedDeriv (x.2 i) (ψ i)) (mixedPartial (p - x.1) (q₀ - x.2) f)
            from rfl,
          mixedPartial_const_smul 0 (Pi.single i₀ (q' i₀)) coeff hF_cd_x (by simp),
          Pi.smul_apply, smul_eq_mul, mixedPartial_snd_single_kantorovich hw i₀ (q' i₀) n' hqn'
            hφa_cd hφa_mom hφa_dmom hψx_cd hψx_mom hψx_dmom hfx.1 hfx.2 pt', Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' hc' ↦ ?_
        have hupd_abs : multiAbs (Function.update x.2 i₀ c') = multiAbs x.2 + c' := by
          rw [show Function.update x.2 i₀ c' = x.2 + Pi.single i₀ c' from
            funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, hxi₀], multiAbs_add,
            multiAbs_single]
        have hupd_ψ : Function.update (fun i ↦ iteratedDeriv (x.2 i) (ψ i)) i₀
            (iteratedDeriv c' (iteratedDeriv (x.2 i₀) (ψ i₀))) =
            fun i ↦ iteratedDeriv (Function.update x.2 i₀ c' i) (ψ i) :=
          funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, hxi₀]
        have hchoose : multiChoose q₀ x.2 * (q' i₀).choose c' =
            multiChoose q' (Function.update x.2 i₀ c') := by
          dsimp only [multiChoose]
          conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hprod : (∏ i ∈ Finset.univ.erase i₀, (q₀ i).choose (x.2 i)) =
              ∏ i ∈ Finset.univ.erase i₀, (q' i).choose (Function.update x.2 i₀ c' i) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [q₀, Finset.ne_of_mem_erase hi]
          rw [show (q₀ i₀).choose (x.2 i₀) = 1 by simp [q₀, hxi₀], one_mul, hprod,
            Function.update_self, mul_comm]
        have hc'_le : c' ≤ q' i₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc')
        have hj_eq : Pi.single i₀ (q' i₀ - c') + (q₀ - x.2) = q' - Function.update x.2 i₀ c' := by
          ext i; by_cases hi : i = i₀ <;> simp [q₀, hi, hxi₀]
        have hord : 0 + (p - x.1) + multiAbs (Pi.single i₀ (q' i₀ - c') + (q₀ - x.2)) ≤ n := by
          rw [hj_eq, zero_add, multiAbs_sub fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; simpa using hc'_le
            · simpa [Function.update_of_ne hi, q₀] using hx2 i, hupd_abs]; omega
        have hf_mp := mixedPartial_add (l₁ := 0) (l₂ := p - x.1)
          (j₁ := Pi.single i₀ (q' i₀ - c')) (j₂ := q₀ - x.2) hf.1 (by exact_mod_cast hord)
        rw [zero_add, hj_eq] at hf_mp
        rw [hupd_ψ, ← hf_mp, show n' - (q' i₀ - c') =
          n - (p + multiAbs q' - x.1 - multiAbs (Function.update x.2 i₀ c')) by
          dsimp [n']; rw [hq_abs, hupd_abs]; omega]
        dsimp only [coeff]; rw [← hchoose, Nat.cast_mul, hupd_abs,
          show x.1 + (multiAbs x.2 + c') = x.1 + multiAbs x.2 + c' by omega, pow_add]; ring
      rw [hstep1, hih_fn, mixedPartial_finset_sum box₀ (fun x hx ↦ (hterm_prop x hx).1)
        (by simp) pt', Finset.sum_congr rfl fun x hx ↦ (hterm_prop x hx).2, ← Finset.sum_product']
      symm; rw [← Finset.sum_product']
      have hupd_id (b : Fin d → ℕ) : Function.update (Function.update b i₀ 0) i₀ (b i₀) = b :=
        funext fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
      refine Finset.sum_bij' (fun ⟨a, b⟩ _ ↦ ((a, Function.update b i₀ 0), b i₀))
        (fun ⟨⟨a, b₀⟩, c'⟩ _ ↦ (a, Function.update b₀ i₀ c'))
        (fun ⟨a, b⟩ hab ↦ ?_) (fun ⟨⟨a, b₀⟩, c'⟩ hbc ↦ ?_)
        (fun ⟨a, b⟩ _ ↦ Prod.ext rfl (hupd_id b))
        (fun ⟨⟨a, b₀⟩, c'⟩ hbc ↦ by
          have hxi₀ : b₀ i₀ = 0 := (hmem _ (Finset.mem_product.1 hbc).1).2.2
          exact Prod.ext (Prod.ext rfl (funext fun i ↦ by by_cases hi : i = i₀ <;>
            simp [hi, hxi₀])) (Function.update_self i₀ c' b₀))
        (fun ⟨a, b⟩ _ ↦ by dsimp only; rw [hupd_id b])
      · rw [Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset] at hab
        refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hab.1,
          Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_⟩, hab.2 i₀⟩
        rcases eq_or_ne i i₀ with rfl | hi
        · simp [q₀]
        · simpa [Function.update_of_ne hi, q₀] using Finset.mem_range.1 (hab.2 i)
      · rw [Finset.mem_product, Finset.mem_range] at hbc
        obtain ⟨hx1, hx2, _⟩ := hmem _ hbc.1
        refine Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 hx1),
          Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_⟩
        rcases eq_or_ne i i₀ with rfl | hi
        · simpa using hbc.2
        · simpa [Function.update_of_ne hi, q₀] using Nat.lt_succ_iff.2 (hx2 i)
  exact haux d le_rfl q (fun i hi ↦ absurd i.2 (Nat.not_lt.2 hi)) hpq pt

end Lemma1

end Papers.arxiv_2506_02468
