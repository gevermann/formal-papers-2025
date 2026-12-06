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

public import Papers.arxiv_2506_02468.KernelsAndModulus
public import Papers.arxiv_2506_02468.TaylorFormula

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hermite-Type Sampling Kantorovich Operators

Sampling intervals and cubes (`boxInterval`, `boxCube`), product-box Fubini and moment bounds
(`setIntegral_boxCube_prod`, `w_mul_integral_abs_sub_pow_le`, `wd_mul_integral_multiPow_abs_le`),
product-lattice summability helpers (`summable_pi_fintype_prod`, `tsum_pi_fintype_prod`,
`summable_prod_kernel_abs`, `tsum_prod_kernel_eq_one`), and the multivariate Hermite-type sampling
Kantorovich operator (`kantorovichTerm`, `kantorovichHermiteOp`) together with its uniform bound,
well-definedness on `IsMixedCb` and `IsMixedCu`, error representation, and linearity.

## Main declarations

* `boxInterval`, `boxCube`, `setIntegral_boxInterval_eq`, `setIntegral_boxInterval_const`,
  `setIntegral_boxCube_prod`, `setIntegral_boxCube_const`.
* `w_mul_integral_abs_sub_pow_le`, `wd_mul_integral_multiPow_abs_le`, `integral_boxCube_mono_abs`.
* `summable_pi_fintype_prod`, `tsum_pi_fintype_prod`, `summable_prod_kernel_abs`,
  `tsum_prod_kernel_abs_le`, `tsum_prod_kernel_eq_one`.
* `kantorovichTerm`, `kantorovichHermiteOp`, `summable_kantorovichTerm_of_isMixedCb`,
  `abs_kantorovichHermiteOp_le`, `bddAbove_kantorovichHermiteOp_of_isMixedCb`,
  `summable_kantorovichTerm_of_isMixedCu`, `kantorovichHermiteOp_sub_self_eq`,
  `kantorovichHermiteOp_add`, `kantorovichHermiteOp_sub`, `kantorovichHermiteOp_const_smul`.

## Source correspondence

Corresponds to `main.tex` (Section 1.1 and Section 2).

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_02468

private abbrev multiBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.range (m + 1))

section BoxesAndIntegrals

/-- Sampling interval `I_k^w = [k / w, (k + 1) / w]` in `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def boxInterval (w : ℝ) (k : ℤ) : Set ℝ := Set.Icc ((k : ℝ) / w) (((k : ℝ) + 1) / w)

/-- Sampling cube `I_m^w = ∏_{i} [m_i / w, (m_i + 1) / w]` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
def boxCube {d : ℕ} (w : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i : Fin d, v i ∈ boxInterval w (m i)}

/-- Definitional unfolding of `boxInterval`. -/
theorem boxInterval_def (w : ℝ) (k : ℤ) :
    boxInterval w k = Set.Icc ((k : ℝ) / w) (((k : ℝ) + 1) / w) := by rfl

/-- Definitional unfolding of `boxCube`. -/
theorem boxCube_def {d : ℕ} (w : ℝ) (m : Fin d → ℤ) :
    boxCube w m = {v | ∀ i : Fin d, v i ∈ boxInterval w (m i)} := by rfl

/-- Every sampling interval `boxInterval w k` is measurable. -/
theorem measurableSet_boxInterval (w : ℝ) (k : ℤ) : MeasurableSet (boxInterval w k) :=
  measurableSet_Icc

/-- Every sampling cube `boxCube w m` is measurable. -/
theorem measurableSet_boxCube {d : ℕ} (w : ℝ) (m : Fin d → ℤ) : MeasurableSet (boxCube w m) := by
  have heq : boxCube w m = ⋂ i : Fin d, (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ⁻¹'
      boxInterval w (m i) := by
    ext v; simp [boxCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_boxInterval w (m i)).preimage (EuclideanSpace.proj i).continuous.measurable

/-- Every sampling interval `boxInterval w k` is compact. -/
theorem isCompact_boxInterval (w : ℝ) (k : ℤ) : IsCompact (boxInterval w k) := isCompact_Icc

/-- Every sampling cube `boxCube w m` is compact. -/
theorem isCompact_boxCube {d : ℕ} (w : ℝ) (m : Fin d → ℤ) : IsCompact (boxCube w m) := by
  have heq : boxCube w m = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.univ.pi (fun i : Fin d ↦ boxInterval w (m i)) := by
    ext v; constructor
    · intro hv
      refine ⟨EuclideanSpace.equiv (Fin d) ℝ v, fun i _ ↦ hv i, by simp⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact hx i (Set.mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ isCompact_boxInterval w (m i)).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- The set integral over `boxInterval w k` equals the interval integral for `0 < w`. -/
theorem setIntegral_boxInterval_eq {w : ℝ} (hw : 0 < w) (k : ℤ) (g : ℝ → ℝ) :
    ∫ u in boxInterval w k, g u = ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g u := by
  have hle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w := div_le_div_of_nonneg_right (by linarith) hw.le
  rw [intervalIntegral.integral_of_le hle, boxInterval_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Normalization `w * ∫_{I_k^w} 1 = 1` for `0 < w`. -/
theorem setIntegral_boxInterval_const {w : ℝ} (hw : 0 < w) (k : ℤ) :
    w * ∫ _ in boxInterval w k, (1 : ℝ) = 1 := by
  rw [setIntegral_boxInterval_eq hw, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  field_simp; ring

/-- Fubini factorization for product integrands on `boxCube w m`. -/
theorem setIntegral_boxCube_prod {d : ℕ} (w : ℝ) (m : Fin d → ℤ) (g : Fin d → ℝ → ℝ) :
    ∫ v in boxCube w m, ∏ i : Fin d, g i (v i) =
      ∏ i : Fin d, ∫ r in boxInterval w (m i), g i r := by
  rw [← MeasureTheory.integral_indicator (measurableSet_boxCube w m)]
  have hind (v : EuclideanSpace ℝ (Fin d)) :
      (boxCube w m).indicator (fun v ↦ ∏ i : Fin d, g i (v i)) v =
        ∏ i : Fin d, (boxInterval w (m i)).indicator (g i) (v i) := by
    by_cases hv : v ∈ boxCube w m
    · rw [Set.indicator_of_mem hv]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hv i) (g i)).symm
    · rw [Set.indicator_of_notMem hv]
      have hex : ∃ i : Fin d, v i ∉ boxInterval w (m i) := by
        simpa [boxCube] using hv
      obtain ⟨i₀, hi₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ (g i₀))).symm
  simp_rw [hind]
  have hcomp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (g := fun x : Fin d → ℝ ↦ ∏ i : Fin d, (boxInterval w (m i)).indicator (g i) (x i))
  change (∫ v : EuclideanSpace ℝ (Fin d),
    ∏ i : Fin d, (boxInterval w (m i)).indicator (g i)
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v i)) = _
  rw [hcomp, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦
    MeasureTheory.integral_indicator (measurableSet_boxInterval w (m i))

/-- Normalization `w ^ d * ∫_{I_m^w} 1 = 1` for `0 < w`. -/
theorem setIntegral_boxCube_const {d : ℕ} {w : ℝ} (hw : 0 < w) (m : Fin d → ℤ) :
    w ^ d * ∫ _ in boxCube w m, (1 : ℝ) = 1 := by
  have h1 := setIntegral_boxCube_prod w m (fun _ _ ↦ (1 : ℝ))
  simp only [Finset.prod_const_one] at h1
  rw [h1, show w ^ d = ∏ _i : Fin d, w by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ setIntegral_boxInterval_const hw (m i)

private lemma add_pow_le_two_zpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : ℕ) :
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
      have hexp : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      rw [hexp, zpow_natCast, pow_succ]; ring
    linarith

/-- One-dimensional box moment bound on `boxInterval w k`. -/
theorem w_mul_integral_abs_sub_pow_le {w : ℝ} (hw : 0 < w) (l : ℕ) (x : ℝ) (k : ℤ) :
    w * ∫ u in boxInterval w k, |x - u| ^ l ≤
      (2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * (|w * x - k| ^ l + 1) := by
  set C : ℝ := (2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * (|w * x - k| ^ l + 1)
  have hpt : ∀ u ∈ boxInterval w k, |x - u| ^ l ≤ C := fun u hu ↦ by
    have hku : |((k : ℝ) / w) - u| ≤ 1 / w := by
      rw [boxInterval_def, Set.mem_Icc] at hu
      have hsplit : ((k : ℝ) + 1) / w = (k : ℝ) / w + 1 / w := by ring
      have h0 : 0 ≤ 1 / w := by positivity
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hsplit, h0]
    have htri : |x - u| ≤ |x - (k : ℝ) / w| + 1 / w := by
      calc |x - u| = |(x - (k : ℝ) / w) + ((k : ℝ) / w - u)| := by ring_nf
        _ ≤ |x - (k : ℝ) / w| + |(k : ℝ) / w - u| := abs_add_le _ _
        _ ≤ |x - (k : ℝ) / w| + 1 / w := add_le_add le_rfl hku
    have hpow : |x - u| ^ l ≤ (2 : ℝ) ^ ((l : ℤ) - 1) * (|x - (k : ℝ) / w| ^ l + (1 / w) ^ l) :=
      (pow_le_pow_left₀ (abs_nonneg _) htri l).trans
        (add_pow_le_two_zpow (abs_nonneg _) (by positivity) l)
    have hscale : |x - (k : ℝ) / w| = |w * x - k| / w := by
      rw [show x - (k : ℝ) / w = (w * x - k) / w by field_simp, abs_div, abs_of_pos hw]
    refine hpow.trans_eq ?_
    rw [hscale, div_pow, one_div, inv_pow]; dsimp [C]; field_simp
  have hint1 : IntegrableOn (fun u : ℝ ↦ |x - u| ^ l) (boxInterval w k) volume :=
    (((continuous_const.sub continuous_id).abs).pow l).continuousOn.integrableOn_compact
      (isCompact_boxInterval w k)
  have hint2 : IntegrableOn (fun _ : ℝ ↦ C) (boxInterval w k) volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_boxInterval w k)
  have hle := MeasureTheory.setIntegral_mono_on hint1 hint2 (measurableSet_boxInterval w k) hpt
  have hmul := mul_le_mul_of_nonneg_left hle hw.le
  refine hmul.trans_eq ?_
  rw [show (fun _ : ℝ ↦ C) = fun _ ↦ C * (1 : ℝ) by ext; ring,
    MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm w C, mul_assoc,
    setIntegral_boxInterval_const hw k, mul_one]

/-- Multivariate box moment bound on `boxCube w m`. -/
theorem wd_mul_integral_multiPow_abs_le {d : ℕ} {w : ℝ} (hw : 0 < w) (j : Fin d → ℕ)
    (y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    w ^ d * ∫ v in boxCube w m, multiPow (fun i ↦ |y i - v i|) j ≤
      (2 : ℝ) ^ ((multiAbs j : ℤ) - d) / w ^ multiAbs j *
        ∏ i : Fin d, (|w * y i - m i| ^ (j i) + 1) := by
  simp_rw [multiPow_def]
  rw [setIntegral_boxCube_prod w m (fun i r ↦ |y i - r| ^ j i),
    show w ^ d = ∏ _i : Fin d, w by simp, ← Finset.prod_mul_distrib]
  have hle : (∏ i : Fin d, (w * ∫ r in boxInterval w (m i), |y i - r| ^ j i)) ≤
      ∏ i : Fin d, ((2 : ℝ) ^ ((j i : ℤ) - 1) / w ^ j i * (|w * y i - m i| ^ j i + 1)) :=
    Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg hw.le
        (MeasureTheory.setIntegral_nonneg (measurableSet_boxInterval w (m i))
          fun _ _ ↦ by positivity))
      (fun i _ ↦ w_mul_integral_abs_sub_pow_le hw (j i) (y i) (m i))
  have hzsum : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (2 : ℝ) ^ ((j i : ℤ) - 1)) = (2 : ℝ) ^ ∑ i ∈ s, ((j i : ℤ) - 1) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert _ _ hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (by norm_num)]
  refine hle.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, hzsum, Finset.prod_pow_eq_pow_sum]
  congr 1; congr 1; congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, multiAbs_def, Nat.cast_sum]

private lemma continuousOn_boxCube_integral {d : ℕ} (w : ℝ) (k : ℤ) (m : Fin d → ℤ)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContinuousOn F (boxInterval w k ×ˢ boxCube w m)) :
    ContinuousOn (fun u ↦ ∫ v in boxCube w m, F (u, v)) (boxInterval w k) := by
  have hcomp : IsCompact (boxInterval w k ×ˢ boxCube w m) :=
    (isCompact_boxInterval w k).prod (isCompact_boxCube w m)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF
  have : IsFiniteMeasure (volume.restrict (boxCube w m)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_boxCube w m).measure_lt_top⟩
  intro u₀ hu₀
  have hcont_sub : Continuous (fun u : boxInterval w k ↦ ∫ v in boxCube w m, F (u.1, v)) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · intro u
      exact (hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv ↦ ⟨u.2, hv⟩)).aestronglyMeasurable (measurableSet_boxCube w m)
    · intro u
      refine (ae_restrict_iff' (measurableSet_boxCube w m)).2 (Eventually.of_forall fun v hv ↦ ?_)
      exact hM (u.1, v) ⟨u.2, hv⟩
    · refine (ae_restrict_iff' (measurableSet_boxCube w m)).2 (Eventually.of_forall fun v hv ↦ ?_)
      exact hF.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun u ↦ ⟨u.2, hv⟩
  exact (continuousOn_iff_continuous_domRestrict.2 hcont_sub) u₀ hu₀

/-- Integrability of `u ↦ ∫ v in boxCube w m, F (u, v)` on `boxInterval w k` for continuous `F`. -/
theorem integrableOn_boxInterval_integral_boxCube {d : ℕ} (w : ℝ) (k : ℤ) (m : Fin d → ℤ)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContinuousOn F (boxInterval w k ×ˢ boxCube w m)) :
    IntegrableOn (fun u ↦ ∫ v in boxCube w m, F (u, v)) (boxInterval w k) volume :=
  (continuousOn_boxCube_integral w k m hF).integrableOn_compact (isCompact_boxInterval w k)

/-- Absolute-value monotonicity for the iterated box integral over `boxInterval w k ×ˢ boxCube w m`.
-/
theorem integral_boxCube_mono_abs {d : ℕ} (w : ℝ) (k : ℤ) (m : Fin d → ℤ)
    {F G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContinuousOn F (boxInterval w k ×ˢ boxCube w m))
    (hG : ContinuousOn G (boxInterval w k ×ˢ boxCube w m))
    (hFG : ∀ u ∈ boxInterval w k, ∀ v ∈ boxCube w m, |F (u, v)| ≤ G (u, v)) :
    |∫ u in boxInterval w k, ∫ v in boxCube w m, F (u, v)| ≤
      ∫ u in boxInterval w k, ∫ v in boxCube w m, G (u, v) := by
  have habs : |∫ u in boxInterval w k, ∫ v in boxCube w m, F (u, v)| ≤
      ∫ u in boxInterval w k, |∫ v in boxCube w m, F (u, v)| := by
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (fun u ↦ ∫ v in boxCube w m, F (u, v))
  refine habs.trans (MeasureTheory.setIntegral_mono_on
    ((continuousOn_boxCube_integral w k m hF).abs.integrableOn_compact (isCompact_boxInterval w k))
    (integrableOn_boxInterval_integral_boxCube w k m hG) (measurableSet_boxInterval w k)
    fun u hu ↦ ?_)
  have habs2 : |∫ v in boxCube w m, F (u, v)| ≤ ∫ v in boxCube w m, |F (u, v)| := by
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (fun v ↦ F (u, v))
  have hFu : ContinuousOn (fun v ↦ F (u, v)) (boxCube w m) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦ ⟨hu, hv⟩
  have hGu : ContinuousOn (fun v ↦ G (u, v)) (boxCube w m) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦ ⟨hu, hv⟩
  exact habs2.trans (MeasureTheory.setIntegral_mono_on
    (hFu.abs.integrableOn_compact (isCompact_boxCube w m))
    (hGu.integrableOn_compact (isCompact_boxCube w m))
    (measurableSet_boxCube w m) fun v hv ↦ hFG u hu v hv)

/-- Normalization `w ^ (d + 1) * ∫_{I_k^w} ∫_{I_m^w} c = c` for `0 < w`. -/
theorem w_pow_mul_double_boxIntegral_const {d : ℕ} {w : ℝ} (hw : 0 < w) (k : ℤ) (m : Fin d → ℤ)
    (c : ℝ) : w ^ (d + 1) * ∫ _ in boxInterval w k, ∫ _ in boxCube w m, c = c := by
  have hinner : (∫ _ in boxCube w m, c) = c * ∫ _ in boxCube w m, (1 : ℝ) := by
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ c * (1 : ℝ) by ext; ring,
      MeasureTheory.integral_const_mul]
  have houter : (∫ _ in boxInterval w k, ∫ _ in boxCube w m, c) =
      (∫ _ in boxInterval w k, (1 : ℝ)) * (c * ∫ _ in boxCube w m, (1 : ℝ)) := by
    simp_rw [hinner]
    rw [show (fun _ : ℝ ↦ c * ∫ _ in boxCube w m, (1 : ℝ)) =
        fun _ ↦ (1 : ℝ) * (c * ∫ _ in boxCube w m, (1 : ℝ)) by ext; ring,
      MeasureTheory.integral_mul_const]
  rw [houter, pow_succ]
  have h1 := setIntegral_boxInterval_const hw k
  have h2 := setIntegral_boxCube_const hw m
  calc w ^ d * w * ((∫ _ in boxInterval w k, (1 : ℝ)) * (c * ∫ _ in boxCube w m, (1 : ℝ)))
    _ = c * (w * ∫ _ in boxInterval w k, (1 : ℝ)) * (w ^ d * ∫ _ in boxCube w m, (1 : ℝ)) := by
        ring
    _ = c := by rw [h1, h2]; ring

/-- Additivity of the iterated box integral for continuous integrands. -/
theorem double_boxIntegral_add {d : ℕ} (w : ℝ) (k : ℤ) (m : Fin d → ℤ)
    {F G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContinuousOn F (boxInterval w k ×ˢ boxCube w m))
    (hG : ContinuousOn G (boxInterval w k ×ˢ boxCube w m)) :
    (∫ u in boxInterval w k, ∫ v in boxCube w m, (F (u, v) + G (u, v))) =
      (∫ u in boxInterval w k, ∫ v in boxCube w m, F (u, v)) +
        ∫ u in boxInterval w k, ∫ v in boxCube w m, G (u, v) := by
  have hpt : Set.EqOn (fun u ↦ ∫ v in boxCube w m, (F (u, v) + G (u, v)))
      (fun u ↦ (∫ v in boxCube w m, F (u, v)) + ∫ v in boxCube w m, G (u, v))
      (boxInterval w k) := fun u hu ↦
    MeasureTheory.integral_add
      ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨hu, hv⟩).integrableOn_compact (isCompact_boxCube w m))
      ((hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨hu, hv⟩).integrableOn_compact (isCompact_boxCube w m))
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxInterval w k) hpt,
    MeasureTheory.integral_add (integrableOn_boxInterval_integral_boxCube w k m hF)
      (integrableOn_boxInterval_integral_boxCube w k m hG)]

/-- Subtractivity of the iterated box integral for continuous integrands. -/
theorem double_boxIntegral_sub {d : ℕ} (w : ℝ) (k : ℤ) (m : Fin d → ℤ)
    {F G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContinuousOn F (boxInterval w k ×ˢ boxCube w m))
    (hG : ContinuousOn G (boxInterval w k ×ˢ boxCube w m)) :
    (∫ u in boxInterval w k, ∫ v in boxCube w m, (F (u, v) - G (u, v))) =
      (∫ u in boxInterval w k, ∫ v in boxCube w m, F (u, v)) -
        ∫ u in boxInterval w k, ∫ v in boxCube w m, G (u, v) := by
  have hpt : Set.EqOn (fun u ↦ ∫ v in boxCube w m, (F (u, v) - G (u, v)))
      (fun u ↦ (∫ v in boxCube w m, F (u, v)) - ∫ v in boxCube w m, G (u, v))
      (boxInterval w k) := fun u hu ↦
    MeasureTheory.integral_sub
      ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨hu, hv⟩).integrableOn_compact (isCompact_boxCube w m))
      ((hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨hu, hv⟩).integrableOn_compact (isCompact_boxCube w m))
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxInterval w k) hpt,
    MeasureTheory.integral_sub (integrableOn_boxInterval_integral_boxCube w k m hF)
      (integrableOn_boxInterval_integral_boxCube w k m hG)]

/-- Finite-sum linearity of the iterated box integral for continuous integrands. -/
theorem double_boxIntegral_finset_sum {d : ℕ} {ι : Type*} (w : ℝ) (k : ℤ) (m : Fin d → ℤ)
    (s : Finset ι) {F : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ a ∈ s, ContinuousOn (F a) (boxInterval w k ×ˢ boxCube w m)) :
    (∫ u in boxInterval w k, ∫ v in boxCube w m, ∑ a ∈ s, F a (u, v)) =
      ∑ a ∈ s, ∫ u in boxInterval w k, ∫ v in boxCube w m, F a (u, v) := by
  have hpt : Set.EqOn (fun u ↦ ∫ v in boxCube w m, ∑ a ∈ s, F a (u, v))
      (fun u ↦ ∑ a ∈ s, ∫ v in boxCube w m, F a (u, v)) (boxInterval w k) := fun u hu ↦
    MeasureTheory.integral_finsetSum s fun a ha ↦
      ((hF a ha).comp (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨hu, hv⟩).integrableOn_compact (isCompact_boxCube w m)
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxInterval w k) hpt,
    MeasureTheory.integral_finsetSum s fun a ha ↦
      integrableOn_boxInterval_integral_boxCube w k m (hF a ha)]

end BoxesAndIntegrals

section ProductSummability

/-- Absolute summability of products over `Fin d → ℤ` from coordinatewise absolute summability. -/
theorem summable_abs_pi_fintype_prod {d : ℕ} {g : Fin d → ℤ → ℝ}
    (hg : ∀ i : Fin d, Summable fun r : ℤ ↦ |g i r|) :
    Summable fun m : Fin d → ℤ ↦ |∏ i : Fin d, g i (m i)| := by
  induction d with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)
    rw [← e.summable_iff]
    have hpt (p : ℤ × (Fin d → ℤ)) :
        |∏ i : Fin (d + 1), g i (e p i)| = |g 0 p.1| * |∏ i : Fin d, g i.succ (p.2 i)| := by
      rw [Fin.prod_univ_succ, abs_mul]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [Function.comp_def, hpt]
    have h0 : Summable fun r : ℤ ↦ ‖|g 0 r|‖ := by simpa only [Real.norm_eq_abs, abs_abs] using hg 0
    have h1 : Summable fun m : Fin d → ℤ ↦ ‖|∏ i : Fin d, g i.succ (m i)|‖ := by
      simpa only [Real.norm_eq_abs, abs_abs] using ih fun i ↦ hg i.succ
    exact summable_mul_of_summable_norm h0 h1

/-- Summability of products over `Fin d → ℤ` from coordinatewise absolute summability. -/
theorem summable_pi_fintype_prod {d : ℕ} {g : Fin d → ℤ → ℝ}
    (hg : ∀ i : Fin d, Summable fun r : ℤ ↦ |g i r|) :
    Summable fun m : Fin d → ℤ ↦ ∏ i : Fin d, g i (m i) :=
  .of_abs (summable_abs_pi_fintype_prod hg)

/-- Fubini factorization of `∑' m : Fin d → ℤ, ∏ i, g i (m i)` under coordinatewise absolute
summability. -/
theorem tsum_pi_fintype_prod {d : ℕ} {g : Fin d → ℤ → ℝ}
    (hg : ∀ i : Fin d, Summable fun r : ℤ ↦ |g i r|) :
    (∑' m : Fin d → ℤ, ∏ i : Fin d, g i (m i)) = ∏ i : Fin d, ∑' r : ℤ, g i r := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)
    rw [← e.tsum_eq]
    have hpt (p : ℤ × (Fin d → ℤ)) :
        (∏ i : Fin (d + 1), g i (e p i)) = g 0 p.1 * ∏ i : Fin d, g i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [hpt]
    have h0 : Summable fun r : ℤ ↦ ‖g 0 r‖ := by simpa only [Real.norm_eq_abs] using hg 0
    have h1 : Summable fun m : Fin d → ℤ ↦ ‖∏ i : Fin d, g i.succ (m i)‖ := by
      simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod fun i ↦ hg i.succ
    rw [← tsum_mul_tsum_of_summable_norm h0 h1, ih fun i ↦ hg i.succ, Fin.prod_univ_succ]

private lemma summable_kernel_pow_add_one {g : ℝ → ℝ} {l n : ℕ} (hl : l ≤ n)
    (hg : ∀ r ≤ n, eAbsMoment g r < ∞) (u : ℝ) :
    Summable fun k : ℤ ↦ |g (u - k)| * (|u - k| ^ l + 1) := by
  have h1 := summable_of_eAbsMoment_lt_top (hg l hl) u
  have h0 := summable_of_eAbsMoment_lt_top (hg 0 (Nat.zero_le n)) u
  convert h1.add h0 using 1
  ext k; simp only [pow_zero, one_mul]; ring

private lemma tsum_kernel_pow_add_one_le {g : ℝ → ℝ} {l n : ℕ} (hl : l ≤ n)
    (hg : ∀ r ≤ n, eAbsMoment g r < ∞) (u : ℝ) :
    (∑' k : ℤ, |g (u - k)| * (|u - k| ^ l + 1)) ≤ absMoment g l + absMoment g 0 := by
  have h1 := summable_of_eAbsMoment_lt_top (hg l hl) u
  have h0 := summable_of_eAbsMoment_lt_top (hg 0 (Nat.zero_le n)) u
  have heq : (fun k : ℤ ↦ |g (u - k)| * (|u - k| ^ l + 1)) =
      fun k : ℤ ↦ |u - k| ^ l * |g (u - k)| + |u - k| ^ 0 * |g (u - k)| := by
    ext k; simp only [pow_zero, one_mul]; ring
  rw [heq, h1.tsum_add h0]
  exact add_le_add
    (tsum_abs_le_absMoment_of_eAbsMoment_lt_top (hg l hl) u)
    (tsum_abs_le_absMoment_of_eAbsMoment_lt_top (hg 0 (Nat.zero_le n)) u)

/-- Summability of weighted product-kernel absolute series over `ℤ × (Fin d → ℤ)`. -/
theorem summable_prod_kernel_abs {d n l : ℕ} {j : Fin d → ℕ} (hlj : l + multiAbs j ≤ n)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : ∀ r ≤ n, eAbsMoment g r < ∞)
    (hh : ∀ i : Fin d, ∀ r ≤ n, eAbsMoment (h i) r < ∞)
    (w x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦
      |g (w * x - km.1)| * (∏ i : Fin d, |h i (w * y i - km.2 i)|) *
        (|w * x - km.1| ^ l + 1) * ∏ i : Fin d, (|w * y i - km.2 i| ^ (j i) + 1) := by
  have hpt (km : ℤ × (Fin d → ℤ)) :
      |g (w * x - km.1)| * (∏ i : Fin d, |h i (w * y i - km.2 i)|) *
        (|w * x - km.1| ^ l + 1) * ∏ i : Fin d, (|w * y i - km.2 i| ^ (j i) + 1) =
        (|g (w * x - km.1)| * (|w * x - km.1| ^ l + 1)) *
          ∏ i : Fin d, (|h i (w * y i - km.2 i)| * (|w * y i - km.2 i| ^ (j i) + 1)) := by
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hpt]
  have h1 : Summable fun k : ℤ ↦ ‖|g (w * x - k)| * (|w * x - k| ^ l + 1)‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ |g (w * x - _)| * (|w * x - _| ^ l + 1))] using
      summable_kernel_pow_add_one (by omega : l ≤ n) hg (w * x)
  have h2 : Summable fun m : Fin d → ℤ ↦
      ‖∏ i : Fin d, (|h i (w * y i - m i)| * (|w * y i - m i| ^ (j i) + 1))‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod
      (g := fun i r ↦ |h i (w * y i - r)| * (|w * y i - r| ^ (j i) + 1)) fun i ↦ by
        simpa only [abs_of_nonneg (by positivity :
          0 ≤ |h i (w * y i - _)| * (|w * y i - _| ^ (j i) + 1))] using
          summable_kernel_pow_add_one ((le_multiAbs j i).trans (by omega)) (hh i) (w * y i)
  exact summable_mul_of_summable_norm h1 h2

/-- Upper bound for the weighted product-kernel absolute series in terms of `absMoment`. -/
theorem tsum_prod_kernel_abs_le {d n l : ℕ} {j : Fin d → ℕ} (hlj : l + multiAbs j ≤ n)
    {g : ℝ → ℝ} {h : Fin d → ℝ → ℝ} (hg : ∀ r ≤ n, eAbsMoment g r < ∞)
    (hh : ∀ i : Fin d, ∀ r ≤ n, eAbsMoment (h i) r < ∞)
    (w x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (∑' km : ℤ × (Fin d → ℤ),
      |g (w * x - km.1)| * (∏ i : Fin d, |h i (w * y i - km.2 i)|) *
        (|w * x - km.1| ^ l + 1) * ∏ i : Fin d, (|w * y i - km.2 i| ^ (j i) + 1)) ≤
      (absMoment g l + absMoment g 0) *
        ∏ i : Fin d, (absMoment (h i) (j i) + absMoment (h i) 0) := by
  have hpt (km : ℤ × (Fin d → ℤ)) :
      |g (w * x - km.1)| * (∏ i : Fin d, |h i (w * y i - km.2 i)|) *
        (|w * x - km.1| ^ l + 1) * ∏ i : Fin d, (|w * y i - km.2 i| ^ (j i) + 1) =
        (|g (w * x - km.1)| * (|w * x - km.1| ^ l + 1)) *
          ∏ i : Fin d, (|h i (w * y i - km.2 i)| * (|w * y i - km.2 i| ^ (j i) + 1)) := by
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hpt]
  have h1 : Summable fun k : ℤ ↦ ‖|g (w * x - k)| * (|w * x - k| ^ l + 1)‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ |g (w * x - _)| * (|w * x - _| ^ l + 1))] using
      summable_kernel_pow_add_one (by omega : l ≤ n) hg (w * x)
  have h2_coord (i : Fin d) : Summable fun r : ℤ ↦
      abs (|h i (w * y i - r)| * (|w * y i - r| ^ (j i) + 1)) := by
    simpa only [abs_of_nonneg (by positivity :
      0 ≤ |h i (w * y i - _)| * (|w * y i - _| ^ (j i) + 1))] using
      summable_kernel_pow_add_one ((le_multiAbs j i).trans (by omega)) (hh i) (w * y i)
  have h2 : Summable fun m : Fin d → ℤ ↦
      ‖∏ i : Fin d, (|h i (w * y i - m i)| * (|w * y i - m i| ^ (j i) + 1))‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod h2_coord
  rw [← tsum_mul_tsum_of_summable_norm h1 h2, tsum_pi_fintype_prod h2_coord]
  exact mul_le_mul (tsum_kernel_pow_add_one_le (by omega : l ≤ n) hg (w * x))
    (Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg fun _ ↦ by positivity) fun i _ ↦
      tsum_kernel_pow_add_one_le ((le_multiAbs j i).trans (by omega)) (hh i) (w * y i))
    (Finset.prod_nonneg fun i _ ↦ tsum_nonneg fun _ ↦ by positivity)
    (add_nonneg (absMoment_nonneg _ _) (absMoment_nonneg _ _))

/-- Summability of the product kernel `φ(wx - k) ∏_i ψ_i(wy_i - m_i)` under order-`0` moment
series. -/
theorem summable_prod_kernel {d : ℕ} {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ : HasMomentSeries φ 0) (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) 0)
    (w x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦
      φ (w * x - km.1) * ∏ i : Fin d, ψ i (w * y i - km.2 i) := by
  have h1 : Summable fun k : ℤ ↦ ‖φ (w * x - k)‖ := by
    simpa only [Real.norm_eq_abs, pow_zero, one_mul] using hφ.1 (w * x)
  have h2 : Summable fun m : Fin d → ℤ ↦ ‖∏ i : Fin d, ψ i (w * y i - m i)‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod
      (g := fun i r ↦ ψ i (w * y i - r)) fun i ↦ by
        simpa only [pow_zero, one_mul] using (hψ i).1 (w * y i)
  exact summable_mul_of_summable_norm h1 h2

/-- Partition-of-unity identity `∑' (k, m), φ(wx - k) ∏_i ψ_i(wy_i - m_i) = 1` for order-`0`
kernels. -/
theorem tsum_prod_kernel_eq_one {d : ℕ} {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ}
    (hφ : IsKernelOfOrder φ 0) (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) 0)
    (w x : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (∑' km : ℤ × (Fin d → ℤ), φ (w * x - km.1) * ∏ i : Fin d, ψ i (w * y i - km.2 i)) = 1 := by
  have h1 : Summable fun k : ℤ ↦ ‖φ (w * x - k)‖ := by
    simpa only [Real.norm_eq_abs, pow_zero, one_mul] using hφ.2.2.1 (w * x)
  have h2_coord (i : Fin d) : Summable fun r : ℤ ↦ |ψ i (w * y i - r)| := by
    simpa only [pow_zero, one_mul] using (hψ i).2.2.1 (w * y i)
  have h2 : Summable fun m : Fin d → ℤ ↦ ‖∏ i : Fin d, ψ i (w * y i - m i)‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_pi_fintype_prod h2_coord
  rw [← tsum_mul_tsum_of_summable_norm h1 h2, tsum_pi_fintype_prod h2_coord, hφ.2.1 (w * x),
    one_mul]
  exact Finset.prod_eq_one fun i _ ↦ (hψ i).2.1 (w * y i)

end ProductSummability

section KantorovichOperator

/-- Single lattice term `(k, m)` of the multivariate Hermite-type sampling Kantorovich operator. -/
@[nolint defsWithUnderscore]
def kantorovichTerm (d n : ℕ) (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (km : ℤ × (Fin d → ℤ)) : ℝ :=
  φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
    (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, taylorPoly d n f (u, v) p)

/-- Multivariate Hermite-type sampling Kantorovich operator `K_{n,w}^{φ,ψ} f (x, y)`. -/
@[nolint defsWithUnderscore]
def kantorovichHermiteOp (d n : ℕ) (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' km : ℤ × (Fin d → ℤ), kantorovichTerm d n w φ ψ f p km

/-- Definitional unfolding of `kantorovichTerm`. -/
theorem kantorovichTerm_def (d n : ℕ) (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (km : ℤ × (Fin d → ℤ)) :
    kantorovichTerm d n w φ ψ f p km =
      φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          taylorPoly d n f (u, v) p) := by rfl

/-- Definitional unfolding of `kantorovichHermiteOp`. -/
theorem kantorovichHermiteOp_def (d n : ℕ) (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ f p =
      ∑' km : ℤ × (Fin d → ℤ), kantorovichTerm d n w φ ψ f p km := by rfl

/-- Continuity of `q ↦ taylorPoly d n f q p` in the expansion center `q` for `C^n` functions. -/
theorem continuous_taylorPoly_center {d n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ taylorPoly d n f q p) := by
  simp only [taylorPoly_def]
  refine continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  split_ifs with hlj
  · have hmp : Continuous (mixedPartial l j f) :=
      contDiff_zero.1 (mixedPartial_contDiff (m := 0) l j hf (by norm_cast; omega))
    exact (((continuous_const.mul hmp).mul ((continuous_const.sub continuous_fst).pow l)).mul
      (continuous_finsetProd _ fun i _ ↦
        ((continuous_const.sub ((EuclideanSpace.proj i).continuous.comp continuous_snd)).pow
          (j i))))
  · exact continuous_const

private lemma w_pow_mul_double_boxIntegral_pow_le {d : ℕ} {w : ℝ} (hw : 0 < w)
    (l : ℕ) (j : Fin d → ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) :
    w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j) ≤
      ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
        (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1) := by
  have hfac : (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
        (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) =
      (∫ u in boxInterval w km.1, |p.1 - u| ^ l) *
        ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j := by
    simp_rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  rw [hfac, show w ^ (d + 1) * ((∫ u in boxInterval w km.1, |p.1 - u| ^ l) *
      ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j) =
      (w * ∫ u in boxInterval w km.1, |p.1 - u| ^ l) *
        (w ^ d * ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j) by
      rw [pow_succ]; ring]
  have h1 := w_mul_integral_abs_sub_pow_le hw l p.1 km.1
  have h2 := wd_mul_integral_multiPow_abs_le hw j p.2 km.2
  have h10 : 0 ≤ w * ∫ u in boxInterval w km.1, |p.1 - u| ^ l :=
    mul_nonneg hw.le (MeasureTheory.setIntegral_nonneg (measurableSet_boxInterval w km.1)
      fun _ _ ↦ by positivity)
  have h20 : 0 ≤ w ^ d * ∫ v in boxCube w km.2, multiPow (fun i ↦ |p.2 i - v i|) j :=
    mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg (measurableSet_boxCube w km.2)
      fun _ _ ↦ multiPow_nonneg (fun _ ↦ abs_nonneg _) j)
  refine (mul_le_mul h1 h2 h20 (by positivity)).trans_eq ?_
  have hz : (2 : ℝ) ^ ((l : ℤ) - 1) * (2 : ℝ) ^ ((multiAbs j : ℤ) - d) =
      (2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  rw [pow_add]
  calc ((2 : ℝ) ^ ((l : ℤ) - 1) / w ^ l * (|w * p.1 - km.1| ^ l + 1)) *
        ((2 : ℝ) ^ ((multiAbs j : ℤ) - d) / w ^ multiAbs j *
          ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
    _ = (((2 : ℝ) ^ ((l : ℤ) - 1) * (2 : ℝ) ^ ((multiAbs j : ℤ) - d)) /
          (w ^ l * w ^ multiAbs j)) * (|w * p.1 - km.1| ^ l + 1) *
          ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1) := by ring
    _ = _ := by rw [hz]

private lemma abs_kantorovichTerm_le_sum {d n : ℕ} {w : ℝ} (hw : 0 < w)
    (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsMixedCb d n f) (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) :
    |kantorovichTerm d n w φ ψ f p km| ≤
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
        if l + multiAbs j ≤ n then
          (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
            ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
            supNorm (mixedPartial l j f) *
            (|φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) *
              (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
        else 0 := by
  let c l j : ℝ :=
    (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * supNorm (mixedPartial l j f)
  let G (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
      if l + multiAbs j ≤ n then c l j * (|p.1 - q.1| ^ l * multiPow (fun i ↦ |p.2 i - q.2 i|) j)
      else 0
  have hcont_term l j : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      if l + multiAbs j ≤ n then c l j * (|p.1 - q.1| ^ l * multiPow (fun i ↦ |p.2 i - q.2 i|) j)
      else 0 := by
    split_ifs
    · exact continuous_const.mul (((continuous_const.sub continuous_fst).abs.pow l).mul
        (continuous_finsetProd _ fun i _ ↦
          ((continuous_const.sub ((EuclideanSpace.proj i).continuous.comp continuous_snd)).abs.pow
            (j i))))
    · exact continuous_const
  have hG_cont : Continuous G :=
    continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun j _ ↦ hcont_term l j
  have hpt : ∀ u ∈ boxInterval w km.1, ∀ v ∈ boxCube w km.2,
      |taylorPoly d n f (u, v) p| ≤ G (u, v) := fun u _ v _ ↦ by
    rw [taylorPoly_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    split_ifs with hlj
    · dsimp only [c]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))), abs_pow, abs_multiPow,
        mul_assoc (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ)) * _)]
      have hsup := abs_le_supNorm (hf.2 l j hlj).2 (u, v)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup (by positivity))
        (mul_nonneg (pow_nonneg (abs_nonneg _) l) (multiPow_nonneg (fun _ ↦ abs_nonneg _) j))
    · simp
  have hint := integral_boxCube_mono_abs w km.1 km.2
    (continuous_taylorPoly_center hf.1 p).continuousOn hG_cont.continuousOn hpt
  have hK0 : 0 ≤ |φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) := by
    exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have habs_term : |kantorovichTerm d n w φ ψ f p km| ≤
      (|φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, G (u, v)) := by
    rw [kantorovichTerm_def, abs_mul, abs_mul, abs_mul, Finset.abs_prod,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ (d + 1))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity)) hK0
  refine habs_term.trans ?_
  have hsum_int : (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, G (u, v)) =
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
        ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          if l + multiAbs j ≤ n then c l j * (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)
          else 0 := by
    dsimp only [G]
    rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun l _ ↦
      (continuous_finsetSum _ fun j _ ↦ hcont_term l j).continuousOn]
    exact Finset.sum_congr rfl fun l _ ↦
      double_boxIntegral_finset_sum w km.1 km.2 _ fun j _ ↦ (hcont_term l j).continuousOn
  rw [hsum_int, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hlj
  · have hc_int :
        (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          c l j * (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) =
        c l j * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j) := by
      have hin (u : ℝ) :
          (∫ v in boxCube w km.2,
            c l j * (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) =
          c l j * ∫ v in boxCube w km.2,
            (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j) :=
        MeasureTheory.integral_const_mul _ _
      simp_rw [hin, MeasureTheory.integral_const_mul]
    rw [hc_int]
    have hmom := w_pow_mul_double_boxIntegral_pow_le hw l j p km
    have hc0 : 0 ≤ c l j := mul_nonneg (by positivity) (supNorm_nonneg _)
    calc (|φ (w * p.1 - km.1)| * ∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) *
          (w ^ (d + 1) * (c l j * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)))
      _ = (|φ (w * p.1 - km.1)| * ∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) * c l j *
            (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
              (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) := by ring
      _ ≤ (|φ (w * p.1 - km.1)| * ∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) * c l j *
            (((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
              (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) :=
          mul_le_mul_of_nonneg_left hmom (mul_nonneg hK0 hc0)
      _ = (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
            ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
            supNorm (mixedPartial l j f) *
            (|φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) *
              (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) := by
          dsimp [c]; ring
  · simp

/-- Absolute summability of `kantorovichTerm` for `f ∈ IsMixedCb d n`. -/
theorem summable_abs_kantorovichTerm_of_isMixedCb {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦ |kantorovichTerm d n w φ ψ f p km| := by
  have hφe : ∀ r ≤ n, eAbsMoment φ r < ∞ := fun r hr ↦ (hφ.mono hr).eAbsMoment_lt_top
  have hψe : ∀ i, ∀ r ≤ n, eAbsMoment (ψ i) r < ∞ := fun i r hr ↦ ((hψ i).mono hr).eAbsMoment_lt_top
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (abs_kantorovichTerm_le_sum hw φ ψ hf p) ?_
  refine summable_sum fun l _ ↦ summable_sum fun j _ ↦ ?_
  split_ifs with hlj
  · exact (summable_prod_kernel_abs hlj hφe hψe w p.1 p.2).mul_left _
  · exact summable_zero

/-- Well-definedness (summability) of `kantorovichTerm` for `f ∈ IsMixedCb d n`. -/
theorem summable_kantorovichTerm_of_isMixedCb {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦ kantorovichTerm d n w φ ψ f p km :=
  .of_abs (summable_abs_kantorovichTerm_of_isMixedCb hw hφ hψ hf p)

/-- Uniform pointwise bound for the Hermite-type sampling Kantorovich operator on `IsMixedCb d n`.
-/
theorem abs_kantorovichHermiteOp_le {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    |kantorovichHermiteOp d n w φ ψ f p| ≤
      ∑ l ∈ Finset.range (n + 1),
        ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (n + 1)),
          if l + multiAbs j ≤ n then
            (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
              ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
              supNorm (mixedPartial l j f) * (absMoment φ l + absMoment φ 0) *
              ∏ i : Fin d, (absMoment (ψ i) (j i) + absMoment (ψ i) 0)
          else 0 := by
  have hφe : ∀ r ≤ n, eAbsMoment φ r < ∞ := fun r hr ↦ (hφ.mono hr).eAbsMoment_lt_top
  have hψe : ∀ i, ∀ r ≤ n, eAbsMoment (ψ i) r < ∞ := fun i r hr ↦ ((hψ i).mono hr).eAbsMoment_lt_top
  let B l j (km : ℤ × (Fin d → ℤ)) : ℝ :=
    if l + multiAbs j ≤ n then
      (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
        ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
        supNorm (mixedPartial l j f) *
        (|φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) *
          (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
    else 0
  have hBs l j : Summable (B l j) := by
    dsimp only [B]; split_ifs with hlj
    · exact (summable_prod_kernel_abs hlj hφe hψe w p.1 p.2).mul_left _
    · exact summable_zero
  have habs_s := summable_abs_kantorovichTerm_of_isMixedCb hw hφ hψ hf p
  have hnorm : Summable fun km : ℤ × (Fin d → ℤ) ↦ ‖kantorovichTerm d n w φ ψ f p km‖ := by
    simpa only [Real.norm_eq_abs] using habs_s
  have h1 : |kantorovichHermiteOp d n w φ ψ f p| ≤
      ∑' km : ℤ × (Fin d → ℤ), |kantorovichTerm d n w φ ψ f p km| := by
    simpa only [kantorovichHermiteOp_def, Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm hnorm
  refine h1.trans ((habs_s.tsum_le_tsum (abs_kantorovichTerm_le_sum hw φ ψ hf p)
    (summable_sum fun l _ ↦ summable_sum fun j _ ↦ hBs l j)).trans ?_)
  rw [Summable.tsum_finsetSum fun l _ ↦ summable_sum fun j _ ↦ hBs l j]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [Summable.tsum_finsetSum fun j _ ↦ hBs l j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [B]; split_ifs with hlj
  · rw [tsum_mul_left]
    have hcoeff : 0 ≤ (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
        ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
        supNorm (mixedPartial l j f) :=
      mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity) (by positivity)))
        (supNorm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (tsum_prod_kernel_abs_le hlj hφe hψe w p.1 p.2)
      hcoeff).trans_eq (by ring)
  · simp

/-- Global boundedness of `kantorovichHermiteOp d n w φ ψ f` for `f ∈ IsMixedCb d n`. -/
theorem bddAbove_kantorovichHermiteOp_of_isMixedCb {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f) :
    BddAbove (Set.range fun p ↦ |kantorovichHermiteOp d n w φ ψ f p|) :=
  ⟨_, Set.forall_mem_range.2 fun p ↦ abs_kantorovichHermiteOp_le hw hφ hψ hf p⟩

private lemma kantorovichTerm_eq_sub_self_add {d n : ℕ} {w : ℝ} (hw : 0 < w)
    (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) :
    kantorovichTerm d n w φ ψ f p km =
      φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p)) +
      f p * (φ (w * p.1 - km.1) * ∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) := by
  rw [kantorovichTerm_def,
    double_boxIntegral_sub w km.1 km.2 (continuous_taylorPoly_center hf p).continuousOn
      continuous_const.continuousOn,
    mul_sub, w_pow_mul_double_boxIntegral_const hw km.1 km.2 (f p)]
  ring

/-- Absolute summability of the centered remainder terms of `kantorovichHermiteOp` for
`f ∈ IsMixedCu d n`. -/
theorem summable_abs_kantorovichTerm_sub_self_of_isMixedCu {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦
      |φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p))| := by
  have hφe : ∀ r ≤ n, eAbsMoment φ r < ∞ := fun r hr ↦ (hφ.mono hr).eAbsMoment_lt_top
  have hψe : ∀ i, ∀ r ≤ n, eAbsMoment (ψ i) r < ∞ := fun i r hr ↦ ((hψ i).mono hr).eAbsMoment_lt_top
  let c l j : ℝ :=
    (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) * (2 * supNorm (mixedPartial l j f))
  let G (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
      if l + multiAbs j = n then c l j * (|p.1 - q.1| ^ l * multiPow (fun i ↦ |p.2 i - q.2 i|) j)
      else 0
  have hcont_term l j : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      if l + multiAbs j = n then c l j * (|p.1 - q.1| ^ l * multiPow (fun i ↦ |p.2 i - q.2 i|) j)
      else 0 := by
    split_ifs
    · exact continuous_const.mul (((continuous_const.sub continuous_fst).abs.pow l).mul
        (continuous_finsetProd _ fun i _ ↦
          ((continuous_const.sub ((EuclideanSpace.proj i).continuous.comp continuous_snd)).abs.pow
            (j i))))
    · exact continuous_const
  have hG_cont : Continuous G :=
    continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun j _ ↦ hcont_term l j
  have hle (km : ℤ × (Fin d → ℤ)) :
      |φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p))| ≤
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
        if l + multiAbs j = n then
          c l j * ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
            (|φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) *
              (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1))
        else 0 := by
    have hpt : ∀ u ∈ boxInterval w km.1, ∀ v ∈ boxCube w km.2,
        |taylorPoly d n f (u, v) p - f p| ≤ G (u, v) := fun u _ v _ ↦
      (abs_taylorPoly_sub_self_le hf (u, v) p).trans_eq (Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [dsimp [c]; skip] <;> ring)
    have hint := integral_boxCube_mono_abs w km.1 km.2
      ((continuous_taylorPoly_center hf.1 p).sub continuous_const).continuousOn
      hG_cont.continuousOn hpt
    have hK0 : 0 ≤ |φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) :=
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have h1 : |φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p))| ≤
        (|φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, G (u, v)) := by
      rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ (d + 1))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity)) hK0
    refine h1.trans ?_
    have hsum_int : (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2, G (u, v)) =
        ∑ l ∈ Finset.range (n + 1), ∑ j ∈ multiBox d n,
          ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            if l + multiAbs j = n then
              c l j * (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)
            else 0 := by
      dsimp only [G]
      rw [double_boxIntegral_finset_sum w km.1 km.2 _ fun l _ ↦
        (continuous_finsetSum _ fun j _ ↦ hcont_term l j).continuousOn]
      exact Finset.sum_congr rfl fun l _ ↦
        double_boxIntegral_finset_sum w km.1 km.2 _ fun j _ ↦ (hcont_term l j).continuousOn
    rw [hsum_int, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hlj
    · have hc_int :
          (∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            c l j * (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) =
          c l j * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j) := by
        have hin (u : ℝ) :
            (∫ v in boxCube w km.2,
              c l j * (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) =
            c l j * ∫ v in boxCube w km.2,
              (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j) :=
          MeasureTheory.integral_const_mul _ _
        simp_rw [hin, MeasureTheory.integral_const_mul]
      rw [hc_int]
      have hmom := w_pow_mul_double_boxIntegral_pow_le hw l j p km
      have hc0 : 0 ≤ c l j := mul_nonneg (by positivity) (mul_nonneg zero_le_two (supNorm_nonneg _))
      calc (|φ (w * p.1 - km.1)| * ∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) *
            (w ^ (d + 1) * (c l j * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
              (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)))
        _ = (|φ (w * p.1 - km.1)| * ∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) * c l j *
              (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
                (|p.1 - u| ^ l * multiPow (fun i ↦ |p.2 i - v i|) j)) := by ring
        _ ≤ (|φ (w * p.1 - km.1)| * ∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) * c l j *
              (((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
                (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) :=
            mul_le_mul_of_nonneg_left hmom (mul_nonneg hK0 hc0)
        _ = c l j * ((2 : ℝ) ^ ((l + multiAbs j : ℤ) - (d + 1)) / w ^ (l + multiAbs j)) *
              (|φ (w * p.1 - km.1)| * (∏ i : Fin d, |ψ i (w * p.2 i - km.2 i)|) *
                (|w * p.1 - km.1| ^ l + 1) * ∏ i : Fin d, (|w * p.2 i - km.2 i| ^ (j i) + 1)) := by
            ring
    · simp
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle ?_
  refine summable_sum fun l _ ↦ summable_sum fun j _ ↦ ?_
  split_ifs with hlj
  · exact (summable_prod_kernel_abs hlj.le hφe hψe w p.1 p.2).mul_left _
  · exact summable_zero

/-- Well-definedness (summability) of `kantorovichTerm` for `f ∈ IsMixedCu d n`. -/
theorem summable_kantorovichTerm_of_isMixedCu {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    Summable fun km : ℤ × (Fin d → ℤ) ↦ kantorovichTerm d n w φ ψ f p km := by
  have h1 : Summable fun km : ℤ × (Fin d → ℤ) ↦
      φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p)) :=
    .of_abs (summable_abs_kantorovichTerm_sub_self_of_isMixedCu hw hφ hψ hf p)
  have h2 : Summable fun km : ℤ × (Fin d → ℤ) ↦
      f p * (φ (w * p.1 - km.1) * ∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) :=
    (summable_prod_kernel (hφ.mono (Nat.zero_le n))
      (fun i ↦ (hψ i).mono (Nat.zero_le n)) w p.1 p.2).mul_left (f p)
  simpa only [kantorovichTerm_eq_sub_self_add hw φ ψ hf.1 p] using h1.add h2

/-- Centered approximation error identity for `kantorovichHermiteOp d n w φ ψ f p - f p` on
`IsMixedCu d n`. -/
theorem kantorovichHermiteOp_sub_self_eq {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : IsKernelOfOrder φ n)
    (hψ : ∀ i : Fin d, IsKernelOfOrder (ψ i) n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ f p - f p =
      ∑' km : ℤ × (Fin d → ℤ),
        φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
          (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
            (taylorPoly d n f (u, v) p - f p)) := by
  have h1 : Summable fun km : ℤ × (Fin d → ℤ) ↦
      φ (w * p.1 - km.1) * (∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) *
        (w ^ (d + 1) * ∫ u in boxInterval w km.1, ∫ v in boxCube w km.2,
          (taylorPoly d n f (u, v) p - f p)) :=
    .of_abs (summable_abs_kantorovichTerm_sub_self_of_isMixedCu hw hφ.2.2 (fun i ↦ (hψ i).2.2) hf p)
  have h2 : Summable fun km : ℤ × (Fin d → ℤ) ↦
      f p * (φ (w * p.1 - km.1) * ∏ i : Fin d, ψ i (w * p.2 i - km.2 i)) :=
    (summable_prod_kernel (hφ.2.2.mono (Nat.zero_le n))
      (fun i ↦ (hψ i).2.2.mono (Nat.zero_le n)) w p.1 p.2).mul_left (f p)
  rw [kantorovichHermiteOp_def]
  simp_rw [kantorovichTerm_eq_sub_self_add hw φ ψ hf.1 p]
  rw [h1.tsum_add h2, tsum_mul_left,
    tsum_prod_kernel_eq_one (hφ.mono (Nat.zero_le n)) (fun i ↦ (hψ i).mono (Nat.zero_le n))
      w p.1 p.2,
    mul_one, add_sub_cancel_right]

/-- Additivity of `kantorovichTerm` for `C^n` functions. -/
theorem kantorovichTerm_add {d n : ℕ} (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) :
    kantorovichTerm d n w φ ψ (f + g) p km =
      kantorovichTerm d n w φ ψ f p km + kantorovichTerm d n w φ ψ g p km := by
  simp only [kantorovichTerm_def, taylorPoly_add hf hg]
  rw [double_boxIntegral_add w km.1 km.2 (continuous_taylorPoly_center hf p).continuousOn
    (continuous_taylorPoly_center hg p).continuousOn]
  ring

/-- Subtractivity of `kantorovichTerm` for `C^n` functions. -/
theorem kantorovichTerm_sub {d n : ℕ} (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) :
    kantorovichTerm d n w φ ψ (f - g) p km =
      kantorovichTerm d n w φ ψ f p km - kantorovichTerm d n w φ ψ g p km := by
  simp only [kantorovichTerm_def, taylorPoly_sub hf hg]
  rw [double_boxIntegral_sub w km.1 km.2 (continuous_taylorPoly_center hf p).continuousOn
    (continuous_taylorPoly_center hg p).continuousOn]
  ring

/-- Scalar linearity of `kantorovichTerm` for `C^n` functions. -/
theorem kantorovichTerm_const_smul {d n : ℕ} (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ) (c : ℝ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (km : ℤ × (Fin d → ℤ)) :
    kantorovichTerm d n w φ ψ (c • f) p km = c * kantorovichTerm d n w φ ψ f p km := by
  simp only [kantorovichTerm_def, taylorPoly_const_smul c hf, MeasureTheory.integral_const_mul]
  ring

/-- Scalar linearity of `kantorovichHermiteOp` for `C^n` functions. -/
theorem kantorovichHermiteOp_const_smul {d n : ℕ} (w : ℝ) (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ) (c : ℝ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ (c • f) p = c * kantorovichHermiteOp d n w φ ψ f p := by
  simp only [kantorovichHermiteOp_def, kantorovichTerm_const_smul w φ ψ c hf, tsum_mul_left]

/-- Additivity of `kantorovichHermiteOp` on `IsMixedCb d n`. -/
theorem kantorovichHermiteOp_add {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f) (hg : IsMixedCb d n g)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ (f + g) p =
      kantorovichHermiteOp d n w φ ψ f p + kantorovichHermiteOp d n w φ ψ g p := by
  simp only [kantorovichHermiteOp_def, kantorovichTerm_add w φ ψ hf.1 hg.1]
  exact (summable_kantorovichTerm_of_isMixedCb hw hφ hψ hf p).tsum_add
    (summable_kantorovichTerm_of_isMixedCb hw hφ hψ hg p)

/-- Subtractivity of `kantorovichHermiteOp` on `IsMixedCb d n`. -/
theorem kantorovichHermiteOp_sub {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCb d n f) (hg : IsMixedCb d n g)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ (f - g) p =
      kantorovichHermiteOp d n w φ ψ f p - kantorovichHermiteOp d n w φ ψ g p := by
  simp only [kantorovichHermiteOp_def, kantorovichTerm_sub w φ ψ hf.1 hg.1]
  exact (summable_kantorovichTerm_of_isMixedCb hw hφ hψ hf p).tsum_sub
    (summable_kantorovichTerm_of_isMixedCb hw hφ hψ hg p)

/-- Additivity of `kantorovichHermiteOp` on `IsMixedCu d n`. -/
theorem kantorovichHermiteOp_add_of_isMixedCu {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) (hg : IsMixedCu d n g)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ (f + g) p =
      kantorovichHermiteOp d n w φ ψ f p + kantorovichHermiteOp d n w φ ψ g p := by
  simp only [kantorovichHermiteOp_def, kantorovichTerm_add w φ ψ hf.1 hg.1]
  exact (summable_kantorovichTerm_of_isMixedCu hw hφ hψ hf p).tsum_add
    (summable_kantorovichTerm_of_isMixedCu hw hφ hψ hg p)

/-- Subtractivity of `kantorovichHermiteOp` on `IsMixedCu d n`. -/
theorem kantorovichHermiteOp_sub_of_isMixedCu {d n : ℕ} {w : ℝ} (hw : 0 < w)
    {φ : ℝ → ℝ} {ψ : Fin d → ℝ → ℝ} (hφ : HasMomentSeries φ n)
    (hψ : ∀ i : Fin d, HasMomentSeries (ψ i) n)
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsMixedCu d n f) (hg : IsMixedCu d n g)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    kantorovichHermiteOp d n w φ ψ (f - g) p =
      kantorovichHermiteOp d n w φ ψ f p - kantorovichHermiteOp d n w φ ψ g p := by
  simp only [kantorovichHermiteOp_def, kantorovichTerm_sub w φ ψ hf.1 hg.1]
  exact (summable_kantorovichTerm_of_isMixedCu hw hφ hψ hf p).tsum_sub
    (summable_kantorovichTerm_of_isMixedCu hw hφ hψ hg p)

end KantorovichOperator

end Papers.arxiv_2506_02468
