module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2508_03455.AdvectiveStep
public import Papers.arxiv_2508_03455.AdvectiveWInftyBounds
public import Papers.arxiv_2508_03455.Defs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2508_03455.BellPolynomials
import Papers.arxiv_2508_03455.PeriodicSobolev
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# $H^s(\mathbb{T})$ Regularity and Stability of the Advective Semi-Lagrangian Operator

This module proves top-order absolute continuity, $H^s(\mathbb{T})$ regularity, existence and
uniqueness of the $H^s(\mathbb{T})$ fixed point, and polynomial $H^s(\mathbb{T})$ stability for
the implicit advective semi-Lagrangian operator $\mathcal{S}_{\Delta t}^{\mathrm{A}}$ in
`arXiv:2508.03455v2` under standard Lean axioms, and re-exports `AdvectiveStep` and
`AdvectiveWInftyBounds`.

## Main declarations

* `Papers.arxiv_2508_03455.memPeriodicHs_advectiveStep`,
  `Papers.arxiv_2508_03455.existsUnique_advectiveFixedPoint`,
  `Papers.arxiv_2508_03455.memPeriodicHs_advectiveStep_periodic`,
  `Papers.arxiv_2508_03455.bijective_approxChar_advectiveStep_periodic`,
  `Papers.arxiv_2508_03455.existsUnique_advectiveFixedPoint_periodic`: well-definedness,
  $H^s(\mathbb{T})$ regularity, and fixed-point existence and uniqueness.
* `Papers.arxiv_2508_03455.advectiveHsMvPoly`,
  `Papers.arxiv_2508_03455.advectiveHsBoundPoly`,
  `Papers.arxiv_2508_03455.advectiveHsBoundPoly_pos`,
  `Papers.arxiv_2508_03455.advectiveHsBoundPoly_mono`,
  `Papers.arxiv_2508_03455.advectiveHsBoundPoly_eq_mvPolynomial`: explicit bivariate polynomial
  governing $H^s(\mathbb{T})$ stability.
* `Papers.arxiv_2508_03455.hsStarNorm_advectiveStep_le`,
  `Papers.arxiv_2508_03455.lemma_s2_advective_stability`,
  `Papers.arxiv_2508_03455.hsStarNorm_advectiveStep_periodic_le`,
  `Papers.arxiv_2508_03455.lemma_s2_advective_stability_periodic`: polynomial
  $H^s(\mathbb{T})$ stability of $\mathcal{S}_{\Delta t}^{\mathrm{A}}$.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Section 2.3 and Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

/-! ### 1. Top-order absolute continuity and weak Faà di Bruno identity -/

private theorem ac_iteratedDeriv_pred_periodicLift_comp_char {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun x ↦ iteratedDeriv (s - 1) (periodicLift v)
      (approxCharLift dt (f ∘ advectiveStep dt f v) x)) a b := by
  have hv_succ := (memPeriodicHs_succ_iff (s - 1) v).mp (by rwa [Nat.sub_add_cancel (by omega)])
  have hXL_C1 := contDiff_approxCharLift_advectiveStep hs (by omega : 1 ≤ s - 1) hdt0 hf hv hdt
  have hXL_pos : ∀ x : ℝ, 1 / 2 ≤ deriv (approxCharLift dt (f ∘ advectiveStep dt f v)) x :=
    fun x ↦ (deriv_approxCharLift_advectiveStep_mem_Icc hs hdt0 hf hv hdt x).1
  have hmono := monotone_of_deriv_nonneg (hXL_C1.differentiable one_ne_zero)
    fun x ↦ by linarith [hXL_pos x]
  set xa := approxCharLift dt (f ∘ advectiveStep dt f v) a
  set xb := approxCharLift dt (f ∘ advectiveStep dt f v) b
  have hvs_loc_int : IntegrableOn (iteratedDeriv s (periodicLift v)) (Icc xa xb)
      (volume : Measure ℝ) := by
    let n₀ : ℤ := ⌊xa⌋; let N : ℕ := ⌈xb - (n₀ : ℝ)⌉₊ + 1
    have hcov : Icc xa xb ⊆ ⋃ i ∈ Finset.range N,
        Icc ((n₀ : ℝ) + (i : ℝ)) ((n₀ : ℝ) + (i : ℝ) + 1) := fun y hy ↦ by
      have hy0 : 0 ≤ y - (n₀ : ℝ) := by linarith [(Int.floor_le xa).trans hy.1]
      have hi_lt : ⌊y - (n₀ : ℝ)⌋₊ < N := Nat.lt_succ_of_le
        ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (by linarith [hy.2])))
      exact mem_biUnion (Finset.mem_range.mpr hi_lt)
        ⟨by linarith [Nat.floor_le hy0], by linarith [Nat.lt_floor_add_one (y - (n₀ : ℝ))]⟩
    have hvs_int_T : Integrable (periodicIteratedDeriv s v) (volume : Measure UnitAddCircle) := by
      have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨volume_unitAddCircle_univ⟩
      exact (hv.memLp_periodicIteratedDeriv le_rfl).integrable one_le_two
    refine IntegrableOn.mono_set ?_ hcov; rw [integrableOn_finset_iUnion]; intro i _
    rw [← periodicLift_periodicIteratedDeriv, integrableOn_Icc_iff_integrableOn_Ioc,
      periodicLift_def]
    exact (UnitAddCircle.measurePreserving_mk ((n₀ : ℝ) + (i : ℝ))).integrable_comp_of_integrable
      hvs_int_T
  have hint_ab : IntervalIntegrable
      (fun t : ℝ ↦ deriv (approxCharLift dt (f ∘ advectiveStep dt f v)) t *
        iteratedDeriv s (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) t))
      (volume : Measure ℝ) a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa [smul_eq_mul] using (MeasureTheory.integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg
      hXL_C1.continuous.continuousOn (fun t _ ↦ (hXL_C1.differentiable one_ne_zero t).hasDerivAt)
      (fun t _ ↦ by linarith [hXL_pos t]) hab).mpr hvs_loc_int
  have hconst_ac : AbsolutelyContinuousOnInterval
      (fun _ : ℝ ↦ iteratedDeriv (s - 1) (periodicLift v) xa) a b :=
    (contDiff_const (c := iteratedDeriv (s - 1) (periodicLift v) xa)).contDiffOn
      |>.absolutelyContinuousOnInterval
  refine (hconst_ac.add (hint_ab.absolutelyContinuousOnInterval_intervalIntegral
    (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab))).congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx; simp only [Pi.add_apply]
  rw [intervalIntegral.integral_of_le hx.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hchg := MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonneg
    hXL_C1.continuous.continuousOn (fun t _ ↦ (hXL_C1.differentiable one_ne_zero t).hasDerivAt)
    (fun t _ ↦ by linarith [hXL_pos t]) hx.1 (g := iteratedDeriv s (periodicLift v))
  simp only [smul_eq_mul] at hchg
  rw [hchg, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hmono hx.1)]
  have hftc := (hv_succ.2.1 xa _ (hmono hx.1)).integral_deriv_eq_sub
  rw [← iteratedDeriv_succ, show s - 1 + 1 = s by omega] at hftc; linarith

private theorem ac_iteratedDeriv_pred_advectiveStep {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval
      (iteratedDeriv (s - 1) (periodicLift (advectiveStep dt f v))) a b := by
  classical
  have hm1 : 1 ≤ s - 1 := by omega
  have hwCm := contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt
  have hvCm := contDiff_periodicLift_of_memPeriodicHs (by omega) hv
  have hXL_Cm := contDiff_approxCharLift_advectiveStep hs le_rfl hdt0 hf hv hdt
  have hw_ac : AbsolutelyContinuousOnInterval (periodicLift (advectiveStep dt f v)) a b :=
    (contDiff_of_le_nat 1 hwCm hm1).contDiffOn.absolutelyContinuousOnInterval
  have hf_lip_comp : ∀ j ≤ s - 1, AbsolutelyContinuousOnInterval
      (fun x ↦ iteratedDeriv j f (periodicLift (advectiveStep dt f v) x)) a b := fun j hj ↦ by
    have hlip : LipschitzWith (Real.toNNReal (wInftySeminormR (j + 1) f)) (iteratedDeriv j f) :=
      LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (wInftySeminormR_nonneg (j + 1) f)]
        exact abs_iteratedDeriv_sub_le_wInftySeminormR (by omega : j + 1 ≤ s) hf ξ₁ ξ₂
    exact hlip.comp_absolutelyContinuousOnInterval hw_ac
  have hv_comp_ac : ∀ k, 1 ≤ k → k ≤ s - 1 → AbsolutelyContinuousOnInterval
      (fun x ↦ iteratedDeriv k (periodicLift v)
        (approxCharLift dt (f ∘ advectiveStep dt f v) x)) a b := fun k _ hkm ↦ by
    rcases lt_or_eq_of_le hkm with hlt | rfl
    · have hvk_C1 : ContDiff ℝ 1 (iteratedDeriv k (periodicLift v)) := by
        simpa using contDiff_iteratedDeriv_nat (m := 1)
          (contDiff_of_le_nat (1 + k) hvCm (by omega))
      exact (hvk_C1.comp (contDiff_of_le_nat 1 hXL_Cm hm1)).contDiffOn
        |>.absolutelyContinuousOnInterval
    · exact ac_iteratedDeriv_pred_periodicLift_comp_char hs hdt0 hf hv hdt hab
  have hv1_ac : AbsolutelyContinuousOnInterval (fun x ↦ deriv (periodicLift v)
      (approxCharLift dt (f ∘ advectiveStep dt f v) x)) a b := by
    simpa [iteratedDeriv_one] using hv_comp_ac 1 le_rfl hm1
  have hac_sum : ∀ (S : Finset ℕ) (F : ℕ → ℝ → ℝ),
      (∀ i ∈ S, AbsolutelyContinuousOnInterval (F i) a b) →
      AbsolutelyContinuousOnInterval (fun x ↦ ∑ i ∈ S, F i x) a b := fun S F hF ↦ by
    induction S using Finset.induction_on with
    | empty =>
        simpa using (contDiff_const (c := (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
    | @insert i₀ T hi₀ ih =>
        simpa [Finset.sum_insert hi₀, Pi.add_def] using
          (hF i₀ (Finset.mem_insert_self i₀ T)).add
            (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hRHS_ac : AbsolutelyContinuousOnInterval (advectiveHigherDerivRHS dt f v (s - 1)) a b := by
    rw [advectiveHigherDerivRHS_def]
    have hsum1 := hac_sum (Finset.Icc 2 (s - 1))
      (fun j x ↦ iteratedDeriv j f (periodicLift (advectiveStep dt f v) x) *
        bellJet (s - 1) j (periodicLift (advectiveStep dt f v)) x)
      fun j hj ↦ (hf_lip_comp j (Finset.mem_Icc.mp hj).2).mul
        ((contDiff_one_bellJet_of_two_le hwCm (Finset.mem_Icc.mp hj).1
          (Finset.mem_Icc.mp hj).2).contDiffOn.absolutelyContinuousOnInterval)
    have hsum2 := hac_sum (Finset.Icc 2 (s - 1))
      (fun k x ↦ iteratedDeriv k (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x)
        * bellJet (s - 1) k (approxCharLift dt (f ∘ advectiveStep dt f v)) x)
      fun k hk ↦ (hv_comp_ac k (by linarith [(Finset.mem_Icc.mp hk).1])
        (Finset.mem_Icc.mp hk).2).mul ((contDiff_one_bellJet_of_two_le hXL_Cm
          (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).contDiffOn
            |>.absolutelyContinuousOnInterval)
    exact (hv1_ac.mul (contDiff_const.contDiffOn.absolutelyContinuousOnInterval.sub
      (hsum1.const_mul dt))).add hsum2
  have hγ_ac : AbsolutelyContinuousOnInterval (advectiveGamma dt f v) a b := by
    rw [advectiveGamma_def]
    have hf1_ac : AbsolutelyContinuousOnInterval
        (fun x ↦ deriv f (periodicLift (advectiveStep dt f v) x)) a b := by
      simpa [iteratedDeriv_one] using hf_lip_comp 1 hm1
    exact (contDiff_const (c := (1 : ℝ))).contDiffOn.absolutelyContinuousOnInterval.add
      (by simpa [mul_comm] using (hf1_ac.mul hv1_ac).const_mul dt)
  have hγ_ne : ∀ t : ℝ, advectiveGamma dt f v t ≠ 0 := fun t ↦
    by linarith [(advectiveGamma_bounds hs hdt0 hf hv hdt t).1]
  refine (hRHS_ac.div hγ_ac fun t _ ↦ hγ_ne t).congr fun x _ ↦ ?_
  simp only [Pi.div_apply]
  have hid := gamma_mul_iteratedDeriv_eq_rhs_of_le_pred hs hm1 le_rfl hdt0 hf hv hdt x
  exact ((eq_div_iff (hγ_ne x)).mpr (by linarith)).symm

private theorem ae_hasDerivAt_of_ac_intervals {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval g a b) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ), HasDerivAt g (deriv g x) x := by
  have hiUnion : (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) = (Set.univ : Set ℝ) := by
    ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
      by push_cast; linarith [Int.le_ceil x]⟩
  have hall : ∀ n : ℤ, ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      x ∈ Ioc (n : ℝ) ((n : ℝ) + 1) → HasDerivAt g (deriv g x) x := fun n ↦ by
    filter_upwards [(hg (n : ℝ) ((n : ℝ) + 1) (by linarith)).ae_differentiableAt] with x hx hmem
    rw [uIcc_of_le (by linarith)] at hx; exact (hx ⟨hmem.1.le, hmem.2⟩).hasDerivAt
  rw [← ae_all_iff] at hall; filter_upwards [hall] with x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [hiUnion]; trivial :
    x ∈ ⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1))
  exact hx n hn

private theorem hasDerivAt_iteratedDeriv_of_lt {m j : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (m : ℕ) g)
    (hjm : j < m) (x : ℝ) : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := by
  have hgj : ContDiff ℝ 1 (iteratedDeriv j g) := by
    simpa using contDiff_iteratedDeriv_nat (m := 1) (contDiff_of_le_nat (1 + j) hg (by omega))
  simpa [iteratedDeriv_succ] using (hgj.differentiable one_ne_zero x).hasDerivAt

private theorem gamma_mul_iteratedDeriv_top_eq_rhs_ae {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      advectiveGamma dt f v x * iteratedDeriv s (periodicLift (advectiveStep dt f v)) x =
        advectiveHigherDerivRHS dt f v s x := by
  let m := s - 1; have hm1 : 1 ≤ m := by omega
  have hsm : m + 1 = s := by omega
  let wL := periodicLift (advectiveStep dt f v)
  let XL := approxCharLift dt (f ∘ advectiveStep dt f v)
  have hwCm := contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt
  have hfCm := contDiff_of_memWInftyR (by omega) hf
  have hvCm := contDiff_periodicLift_of_memPeriodicHs (by omega) hv
  have hXL_Cm := contDiff_approxCharLift_advectiveStep hs le_rfl hdt0 hf hv hdt
  have hw_top_ae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      HasDerivAt (iteratedDeriv m wL) (iteratedDeriv s wL x) x := by
    filter_upwards [ae_hasDerivAt_of_ac_intervals fun a b hab ↦
      ac_iteratedDeriv_pred_advectiveStep hs hdt0 hf hv hdt hab] with x hx
    rwa [← iteratedDeriv_succ, hsm] at hx
  have hf_top_ae : ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ),
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv s f ξ) ξ := by
    filter_upwards [ae_hasDerivAt_of_ac_intervals
      ((memWInftyR_succ_iff m f).mp (hsm ▸ hf)).2.1] with ξ hξ
    rwa [← iteratedDeriv_succ, hsm] at hξ
  have hfm_lip : LipschitzWith (Real.toNNReal (wInftySeminormR s f)) (iteratedDeriv m f) :=
    LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (wInftySeminormR_nonneg s f), ← hsm]
      exact abs_iteratedDeriv_sub_le_wInftySeminormR (by omega : m + 1 ≤ s) hf ξ₁ ξ₂
  have hfw_top_ae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), HasDerivAt (fun t ↦ iteratedDeriv m f (wL t))
      (iteratedDeriv s f (wL x) * iteratedDeriv 1 wL x) x := by
    simpa only [iteratedDeriv_one] using
      ae_hasDerivAt_comp_of_lipschitz hfm_lip hf_top_ae (contDiff_of_le_nat 1 hwCm hm1)
  have hv_top_ae : ∀ᵐ y : ℝ ∂(volume : Measure ℝ),
      HasDerivAt (iteratedDeriv m (periodicLift v)) (iteratedDeriv s (periodicLift v) y) y := by
    filter_upwards [ae_hasDerivAt_of_ac_intervals
      ((memPeriodicHs_succ_iff m v).mp (hsm ▸ hv)).2.1] with y hy
    rwa [← iteratedDeriv_succ, hsm] at hy
  have hXL_C1 := contDiff_of_le_nat 1 hXL_Cm hm1
  have hvX_top_ae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      HasDerivAt (fun t ↦ iteratedDeriv m (periodicLift v) (XL t))
        (iteratedDeriv s (periodicLift v) (XL x) * iteratedDeriv 1 XL x) x := by
    filter_upwards [ae_of_ae_comp_c1_pos hXL_C1 (fun x ↦
      by linarith [(deriv_approxCharLift_advectiveStep_mem_Icc hs hdt0 hf hv hdt x).1])
      hv_top_ae] with x hx
    rw [← Function.comp_def, iteratedDeriv_one]
    exact hx.comp x (hXL_C1.differentiable one_ne_zero x).hasDerivAt
  filter_upwards [hw_top_ae, hfw_top_ae, hvX_top_ae] with x hwx hfwx hvXx
  have hcomp_jets : ∀ {G H : ℝ → ℝ}, ContDiff ℝ m G → ContDiff ℝ m H →
      HasDerivAt (fun t ↦ iteratedDeriv m G (H t)) (iteratedDeriv s G (H x) * iteratedDeriv 1 H x)
        x → ∀ k, 1 ≤ k → k ≤ m → HasDerivAt (fun t ↦ iteratedDeriv k G (H t))
        (iteratedDeriv (k + 1) G (H x) * iteratedDeriv 1 H x) x :=
    fun {G H} hGC hHC htop k _ hkm ↦ by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · rw [← Function.comp_def, iteratedDeriv_one]
        exact (hasDerivAt_iteratedDeriv_of_lt hGC hlt (H x)).comp x
          ((contDiff_of_le_nat 1 hHC hm1).differentiable one_ne_zero x).hasDerivAt
      · simpa [hsm] using htop
  have hbell_fw := hasDerivAt_sum_bellJet hm1 (fun j _ hjm ↦ by
    rcases lt_or_eq_of_le hjm with hlt | rfl
    · exact hasDerivAt_iteratedDeriv_of_lt hwCm hlt x
    · simpa [hsm] using hwx) (hcomp_jets hfCm hwCm hfwx)
  have hXm_eq : iteratedDeriv m XL = fun t ↦ (if m = 1 then (1 : ℝ) else 0) -
      dt * ∑ j ∈ Finset.Icc 1 m, iteratedDeriv j f (wL t) * bellJet m j wL t := funext fun t ↦ by
    rw [iteratedDeriv_approxCharLift_advectiveStep hs hm1 le_rfl hdt0 hf hv hdt t,
      iteratedDeriv_comp_eq_sum_bellJet hm1 hfCm hwCm t]
  have hXm_deriv : HasDerivAt (iteratedDeriv m XL)
      (-dt * ∑ j ∈ Finset.Icc 1 s, iteratedDeriv j f (wL x) * bellJet s j wL x) x := by
    rw [hXm_eq]; dsimp only [wL]
    simpa [Pi.sub_def, hsm, neg_mul] using
      (hasDerivAt_const x (if m = 1 then (1 : ℝ) else 0)).sub (hbell_fw.const_mul dt)
  have hXs_eq : iteratedDeriv s XL x = (if s = 1 then 1 else 0) -
      dt * ∑ j ∈ Finset.Icc 1 s, iteratedDeriv j f (wL x) * bellJet s j wL x := by
    rw [show iteratedDeriv s XL x = deriv (iteratedDeriv m XL) x by
      rw [← hsm, iteratedDeriv_succ], hXm_deriv.deriv]
    simp [show s ≠ 1 by omega, neg_mul]
  have hbell_vX := hasDerivAt_sum_bellJet hm1 (fun j _ hjm ↦ by
    rcases lt_or_eq_of_le hjm with hlt | rfl
    · exact hasDerivAt_iteratedDeriv_of_lt hXL_Cm hlt x
    · rw [iteratedDeriv_succ, hXm_deriv.deriv]; exact hXm_deriv) (hcomp_jets hvCm hXL_Cm hvXx)
  have hwm_eq : iteratedDeriv m wL = fun t ↦
      ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k (periodicLift v) (XL t) * bellJet m k XL t :=
    funext fun t ↦ by
      dsimp only [wL]
      conv_lhs => rw [funext fun y ↦ periodicLift_advectiveStep_eq hs hdt0 hf hv hdt y]
      exact iteratedDeriv_comp_eq_sum_bellJet hm1 hvCm hXL_Cm t
  rw [hwm_eq] at hwx
  exact gamma_mul_iteratedDeriv_eq_rhs_of_jets (by omega : 1 ≤ s)
    (by simpa [hsm] using hwx.unique hbell_vX) hXs_eq

private theorem abs_top_flux_mul_bellJet_self_ae {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      |iteratedDeriv s f (periodicLift (advectiveStep dt f v) x) *
          bellJet s s (periodicLift (advectiveStep dt f v)) x| ≤
        wInftySeminormR s f * |bellJet s s (periodicLift (advectiveStep dt f v)) x| := by
  let wL := periodicLift (advectiveStep dt f v)
  have hwC1 :=
    contDiff_of_le_nat 1 (contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt) (by omega)
  have hf_Lp : MeasureTheory.MemLp (iteratedDeriv s f) ∞ (volume : Measure ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ s)
    exact ((memWInftyR_succ_iff m f).mp (by rwa [Nat.add_comm] at hf)).2.2 (1 + m) (by omega)
  have hf_ae : ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ), |iteratedDeriv s f ξ| ≤ wInftySeminormR s f := by
    simpa [wInftySeminormR_def, Real.norm_eq_abs] using
      MeasureTheory.ae_le_lpNorm_exponent_top hf_Lp
  filter_upwards [ae_mul_deriv_of_c1 hwC1 hf_ae] with x hx
  by_cases h0 : deriv wL x = 0
  · rw [bellJet_self, h0, zero_pow (by omega : s ≠ 0), mul_zero, abs_zero, mul_zero]
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hx h0) (abs_nonneg _)

/-! ### 2. $H^s(\mathbb{T})$ stability polynomial and norm estimates -/

/-- Explicit bivariate polynomial in `MvPolynomial (Fin 2) ℝ` governing $H^s(\mathbb{T})$
stability of `advectiveStep`. -/
noncomputable def advectiveHsMvPoly (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  1 + MvPolynomial.C 6 * (1 + (MvPolynomial.X 0) ^ 2) *
    (1 + (MvPolynomial.C 2 * MvPolynomial.X 1) ^ 2) + advectiveHsBsMv s

/-- Explicit positive monotone polynomial function governing $H^s(\mathbb{T})$ stability of
`advectiveStep`. -/
noncomputable def advectiveHsBoundPoly (s : ℕ) (Rf Rv : ℝ) : ℝ :=
  MvPolynomial.eval ![Rf, Rv] (advectiveHsMvPoly s)

/-- Unfolding identity for `advectiveHsBoundPoly`. -/
theorem advectiveHsBoundPoly_def (s : ℕ) (Rf Rv : ℝ) :
    advectiveHsBoundPoly s Rf Rv = MvPolynomial.eval ![Rf, Rv] (advectiveHsMvPoly s) := by rfl

private theorem isPosMonoMv_advectiveHsMvPoly (s : ℕ) : IsPosMonoMv (advectiveHsMvPoly s) :=
  isPosMonoMv_add (isPosMonoMv_add (by simpa using isPosMonoMv_C 1 zero_le_one)
    (isPosMonoMv_mul (isPosMonoMv_mul (isPosMonoMv_C 6 (by norm_num)) isPosMonoMv_sq0)
      (isPosMonoMv_sq1 2 (by norm_num)))) (isPosMonoMv_advectiveHsBsMv s)

/-- Positivity of `advectiveHsBoundPoly`. -/
theorem advectiveHsBoundPoly_pos (s : ℕ) (Rf Rv : ℝ) : 0 < advectiveHsBoundPoly s Rf Rv := by
  have h := (isPosMonoMv_add (isPosMonoMv_mul (isPosMonoMv_mul (isPosMonoMv_C 6 (by norm_num))
    isPosMonoMv_sq0) (isPosMonoMv_sq1 2 (by norm_num)))
    (isPosMonoMv_advectiveHsBsMv s)).nonneg Rf Rv
  rw [advectiveHsBoundPoly_def, advectiveHsMvPoly, add_assoc, map_add, map_one]; linarith

/-- Monotonicity of `advectiveHsBoundPoly` on $[0, \infty)^2$. -/
theorem advectiveHsBoundPoly_mono (s : ℕ) {Rf₁ Rf₂ Rv₁ Rv₂ : ℝ} (hRf : 0 ≤ Rf₁) (hf : Rf₁ ≤ Rf₂)
    (hRv : 0 ≤ Rv₁) (hv : Rv₁ ≤ Rv₂) :
    advectiveHsBoundPoly s Rf₁ Rv₁ ≤ advectiveHsBoundPoly s Rf₂ Rv₂ :=
  (isPosMonoMv_advectiveHsMvPoly s).mono hRf hf hRv hv

/-- Polynomial representation certificate for `advectiveHsBoundPoly`. -/
theorem advectiveHsBoundPoly_eq_mvPolynomial (s : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℝ, (∀ Rf Rv : ℝ, 0 < MvPolynomial.eval ![Rf, Rv] P) ∧
      ∀ Rf Rv : ℝ, advectiveHsBoundPoly s Rf Rv = MvPolynomial.eval ![Rf, Rv] P :=
  ⟨advectiveHsMvPoly s, advectiveHsBoundPoly_pos s, fun _ _ ↦ rfl⟩

/-! ### 3. $H^s(\mathbb{T})$ regularity and polynomial $H^s(\mathbb{T})$ stability -/

private theorem memLp_two_and_lpNormT_sum_le {ι : Type*} (S : Finset ι)
    (F : ι → UnitAddCircle → ℝ)
    (hF : ∀ i ∈ S, MeasureTheory.MemLp (F i) 2 (volume : Measure UnitAddCircle)) :
    MeasureTheory.MemLp (fun z ↦ ∑ i ∈ S, F i z) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (fun z ↦ ∑ i ∈ S, F i z) ≤ ∑ i ∈ S, lpNormT 2 (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lpNormT_zero]
  | @insert i₀ T hi₀ ih =>
      obtain ⟨hT_mem, hT_le⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hi₀_mem := hF i₀ (Finset.mem_insert_self i₀ T); simp_rw [Finset.sum_insert hi₀]
      exact ⟨hi₀_mem.add hT_mem,
        (lpNormT_add_le one_le_two (w := fun z ↦ ∑ i ∈ T, F i z) hi₀_mem).trans
          (add_le_add le_rfl hT_le)⟩

private theorem lpNormT_two_const_mul_abs {c : ℝ} (hc : 0 ≤ c) {u : UnitAddCircle → ℝ}
    (hu : MeasureTheory.MemLp u 2 (volume : Measure UnitAddCircle)) :
    lpNormT 2 (fun z ↦ c * |u z|) = c * lpNormT 2 u := by
  rw [lpNormT_const_smul, abs_of_nonneg hc, lpNormT_def, lpNormT_def,
    MeasureTheory.lpNorm_fun_abs hu.aestronglyMeasurable]

private theorem memLp_and_sobolevSeminormT_two_advectiveStep_le {s : ℕ} (hs : 2 ≤ s)
    {dt rf rv2 mw : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ}
    (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v)
    (hrf : wInftyNormR s f ≤ rf) (hrv2 : 2 * hsStarNorm s v ≤ rv2)
    (hmw : wInftyNormT (s - 1) (advectiveStep dt f v) ≤ mw) :
    MeasureTheory.MemLp (periodicIteratedDeriv s (advectiveStep dt f v)) 2
        (volume : Measure UnitAddCircle) ∧
      sobolevSeminormT s 2 (advectiveStep dt f v) ≤ sobolevSeminormT s 2 v +
        ((1 + 3 * rf * rv2) * (1 + 6 * rf * rv2) *
          (advB1 s rf mw + ∑ k ∈ Finset.Icc 2 (s - 1), advBmid s k rf mw) +
          ((3 * rf * rv2 + advBtop s rf mw + 3 * rf * rv2 * advBtop s rf mw) + 6 * rf * rv2 +
            (3 * rf * rv2 + advBtop s rf mw + 3 * rf * rv2 * advBtop s rf mw) *
              (6 * rf * rv2))) * dt * hsStarNorm s v := by
  let w := advectiveStep dt f v; let X := approxChar dt (f ∘ w)
  let ψ : ℕ → UnitAddCircle → ℝ := fun k ↦ periodicIteratedDeriv k v ∘ X
  have hdt1 := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).1.le
  have hrf0 : 0 ≤ rf := (wInftyNormR_nonneg s f).trans hrf
  have hrv2_0 : 0 ≤ rv2 := (mul_nonneg zero_le_two (hsStarNorm_nonneg s v)).trans hrv2
  have hmw0 : 0 ≤ mw := (wInftyNormT_nonneg _ _).trans hmw
  have hv1_le : sobolevSeminormT 1 ∞ v ≤ rv2 :=
    ((sobolevSeminormT_top_le_wInftyNormT (k := 1) (by omega : 1 ≤ s - 1) v).trans
      (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hv)).trans hrv2
  set b1 := advB1 s rf mw; set btop := advBtop s rf mw
  set g := 3 * rf * rv2; set j := 6 * rf * rv2
  set atop := g + btop + g * btop; set as_c := atop + j + atop * j
  have hg0 : 0 ≤ g := by positivity
  have hj0 : 0 ≤ j := by positivity
  have hbtop_0 : 0 ≤ btop := by dsimp only [btop]; rw [advBtop_def]; positivity
  have hatop0 : 0 ≤ atop := by positivity
  set c1 := (1 + g) * b1 * dt; set cmid : ℕ → ℝ := fun k ↦ (1 + g) * advBmid s k rf mw * dt
  set cs := 1 + atop * dt
  have hc1_0 : 0 ≤ c1 := mul_nonneg (mul_nonneg (by linarith) (advB1_nonneg s hrf0 hmw0)) hdt0
  have hcmid_0 : ∀ k, 0 ≤ cmid k :=
    fun k ↦ mul_nonneg (mul_nonneg (by linarith) (advBmid_nonneg s k hrf0 hmw0)) hdt0
  have hcs_0 : 0 ≤ cs := by positivity
  let Φ : UnitAddCircle → ℝ := fun z ↦
    (c1 * |ψ 1 z| + ∑ k ∈ Finset.Icc 2 (s - 1), cmid k * |ψ k z|) + cs * |ψ s z|
  have hψ_mem : ∀ k ≤ s, MeasureTheory.MemLp (ψ k) 2 (volume : Measure UnitAddCircle) :=
    fun k hk ↦ memLp_two_comp_approxChar_advectiveStep hs hdt0 hf hv hdt
      (hv.memLp_periodicIteratedDeriv hk)
  have hψ_le : ∀ k ≤ s, lpNormT 2 (ψ k) ≤ (1 + j * dt) * sobolevSeminormT k 2 v := fun k hk ↦
    ((lpNormT_two_comp_approxChar_advectiveStep_le hs hdt0 hf hv hdt
        (hv.memLp_periodicIteratedDeriv hk)).trans_eq (by rw [sobolevSeminormT_def k 2 v])).trans
      (mul_le_mul_of_nonneg_right (one_add_mul_le_j hdt0 hrf0 hrv2_0
        ((wInftySeminormR_le_wInftyNormR (k := 1) (by omega) f).trans hrf) hv1_le)
        (sobolevSeminormT_nonneg k 2 v))
  have h1_mem : MeasureTheory.MemLp (fun z ↦ c1 * |ψ 1 z|) 2 volume := by
    simpa only [Real.norm_eq_abs] using (hψ_mem 1 (by omega)).norm.const_mul c1
  obtain ⟨hmid_mem, hmid_norm⟩ := memLp_two_and_lpNormT_sum_le (Finset.Icc 2 (s - 1))
    (fun k z ↦ cmid k * |ψ k z|) fun k hk ↦ by
      have hk_le : k ≤ s := by have := (Finset.mem_Icc.mp hk).2; omega
      simpa only [Real.norm_eq_abs] using (hψ_mem k hk_le).norm.const_mul (cmid k)
  have hs_mem : MeasureTheory.MemLp (fun z ↦ cs * |ψ s z|) 2 volume := by
    simpa only [Real.norm_eq_abs] using (hψ_mem s le_rfl).norm.const_mul cs
  have hΦ_mem : MeasureTheory.MemLp Φ 2 volume := (h1_mem.add hmid_mem).add hs_mem
  have hws_meas : AEStronglyMeasurable (periodicIteratedDeriv s w) volume := by
    refine (aestronglyMeasurable_periodicLift_iff' (periodicIteratedDeriv s w)).mp ?_
    rw [periodicLift_periodicIteratedDeriv, show s = (s - 1) + 1 by omega, iteratedDeriv_succ]
    exact aestronglyMeasurable_deriv _ _
  have hae_R : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      |periodicIteratedDeriv s w (x : UnitAddCircle)| ≤ Φ (x : UnitAddCircle) := by
    filter_upwards [gamma_mul_iteratedDeriv_top_eq_rhs_ae hs hdt0 hf hv hdt,
      abs_top_flux_mul_bellJet_self_ae hs hdt0 hf hv hdt] with x hid htop_f
    rw [periodicIteratedDeriv_coe]
    have hγ_pos : 0 < advectiveGamma dt f v x := by
      linarith [(advectiveGamma_bounds hs hdt0 hf hv hdt x).1]
    have hγ_le : (advectiveGamma dt f v x)⁻¹ ≤ 1 + g * dt := by
      simpa [g, mul_assoc] using gamma_inv_le_of_bounds hs hdt0 hf hv hdt
        ((wInftySeminormR_le_wInftyNormR (k := 1) (by omega) f).trans hrf) hv1_le
        (by norm_num : (3 / 2 : ℝ) ≤ 3) x
    have hγ_le1 : (advectiveGamma dt f v x)⁻¹ ≤ 1 + g := hγ_le.trans (by nlinarith)
    have hrhs_raw := abs_advectiveHigherDerivRHS_le hs hs le_rfl hdt0 hf hv hdt hrf hmw
      (htop_f.trans <| mul_le_mul_of_nonneg_right
        ((wInftySeminormR_le_wInftyNormR le_rfl f).trans hrf) (abs_nonneg _))
    have hψ_coe : ∀ k, iteratedDeriv k (periodicLift v)
        (approxCharLift dt (f ∘ advectiveStep dt f v) x) = ψ k (x : UnitAddCircle) := fun k ↦ by
      dsimp only [ψ, X, w, Function.comp_apply]
      rw [← coe_approxCharLift, periodicIteratedDeriv_coe]
    simp only [hψ_coe] at hrhs_raw
    have hw_eq : |iteratedDeriv s (periodicLift w) x| =
        (advectiveGamma dt f v x)⁻¹ * |advectiveHigherDerivRHS dt f v s x| := by
      have := congrArg abs hid; rw [abs_mul, abs_of_pos hγ_pos] at this
      exact (eq_inv_mul_iff_mul_eq₀ hγ_pos.ne').mpr this
    rw [hw_eq]; dsimp only [Φ]
    have hlow_nn : 0 ≤ |ψ 1 (x : UnitAddCircle)| * (b1 * dt) +
        ∑ k ∈ Finset.Icc 2 (s - 1), |ψ k (x : UnitAddCircle)| * (advBmid s k rf mw * dt) :=
      add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (advB1_nonneg s hrf0 hmw0) hdt0))
        (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (abs_nonneg _) (mul_nonneg (advBmid_nonneg s k hrf0 hmw0) hdt0))
    have hpart1 : (advectiveGamma dt f v x)⁻¹ * (|ψ 1 (x : UnitAddCircle)| * (b1 * dt) +
        ∑ k ∈ Finset.Icc 2 (s - 1), |ψ k (x : UnitAddCircle)| * (advBmid s k rf mw * dt)) ≤
        c1 * |ψ 1 (x : UnitAddCircle)| +
          ∑ k ∈ Finset.Icc 2 (s - 1), cmid k * |ψ k (x : UnitAddCircle)| := by
      refine (mul_le_mul_of_nonneg_right hγ_le1 hlow_nn).trans_eq ?_
      rw [mul_add, Finset.mul_sum]; dsimp only [c1, cmid, b1]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hpart2 : (advectiveGamma dt f v x)⁻¹ * (|ψ s (x : UnitAddCircle)| * (1 + btop * dt)) ≤
        cs * |ψ s (x : UnitAddCircle)| := by
      refine (mul_le_mul_of_nonneg_right hγ_le
        (mul_nonneg (abs_nonneg _) (by positivity))).trans ?_
      have hdt_sq : dt * dt ≤ dt := by nlinarith
      have hcoef : (1 + g * dt) * (1 + btop * dt) ≤ cs := by
        dsimp only [cs, atop]; nlinarith [mul_nonneg hg0 hbtop_0]
      nlinarith [mul_le_mul_of_nonneg_right hcoef (abs_nonneg (ψ s (x : UnitAddCircle)))]
    linarith [mul_le_mul_of_nonneg_left hrhs_raw (inv_pos.mpr hγ_pos).le]
  have hae_T := ae_unitAddCircle_of_ae_real (fun z ↦ |periodicIteratedDeriv s w z| ≤ Φ z) hae_R
  refine ⟨hΦ_mem.mono' hws_meas (hae_T.mono fun z hz ↦ (Real.norm_eq_abs _).trans_le hz), ?_⟩
  have hws_le : lpNormT 2 (periodicIteratedDeriv s w) ≤ lpNormT 2 Φ := by
    rw [lpNormT_def, lpNormT_def, ← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm]
    exact ENNReal.toReal_mono hΦ_mem.eLpNorm_lt_top.ne
      (MeasureTheory.eLpNorm_mono_ae_real (p := 2) hws_meas
        (hae_T.mono fun z hz ↦ (Real.norm_eq_abs _).trans_le hz))
  rw [sobolevSeminormT_def]
  have hΦ_le : lpNormT 2 Φ ≤ (c1 * lpNormT 2 (ψ 1) +
      ∑ k ∈ Finset.Icc 2 (s - 1), lpNormT 2 (fun z ↦ cmid k * |ψ k z|)) +
      cs * lpNormT 2 (ψ s) := by
    have h0 := (lpNormT_add_le one_le_two (w := fun z ↦ cs * |ψ s z|) (h1_mem.add hmid_mem)).trans
      (add_le_add ((lpNormT_add_le one_le_two
        (w := fun z ↦ ∑ k ∈ Finset.Icc 2 (s - 1), cmid k * |ψ k z|) h1_mem).trans
        (add_le_add le_rfl hmid_norm)) le_rfl)
    rwa [lpNormT_two_const_mul_abs hc1_0 (hψ_mem 1 (by omega)),
      lpNormT_two_const_mul_abs hcs_0 (hψ_mem s le_rfl)] at h0
  have hψ_star : ∀ k ≤ s, lpNormT 2 (ψ k) ≤ (1 + j) * hsStarNorm s v := fun k hk ↦
    (hψ_le k hk).trans <| mul_le_mul (by nlinarith)
      (sobolevSeminormT_le_hsStarNorm hk hv) (sobolevSeminormT_nonneg k 2 v) (by positivity)
  have hmid_rw : ∑ k ∈ Finset.Icc 2 (s - 1), lpNormT 2 (fun z ↦ cmid k * |ψ k z|) ≤
      ∑ k ∈ Finset.Icc 2 (s - 1), cmid k * ((1 + j) * hsStarNorm s v) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hk_le : k ≤ s := by have := (Finset.mem_Icc.mp hk).2; omega
      rw [lpNormT_two_const_mul_abs (hcmid_0 k) (hψ_mem k hk_le)]
      exact mul_le_mul_of_nonneg_left (hψ_star k hk_le) (hcmid_0 k)
  have hs_rw : cs * lpNormT 2 (ψ s) ≤ sobolevSeminormT s 2 v + as_c * dt * hsStarNorm s v := by
    have hdt_sq : dt * dt ≤ dt := mul_le_of_le_one_right hdt0 hdt1
    have hprod : cs * (1 + j * dt) ≤ 1 + as_c * dt := by
      dsimp only [cs, as_c]; nlinarith [mul_nonneg hatop0 hj0]
    have h1 := (mul_le_mul_of_nonneg_left (hψ_le s le_rfl) hcs_0).trans_eq (mul_assoc _ _ _).symm
    have h2 := mul_le_mul_of_nonneg_right hprod (sobolevSeminormT_nonneg s 2 v)
    have hle := mul_le_mul_of_nonneg_left (sobolevSeminormT_le_hsStarNorm le_rfl hv)
      (show 0 ≤ as_c * dt by positivity)
    linarith [h1.trans h2]
  have hsum_eq : c1 * ((1 + j) * hsStarNorm s v) +
      (∑ k ∈ Finset.Icc 2 (s - 1), cmid k * ((1 + j) * hsStarNorm s v)) =
      (1 + g) * (1 + j) * (b1 + ∑ k ∈ Finset.Icc 2 (s - 1), advBmid s k rf mw) *
        dt * hsStarNorm s v := by
    dsimp only [c1, cmid]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  calc lpNormT 2 (periodicIteratedDeriv s w) ≤ lpNormT 2 Φ := hws_le
    _ ≤ (c1 * lpNormT 2 (ψ 1) +
          ∑ k ∈ Finset.Icc 2 (s - 1), lpNormT 2 (fun z ↦ cmid k * |ψ k z|)) +
        cs * lpNormT 2 (ψ s) := hΦ_le
    _ ≤ (c1 * ((1 + j) * hsStarNorm s v) +
          ∑ k ∈ Finset.Icc 2 (s - 1), cmid k * ((1 + j) * hsStarNorm s v)) +
        (sobolevSeminormT s 2 v + as_c * dt * hsStarNorm s v) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hψ_star 1 (by omega)) hc1_0) hmid_rw)
        hs_rw
    _ = sobolevSeminormT s 2 v +
        ((1 + g) * (1 + j) * (b1 + ∑ k ∈ Finset.Icc 2 (s - 1), advBmid s k rf mw) + as_c) *
          dt * hsStarNorm s v := by rw [hsum_eq]; ring

/-- For $\Delta t < \Delta t_1$, the implicit advective step
$\mathcal{S}_{\Delta t}^{\mathrm{A}}(v)$ belongs to $H^s(\mathbb{T})$. -/
theorem memPeriodicHs_advectiveStep {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) :
    MemPeriodicHs s (advectiveStep dt f v) := by
  have hsm : (s - 1) + 1 = s := by omega
  rw [← hsm, memPeriodicHs_succ_iff]
  refine ⟨contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt,
    fun a b hab ↦ ac_iteratedDeriv_pred_advectiveStep hs hdt0 hf hv hdt hab, ?_⟩
  rw [hsm]
  exact (memLp_and_sobolevSeminormT_two_advectiveStep_le hs hdt0 hf hv hdt le_rfl le_rfl le_rfl).1

/-- Existence and uniqueness of the $H^s(\mathbb{T})$ fixed point solving
$w = v \circ X_{\Delta t}^1[f \circ w]$ when $\Delta t < \Delta t_1$. -/
theorem existsUnique_advectiveFixedPoint {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) :
    ∃! w : UnitAddCircle → ℝ, MemPeriodicHs s w ∧ IsAdvectiveFixedPoint dt f v w :=
  ⟨advectiveStep dt f v, ⟨memPeriodicHs_advectiveStep hs hdt0 hf hv hdt,
    isAdvectiveFixedPoint_advectiveStep_of_lt hs hdt0 hf hv hdt⟩,
    fun _ hz ↦ advectiveStep_eq_of_isAdvectiveFixedPoint_of_lt hs hdt0 hf hv hdt hz.2⟩

/-- Periodic-flux specialization of `memPeriodicHs_advectiveStep`. -/
theorem memPeriodicHs_advectiveStep_periodic {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f v : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold (periodicLift f) v) :
    MemPeriodicHs s (advectiveStep dt (periodicLift f) v) :=
  memPeriodicHs_advectiveStep hs hdt0 (memWInftyR_periodicLift hf) hv hdt

/-- Periodic-flux specialization of `bijective_approxChar_advectiveStep`. -/
theorem bijective_approxChar_advectiveStep_periodic {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f v : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold (periodicLift f) v) :
    Function.Bijective
      (approxChar dt ((periodicLift f) ∘ advectiveStep dt (periodicLift f) v)) :=
  bijective_approxChar_advectiveStep hs hdt0 (memWInftyR_periodicLift hf) hv hdt

/-- Periodic-flux specialization of `existsUnique_advectiveFixedPoint`. -/
theorem existsUnique_advectiveFixedPoint_periodic {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f v : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold (periodicLift f) v) :
    ∃! w : UnitAddCircle → ℝ,
      MemPeriodicHs s w ∧ IsAdvectiveFixedPoint dt (periodicLift f) v w :=
  existsUnique_advectiveFixedPoint hs hdt0 (memWInftyR_periodicLift hf) hv hdt

/-- Polynomial $H^s(\mathbb{T})$ stability of $\mathcal{S}_{\Delta t}^{\mathrm{A}}$:
$\|\mathcal{S}_{\Delta t}^{\mathrm{A}}(v)\|_{s,2,*} \le
(1 + C_{\mathrm{P}2}(\|f\|_{s,\infty}, \|v\|_{s,2,*})\Delta t)\|v\|_{s,2,*}$ for
$\Delta t < \Delta t_1$. -/
theorem hsStarNorm_advectiveStep_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) :
    hsStarNorm s (advectiveStep dt f v) ≤
      (1 + advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s v) * dt) * hsStarNorm s v := by
  set rf0 := wInftyNormR s f; set rv0 := hsStarNorm s v
  set rf := 1 + rf0 ^ 2; set rv2 := 1 + (2 * rv0) ^ 2
  have hrf : rf0 ≤ rf := by nlinarith [sq_nonneg (rf0 - 1 / 2)]
  have hrv2 : 2 * rv0 ≤ rv2 := by nlinarith [sq_nonneg (2 * rv0 - 1 / 2)]
  set p := advectiveWInftyPoly (s - 1) rf0 (2 * rv0)
  have hp0 := (advectiveWInftyPoly_pos (s - 1) rf0 (2 * rv0)).le
  have hp_mono : advectiveWInftyPoly (s - 1) (wInftyNormR (s - 1) f)
      (wInftyNormT (s - 1) v) ≤ p :=
    advectiveWInftyPoly_mono (s - 1) (wInftyNormR_nonneg _ _)
      (wInftyNormR_mono (s₁ := s - 1) (s₂ := s) (by omega) f) (wInftyNormT_nonneg _ _)
      (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hv)
  set mw := (1 + p) * rv2
  have hmw : wInftyNormT (s - 1) (advectiveStep dt f v) ≤ mw := by
    have hdt1 := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).1.le
    have hrv2_0 : 0 ≤ rv2 := by positivity
    exact (wInftyNormT_advectiveStep_le hs le_rfl hdt0 hf hv hdt).trans (mul_le_mul
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hp_mono hdt0).trans (mul_le_of_le_one_right
        hp0 hdt1))) ((wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hv).trans hrv2)
      (wInftyNormT_nonneg _ _) (by positivity))
  have hsem := (memLp_and_sobolevSeminormT_two_advectiveStep_le hs hdt0 hf hv hdt hrf hrv2 hmw).2
  set j := 6 * rf * rv2
  have hv1 : sobolevSeminormT 1 ∞ v ≤ rv2 :=
    ((sobolevSeminormT_top_le_wInftyNormT (k := 1) (by omega : 1 ≤ s - 1) v).trans
      (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hv)).trans hrv2
  have hl2 : lpNormT 2 (advectiveStep dt f v) ≤ lpNormT 2 v + (j * dt * rv0) := by
    have hf1 := (wInftySeminormR_le_wInftyNormR (k := 1) (by omega) f).trans hrf
    have h0 := (lpNormT_two_advectiveStep_le hs hdt0 hf hv hdt).trans (mul_le_mul_of_nonneg_right
      (one_add_mul_le_j hdt0 (by positivity) (by positivity) hf1 hv1) (lpNormT_nonneg 2 v))
    have h2 : j * dt * lpNormT 2 v ≤ j * dt * rv0 := mul_le_mul_of_nonneg_left
      ((sobolevSeminormT_zero 2 v).symm.trans_le
        (sobolevSeminormT_le_hsStarNorm (Nat.zero_le s) hv)) (by dsimp [j]; positivity)
    linarith
  have hp_aux : p = MvPolynomial.eval ![rf0, rv0]
      (advectiveWInftyMvAux (s - 1) (1 + (MvPolynomial.X 0) ^ 2)
        (1 + (MvPolynomial.C 2 * MvPolynomial.X 1) ^ 2)) := by
    have h1 := eval_advectiveWInftyMvAux (s - 1) (1 + (MvPolynomial.X 0) ^ 2)
      (1 + (MvPolynomial.X 1) ^ 2) rf0 (2 * rv0)
    have h2 := eval_advectiveWInftyMvAux (s - 1) (1 + (MvPolynomial.X 0) ^ 2)
      (1 + (MvPolynomial.C 2 * MvPolynomial.X 1) ^ 2) rf0 rv0
    dsimp only [p]; rw [advectiveWInftyPoly_def, advectiveWInftyMvPoly_def, h1, h2]; simp
  set bs := MvPolynomial.eval ![rf0, rv0] (advectiveHsBsMv s)
  have hsem' : sobolevSeminormT s 2 (advectiveStep dt f v) ≤
      sobolevSeminormT s 2 v + (bs * dt * rv0) := by
    refine hsem.trans_eq ?_; congr 1; congr 1; congr 1
    dsimp only [bs]
    simp only [advectiveHsBsMv_def, bellOneMv_def, bellMidMv_def, bellTopMv_def,
      advB1_def, advBmid_def, advBtop_def, map_add, map_mul, map_pow, map_one, map_sum,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← hp_aux]
    ring
  have hbs0 : 0 ≤ bs := (isPosMonoMv_advectiveHsBsMv s).nonneg rf0 rv0
  set b₁ := j * dt * rv0; set b₂ := bs * dt * rv0
  have hb₁0 : 0 ≤ b₁ := mul_nonneg (mul_nonneg (by dsimp [j]; positivity) hdt0)
    (hsStarNorm_nonneg s v)
  have hb₂0 : 0 ≤ b₂ := mul_nonneg (mul_nonneg hbs0 hdt0) (hsStarNorm_nonneg s v)
  have hpoly_eval : advectiveHsBoundPoly s rf0 rv0 = 1 + j + bs := by
    rw [advectiveHsBoundPoly_def, advectiveHsMvPoly]; simp [j, rf, rv2, bs]
  set A := lpNormT 2 v; set B := sobolevSeminormT s 2 v
  have hA2 : A ^ 2 + B ^ 2 = rv0 ^ 2 := (hsStarNorm_sq s v).symm
  have hsqrt_le : Real.sqrt ((A + b₁) ^ 2 + (B + b₂) ^ 2) ≤ rv0 + (b₁ + b₂) := by
    refine Real.sqrt_le_iff.mpr
      ⟨add_nonneg (hsStarNorm_nonneg s v) (add_nonneg hb₁0 hb₂0), ?_⟩
    have hA_le : A ≤ rv0 := (sobolevSeminormT_zero 2 v).symm.trans_le
      (sobolevSeminormT_le_hsStarNorm (Nat.zero_le s) hv)
    have hB_le : B ≤ rv0 := sobolevSeminormT_le_hsStarNorm le_rfl hv
    have hcs : A * b₁ + B * b₂ ≤ rv0 * (b₁ + b₂) := by nlinarith
    nlinarith [sq_nonneg b₁, sq_nonneg b₂, mul_nonneg hb₁0 hb₂0]
  rw [hsStarNorm_def]
  calc Real.sqrt (lpNormT 2 (advectiveStep dt f v) ^ 2 +
          sobolevSeminormT s 2 (advectiveStep dt f v) ^ 2)
      ≤ Real.sqrt ((A + b₁) ^ 2 + (B + b₂) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (lpNormT_nonneg 2 _) hl2 2)
          (pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 _) hsem' 2))
    _ ≤ rv0 + (b₁ + b₂) := hsqrt_le
    _ ≤ (1 + advectiveHsBoundPoly s rf0 rv0 * dt) * rv0 := by
        rw [hpoly_eval]; dsimp only [b₁, b₂]; nlinarith [mul_nonneg hdt0 (hsStarNorm_nonneg s v)]

/-- Existential bivariate polynomial formulation of $H^s(\mathbb{T})$ stability of
$\mathcal{S}_{\Delta t}^{\mathrm{A}}$. -/
theorem lemma_s2_advective_stability {s : ℕ} (hs : 2 ≤ s) :
    ∃ P : MvPolynomial (Fin 2) ℝ, (∀ Rf Rv : ℝ, 0 < MvPolynomial.eval ![Rf, Rv] P) ∧
      ∀ {dt : ℝ}, 0 ≤ dt → ∀ {f : ℝ → ℝ} {v : UnitAddCircle → ℝ},
        MemWInftyR s f → MemPeriodicHs s v → dt < advectiveThreshold f v →
        hsStarNorm s (advectiveStep dt f v) ≤
          (1 + MvPolynomial.eval ![wInftyNormR s f, hsStarNorm s v] P * dt) * hsStarNorm s v :=
  ⟨advectiveHsMvPoly s, advectiveHsBoundPoly_pos s,
    fun hdt0 _ _ hf hv hdt ↦ hsStarNorm_advectiveStep_le hs hdt0 hf hv hdt⟩

/-- Periodic-flux specialization of `hsStarNorm_advectiveStep_le`. -/
theorem hsStarNorm_advectiveStep_periodic_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f v : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold (periodicLift f) v) :
    hsStarNorm s (advectiveStep dt (periodicLift f) v) ≤
      (1 + advectiveHsBoundPoly s (wInftyNormT s f) (hsStarNorm s v) * dt) * hsStarNorm s v := by
  rw [← wInftyNormR_periodicLift]
  exact hsStarNorm_advectiveStep_le hs hdt0 (memWInftyR_periodicLift hf) hv hdt

/-- Periodic-flux specialization of `lemma_s2_advective_stability`. -/
theorem lemma_s2_advective_stability_periodic {s : ℕ} (hs : 2 ≤ s) :
    ∃ P : MvPolynomial (Fin 2) ℝ, (∀ Rf Rv : ℝ, 0 < MvPolynomial.eval ![Rf, Rv] P) ∧
      ∀ {dt : ℝ}, 0 ≤ dt → ∀ {f v : UnitAddCircle → ℝ},
        MemPeriodicWInfty s f → MemPeriodicHs s v → dt < advectiveThreshold (periodicLift f) v →
        hsStarNorm s (advectiveStep dt (periodicLift f) v) ≤
          (1 + MvPolynomial.eval ![wInftyNormT s f, hsStarNorm s v] P * dt) * hsStarNorm s v :=
  ⟨advectiveHsMvPoly s, advectiveHsBoundPoly_pos s,
    fun hdt0 _ _ hf hv hdt ↦ hsStarNorm_advectiveStep_periodic_le hs hdt0 hf hv hdt⟩

end Papers.arxiv_2508_03455
