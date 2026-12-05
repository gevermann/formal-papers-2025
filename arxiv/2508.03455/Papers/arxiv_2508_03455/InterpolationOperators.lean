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

public import Papers.arxiv_2508_03455.Defs

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.Floor
import Papers.arxiv_2508_03455.PeriodicSobolev
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Interpolation Operator Stability, Grid-Scheme Equivalence, and Periodic Hermite Interpolation

This module establishes abstract periodic Sobolev projection stability estimates, proves the
equivalence between the nodal grid semi-Lagrangian scheme and functional `semiLagrangianIter`,
develops periodic piecewise-polynomial gluing and integration-by-parts tools, and constructs the
degree-$(2s - 1)$ periodic Hermite interpolation operator $\mathcal{I}_h^{\mathrm{H}}$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.lpNormT_id_sub_interp_le_seminorm`, `lpNormT_id_sub_interp_le_hq`,
  `sobolevSeminormT_sq_eq_interp_orth`, `hsStarNorm_interp_sq_le`, `hsStarNorm_interp_le`,
  `hsWeightedNorm_interp_sq_le`, `hsWeightedNorm_interp_le`
* `Papers.arxiv_2508_03455.tildeIh_semiLagrangianIter_eq`,
  `isGridSemiLagrangianSeq_of_semiLagrangianIter`,
  `tildeIh_eq_semiLagrangianIter_of_isGridSemiLagrangianSeq`
* `Papers.arxiv_2508_03455.periodicHermiteInterp`,
  `isPeriodicHermiteInterp_periodicHermiteInterp`, `periodicHermiteInterp_unique`,
  `isHsProjection_periodicHermiteInterp`, `hasOrthogonalSeminorm_periodicHermiteInterp`,
  `hasL2InterpBound_periodicHermiteInterp`, `hasHsInterpBound_periodicHermiteInterp`

## Source correspondence

* `FSL_main.tex` (`arXiv:2508.03455v2`), Sections 2 and 3.
-/
public section
namespace Papers.arxiv_2508_03455
open MeasureTheory Set Polynomial
open scoped ENNReal ContDiff

/-! ### 1. Periodic $L^2$ and $H^s$ Calculus Helpers -/
private theorem measurePreserving_equivIoc_zero :
    MeasurePreserving (fun z : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) z : ℝ))
      (volume : Measure UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  simpa only [zero_add, Function.comp_def] using
    (measurePreserving_subtype_coe (s := Ioc (0 : ℝ) (0 + 1)) measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := (0 : ℝ)))
private theorem coe_equivIoc_zero (z : UnitAddCircle) :
    (((AddCircle.equivIoc (1 : ℝ) (0 : ℝ) z : Ioc (0 : ℝ) (0 + 1)) : ℝ) : UnitAddCircle) = z :=
  (AddCircle.equivIoc (1 : ℝ) (0 : ℝ)).symm_apply_apply z
private theorem ae_unitAddCircle_of_ae_Ioc {P : UnitAddCircle → Prop}
    (h : ∀ᵐ x : ℝ, x ∈ Ioc (0 : ℝ) 1 → P (x : UnitAddCircle)) : ∀ᵐ z : UnitAddCircle, P z := by
  filter_upwards [measurePreserving_equivIoc_zero.quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mpr h)] with z hz
  simpa only [coe_equivIoc_zero] using hz
private theorem memLp_unitAddCircle_iff_Ioc {p : ℝ≥0∞} (v : UnitAddCircle → ℝ) :
    MemLp v p (volume : Measure UnitAddCircle) ↔
      MemLp (periodicLift v) p (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hmp : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (0 : ℝ) 1)) (volume : Measure UnitAddCircle) := by
    simpa only [zero_add] using UnitAddCircle.measurePreserving_mk (0 : ℝ)
  refine ⟨fun hv ↦ by rw [periodicLift_def]; exact hv.comp_measurePreserving hmp, fun hv ↦ ?_⟩
  have hcomp := hv.comp_measurePreserving measurePreserving_equivIoc_zero
  rwa [Function.comp_def, show (fun z : UnitAddCircle ↦
      periodicLift v (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) z : ℝ)) = v by
    ext z; simp only [periodicLift_apply, coe_equivIoc_zero]] at hcomp

/-- Any integrable function on `UnitAddCircle` pulls back to an interval-integrable function on
$[0, 1]$. -/
theorem intervalIntegrable_zero_one_of_integrable {f : UnitAddCircle → ℝ}
    (hf : Integrable f (volume : Measure UnitAddCircle)) :
    IntervalIntegrable (fun x : ℝ ↦ f (x : UnitAddCircle)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
    (by simpa only [zero_add] using UnitAddCircle.measurePreserving_mk (0 : ℝ)))
private theorem memLp_two_of_continuous_periodicLift {v : UnitAddCircle → ℝ}
    (hv : Continuous (periodicLift v)) : MemLp v 2 (volume : Measure UnitAddCircle) := by
  rw [memLp_unitAddCircle_iff_Ioc]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 1) hv.continuousOn
  refine MemLp.of_bound hv.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)
private theorem contDiff_iteratedDeriv_nat {k m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + k : ℕ) f) : ContDiff ℝ (m : ℕ) (iteratedDeriv k f) := by
  induction k generalizing m f with
  | zero => simpa using hf
  | succ j ih =>
    have hf1 : ContDiff ℝ (((m + j : ℕ) : ℕ∞ω) + 1) f := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf
    rw [contDiff_succ_iff_deriv] at hf1; rw [iteratedDeriv_succ']; exact ih hf1.2.2

/-- Monotonicity of `MemPeriodicHs` in the Sobolev regularity order ($s \le q$). -/
theorem memPeriodicHs_mono {s q : ℕ} (hsq : s ≤ q) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs q v) : MemPeriodicHs s v := by
  rcases hsq.eq_or_lt with rfl | hlt
  · exact hv
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rcases (memPeriodicHs_succ_iff r v).mp hv with ⟨hcd, _, _⟩; cases s with
    | zero =>
      exact (memPeriodicHs_zero_iff v).mpr (memLp_two_of_continuous_periodicLift hcd.continuous)
    | succ m =>
      have hcd_m1 : ContDiff ℝ (1 + m : ℕ) (periodicLift v) :=
        hcd.of_le (by exact_mod_cast (by omega : 1 + m ≤ r))
      refine (memPeriodicHs_succ_iff m v).mpr
        ⟨hcd_m1.of_le (by exact_mod_cast (by omega : m ≤ 1 + m)),
          fun _ _ _ ↦ (contDiff_iteratedDeriv_nat (k := m) (m := 1) hcd_m1).contDiffOn
            |>.absolutelyContinuousOnInterval, ?_⟩
      apply memLp_two_of_continuous_periodicLift; rw [periodicLift_periodicIteratedDeriv]
      exact (contDiff_iteratedDeriv_nat (k := m + 1) (m := 0)
        (by simpa [add_comm] using hcd_m1)).continuous
private theorem iteratedDeriv_linearComb {k : ℕ} {f g : ℝ → ℝ} (a b : ℝ)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) : iteratedDeriv k (fun x ↦ a * f x + b * g x) =
      fun x ↦ a * iteratedDeriv k f x + b * iteratedDeriv k g x := by
  ext x; change iteratedDeriv k ((fun y ↦ a * f y) + (fun y ↦ b * g y)) x = _
  rw [iteratedDeriv_add ((contDiff_const.mul hf).contDiffAt) ((contDiff_const.mul hg).contDiffAt),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- Closure of `MemPeriodicHs s` under real linear combinations, together with almost-everywhere
linearity of `periodicIteratedDeriv s`. -/
theorem memPeriodicHs_linearComb_and_ae {s : ℕ} (a b : ℝ) {v w : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w) :
    MemPeriodicHs s (fun x ↦ a * v x + b * w x) ∧
      (periodicIteratedDeriv s (fun x ↦ a * v x + b * w x) =ᵐ[volume]
        fun x ↦ a * periodicIteratedDeriv s v x + b * periodicIteratedDeriv s w x) := by
  cases s with
  | zero =>
    rw [memPeriodicHs_zero_iff] at hv hw ⊢
    exact ⟨(hv.const_mul a).add (hw.const_mul b), Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | succ m =>
    rw [memPeriodicHs_succ_iff] at hv hw ⊢
    rcases hv with ⟨hv_cd, hv_ac, hv_lp⟩; rcases hw with ⟨hw_cd, hw_ac, hw_lp⟩
    have hlift : periodicLift (fun x ↦ a * v x + b * w x) =
        fun y ↦ a * periodicLift v y + b * periodicLift w y := by ext y; simp
    have hiter : iteratedDeriv m (periodicLift (fun x ↦ a * v x + b * w x)) =
        fun y ↦ a * iteratedDeriv m (periodicLift v) y + b * iteratedDeriv m (periodicLift w) y :=
      hlift ▸ iteratedDeriv_linearComb a b hv_cd hw_cd
    have hae : periodicIteratedDeriv (m + 1) (fun x ↦ a * v x + b * w x) =ᵐ[volume] fun x ↦
        a * periodicIteratedDeriv (m + 1) v x + b * periodicIteratedDeriv (m + 1) w x := by
      apply ae_unitAddCircle_of_ae_Ioc
      filter_upwards [(hv_ac 0 1 zero_le_one).ae_differentiableAt,
        (hw_ac 0 1 zero_le_one).ae_differentiableAt] with y hyf hyg hyIoc
      have hy : y ∈ uIcc (0 : ℝ) 1 :=
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ Ioc_subset_Icc_self hyIoc
      simp only [periodicIteratedDeriv_coe, iteratedDeriv_succ, hiter]
      exact (((hyf hy).hasDerivAt.const_mul a).add ((hyg hy).hasDerivAt.const_mul b)).deriv
    exact ⟨⟨hlift ▸ (contDiff_const.mul hv_cd).add (contDiff_const.mul hw_cd),
      fun x₁ x₂ hx ↦ hiter ▸ ((hv_ac x₁ x₂ hx).const_mul a).add ((hw_ac x₁ x₂ hx).const_mul b),
      ((hv_lp.const_mul a).add (hw_lp.const_mul b)).ae_eq hae.symm⟩, hae⟩

/-- Closure of `MemPeriodicHs s` under real linear combinations. -/
theorem memPeriodicHs_linearComb {s : ℕ} (a b : ℝ) {v w : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w) :
    MemPeriodicHs s (fun x ↦ a * v x + b * w x) := (memPeriodicHs_linearComb_and_ae a b hv hw).1

/-- Every `MemPeriodicHs s v` has `periodicIteratedDeriv s v` in $L^2(\mathbb{T})$. -/
theorem memLp_periodicIteratedDeriv_of_memPeriodicHs {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) :
    MemLp (periodicIteratedDeriv s v) 2 (volume : Measure UnitAddCircle) := by
  cases s with
  | zero => simpa using (memPeriodicHs_zero_iff v).mp hv
  | succ m => exact ((memPeriodicHs_succ_iff m v).mp hv).2.2

/-- Squared $H^s(\mathbb{T})$ seminorm as the integral of $(\partial_x^s v)^2$ over $[0, 1]$. -/
theorem sobolevSeminormT_two_sq_eq_intervalIntegral {s : ℕ} {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) :
    sobolevSeminormT s 2 v ^ 2 = ∫ x in (0 : ℝ)..1, (iteratedDeriv s (periodicLift v) x) ^ 2 := by
  rw [sobolevSeminormT_def,
    lpNormT_two_sq_eq_intervalIntegral (memLp_periodicIteratedDeriv_of_memPeriodicHs hv)]
  congr 1 with x; rw [periodicLift_periodicIteratedDeriv]

/-! ### 2. Abstract Projection Properties and $H^s$-Norm Stability -/
private theorem isHsProjection_neg {s : ℕ} {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    Ih (fun x ↦ -v x) = fun x ↦ -Ih v x := by
  simpa using (isHsProjection_iff s Ih |>.mp hProj).2.1 (-1) 0 v v hv hv
private theorem isHsProjection_sub {s : ℕ} {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) {v w : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w) :
    Ih (fun x ↦ v x - w x) = fun x ↦ Ih v x - Ih w x := by
  simpa [sub_eq_add_neg] using (isHsProjection_iff s Ih |>.mp hProj).2.1 1 (-1) v w hv hw

/-- Residual $L^2(\mathbb{T})$ approximation bound closely tracking `(P2)`. -/
theorem lpNormT_id_sub_interp_le_seminorm {s : ℕ} {h Cs : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (hP2 : HasL2InterpBound s h Cs Ih)
    {w : UnitAddCircle → ℝ} (hw : MemPeriodicHs s w) : lpNormT 2 (fun x ↦ w x - Ih w x) ≤
      Cs * h ^ s * sobolevSeminormT s 2 (fun x ↦ w x - Ih w x) := by
  rcases (isHsProjection_iff s Ih).mp hProj with ⟨hmap, _, hidem⟩
  have hIhw : MemPeriodicHs s (Ih w) := hmap w hw
  have hdiff_hs : MemPeriodicHs s (fun x ↦ w x - Ih w x) := by
    simpa [sub_eq_add_neg] using memPeriodicHs_linearComb 1 (-1) hw hIhw
  have hIh_diff : Ih (fun x ↦ w x - Ih w x) = fun _ ↦ 0 := by
    rw [isHsProjection_sub hProj hw hIhw, hidem w hw]; ext x; simp
  simpa [hIh_diff] using ((hasL2InterpBound_iff s h Cs Ih).mp hP2).2 _ hdiff_hs

/-- Optimal $O(h^q)$ $L^2(\mathbb{T})$ error bound combining `(P2)` and `(P3)`. -/
theorem lpNormT_id_sub_interp_le_hq {s q : ℕ} {h Cs Cq : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)} (hh : 0 ≤ h) (hProj : IsHsProjection s Ih)
    (hP2 : HasL2InterpBound s h Cs Ih) (hP3 : HasHsInterpBound s q h Cq Ih)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs q v) :
    lpNormT 2 (fun x ↦ v x - Ih v x) ≤ Cs * Cq * h ^ q * sobolevSeminormT q 2 v := by
  rcases (hasHsInterpBound_iff s q h Cq Ih).mp hP3 with ⟨hsq, _, hb_q⟩
  have hCs : 0 < Cs := ((hasL2InterpBound_iff s h Cs Ih).mp hP2).1
  calc lpNormT 2 (fun x ↦ v x - Ih v x)
      ≤ Cs * h ^ s * sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) :=
        lpNormT_id_sub_interp_le_seminorm hProj hP2 (memPeriodicHs_mono hsq.le hv)
    _ ≤ Cs * h ^ s * (Cq * h ^ (q - s) * sobolevSeminormT q 2 v) :=
        mul_le_mul_of_nonneg_left (hb_q v hv) (mul_nonneg hCs.le (pow_nonneg hh s))
    _ = Cs * Cq * (h ^ s * h ^ (q - s)) * sobolevSeminormT q 2 v := by ring
    _ = Cs * Cq * h ^ q * sobolevSeminormT q 2 v := by rw [← pow_add, Nat.add_sub_of_le hsq.le]

/-- Pythagorean $H^s$-seminorm identity for a linear idempotent projection satisfying `(P1)`. -/
theorem sobolevSeminormT_sq_eq_interp_orth {s : ℕ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) : sobolevSeminormT s 2 v ^ 2 =
      sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) ^ 2 + sobolevSeminormT s 2 (Ih v) ^ 2 := by
  have hnv : MemPeriodicHs s (fun x ↦ -v x) := by
    simpa using memPeriodicHs_linearComb (-1) 0 hv hv
  have hIh_neg := isHsProjection_neg hProj hv
  have horth := (hasOrthogonalSeminorm_iff s Ih |>.mp hP1) v (fun x ↦ -v x) hv hnv
  have hsub : (fun x ↦ (v x - Ih v x) - Ih (fun y ↦ -v y) x) = v := by
    ext x; simp [congr_fun hIh_neg x]
  rwa [hsub, hIh_neg, sobolevSeminormT_neg] at horth
private theorem lpNormT_interp_sq_le_young {s : ℕ} {h Cs d : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)} (hd : 0 < d)
    (hProj : IsHsProjection s Ih) (hP2 : HasL2InterpBound s h Cs Ih)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    lpNormT 2 (Ih v) ^ 2 ≤ (1 + d) * lpNormT 2 v ^ 2 +
      (1 + 1 / d) * (Cs ^ 2 * h ^ (2 * s) * sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) ^ 2) := by
  have hv0 : MemLp v 2 volume := (memPeriodicHs_zero_iff v).mp (memPeriodicHs_mono s.zero_le hv)
  have htri : lpNormT 2 (Ih v) ≤ lpNormT 2 v + lpNormT 2 (fun x ↦ v x - Ih v x) := by
    rw [lpNormT_def, lpNormT_def, lpNormT_def, show (fun x ↦ v x - Ih v x) = v - Ih v from rfl,
      lpNorm_sub_comm]
    simpa [show v + (Ih v - v) = Ih v by ext x; simp] using
      lpNorm_add_le (f := v) (g := Ih v - v) hv0 (by norm_num)
  have htri_sq := pow_le_pow_left₀ (lpNormT_nonneg 2 _) htri 2
  have hyoung : (lpNormT 2 v + lpNormT 2 (fun x ↦ v x - Ih v x)) ^ 2 ≤
      (1 + d) * lpNormT 2 v ^ 2 + (1 + 1 / d) * lpNormT 2 (fun x ↦ v x - Ih v x) ^ 2 := by
    have hpos : 0 ≤ (d * lpNormT 2 v - lpNormT 2 (fun x ↦ v x - Ih v x)) ^ 2 / d :=
      div_nonneg (sq_nonneg _) hd.le
    have hid : (1 + d) * lpNormT 2 v ^ 2 + (1 + 1 / d) * lpNormT 2 (fun x ↦ v x - Ih v x) ^ 2 -
        (lpNormT 2 v + lpNormT 2 (fun x ↦ v x - Ih v x)) ^ 2 =
        (d * lpNormT 2 v - lpNormT 2 (fun x ↦ v x - Ih v x)) ^ 2 / d := by
      field_simp [hd.ne']; ring
    linarith
  have hres_sq : lpNormT 2 (fun x ↦ v x - Ih v x) ^ 2 ≤
      Cs ^ 2 * h ^ (2 * s) * sobolevSeminormT s 2 (fun x ↦ v x - Ih v x) ^ 2 :=
    (pow_le_pow_left₀ (lpNormT_nonneg 2 _) (lpNormT_id_sub_interp_le_seminorm hProj hP2 hv)
      2).trans_eq (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2])
  exact (htri_sq.trans hyoung).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hres_sq (by positivity)) _)
private theorem le_one_add_mul_of_sq_le {A B d : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hsq : A ^ 2 ≤ (1 + d) * B ^ 2) : A ≤ (1 + d) * B := le_of_sq_le_sq (hsq.trans (by
      nlinarith [mul_nonneg hd (sq_nonneg B), mul_nonneg (sq_nonneg d) (sq_nonneg B)] :
      (1 + d) * B ^ 2 ≤ ((1 + d) * B) ^ 2)) (mul_nonneg (by linarith) hB)

/-- Squared $H^s$-norm (`hsStarNorm`) stability of an interpolation operator satisfying
`IsHsProjection`, `(P1)`, and `(P2)` under $h^{2s} / \Delta t \le C_{\Delta 1}$. -/
theorem hsStarNorm_interp_sq_le {s : ℕ} {h dt CΔ1 Cs : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hh : h ∈ Ioo 0 1) (hdt : dt ∈ Ioo 0 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1)
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    (hP2 : HasL2InterpBound s h Cs Ih) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    hsStarNorm s (Ih v) ^ 2 ≤ (1 + Cs ^ 2 * CΔ1 * dt) * hsStarNorm s v ^ 2 := by
  have hCs : 0 < Cs := (hasL2InterpBound_iff s h Cs Ih |>.mp hP2).1
  have hdt_pos : 0 < dt := hdt.1
  have hCΔ1 : 0 < CΔ1 := (div_pos (pow_pos hh.1 _) hdt_pos).trans_le hratio
  set d : ℝ := Cs ^ 2 * CΔ1 * dt; have hd : 0 < d := by positivity
  set E : ℝ := sobolevSeminormT s 2 (fun x ↦ v x - Ih v x)
  have hy := lpNormT_interp_sq_le_young hd hProj hP2 hv
  have hterm2 : (1 + 1 / d) * (Cs ^ 2 * h ^ (2 * s) * E ^ 2) ≤ (1 + d) * E ^ 2 := by
    calc (1 + 1 / d) * (Cs ^ 2 * h ^ (2 * s) * E ^ 2)
        = ((1 + d) / CΔ1) * (h ^ (2 * s) / dt) * E ^ 2 := by
          have := hCs.ne'; have := hCΔ1.ne'; have := hdt_pos.ne'; dsimp [d]; field_simp; ring
      _ ≤ ((1 + d) / CΔ1) * CΔ1 * E ^ 2 := by gcongr
      _ = (1 + d) * E ^ 2 := by rw [div_mul_cancel₀ _ hCΔ1.ne']
  have horth := sobolevSeminormT_sq_eq_interp_orth hProj hP1 hv
  change sobolevSeminormT s 2 v ^ 2 = E ^ 2 + sobolevSeminormT s 2 (Ih v) ^ 2 at horth
  have hI_nonneg : 0 ≤ sobolevSeminormT s 2 (Ih v) ^ 2 := sq_nonneg _
  rw [hsStarNorm_sq, hsStarNorm_sq]; nlinarith

/-- $H^s$-norm (`hsStarNorm`) stability of an interpolation operator satisfying `IsHsProjection`,
`(P1)`, and `(P2)` under $h^{2s} / \Delta t \le C_{\Delta 1}$. -/
theorem hsStarNorm_interp_le {s : ℕ} {h dt CΔ1 Cs : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hh : h ∈ Ioo 0 1) (hdt : dt ∈ Ioo 0 1) (hratio : h ^ (2 * s) / dt ≤ CΔ1)
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    (hP2 : HasL2InterpBound s h Cs Ih) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    hsStarNorm s (Ih v) ≤ (1 + Cs ^ 2 * CΔ1 * dt) * hsStarNorm s v := by
  have hCΔ1 : 0 < CΔ1 := (div_pos (pow_pos hh.1 _) hdt.1).trans_le hratio
  exact le_one_add_mul_of_sq_le (by have := hdt.1.le; positivity) (hsStarNorm_nonneg s v)
    (hsStarNorm_interp_sq_le hh hdt hratio hProj hP1 hP2 hv)

/-- Squared weighted $H^s$-norm (`hsWeightedNorm`) stability of an interpolation operator
satisfying `IsHsProjection`, `(P1)`, and `(P2)`. -/
theorem hsWeightedNorm_interp_sq_le {s : ℕ} {h dt Cs : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)} (hh : h ∈ Ioo 0 1) (hdt : dt ∈ Ioo 0 1)
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    (hP2 : HasL2InterpBound s h Cs Ih) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    hsWeightedNorm s h dt (Ih v) ^ 2 ≤ (1 + Cs ^ 2 * dt) * hsWeightedNorm s h dt v ^ 2 := by
  have hCs : 0 < Cs := (hasL2InterpBound_iff s h Cs Ih |>.mp hP2).1
  have hdt_pos : 0 < dt := hdt.1; have hh_pos : 0 < h := hh.1
  set d : ℝ := Cs ^ 2 * dt; have hd : 0 < d := by positivity
  set E : ℝ := sobolevSeminormT s 2 (fun x ↦ v x - Ih v x)
  have hy := lpNormT_interp_sq_le_young hd hProj hP2 hv
  have hterm2 : (1 + 1 / d) * (Cs ^ 2 * h ^ (2 * s) * E ^ 2) =
      (1 + d) * ((h ^ (2 * s) / dt) * E ^ 2) := by
    have := hCs.ne'; have := hdt_pos.ne'; dsimp [d]; field_simp; ring
  have hw_nonneg : 0 ≤ (h ^ (2 * s) / dt) * sobolevSeminormT s 2 (Ih v) ^ 2 := by positivity
  have horth := sobolevSeminormT_sq_eq_interp_orth hProj hP1 hv
  change sobolevSeminormT s 2 v ^ 2 = E ^ 2 + sobolevSeminormT s 2 (Ih v) ^ 2 at horth
  rw [hsWeightedNorm_sq s hh_pos.le hdt_pos, hsWeightedNorm_sq s hh_pos.le hdt_pos, horth]
  nlinarith

/-- Weighted $H^s$-norm (`hsWeightedNorm`) stability of an interpolation operator satisfying
`IsHsProjection`, `(P1)`, and `(P2)`. -/
theorem hsWeightedNorm_interp_le {s : ℕ} {h dt Cs : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)} (hh : h ∈ Ioo 0 1) (hdt : dt ∈ Ioo 0 1)
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    (hP2 : HasL2InterpBound s h Cs Ih) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    hsWeightedNorm s h dt (Ih v) ≤ (1 + Cs ^ 2 * dt) * hsWeightedNorm s h dt v :=
  le_one_add_mul_of_sq_le (by have := hdt.1.le; positivity) (hsWeightedNorm_nonneg s h dt v)
    (hsWeightedNorm_interp_sq_le hh hdt hProj hP1 hP2 hv)

/-! ### 3. Equivalence Between Nodal Grid Scheme and Functional Semi-Lagrangian Iteration -/

/-- Injectivity of `PeriodicMesh.gridPoint` on `Fin Nx`. -/
theorem PeriodicMesh.gridPoint_injective {Nx : ℕ} (mesh : PeriodicMesh Nx) :
    Function.Injective mesh.gridPoint := by
  intro m₁ m₂ hm; rw [PeriodicMesh.gridPoint_def, PeriodicMesh.gridPoint_def] at hm
  have hmem : ∀ m : Fin Nx, mesh.nodes m.succ ∈ Ioc (0 : ℝ) (0 + 1) := fun m ↦
    ⟨mesh.nodes_zero ▸ mesh.strictMono (Fin.succ_pos m),
      (zero_add (1 : ℝ)).symm ▸ (mesh.nodes_last ▸ mesh.strictMono.monotone (Fin.le_last m.succ))⟩
  have heq : (⟨mesh.nodes m₁.succ, hmem m₁⟩ : Ioc (0 : ℝ) (0 + 1)) =
      ⟨mesh.nodes m₂.succ, hmem m₂⟩ := (AddCircle.equivIoc (1 : ℝ) (0 : ℝ)).symm.injective hm
  exact Fin.succ_injective Nx (mesh.strictMono.injective (Subtype.ext_iff.mp heq))

/-- Reconstructing `semiLagrangianIter` from its nodal samples under a nodal interpolation
operator `tildeIh`. -/
theorem tildeIh_semiLagrangianIter_eq {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (tildeIh : (Fin Nx → ℝ) → (UnitAddCircle → ℝ))
    (hnodal : ∀ (W : Fin Nx → ℝ) (m : Fin Nx), tildeIh W (mesh.gridPoint m) = W m)
    (ν dt : ℝ) (f : ℝ → ℝ) (u₀ : UnitAddCircle → ℝ) (n : ℕ) :
    let Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ) :=
      fun v ↦ tildeIh (fun m ↦ v (mesh.gridPoint m))
    tildeIh (fun m ↦ semiLagrangianIter Ih ν dt f u₀ n (mesh.gridPoint m)) =
      semiLagrangianIter Ih ν dt f u₀ n := by
  intro Ih; cases n
  · simp only [semiLagrangianIter_zero, Ih]; congr 1; ext m; exact hnodal _ m
  · simp only [semiLagrangianIter_succ, Ih]; congr 1; ext m; exact hnodal _ m
private theorem diffusive_approxChar_expand (ν dt : ℝ) (f : ℝ → ℝ)
    (g : UnitAddCircle → ℝ) (x : UnitAddCircle) (val : ℝ) :
    diffusiveStep ν dt g (x - ((f val * dt : ℝ) : UnitAddCircle)) = (1 / 2 : ℝ) *
        g (x - ((f val * dt + Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) +
      (1 / 2 : ℝ) *
        g (x - ((f val * dt - Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle)) := by
  rw [diffusiveStep_apply, mul_add, show x - ((f val * dt : ℝ) : UnitAddCircle) -
      ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle) =
      x - ((f val * dt + Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle) by
    rw [QuotientAddGroup.mk_add, sub_sub], show x - ((f val * dt : ℝ) : UnitAddCircle) +
      ((Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle) =
      x - ((f val * dt - Real.sqrt 2 * Real.sqrt (ν * dt) : ℝ) : UnitAddCircle) by
    rw [QuotientAddGroup.mk_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub]]

/-- Nodal samples $U^n_m = u_h^n(x_m)$ of `semiLagrangianIter` solve the grid semi-Lagrangian
scheme `IsGridSemiLagrangianSeq` whenever the advective fixed point exists at each step. -/
theorem isGridSemiLagrangianSeq_of_semiLagrangianIter {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (tildeIh : (Fin Nx → ℝ) → (UnitAddCircle → ℝ))
    (hnodal : ∀ (W : Fin Nx → ℝ) (m : Fin Nx), tildeIh W (mesh.gridPoint m) = W m)
    (ν dt : ℝ) (f : ℝ → ℝ) (u₀ : UnitAddCircle → ℝ)
    (hfp : ∀ n : ℕ, ∃ w : UnitAddCircle → ℝ, IsAdvectiveFixedPoint dt f
      (diffusiveStep ν dt
        (semiLagrangianIter (fun v ↦ tildeIh (fun m ↦ v (mesh.gridPoint m))) ν dt f u₀ n)) w) :
    let Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ) :=
      fun v ↦ tildeIh (fun m ↦ v (mesh.gridPoint m))
    let U : ℕ → Fin Nx → ℝ := fun n m ↦ semiLagrangianIter Ih ν dt f u₀ n (mesh.gridPoint m)
    IsGridSemiLagrangianSeq mesh tildeIh ν dt f u₀ U ∧
      ∀ n : ℕ, tildeIh (U n) = semiLagrangianIter Ih ν dt f u₀ n := by
  intro Ih U; have hrec := tildeIh_semiLagrangianIter_eq mesh tildeIh hnodal ν dt f u₀
  refine ⟨(isGridSemiLagrangianSeq_iff mesh tildeIh ν dt f u₀ U).mpr ⟨fun m ↦ ?_, fun n m ↦ ?_⟩,
    hrec⟩
  · dsimp only [U, Ih]; rw [semiLagrangianIter_zero, hnodal]
  · set u_n := semiLagrangianIter Ih ν dt f u₀ n
    set w_n := advectiveStep dt f (diffusiveStep ν dt u_n)
    have hU_succ : U (n + 1) m = w_n (mesh.gridPoint m) := by
      dsimp only [U, Ih, w_n, u_n]; rw [semiLagrangianIter_succ, hnodal]
    have hu_eq : u_n = tildeIh (U n) := (hrec n).symm
    have hxm := (isAdvectiveFixedPoint_iff dt f (diffusiveStep ν dt u_n) w_n).mp
      (isAdvectiveFixedPoint_advectiveStep (hfp n)) (mesh.gridPoint m)
    rw [approxChar_apply, Function.comp_apply, ← hU_succ, hu_eq] at hxm
    exact hxm.trans
      (diffusive_approxChar_expand ν dt f (tildeIh (U n)) (mesh.gridPoint m) (U (n + 1) m))

/-- Converse grid-to-function equivalence: if $U^n$ solves `IsGridSemiLagrangianSeq` and the
advective fixed-point equation admits a unique solution at each step, then $\tilde{\mathcal{I}}_h
[U^n]$ agrees with `semiLagrangianIter` for every $n \in \mathbb{N}$. -/
theorem tildeIh_eq_semiLagrangianIter_of_isGridSemiLagrangianSeq {Nx : ℕ}
    (mesh : PeriodicMesh Nx) (tildeIh : (Fin Nx → ℝ) → (UnitAddCircle → ℝ))
    (ν dt : ℝ) (f : ℝ → ℝ) (u₀ : UnitAddCircle → ℝ) (U : ℕ → Fin Nx → ℝ)
    (hGrid : IsGridSemiLagrangianSeq mesh tildeIh ν dt f u₀ U)
    (huniq : ∀ n : ℕ, ∃ w : UnitAddCircle → ℝ,
      IsAdvectiveFixedPoint dt f (diffusiveStep ν dt (tildeIh (U n))) w ∧ ∀ z : UnitAddCircle → ℝ,
        IsAdvectiveFixedPoint dt f (diffusiveStep ν dt (tildeIh (U n))) z → z = w) :
    let Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ) :=
      fun v ↦ tildeIh (fun m ↦ v (mesh.gridPoint m))
    ∀ n : ℕ, tildeIh (U n) = semiLagrangianIter Ih ν dt f u₀ n := by
  intro Ih n; rw [isGridSemiLagrangianSeq_iff] at hGrid; induction n with
  | zero => rw [semiLagrangianIter_zero]; dsimp only [Ih]; congr 1; ext m; exact hGrid.1 m
  | succ n ih =>
    classical
    obtain ⟨w, hw, hw_uniq⟩ := huniq n
    let z : UnitAddCircle → ℝ := fun x ↦
      if hx : ∃ m : Fin Nx, x = mesh.gridPoint m then U (n + 1) (Classical.choose hx) else w x
    have hz_grid : ∀ m : Fin Nx, z (mesh.gridPoint m) = U (n + 1) m := fun m ↦ by
      dsimp only [z]; split_ifs with hex
      · exact congrArg (U (n + 1)) (mesh.gridPoint_injective (Classical.choose_spec hex).symm)
      · exact False.elim (hex ⟨m, rfl⟩)
    have hz_fp : IsAdvectiveFixedPoint dt f (diffusiveStep ν dt (tildeIh (U n))) z := by
      rw [isAdvectiveFixedPoint_iff]; intro x
      by_cases hx : ∃ m : Fin Nx, x = mesh.gridPoint m
      · obtain ⟨m, rfl⟩ := hx
        rw [hz_grid m, approxChar_apply, Function.comp_apply, hz_grid m,
          diffusive_approxChar_expand]; exact hGrid.2 n m
      · have hzx : z x = w x := by dsimp only [z]; split_ifs; rfl
        have hwx := (isAdvectiveFixedPoint_iff dt f _ w).mp hw x
        rw [approxChar_apply, Function.comp_apply] at hwx ⊢; rwa [hzx]
    rw [semiLagrangianIter_succ, ← ih, advectiveStep_eq_of_unique hw hw_uniq]; dsimp only [Ih]
    congr 1; ext m; rw [← hz_grid m, hw_uniq z hz_fp]

/-! ### 4. Periodic Piecewise-Polynomial Gluing, Poincaré Bound, and Orthogonality Tools -/

/-- Decomposition of an interval integral over $[0, 1]$ into cell integrals along `mesh`. -/
theorem PeriodicMesh.sum_cell_intervalIntegral {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) : ∫ x in (0 : ℝ)..1, g x =
      ∑ m : Fin Nx, ∫ x in mesh.nodes m.castSucc..mesh.nodes m.succ, g x := by
  let a : ℕ → ℝ := fun k ↦ if hk : k ≤ Nx then mesh.nodes ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  have ha0 : a 0 = 0 := by simp [a, mesh.nodes_zero]
  have haN : a Nx = 1 := by
    simp [a, show (⟨Nx, Nat.lt_succ_self Nx⟩ : Fin (Nx + 1)) = Fin.last Nx from rfl,
      mesh.nodes_last]
  have hint : ∀ k < Nx, IntervalIntegrable g volume (a k) (a (k + 1)) := fun k hk ↦ by
    have hk1 : k ≤ Nx := hk.le; have hk2 : k + 1 ≤ Nx := hk; refine hg.mono_set ?_
    have hle : a k ≤ a (k + 1) := by
      simp only [a, hk1, hk2, dite_true]; exact mesh.strictMono.monotone (by simp)
    rw [uIcc_of_le zero_le_one, uIcc_of_le hle]; intro x hx
    have h0 : (0 : ℝ) ≤ a k := by
      simp only [a, hk1, dite_true, ← mesh.nodes_zero]
      exact mesh.strictMono.monotone (Fin.zero_le _)
    have h1 : a (k + 1) ≤ 1 := by
      simp only [a, hk2, dite_true, ← mesh.nodes_last]
      exact mesh.strictMono.monotone (Fin.le_last _)
    exact ⟨h0.trans hx.1, hx.2.trans h1⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint; rw [ha0, haN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), g x) Nx]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm1 : m.1 + 1 ≤ Nx := m.2; simp only [a, m.2.le, hm1, dite_true]; rfl

/-- One-dimensional Poincaré–Friedrichs inequality on $[a, b]$ ($a \le b$) when $g(c) = 0$. -/
theorem intervalIntegral_sq_le_of_eq_zero {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : c ∈ Icc a b) (hg : AbsolutelyContinuousOnInterval g a b) (hgc : g c = 0)
    (hd2 : IntervalIntegrable (fun t ↦ (deriv g t) ^ 2) volume a b) :
    ∫ x in a..b, (g x) ^ 2 ≤ (b - a) ^ 2 * ∫ x in a..b, (deriv g x) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · set L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hlt
    have hd_abs : IntervalIntegrable (fun t ↦ |deriv g t|) volume a b :=
      hg.intervalIntegrable_deriv.norm
    set I1 : ℝ := ∫ t in a..b, |deriv g t|; set I2 : ℝ := ∫ t in a..b, (deriv g t) ^ 2
    have hcs : I1 ^ 2 ≤ L * I2 := by
      set M : ℝ := I1 / L
      have h0 : 0 ≤ ∫ t in a..b, (|deriv g t| - M) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
      rw [show (fun t ↦ (|deriv g t| - M) ^ 2) =
          fun t ↦ ((deriv g t) ^ 2 - 2 * M * |deriv g t|) + M ^ 2 by
        ext t; linear_combination (sq_abs (deriv g t)),
        intervalIntegral.integral_add (hd2.sub (hd_abs.const_mul (2 * M)))
          intervalIntegrable_const, intervalIntegral.integral_sub hd2 (hd_abs.const_mul (2 * M)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h0
      change 0 ≤ I2 - 2 * M * I1 + L * M ^ 2 at h0
      rw [show I2 - 2 * M * I1 + L * M ^ 2 = I2 - I1 ^ 2 / L by
        dsimp [M]; field_simp [hL.ne']; ring] at h0
      have hmul := mul_le_mul_of_nonneg_left h0 hL.le
      have hsimpl : L * (I2 - I1 ^ 2 / L) = L * I2 - I1 ^ 2 := by field_simp [hL.ne']
      linarith
    have hpt : ∀ x ∈ Icc a b, (g x) ^ 2 ≤ L * I2 := fun x hx ↦ by
      have hsub : uIcc c x ⊆ uIcc a b := (uIcc_of_le hab).symm ▸ uIcc_subset_Icc hc hx
      have hftc : g x = ∫ t in c..x, deriv g t := by
        have h := (hg.mono hsub).integral_deriv_eq_sub; linarith
      have habs : |g x| ≤ I1 := by
        rw [hftc]
        have h1 : ‖∫ t in c..x, deriv g t‖ ≤ |∫ t in c..x, ‖deriv g t‖| :=
          intervalIntegral.norm_integral_le_abs_integral_norm
        have h2 : |∫ t in c..x, ‖deriv g t‖| = ∫ t in min c x..max c x, |deriv g t| := by
          rcases le_total c x with hcx | hxc
          · rw [min_eq_left hcx, max_eq_right hcx, abs_of_nonneg
              (intervalIntegral.integral_nonneg hcx fun _ _ ↦ norm_nonneg _)]; rfl
          · rw [min_eq_right hxc, max_eq_left hxc, intervalIntegral.integral_symm x c, abs_neg,
              abs_of_nonneg (intervalIntegral.integral_nonneg hxc fun _ _ ↦ norm_nonneg _)]; rfl
        have h3 : ∫ t in min c x..max c x, |deriv g t| ≤ I1 :=
          intervalIntegral.integral_mono_interval (le_min hc.1 hx.1) min_le_max
            (max_le hc.2 hx.2) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hd_abs
        exact (Real.norm_eq_abs (∫ t in c..x, deriv g t) ▸ h1).trans (h2.trans_le h3)
      exact (sq_abs (g x) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hcs
    have hmono := intervalIntegral.integral_mono_on hab
      ((hg.continuousOn.pow 2).intervalIntegrable (μ := volume)) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; exact hmono.trans_eq (by ring)

/-- Iterated real derivative of polynomial evaluation agrees with iterated formal derivative. -/
theorem iteratedDeriv_eval_poly (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ (derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => ext x; simp
  | succ j ih =>
    have hd : deriv (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ (derivative p).eval x :=
      funext fun x ↦ (p.hasDerivAt x).deriv
    rw [iteratedDeriv_succ', hd, ih (derivative p)]; ext x; rw [Function.iterate_succ_apply]

/-- Smoothness-$r$, degree-$l$ periodic interface compatibility for cell polynomials on `mesh`. -/
def IsPeriodicCompatiblePoly {Nx : ℕ} (mesh : PeriodicMesh Nx) (r l : ℕ)
    (P : Fin Nx → ℝ[X]) : Prop := (∀ m : Fin Nx, (P m).natDegree ≤ l) ∧
  (∀ (m₁ m₂ : Fin Nx), m₁.1 + 1 = m₂.1 → ∀ j ≤ r,
    (derivative^[j] (P m₁)).eval (mesh.nodes m₁.succ) =
      (derivative^[j] (P m₂)).eval (mesh.nodes m₂.castSucc)) ∧ (∀ j ≤ r,
    (derivative^[j] (P ⟨Nx - 1, Nat.sub_lt mesh.pos Nat.zero_lt_one⟩)).eval 1 =
      (derivative^[j] (P ⟨0, mesh.pos⟩)).eval 0)

/-- Unfolding characterization for `IsPeriodicCompatiblePoly`. -/
@[simp]
theorem isPeriodicCompatiblePoly_iff {Nx : ℕ} (mesh : PeriodicMesh Nx) (r l : ℕ)
    (P : Fin Nx → ℝ[X]) : IsPeriodicCompatiblePoly mesh r l P ↔
      (∀ m : Fin Nx, (P m).natDegree ≤ l) ∧ (∀ (m₁ m₂ : Fin Nx), m₁.1 + 1 = m₂.1 → ∀ j ≤ r,
        (derivative^[j] (P m₁)).eval (mesh.nodes m₁.succ) =
          (derivative^[j] (P m₂)).eval (mesh.nodes m₂.castSucc)) ∧ (∀ j ≤ r,
        (derivative^[j] (P ⟨Nx - 1, Nat.sub_lt mesh.pos Nat.zero_lt_one⟩)).eval 1 =
          (derivative^[j] (P ⟨0, mesh.pos⟩)).eval 0) := by rfl
private theorem exists_cell_Ico_of_mem_Ico {Nx : ℕ} (mesh : PeriodicMesh Nx) {y : ℝ}
    (hy : y ∈ Ico (0 : ℝ) 1) :
    ∃ m : Fin Nx, y ∈ Ico (mesh.nodes m.castSucc) (mesh.nodes m.succ) := by
  suffices ∀ k : ℕ, (hk : k ≤ Nx) → y < mesh.nodes ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ m : Fin Nx, y ∈ Ico (mesh.nodes m.castSucc) (mesh.nodes m.succ) by
    exact this Nx le_rfl ((show (⟨Nx, Nat.lt_succ_self Nx⟩ : Fin (Nx + 1)) = Fin.last Nx from
      rfl).symm ▸ mesh.nodes_last.symm ▸ hy.2)
  intro k; induction k with
  | zero =>
    intro _ hlt
    rw [show (⟨0, Nat.zero_lt_succ Nx⟩ : Fin (Nx + 1)) = 0 from rfl, mesh.nodes_zero] at hlt
    exact False.elim (not_lt.mpr hy.1 hlt)
  | succ j ih =>
    intro hj hlt; by_cases hj' : y < mesh.nodes ⟨j, by omega⟩
    · exact ih (by omega) hj'
    · exact ⟨⟨j, hj⟩, ⟨not_lt.mp hj', hlt⟩⟩

/-- Functions on `UnitAddCircle` whose `periodicLift`s agree on every closed cell are equal. -/
theorem eq_of_periodicLift_eq_on_cells {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {w₁ w₂ : UnitAddCircle → ℝ}
    (h : ∀ m : Fin Nx, ∀ x ∈ mesh.cell m, periodicLift w₁ x = periodicLift w₂ x) : w₁ = w₂ := by
  ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨m, hm⟩ := exists_cell_Ico_of_mem_Ico mesh ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have h1 := (periodic_periodicLift w₁).int_mul ⌊x⌋ (Int.fract x)
  have h2 := (periodic_periodicLift w₂).int_mul ⌊x⌋ (Int.fract x)
  rw [mul_one, Int.fract_add_floor] at h1 h2
  rw [← periodicLift_apply w₁, ← periodicLift_apply w₂, h1, h2]
  exact h m (Int.fract x) ((mesh.cell_def m).symm ▸ ⟨hm.1, hm.2.le⟩)

/-- Closure of `MemPiecewisePolySpace mesh r l` under real linear combinations. -/
theorem memPiecewisePolySpace_linearComb {Nx r l : ℕ} {mesh : PeriodicMesh Nx} (a b : ℝ)
    {v w : UnitAddCircle → ℝ} (hv : MemPiecewisePolySpace mesh r l v)
    (hw : MemPiecewisePolySpace mesh r l w) :
    MemPiecewisePolySpace mesh r l (fun x ↦ a * v x + b * w x) := by
  rcases (memPiecewisePolySpace_iff mesh r l v).mp hv with ⟨hcd_v, hcell_v⟩
  rcases (memPiecewisePolySpace_iff mesh r l w).mp hw with ⟨hcd_w, hcell_w⟩
  rw [memPiecewisePolySpace_iff]
  have hlift : periodicLift (fun x ↦ a * v x + b * w x) =
      fun x ↦ a * periodicLift v x + b * periodicLift w x := by ext x; simp
  refine ⟨hlift ▸ (contDiff_const.mul hcd_v).add (contDiff_const.mul hcd_w), fun m ↦ ?_⟩
  obtain ⟨pv, hpv_deg, hpv_ev⟩ := hcell_v m; obtain ⟨pw, hpw_deg, hpw_ev⟩ := hcell_w m
  refine ⟨a • pv + b • pw, (natDegree_add_le _ _).trans
    (max_le ((natDegree_smul_le a pv).trans hpv_deg)
      ((natDegree_smul_le b pw).trans hpw_deg)), fun x hx ↦ ?_⟩
  simp [periodicLift_apply, ← hpv_ev x hx, ← hpw_ev x hx]
private theorem unique_cell_Ico {Nx : ℕ} (mesh : PeriodicMesh Nx) {y : ℝ} {m₁ m₂ : Fin Nx}
    (h1 : y ∈ Ico (mesh.nodes m₁.castSucc) (mesh.nodes m₁.succ))
    (h2 : y ∈ Ico (mesh.nodes m₂.castSucc) (mesh.nodes m₂.succ)) : m₁ = m₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : m₁.succ ≤ m₂.castSucc := by simp [Fin.le_iff_val_le_val]; omega
    linarith [h1.2, h2.1, mesh.strictMono.monotone hle]
  · have hle : m₂.succ ≤ m₁.castSucc := by simp [Fin.le_iff_val_le_val]; omega
    linarith [h2.2, h1.1, mesh.strictMono.monotone hle]
private noncomputable def cellIdxOfFract {Nx : ℕ} (mesh : PeriodicMesh Nx) (x : ℝ) : Fin Nx := by
  classical
  exact if hx : ∃ m : Fin Nx, Int.fract x ∈ Ico (mesh.nodes m.castSucc) (mesh.nodes m.succ)
    then Classical.choose hx else ⟨0, mesh.pos⟩
private noncomputable def periodicGlueLift {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (P : Fin Nx → ℝ[X]) (x : ℝ) : ℝ := (P (cellIdxOfFract mesh x)).eval (Int.fract x)
private theorem periodic_periodicGlueLift {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (P : Fin Nx → ℝ[X]) : Function.Periodic (periodicGlueLift mesh P) 1 := fun x ↦ by
  simp only [periodicGlueLift, cellIdxOfFract, Int.fract_add_one]

/-- Glued 1-periodic function on `UnitAddCircle` assembled cellwise from $P$ via `Int.fract`. -/
noncomputable def periodicGluePoly {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (P : Fin Nx → ℝ[X]) : UnitAddCircle → ℝ :=
  Function.Periodic.lift (periodic_periodicGlueLift mesh P)
private theorem periodicLift_periodicGluePoly {Nx : ℕ} (mesh : PeriodicMesh Nx)
    (P : Fin Nx → ℝ[X]) (x : ℝ) : periodicLift (periodicGluePoly mesh P) x =
      (P (cellIdxOfFract mesh x)).eval (Int.fract x) := by
  rw [periodicLift_apply, periodicGluePoly, Function.Periodic.lift_coe]; rfl
private theorem cellIdxOfFract_eq_of_mem_Ico {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {m : Fin Nx} {x : ℝ} (hx : x ∈ Ico (mesh.nodes m.castSucc) (mesh.nodes m.succ)) :
    cellIdxOfFract mesh x = m ∧ Int.fract x = x := by
  have hx01 : x ∈ Ico (0 : ℝ) 1 :=
    ⟨(mesh.nodes_zero ▸ mesh.strictMono.monotone (Fin.zero_le m.castSucc)).trans hx.1,
      hx.2.trans_le (mesh.nodes_last ▸ mesh.strictMono.monotone (Fin.le_last m.succ))⟩
  have hfr : Int.fract x = x := Int.fract_eq_iff.mpr ⟨hx01.1, hx01.2, ⟨0, by simp⟩⟩
  have hx' : Int.fract x ∈ Ico (mesh.nodes m.castSucc) (mesh.nodes m.succ) := hfr.symm ▸ hx
  have hex : ∃ k : Fin Nx, Int.fract x ∈ Ico (mesh.nodes k.castSucc) (mesh.nodes k.succ) :=
    ⟨m, hx'⟩
  refine ⟨?_, hfr⟩; simp only [cellIdxOfFract, hex, dite_true]
  exact unique_cell_Ico mesh (Classical.choose_spec hex) hx'

/-- On every closed cell `mesh.cell m`, `periodicLift (periodicGluePoly mesh P)` agrees with
`(P m).eval` whenever $P$ satisfies $C^0$ periodic node matching. -/
theorem periodicLift_periodicGluePoly_eq_eval {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {r l : ℕ} {P : Fin Nx → ℝ[X]} (hP : IsPeriodicCompatiblePoly mesh r l P)
    (m : Fin Nx) {x : ℝ} (hx : x ∈ mesh.cell m) :
    periodicLift (periodicGluePoly mesh P) x = (P m).eval x := by
  rw [PeriodicMesh.cell_def] at hx; rcases hx.2.lt_or_eq with hlt | rfl
  · obtain ⟨hidx, hfr⟩ := cellIdxOfFract_eq_of_mem_Ico mesh ⟨hx.1, hlt⟩
    rw [periodicLift_periodicGluePoly, hidx, hfr]
  · by_cases hm : m.1 + 1 < Nx
    · let m' : Fin Nx := ⟨m.1 + 1, hm⟩
      have hnode : mesh.nodes m.succ = mesh.nodes m'.castSucc := rfl
      obtain ⟨hidx, hfr⟩ := cellIdxOfFract_eq_of_mem_Ico mesh
        ⟨le_rfl, mesh.strictMono m'.castSucc_lt_succ⟩
      rw [hnode, periodicLift_periodicGluePoly, hidx, hfr]
      simpa [hnode] using (hP.2.1 m m' rfl 0 (Nat.zero_le r)).symm
    · have hpos := mesh.pos
      have hm_eq : m = ⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by ext; simp; omega
      have hsucc : m.succ = Fin.last Nx := by ext; simp; omega
      have hx0 : (0 : ℝ) ∈ Ico (mesh.nodes (⟨0, hpos⟩ : Fin Nx).castSucc)
          (mesh.nodes (⟨0, hpos⟩ : Fin Nx).succ) := by
        rw [show (⟨0, hpos⟩ : Fin Nx).castSucc = 0 from rfl, mesh.nodes_zero]
        exact ⟨le_rfl, mesh.nodes_zero ▸ mesh.strictMono (Fin.succ_pos ⟨0, hpos⟩)⟩
      obtain ⟨hidx0, _⟩ := cellIdxOfFract_eq_of_mem_Ico mesh hx0
      have h1 := periodic_periodicLift (periodicGluePoly mesh P) 0; rw [zero_add] at h1
      rw [hsucc, mesh.nodes_last, h1, periodicLift_periodicGluePoly, Int.fract_zero, hidx0, hm_eq]
      simpa using (hP.2.2 0 (Nat.zero_le r)).symm
private theorem isPeriodicCompatiblePoly_derivative {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {r l : ℕ} {P : Fin Nx → ℝ[X]} (hP : IsPeriodicCompatiblePoly mesh (r + 1) l P) :
    IsPeriodicCompatiblePoly mesh r l (fun m ↦ derivative (P m)) :=
  ⟨fun m ↦ (natDegree_derivative_le (P m)).trans ((Nat.sub_le _ 1).trans (hP.1 m)),
    fun m₁ m₂ hm j hj ↦ by
      simpa [Function.iterate_succ_apply] using hP.2.1 m₁ m₂ hm (j + 1) (Nat.succ_le_succ hj),
    fun j hj ↦ by
      simpa [Function.iterate_succ_apply] using hP.2.2 (j + 1) (Nat.succ_le_succ hj)⟩
private theorem nhdsWithin_periodicGluePoly {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {r l : ℕ} {P : Fin Nx → ℝ[X]} (hP : IsPeriodicCompatiblePoly mesh r l P)
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) : (∃ (mR : Fin Nx), y ∈ mesh.cell mR ∧
      periodicLift (periodicGluePoly mesh P) =ᶠ[nhdsWithin y (Ici y)] fun z ↦ (P mR).eval z) ∧
    ((∃ (mL : Fin Nx), y ∈ mesh.cell mL ∧
        periodicLift (periodicGluePoly mesh P) =ᶠ[nhdsWithin y (Iic y)] fun z ↦ (P mL).eval z) ∨
      (y = 0 ∧ let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt mesh.pos Nat.zero_lt_one⟩
        (1 : ℝ) ∈ mesh.cell m_last ∧
          periodicLift (periodicGluePoly mesh P) =ᶠ[nhdsWithin (0 : ℝ) (Iic 0)]
            fun z ↦ (P m_last).eval (z + 1))) := by
  have hpos := mesh.pos; have hper := periodic_periodicLift (periodicGluePoly mesh P)
  obtain ⟨m, hm⟩ := exists_cell_Ico_of_mem_Ico mesh hy
  have hy_m : y ∈ mesh.cell m := (mesh.cell_def m).symm ▸ ⟨hm.1, hm.2.le⟩
  have hR_mem : Icc y (mesh.nodes m.succ) ∈ nhdsWithin y (Ici y) :=
    mem_nhdsWithin.mpr ⟨Iio (mesh.nodes m.succ), isOpen_Iio, hm.2, fun _ hz ↦ ⟨hz.2, hz.1.le⟩⟩
  have hR : periodicLift (periodicGluePoly mesh P) =ᶠ[nhdsWithin y (Ici y)]
      fun z ↦ (P m).eval z := by
    filter_upwards [hR_mem] with z hz
    exact periodicLift_periodicGluePoly_eq_eval mesh hP m
      ((mesh.cell_def m).symm ▸ ⟨hm.1.trans hz.1, hz.2⟩)
  refine ⟨⟨m, hy_m, hR⟩, ?_⟩; rcases hm.1.lt_or_eq with hlt | heq
  · left; refine ⟨m, hy_m, ?_⟩
    have hL_mem : Icc (mesh.nodes m.castSucc) y ∈ nhdsWithin y (Iic y) := mem_nhdsWithin.mpr
      ⟨Ioi (mesh.nodes m.castSucc), isOpen_Ioi, hlt, fun _ hz ↦ ⟨hz.1.le, hz.2⟩⟩
    filter_upwards [hL_mem] with z hz
    exact periodicLift_periodicGluePoly_eq_eval mesh hP m
      ((mesh.cell_def m).symm ▸ ⟨hz.1, hz.2.trans hm.2.le⟩)
  · by_cases hm0 : m.1 = 0
    · right; have hy0 : y = 0 := by rw [← heq, (Fin.ext hm0 : m.castSucc = 0), mesh.nodes_zero]
      let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
      have hsucc : m_last.succ = Fin.last Nx := by ext; simp [m_last]; omega
      have hlt1 : mesh.nodes m_last.castSucc < 1 :=
        mesh.nodes_last ▸ hsucc ▸ mesh.strictMono m_last.castSucc_lt_succ
      have hL0_mem : Icc (mesh.nodes m_last.castSucc - 1) 0 ∈ nhdsWithin (0 : ℝ) (Iic 0) :=
        mem_nhdsWithin.mpr ⟨Ioi (mesh.nodes m_last.castSucc - 1), isOpen_Ioi,
          mem_Ioi.mpr (by linarith), fun _ hz ↦ ⟨hz.1.le, hz.2⟩⟩
      refine ⟨hy0, by rw [PeriodicMesh.cell_def, hsucc, mesh.nodes_last]; exact ⟨hlt1.le, le_rfl⟩,
        ?_⟩
      filter_upwards [hL0_mem] with z hz
      rw [← hper z]; refine periodicLift_periodicGluePoly_eq_eval mesh hP m_last ?_
      rw [PeriodicMesh.cell_def, hsucc, mesh.nodes_last]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · left; let m_prev : Fin Nx := ⟨m.1 - 1, by omega⟩
      have hnode : mesh.nodes m_prev.succ = y := by
        rw [show m_prev.succ = m.castSucc by ext; simp [m_prev]; omega, heq]
      have hlt_prev : mesh.nodes m_prev.castSucc < y :=
        hnode ▸ mesh.strictMono m_prev.castSucc_lt_succ
      have hLp_mem : Icc (mesh.nodes m_prev.castSucc) y ∈ nhdsWithin y (Iic y) :=
        mem_nhdsWithin.mpr ⟨Ioi (mesh.nodes m_prev.castSucc), isOpen_Ioi, hlt_prev,
          fun _ hz ↦ ⟨hz.1.le, hz.2⟩⟩
      refine ⟨m_prev, by rw [PeriodicMesh.cell_def, hnode]; exact ⟨hlt_prev.le, le_rfl⟩, ?_⟩
      filter_upwards [hLp_mem] with z hz
      exact periodicLift_periodicGluePoly_eq_eval mesh hP m_prev
        (by rw [PeriodicMesh.cell_def, hnode]; exact hz)
private theorem continuous_periodicLift_periodicGluePoly {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {r l : ℕ} {P : Fin Nx → ℝ[X]} (hP : IsPeriodicCompatiblePoly mesh r l P) :
    Continuous (periodicLift (periodicGluePoly mesh P)) := by
  have hper := periodic_periodicLift (periodicGluePoly mesh P)
  rw [continuous_iff_continuousAt]; intro x
  suffices ∀ y ∈ Ico (0 : ℝ) 1, ContinuousAt (periodicLift (periodicGluePoly mesh P)) y by
    let n : ℤ := ⌊x⌋
    have hy := this (x - (n : ℝ))
      (by simpa only [n, Int.fract] using ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
    refine (ContinuousAt.comp (f := fun z : ℝ ↦ z - (n : ℝ)) hy
      (continuousAt_id.sub continuousAt_const)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz := hper.int_mul n (z - (n : ℝ)); rw [mul_one, sub_add_cancel] at hz; exact hz.symm
  intro y hy; obtain ⟨⟨mR, hyR, hR⟩, hL_cases⟩ := nhdsWithin_periodicGluePoly mesh hP hy
  have hcR := (P mR).continuous.continuousWithinAt.congr_of_eventuallyEq hR
    (periodicLift_periodicGluePoly_eq_eval mesh hP mR hyR)
  have hcL : ContinuousWithinAt (periodicLift (periodicGluePoly mesh P)) (Iic y) y := by
    rcases hL_cases with ⟨mL, hyL, hL⟩ | ⟨rfl, h1_mem, hL0⟩
    · exact (P mL).continuous.continuousWithinAt.congr_of_eventuallyEq hL
        (periodicLift_periodicGluePoly_eq_eval mesh hP mL hyL)
    · let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt mesh.pos Nat.zero_lt_one⟩
      have h0 := hper 0; rw [zero_add] at h0
      have hc_sh : Continuous fun z : ℝ ↦ (P m_last).eval (z + 1) :=
        (P m_last).continuous.comp (continuous_id.add continuous_const)
      refine hc_sh.continuousWithinAt.congr_of_eventuallyEq hL0 ?_
      rw [zero_add, ← h0]; exact periodicLift_periodicGluePoly_eq_eval mesh hP m_last h1_mem
  rw [← continuousWithinAt_univ, ← Iic_union_Ici]; exact hcL.union hcR
private theorem hasDerivAt_periodicLift_periodicGluePoly {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {r l : ℕ} {P : Fin Nx → ℝ[X]} (hP : IsPeriodicCompatiblePoly mesh (r + 1) l P) (x : ℝ) :
    HasDerivAt (periodicLift (periodicGluePoly mesh P))
      (periodicLift (periodicGluePoly mesh (fun m ↦ derivative (P m))) x) x := by
  have hP' := isPeriodicCompatiblePoly_derivative mesh hP
  have hper := periodic_periodicLift (periodicGluePoly mesh P)
  have hper' := periodic_periodicLift (periodicGluePoly mesh (fun m ↦ derivative (P m)))
  suffices ∀ y ∈ Ico (0 : ℝ) 1, HasDerivAt (periodicLift (periodicGluePoly mesh P))
      (periodicLift (periodicGluePoly mesh (fun m ↦ derivative (P m))) y) y by
    let n : ℤ := ⌊x⌋
    have hy := this (x - (n : ℝ))
      (by simpa only [n, Int.fract] using ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
    have hcomp := HasDerivAt.comp x hy ((hasDerivAt_id x).sub_const (n : ℝ))
    have hz' := hper'.int_mul n (x - (n : ℝ)); rw [mul_one, sub_add_cancel] at hz'
    rw [mul_one, ← hz'] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    have hz := hper.int_mul n (z - (n : ℝ)); rwa [mul_one, sub_add_cancel] at hz
  intro y hy; obtain ⟨⟨mR, hyR, hR⟩, hL_cases⟩ := nhdsWithin_periodicGluePoly mesh hP hy
  have hdR : HasDerivWithinAt (periodicLift (periodicGluePoly mesh P))
      (periodicLift (periodicGluePoly mesh (fun m ↦ derivative (P m))) y) (Ici y) y := by
    rw [periodicLift_periodicGluePoly_eq_eval mesh hP' mR hyR]
    exact ((P mR).hasDerivAt y).hasDerivWithinAt.congr_of_eventuallyEq hR
      (periodicLift_periodicGluePoly_eq_eval mesh hP mR hyR)
  have hdL : HasDerivWithinAt (periodicLift (periodicGluePoly mesh P))
      (periodicLift (periodicGluePoly mesh (fun m ↦ derivative (P m))) y) (Iic y) y := by
    rcases hL_cases with ⟨mL, hyL, hL⟩ | ⟨rfl, h1_mem, hL0⟩
    · rw [periodicLift_periodicGluePoly_eq_eval mesh hP' mL hyL]
      exact ((P mL).hasDerivAt y).hasDerivWithinAt.congr_of_eventuallyEq hL
        (periodicLift_periodicGluePoly_eq_eval mesh hP mL hyL)
    · let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt mesh.pos Nat.zero_lt_one⟩
      have h0' := hper' 0; rw [zero_add] at h0'
      rw [← h0', periodicLift_periodicGluePoly_eq_eval mesh hP' m_last h1_mem]
      have hd_shift : HasDerivAt (fun z : ℝ ↦ (P m_last).eval (z + 1))
          ((derivative (P m_last)).eval 1) 0 := by
        simpa only [Function.comp_def, id_eq, zero_add, mul_one] using HasDerivAt.comp (0 : ℝ)
          ((P m_last).hasDerivAt ((0 : ℝ) + 1)) ((hasDerivAt_id (0 : ℝ)).add_const 1)
      have h0 := hper 0; rw [zero_add] at h0
      refine hd_shift.hasDerivWithinAt.congr_of_eventuallyEq hL0 ?_
      rw [zero_add, ← h0]; exact periodicLift_periodicGluePoly_eq_eval mesh hP m_last h1_mem
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hdL.union hdR

/-- If $P$ satisfies `IsPeriodicCompatiblePoly mesh r l P`, then `periodicGluePoly mesh P` lies in
`MemPiecewisePolySpace mesh r l` with $j$-th derivative ($j \le r$) matching $P^{(j)}$. -/
theorem memPiecewisePolySpace_periodicGluePoly {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {r l : ℕ} {P : Fin Nx → ℝ[X]} (hP : IsPeriodicCompatiblePoly mesh r l P) :
    MemPiecewisePolySpace mesh r l (periodicGluePoly mesh P) ∧
      ∀ j ≤ r, iteratedDeriv j (periodicLift (periodicGluePoly mesh P)) =
        periodicLift (periodicGluePoly mesh (fun m ↦ derivative^[j] (P m))) := by
  induction r generalizing P with
  | zero =>
    refine ⟨(memPiecewisePolySpace_iff mesh 0 l _).mpr
      ⟨contDiff_zero.mpr (continuous_periodicLift_periodicGluePoly mesh hP),
        fun m ↦ ⟨P m, hP.1 m, fun x hx ↦ periodicLift_periodicGluePoly_eq_eval mesh hP m hx⟩⟩,
      fun j hj ↦ by rcases Nat.eq_zero_of_le_zero hj with rfl; simp⟩
  | succ r ih =>
    obtain ⟨hmem', hiter'⟩ := ih (isPeriodicCompatiblePoly_derivative mesh hP)
    rw [memPiecewisePolySpace_iff] at hmem' ⊢
    have hderiv_at := hasDerivAt_periodicLift_periodicGluePoly mesh hP
    have hderiv_eq : deriv (periodicLift (periodicGluePoly mesh P)) =
        periodicLift (periodicGluePoly mesh (fun m ↦ derivative (P m))) :=
      funext fun x ↦ (hderiv_at x).deriv
    have hcd : ContDiff ℝ (r + 1 : ℕ) (periodicLift (periodicGluePoly mesh P)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (contDiff_succ_iff_deriv (n := (r : ℕ∞ω))).mpr
        ⟨fun x ↦ (hderiv_at x).differentiableAt, fun hω ↦ by simp at hω, hderiv_eq ▸ hmem'.1⟩
    refine ⟨⟨hcd, fun m ↦ ⟨P m, hP.1 m,
      fun x hx ↦ periodicLift_periodicGluePoly_eq_eval mesh hP m hx⟩⟩, fun j hj ↦ ?_⟩
    cases j with
    | zero => simp
    | succ j =>
      rw [iteratedDeriv_succ', hderiv_eq, hiter' j (Nat.le_of_succ_le_succ hj),
        show (fun m ↦ derivative^[j] (derivative (P m))) = fun m ↦ derivative^[j + 1] (P m) from
          funext fun m ↦ Function.iterate_succ_apply _ j (P m)]

/-- Cellwise polynomial derivative matching on open cells and (for $j \le r$) on closed cells. -/
theorem iteratedDeriv_eq_of_memPiecewisePolySpace {Nx r : ℕ} {mesh : PeriodicMesh Nx}
    {w : UnitAddCircle → ℝ} (hcd : ContDiff ℝ (r : ℕ) (periodicLift w))
    {m : Fin Nx} {p : ℝ[X]} (hp : ∀ x ∈ mesh.cell m, periodicLift w x = p.eval x) :
    (∀ (j : ℕ) (x : ℝ), x ∈ Ioo (mesh.nodes m.castSucc) (mesh.nodes m.succ) →
      iteratedDeriv j (periodicLift w) x = (derivative^[j] p).eval x) ∧
    (∀ j ≤ r, ∀ x ∈ mesh.cell m,
      iteratedDeriv j (periodicLift w) x = (derivative^[j] p).eval x) := by
  have h_open : ∀ (j : ℕ) (x : ℝ), x ∈ Ioo (mesh.nodes m.castSucc) (mesh.nodes m.succ) →
      iteratedDeriv j (periodicLift w) x = (derivative^[j] p).eval x := fun j x hx ↦ by
    have hev : periodicLift w =ᶠ[nhds x] fun y ↦ p.eval y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hp y ((mesh.cell_def m).symm ▸ Ioo_subset_Icc_self hy)
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_eval_poly]
  refine ⟨h_open, fun j hj ↦ ?_⟩
  have hcd_j := contDiff_iteratedDeriv_nat (hcd.of_le (by exact_mod_cast (by omega : 0 + j ≤ r)))
  have hsub := closure_minimal (fun x hx ↦ h_open j x hx)
    (isClosed_eq hcd_j.continuous (derivative^[j] p).continuous)
  rwa [closure_Ioo (mesh.strictMono m.castSucc_lt_succ).ne, ← mesh.cell_def m] at hsub

/-- Shifted polynomial evaluation $x \mapsto q(x - c)$ is absolutely continuous on $[a, b]$. -/
theorem absolutelyContinuousOnInterval_poly_shift (q : ℝ[X]) (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x ↦ q.eval (x - c)) a b := by
  have hhd : ∀ x : ℝ, HasDerivAt (fun t ↦ q.eval (t - c)) ((derivative q).eval (x - c)) x :=
    fun x ↦ by simpa only [Function.comp_def, id_eq, mul_one] using
      HasDerivAt.comp x (q.hasDerivAt (x - c)) ((hasDerivAt_id x).sub_const c)
  have hcd : ContDiff ℝ (1 : ℕ) (fun x ↦ q.eval (x - c)) := by
    simpa using contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hhd x).differentiableAt,
      fun hω ↦ by simp at hω, contDiff_zero.mpr <| by
        rw [show deriv (fun t ↦ q.eval (t - c)) = fun x ↦ (derivative q).eval (x - c)
          from funext fun x ↦ (hhd x).deriv]
        exact (derivative q).continuous.comp (continuous_id.sub continuous_const)⟩
  exact hcd.contDiffOn.absolutelyContinuousOnInterval

/-- Every function in $V_h^{s-1, l}$ ($1 \le s$) belongs to $H^s(\mathbb{T})$. -/
theorem memPeriodicHs_of_memPiecewisePolySpace {Nx s l : ℕ} {mesh : PeriodicMesh Nx}
    (hs : 1 ≤ s) {w : UnitAddCircle → ℝ} (hw : MemPiecewisePolySpace mesh (s - 1) l w) :
    MemPeriodicHs s w := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  rcases (memPiecewisePolySpace_iff mesh _ l w).mp hw with ⟨hcd, hcells⟩
  simp only [Nat.add_sub_cancel] at hcd; rw [memPeriodicHs_succ_iff]
  choose P _ hPcell using hcells; set g := iteratedDeriv r (periodicLift w)
  have hg_per : Function.Periodic g 1 :=
    Function.Periodic.iteratedDeriv (periodic_periodicLift w) r
  have hg_cell : ∀ m : Fin Nx, ∀ x ∈ mesh.cell m, g x = (derivative^[r] (P m)).eval x :=
    fun m ↦ (iteratedDeriv_eq_of_memPiecewisePolySpace hcd (hPcell m)).2 r le_rfl
  have hac_int : ∀ n : ℤ, AbsolutelyContinuousOnInterval g (n : ℝ) ((n : ℝ) + 1) := fun n ↦ by
    let sn : Fin (Nx + 1) → ℝ := fun i ↦ mesh.nodes i + (n : ℝ)
    have hac0 : AbsolutelyContinuousOnInterval g (sn 0) (sn (Fin.last Nx)) := by
      apply AbsolutelyContinuousOnInterval.of_subdivision; intro m
      have hle : sn m.castSucc ≤ sn m.succ := by
        dsimp only [sn]; linarith [mesh.strictMono m.castSucc_lt_succ]
      refine (absolutelyContinuousOnInterval_poly_shift (derivative^[r] (P m)) (n : ℝ)
        (sn m.castSucc) (sn m.succ)).congr fun x hx ↦ ?_
      rw [uIcc_of_le hle] at hx
      have hz := hg_per.int_mul n (x - (n : ℝ)); rw [mul_one, sub_add_cancel] at hz
      rw [hz, hg_cell m (x - (n : ℝ)) ((mesh.cell_def m).symm ▸ ⟨by linarith [hx.1],
        by linarith [hx.2]⟩)]
    simpa [sn, mesh.nodes_zero, mesh.nodes_last, add_comm] using hac0
  have hac_nat : ∀ (n : ℤ) (k : ℕ),
      AbsolutelyContinuousOnInterval g (n : ℝ) ((n : ℝ) + (k : ℝ)) := fun n k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hac_int (n + k); push_cast at hstep ⊢
      rw [← add_assoc]; exact ih.trans (by simpa only [add_assoc] using hstep)
  refine ⟨hcd, fun a b hab ↦ ?_, ?_⟩
  · let n : ℤ := ⌊a⌋; let k : ℕ := (⌈b⌉ - ⌊a⌋).toNat
    have ha : (n : ℝ) ≤ a := Int.floor_le a
    have hb : b ≤ (n : ℝ) + (k : ℝ) := by
      have hk_eq : (k : ℤ) = ⌈b⌉ - ⌊a⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr
        (Int.cast_le.mp (by linarith [Int.floor_le a, Int.le_ceil b] : ((⌊a⌋ : ℝ) ≤ (⌈b⌉ : ℝ)))))
      have hnk : (n : ℝ) + (k : ℝ) = (⌈b⌉ : ℝ) := by exact_mod_cast (by omega : n + (k : ℤ) = ⌈b⌉)
      linarith [Int.le_ceil b]
    exact (hac_nat n k).mono
      ((uIcc_of_le hab).symm ▸ (uIcc_of_le (ha.trans (hab.trans hb))).symm ▸ Icc_subset_Icc ha hb)
  · rw [memLp_unitAddCircle_iff_Ioc]; have hpos := mesh.pos
    let pw : ℝ → ℝ := fun x ↦ (derivative^[r + 1] (P (cellIdxOfFract mesh x))).eval x
    let S : Finset ℝ := Finset.univ.image (fun m : Fin Nx ↦ mesh.nodes m.succ)
    have hae_eq : periodicLift (periodicIteratedDeriv (r + 1) w) =ᵐ[volume.restrict (Ioc 0 1)]
        pw := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      have hS_ae : ∀ᵐ x : ℝ, x ∉ (S : Set ℝ) := by
        rw [ae_iff, show {a : ℝ | ¬a ∉ (S : Set ℝ)} = (S : Set ℝ) by ext; simp]
        exact S.finite_toSet.measure_zero volume
      filter_upwards [hS_ae] with x hxS hxIoc
      have hxlt1 : x < 1 := hxIoc.2.lt_of_ne fun h1 ↦ hxS <| by
        rw [h1, Finset.mem_coe, Finset.mem_image]
        refine ⟨⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩, Finset.mem_univ _, ?_⟩
        rw [show (⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ : Fin Nx).succ = Fin.last Nx by
          ext; simp; omega, mesh.nodes_last]
      obtain ⟨m, hm⟩ := exists_cell_Ico_of_mem_Ico mesh ⟨hxIoc.1.le, hxlt1⟩
      have hx_gt : mesh.nodes m.castSucc < x := hm.1.lt_of_ne fun heq ↦ by
        by_cases hm0 : m.1 = 0
        · rw [(Fin.ext hm0 : m.castSucc = 0), mesh.nodes_zero] at heq; linarith [hxIoc.1]
        · exact hxS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨m.1 - 1, by omega⟩,
            Finset.mem_univ _, by rw [show (⟨m.1 - 1, by omega⟩ : Fin Nx).succ = m.castSucc by
              ext; simp; omega, heq]⟩))
      rw [periodicLift_periodicIteratedDeriv,
        (iteratedDeriv_eq_of_memPiecewisePolySpace hcd (hPcell m)).1 (r + 1) x ⟨hx_gt, hm.2⟩]
      dsimp only [pw]; rw [(cellIdxOfFract_eq_of_mem_Ico mesh hm).1]
    choose C hC using fun m : Fin Nx ↦ isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) (derivative^[r + 1] (P m)).continuous.continuousOn
    have hdg : deriv g = periodicLift (periodicIteratedDeriv (r + 1) w) := by
      ext x; rw [periodicLift_periodicIteratedDeriv, iteratedDeriv_succ]
    have hp_meas : AEStronglyMeasurable
        (periodicLift (periodicIteratedDeriv (r + 1) w)) (volume.restrict (Ioc 0 1)) := by
      rw [← hdg]; exact (by simpa using hac_int 0 : AbsolutelyContinuousOnInterval g 0 1)
        |>.intervalIntegrable_deriv.1.aestronglyMeasurable
    refine MemLp.of_bound hp_meas ((Finset.univ : Finset (Fin Nx)).sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) C) ?_
    filter_upwards [hae_eq, ae_restrict_mem measurableSet_Ioc] with x hxeq hxIoc
    rw [hxeq]; exact (hC _ x (Ioc_subset_Icc_self hxIoc)).trans
      (Finset.le_sup' C (Finset.mem_univ _))
private theorem sobolevSeminormT_sq_linearComb {s : ℕ} (a b : ℝ) {f g : UnitAddCircle → ℝ}
    (hf : MemPeriodicHs s f) (hg : MemPeriodicHs s g) :
    sobolevSeminormT s 2 (fun x ↦ a * f x + b * g x) ^ 2 =
      a ^ 2 * sobolevSeminormT s 2 f ^ 2 + b ^ 2 * sobolevSeminormT s 2 g ^ 2 +
        2 * a * b * ∫ x in (0 : ℝ)..1,
          iteratedDeriv s (periodicLift f) x * iteratedDeriv s (periodicLift g) x := by
  obtain ⟨_, hae⟩ := memPeriodicHs_linearComb_and_ae a b hf hg
  have hf_lp := memLp_periodicIteratedDeriv_of_memPeriodicHs hf
  have hg_lp := memLp_periodicIteratedDeriv_of_memPeriodicHs hg
  have hcomb_lp : MemLp (fun z ↦ a * periodicIteratedDeriv s f z +
      b * periodicIteratedDeriv s g z) 2 volume := (hf_lp.const_mul a).add (hg_lp.const_mul b)
  rw [sobolevSeminormT_def, lpNormT_def, lpNorm_congr_ae hae,
    (Lp.norm_eq_lpNorm_of_ae_eq hcomb_lp.coeFn_toLp).symm, hcomb_lp.norm_toLp_sq]
  have hi_a : Integrable (fun z ↦ a ^ 2 * (periodicIteratedDeriv s f z) ^ 2) volume :=
    hf_lp.integrable_sq.const_mul _
  have hi_b : Integrable (fun z ↦ b ^ 2 * (periodicIteratedDeriv s g z) ^ 2) volume :=
    hg_lp.integrable_sq.const_mul _
  have hi_c : Integrable (fun z ↦ (2 * a * b) *
      (periodicIteratedDeriv s f z * periodicIteratedDeriv s g z)) volume :=
    (hf_lp.integrable_mul hg_lp).const_mul _
  have hi_ab : Integrable (fun z ↦ a ^ 2 * (periodicIteratedDeriv s f z) ^ 2 +
      b ^ 2 * (periodicIteratedDeriv s g z) ^ 2) volume := hi_a.add hi_b
  rw [show (fun z : UnitAddCircle ↦
      ‖a * periodicIteratedDeriv s f z + b * periodicIteratedDeriv s g z‖ ^ 2) =
      fun z ↦ (a ^ 2 * (periodicIteratedDeriv s f z) ^ 2 +
        b ^ 2 * (periodicIteratedDeriv s g z) ^ 2) +
        (2 * a * b) * (periodicIteratedDeriv s f z * periodicIteratedDeriv s g z) by
    ext z; rw [Real.norm_eq_abs, sq_abs]; ring,
    integral_add hi_ab hi_c, integral_add hi_a hi_b, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have hpre_f := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
    (fun z : UnitAddCircle ↦ (periodicIteratedDeriv s f z) ^ 2)
  have hpre_g := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
    (fun z : UnitAddCircle ↦ (periodicIteratedDeriv s g z) ^ 2)
  have hpre_fg := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
    (fun z : UnitAddCircle ↦ periodicIteratedDeriv s f z * periodicIteratedDeriv s g z)
  simp only [zero_add, periodicIteratedDeriv_coe] at hpre_f hpre_g hpre_fg
  rw [← hpre_f, ← hpre_g, ← hpre_fg, ← sobolevSeminormT_two_sq_eq_intervalIntegral hf,
    ← sobolevSeminormT_two_sq_eq_intervalIntegral hg]

/-- Criterion for `HasOrthogonalSeminorm s Ih` from vanishing integral of $s$-th derivatives. -/
theorem hasOrthogonalSeminorm_of_integral_mul_eq_zero {s : ℕ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hmap : ∀ v : UnitAddCircle → ℝ, MemPeriodicHs s v → MemPeriodicHs s (Ih v))
    (horth : ∀ v w : UnitAddCircle → ℝ, MemPeriodicHs s v → MemPeriodicHs s w →
      ∫ x in (0 : ℝ)..1, iteratedDeriv s (periodicLift (fun y ↦ v y - Ih v y)) x *
          iteratedDeriv s (periodicLift (Ih w)) x = 0) : HasOrthogonalSeminorm s Ih := by
  rw [hasOrthogonalSeminorm_iff]; intro v w hv hw
  have he : MemPeriodicHs s (fun x ↦ v x - Ih v x) := by
    simpa [sub_eq_add_neg] using memPeriodicHs_linearComb 1 (-1) hv (hmap v hv)
  rw [show (fun x ↦ (v x - Ih v x) - Ih w x) = fun x ↦ 1 * (v x - Ih v x) + (-1) * Ih w x by
    ext x; ring, sobolevSeminormT_sq_linearComb 1 (-1) he (hmap w hw), horth v w hv hw]; ring

/-- High-order `(P3)` reduction ($s < q \le 2s$) via periodic integration by parts. -/
theorem hasHsInterpBound_of_seminorm_lowOrder {s q : ℕ} {h C : ℝ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hsq : s < q) (hq2s : q ≤ 2 * s) (hh : 0 ≤ h) (hC : 0 < C)
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    (hlow : ∀ v : UnitAddCircle → ℝ, MemPeriodicHs q v →
      sobolevSeminormT (2 * s - q) 2 (fun x ↦ v x - Ih v x) ≤
        C * h ^ (q - s) * sobolevSeminormT s 2 (fun x ↦ v x - Ih v x)) :
    HasHsInterpBound s q h C Ih := by
  rw [hasHsInterpBound_iff]; refine ⟨hsq, hC, fun v hv ↦ ?_⟩
  have hv_s : MemPeriodicHs s v := memPeriodicHs_mono hsq.le hv
  have hIhv_s : MemPeriodicHs s (Ih v) := (isHsProjection_iff s Ih |>.mp hProj).1 v hv_s
  set e : UnitAddCircle → ℝ := fun x ↦ v x - Ih v x
  have he_s : MemPeriodicHs s e := by
    simpa [e, sub_eq_add_neg] using memPeriodicHs_linearComb 1 (-1) hv_s hIhv_s
  have horth_self : ∫ x in (0 : ℝ)..1, (iteratedDeriv s (periodicLift e) x) ^ 2 =
      ∫ x in (0 : ℝ)..1,
        iteratedDeriv s (periodicLift e) x * iteratedDeriv s (periodicLift v) x := by
    have hlin := sobolevSeminormT_sq_linearComb 1 (-1) hv_s he_s
    rw [← show Ih v = fun x ↦ 1 * v x + (-1) * e x by ext x; simp [e]] at hlin
    have hpyth := sobolevSeminormT_sq_eq_interp_orth hProj hP1 hv_s
    change sobolevSeminormT s 2 v ^ 2 =
      sobolevSeminormT s 2 e ^ 2 + sobolevSeminormT s 2 (Ih v) ^ 2 at hpyth
    have he_int := sobolevSeminormT_two_sq_eq_intervalIntegral he_s
    have hcomm : (∫ x in (0 : ℝ)..1,
        iteratedDeriv s (periodicLift v) x * iteratedDeriv s (periodicLift e) x) =
        ∫ x in (0 : ℝ)..1,
          iteratedDeriv s (periodicLift e) x * iteratedDeriv s (periodicLift v) x := by
      congr 1 with x; ring
    linarith
  have hibp : ∀ k ≤ q - s, ∫ x in (0 : ℝ)..1,
        iteratedDeriv s (periodicLift e) x * iteratedDeriv s (periodicLift v) x =
      (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
        iteratedDeriv (s - k) (periodicLift e) x * iteratedDeriv (s + k) (periodicLift v) x := by
    intro k hk; induction k with
    | zero => simp
    | succ j ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      have he_sub := (memPeriodicHs_succ_iff (s - (j + 1)) e).mp
        (memPeriodicHs_mono (by omega) he_s)
      have hv_sub := (memPeriodicHs_succ_iff (s + j) v).mp (memPeriodicHs_mono (by omega) hv)
      set fe := iteratedDeriv (s - (j + 1)) (periodicLift e)
      set fv := iteratedDeriv (s + j) (periodicLift v)
      have hfe_per : fe 1 = fe 0 := by
        simpa using Function.Periodic.iteratedDeriv (periodic_periodicLift e) (s - (j + 1)) 0
      have hfv_per : fv 1 = fv 0 := by
        simpa using Function.Periodic.iteratedDeriv (periodic_periodicLift v) (s + j) 0
      have hstep := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
        (hv_sub.2.1 0 1 zero_le_one) (he_sub.2.1 0 1 zero_le_one)
      rw [hfv_per, hfe_per, sub_self, zero_sub] at hstep
      rw [show (fun x ↦ iteratedDeriv (s - j) (periodicLift e) x *
          iteratedDeriv (s + j) (periodicLift v) x) = fun x ↦ fv x * deriv fe x by
        ext x; rw [show s - j = (s - (j + 1)) + 1 by omega, iteratedDeriv_succ, mul_comm],
        hstep, show (fun x ↦ deriv fv x * fe x) =
          fun x ↦ iteratedDeriv (s - (j + 1)) (periodicLift e) x *
            iteratedDeriv (s + (j + 1)) (periodicLift v) x by
        ext x; rw [show s + (j + 1) = (s + j) + 1 by omega, iteratedDeriv_succ, mul_comm],
        pow_succ]; ring
  have hibp_top := hibp (q - s) le_rfl
  rw [show s - (q - s) = 2 * s - q by omega, show s + (q - s) = q by omega] at hibp_top
  have hsq_eq : sobolevSeminormT s 2 e ^ 2 = (-1 : ℝ) ^ (q - s) * ∫ z : UnitAddCircle,
      periodicIteratedDeriv (2 * s - q) e z * periodicIteratedDeriv q v z := by
    rw [sobolevSeminormT_two_sq_eq_intervalIntegral he_s, horth_self, hibp_top]; congr 1
    simpa only [zero_add, periodicIteratedDeriv_coe] using
      UnitAddCircle.intervalIntegral_preimage (0 : ℝ) (fun z : UnitAddCircle ↦
        periodicIteratedDeriv (2 * s - q) e z * periodicIteratedDeriv q v z)
  have he_low_hs : MemPeriodicHs (2 * s - q) e := memPeriodicHs_mono (by omega) he_s
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_periodicIteratedDeriv_of_memPeriodicHs he_low_hs)
    (memLp_periodicIteratedDeriv_of_memPeriodicHs hv)
  have h_int_sq : ∀ {m : ℕ} {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs m u),
      (∫ z : UnitAddCircle, (periodicIteratedDeriv m u z) ^ 2) = sobolevSeminormT m 2 u ^ 2 :=
    fun {m u} hu ↦ (UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
      (fun z : UnitAddCircle ↦ (periodicIteratedDeriv m u z) ^ 2)).symm.trans <| by
        simpa only [zero_add, periodicIteratedDeriv_coe] using
          (sobolevSeminormT_two_sq_eq_intervalIntegral hu).symm
  rw [h_int_sq he_low_hs, h_int_sq hv] at hcs
  have habs_int : |∫ z : UnitAddCircle,
      periodicIteratedDeriv (2 * s - q) e z * periodicIteratedDeriv q v z| ≤
      sobolevSeminormT (2 * s - q) 2 e * sobolevSeminormT q 2 v :=
    le_of_sq_le_sq (by rwa [sq_abs, mul_pow])
      (mul_nonneg (sobolevSeminormT_nonneg _ _ _) (sobolevSeminormT_nonneg _ _ _))
  have hse_sq_le : sobolevSeminormT s 2 e ^ 2 ≤
      (C * h ^ (q - s) * sobolevSeminormT s 2 e) * sobolevSeminormT q 2 v := by
    have h1 : sobolevSeminormT s 2 e ^ 2 = |∫ z : UnitAddCircle,
        periodicIteratedDeriv (2 * s - q) e z * periodicIteratedDeriv q v z| := by
      rw [← abs_of_nonneg (sq_nonneg (sobolevSeminormT s 2 e)), hsq_eq, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    exact (h1.trans_le habs_int).trans
      (mul_le_mul_of_nonneg_right (hlow v hv) (sobolevSeminormT_nonneg _ _ _))
  rcases (sobolevSeminormT_nonneg s 2 e).eq_or_lt with he0 | he_pos
  · rw [← he0]
    exact mul_nonneg (mul_nonneg hC.le (pow_nonneg hh _)) (sobolevSeminormT_nonneg _ _ _)
  · nlinarith

/-! ### 5. Degree-$(2s - 1)$ Periodic Hermite Interpolation $\mathcal{I}_h^{\mathrm{H}}$ -/
private theorem iterate_derivative_add (k : ℕ) (p q : ℝ[X]) :
    derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by
  induction k generalizing p q with | zero => rfl | succ j ih => simp
private theorem iterate_derivative_sub (k : ℕ) (p q : ℝ[X]) :
    derivative^[k] (p - q) = derivative^[k] p - derivative^[k] q := by
  induction k generalizing p q with | zero => rfl | succ j ih => simp
private theorem eval_iterate_derivative_X_sub_C_mul (a : ℝ) :
    ∀ (j : ℕ) (q : ℝ[X]), (derivative^[j + 1] ((X - C a) * q)).eval a =
      (j + 1 : ℝ) * (derivative^[j] q).eval a
  | 0, q => by
    rw [Function.iterate_one, derivative_mul, derivative_sub, derivative_X, derivative_C]; simp
  | i + 1, q => by
    have hmul : derivative ((X - C a) * q) = q + (X - C a) * derivative q := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [Function.iterate_succ_apply derivative (i + 1), hmul,
      iterate_derivative_add (i + 1), eval_add,
      eval_iterate_derivative_X_sub_C_mul a i (derivative q),
      ← Function.iterate_succ_apply derivative i q]; push_cast; ring
private theorem pow_X_sub_C_dvd_of_eval_derivative_eq_zero {p : ℝ[X]} {a : ℝ} {s : ℕ}
    (h : ∀ k < s, (derivative^[k] p).eval a = 0) : (X - C a) ^ s ∣ p := by
  induction s generalizing p with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (h 0 (Nat.zero_lt_succ m))
    rw [pow_succ']; refine mul_dvd_mul_left (X - C a) (ih fun k hk ↦ ?_)
    have hk1 := h (k + 1) (Nat.succ_lt_succ hk); rw [eval_iterate_derivative_X_sub_C_mul] at hk1
    exact (mul_eq_zero.mp hk1).resolve_left (by positivity)
private theorem eq_zero_of_eval_derivative_two_points {p : ℝ[X]} {a b : ℝ} (hab : a ≠ b) {s : ℕ}
    (hp : p ∈ degreeLT ℝ (2 * s)) (ha : ∀ k < s, (derivative^[k] p).eval a = 0)
    (hb : ∀ k < s, (derivative^[k] p).eval b = 0) : p = 0 := by
  by_contra hp_ne
  have hcop : IsCoprime ((X - C a) ^ s) ((X - C b) ^ s) := (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  have hdvd := hcop.mul_dvd (pow_X_sub_C_dvd_of_eval_derivative_eq_zero ha)
    (pow_X_sub_C_dvd_of_eval_derivative_eq_zero hb)
  have hmon_a : ((X - C a) ^ s).Monic := (monic_X_sub_C a).pow s
  have hmon_b : ((X - C b) ^ s).Monic := (monic_X_sub_C b).pow s
  have hdeg_ge : 2 * s ≤ p.natDegree := by
    have hdeg_mul : ((X - C a) ^ s * (X - C b) ^ s).natDegree = 2 * s := by
      rw [hmon_a.natDegree_mul hmon_b, (monic_X_sub_C a).natDegree_pow,
        (monic_X_sub_C b).natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]; omega
    exact hdeg_mul ▸ (hmon_a.mul hmon_b).natDegree_le_of_dvd hp_ne hdvd
  exact absurd ((natDegree_lt_iff_degree_lt hp_ne).mpr (mem_degreeLT.mp hp)) (not_lt.mpr hdeg_ge)
private noncomputable def hermiteEvalMap (a b : ℝ) (s : ℕ) :
    (Fin (2 * s) → ℝ) →ₗ[ℝ] (Fin s → ℝ) × (Fin s → ℝ) where
  toFun c := (fun k ↦ (derivative^[k.1] ((degreeLTEquiv ℝ (2 * s)).symm c).1).eval a,
      fun k ↦ (derivative^[k.1] ((degreeLTEquiv ℝ (2 * s)).symm c).1).eval b)
  map_add' c₁ c₂ := by ext k <;> simp
  map_smul' r c := by ext k <;> simp [eval_smul, smul_eq_mul]
private noncomputable def hermiteEvalEquiv {a b : ℝ} (hab : a ≠ b) (s : ℕ) :
    (Fin (2 * s) → ℝ) ≃ₗ[ℝ] (Fin s → ℝ) × (Fin s → ℝ) := by
  have hinj : Function.Injective (hermiteEvalMap a b s) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    rw [LinearMap.mem_ker, Prod.ext_iff] at hc; set q := (degreeLTEquiv ℝ (2 * s)).symm c
    have hq_sub : q = 0 := Subtype.ext (eq_zero_of_eval_derivative_two_points hab q.2
      (fun k hk ↦ congr_fun hc.1 ⟨k, hk⟩) (fun k hk ↦ congr_fun hc.2 ⟨k, hk⟩))
    exact (degreeLTEquiv ℝ (2 * s)).symm.injective (hq_sub.trans (map_zero _).symm)
  have hfr : Module.finrank ℝ (Fin (2 * s) → ℝ) =
      Module.finrank ℝ ((Fin s → ℝ) × (Fin s → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Nat.two_mul]
  exact LinearEquiv.ofBijective (hermiteEvalMap a b s)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
private noncomputable def hermitePolyTuple {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (v : UnitAddCircle → ℝ) (m : Fin Nx) : ℝ[X] := ((degreeLTEquiv ℝ (2 * s)).symm
    ((hermiteEvalEquiv (mesh.strictMono m.castSucc_lt_succ).ne s).symm
      (fun k : Fin s ↦ periodicIteratedDeriv k.1 v (mesh.nodes m.castSucc : UnitAddCircle),
        fun k : Fin s ↦ periodicIteratedDeriv k.1 v (mesh.nodes m.succ : UnitAddCircle)))).1
private theorem hermitePolyTuple_spec {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ} (hs : 1 ≤ s)
    (v : UnitAddCircle → ℝ) (m : Fin Nx) : (hermitePolyTuple mesh s v m).natDegree ≤ 2 * s - 1 ∧
      (∀ k < s, (derivative^[k] (hermitePolyTuple mesh s v m)).eval (mesh.nodes m.castSucc) =
        periodicIteratedDeriv k v (mesh.nodes m.castSucc : UnitAddCircle)) ∧
      (∀ k < s, (derivative^[k] (hermitePolyTuple mesh s v m)).eval (mesh.nodes m.succ) =
        periodicIteratedDeriv k v (mesh.nodes m.succ : UnitAddCircle)) := by
  dsimp only [hermitePolyTuple]; set hab := (mesh.strictMono m.castSucc_lt_succ).ne
  set va : Fin s → ℝ := fun k ↦
    periodicIteratedDeriv k.1 v (mesh.nodes m.castSucc : UnitAddCircle)
  set vb : Fin s → ℝ := fun k ↦ periodicIteratedDeriv k.1 v (mesh.nodes m.succ : UnitAddCircle)
  have happ := (hermiteEvalEquiv hab s).apply_symm_apply (va, vb); rw [Prod.ext_iff] at happ
  set q := (degreeLTEquiv ℝ (2 * s)).symm ((hermiteEvalEquiv hab s).symm (va, vb))
  refine ⟨?_, fun k hk ↦ congr_fun happ.1 ⟨k, hk⟩, fun k hk ↦ congr_fun happ.2 ⟨k, hk⟩⟩
  by_cases hq0 : q.1 = 0
  · simp [hq0]
  · have hlt := (natDegree_lt_iff_degree_lt hq0).mpr (mem_degreeLT.mp q.2); omega

/-- Degree-$(2s - 1)$ periodic Hermite interpolation operator $\mathcal{I}_h^{\mathrm{H}}$ on
`mesh`, glued cellwise from two-point Hermite polynomials matching periodic derivatives of order
$< s$ at every mesh node. -/
noncomputable def periodicHermiteInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) (s : ℕ)
    (v : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  periodicGluePoly mesh (hermitePolyTuple mesh s v)
private theorem isPeriodicCompatiblePoly_hermitePolyTuple {Nx : ℕ} (mesh : PeriodicMesh Nx)
    {s : ℕ} (hs : 1 ≤ s) (v : UnitAddCircle → ℝ) :
    IsPeriodicCompatiblePoly mesh (s - 1) (2 * s - 1) (hermitePolyTuple mesh s v) := by
  have hpos := mesh.pos
  refine ⟨fun m ↦ (hermitePolyTuple_spec mesh hs v m).1, fun m₁ m₂ hm j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hjs : j < s := Nat.lt_of_le_of_lt hj (Nat.sub_lt hs Nat.zero_lt_one)
    rw [(hermitePolyTuple_spec mesh hs v m₁).2.2 j hjs,
      (hermitePolyTuple_spec mesh hs v m₂).2.1 j hjs,
      congr_arg mesh.nodes (Fin.ext (by simp; omega) : m₁.succ = m₂.castSucc)]
  · have hjs : j < s := Nat.lt_of_le_of_lt hj (Nat.sub_lt hs Nat.zero_lt_one)
    let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
    have hlast : mesh.nodes m_last.succ = 1 := by
      rw [show m_last.succ = Fin.last Nx by ext; simp [m_last]; omega, mesh.nodes_last]
    have h0 : mesh.nodes (⟨0, hpos⟩ : Fin Nx).castSucc = 0 := mesh.nodes_zero
    change (derivative^[j] (hermitePolyTuple mesh s v m_last)).eval 1 =
      (derivative^[j] (hermitePolyTuple mesh s v ⟨0, hpos⟩)).eval 0
    rw [← hlast, ← h0, (hermitePolyTuple_spec mesh hs v m_last).2.2 j hjs,
      (hermitePolyTuple_spec mesh hs v ⟨0, hpos⟩).2.1 j hjs, hlast, h0,
      periodicIteratedDeriv_coe, periodicIteratedDeriv_coe]
    simpa using Function.Periodic.iteratedDeriv (periodic_periodicLift v) j 0
private theorem periodicHermiteInterp_mem_and_nodes {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) (v : UnitAddCircle → ℝ) :
    MemPiecewisePolySpace mesh (s - 1) (2 * s - 1) (periodicHermiteInterp mesh s v) ∧
      ∀ (i : Fin (Nx + 1)) (k : ℕ), k < s →
        iteratedDeriv k (periodicLift (periodicHermiteInterp mesh s v)) (mesh.nodes i) =
          periodicIteratedDeriv k v (mesh.nodes i : UnitAddCircle) := by
  have hcomp := isPeriodicCompatiblePoly_hermitePolyTuple mesh hs v
  have hmem := (memPiecewisePolySpace_periodicGluePoly mesh hcomp).1
  have hcd := ((memPiecewisePolySpace_iff mesh (s - 1) (2 * s - 1) _).mp hmem).1
  refine ⟨hmem, fun i k hk ↦ ?_⟩; have hk_le : k ≤ s - 1 := Nat.le_sub_one_of_lt hk
  by_cases hi0 : i = 0
  · subst hi0; let m0 : Fin Nx := ⟨0, mesh.pos⟩; dsimp only [periodicHermiteInterp]
    rw [(iteratedDeriv_eq_of_memPiecewisePolySpace (r := s - 1) hcd
      (fun x hx ↦ periodicLift_periodicGluePoly_eq_eval mesh hcomp m0 hx)).2 k hk_le _
      ((mesh.cell_def m0).symm ▸ ⟨le_rfl, (mesh.strictMono m0.castSucc_lt_succ).le⟩)]
    exact (hermitePolyTuple_spec mesh hs v m0).2.1 k hk
  · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; dsimp only [periodicHermiteInterp]
    rw [(iteratedDeriv_eq_of_memPiecewisePolySpace (r := s - 1) hcd
      (fun x hx ↦ periodicLift_periodicGluePoly_eq_eval mesh hcomp m hx)).2 k hk_le _
      ((mesh.cell_def m).symm ▸ ⟨(mesh.strictMono m.castSucc_lt_succ).le, le_rfl⟩)]
    exact (hermitePolyTuple_spec mesh hs v m).2.2 k hk

/-- `periodicHermiteInterp mesh s` satisfies `IsPeriodicHermiteInterp mesh s` for $1 \le s$. -/
theorem isPeriodicHermiteInterp_periodicHermiteInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : IsPeriodicHermiteInterp mesh s (periodicHermiteInterp mesh s) := by
  rw [isPeriodicHermiteInterp_iff]; refine ⟨hs, fun v _ ↦ ?_⟩
  obtain ⟨hmem, hnodes⟩ := periodicHermiteInterp_mem_and_nodes mesh hs v
  exact ⟨hmem, fun m k hk ↦ by
    rw [mesh.gridPoint_def, periodicIteratedDeriv_coe]; exact hnodes m.succ k hk⟩
private theorem eq_periodicHermiteInterp_of_nodal {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) {w v : UnitAddCircle → ℝ}
    (hw : MemPiecewisePolySpace mesh (s - 1) (2 * s - 1) w)
    (hnod : ∀ (m : Fin Nx) (k : ℕ), k < s → periodicIteratedDeriv k w (mesh.gridPoint m) =
      periodicIteratedDeriv k v (mesh.gridPoint m)) :
    w = periodicHermiteInterp mesh s v := by
  have hpos := mesh.pos
  rcases (memPiecewisePolySpace_iff mesh (s - 1) (2 * s - 1) w).mp hw with ⟨hcd_w, hcells_w⟩
  have hcomp := isPeriodicCompatiblePoly_hermitePolyTuple mesh hs v
  have hnodes_all : ∀ (i : Fin (Nx + 1)) (k : ℕ), k < s →
      iteratedDeriv k (periodicLift w) (mesh.nodes i) =
        periodicIteratedDeriv k v (mesh.nodes i : UnitAddCircle) := fun i k hk ↦ by
    by_cases hi0 : i = 0
    · subst hi0; let m_last : Fin Nx := ⟨Nx - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
      have hlast : mesh.nodes m_last.succ = 1 := by
        rw [show m_last.succ = Fin.last Nx by ext; simp [m_last]; omega, mesh.nodes_last]
      have hpw := Function.Periodic.iteratedDeriv (periodic_periodicLift w) k 0
      have hpv := Function.Periodic.iteratedDeriv (periodic_periodicLift v) k 0
      rw [zero_add] at hpw hpv; have hml := hnod m_last k hk
      rw [mesh.gridPoint_def, hlast, periodicIteratedDeriv_coe, periodicIteratedDeriv_coe] at hml
      rw [mesh.nodes_zero, periodicIteratedDeriv_coe, ← hpw, hml, hpv]
    · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      rw [← periodicIteratedDeriv_coe, ← mesh.gridPoint_def]; exact hnod m k hk
  refine eq_of_periodicLift_eq_on_cells mesh fun m x hx ↦ ?_
  obtain ⟨q, hq_deg, hq_ev⟩ := hcells_w m
  have hmem_of_deg : ∀ {p : ℝ[X]}, p.natDegree ≤ 2 * s - 1 →
      p ∈ degreeLT ℝ (2 * s) := fun {p} hp ↦ by
    by_cases hp0 : p = 0
    · rw [hp0]; exact Submodule.zero_mem _
    · exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt hp0).mp (by omega))
  have hP_spec := hermitePolyTuple_spec mesh hs v m
  have hcd_sub := (iteratedDeriv_eq_of_memPiecewisePolySpace (r := s - 1) hcd_w hq_ev).2
  have hq_eq : q = hermitePolyTuple mesh s v m := by
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_derivative_two_points (mesh.strictMono m.castSucc_lt_succ).ne
      (Submodule.sub_mem _ (hmem_of_deg hq_deg) (hmem_of_deg hP_spec.1))
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [iterate_derivative_sub, eval_sub, ← hcd_sub k (Nat.le_sub_one_of_lt hk) _
        ((mesh.cell_def m).symm ▸ ⟨le_rfl, (mesh.strictMono m.castSucc_lt_succ).le⟩),
        hnodes_all m.castSucc k hk, hP_spec.2.1 k hk, sub_self]
    · rw [iterate_derivative_sub, eval_sub, ← hcd_sub k (Nat.le_sub_one_of_lt hk) _
        ((mesh.cell_def m).symm ▸ ⟨(mesh.strictMono m.castSucc_lt_succ).le, le_rfl⟩),
        hnodes_all m.succ k hk, hP_spec.2.2 k hk, sub_self]
  rw [hq_ev x hx, hq_eq]; exact (periodicLift_periodicGluePoly_eq_eval mesh hcomp m hx).symm

/-- Uniqueness of degree-$(2s - 1)$ periodic Hermite interpolation on $C^{s-1}(\mathbb{T})$. -/
theorem periodicHermiteInterp_unique {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)} (hIh : IsPeriodicHermiteInterp mesh s Ih)
    {v : UnitAddCircle → ℝ} (hv : ContDiff ℝ (s - 1 : ℕ) (periodicLift v)) :
    Ih v = periodicHermiteInterp mesh s v := by
  rcases (isPeriodicHermiteInterp_iff mesh s Ih).mp hIh with ⟨hs, hspec⟩
  exact eq_periodicHermiteInterp_of_nodal mesh hs (hspec v hv).1 (hspec v hv).2

/-- `periodicHermiteInterp mesh s` is a linear idempotent projection on $H^s(\mathbb{T})$. -/
theorem isHsProjection_periodicHermiteInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : IsHsProjection s (periodicHermiteInterp mesh s) := by
  rw [isHsProjection_iff]; refine ⟨fun v _ ↦ memPeriodicHs_of_memPiecewisePolySpace hs
    (periodicHermiteInterp_mem_and_nodes mesh hs v).1, fun a b v w hv hw ↦ ?_, fun v _ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have hcd_v := ((memPeriodicHs_succ_iff r v).mp hv).1
    have hcd_w := ((memPeriodicHs_succ_iff r w).mp hw).1
    obtain ⟨hm_v, hn_v⟩ := periodicHermiteInterp_mem_and_nodes mesh hs v
    obtain ⟨hm_w, hn_w⟩ := periodicHermiteInterp_mem_and_nodes mesh hs w
    have hcd_Iv := ((memPiecewisePolySpace_iff mesh r _ _).mp hm_v).1
    have hcd_Iw := ((memPiecewisePolySpace_iff mesh r _ _).mp hm_w).1
    symm; refine eq_periodicHermiteInterp_of_nodal mesh hs
      (memPiecewisePolySpace_linearComb a b hm_v hm_w) fun m k hk ↦ ?_
    have hk_le : (k : ℕ∞ω) ≤ (r : ℕ) := by exact_mod_cast (by omega : k ≤ r)
    rw [mesh.gridPoint_def, periodicIteratedDeriv_coe, periodicIteratedDeriv_coe,
      show periodicLift (fun x ↦ a * periodicHermiteInterp mesh (r + 1) v x +
        b * periodicHermiteInterp mesh (r + 1) w x) = fun x ↦
          a * periodicLift (periodicHermiteInterp mesh (r + 1) v) x +
          b * periodicLift (periodicHermiteInterp mesh (r + 1) w) x by ext x; simp,
      show periodicLift (fun x ↦ a * v x + b * w x) = fun x ↦
        a * periodicLift v x + b * periodicLift w x by ext x; simp,
      congr_fun (iteratedDeriv_linearComb a b (hcd_Iv.of_le hk_le) (hcd_Iw.of_le hk_le)) _,
      congr_fun (iteratedDeriv_linearComb a b (hcd_v.of_le hk_le) (hcd_w.of_le hk_le)) _,
      hn_v m.succ k hk, hn_w m.succ k hk, periodicIteratedDeriv_coe, periodicIteratedDeriv_coe]
  · symm; exact eq_periodicHermiteInterp_of_nodal mesh hs
      (periodicHermiteInterp_mem_and_nodes mesh hs v).1 fun _ _ _ ↦ rfl
private theorem hermite_err_iteratedDeriv_node_eq_zero {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v)
    (i : Fin (Nx + 1)) {k : ℕ} (hk : k < s) : iteratedDeriv k
      (periodicLift (fun y ↦ v y - periodicHermiteInterp mesh s v y)) (mesh.nodes i) = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hcd_v := ((memPeriodicHs_succ_iff r v).mp hv).1
  obtain ⟨hm_Iv, hn_Iv⟩ := periodicHermiteInterp_mem_and_nodes mesh hs v
  have hcd_Iv := ((memPiecewisePolySpace_iff mesh r _ _).mp hm_Iv).1
  have hk_le : (k : ℕ∞ω) ≤ (r : ℕ) := by exact_mod_cast (by omega : k ≤ r)
  have hlc := congr_fun (iteratedDeriv_linearComb 1 (-1) (hcd_v.of_le hk_le)
    (hcd_Iv.of_le hk_le)) (mesh.nodes i)
  have hlift : periodicLift (fun y ↦ v y - periodicHermiteInterp mesh (r + 1) v y) = fun y ↦
      1 * periodicLift v y + (-1) * periodicLift (periodicHermiteInterp mesh (r + 1) v) y := by
    ext y; simp [sub_eq_add_neg]
  rw [hlift, hlc, hn_Iv i k hk, periodicIteratedDeriv_coe]; ring

/-- Property `(P1)` (`HasOrthogonalSeminorm s`) for `periodicHermiteInterp mesh s` ($1 \le s$). -/
theorem hasOrthogonalSeminorm_periodicHermiteInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : HasOrthogonalSeminorm s (periodicHermiteInterp mesh s) := by
  have hmap := (isHsProjection_iff s _ |>.mp (isHsProjection_periodicHermiteInterp mesh hs)).1
  refine hasOrthogonalSeminorm_of_integral_mul_eq_zero hmap fun v w hv hw ↦ ?_
  set e : UnitAddCircle → ℝ := fun y ↦ v y - periodicHermiteInterp mesh s v y
  set z : UnitAddCircle → ℝ := periodicHermiteInterp mesh s w
  have he_s : MemPeriodicHs s e := by
    simpa [e, sub_eq_add_neg] using memPeriodicHs_linearComb 1 (-1) hv (hmap v hv)
  have hint01 : IntervalIntegrable (fun x ↦ iteratedDeriv s (periodicLift e) x *
      iteratedDeriv s (periodicLift z) x) volume 0 1 := by
    simpa only [Pi.mul_apply, periodicIteratedDeriv_coe] using
      intervalIntegrable_zero_one_of_integrable ((memLp_periodicIteratedDeriv_of_memPeriodicHs
        he_s).integrable_mul (memLp_periodicIteratedDeriv_of_memPeriodicHs (hmap w hw)))
  rw [mesh.sum_cell_intervalIntegral hint01]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  set a := mesh.nodes m.castSucc; set b := mesh.nodes m.succ
  have hab : a ≤ b := (mesh.strictMono m.castSucc_lt_succ).le
  set Q := hermitePolyTuple mesh s w m
  have hcomp_w := isPeriodicCompatiblePoly_hermitePolyTuple mesh hs w
  have hcd_z := ((memPiecewisePolySpace_iff mesh (s - 1) (2 * s - 1) z).mp
    (periodicHermiteInterp_mem_and_nodes mesh hs w).1).1
  have hcongr : ∫ x in a..b, iteratedDeriv s (periodicLift e) x *
      iteratedDeriv s (periodicLift z) x = ∫ x in a..b,
        iteratedDeriv s (periodicLift e) x * (derivative^[s] Q).eval x := by
    refine intervalIntegral.integral_congr_ae' ?_
      (Filter.Eventually.of_forall fun x hx ↦ False.elim (not_lt_of_ge hab (hx.1.trans_le hx.2)))
    have hne_b : ∀ᵐ x : ℝ, x ≠ b := by
      rw [ae_iff, show {x : ℝ | ¬x ≠ b} = ({b} : Set ℝ) by ext; simp]; exact measure_singleton b
    filter_upwards [hne_b] with x hxb hx
    exact congr_arg _ ((iteratedDeriv_eq_of_memPiecewisePolySpace (r := s - 1) hcd_z
      (fun y hy ↦ periodicLift_periodicGluePoly_eq_eval mesh hcomp_w m hy)).1 s x
      ⟨hx.1, hx.2.lt_of_ne hxb⟩)
  rw [hcongr]
  have hibp : ∀ k ≤ s, ∫ x in a..b, iteratedDeriv s (periodicLift e) x *
      (derivative^[s] Q).eval x = (-1 : ℝ) ^ k * ∫ x in a..b,
        iteratedDeriv (s - k) (periodicLift e) x * (derivative^[s + k] Q).eval x := by
    intro k hk; induction k with
    | zero => simp
    | succ j ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      have he_sub := (memPeriodicHs_succ_iff (s - (j + 1)) e).mp
        (memPeriodicHs_mono (by omega) he_s)
      set fe := iteratedDeriv (s - (j + 1)) (periodicLift e); set qj := derivative^[s + j] Q
      have hstep := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
        (by simpa using absolutelyContinuousOnInterval_poly_shift qj 0 a b) (he_sub.2.1 a b hab)
      rw [show fe a = 0 from hermite_err_iteratedDeriv_node_eq_zero mesh hs hv m.castSucc
          (by omega),
        show fe b = 0 from hermite_err_iteratedDeriv_node_eq_zero mesh hs hv m.succ (by omega),
        mul_zero, mul_zero, sub_self, zero_sub] at hstep
      rw [show (fun x ↦ iteratedDeriv (s - j) (periodicLift e) x * qj.eval x) =
          fun x ↦ qj.eval x * deriv fe x by
        ext x; rw [show s - j = (s - (j + 1)) + 1 by omega, iteratedDeriv_succ, mul_comm],
        hstep, show (fun x ↦ deriv (fun y ↦ qj.eval y) x * fe x) =
          fun x ↦ fe x * (derivative^[s + (j + 1)] Q).eval x by
        ext x; rw [(qj.hasDerivAt x).deriv, mul_comm, show s + (j + 1) = (s + j) + 1 by omega,
          Function.iterate_succ_apply' derivative (s + j) Q], pow_succ]; ring
  rw [hibp s le_rfl, Nat.sub_self, show s + s = 2 * s by omega, iterate_derivative_eq_zero
    (Nat.lt_of_le_of_lt (hermitePolyTuple_spec mesh hs w m).1 (by omega))]; simp
private theorem sobolevSeminormT_hermite_err_le {Nx s d : ℕ} (mesh : PeriodicMesh Nx)
    (hs : 1 ≤ s) (hd : d ≤ s) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    sobolevSeminormT (s - d) 2 (fun x ↦ v x - periodicHermiteInterp mesh s v x) ≤
      mesh.meshSize ^ d *
        sobolevSeminormT s 2 (fun x ↦ v x - periodicHermiteInterp mesh s v x) := by
  set e : UnitAddCircle → ℝ := fun x ↦ v x - periodicHermiteInterp mesh s v x
  have hmap := (isHsProjection_iff s _ |>.mp (isHsProjection_periodicHermiteInterp mesh hs)).1
  have he_s : MemPeriodicHs s e := by
    simpa [e, sub_eq_add_neg] using memPeriodicHs_linearComb 1 (-1) hv (hmap v hv)
  induction d with
  | zero => simp
  | succ j ih =>
    set r := s - (j + 1)
    have he_r1 : MemPeriodicHs (r + 1) e := memPeriodicHs_mono (by omega) he_s
    have he_r : MemPeriodicHs r e := memPeriodicHs_mono (by omega) he_s
    have hint_r : IntervalIntegrable (fun x ↦ (iteratedDeriv r (periodicLift e) x) ^ 2)
        volume 0 1 := by
      simpa only [periodicIteratedDeriv_coe] using intervalIntegrable_zero_one_of_integrable
        (memLp_periodicIteratedDeriv_of_memPeriodicHs he_r).integrable_sq
    have hint_r1 : IntervalIntegrable (fun x ↦ (iteratedDeriv (r + 1) (periodicLift e) x) ^ 2)
        volume 0 1 := by
      simpa only [periodicIteratedDeriv_coe] using intervalIntegrable_zero_one_of_integrable
        (memLp_periodicIteratedDeriv_of_memPeriodicHs he_r1).integrable_sq
    have hsq_step : sobolevSeminormT r 2 e ^ 2 ≤
        (mesh.meshSize * sobolevSeminormT (r + 1) 2 e) ^ 2 := by
      rw [sobolevSeminormT_two_sq_eq_intervalIntegral he_r, mesh.sum_cell_intervalIntegral hint_r,
        mul_pow, sobolevSeminormT_two_sq_eq_intervalIntegral he_r1,
        mesh.sum_cell_intervalIntegral hint_r1, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      set a := mesh.nodes m.castSucc; set b := mesh.nodes m.succ
      have hab : a ≤ b := (mesh.strictMono m.castSucc_lt_succ).le
      have hd_eq : (fun t ↦ (deriv (iteratedDeriv r (periodicLift e)) t) ^ 2) =
          fun t ↦ (iteratedDeriv (r + 1) (periodicLift e) t) ^ 2 := by
        ext t; rw [iteratedDeriv_succ]
      have hd2_int : IntervalIntegrable
          (fun t ↦ (deriv (iteratedDeriv r (periodicLift e)) t) ^ 2) volume a b := by
        rw [hd_eq]; refine hint_r1.mono_set ?_; rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (mesh.nodes_zero ▸ mesh.strictMono.monotone (Fin.zero_le _))
          (mesh.nodes_last ▸ mesh.strictMono.monotone (Fin.le_last _))
      have hpoinc := intervalIntegral_sq_le_of_eq_zero hab ⟨le_rfl, hab⟩
        (((memPeriodicHs_succ_iff r e).mp he_r1).2.1 a b hab)
        (hermite_err_iteratedDeriv_node_eq_zero mesh hs hv m.castSucc (by omega)) hd2_int
      rw [hd_eq] at hpoinc
      have hlen : (b - a) ^ 2 ≤ mesh.meshSize ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hab)
          ((mesh.cellLen_def m).symm ▸ mesh.cellLen_le_meshSize m) 2
      exact hpoinc.trans (mul_le_mul_of_nonneg_right hlen
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _))
    have hstep : sobolevSeminormT r 2 e ≤ mesh.meshSize * sobolevSeminormT (r + 1) 2 e :=
      le_of_sq_le_sq hsq_step
        (mul_nonneg mesh.meshSize_pos.le (sobolevSeminormT_nonneg (r + 1) 2 e))
    calc sobolevSeminormT r 2 e ≤ mesh.meshSize * sobolevSeminormT (s - j) 2 e := by
          rwa [show r + 1 = s - j by omega] at hstep
      _ ≤ mesh.meshSize * (mesh.meshSize ^ j * sobolevSeminormT s 2 e) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hd)) mesh.meshSize_pos.le
      _ = mesh.meshSize ^ (j + 1) * sobolevSeminormT s 2 e := by rw [pow_succ']; ring

/-- Property `(P2)` (`HasL2InterpBound s mesh.meshSize 1`) for `periodicHermiteInterp mesh s`. -/
theorem hasL2InterpBound_periodicHermiteInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s : ℕ}
    (hs : 1 ≤ s) : HasL2InterpBound s mesh.meshSize 1 (periodicHermiteInterp mesh s) := by
  rw [hasL2InterpBound_iff]; refine ⟨zero_lt_one, fun v hv ↦ ?_⟩
  have h1 := sobolevSeminormT_hermite_err_le mesh hs le_rfl hv
  rw [Nat.sub_self, sobolevSeminormT_zero] at h1
  have hpyth := sobolevSeminormT_sq_eq_interp_orth (isHsProjection_periodicHermiteInterp mesh hs)
    (hasOrthogonalSeminorm_periodicHermiteInterp mesh hs) hv
  have hI_sq := sq_nonneg (sobolevSeminormT s 2 (periodicHermiteInterp mesh s v))
  have hse_le : sobolevSeminormT s 2 (fun x ↦ v x - periodicHermiteInterp mesh s v x) ≤
      sobolevSeminormT s 2 v := le_of_sq_le_sq (by linarith) (sobolevSeminormT_nonneg s 2 v)
  rw [one_mul]
  exact h1.trans (mul_le_mul_of_nonneg_left hse_le (pow_nonneg mesh.meshSize_pos.le s))

/-- Property `(P3)` (`HasHsInterpBound s q mesh.meshSize 1`) for `periodicHermiteInterp`. -/
theorem hasHsInterpBound_periodicHermiteInterp {Nx : ℕ} (mesh : PeriodicMesh Nx) {s q : ℕ}
    (hs : 1 ≤ s) (hsq : s < q) (hq2s : q ≤ 2 * s) :
    HasHsInterpBound s q mesh.meshSize 1 (periodicHermiteInterp mesh s) := by
  refine hasHsInterpBound_of_seminorm_lowOrder hsq hq2s mesh.meshSize_pos.le zero_lt_one
    (isHsProjection_periodicHermiteInterp mesh hs)
    (hasOrthogonalSeminorm_periodicHermiteInterp mesh hs) fun v hv ↦ ?_
  have hlow := sobolevSeminormT_hermite_err_le mesh hs (d := q - s) (by omega)
    (memPeriodicHs_mono hsq.le hv)
  rwa [show s - (q - s) = 2 * s - q by omega, ← one_mul (mesh.meshSize ^ (q - s))] at hlow
end Papers.arxiv_2508_03455
