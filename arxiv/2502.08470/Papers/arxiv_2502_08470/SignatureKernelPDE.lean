module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Fin.Basic

/-!
# Signature Transform, Signature Kernel PDE, and Dyadic Finite Differences

Formalizes Section 1 (Definition 1.1 and Theorem 1.1) and Section 2 (integral Goursat PDE,
Remark 2.1, and Definition 2.1) of *Numerical Schemes for Signature Kernels* (`arXiv:2502.08470`)
over an arbitrary real inner product / Hilbert space `V` under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2502_08470
open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Interval Nat NNReal

/-! ### 1. Elementary Integral, Measure, and $C^1$ Helpers -/

private lemma intI_of_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {u u' a b : ℝ}
    (hf : IntegrableOn f (Icc u u') volume) (ha : a ∈ Icc u u') (hb : b ∈ Icc u u') :
    IntervalIntegrable f volume a b := (hf.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
private lemma restrict_Ioc_le {u u' s : ℝ} (hs : s ∈ Icc u u') :
    volume.restrict (Ioc u s) ≤ volume.restrict (Icc u u') :=
  Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl
private lemma restrict_uIoc_le {u u' a b : ℝ} (ha : a ∈ Icc u u') (hb : b ∈ Icc u u') :
    volume.restrict (uIoc a b) ≤ volume.restrict (Icc u u') :=
  Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl
private lemma norm_int_le_pow_div {u s c : ℝ} (hus : u ≤ s) {f : ℝ → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume u s)
    (hle : ∀ᵐ r ∂volume.restrict (Icc u s), ‖f r‖ ≤ c * (r - u) ^ k) :
    ‖∫ r in u..s, f r‖ ≤ c * ((s - u) ^ (k + 1) / ((k : ℝ) + 1)) := by
  have hint : IntervalIntegrable (fun r ↦ c * (r - u) ^ k) volume u s :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow k)).intervalIntegrable u s
  exact (intervalIntegral.norm_integral_le_integral_norm hus).trans <|
    (intervalIntegral.integral_mono_ae_restrict hus hf.norm hint hle).trans_eq (by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ k) u, sub_self, integral_pow]; simp)
private lemma hasDerivAt_int_of_contOn {u u' s : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc u u')) (hs : s ∈ Ioo u u') :
    HasDerivAt (fun τ ↦ ∫ r in u..τ, g r) (g s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (uIcc_subset_Icc (left_mem_Icc.mpr (hs.1.le.trans hs.2.le))
      (Ioo_subset_Icc_self hs))).intervalIntegrable)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hg.continuousAt (Icc_mem_nhds hs.1 hs.2))
private lemma kernelBound_mono {u u' v v' M_x M_y s t : ℝ} (hMx : 0 ≤ M_x) (hMy : 0 ≤ M_y)
    (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') (k : ℕ) :
    (M_x * M_y * (s - u) * (t - v)) ^ k / ((k ! : ℝ) ^ 2) ≤
      (M_x * M_y * (u' - u) * (v' - v)) ^ k / ((k ! : ℝ) ^ 2) := by
  have := sub_nonneg.mpr hs.1; have := sub_nonneg.mpr (hs.1.trans hs.2)
  have := sub_nonneg.mpr ht.1; gcongr; exacts [hs.2, ht.2]
private lemma integrableOn_inner_int {u u' v v' : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))))
    {t : ℝ} (ht : t ∈ Icc v v') :
    IntegrableOn (fun r ↦ ∫ w in v..t, F r w) (Icc u u') volume := by
  change Integrable (fun r ↦ ∫ w in v..t, F r w) (volume.restrict (Icc u u'))
  simp_rw [intervalIntegral.integral_of_le ht.1]
  exact (hF.mono_measure (Measure.prod_mono le_rfl (restrict_Ioc_le ht))).integral_prod_left
private lemma doubleInt_sub_fst {u u' v v' a s t : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))))
    (huu' : u ≤ u') (ha : a ∈ Icc u u') (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    (∫ r in u..s, ∫ w in v..t, F r w) - (∫ r in u..a, ∫ w in v..t, F r w) =
      ∫ r in a..s, ∫ w in v..t, F r w := by
  have hG := integrableOn_inner_int hF ht
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intI_of_Icc hG (left_mem_Icc.mpr huu') ha) (intI_of_Icc hG ha hs)
  linarith
private lemma doubleInt_sub_snd {u u' v v' a s c t : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))))
    (hvv' : v ≤ v') (ha : a ∈ Icc u u') (hs : s ∈ Icc u u')
    (hc : c ∈ Icc v v') (ht : t ∈ Icc v v') :
    (∫ r in a..s, ∫ w in v..t, F r w) - (∫ r in a..s, ∫ w in v..c, F r w) =
      ∫ r in a..s, ∫ w in c..t, F r w := by
  rw [← intervalIntegral.integral_sub (intI_of_Icc (integrableOn_inner_int hF ht) ha hs)
    (intI_of_Icc (integrableOn_inner_int hF hc) ha hs)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp
    (ae_mono (restrict_uIoc_le ha hs) hF.prod_right_ae)] with r hr hrm
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intI_of_Icc (hr hrm) (left_mem_Icc.mpr hvv') hc) (intI_of_Icc (hr hrm) hc ht)]
private lemma eqOn_deriv_derivWithin_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ → V} {u u' : ℝ} : EqOn (deriv x) (derivWithin x (Icc u u')) (Ioo u u') :=
  fun _ hr ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)).symm
private lemma ae_eq_deriv_derivWithin_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ → V} {u u' : ℝ} : deriv x =ᵐ[volume.restrict (Icc u u')] derivWithin x (Icc u u') := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [compl_mem_ae_iff.mpr
    (Set.Finite.measure_zero (s := {u, u'}) (by simp) volume)] with r hr hm
  exact eqOn_deriv_derivWithin_Icc ⟨lt_of_le_of_ne hm.1 fun e ↦ hr (Or.inl e.symm),
    lt_of_le_of_ne hm.2 fun e ↦ hr (Or.inr e)⟩
private lemma ae_meas_bdd_of_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ → V} {u u' : ℝ} (huu' : u < u') (hx : ContDiffOn ℝ 1 x (Icc u u')) :
    AEStronglyMeasurable (deriv x) (volume.restrict (Icc u u')) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv x r‖ ≤ M := by
  have hcont := hx.continuousOn_derivWithin (uniqueDiffOn_Icc huu') le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨(hcont.aestronglyMeasurable measurableSet_Icc).congr ae_eq_deriv_derivWithin_Icc.symm,
    max M 0, le_max_right M 0, ?_⟩
  filter_upwards [ae_eq_deriv_derivWithin_Icc (x := x), ae_restrict_mem measurableSet_Icc] with
    r hr hm; rw [hr]; exact (hM r hm).trans (le_max_left M 0)

/-! ### 2. Definition 1.1: Iterated-Integral Signature Transform and Controlled ODE -/

section InnerProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
section SigCoord
variable {ι : Type*} (b : HilbertBasis ι ℝ V)
/-- Coordinatewise iterated-integral signature transform $S(\gamma)_{[u, s]}$ (Definition 1.1). -/
noncomputable def signatureCoord (x : ℝ → V) (u s : ℝ) : (k : ℕ) → (Fin k → ι) → ℝ
  | 0, _ => 1
  | k + 1, I => ∫ r in u..s, signatureCoord x u r k (I ∘ Fin.castSucc) *
      ⟪b (I (Fin.last k)), deriv x r⟫_ℝ
/-- Level-0 signature coordinate equals `1`. -/
@[simp] theorem signatureCoord_zero (x : ℝ → V) (u s : ℝ) (I : Fin 0 → ι) :
    signatureCoord b x u s 0 I = 1 := by rfl
/-- Recursive integral formula for `signatureCoord` at level `k + 1`. -/
theorem signatureCoord_succ (x : ℝ → V) (u s : ℝ) (k : ℕ) (I : Fin (k + 1) → ι) :
    signatureCoord b x u s (k + 1) I = ∫ r in u..s,
      signatureCoord b x u r k (I ∘ Fin.castSucc) * ⟪b (I (Fin.last k)), deriv x r⟫_ℝ := by rfl
/-- Every positive-level signature coordinate vanishes at `s = u`. -/
@[simp] theorem signatureCoord_self_succ (x : ℝ → V) (u : ℝ) (k : ℕ) (I : Fin (k + 1) → ι) :
    signatureCoord b x u u (k + 1) I = 0 := by simp [signatureCoord_succ]
private lemma integrableOn_mul_inner_basis {x : ℝ → V} {u u' M_x : ℝ} (huu' : u ≤ u') (hM : 0 ≤ M_x)
    (hx_m : AEStronglyMeasurable (deriv x) (volume.restrict (Icc u u')))
    (hx_b : ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv x r‖ ≤ M_x) {g : ℝ → ℝ} (k : ℕ)
    (hg_c : ContinuousOn g (Icc u u'))
    (hg_b : ∀ r ∈ Icc u u', |g r| ≤ (M_x * (r - u)) ^ k / (k ! : ℝ)) (i : ι) :
    IntegrableOn (fun r ↦ g r * ⟪b i, deriv x r⟫_ℝ) (Icc u u') volume := by
  have hB : 0 ≤ (M_x * (u' - u)) ^ k / (k ! : ℝ) := by have := sub_nonneg.mpr huu'; positivity
  refine IntegrableOn.of_bound measure_Icc_lt_top ((hg_c.aestronglyMeasurable measurableSet_Icc).mul
    ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ b i) _).inner hx_m))
    ((M_x * (u' - u)) ^ k / (k ! : ℝ) * M_x) ?_
  filter_upwards [hx_b, ae_restrict_mem measurableSet_Icc] with r hr hm
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hg_b r hm).trans (by have := sub_nonneg.mpr hm.1; gcongr; exact hm.2))
    ((abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hr))
    (abs_nonneg _) hB
/-- Continuity and factorial decay bound for `signatureCoord` under an a.e.-bounded derivative. -/
theorem continuousOn_and_abs_le_signatureCoord {x : ℝ → V} {u u' M_x : ℝ} (huu' : u ≤ u')
    (hM : 0 ≤ M_x) (hx_meas : AEStronglyMeasurable (deriv x) (volume.restrict (Icc u u')))
    (hx_bdd : ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv x r‖ ≤ M_x) (k : ℕ) (I : Fin k → ι) :
    ContinuousOn (fun s ↦ signatureCoord b x u s k I) (Icc u u') ∧
      ∀ s ∈ Icc u u', |signatureCoord b x u s k I| ≤ (M_x * (s - u)) ^ k / (k ! : ℝ) := by
  induction k with
  | zero => exact ⟨continuousOn_const, fun _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨hc, hb⟩ := ih (I ∘ Fin.castSucc)
    have hf := integrableOn_mul_inner_basis b huu' hM hx_meas hx_bdd k hc hb (I (Fin.last k))
    refine ⟨by have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le huu' ▸ hf)
               rwa [uIcc_of_le huu'] at h, fun s hs ↦ ?_⟩
    rw [signatureCoord_succ, ← Real.norm_eq_abs]
    have hsub : volume.restrict (Icc u s) ≤ volume.restrict (Icc u u') :=
      Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl
    have hle : ∀ᵐ r ∂volume.restrict (Icc u s),
        ‖signatureCoord b x u r k (I ∘ Fin.castSucc) * ⟪b (I (Fin.last k)), deriv x r⟫_ℝ‖ ≤
          (M_x ^ (k + 1) / (k ! : ℝ)) * (r - u) ^ k := by
      filter_upwards [ae_mono hsub hx_bdd, ae_restrict_mem measurableSet_Icc] with r hr hm
      rw [Real.norm_eq_abs, abs_mul]
      have hin : |⟪b (I (Fin.last k)), deriv x r⟫_ℝ| ≤ M_x :=
        (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 _, one_mul]; exact hr)
      exact (mul_le_mul (hb r ⟨hm.1, hm.2.trans hs.2⟩) hin (abs_nonneg _)
        (by have := sub_nonneg.mpr hm.1; positivity)).trans_eq (by rw [mul_pow]; ring)
    exact (norm_int_le_pow_div hs.1 k (intI_of_Icc hf (left_mem_Icc.mpr huu') hs) hle).trans_eq
      (by rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]; field_simp)
private lemma integrableOn_sigCoord_inner {x : ℝ → V} {u u' M_x : ℝ} (huu' : u ≤ u') (hM : 0 ≤ M_x)
    (hx_m : AEStronglyMeasurable (deriv x) (volume.restrict (Icc u u')))
    (hx_b : ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv x r‖ ≤ M_x) (k : ℕ) (J : Fin k → ι) (i : ι) :
    IntegrableOn (fun r ↦ signatureCoord b x u r k J * ⟪b i, deriv x r⟫_ℝ) (Icc u u') volume :=
  have ⟨hc, hb⟩ := continuousOn_and_abs_le_signatureCoord b huu' hM hx_m hx_b k J
  integrableOn_mul_inner_basis b huu' hM hx_m hx_b k hc hb i
/-- Controlled differential equation $dS(\gamma)_s = S(\gamma)_s \otimes d\gamma_s$
(Definition 1.1) for a $C^1$ path on `[u, u']`. -/
theorem hasDerivAt_signatureCoord_succ {x : ℝ → V} {u u' : ℝ} (huu' : u < u')
    (hx : ContDiffOn ℝ 1 x (Icc u u')) (k : ℕ) (I : Fin (k + 1) → ι) {s : ℝ} (hs : s ∈ Ioo u u') :
    HasDerivAt (fun τ ↦ signatureCoord b x u τ (k + 1) I)
      (signatureCoord b x u s k (I ∘ Fin.castSucc) * ⟪b (I (Fin.last k)), deriv x s⟫_ℝ) s := by
  obtain ⟨hx_m, _, hM, hx_b⟩ := ae_meas_bdd_of_contDiffOn huu' hx
  have hf := integrableOn_sigCoord_inner b huu'.le hM hx_m hx_b k
    (I ∘ Fin.castSucc) (I (Fin.last k))
  have hc := (continuousOn_and_abs_le_signatureCoord b huu'.le hM hx_m hx_b k (I ∘ Fin.castSucc)).1
  have hfc : ContinuousOn (fun r ↦ signatureCoord b x u r k (I ∘ Fin.castSucc) *
      ⟪b (I (Fin.last k)), deriv x r⟫_ℝ) (Ioo u u') :=
    (hc.mono Ioo_subset_Icc_self).mul (continuousOn_const.inner (((hx.continuousOn_derivWithin
      (uniqueDiffOn_Icc huu') le_rfl).mono Ioo_subset_Icc_self).congr eqOn_deriv_derivWithin_Icc))
  exact intervalIntegral.integral_hasDerivAt_right
    (intI_of_Icc hf (left_mem_Icc.mpr huu'.le) (Ioo_subset_Icc_self hs))
    (hfc.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hfc.continuousAt (Ioo_mem_nhds hs.1 hs.2))
/-- Uniqueness of solutions to $dS_s = S_s \otimes dx_s$, $S_u = 1$ (Definition 1.1). -/
theorem eq_signatureCoord_of_hasDerivAt {x : ℝ → V} {u u' : ℝ} (huu' : u < u')
    (hx : ContDiffOn ℝ 1 x (Icc u u')) {S : ℝ → (k : ℕ) → (Fin k → ι) → ℝ}
    (h0 : ∀ s ∈ Icc u u', ∀ I, S s 0 I = 1) (hinit : ∀ k I, S u (k + 1) I = 0)
    (hcont : ∀ k I, ContinuousOn (fun s ↦ S s (k + 1) I) (Icc u u'))
    (hode : ∀ k I, ∀ s ∈ Ioo u u', HasDerivAt (fun τ ↦ S τ (k + 1) I)
      (S s k (I ∘ Fin.castSucc) * ⟪b (I (Fin.last k)), deriv x s⟫_ℝ) s)
    (k : ℕ) (I : Fin k → ι) {s : ℝ} (hs : s ∈ Icc u u') : S s k I = signatureCoord b x u s k I := by
  obtain ⟨hx_m, _, hM, hx_b⟩ := ae_meas_bdd_of_contDiffOn huu' hx
  induction k generalizing s with
  | zero => exact h0 s hs I
  | succ k ih =>
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · simp [hinit]
    · let D : ℝ → ℝ := fun τ ↦ S τ (k + 1) I - signatureCoord b x u τ (k + 1) I
      have hDc : ContinuousOn D (Icc u s) := ((hcont k I).sub
        (continuousOn_and_abs_le_signatureCoord b huu'.le hM hx_m hx_b (k + 1) I).1).mono
        (Icc_subset_Icc_right hs.2)
      have hDd : ∀ τ ∈ Ioo u s, HasDerivAt D 0 τ := fun τ hτ ↦ by
        have hτ' : τ ∈ Ioo u u' := ⟨hτ.1, hτ.2.trans_le hs.2⟩
        have h1 := hode k I τ hτ'; rw [ih (I ∘ Fin.castSucc) (Ioo_subset_Icc_self hτ')] at h1
        have hsub := h1.sub (hasDerivAt_signatureCoord_succ b huu' hx k I hτ')
        rwa [sub_self] at hsub
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope D (fun _ ↦ 0) hlt hDc hDd
      exact sub_eq_zero.mp ((sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right
        (sub_ne_zero.mpr hlt.ne'))).trans (by simp [D, hinit]))
end SigCoord

/-! ### 3. Basis-Independent Signature Kernel, Factorial Decay, and Volterra Integral Equation -/

/-- Level-$k$ Hilbert–Schmidt signature kernel $K_k(s, t)$. -/
noncomputable def signatureKernelLevel (x y : ℝ → V) (u v s t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ∫ r in u..s, ∫ w in v..t,
      ⟪deriv x r, deriv y w⟫_ℝ * signatureKernelLevel x y u v r w k
/-- Level-0 signature kernel equals `1`. -/
@[simp] theorem signatureKernelLevel_zero (x y : ℝ → V) (u v s t : ℝ) :
    signatureKernelLevel x y u v s t 0 = 1 := by rfl
/-- Recursive double-integral formula for `signatureKernelLevel` at level `k + 1`. -/
theorem signatureKernelLevel_succ (x y : ℝ → V) (u v s t : ℝ) (k : ℕ) :
    signatureKernelLevel x y u v s t (k + 1) = ∫ r in u..s, ∫ w in v..t,
      ⟪deriv x r, deriv y w⟫_ℝ * signatureKernelLevel x y u v r w k := by rfl
/-- Every positive-level signature kernel vanishes on `s = u`. -/
@[simp] theorem signatureKernelLevel_left_succ (x y : ℝ → V) (u v t : ℝ) (k : ℕ) :
    signatureKernelLevel x y u v u t (k + 1) = 0 := by simp [signatureKernelLevel_succ]
/-- Every positive-level signature kernel vanishes on `t = v`. -/
@[simp] theorem signatureKernelLevel_bottom_succ (x y : ℝ → V) (u v s : ℝ) (k : ℕ) :
    signatureKernelLevel x y u v s v (k + 1) = 0 := by simp [signatureKernelLevel_succ]
/-- Untruncated Hilbert–Schmidt signature kernel $k_{x,y}(s, t) = \sum_{k=0}^{\infty} K_k(s, t)$. -/
noncomputable def signatureKernel (x y : ℝ → V) (u v s t : ℝ) : ℝ :=
  ∑' k : ℕ, signatureKernelLevel x y u v s t k
/-- Definitional unfolding of `signatureKernel`. -/
theorem signatureKernel_def (x y : ℝ → V) (u v s t : ℝ) :
    signatureKernel x y u v s t = ∑' k : ℕ, signatureKernelLevel x y u v s t k := by rfl
/-- Left boundary condition $k_{x,y}(u, t) = 1$. -/
@[simp] theorem signatureKernel_left (x y : ℝ → V) (u v t : ℝ) :
    signatureKernel x y u v u t = 1 := by
  rw [signatureKernel_def, tsum_eq_single 0 (by rintro (_ | _) h <;> simp_all)]; rfl
/-- Bottom boundary condition $k_{x,y}(s, v) = 1$. -/
@[simp] theorem signatureKernel_bottom (x y : ℝ → V) (u v s : ℝ) :
    signatureKernel x y u v s v = 1 := by
  rw [signatureKernel_def, tsum_eq_single 0 (by rintro (_ | _) h <;> simp_all)]; rfl
private lemma continuousOn_doubleIntegral_of_ae_bdd {u u' v v' B : ℝ} (huu' : u ≤ u')
    (hvv' : v ≤ v') (hB : 0 ≤ B) {F : ℝ → ℝ → ℝ}
    (hF_int : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))))
    (hF_bdd : ∀ᵐ p ∂(volume.restrict (Icc u u')).prod (volume.restrict (Icc v v')),
      ‖F p.1 p.2‖ ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ r in u..p.1, ∫ w in v..p.2, F r w) (Icc u u' ×ˢ Icc v v') := by
  have hrect : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₁ ∈ Icc u u' → b₁ ∈ Icc u u' → a₂ ∈ Icc v v' →
      b₂ ∈ Icc v v' → |∫ r in a₁..b₁, ∫ w in a₂..b₂, F r w| ≤ B * |b₂ - a₂| * |b₁ - a₁| :=
    fun ha₁ hb₁ ha₂ hb₂ ↦ by
      rw [← Real.norm_eq_abs]; refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp
        (ae_mono (restrict_uIoc_le ha₁ hb₁) (Measure.ae_ae_of_ae_prod hF_bdd))] with r hr hrm
      exact intervalIntegral.norm_integral_le_of_norm_le_const_ae ((ae_restrict_iff'
        measurableSet_uIoc).mp (ae_mono (restrict_uIoc_le ha₂ hb₂) (hr hrm)))
  let K : ℝ≥0 := ⟨((v' - v) + (u' - u)) * B, by
    have := sub_nonneg.mpr huu'; have := sub_nonneg.mpr hvv'; positivity⟩
  refine (lipschitzOnWith_iff_dist_le_mul (K := K)).mpr (fun p hp q hq ↦ ?_) |>.continuousOn
  have h1 := doubleInt_sub_fst hF_int huu' hq.1 hp.1 hp.2
  have h2 := doubleInt_sub_snd hF_int hvv' (left_mem_Icc.mpr huu') hq.1 hq.2 hp.2
  have hn1 := abs_of_nonneg (sub_nonneg.mpr hp.2.1) ▸ hrect hq.1 hp.1 (left_mem_Icc.mpr hvv') hp.2
  have hn2 := abs_of_nonneg (sub_nonneg.mpr hq.1.1) ▸ hrect (left_mem_Icc.mpr huu') hq.1 hq.2 hp.2
  have hd1 : |p.1 - q.1| ≤ dist p q :=
    Real.dist_eq p.1 q.1 ▸ (le_max_left _ _).trans_eq Prod.dist_eq.symm
  have hd2 : |p.2 - q.2| ≤ dist p q :=
    Real.dist_eq p.2 q.2 ▸ (le_max_right _ _).trans_eq Prod.dist_eq.symm
  have hm1 : B * (p.2 - v) * |p.1 - q.1| ≤ B * (v' - v) * dist p q := by
    have := sub_nonneg.mpr hp.2.1; gcongr; exact hp.2.2
  have hm2 : B * |p.2 - q.2| * (q.1 - u) ≤ B * dist p q * (u' - u) := by
    have := sub_nonneg.mpr hq.1.1; gcongr; exact hq.1.2
  rw [Real.dist_eq, show (∫ r in u..p.1, ∫ w in v..p.2, F r w) -
      (∫ r in u..q.1, ∫ w in v..q.2, F r w) =
      (∫ r in q.1..p.1, ∫ w in v..p.2, F r w) + ∫ r in u..q.1, ∫ w in q.2..p.2, F r w by linarith]
  exact (abs_add_le _ _).trans (by change _ ≤ ((v' - v) + (u' - u)) * B * dist p q; linarith)
private lemma integrable_and_ae_bdd_inner_mul {x y : ℝ → V} {u u' v v' M_x M_y B : ℝ}
    (hMx : 0 ≤ M_x) (hMy : 0 ≤ M_y)
    (hx_m : AEStronglyMeasurable (deriv x) (volume.restrict (Icc u u')))
    (hy_m : AEStronglyMeasurable (deriv y) (volume.restrict (Icc v v')))
    (hx_b : ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv x r‖ ≤ M_x)
    (hy_b : ∀ᵐ w ∂volume.restrict (Icc v v'), ‖deriv y w‖ ≤ M_y)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (Icc u u' ×ˢ Icc v v'))
    (hg_b : ∀ p ∈ Icc u u' ×ˢ Icc v v', |g p| ≤ B) :
    let μ := (volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))
    Integrable (fun p : ℝ × ℝ ↦ ⟪deriv x p.1, deriv y p.2⟫_ℝ * g p) μ ∧
      ∀ᵐ p ∂μ, ‖⟪deriv x p.1, deriv y p.2⟫_ℝ * g p‖ ≤ M_x * M_y * B := by
  let μ := (volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))
  have hmg : AEStronglyMeasurable g μ := by
    rw [show μ = (volume.prod volume).restrict (Icc u u' ×ˢ Icc v v') from
      Measure.prod_restrict _ _]
    exact hg_c.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have hbd : ∀ᵐ p ∂μ, ‖⟪deriv x p.1, deriv y p.2⟫_ℝ * g p‖ ≤ M_x * M_y * B := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx_b,
      Measure.quasiMeasurePreserving_snd.ae hy_b,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p h1 h2 h3 h4
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hMx))
      (hg_b p ⟨h3, h4⟩) (abs_nonneg _) (mul_nonneg hMx hMy)
  exact ⟨Integrable.of_bound ((hx_m.comp_fst.inner hy_m.comp_snd).mul hmg) (M_x * M_y * B) hbd, hbd⟩
section KernelBounds
variable {x y : ℝ → V} {u u' v v' M_x M_y : ℝ}
  (huu' : u ≤ u') (hvv' : v ≤ v') (hMx : 0 ≤ M_x) (hMy : 0 ≤ M_y)
  (hx_meas : AEStronglyMeasurable (deriv x) (volume.restrict (Icc u u')))
  (hy_meas : AEStronglyMeasurable (deriv y) (volume.restrict (Icc v v')))
  (hx_bdd : ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv x r‖ ≤ M_x)
  (hy_bdd : ∀ᵐ w ∂volume.restrict (Icc v v'), ‖deriv y w‖ ≤ M_y)
include huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd
/-- Joint continuity and factorial decay bound for `signatureKernelLevel`. -/
theorem continuousOn_and_abs_le_signatureKernelLevel (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ signatureKernelLevel x y u v p.1 p.2 k) (Icc u u' ×ˢ Icc v v') ∧
      ∀ s ∈ Icc u u', ∀ t ∈ Icc v v',
        |signatureKernelLevel x y u v s t k| ≤
          (M_x * M_y * (s - u) * (t - v)) ^ k / ((k ! : ℝ) ^ 2) := by
  induction k with
  | zero => exact ⟨continuousOn_const, fun _ _ _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨hck, hbk⟩ := ih
    let F : ℝ → ℝ → ℝ := fun r w ↦ ⟪deriv x r, deriv y w⟫_ℝ * signatureKernelLevel x y u v r w k
    obtain ⟨hFi, hFb⟩ := integrable_and_ae_bdd_inner_mul hMx hMy hx_meas hy_meas hx_bdd hy_bdd hck
      fun p hp ↦ (hbk p.1 hp.1 p.2 hp.2).trans (kernelBound_mono hMx hMy hp.1 hp.2 k)
    refine ⟨continuousOn_doubleIntegral_of_ae_bdd huu' hvv' (by
      have := sub_nonneg.mpr huu'; have := sub_nonneg.mpr hvv'; positivity) hFi hFb,
      fun s hs t ht ↦ ?_⟩
    rw [signatureKernelLevel_succ, ← Real.norm_eq_abs]
    let c_t : ℝ := ((M_x * M_y) ^ (k + 1) / ((k ! : ℝ) ^ 2)) * ((t - v) ^ (k + 1) / ((k : ℝ) + 1))
    have hin : ∀ᵐ r ∂volume.restrict (Icc u s), ‖∫ w in v..t, F r w‖ ≤ c_t * (r - u) ^ k := by
      have hsu : volume.restrict (Icc u s) ≤ volume.restrict (Icc u u') :=
        Measure.restrict_mono (Icc_subset_Icc_right hs.2) le_rfl
      have htv : volume.restrict (Icc v t) ≤ volume.restrict (Icc v v') :=
        Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl
      filter_upwards [ae_mono hsu hx_bdd, ae_mono hsu hFi.prod_right_ae,
        ae_restrict_mem measurableSet_Icc] with r hr hFr hrm
      have hlw : ∀ᵐ w ∂volume.restrict (Icc v t),
          ‖F r w‖ ≤ (((M_x * M_y) ^ (k + 1) / ((k ! : ℝ) ^ 2)) * (r - u) ^ k) * (w - v) ^ k := by
        filter_upwards [ae_mono htv hy_bdd, ae_restrict_mem measurableSet_Icc] with w hw hwm
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul hr hw (norm_nonneg _)
          hMx)) (hbk r ⟨hrm.1, hrm.2.trans hs.2⟩ w ⟨hwm.1, hwm.2.trans ht.2⟩) (abs_nonneg _)
          (mul_nonneg hMx hMy)).trans_eq (by rw [mul_pow, mul_pow, mul_pow]; ring)
      exact (norm_int_le_pow_div ht.1 k (intI_of_Icc hFr (left_mem_Icc.mpr hvv') ht) hlw).trans_eq
        (by simp only [c_t]; ring)
    exact (norm_int_le_pow_div hs.1 k (intI_of_Icc (integrableOn_inner_int hFi ht)
      (left_mem_Icc.mpr huu') hs) hin).trans_eq (by
        simp only [c_t, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp)
/-- Factorial decay bound for `signatureKernelLevel`. -/
theorem abs_signatureKernelLevel_le (k : ℕ) {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    |signatureKernelLevel x y u v s t k| ≤ (M_x * M_y * (s - u) * (t - v)) ^ k / ((k ! : ℝ) ^ 2) :=
  (continuousOn_and_abs_le_signatureKernelLevel huu' hvv' hMx hMy hx_meas hy_meas
    hx_bdd hy_bdd k).2 s hs t ht
private lemma abs_kernelLevel_unif (k : ℕ) {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    |signatureKernelLevel x y u v s t k| ≤ (M_x * M_y * (u' - u) * (v' - v)) ^ k / (k ! : ℝ) := by
  have h1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc : 0 ≤ M_x * M_y * (u' - u) * (v' - v) := by
    have := sub_nonneg.mpr huu'; have := sub_nonneg.mpr hvv'; positivity
  exact ((abs_signatureKernelLevel_le huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd k hs ht).trans
    (kernelBound_mono hMx hMy hs ht k)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hc k) (by positivity) (by nlinarith))
/-- Summability of the level series defining `signatureKernel`. -/
theorem summable_signatureKernelLevel {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    Summable (signatureKernelLevel x y u v s t) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (M_x * M_y * (u' - u) * (v' - v)))
    fun k ↦ Real.norm_eq_abs _ ▸ abs_kernelLevel_unif huu' hvv' hMx hMy hx_meas hy_meas
      hx_bdd hy_bdd k hs ht
/-- Joint continuity of `signatureKernel` on `[u, u'] × [v, v']`. -/
theorem continuousOn_signatureKernel :
    ContinuousOn (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2) (Icc u u' ×ˢ Icc v v') :=
  continuousOn_tsum (fun k ↦ (continuousOn_and_abs_le_signatureKernelLevel huu' hvv' hMx hMy
      hx_meas hy_meas hx_bdd hy_bdd k).1)
    (Real.summable_pow_div_factorial (M_x * M_y * (u' - u) * (v' - v)))
    fun k _ hp ↦ Real.norm_eq_abs _ ▸ abs_kernelLevel_unif huu' hvv' hMx hMy hx_meas hy_meas
      hx_bdd hy_bdd k hp.1 hp.2
private lemma integrable_inner_kernel :
    Integrable (fun p : ℝ × ℝ ↦ ⟪deriv x p.1, deriv y p.2⟫_ℝ * signatureKernel x y u v p.1 p.2)
      ((volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))) := by
  have hKc := continuousOn_signatureKernel huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKc
  exact (integrable_and_ae_bdd_inner_mul hMx hMy hx_meas hy_meas hx_bdd hy_bdd hKc
    fun p hp ↦ (hB p hp).trans (le_max_left B 0)).1
private lemma integrable_and_ae_bdd_inner_kernelLevel (k : ℕ) {s t : ℝ}
    (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    let μ := (volume.restrict (Ioc u s)).prod (volume.restrict (Ioc v t))
    Integrable (fun p : ℝ × ℝ ↦ ⟪deriv x p.1, deriv y p.2⟫_ℝ *
      signatureKernelLevel x y u v p.1 p.2 k) μ ∧ ∀ᵐ p ∂μ, ‖⟪deriv x p.1, deriv y p.2⟫_ℝ *
        signatureKernelLevel x y u v p.1 p.2 k‖ ≤
          M_x * M_y * ((M_x * M_y * (u' - u) * (v' - v)) ^ k / (k ! : ℝ)) := by
  obtain ⟨hi, hb⟩ := integrable_and_ae_bdd_inner_mul hMx hMy hx_meas hy_meas hx_bdd hy_bdd
    (continuousOn_and_abs_le_signatureKernelLevel huu' hvv' hMx hMy hx_meas hy_meas hx_bdd
      hy_bdd k).1 fun _ hp ↦ abs_kernelLevel_unif huu' hvv' hMx hMy hx_meas hy_meas hx_bdd
        hy_bdd k hp.1 hp.2
  have hm := Measure.prod_mono (restrict_Ioc_le hs) (restrict_Ioc_le ht)
  exact ⟨hi.mono_measure hm, ae_mono hm hb⟩
/-- Global Volterra integral equation for `signatureKernel` on `[u, u'] × [v, v']`. -/
theorem signatureKernel_integral_eq {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    signatureKernel x y u v s t =
      1 + ∫ r in u..s, ∫ w in v..t, ⟪deriv x r, deriv y w⟫_ℝ * signatureKernel x y u v r w := by
  rw [signatureKernel_def, (summable_signatureKernelLevel huu' hvv' hMx hMy hx_meas hy_meas hx_bdd
    hy_bdd hs ht).tsum_eq_zero_add, signatureKernelLevel_zero]; congr 1
  let μ_s := volume.restrict (Ioc u s); let ν_t := volume.restrict (Ioc v t)
  let F : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    ⟪deriv x p.1, deriv y p.2⟫_ℝ * signatureKernelLevel x y u v p.1 p.2 k
  have hF := fun k ↦ integrable_and_ae_bdd_inner_kernelLevel huu' hvv' hMx hMy hx_meas hy_meas
    hx_bdd hy_bdd k hs ht
  have hsum : Summable (fun k ↦ ∫ p, ‖F k p‖ ∂μ_s.prod ν_t) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      (integral_mono_ae (hF k).1.norm (integrable_const _) (hF k).2).trans_eq (by
        rw [integral_const, smul_eq_mul, measureReal_def, ← univ_prod_univ, Measure.prod_prod,
          ENNReal.toReal_mul]; simp only [Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1),
          ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]; ring))
      ((Real.summable_pow_div_factorial (M_x * M_y * (u' - u) * (v' - v))).mul_left
        ((s - u) * (t - v) * (M_x * M_y)))
  have hlhs : (∑' k, signatureKernelLevel x y u v s t (k + 1)) =
      ∑' k, ∫ p, F k p ∂μ_s.prod ν_t := by
    congr 1; ext k; rw [signatureKernelLevel_succ, MeasureTheory.integral_prod _ (hF k).1]
    simp [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1]
  have hKi := (integrable_inner_kernel huu' hvv' hMx hMy hx_meas hy_meas hx_bdd
    hy_bdd).mono_measure (Measure.prod_mono (restrict_Ioc_le hs) (restrict_Ioc_le ht))
  rw [hlhs, MeasureTheory.integral_tsum_of_summable_integral_norm (fun k ↦ (hF k).1) hsum,
    show (fun p : ℝ × ℝ ↦ ∑' k, F k p) = fun p ↦ ⟪deriv x p.1, deriv y p.2⟫_ℝ *
      signatureKernel x y u v p.1 p.2 by ext p; rw [signatureKernel_def, ← tsum_mul_left],
    MeasureTheory.integral_prod _ hKi]
  simp [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1]
/-- Sub-rectangle Volterra integral equation (Eq. 2.2) for `signatureKernel`. -/
theorem signatureKernel_rect_integral_eq {a s c t : ℝ} (ha : a ∈ Icc u u') (hs : s ∈ Icc u u')
    (hc : c ∈ Icc v v') (ht : t ∈ Icc v v') :
    signatureKernel x y u v s t =
      signatureKernel x y u v s c + signatureKernel x y u v a t - signatureKernel x y u v a c +
        ∫ r in a..s, ∫ w in c..t, ⟪deriv x r, deriv y w⟫_ℝ * signatureKernel x y u v r w := by
  let F : ℝ → ℝ → ℝ := fun r w ↦ ⟪deriv x r, deriv y w⟫_ℝ * signatureKernel x y u v r w
  have hF : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Icc u u')).prod (volume.restrict (Icc v v'))) :=
    integrable_inner_kernel huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd
  have hEq : ∀ {p q}, p ∈ Icc u u' → q ∈ Icc v v' →
      signatureKernel x y u v p q = 1 + ∫ r in u..p, ∫ w in v..q, F r w := fun hp hq ↦
    signatureKernel_integral_eq huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd hp hq
  linarith [hEq hs ht, hEq hs hc, hEq ha ht, hEq ha hc, doubleInt_sub_fst hF huu' ha hs ht,
    doubleInt_sub_fst hF huu' ha hs hc, doubleInt_sub_snd hF hvv' ha hs hc ht]
/-- Symmetry of `signatureKernelLevel` under swapping `(x, u, s)` and `(y, v, t)`. -/
theorem signatureKernelLevel_symm (k : ℕ) {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    signatureKernelLevel x y u v s t k = signatureKernelLevel y x v u t s k := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    rw [signatureKernelLevel_succ, signatureKernelLevel_succ]
    simp_rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1]
    rw [MeasureTheory.integral_integral_swap
      (integrable_and_ae_bdd_inner_kernelLevel huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd k
        hs ht).1]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [real_inner_comm, ih ⟨hr.1.le, hr.2.trans hs.2⟩ ⟨hw.1.le, hw.2.trans ht.2⟩]
/-- Symmetry of `signatureKernel` under swapping `(x, u, s)` and `(y, v, t)`. -/
theorem signatureKernel_symm {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    signatureKernel x y u v s t = signatureKernel y x v u t s := by
  rw [signatureKernel_def, signatureKernel_def]
  congr 1; ext k
  exact signatureKernelLevel_symm huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd k hs ht

/-! ### 4. Hilbert–Schmidt Tensor Inner-Product Identity -/

/-- Hilbert–Schmidt inner-product identity for any finite `OrthonormalBasis` (via Parseval's
identity `HilbertBasis.hasSum_inner_mul_inner` and Fubini's theorem). -/
theorem signatureKernelLevel_eq_sum_orthonormalBasis [CompleteSpace V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (k : ℕ) {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    signatureKernelLevel x y u v s t k =
      ∑ I : Fin k → ι, signatureCoord b.toHilbertBasis x u s k I *
        signatureCoord b.toHilbertBasis y v t k I := by
  let b' := b.toHilbertBasis
  induction k generalizing s t with
  | zero => rw [Fintype.sum_unique]; simp
  | succ k ih =>
    let μ_s := volume.restrict (Ioc u s); let ν_t := volume.restrict (Ioc v t)
    let Φ : ι × (Fin k → ι) → ℝ × ℝ → ℝ := fun p q ↦
      (signatureCoord b' x u q.1 k p.2 * ⟪b' p.1, deriv x q.1⟫_ℝ) *
      (signatureCoord b' y v q.2 k p.2 * ⟪b' p.1, deriv y q.2⟫_ℝ)
    have hΦi : ∀ p, Integrable (Φ p) (μ_s.prod ν_t) := fun p ↦
      (Integrable.mono_measure (integrableOn_sigCoord_inner b' huu' hMx hx_meas hx_bdd k p.2 p.1)
        (restrict_Ioc_le hs)).mul_prod (Integrable.mono_measure
        (integrableOn_sigCoord_inner b' hvv' hMy hy_meas hy_bdd k p.2 p.1) (restrict_Ioc_le ht))
    have hsum : ∑ I : Fin (k + 1) → ι, signatureCoord b' x u s (k + 1) I *
        signatureCoord b' y v t (k + 1) I = ∫ q, ∑ p, Φ p q ∂μ_s.prod ν_t := by
      rw [← (Fin.snocEquiv (fun _ ↦ ι)).sum_comp,
        MeasureTheory.integral_finsetSum _ fun p _ ↦ hΦi p]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 : (Fin.snocEquiv (fun _ ↦ ι) p) ∘ Fin.castSucc = p.2 := by
        ext j; simp [Fin.snocEquiv_apply, Fin.snoc_castSucc]
      rw [signatureCoord_succ, signatureCoord_succ, h1,
        show (Fin.snocEquiv (fun _ ↦ ι) p) (Fin.last k) = p.1 by simp]
      simpa [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1, Φ, μ_s,
        ν_t] using (MeasureTheory.integral_prod_mul (μ := μ_s) (ν := ν_t)
          (fun r ↦ signatureCoord b' x u r k p.2 * ⟪b' p.1, deriv x r⟫_ℝ)
          (fun w ↦ signatureCoord b' y v w k p.2 * ⟪b' p.1, deriv y w⟫_ℝ)).symm
    have hpt : ∀ᵐ q ∂μ_s.prod ν_t, (∑ p : ι × (Fin k → ι), Φ p q) =
        ⟪deriv x q.1, deriv y q.2⟫_ℝ * signatureKernelLevel x y u v q.1 q.2 k := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_mono (restrict_Ioc_le hs) (ae_restrict_mem measurableSet_Icc)),
        Measure.quasiMeasurePreserving_snd.ae
          (ae_mono (restrict_Ioc_le ht) (ae_restrict_mem measurableSet_Icc))] with q hq1 hq2
      have hin : ∑ i : ι, ⟪b' i, deriv x q.1⟫_ℝ * ⟪b' i, deriv y q.2⟫_ℝ =
          ⟪deriv x q.1, deriv y q.2⟫_ℝ := by
        simpa [tsum_fintype, real_inner_comm] using
          (b'.hasSum_inner_mul_inner (deriv x q.1) (deriv y q.2)).tsum_eq
      rw [ih hq1 hq2, ← hin, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_; simp only [Φ]; ring
    rw [hsum, integral_congr_ae hpt, MeasureTheory.integral_prod _
      (integrable_and_ae_bdd_inner_kernelLevel huu' hvv' hMx hMy hx_meas hy_meas hx_bdd hy_bdd k
        hs ht).1, signatureKernelLevel_succ]
    simp [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le ht.1]
end KernelBounds

/-! ### 5. Piecewise-Linear Paths and Constant-Coefficient Integral PDE (Eq. 2.2) -/

/-- Constant velocity slope of `P.piecewiseLinear γ` on cell `i`. -/
noncomputable def piecewiseLinearSlope {u u' : ℝ} (P : IntervalSubdivision u u')
    (γ : ℝ → V) (i : Fin P.n) : V :=
  (P.pts i.succ - P.pts i.castSucc)⁻¹ • (γ (P.pts i.succ) - γ (P.pts i.castSucc))
/-- Definitional unfolding of `piecewiseLinearSlope`. -/
theorem piecewiseLinearSlope_def {u u' : ℝ} (P : IntervalSubdivision u u')
    (γ : ℝ → V) (i : Fin P.n) : piecewiseLinearSlope P γ i =
      (P.pts i.succ - P.pts i.castSucc)⁻¹ • (γ (P.pts i.succ) - γ (P.pts i.castSucc)) := by rfl
/-- `P.piecewiseLinear γ` has constant derivative `piecewiseLinearSlope P γ i` on
`(P.pts i.castSucc, P.pts i.succ)`. -/
theorem hasDerivAt_piecewiseLinear_of_mem_Ioo {u u' : ℝ} (P : IntervalSubdivision u u')
    (γ : ℝ → V) (i : Fin P.n) {r : ℝ} (hr : r ∈ Ioo (P.pts i.castSucc) (P.pts i.succ)) :
    HasDerivAt (P.piecewiseLinear γ) (piecewiseLinearSlope P γ i) r := by
  let a := P.pts i.castSucc; let b := P.pts i.succ
  have hL : HasDerivAt (fun t : ℝ ↦ ((t - a) / (b - a)) • (γ b - γ a) + γ a)
      (piecewiseLinearSlope P γ i) r := by
    simpa [piecewiseLinearSlope_def, div_eq_mul_inv] using
      ((((hasDerivAt_id r).sub_const a).div_const (b - a)).smul_const (γ b - γ a)).add_const (γ a)
  refine hL.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun t ht ↦ ?_)
  rw [P.piecewiseLinear_eq_lineMap γ i (Ioo_subset_Icc_self ht), AffineMap.lineMap_apply]
  simp [a, b, vsub_eq_sub, vadd_eq_add]
/-- On `(P.pts i.castSucc, P.pts i.succ)`, the derivative of `P.piecewiseLinear γ` equals
`piecewiseLinearSlope P γ i`. -/
theorem deriv_piecewiseLinear_of_mem_Ioo {u u' : ℝ} (P : IntervalSubdivision u u')
    (γ : ℝ → V) (i : Fin P.n) {r : ℝ} (hr : r ∈ Ioo (P.pts i.castSucc) (P.pts i.succ)) :
    deriv (P.piecewiseLinear γ) r = piecewiseLinearSlope P γ i :=
  (hasDerivAt_piecewiseLinear_of_mem_Ioo P γ i hr).deriv
/-- Derivative of `P.piecewiseLinear γ` is a.e. strongly measurable and a.e. bounded on
`[u, u']`. -/
theorem aestronglyMeasurable_and_ae_bdd_deriv_piecewiseLinear {u u' : ℝ}
    (P : IntervalSubdivision u u') (hstrict : StrictMono P.pts) (γ : ℝ → V) :
    AEStronglyMeasurable (deriv (P.piecewiseLinear γ)) (volume.restrict (Icc u u')) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv (P.piecewiseLinear γ) r‖ ≤ M := by
  let g : ℝ → V := fun r ↦ ∑ i : Fin P.n,
    (Ioo (P.pts i.castSucc) (P.pts i.succ)).indicator (fun _ ↦ piecewiseLinearSlope P γ i) r
  have hg : StronglyMeasurable g := Finset.stronglyMeasurable_fun_sum Finset.univ fun _ _ ↦
    stronglyMeasurable_const.indicator measurableSet_Ioo
  have hae : deriv (P.piecewiseLinear γ) =ᵐ[volume.restrict (Icc u u')] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range P.pts).measure_zero volume)] with
      r hr hm
    obtain ⟨i, hi⟩ := P.exists_mem_Icc hm
    have hioo : r ∈ Ioo (P.pts i.castSucc) (P.pts i.succ) :=
      ⟨lt_of_le_of_ne hi.1 fun h ↦ hr ⟨i.castSucc, h⟩,
        lt_of_le_of_ne hi.2 fun h ↦ hr ⟨i.succ, h.symm⟩⟩
    rw [deriv_piecewiseLinear_of_mem_Ioo P γ i hioo]; symm; simp only [g]
    rw [Finset.sum_eq_single i]; · simp [hioo]
    · intro j _ hji; refine Set.indicator_of_notMem (fun hj ↦ ?_) _
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · linarith [hstrict.monotone (show j.succ ≤ i.castSucc from hlt), hioo.1, hj.2]
      · linarith [hstrict.monotone (show i.succ ≤ j.castSucc from hgt), hioo.2, hj.1]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  refine ⟨hg.aestronglyMeasurable.congr hae.symm, ∑ i : Fin P.n, ‖piecewiseLinearSlope P γ i‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  filter_upwards [hae] with r hr; rw [hr]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    by_cases h : r ∈ Ioo (P.pts i.castSucc) (P.pts i.succ) <;> simp [h])
/-- Constant-coefficient cellwise integral PDE (Eq. 2.2) for piecewise-linear paths. -/
theorem signatureKernel_rect_integral_eq_piecewiseLinear {u u' v v' : ℝ}
    (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (hI : StrictMono P_I.pts) (hJ : StrictMono P_J.pts) (x y : ℝ → V)
    (i : Fin P_I.n) (j : Fin P_J.n) {a s c t : ℝ}
    (ha : a ∈ Icc (P_I.pts i.castSucc) (P_I.pts i.succ))
    (hs : s ∈ Icc (P_I.pts i.castSucc) (P_I.pts i.succ))
    (hc : c ∈ Icc (P_J.pts j.castSucc) (P_J.pts j.succ))
    (ht : t ∈ Icc (P_J.pts j.castSucc) (P_J.pts j.succ)) :
    let k := signatureKernel (P_I.piecewiseLinear x) (P_J.piecewiseLinear y) u v
    let C := ⟪piecewiseLinearSlope P_I x i, piecewiseLinearSlope P_J y j⟫_ℝ
    k s t = k s c + k a t - k a c + C * ∫ r in a..s, ∫ w in c..t, k r w := by
  obtain ⟨hx_m, _, hMx, hx_b⟩ := aestronglyMeasurable_and_ae_bdd_deriv_piecewiseLinear P_I hI x
  obtain ⟨hy_m, _, hMy, hy_b⟩ := aestronglyMeasurable_and_ae_bdd_deriv_piecewiseLinear P_J hJ y
  have hI' := Icc_subset_Icc (P_I.pts_mem_Icc i.castSucc).1 (P_I.pts_mem_Icc i.succ).2
  have hJ' := Icc_subset_Icc (P_J.pts_mem_Icc j.castSucc).1 (P_J.pts_mem_Icc j.succ).2
  have hioo : ∀ {p q α β : ℝ}, α ∈ Icc p q → β ∈ Icc p q →
      ∀ᵐ z ∂volume, z ∈ uIoc α β → z ∈ Ioo p q := fun {p q _ _} hα hβ ↦ by
    filter_upwards [compl_mem_ae_iff.mpr (Set.Finite.measure_zero (s := {p, q}) (by simp) volume)]
      with z hz hzm
    have h := uIcc_subset_Icc hα hβ (uIoc_subset_uIcc hzm)
    exact ⟨lt_of_le_of_ne h.1 fun e ↦ hz (Or.inl e.symm), lt_of_le_of_ne h.2 fun e ↦ hz (Or.inr e)⟩
  dsimp only; rw [signatureKernel_rect_integral_eq P_I.hab P_J.hab hMx hMy hx_m hy_m hx_b hy_b
    (hI' ha) (hI' hs) (hJ' hc) (hJ' ht), ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hioo ha hs] with r hr hrm
  rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hioo hc ht] with w hw hwm
  rw [deriv_piecewiseLinear_of_mem_Ioo P_I x i (hr hrm),
    deriv_piecewiseLinear_of_mem_Ioo P_J y j (hw hwm)]

/-! ### 6. Theorem 1.1: The Signature Kernel Goursat PDE -/

private lemma integral_inner_deriv_eq_derivWithin {x y : ℝ → V} {u v v' : ℝ}
    (hvv' : v ≤ v') {s t : ℝ} (ht : t ∈ Icc v v') :
    ∫ w in v..t, ⟪deriv x s, deriv y w⟫_ℝ * signatureKernel x y u v s w =
      ∫ w in v..t, ⟪deriv x s, derivWithin y (Icc v v') w⟫_ℝ * signatureKernel x y u v s w := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp (ae_mono
    (restrict_uIoc_le (left_mem_Icc.mpr hvv') ht) (ae_eq_deriv_derivWithin_Icc (x := y)))] with
    w hw hwm; rw [hw hwm]
section SigPDE
variable {x y : ℝ → V} {u u' v v' : ℝ} (huu' : u < u') (hvv' : v < v')
  (hx : ContDiffOn ℝ 1 x (Icc u u')) (hy : ContDiffOn ℝ 1 y (Icc v v'))
include huu' hvv' hx hy
private lemma contOn_kernel_c1 :
    ContinuousOn (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2) (Icc u u' ×ˢ Icc v v') := by
  obtain ⟨hx_m, _, hMx, hx_b⟩ := ae_meas_bdd_of_contDiffOn huu' hx
  obtain ⟨hy_m, _, hMy, hy_b⟩ := ae_meas_bdd_of_contDiffOn hvv' hy
  exact continuousOn_signatureKernel huu'.le hvv'.le hMx hMy hx_m hy_m hx_b hy_b
private lemma continuousOn_inner_kernel_snd_integral :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ w in v..p.2,
      ⟪derivWithin x (Icc u u') p.1, derivWithin y (Icc v v') w⟫_ℝ *
        signatureKernel x y u v p.1 w) (Icc u u' ×ˢ Icc v v') := by
  let π₁ : ℝ → ℝ := fun r ↦ (Set.projIcc u u' huu'.le r : ℝ)
  let π₂ : ℝ → ℝ := fun w ↦ (Set.projIcc v v' hvv'.le w : ℝ)
  let H : ℝ × ℝ → ℝ := fun q ↦
    ⟪derivWithin x (Icc u u') q.1, derivWithin y (Icc v v') q.2⟫_ℝ * signatureKernel x y u v q.1 q.2
  have hH : ContinuousOn H (Icc u u' ×ˢ Icc v v') :=
    (((hx.continuousOn_derivWithin (uniqueDiffOn_Icc huu') le_rfl).comp continuousOn_fst
      mapsTo_fst_prod).inner ((hy.continuousOn_derivWithin (uniqueDiffOn_Icc hvv') le_rfl).comp
      continuousOn_snd mapsTo_snd_prod)).mul (contOn_kernel_c1 huu' hvv' hx hy)
  have hF : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ H (π₁ q.1.1, π₂ q.2)) :=
    hH.comp_continuous (((continuous_subtype_val.comp continuous_projIcc).comp
      (continuous_fst.comp continuous_fst)).prodMk ((continuous_subtype_val.comp
      continuous_projIcc).comp continuous_snd))
      fun q ↦ ⟨(Set.projIcc u u' huu'.le q.1.1).2, (Set.projIcc v v' hvv'.le q.2).2⟩
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ∫ w in v..p.2, H (π₁ p.1, π₂ w)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_snd
  refine hcont.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun w hw ↦ by
    simp [H, π₁, π₂, Set.projIcc_of_mem huu'.le hp.1,
      Set.projIcc_of_mem hvv'.le (uIcc_subset_Icc (left_mem_Icc.mpr hvv'.le) hp.2 hw)]
/-- First partial derivative of `signatureKernel` with respect to `s` on `Ioo u u' × Icc v v'`. -/
theorem hasDerivAt_signatureKernel_fst {s t : ℝ} (hs : s ∈ Ioo u u') (ht : t ∈ Icc v v') :
    HasDerivAt (fun τ ↦ signatureKernel x y u v τ t)
      (∫ w in v..t, ⟪deriv x s, deriv y w⟫_ℝ * signatureKernel x y u v s w) s := by
  obtain ⟨hx_m, _, hMx, hx_b⟩ := ae_meas_bdd_of_contDiffOn huu' hx
  obtain ⟨hy_m, _, hMy, hy_b⟩ := ae_meas_bdd_of_contDiffOn hvv' hy
  let G : ℝ → ℝ := fun r ↦ ∫ w in v..t,
    ⟪derivWithin x (Icc u u') r, derivWithin y (Icc v v') w⟫_ℝ * signatureKernel x y u v r w
  have hG : ContinuousOn G (Icc u u') := (continuousOn_inner_kernel_snd_integral huu' hvv' hx
    hy).comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr, ht⟩
  have hderiv : HasDerivAt (fun τ ↦ 1 + ∫ r in u..τ, G r) (G s) s := by
    simpa using (hasDerivAt_int_of_contOn hG hs).const_add 1
  have hcongr : (fun τ ↦ signatureKernel x y u v τ t) =ᶠ[𝓝 s] fun τ ↦ 1 + ∫ r in u..τ, G r := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with τ hτ
    rw [signatureKernel_integral_eq huu'.le hvv'.le hMx hMy hx_m hy_m hx_b hy_b hτ ht]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp (ae_mono
      (restrict_uIoc_le (left_mem_Icc.mpr huu'.le) hτ) (ae_eq_deriv_derivWithin_Icc (x := x)))] with
      r hr hrm; rw [integral_inner_deriv_eq_derivWithin hvv'.le ht, hr hrm]
  have hGs : G s = ∫ w in v..t, ⟪deriv x s, deriv y w⟫_ℝ * signatureKernel x y u v s w := by
    rw [integral_inner_deriv_eq_derivWithin hvv'.le ht, eqOn_deriv_derivWithin_Icc hs]
  rw [← hGs]; exact hderiv.congr_of_eventuallyEq hcongr
/-- Explicit integral formula for `partialFst` of `signatureKernel` on `Ioo u u' × Icc v v'`. -/
theorem partialFst_signatureKernel {s t : ℝ} (hs : s ∈ Ioo u u') (ht : t ∈ Icc v v') :
    partialFst (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2) (s, t) =
      ∫ w in v..t, ⟪deriv x s, deriv y w⟫_ℝ * signatureKernel x y u v s w :=
  (hasDerivAt_signatureKernel_fst huu' hvv' hx hy hs ht).deriv
/-- Continuity of `partialFst` of `signatureKernel` on `Ioo u u' × Icc v v'`. -/
theorem continuousOn_partialFst_signatureKernel :
    ContinuousOn (partialFst (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2))
      (Ioo u u' ×ˢ Icc v v') :=
  ((continuousOn_inner_kernel_snd_integral huu' hvv' hx hy).mono
    (prod_mono Ioo_subset_Icc_self Subset.rfl)).congr fun _ hp ↦ by
      rw [partialFst_signatureKernel huu' hvv' hx hy hp.1 hp.2,
        integral_inner_deriv_eq_derivWithin hvv'.le hp.2, eqOn_deriv_derivWithin_Icc hp.1]
/-- Mixed partial derivative $\partial_t (\partial_s k_{x,y})(s, t) = \langle \dot{x}_s, \dot{y}_t
\rangle_V k_{x,y}(s, t)$ on `Ioo u u' × Ioo v v'`. -/
theorem hasDerivAt_partialFst_signatureKernel_snd {s t : ℝ} (hs : s ∈ Ioo u u')
    (ht : t ∈ Ioo v v') :
    HasDerivAt (fun t' ↦ partialFst (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2) (s, t'))
      (⟪deriv x s, deriv y t⟫_ℝ * signatureKernel x y u v s t) t := by
  let g : ℝ → ℝ := fun w ↦
    ⟪deriv x s, derivWithin y (Icc v v') w⟫_ℝ * signatureKernel x y u v s w
  have hg : ContinuousOn g (Icc v v') :=
    (continuousOn_const.inner (hy.continuousOn_derivWithin (uniqueDiffOn_Icc hvv') le_rfl)).mul
      ((contOn_kernel_c1 huu' hvv' hx hy).comp (continuousOn_const.prodMk continuousOn_id)
        fun w hw ↦ ⟨Ioo_subset_Icc_self hs, hw⟩)
  have hcongr : (fun t' ↦ partialFst (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2) (s, t'))
      =ᶠ[𝓝 t] fun t' ↦ ∫ w in v..t', g w := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with t' ht'
    rw [partialFst_signatureKernel huu' hvv' hx hy hs ht',
      integral_inner_deriv_eq_derivWithin hvv'.le ht']
  simpa [g, eqOn_deriv_derivWithin_Icc ht] using
    (hasDerivAt_int_of_contOn hg ht).congr_of_eventuallyEq hcongr
/-- Explicit mixed partial PDE identity
`partialSnd (partialFst k) (s, t) = ⟪deriv x s, deriv y t⟫_ℝ * k(s, t)`. -/
theorem partialSnd_partialFst_signatureKernel {s t : ℝ} (hs : s ∈ Ioo u u') (ht : t ∈ Ioo v v') :
    partialSnd (partialFst (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2)) (s, t) =
      ⟪deriv x s, deriv y t⟫_ℝ * signatureKernel x y u v s t :=
  (hasDerivAt_partialFst_signatureKernel_snd huu' hvv' hx hy hs ht).deriv
/-- **Theorem 1.1 (The signature kernel PDE).** For $C^1$ paths $x : [u, u'] \to V$ and
$y : [v, v'] \to V$ in an arbitrary real inner product / Hilbert space $V$, $k_{x,y}$ satisfies
$k_{x,y}(u, \cdot) = k_{x,y}(\cdot, v) = 1$, is continuous on $[u, u'] \times [v, v']$ with
continuous $\partial_s k_{x,y}$ on $(u, u') \times [v, v']$, and solves
$\partial_t \partial_s k_{x,y} = \langle \dot{x}_s, \dot{y}_t \rangle_V k_{x,y}$ on
$(u, u') \times (v, v')$. -/
theorem signatureKernel_pde :
    let k : ℝ × ℝ → ℝ := fun p ↦ signatureKernel x y u v p.1 p.2
    (∀ t ∈ Icc v v', k (u, t) = 1) ∧ (∀ s ∈ Icc u u', k (s, v) = 1) ∧
    ContinuousOn k (Icc u u' ×ˢ Icc v v') ∧ ContinuousOn (partialFst k) (Ioo u u' ×ˢ Icc v v') ∧
    ∀ s ∈ Ioo u u', ∀ t ∈ Ioo v v',
      HasDerivAt (fun t' ↦ partialFst k (s, t')) (⟪deriv x s, deriv y t⟫_ℝ * k (s, t)) t ∧
        partialSnd (partialFst k) (s, t) = ⟪deriv x s, deriv y t⟫_ℝ * k (s, t) :=
  ⟨fun t _ ↦ signatureKernel_left x y u v t, fun s _ ↦ signatureKernel_bottom x y u v s,
    contOn_kernel_c1 huu' hvv' hx hy, continuousOn_partialFst_signatureKernel huu' hvv' hx hy,
    fun _ hs _ ht ↦ ⟨hasDerivAt_partialFst_signatureKernel_snd huu' hvv' hx hy hs ht,
      partialSnd_partialFst_signatureKernel huu' hvv' hx hy hs ht⟩⟩
/-- Explicit mixed partial PDE identity in the reverse differentiation order
`partialFst (partialSnd k) (s, t) = ⟪deriv x s, deriv y t⟫_ℝ * k(s, t)`. -/
theorem partialFst_partialSnd_signatureKernel {s t : ℝ} (hs : s ∈ Ioo u u') (ht : t ∈ Ioo v v') :
    partialFst (partialSnd (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2)) (s, t) =
      ⟪deriv x s, deriv y t⟫_ℝ * signatureKernel x y u v s t := by
  obtain ⟨hx_m, _, hMx, hx_b⟩ := ae_meas_bdd_of_contDiffOn huu' hx
  obtain ⟨hy_m, _, hMy, hy_b⟩ := ae_meas_bdd_of_contDiffOn hvv' hy
  have hsymm : ∀ {s' t' : ℝ}, s' ∈ Icc u u' → t' ∈ Icc v v' →
      signatureKernel x y u v s' t' = signatureKernel y x v u t' s' := fun hs' ht' ↦
    signatureKernel_symm huu'.le hvv'.le hMx hMy hx_m hy_m hx_b hy_b hs' ht'
  have hsnd : ∀ {s' : ℝ}, s' ∈ Icc u u' →
      partialSnd (fun p : ℝ × ℝ ↦ signatureKernel x y u v p.1 p.2) (s', t) =
        partialFst (fun p : ℝ × ℝ ↦ signatureKernel y x v u p.1 p.2) (t, s') := fun hs' ↦ by
    rw [partialSnd_def, partialFst_def]
    exact Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun t' ht' ↦ hsymm hs' ht'
  rw [partialFst_def, Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun _ hs' ↦ hsnd hs'),
    ← partialSnd_def (partialFst (fun p : ℝ × ℝ ↦ signatureKernel y x v u p.1 p.2)) (t, s),
    partialSnd_partialFst_signatureKernel hvv' huu' hy hx ht hs, real_inner_comm,
    hsymm (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)]
end SigPDE
end InnerProduct

/-- Level-$k$ signature tensor $S^k(x)_{[u, s]} \in (\mathbb{R}^d)^{\otimes k}$. -/
noncomputable def signatureLevelEuclid {d : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin d))
    (u s : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin k → Fin d) :=
  WithLp.toLp 2 (signatureCoord (EuclideanSpace.basisFun (Fin d) ℝ).toHilbertBasis x u s k)
/-- Definitional unfolding of `signatureLevelEuclid`. -/
theorem signatureLevelEuclid_def {d : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin d)) (u s : ℝ) (k : ℕ) :
    signatureLevelEuclid x u s k = WithLp.toLp 2
      (signatureCoord (EuclideanSpace.basisFun (Fin d) ℝ).toHilbertBasis x u s k) := by rfl
/-- Evaluation of `signatureLevelEuclid` at a multi-index `I : Fin k → Fin d`. -/
@[simp] theorem signatureLevelEuclid_apply {d : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin d))
    (u s : ℝ) (k : ℕ) (I : Fin k → Fin d) :
    signatureLevelEuclid x u s k I =
      signatureCoord (EuclideanSpace.basisFun (Fin d) ℝ).toHilbertBasis x u s k I := by rfl
/-- Exact Hilbert–Schmidt tensor inner-product identity on `EuclideanSpace ℝ (Fin d)`. -/
theorem signatureKernel_eq_tsum_inner_euclid {d : ℕ}
    {x y : ℝ → EuclideanSpace ℝ (Fin d)} {u u' v v' M_x M_y : ℝ}
    (huu' : u ≤ u') (hvv' : v ≤ v') (hMx : 0 ≤ M_x) (hMy : 0 ≤ M_y)
    (hx_meas : AEStronglyMeasurable (deriv x) (volume.restrict (Icc u u')))
    (hy_meas : AEStronglyMeasurable (deriv y) (volume.restrict (Icc v v')))
    (hx_bdd : ∀ᵐ r ∂volume.restrict (Icc u u'), ‖deriv x r‖ ≤ M_x)
    (hy_bdd : ∀ᵐ w ∂volume.restrict (Icc v v'), ‖deriv y w‖ ≤ M_y)
    {s t : ℝ} (hs : s ∈ Icc u u') (ht : t ∈ Icc v v') :
    signatureKernel x y u v s t =
      ∑' k : ℕ, ⟪signatureLevelEuclid x u s k, signatureLevelEuclid y v t k⟫_ℝ := by
  rw [signatureKernel_def]; congr 1; ext k
  rw [PiLp.inner_apply, signatureKernelLevel_eq_sum_orthonormalBasis huu' hvv' hMx hMy hx_meas
    hy_meas hx_bdd hy_bdd (EuclideanSpace.basisFun (Fin d) ℝ) k hs ht]
  congr 1; ext I; simp [signatureLevelEuclid_apply, RCLike.inner_apply, mul_comm]

/-! ### 7. Section 2: Finite-Difference Steps (Remark 2.1) and Dyadic Scheme (Definition 2.1) -/

/-- First-order explicit finite-difference step on a cell of widths `du`, `dv`. -/
noncomputable def fdExplicitStep (C du dv k_sv k_ut k_uv : ℝ) : ℝ :=
  k_sv + k_ut - k_uv + (1 / 2 : ℝ) * C * (k_sv + k_ut) * du * dv
/-- Definitional unfolding of `fdExplicitStep`. -/
theorem fdExplicitStep_def (C du dv k_sv k_ut k_uv : ℝ) : fdExplicitStep C du dv k_sv k_ut k_uv =
    k_sv + k_ut - k_uv + (1 / 2 : ℝ) * C * (k_sv + k_ut) * du * dv := by rfl
/-- Second-order explicit finite-difference step (Remark 2.1). -/
noncomputable def fdSecondOrderStep (C du dv k_sv k_ut k_uv : ℝ) : ℝ :=
  k_sv + k_ut - k_uv + (1 / 2 : ℝ) * C * (k_sv + k_ut) * du * dv +
    (1 / 12 : ℝ) * C ^ 2 * (k_sv + k_ut + k_uv) * du ^ 2 * dv ^ 2
/-- Definitional unfolding of `fdSecondOrderStep`. -/
theorem fdSecondOrderStep_def (C du dv k_sv k_ut k_uv : ℝ) :
    fdSecondOrderStep C du dv k_sv k_ut k_uv =
      k_sv + k_ut - k_uv + (1 / 2 : ℝ) * C * (k_sv + k_ut) * du * dv +
        (1 / 12 : ℝ) * C ^ 2 * (k_sv + k_ut + k_uv) * du ^ 2 * dv ^ 2 := by rfl
/-- Implicit finite-difference relation as displayed in Remark 2.1 (carrying factor `1 / 2` in
front of the four-corner sum, vs `1 / 4` in standard bivariate trapezoidal quadrature). -/
def fdImplicitRelation (C du dv k_st k_sv k_ut k_uv : ℝ) : Prop :=
  k_st = k_sv + k_ut - k_uv + (1 / 2 : ℝ) * C * (k_uv + k_sv + k_ut + k_st) * du * dv
/-- Definitional unfolding of `fdImplicitRelation`. -/
theorem fdImplicitRelation_def (C du dv k_st k_sv k_ut k_uv : ℝ) :
    fdImplicitRelation C du dv k_st k_sv k_ut k_uv ↔
      k_st = k_sv + k_ut - k_uv + (1 / 2 : ℝ) * C * (k_uv + k_sv + k_ut + k_st) * du * dv := by rfl
/-- Closed-form step formula solving `fdImplicitRelation` when `1 - (1 / 2) * C * du * dv ≠ 0`. -/
theorem fdImplicitRelation_iff {C du dv k_st k_sv k_ut k_uv : ℝ}
    (hden : 1 - (1 / 2 : ℝ) * C * du * dv ≠ 0) :
    fdImplicitRelation C du dv k_st k_sv k_ut k_uv ↔
      k_st = (k_sv + k_ut - k_uv + (1 / 2 : ℝ) * C * (k_uv + k_sv + k_ut) * du * dv) /
        (1 - (1 / 2 : ℝ) * C * du * dv) := by
  rw [fdImplicitRelation_def, eq_div_iff hden]
  constructor <;> intro h <;> linarith
private def dyadicCell {n : ℕ} (lam : ℕ) (j : Fin (2 ^ lam * n)) : Fin n :=
  ⟨j.1 / 2 ^ lam, Nat.div_lt_of_lt_mul (by simpa only [mul_comm] using j.2)⟩
/-- Grid nodes of the $\lambda$-order dyadic refinement of `P` (Definition 2.1). -/
noncomputable def dyadicRefinementPts {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ)
    (idx : Fin (2 ^ lam * P.n + 1)) : ℝ :=
  if h : idx.1 < 2 ^ lam * P.n then
    let i : Fin P.n := dyadicCell lam ⟨idx.1, h⟩
    P.pts i.castSucc + ((idx.1 % 2 ^ lam : ℕ) : ℝ) / ((2 : ℝ) ^ lam) *
      (P.pts i.succ - P.pts i.castSucc)
  else b
/-- Definitional unfolding of `dyadicRefinementPts`. -/
theorem dyadicRefinementPts_def {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ)
    (idx : Fin (2 ^ lam * P.n + 1)) :
    dyadicRefinementPts P lam idx =
      if h : idx.1 < 2 ^ lam * P.n then
        let i : Fin P.n :=
          ⟨idx.1 / 2 ^ lam, Nat.div_lt_of_lt_mul (by simpa only [mul_comm] using h)⟩
        P.pts i.castSucc + ((idx.1 % 2 ^ lam : ℕ) : ℝ) / ((2 : ℝ) ^ lam) *
          (P.pts i.succ - P.pts i.castSucc)
      else b := by rfl
/-- Cell-coordinate evaluation of `dyadicRefinementPts` matching Definition 2.1. -/
theorem dyadicRefinementPts_cell {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ)
    (i : Fin P.n) (k : ℕ) (hk : k ≤ 2 ^ lam) :
    dyadicRefinementPts P lam ⟨i.1 * 2 ^ lam + k, Nat.lt_succ_of_le (by
        have := Nat.mul_le_mul_right (2 ^ lam) i.2; nlinarith [mul_comm (2 ^ lam) P.n])⟩ =
      P.pts i.castSucc + (k : ℝ) / ((2 : ℝ) ^ lam) * (P.pts i.succ - P.pts i.castSucc) := by
  have hpow : 0 < 2 ^ lam := pow_pos (by norm_num) lam
  have hne : ((2 : ℝ) ^ lam) ≠ 0 := by positivity
  rw [dyadicRefinementPts_def]; split_ifs with hlt
  · rcases eq_or_lt_of_le hk with rfl | hk'
    · have hst : i.1 * 2 ^ lam + 2 ^ lam = (i.1 + 1) * 2 ^ lam := by ring
      simp only [hst, Nat.mul_mod_left, Nat.cast_zero, zero_div, zero_mul, add_zero,
        Nat.cast_pow, Nat.cast_ofNat, div_self hne, one_mul, add_sub_cancel]
      exact congrArg P.pts (by ext; exact Nat.mul_div_cancel _ hpow)
    · have hdiv : (i.1 * 2 ^ lam + k) / 2 ^ lam = i.1 := by
        rw [mul_comm i.1 (2 ^ lam), Nat.mul_add_div hpow, Nat.div_eq_of_lt hk', add_zero]
      have hmod : (i.1 * 2 ^ lam + k) % 2 ^ lam = k := by
        rw [mul_comm i.1 (2 ^ lam), Nat.mul_add_mod, Nat.mod_eq_of_lt hk']
      simp only [hmod, show (⟨(i.1 * 2 ^ lam + k) / 2 ^ lam,
        Nat.div_lt_of_lt_mul (by simpa only [mul_comm] using hlt)⟩ : Fin P.n) = i by
          ext; exact hdiv]
  · have := Nat.mul_le_mul_right (2 ^ lam) i.2
    obtain rfl : k = 2 ^ lam := by dsimp at hlt; nlinarith [mul_comm (2 ^ lam) P.n]
    have hlast : i.succ = Fin.last P.n := by
      ext; dsimp
      exact Nat.eq_of_mul_eq_mul_right hpow (by dsimp at hlt; nlinarith [mul_comm (2 ^ lam) P.n])
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self hne, one_mul, add_sub_cancel, hlast, P.pts_last]
/-- Initial node of `dyadicRefinementPts` is `a`. -/
@[simp] theorem dyadicRefinementPts_zero {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ) :
    dyadicRefinementPts P lam 0 = a := by
  simpa [P.pts_zero] using dyadicRefinementPts_cell P lam ⟨0, P.hn⟩ 0 (Nat.zero_le _)
/-- Terminal node of `dyadicRefinementPts` is `b`. -/
@[simp] theorem dyadicRefinementPts_last {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ) :
    dyadicRefinementPts P lam (Fin.last (2 ^ lam * P.n)) = b := by
  rw [dyadicRefinementPts_def]; simp
private lemma dyadicRefinementPts_succ_sub {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ)
    (j : Fin (2 ^ lam * P.n)) :
    dyadicRefinementPts P lam j.succ - dyadicRefinementPts P lam j.castSucc =
      (P.pts (dyadicCell lam j).succ - P.pts (dyadicCell lam j).castSucc) / ((2 : ℝ) ^ lam) := by
  have hk : j.1 % 2 ^ lam < 2 ^ lam := Nat.mod_lt _ (pow_pos (by norm_num) lam)
  have hj : (dyadicCell lam j).1 * 2 ^ lam + j.1 % 2 ^ lam = j.1 := by
    simpa [dyadicCell, mul_comm] using Nat.div_add_mod j.1 (2 ^ lam)
  have h1 := dyadicRefinementPts_cell P lam (dyadicCell lam j) (j.1 % 2 ^ lam) hk.le
  have h2 := dyadicRefinementPts_cell P lam (dyadicCell lam j) (j.1 % 2 ^ lam + 1) hk
  rw [show (⟨_, _⟩ : Fin (2 ^ lam * P.n + 1)) = j.castSucc by ext; exact hj] at h1
  rw [show (⟨_, _⟩ : Fin (2 ^ lam * P.n + 1)) = j.succ by ext; dsimp; omega] at h2
  rw [h1, h2, Nat.cast_add, Nat.cast_one]; ring
/-- `dyadicRefinementPts P lam` is monotone. -/
theorem monotone_dyadicRefinementPts {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ) :
    Monotone (dyadicRefinementPts P lam) := Fin.monotone_iff_le_succ.mpr fun j ↦ by
  linarith [dyadicRefinementPts_succ_sub P lam j,
    div_nonneg (P.sub_nonneg_pts (dyadicCell lam j)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ lam)]
/-- `dyadicRefinementPts P lam` is strictly increasing whenever `P.pts` is strictly increasing. -/
theorem strictMono_dyadicRefinementPts {a b : ℝ} (P : IntervalSubdivision a b)
    (hstrict : StrictMono P.pts) (lam : ℕ) : StrictMono (dyadicRefinementPts P lam) :=
  Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    linarith [dyadicRefinementPts_succ_sub P lam j,
      div_pos (sub_pos.mpr (hstrict (Fin.castSucc_lt_succ (i := dyadicCell lam j))))
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ lam)]
/-- $\lambda$-order dyadic refinement of `P` as an `IntervalSubdivision a b` (Definition 2.1). -/
@[expose] noncomputable def dyadicRefinement {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ) :
    IntervalSubdivision a b where
  n := 2 ^ lam * P.n; hn := Nat.mul_pos (pow_pos (by norm_num) lam) P.hn
  pts := dyadicRefinementPts P lam; monotone := monotone_dyadicRefinementPts P lam
  pts_zero := dyadicRefinementPts_zero P lam; pts_last := dyadicRefinementPts_last P lam
/-- Cell count of `dyadicRefinement P lam`. -/
@[simp] theorem dyadicRefinement_n {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ) :
    (dyadicRefinement P lam).n = 2 ^ lam * P.n := by rfl
/-- Grid points of `dyadicRefinement P lam`. -/
@[simp] theorem dyadicRefinement_pts {a b : ℝ} (P : IntervalSubdivision a b) (lam : ℕ) :
    (dyadicRefinement P lam).pts = dyadicRefinementPts P lam := by rfl

section DyadicScheme
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
private noncomputable def dyadicSchemeAux (x y : ℝ → V) {m n : ℕ}
    (s : Fin (m + 1) → ℝ) (t : Fin (n + 1) → ℝ) : (i j : ℕ) → i ≤ m → j ≤ n → ℝ
  | 0, _, _, _ => 1
  | _ + 1, 0, _, _ => 1
  | i + 1, j + 1, hi, hj =>
    let k_ij := dyadicSchemeAux x y s t i j (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj)
    let k_i1j := dyadicSchemeAux x y s t (i + 1) j hi (Nat.le_of_succ_le hj)
    let k_ij1 := dyadicSchemeAux x y s t i (j + 1) (Nat.le_of_succ_le hi) hj
    k_i1j + k_ij1 - k_ij + (1 / 2 : ℝ) *
      ⟪x (s ⟨i + 1, Nat.lt_succ_of_le hi⟩) - x (s ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩),
        y (t ⟨j + 1, Nat.lt_succ_of_le hj⟩) -
          y (t ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩)⟫_ℝ * (k_i1j + k_ij1)
variable {u u' v v' : ℝ} (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
/-- First-order dyadic finite-difference scheme $\hat{k}^{\lambda}$ (Definition 2.1). -/
noncomputable def dyadicFiniteDiffScheme (x y : ℝ → V) (lam : ℕ)
    (i : Fin (2 ^ lam * P_I.n + 1)) (j : Fin (2 ^ lam * P_J.n + 1)) : ℝ :=
  dyadicSchemeAux x y (dyadicRefinementPts P_I lam) (dyadicRefinementPts P_J lam)
    i.1 j.1 (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2)
/-- Left boundary value $\hat{k}^{\lambda}(s_0, t_j) = 1$. -/
@[simp] theorem dyadicFiniteDiffScheme_zero_left (x y : ℝ → V) (lam : ℕ)
    (j : Fin (2 ^ lam * P_J.n + 1)) : dyadicFiniteDiffScheme P_I P_J x y lam 0 j = 1 := by
  simp [dyadicFiniteDiffScheme, dyadicSchemeAux]
/-- Bottom boundary value $\hat{k}^{\lambda}(s_i, t_0) = 1$. -/
@[simp] theorem dyadicFiniteDiffScheme_zero_right (x y : ℝ → V) (lam : ℕ)
    (i : Fin (2 ^ lam * P_I.n + 1)) : dyadicFiniteDiffScheme P_I P_J x y lam i 0 = 1 := by
  cases i with | mk val _ => cases val <;> simp [dyadicFiniteDiffScheme, dyadicSchemeAux]
/-- First-order explicit recurrence for `dyadicFiniteDiffScheme` (Definition 2.1). -/
theorem dyadicFiniteDiffScheme_succ_succ (x y : ℝ → V) (lam : ℕ)
    (i : Fin (2 ^ lam * P_I.n)) (j : Fin (2 ^ lam * P_J.n)) :
    let k := dyadicFiniteDiffScheme P_I P_J x y lam
    let s := dyadicRefinementPts P_I lam; let t := dyadicRefinementPts P_J lam
    k i.succ j.succ = k i.succ j.castSucc + k i.castSucc j.succ - k i.castSucc j.castSucc +
      (1 / 2 : ℝ) * ⟪x (s i.succ) - x (s i.castSucc), y (t j.succ) - y (t j.castSucc)⟫_ℝ *
        (k i.succ j.castSucc + k i.castSucc j.succ) := by
  dsimp only [dyadicFiniteDiffScheme, Fin.val_succ, Fin.val_castSucc]; rw [dyadicSchemeAux]; rfl
end DyadicScheme
end Papers.arxiv_2502_08470
