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
import Papers.arxiv_2508_03455.PeriodicSobolev
import Papers.arxiv_2508_03455.BellPolynomials
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Sobolev Product Rules and Nonlinear Composition Bounds

This module establishes the periodic Sobolev product rules, weak Faà di Bruno chain rules,
and nonlinear composition and difference bounds in $H^s(\mathbb{T})$ for `arXiv:2508.03455v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.MemPeriodicWInfty.mul`, `wInftyNormT_mul_le`,
  `MemPeriodicHs.mul_of_memPeriodicWInfty`, `sobolevNormT_mul_of_memPeriodicWInfty_le`,
  `MemPeriodicHs.mul`, `hsStarNorm_mul_le`: Leibniz product closure and norm estimates.
* `Papers.arxiv_2508_03455.MemPeriodicHs.comp_memWInftyR`, `periodicIteratedDeriv_comp_ae`,
  `compHsBoundPoly`, `hsStarNorm_comp_le`, `compDiffHsBoundPoly`, `lpNormT_comp_sub_comp_le`,
  `sobolevSeminormT_comp_sub_comp_le`, `hsStarNorm_comp_sub_comp_le`: weak Faà di Bruno formula
  and nonlinear Sobolev composition and Lipschitz bounds.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Appendix A.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ### 1. Periodic $L^p$ multiplication helpers and Sobolev Leibniz rules -/

private theorem memPreserving_coe_equivIoc :
    MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0)
      (volume : Measure UnitAddCircle)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1))) :=
  (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc 1)

private theorem ae_unitAddCircle_of_ae_Ioc' {P : UnitAddCircle → Prop}
    (h : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)), P (t : UnitAddCircle)) :
    ∀ᵐ x ∂(volume : Measure UnitAddCircle), P x := by
  filter_upwards [memPreserving_coe_equivIoc.quasiMeasurePreserving.ae (by exact h)] with x hx
  change P (((AddCircle.equivIoc (1 : ℝ) 0 x : Ioc (0 : ℝ) (0 + 1)) : ℝ) : UnitAddCircle) at hx
  rwa [AddCircle.coe_equivIoc] at hx

private theorem iteratedDeriv_comp_iteratedDeriv' (i j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  ext x; simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private theorem contDiff_iteratedDeriv_nat' {j m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + j : ℕ) f) : ContDiff ℝ m (iteratedDeriv j f) := by
  rw [contDiff_nat_iff_iteratedDeriv] at hf ⊢
  exact ⟨fun i hi ↦ iteratedDeriv_comp_iteratedDeriv' i j f ▸ hf.1 (i + j) (by omega),
    fun i hi ↦ iteratedDeriv_comp_iteratedDeriv' i j f ▸ hf.2 (i + j) (by omega)⟩

private theorem memLp_mul_of_memLp_top {p : ℝ≥0∞} (hp : 0 < p) {u v : UnitAddCircle → ℝ}
    (hu : MemLp u ∞ (volume : Measure UnitAddCircle))
    (hv : MemLp v p (volume : Measure UnitAddCircle)) :
    MemLp (fun x ↦ u x * v x) p (volume : Measure UnitAddCircle) ∧
      lpNormT p (fun x ↦ u x * v x) ≤ lpNormT ∞ u * lpNormT p v := by
  have he : eLpNorm (u * v) p (volume : Measure UnitAddCircle) ≤
      eLpNorm u ∞ (volume : Measure UnitAddCircle) *
        eLpNorm v p (volume : Measure UnitAddCircle) :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (μ := (volume : Measure UnitAddCircle))
      (φ := u) (f := v) p hp
  refine ⟨memLp_iff.mpr (he.trans_lt (ENNReal.mul_lt_top (memLp_iff.mp hu)
    (memLp_iff.mp hv))), ?_⟩
  rw [lpNormT_def, lpNormT_def, lpNormT_def, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (memLp_iff.mp hu).ne (memLp_iff.mp hv).ne) he

private theorem memLp_mul_of_memLp_top_le {p : ℝ≥0∞} (hp : 0 < p) {u v : UnitAddCircle → ℝ}
    {Mu Mv : ℝ} (hMu : 0 ≤ Mu) (hu : MemLp u ∞ (volume : Measure UnitAddCircle))
    (hv : MemLp v p (volume : Measure UnitAddCircle)) (h1 : lpNormT ∞ u ≤ Mu)
    (h2 : lpNormT p v ≤ Mv) :
    MemLp (fun x ↦ u x * v x) p (volume : Measure UnitAddCircle) ∧
      lpNormT p (fun x ↦ u x * v x) ≤ Mu * Mv :=
  ⟨(memLp_mul_of_memLp_top hp hu hv).1,
    (memLp_mul_of_memLp_top hp hu hv).2.trans (mul_le_mul h1 h2 (lpNormT_nonneg _ _) hMu)⟩

private theorem lpNormT_le_of_forall_abs_le {p : ℝ≥0∞} {u v : UnitAddCircle → ℝ}
    (hu_m : AEStronglyMeasurable u (volume : Measure UnitAddCircle))
    (hv : MemLp v p (volume : Measure UnitAddCircle)) (h : ∀ x : UnitAddCircle, |u x| ≤ |v x|) :
    MemLp u p (volume : Measure UnitAddCircle) ∧ lpNormT p u ≤ lpNormT p v := by
  have he : eLpNorm u p (volume : Measure UnitAddCircle) ≤
      eLpNorm v p (volume : Measure UnitAddCircle) :=
    eLpNorm_mono (f := u) (g := v) hu_m fun x ↦ by simpa [Real.norm_eq_abs] using h x
  refine ⟨memLp_iff.mpr (he.trans_lt (memLp_iff.mp hv)), ?_⟩
  rw [lpNormT_def, lpNormT_def, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono (memLp_iff.mp hv).ne he

private theorem memLp_finset_sum {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι)
    {f : ι → UnitAddCircle → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p (volume : Measure UnitAddCircle)) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p (volume : Measure UnitAddCircle) ∧
      lpNormT p (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, lpNormT p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      obtain ⟨hm_t, hn_t⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hm_a := hf a (Finset.mem_insert_self a t)
      have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact ⟨hm_a.add hm_t, (lpNormT_add_le hp hm_a).trans (by linarith)⟩

private theorem lpNormT_congr_ae {p : ℝ≥0∞} {u v : UnitAddCircle → ℝ}
    (h : u =ᵐ[volume] v) : lpNormT p u = lpNormT p v := by
  rw [lpNormT_def, lpNormT_def, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

private theorem hsStarNorm_le_sum (s : ℕ) (v : UnitAddCircle → ℝ) :
    hsStarNorm s v ≤ lpNormT 2 v + sobolevSeminormT s 2 v := by
  rw [hsStarNorm_def, Real.sqrt_le_left
    (add_nonneg (lpNormT_nonneg 2 v) (sobolevSeminormT_nonneg s 2 v))]
  nlinarith [lpNormT_nonneg 2 v, sobolevSeminormT_nonneg s 2 v]

private theorem ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  | insert i t hi ih =>
      have hfun : (fun x ↦ ∑ j ∈ insert i t, f j x) = (f i) + (fun x ↦ ∑ j ∈ t, f j x) := by
        ext x; exact Finset.sum_insert hi
      rw [hfun]; exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem ac_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∏ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (contDiffOn_const (c := (1 : ℝ))).absolutelyContinuousOnInterval
  | insert i t hi ih =>
      have hfun : (fun x ↦ ∏ j ∈ insert i t, f j x) = (f i) * (fun x ↦ ∏ j ∈ t, f j x) := by
        ext x; exact Finset.prod_insert hi
      rw [hfun]; exact (hf i (Finset.mem_insert_self i t)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem ac_pow {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (n : ℕ) : AbsolutelyContinuousOnInterval (fun t ↦ (f t) ^ n) a b := by
  simpa using ac_finset_prod (Finset.univ : Finset (Fin n)) fun _ _ ↦ hf

private theorem leibniz_step_algebra (m : ℕ) (U V : ℕ → ℝ) :
    (∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * (U (i + 1) * V (m - i) + U i * V (m - i + 1))) =
      ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * U j * V (m + 1 - j) := by
  have hsep : (∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * (U (i + 1) * V (m - i) + U i * V (m - i + 1))) =
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * U (i + 1) * V (m - i)) +
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * U i * V (m + 1 - i) := by
    calc (∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (U (i + 1) * V (m - i) + U i * V (m - i + 1)))
        = ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * U (i + 1) * V (m - i) +
            (m.choose i : ℝ) * U i * V (m + 1 - i)) := Finset.sum_congr rfl fun i hi ↦ by
          have := Finset.mem_range_succ_iff.mp hi
          rw [show m - i + 1 = m + 1 - i by omega]; ring
      _ = _ := Finset.sum_add_distrib
  have hA : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * U (i + 1) * V (m - i)) =
      (∑ i ∈ Finset.range m, (m.choose i : ℝ) * U (i + 1) * V (m - i)) + U (m + 1) * V 0 := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
  have hB : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * U i * V (m + 1 - i)) =
      U 0 * V (m + 1) +
        ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) * U (i + 1) * V (m - i) := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      add_comm]
    exact congrArg (U 0 * V (m + 1) + ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.succ_sub_succ_eq_sub])
  rw [hsep, hA, hB, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have hadd : (∑ i ∈ Finset.range m, (m.choose i : ℝ) * U (i + 1) * V (m - i)) +
      ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) * U (i + 1) * V (m - i) =
      ∑ i ∈ Finset.range m, ((m + 1).choose (i + 1) : ℝ) * U (i + 1) * V (m + 1 - (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
  linarith

private theorem ac_and_ae_deriv_iteratedDeriv_of_memPeriodicHs {m i : ℕ} (him : i ≤ m)
    {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs (m + 1) u) :
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv i (periodicLift u)) a b) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
        HasDerivAt (iteratedDeriv i (periodicLift u))
          (iteratedDeriv (i + 1) (periodicLift u) t) t := by
  rw [memPeriodicHs_succ_iff] at hu
  rcases eq_or_lt_of_le him with rfl | hlt
  · refine ⟨hu.2.1, ?_⟩; rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(hu.2.1 0 1 zero_le_one).ae_differentiableAt] with t ht htIoc
    rw [iteratedDeriv_succ]; refine (ht ?_).hasDerivAt
    rw [uIcc_of_le zero_le_one]; exact ⟨htIoc.1.le, by linarith [htIoc.2]⟩
  · have hc1 : ContDiff ℝ 1 (iteratedDeriv i (periodicLift u)) :=
      contDiff_iteratedDeriv_nat' (hu.1.of_le (by exact_mod_cast (by omega : 1 + i ≤ m)))
    exact ⟨fun _ _ _ ↦ hc1.contDiffOn.absolutelyContinuousOnInterval,
      Eventually.of_forall fun t ↦ by
        rw [iteratedDeriv_succ]; exact (hc1.differentiable one_ne_zero t).hasDerivAt⟩

/-- Almost-everywhere Leibniz formula for $\partial_x^s (u v)$ on $H^s(\mathbb{T})$. -/
theorem periodicIteratedDeriv_mul_ae {s : ℕ} {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hv : MemPeriodicHs s v) :
    periodicIteratedDeriv s (fun x ↦ u x * v x) =ᵐ[volume]
      fun x ↦ ∑ i ∈ Finset.range (s + 1),
        (s.choose i : ℝ) * periodicIteratedDeriv i u x * periodicIteratedDeriv (s - i) v x := by
  cases s with
  | zero => exact Eventually.of_forall fun x ↦ by simp
  | succ m =>
      have hu1 := (memPeriodicHs_succ_iff m u |>.mp hu).1
      have hv1 := (memPeriodicHs_succ_iff m v |>.mp hv).1
      have hlift : periodicLift (fun x ↦ u x * v x) = periodicLift u * periodicLift v := by
        ext t; simp [periodicLift_apply]
      have hiter_m : iteratedDeriv m (periodicLift (fun x ↦ u x * v x)) =
          fun t ↦ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            iteratedDeriv i (periodicLift u) t * iteratedDeriv (m - i) (periodicLift v) t := by
        ext t; rw [hlift, iteratedDeriv_mul (hu1.contDiffAt (x := t)) (hv1.contDiffAt (x := t))]
      apply ae_unitAddCircle_of_ae_Ioc'
      filter_upwards [ae_all_iff.mpr fun i : Fin (m + 1) ↦
          (ac_and_ae_deriv_iteratedDeriv_of_memPeriodicHs (Nat.lt_succ_iff.mp i.2) hu).2,
        ae_all_iff.mpr fun i : Fin (m + 1) ↦
          (ac_and_ae_deriv_iteratedDeriv_of_memPeriodicHs (Nat.lt_succ_iff.mp i.2) hv).2] with
        t htu htv
      simp only [periodicIteratedDeriv_coe, iteratedDeriv_succ, hiter_m]
      have hd : HasDerivAt (fun r ↦ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            iteratedDeriv i (periodicLift u) r * iteratedDeriv (m - i) (periodicLift v) r)
          (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            (iteratedDeriv (i + 1) (periodicLift u) t * iteratedDeriv (m - i) (periodicLift v) t +
              iteratedDeriv i (periodicLift u) t *
                iteratedDeriv (m - i + 1) (periodicLift v) t)) t :=
        HasDerivAt.fun_sum fun i hi ↦ by
          simpa [mul_add, mul_assoc] using ((htu ⟨i, Finset.mem_range.mp hi⟩).mul
            (htv ⟨m - i, by omega⟩)).const_mul (m.choose i : ℝ)
      rw [hd.deriv]; simpa [iteratedDeriv_succ] using leibniz_step_algebra m
        (fun j ↦ iteratedDeriv j (periodicLift u) t) (fun j ↦ iteratedDeriv j (periodicLift v) t)

private theorem ac_iteratedDeriv_mul_of_memPeriodicHs {m : ℕ} {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs (m + 1) u) (hv : MemPeriodicHs (m + 1) v) (a b : ℝ) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval
      (iteratedDeriv m (periodicLift (fun x ↦ u x * v x))) a b := by
  have hlift : periodicLift (fun x ↦ u x * v x) = periodicLift u * periodicLift v := by
    ext t; simp [periodicLift_apply]
  have hiter_m : iteratedDeriv m (periodicLift (fun x ↦ u x * v x)) =
      fun t ↦ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (iteratedDeriv i (periodicLift u) t * iteratedDeriv (m - i) (periodicLift v) t) := by
    ext t; rw [hlift, iteratedDeriv_mul ((memPeriodicHs_succ_iff m u |>.mp hu).1.contDiffAt)
      ((memPeriodicHs_succ_iff m v |>.mp hv).1.contDiffAt)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hiter_m]; exact ac_finset_sum (Finset.range (m + 1)) fun i hi ↦
    (((ac_and_ae_deriv_iteratedDeriv_of_memPeriodicHs (Finset.mem_range_succ_iff.mp hi)
      hu).1 a b hab).mul ((ac_and_ae_deriv_iteratedDeriv_of_memPeriodicHs
        (by have := Finset.mem_range_succ_iff.mp hi; omega : m - i ≤ m) hv).1 a b
        hab)).const_mul (m.choose i : ℝ)

private theorem leibniz_sum_memLp_and_le {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ)
    {u v : UnitAddCircle → ℝ} {Mu Mv : ℝ} (hMu : 0 ≤ Mu)
    (hu : ∀ i ≤ k, MemLp (periodicIteratedDeriv i u) ∞ (volume : Measure UnitAddCircle) ∧
      sobolevSeminormT i ∞ u ≤ Mu)
    (hv : ∀ j ≤ k, MemLp (periodicIteratedDeriv j v) p (volume : Measure UnitAddCircle) ∧
      sobolevSeminormT j p v ≤ Mv) :
    MemLp (fun x ↦ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * periodicIteratedDeriv i u x * periodicIteratedDeriv (k - i) v x) p
        (volume : Measure UnitAddCircle) ∧
      lpNormT p (fun x ↦ ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * periodicIteratedDeriv i u x * periodicIteratedDeriv (k - i) v x) ≤
        (2 : ℝ) ^ k * Mu * Mv := by
  have hterm : ∀ i ∈ Finset.range (k + 1),
      MemLp (fun x ↦ (k.choose i : ℝ) * periodicIteratedDeriv i u x *
          periodicIteratedDeriv (k - i) v x) p (volume : Measure UnitAddCircle) ∧
        lpNormT p (fun x ↦ (k.choose i : ℝ) * periodicIteratedDeriv i u x *
          periodicIteratedDeriv (k - i) v x) ≤ (k.choose i : ℝ) * Mu * Mv := fun i hi ↦ by
    obtain ⟨hu_m, hu_b⟩ := hu i (Finset.mem_range_succ_iff.mp hi)
    obtain ⟨hv_m, hv_b⟩ := hv (k - i) (Nat.sub_le k i)
    rw [sobolevSeminormT_def] at hu_b hv_b
    obtain ⟨hm, hle⟩ :=
      memLp_mul_of_memLp_top_le (zero_lt_one.trans_le hp) hMu hu_m hv_m hu_b hv_b
    have hfun : (fun x ↦ (k.choose i : ℝ) * periodicIteratedDeriv i u x *
        periodicIteratedDeriv (k - i) v x) = fun x ↦ (k.choose i : ℝ) *
        (periodicIteratedDeriv i u x * periodicIteratedDeriv (k - i) v x) := by ext x; ring
    rw [hfun, lpNormT_const_smul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact ⟨hm.const_mul _, (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans_eq (by ring)⟩
  obtain ⟨hmem, hsum⟩ := memLp_finset_sum hp (Finset.range (k + 1)) fun i hi ↦ (hterm i hi).1
  have hchoose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  refine ⟨hmem, (hsum.trans (Finset.sum_le_sum fun i hi ↦ (hterm i hi).2)).trans_eq ?_⟩
  rw [← Finset.sum_mul, ← Finset.sum_mul, hchoose]

/-- Multiplicative closure of $W^{s,\infty}(\mathbb{T})$. -/
theorem MemPeriodicWInfty.mul {s : ℕ} {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hv : MemPeriodicWInfty s v) :
    MemPeriodicWInfty s (fun x ↦ u x * v x) := by
  cases s with
  | zero =>
      rw [memPeriodicWInfty_zero_iff] at hu hv ⊢
      exact (memLp_mul_of_memLp_top ENNReal.zero_lt_top hu hv).1
  | succ m =>
      have hae := periodicIteratedDeriv_mul_ae hu.memPeriodicHs hv.memPeriodicHs
      have hsum := (leibniz_sum_memLp_and_le (by simp) (m + 1) (wInftyNormT_nonneg (m + 1) u)
        (fun i hi ↦ ⟨hu.memLp_periodicIteratedDeriv hi, sobolevSeminormT_top_le_wInftyNormT hi u⟩)
        (fun j hj ↦ ⟨hv.memLp_periodicIteratedDeriv hj,
          sobolevSeminormT_top_le_wInftyNormT hj v⟩)).1
      have hac := ac_iteratedDeriv_mul_of_memPeriodicHs hu.memPeriodicHs hv.memPeriodicHs
      rw [memPeriodicWInfty_succ_iff] at hu hv ⊢
      have hlift : periodicLift (fun x ↦ u x * v x) = periodicLift u * periodicLift v := by
        ext t; simp [periodicLift_apply]
      exact ⟨hlift ▸ hu.1.mul hv.1, hac, hsum.ae_eq hae.symm⟩

/-- Submultiplicative $W^{s,\infty}(\mathbb{T})$ product bound
$\|u v\|_{s,\infty} \le 2^s \|u\|_{s,\infty} \|v\|_{s,\infty}$. -/
theorem wInftyNormT_mul_le {s : ℕ} {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hv : MemPeriodicWInfty s v) :
    wInftyNormT s (fun x ↦ u x * v x) ≤ (2 : ℝ) ^ s * wInftyNormT s u * wInftyNormT s v := by
  rw [wInftyNormT_def]; refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hks : k ≤ s := Finset.mem_range_succ_iff.mp hk
  rw [sobolevSeminormT_def, lpNormT_congr_ae
    (periodicIteratedDeriv_mul_ae (hu.mono hks).memPeriodicHs (hv.mono hks).memPeriodicHs)]
  have hle := (leibniz_sum_memLp_and_le (by simp) k (wInftyNormT_nonneg s u)
    (fun i hi ↦ ⟨hu.memLp_periodicIteratedDeriv (hi.trans hks),
      sobolevSeminormT_top_le_wInftyNormT (hi.trans hks) u⟩)
    (fun j hj ↦ ⟨hv.memLp_periodicIteratedDeriv (hj.trans hks),
      sobolevSeminormT_top_le_wInftyNormT (hj.trans hks) v⟩)).2
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hks
  nlinarith [mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (wInftyNormT_nonneg s u) (wInftyNormT_nonneg s v))]

private theorem sobolevSeminormT_le_sobolevNormT {k s : ℕ} (hks : k ≤ s)
    (v : UnitAddCircle → ℝ) : sobolevSeminormT k 2 v ≤ sobolevNormT s v := by
  rw [sobolevNormT_def]
  exact (Real.sqrt_sq (sobolevSeminormT_nonneg k 2 v)).symm.trans_le
    (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ sobolevSeminormT j 2 v ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hks))))

/-- Multiplication of $v \in H^s(\mathbb{T})$ by $u \in W^{s,\infty}(\mathbb{T})$ preserves
$H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.mul_of_memPeriodicWInfty {s : ℕ} {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hv : MemPeriodicHs s v) :
    MemPeriodicHs s (fun x ↦ u x * v x) := by
  cases s with
  | zero =>
      rw [memPeriodicWInfty_zero_iff] at hu; rw [memPeriodicHs_zero_iff] at hv ⊢
      exact (memLp_mul_of_memLp_top zero_lt_two hu hv).1
  | succ m =>
      have hae := periodicIteratedDeriv_mul_ae hu.memPeriodicHs hv
      have hac := ac_iteratedDeriv_mul_of_memPeriodicHs hu.memPeriodicHs hv
      have hsum := (leibniz_sum_memLp_and_le one_le_two (m + 1) (wInftyNormT_nonneg (m + 1) u)
        (fun i hi ↦ ⟨hu.memLp_periodicIteratedDeriv hi, sobolevSeminormT_top_le_wInftyNormT hi u⟩)
        (fun j hj ↦ ⟨hv.memLp_periodicIteratedDeriv hj,
          sobolevSeminormT_le_sobolevNormT hj v⟩)).1
      rw [memPeriodicHs_succ_iff]
      have hlift : periodicLift (fun x ↦ u x * v x) = periodicLift u * periodicLift v := by
        ext t; simp [periodicLift_apply]
      exact ⟨hlift ▸ (memPeriodicWInfty_succ_iff m u |>.mp hu).1.mul
        (memPeriodicHs_succ_iff m v |>.mp hv).1, hac, hsum.ae_eq hae.symm⟩

/-- Full $H^s(\mathbb{T})$ product bound for $u \in W^{s,\infty}(\mathbb{T})$ and
$v \in H^s(\mathbb{T})$. -/
theorem sobolevNormT_mul_of_memPeriodicWInfty_le {s : ℕ} {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicWInfty s u) (hv : MemPeriodicHs s v) :
    sobolevNormT s (fun x ↦ u x * v x) ≤
      (2 : ℝ) ^ (s + 1) * (s + 1 : ℝ) * wInftyNormT s u * sobolevNormT s v := by
  set B := (2 : ℝ) ^ s * wInftyNormT s u * sobolevNormT s v
  have hk_b : ∀ k ≤ s, sobolevSeminormT k 2 (fun x ↦ u x * v x) ≤ B := fun k hks ↦ by
    rw [sobolevSeminormT_def, lpNormT_congr_ae
      (periodicIteratedDeriv_mul_ae (hu.mono hks).memPeriodicHs (hv.mono hks))]
    have hle := (leibniz_sum_memLp_and_le one_le_two k (wInftyNormT_nonneg s u)
      (fun i hi ↦ ⟨hu.memLp_periodicIteratedDeriv (hi.trans hks),
        sobolevSeminormT_top_le_wInftyNormT (hi.trans hks) u⟩)
      (fun j hj ↦ ⟨hv.memLp_periodicIteratedDeriv (hj.trans hks),
        sobolevSeminormT_le_sobolevNormT (hj.trans hks) v⟩)).2
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hks
    nlinarith [mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (wInftyNormT_nonneg s u) (sobolevNormT_nonneg s v))]
  rw [sobolevNormT_def, Real.sqrt_le_left
    (mul_nonneg (mul_nonneg (by positivity) (wInftyNormT_nonneg s u)) (sobolevNormT_nonneg s v))]
  have hs1 : (1 : ℝ) ≤ (s + 1 : ℝ) := by exact_mod_cast Nat.succ_pos s
  calc ∑ k ∈ Finset.range (s + 1), sobolevSeminormT k 2 (fun x ↦ u x * v x) ^ 2
      ≤ ∑ _k ∈ Finset.range (s + 1), B ^ 2 := Finset.sum_le_sum fun k hk ↦
        pow_le_pow_left₀ (sobolevSeminormT_nonneg k 2 _)
          (hk_b k (Finset.mem_range_succ_iff.mp hk)) 2
    _ = (s + 1 : ℝ) * B ^ 2 := by simp
    _ ≤ ((2 : ℝ) ^ (s + 1) * (s + 1 : ℝ) * wInftyNormT s u * sobolevNormT s v) ^ 2 := by
        rw [show (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s by ring]
        nlinarith [sq_nonneg B, show (s + 1 : ℝ) ≤ (s + 1 : ℝ) ^ 2 by nlinarith]

private theorem hs_leibniz_term_memLp_and_le {s i : ℕ} (hs : 1 ≤ s) (his : i ≤ s)
    {u v : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) (hv : MemPeriodicHs s v) :
    MemLp (fun x ↦ (s.choose i : ℝ) * periodicIteratedDeriv i u x *
        periodicIteratedDeriv (s - i) v x) 2 (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (fun x ↦ (s.choose i : ℝ) * periodicIteratedDeriv i u x *
        periodicIteratedDeriv (s - i) v x) ≤
        (s.choose i : ℝ) * (2 * hsStarNorm s u * hsStarNorm s v) := by
  have htop_le : ∀ {w : UnitAddCircle → ℝ} (hw : MemPeriodicHs s w) {j : ℕ} (hj : j ≤ s - 1),
      lpNormT ∞ (periodicIteratedDeriv j w) ≤ 2 * hsStarNorm s w := fun {w} hw {j} hj ↦ by
    rw [← sobolevSeminormT_def]
    exact (sobolevSeminormT_top_le_wInftyNormT hj w).trans
      (wInftyNormT_pred_le_two_mul_hsStarNorm hs hw)
  have mul_step : ∀ {a b : UnitAddCircle → ℝ} {c Ma Mb : ℝ}, 0 ≤ c → 0 ≤ Ma →
      MemLp a ∞ (volume : Measure UnitAddCircle) → MemLp b 2 (volume : Measure UnitAddCircle) →
      lpNormT ∞ a ≤ Ma → lpNormT 2 b ≤ Mb →
      MemLp (fun x ↦ c * (a x * b x)) 2 (volume : Measure UnitAddCircle) ∧
        lpNormT 2 (fun x ↦ c * (a x * b x)) ≤ c * (Ma * Mb) := fun hc hMa ha hb h1 h2 ↦ by
    obtain ⟨hm, hle⟩ := memLp_mul_of_memLp_top_le zero_lt_two hMa ha hb h1 h2
    rw [lpNormT_const_smul, abs_of_nonneg hc]
    exact ⟨hm.const_mul _, mul_le_mul_of_nonneg_left hle hc⟩
  rcases eq_or_lt_of_le his with rfl | hlt
  · have hfun : (fun x ↦ (i.choose i : ℝ) * periodicIteratedDeriv i u x *
        periodicIteratedDeriv (i - i) v x) = fun x ↦ (i.choose i : ℝ) *
        (periodicIteratedDeriv 0 v x * periodicIteratedDeriv i u x) := by
      ext x; rw [Nat.sub_self]; ring
    have hu_b : lpNormT 2 (periodicIteratedDeriv i u) ≤ hsStarNorm i u := by
      rw [← sobolevSeminormT_def]; exact sobolevSeminormT_le_hsStarNorm le_rfl hu
    rw [hfun]; obtain ⟨hm, hle⟩ := mul_step (Nat.cast_nonneg (i.choose i))
      (mul_nonneg zero_le_two (hsStarNorm_nonneg i v))
      ((hv.memPeriodicWInfty_pred hs).memLp_periodicIteratedDeriv (Nat.zero_le (i - 1)))
      (hu.memLp_periodicIteratedDeriv le_rfl) (htop_le hv (Nat.zero_le (i - 1))) hu_b
    exact ⟨hm, hle.trans_eq (by ring)⟩
  · have his1 : i ≤ s - 1 := by omega
    have hfun : (fun x ↦ (s.choose i : ℝ) * periodicIteratedDeriv i u x *
        periodicIteratedDeriv (s - i) v x) = fun x ↦ (s.choose i : ℝ) *
        (periodicIteratedDeriv i u x * periodicIteratedDeriv (s - i) v x) := by ext x; ring
    have hv_b : lpNormT 2 (periodicIteratedDeriv (s - i) v) ≤ hsStarNorm s v := by
      rw [← sobolevSeminormT_def]; exact sobolevSeminormT_le_hsStarNorm (Nat.sub_le s i) hv
    rw [hfun]; obtain ⟨hm, hle⟩ := mul_step (Nat.cast_nonneg (s.choose i))
      (mul_nonneg zero_le_two (hsStarNorm_nonneg s u))
      ((hu.memPeriodicWInfty_pred hs).memLp_periodicIteratedDeriv his1)
      (hv.memLp_periodicIteratedDeriv (Nat.sub_le s i)) (htop_le hu his1) hv_b
    exact ⟨hm, hle.trans_eq (by ring)⟩

/-- Banach algebra multiplicative closure of $H^s(\mathbb{T})$ for $s \ge 1$. -/
theorem MemPeriodicHs.mul {s : ℕ} (hs : 1 ≤ s) {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hv : MemPeriodicHs s v) :
    MemPeriodicHs s (fun x ↦ u x * v x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs; rw [memPeriodicHs_succ_iff]
  have hlift : periodicLift (fun x ↦ u x * v x) = periodicLift u * periodicLift v := by
    ext t; simp [periodicLift_apply]
  exact ⟨hlift ▸ (memPeriodicHs_succ_iff m u |>.mp hu).1.mul
      (memPeriodicHs_succ_iff m v |>.mp hv).1, ac_iteratedDeriv_mul_of_memPeriodicHs hu hv,
    ((memLp_finset_sum one_le_two (Finset.range (m + 2)) fun i hi ↦
      (hs_leibniz_term_memLp_and_le (by omega)
        (Finset.mem_range_succ_iff.mp hi) hu hv).1).1).ae_eq
      (periodicIteratedDeriv_mul_ae hu hv).symm⟩

/-- Banach algebra norm estimate in $\|\cdot\|_{s,2,*}$ for $s \ge 1$ and
$u, v \in H^s(\mathbb{T})$. -/
theorem hsStarNorm_mul_le {s : ℕ} (hs : 1 ≤ s) {u v : UnitAddCircle → ℝ}
    (hu : MemPeriodicHs s u) (hv : MemPeriodicHs s v) :
    hsStarNorm s (fun x ↦ u x * v x) ≤
      (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ) * hsStarNorm s u * hsStarNorm s v := by
  have hu0_b : lpNormT ∞ u ≤ 2 * hsStarNorm s u := by
    simpa [sobolevSeminormT_def] using (sobolevSeminormT_top_le_wInftyNormT
      (Nat.zero_le (s - 1)) u).trans (wInftyNormT_pred_le_two_mul_hsStarNorm hs hu)
  have hv0_b : lpNormT 2 v ≤ hsStarNorm s v := by
    simpa [sobolevSeminormT_def] using sobolevSeminormT_le_hsStarNorm (Nat.zero_le s) hv
  have hl2 : lpNormT 2 (fun x ↦ u x * v x) ≤ 2 * hsStarNorm s u * hsStarNorm s v :=
    (memLp_mul_of_memLp_top_le zero_lt_two (mul_nonneg zero_le_two (hsStarNorm_nonneg s u))
      (by simpa using (hu.memPeriodicWInfty_pred hs).memLp_periodicIteratedDeriv (Nat.zero_le _))
      (by simpa using hv.memLp_periodicIteratedDeriv (Nat.zero_le s)) hu0_b hv0_b).2
  have hsemi : sobolevSeminormT s 2 (fun x ↦ u x * v x) ≤
      (2 : ℝ) ^ (s + 1) * hsStarNorm s u * hsStarNorm s v := by
    rw [sobolevSeminormT_def, lpNormT_congr_ae (periodicIteratedDeriv_mul_ae hu hv)]
    have hsum := (memLp_finset_sum one_le_two (Finset.range (s + 1)) fun i hi ↦
      (hs_leibniz_term_memLp_and_le hs (Finset.mem_range_succ_iff.mp hi) hu hv).1).2
    have hchoose : (∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ)) = (2 : ℝ) ^ s := by
      exact_mod_cast Nat.sum_range_choose s
    refine (hsum.trans (Finset.sum_le_sum fun i hi ↦
      (hs_leibniz_term_memLp_and_le hs (Finset.mem_range_succ_iff.mp hi) hu hv).2)).trans_eq ?_
    rw [← Finset.sum_mul, hchoose]; ring
  have h1 : (2 : ℝ) ^ (s + 1) ≤ (4 : ℝ) ^ (s + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (s + 1)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ (s + 1 : ℝ) := by exact_mod_cast Nat.succ_pos s
  have hpow : 2 + (2 : ℝ) ^ (s + 1) ≤ (4 : ℝ) ^ (s + 2) * (s + 1 : ℝ) := by
    rw [show (4 : ℝ) ^ (s + 2) = 4 * (4 : ℝ) ^ (s + 1) by ring]; nlinarith
  have hnn := mul_nonneg (hsStarNorm_nonneg s u) (hsStarNorm_nonneg s v)
  exact ((hsStarNorm_le_sum s _).trans (add_le_add hl2 hsemi)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hpow hnn])

/-! ### 2. Weak 1D chain rule, weak Faà di Bruno formula, and Sobolev composition bounds -/

private theorem null_on_Icc_of_deriv_pos {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {a b : ℝ}
    (hab : a ≤ b) (hpos : ∀ t ∈ Icc a b, 0 < deriv u t) {E : Set ℝ}
    (hEm : MeasurableSet E) (hE0 : (volume : Measure ℝ) E = 0) :
    (volume : Measure ℝ) (Icc a b ∩ u ⁻¹' E) = 0 := by
  have hmono : MonotoneOn u (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    hu.continuous.continuousOn (hu.differentiable one_ne_zero).differentiableOn
    fun t ht ↦ (hpos t (interior_subset ht)).le
  have hwd0 : (((volume : Measure ℝ).restrict (Icc a b)).withDensity
      (fun t ↦ ENNReal.ofReal (deriv u t))) (u ⁻¹' E) = 0 := by
    rw [← Measure.map_apply hu.continuous.measurable hEm,
      hu.contDiffOn.absolutelyContinuousOnInterval.map_withDensity_deriv_of_monotoneOn hab hmono]
    exact le_bot_iff.mp ((Measure.restrict_apply_le _ E).trans_eq hE0)
  rw [withDensity_apply _ (hu.continuous.measurable hEm),
    lintegral_eq_zero_iff (measurable_deriv u).ennreal_ofReal,
    Measure.restrict_restrict (hu.continuous.measurable hEm)] at hwd0
  have hfalse : ∀ᵐ t ∂(volume : Measure ℝ).restrict (u ⁻¹' E ∩ Icc a b), False := by
    filter_upwards [hwd0,
      ae_restrict_mem ((hu.continuous.measurable hEm).inter measurableSet_Icc)] with t ht0 htm
    linarith [hpos t htm.2, ENNReal.ofReal_eq_zero.mp ht0]
  simpa [Measure.restrict_apply_univ, inter_comm] using ae_iff.mp hfalse

private theorem ae_of_ae_comp_contDiff_one {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {P : ℝ → Prop} (hP : ∀ᵐ y : ℝ, P y) : ∀ᵐ x : ℝ, deriv u x ≠ 0 → P (u x) := by
  classical
  let E : Set ℝ := toMeasurable (volume : Measure ℝ) {y : ℝ | ¬ P y}
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hE0 : (volume : Measure ℝ) E = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hP
  have hE0' : (volume : Measure ℝ) (Neg.neg ⁻¹' E) = 0 := by
    have hmul := Real.volume_preimage_mul_left (a := (-1 : ℝ)) (by norm_num) E
    have hfun : (fun x : ℝ ↦ (-1 : ℝ) * x) = Neg.neg := by ext x; ring
    rw [hfun] at hmul; simp [hE0]
  let S : Bool × ℚ × ℚ → Set ℝ := fun p ↦
    let v := if p.1 then u else fun r ↦ -u r
    Icc (p.2.1 : ℝ) p.2.2 ∩ v ⁻¹' (if p.1 then E else Neg.neg ⁻¹' E) ∩
      {x | (p.2.1 : ℝ) ≤ p.2.2 ∧ ∀ t ∈ Icc (p.2.1 : ℝ) p.2.2, 0 < deriv v t}
  have hS0 : (volume : Measure ℝ) (⋃ p : Bool × ℚ × ℚ, S p) = 0 :=
    measure_iUnion_null fun ⟨b, q₁, q₂⟩ ↦ by
      by_cases h : (q₁ : ℝ) ≤ q₂ ∧
          ∀ t ∈ Icc (q₁ : ℝ) q₂, 0 < deriv (if b then u else fun r ↦ -u r) t
      · cases b
        · exact measure_mono_null inter_subset_left
            (null_on_Icc_of_deriv_pos hu.neg h.1 h.2 (measurable_neg hEm) hE0')
        · exact measure_mono_null inter_subset_left (null_on_Icc_of_deriv_pos hu h.1 h.2 hEm hE0)
      · suffices S (b, q₁, q₂) = ∅ by simp [this]
        ext t; exact ⟨fun ht ↦ absurd ht.2 h, False.elim⟩
  have hcov : {x : ℝ | ¬ (deriv u x ≠ 0 → P (u x))} ⊆ ⋃ p : Bool × ℚ × ℚ, S p := fun x hx ↦ by
    simp only [mem_ofPred_eq, not_imp] at hx
    have hxE : u x ∈ E := subset_toMeasurable _ _ hx.2
    have hcont : Continuous (deriv u) := hu.continuous_deriv le_rfl
    rcases lt_or_gt_of_ne hx.1 with hlt | hgt
    · obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) x hlt
      obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (by linarith : x - δ / 2 < x)
      obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (by linarith : x < x + δ / 2)
      refine mem_iUnion.mpr ⟨(false, q₁, q₂), ⟨⟨⟨hq₁.le, hq₂.le⟩, by simpa using hxE⟩,
        by linarith, fun t ht ↦ ?_⟩⟩
      have hlt_t : deriv u t < 0 := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hneg : deriv (fun r ↦ -u r) t = -deriv u t := deriv.neg
      change 0 < deriv (fun r ↦ -u r) t; linarith
    · obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) x hgt
      obtain ⟨q₁, _, hq₁⟩ := exists_rat_btwn (by linarith : x - δ / 2 < x)
      obtain ⟨q₂, hq₂, _⟩ := exists_rat_btwn (by linarith : x < x + δ / 2)
      refine mem_iUnion.mpr ⟨(true, q₁, q₂), ⟨⟨⟨hq₁.le, hq₂.le⟩, hxE⟩, by linarith,
        fun t ht ↦ hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩⟩
  exact ae_iff.mpr (measure_mono_null hcov hS0)

private theorem ac_comp_memWInftyR_one {g u : ℝ → ℝ} (hg : MemWInftyR 1 g) {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (g ∘ u) a b :=
  (LipschitzWith.of_dist_le_mul (K := ⟨wInftySeminormR 1 g, wInftySeminormR_nonneg 1 g⟩)
    fun x y ↦ by
      change |g x - g y| ≤ wInftySeminormR 1 g * |x - y|
      simpa [iteratedDeriv_zero] using
        abs_iteratedDeriv_sub_le_wInftySeminormR (k := 0) le_rfl hg x y
    ).comp_absolutelyContinuousOnInterval hu

private theorem ae_hasDerivAt_comp_memWInftyR_one {g u : ℝ → ℝ} (hg : MemWInftyR 1 g)
    (hu : ContDiff ℝ 1 u) : ∀ᵐ x : ℝ, HasDerivAt (g ∘ u) (deriv g (u x) * deriv u x) x := by
  have hg_ac := (memWInftyR_succ_iff 0 g |>.mp hg).2.1
  have hae_g : ∀ᵐ y : ℝ, DifferentiableAt ℝ g y := by
    have hall : ∀ᵐ y : ℝ, ∀ N : ℕ, y ∈ uIcc (-(N : ℝ)) N → DifferentiableAt ℝ g y :=
      ae_all_iff.mpr fun N ↦ by simpa using
        (hg_ac (-(N : ℝ)) N (by linarith [Nat.cast_nonneg (α := ℝ) N])).ae_differentiableAt
    filter_upwards [hall] with y hy
    refine hy ⌈|y|⌉₊ (by
      rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) ⌈|y|⌉₊])]
      exact ⟨by linarith [neg_abs_le y, Nat.le_ceil |y|],
        (le_abs_self y).trans (Nat.le_ceil |y|)⟩)
  filter_upwards [ae_of_ae_comp_contDiff_one hu hae_g] with x hx
  have hdu := (hu.differentiable one_ne_zero x).hasDerivAt
  by_cases h0 : deriv u x = 0
  · rw [h0] at hdu ⊢; rw [mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have hbig : (fun h ↦ g (u (x + h)) - g (u x)) =O[𝓝 0] (fun h ↦ u (x + h) - u x) :=
      Asymptotics.IsBigO.of_bound (wInftySeminormR 1 g) (Eventually.of_forall fun h ↦ by
        simpa [Real.norm_eq_abs] using
          abs_iteratedDeriv_sub_le_wInftySeminormR (k := 0) le_rfl hg (u (x + h)) (u x))
    simpa [Function.comp_apply] using hbig.trans_isLittleO (by
      simpa using hasDerivAt_iff_isLittleO_nhds_zero.mp hdu)
  · exact (hx h0).hasDerivAt.comp x hdu

private theorem MemWInftyR.iteratedDeriv {k s : ℕ} (hks : k ≤ s) {f : ℝ → ℝ}
    (hf : MemWInftyR s f) : MemWInftyR (s - k) (iteratedDeriv k f) := by
  rcases eq_or_lt_of_le hks with rfl | hlt
  · rw [Nat.sub_self, memWInftyR_zero_iff]
    cases k with
    | zero => simpa [memWInftyR_zero_iff] using hf
    | succ m => exact (memWInftyR_succ_iff m f |>.mp hf).2.2 (m + 1) le_rfl
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s - k)
    have hs_eq : s = (r + k) + 1 := by omega
    subst hs_eq; rw [hr, memWInftyR_succ_iff]
    obtain ⟨hcd, hac, hlp⟩ := memWInftyR_succ_iff (r + k) f |>.mp hf
    exact ⟨contDiff_iteratedDeriv_nat' hcd,
      fun a b hab ↦ (iteratedDeriv_comp_iteratedDeriv' r k f).symm ▸ hac a b hab,
      fun j hj ↦ (iteratedDeriv_comp_iteratedDeriv' j k f).symm ▸ hlp (j + k) (by omega)⟩

private theorem bellStep_reindexing {m : ℕ} (hm : 1 ≤ m) (gf ξ : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 m, ((gf (k + 1) * ξ 1) * bellPoly m k ξ + gf k * bellFormalDeriv m k ξ)) =
      ∑ r ∈ Finset.Icc 1 (m + 1), gf r * bellPoly (m + 1) r ξ := by
  have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hins1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 : (∑ k ∈ Finset.Icc 1 m, gf k * bellFormalDeriv m k ξ) =
      ∑ r ∈ Finset.Icc 1 (m + 1), gf r * bellFormalDeriv m r ξ := by
    rw [hins, Finset.sum_insert (by simp), bellFormalDeriv_def,
      bellIndices_eq_empty_of_lt (Nat.lt_succ_self m)]; simp
  have h2 : (∑ k ∈ Finset.Icc 1 m, gf (k + 1) * (ξ 1 * bellPoly m k ξ)) =
      ∑ r ∈ Finset.Icc 1 (m + 1), gf r * (if 2 ≤ r then ξ 1 * bellPoly m (r - 1) ξ else 0) := by
    rw [hins1, Finset.sum_insert (by simp)]
    simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, mul_zero, zero_add]
    exact (Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨r - 1, by simp only [Finset.mem_Icc] at hr ⊢; omega,
        by have := (Finset.mem_Icc.mp hr).1; omega⟩)
      (fun k hk ↦ by simp [show 2 ≤ k + 1 by have := (Finset.mem_Icc.mp hk).1; omega]))
  rw [Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ k ∈ Finset.Icc 1 m,
      (gf (k + 1) * ξ 1) * bellPoly m k ξ + gf k * bellFormalDeriv m k ξ =
      gf k * bellFormalDeriv m k ξ + gf (k + 1) * (ξ 1 * bellPoly m k ξ)),
    Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r hr ↦ by
    obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
    rw [← mul_add, bellFormalDeriv_add_eq_bellPoly_succ hm hr1 hrm]

theorem iteratedDeriv_comp_weak_faaDiBruno {m : ℕ} (hm : 1 ≤ m) {G H : ℝ → ℝ}
    (hGm : ContDiff ℝ m G) (hHm : ContDiff ℝ m H)
    (hHac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv m H) a b)
    (hHae : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
      HasDerivAt (iteratedDeriv m H) (iteratedDeriv (m + 1) H t) t)
    (hGHac : ∀ k ∈ Finset.Icc 1 m, ∀ a b : ℝ, a ≤ b →
      AbsolutelyContinuousOnInterval ((iteratedDeriv k G) ∘ H) a b)
    (hGHd : ∀ k ∈ Finset.Icc 1 m,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
        HasDerivAt ((iteratedDeriv k G) ∘ H)
          (iteratedDeriv (k + 1) G (H t) * iteratedDeriv 1 H t) t) :
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv m (G ∘ H)) a b) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
        iteratedDeriv (m + 1) (G ∘ H) t =
          ∑ k ∈ Finset.Icc 1 (m + 1), iteratedDeriv k G (H t) * bellJet (m + 1) k H t := by
  have hiter_m : iteratedDeriv m (G ∘ H) =
      fun t ↦ ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k G (H t) * bellJet m k H t := by
    ext t; exact iteratedDeriv_comp_eq_sum_bellJet hm hGm hHm t
  have hH_ac_all : ∀ j : Fin m, ∀ a b : ℝ, a ≤ b →
      AbsolutelyContinuousOnInterval (iteratedDeriv (j.1 + 1) H) a b := fun j a b hab ↦ by
    rcases eq_or_lt_of_le (show j.1 + 1 ≤ m by omega) with heq | hlt
    · rw [heq]; exact hHac a b hab
    · exact (contDiff_iteratedDeriv_nat' (hHm.of_le (by exact_mod_cast (by omega :
        1 + (j.1 + 1) ≤ m)))).contDiffOn.absolutelyContinuousOnInterval
  have hbell_ac : ∀ k ∈ Finset.Icc 1 m, ∀ a b : ℝ, a ≤ b →
      AbsolutelyContinuousOnInterval (bellJet m k H) a b := fun k _ a b hab ↦ by
    have hfun : bellJet m k H = fun t ↦ ∑ α ∈ bellIndices m k,
        bellCoeff m α * ∏ j : Fin m, (iteratedDeriv (j.1 + 1) H t) ^ α j := by
      ext t; simp [bellJet_apply, bellPoly_def]
    rw [hfun]; exact ac_finset_sum (bellIndices m k) fun α _ ↦ (ac_finset_prod Finset.univ
      fun j _ ↦ ac_pow (hH_ac_all j a b hab) (α j)).const_mul (bellCoeff m α)
  refine ⟨fun a b hab ↦ hiter_m ▸ ac_finset_sum (Finset.Icc 1 m) fun k hk ↦
    (hGHac k hk a b hab).mul (hbell_ac k hk a b hab), ?_⟩
  have hH_d_all : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
      ∀ j : Fin m, HasDerivAt (iteratedDeriv (j.1 + 1) H) (iteratedDeriv (j.1 + 2) H t) t :=
    ae_all_iff.mpr fun j ↦ by
      rcases eq_or_lt_of_le (show j.1 + 1 ≤ m by omega) with heq | hlt
      · filter_upwards [hHae] with t ht
        simpa [show m = j.1 + 1 by omega, show m + 1 = j.1 + 2 by omega] using ht
      · have hc1 : ContDiff ℝ 1 (iteratedDeriv (j.1 + 1) H) := contDiff_iteratedDeriv_nat'
          (hHm.of_le (by exact_mod_cast (by omega : 1 + (j.1 + 1) ≤ m)))
        exact Eventually.of_forall fun t ↦ by
          have hd := (hc1.differentiable one_ne_zero t).hasDerivAt
          rwa [← iteratedDeriv_succ, show (j.1 + 1) + 1 = j.1 + 2 by omega] at hd
  have hGH_d_all := ae_all_iff.mpr fun k : Fin m ↦
    hGHd (k.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k.1, by omega⟩)
  filter_upwards [hH_d_all, hGH_d_all] with t hHd hGHt
  rw [iteratedDeriv_succ, hiter_m]
  have hd_sum : HasDerivAt
      (fun r ↦ ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k G (H r) * bellJet m k H r)
      (∑ k ∈ Finset.Icc 1 m, ((iteratedDeriv (k + 1) G (H t) * iteratedDeriv 1 H t) *
          bellPoly m k (fun j ↦ iteratedDeriv j H t) +
        iteratedDeriv k G (H t) * bellFormalDeriv m k (fun j ↦ iteratedDeriv j H t))) t := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    have hd_gk : HasDerivAt ((iteratedDeriv k G) ∘ H)
        (iteratedDeriv (k + 1) G (H t) * iteratedDeriv 1 H t) t := by
      have h' := hGHt ⟨k - 1, by omega⟩
      rwa [Nat.sub_add_cancel hk1] at h'
    have hd_bk : HasDerivAt (bellJet m k H)
        (bellFormalDeriv m k (fun j ↦ iteratedDeriv j H t)) t :=
      bellJet_def m k H ▸ hasDerivAt_bellPoly fun j hj1 _ ↦ by
        have h' := hHd ⟨j - 1, by omega⟩
        rwa [Nat.sub_add_cancel hj1, show (j - 1) + 2 = j + 1 by omega] at h'
    exact (hd_gk.mul hd_bk).congr_deriv (by rw [bellJet_apply, iteratedDeriv_one]; rfl)
  rw [hd_sum.deriv]; simpa [bellJet_apply] using
    bellStep_reindexing hm (fun r ↦ iteratedDeriv r G (H t)) (fun j ↦ iteratedDeriv j H t)

private theorem top_term_memLp_of_memWInftyR {s : ℕ} (hs : 2 ≤ s) {G : ℝ → ℝ}
    (hG : MemWInftyR s G) {c : ℝ} {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u)
    {w : UnitAddCircle → ℝ}
    (hw : ∀ r : ℝ, w (r : UnitAddCircle) =
      iteratedDeriv s G (c * r + periodicLift u r) *
        (c + periodicDeriv u (r : UnitAddCircle)) ^ s) :
    MemLp w ∞ (volume : Measure UnitAddCircle) ∧
      lpNormT ∞ w ≤ wInftySeminormR s G * lpNormT ∞ (fun x ↦ (c + periodicDeriv u x) ^ s) := by
  let H : ℝ → ℝ := fun r ↦ c * r + periodicLift u r
  have hHc1 : ContDiff ℝ 1 H := (contDiff_const.mul contDiff_id).add
    ((contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu).of_le
      (by exact_mod_cast (by omega : 1 ≤ s - 1)))
  have hH_deriv : ∀ r : ℝ, deriv H r = c + periodicDeriv u (r : UnitAddCircle) := fun r ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ c * t) c r := by simpa using (hasDerivAt_id r).const_mul c
    have hd2 : HasDerivAt (periodicLift u) (deriv (periodicLift u) r) r :=
      (((contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu).of_le
        (by exact_mod_cast (by omega : 1 ≤ s - 1))).differentiable one_ne_zero r).hasDerivAt
    have hadd : HasDerivAt H (c + deriv (periodicLift u) r) r := hd1.add hd2
    rw [hadd.deriv, periodicDeriv_coe]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  have hGs_lp := (memWInftyR_succ_iff m G |>.mp hG).2.2 (m + 1) le_rfl
  let g₀ : ℝ → ℝ := hGs_lp.aestronglyMeasurable.mk (iteratedDeriv (m + 1) G)
  have hGs_b : ∀ᵐ y : ℝ, |iteratedDeriv (m + 1) G y| ≤ wInftySeminormR (m + 1) G := by
    simpa [wInftySeminormR_def, Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hGs_lp
  have hdu_cont : Continuous (periodicDeriv u) := by
    rw [periodicDeriv_def]; exact continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega) hu
  have hpow_c : Continuous (fun x : UnitAddCircle ↦ (c + periodicDeriv u x) ^ (m + 1)) :=
    (continuous_const.add hdu_cont).pow (m + 1)
  have hMpow := abs_le_lpNormT_top_of_continuous hpow_c
  have hae_T : ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      w x = (if c + periodicDeriv u x = 0 then 0
        else g₀ (c * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) + u x) *
          (c + periodicDeriv u x) ^ (m + 1)) ∧
        |w x| ≤ wInftySeminormR (m + 1) G *
          lpNormT ∞ (fun y ↦ (c + periodicDeriv u y) ^ (m + 1)) := by
    filter_upwards [memPreserving_coe_equivIoc.quasiMeasurePreserving.ae (ae_restrict_of_ae
      (ae_of_ae_comp_contDiff_one hHc1 (hGs_lp.aestronglyMeasurable.ae_eq_mk.and hGs_b)))]
      with x hx
    let r : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)
    have hr_coe : (r : UnitAddCircle) = x := AddCircle.coe_equivIoc
    have hwx : w x = iteratedDeriv (m + 1) G (H r) * (c + periodicDeriv u x) ^ (m + 1) := by
      simpa [H, hr_coe] using hw r
    by_cases h0 : c + periodicDeriv u x = 0
    · refine ⟨by simp [hwx, h0, zero_pow (by omega : m + 1 ≠ 0)], ?_⟩
      rw [hwx, h0, zero_pow (by omega : m + 1 ≠ 0), mul_zero, abs_zero]
      exact mul_nonneg (wInftySeminormR_nonneg _ _) (lpNormT_nonneg _ _)
    · obtain ⟨heq_g, hb_g⟩ := hx (by change deriv H r ≠ 0; rw [hH_deriv r, hr_coe]; exact h0)
      change iteratedDeriv (m + 1) G (H r) = g₀ (H r) at heq_g
      change |iteratedDeriv (m + 1) G (H r)| ≤ wInftySeminormR (m + 1) G at hb_g
      have hHr : H r = c * r + u x := by simp [H, periodicLift_apply, hr_coe]
      refine ⟨by rw [hwx, heq_g, hHr]; simp [h0]; rfl, ?_⟩
      rw [hwx, abs_mul]
      exact mul_le_mul hb_g (hMpow x) (abs_nonneg _) (wInftySeminormR_nonneg _ _)
  have hw_meas : Measurable (fun x ↦ if c + periodicDeriv u x = 0 then 0
      else g₀ (c * (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) + u x) *
        (c + periodicDeriv u x) ^ (m + 1)) := by
    have hm_r : Measurable (fun x : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)) :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
    have hm_du : Measurable (fun x : UnitAddCircle ↦ c + periodicDeriv u x) :=
      (continuous_const.add hdu_cont).measurable
    exact Measurable.ite (hm_du (measurableSet_singleton 0)) measurable_const
      ((hGs_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
        ((measurable_const.mul hm_r).add
          (continuous_of_memPeriodicHs (by omega) hu).measurable)).mul (hm_du.pow_const _))
  set B := wInftySeminormR (m + 1) G * lpNormT ∞ (fun y ↦ (c + periodicDeriv u y) ^ (m + 1))
  have hB : 0 ≤ B := mul_nonneg (wInftySeminormR_nonneg _ _) (lpNormT_nonneg _ _)
  have he : eLpNorm w ∞ (volume : Measure UnitAddCircle) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top
      (hw_meas.aestronglyMeasurable.congr (hae_T.mono fun _ h ↦ h.1.symm))]
    exact eLpNormEssSup_le_of_ae_bound
      (hae_T.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.2)
  exact ⟨memLp_iff.mpr (he.trans_lt ENNReal.ofReal_lt_top),
    lpNormT_top_le_of_ae_le hB (hae_T.mono fun _ h ↦ h.2)⟩

private theorem continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i t hi ih =>
      have hfun : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
        ext x; exact Finset.sum_insert hi
      rw [hfun]; exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem continuous_bellPoly_periodicIteratedDeriv {s k m : ℕ} (hs : s ≤ m + 1)
    (hk : 2 ≤ k) {d : UnitAddCircle → ℝ} (hd : MemPeriodicHs m d) :
    Continuous (fun x ↦ bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) d x)) := by
  have hfun : (fun x ↦ bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) d x)) =
      fun x ↦ ∑ α ∈ bellIndices s k, bellCoeff s α * ∏ j : Fin s,
        (periodicIteratedDeriv j.1 d x) ^ α j := by ext x; simp [bellPoly_def]
  rw [hfun]; refine continuous_finset_sum_real (bellIndices s k) fun α hα ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun j _ ↦ ?_)
  rcases eq_or_ne (α j) 0 with h0 | hne
  · simp only [h0, pow_zero]; exact continuous_const
  · have hks := le_of_mem_bellIndices hα
    have hj_le : j.1 + 1 ≤ s - k + 1 := by
      by_contra hgt; push Not at hgt; exact hne (apply_eq_zero_of_mem_bellIndices_of_lt hα hgt)
    exact (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : j.1 < m) hd).pow _

private theorem memPeriodicHs_const (s : ℕ) (c : ℝ) :
    MemPeriodicHs s (fun _ : UnitAddCircle ↦ c) := by
  have hlift : periodicLift (fun _ : UnitAddCircle ↦ c) = fun _ ↦ c := by
    ext t; simp [periodicLift_apply]
  cases s with
  | zero =>
      rw [memPeriodicHs_zero_iff]
      exact memLp_two_unitAddCircle_of_continuous continuous_const
  | succ m =>
      refine (memPeriodicHs_succ_iff m _).mpr ⟨hlift ▸ contDiff_const, fun _ _ _ ↦ ?_, ?_⟩
      · rw [hlift]; cases m with
        | zero => simpa using contDiffOn_const.absolutelyContinuousOnInterval
        | succ r =>
            rw [show iteratedDeriv (r + 1) (fun _ : ℝ ↦ c) = fun _ ↦ 0 by
              ext t; simp [iteratedDeriv_const]]
            exact contDiffOn_const.absolutelyContinuousOnInterval
      · rw [periodicIteratedDeriv_const (Nat.succ_pos m) c]; simp

theorem memPeriodicHs_const_add_deriv {s : ℕ} (hs : 1 ≤ s) (c : ℝ)
    {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) :
    MemPeriodicHs (s - 1) (fun y ↦ c + periodicDeriv u y) :=
  (memPeriodicHs_const (s - 1) c).add
    (by simpa [periodicDeriv_def] using memPeriodicHs_periodicIteratedDeriv hs hu)

private theorem periodicIteratedDeriv_const_add_deriv {s j : ℕ} (hj1 : 1 ≤ j) (hjs : j ≤ s)
    (c : ℝ) {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) (hjm : j ≤ s - 1)
    (x : UnitAddCircle) :
    periodicIteratedDeriv (j - 1) (fun y ↦ c + periodicDeriv u y) x =
      (if j = 1 then c else 0) + periodicIteratedDeriv j u x := by
  rcases eq_or_lt_of_le hj1 with rfl | hgt
  · simp [periodicDeriv_def]
  · have huc : ContDiff ℝ j (periodicLift u) :=
      (contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu).of_le
        (by exact_mod_cast hjm)
    have hdu : ContDiff ℝ (j - 1) (periodicLift (periodicDeriv u)) := by
      rw [periodicDeriv_def, periodicLift_periodicIteratedDeriv]
      exact contDiff_iteratedDeriv_nat'
        (huc.of_le (by exact_mod_cast (by omega : (j - 1) + 1 ≤ j)))
    have hcc : ContDiff ℝ (j - 1) (periodicLift (fun _ : UnitAddCircle ↦ c)) := by
      rw [show periodicLift (fun _ : UnitAddCircle ↦ c) = fun _ ↦ c by
        ext; simp [periodicLift_apply]]
      exact contDiff_const
    rw [show (fun y : UnitAddCircle ↦ c + periodicDeriv u y) =
        fun y ↦ (fun _ : UnitAddCircle ↦ c) y + periodicDeriv u y from rfl,
      periodicIteratedDeriv_add hcc hdu, periodicIteratedDeriv_const (by omega : 1 ≤ j - 1) c]
    simp [show j ≠ 1 by omega, periodicDeriv_def, periodicIteratedDeriv_periodicIteratedDeriv,
      Nat.sub_add_cancel hj1]

private theorem iteratedDeriv_affine {c : ℝ} (j : ℕ) (hj1 : 1 ≤ j) :
    iteratedDeriv j (fun t : ℝ ↦ c * t) = fun _ ↦ if j = 1 then c else 0 := by
  ext r
  rw [show (fun t : ℝ ↦ c * t) = fun t : ℝ ↦ c * t ^ 1 by ext t; ring,
    iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rcases eq_or_lt_of_le hj1 with rfl | hgt
  · simp
  · simp [show j ≠ 1 by omega, Nat.descFactorial_of_lt hgt]

private theorem affineLift_iteratedDeriv_jet {s : ℕ} (hs : 2 ≤ s) (c : ℝ)
    {u : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u) :
    (∀ (j : ℕ), 1 ≤ j → j ≤ s - 1 → ∀ r : ℝ,
      iteratedDeriv j (fun t ↦ c * t + periodicLift u t) r =
        periodicIteratedDeriv (j - 1) (fun x ↦ c + periodicDeriv u x) (r : UnitAddCircle)) ∧
    (∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
      iteratedDeriv s (fun t ↦ c * t + periodicLift u t) r =
        periodicIteratedDeriv s u (r : UnitAddCircle)) := by
  have huc := contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu
  have hlin_c : ∀ n : ℕ, ContDiff ℝ n (fun t : ℝ ↦ c * t) :=
    fun _ ↦ contDiff_const.mul contDiff_id
  refine ⟨fun j hj1 hjs r ↦ ?_, ?_⟩
  · rw [show (fun t ↦ c * t + periodicLift u t) = (fun t ↦ c * t) + periodicLift u from rfl,
      iteratedDeriv_add (hlin_c j).contDiffAt (huc.of_le (by exact_mod_cast hjs)).contDiffAt,
      iteratedDeriv_affine j hj1,
      periodicIteratedDeriv_const_add_deriv hj1 (by omega) c hu hjs, periodicIteratedDeriv_coe]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
    have hiter_m : iteratedDeriv m (fun t ↦ c * t + periodicLift u t) =
        fun r ↦ (if m = 1 then c else 0) + iteratedDeriv m (periodicLift u) r := by
      ext r; rw [show (fun t ↦ c * t + periodicLift u t) = (fun t ↦ c * t) + periodicLift u
          from rfl, iteratedDeriv_add (hlin_c m).contDiffAt huc.contDiffAt,
        iteratedDeriv_affine m (by omega)]
    filter_upwards [(ac_and_ae_deriv_iteratedDeriv_of_memPeriodicHs le_rfl hu).2] with r hr
    have hd : HasDerivAt (fun t ↦ (if m = 1 then c else 0) + iteratedDeriv m (periodicLift u) t)
        (0 + iteratedDeriv (m + 1) (periodicLift u) r) r := (hasDerivAt_const r _).add hr
    rw [iteratedDeriv_succ, hiter_m, hd.deriv, zero_add, periodicIteratedDeriv_coe]

private theorem memPeriodicHs_and_ae_comp_affineLift {s : ℕ} (hs : 2 ≤ s) {G : ℝ → ℝ}
    (hG : MemWInftyR s G) (c : ℝ) {u W : UnitAddCircle → ℝ} (hu : MemPeriodicHs s u)
    {gk : ℕ → UnitAddCircle → ℝ}
    (hW : ∀ r : ℝ, W (r : UnitAddCircle) = G (c * r + periodicLift u r))
    (hgk : ∀ (k : ℕ) (r : ℝ),
      gk k (r : UnitAddCircle) = iteratedDeriv k G (c * r + periodicLift u r)) :
    MemPeriodicHs s W ∧
      (periodicIteratedDeriv s W =ᵐ[volume] fun x ↦
        ∑ k ∈ Finset.Icc 1 s, gk k x *
          (if k = 1 then periodicIteratedDeriv s u x
            else bellPoly s k
              (fun j ↦ periodicIteratedDeriv (j - 1) (fun y ↦ c + periodicDeriv u y) x))) := by
  let H : ℝ → ℝ := fun r ↦ c * r + periodicLift u r
  have hlift_W : periodicLift W = G ∘ H := by ext r; rw [periodicLift_apply, hW r]; rfl
  obtain ⟨hjet_low, hjet_top⟩ := affineLift_iteratedDeriv_jet hs c hu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ s)
  have hm1 : 1 ≤ m := by omega
  obtain ⟨huc, huac, hu_lp⟩ := memPeriodicHs_succ_iff m u |>.mp hu
  have hHm : ContDiff ℝ m H := (contDiff_const.mul contDiff_id).add huc
  have hHc1 : ContDiff ℝ 1 H := hHm.of_le (by exact_mod_cast hm1)
  have hGm := (memWInftyR_succ_iff m G |>.mp hG).1
  have hH_iter_m : iteratedDeriv m H =
      fun r ↦ (if m = 1 then c else 0) + iteratedDeriv m (periodicLift u) r := by
    ext r; have hlin : ContDiff ℝ m (fun t : ℝ ↦ c * t) := contDiff_const.mul contDiff_id
    rw [show H = (fun t ↦ c * t) + periodicLift u from rfl,
      iteratedDeriv_add hlin.contDiffAt huc.contDiffAt, iteratedDeriv_affine m hm1]
  have hHae : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1)),
      HasDerivAt (iteratedDeriv m H) (iteratedDeriv (m + 1) H r) r := by
    filter_upwards [(ac_and_ae_deriv_iteratedDeriv_of_memPeriodicHs le_rfl hu).2] with r hr
    have hd : HasDerivAt (fun t ↦ (if m = 1 then c else 0) + iteratedDeriv m (periodicLift u) t)
        (0 + iteratedDeriv (m + 1) (periodicLift u) r) r := (hasDerivAt_const r _).add hr
    rw [iteratedDeriv_succ, hH_iter_m, hd.deriv]; exact hd
  obtain ⟨hac, hae_GH⟩ := iteratedDeriv_comp_weak_faaDiBruno hm1 hGm hHm
    (fun a b hab ↦ hH_iter_m ▸ contDiffOn_const.absolutelyContinuousOnInterval.add (huac a b hab))
    hHae (fun k hk _ _ _ ↦ have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      ac_comp_memWInftyR_one ((hG.iteratedDeriv (by omega : k ≤ m + 1)).mono (by omega))
        hHc1.contDiffOn.absolutelyContinuousOnInterval)
    (fun k hk ↦ by
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_hasDerivAt_comp_memWInftyR_one
        ((hG.iteratedDeriv (by omega : k ≤ m + 1)).mono (by omega)) hHc1] with r hr
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hr)
  have hae_T : periodicIteratedDeriv (m + 1) W =ᵐ[volume] fun x ↦
      ∑ k ∈ Finset.Icc 1 (m + 1), gk k x * (if k = 1 then periodicIteratedDeriv (m + 1) u x
        else bellPoly (m + 1) k
          (fun j ↦ periodicIteratedDeriv (j - 1) (fun y ↦ c + periodicDeriv u y) x)) := by
    apply ae_unitAddCircle_of_ae_Ioc'
    filter_upwards [hae_GH, hjet_top] with r hr_GH hr_top
    rw [periodicIteratedDeriv_coe, hlift_W, hr_GH]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rw [← hgk k r]; congr 1
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [↓reduceIte, bellJet_one (by omega : 1 ≤ m + 1)]; exact hr_top
    · simp only [show k ≠ 1 by omega, ↓reduceIte, bellJet_apply]
      exact bellPoly_congr fun j hj1 _ ↦ hjet_low j hj1 (by omega) r
  have hsum : MemLp (fun x ↦ ∑ k ∈ Finset.Icc 1 (m + 1), gk k x *
      (if k = 1 then periodicIteratedDeriv (m + 1) u x else bellPoly (m + 1) k
        (fun j ↦ periodicIteratedDeriv (j - 1) (fun y ↦ c + periodicDeriv u y) x))) 2
      (volume : Measure UnitAddCircle) := by
    refine (memLp_finset_sum one_le_two (Finset.Icc 1 (m + 1)) fun k hk ↦ ?_).1
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rcases eq_or_lt_of_le hkm with rfl | hlt_m
    · simp only [show m + 1 ≠ 1 by omega, ↓reduceIte]
      exact ((top_term_memLp_of_memWInftyR hs hG (c := c) hu
        (w := fun x ↦ gk (m + 1) x * bellPoly (m + 1) (m + 1)
          (fun j ↦ periodicIteratedDeriv (j - 1) (fun y ↦ c + periodicDeriv u y) x))
        fun r ↦ by simp [hgk (m + 1) r, bellPoly_self]).1).mono_exponent le_top
    · have hgk_top := memLp_top_unitAddCircle_of_continuous (continuous_of_periodicLift (by
        have hl : periodicLift (gk k) = (iteratedDeriv k G) ∘ H := by
          ext r; rw [periodicLift_apply, hgk k r]; rfl
        rw [hl]; exact (continuous_iteratedDeriv_of_memWInftyR hlt_m hG).comp hHc1.continuous))
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simpa using (memLp_mul_of_memLp_top zero_lt_two hgk_top hu_lp).1
      · simp only [show k ≠ 1 by omega, ↓reduceIte]
        exact (memLp_mul_of_memLp_top zero_lt_two hgk_top (memLp_two_unitAddCircle_of_continuous
          (continuous_bellPoly_periodicIteratedDeriv le_rfl hk2
            (memPeriodicHs_const_add_deriv (by omega) c hu)))).1
  exact ⟨(memPeriodicHs_succ_iff m W).mpr ⟨hlift_W ▸ hGm.comp hHm,
    fun a b hab ↦ hlift_W ▸ hac a b hab, hsum.ae_eq hae_T.symm⟩, hae_T⟩

/-- Almost-everywhere Faà di Bruno formula for $\partial_x^s (f \circ v)$ when $s \ge 2$,
$f \in W^{s,\infty}(\mathbb{R})$, and $v \in H^s(\mathbb{T})$. -/
theorem periodicIteratedDeriv_comp_ae {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ}
    {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) :
    periodicIteratedDeriv s (f ∘ v) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Icc 1 s, iteratedDeriv k f (v x) * periodicBellJet s k v x := by
  filter_upwards [(memPeriodicHs_and_ae_comp_affineLift hs hf 0 hv
    (W := f ∘ v) (gk := fun k x ↦ iteratedDeriv k f (v x))
    (fun r ↦ by simp) (fun k r ↦ by simp)).2] with x hx
  rw [hx]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hk2
  · simp only [↓reduceIte]; rw [periodicBellJet_one (by omega : 1 ≤ s) v x]
  · simp only [show k ≠ 1 by omega, ↓reduceIte, periodicBellJet_apply]
    congr 1; exact bellPoly_congr fun j hj1 _ ↦ by
      simp [zero_add, periodicDeriv_def, periodicIteratedDeriv_periodicIteratedDeriv,
        Nat.sub_add_cancel hj1]

/-- Nonlinear composition closure: if $s \ge 2$, $f \in W^{s,\infty}(\mathbb{R})$, and
$v \in H^s(\mathbb{T})$, then $f \circ v \in H^s(\mathbb{T})$. -/
theorem MemPeriodicHs.comp_memWInftyR {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ}
    {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) :
    MemPeriodicHs s (f ∘ v) :=
  (memPeriodicHs_and_ae_comp_affineLift hs hf 0 hv
    (W := f ∘ v) (gk := fun k x ↦ iteratedDeriv k f (v x))
    (fun r ↦ by simp) (fun k r ↦ by simp)).1

/-- Explicit positive polynomial factor $C_{\mathrm{P}3}(R)$ bounding $\|f \circ v\|_{s,2,*}$. -/
noncomputable def compHsBoundPoly (s : ℕ) (R : ℝ) : ℝ :=
  1 + (1 + R ^ 2) + ∑ k ∈ Finset.Icc 2 s, bellPoly s k (fun _ ↦ 1) * (1 + R ^ 2) ^ k

/-- Unfolding identity for `compHsBoundPoly`. -/
theorem compHsBoundPoly_def (s : ℕ) (R : ℝ) :
    compHsBoundPoly s R =
      1 + (1 + R ^ 2) + ∑ k ∈ Finset.Icc 2 s, bellPoly s k (fun _ ↦ 1) * (1 + R ^ 2) ^ k := by
  rfl

/-- Strict positivity of `compHsBoundPoly`. -/
theorem compHsBoundPoly_pos (s : ℕ) (R : ℝ) : 0 < compHsBoundPoly s R := by
  rw [compHsBoundPoly_def]
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 2 s, bellPoly s k (fun _ ↦ 1) * (1 + R ^ 2) ^ k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (bellPoly_const_nonneg s k zero_le_one) (by positivity)
  linarith [sq_nonneg R]

/-- Monotonicity of `compHsBoundPoly` on $[0, \infty)$. -/
theorem compHsBoundPoly_mono (s : ℕ) {R₁ R₂ : ℝ} (_hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) :
    compHsBoundPoly s R₁ ≤ compHsBoundPoly s R₂ := by
  rw [compHsBoundPoly_def, compHsBoundPoly_def]
  have hsq : 1 + R₁ ^ 2 ≤ 1 + R₂ ^ 2 := by nlinarith
  refine add_le_add (by linarith) (Finset.sum_le_sum fun k _ ↦ ?_)
  have hb := bellPoly_const_nonneg s k zero_le_one; gcongr

private theorem periodicIteratedDeriv_le_one_add_sq_norm {s j : ℕ} (hs : 1 ≤ s) (hjs : j < s)
    {d : UnitAddCircle → ℝ} (hd : MemPeriodicHs s d) (x : UnitAddCircle) :
    |periodicIteratedDeriv j d x| ≤ 1 + sobolevNormT s d ^ 2 := by
  have h1 : |periodicIteratedDeriv j d x| ≤ sobolevSeminormT j ∞ d :=
    sobolevSeminormT_def j ∞ d ▸
      abs_le_lpNormT_top_of_continuous
        (continuous_periodicIteratedDeriv_of_memPeriodicHs hjs hd) x
  have h2 : sobolevSeminormT j ∞ d ≤ 2 * sobolevNormT s d :=
    (sobolevSeminormT_top_le_wInftyNormT (by omega : j ≤ s - 1) d).trans
      ((wInftyNormT_pred_le_two_mul_hsStarNorm hs hd).trans
        (mul_le_mul_of_nonneg_left (hsStarNorm_le_sobolevNormT hs d) zero_le_two))
  nlinarith [sq_nonneg (sobolevNormT s d - 1)]

private theorem abs_bellPoly_jet_le_hsStarNorm {s k : ℕ} {v : UnitAddCircle → ℝ}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hks : k ≤ s) (hv : MemPeriodicHs s v) (x : UnitAddCircle) :
    |bellPoly s k (fun j ↦ periodicIteratedDeriv j v x)| ≤
      bellPoly s k (fun _ ↦ 1) * (1 + hsStarNorm s v ^ 2) ^ k := by
  rw [← bellPoly_const]
  refine abs_bellPoly_le fun j _ hjs ↦ ?_
  have h1 : |periodicIteratedDeriv j v x| ≤ sobolevSeminormT j ∞ v :=
    sobolevSeminormT_def j ∞ v ▸ abs_le_lpNormT_top_of_continuous
      (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : j < s) hv) x
  have h2 : sobolevSeminormT j ∞ v ≤ 2 * hsStarNorm s v :=
    (sobolevSeminormT_top_le_wInftyNormT (by omega : j ≤ s - 1) v).trans
      (wInftyNormT_pred_le_two_mul_hsStarNorm hs hv)
  nlinarith [sq_nonneg (hsStarNorm s v - 1), h1.trans h2]

private theorem continuous_periodicBellJet_of_memPeriodicHs {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    Continuous (periodicBellJet s k v) := by
  have hfun : periodicBellJet s k v = fun x ↦
      bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) (periodicDeriv v) x) := by
    ext x; rw [periodicBellJet_apply]; exact bellPoly_congr fun j hj1 _ ↦ by
      rw [periodicDeriv_def, periodicIteratedDeriv_periodicIteratedDeriv, Nat.sub_add_cancel hj1]
  rw [hfun]; exact continuous_bellPoly_periodicIteratedDeriv (by omega : s ≤ (s - 1) + 1) hk
    (by simpa [periodicDeriv_def] using memPeriodicHs_periodicIteratedDeriv (by omega : 1 ≤ s) hv)

/-- Nonlinear Sobolev composition estimate: for $s \ge 2$,
$f \in W^{s,\infty}(\mathbb{R})$, and $v \in H^s(\mathbb{T})$,
$\|f \circ v\|_{s,2,*} \le C_{\mathrm{P}3}(\|v\|_{s,2,*})\, \|f\|_{s,\infty}$. -/
theorem hsStarNorm_comp_le {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ}
    (hf : MemWInftyR s f) (hv : MemPeriodicHs s v) :
    hsStarNorm s (f ∘ v) ≤ compHsBoundPoly s (hsStarNorm s v) * wInftyNormR s f := by
  set R := hsStarNorm s v
  have hv_cont := continuous_of_memPeriodicHs (by omega) hv
  have hfv_cont : Continuous (f ∘ v) :=
    (continuous_iteratedDeriv_of_memWInftyR (by omega : 0 < s) hf).comp hv_cont
  have hl2 : lpNormT 2 (f ∘ v) ≤ wInftyNormR s f :=
    (lpNormT_two_le_lpNormT_top _ (memLp_top_unitAddCircle_of_continuous hfv_cont)).trans
      ((lpNormT_top_le_of_forall_le (wInftySeminormR_nonneg 0 f) fun x ↦ by
        simpa using abs_iteratedDeriv_le_wInftySeminormR (k := 0) (by omega) hf (v x)).trans
        (wInftySeminormR_le_wInftyNormR (Nat.zero_le s) f))
  have hterm : ∀ k ∈ Finset.Icc 1 s,
      MemLp (fun x ↦ iteratedDeriv k f (v x) * periodicBellJet s k v x) 2
        (volume : Measure UnitAddCircle) ∧
        lpNormT 2 (fun x ↦ iteratedDeriv k f (v x) * periodicBellJet s k v x) ≤
          (if k = 1 then 1 + R ^ 2
            else bellPoly s k (fun _ ↦ 1) * (1 + R ^ 2) ^ k) * wInftyNormR s f := by
    intro k hk; obtain ⟨hk1, hks⟩ := Finset.mem_Icc.mp hk
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [↓reduceIte]
      have hb1 : lpNormT ∞ (fun x ↦ iteratedDeriv 1 f (v x)) ≤ wInftyNormR s f :=
        (lpNormT_top_le_of_forall_le (wInftySeminormR_nonneg 1 f) fun x ↦
          abs_iteratedDeriv_le_wInftySeminormR (by omega : 1 < s) hf (v x)).trans
          (wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ s) f)
      have hb2 : lpNormT 2 (periodicIteratedDeriv s v) ≤ 1 + R ^ 2 := by
        rw [← sobolevSeminormT_def]
        exact (sobolevSeminormT_le_hsStarNorm le_rfl hv).trans
          (by nlinarith [sq_nonneg (R - 1), hsStarNorm_nonneg s v])
      have hfn : (fun x ↦ iteratedDeriv 1 f (v x) * periodicBellJet s 1 v x) =
          fun x ↦ iteratedDeriv 1 f (v x) * periodicIteratedDeriv s v x := by
        ext x; rw [periodicBellJet_one (by omega : 1 ≤ s) v x]
      rw [hfn]
      obtain ⟨hm, hle⟩ := memLp_mul_of_memLp_top_le zero_lt_two (wInftyNormR_nonneg s f)
        (memLp_top_unitAddCircle_of_continuous
          ((continuous_iteratedDeriv_of_memWInftyR (by omega : 1 < s) hf).comp hv_cont))
        (hv.memLp_periodicIteratedDeriv le_rfl) hb1 hb2
      exact ⟨hm, hle.trans_eq (mul_comm _ _)⟩
    · simp only [show k ≠ 1 by omega, ↓reduceIte]
      have hbell_le : ∀ x : UnitAddCircle,
          |periodicBellJet s k v x| ≤ bellPoly s k (fun _ ↦ 1) * (1 + R ^ 2) ^ k := fun x ↦ by
        rw [periodicBellJet_apply]; exact abs_bellPoly_jet_le_hsStarNorm (by omega) hk2 hks hv x
      rcases eq_or_lt_of_le hks with rfl | hlt_s
      · obtain ⟨htop_m, htop_b⟩ := top_term_memLp_of_memWInftyR hs hf (c := 0) hv
          (w := fun x ↦ iteratedDeriv k f (v x) * periodicBellJet k k v x) fun r ↦ by
            rw [periodicBellJet_self, zero_add, periodicDeriv_coe]; simp [periodicLift_apply]
        have hpow_le : lpNormT ∞ (fun x ↦ (0 + periodicDeriv v x) ^ k) ≤
            bellPoly k k (fun _ ↦ 1) * (1 + R ^ 2) ^ k :=
          lpNormT_top_le_of_forall_le
            (mul_nonneg (bellPoly_const_nonneg k k zero_le_one) (by positivity)) fun x ↦ by
              have hx := hbell_le x
              rw [periodicBellJet_self, bellPoly_self, one_pow, one_mul] at hx
              simpa [zero_add] using hx
        exact ⟨htop_m.mono_exponent le_top, (lpNormT_two_le_lpNormT_top _ htop_m).trans
          (htop_b.trans ((mul_le_mul (wInftySeminormR_le_wInftyNormR le_rfl f) hpow_le
            (lpNormT_nonneg _ _) (wInftyNormR_nonneg k f)).trans_eq (mul_comm _ _)))⟩
      · have hprod_c := ((continuous_iteratedDeriv_of_memWInftyR hlt_s hf).comp hv_cont).mul
          (continuous_periodicBellJet_of_memPeriodicHs hs hk2 hv)
        refine ⟨memLp_two_unitAddCircle_of_continuous hprod_c,
          (lpNormT_two_le_lpNormT_top _ (memLp_top_unitAddCircle_of_continuous hprod_c)).trans
            (lpNormT_top_le_of_forall_le (mul_nonneg (mul_nonneg
              (bellPoly_const_nonneg s k zero_le_one) (by positivity))
              (wInftyNormR_nonneg s f)) fun x ↦ ?_)⟩
        change |iteratedDeriv k f (v x) * periodicBellJet s k v x| ≤ _
        rw [abs_mul]
        exact (mul_le_mul ((abs_iteratedDeriv_le_wInftySeminormR hlt_s hf (v x)).trans
          (wInftySeminormR_le_wInftyNormR hks f)) (hbell_le x) (abs_nonneg _)
          (wInftyNormR_nonneg s f)).trans_eq (mul_comm _ _)
  have hsum := (memLp_finset_sum one_le_two (Finset.Icc 1 s) fun k hk ↦ (hterm k hk).1).2
  have hins : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsemi : sobolevSeminormT s 2 (f ∘ v) ≤
      ((1 + R ^ 2) + ∑ k ∈ Finset.Icc 2 s, bellPoly s k (fun _ ↦ 1) * (1 + R ^ 2) ^ k) *
        wInftyNormR s f := by
    rw [sobolevSeminormT_def, lpNormT_congr_ae (periodicIteratedDeriv_comp_ae hs hf hv)]
    refine (hsum.trans (Finset.sum_le_sum fun k hk ↦ (hterm k hk).2)).trans_eq ?_
    rw [← Finset.sum_mul, hins, Finset.sum_insert (by simp)]; simp only [↓reduceIte]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by
      simp [show k ≠ 1 by have := (Finset.mem_Icc.mp hk).1; omega]
  have hsum_sq := hsStarNorm_le_sum s (f ∘ v)
  rw [compHsBoundPoly_def]; linarith

/-- Global $L^2(\mathbb{T})$ Lipschitz estimate: for $r \ge 1$,
$f \in W^{r,\infty}(\mathbb{R})$, and $v_1, v_2 \in H^s(\mathbb{T})$,
$\|f \circ v_1 - f \circ v_2\|_{0,2} \le |f|_{1,\infty}\, \|v_1 - v_2\|_{0,2}$. -/
theorem lpNormT_comp_sub_comp_le {r s : ℕ} (hr : 1 ≤ r) {f : ℝ → ℝ} (hf : MemWInftyR r f)
    {v₁ v₂ : UnitAddCircle → ℝ} (hv₁ : MemPeriodicHs s v₁) (hv₂ : MemPeriodicHs s v₂) :
    lpNormT 2 (fun x ↦ f (v₁ x) - f (v₂ x)) ≤
      wInftySeminormR 1 f * lpNormT 2 (fun x ↦ v₁ x - v₂ x) := by
  have hv₁_lp : MemLp v₁ 2 (volume : Measure UnitAddCircle) := by
    simpa using hv₁.memLp_periodicIteratedDeriv (Nat.zero_le s)
  have hv₂_lp : MemLp v₂ 2 (volume : Measure UnitAddCircle) := by
    simpa using hv₂.memLp_periodicIteratedDeriv (Nat.zero_le s)
  have hf_cont : Continuous f := by
    simpa [iteratedDeriv_zero] using continuous_iteratedDeriv_of_memWInftyR (by omega : 0 < r) hf
  have hle := (lpNormT_le_of_forall_abs_le
    ((hf_cont.comp_aestronglyMeasurable hv₁_lp.aestronglyMeasurable).sub
      (hf_cont.comp_aestronglyMeasurable hv₂_lp.aestronglyMeasurable))
    ((hv₁_lp.sub hv₂_lp).const_mul (wInftySeminormR 1 f)) fun x ↦ by
      rw [abs_mul, abs_of_nonneg (wInftySeminormR_nonneg 1 f)]
      simpa [iteratedDeriv_zero] using
        abs_iteratedDeriv_sub_le_wInftySeminormR (k := 0) hr hf (v₁ x) (v₂ x)).2
  rwa [lpNormT_const_smul, abs_of_nonneg (wInftySeminormR_nonneg 1 f)] at hle

/-- Explicit positive polynomial factor $C_{\mathrm{P}4}(R_1, R_2)$ for the $H^s$-seminorm
difference bound. -/
noncomputable def compDiffHsBoundPoly (s : ℕ) (R₁ R₂ : ℝ) : ℝ :=
  (1 + 2 * (1 + R₂ ^ 2)) +
    ∑ k ∈ Finset.Icc 2 s,
      (bellPoly s k (fun _ ↦ 1) * (k : ℝ) * (s : ℝ) *
          ((1 + R₁ ^ 2) + (1 + R₂ ^ 2)) ^ (k - 1) +
        2 * bellPoly s k (fun _ ↦ 1) * (1 + R₂ ^ 2) ^ k)

/-- Unfolding identity for `compDiffHsBoundPoly`. -/
theorem compDiffHsBoundPoly_def (s : ℕ) (R₁ R₂ : ℝ) :
    compDiffHsBoundPoly s R₁ R₂ =
      (1 + 2 * (1 + R₂ ^ 2)) +
        ∑ k ∈ Finset.Icc 2 s,
          (bellPoly s k (fun _ ↦ 1) * (k : ℝ) * (s : ℝ) *
              ((1 + R₁ ^ 2) + (1 + R₂ ^ 2)) ^ (k - 1) +
            2 * bellPoly s k (fun _ ↦ 1) * (1 + R₂ ^ 2) ^ k) := by rfl

/-- Strict positivity of `compDiffHsBoundPoly`. -/
theorem compDiffHsBoundPoly_pos (s : ℕ) (R₁ R₂ : ℝ) : 0 < compDiffHsBoundPoly s R₁ R₂ := by
  rw [compDiffHsBoundPoly_def]
  have hsum : 0 ≤ ∑ k ∈ Finset.Icc 2 s,
      (bellPoly s k (fun _ ↦ 1) * (k : ℝ) * (s : ℝ) *
          ((1 + R₁ ^ 2) + (1 + R₂ ^ 2)) ^ (k - 1) +
        2 * bellPoly s k (fun _ ↦ 1) * (1 + R₂ ^ 2) ^ k) :=
    Finset.sum_nonneg fun k _ ↦ by have := bellPoly_const_nonneg s k zero_le_one; positivity
  linarith [sq_nonneg R₂]

/-- Monotonicity of `compDiffHsBoundPoly` on $[0, \infty)^2$. -/
theorem compDiffHsBoundPoly_mono (s : ℕ) {R₁ R₁' R₂ R₂' : ℝ}
    (_hR₁ : 0 ≤ R₁) (h₁ : R₁ ≤ R₁') (_hR₂ : 0 ≤ R₂) (h₂ : R₂ ≤ R₂') :
    compDiffHsBoundPoly s R₁ R₂ ≤ compDiffHsBoundPoly s R₁' R₂' := by
  rw [compDiffHsBoundPoly_def, compDiffHsBoundPoly_def]
  have hq₁ : 1 + R₁ ^ 2 ≤ 1 + R₁' ^ 2 := by nlinarith
  have hq₂ : 1 + R₂ ^ 2 ≤ 1 + R₂' ^ 2 := by nlinarith
  refine add_le_add (by linarith) (Finset.sum_le_sum fun k _ ↦ ?_)
  have hb := bellPoly_const_nonneg s k zero_le_one; gcongr

private theorem bellPoly_diff_lpNormT_le {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k) (hks : k ≤ s)
    (c : ℝ) {u₁ u₂ : UnitAddCircle → ℝ} (hu₁ : MemPeriodicHs s u₁) (hu₂ : MemPeriodicHs s u₂) :
    let d₁ := fun y ↦ c + periodicDeriv u₁ y
    let d₂ := fun y ↦ c + periodicDeriv u₂ y
    let M := (1 + sobolevNormT (s - 1) d₁ ^ 2) + (1 + sobolevNormT (s - 1) d₂ ^ 2)
    lpNormT 2 (fun x ↦ bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) d₁ x) -
        bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) d₂ x)) ≤
      bellPoly s k (fun _ ↦ 1) * (k : ℝ) * (s : ℝ) * M ^ (k - 1) *
        hsStarNorm s (fun x ↦ u₁ x - u₂ x) := by
  intro d₁ d₂ M; set D := hsStarNorm s (fun x ↦ u₁ x - u₂ x)
  have hd₁ := memPeriodicHs_const_add_deriv (by omega) c hu₁
  have hd₂ := memPeriodicHs_const_add_deriv (by omega) c hu₂
  have hB₁ := continuous_bellPoly_periodicIteratedDeriv (by omega : s ≤ (s - 1) + 1) hk hd₁
  have hB₂ := continuous_bellPoly_periodicIteratedDeriv (by omega : s ≤ (s - 1) + 1) hk hd₂
  have hM0 : 0 ≤ M := by positivity
  have hj_m : ∀ j ∈ Finset.Icc 1 (s - k + 1),
      MemLp (fun x ↦ |periodicIteratedDeriv j (fun y ↦ u₁ y - u₂ y) x|) 2
        (volume : Measure UnitAddCircle) ∧
      lpNormT 2 (fun x ↦ |periodicIteratedDeriv j (fun y ↦ u₁ y - u₂ y) x|) ≤ D := fun j hj ↦ by
    have hjs_le : j ≤ s := by have := (Finset.mem_Icc.mp hj).2; omega
    have hm_j := (hu₁.sub hu₂).memLp_periodicIteratedDeriv hjs_le
    have heq_n : lpNormT 2 (fun x ↦ |periodicIteratedDeriv j (fun y ↦ u₁ y - u₂ y) x|) =
        sobolevSeminormT j 2 (fun y ↦ u₁ y - u₂ y) := by
      rw [sobolevSeminormT_def, lpNormT_def, lpNormT_def,
        lpNorm_fun_abs hm_j.aestronglyMeasurable 2]
    exact ⟨hm_j.abs, heq_n ▸ sobolevSeminormT_le_hsStarNorm hjs_le (hu₁.sub hu₂)⟩
  obtain ⟨hm_s, hle_s⟩ := memLp_finset_sum one_le_two (Finset.Icc 1 (s - k + 1))
    fun j hj ↦ (hj_m j hj).1
  have hsum_le : lpNormT 2 (fun x ↦ ∑ j ∈ Finset.Icc 1 (s - k + 1),
      |periodicIteratedDeriv j (fun y ↦ u₁ y - u₂ y) x|) ≤ (s : ℝ) * D := by
    refine (hle_s.trans (Finset.sum_le_sum fun j hj ↦ (hj_m j hj).2)).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s - k + 1 + 1 - 1 ≤ s))
      (hsStarNorm_nonneg s _)
  have hto := (lpNormT_le_of_forall_abs_le
    (memLp_two_unitAddCircle_of_continuous (hB₁.sub hB₂)).aestronglyMeasurable
    (hm_s.const_mul (bellLipConst s k M)) fun x ↦ by
      have hlip := abs_bellPoly_sub_bellPoly_le (l := s) (k := k) hM0
        (ξ₁ := fun j ↦ periodicIteratedDeriv (j - 1) d₁ x)
        (ξ₂ := fun j ↦ periodicIteratedDeriv (j - 1) d₂ x) fun j hj1 hjs ↦
          ⟨(periodicIteratedDeriv_le_one_add_sq_norm (by omega) (by omega) hd₁ x).trans
              (by dsimp [M]; linarith [sq_nonneg (sobolevNormT (s - 1) d₂)]),
            (periodicIteratedDeriv_le_one_add_sq_norm (by omega) (by omega) hd₂ x).trans
              (by dsimp [M]; linarith [sq_nonneg (sobolevNormT (s - 1) d₁)])⟩
      have heq_sum : ∑ j ∈ Finset.Icc 1 (s - k + 1),
            |periodicIteratedDeriv (j - 1) d₁ x - periodicIteratedDeriv (j - 1) d₂ x| =
          ∑ j ∈ Finset.Icc 1 (s - k + 1), |periodicIteratedDeriv j (fun y ↦ u₁ y - u₂ y) x| :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hmem := Finset.mem_Icc.mp hj
          have hc1 : ContDiff ℝ j (periodicLift u₁) :=
            (contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu₁).of_le
              (by exact_mod_cast (by omega : j ≤ s - 1))
          have hc2 : ContDiff ℝ j (periodicLift u₂) :=
            (contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu₂).of_le
              (by exact_mod_cast (by omega : j ≤ s - 1))
          rw [periodicIteratedDeriv_sub hc1 hc2]
          have h1 := periodicIteratedDeriv_const_add_deriv hmem.1 (by omega) c hu₁ (by omega) x
          have h2 := periodicIteratedDeriv_const_add_deriv hmem.1 (by omega) c hu₂ (by omega) x
          dsimp [d₁, d₂] at h1 h2 ⊢; rw [h1, h2]; ring_nf
      have hsn : 0 ≤ ∑ j ∈ Finset.Icc 1 (s - k + 1),
          |periodicIteratedDeriv j (fun y ↦ u₁ y - u₂ y) x| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      change |bellPoly s k _ - bellPoly s k _| ≤
        |bellLipConst s k M * (∑ j ∈ Finset.Icc 1 (s - k + 1),
          |periodicIteratedDeriv j (fun y ↦ u₁ y - u₂ y) x|)|
      rw [abs_mul, abs_of_nonneg (bellLipConst_nonneg s k M), abs_of_nonneg hsn, ← heq_sum]
      exact hlip).2
  rw [lpNormT_const_smul, abs_of_nonneg (bellLipConst_nonneg s k M)] at hto
  refine (hto.trans (mul_le_mul_of_nonneg_left hsum_le (bellLipConst_nonneg s k M))).trans_eq ?_
  rw [bellLipConst_def, max_eq_left hM0]; ring

theorem affineLift_comp_diff_bounds {s : ℕ} (hs : 2 ≤ s) {G : ℝ → ℝ}
    (hG : MemWInftyR (s + 1) G) (c : ℝ) {u₁ u₂ W₁ W₂ : UnitAddCircle → ℝ}
    (hu₁ : MemPeriodicHs s u₁) (hu₂ : MemPeriodicHs s u₂) {g₁ g₂ : ℕ → UnitAddCircle → ℝ}
    (hW₁ : ∀ r : ℝ, W₁ (r : UnitAddCircle) = G (c * r + periodicLift u₁ r))
    (hW₂ : ∀ r : ℝ, W₂ (r : UnitAddCircle) = G (c * r + periodicLift u₂ r))
    (hg₁ : ∀ (k : ℕ) (r : ℝ),
      g₁ k (r : UnitAddCircle) = iteratedDeriv k G (c * r + periodicLift u₁ r))
    (hg₂ : ∀ (k : ℕ) (r : ℝ),
      g₂ k (r : UnitAddCircle) = iteratedDeriv k G (c * r + periodicLift u₂ r)) :
    lpNormT 2 (fun x ↦ W₁ x - W₂ x) ≤ wInftySeminormR 1 G * lpNormT 2 (fun x ↦ u₁ x - u₂ x) ∧
      sobolevSeminormT s 2 (fun x ↦ W₁ x - W₂ x) ≤
        compDiffHsBoundPoly s (sobolevNormT (s - 1) (fun y ↦ c + periodicDeriv u₁ y))
          (sobolevNormT (s - 1) (fun y ↦ c + periodicDeriv u₂ y)) *
          wInftyNormR (s + 1) G * hsStarNorm s (fun x ↦ u₁ x - u₂ x) := by
  obtain ⟨hW₁_hs, hae₁⟩ :=
    memPeriodicHs_and_ae_comp_affineLift hs (hG.mono (Nat.le_succ s)) c hu₁ hW₁ hg₁
  obtain ⟨hW₂_hs, hae₂⟩ :=
    memPeriodicHs_and_ae_comp_affineLift hs (hG.mono (Nat.le_succ s)) c hu₂ hW₂ hg₂
  have hl2 : lpNormT 2 (fun x ↦ W₁ x - W₂ x) ≤
      wInftySeminormR 1 G * lpNormT 2 (fun x ↦ u₁ x - u₂ x) := by
    have hsub_u : MemLp (fun x ↦ u₁ x - u₂ x) 2 (volume : Measure UnitAddCircle) := by
      simpa using (hu₁.sub hu₂).memLp_periodicIteratedDeriv (Nat.zero_le s)
    have hle := (lpNormT_le_of_forall_abs_le
      ((continuous_of_memPeriodicHs (by omega) hW₁_hs).sub
        (continuous_of_memPeriodicHs (by omega) hW₂_hs)).aestronglyMeasurable
      (hsub_u.const_mul (wInftySeminormR 1 G)) fun x ↦ by
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
        change |W₁ (r : UnitAddCircle) - W₂ (r : UnitAddCircle)| ≤
          |wInftySeminormR 1 G * (u₁ (r : UnitAddCircle) - u₂ (r : UnitAddCircle))|
        rw [hW₁ r, hW₂ r, abs_mul, abs_of_nonneg (wInftySeminormR_nonneg 1 G)]
        simpa [iteratedDeriv_zero, add_sub_add_left_eq_sub, periodicLift_apply] using
          abs_iteratedDeriv_sub_le_wInftySeminormR (k := 0) (by omega : 1 ≤ s + 1) hG
            (c * r + periodicLift u₁ r) (c * r + periodicLift u₂ r)).2
    rwa [lpNormT_const_smul, abs_of_nonneg (wInftySeminormR_nonneg 1 G)] at hle
  refine ⟨hl2, ?_⟩
  let d₂ : UnitAddCircle → ℝ := fun y ↦ c + periodicDeriv u₂ y
  set R₁ := sobolevNormT (s - 1) (fun y ↦ c + periodicDeriv u₁ y)
  set R₂ := sobolevNormT (s - 1) d₂
  set F := wInftyNormR (s + 1) G; set D := hsStarNorm s (fun x ↦ u₁ x - u₂ x)
  have hF0 : 0 ≤ F := wInftyNormR_nonneg (s + 1) G; have hD0 : 0 ≤ D := hsStarNorm_nonneg s _
  have hd₂_hs := memPeriodicHs_const_add_deriv (by omega) c hu₂
  have hu_diff_sup : ∀ x : UnitAddCircle, |u₁ x - u₂ x| ≤ 2 * D := fun x ↦ by
    have hpt := abs_le_lpNormT_two_add_seminorm ((hu₁.sub hu₂).mono (by omega : 1 ≤ s)) x
    have h0 : lpNormT 2 (fun y ↦ u₁ y - u₂ y) ≤ D := by
      simpa using sobolevSeminormT_le_hsStarNorm (Nat.zero_le s) (hu₁.sub hu₂)
    linarith [sobolevSeminormT_le_hsStarNorm (by omega : 1 ≤ s) (hu₁.sub hu₂)]
  have hu₂_top_le : lpNormT 2 (periodicIteratedDeriv s u₂) ≤ 1 + R₂ ^ 2 := by
    have hae_eq : periodicIteratedDeriv s u₂ =ᵐ[volume] periodicIteratedDeriv (s - 1) d₂ := by
      filter_upwards [periodicIteratedDeriv_add_ae (memPeriodicHs_const (s - 1) c) (by
        simpa [periodicDeriv_def] using
          memPeriodicHs_periodicIteratedDeriv (by omega : 1 ≤ s) hu₂)] with x hx
      have hd_eq : d₂ = fun y ↦ c + periodicIteratedDeriv 1 u₂ y := by
        ext y; simp [d₂, periodicDeriv_def]
      rw [hd_eq, hx, periodicIteratedDeriv_const (by omega : 1 ≤ s - 1) c,
        periodicIteratedDeriv_periodicIteratedDeriv, Nat.sub_add_cancel (by omega : 1 ≤ s),
        zero_add]
    rw [lpNormT_congr_ae hae_eq, ← sobolevSeminormT_def]
    nlinarith [sq_nonneg (R₂ - 1), sobolevSeminormT_le_sobolevNormT (le_rfl : s - 1 ≤ s - 1) d₂]
  let B₁ : ℕ → UnitAddCircle → ℝ := fun k x ↦ if k = 1 then periodicIteratedDeriv s u₁ x
    else bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) (fun y ↦ c + periodicDeriv u₁ y) x)
  let B₂ : ℕ → UnitAddCircle → ℝ := fun k x ↦
    if k = 1 then periodicIteratedDeriv s u₂ x
    else bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) d₂ x)
  have hae_sub : periodicIteratedDeriv s (fun x ↦ W₁ x - W₂ x) =ᵐ[volume]
      fun x ↦ ∑ k ∈ Finset.Icc 1 s, (g₁ k x * B₁ k x - g₂ k x * B₂ k x) := by
    filter_upwards [periodicIteratedDeriv_sub_ae hW₁_hs hW₂_hs, hae₁, hae₂] with x hx h₁ h₂
    rw [hx, h₁, h₂, ← Finset.sum_sub_distrib]
  rw [sobolevSeminormT_def, lpNormT_congr_ae hae_sub]
  have hterm : ∀ k ∈ Finset.Icc 1 s,
      MemLp (fun x ↦ g₁ k x * B₁ k x - g₂ k x * B₂ k x) 2 (volume : Measure UnitAddCircle) ∧
        lpNormT 2 (fun x ↦ g₁ k x * B₁ k x - g₂ k x * B₂ k x) ≤
          (if k = 1 then 1 + 2 * (1 + R₂ ^ 2)
            else bellPoly s k (fun _ ↦ 1) * (k : ℝ) * (s : ℝ) *
                ((1 + R₁ ^ 2) + (1 + R₂ ^ 2)) ^ (k - 1) +
              2 * bellPoly s k (fun _ ↦ 1) * (1 + R₂ ^ 2) ^ k) * (F * D) := by
    intro k hk; obtain ⟨hk1, hks⟩ := Finset.mem_Icc.mp hk
    have hgk_lt : k < s + 1 := by omega
    have hg_cont : ∀ (g u : UnitAddCircle → ℝ), MemPeriodicHs s u →
        (∀ r : ℝ, g (r : UnitAddCircle) = iteratedDeriv k G (c * r + periodicLift u r)) →
        Continuous g := fun g u hu hg ↦ continuous_of_periodicLift (by
      have hl : periodicLift g = (iteratedDeriv k G) ∘ (fun r ↦ c * r + periodicLift u r) := by
        ext r; rw [periodicLift_apply, hg r]; rfl
      rw [hl]; exact (continuous_iteratedDeriv_of_memWInftyR hgk_lt hG).comp
        (continuous_const.mul continuous_id |>.add
          (contDiff_periodicLift_of_memPeriodicHs (by omega : 1 ≤ s) hu).continuous))
    have hg₁_top_b : lpNormT ∞ (g₁ k) ≤ F := lpNormT_top_le_of_forall_le hF0 fun x ↦ by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x; rw [hg₁ k r]
      exact (abs_iteratedDeriv_le_wInftySeminormR hgk_lt hG _).trans
        (wInftySeminormR_le_wInftyNormR (by omega : k ≤ s + 1) G)
    have hg_diff_top_b : lpNormT ∞ (fun x ↦ g₁ k x - g₂ k x) ≤ 2 * F * D :=
      lpNormT_top_le_of_forall_le (mul_nonneg (mul_nonneg zero_le_two hF0) hD0) fun x ↦ by
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x; rw [hg₁ k r, hg₂ k r]
        have hlip := abs_iteratedDeriv_sub_le_wInftySeminormR (by omega : k + 1 ≤ s + 1) hG
          (c * r + periodicLift u₁ r) (c * r + periodicLift u₂ r)
        have hsub : |(c * r + periodicLift u₁ r) - (c * r + periodicLift u₂ r)| =
            |u₁ (r : UnitAddCircle) - u₂ (r : UnitAddCircle)| := by simp [periodicLift_apply]
        rw [hsub] at hlip
        exact (hlip.trans (mul_le_mul (wInftySeminormR_le_wInftyNormR (by omega) G)
          (hu_diff_sup _) (abs_nonneg _) hF0)).trans_eq (by ring)
    rw [show (fun x ↦ g₁ k x * B₁ k x - g₂ k x * B₂ k x) =
        fun x ↦ g₁ k x * (B₁ k x - B₂ k x) + (g₁ k x - g₂ k x) * B₂ k x by ext x; ring]
    have hg₁_top := memLp_top_unitAddCircle_of_continuous (hg_cont (g₁ k) u₁ hu₁ (hg₁ k))
    have hgdiff_top := memLp_top_unitAddCircle_of_continuous
      ((hg_cont (g₁ k) u₁ hu₁ (hg₁ k)).sub (hg_cont (g₂ k) u₂ hu₂ (hg₂ k)))
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [↓reduceIte, B₁, B₂]
      have hb_d : lpNormT 2 (fun x ↦ periodicIteratedDeriv s u₁ x -
          periodicIteratedDeriv s u₂ x) ≤ D := by
        rw [← lpNormT_congr_ae (periodicIteratedDeriv_sub_ae hu₁ hu₂), ← sobolevSeminormT_def]
        exact sobolevSeminormT_le_hsStarNorm le_rfl (hu₁.sub hu₂)
      obtain ⟨hm1, hle1⟩ := memLp_mul_of_memLp_top_le zero_lt_two hF0 hg₁_top
        ((hu₁.memLp_periodicIteratedDeriv le_rfl).sub (hu₂.memLp_periodicIteratedDeriv le_rfl))
        hg₁_top_b hb_d
      obtain ⟨hm2, hle2⟩ := memLp_mul_of_memLp_top_le zero_lt_two
        (mul_nonneg (mul_nonneg zero_le_two hF0) hD0) hgdiff_top
        (hu₂.memLp_periodicIteratedDeriv le_rfl) hg_diff_top_b hu₂_top_le
      exact ⟨hm1.add hm2, ((lpNormT_add_le one_le_two hm1).trans (add_le_add hle1 hle2)).trans_eq
        (by ring)⟩
    · simp only [show k ≠ 1 by omega, ↓reduceIte, B₁, B₂]
      have hB₁_c := continuous_bellPoly_periodicIteratedDeriv (by omega : s ≤ (s - 1) + 1) hk2
        (memPeriodicHs_const_add_deriv (by omega) c hu₁)
      have hB₂_c := continuous_bellPoly_periodicIteratedDeriv (by omega : s ≤ (s - 1) + 1) hk2
        hd₂_hs
      have hB₂_b : lpNormT 2 (fun x ↦
          bellPoly s k (fun j ↦ periodicIteratedDeriv (j - 1) d₂ x)) ≤
          bellPoly s k (fun _ ↦ 1) * (1 + R₂ ^ 2) ^ k :=
        (lpNormT_two_le_lpNormT_top _ (memLp_top_unitAddCircle_of_continuous hB₂_c)).trans
          (lpNormT_top_le_of_forall_le
            (mul_nonneg (bellPoly_const_nonneg s k zero_le_one) (by positivity)) fun x ↦ by
              rw [← bellPoly_const s k (1 + R₂ ^ 2)]
              exact abs_bellPoly_le fun j hj1 hjs ↦
                periodicIteratedDeriv_le_one_add_sq_norm (by omega) (by omega) hd₂_hs x)
      obtain ⟨hm1, hle1⟩ := memLp_mul_of_memLp_top_le zero_lt_two hF0 hg₁_top
        (memLp_two_unitAddCircle_of_continuous (hB₁_c.sub hB₂_c)) hg₁_top_b
        (bellPoly_diff_lpNormT_le hs hk2 hks c hu₁ hu₂)
      obtain ⟨hm2, hle2⟩ := memLp_mul_of_memLp_top_le zero_lt_two
        (mul_nonneg (mul_nonneg zero_le_two hF0) hD0) hgdiff_top
        (memLp_two_unitAddCircle_of_continuous hB₂_c) hg_diff_top_b hB₂_b
      exact ⟨hm1.add hm2, ((lpNormT_add_le one_le_two hm1).trans (add_le_add hle1 hle2)).trans_eq
        (by ring)⟩
  have hsum := (memLp_finset_sum one_le_two (Finset.Icc 1 s) fun k hk ↦ (hterm k hk).1).2
  have hins : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  refine (hsum.trans (Finset.sum_le_sum fun k hk ↦ (hterm k hk).2)).trans_eq ?_
  rw [← Finset.sum_mul, compDiffHsBoundPoly_def, hins, Finset.sum_insert (by simp)]
  simp only [↓reduceIte]; rw [mul_assoc]; congr 2
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp [show k ≠ 1 by have := (Finset.mem_Icc.mp hk).1; omega]

/-- Nonlinear Sobolev seminorm difference estimate: for $s \ge 2$,
$f \in W^{s+1,\infty}(\mathbb{R})$, and $v_1, v_2 \in H^s(\mathbb{T})$,
$|f \circ v_1 - f \circ v_2|_{s,2} \le C_{\mathrm{P}4}(\|\partial_x v_1\|_{s-1,2},
\|\partial_x v_2\|_{s-1,2})\, \|f\|_{s+1,\infty}\, \|v_1 - v_2\|_{s,2,*}$. -/
theorem sobolevSeminormT_comp_sub_comp_le {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ}
    (hf : MemWInftyR (s + 1) f) {v₁ v₂ : UnitAddCircle → ℝ}
    (hv₁ : MemPeriodicHs s v₁) (hv₂ : MemPeriodicHs s v₂) :
    sobolevSeminormT s 2 (fun x ↦ f (v₁ x) - f (v₂ x)) ≤
      compDiffHsBoundPoly s (sobolevNormT (s - 1) (periodicDeriv v₁))
        (sobolevNormT (s - 1) (periodicDeriv v₂)) *
        wInftyNormR (s + 1) f * hsStarNorm s (fun x ↦ v₁ x - v₂ x) := by
  have hb := (affineLift_comp_diff_bounds hs hf 0 hv₁ hv₂ (W₁ := f ∘ v₁) (W₂ := f ∘ v₂)
    (g₁ := fun k x ↦ iteratedDeriv k f (v₁ x)) (g₂ := fun k x ↦ iteratedDeriv k f (v₂ x))
    (fun r ↦ by simp) (fun r ↦ by simp) (fun k r ↦ by simp) (fun k r ↦ by simp)).2
  simpa [Function.comp_apply, zero_add] using hb

/-- Nonlinear Sobolev norm difference estimate: for $s \ge 2$,
$f \in W^{s+1,\infty}(\mathbb{R})$, and $v_1, v_2 \in H^s(\mathbb{T})$,
$\|f \circ v_1 - f \circ v_2\|_{s,2,*} \le (1 + C_{\mathrm{P}4}(\|\partial_x v_1\|_{s-1,2},
\|\partial_x v_2\|_{s-1,2}))\, \|f\|_{s+1,\infty}\, \|v_1 - v_2\|_{s,2,*}$. -/
theorem hsStarNorm_comp_sub_comp_le {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ}
    (hf : MemWInftyR (s + 1) f) {v₁ v₂ : UnitAddCircle → ℝ}
    (hv₁ : MemPeriodicHs s v₁) (hv₂ : MemPeriodicHs s v₂) :
    hsStarNorm s (fun x ↦ f (v₁ x) - f (v₂ x)) ≤
      (1 + compDiffHsBoundPoly s (sobolevNormT (s - 1) (periodicDeriv v₁))
        (sobolevNormT (s - 1) (periodicDeriv v₂))) *
        wInftyNormR (s + 1) f * hsStarNorm s (fun x ↦ v₁ x - v₂ x) := by
  have hl2 := lpNormT_comp_sub_comp_le (by omega : 1 ≤ s + 1) hf hv₁ hv₂
  have hsemi := sobolevSeminormT_comp_sub_comp_le hs hf hv₁ hv₂
  have hv_l2_le : lpNormT 2 (fun x ↦ v₁ x - v₂ x) ≤ hsStarNorm s (fun x ↦ v₁ x - v₂ x) := by
    simpa using sobolevSeminormT_le_hsStarNorm (Nat.zero_le s) (hv₁.sub hv₂)
  have hl2' : lpNormT 2 (fun x ↦ f (v₁ x) - f (v₂ x)) ≤
      wInftyNormR (s + 1) f * hsStarNorm s (fun x ↦ v₁ x - v₂ x) :=
    hl2.trans (mul_le_mul (wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ s + 1) f)
      hv_l2_le (lpNormT_nonneg _ _) (wInftyNormR_nonneg _ _))
  have hsum_sq := hsStarNorm_le_sum s (fun x ↦ f (v₁ x) - f (v₂ x))
  linarith

end Papers.arxiv_2508_03455
