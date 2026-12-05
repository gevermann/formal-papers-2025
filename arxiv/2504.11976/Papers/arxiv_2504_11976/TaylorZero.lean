module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976,
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.StochasticMesh

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Multivariate Taylor Polynomial at Zero and Symmetric-Cube Grid Helpers (`arXiv:2504.11976`)

Reusable infrastructure for the Siegel–O'Brien `P_3` rules (`SiegelOBrienRules`,
`SiegelOBrien3DRules`) and uniform cubical partitions of $[0, 1]^d$, proved under standard Lean
axioms:

1. **Multivariate Taylor polynomial and remainder at zero (`taylorMvPolyZero`)**:
   `totalDegree_taylorMvPolyZero_le`, `evalMvPoly_taylorMvPolyZero`,
   `evalMvPoly_taylorMvPolyZero_zero`, `abs_sub_evalMvPoly_taylorMvPolyZero_le`, and
   `symmCube_taylor_err_split`.
2. **Symmetric-cube geometry and uniform $m^d$ cubical mesh elements**:
   `zero_mem_symmCube`, `interior_symmCube_nonempty`, `uniqueDiffOn_symmCube`,
   `unitGridElem`, `unitGridElem_toMap`, `unitGridElem_det`, `unitGridElem_condNumber_le_one`,
   `unitGridElem_region`, `unitGridElem_diam_le`, `unitGridElem_vol_toReal`,
   `unitInterval_subinterval_exists`, and `unitInterval_subinterval_overlap`.
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators Topology ContDiff

local notation "E^" d:70 => EuclideanSpace ℝ (Fin d)

/-! ### 1. Multivariate Taylor Polynomial and Remainder at Zero -/

private lemma smul_mem_of_convex_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (h0 : (0 : E) ∈ S) {y : E} (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • y ∈ S :=
  (show (1 - t) • (0 : E) + t • y = t • y by simp) ▸
    hS h0 hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma continuousMultilinearMap_apply_const_eq_sum_single {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) (z : E^d) :
    L (fun _ ↦ z) = ∑ w : Fin k → Fin d, (∏ r : Fin k, z (w r)) *
      L (fun r ↦ EuclideanSpace.single (w r) 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hz : (fun _ : Fin k ↦ z) = fun _ ↦ ∑ j : Fin d, z j • EuclideanSpace.single j (1 : ℝ) :=
    funext fun _ ↦ by
      ext j; simpa [b] using congrFun (congrArg WithLp.ofLp ((b.sum_repr z).symm)) j
  conv_lhs => rw [hz, L.map_sum]; simp only [L.map_smul_univ, smul_eq_mul]

private noncomputable def multilinearMvPolyZero {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ w : Fin k → Fin d, MvPolynomial.C (L (fun r ↦ EuclideanSpace.single (w r) 1)) *
    ∏ r : Fin k, MvPolynomial.X (w r)

private lemma evalMvPoly_multilinearMvPolyZero {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) (y : E^d) :
    Quadrature.evalMvPoly (multilinearMvPolyZero L) y = L (fun _ ↦ y) := by
  rw [multilinearMvPolyZero, Quadrature.evalMvPoly_def, map_sum,
    continuousMultilinearMap_apply_const_eq_sum_single]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]; exact mul_comm _ _

private lemma totalDegree_multilinearMvPolyZero_le {d k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E^d) ℝ) :
    (multilinearMvPolyZero L).totalDegree ≤ k := by
  rw [multilinearMvPolyZero]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have h1 : ∑ r : Fin k, (MvPolynomial.X (w r) : MvPolynomial (Fin d) ℝ).totalDegree ≤
      ∑ _ : Fin k, 1 := Finset.sum_le_sum fun r _ ↦ (MvPolynomial.totalDegree_X (w r)).le
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (h1.trans_eq (by simp))

/-- Order-`p` multivariate Taylor polynomial of `f` centered at the origin within `K`. -/
def taylorMvPolyZero {d : ℕ} (p : ℕ) (K : Set (E^d)) (f : E^d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (k.factorial : ℝ)⁻¹ •
      ∑ w : Fin k → Fin d,
        MvPolynomial.C (iteratedFDerivWithin ℝ k f K 0
          (fun r ↦ EuclideanSpace.single (w r) 1)) *
        ∏ r : Fin k, MvPolynomial.X (w r)

theorem taylorMvPolyZero_def {d : ℕ} (p : ℕ) (K : Set (E^d)) (f : E^d → ℝ) :
    taylorMvPolyZero p K f =
      ∑ k ∈ Finset.range (p + 1),
        (k.factorial : ℝ)⁻¹ •
          ∑ w : Fin k → Fin d,
            MvPolynomial.C (iteratedFDerivWithin ℝ k f K 0
              (fun r ↦ EuclideanSpace.single (w r) 1)) *
            ∏ r : Fin k, MvPolynomial.X (w r) := by rfl

private lemma taylorMvPolyZero_eq_sum {d : ℕ} (p : ℕ) (K : Set (E^d)) (f : E^d → ℝ) :
    taylorMvPolyZero p K f =
      ∑ k ∈ Finset.range (p + 1),
        (k.factorial : ℝ)⁻¹ • multilinearMvPolyZero (iteratedFDerivWithin ℝ k f K 0) := rfl

/-- Evaluation of `taylorMvPolyZero p K f` at any `y : E^d`. -/
theorem evalMvPoly_taylorMvPolyZero {d : ℕ} (p : ℕ) (K : Set (E^d)) (f : E^d → ℝ) (y : E^d) :
    Quadrature.evalMvPoly (taylorMvPolyZero p K f) y =
      ∑ k ∈ Finset.range (p + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k f K 0 (fun _ ↦ y) := by
  rw [taylorMvPolyZero_eq_sum, Quadrature.evalMvPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, ← Quadrature.evalMvPoly_def,
    evalMvPoly_multilinearMvPolyZero]

/-- `taylorMvPolyZero p K f` agrees with `f` at the origin `0`. -/
@[simp, grind =] theorem evalMvPoly_taylorMvPolyZero_zero {d : ℕ} (p : ℕ) (K : Set (E^d))
    (f : E^d → ℝ) : Quadrature.evalMvPoly (taylorMvPolyZero p K f) 0 = f 0 := by
  rw [evalMvPoly_taylorMvPolyZero, Finset.sum_range_succ']
  have hzero : ∀ k ∈ Finset.range p,
      ((k + 1).factorial : ℝ)⁻¹ *
        iteratedFDerivWithin ℝ (k + 1) f K 0 (fun _ ↦ (0 : E^d)) = 0 := fun k _ ↦ by
    rw [(iteratedFDerivWithin ℝ (k + 1) f K 0).map_coord_zero 0 rfl, mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add]; simp

/-- The total degree of `taylorMvPolyZero p K f` is at most `p`. -/
theorem totalDegree_taylorMvPolyZero_le {d : ℕ} (p : ℕ) (K : Set (E^d)) (f : E^d → ℝ) :
    (taylorMvPolyZero p K f).totalDegree ≤ p := by
  rw [taylorMvPolyZero_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((totalDegree_multilinearMvPolyZero_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

private lemma hasDerivWithinAt_iteratedFDerivWithin_segment_zero {d : ℕ} {K : Set (E^d)}
    (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {n k : ℕ} {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f K) (hk : k ≤ n) (h0 : (0 : E^d) ∈ K) {y : E^d} (hy : y ∈ K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ ↦ iteratedFDerivWithin ℝ k f K (s • y) (fun _ ↦ y))
      (iteratedFDerivWithin ℝ (k + 1) f K (t • y) (fun _ ↦ y)) (Set.Icc 0 1) t := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ s • y) (Set.Icc 0 1) K :=
    fun _ hs ↦ smul_mem_of_convex_zero hconv h0 hy hs
  have hdiff := (hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_of_le hk)
    hU _ (hmaps ht)).hasFDerivWithinAt
  have hγ : HasDerivWithinAt (fun s : ℝ ↦ s • y) y (Set.Icc 0 1) t := by
    simpa using (hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).smul_const y
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E^d) ℝ
    (fun _ ↦ y)).hasFDerivAt.comp_hasFDerivWithinAt (t • y) hdiff).comp_hasDerivWithinAt
    t hγ hmaps

private lemma continuousOn_iteratedFDerivWithin_segment_zero {d : ℕ} {K : Set (E^d)}
    (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {m k : ℕ} {f : E^d → ℝ}
    (hf : ContDiffOn ℝ m f K) (hk : k ≤ m) (h0 : (0 : E^d) ∈ K) {y : E^d} (hy : y ∈ K) :
    ContinuousOn (fun s : ℝ ↦ iteratedFDerivWithin ℝ k f K (s • y) (fun _ ↦ y))
      (Set.Icc 0 1) :=
  ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) hU).comp
    (by fun_prop : Continuous fun s : ℝ ↦ s • y).continuousOn
    (fun _ hs ↦ smul_mem_of_convex_zero hconv h0 hy hs)).eval_const _

private lemma sub_evalMvPoly_taylorMvPolyZero_eq_integral {d p : ℕ} {K : Set (E^d)}
    (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f K) (h0 : (0 : E^d) ∈ K) {y : E^d} (hy : y ∈ K) :
    f y - Quadrature.evalMvPoly (taylorMvPolyZero p K f) y =
      (p.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ p * iteratedFDerivWithin ℝ (p + 1) f K (t • y) (fun _ ↦ y) := by
  suffices h : ∀ k : ℕ, ContDiffOn ℝ (k + 1 : ℕ) f K →
      f y = Quadrature.evalMvPoly (taylorMvPolyZero k K f) y + (k.factorial : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ k * iteratedFDerivWithin ℝ (k + 1) f K (t • y) (fun _ ↦ y) by
    linarith [h p hf]
  intro k; induction k with
  | zero =>
    intro hfk
    have hc0 := continuousOn_iteratedFDerivWithin_segment_zero hconv hU hfk (Nat.zero_le 1) h0 hy
    have hc1 := continuousOn_iteratedFDerivWithin_segment_zero hconv hU hfk le_rfl h0 hy
    have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt
        (fun s : ℝ ↦ iteratedFDerivWithin ℝ 0 f K (s • y) (fun _ ↦ y))
        (iteratedFDerivWithin ℝ 1 f K (t • y) (fun _ ↦ y)) (Set.Ioi t) t := fun t ht ↦
      (hasDerivWithinAt_iteratedFDerivWithin_segment_zero hconv hU hfk le_rfl h0 hy
        (Set.Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hc0 hd
      (hc1.mono (by simp)).intervalIntegrable
    rw [evalMvPoly_taylorMvPolyZero]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_mul, pow_zero, zero_add, iteratedFDerivWithin_zero_apply, zero_smul, one_smul] at hftc ⊢
    linarith
  | succ k ih =>
    intro hfk
    have hprev := ih (hfk.of_le (by exact_mod_cast Nat.le_succ (k + 1)))
    let u : ℕ → ℝ → ℝ := fun j t ↦ (j.factorial : ℝ)⁻¹ * (1 - t) ^ j
    let v : ℕ → ℝ → ℝ := fun j t ↦ iteratedFDerivWithin ℝ j f K (t • y) (fun _ ↦ y)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (u (k + 1)) (-u k t) (Set.uIcc 0 1) t := fun t _ ↦ by
      have hcoef : -((k.factorial : ℝ)⁻¹ * (1 - t) ^ k) =
          ((k + 1).factorial : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      dsimp only [u]; rw [hcoef]
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      exact ((hsub.pow (k + 1)).const_mul
        (((k + 1).factorial : ℝ)⁻¹)).hasDerivWithinAt.congr_deriv (by simp)
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (v (k + 1)) (v (k + 2) t) (Set.uIcc 0 1) t := by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦
        hasDerivWithinAt_iteratedFDerivWithin_segment_zero hconv hU hfk le_rfl h0 hy ht
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv
      ((by fun_prop : Continuous fun t ↦ -u k t).intervalIntegrable 0 1)
      (((continuousOn_iteratedFDerivWithin_segment_zero hconv hU hfk le_rfl h0 hy).mono
        (by simp)).intervalIntegrable)
    rw [(show u (k + 1) 1 * v (k + 1) 1 - u (k + 1) 0 * v (k + 1) 0 =
        -((k + 1).factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ (k + 1) f K 0 (fun _ ↦ y) by
        simp [u, v]),
      (show (∫ t in (0 : ℝ)..1, -u k t * v (k + 1) t) =
        -(k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ k * v (k + 1) t by
        rw [(show (fun t ↦ -u k t * v (k + 1) t) =
          fun t ↦ -(k.factorial : ℝ)⁻¹ * ((1 - t) ^ k * v (k + 1) t) by ext; dsimp [u]; ring),
          intervalIntegral.integral_const_mul]),
      (show (∫ t in (0 : ℝ)..1, u (k + 1) t * v (k + 2) t) =
        ((k + 1).factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (k + 1) * v (k + 2) t by
        simp_rw [u, mul_assoc, intervalIntegral.integral_const_mul])] at hibp
    rw [evalMvPoly_taylorMvPolyZero] at hprev ⊢; rw [Finset.sum_range_succ]; dsimp only [v] at hibp
    linarith

private lemma integral_one_sub_pow (p : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ p = ((p + 1 : ℕ) : ℝ)⁻¹ := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (p + 1) / ((p + 1 : ℕ) : ℝ))) ((1 - t) ^ p) t :=
    fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    refine ((hsub.pow (p + 1)).div_const ((p + 1 : ℕ) : ℝ)).neg.congr_deriv ?_
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    simp only [Nat.add_sub_cancel]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ p).intervalIntegrable 0 1)]; simp [one_div]

/-- Multivariate Taylor remainder bound at the origin on a compact convex `UniqueDiffOn` set `K`
containing `0`: $|f(y) - T_p(f)(y)| \le \frac{|f|_{C^{p+1}(K)}}{(p+1)!} \|y\|^{p+1}$. -/
theorem abs_sub_evalMvPoly_taylorMvPolyZero_le {d p : ℕ} {K : Set (E^d)}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hU : UniqueDiffOn ℝ K) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f K) (h0 : (0 : E^d) ∈ K) {y : E^d} (hy : y ∈ K) :
    |f y - Quadrature.evalMvPoly (taylorMvPolyZero p K f) y| ≤
      Quadrature.derivSupNormOn K (p + 1) f / ((p + 1).factorial : ℝ) * ‖y‖ ^ (p + 1) := by
  rw [sub_evalMvPoly_taylorMvPolyZero_eq_integral hconv hU hf h0 hy, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  let M := Quadrature.derivSupNormOn K (p + 1) f
  have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ p * iteratedFDerivWithin ℝ (p + 1) f K (t • y) (fun _ ↦ y)‖ ≤
        (1 - t) ^ p * (M * ‖y‖ ^ (p + 1)) := fun t ht ↦ by
    have ht_Icc := Set.Ioc_subset_Icc_self ht
    have hnonneg : 0 ≤ (1 - t) ^ p := pow_nonneg (sub_nonneg.mpr ht_Icc.2) p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
    refine mul_le_mul_of_nonneg_left ?_ hnonneg
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul_of_nonneg_right
      (Quadrature.norm_iteratedFDerivWithin_le_derivSupNormOn hK hU hf
        (smul_mem_of_convex_zero hconv h0 hy ht_Icc)) (pow_nonneg (norm_nonneg _) _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Filter.Eventually.of_forall hpoint)
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ p * (M * ‖y‖ ^ (p + 1))).intervalIntegrable
      0 1)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_one_sub_pow] at hint
  refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul]; ring

/-- The origin `0` belongs to `Quadrature.symmCube d`. -/
theorem zero_mem_symmCube (d : ℕ) : (0 : E^d) ∈ Quadrature.symmCube d := fun _ ↦ by
  simp [Set.mem_Icc]

/-- The interior of `Quadrature.symmCube d` contains `0` and is therefore nonempty. -/
theorem interior_symmCube_nonempty (d : ℕ) : (interior (Quadrature.symmCube d)).Nonempty := by
  let U : Set (E^d) := (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
    Set.univ.pi (fun _ : Fin d ↦ Metric.ball (0 : ℝ) (1 / 2))
  have hmem : (0 : E^d) ∈ U := fun i _ ↦ by simp [Metric.mem_ball]
  have hopen : IsOpen U := (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous
  have hsubU : U ⊆ Quadrature.symmCube d := fun x hx i ↦ by
    have hi := hx i (Set.mem_univ i)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hi; exact ⟨by linarith, by linarith⟩
  exact ⟨0, interior_mono hsubU (hopen.interior_eq.symm ▸ hmem)⟩

/-- `Quadrature.symmCube d` satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_symmCube (d : ℕ) : UniqueDiffOn ℝ (Quadrature.symmCube d) :=
  uniqueDiffOn_convex (Quadrature.convex_symmCube d) (interior_symmCube_nonempty d)

/-- Taylor-remainder error split at `0` on `Quadrature.symmCube d` for any order-`p` rule. -/
theorem symmCube_taylor_err_split {d J p : ℕ} {ξ : Quadrature.QuadratureRule d J}
    (hexact : ξ.IsExactOrder (Quadrature.symmCube d) p) {f : E^d → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (Quadrature.symmCube d)) :
    let R : E^d → ℝ := fun y ↦
      f y - Quadrature.evalMvPoly (taylorMvPolyZero p (Quadrature.symmCube d) f) y
    R 0 = 0 ∧
    (∀ y ∈ Quadrature.symmCube d, |R y| ≤
      Quadrature.derivSupNormOn (Quadrature.symmCube d) (p + 1) f /
        ((p + 1).factorial : ℝ) * ‖y‖ ^ (p + 1)) ∧
    |ξ.eval f - ∫ y in Quadrature.symmCube d, f y| ≤
      |ξ.eval R| + Quadrature.derivSupNormOn (Quadrature.symmCube d) (p + 1) f *
        ((∫ y in Quadrature.symmCube d, ‖y‖ ^ (p + 1)) / ((p + 1).factorial : ℝ)) := by
  let K := Quadrature.symmCube d
  let P := taylorMvPolyZero p K f
  let R : E^d → ℝ := fun y ↦ f y - Quadrature.evalMvPoly P y
  have hf_int : IntegrableOn f K volume :=
    hf.continuousOn.integrableOn_compact (Quadrature.isCompact_symmCube d)
  have hP_int : IntegrableOn (Quadrature.evalMvPoly P) K volume :=
    (Quadrature.continuous_evalMvPoly P).continuousOn.integrableOn_compact
      (Quadrature.isCompact_symmCube d)
  have hR_le : ∀ y ∈ K, |R y| ≤ Quadrature.derivSupNormOn K (p + 1) f /
      ((p + 1).factorial : ℝ) * ‖y‖ ^ (p + 1) := fun y hy ↦
    abs_sub_evalMvPoly_taylorMvPolyZero_le (Quadrature.isCompact_symmCube d)
      (Quadrature.convex_symmCube d) (uniqueDiffOn_symmCube d) hf (zero_mem_symmCube d) hy
  have herr : ξ.eval f - ∫ y in K, f y = ξ.eval R - ∫ y in K, R y := by
    linarith [ξ.eval_sub f (Quadrature.evalMvPoly P), integral_sub hf_int hP_int,
      hexact P (totalDegree_taylorMvPolyZero_le p K f)]
  have hpow_int : IntegrableOn (fun y : E^d ↦ ‖y‖ ^ (p + 1)) K volume :=
    (continuous_norm.pow (p + 1)).continuousOn.integrableOn_compact
      (Quadrature.isCompact_symmCube d)
  have hInt_bound : |∫ y in K, R y| ≤ Quadrature.derivSupNormOn K (p + 1) f *
      ((∫ y in K, ‖y‖ ^ (p + 1)) / ((p + 1).factorial : ℝ)) := by
    have hmono := setIntegral_mono_on (hf_int.sub hP_int).norm
      (hpow_int.const_mul
        (Quadrature.derivSupNormOn K (p + 1) f / ((p + 1).factorial : ℝ)))
      (Quadrature.measurableSet_symmCube d)
      fun y hy ↦ by rw [Real.norm_eq_abs]; exact hR_le y hy
    have hfin : |∫ y in K, R y| ≤ ∫ y in K, ‖R y‖ := norm_integral_le_integral_norm R
    refine hfin.trans (hmono.trans_eq ?_)
    rw [integral_const_mul]; ring
  exact ⟨by dsimp only [R, P]; rw [evalMvPoly_taylorMvPolyZero_zero, sub_self], hR_le,
    herr ▸ (abs_sub _ _).trans (add_le_add_right hInt_bound _)⟩

/-! ### 2. Shared Uniform $m^d$ Grid Mesh Elements on $[0, 1]^d$ -/

/-- Uniform scaling continuous linear equivalence $z \mapsto s \cdot z$ on `E^d`. -/
def scaledShiftCLE {d : ℕ} (s : ℝ) (hs : 0 < s) : E^d ≃L[ℝ] E^d :=
  ContinuousLinearEquiv.equivOfInverse
    (s • ContinuousLinearMap.id ℝ (E^d)) (s⁻¹ • ContinuousLinearMap.id ℝ (E^d))
    (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul])
    (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul])

theorem scaledShiftCLE_def {d : ℕ} (s : ℝ) (hs : 0 < s) :
    scaledShiftCLE (d := d) s hs =
      ContinuousLinearEquiv.equivOfInverse
        (s • ContinuousLinearMap.id ℝ (E^d)) (s⁻¹ • ContinuousLinearMap.id ℝ (E^d))
        (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
          inv_mul_cancel₀ hs.ne', one_smul])
        (fun _ ↦ by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
          mul_inv_cancel₀ hs.ne', one_smul]) := by rfl

theorem scaledShiftCLE_apply {d : ℕ} (s : ℝ) (hs : 0 < s) (x : E^d) :
    scaledShiftCLE (d := d) s hs x = s • x := by
  rfl

theorem scaledShiftCLE_symm_apply {d : ℕ} (s : ℝ) (hs : 0 < s) (x : E^d) :
    (scaledShiftCLE (d := d) s hs).symm x = s⁻¹ • x := by
  rfl

theorem det_scaledShiftCLE {d : ℕ} (s : ℝ) (hs : 0 < s) :
    LinearMap.det (scaledShiftCLE (d := d) s hs).toLinearMap = s ^ d := by
  rw [show ((scaledShiftCLE (d := d) s hs).toLinearMap : E^d →ₗ[ℝ] E^d) = s • LinearMap.id by
    ext x i; simp [scaledShiftCLE_apply]]
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

/-- Element `k : Fin d → Fin m` of the uniform $m^d$ cubical mesh of $[0, 1]^d$ mapped from
`Quadrature.symmCube d = [-1, 1]^d`. -/
def unitGridElem {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    Quadrature.AffineElement d :=
  let s : ℝ := 1 / (2 * (m : ℝ))
  have hs : 0 < s := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  ⟨scaledShiftCLE s hs, WithLp.toLp 2 (fun i ↦ (2 * (k i : ℝ) + 1) / (2 * (m : ℝ))),
    by rw [det_scaledShiftCLE]; exact pow_pos hs d⟩

theorem unitGridElem_def {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    unitGridElem m hm k =
      ⟨scaledShiftCLE (1 / (2 * (m : ℝ)))
          (by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity),
        WithLp.toLp 2 (fun i ↦ (2 * (k i : ℝ) + 1) / (2 * (m : ℝ))),
        by rw [det_scaledShiftCLE]; exact pow_pos (by
          have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity) d⟩ := by rfl

theorem unitGridElem_toMap {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m)
    (z : E^d) (i : Fin d) :
    (unitGridElem m hm k).toMap z i =
      (2 * (k i : ℝ) + 1) / (2 * (m : ℝ)) + (1 / (2 * (m : ℝ))) * z i := by
  simp [Quadrature.AffineElement.toMap_apply, unitGridElem, scaledShiftCLE_apply]

@[simp] theorem unitGridElem_det {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    (unitGridElem m hm k).det = (1 / (2 * (m : ℝ))) ^ d := by
  rw [Quadrature.AffineElement.det_def, unitGridElem]; dsimp; rw [det_scaledShiftCLE]

theorem unitGridElem_condNumber_le_one {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    (unitGridElem m hm k).condNumber ≤ 1 := by
  rw [Quadrature.AffineElement.condNumber_def]
  let s : ℝ := 1 / (2 * (m : ℝ))
  have hs : 0 < s := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  have h1 : ‖((unitGridElem m hm k).linear : E^d →L[ℝ] E^d)‖ ≤ s :=
    ContinuousLinearMap.opNorm_le_bound _ hs.le fun x ↦ by
      have hsm : ((unitGridElem m hm k).linear : E^d →L[ℝ] E^d) x = s • x :=
        scaledShiftCLE_apply s hs x
      rw [hsm, norm_smul, Real.norm_of_nonneg hs.le]
  have h2 : ‖((unitGridElem m hm k).linear.symm : E^d →L[ℝ] E^d)‖ ≤ s⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le) fun x ↦ by
      have hsm : ((unitGridElem m hm k).linear.symm : E^d →L[ℝ] E^d) x = s⁻¹ • x :=
        scaledShiftCLE_symm_apply s hs x
      rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  exact (mul_le_mul h1 h2 (norm_nonneg _) hs.le).trans_eq (mul_inv_cancel₀ hs.ne')

theorem unitGridElem_region {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    (unitGridElem m hm k).region (Quadrature.symmCube d) =
      {y : E^d | ∀ i : Fin d, y i ∈ Set.Icc ((k i : ℝ) / m) (((k i : ℝ) + 1) / m)} := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext y
  simp only [Quadrature.AffineElement.region_def, Set.mem_image, Quadrature.mem_symmCube_iff,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [unitGridElem_toMap]
    have hs : 0 < 1 / (2 * (m : ℝ)) := by positivity
    have hlow := mul_le_mul_of_nonneg_right (hz i).1 hs.le
    have hhi := mul_le_mul_of_nonneg_right (hz i).2 hs.le
    have hl : (k i : ℝ) / m = (2 * (k i : ℝ) + 1) / (2 * m) + (-1) * (1 / (2 * m)) := by
      field_simp [hm_r.ne']; ring
    have hr : ((k i : ℝ) + 1) / m = (2 * (k i : ℝ) + 1) / (2 * m) + 1 * (1 / (2 * m)) := by
      field_simp [hm_r.ne']; ring
    exact ⟨by linarith, by linarith⟩
  · intro hy
    refine ⟨WithLp.toLp 2 (fun i ↦ 2 * (m : ℝ) * y i - (2 * (k i : ℝ) + 1)), fun i ↦ ?_, ?_⟩
    · have h1 := (div_le_iff₀ hm_r).mp (hy i).1; have h2 := (le_div_iff₀ hm_r).mp (hy i).2
      change 2 * (m : ℝ) * y i - (2 * (k i : ℝ) + 1) ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨by linarith, by linarith⟩
    · ext i; rw [unitGridElem_toMap]
      change (2 * (k i : ℝ) + 1) / (2 * m) + (1 / (2 * m)) *
        (2 * m * y i - (2 * (k i : ℝ) + 1)) = y i
      field_simp [hm_r.ne']; ring

theorem unitGridElem_diam_le {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    Metric.diam ((unitGridElem m hm k).region (Quadrature.symmCube d)) ≤
      Real.sqrt d * (1 / (m : ℝ)) := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  rw [unitGridElem_region] at hx hy
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hterm : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := fun i ↦ by
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← sq_abs (x i - y i)]
    have hdiff : ((k i : ℝ) + 1) / m - (k i : ℝ) / m = 1 / m := by
      field_simp [hm_r.ne']; ring
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩) 2
  have hsum : ∑ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ (d : ℝ) * (1 / (m : ℝ)) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)])

theorem unitGridElem_vol_toReal {d : ℕ} (m : ℕ) (hm : 0 < m) (k : Fin d → Fin m) :
    (volume ((unitGridElem m hm k).region (Quadrature.symmCube d))).toReal =
      1 * (1 / (m : ℝ)) ^ d := by
  rw [(unitGridElem m hm k).volume_region_toReal, unitGridElem_det,
    Quadrature.volume_symmCube_toReal, one_mul, ← mul_pow]
  congr 1; field_simp [(Nat.cast_pos.mpr hm).ne']

theorem unitInterval_subinterval_exists {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin m, t ∈ Set.Icc ((k : ℝ) / m) (((k : ℝ) + 1) / m) := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases ht1 : t = 1
  · refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, ?_, ?_⟩
    · rw [ht1]; exact (div_le_one hm_r).mpr (by exact_mod_cast Nat.sub_le m 1)
    · rw [show (((m - 1 : ℕ) : ℝ) + 1) = m by exact_mod_cast Nat.sub_add_cancel hm,
        div_self hm_r.ne', ht1]
  · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    let k : ℕ := Nat.floor ((m : ℝ) * t)
    have hk_lt : k < m := (Nat.floor_lt (mul_nonneg hm_r.le ht.1)).mpr (by nlinarith)
    refine ⟨⟨k, hk_lt⟩, (div_le_iff₀ hm_r).mpr ?_, (le_div_iff₀ hm_r).mpr ?_⟩
    · rw [mul_comm]; exact Nat.floor_le (mul_nonneg hm_r.le ht.1)
    · rw [mul_comm]; exact (Nat.lt_floor_add_one _).le

theorem unitInterval_subinterval_overlap {m : ℕ} (hm : 0 < m) {k₁ k₂ : Fin m} {t : ℝ}
    (hne : k₁ ≠ k₂) (ht1 : t ∈ Set.Icc ((k₁ : ℝ) / m) (((k₁ : ℝ) + 1) / m))
    (ht2 : t ∈ Set.Icc ((k₂ : ℝ) / m) (((k₂ : ℝ) + 1) / m)) :
    t = max (k₁ : ℝ) (k₂ : ℝ) / m := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : ((k₁ : ℝ) + 1) / m ≤ (k₂ : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hm_r.le
    rw [max_eq_right (by exact_mod_cast hlt.le : (k₁ : ℝ) ≤ k₂)]
    exact le_antisymm (ht1.2.trans hle) ht2.1
  · have hle : ((k₂ : ℝ) + 1) / m ≤ (k₁ : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hm_r.le
    rw [max_eq_left (by exact_mod_cast hgt.le : (k₂ : ℝ) ≤ k₁)]
    exact le_antisymm (ht2.2.trans hle) ht1.1

end

end Papers.arxiv_2504_11976
