module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2501_13695.CompleteMonotoneExamples
public import Papers.arxiv_2501_13695.CompleteMonotonicity

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2501_13695.ConeBernsteinChoquet
import Papers.arxiv_2501_13695.MatrixTraceAndDet
import Papers.arxiv_2501_13695.WallachSufficiency
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Gindikin–Wallach Complete Monotonicity Characterization for Matrix Determinants

Formalization of the symmetric Cayley identity, block-diagonal restriction, and full
Gindikin–Wallach / Scott–Sokal Theorem 1.3 characterization in Section 4 of Constantin P. Niculescu,
*Old and New on Strongly Subadditive/Superadditive Functions* (`arXiv:2501.13695`), under standard
Lean axioms:

- `det_rpow_neg_isCompletelyMonotoneOnCone_iff`: for `0 < n`, `A ↦ (det A) ^ (-β)` is completely
  monotone on the open positive definite cone `Sym^{++}(n, ℝ)` if and only if `β` lies in the
  Wallach set `{0, 1/2, 1, …, (n - 1)/2} ∪ ((n - 1)/2, ∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.L2Operator NNReal ENNReal MeasureTheory

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev SymMat (n : ℕ) := selfAdjoint (Matrix (Fin n) (Fin n) ℝ)

/-! ### 1. Symmetric Cayley Identity and Parametric Laplace Derivatives -/

section SymmetricCayley

private def symBasisElem (m : ℕ) (i j : Fin m) : SymMat m :=
  ⟨(1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_single, Matrix.transpose_single, add_comm]⟩

private lemma symBasisElem_comm (m : ℕ) (i j : Fin m) :
    symBasisElem m j i = symBasisElem m i j := Subtype.ext (by simp [symBasisElem, add_comm])

private lemma symBasisElem_trace_mul {m : ℕ} {Y : Mat m} (hY : Y.IsHermitian) (i j : Fin m) :
    ((symBasisElem m i j : Mat m) * Y).trace = Y i j := by
  have hsingle : ∀ a b : Fin m, (Matrix.single a b (1 : ℝ) * Y).trace = Y b a := fun a b ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single a (fun _ _ hka ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hka.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
      Finset.sum_eq_single b (fun _ _ hkb ↦ by simp [hkb.symm])
        (fun hb ↦ absurd (Finset.mem_univ b) hb)]; simp
  have hsym : Y j i = Y i j := by simpa using hY.apply i j
  change (((1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))) * Y).trace = Y i j
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, hsingle, hsingle, hsym,
    smul_eq_mul]; ring

private lemma selfAdjoint_eq_sum_symBasisElem {m : ℕ} (X : SymMat m) :
    X = ∑ i : Fin m, ∑ j : Fin m, (X : Mat m) i j • symBasisElem m i j := by
  have hXh : (X : Mat m).IsHermitian := selfAdjoint.mem_iff.mp X.2
  have hsym : ∀ a b : Fin m, (X : Mat m) b a = (X : Mat m) a b :=
    fun a b ↦ by simpa using hXh.apply a b
  have hcoe_sum : ∀ (s : Finset (Fin m)) (f : Fin m → SymMat m),
      ((∑ k ∈ s, f k : SymMat m) : Mat m) = ∑ k ∈ s, (f k : Mat m) := fun s f ↦
    map_sum (AddSubgroup.subtype (SymMat m)) f s
  have hval : ((∑ i : Fin m, ∑ j : Fin m, (X : Mat m) i j • symBasisElem m i j : SymMat m) :
      Mat m) = ∑ i : Fin m, ∑ j : Fin m, (X : Mat m) i j • (symBasisElem m i j : Mat m) :=
    (hcoe_sum Finset.univ _).trans <| Finset.sum_congr rfl fun i _ ↦
      (hcoe_sum Finset.univ _).trans <| Finset.sum_congr rfl fun j _ ↦ selfAdjoint.val_smul _ _
  apply Subtype.ext; refine Eq.trans ?_ hval.symm; ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, symBasisElem, Matrix.add_apply, Matrix.single,
    Matrix.of_apply, smul_eq_mul]
  simp_rw [show ∀ i j : Fin m, (X : Mat m) i j *
      ((1 / 2 : ℝ) * ((if i = a ∧ j = b then (1 : ℝ) else 0) +
        if j = a ∧ i = b then (1 : ℝ) else 0)) =
      (1 / 2 : ℝ) * ((if i = a ∧ j = b then (X : Mat m) i j else 0) +
        (if j = a ∧ i = b then (X : Mat m) i j else 0)) from
    fun i j ↦ by split_ifs <;> ring, ← Finset.mul_sum, Finset.sum_add_distrib]
  have s1 : (∑ i : Fin m, ∑ j : Fin m, if i = a ∧ j = b then (X : Mat m) i j else 0) =
      (X : Mat m) a b := by
    rw [Finset.sum_eq_single a (fun _ _ hia ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hia])
      (fun ha ↦ absurd (Finset.mem_univ a) ha), Finset.sum_eq_single b] <;> simp +contextual
  have s2 : (∑ i : Fin m, ∑ j : Fin m, if j = a ∧ i = b then (X : Mat m) i j else 0) =
      (X : Mat m) b a := by
    rw [Finset.sum_eq_single b (fun _ _ hib ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hib])
      (fun hb ↦ absurd (Finset.mem_univ b) hb), Finset.sum_eq_single a] <;> simp +contextual
  rw [s1, s2, hsym a b]; ring

private def matOfFunctional (m : ℕ) (ℓ : SymMat m →L[ℝ] ℝ) : Mat m :=
  Matrix.of fun i j ↦ ℓ (symBasisElem m i j)

private lemma matOfFunctional_posSemidef_of_mem_dualCone {m : ℕ} {ℓ : SymMat m →L[ℝ] ℝ}
    (hℓ : ℓ ∈ dualCone (selfAdjointPosDefCone m)) : (matOfFunctional m ℓ).PosSemidef := by
  refine (posSemidefCone_self_dual (by ext i j; simp [matOfFunctional, symBasisElem_comm])).mp
    fun B hB ↦ ?_
  change B.PosSemidef at hB
  let Bs : SymMat m := ⟨B, hB.isHermitian⟩
  have h0 := nonneg_on_closure_of_mem_dualCone hℓ (x := Bs)
    (by rw [closure_selfAdjointPosDefCone_eq]; exact hB)
  have htr : ℓ Bs = (B * matOfFunctional m ℓ).trace := by
    conv_lhs => rw [selfAdjoint_eq_sum_symBasisElem Bs]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      matOfFunctional, Matrix.of_apply, symBasisElem_comm, Bs]
  rw [htr, Matrix.trace_mul_comm] at h0; exact h0

private lemma matOfFunctional_wishartQuadCLM (m : ℕ) (L : LT m) :
    matOfFunctional m (wishartQuadCLM m L) = toLowerMat L * (toLowerMat L)ᵀ := by
  ext i j; simp only [matOfFunctional, Matrix.of_apply, wishartQuadCLM_apply]
  exact symBasisElem_trace_mul (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]) i j

private def cayleyOp (m : ℕ) (f : SymMat m → ℝ) (X : SymMat m) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ m *
    iteratedFDeriv ℝ m f X (fun i ↦ symBasisElem m i (σ i))

private lemma dualCone_exp_mul_norm_pow_bound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V} (hC : IsOpen (C : Set V))
    {x₀ : V} (hx₀ : x₀ ∈ (C : Set V)) (k : ℕ) :
    ∃ r > 0, ∃ B : ℝ, ∀ y ∈ Metric.ball x₀ r, ∀ u ∈ dualCone C,
      Real.exp (-u y) * ‖u‖ ^ k ≤ B := by
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hC x₀ hx₀
  let a : ℝ := R / 8; have ha_pos : 0 < a := by positivity
  refine ⟨R / 4, by positivity, (k.factorial : ℝ) / a ^ k, fun y hy u hu ↦ ?_⟩
  have hnorm_le : ‖u‖ ≤ u x₀ / (R / 2) :=
    ContinuousLinearMap.opNorm_le_bound u (div_nonneg (hu x₀ hx₀) (by positivity)) fun w ↦ by
      by_cases hw : w = 0
      · subst hw; simp
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let t : ℝ := (R / 2) / ‖w‖; have ht_pos : 0 < t := by positivity
        have hp : x₀ + t • w ∈ Metric.ball x₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht_pos]; dsimp [t]; rw [div_mul_cancel₀ _ hw_pos.ne']; linarith
        have hm : x₀ - t • w ∈ Metric.ball x₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos ht_pos]
          dsimp [t]; rw [div_mul_cancel₀ _ hw_pos.ne']; linarith
        have h1 : 0 ≤ u x₀ + t * u w := by simpa [map_add, map_smul] using hu _ (hR_sub hp)
        have h2 : 0 ≤ u x₀ - t * u w := by simpa [map_sub, map_smul] using hu _ (hR_sub hm)
        have habs : t * |u w| ≤ u x₀ := by
          rw [← abs_of_pos ht_pos, ← abs_mul, abs_le]; exact ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs]
        calc |u w| ≤ u x₀ / t := (le_div_iff₀' ht_pos).mpr habs
          _ = u x₀ / (R / 2) * ‖w‖ := by dsimp [t]; field_simp [hw_pos.ne', hR_pos.ne']
  have hy_ineq : 0 ≤ u (x₀ + (2 : ℝ) • (y - x₀)) := hu _ <| hR_sub <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hy' : ‖y - x₀‖ < R / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    norm_num; linarith
  rw [map_add, map_smul, map_sub, smul_eq_mul] at hy_ineq
  have hau : a * ‖u‖ ≤ u y := by
    have := (le_div_iff₀' (by positivity)).mp hnorm_le; dsimp [a]
    nlinarith [norm_nonneg u]
  have hpow : (a * ‖u‖) ^ k ≤ (k.factorial : ℝ) * Real.exp (a * ‖u‖) := by
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp <|
      (Finset.single_le_sum (f := fun i : ℕ ↦ (a * ‖u‖) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (mul_nonneg ha_pos.le (norm_nonneg u)) (k + 1))
    linarith [mul_comm (Real.exp (a * ‖u‖)) (k.factorial : ℝ)]
  rw [mul_pow] at hpow
  calc Real.exp (-u y) * ‖u‖ ^ k
      ≤ Real.exp (-(a * ‖u‖)) * ‖u‖ ^ k :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = (Real.exp (-(a * ‖u‖)) * (a ^ k * ‖u‖ ^ k)) / a ^ k := by field_simp [ha_pos.ne']
    _ ≤ (Real.exp (-(a * ‖u‖)) * ((k.factorial : ℝ) * Real.exp (a * ‖u‖))) / a ^ k := by gcongr
    _ = (k.factorial : ℝ) / a ^ k := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma abs_prod_neg_eval_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (u : V →L[ℝ] ℝ) (a : Fin m → V) :
    |∏ i : Fin m, (-u (a i))| ≤ ‖u‖ ^ m * ∏ i : Fin m, ‖a i‖ := by
  rw [Finset.abs_prod]
  calc ∏ i : Fin m, |-u (a i)| ≤ ∏ i : Fin m, (‖u‖ * ‖a i‖) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ by rw [abs_neg, ← Real.norm_eq_abs]; exact u.le_opNorm _
    _ = ‖u‖ ^ m * ∏ i : Fin m, ‖a i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_exp_neg_mul_prod {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)] [OpensMeasurableSpace (V →L[ℝ] ℝ)]
    {C : ConvexCone ℝ V} (hC : IsOpen (C : Set V))
    (μ : Measure (V →L[ℝ] ℝ)) [IsFiniteMeasure μ]
    {k : ℕ} {x : V} (hx : x ∈ (C : Set V)) (v : Fin k → V) :
    Integrable (fun u : V →L[ℝ] ℝ ↦ Real.exp (-u x) * ∏ i : Fin k, (-u (v i)))
      (μ.restrict (dualCone C : Set (V →L[ℝ] ℝ))) := by
  have : IsFiniteMeasure (μ.restrict (dualCone C : Set (V →L[ℝ] ℝ))) :=
    isFiniteMeasure_restrict.mpr (measure_ne_top μ _)
  obtain ⟨r, hr, B, hB⟩ := dualCone_exp_mul_norm_pow_bound hC hx k
  refine (integrable_const (B * ∏ i : Fin k, ‖v i‖)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem (isClosed_dualCone C).measurableSet] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-u x) * |∏ i : Fin k, (-u (v i))|
      ≤ Real.exp (-u x) * (‖u‖ ^ k * ∏ i : Fin k, ‖v i‖) :=
        mul_le_mul_of_nonneg_left (abs_prod_neg_eval_le k u v) (Real.exp_nonneg _)
    _ = (Real.exp (-u x) * ‖u‖ ^ k) * ∏ i : Fin k, ‖v i‖ := by ring
    _ ≤ B * ∏ i : Fin k, ‖v i‖ := mul_le_mul_of_nonneg_right
        (hB x (Metric.mem_ball_self hr) u hu) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma iteratedFDeriv_laplaceConeTransform_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)] [OpensMeasurableSpace (V →L[ℝ] ℝ)]
    {C : ConvexCone ℝ V} (hC : IsOpen (C : Set V))
    (μ : Measure (V →L[ℝ] ℝ)) [IsFiniteMeasure μ] :
    ∀ (k : ℕ) {x : V}, x ∈ (C : Set V) → ∀ v : Fin k → V,
      iteratedFDeriv ℝ k (laplaceConeTransform C μ) x v =
        ∫ u in (dualCone C : Set (V →L[ℝ] ℝ)), Real.exp (-u x) * ∏ i : Fin k, (-u (v i)) ∂μ := by
  let ν := μ.restrict (dualCone C : Set (V →L[ℝ] ℝ))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_ne_top μ _)
  have hsmooth : ContDiffOn ℝ ∞ (laplaceConeTransform C μ) (C : Set V) :=
    (laplaceConeTransform_isCompletelyMonotoneOnClosureCone hC μ).2.2.1
  intro k; induction k with
  | zero => intro x _ v; simp [iteratedFDeriv_zero_apply, laplaceConeTransform_apply]
  | succ k ih =>
    intro x hx w
    let z : V := w 0; let v : Fin k → V := Fin.tail w
    have hdiff_k := (hsmooth.contDiffAt (hC.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        (∏ i : Fin k, ‖v i‖) fun M ↦ by simpa [Real.norm_eq_abs, mul_comm] using M.le_opNorm v
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
    have hlhs : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ k (laplaceConeTransform C μ) (x + t • z) v)
        (iteratedFDeriv ℝ (k + 1) (laplaceConeTransform C μ) x w) 0 := by
      have happ := evalCLM.hasFDerivAt.comp x hdiff_k.hasFDerivAt
      have hf0 : HasFDerivAt (⇑evalCLM ∘ iteratedFDeriv ℝ k (laplaceConeTransform C μ))
          (evalCLM.comp (fderiv ℝ (iteratedFDeriv ℝ k (laplaceConeTransform C μ)) x))
          (x + (0 : ℝ) • z) := by simpa only [zero_smul, add_zero] using happ
      have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
      have hval : (evalCLM.comp (fderiv ℝ (iteratedFDeriv ℝ k (laplaceConeTransform C μ)) x)) z =
          iteratedFDeriv ℝ (k + 1) (laplaceConeTransform C μ) x w := by
        rw [iteratedFDeriv_succ_apply_left]; rfl
      rw [hval] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨r, hr, B, hB⟩ := dualCone_exp_mul_norm_pow_bound hC hx (k + 1)
    let δ : ℝ := r / (‖z‖ + 1); have hδ : 0 < δ := by positivity
    have hball : ∀ t ∈ Metric.ball (0 : ℝ) δ, x + t • z ∈ Metric.ball x r := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have ht' : |t| < δ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have h1 : |t| * ‖z‖ ≤ |t| * (‖z‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      linarith [(lt_div_iff₀ (by positivity)).mp ht']
    have hrhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun (t : ℝ) (u : V →L[ℝ] ℝ) ↦ Real.exp (-u (x + t • z)) * ∏ i : Fin k, (-u (v i)))
      (F' := fun (t : ℝ) (u : V →L[ℝ] ℝ) ↦
        Real.exp (-u (x + t • z)) * ∏ i : Fin (k + 1), (-u (w i)))
      (Metric.ball_mem_nhds (0 : ℝ) hδ)
      (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (by simpa only [zero_smul, add_zero] using integrable_exp_neg_mul_prod hC μ hx v)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (bound := fun _ ↦ B * ∏ i : Fin (k + 1), ‖w i‖)
      (by
        filter_upwards [ae_restrict_mem (isClosed_dualCone C).measurableSet] with u hu t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-u (x + t • z)) * |∏ i : Fin (k + 1), (-u (w i))|
            ≤ Real.exp (-u (x + t • z)) * (‖u‖ ^ (k + 1) * ∏ i : Fin (k + 1), ‖w i‖) :=
              mul_le_mul_of_nonneg_left (abs_prod_neg_eval_le (k + 1) u w) (Real.exp_nonneg _)
          _ = (Real.exp (-u (x + t • z)) * ‖u‖ ^ (k + 1)) * ∏ i : Fin (k + 1), ‖w i‖ := by ring
          _ ≤ B * ∏ i : Fin (k + 1), ‖w i‖ := mul_le_mul_of_nonneg_right
              (hB (x + t • z) (hball t ht) u hu) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      (integrable_const _)
      (Eventually.of_forall fun u t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -u (x + s • z)) (-u z) t := by
          rw [show (fun s : ℝ ↦ -u (x + s • z)) = fun s ↦ -u x + s * (-u z) by
            ext s; simp [map_add, map_smul]; ring]
          simpa using ((hasDerivAt_id t).mul_const (-u z)).const_add (-u x)
        convert hlin.exp.mul_const (∏ i : Fin k, (-u (v i))) using 1
        rw [Fin.prod_univ_succ]; simp only [z, v, Fin.tail]; ring)).2
    have hev : (fun t : ℝ ↦ iteratedFDeriv ℝ k (laplaceConeTransform C μ) (x + t • z) v) =ᶠ[𝓝 0]
        fun t : ℝ ↦ ∫ u : V →L[ℝ] ℝ, Real.exp (-u (x + t • z)) * ∏ i : Fin k, (-u (v i)) ∂ν := by
      filter_upwards [(continuous_const.add
        (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (hC.mem_nhds (by simpa using hx))] with t ht; exact ih ht v
    simpa only [zero_smul, add_zero] using (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs

private lemma cayleyOp_laplaceConeTransform_eq (m : ℕ) (μ : Measure (SymMat m →L[ℝ] ℝ))
    [IsFiniteMeasure μ] {A : SymMat m} (hA : A ∈ selfAdjointPosDefCone m) :
    cayleyOp m (laplaceConeTransform (selfAdjointPosDefCone m) μ) A =
      ∫ ℓ in (dualCone (selfAdjointPosDefCone m) : Set (SymMat m →L[ℝ] ℝ)),
        (matOfFunctional m ℓ).det * Real.exp (-ℓ A) ∂μ := by
  have := finiteDimensional_selfAdjoint m
  let ν := μ.restrict (dualCone (selfAdjointPosDefCone m) : Set (SymMat m →L[ℝ] ℝ))
  have hsum_int : ∀ (s : Finset (Equiv.Perm (Fin m)))
      (F : Equiv.Perm (Fin m) → (SymMat m →L[ℝ] ℝ) → ℝ), (∀ σ ∈ s, Integrable (F σ) ν) →
      Integrable (fun ℓ ↦ ∑ σ ∈ s, F σ ℓ) ν ∧
        ∑ σ ∈ s, ∫ ℓ, F σ ℓ ∂ν = ∫ ℓ, ∑ σ ∈ s, F σ ℓ ∂ν := by
    intro s F hF; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hint, hsum⟩ := ih fun σ hσ ↦ hF σ (Finset.mem_insert_of_mem hσ)
      have ha_int := hF a (Finset.mem_insert_self a s)
      refine ⟨(ha_int.add hint).congr (Eventually.of_forall fun ℓ ↦ by simp [Finset.sum_insert ha]),
        ?_⟩
      rw [Finset.sum_insert ha, hsum, ← integral_add ha_int hint]
      exact integral_congr_ae
        (Eventually.of_forall fun ℓ ↦ by dsimp only; rw [Finset.sum_insert ha])
  unfold cayleyOp
  simp_rw [iteratedFDeriv_laplaceConeTransform_eq (isOpen_selfAdjointPosDefCone m) μ m hA,
    ← integral_const_mul]
  rw [(hsum_int Finset.univ _ fun σ _ ↦ (integrable_exp_neg_mul_prod
    (isOpen_selfAdjointPosDefCone m) μ hA (fun i ↦ symBasisElem m i (σ i))).const_mul _).2]
  refine integral_congr_ae (Eventually.of_forall fun ℓ ↦ ?_)
  dsimp only; rw [Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hneg : (-1 : ℝ) ^ m * ∏ i : Fin m, (-ℓ (symBasisElem m i (σ i))) =
      ∏ i : Fin m, ℓ (symBasisElem m (σ i) i) := by
    rw [show (-1 : ℝ) ^ m = ∏ _ : Fin m, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [symBasisElem_comm]; ring
  simp only [matOfFunctional, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  calc _ = (Equiv.Perm.sign σ : ℝ) *
          ((-1 : ℝ) ^ m * ∏ i : Fin m, (-ℓ (symBasisElem m i (σ i)))) * Real.exp (-ℓ A) := by ring
    _ = _ := by rw [hneg]

private lemma cayleyOp_one_add_det_rpow_neg_one (m : ℕ) (β : ℝ) :
    cayleyOp m (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) 1 =
      (2 : ℝ) ^ (-(m : ℝ) * (β +
        1)) * cayleyOp m (fun X : SymMat m ↦ (X : Mat m).det ^ (-β)) 1 := by
  let I₁ : SymMat m := 1
  let f : SymMat m → ℝ := fun X ↦ (X : Mat m).det ^ (-β)
  let hfun : SymMat m → ℝ := fun B ↦ f ((1 / 2 : ℝ) • I₁ + (1 / 2 : ℝ) • B)
  have h1_mem : I₁ ∈ selfAdjointPosDefCone m := mem_selfAdjointPosDefCone.mpr Matrix.PosDef.one
  have hev : (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) =ᶠ[𝓝 I₁]
      (2 : ℝ) ^ (-(m : ℝ) * β) • hfun := by
    filter_upwards [(isOpen_selfAdjointPosDefCone m).mem_nhds h1_mem] with B hB
    have hhalf_pd : (((1 / 2 : ℝ) • I₁ + (1 / 2 : ℝ) • B : SymMat m) : Mat m).PosDef := by
      simpa [I₁, smul_add] using
        (Matrix.PosDef.one.add (mem_selfAdjointPosDefCone.mp hB)).smul
          (by norm_num : (0 : ℝ) < 1 / 2)
    change (1 + (B : Mat m)).det ^ (-β) =
      (2 : ℝ) ^ (-(m : ℝ) * β) * ((((1 / 2 : ℝ) • I₁ +
        (1 / 2 : ℝ) • B : SymMat m) : Mat m).det ^ (-β))
    rw [show (1 + (B : Mat m)) =
          (2 : ℝ) • (((1 / 2 : ℝ) • I₁ + (1 / 2 : ℝ) • B : SymMat m) : Mat m)
        by simp [I₁, smul_add, smul_smul],
      Matrix.det_smul, Fintype.card_fin, Real.mul_rpow (by positivity) hhalf_pd.det_pos.le,
      ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hsum1 : (1 / 2 : ℝ) • I₁ + (1 / 2 : ℝ) • I₁ = I₁ := by rw [← add_smul]; norm_num
  have hcd_f : ContDiffAt ℝ ∞ f I₁ :=
    (contDiff_selfAdjoint_det m).contDiffAt.rpow_const_of_ne (by simp [I₁, selfAdjoint.val_one])
  have hlin_cd : ContDiffAt ℝ ∞ (fun B : SymMat m ↦ (1 / 2 : ℝ) • I₁ + (1 / 2 : ℝ) • B) I₁ :=
    contDiffAt_const.add (contDiffAt_id.const_smul (1 / 2 : ℝ))
  have hcd_f' : ContDiffAt ℝ ∞ f ((1 / 2 : ℝ) • I₁ + (1 / 2 : ℝ) • I₁) := by rwa [hsum1]
  have hf_cd : ContDiffAt ℝ ∞ hfun I₁ :=
    ContDiffAt.comp (g := f) (f := fun B : SymMat m ↦ (1 / 2 : ℝ) • I₁ + (1 / 2 : ℝ) • B)
      I₁ hcd_f' hlin_cd
  have hiter : iteratedFDeriv ℝ m (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) I₁ =
      (2 : ℝ) ^ (-(m : ℝ) * (β + 1)) • iteratedFDeriv ℝ m f I₁ := by
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds,
      iteratedFDeriv_const_smul_apply (hf_cd.of_le (by simp)),
      show iteratedFDeriv ℝ m hfun I₁ = (1 / 2 : ℝ) ^ m • iteratedFDeriv ℝ m f I₁ by
        rw [TauCeti.iteratedFDeriv_comp_const_smul_apply (fun Y ↦ f ((1 / 2 : ℝ) • I₁ + Y))
          (1 / 2 : ℝ) I₁ m, iteratedFDeriv_comp_add_left, hsum1], smul_smul]
    congr 1; rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num)]; congr 1; ring
  unfold cayleyOp
  change ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ m *
      iteratedFDeriv ℝ m (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) I₁
        (fun i ↦ symBasisElem m i (σ i)) = _
  rw [hiter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_apply, smul_eq_mul]; ring

private lemma exists_poly_iteratedFDeriv_exp_neg_mul {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} (hU : IsOpen U) {g : V → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) :
    ∃ c : ℕ → V → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ,
      (∀ j ∈ Finset.range (k + 1), ContDiffOn ℝ ∞ (c j) U) ∧
      ∀ (β : ℝ) (x : V), x ∈ U →
        iteratedFDeriv ℝ k (fun y ↦ Real.exp (-β * g y)) x =
          Real.exp (-β * g x) • ∑ j ∈ Finset.range (k + 1), β ^ j • c j x := by
  induction k with
  | zero =>
    let e0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ V) ℝ :=
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin 0) (1 : ℝ)).compContinuousLinearMap Fin.elim0
    refine ⟨fun _ _ ↦ e0, fun _ _ ↦ contDiffOn_const, fun β x _ ↦ ?_⟩
    ext v; simp [e0, ContinuousMultilinearMap.mkPiRing_apply, iteratedFDeriv_zero_apply]
  | succ k ih =>
    obtain ⟨c, hc_cd, hc_eq⟩ := ih
    let E := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ V) ℝ
    let a : ℕ → V → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ V) ℝ :=
      fun j x ↦ E.symm (fderiv ℝ (c j) x)
    let b : ℕ → V → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ V) ℝ :=
      fun j x ↦ E.symm (-(fderiv ℝ g x).smulRight (c j x))
    let c' : ℕ → V → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ V) ℝ :=
      fun j x ↦ (if j ≤ k then a j x else 0) + (if 1 ≤ j then b (j - 1) x else 0)
    have ha_cd : ∀ j ≤ k, ContDiffOn ℝ ∞ (a j) U := fun j hj ↦ E.symm.contDiff.comp_contDiffOn
      ((hc_cd j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).fderiv_of_isOpen hU (by simp))
    have hbilin : IsBoundedBilinearMap ℝ
        (fun p : (V →L[ℝ] ℝ) × ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ ↦
          p.1.smulRight p.2) :=
      { add_left := fun _ _ _ ↦ by ext; simp [add_smul]
        smul_left := fun _ _ _ ↦ by ext; simp [mul_smul]
        add_right := fun _ _ _ ↦ by ext; simp [smul_add]
        smul_right := fun r f m ↦ by
          ext v w
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
          ring
        bound := ⟨1, zero_lt_one, fun f m ↦ by
          rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
            calc ‖f.smulRight m v‖ = |f v| * ‖m‖ := by
                  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
              _ ≤ (‖f‖ * ‖v‖) * ‖m‖ := mul_le_mul_of_nonneg_right (f.le_opNorm v) (norm_nonneg m)
              _ = ‖f‖ * ‖m‖ * ‖v‖ := by ring⟩ }
    have hb_cd : ∀ j ≤ k, ContDiffOn ℝ ∞ (b j) U := fun j hj ↦ E.symm.contDiff.comp_contDiffOn <|
      (hbilin.contDiff.comp_contDiffOn
        ((hg.fderiv_of_isOpen hU (by simp)).prodMk
          (hc_cd j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))).neg
    refine ⟨c', fun j hj ↦ ?_, fun β x hx ↦ ?_⟩
    · have hj_le : j ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have h1 : ContDiffOn ℝ ∞ (fun x ↦ if j ≤ k then a j x else 0) U := by
        by_cases hjk : j ≤ k <;> simp only [hjk, ↓reduceIte]
        · exact ha_cd j hjk
        · exact contDiffOn_const
      have h2 : ContDiffOn ℝ ∞ (fun x ↦ if 1 ≤ j then b (j - 1) x else 0) U := by
        by_cases hj1 : 1 ≤ j <;> simp only [hj1, ↓reduceIte]
        · exact hb_cd (j - 1) (by omega)
        · exact contDiffOn_const
      exact h1.add h2
    · have hev : iteratedFDeriv ℝ k (fun y ↦ Real.exp (-β * g y)) =ᶠ[𝓝 x]
          (fun y ↦ Real.exp (-β * g y)) • (fun y ↦ ∑ j ∈ Finset.range (k + 1), β ^ j • c j y) := by
        filter_upwards [hU.mem_nhds hx] with y hy; exact hc_eq β y hy
      have hexp_der : HasFDerivAt (fun y ↦ Real.exp (-β * g y))
          ((Real.exp (-β * g x) * (-β)) • fderiv ℝ g x) x := by
        have hdg := ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
        have hcomp := (Real.hasDerivAt_exp (-β * g x)).hasFDerivAt.comp x (hdg.const_mul (-β))
        have heq_clm : (Real.exp (-β * g x) * (-β)) • fderiv ℝ g x =
            (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (-β * g x))).comp
              ((-β) • fderiv ℝ g x) := by ext w; simp; ring
        rw [heq_clm]; exact hcomp
      have hsum_der : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range (k + 1), β ^ j • c j y)
          (∑ j ∈ Finset.range (k + 1), β ^ j • fderiv ℝ (c j) x) x := by
        have hs := HasFDerivAt.sum fun j (hj : j ∈ Finset.range (k + 1)) ↦
          ((((hc_cd j hj).differentiableOn (by simp)).differentiableAt
            (hU.mem_nhds hx)).hasFDerivAt).const_smul (β ^ j)
        convert hs using 1; ext y; simp [Finset.sum_apply, Pi.smul_apply]
      have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ k (fun y ↦ Real.exp (-β * g y))) x =
          Real.exp (-β * g x) •
            (∑ j ∈ Finset.range (k + 1), β ^ j • fderiv ℝ (c j) x +
              ∑ j ∈ Finset.range (k + 1), β ^ (j + 1) • (-(fderiv ℝ g x).smulRight (c j x))) := by
        rw [hev.fderiv_eq, (hexp_der.smul hsum_der).fderiv]
        ext w v
        simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, sum_apply,
          neg_apply, smul_eq_mul, Finset.mul_sum]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsum_collect : ∑ j ∈ Finset.range (k + 2), β ^ j • c' j x =
          (∑ j ∈ Finset.range (k + 1), β ^ j • a j x) +
            ∑ j ∈ Finset.range (k + 1), β ^ (j + 1) • b j x := by
        simp only [c', smul_add, Finset.sum_add_distrib]; congr 1
        · rw [Finset.sum_range_succ, show (if k + 1 ≤ k then a (k + 1) x else 0) = 0 by simp,
            smul_zero, add_zero]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
        · rw [Finset.sum_range_succ',
            show (if (1 : ℕ) ≤ 0 then b (0 - 1) x else 0) = 0 by simp, smul_zero, add_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp [show 1 ≤ j + 1 from Nat.succ_le_succ (Nat.zero_le j)]
      ext v
      rw [iteratedFDeriv_succ_apply_left, hfd_eq, hsum_collect]
      have hE_symm : ∀ L : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ V) ℝ,
          E.symm L v = L (v 0) (Fin.tail v) := fun L ↦ by
        simp [E, continuousMultilinearCurryLeftEquiv_symm_apply]
      simp only [smul_apply, add_apply, sum_apply, a, b, hE_symm]

private lemma cayleyOp_det_rpow_neg_one_of_gt {m : ℕ} {β : ℝ} (hβ : ((m : ℝ) - 1) / 2 < β) :
    cayleyOp m (fun X : SymMat m ↦ (X : Mat m).det ^ (-β)) 1 =
      ∏ j : Fin m, (β - (j.val : ℝ) / 2) := by
  obtain ⟨hprob, hcompl, hlap⟩ := wishartLaplaceMeasure_rep hβ
  have : IsFiniteMeasure (wishartLaplaceMeasure m β) := inferInstance
  have h1_mem : (1 : SymMat m) ∈ selfAdjointPosDefCone m :=
    mem_selfAdjointPosDefCone.mpr Matrix.PosDef.one
  have hev : (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) =ᶠ[𝓝 (1 : _)]
      laplaceConeTransform (selfAdjointPosDefCone m) (wishartLaplaceMeasure m β) := by
    filter_upwards [(isOpen_selfAdjointPosDefCone m).mem_nhds h1_mem] with B hB
    exact hlap B (mem_selfAdjointPosDefCone.mp hB).posSemidef
  have hcay_eq : cayleyOp m (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) 1 =
      cayleyOp m (laplaceConeTransform (selfAdjointPosDefCone m) (wishartLaplaceMeasure m β)) 1 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
  rw [cayleyOp_one_add_det_rpow_neg_one, cayleyOp_laplaceConeTransform_eq m _ h1_mem,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl), wishartLaplaceMeasure_def] at hcay_eq
  have hcont_int : Continuous (fun ℓ : SymMat m →L[ℝ] ℝ ↦
      (matOfFunctional m ℓ).det * Real.exp (-ℓ 1)) := by
    have hdet_cont : Continuous (fun ℓ : SymMat m →L[ℝ] ℝ ↦ (matOfFunctional m ℓ).det) := by
      rw [show (fun ℓ : SymMat m →L[ℝ] ℝ ↦ (matOfFunctional m ℓ).det) =
          fun ℓ ↦ ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, ℓ (symBasisElem m (σ i) i) by
        ext ℓ; simp [Matrix.det_apply, matOfFunctional, Units.smul_def, zsmul_eq_mul]]
      fun_prop
    exact hdet_cont.mul
      (Real.continuous_exp.comp ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.neg))
  rw [integral_map (f := fun ℓ : SymMat m →L[ℝ] ℝ ↦ (matOfFunctional m ℓ).det * Real.exp (-ℓ 1))
      (continuous_wishartQuadCLM m).measurable.aemeasurable hcont_int.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_wishartDensity m β)
      (Eventually.of_forall fun _ ↦ by rw [wishartDensity_apply]; exact ENNReal.ofReal_lt_top)]
    at hcay_eq
  have hc := wishartConst_pos hβ
  have hpoint : ∀ L : LT m,
      (wishartDensity m β L).toReal •
          ((matOfFunctional m (wishartQuadCLM m L)).det * Real.exp (-wishartQuadCLM m L 1)) =
        (wishartConst m β)⁻¹ * (wishartDiagWeight m (β + 1) L *
          Real.exp (-(((2 : ℝ) • (1 : Mat m)) * (toLowerMat L * (toLowerMat L)ᵀ)).trace)) :=
    fun L ↦ by
      rw [wishartDensity_apply, smul_eq_mul,
        ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc.le)
        (mul_nonneg (wishartDiagWeight_nonneg m β L) (Real.exp_nonneg _))),
        matOfFunctional_wishartQuadCLM, wishartQuadCLM_apply, selfAdjoint.val_one]
      have hdetL : (toLowerMat L * (toLowerMat L)ᵀ).det =
        ∏ i : Fin m, (L ⟨(i, i), le_rfl⟩) ^ 2 := by
        have hlt : (toLowerMat L).IsLowerTriangular := fun i j hij ↦ toLowerMat_apply_of_lt L hij
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular _ hlt, ← sq,
          ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [toLowerMat_apply_of_le L le_rfl]
      have hwt : wishartDiagWeight m β L * (toLowerMat L * (toLowerMat L)ᵀ).det =
          wishartDiagWeight m (β + 1) L := by
        rw [hdetL, wishartDiagWeight_apply, wishartDiagWeight_apply, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases ht : 0 < L ⟨(i, i), le_rfl⟩
        · rw [Set.indicator_of_mem (mem_Ioi.mpr ht), Set.indicator_of_mem (mem_Ioi.mpr ht),
            ← Real.rpow_natCast (L ⟨(i, i), le_rfl⟩) 2, ← Real.rpow_add ht]
          congr 1; push_cast; ring
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
      have htr2 : (((2 : ℝ) • (1 : Mat m)) * (toLowerMat L * (toLowerMat L)ᵀ)).trace =
          ∑ p : LTIdx m, (L p) ^ 2 + ((1 : Mat m) * (toLowerMat L * (toLowerMat L)ᵀ)).trace := by
        rw [two_smul, add_mul, Matrix.trace_add, sum_sq_LT_eq_trace]
      calc _ = (wishartConst m β)⁻¹ *
            ((wishartDiagWeight m β L * (toLowerMat L * (toLowerMat L)ᵀ).det) *
              (Real.exp (-∑ p : LTIdx m, (L p) ^ 2) *
                Real.exp (-((1 : Mat m) * (toLowerMat L * (toLowerMat L)ᵀ)).trace))) := by ring
        _ = _ := by rw [hwt, ← Real.exp_add, htr2]; congr 3; ring
  simp_rw [hpoint, integral_const_mul] at hcay_eq
  rw [integral_wishart_posDef (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)),
    show (((2 : ℝ) • (1 : Mat m)).det) ^ (-(β + 1)) = (2 : ℝ) ^ (-(m : ℝ) * (β + 1)) by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]; congr 1; ring] at hcay_eq
  rw [mul_left_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne'
    (show (2 : ℝ) ^ (-(m : ℝ) * (β + 1)) *
        cayleyOp m (fun X : SymMat m ↦ (X : Mat m).det ^ (-β)) 1 =
        (2 : ℝ) ^ (-(m : ℝ) * (β + 1)) * (wishartConst m (β + 1) / wishartConst m β) by
      rw [hcay_eq]; ring),
    wishartConst_add_one_div hβ]

private lemma cayleyOp_det_rpow_neg_one (m : ℕ) (β : ℝ) :
    cayleyOp m (fun X : SymMat m ↦ (X : Mat m).det ^ (-β)) 1 =
      ∏ j : Fin m, (β - (j.val : ℝ) / 2) := by
  let g : SymMat m → ℝ := fun X ↦ Real.log (X : Mat m).det
  obtain ⟨c, _, hc_eq⟩ := exists_poly_iteratedFDeriv_exp_neg_mul (isOpen_selfAdjointPosDefCone m)
    ((contDiff_selfAdjoint_det m).contDiffOn.log
      fun X hX ↦ (mem_selfAdjointPosDefCone.mp hX).det_pos.ne') m
  let Q : Polynomial ℝ := ∑ σ : Equiv.Perm (Fin m),
    Polynomial.C ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ m) *
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (c j 1 (fun i ↦ symBasisElem m i (σ i))) * Polynomial.X ^ j
  let R : Polynomial ℝ := ∏ j : Fin m, (Polynomial.X - Polynomial.C ((j.val : ℝ) / 2))
  have h1_mem : (1 : SymMat m) ∈ selfAdjointPosDefCone m :=
    mem_selfAdjointPosDefCone.mpr Matrix.PosDef.one
  have hQ_eval : ∀ r : ℝ, Q.eval r = cayleyOp m (fun X : SymMat m ↦ (X : Mat m).det ^ (-r)) 1 :=
    fun r ↦ by
      have hev : (fun X : SymMat m ↦ (X : Mat m).det ^ (-r)) =ᶠ[𝓝 (1 : _)]
          fun X ↦ Real.exp (-r * g X) := by
        filter_upwards [(isOpen_selfAdjointPosDefCone m).mem_nhds h1_mem] with X hX
        rw [Real.rpow_def_of_pos (mem_selfAdjointPosDefCone.mp hX).det_pos]
        dsimp [g]; congr 1; ring
      have hiter_r : iteratedFDeriv ℝ m (fun X : SymMat m ↦ (X : Mat m).det ^ (-r)) 1 =
          ∑ j ∈ Finset.range (m + 1), r ^ j • c j 1 := by
        rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, hc_eq r 1 h1_mem]; simp [selfAdjoint.val_one]
      unfold cayleyOp; rw [hiter_r]; change Polynomial.evalRingHom r Q = _
      simp only [Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hR_eval : ∀ r : ℝ, R.eval r = ∏ j : Fin m, (r - (j.val : ℝ) / 2) := fun r ↦ by
    simp [R, Polynomial.eval_prod]
  have hQR : Q = R := by
    by_contra hne
    have hsub_roots : Ioi (((m : ℝ) - 1) / 2) ⊆ ((Q - R).roots.toFinset : Set ℝ) := fun r hr ↦ by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
        Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero, hQ_eval r, hR_eval r]
      exact cayleyOp_det_rpow_neg_one_of_gt hr
    exact (Set.Ioi_infinite _) (((Q - R).roots.toFinset.finite_toSet).subset hsub_roots)
  rw [← hQ_eval β, hQR, hR_eval β]

end SymmetricCayley

/-! ### 2. Block-Diagonal Embedding, Necessity, and Gindikin–Wallach Characterization -/

section Necessity

private def topLeftBlockEmb (m n : ℕ) : SymMat m →L[ℝ] SymMat n :=
  have := finiteDimensional_selfAdjoint m
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦
        ⟨Matrix.of fun i j ↦
          if hi : i.val < m then
            if hj : j.val < m then (B : Mat m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
          else 0,
        by
          have hBh : (B : Mat m).IsHermitian := selfAdjoint.mem_iff.mp B.2
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; ext i j
          simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
          by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]
          simpa using hBh.apply ⟨i.val, hi⟩ ⟨j.val, hj⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        ext i j; by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        ext i j; by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [hi, hj] }

private lemma sum_fin_lt_eq {m n : ℕ} (hmn : m ≤ n) (φ : Fin m → ℝ) :
    (∑ i : Fin n, if hi : i.val < m then φ ⟨i.val, hi⟩ else 0) = ∑ k : Fin m, φ k := by
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < m),
      (if hi : i.val < m then φ ⟨i.val, hi⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < m),
    hzero, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · exact Finset.sum_nbij'
      (fun i : Fin n ↦ if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, hm_pos⟩)
      (fun k : Fin m ↦ ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun k _ ↦ by simp [k.isLt])
      (fun i hi ↦ by ext; simp [(Finset.mem_filter.mp hi).2])
      (fun k _ ↦ by ext; simp [k.isLt]) (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])

private lemma topLeftBlockEmb_posSemidef {m n : ℕ} (hmn : m ≤ n) {B : SymMat m}
    (hB : (B : Mat m).PosSemidef) : ((topLeftBlockEmb m n B : SymMat n) : Mat n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (selfAdjoint.mem_iff.mp (topLeftBlockEmb m n B).2) fun v ↦ ?_
  let w : Fin m → ℝ := fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  have hquad : star v ⬝ᵥ (((topLeftBlockEmb m n B : SymMat n) : Mat n) *ᵥ v) =
      star w ⬝ᵥ ((B : Mat m) *ᵥ w) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, topLeftBlockEmb,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    simp_rw [show ∀ i : Fin n, v i * ∑ j : Fin n,
        (if hi : i.val < m then
          if hj : j.val < m then (B : Mat m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else 0) * v j =
        if hi : i.val < m then
          w ⟨i.val, hi⟩ * ∑ k : Fin m, (B : Mat m) ⟨i.val, hi⟩ k * w k
        else 0 from fun i ↦ by
      by_cases hi : i.val < m <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero,
        mul_zero, w]
      congr 1
      simp_rw [show ∀ j : Fin n, (if hj : j.val < m then
          (B : Mat m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * v j =
          if hj : j.val < m then (B : Mat m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ * w ⟨j.val, hj⟩ else 0 from
        fun j ↦ by by_cases hj : j.val < m <;> simp [hj, w]]
      exact sum_fin_lt_eq hmn fun k ↦ (B : Mat m) ⟨i.val, hi⟩ k * w k]
    exact sum_fin_lt_eq hmn fun i ↦ w i * ∑ k : Fin m, (B : Mat m) i k * w k
  rw [hquad]; exact hB.re_dotProduct_nonneg w

private lemma det_one_add_topLeftBlockEmb {m n : ℕ} (hmn : m ≤ n) (B : SymMat m) :
    (1 + ((topLeftBlockEmb m n B : SymMat n) : Mat n)).det = (1 + (B : Mat m)).det := by
  let M : Mat n := 1 + ((topLeftBlockEmb m n B : SymMat n) : Mat n)
  have hbt : ∀ i : Fin n, ¬ i.val < m → ∀ j : Fin n, j.val < m → M i j = 0 := fun i hi j hj ↦ by
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [M, topLeftBlockEmb, Matrix.one_apply_ne hne, hi]
  rw [show M.det = (M.toSquareBlockProp (fun i : Fin n ↦ i.val < m)).det *
      (M.toSquareBlockProp (fun i : Fin n ↦ ¬ i.val < m)).det from
    Matrix.twoBlockTriangular_det M (fun i : Fin n ↦ i.val < m) hbt]
  have hbot : M.toSquareBlockProp (fun i : Fin n ↦ ¬ i.val < m) = 1 := by
    ext i j
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply, M,
      Matrix.add_apply, topLeftBlockEmb, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, i.2, ↓reduceDIte, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show (i : Fin n) ≠ (j : Fin n) from fun h ↦ hij (Subtype.ext h)]
  let e : {i : Fin n // i.val < m} ≃ Fin m :=
    { toFun := fun i ↦ ⟨i.1.val, i.2⟩
      invFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hmn⟩, k.isLt⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ rfl }
  have htop : Matrix.reindex e e (M.toSquareBlockProp (fun i : Fin n ↦ i.val < m)) =
      1 + (B : Mat m) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlockProp_def,
      Matrix.of_apply, M, Matrix.add_apply, topLeftBlockEmb,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, e,
      Equiv.coe_fn_symm_mk, i.isLt, j.isLt, ↓reduceDIte, Matrix.one_apply]
    simp [show ((⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ : Fin n) =
        ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩) ↔ i = j from
      ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h), fun h ↦ h ▸ rfl⟩]
  rw [hbot, Matrix.det_one, mul_one, ← Matrix.det_reindex_self e, htop]

private lemma isCompletelyMonotoneOnClosureCone_one_add_block_of_cone {m n : ℕ} (hmn : m ≤ n)
    {β : ℝ} (hcm : IsCompletelyMonotoneOnCone (selfAdjointPosDefCone n)
      (fun A : SymMat n ↦ (A : Mat n).det ^ (-β))) :
    IsCompletelyMonotoneOnClosureCone (selfAdjointPosDefCone m)
      (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) := by
  let f : SymMat n → ℝ := fun A ↦ (A : Mat n).det ^ (-β)
  have hfun_eq : (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) =
      (fun X ↦ f (1 + X)) ∘ topLeftBlockEmb m n := funext fun B ↦ by
    change (1 + (B : Mat m)).det ^ (-β) =
      (1 + ((topLeftBlockEmb m n B : SymMat n) : Mat n)).det ^ (-β)
    rw [det_one_add_topLeftBlockEmb hmn B]
  have h1emb_pd : ∀ B ∈ closure (selfAdjointPosDefCone m : Set (SymMat m)),
      (1 + topLeftBlockEmb m n B) ∈ selfAdjointPosDefCone n := fun B hB ↦ by
    rw [closure_selfAdjointPosDefCone_eq] at hB
    exact mem_selfAdjointPosDefCone.mpr
      (Matrix.PosDef.one.add_posSemidef (topLeftBlockEmb_posSemidef hmn hB))
  refine ⟨hfun_eq ▸ hcm.2.1.continuousOn.comp
      (continuous_const.add (topLeftBlockEmb m n).continuous).continuousOn fun B hB ↦ h1emb_pd B hB,
    fun B hB ↦ Real.rpow_nonneg
      (Matrix.PosDef.one.add (mem_selfAdjointPosDefCone.mp hB)).det_pos.le _,
    hfun_eq ▸ hcm.2.1.comp (contDiffOn_const.add (topLeftBlockEmb m n).contDiff.contDiffOn)
      fun B hB ↦ h1emb_pd B (subset_closure hB),
    fun k hk B hB v hv ↦ ?_⟩
  have hcd_shift : ContDiffOn ℝ ∞ (fun X ↦ f (1 + X))
      ((fun X ↦ 1 + X) ⁻¹' (selfAdjointPosDefCone n : Set (SymMat n))) :=
    hcm.2.1.comp (contDiffOn_const.add contDiffOn_id) fun _ hX ↦ hX
  rw [hfun_eq, iteratedFDeriv_comp_clm_of_contDiffOn (topLeftBlockEmb m n)
      ((isOpen_selfAdjointPosDefCone n).preimage (continuous_const.add continuous_id))
      hcd_shift k (h1emb_pd B (subset_closure hB)),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  let M := iteratedFDeriv ℝ k f (1 + topLeftBlockEmb m n B)
  let w : ℝ → Fin k → SymMat n := fun t i ↦ topLeftBlockEmb m n (v i) + t • (1 : SymMat n)
  have htend : Tendsto (fun t : ℝ ↦ (-1 : ℝ) ^ k * M (w t)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℝ) ^ k * M (fun i ↦ topLeftBlockEmb m n (v i)))) :=
    tendsto_const_nhds.mul <| M.cont.continuousAt.tendsto.comp <| tendsto_pi_nhds.mpr fun i ↦ by
      simpa using ((tendsto_const_nhds.add
        (tendsto_id.smul_const (1 : SymMat n))).mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ topLeftBlockEmb m n (v i) + t • (1 : SymMat n)) (𝓝[>] (0 : ℝ)) _)
  refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ?_)
  refine hcm.2.2 k hk (1 + topLeftBlockEmb m n B) (h1emb_pd B (subset_closure hB)) (w t)
    fun i ↦ mem_selfAdjointPosDefCone.mpr ?_
  dsimp only [w]
  simpa only [AddSubgroup.coe_add, selfAdjoint.val_smul, selfAdjoint.val_one, add_comm] using
    (Matrix.PosDef.one.smul (mem_Ioi.mp ht)).add_posSemidef
      (topLeftBlockEmb_posSemidef hmn (mem_selfAdjointPosDefCone.mp (hv i)).posSemidef)

private lemma wallach_prod_nonneg_of_cm {n : ℕ} {β : ℝ}
    (hcm : IsCompletelyMonotoneOnCone (selfAdjointPosDefCone n)
      (fun A : SymMat n ↦ (A : Mat n).det ^ (-β)))
    {m : ℕ} (hmn : m ≤ n) : 0 ≤ ∏ j : Fin m, (β - (j.val : ℝ) / 2) := by
  have := finiteDimensional_selfAdjoint m
  obtain ⟨μ, ⟨hμ_fin, _, hμ_rep⟩, _⟩ :=
    (bernstein_hausdorff_widder_choquet (isOpen_selfAdjointPosDefCone m)
      (selfAdjointPosDefCone_nonempty m) _).mp
      (isCompletelyMonotoneOnClosureCone_one_add_block_of_cone hmn hcm)
  have h1_mem : (1 : SymMat m) ∈ selfAdjointPosDefCone m :=
    mem_selfAdjointPosDefCone.mpr Matrix.PosDef.one
  have hev : (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) =ᶠ[𝓝 (1 : _)]
      laplaceConeTransform (selfAdjointPosDefCone m) μ := by
    filter_upwards [(isOpen_selfAdjointPosDefCone m).mem_nhds h1_mem] with B hB
    exact hμ_rep B (subset_closure hB)
  have hcay_eq : cayleyOp m (fun B : SymMat m ↦ (1 + (B : Mat m)).det ^ (-β)) 1 =
      cayleyOp m (laplaceConeTransform (selfAdjointPosDefCone m) μ) 1 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
  rw [cayleyOp_one_add_det_rpow_neg_one, cayleyOp_det_rpow_neg_one,
    cayleyOp_laplaceConeTransform_eq m μ h1_mem] at hcay_eq
  have hrhs_nonneg : 0 ≤ ∫ ℓ in (dualCone (selfAdjointPosDefCone m) : Set (SymMat m →L[ℝ] ℝ)),
      (matOfFunctional m ℓ).det * Real.exp (-ℓ 1) ∂μ :=
    setIntegral_nonneg (isClosed_dualCone (selfAdjointPosDefCone m)).measurableSet fun ℓ hℓ ↦
      mul_nonneg (matOfFunctional_posSemidef_of_mem_dualCone hℓ).det_nonneg (Real.exp_nonneg _)
  rw [← hcay_eq] at hrhs_nonneg
  exact nonneg_of_mul_nonneg_right hrhs_nonneg (Real.rpow_pos_of_pos (by norm_num) _)

private lemma wallach_set_of_prod_nonneg {n : ℕ} (hn : 0 < n) {β : ℝ}
    (hprod : ∀ m : ℕ, m ≤ n → 0 ≤ ∏ j : Fin m, (β - (j.val : ℝ) / 2)) :
    (∃ k : ℕ, β = (k : ℝ) / 2) ∨ ((n : ℝ) - 1) / 2 ≤ β := by
  by_contra hnot; push Not at hnot; obtain ⟨hne, hlt⟩ := hnot
  have hβ_nonneg : 0 ≤ β := by simpa using hprod 1 hn
  let k : ℕ := Nat.floor (2 * β)
  have hk_le : (k : ℝ) ≤ 2 * β := Nat.floor_le (by linarith)
  have hk_lt : 2 * β < (k : ℝ) + 1 := Nat.lt_floor_add_one (2 * β)
  have hk_strict : (k : ℝ) / 2 < β := lt_of_le_of_ne (by linarith) (hne k).symm
  have hk_lt_n : k + 1 < n := by exact_mod_cast (show (k : ℝ) + 1 < (n : ℝ) by linarith)
  have hge := hprod (k + 2) hk_lt_n
  rw [Fin.prod_univ_castSucc] at hge
  have hpos_pref : 0 < ∏ j : Fin (k + 1), (β - ((j.castSucc : Fin (k + 2)).val : ℝ) / 2) :=
    Finset.prod_pos fun j _ ↦ by
      have hj : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      simp only [Fin.val_castSucc]; linarith
  have hneg_last : β - ((Fin.last (k + 1) : Fin (k + 2)).val : ℝ) / 2 < 0 := by
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; linarith
  linarith [mul_neg_of_pos_of_neg hpos_pref hneg_last]

/-- **Gindikin–Wallach / Scott–Sokal Theorem 1.3 (Section 4)**: for `0 < n` and `β : ℝ`,
`A ↦ (det A) ^ (-β)` is completely monotone on the open positive definite cone
`selfAdjointPosDefCone n` if and only if `β` belongs to the Wallach set
`{k / 2 | k : ℕ} ∪ [(n - 1) / 2, ∞)`. -/
theorem det_rpow_neg_isCompletelyMonotoneOnCone_iff {n : ℕ} (hn : 0 < n) (β : ℝ) :
    IsCompletelyMonotoneOnCone (selfAdjointPosDefCone n)
      (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ).det ^ (-β)) ↔
      (∃ k : ℕ, β = (k : ℝ) / 2) ∨ ((n : ℝ) - 1) / 2 ≤ β :=
  ⟨fun hcm ↦ wallach_set_of_prod_nonneg hn fun _ hmn ↦ wallach_prod_nonneg_of_cm hcm hmn,
    fun hβ ↦ isCompletelyMonotoneOnCone_det_rpow_neg_of_one_add
      (det_one_add_rpow_neg_isCompletelyMonotoneOnClosureCone n hβ)⟩

end Necessity

end Papers.arxiv_2501_13695
