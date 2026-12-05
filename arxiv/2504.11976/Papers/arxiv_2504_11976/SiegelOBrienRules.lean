module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976,
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2504_11976.LiteratureRules
public import Papers.arxiv_2504_11976.TaylorZero

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# 1D and 2D Siegel–O'Brien `P_3` Error Bounds and Mesh Variances (`arXiv:2504.11976`)

Formalizes the uniform $C^2$ and $C^4$ master-element error bounds and global $O(N^{-9})$ variance
for the 1D 3-point Siegel–O'Brien rule $P_3$, and the complete theory of the 2D 5-point
Siegel–O'Brien rule $P_3^{\mathrm{2D}}$ on $[-1, 1]^2$ from Section 6.1 of Jamie M. Taylor and
David Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural Networks*
(`arXiv:2504.11976`, `UnbiasedLossV9.tex:559-570`), proved under standard Lean axioms:

1. **1D Siegel–O'Brien rule $P_3$ bounds and mesh variance**:
   `p3Rule1D_master_c2_bound`, `p3Rule1D_master_error_bound`, `uniformMesh1D`, and
   `p3_1D_mesh_error_and_variance` ($O(N^{-4})$ uniform error and $O(N^{-9})$ variance).
2. **2D 5-point Siegel–O'Brien rule $P_3^{\mathrm{2D}}$**:
   `p3Rule2D`, `p3Density2D`, `p3SampleMeasure2D`, `p3Measure2D`,
   `isExactOrder_p3Rule2D_three`, `isStochasticOrder_p3Measure2D`, `isUnbiasedRule_p3Measure2D`,
   `p3Rule2D_center_weight_neg`, `p3Rule2D_master_c2_bound`, `p3Rule2D_master_c4_bound`,
   `uniformMesh2D`, and `p3_2D_mesh_error_and_variance` ($O(N^{-2})$ uniform error and
   $O(N^{-5})$ variance).
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ContDiff ENNReal

local notation "E^" d:70 => EuclideanSpace ℝ (Fin d)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. 1D `p3Rule1D` Master Error Bounds and $O(N^{-9})$ Mesh Variance -/

private lemma norm_toLp1_eq_abs (t : ℝ) : ‖WithLp.toLp 2 ![t]‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma setIntegral_symmCube1_pow_even (k : ℕ) :
    ∫ y in Quadrature.symmCube 1, ‖y‖ ^ (2 * k) = 2 / ((2 * k + 1 : ℕ) : ℝ) := by
  let e : E^1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  have hpre : Quadrature.symmCube 1 = e ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp only [Quadrature.mem_symmCube_iff, Set.mem_preimage, Set.mem_Icc, e,
      MeasurableEquiv.trans_apply, MeasurableEquiv.funUnique_apply]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  have hfun : (fun y : E^1 ↦ ‖y‖ ^ (2 * k)) = fun y ↦ (e y) ^ (2 * k) := by
    ext y
    have hnorm : ‖y‖ = |e y| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, pow_mul, sq_abs, ← pow_mul]
  rw [hpre, hfun, hmp.setIntegral_preimage_emb e.measurableEmbedding (fun t : ℝ ↦ t ^ (2 * k))
    (Set.Icc (-1) 1), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  have hodd : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [one_pow, hodd]; push_cast; ring

private lemma p3Rule1D_master_aux {p : ℕ} (hp : p ≤ 3) {C t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {f : E^1 → ℝ} (hf : ContDiffOn ℝ (p + 1) f (Quadrature.symmCube 1))
    (hC : 2 * t ^ (p + 1) / (3 * t ^ 2 * ((p + 1).factorial : ℝ)) +
      (∫ y in Quadrature.symmCube 1, ‖y‖ ^ (p + 1)) / ((p + 1).factorial : ℝ) ≤ C) :
    |(p3Rule1D t).eval f - ∫ y in Quadrature.symmCube 1, f y| ≤
      C * Quadrature.derivSupNormOn (Quadrature.symmCube 1) (p + 1) f := by
  obtain ⟨hR0, hR_le, herr⟩ := symmCube_taylor_err_split
    ((isExactOrder_p3Rule1D_three ht.1.ne').mono hp) hf
  let M := Quadrature.derivSupNormOn (Quadrature.symmCube 1) (p + 1) f
  let R : E^1 → ℝ := fun y ↦
    f y - Quadrature.evalMvPoly (taylorMvPolyZero p (Quadrature.symmCube 1) f) y
  have hpos_m : WithLp.toLp 2 ![t] ∈ Quadrature.symmCube 1 := fun i ↦ by
    fin_cases i; change t ∈ Set.Icc (-1 : ℝ) 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hneg_m : WithLp.toLp 2 ![-t] ∈ Quadrature.symmCube 1 := fun i ↦ by
    fin_cases i; change -t ∈ Set.Icc (-1 : ℝ) 1; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hR1 : |R (WithLp.toLp 2 ![t])| ≤ M / ((p + 1).factorial : ℝ) * t ^ (p + 1) := by
    simpa [norm_toLp1_eq_abs, abs_of_pos ht.1] using hR_le _ hpos_m
  have hR2 : |R (WithLp.toLp 2 ![-t])| ≤ M / ((p + 1).factorial : ℝ) * t ^ (p + 1) := by
    simpa [norm_toLp1_eq_abs, abs_neg, abs_of_pos ht.1] using hR_le _ hneg_m
  have hR0' : R 0 = 0 := hR0
  have hden : 0 < 3 * t ^ 2 := by have ht0 := ht.1; positivity
  have hQ_bound : |(p3Rule1D t).eval R| ≤
      M * (2 * t ^ (p + 1) / (3 * t ^ 2 * ((p + 1).factorial : ℝ))) := by
    rw [show (p3Rule1D t).eval R =
      (R (WithLp.toLp 2 ![t]) - 2 * R 0 + R (WithLp.toLp 2 ![-t])) / (3 * t ^ 2) + 2 * R 0 from
        p3Rule1D_eval t R, hR0']
    simp only [mul_zero, sub_zero, add_zero, abs_div, abs_of_pos hden]
    refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hR1 hR2))
      hden.le).trans_eq ?_
    ring
  refine herr.trans ((add_le_add_left hQ_bound _).trans ?_)
  have hmul : M * (2 * t ^ (p + 1) / (3 * t ^ 2 * ((p + 1).factorial : ℝ))) +
      M * ((∫ y in Quadrature.symmCube 1, ‖y‖ ^ (p + 1)) / ((p + 1).factorial : ℝ)) ≤
      M * C := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hC (Quadrature.derivSupNormOn_nonneg _ _ _)
  exact hmul.trans_eq (mul_comm _ _)

/-- Uniform $C^2([-1, 1])$ error bound for `p3Rule1D t` ($t \in (0, 1)$), cancelling the
singular $1 / (3 t^2)$ weight via the linear Taylor remainder at zero. -/
theorem p3Rule1D_master_c2_bound {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {f : E^1 → ℝ}
    (hf : ContDiffOn ℝ 2 f (Quadrature.symmCube 1)) :
    |(p3Rule1D t).eval f - ∫ y in Quadrature.symmCube 1, f y| ≤
      (2 / 3 : ℝ) * Quadrature.derivSupNormOn (Quadrature.symmCube 1) 2 f := by
  refine p3Rule1D_master_aux (by decide) ht hf ?_
  have hI : ∫ y in Quadrature.symmCube 1, ‖y‖ ^ (1 + 1) = 2 / 3 := by
    simpa using setIntegral_symmCube1_pow_even 1
  rw [hI, (show (1 + 1 : ℕ).factorial = 2 by decide)]
  have ht0 := ht.1
  have hpow : t ^ (1 + 1) = t ^ 2 := by ring
  rw [hpow]
  have h1 : 2 * t ^ 2 / (3 * t ^ 2 * 2) = 1 / 3 := by field_simp [ht0.ne']
  change 2 * t ^ 2 / (3 * t ^ 2 * 2) + (2 / 3 : ℝ) / 2 ≤ 2 / 3
  rw [h1]; norm_num

/-- Uniform $C^4([-1, 1])$ error bound for `p3Rule1D t` ($t \in (0, 1)$), matching Siegel–O'Brien's
uniform bound with explicit constant $1 / 36 + 2 / 5! = 2 / 45$. -/
theorem p3Rule1D_master_error_bound {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {f : E^1 → ℝ}
    (hf : ContDiffOn ℝ 4 f (Quadrature.symmCube 1)) :
    |(p3Rule1D t).eval f - ∫ y in Quadrature.symmCube 1, f y| ≤
      (2 / 45 : ℝ) * Quadrature.derivSupNormOn (Quadrature.symmCube 1) 4 f := by
  refine p3Rule1D_master_aux le_rfl ht hf ?_
  have hI : ∫ y in Quadrature.symmCube 1, ‖y‖ ^ (3 + 1) = 2 / 5 := by
    simpa using setIntegral_symmCube1_pow_even 2
  rw [hI, (show (3 + 1 : ℕ).factorial = 24 by decide)]
  have ht0 := ht.1
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht0, ht.2]
  have heq : 2 * t ^ 4 / (3 * t ^ 2 * 24) + (2 / 5 : ℝ) / 24 = (1 / 36 : ℝ) * t ^ 2 + 1 / 60 := by
    field_simp [ht0.ne']; ring
  change 2 * t ^ 4 / (3 * t ^ 2 * 24) + (2 / 5 : ℝ) / 24 ≤ 2 / 45
  rw [heq]; linarith

/-- Uniform `m`-subinterval partition of `[0, 1]` mapped from `Quadrature.symmCube 1 = [-1, 1]`. -/
def uniformMesh1D (m : ℕ) (hm : 0 < m) (n : Fin m) : Quadrature.AffineElement 1 :=
  unitGridElem m hm (fun _ ↦ n)

theorem uniformMesh1D_def (m : ℕ) (hm : 0 < m) (n : Fin m) :
    uniformMesh1D m hm n = unitGridElem m hm (fun _ ↦ n) := by rfl

theorem uniformMesh1D_toMap_zero (m : ℕ) (hm : 0 < m) (n : Fin m) (z : E^1) :
    (uniformMesh1D m hm n).toMap z 0 =
      (2 * (n : ℝ) + 1) / (2 * (m : ℝ)) + (1 / (2 * (m : ℝ))) * z 0 :=
  unitGridElem_toMap m hm (fun _ ↦ n) z 0

@[simp] theorem uniformMesh1D_det (m : ℕ) (hm : 0 < m) (n : Fin m) :
    (uniformMesh1D m hm n).det = 1 / (2 * (m : ℝ)) := by
  rw [uniformMesh1D_def, unitGridElem_det, pow_one]

private lemma closure_euclidIoo_eq :
    closure (Quadrature.euclidIoo 0 1) = {x : E^1 | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
  let e1 : E^1 ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hpre : Quadrature.euclidIoo 0 1 = e1 ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [Quadrature.euclidIoo_def, e1]
  rw [hpre, ← e1.preimage_closure, closure_Ioo zero_ne_one]; ext x; simp [e1]

private lemma diam_symmCube_one : Metric.diam (Quadrature.symmCube 1) = 2 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hx 0).1, (hy 0).2], by linarith [(hx 0).2, (hy 0).1]⟩
  · have hm1 : WithLp.toLp 2 ![-1] ∈ Quadrature.symmCube 1 := fun i ↦ by fin_cases i; norm_num
    have hm2 : WithLp.toLp 2 ![1] ∈ Quadrature.symmCube 1 := fun i ↦ by fin_cases i; norm_num
    have hd : dist (WithLp.toLp 2 ![-1] : E^1) (WithLp.toLp 2 ![1]) = 2 := by
      rw [dist_eq_norm, show (WithLp.toLp 2 ![-1] : E^1) - WithLp.toLp 2 ![1] =
        WithLp.toLp 2 ![-2] by ext i; fin_cases i; norm_num, norm_toLp1_eq_abs]; norm_num
    exact hd ▸ Metric.dist_le_diam_of_mem (Quadrature.isCompact_symmCube 1).isBounded hm1 hm2

private lemma ae_mem_p3Measure1D_image :
    ∀ᵐ ξ ∂p3Measure1D, ξ ∈ p3Rule1D '' Set.Ioo (0 : ℝ) 1 := by
  let S : Set (Quadrature.QuadratureRule 1 3) :=
    {ξ | (ξ.nodes 0) 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ ξ = p3Rule1D ((ξ.nodes 0) 0)}
  have hpr : Measurable (fun ξ : Quadrature.QuadratureRule 1 3 ↦ (ξ.nodes 0) 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
      (measurable_pi_apply 0)).comp Quadrature.QuadratureRule.measurable_nodes
  have hS_meas : MeasurableSet S := (measurableSet_Ioo.preimage hpr).inter
    (isClosed_diagonal.measurableSet.preimage (measurable_id.prodMk (measurable_p3Rule1D.comp hpr)))
  have hpre_S : p3Rule1D ⁻¹' S = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]; rw [p3Rule1D_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_fin_one, and_iff_left_iff_imp]
    intro _; rw [← p3Rule1D_def]
  have hae : ∀ᵐ ξ ∂p3Measure1D, ξ ∈ S := by
    rw [ae_iff, p3Measure1D_def]
    change (p3SampleMeasure1D.map p3Rule1D) Sᶜ = 0
    rw [Measure.map_apply measurable_p3Rule1D hS_meas.compl, Set.preimage_compl, hpre_S,
      p3SampleMeasure1D_def, withDensity_apply _ measurableSet_Ioo.compl,
      Measure.restrict_restrict measurableSet_Ioo.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  exact hae.mono fun ξ ⟨ht, hξ⟩ ↦ ⟨(ξ.nodes 0) 0, ht, hξ.symm⟩

/-- Global $O(N^{-4} |f|_{C^4})$ uniform error bound and $O(N^{-9} |f|_{C^4}^2)$ variance for
the 1D 3-point Siegel–O'Brien rule $P_3$ on a uniform `m`-subinterval partition of `(0, 1)`
with $N = 3 m$ total quadrature points. -/
theorem p3_1D_mesh_error_and_variance {m : ℕ} (hm : 0 < m) {f : E^1 → ℝ}
    (hf : ContDiffOn ℝ 4 f (closure (Quadrature.euclidIoo 0 1))) :
    (∀ t : Fin m → ℝ, (∀ n, t n ∈ Set.Ioo (0 : ℝ) 1) →
      |Quadrature.meshEval (uniformMesh1D m hm) (fun n ↦ p3Rule1D (t n)) f -
          ∫ x in Quadrature.euclidIoo 0 1, f x| ≤
        (27 / 80 : ℝ) * (((3 * m : ℕ) : ℝ) ^ (-4 : ℝ)) *
          Quadrature.derivSupNormOn (closure (Quadrature.euclidIoo 0 1)) 4 f) ∧
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (uniformMesh1D m hm) ξ f)
        (Quadrature.meshSampleMeasure p3Measure1D m) ≤
      (729 / 6400 : ℝ) * (((3 * m : ℕ) : ℝ) ^ (-9 : ℝ)) *
        (Quadrature.derivSupNormOn (closure (Quadrature.euclidIoo 0 1)) 4 f) ^ 2 := by
  let Ω₀ := Quadrature.symmCube 1
  let Ω := Quadrature.euclidIoo (0 : ℝ) 1
  let elems := uniformMesh1D m hm
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (isCompact_closedBall (0 : E^1) 1).isBounded.subset fun x hx ↦ by
      dsimp only [Ω] at hx; rw [Quadrature.euclidIoo_def] at hx
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hΩ_conv : Convex ℝ (closure Ω) := by
    rw [closure_euclidIoo_eq]; exact fun _ hx _ hy _ _ ha hb hab ↦ convex_Icc 0 1 hx hy ha hb hab
  have hsub : ∀ n : Fin m, (elems n).region Ω₀ ⊆ closure Ω := fun n y hy ↦ by
    dsimp only [elems] at hy; rw [uniformMesh1D_def, unitGridElem_region] at hy
    rw [closure_euclidIoo_eq]
    exact ⟨(by positivity : (0 : ℝ) ≤ (n : ℝ) / m).trans (hy 0).1,
      (hy 0).2.trans ((div_le_one hm_r).mpr (by exact_mod_cast n.isLt))⟩
  have hdisj : Pairwise fun i j : Fin m ↦
      AEDisjoint volume ((elems i).region Ω₀) ((elems j).region Ω₀) := fun i j hij ↦ by
    refine measure_mono_null (t := {WithLp.toLp 2 ![max (i : ℝ) (j : ℝ) / m]})
      (fun y ⟨hi, hj⟩ ↦ ?_) (by simp)
    dsimp only [elems] at hi hj; rw [uniformMesh1D_def, unitGridElem_region] at hi hj
    exact Set.mem_singleton_iff.mpr (by
      ext k; fin_cases k; exact unitInterval_subinterval_overlap hm hij (hi 0) (hj 0))
  have hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0 := by
    have hU : (⋃ n, (elems n).region Ω₀) = closure Ω := by
      refine Subset.antisymm (Set.iUnion_subset hsub) fun y hy ↦ ?_
      rw [closure_euclidIoo_eq] at hy
      obtain ⟨k, hk⟩ := unitInterval_subinterval_exists hm hy
      exact Set.mem_iUnion.mpr ⟨k, by
        dsimp only [elems]; rw [uniformMesh1D_def, unitGridElem_region]
        intro i; fin_cases i; exact hk⟩
    have hdiff : symmDiff Ω (closure Ω) ⊆ {WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]} := by
      intro y hy
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr subset_closure, Set.empty_union,
        closure_euclidIoo_eq] at hy
      rcases eq_or_lt_of_le hy.1.1 with h0 | h0
      · exact Set.mem_insert_iff.mpr (Or.inl (by ext i; fin_cases i; exact h0.symm))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by
          ext i; fin_cases i; exact le_antisymm hy.1.2 (not_lt.mp fun hlt ↦ hy.2 ⟨h0, hlt⟩))))
    rw [hU]; exact measure_mono_null hdiff ((Set.toFinite _).measure_zero volume)
  let h : ℝ := 1 / (m : ℝ)
  have hh : 0 < h := by positivity
  have hdiam : ∀ n : Fin m, Metric.diam ((elems n).region Ω₀) ≤ 1 * h := fun n ↦ by
    dsimp only [elems, Ω₀]; rw [uniformMesh1D_def]
    exact (unitGridElem_diam_le (d := 1) m hm (fun _ ↦ n)).trans_eq (by simp [h])
  have hvol : ∀ n : Fin m, (volume ((elems n).region Ω₀)).toReal ≤ 1 * h ^ 1 := fun n ↦ by
    dsimp only [elems]; rw [uniformMesh1D_def, unitGridElem_vol_toReal]
  have hcond : ∀ n : Fin m, (elems n).condNumber ≤ 1 := fun n ↦
    unitGridElem_condNumber_le_one m hm _
  have hNe_h : (m : ℝ) * h ^ 1 ≤ 3 := by
    rw [pow_one, show (m : ℝ) * h = 1 from mul_one_div_cancel hm_r.ne']; norm_num
  have hh_N : h ≤ 3 * ((3 * m : ℕ) : ℝ) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ)) := by
    rw [show -(1 : ℝ) / ((1 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    push_cast; dsimp [h]; field_simp [hm_r.ne']; norm_num
  have hconst1 : Quadrature.meshElementConst Ω₀ 3 (2 / 45) 1 1 1 * 3 ^ (3 + 2) = 27 / 80 := by
    rw [Quadrature.meshElementConst_def, Quadrature.volume_symmCube_toReal, diam_symmCube_one]
    norm_num
  have hconst2 :
      (Quadrature.meshElementConst Ω₀ 3 (2 / 45) 1 1 1) ^ 2 * 3 ^ (1 + 2 * 3 + 3) =
        729 / 6400 := by
    rw [Quadrature.meshElementConst_def, Quadrature.volume_symmCube_toReal, diam_symmCube_one]
    norm_num
  have hexp1 : -(((3 + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = (-4 : ℝ) := by norm_num
  have hexp2 : -1 - (((2 * 3 + 2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = (-9 : ℝ) := by norm_num
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hbound := prop_appendixB3_uniform_error_bound (p := 3) (C_M := 2 / 45)
      (ξ := fun n ↦ p3Rule1D (t n)) one_pos (by decide) hm
      (Quadrature.convex_symmCube 1) (Quadrature.isCompact_symmCube 1).isBounded
      (interior_symmCube_nonempty 1) (Quadrature.measurableSet_symmCube 1) hΩ_bdd hΩ_conv
      hsub hdisj hcov (by norm_num) hh one_pos one_pos (by norm_num) hdiam hvol hcond hNe_h hh_N
      (fun n g hg ↦ by
        rw [(Quadrature.isClosed_symmCube 1).closure_eq]
        exact p3Rule1D_master_error_bound (ht n)
          ((Quadrature.isClosed_symmCube 1).closure_eq ▸ hg)) hf
    rwa [hconst1, hexp1] at hbound
  · have hae_master : ∀ᵐ ξ ∂p3Measure1D, ∀ g : E^1 → ℝ, ContDiffOn ℝ 4 g (closure Ω₀) →
        |ξ.eval g - ∫ z in Ω₀, g z| ≤ (2 / 45 : ℝ) * Quadrature.derivSupNormOn (closure Ω₀) 4 g :=
      ae_mem_p3Measure1D_image.mono fun _ ⟨t, ht, hEq⟩ g hg ↦ by
        rw [← hEq, (Quadrature.isClosed_symmCube 1).closure_eq]
        exact p3Rule1D_master_error_bound ht ((Quadrature.isClosed_symmCube 1).closure_eq ▸ hg)
    have hvar := prop_appendixB3_variance_bound (p := 3) (C_M := 2 / 45) one_pos (by decide) hm
      isUnbiasedRule_p3Measure1D (Quadrature.convex_symmCube 1)
      (Quadrature.isCompact_symmCube 1).isBounded (interior_symmCube_nonempty 1)
      hΩ_bdd hΩ_conv hsub (by norm_num) hh one_pos one_pos (by norm_num) hdiam hvol hcond
      hNe_h hh_N hae_master hf
    rwa [hconst2, hexp2] at hvar

/-! ### 2. 2D 5-Point Siegel–O'Brien Rule $P_3^{\mathrm{2D}}$ on $[-1, 1]^2$ -/

private lemma ext_e2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_e2 (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private def rot90 : E2 ≃ₗᵢ[ℝ] E2 where
  toLinearMap :=
    { toFun := fun z ↦ WithLp.toLp 2 ![-z 1, z 0]
      map_add' := fun a b ↦ ext_e2 (by simp; ring) (by simp)
      map_smul' := fun c a ↦ ext_e2 (by simp) (by simp) }
  invFun := fun z ↦ WithLp.toLp 2 ![z 1, -z 0]
  left_inv := fun z ↦ ext_e2 (by simp) (by simp)
  right_inv := fun z ↦ ext_e2 (by simp) (by simp)
  norm_map' := fun z ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_e2, norm_sq_e2]; simp; ring

private lemma rot90_apply (z : E2) : rot90 z = WithLp.toLp 2 ![-z 1, z 0] := rfl
private lemma rot90_symm_apply (z : E2) : rot90.symm z = WithLp.toLp 2 ![z 1, -z 0] := rfl

private def prodMeasE2 : E2 ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_prodMeasE2 : MeasurePreserving prodMeasE2 volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma volume_coord_eq_zero (i : Fin 2) (c : ℝ) : volume {x : E2 | x i = c} = 0 := by
  fin_cases i
  · change volume {x : E2 | x 0 = c} = 0
    have himg : {x : E2 | x 0 = c} = prodMeasE2 ⁻¹' (({c} : Set ℝ) ×ˢ Set.univ) := by
      ext x; simp [prodMeasE2]
    rw [himg, measurePreserving_prodMeasE2.measure_preimage
      (MeasurableSet.singleton c |>.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]; simp
  · change volume {x : E2 | x 1 = c} = 0
    have himg : {x : E2 | x 1 = c} = prodMeasE2 ⁻¹' (Set.univ ×ˢ ({c} : Set ℝ)) := by
      ext x; simp [prodMeasE2]
    rw [himg, measurePreserving_prodMeasE2.measure_preimage
      (MeasurableSet.univ |>.prod (MeasurableSet.singleton c)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- The open unit square $(0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquareIoo : Set E2 := {z : E2 | z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 1}

theorem unitSquareIoo_def :
    unitSquareIoo = {z : E2 | z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_unitSquareIoo_iff {z : E2} :
    z ∈ unitSquareIoo ↔ z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

private lemma measurableSet_unitSquareIoo : MeasurableSet unitSquareIoo :=
  (measurableSet_Ioo.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj 1).continuous.measurable)

private lemma closure_unitSquareIoo_eq :
    closure unitSquareIoo = {x : E2 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} := by
  let h2 : E2 ≃ₜ ℝ × ℝ :=
    { toFun := fun x ↦ (x 0, x 1), invFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      left_inv := fun _ ↦ ext_e2 rfl rfl, right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous
      continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]) }
  have hpre : unitSquareIoo = h2 ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by ext x; rfl
  rw [hpre, ← h2.preimage_closure, closure_prod_eq, closure_Ioo zero_ne_one]; ext x; rfl

private lemma setIntegral_unitSquareIoo {g : E2 → ℝ} (hg : IntegrableOn g unitSquareIoo volume) :
    ∫ z in unitSquareIoo, g z =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, g (WithLp.toLp 2 ![x, y]) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  have hpre : prodMeasE2 ⁻¹' S = unitSquareIoo := by ext x; simp [S, prodMeasE2, unitSquareIoo]
  let G : ℝ × ℝ → ℝ := fun p ↦ g (WithLp.toLp 2 ![p.1, p.2])
  have hG_eq : ∀ z, G (prodMeasE2 z) = g z := fun z ↦ congrArg g (ext_e2 rfl rfl)
  have hG_int : IntegrableOn G S (volume.prod volume) := by
    rw [← hpre] at hg
    have hg' : IntegrableOn (G ∘ prodMeasE2) (prodMeasE2 ⁻¹' S) volume :=
      hg.congr_fun (fun z _ ↦ (hG_eq z).symm) (measurableSet_unitSquareIoo.congr (by rw [← hpre]))
    have hcomp := (measurePreserving_prodMeasE2.integrableOn_comp_preimage
      prodMeasE2.measurableEmbedding).mp hg'
    simpa [Measure.volume_eq_prod] using hcomp
  have h1 : ∫ z in unitSquareIoo, g z = ∫ p in S, G p := by
    rw [← hpre, ← measurePreserving_prodMeasE2.setIntegral_preimage_emb
      prodMeasE2.measurableEmbedding G S]
    exact setIntegral_congr_fun measurableSet_unitSquareIoo fun z _ ↦ (hG_eq z).symm
  rw [h1]; dsimp only [S] at hG_int ⊢
  rw [IntegrableOn, ← Measure.prod_restrict] at hG_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact MeasureTheory.integral_prod G hG_int

/-- The 5-point 2D Siegel–O'Brien $P_3^{\mathrm{2D}}$ rule on $[-1, 1]^2$
(`UnbiasedLossV9.tex:568`). -/
def p3Rule2D (z : E2) : Quadrature.QuadratureRule 2 5 :=
  ⟨![z, WithLp.toLp 2 ![-z 1, z 0], WithLp.toLp 2 ![z 1, -z 0], -z, 0],
    ![2 / (3 * ‖z‖ ^ 2), 2 / (3 * ‖z‖ ^ 2), 2 / (3 * ‖z‖ ^ 2), 2 / (3 * ‖z‖ ^ 2),
      4 - 8 / (3 * ‖z‖ ^ 2)]⟩

theorem p3Rule2D_def (z : E2) :
    p3Rule2D z =
      ⟨![z, WithLp.toLp 2 ![-z 1, z 0], WithLp.toLp 2 ![z 1, -z 0], -z, 0],
        ![2 / (3 * ‖z‖ ^ 2), 2 / (3 * ‖z‖ ^ 2), 2 / (3 * ‖z‖ ^ 2), 2 / (3 * ‖z‖ ^ 2),
          4 - 8 / (3 * ‖z‖ ^ 2)]⟩ := by rfl

/-- Evaluation formula for `p3Rule2D`, matching `UnbiasedLossV9.tex:568`. -/
@[simp, grind =] theorem p3Rule2D_eval (z : E2) (f : E2 → ℝ) :
    (p3Rule2D z).eval f =
      2 * (f z + f (WithLp.toLp 2 ![-z 1, z 0]) + f (WithLp.toLp 2 ![z 1, -z 0]) +
        f (-z) - 4 * f 0) / (3 * ‖z‖ ^ 2) + 4 * f 0 := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_five]; dsimp [p3Rule2D]; ring

@[fun_prop] theorem measurable_p3Rule2D : Measurable p3Rule2D := by
  refine Quadrature.QuadratureRule.measurable_mk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)
  · fin_cases j
    · exact measurable_id
    · exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
        fin_cases k
        · exact (EuclideanSpace.proj 1).continuous.measurable.neg
        · exact (EuclideanSpace.proj 0).continuous.measurable)
    · exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
        fin_cases k
        · exact (EuclideanSpace.proj 1).continuous.measurable
        · exact (EuclideanSpace.proj 0).continuous.measurable.neg)
    · exact measurable_neg
    · exact measurable_const
  · fin_cases j <;>
      first
      | exact measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 2))
      | exact measurable_const.sub
          (measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 2)))

private lemma measurableEmbedding_p3Rule2D : MeasurableEmbedding p3Rule2D := by
  let pr0 : Quadrature.QuadratureRule 2 5 → E2 := fun ξ ↦ ξ.nodes 0
  have hpr0 : Measurable pr0 := (measurable_pi_apply 0).comp
    Quadrature.QuadratureRule.measurable_nodes
  refine ⟨fun a b h ↦ by simpa [pr0, p3Rule2D] using congrArg pr0 h, measurable_p3Rule2D,
    fun s hs ↦ ?_⟩
  have heq : p3Rule2D '' s =
      ((fun ξ ↦ (p3Rule2D (pr0 ξ), ξ)) ⁻¹' Set.diagonal _) ∩ (pr0 ⁻¹' s) := by
    ext ξ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff]
    exact ⟨fun ⟨z, hz, hξ⟩ ↦ ⟨by rw [← hξ]; rfl, by rw [← hξ]; simpa [pr0, p3Rule2D] using hz⟩,
      fun ⟨h1, h2⟩ ↦ ⟨pr0 ξ, h2, h1⟩⟩
  rw [heq]
  exact (isClosed_diagonal.measurableSet.preimage
    ((measurable_p3Rule2D.comp hpr0).prodMk measurable_id)).inter (hs.preimage hpr0)

/-- The 2D Siegel–O'Brien sampling density $\mathcal{P}(z) = \frac{3}{2} \|z\|^2$ on $(0, 1)^2$. -/
def p3Density2D (z : E2) : ℝ := (3 / 2 : ℝ) * ‖z‖ ^ 2

theorem p3Density2D_def (z : E2) : p3Density2D z = (3 / 2 : ℝ) * ‖z‖ ^ 2 := by rfl

/-- The sampling probability measure on $(0, 1)^2$ with density $\frac{3}{2} \|z\|^2$. -/
def p3SampleMeasure2D : Measure E2 :=
  (volume.restrict unitSquareIoo).withDensity (fun z ↦ ENNReal.ofReal (p3Density2D z))

theorem p3SampleMeasure2D_def :
    p3SampleMeasure2D =
      (volume.restrict {z : E2 | z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 1}).withDensity
        (fun z ↦ ENNReal.ofReal (p3Density2D z)) := by rfl

private lemma integrableOn_cont_unitSquareIoo {g : E2 → ℝ} (hg : Continuous g) :
    IntegrableOn g unitSquareIoo volume := by
  have hsub : unitSquareIoo ⊆ Metric.closedBall (0 : E2) 2 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      norm_sq_e2]
    have hz0 := Set.Ioo_subset_Icc_self hz.1; have hz1 := Set.Ioo_subset_Icc_self hz.2
    nlinarith [hz0.1, hz0.2, hz1.1, hz1.2]
  exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set hsub

private lemma setIntegral_p3Density2D : ∫ z in unitSquareIoo, p3Density2D z = 1 := by
  rw [setIntegral_unitSquareIoo (integrableOn_cont_unitSquareIoo (by unfold p3Density2D; fun_prop))]
  have hinner : ∀ x : ℝ, (∫ y in Set.Ioo (0 : ℝ) 1, p3Density2D (WithLp.toLp 2 ![x, y])) =
      (3 / 2 : ℝ) * (x ^ 2 + 1 / 3) := fun x ↦ by
    rw [(show (fun y : ℝ ↦ p3Density2D (WithLp.toLp 2 ![x, y])) =
        fun y ↦ (3 / 2 : ℝ) * (x ^ 2 + y ^ 2) by ext y; simp [p3Density2D, norm_sq_e2]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, integral_pow]
    norm_num
  simp_rw [hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  norm_num

instance instIsProbabilityMeasureP3SampleMeasure2D : IsProbabilityMeasure p3SampleMeasure2D := by
  refine ⟨?_⟩
  have hint : IntegrableOn p3Density2D unitSquareIoo volume :=
    integrableOn_cont_unitSquareIoo (by unfold p3Density2D; fun_prop)
  rw [p3SampleMeasure2D, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_unitSquareIoo fun z _ ↦ by
        unfold p3Density2D; positivity),
    setIntegral_p3Density2D, ENNReal.ofReal_one]

/-- Induced probability measure `p3Measure2D` on 5-point 2D rules. -/
def p3Measure2D : Measure (Quadrature.QuadratureRule 2 5) := p3SampleMeasure2D.map p3Rule2D

theorem p3Measure2D_def : p3Measure2D = p3SampleMeasure2D.map p3Rule2D := by rfl

instance instIsProbabilityMeasureP3Measure2D : IsProbabilityMeasure p3Measure2D :=
  ⟨by rw [p3Measure2D_def, Measure.map_apply measurable_p3Rule2D MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private lemma ae_mem_p3Measure2D_image :
    ∀ᵐ ξ ∂p3Measure2D, ξ ∈ p3Rule2D '' unitSquareIoo := by
  have hmeas : MeasurableSet (p3Rule2D '' unitSquareIoo) :=
    measurableEmbedding_p3Rule2D.measurableSet_image.mpr measurableSet_unitSquareIoo
  rw [ae_iff, p3Measure2D_def]
  change (p3SampleMeasure2D.map p3Rule2D) (p3Rule2D '' unitSquareIoo)ᶜ = 0
  rw [Measure.map_apply measurable_p3Rule2D hmeas.compl]
  have hpre : p3Rule2D ⁻¹' (p3Rule2D '' unitSquareIoo)ᶜ = unitSquareIooᶜ := by
    ext z; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
    exact not_congr ⟨fun ⟨w, hw, hwz⟩ ↦ measurableEmbedding_p3Rule2D.injective hwz ▸ hw,
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  rw [hpre, p3SampleMeasure2D, withDensity_apply _ measurableSet_unitSquareIoo.compl,
    Measure.restrict_restrict measurableSet_unitSquareIoo.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma pow_mul_pow_neg_of_odd {a b : ℕ} (hodd : (a + b) % 2 = 1) (x y : ℝ) :
    (-x) ^ a * (-y) ^ b = -(x ^ a * y ^ b) := by
  rw [neg_eq_neg_one_mul x, mul_pow, neg_eq_neg_one_mul y, mul_pow, mul_mul_mul_comm, ← pow_add,
    (show (-1 : ℝ) ^ (a + b) = -1 by
      rw [← Nat.div_add_mod (a + b) 2, hodd, pow_add, pow_mul]; norm_num)]
  ring

private lemma setIntegral_symmCube2_prod_odd {a b : ℕ} (hodd : (a + b) % 2 = 1) :
    ∫ y in Quadrature.symmCube 2, (y 0) ^ a * (y 1) ^ b = 0 := by
  have hmap : Measure.map (fun y : E2 ↦ -y) volume = volume := by
    let L : E2 →ₗ[ℝ] E2 := (-1 : ℝ) • LinearMap.id
    have hdet : LinearMap.det L = 1 := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]; norm_num
    rw [(show (fun y : E2 ↦ -y) = L by ext; simp [L]),
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; norm_num), hdet]; norm_num
  have hpre : (fun y : E2 ↦ -y) ⁻¹' Quadrature.symmCube 2 = Quadrature.symmCube 2 := by
    ext; exact Quadrature.neg_mem_symmCube_iff
  have hmp : MeasurePreserving (fun y : E2 ↦ -y) (volume.restrict (Quadrature.symmCube 2))
      (volume.restrict (Quadrature.symmCube 2)) := by
    simpa [hpre] using (⟨measurable_neg, hmap⟩ : MeasurePreserving (fun y : E2 ↦ -y) volume volume)
      |>.restrict_preimage_emb (Homeomorph.neg E2).toMeasurableEquiv.measurableEmbedding
      (Quadrature.symmCube 2)
  have hneg : (∫ y in Quadrature.symmCube 2, (y 0) ^ a * (y 1) ^ b) =
      -(∫ y in Quadrature.symmCube 2, (y 0) ^ a * (y 1) ^ b) := by
    refine (hmp.integral_comp (Homeomorph.neg E2).toMeasurableEquiv.measurableEmbedding
      (fun y : E2 ↦ (y 0) ^ a * (y 1) ^ b)).symm.trans ?_
    rw [(show (fun y : E2 ↦ ((-y) 0) ^ a * ((-y) 1) ^ b) = fun y ↦ -((y 0) ^ a * (y 1) ^ b) by
      ext y; exact pow_mul_pow_neg_of_odd hodd (y 0) (y 1)), integral_neg]
  linarith

private lemma setIntegral_symmCube2_xy : ∫ y in Quadrature.symmCube 2, (y 0) * (y 1) = 0 := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hpre : prodMeasE2 ⁻¹' S = Quadrature.symmCube 2 := by
    ext y; simp only [S, prodMeasE2, Quadrature.mem_symmCube_iff, Set.mem_preimage, Set.mem_prod,
      MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  rw [← hpre, (show (fun y : E2 ↦ y 0 * y 1) = fun y ↦ (prodMeasE2 y).1 * (prodMeasE2 y).2 by
    ext y; simp [prodMeasE2]), measurePreserving_prodMeasE2.setIntegral_preimage_emb
    prodMeasE2.measurableEmbedding (fun p : ℝ × ℝ ↦ p.1 * p.2) S,
    Measure.volume_eq_prod]
  have hmul : ∫ y : ℝ × ℝ in S, y.1 * y.2 ∂(volume.prod volume) =
      (∫ x in Set.Icc (-1 : ℝ) 1, x) * (∫ y in Set.Icc (-1 : ℝ) 1, y) := by
    change ∫ p : ℝ × ℝ in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, p.1 * p.2
      ∂(volume.prod volume) = _
    rw [setIntegral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)]
  rw [hmul]
  have h1 : ∫ x in Set.Icc (-1 : ℝ) 1, x = 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
    norm_num
  rw [h1, zero_mul]

/-- For every $z \neq 0$, `p3Rule2D z` is exact of polynomial order $3$ on $[-1, 1]^2$. -/
theorem isExactOrder_p3Rule2D_three {z : E2} (hz : z ≠ 0) :
    (p3Rule2D z).IsExactOrder (Quadrature.symmCube 2) 3 := by
  intro P hP
  have hmono_int : ∀ s ∈ P.support,
      IntegrableOn (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)))
        (Quadrature.symmCube 2) volume :=
    fun _ _ ↦ (Quadrature.continuous_evalMvPoly _).continuousOn.integrableOn_compact
      (Quadrature.isCompact_symmCube 2)
  have hfun : Quadrature.evalMvPoly P = fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [Quadrature.evalMvPoly_def]; exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ _
  have hmono : ∀ s ∈ P.support,
      (p3Rule2D z).eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) =
        ∫ y in Quadrature.symmCube 2,
          Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := fun s hs ↦ by
    have hdeg : s 0 + s 1 ≤ 3 := by
      have hd1 : s.sum (fun _ e ↦ e) ≤ 3 := (Finset.le_sup hs).trans hP
      have h01 : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      exact h01 ▸ hd1
    have heval : Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) =
        fun y : E2 ↦ P.coeff s * ((y 0) ^ (s 0) * (y 1) ^ (s 1)) := by
      ext y; rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial]
      change P.coeff s * s.prod (fun n e ↦ y n ^ e) = P.coeff s * (y 0 ^ s 0 * y 1 ^ s 1)
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    rw [heval]
    have hnorm2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    rcases show (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 + s 1) % 2 = 1 ∨ (s 0 = 2 ∧ s 1 = 0) ∨
        (s 0 = 0 ∧ s 1 = 2) ∨ (s 0 = 1 ∧ s 1 = 1) by omega with
      ⟨ha, hb⟩ | hodd | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]; simp only [pow_zero, mul_one, p3Rule2D_eval, setIntegral_const, Measure.real,
        Quadrature.volume_symmCube_toReal, smul_eq_mul]; ring
    · rw [p3Rule2D_eval, integral_const_mul, setIntegral_symmCube2_prod_odd hodd, mul_zero]
      have h0eq : (0 : E2) 0 ^ s 0 * (0 : E2) 1 ^ s 1 = 0 := by
        rcases Nat.eq_zero_or_pos (s 0) with h0 | h0
        · simp [zero_pow (show 0 < s 1 by omega).ne']
        · simp [zero_pow h0.ne']
      have hodd_rot : (z 1) ^ s 0 * (-z 0) ^ s 1 = -((-z 1) ^ s 0 * (z 0) ^ s 1) := by
        simpa [neg_neg] using pow_mul_pow_neg_of_odd hodd (-z 1) (z 0)
      simp only [PiLp.neg_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pow_mul_pow_neg_of_odd hodd, hodd_rot]
      simp only [PiLp.zero_apply] at h0eq; rw [h0eq]; ring
    · rw [ha, hb, p3Rule2D_eval]
      simp only [pow_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply,
        PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, add_zero]
      rw [integral_const_mul, Quadrature.setIntegral_sq_coord_symmCube (0 : Fin 2), norm_sq_e2]
      rw [norm_sq_e2] at hnorm2; field_simp [hnorm2]; ring
    · rw [ha, hb, p3Rule2D_eval]
      simp only [pow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply,
        PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, add_zero]
      rw [integral_const_mul, Quadrature.setIntegral_sq_coord_symmCube (1 : Fin 2), norm_sq_e2]
      rw [norm_sq_e2] at hnorm2; field_simp [hnorm2]; ring
    · rw [ha, hb, p3Rule2D_eval]
      simp only [pow_one, PiLp.neg_apply, PiLp.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero, add_zero, integral_const_mul,
        setIntegral_symmCube2_xy]; ring
  have hQ_sum : (p3Rule2D z).eval (fun y ↦ ∑ s ∈ P.support,
      Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y) =
      ∑ s ∈ P.support, (p3Rule2D z).eval
        (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) := by
    rw [Quadrature.QuadratureRule.eval_def]
    simp_rw [Finset.mul_sum, Quadrature.QuadratureRule.eval_def]; exact Finset.sum_comm
  rw [hfun, hQ_sum, integral_finsetSum P.support hmono_int]
  exact Finset.sum_congr rfl hmono

/-- Stochastic order $3$ of `p3Measure2D` on $[-1, 1]^2$. -/
theorem isStochasticOrder_p3Measure2D :
    Quadrature.IsStochasticOrder p3Measure2D (Quadrature.symmCube 2) 3 := by
  rw [Quadrature.isStochasticOrder_iff]
  filter_upwards [ae_mem_p3Measure2D_image] with _ ⟨z, hz, hEq⟩
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have := hz.1; rw [h0, PiLp.zero_apply] at this; exact lt_irrefl _ this.1
  exact hEq ▸ isExactOrder_p3Rule2D_three hz_ne

private def quadMap2D : Fin 4 → E2 ≃ₗᵢ[ℝ] E2
  | 0 => LinearIsometryEquiv.refl ℝ E2
  | 1 => rot90
  | 2 => LinearIsometryEquiv.neg ℝ
  | 3 => rot90.symm

private lemma quadMap2D_mem_symmCube {k : Fin 4} {z : E2} (hz : z ∈ unitSquareIoo) :
    quadMap2D k z ∈ Quadrature.symmCube 2 := by
  have hz_c : z ∈ Quadrature.symmCube 2 := fun i ↦ by
    fin_cases i
    · exact Set.Icc_subset_Icc (by norm_num) le_rfl (Set.Ioo_subset_Icc_self hz.1)
    · exact Set.Icc_subset_Icc (by norm_num) le_rfl (Set.Ioo_subset_Icc_self hz.2)
  fin_cases k
  · exact hz_c
  · change rot90 z ∈ Quadrature.symmCube 2
    exact fun i ↦ by
      fin_cases i
      · change (-z 1) ∈ Set.Icc (-1 : ℝ) 1
        exact ⟨by linarith [(hz_c 1).2], by linarith [(hz_c 1).1]⟩
      · exact hz_c 0
  · exact Quadrature.neg_mem_symmCube_iff.mpr hz_c
  · change rot90.symm z ∈ Quadrature.symmCube 2
    exact fun i ↦ by
      fin_cases i
      · exact hz_c 1
      · change (-z 0) ∈ Set.Icc (-1 : ℝ) 1
        exact ⟨by linarith [(hz_c 0).2], by linarith [(hz_c 0).1]⟩

private lemma quadMap2D_pairwise_disjoint :
    Pairwise fun j k : Fin 4 ↦
      Disjoint ((quadMap2D j) '' unitSquareIoo) ((quadMap2D k) '' unitSquareIoo) := by
  intro j k hjk; rw [Set.disjoint_left]; rintro x ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
  have h0 := congrArg (fun p : E2 ↦ p 0) heq; have h1 := congrArg (fun p : E2 ↦ p 1) heq
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | (change _ = _ at h0 h1;
       dsimp [quadMap2D, rot90_apply, rot90_symm_apply] at h0 h1;
       linarith [hu.1.1, hu.2.1, hv.1.1, hv.2.1])

private lemma symmCube2_ae_eq_quadrants :
    Quadrature.symmCube 2 =ᵐ[volume] ⋃ k : Fin 4, (quadMap2D k) '' unitSquareIoo := by
  have hsub : (⋃ k : Fin 4, (quadMap2D k) '' unitSquareIoo) ⊆ Quadrature.symmCube 2 :=
    Set.iUnion_subset fun _ _ ⟨_, hz, hzx⟩ ↦ hzx ▸ quadMap2D_mem_symmCube hz
  have hnull_lines :
      volume ({x : E2 | x 0 = 0} ∪ {x : E2 | x 1 = 0} ∪ {x : E2 | x 0 = -1} ∪
        {x : E2 | x 0 = 1} ∪ {x : E2 | x 1 = -1} ∪ {x : E2 | x 1 = 1}) = 0 := by
    repeat first | refine measure_union_null ?_ ?_ | exact volume_coord_eq_zero _ _
  have hdiff : Quadrature.symmCube 2 \ ⋃ k : Fin 4, (quadMap2D k) '' unitSquareIoo ⊆
      {x : E2 | x 0 = 0} ∪ {x : E2 | x 1 = 0} ∪ {x : E2 | x 0 = -1} ∪
        {x : E2 | x 0 = 1} ∪ {x : E2 | x 1 = -1} ∪ {x : E2 | x 1 = 1} := by
    intro x ⟨hx, hnot⟩; by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hmem
    rcases hmem with ⟨⟨⟨⟨⟨h00, h10⟩, h0m⟩, h0p⟩, h1m⟩, h1p⟩
    have h0_s : x 0 ∈ Set.Ioo (-1 : ℝ) 0 ∨ x 0 ∈ Set.Ioo (0 : ℝ) 1 := (lt_or_gt_of_ne h00).elim
      (fun h ↦ Or.inl ⟨lt_of_le_of_ne (hx 0).1 (Ne.symm h0m), h⟩)
      (fun h ↦ Or.inr ⟨h, lt_of_le_of_ne (hx 0).2 h0p⟩)
    have h1_s : x 1 ∈ Set.Ioo (-1 : ℝ) 0 ∨ x 1 ∈ Set.Ioo (0 : ℝ) 1 := (lt_or_gt_of_ne h10).elim
      (fun h ↦ Or.inl ⟨lt_of_le_of_ne (hx 1).1 (Ne.symm h1m), h⟩)
      (fun h ↦ Or.inr ⟨h, lt_of_le_of_ne (hx 1).2 h1p⟩)
    apply hnot; rw [Set.mem_iUnion]
    rcases h0_s with hx0n | hx0p <;> rcases h1_s with hx1n | hx1p
    · exact ⟨2, -x, ⟨⟨by change 0 < -x 0; linarith [hx0n.2], by change -x 0 < 1; linarith [hx0n.1]⟩,
        ⟨by change 0 < -x 1; linarith [hx1n.2], by change -x 1 < 1; linarith [hx1n.1]⟩⟩,
        by change -(-x) = x; exact neg_neg x⟩
    · exact ⟨1, rot90.symm x, ⟨hx1p, ⟨by change 0 < -x 0; linarith [hx0n.2],
        by change -x 0 < 1; linarith [hx0n.1]⟩⟩, by change rot90 (rot90.symm x) = x; simp⟩
    · exact ⟨3, rot90 x, ⟨⟨by change 0 < -x 1; linarith [hx1n.2],
        by change -x 1 < 1; linarith [hx1n.1]⟩, hx0p⟩, by change rot90.symm (rot90 x) = x; simp⟩
    · exact ⟨0, x, ⟨hx0p, hx1p⟩, rfl⟩
  refine ae_eq_set.mpr ⟨measure_mono_null hdiff hnull_lines, ?_⟩
  rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

/-- Unbiasedness of `p3Measure2D` on $[-1, 1]^2$. -/
theorem isUnbiasedRule_p3Measure2D :
    Quadrature.IsUnbiasedRule p3Measure2D (Quadrature.symmCube 2) := by
  intro f hf
  have hemb := measurableEmbedding_p3Rule2D
  have hmeas_q : ∀ k : Fin 4, MeasurableSet ((quadMap2D k) '' unitSquareIoo) := fun k ↦
    (quadMap2D k).toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      measurableSet_unitSquareIoo
  have hint_q : ∀ k : Fin 4, IntegrableOn (fun z : E2 ↦ f (quadMap2D k z)) unitSquareIoo volume :=
    fun k ↦ by
    have hcomp := ((quadMap2D k).measurePreserving.integrableOn_comp_preimage
      (quadMap2D k).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (s := (quadMap2D k) '' unitSquareIoo)).mpr
        (hf.mono_set fun _ ⟨_, hz, hzx⟩ ↦ hzx ▸ quadMap2D_mem_symmCube hz)
    rwa [Set.preimage_image_eq _ (quadMap2D k).injective] at hcomp
  have hint_sum_q : IntegrableOn (fun z : E2 ↦ ∑ k : Fin 4, f (quadMap2D k z))
      unitSquareIoo volume := integrable_finsetSum Finset.univ fun k _ ↦ hint_q k
  let g_const : E2 → ℝ := fun z ↦ (6 * ‖z‖ ^ 2 - 4) * f 0
  have hint_const : IntegrableOn g_const unitSquareIoo volume :=
    integrableOn_cont_unitSquareIoo (by unfold g_const; fun_prop)
  have hae_eq : (fun z : E2 ↦ (ENNReal.ofReal (p3Density2D z)).toReal • (p3Rule2D z).eval f)
      =ᵐ[volume.restrict unitSquareIoo]
      (fun z ↦ (∑ k : Fin 4, f (quadMap2D k z)) + g_const z) := by
    filter_upwards [ae_restrict_mem measurableSet_unitSquareIoo] with z hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have := hz.1; rw [h0, PiLp.zero_apply] at this; exact lt_irrefl _ this.1
    have hnorm2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne)
    rw [ENNReal.toReal_ofReal (by unfold p3Density2D; positivity), smul_eq_mul,
      p3Rule2D_eval, Fin.sum_univ_four]
    change p3Density2D z * (2 * (f z + f (rot90 z) + f (rot90.symm z) + f (-z) - 4 * f 0) /
      (3 * ‖z‖ ^ 2) + 4 * f 0) =
      (f z + f (rot90 z) + f (-z) + f (rot90.symm z)) + g_const z
    dsimp [p3Density2D, g_const]; field_simp [hnorm2]; ring
  have hdens_m : AEMeasurable (fun z ↦ ENNReal.ofReal (p3Density2D z))
      (volume.restrict unitSquareIoo) :=
    (by unfold p3Density2D; fun_prop : Continuous p3Density2D).aemeasurable.ennreal_ofReal
  have hdens_top : ∀ᵐ z ∂(volume.restrict unitSquareIoo), ENNReal.ofReal (p3Density2D z) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [p3Measure2D_def, hemb.integrable_map_iff, p3SampleMeasure2D,
      integrable_withDensity_iff_integrable_smul₀' hdens_m hdens_top]
    exact (hint_sum_q.add hint_const).congr hae_eq.symm
  · rw [p3Measure2D_def, hemb.integral_map, p3SampleMeasure2D,
      integral_withDensity_eq_integral_toReal_smul₀ hdens_m hdens_top,
      integral_congr_ae hae_eq, integral_add hint_sum_q hint_const]
    have hg_zero : ∫ z in unitSquareIoo, g_const z = 0 := by
      have hvol1 : (volume unitSquareIoo).toReal = 1 := by
        have hI : ∫ _ in unitSquareIoo, (1 : ℝ) = 1 := by
          rw [setIntegral_unitSquareIoo (integrableOn_cont_unitSquareIoo continuous_const)]
          simp [Measure.real, Real.volume_Ioo]
        simpa [setIntegral_const, Measure.real] using hI
      have hfun : g_const = fun z ↦ (4 * f 0) * p3Density2D z - 4 * f 0 := by
        ext z; dsimp [g_const, p3Density2D]; ring
      rw [hfun, integral_sub
        ((integrableOn_cont_unitSquareIoo (by unfold p3Density2D; fun_prop :
          Continuous p3Density2D)).const_mul _)
        (integrableOn_cont_unitSquareIoo continuous_const), integral_const_mul,
        setIntegral_p3Density2D, setIntegral_const, Measure.real, hvol1]; ring
    rw [hg_zero, add_zero, integral_finsetSum Finset.univ fun k _ ↦ hint_q k]
    have hsum_q : ∑ k : Fin 4, ∫ z in unitSquareIoo, f (quadMap2D k z) =
        ∑' k : Fin 4, ∫ y in (quadMap2D k) '' unitSquareIoo, f y := by
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← (quadMap2D k).measurePreserving.setIntegral_preimage_emb
        (quadMap2D k).toHomeomorph.toMeasurableEquiv.measurableEmbedding f
        ((quadMap2D k) '' unitSquareIoo), Set.preimage_image_eq _ (quadMap2D k).injective]
    have hdisj : Pairwise fun j k : Fin 4 ↦
        AEDisjoint volume ((quadMap2D j) '' unitSquareIoo) ((quadMap2D k) '' unitSquareIoo) :=
      fun _ _ h ↦ (quadMap2D_pairwise_disjoint h).aedisjoint
    have hf_u : IntegrableOn f (⋃ k : Fin 4, (quadMap2D k) '' unitSquareIoo) volume :=
      hf.mono_set (Set.iUnion_subset fun _ _ ⟨_, hz, hzx⟩ ↦ hzx ▸ quadMap2D_mem_symmCube hz)
    rw [hsum_q, ← integral_iUnion_ae (fun k ↦ (hmeas_q k).nullMeasurableSet) hdisj hf_u,
      ← setIntegral_congr_set symmCube2_ae_eq_quadrants]

/-- When $0 < \|z\|$ and $\|z\|^2 < 2 / 3$, the center weight of `p3Rule2D z` is strictly
negative. -/
theorem p3Rule2D_center_weight_neg {z : E2} (hz0 : 0 < ‖z‖) (hz : ‖z‖ ^ 2 < 2 / 3) :
    (p3Rule2D z).weights 4 < 0 := by
  dsimp [p3Rule2D]
  have hpos : 0 < 3 * ‖z‖ ^ 2 := mul_pos (by norm_num) (pow_pos hz0 2)
  have hlt : 4 < 8 / (3 * ‖z‖ ^ 2) := (lt_div_iff₀ hpos).mpr (by linarith)
  linarith

/-- Concrete negative center-weight witness for `p3Rule2D` at $z = (1/2, 1/2) \in (0, 1)^2$. -/
theorem p3Rule2D_center_weight_neg_witness :
    let z : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
    z ∈ unitSquareIoo ∧ (p3Rule2D z).weights 4 = -4 / 3 ∧ (p3Rule2D z).weights 4 < 0 := by
  let z : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hnorm2 : ‖z‖ ^ 2 = 1 / 2 := by rw [norm_sq_e2]; norm_num [z]
  exact ⟨⟨by norm_num [z], by norm_num [z]⟩,
    by dsimp [p3Rule2D]; rw [hnorm2]; norm_num,
    by dsimp [p3Rule2D]; rw [hnorm2]; norm_num⟩

private lemma p3Rule2D_master_aux {p : ℕ} (hp : p ≤ 3) {C : ℝ} {z : E2} (hz0 : z ≠ 0)
    (hz : z ∈ Quadrature.symmCube 2) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ (p + 1) f (Quadrature.symmCube 2))
    (hC : 8 * ‖z‖ ^ (p + 1) / (3 * ‖z‖ ^ 2 * ((p + 1).factorial : ℝ)) +
      (∫ y in Quadrature.symmCube 2, ‖y‖ ^ (p + 1)) / ((p + 1).factorial : ℝ) ≤ C) :
    |(p3Rule2D z).eval f - ∫ y in Quadrature.symmCube 2, f y| ≤
      C * Quadrature.derivSupNormOn (Quadrature.symmCube 2) (p + 1) f := by
  obtain ⟨hR0, hR_le, herr⟩ := symmCube_taylor_err_split
    ((isExactOrder_p3Rule2D_three hz0).mono hp) hf
  let M := Quadrature.derivSupNormOn (Quadrature.symmCube 2) (p + 1) f
  let R : E2 → ℝ := fun y ↦
    f y - Quadrature.evalMvPoly (taylorMvPolyZero p (Quadrature.symmCube 2) f) y
  have h1 := hR_le z hz
  have hrot1_mem : rot90 z ∈ Quadrature.symmCube 2 := by
    refine fun i ↦ ?_
    fin_cases i
    · change (-z 1) ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨by linarith [(hz 1).2], by linarith [(hz 1).1]⟩
    · exact hz 0
  have hrot2_mem : rot90.symm z ∈ Quadrature.symmCube 2 := by
    refine fun i ↦ ?_
    fin_cases i
    · exact hz 1
    · change (-z 0) ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨by linarith [(hz 0).2], by linarith [(hz 0).1]⟩
  have h2 : |R (rot90 z)| ≤ M / ((p + 1).factorial : ℝ) * ‖z‖ ^ (p + 1) := by
    simpa [rot90.norm_map] using hR_le (rot90 z) hrot1_mem
  have h3 : |R (rot90.symm z)| ≤ M / ((p + 1).factorial : ℝ) * ‖z‖ ^ (p + 1) := by
    simpa [rot90.symm.norm_map] using hR_le (rot90.symm z) hrot2_mem
  have h4 : |R (-z)| ≤ M / ((p + 1).factorial : ℝ) * ‖z‖ ^ (p + 1) := by
    simpa [norm_neg] using hR_le (-z) (Quadrature.neg_mem_symmCube_iff.mpr hz)
  have hsum : |R z + R (rot90 z) + R (rot90.symm z) + R (-z)| ≤
      4 * (M / ((p + 1).factorial : ℝ) * ‖z‖ ^ (p + 1)) := by
    linarith [abs_add_le (R z + R (rot90 z) + R (rot90.symm z)) (R (-z)),
      abs_add_le (R z + R (rot90 z)) (R (rot90.symm z)), abs_add_le (R z) (R (rot90 z))]
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hden : 0 < 3 * ‖z‖ ^ 2 := by positivity
  have hR0' : R 0 = 0 := hR0
  have hQ_bound : |(p3Rule2D z).eval R| ≤
      M * (8 * ‖z‖ ^ (p + 1) / (3 * ‖z‖ ^ 2 * ((p + 1).factorial : ℝ))) := by
    rw [show (p3Rule2D z).eval R =
      2 * (R z + R (rot90 z) + R (rot90.symm z) + R (-z) - 4 * R 0) / (3 * ‖z‖ ^ 2) + 4 * R 0 from
        p3Rule2D_eval z R, hR0']
    simp only [mul_zero, sub_zero, add_zero, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num))
      hden.le).trans_eq ?_
    ring
  refine herr.trans ((add_le_add_left hQ_bound _).trans ?_)
  have hmul : M * (8 * ‖z‖ ^ (p + 1) / (3 * ‖z‖ ^ 2 * ((p + 1).factorial : ℝ))) +
      M * ((∫ y in Quadrature.symmCube 2, ‖y‖ ^ (p + 1)) / ((p + 1).factorial : ℝ)) ≤
      M * C := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hC (Quadrature.derivSupNormOn_nonneg _ _ _)
  exact hmul.trans_eq (mul_comm _ _)

/-- Uniform $C^2([-1, 1]^2)$ error bound for `p3Rule2D z` ($z \in [-1, 1]^2 \setminus \{0\}$),
cancelling the $1 / \|z\|^2$ weight singularity via `taylorMvPolyZero 1`. -/
theorem p3Rule2D_master_c2_bound {z : E2} (hz0 : z ≠ 0) (hz : z ∈ Quadrature.symmCube 2)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ 2 f (Quadrature.symmCube 2)) :
    |(p3Rule2D z).eval f - ∫ y in Quadrature.symmCube 2, f y| ≤
      (8 / 3 : ℝ) * Quadrature.derivSupNormOn (Quadrature.symmCube 2) 2 f := by
  refine p3Rule2D_master_aux (by decide) hz0 hz hf ?_
  have hnorm_int : ∫ y in Quadrature.symmCube 2, ‖y‖ ^ (1 + 1) = 8 / 3 := by
    rw [(show (fun y : E2 ↦ ‖y‖ ^ (1 + 1)) = fun y ↦ (y 0) ^ 2 + (y 1) ^ 2 by
        ext y; exact norm_sq_e2 y),
      integral_add
        ((by fun_prop : Continuous fun y : E2 ↦ y 0 ^ 2).continuousOn.integrableOn_compact
          (Quadrature.isCompact_symmCube 2))
        ((by fun_prop : Continuous fun y : E2 ↦ y 1 ^ 2).continuousOn.integrableOn_compact
          (Quadrature.isCompact_symmCube 2)),
      Quadrature.setIntegral_sq_coord_symmCube (0 : Fin 2),
      Quadrature.setIntegral_sq_coord_symmCube (1 : Fin 2)]
    norm_num
  rw [hnorm_int, (show (1 + 1 : ℕ).factorial = 2 by decide)]
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have h1 : 8 * ‖z‖ ^ (1 + 1) / (3 * ‖z‖ ^ 2 * 2) = 4 / 3 := by
    rw [show (1 + 1 : ℕ) = 2 by decide]; field_simp [hnorm_ne]; norm_num
  change 8 * ‖z‖ ^ (1 + 1) / (3 * ‖z‖ ^ 2 * 2) + (8 / 3 : ℝ) / 2 ≤ 8 / 3
  rw [h1]; norm_num

/-- Uniform $C^4([-1, 1]^2)$ error bound for `p3Rule2D z` ($z \in [-1, 1]^2 \setminus \{0\}$). -/
theorem p3Rule2D_master_c4_bound {z : E2} (hz0 : z ≠ 0) (hz : z ∈ Quadrature.symmCube 2)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ 4 f (Quadrature.symmCube 2)) :
    |(p3Rule2D z).eval f - ∫ y in Quadrature.symmCube 2, f y| ≤
      (8 / 9 : ℝ) * Quadrature.derivSupNormOn (Quadrature.symmCube 2) 4 f := by
  refine p3Rule2D_master_aux le_rfl hz0 hz hf ?_
  have hsq_le : ∀ y ∈ Quadrature.symmCube 2, ‖y‖ ^ 2 ≤ 2 := fun y hy ↦ by
    rw [norm_sq_e2]; nlinarith [(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2]
  have hI_le : ∫ y in Quadrature.symmCube 2, ‖y‖ ^ (3 + 1) ≤ 16 := by
    have hmon := setIntegral_mono_on
      ((continuous_norm.pow 4).continuousOn.integrableOn_compact (Quadrature.isCompact_symmCube 2))
      (continuousOn_const.integrableOn_compact (Quadrature.isCompact_symmCube 2)
        (μ := volume) : IntegrableOn (fun _ : E2 ↦ (4 : ℝ)) (Quadrature.symmCube 2) volume)
      (Quadrature.measurableSet_symmCube 2) fun y hy ↦ by
        have h2 := hsq_le y hy
        change ‖y‖ ^ (3 + 1) ≤ (4 : ℝ)
        rw [show ‖y‖ ^ (3 + 1) = (‖y‖ ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg ‖y‖]
    refine hmon.trans_eq ?_
    rw [setIntegral_const, Measure.real, Quadrature.volume_symmCube_toReal, smul_eq_mul]; norm_num
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have h1 : 8 * ‖z‖ ^ (3 + 1) / (3 * ‖z‖ ^ 2 * ((3 + 1).factorial : ℝ)) ≤ 2 / 9 := by
    have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num
    have hpow4 : 8 * ‖z‖ ^ (3 + 1) / (3 * ‖z‖ ^ 2 * ((3 + 1).factorial : ℝ)) =
        (1 / 9 : ℝ) * ‖z‖ ^ 2 := by
      rw [hfac, show (3 + 1 : ℕ) = 4 by decide]; field_simp [hnorm_ne]; ring
    rw [hpow4]; linarith [hsq_le z hz]
  have h2 : (∫ y in Quadrature.symmCube 2, ‖y‖ ^ (3 + 1)) / ((3 + 1).factorial : ℝ) ≤ 2 / 3 := by
    have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num
    rw [hfac]; linarith
  linarith

/-- Uniform $m \times m$ square mesh of $[0, 1]^2$ mapped from
`Quadrature.symmCube 2 = [-1, 1]^2`. -/
def uniformMesh2D (m : ℕ) (hm : 0 < m) (n : Fin (m * m)) : Quadrature.AffineElement 2 :=
  unitGridElem m hm ![(finProdFinEquiv.symm n).1, (finProdFinEquiv.symm n).2]

theorem uniformMesh2D_def (m : ℕ) (hm : 0 < m) (n : Fin (m * m)) :
    uniformMesh2D m hm n =
      unitGridElem m hm ![(finProdFinEquiv.symm n).1, (finProdFinEquiv.symm n).2] := by rfl

theorem uniformMesh2D_toMap (m : ℕ) (hm : 0 < m) (n : Fin (m * m)) (z : E2) :
    (uniformMesh2D m hm n).toMap z 0 =
      (2 * ((finProdFinEquiv.symm n).1 : ℝ) + 1) / (2 * (m : ℝ)) +
        (1 / (2 * (m : ℝ))) * z 0 ∧
    (uniformMesh2D m hm n).toMap z 1 =
      (2 * ((finProdFinEquiv.symm n).2 : ℝ) + 1) / (2 * (m : ℝ)) +
        (1 / (2 * (m : ℝ))) * z 1 :=
  ⟨unitGridElem_toMap m hm _ z 0, unitGridElem_toMap m hm _ z 1⟩

@[simp] theorem uniformMesh2D_det (m : ℕ) (hm : 0 < m) (n : Fin (m * m)) :
    (uniformMesh2D m hm n).det = (1 / (2 * (m : ℝ))) ^ 2 := by
  rw [uniformMesh2D_def, unitGridElem_det]

private lemma diam_symmCube_two : Metric.diam (Quadrature.symmCube 2) = 2 * Real.sqrt 2 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_e2]
    have h0 : ((x - y) 0) ^ 2 ≤ 4 := by
      simp only [PiLp.sub_apply]; nlinarith [(hx 0).1, (hx 0).2, (hy 0).1, (hy 0).2]
    have h1 : ((x - y) 1) ^ 2 ≤ 4 := by
      simp only [PiLp.sub_apply]; nlinarith [(hx 1).1, (hx 1).2, (hy 1).1, (hy 1).2]
    exact (Real.sqrt_le_sqrt (show ((x - y) 0) ^ 2 + ((x - y) 1) ^ 2 ≤ 8 by linarith)).trans_eq
      (by rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)])
  · have hm1 : WithLp.toLp 2 ![-1, -1] ∈ Quadrature.symmCube 2 :=
      fun i ↦ by fin_cases i <;> norm_num
    have hm2 : WithLp.toLp 2 ![1, 1] ∈ Quadrature.symmCube 2 :=
      fun i ↦ by fin_cases i <;> norm_num
    have hd : dist (WithLp.toLp 2 ![-1, -1] : E2) (WithLp.toLp 2 ![1, 1]) = 2 * Real.sqrt 2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_e2]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show ((-1 - 1 : ℝ) ^ 2 + (-1 - 1 : ℝ) ^ 2) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    exact hd ▸ Metric.dist_le_diam_of_mem (Quadrature.isCompact_symmCube 2).isBounded hm1 hm2

/-- Global $O(N^{-2} |f|_{C^4})$ uniform error bound and $O(N^{-5} |f|_{C^4}^2)$ variance for
the 2D 5-point Siegel–O'Brien rule $P_3^{\mathrm{2D}}$ on a uniform $m \times m$ square mesh of
$(0, 1)^2$ with $N_e = m^2$ elements and $N = 5 m^2$ total quadrature points. -/
theorem p3_2D_mesh_error_and_variance {m : ℕ} (hm : 0 < m) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 4 f (closure unitSquareIoo)) :
    (∀ z : Fin (m * m) → E2, (∀ n, z n ∈ unitSquareIoo) →
      |Quadrature.meshEval (uniformMesh2D m hm) (fun n ↦ p3Rule2D (z n)) f -
          ∫ x in unitSquareIoo, f x| ≤
        (27 / 8 : ℝ) * (((5 * (m * m) : ℕ) : ℝ) ^ (-2 : ℝ)) *
          Quadrature.derivSupNormOn (closure unitSquareIoo) 4 f) ∧
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (uniformMesh2D m hm) ξ f)
        (Quadrature.meshSampleMeasure p3Measure2D (m * m)) ≤
      (2187 / 64 : ℝ) * (((5 * (m * m) : ℕ) : ℝ) ^ (-5 : ℝ)) *
        (Quadrature.derivSupNormOn (closure unitSquareIoo) 4 f) ^ 2 := by
  let Ω₀ := Quadrature.symmCube 2
  let Ω := unitSquareIoo
  let elems := uniformMesh2D m hm
  have hNe : 0 < m * m := Nat.mul_pos hm hm
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (isCompact_closedBall (0 : E2) 2).isBounded.subset fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        norm_sq_e2]
      have hz0 := Set.Ioo_subset_Icc_self hz.1; have hz1 := Set.Ioo_subset_Icc_self hz.2
      nlinarith [hz0.1, hz0.2, hz1.1, hz1.2]
  have hΩ_conv : Convex ℝ (closure Ω) := by
    rw [closure_unitSquareIoo_eq]
    exact fun _ hx _ hy _ _ ha hb hab ↦ ⟨convex_Icc 0 1 hx.1 hy.1 ha hb hab,
      convex_Icc 0 1 hx.2 hy.2 ha hb hab⟩
  have hsub : ∀ n : Fin (m * m), (elems n).region Ω₀ ⊆ closure Ω := fun n y hy ↦ by
    dsimp only [elems] at hy; rw [uniformMesh2D_def, unitGridElem_region] at hy
    rw [closure_unitSquareIoo_eq]
    refine ⟨⟨(by positivity : 0 ≤ ((finProdFinEquiv.symm n).1 : ℝ) / m).trans (hy 0).1,
        (hy 0).2.trans ((div_le_one hm_r).mpr (by exact_mod_cast (finProdFinEquiv.symm n).1.isLt))⟩,
      ⟨(by positivity : 0 ≤ ((finProdFinEquiv.symm n).2 : ℝ) / m).trans (hy 1).1,
        (hy 1).2.trans ((div_le_one hm_r).mpr (by exact_mod_cast (finProdFinEquiv.symm n).2.isLt))⟩⟩
  have hdisj : Pairwise fun a b : Fin (m * m) ↦
      AEDisjoint volume ((elems a).region Ω₀) ((elems b).region Ω₀) := fun a b hab ↦ by
    have hij : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm b :=
      fun heq ↦ hab (finProdFinEquiv.symm.injective heq)
    let ia := (finProdFinEquiv.symm a).1; let ja := (finProdFinEquiv.symm a).2
    let ib := (finProdFinEquiv.symm b).1; let jb := (finProdFinEquiv.symm b).2
    by_cases hi : ia = ib
    · have hj : ja ≠ jb := fun hjeq ↦ hij (Prod.ext hi hjeq)
      exact measure_mono_null (t := {y : E2 | y 1 = max (ja : ℝ) (jb : ℝ) / m}) (fun y ⟨ha, hb⟩ ↦ by
        dsimp only [elems] at ha hb; rw [uniformMesh2D_def, unitGridElem_region] at ha hb
        exact unitInterval_subinterval_overlap hm hj (ha 1) (hb 1)) (volume_coord_eq_zero 1 _)
    · exact measure_mono_null (t := {y : E2 | y 0 = max (ia : ℝ) (ib : ℝ) / m}) (fun y ⟨ha, hb⟩ ↦ by
        dsimp only [elems] at ha hb; rw [uniformMesh2D_def, unitGridElem_region] at ha hb
        exact unitInterval_subinterval_overlap hm hi (ha 0) (hb 0)) (volume_coord_eq_zero 0 _)
  have hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0 := by
    have hU : (⋃ n, (elems n).region Ω₀) = closure Ω := by
      refine Subset.antisymm (Set.iUnion_subset hsub) fun y hy ↦ ?_
      rw [closure_unitSquareIoo_eq] at hy
      obtain ⟨i, hi⟩ := unitInterval_subinterval_exists hm hy.1
      obtain ⟨j, hj⟩ := unitInterval_subinterval_exists hm hy.2
      refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
      dsimp only [elems]; rw [uniformMesh2D_def, unitGridElem_region]
      intro k; fin_cases k <;> simpa
    have hdiff : symmDiff Ω (closure Ω) ⊆
        {x : E2 | x 0 = 0} ∪ {x : E2 | x 0 = 1} ∪ {x : E2 | x 1 = 0} ∪ {x : E2 | x 1 = 1} := by
      intro x hx
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr subset_closure, Set.empty_union,
        closure_unitSquareIoo_eq] at hx
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hmem
      rcases hmem with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
      exact hx.2 ⟨⟨lt_of_le_of_ne hx.1.1.1 (Ne.symm h00), lt_of_le_of_ne hx.1.1.2 h01⟩,
        ⟨lt_of_le_of_ne hx.1.2.1 (Ne.symm h10), lt_of_le_of_ne hx.1.2.2 h11⟩⟩
    have hnull : volume ({x : E2 | x 0 = 0} ∪ {x : E2 | x 0 = 1} ∪
        {x : E2 | x 1 = 0} ∪ {x : E2 | x 1 = 1}) = 0 := by
      repeat first | refine measure_union_null ?_ ?_ | exact volume_coord_eq_zero _ _
    rw [hU]; exact measure_mono_null hdiff hnull
  let h : ℝ := 1 / (m : ℝ)
  have hh : 0 < h := by positivity
  have hdiam : ∀ n : Fin (m * m), Metric.diam ((elems n).region Ω₀) ≤ Real.sqrt 2 * h := fun n ↦ by
    dsimp only [elems, Ω₀]; rw [uniformMesh2D_def]
    exact (unitGridElem_diam_le (d := 2) m hm _).trans_eq (by simp [h])
  have hvol : ∀ n : Fin (m * m), (volume ((elems n).region Ω₀)).toReal ≤ 1 * h ^ 2 := fun n ↦ by
    dsimp only [elems]; rw [uniformMesh2D_def, unitGridElem_vol_toReal]
  have hcond : ∀ n : Fin (m * m), (elems n).condNumber ≤ 1 := fun _ ↦
    unitGridElem_condNumber_le_one m hm _
  have hNe_h : ((m * m : ℕ) : ℝ) * h ^ 2 ≤ 3 := by
    push_cast; dsimp [h]
    rw [show (m : ℝ) * (m : ℝ) * (1 / (m : ℝ)) ^ 2 = 1 by field_simp [hm_r.ne']]; norm_num
  have hh_N : h ≤ 3 * ((5 * (m * m) : ℕ) : ℝ) ^ (-(1 : ℝ) / ((2 : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) < (5 * (m * m) : ℕ) := by positivity
    rw [show -(1 : ℝ) / ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt ((5 * (m * m) : ℕ) : ℝ) ≤ 3 * (m : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by push_cast; nlinarith [sq_nonneg (m : ℝ)]⟩
    dsimp [h]; rw [← div_eq_mul_inv]
    exact (div_le_div_iff₀ hm_r (Real.sqrt_pos.mpr hpos)).mpr (by linarith)
  have hpow4 : (2 * Real.sqrt 2) ^ (3 + 1) = 64 := by
    rw [show (3 + 1 : ℕ) = 4 by decide, mul_pow,
      show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt2_4 : Real.sqrt 2 ^ (3 + 1) = 4 := by
    rw [show (3 + 1 : ℕ) = 4 by decide, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hconst1 :
      Quadrature.meshElementConst Ω₀ 3 (8 / 9) 1 1 (Real.sqrt 2) * 3 ^ (3 + 2) = 27 / 8 := by
    rw [Quadrature.meshElementConst_def, Quadrature.volume_symmCube_toReal, diam_symmCube_two,
      hpow4, hsqrt2_4]; norm_num
  have hconst2 :
      (Quadrature.meshElementConst Ω₀ 3 (8 / 9) 1 1 (Real.sqrt 2)) ^ 2 * 3 ^ (2 + 2 * 3 + 3) =
        2187 / 64 := by
    rw [Quadrature.meshElementConst_def, Quadrature.volume_symmCube_toReal, diam_symmCube_two,
      hpow4, hsqrt2_4]; norm_num
  have hexp1 : -(((3 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (-2 : ℝ) := by norm_num
  have hexp2 : -1 - (((2 * 3 + 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (-5 : ℝ) := by norm_num
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hz_cube : ∀ n : Fin (m * m), z n ∈ Ω₀ := fun n i ↦ by
      fin_cases i
      · exact Set.Icc_subset_Icc (by norm_num) le_rfl (Set.Ioo_subset_Icc_self (hz n).1)
      · exact Set.Icc_subset_Icc (by norm_num) le_rfl (Set.Ioo_subset_Icc_self (hz n).2)
    have hz_ne : ∀ n : Fin (m * m), z n ≠ 0 := fun n h0 ↦ by
      have := (hz n).1; rw [h0, PiLp.zero_apply] at this; exact lt_irrefl _ this.1
    have hbound := prop_appendixB3_uniform_error_bound (p := 3) (C_M := 8 / 9)
      (ξ := fun n ↦ p3Rule2D (z n)) (by decide) (by decide) hNe
      (Quadrature.convex_symmCube 2) (Quadrature.isCompact_symmCube 2).isBounded
      (interior_symmCube_nonempty 2) (Quadrature.measurableSet_symmCube 2) hΩ_bdd hΩ_conv
      hsub hdisj hcov (by norm_num) hh (by positivity) one_pos (by norm_num) hdiam hvol hcond
      hNe_h hh_N (fun n g hg ↦ by
        rw [(Quadrature.isClosed_symmCube 2).closure_eq]
        exact p3Rule2D_master_c4_bound (hz_ne n) (hz_cube n)
          ((Quadrature.isClosed_symmCube 2).closure_eq ▸ hg)) hf
    rwa [hconst1, hexp1] at hbound
  · have hae_master : ∀ᵐ ξ ∂p3Measure2D, ∀ g : E2 → ℝ, ContDiffOn ℝ 4 g (closure Ω₀) →
        |ξ.eval g - ∫ z in Ω₀, g z| ≤ (8 / 9 : ℝ) * Quadrature.derivSupNormOn (closure Ω₀) 4 g :=
      ae_mem_p3Measure2D_image.mono fun _ ⟨z, hz, hEq⟩ g hg ↦ by
        have hz_ne : z ≠ 0 := fun h0 ↦ by
          have := hz.1; rw [h0, PiLp.zero_apply] at this; exact lt_irrefl _ this.1
        have hz_cube : z ∈ Ω₀ := fun i ↦ by
          fin_cases i
          · exact Set.Icc_subset_Icc (by norm_num) le_rfl (Set.Ioo_subset_Icc_self hz.1)
          · exact Set.Icc_subset_Icc (by norm_num) le_rfl (Set.Ioo_subset_Icc_self hz.2)
        rw [← hEq, (Quadrature.isClosed_symmCube 2).closure_eq]
        exact p3Rule2D_master_c4_bound hz_ne hz_cube
          ((Quadrature.isClosed_symmCube 2).closure_eq ▸ hg)
    have hvar := prop_appendixB3_variance_bound (p := 3) (C_M := 8 / 9) (by decide) (by decide)
      hNe isUnbiasedRule_p3Measure2D (Quadrature.convex_symmCube 2)
      (Quadrature.isCompact_symmCube 2).isBounded (interior_symmCube_nonempty 2)
      hΩ_bdd hΩ_conv hsub (by norm_num) hh (by positivity) one_pos (by norm_num) hdiam hvol hcond
      hNe_h hh_N hae_master hf
    rwa [hconst2, hexp2] at hvar

end

end Papers.arxiv_2504_11976
