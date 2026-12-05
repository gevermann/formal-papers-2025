module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Leong, Yann Traonmilin, "A Recovery
   Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm",
   arXiv:2509.20511 (v1), https://arxiv.org/abs/2509.20511. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20511.Defs
public import Papers.arxiv_2509_20511.GeneralConvergence
public import Papers.arxiv_2509_20511.GaussianMixtureScore
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# General and LR-GMM Errata Counterexamples for arXiv:2509.20511

Genuine-carrier counterexamples refuting the literal compiled statements of:
- `cor:linear_convergence` (`erratum_linear_convergence`),
- `th:local_convergence` (`erratum_local_convergence`), and
- `lem:continuity_argument` (`erratum_continuity_argument`),
in `arXiv:2509.20511v1`. (Convex-case errata live in `ErrataConvex.lean`.)
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open Convexity Filter Topology
open scoped NNReal RealInnerProductSpace Matrix

/-! ## Shared Helpers -/

section Helpers

private theorem norm_single_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [PiLp.single_apply]

private theorem gpgdOperator_sqrt_smul_id {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) :
    gpgdOperator (Real.sqrt c • ContinuousLinearMap.id ℝ E) 1 =
      c • ContinuousLinearMap.id ℝ E := by
  ext1 v; apply ext_inner_right ℝ; intro w
  rw [gpgdOperator_apply, one_smul, ContinuousLinearMap.adjoint_inner_left]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, Real.mul_self_sqrt hc]

end Helpers

/-! ## Erratum 1: `cor:linear_convergence` -/

section ErratumLinearConvergence

/-- Counterexample refuting `cor:linear_convergence` (`sec-theory.tex`, `aistats-version-supp.tex`):
exponential decay of `unitSphereOpNorm (P n - P_S)` does not imply convergence of `gpgdVPIterates`
because nonlinear maps `P n` can grow away from the unit sphere. -/
theorem erratum_linear_convergence :
    ¬ (∀ (d m : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
        (P : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (P_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ)
        (x₀ xHat : EuclideanSpace ℝ (Fin d)) (β δ M c : ℝ),
        0 < d → 0 < m → S.Nonempty → IsClosed S →
        VariationalAnalysis.IsMetricProj S P_S →
        β = VariationalAnalysis.restrictedLipschitzConst S P_S →
        VariationalAnalysis.IsRestrictedLipschitz S P_S β →
        δ = VariationalAnalysis.secantRIC (gpgdOperator A μ) S →
        VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ →
        0 < μ → xHat ∈ S → xHat ≠ 0 → δ * β < 1 → 0 < M → 0 < c →
        (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (P n)) →
        (∀ n : ℕ, unitSphereOpNorm (fun z ↦ P n z - P_S z) ≤ M * Real.exp (-c * (n : ℝ))) →
        ∃ C ≥ 0, ∃ D ≥ 0, ∀ n ≥ 1,
          ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖ ≤
            C * (δ * β) ^ ((n : ℝ) / 2) + D * Real.exp (-(c / 2) * (n : ℝ))) := by
  intro h; let E := EuclideanSpace ℝ (Fin 1)
  let S : Set E := Set.univ; let P_S : E → E := id
  let A : E →L[ℝ] E := Real.sqrt (1 / 2) • ContinuousLinearMap.id ℝ E
  let μ : ℝ := 1; let xHat : E := EuclideanSpace.single 0 (1 : ℝ); let x₀ : E := (3 : ℝ) • xHat
  let P : ℕ → E → E := fun _ z ↦ (1 + (‖z‖ ^ 2 - 1) ^ 2) • z
  have hxHat_norm : ‖xHat‖ = 1 := norm_single_one 0
  have hxHat_ne : xHat ≠ 0 := fun h0 ↦ by have := h0 ▸ hxHat_norm; norm_num at this
  have hP_S : VariationalAnalysis.IsMetricProj S P_S := by
    rw [VariationalAnalysis.isMetricProj_iff]
    exact fun x ↦ VariationalAnalysis.self_mem_nearestPts (Set.mem_univ x)
  have hrl1 : VariationalAnalysis.IsRestrictedLipschitz S P_S 1 :=
    VariationalAnalysis.isRestrictedLipschitz_iff.mpr
      ⟨zero_le_one, fun _ ↦ Set.mem_univ _, fun _ _ _ ↦ by simp [P_S]⟩
  have hβ_eq : (1 : ℝ) = VariationalAnalysis.restrictedLipschitzConst S P_S :=
    le_antisymm (VariationalAnalysis.one_le_restrictedLipschitzConst ⟨1, hrl1⟩
      ⟨0, Set.mem_univ _, xHat, Set.mem_univ _, by simp [hxHat_norm]⟩)
      (VariationalAnalysis.restrictedLipschitzConst_le hrl1)
  have hgpgd : gpgdOperator A μ = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E :=
    gpgdOperator_sqrt_smul_id (by norm_num)
  have hδ_eq : (1 / 2 : ℝ) = VariationalAnalysis.secantRIC (gpgdOperator A μ) S := by
    rw [hgpgd, VariationalAnalysis.secantRIC_smul_id (1 / 2)
      ⟨0, Set.mem_univ _, xHat, Set.mem_univ _, hxHat_ne.symm⟩]; norm_num
  have hδ_ric : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S (1 / 2) := by
    rw [hδ_eq]; exact VariationalAnalysis.hasSecantRIC_secantRIC _ _
  have hsmooth : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (P n) := fun _ ↦
    (contDiff_const.add (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)).smul contDiff_id
  have hop : ∀ n : ℕ,
      unitSphereOpNorm (fun z ↦ P n z - P_S z) ≤ 1 * Real.exp (-1 * (n : ℝ)) := fun _ ↦
    (unitSphereOpNorm_le_of_bound le_rfl fun z hz ↦ by simp [P, P_S, hz]).trans (by positivity)
  obtain ⟨C, _, D, _, hbound⟩ := h 1 1 S P P_S A μ x₀ xHat 1 (1 / 2) 1 1 one_pos one_pos
    ⟨0, Set.mem_univ _⟩ isClosed_univ hP_S hβ_eq hrl1 hδ_eq hδ_ric one_pos (Set.mem_univ _)
    hxHat_ne (by norm_num) one_pos one_pos hsmooth hop
  have hiter : ∀ n : ℕ, ∃ t : ℝ, 3 ≤ t ∧ gpgdVPIterates P A μ (A xHat) x₀ n = t • xHat := by
    intro n; induction n with
    | zero => exact ⟨3, le_rfl, by simp [x₀]⟩
    | succ n ih =>
      obtain ⟨t, ht3, hxn⟩ := ih
      have hrec := gpgdVPIterates_succ_sub_op P A μ (y := A xHat) rfl x₀ n; rw [hgpgd] at hrec
      have hPn : P n (gpgdVPIterates P A μ (A xHat) x₀ n) = ((1 + (t ^ 2 - 1) ^ 2) * t) • xHat := by
        rw [hxn]; simp only [P, norm_smul, hxHat_norm, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
      have hdiff : gpgdVPIterates P A μ (A xHat) x₀ (n + 1) - xHat =
          (1 / 2 : ℝ) • (((1 + (t ^ 2 - 1) ^ 2) * t - 1) • xHat) := by
        rw [hrec, hPn]; simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]; module
      refine ⟨((1 + (t ^ 2 - 1) ^ 2) * t + 1) / 2, ?_, by rw [eq_add_of_sub_eq hdiff]; module⟩
      have : 8 ≤ t ^ 2 - 1 := by nlinarith
      nlinarith [sq_nonneg (t ^ 2 - 1)]
  have hlower : ∀ n : ℕ, 2 ≤ ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖ := fun n ↦ by
    obtain ⟨t, ht3, hxn⟩ := hiter n
    rw [hxn, show t • xHat - xHat = (t - 1) • xHat by module, norm_smul, Real.norm_eq_abs,
      hxHat_norm, mul_one, abs_of_nonneg (by linarith)]; linarith
  have hpow_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ ((n : ℝ) / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ show b ≤ n / 2 by omega⟩))
      (fun _ ↦ Real.rpow_nonneg (by norm_num) _) fun n ↦ ?_
    dsimp only [Function.comp_def]; rw [← Real.rpow_natCast (1 / 2 : ℝ) (n / 2)]
    exact Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) (by positivity)
      (by have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
          linarith)
  have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ) * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop)
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      C * ((1 / 2 : ℝ) * 1) ^ ((n : ℝ) / 2) + D * Real.exp (-(1 / 2 : ℝ) * (n : ℝ)))
      atTop (𝓝 0) := by
    simpa [mul_one] using (tendsto_const_nhds.mul hpow_tend).add (tendsto_const_nhds.mul hexp_tend)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrhs_tend) 1 one_pos
  have h1 := hN (max N 1) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  linarith [hbound (max N 1) (le_max_right _ _), hlower (max N 1)]

end ErratumLinearConvergence

/-! ## Erratum 5: `th:local_convergence` -/

section ErratumLocalConvergence

private def lrgmmTwoMatrix (k : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = k then 1 else 0

private theorem lrgmmTwoMatrix_orthonormal (k : Fin 2) :
    (lrgmmTwoMatrix k).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [lrgmmTwoMatrix, Matrix.mul_apply]

private theorem lrgmmTwoMatrix_proj (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (LinearMap.range (lrgmmTwoMatrix k).toEuclideanLin).starProjection x =
      x k • EuclideanSpace.single k (1 : ℝ) := by
  rw [← DFunLike.congr_fun
    (lrgmmTwoMatrix_orthonormal k).toEuclideanLin_mul_transpose_eq_starProjection x]
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [lrgmmTwoMatrix, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private noncomputable def lrgmmTwoMap (t α : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 + t)⁻¹ * (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ * α + 3 / 4

private noncomputable def lrgmmTwoIter (τ : ℕ → ℝ) (α : ℝ) : ℕ → ℝ
  | 0 => α
  | k + 1 => lrgmmTwoMap (τ k ^ 2) (lrgmmTwoIter τ α k)

private theorem continuous_lrgmmTwoMap (t : ℝ) : Continuous (lrgmmTwoMap t) := by
  change Continuous fun α ↦
    (1 / 4 : ℝ) * (1 + t)⁻¹ * (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ * α + 3 / 4
  refine (continuous_const.mul (Continuous.inv₀ ?_ ?_)).mul continuous_id |>.add continuous_const
  · exact continuous_const.add (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))
  · intro x; linarith [Real.exp_pos (-x ^ 2 / (2 * t * (1 + t)))]

private theorem lrgmmTwoMap_bounds_of_Icc {t α : ℝ} (ht : 0 < t) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    3 / 4 ≤ lrgmmTwoMap t α ∧ lrgmmTwoMap t α < 1 := by
  have h1t : 0 < 1 + t := by linarith
  have hexp := Real.exp_pos (-α ^ 2 / (2 * t * (1 + t)))
  have hp : (1 + t)⁻¹ * (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ < 1 :=
    (mul_le_of_le_one_right (inv_nonneg.mpr h1t.le)
      (inv_le_one_of_one_le₀ (by linarith [hexp.le]))).trans_lt
      (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
  have hprod : (1 + t)⁻¹ * (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ * α < 1 :=
    (mul_le_of_le_one_right (by positivity) h1).trans_lt hp
  have hnn : 0 ≤ (1 / 4 : ℝ) * (1 + t)⁻¹ *
      (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ * α := by positivity
  exact ⟨by dsimp [lrgmmTwoMap]; linarith, by dsimp [lrgmmTwoMap]; linarith⟩

private theorem lrgmmTwoMap_lower_nonneg {t α : ℝ} (ht : 0 < t) (hα : 0 ≤ α) :
    α / (8 * (1 + t)) ≤ lrgmmTwoMap t α := by
  have h1t : 0 < 1 + t := by linarith
  have hexp_le : Real.exp (-α ^ 2 / (2 * t * (1 + t))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hinv : (1 / 2 : ℝ) ≤ (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ := by
    rw [one_div]; exact (inv_le_inv₀ (by norm_num)
      (by linarith [Real.exp_pos (-α ^ 2 / (2 * t * (1 + t)))])).mpr (by linarith)
  dsimp [lrgmmTwoMap]
  have h1 : (1 / 4 : ℝ) * (1 + t)⁻¹ * (1 / 2) * α ≤
      (1 / 4 : ℝ) * (1 + t)⁻¹ * (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ * α := by gcongr
  linarith [show (1 / 4 : ℝ) * (1 + t)⁻¹ * (1 / 2) * α = α / (8 * (1 + t)) by
    field_simp [h1t.ne']; ring]

private theorem lrgmmProjOp_on_axis (t α : ℝ) (ht : 0 < t) :
    let S : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ LinearMap.range (lrgmmTwoMatrix k).toEuclideanLin
    lrgmmProjOp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S t (α • EuclideanSpace.single 0 (1 : ℝ)) =
      ((1 + t)⁻¹ * (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ * α) •
        EuclideanSpace.single 0 (1 : ℝ) := by
  intro S; set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hP0 : (S 0).starProjection (α • e₀) = α • e₀ := by rw [lrgmmTwoMatrix_proj 0]; simp [e₀]
  have hP1 : (S 1).starProjection (α • e₀) = 0 := by rw [lrgmmTwoMatrix_proj 1]; simp [e₀]
  have hrank : Module.finrank ℝ (S 1) = Module.finrank ℝ (S 0) := by
    have h1 : Module.finrank ℝ (S 1) = 1 :=
      (LinearMap.finrank_range_of_inj
        (lrgmmTwoMatrix_orthonormal 1).toLinearIsometry.injective).trans
        finrank_euclideanSpace_fin
    have h0 : Module.finrank ℝ (S 0) = 1 :=
      (LinearMap.finrank_range_of_inj
        (lrgmmTwoMatrix_orthonormal 0).toLinearIsometry.injective).trans
        finrank_euclideanSpace_fin
    rw [h1, h0]
  have hratio : lrgmmNu (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S 1 (α • e₀) t /
      lrgmmNu (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S 0 (α • e₀) t =
      Real.exp (-α ^ 2 / (2 * t * (1 + t))) := by
    rw [lrgmmNu_div_lrgmmNu_of_finrank_eq hrank (α • e₀) ht, hP0, hP1, sub_zero, sub_self,
      norm_zero, zero_pow two_ne_zero, sub_zero, div_self (by norm_num), one_mul, norm_smul,
      Real.norm_eq_abs, norm_single_one 0, mul_one, sq_abs, neg_div]
  have hw0 : lrgmmWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S 0 (α • e₀) t =
      (1 + Real.exp (-α ^ 2 / (2 * t * (1 + t))))⁻¹ := by
    rw [lrgmmWeight_def, Fin.sum_univ_two, ← hratio]
    have hd := (lrgmmNu_pos (π := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S (k := 0) (α • e₀)
      (by norm_num) ht).ne'
    field_simp
  rw [lrgmmProjOp_apply, Fin.sum_univ_two, hP0, hP1, smul_zero, add_zero, hw0, smul_smul,
    smul_smul, mul_assoc]

private theorem lrgmmTwo_gpgdVPIterates_eq (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (k : ℕ) (α : ℝ) :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E := Real.sqrt (3 / 4) • ContinuousLinearMap.id ℝ E
    let S : Fin 2 → Submodule ℝ E := fun j ↦ LinearMap.range (lrgmmTwoMatrix j).toEuclideanLin
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    gpgdVPIterates (fun m ↦ lrgmmProjOp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S (τ m ^ 2)) A 1
      (A e₀) (α • e₀) k = lrgmmTwoIter τ α k • e₀ := by
  intro E A S e₀
  have hgpgd : gpgdOperator A 1 = (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ E :=
    gpgdOperator_sqrt_smul_id (by norm_num)
  induction k with
  | zero => simp [lrgmmTwoIter]
  | succ k ih =>
    have hrec := gpgdVPIterates_succ_sub_op
      (fun m ↦ lrgmmProjOp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S (τ m ^ 2)) A 1
      (xHat := e₀) rfl (α • e₀) k
    have hax := lrgmmProjOp_on_axis (τ k ^ 2) (lrgmmTwoIter τ α k) (sq_pos_of_pos (hτ k))
    dsimp only at hax; rw [hgpgd, ih, hax] at hrec
    have h1 : gpgdVPIterates (fun m ↦ lrgmmProjOp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S (τ m ^ 2))
        A 1 (A e₀) (α • e₀) (k + 1) - e₀ = (1 / 4 : ℝ) • (((1 + τ k ^ 2)⁻¹ *
          (1 + Real.exp (-(lrgmmTwoIter τ α k) ^ 2 / (2 * τ k ^ 2 * (1 + τ k ^ 2))))⁻¹ *
          lrgmmTwoIter τ α k - 1) • e₀) := by
      rw [hrec]; simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]; module
    rw [eq_add_of_sub_eq h1]
    change _ = lrgmmTwoMap (τ k ^ 2) (lrgmmTwoIter τ α k) • e₀
    dsimp only [lrgmmTwoMap]; module

private theorem exp_neg_two_pow_strictAnti : StrictAnti (fun n : ℕ ↦ Real.exp (-((2 : ℝ) ^ n))) :=
  fun _ _ h ↦ Real.exp_lt_exp.mpr (neg_lt_neg (pow_lt_pow_right₀ (by norm_num) h))

private theorem exp_neg_two_pow_tendsto :
    Tendsto (fun n : ℕ ↦ Real.exp (-((2 : ℝ) ^ n))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))

private theorem sq_div_two_le_two_pow (m : ℕ) : (m : ℝ) ^ 2 / 2 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases le_or_gt m 2 with hm | hm
    · interval_cases m <;> norm_num
    · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : ((m + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ 2 * ((m : ℝ) ^ 2 / 2) := by push_cast; nlinarith
      have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
      linarith

/-- Counterexample refuting `th:local_convergence` (`aistats-version-supp.tex`): with
`x_{n₀} = xHat`, the error at `n₀ + n` decays only as `(1 / 4) ^ n` whereas
`C₁ (√(δβ))^n ‖x_{n₀} - xHat‖ = 0` and `σ (n / 2) ^ 2` decays doubly exponentially for
`σ m = exp (-2 ^ m)`. -/
theorem erratum_local_convergence :
    ¬ (∀ (d m : ℕ) (κ : Type) [Fintype κ] [Nonempty κ]
        (r : κ → ℕ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ)
        (p : StdSimplex ℝ≥0 κ)
        (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ)
        (xHat : EuclideanSpace ℝ (Fin d)) (β δ : ℝ) (σ : ℕ → ℝ),
        0 < d → 0 < m → (∀ k, (U k).IsOrthonormalCols) →
        (∀ k, 0 < p.weights k) →
        (∃ r₀ : ℕ, ∀ k, r k = r₀) →
        let S : κ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          fun k ↦ LinearMap.range (U k).toEuclideanLin
        let Sig : Set (EuclideanSpace ℝ (Fin d)) := lrgmmSubspaceUnion S
        let π : κ → ℝ := fun k ↦ (p.weights k : ℝ)
        (∃! k : κ, xHat ∈ S k) → xHat ≠ 0 →
        β = VariationalAnalysis.restrictedLipschitzConstOn Sig
          (VariationalAnalysis.nearestPts Sig) →
        VariationalAnalysis.IsRestrictedLipschitzOn Sig (VariationalAnalysis.nearestPts Sig) β →
        δ = VariationalAnalysis.secantRIC (gpgdOperator A μ) Sig →
        VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) Sig δ →
        0 < μ → δ * β < 1 →
        (∀ n, 0 < σ n) → StrictAnti σ → Tendsto σ atTop (𝓝 0) →
        ∃ c > 0, ∃ C > 0, ∃ C₁ C₂ : ℝ, ∃ n₀ : ℕ, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          ∀ n₁ ≥ n₀,
            gpgdVPIterates (fun k ↦ lrgmmProjOp π S (σ k ^ 2)) A μ (A xHat) x₀ n₁ ∈
              Metric.ball xHat C →
            ∀ n : ℕ,
              ‖gpgdVPIterates (fun k ↦ lrgmmProjOp π S (σ k ^ 2)) A μ (A xHat) x₀ (n₁ + n) -
                  xHat‖ ≤
                C₁ * (Real.sqrt (δ * β)) ^ n *
                  ‖gpgdVPIterates (fun k ↦ lrgmmProjOp π S (σ k ^ 2)) A μ (A xHat) x₀ n₁ -
                    xHat‖ +
                C₂ * (Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2)) := by
  intro h; let E := EuclideanSpace ℝ (Fin 2)
  let p : StdSimplex ℝ≥0 (Fin 2) :=
    ⟨Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 2 : ℝ≥0)), fun _ ↦ zero_le, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp; norm_num⟩
  let A : E →L[ℝ] E := Real.sqrt (3 / 4) • ContinuousLinearMap.id ℝ E; let μ : ℝ := 1
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let S : Fin 2 → Submodule ℝ E := fun k ↦ LinearMap.range (lrgmmTwoMatrix k).toEuclideanLin
  let Sig : Set E := lrgmmSubspaceUnion S
  let π : Fin 2 → ℝ := fun k ↦ (p.weights k : ℝ)
  let σ : ℕ → ℝ := fun n ↦ Real.exp (-((2 : ℝ) ^ n))
  have hπ_eq : π = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by ext k; simp [π, p]
  have he₀_norm : ‖e₀‖ = 1 := norm_single_one 0
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have := h0 ▸ he₀_norm; norm_num at this
  have he₀_S0 : e₀ ∈ S 0 := by
    have hP0 : (S 0).starProjection e₀ = e₀ := by rw [lrgmmTwoMatrix_proj 0 e₀]; simp [e₀]
    rw [← hP0]; exact Submodule.starProjection_apply_mem (S 0) e₀
  have huniq : ∃! k : Fin 2, e₀ ∈ S k := by
    refine ⟨0, he₀_S0, fun k hk ↦ ?_⟩; fin_cases k
    · rfl
    · have hP1 : (S 1).starProjection e₀ = 0 := by rw [lrgmmTwoMatrix_proj 1 e₀]; simp [e₀]
      exact absurd ((Submodule.starProjection_eq_self_iff.mpr hk).symm.trans hP1) he₀_ne
  have he₀_mem : e₀ ∈ Sig := mem_lrgmmSubspaceUnion_iff.mpr ⟨0, he₀_S0⟩
  let β := VariationalAnalysis.restrictedLipschitzConstOn Sig (VariationalAnalysis.nearestPts Sig)
  have hrl_β :
      VariationalAnalysis.IsRestrictedLipschitzOn Sig (VariationalAnalysis.nearestPts Sig) β :=
    VariationalAnalysis.isRestrictedLipschitzOn_restrictedLipschitzConstOn
      ⟨2, VariationalAnalysis.isRestrictedLipschitzOn_nearestPts Sig⟩
  have hgpgd : gpgdOperator A μ = (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ E :=
    gpgdOperator_sqrt_smul_id (by norm_num)
  have hδ : (1 / 4 : ℝ) = VariationalAnalysis.secantRIC (gpgdOperator A μ) Sig := by
    rw [hgpgd, VariationalAnalysis.secantRIC_smul_id (3 / 4)
      ⟨0, zero_mem_lrgmmSubspaceUnion S, e₀, he₀_mem, he₀_ne.symm⟩]; norm_num
  have hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) Sig (1 / 4) := by
    rw [hδ]; exact VariationalAnalysis.hasSecantRIC_secantRIC _ _
  have hδβ : (1 / 4 : ℝ) * β < 1 := by
    linarith [VariationalAnalysis.restrictedLipschitzConstOn_nearestPts_le_two Sig]
  obtain ⟨c, hc_pos, C, hC_pos, _, C₂, n₀, hbound⟩ :=
    h 2 2 (Fin 2) (fun _ ↦ 1) lrgmmTwoMatrix p A μ e₀ β (1 / 4) σ
      (by norm_num) (by norm_num) lrgmmTwoMatrix_orthonormal
      (fun _ ↦ by simp [p]) ⟨1, fun _ ↦ rfl⟩ huniq he₀_ne rfl hrl_β hδ hRIC
      one_pos hδβ (fun n ↦ Real.exp_pos _) exp_neg_two_pow_strictAnti exp_neg_two_pow_tendsto
  let P : ℕ → E → E := fun k ↦ lrgmmProjOp π S (σ k ^ 2)
  have hP_eq : P = fun k ↦ lrgmmProjOp (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) S (σ k ^ 2) := by
    funext k; change lrgmmProjOp π S (σ k ^ 2) = _; rw [hπ_eq]
  have hG_iter : ∀ (k : ℕ) (α : ℝ),
      gpgdVPIterates P A μ (A e₀) (α • e₀) k = lrgmmTwoIter σ α k • e₀ := fun k α ↦ by
    rw [hP_eq]; exact lrgmmTwo_gpgdVPIterates_eq σ (fun _ ↦ Real.exp_pos _) k α
  have hG_cont : ∀ k : ℕ, Continuous (fun α ↦ lrgmmTwoIter σ α k) := fun k ↦ by
    induction k with
    | zero => exact continuous_id
    | succ k ih => exact (continuous_lrgmmTwoMap (σ k ^ 2)).comp ih
  have hG_zero : ∀ k : ℕ, 0 ≤ lrgmmTwoIter σ 0 k ∧ lrgmmTwoIter σ 0 k < 1 := fun k ↦ by
    induction k with
    | zero => simp [lrgmmTwoIter]
    | succ k ih =>
      have hb := lrgmmTwoMap_bounds_of_Icc (t := σ k ^ 2)
        (sq_pos_of_pos (Real.exp_pos _)) ih.1 ih.2.le
      exact ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans hb.1, hb.2⟩
  have hG_large : ∀ k : ℕ, ∀ z : ℝ, 1 ≤ z → ∃ α ≥ 0, z ≤ lrgmmTwoIter σ α k := fun k ↦ by
    induction k with
    | zero => intro z _; exact ⟨z, by linarith, le_rfl⟩
    | succ k ih =>
      intro z hz; set M : ℝ := 8 * (1 + σ k ^ 2) * z
      have hpos : 0 < 8 * (1 + σ k ^ 2) := by positivity
      have hM : 1 ≤ M := by have : 0 < σ k ^ 2 := sq_pos_of_pos (Real.exp_pos _); nlinarith
      obtain ⟨α, hα0, hαM⟩ := ih M hM
      refine ⟨α, hα0, ?_⟩
      calc z = M / (8 * (1 + σ k ^ 2)) := by dsimp [M]; field_simp [hpos.ne']
        _ ≤ lrgmmTwoIter σ α k / (8 * (1 + σ k ^ 2)) := div_le_div_of_nonneg_right hαM hpos.le
        _ ≤ lrgmmTwoIter σ α (k + 1) :=
          lrgmmTwoMap_lower_nonneg (sq_pos_of_pos (Real.exp_pos _)) (by linarith)
  obtain ⟨α₁, hα₁_nonneg, hα₁_ge⟩ := hG_large n₀ 1 le_rfl
  obtain ⟨α₀, -, hα₀_eq⟩ := intermediate_value_Icc hα₁_nonneg (hG_cont n₀).continuousOn
    ⟨(hG_zero n₀).2.le, hα₁_ge⟩
  set x₀ : E := α₀ • e₀
  have hxn₀ : gpgdVPIterates P A μ (A e₀) x₀ n₀ = e₀ := by
    rw [hG_iter n₀ α₀]; dsimp only at hα₀_eq; rw [hα₀_eq, one_smul]
  have hball : gpgdVPIterates P A μ (A e₀) x₀ n₀ ∈ Metric.ball e₀ C := by
    rw [hxn₀, Metric.mem_ball, dist_self]; exact hC_pos
  let y : ℕ → ℝ := lrgmmTwoIter (fun k ↦ σ (n₀ + k)) 1
  have htail_eq : ∀ n : ℕ, gpgdVPIterates P A μ (A e₀) x₀ (n₀ + n) = y n • e₀ := fun n ↦ by
    have hshift : gpgdVPIterates P A μ (A e₀) x₀ (n₀ + n) =
        gpgdVPIterates (fun k ↦ P (n₀ + k)) A μ (A e₀) e₀ n := by
      induction n with
      | zero => simp [hxn₀]
      | succ n ih => rw [← Nat.add_assoc, gpgdVPIterates_succ, gpgdVPIterates_succ, ih]
    dsimp only [μ] at hshift ⊢; rw [hshift, hP_eq]
    simpa only [y, one_smul] using lrgmmTwo_gpgdVPIterates_eq (fun k ↦ σ (n₀ + k))
      (fun _ ↦ Real.exp_pos _) n 1
  have hy_Icc : ∀ n : ℕ, 0 ≤ y n ∧ y n ≤ 1 := fun n ↦ by
    induction n with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ n ih =>
      have hb := lrgmmTwoMap_bounds_of_Icc (t := σ (n₀ + n) ^ 2)
        (sq_pos_of_pos (Real.exp_pos _)) ih.1 ih.2
      exact ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans hb.1, hb.2.le⟩
  set ε₁ : ℝ := 1 - y 1
  have hε₁_pos : 0 < ε₁ := sub_pos.mpr
    (lrgmmTwoMap_bounds_of_Icc (t := σ n₀ ^ 2)
      (sq_pos_of_pos (Real.exp_pos _)) zero_le_one le_rfl).2
  have h_err_ge : ∀ n ≥ 1, ε₁ * (1 / 4 : ℝ) ^ (n - 1) ≤ 1 - y n := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
    induction m with
    | zero => simp [ε₁]
    | succ m ih =>
      rw [show m + 1 + 1 - 1 = m + 1 from by omega]
      have hy_step : y (m + 1 + 1) ≤ (1 / 4 : ℝ) * y (m + 1) + 3 / 4 := by
        have hpos_t := sq_pos_of_pos (Real.exp_pos (-((2 : ℝ) ^ (n₀ + (m + 1)))))
        have h1t : (1 + σ (n₀ + (m + 1)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hexp : (1 + Real.exp (-(y (m + 1)) ^ 2 /
            (2 * (σ (n₀ + (m + 1)) ^ 2) * (1 + σ (n₀ + (m + 1)) ^ 2))))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(y (m + 1)) ^ 2 /
            (2 * (σ (n₀ + (m + 1)) ^ 2) * (1 + σ (n₀ + (m + 1)) ^ 2)))])
        have hy0 := (hy_Icc (m + 1)).1
        have hprod : (1 + σ (n₀ + (m + 1)) ^ 2)⁻¹ *
            (1 + Real.exp (-(y (m + 1)) ^ 2 /
              (2 * (σ (n₀ + (m + 1)) ^ 2) * (1 + σ (n₀ + (m + 1)) ^ 2))))⁻¹ ≤ 1 :=
          (mul_le_mul h1t hexp (by positivity) zero_le_one).trans_eq (one_mul 1)
        change lrgmmTwoMap (σ (n₀ + (m + 1)) ^ 2) (y (m + 1)) ≤ _; dsimp [lrgmmTwoMap]
        calc (1 / 4 : ℝ) * (1 + σ (n₀ + (m + 1)) ^ 2)⁻¹ *
              (1 + Real.exp (-(y (m + 1)) ^ 2 /
                (2 * (σ (n₀ + (m + 1)) ^ 2) * (1 + σ (n₀ + (m + 1)) ^ 2))))⁻¹ *
              y (m + 1) + 3 / 4
            = (1 / 4 : ℝ) * ((1 + σ (n₀ + (m + 1)) ^ 2)⁻¹ *
                (1 + Real.exp (-(y (m + 1)) ^ 2 /
                  (2 * (σ (n₀ + (m + 1)) ^ 2) * (1 + σ (n₀ + (m + 1)) ^ 2))))⁻¹) *
                y (m + 1) + 3 / 4 := by ring
          _ ≤ (1 / 4 : ℝ) * 1 * y (m + 1) + 3 / 4 := by gcongr
          _ = (1 / 4 : ℝ) * y (m + 1) + 3 / 4 := by ring
      have hpow : ε₁ * (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) * (ε₁ * (1 / 4 : ℝ) ^ m) := by
        rw [pow_succ]; ring
      have ih' := ih; rw [show m + 1 - 1 = m by omega] at ih'
      linarith [mul_le_mul_of_nonneg_left ih' (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hexp_bound : ∀ n : ℕ, Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2 ≤
      (c⁻¹ + 1) * σ (n / 2) ^ 2 := fun n ↦ by
    have hσ2 : 0 < σ (n / 2) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    have hle : c / σ (n / 2) ^ 2 ≤ Real.exp (c / σ (n / 2) ^ 2) :=
      le_trans (by linarith [div_pos hc_pos hσ2]) (Real.add_one_le_exp (c / σ (n / 2) ^ 2))
    have h1 : Real.exp (-c / σ (n / 2) ^ 2) ≤ σ (n / 2) ^ 2 / c := by
      rw [show -c / σ (n / 2) ^ 2 = -(c / σ (n / 2) ^ 2) by ring, Real.exp_neg]
      exact ((inv_le_inv₀ (Real.exp_pos _) (div_pos hc_pos hσ2)).mpr hle).trans_eq (inv_div _ _)
    nlinarith [show σ (n / 2) ^ 2 / c = c⁻¹ * σ (n / 2) ^ 2 by ring]
  have hratio_tend : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ n * σ (n / 2) ^ 2) atTop (𝓝 0) := by
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 2
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at h2
      exact (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le h2
    have hquad_tend : Tendsto (fun n : ℕ ↦ Real.exp (2 * (n : ℝ) - (n : ℝ) ^ 2 / 8 + 1))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (16 + max (-b + 1) 0)
      refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      have hcast : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hn16 : 16 ≤ (n : ℝ) := by linarith [le_max_right (-b + 1) (0 : ℝ)]
      have hnb : 1 - b ≤ (n : ℝ) - 16 := by linarith [le_max_left (-b + 1) (0 : ℝ)]
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hquad_tend
      (fun _ ↦ by positivity) fun n ↦ ?_
    have h4n : (4 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) :=
      (pow_le_pow_left₀ (by norm_num) h4_le n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hdiv_ge : (n : ℝ) ^ 2 / 8 - 1 ≤ 2 * (2 : ℝ) ^ (n / 2) := by
      have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      have hsq : (n : ℝ) ^ 2 / 8 - 1 ≤ ((n / 2 : ℕ) : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (((n / 2 : ℕ) : ℝ) - 1)]
      linarith [sq_div_two_le_two_pow (n / 2)]
    rw [show σ (n / 2) ^ 2 = Real.exp (-2 * (2 : ℝ) ^ (n / 2)) by
      dsimp [σ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    calc (4 : ℝ) ^ n * Real.exp (-2 * (2 : ℝ) ^ (n / 2))
        ≤ Real.exp (2 * (n : ℝ)) * Real.exp (-((n : ℝ) ^ 2 / 8 - 1)) :=
          mul_le_mul h4n (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ = Real.exp (2 * (n : ℝ) - (n : ℝ) ^ 2 / 8 + 1) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by
    simpa using tendsto_const_nhds.mul hratio_tend :
      Tendsto (fun n : ℕ ↦ 4 * max C₂ 0 * (c⁻¹ + 1) * ((4 : ℝ) ^ n * σ (n / 2) ^ 2))
        atTop (𝓝 0))) ε₁ hε₁_pos
  set n := max N 1; have hn1 : 1 ≤ n := le_max_right _ _
  have hb := hbound x₀ n₀ le_rfl hball n
  change ‖gpgdVPIterates P A μ (A e₀) x₀ (n₀ + n) - e₀‖ ≤ _ at hb
  rw [hxn₀, sub_self, norm_zero, mul_zero, zero_add, htail_eq n,
    show y n • e₀ - e₀ = (y n - 1) • e₀ by rw [sub_smul, one_smul], norm_smul, he₀_norm, mul_one,
    Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hy_Icc n).2)] at hb
  have hrhs1 : C₂ * (Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2) ≤
      max C₂ 0 * (c⁻¹ + 1) * σ (n / 2) ^ 2 := by
    have hpos : 0 ≤ Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos).trans
      ((mul_le_mul_of_nonneg_left (hexp_bound n) (le_max_right _ _)).trans_eq (by ring))
  have hN1 := hN n (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN1
  have h4pow : (4 : ℝ) ^ (n - 1) * (4 : ℝ) = (4 : ℝ) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hstrict : max C₂ 0 * (c⁻¹ + 1) * σ (n / 2) ^ 2 < ε₁ * (1 / 4 : ℝ) ^ (n - 1) := by
    rw [one_div, inv_pow, lt_mul_inv_iff₀ (pow_pos (by norm_num) _)]
    have hmul : 4 * max C₂ 0 * (c⁻¹ + 1) * ((4 : ℝ) ^ n * σ (n / 2) ^ 2) =
        (max C₂ 0 * (c⁻¹ + 1) * σ (n / 2) ^ 2) * (4 : ℝ) ^ (n - 1) * 16 := by
      rw [← h4pow]; ring
    have h0 : 0 ≤ (max C₂ 0 * (c⁻¹ + 1) * σ (n / 2) ^ 2) * (4 : ℝ) ^ (n - 1) := by positivity
    have hle' : (max C₂ 0 * (c⁻¹ + 1) * σ (n / 2) ^ 2) * (4 : ℝ) ^ (n - 1) ≤
        4 * max C₂ 0 * (c⁻¹ + 1) * ((4 : ℝ) ^ n * σ (n / 2) ^ 2) := by rw [hmul]; linarith
    exact hle'.trans_lt hN1
  linarith [h_err_ge n hn1]

end ErratumLocalConvergence

/-! ## Erratum 6: `lem:continuity_argument` -/

section ErratumContinuityArgument

private def basisThreeMatrix (k : Fin 3) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = k then 1 else 0

private theorem basisThreeMatrix_orthonormal (k : Fin 3) :
    (basisThreeMatrix k).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [basisThreeMatrix, Matrix.mul_apply]

private theorem basisThreeMatrix_proj (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (LinearMap.range (basisThreeMatrix k).toEuclideanLin).starProjection x =
      x k • EuclideanSpace.single k (1 : ℝ) := by
  rw [← DFunLike.congr_fun
    (basisThreeMatrix_orthonormal k).toEuclideanLin_mul_transpose_eq_starProjection x]
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [basisThreeMatrix, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Counterexample refuting `lem:continuity_argument` (`aistats-version-supp.tex`):
`lrgmmMinGap S (L n) (x n)` (and the `l ≠ k` minimum over `L n \ {k}`) vanishes identically for
`S k = span{e_k}`, `L _ = Set.univ`, and `x _ = e₀ + e₁`, while
`Metric.infDist (x n) (lrgmmFrontier S (L n))` is strictly bounded below by `√(2 / 3) > 0`. -/
theorem erratum_continuity_argument :
    ¬ (∀ (d : ℕ) (κ : Type) [Fintype κ] [Nonempty κ]
        (r : κ → ℕ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ)
        (L : ℕ → Set κ) (x : ℕ → EuclideanSpace ℝ (Fin d)),
        0 < d → (∀ k, (U k).IsOrthonormalCols) → (∃ r₀ : ℕ, ∀ k, r k = r₀) →
        let S : κ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          fun k ↦ LinearMap.range (U k).toEuclideanLin
        (∀ n, (L n).Nonempty) → (∀ n, (L n).Nontrivial) →
        Tendsto (fun n ↦ lrgmmMinGap S (L n) (x n)) atTop (𝓝 0) →
        (∀ n k, (S k).starProjection (x n) ∈
            VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) (x n) →
          sInf ((fun l ↦ ‖x n - (S l).starProjection (x n)‖ ^ 2 -
            ‖x n - (S k).starProjection (x n)‖ ^ 2) '' (L n \ {k})) = 0) →
        Tendsto (fun n ↦ Metric.infDist (x n) (lrgmmFrontier S (L n))) atTop (𝓝 0)) := by
  intro h; let E := EuclideanSpace ℝ (Fin 3)
  let S : Fin 3 → Submodule ℝ E := fun k ↦ LinearMap.range (basisThreeMatrix k).toEuclideanLin
  let L : ℕ → Set (Fin 3) := fun _ ↦ Set.univ
  let x₀ : E := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  let x : ℕ → E := fun _ ↦ x₀
  have hx₀_coords : x₀ 0 = 1 ∧ x₀ 1 = 1 ∧ x₀ 2 = 0 :=
    ⟨by dsimp [x₀]; rw [PiLp.add_apply]; simp,
     by dsimp [x₀]; rw [PiLp.add_apply]; simp,
     by dsimp [x₀]; rw [PiLp.add_apply]; simp⟩
  have hsq_dists :
      ‖x₀ - (S 0).starProjection x₀‖ ^ 2 = 1 ∧
      ‖x₀ - (S 1).starProjection x₀‖ ^ 2 = 1 ∧
      ‖x₀ - (S 2).starProjection x₀‖ ^ 2 = 2 := by
    have h0 : x₀ - (S 0).starProjection x₀ = EuclideanSpace.single 1 (1 : ℝ) := by
      rw [basisThreeMatrix_proj 0 x₀, hx₀_coords.1, one_smul]
      ext i; fin_cases i <;> (dsimp [x₀]; rw [PiLp.sub_apply, PiLp.add_apply]; simp)
    have h1 : x₀ - (S 1).starProjection x₀ = EuclideanSpace.single 0 (1 : ℝ) := by
      rw [basisThreeMatrix_proj 1 x₀, hx₀_coords.2.1, one_smul]
      ext i; fin_cases i <;> (dsimp [x₀]; rw [PiLp.sub_apply, PiLp.add_apply]; simp)
    have h2 : x₀ - (S 2).starProjection x₀ = x₀ := by
      rw [basisThreeMatrix_proj 2 x₀, hx₀_coords.2.2, zero_smul, sub_zero]
    refine ⟨by rw [h0, norm_single_one, one_pow], by rw [h1, norm_single_one, one_pow], ?_⟩
    rw [h2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖x₀ 0‖ ^ 2 + ‖x₀ 1‖ ^ 2 + ‖x₀ 2‖ ^ 2 = 2
    rw [hx₀_coords.1, hx₀_coords.2.1, hx₀_coords.2.2]; norm_num
  have hinf_eq : (⨅ j : Fin 3, ‖x₀ - (S j).starProjection x₀‖ ^ 2) = 1 := by
    refine le_antisymm
      ((ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 0).trans_eq hsq_dists.1)
      (le_ciInf fun j ↦ ?_)
    fin_cases j
    · exact hsq_dists.1.ge
    · exact hsq_dists.2.1.ge
    · exact le_trans one_le_two hsq_dists.2.2.ge
  have hminGap : ∀ n : ℕ, lrgmmMinGap S (L n) (x n) = 0 := fun n ↦ by
    rw [lrgmmMinGap_def]
    refine le_antisymm (csInf_le (Set.Finite.bddBelow ((Set.toFinite (L n)).image _))
        ⟨0, Set.mem_univ _, by dsimp only [x]; rw [hsq_dists.1, hinf_eq, sub_self]⟩)
      (Real.sInf_nonneg fun _ ⟨l, _, hl⟩ ↦ hl ▸ sub_nonneg.mpr
        (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) l))
  have hnear : ∀ n (k : Fin 3),
      (S k).starProjection (x n) ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) (x n) →
      sInf ((fun l ↦ ‖x n - (S l).starProjection (x n)‖ ^ 2 -
        ‖x n - (S k).starProjection (x n)‖ ^ 2) '' (L n \ {k})) = 0 := by
    intro n k hk
    have hsq_le : ∀ l, ‖x₀ - (S k).starProjection x₀‖ ^ 2 ≤ ‖x₀ - (S l).starProjection x₀‖ ^ 2 :=
      fun l ↦ by
        have hmin := (VariationalAnalysis.mem_nearestPts_iff.mp hk).2 ((S l).starProjection x₀)
          (mem_lrgmmSubspaceUnion_iff.mpr ⟨l, Submodule.starProjection_apply_mem (S l) x₀⟩)
        simpa [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hmin 2
    refine le_antisymm (csInf_le (Set.Finite.bddBelow ((Set.toFinite _).image _)) ?_)
      (Real.sInf_nonneg fun _ ⟨l, _, hl⟩ ↦ hl ▸ sub_nonneg.mpr (hsq_le l))
    fin_cases k
    · exact ⟨1, ⟨Set.mem_univ _, by decide⟩, by
        dsimp only [x]; simp only [Fin.zero_eta]; rw [hsq_dists.1, hsq_dists.2.1, sub_self]⟩
    · exact ⟨0, ⟨Set.mem_univ _, by decide⟩, by
        dsimp only [x]; simp only [Fin.mk_one]; rw [hsq_dists.1, hsq_dists.2.1, sub_self]⟩
    · dsimp at hsq_le; linarith [hsq_le 0, hsq_dists.1, hsq_dists.2.2]
  have hgap_tend : Tendsto (fun n ↦ lrgmmMinGap S (L n) (x n)) atTop (𝓝 0) := by
    simp_rw [hminGap]; exact tendsto_const_nhds
  have hdist_tend := h 3 (Fin 3) (fun _ ↦ 1) basisThreeMatrix L x (by norm_num)
    basisThreeMatrix_orthonormal ⟨1, fun _ ↦ rfl⟩ (fun _ ↦ ⟨0, Set.mem_univ _⟩)
    (fun _ ↦ ⟨0, Set.mem_univ _, 1, Set.mem_univ _, by decide⟩) hgap_tend hnear
  have hfrontier_lower : ∀ v ∈ lrgmmFrontier S Set.univ, Real.sqrt (2 / 3) ≤ dist x₀ v := by
    intro v hv; rw [mem_lrgmmFrontier_iff] at hv
    have hres : ∀ k : Fin 3, ‖v - (S k).starProjection v‖ ^ 2 = ‖v‖ ^ 2 - (v k) ^ 2 := fun k ↦ by
      have hsub := Submodule.norm_sq_eq_add_norm_sq_starProjection v (S k)
      rw [Submodule.starProjection_orthogonal_val, basisThreeMatrix_proj k v, norm_smul,
        Real.norm_eq_abs, norm_single_one k, mul_one, sq_abs] at hsub
      rw [basisThreeMatrix_proj k v]; linarith
    have h01 : (v 0) ^ 2 = (v 1) ^ 2 := by
      linarith [hv 0 (Set.mem_univ _) 1, hv 1 (Set.mem_univ _) 0, hres 0, hres 1]
    have h02 : (v 0) ^ 2 = (v 2) ^ 2 := by
      linarith [hv 0 (Set.mem_univ _) 2, hv 2 (Set.mem_univ _) 0, hres 0, hres 2]
    have hsq_lower : 2 / 3 ≤ ‖x₀ - v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      change 2 / 3 ≤ ‖x₀ 0 - v 0‖ ^ 2 + ‖x₀ 1 - v 1‖ ^ 2 + ‖x₀ 2 - v 2‖ ^ 2
      rw [hx₀_coords.1, hx₀_coords.2.1, hx₀_coords.2.2, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
      set a : ℝ := |v 0|
      have hv0_le : v 0 ≤ a := le_abs_self _
      have h_abs : |v 1| = a := by rw [← Real.sqrt_sq_eq_abs, ← h01, Real.sqrt_sq_eq_abs]
      have hv1_le : v 1 ≤ a := (le_abs_self _).trans_eq h_abs
      have hsq0 : (v 0) ^ 2 = a ^ 2 := (sq_abs (v 0)).symm
      have hsq1 : (v 1) ^ 2 = a ^ 2 := by rw [← h01]; exact (sq_abs (v 0)).symm
      have hsq2 : (v 2) ^ 2 = a ^ 2 := by rw [← h02]; exact (sq_abs (v 0)).symm
      nlinarith [sq_nonneg (3 * a - 2)]
    rw [dist_eq_norm]
    exact (Real.sqrt_le_sqrt hsq_lower).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hlim_ge : Real.sqrt (2 / 3) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hdist_tend fun _ ↦
      (Metric.le_infDist ⟨0, zero_mem_lrgmmFrontier S _⟩).mpr hfrontier_lower
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3)]

end ErratumContinuityArgument

end Papers.arxiv_2509_20511
