module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06137.InfiniteDepthEquilibria
public import Papers.arxiv_2512_06137.MatrixLocalRates

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Infinite-Depth Metric Operator `𝒜_{∞, X}` and Matrix Entropy Smoothness

Smooth parametric-integral realization of the infinite-depth DLN metric operator
`𝒜_{∞, X}(P) = ∫₀¹ (X Xᵀ)^{1 - u} P (Xᵀ X)^u du`, SVD eigenbasis diagonalization, explicit
inverse operator `𝒜_{∞, X}⁻¹`, global `C^∞` smoothness of `S_∞(X)` across repeated singular
values on `GL_d(ℝ)`, and infinite-depth matrix free energy and gradient flow `matrixFlowInfRHS`
(`arXiv:2512.06137v1`, Remark 1.4 counterparts of Lemma 2.1 and Theorem 1.8).

(Infinite-depth Riemannian manifolds, singular-value submersion, and gradient-flow pushforward
appear in `InfiniteDepthSubmersion.lean`.)

## Main declarations

* `Papers.«arxiv-2512.06137».dlnMetricInfOpCLM`,
  `Papers.«arxiv-2512.06137».contDiffOn_dlnMetricInfOpCLM`,
  `Papers.«arxiv-2512.06137».dlnMetricInfOpCLM_svd_basis`,
  `Papers.«arxiv-2512.06137».dlnMetricInfInvOp`: smooth integral realization of `𝒜_{∞, X}`,
  SVD eigenbasis diagonalization, and explicit inverse on `GL_d(ℝ)`.
* `Papers.«arxiv-2512.06137».dlnEntropyInfMatrix`,
  `Papers.«arxiv-2512.06137».contDiffOn_dlnEntropyInfMatrix`,
  `Papers.«arxiv-2512.06137».freeEnergyInfMatrix`,
  `Papers.«arxiv-2512.06137».matrixFlowInfRHS`,
  `Papers.«arxiv-2512.06137».differentiableAt_matrixFlowInfRHS_of_c2`: infinite-depth matrix
  entropy smoothness across coincidences (`Theorem 1.8` counterpart) and matrix gradient flow.

## Source correspondence

* Remark 1.4 (`chen_kotwal_menon-v2.tex`, lines 296–309) applied to:
  - Lemma 2.1 (`\label{lem:spectral}`), Eq. `\label{eq:def-gN}`: `dlnMetricInfOpCLM`,
    `dlnMetricInfOpCLM_svd_basis`, `dlnMetricInfInvOp`, `dlnMetricInf_symm`, `dlnMetricInf_pos`.
  - Theorem 1.8 (`\label{thm:analyticity}`): `contDiffOn_dlnEntropyInfMatrix`.
  - Eqs. `\label{eq:main-grad}`, `\label{eq:dln-gf}`: `freeEnergyInfMatrix`, `matrixFlowInfRHS`.

## Formalization notes

None in this module (the Remark 1.4 counterexample to `thm:concavity-gap2` is proved in
`InfiniteDepthGeometry.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Bundle Filter Function Manifold Matrix MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff Topology

/-! ### 1. Operator-Norm Bridge for Joint `(X, u)` Smoothness of Matrix Fractional Powers -/

section L2Bridge

private lemma contDiffOn_posSemidefRpow_prod_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {L : E → Matrix (Fin d) (Fin d) ℝ} {r : ℝ → ℝ}
    {U : Set E} {V : Set ℝ}
    (hL : ∀ i j, ContDiffOn ℝ k (fun x ↦ L x i j) U)
    (hpd : ∀ x ∈ U, (L x).PosDef) (hr : ContDiffOn ℝ k r V) (i j : Fin d) :
    ContDiffOn ℝ k (fun p : E × ℝ ↦ Matrix.posSemidefRpow (r p.2) (L p.1) i j) (U ×ˢ V) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let e : Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] (Fin d → Fin d → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun M a b ↦ M a b, invFun := Matrix.of,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hL_mat : ContDiffOn ℝ k L U :=
    (e.symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun a ↦ contDiffOn_pi.mpr fun b ↦ hL a b)).congr fun _ _ ↦ rfl
  have hL_prod : ContDiffOn ℝ k (fun p : E × ℝ ↦ L p.1) (U ×ˢ V) :=
    hL_mat.comp contDiffOn_fst (fun _ hp ↦ hp.1)
  have hlog : ContDiffOn ℝ k (fun p : E × ℝ ↦ cfc Real.log (L p.1)) (U ×ˢ V) :=
    (Matrix.contDiffOn_cfc_log (n := Fin d) (𝕜 := ℝ) (k := k)).comp hL_prod
      (fun _ hp ↦ hpd _ hp.1)
  have hr_prod : ContDiffOn ℝ k (fun p : E × ℝ ↦ r p.2) (U ×ˢ V) :=
    hr.comp contDiffOn_snd (fun _ hp ↦ hp.2)
  have hsmul : ContDiffOn ℝ k (fun p : E × ℝ ↦ r p.2 • cfc Real.log (L p.1)) (U ×ˢ V) :=
    hr_prod.smul hlog
  have hexp : ContDiffOn ℝ k
      (fun p : E × ℝ ↦ NormedSpace.exp (r p.2 • cfc Real.log (L p.1))) (U ×ˢ V) :=
    (NormedSpace.contDiff_exp ℝ).comp_contDiffOn hsmul
  have hent : ContDiffOn ℝ k
      (fun p : E × ℝ ↦ NormedSpace.exp (r p.2 • cfc Real.log (L p.1)) i j) (U ×ˢ V) :=
    (contDiffOn_pi.mp ((contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hexp)) i)) j
  refine hent.congr fun p hp ↦ ?_
  have hp_pos := hpd p.1 hp.1
  rw [Matrix.posSemidefRpow_eq_rpow_of_posDef hp_pos (r p.2),
    Matrix.PosDef.rpow_eq_exp_smul_cfc_log hp_pos (r p.2)]

end L2Bridge

open scoped InnerProductSpace Manifold Matrix.Norms.Frobenius

/-! ### 2. Infinite-Depth Metric Operator `𝒜_{∞, X}` via Parametric Integral -/

private lemma posSemidef_transpose_mul_self_inf {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    (Xᵀ * X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ ?_⟩
  have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin d, (X *ᵥ v) i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  simp only [star_trivial]; rw [hdot]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private lemma posSemidef_mul_transpose_self_inf {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    (X * Xᵀ).PosSemidef := by
  simpa only [Matrix.transpose_transpose] using posSemidef_transpose_mul_self_inf Xᵀ

private lemma posDef_transpose_mul_self_inf {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) : (Xᵀ * X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial],
    fun v hv ↦ ?_⟩
  have hXv : X *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul X hX, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, (X *ᵥ v) i ≠ 0 := Function.ne_iff.mp hXv
  have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin d, (X *ᵥ v) i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  simp only [star_trivial]; rw [hdot]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

private lemma posDef_mul_transpose_self_inf {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) : (X * Xᵀ).PosDef := by
  have hXt : IsUnit (Xᵀ).det := by rwa [Matrix.det_transpose]
  simpa only [Matrix.transpose_transpose] using posDef_transpose_mul_self_inf hXt

private lemma continuous_sum_finset_metric {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_posSemidefRpow_param {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {r : ℝ → ℝ} (hr : Continuous r) (a b : Fin d) :
    Continuous (fun u : ℝ ↦ Matrix.posSemidefRpow (r u) A a b) := by
  have heq : (fun u : ℝ ↦ Matrix.posSemidefRpow (r u) A a b) = fun u : ℝ ↦ ∑ k : Fin d,
      ((if hA.isHermitian.eigenvalues k = 0 then (0 : ℝ)
          else (hA.isHermitian.eigenvalues k) ^ r u) *
        hA.isHermitian.eigenvectorUnitary a k * hA.isHermitian.eigenvectorUnitary b k) := by
    funext u; exact Matrix.posSemidefRpow_apply hA.isHermitian (r u) a b
  rw [heq]
  refine continuous_sum_finset_metric Finset.univ fun k _ ↦ ?_
  by_cases hk : hA.isHermitian.eigenvalues k = 0
  · simp only [hk, ↓reduceIte, zero_mul]
    exact continuous_const
  · simp only [hk, ↓reduceIte]
    have hcr : Continuous (fun u : ℝ ↦ (hA.isHermitian.eigenvalues k) ^ r u) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (Real.continuousAt_const_rpow hk).comp hr.continuousAt
    exact (hcr.mul continuous_const).mul continuous_const

private lemma continuous_dlnMetricInfOp_entry {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (a i j b : Fin d) :
    Continuous (fun u : ℝ ↦
      Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i *
        Matrix.posSemidefRpow u (Xᵀ * X) j b) :=
  (continuous_posSemidefRpow_param (posSemidef_mul_transpose_self_inf X)
    (continuous_const.sub continuous_id) a i).mul
    (continuous_posSemidefRpow_param (posSemidef_transpose_mul_self_inf X) continuous_id j b)

/-- Smooth parametric-integral realization of the infinite-depth DLN metric operator
`𝒜_{∞, X}(P) = ∫₀¹ (X Xᵀ)^{1 - u} P (Xᵀ X)^u du` as a continuous linear map
on `Matrix (Fin d) (Fin d) ℝ`. -/
def dlnMetricInfOpCLM (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
    (∫ u in Set.Ioc (0 : ℝ) 1,
      Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i *
        Matrix.posSemidefRpow u (Xᵀ * X) j b) •
      ((matrixEntryCLM d i j).smulRight (Matrix.single a b (1 : ℝ)))

private lemma integrable_sum_finset_metric {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun u ↦ ∑ a ∈ s, f a u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_finset_metric {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    (∫ u : ℝ, ∑ a ∈ s, f a u ∂μ) = ∑ a ∈ s, ∫ u : ℝ, f a u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hs : Integrable (fun u ↦ ∑ b ∈ s, f b u) μ :=
      integrable_sum_finset_metric s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Entrywise integral representation of `dlnMetricInfOpCLM d X P`. -/
theorem dlnMetricInfOpCLM_apply_entry (d : ℕ) (X P : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    (dlnMetricInfOpCLM d X P) a b =
      ∫ u in Set.Ioc (0 : ℝ) 1,
        (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) * P * Matrix.posSemidefRpow u (Xᵀ * X)) a b := by
  have hent : (dlnMetricInfOpCLM d X P) a b =
      ∑ i : Fin d, ∑ j : Fin d, P i j * ∫ u in Set.Ioc (0 : ℝ) 1,
        Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i * Matrix.posSemidefRpow u (Xᵀ * X) j b := by
    simp only [dlnMetricInfOpCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, matrixEntryCLM_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp; ring
      · intro c _ hc; simp [hc]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro r _ hr; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hint : ∀ i j : Fin d, IntegrableOn (fun u : ℝ ↦
      P i j * (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i *
        Matrix.posSemidefRpow u (Xᵀ * X) j b)) (Set.Ioc 0 1) := fun i j ↦
    ((continuous_const.mul
      (continuous_dlnMetricInfOp_entry X a i j b)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_row : ∀ i : Fin d, IntegrableOn (fun u : ℝ ↦
      ∑ j : Fin d, P i j * (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i *
        Matrix.posSemidefRpow u (Xᵀ * X) j b)) (Set.Ioc 0 1) := fun i ↦
    integrable_sum_finset_metric Finset.univ fun j _ ↦ hint i j
  rw [hent]
  simp_rw [← integral_const_mul]
  have hinner : ∀ i : Fin d,
      (∫ u in Set.Ioc (0 : ℝ) 1, ∑ j : Fin d,
        P i j * (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i *
          Matrix.posSemidefRpow u (Xᵀ * X) j b)) =
      ∑ j : Fin d, ∫ u in Set.Ioc (0 : ℝ) 1,
        P i j * (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i *
          Matrix.posSemidefRpow u (Xᵀ * X) j b) := fun i ↦
    integral_sum_finset_metric Finset.univ fun j _ ↦ hint i j
  rw [Finset.sum_congr rfl fun i _ ↦ (hinner i).symm,
    ← integral_sum_finset_metric Finset.univ fun i _ ↦ hint_row i]
  refine congrArg (fun f : ℝ → ℝ ↦ ∫ u in Set.Ioc (0 : ℝ) 1, f u) (funext fun u ↦ ?_)
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma contDiff_matrixEntry_inf (d : ℕ) (r c : Fin d) :
    ContDiff ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X r c) := by
  have heq : (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X r c) = matrixEntryCLM d r c :=
    funext fun X ↦ (matrixEntryCLM_apply d r c X).symm
  rw [heq]; exact (matrixEntryCLM d r c).contDiff

/-- Global `C^∞` smoothness of `dlnMetricInfOpCLM d` on `invertibleMatricesOpen d`. -/
theorem contDiffOn_dlnMetricInfOpCLM (d : ℕ) :
    ContDiffOn ℝ ∞ (dlnMetricInfOpCLM d) (invertibleMatricesOpen d : Set _) := by
  let U : Set (Matrix (Fin d) (Fin d) ℝ) := (invertibleMatricesOpen d : Set _)
  have hXXt : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (X * Xᵀ) i j) U :=
    fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffOn.sum fun m _ ↦
        (contDiff_matrixEntry_inf d i m).contDiffOn.mul (contDiff_matrixEntry_inf d j m).contDiffOn
  have hXtX : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (Xᵀ * X) i j) U :=
    fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffOn.sum fun m _ ↦
        (contDiff_matrixEntry_inf d m i).contDiffOn.mul (contDiff_matrixEntry_inf d m j).contDiffOn
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Matrix (Fin d) (Fin d) ℝ × ℝ ↦
      Matrix.posSemidefRpow (1 - p.2) (p.1 * p.1ᵀ) a i) (U ×ˢ Set.Icc 0 1) :=
    contDiffOn_posSemidefRpow_prod_apply (k := ∞) hXXt
      (fun _ hX ↦ posDef_mul_transpose_self_inf (mem_invertibleMatricesOpen_iff.mp hX))
      (contDiffOn_const.sub contDiffOn_id) a i
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Matrix (Fin d) (Fin d) ℝ × ℝ ↦
      Matrix.posSemidefRpow p.2 (p.1ᵀ * p.1) j b) (U ×ˢ Set.Icc 0 1) :=
    contDiffOn_posSemidefRpow_prod_apply (k := ∞) hXtX
      (fun _ hX ↦ posDef_transpose_mul_self_inf (mem_invertibleMatricesOpen_iff.mp hX))
      contDiffOn_id j b
  have hparam : ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦
      ∫ u in Set.Ioc (0 : ℝ) 1,
        Matrix.posSemidefRpow (1 - u) (X * Xᵀ) a i * Matrix.posSemidefRpow u (Xᵀ * X) j b) U :=
    (h1.mul h2).parametric_integral (invertibleMatricesOpen d).isOpen isCompact_Icc (n := ⊤)
      Set.Ioc_subset_Icc_self (Real.volume_Ioc ▸ ENNReal.ofReal_lt_top).ne
  exact hparam.smul contDiffOn_const

/-- Symmetry `dlnMetricInfWeight a b = dlnMetricInfWeight b a`. -/
theorem dlnMetricInfWeight_symm (a b : ℝ) : dlnMetricInfWeight a b = dlnMetricInfWeight b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [dlnMetricInfWeight_of_ne hab, dlnMetricInfWeight_of_ne (Ne.symm hab)]
    rw [show Real.log (b ^ 2) - Real.log (a ^ 2) = -(Real.log (a ^ 2) - Real.log (b ^ 2)) by ring,
      show b ^ 2 - a ^ 2 = -(a ^ 2 - b ^ 2) by ring, neg_div_neg_eq]

/-- Strict positivity `0 < dlnMetricInfWeight a b` for `0 < a, b`. -/
theorem dlnMetricInfWeight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < dlnMetricInfWeight a b := by
  by_cases hab : a = b
  · subst hab; rw [dlnMetricInfWeight_self]; positivity
  · rw [dlnMetricInfWeight_of_ne hab]
    have hsq : a ^ 2 ≠ b ^ 2 := fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    rcases lt_or_gt_of_ne hsq with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log (sq_pos_of_pos ha) hlt))
        (sub_neg.mpr hlt)
    · exact div_pos (sub_pos.mpr (Real.log_lt_log (sq_pos_of_pos hb) hgt)) (sub_pos.mpr hgt)

private lemma integral_rpow_pair_eq_inv_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Set.Ioc (0 : ℝ) 1, a ^ (2 * (1 - u)) * b ^ (2 * u) =
      (dlnMetricInfWeight a b)⁻¹ := by
  rw [← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  by_cases hab : a = b
  · subst hab
    rw [dlnMetricInfWeight_self, ← Real.rpow_neg ha.le, neg_neg, Real.rpow_two]
    have heq : (fun u : ℝ ↦ a ^ (2 * (1 - u)) * a ^ (2 * u)) = fun _ : ℝ ↦ a ^ (2 : ℝ) := by
      funext u; rw [← Real.rpow_add ha]; congr 1; ring
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      Real.rpow_two]
  · rw [dlnMetricInfWeight_of_ne hab]
    set c : ℝ := Real.log (b ^ 2) - Real.log (a ^ 2)
    have hsq : a ^ 2 ≠ b ^ 2 := fun h ↦ hab ((sq_eq_sq₀ ha.le hb.le).mp h)
    have hc : c ≠ 0 := sub_ne_zero.mpr fun h ↦
      hsq ((Real.log_injOn_pos (sq_pos_of_pos hb) (sq_pos_of_pos ha)) h).symm
    have heq : (fun u : ℝ ↦ a ^ (2 * (1 - u)) * b ^ (2 * u)) =
        fun u : ℝ ↦ a ^ 2 * Real.exp (u * c) := by
      funext u
      rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
        show a ^ (2 : ℕ) = Real.exp (Real.log (a ^ 2)) from (Real.exp_log (sq_pos_of_pos ha)).symm,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [c]; rw [Real.log_pow, Real.log_pow]; push_cast; ring
    rw [heq]
    let F : ℝ → ℝ := fun u ↦ (a ^ 2 / c) * Real.exp (u * c)
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (a ^ 2 * Real.exp (u * c)) u := fun u _ ↦ by
      have hd := (((hasDerivAt_id u).mul_const c).exp).const_mul (a ^ 2 / c)
      refine hd.congr_deriv ?_
      simp only [id_eq]; field_simp [hc]
    have hint : IntervalIntegrable (fun u : ℝ ↦ a ^ 2 * Real.exp (u * c)) volume 0 1 :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    dsimp only [F]
    have hexp_c : Real.exp (1 * c) = b ^ 2 / a ^ 2 := by
      rw [one_mul]; dsimp only [c]
      rw [Real.exp_sub, Real.exp_log (sq_pos_of_pos hb), Real.exp_log (sq_pos_of_pos ha)]
    rw [hexp_c, zero_mul, Real.exp_zero, mul_one, inv_div]
    have hc_eq : Real.log (a ^ 2) - Real.log (b ^ 2) = -c := by dsimp only [c]; ring
    rw [hc_eq]
    field_simp [ha.ne', hc]
    ring

/-- Infinite-depth SVD eigenvalue of `dlnMetricInfOpCLM d X`:
`𝒜_{∞, X}(E_{kl}) = (dlnMetricInfWeight (σ_k) (σ_l))⁻¹ E_{kl}`. -/
theorem dlnMetricInfOpCLM_svd_basis {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det)
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X) (k l : Fin d) :
    dlnMetricInfOpCLM d X (svdBasisElem D k l) =
      (dlnMetricInfWeight (singularValues X k) (singularValues X l))⁻¹ •
        svdBasisElem D k l := by
  let σ := singularValues X
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX)
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
  have hSigma : D.sigmaMatrix = Matrix.diagonal σ := by
    ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); simp [hij, hval]
  have hXeval : X = D.U * Matrix.diagonal σ * D.Vᵀ := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSigma]
  have hXXt : X * Xᵀ = D.U * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Uᵀ := by
    calc X * Xᵀ = D.U * (Matrix.diagonal σ * (D.Vᵀ * D.V) * Matrix.diagonal σ) * D.Uᵀ := by
          rw [hXeval]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Uᵀ := by
          rw [hVgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [sq]
  have hXtX : Xᵀ * X = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
    calc Xᵀ * X = D.V * (Matrix.diagonal σ * (D.Uᵀ * D.U) * Matrix.diagonal σ) * D.Vᵀ := by
          rw [hXeval]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
          rw [hUgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [sq]
  ext a b
  rw [dlnMetricInfOpCLM_apply_entry, Matrix.smul_apply, smul_eq_mul]
  have hintegrand : ∀ u : ℝ,
      Matrix.posSemidefRpow (1 - u) (X * Xᵀ) * svdBasisElem D k l *
          Matrix.posSemidefRpow u (Xᵀ * X) =
        (σ k ^ (2 * (1 - u)) * σ l ^ (2 * u)) • svdBasisElem D k l := fun u ↦ by
    rw [hXXt, hXtX, posSemidefRpow_orthogonal_conj_diagonal_sq hD.1 hσ_pos,
      posSemidefRpow_orthogonal_conj_diagonal_sq hD.2.1 hσ_pos, svdBasisElem_eq_mul_single]
    let d₁ : Fin d → ℝ := fun i ↦ σ i ^ (2 * (1 - u))
    let d₂ : Fin d → ℝ := fun j ↦ σ j ^ (2 * u)
    have hmid : Matrix.diagonal d₁ * Matrix.single k l (1 : ℝ) * Matrix.diagonal d₂ =
        (d₁ k * d₂ l) • Matrix.single k l (1 : ℝ) := by
      ext r c
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases hrc : k = r ∧ l = c
      · rcases hrc with ⟨rfl, rfl⟩; simp
      · simp [hrc]
    calc (D.U * Matrix.diagonal d₁ * D.Uᵀ) * (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ) *
          (D.V * Matrix.diagonal d₂ * D.Vᵀ)
        = D.U * (Matrix.diagonal d₁ * (D.Uᵀ * D.U) * Matrix.single k l (1 : ℝ) *
            (D.Vᵀ * D.V) * Matrix.diagonal d₂) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal d₁ * Matrix.single k l (1 : ℝ) * Matrix.diagonal d₂) * D.Vᵀ := by
          rw [hUgram, hVgram, Matrix.mul_one, Matrix.mul_one]
      _ = (d₁ k * d₂ l) • (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ) := by
          rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hintegrand, Matrix.smul_apply, smul_eq_mul, integral_mul_const]
  rw [integral_rpow_pair_eq_inv_weight (hσ_pos k) (hσ_pos l)]

/-- Action of `dlnMetricInfOpCLM d X` in any full SVD `D` of invertible `X`. -/
theorem dlnMetricInfOpCLM_eq_svd {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det)
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD X) (P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInfOpCLM d X P =
      ∑ k : Fin d, ∑ l : Fin d,
        ((dlnMetricInfWeight (singularValues X k) (singularValues X l))⁻¹ *
          (D.Uᵀ * P * D.V) k l) • svdBasisElem D k l := by
  conv_lhs => rw [eq_sum_svdBasisElem hD.1 hD.2.1 P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, dlnMetricInfOpCLM_svd_basis hX hD k l, smul_smul, mul_comm]

/-- Inverse infinite-depth DLN metric operator `𝒜_{∞, X}⁻¹ : 𝕄_d →ₗ[ℝ] 𝕄_d`. -/
def dlnMetricInfInvOp (d : ℕ) (X : GL (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun Z :=
    let D := Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
    let σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
    ∑ k : Fin d, ∑ l : Fin d,
      (dlnMetricInfWeight (σ k) (σ l) * (D.Uᵀ * Z * D.V) k l) • svdBasisElem D k l
  map_add' Z₁ Z₂ := by
    dsimp only; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← add_smul]; congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring
  map_smul' c Z := by
    dsimp only [RingHom.id_apply]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]; congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring

/-- Expansion of `dlnMetricInfInvOp d X Z` in the canonical SVD basis. -/
theorem dlnMetricInfInvOp_apply (d : ℕ) (X : GL (Fin d) ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInfInvOp d X Z =
      ∑ k : Fin d, ∑ l : Fin d,
        (dlnMetricInfWeight (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k)
            (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l) *
          ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ * Z *
            (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V) k l) •
          svdBasisElem (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) k l := by rfl

/-- Right inverse identity `𝒜_{∞, X} (𝒜_{∞, X}⁻¹ Z) = Z` on `GL (Fin d) ℝ`. -/
theorem dlnMetricInfOpCLM_dlnMetricInfInvOp (d : ℕ) (X : GL (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInfOpCLM d (X : Matrix (Fin d) (Fin d) ℝ) (dlnMetricInfInvOp d X Z) = Z := by
  have hX : IsUnit (X : Matrix (Fin d) (Fin d) ℝ).det :=
    isUnit_iff_exists_inv.mpr ⟨((X⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).det, by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]⟩
  have hD := Matrix.isFullSVD_canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
  have hσ_pos : ∀ k, 0 < singularValues (X : Matrix (Fin d) (Fin d) ℝ) k :=
    singularValues_pos_of_gl X
  rw [dlnMetricInfInvOp_apply, map_sum]
  conv_rhs => rw [eq_sum_svdBasisElem hD.1 hD.2.1 Z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, dlnMetricInfOpCLM_svd_basis hX hD, smul_smul]
  congr 1
  rw [mul_right_comm, mul_inv_cancel₀ (dlnMetricInfWeight_pos (hσ_pos k) (hσ_pos l)).ne', one_mul]

/-- Left inverse identity `𝒜_{∞, X}⁻¹ (𝒜_{∞, X} P) = P` on `GL (Fin d) ℝ`. -/
theorem dlnMetricInfInvOp_dlnMetricInfOpCLM (d : ℕ) (X : GL (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInfInvOp d X (dlnMetricInfOpCLM d (X : Matrix (Fin d) (Fin d) ℝ) P) = P := by
  have hX : IsUnit (X : Matrix (Fin d) (Fin d) ℝ).det :=
    isUnit_iff_exists_inv.mpr ⟨((X⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).det, by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]⟩
  have hD := Matrix.isFullSVD_canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
  have hσ_pos : ∀ k, 0 < singularValues (X : Matrix (Fin d) (Fin d) ℝ) k :=
    singularValues_pos_of_gl X
  rw [dlnMetricInfOpCLM_eq_svd hX hD P, map_sum]
  conv_rhs => rw [eq_sum_svdBasisElem hD.1 hD.2.1 P]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, dlnMetricInfInvOp_apply]
  have hdiag : ∑ a : Fin d, ∑ b : Fin d,
      (dlnMetricInfWeight (singularValues (X : Matrix (Fin d) (Fin d) ℝ) a)
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) b) *
        ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ *
          svdBasisElem (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) k l *
          (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V) a b) •
        svdBasisElem (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) a b =
      dlnMetricInfWeight (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k)
        (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l) •
        svdBasisElem (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) k l := by
    have hUV : ∀ a b : Fin d,
        ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ *
          svdBasisElem (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) k l *
          (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V) a b =
        if k = a ∧ l = b then 1 else 0 := fun a b ↦ by
      rw [svdBasisElem_eq_mul_single]
      have hmid : (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ *
          ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).U *
            Matrix.single k l (1 : ℝ) *
            (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Vᵀ) *
          (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V =
          Matrix.single k l (1 : ℝ) := by
        calc _ = ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ *
              (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).U) *
              Matrix.single k l (1 : ℝ) *
              ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Vᵀ *
              (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.single k l (1 : ℝ) := by
                rw [(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1,
                  (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1,
                  Matrix.one_mul, Matrix.mul_one]
      rw [hmid, Matrix.single_apply]
    simp_rw [hUV]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hl; exact False.elim (hl (Finset.mem_univ l))
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hdiag, smul_smul]
  congr 1
  rw [mul_right_comm, inv_mul_cancel₀ (dlnMetricInfWeight_pos (hσ_pos k) (hσ_pos l)).ne', one_mul]

private lemma trace_transpose_mul_sum_svdBasisElem_inf {d : ℕ} (D : Matrix.FullSVD d d)
    (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → Fin d → ℝ) :
    (Mᵀ * ∑ k : Fin d, ∑ l : Fin d, c k l • svdBasisElem D k l).trace =
      ∑ k : Fin d, ∑ l : Fin d, c k l * (D.Uᵀ * M * D.V) k l := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, svdBasisElem_eq_mul_single]
  have htr : (Mᵀ * (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ)).trace = (D.Uᵀ * M * D.V) k l := by
    calc (Mᵀ * (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ)).trace
        = (D.Vᵀ * (Mᵀ * D.U * Matrix.single k l (1 : ℝ))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ((D.Uᵀ * M * D.V)ᵀ * Matrix.single k l (1 : ℝ)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (D.Uᵀ * M * D.V) k l := by
          set W := D.Uᵀ * M * D.V
          rw [Matrix.trace, Finset.sum_eq_single l]
          · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single k]
            · simp [Matrix.transpose_apply]
            · intro a _ ha; simp [ha.symm]
            · intro hk; exact False.elim (hk (Finset.mem_univ k))
          · intro b _ hb
            rw [Matrix.diag_apply, Matrix.mul_apply]
            exact Finset.sum_eq_zero fun a _ ↦ by simp [hb.symm]
          · intro hl; exact False.elim (hl (Finset.mem_univ l))
  rw [htr]

/-- Trace inner product representation `dlnMetricInf d X Z₁ Z₂ = Tr(Z₁ᵀ 𝒜_{∞, X}⁻¹ Z₂)`. -/
theorem dlnMetricInf_eq_trace_dlnMetricInfInvOp (d : ℕ) (X : GL (Fin d) ℝ)
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInf d X Z₁ Z₂ = (Z₁ᵀ * dlnMetricInfInvOp d X Z₂).trace := by
  rw [dlnMetricInf_def, dlnMetricInfInvOp_apply, trace_transpose_mul_sum_svdBasisElem_inf]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Symmetry of `dlnMetricInf d X`. -/
theorem dlnMetricInf_symm (d : ℕ) (X : GL (Fin d) ℝ) (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInf d X Z₁ Z₂ = dlnMetricInf d X Z₂ Z₁ := by
  rw [dlnMetricInf_def, dlnMetricInf_def]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Positive definiteness of `dlnMetricInf d X` on `𝕄_d` for any `X : GL (Fin d) ℝ`. -/
theorem dlnMetricInf_pos {d : ℕ} (X : GL (Fin d) ℝ) {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z ≠ 0) :
    0 < dlnMetricInf d X Z Z := by
  let D := Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
  have hD := Matrix.isFullSVD_canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
  let σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
  have hσ_pos : ∀ k, 0 < σ k := singularValues_pos_of_gl X
  let W := D.Uᵀ * Z * D.V
  have hWne : W ≠ 0 := by
    intro h0; apply hZ
    rw [eq_sum_svdBasisElem hD.1 hD.2.1 Z]
    change ∑ k : Fin d, ∑ l : Fin d, W k l • svdBasisElem D k l = 0
    simp [h0]
  obtain ⟨k₀, l₀, hkl₀⟩ : ∃ k l, W k l ≠ 0 := by
    by_contra hall; push Not at hall; exact hWne (Matrix.ext hall)
  rw [dlnMetricInf_def]
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ ∑ l : Fin d,
      dlnMetricInfWeight (σ k) (σ l) * W k l * W k l := fun k _ ↦
    Finset.sum_nonneg fun l _ ↦ by
      rw [mul_assoc]; exact mul_nonneg (dlnMetricInfWeight_pos (hσ_pos k) (hσ_pos l)).le
        (mul_self_nonneg _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ k₀))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (dlnMetricInfWeight_pos (hσ_pos k₀) (hσ_pos l)).le
      (mul_self_nonneg _)) (Finset.mem_univ l₀))
  rw [mul_assoc]
  exact mul_pos (dlnMetricInfWeight_pos (hσ_pos k₀) (hσ_pos l₀)) (mul_self_pos.mpr hkl₀)

/-! ### 3. Matrix Infinite-Depth Entropy `S_∞(X)`, Smoothness, and Matrix Flow -/

/-- Renormalized infinite-depth entropy `S_∞(X) = dlnEntropyInfChamber d (singularValues X)` on
`Matrix (Fin d) (Fin d) ℝ`. -/
def dlnEntropyInfMatrix (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  dlnEntropyInfChamber d (singularValues X)

theorem dlnEntropyInfMatrix_def (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    dlnEntropyInfMatrix d X = dlnEntropyInfChamber d (singularValues X) := by rfl

/-- Left and right orthogonal invariance of `dlnEntropyInfMatrix d`. -/
theorem dlnEntropyInfMatrix_orthogonal_mul (d : ℕ) {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    dlnEntropyInfMatrix d (U * X * V) = dlnEntropyInfMatrix d X := by
  simp only [dlnEntropyInfMatrix_def, singularValues_orthogonal_mul hU hV]

private lemma det_dlnMetricInfOpCLM_eq {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    LinearMap.det (dlnMetricInfOpCLM d X).toLinearMap =
      (Xᵀ * X).det *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
          (dlnMetricInfWeight (singularValues X i) (singularValues X j))⁻¹) ^ 2 := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  let σ := singularValues X
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX)
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
  have hVorth : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hD.2.1
  let e : Module.Basis (Fin d × Fin d) ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    Module.Basis.ofEquivFun
      { toFun := fun M p ↦ (D.Uᵀ * M * D.V) p.1 p.2
        invFun := fun c ↦ ∑ k : Fin d, ∑ l : Fin d, c (k, l) • svdBasisElem D k l
        map_add' := fun A B ↦ by ext ⟨k, l⟩; simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r A ↦ by ext ⟨k, l⟩; simp
        left_inv := fun M ↦ (eq_sum_svdBasisElem hD.1 hD.2.1 M).symm
        right_inv := fun c ↦ by
          ext ⟨k, l⟩
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            svdBasisElem_eq_mul_single]
          have hterm : ∀ a b : Fin d,
              (D.Uᵀ * (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) * D.V) =
                Matrix.single a b (1 : ℝ) := fun a b ↦ by
            calc D.Uᵀ * (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) * D.V
                = (D.Uᵀ * D.U) * Matrix.single a b (1 : ℝ) * (D.Vᵀ * D.V) := by
                  simp only [Matrix.mul_assoc]
              _ = Matrix.single a b (1 : ℝ) := by
                  rw [hUgram, hVgram, Matrix.one_mul, Matrix.mul_one]
          simp only [hterm, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single l]
            · simp
            · intro b _ hb; simp [hb]
            · intro hl; exact False.elim (hl (Finset.mem_univ l))
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
          · intro hk; exact False.elim (hk (Finset.mem_univ k)) }
  have he_apply : ∀ k l, e (k, l) = svdBasisElem D k l := fun k l ↦ by
    apply e.repr.injective; ext ⟨a, b⟩; rw [e.repr_self, Finsupp.single_apply]
    change (if (k, l) = (a, b) then (1 : ℝ) else 0) = (D.Uᵀ * svdBasisElem D k l * D.V) a b
    have hmid : D.Uᵀ * svdBasisElem D k l * D.V = Matrix.single k l (1 : ℝ) := by
      rw [svdBasisElem_eq_mul_single]
      calc D.Uᵀ * (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * Matrix.single k l (1 : ℝ) * (D.Vᵀ * D.V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.single k l (1 : ℝ) := by rw [hUgram, hVgram, Matrix.one_mul, Matrix.mul_one]
    rw [hmid, Matrix.single_apply]
    by_cases ha : k = a <;> by_cases hb : l = b <;> simp [ha, hb, Prod.ext_iff]
  let w : Fin d × Fin d → ℝ := fun p ↦ (dlnMetricInfWeight (σ p.1) (σ p.2))⁻¹
  have hmat : LinearMap.toMatrix e e (dlnMetricInfOpCLM d X).toLinearMap = Matrix.diagonal w := by
    ext p q
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change e.repr (dlnMetricInfOpCLM d X (e q)) p = if p = q then w p else 0
    rw [he_apply q.1 q.2, dlnMetricInfOpCLM_svd_basis hX hD q.1 q.2, map_smul, Finsupp.smul_apply,
      smul_eq_mul, ← he_apply q.1 q.2, e.repr_self, Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp [w, σ]
    · simp [Ne.symm hpq, hpq]
  have hdet : LinearMap.det (dlnMetricInfOpCLM d X).toLinearMap = ∏ p : Fin d × Fin d, w p := by
    rw [← LinearMap.det_toMatrix e, hmat, Matrix.det_diagonal]
  have hXtX_det : (Xᵀ * X).det = ∏ i : Fin d, σ i ^ 2 := by
    have hSigma : D.sigmaMatrix = Matrix.diagonal σ := by
      ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); simp [hij, hval]
    have hXeval : X = D.U * Matrix.diagonal σ * D.Vᵀ := by
      rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSigma]
    have hXtX : Xᵀ * X = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
      calc Xᵀ * X = D.V * (Matrix.diagonal σ * (D.Uᵀ * D.U) * Matrix.diagonal σ) * D.Vᵀ := by
            rw [hXeval]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
            rw [hUgram, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [sq]
    have hVdet : D.V.det * (D.Vᵀ).det = 1 := by rw [← Matrix.det_mul, hVorth, Matrix.det_one]
    rw [hXtX, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm _ (D.Vᵀ).det, ← mul_assoc,
      hVdet, one_mul, Matrix.det_diagonal]
  have hdiag_prod : (∏ i : Fin d, w (i, i)) = (Xᵀ * X).det := by
    have hterm : ∀ i : Fin d, w (i, i) = σ i ^ 2 := fun i ↦ by
      dsimp only [w]
      rw [dlnMetricInfWeight_self, ← Real.rpow_neg (hσ_pos i).le, neg_neg, Real.rpow_two]
    simp_rw [hterm, hXtX_det]
  have hoff_prod :
      (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, w (i, j)) =
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j)) ^ 2 := by
    have hsplit : ∀ i : Fin d, Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := fun i ↦ by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    have hdisj : ∀ i : Fin d, Disjoint (Finset.Ioi i) (Finset.Iio i) := fun i ↦
      Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        lt_asymm (Finset.mem_Ioi.mp hm1) (Finset.mem_Iio.mp hm2)
    have hcomm : (∏ i : Fin d, ∏ j ∈ Finset.Iio i, w (i, j)) =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j) := by
      have h1 : ∀ i : Fin d, (∏ j ∈ Finset.Iio i, w (i, j)) =
          ∏ j : Fin d, if j < i then w (i, j) else 1 := fun i ↦ by
        rw [← Finset.prod_filter]; congr 1; ext j; simp
      have h2 : ∀ i : Fin d, (∏ j ∈ Finset.Ioi i, w (i, j)) =
          ∏ j : Fin d, if i < j then w (i, j) else 1 := fun i ↦ by
        rw [← Finset.prod_filter]; congr 1; ext j; simp
      simp_rw [h1, h2]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [w, dlnMetricInfWeight_symm]
    calc (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, w (i, j))
        = (∏ i : Fin d, (∏ j ∈ Finset.Ioi i, w (i, j)) * (∏ j ∈ Finset.Iio i, w (i, j))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← hsplit i, Finset.prod_union (hdisj i)]
      _ = (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j)) *
            (∏ i : Fin d, ∏ j ∈ Finset.Iio i, w (i, j)) := Finset.prod_mul_distrib
      _ = (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, w (i, j)) ^ 2 := by rw [hcomm, sq]
  rw [hdet, Fintype.prod_prod_type]
  have hrow : ∀ i : Fin d, (∏ j : Fin d, w (i, j)) =
      w (i, i) * ∏ j ∈ Finset.univ.erase i, w (i, j) := fun i ↦
    (Finset.mul_prod_erase Finset.univ (fun j ↦ w (i, j)) (Finset.mem_univ i)).symm
  simp_rw [hrow, Finset.prod_mul_distrib, hdiag_prod, hoff_prod]; rfl

private lemma inv_dlnMetricInfWeight_eq {a b : ℝ} (ha : 0 < a) :
    (dlnMetricInfWeight a b)⁻¹ =
      if a = b then a ^ 2 else (a ^ 2 - b ^ 2) / (Real.log (a ^ 2) - Real.log (b ^ 2)) := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, dlnMetricInfWeight_self, ← Real.rpow_neg ha.le, neg_neg, Real.rpow_two]
  · simp only [hab, ↓reduceIte, dlnMetricInfWeight_of_ne hab, inv_div]

/-- Global `C^∞` smoothness of `dlnEntropyInfMatrix d` across repeated singular values on
`invertibleMatricesOpen d` (**Theorem 1.8 infinite-depth counterpart**). -/
theorem contDiffOn_dlnEntropyInfMatrix (d : ℕ) :
    ContDiffOn ℝ ∞ (dlnEntropyInfMatrix d) (invertibleMatricesOpen d : Set _) := by
  let g : Matrix (Fin d) (Fin d) ℝ → ℝ := fun X ↦
    (1 / 4 : ℝ) * (Real.log (LinearMap.det (dlnMetricInfOpCLM d X).toLinearMap) -
      Real.log ((Xᵀ * X).det))
  have hXtX_pos : ∀ X : Matrix (Fin d) (Fin d) ℝ, X ∈ invertibleMatricesOpen d →
      0 < (Xᵀ * X).det := fun X hX ↦ by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp (mem_invertibleMatricesOpen_iff.mp hX))
  have hdet_pos : ∀ X : Matrix (Fin d) (Fin d) ℝ, X ∈ invertibleMatricesOpen d →
      0 < LinearMap.det (dlnMetricInfOpCLM d X).toLinearMap := fun X hX ↦ by
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    rw [det_dlnMetricInfOpCLM_eq hX']
    have hσ_pos : ∀ i, 0 < singularValues X i :=
      singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX')
    refine mul_pos (hXtX_pos X hX) (sq_pos_of_pos ?_)
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      inv_pos.mpr (dlnMetricInfWeight_pos (hσ_pos i) (hσ_pos j))
  have hS_eq : ∀ X ∈ (invertibleMatricesOpen d : Set _), dlnEntropyInfMatrix d X = g X := by
    intro X hX
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    have hσ_pos : ∀ i, 0 < singularValues X i :=
      singularValues_pos_of_gl (Matrix.nonsingInvUnit X hX')
    have hprod_pos : 0 < ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        (dlnMetricInfWeight (singularValues X i) (singularValues X j))⁻¹ :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
        inv_pos.mpr (dlnMetricInfWeight_pos (hσ_pos i) (hσ_pos j))
    have hlog_det : Real.log (LinearMap.det (dlnMetricInfOpCLM d X).toLinearMap) =
        Real.log ((Xᵀ * X).det) + 2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          Real.log ((dlnMetricInfWeight (singularValues X i) (singularValues X j))⁻¹) := by
      rw [det_dlnMetricInfOpCLM_eq hX', Real.log_mul (hXtX_pos X hX).ne'
          (sq_pos_of_pos hprod_pos).ne', Real.log_pow,
        Real.log_prod fun i _ ↦ (Finset.prod_pos fun j _ ↦
          inv_pos.mpr (dlnMetricInfWeight_pos (hσ_pos i) (hσ_pos j))).ne']
      simp_rw [Real.log_prod fun j _ ↦
        (inv_pos.mpr (dlnMetricInfWeight_pos (hσ_pos _) (hσ_pos j))).ne']
      push_cast; ring
    rw [dlnEntropyInfMatrix_def, dlnEntropyInfChamber_def]
    dsimp only [g]
    rw [hlog_det]
    have hsum_eq : ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          Real.log ((dlnMetricInfWeight (singularValues X i) (singularValues X j))⁻¹) =
        ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          Real.log (if singularValues X i = singularValues X j then singularValues X i ^ 2
            else (singularValues X i ^ 2 - singularValues X j ^ 2) /
              (Real.log (singularValues X i ^ 2) - Real.log (singularValues X j ^ 2))) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inv_dlnMetricInfWeight_eq (hσ_pos i)]
    rw [hsum_eq]; ring
  have h1 : ContDiffOn ℝ ∞ (fun X ↦ Real.log (LinearMap.det (dlnMetricInfOpCLM d X).toLinearMap))
      (invertibleMatricesOpen d : Set _) :=
    (Real.contDiffOn_log.comp ((ContinuousLinearMap.contDiff_det (𝕜 := ℝ)).comp_contDiffOn
      (contDiffOn_dlnMetricInfOpCLM d))) fun X hX ↦ (hdet_pos X hX).ne'
  have hXtX_smooth : ContDiff ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ (Xᵀ * X).det) := by
    refine ContDiff.matrix_det fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun m _ ↦
      (contDiff_matrixEntry_inf d m i).mul (contDiff_matrixEntry_inf d m j)
  have h2 : ContDiffOn ℝ ∞ (fun X : Matrix (Fin d) (Fin d) ℝ ↦ Real.log ((Xᵀ * X).det))
      (invertibleMatricesOpen d : Set _) :=
    (Real.contDiffOn_log.comp hXtX_smooth.contDiffOn) fun X hX ↦ (hXtX_pos X hX).ne'
  exact (contDiffOn_const.mul (h1.sub h2)).congr hS_eq

/-- Infinite-depth free energy `F_β^∞(X) = E(X) - β⁻¹ S_∞(X)` on `Matrix (Fin d) (Fin d) ℝ`. -/
def freeEnergyInfMatrix (E : SpectralEnergy) (d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  E.evalMatrix X - β⁻¹ * dlnEntropyInfMatrix d X

theorem freeEnergyInfMatrix_def (E : SpectralEnergy) (d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    freeEnergyInfMatrix E d β X = E.evalMatrix X - β⁻¹ * dlnEntropyInfMatrix d X := by rfl

theorem freeEnergyInfMatrix_eq_freeEnergyInfChamber (E : SpectralEnergy) (d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    freeEnergyInfMatrix E d β X = freeEnergyInfChamber E d β (singularValues X) := by
  rw [freeEnergyInfMatrix_def, freeEnergyInfChamber_def, E.evalMatrix_def,
    dlnEntropyInfMatrix_def]

theorem freeEnergyInfMatrix_orthogonal_mul (E : SpectralEnergy) (d : ℕ) (β : ℝ)
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    freeEnergyInfMatrix E d β (U * X * V) = freeEnergyInfMatrix E d β X := by
  simp only [freeEnergyInfMatrix_eq_freeEnergyInfChamber, singularValues_orthogonal_mul hU hV]

/-- Fréchet differentiability of `freeEnergyInfMatrix E d β` on `invertibleMatricesOpen d`. -/
theorem differentiableAt_freeEnergyInfMatrix_of_c1 {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (freeEnergyInfMatrix E d β) X := by
  have hE := differentiableAt_evalMatrix_of_c1 hg_diff hf_c1 hX
  have hS := ((contDiffOn_dlnEntropyInfMatrix d).contDiffAt
    ((invertibleMatricesOpen d).isOpen.mem_nhds
      (mem_invertibleMatricesOpen_iff.mpr hX))).differentiableAt (by simp)
  exact (hE.fun_sub (hS.const_smul β⁻¹)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ by
      dsimp only; rw [freeEnergyInfMatrix_def]; simp only [Pi.smul_apply, smul_eq_mul])

/-- Second Fréchet differentiability of `freeEnergyInfMatrix E d β` on `invertibleMatricesOpen d`.
-/
theorem differentiableAt_fderiv_freeEnergyInfMatrix_of_c2 {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (fderiv ℝ (freeEnergyInfMatrix E d β)) X := by
  have hg_diff := hg_c2.differentiable (by norm_num)
  have hf_c1 := hf_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hE := differentiableAt_fderiv_evalMatrix_of_c2 hg_c2 hf_c2 hX
  have hS_c2 : ContDiffOn ℝ 2 (dlnEntropyInfMatrix d) (invertibleMatricesOpen d : Set _) :=
    (contDiffOn_dlnEntropyInfMatrix d).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hS : DifferentiableAt ℝ (fderiv ℝ (dlnEntropyInfMatrix d)) X := by
    have hS1 := (hS_c2.contDiffAt ((invertibleMatricesOpen d).isOpen.mem_nhds
      (mem_invertibleMatricesOpen_iff.mpr hX))).fderiv_right (m := 1) (by norm_num)
    exact hS1.differentiableAt (by simp)
  have hev : ∀ᶠ Y in 𝓝 X,
      fderiv ℝ (freeEnergyInfMatrix E d β) Y =
        fderiv ℝ E.evalMatrix Y - β⁻¹ • fderiv ℝ (dlnEntropyInfMatrix d) Y := by
    filter_upwards [(invertibleMatricesOpen d).isOpen.mem_nhds
      (mem_invertibleMatricesOpen_iff.mpr hX)] with Y hY
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hEY := differentiableAt_evalMatrix_of_c1 hg_diff hf_c1 hY'
    have hSY := ((contDiffOn_dlnEntropyInfMatrix d).contDiffAt
      ((invertibleMatricesOpen d).isOpen.mem_nhds hY)).differentiableAt (by simp)
    have hsub := hEY.hasFDerivAt.fun_sub (hSY.hasFDerivAt.const_smul β⁻¹)
    exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ by
      dsimp only; rw [freeEnergyInfMatrix_def]; simp only [Pi.smul_apply, smul_eq_mul])).fderiv
  exact (hE.sub (hS.const_smul β⁻¹)).congr_of_eventuallyEq hev

/-- Fréchet differentiability of `frobeniusGrad (freeEnergyInfMatrix E d β)` on
`invertibleMatricesOpen d`. -/
theorem differentiableAt_frobeniusGrad_freeEnergyInfMatrix_of_c2 {E : SpectralEnergy} {d : ℕ}
    (β : ℝ) (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (frobeniusGrad (freeEnergyInfMatrix E d β)) X := by
  have hF2 := differentiableAt_fderiv_freeEnergyInfMatrix_of_c2 β hg_c2 hf_c2 hX
  have hsum : DifferentiableAt ℝ (fun Y : Matrix (Fin d) (Fin d) ℝ ↦
      ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (freeEnergyInfMatrix E d β) Y (Matrix.single i j (1 : ℝ)) •
          Matrix.single i j (1 : ℝ)) X := by
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (((ContinuousLinearMap.apply ℝ ℝ (Matrix.single i j (1 : ℝ))).differentiableAt.comp X
      hF2).smul_const (Matrix.single i j (1 : ℝ)))
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ frobeniusGrad_def (freeEnergyInfMatrix E d β) Y)

/-- Infinite-depth matrix gradient-flow vector field `-𝒜_{∞, X}(dF_β^∞(X))`. -/
def matrixFlowInfRHS (E : SpectralEnergy) (d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(dlnMetricInfOpCLM d X (frobeniusGrad (freeEnergyInfMatrix E d β) X))

theorem matrixFlowInfRHS_def (E : SpectralEnergy) (d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    matrixFlowInfRHS E d β X =
      -(dlnMetricInfOpCLM d X (frobeniusGrad (freeEnergyInfMatrix E d β) X)) := by rfl

/-- Fréchet differentiability of `matrixFlowInfRHS E d β` on `invertibleMatricesOpen d`. -/
theorem differentiableAt_matrixFlowInfRHS_of_c2 {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_c2 : ContDiff ℝ 2 E.g) (hf_c2 : ContDiffOn ℝ 2 E.f (Set.Ioi 0))
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : IsUnit X.det) :
    DifferentiableAt ℝ (matrixFlowInfRHS E d β) X := by
  have hA : DifferentiableAt ℝ (dlnMetricInfOpCLM d) X :=
    ((contDiffOn_dlnMetricInfOpCLM d).contDiffAt
      ((invertibleMatricesOpen d).isOpen.mem_nhds
        (mem_invertibleMatricesOpen_iff.mpr hX))).differentiableAt (by simp)
  have hG := differentiableAt_frobeniusGrad_freeEnergyInfMatrix_of_c2 β hg_c2 hf_c2 hX
  exact (hA.clm_apply hG).neg

end Papers.arxiv_2512_06137
