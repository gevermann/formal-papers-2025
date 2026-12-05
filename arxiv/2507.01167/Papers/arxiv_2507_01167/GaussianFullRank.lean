/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.Defs
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Topology.Instances.Matrix

/-!
# Almost-Sure Full Column Rank of Non-Degenerate Shifted Gaussian Matrices

Defines the limiting singular-value diagonal matrix `svdLimDiag` and the shifted Gaussian limit
matrix `svdLimJac`, proves measurability of rank deficiency `measurableSet_not_injective_mulVec`,
and proves `ae_injective_mulVec_svdLimJac` (almost-sure full column rank of `\Omega_0^{-1/2}
(R \bar{L} + \bar{\omega}_{V.\varepsilon})` for `d_\gamma \le d`) for Appendix B.5 (`lem:LemA2`) of
`arXiv:2507.01167v1` under standard Lean axioms.

## Main declarations

* `svdLimDiag`, `svdLimJac`: limiting rectangular diagonal matrix `\bar{L}` and shifted Gaussian
  limit `\Omega_0^{-1/2}(R \bar{L} + \omega_{V.\varepsilon} T \mathrm{diag}(1_{S_{\mathrm{fin}}}))`.
* `measurableSet_not_injective_mulVec`: measurability of the set of rank-deficient matrices.
* `ae_injective_mulVec_svdLimJac`: almost-sure full column rank of `svdLimJac`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Appendix B.5, `lem:LemA2`, `eq:RL_omega_lim` (L1960–1977): `svdLimDiag`, `svdLimJac`,
    `ae_injective_mulVec_svdLimJac`.

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section FullColumnRankGaussian

variable {d d_γ : ℕ}

/-- Limiting rectangular diagonal singular-value matrix `\bar{L}` of size `d × d_γ` placing
finite singular value limits `\mu_j` on `j ∈ S_fin` and `1` on `j ∉ S_fin` along the embedded
diagonal `(Fin.castLE hd j, j)`. -/
def svdLimDiag (hd : d_γ ≤ d) (S_fin : Set (Fin d_γ)) (μ : Fin d_γ → ℝ) :
    Matrix (Fin d) (Fin d_γ) ℝ :=
  Matrix.of fun i j ↦
    if i = Fin.castLE hd j then S_fin.indicator μ j + S_finᶜ.indicator 1 j else 0

theorem svdLimDiag_def (hd : d_γ ≤ d) (S_fin : Set (Fin d_γ)) (μ : Fin d_γ → ℝ) :
    svdLimDiag hd S_fin μ = Matrix.of fun i j ↦
      if i = Fin.castLE hd j then S_fin.indicator μ j + S_finᶜ.indicator 1 j else 0 := by
  rfl

@[simp]
theorem svdLimDiag_apply (hd : d_γ ≤ d) (S_fin : Set (Fin d_γ)) (μ : Fin d_γ → ℝ)
    (i : Fin d) (j : Fin d_γ) :
    svdLimDiag hd S_fin μ i j =
      if i = Fin.castLE hd j then S_fin.indicator μ j + S_finᶜ.indicator 1 j else 0 := by
  rfl

/-- Limiting rescaled orthogonalized Jacobian matrix `A = \Omega_0^{-1/2}(R \bar{L} +
\omega_{V.\varepsilon} T \mathrm{diag}(\mathbf{1}_{S_{\mathrm{fin}}}))`. -/
def svdLimJac (hd : d_γ ≤ d) (Ω₀ R : Matrix (Fin d) (Fin d) ℝ)
    (T : Matrix (Fin d_γ) (Fin d_γ) ℝ) (S_fin : Set (Fin d_γ)) (μ : Fin d_γ → ℝ)
    (ω_V_res : Matrix (Fin d) (Fin d_γ) ℝ) : Matrix (Fin d) (Fin d_γ) ℝ :=
  (CFC.sqrt Ω₀)⁻¹ * (R * svdLimDiag hd S_fin μ + ω_V_res * T * Matrix.diagonal (S_fin.indicator 1))

theorem svdLimJac_def (hd : d_γ ≤ d) (Ω₀ R : Matrix (Fin d) (Fin d) ℝ)
    (T : Matrix (Fin d_γ) (Fin d_γ) ℝ) (S_fin : Set (Fin d_γ)) (μ : Fin d_γ → ℝ)
    (ω_V_res : Matrix (Fin d) (Fin d_γ) ℝ) :
    svdLimJac hd Ω₀ R T S_fin μ ω_V_res =
      (CFC.sqrt Ω₀)⁻¹ *
        (R * svdLimDiag hd S_fin μ + ω_V_res * T * Matrix.diagonal (S_fin.indicator 1)) := by
  rfl

/-- The locus of matrices over `ℝ` failing to have injective column action `M.mulVec` is closed
and hence measurable. -/
theorem measurableSet_not_injective_mulVec {m n : Type*} [Finite m] [Fintype n] :
    MeasurableSet {M : Matrix m n ℝ | ¬ Function.Injective M.mulVec} := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  have heq : {M : Matrix m n ℝ | ¬ Function.Injective M.mulVec} =
      {M : Matrix m n ℝ | (Mᵀ * M).det = 0} := by
    ext M
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hnot ↦ by_contra fun hdet ↦ hnot fun u v huv ↦ ?_, fun hdet hinj ↦ ?_⟩
    · have hgram : (Mᵀ * M) *ᵥ (u - v) = 0 := by
        rw [← mulVec_mulVec, mulVec_sub, huv, sub_self, mulVec_zero]
      have h1 := congrArg (Mᵀ * M)⁻¹.mulVec hgram
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdet), one_mulVec, mulVec_zero] at h1
      exact sub_eq_zero.mp h1
    · have hpd : (Mᵀ * M).PosDef := by
        rw [posDef_iff_dotProduct_mulVec]
        refine ⟨by simpa [conjTranspose_eq_transpose_of_trivial] using
          isHermitian_conjTranspose_mul_self M, fun x hx ↦ ?_⟩
        have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (h0.trans (mulVec_zero M).symm))
        rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        exact Matrix.dotProduct_self_star_pos_iff.mpr hMx
      exact hpd.det_pos.ne' hdet
  rw [heq]
  exact (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
    continuous_const).measurableSet

private lemma stdGaussian_add_mem_submodule_null {m : ℕ} (c : EuclideanSpace ℝ (Fin m))
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hdim : Module.finrank ℝ U < m) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))) {z | c + z ∈ U} = 0 := by
  have htot := Submodule.finrank_add_finrank_orthogonal U
  rw [finrank_euclideanSpace, Fintype.card_fin] at htot
  have hpos_perp : 0 < Module.finrank ℝ Uᗮ := Nat.lt_of_add_lt_add_left (by omega :
    Module.finrank ℝ U + 0 < Module.finrank ℝ U + Module.finrank ℝ Uᗮ)
  have _ : Nontrivial Uᗮ := Module.nontrivial_of_finrank_pos hpos_perp
  obtain ⟨u_sub, hu_ne⟩ := exists_ne (0 : Uᗮ)
  let u : EuclideanSpace ℝ (Fin m) := ‖(u_sub : EuclideanSpace ℝ (Fin m))‖⁻¹ • (u_sub : _)
  have hu_mem : u ∈ Uᗮ := Uᗮ.smul_mem _ u_sub.2
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm (Subtype.coe_ne_coe.mpr hu_ne)
  have hsub : {z : EuclideanSpace ℝ (Fin m) | c + z ∈ U} ⊆
      {z : EuclideanSpace ℝ (Fin m) | ⟪z, u⟫_ℝ = -⟪c, u⟫_ℝ} := fun z hz ↦ by
    have h0 : ⟪u, c + z⟫_ℝ = 0 := (Submodule.mem_orthogonal' U u).mp hu_mem (c + z) hz
    rw [real_inner_comm, inner_add_left] at h0
    simp only [Set.mem_ofPred_eq]; linarith
  refine measure_mono_null hsub ?_
  have hpre : {z : EuclideanSpace ℝ (Fin m) | ⟪z, u⟫_ℝ = -⟪c, u⟫_ℝ} =
      (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, u⟫_ℝ) ⁻¹' {-⟪c, u⟫_ℝ} := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    ← multivariateGaussian_zero_one,
    ProbabilityTheory.map_inner_right_multivariateGaussian 0 u Matrix.PosSemidef.one]
  have hv_ne : (⟨u.ofLp ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ).mulVec u.ofLp,
      Matrix.PosSemidef.one.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) ≠ 0 := by
    have hnormsq : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    intro h0
    have hval := congrArg NNReal.toReal h0
    change u.ofLp ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ).mulVec u.ofLp = 0 at hval
    have hdot : u.ofLp ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ).mulVec u.ofLp = ⟪u, u⟫_ℝ := by
      rw [one_mulVec, PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change u.ofLp i * u.ofLp i = u.ofLp i * u.ofLp i
      rfl
    linarith
  exact (nullSingletonClass_gaussianReal hv_ne).measure_singleton _

private lemma multivariateGaussian_one_not_injective_null :
    ∀ {n m : ℕ}, n ≤ m → ∀ W : Matrix (Fin m) (Fin n) ℝ,
      (multivariateGaussian 0 (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ))
        {z | ¬ Function.Injective (W + Matrix.of fun i j ↦ z (j, i)).mulVec} = 0
  | 0, m, _, W => by
      have hemp : {z : EuclideanSpace ℝ (Fin 0 × Fin m) |
          ¬ Function.Injective (W + Matrix.of fun i j ↦ z (j, i)).mulVec} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Classical.not_not]
        intro u v _; ext j; exact Fin.elim0 j
      simp [hemp]
  | n + 1, m, hnm, W => by
      let e : (Fin n × Fin m) ⊕ Fin m ≃ Fin (n + 1) × Fin m :=
        { toFun := fun s ↦ match s with
            | Sum.inl ji => (ji.1.castSucc, ji.2)
            | Sum.inr i => (Fin.last n, i)
          invFun := fun ji ↦
            if h : ji.1.val < n then Sum.inl (⟨ji.1.val, h⟩, ji.2) else Sum.inr ji.2
          left_inv := fun s ↦ by rcases s with ⟨j, i⟩ | i <;> simp
          right_inv := fun ⟨j, i⟩ ↦ by
            by_cases h : j.val < n
            · simp [h]
            · have hl : j = Fin.last n := Fin.ext (by
                have hlt := j.isLt; exact Nat.eq_of_le_of_lt_succ (not_lt.mp h) hlt)
              simp [hl] }
      let φ : EuclideanSpace ℝ (Fin (n + 1) × Fin m) →
          EuclideanSpace ℝ (Fin n × Fin m) × EuclideanSpace ℝ (Fin m) :=
        fun z ↦ (WithLp.toLp 2 fun ji ↦ z (e (Sum.inl ji)),
          WithLp.toLp 2 fun i ↦ z (e (Sum.inr i)))
      have hmap_e : (multivariateGaussian 0
            (1 : Matrix (Fin (n + 1) × Fin m) (Fin (n + 1) × Fin m) ℝ)).map
          (fun z ↦ WithLp.toLp 2 fun s ↦ z (e s)) =
          multivariateGaussian 0
            (1 : Matrix ((Fin n × Fin m) ⊕ Fin m) ((Fin n × Fin m) ⊕ Fin m) ℝ) := by
        rw [TauCeti.Probability.map_comp_multivariateGaussian 0 Matrix.PosSemidef.one e]
        congr 1; ext s₁ s₂; simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
      have hmap_φ : (multivariateGaussian 0
            (1 : Matrix (Fin (n + 1) × Fin m) (Fin (n + 1) × Fin m) ℝ)).map φ =
          (multivariateGaussian 0 (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)).prod
            (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
        let S₁ : Matrix ((Fin n × Fin m) ⊕ Fin m) ((Fin n × Fin m) ⊕ Fin m) ℝ := 1
        have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.one
        have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
          (0 : EuclideanSpace ℝ ((Fin n × Fin m) ⊕ Fin m)) hS₁).mpr (by ext a b; simp [S₁])
        have hprod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind
        have hcomp : φ = (fun w ↦ ((EuclideanSpace.sumEquivProd w).1,
            (EuclideanSpace.sumEquivProd w).2)) ∘
            (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦ WithLp.toLp 2 fun s ↦ z (e s)) := rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_e]
        change ((multivariateGaussian 0 S₁).map _) = _
        rw [hprod]; congr 1
        · have hf : (fun x : EuclideanSpace ℝ ((Fin n × Fin m) ⊕ Fin m) ↦
              (EuclideanSpace.sumEquivProd x).1) =
              fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k) := by ext _ _; rfl
          rw [hf, TauCeti.Probability.map_comp_multivariateGaussian 0 hS₁ Sum.inl]
          congr 1; ext a b; simp [S₁, Matrix.one_apply]
        · have hf : (fun x : EuclideanSpace ℝ ((Fin n × Fin m) ⊕ Fin m) ↦
              (EuclideanSpace.sumEquivProd x).2) =
              fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inr k) := by ext _ _; rfl
          rw [hf, ← multivariateGaussian_zero_one,
            TauCeti.Probability.map_comp_multivariateGaussian 0 hS₁ Sum.inr]
          congr 1; ext a b; simp [S₁, Matrix.one_apply]
      let W_init : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ W i j.castSucc
      let w_last : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ W i (Fin.last n)
      let badProd : Set (EuclideanSpace ℝ (Fin n × Fin m) × EuclideanSpace ℝ (Fin m)) :=
        {p | ¬ Function.Injective (Matrix.of fun i (j : Fin (n + 1)) ↦
          if h : j.val < n then W_init i ⟨j.val, h⟩ + p.1 (⟨j.val, h⟩, i)
          else w_last i + p.2 i).mulVec}
      have hbad_meas : MeasurableSet badProd := by
        refine measurableSet_not_injective_mulVec.preimage
          (Measurable.of_eval_matrix _ fun i j ↦ ?_)
        by_cases h : j.val < n <;> simp only [Matrix.of_apply, h, ↓reduceDIte] <;> fun_prop
      have hpre : {z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) |
          ¬ Function.Injective (W + Matrix.of fun i j ↦ z (j, i)).mulVec} = φ ⁻¹' badProd := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, badProd]
        have hmat : W + Matrix.of (fun i j ↦ z (j, i)) = Matrix.of fun i (j : Fin (n + 1)) ↦
            if h : j.val < n then W_init i ⟨j.val, h⟩ + (φ z).1 (⟨j.val, h⟩, i)
            else w_last i + (φ z).2 i := by
          ext i j; by_cases h : j.val < n
          · simp [h, W_init, φ, e]
          · have hj : j = Fin.last n := Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp h) j.isLt)
            simp [w_last, φ, e, hj]
        rw [hmat]
      rw [hpre, ← Measure.map_apply (by fun_prop) hbad_meas, hmap_φ]
      refine Measure.measure_prod_null_of_ae_null hbad_meas ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun u hu ↦ ?_)
        (multivariateGaussian_one_not_injective_null (Nat.le_of_succ_le hnm) W_init)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hu ⊢
      by_contra hinj_init; apply hu
      let M_init : Matrix (Fin m) (Fin n) ℝ := W_init + Matrix.of fun i j ↦ u (j, i)
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range M_init.toEuclideanLin
      have hU_dim : Module.finrank ℝ U < m := by
        have hle := LinearMap.finrank_range_le M_init.toEuclideanLin
        rw [finrank_euclideanSpace, Fintype.card_fin] at hle; exact lt_of_le_of_lt hle hnm
      refine measure_mono_null (fun v hv ↦ ?_) (stdGaussian_add_mem_submodule_null w_last U hU_dim)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, badProd] at hv ⊢
      by_contra hnot_mem; apply hv; intro x y hxy
      let d_vec := x - y
      have hd0 : (Matrix.of fun i (j : Fin (n + 1)) ↦
          if h : j.val < n then W_init i ⟨j.val, h⟩ + u (⟨j.val, h⟩, i)
          else w_last i + v i) *ᵥ d_vec = 0 := by rw [mulVec_sub, hxy, sub_self]
      have hlast_zero : d_vec (Fin.last n) = 0 := by
        by_contra hne; apply hnot_mem
        refine ⟨-(d_vec (Fin.last n))⁻¹ • WithLp.toLp 2 (fun j : Fin n ↦ d_vec j.castSucc), ?_⟩
        ext i
        have hi := congrFun hd0 i
        simp only [mulVec, dotProduct, Pi.zero_apply] at hi
        rw [Fin.sum_univ_castSucc] at hi
        have hinit_sum : (∑ j : Fin n,
            (Matrix.of fun i (j : Fin (n + 1)) ↦
              if h : j.val < n then W_init i ⟨j.val, h⟩ + u (⟨j.val, h⟩, i)
              else w_last i + v i) i j.castSucc * d_vec j.castSucc) =
            (M_init *ᵥ fun j : Fin n ↦ d_vec j.castSucc) i := by
          simp only [M_init, mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
        have hlast_t : (Matrix.of fun i (j : Fin (n + 1)) ↦
              if h : j.val < n then W_init i ⟨j.val, h⟩ + u (⟨j.val, h⟩, i)
              else w_last i + v i) i (Fin.last n) * d_vec (Fin.last n) =
            (w_last i + v i) * d_vec (Fin.last n) := by simp
        rw [hinit_sum, hlast_t] at hi
        have hlin : (M_init.toEuclideanLin
            (-(d_vec (Fin.last n))⁻¹ • WithLp.toLp 2 fun j : Fin n ↦ d_vec j.castSucc)).ofLp i =
            -(d_vec (Fin.last n))⁻¹ * (M_init *ᵥ fun j : Fin n ↦ d_vec j.castSucc) i := by
          rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) M_init _) i]; rfl
        change (M_init.toEuclideanLin
            (-(d_vec (Fin.last n))⁻¹ • WithLp.toLp 2 fun j : Fin n ↦ d_vec j.castSucc)).ofLp i =
            w_last.ofLp i + v.ofLp i
        rw [hlin, show (M_init *ᵥ fun j : Fin n ↦ d_vec j.castSucc) i =
            -(w_last.ofLp i + v.ofLp i) * d_vec (Fin.last n) by linarith]
        field_simp [hne]
      have hinit_zero : (M_init *ᵥ fun j : Fin n ↦ d_vec j.castSucc) = 0 := by
        ext i; have hi := congrFun hd0 i; simp only [mulVec, dotProduct, Pi.zero_apply] at hi ⊢
        rw [Fin.sum_univ_castSucc, hlast_zero, mul_zero, add_zero] at hi
        rw [← hi]; simp only [M_init, Matrix.add_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
      have h_d_init := hinj_init (hinit_zero.trans (mulVec_zero M_init).symm)
      refine sub_eq_zero.mp (funext fun j ↦ ?_)
      by_cases hj : j.val < n
      · exact congrFun h_d_init ⟨j.val, hj⟩
      · rw [show j = Fin.last n from Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hj) j.isLt)]
        exact hlast_zero

private lemma posSemidef_sub_smul_one_of_le_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {b : ℝ} (hb : b ≤ hS.minEigenvalue) :
    (S - b • 1).PosSemidef := by
  have hcfc : S - b • (1 : Matrix ι ι ℝ) = cfc (fun x : ℝ ↦ x - b) S := by
    have hid : S = cfc (fun x : ℝ ↦ x) S := (cfc_id ℝ S hS.isSelfAdjoint).symm
    have hsm : b • (1 : Matrix ι ι ℝ) = cfc (fun _ : ℝ ↦ b) S := by
      conv_lhs =>
        rw [← cfc_const_one ℝ S hS.isSelfAdjoint,
          ← cfc_smul b (fun _ : ℝ ↦ (1 : ℝ)) S continuousOn_const]
      exact cfc_congr fun _ _ ↦ by simp
    conv_lhs => rw [hid, hsm]
    rw [← cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ b) S continuousOn_id continuousOn_const]
  rw [hcfc, ← nonneg_iff_posSemidef]
  refine cfc_nonneg fun x hx ↦ ?_
  rw [hS.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx; linarith [hS.minEigenvalue_le_eigenvalues i]

private lemma posDef_conj_of_mulVec_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {L : Matrix κ ι ℝ} (hL : Function.Injective Lᵀ.mulVec) :
    (L * S * Lᵀ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, ← conjTranspose_eq_transpose_of_trivial S, hS.isHermitian.eq,
      Matrix.mul_assoc]
  · have hLx : Lᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hL (h0.trans (mulVec_zero Lᵀ).symm))
    rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simpa only [star_trivial, transpose_transpose] using hS.dotProduct_mulVec_pos hLx

private lemma multivariateGaussian_posDef_not_injective_null {n m : ℕ} (hnm : n ≤ m)
    (W : Matrix (Fin m) (Fin n) ℝ)
    {Ω_sub : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} (hΩ : Ω_sub.PosDef) :
    (multivariateGaussian 0 Ω_sub)
      {z | ¬ Function.Injective (W + Matrix.of fun i j ↦ z (j, i)).mulVec} = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hemp : {z : EuclideanSpace ℝ (Fin 0 × Fin m) |
        ¬ Function.Injective (W + Matrix.of fun i j ↦ z (j, i)).mulVec} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Classical.not_not]
      intro u v _; ext j; exact Fin.elim0 j
    simp [hemp]
  · have : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn_pos⟩, ⟨0, lt_of_lt_of_le hn_pos hnm⟩)⟩
    let b : ℝ := (1 / 2 : ℝ) * hΩ.isHermitian.minEigenvalue
    have hb_pos : 0 < b := mul_pos (by norm_num) hΩ.minEigenvalue_pos
    let M₁ := Ω_sub - b • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    let M₂ := b • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    let S_blk := Matrix.fromBlocks M₁ 0 0 M₂
    have hS_psd : S_blk.PosSemidef := Matrix.posSemidef_fromBlocks_zero_iff.mpr
      ⟨posSemidef_sub_smul_one_of_le_minEigenvalue hΩ.isHermitian
        (by dsimp [b]; linarith [hΩ.minEigenvalue_pos]), Matrix.PosSemidef.one.smul hb_pos.le⟩
    let L_add : Matrix (Fin n × Fin m) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ :=
      Matrix.of fun a s ↦ match s with
        | Sum.inl a' => (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) a a'
        | Sum.inr a' => (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) a a'
    have hL_conj : L_add * S_blk * L_addᵀ = Ω_sub := by
      ext a₁ a₂
      simp [L_add, S_blk, M₁, M₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hLaw_sum : (multivariateGaussian 0 S_blk).map
        (fun w ↦ L_add.toEuclideanLin w + 0) = multivariateGaussian 0 Ω_sub := by
      rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hS_psd L_add 0, map_zero,
        add_zero, hL_conj]
    have hind := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (0 : EuclideanSpace ℝ ((Fin n × Fin m) ⊕ (Fin n × Fin m))) hS_psd).mpr rfl
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind
    have hmarg₂ : (multivariateGaussian 0 S_blk).map
        (fun w ↦ (EuclideanSpace.sumEquivProd w).2) = multivariateGaussian 0 M₂ := by
      have hf : (fun w : EuclideanSpace ℝ ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ↦
          (EuclideanSpace.sumEquivProd w).2) =
          fun w ↦ WithLp.toLp 2 fun k ↦ w (Sum.inr k) := by ext _ _; rfl
      rw [hf, TauCeti.Probability.map_comp_multivariateGaussian 0 hS_psd Sum.inr]
      congr 1
    have hL_eq : (fun w : EuclideanSpace ℝ ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ↦
        L_add.toEuclideanLin w + 0) =
        (fun p : EuclideanSpace ℝ (Fin n × Fin m) × EuclideanSpace ℝ (Fin n × Fin m) ↦ p.1 + p.2) ∘
        (fun w ↦ ((EuclideanSpace.sumEquivProd w).1, (EuclideanSpace.sumEquivProd w).2)) := by
      funext w; ext a
      have happ := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) L_add w) a
      rw [add_zero, show (L_add.toEuclideanLin w) a = (L_add *ᵥ w.ofLp) a from happ]
      simp [L_add, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    let bad : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
      {z | ¬ Function.Injective (W + Matrix.of fun i j ↦ z (j, i)).mulVec}
    have hbad_meas : MeasurableSet bad := measurableSet_not_injective_mulVec.preimage
      (Measurable.of_eval_matrix _ fun _ _ ↦ by fun_prop)
    rw [← hLaw_sum, hL_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hprod, hmarg₂,
      Measure.map_apply (by fun_prop) hbad_meas]
    refine Measure.measure_prod_null_of_ae_null (hbad_meas.preimage (by fun_prop))
      (Filter.Eventually.of_forall fun u ↦ ?_)
    change (multivariateGaussian 0 M₂) {v | ¬ Function.Injective
      (W + Matrix.of fun i j ↦ u (j, i) + v (j, i)).mulVec} = 0
    have hM₂_scale : multivariateGaussian 0 M₂ =
        (multivariateGaussian 0 (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)).map
          (fun z ↦ (0 : EuclideanSpace ℝ (Fin n × Fin m)) + Real.sqrt b • z) := by
      rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0
        (Real.sqrt b), smul_zero, add_zero, Real.sq_sqrt hb_pos.le]
    let W_u : Matrix (Fin m) (Fin n) ℝ := W + Matrix.of fun i j ↦ u (j, i)
    have hset_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin n × Fin m) |
        ¬ Function.Injective (W + Matrix.of fun i j ↦ u (j, i) + v (j, i)).mulVec} :=
      measurableSet_not_injective_mulVec.preimage
        (Measurable.of_eval_matrix _ fun _ _ ↦ by fun_prop)
    rw [hM₂_scale, Measure.map_apply (by fun_prop) hset_meas]
    have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
    refine measure_mono_null (fun z hz ↦ ?_)
      (multivariateGaussian_one_not_injective_null hnm ((Real.sqrt b)⁻¹ • W_u))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, zero_add] at hz ⊢
    intro hinj; apply hz; intro x y hxy; apply hinj
    have h1 := congrArg ((Real.sqrt b)⁻¹ • ·) hxy
    have hmat : (W + Matrix.of fun i j ↦ u (j, i) + (Real.sqrt b • z) (j, i)) =
        Real.sqrt b • ((Real.sqrt b)⁻¹ • W_u + Matrix.of fun i j ↦ z (j, i)) := by
      ext i j; simp only [W_u, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      calc W i j + (u (j, i) + Real.sqrt b * z (j, i))
          = (Real.sqrt b * (Real.sqrt b)⁻¹) * (W i j + u (j, i)) + Real.sqrt b * z (j, i) := by
            rw [mul_inv_cancel₀ hsb_ne, one_mul, add_assoc]
        _ = Real.sqrt b * ((Real.sqrt b)⁻¹ * (W i j + u (j, i)) + z (j, i)) := by ring
    rwa [hmat, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, smul_smul,
      inv_mul_cancel₀ hsb_ne, one_smul, one_smul] at h1

/-- For `d_γ ≤ d`, positive-definite `\Omega_0`, orthogonal matrices `R` and `T`, any finite-limit
index set `S_fin : Set (Fin d_γ)` and values `μ : Fin d_γ → ℝ`, and any Gaussian random matrix
`ω_V_res` whose vectorization has law `multivariateGaussian 0 SigmaVRes` with `SigmaVRes.PosDef`,
the limiting rescaled Jacobian `svdLimJac hd Ω₀ R T S_fin μ (ω_V_res ω')` has full column rank
almost surely. -/
theorem ae_injective_mulVec_svdLimJac {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (hd : d_γ ≤ d) {Ω₀ R : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin d_γ) (Fin d_γ) ℝ}
    (hΩ₀ : Ω₀.PosDef) (hR : Rᵀ * R = 1) (hT : Tᵀ * T = 1)
    (S_fin : Set (Fin d_γ)) (μ : Fin d_γ → ℝ)
    {ω_V_res : Ω' → Matrix (Fin d) (Fin d_γ) ℝ}
    {SigmaVRes : Matrix (Fin d_γ × Fin d) (Fin d_γ × Fin d) ℝ} (hSigV : SigmaVRes.PosDef)
    (hLaw : HasLaw (fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec)
      (multivariateGaussian 0 SigmaVRes) P') :
    ∀ᵐ ω' ∂P', Function.Injective (svdLimJac hd Ω₀ R T S_fin μ (ω_V_res ω')).mulVec := by
  classical
  have hsqrt_mul : CFC.sqrt Ω₀ * CFC.sqrt Ω₀ = Ω₀ :=
    CFC.sqrt_mul_sqrt_self Ω₀ (nonneg_iff_posSemidef.mpr hΩ₀.posSemidef)
  have hsqrt_unit : IsUnit (CFC.sqrt Ω₀).det :=
    isUnit_of_mul_isUnit_left (by rw [← Matrix.det_mul, hsqrt_mul]; exact hΩ₀.det_pos.ne'.isUnit)
  have hsqrt_inv : CFC.sqrt Ω₀ * (CFC.sqrt Ω₀)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hsqrt_unit
  let I_rem : Set (Fin d) := (Fin.castLE hd '' S_finᶜ)ᶜ
  let I_sub := {i : Fin d // i ∈ I_rem}
  let J_sub := {j : Fin d_γ // j ∈ S_fin}
  let eI : I_sub ≃ Fin (Fintype.card I_sub) := Fintype.equivFin I_sub
  let eJ : J_sub ≃ Fin (Fintype.card J_sub) := Fintype.equivFin J_sub
  have hcard_le : Fintype.card J_sub ≤ Fintype.card I_sub := by
    have hcJ := Fintype.card_subtype_compl (fun j : Fin d_γ ↦ j ∈ S_fin)
    have hleJ := Fintype.card_subtype_le (fun j : Fin d_γ ↦ j ∈ S_fin)
    rw [Fintype.card_fin] at hcJ hleJ
    have hJ : Fintype.card J_sub + Fintype.card {j : Fin d_γ // j ∈ S_finᶜ} = d_γ := by
      change Fintype.card {j : Fin d_γ // j ∈ S_fin} +
        Fintype.card {j : Fin d_γ // j ∉ S_fin} = d_γ
      omega
    have himg : Fintype.card {i : Fin d // i ∈ Fin.castLE hd '' S_finᶜ} =
        Fintype.card {j : Fin d_γ // j ∈ S_finᶜ} :=
      Fintype.card_congr
        { toFun := fun x ↦ ⟨(Classical.choose x.2), (Classical.choose_spec x.2).1⟩
          invFun := fun y ↦ ⟨Fin.castLE hd y.1, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x ↦ Subtype.ext (Classical.choose_spec x.2).2
          right_inv := fun y ↦ Subtype.ext (Fin.castLE_injective hd
            (Classical.choose_spec (⟨y.1, y.2, rfl⟩ :
              ∃ z ∈ S_finᶜ, Fin.castLE hd z = Fin.castLE hd y.1)).2) }
    have hI : Fintype.card I_sub + Fintype.card {i : Fin d // i ∈ Fin.castLE hd '' S_finᶜ} = d := by
      have hc := Fintype.card_subtype_compl (· ∈ Fin.castLE hd '' S_finᶜ)
      have hleI := Fintype.card_subtype_le (· ∈ Fin.castLE hd '' S_finᶜ)
      rw [Fintype.card_fin] at hc hleI
      change Fintype.card {i : Fin d // i ∉ Fin.castLE hd '' S_finᶜ} +
        Fintype.card {i : Fin d // i ∈ Fin.castLE hd '' S_finᶜ} = d
      omega
    omega
  let n := Fintype.card J_sub
  let m := Fintype.card I_sub
  let emb : Fin n × Fin m → Fin d_γ × Fin d := fun ji ↦ ((eJ.symm ji.1).1, (eI.symm ji.2).1)
  have hemb_inj : Function.Injective emb := fun a b hab ↦ Prod.ext
    (eJ.symm.injective (Subtype.ext (congrArg Prod.fst hab)))
    (eI.symm.injective (Subtype.ext (congrArg Prod.snd hab)))
  let K_proj : Matrix (Fin n × Fin m) (Fin d_γ × Fin d) ℝ := (Tᵀ ⊗ₖ Rᵀ).submatrix emb id
  have hKKT : K_proj * K_projᵀ = 1 := by
    have hKR_orth : (Tᵀ ⊗ₖ Rᵀ) * (Tᵀ ⊗ₖ Rᵀ)ᵀ = 1 := by
      have htr : (Tᵀ ⊗ₖ Rᵀ)ᵀ = T ⊗ₖ R := by
        ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [Matrix.kroneckerMap_apply]
      rw [htr, ← Matrix.mul_kronecker_mul, hT, hR, Matrix.one_kronecker_one]
    ext a b
    have hab : (K_proj * K_projᵀ) a b = ((Tᵀ ⊗ₖ Rᵀ) * (Tᵀ ⊗ₖ Rᵀ)ᵀ) (emb a) (emb b) := by
      simp [K_proj, Matrix.mul_apply]
    rw [hab, hKR_orth]; simp [Matrix.one_apply, hemb_inj.eq_iff]
  have hK_inj : Function.Injective K_projᵀ.mulVec := fun u v huv ↦ by
    simpa only [mulVec_mulVec, hKKT, one_mulVec] using congrArg K_proj.mulVec huv
  let Ω_sub : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := K_proj * SigmaVRes * K_projᵀ
  let W_sub : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun i j ↦ svdLimDiag hd S_fin μ (eI.symm i).1 (eJ.symm j).1
  let G_vec : Ω' → EuclideanSpace ℝ (Fin n × Fin m) :=
    fun ω' ↦ K_proj.toEuclideanLin (WithLp.toLp 2 (ω_V_res ω').vec) + 0
  have hG_law : HasLaw G_vec (multivariateGaussian 0 Ω_sub) P' := by
    have hm : Measurable (fun v : EuclideanSpace ℝ (Fin d_γ × Fin d) ↦
        K_proj.toEuclideanLin v + 0) :=
      (K_proj.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
    refine ⟨hm.comp_aemeasurable hLaw.aemeasurable, ?_⟩
    change P'.map ((fun v ↦ K_proj.toEuclideanLin v + 0) ∘
      fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hLaw.aemeasurable, hLaw.map_eq,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hSigV.posSemidef K_proj 0,
      map_zero, add_zero]
  let badZ : Set (EuclideanSpace ℝ (Fin n × Fin m)) :=
    {z | ¬ Function.Injective (W_sub + Matrix.of fun i j ↦ z (j, i)).mulVec}
  have hbadZ_meas : MeasurableSet badZ := measurableSet_not_injective_mulVec.preimage
    (Measurable.of_eval_matrix _ fun _ _ ↦ by fun_prop)
  have hnull_sub : P' (G_vec ⁻¹' badZ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hG_law.aemeasurable hbadZ_meas, hG_law.map_eq]
    exact multivariateGaussian_posDef_not_injective_null hcard_le W_sub
      (posDef_conj_of_mulVec_injective hSigV hK_inj)
  rw [ae_iff]; refine measure_mono_null (fun ω' hω' ↦ ?_) hnull_sub
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, badZ] at hω' ⊢
  intro hinj_sub; apply hω'; intro x y hxy
  let D_ind : Matrix (Fin d_γ) (Fin d_γ) ℝ := Matrix.diagonal (S_fin.indicator 1)
  let B : Matrix (Fin d) (Fin d_γ) ℝ := svdLimDiag hd S_fin μ + Rᵀ * (ω_V_res ω' * T * D_ind)
  have hB_zero : B *ᵥ (x - y) = 0 := by
    have hmul : (Rᵀ * CFC.sqrt Ω₀) * svdLimJac hd Ω₀ R T S_fin μ (ω_V_res ω') = B := by
      rw [svdLimJac_def]
      calc (Rᵀ * CFC.sqrt Ω₀) * ((CFC.sqrt Ω₀)⁻¹ *
              (R * svdLimDiag hd S_fin μ + ω_V_res ω' * T * D_ind))
          = Rᵀ * (CFC.sqrt Ω₀ * (CFC.sqrt Ω₀)⁻¹) *
              (R * svdLimDiag hd S_fin μ + ω_V_res ω' * T * D_ind) := by
            simp only [Matrix.mul_assoc]
        _ = (Rᵀ * R) * svdLimDiag hd S_fin μ + Rᵀ * (ω_V_res ω' * T * D_ind) := by
            rw [hsqrt_inv, Matrix.mul_one, Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = B := by rw [hR, Matrix.one_mul]
    have h1 := congrArg (Rᵀ * CFC.sqrt Ω₀).mulVec (by rw [mulVec_sub, hxy, sub_self] :
      svdLimJac hd Ω₀ R T S_fin μ (ω_V_res ω') *ᵥ (x - y) = 0)
    rwa [mulVec_mulVec, hmul, mulVec_zero] at h1
  have hB_off : ∀ i ∈ I_rem, ∀ j ∉ S_fin, B i j = 0 := fun i hi j hj ↦ by
    have hne : i ≠ Fin.castLE hd j := fun heq ↦ hi ⟨j, hj, heq.symm⟩
    simp [B, D_ind, svdLimDiag_apply, hne, Matrix.mul_apply, Matrix.diagonal_apply,
      Set.indicator_of_notMem hj]
  have hG_entry (i : Fin m) (j : Fin n) :
      G_vec ω' (j, i) = (Rᵀ * ω_V_res ω' * T) (eI.symm i).1 (eJ.symm j).1 := by
    have happ := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) K_proj
      (WithLp.toLp 2 (ω_V_res ω').vec)) (j, i)
    simp only [G_vec, add_zero]
    rw [show (K_proj.toEuclideanLin (WithLp.toLp 2 (ω_V_res ω').vec)) (j, i) =
      (K_proj *ᵥ (ω_V_res ω').vec) (j, i) from happ]
    simp only [K_proj, mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.vec, Fintype.sum_prod_type, emb,
      Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let d_sub : Fin n → ℝ := fun j ↦ (x - y) (eJ.symm j).1
  have hsub_zero : (W_sub + Matrix.of fun i j ↦ G_vec ω' (j, i)) *ᵥ d_sub = 0 := by
    ext i; have hi := congrFun hB_zero (eI.symm i).1
    simp only [mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    have hsplit : (∑ j : Fin d_γ, B (eI.symm i).1 j * (x - y) j) =
        ∑ j : J_sub, B (eI.symm i).1 j.1 * (x - y) j.1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ S_fin)))]
      · exact (Finset.sum_subtype (Finset.univ.filter (· ∈ S_fin))
          (fun z ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ z)))
          (fun z ↦ B (eI.symm i).1 z * (x - y) z))
      · intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hB_off (eI.symm i).1 (eI.symm i).2 j hj, zero_mul]
    rw [hsplit, ← eJ.symm.sum_comp] at hi
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hi
    congr 1; simp only [Matrix.add_apply, Matrix.of_apply, W_sub, hG_entry i j, B]
    congr 1
    have hmul_D : ω_V_res ω' * T * D_ind =
        Matrix.of fun p l ↦ (ω_V_res ω' * T) p l * S_fin.indicator 1 l := by
      ext p l; simp [D_ind, Matrix.mul_diagonal]
    rw [hmul_D]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Set.indicator_of_mem (eJ.symm j).2, Pi.one_apply, mul_one, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_sub_zero := hinj_sub (hsub_zero.trans (mulVec_zero _).symm)
  have hS_zero : ∀ j ∈ S_fin, (x - y) j = 0 :=
    fun j hj ↦ by simpa [d_sub] using congrFun hd_sub_zero (eJ ⟨j, hj⟩)
  refine sub_eq_zero.mp (funext fun j₀ ↦ ?_)
  by_cases hj₀ : j₀ ∈ S_fin
  · exact hS_zero j₀ hj₀
  · have hrow := congrFun hB_zero (Fin.castLE hd j₀)
    simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
    have heval : (∑ j : Fin d_γ, B (Fin.castLE hd j₀) j * (x - y) j) = (x - y) j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [B, D_ind, svdLimDiag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Set.indicator_of_notMem hj₀, Set.indicator_of_mem (Set.mem_compl hj₀)]
      · intro j _ hne
        by_cases hj : j ∈ S_fin
        · rw [hS_zero j hj, mul_zero]
        · have hcast_ne : Fin.castLE hd j₀ ≠ Fin.castLE hd j :=
            fun hc ↦ hne (Fin.castLE_injective hd hc).symm
          simp [B, D_ind, svdLimDiag_apply, hcast_ne, Matrix.mul_apply, Matrix.diagonal_apply,
            Set.indicator_of_notMem hj]
      · intro habs; exact absurd (Finset.mem_univ j₀) habs
    exact heval ▸ hrow

end FullColumnRankGaussian

end Papers.arxiv_2507_01167
