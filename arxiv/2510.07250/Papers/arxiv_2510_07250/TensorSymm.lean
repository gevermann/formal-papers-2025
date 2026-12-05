module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2510_07250.TensorOrbits
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Orthogonal Mode Action, Haar Sphere Rotation, and BB20 Tensor PCA Reduction

Formalization of the zero-TV-deficiency reduction `\label{lemma:reduction-tensor-BB20}` from
Section 3.1 and Appendix B.3 of `arXiv:2510.07250`, bridging the discrete-spike asymmetric
Gaussian Tensor PCA model of Brennan and Bresler (2020) to the continuous spherical-spike symmetric
Gaussian Tensor PCA model via symmetrization and Haar orthogonal mode rotation $U^{\otimes s}$.

## Main declarations

- `tensorModeAction`, `tensorModeIsometry`, `asymmGaussianTensorMeasure_map_tensorModeAction`:
  orthogonal mode action $U^{\otimes s}$ on order-`s` tensors, commutation with `symmetrizeTensor`,
  and invariance of `asymmGaussianTensorMeasure`.
- `rotateSphere`, `inner_rotateSphere_inv`, `map_rotateSphere_orthogonalGroupProbMeasure`:
  Haar `O(n)` rotation of the unit sphere pushing forward to `uniformSphereMeasure`.
- `discreteSpikeVec`, `discreteSpikeSphereMeasure`, `spikeTensor`, `bb20JointTensorPCAMeasure`,
  `contSymmJointTensorPCAMeasure`, `tensorBB20ReductionKernel`, `lemma_reduction_tensor_BB20_joint`,
  `lemma_reduction_tensor_BB20`: BB20 and continuous symmetric Tensor PCA joint laws and zero-TV
  reduction.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2510_07250

/-! ### Normalized Haar probability measure on `O(n)` -/

/-- Normalized Haar probability measure on the real orthogonal group `O(n)`, built from
`TauCeti.orthogonalGroupMeasure`. -/
def orthogonalGroupProbMeasure (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (TauCeti.orthogonalGroupMeasure n Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure n

private lemma orthogonalGroupMeasure_univ_ne_zero :
    ∀ n : ℕ, TauCeti.orthogonalGroupMeasure n Set.univ ≠ 0
  | 0 => by simp [TauCeti.orthogonalGroupMeasure_zero]
  | n + 1 => by
    rw [TauCeti.orthogonalGroupMeasure_univ_succ]
    exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (orthogonalGroupMeasure_univ_ne_zero n)

instance instIsProbabilityMeasureOrthogonalGroupProbMeasure (n : ℕ) :
    IsProbabilityMeasure (orthogonalGroupProbMeasure n) where
  measure_univ := by
    rw [orthogonalGroupProbMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero n) (measure_ne_top _ _)

instance instIsMulLeftInvariantOrthogonalGroupProbMeasure (n : ℕ) :
    (orthogonalGroupProbMeasure n).IsMulLeftInvariant := by
  dsimp only [orthogonalGroupProbMeasure]
  infer_instance

instance instIsMulRightInvariantOrthogonalGroupProbMeasure (n : ℕ) :
    (orthogonalGroupProbMeasure n).IsMulRightInvariant := by
  have : (orthogonalGroupProbMeasure n).IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior (orthogonalGroupProbMeasure n)
      Set.univ isCompact_univ (by simp) (by simp) (measure_ne_top _ _)
  exact MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _

theorem map_orthogonalGroupLastColumn_orthogonalGroupProbMeasure (m : ℕ) :
    (orthogonalGroupProbMeasure (m + 1)).map (TauCeti.orthogonalGroupLastColumn m) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [orthogonalGroupProbMeasure, Measure.map_smul,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure,
    TauCeti.orthogonalGroupMeasure_univ_succ,
    TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
    ENNReal.mul_inv (Or.inl (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)))
      (Or.inl (measure_ne_top _ _)),
    mul_assoc, ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero m) (measure_ne_top _ _),
    mul_one]
  exact (TauCeti.continuous_orthogonalGroupLastColumn m).measurable.aemeasurable

/-! ### Orthogonal mode action `U^{⊗ s}` and asymmetric Gaussian noise invariance -/

/-- Multilinear orthogonal mode action $(U^{\otimes s})(T)$ on order-`s` tensors. -/
def tensorModeAction {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (T : (Fin s → Fin n) → ℝ) : (Fin s → Fin n) → ℝ :=
  fun idx ↦ ∑ j : Fin s → Fin n, (∏ k, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) * T j
theorem tensorModeAction_def {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (T : (Fin s → Fin n) → ℝ) (idx : Fin s → Fin n) : tensorModeAction U T idx =
      ∑ j : Fin s → Fin n, (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) * T j := rfl
theorem measurable_tensorModeAction_uncurry (s n : ℕ) :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ × ((Fin s → Fin n) → ℝ) ↦
      tensorModeAction p.1 p.2 :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum _ fun j _ ↦
    (Finset.measurable_prod _ fun _ _ ↦
      (Matrix.measurable_apply.comp measurable_subtype_coe).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)
theorem tensorModeAction_add {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (T₁ T₂ : (Fin s → Fin n) → ℝ) :
    tensorModeAction U (T₁ + T₂) = tensorModeAction U T₁ + tensorModeAction U T₂ := by
  ext idx; simp [tensorModeAction, mul_add, Finset.sum_add_distrib]
theorem tensorModeAction_smul {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (c : ℝ)
    (T : (Fin s → Fin n) → ℝ) : tensorModeAction U (c • T) = c • tensorModeAction U T := by
  ext idx; simp only [tensorModeAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem tensorModeAction_one {s n : ℕ} (T : (Fin s → Fin n) → ℝ) :
    tensorModeAction (1 : Matrix.orthogonalGroup (Fin n) ℝ) T = T := by
  ext idx
  have hterm : ∀ j : Fin s → Fin n,
      (∏ k : Fin s, (1 : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) * T j =
        if j = idx then T idx else 0 := fun j ↦ by
    by_cases hji : j = idx
    · subst hji; simp
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hji
      rw [ite_eq_right hji, Finset.prod_eq_zero (Finset.mem_univ k₀)
        (by simp [Matrix.one_apply_ne (Ne.symm hk₀)]), zero_mul]
  simp [tensorModeAction, hterm]
theorem tensorModeAction_mul {s n : ℕ} (U V : Matrix.orthogonalGroup (Fin n) ℝ)
    (T : (Fin s → Fin n) → ℝ) :
    tensorModeAction (U * V) T = tensorModeAction U (tensorModeAction V T) := by
  ext idx
  have h1 : ∀ l : Fin s → Fin n, (∏ k : Fin s, ((U : Matrix (Fin n) (Fin n) ℝ) *
        (V : Matrix (Fin n) (Fin n) ℝ)) (idx k) (l k)) =
      ∑ j : Fin s → Fin n, (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) *
        (∏ k : Fin s, (V : Matrix (Fin n) (Fin n) ℝ) (j k) (l k)) := fun l ↦ by
    simp only [Matrix.mul_apply]; rw [Fintype.prod_sum fun k m ↦
      (U : Matrix (Fin n) (Fin n) ℝ) (idx k) m * (V : Matrix (Fin n) (Fin n) ℝ) m (l k)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
  simp only [tensorModeAction, Submonoid.coe_mul]
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem tensorModeAction_rank1Tensor {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : Fin n → ℝ) :
    tensorModeAction (s := s) U (rank1Tensor v) =
      rank1Tensor ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
  ext idx; simp only [tensorModeAction, rank1Tensor_apply, Matrix.mulVec, dotProduct]
  rw [Fintype.prod_sum fun k c ↦ (U : Matrix (Fin n) (Fin n) ℝ) (idx k) c * v c]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_mul_distrib).symm
theorem tensorModeAction_permuteTensor {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (π : Equiv.Perm (Fin s)) (T : (Fin s → Fin n) → ℝ) :
    tensorModeAction U (permuteTensor π T) = permuteTensor π (tensorModeAction U T) := by
  ext idx; simp only [tensorModeAction, permuteTensor_apply]
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Fin n) π.symm) _ _ fun j ↦ ?_
  have heq : (Equiv.piCongrLeft' (fun _ ↦ Fin n) π.symm j : Fin s → Fin n) = j ∘ π := rfl
  simp only [heq]; congr 1
  exact (Fintype.prod_equiv π (fun k ↦ (U : Matrix (Fin n) (Fin n) ℝ) (idx (π k)) (j (π k)))
    (fun k ↦ (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) fun _ ↦ rfl).symm
theorem tensorModeAction_symmetrizeTensor {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (T : (Fin s → Fin n) → ℝ) :
    tensorModeAction U (symmetrizeTensor T) = symmetrizeTensor (tensorModeAction U T) := by
  ext idx; simp only [tensorModeAction, symmetrizeTensor_apply]
  have h1 : ∀ j : Fin s → Fin n, (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) *
      ((s ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin s), T (j ∘ π)) = ∑ π : Equiv.Perm (Fin s),
        (s ! : ℝ)⁻¹ * ((∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) * T (j ∘ π)) :=
    fun j ↦ by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]; simp only [← Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun π _ ↦ congrFun (tensorModeAction_permuteTensor U π T) idx
theorem sum_sq_tensorModeAction {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (T : (Fin s → Fin n) → ℝ) :
    ∑ idx : Fin s → Fin n, (tensorModeAction U T idx) ^ 2 = ∑ j : Fin s → Fin n, (T j) ^ 2 := by
  have hU : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  have hcol : ∀ a b : Fin n,
      (∑ i : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i a * (U : Matrix (Fin n) (Fin n) ℝ) i b) =
        if a = b then 1 else 0 := fun a b ↦ by
    have h := congrFun (congrFun hU a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h; simpa only [Matrix.transpose_apply] using h
  have hprod_ortho : ∀ j l : Fin s → Fin n,
      (∑ idx : Fin s → Fin n, (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) *
        (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (l k))) =
      if j = l then 1 else 0 := fun j l ↦ by
    have hps := (Fintype.prod_sum fun k i ↦
      (U : Matrix (Fin n) (Fin n) ℝ) i (j k) * (U : Matrix (Fin n) (Fin n) ℝ) i (l k)).symm
    simp_rw [Finset.prod_mul_distrib] at hps; rw [hps]; simp_rw [hcol]
    by_cases hjl : j = l
    · subst hjl; simp
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hjl
      rw [ite_eq_right hjl]; exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)
  simp_rw [sq, tensorModeAction, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hstep : ∑ j : Fin s → Fin n, ∑ idx : Fin s → Fin n, ∑ l : Fin s → Fin n,
      (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) * T j *
      ((∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (l k)) * T l) =
      ∑ j : Fin s → Fin n, ∑ l : Fin s → Fin n,
        (∑ idx : Fin s → Fin n, (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (j k)) *
          (∏ k : Fin s, (U : Matrix (Fin n) (Fin n) ℝ) (idx k) (l k))) * (T j * T l) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hstep]; simp_rw [hprod_ortho]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Linear isometry on `EuclideanSpace ℝ (Fin s → Fin n)` induced by `tensorModeAction U`. -/
def tensorModeIsometry {s n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin s → Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin s → Fin n) where
  toFun x := WithLp.toLp 2 (tensorModeAction U x.ofLp)
  invFun x := WithLp.toLp 2 (tensorModeAction U⁻¹ x.ofLp)
  left_inv x := WithLp.ofLp_injective 2 <| by
    change tensorModeAction U⁻¹ (tensorModeAction U x.ofLp) = x.ofLp
    rw [← tensorModeAction_mul, inv_mul_cancel, tensorModeAction_one]
  right_inv x := WithLp.ofLp_injective 2 <| by
    change tensorModeAction U (tensorModeAction U⁻¹ x.ofLp) = x.ofLp
    rw [← tensorModeAction_mul, mul_inv_cancel, tensorModeAction_one]
  map_add' x y := WithLp.ofLp_injective 2 (tensorModeAction_add U x.ofLp y.ofLp)
  map_smul' c x := WithLp.ofLp_injective 2 (tensorModeAction_smul U c x.ofLp)
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    simpa [Real.norm_eq_abs, sq_abs] using sum_sq_tensorModeAction U x.ofLp
theorem asymmGaussianTensorMeasure_map_tensorModeAction {s n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (asymmGaussianTensorMeasure s n).map (tensorModeAction U) = asymmGaussianTensorMeasure s n := by
  have hm_act : Measurable (tensorModeAction (s := s) U) :=
    (measurable_tensorModeAction_uncurry s n).comp (measurable_const.prodMk measurable_id)
  rw [← asymmGaussianTensorMeasure_eq_map_stdGaussian,
    Measure.map_map hm_act (PiLp.continuous_ofLp 2 _).measurable]
  have hcomp : tensorModeAction U ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin s → Fin n) → _) =
      WithLp.ofLp ∘ (tensorModeIsometry U) := rfl
  rw [hcomp, ← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (tensorModeIsometry U).continuous.measurable,
    ProbabilityTheory.stdGaussian_map (tensorModeIsometry U)]

/-! ### Haar sphere rotation, BB20 discrete-spike model, and `lemma:reduction-tensor-BB20` -/

/-- Rotation of the unit sphere `sphere (0 : EuclideanSpace ℝ (Fin n)) 1` by `U : O(n)`. -/
def rotateSphere {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv U v, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
    exact v.2⟩
@[simp] theorem coe_rotateSphere {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (rotateSphere U v : EuclideanSpace ℝ (Fin n)) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U v := rfl
theorem continuous_rotateSphere_uncurry (n : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ rotateSphere p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd)))
theorem measurable_rotateSphere_uncurry (n : ℕ) :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ rotateSphere p.1 p.2 :=
  (continuous_rotateSphere_uncurry n).measurable
theorem inner_rotateSphere_inv {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (a v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪(rotateSphere U⁻¹ a : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫ =
      ⟪(a : EuclideanSpace ℝ (Fin n)), (rotateSphere U v : EuclideanSpace ℝ (Fin n))⟫ := by
  let L := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have ha : (rotateSphere U⁻¹ a : EuclideanSpace ℝ (Fin n)) = L.symm a := by
    rw [coe_rotateSphere]
    have hinv : Matrix.UnitaryGroup.toLinearIsometryEquiv U⁻¹ = L.symm := by
      ext x; simp [L]
    exact congrArg (fun f ↦ f (a : EuclideanSpace ℝ (Fin n))) hinv
  rw [ha, coe_rotateSphere, ← L.inner_map_map (L.symm a) v, L.apply_symm_apply]

/-- Rotating a fixed unit vector `w ∈ S^{n-1}` by Haar `U ~ O(n)` yields `uniformSphereMeasure`. -/
theorem map_rotateSphere_orthogonalGroupProbMeasure {n : ℕ} (hn : 0 < n)
    (w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (orthogonalGroupProbMeasure n).map (fun U ↦ rotateSphere U w) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨U₀, hU₀⟩ := TauCeti.orthogonalGroupLastColumn_surjective m w
  have hm_mul : Measurable (fun U : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦ U * U₀) :=
    (continuous_id.mul continuous_const).measurable
  have hfun : (fun U : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦ rotateSphere U w) =
      (TauCeti.orthogonalGroupLastColumn m) ∘ (fun U ↦ U * U₀) := by
    funext U; apply Subtype.ext
    rw [Function.comp_apply, TauCeti.coe_orthogonalGroupLastColumn, coe_rotateSphere, ← hU₀,
      TauCeti.coe_orthogonalGroupLastColumn, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
  rw [hfun, ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn m).measurable hm_mul,
    MeasureTheory.map_mul_right_eq_self (orthogonalGroupProbMeasure (m + 1)) U₀,
    map_orthogonalGroupLastColumn_orthogonalGroupProbMeasure m]

/-- Discrete spike vector in `{-1/√n, 1/√n}^n ⊆ S^{n-1}` from Boolean signs `b : Fin n → Bool`. -/
def discreteSpikeVec (n : ℕ) (hn : 0 < n) (b : Fin n → Bool) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨WithLp.toLp 2 (fun i ↦ (if b i then (1 : ℝ) else -1) / Real.sqrt n), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsq : ∀ i : Fin n, ‖(if b i then (1 : ℝ) else -1) / Real.sqrt n‖ ^ 2 = (n : ℝ)⁻¹ :=
      fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        cases b i <;> simp
    have hsum : ∑ i : Fin n, ‖(if b i then (1 : ℝ) else -1) / Real.sqrt n‖ ^ 2 = 1 := by
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0)
    change Real.sqrt (∑ i : Fin n, ‖(if b i then (1 : ℝ) else -1) / Real.sqrt n‖ ^ 2) = 1
    rw [hsum, Real.sqrt_one]⟩
/-- Uniform discrete spike law on `{-1/√n, 1/√n}^n ⊆ S^{n-1}`. -/
def discreteSpikeSphereMeasure (n : ℕ) (hn : 0 < n) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toMeasure.map (discreteSpikeVec n hn)
theorem discreteSpikeSphereMeasure_def (n : ℕ) (hn : 0 < n) : discreteSpikeSphereMeasure n hn =
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toMeasure.map (discreteSpikeVec n hn) :=
      rfl
instance instIsProbabilityMeasureDiscreteSpikeSphereMeasure (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (discreteSpikeSphereMeasure n hn) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance

/-- Spike tensor $\beta (\sqrt{n} v)^{\otimes s}$ from a unit vector $v \in \mathbb{S}^{n-1}$. -/
def spikeTensor (s n : ℕ) (β : ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (Fin s → Fin n) → ℝ :=
  fun idx ↦ β * rank1Tensor (fun i ↦ Real.sqrt n * (v : EuclideanSpace ℝ (Fin n)).ofLp i) idx
theorem spikeTensor_def (s n : ℕ) (β : ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (idx : Fin s → Fin n) : spikeTensor s n β v idx =
      β * rank1Tensor (fun i ↦ Real.sqrt n * (v : EuclideanSpace ℝ (Fin n)).ofLp i) idx := rfl
theorem measurable_spikeTensor (s n : ℕ) (β : ℝ) : Measurable (spikeTensor s n β) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_const.mul (Finset.measurable_prod _ fun _ _ ↦
    measurable_const.mul ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).measurable.eval)
theorem tensorPCAGaussianMeasure_eq_spikeTensor_add (s n : ℕ) (β : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tensorPCAGaussianMeasure s n β (v : EuclideanSpace ℝ (Fin n)).ofLp =
      (symmGaussianTensorMeasure s n).map (fun ζ ↦ spikeTensor s n β v + ζ) := rfl

/-- Joint law `(ṽ, T̃)` of the BB20 discrete-spike asymmetric-noise Tensor PCA model. -/
def bb20JointTensorPCAMeasure (s n : ℕ) (hn : 0 < n) (β : ℝ) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) :=
  ((discreteSpikeSphereMeasure n hn).prod (asymmGaussianTensorMeasure s n)).map
    fun p ↦ (p.1, spikeTensor s n β p.1 + p.2)
theorem bb20JointTensorPCAMeasure_def (s n : ℕ) (hn : 0 < n) (β : ℝ) :
    bb20JointTensorPCAMeasure s n hn β =
      ((discreteSpikeSphereMeasure n hn).prod (asymmGaussianTensorMeasure s n)).map
        fun p ↦ (p.1, spikeTensor s n β p.1 + p.2) := rfl
instance instIsProbabilityMeasureBB20JointTensorPCAMeasure (s n : ℕ) (hn : 0 < n) (β : ℝ) :
    IsProbabilityMeasure (bb20JointTensorPCAMeasure s n hn β) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk
    (((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd)).aemeasurable).mpr
    inferInstance

/-- Joint law `(v, T)` of the continuous-spike symmetric-noise Tensor PCA model. -/
def contSymmJointTensorPCAMeasure (s n : ℕ) (β : ℝ) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) :=
  ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
      (symmGaussianTensorMeasure s n)).map fun p ↦ (p.1, spikeTensor s n β p.1 + p.2)
theorem contSymmJointTensorPCAMeasure_def (s n : ℕ) (β : ℝ) :
    contSymmJointTensorPCAMeasure s n β =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod
        (symmGaussianTensorMeasure s n)).map fun p ↦ (p.1, spikeTensor s n β p.1 + p.2) := rfl
theorem isProbabilityMeasure_contSymmJointTensorPCAMeasure {s n : ℕ} (hn : 0 < n) (β : ℝ) :
    IsProbabilityMeasure (contSymmJointTensorPCAMeasure s n β) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [contSymmJointTensorPCAMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk
    (((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd)).aemeasurable).mpr
    inferInstance

/-- Full BB20-to-continuous reduction kernel $\mathcal{R} = \mathcal{R}_2 \circ \mathcal{R}_1$:
symmetrize `T` and rotate all `s` modes by an independent Haar orthogonal matrix `U ~ O(n)`. -/
def tensorBB20ReductionKernel (s n : ℕ) :
    ProbabilityTheory.Kernel ((Fin s → Fin n) → ℝ) ((Fin s → Fin n) → ℝ) :=
  ((ProbabilityTheory.Kernel.const ((Fin s → Fin n) → ℝ)
      (orthogonalGroupProbMeasure n) ×ₖ
    ProbabilityTheory.Kernel.id).map fun p ↦ tensorModeAction p.1 p.2).comap
      symmetrizeTensor (measurable_symmetrizeTensor s n)
instance instIsMarkovKernelTensorBB20ReductionKernel (s n : ℕ) :
    IsMarkovKernel (tensorBB20ReductionKernel s n) := by
  dsimp [tensorBB20ReductionKernel]
  have : IsMarkovKernel ((ProbabilityTheory.Kernel.const ((Fin s → Fin n) → ℝ)
      (orthogonalGroupProbMeasure n) ×ₖ ProbabilityTheory.Kernel.id).map
        fun p ↦ tensorModeAction p.1 p.2) :=
    ProbabilityTheory.Kernel.IsMarkovKernel.map _ (measurable_tensorModeAction_uncurry s n)
  infer_instance
theorem tensorBB20ReductionKernel_apply (s n : ℕ) (T : (Fin s → Fin n) → ℝ) :
    tensorBB20ReductionKernel s n T =
      (orthogonalGroupProbMeasure n).map
        (fun U ↦ tensorModeAction U (symmetrizeTensor T)) := by
  have hm : Measurable fun x : Matrix.orthogonalGroup (Fin n) ℝ ↦ (x, symmetrizeTensor T) :=
    Measurable.prodMk (fun _ h ↦ h) measurable_const
  rw [tensorBB20ReductionKernel, ProbabilityTheory.Kernel.comap_apply,
    ProbabilityTheory.Kernel.map_apply _ (measurable_tensorModeAction_uncurry s n),
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.const_apply,
    ProbabilityTheory.Kernel.id_apply, Measure.prod_dirac,
    Measure.map_map (measurable_tensorModeAction_uncurry s n) hm]; rfl

private lemma rotate_spike_symm_eq (s n : ℕ) (β : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (ζ : (Fin s → Fin n) → ℝ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (rotateSphere U v, tensorModeAction U (symmetrizeTensor (spikeTensor s n β v + ζ))) =
      (rotateSphere U v,
        spikeTensor s n β (rotateSphere U v) + symmetrizeTensor (tensorModeAction U ζ)) := by
  refine Prod.ext rfl ?_; dsimp only
  rw [symmetrizeTensor_add, tensorModeAction_add, tensorModeAction_symmetrizeTensor]
  congr 1
  · have hvec : ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        (fun i ↦ Real.sqrt n * (v : EuclideanSpace ℝ (Fin n)).ofLp i)) =
        fun i ↦ Real.sqrt n * (rotateSphere U v : EuclideanSpace ℝ (Fin n)).ofLp i := by
      rw [show (fun i ↦ Real.sqrt n * (v : EuclideanSpace ℝ (Fin n)).ofLp i) =
        Real.sqrt n • (v : EuclideanSpace ℝ (Fin n)).ofLp from rfl, Matrix.mulVec_smul]
      ext i; rw [coe_rotateSphere,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
    rw [show spikeTensor s n β v =
      β • rank1Tensor (fun i ↦ Real.sqrt n * (v : EuclideanSpace ℝ (Fin n)).ofLp i) from rfl,
      tensorModeAction_smul, tensorModeAction_rank1Tensor, hvec, symmetrizeTensor_smul,
      symmetrizeTensor_rank1Tensor]; rfl
  · exact tensorModeAction_symmetrizeTensor U ζ

/-- **Lemma `lemma:reduction-tensor-BB20` (Joint Coupling Form)**: sampling `(ṽ, T̃)` from BB20
and drawing independent Haar `U ~ O(n)` yields `(U ṽ, U^{⊗ s}(R_1(T̃))) =^d (v, T)`. -/
theorem lemma_reduction_tensor_BB20_joint (s n : ℕ) (hn : 0 < n) (β : ℝ) :
    ((bb20JointTensorPCAMeasure s n hn β).prod
        (orthogonalGroupProbMeasure n)).map
      (fun q ↦ (rotateSphere q.2 q.1.1, tensorModeAction q.2 (symmetrizeTensor q.1.2))) =
      contSymmJointTensorPCAMeasure s n β := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1; let Tens := (Fin s → Fin n) → ℝ
  let ρ_U := orthogonalGroupProbMeasure n
  let ρ_sph := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let f₁ : S × Tens → S × Tens := fun p ↦ (p.1, spikeTensor s n β p.1 + p.2)
  have hf₁ : Measurable f₁ :=
    measurable_fst.prodMk (((measurable_spikeTensor s n β).comp measurable_fst).add measurable_snd)
  let f₂ : (S × Tens) × Matrix.orthogonalGroup (Fin n) ℝ → S × Tens :=
    fun q ↦ (rotateSphere q.2 q.1.1, tensorModeAction q.2 (symmetrizeTensor q.1.2))
  have hf₂ : Measurable f₂ := ((measurable_rotateSphere_uncurry n).comp
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
    ((measurable_tensorModeAction_uncurry s n).comp (measurable_snd.prodMk
      ((measurable_symmetrizeTensor s n).comp (measurable_snd.comp measurable_fst))))
  refine Measure.ext fun A hA ↦ ?_
  have h1A : Measurable (A.indicator (1 : S × Tens → ℝ≥0∞)) := measurable_const.indicator hA
  let g : S × Tens → ℝ≥0∞ := fun p ↦ ∫⁻ U, A.indicator 1 (f₂ (p, U)) ∂ρ_U
  have hg_meas : Measurable g := (h1A.comp hf₂).lintegral_prod_right'
  have hswap : ∀ v : S, ∫⁻ ζ, g (f₁ (v, ζ)) ∂(asymmGaussianTensorMeasure s n) =
      ∫⁻ U, ∫⁻ ζ, A.indicator 1 (f₂ (f₁ (v, ζ), U)) ∂(asymmGaussianTensorMeasure s n) ∂ρ_U :=
    fun v ↦ lintegral_lintegral_swap ((h1A.comp hf₂).comp
      ((hf₁.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)).aemeasurable
  have hH_meas : Measurable fun w : S ↦
      ∫⁻ ζ'', A.indicator 1 (w, spikeTensor s n β w + ζ'') ∂(symmGaussianTensorMeasure s n) :=
    (h1A.comp hf₁).lintegral_prod_right'
  have hinner : ∀ v : S,
      (∫⁻ U, ∫⁻ ζ, A.indicator 1 (f₂ (f₁ (v, ζ), U)) ∂(asymmGaussianTensorMeasure s n) ∂ρ_U) =
      ∫⁻ w, ∫⁻ ζ'', A.indicator 1 (w, spikeTensor s n β w + ζ'')
        ∂(symmGaussianTensorMeasure s n) ∂ρ_sph := fun v ↦ by
    have hstep : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
        (∫⁻ ζ, A.indicator 1 (f₂ (f₁ (v, ζ), U)) ∂(asymmGaussianTensorMeasure s n)) =
          ∫⁻ ζ'', A.indicator 1 (rotateSphere U v,
            spikeTensor s n β (rotateSphere U v) + ζ'') ∂(symmGaussianTensorMeasure s n) :=
      fun U ↦ by
        simp_rw [f₁, f₂, rotate_spike_symm_eq s n β v _ U]
        have hm1 : Measurable fun ζ' : Tens ↦ A.indicator (1 : S × Tens → ℝ≥0∞)
            (rotateSphere U v, spikeTensor s n β (rotateSphere U v) + symmetrizeTensor ζ') :=
          h1A.comp
            (measurable_const.prodMk (measurable_const.add (measurable_symmetrizeTensor s n)))
        have hm2 : Measurable (tensorModeAction (s := s) U) :=
          (measurable_tensorModeAction_uncurry s n).comp (measurable_const.prodMk measurable_id)
        have hm3 : Measurable fun ζ'' : Tens ↦ A.indicator (1 : S × Tens → ℝ≥0∞)
            (rotateSphere U v, spikeTensor s n β (rotateSphere U v) + ζ'') :=
          h1A.comp (measurable_const.prodMk (measurable_const.add measurable_id))
        rw [← lintegral_map hm1 hm2, asymmGaussianTensorMeasure_map_tensorModeAction U,
          symmGaussianTensorMeasure_def, lintegral_map hm3 (measurable_symmetrizeTensor s n)]
    have hm_rot : Measurable fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ rotateSphere U v :=
      (measurable_rotateSphere_uncurry n).comp (Measurable.prodMk (fun _ h ↦ h) measurable_const)
    simp_rw [hstep]
    exact (lintegral_map hH_meas hm_rot).symm.trans
      (by rw [map_rotateSphere_orthogonalGroupProbMeasure hn v])
  rw [← lintegral_indicator_one hA, lintegral_map h1A hf₂,
    lintegral_prod (fun q ↦ A.indicator 1 (f₂ q)) (h1A.comp hf₂).aemeasurable,
    bb20JointTensorPCAMeasure_def, lintegral_map hg_meas hf₁,
    lintegral_prod (fun p ↦ g (f₁ p)) (hg_meas.comp hf₁).aemeasurable]
  rw [lintegral_congr fun v ↦ (hswap v).trans (hinner v), lintegral_const, measure_univ, mul_one]
  change ∫⁻ w, ∫⁻ ζ'', A.indicator 1 (f₁ (w, ζ'')) ∂(symmGaussianTensorMeasure s n) ∂ρ_sph = _
  rw [← lintegral_prod (fun p ↦ A.indicator 1 (f₁ p)) (h1A.comp hf₁).aemeasurable,
    ← lintegral_map h1A hf₁, lintegral_indicator_one hA, contSymmJointTensorPCAMeasure_def]

/-- **Lemma `lemma:reduction-tensor-BB20` (Marginal Zero-TV Form)**: pushing the BB20 tensor
law forward along `tensorBB20ReductionKernel s n` yields the exact continuous symmetric law. -/
theorem lemma_reduction_tensor_BB20 (s n : ℕ) (hn : 0 < n) (β : ℝ) :
    ((bb20JointTensorPCAMeasure s n hn β).map Prod.snd).bind (tensorBB20ReductionKernel s n) =
        (contSymmJointTensorPCAMeasure s n β).map Prod.snd ∧
      probTvDist
          (((bb20JointTensorPCAMeasure s n hn β).map Prod.snd).bind
            (tensorBB20ReductionKernel s n))
          ((contSymmJointTensorPCAMeasure s n β).map Prod.snd) = 0 := by
  have hm_act := measurable_tensorModeAction_uncurry s n
  have hm_joint : Measurable (fun q :
        (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ((Fin s → Fin n) → ℝ)) ×
          Matrix.orthogonalGroup (Fin n) ℝ ↦
        (rotateSphere q.2 q.1.1, tensorModeAction q.2 (symmetrizeTensor q.1.2))) :=
    ((measurable_rotateSphere_uncurry n).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (hm_act.comp (measurable_snd.prodMk
        ((measurable_symmetrizeTensor s n).comp (measurable_snd.comp measurable_fst))))
  have heq : ((bb20JointTensorPCAMeasure s n hn β).map Prod.snd).bind
        (tensorBB20ReductionKernel s n) = (contSymmJointTensorPCAMeasure s n β).map Prod.snd := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA (tensorBB20ReductionKernel s n).aemeasurable,
      lintegral_map ((tensorBB20ReductionKernel s n).measurable_coe hA) measurable_snd,
      ← lemma_reduction_tensor_BB20_joint s n hn β, Measure.map_apply measurable_snd hA,
      Measure.map_apply hm_joint (measurable_snd hA),
      Measure.prod_apply (hm_joint (measurable_snd hA))]
    refine lintegral_congr fun p ↦ ?_
    have hm_app : Measurable fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
        tensorModeAction U (symmetrizeTensor p.2) :=
      hm_act.comp (Measurable.prodMk (fun _ h ↦ h) measurable_const)
    rw [tensorBB20ReductionKernel_apply, Measure.map_apply hm_app hA]; rfl
  exact ⟨heq, by rw [heq, probTvDist_self]⟩

end Papers.arxiv_2510_07250
