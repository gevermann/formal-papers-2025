module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2506_12157.ParallelepipedDecomp
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Local and Expected Scaling Effect and Skewness Effect

Formalizes Sections 4.1–5.2 and `Cor:singular_values` of `arXiv:2506.12157v1` on top of
`ParallelepipedDecomp`: row-permutation equivariance (`singularValue_submatrix_equiv`,
`norm_rowPerp_submatrix_equiv`), `qoiJacobian`, `localScalingEffect`, `harmonicMean`,
`expectedScalingEffect`, `skewnessVec`, `localSkewness`, `cor_singular_values`,
`qoiLocalSkewness`, `expectedSkewness`, and non-vacuity witnesses (`witnessJ`, `skewJ`, `orthoJ`).
-/

public section

namespace Papers.arxiv_2506_12157

open MeasureTheory
open scoped Matrix RealInnerProductSpace ENNReal ComplexOrder

/-! ### 1. Row-Permutation Equivariance for Singular Values and Row Residuals -/

private lemma permMatrix_mul {m n : ℕ} (e : Equiv.Perm (Fin m)) (J : Matrix (Fin m) (Fin n) ℝ) :
    J.submatrix e id = ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix e id) * J := by
  ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · exact fun h ↦ absurd (Finset.mem_univ (e i)) h

private lemma permMatrix_isOrthonormalCols {m : ℕ} (e : Equiv.Perm (Fin m)) :
    ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix e id).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm a)]
  · simp
  · intro i _ hi; simp [show e i ≠ a from fun h ↦ hi (e.injective (by simpa using h))]
  · exact fun h ↦ absurd (Finset.mem_univ (e.symm a)) h

/-- Permuting the rows of `J : Matrix (Fin m) (Fin n) ℝ` preserves every singular value. -/
theorem singularValue_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) (k : Fin m) :
    (J.submatrix e id).singularValue k = J.singularValue k :=
  permMatrix_mul e J ▸ (permMatrix_isOrthonormalCols e).singularValue_mul_left J k

/-- Permuting the rows of `J` permutes `rowVec J`. -/
@[simp] theorem rowVec_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) (k : Fin m) : rowVec (J.submatrix e id) k = rowVec J (e k) := by
  ext j; simp

/-- Permuting the rows of `J` leaves `rowSpace J` invariant. -/
@[simp] theorem rowSpace_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) : rowSpace (J.submatrix e id) = rowSpace J := by
  rw [rowSpace_def, rowSpace_def, show rowVec (J.submatrix e id) = rowVec J ∘ e from
    funext fun k ↦ rowVec_submatrix_equiv J e k, Set.range_comp, e.range_eq_univ, Set.image_univ]

/-- Permuting the rows of `J` permutes `otherRowSpace J`. -/
@[simp] theorem otherRowSpace_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) (k : Fin m) :
    otherRowSpace (J.submatrix e id) k = otherRowSpace J (e k) := by
  rw [otherRowSpace_def, otherRowSpace_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨i, hik, hv⟩ ↦ ⟨e i, fun h ↦ hik (e.injective h), ?_⟩,
    fun ⟨i, hie, hv⟩ ↦ ⟨e.symm i, fun h ↦ hie (by simpa using congrArg e h), ?_⟩⟩
  · simpa [rowVec_submatrix_equiv] using hv
  · simpa [rowVec_submatrix_equiv] using hv

/-- Permuting the rows of `J` permutes `rowProj J`. -/
@[simp] theorem rowProj_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) (k : Fin m) : rowProj (J.submatrix e id) k = rowProj J (e k) := by
  rw [rowProj_def, rowProj_def, otherRowSpace_submatrix_equiv, rowVec_submatrix_equiv]

/-- Permuting the rows of `J` permutes `rowPerp J`. -/
@[simp] theorem rowPerp_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) (k : Fin m) : rowPerp (J.submatrix e id) k = rowPerp J (e k) := by
  rw [rowPerp_def, rowPerp_def, rowVec_submatrix_equiv, rowProj_submatrix_equiv]

/-- Permuting the rows of `J` permutes the residual norms `‖rowPerp J k‖`. -/
theorem norm_rowPerp_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) (k : Fin m) :
    ‖rowPerp (J.submatrix e id) k‖ = ‖rowPerp J (e k)‖ := by rw [rowPerp_submatrix_equiv]

/-! ### 2. Jacobian Matrix of a QoI Map -/

/-- Jacobian matrix `J_Q(x) ∈ ℝ^{m × n}` of `Q : (Fin n → ℝ) → (Fin m → ℝ)` at `x`. -/
noncomputable def qoiJacobian {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m)) (fderiv ℝ Q x).toLinearMap

/-- Definitional expansion of `qoiJacobian`. -/
theorem qoiJacobian_def {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    qoiJacobian Q x = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
      (fderiv ℝ Q x).toLinearMap := by rfl

/-- Entrywise evaluation of `qoiJacobian`. -/
theorem qoiJacobian_apply {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ)
    (i : Fin m) (j : Fin n) : qoiJacobian Q x i j = fderiv ℝ Q x (Pi.single j 1) i := by
  rw [qoiJacobian_def, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]; rfl

/-- The Jacobian of an affine map `y ↦ J *ᵥ y + c` is constantly `J`. -/
@[simp] theorem qoiJacobian_affine {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (x : Fin n → ℝ) : qoiJacobian (fun y ↦ J *ᵥ y + c) x = J := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin J).toContinuousLinearMap
  ext i j
  rw [qoiJacobian_apply, show (fun y ↦ J *ᵥ y + c) = fun y ↦ L y + c from rfl, fderiv_add_const,
    L.fderiv]
  change (J *ᵥ Pi.single j 1) i = J i j; simp

/-- The Jacobian of a linear map `y ↦ J *ᵥ y` is constantly `J`. -/
@[simp] theorem qoiJacobian_linear {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    qoiJacobian (fun y ↦ J *ᵥ y) x = J := by
  simpa only [add_zero] using qoiJacobian_affine J 0 x

/-- Output coordinate permutations permute the rows of `qoiJacobian Q x` where differentiable. -/
theorem qoiJacobian_comp_equiv {m n : ℕ} {Q : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hQ : DifferentiableAt ℝ Q x) (e : Equiv.Perm (Fin m)) :
    qoiJacobian (fun y i ↦ Q y (e i)) x = (qoiJacobian Q x).submatrix e id := by
  let P : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    { toFun := fun y i ↦ y (e i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_pi fun i ↦ continuous_apply (e i) }
  have hf := (P.hasFDerivAt.comp x hQ.hasFDerivAt).fderiv
  ext i j
  rw [qoiJacobian_apply, show (fun y i ↦ Q y (e i)) = P ∘ Q from rfl, hf, Matrix.submatrix_apply,
    id_eq, qoiJacobian_apply]; rfl

/-! ### 3. Local Scaling Effect (`def:local-scaling`, Eq. (741)) -/

/-- **Local scaling effect** (`def:local-scaling`, Eq. (741)) of `J : Matrix (Fin m) (Fin n) ℝ`,
defined as `(∏ k, σ_k(J))⁻¹` in `ℝ≥0∞` (taking value `⊤` when `J.rank < m`). -/
noncomputable def localScalingEffect {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0∞ :=
  (∏ k : Fin m, ENNReal.ofReal (J.singularValue k))⁻¹

/-- Definitional expansion of `localScalingEffect`. -/
theorem localScalingEffect_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    localScalingEffect J = (∏ k : Fin m, ENNReal.ofReal (J.singularValue k))⁻¹ := by rfl

/-- Reciprocal of `localScalingEffect J` equals the product of singular values. -/
theorem localScalingEffect_inv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    (localScalingEffect J)⁻¹ = ENNReal.ofReal (∏ k : Fin m, J.singularValue k) := by
  rw [localScalingEffect_def, inv_inv,
    ← ENNReal.ofReal_prod_of_nonneg fun (k : Fin m) _ ↦ Matrix.singularValue_nonneg J k]

/-- `localScalingEffect J` never vanishes. -/
@[simp] theorem localScalingEffect_ne_zero {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    localScalingEffect J ≠ 0 := by
  rw [localScalingEffect_def, ne_eq, ENNReal.inv_eq_zero,
    ← ENNReal.ofReal_prod_of_nonneg fun (k : Fin m) _ ↦ Matrix.singularValue_nonneg J k]
  exact ENNReal.ofReal_ne_top

/-- `localScalingEffect J` is always strictly positive in `ℝ≥0∞`. -/
theorem localScalingEffect_pos {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    0 < localScalingEffect J := pos_iff_ne_zero.mpr (localScalingEffect_ne_zero J)

/-- For full-row-rank `J`, `localScalingEffect J = ENNReal.ofReal (∏ k, J.singularValue k)⁻¹`. -/
theorem localScalingEffect_of_rank_eq {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) :
    localScalingEffect J = ENNReal.ofReal (∏ k : Fin m, J.singularValue k)⁻¹ := by
  have hpos : 0 < ∏ k : Fin m, J.singularValue k :=
    Finset.prod_pos fun k _ ↦ Matrix.singularValue_pos_of_lt_rank (by rw [hrank]; exact k.2)
  rw [localScalingEffect_def,
    ← ENNReal.ofReal_prod_of_nonneg fun (k : Fin m) _ ↦ Matrix.singularValue_nonneg J k,
    ENNReal.ofReal_inv_of_pos hpos]

/-- For full-row-rank `J`, `localScalingEffect J` equals the cross-section volume from
`cor_cross_section`. -/
theorem localScalingEffect_eq_cor_cross_section {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) :
    localScalingEffect J = subspaceVol (rowSpace J.pinvᵀ) (parallelepipedJ J.pinvᵀ) :=
  (localScalingEffect_of_rank_eq hrank).trans (cor_cross_section hrank).symm

/-- `localScalingEffect J = ⊤` if and only if `J.rank < m`. -/
@[simp] theorem localScalingEffect_eq_top_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    localScalingEffect J = ⊤ ↔ J.rank < m := by
  rw [localScalingEffect_def, ENNReal.inv_eq_top, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk⟩ ↦ lt_of_le_of_lt ((Matrix.singularValue_eq_zero_iff J k).mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp hk) (Matrix.singularValue_nonneg J k))) k.2,
    fun hlt ↦ ⟨⟨J.rank, hlt⟩, ?_⟩⟩
  rw [show ((⟨J.rank, hlt⟩ : Fin m) : ℕ) = J.rank from rfl,
    (Matrix.singularValue_eq_zero_iff J J.rank).mpr le_rfl, ENNReal.ofReal_zero]

/-- `localScalingEffect J ≠ ⊤` if and only if `J.rank = m`. -/
theorem localScalingEffect_ne_top_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    localScalingEffect J ≠ ⊤ ↔ J.rank = m := by
  have hle : J.rank ≤ m := by simpa only [Fintype.card_fin] using J.rank_le_card_height
  rw [ne_eq, localScalingEffect_eq_top_iff]; omega

/-- Row permutations preserve `localScalingEffect`. -/
@[simp] theorem localScalingEffect_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) : localScalingEffect (J.submatrix e id) = localScalingEffect J := by
  simp only [localScalingEffect_def, singularValue_submatrix_equiv]

/-- Local scaling effect `SE_Q(x)` of a QoI map `Q` at `x`. -/
noncomputable def qoiLocalScaling {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    ℝ≥0∞ :=
  localScalingEffect (qoiJacobian Q x)

/-- Definitional expansion of `qoiLocalScaling`. -/
theorem qoiLocalScaling_def {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    qoiLocalScaling Q x = localScalingEffect (qoiJacobian Q x) := by rfl

/-- `qoiLocalScaling Q x` is strictly positive everywhere. -/
theorem qoiLocalScaling_pos {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    0 < qoiLocalScaling Q x := localScalingEffect_pos (qoiJacobian Q x)

/-- For an affine map `y ↦ J *ᵥ y + c`, `qoiLocalScaling` is constantly `localScalingEffect J`. -/
@[simp] theorem qoiLocalScaling_affine {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (x : Fin n → ℝ) : qoiLocalScaling (fun y ↦ J *ᵥ y + c) x = localScalingEffect J := by
  rw [qoiLocalScaling_def, qoiJacobian_affine]

/-- Output coordinate permutations leave `qoiLocalScaling Q x` invariant where differentiable. -/
theorem qoiLocalScaling_comp_equiv {m n : ℕ} {Q : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hQ : DifferentiableAt ℝ Q x) (e : Equiv.Perm (Fin m)) :
    qoiLocalScaling (fun y i ↦ Q y (e i)) x = qoiLocalScaling Q x := by
  rw [qoiLocalScaling_def, qoiLocalScaling_def, qoiJacobian_comp_equiv hQ e,
    localScalingEffect_submatrix_equiv]

/-! ### 4. Harmonic Mean (Eq. (812)) and Expected Scaling Effect (`def:scaling`) -/

/-- **Harmonic mean** (Eq. (812)) of `f : α → ℝ≥0∞` over `S : Set α` with respect to `μ`. -/
noncomputable def harmonicMean {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ((μ S)⁻¹ * ∫⁻ x in S, (f x)⁻¹ ∂μ)⁻¹

/-- Definitional expansion of `harmonicMean`. -/
theorem harmonicMean_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (f : α → ℝ≥0∞) : harmonicMean μ S f = ((μ S)⁻¹ * ∫⁻ x in S, (f x)⁻¹ ∂μ)⁻¹ := by rfl

/-- Reciprocal identity for `harmonicMean`. -/
theorem harmonicMean_inv {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (f : α → ℝ≥0∞) : (harmonicMean μ S f)⁻¹ = (μ S)⁻¹ * ∫⁻ x in S, (f x)⁻¹ ∂μ := by
  rw [harmonicMean_def, inv_inv]

/-- Harmonic mean of a constant over a set of nonzero finite measure equals the constant. -/
theorem harmonicMean_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (c : ℝ≥0∞) (h0 : μ S ≠ 0) (htop : μ S ≠ ⊤) : harmonicMean μ S (fun _ ↦ c) = c := by
  rw [harmonicMean_def, setLIntegral_const, ← mul_assoc, mul_right_comm,
    ENNReal.inv_mul_cancel h0 htop, one_mul, inv_inv]

/-- Monotonicity of `harmonicMean` under `(μ.restrict S)`-a.e. pointwise inequality. -/
theorem harmonicMean_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {f g : α → ℝ≥0∞} (h : ∀ᵐ x ∂(μ.restrict S), f x ≤ g x) :
    harmonicMean μ S f ≤ harmonicMean μ S g := by
  rw [harmonicMean_def, harmonicMean_def, ENNReal.inv_le_inv]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_ae (h.mono fun _ hx ↦ ENNReal.inv_le_inv.mpr hx))
    bot_le

/-- Congruence of `harmonicMean` under `(μ.restrict S)`-a.e. equality. -/
theorem harmonicMean_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {f g : α → ℝ≥0∞} (h : ∀ᵐ x ∂(μ.restrict S), f x = g x) :
    harmonicMean μ S f = harmonicMean μ S g := by
  rw [harmonicMean_def, harmonicMean_def]; congr 2
  exact lintegral_congr_ae (h.mono fun _ hx ↦ congrArg Inv.inv hx)

/-- If `1 ≤ f` `(μ.restrict S)`-a.e. and `0 < μ S < ⊤`, then `1 ≤ harmonicMean μ S f`. -/
theorem one_le_harmonicMean {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {f : α → ℝ≥0∞} (h0 : μ S ≠ 0) (htop : μ S ≠ ⊤) (h1 : ∀ᵐ x ∂(μ.restrict S), 1 ≤ f x) :
    1 ≤ harmonicMean μ S f :=
  (harmonicMean_const μ S 1 h0 htop).symm.trans_le (harmonicMean_mono_ae h1)

/-- **Expected scaling effect** (`def:scaling`, Eq. (828)): `ESE(Q) = H(SE_Q)` over `Λ`. -/
noncomputable def expectedScalingEffect {m n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) (Q : (Fin n → ℝ) → (Fin m → ℝ)) : ℝ≥0∞ :=
  harmonicMean μ Λ (qoiLocalScaling Q)

/-- Definitional expansion of `expectedScalingEffect`. -/
theorem expectedScalingEffect_def {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    expectedScalingEffect μ Λ Q = harmonicMean μ Λ (qoiLocalScaling Q) := by rfl

/-- Reciprocal `ESE(Q)⁻¹` maximized by the OED utility (`eq:utility`). -/
theorem expectedScalingEffect_inv {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    (expectedScalingEffect μ Λ Q)⁻¹ = (μ Λ)⁻¹ * ∫⁻ x in Λ, (qoiLocalScaling Q x)⁻¹ ∂μ :=
  harmonicMean_inv μ Λ (qoiLocalScaling Q)

/-- For an affine map `y ↦ J *ᵥ y + c` on positive finite measure, `ESE(Q) = SE(J)`. -/
theorem expectedScalingEffect_affine {m n : ℕ} (μ : Measure (Fin n → ℝ)) {Λ : Set (Fin n → ℝ)}
    (h0 : 0 < μ Λ) (htop : μ Λ < ⊤) (J : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    expectedScalingEffect μ Λ (fun y ↦ J *ᵥ y + c) = localScalingEffect J := by
  rw [expectedScalingEffect_def, show qoiLocalScaling (fun y ↦ J *ᵥ y + c) =
    fun _ ↦ localScalingEffect J from funext (qoiLocalScaling_affine J c)]
  exact harmonicMean_const μ Λ (localScalingEffect J) h0.ne' htop.ne

/-- Output coordinate permutations leave `expectedScalingEffect` invariant on measurable `Λ`. -/
theorem expectedScalingEffect_comp_equiv {m n : ℕ} (μ : Measure (Fin n → ℝ))
    {Λ : Set (Fin n → ℝ)} (hΛ : MeasurableSet Λ) {Q : (Fin n → ℝ) → (Fin m → ℝ)}
    (hQ : ∀ x ∈ Λ, DifferentiableAt ℝ Q x) (e : Equiv.Perm (Fin m)) :
    expectedScalingEffect μ Λ (fun y i ↦ Q y (e i)) = expectedScalingEffect μ Λ Q := by
  rw [expectedScalingEffect_def, expectedScalingEffect_def]; refine harmonicMean_congr_ae ?_
  filter_upwards [ae_restrict_mem hΛ] with x hx; exact qoiLocalScaling_comp_equiv (hQ x hx) e

/-- Output coordinate permutations leave `expectedScalingEffect` invariant if differentiable. -/
theorem expectedScalingEffect_comp_equiv_of_differentiable {m n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) {Q : (Fin n → ℝ) → (Fin m → ℝ)} (hQ : Differentiable ℝ Q)
    (e : Equiv.Perm (Fin m)) :
    expectedScalingEffect μ Λ (fun y i ↦ Q y (e i)) = expectedScalingEffect μ Λ Q :=
  expectedScalingEffect_def μ Λ _ ▸ expectedScalingEffect_def μ Λ Q ▸
    harmonicMean_congr_ae (Filter.Eventually.of_forall fun x ↦ qoiLocalScaling_comp_equiv (hQ x) e)

/-! ### 5. Skewness Vector and Local Skewness (`def:skew`, Eqs. (938) & (944)) -/

/-- The `k`-th component of the skewness vector (`Eq:skew`) of `J`: `‖j_k‖ / ‖j_k⊥‖` (or `⊤`). -/
noncomputable def skewnessVec {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) : ℝ≥0∞ :=
  if ‖rowPerp J k‖ = 0 then ⊤ else ENNReal.ofReal (‖rowVec J k‖ / ‖rowPerp J k‖)

/-- Definitional expansion of `skewnessVec`. -/
theorem skewnessVec_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    skewnessVec J k =
      if ‖rowPerp J k‖ = 0 then ⊤ else ENNReal.ofReal (‖rowVec J k‖ / ‖rowPerp J k‖) := by rfl

/-- Pythagorean decomposition `‖j_k‖^2 = ‖j_k⊥‖^2 + ‖j_k⁰‖^2`. -/
theorem norm_sq_rowVec_eq {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    ‖rowVec J k‖ ^ 2 = ‖rowPerp J k‖ ^ 2 + ‖rowProj J k‖ ^ 2 := by
  rw [rowVec_eq_rowPerp_add_rowProj J k, norm_add_sq_real, inner_rowPerp_rowProj_eq_zero]; ring

/-- The orthogonal residual norm never exceeds the full row norm: `‖rowPerp J k‖ ≤ ‖rowVec J k‖`. -/
theorem norm_rowPerp_le_norm_rowVec {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    ‖rowPerp J k‖ ≤ ‖rowVec J k‖ := by
  have hsq : ‖rowPerp J k‖ ^ 2 ≤ ‖rowVec J k‖ ^ 2 := by
    rw [norm_sq_rowVec_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Every component of `skewnessVec J` is at least `1`. -/
theorem one_le_skewnessVec {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    1 ≤ skewnessVec J k := by
  rw [skewnessVec_def]; split_ifs with h
  · exact le_top
  · have hpos : 0 < ‖rowPerp J k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal ((one_le_div hpos).mpr (norm_rowPerp_le_norm_rowVec J k))

/-- Every component of `skewnessVec J` is strictly positive. -/
theorem skewnessVec_pos {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    0 < skewnessVec J k := lt_of_lt_of_le zero_lt_one (one_le_skewnessVec J k)

/-- `skewnessVec J k = ⊤` if and only if `‖rowPerp J k‖ = 0`. -/
@[simp] theorem skewnessVec_eq_top_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    skewnessVec J k = ⊤ ↔ ‖rowPerp J k‖ = 0 := by
  rw [skewnessVec_def]; split_ifs with h <;> simp [h, ENNReal.ofReal_ne_top]

private lemma rowProj_eq_zero_iff_orthogonal {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m) : rowProj J k = 0 ↔ ∀ i : Fin m, i ≠ k → ⟪rowVec J i, rowVec J k⟫ = 0 := by
  constructor
  · intro h0 i hik
    have hperp := rowPerp_mem_orthogonal J k; rw [rowPerp_def, h0, sub_zero] at hperp
    exact (Submodule.mem_orthogonal _ _).mp hperp _ (otherRowSpace_def J k ▸
      Submodule.subset_span ⟨i, hik, rfl⟩)
  · intro horth
    have hperp : rowVec J k ∈ (otherRowSpace J k)ᗮ := by
      rw [otherRowSpace_def, Submodule.mem_orthogonal]; rintro u hu
      induction hu using Submodule.span_induction with
      | mem _ h => rcases h with ⟨i, hik, rfl⟩; exact horth i hik
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul _ _ _ hu => rw [inner_smul_left, hu, mul_zero]
    rw [rowProj_def]
    exact Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _)
      ((sub_zero (rowVec J k)).symm ▸ hperp)

/-- `skewnessVec J k = 1` if and only if `‖rowPerp J k‖ ≠ 0` and `rowProj J k = 0`. -/
@[simp] theorem skewnessVec_eq_one_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    skewnessVec J k = 1 ↔ ‖rowPerp J k‖ ≠ 0 ∧ rowProj J k = 0 := by
  rw [skewnessVec_def]; split_ifs with h
  · simp [h]
  · rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff
      (div_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one,
      div_eq_one_iff_eq h, and_iff_right h]
    refine ⟨fun heq ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      have := norm_sq_rowVec_eq J k; rw [heq] at this; linarith)), fun h0 ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [norm_sq_rowVec_eq, h0, norm_zero]; simp)⟩

/-- Permuting the rows of `J` permutes `skewnessVec J`. -/
@[simp] theorem skewnessVec_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) (k : Fin m) :
    skewnessVec (J.submatrix e id) k = skewnessVec J (e k) := by
  rw [skewnessVec_def, skewnessVec_def, norm_rowPerp_submatrix_equiv, rowVec_submatrix_equiv]

/-- **Local skewness** (`Eq:Skew`) of `J`: `SK(J) = sup_k skewnessVec J k`. -/
noncomputable def localSkewness {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0∞ :=
  Finset.univ.sup (skewnessVec J)

/-- Definitional expansion of `localSkewness`. -/
theorem localSkewness_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    localSkewness J = Finset.univ.sup (skewnessVec J) := by rfl

/-- Every component of `skewnessVec J` is bounded above by `localSkewness J`. -/
theorem skewnessVec_le_localSkewness {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    skewnessVec J k ≤ localSkewness J := Finset.le_sup (Finset.mem_univ k)

/-- For `1 ≤ m`, `localSkewness J` is at least `1`. -/
theorem one_le_localSkewness {m n : ℕ} (hm : 1 ≤ m) (J : Matrix (Fin m) (Fin n) ℝ) :
    1 ≤ localSkewness J :=
  (one_le_skewnessVec J ⟨0, hm⟩).trans (skewnessVec_le_localSkewness J ⟨0, hm⟩)

/-- `localSkewness J = ⊤` if and only if `J.rank < m`. -/
@[simp] theorem localSkewness_eq_top_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    localSkewness J = ⊤ ↔ J.rank < m := by
  have hsup : localSkewness J = ⊤ ↔ ∃ k : Fin m, skewnessVec J k = ⊤ := by
    rw [localSkewness_def, ← not_iff_not, ← Ne.eq_1, ← lt_top_iff_ne_top,
      Finset.sup_lt_iff (bot_lt_top (α := ℝ≥0∞))]
    simp [lt_top_iff_ne_top]
  rw [hsup]; simp_rw [skewnessVec_eq_top_iff]; exact (rank_lt_iff_exists_rowPerp_eq_zero J).symm

/-- `localSkewness J ≠ ⊤` if and only if `J.rank = m`. -/
theorem localSkewness_ne_top_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    localSkewness J ≠ ⊤ ↔ J.rank = m := by
  have hle : J.rank ≤ m := by simpa only [Fintype.card_fin] using J.rank_le_card_height
  rw [ne_eq, localSkewness_eq_top_iff]; omega

/-- For `1 ≤ m` and full-row-rank `J`, `localSkewness J = 1` iff distinct rows are orthogonal. -/
theorem localSkewness_eq_one_iff {m n : ℕ} (hm : 1 ≤ m) {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) :
    localSkewness J = 1 ↔ ∀ i j : Fin m, i ≠ j → ⟪rowVec J i, rowVec J j⟫ = 0 := by
  constructor
  · intro h1 i j hij
    exact (rowProj_eq_zero_iff_orthogonal J j).mp ((skewnessVec_eq_one_iff J j).mp
      (le_antisymm (h1 ▸ skewnessVec_le_localSkewness J j) (one_le_skewnessVec J j))).2 i hij
  · intro horth
    refine le_antisymm (localSkewness_def J ▸ Finset.sup_le fun k _ ↦ le_of_eq
      ((skewnessVec_eq_one_iff J k).mpr ⟨(norm_rowPerp_pos_of_fullRowRank hrank k).ne',
        (rowProj_eq_zero_iff_orthogonal J k).mpr fun i hik ↦ horth i k hik⟩))
      (one_le_localSkewness hm J)

/-- Characterization of `localSkewness J = 1` for `1 ≤ m`: full row rank and orthogonal rows. -/
theorem localSkewness_eq_one_iff_rank_and_orthogonal {m n : ℕ} (hm : 1 ≤ m)
    (J : Matrix (Fin m) (Fin n) ℝ) :
    localSkewness J = 1 ↔
      J.rank = m ∧ ∀ i j : Fin m, i ≠ j → ⟪rowVec J i, rowVec J j⟫ = 0 :=
  ⟨fun h1 ↦ let hrank := (localSkewness_ne_top_iff J).mp (h1 ▸ ENNReal.one_ne_top)
    ⟨hrank, (localSkewness_eq_one_iff hm hrank).mp h1⟩,
   fun ⟨hrank, horth⟩ ↦ (localSkewness_eq_one_iff hm hrank).mpr horth⟩

/-- Row permutations leave `localSkewness` invariant. -/
@[simp] theorem localSkewness_submatrix_equiv {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (e : Equiv.Perm (Fin m)) : localSkewness (J.submatrix e id) = localSkewness J := by
  rw [localSkewness_def, localSkewness_def, show skewnessVec (J.submatrix e id) =
    fun k ↦ skewnessVec J (e k) from funext (skewnessVec_submatrix_equiv J e)]
  exact le_antisymm (Finset.sup_le fun k _ ↦ Finset.le_sup (Finset.mem_univ (e k)))
    (Finset.sup_le fun k _ ↦ by
      simpa only [Equiv.apply_symm_apply] using
        Finset.le_sup (f := fun i ↦ skewnessVec J (e i)) (Finset.mem_univ (e.symm k)))

/-! ### 6. SVD Formula for Skewness (`Cor:singular_values`) -/

/-- Component-wise SVD formula (`Cor:singular_values`) for `skewnessVec J k`. -/
theorem skewnessVec_eq_singularValues {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    skewnessVec J k =
      ENNReal.ofReal ((‖rowVec J k‖ * ∏ i : Fin m, (J.submatrix k.succAbove id).singularValue i) /
        ∏ j : Fin (m + 1), J.singularValue j) := by
  have hperp_ne : ‖rowPerp J k‖ ≠ 0 := (norm_rowPerp_pos_of_fullRowRank hrank k).ne'
  have hrank₁ := rank_submatrix_succAbove_eq hrank k
  have hP₁_ne : (∏ i : Fin m, (J.submatrix k.succAbove id).singularValue i) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦
      Matrix.singularValue_pos_of_lt_rank (by rw [hrank₁]; exact i.2)).ne'
  rw [skewnessVec_def, ite_eq_right_iff.mpr fun h₀ ↦ absurd h₀ hperp_ne,
    prod_singularValue_eq_norm_rowPerp_mul hrank k, mul_div_mul_right _ _ hP₁_ne]

/-- Incremental-scaling ratio formula for `skewnessVec J k` in terms of `localScalingEffect`. -/
theorem skewnessVec_eq_localScalingEffect_ratio {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    skewnessVec J k =
      ENNReal.ofReal ‖rowVec J k‖ *
        (localScalingEffect J / localScalingEffect (J.submatrix k.succAbove id)) := by
  have hrank₁ := rank_submatrix_succAbove_eq hrank k
  have hP_pos : 0 < ∏ j : Fin (m + 1), J.singularValue j :=
    Finset.prod_pos fun j _ ↦ Matrix.singularValue_pos_of_lt_rank (by rw [hrank]; exact j.2)
  have hP₁_pos : 0 < ∏ i : Fin m, (J.submatrix k.succAbove id).singularValue i :=
    Finset.prod_pos fun i _ ↦ Matrix.singularValue_pos_of_lt_rank (by rw [hrank₁]; exact i.2)
  rw [skewnessVec_eq_singularValues hrank k, localScalingEffect_of_rank_eq hrank,
    localScalingEffect_of_rank_eq hrank₁, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hP₁_pos),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1; field_simp

/-- Quotient form `SE_Q / (‖j_k‖⁻¹ * SE_{Q,k})` for `skewnessVec J k`. -/
theorem skewnessVec_eq_localScalingEffect_div {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    skewnessVec J k =
      localScalingEffect J /
        ((ENNReal.ofReal ‖rowVec J k‖)⁻¹ * localScalingEffect (J.submatrix k.succAbove id)) := by
  rw [skewnessVec_eq_localScalingEffect_ratio hrank k, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
      (Or.inr (localScalingEffect_ne_zero _)), inv_inv]
  ring

/-- **Singular value formula for local skewness** (`Cor:singular_values`) in `ℝ≥0∞`. -/
theorem cor_singular_values {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) :
    localSkewness J = Finset.univ.sup fun k : Fin (m + 1) ↦
      ENNReal.ofReal ((‖rowVec J k‖ * ∏ i : Fin m, (J.submatrix k.succAbove id).singularValue i) /
        ∏ j : Fin (m + 1), J.singularValue j) := by
  rw [localSkewness_def]; exact Finset.sup_congr rfl fun k _ ↦ skewnessVec_eq_singularValues hrank k

/-- Real-valued **singular value formula for local skewness** (`Cor:singular_values`). -/
theorem cor_singular_values_real {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) :
    (localSkewness J).toReal = Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦
      (‖rowVec J k‖ * ∏ i : Fin m, (J.submatrix k.succAbove id).singularValue i) /
        ∏ j : Fin (m + 1), J.singularValue j := by
  let g : Fin (m + 1) → ℝ := fun k ↦
    (‖rowVec J k‖ * ∏ i : Fin m, (J.submatrix k.succAbove id).singularValue i) /
      ∏ j : Fin (m + 1), J.singularValue j
  have hg_nonneg : ∀ k : Fin (m + 1), 0 ≤ g k := fun k ↦
    div_nonneg (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Matrix.singularValue_nonneg _ _))
      (Finset.prod_nonneg fun _ _ ↦ Matrix.singularValue_nonneg _ _)
  have hsup_eq : (Finset.univ.sup fun k : Fin (m + 1) ↦ ENNReal.ofReal (g k)) =
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty g) := by
    refine le_antisymm (Finset.sup_le fun k _ ↦ ENNReal.ofReal_le_ofReal
      (Finset.le_sup' g (Finset.mem_univ k))) ?_
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [hk₀]; exact Finset.le_sup (f := fun k ↦ ENNReal.ofReal (g k)) (Finset.mem_univ k₀)
  rw [cor_singular_values hrank, hsup_eq,
    ENNReal.toReal_ofReal ((hg_nonneg 0).trans (Finset.le_sup' g (Finset.mem_univ 0)))]

/-! ### 7. Expected Skewness (`def:avgskew`, Eq. (1059)) and QoI Wrappers -/

/-- Local skewness `SK_Q(x)` of a QoI map `Q` at `x`. -/
noncomputable def qoiLocalSkewness {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    ℝ≥0∞ :=
  localSkewness (qoiJacobian Q x)

/-- Definitional expansion of `qoiLocalSkewness`. -/
theorem qoiLocalSkewness_def {m n : ℕ} (Q : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    qoiLocalSkewness Q x = localSkewness (qoiJacobian Q x) := by rfl

/-- For `1 ≤ m`, `1 ≤ qoiLocalSkewness Q x` everywhere. -/
theorem one_le_qoiLocalSkewness {m n : ℕ} (hm : 1 ≤ m) (Q : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : 1 ≤ qoiLocalSkewness Q x := one_le_localSkewness hm (qoiJacobian Q x)

/-- For an affine map `y ↦ J *ᵥ y + c`, `qoiLocalSkewness` is constantly `localSkewness J`. -/
@[simp] theorem qoiLocalSkewness_affine {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (x : Fin n → ℝ) : qoiLocalSkewness (fun y ↦ J *ᵥ y + c) x = localSkewness J := by
  rw [qoiLocalSkewness_def, qoiJacobian_affine]

/-- Output coordinate permutations leave `qoiLocalSkewness Q x` invariant where differentiable. -/
theorem qoiLocalSkewness_comp_equiv {m n : ℕ} {Q : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hQ : DifferentiableAt ℝ Q x) (e : Equiv.Perm (Fin m)) :
    qoiLocalSkewness (fun y i ↦ Q y (e i)) x = qoiLocalSkewness Q x := by
  rw [qoiLocalSkewness_def, qoiLocalSkewness_def, qoiJacobian_comp_equiv hQ e,
    localSkewness_submatrix_equiv]

/-- **Expected skewness** (`def:avgskew`, Eq. (1059)): `ESK(Q) = H(SK_Q)` over `Λ`. -/
noncomputable def expectedSkewness {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) : ℝ≥0∞ :=
  harmonicMean μ Λ (qoiLocalSkewness Q)

/-- Definitional expansion of `expectedSkewness`. -/
theorem expectedSkewness_def {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    expectedSkewness μ Λ Q = harmonicMean μ Λ (qoiLocalSkewness Q) := by rfl

/-- Reciprocal `ESK(Q)⁻¹` maximized by the OED utility (`eq:utility`). -/
theorem expectedSkewness_inv {m n : ℕ} (μ : Measure (Fin n → ℝ)) (Λ : Set (Fin n → ℝ))
    (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    (expectedSkewness μ Λ Q)⁻¹ = (μ Λ)⁻¹ * ∫⁻ x in Λ, (qoiLocalSkewness Q x)⁻¹ ∂μ :=
  harmonicMean_inv μ Λ (qoiLocalSkewness Q)

/-- For `1 ≤ m` and `0 < μ Λ < ⊤`, `1 ≤ expectedSkewness μ Λ Q`. -/
theorem one_le_expectedSkewness {m n : ℕ} (hm : 1 ≤ m) (μ : Measure (Fin n → ℝ))
    {Λ : Set (Fin n → ℝ)} (h0 : 0 < μ Λ) (htop : μ Λ < ⊤) (Q : (Fin n → ℝ) → (Fin m → ℝ)) :
    1 ≤ expectedSkewness μ Λ Q :=
  one_le_harmonicMean h0.ne' htop.ne
    (Filter.Eventually.of_forall fun x ↦ one_le_qoiLocalSkewness hm Q x)

/-- For an affine map `y ↦ J *ᵥ y + c` on positive finite measure, `ESK(Q) = SK(J)`. -/
theorem expectedSkewness_affine {m n : ℕ} (μ : Measure (Fin n → ℝ)) {Λ : Set (Fin n → ℝ)}
    (h0 : 0 < μ Λ) (htop : μ Λ < ⊤) (J : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    expectedSkewness μ Λ (fun y ↦ J *ᵥ y + c) = localSkewness J := by
  rw [expectedSkewness_def, show qoiLocalSkewness (fun y ↦ J *ᵥ y + c) =
    fun _ ↦ localSkewness J from funext (qoiLocalSkewness_affine J c)]
  exact harmonicMean_const μ Λ (localSkewness J) h0.ne' htop.ne

/-- Output coordinate permutations leave `expectedSkewness` invariant on measurable `Λ`. -/
theorem expectedSkewness_comp_equiv {m n : ℕ} (μ : Measure (Fin n → ℝ))
    {Λ : Set (Fin n → ℝ)} (hΛ : MeasurableSet Λ) {Q : (Fin n → ℝ) → (Fin m → ℝ)}
    (hQ : ∀ x ∈ Λ, DifferentiableAt ℝ Q x) (e : Equiv.Perm (Fin m)) :
    expectedSkewness μ Λ (fun y i ↦ Q y (e i)) = expectedSkewness μ Λ Q := by
  rw [expectedSkewness_def, expectedSkewness_def]; refine harmonicMean_congr_ae ?_
  filter_upwards [ae_restrict_mem hΛ] with x hx; exact qoiLocalSkewness_comp_equiv (hQ x hx) e

/-- Output coordinate permutations leave `expectedSkewness` invariant if differentiable. -/
theorem expectedSkewness_comp_equiv_of_differentiable {m n : ℕ} (μ : Measure (Fin n → ℝ))
    (Λ : Set (Fin n → ℝ)) {Q : (Fin n → ℝ) → (Fin m → ℝ)} (hQ : Differentiable ℝ Q)
    (e : Equiv.Perm (Fin m)) :
    expectedSkewness μ Λ (fun y i ↦ Q y (e i)) = expectedSkewness μ Λ Q :=
  expectedSkewness_def μ Λ _ ▸ expectedSkewness_def μ Λ Q ▸
    harmonicMean_congr_ae (Filter.Eventually.of_forall fun x ↦ qoiLocalSkewness_comp_equiv (hQ x) e)

/-! ### 8. Non-Vacuity Witnesses -/

private lemma unitBox_pos_lt_top (n : ℕ) :
    0 < (volume : Measure (Fin n → ℝ)) (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∧
    (volume : Measure (Fin n → ℝ)) (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) < ⊤ := by
  rw [show (volume : Measure (Fin n → ℝ)) (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) = 1
    by rw [MeasureTheory.volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

/-- Non-vacuity witness on `witnessJ : Matrix (Fin 2) (Fin 3) ℝ` from `ParallelepipedDecomp`,
verifying `localScalingEffect`, `localSkewness`, `cor_singular_values_real`, `ESE`, and `ESK`. -/
theorem witnessJ_verifies_scaling_skewness :
    let Λ : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
    let Q : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun x ↦ witnessJ *ᵥ x
    localScalingEffect witnessJ = ENNReal.ofReal (1 / 2) ∧
    1 < localSkewness witnessJ ∧ localSkewness witnessJ < ⊤ ∧
    (localSkewness witnessJ).toReal = (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 ↦
      (‖rowVec witnessJ k‖ * ∏ i : Fin 1, (witnessJ.submatrix k.succAbove id).singularValue i) /
        ∏ j : Fin 2, witnessJ.singularValue j) ∧
    expectedScalingEffect volume Λ Q = ENNReal.ofReal (1 / 2) ∧
    1 < expectedSkewness volume Λ Q ∧ expectedSkewness volume Λ Q < ⊤ := by
  have hw := witnessJ_verifies_theorems
  have hSE := (localScalingEffect_of_rank_eq hw.1).trans (by rw [hw.2.2.2.1, ← one_div])
  have hgt1 : 1 < localSkewness witnessJ :=
    (lt_of_le_of_ne (one_le_skewnessVec witnessJ 0) (show skewnessVec witnessJ 0 ≠ 1 by
      rw [ne_eq, skewnessVec_eq_one_iff]; exact fun h ↦ hw.2.1 h.2).symm).trans_le
      (skewnessVec_le_localSkewness witnessJ 0)
  have hlt := lt_top_iff_ne_top.mpr ((localSkewness_ne_top_iff witnessJ).mpr hw.1)
  obtain ⟨h0, htop⟩ := unitBox_pos_lt_top 3
  have hESK := expectedSkewness_affine volume h0 htop witnessJ 0; simp only [add_zero] at hESK
  exact ⟨hSE, hgt1, hlt, cor_singular_values_real hw.1,
    by simpa only [add_zero, hSE] using expectedScalingEffect_affine volume h0 htop witnessJ 0,
    hESK ▸ hgt1, hESK ▸ hlt⟩

/-- Concrete `2 × 3` skewed matrix `[[2, 0, 0], [1, 1, 0]]` with exact skewness `√2`. -/
noncomputable def skewJ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![1, 1, 0]]

private lemma skewJ_mul_t : skewJ * skewJᵀ = Matrix.of ![![4, 2], ![2, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [skewJ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma skewJ_rank : skewJ.rank = 2 := by
  have hunit : IsUnit (skewJ * skewJᵀ).det := by rw [skewJ_mul_t, Matrix.det_fin_two_of]; norm_num
  simpa using (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card skewJ).mp
    ((Matrix.isUnit_iff_isUnit_det _).mpr <| by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hunit)

private lemma skewJ_rowPerp_val (k : Fin 2) (u p : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ otherRowSpace skewJ k) (hu : u = rowVec skewJ k - p)
    (hrow : ∀ i : Fin 2, i ≠ k → ⟪rowVec skewJ i, u⟫ = 0) : rowPerp skewJ k = u := by
  have horth : u ∈ (otherRowSpace skewJ k)ᗮ := by
    rw [otherRowSpace_def, Submodule.mem_orthogonal]; rintro v hv
    induction hv using Submodule.span_induction with
    | mem _ h => rcases h with ⟨i, hi, rfl⟩; exact hrow i hi
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [rowPerp_def, rowProj_def,
    Submodule.eq_starProjection_of_mem_orthogonal hp (hu ▸ horth), ← hu]

/-- Exact witness on `skewJ`: `localScalingEffect = ENNReal.ofReal (1 / 2)` and
`localSkewness = ENNReal.ofReal √2`. -/
theorem skewJ_verifies_exact :
    localScalingEffect skewJ = ENNReal.ofReal (1 / 2) ∧
    localSkewness skewJ = ENNReal.ofReal √2 ∧ (localSkewness skewJ).toReal = √2 := by
  have hprod : ∏ k : Fin 2, skewJ.singularValue k = 2 := by
    rw [← lem_prod_singvals_real skewJ_rank, subspaceVolReal_def,
      subspaceVol_parallelepipedJ skewJ_rank, skewJ_mul_t, Matrix.det_fin_two_of]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hperp0 : rowPerp skewJ 0 = WithLp.toLp 2 ![1, -1, 0] := by
    refine skewJ_rowPerp_val 0 (WithLp.toLp 2 ![1, -1, 0]) (WithLp.toLp 2 ![(1 : ℝ), 1, 0]) ?_
      (by ext j; fin_cases j <;> simp [skewJ]; norm_num) fun i hi ↦ ?_
    · rw [otherRowSpace_def]
      exact Submodule.subset_span ⟨1, by decide, by ext j; fin_cases j <;> simp [skewJ]⟩
    · fin_cases i <;> first
        | exact absurd rfl hi | simp [PiLp.inner_apply, Fin.sum_univ_three, skewJ]
  have hperp1 : rowPerp skewJ 1 = WithLp.toLp 2 ![0, 1, 0] := by
    refine skewJ_rowPerp_val 1 (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) ?_
      (by ext j; fin_cases j <;> simp [skewJ]) fun i hi ↦ ?_
    · rw [otherRowSpace_def, show WithLp.toLp 2 ![(1 : ℝ), 0, 0] = (1 / 2 : ℝ) • rowVec skewJ 0
        from by ext j; fin_cases j <;> simp [skewJ]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩)
    · fin_cases i <;> first
        | exact absurd rfl hi | simp [PiLp.inner_apply, Fin.sum_univ_three, skewJ]
  have hn0 : ‖rowVec skewJ 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [skewJ, Fin.sum_univ_three]
  have hn1 : ‖rowVec skewJ 1‖ = √2 := by
    rw [EuclideanSpace.norm_eq]; simp [skewJ, Fin.sum_univ_three]; norm_num
  have hp0 : ‖rowPerp skewJ 0‖ = √2 := by
    rw [hperp0, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]; norm_num
  have hp1 : ‖rowPerp skewJ 1‖ = 1 := by
    rw [hperp1, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hsk0 : skewnessVec skewJ 0 = ENNReal.ofReal √2 := by
    have hne : √2 ≠ 0 := by norm_num
    rw [skewnessVec_def, hp0, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hn0]
    congr 1; rw [div_eq_iff hne]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsk1 : skewnessVec skewJ 1 = ENNReal.ofReal √2 := by
    rw [skewnessVec_def, hp1, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, hn1, div_one]
  have hSK : localSkewness skewJ = ENNReal.ofReal √2 := by
    rw [localSkewness_def]
    refine le_antisymm (Finset.sup_le fun k _ ↦ by fin_cases k <;> simp [hsk0, hsk1]) ?_
    simpa only [← hsk0] using Finset.le_sup (f := skewnessVec skewJ) (Finset.mem_univ 0)
  exact ⟨by rw [localScalingEffect_of_rank_eq skewJ_rank, hprod, one_div],
    hSK, by rw [hSK, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]⟩

/-- Non-diagonal orthogonal `2 × 2` rotation matrix `[[3/5, -4/5], [4/5, 3/5]]`. -/
noncomputable def orthoJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]

/-- `orthoJ` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem orthoJ_mem_orthogonalGroup : orthoJ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [orthoJ, Matrix.mul_apply] <;> norm_num

/-- Non-vacuity witness on `orthoJ`: `localSkewness = 1`, `localScalingEffect = 1`,
`expectedSkewness = 1`, and `expectedScalingEffect = 1`. -/
theorem orthoJ_verifies_scaling_skewness :
    let Λ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
    let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ orthoJ *ᵥ x
    orthoJ.rank = 2 ∧ localScalingEffect orthoJ = 1 ∧ localSkewness orthoJ = 1 ∧
    expectedScalingEffect volume Λ Q = 1 ∧ expectedSkewness volume Λ Q = 1 := by
  have hdet : orthoJ.det = 1 := by rw [Matrix.det_fin_two]; simp [orthoJ]; norm_num
  have hrank : orthoJ.rank = 2 := (isUnit_det_iff_rank_eq orthoJ).mp (hdet ▸ isUnit_one)
  have hSE : localScalingEffect orthoJ = 1 := by
    rw [localScalingEffect_of_rank_eq hrank, show ∏ k : Fin 2, orthoJ.singularValue k = 1 by
      rw [← abs_det_eq_prod_singularValue, hdet, abs_one], inv_one, ENNReal.ofReal_one]
  have horth : ∀ i j : Fin 2, i ≠ j → ⟪rowVec orthoJ i, rowVec orthoJ j⟫ = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (simp [orthoJ, PiLp.inner_apply]; norm_num)
  have hSK : localSkewness orthoJ = 1 := (localSkewness_eq_one_iff (by norm_num) hrank).mpr horth
  obtain ⟨h0, htop⟩ := unitBox_pos_lt_top 2
  exact ⟨hrank, hSE, hSK,
    by simpa only [add_zero, hSE] using expectedScalingEffect_affine volume h0 htop orthoJ 0,
    by simpa only [add_zero, hSK] using expectedSkewness_affine volume h0 htop orthoJ 0⟩

end Papers.arxiv_2506_12157
