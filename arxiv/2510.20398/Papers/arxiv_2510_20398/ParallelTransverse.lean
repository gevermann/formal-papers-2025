module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2510_20398.Eigenproblem
public import Papers.arxiv_2510_20398.GaugeFixing

import Mathlib.GroupTheory.Perm.Fin

/-!
# Parallel–Transverse Splitting and Jacobian Decoupling

Formalization of the parallel–transverse subspace decomposition, Gramian change-of-measure
determinant, Levi-Civita residual contractions, and parallel–transverse Jacobian decoupling for
the permuted antisymmetric tensor eigenproblem (`arXiv:2510.20398v1`):

* Flavour-space Gramian `gramMatrix`, `gramMatrix_posDef_of_linearIndependent`, projectors
  `parProjector` and `perpProjector` with traces `p` and `N - p`, and Gramian measure
  `det (1 ⊗ₖ gramMatrix v) = (gramMatrix v).det ^ p`.
* Parallel expansion `parExpand`, canonical parallel coordinates `parCoords`, and orthogonal
  splitting `eq_parExpand_add_perpProjector`.
* Levi-Civita determinant contractions, residual contractions
  (`eigenResidual_eq_zero_epsilon_contract`, `eigenResidual_eq_zero_gram_epsilon`), Jacobian
  `jacOp`, parallel–transverse decoupling (`jacOp_par_perp_zero`, `jacOp_perp_par_zero`),
  `jacOp_par_par_eq`, `parMtilde`, and `gaugeResidualFDeriv_par_split`.

## Main declarations

* `Papers.arxiv_2510_20398.gramMatrix`,
  `Papers.arxiv_2510_20398.gramMatrix_posDef_of_linearIndependent`,
  `Papers.arxiv_2510_20398.parProjector`, `Papers.arxiv_2510_20398.perpProjector`,
  `Papers.arxiv_2510_20398.trace_parProjector`,
  `Papers.arxiv_2510_20398.trace_perpProjector`
* `Papers.arxiv_2510_20398.parExpand`, `Papers.arxiv_2510_20398.parCoords`,
  `Papers.arxiv_2510_20398.parExpand_gramMatrix`,
  `Papers.arxiv_2510_20398.det_parExpand_gramMatrix`
* `Papers.arxiv_2510_20398.leviCivita`, `Papers.arxiv_2510_20398.leviCivita_mul_det`,
  `Papers.arxiv_2510_20398.inv_mul_leviCivita_mul_det`,
  `Papers.arxiv_2510_20398.inv_inv_mul_leviCivita_mul_det`,
  `Papers.arxiv_2510_20398.eigenResidual_eq_zero_epsilon_contract`,
  `Papers.arxiv_2510_20398.eigenResidual_eq_zero_gram_epsilon`
* `Papers.arxiv_2510_20398.jacOp`, `Papers.arxiv_2510_20398.jacOp_eq_leviCivita`,
  `Papers.arxiv_2510_20398.jacOp_par_perp_zero`,
  `Papers.arxiv_2510_20398.jacOp_perp_par_zero`,
  `Papers.arxiv_2510_20398.jacOp_par_par_eq`,
  `Papers.arxiv_2510_20398.parMtilde`,
  `Papers.arxiv_2510_20398.gaugeResidualFDeriv_par_split`

## Source correspondence

* `arXiv:2510.20398v1`, `sec:split` (`main.tex:492–563`), `sec:psiintegrals`
  (`main.tex:796`), `partition-f-derivative` (`main.tex:305`), Appendix A.2–A.3
  (`main.tex:2163–2222`), and Appendix D (`main.tex:2308`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Matrix
open scoped InnerProductSpace Kronecker

/-! ### 1. Gramian, Parallel/Transverse Projectors, and Gramian Measure -/

/-- Flavour-space Gramian matrix `g^{ij} = ⟪v i, v j⟫_ℝ`. -/
def gramMatrix {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ

/-- Unfolding equality for `gramMatrix`. -/
theorem gramMatrix_def {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    gramMatrix v = Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ := by rfl

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp] theorem gramMatrix_apply {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) :
    gramMatrix v i j = ⟪v i, v j⟫_ℝ := by rfl

/-- Symmetry of `gramMatrix`: `(gramMatrix v)ᵀ = gramMatrix v`. -/
theorem gramMatrix_transpose {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (gramMatrix v)ᵀ = gramMatrix v := by ext i j; simp [real_inner_comm]

/-- `gramMatrix v` is Hermitian (symmetric). -/
theorem gramMatrix_isHermitian {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (gramMatrix v).IsHermitian := by simpa [Matrix.IsHermitian] using gramMatrix_transpose v

/-- Quadratic form of `gramMatrix v`: `x ⬝ᵥ (gramMatrix v *ᵥ x) = ‖∑ i, x i • v i‖ ^ 2`. -/
theorem dotProduct_mulVec_gramMatrix {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (x : Fin p → ℝ) : x ⬝ᵥ (gramMatrix v *ᵥ x) = ‖∑ i : Fin p, x i • v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [gramMatrix_apply]; ring

/-- `gramMatrix v` is positive semidefinite for any tuple `v`. -/
theorem gramMatrix_posSemidef {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (gramMatrix v).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gramMatrix_isHermitian v) fun x ↦ by
    simpa only [star_trivial, dotProduct_mulVec_gramMatrix] using sq_nonneg _

/-- If `v` is linearly independent over `ℝ`, then `gramMatrix v` is positive definite. -/
theorem gramMatrix_posDef_of_linearIndependent {N p : ℕ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v) :
    (gramMatrix v).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (gramMatrix_isHermitian v) fun x hx ↦ by
    simp only [star_trivial, dotProduct_mulVec_gramMatrix]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦
      hx (funext (Fintype.linearIndependent_iff.mp hv x h0)))

/-- If `v` is linearly independent over `ℝ`, `0 < (gramMatrix v).det`. -/
theorem det_gramMatrix_pos_of_linearIndependent {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) : 0 < (gramMatrix v).det :=
  (gramMatrix_posDef_of_linearIndependent hv).det_pos

/-- If `v` is linearly independent over `ℝ`, `gramMatrix v` is invertible. -/
theorem isUnit_gramMatrix_of_linearIndependent {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) : IsUnit (gramMatrix v) :=
  (gramMatrix_posDef_of_linearIndependent hv).isUnit

/-- On any zero `v` of `eigenResidual T`, `gramMatrix v = (T v) • 1`. -/
theorem eigenResidual_eq_zero_gramMatrix {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0) :
    gramMatrix v = T v • 1 := by
  obtain ⟨ho, hsq, _⟩ := eigenResidual_eq_zero_orthonormal hv
  ext i j; by_cases hij : i = j <;> simp [hij, ho, hsq]

/-- Orthogonal projector onto the parallel subspace `span {v i}`. -/
def parProjector {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := ∑ i : Fin p, ∑ j : Fin p, ((gramMatrix v)⁻¹ i j * ⟪v j, x⟫_ℝ) • v i
  map_add' _ _ := by simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring

/-- Unfolding equality for `parProjector`. -/
theorem parProjector_def {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) : ⇑(parProjector v) =
    fun x ↦ ∑ i : Fin p, ∑ j : Fin p, ((gramMatrix v)⁻¹ i j * ⟪v j, x⟫_ℝ) • v i := by rfl

/-- Pointwise evaluation of `parProjector`. -/
@[simp] theorem parProjector_apply {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : parProjector v x =
      ∑ i : Fin p, ∑ j : Fin p, ((gramMatrix v)⁻¹ i j * ⟪v j, x⟫_ℝ) • v i := by rfl

/-- Orthogonal projector onto the transverse complement: `I^⊥ = id - I^∥`. -/
def perpProjector {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := LinearMap.id - parProjector v

/-- Unfolding equality for `perpProjector`. -/
theorem perpProjector_def {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    perpProjector v = LinearMap.id - parProjector v := by rfl

/-- Pointwise evaluation of `perpProjector`. -/
@[simp] theorem perpProjector_apply {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : perpProjector v x = x - parProjector v x := by rfl

/-- Resolution of the identity: `I^∥ + I^⊥ = id`. -/
theorem parProjector_add_perpProjector {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    parProjector v + perpProjector v = LinearMap.id := by rw [perpProjector_def, add_sub_cancel]

/-- Self-adjointness of `parProjector v`. -/
theorem inner_parProjector_symm {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (x y : EuclideanSpace ℝ (Fin N)) : ⟪parProjector v x, y⟫_ℝ = ⟪x, parProjector v y⟫_ℝ := by
  have hinvT : ((gramMatrix v)⁻¹)ᵀ = (gramMatrix v)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  simp only [parProjector_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [← Matrix.transpose_apply (gramMatrix v)⁻¹ j i, hinvT, real_inner_comm x (v j)]; ring

/-- When `v` is linearly independent, `parProjector v` fixes every `v k`. -/
theorem parProjector_apply_vec {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (k : Fin p) : parProjector v (v k) = v k := by
  have hmul : (gramMatrix v)⁻¹ * gramMatrix v = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_of_linearIndependent hv))
  rw [parProjector_apply]
  have hrow : ∀ i : Fin p, ∑ j : Fin p, ((gramMatrix v)⁻¹ i j * ⟪v j, v k⟫_ℝ) • v i =
      (((gramMatrix v)⁻¹ * gramMatrix v) i k) • v i := fun i ↦ by rw [← Finset.sum_smul]; rfl
  simp_rw [hrow, hmul, Matrix.one_apply]; simp

/-- When `v` is linearly independent, `perpProjector v` annihilates every `v k`. -/
theorem perpProjector_apply_vec {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (k : Fin p) : perpProjector v (v k) = 0 := by
  rw [perpProjector_apply, parProjector_apply_vec hv k, sub_self]

/-- Idempotency of the parallel projector: `(I^∥)^2 = I^∥`. -/
theorem parProjector_idem {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) : parProjector v ∘ₗ parProjector v = parProjector v := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply]; conv_lhs => arg 2; rw [parProjector_apply]
  simp only [map_sum, map_smul, parProjector_apply_vec hv, parProjector_apply]

/-- Orthogonality of projectors: `I^∥ ∘ I^⊥ = 0`. -/
theorem parProjector_comp_perpProjector {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) : parProjector v ∘ₗ perpProjector v = 0 := by
  rw [perpProjector_def, LinearMap.comp_sub, LinearMap.comp_id, parProjector_idem hv, sub_self]

/-- Orthogonality of projectors: `I^⊥ ∘ I^∥ = 0`. -/
theorem perpProjector_comp_parProjector {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) : perpProjector v ∘ₗ parProjector v = 0 := by
  rw [perpProjector_def, LinearMap.sub_comp, LinearMap.id_comp, parProjector_idem hv, sub_self]

/-- Idempotency of the transverse projector: `(I^⊥)^2 = I^⊥`. -/
theorem perpProjector_idem {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) : perpProjector v ∘ₗ perpProjector v = perpProjector v := by
  rw [perpProjector_def, LinearMap.comp_sub, LinearMap.comp_id, LinearMap.sub_comp,
    LinearMap.id_comp, parProjector_idem hv]; abel

/-- Every image of `parProjector v` is orthogonal to every image of `perpProjector v`. -/
theorem inner_parProjector_perpProjector {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪parProjector v x, perpProjector v y⟫_ℝ = 0 := by
  rw [inner_parProjector_symm, ← LinearMap.comp_apply, parProjector_comp_perpProjector hv,
    LinearMap.zero_apply, inner_zero_right]

/-- Every `v i` is orthogonal to every image of `perpProjector v`. -/
theorem inner_vec_perpProjector {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (i : Fin p) (y : EuclideanSpace ℝ (Fin N)) :
    ⟪v i, perpProjector v y⟫_ℝ = 0 := by
  rw [← parProjector_apply_vec hv i, inner_parProjector_perpProjector hv]

/-- Trace of `parProjector v` equals `p` under linear independence. -/
theorem trace_parProjector {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (parProjector v) = (p : ℝ) := by
  let b := (Pi.basisFun ℝ (Fin N)).map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm
  have hb : ∀ j a, ⟪v j, b a⟫_ℝ = v j a := fun j a ↦ by
    simp [b, PiLp.inner_apply, Pi.basisFun_apply]
  have hr : ∀ x a, b.repr x a = x a := fun x a ↦ by simp [b, Pi.basisFun_repr]
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, hr, parProjector_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hb, mul_assoc]
  rw [Finset.sum_comm]
  have hs : ∀ i, (∑ a, ∑ j, (gramMatrix v)⁻¹ i j * (v j a * v i a)) =
      ∑ j, (gramMatrix v)⁻¹ i j * gramMatrix v j i := fun i ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1; simp [gramMatrix_apply, PiLp.inner_apply, mul_comm]
  have hmul : (gramMatrix v)⁻¹ * gramMatrix v = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_of_linearIndependent hv))
  simp_rw [hs, ← Matrix.mul_apply, hmul]; simp

/-- Trace of `perpProjector v` equals `N - p` under linear independence and `p ≤ N`. -/
theorem trace_perpProjector {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (hpN : p ≤ N) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (perpProjector v) = ((N - p : ℕ) : ℝ) := by
  rw [perpProjector_def, map_sub, LinearMap.trace_id, finrank_euclideanSpace_fin,
    trace_parProjector hv, Nat.cast_sub hpN]

/-- Parallel expansion map sending coefficient matrix `Λ` to `i ↦ ∑ j, Λ i j • v j`. -/
def parExpand {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Λ : Matrix (Fin p) (Fin p) ℝ) : Fin p → EuclideanSpace ℝ (Fin N) :=
  fun i ↦ ∑ j : Fin p, Λ i j • v j

/-- Unfolding equality for `parExpand`. -/
theorem parExpand_def {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Λ : Matrix (Fin p) (Fin p) ℝ) : parExpand v Λ = fun i ↦ ∑ j : Fin p, Λ i j • v j := by rfl

/-- Flavourwise evaluation of `parExpand`. -/
@[simp] theorem parExpand_apply {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Λ : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    parExpand v Λ i = ∑ j : Fin p, Λ i j • v j := by rfl

/-- Evaluating `parExpand` on `Pi.single i (Pi.single j 1)` gives `Pi.single i (v j)`. -/
theorem parExpand_single {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) :
    parExpand v (Pi.single i (Pi.single j (1 : ℝ))) = Pi.single i (v j) := by
  ext k a; dsimp only [parExpand]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst hki; simp [Pi.single_apply]
  · simp [hki]

/-- Canonical parallel coordinates of `u : Fin p → EuclideanSpace ℝ (Fin N)` along `v`. -/
def parCoords {N p : ℕ} (v u : Fin p → EuclideanSpace ℝ (Fin N)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin p, (gramMatrix v)⁻¹ j k * ⟪v k, u i⟫_ℝ

/-- Unfolding equality for `parCoords`. -/
theorem parCoords_def {N p : ℕ} (v u : Fin p → EuclideanSpace ℝ (Fin N)) :
    parCoords v u = Matrix.of fun i j ↦ ∑ k : Fin p, (gramMatrix v)⁻¹ j k * ⟪v k, u i⟫_ℝ := by
  rfl

/-- Entrywise evaluation of `parCoords`. -/
@[simp] theorem parCoords_apply {N p : ℕ} (v u : Fin p → EuclideanSpace ℝ (Fin N)) (i j : Fin p) :
    parCoords v u i j = ∑ k : Fin p, (gramMatrix v)⁻¹ j k * ⟪v k, u i⟫_ℝ := by rfl

/-- `parExpand v (parCoords v u)` agrees flavourwise with `parProjector v (u i)`. -/
theorem parExpand_parCoords_eq_parProjector {N p : ℕ} (v u : Fin p → EuclideanSpace ℝ (Fin N))
    (i : Fin p) : parExpand v (parCoords v u) i = parProjector v (u i) := by
  simp only [parExpand_apply, parCoords_apply, parProjector_apply, Finset.sum_smul]

/-- Orthogonal splitting `u i = parExpand v (parCoords v u) i + perpProjector v (u i)`. -/
theorem eq_parExpand_add_perpProjector {N p : ℕ} (v u : Fin p → EuclideanSpace ℝ (Fin N))
    (i : Fin p) : u i = parExpand v (parCoords v u) i + perpProjector v (u i) := by
  rw [parExpand_parCoords_eq_parProjector, perpProjector_apply, add_sub_cancel]

/-- Gramian matrix of the parallel basis equals `1 ⊗ₖ gramMatrix v`
(`eq:par-meas-with-metric`). -/
theorem parExpand_gramMatrix {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (Matrix.of fun a b : Fin p × Fin p ↦
      ∑ i : Fin p, ⟪parExpand v (Pi.single a.1 (Pi.single a.2 1)) i,
        parExpand v (Pi.single b.1 (Pi.single b.2 1)) i⟫_ℝ) =
      (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ gramMatrix v := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.of_apply, parExpand_single, Matrix.kronecker_apply, Matrix.one_apply,
    gramMatrix_apply]
  by_cases hab : a₁ = b₁
  · subst hab; rw [Finset.sum_eq_single a₁ (fun x _ hxa ↦ by simp [hxa]) (by simp)]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), zero_mul]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = a₁ <;> simp [hx, hab]

/-- Parallel change-of-measure determinant equals `(gramMatrix v).det ^ p`
(`eq:par-meas-with-metric`, `main.tex:2208`). -/
theorem det_parExpand_gramMatrix {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (Matrix.of fun a b : Fin p × Fin p ↦
      ∑ i : Fin p, ⟪parExpand v (Pi.single a.1 (Pi.single a.2 1)) i,
        parExpand v (Pi.single b.1 (Pi.single b.2 1)) i⟫_ℝ).det = (gramMatrix v).det ^ p := by
  rw [parExpand_gramMatrix, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul,
    Fintype.card_fin]

/-- Square-root Jacobian factor `|(gramMatrix v).det| ^ (p / 2)` (`eq:par-meas-with-metric`). -/
theorem sqrt_abs_det_parExpand_gramMatrix {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    Real.sqrt |(Matrix.of fun a b : Fin p × Fin p ↦
      ∑ i : Fin p, ⟪parExpand v (Pi.single a.1 (Pi.single a.2 1)) i,
        parExpand v (Pi.single b.1 (Pi.single b.2 1)) i⟫_ℝ).det| =
      |(gramMatrix v).det| ^ ((p : ℝ) / 2) := by
  rw [det_parExpand_gramMatrix, abs_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg _), mul_one_div]

/-! ### 2. Levi-Civita Contractions and Jacobian Parallel–Transverse Decoupling -/

/-- Levi-Civita antisymmetric symbol `ε^{f(0) ... f(p-1)}`. -/
def leviCivita {p : ℕ} (f : Fin p → Fin p) : ℝ :=
  (Matrix.of fun k l : Fin p ↦ if f k = l then (1 : ℝ) else 0).det

/-- Unfolding equality for `leviCivita`. -/
theorem leviCivita_def {p : ℕ} (f : Fin p → Fin p) :
    leviCivita f = (Matrix.of fun k l : Fin p ↦ if f k = l then (1 : ℝ) else 0).det := by rfl

/-- On a permutation `σ : Equiv.Perm (Fin p)`, `leviCivita σ = Equiv.Perm.sign σ`. -/
@[simp] theorem leviCivita_perm {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    leviCivita σ = (Equiv.Perm.sign σ : ℝ) := by
  rw [leviCivita_def, show (Matrix.of fun k l : Fin p ↦ if σ k = l then (1 : ℝ) else 0) =
    (1 : Matrix (Fin p) (Fin p) ℝ).submatrix σ id from by ext k l; simp [Matrix.one_apply],
    Matrix.det_permute, Matrix.det_one, mul_one]

/-- On any non-injective map `f : Fin p → Fin p`, `leviCivita f = 0`. -/
theorem leviCivita_of_not_injective {p : ℕ} {f : Fin p → Fin p} (hf : ¬Function.Injective f) :
    leviCivita f = 0 := by
  simp only [Function.Injective, not_forall] at hf; obtain ⟨_, _, heq, hne⟩ := hf
  exact Matrix.det_zero_of_row_eq hne (by ext l; simp [heq])

/-- Determinant–Levi-Civita identity (`main.tex:2166`). -/
theorem leviCivita_mul_det {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (f : Fin p → Fin p) :
    ∑ g : Fin p → Fin p, leviCivita g * ∏ k : Fin p, M (f k) (g k) = leviCivita f * M.det := by
  have hsum : ∑ g : Fin p → Fin p, leviCivita g * ∏ k : Fin p, M (f k) (g k) =
      (M.submatrix f id).det := by
    rw [← Matrix.det_transpose (M.submatrix f id), Matrix.det_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter Function.Injective))
      (fun g _ hg ↦ by rw [leviCivita_of_not_injective (by simpa using hg), zero_mul])]
    refine (Finset.sum_bij (fun (σ : Equiv.Perm (Fin p)) _ ↦ (σ : Fin p → Fin p))
      (fun σ _ ↦ by simp [σ.injective])
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      (fun g hg ↦ ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp
        (Finset.mem_filter.mp hg).2), Finset.mem_univ _, rfl⟩)
      (fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul])).symm
  rw [hsum]; by_cases hf : Function.Injective f
  · let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    rw [show f = ⇑σ from rfl, Matrix.det_permute, leviCivita_perm]
  · rw [leviCivita_of_not_injective hf, zero_mul]
    simp only [Function.Injective, not_forall] at hf; obtain ⟨_, _, heq, hne⟩ := hf
    exact Matrix.det_zero_of_row_eq hne (by ext l; simp [heq])

private lemma inv_mul_delta {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M.det)
    (j k : Fin p) : ∑ i : Fin p, M⁻¹ j i * M i k = if k = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using
    congrArg (fun N : Matrix (Fin p) (Fin p) ℝ ↦ N j k) (Matrix.nonsing_inv_mul M hM)

/-- First inverse–determinant contraction identity (`eq:eps-det-2m`, `main.tex:2167`). -/
theorem inv_mul_leviCivita_mul_det {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M.det)
    (f : Fin p → Fin p) (k₀ j₀ : Fin p) :
    ∑ i₀ : Fin p, M⁻¹ j₀ i₀ * leviCivita (Function.update f k₀ i₀) * M.det =
      ∑ g : Fin p → Fin p,
        if g k₀ = j₀ then leviCivita g * ∏ k ∈ Finset.univ.erase k₀, M (f k) (g k) else 0 := by
  have hstep : ∀ i₀, leviCivita (Function.update f k₀ i₀) * M.det = ∑ g : Fin p → Fin p,
      leviCivita g * (M i₀ (g k₀) * ∏ k ∈ Finset.univ.erase k₀, M (f k) (g k)) := fun i₀ ↦ by
    rw [← leviCivita_mul_det]
    refine Finset.sum_congr rfl fun g _ ↦ congrArg (leviCivita g * ·) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), Function.update_self]
    exact congrArg (M i₀ (g k₀) * ·) (Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  simp_rw [mul_assoc, hstep, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [show (∑ i₀, M⁻¹ j₀ i₀ * (leviCivita g * (M i₀ (g k₀) *
      ∏ k ∈ Finset.univ.erase k₀, M (f k) (g k)))) = (∑ i₀, M⁻¹ j₀ i₀ * M i₀ (g k₀)) *
      (leviCivita g * ∏ k ∈ Finset.univ.erase k₀, M (f k) (g k)) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, inv_mul_delta hM]
  split_ifs <;> ring

/-- Double inverse–determinant contraction identity (`main.tex:2168`). -/
theorem inv_inv_mul_leviCivita_mul_det {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsUnit M.det)
    (f : Fin p → Fin p) {k₀ k₁ : Fin p} (hk : k₀ ≠ k₁) (j₀ j₁ : Fin p) :
    ∑ i₀ : Fin p, ∑ i₁ : Fin p, M⁻¹ j₀ i₀ * M⁻¹ j₁ i₁ *
        leviCivita (Function.update (Function.update f k₀ i₀) k₁ i₁) * M.det =
      ∑ g : Fin p → Fin p, if g k₀ = j₀ ∧ g k₁ = j₁ then
        leviCivita g * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, M (f k) (g k) else 0 := by
  have hstep : ∀ i₀ i₁, leviCivita (Function.update (Function.update f k₀ i₀) k₁ i₁) * M.det =
      ∑ g : Fin p → Fin p, leviCivita g * (M i₀ (g k₀) * M i₁ (g k₁) *
        ∏ k ∈ (Finset.univ.erase k₀).erase k₁, M (f k) (g k)) := fun i₀ i₁ ↦ by
    rw [← leviCivita_mul_det]
    refine Finset.sum_congr rfl fun g _ ↦ congrArg (leviCivita g * ·) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase (Finset.univ.erase k₀) _
        (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩),
      Function.update_of_ne hk, Function.update_self, Function.update_self, ← mul_assoc]
    refine congrArg ((M i₀ (g k₀) * M i₁ (g k₁)) * ·) (Finset.prod_congr rfl fun k hm ↦ ?_)
    have h2 := Finset.mem_erase.mp hm; have h1 := Finset.mem_erase.mp h2.2
    rw [Function.update_of_ne h2.1, Function.update_of_ne h1.1]
  simp_rw [mul_assoc, hstep, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i₁ g ↦ M⁻¹ j₀ _ * (M⁻¹ j₁ i₁ * (leviCivita g * _)))]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hfac : (∑ i₀, ∑ i₁, M⁻¹ j₀ i₀ * (M⁻¹ j₁ i₁ * (leviCivita g * (M i₀ (g k₀) * M i₁ (g k₁) *
      ∏ k ∈ (Finset.univ.erase k₀).erase k₁, M (f k) (g k))))) =
      (∑ i₀, M⁻¹ j₀ i₀ * M i₀ (g k₀)) * (∑ i₁, M⁻¹ j₁ i₁ * M i₁ (g k₁)) *
      (leviCivita g * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, M (f k) (g k)) := by
    rw [mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, inv_mul_delta hM, inv_mul_delta hM]; split_ifs <;> simp_all

/-- Residual zero Levi-Civita contraction (`eq:partrans-v-epsilon-identity`, L529). -/
theorem eigenResidual_eq_zero_epsilon_contract {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    (f : Fin p → Fin p) (k₀ : Fin p) (w : EuclideanSpace ℝ (Fin N)) :
    T (Function.update (v ∘ f) k₀ w) =
      ∑ i : Fin p, leviCivita (Function.update f k₀ i) * ⟪w, v i⟫_ℝ := by
  have heig : ∀ i, eigenOp T v i = v i := (eigenResidual_eq_zero_iff T v).mp hv
  by_cases hfinj : Set.InjOn f (Finset.univ.erase k₀)
  · have hcomp : (Finset.univ \ (Finset.univ.erase k₀).image f).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injOn hfinj,
        Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      have hk₀ := k₀.isLt; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcomp
    have hi₀_not : i₀ ∉ (Finset.univ.erase k₀).image f :=
      (Finset.mem_sdiff.mp (hi₀ ▸ Finset.mem_singleton_self i₀)).2
    have hσinj : Function.Injective (Function.update f k₀ i₀) := fun a b hab ↦ by
      by_cases ha : a = k₀ <;> by_cases hb : b = k₀
      · exact ha.trans hb.symm
      · subst ha; rw [Function.update_self, Function.update_of_ne hb] at hab
        exact absurd (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩))
          (hab ▸ hi₀_not)
      · subst hb; rw [Function.update_of_ne ha, Function.update_self] at hab
        exact absurd (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩))
          (hab.symm ▸ hi₀_not)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hfinj (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
          (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) hab
    let σ := Equiv.ofBijective (Function.update f k₀ i₀) (Finite.injective_iff_bijective.mp hσinj)
    have hsum : ∑ i, leviCivita (Function.update f k₀ i) * ⟪w, v i⟫_ℝ =
        (Equiv.Perm.sign σ : ℝ) * ⟪w, v i₀⟫_ℝ := by
      refine (Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans
        (by rw [show Function.update f k₀ i₀ = ⇑σ from rfl, leviCivita_perm])
      have hin : i ∈ (Finset.univ.erase k₀).image f := by_contra fun hn ↦ hne
        (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hn⟩))
      obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hin
      have hkne := (Finset.mem_erase.mp hk).1
      rw [leviCivita_of_not_injective fun hinj ↦
        hkne (hinj (by simp [Function.update_of_ne hkne, hfk])), zero_mul]
    have hfun : Function.update (v ∘ f) k₀ w = (Function.update v i₀ w) ∘ σ := by
      ext k a; by_cases hk : k = k₀
      · subst hk; simp [σ]
      · have hfk : f k ≠ i₀ := fun h ↦ hi₀_not
          (h ▸ Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩))
        simp [hk, show σ k = f k by simp [σ, hk], hfk]
    rw [hsum, hfun, T.map_perm, ← inner_eigenOp, heig i₀]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  · simp only [Set.InjOn, Finset.mem_coe, Finset.mem_erase, not_forall] at hfinj
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hfinj
    rw [T.map_eq_zero_of_eq _ (by
      simp [Function.update_of_ne ha.1, Function.update_of_ne hb.1, hab]) hne,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [leviCivita_of_not_injective fun hinj ↦
          hne (hinj (by simp [Function.update_of_ne ha.1, Function.update_of_ne hb.1, hab])),
          zero_mul]]

/-- Gramian contraction identity on residual zeros (`eq:gtotformula`, `main.tex:531`). -/
theorem eigenResidual_eq_zero_gram_epsilon {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    (f : Fin p → Fin p) (k₀ k : Fin p) :
    T (Function.update (v ∘ f) k₀ (v k)) =
      ∑ i : Fin p, leviCivita (Function.update f k₀ i) * gramMatrix v k i := by
  simpa only [gramMatrix_apply] using eigenResidual_eq_zero_epsilon_contract hv f k₀ (v k)

/-- The Jacobian linear operator `J = ∂f / ∂v` of `eigenResidual T` at `v`. -/
def jacOp {N p : ℕ} (T : AntisymTensor N p) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (Fin p → EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (Fin p → EuclideanSpace ℝ (Fin N)) :=
  (eigenResidualFDeriv T v).toLinearMap

/-- Unfolding equality for `jacOp`. -/
theorem jacOp_def {N p : ℕ} (T : AntisymTensor N p) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    jacOp T v = (eigenResidualFDeriv T v).toLinearMap := by rfl

/-- Pointwise evaluation of `jacOp`. -/
@[simp] theorem jacOp_apply {N p : ℕ} (T : AntisymTensor N p)
    (v h : Fin p → EuclideanSpace ℝ (Fin N)) : jacOp T v h = h - eigenOpFDeriv T v h := by
  rw [jacOp_def, ContinuousLinearMap.coe_coe, eigenResidualFDeriv_apply]

/-- `jacOp T v` equals the Fréchet derivative of `eigenResidual T` at `v`. -/
theorem jacOp_eq_fderiv {N p : ℕ} (T : AntisymTensor N p) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    jacOp T v = (fderiv ℝ (eigenResidual T) v).toLinearMap := by
  rw [jacOp_def, (hasFDerivAt_eigenResidual T v).fderiv]

/-- Riesz inner-product pairing of `jacOp T v`. -/
theorem inner_jacOp_apply {N p : ℕ} (T : AntisymTensor N p)
    (v u h : Fin p → EuclideanSpace ℝ (Fin N)) (i : Fin p) :
    ⟪u i, jacOp T v h i⟫_ℝ = ⟪u i, h i⟫_ℝ -
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
        T (Function.update (Function.update v i (u i)) j (h j)) := by
  rw [jacOp_apply, Pi.sub_apply, inner_sub_right, inner_eigenOpFDeriv]

private lemma card_perm_apply_two_eq {p : ℕ} (hp : 2 ≤ p) {i₀ i₁ j₀ j₁ : Fin p}
    (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = j₀ ∧ σ i₁ = j₁).card =
      (p - 2).factorial := by
  let S (a b : Fin p) := Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = a ∧ σ i₁ = b
  have hfib : ∀ a b : Fin p, a ≠ b → (S a b).card = (S j₀ j₁).card := fun a b hab ↦ by
    let τ : Equiv.Perm (Fin p) := Equiv.swap ((Equiv.swap j₀ a) j₁) b * Equiv.swap j₀ a
    have hneq : (Equiv.swap j₀ a) j₁ ≠ a := fun h ↦
      hj.symm ((Equiv.swap j₀ a).injective (h.trans (Equiv.swap_apply_left j₀ a).symm))
    have hτ0 : τ j₀ = a := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hneq.symm hab]
    have hτ1 : τ j₁ = b := by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ ↦ mul_left_cancel)
      (fun σ hσ ↦ ⟨τ * σ, ?_, by simp⟩)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by simp [hσ.1, τ.symm_apply_eq.mpr hτ0.symm],
        by simp [hσ.2, τ.symm_apply_eq.mpr hτ1.symm]⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by simp [hσ.1, hτ0], by simp [hσ.2, hτ1]⟩
  have hsum : ∑ ab ∈ (Finset.univ : Finset (Fin p)).offDiag, (S ab.1 ab.2).card =
      p.factorial := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
      (t := (Finset.univ : Finset (Fin p)).offDiag) (f := fun σ ↦ (σ i₀, σ i₁))
      (fun σ _ ↦ Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hi⟩)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard; rw [hcard]
    exact Finset.sum_congr rfl fun ab _ ↦ congrArg Finset.card (by ext σ; simp [S, Prod.ext_iff])
  rw [Finset.sum_congr rfl (fun ab hab ↦ hfib ab.1 ab.2 (Finset.mem_offDiag.mp hab).2.2),
    Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    ← Nat.mul_sub_one] at hsum
  have hfac : p.factorial = p * (p - 1) * (p - 2).factorial := by
    rw [← Nat.sub_sub p 1 1, mul_assoc, Nat.mul_factorial_pred (by omega),
      Nat.mul_factorial_pred (by omega)]
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) (hsum.trans hfac)

/-- Explicit Levi-Civita formula for `jacOp` when `2 ≤ p` (`partition-f-derivative`, L305). -/
theorem jacOp_eq_leviCivita {N p : ℕ} (hp : 2 ≤ p) (T : AntisymTensor N p)
    (v u h : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin p, ⟪u i, jacOp T v h i⟫_ℝ = (∑ i : Fin p, ⟪u i, h i⟫_ℝ) -
      ((p - 2).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℝ) *
        T (fun k ↦ if k = ⟨0, by omega⟩ then u (σ ⟨0, by omega⟩)
          else if k = ⟨1, hp⟩ then h (σ ⟨1, hp⟩) else v (σ k)) := by
  let i₀ : Fin p := ⟨0, by omega⟩; let i₁ : Fin p := ⟨1, hp⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let g (i j : Fin p) := T (Function.update (Function.update v i (u i)) j (h j))
  simp_rw [inner_jacOp_apply, Finset.sum_sub_distrib]; congr 1
  have hperm : ∀ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℝ) *
      T (fun k ↦ if k = i₀ then u (σ i₀) else if k = i₁ then h (σ i₁) else v (σ k)) =
      g (σ i₀) (σ i₁) := fun σ ↦ by
    have hfun : (fun k ↦ if k = i₀ then u (σ i₀) else if k = i₁ then h (σ i₁) else v (σ k)) =
        (Function.update (Function.update v (σ i₀) (u (σ i₀))) (σ i₁) (h (σ i₁))) ∘ σ := by
      ext k a; by_cases hk0 : k = i₀
      · subst hk0; simp [σ.injective.ne hi01]
      · by_cases hk1 : k = i₁
        · subst hk1; simp [hk0]
        · simp [hk0, hk1, σ.injective.ne hk0, σ.injective.ne hk1]
    rw [hfun, T.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> (rw [hs]; norm_num [g])
  have hfib : (∑ σ : Equiv.Perm (Fin p), g (σ i₀) (σ i₁)) =
      ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
        ((p - 2).factorial : ℝ) * g i j := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
      (t := (Finset.univ : Finset (Fin p)).offDiag) (g := fun σ ↦ (σ i₀, σ i₁))
      (fun σ _ ↦ Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hi01⟩)]
    have hpair : (∑ q ∈ (Finset.univ : Finset (Fin p)).offDiag,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ (σ i₀, σ i₁) = q),
          g (σ i₀) (σ i₁)) =
        ∑ q ∈ (Finset.univ : Finset (Fin p)).offDiag, ((p - 2).factorial : ℝ) * g q.1 q.2 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have ht : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ (σ i₀, σ i₁) = q),
          g (σ i₀) (σ i₁) = g q.1 q.2 := fun σ hσ ↦ by
        obtain ⟨h1, h2⟩ : σ i₀ = q.1 ∧ σ i₁ = q.2 := Prod.ext_iff.mp (Finset.mem_filter.mp hσ).2
        rw [h1, h2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul,
        show (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ (σ i₀, σ i₁) = q) =
          Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = q.1 ∧ σ i₁ = q.2 from
          by ext σ; simp [Prod.ext_iff],
        card_perm_apply_two_eq hp hi01 (Finset.mem_offDiag.mp hq).2.2]
    rw [hpair, show (Finset.univ : Finset (Fin p)).offDiag =
        Finset.univ.filter (fun q : Fin p × Fin p ↦ q.1 ≠ q.2) from
        by ext ⟨i, j⟩; simp [Finset.mem_offDiag],
      Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_ne]
  rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, hfib]; simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

private lemma update_update_swap {α β : Type*} [DecidableEq α] (v : α → β) {i j : α}
    (hji : j ≠ i) (x : β) :
    Function.update (Function.update v i (v j)) j x = Function.update v i x ∘ Equiv.swap i j := by
  funext l; by_cases hli : l = i
  · subst hli; simp [Function.update_of_ne hji.symm, Function.update_of_ne hji]
  · by_cases hlj : l = j
    · subst hlj; simp [Equiv.swap_apply_right]
    · simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]

private lemma T_update_vec_orth_zero {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    {w : EuclideanSpace ℝ (Fin N)} (hw : ∀ l : Fin p, ⟪v l, w⟫_ℝ = 0)
    {i j k : Fin p} (hji : j ≠ i) :
    T (Function.update (Function.update v i (v k)) j w) = 0 := by
  have heig : ∀ l, eigenOp T v l = v l := (eigenResidual_eq_zero_iff T v).mp hv
  by_cases hki : k = i
  · subst hki; rw [Function.update_eq_self, ← inner_eigenOp, heig j, real_inner_comm, hw j]
  · by_cases hjk : j = k
    · subst hjk; rw [update_update_swap v hji w, T.map_swap _ hji.symm, ← inner_eigenOp,
        heig i, real_inner_comm, hw i, neg_zero]
    · exact T.map_eq_zero_of_eq _ (by
        rw [Function.update_of_ne hji.symm, Function.update_self,
          Function.update_of_ne (Ne.symm hjk), Function.update_of_ne hki]) hki

/-- Parallel–transverse decoupling: `⟨parExpand v A, jacOp T v w⟩ = 0` (`eq:psi-df-par-trans`). -/
theorem jacOp_par_perp_zero {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    {w : Fin p → EuclideanSpace ℝ (Fin N)} (hw : ∀ i j : Fin p, ⟪v j, w i⟫_ℝ = 0)
    (A : Matrix (Fin p) (Fin p) ℝ) : ∑ i : Fin p, ⟪parExpand v A i, jacOp T v w i⟫_ℝ = 0 := by
  simp_rw [inner_jacOp_apply, parExpand_apply, sum_inner, real_inner_smul_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_eq_zero fun k _ ↦ by rw [hw i k, mul_zero],
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Function.update_comm (Finset.ne_of_mem_erase hj).symm, T.map_update_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [T.map_update_smul, Function.update_comm (Finset.ne_of_mem_erase hj),
          T_update_vec_orth_zero hv (hw j) (Finset.ne_of_mem_erase hj), smul_zero], sub_zero]

/-- Transverse–parallel decoupling: `⟨u, jacOp T v (parExpand v B)⟩ = 0`. -/
theorem jacOp_perp_par_zero {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    {u : Fin p → EuclideanSpace ℝ (Fin N)} (hu : ∀ i j : Fin p, ⟪v j, u i⟫_ℝ = 0)
    (B : Matrix (Fin p) (Fin p) ℝ) : ∑ i : Fin p, ⟪u i, jacOp T v (parExpand v B) i⟫_ℝ = 0 := by
  simp_rw [inner_jacOp_apply, parExpand_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_zero fun j _ ↦ by
      rw [real_inner_smul_right, real_inner_comm, hu i j, mul_zero],
    Finset.sum_eq_zero fun j hj ↦ by
      rw [T.map_update_sum]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [T.map_update_smul, Function.update_comm (Finset.ne_of_mem_erase hj).symm,
          T_update_vec_orth_zero hv (hu i) (Finset.ne_of_mem_erase hj).symm, smul_zero], sub_zero]

private lemma inner_eq_ite_of_gram {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)} {νSq : ℝ}
    (hgram : gramMatrix v = νSq • 1) (a b : Fin p) : ⟪v a, v b⟫_ℝ = if a = b then νSq else 0 := by
  simpa [gramMatrix_apply, Matrix.one_apply] using
    congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M a b) hgram

private lemma T_update_vec_vec_eq {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0) {νSq : ℝ}
    (hgram : gramMatrix v = νSq • 1) {i j : Fin p} (hji : j ≠ i) (i' j' : Fin p) :
    T (Function.update (Function.update v i (v i')) j (v j')) =
      νSq * ((if i = i' then (1 : ℝ) else 0) * (if j = j' then 1 else 0) -
        (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) := by
  have heig : ∀ l, eigenOp T v l = v l := (eigenResidual_eq_zero_iff T v).mp hv
  by_cases hii' : i = i'
  · subst hii'; rw [Function.update_eq_self, ← inner_eigenOp, heig j, inner_eq_ite_of_gram hgram]
    by_cases hjj' : j = j'
    · subst hjj'; simp [hji, hji.symm]
    · simp [hjj', Ne.symm hjj', hji]
  · by_cases hjj' : j = j'
    · subst hjj'; rw [Function.update_comm hji.symm, Function.update_eq_self,
        T.map_eq_zero_of_eq _ (by rw [Function.update_self, Function.update_of_ne (Ne.symm hii')])
          hii']; simp [hii', hji.symm]
    · by_cases hcond : i = j' ∧ j = i'
      · rcases hcond with ⟨rfl, rfl⟩
        rw [update_update_swap v hji (v i), Function.update_eq_self, T.map_swap _ hji.symm,
          ← inner_eigenOp_self T v i, heig i, inner_eq_ite_of_gram hgram]; simp [hji.symm]
      · have h0 : T (Function.update (Function.update v i (v i')) j (v j')) = 0 := by
          by_cases hji' : j = i'
          · subst hji'; have hij' : i ≠ j' := fun h ↦ hcond ⟨h, rfl⟩
            exact T.map_eq_zero_of_eq _ (by rw [Function.update_self,
              Function.update_of_ne (Ne.symm hjj'), Function.update_of_ne (Ne.symm hij')]) hjj'
          · exact T.map_eq_zero_of_eq _ (by
              rw [Function.update_of_ne hji.symm, Function.update_self,
                Function.update_of_ne (Ne.symm hji'), Function.update_of_ne (Ne.symm hii')]) hii'
        rw [h0]; by_cases hij' : i = j' <;> by_cases hji' : j = i' <;> simp_all

/-- Tensor-independent parallel–parallel Jacobian pairing (`eq:psi-df-par-par`, L549; App D
`eq:pjp`, L2308). -/
theorem jacOp_par_par_eq {N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0) {νSq : ℝ}
    (hgram : gramMatrix v = νSq • 1) (A B : Matrix (Fin p) (Fin p) ℝ) :
    ∑ i : Fin p, ⟪parExpand v A i, jacOp T v (parExpand v B) i⟫_ℝ =
      νSq * ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p, A i i' *
        ((if i = j then (1 : ℝ) else 0) * (if i' = j' then 1 else 0) -
          (if i = i' then 1 else 0) * (if j = j' then 1 else 0) +
          (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) * B j j' := by
  have hexp : ∀ i : Fin p, ⟪parExpand v A i, jacOp T v (parExpand v B) i⟫_ℝ =
      (∑ i', ∑ j', A i i' * (B i j' * if i' = j' then νSq else 0)) -
        ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
          T (Function.update (Function.update v i (∑ i', A i i' • v i')) j
            (∑ j', B j j' • v j')) := fun i ↦ by
    rw [inner_jacOp_apply]; congr 1
    simp only [parExpand_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_eq_ite_of_gram hgram]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib]
  have h1 : (∑ i, ∑ i', ∑ j', A i i' * (B i j' * if i' = j' then νSq else 0)) =
      νSq * ∑ i, ∑ j, ∑ i', ∑ j',
        A i i' * ((if i = j then (1 : ℝ) else 0) * (if i' = j' then 1 else 0)) * B j j' := by
    symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ by simp [hji.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by
      simp only [↓reduceIte]; split_ifs <;> ring
  have h2 : (∑ i, ∑ j ∈ Finset.univ.erase i,
      T (Function.update (Function.update v i (∑ i', A i i' • v i')) j (∑ j', B j j' • v j'))) =
      νSq * ∑ i, ∑ j, ∑ i', ∑ j',
        A i i' * ((if i = i' then (1 : ℝ) else 0) * (if j = j' then 1 else 0) -
          (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) * B j j' := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : ∀ j ∈ (Finset.univ : Finset (Fin p)).erase i,
        T (Function.update (Function.update v i (∑ i', A i i' • v i')) j (∑ j', B j j' • v j')) =
          νSq * ∑ i', ∑ j', A i i' *
            ((if i = i' then (1 : ℝ) else 0) * (if j = j' then 1 else 0) -
              (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) * B j j' := fun j hj ↦ by
      have hji := Finset.ne_of_mem_erase hj
      rw [Function.update_comm hji.symm, T.map_update_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [T.map_update_smul, Function.update_comm hji, T.map_update_sum, smul_eq_mul,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ ↦ by
        rw [T.map_update_smul, smul_eq_mul, T_update_vec_vec_eq hv hgram hji i' j']; ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]; congr 1
    have hdiag : ∑ i', ∑ j', A i i' * ((if i = i' then (1 : ℝ) else 0) *
        (if i = j' then 1 else 0) - (if i = j' then 1 else 0) * (if i = i' then 1 else 0)) *
        B i j' = 0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by ring
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), hdiag, add_zero]
  rw [h1, h2, ← mul_sub]; congr 1; simp_rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The parallel matrix `M̃^{ij, i'j'} = νSq (δ^{ii'}δ^{jj'} - δ^{ij}δ^{i'j'} +
δ^{ij'}δ^{ji'} + G̃^{ij, i'j'})` (`eq:mtilde-def`, `main.tex:796`). -/
def parMtilde {p : ℕ} (νSq : ℝ) (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
  Matrix.of fun a b ↦
    νSq * ((if a.1 = b.1 then (1 : ℝ) else 0) * (if a.2 = b.2 then 1 else 0) -
      (if a.1 = a.2 then 1 else 0) * (if b.1 = b.2 then 1 else 0) +
      (if a.1 = b.2 then 1 else 0) * (if a.2 = b.1 then 1 else 0) + Gtilde a b)

/-- Unfolding equality for `parMtilde`. -/
theorem parMtilde_def {p : ℕ} (νSq : ℝ) (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) :
    parMtilde νSq Gtilde = Matrix.of fun a b ↦
      νSq * ((if a.1 = b.1 then (1 : ℝ) else 0) * (if a.2 = b.2 then 1 else 0) -
        (if a.1 = a.2 then 1 else 0) * (if b.1 = b.2 then 1 else 0) +
        (if a.1 = b.2 then 1 else 0) * (if a.2 = b.1 then 1 else 0) + Gtilde a b) := by rfl

/-- Entrywise evaluation of `parMtilde`. -/
@[simp] theorem parMtilde_apply {p : ℕ} (νSq : ℝ)
    (Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (a b : Fin p × Fin p) :
    parMtilde νSq Gtilde a b =
      νSq * ((if a.1 = b.1 then (1 : ℝ) else 0) * (if a.2 = b.2 then 1 else 0) -
        (if a.1 = a.2 then 1 else 0) * (if b.1 = b.2 then 1 else 0) +
        (if a.1 = b.2 then 1 else 0) * (if a.2 = b.1 then 1 else 0) + Gtilde a b) := by rfl

private lemma dg_parExpand {N p : ℕ} {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {DG : (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    {i i' : Fin p} (hii' : i < i') (hDG : HasFDerivAt (fun u ↦ G u i i') DG v)
    (B : Matrix (Fin p) (Fin p) ℝ) :
    DG (parExpand v B) = ∑ j : Fin p, ∑ j' : Fin p, tildeG G v i i' j j' * B j j' := by
  have hsum : parExpand v B = ∑ j : Fin p, ∑ j' : Fin p, B j j' • Pi.single j (v j') := by
    funext k; dsimp only [parExpand]; symm; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp_rw [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
    · intro j _ hjk; rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Pi.smul_apply, Pi.single_eq_of_ne hjk.symm, smul_zero]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  rw [hsum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by
    rw [map_smul, smul_eq_mul, ← tildeG_eq_of_hasFDerivAt hii' hDG j j']; ring

/-- Parallel–transverse splitting of `gaugeResidualFDeriv` at a residual zero with diagonal
Gramian `gramMatrix v = νSq • 1` (`eq:psi-partrans-gauge-splitting`, `main.tex:559`). -/
theorem gaugeResidualFDeriv_par_split {N p : ℕ} {T : AntisymTensor N p}
    {G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ}
    {DG : Fin p → Fin p → (Fin p → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ}
    {v w : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0) {νSq : ℝ}
    (hgram : gramMatrix v = νSq • 1)
    (hDG : ∀ i j : Fin p, i < j → HasFDerivAt (fun u ↦ G u i j) (DG i j) v)
    (hw : ∀ i j : Fin p, ⟪v j, w i⟫_ℝ = 0) (A B : Matrix (Fin p) (Fin p) ℝ) :
    ∑ i : Fin p, ⟪parExpand v A i, gaugeResidualFDeriv T DG v (parExpand v B + w) i⟫_ℝ =
      (∑ a : Fin p × Fin p, ∑ b : Fin p × Fin p,
        A a.1 a.2 *
          parMtilde νSq (Matrix.of fun x y ↦ tildeG G v x.1 x.2 y.1 y.2) a b * B b.1 b.2) +
        ∑ i : Fin p, ∑ j : Fin p, A i j * (if i < j then νSq * DG i j w else 0) := by
  have heval : ∀ i, gaugeResidualFDeriv T DG v (parExpand v B + w) i =
      jacOp T v (parExpand v B) i + jacOp T v w i +
        ∑ j, (if i < j then DG i j (parExpand v B) + DG i j w else 0) • v j := fun i ↦ by
    rw [gaugeResidualFDeriv_apply, show eigenResidualFDeriv T v (parExpand v B + w) i =
        jacOp T v (parExpand v B) i + jacOp T v w i by
      change jacOp T v (parExpand v B + w) i = _; rw [map_add, Pi.add_apply]]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [map_add])
  have hjac : ∑ i, ⟪parExpand v A i, jacOp T v (parExpand v B) i⟫_ℝ =
      νSq * ∑ i, ∑ i', ∑ j, ∑ j', A i i' *
        ((if i = j then (1 : ℝ) else 0) * (if i' = j' then 1 else 0) -
          (if i = i' then 1 else 0) * (if j = j' then 1 else 0) +
          (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) * B j j' := by
    rw [jacOp_par_par_eq hv hgram A B]
    exact congrArg (νSq * ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  simp_rw [heval, inner_add_right, Finset.sum_add_distrib, jacOp_par_perp_zero hv hw A,
    add_zero, hjac]
  have hG : (∑ i, ⟪parExpand v A i,
      ∑ j, (if i < j then DG i j (parExpand v B) + DG i j w else 0) • v j⟫_ℝ) =
      (∑ i, ∑ i', ∑ j, ∑ j', A i i' * (νSq * tildeG G v i i' j j') * B j j') +
        ∑ i, ∑ j, A i j * (if i < j then νSq * DG i j w else 0) := by
    have hinner : ∀ i, ⟪parExpand v A i,
        ∑ i', (if i < i' then DG i i' (parExpand v B) + DG i i' w else 0) • v i'⟫_ℝ =
        ∑ i', A i i' * (if i < i' then νSq * (DG i i' (parExpand v B) + DG i i' w) else 0) :=
      fun i ↦ by
        simp only [parExpand_apply, sum_inner, inner_sum, real_inner_smul_left,
          real_inner_smul_right, inner_eq_ite_of_gram hgram]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_eq_single i'
          (fun k _ hki' ↦ by simp [Ne.symm hki']) (fun hi' ↦ absurd (Finset.mem_univ i') hi')
          |>.trans (by simp only [↓reduceIte]; split_ifs <;> ring)
    have hsplit : ∀ i i' : Fin p,
        A i i' * (if i < i' then νSq * (DG i i' (parExpand v B) + DG i i' w) else 0) =
          (if i < i' then A i i' * (νSq * DG i i' (parExpand v B)) else 0) +
            A i i' * (if i < i' then νSq * DG i i' w else 0) := fun _ _ ↦ by split_ifs <;> ring
    simp_rw [hinner, hsplit, Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hii' : i < i'
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hii' h), dg_parExpand hii' (hDG i i' hii') B]
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
        fun _ _ ↦ by ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hii')]
      exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [tildeG_of_le G v (not_lt.mp hii')]; ring).symm
  rw [hG, ← add_assoc]; congr 1; simp only [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl
    fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [parMtilde_apply, Matrix.of_apply]; simp only [@eq_comm _ j i']; ring

end Papers.arxiv_2510_20398
