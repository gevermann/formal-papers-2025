module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import Papers.arxiv_2507_15534.QuantumSetDefs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.Rpow

/-!
# Quantum Graphs, KMS Inner Products, and Edge-Adjacency-Projection Correspondences

Theory of general quantum graphs on finite-dimensional complex quantum sets $(B, \psi)$ via
commutant-bimodule quantum edge spaces, quantum adjacency matrices, and quantum edge projections,
together with KMS inner products, explicit 1-1 correspondences $S \leftrightarrow A$ and
$S \leftrightarrow P$ on matrix quantum sets $(M_n(\mathbb{C}), \psi)$, row-major Kronecker
representations, and basic empty, trivial, and complete examples under standard Lean axioms
(`arXiv:2507.15534v2`, Section 2.3).

## Main declarations
* `commutantSubalgebra`, `IsBimoduleEdgeSpace`, `matrixStdEmbedding`,
  `commutantSubalgebra_matrixStdEmbedding`, `isBimoduleEdgeSpace_matrixStdEmbedding`.
* `IsQuantumAdjMatrix`, `IsQuantumEdgeProj`, `IsTracialQuantumGraph`, `numQuantumEdges`.
* `kmsInner`, `kmsInvInner`, `IsKMSInvONB`, `exists_kmsInvOrthonormalBasis`.
* `edgeSpaceToAdjMatrix`, `edgeSpaceEquivAdjMatrix`, `edgeSpaceToEdgeProj`,
  `edgeSpaceEquivEdgeProj`.
* `vecEquiv`, `endToKroneckerAlgEquiv`, `adjKroneckerMatrix`, `spectrum_edgeSpaceToAdjMatrix_eq`.
* `emptyEdgeSpace`, `trivialEdgeSpace`, `completeEdgeSpace`.

## Source correspondence
* `\label{pre::def:qgraph}`, `\label{def:quantumGraph}`
  (`Chapter/2_preliminaries.tex`): `commutantSubalgebra`,
  `IsBimoduleEdgeSpace`, `matrixStdEmbedding`, `commutantSubalgebra_matrixStdEmbedding`,
  `isBimoduleEdgeSpace_matrixStdEmbedding`, `IsQuantumAdjMatrix`, `IsQuantumEdgeProj`,
  `IsTracialQuantumGraph`, `numQuantumEdges`.
* Section 2.3 KMS inner products (`Chapter/2_preliminaries.tex`, lines 198–210): `kmsInner`,
  `kmsInner_eq_apply`, `kmsInvInner`, `trace_inv_densityMatrix_eq_one`, `IsKMSInvONB`,
  `exists_kmsInvOrthonormalBasis`.
* `\label{pre::prop:S->A}`: `edgeSpaceToAdjMatrix`, `edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB`,
  `isQuantumAdjMatrix_edgeSpaceToAdjMatrix`, `edgeSpaceEquivAdjMatrix`.
* `\label{pre::rem:adjacency_matrix_A_as_Kronecker_product}`: `vecEquiv`, `vecEquiv_mul_mul`,
  `endToKroneckerAlgEquiv`, `adjKroneckerMatrix`,
  `adjKroneckerMatrix_eq_sum_transpose_of_isKMSInvONB`,
  `adjKroneckerMatrix_eq_sum_map_star_of_isKMSInvONB`, `spectrum_edgeSpaceToAdjMatrix_eq`.
* `\label{pre::prop:S->P}`: `edgeSpaceToEdgeProj`, `edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB`,
  `isQuantumEdgeProj_edgeSpaceToEdgeProj`, `edgeSpaceEquivEdgeProj`.
* `\label{pre::example:empty_trivial_complete_qgraph}`: `emptyEdgeSpace`, `trivialEdgeSpace`,
  `completeEdgeSpace`, `edgeSpaceToAdjMatrix_trivialEdgeSpace`,
  `adjKroneckerMatrix_trivialEdgeSpace`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Matrix Complex
open scoped TensorProduct InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2507_15534

/-! ### General quantum graph definitions on $(B, \psi)$ -/

section GeneralQuantumGraphs

section Embedding
variable {B H : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Commutant $\ast$-subalgebra $B' \subseteq B(\mathcal{H})$ of an embedded
$\mathbb{C}$-$\ast$-algebra $\iota : B \to B(\mathcal{H})$. -/
def commutantSubalgebra (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  StarSubalgebra.centralizer ℂ (Set.range ι)
theorem commutantSubalgebra_def (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    commutantSubalgebra ι = StarSubalgebra.centralizer ℂ (Set.range ι) := by rfl

/-- An operator $T \in B(\mathcal{H})$ belongs to `commutantSubalgebra ι` if and only if
$\iota(b) T = T \iota(b)$ for every $b \in B$. -/
@[simp, grind =]
theorem mem_commutantSubalgebra_iff {ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ commutantSubalgebra ι ↔ ∀ b : B, ι b * T = T * ι b := by
  rw [commutantSubalgebra, StarSubalgebra.mem_centralizer_iff]
  refine ⟨fun h b ↦ (h (ι b) (Set.mem_range_self b)).1, ?_⟩
  rintro h _ ⟨b, rfl⟩; exact ⟨h b, by rw [← map_star]; exact h (star b)⟩

/-- A subspace $S \subseteq B(\mathcal{H})$ is a **quantum edge space** (a $B'$-$B'$-bimodule) for
an embedding $\iota : B \to B(\mathcal{H})$ if $B' S \subseteq S$ and $S B' \subseteq S$. -/
def IsBimoduleEdgeSpace (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Submodule ℂ (H →L[ℂ] H)) : Prop :=
  ∀ b' ∈ commutantSubalgebra ι, ∀ x ∈ S, b' * x ∈ S ∧ x * b' ∈ S
theorem isBimoduleEdgeSpace_def (ι : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Submodule ℂ (H →L[ℂ] H)) :
    IsBimoduleEdgeSpace ι S =
      (∀ b' ∈ commutantSubalgebra ι, ∀ x ∈ S, b' * x ∈ S ∧ x * b' ∈ S) := by rfl
end Embedding

private def matrixToCLMStarAlgEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  invFun T := Matrix.toEuclideanLin.symm T.toLinearMap
  left_inv M := by simp
  right_inv T := ContinuousLinearMap.coe_injective (by simp)
  map_mul' M N := ContinuousLinearMap.ext fun v ↦ WithLp.ofLp_injective 2 <|
    (Matrix.mulVec_mulVec v.ofLp M N).symm
  map_add' M N := ContinuousLinearMap.ext fun v ↦ by simp [map_add]
  map_smul' c M := ContinuousLinearMap.ext fun v ↦ by simp [map_smul]
  map_star' M := by
    change (Mᴴ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.adjoint M.toEuclideanLin.toContinuousLinearMap
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
    change ⟪(Mᴴ).toEuclideanLin x, y⟫_ℂ = ⟪x, M.toEuclideanLin y⟫_ℂ
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      conjTranspose_apply, RCLike.inner_apply, ← Complex.star_def, star_sum, star_mul, star_star,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Canonical unital $\ast$-algebra embedding $M_n(\mathbb{C}) \hookrightarrow B(\mathbb{C}^n)$
acting on $\mathbb{C}^n = \text{`EuclideanSpace ℂ (Fin n)`}$. -/
def matrixStdEmbedding (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (matrixToCLMStarAlgEquiv (Fin n)).toStarAlgHom
theorem matrixStdEmbedding_def (n : ℕ) :
    ⇑(matrixStdEmbedding n) = fun M : Matrix (Fin n) (Fin n) ℂ ↦
      M.toEuclideanLin.toContinuousLinearMap := by rfl
@[simp, grind =] theorem matrixStdEmbedding_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    matrixStdEmbedding n M v = M.toEuclideanLin v := by rfl

/-- The commutant of the standard embedding $M_n(\mathbb{C}) \hookrightarrow B(\mathbb{C}^n)$
consists precisely of scalar multiples of the identity operator. -/
theorem commutantSubalgebra_matrixStdEmbedding (n : ℕ) :
    (commutantSubalgebra (matrixStdEmbedding n) :
        Set (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) =
      {T | ∃ c : ℂ, T = c • 1} := by
  ext T; rw [SetLike.mem_coe, mem_commutantSubalgebra_iff, Set.mem_ofPred_eq]
  constructor
  · intro hcomm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Subsingleton.elim T _⟩
    · let e := matrixToCLMStarAlgEquiv (Fin n)
      let M : Matrix (Fin n) (Fin n) ℂ := e.symm T
      have hM : ∀ B : Matrix (Fin n) (Fin n) ℂ, B * M = M * B := fun B ↦ e.injective <| by
        change e (B * M) = e (M * B)
        rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply]; exact hcomm B
      let i₀ : Fin n := ⟨0, hn⟩
      suffices hMeq : M = M i₀ i₀ • (1 : Matrix (Fin n) (Fin n) ℂ) by
        refine ⟨M i₀ i₀, (StarAlgEquiv.apply_symm_apply e T).symm.trans ?_⟩
        exact (congrArg e hMeq).trans (by rw [map_smul, map_one])
      ext i j; by_cases hij : i = j
      · subst hij
        have h1 := congrFun (congrFun (hM (Matrix.single i i₀ 1)) i) i₀
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, ite_true] at h1 ⊢
        rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk.symm]) (by simp),
          Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)] at h1
        simpa using h1.symm
      · have h1 := congrFun (congrFun (hM (Matrix.single i i 1)) i) j
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, hij, ite_false, mul_zero] at h1 ⊢
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp),
          Finset.sum_eq_zero fun k _ ↦ by
            split_ifs with h
            · exact False.elim h.2
            · exact mul_zero _] at h1
        simpa using h1
  · rintro ⟨c, rfl⟩ b; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]

/-- Every $\mathbb{C}$-linear subspace of $B(\mathbb{C}^n)$ is automatically a bimodule over the
commutant of the standard embedding $M_n(\mathbb{C}) \hookrightarrow B(\mathbb{C}^n)$. -/
@[simp] theorem isBimoduleEdgeSpace_matrixStdEmbedding {n : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :
    IsBimoduleEdgeSpace (matrixStdEmbedding n) S := by
  intro b' hb' x hx
  have hb'' : b' ∈ (commutantSubalgebra (matrixStdEmbedding n) : Set _) := hb'
  rw [commutantSubalgebra_matrixStdEmbedding] at hb''; obtain ⟨c, rfl⟩ := hb''
  rw [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
  exact ⟨S.smul_mem c hx, S.smul_mem c hx⟩

section AlgebraicDefs
variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- A $\mathbb{C}$-linear operator $A : B \to B$ is a **quantum adjacency matrix** on $(B, \psi)$
if $A(x^\ast) = A(x)^\ast$ for all $x \in B$ and $m \circ (A \otimes A) \circ m^\ast = A$. -/
def IsQuantumAdjMatrix [FiniteDimensional ℂ B] (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)
    (A : B →ₗ[ℂ] B) : Prop :=
  (∀ x : B, A (star x) = star (A x)) ∧
    (mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ)) = A
theorem isQuantumAdjMatrix_def [FiniteDimensional ℂ B] (ψ : B →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) (A : B →ₗ[ℂ] B) :
    IsQuantumAdjMatrix ψ hψ A =
      ((∀ x : B, A (star x) = star (A x)) ∧
        (mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ)) = A) := by rfl
theorem IsQuantumAdjMatrix.map_star [FiniteDimensional ℂ B] {ψ : B →ₗ[ℂ] ℂ}
    {hψ : IsFaithfulPosFunctional ψ} {A : B →ₗ[ℂ] B} (hA : IsQuantumAdjMatrix ψ hψ A) (x : B) :
    A (star x) = star (A x) := hA.1 x
theorem IsQuantumAdjMatrix.mul_comp_map_comp_comul [FiniteDimensional ℂ B] {ψ : B →ₗ[ℂ] ℂ}
    {hψ : IsFaithfulPosFunctional ψ} {A : B →ₗ[ℂ] B} (hA : IsQuantumAdjMatrix ψ hψ A) :
    (mulLinearMap B).comp ((TensorProduct.map A A).comp (comul ψ hψ)) = A := hA.2
end AlgebraicDefs

/-- An element $P \in B \otimes_{\mathbb{C}} B^{\mathrm{op}}$ is a **quantum edge projection** if
it is a self-adjoint idempotent ($P^2 = P$ and $P^\ast = P$). -/
def IsQuantumEdgeProj (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (P : B ⊗[ℂ] Bᵐᵒᵖ) : Prop := IsStarProjection P
theorem isQuantumEdgeProj_def (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (P : B ⊗[ℂ] Bᵐᵒᵖ) : IsQuantumEdgeProj B P = IsStarProjection P := by rfl
@[simp, grind =] theorem isQuantumEdgeProj_iff {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] {P : B ⊗[ℂ] Bᵐᵒᵖ} :
    IsQuantumEdgeProj B P ↔ P * P = P ∧ star P = P := isStarProjection_iff'

/-- A quantum graph on $(B, \psi)$ is **tracial** if its underlying functional $\psi$ is tracial. -/
def IsTracialQuantumGraph {B : Type*} [Ring B] [Algebra ℂ B] (ψ : B →ₗ[ℂ] ℂ) : Prop :=
  IsTracialFunctional ψ
theorem isTracialQuantumGraph_def {B : Type*} [Ring B] [Algebra ℂ B] (ψ : B →ₗ[ℂ] ℂ) :
    IsTracialQuantumGraph ψ = IsTracialFunctional ψ := by rfl
@[simp, grind =] theorem isTracialQuantumGraph_iff {B : Type*} [Ring B] [Algebra ℂ B]
    {ψ : B →ₗ[ℂ] ℂ} : IsTracialQuantumGraph ψ ↔ IsTracialFunctional ψ := Iff.rfl

/-- Number of **quantum edges** of a quantum graph, defined as $\dim_{\mathbb{C}} S$. -/
def numQuantumEdges {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) : ℕ :=
  Module.finrank ℂ S
theorem numQuantumEdges_def {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) :
    numQuantumEdges S = Module.finrank ℂ S := by rfl
end GeneralQuantumGraphs

/-! ### Real powers of positive-definite matrices and KMS inner products on $M_n(\mathbb{C})$ -/

section KMSInnerProducts

private theorem smul_single_one {n : ℕ} (i j : Fin n) (c : ℂ) :
    c • Matrix.single i j (1 : ℂ) = Matrix.single i j c := by
  ext u v; simp [Matrix.single_apply]

private theorem trace_single_mul_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (j i : Fin n) :
    (Matrix.single j i (1 : ℂ) * W).trace = W i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm])
    (by simp), Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
  simp

private theorem mul_single_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (q s p r : Fin n) :
    (A * Matrix.single q s (1 : ℂ) * B) p r = A p q * B s r := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul]
  rw [Finset.sum_eq_single s (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm])
    (by simp), Finset.sum_eq_single q (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
  simp

section PosDefRpow
variable {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}

private theorem posDef_star_rpow (hρ : ρ.PosDef) (t : ℝ) : star (ρ ^ t) = ρ ^ t :=
  (hρ.rpow_posDef t).isHermitian.eq
private theorem posDef_rpow_mul_rpow (hρ : ρ.PosDef) (s t : ℝ) : ρ ^ s * ρ ^ t = ρ ^ (s + t) :=
  (CFC.rpow_add hρ.isUnit).symm
private theorem posDef_rpow_zero (hρ : ρ.PosDef) : ρ ^ (0 : ℝ) = 1 :=
  CFC.rpow_zero ρ hρ.posSemidef.nonneg
private theorem posDef_rpow_one (hρ : ρ.PosDef) : ρ ^ (1 : ℝ) = ρ :=
  CFC.rpow_one ρ hρ.posSemidef.nonneg
private theorem posDef_rpow_neg_one (hρ : ρ.PosDef) : ρ ^ (-1 : ℝ) = ρ⁻¹ := by
  rw [hρ.rpow_neg 1, CFC.rpow_one ρ⁻¹ hρ.inv.posSemidef.nonneg]
private theorem posDef_rpow_mul_rpow_neg (hρ : ρ.PosDef) (t : ℝ) : ρ ^ t * ρ ^ (-t) = 1 := by
  rw [posDef_rpow_mul_rpow hρ, add_neg_cancel, posDef_rpow_zero hρ]
private theorem posDef_rpow_neg_mul_rpow (hρ : ρ.PosDef) (t : ℝ) : ρ ^ (-t) * ρ ^ t = 1 := by
  rw [posDef_rpow_mul_rpow hρ, neg_add_cancel, posDef_rpow_zero hρ]
end PosDefRpow

/-- On a nonempty matrix quantum set $(M_n(\mathbb{C}), \psi)$ ($n \ge 1$), the inverse of the
density matrix $\rho$ satisfies $\mathrm{Tr}(\rho^{-1}) = 1$. -/
theorem trace_inv_densityMatrix_eq_one {n : ℕ} [NeZero n]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} (hQ : IsQuantumSet ψ)
    (hψ : IsFaithfulPosFunctional ψ) :
    ((densityMatrix ψ hψ)⁻¹).trace = 1 := by
  let ρ := densityMatrix ψ hψ
  have hψ_eq : ψ = (1 : ℂ) • traceFunctional ρ := by
    rw [one_smul]; exact (traceFunctional_densityMatrix ψ hψ).symm
  have hψ1 : IsFaithfulPosFunctional ((1 : ℂ) • traceFunctional ρ) := hψ_eq ▸ hψ
  have hmm := hQ.mul_comp_comul_eq_id hψ
  rw [comul_congr hψ_eq hψ hψ1, mul_comp_comul_smul_traceFunctional hψ1, div_one] at hmm
  simpa using congrFun (congrFun (LinearMap.congr_fun hmm 1) ⟨0, NeZero.pos n⟩) ⟨0, NeZero.pos n⟩

/-- Comultiplication formula $m^\ast(e_{ij} \rho^{-1}) = \sum_k (e_{ik} \rho^{-1}) \otimes
(e_{kj} \rho^{-1})$ in terms of `densityMatrix ψ hψ`. -/
theorem comul_single_mul_inv_densityMatrix {n : ℕ}
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (i j : Fin n) :
    comul ψ hψ (Matrix.single i j 1 * (densityMatrix ψ hψ)⁻¹) =
      ∑ k : Fin n, (Matrix.single i k 1 * (densityMatrix ψ hψ)⁻¹) ⊗ₜ[ℂ]
        (Matrix.single k j 1 * (densityMatrix ψ hψ)⁻¹) := by
  let ρ := densityMatrix ψ hψ
  have hψ_eq : ψ = (1 : ℂ) • traceFunctional ρ := by
    rw [one_smul]; exact (traceFunctional_densityMatrix ψ hψ).symm
  have hψ1 : IsFaithfulPosFunctional ((1 : ℂ) • traceFunctional ρ) := hψ_eq ▸ hψ
  rw [comul_congr hψ_eq hψ hψ1, comul_single_mul_inv hψ1 i j, inv_one, one_smul]

private def rpowWeightToEuclidean {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun X := WithLp.toLp 2 fun pq : Fin n × Fin n ↦ (ρ ^ t * X * ρ ^ t) pq.1 pq.2
  map_add' X Y := by apply WithLp.ofLp_injective 2; ext pq; simp [mul_add, add_mul]
  map_smul' c X := by apply WithLp.ofLp_injective 2; ext pq; simp
  invFun u := ρ ^ (-t) * (Matrix.of fun p q ↦ u.ofLp (p, q)) * ρ ^ (-t)
  left_inv X := by
    change ρ ^ (-t) * (ρ ^ t * X * ρ ^ t) * ρ ^ (-t) = X
    calc ρ ^ (-t) * (ρ ^ t * X * ρ ^ t) * ρ ^ (-t)
        = (ρ ^ (-t) * ρ ^ t) * X * (ρ ^ t * ρ ^ (-t)) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [posDef_rpow_neg_mul_rpow hρ, posDef_rpow_mul_rpow_neg hρ, one_mul, mul_one]
  right_inv u := by
    apply WithLp.ofLp_injective 2; ext ⟨p, q⟩
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ u.ofLp (i, j)
    have hM : ρ ^ t * (ρ ^ (-t) * M * ρ ^ (-t)) * ρ ^ t = M := by
      calc ρ ^ t * (ρ ^ (-t) * M * ρ ^ (-t)) * ρ ^ t
          = (ρ ^ t * ρ ^ (-t)) * M * (ρ ^ (-t) * ρ ^ t) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [posDef_rpow_mul_rpow_neg hρ, posDef_rpow_neg_mul_rpow hρ, one_mul, mul_one]
    exact congrFun (congrFun hM p) q

private theorem inner_rpowWeightToEuclidean {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.PosDef) (t : ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ⟪rpowWeightToEuclidean hρ t X, rpowWeightToEuclidean hρ t Y⟫_ℂ =
      (star X * (ρ ^ (t + t)) * Y * (ρ ^ (t + t))).trace := by
  let U := ρ ^ t * X * ρ ^ t
  let V := ρ ^ t * Y * ρ ^ t
  have hinner : ⟪rpowWeightToEuclidean hρ t X, rpowWeightToEuclidean hρ t Y⟫_ℂ =
      (star U * V).trace := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [rpowWeightToEuclidean, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, RCLike.inner_apply, ← Complex.star_def, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, U, V]
    exact Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  have hstarU : star U = ρ ^ t * star X * ρ ^ t := by
    rw [show U = ρ ^ t * X * ρ ^ t from rfl, star_mul, star_mul, posDef_star_rpow hρ,
      Matrix.mul_assoc]
  rw [hinner]
  calc (star U * V).trace
      = (ρ ^ t * (star X * (ρ ^ t * ρ ^ t) * Y * ρ ^ t)).trace := by
        rw [hstarU]; simp only [V, Matrix.mul_assoc]
    _ = (star X * (ρ ^ t * ρ ^ t) * Y * (ρ ^ t * ρ ^ t)).trace := by
        rw [Matrix.trace_mul_comm (ρ ^ t)]; simp only [Matrix.mul_assoc]
    _ = (star X * (ρ ^ (t + t)) * Y * (ρ ^ (t + t))).trace := by rw [posDef_rpow_mul_rpow hρ t t]

section KMSDefsAndProps
variable {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)

/-- KMS inner product $\langle X, Y \rangle^{\mathrm{KMS}}_\psi =
\mathrm{Tr}(X^\ast \rho^{1/2} Y \rho^{1/2})$ on $M_n(\mathbb{C})$. -/
def kmsInner (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (star X * (densityMatrix ψ hψ ^ (1 / 2 : ℝ)) * Y * (densityMatrix ψ hψ ^ (1 / 2 : ℝ))).trace

theorem kmsInner_def (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ X Y =
      (star X * (densityMatrix ψ hψ ^ (1 / 2 : ℝ)) * Y *
        (densityMatrix ψ hψ ^ (1 / 2 : ℝ))).trace := by rfl

/-- Functional representation $\langle X, Y \rangle^{\mathrm{KMS}}_\psi =
\psi(X^\ast \rho^{1/2} Y \rho^{-1/2})$ of the KMS inner product. -/
theorem kmsInner_eq_apply (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ X Y =
      ψ (star X * (densityMatrix ψ hψ ^ (1 / 2 : ℝ)) * Y *
        (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ)))) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  rw [← trace_densityMatrix_mul ψ hψ, Matrix.trace_mul_comm ρ, Matrix.mul_assoc,
    show ρ ^ (-(1 / 2 : ℝ)) * ρ = ρ ^ (1 / 2 : ℝ) by
      calc ρ ^ (-(1 / 2 : ℝ)) * ρ = ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 : ℝ) := by rw [posDef_rpow_one hρ]
        _ = ρ ^ (1 / 2 : ℝ) := by rw [posDef_rpow_mul_rpow hρ]; norm_num]
  rfl

@[simp, grind =] theorem kmsInner_zero_left (Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ 0 Y = 0 := by simp [kmsInner]
@[simp, grind =] theorem kmsInner_zero_right (X : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ X 0 = 0 := by simp [kmsInner]
@[simp, grind =] theorem kmsInner_add_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ (X₁ + X₂) Y = kmsInner ψ hψ X₁ Y + kmsInner ψ hψ X₂ Y := by
  simp [kmsInner, add_mul, Matrix.trace_add]
@[simp, grind =] theorem kmsInner_add_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ X (Y₁ + Y₂) = kmsInner ψ hψ X Y₁ + kmsInner ψ hψ X Y₂ := by
  simp [kmsInner, mul_add, add_mul, Matrix.trace_add]
@[simp, grind =] theorem kmsInner_sub_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ (X₁ - X₂) Y = kmsInner ψ hψ X₁ Y - kmsInner ψ hψ X₂ Y := by
  simp [kmsInner, sub_mul, Matrix.trace_sub]
@[simp, grind =] theorem kmsInner_sub_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ X (Y₁ - Y₂) = kmsInner ψ hψ X Y₁ - kmsInner ψ hψ X Y₂ := by
  simp [kmsInner, mul_sub, sub_mul, Matrix.trace_sub]
@[simp, grind =] theorem kmsInner_smul_left (c : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ (c • X) Y = star c * kmsInner ψ hψ X Y := by simp [kmsInner]
@[simp, grind =] theorem kmsInner_smul_right (c : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ X (c • Y) = c * kmsInner ψ hψ X Y := by simp [kmsInner]

/-- Inverse-KMS inner product $\langle X, Y \rangle^{\mathrm{KMS}}_{\psi^{-1}} =
\mathrm{Tr}(X^\ast \rho^{-1/2} Y \rho^{-1/2})$ on $M_n(\mathbb{C})$. -/
def kmsInvInner (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (star X * (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))) * Y *
    (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ)))).trace

theorem kmsInvInner_def (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ X Y =
      (star X * (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))) * Y *
        (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ)))).trace := by rfl

@[simp, grind =] theorem kmsInvInner_zero_left (Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ 0 Y = 0 := by simp [kmsInvInner]
@[simp, grind =] theorem kmsInvInner_zero_right (X : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ X 0 = 0 := by simp [kmsInvInner]
@[simp, grind =] theorem kmsInvInner_add_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ (X₁ + X₂) Y = kmsInvInner ψ hψ X₁ Y + kmsInvInner ψ hψ X₂ Y := by
  simp [kmsInvInner, add_mul, Matrix.trace_add]
@[simp, grind =] theorem kmsInvInner_add_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ X (Y₁ + Y₂) = kmsInvInner ψ hψ X Y₁ + kmsInvInner ψ hψ X Y₂ := by
  simp [kmsInvInner, mul_add, add_mul, Matrix.trace_add]
@[simp, grind =] theorem kmsInvInner_sub_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ (X₁ - X₂) Y = kmsInvInner ψ hψ X₁ Y - kmsInvInner ψ hψ X₂ Y := by
  simp [kmsInvInner, sub_mul, Matrix.trace_sub]
@[simp, grind =] theorem kmsInvInner_sub_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ X (Y₁ - Y₂) = kmsInvInner ψ hψ X Y₁ - kmsInvInner ψ hψ X Y₂ := by
  simp [kmsInvInner, mul_sub, sub_mul, Matrix.trace_sub]
@[simp, grind =] theorem kmsInvInner_smul_left (c : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ (c • X) Y = star c * kmsInvInner ψ hψ X Y := by simp [kmsInvInner]
@[simp, grind =] theorem kmsInvInner_smul_right (c : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ X (c • Y) = c * kmsInvInner ψ hψ X Y := by simp [kmsInvInner]

private theorem kmsInner_eq_inner_weight (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ X Y =
      ⟪rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (1 / 4 : ℝ) X,
        rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (1 / 4 : ℝ) Y⟫_ℂ := by
  rw [inner_rpowWeightToEuclidean, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]; rfl

private theorem kmsInvInner_eq_inner_weight (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ X Y =
      ⟪rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ)) X,
        rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ)) Y⟫_ℂ := by
  rw [inner_rpowWeightToEuclidean, show -(1 / 4 : ℝ) + -(1 / 4) = -(1 / 2) by norm_num]; rfl

/-- Conjugate symmetry of `kmsInner`. -/
theorem kmsInner_conj_symm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    star (kmsInner ψ hψ X Y) = kmsInner ψ hψ Y X := by
  rw [kmsInner_eq_inner_weight, kmsInner_eq_inner_weight]; exact inner_conj_symm _ _

/-- Positive-definiteness of `kmsInner`:
$\langle X, X \rangle^{\mathrm{KMS}}_\psi = 0 \iff X = 0$. -/
@[simp, grind =]
theorem kmsInner_self_eq_zero_iff {X : Matrix (Fin n) (Fin n) ℂ} :
    kmsInner ψ hψ X X = 0 ↔ X = 0 := by
  rw [kmsInner_eq_inner_weight, inner_self_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Invariance of `kmsInner` under $\ast$: $\langle X^\ast, Y^\ast \rangle^{\mathrm{KMS}}_\psi =
\langle Y, X \rangle^{\mathrm{KMS}}_\psi$. -/
theorem kmsInner_star_star (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ (star X) (star Y) = kmsInner ψ hψ Y X := by
  let c := densityMatrix ψ hψ ^ (1 / 2 : ℝ)
  simp only [kmsInner, star_star]
  calc (X * c * star Y * c).trace
      = ((X * c) * (star Y * c)).trace := by simp only [Matrix.mul_assoc]
    _ = (star Y * c * X * c).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Conjugate symmetry of `kmsInvInner`. -/
theorem kmsInvInner_conj_symm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    star (kmsInvInner ψ hψ X Y) = kmsInvInner ψ hψ Y X := by
  rw [kmsInvInner_eq_inner_weight, kmsInvInner_eq_inner_weight]; exact inner_conj_symm _ _

/-- Nonnegativity of the real part of `kmsInvInner ψ hψ X X`. -/
theorem kmsInvInner_self_re_nonneg (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (kmsInvInner ψ hψ X X).re := by
  rw [kmsInvInner_eq_inner_weight, inner_self_eq_norm_sq_to_K]; norm_cast; exact sq_nonneg _

/-- Vanishing imaginary part of `kmsInvInner ψ hψ X X`. -/
theorem kmsInvInner_self_im_eq_zero (X : Matrix (Fin n) (Fin n) ℂ) :
    (kmsInvInner ψ hψ X X).im = 0 := by
  rw [kmsInvInner_eq_inner_weight, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Positive-definiteness of `kmsInvInner`:
$\langle X, X \rangle^{\mathrm{KMS}}_{\psi^{-1}} = 0 \iff X = 0$. -/
@[simp, grind =]
theorem kmsInvInner_self_eq_zero_iff {X : Matrix (Fin n) (Fin n) ℂ} :
    kmsInvInner ψ hψ X X = 0 ↔ X = 0 := by
  rw [kmsInvInner_eq_inner_weight, inner_self_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Invariance of `kmsInvInner` under $\ast$:
$\langle X^\ast, Y^\ast \rangle^{\mathrm{KMS}}_{\psi^{-1}} =
\langle Y, X \rangle^{\mathrm{KMS}}_{\psi^{-1}}$. -/
theorem kmsInvInner_star_star (X Y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ (star X) (star Y) = kmsInvInner ψ hψ Y X := by
  let c := densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))
  simp only [kmsInvInner, star_star]
  calc (X * c * star Y * c).trace
      = ((X * c) * (star Y * c)).trace := by simp only [Matrix.mul_assoc]
    _ = (star Y * c * X * c).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Evaluation $\langle I_n, X \rangle^{\mathrm{KMS}}_{\psi^{-1}} = \mathrm{Tr}(X \rho^{-1})$. -/
theorem kmsInvInner_one_left (X : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ 1 X = (X * (densityMatrix ψ hψ)⁻¹).trace := by
  have hρ := densityMatrix_posDef ψ hψ
  let c := densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))
  calc kmsInvInner ψ hψ 1 X = (c * (X * c)).trace := by simp [kmsInvInner, c, Matrix.mul_assoc]
    _ = (X * (c * c)).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (X * (densityMatrix ψ hψ)⁻¹).trace := by
        rw [show c * c = densityMatrix ψ hψ ^ (-(1 / 2 : ℝ) + -(1 / 2)) from
          posDef_rpow_mul_rpow hρ _ _, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
          posDef_rpow_neg_one hρ]

/-- Evaluation $\langle X, I_n \rangle^{\mathrm{KMS}}_{\psi^{-1}} =
\mathrm{Tr}(X^\ast \rho^{-1})$. -/
theorem kmsInvInner_one_right (X : Matrix (Fin n) (Fin n) ℂ) :
    kmsInvInner ψ hψ X 1 = (star X * (densityMatrix ψ hψ)⁻¹).trace := by
  have hρ := densityMatrix_posDef ψ hψ
  simp only [kmsInvInner, mul_one, Matrix.mul_assoc]
  rw [posDef_rpow_mul_rpow hρ, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
    posDef_rpow_neg_one hρ]

/-- An indexed family $X : \iota \to M_n(\mathbb{C})$ is an orthonormal basis of a subspace
$S \subseteq M_n(\mathbb{C})$ with respect to `kmsInvInner ψ hψ`. -/
def IsKMSInvONB {ι : Type*} [DecidableEq ι]
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (X : ι → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i : ι, X i ∈ S) ∧
    (∀ i j : ι, kmsInvInner ψ hψ (X i) (X j) = if i = j then 1 else 0) ∧
    Submodule.span ℂ (Set.range X) = S

theorem isKMSInvONB_def {ι : Type*} [DecidableEq ι]
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (X : ι → Matrix (Fin n) (Fin n) ℂ) :
    IsKMSInvONB ψ hψ S X =
      ((∀ i : ι, X i ∈ S) ∧
        (∀ i j : ι, kmsInvInner ψ hψ (X i) (X j) = if i = j then 1 else 0) ∧
        Submodule.span ℂ (Set.range X) = S) := by rfl

/-- Every subspace $S \subseteq M_n(\mathbb{C})$ admits a finite `kmsInvInner`-orthonormal basis
indexed by `Fin (numQuantumEdges S)` together with its Fourier expansion on $S$. -/
theorem exists_kmsInvOrthonormalBasis (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    ∃ X : Fin (numQuantumEdges S) → Matrix (Fin n) (Fin n) ℂ,
      IsKMSInvONB ψ hψ S X ∧
        ∀ Y ∈ S, ∑ i : Fin (numQuantumEdges S), kmsInvInner ψ hψ (X i) Y • X i = Y := by
  let φ := rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ))
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin n)) := S.map φ.toLinearMap
  have hdim : Module.finrank ℂ W = numQuantumEdges S := LinearEquiv.finrank_map_eq φ S
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hdim)
  let X : Fin (numQuantumEdges S) → Matrix (Fin n) (Fin n) ℂ := fun i ↦ φ.symm (b i).1
  have hf : ∀ Y : Matrix (Fin n) (Fin n) ℂ, (hY : Y ∈ S) →
      ∑ i : Fin (numQuantumEdges S), kmsInvInner ψ hψ (X i) Y • X i = Y := fun Y hY ↦ by
    have hrepr := congrArg (fun w : W ↦ φ.symm (W.subtype w))
      (b.sum_repr' ⟨φ Y, Submodule.mem_map_of_mem hY⟩)
    simp only [map_sum, map_smul, Submodule.coe_subtype, LinearEquiv.symm_apply_apply] at hrepr
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hrepr
    congr 1; rw [kmsInvInner_eq_inner_weight]
    simp only [X, φ, LinearEquiv.apply_symm_apply, Submodule.coe_inner]
  refine ⟨X, ⟨fun i ↦ ?_, fun i j ↦ ?_, ?_⟩, hf⟩
  · obtain ⟨Z, hZ, hφZ⟩ := (b i).2; simpa [X, ← hφZ] using hZ
  · rw [kmsInvInner_eq_inner_weight]
    simp only [X, φ, LinearEquiv.apply_symm_apply]; exact orthonormal_iff_ite.mp b.orthonormal i j
  · refine le_antisymm (Submodule.span_le.mpr ?_) fun Y hY ↦ ?_
    · rintro _ ⟨i, rfl⟩; obtain ⟨Z, hZ, hφZ⟩ := (b i).2; simpa [X, ← hφZ] using hZ
    · rw [← hf Y hY]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end KMSDefsAndProps

end KMSInnerProducts

/-! ### Explicit 1-1 correspondences $S \leftrightarrow A$ and $S \leftrightarrow P$ -/

section Correspondences

/-- Unital $\ast$-algebra isomorphism $M_n(\mathbb{C}) \otimes_{\mathbb{C}}
M_n(\mathbb{C})^{\mathrm{op}} \simeq_{\ast} M_{n \times n}(\mathbb{C})$ sending
$a \otimes b^{\mathrm{op}}$ to $((p, q), (r, s)) \mapsto a_{p, r} b_{s, q}$. -/
def tensorOpEquivMatrix (n : ℕ) :
    (Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) ≃⋆ₐ[ℂ]
      Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := by
  let fwdBilin : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ →ₗ[ℂ]
      Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    LinearMap.mk₂ ℂ
      (fun a bOp ↦ Matrix.of fun pq rs : Fin n × Fin n ↦ a pq.1 rs.1 * bOp.unop rs.2 pq.2)
      (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp [mul_assoc])
      (fun _ _ _ ↦ by ext; simp [mul_add]) (fun _ _ _ ↦ by ext; simp [mul_left_comm])
  let fwdLin := TensorProduct.lift fwdBilin
  let invLin : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
    { toFun := fun M ↦ ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        M (p, q) (r, s) •
          (Matrix.single p r (1 : ℂ) ⊗ₜ[ℂ] MulOpposite.op (Matrix.single s q (1 : ℂ)))
      map_add' := fun M N ↦ by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hfwd : ∀ (a b : Matrix (Fin n) (Fin n) ℂ) (p q r s : Fin n),
      fwdLin (a ⊗ₜ[ℂ] MulOpposite.op b) (p, q) (r, s) = a p r * b s q := fun _ _ _ _ _ _ ↦ rfl
  have hleft : Function.LeftInverse invLin fwdLin := fun u ↦ by
    suffices hlin : invLin.comp fwdLin = LinearMap.id from LinearMap.congr_fun hlin u
    apply TensorProduct.ext'; intro a bOp
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective bOp
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invLin, LinearMap.coe_mk, AddHom.coe_mk,
      hfwd]
    have hop_sum : MulOpposite.op (∑ s : Fin n, ∑ q : Fin n, Matrix.single s q (b s q)) =
        ∑ q : Fin n, ∑ s : Fin n, MulOpposite.op (Matrix.single s q (b s q)) := by
      rw [Finset.sum_comm]
      exact (map_sum (MulOpposite.opLinearEquiv ℂ) _ _).trans <|
        Finset.sum_congr rfl fun _ _ ↦ map_sum (MulOpposite.opLinearEquiv ℂ) _ _
    calc (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            (a p r * b s q) •
              (Matrix.single p r (1 : ℂ) ⊗ₜ[ℂ] MulOpposite.op (Matrix.single s q (1 : ℂ))))
        = ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ s : Fin n,
            Matrix.single p r (a p r) ⊗ₜ[ℂ] MulOpposite.op (Matrix.single s q (b s q)) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans <|
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun s _ ↦ ?_
          rw [mul_smul, TensorProduct.smul_tmul' (b s q), TensorProduct.smul_tmul (b s q),
            TensorProduct.smul_tmul' (a p r), ← MulOpposite.op_smul, smul_single_one,
            smul_single_one]
      _ = (∑ p : Fin n, ∑ r : Fin n, Matrix.single p r (a p r)) ⊗ₜ[ℂ]
            MulOpposite.op (∑ s : Fin n, ∑ q : Fin n, Matrix.single s q (b s q)) := by
          rw [hop_sum]; symm; rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [TensorProduct.tmul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ TensorProduct.tmul_sum _ _ _
      _ = a ⊗ₜ[ℂ] MulOpposite.op b := by
          rw [← Matrix.matrix_eq_sum_single a, ← Matrix.matrix_eq_sum_single b]
  have hright : Function.RightInverse invLin fwdLin := fun M ↦ by
    ext ⟨p', q'⟩ ⟨r', s'⟩
    simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Matrix.sum_apply,
      Matrix.smul_apply, hfwd, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single p' (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hp]) (by simp),
      Finset.sum_eq_single q' (fun q _ hq ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hq]) (by simp),
      Finset.sum_eq_single r' (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr]) (by simp),
      Finset.sum_eq_single s' (fun s _ hs ↦ by simp [hs]) (by simp)]
    simp
  refine
    { toFun := fwdLin, invFun := invLin, left_inv := hleft, right_inv := hright
      map_add' := fwdLin.map_add, map_smul' := fwdLin.map_smul
      map_mul' := fun u v ↦ ?_, map_star' := fun u ↦ ?_ }
  · refine u.inductionOn (fun a₁ bOp₁ ↦ ?_) fun x y hx hy ↦ by simp [add_mul, map_add, hx, hy]
    refine v.inductionOn (fun a₂ bOp₂ ↦ ?_) fun x y hx hy ↦ by simp [mul_add, map_add, hx, hy]
    obtain ⟨b₁, rfl⟩ := MulOpposite.op_surjective bOp₁
    obtain ⟨b₂, rfl⟩ := MulOpposite.op_surjective bOp₂
    ext ⟨p, q⟩ ⟨r, s⟩
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, hfwd, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · refine u.inductionOn (fun a bOp ↦ ?_) fun x y hx hy ↦ by simp [star_add, map_add, hx, hy]
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective bOp
    ext ⟨p, q⟩ ⟨r, s⟩
    rw [TensorProduct.star_tmul, ← MulOpposite.op_star, hfwd]
    simp only [star_eq_conjTranspose, conjTranspose_apply, hfwd, star_mul]
    exact mul_comm _ _

@[simp, grind =]
theorem tensorOpEquivMatrix_tmul_op {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) (p q r s : Fin n) :
    tensorOpEquivMatrix n (a ⊗ₜ[ℂ] MulOpposite.op b) (p, q) (r, s) = a p r * b s q := by rfl

private theorem symm_single_span {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X = ∑ q : Fin n, ∑ s : Fin n,
      (ρ ^ (1 / 2 : ℝ) * X * ρ ^ (1 / 2 : ℝ)) q s •
        (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q s (1 : ℂ) * ρ ^ (-(1 / 2 : ℝ))) := by
  let Y := ρ ^ (1 / 2 : ℝ) * X * ρ ^ (1 / 2 : ℝ)
  have hY : Y = ∑ q : Fin n, ∑ s : Fin n, Y q s • Matrix.single q s (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦
      (smul_single_one q s _).symm
  calc X = ρ ^ (-(1 / 2 : ℝ)) * Y * ρ ^ (-(1 / 2 : ℝ)) := by
        simp only [Y, Matrix.mul_assoc]
        rw [posDef_rpow_mul_rpow_neg hρ, mul_one, ← Matrix.mul_assoc,
          posDef_rpow_neg_mul_rpow hρ, one_mul]
    _ = ∑ q : Fin n, ∑ s : Fin n,
          Y q s • (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q s (1 : ℂ) * ρ ^ (-(1 / 2 : ℝ))) := by
        conv_lhs => rw [hY]
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private def submoduleEquivStarProjection (ι : Type*) [Fintype ι] :
    Submodule ℂ (EuclideanSpace ℂ ι) ≃
      {T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι // IsStarProjection T} where
  toFun W := ⟨W.starProjection,
    ⟨W.isIdempotentElem_starProjection,
      ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr W.inner_starProjection_left_eq_right).symm⟩⟩
  invFun T := LinearMap.range T.1.toLinearMap
  left_inv W := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ W.starProjection_apply_mem y,
      fun hx ↦ ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩⟩
  right_inv := fun ⟨T, hT⟩ ↦ by
    have hsymm : T.toLinearMap.IsSymmetricProjection :=
      ⟨LinearMap.ext fun y ↦
        congrArg (fun f : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦ f y)
          hT.isIdempotentElem.eq,
       fun u v ↦ by
        calc ⟪T u, v⟫_ℂ = ⟪u, ContinuousLinearMap.adjoint T v⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right T u v).symm
          _ = ⟪u, T v⟫_ℂ := by rw [show ContinuousLinearMap.adjoint T = T from hT.isSelfAdjoint]⟩
    obtain ⟨_, hTeq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsymm
    exact Subtype.ext (ContinuousLinearMap.coe_injective hTeq.symm)

section MatrixCorrespondences
variable {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)

/-- Linear isomorphism $\mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C})) \simeq_{\mathbb{C}}
M_{n \times n}(\mathbb{C})$ sending $A \mapsto ((p, q), (r, s) \mapsto
A(\rho^{-1/2} e_{q, s} \rho^{-1/2})_{p, r})$. -/
def adjToProjMatrix :
    (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℂ]
      Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ where
  toFun A := Matrix.of fun pq rs : Fin n × Fin n ↦
    A (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ)) * Matrix.single pq.2 rs.2 1 *
      densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))) pq.1 rs.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun M :=
    { toFun X := Matrix.of fun p r : Fin n ↦
        ∑ q : Fin n, ∑ s : Fin n,
          (densityMatrix ψ hψ ^ (1 / 2 : ℝ) * X * densityMatrix ψ hψ ^ (1 / 2 : ℝ)) q s *
            M (p, q) (r, s)
      map_add' X Y := by ext p r; simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' c X := by ext p r; simp [mul_assoc, Finset.mul_sum] }
  left_inv A := by
    have hρ : (densityMatrix ψ hψ).PosDef := densityMatrix_posDef ψ hψ
    refine LinearMap.ext fun X ↦ ?_
    ext p r; conv_rhs => rw [symm_single_span hρ X]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, map_sum, map_smul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  right_inv M := by
    let ρ := densityMatrix ψ hψ
    have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
    ext ⟨p, q₀⟩ ⟨r, s₀⟩
    have hmid : ρ ^ (1 / 2 : ℝ) *
        (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q₀ s₀ (1 : ℂ) * ρ ^ (-(1 / 2 : ℝ))) *
        ρ ^ (1 / 2 : ℝ) = Matrix.single q₀ s₀ (1 : ℂ) := by
      calc ρ ^ (1 / 2 : ℝ) *
              (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q₀ s₀ (1 : ℂ) * ρ ^ (-(1 / 2 : ℝ))) *
              ρ ^ (1 / 2 : ℝ)
          = (ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))) * Matrix.single q₀ s₀ (1 : ℂ) *
              (ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.single q₀ s₀ (1 : ℂ) := by
            rw [posDef_rpow_mul_rpow_neg hρ, posDef_rpow_neg_mul_rpow hρ, one_mul, mul_one]
    change (∑ q : Fin n, ∑ s : Fin n,
      (ρ ^ (1 / 2 : ℝ) *
        (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q₀ s₀ (1 : ℂ) * ρ ^ (-(1 / 2 : ℝ))) *
        ρ ^ (1 / 2 : ℝ)) q s * M (p, q) (r, s)) = M (p, q₀) (r, s₀)
    rw [hmid]
    simp only [Matrix.single_apply]
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hq.symm])
      (by simp), Finset.sum_eq_single s₀ (fun s _ hs ↦ by simp [hs.symm]) (by simp)]
    simp

@[simp, grind =]
theorem adjToProjMatrix_apply
    (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (p q r s : Fin n) :
    adjToProjMatrix ψ hψ A (p, q) (r, s) =
      A (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ)) * Matrix.single q s 1 *
        densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))) p r := by rfl

private theorem comul_symm_single (q s : Fin n) :
    let b := fun i j : Fin n ↦
      densityMatrix ψ hψ ^ (-(1 / 2 : ℝ)) * Matrix.single i j (1 : ℂ) *
        densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))
    comul ψ hψ (b q s) = ∑ k : Fin n, b q k ⊗ₜ[ℂ] b k s := by
  intro b
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  have hgns : ∀ (i j : Fin n) (Z : Matrix (Fin n) (Fin n) ℂ),
      gnsInner ψ (b i j) Z = (ρ ^ (-(1 / 2 : ℝ)) * Z * ρ ^ (1 / 2 : ℝ)) i j := fun i j Z ↦ by
    have hstar : star (b i j) = b j i := by
      change star (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single i j 1 * ρ ^ (-(1 / 2 : ℝ))) =
        ρ ^ (-(1 / 2 : ℝ)) * Matrix.single j i 1 * ρ ^ (-(1 / 2 : ℝ))
      rw [star_mul, star_mul, posDef_star_rpow hρ]
      simp [star_eq_conjTranspose, Matrix.mul_assoc]
    have hρmul : ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 / 2 : ℝ) := by
      calc ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by rw [posDef_rpow_one hρ]
        _ = ρ ^ (1 / 2 : ℝ) := by rw [posDef_rpow_mul_rpow hρ]; norm_num
    rw [gnsInner_def, ← trace_densityMatrix_mul ψ hψ, hstar]
    have h1 : ρ * (b j i * Z) =
        ρ ^ (1 / 2 : ℝ) * (Matrix.single j i 1 * (ρ ^ (-(1 / 2 : ℝ)) * Z)) := by
      calc ρ * (b j i * Z)
          = (ρ * ρ ^ (-(1 / 2 : ℝ))) * Matrix.single j i 1 * (ρ ^ (-(1 / 2 : ℝ)) * Z) := by
            simp only [b, ρ, Matrix.mul_assoc]
        _ = ρ ^ (1 / 2 : ℝ) * (Matrix.single j i 1 * (ρ ^ (-(1 / 2 : ℝ)) * Z)) := by
            rw [hρmul, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (ρ ^ (1 / 2 : ℝ)), show
      Matrix.single j i 1 * (ρ ^ (-(1 / 2 : ℝ)) * Z) * ρ ^ (1 / 2 : ℝ) =
      Matrix.single j i 1 * (ρ ^ (-(1 / 2 : ℝ)) * Z * ρ ^ (1 / 2 : ℝ)) by
      simp only [Matrix.mul_assoc]]
    exact trace_single_mul_one _ j i
  rw [comul_apply_eq_iff hψ]; intro B C
  have hsum : ∀ (u : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ),
      gnsInnerTensor ψ (∑ k : Fin n, b q k ⊗ₜ[ℂ] b k s) u =
        ∑ k : Fin n, gnsInnerTensor ψ (b q k ⊗ₜ[ℂ] b k s) u := fun u ↦ by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]; simp_rw [gnsInnerTensor_tmul, hgns]
  have hmul : (ρ ^ (-(1 / 2 : ℝ)) * B * ρ ^ (1 / 2 : ℝ)) *
      (ρ ^ (-(1 / 2 : ℝ)) * C * ρ ^ (1 / 2 : ℝ)) =
      ρ ^ (-(1 / 2 : ℝ)) * (B * C) * ρ ^ (1 / 2 : ℝ) := by
    calc (ρ ^ (-(1 / 2 : ℝ)) * B * ρ ^ (1 / 2 : ℝ)) *
            (ρ ^ (-(1 / 2 : ℝ)) * C * ρ ^ (1 / 2 : ℝ))
        = ρ ^ (-(1 / 2 : ℝ)) * B * (ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))) * C *
            ρ ^ (1 / 2 : ℝ) := by simp only [Matrix.mul_assoc]
      _ = ρ ^ (-(1 / 2 : ℝ)) * (B * C) * ρ ^ (1 / 2 : ℝ) := by
          rw [posDef_rpow_mul_rpow_neg hρ, mul_one]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_apply, hmul]

private theorem isQuantumAdjMatrix_iff_isStarProjection_adjToProjMatrix
    (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsQuantumAdjMatrix ψ hψ A ↔ IsStarProjection (adjToProjMatrix ψ hψ A) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  let b : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun q s ↦
    ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q s (1 : ℂ) * ρ ^ (-(1 / 2 : ℝ))
  have hb_star : ∀ q s : Fin n, star (b q s) = b s q := fun q s ↦ by
    change star (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q s 1 * ρ ^ (-(1 / 2 : ℝ))) = _
    rw [star_mul, star_mul, posDef_star_rpow hρ]
    simp [b, star_eq_conjTranspose, Matrix.mul_assoc]
  have h_star : (∀ x, A (star x) = star (A x)) ↔
      star (adjToProjMatrix ψ hψ A) = adjToProjMatrix ψ hψ A := by
    constructor
    · intro hstar; ext ⟨p, q⟩ ⟨r, s⟩
      have h1 : A (b q s) = star (A (b s q)) := by rw [← hb_star s q, hstar]
      simpa [adjToProjMatrix, b, ρ, star_eq_conjTranspose] using
        (congrFun (congrFun h1 p) r).symm
    · intro hMstar X
      have hM_entry : ∀ q s : Fin n, A (b q s) = star (A (b s q)) := fun q s ↦ by
        ext p r
        simpa [adjToProjMatrix, b, ρ, star_eq_conjTranspose] using
          (congrFun (congrFun hMstar (p, q)) (r, s)).symm
      conv_lhs => rw [symm_single_span hρ (star X)]
      conv_rhs => rw [symm_single_span hρ X]
      simp only [map_sum, map_smul, star_sum, star_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hY : (ρ ^ (1 / 2 : ℝ) * star X * ρ ^ (1 / 2 : ℝ)) q s =
          star ((ρ ^ (1 / 2 : ℝ) * X * ρ ^ (1 / 2 : ℝ)) s q) := by
        have hst : ρ ^ (1 / 2 : ℝ) * star X * ρ ^ (1 / 2 : ℝ) =
            star (ρ ^ (1 / 2 : ℝ) * X * ρ ^ (1 / 2 : ℝ)) := by
          rw [star_mul, star_mul, posDef_star_rpow hρ, Matrix.mul_assoc]
        exact congrFun (congrFun hst q) s
      rw [hY]; exact congrArg (_ • ·) (hM_entry q s)
  have h_idem : (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
        ((TensorProduct.map A A).comp (comul ψ hψ)) = A ↔
      adjToProjMatrix ψ hψ A * adjToProjMatrix ψ hψ A = adjToProjMatrix ψ hψ A := by
    constructor
    · intro hidem; ext ⟨p, q⟩ ⟨r, s⟩
      have hval := congrFun (congrFun (LinearMap.congr_fun hidem (b q s)) p) r
      rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_symm_single ψ hψ q s, map_sum,
        map_sum] at hval
      simp only [TensorProduct.map_tmul, mulLinearMap_tmul, Matrix.sum_apply, Matrix.mul_apply]
        at hval
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm.trans hval
    · intro hMidem; refine LinearMap.ext fun X ↦ ?_
      conv_lhs => rw [symm_single_span hρ X]
      conv_rhs => rw [symm_single_span hρ X]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_symm_single ψ hψ q s, map_sum, map_sum]
      ext p r
      simp only [TensorProduct.map_tmul, mulLinearMap_tmul, Matrix.sum_apply, Matrix.mul_apply]
      have hval := congrFun (congrFun hMidem (p, q)) (r, s)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hval
      exact Finset.sum_comm.trans hval
  rw [IsQuantumAdjMatrix, isStarProjection_iff', h_star, h_idem, and_comm]

/-- Projection matrix $M_S \in M_{n \times n}(\mathbb{C})$ representing the orthogonal projection
onto $\rho^{-1/4} S \rho^{-1/4}$. -/
def edgeSpaceProjMatrix (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  (matrixToCLMStarAlgEquiv (Fin n × Fin n)).symm
    (S.map (rpowWeightToEuclidean (densityMatrix_posDef ψ hψ)
      (-(1 / 4 : ℝ))).toLinearMap).starProjection

private def submoduleEquivProjMatrix :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ≃
      {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ // IsStarProjection M} :=
  let φ := rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ))
  let eCLM := matrixToCLMStarAlgEquiv (Fin n × Fin n)
  ((Submodule.orderIsoMapComap φ).toEquiv.trans (submoduleEquivStarProjection _)).trans
    { toFun := fun ⟨T, hT⟩ ↦ ⟨eCLM.symm T, hT.map eCLM.symm⟩
      invFun := fun ⟨M, hM⟩ ↦ ⟨eCLM M, hM.map eCLM⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (StarAlgEquiv.apply_symm_apply _ T)
      right_inv := fun ⟨M, _⟩ ↦ Subtype.ext (StarAlgEquiv.symm_apply_apply _ M) }

/-- For every subspace $S \subseteq M_n(\mathbb{C})$, `edgeSpaceProjMatrix ψ hψ S` is a
self-adjoint idempotent matrix. -/
theorem isStarProjection_edgeSpaceProjMatrix (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsStarProjection (edgeSpaceProjMatrix ψ hψ S) :=
  (submoduleEquivProjMatrix ψ hψ S).2

/-- Fixed-point characterization of `edgeSpaceProjMatrix`: a weighted vector
$((p, q) \mapsto (\rho^{-1/4} X \rho^{-1/4})_{p, q})$ is fixed by `edgeSpaceProjMatrix ψ hψ S` if
and only if $X \in S$. -/
theorem mulVec_edgeSpaceProjMatrix_eq_self_iff (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (edgeSpaceProjMatrix ψ hψ S).mulVec
        (fun pq : Fin n × Fin n ↦
          (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X *
            densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) pq.1 pq.2) =
      (fun pq : Fin n × Fin n ↦
        (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X *
          densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) pq.1 pq.2) ↔ X ∈ S := by
  let φ := rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ))
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin n)) := S.map φ.toLinearMap
  have hCLM : matrixToCLMStarAlgEquiv (Fin n × Fin n) (edgeSpaceProjMatrix ψ hψ S) =
      W.starProjection := StarAlgEquiv.apply_symm_apply _ _
  have hvec : ((edgeSpaceProjMatrix ψ hψ S).mulVec (φ X).ofLp = (φ X).ofLp) ↔
      W.starProjection (φ X) = φ X := by
    rw [← hCLM]; exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩
  exact hvec.trans <| Submodule.starProjection_eq_self_iff.trans
    ⟨fun ⟨Y, hY, hφ⟩ ↦ φ.injective hφ ▸ hY, fun hX ↦ ⟨X, hX, rfl⟩⟩

private theorem edgeSpaceProjMatrix_apply_of_isKMSInvONB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ}
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hONB : IsKMSInvONB ψ hψ S X) (p q r s : Fin n) :
    edgeSpaceProjMatrix ψ hψ S (p, q) (r, s) =
      ∑ i : ι,
        (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i * densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) p q *
          star ((densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i *
            densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) r s) := by
  let φ := rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ))
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin n)) := S.map φ.toLinearMap
  let u : ι → EuclideanSpace ℂ (Fin n × Fin n) := fun i ↦ φ (X i)
  have hu_mem : ∀ i : ι, u i ∈ W := fun i ↦ Submodule.mem_map_of_mem (hONB.1 i)
  have hu_orth : ∀ i j : ι, ⟪u i, u j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    rw [← kmsInvInner_eq_inner_weight]; exact hONB.2.1 i j
  have hu_span : Submodule.span ℂ (Set.range u) = W := by
    change Submodule.span ℂ (Set.range (φ.toLinearMap ∘ X)) = S.map φ.toLinearMap
    rw [Set.range_comp, ← Submodule.map_span, hONB.2.2]
  have hproj : ∀ w : EuclideanSpace ℂ (Fin n × Fin n),
      W.starProjection w = ∑ i : ι, ⟪u i, w⟫_ℂ • u i := fun w ↦ by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (hu_mem i)) ?_
    rw [← hu_span]; intro z hz
    refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_right _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
    obtain ⟨j, rfl⟩ := hy; rw [inner_sub_left, sum_inner]
    have hsum : ∑ i : ι, ⟪⟪u i, w⟫_ℂ • u i, u j⟫_ℂ = ⟪w, u j⟫_ℂ := by
      simp_rw [inner_smul_left, inner_conj_symm, hu_orth]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
      simp only [ite_true, mul_one]
    rw [hsum, sub_self]
  let ers : EuclideanSpace ℂ (Fin n × Fin n) := EuclideanSpace.single (r, s) 1
  have hM : (W.starProjection ers).ofLp (p, q) = edgeSpaceProjMatrix ψ hψ S (p, q) (r, s) := by
    have h1 := StarAlgEquiv.apply_symm_apply (matrixToCLMStarAlgEquiv (Fin n × Fin n))
      W.starProjection
    have h2 : ((edgeSpaceProjMatrix ψ hψ S).toEuclideanLin ers).ofLp (p, q) =
        (W.starProjection ers).ofLp (p, q) :=
      congrArg (fun T : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ]
        EuclideanSpace ℂ (Fin n × Fin n) ↦ (T ers).ofLp (p, q)) h1
    rw [← h2]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ers, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hM, hproj ers]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner_ers : ⟪u i, ers⟫_ℂ = star ((u i).ofLp (r, s)) := by
    rw [PiLp.inner_apply]
    simp only [ers, PiLp.ofLp_single, Pi.single_apply, RCLike.inner_apply, ← Complex.star_def,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hinner_ers, mul_comm]; rfl

/-- Quantum adjacency matrix $A_S : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ canonically associated to
a quantum edge space $S \subseteq M_n(\mathbb{C})$. -/
def edgeSpaceToAdjMatrix (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (adjToProjMatrix ψ hψ).symm (edgeSpaceProjMatrix ψ hψ S)
theorem edgeSpaceToAdjMatrix_def (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    edgeSpaceToAdjMatrix ψ hψ S =
      (adjToProjMatrix ψ hψ).symm (edgeSpaceProjMatrix ψ hψ S) := by rfl

/-- Explicit Kraus-like representation $A_S(x) = \sum_i \rho^{-1/4} X_i \rho^{1/4} x \rho^{1/4}
X_i^\ast \rho^{-1/4}$ for any `kmsInvInner`-orthonormal basis $(X_i)$ of $S$, showing independence
of the choice of orthonormal basis. -/
theorem edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ}
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hONB : IsKMSInvONB ψ hψ S X) (x : Matrix (Fin n) (Fin n) ℂ) :
    edgeSpaceToAdjMatrix ψ hψ S x =
      ∑ i : ι,
        (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i * densityMatrix ψ hψ ^ (1 / 4 : ℝ)) * x *
          (densityMatrix ψ hψ ^ (1 / 4 : ℝ) * star (X i) *
            densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  let rhs : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun y := ∑ i : ι, (ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) * y *
        (ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (-(1 / 4 : ℝ)))
      map_add' _ _ := by simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.smul_sum] }
  suffices heq : edgeSpaceToAdjMatrix ψ hψ S = rhs from LinearMap.congr_fun heq x
  apply (adjToProjMatrix ψ hψ).injective
  rw [edgeSpaceToAdjMatrix, LinearEquiv.apply_symm_apply]; ext ⟨p, q⟩ ⟨r, s⟩
  rw [edgeSpaceProjMatrix_apply_of_isKMSInvONB hONB p q r s, adjToProjMatrix_apply]
  simp only [rhs, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, ρ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let U := ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (-(1 / 4 : ℝ))
  have hq1 : ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (-(1 / 4 : ℝ)) := by
    rw [posDef_rpow_mul_rpow hρ]; norm_num
  have hq2 : ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 / 4 : ℝ) = ρ ^ (-(1 / 4 : ℝ)) := by
    rw [posDef_rpow_mul_rpow hρ]; norm_num
  have hstarU : star U = ρ ^ (-(1 / 4 : ℝ)) * star (X i) * ρ ^ (-(1 / 4 : ℝ)) := by
    rw [show U = ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (-(1 / 4 : ℝ)) from rfl, star_mul, star_mul,
      posDef_star_rpow hρ, Matrix.mul_assoc]
  have hterm : (ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) *
      (ρ ^ (-(1 / 2 : ℝ)) * Matrix.single q s 1 * ρ ^ (-(1 / 2 : ℝ))) *
      (ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (-(1 / 4 : ℝ))) = U * Matrix.single q s 1 * star U := by
    calc _ = (ρ ^ (-(1 / 4 : ℝ)) * X i * (ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 2 : ℝ)))) *
            Matrix.single q s 1 *
            ((ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 / 4 : ℝ)) * star (X i) * ρ ^ (-(1 / 4 : ℝ))) := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.single q s 1 * star U := by rw [hq1, hq2, ← hstarU]
  rw [hterm, mul_single_mul_apply]; exact congrArg (U p q * ·) rfl

/-- For every subspace $S \subseteq M_n(\mathbb{C})$, `edgeSpaceToAdjMatrix ψ hψ S` is a quantum
adjacency matrix. -/
theorem isQuantumAdjMatrix_edgeSpaceToAdjMatrix (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsQuantumAdjMatrix ψ hψ (edgeSpaceToAdjMatrix ψ hψ S) := by
  rw [isQuantumAdjMatrix_iff_isStarProjection_adjToProjMatrix, edgeSpaceToAdjMatrix,
    LinearEquiv.apply_symm_apply]
  exact isStarProjection_edgeSpaceProjMatrix ψ hψ S

/-- Injectivity of `edgeSpaceToAdjMatrix` on subspaces of $M_n(\mathbb{C})$. -/
theorem edgeSpaceToAdjMatrix_injective : Function.Injective (edgeSpaceToAdjMatrix ψ hψ) :=
  fun _ _ h ↦ (submoduleEquivProjMatrix ψ hψ).injective
    (Subtype.ext ((adjToProjMatrix ψ hψ).symm.injective h))

/-- Quantum edge projection $P_S \in M_n(\mathbb{C}) \otimes_{\mathbb{C}}
M_n(\mathbb{C})^{\mathrm{op}}$ canonically associated to a quantum edge space
$S \subseteq M_n(\mathbb{C})$. -/
def edgeSpaceToEdgeProj (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
  (tensorOpEquivMatrix n).symm (edgeSpaceProjMatrix ψ hψ S)
theorem edgeSpaceToEdgeProj_def (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    edgeSpaceToEdgeProj ψ hψ S =
      (tensorOpEquivMatrix n).symm (edgeSpaceProjMatrix ψ hψ S) := by rfl

/-- Explicit expansion $P_S = \sum_{i, k, l} (\rho^{-1/4} X_i e_{kl} \rho^{-1/4}) \otimes
(\rho^{-1/4} X_i^\ast e_{lk} \rho^{-1/4})^{\mathrm{op}}$ for any `kmsInvInner`-orthonormal basis
$(X_i)$ of $S$, showing independence of the choice of orthonormal basis. -/
theorem edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ}
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hONB : IsKMSInvONB ψ hψ S X) :
    edgeSpaceToEdgeProj ψ hψ S =
      ∑ i : ι, ∑ k : Fin n, ∑ l : Fin n,
        (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i * Matrix.single k l 1 *
            densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) ⊗ₜ[ℂ]
          MulOpposite.op
            (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * star (X i) * Matrix.single l k 1 *
              densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))) := by
  let C := densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))
  have hCstar : star C = C := posDef_star_rpow (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ))
  refine (tensorOpEquivMatrix n).injective ?_
  change tensorOpEquivMatrix n (edgeSpaceToEdgeProj ψ hψ S) = tensorOpEquivMatrix n _
  rw [edgeSpaceToEdgeProj, StarAlgEquiv.apply_symm_apply]; ext ⟨p, q⟩ ⟨r, s⟩
  rw [edgeSpaceProjMatrix_apply_of_isKMSInvONB hONB p q r s]
  simp only [map_sum, Matrix.sum_apply, tensorOpEquivMatrix_tmul_op]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_single_mul_apply]
  calc (C * X i * C) p q * star ((C * X i * C) r s)
      = (C * X i * C) p q * (C * star (X i) * C) s r := by
        congr 1
        have hst : C * star (X i) * C = star (C * X i * C) := by
          rw [star_mul, star_mul, hCstar, Matrix.mul_assoc]
        simpa [star_eq_conjTranspose] using (congrFun (congrFun hst s) r).symm
    _ = (∑ k : Fin n, (C * X i) p k * C k q) * (∑ l : Fin n, (C * star (X i)) s l * C l r) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
    _ = ∑ k : Fin n, ∑ l : Fin n,
          ((C * X i) p k * C l r) * ((C * star (X i)) s l * C k q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- For every subspace $S \subseteq M_n(\mathbb{C})$, `edgeSpaceToEdgeProj ψ hψ S` is a quantum
edge projection. -/
theorem isQuantumEdgeProj_edgeSpaceToEdgeProj (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsQuantumEdgeProj (Matrix (Fin n) (Fin n) ℂ) (edgeSpaceToEdgeProj ψ hψ S) :=
  (isStarProjection_edgeSpaceProjMatrix ψ hψ S).map (tensorOpEquivMatrix n).symm

/-- Injectivity of `edgeSpaceToEdgeProj` on subspaces of $M_n(\mathbb{C})$. -/
theorem edgeSpaceToEdgeProj_injective : Function.Injective (edgeSpaceToEdgeProj ψ hψ) :=
  fun _ _ h ↦ (submoduleEquivProjMatrix ψ hψ).injective
    (Subtype.ext ((tensorOpEquivMatrix n).symm.injective h))

/-- Compatibility of `edgeSpaceToAdjMatrix` and `edgeSpaceToEdgeProj` at matrix entries:
$A_S(\rho^{-1/2} e_{q, s} \rho^{-1/2})_{p, r} = \theta(P_S)_{(p, q), (r, s)}$. -/
theorem edgeSpaceToAdjMatrix_symm_single_eq_tensorOpEquivMatrix
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (p q r s : Fin n) :
    edgeSpaceToAdjMatrix ψ hψ S
        (densityMatrix ψ hψ ^ (-(1 / 2 : ℝ)) * Matrix.single q s 1 *
          densityMatrix ψ hψ ^ (-(1 / 2 : ℝ))) p r =
      tensorOpEquivMatrix n (edgeSpaceToEdgeProj ψ hψ S) (p, q) (r, s) := by
  have h1 : adjToProjMatrix ψ hψ (edgeSpaceToAdjMatrix ψ hψ S) =
      tensorOpEquivMatrix n (edgeSpaceToEdgeProj ψ hψ S) := by
    rw [edgeSpaceToAdjMatrix, LinearEquiv.apply_symm_apply, edgeSpaceToEdgeProj,
      StarAlgEquiv.apply_symm_apply]
  exact congrFun (congrFun h1 (p, q)) (r, s)
end MatrixCorrespondences

/-- Canonical 1-1 correspondence between quantum edge spaces $S \subseteq M_n(\mathbb{C})$ and
quantum adjacency matrices $A : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ on a matrix quantum set
$(M_n(\mathbb{C}), \psi)$. -/
def edgeSpaceEquivAdjMatrix {n : ℕ} {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ}
    (hQ : IsQuantumSet ψ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ≃
      {A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ //
        IsQuantumAdjMatrix ψ hQ.isFaithfulPosFunctional A} :=
  let hψ := hQ.isFaithfulPosFunctional
  (submoduleEquivProjMatrix ψ hψ).trans
    { toFun := fun ⟨M, hM⟩ ↦ ⟨(adjToProjMatrix ψ hψ).symm M, by
        rwa [isQuantumAdjMatrix_iff_isStarProjection_adjToProjMatrix,
          LinearEquiv.apply_symm_apply]⟩
      invFun := fun ⟨A, hA⟩ ↦ ⟨adjToProjMatrix ψ hψ A,
        (isQuantumAdjMatrix_iff_isStarProjection_adjToProjMatrix ψ hψ A).mp hA⟩
      left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ M)
      right_inv := fun ⟨A, _⟩ ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ A) }
@[simp, grind =] theorem edgeSpaceEquivAdjMatrix_apply_val {n : ℕ}
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} (hQ : IsQuantumSet ψ)
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    (edgeSpaceEquivAdjMatrix hQ S).1 =
      edgeSpaceToAdjMatrix ψ hQ.isFaithfulPosFunctional S := by rfl

/-- Canonical 1-1 correspondence between quantum edge spaces $S \subseteq M_n(\mathbb{C})$ and
quantum edge projections $P \in M_n(\mathbb{C}) \otimes_{\mathbb{C}} M_n(\mathbb{C})^{\mathrm{op}}$
on a matrix quantum set $(M_n(\mathbb{C}), \psi)$. -/
def edgeSpaceEquivEdgeProj {n : ℕ} {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ}
    (hQ : IsQuantumSet ψ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) ≃
      {P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ //
        IsQuantumEdgeProj (Matrix (Fin n) (Fin n) ℂ) P} :=
  (submoduleEquivProjMatrix ψ hQ.isFaithfulPosFunctional).trans
    { toFun := fun ⟨M, hM⟩ ↦ ⟨(tensorOpEquivMatrix n).symm M, hM.map (tensorOpEquivMatrix n).symm⟩
      invFun := fun ⟨P, hP⟩ ↦ ⟨tensorOpEquivMatrix n P, hP.map (tensorOpEquivMatrix n)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (StarAlgEquiv.apply_symm_apply _ _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (StarAlgEquiv.symm_apply_apply _ _) }
@[simp, grind =] theorem edgeSpaceEquivEdgeProj_apply_val {n : ℕ}
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} (hQ : IsQuantumSet ψ)
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    (edgeSpaceEquivEdgeProj hQ S).1 =
      edgeSpaceToEdgeProj ψ hQ.isFaithfulPosFunctional S := by rfl
end Correspondences

/-! ### Row-major vectorization and Kronecker representation of $A_S$ -/

section KroneckerRepresentation

/-- Row-major vectorization isomorphism $\mathrm{vec} : M_n(\mathbb{C}) \simeq_{\mathbb{C}}
\mathbb{C}^{n^2}$ sending entry $(i, j)$ to index `finProdFinEquiv (i, j)`. -/
def vecEquiv (n : ℕ) : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] (Fin (n * n) → ℂ) where
  toFun X idx := X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv X := by
    ext i j; exact congrArg (Function.uncurry X) (finProdFinEquiv.symm_apply_apply (i, j))
  right_inv v := by ext idx; exact congrArg v (finProdFinEquiv.apply_symm_apply idx)
theorem vecEquiv_def (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (idx : Fin (n * n)) :
    vecEquiv n X idx = X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl
@[simp, grind =] theorem vecEquiv_apply_finProdFinEquiv (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : vecEquiv n X (finProdFinEquiv (i, j)) = X i j :=
  congrArg (Function.uncurry X) (finProdFinEquiv.symm_apply_apply (i, j))
@[simp, grind =] theorem vecEquiv_symm_apply (n : ℕ) (v : Fin (n * n) → ℂ) (i j : Fin n) :
    (vecEquiv n).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Kronecker product identity $\mathrm{vec}(R X S) = (R \otimes S^t) \mathrm{vec}(X)$. -/
theorem vecEquiv_mul_mul {n : ℕ} (R X S : Matrix (Fin n) (Fin n) ℂ) :
    vecEquiv n (R * X * S) =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) R S.transpose)).mulVec (vecEquiv n X) := by
  ext idx; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [vecEquiv_apply_finProdFinEquiv, Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  calc (R * X * S) i j
      = ∑ l : Fin n, (∑ k : Fin n, R i k * X k l) * S l j := by simp only [Matrix.mul_apply]
    _ = ∑ l : Fin n, ∑ k : Fin n, R i k * X k l * S l j :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_mul _ _ _
    _ = ∑ k : Fin n, ∑ l : Fin n,
          (Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.kroneckerMap (· * ·) R S.transpose))
            (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) *
          vecEquiv n X (finProdFinEquiv (k, l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply, Matrix.transpose_apply, vecEquiv_apply_finProdFinEquiv]
        ring

/-- Algebra isomorphism identifying linear endomorphisms of $M_n(\mathbb{C})$ with $n^2 \times n^2$
matrices via `vecEquiv n`. -/
def endToKroneckerAlgEquiv (n : ℕ) :
    (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) ≃ₐ[ℂ]
      Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
  (AlgEquiv.ofLinearEquiv (LinearEquiv.arrowCongr (vecEquiv n) (vecEquiv n))
    (by ext; simp) (fun _ _ ↦ by ext; simp [LinearEquiv.arrowCongr])).trans
    LinearMap.toMatrixAlgEquiv'
@[simp, grind =] theorem mulVec_endToKroneckerAlgEquiv {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (endToKroneckerAlgEquiv n f).mulVec (vecEquiv n X) = vecEquiv n (f X) := by
  let g := (vecEquiv n).toLinearMap ∘ₗ f ∘ₗ (vecEquiv n).symm.toLinearMap
  have hg : (LinearMap.toMatrix' g).mulVec (vecEquiv n X) = g (vecEquiv n X) :=
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' g) (vecEquiv n X)
  exact hg.trans (by simp [g])

/-- Matrix representation of $X \mapsto R X S$ in `vecEquiv n` equals $R \otimes S^t$. -/
theorem endToKroneckerAlgEquiv_mulLeftRight {n : ℕ} (R S : Matrix (Fin n) (Fin n) ℂ) :
    endToKroneckerAlgEquiv n
        { toFun := fun X ↦ R * X * S
          map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
          map_smul' := fun _ _ ↦ by simp } =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) R S.transpose) := by
  apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ ?_
  obtain ⟨X, rfl⟩ := (vecEquiv n).surjective v
  simp only [Matrix.toLin'_apply, mulVec_endToKroneckerAlgEquiv]
  exact vecEquiv_mul_mul R X S

section AdjKronecker
variable {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)

/-- The $n^2 \times n^2$ Kronecker matrix representation of `edgeSpaceToAdjMatrix ψ hψ S` with
respect to `vecEquiv n`. -/
def adjKroneckerMatrix (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
  endToKroneckerAlgEquiv n (edgeSpaceToAdjMatrix ψ hψ S)
theorem adjKroneckerMatrix_def (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    adjKroneckerMatrix ψ hψ S = endToKroneckerAlgEquiv n (edgeSpaceToAdjMatrix ψ hψ S) := by rfl
@[simp, grind =] theorem adjKroneckerMatrix_mulVec_vecEquiv
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (X : Matrix (Fin n) (Fin n) ℂ) :
    (adjKroneckerMatrix ψ hψ S).mulVec (vecEquiv n X) =
      vecEquiv n (edgeSpaceToAdjMatrix ψ hψ S X) :=
  mulVec_endToKroneckerAlgEquiv (edgeSpaceToAdjMatrix ψ hψ S) X

/-- Kronecker product formula $A = \sum_i (\rho^{-1/4} X_i \rho^{1/4}) \otimes
(\rho^{1/4} X_i^\ast \rho^{-1/4})^t$ for any `kmsInvInner`-orthonormal basis $(X_i)$ of $S$. -/
theorem adjKroneckerMatrix_eq_sum_transpose_of_isKMSInvONB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ}
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hONB : IsKMSInvONB ψ hψ S X) :
    adjKroneckerMatrix ψ hψ S =
      ∑ i : ι, Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·)
          (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i * densityMatrix ψ hψ ^ (1 / 4 : ℝ))
          ((densityMatrix ψ hψ ^ (1 / 4 : ℝ) * star (X i) *
            densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))).transpose)) := by
  let c₁ := densityMatrix ψ hψ ^ (-(1 / 4 : ℝ))
  let c₂ := densityMatrix ψ hψ ^ (1 / 4 : ℝ)
  let term : ι → (Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) := fun i ↦
    { toFun := fun x ↦ (c₁ * X i * c₂) * x * (c₂ * star (X i) * c₁)
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp }
  have hsum : edgeSpaceToAdjMatrix ψ hψ S = ∑ i : ι, term i := LinearMap.ext fun x ↦ by
    rw [edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB x, LinearMap.sum_apply]; rfl
  rw [adjKroneckerMatrix, hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ endToKroneckerAlgEquiv_mulLeftRight _ _

/-- Conjugate Kronecker product formula $A = \sum_i (\rho^{-1/4} X_i \rho^{1/4}) \otimes
\overline{(\rho^{-1/4} X_i \rho^{1/4})}$ for any `kmsInvInner`-orthonormal basis $(X_i)$ of $S$. -/
theorem adjKroneckerMatrix_eq_sum_map_star_of_isKMSInvONB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ}
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hONB : IsKMSInvONB ψ hψ S X) :
    adjKroneckerMatrix ψ hψ S =
      ∑ i : ι, Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·)
          (densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i * densityMatrix ψ hψ ^ (1 / 4 : ℝ))
          ((densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i *
            densityMatrix ψ hψ ^ (1 / 4 : ℝ)).map star)) := by
  rw [adjKroneckerMatrix_eq_sum_transpose_of_isKMSInvONB hONB]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hρ := densityMatrix_posDef ψ hψ
  let V := densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) * X i * densityMatrix ψ hψ ^ (1 / 4 : ℝ)
  have h1 : densityMatrix ψ hψ ^ (1 / 4 : ℝ) * star (X i) * densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) =
      star V := by
    rw [show V = _ from rfl, star_mul, star_mul, posDef_star_rpow hρ, posDef_star_rpow hρ,
      Matrix.mul_assoc]
  rw [h1]; rfl

/-- Spectrum preservation between `edgeSpaceToAdjMatrix ψ hψ S` and its $n^2 \times n^2$ Kronecker
matrix `adjKroneckerMatrix ψ hψ S`. -/
theorem spectrum_edgeSpaceToAdjMatrix_eq (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    spectrum ℂ (edgeSpaceToAdjMatrix ψ hψ S) = spectrum ℂ (adjKroneckerMatrix ψ hψ S) :=
  (AlgEquiv.spectrum_eq (endToKroneckerAlgEquiv n) (edgeSpaceToAdjMatrix ψ hψ S)).symm
end AdjKronecker
end KroneckerRepresentation

/-! ### Empty, trivial, and complete quantum graphs on $M_n(\mathbb{C})$ -/

section Examples
variable {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)

/-- Empty quantum edge space $S = \{0\} \subseteq M_n(\mathbb{C})$. -/
def emptyEdgeSpace (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := ⊥
theorem emptyEdgeSpace_def (n : ℕ) : emptyEdgeSpace n = ⊥ := by rfl
/-- The empty quantum graph has $0$ quantum edges. -/
@[simp, grind =] theorem numQuantumEdges_emptyEdgeSpace (n : ℕ) :
    numQuantumEdges (emptyEdgeSpace n) = 0 := finrank_bot ℂ (Matrix (Fin n) (Fin n) ℂ)
/-- The quantum adjacency matrix of the empty quantum graph is $0$. -/
@[simp, grind =] theorem edgeSpaceToAdjMatrix_emptyEdgeSpace :
    edgeSpaceToAdjMatrix ψ hψ (emptyEdgeSpace n) = 0 := by
  have hONB : IsKMSInvONB ψ hψ (emptyEdgeSpace n)
      (IsEmpty.elim inferInstance : Fin 0 → Matrix (Fin n) (Fin n) ℂ) :=
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [emptyEdgeSpace]⟩
  ext x p q; rw [edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB]; simp
/-- The quantum edge projection of the empty quantum graph is $0$. -/
@[simp, grind =] theorem edgeSpaceToEdgeProj_emptyEdgeSpace :
    edgeSpaceToEdgeProj ψ hψ (emptyEdgeSpace n) = 0 := by
  have hONB : IsKMSInvONB ψ hψ (emptyEdgeSpace n)
      (IsEmpty.elim inferInstance : Fin 0 → Matrix (Fin n) (Fin n) ℂ) :=
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [emptyEdgeSpace]⟩
  rw [edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB hONB]; simp

/-- Trivial quantum edge space $S = \mathrm{span}_{\mathbb{C}}\{I_n\} \subseteq M_n(\mathbb{C})$. -/
def trivialEdgeSpace (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := Submodule.span ℂ {1}
theorem trivialEdgeSpace_def (n : ℕ) :
    trivialEdgeSpace n = Submodule.span ℂ {(1 : Matrix (Fin n) (Fin n) ℂ)} := by rfl
/-- On $M_n(\mathbb{C})$ ($n \ge 1$), the trivial quantum graph has $1$ quantum edge. -/
@[simp, grind =] theorem numQuantumEdges_trivialEdgeSpace (n : ℕ) [NeZero n] :
    numQuantumEdges (trivialEdgeSpace n) = 1 :=
  finrank_span_singleton (one_ne_zero : (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0)
/-- On a matrix quantum set $(M_n(\mathbb{C}), \psi)$ ($n \ge 1$), the quantum adjacency matrix of
the trivial quantum graph is $\mathrm{Id}_{M_n(\mathbb{C})}$. -/
@[simp, grind =] theorem edgeSpaceToAdjMatrix_trivialEdgeSpace [NeZero n]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} (hQ : IsQuantumSet ψ)
    (hψ : IsFaithfulPosFunctional ψ) :
    edgeSpaceToAdjMatrix ψ hψ (trivialEdgeSpace n) = LinearMap.id := by
  let hρ := densityMatrix_posDef ψ hψ
  have hONB : IsKMSInvONB ψ hψ (trivialEdgeSpace n) (fun _ : Fin 1 ↦ 1) :=
    ⟨fun _ ↦ Submodule.mem_span_singleton_self 1,
     fun i j ↦ by
       simp [Subsingleton.elim i j, kmsInvInner_one_left, trace_inv_densityMatrix_eq_one hQ hψ],
     by simp [trivialEdgeSpace, Set.range_const]⟩
  refine LinearMap.ext fun x ↦ ?_
  rw [edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB x, Fin.sum_univ_one]
  simp [mul_one, star_one, posDef_rpow_neg_mul_rpow hρ, posDef_rpow_mul_rpow_neg hρ]
/-- On a matrix quantum set $(M_n(\mathbb{C}), \psi)$ ($n \ge 1$), the $n^2 \times n^2$ Kronecker
matrix of the trivial quantum graph is $I_{n^2}$. -/
@[simp, grind =] theorem adjKroneckerMatrix_trivialEdgeSpace [NeZero n]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} (hQ : IsQuantumSet ψ)
    (hψ : IsFaithfulPosFunctional ψ) :
    adjKroneckerMatrix ψ hψ (trivialEdgeSpace n) = 1 := by
  rw [adjKroneckerMatrix, edgeSpaceToAdjMatrix_trivialEdgeSpace hQ hψ]
  exact map_one (endToKroneckerAlgEquiv n)

/-- Complete quantum edge space $S = M_n(\mathbb{C})$. -/
def completeEdgeSpace (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := ⊤
theorem completeEdgeSpace_def (n : ℕ) : completeEdgeSpace n = ⊤ := by rfl
/-- The complete quantum graph on $M_n(\mathbb{C})$ has $n^2$ quantum edges. -/
@[simp, grind =] theorem numQuantumEdges_completeEdgeSpace (n : ℕ) :
    numQuantumEdges (completeEdgeSpace n) = n * n := by
  rw [numQuantumEdges, completeEdgeSpace, finrank_top, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one]
/-- On $M_n(\mathbb{C})$, the quantum edge projection of the complete quantum graph is $1$. -/
@[simp, grind =] theorem edgeSpaceToEdgeProj_completeEdgeSpace :
    edgeSpaceToEdgeProj ψ hψ (completeEdgeSpace n) = 1 := by
  let φ := rpowWeightToEuclidean (densityMatrix_posDef ψ hψ) (-(1 / 4 : ℝ))
  have hproj : ((completeEdgeSpace n).map φ.toLinearMap).starProjection = 1 :=
    ContinuousLinearMap.ext fun v ↦ Submodule.starProjection_eq_self_iff.mpr
      (by rw [completeEdgeSpace, Submodule.map_top, LinearEquiv.range]; exact Submodule.mem_top)
  rw [edgeSpaceToEdgeProj, edgeSpaceProjMatrix, hproj, map_one, map_one]
end Examples

end Papers.arxiv_2507_15534
