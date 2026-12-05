module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya Rudra, Maria Anastasia Jivulescu,
   "Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm",
   arXiv:2508.07933, https://arxiv.org/abs/2508.07933. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2508_07933.SchattenMatrix

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Mixed-State Separability and Density-Matrix Projective Norms

This module formalizes multipartite mixed quantum state separability and the Schatten-1 projective
norm characterizations in Section 2 (`th:projective-norm`, `main.tex:275-288`) and Section 3.6
(`eq:density-matrix-def`, `eq:separable-density-matrix-def`,
`eq:density-matrix-projective-norm-def`) of Aaditya Rudra and Maria Anastasia Jivulescu,
*"Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm"*
(`arXiv:2508.07933`).

## Main definitions

* `Papers.arxiv_2508_07933.matrixTensorEquiv`: canonical equivalence
  `(⨂[ℂ] i, Matrix (κ i) (κ i) ℂ) ≃ₗ[ℂ] Matrix (∀ i, κ i) (∀ i, κ i) ℂ`.
* `Papers.arxiv_2508_07933.selfAdjointTensorEquiv`: canonical real-linear equivalence
  `(⨂[ℝ] i, selfAdjoint (Matrix (κ i) (κ i) ℂ)) ≃ₗ[ℝ] selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ)`.
* `Papers.arxiv_2508_07933.ensembleDensityMatrix`: ensemble density matrix
  `∑_k p_k |ψ_k⟩⟨ψ_k|` (`eq:density-matrix-def`), reusing `Cslib.Quantum.pureState`.
* `Papers.arxiv_2508_07933.IsSeparableMixed`: separability of a multipartite mixed quantum state
  (`eq:separable-density-matrix-def`), reusing `Cslib.Quantum.IsDensityMatrix`.
* `Papers.arxiv_2508_07933.schattenOneProjectiveNorm` and
  `Papers.arxiv_2508_07933.selfAdjointProjectiveNorm`: multipartite projective norms on
  `S_1^{d₁} ⊗_π ⋯ ⊗_π S_1^{d_m}` and `S_{1,sa}^{d₁} ⊗_π ⋯ ⊗_π S_{1,sa}^{d_m}`.

## Main results

* `separableMixed_tfae` (**Theorem 4**, `th:projective-norm`, Rudolph 2000): a multipartite mixed
  quantum state `ρ` is separable iff `‖ρ‖_{S_{1,sa}^{⊗_π}} = 1` iff `‖ρ‖_{S_1^{⊗_π}} = 1`.
* `schattenOneProjectiveNorm_eq_sInf_unit`: equivalence with
  `eq:density-matrix-projective-norm-def`.
* `schattenOneProjectiveNorm_pureState` (`main.tex:287`, [JLN20, Remark 12.3]):
  `‖|ψ⟩⟨ψ|‖_{(S_1)^{⊗_π}} = ‖ψ‖_{(ℓ_2)^{⊗_π}}²`.
-/

public section

open scoped TensorProduct InnerProductSpace Matrix ComplexOrder
open Module Set

namespace Papers.arxiv_2508_07933

/-- Triangle inequality for finite sums under any seminorm. -/
private theorem seminorm_sum_le {R E α : Type*} [SeminormedRing R] [AddCommGroup E] [Module R E]
    (q : Seminorm R E) (s : Finset α) (f : α → E) :
    q (∑ a ∈ s, f a) ≤ ∑ a ∈ s, q (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hadd := map_add_le_add q (f a) (∑ x ∈ s, f x)
    linarith

/-- Entrywise characterization of `Cslib.Quantum.pureState` as `Matrix.vecMulVec`. -/
private theorem pureState_eq_vecMulVec {α : Type*} (v : EuclideanSpace ℂ α) :
    Cslib.Quantum.pureState v = Matrix.vecMulVec v.ofLp (star v.ofLp) := by
  ext i j
  simp [Cslib.Quantum.pureState_apply, Matrix.vecMulVec_apply]

/-- A finite sum of positive semidefinite complex matrices is positive semidefinite. -/
private theorem posSemidef_finset_sum {α β : Type*} {s : Finset β}
    {f : β → Matrix α α ℂ} (hf : ∀ b ∈ s, (f b).PosSemidef) :
    (∑ b ∈ s, f b).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

section MatrixTensorBasic

variable {ι : Type*} [Fintype ι] (κ : ι → Type*)

/-- Standard basis of `Matrix α α ℂ` indexed by `α × α`. -/
private noncomputable def matrixBasis (α : Type*) [Fintype α] :
    Basis (α × α) ℂ (Matrix α α ℂ) :=
  (Pi.basisFun ℂ (α × α)).map
    { toFun := fun f a b ↦ f (a, b)
      invFun := fun M p ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem matrixBasis_apply {α : Type*} [Fintype α] [DecidableEq α]
    (p : α × α) (a b : α) :
    matrixBasis α p a b = if (a, b) = p then 1 else 0 := by
  simp only [matrixBasis, Basis.map_apply, Pi.basisFun_apply]
  change (Pi.single (M := fun _ : α × α ↦ ℂ) p (1 : ℂ)) (a, b) = if (a, b) = p then 1 else 0
  simp [Pi.single_apply]

private noncomputable def matrixTensorMap :
    (⨂[ℂ] i, Matrix (κ i) (κ i) ℂ) →ₗ[ℂ] Matrix (∀ i, κ i) (∀ i, κ i) ℂ :=
  PiTensorProduct.lift
    { toFun := fun A p q ↦ ∏ i, A i (p i) (q i)
      map_update_add' := fun A i X Y ↦ by
        classical
        ext p q
        change (∏ j, Function.update A i (X + Y) j (p j) (q j)) =
          (∏ j, Function.update A i X j (p j) (q j)) +
            ∏ j, Function.update A i Y j (p j) (q j)
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, Matrix.add_apply]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            Function.update A i (X + Y) j (p j) (q j) = A j (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            Function.update A i X j (p j) (q j) = A j (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h3 : ∀ j ∈ Finset.univ.erase i,
            Function.update A i Y j (p j) (q j) = A j (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_congr rfl h3, add_mul]
      map_update_smul' := fun A i c X ↦ by
        classical
        ext p q
        change (∏ j, Function.update A i (c • X) j (p j) (q j)) =
          c * ∏ j, Function.update A i X j (p j) (q j)
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            Function.update A i (c • X) j (p j) (q j) = A j (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            Function.update A i X j (p j) (q j) = A j (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
        ring }

private theorem matrixTensorMap_bijective [∀ i, Finite (κ i)] :
    Function.Bijective (matrixTensorMap κ) := by
  classical
  have : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  let b := Basis.piTensorProduct fun i ↦ matrixBasis (κ i)
  let b' := matrixBasis (∀ i, κ i)
  let e : (∀ i, κ i × κ i) ≃ ((∀ i, κ i) × (∀ i, κ i)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq : matrixTensorMap κ = (b.equiv b' e).toLinearMap := by
    apply b.ext
    intro f
    rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply]
    ext p q
    simp only [b, b', Basis.piTensorProduct_apply, matrixTensorMap, PiTensorProduct.lift.tprod]
    change (∏ i, matrixBasis (κ i) (f i) (p i) (q i)) = matrixBasis (∀ i, κ i) (e f) p q
    simp_rw [matrixBasis_apply]
    by_cases hpq : (p, q) = e f
    · have hcoord : ∀ i, (p i, q i) = f i := fun i ↦ by
        have h1 := congrArg (fun x ↦ x.1 i) hpq
        have h2 := congrArg (fun x ↦ x.2 i) hpq
        exact Prod.ext h1 h2
      simp [hpq, hcoord]
    · have hne : ∃ i, (p i, q i) ≠ f i := by
        by_contra h
        push Not at h
        apply hpq
        exact Prod.ext (funext fun i ↦ congrArg Prod.fst (h i))
          (funext fun i ↦ congrArg Prod.snd (h i))
      obtain ⟨i₀, hi₀⟩ := hne
      rw [ite_eq_right_iff.mpr fun h ↦ (hpq h).elim]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [heq]
  exact (b.equiv b' e).bijective

/-- Canonical linear equivalence `⨂[ℂ] i, Matrix (κ i) (κ i) ℂ ≃ₗ[ℂ] Matrix (∀ i, κ i) (∀ i, κ i) ℂ`
sending `⨂ₜ i, A i` to the Kronecker product `(p, q) ↦ ∏ i, A i (p i) (q i)`. -/
noncomputable def matrixTensorEquiv [∀ i, Fintype (κ i)] :
    (⨂[ℂ] i, Matrix (κ i) (κ i) ℂ) ≃ₗ[ℂ] Matrix (∀ i, κ i) (∀ i, κ i) ℂ :=
  LinearEquiv.ofBijective (matrixTensorMap κ) (matrixTensorMap_bijective κ)

variable {κ}

@[simp]
theorem matrixTensorEquiv_tprod_apply [∀ i, Fintype (κ i)]
    (A : ∀ i, Matrix (κ i) (κ i) ℂ) (p q : ∀ i, κ i) :
    matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i) p q = ∏ i, A i (p i) (q i) := by
  simp [matrixTensorEquiv, matrixTensorMap, PiTensorProduct.lift.tprod]
  rfl

/-- Trace of a tensor product of matrices equals the product of traces. -/
theorem trace_matrixTensorEquiv_tprod [DecidableEq ι] [∀ i, Fintype (κ i)]
    (A : ∀ i, Matrix (κ i) (κ i) ℂ) :
    (matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i)).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, matrixTensorEquiv_tprod_apply]
  exact (Fintype.prod_sum fun i j ↦ A i j j).symm

/-- Outer product of simple Hilbert vectors equals the matrix tensor product of factor outer
products. -/
theorem vecMulVec_hilbertTensorEquiv_tprod [∀ i, Fintype (κ i)]
    (u v : ∀ i, EuclideanSpace ℂ (κ i)) :
    Matrix.vecMulVec (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u i)).ofLp
        (star (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, v i)).ofLp) =
      matrixTensorEquiv κ (⨂ₜ[ℂ] i, Matrix.vecMulVec (u i).ofLp (star (v i).ofLp)) := by
  ext p q
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, hilbertTensorEquiv_tprod_apply,
    matrixTensorEquiv_tprod_apply, Complex.star_def, map_prod, Finset.prod_mul_distrib]

/-- Pure state `|ψ₁ ⊗ ⋯ ⊗ ψ_m⟩⟨ψ₁ ⊗ ⋯ ⊗ ψ_m|` equals the tensor product of factor pure states. -/
theorem pureState_hilbertTensorEquiv_tprod [∀ i, Fintype (κ i)]
    (u : ∀ i, EuclideanSpace ℂ (κ i)) :
    Cslib.Quantum.pureState (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u i)) =
      matrixTensorEquiv κ (⨂ₜ[ℂ] i, Cslib.Quantum.pureState (u i)) := by
  simp_rw [pureState_eq_vecMulVec]
  exact vecMulVec_hilbertTensorEquiv_tprod u u

/-- **Definition (`eq:density-matrix-def`, `main.tex:449-455`)**: the density matrix associated
to an ensemble `{(p_k, |ψ_k⟩)}` of pure states. -/
noncomputable def ensembleDensityMatrix {α : Type*} {r : ℕ}
    (p : Fin r → ℝ) (ψ : Fin r → EuclideanSpace ℂ α) : Matrix α α ℂ :=
  ∑ k : Fin r, (p k : ℂ) • Cslib.Quantum.pureState (ψ k)

/-- An ensemble of unit vectors with probability weights defines a density matrix. -/
theorem isDensityMatrix_ensembleDensityMatrix {α : Type*} [Fintype α] {r : ℕ}
    {p : Fin r → ℝ} {ψ : Fin r → EuclideanSpace ℂ α}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin r, p k = 1) (hψ : ∀ k, ‖ψ k‖ = 1) :
    Cslib.Quantum.IsDensityMatrix (ensembleDensityMatrix p ψ) := by
  refine ⟨?_, ?_⟩
  · refine posSemidef_finset_sum fun k _ ↦ ?_
    have hpos : (0 : ℂ) ≤ (p k : ℂ) := Complex.nonneg_iff.mpr ⟨hp0 k, rfl⟩
    exact (Cslib.Quantum.posSemidef_pureState (ψ k)).smul hpos
  · simp only [ensembleDensityMatrix, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Cslib.Quantum.trace_pureState]
    simp_rw [hψ, one_pow, Complex.ofReal_one, mul_one, ← Complex.ofReal_sum, hp1,
      Complex.ofReal_one]

/-- A multipartite density matrix `ρ` is **separable** (`eq:separable-density-matrix-def`,
`main.tex:457-464`) if it is a convex combination of tensor products of factor density matrices. -/
@[expose] def IsSeparableMixed [∀ i, Fintype (κ i)] (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (σ : Fin r → ∀ i, Matrix (κ i) (κ i) ℂ),
    (∀ k, 0 ≤ p k) ∧ (∑ k : Fin r, p k = 1) ∧
    (∀ k i, Cslib.Quantum.IsDensityMatrix (σ k i)) ∧
    ρ = ∑ k : Fin r, (p k : ℂ) • matrixTensorEquiv κ (⨂ₜ[ℂ] i, σ k i)

/-- Every separable mixed state is a valid density matrix. -/
theorem IsSeparableMixed.isDensityMatrix [DecidableEq ι] [∀ i, Fintype (κ i)]
    {ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ}
    (hρ : IsSeparableMixed ρ) : Cslib.Quantum.IsDensityMatrix ρ := by
  classical
  obtain ⟨r, p, σ, hp0, hp1, hσ, rfl⟩ := hρ
  have hprod_psd : ∀ k, (matrixTensorEquiv κ (⨂ₜ[ℂ] i, σ k i)).PosSemidef := by
    intro k
    have hfactor : ∀ i, ∃ (c : κ i → ℝ) (u : κ i → EuclideanSpace ℂ (κ i)),
        (∀ j, 0 ≤ c j) ∧
        σ k i = ∑ j, (c j : ℂ) • Cslib.Quantum.pureState (u j) := by
      intro i
      have hH := (hσ k i).posSemidef.isHermitian
      refine ⟨hH.eigenvalues, fun j ↦ hH.eigenvectorBasis j,
        fun j ↦ (hσ k i).posSemidef.eigenvalues_nonneg j, ?_⟩
      ext a b
      conv_lhs => rw [hH.spectral_theorem]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Cslib.Quantum.pureState_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, mul_comm, mul_assoc]
    choose c u hc hσ_eq using hfactor
    have hexp : matrixTensorEquiv κ (⨂ₜ[ℂ] i, σ k i) =
        ∑ f : ∀ i, κ i,
          (((∏ i, c i (f i)) : ℝ) : ℂ) •
            Cslib.Quantum.pureState (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u i (f i))) := by
      ext a b
      simp only [matrixTensorEquiv_tprod_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Cslib.Quantum.pureState_apply, hilbertTensorEquiv_tprod_apply, Complex.star_def, map_prod,
        Complex.ofReal_prod]
      have hterm : ∀ i, σ k i (a i) (b i) =
          ∑ j : κ i,
            (c i j : ℂ) * ((u i j).ofLp (a i) * starRingEnd ℂ ((u i j).ofLp (b i))) := fun i ↦ by
        rw [hσ_eq i]
        simp [Matrix.sum_apply, Cslib.Quantum.pureState_apply]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp_rw [Finset.prod_mul_distrib]
    rw [hexp]
    refine posSemidef_finset_sum fun f _ ↦ ?_
    refine (Cslib.Quantum.posSemidef_pureState _).smul ?_
    exact Complex.nonneg_iff.mpr ⟨Finset.prod_nonneg fun i _ ↦ hc i (f i), rfl⟩
  refine ⟨posSemidef_finset_sum fun k _ ↦
      (hprod_psd k).smul (Complex.nonneg_iff.mpr ⟨hp0 k, rfl⟩), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_matrixTensorEquiv_tprod]
  have htr1 : ∀ k, (∏ i, (σ k i).trace) = 1 := fun k ↦
    Finset.prod_eq_one fun i _ ↦ (hσ k i).trace_eq_one
  simp_rw [htr1, mul_one, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]

/-- Real-linear map from `⨂[ℝ] i, selfAdjoint (Matrix (κ i) (κ i) ℂ)` into
`selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ)` given by entrywise product on simple tensors. -/
noncomputable def selfAdjointTensorMap (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    (⨂[ℝ] i, selfAdjoint (Matrix (κ i) (κ i) ℂ)) →ₗ[ℝ]
      selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :=
  PiTensorProduct.lift
    { toFun := fun A ↦
        ⟨matrixTensorEquiv κ (⨂ₜ[ℂ] i, (A i : Matrix (κ i) (κ i) ℂ)), by
          rw [selfAdjoint.mem_iff]
          ext p q
          simp only [Matrix.star_apply, matrixTensorEquiv_tprod_apply, Complex.star_def, map_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hA : (A i : Matrix (κ i) (κ i) ℂ)ᴴ = (A i : Matrix (κ i) (κ i) ℂ) :=
            selfAdjoint.mem_iff.mp (A i).2
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using
            congrFun (congrFun hA (p i)) (q i)⟩
      map_update_add' := fun A i X Y ↦ by
        classical
        apply Subtype.ext
        ext p q
        change matrixTensorEquiv κ (⨂ₜ[ℂ] j, (Function.update A i (X + Y) j : Matrix _ _ ℂ)) p q =
          matrixTensorEquiv κ (⨂ₜ[ℂ] j, (Function.update A i X j : Matrix _ _ ℂ)) p q +
            matrixTensorEquiv κ (⨂ₜ[ℂ] j, (Function.update A i Y j : Matrix _ _ ℂ)) p q
        simp only [matrixTensorEquiv_tprod_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            ((Function.update A i (X + Y) j : selfAdjoint _) : Matrix _ _ ℂ) (p j) (q j) =
              (A j : Matrix _ _ ℂ) (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            ((Function.update A i X j : selfAdjoint _) : Matrix _ _ ℂ) (p j) (q j) =
              (A j : Matrix _ _ ℂ) (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h3 : ∀ j ∈ Finset.univ.erase i,
            ((Function.update A i Y j : selfAdjoint _) : Matrix _ _ ℂ) (p j) (q j) =
              (A j : Matrix _ _ ℂ) (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_congr rfl h3]
        change (X.1 (p i) (q i) + Y.1 (p i) (q i)) * _ = _
        rw [add_mul]
      map_update_smul' := fun A i c X ↦ by
        classical
        apply Subtype.ext
        ext p q
        change matrixTensorEquiv κ (⨂ₜ[ℂ] j, (Function.update A i (c • X) j : Matrix _ _ ℂ)) p q =
          (c : ℂ) * matrixTensorEquiv κ (⨂ₜ[ℂ] j, (Function.update A i X j : Matrix _ _ ℂ)) p q
        simp only [matrixTensorEquiv_tprod_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        have h1 : ∀ j ∈ Finset.univ.erase i,
            ((Function.update A i (c • X) j : selfAdjoint _) : Matrix _ _ ℂ) (p j) (q j) =
              (A j : Matrix _ _ ℂ) (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∀ j ∈ Finset.univ.erase i,
            ((Function.update A i X j : selfAdjoint _) : Matrix _ _ ℂ) (p j) (q j) =
              (A j : Matrix _ _ ℂ) (p j) (q j) := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2]
        change ((c : ℂ) * X.1 (p i) (q i)) * _ = _
        ring }

@[simp]
theorem selfAdjointTensorMap_tprod [∀ i, Fintype (κ i)]
    (A : ∀ i, selfAdjoint (Matrix (κ i) (κ i) ℂ)) :
    (selfAdjointTensorMap κ (⨂ₜ[ℝ] i, A i) : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) =
      matrixTensorEquiv κ (⨂ₜ[ℂ] i, (A i : Matrix (κ i) (κ i) ℂ)) := by
  simp [selfAdjointTensorMap, PiTensorProduct.lift.tprod]

/-- Helper constructing the Hermitian real part `(M + Mᴴ) / 2` of a complex matrix. -/
private noncomputable def hermRePart {α : Type*} (M : Matrix α α ℂ) :
    selfAdjoint (Matrix α α ℂ) :=
  ⟨((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ), by
    rw [selfAdjoint.mem_iff]
    ext a b
    simp only [Matrix.star_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal, map_add, starRingEnd_self_apply]
    ring⟩

/-- Helper constructing the Hermitian imaginary part `-I (M - Mᴴ) / 2` of a complex matrix. -/
private noncomputable def hermImPart {α : Type*} (M : Matrix α α ℂ) :
    selfAdjoint (Matrix α α ℂ) :=
  ⟨(-Complex.I * ((2⁻¹ : ℝ) : ℂ)) • (M - Mᴴ), by
    rw [selfAdjoint.mem_iff]
    ext a b
    simp only [Matrix.star_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      map_sub, starRingEnd_self_apply]
    ring⟩

private theorem hermRePart_add_I_smul_hermImPart {α : Type*} (M : Matrix α α ℂ) :
    (hermRePart M : Matrix α α ℂ) + Complex.I • (hermImPart M : Matrix α α ℂ) = M := by
  ext a b
  simp only [hermRePart, hermImPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  have h2 : ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 := by norm_num
  linear_combination (M a b - Mᴴ a b) * ((2⁻¹ : ℝ) : ℂ) * hI + M a b * h2

/-- Real dimension of `selfAdjoint (Matrix α α ℂ)` equals `(card α)^2`. -/
private theorem finrank_selfAdjoint_matrix (α : Type*) [Fintype α] :
    finrank ℝ (selfAdjoint (Matrix α α ℂ)) = Fintype.card α * Fintype.card α := by
  let rePart : Matrix α α ℂ →ₗ[ℝ] selfAdjoint (Matrix α α ℂ) :=
    { toFun := hermRePart
      map_add' := fun A B ↦ by
        apply Subtype.ext; ext a b
        simp [hermRePart, Matrix.conjTranspose_apply]; ring
      map_smul' := fun c A ↦ by
        apply Subtype.ext; ext a b
        simp [hermRePart, Complex.real_smul, Matrix.conjTranspose_apply]; ring }
  let imPart : Matrix α α ℂ →ₗ[ℝ] selfAdjoint (Matrix α α ℂ) :=
    { toFun := hermImPart
      map_add' := fun A B ↦ by
        apply Subtype.ext; ext a b
        simp [hermImPart, Matrix.conjTranspose_apply]; ring
      map_smul' := fun c A ↦ by
        apply Subtype.ext; ext a b
        simp [hermImPart, Complex.real_smul, Matrix.conjTranspose_apply]; ring }
  let e : Matrix α α ℂ ≃ₗ[ℝ]
      selfAdjoint (Matrix α α ℂ) × selfAdjoint (Matrix α α ℂ) :=
    { toFun := fun M ↦ (rePart M, imPart M)
      invFun := fun p ↦ (p.1 : Matrix α α ℂ) + Complex.I • (p.2 : Matrix α α ℂ)
      map_add' := fun A B ↦ by simp [Prod.mk_add_mk]
      map_smul' := fun c A ↦ by simp [Prod.smul_mk]
      left_inv := hermRePart_add_I_smul_hermImPart
      right_inv := fun ⟨X, Y⟩ ↦ by
        have hX : X.1ᴴ = X.1 := selfAdjoint.mem_iff.mp X.2
        have hY : Y.1ᴴ = Y.1 := selfAdjoint.mem_iff.mp Y.2
        have h2 : ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 := by norm_num
        apply Prod.ext
        · apply Subtype.ext; ext a b
          simp only [rePart, LinearMap.coe_mk, AddHom.coe_mk, hermRePart, Matrix.add_apply,
            Matrix.smul_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hY,
            Complex.star_def, Complex.conj_I, smul_eq_mul]
          linear_combination X.1 a b * h2
        · apply Subtype.ext; ext a b
          simp only [imPart, LinearMap.coe_mk, AddHom.coe_mk, hermImPart, Matrix.add_apply,
            Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_add,
            Matrix.conjTranspose_smul, hX, hY, Complex.star_def, Complex.conj_I, smul_eq_mul]
          have hI : (-Complex.I) * Complex.I = 1 := by simp
          linear_combination Y.1 a b * (((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ)) * hI + Y.1 a b * h2 }
  have hfin : FiniteDimensional ℝ (selfAdjoint (Matrix α α ℂ)) :=
    Submodule.finiteDimensional_of_le (le_top : selfAdjoint.submodule ℝ (Matrix α α ℂ) ≤ ⊤)
  have hdim : finrank ℝ (Matrix α α ℂ) = 2 * finrank ℝ (selfAdjoint (Matrix α α ℂ)) := by
    rw [e.finrank_eq, Module.finrank_prod, two_mul]
  have hC : finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hmat : finrank ℝ (Matrix α α ℂ) = 2 * (Fintype.card α * Fintype.card α) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Matrix α α ℂ), hC,
      Module.finrank_eq_card_basis (matrixBasis α), Fintype.card_prod]
  omega

/-- `selfAdjointTensorMap` is an `ℝ`-linear equivalence
`(⨂[ℝ] i, S_{1,sa}^{d_i}) ≃ₗ[ℝ] S_{1,sa}^{∏ d_i}`. -/
noncomputable def selfAdjointTensorEquiv (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    (⨂[ℝ] i, selfAdjoint (Matrix (κ i) (κ i) ℂ)) ≃ₗ[ℝ]
      selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ) := by
  classical
  have hsurj : Function.Surjective (selfAdjointTensorMap κ) := by
    let imgC : Submodule ℝ (Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :=
      { carrier := { M | ∃ X Y, M = (selfAdjointTensorMap κ X : Matrix _ _ ℂ) +
            Complex.I • (selfAdjointTensorMap κ Y : Matrix _ _ ℂ) }
        add_mem' := by
          rintro _ _ ⟨X₁, Y₁, rfl⟩ ⟨X₂, Y₂, rfl⟩
          refine ⟨X₁ + X₂, Y₁ + Y₂, ?_⟩
          simp [map_add, smul_add]; abel
        zero_mem' := ⟨0, 0, by simp⟩
        smul_mem' := by
          rintro c _ ⟨X, Y, rfl⟩
          refine ⟨c • X, c • Y, ?_⟩
          simp only [map_smul, smul_add]
          congr 1
          ext p q; simp [Complex.real_smul]; ring }
    have himgC_I : ∀ M ∈ imgC, Complex.I • M ∈ imgC := by
      rintro _ ⟨X, Y, rfl⟩
      refine ⟨-Y, X, ?_⟩
      simp only [map_neg, AddSubgroup.coe_neg, smul_add, smul_smul, Complex.I_mul_I, neg_smul,
        one_smul]
      abel
    have himgC_smulC : ∀ (c : ℂ) M, M ∈ imgC → c • M ∈ imgC := by
      intro c M hM
      have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
        simpa [mul_comm] using (Complex.re_add_im c).symm
      rw [hc, add_smul, mul_smul]
      exact imgC.add_mem (by simpa [Complex.real_smul] using imgC.smul_mem c.re hM)
        (himgC_I _ (by simpa [Complex.real_smul] using imgC.smul_mem c.im hM))
    have himgC_tprod : ∀ A : ∀ i, Matrix (κ i) (κ i) ℂ,
        matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i) ∈ imgC := by
      intro A
      let H : Fin 2 → ∀ i, selfAdjoint (Matrix (κ i) (κ i) ℂ) :=
        fun b i ↦ match b with
          | ⟨0, _⟩ => hermRePart (A i)
          | ⟨1, _⟩ => hermImPart (A i)
      have hdecomp : ∀ i, A i = (H 0 i : Matrix _ _ ℂ) + Complex.I • (H 1 i : Matrix _ _ ℂ) :=
        fun i ↦ (hermRePart_add_I_smul_hermImPart (A i)).symm
      have hprod : matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i) =
          ∑ f : ι → Fin 2,
            (∏ i, if f i = 0 then (1 : ℂ) else Complex.I) •
              (selfAdjointTensorMap κ (⨂ₜ[ℝ] i, H (f i) i) : Matrix _ _ ℂ) := by
        ext p q
        simp only [matrixTensorEquiv_tprod_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          selfAdjointTensorMap_tprod]
        have hfac : ∀ i, A i (p i) (q i) =
            ∑ b : Fin 2, (if b = 0 then (1 : ℂ) else Complex.I) *
              (H b i : Matrix _ _ ℂ) (p i) (q i) := fun i ↦ by
          rw [Fin.sum_univ_two, hdecomp i]
          simp
        simp_rw [hfac]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        simp_rw [Finset.prod_mul_distrib]
      rw [hprod]
      refine imgC.sum_mem fun f _ ↦ himgC_smulC _ _ ⟨⨂ₜ[ℝ] i, H (f i) i, 0, by simp⟩
    have himgC_all : ∀ M : Matrix (∀ i, κ i) (∀ i, κ i) ℂ, M ∈ imgC := by
      intro M
      obtain ⟨T, rfl⟩ := (matrixTensorEquiv κ).surjective M
      induction T using PiTensorProduct.induction_on with
      | smul_tprod c A =>
        rw [map_smul]
        exact himgC_smulC c _ (himgC_tprod A)
      | add T₁ T₂ h₁ h₂ =>
        rw [map_add]
        exact imgC.add_mem h₁ h₂
    intro M
    obtain ⟨X, Y, hM⟩ := himgC_all M.1
    refine ⟨X, Subtype.ext ?_⟩
    have hMH : M.1ᴴ = M.1 := selfAdjoint.mem_iff.mp M.2
    have hXH : (selfAdjointTensorMap κ X : Matrix _ _ ℂ)ᴴ = (selfAdjointTensorMap κ X).1 :=
      selfAdjoint.mem_iff.mp (selfAdjointTensorMap κ X).2
    have hYH : (selfAdjointTensorMap κ Y : Matrix _ _ ℂ)ᴴ = (selfAdjointTensorMap κ Y).1 :=
      selfAdjoint.mem_iff.mp (selfAdjointTensorMap κ Y).2
    have hconj : M.1 = (selfAdjointTensorMap κ X : Matrix _ _ ℂ) -
        Complex.I • (selfAdjointTensorMap κ Y : Matrix _ _ ℂ) := by
      rw [← hMH, hM, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hXH, hYH,
        Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    ext p q
    have h1 := congrFun (congrFun hM p) q
    have h2 := congrFun (congrFun hconj p) q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
    have hsum : (2 : ℂ) * M.1 p q = (2 : ℂ) * (selfAdjointTensorMap κ X : Matrix _ _ ℂ) p q := by
      linear_combination h1 + h2
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsum.symm
  have hfin_i : ∀ i, FiniteDimensional ℝ (selfAdjoint (Matrix (κ i) (κ i) ℂ)) := fun i ↦
    Submodule.finiteDimensional_of_le (le_top : selfAdjoint.submodule ℝ (Matrix (κ i) (κ i) ℂ) ≤ ⊤)
  have hfin_all : FiniteDimensional ℝ (selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ)) :=
    Submodule.finiteDimensional_of_le
      (le_top : selfAdjoint.submodule ℝ (Matrix (∀ i, κ i) (∀ i, κ i) ℂ) ≤ ⊤)
  let b : ∀ i, Basis (Fin (finrank ℝ (selfAdjoint (Matrix (κ i) (κ i) ℂ)))) ℝ
      (selfAdjoint (Matrix (κ i) (κ i) ℂ)) := fun i ↦ Module.finBasis ℝ _
  have hfin_tp : FiniteDimensional ℝ (⨂[ℝ] i, selfAdjoint (Matrix (κ i) (κ i) ℂ)) :=
    Module.Finite.of_basis (Basis.piTensorProduct b)
  have hdim : finrank ℝ (⨂[ℝ] i, selfAdjoint (Matrix (κ i) (κ i) ℂ)) =
      finrank ℝ (selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ)) := by
    rw [Module.finrank_eq_card_basis (Basis.piTensorProduct b), Fintype.card_pi,
      finrank_selfAdjoint_matrix, Fintype.card_pi]
    simp_rw [Fintype.card_fin, finrank_selfAdjoint_matrix, Finset.prod_mul_distrib]
  have hbi : Function.Bijective (selfAdjointTensorMap κ) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
  exact LinearEquiv.ofBijective (selfAdjointTensorMap κ) hbi

end MatrixTensorBasic

section MixedStateSeparability

/-- Round-trip identity for `PiTensorProduct.congr` along `schattenOneSpaceEquiv`. -/
private def SchattenOneSpace (α : Type*) := Matrix α α ℂ

private instance instAddCommGroupSchattenOneSpace (α : Type*) :
    AddCommGroup (SchattenOneSpace α) :=
  inferInstanceAs (AddCommGroup (Matrix α α ℂ))

private instance instModuleSchattenOneSpace (α : Type*) :
    Module ℂ (SchattenOneSpace α) :=
  inferInstanceAs (Module ℂ (Matrix α α ℂ))

private noncomputable instance instNormedAddCommGroupSchattenOneSpace (α : Type*)
    [Fintype α] [DecidableEq α] : NormedAddCommGroup (SchattenOneSpace α) :=
  AddGroupNorm.toNormedAddCommGroup
    { toAddGroupSeminorm := (schattenOneSeminorm (𝕜 := ℂ) (κ₁ := α) (κ₂ := α)).toAddGroupSeminorm
      eq_zero_of_map_eq_zero' := fun _ h ↦ schattenOneSeminorm_eq_zero_iff.mp h }

private noncomputable instance instNormedSpaceSchattenOneSpace (α : Type*)
    [Fintype α] [DecidableEq α] : NormedSpace ℂ (SchattenOneSpace α) where
  norm_smul_le c x :=
    (map_smul_eq_mul (schattenOneSeminorm (𝕜 := ℂ) (κ₁ := α) (κ₂ := α)) c x).le

private def schattenOneSpaceEquiv (α : Type*) : SchattenOneSpace α ≃ₗ[ℂ] Matrix α α ℂ :=
  LinearEquiv.refl ℂ (Matrix α α ℂ)

private instance instFiniteDimensionalSchattenOneSpace (α : Type*) [Finite α] :
    FiniteDimensional ℂ (SchattenOneSpace α) :=
  (schattenOneSpaceEquiv α).symm.finiteDimensional

private theorem congr_schattenOneSpace_symm {ι : Type*} {κ : ι → Type*}
    (U : ⨂[ℂ] i, Matrix (κ i) (κ i) ℂ) :
    PiTensorProduct.congr (fun i ↦ schattenOneSpaceEquiv (κ i))
      (PiTensorProduct.congr (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm) U) = U := by
  induction U using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    rw [map_smul, map_smul]
    congr 1
    rw [PiTensorProduct.congr_tprod, PiTensorProduct.congr_tprod]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)]

/-- The **complex Schatten-1 projective norm** `‖ρ‖_{S_1^{d₁} ⊗_π ⋯ ⊗_π S_1^{d_m}}`
(`th:projective-norm` (iii), `eq:density-matrix-projective-norm-def`). -/
noncomputable def schattenOneProjectiveNorm (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) : ℝ :=
  PiTensorProduct.projectiveSeminormOf
    (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))
    ((matrixTensorEquiv κ).symm ρ)

/-- Relating `schattenOneProjectiveNorm` to `projectiveNorm` on `⨂[ℂ] i, SchattenOneSpace (κ i)`. -/
private theorem schattenOneProjectiveNorm_eq_projectiveNorm
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    schattenOneProjectiveNorm ρ =
      projectiveNorm (PiTensorProduct.congr (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm)
        ((matrixTensorEquiv κ).symm ρ)) := by
  let e := PiTensorProduct.congr (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm)
  have hle1 : schattenOneProjectiveNorm ρ ≤ projectiveNorm (e ((matrixTensorEquiv κ).symm ρ)) := by
    have h := PiTensorProduct.projectiveSeminormOf_map_le
      (fun i ↦ normSeminorm ℂ (SchattenOneSpace (κ i)))
      (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))
      (fun i ↦ (schattenOneSpaceEquiv (κ i)).toLinearMap)
      (C := fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun i x ↦ by simp; rfl)
      (e ((matrixTensorEquiv κ).symm ρ))
    have hmap : PiTensorProduct.map (fun i ↦ (schattenOneSpaceEquiv (κ i)).toLinearMap)
        (e ((matrixTensorEquiv κ).symm ρ)) = (matrixTensorEquiv κ).symm ρ :=
      congr_schattenOneSpace_symm ((matrixTensorEquiv κ).symm ρ)
    simpa [schattenOneProjectiveNorm, hmap, PiTensorProduct.projectiveSeminormOf_normSeminorm]
      using h
  have hle2 : projectiveNorm (e ((matrixTensorEquiv κ).symm ρ)) ≤ schattenOneProjectiveNorm ρ := by
    have h := PiTensorProduct.projectiveSeminormOf_map_le
      (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))
      (fun i ↦ normSeminorm ℂ (SchattenOneSpace (κ i)))
      (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm.toLinearMap)
      (C := fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun i x ↦ by simp; rfl)
      ((matrixTensorEquiv κ).symm ρ)
    have hmap : PiTensorProduct.map (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm.toLinearMap)
        ((matrixTensorEquiv κ).symm ρ) = e ((matrixTensorEquiv κ).symm ρ) := rfl
    rw [hmap, PiTensorProduct.projectiveSeminormOf_normSeminorm, Finset.prod_const_one,
      one_mul] at h
    exact h
  exact le_antisymm hle1 hle2

/-- Bounding `‖ρ.trace‖` by `schattenOneProjectiveNorm ρ`. -/
theorem norm_trace_le_schattenOneProjectiveNorm [DecidableEq ι]
    (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    ‖ρ.trace‖ ≤ schattenOneProjectiveNorm ρ := by
  let f : MultilinearMap (RingHom.id ℂ) (fun i ↦ Matrix (κ i) (κ i) ℂ) ℂ :=
    (Matrix.traceLinearMap (∀ i, κ i) ℂ ℂ).compMultilinearMap
      ((matrixTensorEquiv κ).toLinearMap.compMultilinearMap (PiTensorProduct.tprod ℂ))
  have h := PiTensorProduct.seminorm_lift_le
    (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))
    (normSeminorm ℂ ℂ) f (C := 1) zero_le_one ?_ ((matrixTensorEquiv κ).symm ρ)
  · have hlift : PiTensorProduct.lift f ((matrixTensorEquiv κ).symm ρ) = ρ.trace := by
      have heq : PiTensorProduct.lift f =
          (Matrix.traceLinearMap (∀ i, κ i) ℂ ℂ).comp (matrixTensorEquiv κ).toLinearMap := by
        apply PiTensorProduct.ext; ext A; simp [f]
      rw [heq]; simp
    simpa [schattenOneProjectiveNorm, hlift] using h
  · intro A
    change ‖(matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i)).trace‖ ≤ 1 * ∏ i, schattenOneSeminorm (A i)
    rw [one_mul, trace_matrixTensorEquiv_tprod, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
      fun i _ ↦ norm_trace_le_schattenOneSeminorm (A i)

/-- Every density matrix has complex Schatten-1 projective norm at least `1`. -/
theorem one_le_schattenOneProjectiveNorm [DecidableEq ι]
    {ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    1 ≤ schattenOneProjectiveNorm ρ := by
  have h := norm_trace_le_schattenOneProjectiveNorm ρ
  rwa [hρ.trace_eq_one, norm_one] at h

/-- Absolute homogeneity of `schattenOneProjectiveNorm`. -/
theorem schattenOneProjectiveNorm_smul (c : ℂ) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    schattenOneProjectiveNorm (c • ρ) = ‖c‖ * schattenOneProjectiveNorm ρ := by
  rw [schattenOneProjectiveNorm, map_smul, map_smul_eq_mul, schattenOneProjectiveNorm]

/-- Submultiplicativity of `schattenOneProjectiveNorm` on product matrices. -/
theorem schattenOneProjectiveNorm_tprod_le (A : ∀ i, Matrix (κ i) (κ i) ℂ) :
    schattenOneProjectiveNorm (matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i)) ≤
      ∏ i, schattenOneSeminorm (A i) := by
  rw [schattenOneProjectiveNorm, LinearEquiv.symm_apply_apply]
  exact PiTensorProduct.projectiveSeminormOf_tprod_le _ _

/-- Finite triangle inequality for `schattenOneProjectiveNorm`. -/
theorem schattenOneProjectiveNorm_sum_le {α : Type*} (s : Finset α)
    (f : α → Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    schattenOneProjectiveNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, schattenOneProjectiveNorm (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [schattenOneProjectiveNorm]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, schattenOneProjectiveNorm, map_add]
    have hadd := map_add_le_add
      (PiTensorProduct.projectiveSeminormOf
        (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i)))
      ((matrixTensorEquiv κ).symm (f a))
      ((matrixTensorEquiv κ).symm (∑ b ∈ s, f b))
    exact hadd.trans (add_le_add le_rfl ih)

/-- Real-linear inclusion `selfAdjoint (Matrix α α ℂ) →ₗ[ℝ] Matrix α α ℂ`. -/
private def selfAdjointValLinearMap (α : Type*) :
    selfAdjoint (Matrix α α ℂ) →ₗ[ℝ] Matrix α α ℂ where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The real space of Hermitian `α × α` matrices (`S_{1,sa}^d`, `main.tex:270`) equipped with the
Schatten 1-norm as a real seminorm. -/
noncomputable def schattenOneSelfAdjointSeminorm (α : Type*) [Fintype α] [DecidableEq α] :
    Seminorm ℝ (selfAdjoint (Matrix α α ℂ)) :=
  (schattenOneSeminorm (𝕜 := ℂ) (κ₁ := α) (κ₂ := α)).restrictScalars ℝ
    |>.comp (selfAdjointValLinearMap α)

/-- The **real self-adjoint Schatten-1 projective norm**
`‖ρ‖_{S_{1,sa}^{d₁} ⊗_π ⋯ ⊗_π S_{1,sa}^{d_m}}` (`th:projective-norm` (ii), `main.tex:279`). -/
noncomputable def selfAdjointProjectiveNorm
    (ρ : selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ)) : ℝ :=
  PiTensorProduct.projectiveSeminormOf (fun i ↦ schattenOneSelfAdjointSeminorm (κ i))
    ((selfAdjointTensorEquiv κ).symm ρ)

/-- The complex Schatten-1 projective norm is at most the real self-adjoint projective norm. -/
theorem schattenOneProjectiveNorm_le_selfAdjointProjectiveNorm
    (ρ : selfAdjoint (Matrix (∀ i, κ i) (∀ i, κ i) ℂ)) :
    schattenOneProjectiveNorm ρ.1 ≤ selfAdjointProjectiveNorm ρ := by
  let f : MultilinearMap (RingHom.id ℝ) (fun i ↦ selfAdjoint (Matrix (κ i) (κ i) ℂ))
      (Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :=
    (selfAdjointValLinearMap (∀ i, κ i)).compMultilinearMap
      ((selfAdjointTensorMap κ).compMultilinearMap (PiTensorProduct.tprod ℝ))
  let hq : Seminorm ℝ (Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :=
    ((PiTensorProduct.projectiveSeminormOf
      (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))).comp
      (matrixTensorEquiv κ).symm.toLinearMap).restrictScalars ℝ
  have h := PiTensorProduct.seminorm_lift_le
    (fun i ↦ schattenOneSelfAdjointSeminorm (κ i)) hq f (C := 1) zero_le_one ?_
    ((selfAdjointTensorEquiv κ).symm ρ)
  · have hlift : PiTensorProduct.lift f ((selfAdjointTensorEquiv κ).symm ρ) = ρ.1 := by
      have heq : PiTensorProduct.lift f =
          (selfAdjointValLinearMap (∀ i, κ i)).comp (selfAdjointTensorMap κ) := by
        apply PiTensorProduct.ext; ext A; simp [f, selfAdjointValLinearMap]
      rw [heq, LinearMap.comp_apply]
      have hval : selfAdjointTensorMap κ ((selfAdjointTensorEquiv κ).symm ρ) = ρ :=
        (selfAdjointTensorEquiv κ).apply_symm_apply ρ
      exact congrArg Subtype.val hval
    simpa [schattenOneProjectiveNorm, selfAdjointProjectiveNorm, hq, hlift] using h
  · intro A
    have hfA : f A = matrixTensorEquiv κ (⨂ₜ[ℂ] i, (A i : Matrix (κ i) (κ i) ℂ)) := by
      have h1 : f A = (selfAdjointTensorMap κ (⨂ₜ[ℝ] i, A i)).1 := rfl
      rw [h1]
      exact selfAdjointTensorMap_tprod A
    rw [hfA]
    change schattenOneProjectiveNorm
      (matrixTensorEquiv κ (⨂ₜ[ℂ] i, (A i : Matrix (κ i) (κ i) ℂ))) ≤
      1 * ∏ i, schattenOneSeminorm (A i : Matrix (κ i) (κ i) ℂ)
    rw [one_mul, schattenOneProjectiveNorm, LinearEquiv.symm_apply_apply]
    exact PiTensorProduct.projectiveSeminormOf_tprod_le _ _

/-- **Theorem 4 (`th:projective-norm`, `main.tex:275-282`, Rudolph 2000)**:
For a multipartite mixed quantum state `ρ` (`ρ ≥ 0`, `Tr ρ = 1`), the following are equivalent:
(i) `ρ` is separable;
(ii) `‖ρ‖_{S_{1,sa}^{d₁} ⊗_π ⋯ ⊗_π S_{1,sa}^{d_m}} = 1`;
(iii) `‖ρ‖_{S_1^{d₁} ⊗_π ⋯ ⊗_π S_1^{d_m}} = 1`. -/
theorem separableMixed_tfae [DecidableEq ι] {ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    List.TFAE [
      IsSeparableMixed ρ,
      selfAdjointProjectiveNorm ⟨ρ, hρ.posSemidef.isHermitian⟩ = 1,
      schattenOneProjectiveNorm ρ = 1
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨r, p, σ, hp0, hp1, hσ, hdecomp⟩
    have hge : 1 ≤ selfAdjointProjectiveNorm ⟨ρ, hρ.posSemidef.isHermitian⟩ :=
      (one_le_schattenOneProjectiveNorm hρ).trans
        (schattenOneProjectiveNorm_le_selfAdjointProjectiveNorm ⟨ρ, hρ.posSemidef.isHermitian⟩)
    refine le_antisymm ?_ hge
    let σsa : Fin r → ∀ i, selfAdjoint (Matrix (κ i) (κ i) ℂ) :=
      fun k i ↦ ⟨σ k i, (hσ k i).posSemidef.isHermitian⟩
    have hsymm : (selfAdjointTensorEquiv κ).symm ⟨ρ, hρ.posSemidef.isHermitian⟩ =
        ∑ k : Fin r, p k • ⨂ₜ[ℝ] i, σsa k i := by
      apply (selfAdjointTensorEquiv κ).injective
      rw [LinearEquiv.apply_symm_apply, map_sum]
      apply Subtype.ext
      change ρ = selfAdjointValLinearMap (∀ i, κ i)
        (∑ k : Fin r, selfAdjointTensorEquiv κ (p k • ⨂ₜ[ℝ] i, σsa k i))
      rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul]
      change (p k : ℂ) • matrixTensorEquiv κ (⨂ₜ[ℂ] i, σ k i) =
        p k • (selfAdjointTensorMap κ (⨂ₜ[ℝ] i, σsa k i) : Matrix _ _ ℂ)
      rw [selfAdjointTensorMap_tprod]
      ext a b
      simp only [Matrix.smul_apply, Complex.real_smul]
      rfl
    rw [selfAdjointProjectiveNorm, hsymm]
    let q := PiTensorProduct.projectiveSeminormOf (fun i ↦ schattenOneSelfAdjointSeminorm (κ i))
    refine (seminorm_sum_le q Finset.univ (fun k ↦ p k • ⨂ₜ[ℝ] i, σsa k i)).trans ?_
    calc ∑ k : Fin r, q (p k • ⨂ₜ[ℝ] i, σsa k i)
        = ∑ k : Fin r, p k * q (⨂ₜ[ℝ] i, σsa k i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul_eq_mul, Real.norm_of_nonneg (hp0 k)]
      _ ≤ ∑ k : Fin r, p k * ∏ i, schattenOneSelfAdjointSeminorm (κ i) (σsa k i) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (PiTensorProduct.projectiveSeminormOf_tprod_le _ _) (hp0 k)
      _ = ∑ k : Fin r, p k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 : ∀ i, schattenOneSelfAdjointSeminorm (κ i) (σsa k i) = 1 := fun i ↦
            schattenOneSeminorm_of_isDensityMatrix (hσ k i)
          simp [h1]
      _ = 1 := hp1
  tfae_have 2 → 3 := fun h2 ↦
    le_antisymm
      ((schattenOneProjectiveNorm_le_selfAdjointProjectiveNorm
        ⟨ρ, hρ.posSemidef.isHermitian⟩).trans_eq h2)
      (one_le_schattenOneProjectiveNorm hρ)
  tfae_have 3 → 1 := by
    intro h3
    let T := PiTensorProduct.congr (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm)
      ((matrixTensorEquiv κ).symm ρ)
    have hTnorm : projectiveNorm T = 1 := by
      rw [← schattenOneProjectiveNorm_eq_projectiveNorm, h3]
    obtain ⟨r, w, c, X, hw_pos, hw_sum, hc1, hX1, hT_eq⟩ := exists_optimal_projective_decomp T
    rw [hTnorm] at hw_sum
    let A : Fin r → ∀ i, Matrix (κ i) (κ i) ℂ := fun k i ↦ schattenOneSpaceEquiv (κ i) (X k i)
    have hA_norm : ∀ k i, schattenOneSeminorm (A k i) = 1 := fun k i ↦ hX1 k i
    have hρ_eq : ρ = ∑ k : Fin r, ((w k : ℂ) * c k) • matrixTensorEquiv κ (⨂ₜ[ℂ] i, A k i) := by
      have hback := congrArg
        (fun Z ↦ matrixTensorEquiv κ
          (PiTensorProduct.congr (fun i ↦ schattenOneSpaceEquiv (κ i)) Z))
        hT_eq
      have hlhs : matrixTensorEquiv κ
          (PiTensorProduct.congr (fun i ↦ schattenOneSpaceEquiv (κ i)) T) = ρ := by
        rw [congr_schattenOneSpace_symm, LinearEquiv.apply_symm_apply]
      rw [hlhs, map_sum, map_sum] at hback
      simpa [A, map_smul] using hback
    choose σ u v hσ0 hσsum hv1 hu1 _ hA_svd using
      fun (k : Fin r) (i : ι) ↦ exists_svd_vecMulVec_decomp (A k i)
    let Idx := Fin r × (∀ i, Fin (Fintype.card (κ i)))
    let μ : Idx → ℝ := fun t ↦ w t.1 * ∏ i, σ t.1 i (t.2 i)
    let U : Idx → EuclideanSpace ℂ (∀ i, κ i) :=
      fun t ↦ hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u t.1 i (t.2 i))
    let V : Idx → EuclideanSpace ℂ (∀ i, κ i) :=
      fun t ↦ hilbertTensorEquiv κ (⨂ₜ[ℂ] i, v t.1 i (t.2 i))
    have hμ0 : ∀ t, 0 ≤ μ t := fun t ↦
      mul_nonneg (hw_pos t.1).le (Finset.prod_nonneg fun i _ ↦ hσ0 t.1 i (t.2 i))
    have hμ_sum : ∑ t : Idx, μ t = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [μ, ← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : ∀ k, (∏ i, ∑ j, σ k i j) = 1 := fun k ↦
        Finset.prod_eq_one fun i _ ↦ (hσsum k i).trans (hA_norm k i)
      simp_rw [h1, mul_one]
      exact hw_sum
    have hρ_rank1 : ρ = ∑ t : Idx, ((μ t : ℂ) * c t.1) •
        Matrix.vecMulVec (U t).ofLp (star (V t).ofLp) := by
      rw [hρ_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : matrixTensorEquiv κ (⨂ₜ[ℂ] i, A k i) =
          ∑ f : ∀ i, Fin (Fintype.card (κ i)),
            (((∏ i, σ k i (f i)) : ℝ) : ℂ) •
              Matrix.vecMulVec (U (k, f)).ofLp (star (V (k, f)).ofLp) := by
        ext p q
        simp only [matrixTensorEquiv_tprod_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.star_apply, U, V, hilbertTensorEquiv_tprod_apply,
          Complex.star_def, map_prod, Complex.ofReal_prod]
        have hfac : ∀ i, A k i (p i) (q i) =
            ∑ j : Fin (Fintype.card (κ i)),
              (σ k i j : ℂ) *
                ((u k i j).ofLp (p i) * starRingEnd ℂ ((v k i j).ofLp (q i))) :=
          fun i ↦ by
            rw [hA_svd k i]
            simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
        simp_rw [hfac]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        simp_rw [Finset.prod_mul_distrib]
      rw [hterm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [smul_smul]
      congr 1
      dsimp only [μ]
      push_cast
      ring
    have hU_le : ∀ t, ‖U t‖ ≤ 1 := fun t ↦ by
      rw [norm_hilbertTensorEquiv_tprod]
      exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu1 t.1 i (t.2 i))
    have hV_eq : ∀ t, ‖V t‖ = 1 := fun t ↦ by
      rw [norm_hilbertTensorEquiv_tprod]
      exact Finset.prod_eq_one fun i _ ↦ hv1 t.1 i (t.2 i)
    have hre_le : ∀ t, (c t.1 * ⟪V t, U t⟫_ℂ).re ≤ 1 := fun t ↦ by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hc1 t.1, one_mul]
      exact (norm_inner_le_norm (V t) (U t)).trans (by rw [hV_eq t, one_mul]; exact hU_le t)
    have htr_re : ∑ t : Idx, μ t * (c t.1 * ⟪V t, U t⟫_ℂ).re = 1 := by
      have htr1 := congrArg Complex.re hρ.trace_eq_one
      rw [hρ_rank1, Matrix.trace_sum, Complex.re_sum] at htr1
      simpa only [Complex.one_re, Matrix.trace_smul, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul,
        show ∀ t : Idx, (Matrix.vecMulVec (U t).ofLp (star (V t).ofLp)).trace = ⟪V t, U t⟫_ℂ from
          fun t ↦ by simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, PiLp.inner_apply]]
        using htr1
    have hgap : ∑ t : Idx, μ t * (1 - (c t.1 * ⟪V t, U t⟫_ℂ).re) = 0 := by
      calc ∑ t : Idx, μ t * (1 - (c t.1 * ⟪V t, U t⟫_ℂ).re)
          = (∑ t : Idx, μ t) - ∑ t : Idx, μ t * (c t.1 * ⟪V t, U t⟫_ℂ).re := by
            simp [mul_sub, Finset.sum_sub_distrib]
        _ = 1 - 1 := by rw [hμ_sum, htr_re]
        _ = 0 := sub_self 1
    have hterm_eq : ∀ t : Idx, μ t ≠ 0 →
        ((μ t : ℂ) * c t.1) • Matrix.vecMulVec (U t).ofLp (star (V t).ofLp) =
          (μ t : ℂ) • matrixTensorEquiv κ (⨂ₜ[ℂ] i, Cslib.Quantum.pureState (v t.1 i (t.2 i))) := by
      intro t hμne
      have hμ_gap := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        mul_nonneg (hμ0 s) (sub_nonneg.mpr (hre_le s))).mp hgap t (Finset.mem_univ t)
      have hre1 : (c t.1 * ⟪V t, U t⟫_ℂ).re = 1 := by
        have hsub := (mul_eq_zero.mp hμ_gap).resolve_left hμne
        linarith
      have hdiff : ‖c t.1 • U t - V t‖ ^ 2 = 0 := by
        have hinner : RCLike.re ⟪c t.1 • U t, V t⟫_ℂ = 1 := by
          change (⟪c t.1 • U t, V t⟫_ℂ).re = 1
          rw [← Complex.conj_re ⟪c t.1 • U t, V t⟫_ℂ, inner_conj_symm, inner_smul_right]
          exact hre1
        have hU1 : ‖U t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (U t), hU_le t]
        have hnn : 0 ≤ ‖c t.1 • U t - V t‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq (𝕜 := ℂ) (c t.1 • U t) (V t), norm_smul, hc1 t.1, one_mul, hV_eq t,
          hinner] at hnn ⊢
        linarith
      have hcU : c t.1 • U t = V t :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      rw [← pureState_hilbertTensorEquiv_tprod]
      ext p q
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        Cslib.Quantum.pureState_apply, V]
      have hcUp : c t.1 * (U t).ofLp p = (V t).ofLp p := by
        simpa [PiLp.smul_apply] using congrArg (fun x : EuclideanSpace ℂ (∀ i, κ i) ↦ x.ofLp p) hcU
      rw [mul_assoc, ← mul_assoc (c t.1), hcUp]
    let eI := Fintype.equivFin Idx
    refine ⟨Fintype.card Idx, fun k ↦ μ (eI.symm k),
      fun k i ↦ Cslib.Quantum.pureState (v (eI.symm k).1 i ((eI.symm k).2 i)),
      fun k ↦ hμ0 (eI.symm k),
      (Fintype.sum_equiv eI.symm _ _ fun _ ↦ rfl).trans hμ_sum,
      fun k i ↦ Cslib.Quantum.isDensityMatrix_pureState (hv1 _ _ _), ?_⟩
    rw [hρ_rank1]
    symm
    refine (Fintype.sum_equiv eI.symm _
      (fun t : Idx ↦ (μ t : ℂ) •
        matrixTensorEquiv κ (⨂ₜ[ℂ] i, Cslib.Quantum.pureState (v t.1 i (t.2 i))))
      fun _ ↦ rfl).trans (Finset.sum_congr rfl fun t _ ↦ ?_)
    by_cases hμt : μ t = 0
    · simp [hμt]
    · exact (hterm_eq t hμt).symm
  tfae_finish

/-- Finite-dimensional attainment of the complex Schatten-1 projective norm on multipartite
matrices: every `ρ` decomposes into a finite positive-weighted sum of unit-Schatten-1 product
matrices whose weights sum to `schattenOneProjectiveNorm ρ`. -/
theorem exists_optimal_schattenOne_decomp (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (c : Fin r → ℂ) (A : Fin r → ∀ i, Matrix (κ i) (κ i) ℂ),
      (∀ k, 0 < w k) ∧ (∑ k : Fin r, w k = schattenOneProjectiveNorm ρ) ∧
      (∀ k, ‖c k‖ = 1) ∧ (∀ k i, schattenOneSeminorm (A k i) = 1) ∧
      ρ = ∑ k : Fin r, ((w k : ℂ) * c k) • matrixTensorEquiv κ (⨂ₜ[ℂ] i, A k i) := by
  let T := PiTensorProduct.congr (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm)
    ((matrixTensorEquiv κ).symm ρ)
  obtain ⟨r, w, c, X, hw_pos, hw_sum, hc1, hX1, hT_eq⟩ := exists_optimal_projective_decomp T
  refine ⟨r, w, c, fun k i ↦ schattenOneSpaceEquiv (κ i) (X k i), hw_pos, ?_, hc1, hX1, ?_⟩
  · rw [schattenOneProjectiveNorm_eq_projectiveNorm]
    exact hw_sum
  · have hback := congrArg
      (fun Z ↦ matrixTensorEquiv κ (PiTensorProduct.congr (fun i ↦ schattenOneSpaceEquiv (κ i)) Z))
      hT_eq
    have hlhs : matrixTensorEquiv κ
        (PiTensorProduct.congr (fun i ↦ schattenOneSpaceEquiv (κ i)) T) = ρ := by
      rw [congr_schattenOneSpace_symm, LinearEquiv.apply_symm_apply]
    rw [hlhs, map_sum, map_sum] at hback
    simpa [map_smul] using hback

/-- Equivalence of `schattenOneProjectiveNorm` with the paper's density-matrix projective norm
formula (`eq:density-matrix-projective-norm-def`, `main.tex:468`). -/
theorem schattenOneProjectiveNorm_eq_sInf_unit (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) :
    schattenOneProjectiveNorm ρ = sInf { s : ℝ | ∃ (r : ℕ) (c : Fin r → ℂ)
      (A : Fin r → ∀ i, Matrix (κ i) (κ i) ℂ),
      (∀ k i, schattenOneSeminorm (A k i) = 1) ∧
      (∑ k : Fin r, c k • matrixTensorEquiv κ (⨂ₜ[ℂ] i, A k i)) = ρ ∧
      s = ∑ k : Fin r, ‖c k‖ } := by
  set S : Set ℝ := { s : ℝ | ∃ (r : ℕ) (c : Fin r → ℂ)
    (A : Fin r → ∀ i, Matrix (κ i) (κ i) ℂ),
    (∀ k i, schattenOneSeminorm (A k i) = 1) ∧
    (∑ k : Fin r, c k • matrixTensorEquiv κ (⨂ₜ[ℂ] i, A k i)) = ρ ∧
    s = ∑ k : Fin r, ‖c k‖ }
  let T := PiTensorProduct.congr (fun i ↦ (schattenOneSpaceEquiv (κ i)).symm)
    ((matrixTensorEquiv κ).symm ρ)
  obtain ⟨r, w, c, X, hw_pos, hw_sum, hc1, hX1, hT_eq⟩ := exists_optimal_projective_decomp T
  have hmem_opt : schattenOneProjectiveNorm ρ ∈ S := by
    refine ⟨r, fun k ↦ (w k : ℂ) * c k, fun k i ↦ schattenOneSpaceEquiv (κ i) (X k i),
      fun k i ↦ hX1 k i, ?_, ?_⟩
    · have hback := congrArg
        (fun Z ↦ matrixTensorEquiv κ
          (PiTensorProduct.congr (fun i ↦ schattenOneSpaceEquiv (κ i)) Z))
        hT_eq
      have hlhs : matrixTensorEquiv κ
          (PiTensorProduct.congr (fun i ↦ schattenOneSpaceEquiv (κ i)) T) = ρ := by
        rw [congr_schattenOneSpace_symm, LinearEquiv.apply_symm_apply]
      rw [hlhs, map_sum, map_sum] at hback
      simpa [map_smul] using hback.symm
    · rw [schattenOneProjectiveNorm_eq_projectiveNorm, ← hw_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos k).le, hc1 k, mul_one]
  have hlb : ∀ s ∈ S, schattenOneProjectiveNorm ρ ≤ s := by
    rintro s ⟨r', c', A', hA'1, rfl, rfl⟩
    rw [schattenOneProjectiveNorm, map_sum]
    let q := PiTensorProduct.projectiveSeminormOf
      (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))
    refine (seminorm_sum_le q Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [map_smul, LinearEquiv.symm_apply_apply, map_smul_eq_mul]
    calc ‖c' k‖ * q (⨂ₜ[ℂ] i, A' k i)
        ≤ ‖c' k‖ * ∏ i, schattenOneSeminorm (A' k i) :=
          mul_le_mul_of_nonneg_left (PiTensorProduct.projectiveSeminormOf_tprod_le _ _)
            (norm_nonneg _)
      _ = ‖c' k‖ := by simp [hA'1 k]
  exact le_antisymm (le_csInf ⟨_, hmem_opt⟩ hlb)
    (csInf_le ⟨schattenOneProjectiveNorm ρ, hlb⟩ hmem_opt)

/-- **Pure-state density matrix projective norm identity (`main.tex:287`, [JLN20, Remark 12.3])**:
`‖|ψ⟩⟨ψ|‖_{(S_1)^{⊗_π}} = ‖ψ‖_{(ℓ_2)^{⊗_π}}²` for every multipartite pure vector `ψ`. -/
theorem schattenOneProjectiveNorm_pureState (ψ : ⨂[ℂ] i, EuclideanSpace ℂ (κ i)) :
    schattenOneProjectiveNorm (Cslib.Quantum.pureState (hilbertTensorEquiv κ ψ)) =
      projectiveNorm ψ ^ 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨r, w, c, x, hw_pos, hw_sum, hc1, hx1, hψ_eq⟩ := exists_optimal_projective_decomp ψ
    have hcoord : ∀ a : ∀ i, κ i, (hilbertTensorEquiv κ ψ).ofLp a =
        ∑ k : Fin r, ((w k : ℂ) * c k) * ∏ i, (x k i).ofLp (a i) := fun a ↦ by
      rw [hψ_eq, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, hilbertTensorEquiv_tprod_apply]
      rfl
    have hpure : Cslib.Quantum.pureState (hilbertTensorEquiv κ ψ) =
        ∑ p : Fin r × Fin r,
          (((w p.1 : ℂ) * c p.1) * star ((w p.2 : ℂ) * c p.2)) •
            matrixTensorEquiv κ
              (⨂ₜ[ℂ] i, Matrix.vecMulVec (x p.1 i).ofLp (star (x p.2 i).ofLp)) := by
      ext a b
      rw [Cslib.Quantum.pureState_apply, hcoord a, hcoord b, Matrix.sum_apply,
        Fintype.sum_prod_type, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, matrixTensorEquiv_tprod_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, map_mul, map_prod,
        Finset.prod_mul_distrib]
      ring
    rw [hpure, schattenOneProjectiveNorm, map_sum]
    let q := PiTensorProduct.projectiveSeminormOf
      (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))
    refine (seminorm_sum_le q Finset.univ _).trans ?_
    calc ∑ p : Fin r × Fin r,
          q ((matrixTensorEquiv κ).symm ((((w p.1 : ℂ) * c p.1) * star ((w p.2 : ℂ) * c p.2)) •
            matrixTensorEquiv κ
              (⨂ₜ[ℂ] i, Matrix.vecMulVec (x p.1 i).ofLp (star (x p.2 i).ofLp))))
        = ∑ p : Fin r × Fin r,
          w p.1 * w p.2 * q (⨂ₜ[ℂ] i, Matrix.vecMulVec (x p.1 i).ofLp (star (x p.2 i).ofLp)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_smul, LinearEquiv.symm_apply_apply, map_smul_eq_mul, norm_mul, norm_star,
            norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hw_pos p.1).le, Real.norm_of_nonneg (hw_pos p.2).le,
            hc1 p.1, hc1 p.2, mul_one, mul_one]
      _ ≤ ∑ p : Fin r × Fin r, w p.1 * w p.2 * 1 := by
          refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (hw_pos p.1).le (hw_pos p.2).le)
          refine (PiTensorProduct.projectiveSeminormOf_tprod_le _ _).trans_eq ?_
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [schattenOneSeminorm_vecMulVec, hx1 p.1 i, hx1 p.2 i, mul_one]
      _ = (∑ k : Fin r, w k) ^ 2 := by
          simp_rw [mul_one]
          rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only
          rw [← Finset.mul_sum]
      _ = projectiveNorm ψ ^ 2 := by rw [hw_sum]
  · obtain ⟨f, hf_norm, hfψ⟩ := exists_dual_vector'' ℂ ψ
    obtain ⟨φ, hφ⟩ : ∃ φ : ⨂[ℂ] i, EuclideanSpace ℂ (κ i),
        ∀ T, ⟪hilbertTensorEquiv κ φ, hilbertTensorEquiv κ T⟫_ℂ = f T := by
      let L : EuclideanSpace ℂ (∀ i, κ i) →L[ℂ] ℂ :=
        (f.toLinearMap.comp (hilbertTensorEquiv κ).symm.toLinearMap).toContinuousLinearMap
      refine ⟨(hilbertTensorEquiv κ).symm ((InnerProductSpace.toDual ℂ _).symm L), fun T ↦ ?_⟩
      rw [LinearEquiv.apply_symm_apply, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
      simp [L]
    have hφ_inj : injectiveNorm φ ≤ 1 := by
      rw [injectiveNorm_eq_sSup_inner]
      refine csSup_le ⟨_, 0, fun _ ↦ by simp, rfl⟩ ?_
      rintro r ⟨u, hu, rfl⟩
      rw [← inner_conj_symm, RCLike.norm_conj, hφ]
      calc ‖f (⨂ₜ[ℂ] i, u i)‖ ≤ ‖f‖ * ‖⨂ₜ[ℂ] i, u i‖ := f.le_opNorm _
        _ ≤ 1 * ∏ i, ‖u i‖ := by
            rw [PiTensorProduct.norm_tprod]
            exact mul_le_mul_of_nonneg_right hf_norm (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left
            (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hu i)) zero_le_one
        _ = 1 := one_mul 1
    let ρ := Cslib.Quantum.pureState (hilbertTensorEquiv κ ψ)
    have hquad_le : ∀ A : ∀ i, Matrix (κ i) (κ i) ℂ,
        ‖⟪hilbertTensorEquiv κ φ,
            (matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i)).toEuclideanLin (hilbertTensorEquiv κ φ)⟫_ℂ‖ ≤
          ∏ i, schattenOneSeminorm (A i) := by
      intro A
      choose σ u v hσ0 hσsum hv1 hu1 _ hA_svd using
        fun i ↦ exists_svd_vecMulVec_decomp (A i)
      have hexp : matrixTensorEquiv κ (⨂ₜ[ℂ] i, A i) =
          ∑ g : ∀ i, Fin (Fintype.card (κ i)),
            (((∏ i, σ i (g i)) : ℝ) : ℂ) •
              Matrix.vecMulVec (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u i (g i))).ofLp
                (star (hilbertTensorEquiv κ (⨂ₜ[ℂ] i, v i (g i))).ofLp) := by
        ext p q
        simp only [matrixTensorEquiv_tprod_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.star_apply, hilbertTensorEquiv_tprod_apply, Complex.star_def,
          map_prod, Complex.ofReal_prod]
        have hfac : ∀ i, A i (p i) (q i) =
            ∑ j : Fin (Fintype.card (κ i)),
              (σ i j : ℂ) * ((u i j).ofLp (p i) * starRingEnd ℂ ((v i j).ofLp (q i))) := fun i ↦ by
          rw [hA_svd i]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
        simp_rw [hfac]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp_rw [Finset.prod_mul_distrib]
      rw [hexp, map_sum, LinearMap.sum_apply, inner_sum]
      refine (norm_sum_le _ _).trans ?_
      have hprod_eq : ∏ i, schattenOneSeminorm (A i) =
          ∑ g : ∀ i, Fin (Fintype.card (κ i)), ∏ i, σ i (g i) := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_congr rfl fun i _ ↦ (hσsum i).symm
      rw [hprod_eq]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_vecMulVec,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
        norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hσ0 i (g i))]
      have h1 : ‖⟪hilbertTensorEquiv κ (⨂ₜ[ℂ] i, v i (g i)), hilbertTensorEquiv κ φ⟫_ℂ‖ ≤ 1 := by
        have hle : ‖⟪hilbertTensorEquiv κ (⨂ₜ[ℂ] i, v i (g i)), hilbertTensorEquiv κ φ⟫_ℂ‖ ≤
            injectiveNorm φ := by
          rw [injectiveNorm_eq_sSup_inner]
          refine le_csSup ?_ ⟨fun i ↦ v i (g i), fun i ↦ (hv1 i (g i)).le, rfl⟩
          refine ⟨‖hilbertTensorEquiv κ φ‖, ?_⟩
          rintro r ⟨z, hz, rfl⟩
          calc ‖⟪hilbertTensorEquiv κ (⨂ₜ[ℂ] i, z i), hilbertTensorEquiv κ φ⟫_ℂ‖
              ≤ ‖hilbertTensorEquiv κ (⨂ₜ[ℂ] i, z i)‖ * ‖hilbertTensorEquiv κ φ‖ :=
                norm_inner_le_norm _ _
            _ ≤ 1 * ‖hilbertTensorEquiv κ φ‖ := by
                rw [norm_hilbertTensorEquiv_tprod]
                exact mul_le_mul_of_nonneg_right
                  (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hz i)) (norm_nonneg _)
            _ = ‖hilbertTensorEquiv κ φ‖ := one_mul _
        exact hle.trans hφ_inj
      have h2 : ‖⟪hilbertTensorEquiv κ φ, hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u i (g i))⟫_ℂ‖ ≤ 1 := by
        rw [← inner_conj_symm, RCLike.norm_conj]
        have hle : ‖⟪hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u i (g i)), hilbertTensorEquiv κ φ⟫_ℂ‖ ≤
            injectiveNorm φ := by
          rw [injectiveNorm_eq_sSup_inner]
          refine le_csSup ?_ ⟨fun i ↦ u i (g i), fun i ↦ hu1 i (g i), rfl⟩
          refine ⟨‖hilbertTensorEquiv κ φ‖, ?_⟩
          rintro r ⟨z, hz, rfl⟩
          calc ‖⟪hilbertTensorEquiv κ (⨂ₜ[ℂ] i, z i), hilbertTensorEquiv κ φ⟫_ℂ‖
              ≤ ‖hilbertTensorEquiv κ (⨂ₜ[ℂ] i, z i)‖ * ‖hilbertTensorEquiv κ φ‖ :=
                norm_inner_le_norm _ _
            _ ≤ 1 * ‖hilbertTensorEquiv κ φ‖ := by
                rw [norm_hilbertTensorEquiv_tprod]
                exact mul_le_mul_of_nonneg_right
                  (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hz i)) (norm_nonneg _)
            _ = ‖hilbertTensorEquiv κ φ‖ := one_mul _
        exact hle.trans hφ_inj
      have hmul1 : ‖⟪hilbertTensorEquiv κ (⨂ₜ[ℂ] i, v i (g i)), hilbertTensorEquiv κ φ⟫_ℂ‖ *
          ‖⟪hilbertTensorEquiv κ φ, hilbertTensorEquiv κ (⨂ₜ[ℂ] i, u i (g i))⟫_ℂ‖ ≤ 1 :=
        (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ hσ0 i (g i)) hmul1
    let evalQuad : Matrix (∀ i, κ i) (∀ i, κ i) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M ↦ ⟪hilbertTensorEquiv κ φ, M.toEuclideanLin (hilbertTensorEquiv κ φ)⟫_ℂ
        map_add' := fun M N ↦ by simp [map_add, inner_add_right]
        map_smul' := fun c M ↦ by simp [map_smul, inner_smul_right] }
    let g : MultilinearMap (RingHom.id ℂ) (fun i ↦ Matrix (κ i) (κ i) ℂ) ℂ :=
      (evalQuad.comp (matrixTensorEquiv κ).toLinearMap).compMultilinearMap (PiTensorProduct.tprod ℂ)
    have hlift := PiTensorProduct.seminorm_lift_le
      (fun i ↦ schattenOneSeminorm (𝕜 := ℂ) (κ₁ := κ i) (κ₂ := κ i))
      (normSeminorm ℂ ℂ) g (C := 1) zero_le_one (fun A ↦ by
        simpa [g, evalQuad] using hquad_le A) ((matrixTensorEquiv κ).symm ρ)
    have hg_eq : PiTensorProduct.lift g ((matrixTensorEquiv κ).symm ρ) = evalQuad ρ := by
      have heq : PiTensorProduct.lift g = evalQuad.comp (matrixTensorEquiv κ).toLinearMap := by
        apply PiTensorProduct.ext; ext A; simp [g]
      rw [heq]; simp
    have hevalρ : ‖evalQuad ρ‖ = projectiveNorm ψ ^ 2 := by
      dsimp only [evalQuad, ρ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [pureState_eq_vecMulVec, toEuclideanLin_vecMulVec, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, inner_smul_right, norm_mul,
        ← inner_conj_symm (hilbertTensorEquiv κ ψ) (hilbertTensorEquiv κ φ), RCLike.norm_conj,
        hφ ψ, hfψ, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg ψ), sq]
      rfl
    rw [hg_eq] at hlift
    simpa [schattenOneProjectiveNorm, hevalρ] using hlift

end MixedStateSeparability

end Papers.arxiv_2508_07933
