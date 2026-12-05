module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Read-Only Opacity and
   Restricted-Access Inference on Quantum Memories via U-QRAM", arXiv:2512.18526,
   https://arxiv.org/abs/2512.18526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Definitions for Read-Only Opacity on Quantum Memories via U-QRAM

This module defines the finite-dimensional quantum-information carriers used in the
formalization of Leonardo Bohac, *"Read-Only Opacity and Restricted-Access Inference on Quantum
Memories via U-QRAM"* (`arXiv:2512.18526`), building directly on `Cslib.Quantum`
(`IsDensityMatrix`, `pureState`, `ket`, `prodState`, `partialTraceRight`, `POVM`) and `Mathlib`
matrix theory.

## Main definitions

* `Addr`, `TruthTable`, `Accessible`: register index types for the `n`-qubit address register `A`,
  the `2^n`-qubit memory register `M` in the truth-table basis, and the accessible system
  `S = A ⊗ D ⊗ R` (`main.tex`, Section 2.1 and Section 3.1).
* `tensorId`, `idTensor`, `IsCompletelyPositive`, `CPTPMap`: finite-dimensional completely
  positive trace-preserving (CPTP) maps and their tensor extensions `E ⊗ Id` and `Id ⊗ F`.
* `IsSeparableState`, `IsEntanglementBreaking`: separable bipartite density operators and
  entanglement-breaking channels (`main.tex`, Corollary 4.3).
* `uqramUnitary`, `controlledReadUnitary`, `extendedUqramUnitary`, `phaseOracle`, `ketPlus`,
  `ketMinus`: the U-QRAM read unitary (`def:uqram`), controlled decomposition (`lem:controlled`),
  and phase-kickback states/oracles (`lem:phase`).
* `ReadOnlyProtocol`: a general `t`-query read-only protocol with joint CPTP evolution
  `jointChannel`, induced memory-to-accessible channel `inducedChannel`, induced state
  `inducedState`, and basis outputs `basisInducedState` (`main.tex`, Section 3.1).
* `truthTableProb`, `truthTablePMF`, `totalVariation`: truth-table diagonal probabilities and
  total-variation distance (`main.tex`, Section 4.1 and Remark 4.5).
-/

public section

namespace Papers.arxiv_2512_18526

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker Cslib.Probability.PMF

/-! ### Register index types -/

/-- The computational basis of the `n`-qubit address register `A`, with `N = 2^n` addresses
(`main.tex`, Section 2.1). -/
abbrev Addr (n : ℕ) : Type := Fin (2 ^ n)

/-- The computational ("truth-table") basis `{0, 1}^N` of the `N`-qubit memory register `M`,
where `N = 2^n` (`main.tex`, Section 2.1). -/
abbrev TruthTable (n : ℕ) : Type := Addr n → Bool

/-- The accessible system `S = A ⊗ D ⊗ R` consisting of the `n`-qubit address register `A`,
the 1-qubit data register `D`, and an arbitrary finite-dimensional ancilla `R`
(`main.tex`, Section 3.1). -/
abbrev Accessible (n : ℕ) (R : Type*) : Type _ := (Addr n × Bool) × R

/-! ### Pure basis projectors -/

/-- The pure state projector `|x⟩⟨x|` equals the matrix unit `Matrix.single x x 1`. -/
lemma pureState_ket_eq_single {ι : Type*} [DecidableEq ι] (x : ι) :
    pureState (ket x) = Matrix.single x x (1 : ℂ) := by
  ext i j
  rw [pureState_apply, ket_apply, ket_apply, Matrix.single]
  by_cases hi : i = x
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · by_cases hj : j = x
    · subst hj; simp [hi, Ne.symm hi]
    · simp [hi, Ne.symm hi]

/-- The trace of `|x⟩⟨x| * ρ` is the diagonal entry `ρ x x`. -/
lemma trace_pureState_ket_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι)
    (ρ : Matrix ι ι ℂ) : (pureState (ket x) * ρ).trace = ρ x x := by
  rw [pureState_ket_eq_single]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ x)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hi]
  · intro h; exact (h (Finset.mem_univ x)).elim

/-! ### Tensor extensions and CPTP maps -/

/-- Block-wise tensor extension `(E ⊗ Id_γ)` of a linear map `E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ`
to bipartite matrices on `ι × γ`. -/
noncomputable def tensorId {ι κ γ : Type*} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (ι × γ) (ι × γ) ℂ →ₗ[ℂ] Matrix (κ × γ) (κ × γ) ℂ where
  toFun X := Matrix.of fun p q ↦ E (X.submatrix (·, p.2) (·, q.2)) p.1 q.1
  map_add' X Y := by
    ext ⟨k₁, g₁⟩ ⟨k₂, g₂⟩
    have hsub : (X + Y).submatrix (·, g₁) (·, g₂) =
        X.submatrix (·, g₁) (·, g₂) + Y.submatrix (·, g₁) (·, g₂) := rfl
    simp [hsub]
  map_smul' c X := by
    ext ⟨k₁, g₁⟩ ⟨k₂, g₂⟩
    have hsub : (c • X).submatrix (·, g₁) (·, g₂) = c • X.submatrix (·, g₁) (·, g₂) := rfl
    simp [hsub]

/-- Entrywise evaluation of `(E ⊗ Id_γ)(X)`. -/
lemma tensorId_apply {ι κ γ : Type*} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (ι × γ) (ι × γ) ℂ) (k₁ k₂ : κ) (g₁ g₂ : γ) :
    tensorId E X (k₁, g₁) (k₂, g₂) = E (X.submatrix (·, g₁) (·, g₂)) k₁ k₂ := by
  rfl

/-- Block-wise tensor extension `(Id_γ ⊗ E)` of a linear map `E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ`
to bipartite matrices on `γ × ι`. -/
noncomputable def idTensor {γ ι κ : Type*} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (γ × ι) (γ × ι) ℂ →ₗ[ℂ] Matrix (γ × κ) (γ × κ) ℂ where
  toFun X := Matrix.of fun p q ↦ E (X.submatrix (p.1, ·) (q.1, ·)) p.2 q.2
  map_add' X Y := by
    ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩
    have hsub : (X + Y).submatrix (g₁, ·) (g₂, ·) =
        X.submatrix (g₁, ·) (g₂, ·) + Y.submatrix (g₁, ·) (g₂, ·) := rfl
    simp [hsub]
  map_smul' c X := by
    ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩
    have hsub : (c • X).submatrix (g₁, ·) (g₂, ·) = c • X.submatrix (g₁, ·) (g₂, ·) := rfl
    simp [hsub]

/-- Entrywise evaluation of `(Id_γ ⊗ E)(X)`. -/
lemma idTensor_apply {γ ι κ : Type*} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (γ × ι) (γ × ι) ℂ) (g₁ g₂ : γ) (k₁ k₂ : κ) :
    idTensor E X (g₁, k₁) (g₂, k₂) = E (X.submatrix (g₁, ·) (g₂, ·)) k₁ k₂ := by
  rfl

/-- Action of `E ⊗ Id_γ` on Kronecker products. -/
lemma tensorId_kronecker {ι κ γ : Type*} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix γ γ ℂ) :
    tensorId E (A ⊗ₖ B) = E A ⊗ₖ B := by
  ext ⟨k₁, g₁⟩ ⟨k₂, g₂⟩
  rw [tensorId_apply]
  have hsub : (A ⊗ₖ B).submatrix (·, g₁) (·, g₂) = B g₁ g₂ • A := by
    ext i₁ i₂
    simp [kroneckerMap_apply, mul_comm]
  rw [hsub, map_smul]
  simp [kroneckerMap_apply, mul_comm]

/-- Action of `Id_γ ⊗ E` on Kronecker products. -/
lemma idTensor_kronecker {γ ι κ : Type*} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (A : Matrix γ γ ℂ) (B : Matrix ι ι ℂ) :
    idTensor E (A ⊗ₖ B) = A ⊗ₖ E B := by
  ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩
  rw [idTensor_apply]
  have hsub : (A ⊗ₖ B).submatrix (g₁, ·) (g₂, ·) = A g₁ g₂ • B := by
    ext i₁ i₂
    simp [kroneckerMap_apply]
  rw [hsub, map_smul]
  simp [kroneckerMap_apply]

/-- `Id ⊗ Id_γ = Id`. -/
lemma tensorId_id {ι γ : Type*} :
    tensorId (γ := γ) (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  ext X ⟨i₁, g₁⟩ ⟨i₂, g₂⟩
  rfl

/-- `Id_γ ⊗ Id = Id`. -/
lemma idTensor_id {γ ι : Type*} :
    idTensor (γ := γ) (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  ext X ⟨g₁, i₁⟩ ⟨g₂, i₂⟩
  rfl

/-- Functoriality of `tensorId` under composition. -/
lemma tensorId_comp {ι κ μ γ : Type*} (F : Matrix κ κ ℂ →ₗ[ℂ] Matrix μ μ ℂ)
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    tensorId (γ := γ) (F ∘ₗ E) = tensorId (γ := γ) F ∘ₗ tensorId (γ := γ) E := by
  ext X ⟨m₁, g₁⟩ ⟨m₂, g₂⟩
  simp only [LinearMap.comp_apply, tensorId_apply]
  have hsub : (tensorId E X).submatrix (·, g₁) (·, g₂) = E (X.submatrix (·, g₁) (·, g₂)) := rfl
  rw [hsub]

/-- Functoriality of `idTensor` under composition. -/
lemma idTensor_comp {γ ι κ μ : Type*} (F : Matrix κ κ ℂ →ₗ[ℂ] Matrix μ μ ℂ)
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    idTensor (γ := γ) (F ∘ₗ E) = idTensor (γ := γ) F ∘ₗ idTensor (γ := γ) E := by
  ext X ⟨g₁, m₁⟩ ⟨g₂, m₂⟩
  simp only [LinearMap.comp_apply, idTensor_apply]
  have hsub : (idTensor E X).submatrix (g₁, ·) (g₂, ·) = E (X.submatrix (g₁, ·) (g₂, ·)) := rfl
  rw [hsub]

/-- Any bipartite matrix on finite index types decomposes as a finite sum of Kronecker products
of matrix units. -/
lemma eq_sum_single_kronecker_single {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] [DecidableEq γ] (X : Matrix (ι × γ) (ι × γ) ℂ) :
    X = ∑ i₁ : ι, ∑ i₂ : ι, ∑ g₁ : γ, ∑ g₂ : γ,
      X (i₁, g₁) (i₂, g₂) • (Matrix.single i₁ i₂ (1 : ℂ) ⊗ₖ Matrix.single g₁ g₂ (1 : ℂ)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
    Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single d]
        · simp
        · intro g₂ _ hg₂
          simp [hg₂]
        · intro h; exact (h (Finset.mem_univ d)).elim
      · intro g₁ _ hg₁
        refine Finset.sum_eq_zero fun g₂ _ ↦ ?_
        simp [hg₁]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro i₂ _ hi₂
      refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun g₂ _ ↦ ?_
      simp [hi₂]
    · intro h; exact (h (Finset.mem_univ c)).elim
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun g₁ _ ↦
      Finset.sum_eq_zero fun g₂ _ ↦ ?_
    simp [hi₁]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Operations on disjoint subsystems commute: `(Id ⊗ F) ∘ (E ⊗ Id) = (E ⊗ Id) ∘ (Id ⊗ F)`. -/
lemma idTensor_tensorId_comm {ι κ μ ν : Type*} [Finite ι] [Finite μ]
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (F : Matrix μ μ ℂ →ₗ[ℂ] Matrix ν ν ℂ)
    (X : Matrix (ι × μ) (ι × μ) ℂ) :
    idTensor F (tensorId E X) = tensorId E (idTensor F X) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite μ
  conv_lhs => rw [eq_sum_single_kronecker_single X]
  conv_rhs => rw [eq_sum_single_kronecker_single X]
  simp only [map_sum, map_smul, tensorId_kronecker, idTensor_kronecker]

/-- Complete positivity of a linear map between finite-dimensional complex matrix algebras:
`(E ⊗ Id_k)` preserves positive semidefiniteness for every finite ancilla dimension `k`. -/
@[expose] def IsCompletelyPositive {ι κ : Type*} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ), X.PosSemidef → (tensorId E X).PosSemidef

/-- Complete positivity implies preservation of positive semidefiniteness when tensored with an
arbitrary finite-dimensional reference system `γ`. -/
lemma IsCompletelyPositive.tensorId_posSemidef {ι κ γ : Type*} [Finite γ]
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hE : IsCompletelyPositive E)
    {X : Matrix (ι × γ) (ι × γ) ℂ} (hX : X.PosSemidef) :
    (tensorId E X).PosSemidef := by
  have := Fintype.ofFinite γ
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let X' : Matrix (ι × Fin (Fintype.card γ)) (ι × Fin (Fintype.card γ)) ℂ :=
    X.submatrix (Prod.map id e.symm) (Prod.map id e.symm)
  have hX' : X'.PosSemidef := hX.submatrix (Prod.map id e.symm)
  have hEX' : (tensorId E X').PosSemidef := hE (Fintype.card γ) X' hX'
  have hEq : tensorId E X = (tensorId E X').submatrix (Prod.map id e) (Prod.map id e) := by
    ext ⟨k₁, g₁⟩ ⟨k₂, g₂⟩
    simp only [tensorId_apply, Matrix.submatrix_apply, Prod.map_apply, id_eq]
    have hsub : X'.submatrix (·, e g₁) (·, e g₂) = X.submatrix (·, g₁) (·, g₂) := by
      ext i₁ i₂
      simp [X']
    rw [hsub]
  rw [hEq]
  exact hEX'.submatrix (Prod.map id e)

/-- Complete positivity implies positivity (taking `k = 1`). -/
lemma IsCompletelyPositive.posSemidef {ι κ : Type*} {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hE : IsCompletelyPositive E) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (E X).PosSemidef := by
  let X' : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := X.submatrix Prod.fst Prod.fst
  have hX' : X'.PosSemidef := hX.submatrix Prod.fst
  have hEX' : (tensorId E X').PosSemidef := hE 1 X' hX'
  have hEq : E X = (tensorId E X').submatrix (·, 0) (·, 0) := by
    ext k₁ k₂
    simp only [Matrix.submatrix_apply, tensorId_apply]
    have hsub : X'.submatrix (·, (0 : Fin 1)) (·, (0 : Fin 1)) = X := rfl
    rw [hsub]
  rw [hEq]
  exact hEX'.submatrix (·, 0)

/-- A finite-dimensional completely positive, trace-preserving (CPTP) map (quantum channel)
from `Matrix ι ι ℂ` to `Matrix κ κ ℂ`. -/
@[ext]
structure CPTPMap (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The underlying `ℂ`-linear map on operators. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  /-- Complete positivity of `toLinearMap`. -/
  isCompletelyPositive : IsCompletelyPositive toLinearMap
  /-- Trace preservation of `toLinearMap`. -/
  trace_preserving : ∀ X : Matrix ι ι ℂ, (toLinearMap X).trace = X.trace

instance {ι κ : Type*} [Fintype ι] [Fintype κ] :
    FunLike (CPTPMap ι κ) (Matrix ι ι ℂ) (Matrix κ κ ℂ) where
  coe E := E.toLinearMap
  coe_injective E₁ E₂ h := by
    cases E₁; cases E₂; congr
    exact DFunLike.coe_injective h

/-- Coercion of `E.toLinearMap` agrees with `FunLike` application of `E`. -/
lemma CPTPMap.coe_toLinearMap {ι κ : Type*} [Fintype ι] [Fintype κ] (E : CPTPMap ι κ) :
    (E.toLinearMap : Matrix ι ι ℂ → Matrix κ κ ℂ) = E := by
  rfl

/-- Additivity of a CPTP map. -/
lemma CPTPMap.map_add {ι κ : Type*} [Fintype ι] [Fintype κ] (E : CPTPMap ι κ)
    (X Y : Matrix ι ι ℂ) : E (X + Y) = E X + E Y :=
  E.toLinearMap.map_add X Y

/-- Complex homogeneity of a CPTP map. -/
lemma CPTPMap.map_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (E : CPTPMap ι κ)
    (c : ℂ) (X : Matrix ι ι ℂ) : E (c • X) = c • E X :=
  E.toLinearMap.map_smul c X

/-- Finite-sum linearity of a CPTP map. -/
lemma CPTPMap.map_sum {ι κ α : Type*} [Fintype ι] [Fintype κ] (E : CPTPMap ι κ)
    (s : Finset α) (f : α → Matrix ι ι ℂ) : E (∑ a ∈ s, f a) = ∑ a ∈ s, E (f a) :=
  _root_.map_sum E.toLinearMap f s

/-- Trace preservation written with `FunLike` application. -/
lemma CPTPMap.trace_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (E : CPTPMap ι κ)
    (X : Matrix ι ι ℂ) : (E X).trace = X.trace :=
  E.trace_preserving X

/-- Every CPTP map preserves positive semidefiniteness. -/
lemma CPTPMap.posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ] (E : CPTPMap ι κ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : (E ρ).PosSemidef :=
  E.isCompletelyPositive.posSemidef hρ

/-- Every CPTP map preserves density matrices. -/
lemma CPTPMap.isDensityMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (E : CPTPMap ι κ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (E ρ) where
  posSemidef := E.posSemidef hρ.posSemidef
  trace_eq_one := by rw [E.trace_apply, hρ.trace_eq_one]

/-- The identity CPTP map. -/
noncomputable def CPTPMap.id (ι : Type*) [Fintype ι] : CPTPMap ι ι where
  toLinearMap := LinearMap.id
  isCompletelyPositive _ _ hX := by rwa [tensorId_id]
  trace_preserving _ := rfl

/-- Evaluation of the identity CPTP map. -/
@[simp]
lemma CPTPMap.id_apply {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    CPTPMap.id ι X = X := by
  rfl

/-- Composition of CPTP maps. -/
noncomputable def CPTPMap.comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (F : CPTPMap κ μ) (E : CPTPMap ι κ) : CPTPMap ι μ where
  toLinearMap := F.toLinearMap ∘ₗ E.toLinearMap
  isCompletelyPositive k X hX := by
    rw [tensorId_comp]
    exact F.isCompletelyPositive k _ (E.isCompletelyPositive k X hX)
  trace_preserving X := by
    change (F (E X)).trace = X.trace
    rw [F.trace_apply, E.trace_apply]

/-- Evaluation of a composition of CPTP maps. -/
@[simp]
lemma CPTPMap.comp_apply {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (F : CPTPMap κ μ) (E : CPTPMap ι κ) (X : Matrix ι ι ℂ) :
    (F.comp E) X = F (E X) := by
  rfl

/-- Tensor extension `E ⊗ Id_γ` of a CPTP map `E`. -/
noncomputable def CPTPMap.tensorId {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : CPTPMap ι κ) (γ : Type*) [Fintype γ] : CPTPMap (ι × γ) (κ × γ) where
  toLinearMap := Papers.arxiv_2512_18526.tensorId E.toLinearMap
  isCompletelyPositive k X hX := by
    let e := Equiv.prodAssoc ι γ (Fin k)
    let e' := Equiv.prodAssoc κ γ (Fin k)
    let Y : Matrix (ι × (γ × Fin k)) (ι × (γ × Fin k)) ℂ := X.submatrix e.symm e.symm
    have hY : Y.PosSemidef := hX.submatrix e.symm
    have hEY : (Papers.arxiv_2512_18526.tensorId E.toLinearMap Y).PosSemidef :=
      E.isCompletelyPositive.tensorId_posSemidef hY
    have hEq : Papers.arxiv_2512_18526.tensorId
          (Papers.arxiv_2512_18526.tensorId (γ := γ) E.toLinearMap) X =
        (Papers.arxiv_2512_18526.tensorId E.toLinearMap Y).submatrix e' e' := by
      ext ⟨⟨k₁, g₁⟩, j₁⟩ ⟨⟨k₂, g₂⟩, j₂⟩
      simp only [tensorId_apply, Matrix.submatrix_apply, e', Equiv.prodAssoc_apply]
      have hsub : (X.submatrix (·, j₁) (·, j₂)).submatrix (·, g₁) (·, g₂) =
          Y.submatrix (·, (g₁, j₁)) (·, (g₂, j₂)) := rfl
      rw [hsub]
    rw [hEq]
    exact hEY.submatrix e'
  trace_preserving X := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simpa [Matrix.trace, Matrix.diag_apply, tensorId_apply] using
      E.trace_preserving (X.submatrix (·, g) (·, g))

/-- Underlying linear map of `E.tensorId γ`. -/
@[simp]
lemma CPTPMap.tensorId_toLinearMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : CPTPMap ι κ) (γ : Type*) [Fintype γ] :
    (E.tensorId γ).toLinearMap = Papers.arxiv_2512_18526.tensorId E.toLinearMap := by
  rfl

/-- Evaluation of `E.tensorId γ` on an operator `X`. -/
lemma CPTPMap.tensorId_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : CPTPMap ι κ) (γ : Type*) [Fintype γ] (X : Matrix (ι × γ) (ι × γ) ℂ) :
    (E.tensorId γ) X = Papers.arxiv_2512_18526.tensorId E.toLinearMap X := by
  rfl

/-- Tensor extension `Id_γ ⊗ E` of a CPTP map `E`. -/
noncomputable def CPTPMap.idTensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ : Type*) [Fintype γ] (E : CPTPMap ι κ) : CPTPMap (γ × ι) (γ × κ) where
  toLinearMap := Papers.arxiv_2512_18526.idTensor E.toLinearMap
  isCompletelyPositive k X hX := by
    let s₁ : (ι × (γ × Fin k)) ≃ ((γ × ι) × Fin k) :=
      { toFun := fun ⟨i, g, j⟩ ↦ ⟨⟨g, i⟩, j⟩
        invFun := fun ⟨⟨g, i⟩, j⟩ ↦ ⟨i, g, j⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let s₂ : ((γ × κ) × Fin k) ≃ (κ × (γ × Fin k)) :=
      { toFun := fun ⟨⟨g, k'⟩, j⟩ ↦ ⟨k', g, j⟩
        invFun := fun ⟨k', g, j⟩ ↦ ⟨⟨g, k'⟩, j⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    let Y : Matrix (ι × (γ × Fin k)) (ι × (γ × Fin k)) ℂ := X.submatrix s₁ s₁
    have hY : Y.PosSemidef := hX.submatrix s₁
    have hEY : (Papers.arxiv_2512_18526.tensorId E.toLinearMap Y).PosSemidef :=
      E.isCompletelyPositive.tensorId_posSemidef hY
    have hEq : Papers.arxiv_2512_18526.tensorId
          (Papers.arxiv_2512_18526.idTensor (γ := γ) E.toLinearMap) X =
        (Papers.arxiv_2512_18526.tensorId E.toLinearMap Y).submatrix s₂ s₂ := by
      ext ⟨⟨g₁, k₁⟩, j₁⟩ ⟨⟨g₂, k₂⟩, j₂⟩
      simp only [tensorId_apply, idTensor_apply, Matrix.submatrix_apply, s₂, Equiv.coe_fn_mk]
      have hsub : (X.submatrix (·, j₁) (·, j₂)).submatrix (g₁, ·) (g₂, ·) =
          Y.submatrix (·, (g₁, j₁)) (·, (g₂, j₂)) := rfl
      rw [hsub]
    rw [hEq]
    exact hEY.submatrix s₂
  trace_preserving X := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simpa [Matrix.trace, Matrix.diag_apply, idTensor_apply] using
      E.trace_preserving (X.submatrix (g, ·) (g, ·))

/-- Underlying linear map of `CPTPMap.idTensor γ E`. -/
@[simp]
lemma CPTPMap.idTensor_toLinearMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ : Type*) [Fintype γ] (E : CPTPMap ι κ) :
    (CPTPMap.idTensor γ E).toLinearMap = Papers.arxiv_2512_18526.idTensor E.toLinearMap := by
  rfl

/-- Evaluation of `CPTPMap.idTensor γ E` on an operator `X`. -/
lemma CPTPMap.idTensor_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (γ : Type*) [Fintype γ] (E : CPTPMap ι κ) (X : Matrix (γ × ι) (γ × ι) ℂ) :
    (CPTPMap.idTensor γ E) X = Papers.arxiv_2512_18526.idTensor E.toLinearMap X := by
  rfl

/-- The linear map associated to a finite family of Kraus operators. -/
noncomputable def krausLinearMap {ι κ α : Type*} [Fintype ι] (s : Finset α)
    (K : α → Matrix κ ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := ∑ a ∈ s, K a * X * (K a)ᴴ
  map_add' X Y := by
    simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- A finite Kraus family satisfying `∑ a ∈ s, (K a)ᴴ * K a = 1` defines a CPTP map. -/
noncomputable def CPTPMap.ofKraus {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (s : Finset α) (K : α → Matrix κ ι ℂ) (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) :
    CPTPMap ι κ where
  toLinearMap := krausLinearMap s K
  isCompletelyPositive k X hX := by
    have hEq : Papers.arxiv_2512_18526.tensorId (krausLinearMap s K) X =
        ∑ a ∈ s, (K a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
          (K a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ := by
      ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
      simp only [tensorId_apply, krausLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      have hL : ∀ p : ι × Fin k,
          ((K a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X) (k₁, j₁) p =
            ∑ i₁ : ι, K a k₁ i₁ * X (i₁, j₁) p := fun p ↦ by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.sum_eq_single j₁]
        · simp [kroneckerMap_apply]
        · intro j _ hj; simp [kroneckerMap_apply, Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ j₁)).elim
      symm
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hL]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_eq_single j₂]
      · simp [Matrix.mul_apply, kroneckerMap_apply, Matrix.submatrix_apply]
      · intro j _ hj; simp [kroneckerMap_apply, hj]
      · intro h; exact (h (Finset.mem_univ j₂)).elim
    rw [hEq]
    have hterm : ∀ a ∈ s,
        ((K a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
          (K a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ).PosSemidef := fun a _ ↦
      hX.mul_mul_conjTranspose_same (K a ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
    exact Finset.sum_induction _ (fun M : Matrix (κ × Fin k) (κ × Fin k) ℂ ↦ M.PosSemidef)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero hterm
  trace_preserving X := by
    change (∑ a ∈ s, K a * X * (K a)ᴴ).trace = X.trace
    rw [Matrix.trace_sum]
    have hterm : ∀ a ∈ s, (K a * X * (K a)ᴴ).trace = ((K a)ᴴ * K a * X).trace := fun a _ ↦ by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- Action of a Kraus-form CPTP map. -/
lemma CPTPMap.ofKraus_apply {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (s : Finset α) (K : α → Matrix κ ι ℂ) (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) (X : Matrix ι ι ℂ) :
    CPTPMap.ofKraus s K hK X = ∑ a ∈ s, K a * X * (K a)ᴴ := by
  rfl

/-- Unitary conjugation `X ↦ U * X * Uᴴ` as a CPTP map. -/
noncomputable def CPTPMap.ofUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) : CPTPMap ι ι :=
  CPTPMap.ofKraus {()} (fun _ ↦ U) (by
    rw [Finset.sum_singleton]
    have h := (Matrix.mem_unitaryGroup_iff').mp hU
    simpa [Matrix.star_eq_conjTranspose] using h)

/-- Action of unitary conjugation as a CPTP map. -/
@[simp]
lemma CPTPMap.ofUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    CPTPMap.ofUnitary U hU X = U * X * Uᴴ := by
  simp [CPTPMap.ofUnitary, CPTPMap.ofKraus_apply]

/-- Partial trace over the right subsystem `κ` as a CPTP map `Matrix (ι × κ) → Matrix ι`. -/
noncomputable def CPTPMap.partialTraceRight (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : CPTPMap (ι × κ) ι :=
  CPTPMap.ofKraus Finset.univ
    (fun k : κ ↦ Matrix.of fun i p ↦ if p = (i, k) then (1 : ℂ) else 0)
    (by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single i₁]
        · by_cases hi : i₁ = i₂
          · subst hi
            by_cases hk : k₁ = k₂
            · subst hk; simp
            · simp [hk, Ne.symm hk]
          · by_cases hk : k₁ = k₂
            · subst hk; simp [hi, Ne.symm hi]
            · simp [hi, Ne.symm hi]
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ i₁)).elim
      · intro k _ hk
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ k₁)).elim)

/-- Evaluation of `CPTPMap.partialTraceRight` matches `Cslib.Quantum.partialTraceRight`. -/
@[simp]
lemma CPTPMap.partialTraceRight_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (X : Matrix (ι × κ) (ι × κ) ℂ) :
    CPTPMap.partialTraceRight ι κ X = Cslib.Quantum.partialTraceRight X := by
  ext i₁ i₂
  simp only [CPTPMap.partialTraceRight, CPTPMap.ofKraus_apply, Matrix.sum_apply,
    Cslib.Quantum.partialTraceRight_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (i₂, k)]
  · rw [Finset.sum_eq_single (i₁, k)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ (i₁, k))).elim
  · intro p _ hp; simp [hp]
  · intro h; exact (h (Finset.mem_univ (i₂, k))).elim

/-- Appending an independent ancilla state `ρ` on the left (`X ↦ ρ ⊗ₖ X`) as a CPTP map. -/
noncomputable def CPTPMap.tensorLeftWith {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) : CPTPMap κ (ι × κ) where
  toLinearMap :=
    { toFun := fun X ↦ ρ ⊗ₖ X
      map_add' := fun X Y ↦ by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp [kroneckerMap_apply, mul_add]
      map_smul' := fun c X ↦ by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp [kroneckerMap_apply, mul_left_comm] }
  isCompletelyPositive k X hX := by
    let e : ((ι × κ) × Fin k) ≃ (ι × (κ × Fin k)) := Equiv.prodAssoc ι κ (Fin k)
    have hEq : Papers.arxiv_2512_18526.tensorId
          { toFun := fun Y ↦ ρ ⊗ₖ Y
            map_add' := fun Y₁ Y₂ ↦ by
              ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp [kroneckerMap_apply, mul_add]
            map_smul' := fun c Y ↦ by
              ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp [kroneckerMap_apply, mul_left_comm] } X =
        (ρ ⊗ₖ X).submatrix e e := by
      ext ⟨⟨i₁, k₁⟩, j₁⟩ ⟨⟨i₂, k₂⟩, j₂⟩
      simp [tensorId_apply, kroneckerMap_apply, e]
    rw [hEq]
    exact (hρ.posSemidef.kronecker hX).submatrix e
  trace_preserving X := by
    change (ρ ⊗ₖ X).trace = X.trace
    rw [Matrix.trace_kronecker, hρ.trace_eq_one, one_mul]

/-- Evaluation of `CPTPMap.tensorLeftWith`. -/
@[simp]
lemma CPTPMap.tensorLeftWith_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) (X : Matrix κ κ ℂ) :
    CPTPMap.tensorLeftWith ρ hρ X = ρ ⊗ₖ X := by
  rfl

/-- Dephasing (pinching) in the computational basis on `M`:
`D(ρ) = ∑ m, |m⟩⟨m| ρ |m⟩⟨m|` (`main.tex`, eq. `eq:dephase`). -/
noncomputable def dephase (M : Type*) [Fintype M] [DecidableEq M] : CPTPMap M M :=
  CPTPMap.ofKraus Finset.univ (fun m : M ↦ pureState (ket m)) (by
    have hterm : ∀ m : M, (pureState (ket m))ᴴ * pureState (ket m) = Matrix.single m m (1 : ℂ) :=
      fun m ↦ by
        rw [pureState_ket_eq_single, Matrix.conjTranspose_single, star_one,
          Matrix.single_mul_single_same, mul_one]
    simp_rw [hterm]
    ext m₁ m₂
    simp only [Matrix.sum_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single m₁]
    · by_cases h : m₁ = m₂ <;> simp [h]
    · intro m _ hm; simp [hm]
    · intro h; exact (h (Finset.mem_univ m₁)).elim)

/-- Projector-sum form of computational-basis dephasing (`main.tex`, eq. `eq:dephase`). -/
lemma dephase_eq_sum_proj {M : Type*} [Fintype M] [DecidableEq M] (X : Matrix M M ℂ) :
    dephase M X = ∑ m : M, pureState (ket m) * X * pureState (ket m) := by
  simp only [dephase, CPTPMap.ofKraus_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(posSemidef_pureState (ket m)).isHermitian.eq]

/-- Entrywise action of dephasing: it retains the diagonal and zeros all off-diagonal entries. -/
@[simp]
lemma dephase_apply {M : Type*} [Fintype M] [DecidableEq M] (X : Matrix M M ℂ) (m₁ m₂ : M) :
    dephase M X m₁ m₂ = if m₁ = m₂ then X m₁ m₂ else 0 := by
  rw [dephase_eq_sum_proj, Matrix.sum_apply]
  have hterm : ∀ m : M, (pureState (ket m) * X * pureState (ket m)) m₁ m₂ =
      if m₁ = m ∧ m₂ = m then X m m else 0 := fun m ↦ by
    rw [pureState_ket_eq_single]
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single m]
      · by_cases h₁ : m₁ = m
        · subst h₁
          by_cases h₂ : m₂ = m₁
          · subst h₂; simp
          · simp [h₂, Ne.symm h₂]
        · by_cases h₂ : m₂ = m
          · subst h₂; simp [h₁, Ne.symm h₁]
          · simp [h₁, Ne.symm h₁]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ m)).elim
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ m)).elim
  simp_rw [hterm]
  by_cases h : m₁ = m₂
  · subst h
    rw [Finset.sum_eq_single m₁]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro h'; exact (h' (Finset.mem_univ m₁)).elim
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have : ¬(m₁ = m ∧ m₂ = m) := fun ⟨h₁, h₂⟩ ↦ h (h₁.trans h₂.symm)
    simp [this]

/-- Diagonal decomposition of dephasing: `D(X) = ∑ m, X m m • |m⟩⟨m|`. -/
lemma dephase_eq_sum_diag_pureState {M : Type*} [Fintype M] [DecidableEq M] (X : Matrix M M ℂ) :
    dephase M X = ∑ m : M, X m m • pureState (ket m) := by
  ext m₁ m₂
  rw [dephase_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, pureState_ket_eq_single, Matrix.single,
    Matrix.of_apply]
  by_cases h : m₁ = m₂
  · subst h
    rw [Finset.sum_eq_single m₁]
    · simp
    · intro m _ hm; simp [hm]
    · intro h'; exact (h' (Finset.mem_univ m₁)).elim
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have : ¬(m = m₁ ∧ m = m₂) := fun ⟨h₁, h₂⟩ ↦ h (h₁.symm.trans h₂)
    simp [this]

/-! ### Separable states and entanglement-breaking channels -/

/-- A bipartite operator on `ι × κ` is a separable quantum state if it can be written as a convex
combination of product density matrices `∑ i, p i • (σ i ⊗ₖ ω i)` (`main.tex`, Corollary 4.3). -/
@[expose] def IsSeparableState {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix ι ι ℂ) (ω : Fin k → Matrix κ κ ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, IsDensityMatrix (σ i)) ∧ (∀ i, IsDensityMatrix (ω i)) ∧
    ρ = ∑ i, (p i : ℂ) • (σ i ⊗ₖ ω i)

/-- A CPTP channel `Φ : CPTPMap ι κ` is entanglement-breaking if for every finite reference system
`Q` and every joint density matrix `ρ` on `ι × Q`, the output `(Φ ⊗ Id_Q)(ρ)` is separable across
`κ : Q` (`main.tex`, Corollary 4.3). -/
@[expose] def IsEntanglementBreaking {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : CPTPMap ι κ) : Prop :=
  ∀ (Q : Type*) [Fintype Q] (ρ : Matrix (ι × Q) (ι × Q) ℂ),
    IsDensityMatrix ρ → IsSeparableState (Φ.tensorId Q ρ)

/-! ### U-QRAM read unitary and phase-kickback states -/

/-- The U-QRAM read interaction `U_UQRAM` on `A ⊗ D ⊗ M`, acting on computational basis states by
`U_UQRAM |a⟩_A |y⟩_D |m⟩_M = |a⟩_A |y ⊕ m_a⟩_D |m⟩_M` (`main.tex`, Definition 2.1 / `def:uqram`). -/
noncomputable def uqramUnitary (n : ℕ) :
    Matrix ((Addr n × Bool) × TruthTable n) ((Addr n × Bool) × TruthTable n) ℂ :=
  Matrix.of fun p q ↦
    if p = ((q.1.1, xor q.1.2 (q.2 q.1.1)), q.2) then (1 : ℂ) else 0

/-- Entrywise evaluation of `uqramUnitary`. -/
lemma uqramUnitary_apply (n : ℕ) (p q : (Addr n × Bool) × TruthTable n) :
    uqramUnitary n p q =
      if p = ((q.1.1, xor q.1.2 (q.2 q.1.1)), q.2) then (1 : ℂ) else 0 := by
  rfl

/-- The controlled read unitary `V_m` on `A ⊗ D` for a fixed truth table `m`, acting by
`V_m |a⟩_A |y⟩_D = |a⟩_A |y ⊕ m_a⟩_D` (`main.tex`, Lemma 2.2 / `lem:controlled`). -/
noncomputable def controlledReadUnitary (n : ℕ) (m : TruthTable n) :
    Matrix (Addr n × Bool) (Addr n × Bool) ℂ :=
  Matrix.of fun p q ↦ if p = (q.1, xor q.2 (m q.1)) then (1 : ℂ) else 0

/-- Entrywise evaluation of `controlledReadUnitary`. -/
lemma controlledReadUnitary_apply (n : ℕ) (m : TruthTable n) (p q : Addr n × Bool) :
    controlledReadUnitary n m p q = if p = (q.1, xor q.2 (m q.1)) then (1 : ℂ) else 0 := by
  rfl

/-- The extended read unitary `Ũ` on `S ⊗ M = ((A ⊗ D) ⊗ R) ⊗ M`, acting as `U_UQRAM` on
`A ⊗ D ⊗ M` and identity on the ancilla `R` (`main.tex`, Section 3.1). -/
noncomputable def extendedUqramUnitary (n : ℕ) (R : Type*) [DecidableEq R] :
    Matrix (Accessible n R × TruthTable n) (Accessible n R × TruthTable n) ℂ :=
  Matrix.of fun p q ↦
    if p = (((q.1.1.1, xor q.1.1.2 (q.2 q.1.1.1)), q.1.2), q.2) then (1 : ℂ) else 0

/-- Entrywise evaluation of `extendedUqramUnitary`. -/
lemma extendedUqramUnitary_apply (n : ℕ) (R : Type*) [DecidableEq R]
    (p q : Accessible n R × TruthTable n) :
    extendedUqramUnitary n R p q =
      if p = (((q.1.1.1, xor q.1.1.2 (q.2 q.1.1.1)), q.1.2), q.2) then (1 : ℂ) else 0 := by
  rfl

/-- The single-qubit plus state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket false + ket true)

/-- The single-qubit minus state `|-⟩ = (|0⟩ - |1⟩) / √2` (`main.tex`, Lemma 2.3). -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket false - ket true)

/-- Coordinates of `|+⟩`. -/
@[simp]
lemma ketPlus_apply (b : Bool) :
    ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  cases b <;> simp [ketPlus, ket_apply]

/-- Coordinates of `|-⟩`. -/
@[simp]
lemma ketMinus_apply (b : Bool) :
    ketMinus.ofLp b =
      if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  cases b <;> simp [ketMinus, ket_apply]

/-- `|+⟩` is a unit vector. -/
lemma norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fintype.sum_bool, ketPlus_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  norm_num

/-- `|-⟩` is a unit vector. -/
lemma norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fintype.sum_bool, ketMinus_apply, ↓reduceIte, Bool.false_eq_true, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq]
  norm_num

/-- The diagonal phase oracle `O_m` on `A` defined by `O_m |a⟩ = (-1)^{m_a} |a⟩`
(`main.tex`, Lemma 2.3 / `lem:phase`). -/
noncomputable def phaseOracle (n : ℕ) (m : TruthTable n) : Matrix (Addr n) (Addr n) ℂ :=
  Matrix.diagonal fun a ↦ if m a then (-1 : ℂ) else 1

/-- Entrywise evaluation of `phaseOracle`. -/
@[simp]
lemma phaseOracle_apply (n : ℕ) (m : TruthTable n) (a b : Addr n) :
    phaseOracle n m a b = if a = b then (if m a then (-1 : ℂ) else 1) else 0 := by
  simp [phaseOracle, Matrix.diagonal]

/-! ### Unitarity of the extended U-QRAM interaction (for protocol channels) -/

/-- `extendedUqramUnitary n R` is Hermitian (indeed a real involutive permutation matrix). -/
lemma extendedUqramUnitary_isHermitian (n : ℕ) (R : Type*) [DecidableEq R] :
    (extendedUqramUnitary n R)ᴴ = extendedUqramUnitary n R := by
  ext ⟨⟨⟨a₁, y₁⟩, r₁⟩, m₁⟩ ⟨⟨⟨a₂, y₂⟩, r₂⟩, m₂⟩
  simp only [Matrix.conjTranspose_apply, extendedUqramUnitary_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂ <;> by_cases hr : r₁ = r₂ <;> by_cases hm : m₁ = m₂
  · subst ha; subst hr; subst hm
    cases y₁ <;> cases y₂ <;> cases m₁ a₁ <;> simp
  · simp [ha, hr, hm, Ne.symm hm]
  · simp [ha, hr, hm, Ne.symm hr]
  · simp [ha, hr, hm, Ne.symm hm]
  · simp [ha, hr, hm, Ne.symm ha]
  · simp [ha, hr, hm, Ne.symm ha]
  · simp [ha, hr, hm, Ne.symm ha]
  · simp [ha, hr, hm, Ne.symm ha]

/-- `extendedUqramUnitary n R` is involutive: `Ũ * Ũ = 1`. -/
lemma extendedUqramUnitary_mul_self (n : ℕ) (R : Type*) [Fintype R] [DecidableEq R] :
    extendedUqramUnitary n R * extendedUqramUnitary n R = 1 := by
  ext ⟨⟨⟨a₁, y₁⟩, r₁⟩, m₁⟩ ⟨⟨⟨a₂, y₂⟩, r₂⟩, m₂⟩
  simp only [Matrix.mul_apply, extendedUqramUnitary_apply, Matrix.one_apply]
  let mid : Accessible n R × TruthTable n := (((a₂, xor y₂ (m₂ a₂)), r₂), m₂)
  rw [Finset.sum_eq_single mid]
  · simp only [mid, ↓reduceIte, mul_one, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hr : r₁ = r₂ <;> by_cases hm : m₁ = m₂
    · subst ha; subst hr; subst hm
      cases y₁ <;> cases y₂ <;> cases m₁ a₁ <;> simp
    · simp [ha, hr, hm]
    · simp [ha, hr, hm]
    · simp [ha, hr, hm]
    · simp [ha, hr, hm]
    · simp [ha, hr, hm]
    · simp [ha, hr, hm]
    · simp [ha, hr, hm]
  · intro q _ hq
    simp [mid, hq]
  · intro h; exact (h (Finset.mem_univ mid)).elim

/-- `extendedUqramUnitary n R` belongs to the unitary group on `S ⊗ M`. -/
lemma extendedUqramUnitary_mem_unitaryGroup (n : ℕ) (R : Type*) [Fintype R] [DecidableEq R] :
    extendedUqramUnitary n R ∈ unitaryGroup (Accessible n R × TruthTable n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, extendedUqramUnitary_isHermitian]
  exact extendedUqramUnitary_mul_self n R

/-! ### General read-only `t`-query protocols -/

/-- A general read-only `t`-query protocol on `n`-qubit address register `A`, 1-qubit data register
`D`, and finite ancilla `R` (`main.tex`, Section 3.1): prepare an initial accessible density state
`initState` on `S = A ⊗ D ⊗ R`, then for `k = 1, ..., t` apply the fixed read unitary `Ũ` followed
by an arbitrary local CPTP channel `stepChannel k` on `S`. -/
structure ReadOnlyProtocol (n : ℕ) (R : Type*) [Fintype R] [DecidableEq R] (t : ℕ) where
  /-- Initial density operator `ρ_S` prepared on the accessible system `S`. -/
  initState : Matrix (Accessible n R) (Accessible n R) ℂ
  /-- `initState` is a valid density matrix. -/
  initState_isDensity : IsDensityMatrix initState
  /-- Local CPTP channel `E_k` on `S` applied after the `k`-th read query. -/
  stepChannel : Fin t → CPTPMap (Accessible n R) (Accessible n R)

/-- Auxiliary prefix composition of the first `k` query-and-process rounds on `S ⊗ M`. -/
noncomputable def ReadOnlyProtocol.jointChannelPrefix {n : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] {t : ℕ} (P : ReadOnlyProtocol n R t) :
    (k : ℕ) → k ≤ t →
      CPTPMap (Accessible n R × TruthTable n) (Accessible n R × TruthTable n)
  | 0, _ => CPTPMap.id (Accessible n R × TruthTable n)
  | k + 1, hk =>
    ((P.stepChannel ⟨k, hk⟩).tensorId (TruthTable n)).comp
      ((CPTPMap.ofUnitary (extendedUqramUnitary n R)
          (extendedUqramUnitary_mem_unitaryGroup n R)).comp
        (P.jointChannelPrefix k (Nat.le_of_succ_le hk)))

/-- Zero-query prefix channel is the identity CPTP map. -/
@[simp]
lemma ReadOnlyProtocol.jointChannelPrefix_zero {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) (hk : 0 ≤ t) :
    P.jointChannelPrefix 0 hk = CPTPMap.id (Accessible n R × TruthTable n) := by
  rfl

/-- Recursive step equation for `ReadOnlyProtocol.jointChannelPrefix`. -/
lemma ReadOnlyProtocol.jointChannelPrefix_succ {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) (k : ℕ) (hk : k + 1 ≤ t) :
    P.jointChannelPrefix (k + 1) hk =
      ((P.stepChannel ⟨k, hk⟩).tensorId (TruthTable n)).comp
        ((CPTPMap.ofUnitary (extendedUqramUnitary n R)
            (extendedUqramUnitary_mem_unitaryGroup n R)).comp
          (P.jointChannelPrefix k (Nat.le_of_succ_le hk))) := by
  rfl

/-- The overall CPTP evolution `W` on `S ⊗ M` generated by interleaving `t` calls to `Ũ` with
the local channels `{E_k}` (`main.tex`, Section 3.1). -/
noncomputable def ReadOnlyProtocol.jointChannel {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) :
    CPTPMap (Accessible n R × TruthTable n) (Accessible n R × TruthTable n) :=
  P.jointChannelPrefix t le_rfl

/-- `jointChannel` equals the full `t`-step prefix `jointChannelPrefix t le_rfl`. -/
lemma ReadOnlyProtocol.jointChannel_eq_prefix {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) :
    P.jointChannel = P.jointChannelPrefix t le_rfl := by
  rfl

/-- The induced memory-to-accessible CPTP channel `Φ : ρ_M ↦ Tr_M[W(ρ_S ⊗ ρ_M)]`
(`main.tex`, eq. `eq:induced` and Corollary 4.3). -/
noncomputable def ReadOnlyProtocol.inducedChannel {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) :
    CPTPMap (TruthTable n) (Accessible n R) :=
  (CPTPMap.partialTraceRight (Accessible n R) (TruthTable n)).comp
    (P.jointChannel.comp (CPTPMap.tensorLeftWith P.initState P.initState_isDensity))

/-- The induced accessible state `σ(ρ_M) := Tr_M[W(ρ_S ⊗ ρ_M)]` (`main.tex`, eq. `eq:induced`). -/
noncomputable def ReadOnlyProtocol.inducedState {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) (ρM : Matrix (TruthTable n) (TruthTable n) ℂ) :
    Matrix (Accessible n R) (Accessible n R) ℂ :=
  P.inducedChannel ρM

/-- `P.inducedState ρM` is the application of `P.inducedChannel` to `ρM`. -/
lemma ReadOnlyProtocol.inducedState_eq_inducedChannel {n : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] {t : ℕ} (P : ReadOnlyProtocol n R t)
    (ρM : Matrix (TruthTable n) (TruthTable n) ℂ) :
    P.inducedState ρM = P.inducedChannel ρM := by
  rfl

/-- The induced accessible state `σ_m := Tr_M[W(ρ_S ⊗ |m⟩⟨m|)]` for a computational-basis
memory table `m` (`main.tex`, eq. `eq:mixture`). -/
noncomputable def ReadOnlyProtocol.basisInducedState {n : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] {t : ℕ} (P : ReadOnlyProtocol n R t) (m : TruthTable n) :
    Matrix (Accessible n R) (Accessible n R) ℂ :=
  P.inducedState (pureState (ket m))

/-- Explicit partial-trace formula for `ReadOnlyProtocol.inducedState`
(`main.tex`, eq. `eq:induced`). -/
lemma ReadOnlyProtocol.inducedState_eq {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] {t : ℕ}
    (P : ReadOnlyProtocol n R t) (ρM : Matrix (TruthTable n) (TruthTable n) ℂ) :
    P.inducedState ρM =
      Cslib.Quantum.partialTraceRight (P.jointChannel (P.initState ⊗ₖ ρM)) := by
  simp [ReadOnlyProtocol.inducedState, ReadOnlyProtocol.inducedChannel]

/-- Characterization of `ReadOnlyProtocol.basisInducedState` as the induced state for `|m⟩⟨m|`. -/
lemma ReadOnlyProtocol.basisInducedState_eq {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {t : ℕ} (P : ReadOnlyProtocol n R t) (m : TruthTable n) :
    P.basisInducedState m = P.inducedState (pureState (ket m)) := by
  rfl

/-- The induced accessible state for any valid memory density matrix is a density matrix. -/
lemma ReadOnlyProtocol.isDensityMatrix_inducedState {n : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] {t : ℕ} (P : ReadOnlyProtocol n R t)
    {ρM : Matrix (TruthTable n) (TruthTable n) ℂ} (hρM : IsDensityMatrix ρM) :
    IsDensityMatrix (P.inducedState ρM) :=
  P.inducedChannel.isDensityMatrix hρM

/-- Each basis-indexed output state `σ_m` is a density matrix. -/
lemma ReadOnlyProtocol.isDensityMatrix_basisInducedState {n : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] {t : ℕ} (P : ReadOnlyProtocol n R t) (m : TruthTable n) :
    IsDensityMatrix (P.basisInducedState m) :=
  P.isDensityMatrix_inducedState (isDensityMatrix_pureState (norm_ket m))

/-! ### Truth-table diagonal distribution and total-variation distance -/

/-- The truth-table diagonal weight `p(m) = Re ⟨m|ρ_M|m⟩` (`main.tex`, Section 4.1). -/
@[expose] noncomputable def truthTableProb {M : Type*} (ρM : Matrix M M ℂ) (m : M) : ℝ :=
  (ρM m m).re

/-- Evaluation formula for `truthTableProb`. -/
lemma truthTableProb_eq {M : Type*} (ρM : Matrix M M ℂ) (m : M) :
    truthTableProb ρM m = (ρM m m).re := by
  rfl

/-- For any positive semidefinite matrix, its diagonal entries are real and equal to their real
parts. -/
lemma diag_eq_ofReal_truthTableProb {M : Type*} {ρM : Matrix M M ℂ} (hρM : ρM.PosSemidef)
    (m : M) : ρM m m = (truthTableProb ρM m : ℂ) := by
  have hH : star (ρM m m) = ρM m m := congr_fun (congr_fun hρM.isHermitian.eq m) m
  have him : (ρM m m).im = 0 := by
    have := congr_arg Complex.im hH
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  exact Complex.ext rfl (by simp [him])

/-- The truth-table diagonal probability distribution `p(m) = ⟨m|ρ_M|m⟩` as a `PMF`, obtained by
measuring `ρ_M` with the computational-basis POVM (`main.tex`, Section 4.1). -/
noncomputable def truthTablePMF {M : Type*} [Fintype M] [DecidableEq M]
    (ρM : Matrix M M ℂ) (hρM : IsDensityMatrix ρM) : PMF M :=
  POVM.basis.measureDensity ρM hρM

/-- The real mass of `truthTablePMF` at `m` equals `truthTableProb ρM m`. -/
lemma truthTablePMF_toReal {M : Type*} [Fintype M] [DecidableEq M]
    (ρM : Matrix M M ℂ) (hρM : IsDensityMatrix ρM) (m : M) :
    (truthTablePMF ρM hρM m).toReal = truthTableProb ρM m := by
  have hnn : 0 ≤ (ρM m m).re := by
    have h := POVM.densityProb_nonneg (POVM.basis : POVM M M) hρM.posSemidef m
    rwa [POVM.densityProb_basis] at h
  rw [truthTablePMF, POVM.measureDensity_apply, POVM.densityProb_basis,
    ENNReal.toReal_ofReal hnn]
  rfl

/-- The total-variation distance `TV(p₀, p₁) = (1 / 2) ∑ m |p₀(m) - p₁(m)|` between two classical
probability distributions (`main.tex`, Remark 4.5). -/
@[expose] noncomputable def totalVariation {M : Type*} [Fintype M] (p₀ p₁ : PMF M) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : M, |(p₀ m).toReal - (p₁ m).toReal|

/-- Half-`ℓ¹` sum formula for `totalVariation`. -/
lemma totalVariation_eq_half_sum {M : Type*} [Fintype M] (p₀ p₁ : PMF M) :
    totalVariation p₀ p₁ = (1 / 2 : ℝ) * ∑ m : M, |(p₀ m).toReal - (p₁ m).toReal| := by
  rfl

/-- `totalVariation` agrees with the canonical `Cslib.Probability.PMF` statistical distance
`dist p₀ p₁`. -/
lemma totalVariation_eq_dist {M : Type*} [Fintype M] (p₀ p₁ : PMF M) :
    totalVariation p₀ p₁ = dist p₀ p₁ := by
  rw [totalVariation, Cslib.Probability.PMF.dist_eq]
  ring

end Papers.arxiv_2512_18526
