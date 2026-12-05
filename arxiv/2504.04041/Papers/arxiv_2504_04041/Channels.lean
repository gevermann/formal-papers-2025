module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxia Liu, Zhiyong Zheng, Oleksiy
   Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu, "Authenticated
   Sublinear Quantum Private Information Retrieval", arXiv:2504.04041v1,
   https://arxiv.org/abs/2504.04041v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Finite-Dimensional CPTP Quantum Channels and Base-2 Relative Entropy

This module provides finite-dimensional completely positive trace-preserving (CPTP) quantum
channels in Kraus form (`QuantumChannel`) and base-2 quantum relative entropy
(`relativeEntropyBase2`), supporting the QPIR definitions and proofs for
Liu et al., *Authenticated Sublinear Quantum Private Information Retrieval*
(`arXiv:2504.04041`).

## Main definitions

* `QuantumChannel`: finite-dimensional CPTP maps in Kraus form (`∑ j, K_j† K_j = 1`), with
  identity, isometry/unitary/reindexing channels, composition, tensor products, partial trace
  channels, and constant state preparation.
* `relativeEntropyBase2`: base-2 quantum relative entropy `S₂(ρ ‖ σ) = S(ρ ‖ σ) / ln 2`.

## Main results

* `QuantumChannel.isDensityMatrix_apply`: CPTP channels preserve density matrices.
* `QuantumChannel.traceDistance_le`: contractivity of trace distance under CPTP channels.
* `QuantumChannel.relativeEntropy_le`: data-processing inequality for quantum relative entropy.
-/

public section

namespace Papers.arxiv_2504_04041

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Finite-Dimensional CPTP Quantum Channels -/

private lemma kronecker_sum_right {ι κ μ ν α : Type*} (s : Finset α)
    (A : Matrix ι κ ℂ) (B : α → Matrix μ ν ℂ) :
    (∑ a ∈ s, (A ⊗ₖ B a)) = A ⊗ₖ (∑ a ∈ s, B a) := by
  ext ⟨i, m⟩ ⟨k, n⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

private lemma kronecker_sum_left {ι κ μ ν α : Type*} (s : Finset α)
    (A : α → Matrix ι κ ℂ) (B : Matrix μ ν ℂ) :
    (∑ a ∈ s, (A a ⊗ₖ B)) = (∑ a ∈ s, A a) ⊗ₖ B := by
  ext ⟨i, m⟩ ⟨k, n⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- A finite sum of positive semidefinite complex matrices is positive semidefinite. -/
theorem posSemidef_sum {ι α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero (n := ι) (R := ℂ)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- A finite-dimensional completely positive trace-preserving (CPTP) quantum operation
`Φ : L(ℂ^ι) → L(ℂ^κ)` represented by a finite family of Kraus operators satisfying
`∑ j, K_j† K_j = 1`. -/
structure QuantumChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] where
  /-- Number of Kraus operators in the representation. -/
  krausCount : ℕ
  /-- Kraus operators `K_j : ℂ^ι → ℂ^κ`. -/
  kraus : Fin krausCount → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑ j, K_j† K_j = 1`. -/
  trace_preserving : ∑ j : Fin krausCount, (kraus j)ᴴ * kraus j = 1

namespace QuantumChannel

section BasicOps

variable {ι κ μ ν : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

/-- Action of a CPTP channel `Φ` on an operator `ρ` via its Kraus sum `∑ j, K_j ρ K_j†`. -/
@[expose] def apply (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ j : Fin Φ.krausCount, Φ.kraus j * ρ * (Φ.kraus j)ᴴ

/-- Linearity of `QuantumChannel.apply` with respect to addition. -/
theorem apply_add (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    Φ.apply (ρ + σ) = Φ.apply ρ + Φ.apply σ := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- Linearity of `QuantumChannel.apply` with respect to scalar multiplication. -/
theorem apply_smul (Φ : QuantumChannel ι κ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- A CPTP channel preserves positive semidefiniteness. -/
theorem posSemidef_apply (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef := by
  unfold apply
  refine posSemidef_sum Finset.univ _ fun j _ => ?_
  simpa [Matrix.mul_assoc] using hρ.mul_mul_conjTranspose_same (Φ.kraus j)

/-- A CPTP channel preserves trace. -/
theorem trace_apply (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Φ.apply ρ).trace = ρ.trace := by
  unfold apply
  rw [Matrix.trace_sum]
  have hterm : ∀ j : Fin Φ.krausCount,
      (Φ.kraus j * ρ * (Φ.kraus j)ᴴ).trace = ((Φ.kraus j)ᴴ * Φ.kraus j * ρ).trace := fun j => by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, Φ.trace_preserving, Matrix.one_mul]

/-- A CPTP channel maps density matrices to density matrices. -/
theorem isDensityMatrix_apply (Φ : QuantumChannel ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ.apply ρ) where
  posSemidef := Φ.posSemidef_apply hρ.posSemidef
  trace_eq_one := by rw [Φ.trace_apply, hρ.trace_eq_one]

/-- Contractivity of trace distance under any CPTP channel. -/
theorem traceDistance_le (Φ : QuantumChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (Φ.apply ρ) (Φ.apply σ) ≤ traceDistance ρ σ :=
  traceDistance_kraus_le Finset.univ Φ.kraus Φ.trace_preserving ρ σ

/-- Data-processing inequality for quantum relative entropy under any CPTP channel. -/
theorem relativeEntropy_le (Φ : QuantumChannel ι κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (Φ.apply ρ) (Φ.apply σ) ≤ relativeEntropy ρ σ :=
  relativeEntropy_kraus_le Finset.univ Φ.kraus Φ.trace_preserving hρ hσ

/-- Data-processing inequality for Holevo information under any CPTP channel. -/
theorem holevoInformation_apply_le {Ω : Type*} [Fintype Ω] (Φ : QuantumChannel ι κ)
    (p : PMF Ω) {σ : Ω → Matrix ι ι ℂ} (hσ : ∀ ω, IsDensityMatrix (σ ω)) :
    holevoInformation p (fun ω => Φ.apply (σ ω)) ≤ holevoInformation p σ :=
  holevoInformation_kraus_le Finset.univ Φ.kraus Φ.trace_preserving p hσ

end BasicOps

/-- The identity quantum channel on `ℂ^ι`. -/
def id (ι : Type*) [Fintype ι] [DecidableEq ι] : QuantumChannel ι ι where
  krausCount := 1
  kraus := fun _ => 1
  trace_preserving := by simp

section Constructors

variable {ι κ μ ν : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

@[simp]
theorem apply_id (ρ : Matrix ι ι ℂ) : (QuantumChannel.id ι).apply ρ = ρ := by
  unfold apply QuantumChannel.id
  simp

/-- Quantum channel induced by an isometry `V : ℂ^ι → ℂ^κ` (`V† V = 1`). -/
def ofIsometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) : QuantumChannel ι κ where
  krausCount := 1
  kraus := fun _ => V
  trace_preserving := by simpa using hV

@[simp]
theorem apply_ofIsometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (ρ : Matrix ι ι ℂ) :
    (ofIsometry V hV).apply ρ = V * ρ * Vᴴ := by
  unfold apply ofIsometry
  simp

/-- Quantum channel induced by a unitary `U ∈ U(ι)`. -/
def ofUnitary (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) : QuantumChannel ι ι :=
  ofIsometry U (Matrix.mem_unitaryGroup_iff'.mp hU)

@[simp]
theorem apply_ofUnitary (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    (ofUnitary U hU).apply ρ = U * ρ * Uᴴ :=
  apply_ofIsometry U (Matrix.mem_unitaryGroup_iff'.mp hU) ρ

/-- Reindexing channel induced by an equivalence `e : ι ≃ κ`. -/
def ofEquiv (e : ι ≃ κ) : QuantumChannel ι κ :=
  ofIsometry (Matrix.of fun k i => if e i = k then (1 : ℂ) else 0) (by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    trans ∑ k : κ, (if e i = k then (1 : ℂ) else 0) * (if e j = k then 1 else 0)
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    · simp [eq_comm])

/-- Action of `ofEquiv e` equals `Matrix.reindex e e`. -/
@[simp]
theorem apply_ofEquiv (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    (ofEquiv e).apply ρ = Matrix.reindex e e ρ := by
  ext a b
  simp only [ofEquiv, apply_ofIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  trans ∑ j : ι, (∑ i : ι, (if e i = a then (1 : ℂ) else 0) * ρ i j) *
      (if e j = b then 1 else 0)
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp [← e.eq_symm_apply]

/-- `ofEquiv e` maps `pureState (ket x)` to `pureState (ket (e x))`. -/
theorem apply_ofEquiv_pureState_ket (e : ι ≃ κ) (x : ι) :
    (ofEquiv e).apply (pureState (ket x)) = pureState (ket (e x)) := by
  rw [apply_ofEquiv]
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pureState_apply, ket_apply]
  have ha : e.symm a = x ↔ a = e x := e.symm_apply_eq
  have hb : e.symm b = x ↔ b = e x := e.symm_apply_eq
  simp [ha, hb]

/-- Sequential composition `Ψ ∘ Φ` of two CPTP channels. -/
def comp (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) : QuantumChannel ι μ where
  krausCount := Ψ.krausCount * Φ.krausCount
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    Ψ.kraus p.1 * Φ.kraus p.2
  trace_preserving := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : Fin Ψ.krausCount, ∑ b : Fin Φ.krausCount,
          (Ψ.kraus a * Φ.kraus b)ᴴ * (Ψ.kraus a * Φ.kraus b)
        = ∑ b : Fin Φ.krausCount, (Φ.kraus b)ᴴ *
            (∑ a : Fin Ψ.krausCount, (Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ b : Fin Φ.krausCount, (Φ.kraus b)ᴴ * Φ.kraus b := by
          simp [Ψ.trace_preserving]
      _ = 1 := Φ.trace_preserving

@[simp]
theorem apply_comp (Ψ : QuantumChannel κ μ) (Φ : QuantumChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  unfold apply comp
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Tensor product `Φ ⊗ Ψ` of two CPTP channels. -/
def tensor (Φ : QuantumChannel ι κ) (Ψ : QuantumChannel μ ν) :
    QuantumChannel (ι × μ) (κ × ν) where
  krausCount := Φ.krausCount * Ψ.krausCount
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    Φ.kraus p.1 ⊗ₖ Ψ.kraus p.2
  trace_preserving := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hmul : ∀ a b,
        (Φ.kraus a ⊗ₖ Ψ.kraus b)ᴴ * (Φ.kraus a ⊗ₖ Ψ.kraus b) =
          ((Φ.kraus a)ᴴ * Φ.kraus a) ⊗ₖ ((Ψ.kraus b)ᴴ * Ψ.kraus b) := fun a b => by
      rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
    simp_rw [hmul, kronecker_sum_right, Ψ.trace_preserving,
      kronecker_sum_left, Φ.trace_preserving, Matrix.one_kronecker_one]

/-- Tensor product of channels acts factorwise on product states. -/
theorem apply_tensor_kronecker (Φ : QuantumChannel ι κ) (Ψ : QuantumChannel μ ν)
    (ρ : Matrix ι ι ℂ) (σ : Matrix μ μ ℂ) :
    (Φ.tensor Ψ).apply (ρ ⊗ₖ σ) = Φ.apply ρ ⊗ₖ Ψ.apply σ := by
  unfold apply tensor
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a b,
      (Φ.kraus a ⊗ₖ Ψ.kraus b) * (ρ ⊗ₖ σ) * (Φ.kraus a ⊗ₖ Ψ.kraus b)ᴴ =
        (Φ.kraus a * ρ * (Φ.kraus a)ᴴ) ⊗ₖ (Ψ.kraus b * σ * (Ψ.kraus b)ᴴ) := fun a b => by
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  simp_rw [hterm, kronecker_sum_right, kronecker_sum_left]

end Constructors

section TensorIdDef

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Channel `Φ ⊗ I_μ` acting on the left subsystem of `ι × μ`. -/
def tensorId (Φ : QuantumChannel ι κ) (μ : Type*) [Fintype μ] [DecidableEq μ] :
    QuantumChannel (ι × μ) (κ × μ) :=
  Φ.tensor (QuantumChannel.id μ)

end TensorIdDef

section TensorIdLemmas

variable {ι κ μ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Explicit Kraus formula for `(Φ.tensorId μ).apply`. -/
theorem apply_tensorId (Φ : QuantumChannel ι κ) (ρ : Matrix (ι × μ) (ι × μ) ℂ) :
    (Φ.tensorId μ).apply ρ =
      ∑ j : Fin Φ.krausCount,
        (Φ.kraus j ⊗ₖ (1 : Matrix μ μ ℂ)) * ρ * (Φ.kraus j ⊗ₖ (1 : Matrix μ μ ℂ))ᴴ := by
  unfold tensorId apply tensor QuantumChannel.id
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp

/-- `(ofEquiv e).tensorId μ` maps `pureState (ket (x, y))` to `pureState (ket (e x, y))`. -/
theorem apply_tensorId_ofEquiv_pureState_ket (e : ι ≃ κ) (x : ι) (y : μ) :
    ((ofEquiv e).tensorId μ).apply (pureState (ket (x, y))) = pureState (ket (e x, y)) := by
  rw [apply_tensorId]
  unfold ofEquiv ofIsometry
  dsimp only
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ext ⟨a, m⟩ ⟨b, n⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, pureState_apply, ket_apply]
  rw [Finset.sum_eq_single (x, y)]
  · rw [Finset.sum_eq_single (x, y)]
    · by_cases ha : a = e x <;> by_cases hm : m = y <;>
        by_cases hb : b = e x <;> by_cases hn : n = y <;>
        simp [ha, hm, hb, hn, Ne.symm]
    · intro p _ hp; simp [hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro q _ hq; simp [hq]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `(ofIsometry V hV).tensorId μ` maps `pureState (ket (a, c))` to `pureState (ket (b, c))`
whenever `V` maps computational basis vector `|a⟩` to `|b⟩`. -/
theorem apply_tensorId_ofIsometry_pureState_ket
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (a : ι) (b : κ) (c : μ)
    (hVa : ∀ p, V p a = if p = b then 1 else 0) :
    ((ofIsometry V hV).tensorId μ).apply (pureState (ket (a, c))) =
      pureState (ket (b, c)) := by
  rw [apply_tensorId]
  unfold ofIsometry
  dsimp only
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, pureState_apply, ket_apply]
  rw [Finset.sum_eq_single (a, c)]
  · rw [Finset.sum_eq_single (a, c)]
    · simp only [hVa, ↓reduceIte, one_mul]
      by_cases hp1 : p₁ = b <;> by_cases hp2 : p₂ = c <;>
        by_cases hq1 : q₁ = b <;> by_cases hq2 : q₂ = c <;>
        simp [hp1, hp2, hq1, hq2, Ne.symm]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Applying `ofEquiv e` to any pure state `|v⟩⟨v|` reindexes `v` via `e.symm`. -/
theorem apply_ofEquiv_pureState (e : ι ≃ κ) (v : EuclideanSpace ℂ ι) :
    (ofEquiv e).apply (pureState v) = pureState (WithLp.toLp 2 fun y => v.ofLp (e.symm y)) := by
  ext p q
  simp only [apply_ofEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, pureState_apply]

/-- Applying `(ofEquiv e).tensorId μ` to any pure state `|v⟩⟨v|` reindexes the left factor via
`e.symm`. -/
theorem apply_tensorId_ofEquiv_pureState (e : ι ≃ κ) (v : EuclideanSpace ℂ (ι × μ)) :
    ((ofEquiv e).tensorId μ).apply (pureState v) =
      pureState (WithLp.toLp 2 fun p : κ × μ => v.ofLp (e.symm p.1, p.2)) := by
  rw [apply_tensorId]
  unfold ofEquiv ofIsometry
  dsimp only
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, pureState_apply]
  rw [Finset.sum_eq_single (e.symm q₁, q₂)]
  · rw [Finset.sum_eq_single (e.symm p₁, p₂)]
    · simp
    · intro x _ hx
      have hne : ¬ (p₁ = e x.1 ∧ p₂ = x.2) := fun ⟨h1, h2⟩ =>
        hx (Prod.ext (by rw [h1, Equiv.symm_apply_apply]) h2.symm)
      by_cases h1 : p₁ = e x.1 <;> by_cases h2 : p₂ = x.2
      · exact (hne ⟨h1, h2⟩).elim
      · simp [h2]
      · simp [Ne.symm h1]
      · simp [h2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro y _ hy
    have hne : ¬ (q₁ = e y.1 ∧ q₂ = y.2) := fun ⟨h1, h2⟩ =>
      hy (Prod.ext (by rw [h1, Equiv.symm_apply_apply]) h2.symm)
    by_cases h1 : q₁ = e y.1 <;> by_cases h2 : q₂ = y.2
    · exact (hne ⟨h1, h2⟩).elim
    · simp [h2]
    · simp [Ne.symm h1]
    · simp [h2]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Applying `(ofIsometry V hV).tensorId μ` to a basis ket `|(a, c)⟩⟨(a, c)|` yields the pure
state `|V(·, a)⟩ ⊗ |c⟩`. -/
theorem apply_tensorId_ofIsometry_pureState (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1)
    (a : ι) (c : μ) :
    ((ofIsometry V hV).tensorId μ).apply (pureState (ket (a, c))) =
      pureState (WithLp.toLp 2 fun p : κ × μ => if p.2 = c then V p.1 a else 0) := by
  rw [apply_tensorId]
  unfold ofIsometry
  dsimp only
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, pureState_apply, ket_apply]
  rw [Finset.sum_eq_single (a, c)]
  · rw [Finset.sum_eq_single (a, c)]
    · by_cases hp : p₂ = c <;> by_cases hq : q₂ = c <;> simp [hp, hq]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro y _ hy; simp [hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Tracing out the left subsystem cancels a CPTP channel acting solely on the left subsystem. -/
theorem partialTraceLeft_apply_tensorId (Φ : QuantumChannel ι κ)
    (ρ : Matrix (ι × μ) (ι × μ) ℂ) :
    partialTraceLeft ((Φ.tensorId μ).apply ρ) = partialTraceLeft ρ := by
  rw [apply_tensorId]
  ext m₁ m₂
  simp only [partialTraceLeft_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    star_mul']
  trans ∑ k : κ, ∑ j : Fin Φ.krausCount,
      ∑ a : ι, ∑ c : ι, star (Φ.kraus j k a) * Φ.kraus j k c * ρ (c, m₁) (a, m₂)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single m₂]
    · simp only [↓reduceIte, star_one, mul_one]
      have hinner : ∀ c : ι,
          (∑ d : μ, Φ.kraus j k c * (if m₁ = d then (1 : ℂ) else 0) * ρ (c, d) (a, m₂)) =
            Φ.kraus j k c * ρ (c, m₁) (a, m₂) := fun c => by
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro d _ hd; simp [Ne.symm hd]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_comm]
  have hswap :
      ∑ j : Fin Φ.krausCount, ∑ k : κ, ∑ a : ι, ∑ c : ι,
        star (Φ.kraus j k a) * Φ.kraus j k c * ρ (c, m₁) (a, m₂) =
      ∑ a : ι, ∑ c : ι,
        (∑ j : Fin Φ.krausCount, ∑ k : κ, star (Φ.kraus j k a) * Φ.kraus j k c) *
          ρ (c, m₁) (a, m₂) := by
    calc
      ∑ j, ∑ k, ∑ a, ∑ c, star (Φ.kraus j k a) * Φ.kraus j k c * ρ (c, m₁) (a, m₂)
        = ∑ j, ∑ a, ∑ k, ∑ c, star (Φ.kraus j k a) * Φ.kraus j k c * ρ (c, m₁) (a, m₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ c, ∑ k, star (Φ.kraus j k a) * Φ.kraus j k c * ρ (c, m₁) (a, m₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ c, ∑ k, star (Φ.kraus j k a) * Φ.kraus j k c * ρ (c, m₁) (a, m₂) :=
            Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ j, ∑ k, star (Φ.kraus j k a) * Φ.kraus j k c * ρ (c, m₁) (a, m₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ c,
            (∑ j, ∑ k, star (Φ.kraus j k a) * Φ.kraus j k c) * ρ (c, m₁) (a, m₂) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            simp_rw [Finset.sum_mul]
  rw [hswap]
  have htp : ∀ a c : ι,
      (∑ j : Fin Φ.krausCount, ∑ k : κ, star (Φ.kraus j k a) * Φ.kraus j k c) =
        if a = c then (1 : ℂ) else 0 := fun a c => by
    have h := congrFun (congrFun Φ.trace_preserving a) c
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [htp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Tracing out the right subsystem commutes with a CPTP channel acting solely on the left
subsystem. -/
theorem partialTraceRight_apply_tensorId (Φ : QuantumChannel ι κ)
    (ρ : Matrix (ι × μ) (ι × μ) ℂ) :
    partialTraceRight ((Φ.tensorId μ).apply ρ) = Φ.apply (partialTraceRight ρ) := by
  rw [apply_tensorId, apply]
  ext k₁ k₂
  simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  trans ∑ m : μ, ∑ x : ι, ∑ y : ι, Φ.kraus j k₁ y * ρ (y, m) (x, m) * star (Φ.kraus j k₂ x)
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, star_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) :=
  ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
    rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩

end TensorIdLemmas

section IdTensorDef

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Channel `I_μ ⊗ Φ` acting on the right subsystem of `μ × ι`. -/
def idTensor (μ : Type*) [Fintype μ] [DecidableEq μ] (Φ : QuantumChannel ι κ) :
    QuantumChannel (μ × ι) (μ × κ) :=
  (QuantumChannel.id μ).tensor Φ

end IdTensorDef

section IdTensorLemmas

variable {ι κ μ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Explicit Kraus formula for `(idTensor μ Φ).apply`. -/
theorem apply_idTensor (Φ : QuantumChannel ι κ) (ρ : Matrix (μ × ι) (μ × ι) ℂ) :
    (idTensor μ Φ).apply ρ =
      ∑ j : Fin Φ.krausCount,
        ((1 : Matrix μ μ ℂ) ⊗ₖ Φ.kraus j) * ρ * ((1 : Matrix μ μ ℂ) ⊗ₖ Φ.kraus j)ᴴ := by
  unfold idTensor apply tensor QuantumChannel.id
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp

/-- `((id ι).tensorId κ).tensorId μ` acts as the identity channel. -/
theorem apply_tensorId_tensorId_id (ρ : Matrix ((ι × κ) × μ) ((ι × κ) × μ) ℂ) :
    (((QuantumChannel.id ι).tensorId κ).tensorId μ).apply ρ = ρ := by
  unfold apply tensorId tensor QuantumChannel.id
  simp

end IdTensorLemmas

/-- Partial trace over the left subsystem `ι` as a CPTP channel `L(ℂ^{ι × κ}) → L(ℂ^κ)`. -/
noncomputable def partialTraceLeftChannel (ι κ : Type*)
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    QuantumChannel (ι × κ) κ where
  krausCount := Fintype.card ι
  kraus := fun j =>
    let i := (Fintype.equivFin ι).symm j
    Matrix.of fun k (p : ι × κ) => if p.1 = i ∧ p.2 = k then (1 : ℂ) else 0
  trace_preserving := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← Equiv.sum_comp (Fintype.equivFin ι)]
    simp only [Equiv.symm_apply_apply]
    have hinner : ∀ i : ι,
        ∑ k : κ, star (if p.1 = i ∧ p.2 = k then (1 : ℂ) else 0) *
          (if q.1 = i ∧ q.2 = k then 1 else 0) =
        if p = (i, p.2) ∧ q = p then 1 else 0 := fun i => by
      by_cases hp : p.1 = i
      · by_cases hqp : q = p
        · rw [hqp]
          have hsum : ∑ k : κ, star (if p.1 = i ∧ p.2 = k then (1 : ℂ) else 0) *
              (if p.1 = i ∧ p.2 = k then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single p.2]
            · simp [hp]
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]
          split_ifs with hcond
          · rfl
          · exact (hcond ⟨Prod.ext hp rfl, rfl⟩).elim
        · have hsum : ∑ k : κ, star (if p.1 = i ∧ p.2 = k then (1 : ℂ) else 0) *
              (if q.1 = i ∧ q.2 = k then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            split_ifs with h1 h2
            · exact (hqp (Prod.ext (h2.1.trans h1.1.symm) (h2.2.trans h1.2.symm))).elim
            · simp
            · simp
            · simp
          rw [hsum]
          simp [hqp]
      · have hsum : ∑ k : κ, star (if p.1 = i ∧ p.2 = k then (1 : ℂ) else 0) *
            (if q.1 = i ∧ q.2 = k then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [hp]
        rw [hsum]
        have hp' : p ≠ (i, p.2) := fun h => hp (congrArg Prod.fst h)
        simp [hp']
    simp_rw [hinner]
    by_cases hpq : p = q
    · rw [hpq]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single q.1]
      · simp
      · intro i _ hi
        have : q ≠ (i, q.2) := fun h => hi (congrArg Prod.fst h).symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Ne.symm hpq]

/-- `partialTraceLeftChannel` applies `Cslib.Quantum.partialTraceLeft`. -/
@[simp]
theorem apply_partialTraceLeftChannel {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeftChannel ι κ).apply ρ = partialTraceLeft ρ := by
  ext a b
  unfold apply partialTraceLeftChannel
  dsimp only
  rw [partialTraceLeft_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp (Fintype.equivFin ι)]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (i, b)]
  · rw [Finset.sum_eq_single (i, a)]
    · simp
    · intro p _ hp
      have : ¬ (p.1 = i ∧ p.2 = a) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro q _ hq
    have : ¬ (q.1 = i ∧ q.2 = b) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Partial trace over the right subsystem `κ` as a CPTP channel `L(ℂ^{ι × κ}) → L(ℂ^ι)`. -/
noncomputable def partialTraceRightChannel (ι κ : Type*)
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    QuantumChannel (ι × κ) ι :=
  (partialTraceLeftChannel κ ι).comp (ofEquiv (Equiv.prodComm ι κ))

/-- `partialTraceRightChannel` applies `Cslib.Quantum.partialTraceRight`. -/
@[simp]
theorem apply_partialTraceRightChannel {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRightChannel ι κ).apply ρ = partialTraceRight ρ := by
  ext a b
  simp [partialTraceRightChannel, partialTraceLeft_apply, partialTraceRight_apply]

section ConstState

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Constant state-preparation channel mapping every density matrix to a fixed state `σ`. -/
noncomputable def constState (σ : Matrix κ κ ℂ) (hσ : IsDensityMatrix σ) :
    QuantumChannel ι κ where
  krausCount := Fintype.card ι * Fintype.card κ
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    let i := (Fintype.equivFin ι).symm p.1
    let k := (Fintype.equivFin κ).symm p.2
    let ev := hσ.posSemidef.isHermitian.eigenvalues k
    let U := (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)
    Matrix.of fun r c => if c = i then (Real.sqrt ev : ℂ) * U r k else 0
  trace_preserving := by
    have hev_nonneg : ∀ k, 0 ≤ hσ.posSemidef.isHermitian.eigenvalues k :=
      hσ.posSemidef.eigenvalues_nonneg
    have hU : ∀ k, ∑ r : κ, star ((hσ.posSemidef.isHermitian.eigenvectorUnitary :
        Matrix κ κ ℂ) r k) *
        (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k = 1 := fun k => by
      have hu := Matrix.mem_unitaryGroup_iff'.mp
        hσ.posSemidef.isHermitian.eigenvectorUnitary.prop
      have hk := congrFun (congrFun hu k) k
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hk
    have hsum_ev : (∑ k : κ, (hσ.posSemidef.isHermitian.eigenvalues k : ℂ)) = 1 := by
      have htr := hσ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [hσ.trace_eq_one] at htr
      exact htr.symm
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (Fintype.equivFin ι)]
    simp only [Equiv.symm_apply_apply]
    have hinner : ∀ i : ι,
        ∑ x : Fin (Fintype.card κ),
          ∑ r : κ,
            star (if a = i then (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues
                ((Fintype.equivFin κ).symm x)) : ℂ) *
                (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r
                  ((Fintype.equivFin κ).symm x) else 0) *
            (if b = i then (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues
                ((Fintype.equivFin κ).symm x)) : ℂ) *
                (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r
                  ((Fintype.equivFin κ).symm x) else 0) =
        if a = i ∧ b = i then 1 else 0 := fun i => by
      by_cases hab : a = i ∧ b = i
      · simp only [hab, ↓reduceIte]
        rw [← Equiv.sum_comp (Fintype.equivFin κ)]
        simp only [Equiv.symm_apply_apply]
        calc
          ∑ k : κ, ∑ r : κ,
              star ((Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
                (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k) *
              ((Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
                (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k)
            = ∑ k : κ, (hσ.posSemidef.isHermitian.eigenvalues k : ℂ) *
                ∑ r : κ,
                  star ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k) *
                  (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hsq : (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
                  (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) =
                  (hσ.posSemidef.isHermitian.eigenvalues k : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt (hev_nonneg k)
              simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
              calc
                (starRingEnd ℂ)
                    ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k) *
                    (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
                    ((Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
                      (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k)
                  = ((Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
                      (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ)) *
                    ((starRingEnd ℂ)
                        ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k) *
                      (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k) := by
                      ring
                _ = _ := by rw [hsq]
          _ = ∑ k : κ, (hσ.posSemidef.isHermitian.eigenvalues k : ℂ) := by
              simp_rw [hU, mul_one]
          _ = 1 := hsum_ev
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun r _ => ?_
        by_cases ha : a = i
        · have hb : b ≠ i := fun hb => hab ⟨ha, hb⟩
          simp [hb]
        · simp [ha]
    simp_rw [hinner]
    by_cases hab : a = b
    · subst hab
      simp
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · exact (hab (h.1.trans h.2.symm)).elim
      · rfl

/-- `constState σ hσ` maps every trace-1 operator `ρ` to `σ`. -/
theorem apply_constState (σ : Matrix κ κ ℂ) (hσ : IsDensityMatrix σ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.trace = 1) :
    (constState (ι := ι) σ hσ).apply ρ = σ := by
  have hev_nonneg : ∀ k, 0 ≤ hσ.posSemidef.isHermitian.eigenvalues k :=
    hσ.posSemidef.eigenvalues_nonneg
  have hspec := hσ.posSemidef.isHermitian.spectral_theorem
  ext r s
  have hspec_rs : σ r s =
      ∑ k : κ, (hσ.posSemidef.isHermitian.eigenvalues k : ℂ) *
        (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k *
        star ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) s k) := by
    have h := congrFun (congrFun hspec r) s
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Unitary.conjStarAlgAut_apply] at h
    rw [h]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k *
        (hσ.posSemidef.isHermitian.eigenvalues k : ℂ)) *
        star ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) s k) = _
    ring
  rw [hspec_rs]
  unfold apply constState
  dsimp only
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (Fintype.equivFin ι)]
  simp only [Equiv.symm_apply_apply]
  have houter : ∀ i : ι,
      ∑ x : Fin (Fintype.card κ),
        ∑ c : ι,
          (∑ d : ι,
            (if d = i then (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues
                ((Fintype.equivFin κ).symm x)) : ℂ) *
              (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r
                ((Fintype.equivFin κ).symm x) else 0) * ρ d c) *
          star (if c = i then (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues
              ((Fintype.equivFin κ).symm x)) : ℂ) *
            (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) s
              ((Fintype.equivFin κ).symm x) else 0) =
      ρ i i * ∑ k : κ, (hσ.posSemidef.isHermitian.eigenvalues k : ℂ) *
        (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k *
        star ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) s k) := fun i => by
    rw [← Equiv.sum_comp (Fintype.equivFin κ)]
    simp only [Equiv.symm_apply_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq : (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
            (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) =
            (hσ.posSemidef.isHermitian.eigenvalues k : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hev_nonneg k)
        calc
          (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
              (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k * ρ i i *
              ((starRingEnd ℂ)
                  ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) s k) *
                (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ))
            = ρ i i *
                (((Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ) *
                  (Real.sqrt (hσ.posSemidef.isHermitian.eigenvalues k) : ℂ)) *
                (hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) r k *
                (starRingEnd ℂ)
                  ((hσ.posSemidef.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ) s k)) := by
                ring
          _ = _ := by rw [hsq]
      · intro d _ hd; simp [hd]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [houter, ← Finset.sum_mul]
  have htr : ∑ i : ι, ρ i i = 1 := by simpa [Matrix.trace, Matrix.diag] using hρ
  rw [htr, one_mul]

end ConstState

end QuantumChannel

/-! ### Base-2 Quantum Relative Entropy -/

section Base2RelativeEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Base-2 quantum relative entropy `S₂(ρ ‖ σ) = S_nat(ρ ‖ σ) / ln 2` when `SupportLE ρ σ`,
and `⊤` otherwise. This matches the base-2 convention of Section 3 (`main.tex:238-277`),
where Pinsker's inequality carries the factor `1 / (2 ln 2)`. -/
noncomputable def relativeEntropyBase2 (ρ σ : Matrix ι ι ℂ) : WithTop ℝ :=
  @ite (WithTop ℝ) (SupportLE ρ σ) (Classical.propDecidable _)
    ((relativeEntropyReal ρ σ / Real.log 2 : ℝ) : WithTop ℝ) ⊤

/-- When `SupportLE ρ σ`, `relativeEntropyBase2 ρ σ` equals `relativeEntropyReal ρ σ / ln 2`. -/
theorem relativeEntropyBase2_of_supportLE {ρ σ : Matrix ι ι ℂ} (h : SupportLE ρ σ) :
    relativeEntropyBase2 ρ σ = ((relativeEntropyReal ρ σ / Real.log 2 : ℝ) : WithTop ℝ) := by
  simp [relativeEntropyBase2, h]

/-- When `¬ SupportLE ρ σ`, `relativeEntropyBase2 ρ σ = ⊤`. -/
theorem relativeEntropyBase2_of_not_supportLE {ρ σ : Matrix ι ι ℂ} (h : ¬ SupportLE ρ σ) :
    relativeEntropyBase2 ρ σ = ⊤ := by
  simp [relativeEntropyBase2, h]

/-- `relativeEntropyBase2 ρ ρ = 0`. -/
theorem relativeEntropyBase2_self (ρ : Matrix ι ι ℂ) :
    relativeEntropyBase2 ρ ρ = 0 := by
  have h0 := relativeEntropy_self ρ
  rw [relativeEntropy_of_supportLE (SupportLE.refl ρ)] at h0
  have hreal : relativeEntropyReal ρ ρ = 0 := by
    exact_mod_cast h0
  rw [relativeEntropyBase2_of_supportLE (SupportLE.refl ρ), hreal, zero_div]
  rfl

/-- Nonnegativity of base-2 quantum relative entropy for density matrices. -/
theorem relativeEntropyBase2_nonneg {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (0 : WithTop ℝ) ≤ relativeEntropyBase2 ρ σ := by
  by_cases hs : SupportLE ρ σ
  · rw [relativeEntropyBase2_of_supportLE hs]
    exact WithTop.coe_le_coe.mpr
      (div_nonneg (relativeEntropyReal_nonneg hρ hσ hs) (Real.log_pos one_lt_two).le)
  · rw [relativeEntropyBase2_of_not_supportLE hs]
    exact le_top

/-- A finite upper bound `relativeEntropyBase2 ρ σ ≤ ε` implies `SupportLE ρ σ` and
`relativeEntropyReal ρ σ ≤ Real.log 2 * ε`. -/
theorem supportLE_and_relativeEntropyReal_le_of_relativeEntropyBase2_le
    {ρ σ : Matrix ι ι ℂ} {ε : ℝ}
    (h : relativeEntropyBase2 ρ σ ≤ (ε : WithTop ℝ)) :
    SupportLE ρ σ ∧ relativeEntropyReal ρ σ ≤ Real.log 2 * ε := by
  by_cases hs : SupportLE ρ σ
  · rw [relativeEntropyBase2_of_supportLE hs] at h
    have hle : relativeEntropyReal ρ σ / Real.log 2 ≤ ε := WithTop.coe_le_coe.mp h
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact ⟨hs, by rw [mul_comm]; exact (div_le_iff₀ hlog2).mp hle⟩
  · rw [relativeEntropyBase2_of_not_supportLE hs] at h
    exact absurd h (not_le_of_gt (WithTop.coe_lt_top ε))

end Base2RelativeEntropy

end Papers.arxiv_2504_04041
