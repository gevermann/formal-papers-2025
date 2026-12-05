module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Core Definitions for Classical and Quantum Algorithms for Characters of `Sₙ`

This module defines the shared mathematical objects used across the formalization of
Sergey Bravyi, David Gosset, Vojtech Havlicek, and Louis Schatzki,
*Classical and quantum algorithms for characters of the symmetric group* (`arXiv:2501.12579`).

## Main definitions

* Symmetric group invariants: `numCycles`, `cycleLengths`, `centralizerSize`, `betaSupport`,
  `tauSupport`, `betaBitString`, `initBitString`.
* Infinite-chain fermionic Fock space: `FockSpace`, `fockKet`, `fockInner`, `jwSign`,
  `fermionAnn`, `fermionCre`, `currentOp`, `truncCurrentOp`, `currentOpProd`.
* Finite `L`-qubit Pauli and Jordan–Wigner operators: `pauliX`, `pauliY`, `pauliZ`,
  `lowerOp`, `raiseOp`, `projZero`, `singleSiteOp`, `finAnn`, `finCre`, `finCurrentOp`,
  `finCurrentOpProd`, `psiState`, `finHopOp`, `ncCompleteSymm`, `ncCompleteSymmProd`,
  `kostkaState`.
* Matrix Product Operators and Matrix Product States: `MPO`, `MPS`, `MPO.toMatrix`,
  `MPS.amp`, `MPS.toState`, `MPS.basisState`, `MPO.applyMPS`.
* Row and column character sampling distributions and granularity (Definition 1):
  `rowSamplingPMF`, `colSamplingPMF`, `IsGranularWith`, `IsGranular`.
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators Kronecker ComplexConjugate
open Matrix Finset

/-! ### Symmetric group cycle invariants and partition bit-string encodings -/

/-- The number of cycles `c(g)` of a permutation `g ∈ Sₙ`, including fixed points (1-cycles),
equal to the number of parts in its cycle-type partition. -/
def numCycles {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  g.partition.parts.card

/-- The decreasingly sorted list of cycle lengths `ν = (ν₁, …, ν_{c(g)})` of `g ∈ Sₙ`. -/
def cycleLengths {n : ℕ} (g : Equiv.Perm (Fin n)) : List ℕ :=
  g.partition.parts.sort (· ≥ ·)

/-- The centralizer size `|E_g| = z_{ν(g)}` of a permutation `g ∈ Sₙ`. -/
def centralizerSize {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  TauCeti.zPart g.partition

theorem numCycles_eq_card_parts {n : ℕ} (g : Equiv.Perm (Fin n)) :
    numCycles g = g.partition.parts.card := by rfl

theorem numCycles_eq_length_cycleLengths {n : ℕ} (g : Equiv.Perm (Fin n)) :
    numCycles g = (cycleLengths g).length := by
  simp [numCycles, cycleLengths]

theorem cycleLengths_coe_multiset {n : ℕ} (g : Equiv.Perm (Fin n)) :
    ((cycleLengths g : List ℕ) : Multiset ℕ) = g.partition.parts := by
  exact Multiset.sort_eq g.partition.parts (· ≥ ·)

theorem map_cycleLengths_prod {n : ℕ} {M : Type*} [CommMonoid M]
    (g : Equiv.Perm (Fin n)) (f : ℕ → M) :
    ((cycleLengths g).map f).prod = (g.partition.parts.map f).prod := by
  rw [← cycleLengths_coe_multiset g, Multiset.map_coe, Multiset.prod_coe]

theorem centralizerSize_eq_zPart {n : ℕ} (g : Equiv.Perm (Fin n)) :
    centralizerSize g = TauCeti.zPart g.partition := by rfl

theorem cycleLengths_pos {n : ℕ} (g : Equiv.Perm (Fin n)) {ℓ : ℕ} (hℓ : ℓ ∈ cycleLengths g) :
    0 < ℓ := by
  have hmem : ℓ ∈ g.partition.parts := (Multiset.mem_sort (· ≥ ·)).mp hℓ
  exact g.partition.parts_pos hmem

theorem cycleLengths_sum {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (cycleLengths g).sum = n := by
  have h : ((cycleLengths g : Multiset ℕ).sum) = g.partition.parts.sum := by
    simp [cycleLengths]
  simpa [g.partition.parts_sum] using h

theorem centralizerSize_pos {n : ℕ} (g : Equiv.Perm (Fin n)) :
    0 < centralizerSize g :=
  TauCeti.zPart_pos g.partition

theorem nat_card_centralizer_eq_centralizerSize {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin n)))) = centralizerSize g :=
  TauCeti.nat_card_centralizer_eq_zPart g

/-- The finite support `x_{λ + τ} ⊆ ℤ` of the Frobenius-shifted partition `λ + τ` with `m`
parts (`τ = (m - 1, …, 1, 0)`), given by the beta-numbers of `YoungDiagram.ofPartition λ`. -/
def betaSupport {n : ℕ} (m : ℕ) (lam : n.Partition) : Finset ℤ :=
  (Finset.univ : Finset (Fin m)).image fun j : Fin m =>
    ((YoungDiagram.ofPartition lam).betaNumber m j.val : ℤ)

/-- The initial staircase support `x_τ = {0, 1, …, m - 1} ⊆ ℤ` corresponding to
`τ = (m - 1, …, 1, 0)`. -/
def tauSupport (m : ℕ) : Finset ℤ :=
  (Finset.univ : Finset (Fin m)).image fun j : Fin m => ((m - 1 - j.val : ℕ) : ℤ)

theorem tauSupport_eq_image (m : ℕ) :
    tauSupport m =
      (Finset.univ : Finset (Fin m)).image fun j : Fin m => ((m - 1 - j.val : ℕ) : ℤ) := by rfl

theorem tauSupport_card (m : ℕ) : (tauSupport m).card = m := by
  rw [tauSupport, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have h1 : m - 1 - i.val = m - 1 - j.val := Int.ofNat.inj hij
    exact Fin.ext (by omega)

theorem betaSupport_eq_image {n : ℕ} (m : ℕ) (lam : n.Partition) :
    betaSupport m lam =
      (Finset.univ : Finset (Fin m)).image fun j : Fin m =>
        ((YoungDiagram.ofPartition lam).betaNumber m j.val : ℤ) := by rfl

theorem mem_tauSupport_iff (m : ℕ) (k : ℤ) :
    k ∈ tauSupport m ↔ 0 ≤ k ∧ k < m := by
  simp only [tauSupport, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    omega
  · rintro ⟨hk0, hkm⟩
    refine ⟨⟨m - 1 - k.toNat, by omega⟩, ?_⟩
    simp only
    omega

theorem betaSupport_card {n : ℕ} (m : ℕ) (lam : n.Partition) :
    (betaSupport m lam).card = m := by
  rw [betaSupport, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hnat : (YoungDiagram.ofPartition lam).betaNumber m i.val =
        (YoungDiagram.ofPartition lam).betaNumber m j.val := Int.ofNat.inj hij
    exact (YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition lam) m).injective hnat

theorem betaSupport_subset_Ico {n : ℕ} (lam : n.Partition) :
    ∀ k ∈ betaSupport n lam, 0 ≤ k ∧ k < 2 * (n : ℤ) := by
  intro k hk
  simp only [betaSupport, mem_image, mem_univ, true_and] at hk
  rcases hk with ⟨j, rfl⟩
  have hrow : (YoungDiagram.ofPartition lam).rowLen j.val ≤ n := by
    rw [YoungDiagram.rowLen_ofPartition]
    by_cases hj : j.val < (lam.parts.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ _ hj]
      have hmem : (lam.parts.sort (· ≥ ·))[j.val] ∈ lam.parts :=
        (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj)
      exact lam.le_of_mem_parts hmem
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
      exact Nat.zero_le n
  rw [YoungDiagram.betaNumber_def]
  omega

/-- The `2n`-qubit bit string `x_{λ + τ} ∈ {0, 1}^{2n}` encoding a partition `λ ⊢ n`. -/
def betaBitString {n : ℕ} (lam : n.Partition) : Fin (2 * n) → Bool :=
  fun i => decide ((i.val : ℤ) ∈ betaSupport n lam)

/-- The initial `2n`-qubit Fock basis state `|1^n 0^n⟩` with the first `n` modes occupied
and the remaining `n` modes empty. -/
def initBitString (n : ℕ) : Fin (2 * n) → Bool :=
  fun i => decide (i.val < n)

/-- The integer support of a finite `L`-qubit bit string `x : Fin L → Bool`. -/
def bitStringSupport {L : ℕ} (x : Fin L → Bool) : Finset ℤ :=
  (Finset.univ.filter fun i : Fin L => x i = true).image fun i => (i.val : ℤ)

theorem betaBitString_eq_true_iff {n : ℕ} (lam : n.Partition) (i : Fin (2 * n)) :
    betaBitString lam i = true ↔ (i.val : ℤ) ∈ betaSupport n lam := by
  simp [betaBitString]

theorem initBitString_eq_true_iff (n : ℕ) (i : Fin (2 * n)) :
    initBitString n i = true ↔ i.val < n := by
  simp [initBitString]

theorem mem_bitStringSupport_iff {L : ℕ} (x : Fin L → Bool) (k : ℤ) :
    k ∈ bitStringSupport x ↔ ∃ i : Fin L, (i.val : ℤ) = k ∧ x i = true := by
  simp [bitStringSupport, and_comm]

theorem bitStringSupport_subset_Ico {L : ℕ} (x : Fin L → Bool) :
    ∀ k ∈ bitStringSupport x, 0 ≤ k ∧ k < L := by
  intro k hk
  rcases (mem_bitStringSupport_iff x k).mp hk with ⟨i, rfl, _⟩
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt⟩

theorem bitStringSupport_injective {L : ℕ} :
    Function.Injective (bitStringSupport (L := L)) := by
  intro x y h
  funext i
  have hiff : x i = true ↔ y i = true := by
    have hmem : (i.val : ℤ) ∈ bitStringSupport x ↔ (i.val : ℤ) ∈ bitStringSupport y := by rw [h]
    simp only [mem_bitStringSupport_iff] at hmem
    constructor
    · intro hxi
      rcases hmem.mp ⟨i, rfl, hxi⟩ with ⟨j, hj, hyj⟩
      have hij : j = i := Fin.ext (Int.ofNat.inj hj)
      exact hij ▸ hyj
    · intro hyi
      rcases hmem.mpr ⟨i, rfl, hyi⟩ with ⟨j, hj, hxj⟩
      have hij : j = i := Fin.ext (Int.ofNat.inj hj)
      exact hij ▸ hxj
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem bitStringSupport_initBitString (n : ℕ) :
    bitStringSupport (initBitString n) = tauSupport n := by
  ext k
  rw [mem_bitStringSupport_iff, mem_tauSupport_iff]
  constructor
  · rintro ⟨i, rfl, hi⟩
    simp only [initBitString, decide_eq_true_eq] at hi
    omega
  · rintro ⟨hk0, hkn⟩
    refine ⟨⟨k.toNat, by omega⟩, ?_, ?_⟩
    · simp only
      omega
    · simp only [initBitString, decide_eq_true_eq]
      omega

theorem bitStringSupport_betaBitString {n : ℕ} (lam : n.Partition) :
    bitStringSupport (betaBitString lam) = betaSupport n lam := by
  ext k
  rw [mem_bitStringSupport_iff]
  constructor
  · rintro ⟨i, rfl, hi⟩
    simpa [betaBitString] using hi
  · intro hk
    have hlt := betaSupport_subset_Ico lam k hk
    refine ⟨⟨k.toNat, by omega⟩, ?_, ?_⟩
    · simp only
      omega
    · simp only [betaBitString, decide_eq_true_eq]
      rwa [Int.toNat_of_nonneg hlt.1]

/-! ### Infinite-chain fermionic Fock space -/

/-- The algebraic fermionic Fock space `ℋ` of an infinite spin chain labeled by `ℤ`:
finitely supported complex combinations of finite-support bit strings `S : Finset ℤ`. -/
abbrev FockSpace : Type := Finset ℤ →₀ ℂ

/-- The computational basis vector `|S⟩ ∈ ℋ` associated with a finite-support bit string `S`. -/
noncomputable def fockKet (S : Finset ℤ) : FockSpace :=
  Finsupp.single S (1 : ℂ)

/-- The standard sesquilinear inner product `⟨φ | ψ⟩ = ∑_S conj(φ S) * ψ S` on `ℋ`. -/
noncomputable def fockInner (φ ψ : FockSpace) : ℂ :=
  φ.sum fun S c => star c * ψ S

@[simp]
theorem fockKet_apply (S T : Finset ℤ) :
    fockKet S T = if S = T then 1 else 0 :=
  Finsupp.single_apply

@[simp]
theorem fockInner_ket_left (S : Finset ℤ) (ψ : FockSpace) :
    fockInner (fockKet S) ψ = ψ S := by
  simp [fockInner, fockKet]

theorem fockInner_ket_ket (S T : Finset ℤ) :
    fockInner (fockKet S) (fockKet T) = if T = S then 1 else 0 := by
  rw [fockInner_ket_left, fockKet_apply]

theorem fockInner_add_right (φ ψ₁ ψ₂ : FockSpace) :
    fockInner φ (ψ₁ + ψ₂) = fockInner φ ψ₁ + fockInner φ ψ₂ := by
  simp [fockInner, mul_add, Finsupp.sum_add]

theorem fockInner_smul_right (φ ψ : FockSpace) (c : ℂ) :
    fockInner φ (c • ψ) = c * fockInner φ ψ := by
  simp only [fockInner, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem fockInner_zero_right (φ : FockSpace) : fockInner φ 0 = 0 := by
  simp [fockInner]

theorem fock_eq_sum_ket (ψ : FockSpace) :
    ψ = ψ.support.sum fun S => ψ S • fockKet S := by
  ext U
  rw [Finset.sum_apply']
  simp only [Finsupp.coe_smul, Pi.smul_apply, fockKet_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact Finsupp.notMem_support_iff.mp h

theorem fock_linearMap_ext {f g : FockSpace →ₗ[ℂ] FockSpace}
    (h : ∀ S : Finset ℤ, f (fockKet S) = g (fockKet S)) : f = g := by
  ext S T
  exact congrArg (· T) (h S)

theorem fockKet_support_subset (S : Finset ℤ) : (fockKet S).support ⊆ {S} :=
  Finsupp.support_single_subset

theorem mem_support_fockKet_eq {S T : Finset ℤ} (h : T ∈ (fockKet S).support) : T = S :=
  Finset.mem_singleton.mp (fockKet_support_subset S h)

theorem mem_support_smul_fockKet_eq {c : ℂ} {S T : Finset ℤ}
    (h : T ∈ (c • fockKet S).support) : T = S :=
  Finset.mem_singleton.mp ((Finsupp.support_smul.trans (fockKet_support_subset S)) h)

theorem exists_mem_support_sum_fock {ι : Type*} {s : Finset ι} {f : ι → FockSpace}
    {T : Finset ℤ} (hT : T ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, T ∈ (f i).support := by
  classical
  have hne : (∑ i ∈ s, f i) T ≠ 0 := Finsupp.mem_support_iff.mp hT
  rw [Finset.sum_apply'] at hne
  obtain ⟨i, hi, hine⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨i, hi, Finsupp.mem_support_iff.mpr hine⟩

/-- The Jordan–Wigner parity sign `∏_{j < k} (-1)^{x_j}` on a finite-support bit string `S`. -/
def jwSign (S : Finset ℤ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ (S.filter (· < k)).card

theorem jwSign_eq (S : Finset ℤ) (k : ℤ) :
    jwSign S k = (-1 : ℂ) ^ (S.filter (· < k)).card := by
  rfl

theorem jwSign_sq (S : Finset ℤ) (k : ℤ) : jwSign S k * jwSign S k = 1 := by
  rw [jwSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem star_jwSign (S : Finset ℤ) (k : ℤ) : star (jwSign S k) = jwSign S k := by
  simp [jwSign]

/-- The Jordan–Wigner fermionic annihilation operator `a_k` on the infinite Fock space `ℋ`. -/
noncomputable def fermionAnn (k : ℤ) : FockSpace →ₗ[ℂ] FockSpace :=
  Finsupp.lsum ℂ fun S =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (if k ∈ S then jwSign S k • fockKet (S.erase k) else 0)

/-- The Jordan–Wigner fermionic creation operator `a_k†` on the infinite Fock space `ℋ`. -/
noncomputable def fermionCre (k : ℤ) : FockSpace →ₗ[ℂ] FockSpace :=
  Finsupp.lsum ℂ fun S =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (if k ∉ S then jwSign S k • fockKet (insert k S) else 0)

@[simp]
theorem fermionAnn_ket (k : ℤ) (S : Finset ℤ) :
    fermionAnn k (fockKet S) = if k ∈ S then jwSign S k • fockKet (S.erase k) else 0 := by
  simp [fermionAnn, fockKet]

@[simp]
theorem fermionCre_ket (k : ℤ) (S : Finset ℤ) :
    fermionCre k (fockKet S) = if k ∉ S then jwSign S k • fockKet (insert k S) else 0 := by
  simp [fermionCre, fockKet]

/-- The infinite-chain current operator `J_ℓ = ∑_{k ∈ ℤ} a_{k+ℓ}† a_k` (Eq. `Jell`). -/
noncomputable def currentOp (ℓ : ℕ) : FockSpace →ₗ[ℂ] FockSpace :=
  Finsupp.lsum ℂ fun S =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (∑ k ∈ S, fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)))

/-- The truncated current operator `J̃_ℓ = ∑_{k > i*} a_{k+ℓ}† a_k` used in Lemma 1. -/
noncomputable def truncCurrentOp (iStar : ℤ) (ℓ : ℕ) : FockSpace →ₗ[ℂ] FockSpace :=
  Finsupp.lsum ℂ fun S =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (∑ k ∈ S.filter (iStar < ·), fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)))

@[simp]
theorem currentOp_ket (ℓ : ℕ) (S : Finset ℤ) :
    currentOp ℓ (fockKet S) =
      ∑ k ∈ S, fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)) := by
  simp [currentOp, fockKet]

@[simp]
theorem truncCurrentOp_ket (iStar : ℤ) (ℓ : ℕ) (S : Finset ℤ) :
    truncCurrentOp iStar ℓ (fockKet S) =
      ∑ k ∈ S.filter (iStar < ·), fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)) := by
  simp [truncCurrentOp, fockKet]

/-- The product `∏_{j} J_{ν_j}` of current operators for a list `ν` of cycle lengths. -/
noncomputable def currentOpProd (ν : List ℕ) : FockSpace →ₗ[ℂ] FockSpace :=
  (ν.map currentOp).prod

/-- The product `∏_{j} J̃_{ν_j}` of truncated current operators for a list `ν` of cycle lengths. -/
noncomputable def truncCurrentOpProd (iStar : ℤ) (ν : List ℕ) : FockSpace →ₗ[ℂ] FockSpace :=
  (ν.map (truncCurrentOp iStar)).prod

@[simp]
theorem currentOpProd_nil : currentOpProd [] = LinearMap.id := by
  simp [currentOpProd]
  rfl

@[simp]
theorem currentOpProd_cons (ℓ : ℕ) (ν : List ℕ) :
    currentOpProd (ℓ :: ν) = (currentOp ℓ).comp (currentOpProd ν) := by
  simp [currentOpProd, Module.End.mul_eq_comp]

@[simp]
theorem truncCurrentOpProd_nil (iStar : ℤ) : truncCurrentOpProd iStar [] = LinearMap.id := by
  simp [truncCurrentOpProd]
  rfl

@[simp]
theorem truncCurrentOpProd_cons (iStar : ℤ) (ℓ : ℕ) (ν : List ℕ) :
    truncCurrentOpProd iStar (ℓ :: ν) =
      (truncCurrentOp iStar ℓ).comp (truncCurrentOpProd iStar ν) := by
  simp [truncCurrentOpProd, Module.End.mul_eq_comp]

/-! ### Finite `L`-qubit Pauli, Jordan–Wigner, current, and Kostka operators -/

/-- Equivalence between `Bool` (`false = |0⟩`, `true = |1⟩`) and `Fin 2`. -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun := fun b => if b then 1 else 0
  invFun := fun i => i == 1
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

/-- The single-qubit Pauli `X` matrix indexed by `Bool` (`false = |0⟩`, `true = |1⟩`). -/
def pauliX : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = !b then 1 else 0

/-- The single-qubit Pauli `Y` matrix indexed by `Bool`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- The single-qubit Pauli `Z` matrix indexed by `Bool`. -/
def pauliZ : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => 1
    | true, true => -1
    | _, _ => 0

/-- The lowering matrix `|0⟩⟨1| = [[0, 1], [0, 0]] = (1/2)(X + iY)`. -/
def lowerOp : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = false ∧ b = true then 1 else 0

/-- The raising matrix `|1⟩⟨0| = [[0, 0], [1, 0]] = (1/2)(X - iY)`. -/
def raiseOp : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = true ∧ b = false then 1 else 0

/-- The projector `|0⟩⟨0| = [[1, 0], [0, 0]] = lowerOp * raiseOp`. -/
def projZero : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = false ∧ b = false then 1 else 0

theorem pauliX_eq_tauCeti_pauli :
    pauliX = (TauCeti.pauli ![1, 0, 0]).submatrix boolEquivFin2 boolEquivFin2 := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, TauCeti.pauli_apply, boolEquivFin2]

theorem pauliY_eq_tauCeti_pauli :
    pauliY = (TauCeti.pauli ![0, 1, 0]).submatrix boolEquivFin2 boolEquivFin2 := by
  ext a b
  cases a <;> cases b <;> simp [pauliY, TauCeti.pauli_apply, boolEquivFin2]

theorem pauliZ_eq_tauCeti_pauli :
    pauliZ = (TauCeti.pauli ![0, 0, 1]).submatrix boolEquivFin2 boolEquivFin2 := by
  ext a b
  cases a <;> cases b <;> simp [pauliZ, TauCeti.pauli_apply, boolEquivFin2]

theorem lowerOp_eq_pauli :
    lowerOp = (1 / 2 : ℂ) • (pauliX + Complex.I • pauliY) := by
  ext a b
  cases a <;> cases b <;> simp [lowerOp, pauliX, pauliY]
  ring

theorem raiseOp_eq_conjTranspose_lowerOp : raiseOp = lowerOpᴴ := by
  ext a b
  cases a <;> cases b <;> simp [raiseOp, lowerOp]

theorem lowerOp_mul_raiseOp : lowerOp * raiseOp = projZero := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, lowerOp, raiseOp, projZero]

theorem pauliZ_entry (a b : Bool) :
    pauliZ a b = if a = b then (if a then -1 else 1) else 0 := by
  cases a <;> cases b <;> simp [pauliZ]

theorem lowerOp_entry (a b : Bool) :
    lowerOp a b = if a = false ∧ b = true then 1 else 0 := by
  cases a <;> cases b <;> simp [lowerOp]

theorem raiseOp_entry (a b : Bool) :
    raiseOp a b = if a = true ∧ b = false then 1 else 0 := by
  cases a <;> cases b <;> simp [raiseOp]

theorem projZero_entry (a b : Bool) :
    projZero a b = if a = false ∧ b = false then 1 else 0 := by
  cases a <;> cases b <;> simp [projZero]

/-- Embed a single-qubit matrix `M` onto qubit `j` of an `L`-qubit register. -/
def singleSiteOp {L : ℕ} (j : Fin L) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  Matrix.of fun y x => if ∀ i, i ≠ j → y i = x i then M (y j) (x j) else 0

theorem singleSiteOp_entry {L : ℕ} (j : Fin L) (M : Matrix Bool Bool ℂ) (y x : Fin L → Bool) :
    singleSiteOp j M y x = if ∀ i, i ≠ j → y i = x i then M (y j) (x j) else 0 := by rfl

theorem singleSiteOp_one {L : ℕ} (j : Fin L) :
    singleSiteOp j (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y x
  simp only [singleSiteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · have hex : ∃ i, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    split_ifs with h1 h2
    · exfalso
      rcases hex with ⟨i, hi⟩
      by_cases hij : i = j
      · exact hi (hij ▸ h2)
      · exact hi (h1 i hij)
    · rfl
    · rfl

theorem singleSiteOp_mul_same {L : ℕ} (j : Fin L) (M N : Matrix Bool Bool ℂ) :
    singleSiteOp j M * singleSiteOp j N = singleSiteOp j (M * N) := by
  ext y x
  simp only [Matrix.mul_apply, singleSiteOp, Matrix.of_apply]
  by_cases hoff : ∀ i, i ≠ j → y i = x i
  · rw [ite_eq_left hoff]
    rw [← Finset.sum_subset (s₁ := {Function.update y j false, Function.update y j true})
      (Finset.subset_univ _)]
    · have hne : Function.update y j false ≠ Function.update y j true := by
        intro heq
        have := congrFun heq j
        simp at this
      rw [Finset.sum_pair hne, Fintype.sum_bool]
      have hfalse1 : ∀ i, i ≠ j → y i = Function.update y j false i := fun i hi => by
        rw [Function.update_of_ne hi]
      have hfalse2 : ∀ i, i ≠ j → Function.update y j false i = x i := fun i hi => by
        rw [Function.update_of_ne hi, hoff i hi]
      have htrue1 : ∀ i, i ≠ j → y i = Function.update y j true i := fun i hi => by
        rw [Function.update_of_ne hi]
      have htrue2 : ∀ i, i ≠ j → Function.update y j true i = x i := fun i hi => by
        rw [Function.update_of_ne hi, hoff i hi]
      rw [ite_eq_left hfalse1, ite_eq_left hfalse2, ite_eq_left htrue1, ite_eq_left htrue2,
        Function.update_self, Function.update_self, add_comm]
    · intro z _ hz
      by_cases hyz : ∀ i, i ≠ j → y i = z i
      · exfalso
        apply hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hzj : z j
        · left
          funext i
          by_cases hij : i = j
          · subst hij; simp [hzj]
          · rw [Function.update_of_ne hij, hyz i hij]
        · right
          funext i
          by_cases hij : i = j
          · subst hij; simp [hzj]
          · rw [Function.update_of_ne hij, hyz i hij]
      · rw [ite_eq_right hyz, zero_mul]
  · rw [ite_eq_right hoff]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : ∀ i, i ≠ j → y i = z i
    · have hzx : ¬∀ i, i ≠ j → z i = x i := fun hzx =>
        hoff fun i hi => (hyz i hi).trans (hzx i hi)
      rw [ite_eq_right hzx, mul_zero]
    · rw [ite_eq_right hyz, zero_mul]

theorem singleSiteOp_comm {L : ℕ} {j k : Fin L} (hjk : j ≠ k) (M N : Matrix Bool Bool ℂ) :
    singleSiteOp j M * singleSiteOp k N = singleSiteOp k N * singleSiteOp j M := by
  ext y x
  simp only [Matrix.mul_apply, singleSiteOp, Matrix.of_apply]
  have heval (a b : Fin L) (hab : a ≠ b) (A B : Matrix Bool Bool ℂ) :
      (∑ z : Fin L → Bool,
        (if ∀ i, i ≠ a → y i = z i then A (y a) (z a) else 0) *
        (if ∀ i, i ≠ b → z i = x i then B (z b) (x b) else 0)) =
      if ∀ i, i ≠ a → i ≠ b → y i = x i then A (y a) (x a) * B (y b) (x b) else 0 := by
    by_cases hrest : ∀ i, i ≠ a → i ≠ b → y i = x i
    · rw [ite_eq_left hrest]
      let z₀ : Fin L → Bool := Function.update y a (x a)
      rw [Finset.sum_eq_single z₀]
      · have h1 : ∀ i, i ≠ a → y i = z₀ i := fun i hi => by
          rw [show z₀ i = y i from Function.update_of_ne hi _ _]
        have h2 : ∀ i, i ≠ b → z₀ i = x i := fun i hib => by
          by_cases hia : i = a
          · subst hia
            exact Function.update_self i (x i) y
          · rw [show z₀ i = y i from Function.update_of_ne hia _ _, hrest i hia hib]
        have hza : z₀ a = x a := Function.update_self a (x a) y
        have hzb : z₀ b = y b := Function.update_of_ne hab.symm _ _
        rw [ite_eq_left h1, ite_eq_left h2, hza, hzb]
      · intro z _ hne
        by_cases h1 : ∀ i, i ≠ a → y i = z i
        · by_cases h2 : ∀ i, i ≠ b → z i = x i
          · exfalso
            apply hne
            funext i
            by_cases hia : i = a
            · subst hia
              have := h2 i hab
              simpa [z₀] using this
            · rw [show z₀ i = y i from Function.update_of_ne hia _ _]
              exact (h1 i hia).symm
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · rw [ite_eq_right hrest]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ i, i ≠ a → y i = z i
      · have h2 : ¬∀ i, i ≠ b → z i = x i := fun h2 =>
          hrest fun i hia hib => (h1 i hia).trans (h2 i hib)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [heval j k hjk M N, heval k j hjk.symm N M]
  by_cases hrest : ∀ i, i ≠ j → i ≠ k → y i = x i
  · have hrest' : ∀ i, i ≠ k → i ≠ j → y i = x i := fun i hik hij => hrest i hij hik
    rw [ite_eq_left hrest, ite_eq_left hrest', mul_comm]
  · have hrest' : ¬∀ i, i ≠ k → i ≠ j → y i = x i := fun h =>
      hrest fun i hij hik => h i hik hij
    rw [ite_eq_right hrest, ite_eq_right hrest']

theorem singleSiteOp_conjTranspose {L : ℕ} (j : Fin L) (M : Matrix Bool Bool ℂ) :
    (singleSiteOp j M)ᴴ = singleSiteOp j Mᴴ := by
  ext y x
  simp only [conjTranspose_apply, singleSiteOp, Matrix.of_apply]
  by_cases h : ∀ i, i ≠ j → y i = x i
  · have h' : ∀ i, i ≠ j → x i = y i := fun i hi => (h i hi).symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬∀ i, i ≠ j → x i = y i := fun h' => h fun i hi => (h' i hi).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- The Jordan–Wigner fermionic annihilation operator `a_k = (1/2)(X_k + iY_k) ∏_{j < k} Z_j`
on a finite `L`-qubit spin chain (Eq. `JordanWigner`). -/
def finAnn {L : ℕ} (k : Fin L) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  singleSiteOp k lowerOp *
    ((List.finRange L).filter (· < k) |>.map fun j => singleSiteOp j pauliZ).prod

theorem finAnn_eq_mul_prod {L : ℕ} (k : Fin L) :
    finAnn k =
      singleSiteOp k lowerOp *
        ((List.finRange L).filter (· < k) |>.map fun j => singleSiteOp j pauliZ).prod := by rfl

theorem finAnn_eq_pauli {L : ℕ} (k : Fin L) :
    finAnn k =
      singleSiteOp k ((1 / 2 : ℂ) • (pauliX + Complex.I • pauliY)) *
        ((List.finRange L).filter (· < k) |>.map fun j => singleSiteOp j pauliZ).prod := by
  rw [finAnn, lowerOp_eq_pauli]

/-- The Jordan–Wigner fermionic creation operator `a_k†` on a finite `L`-qubit spin chain. -/
def finCre {L : ℕ} (k : Fin L) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  (finAnn k)ᴴ

theorem finCre_eq_conjTranspose {L : ℕ} (k : Fin L) :
    finCre k = (finAnn k)ᴴ := by rfl

/-- The finite-chain current operator `J_ℓ = ∑_{k=0}^{L-1-ℓ} a_{k+ℓ}† a_k` on `L` qubits
(Eq. 476). -/
def finCurrentOp (L ℓ : ℕ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ k : Fin L, if h : k.val + ℓ < L then finCre ⟨k.val + ℓ, h⟩ * finAnn k else 0

theorem finCurrentOp_eq_sum (L ℓ : ℕ) :
    finCurrentOp L ℓ =
      ∑ k : Fin L, if h : k.val + ℓ < L then finCre ⟨k.val + ℓ, h⟩ * finAnn k else 0 := by rfl

/-- The product `∏_{j} J_{ν_j}` of finite-chain current operators for cycle lengths `ν`. -/
def finCurrentOpProd (L : ℕ) (ν : List ℕ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  (ν.map (finCurrentOp L)).prod

@[simp]
theorem finCurrentOpProd_nil (L : ℕ) : finCurrentOpProd L [] = 1 := by
  simp [finCurrentOpProd]

@[simp]
theorem finCurrentOpProd_cons (L ℓ : ℕ) (ν : List ℕ) :
    finCurrentOpProd L (ℓ :: ν) = finCurrentOp L ℓ * finCurrentOpProd L ν := by
  simp [finCurrentOpProd]

theorem finCurrentOpProd_append (L : ℕ) (ν₁ ν₂ : List ℕ) :
    finCurrentOpProd L (ν₁ ++ ν₂) = finCurrentOpProd L ν₁ * finCurrentOpProd L ν₂ := by
  simp [finCurrentOpProd]

/-- The unnormalized `2n`-qubit spin-chain state `|ψ_g⟩ = (∏_j J_{ν_j}) |1^n 0^n⟩`
encoding all irreducible characters of `g ∈ Sₙ` (Eq. `psi_g`). -/
noncomputable def psiState {n : ℕ} (g : Equiv.Perm (Fin n)) : Cslib.Quantum.Qubits (2 * n) :=
  WithLp.toLp 2 (finCurrentOpProd (2 * n) (cycleLengths g) *ᵥ
    (Cslib.Quantum.ket (initBitString n)).ofLp)

theorem psiState_ofLp_eq {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (psiState g).ofLp =
      finCurrentOpProd (2 * n) (cycleLengths g) *ᵥ
        (Cslib.Quantum.ket (initBitString n)).ofLp := by rfl

/-- The nearest-neighbor hopping operator `x̂_i = a_{i+1}† a_i` on an `L`-qubit chain
(Section 7). -/
def finHopOp {L : ℕ} (i : Fin (L - 1)) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  finCre ⟨i.val + 1, by omega⟩ * finAnn ⟨i.val, by omega⟩

theorem finHopOp_eq_mul {L : ℕ} (i : Fin (L - 1)) :
    finHopOp i = finCre ⟨i.val + 1, by omega⟩ * finAnn ⟨i.val, by omega⟩ := by rfl

/-- The non-commuting complete symmetric polynomial operator
`ĥ_k = ∑_{i₁ > ⋯ > i_k} x̂_{i₁} x̂_{i₂} ⋯ x̂_{i_k}` on an `L`-qubit chain (Eq. `eq:hk`). -/
def ncCompleteSymm (L k : ℕ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (L - 1))),
    ((s.sort (· ≥ ·)).map (finHopOp (L := L))).prod

theorem ncCompleteSymm_eq_sum (L k : ℕ) :
    ncCompleteSymm L k =
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (L - 1))),
        ((s.sort (· ≥ ·)).map (finHopOp (L := L))).prod := by rfl

/-- The product `ĥ_μ = ∏_{j} ĥ_{μ_j}` for a list of parts `μ`. -/
def ncCompleteSymmProd (L : ℕ) (parts : List ℕ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  (parts.map (ncCompleteSymm L)).prod

@[simp]
theorem ncCompleteSymmProd_nil (L : ℕ) : ncCompleteSymmProd L [] = 1 := by
  simp [ncCompleteSymmProd]

@[simp]
theorem ncCompleteSymmProd_cons (L k : ℕ) (parts : List ℕ) :
    ncCompleteSymmProd L (k :: parts) = ncCompleteSymm L k * ncCompleteSymmProd L parts := by
  simp [ncCompleteSymmProd]

/-- The unnormalized `2n`-qubit state `|ψ_μ⟩ = ĥ_μ |1^n 0^n⟩` encoding Kostka numbers
`K_{λ, μ}` (Section 7). -/
noncomputable def kostkaState {n : ℕ} (μ : n.Partition) : Cslib.Quantum.Qubits (2 * n) :=
  WithLp.toLp 2 (ncCompleteSymmProd (2 * n) (μ.parts.sort (· ≥ ·)) *ᵥ
    (Cslib.Quantum.ket (initBitString n)).ofLp)

theorem kostkaState_ofLp_eq {n : ℕ} (μ : n.Partition) :
    (kostkaState μ).ofLp =
      ncCompleteSymmProd (2 * n) (μ.parts.sort (· ≥ ·)) *ᵥ
        (Cslib.Quantum.ket (initBitString n)).ofLp := by rfl

/-! ### Matrix Product Operators (MPO) and Matrix Product States (MPS) -/

/-- A Matrix Product Operator (MPO) on `L` qubits with bond dimension `D`.
At site `s`, `tensor s a b` is the `2 × 2` physical operator associated with virtual
left index `a` and right index `b`, contracted against boundary vectors `leftVec` and
`rightVec`. -/
@[ext]
structure MPO (L D : ℕ) where
  /-- Site tensor `⟨a | T^{[s]} | b⟩ ∈ M₂(ℂ)`. -/
  tensor : Fin L → Fin D → Fin D → Matrix Bool Bool ℂ
  /-- Left virtual boundary vector `⟨v_L|`. -/
  leftVec : Fin D → ℂ
  /-- Right virtual boundary vector `|v_R⟩`. -/
  rightVec : Fin D → ℂ

/-- A Matrix Product State (MPS) on `L` qubits with bond dimension `D`. -/
@[ext]
structure MPS (L D : ℕ) where
  /-- Site matrices `A^{[s]}(x_s) ∈ M_D(ℂ)`. -/
  tensor : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ
  /-- Left virtual boundary vector `⟨v_L|`. -/
  leftVec : Fin D → ℂ
  /-- Right virtual boundary vector `|v_R⟩`. -/
  rightVec : Fin D → ℂ

/-- Construct a translation-invariant MPO from a single bulk tensor `T` and boundary vectors. -/
def MPO.ofUniform (L D : ℕ) (T : Fin D → Fin D → Matrix Bool Bool ℂ)
    (leftVec rightVec : Fin D → ℂ) : MPO L D where
  tensor := fun _ => T
  leftVec := leftVec
  rightVec := rightVec

@[simp]
theorem MPO.ofUniform_tensor (L D : ℕ) (T : Fin D → Fin D → Matrix Bool Bool ℂ)
    (leftVec rightVec : Fin D → ℂ) (s : Fin L) :
    (MPO.ofUniform L D T leftVec rightVec).tensor s = T := by rfl

@[simp]
theorem MPO.ofUniform_leftVec (L D : ℕ) (T : Fin D → Fin D → Matrix Bool Bool ℂ)
    (leftVec rightVec : Fin D → ℂ) :
    (MPO.ofUniform L D T leftVec rightVec).leftVec = leftVec := by rfl

@[simp]
theorem MPO.ofUniform_rightVec (L D : ℕ) (T : Fin D → Fin D → Matrix Bool Bool ℂ)
    (leftVec rightVec : Fin D → ℂ) :
    (MPO.ofUniform L D T leftVec rightVec).rightVec = rightVec := by rfl

/-- The virtual transfer matrix of an MPO `M` at site `s` for physical indices `(y_s, x_s)`. -/
def MPO.siteMatrix {L D : ℕ} (M : MPO L D) (s : Fin L) (y x : Bool) :
    Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun a b => M.tensor s a b y x

theorem MPO.siteMatrix_entry {L D : ℕ} (M : MPO L D) (s : Fin L) (y x : Bool) (a b : Fin D) :
    M.siteMatrix s y x a b = M.tensor s a b y x := by rfl

/-- The `2^L × 2^L` operator represented by an MPO `M` via contracting all virtual bonds. -/
def MPO.toMatrix {L D : ℕ} (M : MPO L D) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  Matrix.of fun y x =>
    dotProduct M.leftVec ((List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod *ᵥ
      M.rightVec)

theorem MPO.toMatrix_entry {L D : ℕ} (M : MPO L D) (y x : Fin L → Bool) :
    M.toMatrix y x =
      dotProduct M.leftVec ((List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod *ᵥ
        M.rightVec) := by rfl

/-- The computational basis amplitude `⟨x | Ψ⟩` of an MPS `Ψ`. -/
def MPS.amp {L D : ℕ} (Ψ : MPS L D) (x : Fin L → Bool) : ℂ :=
  dotProduct Ψ.leftVec ((List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod *ᵥ Ψ.rightVec)

theorem MPS.amp_eq_dotProduct {L D : ℕ} (Ψ : MPS L D) (x : Fin L → Bool) :
    Ψ.amp x =
      dotProduct Ψ.leftVec ((List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod *ᵥ Ψ.rightVec) := by
  rfl

/-- The `L`-qubit state vector represented by an MPS `Ψ`. -/
noncomputable def MPS.toState {L D : ℕ} (Ψ : MPS L D) : Cslib.Quantum.Qubits L :=
  WithLp.toLp 2 Ψ.amp

theorem MPS.toState_ofLp_eq {L D : ℕ} (Ψ : MPS L D) : Ψ.toState.ofLp = Ψ.amp := by rfl

/-- A computational basis product state `|x₀⟩` as a bond-dimension-1 MPS. -/
def MPS.basisState {L : ℕ} (x₀ : Fin L → Bool) : MPS L 1 where
  tensor := fun s b => Matrix.of fun _ _ => if b = x₀ s then 1 else 0
  leftVec := fun _ => 1
  rightVec := fun _ => 1

/-- Exact MPO–MPS contraction: applying an MPO of bond dimension `D₁` to an MPS of bond
dimension `D₂` produces an MPS of bond dimension `D₁ * D₂`. -/
def MPO.applyMPS {L D₁ D₂ : ℕ} (M : MPO L D₁) (Ψ : MPS L D₂) : MPS L (D₁ * D₂) where
  tensor := fun s y =>
    (∑ x : Bool, M.siteMatrix s y x ⊗ₖ Ψ.tensor s x).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm
  leftVec := fun p => M.leftVec (finProdFinEquiv.symm p).1 * Ψ.leftVec (finProdFinEquiv.symm p).2
  rightVec := fun p =>
    M.rightVec (finProdFinEquiv.symm p).1 * Ψ.rightVec (finProdFinEquiv.symm p).2

theorem MPS.basisState_amp {L : ℕ} (x₀ x : Fin L → Bool) :
    (MPS.basisState x₀).amp x = if x = x₀ then 1 else 0 := by
  have hprod :
      (List.ofFn fun s : Fin L => (MPS.basisState x₀).tensor s (x s)).prod =
        Matrix.of fun (_ _ : Fin 1) => if x = x₀ then (1 : ℂ) else 0 := by
    have haux : ∀ (l : List (Fin L)),
        (l.map fun s => (MPS.basisState x₀).tensor s (x s)).prod =
          Matrix.of fun (_ _ : Fin 1) => if ∀ s ∈ l, x s = x₀ s then (1 : ℂ) else 0 := by
      intro l
      induction l with
      | nil =>
        ext a b
        fin_cases a; fin_cases b
        simp
      | cons s tl ih =>
        rw [List.map_cons, List.prod_cons, ih]
        ext a b
        fin_cases a; fin_cases b
        simp only [Matrix.mul_apply, Fin.sum_univ_one, MPS.basisState, Matrix.of_apply,
          List.mem_cons, forall_eq_or_imp]
        by_cases hs : x s = x₀ s <;> by_cases htl : ∀ t ∈ tl, x t = x₀ t <;> simp [hs, htl]
    rw [List.ofFn_eq_map]
    convert haux (List.finRange L) using 2
    ext a b
    simp [funext_iff]
  rw [MPS.amp, hprod]
  simp [dotProduct, mulVec, MPS.basisState]

theorem MPS.basisState_toState {L : ℕ} (x₀ : Fin L → Bool) :
    (MPS.basisState x₀).toState = Cslib.Quantum.ket x₀ := by
  ext x
  simp [MPS.toState, MPS.basisState_amp, Cslib.Quantum.ket_apply]

/-- Contraction of a product of Kronecker-summed site matrices equals the sum over all bit
strings of the Kronecker product of the individual site products. -/
private theorem list_prod_sum_kronecker {α : Type*} {D₁ D₂ : ℕ}
    (f : α → Bool → Matrix (Fin D₁) (Fin D₁) ℂ)
    (g : α → Bool → Matrix (Fin D₂) (Fin D₂) ℂ) (l : List α) :
    (l.map fun a => ∑ b : Bool, f a b ⊗ₖ g a b).prod =
      ∑ bs : Fin l.length → Bool,
        ((List.ofFn fun i : Fin l.length => f (l.get i) (bs i)).prod) ⊗ₖ
        ((List.ofFn fun i : Fin l.length => g (l.get i) (bs i)).prod) := by
  induction l with
  | nil =>
    simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul]
    symm
    dsimp only [List.length_cons]
    rw [← (Fin.consEquiv (fun _ : Fin (tl.length + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun bs _ => ?_
    simp [List.ofFn_succ]

theorem MPO.applyMPS_amp {L D₁ D₂ : ℕ} (M : MPO L D₁) (Ψ : MPS L D₂) (y : Fin L → Bool) :
    (M.applyMPS Ψ).amp y = (M.toMatrix *ᵥ Ψ.amp) y := by
  have hsub :
      (List.ofFn fun s : Fin L => (M.applyMPS Ψ).tensor s (y s)).prod =
        ((List.ofFn fun s : Fin L =>
          ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
    have haux : ∀ (l : List (Fin L)),
        (l.map fun s => (M.applyMPS Ψ).tensor s (y s)).prod =
          ((l.map fun s => ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      intro l
      induction l with
      | nil =>
        exact (Matrix.submatrix_one_equiv finProdFinEquiv.symm).symm
      | cons s tl ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
        rw [← Matrix.submatrix_mul_equiv
          (∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x)
          (tl.map fun s => ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod
          finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm]
        rfl
    simpa [List.ofFn_eq_map] using haux (List.finRange L)
  have hlist :
      (List.ofFn fun s : Fin L => ∑ x : Bool, M.siteMatrix s (y s) x ⊗ₖ Ψ.tensor s x).prod =
        ∑ x : Fin L → Bool,
          (List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod ⊗ₖ
          (List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod := by
    rw [List.ofFn_eq_map, list_prod_sum_kronecker]
    let e : (Fin (List.finRange L).length → Bool) ≃ (Fin L → Bool) :=
      Equiv.arrowCongr (finCongr (List.length_finRange)) (Equiv.refl Bool)
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    · congr 1
      ext s
      simp [e]
    · congr 1
      ext s
      simp [e]
  have hbilin :
      ∀ (P : Matrix (Fin D₁) (Fin D₁) ℂ) (Q : Matrix (Fin D₂) (Fin D₂) ℂ),
        dotProduct (M.applyMPS Ψ).leftVec
            (((P ⊗ₖ Q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) *ᵥ
              (M.applyMPS Ψ).rightVec) =
          dotProduct M.leftVec (P *ᵥ M.rightVec) * dotProduct Ψ.leftVec (Q *ᵥ Ψ.rightVec) := by
    intro P Q
    simp only [dotProduct, mulVec, MPO.applyMPS, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp_rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [mul_mul_mul_comm]
    congr 1
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    ring
  rw [MPS.amp, hsub, hlist]
  have hsub_sum :
      (∑ x : Fin L → Bool,
        (List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod ⊗ₖ
        (List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm =
      ∑ x : Fin L → Bool,
        ((List.ofFn fun s : Fin L => M.siteMatrix s (y s) (x s)).prod ⊗ₖ
        (List.ofFn fun s : Fin L => Ψ.tensor s (x s)).prod).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.sum_apply]
  rw [hsub_sum, Matrix.sum_mulVec, dotProduct_sum]
  rw [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hbilin]
  rfl

theorem MPO.applyMPS_toState {L D₁ D₂ : ℕ} (M : MPO L D₁) (Ψ : MPS L D₂) :
    (M.applyMPS Ψ).toState = WithLp.toLp 2 (M.toMatrix *ᵥ Ψ.toState.ofLp) := by
  ext y
  exact M.applyMPS_amp Ψ y

/-! ### Row and column character sampling distributions and granularity (Definition 1) -/

/-- The row sampling probability distribution `P_g(λ) = χ_λ(g)² / |E_g|` over partitions
`λ ⊢ n` (Eq. `eq:rowsamp`). -/
noncomputable def rowSamplingPMF {n : ℕ} (g : Equiv.Perm (Fin n)) : PMF (n.Partition) :=
  PMF.ofFintype
    (fun lam => ENNReal.ofReal ((TauCeti.spechtChar lam g : ℝ) ^ 2 / (centralizerSize g : ℝ)))
    (by
      have hpos : (0 : ℝ) < (centralizerSize g : ℝ) :=
        Nat.cast_pos.mpr (centralizerSize_pos g)
      have hsum :
          ∑ lam : n.Partition,
            (TauCeti.spechtChar lam g : ℝ) ^ 2 / (centralizerSize g : ℝ) = 1 := by
        rw [← Finset.sum_div]
        have horth := TauCeti.sum_spechtChar_mul_spechtChar g g
        simp only [IsConj.refl, ite_true] at horth
        have hcast :
            (∑ lam : n.Partition, (TauCeti.spechtChar lam g : ℝ) ^ 2) =
              (centralizerSize g : ℝ) := by
          have h1 : (∑ lam : n.Partition, (TauCeti.spechtChar lam g : ℤ) ^ 2) =
              (centralizerSize g : ℤ) := by
            simpa [sq, centralizerSize] using horth
          exact_mod_cast h1
        rw [hcast, div_self hpos.ne']
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hsum, ENNReal.ofReal_one])

theorem rowSamplingPMF_apply_toReal {n : ℕ} (g : Equiv.Perm (Fin n)) (lam : n.Partition) :
    (rowSamplingPMF g lam).toReal =
      (TauCeti.spechtChar lam g : ℝ) ^ 2 / (centralizerSize g : ℝ) := by
  rw [rowSamplingPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- The column sampling probability distribution `P_λ(g) = χ_λ(g)² / n!` over permutations
`g ∈ Sₙ` (Eq. `eq:colsamp`). -/
noncomputable def colSamplingPMF {n : ℕ} (lam : n.Partition) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype
    (fun g => ENNReal.ofReal ((TauCeti.spechtChar lam g : ℝ) ^ 2 / (n.factorial : ℝ)))
    (by
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hsum :
          ∑ g : Equiv.Perm (Fin n),
            (TauCeti.spechtChar lam g : ℝ) ^ 2 / (n.factorial : ℝ) = 1 := by
        rw [← Finset.sum_div]
        have horth := TauCeti.sum_perm_spechtChar_mul_spechtChar lam lam
        simp only [ite_true] at horth
        have hcast :
            (∑ g : Equiv.Perm (Fin n), (TauCeti.spechtChar lam g : ℝ) ^ 2) =
              (n.factorial : ℝ) := by
          have h1 : (∑ g : Equiv.Perm (Fin n), (TauCeti.spechtChar lam g : ℤ) ^ 2) =
              (n.factorial : ℤ) := by
            simpa [sq] using horth
          exact_mod_cast h1
        rw [hcast, div_self hpos.ne']
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hsum, ENNReal.ofReal_one])

theorem colSamplingPMF_apply_toReal {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    (colSamplingPMF lam g).toReal =
      (TauCeti.spechtChar lam g : ℝ) ^ 2 / (n.factorial : ℝ) := by
  rw [colSamplingPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

/-- **Definition 1 (Granularity with parameter `γ`)**: a probability distribution `P` over a
finite set `Ω` has granularity `γ ≥ 1` if `P(x)` is an integer multiple of `γ / |Ω|` for
every `x ∈ Ω` (`main.tex:915-921`). -/
def IsGranularWith {Ω : Type*} [Fintype Ω] (P : PMF Ω) (γ : ℝ) : Prop :=
  1 ≤ γ ∧ ∀ x : Ω, ∃ k : ℤ, (P x).toReal = γ * (k : ℝ) / (Fintype.card Ω : ℝ)

theorem isGranularWith_iff {Ω : Type*} [Fintype Ω] (P : PMF Ω) (γ : ℝ) :
    IsGranularWith P γ ↔
      1 ≤ γ ∧ ∀ x : Ω, ∃ k : ℤ, (P x).toReal = γ * (k : ℝ) / (Fintype.card Ω : ℝ) := by rfl

/-- **Definition 1 (Granularity)**: a probability distribution `P` over a finite set `Ω` is
granular if there exists `γ ≥ 1` such that `P` has granularity `γ` (`main.tex:915-921`). -/
def IsGranular {Ω : Type*} [Fintype Ω] (P : PMF Ω) : Prop :=
  ∃ γ : ℝ, IsGranularWith P γ

theorem isGranular_iff {Ω : Type*} [Fintype Ω] (P : PMF Ω) :
    IsGranular P ↔ ∃ γ : ℝ, IsGranularWith P γ := by rfl

end Papers.arxiv_2501_12579
