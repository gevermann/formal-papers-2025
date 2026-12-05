module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subsystem Qubit Registers, Polynomial State Encodings, C-SIGN Gates, and Parity Subspaces

This module formalizes the multi-qubit register infrastructure, multivariate polynomial state
representations, controlled-phase and C-SIGN gates, and pure parity subspaces needed for lower
bounds on depth-2 $\mathrm{QAC}$-circuits computing parity:

1. **Subsystem Qubit Spaces & Tensor Products**:
   - `SubQubitSpace S`: Hilbert space $\ell^2(S \to \mathrm{Bool}, \mathbb{C})$ on a qubit
     subset $S \subseteq \mathrm{Fin}\,r$, computational basis kets `subKet`, isometric
     identification `univSubEquiv` on $\mathrm{Finset.univ}$, bilinear tensor products `ketTensor`
     and `ketTensorUniv`, inner-product and norm multiplicativity, normalization extraction
     (`exists_normalized_of_ketTensorUniv_eq`), and four-part coordinate splitting
     (`ketTensor_assoc_four`) for two bipartitions $\{A, B\}$ and $\{C, D\}$.
2. **Multivariate Polynomial Representations of Quantum States**:
   - `polyState₁`: injective linear encoding of $S$-qubit states into degree-1 multivariate
     polynomials over $\{x_s : s \in \mathrm{Bool}^S\}$.
   - `polyState₂`: injective linear encoding of $r$-qubit states into polynomials over disjoint
     variable sets for a bipartition $\{A, B\}$, factoring on product states
     (`polyState₂_ketTensorUniv`).
   - `polyState₄`: injective linear encoding over a four-part partition $(U_1, U_2, U_3, U_4)$,
     factoring across both $\{A, B\} = \{U_1 \cup U_2, U_3 \cup U_4\}$
     (`polyState₄_ketTensorUniv_AB`) and $\{C, D\} = \{U_1 \cup U_3, U_2 \cup U_4\}$
     (`polyState₄_ketTensorUniv_CD`).
3. **Controlled-Phase and C-SIGN Operators**:
   - `cPhaseGate` and `czGate`, basis ket action, empty-control convention `czGate ∅ = -id`,
     isometry and involution laws, commutativity, subset simplification
     (`cPhaseGate_eq_cPhaseGate_of_subset`), and tensor-factor action
     (`cPhaseGate_ketTensorUniv_left`, `cPhaseGate_ketTensorUniv_right`).
4. **Pure Parity Subspaces and Annihilation Lemma**:
   - `hammingWeight` and `bitParity`, parity subspaces `paritySubspace r b`, coordinate membership
     (`mem_paritySubspace_iff`), dimension formula $\dim \mathcal{P}_b = 2^{r-1}$
     (`finrank_paritySubspace`), tensor additivity (`ketTensorUniv_mem_paritySubspace`),
     `HasPureParity` / `IsPureParityState`, and the pure-parity annihilation lemma
     (`exists_pureParity_inner_allOnes_eq_zero`).

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`):
  - Section 2.2: `cPhaseGate`, `czGate`, `czGate_empty`, `czGate_comp_self`
  - Section 2.3: `polyState₁`, `polyState₂`,
    `polyState₂_ketTensorUniv`,
    `polyState₂_injective`, `polyState₄`,
    `polyState₄_ketTensorUniv_AB`, `polyState₄_ketTensorUniv_CD`, `polyState₄_injective`
  - Section 4 & Remark 4.5: `ketTensor`, `ketTensorUniv`, `ketTensor_assoc_four`,
    `cPhaseGate_eq_cPhaseGate_of_subset`, `cPhaseGate_ketTensorUniv_left`,
    `cPhaseGate_ketTensorUniv_right`
  - Section 5: `hammingWeight`, `bitParity`,
    `paritySubspace`, `mem_paritySubspace_iff`, `finrank_paritySubspace`,
    `ketTensorUniv_mem_paritySubspace`, `HasPureParity`, `IsPureParityState`,
    `exists_pureParity_inner_allOnes_eq_zero`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

/-! ### Section 1: Subsystem Qubit Spaces and Tensor Products -/

section SubsystemSpaces

/-- The Hilbert space $\ell^2(S \to \mathrm{Bool}, \mathbb{C})$ of a qubit subsystem indexed by a
finite subset $S \subseteq \mathrm{Fin}\,r$. -/
abbrev SubQubitSpace {r : ℕ} (S : Finset (Fin r)) : Type :=
  EuclideanSpace ℂ (S → Bool)

/-- The computational basis state $|x\rangle_S \in \mathrm{SubQubitSpace}(S)$ associated with a
subsystem bitstring $x : S \to \mathrm{Bool}$. -/
noncomputable def subKet {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) : SubQubitSpace S :=
  EuclideanSpace.single x 1

/-- Definitional representation of `subKet S x` as `EuclideanSpace.single x 1`. -/
lemma subKet_def {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) :
    subKet S x = EuclideanSpace.single x 1 :=
  rfl

/-- Coordinate evaluation of a subsystem computational basis ket $|x\rangle_S$. -/
@[simp, grind =]
lemma subKet_apply {r : ℕ} (S : Finset (Fin r)) (x y : S → Bool) :
    (subKet S x).ofLp y = if y = x then 1 else 0 := by
  simp [subKet_def]

/-- Taking the inner product with `subKet S x` on the left extracts the $x$-th coordinate of
$\psi \in \mathrm{SubQubitSpace}(S)$. -/
lemma inner_subKet_left {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) (ψ : SubQubitSpace S) :
    ⟪subKet S x, ψ⟫_ℂ = ψ.ofLp x := by
  rw [subKet_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Taking the inner product with `subKet S x` on the right extracts the complex conjugate of the
$x$-th coordinate of $\psi \in \mathrm{SubQubitSpace}(S)$. -/
lemma inner_subKet_right {r : ℕ} (S : Finset (Fin r)) (ψ : SubQubitSpace S) (x : S → Bool) :
    ⟪ψ, subKet S x⟫_ℂ = starRingEnd ℂ (ψ.ofLp x) := by
  rw [subKet_def, EuclideanSpace.inner_single_right, one_mul]

/-- Orthonormality of subsystem computational basis kets. -/
lemma inner_subKet_subKet {r : ℕ} (S : Finset (Fin r)) (x y : S → Bool) :
    ⟪subKet S x, subKet S y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_subKet_left, subKet_apply, eq_comm]

/-- Every subsystem computational basis ket `subKet S x` has unit norm. -/
@[simp]
lemma norm_subKet {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) :
    ‖subKet S x‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_subKet_subKet]
  simp

/-- Every subsystem computational basis ket `subKet S x` is a normalized quantum state. -/
lemma isNormalizedState_subKet {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) :
    QuantumInformation.IsNormalizedState (subKet S x) :=
  norm_subKet S x

/-- Canonical bitstring equivalence between `(↥(Finset.univ : Finset (Fin r)) → Bool)` and
`Fin r → Bool`. -/
def univBitstringEquiv (r : ℕ) :
    (↥(Finset.univ : Finset (Fin r)) → Bool) ≃ (Fin r → Bool) where
  toFun x i := x ⟨i, Finset.mem_univ i⟩
  invFun x i := x i.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical $\mathbb{C}$-linear isometric equivalence identifying the full-register subsystem
`SubQubitSpace Finset.univ` with `QuantumInformation.QubitSpace r`. -/
noncomputable def univSubEquiv (r : ℕ) :
    SubQubitSpace (Finset.univ : Finset (Fin r)) ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace r :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (univBitstringEquiv r)

/-- Coordinate evaluation of `univSubEquiv r`. -/
@[simp, grind =]
lemma univSubEquiv_apply {r : ℕ} (ψ : SubQubitSpace (Finset.univ : Finset (Fin r)))
    (x : Fin r → Bool) :
    (univSubEquiv r ψ).ofLp x = ψ.ofLp (fun i ↦ x i.1) :=
  rfl

/-- Coordinate evaluation of `(univSubEquiv r).symm`. -/
@[simp, grind =]
lemma univSubEquiv_symm_apply {r : ℕ} (ψ : QuantumInformation.QubitSpace r)
    (x : ↥(Finset.univ : Finset (Fin r)) → Bool) :
    ((univSubEquiv r).symm ψ).ofLp x = ψ.ofLp (fun i ↦ x ⟨i, Finset.mem_univ i⟩) := by
  rw [univSubEquiv, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- `univSubEquiv r` maps full-register subsystem basis kets to `QuantumInformation.ket`. -/
lemma univSubEquiv_subKet {r : ℕ} (x : ↥(Finset.univ : Finset (Fin r)) → Bool) :
    univSubEquiv r (subKet Finset.univ x) =
      QuantumInformation.ket (fun i ↦ x ⟨i, Finset.mem_univ i⟩) := by
  ext y
  by_cases hy : y = fun i ↦ x ⟨i, Finset.mem_univ i⟩
  · subst hy; simp
  · have hy' : (fun i : ↥(Finset.univ : Finset (Fin r)) ↦ y i.1) ≠ x := by
      intro h; apply hy; ext i; exact congrFun h ⟨i, Finset.mem_univ i⟩
    simp [hy, hy']

/-- Equivalence between pairs of bitstrings on disjoint subsets `A, B` with `A ∪ B = S` and
bitstrings on `S`. -/
def unionBitstringEquiv {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) :
    (A → Bool) × (B → Bool) ≃ (S → Bool) where
  toFun p k :=
    if hk : k.1 ∈ A then p.1 ⟨k.1, hk⟩
    else p.2 ⟨k.1, (Finset.mem_union.mp (hun ▸ k.2)).resolve_left hk⟩
  invFun x :=
    (fun i ↦ x ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩,
     fun j ↦ x ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩)
  left_inv p := by
    rcases p with ⟨s, t⟩; ext i
    · simp [i.2]
    · simp [Finset.disjoint_right.mp hAB i.2]
  right_inv x := by ext k; by_cases hk : k.1 ∈ A <;> simp [hk]

@[simp] lemma unionBitstringEquiv_apply_left {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) (s : A → Bool) (t : B → Bool) (i : A) :
    unionBitstringEquiv hAB hun (s, t) ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩ = s i := by
  simp [unionBitstringEquiv, i.2]

@[simp] lemma unionBitstringEquiv_apply_right {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) (s : A → Bool) (t : B → Bool) (j : B) :
    unionBitstringEquiv hAB hun (s, t) ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩ = t j := by
  simp [unionBitstringEquiv, Finset.disjoint_right.mp hAB j.2]

/-- Equivalence between pairs of bitstrings on a bipartition `{A, B}` of `Finset.univ` and
full-register bitstrings `Fin r → Bool`. -/
def bipartitionEquiv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) :
    (A → Bool) × (B → Bool) ≃ (Fin r → Bool) where
  toFun p k :=
    if hk : k ∈ A then p.1 ⟨k, hk⟩
    else p.2 ⟨k, (Finset.mem_union.mp (hcov ▸ Finset.mem_univ k)).resolve_left hk⟩
  invFun x := (fun i ↦ x i.1, fun j ↦ x j.1)
  left_inv p := by
    rcases p with ⟨s, t⟩; ext i
    · simp [i.2]
    · simp [Finset.disjoint_right.mp hAB i.2]
  right_inv x := by ext k; by_cases hk : k ∈ A <;> simp [hk]

@[simp] lemma bipartitionEquiv_apply_left {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (s : A → Bool) (t : B → Bool) (i : A) :
    bipartitionEquiv hAB hcov (s, t) i.1 = s i := by simp [bipartitionEquiv, i.2]

@[simp] lemma bipartitionEquiv_apply_right {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (s : A → Bool) (t : B → Bool) (j : B) :
    bipartitionEquiv hAB hcov (s, t) j.1 = t j := by
  simp [bipartitionEquiv, Finset.disjoint_right.mp hAB j.2]

@[simp] lemma bipartitionEquiv_symm_fst {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (x : Fin r → Bool) :
    ((bipartitionEquiv hAB hcov).symm x).1 = fun i : A ↦ x i.1 := rfl

@[simp] lemma bipartitionEquiv_symm_snd {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (x : Fin r → Bool) :
    ((bipartitionEquiv hAB hcov).symm x).2 = fun j : B ↦ x j.1 := rfl

/-- Bilinear tensor product `ketTensorUnion hAB hun : SubQubitSpace A →ₗ[ℂ] SubQubitSpace B →ₗ[ℂ]
SubQubitSpace S` for disjoint subsets `A, B` with `A ∪ B = S`. -/
def ketTensorUnion {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace B →ₗ[ℂ] SubQubitSpace S where
  toFun ψA :=
    { toFun := fun ψB ↦ WithLp.toLp 2 (fun x ↦
        ψA.ofLp ((unionBitstringEquiv hAB hun).symm x).1 *
          ψB.ofLp ((unionBitstringEquiv hAB hun).symm x).2)
      map_add' := fun ψB₁ ψB₂ ↦ by ext x; simp [mul_add]
      map_smul' := fun c ψB ↦ by ext x; simp [mul_left_comm] }
  map_add' ψA₁ ψA₂ := by ext ψB x; simp [add_mul]
  map_smul' c ψA := by ext ψB x; simp [mul_assoc]

/-- Coordinate evaluation of `ketTensorUnion`. -/
@[simp, grind =] lemma ketTensorUnion_apply {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) (x : S → Bool) :
    (ketTensorUnion hAB hun ψA ψB).ofLp x =
      ψA.ofLp (fun i ↦ x ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) *
        ψB.ofLp (fun j ↦ x ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩) := rfl

/-- Bilinear tensor product on disjoint qubit subsystems `A, B ⊆ Finset.univ`. -/
def ketTensor {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace B →ₗ[ℂ] SubQubitSpace (A ∪ B) :=
  ketTensorUnion hAB rfl

/-- Coordinate evaluation of `ketTensor`. -/
@[simp, grind =] lemma ketTensor_apply {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) (x : (A ∪ B : Finset (Fin r)) → Bool) :
    (ketTensor hAB ψA ψB).ofLp x =
      ψA.ofLp (fun i ↦ x ⟨i.1, Finset.mem_union_left B i.2⟩) *
        ψB.ofLp (fun j ↦ x ⟨j.1, Finset.mem_union_right A j.2⟩) := rfl

/-- Bilinear tensor product mapping `SubQubitSpace A` and `SubQubitSpace B` into the full-register
Hilbert space `QuantumInformation.QubitSpace r` for a bipartition `{A, B}` of `Finset.univ`. -/
def ketTensorUniv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace B →ₗ[ℂ] QuantumInformation.QubitSpace r where
  toFun ψA :=
    { toFun := fun ψB ↦ WithLp.toLp 2 (fun x ↦
        ψA.ofLp ((bipartitionEquiv hAB hcov).symm x).1 *
          ψB.ofLp ((bipartitionEquiv hAB hcov).symm x).2)
      map_add' := fun ψB₁ ψB₂ ↦ by ext x; simp [mul_add]
      map_smul' := fun c ψB ↦ by ext x; simp [mul_left_comm] }
  map_add' ψA₁ ψA₂ := by ext ψB x; simp [add_mul]
  map_smul' c ψA := by ext ψB x; simp [mul_assoc]

/-- Explicit coordinate formula for `ketTensorUniv`. -/
@[simp, grind =]
lemma ketTensorUniv_apply {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) (x : Fin r → Bool) :
    (ketTensorUniv hAB hcov ψA ψB).ofLp x =
      ψA.ofLp (fun i : A ↦ x i.1) * ψB.ofLp (fun j : B ↦ x j.1) :=
  rfl

/-- Tensor product of subsystem basis kets under `ketTensorUnion`. -/
lemma ketTensorUnion_subKet {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) (s : A → Bool) (t : B → Bool) :
    ketTensorUnion hAB hun (subKet A s) (subKet B t) =
      subKet S (unionBitstringEquiv hAB hun (s, t)) := by
  ext x
  rw [ketTensorUnion_apply, subKet_apply, subKet_apply, subKet_apply]
  have hx :
      ((fun i ↦ x ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) = s ∧
       (fun j ↦ x ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩) = t) ↔
      x = unionBitstringEquiv hAB hun (s, t) := by
    rw [← Prod.mk.injEq]; exact (unionBitstringEquiv hAB hun).symm_apply_eq
  by_cases h1 : (fun i ↦ x ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) = s
  · by_cases h2 : (fun j ↦ x ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩) = t
    · simp [hx.mp ⟨h1, h2⟩]
    · have h3 : x ≠ unionBitstringEquiv hAB hun (s, t) := fun h ↦ h2 (hx.mpr h).2
      simp [h2, h3]
  · have h3 : x ≠ unionBitstringEquiv hAB hun (s, t) := fun h ↦ h1 (hx.mpr h).1
    simp [h1, h3]

/-- Tensor product of subsystem basis kets under `ketTensor`. -/
lemma ketTensor_subKet {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B)
    (s : A → Bool) (t : B → Bool) :
    ketTensor hAB (subKet A s) (subKet B t) =
      subKet (A ∪ B) (unionBitstringEquiv hAB rfl (s, t)) :=
  ketTensorUnion_subKet hAB rfl s t

/-- Tensor product of subsystem basis kets under `ketTensorUniv`. -/
lemma ketTensorUniv_subKet {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (s : A → Bool) (t : B → Bool) :
    ketTensorUniv hAB hcov (subKet A s) (subKet B t) =
      QuantumInformation.ket (bipartitionEquiv hAB hcov (s, t)) := by
  ext x
  rw [ketTensorUniv_apply, subKet_apply, subKet_apply, QuantumInformation.ket_apply]
  have hx :
      ((fun i : A ↦ x i.1) = s ∧ (fun j : B ↦ x j.1) = t) ↔
      x = bipartitionEquiv hAB hcov (s, t) := by
    rw [← Prod.mk.injEq]; exact (bipartitionEquiv hAB hcov).symm_apply_eq
  by_cases h1 : (fun i : A ↦ x i.1) = s
  · by_cases h2 : (fun j : B ↦ x j.1) = t
    · simp [hx.mp ⟨h1, h2⟩]
    · have h3 : x ≠ bipartitionEquiv hAB hcov (s, t) := fun h ↦ h2 (hx.mpr h).2
      simp [h2, h3]
  · have h3 : x ≠ bipartitionEquiv hAB hcov (s, t) := fun h ↦ h1 (hx.mpr h).1
    simp [h1, h3]

/-- Inner product multiplicativity for `ketTensorUnion`. -/
lemma inner_ketTensorUnion {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S)
    (ψA φA : SubQubitSpace A) (ψB φB : SubQubitSpace B) :
    ⟪ketTensorUnion hAB hun ψA ψB, ketTensorUnion hAB hun φA φB⟫_ℂ =
      ⟪ψA, φA⟫_ℂ * ⟪ψB, φB⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ketTensorUnion_apply]
  have hsum :
      (∑ x : S → Bool,
        (φA.ofLp (fun i ↦ x ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) *
          φB.ofLp (fun j ↦ x ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩)) *
        starRingEnd ℂ (ψA.ofLp (fun i ↦ x ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) *
          ψB.ofLp (fun j ↦ x ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩))) =
      ∑ p : (A → Bool) × (B → Bool),
        (φA.ofLp p.1 * starRingEnd ℂ (ψA.ofLp p.1)) *
          (φB.ofLp p.2 * starRingEnd ℂ (ψB.ofLp p.2)) := by
    refine Finset.sum_equiv (unionBitstringEquiv hAB hun).symm (fun _ ↦ by simp) fun x _ ↦ ?_
    simp only [unionBitstringEquiv, Equiv.coe_fn_symm_mk, map_mul]; ring
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Inner product multiplicativity for `ketTensor`. -/
lemma inner_ketTensor {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B)
    (ψA φA : SubQubitSpace A) (ψB φB : SubQubitSpace B) :
    ⟪ketTensor hAB ψA ψB, ketTensor hAB φA φB⟫_ℂ = ⟪ψA, φA⟫_ℂ * ⟪ψB, φB⟫_ℂ :=
  inner_ketTensorUnion hAB rfl ψA φA ψB φB

/-- Inner product multiplicativity for `ketTensorUniv`. -/
lemma inner_ketTensorUniv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (ψA φA : SubQubitSpace A) (ψB φB : SubQubitSpace B) :
    ⟪ketTensorUniv hAB hcov ψA ψB, ketTensorUniv hAB hcov φA φB⟫_ℂ =
      ⟪ψA, φA⟫_ℂ * ⟪ψB, φB⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ketTensorUniv_apply]
  have hsum :
      (∑ x : Fin r → Bool,
        (φA.ofLp (fun i : A ↦ x i.1) * φB.ofLp (fun j : B ↦ x j.1)) *
        starRingEnd ℂ (ψA.ofLp (fun i : A ↦ x i.1) * ψB.ofLp (fun j : B ↦ x j.1))) =
      ∑ p : (A → Bool) × (B → Bool),
        (φA.ofLp p.1 * starRingEnd ℂ (ψA.ofLp p.1)) *
          (φB.ofLp p.2 * starRingEnd ℂ (ψB.ofLp p.2)) := by
    refine Finset.sum_equiv (bipartitionEquiv hAB hcov).symm (fun _ ↦ by simp) fun x _ ↦ ?_
    simp only [bipartitionEquiv_symm_fst, bipartitionEquiv_symm_snd, map_mul]; ring
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Norm multiplicativity for `ketTensorUnion`. -/
lemma norm_ketTensorUnion {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    ‖ketTensorUnion hAB hun ψA ψB‖ = ‖ψA‖ * ‖ψB‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_ketTensorUnion]
  have hA : ⟪ψA, ψA⟫_ℂ = ((‖ψA‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast inner_self_eq_norm_sq_to_K ψA
  have hB : ⟪ψB, ψB⟫_ℂ = ((‖ψB‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast inner_self_eq_norm_sq_to_K ψB
  rw [hA, hB, ← Complex.ofReal_mul]
  change √(Complex.re ((‖ψA‖ ^ 2 * ‖ψB‖ ^ 2 : ℝ) : ℂ)) = _
  rw [Complex.ofReal_re, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Norm multiplicativity for `ketTensor`. -/
@[simp]
lemma norm_ketTensor {r : ℕ} {A B : Finset (Fin r)} (hAB : Disjoint A B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    ‖ketTensor hAB ψA ψB‖ = ‖ψA‖ * ‖ψB‖ :=
  norm_ketTensorUnion hAB rfl ψA ψB

/-- Norm multiplicativity for `ketTensorUniv`. -/
@[simp]
lemma norm_ketTensorUniv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    ‖ketTensorUniv hAB hcov ψA ψB‖ = ‖ψA‖ * ‖ψB‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_ketTensorUniv]
  have hA : ⟪ψA, ψA⟫_ℂ = ((‖ψA‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast inner_self_eq_norm_sq_to_K ψA
  have hB : ⟪ψB, ψB⟫_ℂ = ((‖ψB‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast inner_self_eq_norm_sq_to_K ψB
  rw [hA, hB, ← Complex.ofReal_mul]
  change √(Complex.re ((‖ψA‖ ^ 2 * ‖ψB‖ ^ 2 : ℝ) : ℂ)) = _
  rw [Complex.ofReal_re, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Tensor product of normalized subsystem states is a normalized full-register state. -/
lemma isNormalizedState_ketTensorUniv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    {ψA : SubQubitSpace A} {ψB : SubQubitSpace B}
    (hA : QuantumInformation.IsNormalizedState ψA)
    (hB : QuantumInformation.IsNormalizedState ψB) :
    QuantumInformation.IsNormalizedState (ketTensorUniv hAB hcov ψA ψB) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_ketTensorUniv,
    hA.norm_eq_one, hB.norm_eq_one, mul_one]

/-- Any product decomposition `ketTensorUniv hAB hcov u v = ψ` of a normalized state `ψ` can be
rescaled to normalized nonzero factors `u' : SubQubitSpace A` and `v' : SubQubitSpace B` with
`ketTensorUniv hAB hcov u' v' = ψ`. -/
lemma exists_normalized_of_ketTensorUniv_eq {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    {ψ : QuantumInformation.QubitSpace r} (hψ : QuantumInformation.IsNormalizedState ψ)
    {u : SubQubitSpace A} {v : SubQubitSpace B}
    (huv : ketTensorUniv hAB hcov u v = ψ) :
    ∃ u' : SubQubitSpace A, ∃ v' : SubQubitSpace B,
      QuantumInformation.IsNormalizedState u' ∧
      QuantumInformation.IsNormalizedState v' ∧
      ketTensorUniv hAB hcov u' v' = ψ ∧
      u' ≠ 0 ∧ v' ≠ 0 := by
  have hnorm : ‖u‖ * ‖v‖ = 1 := by
    rw [← norm_ketTensorUniv hAB hcov u v, huv, hψ.norm_eq_one]
  have hu_ne : u ≠ 0 := by
    intro hu0; rw [hu0, norm_zero, zero_mul] at hnorm; exact zero_ne_one hnorm
  have hv_ne : v ≠ 0 := by
    intro hv0; rw [hv0, norm_zero, mul_zero] at hnorm; exact zero_ne_one hnorm
  refine ⟨(‖u‖⁻¹ : ℂ) • u, (‖v‖⁻¹ : ℂ) • v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [QuantumInformation.isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg u), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  · rw [QuantumInformation.isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · rw [(ketTensorUniv hAB hcov).map_smul, LinearMap.smul_apply,
      (ketTensorUniv hAB hcov u).map_smul, smul_smul, huv]
    have hmul : (‖u‖⁻¹ : ℂ) * (‖v‖⁻¹ : ℂ) = 1 := by
      have hmulR : ‖u‖⁻¹ * ‖v‖⁻¹ = 1 := by rw [← mul_inv, hnorm, inv_one]
      exact_mod_cast hmulR
    rw [hmul, one_smul]
  · exact smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne))) hu_ne
  · exact smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne))) hv_ne

/-- Four-part equivalence between 4-tuples of bitstrings on pairwise disjoint subsets
`U₁, U₂, U₃, U₄` covering `Finset.univ` and full-register bitstrings `Fin r → Bool`. -/
def fourPartEquiv {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ) :
    (U₁ → Bool) × (U₂ → Bool) × (U₃ → Bool) × (U₄ → Bool) ≃ (Fin r → Bool) where
  toFun q k :=
    if h1 : k ∈ U₁ then q.1 ⟨k, h1⟩
    else if h2 : k ∈ U₂ then q.2.1 ⟨k, h2⟩
    else if h3 : k ∈ U₃ then q.2.2.1 ⟨k, h3⟩
    else q.2.2.2 ⟨k, by
      have hk : k ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄ := hcov ▸ Finset.mem_univ k
      simp only [Finset.mem_union] at hk
      rcases hk with ((h | h) | h) | h
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
      · exact h⟩
  invFun x := (fun i ↦ x i.1, fun j ↦ x j.1, fun k ↦ x k.1, fun l ↦ x l.1)
  left_inv q := by
    rcases q with ⟨s, t, u, v⟩; ext i
    · simp [i.2]
    · simp [Finset.disjoint_right.mp h12 i.2, i.2]
    · simp [Finset.disjoint_right.mp h13 i.2, Finset.disjoint_right.mp h23 i.2, i.2]
    · simp [Finset.disjoint_right.mp h14 i.2, Finset.disjoint_right.mp h24 i.2,
        Finset.disjoint_right.mp h34 i.2]
  right_inv x := by
    ext k; by_cases h1 : k ∈ U₁
    · simp [h1]
    · by_cases h2 : k ∈ U₂
      · simp [h1, h2]
      · by_cases h3 : k ∈ U₃ <;> simp [h1, h2, h3]

/-- Associativity of subsystem tensor products across two bipartitions `{A, B}` and `{C, D}`
of `Finset.univ`, splitting into `U₁ = A ∩ C`, `U₂ = A ∩ D`, `U₃ = B ∩ C`, and `U₄ = B ∩ D`. -/
theorem ketTensor_assoc_four {r : ℕ} {A B C D : Finset (Fin r)}
    (hAB : Disjoint A B) (hcovAB : A ∪ B = Finset.univ)
    (hCD : Disjoint C D) (hcovCD : C ∪ D = Finset.univ)
    (ψ₁ : SubQubitSpace (A ∩ C)) (ψ₂ : SubQubitSpace (A ∩ D))
    (ψ₃ : SubQubitSpace (B ∩ C)) (ψ₄ : SubQubitSpace (B ∩ D)) :
    ketTensorUniv hAB hcovAB
      (ketTensorUnion (hCD.mono Finset.inter_subset_right Finset.inter_subset_right)
        (by rw [← Finset.inter_union_distrib_left, hcovCD, Finset.inter_univ]) ψ₁ ψ₂)
      (ketTensorUnion (hCD.mono Finset.inter_subset_right Finset.inter_subset_right)
        (by rw [← Finset.inter_union_distrib_left, hcovCD, Finset.inter_univ]) ψ₃ ψ₄) =
    ketTensorUniv hCD hcovCD
      (ketTensorUnion (hAB.mono Finset.inter_subset_left Finset.inter_subset_left)
        (by rw [← Finset.union_inter_distrib_right, hcovAB, Finset.univ_inter]) ψ₁ ψ₃)
      (ketTensorUnion (hAB.mono Finset.inter_subset_left Finset.inter_subset_left)
        (by rw [← Finset.union_inter_distrib_right, hcovAB, Finset.univ_inter]) ψ₂ ψ₄) := by
  ext x
  simp only [ketTensorUniv_apply, ketTensorUnion_apply]
  ring

end SubsystemSpaces

/-! ### Section 2: Multivariate Polynomial Representations of Quantum States -/

section PolynomialRepresentations

/-- Linear map sending a subsystem state $\psi \in \mathrm{SubQubitSpace}(S)$ to the homogeneous
degree-1 multivariate polynomial $\sum_{s : S \to \mathrm{Bool}} \psi(s) X_s$. -/
noncomputable def polyState₁ {r : ℕ} (S : Finset (Fin r)) :
    SubQubitSpace S →ₗ[ℂ] MvPolynomial (S → Bool) ℂ where
  toFun ψ := ∑ s : S → Bool, MvPolynomial.C (ψ.ofLp s) * MvPolynomial.X s
  map_add' ψ φ := by simp only [PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.mul_sum,
      MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- Definitional expansion of `polyState₁`. -/
lemma polyState₁_apply {r : ℕ} (S : Finset (Fin r)) (ψ : SubQubitSpace S) :
    polyState₁ S ψ = ∑ s : S → Bool, MvPolynomial.C (ψ.ofLp s) * MvPolynomial.X s :=
  rfl

/-- `polyState₁ S` maps computational basis kets `subKet S s` to `MvPolynomial.X s`. -/
lemma polyState₁_subKet {r : ℕ} (S : Finset (Fin r)) (s : S → Bool) :
    polyState₁ S (subKet S s) = MvPolynomial.X s := by
  rw [polyState₁_apply]
  refine (Finset.sum_eq_single s (fun t _ ht ↦ ?_)
    (fun hs ↦ absurd (Finset.mem_univ s) hs)).trans ?_
  · simp [subKet_apply, ht]
  · simp [subKet_apply]

/-- Extracting the coefficient of `X s` in `polyState₁ S ψ` recovers the coordinate `ψ.ofLp s`. -/
lemma coeff_X_polyState₁ {r : ℕ} (S : Finset (Fin r)) (ψ : SubQubitSpace S) (s : S → Bool) :
    (polyState₁ S ψ).coeff (Finsupp.single s 1) = ψ.ofLp s := by
  classical
  rw [polyState₁_apply, MvPolynomial.coeff_sum]
  refine (Finset.sum_eq_single s (fun t _ ht ↦ ?_)
    (fun hs ↦ absurd (Finset.mem_univ s) hs)).trans ?_
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases h : Finsupp.single t 1 = Finsupp.single s 1
    · exact absurd (Finsupp.single_left_inj one_ne_zero |>.mp h) ht
    · simp [h]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]

/-- The degree-1 polynomial representation `polyState₁ S` is injective. -/
theorem polyState₁_injective {r : ℕ} (S : Finset (Fin r)) :
    Function.Injective (polyState₁ S) := by
  intro ψ φ h; ext s
  rw [← coeff_X_polyState₁ S ψ s, ← coeff_X_polyState₁ S φ s, h]

/-- Linear map encoding a subsystem state $\psi_S$ on $S = U_1 \cup U_2$ into a bilinear
polynomial over disjoint variable sets `(U₁ → Bool) ⊕ (U₂ → Bool)`. -/
noncomputable def subPolyState₂ {r : ℕ} {U₁ U₂ S : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (hun : U₁ ∪ U₂ = S) :
    SubQubitSpace S →ₗ[ℂ] MvPolynomial ((U₁ → Bool) ⊕ (U₂ → Bool)) ℂ where
  toFun ψ := ∑ s : U₁ → Bool, ∑ t : U₂ → Bool,
    MvPolynomial.C (ψ.ofLp (unionBitstringEquiv h12 hun (s, t))) *
      MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr t)
  map_add' ψ φ := by simp only [PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.mul_sum,
      MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- Definitional expansion of `subPolyState₂`. -/
lemma subPolyState₂_apply {r : ℕ} {U₁ U₂ S : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (hun : U₁ ∪ U₂ = S) (ψ : SubQubitSpace S) :
    subPolyState₂ h12 hun ψ = ∑ s : U₁ → Bool, ∑ t : U₂ → Bool,
      MvPolynomial.C (ψ.ofLp (unionBitstringEquiv h12 hun (s, t))) *
        MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr t) :=
  rfl

/-- Linear map encoding an $r$-qubit state $\psi$ into a bilinear polynomial over disjoint variable
sets `(A → Bool) ⊕ (B → Bool)` associated with a bipartition `{A, B}` of `Finset.univ`. -/
noncomputable def polyState₂ {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] MvPolynomial ((A → Bool) ⊕ (B → Bool)) ℂ where
  toFun ψ := ∑ s : A → Bool, ∑ t : B → Bool,
    MvPolynomial.C (ψ.ofLp (bipartitionEquiv hAB hcov (s, t))) *
      MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr t)
  map_add' ψ φ := by simp only [PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.mul_sum,
      MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- Definitional expansion of `polyState₂`. -/
lemma polyState₂_apply {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (ψ : QuantumInformation.QubitSpace r) :
    polyState₂ hAB hcov ψ = ∑ s : A → Bool, ∑ t : B → Bool,
      MvPolynomial.C (ψ.ofLp (bipartitionEquiv hAB hcov (s, t))) *
        MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr t) :=
  rfl

/-- Product-state factorization for `polyState₂`: the polynomial of `ketTensorUniv hAB hcov u v`
factors as the product of the renamed `polyState₁` polynomials of `u` and `v`. -/
theorem polyState₂_ketTensorUniv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (u : SubQubitSpace A) (v : SubQubitSpace B) :
    polyState₂ hAB hcov (ketTensorUniv hAB hcov u v) =
      MvPolynomial.rename Sum.inl (polyState₁ A u) *
        MvPolynomial.rename Sum.inr (polyState₁ B v) := by
  rw [polyState₂_apply, polyState₁_apply, polyState₁_apply, map_sum, map_sum]
  simp only [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ketTensorUniv_apply]
  have hs : (fun i : A ↦ bipartitionEquiv hAB hcov (s, t) i.1) = s := by
    ext i; exact bipartitionEquiv_apply_left hAB hcov s t i
  have ht : (fun j : B ↦ bipartitionEquiv hAB hcov (s, t) j.1) = t := by
    ext j; exact bipartitionEquiv_apply_right hAB hcov s t j
  rw [hs, ht, map_mul]
  ring

private lemma coeff_X_inl_mul_X_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s s' : α) (t t' : β) :
    (MvPolynomial.X (Sum.inl s') * MvPolynomial.X (Sum.inr t') :
        MvPolynomial (α ⊕ β) ℂ).coeff
      (Finsupp.single (Sum.inl s) 1 + Finsupp.single (Sum.inr t) 1) =
      if s' = s ∧ t' = t then 1 else 0 := by
  change (MvPolynomial.monomial (Finsupp.single (Sum.inl s') 1) (1 : ℂ) *
    MvPolynomial.monomial (Finsupp.single (Sum.inr t') 1) 1).coeff _ = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  have hiff :
      Finsupp.single (Sum.inl s') 1 + Finsupp.single (Sum.inr t') 1 =
        Finsupp.single (Sum.inl s) 1 + Finsupp.single (Sum.inr t) 1 ↔
      s' = s ∧ t' = t := by
    constructor
    · intro h
      have h1 := DFunLike.congr_fun h (Sum.inl s')
      have h2 := DFunLike.congr_fun h (Sum.inr t')
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1 h2
      refine ⟨?_, ?_⟩
      · by_contra hs
        have h0 : (Finsupp.single (Sum.inl s) 1 : (α ⊕ β) →₀ ℕ) (Sum.inl s') = 0 :=
          Finsupp.single_eq_of_ne (fun h ↦ hs (Sum.inl.inj h))
        simp [h0] at h1
      · by_contra ht
        have h0 : (Finsupp.single (Sum.inr t) 1 : (α ⊕ β) →₀ ℕ) (Sum.inr t') = 0 :=
          Finsupp.single_eq_of_ne (fun h ↦ ht (Sum.inr.inj h))
        simp [h0] at h2
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h1 :
      Finsupp.single (Sum.inl s') 1 + Finsupp.single (Sum.inr t') 1 =
        Finsupp.single (Sum.inl s) 1 + Finsupp.single (Sum.inr t) 1
  · have h2 := hiff.mp h1; simp [h2]
  · have h2 : ¬ (s' = s ∧ t' = t) := fun h ↦ h1 (hiff.mpr h)
    simp [h1, h2]

/-- The bipartite polynomial representation `polyState₂ hAB hcov` is injective. -/
theorem polyState₂_injective {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) :
    Function.Injective (polyState₂ hAB hcov) := by
  classical
  intro ψ φ h
  have hcoeff : ∀ (s : A → Bool) (t : B → Bool),
      ψ.ofLp (bipartitionEquiv hAB hcov (s, t)) =
        φ.ofLp (bipartitionEquiv hAB hcov (s, t)) := by
    intro s t
    have heq := congrArg
      (fun p : MvPolynomial ((A → Bool) ⊕ (B → Bool)) ℂ ↦
        p.coeff (Finsupp.single (Sum.inl s) 1 + Finsupp.single (Sum.inr t) 1)) h
    simp only [polyState₂_apply, MvPolynomial.coeff_sum, mul_assoc,
      MvPolynomial.coeff_C_mul, coeff_X_inl_mul_X_inr] at heq
    simpa [ite_and] using heq
  ext x
  have hx := hcoeff ((bipartitionEquiv hAB hcov).symm x).1 ((bipartitionEquiv hAB hcov).symm x).2
  rwa [Prod.mk.eta, Equiv.apply_symm_apply] at hx

/-- Linear map encoding an $r$-qubit state $\psi$ into a degree-4 multilinear polynomial over four
disjoint variable sets associated with a four-part partition `(U₁, U₂, U₃, U₄)` of `Finset.univ`. -/
noncomputable def polyState₄ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ) :
    QuantumInformation.QubitSpace r →ₗ[ℂ]
      MvPolynomial ((U₁ → Bool) ⊕ (U₂ → Bool) ⊕ (U₃ → Bool) ⊕ (U₄ → Bool)) ℂ where
  toFun ψ := ∑ s : U₁ → Bool, ∑ t : U₂ → Bool, ∑ u : U₃ → Bool, ∑ v : U₄ → Bool,
    MvPolynomial.C (ψ.ofLp (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v))) *
      MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
  map_add' ψ φ := by simp only [PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.mul_sum,
      MvPolynomial.smul_eq_C_mul, mul_assoc]

/-- Definitional expansion of `polyState₄`. -/
lemma polyState₄_apply {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ) (ψ : QuantumInformation.QubitSpace r) :
    polyState₄ h12 h13 h14 h23 h24 h34 hcov ψ =
      ∑ s : U₁ → Bool, ∑ t : U₂ → Bool, ∑ u : U₃ → Bool, ∑ v : U₄ → Bool,
        MvPolynomial.C (ψ.ofLp (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v))) *
          MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t)) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v))) :=
  rfl

/-- Variable embedding from `V₁ ⊕ V₂` into `V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄`. -/
def embedVar₁₂ {V₁ V₂ V₃ V₄ : Type*} : V₁ ⊕ V₂ → V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄ :=
  Sum.elim Sum.inl (fun t ↦ Sum.inr (Sum.inl t))

/-- Variable embedding from `V₃ ⊕ V₄` into `V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄`. -/
def embedVar₃₄ {V₁ V₂ V₃ V₄ : Type*} : V₃ ⊕ V₄ → V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄ :=
  Sum.elim (fun u ↦ Sum.inr (Sum.inr (Sum.inl u))) (fun v ↦ Sum.inr (Sum.inr (Sum.inr v)))

/-- Variable embedding from `V₁ ⊕ V₃` into `V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄`. -/
def embedVar₁₃ {V₁ V₂ V₃ V₄ : Type*} : V₁ ⊕ V₃ → V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄ :=
  Sum.elim Sum.inl (fun u ↦ Sum.inr (Sum.inr (Sum.inl u)))

/-- Variable embedding from `V₂ ⊕ V₄` into `V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄`. -/
def embedVar₂₄ {V₁ V₂ V₃ V₄ : Type*} : V₂ ⊕ V₄ → V₁ ⊕ V₂ ⊕ V₃ ⊕ V₄ :=
  Sum.elim (fun t ↦ Sum.inr (Sum.inl t)) (fun v ↦ Sum.inr (Sum.inr (Sum.inr v)))

private lemma fourPartEquiv_eval_mem_U₁ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool) (i : U₁) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) i.1 = s i := by
  simp [fourPartEquiv, i.2]

private lemma fourPartEquiv_eval_mem_U₂ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool) (j : U₂) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) j.1 = t j := by
  simp [fourPartEquiv, Finset.disjoint_right.mp h12 j.2, j.2]

private lemma fourPartEquiv_eval_mem_U₃ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool) (k : U₃) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) k.1 = u k := by
  simp [fourPartEquiv, Finset.disjoint_right.mp h13 k.2, Finset.disjoint_right.mp h23 k.2, k.2]

private lemma fourPartEquiv_eval_mem_U₄ {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool) (l : U₄) :
    fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) l.1 = v l := by
  simp [fourPartEquiv, Finset.disjoint_right.mp h14 l.2,
    Finset.disjoint_right.mp h24 l.2, Finset.disjoint_right.mp h34 l.2]

/-- Factorization of `polyState₄` across the `{A, B}` bipartition (`A = U₁ ∪ U₂`, `B = U₃ ∪ U₄`)
into a `(U₁, U₂)`-polynomial times a `(U₃, U₄)`-polynomial. -/
theorem polyState₄_ketTensorUniv_AB {r : ℕ} {U₁ U₂ U₃ U₄ A B : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (hAB : Disjoint A B) (hcovAB : A ∪ B = Finset.univ)
    (hunA : U₁ ∪ U₂ = A) (hunB : U₃ ∪ U₄ = B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    polyState₄ h12 h13 h14 h23 h24 h34 hcov (ketTensorUniv hAB hcovAB ψA ψB) =
      MvPolynomial.rename embedVar₁₂ (subPolyState₂ h12 hunA ψA) *
        MvPolynomial.rename embedVar₃₄ (subPolyState₂ h34 hunB ψB) := by
  rw [polyState₄_apply, subPolyState₂_apply, subPolyState₂_apply, map_sum, map_sum]
  simp only [map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, embedVar₁₂,
    embedVar₃₄, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ketTensorUniv_apply]
  have hAeq :
      (fun i : A ↦ fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) i.1) =
        unionBitstringEquiv h12 hunA (s, t) := by
    ext i
    rcases Finset.mem_union.mp (by rw [hunA]; exact i.2) with hi1 | hi2
    · exact (fourPartEquiv_eval_mem_U₁ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨i.1, hi1⟩).trans
        (unionBitstringEquiv_apply_left h12 hunA s t ⟨i.1, hi1⟩).symm
    · exact (fourPartEquiv_eval_mem_U₂ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨i.1, hi2⟩).trans
        (unionBitstringEquiv_apply_right h12 hunA s t ⟨i.1, hi2⟩).symm
  have hBeq :
      (fun j : B ↦ fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) j.1) =
        unionBitstringEquiv h34 hunB (u, v) := by
    ext j
    rcases Finset.mem_union.mp (by rw [hunB]; exact j.2) with hj3 | hj4
    · exact (fourPartEquiv_eval_mem_U₃ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨j.1, hj3⟩).trans
        (unionBitstringEquiv_apply_left h34 hunB u v ⟨j.1, hj3⟩).symm
    · exact (fourPartEquiv_eval_mem_U₄ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨j.1, hj4⟩).trans
        (unionBitstringEquiv_apply_right h34 hunB u v ⟨j.1, hj4⟩).symm
  rw [hAeq, hBeq, map_mul]
  ring

/-- Factorization of `polyState₄` across the `{C, D}` bipartition (`C = U₁ ∪ U₃`, `D = U₂ ∪ U₄`)
into a `(U₁, U₃)`-polynomial times a `(U₂, U₄)`-polynomial. -/
theorem polyState₄_ketTensorUniv_CD {r : ℕ} {U₁ U₂ U₃ U₄ C D : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ)
    (hCD : Disjoint C D) (hcovCD : C ∪ D = Finset.univ)
    (hunC : U₁ ∪ U₃ = C) (hunD : U₂ ∪ U₄ = D)
    (ψC : SubQubitSpace C) (ψD : SubQubitSpace D) :
    polyState₄ h12 h13 h14 h23 h24 h34 hcov (ketTensorUniv hCD hcovCD ψC ψD) =
      MvPolynomial.rename embedVar₁₃ (subPolyState₂ h13 hunC ψC) *
        MvPolynomial.rename embedVar₂₄ (subPolyState₂ h24 hunD ψD) := by
  rw [polyState₄_apply, subPolyState₂_apply, subPolyState₂_apply, map_sum, map_sum]
  simp only [map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, embedVar₁₃,
    embedVar₂₄, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ketTensorUniv_apply]
  have hCeq :
      (fun i : C ↦ fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) i.1) =
        unionBitstringEquiv h13 hunC (s, u) := by
    ext i
    rcases Finset.mem_union.mp (by rw [hunC]; exact i.2) with hi1 | hi3
    · exact (fourPartEquiv_eval_mem_U₁ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨i.1, hi1⟩).trans
        (unionBitstringEquiv_apply_left h13 hunC s u ⟨i.1, hi1⟩).symm
    · exact (fourPartEquiv_eval_mem_U₃ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨i.1, hi3⟩).trans
        (unionBitstringEquiv_apply_right h13 hunC s u ⟨i.1, hi3⟩).symm
  have hDeq :
      (fun j : D ↦ fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v) j.1) =
        unionBitstringEquiv h24 hunD (t, v) := by
    ext j
    rcases Finset.mem_union.mp (by rw [hunD]; exact j.2) with hj2 | hj4
    · exact (fourPartEquiv_eval_mem_U₂ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨j.1, hj2⟩).trans
        (unionBitstringEquiv_apply_left h24 hunD t v ⟨j.1, hj2⟩).symm
    · exact (fourPartEquiv_eval_mem_U₄ h12 h13 h14 h23 h24 h34 hcov s t u v ⟨j.1, hj4⟩).trans
        (unionBitstringEquiv_apply_right h24 hunD t v ⟨j.1, hj4⟩).symm
  rw [hCeq, hDeq, map_mul]
  ring

private noncomputable def mono₄ {α β γ δ : Type*} (s : α) (t : β) (u : γ) (v : δ) :
    (α ⊕ β ⊕ γ ⊕ δ) →₀ ℕ :=
  Finsupp.single (Sum.inl s) 1 + Finsupp.single (Sum.inr (Sum.inl t)) 1 +
    Finsupp.single (Sum.inr (Sum.inr (Sum.inl u))) 1 +
    Finsupp.single (Sum.inr (Sum.inr (Sum.inr v))) 1

private lemma mono₄_inj {α β γ δ : Type*} {s s' : α} {t t' : β} {u u' : γ} {v v' : δ} :
    mono₄ s t u v = mono₄ s' t' u' v' ↔ s = s' ∧ t = t' ∧ u = u' ∧ v = v' := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (Sum.inl s)
    have h2 := DFunLike.congr_fun h (Sum.inr (Sum.inl t))
    have h3 := DFunLike.congr_fun h (Sum.inr (Sum.inr (Sum.inl u)))
    have h4 := DFunLike.congr_fun h (Sum.inr (Sum.inr (Sum.inr v)))
    simp only [mono₄, Finsupp.add_apply, Finsupp.single_eq_same] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hs
      have h0 : (Finsupp.single (Sum.inl s') 1 : (α ⊕ β ⊕ γ ⊕ δ) →₀ ℕ) (Sum.inl s) = 0 :=
        Finsupp.single_eq_of_ne (fun h ↦ hs (Sum.inl.inj h))
      simp [h0] at h1
    · by_contra ht
      have h0 : (Finsupp.single (Sum.inr (Sum.inl t')) 1 : (α ⊕ β ⊕ γ ⊕ δ) →₀ ℕ)
          (Sum.inr (Sum.inl t)) = 0 :=
        Finsupp.single_eq_of_ne (fun h ↦ ht (Sum.inl.inj (Sum.inr.inj h)))
      simp [h0] at h2
    · by_contra hu
      have h0 : (Finsupp.single (Sum.inr (Sum.inr (Sum.inl u'))) 1 : (α ⊕ β ⊕ γ ⊕ δ) →₀ ℕ)
          (Sum.inr (Sum.inr (Sum.inl u))) = 0 :=
        Finsupp.single_eq_of_ne (fun h ↦ hu (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
      simp [h0] at h3
    · by_contra hv
      have h0 : (Finsupp.single (Sum.inr (Sum.inr (Sum.inr v'))) 1 : (α ⊕ β ⊕ γ ⊕ δ) →₀ ℕ)
          (Sum.inr (Sum.inr (Sum.inr v))) = 0 :=
        Finsupp.single_eq_of_ne (fun h ↦ hv (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
      simp [h0] at h4
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma coeff_mono₄ {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (s s' : α) (t t' : β) (u u' : γ) (v v' : δ) :
    ((MvPolynomial.X (Sum.inl s') * MvPolynomial.X (Sum.inr (Sum.inl t')) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u'))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v')))) :
          MvPolynomial (α ⊕ β ⊕ γ ⊕ δ) ℂ).coeff (mono₄ s t u v) =
      if s' = s ∧ t' = t ∧ u' = u ∧ v' = v then 1 else 0 := by
  change (MvPolynomial.monomial (Finsupp.single (Sum.inl s') 1) (1 : ℂ) *
    MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inl t')) 1) 1 *
    MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inr (Sum.inl u'))) 1) 1 *
    MvPolynomial.monomial (Finsupp.single (Sum.inr (Sum.inr (Sum.inr v'))) 1) 1).coeff
      (mono₄ s t u v) = _
  rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul, one_mul, MvPolynomial.coeff_monomial]
  change (if mono₄ s' t' u' v' = mono₄ s t u v then (1 : ℂ) else 0) = _
  by_cases h1 : mono₄ s' t' u' v' = mono₄ s t u v
  · have h2 := mono₄_inj.mp h1; simp [h2]
  · have h2 : ¬ (s' = s ∧ t' = t ∧ u' = u ∧ v' = v) := fun h ↦ h1 (mono₄_inj.mpr h)
    simp [h1, h2]

/-- The four-part polynomial representation `polyState₄` is injective. -/
theorem polyState₄_injective {r : ℕ} {U₁ U₂ U₃ U₄ : Finset (Fin r)}
    (h12 : Disjoint U₁ U₂) (h13 : Disjoint U₁ U₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint U₂ U₃) (h24 : Disjoint U₂ U₄) (h34 : Disjoint U₃ U₄)
    (hcov : U₁ ∪ U₂ ∪ U₃ ∪ U₄ = Finset.univ) :
    Function.Injective (polyState₄ h12 h13 h14 h23 h24 h34 hcov) := by
  classical
  intro ψ φ h
  have hcoeff : ∀ (s : U₁ → Bool) (t : U₂ → Bool) (u : U₃ → Bool) (v : U₄ → Bool),
      ψ.ofLp (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v)) =
        φ.ofLp (fourPartEquiv h12 h13 h14 h23 h24 h34 hcov (s, t, u, v)) := by
    intro s t u v
    have heq := congrArg
      (fun p : MvPolynomial ((U₁ → Bool) ⊕ (U₂ → Bool) ⊕ (U₃ → Bool) ⊕ (U₄ → Bool)) ℂ ↦
        p.coeff (mono₄ s t u v)) h
    simp only [polyState₄_apply, MvPolynomial.coeff_sum, mul_assoc,
      MvPolynomial.coeff_C_mul] at heq
    have hassoc : ∀ (s' : U₁ → Bool) (t' : U₂ → Bool) (u' : U₃ → Bool) (v' : U₄ → Bool),
        (MvPolynomial.X (Sum.inl s') *
          (MvPolynomial.X (Sum.inr (Sum.inl t')) *
            (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u'))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v'))))) :
          MvPolynomial ((U₁ → Bool) ⊕ (U₂ → Bool) ⊕ (U₃ → Bool) ⊕ (U₄ → Bool)) ℂ) =
        MvPolynomial.X (Sum.inl s') * MvPolynomial.X (Sum.inr (Sum.inl t')) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u'))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v'))) := by
      intros; ring
    simp_rw [hassoc, coeff_mono₄] at heq
    simpa [ite_and] using heq
  ext x
  have hx := hcoeff
    ((fourPartEquiv h12 h13 h14 h23 h24 h34 hcov).symm x).1
    ((fourPartEquiv h12 h13 h14 h23 h24 h34 hcov).symm x).2.1
    ((fourPartEquiv h12 h13 h14 h23 h24 h34 hcov).symm x).2.2.1
    ((fourPartEquiv h12 h13 h14 h23 h24 h34 hcov).symm x).2.2.2
  simpa using hx

end PolynomialRepresentations

/-! ### Section 3: Controlled-Phase and C-SIGN Gates -/

section ControlledPhaseAndCZ

/-- Controlled-phase gate on a qubit subset $S \subseteq \mathrm{Fin}\,r$ with phase factor
$\eta \in \mathbb{C}$, multiplying $|x\rangle$ by $\eta$ when $x_j = \mathrm{true}$ for all
$j \in S$, and acting as the identity otherwise. -/
def cPhaseGate {r : ℕ} (η : ℂ) (S : Finset (Fin r)) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (if ∀ j ∈ S, x j = true then η else 1) * ψ.ofLp x)
  map_add' ψ φ := by ext x; simp [mul_add]
  map_smul' c ψ := by ext x; simp [mul_left_comm]

/-- Subsystem controlled-phase gate acting on `SubQubitSpace A` for a subset `S : Finset A`. -/
def subCPhaseGate {r : ℕ} {A : Finset (Fin r)} (η : ℂ) (S : Finset A) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace A where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (if ∀ j ∈ S, x j = true then η else 1) * ψ.ofLp x)
  map_add' ψ φ := by ext x; simp [mul_add]
  map_smul' c ψ := by ext x; simp [mul_left_comm]

/-- Multi-qubit C-SIGN gate $\mathrm{C}_S Z = \mathrm{cPhaseGate}(-1, S)$ flipping the sign of
computational basis states that equal $1$ on all qubits in $S$. -/
def czGate {r : ℕ} (S : Finset (Fin r)) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r :=
  cPhaseGate (-1) S

/-- Coordinate evaluation of `cPhaseGate`. -/
@[simp, grind =] lemma cPhaseGate_apply {r : ℕ} (η : ℂ) (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) (x : Fin r → Bool) :
    (cPhaseGate η S ψ).ofLp x = (if ∀ j ∈ S, x j = true then η else 1) * ψ.ofLp x := rfl

/-- Coordinate evaluation of `subCPhaseGate`. -/
@[simp, grind =] lemma subCPhaseGate_apply {r : ℕ} {A : Finset (Fin r)} (η : ℂ) (S : Finset A)
    (ψ : SubQubitSpace A) (x : A → Bool) :
    (subCPhaseGate η S ψ).ofLp x = (if ∀ j ∈ S, x j = true then η else 1) * ψ.ofLp x := rfl

/-- Coordinate evaluation of `czGate`. -/
@[simp, grind =] lemma czGate_apply {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) (x : Fin r → Bool) :
    (czGate S ψ).ofLp x = (if ∀ j ∈ S, x j = true then (-1 : ℂ) else 1) * ψ.ofLp x := rfl

/-- Action of `cPhaseGate η S` on a computational basis ket $|x\rangle$. -/
lemma cPhaseGate_ket {r : ℕ} (η : ℂ) (S : Finset (Fin r)) (x : Fin r → Bool) :
    cPhaseGate η S (QuantumInformation.ket x) =
      (if ∀ j ∈ S, x j = true then η else 1) • QuantumInformation.ket x := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp only [cPhaseGate_apply, QuantumInformation.ket_apply, ↓reduceIte, mul_one,
      PiLp.smul_apply, smul_eq_mul]
  · simp [hy]; split_ifs <;> simp [hy]

/-- Action of `czGate S` on a computational basis ket $|x\rangle$. -/
lemma czGate_ket {r : ℕ} (S : Finset (Fin r)) (x : Fin r → Bool) :
    czGate S (QuantumInformation.ket x) =
      (if ∀ j ∈ S, x j = true then (-1 : ℂ) else 1) • QuantumInformation.ket x :=
  cPhaseGate_ket (-1) S x

/-- Empty-control convention: `czGate ∅ = -LinearMap.id`. -/
@[simp] lemma czGate_empty {r : ℕ} : (czGate (∅ : Finset (Fin r))) = -LinearMap.id := by
  ext ψ x; simp [czGate]

/-- Every unit-modulus controlled-phase gate preserves the $\ell^2$ norm. -/
lemma norm_cPhaseGate {r : ℕ} {η : ℂ} (hη : ‖η‖ = 1) (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) : ‖cPhaseGate η S ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [cPhaseGate_apply, norm_mul]; split_ifs <;> simp [hη]

/-- Every C-SIGN gate preserves the $\ell^2$ norm. -/
@[simp] lemma norm_czGate {r : ℕ} (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) :
    ‖czGate S ψ‖ = ‖ψ‖ := norm_cPhaseGate (by simp) S ψ

/-- Controlled-phase gates pairwise commute across arbitrary phase parameters and qubit subsets. -/
lemma cPhaseGate_comm {r : ℕ} (η₁ η₂ : ℂ) (S₁ S₂ : Finset (Fin r)) :
    cPhaseGate η₁ S₁ ∘ₗ cPhaseGate η₂ S₂ = cPhaseGate η₂ S₂ ∘ₗ cPhaseGate η₁ S₁ := by
  ext ψ x; simp only [LinearMap.comp_apply, cPhaseGate_apply]; split_ifs <;> ring

/-- Pointwise commutativity of controlled-phase gates on state vectors. -/
lemma cPhaseGate_apply_comm {r : ℕ} (η₁ η₂ : ℂ) (S₁ S₂ : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    cPhaseGate η₁ S₁ (cPhaseGate η₂ S₂ ψ) = cPhaseGate η₂ S₂ (cPhaseGate η₁ S₁ ψ) :=
  DFunLike.congr_fun (cPhaseGate_comm η₁ η₂ S₁ S₂) ψ

/-- Every C-SIGN gate is an involution: $\mathrm{C}_S Z \circ \mathrm{C}_S Z = \mathrm{id}$. -/
@[simp] lemma czGate_comp_self {r : ℕ} (S : Finset (Fin r)) :
    czGate S ∘ₗ czGate S = LinearMap.id := by
  ext ψ x
  simp only [LinearMap.comp_apply, czGate, cPhaseGate_apply, LinearMap.id_apply, ← mul_assoc]
  split_ifs <;> simp

/-- Applying `czGate S` twice returns the original state. -/
@[simp] lemma czGate_apply_czGate {r : ℕ} (S : Finset (Fin r))
    (ψ : QuantumInformation.QubitSpace r) :
    czGate S (czGate S ψ) = ψ :=
  DFunLike.congr_fun (czGate_comp_self S) ψ

/-- Monotonicity of controlled-phase gate simplification: if $\eta \ne 1$, $A \subseteq B$,
$B \subseteq S$, and `cPhaseGate η S ψ = cPhaseGate η A ψ`, then
`cPhaseGate η S ψ = cPhaseGate η B ψ`. -/
lemma cPhaseGate_eq_cPhaseGate_of_subset {r : ℕ} {η : ℂ} (hη : η ≠ 1)
    {A B S : Finset (Fin r)} (hAB : A ⊆ B) (hBS : B ⊆ S)
    {ψ : QuantumInformation.QubitSpace r}
    (hSA : cPhaseGate η S ψ = cPhaseGate η A ψ) :
    cPhaseGate η S ψ = cPhaseGate η B ψ := by
  ext x
  simp only [cPhaseGate_apply]
  by_cases hS : ∀ j ∈ S, x j = true
  · have hB : ∀ j ∈ B, x j = true := fun j hj ↦ hS j (hBS hj)
    split_ifs
    rfl
  · by_cases hB : ∀ j ∈ B, x j = true
    · have hA : ∀ j ∈ A, x j = true := fun j hj ↦ hB j (hAB hj)
      have hx := congrArg (fun φ : QuantumInformation.QubitSpace r ↦ φ.ofLp x) hSA
      simp only [cPhaseGate_apply] at hx
      split_ifs at hx
      rw [one_mul] at hx
      have hsub : (η - 1) * ψ.ofLp x = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact hx.symm
      have hψx : ψ.ofLp x = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hη)
      split_ifs
      simp [hψx]
    · split_ifs
      rfl

/-- When $S \subseteq A$ for a bipartition `{A, B}`, `cPhaseGate η S` acts solely on the `A`
tensor factor via `subCPhaseGate`. -/
lemma cPhaseGate_ketTensorUniv_left {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (η : ℂ) {S : Finset (Fin r)} (hSA : S ⊆ A)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    cPhaseGate η S (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov (subCPhaseGate η (S.subtype (· ∈ A)) ψA) ψB := by
  ext x
  simp only [cPhaseGate_apply, ketTensorUniv_apply, subCPhaseGate_apply, Finset.mem_subtype]
  have hiff : (∀ j ∈ S, x j = true) ↔ ∀ j : A, j.1 ∈ S → x j.1 = true :=
    ⟨fun h j hj ↦ h j.1 hj, fun h j hj ↦ h ⟨j, hSA hj⟩ hj⟩
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

/-- When $S \subseteq B$ for a bipartition `{A, B}`, `cPhaseGate η S` acts solely on the `B`
tensor factor via `subCPhaseGate`. -/
lemma cPhaseGate_ketTensorUniv_right {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (η : ℂ) {S : Finset (Fin r)} (hSB : S ⊆ B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    cPhaseGate η S (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov ψA (subCPhaseGate η (S.subtype (· ∈ B)) ψB) := by
  ext x
  simp only [cPhaseGate_apply, ketTensorUniv_apply, subCPhaseGate_apply, Finset.mem_subtype]
  have hiff : (∀ j ∈ S, x j = true) ↔ ∀ j : B, j.1 ∈ S → x j.1 = true :=
    ⟨fun h j hj ↦ h j.1 hj, fun h j hj ↦ h ⟨j, hSB hj⟩ hj⟩
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

end ControlledPhaseAndCZ

/-! ### Section 4: Pure Parity Subspaces and Annihilation Lemma -/

section ParitySubspaces

/-- Hamming weight $\mathrm{wt}(x)$ of an $r$-bit string $x : \mathrm{Fin}\,r \to \mathrm{Bool}$. -/
def hammingWeight {r : ℕ} (x : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ x i = true)).card
lemma hammingWeight_def {r : ℕ} (x : Fin r → Bool) :
    hammingWeight x = (Finset.univ.filter (fun i ↦ x i = true)).card := rfl

/-- Boolean parity $\oplus x \in \mathrm{Bool}$ of an $r$-bit string
$x : \mathrm{Fin}\,r \to \mathrm{Bool}$. -/
def bitParity {r : ℕ} (x : Fin r → Bool) : Bool :=
  decide (hammingWeight x % 2 = 1)
lemma bitParity_def {r : ℕ} (x : Fin r → Bool) :
    bitParity x = decide (hammingWeight x % 2 = 1) := rfl

/-- Subsystem Hamming weight of a bitstring $x : S \to \mathrm{Bool}$. -/
def subHammingWeight {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ x i = true)).card
lemma subHammingWeight_def {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) :
    subHammingWeight S x = (Finset.univ.filter (fun i ↦ x i = true)).card := rfl

/-- Subsystem Boolean parity of a bitstring $x : S \to \mathrm{Bool}$. -/
def subBitParity {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) : Bool :=
  decide (subHammingWeight S x % 2 = 1)
lemma subBitParity_def {r : ℕ} (S : Finset (Fin r)) (x : S → Bool) :
    subBitParity S x = decide (subHammingWeight S x % 2 = 1) := rfl

/-- The all-zeros bitstring has even parity (`false`). -/
@[simp] lemma bitParity_zeros (r : ℕ) : bitParity (fun _ : Fin r ↦ false) = false := by
  simp [bitParity, hammingWeight]

/-- Prepending a bit `b` to an `m`-bit string XORs `b` into its parity. -/
@[simp]
lemma bitParity_cons {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    bitParity (Fin.cons b u) = xor b (bitParity u) := by
  let u' : Fin (m + 1) → Bool := Fin.cons b u
  have hcard : (Finset.univ.filter (fun i : Fin (m + 1) ↦ u' i = true)).card =
      (if b = true then 1 else 0) + (Finset.univ.filter (fun i : Fin m ↦ u i = true)).card := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp [u']
  simp only [bitParity, hammingWeight, show Fin.cons b u = u' from rfl, hcard]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i : Fin m ↦ u i = true)).card with
    h | h <;> cases b <;> simp [Nat.add_mod, h]

private lemma xor_decide_mod_two (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

/-- Flipping a single bit inverts the Boolean parity of a bitstring. -/
@[simp]
lemma bitParity_bitFlip {r : ℕ} (i : Fin r) (x : Fin r → Bool) :
    bitParity (QuantumInformation.bitFlip i x) = !(bitParity x) := by
  let S : Finset (Fin r) := Finset.univ.filter (fun j ↦ x j = true)
  let S' : Finset (Fin r) :=
    Finset.univ.filter (fun j ↦ QuantumInformation.bitFlip i x j = true)
  change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
  by_cases hi : x i = true
  · have hS' : S' = S.erase i := by
      ext j; by_cases hj : j = i
      · subst hj; simp [S, S', hi]
      · simp [S, S', QuantumInformation.bitFlip_ne x hj, hj]
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hiS⟩
    have hcard : S.card = S'.card + 1 := by
      rw [hS', Finset.card_erase_of_mem hiS, Nat.sub_add_cancel hpos]
    rw [hcard]
    rcases Nat.mod_two_eq_zero_or_one S'.card with h | h <;> simp [Nat.add_mod, h]
  · have hif : x i = false := Bool.eq_false_iff.mpr hi
    have hS' : S' = insert i S := by
      ext j; by_cases hj : j = i
      · subst hj; simp [S, S', hif]
      · simp [S, S', QuantumInformation.bitFlip_ne x hj, hj]
    have hiS : i ∉ S := by simp [S, hif]
    rw [hS', Finset.card_insert_of_notMem hiS]
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;> simp [Nat.add_mod, h]

/-- Parity of a concatenated bitstring `Fin.append x y` equals `xor (bitParity x) (bitParity y)`. -/
lemma bitParity_append {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    bitParity (Fin.append x y) = xor (bitParity x) (bitParity y) := by
  have hwt : hammingWeight (Fin.append x y) = hammingWeight x + hammingWeight y := by
    have hsum :
        (Finset.univ.filter (fun k : Fin (m + n) ↦ Fin.append x y k = true)).card =
          (Finset.univ.filter (fun k : Fin m ⊕ Fin n ↦
            Fin.append x y (finSumFinEquiv k) = true)).card := by
      refine Finset.card_bij (fun k _ ↦ finSumFinEquiv.symm k) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; simpa using hk
      · intro _ _ _ _ h; exact finSumFinEquiv.symm.injective h
      · intro k hk; refine ⟨finSumFinEquiv k, ?_, finSumFinEquiv.symm_apply_apply k⟩; simpa using hk
    rw [hammingWeight, hsum]
    have hdisj :
        Disjoint
          ((Finset.univ.filter (fun i : Fin m ↦ x i = true)).map Function.Embedding.inl)
          ((Finset.univ.filter (fun j : Fin n ↦ y j = true)).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨j, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hun :
        Finset.univ.filter (fun k : Fin m ⊕ Fin n ↦
          Fin.append x y (finSumFinEquiv k) = true) =
        ((Finset.univ.filter (fun i : Fin m ↦ x i = true)).map Function.Embedding.inl) ∪
          ((Finset.univ.filter (fun j : Fin n ↦ y j = true)).map Function.Embedding.inr) := by
      ext k; rcases k with i | j <;> simp [Fin.append_left, Fin.append_right]
    rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rfl
  rw [bitParity, bitParity, bitParity, hwt, xor_decide_mod_two]

/-- Parity of `bipartitionEquiv hAB hcov (s, t)` equals
`xor (subBitParity A s) (subBitParity B t)`. -/
lemma bitParity_bipartitionEquiv {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (s : A → Bool) (t : B → Bool) :
    bitParity (bipartitionEquiv hAB hcov (s, t)) =
      xor (subBitParity A s) (subBitParity B t) := by
  have hwt :
      hammingWeight (bipartitionEquiv hAB hcov (s, t)) =
        subHammingWeight A s + subHammingWeight B t := by
    let SA : Finset (Fin r) :=
      (Finset.univ.filter (fun i : A ↦ s i = true)).map ⟨Subtype.val, Subtype.val_injective⟩
    let SB : Finset (Fin r) :=
      (Finset.univ.filter (fun j : B ↦ t j = true)).map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      rintro k hkA hkB
      rcases Finset.mem_map.mp hkA with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hkB with ⟨j, _, hj⟩
      exact Finset.disjoint_left.mp hAB i.2 (by dsimp at hj; exact hj ▸ j.2)
    have hun :
        Finset.univ.filter (fun k : Fin r ↦ bipartitionEquiv hAB hcov (s, t) k = true) =
          SA ∪ SB := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coeFn_mk, SA, SB]
      constructor
      · intro hk
        by_cases hkA : k ∈ A
        · exact Or.inl ⟨⟨k, hkA⟩, by rwa [← bipartitionEquiv_apply_left hAB hcov s t ⟨k, hkA⟩], rfl⟩
        · have hkB : k ∈ B := (Finset.mem_union.mp (hcov ▸ Finset.mem_univ k)).resolve_left hkA
          refine Or.inr ⟨⟨k, hkB⟩, ?_, rfl⟩
          rwa [← bipartitionEquiv_apply_right hAB hcov s t ⟨k, hkB⟩]
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · rwa [bipartitionEquiv_apply_left]
        · rwa [bipartitionEquiv_apply_right]
    rw [hammingWeight, hun, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rfl
  rw [bitParity, subBitParity, subBitParity, hwt, xor_decide_mod_two]

/-- The pure parity subspace $\mathcal{P}_b \subseteq \mathrm{QubitSpace}(r)$ spanned by
computational basis states $|x\rangle$ with $\oplus x = b$. -/
def paritySubspace (r : ℕ) (b : Bool) : Submodule ℂ (QuantumInformation.QubitSpace r) :=
  Submodule.span ℂ {v | ∃ x : Fin r → Bool, bitParity x = b ∧ v = QuantumInformation.ket x}

/-- Subsystem pure parity subspace spanned by `subKet S x` with `subBitParity S x = b`. -/
def subParitySubspace {r : ℕ} (S : Finset (Fin r)) (b : Bool) :
    Submodule ℂ (SubQubitSpace S) :=
  Submodule.span ℂ {v | ∃ x : S → Bool, subBitParity S x = b ∧ v = subKet S x}

/-- A state $\psi \in \mathrm{QubitSpace}(r)$ belongs to `paritySubspace r b` if and only if all of
its computational basis amplitudes with parity $\ne b$ vanish. -/
theorem mem_paritySubspace_iff (r : ℕ) (b : Bool) (ψ : QuantumInformation.QubitSpace r) :
    ψ ∈ paritySubspace r b ↔ ∀ x : Fin r → Bool, bitParity x ≠ b → ψ.ofLp x = 0 := by
  constructor
  · intro hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro v ⟨y, hyb, rfl⟩ x hxb
      have hxy : x ≠ y := fun h ↦ hxb (h ▸ hyb)
      simp [hxy]
    · intro x _; simp
    · intro u v _ _ hu hv x hxb; simp [hu x hxb, hv x hxb]
    · intro c u _ hu x hxb; simp [hu x hxb]
  · intro hψ
    have hexp : ψ = ∑ x : Fin r → Bool, ψ.ofLp x • QuantumInformation.ket x := by
      ext y; simp
    rw [hexp]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    by_cases hx : bitParity x = b
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · rw [hψ x hx, zero_smul]; exact Submodule.zero_mem _

/-- Dimension of `paritySubspace r b`: for $r \ge 1$, $\dim \mathcal{P}_b = 2^{r-1}$. -/
theorem finrank_paritySubspace {r : ℕ} (hr : 1 ≤ r) (b : Bool) :
    Module.finrank ℂ (paritySubspace r b) = 2 ^ (r - 1) := by
  let ι := {x : Fin r → Bool // bitParity x = b}
  have hrange :
      {v : QuantumInformation.QubitSpace r |
        ∃ x : Fin r → Bool, bitParity x = b ∧ v = QuantumInformation.ket x} =
      Set.range (fun x : ι ↦ QuantumInformation.ket x.1) := by
    ext v; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hlin : LinearIndependent ℂ (fun x : ι ↦ QuantumInformation.ket x.1) :=
    ((QuantumInformation.orthonormal_ket r).comp Subtype.val
      Subtype.val_injective).linearIndependent
  have hfin : Module.finrank ℂ (paritySubspace r b) = Fintype.card ι := by
    rw [paritySubspace, hrange, finrank_span_eq_card hlin]
  rw [hfin]
  let i₀ : Fin r := ⟨0, hr⟩
  let eflip : ι ≃ {x : Fin r → Bool // bitParity x = !b} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨QuantumInformation.bitFlip i₀ x, by simp [hx]⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨QuantumInformation.bitFlip i₀ x, by simp [hx]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (QuantumInformation.bitFlip_bitFlip i₀ x)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (QuantumInformation.bitFlip_bitFlip i₀ x) }
  have hcard_eq : Fintype.card ι = Fintype.card {x : Fin r → Bool // bitParity x = !b} :=
    Fintype.card_congr eflip
  let esum : (Fin r → Bool) ≃ ι ⊕ {x : Fin r → Bool // bitParity x = !b} :=
    { toFun := fun x ↦
        if hx : bitParity x = b then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, by cases hb : bitParity x <;> cases b <;> simp_all⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by by_cases hx : bitParity x = b <;> simp [hx]
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hne : bitParity x ≠ b := by rw [hx]; cases b <;> simp
          simp [hne] }
  have htot : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
  have hadd : 2 ^ r = Fintype.card ι + Fintype.card ι := by
    rw [← htot, Fintype.card_congr esum, Fintype.card_sum, hcard_eq]
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp [pow_add, mul_comm]
  omega

/-- Tensor product of subsystem pure parity states lies in `paritySubspace r (xor bA bB)`. -/
theorem ketTensorUniv_mem_paritySubspace {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    {bA bB : Bool} {ψA : SubQubitSpace A} {ψB : SubQubitSpace B}
    (hA : ψA ∈ subParitySubspace A bA) (hB : ψB ∈ subParitySubspace B bB) :
    ketTensorUniv hAB hcov ψA ψB ∈ paritySubspace r (xor bA bB) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro vA ⟨s, rfl, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro vB ⟨t, rfl, rfl⟩
      rw [ketTensorUniv_subKet, ← bitParity_bipartitionEquiv hAB hcov s t]
      exact Submodule.subset_span ⟨bipartitionEquiv hAB hcov (s, t), rfl, rfl⟩
    · simp only [map_zero, Submodule.zero_mem]
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  · simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem]
  · intro u v _ _ hu hv; simp only [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hu

/-- Predicate asserting that $\psi \in \mathrm{QubitSpace}(r)$ is a normalized quantum state
with pure parity $b \in \mathrm{Bool}$. -/
def HasPureParity (r : ℕ) (b : Bool) (ψ : QuantumInformation.QubitSpace r) : Prop :=
  QuantumInformation.IsNormalizedState ψ ∧ ψ ∈ paritySubspace r b
/-- Definitional unfolding of `HasPureParity`. -/
@[simp, grind =] lemma hasPureParity_iff (r : ℕ) (b : Bool) (ψ : QuantumInformation.QubitSpace r) :
    HasPureParity r b ψ ↔ QuantumInformation.IsNormalizedState ψ ∧ ψ ∈ paritySubspace r b := Iff.rfl
/-- Predicate asserting that $\psi \in \mathrm{QubitSpace}(r)$ is a pure parity state for some
Boolean parity $b \in \mathrm{Bool}$. -/
def IsPureParityState (r : ℕ) (ψ : QuantumInformation.QubitSpace r) : Prop :=
  ∃ b : Bool, HasPureParity r b ψ
/-- Definitional unfolding of `IsPureParityState`. -/
@[simp, grind =] lemma isPureParityState_iff (r : ℕ) (ψ : QuantumInformation.QubitSpace r) :
    IsPureParityState r ψ ↔ ∃ b : Bool, HasPureParity r b ψ := Iff.rfl
private lemma iInf_fin_succ {α : Type*} [CompleteLattice α] {k : ℕ} (f : Fin (k + 1) → α) :
    (⨅ i : Fin (k + 1), f i) = f 0 ⊓ (⨅ i : Fin k, f i.succ) :=
  le_antisymm (le_inf (iInf_le f 0) (le_iInf fun i ↦ iInf_le f i.succ))
    (le_iInf fun i ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) i)
private lemma finrank_iInf_ker_ge {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∀ (k : ℕ) (f : Fin k → (V →ₗ[ℂ] ℂ)),
      (∀ i : Fin k, LinearMap.range (f i) = ⊤) →
      Module.finrank ℂ V ≤ Module.finrank ℂ (↥(⨅ i : Fin k, LinearMap.ker (f i))) + k
  | 0, f, _ => by
      have htop : (⨅ i : Fin 0, LinearMap.ker (f i)) = ⊤ :=
        eq_top_iff.mpr fun _ _ ↦ (Submodule.mem_iInf _).mpr fun i ↦ i.elim0
      rw [htop, finrank_top]; omega
  | k + 1, f, hf => by
      let Ztail : Submodule ℂ V := ⨅ i : Fin k, LinearMap.ker (f i.succ)
      have ih : Module.finrank ℂ V ≤ Module.finrank ℂ ↥Ztail + k :=
        finrank_iInf_ker_ge k (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
      have hiInf : (⨅ i : Fin (k + 1), LinearMap.ker (f i)) = LinearMap.ker (f 0) ⊓ Ztail :=
        iInf_fin_succ (fun i ↦ LinearMap.ker (f i))
      have hsub := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (f 0)) Ztail
      have hsup : Module.finrank ℂ (↥(LinearMap.ker (f 0) ⊔ Ztail)) ≤ Module.finrank ℂ V :=
        Submodule.finrank_le _
      have hrk : Module.finrank ℂ (LinearMap.range (f 0)) +
          Module.finrank ℂ (LinearMap.ker (f 0)) = Module.finrank ℂ V :=
        LinearMap.finrank_range_add_finrank_ker (f 0)
      rw [hf 0, finrank_top, Module.finrank_self] at hrk; rw [hiInf]
      change Module.finrank ℂ V ≤ Module.finrank ℂ (↥(LinearMap.ker (f 0) ⊓ Ztail)) + (k + 1)
      omega

/-- General linear version of the pure-parity annihilation lemma: for $r \ge 1$ and any
$k < 2^{r-1}$ linear operators $U_0, \dots, U_{k-1}$ on $\mathrm{QubitSpace}(r)$, there exists a
normalized pure parity state $\psi$ of parity $b$ such that
$\langle |1^r\rangle, U_i \psi \rangle = 0$ for all $i < k$. -/
theorem exists_pureParity_inner_allOnes_eq_zero_of_linear {r k : ℕ} (hr : 1 ≤ r)
    (hk : k < 2 ^ (r - 1))
    (U : Fin k → (QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r))
    (b : Bool) :
    ∃ ψ : QuantumInformation.QubitSpace r,
      HasPureParity r b ψ ∧
      ∀ i : Fin k, ⟪QuantumInformation.ket (fun _ ↦ true), U i ψ⟫_ℂ = 0 := by
  let e₁ : QuantumInformation.QubitSpace r := QuantumInformation.ket (fun _ ↦ true)
  let L : paritySubspace r b →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun v i ↦ ⟪e₁, U i v.1⟫_ℂ
      map_add' := fun u v ↦ by ext i; simp [map_add, inner_add_right]
      map_smul' := fun c v ↦ by ext i; simp [map_smul, inner_smul_right] }
  have hlt : Module.finrank ℂ (Fin k → ℂ) < Module.finrank ℂ (paritySubspace r b) := by
    rw [Module.finrank_fin_fun ℂ, finrank_paritySubspace hr b]; exact hk
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hrng : Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (Fin k → ℂ) :=
      Submodule.finrank_le _
    omega
  have hnt : Nontrivial (LinearMap.ker L) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker L)
  have hv_nz : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hv1_ne : v.1 ≠ 0 := fun h ↦ hv_nz (Subtype.ext h)
  refine ⟨(‖v.1‖⁻¹ : ℂ) • v.1, ⟨?_, ?_⟩, ?_⟩
  · rw [QuantumInformation.isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg v.1), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv1_ne)]
  · exact Submodule.smul_mem _ _ v.2
  · intro i
    have hLi : ⟪e₁, U i v.1⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hv_mem) i
    rw [map_smul, inner_smul_right, hLi, mul_zero]

/-- **Pure-Parity Annihilation Lemma**: for $r \ge 1$, any $k < 2^{r-1}$ unitary (norm-preserving)
operators $U_0, \dots, U_{k-1}$ on $\mathrm{QubitSpace}(r)$, and any parity $b \in \mathrm{Bool}$,
there exists a normalized pure parity state $\psi \in \mathcal{P}_b$ such that
$\langle |1^r\rangle, U_i \psi \rangle = 0$ for all $i < k$. -/
theorem exists_pureParity_inner_allOnes_eq_zero {r k : ℕ} (hr : 1 ≤ r)
    (hk : k < 2 ^ (r - 1))
    (U : Fin k → (QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r))
    (hU : ∀ i ψ, ‖U i ψ‖ = ‖ψ‖) (b : Bool) :
    ∃ ψ : QuantumInformation.QubitSpace r,
      HasPureParity r b ψ ∧
      ∀ i : Fin k, ⟪QuantumInformation.ket (fun _ ↦ true), U i ψ⟫_ℂ = 0 := by
  let e₁ : QuantumInformation.QubitSpace r := QuantumInformation.ket (fun _ ↦ true)
  let f : Fin k → (QuantumInformation.QubitSpace r →ₗ[ℂ] ℂ) :=
    fun i ↦ (innerSL ℂ e₁).toLinearMap ∘ₗ U i
  have hf_surj : ∀ i : Fin k, LinearMap.range (f i) = ⊤ := by
    intro i
    have hinj : Function.Injective (U i) := by
      rw [injective_iff_map_eq_zero]
      intro ψ hψ
      rw [← norm_eq_zero, ← hU i ψ, hψ, norm_zero]
    have hsurj : Function.Surjective (U i) := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨w, hw⟩ := hsurj e₁
    rw [eq_top_iff]
    rintro c _
    rw [LinearMap.mem_range]
    refine ⟨c • w, ?_⟩
    simp [f, map_smul, hw, e₁]
  let Z : Submodule ℂ (QuantumInformation.QubitSpace r) := ⨅ i : Fin k, LinearMap.ker (f i)
  have hZ : Module.finrank ℂ (QuantumInformation.QubitSpace r) ≤ Module.finrank ℂ ↥Z + k :=
    finrank_iInf_ker_ge k f hf_surj
  have hsub := Submodule.finrank_sup_add_finrank_inf_eq (paritySubspace r b) Z
  have hsup : Module.finrank ℂ ↥(paritySubspace r b ⊔ Z) ≤
      Module.finrank ℂ (QuantumInformation.QubitSpace r) := Submodule.finrank_le _
  have hd : Module.finrank ℂ (QuantumInformation.QubitSpace r) = 2 ^ r := by simp
  have hp : Module.finrank ℂ (paritySubspace r b) = 2 ^ (r - 1) := finrank_paritySubspace hr b
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
  have hpos : 0 < Module.finrank ℂ ↥(paritySubspace r b ⊓ Z) := by omega
  have hnt : Nontrivial ↥(paritySubspace r b ⊓ Z) := Module.finrank_pos_iff.mp hpos
  obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := exists_ne (0 : ↥(paritySubspace r b ⊓ Z))
  have hv_nz : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  rw [Submodule.mem_inf] at hv_mem
  refine ⟨(‖v‖⁻¹ : ℂ) • v, ⟨?_, Submodule.smul_mem _ _ hv_mem.1⟩, fun i ↦ ?_⟩
  · rw [QuantumInformation.isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_nz)]
  · have hfi : ⟪e₁, U i v⟫_ℂ = 0 := by
      simpa [f] using LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv_mem.2 i)
    rw [map_smul, inner_smul_right, hfi, mul_zero]

end ParitySubspaces

end Papers.arxiv_2504_06433
