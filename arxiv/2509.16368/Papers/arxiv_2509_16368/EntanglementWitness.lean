module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajir Al Zadjali, Farrukh Mukhamedov,
   "Unital Kadison-Schwarz Maps", arXiv:2509.16368 (v1), https://arxiv.org/abs/2509.16368, DOI:
   https://doi.org/10.1142/S1230161225500076. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16368.PauliBasis

import PaperLib.Analysis.OperatorSpace.Choi
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Entanglement Witnesses from Non-Completely Positive Kadison–Schwarz Maps

Formalization of the bipartite qubit algebra $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$, the
maximally entangled Bell projector $|\psi^+\rangle\langle\psi^+|$, the Choi witness operator
$W_\Phi = (\mathrm{id} \otimes \Phi)(|\psi^+\rangle\langle\psi^+|)$, quantum states, separable and
entangled bipartite states, entanglement witnesses, and the proof that every positive (in
particular, every Kadison–Schwarz) map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ that is not
completely positive yields an entanglement witness $W_\Phi$.

## Main declarations

- `Papers.arxiv_2509_16368.BipartiteMat`, `Papers.arxiv_2509_16368.BipartiteVec`,
  `Papers.arxiv_2509_16368.kronProd`, `Papers.arxiv_2509_16368.idTensorMap`: bipartite qubit
  matrix algebra $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$, Kronecker product, and channel
  amplification $\mathrm{id} \otimes \Phi$.
- `Papers.arxiv_2509_16368.bellPlusState`, `Papers.arxiv_2509_16368.pureStateMat`,
  `Papers.arxiv_2509_16368.bellPlusProj`, `Papers.arxiv_2509_16368.choiWitness`: rank-one pure
  state projectors, maximally entangled Bell state $|\psi^+\rangle\langle\psi^+|$, and Choi
  witness operator $W_\Phi$ with $W_\Phi \ge 0 \iff \Phi$ is completely positive.
- `Papers.arxiv_2509_16368.IsQuantumState`, `Papers.arxiv_2509_16368.IsSeparableState`,
  `Papers.arxiv_2509_16368.IsEntangledState`,
  `Papers.arxiv_2509_16368.IsEntanglementWitness`: bipartite density matrices, separable and
  entangled states (including entanglement of $|\psi^+\rangle\langle\psi^+|$), and entanglement
  witnesses.
- `Papers.arxiv_2509_16368.choiWitness_mtrace_separable_nonneg`,
  `Papers.arxiv_2509_16368.exists_isEntangledState_mtrace_choiWitness_lt_zero`,
  `Papers.arxiv_2509_16368.choiWitness_isEntanglementWitness_of_positive`,
  `Papers.arxiv_2509_16368.choiWitness_isEntanglementWitness`: construction of entanglement
  witnesses from positive and Kadison–Schwarz maps that fail complete positivity.

## Source correspondence

- `hzmf-KS-19.7.2025.tex` (`arXiv:2509.16368v1`):
  - Section 6, Proposition 6.1 (lines 591–633): `choiWitness_mtrace_separable_nonneg`,
    `exists_isEntangledState_mtrace_choiWitness_lt_zero`,
    `choiWitness_isEntanglementWitness_of_positive`, `choiWitness_isEntanglementWitness`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2509_16368

/-! ### Bipartite qubit algebra $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$ -/

/-- Bipartite qubit matrix algebra $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$ represented as
`CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`. -/
abbrev BipartiteMat : Type := CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Bipartite qubit state vector space $\mathbb{C}^2 \otimes \mathbb{C}^2$ represented as
`Fin 2 × Fin 2 → ℂ`. -/
abbrev BipartiteVec : Type := Fin 2 × Fin 2 → ℂ

/-- Kronecker tensor product $A \otimes B \in M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$ of two
$2 \times 2$ complex matrices. -/
def kronProd (A B : QubitMat) : BipartiteMat :=
  CStarMatrix.ofMatrix fun p q ↦ A p.1 q.1 * B p.2 q.2

/-- Definitional unfolding of `kronProd`. -/
theorem kronProd_def (A B : QubitMat) :
    kronProd A B = CStarMatrix.ofMatrix fun p q ↦ A p.1 q.1 * B p.2 q.2 := rfl

/-- Entrywise evaluation of `kronProd`. -/
@[simp, grind =]
theorem kronProd_apply (A B : QubitMat) (p q : Fin 2 × Fin 2) :
    kronProd A B p q = A p.1 q.1 * B p.2 q.2 := rfl

/-- Adjoint of a Kronecker product: $(A \otimes B)^* = A^* \otimes B^*$. -/
theorem star_kronProd (A B : QubitMat) :
    star (kronProd A B) = kronProd (star A) (star B) := by
  ext p q
  simp [CStarMatrix.star_apply]

/-- Mixed-product property: $(A_1 \otimes B_1)(A_2 \otimes B_2) = (A_1 A_2) \otimes (B_1 B_2)$. -/
theorem kronProd_mul_kronProd (A₁ B₁ A₂ B₂ : QubitMat) :
    kronProd A₁ B₁ * kronProd A₂ B₂ = kronProd (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [CStarMatrix.mul_apply, kronProd_apply, Fintype.sum_prod_type]
  calc ∑ x : Fin 2, ∑ y : Fin 2, (A₁ i x * B₁ a y) * (A₂ x j * B₂ y b)
      = ∑ x : Fin 2, A₁ i x * A₂ x j * ∑ y : Fin 2, B₁ a y * B₂ y b := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        ring
    _ = (∑ x : Fin 2, A₁ i x * A₂ x j) * (∑ y : Fin 2, B₁ a y * B₂ y b) :=
        (Finset.sum_mul _ _ _).symm

/-- Multiplicativity of trace under Kronecker products:
$\mathrm{Tr}(A \otimes B) = \mathrm{Tr}(A)\,\mathrm{Tr}(B)$. -/
theorem mtrace_kronProd (A B : QubitMat) :
    mtrace (kronProd A B) = mtrace A * mtrace B := by
  rw [mtrace_def, mtrace_def, mtrace_def]
  simp only [Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply,
    Fintype.sum_prod_type, kronProd_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]

/-- The Kronecker product of two positive matrices is positive. -/
theorem kronProd_nonneg_of_nonneg {A B : QubitMat} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ kronProd A B := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  rw [← kronProd_mul_kronProd, ← star_kronProd]
  exact star_mul_self_nonneg (kronProd R S)

/-- Amplification $\mathrm{id} \otimes \Phi$ of a linear map
$\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ to $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$. -/
def idTensorMap (Φ : QubitMat →ₗ[ℂ] QubitMat) : BipartiteMat →ₗ[ℂ] BipartiteMat where
  toFun M := CStarMatrix.blockNonUnitalStarAlgEquiv
    ((CStarMatrix.blockNonUnitalStarAlgEquiv.symm M).map Φ)
  map_add' M N := by
    ext p q
    simp
  map_smul' c M := by
    ext p q
    simp

/-- Definitional unfolding of `idTensorMap`. -/
theorem idTensorMap_def (Φ : QubitMat →ₗ[ℂ] QubitMat) :
    ⇑(idTensorMap Φ) = fun M ↦
      CStarMatrix.blockNonUnitalStarAlgEquiv
        ((CStarMatrix.blockNonUnitalStarAlgEquiv.symm M).map Φ) := rfl

/-- Evaluation of `idTensorMap`. -/
@[simp, grind =]
theorem idTensorMap_apply (Φ : QubitMat →ₗ[ℂ] QubitMat) (M : BipartiteMat) :
    idTensorMap Φ M =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        ((CStarMatrix.blockNonUnitalStarAlgEquiv.symm M).map Φ) := rfl

/-- Action of $\mathrm{id} \otimes \Phi$ on elementary tensor products:
$(\mathrm{id} \otimes \Phi)(A \otimes B) = A \otimes \Phi(B)$. -/
theorem idTensorMap_kronProd (Φ : QubitMat →ₗ[ℂ] QubitMat) (A B : QubitMat) :
    idTensorMap Φ (kronProd A B) = kronProd A (Φ B) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [idTensorMap_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    CStarMatrix.map_apply, kronProd_apply]
  have hsymm :
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm (kronProd A B) i j = A i j • B := by
    ext k l
    simp
  rw [hsymm, map_smul, CStarMatrix.smul_apply, smul_eq_mul]

/-- A positive map $\Phi$ maps elementary positive tensor products $A \otimes B$ under
$\mathrm{id} \otimes \Phi$ to positive matrices. -/
theorem idTensorMap_nonneg_of_isPositiveMap_kronProd {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hΦ : IsPositiveMap Φ) {A B : QubitMat} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ idTensorMap Φ (kronProd A B) := by
  rw [idTensorMap_kronProd]
  exact kronProd_nonneg_of_nonneg hA (hΦ B hB)

/-! ### Maximally entangled Bell state and Choi witness $W_\Phi$ -/

/-- Maximally entangled Bell state vector
$|\psi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$. -/
def bellPlusState : BipartiteVec :=
  fun p ↦ if p.1 = p.2 then 1 / √2 else 0

/-- Definitional unfolding of `bellPlusState`. -/
theorem bellPlusState_def :
    bellPlusState = fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 / √2 : ℂ) else 0 := rfl

/-- Rank-one outer product $|\psi\rangle\langle\psi|$ associated with a bipartite state vector
$\psi \in \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
def pureStateMat (ψ : BipartiteVec) : BipartiteMat :=
  CStarMatrix.ofMatrix fun p q ↦ ψ p * star (ψ q)

/-- Definitional unfolding of `pureStateMat`. -/
theorem pureStateMat_def (ψ : BipartiteVec) :
    pureStateMat ψ = CStarMatrix.ofMatrix fun p q ↦ ψ p * star (ψ q) := rfl

/-- Entrywise evaluation of `pureStateMat`. -/
@[simp, grind =]
theorem pureStateMat_apply (ψ : BipartiteVec) (p q : Fin 2 × Fin 2) :
    pureStateMat ψ p q = ψ p * star (ψ q) := rfl

/-- Every outer product $|\psi\rangle\langle\psi|$ is self-adjoint. -/
theorem isSelfAdjoint_pureStateMat (ψ : BipartiteVec) : IsSelfAdjoint (pureStateMat ψ) := by
  ext p q
  simp [CStarMatrix.star_apply, mul_comm]

/-- Every outer product $|\psi\rangle\langle\psi|$ is positive semidefinite. -/
theorem pureStateMat_nonneg (ψ : BipartiteVec) : 0 ≤ pureStateMat ψ := by
  classical
  let R : BipartiteMat :=
    CStarMatrix.ofMatrix fun p q ↦ if p = (0, 0) then star (ψ q) else 0
  have hR_apply (r s : Fin 2 × Fin 2) : R r s = if r = (0, 0) then star (ψ s) else 0 := rfl
  have hR : pureStateMat ψ = star R * R := by
    ext p q
    simp only [pureStateMat_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    rw [Finset.sum_eq_single (0, 0)]
    · simp only [hR_apply, ↓reduceIte, star_star]
    · intro r _ hr
      simp only [hR_apply, hr, ↓reduceIte, star_zero, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (0, 0)))
  exact hR ▸ star_mul_self_nonneg R

/-- Trace of $|\psi\rangle\langle\psi|$ equals $\sum_p \psi_p \overline{\psi_p}$. -/
theorem mtrace_pureStateMat (ψ : BipartiteVec) :
    mtrace (pureStateMat ψ) = ∑ p : Fin 2 × Fin 2, ψ p * star (ψ p) := by
  rw [mtrace_def]
  simp [Matrix.trace]

/-- Expectation value formula
$\mathrm{Tr}(W |\psi\rangle\langle\psi|) = \sum_{p,q} \overline{\psi_p} W_{pq} \psi_q$. -/
theorem mtrace_mul_pureStateMat (W : BipartiteMat) (ψ : BipartiteVec) :
    mtrace (W * pureStateMat ψ) =
      ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, star (ψ p) * W p q * ψ q := by
  rw [mtrace_mul_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pureStateMat_apply]
  ring

/-- Maximally entangled Bell state projector
$|\psi^+\rangle\langle\psi^+| \in M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$. -/
def bellPlusProj : BipartiteMat := pureStateMat bellPlusState

/-- Definitional unfolding of `bellPlusProj`. -/
theorem bellPlusProj_def : bellPlusProj = pureStateMat bellPlusState := rfl

/-- The Bell state projector $|\psi^+\rangle\langle\psi^+|$ is positive. -/
theorem bellPlusProj_nonneg : 0 ≤ bellPlusProj :=
  pureStateMat_nonneg bellPlusState

/-- The Bell state projector $|\psi^+\rangle\langle\psi^+|$ has unit trace. -/
theorem mtrace_bellPlusProj : mtrace bellPlusProj = 1 := by
  rw [bellPlusProj_def, mtrace_pureStateMat, Fintype.sum_prod_type]
  simp only [bellPlusState, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
    zero_ne_one, one_ne_zero, one_div]
  have hsq : ((√2 : ℝ) : ℂ)⁻¹ * star (((√2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

/-- Relation between the Bell projector and the universal Choi matrix:
$|\psi^+\rangle\langle\psi^+| = \frac{1}{2} \Omega_2$. -/
theorem bellPlusProj_eq_half_universalChoi :
    bellPlusProj =
      (1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.universalChoi (Fin 2)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [bellPlusProj_def, pureStateMat_apply, bellPlusState, CStarMatrix.smul_apply,
    smul_eq_mul, CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.universalChoi_apply,
    CStarMatrix.stdBasis_apply]
  by_cases hia : i = a <;> by_cases hjb : j = b
  · simp only [hia, hjb, ↓reduceIte, one_div, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
      and_self, mul_one]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · simp [hia, hjb]
  · simp [hia, hjb]
  · simp [hia, hjb]

/-- The Choi witness operator $W_\Phi = (\mathrm{id} \otimes \Phi)(|\psi^+\rangle\langle\psi^+|)$
associated with a linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$. -/
def choiWitness (Φ : QubitMat →ₗ[ℂ] QubitMat) : BipartiteMat :=
  idTensorMap Φ bellPlusProj

/-- Definitional unfolding of `choiWitness`. -/
theorem choiWitness_def (Φ : QubitMat →ₗ[ℂ] QubitMat) :
    choiWitness Φ = idTensorMap Φ bellPlusProj := rfl

/-- The Choi witness $W_\Phi$ equals $\frac{1}{2} C_\Phi$ in block-flattened form. -/
theorem choiWitness_eq_half_choiMatrix (Φ : QubitMat →ₗ[ℂ] QubitMat) :
    choiWitness Φ =
      (1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) := by
  rw [choiWitness_def, bellPlusProj_eq_half_universalChoi, map_smul]
  simp [idTensorMap_apply, CStarMatrix.choiMatrix_def]

/-- Entrywise evaluation of `choiWitness`:
$W_\Phi((i, a), (j, b)) = \frac{1}{2} \Phi(E_{ij})_{ab}$. -/
@[simp, grind =]
theorem choiWitness_apply (Φ : QubitMat →ₗ[ℂ] QubitMat) (i a j b : Fin 2) :
    choiWitness Φ (i, a) (j, b) = (1 / 2 : ℂ) * Φ (CStarMatrix.stdBasis i j) a b := by
  rw [choiWitness_eq_half_choiMatrix, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]

/-- Choi's theorem for `choiWitness`: $0 \le W_\Phi$ iff $\Phi$ is completely positive. -/
theorem choiWitness_nonneg_iff_isCompletelyPositive (Φ : QubitMat →ₗ[ℂ] QubitMat) :
    0 ≤ choiWitness Φ ↔ IsCompletelyPositive Φ := by
  rw [choiWitness_eq_half_choiMatrix]
  have hhalf :
      0 ≤ (1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) ↔
        0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 : 0 ≤ (2 : ℝ) •
          ((1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) :=
        smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h
      have h2eq : (2 : ℝ) •
          ((1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) =
          CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) := by
        rw [smul_comm]
        ext p q
        simp [Complex.real_smul]
      exact h2eq ▸ h2
    · have h12 : 0 ≤ (1 / 2 : ℝ) •
          CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) :=
        smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) h
      have h12eq : (1 / 2 : ℝ) •
          CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) =
          (1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) := by
        ext p q
        simp [Complex.real_smul]
      exact h12eq ▸ h12
  rw [hhalf, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    ← CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg Φ]
  rfl

/-- If $\Phi$ preserves adjoints, then $W_\Phi$ is self-adjoint. -/
theorem isSelfAdjoint_choiWitness_of_adjointPreserving {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hΦ : ∀ X : QubitMat, Φ (star X) = star (Φ X)) :
    IsSelfAdjoint (choiWitness Φ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [CStarMatrix.star_apply, choiWitness_apply, choiWitness_apply, star_mul']
  have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hent : star (Φ (CStarMatrix.stdBasis j i) b a) = Φ (CStarMatrix.stdBasis i j) a b := by
    calc star (Φ (CStarMatrix.stdBasis j i) b a)
        = (star (Φ (CStarMatrix.stdBasis j i))) a b := rfl
      _ = Φ (star (CStarMatrix.stdBasis j i)) a b := by rw [← hΦ]
      _ = Φ (CStarMatrix.stdBasis i j) a b := by rw [CStarMatrix.star_stdBasis]
  rw [h12, hent]

/-- For every positive map $\Phi$, $W_\Phi$ is self-adjoint. -/
theorem isSelfAdjoint_choiWitness_of_isPositiveMap {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hΦ : IsPositiveMap Φ) :
    IsSelfAdjoint (choiWitness Φ) :=
  isSelfAdjoint_choiWitness_of_adjointPreserving hΦ.map_star

/-- Trace pairing of $W_\Phi$ with a Kronecker product:
$\mathrm{Tr}(W_\Phi (A \otimes B)) = \frac{1}{2} \mathrm{Tr}(\Phi(A^{\mathsf{T}}) B)$. -/
theorem mtrace_choiWitness_mul_kronProd (Φ : QubitMat →ₗ[ℂ] QubitMat) (A B : QubitMat) :
    mtrace (choiWitness Φ * kronProd A B) = (1 / 2 : ℂ) * mtrace (Φ A.transpose * B) := by
  have hAt : A.transpose = ∑ i : Fin 2, ∑ j : Fin 2, A j i • CStarMatrix.stdBasis i j := by
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis A.transpose]
    rfl
  have hΦAt : Φ A.transpose = ∑ i : Fin 2, ∑ j : Fin 2, A j i • Φ (CStarMatrix.stdBasis i j) := by
    conv_lhs => rw [hAt]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul Φ (A j i) (CStarMatrix.stdBasis i j)
  rw [hΦAt, Finset.sum_mul, mtrace_sum]
  simp only [Finset.sum_mul, mtrace_sum]
  have hterm (i j : Fin 2) :
      mtrace ((A j i • Φ (CStarMatrix.stdBasis i j)) * B) =
        A j i * mtrace (Φ (CStarMatrix.stdBasis i j) * B) := by
    rw [smul_mul_assoc, mtrace_smul]
  simp_rw [hterm]
  rw [mtrace_mul_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, choiWitness_apply, kronProd_apply, mtrace_mul_eq_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- For a positive map $\Phi$ and positive matrices $A, B \ge 0$,
$\mathrm{Tr}(W_\Phi (A \otimes B)) \ge 0$. -/
theorem mtrace_choiWitness_mul_kronProd_nonneg {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hpos : IsPositiveMap Φ) {A B : QubitMat} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ mtrace (choiWitness Φ * kronProd A B) := by
  rw [mtrace_choiWitness_mul_kronProd]
  have hAt : 0 ≤ A.transpose := (CStarMatrix.transpose_nonneg_iff A).mpr hA
  have htr : 0 ≤ mtrace (Φ A.transpose * B) := mtrace_mul_nonneg_of_nonneg (hpos _ hAt) hB
  have hhalf : (0 : ℂ) ≤ 1 / 2 := Complex.le_def.mpr ⟨by norm_num, by norm_num⟩
  exact mul_nonneg hhalf htr

/-! ### Quantum states, separability, entanglement, and entanglement witnesses -/

/-- A bipartite density matrix $\rho \in M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$ is a quantum state
if $\rho \ge 0$ and $\mathrm{Tr}(\rho) = 1$. -/
def IsQuantumState (ρ : BipartiteMat) : Prop :=
  0 ≤ ρ ∧ mtrace ρ = 1

/-- Definitional unfolding of `IsQuantumState`. -/
theorem isQuantumState_def (ρ : BipartiteMat) :
    IsQuantumState ρ ↔ 0 ≤ ρ ∧ mtrace ρ = 1 := Iff.rfl

/-- The maximally entangled Bell projector $|\psi^+\rangle\langle\psi^+|$ is a quantum state. -/
theorem isQuantumState_bellPlusProj : IsQuantumState bellPlusProj :=
  ⟨bellPlusProj_nonneg, mtrace_bellPlusProj⟩

/-- A bipartite matrix $\rho$ is a separable quantum state if it is a finite convex combination of
product states $\rho_i^A \otimes \rho_i^B$. -/
def IsSeparableState (ρ : BipartiteMat) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (ρA ρB : Fin k → QubitMat),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, 0 ≤ ρA i ∧ mtrace (ρA i) = 1) ∧
    (∀ i, 0 ≤ ρB i ∧ mtrace (ρB i) = 1) ∧
    ρ = ∑ i, (p i : ℂ) • kronProd (ρA i) (ρB i)

/-- Definitional unfolding of `IsSeparableState`. -/
theorem isSeparableState_def (ρ : BipartiteMat) :
    IsSeparableState ρ ↔
      ∃ (k : ℕ) (p : Fin k → ℝ) (ρA ρB : Fin k → QubitMat),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, 0 ≤ ρA i ∧ mtrace (ρA i) = 1) ∧
        (∀ i, 0 ≤ ρB i ∧ mtrace (ρB i) = 1) ∧
        ρ = ∑ i, (p i : ℂ) • kronProd (ρA i) (ρB i) := Iff.rfl

/-- Every product state $\rho_A \otimes \rho_B$ is separable. -/
theorem isSeparableState_kronProd {ρA ρB : QubitMat} (hA0 : 0 ≤ ρA) (hAtr : mtrace ρA = 1)
    (hB0 : 0 ≤ ρB) (hBtr : mtrace ρB = 1) :
    IsSeparableState (kronProd ρA ρB) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ ρA, fun _ ↦ ρB, fun _ ↦ zero_le_one, ?_,
    fun _ ↦ ⟨hA0, hAtr⟩, fun _ ↦ ⟨hB0, hBtr⟩, ?_⟩
  · simp
  · simp

private lemma real_smul_eq_ofReal_smul (r : ℝ) (x : BipartiteMat) :
    (r : ℂ) • x = r • x := by
  ext p q
  simp [Complex.real_smul]

/-- Every separable state is a quantum state. -/
theorem IsSeparableState.isQuantumState {ρ : BipartiteMat} (hρ : IsSeparableState ρ) :
    IsQuantumState ρ := by
  obtain ⟨k, p, ρA, ρB, hp0, hpsum, hA, hB, rfl⟩ := hρ
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [real_smul_eq_ofReal_smul]
    exact smul_nonneg (hp0 i) (kronProd_nonneg_of_nonneg (hA i).1 (hB i).1)
  · simp only [mtrace_sum, mtrace_smul, mtrace_kronProd]
    have hterm (i : Fin k) : (p i : ℂ) * (mtrace (ρA i) * mtrace (ρB i)) = (p i : ℂ) := by
      rw [(hA i).2, (hB i).2, mul_one, mul_one]
    simp_rw [hterm, ← Complex.ofReal_sum, hpsum, Complex.ofReal_one]

/-- For every positive map $\Phi$ and every separable state $\rho$,
$(\mathrm{id} \otimes \Phi)(\rho) \ge 0$. -/
theorem idTensorMap_nonneg_of_isSeparableState {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hpos : IsPositiveMap Φ) {ρ : BipartiteMat} (hsep : IsSeparableState ρ) :
    0 ≤ idTensorMap Φ ρ := by
  obtain ⟨k, p, ρA, ρB, hp0, _, hA, hB, rfl⟩ := hsep
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [map_smul, real_smul_eq_ofReal_smul]
  exact smul_nonneg (hp0 i) (idTensorMap_nonneg_of_isPositiveMap_kronProd hpos (hA i).1 (hB i).1)

/-- A bipartite quantum state is entangled if it is not separable. -/
def IsEntangledState (ρ : BipartiteMat) : Prop :=
  IsQuantumState ρ ∧ ¬ IsSeparableState ρ

/-- Definitional unfolding of `IsEntangledState`. -/
theorem isEntangledState_def (ρ : BipartiteMat) :
    IsEntangledState ρ ↔ IsQuantumState ρ ∧ ¬ IsSeparableState ρ := Iff.rfl

/-- The maximally entangled Bell state $|\psi^+\rangle\langle\psi^+|$ is entangled. -/
theorem isEntangledState_bellPlusProj : IsEntangledState bellPlusProj := by
  refine ⟨isQuantumState_bellPlusProj, fun hsep ↦ ?_⟩
  have hT : IsPositiveMap (CStarMatrix.transposeLinearMap (Fin 2)) :=
    fun M hM ↦ (CStarMatrix.transposeLinearMap_nonneg_iff M).mpr hM
  have hpos := idTensorMap_nonneg_of_isSeparableState hT hsep
  have heq : idTensorMap (CStarMatrix.transposeLinearMap (Fin 2)) bellPlusProj =
      (1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.swapChoi (Fin 2)) := by
    rw [bellPlusProj_eq_half_universalChoi, map_smul]
    simp [idTensorMap_apply, ← CStarMatrix.choiMatrix_def, ← CStarMatrix.swapChoi_def]
  rw [heq] at hpos
  have h2 : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.swapChoi (Fin 2)) := by
    have hmul : 0 ≤ (2 : ℝ) •
        ((1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.swapChoi (Fin 2))) :=
      smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos
    have hmul_eq : (2 : ℝ) •
        ((1 / 2 : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.swapChoi (Fin 2))) =
        CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.swapChoi (Fin 2)) := by
      rw [smul_comm]
      ext p q
      simp [Complex.real_smul]
    exact hmul_eq ▸ hmul
  rw [CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff] at h2
  exact CStarMatrix.not_swapChoi_nonneg h2

/-- A self-adjoint operator $W \in M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$ is an entanglement
witness if $\mathrm{Tr}(W \rho) \ge 0$ for all separable states $\rho$ and there exists an
entangled state $\rho$ with $\mathrm{Re}\,\mathrm{Tr}(W \rho) < 0$. -/
def IsEntanglementWitness (W : BipartiteMat) : Prop :=
  IsSelfAdjoint W ∧
  (∀ ρ, IsSeparableState ρ → 0 ≤ mtrace (W * ρ)) ∧
  ∃ ρ, IsEntangledState ρ ∧ (mtrace (W * ρ)).re < 0

/-- Definitional unfolding of `IsEntanglementWitness`. -/
theorem isEntanglementWitness_def (W : BipartiteMat) :
    IsEntanglementWitness W ↔
      IsSelfAdjoint W ∧
      (∀ ρ, IsSeparableState ρ → 0 ≤ mtrace (W * ρ)) ∧
      ∃ ρ, IsEntangledState ρ ∧ (mtrace (W * ρ)).re < 0 := Iff.rfl

/-! ### Entanglement witnesses from positive and Kadison–Schwarz maps -/

/-- For every positive map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ and every separable state
$\rho$, $\mathrm{Tr}(W_\Phi \rho) \ge 0$. -/
theorem choiWitness_mtrace_separable_nonneg {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hpos : IsPositiveMap Φ) (ρ : BipartiteMat) (hsep : IsSeparableState ρ) :
    0 ≤ mtrace (choiWitness Φ * ρ) := by
  obtain ⟨k, p, ρA, ρB, hp0, _, hA, hB, rfl⟩ := hsep
  rw [Finset.mul_sum, mtrace_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_smul_comm, mtrace_smul]
  exact mul_nonneg (Complex.le_def.mpr ⟨hp0 i, rfl⟩)
    (mtrace_choiWitness_mul_kronProd_nonneg hpos (hA i).1 (hB i).1)

/-- If $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ is positive but not completely positive, then
there exists an entangled state $\rho$ such that $\mathrm{Re}\,\mathrm{Tr}(W_\Phi \rho) < 0$. -/
theorem exists_isEntangledState_mtrace_choiWitness_lt_zero {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hpos : IsPositiveMap Φ) (hncp : ¬ IsCompletelyPositive Φ) :
    ∃ ρ : BipartiteMat, IsEntangledState ρ ∧ (mtrace (choiWitness Φ * ρ)).re < 0 := by
  classical
  set W : BipartiteMat := choiWitness Φ
  set Wm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := CStarMatrix.ofMatrix.symm W
  have hnW : ¬ 0 ≤ W := mt (choiWitness_nonneg_iff_isCompletelyPositive Φ).mp hncp
  have hnWm : ¬ Wm.PosSemidef := fun h ↦ hnW (CStarMatrix.nonneg_iff_posSemidef.mpr h)
  have hWsa : IsSelfAdjoint W := isSelfAdjoint_choiWitness_of_isPositiveMap hpos
  have hWmH : Wm.IsHermitian := hWsa
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hnWm
  push Not at hnWm
  obtain ⟨v, hv⟩ := hnWm hWmH
  have hquad : dotProduct (star v) (Wm.mulVec v) = mtrace (W * pureStateMat v) := by
    rw [mtrace_mul_pureStateMat]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hWm_eq : Wm p q = W p q := rfl
    simp only [Pi.star_apply, hWm_eq]
    ring
  have him : (mtrace (W * pureStateMat v)).im = 0 :=
    mtrace_mul_im_eq_zero hWsa (isSelfAdjoint_pureStateMat v)
  have hre : (mtrace (W * pureStateMat v)).re < 0 := by
    rw [hquad] at hv
    by_contra! hle
    exact hv (Complex.le_def.mpr ⟨hle, him.symm⟩)
  set S : ℝ := ∑ q : Fin 2 × Fin 2, ‖v q‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have hS_ne : S ≠ 0 := by
    intro hS0
    have hv0 : ∀ q, v q = 0 := fun q ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg (‖v r‖)).mp hS0 q
          (Finset.mem_univ q)))
    have hp0 : pureStateMat v = 0 := by
      ext p q
      simp [hv0]
    rw [hp0, mul_zero, mtrace_zero, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg hS_ne.symm
  set c : ℝ := 1 / √S
  have hc_pos : 0 < c := one_div_pos.mpr (Real.sqrt_pos.mpr hS_pos)
  let η : BipartiteVec := fun p ↦ (c : ℂ) * v p
  have htr_η : mtrace (pureStateMat η) = 1 := by
    rw [mtrace_pureStateMat]
    have hterm (p : Fin 2 × Fin 2) :
        η p * star (η p) = ((c ^ 2 * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [η, star_mul, Complex.star_def, Complex.conj_ofReal]
      calc ((c : ℂ) * v p) * ((starRingEnd ℂ) (v p) * (c : ℂ))
          = ((c : ℂ) * (c : ℂ)) * (v p * (starRingEnd ℂ) (v p)) := by ring
        _ = ((c ^ 2 : ℝ) : ℂ) * ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
            Complex.ofReal_pow, sq, sq]
        _ = ((c ^ 2 * ‖v p‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
    have hnorm : c ^ 2 * S = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt hS_nonneg, one_div_mul_cancel hS_ne]
    rw [hnorm, Complex.ofReal_one]
  have hq_η : IsQuantumState (pureStateMat η) := ⟨pureStateMat_nonneg η, htr_η⟩
  have hlt_η : (mtrace (W * pureStateMat η)).re < 0 := by
    have hmul :
        mtrace (W * pureStateMat η) = ((c ^ 2 : ℝ) : ℂ) * mtrace (W * pureStateMat v) := by
      rw [mtrace_mul_pureStateMat, mtrace_mul_pureStateMat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [η, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    rw [hmul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hc_pos) hre
  refine ⟨pureStateMat η, ⟨hq_η, fun hsep ↦ ?_⟩, hlt_η⟩
  have hnonneg := (Complex.le_def.mp (choiWitness_mtrace_separable_nonneg hpos _ hsep)).1
  exact not_lt_of_ge hnonneg hlt_η

/-- Every positive linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ that is not completely
positive induces an entanglement witness $W_\Phi$. -/
theorem choiWitness_isEntanglementWitness_of_positive {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hpos : IsPositiveMap Φ) (hncp : ¬ IsCompletelyPositive Φ) :
    IsEntanglementWitness (choiWitness Φ) :=
  ⟨isSelfAdjoint_choiWitness_of_isPositiveMap hpos,
    choiWitness_mtrace_separable_nonneg hpos,
    exists_isEntangledState_mtrace_choiWitness_lt_zero hpos hncp⟩

/-- Every Kadison–Schwarz map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ that is not completely
positive induces an entanglement witness $W_\Phi$. -/
theorem choiWitness_isEntanglementWitness {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hks : IsKadisonSchwarz Φ) (hncp : ¬ IsCompletelyPositive Φ) :
    IsEntanglementWitness (choiWitness Φ) :=
  choiWitness_isEntanglementWitness_of_positive hks.isPositiveMap hncp

end Papers.arxiv_2509_16368
