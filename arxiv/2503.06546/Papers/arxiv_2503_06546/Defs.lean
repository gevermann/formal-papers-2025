module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and
   Mixing", arXiv:2503.06546 (v1), https://arxiv.org/abs/2503.06546. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpin
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Heisenberg-Picture Matrix Product State Definitions and Spin-Chain Algebras

This module formalizes the foundational definitions and algebraic identities from Sections 2 and
3 of Abdessatar Souissi and Amenallah Andolsi,
*Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and
Mixing*, `arXiv:2503.06546v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_06546.spinInterval`, `Papers.arxiv_2503_06546.prefixRegion`,
  `Papers.arxiv_2503_06546.spinChainAlgebra`, `Papers.arxiv_2503_06546.prefixLocalAlgebra`,
  `Papers.arxiv_2503_06546.leftShiftMap`, `Papers.arxiv_2503_06546.superopTrace`:
  the 1D quantum spin chain $C^*$-algebra $\mathcal{B}_{\mathbb{N}}$ built on
  `CStarAlgebra.QuasiLocalSpin`, finite-prefix local matrix algebras, left-shift endomorphism,
  and Hilbert-Schmidt superoperator trace $\mathrm{Tr}(\Phi)$.
- `Papers.arxiv_2503_06546.IsProjectiveStateSeq`,
  `Papers.arxiv_2503_06546.IsProjectiveStateSeq.projectiveState`,
  `Papers.arxiv_2503_06546.localPartialTrace`,
  `Papers.arxiv_2503_06546.localPartialTrace_inclusion_mul_inclusion`,
  `Papers.arxiv_2503_06546.markovOperator`,
  `markovOperator_krausChannel`: projective local state compatibility, unique quasi-local
  extension, partial trace (`\eqref{eq_Trn}`), and the
  Markov operator dual to a quantum channel (Definition 2.2).
- `Papers.arxiv_2503_06546.mpsWord`, `Papers.arxiv_2503_06546.mpsAmplitude`,
  `Papers.arxiv_2503_06546.mpsStateVec`, `Papers.arxiv_2503_06546.SatisfiesMPSGauge`,
  `Papers.arxiv_2503_06546.mpsNormConst`, `Papers.arxiv_2503_06546.mpsHeisenbergFunctional`,
  `Papers.arxiv_2503_06546.mpsHeisenbergState`,
  `Papers.arxiv_2503_06546.IsInfiniteVolumeMPS`:
  MPS state vectors $|\Psi_n\rangle$, right-canonical gauge, normalization $\mathcal{N}(n)$,
  Heisenberg-picture local states $\varphi_n$, and infinite-volume weak-* limit condition.
- `Papers.arxiv_2503_06546.siteCPMap`, `Papers.arxiv_2503_06546.siteCPMap_eq_markovOperator`,
  `Papers.arxiv_2503_06546.siteMapRegion`, `Papers.arxiv_2503_06546.obsTransferOp`,
  `Papers.arxiv_2503_06546.obsTransferOp_one`,
  `Papers.arxiv_2503_06546.obsTransferOp_kron_eq_comp`,
  `Papers.arxiv_2503_06546.mpsNormConst_eq_superopTrace`,
  `Papers.arxiv_2503_06546.mpsLocalExpectationNum_cstarSpinInclusion_eq_superopTrace`:
  site CP maps $\Phi_n$, observable transfer operators $\hat{X}$, normalization identity
  $\mathcal{N}(n) = \mathrm{Tr}(\Phi_n \circ \cdots \circ \Phi_1)$, tensor-product composition
  $\widehat{X \otimes Y} = \hat{Y} \circ \hat{X}$, and local expectation trace reduction.

## Source correspondence

- Section 2 (`\label{Sect_QLA}`, `main.tex` lines 115–196): `spinInterval`, `prefixRegion`,
  `spinChainAlgebra`, `prefixLocalAlgebra`, `leftShiftMap`, `superopTrace`,
  `IsProjectiveStateSeq`, `localPartialTrace`, `localPartialTrace_inclusion_mul_inclusion`,
  `markovOperator`, `markovOperator_krausChannel`.
- Section 3 (`\label{sect_MPSH}`, `main.tex` lines 214–271): `mpsWord`, `mpsAmplitude`,
  `mpsStateVec`, `SatisfiesMPSGauge`, `mpsNormConst`, `mpsHeisenbergFunctional`,
  `mpsHeisenbergState`, `IsInfiniteVolumeMPS`, `siteCPMap`, `siteCPMap_eq_markovOperator`,
  `siteMapRegion`, `obsTransferOp`, `mpsNormConst_eq_superopTrace`, `obsTransferOp_one`,
  `obsTransferOp_kron_eq_comp`, `mpsLocalExpectationNum_cstarSpinInclusion_eq_superopTrace`.

## Formalization Notes

1. **Partial-trace normalization contradiction (`arXiv:2503.06546v1` Section 2, `\eqref{eq_Trn}`,
   `main.tex` lines 169–175)**: the paper writes $\mathrm{Tr}_{n]}(X \otimes Y) = X \mathrm{Tr}(Y)$
   while defining $\mathrm{Tr}$ without normalization as $\sum_i \langle i \mid X \mid i \rangle$,
   giving $\mathrm{Tr}_{n]}(\mathrm{id}) = |S|^k \mathrm{id} \ne \mathrm{id}$ for $|S| \ge 2$,
   $k \ge 1$. Formalized with normalized trace in `localPartialTrace_inclusion_mul_inclusion` and
   witnessed by `unnormalized_partialTrace_one_ne`.
2. **Order of composition in separated-region transfer operators (`arXiv:2503.06546v1`
   Section 3, `main.tex` line 270)**: for observables $X$ on $[m, m+a]$ and $Y$ on
   $[m+a+1, n]$, the paper writes $\hat{X} \circ \hat{Y} = \widehat{X \otimes Y}$, whereas
   $\hat{X}(M) = \sum A_I^\dagger M A_J$ applies the left-interval factors $A_{i_m}^{[m]\dagger}$
   closest to $M$, so $\widehat{X \otimes Y} = \hat{Y} \circ \hat{X}$. Recorded in
   `obsTransferOp_kron_eq_comp` and witnessed under `SatisfiesMPSGauge` by
   `exists_separated_obsTransferOp_comp_ne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06546

open Filter Matrix CStarAlgebra
open scoped BigOperators ComplexOrder Kronecker Matrix Topology

/-! ### 1. Spin-Chain Quasi-Local $C^*$-Algebra and Shift -/

/-- Closed discrete site interval `[m, n]` in `ℕ` as a `Finset ℕ`. -/
def spinInterval (m n : ℕ) : Finset ℕ := Finset.Icc m n

theorem spinInterval_def (m n : ℕ) : spinInterval m n = Finset.Icc m n := by rfl

@[simp, grind =]
theorem mem_spinInterval {m n k : ℕ} : k ∈ spinInterval m n ↔ m ≤ k ∧ k ≤ n :=
  Finset.mem_Icc

/-- Prefix lattice region `{0, ..., n - 1}` of `n` spin sites (`Finset.range n`), serving as the
canonical local subsystem `[1, n]` indexed from `0` in Lean. -/
def prefixRegion (n : ℕ) : Finset ℕ := Finset.range n

theorem prefixRegion_def (n : ℕ) : prefixRegion n = Finset.range n := by rfl

@[simp, grind =]
theorem mem_prefixRegion {n k : ℕ} : k ∈ prefixRegion n ↔ k < n := Finset.mem_range

theorem prefixRegion_mono : Monotone prefixRegion := fun _ _ h ↦ Finset.range_mono h

theorem prefixRegion_covering (k : ℕ) : ∃ n : ℕ, k ∈ prefixRegion n :=
  ⟨k + 1, mem_prefixRegion.mpr (Nat.lt_succ_self k)⟩

/-- Canonical equivalence between configurations on `prefixRegion n` and `Fin n → S`. -/
def prefixConfigEquiv (S : Type*) (n : ℕ) : (prefixRegion n → S) ≃ (Fin n → S) where
  toFun σ i := σ ⟨i.1, mem_prefixRegion.mpr i.2⟩
  invFun f k := f ⟨k.1, mem_prefixRegion.mp k.2⟩
  left_inv σ := funext fun ⟨_, _⟩ ↦ congrArg σ (Subtype.ext rfl)
  right_inv f := funext fun ⟨_, _⟩ ↦ congrArg f (Fin.ext rfl)

@[simp]
theorem prefixConfigEquiv_apply {S : Type*} {n : ℕ} (σ : prefixRegion n → S) (i : Fin n) :
    prefixConfigEquiv S n σ i = σ ⟨i.1, mem_prefixRegion.mpr i.2⟩ := by rfl

@[simp]
theorem prefixConfigEquiv_symm_apply {S : Type*} {n : ℕ} (f : Fin n → S)
    (k : prefixRegion n) :
    (prefixConfigEquiv S n).symm f k = f ⟨k.1, mem_prefixRegion.mp k.2⟩ := by rfl

/-- The quasi-local quantum spin chain $C^*$-algebra $\mathcal{B}_{\mathbb{N}}$ on `ℕ` sites
with single-site basis `S`. -/
abbrev spinChainAlgebra (S : Type*) [Fintype S] [DecidableEq S] : Type _ :=
  QuasiLocalSpin ℕ S

/-- The local observable $C^*$-algebra `CStarMatrix (prefixRegion n → S) (prefixRegion n → S) ℂ`
for the first `n` sites. -/
abbrev prefixLocalAlgebra (S : Type*) (n : ℕ) : Type _ :=
  CStarMatrix (prefixRegion n → S) (prefixRegion n → S) ℂ

/-- Star-algebra equivalence `CStarMatrix (Fin n → S) (Fin n → S) ℂ ≃⋆ₐ[ℂ] prefixLocalAlgebra S n`
reindexing finite `Fin n` multi-index observables to `prefixRegion n`. -/
def finToPrefixStarAlgEquiv (S : Type*) [Fintype S] (n : ℕ) :
    CStarMatrix (Fin n → S) (Fin n → S) ℂ ≃⋆ₐ[ℂ] prefixLocalAlgebra S n :=
  CStarMatrix.reindexₐ ℂ ℂ (prefixConfigEquiv S n).symm

theorem finToPrefixStarAlgEquiv_def (S : Type*) [Fintype S] (n : ℕ) :
    finToPrefixStarAlgEquiv S n = CStarMatrix.reindexₐ ℂ ℂ (prefixConfigEquiv S n).symm := by rfl

@[simp, grind =]
theorem finToPrefixStarAlgEquiv_apply {S : Type*} [Fintype S] {n : ℕ}
    (X : CStarMatrix (Fin n → S) (Fin n → S) ℂ) (σ τ : prefixRegion n → S) :
    finToPrefixStarAlgEquiv S n X σ τ = X (prefixConfigEquiv S n σ) (prefixConfigEquiv S n τ) := by
  rfl

@[simp, grind =]
theorem finToPrefixStarAlgEquiv_symm_apply {S : Type*} [Fintype S] {n : ℕ}
    (X : prefixLocalAlgebra S n) (f g : Fin n → S) :
    (finToPrefixStarAlgEquiv S n).symm X f g =
      X ((prefixConfigEquiv S n).symm f) ((prefixConfigEquiv S n).symm g) := by
  rfl

/-- Site-shift embedding `k ↦ k + 1` on `ℕ`. -/
def succSiteEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

/-- Rightward/left shift $*$-endomorphism $\alpha$ on `spinChainAlgebra S` sending each site `k`
to `k + 1` (inserting the identity on site `0`). -/
def leftShiftMap (S : Type*) [Fintype S] [DecidableEq S] :
    spinChainAlgebra S →⋆ₐ[ℂ] spinChainAlgebra S :=
  quasiLocalSpinMap succSiteEmbedding

theorem leftShiftMap_def (S : Type*) [Fintype S] [DecidableEq S] :
    leftShiftMap S = quasiLocalSpinMap succSiteEmbedding := by rfl

@[simp]
theorem leftShiftMap_embed (S : Type*) [Fintype S] [DecidableEq S] (Λ : Finset ℕ)
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    leftShiftMap S (quasiLocalSpinEmbed Λ x) =
      quasiLocalSpinEmbed (Λ.map succSiteEmbedding) (cstarSpinMapRegion succSiteEmbedding Λ x) :=
  quasiLocalSpinMap_embed succSiteEmbedding Λ x

/-! ### 2. Superoperator Trace, Partial Trace, and Projective State Sequences -/

/-- Superoperator trace
$\mathrm{Tr}(\Phi) = \sum_{k,l} \langle e_k \mid \Phi(|e_k\rangle\langle e_l|) \mid e_l \rangle$
for a linear map `Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ`. -/
def superopTrace {D : Type*} [Fintype D] [DecidableEq D]
    (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) : ℂ :=
  ∑ k : D, ∑ l : D, Φ (Matrix.single k l (1 : ℂ)) k l

theorem superopTrace_def {D : Type*} [Fintype D] [DecidableEq D]
    (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace Φ = ∑ k : D, ∑ l : D, Φ (Matrix.single k l (1 : ℂ)) k l := by rfl

@[simp]
theorem superopTrace_zero {D : Type*} [Fintype D] [DecidableEq D] :
    superopTrace (0 : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) = 0 := by
  simp [superopTrace_def]

@[simp]
theorem superopTrace_add {D : Type*} [Fintype D] [DecidableEq D]
    (Φ Ψ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace (Φ + Ψ) = superopTrace Φ + superopTrace Ψ := by
  simp [superopTrace_def, Finset.sum_add_distrib]

@[simp]
theorem superopTrace_smul {D : Type*} [Fintype D] [DecidableEq D]
    (c : ℂ) (Φ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace (c • Φ) = c * superopTrace Φ := by
  simp [superopTrace_def, Finset.mul_sum]

theorem superopTrace_sum {ι D : Type*} [Fintype D] [DecidableEq D] (s : Finset ι)
    (Φ : ι → Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace (∑ i ∈ s, Φ i) = ∑ i ∈ s, superopTrace (Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- For a single rank-one Kraus sandwich `M ↦ B * M * C`, the superoperator trace factors as
`B.trace * C.trace`. -/
@[simp]
theorem superopTrace_leftMul_rightMul {D : Type*} [Fintype D] [DecidableEq D]
    (B C : Matrix D D ℂ) :
    superopTrace
      { toFun := fun M ↦ B * M * C
        map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp } =
      B.trace * C.trace := by
  simp only [superopTrace_def, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Matrix.single_apply, Matrix.trace]
  have hinner : ∀ k l : D,
      (∑ x : D, (∑ x_1 : D, B k x_1 * (if k = x_1 ∧ l = x then 1 else 0)) * C x l) =
        B k k * C l l := fun k l ↦ by
    have hterm : ∀ x : D,
        (∑ x_1 : D, B k x_1 * (if k = x_1 ∧ l = x then (1 : ℂ) else 0)) =
          if l = x then B k k else 0 := fun x ↦ by
      by_cases hlx : l = x
      · subst hlx
        rw [Finset.sum_eq_single k]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      · simp [hlx]
    simp_rw [hterm]
    rw [Finset.sum_eq_single l]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  simp_rw [hinner, Matrix.diag_apply, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Entrywise expansion of `superopTrace (Φ.comp Ψ)` in the matrix-unit basis. -/
theorem superopTrace_comp {D : Type*} [Fintype D] [DecidableEq D]
    (Φ Ψ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace (Φ.comp Ψ) =
      ∑ k : D, ∑ l : D, ∑ a : D, ∑ b : D,
        Ψ (Matrix.single k l (1 : ℂ)) a b * Φ (Matrix.single a b (1 : ℂ)) k l := by
  rw [superopTrace_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LinearMap.comp_apply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Ψ (Matrix.single k l 1))]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsm : Matrix.single a b (Ψ (Matrix.single k l (1 : ℂ)) a b) =
      Ψ (Matrix.single k l (1 : ℂ)) a b • Matrix.single a b (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsm, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- Cyclicity `superopTrace (Φ.comp Ψ) = superopTrace (Ψ.comp Φ)` of superoperator trace. -/
theorem superopTrace_comp_comm {D : Type*} [Fintype D] [DecidableEq D]
    (Φ Ψ : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ) :
    superopTrace (Φ.comp Ψ) = superopTrace (Ψ.comp Φ) := by
  rw [superopTrace_comp, superopTrace_comp]
  let S_lhs : (D × D) → (D × D) → ℂ := fun ⟨k, l⟩ ⟨a, b⟩ ↦
    Ψ (Matrix.single k l (1 : ℂ)) a b * Φ (Matrix.single a b (1 : ℂ)) k l
  have h1 : (∑ k : D, ∑ l : D, ∑ a : D, ∑ b : D,
      Ψ (Matrix.single k l (1 : ℂ)) a b * Φ (Matrix.single a b (1 : ℂ)) k l) =
      ∑ p : D × D, ∑ q : D × D, S_lhs p q := by
    simp only [S_lhs, Fintype.sum_prod_type]
  have h2 : (∑ k : D, ∑ l : D, ∑ a : D, ∑ b : D,
      Φ (Matrix.single k l (1 : ℂ)) a b * Ψ (Matrix.single a b (1 : ℂ)) k l) =
      ∑ q : D × D, ∑ p : D × D, S_lhs p q := by
    simp only [S_lhs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [h1, h2, Finset.sum_comm]

/-- Normalized partial trace `Tr_{n]}` mapping `prefixLocalAlgebra S (n + k)` onto
`prefixLocalAlgebra S n`. -/
def localPartialTrace (S : Type*) [Fintype S] (n k : ℕ) :
    prefixLocalAlgebra S (n + k) →ₚ[ℂ] prefixLocalAlgebra S n :=
  cstarSpinExpectation (prefixRegion_mono (Nat.le_add_right n k))

theorem localPartialTrace_def (S : Type*) [Fintype S] (n k : ℕ) :
    localPartialTrace S n k =
      cstarSpinExpectation (prefixRegion_mono (Nat.le_add_right n k)) := by rfl

@[simp]
theorem localPartialTrace_inclusion (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S]
    (n k : ℕ) (x : prefixLocalAlgebra S n) :
    localPartialTrace S n k (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right n k)) x) =
      x :=
  cstarSpinExpectation_cstarSpinInclusion _ x

private def tailComplementEquiv (n k : ℕ) :
    {i : prefixRegion (n + k) // (i : ℕ) ∉ prefixRegion n} ≃ Finset.Ico n (n + k) where
  toFun i := ⟨i.1.1, Finset.mem_Ico.mpr
    ⟨not_lt.mp (by simpa [mem_prefixRegion] using i.2), mem_prefixRegion.mp i.1.2⟩⟩
  invFun j := ⟨⟨j.1, mem_prefixRegion.mpr (Finset.mem_Ico.mp j.2).2⟩,
    by simpa [mem_prefixRegion] using (Finset.mem_Ico.mp j.2).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_tailComplement_fun (S : Type*) [Fintype S] (n k : ℕ) :
    Fintype.card ({i : prefixRegion (n + k) // (i : ℕ) ∉ prefixRegion n} → S) =
      (Fintype.card S) ^ k := by
  rw [Fintype.card_fun, Fintype.card_congr (tailComplementEquiv n k),
    Fintype.card_coe, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Defining tensor-product evaluation `\eqref{eq_Trn}` for `localPartialTrace`:
$\mathrm{Tr}_{n]}(X_{[0,n)} \otimes Y_{[n,n+k)}) =
X_{[0,n)} \, \mathrm{Tr}_{\mathrm{norm}}(Y_{[n,n+k)})$
with normalized trace factor $|S|^{-k}\,\mathrm{Tr}(Y_{[n,n+k)})$. -/
theorem localPartialTrace_inclusion_mul_inclusion {S : Type*} [Fintype S] [DecidableEq S]
    (n k : ℕ) (X : prefixLocalAlgebra S n)
    (Y : CStarMatrix (Finset.Ico n (n + k) → S) (Finset.Ico n (n + k) → S) ℂ) :
    localPartialTrace S n k
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right n k)) X *
          cstarSpinInclusion (fun _ hi ↦ mem_prefixRegion.mpr (Finset.mem_Ico.mp hi).2) Y) =
      (((Fintype.card S : ℂ) ^ k)⁻¹ * (CStarMatrix.ofMatrix.symm Y).trace) • X := by
  let hPref := prefixRegion_mono (Nat.le_add_right n k)
  let hTail : Finset.Ico n (n + k) ⊆ prefixRegion (n + k) :=
    fun _ hi ↦ mem_prefixRegion.mpr (Finset.mem_Ico.mp hi).2
  apply CStarMatrix.ofMatrix.symm.injective
  rw [localPartialTrace_def, ofMatrix_symm_cstarSpinExpectation]
  have hmul : CStarMatrix.ofMatrix.symm
      (cstarSpinInclusion hPref X * cstarSpinInclusion hTail Y) =
      TauCeti.QuantumSpin.inclusion hPref (CStarMatrix.ofMatrix.symm X) *
        TauCeti.QuantumSpin.inclusion hTail (CStarMatrix.ofMatrix.symm Y) := by
    change CStarMatrix.ofMatrixStarAlgEquiv.symm
        (cstarSpinInclusion hPref X * cstarSpinInclusion hTail Y) = _
    rw [map_mul]
    change CStarMatrix.ofMatrix.symm (cstarSpinInclusion hPref X) *
        CStarMatrix.ofMatrix.symm (cstarSpinInclusion hTail Y) = _
    rw [ofMatrix_symm_cstarSpinInclusion, ofMatrix_symm_cstarSpinInclusion]
  have hsm : CStarMatrix.ofMatrix.symm
      ((((Fintype.card S : ℂ) ^ k)⁻¹ * (CStarMatrix.ofMatrix.symm Y).trace) • X) =
      (((Fintype.card S : ℂ) ^ k)⁻¹ * (CStarMatrix.ofMatrix.symm Y).trace) •
        CStarMatrix.ofMatrix.symm X := by
    change CStarMatrix.ofMatrixStarAlgEquiv.symm _ = _
    rw [map_smul]
    rfl
  rw [hmul, hsm, TauCeti.QuantumSpin.expectation_inclusion_mul]
  suffices h : TauCeti.QuantumSpin.expectation hPref
      (TauCeti.QuantumSpin.inclusion hTail (CStarMatrix.ofMatrix.symm Y)) =
      (((Fintype.card S : ℂ) ^ k)⁻¹ * (CStarMatrix.ofMatrix.symm Y).trace) • 1 by
    rw [h, Matrix.mul_smul, Matrix.mul_one]
  rw [TauCeti.QuantumSpin.expectation_apply, card_tailComplement_fun]
  have hpt : TauCeti.QuantumSpin.partialTrace hPref
      (TauCeti.QuantumSpin.inclusion hTail (CStarMatrix.ofMatrix.symm Y)) =
      (CStarMatrix.ofMatrix.symm Y).trace • 1 := by
    ext σ₀ τ₀
    rw [TauCeti.QuantumSpin.partialTrace_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [TauCeti.QuantumSpin.inclusion_apply]
    have hagree : ∀ ζ : {i : prefixRegion (n + k) // (i : ℕ) ∉ prefixRegion n} → S,
        (∀ i : prefixRegion (n + k), (i : ℕ) ∉ Finset.Ico n (n + k) →
          (TauCeti.QuantumSpin.configurationEquiv hPref).symm (σ₀, ζ) i =
            (TauCeti.QuantumSpin.configurationEquiv hPref).symm (τ₀, ζ) i) ↔
          σ₀ = τ₀ := fun ζ ↦ by
      refine ⟨fun H ↦ funext fun j ↦ ?_, fun hst i _ ↦ ?_⟩
      · have hnot : (j : ℕ) ∉ Finset.Ico n (n + k) := by
          simp [Finset.mem_Ico, mem_prefixRegion.mp j.2]
        have hj := H ⟨j.1, hPref j.2⟩ hnot
        have hm := j.2
        rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hPref _ hm,
          TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem hPref _ hm] at hj
        exact hj
      · subst hst; rfl
    by_cases hst : σ₀ = τ₀
    · subst hst
      rw [Finset.sum_congr rfl fun ζ _ ↦ ite_eq_left ((hagree ζ).mpr rfl),
        Matrix.one_apply_eq, mul_one]
      let eConf : (Finset.Ico n (n + k) → S) ≃
          ({i : prefixRegion (n + k) // (i : ℕ) ∉ prefixRegion n} → S) :=
        Equiv.arrowCongr (tailComplementEquiv n k).symm (Equiv.refl S)
      rw [← Equiv.sum_comp eConf]
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun ρ _ ↦ congrArg₂ (CStarMatrix.ofMatrix.symm Y) ?_ ?_ <;>
        · ext j
          have hnot : (j : ℕ) ∉ prefixRegion n := by
            simpa [mem_prefixRegion] using (Finset.mem_Ico.mp j.2).1
          change (TauCeti.QuantumSpin.configurationEquiv hPref).symm
            (σ₀, fun i ↦ ρ (tailComplementEquiv n k i)) ⟨j.1, hTail j.2⟩ = ρ j
          rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem hPref _ hnot]
          rfl
    · rw [Finset.sum_eq_zero fun ζ _ ↦ ite_eq_right ((hagree ζ).not.mpr hst),
        Matrix.one_apply_ne hst, mul_zero]
  rw [hpt, smul_smul, Nat.cast_pow]

/-- Contradiction witness for `main.tex` lines 169–175: defining `\eqref{eq_Trn}` using the
unnormalized trace $\mathrm{Tr}(X) = \sum_i \langle i \mid X \mid i \rangle$ yields
$\mathrm{Tr}_{n]}(\mathrm{id}) = |S|^k \mathrm{id} \ne \mathrm{id}$ for $|S| \ge 2, k \ge 1$. -/
theorem unnormalized_partialTrace_one_ne {S : Type*} [Fintype S] [DecidableEq S]
    (hS : 1 < Fintype.card S) (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ((CStarMatrix.ofMatrix.symm
        (1 : CStarMatrix (Finset.Ico n (n + k) → S) (Finset.Ico n (n + k) → S) ℂ)).trace •
        (1 : prefixLocalAlgebra S n)) ≠
      localPartialTrace S n k 1 := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  intro heq
  have h1 : localPartialTrace S n k (1 : prefixLocalAlgebra S (n + k)) = 1 := by
    simpa only [map_one] using localPartialTrace_inclusion S n k 1
  rw [h1] at heq
  let σ₀ : prefixRegion n → S := fun _ ↦ Classical.arbitrary S
  have hentry := congrArg (fun M : prefixLocalAlgebra S n ↦ M σ₀ σ₀) heq
  have h1m : CStarMatrix.ofMatrix.symm
      (1 : CStarMatrix (Finset.Ico n (n + k) → S) (Finset.Ico n (n + k) → S) ℂ) = 1 :=
    map_one CStarMatrix.ofMatrixStarAlgEquiv.symm
  simp only [CStarMatrix.smul_apply, CStarMatrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  rw [h1m, Matrix.trace_one, Fintype.card_fun, Fintype.card_coe, Nat.card_Ico,
    Nat.add_sub_cancel_left] at hentry
  have hpow_nat : 1 < (Fintype.card S) ^ k := one_lt_pow₀ hS hk.ne'
  exact hpow_nat.ne' (Nat.cast_injective (R := ℂ) (by simpa using hentry))

/-- Projectivity of a sequence of algebraic states `(φ n)_n` on `prefixLocalAlgebra S n`,
matching Definition `\label{def-const}` of the paper. -/
def IsProjectiveStateSeq {S : Type*} [Fintype S] [DecidableEq S]
    (φ : ∀ n : ℕ, WeakDual ℂ (prefixLocalAlgebra S n)) : Prop :=
  IsProjectiveSpinStateSeq (L := ℕ) (S := S) prefixRegion_mono φ

theorem isProjectiveStateSeq_def {S : Type*} [Fintype S] [DecidableEq S]
    (φ : ∀ n : ℕ, WeakDual ℂ (prefixLocalAlgebra S n)) :
    IsProjectiveStateSeq φ = IsProjectiveSpinStateSeq prefixRegion_mono φ := by rfl

@[simp, grind =]
theorem isProjectiveStateSeq_iff {S : Type*} [Fintype S] [DecidableEq S]
    {φ : ∀ n : ℕ, WeakDual ℂ (prefixLocalAlgebra S n)} :
    IsProjectiveStateSeq φ ↔
      (∀ n : ℕ, φ n ∈ TauCeti.stateSpace (prefixLocalAlgebra S n)) ∧
        ∀ (n : ℕ) (x : prefixLocalAlgebra S n),
          φ (n + 1) (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ n)) x) = φ n x :=
  isProjectiveSpinStateSeq_iff prefixRegion_mono φ

/-- Unique global state on `spinChainAlgebra S` extending a projective sequence of local states. -/
def IsProjectiveStateSeq.projectiveState {S : Type*} [Fintype S] [DecidableEq S]
    {φ : ∀ n : ℕ, WeakDual ℂ (prefixLocalAlgebra S n)} (hφ : IsProjectiveStateSeq φ) :
    WeakDual ℂ (spinChainAlgebra S) :=
  projectiveSpinState prefixRegion_mono prefixRegion_covering hφ

@[simp]
theorem IsProjectiveStateSeq.projectiveState_embed {S : Type*} [Fintype S] [DecidableEq S]
    {φ : ∀ n : ℕ, WeakDual ℂ (prefixLocalAlgebra S n)} (hφ : IsProjectiveStateSeq φ)
    (n : ℕ) (x : prefixLocalAlgebra S n) :
    hφ.projectiveState (quasiLocalSpinEmbed (prefixRegion n) x) = φ n x :=
  projectiveSpinState_embed prefixRegion_mono prefixRegion_covering hφ n x

theorem IsProjectiveStateSeq.projectiveState_mem_stateSpace {S : Type*} [Fintype S]
    [DecidableEq S] [Nonempty S] {φ : ∀ n : ℕ, WeakDual ℂ (prefixLocalAlgebra S n)}
    (hφ : IsProjectiveStateSeq φ) :
    hφ.projectiveState ∈ TauCeti.stateSpace (spinChainAlgebra S) :=
  projectiveSpinState_mem_stateSpace prefixRegion_mono prefixRegion_covering hφ

/-- Markov operator $\mathcal{T} : \mathcal{B}(\mathcal{H}') \to \mathcal{B}(\mathcal{H})$
(Definition 2.2, `main.tex` lines 187–194): Hilbert–Schmidt dual `Matrix.adjointMap Φ` of
$\Phi : \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{H}')$. -/
def markovOperator {m n : Type*} [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
  Matrix.adjointMap Φ

theorem markovOperator_def {m n : Type*} [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    markovOperator Φ = Matrix.adjointMap Φ := by rfl

@[simp]
theorem markovOperator_apply {m n : Type*} [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix n n ℂ) :
    markovOperator Φ A = Matrix.adjointMap Φ A := by rfl

/-- Hilbert–Schmidt duality for `markovOperator`:
$\mathrm{Tr}(\mathcal{T}(A)\,\rho) = \mathrm{Tr}(A\,\Phi(\rho))$. -/
theorem trace_markovOperator_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix n n ℂ) (ρ : Matrix m m ℂ) :
    (markovOperator Φ A * ρ).trace = (A * Φ ρ).trace :=
  Matrix.trace_mul_adjointMap_eq Φ A ρ

/-- Positivity of `markovOperator Φ` whenever `Φ` is positive. -/
theorem isPositiveMap_markovOperator {m n : Type*} [Finite m] [DecidableEq m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : Matrix.IsPositiveMap Φ) :
    Matrix.IsPositiveMap (markovOperator Φ) :=
  hΦ.adjointMap

/-- Unitality $\mathcal{T}(I) = I$ of the Markov operator dual to a trace-preserving map. -/
theorem markovOperator_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : Matrix.IsTracePreservingMap Φ) :
    markovOperator Φ 1 = 1 :=
  hΦ.adjointMap_one

/-- Tensor-extension commutation for `Matrix.adjointMap`:
`(id ⊗ Φ†) = (id ⊗ Φ)†`. -/
theorem idTensorMap_adjointMap {ι m n : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq m]
    [Fintype n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix.idTensorMap ι (Matrix.adjointMap Φ) = Matrix.adjointMap (Matrix.idTensorMap ι Φ) := by
  ext1 P
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, Matrix.adjointMap_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply]
  symm
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [show (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (b, ·) (a, ·) =
        Matrix.single j i (1 : ℂ) from by ext u v; simp [Matrix.single_apply]]
    · intro d _ hdb
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [show (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (d, ·) (a, ·) = 0 from by
        ext u v; simp only [Matrix.submatrix_apply, Matrix.single_apply, Matrix.zero_apply,
          ite_eq_right_iff]; exact fun ⟨h1, _⟩ ↦ absurd (congrArg Prod.fst h1).symm hdb]
      simp
    · simp
  · intro c _ hca
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun d _ ↦
      Finset.sum_eq_zero fun q _ ↦ ?_
    rw [show (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (d, ·) (c, ·) = 0 from by
      ext u v; simp only [Matrix.submatrix_apply, Matrix.single_apply, Matrix.zero_apply,
        ite_eq_right_iff]; exact fun ⟨_, h2⟩ ↦ absurd (congrArg Prod.fst h2).symm hca]
    simp
  · simp

/-- Complete positivity of `markovOperator Φ` whenever `Φ` is completely positive. -/
theorem isCompletelyPositiveMap_markovOperator {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (markovOperator Φ) := by
  intro k
  rw [markovOperator_def, idTensorMap_adjointMap]
  exact (hΦ k).adjointMap

/-- Kraus evaluation of the Markov operator (`main.tex` lines 191–194): for
$\Phi(\rho) = \sum_i K_i \rho K_i^\dagger$, the dual acts as
$\mathcal{T}(A) = \sum_i K_i^\dagger A K_i$. -/
theorem markovOperator_krausChannel {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [Fintype n] (K : ι → Matrix n m ℂ) (A : Matrix n n ℂ) :
    markovOperator (Matrix.krausChannel K) A = ∑ i : ι, (K i)ᴴ * A * K i := by
  ext r s
  simp only [markovOperator_apply, Matrix.adjointMap_apply, Matrix.krausChannel_apply,
    Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single r (fun k _ hkr ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [Ne.symm hkr]) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  rw [Finset.sum_eq_single s (fun l _ hls ↦ by simp [Ne.symm hls])
    (fun hs ↦ absurd (Finset.mem_univ s) hs)]
  simp

/-! ### 3. MPS Tensors, State Vectors, Normalization, and Heisenberg Local States -/

section MPSSetup

/-- Ordered matrix product $A_{i_m}^{[m]} A_{i_{m+1}}^{[m+1]} \cdots A_{i_n}^{[n]}$ over sites
`k ∈ Finset.Icc m n`. Indexed recursively over lengths starting from `m` so site matrices compose
left-to-right in site order. -/
def mpsWord {S D : Type*} [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) : (m len : ℕ) → (ℕ → S) → Matrix D D ℂ
  | _, 0, _ => 1
  | m, len + 1, idx => A m (idx m) * mpsWord A (m + 1) len idx

@[simp]
theorem mpsWord_zero {S D : Type*} [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m : ℕ) (idx : ℕ → S) :
    mpsWord A m 0 idx = 1 := by rfl

@[simp]
theorem mpsWord_succ {S D : Type*} [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) (idx : ℕ → S) :
    mpsWord A m (len + 1) idx = A m (idx m) * mpsWord A (m + 1) len idx := by rfl

theorem mpsWord_add {S D : Type*} [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m a b : ℕ) (idx : ℕ → S) :
    mpsWord A m (a + b) idx = mpsWord A m a idx * mpsWord A (m + a) b idx := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, mpsWord_succ, mpsWord_succ, Matrix.mul_assoc, ih (m + 1),
      show m + 1 + a = m + (a + 1) from by omega]

theorem mpsWord_succ_right {S D : Type*} [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) (idx : ℕ → S) :
    mpsWord A m (len + 1) idx = mpsWord A m len idx * A (m + len) (idx (m + len)) := by
  simpa using mpsWord_add A m len 1 idx

theorem mpsWord_congr {S D : Type*} [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) {m len : ℕ} {idx₁ idx₂ : ℕ → S}
    (h : ∀ k, m ≤ k → k < m + len → idx₁ k = idx₂ k) :
    mpsWord A m len idx₁ = mpsWord A m len idx₂ := by
  induction len generalizing m with
  | zero => simp
  | succ len ih =>
    rw [mpsWord_succ, mpsWord_succ, h m (le_refl m) (by omega),
      ih (m := m + 1) fun k hk₁ hk₂ ↦ h k (by omega) (by omega)]

/-- Finite-configuration adapter `Fin n → S` extended to `ℕ → S` by an arbitrary fallback
outside `< n`, safe whenever restricted to `[0, n)`. -/
def extendFin {S : Type*} [Nonempty S] {n : ℕ} (f : Fin n → S) (k : ℕ) : S :=
  if h : k < n then f ⟨k, h⟩ else Classical.arbitrary S

@[simp]
theorem extendFin_lt {S : Type*} [Nonempty S] {n k : ℕ} (f : Fin n → S) (hk : k < n) :
    extendFin f k = f ⟨k, hk⟩ := dite_eq_left hk

/-- MPS coefficient $\mathrm{Tr}(A_{i_0}^{[0]} \cdots A_{i_{n-1}}^{[n-1]})$ for a finite site
configuration `f : Fin n → S`. -/
def mpsAmplitude {S D : Type*} [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) (f : Fin n → S) : ℂ :=
  (mpsWord A 0 n (extendFin f)).trace

theorem mpsAmplitude_def {S D : Type*} [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) (f : Fin n → S) :
    mpsAmplitude A n f = (mpsWord A 0 n (extendFin f)).trace := by rfl

/-- Finite MPS vector $|\Psi_n\rangle \in \mathbb{C}^{S^{\{0,\dots,n-1\}}}$ (`EuclideanSpace ℂ`)
with amplitudes $\mathrm{Tr}(A_{i_0}^{[0]} \cdots A_{i_{n-1}}^{[n-1]})$. -/
def mpsStateVec {S D : Type*} [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) : EuclideanSpace ℂ (prefixRegion n → S) :=
  (WithLp.equiv 2 ((prefixRegion n → S) → ℂ)).symm fun σ ↦
    mpsAmplitude A n (prefixConfigEquiv S n σ)

@[simp]
theorem mpsStateVec_apply {S D : Type*} [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) (σ : prefixRegion n → S) :
    (mpsStateVec A n).ofLp σ = mpsAmplitude A n (prefixConfigEquiv S n σ) := by
  simp [mpsStateVec]

/-- Right-canonical MPS gauge condition `\label{eq_sumAkAkd1}`:
$\sum_{i} A_i^{[k]} A_i^{[k]\dagger} = I_D$ for every site $k$. -/
def SatisfiesMPSGauge {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) : Prop :=
  ∀ k : ℕ, (∑ i : S, A k i * (A k i)ᴴ) = 1

theorem satisfiesMPSGauge_def {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) :
    SatisfiesMPSGauge A = ∀ k : ℕ, (∑ i : S, A k i * (A k i)ᴴ) = 1 := by rfl

@[simp, grind =]
theorem satisfiesMPSGauge_iff {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} :
    SatisfiesMPSGauge A ↔ ∀ k : ℕ, (∑ i : S, A k i * (A k i)ᴴ) = 1 := by rfl

/-- MPS normalization constant $\mathcal{N}(n) = \langle \Psi_n | \Psi_n \rangle =
\sum_{i_0,\dots,i_{n-1}} |\mathrm{Tr}(A_{i_0}^{[0]} \cdots A_{i_{n-1}}^{[n-1]})|^2$. -/
def mpsNormConst {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) : ℝ :=
  ∑ f : Fin n → S, ‖mpsAmplitude A n f‖ ^ 2

theorem mpsNormConst_def {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) :
    mpsNormConst A n = ∑ f : Fin n → S, ‖mpsAmplitude A n f‖ ^ 2 := by rfl

theorem mpsNormConst_nonneg {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) : 0 ≤ mpsNormConst A n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Hilbert-space inner product $\langle \Psi_n | \Psi_n \rangle$ equals
`((mpsNormConst A n : ℝ) : ℂ)`. -/
theorem inner_mpsStateVec_self {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) :
    inner ℂ (mpsStateVec A n) (mpsStateVec A n) = ((mpsNormConst A n : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ σ : prefixRegion n → S,
      inner ℂ ((mpsStateVec A n).ofLp σ) ((mpsStateVec A n).ofLp σ) =
        ((‖mpsAmplitude A n (prefixConfigEquiv S n σ)‖ ^ 2 : ℝ) : ℂ) := fun σ ↦ by
    rw [mpsStateVec_apply, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum]
  congr 1
  exact (Equiv.sum_comp (prefixConfigEquiv S n) fun f ↦ ‖mpsAmplitude A n f‖ ^ 2).trans
    (mpsNormConst_def A n).symm

/-- Raw expectation value $\langle \Psi_{n+1} | X \otimes I_{n+1} | \Psi_{n+1} \rangle$ for a
local observable `X : prefixLocalAlgebra S n`. -/
def mpsLocalExpectationNum {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) (X : prefixLocalAlgebra S n) : ℂ :=
  inner ℂ (mpsStateVec A (n + 1))
    ((WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm <|
      CStarMatrix.ofMatrix.symm
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ n)) X) *ᵥ
        (mpsStateVec A (n + 1)).ofLp)

/-- Heisenberg-picture local linear functional `\label{eq_varphi}` on `prefixLocalAlgebra S n`:
$\varphi_n(X) = \frac{\langle \Psi_{n+1} | X \otimes \mathrm{id}_{n+1} | \Psi_{n+1}\rangle}
{\mathcal{N}(n+1)}$. -/
def mpsHeisenbergFunctional {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) : prefixLocalAlgebra S n →ₗ[ℂ] ℂ where
  toFun X := mpsLocalExpectationNum A n X / ((mpsNormConst A (n + 1) : ℝ) : ℂ)
  map_add' X Y := by
    let incl := cstarSpinInclusion (S := S) (prefixRegion_mono (Nat.le_succ n))
    let v := (mpsStateVec A (n + 1)).ofLp
    have hadd : CStarMatrix.ofMatrix.symm (incl (X + Y)) =
        CStarMatrix.ofMatrix.symm (incl X) + CStarMatrix.ofMatrix.symm (incl Y) := by
      rw [map_add]; rfl
    have heq : (WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm
          (CStarMatrix.ofMatrix.symm (incl (X + Y)) *ᵥ v) =
        (WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm
          (CStarMatrix.ofMatrix.symm (incl X) *ᵥ v) +
        (WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm
          (CStarMatrix.ofMatrix.symm (incl Y) *ᵥ v) := by
      rw [hadd, Matrix.add_mulVec]; rfl
    simp only [mpsLocalExpectationNum]
    rw [heq, inner_add_right, add_div]
  map_smul' c X := by
    let incl := cstarSpinInclusion (S := S) (prefixRegion_mono (Nat.le_succ n))
    let v := (mpsStateVec A (n + 1)).ofLp
    have hsm : CStarMatrix.ofMatrix.symm (incl (c • X)) =
        c • CStarMatrix.ofMatrix.symm (incl X) := by
      rw [map_smul]; rfl
    have heq : (WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm
          (CStarMatrix.ofMatrix.symm (incl (c • X)) *ᵥ v) =
        c • (WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm
          (CStarMatrix.ofMatrix.symm (incl X) *ᵥ v) := by
      rw [hsm, Matrix.smul_mulVec]; rfl
    simp only [mpsLocalExpectationNum, RingHom.id_apply, smul_eq_mul]
    rw [heq, inner_smul_right, mul_div_assoc]

theorem mpsHeisenbergFunctional_apply {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) (X : prefixLocalAlgebra S n) :
    mpsHeisenbergFunctional A n X =
      mpsLocalExpectationNum A n X / ((mpsNormConst A (n + 1) : ℝ) : ℂ) := by rfl

/-- Bounded weak-dual promotion of `mpsHeisenbergFunctional A n` on the finite-dimensional
matrix $C^*$-algebra `prefixLocalAlgebra S n`. -/
def mpsHeisenbergState {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) : WeakDual ℂ (prefixLocalAlgebra S n) :=
  let toMat : prefixLocalAlgebra S n →L[ℂ] Matrix (prefixRegion n → S) (prefixRegion n → S) ℂ :=
    CStarMatrix.ofMatrixL.symm.toContinuousLinearMap
  let fMat : Matrix (prefixRegion n → S) (prefixRegion n → S) ℂ →L[ℂ] ℂ :=
    ((mpsHeisenbergFunctional A n).comp CStarMatrix.ofMatrixₗ.toLinearMap).toContinuousLinearMap
  StrongDual.toWeakDual (fMat.comp toMat)

@[simp]
theorem mpsHeisenbergState_apply {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (n : ℕ) (X : prefixLocalAlgebra S n) :
    mpsHeisenbergState A n X = mpsHeisenbergFunctional A n X := by
  change (((mpsHeisenbergFunctional A n).comp CStarMatrix.ofMatrixₗ.toLinearMap)
    (CStarMatrix.ofMatrixL.symm X)) = mpsHeisenbergFunctional A n X
  rw [LinearMap.comp_apply]
  exact congrArg (mpsHeisenbergFunctional A n) (CStarMatrix.ofMatrix.apply_symm_apply X)

/-- Every nondegenerate Heisenberg-picture MPS functional (`0 < mpsNormConst A (n + 1)`) lies in
the local state space `TauCeti.stateSpace (prefixLocalAlgebra S n)`. -/
theorem mpsHeisenbergState_mem_stateSpace {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} {n : ℕ} (hpos : 0 < mpsNormConst A (n + 1)) :
    mpsHeisenbergState A n ∈ TauCeti.stateSpace (prefixLocalAlgebra S n) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun X hX ↦ ?_, ?_⟩
  · have hX_psd : (CStarMatrix.ofMatrix.symm
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ n)) X)).PosSemidef := by
      rw [← cstarMatrix_nonneg_iff_posSemidef]
      exact map_nonneg (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ n))) hX
    have hnum_nn : 0 ≤ mpsLocalExpectationNum A n X := by
      rw [mpsLocalExpectationNum, PiLp.inner_apply]
      have hdot : (∑ σ : prefixRegion (n + 1) → S,
          inner ℂ ((mpsStateVec A (n + 1)).ofLp σ)
            (((WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm
              (CStarMatrix.ofMatrix.symm
                (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ n)) X) *ᵥ
                (mpsStateVec A (n + 1)).ofLp)).ofLp σ)) =
          star (mpsStateVec A (n + 1)).ofLp ⬝ᵥ
            (CStarMatrix.ofMatrix.symm
              (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ n)) X) *ᵥ
              (mpsStateVec A (n + 1)).ofLp) := by
        simp only [RCLike.inner_apply, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [mul_comm]; rfl
      rw [hdot]
      exact hX_psd.dotProduct_mulVec_nonneg (mpsStateVec A (n + 1)).ofLp
    rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, RCLike.nonneg_iff]
    have hden_pos : (0 : ℝ) < mpsNormConst A (n + 1) := hpos
    obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp hnum_nn
    simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hre him ⊢
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.im_mul_ofReal, him,
      zero_mul]
    exact ⟨mul_nonneg hre (inv_nonneg.mpr hden_pos.le), rfl⟩
  · rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply]
    have hone : mpsLocalExpectationNum A n 1 = ((mpsNormConst A (n + 1) : ℝ) : ℂ) := by
      rw [mpsLocalExpectationNum, map_one]
      have hvec : (WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).symm
          (CStarMatrix.ofMatrix.symm (1 : prefixLocalAlgebra S (n + 1)) *ᵥ
            (mpsStateVec A (n + 1)).ofLp) =
          mpsStateVec A (n + 1) := by
        apply (WithLp.equiv 2 ((prefixRegion (n + 1) → S) → ℂ)).injective
        change ((1 : Matrix (prefixRegion (n + 1) → S) (prefixRegion (n + 1) → S) ℂ) *ᵥ
          (mpsStateVec A (n + 1)).ofLp) = (mpsStateVec A (n + 1)).ofLp
        rw [Matrix.one_mulVec]
      rw [hvec, inner_mpsStateVec_self]
    rw [hone, div_self]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Infinite-volume MPS convergence predicate `\label{eq-philim}`: `φ_inf` is a state on
`spinChainAlgebra S` and `localSpinStateExtend (prefixRegion n) (mpsHeisenbergState A n) ...`
converges weak-* to `φ_inf` (equivalently pointwise on every local algebra
`prefixLocalAlgebra S N`). -/
def IsInfiniteVolumeMPS {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (φ_inf : WeakDual ℂ (spinChainAlgebra S)) : Prop :=
  φ_inf ∈ TauCeti.stateSpace (spinChainAlgebra S) ∧
    ∀ (N : ℕ) (X : prefixLocalAlgebra S N),
      Tendsto (fun n : ℕ ↦
          mpsHeisenbergState A (N + n)
            (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X))
        atTop (𝓝 (φ_inf (quasiLocalSpinEmbed (prefixRegion N) X)))

theorem isInfiniteVolumeMPS_def {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (φ_inf : WeakDual ℂ (spinChainAlgebra S)) :
    IsInfiniteVolumeMPS A φ_inf =
      (φ_inf ∈ TauCeti.stateSpace (spinChainAlgebra S) ∧
        ∀ (N : ℕ) (X : prefixLocalAlgebra S N),
          Tendsto (fun n : ℕ ↦
              mpsHeisenbergState A (N + n)
                (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X))
            atTop (𝓝 (φ_inf (quasiLocalSpinEmbed (prefixRegion N) X)))) := by rfl

private theorem mpsHeisenbergState_add_comm {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) (N n : ℕ)
    (X : prefixLocalAlgebra S N) :
    mpsHeisenbergState A (n + N)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_left N n)) X) =
      mpsHeisenbergState A (N + n)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X) := by
  have hgen : ∀ (k : ℕ) (hk : N ≤ k) (heq : k = N + n),
      mpsHeisenbergState A k (cstarSpinInclusion (prefixRegion_mono hk) X) =
        mpsHeisenbergState A (N + n)
          (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X) := by
    rintro k hk rfl; rfl
  exact hgen (n + N) (Nat.le_add_left N n) (Nat.add_comm n N)

/-- Weak-* convergence on `TauCeti.stateSpace (spinChainAlgebra S)` of canonical local extensions
`localSpinStateExtend` implies `IsInfiniteVolumeMPS` and vice versa when all finite-volume states
are normalized states (`0 < mpsNormConst A (n + 1)`). -/
theorem isInfiniteVolumeMPS_iff_tendsto_weakStar {S D : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} (hpos : ∀ n : ℕ, 0 < mpsNormConst A (n + 1))
    {φ_inf : WeakDual ℂ (spinChainAlgebra S)}
    (hφ_inf : φ_inf ∈ TauCeti.stateSpace (spinChainAlgebra S)) :
    IsInfiniteVolumeMPS A φ_inf ↔
      Tendsto (fun n : ℕ ↦
          localSpinStateExtend (prefixRegion n) (mpsHeisenbergState A n)
            (mpsHeisenbergState_mem_stateSpace (hpos n)))
        atTop (𝓝 φ_inf) := by
  rw [tendsto_stateSpace_quasiLocalSpin_iff prefixRegion_mono prefixRegion_covering
    (fun n ↦ localSpinStateExtend_mem_stateSpace _ _ _) hφ_inf]
  have hcongr_embed : ∀ (N : ℕ) (X : prefixLocalAlgebra S N) (n : ℕ),
      localSpinStateExtend (prefixRegion (n + N)) (mpsHeisenbergState A (n + N))
        (mpsHeisenbergState_mem_stateSpace (hpos (n + N)))
        (quasiLocalSpinEmbed (prefixRegion N) X) =
      mpsHeisenbergState A (N + n)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X) := by
    intro N X n
    rw [localSpinStateExtend_embed_of_subset (prefixRegion_mono (Nat.le_add_left N n)),
      mpsHeisenbergState_add_comm]
  refine ⟨fun h N X ↦ ?_, fun h ↦ ⟨hφ_inf, fun N X ↦ ?_⟩⟩
  · have ht := h.2 N X
    have hshift : Tendsto (fun n : ℕ ↦
        localSpinStateExtend (prefixRegion (n + N)) (mpsHeisenbergState A (n + N))
          (mpsHeisenbergState_mem_stateSpace (hpos (n + N)))
          (quasiLocalSpinEmbed (prefixRegion N) X))
        atTop (𝓝 (φ_inf (quasiLocalSpinEmbed (prefixRegion N) X))) :=
      ht.congr fun n ↦ (hcongr_embed N X n).symm
    exact (tendsto_add_atTop_iff_nat N).mp hshift
  · have ht := (h N X).comp (tendsto_add_atTop_nat N)
    exact ht.congr fun n ↦ hcongr_embed N X n

/-! ### 4. Site CP Maps and Observable Transfer Operators -/

/-- Completely positive map `\label{eq-Phin}` at site `k`:
$\Phi_k(M) = \sum_{i \in S} A_i^{[k]\dagger} M A_i^{[k]}$. -/
def siteCPMap {S D : Type*} [Fintype S] [Fintype D]
    (A : ℕ → S → Matrix D D ℂ) (k : ℕ) : Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ :=
  Matrix.krausChannel fun i : S ↦ (A k i)ᴴ

theorem siteCPMap_def {S D : Type*} [Fintype S] [Fintype D]
    (A : ℕ → S → Matrix D D ℂ) (k : ℕ) :
    siteCPMap A k = Matrix.krausChannel fun i : S ↦ (A k i)ᴴ := by rfl

@[simp]
theorem siteCPMap_apply {S D : Type*} [Fintype S] [Fintype D]
    (A : ℕ → S → Matrix D D ℂ) (k : ℕ) (M : Matrix D D ℂ) :
    siteCPMap A k M = ∑ i : S, (A k i)ᴴ * M * A k i := by
  simp [siteCPMap_def]

theorem isCompletelyPositiveMap_siteCPMap {S D : Type*} [Fintype S] [Fintype D]
    (A : ℕ → S → Matrix D D ℂ) (k : ℕ) :
    Matrix.IsCompletelyPositiveMap (siteCPMap A k) := by
  intro m X hX
  let K : S → Matrix D D ℂ := fun i ↦ (A k i)ᴴ
  have hsum : Matrix.idTensorMap (Fin m) (siteCPMap A k) X =
      ∑ r : S, ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K r) * X *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K r)ᴴ := by
    ext ⟨a, p⟩ ⟨b, q⟩
    have hrow : ∀ r : S,
        (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K r) * X) (a, p) (b, q) =
          ∑ u : D, K r p u * X (a, u) (b, q) := fun r ↦ by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · simp
    simp only [Matrix.idTensorMap_apply, siteCPMap_apply, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, conjTranspose_apply, kronecker_apply, Matrix.one_apply,
      submatrix_apply, K]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp [Finset.sum_mul, mul_assoc]
    · intro d _ hdb; simp [hdb.symm]
    · simp
  rw [hsum]
  exact Matrix.posSemidef_sum Finset.univ fun r _ ↦
    hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K r)

/-- Under `SatisfiesMPSGauge A`, each site CP map `siteCPMap A k` is trace-preserving, hence a
quantum channel (`Matrix.IsQuantumChannel`). -/
theorem isQuantumChannel_siteCPMap {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} (hA : SatisfiesMPSGauge A) (k : ℕ) :
    Matrix.IsQuantumChannel (siteCPMap A k) := by
  refine Matrix.isQuantumChannel_krausChannel ?_
  simpa using hA k

/-- `siteCPMap A k` is the Markov operator dual to `Matrix.krausChannel (A k)`. -/
theorem siteCPMap_eq_markovOperator {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (k : ℕ) :
    siteCPMap A k = markovOperator (Matrix.krausChannel (A k)) := by
  ext M r s
  rw [siteCPMap_apply, markovOperator_krausChannel]

/-- `siteCPMap A k` equals `Matrix.adjointMap (Matrix.krausChannel (A k))`. -/
theorem siteCPMap_eq_adjointMap {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (k : ℕ) :
    siteCPMap A k = Matrix.adjointMap (Matrix.krausChannel (A k)) :=
  siteCPMap_eq_markovOperator A k

/-- Sequential site-map composition $\Phi_{m+\mathrm{len}-1} \circ \cdots \circ \Phi_m$ over `len`
sites starting at `m`. -/
def siteMapRegion {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) : (m len : ℕ) → (Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ)
  | _, 0 => LinearMap.id
  | m, len + 1 => (siteMapRegion A (m + 1) len).comp (siteCPMap A m)

@[simp]
theorem siteMapRegion_zero {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m : ℕ) :
    siteMapRegion A m 0 = LinearMap.id := by rfl

@[simp]
theorem siteMapRegion_succ {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) :
    siteMapRegion A m (len + 1) = (siteMapRegion A (m + 1) len).comp (siteCPMap A m) := by rfl

theorem siteMapRegion_add {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m a b : ℕ) :
    siteMapRegion A m (a + b) = (siteMapRegion A (m + a) b).comp (siteMapRegion A m a) := by
  induction a generalizing m with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, siteMapRegion_succ, siteMapRegion_succ, ih (m + 1),
      show m + 1 + a = m + (a + 1) from by omega, LinearMap.comp_assoc]

theorem siteMapRegion_succ_right {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) :
    siteMapRegion A m (len + 1) = (siteCPMap A (m + len)).comp (siteMapRegion A m len) := by
  simpa [siteMapRegion_succ] using siteMapRegion_add A m len 1

/-- Explicit multi-index Kraus sum expansion for `siteMapRegion`:
`siteMapRegion A m len M = ∑ f : Fin len → S, (mpsWord ...)^ᴴ * M * mpsWord ...`. -/
theorem siteMapRegion_apply_eq_sum {S D : Type*} [Fintype S] [Nonempty S] [Fintype D]
    [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) (M : Matrix D D ℂ) :
    siteMapRegion A m len M =
      ∑ f : Fin len → S,
        (mpsWord A m len (fun k ↦ extendFin f (k - m)))ᴴ * M *
          mpsWord A m len (fun k ↦ extendFin f (k - m)) := by
  induction len generalizing m M with
  | zero => simp [mpsWord_zero]
  | succ len ih =>
    rw [siteMapRegion_succ, LinearMap.comp_apply, siteCPMap_apply, map_sum]
    simp_rw [ih (m + 1)]
    let e : (S × (Fin len → S)) ≃ (Fin (len + 1) → S) :=
      { toFun := fun ⟨i, f⟩ ↦ Fin.cons i f
        invFun := fun g ↦ (g 0, Fin.tail g)
        left_inv := fun ⟨i, f⟩ ↦ by simp
        right_inv := fun g ↦ by simp }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change (mpsWord A (m + 1) len (fun k ↦ extendFin (Fin.tail g) (k - (m + 1))))ᴴ *
        ((A m (g 0))ᴴ * M * A m (g 0)) *
        mpsWord A (m + 1) len (fun k ↦ extendFin (Fin.tail g) (k - (m + 1))) =
      (mpsWord A m (len + 1) (fun k ↦ extendFin g (k - m)))ᴴ * M *
        mpsWord A m (len + 1) (fun k ↦ extendFin g (k - m))
    rw [mpsWord_succ]
    have hhead : extendFin g (m - m) = g 0 := by simp [extendFin_lt]
    have htail : mpsWord A (m + 1) len (fun k ↦ extendFin (Fin.tail g) (k - (m + 1))) =
        mpsWord A (m + 1) len (fun k ↦ extendFin g (k - m)) := by
      refine mpsWord_congr A fun k hk₁ hk₂ ↦ ?_
      have hsub₁ : k - (m + 1) < len := by omega
      have hsub₂ : k - m < len + 1 := by omega
      rw [extendFin_lt _ hsub₁, extendFin_lt _ hsub₂, Fin.tail_def]
      refine congrArg g (Fin.ext ?_)
      simp; omega
    rw [hhead, htail, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem isCompletelyPositiveMap_siteMapRegion {S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) :
    Matrix.IsCompletelyPositiveMap (siteMapRegion A m len) := by
  induction len generalizing m with
  | zero =>
    intro k X hX
    simpa [siteMapRegion_zero] using hX
  | succ len ih =>
    intro k X hX
    rw [siteMapRegion_succ, Matrix.idTensorMap_comp, LinearMap.comp_apply]
    exact (ih (m + 1)) k (isCompletelyPositiveMap_siteCPMap A m k hX)

theorem isQuantumChannel_siteMapRegion {S D : Type*} [Fintype S] [Fintype D] [DecidableEq D]
    {A : ℕ → S → Matrix D D ℂ} (hA : SatisfiesMPSGauge A) (m len : ℕ) :
    Matrix.IsQuantumChannel (siteMapRegion A m len) := by
  induction len generalizing m with
  | zero => exact Matrix.IsQuantumChannel.id
  | succ len ih =>
    rw [siteMapRegion_succ]
    exact (ih (m + 1)).comp (isQuantumChannel_siteCPMap hA m)

/-- Observable transfer operator `\label{eq-hatX}` on `Matrix D D ℂ` associated to an
observable `X : CStarMatrix (Fin len → S) (Fin len → S) ℂ` localized on `[m, m + len)`:
$\hat{X}(M) = \sum_{I,J} \langle I | X | J \rangle (A_I^{[m..m+\mathrm{len})})^\dagger M
A_J^{[m..m+\mathrm{len})}$. -/
def obsTransferOp {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ)
    (X : CStarMatrix (Fin len → S) (Fin len → S) ℂ) :
    Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ where
  toFun M := ∑ f : Fin len → S, ∑ g : Fin len → S,
    X f g • ((mpsWord A m len (fun k ↦ extendFin f (k - m)))ᴴ * M *
      mpsWord A m len (fun k ↦ extendFin g (k - m)))
  map_add' M₁ M₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ c, Finset.smul_sum,
      RingHom.id_apply]

theorem obsTransferOp_def {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ)
    (X : CStarMatrix (Fin len → S) (Fin len → S) ℂ) :
    obsTransferOp A m len X =
      { toFun := fun M ↦ ∑ f : Fin len → S, ∑ g : Fin len → S,
          X f g • ((mpsWord A m len (fun k ↦ extendFin f (k - m)))ᴴ * M *
            mpsWord A m len (fun k ↦ extendFin g (k - m)))
        map_add' := fun M₁ M₂ ↦ by
          simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c M ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm _ c, Finset.smul_sum,
            RingHom.id_apply] } := by rfl

@[simp]
theorem obsTransferOp_apply {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ)
    (X : CStarMatrix (Fin len → S) (Fin len → S) ℂ) (M : Matrix D D ℂ) :
    obsTransferOp A m len X M =
      ∑ f : Fin len → S, ∑ g : Fin len → S,
        X f g • ((mpsWord A m len (fun k ↦ extendFin f (k - m)))ᴴ * M *
          mpsWord A m len (fun k ↦ extendFin g (k - m))) := by rfl

@[simp]
theorem obsTransferOp_zero {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) :
    obsTransferOp A m len (0 : CStarMatrix (Fin len → S) (Fin len → S) ℂ) = 0 := by
  ext M a b; simp

theorem obsTransferOp_add {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ)
    (X Y : CStarMatrix (Fin len → S) (Fin len → S) ℂ) :
    obsTransferOp A m len (X + Y) = obsTransferOp A m len X + obsTransferOp A m len Y := by
  ext M a b
  simp [add_smul, Finset.sum_add_distrib]

theorem obsTransferOp_smul {S D : Type*} [Fintype S] [Nonempty S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (m len : ℕ)
    (c : ℂ) (X : CStarMatrix (Fin len → S) (Fin len → S) ℂ) :
    obsTransferOp A m len (c • X) = c • obsTransferOp A m len X := by
  ext M a b
  simp only [obsTransferOp_apply, CStarMatrix.smul_apply, smul_eq_mul, LinearMap.smul_apply,
    Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ mul_assoc c _ _

/-- Identity-observable identity (`main.tex` line 268): $\widehat{\mathrm{id}_{[m,m+\mathrm{len})}}
= \Phi_{m+\mathrm{len}-1} \circ \cdots \circ \Phi_m$. -/
@[simp]
theorem obsTransferOp_one {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype D] [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) (m len : ℕ) :
    obsTransferOp A m len 1 = siteMapRegion A m len := by
  ext M a b
  rw [obsTransferOp_apply, siteMapRegion_apply_eq_sum]
  have hrow : ∀ f : Fin len → S,
      (∑ g : Fin len → S,
        (1 : CStarMatrix (Fin len → S) (Fin len → S) ℂ) f g •
          ((mpsWord A m len (fun k ↦ extendFin f (k - m)))ᴴ * M *
            mpsWord A m len (fun k ↦ extendFin g (k - m)))) =
        (mpsWord A m len (fun k ↦ extendFin f (k - m)))ᴴ * M *
          mpsWord A m len (fun k ↦ extendFin f (k - m)) := fun f ↦ by
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hgf; simp [CStarMatrix.one_apply_ne (Ne.symm hgf)]
    · simp
  simp_rw [hrow]

/-- Index concatenation equivalence `Fin (a + b) → S ≃ (Fin a → S) × (Fin b → S)`. -/
def finAddFunEquiv (S : Type*) (a b : ℕ) :
    (Fin (a + b) → S) ≃ (Fin a → S) × (Fin b → S) where
  toFun h := (fun i ↦ h (Fin.castAdd b i), fun j ↦ h (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv h := funext (Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp))
  right_inv p := by
    ext <;> simp

@[simp]
theorem finAddFunEquiv_apply {S : Type*} {a b : ℕ} (h : Fin (a + b) → S) :
    finAddFunEquiv S a b h = (fun i ↦ h (Fin.castAdd b i), fun j ↦ h (Fin.natAdd a j)) := by rfl

@[simp]
theorem finAddFunEquiv_symm_apply {S : Type*} {a b : ℕ} (p : (Fin a → S) × (Fin b → S)) :
    (finAddFunEquiv S a b).symm p = Fin.append p.1 p.2 := by rfl

/-- Separated-region composition law correcting `main.tex` line 270:
for $X$ on $[m, m+a)$ and $Y$ on $[m+a, m+a+b)$, the transfer operator of $X \otimes Y$ is
$\hat{Y} \circ \hat{X}$ (note reversed composition order relative to the typo in `main.tex`). -/
theorem obsTransferOp_kron_eq_comp {S D : Type*} [Fintype S] [Nonempty S] [Fintype D]
    [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) (m a b : ℕ)
    (X : CStarMatrix (Fin a → S) (Fin a → S) ℂ)
    (Y : CStarMatrix (Fin b → S) (Fin b → S) ℂ) :
    obsTransferOp A m (a + b)
        (CStarMatrix.ofMatrix
          ((CStarMatrix.ofMatrix.symm X ⊗ₖ CStarMatrix.ofMatrix.symm Y).submatrix
            (finAddFunEquiv S a b) (finAddFunEquiv S a b))) =
      (obsTransferOp A (m + a) b Y).comp (obsTransferOp A m a X) := by
  ext M r s
  rw [obsTransferOp_apply, LinearMap.comp_apply, obsTransferOp_apply, obsTransferOp_apply]
  have heq_word : ∀ (f₁ : Fin a → S) (f₂ : Fin b → S),
      mpsWord A m (a + b) (fun k ↦ extendFin (Fin.append f₁ f₂) (k - m)) =
        mpsWord A m a (fun k ↦ extendFin f₁ (k - m)) *
          mpsWord A (m + a) b (fun k ↦ extendFin f₂ (k - (m + a))) := by
    intro f₁ f₂
    rw [mpsWord_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine mpsWord_congr A fun k hk₁ hk₂ ↦ ?_
      have hsub : k - m < a := by omega
      have hsub' : k - m < a + b := by omega
      rw [extendFin_lt _ hsub', extendFin_lt _ hsub]
      simpa using Fin.append_left f₁ f₂ ⟨k - m, hsub⟩
    · refine mpsWord_congr A fun k hk₁ hk₂ ↦ ?_
      have hsub : k - (m + a) < b := by omega
      have hsub' : k - m < a + b := by omega
      rw [extendFin_lt _ hsub', extendFin_lt _ hsub]
      have hid : (⟨k - m, hsub'⟩ : Fin (a + b)) = Fin.natAdd a ⟨k - (m + a), hsub⟩ := by
        apply Fin.ext; simp; omega
      rw [hid, Fin.append_right]
  let e : (Fin (a + b) → S) ≃ (Fin a → S) × (Fin b → S) := finAddFunEquiv S a b
  rw [← Equiv.sum_comp e.symm]
  simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (f₁ : Fin a → S) (f₂ : Fin b → S) (g₁ : Fin a → S) (g₂ : Fin b → S),
      ((CStarMatrix.ofMatrix.symm X ⊗ₖ CStarMatrix.ofMatrix.symm Y)
          (e (e.symm (f₁, f₂))) (e (e.symm (g₁, g₂))) *
        ((mpsWord A m (a + b) fun k ↦ extendFin (Fin.append f₁ f₂) (k - m))ᴴ * M *
          mpsWord A m (a + b) fun k ↦ extendFin (Fin.append g₁ g₂) (k - m)) r s) =
      ((Y f₂ g₂ • ((mpsWord A (m + a) b fun k ↦ extendFin f₂ (k - (m + a)))ᴴ *
        (X f₁ g₁ • ((mpsWord A m a fun k ↦ extendFin f₁ (k - m))ᴴ * M *
          mpsWord A m a fun k ↦ extendFin g₁ (k - m))) *
        mpsWord A (m + a) b fun k ↦ extendFin g₂ (k - (m + a)))) r s) := by
    intro f₁ f₂ g₁ g₂
    rw [e.apply_symm_apply, e.apply_symm_apply, heq_word f₁ f₂, heq_word g₁ g₂,
      Matrix.conjTranspose_mul, Matrix.kronecker_apply]
    simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    ring
  simp only [e, finAddFunEquiv_symm_apply, CStarMatrix.ofMatrix_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hterm ⊢
  simp_rw [hterm]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Normalization identity (`main.tex` line 262):
$\mathcal{N}(n) = \mathrm{Tr}(\Phi_{n-1} \circ \cdots \circ \Phi_0)$. -/
theorem mpsNormConst_eq_superopTrace {S D : Type*} [Fintype S] [Nonempty S] [Fintype D]
    [DecidableEq D] (A : ℕ → S → Matrix D D ℂ) (n : ℕ) :
    ((mpsNormConst A n : ℝ) : ℂ) = superopTrace (siteMapRegion A 0 n) := by
  have hnorm : ((mpsNormConst A n : ℝ) : ℂ) =
      ∑ f : Fin n → S,
        star ((mpsWord A 0 n (extendFin f)).trace) * (mpsWord A 0 n (extendFin f)).trace := by
    rw [mpsNormConst_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [mpsAmplitude_def, mul_comm, Complex.ofReal_pow]
    exact (Complex.mul_conj' (mpsWord A 0 n (extendFin f)).trace).symm
  rw [hnorm]
  have htr_word : ∀ f : Fin n → S,
      star ((mpsWord A 0 n (extendFin f)).trace) * (mpsWord A 0 n (extendFin f)).trace =
        (mpsWord A 0 n (extendFin f))ᴴ.trace * (mpsWord A 0 n (extendFin f)).trace := by
    intro f; rw [← Matrix.trace_conjTranspose]
  simp_rw [htr_word]
  have hlin : siteMapRegion A 0 n =
      ∑ f : Fin n → S,
        { toFun := fun M ↦
            (mpsWord A 0 n (extendFin f))ᴴ * M * mpsWord A 0 n (extendFin f)
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c M ↦ by simp } := by
    ext M r s
    rw [siteMapRegion_apply_eq_sum]
    simp
  rw [hlin, superopTrace_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact (superopTrace_leftMul_rightMul _ _).symm

/-- Non-equality witness for `main.tex` line 270 under the standing gauge condition
`\eqref{eq_sumAkAkd1}`: on `S = Fin 2` and `D = Fin 2`, there exist tensors `A` satisfying
`SatisfiesMPSGauge A` and local observables `X, Y` such that
`obsTransferOp A 0 1 X ∘ obsTransferOp A 1 1 Y ≠ obsTransferOp A 0 2 (X ⊗ Y)`. -/
theorem exists_separated_obsTransferOp_comp_ne :
    ∃ (A : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (X Y : CStarMatrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ),
      SatisfiesMPSGauge A ∧
      (obsTransferOp A 0 1 X).comp (obsTransferOp A 1 1 Y) ≠
        obsTransferOp A 0 (1 + 1)
          (CStarMatrix.ofMatrix
            ((CStarMatrix.ofMatrix.symm X ⊗ₖ CStarMatrix.ofMatrix.symm Y).submatrix
              (finAddFunEquiv (Fin 2) 1 1) (finAddFunEquiv (Fin 2) 1 1))) := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let Xswap : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  let A : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k i ↦
    if k = 0 then (if i = 0 then B₀ else B₁) else (if i = 0 then Xswap else 0)
  let X : CStarMatrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single (fun _ ↦ 0) (fun _ ↦ 0) 1)
  let Y : CStarMatrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := 1
  have hgauge : SatisfiesMPSGauge A := by
    intro k
    by_cases hk : k = 0
    · subst hk; ext r s
      fin_cases r <;> fin_cases s <;>
        simp [A, B₀, B₁, Fin.sum_univ_two]
    · ext r s
      fin_cases r <;> fin_cases s <;>
        norm_num [A, hk, Xswap, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨A, X, Y, hgauge, fun heq ↦ ?_⟩
  rw [obsTransferOp_kron_eq_comp] at heq
  have h1 := congr_arg (fun T ↦ T (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) heq
  have hXop : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, obsTransferOp A 0 1 X M = B₀ᴴ * M * B₀ := fun M ↦ by
    rw [obsTransferOp_apply, Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))]
    · rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))]
      · simp [X, A, extendFin_lt]
      · intro g _ hg; simp [X, hg.symm]
      · simp
    · intro f _ hf
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      simp [X, hf.symm]
    · simp
  have hYop : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      obsTransferOp A 1 1 Y M = Xswapᴴ * M * Xswap := fun M ↦ by
    rw [show Y = 1 from rfl, obsTransferOp_one, siteMapRegion_succ, siteMapRegion_zero,
      LinearMap.id_comp, siteCPMap_apply]
    simp [A]
  have hLHS : ((obsTransferOp A 0 1 X).comp (obsTransferOp A 1 1 Y) 1) 0 0 = 1 := by
    rw [LinearMap.comp_apply, hYop, hXop]
    simp [B₀, Xswap, Matrix.mul_apply, Fin.sum_univ_two]
  have hRHS : ((obsTransferOp A (0 + 1) 1 Y).comp (obsTransferOp A 0 1 X) 1) 0 0 = 0 := by
    rw [LinearMap.comp_apply, zero_add, hXop, hYop]
    simp [B₀, Xswap, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hLHS, hRHS] at h1
  exact one_ne_zero h1

/-- Matrix-trace representation of local MPS expectation values (`main.tex` lines 253–271, 387):
for `X : prefixLocalAlgebra S N`, its raw expectation in `|\Psi_{N + k + 1}\rangle` equals
$\mathrm{Tr}(\Phi_{N+k} \circ \cdots \circ \Phi_N \circ \hat{X})$. -/
theorem mpsLocalExpectationNum_cstarSpinInclusion_eq_superopTrace
    {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (N k : ℕ) (X : prefixLocalAlgebra S N) :
    mpsLocalExpectationNum A (N + k)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N k)) X) =
      superopTrace ((siteMapRegion A N (k + 1)).comp
        (obsTransferOp A 0 N ((finToPrefixStarAlgEquiv S N).symm X))) := by
  let hNk : prefixRegion N ⊆ prefixRegion (N + k) := prefixRegion_mono (Nat.le_add_right N k)
  let hN1 : prefixRegion (N + k) ⊆ prefixRegion (N + k + 1) :=
    prefixRegion_mono (Nat.le_succ (N + k))
  let hNall : prefixRegion N ⊆ prefixRegion (N + k + 1) := hNk.trans hN1
  have hL : mpsLocalExpectationNum A (N + k) (cstarSpinInclusion hNk X) =
      ∑ σ : prefixRegion (N + k + 1) → S, ∑ τ : prefixRegion (N + k + 1) → S,
        star (mpsAmplitude A (N + k + 1) (prefixConfigEquiv S (N + k + 1) σ)) *
          ((cstarSpinInclusion hNall X) σ τ *
            mpsAmplitude A (N + k + 1) (prefixConfigEquiv S (N + k + 1) τ)) := by
    rw [mpsLocalExpectationNum, PiLp.inner_apply]
    simp only [WithLp.equiv_symm_apply_ofLp, mpsStateVec_apply, RCLike.inner_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change star (mpsAmplitude A (N + k + 1) (prefixConfigEquiv S (N + k + 1) σ)) *
        (CStarMatrix.ofMatrix.symm
          (cstarSpinInclusion hN1 (cstarSpinInclusion hNk X)) σ τ *
          mpsAmplitude A (N + k + 1) (prefixConfigEquiv S (N + k + 1) τ)) =
      star (mpsAmplitude A (N + k + 1) (prefixConfigEquiv S (N + k + 1) σ)) *
        ((cstarSpinInclusion hNall X) σ τ *
          mpsAmplitude A (N + k + 1) (prefixConfigEquiv S (N + k + 1) τ))
    rw [cstarSpinInclusion_cstarSpinInclusion]
    rfl
  let c : (Fin (N + k + 1) → S) ≃ (Fin (N + (k + 1)) → S) :=
    { toFun := fun φ j ↦ φ ((finCongr (Nat.add_assoc N k 1)).symm j)
      invFun := fun ψ i ↦ ψ (finCongr (Nat.add_assoc N k 1) i)
      left_inv := fun φ ↦ funext fun i ↦ congrArg φ (Equiv.symm_apply_apply _ i)
      right_inv := fun ψ ↦ funext fun j ↦ congrArg ψ (Equiv.apply_symm_apply _ j) }
  let e : (Fin (N + (k + 1)) → S) ≃ (Fin N → S) × (Fin (k + 1) → S) :=
    finAddFunEquiv S N (k + 1)
  let eqv : (Fin N → S) × (Fin (k + 1) → S) ≃ (prefixRegion (N + k + 1) → S) :=
    (e.symm.trans c.symm).trans (prefixConfigEquiv S (N + k + 1)).symm
  let app : (Fin N → S) → (Fin (k + 1) → S) → (Fin (N + k + 1) → S) :=
    fun f u ↦ c.symm (Fin.append f u)
  have hL_reidx : mpsLocalExpectationNum A (N + k) (cstarSpinInclusion hNk X) =
      ∑ p : (Fin N → S) × (Fin (k + 1) → S), ∑ q : (Fin N → S) × (Fin (k + 1) → S),
        star (mpsAmplitude A (N + k + 1) (app p.1 p.2)) *
          ((cstarSpinInclusion hNall X)
              ((prefixConfigEquiv S (N + k + 1)).symm (app p.1 p.2))
              ((prefixConfigEquiv S (N + k + 1)).symm (app q.1 q.2)) *
            mpsAmplitude A (N + k + 1) (app q.1 q.2)) := by
    rw [hL, ← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have heqv : ∀ r : (Fin N → S) × (Fin (k + 1) → S),
        eqv r = (prefixConfigEquiv S (N + k + 1)).symm (app r.1 r.2) := fun _ ↦ rfl
    rw [heqv p, heqv q, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have happ_r : ∀ (f : Fin N → S) (u : Fin (k + 1) → S) (i : Fin (N + k + 1)) (j : Fin (k + 1)),
      i.1 = N + j.1 → app f u i = u j := fun f u i j hij ↦ by
    have hid : finCongr (Nat.add_assoc N k 1) i = Fin.natAdd N j := Fin.ext hij
    change Fin.append f u (finCongr (Nat.add_assoc N k 1) i) = u j
    rw [hid, Fin.append_right]
  have happ_l : ∀ (f : Fin N → S) (u : Fin (k + 1) → S) (i : Fin (N + k + 1)) (j : Fin N),
      i.1 = j.1 → app f u i = f j := fun f u i j hij ↦ by
    have hid : finCongr (Nat.add_assoc N k 1) i = Fin.castAdd (k + 1) j := Fin.ext hij
    change Fin.append f u (finCongr (Nat.add_assoc N k 1) i) = f j
    rw [hid, Fin.append_left]
  have hincl : ∀ (f g : Fin N → S) (u v : Fin (k + 1) → S),
      (cstarSpinInclusion hNall X)
          ((prefixConfigEquiv S (N + k + 1)).symm (app f u))
          ((prefixConfigEquiv S (N + k + 1)).symm (app g v)) =
        if u = v then (finToPrefixStarAlgEquiv S N).symm X f g else 0 := by
    intro f g u v
    rw [cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply,
      TauCeti.QuantumSpin.inclusion_apply]
    have hagree : (∀ i : prefixRegion (N + k + 1), (i : ℕ) ∉ prefixRegion N →
        (prefixConfigEquiv S (N + k + 1)).symm (app f u) i =
          (prefixConfigEquiv S (N + k + 1)).symm (app g v) i) ↔ u = v := by
      refine ⟨fun h ↦ funext fun j ↦ ?_, fun huv i hi ↦ ?_⟩
      · have hjmem : N + j.1 ∈ prefixRegion (N + k + 1) := mem_prefixRegion.mpr (by omega)
        have hjnot : N + j.1 ∉ prefixRegion N := by rw [mem_prefixRegion]; omega
        have hj := h ⟨N + j.1, hjmem⟩ hjnot
        simp only [prefixConfigEquiv_symm_apply] at hj
        rwa [happ_r f u _ j rfl, happ_r g v _ j rfl] at hj
      · subst huv
        simp only [prefixConfigEquiv_symm_apply]
        have himem : i.1 < N + (k + 1) := mem_prefixRegion.mp i.2
        have hin : ¬ i.1 < N := fun hlt ↦ hi (mem_prefixRegion.mpr hlt)
        let j : Fin (k + 1) := ⟨i.1 - N, by omega⟩
        have hij : i.1 = N + j.1 := by simp [j]; omega
        rw [happ_r f u _ j hij, happ_r g u _ j hij]
    refine if_congr hagree ?_ rfl
    rw [finToPrefixStarAlgEquiv_symm_apply]
    have hr : ∀ (f' : Fin N → S) (u' : Fin (k + 1) → S),
        Finset.restrict₂ (π := fun _ ↦ S) hNall
            ((prefixConfigEquiv S (N + k + 1)).symm (app f' u')) =
          (prefixConfigEquiv S N).symm f' := fun f' u' ↦ by
      ext j
      simp only [Finset.restrict₂, prefixConfigEquiv_symm_apply]
      exact happ_l f' u' ⟨j.1, mem_prefixRegion.mp (hNall j.2)⟩
        ⟨j.1, mem_prefixRegion.mp j.2⟩ rfl
    rw [hr f u, hr g v]
    rfl
  have hLHS : mpsLocalExpectationNum A (N + k) (cstarSpinInclusion hNk X) =
      ∑ u : Fin (k + 1) → S, ∑ f : Fin N → S, ∑ g : Fin N → S,
        (finToPrefixStarAlgEquiv S N).symm X f g *
          (star (mpsAmplitude A (N + k + 1) (app f u)) *
            mpsAmplitude A (N + k + 1) (app g u)) := by
    rw [hL_reidx, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hincl, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
  let Xfin := (finToPrefixStarAlgEquiv S N).symm X
  have hcomp : (siteMapRegion A N (k + 1)).comp (obsTransferOp A 0 N Xfin) =
      ∑ u : Fin (k + 1) → S, ∑ f : Fin N → S, ∑ g : Fin N → S,
        Xfin f g •
          { toFun := fun M ↦
              ((mpsWord A N (k + 1) fun t ↦ extendFin u (t - N))ᴴ *
                (mpsWord A 0 N (extendFin f))ᴴ) * M *
                (mpsWord A 0 N (extendFin g) *
                  (mpsWord A N (k + 1) fun t ↦ extendFin u (t - N)))
            map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c M ↦ by simp } := by
    ext M r s
    rw [LinearMap.comp_apply, siteMapRegion_apply_eq_sum, obsTransferOp_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    rfl
  have hRHS : superopTrace ((siteMapRegion A N (k + 1)).comp (obsTransferOp A 0 N Xfin)) =
      ∑ u : Fin (k + 1) → S, ∑ f : Fin N → S, ∑ g : Fin N → S,
        Xfin f g *
          (star (mpsAmplitude A (N + k + 1) (app f u)) *
            mpsAmplitude A (N + k + 1) (app g u)) := by
    rw [hcomp, superopTrace_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [superopTrace_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [superopTrace_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [superopTrace_smul, superopTrace_leftMul_rightMul]
    congr 1
    have hword_app : ∀ (f' : Fin N → S) (u' : Fin (k + 1) → S),
        mpsWord A 0 (N + k + 1) (extendFin (app f' u')) =
          mpsWord A 0 N (extendFin f') *
            mpsWord A N (k + 1) (fun t ↦ extendFin u' (t - N)) := fun f' u' ↦ by
      have hsplit := mpsWord_add A 0 N (k + 1) (extendFin (app f' u'))
      rw [← Nat.add_assoc N k 1, zero_add] at hsplit
      rw [hsplit]
      refine congrArg₂ (· * ·) (mpsWord_congr A fun t ht₁ ht₂ ↦ ?_)
        (mpsWord_congr A fun t ht₁ ht₂ ↦ ?_)
      · have hlt : t < N + k + 1 := by omega
        have hlt' : t < N := by omega
        rw [extendFin_lt _ hlt, extendFin_lt _ hlt']
        exact happ_l f' u' ⟨t, hlt⟩ ⟨t, hlt'⟩ rfl
      · have hlt : t < N + k + 1 := by omega
        have hlt' : t - N < k + 1 := by omega
        rw [extendFin_lt _ hlt, extendFin_lt _ hlt']
        exact happ_r f' u' ⟨t, hlt⟩ ⟨t - N, hlt'⟩ (by simp; omega)
    have hwf := hword_app f u
    have hwg := hword_app g u
    rw [mpsAmplitude_def, mpsAmplitude_def, hwf, hwg, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul]
  exact hLHS.trans hRHS.symm

/-- Specialized `k = 0` trace formula for `mpsLocalExpectationNum A N X`:
$\langle \Psi_{N+1} \mid X \otimes I \mid \Psi_{N+1} \rangle = \mathrm{Tr}(\Phi_N \circ \hat{X})$.
-/
theorem mpsLocalExpectationNum_eq_superopTrace
    {S D : Type*} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype D] [DecidableEq D]
    (A : ℕ → S → Matrix D D ℂ) (N : ℕ) (X : prefixLocalAlgebra S N) :
    mpsLocalExpectationNum A N X =
      superopTrace ((siteCPMap A N).comp
        (obsTransferOp A 0 N ((finToPrefixStarAlgEquiv S N).symm X))) := by
  have h := mpsLocalExpectationNum_cstarSpinInclusion_eq_superopTrace A N 0 X
  simpa [siteMapRegion_succ, siteMapRegion_zero] using h

end MPSSetup

end Papers.arxiv_2503_06546
