module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheida Rabeti, Hessam Mahdavifar, "List
   Decoding and New Bicycle Code Constructions for Quantum LDPC Codes", arXiv:2511.02951 (v1),
   https://arxiv.org/abs/2511.02951v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Hamming

/-!
# Quantum Stabilizer Codes, CSS Codes, and Generalized Bicycle Code Dimension

Formalizes Section II (Preliminaries: Quantum Stabilizer and CSS Codes, Generalized Bicycle Codes,
and Proposition 1) of Rabeti and Mahdavifar, *List Decoding and New Bicycle Code Constructions for
Quantum LDPC Codes* (`arXiv:2511.02951v1`).

## Main declarations

- **Quantum stabilizer subspace and multi-qubit Pauli strings** (Section II.A, Eq. (1)):
  - `Papers.arxiv_2511_02951.stabilizerSubspace`: the joint $+1$-eigenspace
    $\mathcal{C} = \{|\psi\rangle \in (\mathbb{C}^2)^{\otimes n} : s|\psi\rangle = |\psi\rangle,
    \forall s \in \mathcal{S}\}$ on `QuantumInformation.QubitSpace n`.
  - `Papers.arxiv_2511_02951.pauliXString`, `Papers.arxiv_2511_02951.pauliZString`:
    multi-qubit Pauli-$X$ and Pauli-$Z$ string operators indexed by binary vectors
    `v : Fin n → ZMod 2`, with commutation characterization
    `Papers.arxiv_2511_02951.pauliXString_commute_pauliZString_iff`.
- **Calderbank–Shor–Steane (CSS) codes** (Section II.A):
  - `Papers.arxiv_2511_02951.cssParityCheckMatrix`: the block-diagonal parity-check matrix
    $\begin{bmatrix} H_X & 0 \\ 0 & H_Z \end{bmatrix}$.
  - `Papers.arxiv_2511_02951.IsCSSPair`: the orthogonality condition $H_X H_Z^{\mathsf{T}} = 0$,
    characterized via dual code inclusion `H_Z.generatedBy ≤ H_X.checkedBy`,
    `H_X.generatedBy ≤ H_Z.checkedBy`, and Pauli stabilizer commutation.
  - `Papers.arxiv_2511_02951.cssDim`: number of encoded logical qudits
    $k = N - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$, identified with the quotient dimension
    $\dim(\ker H_Z / \mathrm{rowspace}(H_X))$.
  - `Papers.arxiv_2511_02951.cssMinDistanceX`, `Papers.arxiv_2511_02951.cssMinDistanceZ`,
    `Papers.arxiv_2511_02951.cssMinDistance`: CSS minimum distance.
- **Generalized Bicycle (GB) codes and Proposition 1** (Section II.C, Eq. (4), Proposition 1):
  - `Papers.arxiv_2511_02951.polyToCirculantVec`, `Papers.arxiv_2511_02951.polyCirculant`,
    `Papers.arxiv_2511_02951.cyclicPermMatrix`: polynomial-to-circulant representation
    $A = a(P)$ modulo $x^n - 1$.
  - `Papers.arxiv_2511_02951.gbHX`, `Papers.arxiv_2511_02951.gbHZ`: Generalized Bicycle
    parity-check matrices $H_X = [A, B]$ and $H_Z = [B^{\mathsf{T}}, A^{\mathsf{T}}]$, with
    $H_X H_Z^{\mathsf{T}} = AB + BA$ and CSS orthogonality in characteristic $2$.
  - `Papers.arxiv_2511_02951.gbGcdPoly`: the greatest common divisor
    $h(x) = \gcd(a(x), b(x), x^n - 1)$.
  - `Papers.arxiv_2511_02951.rank_gbHX_polyCirculant`,
    `Papers.arxiv_2511_02951.rank_gbHZ_polyCirculant`,
    `Papers.arxiv_2511_02951.gbDim_eq_two_mul_natDegree_gcd`: Proposition 1 proving that the
    dimension of the generalized bicycle code $[[2n, k]]$ defined by $a(x), b(x)$ is
    $k = 2 \deg \gcd(a(x), b(x), x^n - 1)$.

## Source correspondence

- `MAin_file.tex`:
  - Eq. (1) (line 356): `stabilizerSubspace`, `mem_stabilizerSubspace_iff`.
  - Section II.A CSS construction (lines 360–364): `cssParityCheckMatrix`, `IsCSSPair`,
    `isCSSPair_iff_generatedBy_le_checkedBy`, `cssDim`, `cssMinDistance`.
  - Section II.C Eq. (4) (lines 421–425): `gbHX`, `gbHZ`,
    `gbHX_mul_transpose_gbHZ`, `isCSSPair_gbHX_gbHZ_of_commute`,
    `isCSSPair_polyCirculant_gbHX_gbHZ`.
  - Proposition 1 (lines 430–438): `gbGcdPoly`,
    `rank_gbHX_polyCirculant`, `rank_gbHZ_polyCirculant`, `gbDim_eq_two_mul_natDegree_gcd`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Polynomial Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2511_02951

/-! ### Section II.A: Quantum Stabilizer Subspace and Multi-Qubit Pauli Strings -/

section StabilizerSubspace

variable {n : ℕ}

/-- The quantum stabilizer code subspace $\mathcal{C} \subseteq (\mathbb{C}^2)^{\otimes n}$
fixed by every operator $s \in \mathcal{S}$:
$\mathcal{C} = \{|\psi\rangle \in \mathrm{QubitSpace}\,n : s|\psi\rangle = |\psi\rangle,
\forall s \in \mathcal{S}\}$ (Eq. (1)). -/
@[expose]
def stabilizerSubspace
    (S : Set (QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n)) :
    Submodule ℂ (QuantumInformation.QubitSpace n) where
  carrier := {ψ | ∀ s ∈ S, s ψ = ψ}
  add_mem' {ψ φ} hψ hφ s hs := by rw [map_add, hψ s hs, hφ s hs]
  zero_mem' s _ := map_zero s
  smul_mem' c {ψ} hψ s hs := by rw [map_smul, hψ s hs]

/-- Defining carrier equation for `stabilizerSubspace`. -/
theorem stabilizerSubspace_def
    (S : Set (QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n)) :
    (stabilizerSubspace S : Set (QuantumInformation.QubitSpace n)) =
      {ψ | ∀ s ∈ S, s ψ = ψ} := rfl

/-- Membership in `stabilizerSubspace S` holds iff every $s \in S$ fixes $\psi$. -/
@[simp, grind =]
theorem mem_stabilizerSubspace_iff
    {S : Set (QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n)}
    {ψ : QuantumInformation.QubitSpace n} :
    ψ ∈ stabilizerSubspace S ↔ ∀ s ∈ S, s ψ = ψ := Iff.rfl

/-- Enlarging the stabilizer generator set shrinks the stabilizer subspace. -/
theorem stabilizerSubspace_anti
    {S₁ S₂ : Set (QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n)}
    (h : S₁ ⊆ S₂) :
    stabilizerSubspace S₂ ≤ stabilizerSubspace S₁ :=
  fun _ hψ s hs ↦ hψ s (h hs)

/-- The stabilizer subspace of the empty generator set is the full Hilbert space. -/
@[simp]
theorem stabilizerSubspace_empty :
    stabilizerSubspace
      (∅ : Set (QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n)) = ⊤ := by
  ext ψ; simp

/-- Bitwise XOR shift of a Boolean configuration `x : Fin n → Bool` by a binary vector
`v : Fin n → ZMod 2`. -/
def bitXorVec (v : Fin n → ZMod 2) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if v i = 0 then x i else !x i

/-- `bitXorVec v` is an involution on `Fin n → Bool`. -/
@[simp]
theorem bitXorVec_bitXorVec (v : Fin n → ZMod 2) (x : Fin n → Bool) :
    bitXorVec v (bitXorVec v x) = x := by
  ext i
  simp only [bitXorVec]
  split_ifs <;> simp

/-- `bitXorVec 0` is the identity on `Fin n → Bool`. -/
@[simp]
theorem bitXorVec_zero (x : Fin n → Bool) : bitXorVec (0 : Fin n → ZMod 2) x = x := by
  ext i; simp [bitXorVec]

/-- Multi-qubit Pauli-$X$ string operator $X(v) = \prod_{i : v_i \neq 0} X_i$ on
`QuantumInformation.QubitSpace n`, permuting computational basis coordinates by `bitXorVec v`. -/
@[expose]
def pauliXString (v : Fin n → ZMod 2) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (WithLp.ofLp ψ) (bitXorVec v x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation of `pauliXString v`. -/
@[simp, grind =]
theorem pauliXString_apply (v : Fin n → ZMod 2) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (pauliXString v ψ).ofLp x = ψ.ofLp (bitXorVec v x) := rfl

/-- `pauliXString v` is an involution: $X(v)^2 = I$. -/
@[simp]
theorem pauliXString_comp_self (v : Fin n → ZMod 2) :
    (pauliXString v).comp (pauliXString v) = LinearMap.id := by
  ext ψ x
  simp [pauliXString_apply]

/-- Parity sign $(-1)^{\sum_{i : v_i \neq 0} x_i} \in \mathbb{C}$ of a Boolean configuration `x`
against a binary vector `v : Fin n → ZMod 2`. -/
def pauliZPhase (v : Fin n → ZMod 2) (x : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, if v i = 0 then 1 else (QuantumInformation.bitSpin (x i) : ℂ)

/-- Multi-qubit Pauli-$Z$ string operator $Z(v) = \prod_{i : v_i \neq 0} Z_i$ on
`QuantumInformation.QubitSpace n`. -/
@[expose]
def pauliZString (v : Fin n → ZMod 2) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ pauliZPhase v x * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Coordinate evaluation of `pauliZString v`. -/
@[simp, grind =]
theorem pauliZString_apply (v : Fin n → ZMod 2) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (pauliZString v ψ).ofLp x = pauliZPhase v x * ψ.ofLp x := rfl

/-- Shifting `x` by `bitXorVec u` multiplies `pauliZPhase v x` by
$\prod_i (\text{if } u_i \neq 0 \wedge v_i \neq 0 \text{ then } -1 \text{ else } 1)$. -/
theorem pauliZPhase_bitXorVec (u v : Fin n → ZMod 2) (x : Fin n → Bool) :
    pauliZPhase v (bitXorVec u x) =
      (∏ i : Fin n, if u i ≠ 0 ∧ v i ≠ 0 then (-1 : ℂ) else 1) * pauliZPhase v x := by
  unfold pauliZPhase
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hv : v i = 0
  · simp [hv]
  · by_cases hu : u i = 0
    · simp [hv, hu, bitXorVec]
    · simp [hv, hu, bitXorVec, QuantumInformation.bitSpin_not]

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma prod_neg_one_eq_one_iff_dotProduct_eq_zero (u v : Fin n → ZMod 2) :
    (∏ i : Fin n, if u i ≠ 0 ∧ v i ≠ 0 then (-1 : ℂ) else 1) = 1 ↔ u ⬝ᵥ v = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ u i ≠ 0 ∧ v i ≠ 0)
  have hprod :
      (∏ i : Fin n, if u i ≠ 0 ∧ v i ≠ 0 then (-1 : ℂ) else 1) = (-1 : ℂ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ u i ≠ 0 ∧ v i ≠ 0)]
    have h1 : ∏ i ∈ S, (if u i ≠ 0 ∧ v i ≠ 0 then (-1 : ℂ) else 1) = (-1 : ℂ) ^ S.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hcond := (Finset.mem_filter.mp hi).2
      simp [hcond]
    have h2 :
        ∏ i ∈ Finset.univ.filter (fun i ↦ ¬(u i ≠ 0 ∧ v i ≠ 0)),
          (if u i ≠ 0 ∧ v i ≠ 0 then (-1 : ℂ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hcond := (Finset.mem_filter.mp hi).2
      simp [hcond]
    change (∏ i ∈ S, _) * _ = _
    rw [h1, h2, mul_one]
  have hdot : u ⬝ᵥ v = (S.card : ZMod 2) := by
    unfold dotProduct
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ u i ≠ 0 ∧ v i ≠ 0)]
    have hs1 : ∑ i ∈ S, u i * v i = (S.card : ZMod 2) := by
      rw [← Nat.smul_one_eq_cast, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨hu, hv⟩
      rw [zmod2_eq_one_of_ne_zero hu, zmod2_eq_one_of_ne_zero hv, mul_one]
    have hs2 :
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(u i ≠ 0 ∧ v i ≠ 0)), u i * v i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot := (Finset.mem_filter.mp hi).2
      by_cases hu : u i = 0
      · simp [hu]
      · have hv : v i = 0 := by tauto
        simp [hv]
    change (∑ i ∈ S, u i * v i) + _ = _
    rw [hs1, hs2, add_zero]
  rw [hprod, hdot, neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1),
    ZMod.natCast_eq_zero_iff_even]

/-- Two multi-qubit Pauli string operators `pauliXString u` and `pauliZString v` commute on
`QuantumInformation.QubitSpace n` if and only if their binary support vectors are orthogonal
($u \cdot v = 0$ in $\mathbb{F}_2$). -/
theorem pauliXString_commute_pauliZString_iff (u v : Fin n → ZMod 2) :
    (pauliXString u).comp (pauliZString v) = (pauliZString v).comp (pauliXString u) ↔
      u ⬝ᵥ v = 0 := by
  rw [← prod_neg_one_eq_one_iff_dotProduct_eq_zero]
  constructor
  · intro h
    have hone := congrArg (fun L : QuantumInformation.QubitSpace n →ₗ[ℂ]
      QuantumInformation.QubitSpace n ↦
        (L (WithLp.toLp 2 (fun _ ↦ (1 : ℂ)))).ofLp (fun _ ↦ false)) h
    dsimp only [LinearMap.comp_apply] at hone
    rw [pauliXString_apply, pauliZString_apply, pauliZString_apply, pauliXString_apply] at hone
    change pauliZPhase v (bitXorVec u (fun _ ↦ false)) * 1 =
      pauliZPhase v (fun _ ↦ false) * 1 at hone
    rw [mul_one, mul_one, pauliZPhase_bitXorVec] at hone
    have hp0 : pauliZPhase v (fun _ ↦ false) = 1 := by
      unfold pauliZPhase
      refine Finset.prod_eq_one fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hp0, mul_one] at hone
    exact hone
  · intro hc
    ext ψ x
    dsimp only [LinearMap.comp_apply]
    rw [pauliXString_apply, pauliZString_apply, pauliZString_apply, pauliXString_apply,
      pauliZPhase_bitXorVec, hc, one_mul]

end StabilizerSubspace

/-! ### Section II.A: Calderbank–Shor–Steane (CSS) Codes -/

section CSSCodes

variable {F ι ρX ρZ : Type*}

/-- The block-diagonal CSS parity-check matrix
$H = \begin{bmatrix} H_X & 0 \\ 0 & H_Z \end{bmatrix}$ (Section II.A, line 362). -/
@[expose]
def cssParityCheckMatrix [Zero F] (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) :
    Matrix (ρX ⊕ ρZ) (ι ⊕ ι) F :=
  Matrix.fromBlocks HX 0 0 HZ

/-- Defining equation for `cssParityCheckMatrix`. -/
theorem cssParityCheckMatrix_def [Zero F] (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) :
    cssParityCheckMatrix HX HZ = Matrix.fromBlocks HX 0 0 HZ := rfl

/-- Action of `cssParityCheckMatrix HX HZ` on a split Pauli error vector
`Sum.elim eZ eX` computes the $X$-check and $Z$-check syndromes independently. -/
@[simp]
theorem cssParityCheckMatrix_mulVec_sumElim [Semiring F] [Fintype ι]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) (eZ eX : ι → F) :
    cssParityCheckMatrix HX HZ *ᵥ Sum.elim eZ eX =
      Sum.elim (HX *ᵥ eZ) (HZ *ᵥ eX) := by
  ext (r | r) <;> simp [cssParityCheckMatrix, Matrix.mulVec, dotProduct]

/-- Two parity-check matrices $H_X$ and $H_Z$ form a valid CSS pair if they satisfy the
orthogonality condition $H_X H_Z^{\mathsf{T}} = 0$ (Section II.A, line 364). -/
@[expose]
def IsCSSPair [Semiring F] [Fintype ι] (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) : Prop :=
  HX * HZᵀ = 0

/-- Unfolding lemma for `IsCSSPair`. -/
@[simp, grind =]
theorem isCSSPair_iff [Semiring F] [Fintype ι] (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) :
    IsCSSPair HX HZ ↔ HX * HZᵀ = 0 := Iff.rfl

/-- Symmetry of the CSS orthogonality condition: $H_X H_Z^{\mathsf{T}} = 0$ implies
$H_Z H_X^{\mathsf{T}} = 0$. -/
theorem IsCSSPair.symm [CommSemiring F] [Fintype ι] {HX : Matrix ρX ι F} {HZ : Matrix ρZ ι F}
    (h : IsCSSPair HX HZ) : IsCSSPair HZ HX := by
  rw [isCSSPair_iff] at h ⊢
  have ht := congrArg Matrix.transpose h
  simpa only [transpose_mul, transpose_transpose, transpose_zero] using ht

/-- Symmetry equivalence for `IsCSSPair` over any commutative semiring. -/
theorem isCSSPair_comm [CommSemiring F] [Fintype ι] (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) :
    IsCSSPair HX HZ ↔ IsCSSPair HZ HX :=
  ⟨IsCSSPair.symm, IsCSSPair.symm⟩

/-- Over a field $F$, $H_X$ and $H_Z$ form a CSS pair if and only if the row space of $H_Z$ is
contained in the code checked by $H_X$ (`HZ.generatedBy ≤ HX.checkedBy`). -/
theorem isCSSPair_iff_generatedBy_right_le_checkedBy [Field F] [Fintype ι] [Fintype ρZ]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) :
    IsCSSPair HX HZ ↔ HZ.generatedBy ≤ HX.checkedBy := by
  rw [isCSSPair_iff, Matrix.generatedBy_le_checkedBy_iff]

/-- Over a field $F$, $H_X$ and $H_Z$ form a CSS pair if and only if the row space of $H_X$ is
contained in the code checked by $H_Z$ (`HX.generatedBy ≤ HZ.checkedBy`). -/
theorem isCSSPair_iff_generatedBy_le_checkedBy [Field F] [Fintype ι] [Fintype ρX]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) :
    IsCSSPair HX HZ ↔ HX.generatedBy ≤ HZ.checkedBy := by
  rw [isCSSPair_comm, isCSSPair_iff_generatedBy_right_le_checkedBy]

/-- Over $\mathbb{F}_2$, $H_X$ and $H_Z$ form a CSS pair if and only if every Pauli-$X$ stabilizer
generator `pauliXString (HX.row rX)` commutes with every Pauli-$Z$ stabilizer generator
`pauliZString (HZ.row rZ)`. -/
theorem isCSSPair_zmod2_iff_pauli_commute {n : ℕ} (HX : Matrix ρX (Fin n) (ZMod 2))
    (HZ : Matrix ρZ (Fin n) (ZMod 2)) :
    IsCSSPair HX HZ ↔
      ∀ (rX : ρX) (rZ : ρZ),
        (pauliXString (HX.row rX)).comp (pauliZString (HZ.row rZ)) =
          (pauliZString (HZ.row rZ)).comp (pauliXString (HX.row rX)) := by
  simp_rw [pauliXString_commute_pauliZString_iff, isCSSPair_iff, ← Matrix.ext_iff,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rfl

/-- The number of encoded logical qudits $k = N - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$ of a
CSS code on coordinate set $\iota$ with parity-check matrices $H_X$ and $H_Z$. -/
@[expose]
def cssDim [Field F] [Fintype ι]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) : ℕ :=
  Fintype.card ι - HX.rank - HZ.rank

/-- Defining equation for `cssDim`. -/
theorem cssDim_def [Field F] [Fintype ι]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) :
    cssDim HX HZ = Fintype.card ι - HX.rank - HZ.rank := rfl

/-- When $(H_X, H_Z)$ is a CSS pair ($H_X H_Z^{\mathsf{T}} = 0$), `cssDim HX HZ` equals the
dimension of the $X$-logical quotient space
`HZ.checkedBy ⧸ HX.generatedBy.comap HZ.checkedBy.subtype`. -/
theorem cssDim_eq_finrank_quotient_of_isCSSPair [Field F] [Fintype ι] [Fintype ρX]
    {HX : Matrix ρX ι F} {HZ : Matrix ρZ ι F} (hcss : IsCSSPair HX HZ) :
    cssDim HX HZ =
      Module.finrank F (HZ.checkedBy ⧸ HX.generatedBy.comap HZ.checkedBy.subtype) := by
  have hle : HX.generatedBy ≤ HZ.checkedBy :=
    (isCSSPair_iff_generatedBy_le_checkedBy HX HZ).mp hcss
  have hle_range : HX.generatedBy ≤ LinearMap.range HZ.checkedBy.subtype := by
    rwa [Submodule.range_subtype]
  have hmap : (HX.generatedBy.comap HZ.checkedBy.subtype).map HZ.checkedBy.subtype =
      HX.generatedBy :=
    Submodule.map_comap_eq_of_le hle_range
  have hfin_comap := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective HZ.checkedBy.subtype Subtype.val_injective
      (HX.generatedBy.comap HZ.checkedBy.subtype))
  rw [hmap, Matrix.finrank_generatedBy] at hfin_comap
  have hquot := Submodule.finrank_quotient_add_finrank
    (HX.generatedBy.comap HZ.checkedBy.subtype)
  rw [hfin_comap, Matrix.finrank_checkedBy] at hquot
  unfold cssDim
  omega

/-- For any CSS pair $(H_X, H_Z)$, the sum of the logical dimension `cssDim HX HZ` and the
stabilizer ranks $\mathrm{rank}(H_X) + \mathrm{rank}(H_Z)$ equals the number of physical
coordinates $|\iota|$. -/
theorem cssDim_add_ranks_of_isCSSPair [Field F] [Fintype ι] [Finite ρX]
    {HX : Matrix ρX ι F} {HZ : Matrix ρZ ι F} (hcss : IsCSSPair HX HZ) :
    cssDim HX HZ + HX.rank + HZ.rank = Fintype.card ι := by
  cases nonempty_fintype ρX
  have hle : HX.generatedBy ≤ HZ.checkedBy :=
    (isCSSPair_iff_generatedBy_le_checkedBy HX HZ).mp hcss
  have hrank_le : HX.rank ≤ Fintype.card ι - HZ.rank := by
    rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_checkedBy]
    exact Submodule.finrank_mono hle
  have hZ_le : HZ.rank ≤ Fintype.card ι := HZ.rank_le_card_width
  unfold cssDim
  omega

/-- The $X$-type CSS minimum distance $\min\{\mathrm{wt}(c) : c \in \ker H_Z \setminus
\mathrm{rowspace}(H_X)\}$ (taking value $0$ if $\ker H_Z \subseteq \mathrm{rowspace}(H_X)$). -/
def cssMinDistanceX [Field F] [Fintype ι] [Fintype ρX] [DecidableEq F]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) : ℕ :=
  sInf (hammingNorm '' ((HZ.checkedBy : Set (ι → F)) \ (HX.generatedBy : Set (ι → F))))

/-- The $Z$-type CSS minimum distance $\min\{\mathrm{wt}(c) : c \in \ker H_X \setminus
\mathrm{rowspace}(H_Z)\}$. -/
def cssMinDistanceZ [Field F] [Fintype ι] [Fintype ρZ] [DecidableEq F]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) : ℕ :=
  sInf (hammingNorm '' ((HX.checkedBy : Set (ι → F)) \ (HZ.generatedBy : Set (ι → F))))

/-- The minimum distance $d = \min(d_X, d_Z)$ of a CSS code $(H_X, H_Z)$
(Section II.A, line 357). -/
def cssMinDistance [Field F] [Fintype ι] [Fintype ρX] [Fintype ρZ] [DecidableEq F]
    (HX : Matrix ρX ι F) (HZ : Matrix ρZ ι F) : ℕ :=
  min (cssMinDistanceX HX HZ) (cssMinDistanceZ HX HZ)

/-- Every nontrivial $X$-logical operator $c \in \ker H_Z \setminus \mathrm{rowspace}(H_X)$ has
Hamming weight at least `cssMinDistanceX HX HZ`. -/
theorem cssMinDistanceX_le_hammingNorm [Field F] [Fintype ι] [Fintype ρX]
    [DecidableEq F] {HX : Matrix ρX ι F} {HZ : Matrix ρZ ι F} {c : ι → F}
    (hcZ : c ∈ HZ.checkedBy) (hcX : c ∉ HX.generatedBy) :
    cssMinDistanceX HX HZ ≤ hammingNorm c :=
  Nat.sInf_le ⟨c, ⟨hcZ, hcX⟩, rfl⟩

end CSSCodes

/-! ### Section II.C: Generalized Bicycle (GB) Codes and Proposition 1 -/

section GeneralizedBicycle

variable {R K : Type*}

/-- The $n \times n$ cyclic permutation matrix $P$ sending basis vector $e_j$ to $e_{j+1 \bmod n}$
(Section II.C, line 403). -/
def cyclicPermMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.circulant (fun k : Fin n ↦ if (k : ℕ) = 1 % n then 1 else 0)

/-- Coefficient vector in `Fin n → R` of the reduction of $a(x) \in R[X]$ modulo $x^n - 1$. -/
@[expose]
def polyToCirculantVec [CommRing R] (n : ℕ) (a : R[X]) : Fin n → R :=
  fun i ↦ (a %ₘ (X ^ n - 1)).coeff (i : ℕ)

/-- Defining equation for `polyToCirculantVec`. -/
theorem polyToCirculantVec_def [CommRing R] (n : ℕ) (a : R[X]) (i : Fin n) :
    polyToCirculantVec n a i = (a %ₘ (X ^ n - 1)).coeff (i : ℕ) := rfl

/-- For a polynomial $a(x)$ of `natDegree < n` (or $a = 0$ with $n > 0$),
`polyToCirculantVec n a` extracts the coefficients `a.coeff i` directly. -/
theorem polyToCirculantVec_of_natDegree_lt [CommRing R] [Nontrivial R] {n : ℕ} {a : R[X]}
    (ha : a.natDegree < n) :
    polyToCirculantVec n a = fun i : Fin n ↦ a.coeff (i : ℕ) := by
  have hn : n ≠ 0 := by omega
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa [map_one] using Polynomial.monic_X_pow_sub_C (1 : R) hn
  have hdeg_nat : (X ^ n - 1 : R[X]).natDegree = n := by
    simpa [map_one] using (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : R)))
  have hdeg : (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_nat]
  have hmod : a %ₘ (X ^ n - 1) = a := by
    rw [Polynomial.modByMonic_eq_self_iff hmon, hdeg]
    by_cases ha0 : a = 0
    · subst ha0; exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree ha0]
      exact WithBot.coe_lt_coe.mpr ha
  ext i
  simp [polyToCirculantVec, hmod]

/-- The $n \times n$ circulant matrix $A = a(P)$ associated to a polynomial $a(x) \in R[X]$
modulo $x^n - 1$ (Section II.C, line 403). -/
@[expose]
def polyCirculant [CommRing R] (n : ℕ) (a : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.circulant (polyToCirculantVec n a)

/-- Defining equation for `polyCirculant`. -/
theorem polyCirculant_def [CommRing R] (n : ℕ) (a : R[X]) :
    polyCirculant n a = Matrix.circulant (polyToCirculantVec n a) := rfl

/-- Representer polynomial of `polyToCirculantVec n a` equals `a %ₘ (X ^ n - 1)`. -/
theorem circulantPoly_polyToCirculantVec [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]
    (a : R[X]) :
    Matrix.circulantPoly (polyToCirculantVec n a) = a %ₘ (X ^ n - 1) := by
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa [map_one] using Polynomial.monic_X_pow_sub_C (1 : R) (NeZero.ne n)
  have hdeg_nat : (X ^ n - 1 : R[X]).natDegree = n := by
    simpa [map_one] using (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : R)))
  have hdeg : (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg_nat]
  have hlt : (a %ₘ (X ^ n - 1)).degree < (n : WithBot ℕ) := by
    rw [← hdeg]
    exact Polynomial.degree_modByMonic_lt a hmon
  ext k
  rw [Matrix.coeff_circulantPoly]
  split_ifs with hk
  · rfl
  · symm
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (hlt.trans_le (WithBot.coe_le_coe.mpr (not_lt.mp hk)))

/-- For any vector `v : Fin n → R`, `polyCirculant n (Matrix.circulantPoly v)` recovers
`Matrix.circulant v`. -/
@[simp]
theorem polyCirculant_circulantPoly [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (v : Fin n → R) :
    polyCirculant n (Matrix.circulantPoly v) = Matrix.circulant v := by
  rw [polyCirculant_def,
    polyToCirculantVec_of_natDegree_lt (Matrix.natDegree_circulantPoly_lt (NeZero.pos n) v)]
  congr 1
  ext i
  simp [Matrix.coeff_circulantPoly, i.isLt]

/-- Any two polynomial circulant matrices commute: $a(P) b(P) = b(P) a(P)$
(Section II.C, line 414). -/
theorem polyCirculant_mul_comm [CommRing R] (n : ℕ) (a b : R[X]) :
    polyCirculant n a * polyCirculant n b = polyCirculant n b * polyCirculant n a :=
  Matrix.Fin.circulant_mul_comm _ _

/-- The Generalized Bicycle $X$-check matrix $H_X = [A, B]$ (Eq. (4)). -/
@[expose]
def gbHX {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromCols A B

/-- The Generalized Bicycle $Z$-check matrix $H_Z = [B^{\mathsf{T}}, A^{\mathsf{T}}]$
(Eq. (4)). -/
@[expose]
def gbHZ {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromCols Bᵀ Aᵀ

/-- Product formula $H_X H_Z^{\mathsf{T}} = AB + BA$ for Generalized Bicycle parity-check matrices
(Eq. (4), line 425). -/
theorem gbHX_mul_transpose_gbHZ [Semiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    gbHX A B * (gbHZ A B)ᵀ = A * B + B * A := by
  rw [gbHX, gbHZ, transpose_fromCols, fromCols_mul_fromRows, transpose_transpose,
    transpose_transpose]

/-- In characteristic $2$, any two commuting $n \times n$ matrices $A, B$ satisfy CSS
orthogonality $H_X H_Z^{\mathsf{T}} = AB + BA = 0$ (Section II.C, line 425). -/
theorem isCSSPair_gbHX_gbHZ_of_commute [Semiring R] [CharP R 2] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hcomm : A * B = B * A) :
    IsCSSPair (gbHX A B) (gbHZ A B) := by
  rw [isCSSPair_iff, gbHX_mul_transpose_gbHZ, hcomm]
  ext i j
  change (B * A) i j + (B * A) i j = 0
  rw [← two_mul]
  have h2 : (2 : R) = 0 := by
    simpa using (CharP.cast_eq_zero R 2)
  rw [h2, zero_mul]

/-- For any two circulant matrices $A = a(P)$ and $B = b(P)$ in characteristic $2$, the
Generalized Bicycle matrices $H_X = [A, B]$ and $H_Z = [B^{\mathsf{T}}, A^{\mathsf{T}}]$ form a
valid CSS pair: $H_X H_Z^{\mathsf{T}} = 0$ (Section II.C, line 425). -/
theorem isCSSPair_polyCirculant_gbHX_gbHZ [CommRing R] [CharP R 2] (n : ℕ) (a b : R[X]) :
    IsCSSPair (gbHX (polyCirculant n a) (polyCirculant n b))
      (gbHZ (polyCirculant n a) (polyCirculant n b)) :=
  isCSSPair_gbHX_gbHZ_of_commute (polyCirculant_mul_comm n a b)

/-- Classical bicycle code specialization $B = A^{\mathsf{T}}$ for circulant $A$ in
characteristic $2$ satisfies $H_X H_Z^{\mathsf{T}} = A A^{\mathsf{T}} + A^{\mathsf{T}} A = 0$
(Section II.C, line 425). -/
theorem isCSSPair_bicycle_circulant [CommRing R] [CharP R 2] {n : ℕ} (v : Fin n → R) :
    IsCSSPair (gbHX (Matrix.circulant v) (Matrix.circulant v)ᵀ)
      (gbHZ (Matrix.circulant v) (Matrix.circulant v)ᵀ) := by
  refine isCSSPair_gbHX_gbHZ_of_commute ?_
  rw [Matrix.Fin.transpose_circulant]
  exact Matrix.Fin.circulant_mul_comm _ _

/-! #### Algebraic representation of `polyCirculant` and Proposition 1 -/

section Prop1

variable [Field K]

private lemma natDegree_X_pow_sub_one_field (n : ℕ) :
    (X ^ n - 1 : K[X]).natDegree = n := by
  simpa [map_one] using (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : K)))

private lemma monic_X_pow_sub_one_field (n : ℕ) [NeZero n] :
    (X ^ n - 1 : K[X]).Monic := by
  simpa [map_one] using Polynomial.monic_X_pow_sub_C (1 : K) (NeZero.ne n)

private lemma mk_X_pow_mod_field {n : ℕ} (m : ℕ) :
    AdjoinRoot.mk (X ^ n - 1 : K[X]) (X ^ m) =
      AdjoinRoot.mk (X ^ n - 1 : K[X]) (X ^ (m % n)) := by
  have hroot : AdjoinRoot.root (X ^ n - 1 : K[X]) ^ n = 1 := by
    have h0 : AdjoinRoot.mk (X ^ n - 1 : K[X]) (X ^ n - 1) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h0
    exact h0
  rw [map_pow, map_pow, AdjoinRoot.mk_X]
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hroot, one_pow, one_mul]

private def powerBasisAdjoinRoot (n : ℕ) [NeZero n] :
    Module.Basis (Fin n) K (AdjoinRoot (X ^ n - 1 : K[X])) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_one_field (K := K) n)).basis.reindex
    (finCongr (natDegree_X_pow_sub_one_field (K := K) n))

private def mulLeftMatrix (n : ℕ) [NeZero n] (a : K[X]) : Matrix (Fin n) (Fin n) K :=
  let b := powerBasisAdjoinRoot (K := K) n
  LinearMap.toMatrix b b (LinearMap.mulLeft K (AdjoinRoot.mk (X ^ n - 1 : K[X]) a))

private lemma mulLeftMatrix_circulantPoly {n : ℕ} [NeZero n] (a : Fin n → K) :
    mulLeftMatrix n (Matrix.circulantPoly a) = Matrix.circulant a := by
  classical
  set P : K[X] := X ^ n - 1
  set b := powerBasisAdjoinRoot (K := K) n
  let T : AdjoinRoot P →ₗ[K] AdjoinRoot P :=
    LinearMap.mulLeft K (AdjoinRoot.mk P (Matrix.circulantPoly a))
  have hb_apply : ∀ k : Fin n, b k = AdjoinRoot.mk P (X ^ (k : ℕ)) := by
    intro k
    dsimp [b, powerBasisAdjoinRoot]
    rw [Module.Basis.reindex_apply,
      (AdjoinRoot.powerBasis' (monic_X_pow_sub_one_field (K := K) n)).basis_eq_pow]
    change (AdjoinRoot.root P) ^ (k : ℕ) = _
    rw [← AdjoinRoot.mk_X, ← map_pow]
  ext i j
  change LinearMap.toMatrix b b T i j = Matrix.circulant a i j
  rw [LinearMap.toMatrix_apply, Matrix.circulant_apply]
  have hmul : T (b j) = ∑ k : Fin n, a (k - j) • b k := by
    change AdjoinRoot.mk P (Matrix.circulantPoly a) * b j = _
    rw [hb_apply j, Matrix.circulantPoly_def, map_sum, Finset.sum_mul]
    have hterm : ∀ m : Fin n,
        AdjoinRoot.mk P (C (a m) * X ^ (m : ℕ)) * AdjoinRoot.mk P (X ^ (j : ℕ)) =
          a m • b (m + j) := by
      intro m
      rw [map_mul, AdjoinRoot.mk_C, mul_assoc, ← map_mul, ← pow_add, mk_X_pow_mod_field,
        ← Fin.val_add, ← hb_apply (m + j), Algebra.smul_def]
      rfl
    simp_rw [hterm]
    refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun m ↦ ?_
    simp
  rw [hmul, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma mulLeftMatrix_eq_polyCirculant {n : ℕ} [NeZero n] (a : K[X]) :
    mulLeftMatrix n a = polyCirculant n a := by
  set P : K[X] := X ^ n - 1
  have hmk : AdjoinRoot.mk P a = AdjoinRoot.mk P (a %ₘ P) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div a P]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  unfold mulLeftMatrix
  rw [hmk, ← circulantPoly_polyToCirculantVec n a]
  exact mulLeftMatrix_circulantPoly (polyToCirculantVec n a)

/-- `polyCirculant n` preserves polynomial addition over a field. -/
theorem polyCirculant_add {n : ℕ} [NeZero n] (a b : K[X]) :
    polyCirculant n (a + b) = polyCirculant n a + polyCirculant n b := by
  classical
  rw [← mulLeftMatrix_eq_polyCirculant (a + b), ← mulLeftMatrix_eq_polyCirculant a,
    ← mulLeftMatrix_eq_polyCirculant b]
  unfold mulLeftMatrix
  have hlin :
      LinearMap.mulLeft K (AdjoinRoot.mk (X ^ n - 1 : K[X]) (a + b)) =
        LinearMap.mulLeft K (AdjoinRoot.mk (X ^ n - 1 : K[X]) a) +
          LinearMap.mulLeft K (AdjoinRoot.mk (X ^ n - 1 : K[X]) b) := by
    ext x
    simp [add_mul]
  rw [hlin, map_add]

/-- `polyCirculant n` preserves polynomial multiplication over a field:
$(ab)(P) = a(P) b(P)$. -/
theorem polyCirculant_mul {n : ℕ} [NeZero n] (a b : K[X]) :
    polyCirculant n (a * b) = polyCirculant n a * polyCirculant n b := by
  classical
  rw [← mulLeftMatrix_eq_polyCirculant (a * b), ← mulLeftMatrix_eq_polyCirculant a,
    ← mulLeftMatrix_eq_polyCirculant b]
  unfold mulLeftMatrix
  rw [map_mul, LinearMap.mulLeft_mul,
    LinearMap.toMatrix_comp (powerBasisAdjoinRoot n) (powerBasisAdjoinRoot n)
      (powerBasisAdjoinRoot n)]

end Prop1

section Prop1Decidable

variable [Field K] [DecidableEq K]

private lemma natDegree_gcd_modByMonic_eq {n : ℕ} [NeZero n] (a : K[X]) :
    (EuclideanDomain.gcd (a %ₘ (X ^ n - 1 : K[X])) (X ^ n - 1 : K[X])).natDegree =
      (EuclideanDomain.gcd a (X ^ n - 1 : K[X])).natDegree := by
  set P : K[X] := X ^ n - 1
  have hP_ne : P ≠ 0 := (monic_X_pow_sub_one_field (K := K) n).ne_zero
  set g₁ := EuclideanDomain.gcd (a %ₘ P) P
  set g₂ := EuclideanDomain.gcd a P
  have hg₁_ne : g₁ ≠ 0 :=
    fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right (a %ₘ P) P))
  have hg₂_ne : g₂ ≠ 0 :=
    fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a P))
  have hdvd₁₂ : g₁ ∣ g₂ := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    conv_rhs => rw [← Polynomial.modByMonic_add_div a P]
    exact dvd_add (EuclideanDomain.gcd_dvd_left _ _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
  have hdvd₂₁ : g₂ ∣ g₁ := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    have hsub : a %ₘ P = a - P * (a /ₘ P) :=
      eq_sub_of_add_eq (Polynomial.modByMonic_add_div a P)
    rw [hsub]
    exact dvd_sub (EuclideanDomain.gcd_dvd_left _ _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
  exact le_antisymm (Polynomial.natDegree_le_of_dvd hdvd₁₂ hg₂_ne)
    (Polynomial.natDegree_le_of_dvd hdvd₂₁ hg₁_ne)

/-- Rank of `polyCirculant n a` for any polynomial $a(x) \in K[X]$ equals
$n - \deg\gcd(a(x), x^n - 1)$. -/
theorem rank_polyCirculant {n : ℕ} [NeZero n] (a : K[X]) :
    (polyCirculant n a).rank =
      n - (EuclideanDomain.gcd a (X ^ n - 1)).natDegree := by
  rw [polyCirculant_def, Matrix.rank_circulant_eq_sub_natDegree_gcd,
    circulantPoly_polyToCirculantVec, natDegree_gcd_modByMonic_eq]

/-- The greatest common divisor polynomial $h(x) = \gcd(a(x), b(x), x^n - 1)$ governing the
Generalized Bicycle code $\mathrm{GB}(a, b)$ (Proposition 1, line 437). -/
@[expose]
def gbGcdPoly (n : ℕ) (a b : K[X]) : K[X] :=
  EuclideanDomain.gcd (EuclideanDomain.gcd a b) (X ^ n - 1)

/-- Defining equation for `gbGcdPoly`. -/
theorem gbGcdPoly_def (n : ℕ) (a b : K[X]) :
    gbGcdPoly n a b = EuclideanDomain.gcd (EuclideanDomain.gcd a b) (X ^ n - 1) := rfl

/-- The natural degree of `gbGcdPoly n a b` is at most $n$ whenever $n > 0$. -/
theorem natDegree_gbGcdPoly_le {n : ℕ} [NeZero n] (a b : K[X]) :
    (gbGcdPoly n a b).natDegree ≤ n := by
  have hP : (X ^ n - 1 : K[X]).Monic := monic_X_pow_sub_one_field n
  have hdvd : gbGcdPoly n a b ∣ (X ^ n - 1 : K[X]) :=
    EuclideanDomain.gcd_dvd_right (EuclideanDomain.gcd a b) (X ^ n - 1)
  calc (gbGcdPoly n a b).natDegree ≤ (X ^ n - 1 : K[X]).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hP.ne_zero
    _ = n := natDegree_X_pow_sub_one_field n

/-- The column space of `gbHX (polyCirculant n a) (polyCirculant n b)` equals the column space of
`polyCirculant n (EuclideanDomain.gcd a b)`. -/
theorem range_mulVecLin_gbHX_polyCirculant {n : ℕ} [NeZero n] (a b : K[X]) :
    LinearMap.range (gbHX (polyCirculant n a) (polyCirculant n b)).mulVecLin =
      LinearMap.range (polyCirculant n (EuclideanDomain.gcd a b)).mulVecLin := by
  set d := EuclideanDomain.gcd a b
  obtain ⟨a₁, ha₁⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b₁, hb₁⟩ := EuclideanDomain.gcd_dvd_right a b
  have hA : polyCirculant n a = polyCirculant n d * polyCirculant n a₁ := by
    rw [← polyCirculant_mul, ← ha₁]
  have hB : polyCirculant n b = polyCirculant n d * polyCirculant n b₁ := by
    rw [← polyCirculant_mul, ← hb₁]
  have hD : polyCirculant n d =
      polyCirculant n a * polyCirculant n (EuclideanDomain.gcdA a b) +
        polyCirculant n b * polyCirculant n (EuclideanDomain.gcdB a b) := by
    rw [← polyCirculant_mul, ← polyCirculant_mul, ← polyCirculant_add,
      ← EuclideanDomain.gcd_eq_gcd_ab a b]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨polyCirculant n a₁ *ᵥ (v ∘ Sum.inl) + polyCirculant n b₁ *ᵥ (v ∘ Sum.inr), ?_⟩
    simp only [mulVecLin_apply, gbHX, fromCols_mulVec, hA, hB, mulVec_add, mulVec_mulVec]
  · rintro _ ⟨w, rfl⟩
    refine ⟨Sum.elim (polyCirculant n (EuclideanDomain.gcdA a b) *ᵥ w)
      (polyCirculant n (EuclideanDomain.gcdB a b) *ᵥ w), ?_⟩
    simp only [mulVecLin_apply, gbHX, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      hD, add_mulVec, mulVec_mulVec]

/-- The rank of the Generalized Bicycle $X$-check matrix $H_X = [a(P), b(P)]$ equals
$n - \deg\gcd(a(x), b(x), x^n - 1)$. -/
theorem rank_gbHX_polyCirculant {n : ℕ} [NeZero n] (a b : K[X]) :
    (gbHX (polyCirculant n a) (polyCirculant n b)).rank =
      n - (gbGcdPoly n a b).natDegree := by
  rw [Matrix.rank, range_mulVecLin_gbHX_polyCirculant, ← Matrix.rank,
    rank_polyCirculant, gbGcdPoly_def]

/-- The column space of `gbHZ (polyCirculant n a) (polyCirculant n b)` equals the column space of
`(polyCirculant n (EuclideanDomain.gcd a b))ᵀ`. -/
theorem range_mulVecLin_gbHZ_polyCirculant {n : ℕ} [NeZero n] (a b : K[X]) :
    LinearMap.range (gbHZ (polyCirculant n a) (polyCirculant n b)).mulVecLin =
      LinearMap.range (polyCirculant n (EuclideanDomain.gcd a b))ᵀ.mulVecLin := by
  set d := EuclideanDomain.gcd a b
  obtain ⟨a₁, ha₁⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b₁, hb₁⟩ := EuclideanDomain.gcd_dvd_right a b
  have hAT : (polyCirculant n a)ᵀ = (polyCirculant n d)ᵀ * (polyCirculant n a₁)ᵀ := by
    rw [← transpose_mul, polyCirculant_mul_comm, ← polyCirculant_mul, ← ha₁]
  have hBT : (polyCirculant n b)ᵀ = (polyCirculant n d)ᵀ * (polyCirculant n b₁)ᵀ := by
    rw [← transpose_mul, polyCirculant_mul_comm, ← polyCirculant_mul, ← hb₁]
  have hDT : (polyCirculant n d)ᵀ =
      (polyCirculant n b)ᵀ * (polyCirculant n (EuclideanDomain.gcdB a b))ᵀ +
        (polyCirculant n a)ᵀ * (polyCirculant n (EuclideanDomain.gcdA a b))ᵀ := by
    rw [← transpose_mul, ← transpose_mul,
      polyCirculant_mul_comm n (EuclideanDomain.gcdB a b) b,
      polyCirculant_mul_comm n (EuclideanDomain.gcdA a b) a,
      ← transpose_add, add_comm, ← polyCirculant_mul, ← polyCirculant_mul, ← polyCirculant_add,
      ← EuclideanDomain.gcd_eq_gcd_ab a b]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨(polyCirculant n b₁)ᵀ *ᵥ (v ∘ Sum.inl) + (polyCirculant n a₁)ᵀ *ᵥ (v ∘ Sum.inr), ?_⟩
    simp only [mulVecLin_apply, gbHZ, fromCols_mulVec, hAT, hBT, mulVec_add, mulVec_mulVec]
  · rintro _ ⟨w, rfl⟩
    refine ⟨Sum.elim ((polyCirculant n (EuclideanDomain.gcdB a b))ᵀ *ᵥ w)
      ((polyCirculant n (EuclideanDomain.gcdA a b))ᵀ *ᵥ w), ?_⟩
    simp only [mulVecLin_apply, gbHZ, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      hDT, add_mulVec, mulVec_mulVec]

/-- The rank of the Generalized Bicycle $Z$-check matrix
$H_Z = [b(P)^{\mathsf{T}}, a(P)^{\mathsf{T}}]$ equals $n - \deg\gcd(a(x), b(x), x^n - 1)$. -/
theorem rank_gbHZ_polyCirculant {n : ℕ} [NeZero n] (a b : K[X]) :
    (gbHZ (polyCirculant n a) (polyCirculant n b)).rank =
      n - (gbGcdPoly n a b).natDegree := by
  rw [Matrix.rank, range_mulVecLin_gbHZ_polyCirculant, ← Matrix.rank, rank_transpose,
    rank_polyCirculant, gbGcdPoly_def]

/-- **Proposition 1** (lines 430–438):
The dimension $k$ of the generalized bicycle code $[[2n, k]]$ defined by polynomials
$a(x), b(x) \in K[x]$ is given by $k = 2 \deg h(x)$, where
$h(x) = \gcd(a(x), b(x), x^n - 1)$. -/
theorem gbDim_eq_two_mul_natDegree_gcd {n : ℕ} [NeZero n] (a b : K[X]) :
    cssDim (gbHX (polyCirculant n a) (polyCirculant n b))
      (gbHZ (polyCirculant n a) (polyCirculant n b)) =
      2 * (gbGcdPoly n a b).natDegree := by
  have hle : (gbGcdPoly n a b).natDegree ≤ n := natDegree_gbGcdPoly_le a b
  rw [cssDim_def, Fintype.card_sum, Fintype.card_fin, rank_gbHX_polyCirculant,
    rank_gbHZ_polyCirculant]
  omega

/-- Vector-parameterized form of **Proposition 1** for circulant generators
`u, v : Fin n → K` with representer polynomials `Matrix.circulantPoly u` and
`Matrix.circulantPoly v`. -/
theorem gbDim_circulant_eq_two_mul_natDegree_gcd {n : ℕ} [NeZero n] (u v : Fin n → K) :
    cssDim (gbHX (Matrix.circulant u) (Matrix.circulant v))
      (gbHZ (Matrix.circulant u) (Matrix.circulant v)) =
      2 * (gbGcdPoly n (Matrix.circulantPoly u) (Matrix.circulantPoly v)).natDegree := by
  rw [← polyCirculant_circulantPoly u, ← polyCirculant_circulantPoly v,
    gbDim_eq_two_mul_natDegree_gcd]

end Prop1Decidable

end GeneralizedBicycle

end Papers.arxiv_2511_02951
