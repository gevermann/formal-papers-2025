module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sowmitra Das, "Measurement-Assisted
   Clifford Synthesis", arXiv:2511.19732, https://arxiv.org/abs/2511.19732. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19732.PauliClifford
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.HadamardTransform

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Multi-Qubit Quantum Filter

Formalizes Appendix B ("Quantum Filter", `main.tex:482-576`, Figure 3, Equations (5)–(13)) of
Sowmitra Das, *"Measurement-Assisted Clifford Synthesis"* (`arXiv:2511.19732`), both in full
`ι`-qubit generality and specialized to the 1-qubit circuit of Figure 3.

## Main definitions

* `Papers.arxiv_2511_19732.AncillaBasis`: computational basis `(ι → Bool) × (ι → Bool)` of the
  `2|ι|` ancilla qubits `(a_{iz}, a_{ix})_{i ∈ ι}`.
* `Papers.arxiv_2511_19732.ancillaHadamard`: the `2|ι|`-qubit Hadamard transform `H^{⊗ 2|ι|}`
  on `AncillaBasis ι`.
* `Papers.arxiv_2511_19732.ctrlOp`: controlled unitary/operator on `AncillaBasis ι × (ι → Bool)`.
* `Papers.arxiv_2511_19732.filterPreUnitary`, `Papers.arxiv_2511_19732.filterPostUnitary`,
  `Papers.arxiv_2511_19732.filterUnitary`: the pre-encoding, post-decoding, and full unitary
  layers of the quantum filter with middle operator `E`.
* `Papers.arxiv_2511_19732.pauliCorrection`, `Papers.arxiv_2511_19732.recoveryChannel`: the
  ancilla-measurement-conditioned Pauli recovery channel `𝒞` (Eq. (11)).
* `Papers.arxiv_2511_19732.filterOutputDensity`, `Papers.arxiv_2511_19732.quantumFilterChannel`:
  the pre-measurement joint state `ρ_out` (Eqs. (8)–(10)) and reduced system channel after tracing
  out the ancillas via `Cslib.Quantum.partialTraceLeft`.

## Main results

* `Papers.arxiv_2511_19732.ctrlOp_conj`: the controlled-conjugation reduction identity
  `Ctrl(Cᴴ U C) = (I ⊗ Cᴴ) Ctrl(U) (I ⊗ C)` (`main.tex:351-373`).
* `Papers.arxiv_2511_19732.filterUnitary_hermPauliString_ketZero`: exact action of the quantum
  filter on any Pauli string `P(x, z)`: `|0^{2n}⟩ ⊗ |ψ⟩ ↦ |x, z⟩ ⊗ P(x, z) |ψ⟩` (Eq. (5)).
* `Papers.arxiv_2511_19732.singleQubit_filter_pauli`: explicit 1-qubit specialization matching
  Figure 3 (`fig:single-qubit-channel-correction`, `main.tex:541-549`).
* `Papers.arxiv_2511_19732.filterUnitary_apply_ketZero`: linearity on an arbitrary Kraus
  operator `E` (Eq. (7), `main.tex:556`).
* `Papers.arxiv_2511_19732.recoveryChannel_filterOutputDensity`: post-recovery joint state
  `𝒞(ρ_out) = (∑_{k, u} |α_{k, u}|² |u⟩⟨u|) ⊗ ρ` (Eqs. (12)–(13), `main.tex:571-574`).
* `Papers.arxiv_2511_19732.quantumFilterChannel_eq_id`: for any trace-preserving Kraus channel
  `{E_k}` (`∑_k E_kᴴ E_k = 1`) and any input state `ρ`, the quantum filter reduces identically to
  the identity channel (`Tr_A(𝒞(ρ_out)) = ρ`, `main.tex:575`).
-/

public section

namespace Papers.arxiv_2511_19732

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

private theorem unitary_conjTranspose_mul {α : Type*} [Fintype α] [DecidableEq α]
    (C : unitaryGroup α ℂ) : (C : Matrix α α ℂ)ᴴ * (C : Matrix α α ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2

/-! ### Ancilla register, Hadamard transform, and block-diagonal controlled operators -/

/-- Computational basis `(aZ, aX)` of the `2|ι|` ancilla qubits, where `aZ i` is the bit of
ancilla `a_{iz}` and `aX i` is the bit of ancilla `a_{ix}` (`main.tex:146`). -/
abbrev AncillaBasis (ι : Type*) := (ι → Bool) × (ι → Bool)

/-- The `2|ι|`-qubit Hadamard matrix `H^{⊗ 2|ι|}` on `AncillaBasis ι`, whose entries are
`2^{-|ι|} (-1)^{u₁ · a₁ + u₂ · a₂}`. -/
noncomputable def ancillaHadamard (ι : Type*) [Fintype ι] :
    Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ :=
  fun u a =>
    ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ((signVal (u.1 ⬝ᵥ a.1 + u.2 ⬝ᵥ a.2) : ℝ) : ℂ)

section GeneralFilter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem ancillaHadamard_apply (u a : AncillaBasis ι) :
    ancillaHadamard ι u a =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ((signVal (u.1 ⬝ᵥ a.1 + u.2 ⬝ᵥ a.2) : ℝ) : ℂ) := by rfl

omit [DecidableEq ι] in
theorem isHermitian_ancillaHadamard : (ancillaHadamard ι).IsHermitian := by
  ext u a
  simp only [conjTranspose_apply, ancillaHadamard_apply, star_mul', star_inv₀, star_pow,
    RCLike.star_def, Complex.conj_ofReal, map_ofNat]
  rw [dotProduct_comm a.1 u.1, dotProduct_comm a.2 u.2, mul_comm]

theorem ancillaHadamard_mul_self : ancillaHadamard ι * ancillaHadamard ι = 1 := by
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ a₁ a₂ : ι → Bool,
      ancillaHadamard ι u (a₁, a₂) * ancillaHadamard ι (a₁, a₂) v =
        (((2 : ℂ) ^ Fintype.card ι)⁻¹ * ((2 : ℂ) ^ Fintype.card ι)⁻¹) *
          (((signVal (u.1 ⬝ᵥ a₁) : ℂ) * (signVal (v.1 ⬝ᵥ a₁) : ℂ)) *
            ((signVal (u.2 ⬝ᵥ a₂) : ℂ) * (signVal (v.2 ⬝ᵥ a₂) : ℂ))) := by
    intro a₁ a₂
    simp only [ancillaHadamard_apply]
    have h1 : (signVal (u.1 ⬝ᵥ a₁ + u.2 ⬝ᵥ a₂) : ℂ) =
        (signVal (u.1 ⬝ᵥ a₁) : ℂ) * (signVal (u.2 ⬝ᵥ a₂) : ℂ) := by
      exact_mod_cast signVal_xor (u.1 ⬝ᵥ a₁) (u.2 ⬝ᵥ a₂)
    have h2 : (signVal (a₁ ⬝ᵥ v.1 + a₂ ⬝ᵥ v.2) : ℂ) =
        (signVal (v.1 ⬝ᵥ a₁) : ℂ) * (signVal (v.2 ⬝ᵥ a₂) : ℂ) := by
      rw [dotProduct_comm a₁ v.1, dotProduct_comm a₂ v.2]
      exact_mod_cast signVal_xor (v.1 ⬝ᵥ a₁) (v.2 ⬝ᵥ a₂)
    rw [h1, h2]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have horth : ∀ x y : ι → Bool,
      (∑ a : ι → Bool, (signVal (x ⬝ᵥ a) : ℂ) * (signVal (y ⬝ᵥ a) : ℂ)) =
        if x = y then (2 ^ Fintype.card ι : ℂ) else 0 := by
    intro x y
    have h := sum_signVal_dotProduct_mul_signVal_dotProduct x y
    have hcast : ((∑ a : ι → Bool, signVal (x ⬝ᵥ a) * signVal (y ⬝ᵥ a) : ℝ) : ℂ) =
        if x = y then (2 ^ Fintype.card ι : ℂ) else 0 := by
      rw [h]; split_ifs <;> simp
    simpa [Complex.ofReal_sum] using hcast
  rw [horth u.1 v.1, horth u.2 v.2, Matrix.one_apply]
  have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2
  · have huv : u = v := Prod.ext h1 h2
    simp only [huv, ↓reduceIte]
    field_simp [h2ne]
  · have huv : u ≠ v := fun h => h2 (congrArg Prod.snd h)
    simp [h1, h2, huv]
  · have huv : u ≠ v := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, huv]
  · have huv : u ≠ v := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, huv]

theorem ancillaHadamard_mem_unitaryGroup : ancillaHadamard ι ∈ unitaryGroup (AncillaBasis ι) ℂ :=
  isHermitian_ancillaHadamard.mem_unitaryGroup_of_mul_self ancillaHadamard_mul_self

/-- Connection to `Cslib.Quantum.hadamardTransform`: applying `ancillaHadamard ⊗ₖ 1` agrees
identically with `hadamardTransform` on the `ι ⊕ ι` ancilla qubits. -/
theorem ancillaHadamard_kronecker_one_mulVec_eq_hadamardTransform
    (ψ : EuclideanSpace ℂ (AncillaBasis ι × (ι → Bool))) :
    ((ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) *ᵥ ψ.ofLp) =
      (hadamardTransform
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow ι ι Bool).symm (Equiv.refl (ι → Bool)))
        ψ).ofLp := by
  ext ⟨⟨u₁, u₂⟩, y⟩
  rw [kronecker_one_mulVec_apply, hadamardTransform_apply]
  have hsqrt : Real.sqrt (2 ^ Fintype.card (ι ⊕ ι)) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_sum, ← two_mul, pow_mul', Real.sqrt_sq (by positivity)]
  rw [hsqrt, Matrix.mulVec, dotProduct]
  let e : (ι ⊕ ι → Bool) ≃ AncillaBasis ι := Equiv.sumArrowEquivProdArrow ι ι Bool
  have hsum :
      (∑ a : AncillaBasis ι, ancillaHadamard ι (u₁, u₂) a * ψ.ofLp (a, y)) =
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
          ∑ a : ι ⊕ ι → Bool,
            ((signVal (a ⬝ᵥ e.symm (u₁, u₂)) : ℝ) : ℂ) * ψ.ofLp (e a, y) := by
    rw [← e.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ancillaHadamard_apply, mul_assoc]
    congr 2
    have hdot : (u₁ ⬝ᵥ (e a).1 + u₂ ⬝ᵥ (e a).2) = a ⬝ᵥ e.symm (u₁, u₂) := by
      simp only [dotProduct, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot]
  simpa [e, Equiv.prodCongr_apply] using hsum

/-- Block-diagonal operator on `AncillaBasis ι × (ι → Bool)` applying `B a` to the data register
conditioned on ancilla basis state `a`. -/
def blockDiagAncilla (B : AncillaBasis ι → Matrix (ι → Bool) (ι → Bool) ℂ) :
    Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ :=
  fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

omit [DecidableEq ι] in
theorem blockDiagAncilla_apply (B : AncillaBasis ι → Matrix (ι → Bool) (ι → Bool) ℂ)
    (p q : AncillaBasis ι × (ι → Bool)) :
    blockDiagAncilla B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := by rfl

omit [DecidableEq ι] in
@[simp] theorem blockDiagAncilla_one :
    blockDiagAncilla (fun _ : AncillaBasis ι => (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) = 1 := by
  ext ⟨a, y⟩ ⟨b, w⟩
  by_cases hab : a = b <;> by_cases hyw : y = w <;>
    simp [blockDiagAncilla_apply, Matrix.one_apply, hab, hyw]

@[simp] theorem blockDiagAncilla_mul
    (B₁ B₂ : AncillaBasis ι → Matrix (ι → Bool) (ι → Bool) ℂ) :
    blockDiagAncilla B₁ * blockDiagAncilla B₂ = blockDiagAncilla (fun a => B₁ a * B₂ a) := by
  ext ⟨a, y⟩ ⟨b, w⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagAncilla_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun z _ => ?_
      simp [blockDiagAncilla_apply]
    · intro c _ hc
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [blockDiagAncilla_apply, Ne.symm hc]
    · simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hac : a = c
    · subst hac; simp [blockDiagAncilla_apply, hab]
    · simp [blockDiagAncilla_apply, hac]

omit [DecidableEq ι] in
theorem blockDiagAncilla_conjTranspose
    (B : AncillaBasis ι → Matrix (ι → Bool) (ι → Bool) ℂ) :
    (blockDiagAncilla B)ᴴ = blockDiagAncilla (fun a => (B a)ᴴ) := by
  ext ⟨a, y⟩ ⟨b, w⟩
  by_cases hab : a = b
  · subst hab; simp [conjTranspose_apply, blockDiagAncilla_apply]
  · simp [conjTranspose_apply, blockDiagAncilla_apply, hab, Ne.symm hab]

omit [DecidableEq ι] in
theorem one_kronecker_eq_blockDiagAncilla (E : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ E) = blockDiagAncilla (fun _ => E) := by
  ext ⟨a, y⟩ ⟨b, w⟩
  by_cases hab : a = b <;> simp [blockDiagAncilla_apply, hab]

theorem blockDiagAncilla_mem_unitaryGroup
    {B : AncillaBasis ι → Matrix (ι → Bool) (ι → Bool) ℂ}
    (hB : ∀ a, B a ∈ unitaryGroup (ι → Bool) ℂ) :
    blockDiagAncilla B ∈ unitaryGroup (AncillaBasis ι × (ι → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagAncilla_conjTranspose,
    blockDiagAncilla_mul]
  have h1 : (fun a => B a * (B a)ᴴ) = fun _ => 1 := by
    funext a
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hB a)
  rw [h1, blockDiagAncilla_one]

/-- Controlled operator `Ctrl_{ctrl}(U)` on `AncillaBasis ι × (ι → Bool)`: applies `U` to the
data register when `ctrl a = true` and `1` when `ctrl a = false`. -/
def ctrlOp (ctrl : AncillaBasis ι → Bool) (U : Matrix (ι → Bool) (ι → Bool) ℂ) :
    Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ :=
  blockDiagAncilla fun a => if ctrl a then U else 1

omit [DecidableEq ι] in
theorem ctrlOp_apply (ctrl : AncillaBasis ι → Bool) (U : Matrix (ι → Bool) (ι → Bool) ℂ)
    (p q : AncillaBasis ι × (ι → Bool)) :
    ctrlOp ctrl U p q =
      if p.1 = q.1 then
        (if ctrl p.1 then U else 1) p.2 q.2
      else 0 := by rfl

theorem ctrlOp_mem_unitaryGroup (ctrl : AncillaBasis ι → Bool)
    {U : Matrix (ι → Bool) (ι → Bool) ℂ} (hU : U ∈ unitaryGroup (ι → Bool) ℂ) :
    ctrlOp ctrl U ∈ unitaryGroup (AncillaBasis ι × (ι → Bool)) ℂ :=
  blockDiagAncilla_mem_unitaryGroup fun a => by
    cases ctrl a
    · exact one_mem _
    · exact hU

/-- **Controlled-conjugation reduction identity** (Section 4, `main.tex:351-373`):
`Ctrl(Cᴴ U C) = (I ⊗ Cᴴ) · Ctrl(U) · (I ⊗ C)` for every unitary `C` and operator `U`. -/
theorem ctrlOp_conj (ctrl : AncillaBasis ι → Bool) (C : unitaryGroup (ι → Bool) ℂ)
    (U : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ctrlOp ctrl ((C : Matrix _ _ ℂ)ᴴ * U * (C : Matrix _ _ ℂ)) =
      ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)ᴴ) *
        ctrlOp ctrl U *
        ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ (C : Matrix _ _ ℂ)) := by
  rw [one_kronecker_eq_blockDiagAncilla, one_kronecker_eq_blockDiagAncilla, ctrlOp, ctrlOp,
    blockDiagAncilla_mul, blockDiagAncilla_mul]
  congr 1
  funext a
  cases ctrl a
  · simp [unitary_conjTranspose_mul]
  · simp

omit [DecidableEq ι] in
/-- Block-diagonal characterization of `ctrlOp`. -/
theorem ctrlOp_eq_blockDiagAncilla (ctrl : AncillaBasis ι → Bool)
    (U : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ctrlOp ctrl U = blockDiagAncilla fun a => if ctrl a then U else 1 := by rfl

/-! ### Quantum filter pre-encoding, post-decoding, and full unitary -/

variable (ι) in
/-- Pre-encoding layer of the `|ι|`-qubit quantum filter: for each qubit `i`, applies
`Ctrl_{a_{iz}}(Z_i)` followed by `Ctrl_{a_{ix}}(X_i)`, yielding `X^{a_X} Z^{a_Z}` on the data
register conditioned on ancilla state `(a_Z, a_X)` (`main.tex:317-321`, `main.tex:500-501`). -/
noncomputable def filterPreUnitary :
    Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ :=
  blockDiagAncilla fun a => pauliXPow a.2 * pauliZPow a.1

variable (ι) in
/-- Post-decoding layer of the `|ι|`-qubit quantum filter (Stage `CP_1`): for each qubit `i`,
applies `Ctrl_{a_{ix}}(X_i)` followed by `Ctrl_{a_{iz}}(Z_i)`, yielding `Z^{a_Z} X^{a_X}` on the
data register conditioned on ancilla state `(a_Z, a_X)` (`main.tex:148`, `main.tex:504-505`). -/
noncomputable def filterPostUnitary :
    Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ :=
  blockDiagAncilla fun a => pauliZPow a.1 * pauliXPow a.2

/-- Block-diagonal characterization of `filterPreUnitary`. -/
theorem filterPreUnitary_eq_blockDiagAncilla :
    filterPreUnitary ι = blockDiagAncilla fun a => pauliXPow a.2 * pauliZPow a.1 := by rfl

/-- Block-diagonal characterization of `filterPostUnitary`. -/
theorem filterPostUnitary_eq_blockDiagAncilla :
    filterPostUnitary ι = blockDiagAncilla fun a => pauliZPow a.1 * pauliXPow a.2 := by rfl

theorem filterPreUnitary_mem_unitaryGroup :
    filterPreUnitary ι ∈ unitaryGroup (AncillaBasis ι × (ι → Bool)) ℂ :=
  blockDiagAncilla_mem_unitaryGroup fun a =>
    (unitaryGroup (ι → Bool) ℂ).mul_mem (pauliXPow_mem_unitaryGroup a.2)
      (pauliZPow_mem_unitaryGroup a.1)

theorem filterPostUnitary_mem_unitaryGroup :
    filterPostUnitary ι ∈ unitaryGroup (AncillaBasis ι × (ι → Bool)) ℂ :=
  blockDiagAncilla_mem_unitaryGroup fun a =>
    (unitaryGroup (ι → Bool) ℂ).mul_mem (pauliZPow_mem_unitaryGroup a.1)
      (pauliXPow_mem_unitaryGroup a.2)

theorem filterPreUnitary_conjTranspose :
    (filterPreUnitary ι)ᴴ = filterPostUnitary ι := by
  rw [filterPreUnitary, filterPostUnitary, blockDiagAncilla_conjTranspose]
  congr 1
  funext a
  rw [conjTranspose_mul, (pauliZPow_isHermitian a.1).eq, (pauliXPow_isHermitian a.2).eq]

/-- The full pre-measurement unitary of the quantum filter with middle operator `E`
(`main.tex:518-525`):
`(H^{⊗ 2|ι|} ⊗ I) · filterPostUnitary · (I ⊗ E) · filterPreUnitary · (H^{⊗ 2|ι|} ⊗ I)`. -/
noncomputable def filterUnitary (E : Matrix (ι → Bool) (ι → Bool) ℂ) :
    Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ :=
  (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) *
    filterPostUnitary ι *
    ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ E) *
    filterPreUnitary ι *
    (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ))

/-- Product characterization of `filterUnitary`. -/
theorem filterUnitary_eq (E : Matrix (ι → Bool) (ι → Bool) ℂ) :
    filterUnitary E =
      (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) *
        filterPostUnitary ι *
        ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ E) *
        filterPreUnitary ι *
        (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) := by rfl

theorem filterUnitary_add (E₁ E₂ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    filterUnitary (E₁ + E₂) = filterUnitary E₁ + filterUnitary E₂ := by
  have hk : ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ (E₁ + E₂)) =
      (1 ⊗ₖ E₁) + (1 ⊗ₖ E₂) := by
    ext ⟨a, y⟩ ⟨b, w⟩; simp [mul_add]
  simp only [filterUnitary, hk, Matrix.mul_add, Matrix.add_mul]

theorem filterUnitary_smul (c : ℂ) (E : Matrix (ι → Bool) (ι → Bool) ℂ) :
    filterUnitary (c • E) = c • filterUnitary E := by
  have hk : ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ (c • E)) =
      c • (1 ⊗ₖ E) := by
    ext ⟨a, y⟩ ⟨b, w⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [filterUnitary, hk, Matrix.mul_smul, Matrix.smul_mul]

theorem filterUnitary_sum {α : Type*} (s : Finset α)
    (f : α → Matrix (ι → Bool) (ι → Bool) ℂ) :
    filterUnitary (∑ a ∈ s, f a) = ∑ a ∈ s, filterUnitary (f a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, filterUnitary]
    have h0 : ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ
        (0 : Matrix (ι → Bool) (ι → Bool) ℂ)) = 0 := by
      ext ⟨a, y⟩ ⟨b, w⟩; simp
    rw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, filterUnitary_add, ih]

theorem filterUnitary_mem_unitaryGroup {U : Matrix (ι → Bool) (ι → Bool) ℂ}
    (hU : U ∈ unitaryGroup (ι → Bool) ℂ) :
    filterUnitary U ∈ unitaryGroup (AncillaBasis ι × (ι → Bool)) ℂ := by
  have hH : (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) ∈
      unitaryGroup (AncillaBasis ι × (ι → Bool)) ℂ :=
    kronecker_mem_unitary ancillaHadamard_mem_unitaryGroup (one_mem _)
  have hIU : ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ U) ∈
      unitaryGroup (AncillaBasis ι × (ι → Bool)) ℂ :=
    kronecker_mem_unitary (one_mem _) hU
  exact (unitaryGroup _ ℂ).mul_mem
    ((unitaryGroup _ ℂ).mul_mem
      ((unitaryGroup _ ℂ).mul_mem
        ((unitaryGroup _ ℂ).mul_mem hH filterPostUnitary_mem_unitaryGroup) hIU)
      filterPreUnitary_mem_unitaryGroup) hH

/-- Core conjugation identity inside the quantum filter: for any Pauli string `P(x, z)` and
ancilla basis state `(aZ, aX)`,
`Z^{aZ} X^{aX} P(x, z) X^{aX} Z^{aZ} = (-1)^{x · aZ + z · aX} P(x, z)`. -/
theorem filterSandwich_hermPauliString (x z aZ aX : ι → Bool) :
    (pauliZPow aZ * pauliXPow aX) * hermPauliString x z * (pauliXPow aX * pauliZPow aZ) =
      (signVal (x ⬝ᵥ aZ + z ⬝ᵥ aX) : ℂ) • hermPauliString x z := by
  have hX : pauliXPow aX * hermPauliString x z * pauliXPow aX =
      (signVal (z ⬝ᵥ aX) : ℂ) • hermPauliString x z := by
    rw [← hermPauliString_zero_right aX, hermPauliString_mul_comm aX 0 x z, Matrix.smul_mul,
      Matrix.mul_assoc, hermPauliString_mul_self, Matrix.mul_one, zero_dotProduct, add_zero,
      dotProduct_comm aX z]
  have hZ : pauliZPow aZ * hermPauliString x z * pauliZPow aZ =
      (signVal (x ⬝ᵥ aZ) : ℂ) • hermPauliString x z := by
    rw [← hermPauliString_zero_left aZ, hermPauliString_mul_comm 0 aZ x z, Matrix.smul_mul,
      Matrix.mul_assoc, hermPauliString_mul_self, Matrix.mul_one, zero_dotProduct, zero_add,
      dotProduct_comm aZ x]
  have hxor : (signVal (x ⬝ᵥ aZ + z ⬝ᵥ aX) : ℂ) =
      (signVal (x ⬝ᵥ aZ) : ℂ) * (signVal (z ⬝ᵥ aX) : ℂ) := by
    exact_mod_cast signVal_xor (x ⬝ᵥ aZ) (z ⬝ᵥ aX)
  calc
    (pauliZPow aZ * pauliXPow aX) * hermPauliString x z * (pauliXPow aX * pauliZPow aZ)
        = pauliZPow aZ * (pauliXPow aX * hermPauliString x z * pauliXPow aX) * pauliZPow aZ := by
          simp [Matrix.mul_assoc]
    _ = (signVal (z ⬝ᵥ aX) : ℂ) • (pauliZPow aZ * hermPauliString x z * pauliZPow aZ) := by
          rw [hX, Matrix.mul_smul, Matrix.smul_mul]
    _ = ((signVal (z ⬝ᵥ aX) : ℂ) * (signVal (x ⬝ᵥ aZ) : ℂ)) • hermPauliString x z := by
          rw [hZ, smul_smul]
    _ = (signVal (x ⬝ᵥ aZ + z ⬝ᵥ aX) : ℂ) • hermPauliString x z := by
          rw [hxor, mul_comm]

/-- Exact column-`0` matrix entries of `filterUnitary (hermPauliString x z)`:
`V_filter(P_{x,z})((u₁, u₂), y; (0, 0), w) = [(u₁, u₂) = (x, z)] · P_{x,z}(y, w)`. -/
theorem filterUnitary_hermPauliString_apply_zero (x z : ι → Bool) (u : AncillaBasis ι)
    (y w : ι → Bool) :
    filterUnitary (hermPauliString x z) (u, y) ((0, 0), w) =
      if u = (x, z) then hermPauliString x z y w else 0 := by
  have hmid :
      filterPostUnitary ι *
          ((1 : Matrix (AncillaBasis ι) (AncillaBasis ι) ℂ) ⊗ₖ hermPauliString x z) *
          filterPreUnitary ι =
        blockDiagAncilla fun a =>
          (signVal (x ⬝ᵥ a.1 + z ⬝ᵥ a.2) : ℂ) • hermPauliString x z := by
    rw [filterPostUnitary, filterPreUnitary, one_kronecker_eq_blockDiagAncilla,
      blockDiagAncilla_mul, blockDiagAncilla_mul]
    congr 1
    funext a
    exact filterSandwich_hermPauliString x z a.1 a.2
  have hU : filterUnitary (hermPauliString x z) =
      (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) *
        ((blockDiagAncilla fun a =>
            (signVal (x ⬝ᵥ a.1 + z ⬝ᵥ a.2) : ℂ) • hermPauliString x z) *
          (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ))) := by
    rw [filterUnitary, ← hmid]
    simp [Matrix.mul_assoc]
  rw [hU]
  have hstep1 : ∀ p q,
      (blockDiagAncilla (fun a : AncillaBasis ι =>
          (signVal (x ⬝ᵥ a.1 + z ⬝ᵥ a.2) : ℂ) • hermPauliString x z) *
        (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ))) p q =
        ((signVal (x ⬝ᵥ p.1.1 + z ⬝ᵥ p.1.2) : ℂ) * ancillaHadamard ι p.1 q.1) *
          hermPauliString x z p.2 q.2 := by
    rintro ⟨a, r⟩ ⟨b, s⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single s]
      · simp [blockDiagAncilla_apply]
        ring
      · intro t _ ht
        simp [blockDiagAncilla_apply, ht]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [blockDiagAncilla_apply, Ne.symm hc]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hstep1]
  have hcollapse : ∀ a : AncillaBasis ι,
      (∑ r : ι → Bool,
          (ancillaHadamard ι ⊗ₖ (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) (u, y) (a, r) *
            (((signVal (x ⬝ᵥ a.1 + z ⬝ᵥ a.2) : ℂ) * ancillaHadamard ι a (0, 0)) *
              hermPauliString x z r w)) =
        (ancillaHadamard ι u a * (signVal (x ⬝ᵥ a.1 + z ⬝ᵥ a.2) : ℂ) *
            ancillaHadamard ι a (0, 0)) * hermPauliString x z y w := by
    intro a
    rw [Finset.sum_eq_single y]
    · simp; ring
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  simp_rw [hcollapse, ← Finset.sum_mul, Fintype.sum_prod_type]
  have hsum_anc :
      (∑ a₁ : ι → Bool, ∑ a₂ : ι → Bool,
          ancillaHadamard ι u (a₁, a₂) * (signVal (x ⬝ᵥ a₁ + z ⬝ᵥ a₂) : ℂ) *
            ancillaHadamard ι (a₁, a₂) (0, 0)) =
        if u = (x, z) then 1 else 0 := by
    have hterm : ∀ a₁ a₂ : ι → Bool,
        ancillaHadamard ι u (a₁, a₂) * (signVal (x ⬝ᵥ a₁ + z ⬝ᵥ a₂) : ℂ) *
            ancillaHadamard ι (a₁, a₂) (0, 0) =
          (((2 : ℂ) ^ Fintype.card ι)⁻¹ * ((2 : ℂ) ^ Fintype.card ι)⁻¹) *
            (((signVal (u.1 ⬝ᵥ a₁) : ℂ) * (signVal (x ⬝ᵥ a₁) : ℂ)) *
              ((signVal (u.2 ⬝ᵥ a₂) : ℂ) * (signVal (z ⬝ᵥ a₂) : ℂ))) := by
      intro a₁ a₂
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      simp only [ancillaHadamard_apply, dotProduct_zero, add_zero, h0, Complex.ofReal_one, mul_one]
      have h1 : (signVal (u.1 ⬝ᵥ a₁ + u.2 ⬝ᵥ a₂) : ℂ) =
          (signVal (u.1 ⬝ᵥ a₁) : ℂ) * (signVal (u.2 ⬝ᵥ a₂) : ℂ) := by
        exact_mod_cast signVal_xor (u.1 ⬝ᵥ a₁) (u.2 ⬝ᵥ a₂)
      have h2 : (signVal (x ⬝ᵥ a₁ + z ⬝ᵥ a₂) : ℂ) =
          (signVal (x ⬝ᵥ a₁) : ℂ) * (signVal (z ⬝ᵥ a₂) : ℂ) := by
        exact_mod_cast signVal_xor (x ⬝ᵥ a₁) (z ⬝ᵥ a₂)
      rw [h1, h2]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have horth : ∀ p q : ι → Bool,
        (∑ a : ι → Bool, (signVal (p ⬝ᵥ a) : ℂ) * (signVal (q ⬝ᵥ a) : ℂ)) =
          if p = q then (2 ^ Fintype.card ι : ℂ) else 0 := by
      intro p q
      have h := sum_signVal_dotProduct_mul_signVal_dotProduct p q
      have hcast : ((∑ a : ι → Bool, signVal (p ⬝ᵥ a) * signVal (q ⬝ᵥ a) : ℝ) : ℂ) =
          if p = q then (2 ^ Fintype.card ι : ℂ) else 0 := by
        rw [h]; split_ifs <;> simp
      simpa [Complex.ofReal_sum] using hcast
    rw [horth u.1 x, horth u.2 z]
    have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
    by_cases h1 : u.1 = x <;> by_cases h2 : u.2 = z
    · have hu : u = (x, z) := Prod.ext h1 h2
      simp only [hu, ↓reduceIte]
      field_simp [h2ne]
    · have hu : u ≠ (x, z) := fun h => h2 (congrArg Prod.snd h)
      simp [h1, h2, hu]
    · have hu : u ≠ (x, z) := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hu]
    · have hu : u ≠ (x, z) := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hu]
  rw [hsum_anc]
  split_ifs <;> simp

/-- **Quantum filter action on Pauli strings** (Eq. (5), `main.tex:548`, generalized to `ι`
qubits): `V_filter(P(x, z)) (|0^{2n}⟩ ⊗ |ψ⟩) = |x, z⟩ ⊗ (P(x, z) |ψ⟩)`. -/
theorem filterUnitary_hermPauliString_ketZero (x z : ι → Bool)
    (ψ : EuclideanSpace ℂ (ι → Bool)) :
    WithLp.toLp 2 (filterUnitary (hermPauliString x z) *ᵥ (prodState (ket (0, 0)) ψ).ofLp) =
      prodState (ket (x, z)) (WithLp.toLp 2 (hermPauliString x z *ᵥ ψ.ofLp)) := by
  ext ⟨u, y⟩
  simp only [prodState_apply, ket_apply, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((0 : ι → Bool), (0 : ι → Bool))]
  · simp only [↓reduceIte, one_mul, filterUnitary_hermPauliString_apply_zero]
    by_cases hu : u = (x, z)
    · simp [hu]
    · simp [hu]
  · intro a _ ha
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [ha]
  · simp

/-- **Single-qubit quantum filter on `(I, Z, X, Y)`** (Figure 3 and Eq. (5), `main.tex:541-549`):
for `u ∈ {00, 01, 10, 11}` corresponding to `P_u ∈ {I, Z, X, Y}`, the single-qubit filter maps
`|00⟩ ⊗ |ψ⟩` to `|u⟩ ⊗ (P_u |ψ⟩)`. -/
theorem singleQubit_filter_pauli (u : Bool × Bool) (ψ : EuclideanSpace ℂ (Fin 1 → Bool)) :
    WithLp.toLp 2
        (filterUnitary (hermPauliString (fun _ : Fin 1 => u.1) (fun _ : Fin 1 => u.2)) *ᵥ
          (prodState (ket (0, 0)) ψ).ofLp) =
      prodState (ket (fun _ : Fin 1 => u.1, fun _ : Fin 1 => u.2))
        (WithLp.toLp 2 (hermPauliString (fun _ : Fin 1 => u.1) (fun _ : Fin 1 => u.2) *ᵥ ψ.ofLp)) :=
  filterUnitary_hermPauliString_ketZero _ _ ψ

/-- **Quantum filter action on an arbitrary Kraus operator `E`** (Eq. (7), `main.tex:556`):
by Pauli-basis expansion and linearity,
`V_filter(E) (|0^{2n}⟩ ⊗ |ψ⟩) = ∑_{u} α_u(E) · (|u⟩ ⊗ P_u |ψ⟩)`. -/
theorem filterUnitary_apply_ketZero (E : Matrix (ι → Bool) (ι → Bool) ℂ)
    (ψ : EuclideanSpace ℂ (ι → Bool)) :
    WithLp.toLp 2 (filterUnitary E *ᵥ (prodState (ket (0, 0)) ψ).ofLp) =
      ∑ u : AncillaBasis ι,
        pauliCoeff E u.1 u.2 •
          prodState (ket u) (WithLp.toLp 2 (hermPauliString u.1 u.2 *ᵥ ψ.ofLp)) := by
  have hE := eq_sum_pauliCoeff E
  conv_lhs => rw [hE]
  rw [filterUnitary_sum]
  simp_rw [filterUnitary_sum, filterUnitary_smul]
  rw [Fintype.sum_prod_type]
  ext ⟨v, y⟩
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have hpauli := congrArg (fun φ : EuclideanSpace ℂ (AncillaBasis ι × (ι → Bool)) =>
      φ.ofLp (v, y)) (filterUnitary_hermPauliString_ketZero x z ψ)
  change (filterUnitary (hermPauliString x z) *ᵥ (prodState (ket (0, 0)) ψ).ofLp) (v, y) = _
    at hpauli
  rw [hpauli]

/-! ### Output density matrix, recovery channel, and exact identity-channel theorem -/

/-- Exact matrix identity for the column-`(0, 0)` action of `filterUnitary E` on `|0⟩⟨0| ⊗ ρ`
(Eqs. (8)–(10), `main.tex:560-564`). -/
theorem filterUnitary_conj_zero_kronecker (E ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    filterUnitary E *
        (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) *
        (filterUnitary E)ᴴ =
      ∑ u : AncillaBasis ι, ∑ v : AncillaBasis ι,
        (pauliCoeff E u.1 u.2 * star (pauliCoeff E v.1 v.2)) •
          (Matrix.single u v (1 : ℂ) ⊗ₖ
            (hermPauliString u.1 u.2 * ρ * hermPauliString v.1 v.2)) := by
  have hEntry : ∀ (A : Matrix (ι → Bool) (ι → Bool) ℂ) (u : AncillaBasis ι) (y w : ι → Bool),
      filterUnitary A (u, y) ((0, 0), w) =
        pauliCoeff A u.1 u.2 * hermPauliString u.1 u.2 y w := by
    intro A u y w
    conv_lhs => rw [eq_sum_pauliCoeff A]
    rw [filterUnitary_sum]
    simp_rw [filterUnitary_sum, filterUnitary_smul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      filterUnitary_hermPauliString_apply_zero]
    rw [Finset.sum_eq_single u.1]
    · rw [Finset.sum_eq_single u.2]
      · simp
      · intro z _ hz
        have hne : u ≠ (u.1, z) := fun h => hz (congrArg Prod.snd h).symm
        simp [hne]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne : u ≠ (x, z) := fun h => hx (congrArg Prod.fst h).symm
      simp [hne]
    · simp
  ext ⟨u, y⟩ ⟨v, y'⟩
  have hlhs :
      (filterUnitary E *
          ((Matrix.single ((0 : ι → Bool), (0 : ι → Bool)) ((0 : ι → Bool), (0 : ι → Bool))
            (1 : ℂ)) ⊗ₖ ρ) * (filterUnitary E)ᴴ) (u, y) (v, y') =
        (pauliCoeff E u.1 u.2 * star (pauliCoeff E v.1 v.2)) *
          (hermPauliString u.1 u.2 * ρ * hermPauliString v.1 v.2) y y' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hmiddle : ∀ b : AncillaBasis ι, ∀ t : ι → Bool,
        (filterUnitary E *
          ((Matrix.single ((0 : ι → Bool), (0 : ι → Bool)) ((0 : ι → Bool), (0 : ι → Bool))
            (1 : ℂ)) ⊗ₖ ρ)) (u, y) (b, t) =
          if b = (0, 0) then
            pauliCoeff E u.1 u.2 * (hermPauliString u.1 u.2 * ρ) y t
          else 0 := by
      intro b t
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hb : b = (0, 0)
      · subst hb
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single ((0 : ι → Bool), (0 : ι → Bool))]
        · simp only [kroneckerMap_apply, Matrix.single_apply_same, one_mul, hEntry,
            Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        · intro a _ ha
          refine Finset.sum_eq_zero fun s _ => ?_
          simp [Ne.symm ha]
        · simp
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_
        simp [Ne.symm hb]
    simp_rw [hmiddle]
    rw [Finset.sum_eq_single ((0 : ι → Bool), (0 : ι → Bool))]
    · simp only [↓reduceIte, conjTranspose_apply, hEntry, star_mul', Matrix.mul_apply,
        Finset.mul_sum]
      have hv_herm : ∀ t : ι → Bool,
          star (hermPauliString v.1 v.2 y' t) = hermPauliString v.1 v.2 t y' := fun t => by
        have hh := congrFun (congrFun (isHermitian_hermPauliString v.1 v.2).eq t) y'
        simpa [conjTranspose_apply] using hh
      simp_rw [hv_herm, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    · intro b _ hb
      refine Finset.sum_eq_zero fun t _ => by simp [hb]
    · simp
  rw [hlhs]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'
      simp [hv']
    · simp
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun v' _ => ?_
    simp [hu']
  · simp

/-- Output joint density matrix `ρ_out = ∑_k V_filter(E_k) (|0^{2n}⟩⟨0^{2n}| ⊗ ρ) V_filter(E_k)ᴴ`
of the quantum filter for a finite Kraus family `{E_k}` (Eqs. (8)–(10), `main.tex:560-564`). -/
noncomputable def filterOutputDensity {κ : Type*} [Fintype κ]
    (E : κ → Matrix (ι → Bool) (ι → Bool) ℂ) (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ :=
  ∑ k : κ, filterUnitary (E k) *
    (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) * (filterUnitary (E k))ᴴ

/-- Single-Kraus specialization of `filterOutputDensity`. -/
theorem filterOutputDensity_unit (E ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    filterOutputDensity (fun _ : Unit => E) ρ =
      filterUnitary E * (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) * (filterUnitary E)ᴴ := by
  simp [filterOutputDensity]

/-- Single-qubit Pauli correction layer `P_1` conditioned on ancilla outcome `u = (u_Z, u_X)`:
applies `X_i` on qubit `i` when `u_Z i = true`, followed by `Z_i` on qubit `i` when
`u_X i = true` (`main.tex:100-106`, `main.tex:149`, `main.tex:530-531`). -/
noncomputable def pauliCorrection (u : AncillaBasis ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  pauliZPow u.2 * pauliXPow u.1

theorem pauliCorrection_mem_unitaryGroup (u : AncillaBasis ι) :
    pauliCorrection u ∈ unitaryGroup (ι → Bool) ℂ :=
  (unitaryGroup _ ℂ).mul_mem (pauliZPow_mem_unitaryGroup u.2) (pauliXPow_mem_unitaryGroup u.1)

/-- Exact cancellation identity: `pauliCorrection u * P_u = i^{yCount u.1 u.2} · I`, so
`pauliCorrection u` inverts `P_u` up to a global unit-modulus phase (`main.tex:566`). -/
theorem pauliCorrection_mul_hermPauliString (u : AncillaBasis ι) :
    pauliCorrection u * hermPauliString u.1 u.2 =
      Complex.I ^ yCount u.1 u.2 • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  rw [pauliCorrection, hermPauliString_eq_smul_pauliString, pauliString, Matrix.mul_smul]
  congr 1
  calc
    (pauliZPow u.2 * pauliXPow u.1) * (pauliXPow u.1 * pauliZPow u.2)
        = pauliZPow u.2 * (pauliXPow u.1 * pauliXPow u.1) * pauliZPow u.2 := by
          simp [Matrix.mul_assoc]
    _ = 1 := by rw [pauliXPow_mul_self, Matrix.mul_one, pauliZPow_mul_self]

/-- The ancilla-measurement + Pauli-correction recovery channel
`𝒞(σ) = ∑_u (Π_u ⊗ R_u) σ (Π_u ⊗ R_u)ᴴ` (Eq. (11), `main.tex:568`). -/
noncomputable def recoveryChannel
    (σ : Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ) :
    Matrix (AncillaBasis ι × (ι → Bool)) (AncillaBasis ι × (ι → Bool)) ℂ :=
  ∑ u : AncillaBasis ι,
    (Matrix.single u u (1 : ℂ) ⊗ₖ pauliCorrection u) * σ *
      (Matrix.single u u (1 : ℂ) ⊗ₖ pauliCorrection u)ᴴ

/-- **Post-recovery product-state identity** (Eqs. (12)–(13), `main.tex:571-574`):
for any finite Kraus family `{E_k}` and any (pure or mixed) input matrix `ρ`,
`𝒞(ρ_out) = (∑_k ∑_u |α_{k, u}|² |u⟩⟨u|) ⊗ ρ`. -/
theorem recoveryChannel_filterOutputDensity {κ : Type*} [Fintype κ]
    (E : κ → Matrix (ι → Bool) (ι → Bool) ℂ) (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    recoveryChannel (filterOutputDensity E ρ) =
      (∑ k : κ, ∑ u : AncillaBasis ι,
          ((‖pauliCoeff (E k) u.1 u.2‖ ^ 2 : ℝ) : ℂ) • Matrix.single u u (1 : ℂ)) ⊗ₖ ρ := by
  have hsingle_term : ∀ (w u v : AncillaBasis ι) (M : Matrix (ι → Bool) (ι → Bool) ℂ),
      (Matrix.single w w (1 : ℂ) ⊗ₖ pauliCorrection w) *
          (Matrix.single u v (1 : ℂ) ⊗ₖ M) *
          (Matrix.single w w (1 : ℂ) ⊗ₖ pauliCorrection w)ᴴ =
        if w = u ∧ w = v then
          Matrix.single w w (1 : ℂ) ⊗ₖ (pauliCorrection w * M * (pauliCorrection w)ᴴ)
        else 0 := by
    intro w u v M
    rw [conjTranspose_kronecker, conjTranspose_single, star_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul]
    by_cases hwu : w = u
    · subst hwu
      by_cases hwv : w = v
      · subst hwv
        simp [Matrix.single_mul_single_same]
      · simp only [true_and, hwv, ↓reduceIte, Matrix.single_mul_single_same, one_mul]
        rw [Matrix.single_mul_single_of_ne (h := Ne.symm hwv)]
        ext p q; simp
    · simp only [hwu, false_and, ↓reduceIte]
      rw [Matrix.single_mul_single_of_ne (h := hwu)]
      ext p q; simp
  have hrec_single : ∀ (k : κ),
      recoveryChannel (filterUnitary (E k) *
          (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) * (filterUnitary (E k))ᴴ) =
        (∑ u : AncillaBasis ι,
            ((‖pauliCoeff (E k) u.1 u.2‖ ^ 2 : ℝ) : ℂ) • Matrix.single u u (1 : ℂ)) ⊗ₖ ρ := by
    intro k
    rw [filterUnitary_conj_zero_kronecker, recoveryChannel]
    have hinner : ∀ w : AncillaBasis ι,
        (Matrix.single w w (1 : ℂ) ⊗ₖ pauliCorrection w) *
            (∑ u : AncillaBasis ι, ∑ v : AncillaBasis ι,
              (pauliCoeff (E k) u.1 u.2 * star (pauliCoeff (E k) v.1 v.2)) •
                (Matrix.single u v (1 : ℂ) ⊗ₖ
                  (hermPauliString u.1 u.2 * ρ * hermPauliString v.1 v.2))) *
            (Matrix.single w w (1 : ℂ) ⊗ₖ pauliCorrection w)ᴴ =
          ((‖pauliCoeff (E k) w.1 w.2‖ ^ 2 : ℝ) : ℂ) • (Matrix.single w w (1 : ℂ) ⊗ₖ ρ) := by
      intro w
      rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single w]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single w]
        · rw [Matrix.mul_smul, Matrix.smul_mul, hsingle_term]
          simp only [and_self, ↓reduceIte]
          have hcancel :
              pauliCorrection w * (hermPauliString w.1 w.2 * ρ * hermPauliString w.1 w.2) *
                  (pauliCorrection w)ᴴ = ρ := by
            have hleft : pauliCorrection w * hermPauliString w.1 w.2 =
                Complex.I ^ yCount w.1 w.2 • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) :=
              pauliCorrection_mul_hermPauliString w
            have hright : hermPauliString w.1 w.2 * (pauliCorrection w)ᴴ =
                star (Complex.I ^ yCount w.1 w.2) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
              have h := congrArg conjTranspose hleft
              rw [conjTranspose_mul, (isHermitian_hermPauliString w.1 w.2).eq,
                conjTranspose_smul, conjTranspose_one] at h
              exact h
            have hphase : Complex.I ^ yCount w.1 w.2 * star (Complex.I ^ yCount w.1 w.2) = 1 := by
              rw [star_pow, ← mul_pow]
              simp
            calc
              pauliCorrection w * (hermPauliString w.1 w.2 * ρ * hermPauliString w.1 w.2) *
                    (pauliCorrection w)ᴴ
                  = (pauliCorrection w * hermPauliString w.1 w.2) * ρ *
                      (hermPauliString w.1 w.2 * (pauliCorrection w)ᴴ) := by
                    simp [Matrix.mul_assoc]
              _ = (Complex.I ^ yCount w.1 w.2 • (1 : Matrix _ _ ℂ)) * ρ *
                    (star (Complex.I ^ yCount w.1 w.2) • (1 : Matrix _ _ ℂ)) := by
                    rw [hleft, hright]
              _ = (Complex.I ^ yCount w.1 w.2 * star (Complex.I ^ yCount w.1 w.2)) • ρ := by
                    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
                      smul_smul, mul_comm]
              _ = ρ := by rw [hphase, one_smul]
          rw [hcancel]
          congr 1
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        · intro v _ hv
          rw [Matrix.mul_smul, Matrix.smul_mul, hsingle_term]
          simp only [hv.symm, and_false, ↓reduceIte, smul_zero]
        · simp
      · intro u _ hu
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hsingle_term]
        simp only [hu.symm, false_and, ↓reduceIte, smul_zero]
      · simp
    simp_rw [hinner]
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
      Finset.sum_mul, Matrix.single_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hrec_sum :
      recoveryChannel (filterOutputDensity E ρ) =
        ∑ k : κ, recoveryChannel (filterUnitary (E k) *
          (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) * (filterUnitary (E k))ᴴ) := by
    simp only [recoveryChannel, filterOutputDensity, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hrec_sum]
  simp_rw [hrec_single]
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- The effective reduced system channel of the quantum filter after discarding the `2|ι|` ancilla
qubits via `Cslib.Quantum.partialTraceLeft`. -/
noncomputable def quantumFilterChannel {κ : Type*} [Fintype κ]
    (E : κ → Matrix (ι → Bool) (ι → Bool) ℂ) (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  partialTraceLeft (recoveryChannel (filterOutputDensity E ρ))

/-- **Main Quantum Filter Theorem** (Appendix B, `main.tex:485`, `main.tex:575`):
for any trace-preserving Kraus channel `{E_k}` (`∑_k E_kᴴ E_k = 1`) and any input state `ρ`
(pure or mixed), the quantum filter reduces identically to the identity channel on the data
register. -/
theorem quantumFilterChannel_eq_id {κ : Type*} [Fintype κ]
    (E : κ → Matrix (ι → Bool) (ι → Bool) ℂ) (hTP : ∑ k : κ, (E k)ᴴ * E k = 1)
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    quantumFilterChannel E ρ = ρ := by
  rw [quantumFilterChannel, recoveryChannel_filterOutputDensity, partialTraceLeft_kronecker]
  have htr :
      (∑ k : κ, ∑ u : AncillaBasis ι,
          ((‖pauliCoeff (E k) u.1 u.2‖ ^ 2 : ℝ) : ℂ) • Matrix.single u u (1 : ℂ)).trace = 1 := by
    rw [trace_sum]
    have htr_k : ∀ k : κ,
        (∑ u : AncillaBasis ι,
            ((‖pauliCoeff (E k) u.1 u.2‖ ^ 2 : ℝ) : ℂ) • Matrix.single u u (1 : ℂ)).trace =
          ∑ x : ι → Bool, ∑ z : ι → Bool, ((‖pauliCoeff (E k) x z‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [trace_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      rw [trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one]
    simp_rw [htr_k]
    exact sum_kraus_normSq_pauliCoeff E hTP
  rw [htr, one_smul]

/-- Specialization of the Quantum Filter Theorem to a single unitary operator `U` (the case
`ℰ(ρ) = Cᴴ ρ C` used in Section 4, `main.tex:435`, `main.tex:485`). -/
theorem quantumFilter_unitary_eq_id (U : unitaryGroup (ι → Bool) ℂ)
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) :
    partialTraceLeft (recoveryChannel
      (filterUnitary (U : Matrix _ _ ℂ) * (Matrix.single (0, 0) (0, 0) (1 : ℂ) ⊗ₖ ρ) *
        (filterUnitary (U : Matrix _ _ ℂ))ᴴ)) = ρ := by
  have hTP : ∑ _ : Unit,
      (U : Matrix (ι → Bool) (ι → Bool) ℂ)ᴴ * (U : Matrix (ι → Bool) (ι → Bool) ℂ) = 1 := by
    simp [unitary_conjTranspose_mul]
  have h := quantumFilterChannel_eq_id (fun _ : Unit => (U : Matrix (ι → Bool) (ι → Bool) ℂ)) hTP ρ
  rw [quantumFilterChannel, filterOutputDensity_unit] at h
  exact h

end GeneralFilter

end Papers.arxiv_2511_19732
