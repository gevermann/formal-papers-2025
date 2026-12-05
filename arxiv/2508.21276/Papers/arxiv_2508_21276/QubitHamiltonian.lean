module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Van Raamsdonk, "Finite entropy sums in
   quantum field theory", arXiv:2508.21276 (v1), https://arxiv.org/abs/2508.21276v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21276.QubitGroundSpace
public import Mathlib.Data.Finset.NoncommProd

/-!
# Positive-Semidefinite Graph and Pauli Hamiltonians

Formalization of the second half of Section 5 (`main.tex:734–745`) of Mark Van Raamsdonk, *Finite
entropy sums in quantum field theory* (`arXiv:2508.21276v1`): the positive semidefinite graph
Hamiltonian `H_G = 𝒪_G† 𝒪_G = ∑_{e ∈ E} |e⟩⟨e| = 2^{|V|} ∑_{e ∈ E} P_e P_Ω P_e`, its zero-energy
ground-state space `ker H_G = ℋ_0^G`, single-qubit Pauli operators `X_i, Y_i, Z_i`, commuting
transverse factors `∏_{k ∉ e} (I + X_k)`, and the Pauli Hamiltonian identity `H_G^Pauli = 2 H_G`.

## Main declarations

* `Papers.arxiv_2508_21276.qubitHamiltonian`,
  `Papers.arxiv_2508_21276.qubitHamiltonian_eq_adjoint_comp_edgeQubitMap`,
  `Papers.arxiv_2508_21276.omegaProj`, and
  `Papers.arxiv_2508_21276.ker_qubitHamiltonian_eq_qubitSafeSubspace`: `H_G = 𝒪_G† 𝒪_G`,
  projector decomposition `P_e P_Ω P_e`, self-adjointness, nonnegativity, and `ker H_G = ℋ_0^G`.
* `Papers.arxiv_2508_21276.qubitPauliX`, `Papers.arxiv_2508_21276.qubitPauliY`,
  `Papers.arxiv_2508_21276.qubitPauliZ`, `Papers.arxiv_2508_21276.transversePlusProd`,
  `Papers.arxiv_2508_21276.pauliHamiltonian`,
  `Papers.arxiv_2508_21276.pauliHamiltonian_eq_two_smul_qubitHamiltonian`, and
  `Papers.arxiv_2508_21276.ker_pauliHamiltonian_eq_qubitSafeSubspace`: multi-qubit Pauli
  realization and ground-space theorem.

## Source correspondence

* Section 5 (`main.tex:734–745`): `qubitHamiltonian`,
  `qubitHamiltonian_eq_adjoint_comp_edgeQubitMap`, `omegaOuterProd`, `omegaProj`,
  `oppositeSpinProj_comp_omegaProj_comp`, `inner_qubitHamiltonian_re_eq_norm_sq`,
  `ker_qubitHamiltonian_eq_qubitSafeSubspace`, `qubitPauliX`, `qubitPauliY`, `qubitPauliZ`,
  `transversePlusProd`, `pauliEdgeTerm_eq_two_smul_ketBra`, `pauliHamiltonian`,
  `pauliHamiltonian_eq_two_smul_qubitHamiltonian`, `ker_pauliHamiltonian_eq_qubitSafeSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

open scoped symmDiff

section EdgeOperatorAndHamiltonian

/-- The `n`-qubit graph Hamiltonian `H_G = ∑_{e ∈ E} |e⟩⟨e|`. -/
noncomputable def qubitHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) := by
  classical
  exact ∑ e : G.edgeSet, ketBra (edgeQubitState G e.1) (edgeQubitState G e.1)

/-- Definitional sum expansion of `qubitHamiltonian`. -/
theorem qubitHamiltonian_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    qubitHamiltonian G =
      ∑ e : G.edgeSet, ketBra (edgeQubitState G e.1) (edgeQubitState G e.1) := by
  unfold qubitHamiltonian
  convert rfl

/-- Action of `qubitHamiltonian G` on an `n`-qubit state `Ψ`. -/
theorem qubitHamiltonian_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Ψ : EuclideanSpace ℂ (Finset V)) :
    qubitHamiltonian G Ψ =
      ∑ e : G.edgeSet, inner ℂ (edgeQubitState G e.1) Ψ • edgeQubitState G e.1 := by
  rw [qubitHamiltonian_def, sum_apply]
  simp

/-- Factorization `𝒪_G† 𝒪_G = H_G` of the `n`-qubit graph Hamiltonian. -/
theorem qubitHamiltonian_eq_adjoint_comp_edgeQubitMap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ContinuousLinearMap.adjoint (edgeQubitMap G)).comp (edgeQubitMap G) =
      qubitHamiltonian G := by
  refine ContinuousLinearMap.ext fun Ψ ↦ ext_inner_left ℂ fun Φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
    qubitHamiltonian_apply, inner_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [RCLike.inner_apply, edgeQubitMap_apply, edgeQubitMap_apply, inner_smul_right,
    inner_conj_symm]

/-- Unnormalized rank-one operator `|Ω⟩⟨Ω|` onto the all-plus state. -/
noncomputable def omegaOuterProd {V : Type*} [Fintype V] :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) :=
  ketBra (allPlusState (V := V)) allPlusState

/-- Definitional expansion of `omegaOuterProd`. -/
theorem omegaOuterProd_def {V : Type*} [Fintype V] :
    omegaOuterProd (V := V) = ketBra (allPlusState (V := V)) allPlusState := by
  rfl

/-- Normalized orthogonal projector `P_Ω = 2^{-|V|} |Ω⟩⟨Ω|` onto `|Ω⟩`. -/
noncomputable def omegaProj {V : Type*} [Fintype V] :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) :=
  ((2 : ℂ)⁻¹ ^ Fintype.card V) • omegaOuterProd

/-- Definitional expansion of `omegaProj`. -/
theorem omegaProj_def {V : Type*} [Fintype V] :
    omegaProj (V := V) = ((2 : ℂ)⁻¹ ^ Fintype.card V) • omegaOuterProd := by
  rfl

/-- Idempotence `P_Ω² = P_Ω` of the normalized projector onto `|Ω⟩`. -/
@[simp]
theorem omegaProj_idem {V : Type*} [Fintype V] :
    (omegaProj (V := V)).comp omegaProj = omegaProj := by
  rw [omegaProj_def, omegaOuterProd_def, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ketBra_comp_ketBra, inner_allPlusState_self, smul_smul,
    smul_smul]
  congr 1
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]

/-- Self-adjointness `P_Ω† = P_Ω` of `omegaProj`. -/
@[simp]
theorem omegaProj_adjoint {V : Type*} [Fintype V] :
    ContinuousLinearMap.adjoint (omegaProj (V := V)) = omegaProj := by
  rw [omegaProj_def, omegaOuterProd_def, map_smulₛₗ, ketBra_adjoint]
  congr 1
  simp [map_ofNat]

/-- For an edge `{i, j}` of `G`, `P_{ij} |Ω⟩⟨Ω| P_{ij} = |ij⟩⟨ij|`. -/
theorem oppositeSpinProj_comp_omegaOuterProd_comp {V : Type*} [Fintype V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    (oppositeSpinProj i j).comp (omegaOuterProd.comp (oppositeSpinProj i j)) =
      ketBra (edgeQubitState G s(i, j)) (edgeQubitState G s(i, j)) := by
  ext Ψ σ
  simp only [ContinuousLinearMap.comp_apply, omegaOuterProd_def, ketBra_apply, map_smul]
  rw [← edgeQubitState_sym2_eq_oppositeSpinProj_allPlusState hadj,
    ← inner_edgeQubitState_sym2_eq hadj]

/-- Normalized projector identity `2^{|V|} P_{ij} P_Ω P_{ij} = |ij⟩⟨ij|` for `G.Adj i j`. -/
theorem oppositeSpinProj_comp_omegaProj_comp {V : Type*} [Fintype V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    ((2 : ℂ) ^ Fintype.card V) •
        ((oppositeSpinProj i j).comp (omegaProj.comp (oppositeSpinProj i j))) =
      ketBra (edgeQubitState G s(i, j)) (edgeQubitState G s(i, j)) := by
  rw [omegaProj_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_smul,
    oppositeSpinProj_comp_omegaOuterProd_comp hadj]

/-- Lift of `oppositeSpinProj` to unordered vertex pairs `Sym2 V`. -/
noncomputable def oppositeSpinSym2Proj {V : Type*} [Fintype V] (e : Sym2 V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) :=
  Sym2.lift ⟨oppositeSpinProj, oppositeSpinProj_symm⟩ e

@[simp]
theorem oppositeSpinSym2Proj_mk {V : Type*} [Fintype V] (i j : V) :
    oppositeSpinSym2Proj s(i, j) = oppositeSpinProj i j := by
  rfl

/-- Expansion of `qubitHamiltonian G` as `∑_{e ∈ E} P_e |Ω⟩⟨Ω| P_e`. -/
theorem qubitHamiltonian_eq_sum_omegaOuterProd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    qubitHamiltonian G =
      ∑ e : G.edgeSet,
        (oppositeSpinSym2Proj e.1).comp (omegaOuterProd.comp (oppositeSpinSym2Proj e.1)) := by
  rw [qubitHamiltonian_def]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact (oppositeSpinProj_comp_omegaOuterProd_comp he).symm

/-- Expansion of `qubitHamiltonian G` in terms of the normalized projector `P_Ω`:
`H_G = 2^{|V|} ∑_{e ∈ E} P_e P_Ω P_e`. -/
theorem qubitHamiltonian_eq_two_pow_smul_sum_omegaProj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    qubitHamiltonian G =
      ((2 : ℂ) ^ Fintype.card V) •
        ∑ e : G.edgeSet,
          (oppositeSpinSym2Proj e.1).comp (omegaProj.comp (oppositeSpinSym2Proj e.1)) := by
  rw [qubitHamiltonian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact (oppositeSpinProj_comp_omegaProj_comp he).symm

/-- Self-adjointness `H_G† = H_G` of the `n`-qubit graph Hamiltonian. -/
@[simp]
theorem qubitHamiltonian_adjoint {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ContinuousLinearMap.adjoint (qubitHamiltonian G) = qubitHamiltonian G := by
  classical
  rw [qubitHamiltonian_def, map_sum]
  simp_rw [ketBra_adjoint]

/-- Expectation value formula `⟨Ψ | H_G Ψ⟩ = (‖𝒪_G Ψ‖² : ℂ)`. -/
theorem inner_qubitHamiltonian_eq_norm_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ Ψ (qubitHamiltonian G Ψ) = ((‖edgeQubitMap G Ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← qubitHamiltonian_eq_adjoint_comp_edgeQubitMap G, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Real part of `⟨Ψ | H_G Ψ⟩` equals `‖𝒪_G Ψ‖²`. -/
theorem inner_qubitHamiltonian_re_eq_norm_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Ψ : EuclideanSpace ℂ (Finset V)) :
    (inner ℂ Ψ (qubitHamiltonian G Ψ)).re = ‖edgeQubitMap G Ψ‖ ^ 2 := by
  rw [inner_qubitHamiltonian_eq_norm_sq, Complex.ofReal_re]

/-- Nonnegativity `0 ≤ Re ⟨Ψ | H_G Ψ⟩` (positive semidefiniteness of `H_G`). -/
theorem inner_qubitHamiltonian_re_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    0 ≤ (inner ℂ Ψ (qubitHamiltonian G Ψ)).re := by
  classical
  rw [inner_qubitHamiltonian_re_eq_norm_sq]
  positivity

/-- Vanishing imaginary part `Im ⟨Ψ | H_G Ψ⟩ = 0` for every state `Ψ`. -/
theorem inner_qubitHamiltonian_im_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    (inner ℂ Ψ (qubitHamiltonian G Ψ)).im = 0 := by
  classical
  rw [inner_qubitHamiltonian_eq_norm_sq, Complex.ofReal_im]

/-- Ground-state space theorem: the kernel of `qubitHamiltonian G` equals `qubitSafeSubspace G`. -/
theorem ker_qubitHamiltonian_eq_qubitSafeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    LinearMap.ker (qubitHamiltonian G).toLinearMap = qubitSafeSubspace G := by
  classical
  rw [← qubitHamiltonian_eq_adjoint_comp_edgeQubitMap G,
    ContinuousLinearMap.ker_adjoint_comp_self]
  exact ker_edgeQubitMap_eq_qubitSafeSubspace G

/-- Zero-energy characterization: `⟨Ψ | H_G Ψ⟩ = 0 ↔ Ψ ∈ qubitSafeSubspace G`. -/
theorem inner_qubitHamiltonian_eq_zero_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ Ψ (qubitHamiltonian G Ψ) = 0 ↔ Ψ ∈ qubitSafeSubspace G := by
  classical
  rw [inner_qubitHamiltonian_eq_norm_sq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero,
    ← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, ker_edgeQubitMap_eq_qubitSafeSubspace]

end EdgeOperatorAndHamiltonian

section PauliHamiltonian

/-- Single-qubit Pauli `X_i` operator acting on qubit `i` by spin flip `|σ⟩ ↦ |σ ∆ {i}⟩`. -/
noncomputable def qubitPauliX {V : Type*} [Fintype V] (i : V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) := by
  classical
  refine LinearMap.toContinuousLinearMap
    { toFun := fun Ψ ↦ WithLp.toLp 2 fun σ ↦ Ψ (σ ∆ {i})
      map_add' := fun Ψ₁ Ψ₂ ↦ by ext σ; rfl
      map_smul' := fun c Ψ ↦ by ext σ; rfl }

/-- Coordinatewise action of `qubitPauliX i`. -/
theorem qubitPauliX_def {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    qubitPauliX i Ψ = WithLp.toLp 2 fun σ ↦ Ψ (σ ∆ {i}) := by
  ext σ
  unfold qubitPauliX
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  convert rfl

@[simp]
theorem qubitPauliX_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (Ψ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    qubitPauliX i Ψ σ = Ψ (σ ∆ {i}) := by
  rw [qubitPauliX_def]

@[simp]
theorem qubitPauliX_qubitBasis {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (σ : Finset V) :
    qubitPauliX i (qubitBasis σ) = qubitBasis (σ ∆ {i}) := by
  ext τ
  rw [qubitPauliX_apply, qubitBasis_apply, qubitBasis_apply]
  have hiff : τ ∆ {i} = σ ↔ τ = σ ∆ {i} := by
    constructor <;> intro h <;> subst h <;> simp
  exact if_congr hiff rfl rfl

/-- Single-qubit Pauli `Y_i` operator acting in the `S_z` basis (`i ∈ σ` up, `i ∉ σ` down) by
`|σ⟩ ↦ (if i ∈ σ then i else -i) • |σ ∆ {i}⟩`. -/
noncomputable def qubitPauliY {V : Type*} [Fintype V] (i : V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) := by
  classical
  refine LinearMap.toContinuousLinearMap
    { toFun := fun Ψ ↦ WithLp.toLp 2 fun σ ↦
        (if i ∈ σ then -Complex.I else Complex.I) * Ψ (σ ∆ {i})
      map_add' := fun Ψ₁ Ψ₂ ↦ by
        ext σ
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add]
      map_smul' := fun c Ψ ↦ by
        ext σ
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

/-- Coordinatewise action of `qubitPauliY i`. -/
theorem qubitPauliY_def {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    qubitPauliY i Ψ =
      WithLp.toLp 2 fun σ ↦ (if i ∈ σ then -Complex.I else Complex.I) * Ψ (σ ∆ {i}) := by
  ext σ
  unfold qubitPauliY
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  convert rfl

@[simp]
theorem qubitPauliY_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (Ψ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    qubitPauliY i Ψ σ = (if i ∈ σ then -Complex.I else Complex.I) * Ψ (σ ∆ {i}) := by
  rw [qubitPauliY_def]

@[simp]
theorem qubitPauliY_qubitBasis {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (σ : Finset V) :
    qubitPauliY i (qubitBasis σ) =
      (if i ∈ σ then Complex.I else -Complex.I) • qubitBasis (σ ∆ {i}) := by
  ext τ
  simp only [qubitPauliY_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, qubitBasis_apply]
  by_cases h : τ = σ ∆ {i}
  · subst h
    have hmem : i ∈ σ ∆ {i} ↔ i ∉ σ := by simp [Finset.mem_symmDiff]
    simp only [symmDiff_symmDiff_cancel_right, ↓reduceIte, mul_one, hmem]
    by_cases hi : i ∈ σ <;> simp [hi]
  · have h' : τ ∆ {i} ≠ σ := fun heq ↦ h (by rw [← heq, symmDiff_symmDiff_cancel_right])
    simp [h, h']

/-- Single-qubit Pauli `Z_i` operator acting in the `S_z` basis by
`|σ⟩ ↦ (if i ∈ σ then 1 else -1) • |σ⟩`. -/
noncomputable def qubitPauliZ {V : Type*} [Fintype V] (i : V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) := by
  classical
  refine LinearMap.toContinuousLinearMap
    { toFun := fun Ψ ↦ WithLp.toLp 2 fun σ ↦ (if i ∈ σ then 1 else -1) * Ψ σ
      map_add' := fun Ψ₁ Ψ₂ ↦ by
        ext σ
        simp only [WithLp.ofLp_add, Pi.add_apply, mul_add]
      map_smul' := fun c Ψ ↦ by
        ext σ
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

/-- Coordinatewise action of `qubitPauliZ i`. -/
theorem qubitPauliZ_def {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    qubitPauliZ i Ψ = WithLp.toLp 2 fun σ ↦ (if i ∈ σ then 1 else -1) * Ψ σ := by
  ext σ
  unfold qubitPauliZ
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem qubitPauliZ_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (Ψ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    qubitPauliZ i Ψ σ = (if i ∈ σ then 1 else -1) * Ψ σ := by
  rw [qubitPauliZ_def]

@[simp]
theorem qubitPauliZ_qubitBasis {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (σ : Finset V) :
    qubitPauliZ i (qubitBasis σ) = (if i ∈ σ then 1 else -1) • qubitBasis σ := by
  ext τ
  simp only [qubitPauliZ_apply, WithLp.ofLp_smul, Pi.smul_apply, qubitBasis_apply]
  by_cases h : τ = σ
  · subst h
    simp
  · simp [h]

/-- Involution `X_i² = I` for `qubitPauliX`. -/
@[simp]
theorem qubitPauliX_sq {V : Type*} [Fintype V] (i : V) :
    (qubitPauliX i : EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V)) ^ 2 = 1 := by
  classical
  ext Ψ σ
  simp [sq, ContinuousLinearMap.mul_def]

/-- Involution `Y_i² = I` for `qubitPauliY`. -/
@[simp]
theorem qubitPauliY_sq {V : Type*} [Fintype V] (i : V) :
    (qubitPauliY i : EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V)) ^ 2 = 1 := by
  classical
  ext Ψ σ
  have hmem : i ∈ σ ∆ {i} ↔ i ∉ σ := by simp [Finset.mem_symmDiff]
  simp only [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, qubitPauliY_apply,
    symmDiff_symmDiff_cancel_right, one_apply_eq_self, hmem]
  by_cases hi : i ∈ σ <;> simp [hi, ← mul_assoc]

/-- Involution `Z_i² = I` for `qubitPauliZ`. -/
@[simp]
theorem qubitPauliZ_sq {V : Type*} [Fintype V] (i : V) :
    (qubitPauliZ i : EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V)) ^ 2 = 1 := by
  classical
  ext Ψ σ
  simp only [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, qubitPauliZ_apply,
    one_apply_eq_self]
  by_cases hi : i ∈ σ <;> simp [hi]

/-- Pauli product identity `X_i Y_i = i Z_i`. -/
theorem qubitPauliX_comp_qubitPauliY {V : Type*} [Fintype V] (i : V) :
    (qubitPauliX i).comp (qubitPauliY i) =
      Complex.I • (qubitPauliZ i :
        EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V)) := by
  classical
  ext Ψ σ
  have hmem : i ∈ σ ∆ {i} ↔ i ∉ σ := by simp [Finset.mem_symmDiff]
  simp only [ContinuousLinearMap.comp_apply, qubitPauliX_apply, qubitPauliY_apply,
    symmDiff_symmDiff_cancel_right, smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    qubitPauliZ_apply, hmem]
  by_cases hi : i ∈ σ <;> simp [hi]

/-- Self-adjointness `X_i† = X_i` of `qubitPauliX`. -/
@[simp]
theorem qubitPauliX_adjoint {V : Type*} [Fintype V] (i : V) :
    ContinuousLinearMap.adjoint (qubitPauliX i) = qubitPauliX i := by
  classical
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ₁ Ψ₂
  rw [qubitInner_eq_sum, qubitInner_eq_sum]
  refine Finset.sum_nbij (fun σ ↦ σ ∆ {i})
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg (· ∆ {i}) h)
    (fun τ _ ↦ ⟨τ ∆ {i}, Finset.mem_coe.mpr (Finset.mem_univ _), by simp⟩)
    fun σ _ ↦ ?_
  simp

/-- Self-adjointness `Y_i† = Y_i` of `qubitPauliY`. -/
@[simp]
theorem qubitPauliY_adjoint {V : Type*} [Fintype V] (i : V) :
    ContinuousLinearMap.adjoint (qubitPauliY i) = qubitPauliY i := by
  classical
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ₁ Ψ₂
  rw [qubitInner_eq_sum, qubitInner_eq_sum]
  refine Finset.sum_nbij (fun σ ↦ σ ∆ {i})
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg (· ∆ {i}) h)
    (fun τ _ ↦ ⟨τ ∆ {i}, Finset.mem_coe.mpr (Finset.mem_univ _), by simp⟩)
    fun σ _ ↦ ?_
  have hmem : i ∈ σ ∆ {i} ↔ i ∉ σ := by simp [Finset.mem_symmDiff]
  simp only [qubitPauliY_apply, symmDiff_symmDiff_cancel_right, map_mul, hmem]
  by_cases hi : i ∈ σ <;> simp [hi] <;> ring

/-- Self-adjointness `Z_i† = Z_i` of `qubitPauliZ`. -/
@[simp]
theorem qubitPauliZ_adjoint {V : Type*} [Fintype V] (i : V) :
    ContinuousLinearMap.adjoint (qubitPauliZ i) = qubitPauliZ i := by
  classical
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ₁ Ψ₂
  rw [qubitInner_eq_sum, qubitInner_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [qubitPauliZ_apply, map_mul]
  by_cases hi : i ∈ σ <;> simp [hi]

/-- Pairwise commutativity `[X_j, X_k] = 0` for all vertices `j, k : V`. -/
theorem commute_qubitPauliX {V : Type*} [Fintype V] (j k : V) :
    Commute (qubitPauliX j) (qubitPauliX k) := by
  classical
  rw [Commute, SemiconjBy]
  ext Ψ σ
  simp [ContinuousLinearMap.mul_def, symmDiff_right_comm]

/-- Pairwise commutativity `[I + X_j, I + X_k] = 0` for all vertices `j, k : V`. -/
theorem commute_one_add_qubitPauliX {V : Type*} [Fintype V] (j k : V) :
    Commute (1 + qubitPauliX j) (1 + qubitPauliX k) := by
  classical
  rw [Commute, SemiconjBy]
  ext Ψ σ
  simp [ContinuousLinearMap.mul_def, add_apply, symmDiff_right_comm]
  ring

/-- Transverse product `∏_{k ∈ s} (I + X_k)` defined via `Finset.noncommProd`. -/
noncomputable def transversePlusProd {V : Type*} [Fintype V] (s : Finset V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) :=
  s.noncommProd (fun k ↦ 1 + qubitPauliX k) fun j _ k _ _ ↦ commute_one_add_qubitPauliX j k

/-- Definitional expansion of `transversePlusProd`. -/
theorem transversePlusProd_def {V : Type*} [Fintype V] (s : Finset V) :
    transversePlusProd s =
      s.noncommProd (fun k ↦ 1 + qubitPauliX k)
        (fun j _ k _ _ ↦ commute_one_add_qubitPauliX j k) := by
  rfl

private lemma transversePlusProd_empty {V : Type*} [Fintype V] :
    transversePlusProd (∅ : Finset V) = 1 := by
  rfl

private lemma transversePlusProd_cons {V : Type*} [Fintype V]
    (a : V) (s : Finset V) (ha : a ∉ s) :
    transversePlusProd (Finset.cons a s ha) =
      (1 + qubitPauliX a) * transversePlusProd s :=
  Finset.noncommProd_cons s a (fun k ↦ 1 + qubitPauliX k) ha _

/-- Explicit action of `transversePlusProd s` as a sum over `α ∈ s.powerset` of subset toggles
`Ψ (σ ∆ α)`. -/
theorem transversePlusProd_apply {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (Ψ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    transversePlusProd s Ψ σ = ∑ α ∈ s.powerset, Ψ (σ ∆ α) := by
  revert σ
  induction s using Finset.cons_induction with
  | empty =>
    intro σ
    have h0 : σ ∆ (∅ : Finset V) = σ := by
      ext x
      simp [Finset.mem_symmDiff]
    simp [transversePlusProd_empty, h0]
  | cons a s ha ih =>
    intro σ
    rw [transversePlusProd_cons, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      add_apply, WithLp.ofLp_add, Pi.add_apply, one_apply_eq_self, qubitPauliX_apply, ih, ih,
      Finset.cons_eq_insert, Finset.sum_powerset_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hanot : a ∉ α := fun hmem ↦ ha (Finset.mem_powerset.mp hα hmem)
    have hins : {a} ∆ α = insert a α := by
      ext x
      by_cases hx : x = a <;> simp [Finset.mem_symmDiff, hx, hanot]
    rw [symmDiff_assoc, hins]

/-- Acting with `∏_{k ∈ V} (I + X_k)` on the all-down state `|∅⟩` produces the all-plus state
`|Ω⟩ = ⊗_k (|↑⟩ + |↓⟩)`. -/
theorem transversePlusProd_univ_empty_eq_allPlusState {V : Type*} [Fintype V] :
    transversePlusProd (Finset.univ : Finset V) (qubitBasis ∅) = allPlusState := by
  classical
  ext σ
  rw [transversePlusProd_apply, allPlusState_apply]
  have hiff : ∀ α : Finset V, σ ∆ α = ∅ ↔ α = σ := fun α ↦ by
    constructor
    · intro h
      have h' := congrArg (σ ∆ ·) h
      have h0 : σ ∆ (∅ : Finset V) = σ := by
        ext x
        simp [Finset.mem_symmDiff]
      simpa [h0] using h'
    · rintro rfl
      exact symmDiff_self _
  simp [qubitBasis_apply, hiff]

private lemma transversePlusProd_compl_pair_apply {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} {σ : Finset V} (hσ : i ∈ σ ↔ j ∉ σ)
    (Ψ : EuclideanSpace ℂ (Finset V)) :
    transversePlusProd (Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j) Ψ σ =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ (i ∈ τ ↔ j ∉ τ) ∧ (i ∈ τ ↔ i ∈ σ)), Ψ τ := by
  rw [transversePlusProd_apply]
  refine Finset.sum_nbij (fun α ↦ σ ∆ α) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro α hα
    have hsub := Finset.mem_powerset.mp hα
    have hiα : i ∉ α := fun h ↦ (Finset.mem_filter.mp (hsub h)).2.1 rfl
    have hjα : j ∉ α := fun h ↦ (Finset.mem_filter.mp (hsub h)).2.2 rfl
    have hi : i ∈ σ ∆ α ↔ i ∈ σ := by simp [Finset.mem_symmDiff, hiα]
    have hj : j ∈ σ ∆ α ↔ j ∈ σ := by simp [Finset.mem_symmDiff, hjα]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨by tauto, hi⟩⟩
  · intro α₁ _ α₂ _ heq
    have h := congrArg (σ ∆ ·) heq
    simpa using h
  · intro τ hτ
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hτ) with ⟨_, hτopp, hτi⟩
    have hτj : j ∈ τ ↔ j ∈ σ := by tauto
    refine ⟨σ ∆ τ, ?_, symmDiff_symmDiff_cancel_left σ τ⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_, ?_⟩
    · rintro rfl
      rw [Finset.mem_symmDiff] at hk
      tauto
    · rintro rfl
      rw [Finset.mem_symmDiff] at hk
      tauto

/-- Two-vertex Pauli interaction term
`(I + X_i X_j + Y_i Y_j - Z_i Z_j) ∏_{k ≠ i, j} (I + X_k)`. -/
noncomputable def pauliEdgeTerm {V : Type*} [Fintype V] (i j : V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) := by
  classical
  exact (1 + (qubitPauliX i).comp (qubitPauliX j) + (qubitPauliY i).comp (qubitPauliY j) -
      (qubitPauliZ i).comp (qubitPauliZ j)).comp
    (transversePlusProd (Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j))

/-- Definitional expansion of `pauliEdgeTerm`. -/
theorem pauliEdgeTerm_def {V : Type*} [Fintype V] [DecidableEq V] (i j : V) :
    pauliEdgeTerm i j =
      (1 + (qubitPauliX i).comp (qubitPauliX j) + (qubitPauliY i).comp (qubitPauliY j) -
          (qubitPauliZ i).comp (qubitPauliZ j)).comp
        (transversePlusProd (Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j)) := by
  unfold pauliEdgeTerm
  congr 2
  ext k
  simp

/-- Symmetry `pauliEdgeTerm i j = pauliEdgeTerm j i` for all vertices `i, j : V`. -/
theorem pauliEdgeTerm_symm {V : Type*} [Fintype V] (i j : V) :
    pauliEdgeTerm i j = pauliEdgeTerm j i := by
  classical
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [pauliEdgeTerm_def, pauliEdgeTerm_def]
    have hfilt : (Finset.univ.filter fun k : V ↦ k ≠ i ∧ k ≠ j) =
        Finset.univ.filter fun k : V ↦ k ≠ j ∧ k ≠ i := by
      ext k
      simp [and_comm]
    rw [hfilt]
    congr 1
    ext Ψ σ
    have hi_j : i ∈ σ ∆ {j} ↔ i ∈ σ := by simp [Finset.mem_symmDiff, hij]
    have hj_i : j ∈ σ ∆ {i} ↔ j ∈ σ := by simp [Finset.mem_symmDiff, Ne.symm hij]
    simp only [sub_apply, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, qubitPauliX_apply,
      qubitPauliY_apply, qubitPauliZ_apply, hi_j, hj_i, symmDiff_right_comm σ {j} {i}]
    ring

/-- Action of the two-qubit factor `I + X_i X_j + Y_i Y_j - Z_i Z_j` for distinct vertices
`i ≠ j`. -/
private lemma twoQubitBellFactor_apply {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) (Φ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    ((1 + (qubitPauliX i).comp (qubitPauliX j) + (qubitPauliY i).comp (qubitPauliY j) -
        (qubitPauliZ i).comp (qubitPauliZ j)) Φ) σ =
      if (i ∈ σ ↔ j ∉ σ) then 2 * (Φ σ + Φ (σ ∆ {i, j})) else 0 := by
  have hj_i : j ∈ σ ∆ {i} ↔ j ∈ σ := by simp [Finset.mem_symmDiff, Ne.symm hij]
  have hpair' : (σ ∆ {i}) ∆ {j} = σ ∆ {i, j} := by
    rw [symmDiff_assoc]
    congr 1
    ext x
    by_cases hx : x = i <;> simp [Finset.mem_symmDiff, hx, hij]
  simp only [sub_apply, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, qubitPauliX_apply,
    qubitPauliY_apply, qubitPauliZ_apply, hj_i, hpair']
  by_cases hi : i ∈ σ <;> by_cases hj : j ∈ σ <;>
    simp [hi, hj, ← mul_assoc] <;> ring

/-- For any edge `{i, j}` of `G`, the Pauli interaction term equals `2 |ij⟩⟨ij|`. -/
theorem pauliEdgeTerm_eq_two_smul_ketBra {V : Type*} [Fintype V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    pauliEdgeTerm i j =
      (2 : ℂ) • ketBra (edgeQubitState G s(i, j)) (edgeQubitState G s(i, j)) := by
  classical
  have hij : i ≠ j := G.ne_of_adj hadj
  ext Ψ σ
  simp only [pauliEdgeTerm_def, ContinuousLinearMap.comp_apply, twoQubitBellFactor_apply hij,
    smul_apply, ketBra_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    edgeQubitState_apply, sym2_mem_cutMap_iff]
  by_cases hopp : (i ∈ σ ↔ j ∉ σ)
  · simp only [hadj, hopp, and_self, ↓reduceIte, mul_one]
    congr 1
    have hσ' : i ∈ σ ∆ {i, j} ↔ j ∉ σ ∆ {i, j} := by
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, hij, or_false]
      tauto
    rw [transversePlusProd_compl_pair_apply hopp Ψ,
      transversePlusProd_compl_pair_apply hσ' Ψ, inner_edgeQubitState_left]
    have hiff_not : ∀ τ : Finset V, (i ∈ τ ↔ i ∈ σ ∆ {i, j}) ↔ ¬(i ∈ τ ↔ i ∈ σ) := by
      intro τ
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, hij, or_false]
      tauto
    simp_rw [hiff_not, ← Finset.filter_filter]
    rw [Finset.sum_filter_add_sum_filter_not]
    simp_rw [sym2_mem_cutMap_iff, hadj, true_and, ← Finset.sum_filter]
  · simp [hadj, hopp]

/-- Lift of `pauliEdgeTerm` to unordered vertex pairs `Sym2 V`. -/
noncomputable def pauliSym2Term {V : Type*} [Fintype V] (e : Sym2 V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) :=
  Sym2.lift ⟨pauliEdgeTerm, pauliEdgeTerm_symm⟩ e

@[simp]
theorem pauliSym2Term_mk {V : Type*} [Fintype V] (i j : V) :
    pauliSym2Term s(i, j) = pauliEdgeTerm i j := by
  rfl

/-- The multi-qubit Pauli graph Hamiltonian
`H_G^{\mathrm{Pauli}} = ∑_{\{i, j\} ∈ E} (I + X_i X_j + Y_i Y_j - Z_i Z_j) ∏_{k ≠ i, j} (I + X_k)`.
-/
noncomputable def pauliHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) := by
  classical
  exact ∑ e : G.edgeSet, pauliSym2Term e.1

/-- Definitional sum expansion of `pauliHamiltonian`. -/
theorem pauliHamiltonian_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    pauliHamiltonian G = ∑ e : G.edgeSet, pauliSym2Term e.1 := by
  unfold pauliHamiltonian
  convert rfl

/-- Exact operator identity relating the Pauli Hamiltonian and `qubitHamiltonian`:
`pauliHamiltonian G = 2 • qubitHamiltonian G`. -/
theorem pauliHamiltonian_eq_two_smul_qubitHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    pauliHamiltonian G = (2 : ℂ) • qubitHamiltonian G := by
  classical
  rw [pauliHamiltonian_def, qubitHamiltonian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact pauliEdgeTerm_eq_two_smul_ketBra he

/-- Self-adjointness of `pauliHamiltonian G`. -/
@[simp]
theorem pauliHamiltonian_adjoint {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ContinuousLinearMap.adjoint (pauliHamiltonian G) = pauliHamiltonian G := by
  rw [pauliHamiltonian_eq_two_smul_qubitHamiltonian, map_smulₛₗ, qubitHamiltonian_adjoint]
  congr 1
  exact map_ofNat (starRingEnd ℂ) 2

/-- The ground-state kernel of `pauliHamiltonian G` equals `qubitSafeSubspace G`. -/
theorem ker_pauliHamiltonian_eq_qubitSafeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    LinearMap.ker (pauliHamiltonian G).toLinearMap = qubitSafeSubspace G := by
  rw [pauliHamiltonian_eq_two_smul_qubitHamiltonian]
  ext Ψ
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_zero,
    OfNat.ofNat_ne_zero, false_or]
  rw [← ker_qubitHamiltonian_eq_qubitSafeSubspace G, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

end PauliHamiltonian

end Papers.arxiv_2508_21276
