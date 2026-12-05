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

public import Papers.arxiv_2508_21276.GraphFourierBasis
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Many-Body Qubit Hilbert Space and Opposite-Spin Ground Space

Formalization of the first half of Section 5 (`main.tex:710–736, 744`) of Mark Van Raamsdonk,
*Finite entropy sums in quantum field theory* (`arXiv:2508.21276v1`): the `|V|`-qubit Hilbert space
`ℋ_G = EuclideanSpace ℂ (Finset V)`, computational `S_z` basis `{|σ⟩}`, uniform state `|Ω⟩`,
opposite-spin projectors `P_{ij}`, edge states `|e⟩`, zero-edge-sum subspace `ℋ_0^G`, exact
complexification correspondence with `𝒯_G`, and the edge operator `𝒪_G` with `ker 𝒪_G = ℋ_0^G`.

## Main declarations

* `Papers.arxiv_2508_21276.qubitBasis`, `Papers.arxiv_2508_21276.qubitOrthonormalBasis`, and
  `Papers.arxiv_2508_21276.allPlusState`: computational `S_z` basis and `|Ω⟩ = ∑_σ |σ⟩`.
* `Papers.arxiv_2508_21276.oppositeSpinProj`, `Papers.arxiv_2508_21276.edgeQubitState`, and
  `Papers.arxiv_2508_21276.qubitSafeSubspace`: opposite-spin gate `P_{ij}`, edge state `|e⟩`, and
  subspace `ℋ_0^G` defined by opposite-spin sum cancellation.
* `Papers.arxiv_2508_21276.mem_qubitSafeSubspace_iff_real_imag`,
  `Papers.arxiv_2508_21276.span_qubitComplexify_eq_qubitSafeSubspace`,
  `Papers.arxiv_2508_21276.qubitSafeFourierBasis`, and
  `Papers.arxiv_2508_21276.finrank_qubitSafeSubspace`: complexification correspondence and
  `dim_ℂ ℋ_0^G = 2^{|V|} - |E|`.
* `Papers.arxiv_2508_21276.ketBra`, `Papers.arxiv_2508_21276.edgeQubitMap`, and
  `Papers.arxiv_2508_21276.ker_edgeQubitMap_eq_qubitSafeSubspace`: `𝒪_G` and `ker 𝒪_G = ℋ_0^G`.

## Source correspondence

* Section 5 (`main.tex:710–736, 744`): `qubitInner_eq_sum`, `qubitBasis`, `qubitOrthonormalBasis`,
  `allPlusState`, `oppositeSpinProj`, `edgeQubitState`, `qubitSafeSubspace`,
  `mem_qubitSafeSubspace_iff_real_imag`, `span_qubitComplexify_eq_qubitSafeSubspace`,
  `qubitSafeFourierBasis`, `finrank_qubitSafeSubspace`, `ketBra`, `edgeQubitMap`,
  `ker_edgeQubitMap_eq_qubitSafeSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

open Module
open scoped symmDiff

section QubitHilbertSpace

/-- Explicit sesquilinear inner product formula `(Ψ₁, Ψ₂) = ∑ σ, conj(Ψ₁ σ) * Ψ₂ σ` on the
`n`-qubit Hilbert space `EuclideanSpace ℂ (Finset V)`. -/
theorem qubitInner_eq_sum {V : Type*} [Fintype V]
    (Ψ₁ Ψ₂ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ Ψ₁ Ψ₂ = ∑ σ : Finset V, starRingEnd ℂ (Ψ₁ σ) * Ψ₂ σ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Computational `S_z`-eigenbasis state `|σ⟩` in `EuclideanSpace ℂ (Finset V)`, where spin `i` is
up (`|↑⟩`) iff `i ∈ σ` and down (`|↓⟩`) iff `i ∉ σ`. -/
noncomputable def qubitBasis {V : Type*} (σ : Finset V) :
    EuclideanSpace ℂ (Finset V) := by
  classical
  exact EuclideanSpace.single σ (1 : ℂ)

/-- Definitional expansion of `qubitBasis` as `EuclideanSpace.single`. -/
theorem qubitBasis_def {V : Type*} [DecidableEq V] (σ : Finset V) :
    qubitBasis σ = EuclideanSpace.single σ (1 : ℂ) := by
  ext τ
  by_cases h : τ = σ <;> simp [qubitBasis, h]

@[simp]
theorem qubitBasis_apply {V : Type*} [DecidableEq V] (σ τ : Finset V) :
    qubitBasis σ τ = if τ = σ then 1 else 0 := by
  rw [qubitBasis_def, PiLp.single_apply]

@[simp]
theorem qubitBasis_apply_self {V : Type*} (σ : Finset V) :
    qubitBasis σ σ = 1 := by
  classical
  simp

/-- Pointwise vanishing of `qubitBasis σ` away from `σ`. -/
theorem qubitBasis_apply_of_ne {V : Type*} {σ τ : Finset V} (h : τ ≠ σ) :
    qubitBasis σ τ = 0 := by
  classical
  simp [h]

@[simp]
theorem inner_qubitBasis_left {V : Type*} [Fintype V]
    (σ : Finset V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ (qubitBasis σ) Ψ = Ψ σ := by
  classical
  simp [qubitBasis_def, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_qubitBasis_right {V : Type*} [Fintype V]
    (σ : Finset V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ Ψ (qubitBasis σ) = starRingEnd ℂ (Ψ σ) := by
  classical
  simp [qubitBasis_def, EuclideanSpace.inner_single_right]

/-- Orthonormality of the computational `S_z` basis `{|σ⟩}` in `EuclideanSpace ℂ (Finset V)`. -/
theorem orthonormal_qubitBasis {V : Type*} [Fintype V] :
    Orthonormal ℂ (qubitBasis (V := V)) := by
  classical
  have h : (qubitBasis (V := V)) = fun σ ↦ EuclideanSpace.single σ (1 : ℂ) :=
    funext qubitBasis_def
  rw [h]
  exact EuclideanSpace.orthonormal_single

/-- Expansion of any state `Ψ : EuclideanSpace ℂ (Finset V)` in the computational basis `{|σ⟩}`. -/
theorem eq_sum_qubitBasis {V : Type*} [Fintype V]
    (Ψ : EuclideanSpace ℂ (Finset V)) :
    Ψ = ∑ σ : Finset V, Ψ σ • qubitBasis σ := by
  classical
  ext τ
  simp [Finset.sum_apply]

/-- Bundled orthonormal computational `S_z` basis `{|σ⟩}` of `EuclideanSpace ℂ (Finset V)`. -/
noncomputable def qubitOrthonormalBasis (V : Type*) [Fintype V] :
    OrthonormalBasis (Finset V) ℂ (EuclideanSpace ℂ (Finset V)) := by
  classical
  exact EuclideanSpace.basisFun (Finset V) ℂ

@[simp]
theorem qubitOrthonormalBasis_apply {V : Type*} [Fintype V] (σ : Finset V) :
    qubitOrthonormalBasis V σ = qubitBasis σ := by
  classical
  simp [qubitOrthonormalBasis, qubitBasis_def]

/-- The unnormalized all-plus product state `|Ω⟩ = ⊗_i (|↑⟩ + |↓⟩) = ∑ σ, |σ⟩`. -/
noncomputable def allPlusState {V : Type*} [Fintype V] :
    EuclideanSpace ℂ (Finset V) :=
  ∑ σ : Finset V, qubitBasis σ

/-- Definitional expansion of `allPlusState` as the sum of computational basis states. -/
theorem allPlusState_def {V : Type*} [Fintype V] :
    allPlusState (V := V) = ∑ σ : Finset V, qubitBasis σ := by
  rfl

@[simp]
theorem allPlusState_apply {V : Type*} [Fintype V] (σ : Finset V) :
    allPlusState σ = 1 := by
  classical
  simp [allPlusState_def, Finset.sum_apply]

/-- Inner product of `allPlusState` with any state `Ψ` equals the sum of amplitudes `∑ σ, Ψ σ`. -/
theorem inner_allPlusState_left {V : Type*} [Fintype V]
    (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ allPlusState Ψ = ∑ σ : Finset V, Ψ σ := by
  rw [qubitInner_eq_sum]
  simp

/-- Self-inner product `⟨+|+⟩ = 2^{|V|}` of `allPlusState`. -/
theorem inner_allPlusState_self {V : Type*} [Fintype V] :
    inner ℂ (allPlusState (V := V)) allPlusState = (2 : ℂ) ^ Fintype.card V := by
  rw [inner_allPlusState_left]
  simp [Fintype.card_finset]

end QubitHilbertSpace

section OppositeSpinAndSafeSubspace

/-- Two-qubit gate `P_{ij}` projecting onto the subspace spanned by computational basis elements
`|σ⟩` with opposite spins at vertices `i` and `j` (`i ∈ σ ↔ j ∉ σ`). -/
noncomputable def oppositeSpinProj {V : Type*} [Fintype V] (i j : V) :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ (Finset V) := by
  classical
  refine LinearMap.toContinuousLinearMap
    { toFun := fun Ψ ↦ WithLp.toLp 2 fun σ ↦ if (i ∈ σ ↔ j ∉ σ) then Ψ σ else 0
      map_add' := fun Ψ₁ Ψ₂ ↦ by
        ext σ
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c Ψ ↦ by
        ext σ
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- Action of `oppositeSpinProj i j` as a coordinatewise filter on `EuclideanSpace ℂ (Finset V)`. -/
theorem oppositeSpinProj_def {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    oppositeSpinProj i j Ψ =
      WithLp.toLp 2 fun σ ↦ if (i ∈ σ ↔ j ∉ σ) then Ψ σ else 0 := by
  ext σ
  unfold oppositeSpinProj
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem oppositeSpinProj_apply {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (Ψ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    oppositeSpinProj i j Ψ σ = if (i ∈ σ ↔ j ∉ σ) then Ψ σ else 0 := by
  rw [oppositeSpinProj_def]

@[simp]
theorem oppositeSpinProj_qubitBasis {V : Type*} [Fintype V] [DecidableEq V]
    (i j : V) (σ : Finset V) :
    oppositeSpinProj i j (qubitBasis σ) =
      if (i ∈ σ ↔ j ∉ σ) then qubitBasis σ else 0 := by
  ext τ
  rw [oppositeSpinProj_apply]
  by_cases hτσ : τ = σ
  · subst hτσ
    split_ifs <;> simp
  · split_ifs <;> simp [hτσ]

/-- Symmetry `P_{ij} = P_{ji}` of the two-qubit opposite-spin projector. -/
theorem oppositeSpinProj_symm {V : Type*} [Fintype V] (i j : V) :
    oppositeSpinProj i j = oppositeSpinProj j i := by
  classical
  ext Ψ σ
  simp only [oppositeSpinProj_apply]
  exact if_congr (by tauto) rfl rfl

/-- Idempotence `P_{ij}² = P_{ij}` of the opposite-spin projector. -/
@[simp]
theorem oppositeSpinProj_idem {V : Type*} [Fintype V] (i j : V) :
    (oppositeSpinProj i j).comp (oppositeSpinProj i j) = oppositeSpinProj i j := by
  classical
  ext Ψ σ
  simp only [ContinuousLinearMap.comp_apply, oppositeSpinProj_apply]
  split_ifs <;> rfl

/-- Self-adjointness `P_{ij}† = P_{ij}` of the opposite-spin projector. -/
@[simp]
theorem oppositeSpinProj_adjoint {V : Type*} [Fintype V] (i j : V) :
    ContinuousLinearMap.adjoint (oppositeSpinProj i j) = oppositeSpinProj i j := by
  classical
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ₁ Ψ₂
  rw [qubitInner_eq_sum, qubitInner_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [oppositeSpinProj_apply]
  split_ifs <;> simp

/-- Edge qubit state `|e⟩` (`|ij⟩` for `e = s(i, j) ∈ G.edgeSet`), assigning amplitude `1` to
computational basis states `|σ⟩` whose cut contains `e` and `0` otherwise. -/
noncomputable def edgeQubitState {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) : EuclideanSpace ℂ (Finset V) := by
  classical
  exact WithLp.toLp 2 fun σ ↦ if e ∈ cutMap G σ then 1 else 0

/-- Definitional expansion of `edgeQubitState`. -/
theorem edgeQubitState_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) :
    edgeQubitState G e = WithLp.toLp 2 fun σ ↦ if e ∈ cutMap G σ then 1 else 0 := by
  unfold edgeQubitState
  convert rfl

@[simp]
theorem edgeQubitState_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) (σ : Finset V) :
    edgeQubitState G e σ = if e ∈ cutMap G σ then 1 else 0 := by
  rw [edgeQubitState_def]

/-- Inner product with `edgeQubitState G e` sums the amplitudes `Ψ σ` over all `σ` whose cut
contains `e`. -/
theorem inner_edgeQubitState_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ (edgeQubitState G e) Ψ =
      ∑ σ : Finset V, if e ∈ cutMap G σ then Ψ σ else 0 := by
  rw [qubitInner_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [edgeQubitState_apply]
  split_ifs <;> simp

/-- For an edge `{i, j}` of `G`, the edge state satisfies `|ij⟩ = P_{ij} |Ω⟩`. -/
theorem edgeQubitState_sym2_eq_oppositeSpinProj_allPlusState {V : Type*} [Fintype V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    edgeQubitState G s(i, j) = oppositeSpinProj i j allPlusState := by
  classical
  ext σ
  simp [sym2_mem_cutMap_iff, hadj]

/-- For an edge `{i, j}` of `G`, `⟨ij | Ψ⟩ = ⟨Ω | P_{ij} Ψ⟩`. -/
theorem inner_edgeQubitState_sym2_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j)
    (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ (edgeQubitState G s(i, j)) Ψ =
      inner ℂ allPlusState (oppositeSpinProj i j Ψ) := by
  rw [edgeQubitState_sym2_eq_oppositeSpinProj_allPlusState hadj,
    ← ContinuousLinearMap.adjoint_inner_right, oppositeSpinProj_adjoint]

/-- The complex `n`-qubit subspace `ℋ_0^G` on which the sum of computational-basis amplitudes
with opposite spins at `i` and `j` vanishes for every edge `{i, j}` of `G`. -/
noncomputable def qubitSafeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Submodule ℂ (EuclideanSpace ℂ (Finset V)) where
  carrier := {Ψ | ∀ i j : V, G.Adj i j →
    (∑ σ ∈ @Finset.filter (Finset V) (fun σ ↦ i ∈ σ ↔ j ∉ σ)
      (Classical.decPred _) Finset.univ, Ψ σ) = 0}
  add_mem' {Ψ₁ Ψ₂} h₁ h₂ i j hadj := by
    simp only [WithLp.ofLp_add, Pi.add_apply, Finset.sum_add_distrib, h₁ i j hadj, h₂ i j hadj,
      add_zero]
  zero_mem' _ _ _ := by simp
  smul_mem' c {Ψ} h i j hadj := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h i j hadj,
      mul_zero]

/-- Characterization of `qubitSafeSubspace G` directly by the vanishing opposite-spin amplitude sum
across every adjacent pair `G.Adj i j`. -/
theorem mem_qubitSafeSubspace_iff_sum_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    Ψ ∈ qubitSafeSubspace G ↔
      ∀ i j : V, G.Adj i j →
        (∑ σ ∈ @Finset.filter (Finset V) (fun σ ↦ i ∈ σ ↔ j ∉ σ)
          (Classical.decPred _) Finset.univ, Ψ σ) = 0 := by
  rfl

/-- Inner-product characterization of `qubitSafeSubspace G`: `Ψ ∈ ℋ_0^G` if and only if
`⟨e | Ψ⟩ = 0` for every edge `e ∈ G.edgeSet`. -/
theorem qubitSafeSubspace_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Ψ : EuclideanSpace ℂ (Finset V)) :
    Ψ ∈ qubitSafeSubspace G ↔ ∀ e ∈ G.edgeSet, inner ℂ (edgeQubitState G e) Ψ = 0 := by
  classical
  rw [mem_qubitSafeSubspace_iff_sum_eq_zero]
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj i j := he
      rw [inner_edgeQubitState_left]
      simp_rw [sym2_mem_cutMap_iff, hadj, true_and, ← Finset.sum_filter]
      convert h i j hadj
  · intro h i j hadj
    have he := h s(i, j) hadj
    rw [inner_edgeQubitState_left] at he
    simp_rw [sym2_mem_cutMap_iff, hadj, true_and, ← Finset.sum_filter] at he
    convert he

@[simp]
theorem mem_qubitSafeSubspace_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Ψ : EuclideanSpace ℂ (Finset V)) :
    Ψ ∈ qubitSafeSubspace G ↔ ∀ e ∈ G.edgeSet, inner ℂ (edgeQubitState G e) Ψ = 0 :=
  qubitSafeSubspace_def G Ψ

/-- Projector characterization `Ψ ∈ ℋ_0^G ↔ ∀ i j, G.Adj i j → ⟨Ω | P_{ij} Ψ⟩ = 0`. -/
theorem mem_qubitSafeSubspace_iff_oppositeSpinProj {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    Ψ ∈ qubitSafeSubspace G ↔
      ∀ i j : V, G.Adj i j → inner ℂ allPlusState (oppositeSpinProj i j Ψ) = 0 := by
  rw [mem_qubitSafeSubspace_iff]
  constructor
  · intro h i j hadj
    rw [← inner_edgeQubitState_sym2_eq hadj]
    exact h s(i, j) hadj
  · intro h e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [inner_edgeQubitState_sym2_eq he]
      exact h i j he

/-- `qubitSafeSubspace G` is the orthogonal complement of the complex span of the edge states
`{|e⟩ | e ∈ G.edgeSet}`. -/
theorem qubitSafeSubspace_eq_orthogonal_span {V : Type*} [Fintype V] (G : SimpleGraph V) :
    qubitSafeSubspace G =
      (Submodule.span ℂ (Set.range (fun e : G.edgeSet ↦ edgeQubitState G e.1)))ᗮ := by
  ext Ψ
  rw [mem_qubitSafeSubspace_iff, Submodule.mem_orthogonal]
  constructor
  · intro hΨ x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨e, he⟩, rfl⟩
      exact hΨ e he
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  · intro hΨ e he
    exact hΨ (edgeQubitState G e) (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)

end OppositeSpinAndSafeSubspace

section ComplexificationCorrespondence

/-- Coordinatewise real part `EuclideanSpace ℂ (Finset V) →ₗ[ℝ] EuclideanSpace ℝ (Finset V)`. -/
def qubitRealPart {V : Type*} :
    EuclideanSpace ℂ (Finset V) →ₗ[ℝ] EuclideanSpace ℝ (Finset V) where
  toFun Ψ := WithLp.toLp 2 fun σ ↦ (Ψ σ).re
  map_add' Ψ₁ Ψ₂ := by ext σ; simp
  map_smul' c Ψ := by ext σ; simp

/-- Definitional expansion of `qubitRealPart`. -/
theorem qubitRealPart_def {V : Type*} (Ψ : EuclideanSpace ℂ (Finset V)) :
    qubitRealPart Ψ = WithLp.toLp 2 fun σ ↦ (Ψ σ).re := by
  rfl

@[simp]
theorem qubitRealPart_apply {V : Type*} (Ψ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    qubitRealPart Ψ σ = (Ψ σ).re := by
  rfl

/-- Coordinatewise imaginary part
`EuclideanSpace ℂ (Finset V) →ₗ[ℝ] EuclideanSpace ℝ (Finset V)`. -/
def qubitImagPart {V : Type*} :
    EuclideanSpace ℂ (Finset V) →ₗ[ℝ] EuclideanSpace ℝ (Finset V) where
  toFun Ψ := WithLp.toLp 2 fun σ ↦ (Ψ σ).im
  map_add' Ψ₁ Ψ₂ := by ext σ; simp
  map_smul' c Ψ := by ext σ; simp

/-- Definitional expansion of `qubitImagPart`. -/
theorem qubitImagPart_def {V : Type*} (Ψ : EuclideanSpace ℂ (Finset V)) :
    qubitImagPart Ψ = WithLp.toLp 2 fun σ ↦ (Ψ σ).im := by
  rfl

@[simp]
theorem qubitImagPart_apply {V : Type*} (Ψ : EuclideanSpace ℂ (Finset V)) (σ : Finset V) :
    qubitImagPart Ψ σ = (Ψ σ).im := by
  rfl

/-- Canonical `ℝ`-linear embedding of real subset functions into `n`-qubit states. -/
def qubitComplexify {V : Type*} :
    EuclideanSpace ℝ (Finset V) →ₗ[ℝ] EuclideanSpace ℂ (Finset V) where
  toFun T := WithLp.toLp 2 fun σ ↦ (T σ : ℂ)
  map_add' T₁ T₂ := by ext σ; simp
  map_smul' c T := by ext σ; simp

/-- Definitional expansion of `qubitComplexify`. -/
theorem qubitComplexify_def {V : Type*} (T : EuclideanSpace ℝ (Finset V)) :
    qubitComplexify T = WithLp.toLp 2 fun σ ↦ (T σ : ℂ) := by
  rfl

@[simp]
theorem qubitComplexify_apply {V : Type*} (T : EuclideanSpace ℝ (Finset V)) (σ : Finset V) :
    qubitComplexify T σ = (T σ : ℂ) := by
  rfl

@[simp]
theorem qubitRealPart_qubitComplexify {V : Type*} (T : EuclideanSpace ℝ (Finset V)) :
    qubitRealPart (qubitComplexify T) = T := by
  ext σ
  simp

@[simp]
theorem qubitImagPart_qubitComplexify {V : Type*} (T : EuclideanSpace ℝ (Finset V)) :
    qubitImagPart (qubitComplexify T) = 0 := by
  ext σ
  simp

/-- Decomposition `Ψ = qubitComplexify (Re Ψ) + i • qubitComplexify (Im Ψ)` of any `n`-qubit
wavefunction into real and imaginary parts. -/
theorem eq_qubitComplexify_real_add_imag {V : Type*} (Ψ : EuclideanSpace ℂ (Finset V)) :
    Ψ = qubitComplexify (qubitRealPart Ψ) + Complex.I • qubitComplexify (qubitImagPart Ψ) := by
  ext σ
  simpa [add_comm, mul_comm] using (Complex.re_add_im (Ψ σ)).symm

/-- `edgeQubitState G e` is the complexification of the real cut indicator `edgeIndicator G e`. -/
theorem edgeQubitState_eq_qubitComplexify {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) :
    edgeQubitState G e = qubitComplexify (edgeIndicator G e) := by
  classical
  ext σ
  simp only [edgeQubitState_apply, qubitComplexify_apply, edgeIndicator_apply]
  split_ifs <;> simp

/-- Inner product of a complexified real vector `qubitComplexify S` with any complex state `Ψ` in
terms of real `ℓ²` inner products with `qubitRealPart Ψ` and `qubitImagPart Ψ`. -/
theorem inner_qubitComplexify_left {V : Type*} [Fintype V]
    (S : EuclideanSpace ℝ (Finset V)) (Ψ : EuclideanSpace ℂ (Finset V)) :
    inner ℂ (qubitComplexify S) Ψ =
      (inner ℝ S (qubitRealPart Ψ) : ℂ) +
        Complex.I * (inner ℝ S (qubitImagPart Ψ) : ℂ) := by
  rw [qubitInner_eq_sum, inner_eq_sum, inner_eq_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [qubitComplexify_apply, Complex.conj_ofReal, qubitRealPart_apply, qubitImagPart_apply]
  calc
    (S σ : ℂ) * Ψ σ = (S σ : ℂ) * ((Ψ σ).re + (Ψ σ).im * Complex.I) := by
      rw [Complex.re_add_im]
    _ = (S σ : ℂ) * (Ψ σ).re + Complex.I * ((S σ : ℂ) * (Ψ σ).im) := by ring

@[simp]
theorem inner_qubitComplexify {V : Type*} [Fintype V]
    (S T : EuclideanSpace ℝ (Finset V)) :
    inner ℂ (qubitComplexify S) (qubitComplexify T) = (inner ℝ S T : ℂ) := by
  rw [inner_qubitComplexify_left]
  simp

/-- A complex `n`-qubit state `Ψ` lies in `qubitSafeSubspace G` if and only if both its real and
imaginary parts lie in the real safe subspace `safeSubspace G`. -/
theorem mem_qubitSafeSubspace_iff_real_imag {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Ψ : EuclideanSpace ℂ (Finset V)) :
    Ψ ∈ qubitSafeSubspace G ↔
      qubitRealPart Ψ ∈ safeSubspace G ∧ qubitImagPart Ψ ∈ safeSubspace G := by
  simp only [mem_qubitSafeSubspace_iff, mem_safeSubspace_iff, edgeQubitState_eq_qubitComplexify,
    inner_qubitComplexify_left]
  rw [← forall_and]
  refine forall_congr' fun e ↦ ?_
  rw [← forall_and]
  refine forall_congr' fun _ ↦ ?_
  rw [Complex.ext_iff]
  simp

/-- Complexifying any real safe function produces a state in `qubitSafeSubspace G`. -/
theorem qubitComplexify_mem_qubitSafeSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) {T : EuclideanSpace ℝ (Finset V)} (hT : T ∈ safeSubspace G) :
    qubitComplexify T ∈ qubitSafeSubspace G := by
  rw [mem_qubitSafeSubspace_iff_real_imag]
  simp [hT, zero_mem]

/-- Any `ℝ`-spanning set `S` of `safeSubspace G` complexifies to a `ℂ`-spanning set of
`qubitSafeSubspace G`. -/
theorem span_qubitComplexify_eq_qubitSafeSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) {S : Set (EuclideanSpace ℝ (Finset V))}
    (hS : Submodule.span ℝ S = safeSubspace G) :
    Submodule.span ℂ (qubitComplexify '' S) = qubitSafeSubspace G := by
  have hreal_le : ∀ T ∈ Submodule.span ℝ S,
      qubitComplexify T ∈ Submodule.span ℂ (qubitComplexify '' S) := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have hsmul : qubitComplexify (r • x) = (r : ℂ) • qubitComplexify x := by
        ext σ
        simp
      rw [hsmul]
      exact Submodule.smul_mem _ (r : ℂ) hx
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨T, hTS, rfl⟩
    exact qubitComplexify_mem_qubitSafeSubspace G (hS ▸ Submodule.subset_span hTS)
  · intro Ψ hΨ
    obtain ⟨hRe, hIm⟩ := (mem_qubitSafeSubspace_iff_real_imag G Ψ).mp hΨ
    rw [← hS] at hRe hIm
    rw [eq_qubitComplexify_real_add_imag Ψ]
    exact Submodule.add_mem _ (hreal_le _ hRe) (Submodule.smul_mem _ Complex.I (hreal_le _ hIm))

/-- Complexified orthogonal Fourier family in `qubitSafeSubspace G`. -/
noncomputable def qubitSafeFourierVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : SafeFourierIdx G) : qubitSafeSubspace G :=
  ⟨qubitComplexify (safeFourierBasis G i : EuclideanSpace ℝ (Finset V)),
    qubitComplexify_mem_qubitSafeSubspace G (safeFourierBasis G i).2⟩

private lemma linearIndependent_qubitSafeFourierVec {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    LinearIndependent ℂ (qubitSafeFourierVec G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoe := congrArg (Subtype.val : qubitSafeSubspace G → EuclideanSpace ℂ (Finset V)) hc
  rw [Submodule.coe_sum, Submodule.coe_zero] at hcoe
  simp_rw [Submodule.coe_smul_of_tower] at hcoe
  have hre : ∑ j : SafeFourierIdx G, (c j).re • safeFourierBasis G j = 0 := by
    apply Subtype.ext
    have h1 := congrArg qubitRealPart hcoe
    rw [map_sum, map_zero] at h1
    rw [Submodule.coe_sum, Submodule.coe_zero, ← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext σ
    simp [qubitSafeFourierVec]
  have him : ∑ j : SafeFourierIdx G, (c j).im • safeFourierBasis G j = 0 := by
    apply Subtype.ext
    have h2 := congrArg qubitImagPart hcoe
    rw [map_sum, map_zero] at h2
    rw [Submodule.coe_sum, Submodule.coe_zero, ← h2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext σ
    simp [qubitSafeFourierVec]
  exact Complex.ext
    (Fintype.linearIndependent_iff.mp (safeFourierBasis G).linearIndependent _ hre i)
    (Fintype.linearIndependent_iff.mp (safeFourierBasis G).linearIndependent _ him i)

/-- Bundled `ℂ`-basis of `qubitSafeSubspace G` obtained by complexifying `safeFourierBasis G`. -/
noncomputable def qubitSafeFourierBasis {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Basis (SafeFourierIdx G) ℂ (qubitSafeSubspace G) :=
  Basis.mk (linearIndependent_qubitSafeFourierVec G) fun ⟨Ψ, hΨ⟩ _ ↦ by
    classical
    obtain ⟨hRe, hIm⟩ := (mem_qubitSafeSubspace_iff_real_imag G Ψ).mp hΨ
    let R : safeSubspace G := ⟨qubitRealPart Ψ, hRe⟩
    let I : safeSubspace G := ⟨qubitImagPart Ψ, hIm⟩
    have hexp : (⟨Ψ, hΨ⟩ : qubitSafeSubspace G) =
        ∑ i : SafeFourierIdx G,
          (((safeFourierBasis G).repr R i : ℂ) +
            Complex.I * ((safeFourierBasis G).repr I i : ℂ)) • qubitSafeFourierVec G i := by
      apply Subtype.ext
      have hR := congrArg (Subtype.val : safeSubspace G → EuclideanSpace ℝ (Finset V))
        ((safeFourierBasis G).sum_repr R)
      have hI := congrArg (Subtype.val : safeSubspace G → EuclideanSpace ℝ (Finset V))
        ((safeFourierBasis G).sum_repr I)
      rw [Submodule.coe_sum] at hR hI
      simp_rw [Submodule.coe_smul_of_tower] at hR hI
      calc
        Ψ = qubitComplexify R.1 + Complex.I • qubitComplexify I.1 :=
          eq_qubitComplexify_real_add_imag Ψ
        _ = qubitComplexify (∑ i : SafeFourierIdx G,
              (safeFourierBasis G).repr R i • (safeFourierBasis G i : EuclideanSpace ℝ (Finset V)))
            + Complex.I • qubitComplexify (∑ i : SafeFourierIdx G,
              (safeFourierBasis G).repr I i •
                (safeFourierBasis G i : EuclideanSpace ℝ (Finset V))) := by
          rw [← hR, ← hI]
        _ = ((∑ i : SafeFourierIdx G,
              (((safeFourierBasis G).repr R i : ℂ) +
                Complex.I * ((safeFourierBasis G).repr I i : ℂ)) •
                  qubitSafeFourierVec G i : qubitSafeSubspace G) :
                EuclideanSpace ℂ (Finset V)) := by
          rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext σ
          simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            map_smul, qubitComplexify_apply, Submodule.coe_smul_of_tower, qubitSafeFourierVec,
            Complex.real_smul]
          ring
    rw [hexp]
    exact Submodule.sum_smul_mem _ _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩

@[simp]
theorem qubitSafeFourierBasis_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : SafeFourierIdx G) :
    (qubitSafeFourierBasis G i : EuclideanSpace ℂ (Finset V)) =
      qubitComplexify (safeFourierBasis G i : EuclideanSpace ℝ (Finset V)) := by
  rw [qubitSafeFourierBasis, Basis.coe_mk]
  rfl

/-- Complex dimension of `qubitSafeSubspace G`: `dim_ℂ ℋ_0^G = 2^{|V|} - |E|`. -/
theorem finrank_qubitSafeSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank ℂ (qubitSafeSubspace G) = 2 ^ Fintype.card V - G.edgeFinset.card := by
  rw [Module.finrank_eq_card_basis (qubitSafeFourierBasis G),
    ← Module.finrank_eq_card_basis (safeFourierBasis G), finrank_safeSubspace]

end ComplexificationCorrespondence

section EdgeOperatorAndHamiltonian

/-- Rank-one ket-bra operator `|φ⟩⟨ψ| : E →L[ℂ] F` sending `x ↦ ⟨ψ | x⟩ • φ`. -/
noncomputable def ketBra {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (φ : F) (ψ : E) : E →L[ℂ] F :=
  InnerProductSpace.rankOne ℂ φ ψ

/-- Definitional equality between `ketBra` and `InnerProductSpace.rankOne ℂ`. -/
theorem ketBra_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (φ : F) (ψ : E) :
    ketBra φ ψ = InnerProductSpace.rankOne ℂ φ ψ := by
  rfl

@[simp]
theorem ketBra_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (φ : F) (ψ x : E) :
    ketBra φ ψ x = inner ℂ ψ x • φ := by
  rfl

/-- Composition rule `|φ⟩⟨ψ₁| ∘ |ψ₂⟩⟨χ| = ⟨ψ₁ | ψ₂⟩ • |φ⟩⟨χ|`. -/
theorem ketBra_comp_ketBra {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (φ : H) (ψ₁ ψ₂ : F) (χ : E) :
    (ketBra φ ψ₁).comp (ketBra ψ₂ χ) = inner ℂ ψ₁ ψ₂ • ketBra φ χ := by
  rw [ketBra_def, ketBra_def, ketBra_def]
  exact InnerProductSpace.rankOne_comp_rankOne φ ψ₁ ψ₂ χ

/-- Adjoint of a ket-bra operator: `(|φ⟩⟨ψ|)† = |ψ⟩⟨φ|`. -/
@[simp]
theorem ketBra_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (φ : F) (ψ : E) :
    ContinuousLinearMap.adjoint (ketBra φ ψ) = ketBra ψ φ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y x
  rw [ketBra_apply, ketBra_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- Orthonormal basis vector `|ē⟩` of the edge Hilbert space `EuclideanSpace ℂ G.edgeSet`
associated to an edge `e : G.edgeSet`. -/
noncomputable def edgeQubitBasis {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    EuclideanSpace ℂ G.edgeSet := by
  classical
  exact EuclideanSpace.single e (1 : ℂ)

/-- Definitional expansion of `edgeQubitBasis`. -/
theorem edgeQubitBasis_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} (e : G.edgeSet) :
    edgeQubitBasis e = EuclideanSpace.single e (1 : ℂ) := by
  ext e'
  by_cases h : e' = e <;> simp [edgeQubitBasis, h]

@[simp]
theorem edgeQubitBasis_apply {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (e e' : G.edgeSet) :
    edgeQubitBasis e e' = if e' = e then 1 else 0 := by
  rw [edgeQubitBasis_def, PiLp.single_apply]

/-- Orthonormality of `{|ē⟩}` in `EuclideanSpace ℂ G.edgeSet`. -/
theorem orthonormal_edgeQubitBasis {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Orthonormal ℂ (edgeQubitBasis (G := G)) := by
  classical
  have h : (edgeQubitBasis (G := G)) = fun e ↦ EuclideanSpace.single e (1 : ℂ) :=
    funext edgeQubitBasis_def
  rw [h]
  exact EuclideanSpace.orthonormal_single

/-- Linear operator `𝒪_G = ∑_{e ∈ E} |ē⟩⟨e|` from the `n`-qubit Hilbert space to the edge Hilbert
space `EuclideanSpace ℂ G.edgeSet`. -/
noncomputable def edgeQubitMap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    EuclideanSpace ℂ (Finset V) →L[ℂ] EuclideanSpace ℂ G.edgeSet :=
  ∑ e : G.edgeSet, ketBra (edgeQubitBasis e) (edgeQubitState G e.1)

/-- Definitional expansion of `edgeQubitMap` as a sum of ket-bra operators. -/
theorem edgeQubitMap_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeQubitMap G = ∑ e : G.edgeSet, ketBra (edgeQubitBasis e) (edgeQubitState G e.1) := by
  rfl

@[simp]
theorem edgeQubitMap_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ψ : EuclideanSpace ℂ (Finset V)) (e : G.edgeSet) :
    edgeQubitMap G Ψ e = inner ℂ (edgeQubitState G e.1) Ψ := by
  classical
  rw [edgeQubitMap_def, sum_apply]
  simp [Finset.sum_apply]

/-- `qubitSafeSubspace G` is the kernel of `edgeQubitMap G`. -/
theorem ker_edgeQubitMap_eq_qubitSafeSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    LinearMap.ker (edgeQubitMap G).toLinearMap = qubitSafeSubspace G := by
  ext Ψ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_qubitSafeSubspace_iff]
  constructor
  · intro h e he
    have heval := congrArg (fun v : EuclideanSpace ℂ G.edgeSet ↦ v ⟨e, he⟩) h
    simpa using heval
  · intro h
    ext e
    simpa using h e.1 e.2

end EdgeOperatorAndHamiltonian

end Papers.arxiv_2508_21276
