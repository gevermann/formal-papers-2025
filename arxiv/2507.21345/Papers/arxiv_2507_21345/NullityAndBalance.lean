module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Samanta, Deepshikha, "Spectral
   properties of distance Laplacian matrices of complex unit gain graphs", arXiv:2507.21345 (v1),
   https://arxiv.org/abs/2507.21345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21345.Defs
public import PaperLib.LinearAlgebra.Matrix.Wielandt

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Nullity, Balance, and Gain Distance Compatibility (`arXiv:2507.21345v1`)

This module formalizes the preliminary matrix spectral results and Section 3 nullity-balance
theory of `arXiv:2507.21345v1` (*"Spectral properties of distance Laplacian matrices of complex unit
gain graphs"* by Aniruddha Samanta and Deepshikha):

1. Switching invariance of gain distance compatibility and gain distance cospectrality
   (`IsDistanceCompatible.switchingEquiv_cospectral`), together with the equivalence between balance
   of `(G, φ)` and balance of its complete auxiliary unit gain graphs `maxCompleteUnitGain φ` and
   `minCompleteUnitGain φ` (`isBalanced_completeUnitGain_tfae` and
   `isBalanced_completeUnitGain_orderingIndependent_tfae`).
2. Paper-level bridges to `PaperLib.LinearAlgebra.Matrix.Wielandt` for Horn–Johnson
   entrywise spectral-radius domination, Wielandt's unitary-diagonal rigidity theorem, Ellingham–Zha
   row-sum eigenvalue bounds for real symmetric matrices, and Berman–Plemmons spectral domination.
3. Weighted gain Laplacian incidence factorization `L = B * Bᴴ`, the determinant-balance equivalence
   for positively weighted connected unit gain graphs, both determinant-balance and cospectrality
   characterizations of balanced unit gain graphs, unconditional positive semidefiniteness of
   `gainDistLapMax` and `gainDistLapMin`, the `{0, 1}` nullity dichotomy characterizing balance vs
   unbalance, and the unified 7-way characterization theorem.
4. Concrete `[Nontrivial]` non-vacuity witnesses on `K_3 = (⊤ : SimpleGraph (Fin 3))` contrasting
   the balanced trivial gain `1` (nullity `1`, determinant `0`) against the unbalanced cycle gain
   `SimpleGraph.k3CycleGain` (nullity `0`, nonzero determinant, positive definite).

## Main declarations

* `Papers.arxiv_2507_21345.IsDistanceCompatible.isSwitchingEquiv`,
  `IsDistanceCompatible.charpoly_maxGainDistMatrix_eq_of_isSwitchingEquiv`,
  `IsDistanceCompatible.spectrum_maxGainDistMatrix_eq_of_isSwitchingEquiv`,
  `Papers.arxiv_2507_21345.IsDistanceCompatible.switchingEquiv_cospectral`.
* `Papers.arxiv_2507_21345.isBalanced_completeUnitGain_tfae`,
  `Papers.arxiv_2507_21345.isBalanced_completeUnitGain_orderingIndependent_tfae`.
* `Papers.arxiv_2507_21345.spectralRadius_le_of_norm_le_chain`,
  `Papers.arxiv_2507_21345.wielandt_exists_diagonal_unitary_of_circle_mul_spectralRadius`,
  `Papers.arxiv_2507_21345.mem_Icc_rowSum_of_isSymm_of_mulVec_eq_smul_of_nonneg`,
  `Papers.arxiv_2507_21345.bermanPlemmons_spectral_domination`.
* `Papers.arxiv_2507_21345.weightedLapMatrix_eq_incidence_mul_conjTranspose`,
  `Papers.arxiv_2507_21345.gainDistLapMax_eq_incidence_mul_conjTranspose`,
  `Papers.arxiv_2507_21345.gainDistLapMin_eq_incidence_mul_conjTranspose`,
  `Papers.arxiv_2507_21345.isBalanced_iff_det_weightedLapMatrix_eq_zero`.
* `Papers.arxiv_2507_21345.isBalanced_det_gainDistLap_tfae`,
  `Papers.arxiv_2507_21345.isBalanced_iff_isDistanceCompatible_and_cospectral_distLapMatrix`,
  `Papers.arxiv_2507_21345.posSemidef_gainDistLapMax`,
  `Papers.arxiv_2507_21345.posSemidef_gainDistLapMin`.
* `Papers.arxiv_2507_21345.nullity_gainDistLapMax_dichotomy_iff`,
  `Papers.arxiv_2507_21345.nullity_gainDistLapMin_dichotomy_iff`,
  `Papers.arxiv_2507_21345.nullity_gainDistLap_eq_one_or_zero`,
  `Papers.arxiv_2507_21345.isBalanced_nullity_det_seven_tfae`,
  `Papers.arxiv_2507_21345.isBalanced_nullity_det_fixedOrder_tfae`.

## Source correspondence

Corresponds to `Gain_Distance_Laplacian__21-06-2022_.tex`
(`arXiv:2507.21345v1`, Sections 2 and 3, lines 83–260):
* `\label{Th0.1}`: `IsDistanceCompatible.switchingEquiv_cospectral`.
* `\label{Th1.1}`: `isBalanced_completeUnitGain_tfae`,
  `isBalanced_completeUnitGain_orderingIndependent_tfae`.
* `\label{th3}`: `spectralRadius_le_of_norm_le_chain`,
  `spectralRadius_le_of_im_eq_zero_of_norm_le`.
* `\label{th2}`: `wielandt_exists_diagonal_unitary_of_circle_mul_spectralRadius`,
  `wielandt_exists_diagonal_unitary_of_norm_eq`.
* `\label{lm2.1}`: `mem_Icc_rowSum_of_isSymm_of_mulVec_eq_smul_of_nonneg`.
* `\label{th4}`: `norm_le_perronRoot_of_mem_spectrum`,
  `mem_spectrum_and_norm_eq_perronRoot_iff_unitary`, `bermanPlemmons_spectral_domination`.
* `\label{th3.1}`: `weightedLapMatrix_eq_incidence_mul_conjTranspose`,
  `gainDistLapMax_eq_incidence_mul_conjTranspose`, `gainDistLapMin_eq_incidence_mul_conjTranspose`.
* `\label{th3.3}`: `isBalanced_iff_det_weightedLapMatrix_eq_zero`.
* `\label{th3.4}` (first, determinant characterization): `isBalanced_det_gainDistLap_tfae`,
  `isBalanced_det_gainDistLap_orderingIndependent_tfae`.
* `\label{th3.4}` (second, distance-Laplacian cospectrality):
  `isBalanced_iff_isDistanceCompatible_and_cospectral_distLapMatrix`,
  `isBalanced_iff_charpoly_gainDistLapMax_eq_distLapMatrix`,
  `isBalanced_iff_spectrum_gainDistLapMax_eq_distLapMatrix`.
* `\label{prop.4.1}`: `posSemidef_gainDistLapMax`, `posSemidef_gainDistLapMin`.
* `\label{th3.5}`: `nullity_gainDistLapMax_dichotomy_iff`.
* `\label{th3.6}`: `nullity_gainDistLapMin_dichotomy_iff`.
* Unlabelled corollary (lines 240–246): `nullity_gainDistLap_eq_one_or_zero`.
* Unlabelled 7-way theorem (lines 248–259): `isBalanced_nullity_det_seven_tfae`,
  `isBalanced_nullity_det_fixedOrder_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2507_21345

/-! ### 1. Switching Invariance and Complete Gain Balance -/

section SwitchingAndCompleteBalance

private lemma diagonal_inv_circle_eq_conjTranspose {V : Type*} [DecidableEq V]
    (ζ : V → Circle) :
    Matrix.diagonal (fun v ↦ (((ζ v)⁻¹ : Circle) : ℂ)) =
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext v
  rw [Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj]

private lemma charpoly_conj_diagonal_circle_right {V : Type*} [Fintype V] [DecidableEq V]
    (ζ : V → Circle) (A : Matrix V V ℂ) :
    ((Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * A * Matrix.diagonal fun v ↦ (ζ v : ℂ)).charpoly =
      A.charpoly := by
  have h1 := diagonal_inv_circle_eq_conjTranspose ζ
  have hres := Matrix.charpoly_conj_unitary (A := A)
    (Matrix.diagonal_circle_mem_unitaryGroup (fun v ↦ (ζ v)⁻¹))
  rw [h1, Matrix.conjTranspose_conjTranspose] at hres
  exact hres

private lemma spectrum_conj_diagonal_circle_right {V : Type*} [Fintype V] [DecidableEq V]
    (ζ : V → Circle) (A : Matrix V V ℂ) :
    spectrum ℂ ((Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * A * Matrix.diagonal fun v ↦ (ζ v : ℂ)) =
      spectrum ℂ A := by
  have h1 := diagonal_inv_circle_eq_conjTranspose ζ
  have hres := Matrix.spectrum_conj_unitary (A := A)
    (Matrix.diagonal_circle_mem_unitaryGroup (fun v ↦ (ζ v)⁻¹))
  rw [h1, Matrix.conjTranspose_conjTranspose] at hres
  exact hres

section FiniteCompat

variable {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}

/-- Switching equivalence preserves distance compatibility on connected graphs. -/
theorem IsDistanceCompatible.isSwitchingEquiv (hG : G.Connected) {φ ψ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) (hsw : φ.IsSwitchingEquiv ψ) : IsDistanceCompatible ψ := by
  obtain ⟨ζ, rfl⟩ := hsw
  exact hdc.switch hG ζ

end FiniteCompat

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {G : SimpleGraph V}

/-- Under distance compatibility on a connected graph, switching equivalence preserves the
characteristic polynomial of `maxGainDistMatrix`. -/
theorem IsDistanceCompatible.charpoly_maxGainDistMatrix_eq_of_isSwitchingEquiv
    (hG : G.Connected) {φ ψ : G.UnitGain} (hdc : IsDistanceCompatible φ)
    (hsw : φ.IsSwitchingEquiv ψ) :
    (maxGainDistMatrix ψ).charpoly = (maxGainDistMatrix φ).charpoly := by
  obtain ⟨ζ, rfl⟩ := hsw
  rw [hdc.maxGainDistMatrix_switch hG ζ]
  exact charpoly_conj_diagonal_circle_right ζ (maxGainDistMatrix φ)

/-- Under distance compatibility on a connected graph, switching equivalence preserves the complex
spectrum of `maxGainDistMatrix`. -/
theorem IsDistanceCompatible.spectrum_maxGainDistMatrix_eq_of_isSwitchingEquiv
    (hG : G.Connected) {φ ψ : G.UnitGain} (hdc : IsDistanceCompatible φ)
    (hsw : φ.IsSwitchingEquiv ψ) :
    spectrum ℂ (maxGainDistMatrix ψ) = spectrum ℂ (maxGainDistMatrix φ) := by
  obtain ⟨ζ, rfl⟩ := hsw
  rw [hdc.maxGainDistMatrix_switch hG ζ]
  exact spectrum_conj_diagonal_circle_right ζ (maxGainDistMatrix φ)

/-- **Switching invariance of distance compatibility and gain distance spectrum**: if `φ` is
distance compatible on a connected graph `G` and switching equivalent to `ψ`, then `ψ` is distance
compatible and `maxGainDistMatrix ψ` shares both characteristic polynomial and spectrum with
`maxGainDistMatrix φ`. -/
theorem IsDistanceCompatible.switchingEquiv_cospectral (hG : G.Connected) {φ ψ : G.UnitGain}
    (hdc : IsDistanceCompatible φ) (hsw : φ.IsSwitchingEquiv ψ) :
    IsDistanceCompatible ψ ∧
      (maxGainDistMatrix ψ).charpoly = (maxGainDistMatrix φ).charpoly ∧
      spectrum ℂ (maxGainDistMatrix ψ) = spectrum ℂ (maxGainDistMatrix φ) :=
  ⟨hdc.isSwitchingEquiv hG hsw,
    hdc.charpoly_maxGainDistMatrix_eq_of_isSwitchingEquiv hG hsw,
    hdc.spectrum_maxGainDistMatrix_eq_of_isSwitchingEquiv hG hsw⟩

end SwitchingAndCompleteBalance

section CompleteUnitGainBalance

variable {V : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V}

/-- On a connected graph, `φ` is balanced if and only if `maxCompleteUnitGain φ` is balanced. -/
theorem isBalanced_iff_isBalanced_maxCompleteUnitGain (hG : G.Connected) (φ : G.UnitGain) :
    φ.IsBalanced ↔ (maxCompleteUnitGain φ).IsBalanced :=
  ⟨fun h ↦ isBalanced_maxCompleteUnitGain_of_isBalanced hG h,
    fun h ↦ isBalanced_of_isBalanced_maxCompleteUnitGain h⟩

/-- On a connected graph, `φ` is balanced if and only if `minCompleteUnitGain φ` is balanced. -/
theorem isBalanced_iff_isBalanced_minCompleteUnitGain (hG : G.Connected) (φ : G.UnitGain) :
    φ.IsBalanced ↔ (minCompleteUnitGain φ).IsBalanced :=
  ⟨fun h ↦ isBalanced_minCompleteUnitGain_of_isBalanced hG h,
    fun h ↦ isBalanced_of_isBalanced_minCompleteUnitGain h⟩

/-- On a connected graph, `φ` is balanced if and only if it is distance compatible and
`maxCompleteUnitGain φ` is balanced. -/
theorem isBalanced_iff_isDistanceCompatible_and_isBalanced_maxCompleteUnitGain
    (hG : G.Connected) (φ : G.UnitGain) :
    φ.IsBalanced ↔ IsDistanceCompatible φ ∧ (maxCompleteUnitGain φ).IsBalanced :=
  ⟨fun h ↦ ⟨isDistanceCompatible_of_isBalanced hG h,
      isBalanced_maxCompleteUnitGain_of_isBalanced hG h⟩,
    fun h ↦ isBalanced_of_isBalanced_maxCompleteUnitGain h.2⟩

/-- **Complete auxiliary gain balance equivalence** (fixed vertex ordering): on a connected graph
with vertex ordering `<`, balance of `φ`, balance of `maxCompleteUnitGain φ`, balance of
`minCompleteUnitGain φ`, and distance compatibility together with balance of
`maxCompleteUnitGain φ` are mutually equivalent. -/
theorem isBalanced_completeUnitGain_tfae (hG : G.Connected) (φ : G.UnitGain) :
    List.TFAE
      [φ.IsBalanced,
       (maxCompleteUnitGain φ).IsBalanced,
       (minCompleteUnitGain φ).IsBalanced,
       IsDistanceCompatible φ ∧ (maxCompleteUnitGain φ).IsBalanced] := by
  tfae_have 1 ↔ 2 := isBalanced_iff_isBalanced_maxCompleteUnitGain hG φ
  tfae_have 1 ↔ 3 := isBalanced_iff_isBalanced_minCompleteUnitGain hG φ
  tfae_have 1 ↔ 4 := isBalanced_iff_isDistanceCompatible_and_isBalanced_maxCompleteUnitGain hG φ
  tfae_finish

/-- **Complete auxiliary gain balance equivalence** (with explicit ordering independence): on a
connected graph, balance of `φ` is equivalent to ordering independence together with balance of
`maxCompleteUnitGain φ`, ordering independence together with balance of `minCompleteUnitGain φ`, and
distance compatibility together with balance of `maxCompleteUnitGain φ`. -/
theorem isBalanced_completeUnitGain_orderingIndependent_tfae (hG : G.Connected)
    (φ : G.UnitGain) :
    List.TFAE
      [φ.IsBalanced,
       IsOrderingIndependent φ ∧ (maxCompleteUnitGain φ).IsBalanced,
       IsOrderingIndependent φ ∧ (minCompleteUnitGain φ).IsBalanced,
       IsDistanceCompatible φ ∧ (maxCompleteUnitGain φ).IsBalanced] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG,
        isBalanced_maxCompleteUnitGain_of_isBalanced hG h⟩,
      fun h ↦ isBalanced_of_isBalanced_maxCompleteUnitGain h.2⟩
  tfae_have 1 ↔ 3 :=
    ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG,
        isBalanced_minCompleteUnitGain_of_isBalanced hG h⟩,
      fun h ↦ isBalanced_of_isBalanced_minCompleteUnitGain h.2⟩
  tfae_have 1 ↔ 4 := isBalanced_iff_isDistanceCompatible_and_isBalanced_maxCompleteUnitGain hG φ
  tfae_finish

/-- Balance of `φ` on a connected graph is equivalent to balance of `maxCompleteUnitGain φ`
under every vertex linear ordering on `V`. -/
theorem isBalanced_iff_forall_linearOrder_maxCompleteUnitGain (hG : G.Connected)
    (φ : G.UnitGain) :
    φ.IsBalanced ↔ ∀ lo : LinearOrder V, (@maxCompleteUnitGain V _ lo G φ).IsBalanced :=
  ⟨fun h lo ↦ @isBalanced_maxCompleteUnitGain_of_isBalanced V _ lo G hG φ h,
    fun h ↦ @isBalanced_of_isBalanced_maxCompleteUnitGain V _ ‹LinearOrder V› G φ
      (h ‹LinearOrder V›)⟩

end CompleteUnitGainBalance

/-! ### 2. Matrix Spectral Domination and Eigenvalue Bounds -/

section LinearAlgebraPrelims

section EntrywiseChain

variable {ι : Type*} [Fintype ι]

/-- **Horn–Johnson entrywise domination**: if `‖N i j‖ ≤ M i j` entrywise for `N : Matrix ι ι ℂ`
and `M : Matrix ι ι ℝ`, then both real Perron-root and extended spectral-radius chains hold:
`(spectralRadius ℂ N).toReal ≤ perronRoot N.entrywiseAbs ≤ perronRoot M` and
`spectralRadius ℂ N ≤ spectralRadius ℂ |N| ≤ spectralRadius ℂ M`. -/
theorem spectralRadius_le_of_norm_le_chain {N : Matrix ι ι ℂ} {M : Matrix ι ι ℝ}
    (hNM : ∀ i j, ‖N i j‖ ≤ M i j) :
    (spectralRadius ℂ N).toReal ≤ Matrix.perronRoot N.entrywiseAbs ∧
      Matrix.perronRoot N.entrywiseAbs ≤ Matrix.perronRoot M ∧
      spectralRadius ℂ N ≤ spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ∧
      spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ≤
        spectralRadius ℂ (M.map Complex.ofReal) :=
  ⟨Matrix.toReal_spectralRadius_le_perronRoot_entrywiseAbs N,
    Matrix.perronRoot_entrywiseAbs_le_of_norm_le hNM,
    Matrix.spectralRadius_le_spectralRadius_entrywiseAbs N,
    Matrix.spectralRadius_entrywiseAbs_le_of_norm_le hNM⟩

/-- **Horn–Johnson entrywise domination** for a complex dominating matrix `M` with real entries
(`(M i j).im = 0` and `‖N i j‖ ≤ (M i j).re` entrywise). -/
theorem spectralRadius_le_of_im_eq_zero_of_norm_le {N M : Matrix ι ι ℂ}
    (hNM : ∀ i j, (M i j).im = 0 ∧ ‖N i j‖ ≤ (M i j).re) :
    spectralRadius ℂ N ≤ spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ∧
      spectralRadius ℂ (N.entrywiseAbs.map Complex.ofReal) ≤ spectralRadius ℂ M :=
  Matrix.spectralRadius_le_spectralRadius_of_im_eq_zero_of_norm_le hNM

end EntrywiseChain

section SpectrumNormBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Berman–Plemmons spectral bound** (part 1): every eigenvalue of `N` has modulus at most
`perronRoot M` whenever `‖N i j‖ ≤ M i j` entrywise. -/
theorem norm_le_perronRoot_of_mem_spectrum {N : Matrix ι ι ℂ} {M : Matrix ι ι ℝ}
    (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ} (hμ : μ ∈ spectrum ℂ N) :
    ‖μ‖ ≤ Matrix.perronRoot M :=
  Matrix.norm_le_perronRoot_of_mem_spectrum hNM hμ

end SpectrumNormBound

section WielandtAndRowSums

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Ellingham–Zha row-sum eigenvalue bounds**: if `A : Matrix ι ι ℝ` is symmetric and `μ` is an
eigenvalue with nonzero nonnegative eigenvector `x`, then `μ` lies between the minimum and maximum
row sums of `A`. -/
theorem mem_Icc_rowSum_of_isSymm_of_mulVec_eq_smul_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0) {μ : ℝ} (hAx : A *ᵥ x = μ • x) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) ≤ μ ∧
      μ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) :=
  hA.mem_Icc_rowSum_of_mulVec_eq_smul_of_nonneg hx hx_ne hAx

variable [DecidableEq ι]

/-- **Wielandt's theorem** (phase-unitary form): if `M` is irreducible, `‖N i j‖ ≤ M i j`
entrywise, `μ = c * (spectralRadius ℂ N).toReal` lies in `spectrum ℂ N`, and
`(spectralRadius ℂ N).toReal = perronRoot M`, then `N = c • (U * M * Uᴴ)` for a diagonal unitary
matrix `U` with entries on `Circle`. -/
theorem wielandt_exists_diagonal_unitary_of_circle_mul_spectralRadius {M : Matrix ι ι ℝ}
    (hM : M.IsIrreducible) {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ}
    (hμ_spec : μ ∈ spectrum ℂ N) {c : Circle}
    (hμ_eq : (c : ℂ) * ((spectralRadius ℂ N).toReal : ℂ) = μ)
    (hρ : (spectralRadius ℂ N).toReal = Matrix.perronRoot M) :
    ∃ d : ι → Circle,
      let U := Matrix.diagonal fun i ↦ (d i : ℂ)
      U ∈ Matrix.unitaryGroup ι ℂ ∧ N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) := by
  have hr_pos : 0 < Matrix.perronRoot M := Matrix.perronRoot_pos_of_isIrreducible hM
  have hrC : (Matrix.perronRoot M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hnorm : ‖μ‖ = Matrix.perronRoot M := by
    rw [← hμ_eq, norm_mul, Circle.norm_coe, one_mul, hρ, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
  obtain ⟨d, hd⟩ := hM.exists_diagonal_circle_eq_of_mem_spectrum_of_norm_eq hNM hμ_spec hnorm
  have hc_eq : μ / (Matrix.perronRoot M : ℂ) = (c : ℂ) := by
    rw [← hμ_eq, hρ, mul_div_cancel_right₀ _ hrC]
  refine ⟨d, Matrix.diagonal_circle_mem_unitaryGroup d, ?_⟩
  simpa [hc_eq] using hd

/-- **Wielandt's theorem** (modulus-equality form): if `M` is irreducible, `‖N i j‖ ≤ M i j`
entrywise, `μ ∈ spectrum ℂ N`, `‖μ‖ = (spectralRadius ℂ N).toReal`, and
`(spectralRadius ℂ N).toReal = perronRoot M`, then
`N = (μ / (perronRoot M : ℂ)) • (U * M * Uᴴ)` for a diagonal unitary matrix `U` with entries on
`Circle`. -/
theorem wielandt_exists_diagonal_unitary_of_norm_eq {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) {μ : ℂ} (hμ_spec : μ ∈ spectrum ℂ N)
    (hμ_norm : ‖μ‖ = (spectralRadius ℂ N).toReal)
    (hρ : (spectralRadius ℂ N).toReal = Matrix.perronRoot M) :
    ∃ d : ι → Circle,
      let U := Matrix.diagonal fun i ↦ (d i : ℂ)
      U ∈ Matrix.unitaryGroup ι ℂ ∧
        N = (μ / (Matrix.perronRoot M : ℂ)) • (U * M.map Complex.ofReal * Uᴴ) := by
  have hnorm : ‖μ‖ = Matrix.perronRoot M := hμ_norm.trans hρ
  obtain ⟨d, hd⟩ := hM.exists_diagonal_circle_eq_of_mem_spectrum_of_norm_eq hNM hμ_spec hnorm
  exact ⟨d, Matrix.diagonal_circle_mem_unitaryGroup d, hd⟩

/-- **Berman–Plemmons spectral rigidity** (part 2): for irreducible `M` with `‖N i j‖ ≤ M i j`
entrywise, `μ ∈ spectrum ℂ N ∧ ‖μ‖ = perronRoot M` holds if and only if there exist `c : Circle`
and `U` with `U.entrywiseAbs = 1` such that `μ = (c : ℂ) * perronRoot M` and
`N = (c : ℂ) • (U * M * Uᴴ)`. -/
theorem mem_spectrum_and_norm_eq_perronRoot_iff_unitary {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) (μ : ℂ) :
    μ ∈ spectrum ℂ N ∧ ‖μ‖ = Matrix.perronRoot M ↔
      ∃ (c : Circle) (U : Matrix ι ι ℂ), U.entrywiseAbs = 1 ∧
        μ = (c : ℂ) * (Matrix.perronRoot M : ℂ) ∧ N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) :=
  hM.mem_spectrum_and_norm_eq_perronRoot_iff_exists_circle hNM μ

/-- **Berman–Plemmons spectral domination**: combined spectral-radius domination and equality
characterization for irreducible `M` dominating `|N|` entrywise. -/
theorem bermanPlemmons_spectral_domination {M : Matrix ι ι ℝ} (hM : M.IsIrreducible)
    {N : Matrix ι ι ℂ} (hNM : ∀ i j, ‖N i j‖ ≤ M i j) :
    (∀ ⦃μ : ℂ⦄, μ ∈ spectrum ℂ N → ‖μ‖ ≤ Matrix.perronRoot M) ∧
      ∀ μ : ℂ, μ ∈ spectrum ℂ N ∧ ‖μ‖ = Matrix.perronRoot M ↔
        ∃ (c : Circle) (U : Matrix ι ι ℂ), U.entrywiseAbs = 1 ∧
          μ = (c : ℂ) * (Matrix.perronRoot M : ℂ) ∧
          N = (c : ℂ) • (U * M.map Complex.ofReal * Uᴴ) :=
  ⟨fun _ hμ ↦ norm_le_perronRoot_of_mem_spectrum hNM hμ,
    mem_spectrum_and_norm_eq_perronRoot_iff_unitary hM hNM⟩

end WielandtAndRowSums

end LinearAlgebraPrelims

/-! ### 3. Gain Distance Laplacian Factorization, Positivity, Nullity, and Balance -/

section IncidenceAndWeightedBalance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Weighted gain Laplacian incidence factorization**: for any positively weighted unit gain
graph `(G, φ, w)` and edge orientation `ori`, `φ.weightedLapMatrix w = B * Bᴴ`. -/
theorem weightedLapMatrix_eq_incidence_mul_conjTranspose (φ : G.UnitGain) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 < w e) (ori : G.EdgeOrientation) :
    φ.weightedLapMatrix w = φ.weightedIncMatrix w ori * (φ.weightedIncMatrix w ori)ᴴ :=
  φ.weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose (fun e he ↦ (hw e he).le) ori

/-- **Determinant-balance characterization** for positively weighted connected unit gain graphs:
`φ` is balanced if and only if `(φ.weightedLapMatrix w).det = 0`. -/
theorem isBalanced_iff_det_weightedLapMatrix_eq_zero (hG : G.Connected) (φ : G.UnitGain)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    φ.IsBalanced ↔ (φ.weightedLapMatrix w).det = 0 :=
  hG.isBalanced_iff_det_weightedLapMatrix_eq_zero φ hw

end IncidenceAndWeightedBalance

section GainDistanceNullityAndBalance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private lemma distWeight_nonneg (e : Sym2 V) : 0 ≤ distWeight G e := by
  induction e using Sym2.ind with
  | _ u v => exact Nat.cast_nonneg _

private lemma det_eq_zero_iff_det_eq_zero_of_spectrum_eq {A B : Matrix V V ℂ}
    (hspec : spectrum ℂ A = spectrum ℂ B) : A.det = 0 ↔ B.det = 0 := by
  have hmem (M : Matrix V V ℂ) : (0 : ℂ) ∈ spectrum ℂ M ↔ M.det = 0 := by
    rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [← hmem A, ← hmem B, hspec]

private lemma det_eq_zero_iff_det_eq_zero_of_charpoly_eq {A B : Matrix V V ℂ}
    (hchar : A.charpoly = B.charpoly) : A.det = 0 ↔ B.det = 0 := by
  have hmem (M : Matrix V V ℂ) : M.charpoly.IsRoot 0 ↔ M.det = 0 := by
    rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.zero_mem_iff,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [← hmem A, ← hmem B, hchar]

/-- The ordinary complex distance Laplacian `G.distLapMatrix ℂ` of a connected finite graph has
determinant `0` (all-ones vector lies in its kernel). -/
theorem det_distLapMatrix_eq_zero (hG : G.Connected) : (G.distLapMatrix ℂ).det = 0 := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hmul : G.distLapMatrix ℂ *ᵥ (fun _ : V ↦ (1 : ℂ)) = 0 := by
    ext v
    simp [SimpleGraph.distLapMatrix_mulVec_apply]
  by_contra hdet
  have hunit : IsUnit (G.distLapMatrix ℂ) :=
    (Matrix.isUnit_iff_isUnit_det (G.distLapMatrix ℂ)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj := (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
  have hzero : (fun _ : V ↦ (1 : ℂ)) = 0 := hinj (by simpa using hmul)
  have h1 := congrFun hzero v₀
  simp at h1

variable [LinearOrder V]

/-- **Gain distance Laplacian incidence factorization (maximum)**: for any orientation `ori` of the
complete graph `⊤`, `gainDistLapMax φ = B_max * B_maxᴴ`. -/
theorem gainDistLapMax_eq_incidence_mul_conjTranspose (φ : G.UnitGain)
    (ori : (⊤ : SimpleGraph V).EdgeOrientation) :
    gainDistLapMax φ =
      (maxCompleteUnitGain φ).weightedIncMatrix (distWeight G) ori *
        ((maxCompleteUnitGain φ).weightedIncMatrix (distWeight G) ori)ᴴ := by
  classical
  rw [gainDistLapMax_eq_weightedLapMatrix]
  exact (maxCompleteUnitGain φ).weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose
    (fun e _ ↦ distWeight_nonneg (G := G) e) ori

/-- **Gain distance Laplacian incidence factorization (minimum)**: for any orientation `ori` of the
complete graph `⊤`, `gainDistLapMin φ = B_min * B_minᴴ`. -/
theorem gainDistLapMin_eq_incidence_mul_conjTranspose (φ : G.UnitGain)
    (ori : (⊤ : SimpleGraph V).EdgeOrientation) :
    gainDistLapMin φ =
      (minCompleteUnitGain φ).weightedIncMatrix (distWeight G) ori *
        ((minCompleteUnitGain φ).weightedIncMatrix (distWeight G) ori)ᴴ := by
  classical
  rw [gainDistLapMin_eq_weightedLapMatrix]
  exact (minCompleteUnitGain φ).weightedLapMatrix_eq_weightedIncMatrix_mul_conjTranspose
    (fun e _ ↦ distWeight_nonneg (G := G) e) ori

/-- Equality of `gainDistLapMax φ` and `gainDistLapMin φ` is equivalent to distance compatibility.
-/
theorem gainDistLapMax_eq_gainDistLapMin_iff_isDistanceCompatible (φ : G.UnitGain) :
    gainDistLapMax φ = gainDistLapMin φ ↔ IsDistanceCompatible φ := by
  rw [isDistanceCompatible_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp only [gainDistLapMax_apply_of_ne φ huv, gainDistLapMin_apply_of_ne φ huv,
      maxGainDistMatrix_apply, minGainDistMatrix_apply, auxMaxGain_of_ne φ huv,
      auxMinGain_of_ne φ huv]
    constructor <;> intro h <;> linear_combination -h

omit [LinearOrder V] in
private lemma gainDistLapMax_eq_iff_maxGainDistMatrix_eq (lo₁ lo₂ : LinearOrder V)
    (φ : G.UnitGain) :
    @gainDistLapMax V _ _ lo₁ G φ = @gainDistLapMax V _ _ lo₂ G φ ↔
      @maxGainDistMatrix V _ lo₁ G φ = @maxGainDistMatrix V _ lo₂ G φ := by
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp only [@gainDistLapMax_apply_of_ne V _ _ lo₁ G φ u v huv,
      @gainDistLapMax_apply_of_ne V _ _ lo₂ G φ u v huv,
      @maxGainDistMatrix_apply V _ lo₁ G φ u v, @maxGainDistMatrix_apply V _ lo₂ G φ u v,
      @auxMaxGain_of_ne V _ lo₁ G φ u v huv, @auxMaxGain_of_ne V _ lo₂ G φ u v huv]
    constructor <;> intro h <;> linear_combination -h

omit [LinearOrder V] in
private lemma gainDistLapMin_eq_iff_minGainDistMatrix_eq (lo₁ lo₂ : LinearOrder V)
    (φ : G.UnitGain) :
    @gainDistLapMin V _ _ lo₁ G φ = @gainDistLapMin V _ _ lo₂ G φ ↔
      @minGainDistMatrix V _ lo₁ G φ = @minGainDistMatrix V _ lo₂ G φ := by
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp only [@gainDistLapMin_apply_of_ne V _ _ lo₁ G φ u v huv,
      @gainDistLapMin_apply_of_ne V _ _ lo₂ G φ u v huv,
      @minGainDistMatrix_apply V _ lo₁ G φ u v, @minGainDistMatrix_apply V _ lo₂ G φ u v,
      @auxMinGain_of_ne V _ lo₁ G φ u v huv, @auxMinGain_of_ne V _ lo₂ G φ u v huv]
    constructor <;> intro h <;> linear_combination -h

/-- Ordering independence is equivalent to reverse-order invariance of both `gainDistLapMax` and
`gainDistLapMin`. -/
theorem isOrderingIndependent_iff_gainDistLap (φ : G.UnitGain) :
    IsOrderingIndependent φ ↔
      gainDistLapMax φ = @gainDistLapMax V _ _ (reverseLinearOrder V) G φ ∧
        gainDistLapMin φ = @gainDistLapMin V _ _ (reverseLinearOrder V) G φ := by
  rw [isOrderingIndependent_iff]
  constructor
  · rintro ⟨hmax, hmin⟩
    exact ⟨(gainDistLapMax_eq_iff_maxGainDistMatrix_eq _ _ φ).mpr hmax,
      (gainDistLapMin_eq_iff_minGainDistMatrix_eq _ _ φ).mpr hmin⟩
  · rintro ⟨hmax, hmin⟩
    exact ⟨(gainDistLapMax_eq_iff_maxGainDistMatrix_eq _ _ φ).mp hmax,
      (gainDistLapMin_eq_iff_minGainDistMatrix_eq _ _ φ).mp hmin⟩

/-- **Positive semidefiniteness** of `gainDistLapMax φ` (holds unconditionally, even without
assuming `G.Connected`). -/
theorem posSemidef_gainDistLapMax (φ : G.UnitGain) : (gainDistLapMax φ).PosSemidef := by
  classical
  rw [gainDistLapMax_eq_weightedLapMatrix]
  exact (maxCompleteUnitGain φ).posSemidef_weightedLapMatrix fun e _ ↦ distWeight_nonneg e

/-- **Positive semidefiniteness** of `gainDistLapMin φ` (holds unconditionally, even without
assuming `G.Connected`). -/
theorem posSemidef_gainDistLapMin (φ : G.UnitGain) : (gainDistLapMin φ).PosSemidef := by
  classical
  rw [gainDistLapMin_eq_weightedLapMatrix]
  exact (minCompleteUnitGain φ).posSemidef_weightedLapMatrix fun e _ ↦ distWeight_nonneg e

/-- On a connected graph, `φ` is balanced if and only if `(gainDistLapMax φ).det = 0`. -/
theorem isBalanced_iff_det_gainDistLapMax_eq_zero (hG : G.Connected) (φ : G.UnitGain) :
    φ.IsBalanced ↔ (gainDistLapMax φ).det = 0 := by
  classical
  let _ := hG.nonempty
  rw [isBalanced_iff_isBalanced_maxCompleteUnitGain hG φ, gainDistLapMax_eq_weightedLapMatrix]
  exact SimpleGraph.connected_top.isBalanced_iff_det_weightedLapMatrix_eq_zero
    (maxCompleteUnitGain φ) (distWeight_pos_of_connected hG)

/-- On a connected graph, `φ` is balanced if and only if `(gainDistLapMin φ).det = 0`. -/
theorem isBalanced_iff_det_gainDistLapMin_eq_zero (hG : G.Connected) (φ : G.UnitGain) :
    φ.IsBalanced ↔ (gainDistLapMin φ).det = 0 := by
  classical
  let _ := hG.nonempty
  rw [isBalanced_iff_isBalanced_minCompleteUnitGain hG φ, gainDistLapMin_eq_weightedLapMatrix]
  exact SimpleGraph.connected_top.isBalanced_iff_det_weightedLapMatrix_eq_zero
    (minCompleteUnitGain φ) (distWeight_pos_of_connected hG)

/-- **Determinant-balance equivalence** for gain distance Laplacians on a connected graph. -/
theorem isBalanced_det_gainDistLap_tfae (hG : G.Connected) (φ : G.UnitGain) :
    List.TFAE
      [φ.IsBalanced,
       (gainDistLapMax φ).det = 0,
       (gainDistLapMin φ).det = 0,
       gainDistLapMax φ = gainDistLapMin φ ∧ (gainDistLapMax φ).det = 0] := by
  tfae_have 1 ↔ 2 := isBalanced_iff_det_gainDistLapMax_eq_zero hG φ
  tfae_have 1 ↔ 3 := isBalanced_iff_det_gainDistLapMin_eq_zero hG φ
  tfae_have 1 ↔ 4 := by
    refine ⟨fun h ↦ ⟨?_, (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mp h⟩, fun h ↦ ?_⟩
    · exact (gainDistLapMax_eq_gainDistLapMin_iff_isDistanceCompatible φ).mpr
        (isDistanceCompatible_of_isBalanced hG h)
    · exact (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mpr h.2
  tfae_finish

/-- **Determinant-balance equivalence** including explicit ordering independence and distance
compatibility. -/
theorem isBalanced_det_gainDistLap_orderingIndependent_tfae (hG : G.Connected) (φ : G.UnitGain) :
    List.TFAE
      [φ.IsBalanced,
       IsOrderingIndependent φ ∧ (gainDistLapMax φ).det = 0,
       IsOrderingIndependent φ ∧ (gainDistLapMin φ).det = 0,
       IsDistanceCompatible φ ∧ (gainDistLapMax φ).det = 0] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG,
        (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mp h⟩,
      fun h ↦ (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mpr h.2⟩
  tfae_have 1 ↔ 3 :=
    ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG,
        (isBalanced_iff_det_gainDistLapMin_eq_zero hG φ).mp h⟩,
      fun h ↦ (isBalanced_iff_det_gainDistLapMin_eq_zero hG φ).mpr h.2⟩
  tfae_have 1 ↔ 4 :=
    ⟨fun h ↦ ⟨isDistanceCompatible_of_isBalanced hG h,
        (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mp h⟩,
      fun h ↦ (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mpr h.2⟩
  tfae_finish

/-- Forward direction of the **cospectrality characterization**: if `φ` is balanced on a connected
graph `G`, then `gainDistLapMax φ = gainDistLapMin φ` and `gainDistLapMax φ` shares both its
characteristic polynomial and its spectrum with `G.distLapMatrix ℂ`. -/
theorem cospectral_distLapMatrix_of_isBalanced (hG : G.Connected)
    {φ : G.UnitGain} (hbal : φ.IsBalanced) :
    gainDistLapMax φ = gainDistLapMin φ ∧
      (gainDistLapMax φ).charpoly = (G.distLapMatrix ℂ).charpoly ∧
      spectrum ℂ (gainDistLapMax φ) = spectrum ℂ (G.distLapMatrix ℂ) := by
  have hdc : IsDistanceCompatible φ := isDistanceCompatible_of_isBalanced hG hbal
  have heq : gainDistLapMax φ = gainDistLapMin φ :=
    (gainDistLapMax_eq_gainDistLapMin_iff_isDistanceCompatible φ).mpr hdc
  obtain ⟨ζ, hζ⟩ := (SimpleGraph.UnitGain.isBalanced_iff_isSwitchingEquiv_one φ).mp hbal
  have hsw := hdc.gainDistLapMax_switch hG ζ
  rw [hζ, gainDistLapMax_one_eq_distLapMatrix hG] at hsw
  have hchar : (gainDistLapMax φ).charpoly = (G.distLapMatrix ℂ).charpoly := by
    rw [hsw]
    exact (charpoly_conj_diagonal_circle_right ζ (gainDistLapMax φ)).symm
  have hspec : spectrum ℂ (gainDistLapMax φ) = spectrum ℂ (G.distLapMatrix ℂ) := by
    rw [hsw]
    exact (spectrum_conj_diagonal_circle_right ζ (gainDistLapMax φ)).symm
  exact ⟨heq, hchar, hspec⟩

/-- **Characteristic-polynomial characterization of balance**: on a connected graph `G`, `φ` is
balanced if and only if `(gainDistLapMax φ).charpoly = (G.distLapMatrix ℂ).charpoly`. -/
theorem isBalanced_iff_charpoly_gainDistLapMax_eq_distLapMatrix (hG : G.Connected)
    (φ : G.UnitGain) :
    φ.IsBalanced ↔ (gainDistLapMax φ).charpoly = (G.distLapMatrix ℂ).charpoly := by
  refine ⟨fun h ↦ (cospectral_distLapMatrix_of_isBalanced hG h).2.1, fun hchar ↦ ?_⟩
  rw [isBalanced_iff_det_gainDistLapMax_eq_zero hG φ]
  exact (det_eq_zero_iff_det_eq_zero_of_charpoly_eq hchar).mpr (det_distLapMatrix_eq_zero hG)

/-- **Spectrum characterization of balance**: on a connected graph `G`, `φ` is balanced if and
only if `spectrum ℂ (gainDistLapMax φ) = spectrum ℂ (G.distLapMatrix ℂ)`. -/
theorem isBalanced_iff_spectrum_gainDistLapMax_eq_distLapMatrix (hG : G.Connected)
    (φ : G.UnitGain) :
    φ.IsBalanced ↔ spectrum ℂ (gainDistLapMax φ) = spectrum ℂ (G.distLapMatrix ℂ) := by
  refine ⟨fun h ↦ (cospectral_distLapMatrix_of_isBalanced hG h).2.2, fun hspec ↦ ?_⟩
  rw [isBalanced_iff_det_gainDistLapMax_eq_zero hG φ]
  exact (det_eq_zero_iff_det_eq_zero_of_spectrum_eq hspec).mpr (det_distLapMatrix_eq_zero hG)

/-- **Cospectrality characterization of balance**: on a connected graph `G`, `φ` is balanced if
and only if `gainDistLapMax φ = gainDistLapMin φ` and `gainDistLapMax φ` is cospectral with
`G.distLapMatrix ℂ` (both in characteristic polynomial and in complex spectrum). -/
theorem isBalanced_iff_isDistanceCompatible_and_cospectral_distLapMatrix (hG : G.Connected)
    (φ : G.UnitGain) :
    φ.IsBalanced ↔
      gainDistLapMax φ = gainDistLapMin φ ∧
        (gainDistLapMax φ).charpoly = (G.distLapMatrix ℂ).charpoly ∧
        spectrum ℂ (gainDistLapMax φ) = spectrum ℂ (G.distLapMatrix ℂ) := by
  refine ⟨fun h ↦ cospectral_distLapMatrix_of_isBalanced hG h, fun ⟨_, hchar, _⟩ ↦ ?_⟩
  exact (isBalanced_iff_charpoly_gainDistLapMax_eq_distLapMatrix hG φ).mpr hchar

/-- On a connected graph, the nullity of `gainDistLapMax φ` equals `1` iff `φ` is balanced. -/
theorem finrank_ker_gainDistLapMax_eq_one_iff_isBalanced (hG : G.Connected) (φ : G.UnitGain) :
    Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1 ↔ φ.IsBalanced := by
  classical
  let _ := hG.nonempty
  rw [gainDistLapMax_eq_weightedLapMatrix, isBalanced_iff_isBalanced_maxCompleteUnitGain hG φ]
  exact (SimpleGraph.connected_top.isBalanced_iff_finrank_ker_weightedLapMatrix_eq_one
    (maxCompleteUnitGain φ) (distWeight_pos_of_connected hG)).symm

/-- On a connected graph, the nullity of `gainDistLapMax φ` equals `0` iff `φ` is unbalanced. -/
theorem finrank_ker_gainDistLapMax_eq_zero_iff_not_isBalanced (hG : G.Connected) (φ : G.UnitGain) :
    Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 0 ↔ ¬ φ.IsBalanced := by
  classical
  let _ := hG.nonempty
  rw [gainDistLapMax_eq_weightedLapMatrix, isBalanced_iff_isBalanced_maxCompleteUnitGain hG φ]
  exact (SimpleGraph.connected_top.not_isBalanced_iff_finrank_ker_weightedLapMatrix_eq_zero
    (maxCompleteUnitGain φ) (distWeight_pos_of_connected hG)).symm

/-- **Nullity-balance characterization for `gainDistLapMax`**: on a connected graph, nullity `1`
characterizes balance and nullity `0` characterizes unbalance. -/
theorem nullity_gainDistLapMax_dichotomy_iff (hG : G.Connected) (φ : G.UnitGain) :
    (Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1 ↔ φ.IsBalanced) ∧
      (Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 0 ↔ ¬ φ.IsBalanced) :=
  ⟨finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ,
    finrank_ker_gainDistLapMax_eq_zero_iff_not_isBalanced hG φ⟩

/-- On a connected graph, the nullity of `gainDistLapMin φ` equals `1` iff `φ` is balanced. -/
theorem finrank_ker_gainDistLapMin_eq_one_iff_isBalanced (hG : G.Connected) (φ : G.UnitGain) :
    Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 1 ↔ φ.IsBalanced := by
  classical
  let _ := hG.nonempty
  rw [gainDistLapMin_eq_weightedLapMatrix, isBalanced_iff_isBalanced_minCompleteUnitGain hG φ]
  exact (SimpleGraph.connected_top.isBalanced_iff_finrank_ker_weightedLapMatrix_eq_one
    (minCompleteUnitGain φ) (distWeight_pos_of_connected hG)).symm

/-- On a connected graph, the nullity of `gainDistLapMin φ` equals `0` iff `φ` is unbalanced. -/
theorem finrank_ker_gainDistLapMin_eq_zero_iff_not_isBalanced (hG : G.Connected) (φ : G.UnitGain) :
    Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 0 ↔ ¬ φ.IsBalanced := by
  classical
  let _ := hG.nonempty
  rw [gainDistLapMin_eq_weightedLapMatrix, isBalanced_iff_isBalanced_minCompleteUnitGain hG φ]
  exact (SimpleGraph.connected_top.not_isBalanced_iff_finrank_ker_weightedLapMatrix_eq_zero
    (minCompleteUnitGain φ) (distWeight_pos_of_connected hG)).symm

/-- **Nullity-balance characterization for `gainDistLapMin`**: on a connected graph, nullity `1`
characterizes balance and nullity `0` characterizes unbalance. -/
theorem nullity_gainDistLapMin_dichotomy_iff (hG : G.Connected) (φ : G.UnitGain) :
    (Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 1 ↔ φ.IsBalanced) ∧
      (Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 0 ↔ ¬ φ.IsBalanced) :=
  ⟨finrank_ker_gainDistLapMin_eq_one_iff_isBalanced hG φ,
    finrank_ker_gainDistLapMin_eq_zero_iff_not_isBalanced hG φ⟩

/-- On a connected graph, the nullity of `gainDistLapMax φ` is either `1` or `0`. -/
theorem finrank_ker_gainDistLapMax_eq_one_or_zero (hG : G.Connected) (φ : G.UnitGain) :
    Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1 ∨
      Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 0 := by
  by_cases hbal : φ.IsBalanced
  · exact Or.inl ((finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mpr hbal)
  · exact Or.inr ((finrank_ker_gainDistLapMax_eq_zero_iff_not_isBalanced hG φ).mpr hbal)

/-- On a connected graph, the nullity of `gainDistLapMin φ` is either `1` or `0`. -/
theorem finrank_ker_gainDistLapMin_eq_one_or_zero (hG : G.Connected) (φ : G.UnitGain) :
    Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 1 ∨
      Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 0 := by
  by_cases hbal : φ.IsBalanced
  · exact Or.inl ((finrank_ker_gainDistLapMin_eq_one_iff_isBalanced hG φ).mpr hbal)
  · exact Or.inr ((finrank_ker_gainDistLapMin_eq_zero_iff_not_isBalanced hG φ).mpr hbal)

/-- **Nullity dichotomy corollary**: on a connected graph, both `gainDistLapMax φ` and
`gainDistLapMin φ` have nullity `1` or `0`. -/
theorem nullity_gainDistLap_eq_one_or_zero (hG : G.Connected) (φ : G.UnitGain) :
    (Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1 ∨
      Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 0) ∧
    (Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 1 ∨
      Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 0) :=
  ⟨finrank_ker_gainDistLapMax_eq_one_or_zero hG φ,
    finrank_ker_gainDistLapMin_eq_one_or_zero hG φ⟩

/-- On a connected graph, `gainDistLapMax φ` is positive definite if and only if `φ` is
unbalanced. -/
theorem not_isBalanced_iff_posDef_gainDistLapMax (hG : G.Connected) (φ : G.UnitGain) :
    ¬ φ.IsBalanced ↔ (gainDistLapMax φ).PosDef := by
  classical
  let _ := hG.nonempty
  rw [gainDistLapMax_eq_weightedLapMatrix, isBalanced_iff_isBalanced_maxCompleteUnitGain hG φ]
  exact SimpleGraph.connected_top.not_isBalanced_iff_posDef_weightedLapMatrix
    (maxCompleteUnitGain φ) (distWeight_pos_of_connected hG)

/-- On a connected graph, `gainDistLapMin φ` is positive definite if and only if `φ` is
unbalanced. -/
theorem not_isBalanced_iff_posDef_gainDistLapMin (hG : G.Connected) (φ : G.UnitGain) :
    ¬ φ.IsBalanced ↔ (gainDistLapMin φ).PosDef := by
  classical
  let _ := hG.nonempty
  rw [gainDistLapMin_eq_weightedLapMatrix, isBalanced_iff_isBalanced_minCompleteUnitGain hG φ]
  exact SimpleGraph.connected_top.not_isBalanced_iff_posDef_weightedLapMatrix
    (minCompleteUnitGain φ) (distWeight_pos_of_connected hG)

/-- **Seven-way balance-nullity-determinant equivalence** (with explicit ordering independence and
distance compatibility matching the paper's convention for unsubscripted $\mathcal{DL}^{\max}$,
$\mathcal{DL}^{\min}$, and $\mathcal{DL}$). -/
theorem isBalanced_nullity_det_seven_tfae (hG : G.Connected) (φ : G.UnitGain) :
    List.TFAE
      [φ.IsBalanced,
       IsOrderingIndependent φ ∧
         Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1,
       IsOrderingIndependent φ ∧
         Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 1,
       IsDistanceCompatible φ ∧
         Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1,
       IsOrderingIndependent φ ∧ (gainDistLapMax φ).det = 0,
       IsOrderingIndependent φ ∧ (gainDistLapMin φ).det = 0,
       IsDistanceCompatible φ ∧ (gainDistLapMax φ).det = 0] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG, ?_⟩,
      fun h ↦ ?_⟩
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mpr h
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mp h.2
  tfae_have 1 ↔ 3 := by
    refine ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG, ?_⟩,
      fun h ↦ ?_⟩
    · exact (finrank_ker_gainDistLapMin_eq_one_iff_isBalanced hG φ).mpr h
    · exact (finrank_ker_gainDistLapMin_eq_one_iff_isBalanced hG φ).mp h.2
  tfae_have 1 ↔ 4 := by
    refine ⟨fun h ↦ ⟨isDistanceCompatible_of_isBalanced hG h, ?_⟩, fun h ↦ ?_⟩
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mpr h
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mp h.2
  tfae_have 1 ↔ 5 := by
    refine ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG, ?_⟩,
      fun h ↦ ?_⟩
    · exact (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mp h
    · exact (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mpr h.2
  tfae_have 1 ↔ 6 := by
    refine ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG, ?_⟩,
      fun h ↦ ?_⟩
    · exact (isBalanced_iff_det_gainDistLapMin_eq_zero hG φ).mp h
    · exact (isBalanced_iff_det_gainDistLapMin_eq_zero hG φ).mpr h.2
  tfae_have 1 ↔ 7 := by
    refine ⟨fun h ↦ ⟨isDistanceCompatible_of_isBalanced hG h, ?_⟩, fun h ↦ ?_⟩
    · exact (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mp h
    · exact (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mpr h.2
  tfae_finish

/-- **Seven-way balance-nullity-determinant equivalence** (fixed-ordering variant without
`IsOrderingIndependent` on the determinant conditions). -/
theorem isBalanced_nullity_det_fixedOrder_tfae (hG : G.Connected) (φ : G.UnitGain) :
    List.TFAE
      [φ.IsBalanced,
       IsOrderingIndependent φ ∧
         Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1,
       IsOrderingIndependent φ ∧
         Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 1,
       IsDistanceCompatible φ ∧
         Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1,
       (gainDistLapMax φ).det = 0,
       (gainDistLapMin φ).det = 0,
       IsDistanceCompatible φ ∧ (gainDistLapMax φ).det = 0] := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG, ?_⟩,
      fun h ↦ ?_⟩
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mpr h
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mp h.2
  tfae_have 1 ↔ 3 := by
    refine ⟨fun h ↦ ⟨(isDistanceCompatible_of_isBalanced hG h).isOrderingIndependent hG, ?_⟩,
      fun h ↦ ?_⟩
    · exact (finrank_ker_gainDistLapMin_eq_one_iff_isBalanced hG φ).mpr h
    · exact (finrank_ker_gainDistLapMin_eq_one_iff_isBalanced hG φ).mp h.2
  tfae_have 1 ↔ 4 := by
    refine ⟨fun h ↦ ⟨isDistanceCompatible_of_isBalanced hG h, ?_⟩, fun h ↦ ?_⟩
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mpr h
    · exact (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mp h.2
  tfae_have 1 ↔ 5 := isBalanced_iff_det_gainDistLapMax_eq_zero hG φ
  tfae_have 1 ↔ 6 := isBalanced_iff_det_gainDistLapMin_eq_zero hG φ
  tfae_have 1 ↔ 7 := by
    refine ⟨fun h ↦ ⟨isDistanceCompatible_of_isBalanced hG h, ?_⟩, fun h ↦ ?_⟩
    · exact (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mp h
    · exact (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mpr h.2
  tfae_finish

end GainDistanceNullityAndBalance

/-! ### 4. Concrete `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

/-- **Balanced nontrivial `K_3` witness**: on `K_3 = (⊤ : SimpleGraph (Fin 3))`, the trivial gain
`1` is balanced, distance compatible, ordering independent, positive semidefinite, singular
(`det = 0`), of nullity `1`, and cospectral with `K_3.distLapMatrix ℂ`. -/
theorem witness_balanced_top_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let φ : G.UnitGain := 1
    G.Connected ∧ Nontrivial (Fin 3) ∧ φ.IsBalanced ∧ IsDistanceCompatible φ ∧
      IsOrderingIndependent φ ∧ (gainDistLapMax φ).PosSemidef ∧ (gainDistLapMax φ).det = 0 ∧
      Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1 ∧
      (gainDistLapMax φ).charpoly = (G.distLapMatrix ℂ).charpoly := by
  let G : SimpleGraph (Fin 3) := ⊤
  let φ : G.UnitGain := 1
  have hG : G.Connected := SimpleGraph.connected_top
  have hbal : φ.IsBalanced := SimpleGraph.UnitGain.isBalanced_one
  have hdc : IsDistanceCompatible φ := isDistanceCompatible_of_isBalanced hG hbal
  have hoi : IsOrderingIndependent φ := hdc.isOrderingIndependent hG
  have hpsd : (gainDistLapMax φ).PosSemidef := posSemidef_gainDistLapMax φ
  have hdet : (gainDistLapMax φ).det = 0 :=
    (isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mp hbal
  have hnull : Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 1 :=
    (finrank_ker_gainDistLapMax_eq_one_iff_isBalanced hG φ).mpr hbal
  have hchar : (gainDistLapMax φ).charpoly = (G.distLapMatrix ℂ).charpoly :=
    (cospectral_distLapMatrix_of_isBalanced hG hbal).2.1
  exact ⟨hG, inferInstance, hbal, hdc, hoi, hpsd, hdet, hnull, hchar⟩

/-- **Unbalanced nontrivial `K_3` witness**: on `K_3 = (⊤ : SimpleGraph (Fin 3))`, the cycle gain
`SimpleGraph.k3CycleGain` is unbalanced, so both `gainDistLapMax` and `gainDistLapMin` are
positive definite with nonzero determinant and nullity `0`. -/
theorem witness_unbalanced_k3CycleGain :
    let G : SimpleGraph (Fin 3) := ⊤
    let φ : G.UnitGain := SimpleGraph.k3CycleGain
    G.Connected ∧ Nontrivial (Fin 3) ∧ ¬ φ.IsBalanced ∧
      (gainDistLapMax φ).PosSemidef ∧ (gainDistLapMin φ).PosSemidef ∧
      (gainDistLapMax φ).det ≠ 0 ∧ (gainDistLapMin φ).det ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 0 ∧
      Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 0 ∧
      (gainDistLapMax φ).PosDef := by
  let G : SimpleGraph (Fin 3) := ⊤
  let φ : G.UnitGain := SimpleGraph.k3CycleGain
  have hG : G.Connected := SimpleGraph.connected_top
  have hunb : ¬ φ.IsBalanced := SimpleGraph.not_isBalanced_k3CycleGain
  have hpsdMax : (gainDistLapMax φ).PosSemidef := posSemidef_gainDistLapMax φ
  have hpsdMin : (gainDistLapMin φ).PosSemidef := posSemidef_gainDistLapMin φ
  have hdetMax : (gainDistLapMax φ).det ≠ 0 := by
    intro h0
    exact hunb ((isBalanced_iff_det_gainDistLapMax_eq_zero hG φ).mpr h0)
  have hdetMin : (gainDistLapMin φ).det ≠ 0 := by
    intro h0
    exact hunb ((isBalanced_iff_det_gainDistLapMin_eq_zero hG φ).mpr h0)
  have hnullMax : Module.finrank ℂ (LinearMap.ker (gainDistLapMax φ).mulVecLin) = 0 :=
    (finrank_ker_gainDistLapMax_eq_zero_iff_not_isBalanced hG φ).mpr hunb
  have hnullMin : Module.finrank ℂ (LinearMap.ker (gainDistLapMin φ).mulVecLin) = 0 :=
    (finrank_ker_gainDistLapMin_eq_zero_iff_not_isBalanced hG φ).mpr hunb
  have hpdMax : (gainDistLapMax φ).PosDef :=
    (not_isBalanced_iff_posDef_gainDistLapMax hG φ).mp hunb
  exact ⟨hG, inferInstance, hunb, hpsdMax, hpsdMin, hdetMax, hdetMin, hnullMax, hnullMin, hpdMax⟩

/-- **Switching-cospectral `K_3` witness**: switching `(K_3, 1)` by `ζ = ![1, i, 1]` yields a
distance-compatible, balanced unit gain graph whose gain distance matrix has the same
characteristic polynomial and spectrum as `(K_3, 1)`. -/
theorem witness_switching_cospectral_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let φ : G.UnitGain := 1
    let ζ : Fin 3 → Circle := ![1, Circle.exp (Real.pi / 2), 1]
    let ψ : G.UnitGain := φ.switch ζ
    IsDistanceCompatible ψ ∧ ψ.IsBalanced ∧
      (maxGainDistMatrix ψ).charpoly = (maxGainDistMatrix φ).charpoly ∧
      spectrum ℂ (maxGainDistMatrix ψ) = spectrum ℂ (maxGainDistMatrix φ) ∧
      (gainDistLapMax ψ).charpoly = (G.distLapMatrix ℂ).charpoly := by
  let G : SimpleGraph (Fin 3) := ⊤
  let φ : G.UnitGain := 1
  let ζ : Fin 3 → Circle := ![1, Circle.exp (Real.pi / 2), 1]
  let ψ : G.UnitGain := φ.switch ζ
  have hG : G.Connected := SimpleGraph.connected_top
  have hbal : φ.IsBalanced := SimpleGraph.UnitGain.isBalanced_one
  have hdc : IsDistanceCompatible φ := isDistanceCompatible_of_isBalanced hG hbal
  have hsw : φ.IsSwitchingEquiv ψ := ⟨ζ, rfl⟩
  have hcos := hdc.switchingEquiv_cospectral hG hsw
  have hbalψ : ψ.IsBalanced := hsw.isBalanced_iff.mp hbal
  have hcharLap : (gainDistLapMax ψ).charpoly = (G.distLapMatrix ℂ).charpoly :=
    (cospectral_distLapMatrix_of_isBalanced hG hbalψ).2.1
  exact ⟨hcos.1, hbalψ, hcos.2.1, hcos.2.2, hcharLap⟩

end Witnesses

end Papers.arxiv_2507_21345
