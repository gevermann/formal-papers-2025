module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2508_12938.Protocol
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pinching Channels, Algebraic Properties, Self-Adjointness, and Trace-Norm Contractivity

This module formalizes the foundational pinching-channel theory from Appendix Section 2
(`eqn20`–`eqn38`), Section 3.1 (`eqn3.1`), and Section 4 (`eqn4.4`–`eqn4.5`) of
Bhattacharyya–Chatterjee–Agrawal–Deb (`arXiv:2508.12938v1`).

1. **Pinching channels & bipartite action**: `pinchingChannel P ρ = ∑ i, P i * ρ * P i`,
   linearity, Hermiticity, positivity and density-matrix preservation, unitality, trace
   preservation, kernel inclusion `ker Λ[ρ] ≤ ker ρ`, bipartite lift `bipartitePinchingProj`, and
   two-projector algebraic decompositions (`eqn3.1`, `eqn4.4`, `eqn4.5`).
2. **Properties 1–4 & Hilbert–Schmidt self-adjointness**: idempotence (`eqn22`), identity on
   commuting states, orthogonal block extraction, trace invariance on blocks, and self-adjointness
   `Tr(A * Λ[B]) = Tr(Λ[A] * B)` (`eqn36`–`eqn38`).
3. **Operator-norm and trace-norm contractivity (Property 3)**: dual pairing
   `Re Tr(B * A) ≤ ‖B‖_op * ‖A‖₁`, Pythagorean operator-norm non-expansivity `‖Λ[V]‖_op ≤ ‖V‖_op`,
   trace-norm contractivity `‖Λ[A]‖₁ ≤ ‖A‖₁`, and `‖Λ[ρ] - Λ[σ]‖₁ ≤ ‖ρ - σ‖₁`.

## Main declarations

- `Papers.«arxiv-2508.12938».pinchingChannel`,
  `Papers.«arxiv-2508.12938».pinchingChannelLinearMap`,
  `Papers.«arxiv-2508.12938».bipartitePinchingProj`,
  `Papers.«arxiv-2508.12938».ker_pinchingChannel_le`,
  `Papers.«arxiv-2508.12938».pinchingChannel_two_eq`,
  `Papers.«arxiv-2508.12938».sub_pinchingChannel_two_eq`,
  `Papers.«arxiv-2508.12938».pinchingChannel_pinchingChannel`,
  `Papers.«arxiv-2508.12938».pinchingChannel_eq_self_of_commute`,
  `Papers.«arxiv-2508.12938».trace_mul_pinchingChannel_eq_diag`,
  `Papers.«arxiv-2508.12938».trace_mul_pinchingChannel_eq`,
  `Papers.«arxiv-2508.12938».frobenius_inner_pinchingChannel_left`,
  `Papers.«arxiv-2508.12938».re_trace_mul_le_l2_opNorm_mul_traceNorm`,
  `Papers.«arxiv-2508.12938».l2_opNorm_pinchingChannel_le`,
  `Papers.«arxiv-2508.12938».traceNorm_pinchingChannel_le`,
  `Papers.«arxiv-2508.12938».traceNorm_pinchingChannel_sub_le`.

## Source correspondence

- Appendix Section 2 (`eqn20`–`eqn38`, Properties 1–4): `pinchingChannel`,
  `pinchingChannel_pinchingChannel`, `pinchingChannel_eq_self_of_commute`,
  `traceNorm_pinchingChannel_sub_le`, `trace_mul_pinchingChannel_eq_diag`,
  `trace_mul_pinchingChannel_eq`, `frobenius_inner_pinchingChannel_left`.
- Section 3.1 (`eqn3.1`) and Section 4 (`eqn4.4`–`eqn4.5`): `pinchingChannel_two_eq`,
  `sub_pinchingChannel_two_eq`, `sub_pinchingChannel_two_offdiag`.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2508_12938

/-! ### 1. Pinching channels and algebraic decompositions -/

section PinchingBasic

variable {𝕜 d ι : Type*} [RCLike 𝕜] [Fintype ι] [Fintype d]

/-- Pinching channel `Λ[ρ] = ∑ i, P i * ρ * P i` associated with a family `P`. -/
def pinchingChannel (P : ι → Matrix d d 𝕜) (ρ : Matrix d d 𝕜) : Matrix d d 𝕜 :=
  ∑ i : ι, P i * ρ * P i

theorem pinchingChannel_def (P : ι → Matrix d d 𝕜) (ρ : Matrix d d 𝕜) :
    pinchingChannel P ρ = ∑ i : ι, P i * ρ * P i := by rfl

@[simp]
theorem pinchingChannel_zero (P : ι → Matrix d d 𝕜) : pinchingChannel P 0 = 0 := by
  simp [pinchingChannel_def]

theorem pinchingChannel_add (P : ι → Matrix d d 𝕜) (A B : Matrix d d 𝕜) :
    pinchingChannel P (A + B) = pinchingChannel P A + pinchingChannel P B := by
  simp only [pinchingChannel_def, mul_add, add_mul, Finset.sum_add_distrib]

theorem pinchingChannel_sub (P : ι → Matrix d d 𝕜) (A B : Matrix d d 𝕜) :
    pinchingChannel P (A - B) = pinchingChannel P A - pinchingChannel P B := by
  simp only [pinchingChannel_def, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem pinchingChannel_smul {α : Type*} [DistribSMul α 𝕜] [SMulCommClass α 𝕜 𝕜]
    [IsScalarTower α 𝕜 𝕜] (P : ι → Matrix d d 𝕜) (c : α) (A : Matrix d d 𝕜) :
    pinchingChannel P (c • A) = c • pinchingChannel P A := by
  ext a b
  simp only [pinchingChannel_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Finset.smul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]

/-- The pinching channel as a `𝕜`-linear map on `Matrix d d 𝕜`. -/
def pinchingChannelLinearMap (P : ι → Matrix d d 𝕜) : Matrix d d 𝕜 →ₗ[𝕜] Matrix d d 𝕜 where
  toFun := pinchingChannel P
  map_add' := pinchingChannel_add P
  map_smul' c A := pinchingChannel_smul P c A

theorem pinchingChannelLinearMap_apply (P : ι → Matrix d d 𝕜) (ρ : Matrix d d 𝕜) :
    pinchingChannelLinearMap P ρ = pinchingChannel P ρ := by rfl

theorem pinchingChannel_conjTranspose {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (A : Matrix d d 𝕜) : (pinchingChannel P A)ᴴ = pinchingChannel P Aᴴ := by
  simp only [pinchingChannel_def, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hHerm i).eq, Matrix.mul_assoc]

theorem isHermitian_pinchingChannel {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    {A : Matrix d d 𝕜} (hA : A.IsHermitian) : (pinchingChannel P A).IsHermitian := by
  rw [Matrix.IsHermitian, pinchingChannel_conjTranspose hHerm, hA.eq]

theorem posSemidef_pinchingChannel {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) : (pinchingChannel P ρ).PosSemidef := by
  rw [pinchingChannel_def]
  refine Matrix.posSemidef_sum _ fun i _ ↦ ?_
  rw [congrArg (P i * ρ * ·) (hHerm i).eq.symm]
  exact hρ.mul_mul_conjTranspose_same (P i)

private lemma star_dotProduct_mul_mul_mulVec {P : Matrix d d 𝕜} (hP : P.IsHermitian)
    (A : Matrix d d 𝕜) (x : d → 𝕜) :
    star x ⬝ᵥ ((P * A * P) *ᵥ x) = star (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
  calc
    star x ⬝ᵥ ((P * A * P) *ᵥ x)
        = star x ⬝ᵥ (P *ᵥ (A *ᵥ (P *ᵥ x))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (star x ᵥ* P) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
    _ = (star x ᵥ* Pᴴ) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [hP.eq]
    _ = star (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [← Matrix.star_mulVec]

/-- Kernel monotonicity under a pinching channel for PSD matrices: if `ker σ ≤ ker ρ`, then
`ker Λ[σ] ≤ ker Λ[ρ]`. -/
theorem ker_pinchingChannel_le_ker_pinchingChannel {P : ι → Matrix d d 𝕜}
    (hHerm : ∀ i, (P i).IsHermitian) {ρ σ : Matrix d d 𝕜} (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker (pinchingChannel P σ).mulVecLin ≤
      LinearMap.ker (pinchingChannel P ρ).mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hzero : star v ⬝ᵥ ((pinchingChannel P σ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  have hsum_zero : ∑ i : ι, star (P i *ᵥ v) ⬝ᵥ (σ *ᵥ (P i *ᵥ v)) = 0 := by
    rw [← hzero]
    simp only [pinchingChannel_def, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (star_dotProduct_mul_mul_mulVec (hHerm i) σ v).symm
  have each_zero : ∀ i : ι, star (P i *ᵥ v) ⬝ᵥ (σ *ᵥ (P i *ᵥ v)) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hσ.dotProduct_mulVec_nonneg _)).mp
      hsum_zero i (Finset.mem_univ i)
  have hσi (i : ι) : σ *ᵥ (P i *ᵥ v) = 0 := hσ.dotProduct_mulVec_zero_iff.mp (each_zero i)
  have hρi (i : ι) : ρ *ᵥ (P i *ᵥ v) = 0 := hker (by simpa using hσi i)
  simp only [pinchingChannel_def, Matrix.sum_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hρi i, Matrix.mulVec_zero]

variable [DecidableEq d]

theorem pinchingChannel_one [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) :
    pinchingChannel P 1 = 1 := by
  simp only [pinchingChannel_def, Matrix.mul_one]
  calc
    ∑ i : ι, P i * P i = ∑ i : ι, P i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa using hOrth i i
    _ = 1 := hSum

theorem trace_pinchingChannel [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) (A : Matrix d d 𝕜) :
    (pinchingChannel P A).trace = A.trace := by
  calc
    (pinchingChannel P A).trace = ∑ i : ι, (P i * A * P i).trace := by
      simp only [pinchingChannel_def, Matrix.trace_sum]
    _ = ∑ i : ι, ((P i * P i) * A).trace := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.trace_mul_comm (P i * A) (P i), ← Matrix.mul_assoc]
    _ = ∑ i : ι, (P i * A).trace := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : P i * P i = P i := by simpa using hOrth i i
      rw [hi]
    _ = ((∑ i : ι, P i) * A).trace := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul]
    _ = A.trace := by rw [hSum, Matrix.one_mul]

theorem posDef_pinchingChannel {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.PosDef) :
    (pinchingChannel P ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_pinchingChannel hHerm hρ.isHermitian) fun x hx ↦ ?_
  have hsum_vec : ∑ i : ι, P i *ᵥ x = x := by
    rw [← Matrix.sum_mulVec, hSum, Matrix.one_mulVec]
  have hex : ∃ i : ι, P i *ᵥ x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hx (by rw [← hsum_vec]; exact Finset.sum_eq_zero fun i _ ↦ hnone i)
  obtain ⟨i₀, hi₀⟩ := hex
  have heq :
      star x ⬝ᵥ ((pinchingChannel P ρ) *ᵥ x) =
        ∑ i : ι, star (P i *ᵥ x) ⬝ᵥ (ρ *ᵥ (P i *ᵥ x)) := by
    simp only [pinchingChannel_def, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ star_dotProduct_mul_mul_mulVec (hHerm i) ρ x
  rw [heq]
  exact Finset.sum_pos' (fun i _ ↦ hρ.posSemidef.dotProduct_mulVec_nonneg (P i *ᵥ x))
    ⟨i₀, Finset.mem_univ i₀, hρ.dotProduct_mulVec_pos hi₀⟩

theorem isDensityMatrix_pinchingChannel [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    (pinchingChannel P ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_pinchingChannel hHerm hρ.posSemidef,
      (trace_pinchingChannel hOrth hSum ρ).trans hρ.trace⟩

/-- Kernel inclusion `ker (Λ[ρ]) ≤ ker ρ` for any positive-semidefinite matrix `ρ`. -/
theorem ker_pinchingChannel_le {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) :
    LinearMap.ker (pinchingChannel P ρ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hzero : star v ⬝ᵥ ((pinchingChannel P ρ) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  have hsum_zero : ∑ i : ι, star (P i *ᵥ v) ⬝ᵥ (ρ *ᵥ (P i *ᵥ v)) = 0 := by
    rw [← hzero]
    simp only [pinchingChannel_def, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (star_dotProduct_mul_mul_mulVec (hHerm i) ρ v).symm
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ star (P i *ᵥ v) ⬝ᵥ (ρ *ᵥ (P i *ᵥ v)) := fun i _ ↦
    hρ.dotProduct_mulVec_nonneg (P i *ᵥ v)
  have each_zero : ∀ i : ι, star (P i *ᵥ v) ⬝ᵥ (ρ *ᵥ (P i *ᵥ v)) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
  have hmulVec_each : ∀ i : ι, ρ *ᵥ (P i *ᵥ v) = 0 := fun i ↦
    hρ.dotProduct_mulVec_zero_iff.mp (each_zero i)
  calc
    ρ *ᵥ v = ρ *ᵥ ((∑ i : ι, P i) *ᵥ v) := by rw [hSum, Matrix.one_mulVec]
    _ = ∑ i : ι, ρ *ᵥ (P i *ᵥ v) := by simp only [Matrix.sum_mulVec, Matrix.mulVec_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ hmulVec_each i

end PinchingBasic

/-! ### 2. Bipartite pinching lift and two-projector decompositions -/

section BipartiteAndTwoProj

variable {𝕜 dA dB dE : Type*} [RCLike 𝕜]

/-- Bipartite lift `P i ⊗ₖ 1` of Alice's local measurement projectors `P i` onto `dA × dB`. -/
def bipartitePinchingProj {ι : Type*} [DecidableEq dB] (P : ι → Matrix dA dA 𝕜) (i : ι) :
    Matrix (dA × dB) (dA × dB) 𝕜 :=
  P i ⊗ₖ (1 : Matrix dB dB 𝕜)

theorem bipartitePinchingProj_def {ι : Type*} [DecidableEq dB] (P : ι → Matrix dA dA 𝕜) (i : ι) :
    bipartitePinchingProj (dB := dB) P i = P i ⊗ₖ (1 : Matrix dB dB 𝕜) := by rfl

theorem isHermitian_bipartitePinchingProj {ι : Type*} [DecidableEq dB]
    {P : ι → Matrix dA dA 𝕜} (hHerm : ∀ i, (P i).IsHermitian) (i : ι) :
    (bipartitePinchingProj (dB := dB) P i).IsHermitian := by
  rw [bipartitePinchingProj_def]
  exact Matrix.IsHermitian.kronecker (hHerm i) Matrix.isHermitian_one

theorem mul_bipartitePinchingProj {ι : Type*} [DecidableEq ι] [Fintype dA] [Fintype dB]
    [DecidableEq dB] {P : ι → Matrix dA dA 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0) (i j : ι) :
    bipartitePinchingProj (dB := dB) P i * bipartitePinchingProj (dB := dB) P j =
      if i = j then bipartitePinchingProj (dB := dB) P i else 0 := by
  simp only [bipartitePinchingProj_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hOrth i j]
  split_ifs <;> simp

theorem sum_bipartitePinchingProj {ι : Type*} [Fintype ι] [DecidableEq dA] [DecidableEq dB]
    {P : ι → Matrix dA dA 𝕜} (hSum : ∑ i : ι, P i = 1) :
    ∑ i : ι, bipartitePinchingProj (dB := dB) P i = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, bipartitePinchingProj_def, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_zero]
  by_cases hb : b₁ = b₂
  · subst hb
    have ha := congr_fun₂ hSum a₁ a₂
    simpa [Matrix.sum_apply, Matrix.one_apply] using ha
  · simp [hb]

/-- Tracing out Eve and Alice's outcome register from `coherentMeasMat P ψ` gives the bipartite
pinching channel applied to `ρ_AB = ψ * ψᴴ` (Appendix Eq. 20). -/
theorem partialTraceRight_pureBipartiteState_coherentMeasMat_eq_pinching
    [Fintype dA] [Fintype dB] [DecidableEq dB] [Fintype dE]
    {P : Fin 2 → Matrix dA dA 𝕜} (hHerm : ∀ x, (P x).IsHermitian)
    (ψ : Matrix (dA × dB) dE 𝕜) :
    (pureBipartiteState (coherentMeasMat P ψ)).partialTraceRight =
      pinchingChannel (bipartitePinchingProj (dB := dB) P) (ψ * ψᴴ) := by
  rw [partialTraceRight_pureBipartiteState_coherentMeasMat hHerm ψ, pinchingChannel_def]
  simp only [bipartitePinchingProj_def]

/-- Restated Stinespring entropy-production identity in terms of `pinchingChannel` (Eq. 17 / 20).
-/
theorem condEntropyBits_coherentMeas_eq_pinching_delta
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dE] [DecidableEq dE]
    {P : Fin 2 → Matrix dA dA 𝕜} (hHerm : ∀ x, (P x).IsHermitian)
    (hOrth : ∀ x y, P x * P y = if x = y then P x else 0) (hSum : ∑ x : Fin 2, P x = 1)
    (ψ : Matrix (dA × dB) dE 𝕜) :
    condEntropyRightGivenLeftBits
        (pureBipartiteState (coherentMeasMat P ψ)).partialTraceLeft =
      vonNeumannEntropyBits (pinchingChannel (bipartitePinchingProj (dB := dB) P) (ψ * ψᴴ)) -
        vonNeumannEntropyBits (ψ * ψᴴ) := by
  rw [condEntropyBits_coherentMeas_eq_delta hHerm hOrth hSum ψ, pinchingChannel_def]
  simp only [bipartitePinchingProj_def]

/-- Algebraic expansion of a two-projector pinching channel:
`Λ[ρ] = 2 • (P 0 * ρ * P 0) + ρ - (P 0 * ρ + ρ * P 0)` (`eqn3.1`). -/
theorem pinchingChannel_two_eq [Fintype dA] [DecidableEq dA]
    {P : Fin 2 → Matrix dA dA 𝕜} (hSum : ∑ x : Fin 2, P x = 1) (ρ : Matrix dA dA 𝕜) :
    pinchingChannel P ρ = 2 • (P 0 * ρ * P 0) + ρ - (P 0 * ρ + ρ * P 0) := by
  have hP1 : P 1 = 1 - P 0 := by
    rw [Fin.sum_univ_two] at hSum
    exact eq_sub_of_add_eq' hSum
  rw [pinchingChannel_def, Fin.sum_univ_two, hP1]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]
  abel

/-- Difference expansion for a two-projector pinching channel (`eqn4.4` / `eqn4.5`):
`ρ - Λ[ρ] = (P 0 * ρ + ρ * P 0) - 2 • (P 0 * ρ * P 0)`. -/
theorem sub_pinchingChannel_two_eq [Fintype dA] [DecidableEq dA]
    {P : Fin 2 → Matrix dA dA 𝕜} (hSum : ∑ x : Fin 2, P x = 1) (ρ : Matrix dA dA 𝕜) :
    ρ - pinchingChannel P ρ = (P 0 * ρ + ρ * P 0) - 2 • (P 0 * ρ * P 0) := by
  rw [pinchingChannel_two_eq hSum ρ]
  abel

/-- Off-diagonal block decomposition `ρ - Λ[ρ] = (1 - P 0) * ρ * P 0 + P 0 * ρ * (1 - P 0)`. -/
theorem sub_pinchingChannel_two_offdiag [Fintype dA] [DecidableEq dA]
    {P : Fin 2 → Matrix dA dA 𝕜} (hSum : ∑ x : Fin 2, P x = 1) (ρ : Matrix dA dA 𝕜) :
    ρ - pinchingChannel P ρ = (1 - P 0) * ρ * P 0 + P 0 * ρ * (1 - P 0) := by
  rw [sub_pinchingChannel_two_eq hSum ρ, one_sub_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, two_smul]
  abel

end BipartiteAndTwoProj

/-! ### 3. Pinching Properties 1–4 (Idempotence, Commutators, Trace-Norm Contraction, Blocks) -/

section PinchingPropsBasic

variable {𝕜 d ι : Type*} [RCLike 𝕜] [Fintype ι] [Fintype d]

/-- **Property 1 (Idempotence, `eqn22`)**: `Λ[Λ[ρ]] = Λ[ρ]`. -/
theorem pinchingChannel_pinchingChannel [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0) (ρ : Matrix d d 𝕜) :
    pinchingChannel P (pinchingChannel P ρ) = pinchingChannel P ρ := by
  simp only [pinchingChannel_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : ι, P i * (P j * ρ * P j) * P i
        = ∑ j : ι, (P i * P j) * ρ * (P j * P i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mul_assoc]
    _ = (P i * P i) * ρ * (P i * P i) := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            simp [hOrth i j, hji.symm]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
    _ = P i * ρ * P i := by
          have hii : P i * P i = P i := by simpa using hOrth i i
          rw [hii]

/-- **Property 2**: if `ρ` commutes with every projector `P i`, then `Λ[ρ] = ρ`. -/
theorem pinchingChannel_eq_self_of_commute [DecidableEq ι] [DecidableEq d] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) {ρ : Matrix d d 𝕜} (hcomm : ∀ i, ρ * P i = P i * ρ) :
    pinchingChannel P ρ = ρ := by
  calc
    pinchingChannel P ρ = ∑ i : ι, P i * (ρ * P i) := by
      simp only [pinchingChannel_def, Matrix.mul_assoc]
    _ = ∑ i : ι, (P i * P i) * ρ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcomm i, Matrix.mul_assoc]
    _ = ∑ i : ι, P i * ρ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hii : P i * P i = P i := by simpa using hOrth i i
      rw [hii]
    _ = (∑ i : ι, P i) * ρ := (Finset.sum_mul _ _ _).symm
    _ = ρ := by rw [hSum, Matrix.one_mul]

/-- **Property 4 (Block extraction)**: `P i * Λ[ρ] * P i = P i * ρ * P i`. -/
theorem mul_pinchingChannel_mul [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0) (i : ι) (ρ : Matrix d d 𝕜) :
    P i * pinchingChannel P ρ * P i = P i * ρ * P i := by
  simp only [pinchingChannel_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · have hii : P i * P i = P i := by simpa using hOrth i i
    simp only [← Matrix.mul_assoc, hii]
    simp only [Matrix.mul_assoc, hii]
  · intro j _ hji
    simp only [← Matrix.mul_assoc, hOrth i j, hji.symm, ↓reduceIte, Matrix.zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Property 4 (Trace preservation on blocks)**: `Tr(P i * Λ[ρ]) = Tr(P i * ρ)`. -/
theorem trace_mul_pinchingChannel_eq_diag [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0) (i : ι) (ρ : Matrix d d 𝕜) :
    (P i * pinchingChannel P ρ).trace = (P i * ρ).trace := by
  have hii : P i * P i = P i := by simpa using hOrth i i
  calc
    (P i * pinchingChannel P ρ).trace
        = ((P i * P i) * pinchingChannel P ρ).trace := by rw [hii]
    _ = (P i * pinchingChannel P ρ * P i).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm (P i)]
    _ = (P i * ρ * P i).trace := by rw [mul_pinchingChannel_mul hOrth i ρ]
    _ = ((P i * P i) * ρ).trace := by
          rw [Matrix.trace_mul_comm (P i * ρ) (P i), ← Matrix.mul_assoc]
    _ = (P i * ρ).trace := by rw [hii]

/-- **Hilbert–Schmidt self-adjointness (`eqn36`–`eqn38`)**:
`Tr(A * Λ[B]) = Tr(Λ[A] * B)`. -/
theorem trace_mul_pinchingChannel_eq (P : ι → Matrix d d 𝕜) (A B : Matrix d d 𝕜) :
    (A * pinchingChannel P B).trace = (pinchingChannel P A * B).trace := by
  simp only [pinchingChannel_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (A * (P i * B * P i)).trace
        = (A * (P i * B) * P i).trace := by rw [← Matrix.mul_assoc A (P i * B) (P i)]
    _ = (P i * (A * (P i * B))).trace := Matrix.trace_mul_comm _ _
    _ = (P i * A * P i * B).trace := by simp only [Matrix.mul_assoc]

end PinchingPropsBasic

section PinchingSelfAdjointFrob

open scoped Matrix.Norms.Frobenius

/-- Hilbert–Schmidt inner-product self-adjointness of pinching channels for Hermitian projectors:
`⟪A, Λ[B]⟫ = ⟪Λ[A], B⟫`. -/
theorem frobenius_inner_pinchingChannel_left {𝕜 d ι : Type*} [RCLike 𝕜] [Fintype ι] [Fintype d]
    {P : ι → Matrix d d 𝕜} (hHerm : ∀ i, (P i).IsHermitian) (A B : Matrix d d 𝕜) :
    ⟪A, pinchingChannel P B⟫_𝕜 = ⟪pinchingChannel P A, B⟫_𝕜 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    trace_mul_pinchingChannel_eq P Aᴴ B, pinchingChannel_conjTranspose hHerm]

end PinchingSelfAdjointFrob

section PinchingTraceNorm

open scoped Matrix.Norms.L2Operator

variable {𝕜 d ι : Type*} [RCLike 𝕜] [Fintype ι] [Fintype d] [DecidableEq d]

/-- Dual pairing bound `Re Tr(B * A) ≤ ‖B‖_op * ‖A‖₁` relating Euclidean operator norm and
trace norm over `[RCLike 𝕜]`. -/
theorem re_trace_mul_le_l2_opNorm_mul_traceNorm (B A : Matrix d d 𝕜) :
    RCLike.re (B * A).trace ≤ ‖B‖ * A.traceNorm := by
  obtain ⟨Q, hQ, hQA⟩ := Matrix.exists_unitary_mul_posSemidef A
  let H : Matrix d d 𝕜 := Q * A
  let Qu : Matrix.unitaryGroup d 𝕜 := ⟨Q, hQ⟩
  let M : Matrix d d 𝕜 := B * Qᴴ
  have hQmul : Qᴴ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hA_eq : A = Qᴴ * H := by
    simp only [H, ← Matrix.mul_assoc, hQmul, Matrix.one_mul]
  have hM_norm : ‖M‖ ≤ ‖B‖ := by
    simpa only [M, show Qᴴ = ((star Qu : Matrix.unitaryGroup d 𝕜) : Matrix d d 𝕜) from rfl] using
      (Matrix.l2_opNorm_mul_unitary B (star Qu)).le
  let U : Matrix.unitaryGroup d 𝕜 := hQA.isHermitian.eigenvectorUnitary
  let C : Matrix d d 𝕜 := (U : Matrix d d 𝕜)ᴴ * M * (U : Matrix d d 𝕜)
  have hC_norm : ‖C‖ = ‖M‖ := by
    simpa [C, Matrix.star_eq_conjTranspose] using Matrix.l2_opNorm_unitary_conj (star U) M
  have htr_MH :
      RCLike.re (M * H).trace = ∑ k : d, hQA.isHermitian.eigenvalues k * RCLike.re (C k k) := by
    have hHspec := hQA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hHspec
    have hMH :
        (M * H).trace =
          (C * Matrix.diagonal (RCLike.ofReal ∘ hQA.isHermitian.eigenvalues)).trace := by
      change (M * (Q * A)).trace = _
      conv_lhs => rw [hHspec]
      calc
        (M * ((U : Matrix d d 𝕜) *
            Matrix.diagonal (RCLike.ofReal ∘ hQA.isHermitian.eigenvalues) *
            star (U : Matrix d d 𝕜))).trace
            = ((M * ((U : Matrix d d 𝕜) *
                Matrix.diagonal (RCLike.ofReal ∘ hQA.isHermitian.eigenvalues))) *
                star (U : Matrix d d 𝕜)).trace := by rw [← Matrix.mul_assoc]
        _ = (star (U : Matrix d d 𝕜) * (M * ((U : Matrix d d 𝕜) *
                Matrix.diagonal (RCLike.ofReal ∘ hQA.isHermitian.eigenvalues)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (C * Matrix.diagonal (RCLike.ofReal ∘ hQA.isHermitian.eigenvalues)).trace := by
              simp only [C, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [hMH, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
      RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im]
    ring
  have hre_le (k : d) : RCLike.re (C k k) ≤ ‖B‖ :=
    (RCLike.re_le_norm (C k k)).trans
      ((Matrix.norm_apply_le_l2_opNorm C k k).trans (hC_norm.symm ▸ hM_norm))
  have hH_tr : H.traceNorm = A.traceNorm := by
    simpa only [H] using Matrix.traceNorm_unitary_mul Qu A
  have hBA : (B * A).trace = (M * H).trace := by
    rw [hA_eq, ← Matrix.mul_assoc]
  calc
    RCLike.re (B * A).trace = ∑ k : d, hQA.isHermitian.eigenvalues k * RCLike.re (C k k) := by
      rw [hBA, htr_MH]
    _ ≤ ∑ k : d, hQA.isHermitian.eigenvalues k * ‖B‖ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hre_le k) (hQA.eigenvalues_nonneg k)
    _ = ‖B‖ * RCLike.re H.trace := by
      rw [← Finset.sum_mul, mul_comm, hQA.isHermitian.trace_eq_sum_eigenvalues, map_sum]
      simp only [RCLike.ofReal_re]
    _ = ‖B‖ * A.traceNorm := by rw [← hQA.traceNorm_eq_re_trace, hH_tr]

/-- A pinching channel is non-expansive in the Euclidean operator norm: `‖Λ[V]‖_op ≤ ‖V‖_op`. -/
theorem l2_opNorm_pinchingChannel_le [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) (V : Matrix d d 𝕜) :
    ‖pinchingChannel P V‖ ≤ ‖V‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (pinchingChannel P V)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V) fun x ↦ ?_
  let T : ι → (EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d) :=
    fun i ↦ Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) (P i)
  let TV : EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d :=
    Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) V
  have hT_adj (i : ι) : (T i).adjoint = T i := by
    simp only [T, Matrix.adjoint_toEuclideanCLM, (hHerm i).eq]
  have hT_mul (i j : ι) (w : EuclideanSpace 𝕜 d) :
      T i (T j w) = if i = j then T i w else 0 := by
    have hmul : T i * T j = Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) (P i * P j) :=
      (map_mul (Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)) (P i) (P j)).symm
    have happly := congrArg (fun f : EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d ↦ f w) hmul
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hOrth i j] at happly
    split_ifs at happly ⊢
    · exact happly
    · simpa only [map_zero, zero_apply] using happly
  have hT_orth (i j : ι) (hij : i ≠ j) (u v : EuclideanSpace 𝕜 d) :
      ⟪T i u, T j v⟫_𝕜 = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hT_adj i, hT_mul i j v]
    simp [hij]
  have hT_norm (i : ι) (w : EuclideanSpace 𝕜 d) : ‖T i w‖ ≤ ‖w‖ := by
    have hre : ‖T i w‖ ^ 2 = RCLike.re ⟪w, T i w⟫_𝕜 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (T i w)]
      have h1 : ⟪T i w, T i w⟫_𝕜 = ⟪w, T i w⟫_𝕜 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hT_adj i, hT_mul i i w]
        simp
      rw [h1]
    have hbd : ‖T i w‖ ^ 2 ≤ ‖w‖ * ‖T i w‖ := by
      rw [hre]
      exact (RCLike.re_le_norm ⟪w, T i w⟫_𝕜).trans (norm_inner_le_norm w (T i w))
    nlinarith [norm_nonneg (T i w), norm_nonneg w]
  have hy_sum : ∑ i : ι, T i x = x := by
    have hmap : ∑ i : ι, T i = 1 := by
      simp only [T, ← map_sum, hSum, map_one]
    calc
      ∑ i : ι, T i x = (∑ i : ι, T i) x := (sum_apply Finset.univ T x).symm
      _ = x := by rw [hmap, one_apply_eq_self]
  let y : ι → EuclideanSpace 𝕜 d := fun i ↦ T i x
  let z : ι → EuclideanSpace 𝕜 d := fun i ↦ T i (TV (y i))
  have hPV_apply :
      Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) (pinchingChannel P V) x = ∑ i : ι, z i := by
    have hmap :
        Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) (pinchingChannel P V) =
          ∑ i : ι, T i * TV * T i := by
      simp only [pinchingChannel_def, map_sum, map_mul, T, TV]
    rw [hmap, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, z, y]
  have hy_orth : (↑(Finset.univ : Finset ι) : Set ι).Pairwise fun i j ↦ ⟪y i, y j⟫_𝕜 = 0 :=
    fun _ _ _ _ hij ↦ hT_orth _ _ hij x x
  have hz_orth : (↑(Finset.univ : Finset ι) : Set ι).Pairwise fun i j ↦ ⟪z i, z j⟫_𝕜 = 0 :=
    fun _ _ _ _ hij ↦ hT_orth _ _ hij (TV (y _)) (TV (y _))
  have hsq :
      ‖Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜) (pinchingChannel P V) x‖ ^ 2 ≤
        (‖V‖ * ‖x‖) ^ 2 := by
    rw [hPV_apply, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero hz_orth]
    calc
      ∑ i : ι, ‖z i‖ ^ 2
          ≤ ∑ i : ι, (‖V‖ * ‖y i‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : ‖z i‖ ≤ ‖V‖ * ‖y i‖ := by
              calc
                ‖z i‖ = ‖T i (TV (y i))‖ := rfl
                _ ≤ ‖TV (y i)‖ := hT_norm i (TV (y i))
                _ ≤ ‖TV‖ * ‖y i‖ := TV.le_opNorm (y i)
                _ = ‖V‖ * ‖y i‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
            exact pow_le_pow_left₀ (norm_nonneg (z i)) hi 2
      _ = ‖V‖ ^ 2 * ∑ i : ι, ‖y i‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
      _ = ‖V‖ ^ 2 * ‖∑ i : ι, y i‖ ^ 2 := by
            rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero hy_orth]
      _ = (‖V‖ * ‖x‖) ^ 2 := by
            rw [show ∑ i : ι, y i = x from hy_sum, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg V) (norm_nonneg x))).mp hsq

/-- A pinching channel is contractive in the trace norm: `‖Λ[A]‖₁ ≤ ‖A‖₁`. -/
theorem traceNorm_pinchingChannel_le [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) (A : Matrix d d 𝕜) :
    (pinchingChannel P A).traceNorm ≤ A.traceNorm := by
  obtain ⟨Q, hQ, hQB⟩ := Matrix.exists_unitary_mul_posSemidef (pinchingChannel P A)
  have hnorm : (pinchingChannel P A).traceNorm = RCLike.re (Q * pinchingChannel P A).trace := by
    rw [← hQB.traceNorm_eq_re_trace]
    exact (Matrix.traceNorm_unitary_mul ⟨Q, hQ⟩ (pinchingChannel P A)).symm
  rw [hnorm, trace_mul_pinchingChannel_eq P Q A]
  calc
    RCLike.re (pinchingChannel P Q * A).trace
        ≤ ‖pinchingChannel P Q‖ * A.traceNorm :=
          re_trace_mul_le_l2_opNorm_mul_traceNorm (pinchingChannel P Q) A
    _ ≤ ‖Q‖ * A.traceNorm :=
          mul_le_mul_of_nonneg_right (l2_opNorm_pinchingChannel_le hHerm hOrth hSum Q)
            A.traceNorm_nonneg
    _ ≤ 1 * A.traceNorm :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_unitary_le_one ⟨Q, hQ⟩)
            A.traceNorm_nonneg
    _ = A.traceNorm := one_mul _

/-- **Property 3 (Trace-distance contractivity)**: `‖Λ[ρ] - Λ[σ]‖₁ ≤ ‖ρ - σ‖₁`. -/
theorem traceNorm_pinchingChannel_sub_le [DecidableEq ι] {P : ι → Matrix d d 𝕜}
    (hHerm : ∀ i, (P i).IsHermitian)
    (hOrth : ∀ i j, P i * P j = if i = j then P i else 0)
    (hSum : ∑ i : ι, P i = 1) (ρ σ : Matrix d d 𝕜) :
    (pinchingChannel P ρ - pinchingChannel P σ).traceNorm ≤ (ρ - σ).traceNorm := by
  rw [← pinchingChannel_sub P ρ σ]
  exact traceNorm_pinchingChannel_le hHerm hOrth hSum (ρ - σ)

end PinchingTraceNorm

end Papers.arxiv_2508_12938

end
