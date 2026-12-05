module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Santamaria, Jesus Gutierrez,
   Mohammad Soleymani, Eduard Jorswieck, "Rate Analysis and Optimization of LoS Beyond Diagonal
   RIS-assisted MIMO Systems", arXiv:2504.07647 (v1), https://arxiv.org/abs/2504.07647v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TakagiFactorization.Basic
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Analysis.Matrix.TakagiFactorization.Alignment
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# BD-RIS-Assisted LoS MIMO Channel Model

This module formalizes the system model, line-of-sight (LoS) rank-one channel decomposition,
half-wavelength uniform linear array (ULA) steering vectors, achievable Gaussian MIMO rate,
Rician fading model, and three-dimensional log-distance path-loss deployment geometry from
Santamaria, Gutierrez, Soleymani, and Jorswieck (`arXiv:2504.07647v1`, Sections 2 and 4).

## Main declarations

- `Papers.arxiv_2504_07647.mimoEquivalentChannel`: equivalent MIMO channel
  `H = Hd + F * Θ * Gᴴ`.
- `Papers.arxiv_2504_07647.bdRisFeasibleSet`: reciprocal passive BD-RIS scattering manifold
  `{Θ | Θᵀ = Θ ∧ Θᴴ * Θ = 1}` (`Matrix.complexSymmetricUnitarySet M`).
- `Papers.arxiv_2504_07647.pureLoSForwardChannel`,
  `Papers.arxiv_2504_07647.pureLoSBackwardChannel`,
  `Papers.arxiv_2504_07647.mimoEquivalentChannel_pureLoS`,
  `Papers.arxiv_2504_07647.mimoEquivalentChannel_pureLoS_polar`: rank-one pure-LoS forward /
  backward channel factorization and scalar reflection reduction.
- `Papers.arxiv_2504_07647.ulaSteeringVector`,
  `Papers.arxiv_2504_07647.norm_ulaSteeringVector`,
  `Papers.arxiv_2504_07647.sum_norm_mul_ulaSteeringVector`: half-wavelength ULA array response
  and unit-norm / Hadamard $\ell_1$ identities.
- `Papers.arxiv_2504_07647.mimoReceiveGram`, `Papers.arxiv_2504_07647.mimoAchievableRate`,
  `Papers.arxiv_2504_07647.mimoReceiveGram_posDef`,
  `Papers.arxiv_2504_07647.mimoAchievableRate_nonneg`: MIMO receive covariance Gram matrix
  `I + σ⁻² H Rxx Hᴴ` and achievable rate `log det(...)`.
- `Papers.arxiv_2504_07647.ricianChannel`,
  `Papers.arxiv_2504_07647.logDistancePathLossDb`,
  `Papers.arxiv_2504_07647.noisePowerDbm`,
  `Papers.arxiv_2504_07647.deployment_ris_closer_than_direct`,
  `Papers.arxiv_2504_07647.pureLoS_channel_witness`: Rician channel model and 3D deployment
  geometry.

## Source correspondence

- `Main.tex`, Section 2:
  - Eq. (1): `mimoEquivalentChannel`.
  - Unnumbered feasibility set $\mathcal{T}$: `bdRisFeasibleSet`.
  - Eq. (2): `pureLoSForwardChannel`, `pureLoSBackwardChannel`.
  - Eq. (3): `ulaSteeringVector`, `norm_ulaSteeringVector`.
  - Eq. (4): `mimoEquivalentChannel_pureLoS`,
    `mimoEquivalentChannel_pureLoS_polar`.
- `Main.tex`, Section 3:
  - Eq. (7) objective: `mimoAchievableRate`.
- `Main.tex`, Section 4:
  - Eq. (14): `ricianChannel`, `ricianChannel_zero`, `ricianChannel_power_conservation`.
  - Deployment geometry & path loss: `logDistancePathLossDb`, `noisePowerDbm`,
    `deployment_ris_closer_than_direct`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix
export PaperLib.Matrix (colOuterProduct colOuterProduct_def colOuterProduct_apply)
end Matrix

namespace Papers.arxiv_2504_07647

section EquivalentChannel

/-- Equivalent BD-RIS-assisted MIMO channel `H = Hd + F * Θ * Gᴴ`. -/
def mimoEquivalentChannel {nR nT M : Type*} [Fintype M] (Hd : Matrix nR nT ℂ)
    (F : Matrix nR M ℂ) (Θ : Matrix M M ℂ) (G : Matrix nT M ℂ) : Matrix nR nT ℂ :=
  Hd + F * Θ * Gᴴ

/-- Definitional expansion of `mimoEquivalentChannel`. -/
theorem mimoEquivalentChannel_def {nR nT M : Type*} [Fintype M] (Hd : Matrix nR nT ℂ)
    (F : Matrix nR M ℂ) (Θ : Matrix M M ℂ) (G : Matrix nT M ℂ) :
    mimoEquivalentChannel Hd F Θ G = Hd + F * Θ * Gᴴ := rfl

/-- Entrywise evaluation of `mimoEquivalentChannel`. -/
@[simp, grind =]
theorem mimoEquivalentChannel_apply {nR nT M : Type*} [Fintype M] (Hd : Matrix nR nT ℂ)
    (F : Matrix nR M ℂ) (Θ : Matrix M M ℂ) (G : Matrix nT M ℂ) (i : nR) (j : nT) :
    mimoEquivalentChannel Hd F Θ G i j = Hd i j + (F * Θ * Gᴴ) i j := rfl

/-- Feasibility set `T = {Θ | Θᵀ = Θ ∧ Θᴴ * Θ = 1}` of reciprocal passive BD-RIS scattering
matrices, realized by `Matrix.complexSymmetricUnitarySet`. -/
def bdRisFeasibleSet (M : Type*) [Fintype M] [DecidableEq M] : Set (Matrix M M ℂ) :=
  Matrix.complexSymmetricUnitarySet M

/-- Definitional expansion of `bdRisFeasibleSet` in terms of `Matrix.complexSymmetricUnitarySet`. -/
theorem bdRisFeasibleSet_def (M : Type*) [Fintype M] [DecidableEq M] :
    bdRisFeasibleSet M = Matrix.complexSymmetricUnitarySet M := rfl

/-- Membership characterization for `bdRisFeasibleSet`. -/
@[simp, grind =]
theorem mem_bdRisFeasibleSet_iff {M : Type*} [Fintype M] [DecidableEq M] (Θ : Matrix M M ℂ) :
    Θ ∈ bdRisFeasibleSet M ↔ Θᵀ = Θ ∧ Θᴴ * Θ = 1 :=
  Matrix.mem_complexSymmetricUnitarySet_iff Θ

/-- Equivalent characterization of `bdRisFeasibleSet` via `Matrix.unitaryGroup`. -/
theorem mem_bdRisFeasibleSet_iff_mem_unitaryGroup {M : Type*} [Fintype M] [DecidableEq M]
    (Θ : Matrix M M ℂ) :
    Θ ∈ bdRisFeasibleSet M ↔ Θᵀ = Θ ∧ Θ ∈ Matrix.unitaryGroup M ℂ :=
  Matrix.mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup Θ

/-- The identity matrix belongs to `bdRisFeasibleSet M`. -/
theorem one_mem_bdRisFeasibleSet (M : Type*) [Fintype M] [DecidableEq M] :
    (1 : Matrix M M ℂ) ∈ bdRisFeasibleSet M := by
  simp

/-- For any unitary matrix `U`, the Autonne–Takagi product `U * Uᵀ` belongs to
`bdRisFeasibleSet M`. -/
theorem mul_transpose_mem_bdRisFeasibleSet {M : Type*} [Fintype M] [DecidableEq M]
    (U : Matrix.unitaryGroup M ℂ) :
    (U : Matrix M M ℂ) * (U : Matrix M M ℂ)ᵀ ∈ bdRisFeasibleSet M :=
  Matrix.mul_transpose_mem_complexSymmetricUnitarySet U

/-- Global phase rotation `exp(j θ) • Θ` preserves membership in `bdRisFeasibleSet M`. -/
theorem exp_smul_mem_bdRisFeasibleSet {M : Type*} [Fintype M] [DecidableEq M]
    {Θ : Matrix M M ℂ} (hΘ : Θ ∈ bdRisFeasibleSet M) (θ : ℝ) :
    Complex.exp (Complex.I * θ) • Θ ∈ bdRisFeasibleSet M := by
  rw [mem_bdRisFeasibleSet_iff] at hΘ ⊢
  refine ⟨by rw [Matrix.transpose_smul, hΘ.1], ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hΘ.2]
  have hexp : star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  rw [hexp, one_smul]

end EquivalentChannel

section PureLoSChannel

/-- Rank-one pure-LoS forward channel `G = gd * gaᴴ` from Tx to BD-RIS (so `Gᴴ = ga * gdᴴ`). -/
def pureLoSForwardChannel {nT M : Type*} (gd : nT → ℂ) (ga : M → ℂ) : Matrix nT M ℂ :=
  Matrix.colOuterProduct gd ga

/-- Definitional expansion of `pureLoSForwardChannel`. -/
theorem pureLoSForwardChannel_def {nT M : Type*} (gd : nT → ℂ) (ga : M → ℂ) :
    pureLoSForwardChannel gd ga = Matrix.colOuterProduct gd ga := rfl

/-- Entrywise evaluation of `pureLoSForwardChannel`. -/
@[simp, grind =]
theorem pureLoSForwardChannel_apply {nT M : Type*} (gd : nT → ℂ) (ga : M → ℂ)
    (i : nT) (j : M) :
    pureLoSForwardChannel gd ga i j = gd i * star (ga j) := rfl

/-- Rank-one pure-LoS backward channel `F = fa * fdᴴ` from BD-RIS to Rx. -/
def pureLoSBackwardChannel {nR M : Type*} (fa : nR → ℂ) (fd : M → ℂ) : Matrix nR M ℂ :=
  Matrix.colOuterProduct fa fd

/-- Definitional expansion of `pureLoSBackwardChannel`. -/
theorem pureLoSBackwardChannel_def {nR M : Type*} (fa : nR → ℂ) (fd : M → ℂ) :
    pureLoSBackwardChannel fa fd = Matrix.colOuterProduct fa fd := rfl

/-- Entrywise evaluation of `pureLoSBackwardChannel`. -/
@[simp, grind =]
theorem pureLoSBackwardChannel_apply {nR M : Type*} (fa : nR → ℂ) (fd : M → ℂ)
    (i : nR) (j : M) :
    pureLoSBackwardChannel fa fd i j = fa i * star (fd j) := rfl

/-- Conjugate transpose of the pure-LoS forward channel: `Gᴴ = ga * gdᴴ`. -/
@[simp]
theorem conjTranspose_pureLoSForwardChannel {nT M : Type*} (gd : nT → ℂ) (ga : M → ℂ) :
    (pureLoSForwardChannel gd ga)ᴴ = Matrix.colOuterProduct ga gd := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- **Pure-LoS equivalent channel reduction**: when `F = fa * fdᴴ` and `Gᴴ = ga * gdᴴ`,
`Hd + F * Θ * Gᴴ = Hd + (fdᴴ * Θ * ga) • (fa * gdᴴ)`. -/
theorem mimoEquivalentChannel_pureLoS {nR nT M : Type*} [Fintype M]
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    (Θ : Matrix M M ℂ) :
    mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ (pureLoSForwardChannel gd ga) =
      Hd + (star fd ⬝ᵥ (Θ *ᵥ ga)) • Matrix.colOuterProduct fa gd := by
  ext i j
  simp only [mimoEquivalentChannel_apply, conjTranspose_pureLoSForwardChannel,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.colOuterProduct_apply,
    Matrix.mul_apply, pureLoSBackwardChannel_apply, dotProduct, Matrix.mulVec]
  congr 1
  calc ∑ k : M, (∑ l : M, fa i * star (fd l) * Θ l k) * (ga k * star (gd j))
      = ∑ k : M, ∑ l : M, fa i * star (fd l) * Θ l k * (ga k * star (gd j)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    _ = ∑ l : M, ∑ k : M, fa i * star (fd l) * Θ l k * (ga k * star (gd j)) :=
        Finset.sum_comm
    _ = ∑ l : M, (star (fd l) * ∑ k : M, Θ l k * ga k) * (fa i * star (gd j)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ l : M, star (fd l) * ∑ k : M, Θ l k * ga k) * (fa i * star (gd j)) :=
        (Finset.sum_mul _ _ _).symm

/-- Polar-factored pure-LoS equivalent channel: if `Θ = exp(j θ) • Θtilde` with
`fdᴴ * Θtilde * ga = α`, then `H = Hd + (α * exp(j θ)) • (fa * gdᴴ)`. -/
theorem mimoEquivalentChannel_pureLoS_polar {nR nT M : Type*} [Fintype M]
    (Hd : Matrix nR nT ℂ) (fa : nR → ℂ) (fd ga : M → ℂ) (gd : nT → ℂ)
    {Θ Θtilde : Matrix M M ℂ} {α θ : ℝ}
    (hΘ : Θ = Complex.exp (Complex.I * θ) • Θtilde)
    (hα : star fd ⬝ᵥ (Θtilde *ᵥ ga) = (α : ℂ)) :
    mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ (pureLoSForwardChannel gd ga) =
      Hd + ((α : ℂ) * Complex.exp (Complex.I * θ)) • Matrix.colOuterProduct fa gd := by
  rw [mimoEquivalentChannel_pureLoS, hΘ, Matrix.smul_mulVec, dotProduct_smul, hα, smul_eq_mul,
    mul_comm]

/-- Cauchy–Schwarz upper bound on the BD-RIS reflection gain: for every `Θ ∈ bdRisFeasibleSet M`,
`‖fdᴴ * Θ * ga‖ ≤ ‖fd‖₂ * ‖ga‖₂`. -/
theorem norm_dotProduct_mulVec_le_of_mem_bdRisFeasibleSet {M : Type*} [Fintype M] [DecidableEq M]
    (fd ga : M → ℂ) {Θ : Matrix M M ℂ} (hΘ : Θ ∈ bdRisFeasibleSet M) :
    ‖star fd ⬝ᵥ (Θ *ᵥ ga)‖ ≤ ‖WithLp.toLp 2 fd‖ * ‖WithLp.toLp 2 ga‖ :=
  Matrix.norm_dotProduct_mulVec_le_of_mem_unitaryGroup fd ga
    ⟨Θ, ((mem_bdRisFeasibleSet_iff_mem_unitaryGroup Θ).mp hΘ).2⟩

end PureLoSChannel

section ULASteering

/-- Half-wavelength uniform linear array (ULA) steering vector of length `M` at angle of
departure `φ`: `m ↦ (1 / √M) * exp(-j π sin(φ) m)`. -/
noncomputable def ulaSteeringVector (M : ℕ) (φ : ℝ) : Fin M → ℂ :=
  fun m ↦ ((1 / Real.sqrt M : ℝ) : ℂ) *
    Complex.exp (((-Real.pi * Real.sin φ * (m : ℕ) : ℝ) : ℂ) * Complex.I)

/-- Definitional expansion of `ulaSteeringVector`. -/
theorem ulaSteeringVector_def (M : ℕ) (φ : ℝ) :
    ulaSteeringVector M φ = fun m : Fin M ↦ ((1 / Real.sqrt M : ℝ) : ℂ) *
      Complex.exp (((-Real.pi * Real.sin φ * (m : ℕ) : ℝ) : ℂ) * Complex.I) := rfl

/-- Entrywise evaluation of `ulaSteeringVector`. -/
@[simp, grind =]
theorem ulaSteeringVector_apply (M : ℕ) (φ : ℝ) (m : Fin M) :
    ulaSteeringVector M φ m = ((1 / Real.sqrt M : ℝ) : ℂ) *
      Complex.exp (((-Real.pi * Real.sin φ * (m : ℕ) : ℝ) : ℂ) * Complex.I) := rfl

/-- Every entry of `ulaSteeringVector M φ` has modulus `1 / √M` for `0 < M`. -/
theorem norm_ulaSteeringVector_apply {M : ℕ} (hM : 0 < M) (φ : ℝ) (m : Fin M) :
    ‖ulaSteeringVector M φ m‖ = 1 / Real.sqrt M := by
  have hsqrt : 0 ≤ 1 / Real.sqrt M := by positivity
  rw [ulaSteeringVector_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The half-wavelength ULA steering vector has unit Euclidean norm (`‖f̄_d(φ)‖₂ = 1`) for
`0 < M`. -/
theorem norm_ulaSteeringVector {M : ℕ} (hM : 0 < M) (φ : ℝ) :
    ‖WithLp.toLp 2 (ulaSteeringVector M φ)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hterm : ∀ m : Fin M,
      ‖(WithLp.toLp 2 (ulaSteeringVector M φ)) m‖ ^ 2 = (M : ℝ)⁻¹ := fun m ↦ by
    change ‖ulaSteeringVector M φ m‖ ^ 2 = (M : ℝ)⁻¹
    rw [norm_ulaSteeringVector_apply hM φ, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')]

/-- For pure ULA LoS vectors `fd = βd • f̄_d(φ)` and `ga = βa • f̄_d(ψ)` (`0 < M`), the Hadamard
product $\ell_1$ norm `‖fd^* ⊙ ga‖₁` equals the Euclidean norm product `‖fd‖₂ * ‖ga‖₂`. -/
theorem sum_norm_mul_ulaSteeringVector {M : ℕ} (hM : 0 < M) (βd βa : ℂ) (φ ψ : ℝ) :
    (∑ m : Fin M,
      ‖star (((βd • ulaSteeringVector M φ) m)) * (βa • ulaSteeringVector M ψ) m‖) =
      ‖WithLp.toLp 2 (βd • ulaSteeringVector M φ)‖ *
        ‖WithLp.toLp 2 (βa • ulaSteeringVector M ψ)‖ := by
  have hfd_norm : ‖WithLp.toLp 2 (βd • ulaSteeringVector M φ)‖ = ‖βd‖ := by
    have hsmul : WithLp.toLp 2 (βd • ulaSteeringVector M φ) =
        βd • WithLp.toLp 2 (ulaSteeringVector M φ) := rfl
    rw [hsmul, norm_smul, norm_ulaSteeringVector hM φ, mul_one]
  have hga_norm : ‖WithLp.toLp 2 (βa • ulaSteeringVector M ψ)‖ = ‖βa‖ := by
    have hsmul : WithLp.toLp 2 (βa • ulaSteeringVector M ψ) =
        βa • WithLp.toLp 2 (ulaSteeringVector M ψ) := rfl
    rw [hsmul, norm_smul, norm_ulaSteeringVector hM ψ, mul_one]
  rw [hfd_norm, hga_norm]
  have hterm : ∀ m : Fin M,
      ‖star (((βd • ulaSteeringVector M φ) m)) * (βa • ulaSteeringVector M ψ) m‖ =
        (‖βd‖ * ‖βa‖) * (M : ℝ)⁻¹ := fun m ↦ by
    calc ‖star (((βd • ulaSteeringVector M φ) m)) * (βa • ulaSteeringVector M ψ) m‖
        = ‖βd‖ * ‖βa‖ * ((Real.sqrt M)⁻¹ * (Real.sqrt M)⁻¹) := by
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_star,
            norm_ulaSteeringVector_apply hM, one_div]
          ring
      _ = (‖βd‖ * ‖βa‖) * (M : ℝ)⁻¹ := by
          rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  calc (M : ℝ) * ((‖βd‖ * ‖βa‖) * (M : ℝ)⁻¹)
      = (‖βd‖ * ‖βa‖) * ((M : ℝ) * (M : ℝ)⁻¹) := by ring
    _ = ‖βd‖ * ‖βa‖ := by rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), mul_one]

end ULASteering

section AchievableRate

/-- MIMO receive covariance Gram matrix `I + σ⁻² H Rxx Hᴴ`. -/
noncomputable def mimoReceiveGram {nR nT : Type*} [Fintype nT] [DecidableEq nR]
    (σ : ℝ) (H : Matrix nR nT ℂ) (Rxx : Matrix nT nT ℂ) : Matrix nR nR ℂ :=
  (1 : Matrix nR nR ℂ) + ((1 / (σ ^ 2) : ℝ) : ℂ) • (H * Rxx * Hᴴ)

/-- Definitional expansion of `mimoReceiveGram`. -/
theorem mimoReceiveGram_def {nR nT : Type*} [Fintype nT] [DecidableEq nR]
    (σ : ℝ) (H : Matrix nR nT ℂ) (Rxx : Matrix nT nT ℂ) :
    mimoReceiveGram σ H Rxx = (1 : Matrix nR nR ℂ) + ((1 / (σ ^ 2) : ℝ) : ℂ) • (H * Rxx * Hᴴ) :=
  rfl

/-- For `0 < σ` and positive-semidefinite transmit covariance `Rxx`, `mimoReceiveGram σ H Rxx` is
strictly positive definite. -/
theorem mimoReceiveGram_posDef {nR nT : Type*} [Finite nR] [Fintype nT] [DecidableEq nR]
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix nR nT ℂ) {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    (mimoReceiveGram σ H Rxx).PosDef := by
  have h := hRxx.posDef_smul_one_add_smul_mul_conjTranspose (𝕜 := ℂ) (d := 1) (μ := 1 / σ ^ 2)
    zero_lt_one (by positivity) H
  convert h using 2
  simp [mimoReceiveGram_def]

/-- For `0 < σ` and positive-semidefinite `Rxx`, `(mimoReceiveGram σ H Rxx).det` is purely real
and strictly positive. -/
theorem mimoReceiveGram_det_re_pos {nR nT : Type*} [Fintype nR] [Fintype nT] [DecidableEq nR]
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix nR nT ℂ) {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    0 < (mimoReceiveGram σ H Rxx).det.re ∧
      (((mimoReceiveGram σ H Rxx).det.re : ℝ) : ℂ) = (mimoReceiveGram σ H Rxx).det := by
  have hpos := RCLike.pos_iff.mp (mimoReceiveGram_posDef hσ H hRxx).det_pos
  refine ⟨hpos.1, Complex.ext rfl ?_⟩
  simpa using hpos.2.symm

/-- Achievable MIMO transmission rate `log det(I + σ⁻² H Rxx Hᴴ)` (nats/s/Hz). -/
noncomputable def mimoAchievableRate {nR nT : Type*} [Fintype nR] [Fintype nT] [DecidableEq nR]
    (σ : ℝ) (H : Matrix nR nT ℂ) (Rxx : Matrix nT nT ℂ) : ℝ :=
  Real.log ((mimoReceiveGram σ H Rxx).det).re

/-- Definitional expansion of `mimoAchievableRate`. -/
theorem mimoAchievableRate_def {nR nT : Type*} [Fintype nR] [Fintype nT] [DecidableEq nR]
    (σ : ℝ) (H : Matrix nR nT ℂ) (Rxx : Matrix nT nT ℂ) :
    mimoAchievableRate σ H Rxx = Real.log ((mimoReceiveGram σ H Rxx).det).re := rfl

/-- Achievable rate is nonnegative for any `0 < σ` and positive-semidefinite transmit covariance
`Rxx`. -/
theorem mimoAchievableRate_nonneg {nR nT : Type*} [Fintype nR] [Fintype nT] [DecidableEq nR]
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix nR nT ℂ) {Rxx : Matrix nT nT ℂ} (hRxx : Rxx.PosSemidef) :
    0 ≤ mimoAchievableRate σ H Rxx := by
  rw [mimoAchievableRate_def]
  refine Real.log_nonneg ?_
  set G := mimoReceiveGram σ H Rxx
  have hG : G.PosDef := mimoReceiveGram_posDef hσ H hRxx
  have heig : ∀ i : nR, 1 ≤ hG.isHermitian.eigenvalues i := by
    intro i
    let v : nR → ℂ := (hG.isHermitian.eigenvectorBasis i).ofLp
    have hv_dot : star v ⬝ᵥ v = (1 : ℂ) := by
      have h1 : ⟪hG.isHermitian.eigenvectorBasis i, hG.isHermitian.eigenvectorBasis i⟫_ℂ = 1 := by
        simp
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    have hpsd : (H * Rxx * Hᴴ).PosSemidef := hRxx.mul_mul_conjTranspose_same H
    have hquad : 0 ≤ RCLike.re (star v ⬝ᵥ ((H * Rxx * Hᴴ) *ᵥ v)) :=
      hpsd.re_dotProduct_nonneg v
    have hGeq : G *ᵥ v = v + ((1 / σ ^ 2 : ℝ) : ℂ) • ((H * Rxx * Hᴴ) *ᵥ v) := by
      simp only [G, mimoReceiveGram_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [hG.isHermitian.eigenvalues_eq i]
    change 1 ≤ RCLike.re (star v ⬝ᵥ (G *ᵥ v))
    rw [hGeq, dotProduct_add, dotProduct_smul, smul_eq_mul, map_add, hv_dot, RCLike.one_re,
      RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    rw [← RCLike.re_eq_complex_re]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hquad)
  have hdet : G.det.re = ∏ i : nR, hG.isHermitian.eigenvalues i := by
    have hd := congrArg RCLike.re hG.isHermitian.det_eq_prod_eigenvalues
    rw [← RCLike.ofReal_prod, RCLike.ofReal_re] at hd
    exact hd
  rw [hdet]
  have hprod : ∀ s : Finset nR, (∀ i ∈ s, 1 ≤ hG.isHermitian.eigenvalues i) →
      1 ≤ ∏ i ∈ s, hG.isHermitian.eigenvalues i := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  exact hprod Finset.univ fun i _ ↦ heig i

end AchievableRate

section RicianAndDeployment

/-- Rician fading channel combining a rank-one LoS component and a Rayleigh NLoS component with
Rician factor `K ≥ 0`: `√(K / (1 + K)) • FLoS + √(1 / (1 + K)) • FNLoS`. -/
noncomputable def ricianChannel {m n : Type*} (K : ℝ) (FLoS FNLoS : Matrix m n ℂ) :
    Matrix m n ℂ :=
  ((Real.sqrt (K / (1 + K)) : ℝ) : ℂ) • FLoS + ((Real.sqrt (1 / (1 + K)) : ℝ) : ℂ) • FNLoS

/-- Definitional expansion of `ricianChannel`. -/
theorem ricianChannel_def {m n : Type*} (K : ℝ) (FLoS FNLoS : Matrix m n ℂ) :
    ricianChannel K FLoS FNLoS =
      ((Real.sqrt (K / (1 + K)) : ℝ) : ℂ) • FLoS +
        ((Real.sqrt (1 / (1 + K)) : ℝ) : ℂ) • FNLoS := rfl

/-- At Rician factor `K = 0`, the Rician channel reduces to the pure NLoS (Rayleigh) component. -/
@[simp]
theorem ricianChannel_zero {m n : Type*} (FLoS FNLoS : Matrix m n ℂ) :
    ricianChannel 0 FLoS FNLoS = FNLoS := by
  simp [ricianChannel]

/-- For `0 ≤ K`, the squared LoS and NLoS amplitude weights of `ricianChannel` sum to `1`. -/
theorem ricianChannel_power_conservation {K : ℝ} (hK : 0 ≤ K) :
    Real.sqrt (K / (1 + K)) ^ 2 + Real.sqrt (1 / (1 + K)) ^ 2 = 1 := by
  have h1K : 0 < 1 + K := by linarith
  rw [Real.sq_sqrt (div_nonneg hK h1K.le), Real.sq_sqrt (div_nonneg zero_le_one h1K.le),
    ← add_div, add_comm K 1, div_self h1K.ne']

/-- Log-distance path loss in dB: `PL(d) = PL0 - 10 β log₁₀(d)` (for `0 < d`). -/
noncomputable def logDistancePathLossDb (PL0 β d : ℝ) : ℝ :=
  PL0 - β * 10 * Real.logb 10 d

/-- Definitional expansion of `logDistancePathLossDb`. -/
theorem logDistancePathLossDb_def (PL0 β d : ℝ) :
    logDistancePathLossDb PL0 β d = PL0 - β * 10 * Real.logb 10 d := rfl

/-- Thermal noise power in dBm over bandwidth `B` (Hz) with noise figure `F` (dB):
`σ² = -174 + 10 log₁₀(B) + F`. -/
noncomputable def noisePowerDbm (B F : ℝ) : ℝ :=
  -174 + 10 * Real.logb 10 B + F

/-- Definitional expansion of `noisePowerDbm`. -/
theorem noisePowerDbm_def (B F : ℝ) :
    noisePowerDbm B F = -174 + 10 * Real.logb 10 B + F := rfl

/-- Transmitter 3D coordinates `(0, 0, 3)` m in the benchmark deployment geometry. -/
noncomputable def txDeploymentPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 3]

/-- Definitional expansion of `txDeploymentPos`. -/
theorem txDeploymentPos_def :
    txDeploymentPos = WithLp.toLp 2 (![0, 0, 3] : Fin 3 → ℝ) := rfl

/-- Receiver 3D coordinates `(200, 200, 1.5)` m in the benchmark deployment geometry. -/
noncomputable def rxDeploymentPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![200, 200, 3 / 2]

/-- Definitional expansion of `rxDeploymentPos`. -/
theorem rxDeploymentPos_def :
    rxDeploymentPos = WithLp.toLp 2 (![200, 200, 3 / 2] : Fin 3 → ℝ) := rfl

/-- BD-RIS 3D coordinates `(20, 20, 20)` m in the benchmark deployment geometry. -/
noncomputable def bdRisDeploymentPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![20, 20, 20]

/-- Definitional expansion of `bdRisDeploymentPos`. -/
theorem bdRisDeploymentPos_def :
    bdRisDeploymentPos = WithLp.toLp 2 (![20, 20, 20] : Fin 3 → ℝ) := rfl

/-- In the benchmark deployment geometry, both the Tx–RIS link and the RIS–Rx link are strictly
shorter than the direct Tx–Rx link. -/
theorem deployment_ris_closer_than_direct :
    dist txDeploymentPos bdRisDeploymentPos < dist txDeploymentPos rxDeploymentPos ∧
      dist bdRisDeploymentPos rxDeploymentPos < dist txDeploymentPos rxDeploymentPos := by
  have h1 : dist txDeploymentPos bdRisDeploymentPos ^ 2 = 1089 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [txDeploymentPos, bdRisDeploymentPos, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq]
    norm_num
  have h2 : dist bdRisDeploymentPos rxDeploymentPos ^ 2 = 260569 / 4 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [bdRisDeploymentPos, rxDeploymentPos, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq]
    norm_num
  have h3 : dist txDeploymentPos rxDeploymentPos ^ 2 = 320009 / 4 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [txDeploymentPos, rxDeploymentPos, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq]
    norm_num
  constructor
  · exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  · exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith)

/-- Non-degenerate `2 × 2` MIMO with `4`-element ULA BD-RIS witness verifying unit-norm ULA
steering vectors, feasible reciprocal BD-RIS scattering, pure-LoS rank-one channel reduction,
and nonnegative achievable rate. -/
theorem pureLoS_channel_witness :
    let fd := ulaSteeringVector 4 0
    let ga := ulaSteeringVector 4 (Real.pi / 6)
    let fa : Fin 2 → ℂ := ![1, Complex.I]
    let gd : Fin 2 → ℂ := ![1, 1]
    let Hd : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Θ : Matrix (Fin 4) (Fin 4) ℂ := 1
    Θ ∈ bdRisFeasibleSet (Fin 4) ∧
      ‖WithLp.toLp 2 fd‖ = 1 ∧
      ‖WithLp.toLp 2 ga‖ = 1 ∧
      mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
        (pureLoSForwardChannel gd ga) =
        Hd + (star fd ⬝ᵥ (Θ *ᵥ ga)) • Matrix.colOuterProduct fa gd ∧
      0 ≤ mimoAchievableRate 1
        (mimoEquivalentChannel Hd (pureLoSBackwardChannel fa fd) Θ
          (pureLoSForwardChannel gd ga))
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro fd ga fa gd Hd Θ
  exact ⟨one_mem_bdRisFeasibleSet (Fin 4),
    norm_ulaSteeringVector (by decide) 0,
    norm_ulaSteeringVector (by decide) (Real.pi / 6),
    mimoEquivalentChannel_pureLoS Hd fa fd ga gd Θ,
    mimoAchievableRate_nonneg zero_lt_one _ Matrix.PosSemidef.one⟩

end RicianAndDeployment

end Papers.arxiv_2504_07647
