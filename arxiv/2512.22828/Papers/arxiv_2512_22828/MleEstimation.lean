module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Ian P. Roberts, Wonjae Shin,
   "Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow
   Beamforming", arXiv:2512.22828 (v1), https://arxiv.org/abs/2512.22828v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22828.FftEstimation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Maximum Likelihood One-Shot Angle Estimation (`arXiv:2512.22828v1`, Subsection IV-B)

This module formalizes the concentrated maximum likelihood angle estimator (Eq. (20)) and its
single-satellite (`K = 1`) matched-filter reduction (Eq. (21)) from Subsection IV-B of Park,
Roberts, and Shin (`arXiv:2512.22828v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22828.mleProjection`, `Papers.arxiv_2512_22828.mleObjective`:
  Orthogonal projection matrix `P(Θ) = F(Θ) (F(Θ)^H F(Θ))⁻¹ F(Θ)^H` and concentrated ML
  objective `y^H P(Θ) y`.
- `Papers.arxiv_2512_22828.isHermitian_mleProjection`,
  `Papers.arxiv_2512_22828.mleProjection_mul_self`,
  `Papers.arxiv_2512_22828.mleObjective_ofReal`,
  `Papers.arxiv_2512_22828.mleObjective_eq_normSq_mulVec`,
  `Papers.arxiv_2512_22828.normSq_eq_mleObjective_add`: Hermitian idempotence, exact
  real-valuedness of the complex quadratic form `y^H P(Θ) y = (mleObjective p y θ : ℂ)`, and
  Pythagorean energy decomposition.
- `Papers.arxiv_2512_22828.mleObjective_noiseless_global_max`,
  `Papers.arxiv_2512_22828.mleObjective_noiseless_unique_up_to_perm`: Noiseless global optimality
  and identifiability up to permutation when `2 * K ≤ L`, `∀ k, s k ≠ 0`, and `2 α cos β < f_s`.
- `Papers.arxiv_2512_22828.mleObjective_single_eq`,
  `Papers.arxiv_2512_22828.mleObjective_single_le_iff`,
  `Papers.arxiv_2512_22828.single_matchedFilter_noiseless_eq_iff`: Single-satellite (`K = 1`)
  reduction to maximizing `|f(θ)^H y|` and exact noiseless peak uniqueness.

## Source correspondence

- Subsection IV-B, Eq. (20): `mleProjection`, `mleObjective`, `mleObjective_ofReal`,
  `mleObjective_noiseless_global_max`, `mleObjective_noiseless_unique_up_to_perm`.
- Subsection IV-B, Eq. (21): `mleObjective_single_eq`, `mleObjective_single_le_iff`,
  `single_matchedFilter_noiseless_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2512_22828

noncomputable section

/-- Orthogonal projection matrix `P(Θ) = F(Θ) (F(Θ)^H F(Θ))⁻¹ F(Θ)^H` onto `range F(Θ)`. -/
def mleProjection (p : SatelliteLink) {K : ℕ} (θ : Fin K → ℝ) : Matrix (Fin p.L) (Fin p.L) ℂ :=
  let F := dopplerSteerMatrix p p.L θ; F * (Fᴴ * F)⁻¹ * Fᴴ

/-- Definitional unfolding of `mleProjection`. -/
theorem mleProjection_def (p : SatelliteLink) {K : ℕ} (θ : Fin K → ℝ) :
    mleProjection p θ =
      dopplerSteerMatrix p p.L θ *
        ((dopplerSteerMatrix p p.L θ)ᴴ * dopplerSteerMatrix p p.L θ)⁻¹ *
        (dopplerSteerMatrix p p.L θ)ᴴ := rfl

/-- Concentrated maximum-likelihood objective `Re(y^H P(Θ) y)` for AOA vector `Θ`. -/
def mleObjective (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ) (θ : Fin K → ℝ) : ℝ :=
  Complex.re (star y ⬝ᵥ (mleProjection p θ *ᵥ y))

/-- Definitional unfolding of `mleObjective`. -/
theorem mleObjective_def (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ) (θ : Fin K → ℝ) :
    mleObjective p y θ = Complex.re (star y ⬝ᵥ (mleProjection p θ *ᵥ y)) := rfl

/-- The MLE projection matrix `mleProjection p θ` is Hermitian for every `θ : Fin K → ℝ`. -/
theorem isHermitian_mleProjection (p : SatelliteLink) {K : ℕ} (θ : Fin K → ℝ) :
    (mleProjection p θ).IsHermitian := by
  let F := dopplerSteerMatrix p p.L θ; let G := Fᴴ * F
  change (F * G⁻¹ * Fᴴ).IsHermitian; by_cases hG : IsUnit G.det
  · have hGh : Gᴴ = G := by simp [G, Matrix.conjTranspose_mul]
    have hGinv : (G⁻¹)ᴴ = G⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hGh]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hGinv, Matrix.mul_assoc]
  · rw [Matrix.nonsing_inv_apply_not_isUnit G hG, Matrix.mul_zero, Matrix.zero_mul]
    exact Matrix.isHermitian_zero

/-- The MLE projection matrix `mleProjection p θ` is idempotent (`P(Θ)² = P(Θ)`). -/
theorem mleProjection_mul_self (p : SatelliteLink) {K : ℕ} (θ : Fin K → ℝ) :
    mleProjection p θ * mleProjection p θ = mleProjection p θ := by
  let F := dopplerSteerMatrix p p.L θ; let G := Fᴴ * F
  change (F * G⁻¹ * Fᴴ) * (F * G⁻¹ * Fᴴ) = F * G⁻¹ * Fᴴ; by_cases hG : IsUnit G.det
  · calc (F * G⁻¹ * Fᴴ) * (F * G⁻¹ * Fᴴ)
        = F * (G⁻¹ * G) * G⁻¹ * Fᴴ := by simp only [G, Matrix.mul_assoc]
      _ = F * G⁻¹ * Fᴴ := by rw [Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
  · simp [Matrix.nonsing_inv_apply_not_isUnit G hG]

/-- Under Nyquist sampling `2 α cos β < f_s`, `mleProjection p θ` acts as the identity on
`range (dopplerSteerMatrix p p.L θ).mulVecLin` for `K ≤ p.L` and injective `θ` in `fov p.beta`. -/
theorem mleProjection_mulVec_of_mem_range (p : SatelliteLink) {K : ℕ} (hKL : K ≤ p.L)
    {θ : Fin K → ℝ} (hθ_fov : ∀ k, θ k ∈ fov p.beta) (hθ_inj : Function.Injective θ)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    {v : Fin p.L → ℂ} (hv : v ∈ LinearMap.range (dopplerSteerMatrix p p.L θ).mulVecLin) :
    mleProjection p θ *ᵥ v = v := by
  rcases hv with ⟨x, rfl⟩
  have hunit := isUnit_det_conjTranspose_mul_dopplerSteerMatrix p hKL hθ_fov hθ_inj hnyq
  let F := dopplerSteerMatrix p p.L θ
  change (F * (Fᴴ * F)⁻¹ * Fᴴ) *ᵥ (F *ᵥ x) = F *ᵥ x
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; congr 1
  rw [Matrix.mulVec_mulVec x Fᴴ F, Matrix.mulVec_mulVec x (Fᴴ * F)⁻¹ (Fᴴ * F),
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Exact real-valuedness of the complex quadratic form `y^H P(Θ) y`: its imaginary part vanishes
identically, so `star y ⬝ᵥ (mleProjection p θ *ᵥ y) = (mleObjective p y θ : ℂ)`. -/
theorem mleObjective_ofReal (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ) (θ : Fin K → ℝ) :
    star y ⬝ᵥ (mleProjection p θ *ᵥ y) = (mleObjective p y θ : ℂ) := by
  let P := mleProjection p θ
  have hPh : Pᴴ = P := isHermitian_mleProjection p θ
  have hP2 : P * P = P := mleProjection_mul_self p θ
  have hdot : star y ⬝ᵥ (P *ᵥ y) = star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
    calc star y ⬝ᵥ (P *ᵥ y) = star y ⬝ᵥ ((Pᴴ * P) *ᵥ y) := by rw [hPh, hP2]
      _ = star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have hsum : star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) =
      ((∑ ℓ : Fin p.L, ‖(P *ᵥ y) ℓ‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simpa [RCLike.star_def] using RCLike.conj_mul ((P *ᵥ y) ℓ)
  rw [mleObjective_def]
  change star y ⬝ᵥ (P *ᵥ y) = ((star y ⬝ᵥ (P *ᵥ y)).re : ℂ)
  rw [hdot, hsum, Complex.ofReal_re]

/-- The MLE objective `mleObjective p y θ` equals the squared Euclidean norm `‖P(Θ) y‖²`. -/
theorem mleObjective_eq_normSq_mulVec (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ)
    (θ : Fin K → ℝ) :
    mleObjective p y θ = ∑ ℓ : Fin p.L, ‖(mleProjection p θ *ᵥ y) ℓ‖ ^ 2 := by
  let P := mleProjection p θ
  have hPh : Pᴴ = P := isHermitian_mleProjection p θ
  have hP2 : P * P = P := mleProjection_mul_self p θ
  have hdot : star y ⬝ᵥ (P *ᵥ y) = star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
    calc star y ⬝ᵥ (P *ᵥ y) = star y ⬝ᵥ ((Pᴴ * P) *ᵥ y) := by rw [hPh, hP2]
      _ = star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  rw [mleObjective_def]; change (star y ⬝ᵥ (P *ᵥ y)).re = ∑ ℓ : Fin p.L, ‖(P *ᵥ y) ℓ‖ ^ 2
  rw [hdot, dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hmul : star ((P *ᵥ y) ℓ) * (P *ᵥ y) ℓ = (‖(P *ᵥ y) ℓ‖ : ℂ) ^ 2 := by
    simpa [RCLike.star_def] using RCLike.conj_mul ((P *ᵥ y) ℓ)
  rw [Pi.star_apply, hmul]; norm_cast

/-- Pythagorean energy identity `‖y‖² = mleObjective p y θ + ‖y - P(Θ) y‖²`. -/
theorem normSq_eq_mleObjective_add (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ)
    (θ : Fin K → ℝ) :
    ∑ ℓ : Fin p.L, ‖y ℓ‖ ^ 2 =
      mleObjective p y θ + ∑ ℓ : Fin p.L, ‖(y - mleProjection p θ *ᵥ y) ℓ‖ ^ 2 := by
  let P := mleProjection p θ
  have hPh : Pᴴ = P := isHermitian_mleProjection p θ
  have hP2 : P * P = P := mleProjection_mul_self p θ
  have horth : star (P *ᵥ y) ⬝ᵥ (y - P *ᵥ y) = 0 := by
    calc star (P *ᵥ y) ⬝ᵥ (y - P *ᵥ y) = star y ⬝ᵥ (P *ᵥ (y - P *ᵥ y)) := by
            rw [Matrix.star_mulVec, hPh, ← Matrix.dotProduct_mulVec]
      _ = 0 := by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP2, sub_self, dotProduct_zero]
  have hnorm : ∀ v : Fin p.L → ℂ, (∑ ℓ : Fin p.L, (‖v ℓ‖ ^ 2 : ℂ)) = star v ⬝ᵥ v := fun v ↦
    Finset.sum_congr rfl fun ℓ _ ↦ (by simpa [RCLike.star_def] using (RCLike.conj_mul (v ℓ)).symm)
  have hsum : ∑ ℓ : Fin p.L, (‖y ℓ‖ ^ 2 : ℂ) =
      ∑ ℓ : Fin p.L, (‖(P *ᵥ y) ℓ‖ ^ 2 : ℂ) + ∑ ℓ : Fin p.L, (‖(y - P *ᵥ y) ℓ‖ ^ 2 : ℂ) := by
    rw [hnorm y, hnorm (P *ᵥ y), hnorm (y - P *ᵥ y)]
    have hy_split : y = P *ᵥ y + (y - P *ᵥ y) := (add_sub_cancel _ _).symm
    have horth' : star (y - P *ᵥ y) ⬝ᵥ (P *ᵥ y) = 0 := by
      have hconj : star (star (P *ᵥ y) ⬝ᵥ (y - P *ᵥ y)) = star (y - P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
        simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
      rw [← hconj, horth, star_zero]
    calc star y ⬝ᵥ y
        = (star (P *ᵥ y) + star (y - P *ᵥ y)) ⬝ᵥ (P *ᵥ y + (y - P *ᵥ y)) := by
            conv_lhs => rw [hy_split]
            rw [star_add]
      _ = star (P *ᵥ y) ⬝ᵥ (P *ᵥ y) + star (y - P *ᵥ y) ⬝ᵥ (y - P *ᵥ y) := by
            simp only [add_dotProduct, dotProduct_add, horth, horth', add_zero, zero_add]
  have hreal := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hreal
  rw [mleObjective_eq_normSq_mulVec]; exact hreal

/-- Nonnegativity of the concentrated MLE objective `0 ≤ mleObjective p y θ`. -/
theorem mleObjective_nonneg (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ) (θ : Fin K → ℝ) :
    0 ≤ mleObjective p y θ := by
  rw [mleObjective_eq_normSq_mulVec]; exact Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _

/-- Upper bound `mleObjective p y θ ≤ ∑ ℓ, ‖y ℓ‖²` on the concentrated MLE objective. -/
theorem mleObjective_le_normSq (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ) (θ : Fin K → ℝ) :
    mleObjective p y θ ≤ ∑ ℓ : Fin p.L, ‖y ℓ‖ ^ 2 := by
  have hpy := normSq_eq_mleObjective_add p y θ
  linarith [Finset.sum_nonneg (fun ℓ (_ : ℓ ∈ Finset.univ) ↦
    sq_nonneg ‖(y - mleProjection p θ *ᵥ y) ℓ‖)]

/-- Characterization of achieving the energy bound `mleObjective p y θ = ∑ ℓ, ‖y ℓ‖²`. -/
theorem mleObjective_eq_normSq_iff (p : SatelliteLink) {K : ℕ} (y : Fin p.L → ℂ) (θ : Fin K → ℝ) :
    mleObjective p y θ = ∑ ℓ : Fin p.L, ‖y ℓ‖ ^ 2 ↔ mleProjection p θ *ᵥ y = y := by
  have hpy := normSq_eq_mleObjective_add p y θ
  refine ⟨fun heq ↦ ?_, fun hmul ↦ ?_⟩
  · have hzero : ∑ ℓ : Fin p.L, ‖(y - mleProjection p θ *ᵥ y) ℓ‖ ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ sq_nonneg _)] at hzero; ext ℓ
    exact (sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero ℓ (Finset.mem_univ ℓ))))).symm
  · rw [hmul, sub_self] at hpy; simp at hpy; exact hpy.symm

/-- Global optimality of `θ_true` for the concentrated MLE objective in the noiseless regime. -/
theorem mleObjective_noiseless_global_max (p : SatelliteLink) {K : ℕ} (hKL : K ≤ p.L)
    {θ_true : Fin K → ℝ} (hθ_fov : ∀ k, θ_true k ∈ fov p.beta)
    (hθ_inj : Function.Injective θ_true) (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    (s : Fin K → ℂ) {y : Fin p.L → ℂ} (hy : y = (dopplerSteerMatrix p p.L θ_true).mulVec s) :
    mleObjective p y θ_true = ∑ ℓ : Fin p.L, ‖y ℓ‖ ^ 2 ∧
      ∀ θ' : Fin K → ℝ, mleObjective p y θ' ≤ mleObjective p y θ_true := by
  have hmax : mleObjective p y θ_true = ∑ ℓ : Fin p.L, ‖y ℓ‖ ^ 2 :=
    (mleObjective_eq_normSq_iff p y θ_true).mpr
      (mleProjection_mulVec_of_mem_range p hKL hθ_fov hθ_inj hnyq ⟨s, hy.symm⟩)
  exact ⟨hmax, fun θ' ↦ hmax ▸ mleObjective_le_normSq p y θ'⟩

private lemma powerVandermonde_reindex_union {L K N_u : ℕ}
    (z_sub : Fin K → ℂ) (z_all : Fin N_u → ℂ) (hz_all_inj : Function.Injective z_all)
    (hmem : ∀ k : Fin K, ∃ i : Fin N_u, z_all i = z_sub k) (x : Fin K → ℂ) :
    (Matrix.powerVandermonde L z_all).mulVec
        (fun i ↦ ∑ k : Fin K, if z_all i = z_sub k then x k else 0) =
      (Matrix.powerVandermonde L z_sub).mulVec x := by
  ext ℓ; simp only [Matrix.mulVec, dotProduct, Matrix.powerVandermonde_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨ik, hik⟩ := hmem k
  have hiff : ∀ i : Fin N_u, z_all i = z_sub k ↔ i = ik := fun i ↦ by rw [← hik, hz_all_inj.eq_iff]
  simp_rw [hiff]; simp [hik]

/-- Identifiability of the concentrated MLE up to permutation when `2 * K ≤ p.L`, `∀ k, s k ≠ 0`,
and `2 α cos β < f_s`. -/
theorem mleObjective_noiseless_unique_up_to_perm (p : SatelliteLink) {K : ℕ}
    (h2K : 2 * K ≤ p.L) {θ_true θ_hat : Fin K → ℝ}
    (hθ_true_fov : ∀ k, θ_true k ∈ fov p.beta) (hθ_true_inj : Function.Injective θ_true)
    (hθ_hat_fov : ∀ k, θ_hat k ∈ fov p.beta)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s)
    {s : Fin K → ℂ} (hs : ∀ k, s k ≠ 0) {y : Fin p.L → ℂ}
    (hy : y = (dopplerSteerMatrix p p.L θ_true).mulVec s)
    (hmax : mleObjective p y θ_hat = ∑ ℓ : Fin p.L, ‖y ℓ‖ ^ 2) :
    ∃ σ : Equiv.Perm (Fin K), θ_hat = θ_true ∘ σ := by
  classical
  have hproj : mleProjection p θ_hat *ᵥ y = y := (mleObjective_eq_normSq_iff p y θ_hat).mp hmax
  let F_hat := dopplerSteerMatrix p p.L θ_hat
  let c : Fin K → ℂ := ((F_hatᴴ * F_hat)⁻¹ * F_hatᴴ) *ᵥ y
  have hy_hat : y = F_hat *ᵥ c := calc
    y = mleProjection p θ_hat *ᵥ y := hproj.symm
    _ = (F_hat * ((F_hatᴴ * F_hat)⁻¹ * F_hatᴴ)) *ᵥ y := by rw [mleProjection_def, Matrix.mul_assoc]
    _ = F_hat *ᵥ c := (Matrix.mulVec_mulVec y F_hat _).symm
  let z_true : Fin K → ℂ := fun k ↦ dopplerNode p (θ_true k)
  let z_hat : Fin K → ℂ := fun k ↦ dopplerNode p (θ_hat k)
  have hz_true_inj : Function.Injective z_true :=
    dopplerNode_comp_injective p hθ_true_fov hθ_true_inj hnyq
  let S : Finset ℂ := Finset.univ.image z_true ∪ Finset.univ.image z_hat
  have hS_card : S.card ≤ p.L := by
    have h1 := Finset.card_union_le (Finset.univ.image z_true) (Finset.univ.image z_hat)
    have h2 : (Finset.univ.image z_true).card ≤ K := by
      simpa using (Finset.card_image_le : (Finset.univ.image z_true).card ≤ _)
    have h3 : (Finset.univ.image z_hat).card ≤ K := by
      simpa using (Finset.card_image_le : (Finset.univ.image z_hat).card ≤ _)
    change (Finset.univ.image z_true ∪ Finset.univ.image z_hat).card ≤ p.L; omega
  let N_u : ℕ := S.card
  let e : Fin N_u ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let z_all : Fin N_u → ℂ := fun i ↦ (e i).1
  have hz_all_inj : Function.Injective z_all := Subtype.val_injective.comp e.injective
  have hmem_true : ∀ k : Fin K, ∃ i : Fin N_u, z_all i = z_true k := fun k ↦
    ⟨e.symm ⟨z_true k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hmem_hat : ∀ k : Fin K, ∃ i : Fin N_u, z_all i = z_hat k := fun k ↦
    ⟨e.symm ⟨z_hat k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩
  let s_all : Fin N_u → ℂ := fun i ↦ ∑ k : Fin K, if z_all i = z_true k then s k else 0
  let c_all : Fin N_u → ℂ := fun i ↦ ∑ k : Fin K, if z_all i = z_hat k then c k else 0
  have hvec_eq : (Matrix.powerVandermonde p.L z_all).mulVec s_all =
      (Matrix.powerVandermonde p.L z_all).mulVec c_all := by
    rw [powerVandermonde_reindex_union z_true z_all hz_all_inj hmem_true s,
      powerVandermonde_reindex_union z_hat z_all hz_all_inj hmem_hat c]; exact hy.symm.trans hy_hat
  have hsc_all : s_all = c_all :=
    Matrix.mulVec_powerVandermonde_injective hS_card hz_all_inj hvec_eq
  have hexists_match : ∀ k : Fin K, ∃ j : Fin K, θ_true k = θ_hat j := by
    intro k; obtain ⟨ik, hik⟩ := hmem_true k
    have hs_ik : s_all ik = s k := by
      dsimp only [s_all]; rw [hik]; simp_rw [hz_true_inj.eq_iff]; simp
    have hc_ik_ne : c_all ik ≠ 0 := by rw [← congr_fun hsc_all ik, hs_ik]; exact hs k
    have hex_j : ∃ j : Fin K, z_all ik = z_hat j := by
      by_contra hno; push Not at hno; exact hc_ik_ne (Finset.sum_eq_zero fun j _ ↦ by simp [hno j])
    rcases hex_j with ⟨j, hj⟩
    exact ⟨j, dopplerNode_injOn_fov p hnyq (hθ_true_fov k) (hθ_hat_fov j) (hik.symm.trans hj)⟩
  choose f hf using hexists_match
  have hf_inj : Function.Injective f := fun k₁ k₂ hfk ↦ hθ_true_inj (by rw [hf k₁, hf k₂, hfk])
  let τ : Equiv.Perm (Fin K) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨τ.symm, ?_⟩; ext j; have hτ_symm : f (τ.symm j) = j := τ.apply_symm_apply j
  change θ_hat j = θ_true (τ.symm j); rw [hf (τ.symm j), hτ_symm]

/-- Single-satellite (`K = 1`) simplification `mleObjective p y ![θ] = ‖f(θ)^H y‖² / L`. -/
theorem mleObjective_single_eq (p : SatelliteLink) (y : Fin p.L → ℂ) (θ : ℝ) :
    mleObjective p y ![θ] = ‖star (dopplerSteerVec p p.L θ) ⬝ᵥ y‖ ^ 2 / (p.L : ℝ) := by
  let z : Fin 1 → ℂ := fun _ ↦ dopplerNode p θ
  have hz0 : ‖z 0‖ = 1 := norm_dopplerNode p θ
  have hinv := Matrix.inv_conjTranspose_mul_powerVandermonde_one_unit p.L_pos hz0
  let F := dopplerSteerMatrix p p.L ![θ]
  have hF : F = Matrix.powerVandermonde p.L z := by ext ℓ k; fin_cases k; rfl
  have hinvF : (Fᴴ * F)⁻¹ = ((p.L : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := hF ▸ hinv
  let u : Fin 1 → ℂ := Fᴴ *ᵥ y
  have hu0 : u 0 = star (dopplerSteerVec p p.L θ) ⬝ᵥ y := by
    simp [u, F, Matrix.mulVec, dotProduct, dopplerSteerMatrix_apply, dopplerSteerVec_def]
  have hu_eq : star y ᵥ* F = star u := by
    simpa [u, Matrix.conjTranspose_conjTranspose] using (Matrix.star_mulVec Fᴴ y).symm
  have hproj : star y ⬝ᵥ (mleProjection p ![θ] *ᵥ y) = ((p.L : ℂ)⁻¹) * (star (u 0) * u 0) :=
    calc star y ⬝ᵥ (mleProjection p ![θ] *ᵥ y)
        = star y ⬝ᵥ (F *ᵥ ((Fᴴ * F)⁻¹ *ᵥ u)) := by
            rw [mleProjection_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star y ᵥ* F) ⬝ᵥ ((((p.L : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u) := by
            rw [hinvF, ← Matrix.dotProduct_mulVec]
      _ = ((p.L : ℂ)⁻¹) * (star (u 0) * u 0) := by
            rw [hu_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
            simp [dotProduct]
  have hmul_norm : star (u 0) * u 0 = (‖u 0‖ : ℂ) ^ 2 := by
    simpa [RCLike.star_def] using RCLike.conj_mul (u 0)
  rw [mleObjective_def, hproj, hmul_norm, hu0]
  have hcast : (((p.L : ℂ)⁻¹) * ((‖star (dopplerSteerVec p p.L θ) ⬝ᵥ y‖ : ℂ) ^ 2)) =
      (((‖star (dopplerSteerVec p p.L θ) ⬝ᵥ y‖ ^ 2 / (p.L : ℝ) : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Equivalence between maximizing `mleObjective p y ![θ]` and maximizing `‖f(θ)^H y‖`. -/
theorem mleObjective_single_le_iff (p : SatelliteLink) (y : Fin p.L → ℂ) (θ₁ θ₂ : ℝ) :
    mleObjective p y ![θ₁] ≤ mleObjective p y ![θ₂] ↔
      ‖star (dopplerSteerVec p p.L θ₁) ⬝ᵥ y‖ ≤ ‖star (dopplerSteerVec p p.L θ₂) ⬝ᵥ y‖ := by
  rw [mleObjective_single_eq, mleObjective_single_eq,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr p.L_pos)]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Exact single-satellite (`K = 1`) matched-filter peak identification in the noiseless regime. -/
theorem single_matchedFilter_noiseless_eq_iff (p : SatelliteLink) (hL : 2 ≤ p.L)
    {θ_true θ : ℝ} (hθ_true : θ_true ∈ fov p.beta) (hθ : θ ∈ fov p.beta)
    (hnyq : 2 * dopplerCoeff p * Real.cos p.beta < p.f_s) {s₀ : ℂ} (hs₀ : s₀ ≠ 0)
    {y : Fin p.L → ℂ} (hy : y = (dopplerSteerMatrix p p.L ![θ_true]).mulVec ![s₀]) :
    ‖star (dopplerSteerVec p p.L θ) ⬝ᵥ y‖ = (p.L : ℝ) * ‖s₀‖ ↔ θ = θ_true := by
  let w : ℂ := star (dopplerNode p θ) * dopplerNode p θ_true
  have hw_norm : ‖w‖ = 1 := by rw [norm_mul, norm_star, norm_dopplerNode, norm_dopplerNode, one_mul]
  have hdot : star (dopplerSteerVec p p.L θ) ⬝ᵥ y = s₀ * ∑ ℓ : Fin p.L, w ^ (ℓ : ℕ) := by
    rw [hy, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [Pi.star_apply, dopplerSteerVec_def, Matrix.vandermondeVec_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, dopplerSteerMatrix_apply, w, star_pow,
      mul_pow]; ring
  rw [hdot, norm_mul, mul_comm (p.L : ℝ) ‖s₀‖,
    mul_left_cancel_iff_of_pos (norm_pos_iff.mpr hs₀), norm_geom_sum_eq_iff_eq_one hL hw_norm]
  refine ⟨fun hw1 ↦ ?_, fun hθ_eq ↦ ?_⟩
  · have hmul : dopplerNode p θ * star (dopplerNode p θ) = 1 := by
      have h : dopplerNode p θ * star (dopplerNode p θ) = (‖dopplerNode p θ‖ : ℂ) ^ 2 := by
        rw [mul_comm]; simpa [RCLike.star_def] using RCLike.conj_mul (dopplerNode p θ)
      rw [h, norm_dopplerNode, Complex.ofReal_one, one_pow]
    have hnode : dopplerNode p θ_true = dopplerNode p θ := by
      have h1 : dopplerNode p θ * (star (dopplerNode p θ) * dopplerNode p θ_true) =
          dopplerNode p θ := by change dopplerNode p θ * w = dopplerNode p θ; rw [hw1, mul_one]
      rw [← one_mul (dopplerNode p θ_true), ← hmul, mul_assoc, h1]
    exact (dopplerNode_injOn_fov p hnyq hθ_true hθ hnode).symm
  · subst hθ_eq; dsimp only [w]
    have hmul : star (dopplerNode p θ) * dopplerNode p θ = (‖dopplerNode p θ‖ : ℂ) ^ 2 := by
      simpa [RCLike.star_def] using RCLike.conj_mul (dopplerNode p θ)
    rw [hmul, norm_dopplerNode, Complex.ofReal_one, one_pow]

end

end Papers.arxiv_2512_22828

end
