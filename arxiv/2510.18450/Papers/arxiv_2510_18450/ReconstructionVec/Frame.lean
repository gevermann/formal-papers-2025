module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.Defs

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Special Orthogonal Normalization, Block Isometry, and Linearly Independent Spherical Frames

This module implements the rotational normalization and spherical frame construction for the
vector-field MLRT reconstruction algorithm on `Spacetime n` (`n ≥ 3`):

- Block spacetime isometry `spacetimeBlockIso` (`M = diag(1, R)`).
- Special orthogonal rotation `vecRecRotation` (`R ∈ SO(n)`) mapping `ζ'/|ζ'|` to `e₁` and `ω`
  into `span {e₀, e₁}` with positive `e₀`-coordinate `b₀ > 0`.
- Unit-direction frames `vecRecFrame3` (`n = 3`), `vecRecFrameN` (`n ≥ 4`), and unified
  small-angle frame `vecRecFrame`, together with spherical-neighborhood closeness, orthogonality
  `(M ζ) ⊥ (1, w_i)`, and `LinearIndependent ℝ (fun i ↦ lightDir 1 (w i))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open Set
open scoped InnerProductSpace Matrix

section BlockIsometryAndRotation

/-- Block spacetime isometry `diag(1, R)` built from a spatial isometry `R`. -/
def spacetimeBlockIso {n : ℕ} (R : SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n) :
    Spacetime n ≃ₗᵢ[ℝ] Spacetime n where
  toFun η := lightDir (η 0) (R (spatialPart η))
  invFun η := lightDir (η 0) (R.symm (spatialPart η))
  map_add' η₁ η₂ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [lightDir_apply_zero, PiLp.add_apply, PiLp.add_apply, lightDir_apply_zero,
        lightDir_apply_zero]
    · intro j
      have hsp : spatialPart (η₁ + η₂) = spatialPart η₁ + spatialPart η₂ := by
        ext k; simp [spatialPart_apply, PiLp.add_apply]
      simp only [PiLp.add_apply, lightDir_apply_succ, hsp, map_add]
  map_smul' r η := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [lightDir_apply_zero, PiLp.smul_apply, PiLp.smul_apply, lightDir_apply_zero,
        smul_eq_mul, smul_eq_mul, RingHom.id_apply]
    · intro j
      have hsp : spatialPart (r • η) = r • spatialPart η := by
        ext k; simp [spatialPart_apply, PiLp.smul_apply]
      simp only [PiLp.smul_apply, lightDir_apply_succ, hsp, map_smul]
      rfl
  left_inv η := by
    dsimp only
    have h0 : (lightDir (η 0) (R (spatialPart η))) 0 = η 0 := lightDir_apply_zero _ _
    have hsp : spatialPart (lightDir (η 0) (R (spatialPart η))) = R (spatialPart η) :=
      spatialPart_lightDir _ _
    rw [h0, hsp, R.symm_apply_apply]
    exact (spacetime_eq_lightDir η).symm
  right_inv η := by
    dsimp only
    have h0 : (lightDir (η 0) (R.symm (spatialPart η))) 0 = η 0 := lightDir_apply_zero _ _
    have hsp : spatialPart (lightDir (η 0) (R.symm (spatialPart η))) = R.symm (spatialPart η) :=
      spatialPart_lightDir _ _
    rw [h0, hsp, R.apply_symm_apply]
    exact (spacetime_eq_lightDir η).symm
  norm_map' η := by
    change ‖lightDir (η 0) (R (spatialPart η))‖ = ‖η‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_spacetime, norm_sq_spacetime,
      lightDir_apply_zero, spatialPart_lightDir, R.norm_map]

@[simp]
theorem spacetimeBlockIso_apply {n : ℕ} (R : SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n) (η : Spacetime n) :
    spacetimeBlockIso R η = lightDir (η 0) (R (spatialPart η)) := by rfl

@[simp]
theorem spacetimeBlockIso_symm {n : ℕ} (R : SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n) :
    (spacetimeBlockIso R).symm = spacetimeBlockIso R.symm := by
  ext η i; rfl

theorem spacetimeBlockIso_lightDir {n : ℕ} (R : SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n)
    (c : ℝ) (ω : SpaceVec n) :
    spacetimeBlockIso R (lightDir c ω) = lightDir c (R ω) := by
  rw [spacetimeBlockIso_apply, lightDir_apply_zero, spatialPart_lightDir]

private noncomputable def flipCoord2 {n : ℕ} (_hn : 3 ≤ n) : SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 2 then -(x i) else x i)
  invFun x := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 2 then -(x i) else x i)
  map_add' x y := by
    ext i; by_cases hi : i.1 = 2 <;> simp [hi]; ring
  map_smul' r x := by
    ext i; by_cases hi : i.1 = 2 <;> simp [hi]
  left_inv x := by
    ext i; by_cases hi : i.1 = 2 <;> simp [hi]
  right_inv x := by
    ext i; by_cases hi : i.1 = 2 <;> simp [hi]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 = 2 <;> simp [hi]

private lemma flipCoord2_single_of_ne {n : ℕ} (hn : 3 ≤ n) {k : Fin n} (hk : k.1 ≠ 2) :
    flipCoord2 hn (EuclideanSpace.single k (1 : ℝ)) = EuclideanSpace.single k (1 : ℝ) := by
  ext i
  change (if i.1 = 2 then -(EuclideanSpace.single k (1 : ℝ) i) else
    EuclideanSpace.single k (1 : ℝ) i) = EuclideanSpace.single k (1 : ℝ) i
  by_cases hi : i.1 = 2
  · have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
    simp [hi, hne]
  · simp [hi]

private lemma det_flipCoord2 {n : ℕ} (hn : 3 ≤ n) :
    LinearMap.det (flipCoord2 hn).toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (flipCoord2 hn).toLinearMap =
      Matrix.diagonal (fun i : Fin n ↦ if i.1 = 2 then (-1 : ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    by_cases hij : i = j <;> by_cases hi : i.1 = 2 <;> simp [b, flipCoord2, hij, hi]
  rw [hmat, Matrix.det_diagonal]
  let i₂ : Fin n := ⟨2, by omega⟩
  rw [Finset.prod_eq_single i₂]
  · simp [i₂]
  · intro i _ hi2
    have hv : i.1 ≠ 2 := fun h ↦ hi2 (Fin.ext h)
    simp [hv]
  · intro hi; exact absurd (Finset.mem_univ i₂) hi

private lemma det_linearIsometryEquiv_sq {n : ℕ} (R : SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n) :
    (LinearMap.det R.toLinearMap) ^ 2 = 1 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis R.toLinearMap
  have hmem := R.toMatrix_mem_unitaryGroup b b
  rw [Matrix.mem_unitaryGroup_iff'] at hmem
  have hct : Mᴴ = Mᵀ := rfl
  change Mᴴ * M = 1 at hmem
  have hdet := congrArg Matrix.det hmem
  rw [Matrix.det_mul, Matrix.det_one, hct, Matrix.det_transpose, ← pow_two] at hdet
  rwa [← LinearMap.det_toMatrix b.toBasis R.toLinearMap]

private noncomputable def vecRecB₁ {n : ℕ} (ζ : Spacetime n) : ℝ :=
  -(ζ 0) / ‖spatialPart ζ‖

private noncomputable def vecRecB₀ {n : ℕ} (ζ : Spacetime n) : ℝ :=
  Real.sqrt (1 - vecRecB₁ ζ ^ 2)

private noncomputable def vecRecE₀ {n : ℕ} (ζ : Spacetime n) (ω : SpaceVec n) : SpaceVec n :=
  (vecRecB₀ ζ)⁻¹ • (ω - vecRecB₁ ζ • (‖spatialPart ζ‖⁻¹ • spatialPart ζ))

private noncomputable def vecRecPair {n : ℕ} (ζ : Spacetime n) (ω : SpaceVec n) :
    Fin n → SpaceVec n :=
  fun i ↦ if i.1 = 0 then vecRecE₀ ζ ω
    else if i.1 = 1 then ‖spatialPart ζ‖⁻¹ • spatialPart ζ else 0

private lemma vecRec_orth_vectors {n : ℕ} {ζ : Spacetime n} {ω : SpaceVec n}
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    0 < ‖spatialPart ζ‖ ∧ ‖‖spatialPart ζ‖⁻¹ • spatialPart ζ‖ = 1 ∧
      0 < vecRecB₀ ζ ∧ vecRecB₀ ζ ^ 2 + vecRecB₁ ζ ^ 2 = 1 ∧
      ‖vecRecE₀ ζ ω‖ = 1 ∧ ⟪vecRecE₀ ζ ω, ‖spatialPart ζ‖⁻¹ • spatialPart ζ⟫_ℝ = 0 ∧
      ω = vecRecB₀ ζ • vecRecE₀ ζ ω + vecRecB₁ ζ • (‖spatialPart ζ‖⁻¹ • spatialPart ζ) := by
  have hz_pos : 0 < ‖spatialPart ζ‖ := lt_of_le_of_lt (abs_nonneg _) hstrict
  have he₁_norm : ‖‖spatialPart ζ‖⁻¹ • spatialPart ζ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
  have hb₁_sq : vecRecB₁ ζ ^ 2 < 1 := by
    dsimp only [vecRecB₁]
    rw [div_pow, div_lt_one (pow_pos hz_pos 2), neg_sq, ← sq_abs (ζ 0)]
    exact sq_lt_sq' (by linarith [abs_nonneg (ζ 0)]) hstrict
  have hb₀_pos : 0 < vecRecB₀ ζ := Real.sqrt_pos.mpr (by linarith)
  have hb_sum : vecRecB₀ ζ ^ 2 + vecRecB₁ ζ ^ 2 = 1 := by
    dsimp only [vecRecB₀]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hωz : ⟪ω, spatialPart ζ⟫_ℝ = -(ζ 0) := by
    rw [real_inner_comm, inner_lightDir_eq_spatial] at horth
    linarith
  have hωe₁ : ⟪ω, ‖spatialPart ζ‖⁻¹ • spatialPart ζ⟫_ℝ = vecRecB₁ ζ := by
    dsimp only [vecRecB₁]
    rw [inner_smul_right, hωz, div_eq_mul_inv, mul_comm]
  have hv_sq : ‖ω - vecRecB₁ ζ • (‖spatialPart ζ‖⁻¹ • spatialPart ζ)‖ ^ 2 = vecRecB₀ ζ ^ 2 := by
    rw [norm_sub_sq_real, hω, one_pow, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs,
      inner_smul_right, hωe₁]
    linarith [hb_sum]
  have hv_norm : ‖ω - vecRecB₁ ζ • (‖spatialPart ζ‖⁻¹ • spatialPart ζ)‖ = vecRecB₀ ζ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hv_sq, Real.sqrt_sq hb₀_pos.le]
  have he₀_norm : ‖vecRecE₀ ζ ω‖ = 1 := by
    dsimp only [vecRecE₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb₀_pos), hv_norm,
      inv_mul_cancel₀ hb₀_pos.ne']
  have he₀e₁ : ⟪vecRecE₀ ζ ω, ‖spatialPart ζ‖⁻¹ • spatialPart ζ⟫_ℝ = 0 := by
    dsimp only [vecRecE₀]
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one, hωe₁,
      sub_self, mul_zero]
  have hω_eq :
      ω = vecRecB₀ ζ • vecRecE₀ ζ ω + vecRecB₁ ζ • (‖spatialPart ζ‖⁻¹ • spatialPart ζ) := by
    dsimp only [vecRecE₀]
    rw [smul_smul, mul_inv_cancel₀ hb₀_pos.ne', one_smul]
    abel
  exact ⟨hz_pos, he₁_norm, hb₀_pos, hb_sum, he₀_norm, he₀e₁, hω_eq⟩

theorem vecRec_coeffs_pos_and_sq_sum {n : ℕ} {ζ : Spacetime n}
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) :
    let b₁ := -(ζ 0) / ‖spatialPart ζ‖
    let b₀ := Real.sqrt (1 - b₁ ^ 2)
    0 < b₀ ∧ b₀ ^ 2 + b₁ ^ 2 = 1 := by
  intro b₁ b₀
  have hz_pos : 0 < ‖spatialPart ζ‖ := lt_of_le_of_lt (abs_nonneg _) hstrict
  have hb₁_sq : b₁ ^ 2 < 1 := by
    dsimp only [b₁]
    rw [div_pow, div_lt_one (pow_pos hz_pos 2), neg_sq, ← sq_abs (ζ 0)]
    exact sq_lt_sq' (by linarith [abs_nonneg (ζ 0)]) hstrict
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  dsimp only [b₀]
  rw [Real.sq_sqrt (by linarith)]
  ring

private lemma vecRec_orthonormal_pair {n : ℕ} (hn : 3 ≤ n) {ζ : Spacetime n} {ω : SpaceVec n}
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    let s : Set (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    Orthonormal ℝ (s.domRestrict (vecRecPair ζ ω)) := by
  intro s
  rcases vecRec_orth_vectors hstrict hω horth with ⟨_, he₁, _, _, he₀, he₀e₁, _⟩
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  dsimp only [Set.domRestrict_apply, vecRecPair]
  by_cases hij : i = j
  · subst hij
    rcases hi with rfl | rfl
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq, he₀, one_pow]
    · simp only [one_ne_zero, ↓reduceIte, real_inner_self_eq_norm_sq, he₁, one_pow]
  · have hij' : (⟨i, hi⟩ : ↥s) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
    simp only [hij', ↓reduceIte]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · simp only [↓reduceIte, one_ne_zero]
      exact he₀e₁
    · simp only [one_ne_zero, ↓reduceIte]
      rw [real_inner_comm]
      exact he₀e₁
    · exact absurd rfl hij

private noncomputable def vecRecOrthoBasisRaw {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n)
    (ω : SpaceVec n) (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1)
    (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) : OrthonormalBasis (Fin n) ℝ (SpaceVec n) :=
  ((vecRec_orthonormal_pair hn hstrict hω horth).exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace_fin.trans (Fintype.card_fin n).symm)).choose

private lemma vecRecOrthoBasisRaw_zero {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n) (ω : SpaceVec n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    vecRecOrthoBasisRaw hn ζ ω hstrict hω horth ⟨0, by omega⟩ = vecRecE₀ ζ ω :=
  ((vecRec_orthonormal_pair hn hstrict hω horth).exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace_fin.trans (Fintype.card_fin n).symm)).choose_spec
    ⟨0, by omega⟩ (Set.mem_insert _ _)

private lemma vecRecOrthoBasisRaw_one {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n) (ω : SpaceVec n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    vecRecOrthoBasisRaw hn ζ ω hstrict hω horth ⟨1, by omega⟩ =
      ‖spatialPart ζ‖⁻¹ • spatialPart ζ :=
  ((vecRec_orthonormal_pair hn hstrict hω horth).exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace_fin.trans (Fintype.card_fin n).symm)).choose_spec
    ⟨1, by omega⟩ (Set.mem_insert_of_mem _ rfl)

/-- Special orthogonal rotation `R : SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n` (`det R = 1`) sending
`‖spatialPart ζ‖⁻¹ • spatialPart ζ` to `e₁` and `ω` into `span {e₀, e₁}` with `b₀ > 0`. -/
def vecRecRotation {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n) (ω : SpaceVec n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    SpaceVec n ≃ₗᵢ[ℝ] SpaceVec n :=
  let B := vecRecOrthoBasisRaw hn ζ ω hstrict hω horth
  let R₀ := B.equiv (EuclideanSpace.basisFun (Fin n) ℝ) (Equiv.refl (Fin n))
  if LinearMap.det R₀.toLinearMap = 1 then R₀ else R₀.trans (flipCoord2 hn)

theorem det_vecRecRotation {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n) (ω : SpaceVec n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    LinearMap.det (vecRecRotation hn ζ ω hstrict hω horth).toLinearMap = 1 := by
  dsimp only [vecRecRotation]
  set B := vecRecOrthoBasisRaw hn ζ ω hstrict hω horth
  set R₀ := B.equiv (EuclideanSpace.basisFun (Fin n) ℝ) (Equiv.refl (Fin n))
  by_cases h : LinearMap.det R₀.toLinearMap = 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hsq := det_linearIsometryEquiv_sq R₀
    rw [sq_eq_one_iff] at hsq
    have hneg : LinearMap.det R₀.toLinearMap = -1 := hsq.resolve_left h
    have hcomp : (R₀.trans (flipCoord2 hn)).toLinearMap =
        (flipCoord2 hn).toLinearMap.comp R₀.toLinearMap := rfl
    rw [hcomp, LinearMap.det_comp, det_flipCoord2 hn, hneg]
    ring

theorem vecRecRotation_apply_spatialUnit {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n) (ω : SpaceVec n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    vecRecRotation hn ζ ω hstrict hω horth (‖spatialPart ζ‖⁻¹ • spatialPart ζ) =
      EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  dsimp only [vecRecRotation]
  set B := vecRecOrthoBasisRaw hn ζ ω hstrict hω horth
  set R₀ := B.equiv (EuclideanSpace.basisFun (Fin n) ℝ) (Equiv.refl (Fin n))
  have hR₀ : R₀ (‖spatialPart ζ‖⁻¹ • spatialPart ζ) =
      EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
    rw [← vecRecOrthoBasisRaw_one hn ζ ω hstrict hω horth]
    simp [R₀, B, OrthonormalBasis.equiv_apply_basis, EuclideanSpace.basisFun_apply]
  by_cases h : LinearMap.det R₀.toLinearMap = 1
  · simp [h, hR₀]
  · simp only [h, ↓reduceIte, LinearIsometryEquiv.trans_apply, hR₀]
    exact flipCoord2_single_of_ne hn (by simp)

theorem vecRecRotation_apply_spatial {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n) (ω : SpaceVec n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    vecRecRotation hn ζ ω hstrict hω horth (spatialPart ζ) =
      ‖spatialPart ζ‖ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  have hz_pos : 0 < ‖spatialPart ζ‖ := lt_of_le_of_lt (abs_nonneg _) hstrict
  have h1 := vecRecRotation_apply_spatialUnit hn ζ ω hstrict hω horth
  calc vecRecRotation hn ζ ω hstrict hω horth (spatialPart ζ)
      = vecRecRotation hn ζ ω hstrict hω horth
          (‖spatialPart ζ‖ • (‖spatialPart ζ‖⁻¹ • spatialPart ζ)) := by
        rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
    _ = ‖spatialPart ζ‖ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
        rw [map_smul, h1]

theorem vecRecRotation_apply_omega {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n) (ω : SpaceVec n)
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) :
    let b₁ := -(ζ 0) / ‖spatialPart ζ‖
    let b₀ := Real.sqrt (1 - b₁ ^ 2)
    vecRecRotation hn ζ ω hstrict hω horth ω =
      b₀ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        b₁ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  have hω_eq := (vecRec_orth_vectors hstrict hω horth).2.2.2.2.2.2
  dsimp only [vecRecRotation]
  set B := vecRecOrthoBasisRaw hn ζ ω hstrict hω horth
  set R₀ := B.equiv (EuclideanSpace.basisFun (Fin n) ℝ) (Equiv.refl (Fin n))
  have he₀ : R₀ (vecRecE₀ ζ ω) = EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
    rw [← vecRecOrthoBasisRaw_zero hn ζ ω hstrict hω horth]
    simp [R₀, B, OrthonormalBasis.equiv_apply_basis, EuclideanSpace.basisFun_apply]
  have he₁ : R₀ (‖spatialPart ζ‖⁻¹ • spatialPart ζ) =
      EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
    rw [← vecRecOrthoBasisRaw_one hn ζ ω hstrict hω horth]
    simp [R₀, B, OrthonormalBasis.equiv_apply_basis, EuclideanSpace.basisFun_apply]
  have hR₀ω : R₀ ω =
      vecRecB₀ ζ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        vecRecB₁ ζ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
    have h1 : R₀ (vecRecB₀ ζ • vecRecE₀ ζ ω) =
        vecRecB₀ ζ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
      rw [map_smul, he₀]
    have h2 : R₀ (vecRecB₁ ζ • (‖spatialPart ζ‖⁻¹ • spatialPart ζ)) =
        vecRecB₁ ζ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
      rw [map_smul, he₁]
    rw [hω_eq, map_add, h1, h2]
  by_cases h : LinearMap.det R₀.toLinearMap = 1
  · simp only [h, ↓reduceIte, hR₀ω]
    rfl
  · simp only [h, ↓reduceIte, LinearIsometryEquiv.trans_apply, hR₀ω, map_add, map_smul]
    rw [flipCoord2_single_of_ne hn (by simp), flipCoord2_single_of_ne hn (by simp)]
    rfl

theorem vecRecRotation_apply_omega_coord_ge_two {n : ℕ} (hn : 3 ≤ n) (ζ : Spacetime n)
    (ω : SpaceVec n) (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1)
    (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) {j : Fin n} (hj : 2 ≤ j.1) :
    vecRecRotation hn ζ ω hstrict hω horth ω j = 0 := by
  rw [vecRecRotation_apply_omega hn ζ ω hstrict hω horth]
  have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hj1 : j ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [hj0, hj1]

end BlockIsometryAndRotation

section SphericalFrames

/-- Unit-direction frame `w_0, w_1, w_2` in `SpaceVec 3` around the rotated basis `e₀, e₁`. -/
def vecRecFrame3 (b₀ b₁ φ₁ φ₂ : ℝ) : Fin 3 → SpaceVec 3
  | ⟨0, _⟩ => WithLp.toLp 2 ![b₀, b₁, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![b₀ * Real.cos φ₁, b₁, b₀ * Real.sin φ₁]
  | ⟨2, _⟩ => WithLp.toLp 2 ![b₀ * Real.cos φ₂, b₁, b₀ * Real.sin φ₂]

theorem vecRecFrame3_coord_one (b₀ b₁ φ₁ φ₂ : ℝ) (i : Fin 3) :
    vecRecFrame3 b₀ b₁ φ₁ φ₂ i ⟨1, by decide⟩ = b₁ := by
  fin_cases i <;> rfl

theorem vecRecFrame3_coord_zero (b₀ b₁ φ₁ φ₂ : ℝ) :
    vecRecFrame3 b₀ b₁ φ₁ φ₂ 0 0 = b₀ ∧
    vecRecFrame3 b₀ b₁ φ₁ φ₂ 1 0 = b₀ * Real.cos φ₁ ∧
    vecRecFrame3 b₀ b₁ φ₁ φ₂ 2 0 = b₀ * Real.cos φ₂ :=
  ⟨rfl, rfl, rfl⟩

theorem norm_vecRecFrame3 {b₀ b₁ : ℝ} (hb : b₀ ^ 2 + b₁ ^ 2 = 1) (φ₁ φ₂ : ℝ) (i : Fin 3) :
    ‖vecRecFrame3 b₀ b₁ φ₁ φ₂ i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  fin_cases i
  · change b₀ ^ 2 + b₁ ^ 2 + 0 ^ 2 = 1
    linarith
  · change (b₀ * Real.cos φ₁) ^ 2 + b₁ ^ 2 + (b₀ * Real.sin φ₁) ^ 2 = 1
    have hcs := Real.cos_sq_add_sin_sq φ₁
    nlinarith [sq_nonneg b₀]
  · change (b₀ * Real.cos φ₂) ^ 2 + b₁ ^ 2 + (b₀ * Real.sin φ₂) ^ 2 = 1
    have hcs := Real.cos_sq_add_sin_sq φ₂
    nlinarith [sq_nonneg b₀]

private lemma one_sub_cos_ne_zero {α : ℝ} (hα : α ∈ Set.Ioo (-Real.pi) Real.pi)
    (hα0 : α ≠ 0) : 1 - Real.cos α ≠ 0 := by
  have h1 : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have ha : α = 2 * (α / 2) := by ring
    conv_lhs => rw [ha, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [h1]
  have hsin : Real.sin (α / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hα0 with hlt | hgt
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith [hα.1, Real.pi_pos])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [hα.2, Real.pi_pos])).ne'
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin)

private lemma sin_ne_zero_of_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hα0 : α ≠ 0) :
    Real.sin α ≠ 0 := by
  rcases lt_or_gt_of_ne hα0 with hlt | hgt
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hα.1).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi hgt hα.2).ne'

private lemma trig_det_ne_zero {α β : ℝ} (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hα0 : α ≠ 0)
    (hβ : β ∈ Set.Ioo (-Real.pi) Real.pi) (hβ0 : β ≠ 0) (hαβ : α ≠ β) :
    (Real.cos α - 1) * Real.sin β - (Real.cos β - 1) * Real.sin α ≠ 0 := by
  have hid : (Real.cos α - 1) * Real.sin β - (Real.cos β - 1) * Real.sin α =
      4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.sin ((β - α) / 2) := by
    have ha : α = 2 * (α / 2) := by ring
    have hb : β = 2 * (β / 2) := by ring
    have hba : (β - α) / 2 = β / 2 - α / 2 := by ring
    rw [hba, Real.sin_sub]
    conv_lhs => rw [ha, hb, Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul,
      Real.sin_two_mul, Real.cos_sq', Real.cos_sq']
    ring
  rw [hid]
  have h1 : Real.sin (α / 2) ≠ 0 :=
    sin_ne_zero_of_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
      (div_ne_zero hα0 two_ne_zero)
  have h2 : Real.sin (β / 2) ≠ 0 :=
    sin_ne_zero_of_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2, Real.pi_pos]⟩
      (div_ne_zero hβ0 two_ne_zero)
  have h3 : Real.sin ((β - α) / 2) ≠ 0 := sin_ne_zero_of_Ioo
    ⟨by linarith [hα.2, hβ.1], by linarith [hα.1, hβ.2]⟩
    (div_ne_zero (sub_ne_zero.mpr hαβ.symm) two_ne_zero)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3

private lemma solve_trig_2x2_of_det_ne_zero {α β x y z : ℝ}
    (hsum : x + y + z = 0)
    (hcos : x + Real.cos α * y + Real.cos β * z = 0)
    (hsin : Real.sin α * y + Real.sin β * z = 0)
    (hdet : (Real.cos α - 1) * Real.sin β - (Real.cos β - 1) * Real.sin α ≠ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hsub : (Real.cos α - 1) * y + (Real.cos β - 1) * z = 0 := by linarith
  have hy0 : ((Real.cos α - 1) * Real.sin β - (Real.cos β - 1) * Real.sin α) * y = 0 := by
    calc ((Real.cos α - 1) * Real.sin β - (Real.cos β - 1) * Real.sin α) * y
        = Real.sin β * ((Real.cos α - 1) * y + (Real.cos β - 1) * z) -
            (Real.cos β - 1) * (Real.sin α * y + Real.sin β * z) := by ring
      _ = 0 := by rw [hsub, hsin]; ring
  have hy : y = 0 := (mul_eq_zero.mp hy0).resolve_left hdet
  have hz0 : ((Real.cos α - 1) * Real.sin β - (Real.cos β - 1) * Real.sin α) * z = 0 := by
    calc ((Real.cos α - 1) * Real.sin β - (Real.cos β - 1) * Real.sin α) * z
        = (Real.cos α - 1) * (Real.sin α * y + Real.sin β * z) -
            Real.sin α * ((Real.cos α - 1) * y + (Real.cos β - 1) * z) := by ring
      _ = 0 := by rw [hsin, hsub]; ring
  have hz : z = 0 := (mul_eq_zero.mp hz0).resolve_left hdet
  have hx : x = 0 := by linarith
  exact ⟨hx, hy, hz⟩

theorem linearIndependent_vecRecFrame3_of_det_ne_zero {b₀ : ℝ} (b₁ : ℝ) (hb₀ : b₀ ≠ 0)
    {φ₁ φ₂ : ℝ}
    (hdet : (Real.cos φ₁ - 1) * Real.sin φ₂ - (Real.cos φ₂ - 1) * Real.sin φ₁ ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ lightDir 1 (vecRecFrame3 b₀ b₁ φ₁ φ₂ i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc0 : (∑ i : Fin 3, c i • lightDir 1 (vecRecFrame3 b₀ b₁ φ₁ φ₂ i)) 0 = 0 := by
    rw [hc]; rfl
  have hc1 : (∑ i : Fin 3, c i • lightDir 1 (vecRecFrame3 b₀ b₁ φ₁ φ₂ i)) (Fin.succ 0) = 0 := by
    rw [hc]; rfl
  have hc3 : (∑ i : Fin 3, c i • lightDir 1 (vecRecFrame3 b₀ b₁ φ₁ φ₂ i)) (Fin.succ 2) = 0 := by
    rw [hc]; rfl
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    lightDir_apply_zero, lightDir_apply_succ] at hc0 hc1 hc3
  have hc0' : c 0 + c 1 + c 2 = 0 := by linarith [hc0]
  have h10 : vecRecFrame3 b₀ b₁ φ₁ φ₂ 0 0 = b₀ := rfl
  have h11 : vecRecFrame3 b₀ b₁ φ₁ φ₂ 1 0 = b₀ * Real.cos φ₁ := rfl
  have h12 : vecRecFrame3 b₀ b₁ φ₁ φ₂ 2 0 = b₀ * Real.cos φ₂ := rfl
  have h30 : vecRecFrame3 b₀ b₁ φ₁ φ₂ 0 2 = 0 := rfl
  have h31 : vecRecFrame3 b₀ b₁ φ₁ φ₂ 1 2 = b₀ * Real.sin φ₁ := rfl
  have h32 : vecRecFrame3 b₀ b₁ φ₁ φ₂ 2 2 = b₀ * Real.sin φ₂ := rfl
  rw [h10, h11, h12] at hc1
  rw [h30, h31, h32] at hc3
  have hcos : b₀ * (c 0 + Real.cos φ₁ * c 1 + Real.cos φ₂ * c 2) = 0 := by linarith [hc1]
  have hsin : b₀ * (Real.sin φ₁ * c 1 + Real.sin φ₂ * c 2) = 0 := by linarith [hc3]
  have hcos' : c 0 + Real.cos φ₁ * c 1 + Real.cos φ₂ * c 2 = 0 :=
    (mul_eq_zero.mp hcos).resolve_left hb₀
  have hsin' : Real.sin φ₁ * c 1 + Real.sin φ₂ * c 2 = 0 :=
    (mul_eq_zero.mp hsin).resolve_left hb₀
  obtain ⟨h0, h1, h2⟩ := solve_trig_2x2_of_det_ne_zero hc0' hcos' hsin' hdet
  intro i; fin_cases i <;> assumption

theorem linearIndependent_vecRecFrame3 {b₀ : ℝ} (b₁ : ℝ) (hb₀ : b₀ ≠ 0) {φ₁ φ₂ : ℝ}
    (hφ₁ : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi) (hφ₁0 : φ₁ ≠ 0)
    (hφ₂ : φ₂ ∈ Set.Ioo (-Real.pi) Real.pi) (hφ₂0 : φ₂ ≠ 0) (hφ₁₂ : φ₁ ≠ φ₂) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ lightDir 1 (vecRecFrame3 b₀ b₁ φ₁ φ₂ i)) :=
  linearIndependent_vecRecFrame3_of_det_ne_zero b₁ hb₀
    (trig_det_ne_zero hφ₁ hφ₁0 hφ₂ hφ₂0 hφ₁₂)

private noncomputable def sphereFrameVec (m : ℕ) (θ : Fin m → ℝ) (j : Fin (m + 1)) : ℝ :=
  if h : j.1 < m then
    (∏ r : Fin j.1, Real.sin (θ ⟨r.1, by omega⟩)) * Real.cos (θ ⟨j.1, h⟩)
  else
    ∏ r : Fin m, Real.sin (θ r)

private lemma sphereFrameVec_sum_sq :
    ∀ (m : ℕ) (θ : Fin m → ℝ), ∑ j : Fin (m + 1), (sphereFrameVec m θ j) ^ 2 = 1
  | 0, θ => by simp [sphereFrameVec]
  | m + 1, θ => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := sphereFrameVec_sum_sq m (Fin.init θ)
    rw [Fin.sum_univ_castSucc] at ih
    have hfront : (∑ j : Fin m, (sphereFrameVec (m + 1) θ j.castSucc.castSucc) ^ 2) =
        ∑ j : Fin m, (sphereFrameVec m (Fin.init θ) j.castSucc) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : (j.castSucc.castSucc : Fin (m + 2)).1 < m + 1 := Nat.lt_succ_of_lt j.2
      have hj0 : (j.castSucc : Fin (m + 1)).1 < m := j.2
      dsimp only [sphereFrameVec]
      simp only [hj1, hj0, ↓reduceDIte]
      rfl
    have hpen : sphereFrameVec (m + 1) θ (Fin.castSucc (Fin.last m)) =
        sphereFrameVec m (Fin.init θ) (Fin.last m) * Real.cos (θ (Fin.last m)) := by
      dsimp only [sphereFrameVec]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, lt_self_iff_false, ↓reduceDIte]
      rfl
    have hlast : sphereFrameVec (m + 1) θ (Fin.last (m + 1)) =
        sphereFrameVec m (Fin.init θ) (Fin.last m) * Real.sin (θ (Fin.last m)) := by
      have h1 : ¬ ((Fin.last (m + 1) : Fin (m + 2)).1 < m + 1) := by simp
      have h2 : ¬ ((Fin.last m : Fin (m + 1)).1 < m) := by simp
      dsimp only [sphereFrameVec]
      simp only [h1, h2, ↓reduceDIte, Fin.prod_univ_castSucc]
      rfl
    rw [hfront, hpen, hlast]
    have hcs := Real.cos_sq_add_sin_sq (θ (Fin.last m))
    nlinarith [ih, sq_nonneg (sphereFrameVec m (Fin.init θ) (Fin.last m))]

/-- Unit-direction spherical frame `w_0, ..., w_{n-1}` in `SpaceVec n` (`n ≥ 4`) around the
rotated basis `e₀, e₁`. -/
def vecRecFrameN {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ) (φ : Fin (n - 1) → ℝ) (i : Fin n) :
    SpaceVec n :=
  WithLp.toLp 2 fun k : Fin n ↦
    if k.1 = 1 then b₁
    else if hk0 : k.1 = 0 then
      if i.1 = 0 then b₀ else b₀ * Real.cos (φ ⟨0, by omega⟩)
    else
      let t := k.1 - 1
      let m := if i.1 = n - 1 then n - 2 else i.1
      have hm_le : m ≤ n - 2 := by dsimp only [m]; split_ifs with hi <;> omega
      let θ : Fin m → ℝ := fun r ↦
        have hr : r.1 < n - 1 := Nat.lt_of_lt_of_le r.2 (by omega)
        if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩ else φ ⟨r.1, hr⟩
      if ht : t ≤ m then b₀ * sphereFrameVec m θ ⟨t, by omega⟩ else 0

theorem vecRecFrameN_coord_one {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ) (φ : Fin (n - 1) → ℝ)
    (i : Fin n) :
    vecRecFrameN hn b₀ b₁ φ i ⟨1, by omega⟩ = b₁ := by
  simp [vecRecFrameN]

theorem vecRecFrameN_coord_zero {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ) (φ : Fin (n - 1) → ℝ)
    (i : Fin n) :
    vecRecFrameN hn b₀ b₁ φ i ⟨0, by omega⟩ =
      if i.1 = 0 then b₀ else b₀ * Real.cos (φ ⟨0, by omega⟩) := by
  simp [vecRecFrameN]

private lemma vecRecFrameN_coord_ge_two {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ) (φ : Fin (n - 1) → ℝ)
    (i k : Fin n) (hk2 : 2 ≤ k.1) :
    let t := k.1 - 1
    let m := if i.1 = n - 1 then n - 2 else i.1
    let θ : Fin m → ℝ := fun r ↦
      if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩
      else φ ⟨r.1, Nat.lt_of_lt_of_le r.2 (by dsimp only [m]; split_ifs <;> omega)⟩
    vecRecFrameN hn b₀ b₁ φ i k =
      if ht : t ≤ m then b₀ * sphereFrameVec m θ ⟨t, by omega⟩ else 0 := by
  dsimp only [vecRecFrameN]
  have hk1 : k.1 ≠ 1 := by omega
  have hk0 : k.1 ≠ 0 := by omega
  simp only [hk1, hk0, ↓reduceIte, ↓reduceDIte]

private lemma vecRecFrameN_coord_succ_pred {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ)
    (φ : Fin (n - 1) → ℝ) (i : Fin n) {t : ℕ} (ht1 : 1 ≤ t) (htn : t + 1 < n) :
    let m := if i.1 = n - 1 then n - 2 else i.1
    let θ : Fin m → ℝ := fun r ↦
      if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩
      else φ ⟨r.1, Nat.lt_of_lt_of_le r.2 (by dsimp only [m]; split_ifs <;> omega)⟩
    vecRecFrameN hn b₀ b₁ φ i ⟨t + 1, htn⟩ =
      if ht : t ≤ m then b₀ * sphereFrameVec m θ ⟨t, by omega⟩ else 0 := by
  intro m θ
  have h := vecRecFrameN_coord_ge_two hn b₀ b₁ φ i ⟨t + 1, htn⟩ (by simp; omega)
  simpa [Nat.add_sub_cancel] using h

private lemma prod_fin_congr_eq {a b : ℕ} (h : a = b) {f : Fin a → ℝ} {g : Fin b → ℝ}
    (hfg : ∀ r : Fin a, f r = g ⟨r.1, h ▸ r.2⟩) :
    (∏ r : Fin a, f r) = ∏ r : Fin b, g r := by
  subst h
  exact Finset.prod_congr rfl fun r _ ↦ hfg r

theorem norm_vecRecFrameN {n : ℕ} (hn : 4 ≤ n) {b₀ b₁ : ℝ} (hb : b₀ ^ 2 + b₁ ^ 2 = 1)
    (φ : Fin (n - 1) → ℝ) (i : Fin n) :
    ‖vecRecFrameN hn b₀ b₁ φ i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
  let m : ℕ := if i.1 = n - 1 then n - 2 else i.1
  have hm_le : m ≤ n - 2 := by dsimp only [m]; split_ifs <;> omega
  let θ : Fin m → ℝ := fun r ↦
    if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩
    else φ ⟨r.1, Nat.lt_of_lt_of_le r.2 (by omega)⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
  rw [vecRecFrameN_coord_one hn b₀ b₁ φ i]
  have hsum_rest : (∑ k ∈ Finset.univ.erase k₁, (vecRecFrameN hn b₀ b₁ φ i k) ^ 2) =
      b₀ ^ 2 * ∑ j : Fin (m + 1), (sphereFrameVec m θ j) ^ 2 := by
    let f : Fin (m + 1) → Fin n := fun j ↦
      if j.1 = 0 then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩
    have hf_mem : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), f j ∈ Finset.univ.erase k₁ := by
      intro j _
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      dsimp only [f]
      split_ifs with hj
      · intro h; simp [k₁] at h
      · intro h
        have hval := congrArg Fin.val h
        dsimp only [k₁] at hval
        omega
    have hf_inj : ∀ j₁ ∈ (Finset.univ : Finset (Fin (m + 1))),
        ∀ j₂ ∈ (Finset.univ : Finset (Fin (m + 1))), f j₁ = f j₂ → j₁ = j₂ := by
      intro j₁ _ j₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp only [f] at hval
      split_ifs at hval with h1 h2 <;> dsimp only at hval <;> exact Fin.ext (by omega)
    have hzero : ∀ k ∈ Finset.univ.erase k₁,
        (∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), f j ≠ k) →
          (vecRecFrameN hn b₀ b₁ φ i k) ^ 2 = 0 := by
      intro k hk hno
      rw [Finset.mem_erase] at hk
      have hk1 : k.1 ≠ 1 := fun h ↦ hk.1 (Fin.ext h)
      have hk0 : k.1 ≠ 0 := by
        intro h
        apply hno ⟨0, Nat.zero_lt_succ m⟩ (Finset.mem_univ _)
        exact Fin.ext (by simp [f, h])
      have hgt : m < k.1 - 1 := by
        by_contra hle
        rw [not_lt] at hle
        have hjm : k.1 - 1 < m + 1 := by omega
        apply hno ⟨k.1 - 1, hjm⟩ (Finset.mem_univ _)
        have hne0 : k.1 - 1 ≠ 0 := by omega
        exact Fin.ext (by simp [f, hne0]; omega)
      have hval : vecRecFrameN hn b₀ b₁ φ i k = 0 := by
        rw [vecRecFrameN_coord_ge_two hn b₀ b₁ φ i k (by omega)]
        have hgt' : ¬ (k.1 - 1 ≤ if i.1 = n - 1 then n - 2 else i.1) := by
          dsimp only [m] at hgt; exact not_le.mpr hgt
        simp only [hgt', ↓reduceDIte]
      rw [hval, zero_pow two_ne_zero]
    have himg_sub : Finset.univ.image f ⊆ Finset.univ.erase k₁ := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact hf_mem j hj
    have hsum_sub : (∑ k ∈ Finset.univ.erase k₁, (vecRecFrameN hn b₀ b₁ φ i k) ^ 2) =
        ∑ k ∈ Finset.univ.image f, (vecRecFrameN hn b₀ b₁ φ i k) ^ 2 := by
      refine (Finset.sum_subset himg_sub fun k hk hnot ↦ ?_).symm
      exact hzero k hk fun j hj hfj ↦ hnot (Finset.mem_image.mpr ⟨j, hj, hfj⟩)
    rw [hsum_sub, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hf_inj j₁ (Finset.mem_univ _) j₂
      (Finset.mem_univ _) h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_pow]
    congr 1
    dsimp only [f]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      rw [vecRecFrameN_coord_zero]
      by_cases hm0 : m = 0
      · have hi0 : i.1 = 0 := by
          dsimp only [m] at hm0; split_ifs at hm0 with hi <;> omega
        dsimp only [sphereFrameVec]
        have hnot : ¬ (j.1 < m) := by omega
        simp only [hi0, ↓reduceIte, hnot, ↓reduceDIte]
        have hprod1 : (∏ r : Fin m, Real.sin (θ r)) = 1 :=
          Finset.prod_eq_one fun r _ ↦ absurd r.2 (by omega)
        rw [hprod1, mul_one]
      · have hi0 : i.1 ≠ 0 := by
          dsimp only [m] at hm0; split_ifs at hm0 with hi <;> omega
        have h0m : j.1 < m := by omega
        dsimp only [sphereFrameVec]
        simp only [hi0, ↓reduceIte, h0m, ↓reduceDIte]
        have hθ0 : θ ⟨j.1, h0m⟩ = φ ⟨0, by omega⟩ := by
          dsimp only [θ]
          split_ifs with hcond
          · omega
          · congr 1; exact Fin.ext hj
        have hprod1 : (∏ r : Fin j.1, Real.sin (θ ⟨r.1, by omega⟩)) = 1 := by
          rw [Finset.prod_eq_one]
          intro r _
          exfalso; have := r.2; omega
        rw [hprod1, one_mul, hθ0]
    · simp only [hj, ↓reduceIte]
      have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
      have hjn : j.1 + 1 < n := by dsimp only [m] at hm_le; omega
      rw [vecRecFrameN_coord_succ_pred hn b₀ b₁ φ i hj1 hjn]
      have htm : j.1 ≤ if i.1 = n - 1 then n - 2 else i.1 := by
        dsimp only [m] at hm_le ⊢; omega
      simp only [htm, ↓reduceDIte]
      rfl
  rw [hsum_rest, sphereFrameVec_sum_sq, mul_one, add_comm]
  exact hb

private lemma vecRecFrameN_prefix_eval {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ) (φ : Fin (n - 1) → ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < n - 3) (i : Fin n) :
    vecRecFrameN hn b₀ b₁ φ i ⟨s + 1, by omega⟩ =
      if i.1 < s then 0
      else if i.1 = s then b₀ * ∏ r : Fin s, Real.sin (φ ⟨r.1, by omega⟩)
      else b₀ * (∏ r : Fin s, Real.sin (φ ⟨r.1, by omega⟩)) * Real.cos (φ ⟨s, by omega⟩) := by
  rw [vecRecFrameN_coord_succ_pred hn b₀ b₁ φ i hs1 (by omega)]
  by_cases hi_lt : i.1 < s
  · have hm_lt : ¬ (s ≤ if i.1 = n - 1 then n - 2 else i.1) := by
      split_ifs <;> omega
    simp only [hm_lt, ↓reduceDIte, hi_lt, ↓reduceIte]
  · simp only [hi_lt, ↓reduceIte]
    by_cases hi_eq : i.1 = s
    · have hm_eq : (if i.1 = n - 1 then n - 2 else i.1) = s := by
        split_ifs <;> omega
      have hle : s ≤ if i.1 = n - 1 then n - 2 else i.1 := by omega
      simp only [hle, ↓reduceDIte]
      simp only [hi_eq, ↓reduceIte]
      dsimp only [sphereFrameVec]
      have hnot : ¬ (s < if i.1 = n - 1 then n - 2 else i.1) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      refine prod_fin_congr_eq hm_eq fun r ↦ ?_
      dsimp only
      have hcond : ¬ (s = n - 1 ∧ r.1 = n - 3) := by omega
      simp only [hcond, ↓reduceIte]
    · have hle : s ≤ if i.1 = n - 1 then n - 2 else i.1 := by
        split_ifs <;> omega
      simp only [hle, ↓reduceDIte, hi_eq, ↓reduceIte]
      dsimp only [sphereFrameVec]
      have hlt' : s < if i.1 = n - 1 then n - 2 else i.1 := by
        split_ifs <;> omega
      simp only [hlt', ↓reduceDIte]
      have hprod : (∏ r : Fin s,
          Real.sin (if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩
            else φ ⟨r.1, by omega⟩)) =
          ∏ r : Fin s, Real.sin (φ ⟨r.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun r _ ↦ congrArg Real.sin ?_
        split_ifs with hcond
        · have := r.2; omega
        · rfl
      have hcos : Real.cos (if i.1 = n - 1 ∧ s = n - 3 then φ ⟨n - 2, by omega⟩
          else φ ⟨s, by omega⟩) = Real.cos (φ ⟨s, by omega⟩) := by
        split_ifs with hcond
        · omega
        · rfl
      rw [hprod, hcos]
      ring

private lemma vecRecFrameN_tail_penult {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ) (φ : Fin (n - 1) → ℝ)
    (i : Fin n) :
    vecRecFrameN hn b₀ b₁ φ i ⟨n - 2, by omega⟩ =
      let P := ∏ r : Fin (n - 3), Real.sin (φ ⟨r.1, by omega⟩)
      if i.1 < n - 3 then 0
      else if i.1 = n - 3 then b₀ * P
      else if i.1 = n - 2 then b₀ * P * Real.cos (φ ⟨n - 3, by omega⟩)
      else b₀ * P * Real.cos (φ ⟨n - 2, by omega⟩) := by
  have hk_eq : (⟨n - 2, by omega⟩ : Fin n) = ⟨(n - 3) + 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hk_eq, vecRecFrameN_coord_succ_pred hn b₀ b₁ φ i (by omega) (by omega)]
  by_cases hi1 : i.1 < n - 3
  · have hle : ¬ (n - 3 ≤ if i.1 = n - 1 then n - 2 else i.1) := by split_ifs <;> omega
    simp only [hle, ↓reduceDIte, hi1, ↓reduceIte]
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : i.1 = n - 3
    · have hm_eq : (if i.1 = n - 1 then n - 2 else i.1) = n - 3 := by
        split_ifs <;> omega
      have hle : n - 3 ≤ if i.1 = n - 1 then n - 2 else i.1 := by omega
      simp only [hle, ↓reduceDIte]
      simp only [hi2, ↓reduceIte]
      dsimp only [sphereFrameVec]
      have hnot : ¬ (n - 3 < if i.1 = n - 1 then n - 2 else i.1) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      refine prod_fin_congr_eq hm_eq fun r ↦ ?_
      dsimp only
      have hcond : ¬ (n - 3 = n - 1 ∧ r.1 = n - 3) := by omega
      simp only [hcond, ↓reduceIte]
    · simp only [hi2, ↓reduceIte]
      have hle : n - 3 ≤ if i.1 = n - 1 then n - 2 else i.1 := by split_ifs <;> omega
      simp only [hle, ↓reduceDIte]
      dsimp only [sphereFrameVec]
      have hlt : n - 3 < if i.1 = n - 1 then n - 2 else i.1 := by split_ifs <;> omega
      simp only [hlt, ↓reduceDIte]
      have hprod : (∏ r : Fin (n - 3),
          Real.sin (if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩
            else φ ⟨r.1, by omega⟩)) =
          ∏ r : Fin (n - 3), Real.sin (φ ⟨r.1, by omega⟩) := by
        refine Finset.prod_congr rfl fun r _ ↦ congrArg Real.sin ?_
        split_ifs with hcond
        · have := r.2; omega
        · rfl
      rw [hprod]
      by_cases hi3 : i.1 = n - 2
      · simp only [hi3, ↓reduceIte]
        simp only [show n - 2 ≠ n - 1 by omega, false_and, ↓reduceIte]
        ring
      · have hi4 : i.1 = n - 1 := by omega
        simp only [hi4, true_and, show n - 1 ≠ n - 2 by omega, ↓reduceIte]
        ring

private lemma vecRecFrameN_tail_last {n : ℕ} (hn : 4 ≤ n) (b₀ b₁ : ℝ) (φ : Fin (n - 1) → ℝ)
    (i : Fin n) :
    vecRecFrameN hn b₀ b₁ φ i ⟨n - 1, by omega⟩ =
      let P := ∏ r : Fin (n - 3), Real.sin (φ ⟨r.1, by omega⟩)
      if i.1 < n - 2 then 0
      else if i.1 = n - 2 then b₀ * P * Real.sin (φ ⟨n - 3, by omega⟩)
      else b₀ * P * Real.sin (φ ⟨n - 2, by omega⟩) := by
  have hk_eq : (⟨n - 1, by omega⟩ : Fin n) = ⟨(n - 2) + 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hk_eq, vecRecFrameN_coord_succ_pred hn b₀ b₁ φ i (by omega) (by omega)]
  by_cases hi1 : i.1 < n - 2
  · have hle : ¬ (n - 2 ≤ if i.1 = n - 1 then n - 2 else i.1) := by split_ifs <;> omega
    simp only [hle, ↓reduceDIte, hi1, ↓reduceIte]
  · simp only [hi1, ↓reduceIte]
    have hm_eq : (if i.1 = n - 1 then n - 2 else i.1) = (n - 3) + 1 := by
      split_ifs <;> omega
    have hle : n - 2 ≤ if i.1 = n - 1 then n - 2 else i.1 := by omega
    simp only [hle, ↓reduceDIte]
    dsimp only [sphereFrameVec]
    have hnot : ¬ (n - 2 < if i.1 = n - 1 then n - 2 else i.1) := by omega
    simp only [hnot, ↓reduceDIte]
    let g : Fin ((n - 3) + 1) → ℝ := fun r ↦
      Real.sin (if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩
        else φ ⟨r.1, by omega⟩)
    have hprod_cast : (∏ r : Fin (if i.1 = n - 1 then n - 2 else i.1),
        Real.sin (if i.1 = n - 1 ∧ r.1 = n - 3 then φ ⟨n - 2, by omega⟩
          else φ ⟨r.1, by omega⟩)) = ∏ r : Fin ((n - 3) + 1), g r :=
      prod_fin_congr_eq hm_eq fun r ↦ rfl
    rw [hprod_cast, Fin.prod_univ_castSucc]
    have hpref : (∏ r : Fin (n - 3), g r.castSucc) =
        ∏ r : Fin (n - 3), Real.sin (φ ⟨r.1, by omega⟩) := by
      refine Finset.prod_congr rfl fun r _ ↦ congrArg Real.sin ?_
      dsimp only [Fin.val_castSucc]
      split_ifs with hcond
      · have := r.2; omega
      · rfl
    rw [hpref]
    dsimp only [g, Fin.val_last]
    by_cases hi2 : i.1 = n - 2
    · have hsin : Real.sin (if i.1 = n - 1 ∧ n - 3 = n - 3 then φ ⟨n - 2, by omega⟩
          else φ ⟨n - 3, by omega⟩) = Real.sin (φ ⟨n - 3, by omega⟩) := by
        simp [show i.1 ≠ n - 1 by omega]
      rw [hsin]
      simp only [hi2, ↓reduceIte]
      ring
    · have hi3 : i.1 = n - 1 := by omega
      have hsin : Real.sin (if i.1 = n - 1 ∧ n - 3 = n - 3 then φ ⟨n - 2, by omega⟩
          else φ ⟨n - 3, by omega⟩) = Real.sin (φ ⟨n - 2, by omega⟩) := by
        simp [hi3]
      rw [hsin]
      simp only [hi2, ↓reduceIte]
      ring

theorem linearIndependent_vecRecFrameN {n : ℕ} (hn : 4 ≤ n) {b₀ : ℝ} (b₁ : ℝ) (hb₀ : b₀ ≠ 0)
    {φ : Fin (n - 1) → ℝ} (hφ : ∀ r : Fin (n - 1), φ r ∈ Set.Ioo (-Real.pi) Real.pi ∧ φ r ≠ 0)
    (hdiff : φ ⟨n - 3, by omega⟩ ≠ φ ⟨n - 2, by omega⟩) :
    LinearIndependent ℝ (fun i : Fin n ↦ lightDir 1 (vecRecFrameN hn b₀ b₁ φ i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_time : ∑ i : Fin n, c i = 0 := by
    have h0 : (∑ i : Fin n, c i • lightDir 1 (vecRecFrameN hn b₀ b₁ φ i)) 0 = 0 := by
      rw [hc]; rfl
    simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h0
  have hcoord : ∀ k : Fin n, ∑ i : Fin n, c i * vecRecFrameN hn b₀ b₁ φ i k = 0 := by
    intro k
    have hk : (∑ i : Fin n, c i • lightDir 1 (vecRecFrameN hn b₀ b₁ φ i)) (Fin.succ k) = 0 := by
      rw [hc]; rfl
    simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hk
  have hc_pref : ∀ (s : ℕ) (hs : s < n - 3), c ⟨s, by omega⟩ = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      have hprev : ∀ j : Fin n, j.1 < s → c j = 0 := fun j hj ↦ by
        have := ih j.1 hj (by omega)
        convert this
      have hsum_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i.1), c i =
          -c ⟨s, by omega⟩ := by
        have hsplit : ∑ i : Fin n, c i = c ⟨s, by omega⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i.1), c i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s < i.1)]
          rw [add_comm]
          congr 1
          rw [Finset.sum_eq_single ⟨s, by omega⟩]
          · intro j hj hjs
            have hj_le : j.1 ≤ s := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
            exact hprev j (lt_of_le_of_ne hj_le (fun h ↦ hjs (Fin.ext h)))
          · intro hnot
            exfalso
            apply hnot
            simp
        linarith
      by_cases hs0 : s = 0
      · subst hs0
        have h0 := hcoord ⟨0, by omega⟩
        simp_rw [vecRecFrameN_coord_zero] at h0
        have hsplit0 :
            ∑ i : Fin n, c i * (if i.1 = 0 then b₀ else b₀ * Real.cos (φ ⟨0, by omega⟩)) =
            b₀ * c ⟨0, by omega⟩ + (b₀ * Real.cos (φ ⟨0, by omega⟩)) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1), c i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 < i.1)]
          rw [add_comm, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp [mul_comm]
            · intro j hj hj0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Nat.le_zero] at hj
              exact absurd (Fin.ext hj) hj0
            · intro hnot; exfalso; apply hnot; simp
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [hj.ne', ↓reduceIte]
            ring
        rw [hsplit0, hsum_tail] at h0
        have hfac : b₀ * (1 - Real.cos (φ ⟨0, by omega⟩)) * c ⟨0, by omega⟩ = 0 := by linarith
        have hcos0 := one_sub_cos_ne_zero (hφ ⟨0, by omega⟩).1 (hφ ⟨0, by omega⟩).2
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hb₀ hcos0)
      · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hk := hcoord ⟨s + 1, by omega⟩
        simp_rw [vecRecFrameN_prefix_eval hn b₀ b₁ φ hs1 hs] at hk
        let P := ∏ r : Fin s, Real.sin (φ ⟨r.1, by omega⟩)
        have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦
          sin_ne_zero_of_Ioo (hφ ⟨r.1, by omega⟩).1 (hφ ⟨r.1, by omega⟩).2
        have hsplit_s : (∑ i : Fin n, c i *
            (if i.1 < s then 0 else if i.1 = s then b₀ * P
              else b₀ * P * Real.cos (φ ⟨s, by omega⟩))) =
            (b₀ * P) * c ⟨s, by omega⟩ + (b₀ * P * Real.cos (φ ⟨s, by omega⟩)) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i.1), c i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s < i.1)]
          rw [add_comm, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_eq_single ⟨s, by omega⟩]
            · simp [P]; ring
            · intro j hj hjs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
              have hj_lt : j.1 < s := lt_of_le_of_ne hj (fun h ↦ hjs (Fin.ext h))
              rw [hprev j hj_lt, zero_mul]
            · intro hnot; exfalso; apply hnot; simp
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [not_lt.mpr hj.le, hj.ne', ↓reduceIte]
            dsimp only [P]; ring
        rw [hsplit_s, hsum_tail] at hk
        have hfac : (b₀ * P) * (1 - Real.cos (φ ⟨s, by omega⟩)) * c ⟨s, by omega⟩ = 0 := by
          linarith
        have hcos_s := one_sub_cos_ne_zero (hφ ⟨s, by omega⟩).1 (hφ ⟨s, by omega⟩).2
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hb₀ hP) hcos_s)
  have hkill : ∀ j : Fin n, j.1 < n - 3 → c j = 0 := fun j hj ↦ by
    have := hc_pref j.1 hj
    convert this
  let x := c ⟨n - 3, by omega⟩
  let y := c ⟨n - 2, by omega⟩
  let z := c ⟨n - 1, by omega⟩
  have hsum_top : ∀ g : Fin n → ℝ, (∀ j : Fin n, j.1 < n - 3 → g j = 0) →
      ∑ j : Fin n, g j = g ⟨n - 3, by omega⟩ + g ⟨n - 2, by omega⟩ + g ⟨n - 1, by omega⟩ := by
    intro g hg
    let S : Finset (Fin n) := {⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
    have hsub : ∑ j : Fin n, g j = ∑ j ∈ S, g j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).symm
      apply hg j
      have h1 : j ≠ ⟨n - 3, by omega⟩ := fun h ↦ hjS (by simp [S, h])
      have h2 : j ≠ ⟨n - 2, by omega⟩ := fun h ↦ hjS (by simp [S, h])
      have h3 : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ hjS (by simp [S, h])
      have hv1 : j.1 ≠ n - 3 := fun h ↦ h1 (Fin.ext h)
      have hv2 : j.1 ≠ n - 2 := fun h ↦ h2 (Fin.ext h)
      have hv3 : j.1 ≠ n - 1 := fun h ↦ h3 (Fin.ext h)
      omega
    rw [hsub, Finset.sum_insert (by simp [Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton]
    ring
  have hsum3 : x + y + z = 0 := by
    simpa [x, y, z] using (hsum_top c hkill).symm.trans hc_time
  let P := ∏ r : Fin (n - 3), Real.sin (φ ⟨r.1, by omega⟩)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦
    sin_ne_zero_of_Ioo (hφ ⟨r.1, by omega⟩).1 (hφ ⟨r.1, by omega⟩).2
  have hpen := hcoord ⟨n - 2, by omega⟩
  simp_rw [vecRecFrameN_tail_penult hn b₀ b₁ φ] at hpen
  rw [hsum_top _ fun j hj ↦ by rw [hkill j hj, zero_mul]] at hpen
  have hpen_eq : b₀ * P * (x + Real.cos (φ ⟨n - 3, by omega⟩) * y +
      Real.cos (φ ⟨n - 2, by omega⟩) * z) = 0 := by
    have h1 : ¬ ((⟨n - 3, by omega⟩ : Fin n).1 < n - 3) := by simp
    have h2 : ¬ ((⟨n - 2, by omega⟩ : Fin n).1 < n - 3) := by simp; omega
    have h3 : (⟨n - 2, by omega⟩ : Fin n).1 ≠ n - 3 := by simp; omega
    have h4 : ¬ ((⟨n - 1, by omega⟩ : Fin n).1 < n - 3) := by simp; omega
    have h5 : (⟨n - 1, by omega⟩ : Fin n).1 ≠ n - 3 := by simp; omega
    have h6 : (⟨n - 1, by omega⟩ : Fin n).1 ≠ n - 2 := by simp; omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at hpen
    linarith [hpen]
  have hcos3 : x + Real.cos (φ ⟨n - 3, by omega⟩) * y +
      Real.cos (φ ⟨n - 2, by omega⟩) * z = 0 :=
    (mul_eq_zero.mp hpen_eq).resolve_left (mul_ne_zero hb₀ hP)
  have hlast := hcoord ⟨n - 1, by omega⟩
  simp_rw [vecRecFrameN_tail_last hn b₀ b₁ φ] at hlast
  rw [hsum_top _ fun j hj ↦ by rw [hkill j hj, zero_mul]] at hlast
  have hlast_eq : b₀ * P * (Real.sin (φ ⟨n - 3, by omega⟩) * y +
      Real.sin (φ ⟨n - 2, by omega⟩) * z) = 0 := by
    have h1 : (⟨n - 3, by omega⟩ : Fin n).1 < n - 2 := by simp; omega
    have h2 : ¬ ((⟨n - 2, by omega⟩ : Fin n).1 < n - 2) := by simp
    have h3 : ¬ ((⟨n - 1, by omega⟩ : Fin n).1 < n - 2) := by simp; omega
    have h4 : (⟨n - 1, by omega⟩ : Fin n).1 ≠ n - 2 := by simp; omega
    simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, zero_add] at hlast
    linarith [hlast]
  have hsin3 : Real.sin (φ ⟨n - 3, by omega⟩) * y + Real.sin (φ ⟨n - 2, by omega⟩) * z = 0 :=
    (mul_eq_zero.mp hlast_eq).resolve_left (mul_ne_zero hb₀ hP)
  have hdet := trig_det_ne_zero (hφ ⟨n - 3, by omega⟩).1 (hφ ⟨n - 3, by omega⟩).2
    (hφ ⟨n - 2, by omega⟩).1 (hφ ⟨n - 2, by omega⟩).2 hdiff
  obtain ⟨hx, hy, hz⟩ := solve_trig_2x2_of_det_ne_zero hsum3 hcos3 hsin3 hdet
  intro i
  by_cases hi1 : i.1 < n - 3
  · exact hkill i hi1
  · have hi_ge : i.1 = n - 3 ∨ i.1 = n - 2 ∨ i.1 = n - 1 := by omega
    rcases hi_ge with h | h | h
    · convert hx using 1; exact congrArg c (Fin.ext h)
    · convert hy using 1; exact congrArg c (Fin.ext h)
    · convert hz using 1; exact congrArg c (Fin.ext h)

/-- Unified small-angle frame `vecRecFrame` for any `n ≥ 3` (`ε = min (δ'/2) (π/4)`). -/
def vecRecFrame {n : ℕ} (hn : 3 ≤ n) (b₀ b₁ δ' : ℝ) : Fin n → SpaceVec n :=
  let ε : ℝ := min (δ' / 2) (Real.pi / 4)
  if h4 : 4 ≤ n then
    let φ : Fin (n - 1) → ℝ := fun j ↦ if j.1 = n - 2 then -ε else ε
    vecRecFrameN h4 b₀ b₁ φ
  else
    fun i ↦ WithLp.toLp 2 fun k : Fin n ↦
      vecRecFrame3 b₀ b₁ ε (-ε) ⟨i.1, by omega⟩ ⟨k.1, by omega⟩

theorem norm_vecRecFrame {n : ℕ} (hn : 3 ≤ n) {b₀ b₁ : ℝ} (hb : b₀ ^ 2 + b₁ ^ 2 = 1) (δ' : ℝ)
    (i : Fin n) :
    ‖vecRecFrame hn b₀ b₁ δ' i‖ = 1 := by
  by_cases h4 : 4 ≤ n
  · simp only [vecRecFrame, h4, ↓reduceDIte]
    exact norm_vecRecFrameN h4 hb _ i
  · have hn3 : n = 3 := by omega
    subst hn3
    simp only [vecRecFrame, show ¬ (4 ≤ 3) by decide, ↓reduceDIte]
    exact norm_vecRecFrame3 hb _ _ i

theorem vecRecFrame_coord_one {n : ℕ} (hn : 3 ≤ n) (b₀ b₁ δ' : ℝ) (i : Fin n) :
    vecRecFrame hn b₀ b₁ δ' i ⟨1, by omega⟩ = b₁ := by
  by_cases h4 : 4 ≤ n
  · simp only [vecRecFrame, h4, ↓reduceDIte]
    exact vecRecFrameN_coord_one h4 b₀ b₁ _ i
  · have hn3 : n = 3 := by omega
    subst hn3
    simp only [vecRecFrame, show ¬ (4 ≤ 3) by decide, ↓reduceDIte]
    exact vecRecFrame3_coord_one b₀ b₁ _ _ i

theorem vecRecFrame_coord_zero {n : ℕ} (hn : 3 ≤ n) (b₀ b₁ δ' : ℝ) (i : Fin n) :
    vecRecFrame hn b₀ b₁ δ' i ⟨0, by omega⟩ =
      if i.1 = 0 then b₀ else b₀ * Real.cos (min (δ' / 2) (Real.pi / 4)) := by
  by_cases h4 : 4 ≤ n
  · simp only [vecRecFrame, h4, ↓reduceDIte]
    rw [vecRecFrameN_coord_zero]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]
      have hne : (⟨0, by omega⟩ : Fin (n - 1)).1 ≠ n - 2 := by simp; omega
      simp [hne]
  · have hn3 : n = 3 := by omega
    subst hn3
    simp only [vecRecFrame, show ¬ (4 ≤ 3) by decide, ↓reduceDIte]
    fin_cases i <;> simp [vecRecFrame3]

theorem vecRecFrame_dist_lt {n : ℕ} (hn : 3 ≤ n) {b₀ b₁ δ' : ℝ} (hb : b₀ ^ 2 + b₁ ^ 2 = 1)
    (hδ' : 0 < δ') (i : Fin n) :
    ‖vecRecFrame hn b₀ b₁ δ' i -
      (b₀ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        b₁ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))‖ < δ' := by
  let b : SpaceVec n :=
    b₀ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      b₁ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  let ε : ℝ := min (δ' / 2) (Real.pi / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ') (by positivity)
  have hε_le : ε ≤ δ' / 2 := min_le_left _ _
  have hw_norm : ‖vecRecFrame hn b₀ b₁ δ' i‖ = 1 := norm_vecRecFrame hn hb δ' i
  have hb_sq : ‖b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    rw [← Finset.add_sum_erase (Finset.univ.erase _) _
      (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
    have hb0 : b ⟨0, by omega⟩ = b₀ := by simp [b, h01]
    have hb1 : b ⟨1, by omega⟩ = b₁ := by simp [b, h01.symm]
    have hrest : (∑ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, (b k) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hk0 : k ≠ ⟨0, by omega⟩ := hk.2.1
      have hk1 : k ≠ ⟨1, by omega⟩ := hk.1
      simp [b, hk0, hk1]
    rw [hb0, hb1, hrest, add_zero]
    exact hb
  have hinner : ⟪vecRecFrame hn b₀ b₁ δ' i, b⟫_ℝ =
      vecRecFrame hn b₀ b₁ δ' i ⟨0, by omega⟩ * b₀ +
        vecRecFrame hn b₀ b₁ δ' i ⟨1, by omega⟩ * b₁ := by
    dsimp only [b]
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  have hsq : ‖vecRecFrame hn b₀ b₁ δ' i - b‖ ^ 2 ≤ ε ^ 2 := by
    rw [norm_sub_sq_real, hw_norm, one_pow, hb_sq, hinner,
      vecRecFrame_coord_zero hn b₀ b₁ δ' i, vecRecFrame_coord_one hn b₀ b₁ δ' i]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]
      have h0 : 1 - 2 * (b₀ * b₀ + b₁ * b₁) + 1 = 0 := by linarith
      rw [h0]
      exact sq_nonneg ε
    · simp only [hi0, ↓reduceIte]
      have h1 : 1 - 2 * (b₀ * Real.cos ε * b₀ + b₁ * b₁) + 1 = 2 * b₀ ^ 2 * (1 - Real.cos ε) := by
        linarith
      have hcos : 1 - Real.cos ε = 2 * Real.sin (ε / 2) ^ 2 := by
        have he : ε = 2 * (ε / 2) := by ring
        conv_lhs => rw [he, Real.cos_two_mul, Real.cos_sq']
        ring
      have hsin : Real.sin (ε / 2) ^ 2 ≤ (ε / 2) ^ 2 := by
        have ha := Real.abs_sin_le_abs (x := ε / 2)
        have hsq' : |Real.sin (ε / 2)| ^ 2 ≤ |ε / 2| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        simpa [sq_abs] using hsq'
      have hb₀_le : b₀ ^ 2 ≤ 1 := by linarith [sq_nonneg b₁]
      rw [h1, hcos]
      calc 2 * b₀ ^ 2 * (2 * Real.sin (ε / 2) ^ 2)
          ≤ 2 * 1 * (2 * (ε / 2) ^ 2) := by nlinarith [sq_nonneg b₀, sq_nonneg (Real.sin (ε / 2))]
        _ = ε ^ 2 := by ring
  have hle : ‖vecRecFrame hn b₀ b₁ δ' i - b‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) hε_pos.le).mp hsq
  linarith

theorem vecRecFrame_mem_sphereBall {n : ℕ} (hn : 3 ≤ n) {ω₀ : SpaceVec n} {δ : ℝ}
    {ζ : Spacetime n} {ω : SpaceVec n} (hstrict : |ζ 0| < ‖spatialPart ζ‖)
    (hω_mem : ω ∈ sphereBall ω₀ δ) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0) (i : Fin n) :
    let R := vecRecRotation hn ζ ω hstrict ((mem_sphereBall_iff ω₀ δ ω).mp hω_mem).1 horth
    let b₁ := -(ζ 0) / ‖spatialPart ζ‖
    let b₀ := Real.sqrt (1 - b₁ ^ 2)
    let δ' := δ - ‖ω - ω₀‖
    R.symm (vecRecFrame hn b₀ b₁ δ' i) ∈ sphereBall ω₀ δ := by
  intro R b₁ b₀ δ'
  obtain ⟨hω_norm, hω_dist⟩ := (mem_sphereBall_iff ω₀ δ ω).mp hω_mem
  have hδ' : 0 < δ' := sub_pos.mpr hω_dist
  have hb : b₀ ^ 2 + b₁ ^ 2 = 1 := (vecRec_orth_vectors hstrict hω_norm horth).2.2.2.1
  rw [mem_sphereBall_iff]
  refine ⟨?_, ?_⟩
  · rw [R.symm.norm_map, norm_vecRecFrame hn hb δ' i]
  · have hRω : R ω = b₀ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        b₁ • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) :=
      vecRecRotation_apply_omega hn ζ ω hstrict hω_norm horth
    have hdist1 : ‖R.symm (vecRecFrame hn b₀ b₁ δ' i) - ω‖ < δ' := by
      have hinv : R.symm (vecRecFrame hn b₀ b₁ δ' i) - ω =
          R.symm (vecRecFrame hn b₀ b₁ δ' i - R ω) := by
        rw [map_sub, R.symm_apply_apply]
      rw [hinv, R.symm.norm_map, hRω]
      exact vecRecFrame_dist_lt hn hb hδ' i
    have htri : ‖R.symm (vecRecFrame hn b₀ b₁ δ' i) - ω₀‖ ≤
        ‖R.symm (vecRecFrame hn b₀ b₁ δ' i) - ω‖ + ‖ω - ω₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ ω _
    linarith

theorem vecRecFrame_orth {n : ℕ} (hn : 3 ≤ n) {ζ : Spacetime n} {ω : SpaceVec n}
    (hstrict : |ζ 0| < ‖spatialPart ζ‖) (hω : ‖ω‖ = 1) (horth : ⟪ζ, lightDir 1 ω⟫_ℝ = 0)
    (δ' : ℝ) (i : Fin n) :
    let R := vecRecRotation hn ζ ω hstrict hω horth
    let M := spacetimeBlockIso R
    let b₁ := -(ζ 0) / ‖spatialPart ζ‖
    let b₀ := Real.sqrt (1 - b₁ ^ 2)
    ⟪M ζ, lightDir 1 (vecRecFrame hn b₀ b₁ δ' i)⟫_ℝ = 0 := by
  intro R M b₁ b₀
  have hz_pos : 0 < ‖spatialPart ζ‖ := lt_of_le_of_lt (abs_nonneg _) hstrict
  rw [real_inner_comm, inner_lightDir_eq_spatial, spacetimeBlockIso_apply, lightDir_apply_zero,
    spatialPart_lightDir, vecRecRotation_apply_spatial hn ζ ω hstrict hω horth,
    inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul, vecRecFrame_coord_one hn b₀ b₁ δ' i]
  dsimp only [b₁]
  field_simp [hz_pos.ne']
  ring

theorem linearIndependent_vecRecFrame {n : ℕ} (hn : 3 ≤ n) {b₀ b₁ δ' : ℝ}
    (hb₀ : b₀ ≠ 0) (hδ' : 0 < δ') :
    LinearIndependent ℝ (fun i : Fin n ↦ lightDir 1 (vecRecFrame hn b₀ b₁ δ' i)) := by
  let ε : ℝ := min (δ' / 2) (Real.pi / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ') (by positivity)
  have hε_lt : ε < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hε_Ioo : ε ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hneg_Ioo : -ε ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  by_cases h4 : 4 ≤ n
  · simp only [vecRecFrame, h4, ↓reduceDIte]
    refine linearIndependent_vecRecFrameN h4 b₁ hb₀ ?_ ?_
    · intro r
      split_ifs
      · exact ⟨hneg_Ioo, neg_ne_zero.mpr hε_pos.ne'⟩
      · exact ⟨hε_Ioo, hε_pos.ne'⟩
    · have hne : (⟨n - 3, by omega⟩ : Fin (n - 1)).1 ≠ n - 2 := by simp; omega
      simp only [hne, ↓reduceIte]
      linarith
  · have hn3 : n = 3 := by omega
    subst hn3
    simp only [vecRecFrame, show ¬ (4 ≤ 3) by decide, ↓reduceDIte]
    exact linearIndependent_vecRecFrame3 b₁ hb₀ hε_Ioo hε_pos.ne' hneg_Ioo
      (neg_ne_zero.mpr hε_pos.ne') (by linarith)

end SphericalFrames

end Papers.arxiv_2510_18450
