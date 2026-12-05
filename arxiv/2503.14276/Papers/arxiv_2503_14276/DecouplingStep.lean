module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkeun Oh, "On decoupling and
   restriction estimates", arXiv:2503.14276 (arXiv:2503.14276v1),
   https://arxiv.org/abs/2503.14276, DOI: https://doi.org/10.1017/s030500412510145x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14276.SliceDecoupling
import PaperLib.Analysis.Fourier.HyperbolicParaboloid.BoxProjection

/-!
# Parabolic Rescaling and Single-Step Decoupling (Lemma 2.2)

Formalization of the affine parabolic rescaling (`shearCLE`, `parabDilCLE`) and Lemma 2.2
(`\label{0224.lem22}`, `\eqref{0224.lem225}`) of `arXiv:2503.14276v1`.

## Main declarations

* `Papers.arxiv_2503_14276.shearCLE`: the linear shear part of the parabolic affine change of
  variables `L(ξ) = (ξ' + c, ξ_{2d - 1} + P(c) + ξ' · ∇P(c))`.
* `Papers.arxiv_2503_14276.parabDilCLE`: the anisotropic parabolic dilation
  `L_1(ξ) = (s • ξ', s^2 * ξ_{2d - 1})`.
* `Papers.arxiv_2503_14276.lemTauPreimage_subset`: exact inclusion of the preimage of
  `τ ∈ Γ_α(R⁻¹)` under `L ∘ L_1` into `[0, R^{a₂ - a₁}]^m × 𝓝_{ℋ_{v_R}^m}(K_m R^{2a₂ - 2a₁})`,
  with the sharp dimension-dependent vertical radius `K_m = m + 1 + 3 √(2 m)`.
* `lemma_2_2_for`, `lemma_2_2`: Lemma 2.2 refining `α = (a₁, ..., a₁, a₂, ..., a₂)` to
  `β = (a₁, ..., a₁, 2 a₁ - a₂, ..., 2 a₁ - a₂)` with constant independent of `τ, a₁, a₂, R, F`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14276v1`), Section 2:
* Lemma 2.2, equation `\eqref{0224.lem225}`, and equations `(2.8)`–`(2.16)`.

## Formalization Notes

* `main.tex:409` (`16 R⁻¹`) and `main.tex:439` (`10 R^{2a₂ - 1}`) are false for large dimension `d`;
  this file proves the sharp `(1 + 3 √(2 m)) R⁻¹` and `K_m R^{2a₂ - 2a₁}` bounds (see
  `Errata.lean` and `README.md`).
* `main.tex:413` writes `L₁ L(ξ)` instead of `L (L₁ ξ)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2503_14276

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Linear shear and parabolic dilation equivalences -/

private def shearLinMap {d : ℕ} (v : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun ξ := hpSnoc (hpHorizProj ξ) (hpLastCoord ξ + ⟪hpHorizProj ξ, hpGradQuad v c⟫)
  map_add' ξ η := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [hpLastCoord_apply, inner_add_left]; ring
  map_smul' r ξ := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [hpLastCoord_apply, inner_smul_left]; ring

private def shearLinEquiv {d : ℕ} (v : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toLinearMap := shearLinMap v c
  invFun ξ := hpSnoc (hpHorizProj ξ) (hpLastCoord ξ - ⟪hpHorizProj ξ, hpGradQuad v c⟫)
  left_inv ξ := by
    change hpSnoc (hpHorizProj (shearLinMap v c ξ))
      (hpLastCoord (shearLinMap v c ξ) - ⟪hpHorizProj (shearLinMap v c ξ), hpGradQuad v c⟫) = ξ
    simp [shearLinMap]
  right_inv ξ := by
    change hpSnoc (hpHorizProj _) (_ + _) = ξ
    simp

/-- Continuous linear shear `ξ ↦ hpSnoc (hpHorizProj ξ) (hpLastCoord ξ + ⟪hpHorizProj ξ, ∇Q_v(c)⟫)`
on `EuclideanSpace ℝ (Fin (d + 1))` (linear part of `L` in `main.tex:404`). -/
def shearCLE {d : ℕ} (v : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (shearLinEquiv v c).toContinuousLinearEquiv

@[simp, grind =] theorem shearCLE_hpHorizProj {d : ℕ} (v : Fin d → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    hpHorizProj (shearCLE v c ξ) = hpHorizProj ξ := by
  change hpHorizProj (shearLinMap v c ξ) = _
  simp [shearLinMap]

@[simp, grind =] theorem shearCLE_hpLastCoord {d : ℕ} (v : Fin d → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    hpLastCoord (shearCLE v c ξ) = hpLastCoord ξ + ⟪hpHorizProj ξ, hpGradQuad v c⟫ := by
  change hpLastCoord (shearLinMap v c ξ) = _
  simp [shearLinMap]

private def parabDilLinMap (d : ℕ) (s : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun ξ := hpSnoc (s • hpHorizProj ξ) (s ^ 2 * hpLastCoord ξ)
  map_add' ξ η := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [hpLastCoord_apply]; ring
  map_smul' r ξ := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [hpLastCoord_apply] <;> ring

private def parabDilLinEquiv (d : ℕ) {s : ℝ} (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toLinearMap := parabDilLinMap d s
  invFun ξ := hpSnoc (s⁻¹ • hpHorizProj ξ) ((s⁻¹) ^ 2 * hpLastCoord ξ)
  left_inv ξ := by
    change hpSnoc (s⁻¹ • hpHorizProj (parabDilLinMap d s ξ))
      ((s⁻¹) ^ 2 * hpLastCoord (parabDilLinMap d s ξ)) = ξ
    simp only [parabDilLinMap, LinearMap.coe_mk, AddHom.coe_mk, hpHorizProj_hpSnoc,
      hpLastCoord_hpSnoc, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_mul,
      hpSnoc_hpHorizProj_hpLastCoord]
  right_inv ξ := by
    change hpSnoc (s • _) (s ^ 2 * _) = ξ
    simp only [hpHorizProj_hpSnoc, hpLastCoord_hpSnoc, smul_smul, mul_inv_cancel₀ hs, one_smul]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_mul,
      hpSnoc_hpHorizProj_hpLastCoord]

/-- Anisotropic parabolic dilation `L_1(ξ) = (s • ξ', s^2 ξ_{d+1})` as a continuous linear
equivalence on `EuclideanSpace ℝ (Fin (d + 1))` for `s ≠ 0` (`main.tex:413`). -/
def parabDilCLE (d : ℕ) {s : ℝ} (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (parabDilLinEquiv d hs).toContinuousLinearEquiv

@[simp, grind =] theorem parabDilCLE_hpHorizProj (d : ℕ) {s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    hpHorizProj (parabDilCLE d hs ξ) = s • hpHorizProj ξ := by
  change hpHorizProj (parabDilLinMap d s ξ) = _
  simp [parabDilLinMap]

@[simp, grind =] theorem parabDilCLE_hpLastCoord (d : ℕ) {s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    hpLastCoord (parabDilCLE d hs ξ) = s ^ 2 * hpLastCoord ξ := by
  change hpLastCoord (parabDilLinMap d s ξ) = _
  simp [parabDilLinMap]

/-- Exact parabolic invariance of vertical distance under
`ξ ↦ shearCLE v c₀ (parabDilCLE d hs ξ) + hpLift v c₀`. -/
theorem lemTauAffine_sub_hpQuadForm {d : ℕ} (v : Fin d → ℝ) (c₀ : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ≠ 0) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    let ζ := shearCLE v c₀ (parabDilCLE d hs ξ) + hpLift v c₀
    hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ) =
      s ^ 2 * (hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)) := by
  intro ζ
  have hhor : hpHorizProj ζ = s • hpHorizProj ξ + c₀ := by
    dsimp only [ζ]
    rw [map_add, shearCLE_hpHorizProj, parabDilCLE_hpHorizProj, hpHorizProj_hpLift]
  have hlast : hpLastCoord ζ =
      s ^ 2 * hpLastCoord ξ + ⟪s • hpHorizProj ξ, hpGradQuad v c₀⟫ + hpQuadForm v c₀ := by
    dsimp only [ζ]
    rw [map_add, shearCLE_hpLastCoord, parabDilCLE_hpLastCoord, parabDilCLE_hpHorizProj,
      hpLastCoord_hpLift]
  rw [hlast, hhor, hpQuadForm_add_eq, hpQuadForm_smul]
  ring

/-! ### Preimage geometry for `τ ∈ Γ_α(R⁻¹)` under `L ∘ L_1` -/

private noncomputable def lemVerticalConst (m : ℕ) : ℝ :=
  (m : ℝ) + 1 + 3 * Real.sqrt (2 * m)

private theorem lemVerticalConst_ge_one {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ lemVerticalConst m := by
  dsimp only [lemVerticalConst]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [Real.sqrt_nonneg (2 * m)]

/-- Preimage containment for `τ = hpGridPiece v (blockScaleVec a₁ a₂) R c` under the parabolic
rescaling `ξ ↦ (parabDilCLE (2*m) hs).trans (shearCLE v c₀) ξ + hpLift v c₀`: the left `m`
variables lie in `[0, R^{a₂ - a₁}]^m`, while the right `m + 1` variables lie in
`hpNbhd (rightSignBlock v) (lemVerticalConst m * R^{2a₂ - 2a₁})`. -/
theorem lemTauPreimage_subset {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ} (hv : IsSignVec v)
    {a₁ a₂ R : ℝ} (ha₁ : a₁ ≤ 1 / 2) (hR : 1 ≤ R)
    (c : Fin (2 * m) → ℤ) {ξ : EuclideanSpace ℝ (Fin (2 * m + 1))} :
    let α := blockScaleVec (m := m) a₁ a₂
    let c₀ : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun k ↦ (c k : ℝ) * R ^ (-α k)
    let hs : R ^ (-a₂) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _).ne'
    let A := (parabDilCLE (2 * m) hs).trans (shearCLE v c₀)
    let b := hpLift v c₀
    A ξ + b ∈ hpGridPiece v α R c →
      hpSplitLeft ξ ∈ hpGridBox (fun _ : Fin m ↦ a₁ - a₂) R 0 ∧
      hpSplitRight ξ ∈
        hpNbhd (rightSignBlock v)
          (((m : ℝ) + 1 + 3 * Real.sqrt (2 * m)) * R ^ (2 * a₂ - 2 * a₁)) := by
  intro α c₀ hs A b hmem
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hpow_a2_inv : R ^ (-a₂) * R ^ a₂ = 1 := by
    rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
  let ζ := A ξ + b
  have hhor_ζ : hpHorizProj ζ = R ^ (-a₂) • hpHorizProj ξ + c₀ := by
    dsimp only [ζ, A, b]
    rw [map_add, ContinuousLinearEquiv.trans_apply, shearCLE_hpHorizProj, parabDilCLE_hpHorizProj,
      hpHorizProj_hpLift]
  obtain ⟨hbox, hnbhd⟩ := mem_hpGridPiece_iff.mp hmem
  have hleft : hpSplitLeft ξ ∈ hpGridBox (fun _ : Fin m ↦ a₁ - a₂) R 0 := by
    intro i
    have hci := hbox (leftBlockIdx i)
    have hα_L : α (leftBlockIdx i) = a₁ := blockScaleVec_left a₁ a₂ i
    have hcoord : ζ (leftBlockIdx i).castSucc =
        R ^ (-a₂) * hpSplitLeft ξ i + (c (leftBlockIdx i) : ℝ) * R ^ (-a₁) := by
      have hh := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * m)) ↦ u (leftBlockIdx i)) hhor_ζ
      simpa only [hpHorizProj_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hpSplitLeft_apply, c₀, hα_L] using hh
    have hbox_L := hci
    rw [hpHorizProj_apply, hcoord, hα_L, Set.mem_Icc] at hbox_L
    have hmul_pos : R ^ (-a₂) * hpSplitLeft ξ i ∈ Set.Icc 0 (R ^ (-a₁)) :=
      ⟨by linarith [hbox_L.1], by linarith [hbox_L.2]⟩
    have hprod : R ^ (-a₁) * R ^ a₂ = R ^ (-(a₁ - a₂)) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hL_ge : 0 ≤ hpSplitLeft ξ i := by
      have h0 := mul_le_mul_of_nonneg_right hmul_pos.1 (Real.rpow_pos_of_pos hR_pos a₂).le
      rwa [zero_mul, mul_assoc, mul_comm (hpSplitLeft ξ i) (R ^ a₂), ← mul_assoc, hpow_a2_inv,
        one_mul] at h0
    have hL_le : hpSplitLeft ξ i ≤ R ^ (-(a₁ - a₂)) := by
      have h1 := mul_le_mul_of_nonneg_right hmul_pos.2 (Real.rpow_pos_of_pos hR_pos a₂).le
      rwa [mul_assoc, mul_comm (hpSplitLeft ξ i) (R ^ a₂), ← mul_assoc, hpow_a2_inv, one_mul,
        hprod] at h1
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul, Set.mem_Icc]
    exact ⟨hL_ge, hL_le⟩
  have hright_cube : hpHorizProj (hpSplitRight ξ) ∈ hpUnitCube m := by
    intro i
    have hci := hbox (rightBlockIdx i)
    have hα_R : α (rightBlockIdx i) = a₂ := blockScaleVec_right a₁ a₂ i
    have hcoord : ζ (rightBlockIdx i).castSucc =
        R ^ (-a₂) * (hpHorizProj (hpSplitRight ξ) i) + (c (rightBlockIdx i) : ℝ) * R ^ (-a₂) := by
      have hh := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * m)) ↦ u (rightBlockIdx i)) hhor_ζ
      simpa only [hpHorizProj_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hpSplitRight_castSucc, c₀, hα_R] using hh
    have hbox_R := hci
    rw [hpHorizProj_apply, hcoord, hα_R, Set.mem_Icc] at hbox_R
    have hmul_R : R ^ (-a₂) * hpHorizProj (hpSplitRight ξ) i ∈ Set.Icc 0 (R ^ (-a₂)) :=
      ⟨by linarith [hbox_R.1], by linarith [hbox_R.2]⟩
    have hR_ge : 0 ≤ hpHorizProj (hpSplitRight ξ) i := by
      have h0 := mul_le_mul_of_nonneg_right hmul_R.1 (Real.rpow_pos_of_pos hR_pos a₂).le
      rwa [zero_mul, mul_assoc, mul_comm _ (R ^ a₂), ← mul_assoc, hpow_a2_inv, one_mul] at h0
    have hR_le : hpHorizProj (hpSplitRight ξ) i ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hmul_R.2 (Real.rpow_pos_of_pos hR_pos a₂).le
      rwa [mul_assoc, mul_comm _ (R ^ a₂), ← mul_assoc, hpow_a2_inv, one_mul] at h1
    exact ⟨hR_ge, hR_le⟩
  have hvert_ζ : |hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ)| ≤
      (1 + 3 * Real.sqrt (2 * m)) * R⁻¹ := by
    have hbound := abs_sub_hpQuadForm_le_of_mem_hpNbhd (m := 2 * m) hv (inv_le_one_of_one_le₀ hR)
      hnbhd
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound
  have hsub_eq := lemTauAffine_sub_hpQuadForm v c₀ hs ξ
  change hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ) =
      (R ^ (-a₂)) ^ 2 * (hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)) at hsub_eq
  have hpow2_eq : (R ^ (-a₂)) ^ 2 = R ^ (-2 * a₂) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; push_cast; ring
  have hpow2_inv : R ^ (2 * a₂) * R ^ (-2 * a₂) = 1 := by
    rw [← Real.rpow_add hR_pos, show 2 * a₂ + -2 * a₂ = 0 by ring, Real.rpow_zero]
  have hvert_ξ : |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)| ≤
      (1 + 3 * Real.sqrt (2 * m)) * R ^ (2 * a₂ - 2 * a₁) := by
    rw [hsub_eq, hpow2_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR_pos _)] at hvert_ζ
    have hmul := mul_le_mul_of_nonneg_left hvert_ζ (Real.rpow_pos_of_pos hR_pos (2 * a₂)).le
    rw [← mul_assoc, hpow2_inv, one_mul] at hmul
    have hRinv : R ^ (2 * a₂) * ((1 + 3 * Real.sqrt (2 * m)) * R⁻¹) =
        (1 + 3 * Real.sqrt (2 * m)) * R ^ (2 * a₂ - 1) := by
      rw [← Real.rpow_neg_one R,
        show R ^ (2 * a₂) * ((1 + 3 * Real.sqrt (2 * m)) * R ^ (-1 : ℝ)) =
          (1 + 3 * Real.sqrt (2 * m)) * (R ^ (2 * a₂) * R ^ (-1 : ℝ)) by ring,
        ← Real.rpow_add hR_pos, sub_eq_add_neg]
    have hexp_le : 2 * a₂ - 1 ≤ 2 * a₂ - 2 * a₁ := by linarith
    have hrpow_le : R ^ (2 * a₂ - 1) ≤ R ^ (2 * a₂ - 2 * a₁) :=
      Real.rpow_le_rpow_of_exponent_le hR hexp_le
    exact hmul.trans (hRinv.le.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
  have hleft_quad : |hpQuadForm (leftSignBlock v) (hpSplitLeft ξ)| ≤
      (m : ℝ) * R ^ (2 * a₂ - 2 * a₁) := by
    rw [hpQuadForm_def]
    have hL_abs : ∀ i : Fin m, hpSplitLeft ξ i ^ 2 ≤ R ^ (2 * a₂ - 2 * a₁) := by
      intro i
      have hi := hleft i
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul, Set.mem_Icc] at hi
      have hsq : hpSplitLeft ξ i ^ (2 : ℝ) ≤ (R ^ (-(a₁ - a₂))) ^ (2 : ℝ) :=
        Real.rpow_le_rpow hi.1 hi.2 zero_le_two
      rwa [Real.rpow_two, ← Real.rpow_mul hR_pos.le,
        show (-(a₁ - a₂)) * 2 = 2 * a₂ - 2 * a₁ by ring] at hsq
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦
      (?_ : |leftSignBlock v i * hpSplitLeft ξ i ^ 2| ≤ R ^ (2 * a₂ - 2 * a₁))).trans_eq ?_
    · rw [abs_mul, (isSignVec_leftSignBlock hv).abs_eq_one i, one_mul, abs_sq]
      exact hL_abs i
    · simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff_R : |hpLastCoord (hpSplitRight ξ) -
      hpQuadForm (rightSignBlock v) (hpHorizProj (hpSplitRight ξ))| ≤
      ((m : ℝ) + 1 + 3 * Real.sqrt (2 * m)) * R ^ (2 * a₂ - 2 * a₁) := by
    have hsplit_eq : hpLastCoord (hpSplitRight ξ) -
        hpQuadForm (rightSignBlock v) (hpHorizProj (hpSplitRight ξ)) =
        (hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)) +
          hpQuadForm (leftSignBlock v) (hpSplitLeft ξ) := by
      rw [hpLastCoord_hpSplitRight, hpQuadForm_eq_left_add_right v ξ]
      ring
    rw [hsplit_eq]
    calc |(hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)) +
            hpQuadForm (leftSignBlock v) (hpSplitLeft ξ)|
        ≤ |hpLastCoord ξ - hpQuadForm v (hpHorizProj ξ)| +
            |hpQuadForm (leftSignBlock v) (hpSplitLeft ξ)| := abs_add_le _ _
      _ ≤ (1 + 3 * Real.sqrt (2 * m)) * R ^ (2 * a₂ - 2 * a₁) +
            (m : ℝ) * R ^ (2 * a₂ - 2 * a₁) := add_le_add hvert_ξ hleft_quad
      _ = ((m : ℝ) + 1 + 3 * Real.sqrt (2 * m)) * R ^ (2 * a₂ - 2 * a₁) := by ring
  refine ⟨hleft, ?_⟩
  rw [← hpSnoc_hpHorizProj_hpLastCoord (hpSplitRight ξ)]
  exact hpSnoc_mem_hpNbhd_of_abs_le hright_cube hdiff_R

/-! ### Measure-zero pullback and algebraic helpers -/

private theorem measure_preimage_affine_eq_zero {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZm : MeasurableSet Z) (hZ : volume Z = 0) :
    volume ((fun ξ ↦ A ξ + b) ⁻¹' Z) = 0 := by
  have hdetA : (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmapA := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hdetA
  have hadd_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y + b) :=
    (continuous_id.add continuous_const).measurable
  let S : Set (EuclideanSpace ℝ (Fin d)) := (fun y ↦ y + b) ⁻¹' Z
  have hSm : MeasurableSet S := hZm.preimage hadd_meas
  have hS0 : volume S = 0 :=
    ((measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
      b).measure_preimage hZm.nullMeasurableSet).trans hZ
  have hpre : (fun ξ ↦ A ξ + b) ⁻¹' Z = A ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply A.continuous.measurable hSm]
  change (Measure.map (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) volume) S = 0
  rw [hmapA, smul_apply, hS0, smul_eq_mul, mul_zero]

private theorem card_Icc_ceil_sub_one_floor_add_le_const (s r : ℝ) :
    (Finset.Icc ⌈s - 1⌉ ⌊s + r⌋).card ≤ Nat.floor r + 2 := by
  rw [Int.card_Icc]
  have hup : (⌊s + r⌋ : ℝ) ≤ s + r := Int.floor_le (s + r)
  have hlow : s - 1 ≤ (⌈s - 1⌉ : ℝ) := Int.le_ceil (s - 1)
  have hlt_r : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
  have hcast : ((⌊s + r⌋ - ⌈s - 1⌉ : ℤ) : ℝ) < (((Nat.floor r : ℤ) + 2 : ℤ) : ℝ) := by
    push_cast; linarith
  exact Int.toNat_le.mpr (by have := Int.cast_lt.mp hcast; omega)

private theorem card_Icc_ceil_sub_one_floor_add_one_le_three (s : ℝ) :
    (Finset.Icc ⌈s - 1⌉ ⌊s + 1⌋).card ≤ 3 := by
  rw [Int.card_Icc]
  have hup : (⌊s + 1⌋ : ℝ) ≤ s + 1 := Int.floor_le (s + 1)
  have hlow : s - 1 ≤ (⌈s - 1⌉ : ℝ) := Int.le_ceil (s - 1)
  have hcast : ((⌊s + 1⌋ - ⌈s - 1⌉ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by push_cast; linarith
  exact Int.toNat_le.mpr (by have := Int.cast_lt.mp hcast; omega)

private theorem ennreal_rpow_sum_mul {ι : Type*} (s : Finset ι) (d : ℝ≥0∞) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, (d * f i) ^ p) ^ (1 / p) = d * (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hsum : (∑ i ∈ s, (d * f i) ^ p) = d ^ p * ∑ i ∈ s, f i ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ENNReal.mul_rpow_of_nonneg d (f i) hp.le
  rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-! ### Case 1: small scale ratio `R^{2a₁ - 2a₂} ≤ K_m` via grid monotonicity -/

private theorem small_ratio_decoupling_step {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ}
    {p ε' : ℝ} (hp2 : 2 ≤ p) (hε' : 0 < ε')
    {C_mono : ℝ} (hCmono_pos : 0 < C_mono)
    (hmono : ∀ (v' α' β' : Fin (2 * m) → ℝ), (∀ k, α' k ≤ β' k) → ∀ {R : ℝ}, 1 ≤ R →
      ∀ {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1))))},
        HasFourierSupport (hpNbhd v' R⁻¹) f →
        (∑ τ ∈ (hpGridCollection v' α' R).attach,
            eLpNorm (freqProj τ.1 (measurableSet_of_mem_hpGridCollection τ.2) f)
              (ENNReal.ofReal p) volume ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (C_mono * (∏ k : Fin (2 * m), R ^ (β' k - α' k)) ^ (1 - 1 / p)) *
            (∑ θ ∈ (hpGridCollection v' β' R).attach,
              eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) f)
                (ENNReal.ofReal p) volume ^ p) ^ (1 / p))
    {a₁ a₂ R : ℝ} (ha₂₁ : a₂ ≤ a₁) (hR : 1 ≤ R)
    (hsmall : R ^ (2 * a₁ - 2 * a₂) ≤ lemVerticalConst m)
    {τ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))}
    (hτ : τ ∈ hpGridCollection v (blockScaleVec a₁ a₂) R)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))))
    (hF : HasFourierSupport τ F) :
    eLpNorm F (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_mono * (lemVerticalConst m) ^ ((m : ℝ) * (1 - 1 / p)) *
          R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε')) *
        (∑ θ ∈ (hpGridCollection v (blockScaleVec a₁ (2 * a₁ - a₂)) R).attach,
          eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
            (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hKm_ge : 1 ≤ lemVerticalConst m := lemVerticalConst_ge_one hm
  have hF_nbhd : HasFourierSupport (hpNbhd v R⁻¹) F :=
    hF.mono (subset_hpNbhd_of_mem_hpGridCollection hτ)
  let α := blockScaleVec (m := m) a₁ a₂
  let β := blockScaleVec (m := m) a₁ (2 * a₁ - a₂)
  have hαβ : ∀ k : Fin (2 * m), α k ≤ β k := by
    rw [forall_fin_two_mul]
    refine ⟨fun i ↦ by simp [α, β], fun i ↦ by simp [α, β]; linarith⟩
  have hmono_F := hmono v α β hαβ hR hF_nbhd
  have hlhs_eq : (∑ τ' ∈ (hpGridCollection v α R).attach,
        eLpNorm (freqProj τ'.1 (measurableSet_of_mem_hpGridCollection τ'.2) F)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p) =
      eLpNorm F (ENNReal.ofReal p) volume := by
    have hsum_single : (∑ τ' ∈ (hpGridCollection v α R).attach,
          eLpNorm (freqProj τ'.1 (measurableSet_of_mem_hpGridCollection τ'.2) F)
            (ENNReal.ofReal p) volume ^ p) =
        eLpNorm F (ENNReal.ofReal p) volume ^ p := by
      have hterm : ∀ τ' ∈ (hpGridCollection v α R).attach, τ' ≠ ⟨τ, hτ⟩ →
          eLpNorm (freqProj τ'.1 (measurableSet_of_mem_hpGridCollection τ'.2) F)
            (ENNReal.ofReal p) volume ^ p = 0 := by
        intro τ' _ hne
        have hne_set : τ'.1 ≠ τ := fun h ↦ hne (Subtype.ext h)
        have hdisj := volume_inter_eq_zero_of_ne_mem_hpGrid τ'.2 hτ hne_set
        have hzero : freqProj τ'.1 (measurableSet_of_mem_hpGridCollection τ'.2) F = 0 :=
          freqProj_eq_zero_of_disjoint (measurableSet_of_mem_hpGridCollection τ'.2) hF hdisj
        rw [hzero, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume), eLpNorm_zero,
          ENNReal.zero_rpow_of_pos hp_pos]
      rw [Finset.sum_eq_single ⟨τ, hτ⟩ (fun τ' hmem hne ↦ hterm τ' hmem hne)
          (fun hnot ↦ absurd (Finset.mem_attach _ ⟨τ, hτ⟩) hnot)]
      dsimp only
      rw [freqProj_eq_self_of_hasFourierSupport (measurableSet_of_mem_hpGridCollection hτ) hF]
    rw [hsum_single, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hprod_eq : (∏ k : Fin (2 * m), R ^ (β k - α k)) =
      (R ^ (2 * a₁ - 2 * a₂)) ^ (m : ℝ) := by
    rw [prod_fin_two_mul]
    have hL : (∏ i : Fin m, R ^ (β (leftBlockIdx i) - α (leftBlockIdx i))) = 1 := by
      simp [α, β]
    have hR_prod : (∏ i : Fin m, R ^ (β (rightBlockIdx i) - α (rightBlockIdx i))) =
        (R ^ (2 * a₁ - 2 * a₂)) ^ (m : ℝ) := by
      have hsub : ∀ i : Fin m, β (rightBlockIdx i) - α (rightBlockIdx i) = 2 * a₁ - 2 * a₂ :=
        fun i ↦ by simp only [α, β, blockScaleVec_right]; ring
      simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_natCast]
    rw [hL, one_mul, hR_prod]
  have h1p_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
    linarith
  have hpow_le : (∏ k : Fin (2 * m), R ^ (β k - α k)) ^ (1 - 1 / p) ≤
      (lemVerticalConst m) ^ ((m : ℝ) * (1 - 1 / p)) := by
    rw [hprod_eq, ← Real.rpow_mul (Real.rpow_nonneg (zero_lt_one.trans_le hR).le _)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (zero_lt_one.trans_le hR).le _) hsmall
      (mul_nonneg (Nat.cast_nonneg m) h1p_nn)
  have hexp_nn : 0 ≤ (2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε' := by
    have h12 : 0 ≤ 1 / 2 - 1 / p := by
      have := one_div_le_one_div_of_le zero_lt_two hp2
      linarith
    have h2a : 0 ≤ 2 * a₁ - 2 * a₂ := by linarith
    exact add_nonneg (mul_nonneg (mul_nonneg h2a (Nat.cast_nonneg m)) h12) hε'.le
  have hR_ge1 : 1 ≤ R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε') :=
    Real.one_le_rpow hR hexp_nn
  have hconst_le : C_mono * (∏ k : Fin (2 * m), R ^ (β k - α k)) ^ (1 - 1 / p) ≤
      C_mono * (lemVerticalConst m) ^ ((m : ℝ) * (1 - 1 / p)) *
        R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε') := by
    calc C_mono * (∏ k : Fin (2 * m), R ^ (β k - α k)) ^ (1 - 1 / p)
        ≤ C_mono * (lemVerticalConst m) ^ ((m : ℝ) * (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left hpow_le hCmono_pos.le
      _ ≤ (C_mono * (lemVerticalConst m) ^ ((m : ℝ) * (1 - 1 / p))) *
            R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε') :=
          le_mul_of_one_le_right (mul_nonneg hCmono_pos.le
            (Real.rpow_nonneg (zero_le_one.trans hKm_ge) _)) hR_ge1
  rw [hlhs_eq] at hmono_F
  exact hmono_F.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst_le) le_rfl)

/-! ### Case 2 helpers: retiling multiplicity and overlap bounds -/

private theorem large_ratio_retile_sub_card {m : ℕ} {v : Fin (2 * m) → ℝ}
    {a₁ a₂ R : ℝ} (hR : 1 ≤ R) (c : Fin (2 * m) → ℤ)
    {c₀ : EuclideanSpace ℝ (Fin (2 * m))}
    (hc₀ : c₀ = WithLp.toLp 2 fun k ↦ (c k : ℝ) * R ^ (-blockScaleVec a₁ a₂ k))
    {s : ℝ} (hs : s ≠ 0)
    (A : EuclideanSpace ℝ (Fin (2 * m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)))
    (hA : A = (parabDilCLE (2 * m) hs).trans (shearCLE v c₀))
    (hs_val : s = R ^ (-a₂)) (b : EuclideanSpace ℝ (Fin (2 * m + 1))) (hb : b = hpLift v c₀)
    {Rtilde : ℝ}
    (hRt_inv : Rtilde⁻¹ = lemVerticalConst m * R ^ (2 * a₂ - 2 * a₁))
    {γ : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c₂ : Fin m → ℤ)
    (hγ_eq : γ = hpGridPiece (rightSignBlock v) (hpSmallCapExp m) Rtilde c₂)
    (P : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) → Prop) [DecidablePred P]
    (hP : ∀ θ, P θ → (((fun ξ ↦ A ξ + b) ⁻¹' θ) ∩ ((hpSplitRight ⁻¹' γ) ∩
      ((fun ξ ↦ A ξ + b) ⁻¹' hpGridPiece v (blockScaleVec a₁ a₂) R c))).Nonempty) :
    ((hpGridCollection v (blockScaleVec a₁ (2 * a₁ - a₂)) R).filter P).card ≤
      3 ^ m * (Nat.floor (lemVerticalConst m) + 2) ^ m := by
  classical
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let K_m : ℝ := lemVerticalConst m
  let α := blockScaleVec (m := m) a₁ a₂
  let β := blockScaleVec (m := m) a₁ (2 * a₁ - a₂)
  have hpow_2a : R ^ (2 * a₁ - 2 * a₂) * R ^ (2 * a₂ - 2 * a₁) = 1 := by
    rw [← Real.rpow_add hR_pos, show (2 * a₁ - 2 * a₂) + (2 * a₂ - 2 * a₁) = 0 by ring,
      Real.rpow_zero]
  have hpow_a1 : R ^ (-a₁) * R ^ a₁ = 1 := by
    rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
  have hpow_a2_2a1 : R ^ (-a₂) * R ^ (2 * a₁ - a₂) = R ^ (2 * a₁ - 2 * a₂) := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hpow_βR : R ^ (-(2 * a₁ - a₂)) * R ^ (2 * a₁ - a₂) = 1 := by
    rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
  let leftSet : Fin m → Finset ℤ :=
    fun i ↦ Finset.Icc (c (leftBlockIdx i) - 1) (c (leftBlockIdx i) + 1)
  let rightSet : Fin m → Finset ℤ := fun i ↦
    let w := (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂) + (c₂ i : ℝ) * K_m
    Finset.Icc ⌈w - 1⌉ ⌊w + K_m⌋
  let J_M : Finset (Fin (2 * m) → ℤ) :=
    Fintype.piFinset (finTwoMulCases (P := fun _ ↦ Finset ℤ) leftSet rightSet)
  have hsub_img :
      ((hpGridCollection v β R).filter P) ⊆ J_M.image (hpGridPiece v β R) := by
    intro θ hθ
    obtain ⟨hθ𝓥, hPθ⟩ := Finset.mem_filter.mp hθ
    obtain ⟨ξ, hξV, hξS, hξE⟩ := hP θ hPθ
    obtain ⟨d, _, rfl⟩ := (mem_hpGridCollection_iff hR_pos).mp hθ𝓥
    refine Finset.mem_image.mpr ⟨d, Fintype.mem_piFinset.mpr ?_, rfl⟩
    rw [forall_fin_two_mul]
    let ζ := A ξ + b
    have hhor_ζ : hpHorizProj ζ = R ^ (-a₂) • hpHorizProj ξ + c₀ := by
      dsimp only [ζ]; rw [hA, hb, map_add, ContinuousLinearEquiv.trans_apply,
        shearCLE_hpHorizProj, parabDilCLE_hpHorizProj, hpHorizProj_hpLift, hs_val]
    have hbox_E := (mem_hpGridPiece_iff.mp hξE).1
    have hbox_V := (mem_hpGridPiece_iff.mp hξV).1
    have hS_box := (mem_hpGridPiece_iff.mp (hγ_eq ▸ hξS)).1
    constructor
    · intro i
      simp only [finTwoMulCases_left, leftSet, Finset.mem_Icc]
      have hcL := hbox_E (leftBlockIdx i)
      have hdL := hbox_V (leftBlockIdx i)
      have hαL : blockScaleVec a₁ a₂ (leftBlockIdx i) = a₁ := blockScaleVec_left a₁ a₂ i
      have hβL : β (leftBlockIdx i) = a₁ := blockScaleVec_left a₁ (2 * a₁ - a₂) i
      rw [hαL, Set.mem_Icc] at hcL
      rw [hβL, Set.mem_Icc] at hdL
      have hpos : 0 < R ^ a₁ := Real.rpow_pos_of_pos hR_pos a₁
      have h1' := mul_le_mul_of_nonneg_right (hcL.1.trans hdL.2) hpos.le
      have h2' := mul_le_mul_of_nonneg_right (hdL.1.trans hcL.2) hpos.le
      simp only [mul_assoc, hpow_a1, mul_one] at h1' h2'
      have h1i : c (leftBlockIdx i) ≤ d (leftBlockIdx i) + 1 := by exact_mod_cast h1'
      have h2i : d (leftBlockIdx i) ≤ c (leftBlockIdx i) + 1 := by exact_mod_cast h2'
      omega
    · intro i
      simp only [finTwoMulCases_right, rightSet, Finset.mem_Icc]
      have hdR := hbox_V (rightBlockIdx i)
      have hβR : β (rightBlockIdx i) = 2 * a₁ - a₂ := blockScaleVec_right a₁ (2 * a₁ - a₂) i
      have hcoord : hpHorizProj ζ (rightBlockIdx i) =
          R ^ (-a₂) * (hpSplitRight ξ i.castSucc + (c (rightBlockIdx i) : ℝ)) := by
        have hh := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * m)) ↦ u (rightBlockIdx i)) hhor_ζ
        simp only [hpHorizProj_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hc₀, blockScaleVec_right] at hh
        rw [hpHorizProj_apply, hpSplitRight_castSucc, hh]; ring
      rw [hcoord, hβR, Set.mem_Icc] at hdR
      have hpos_2a : 0 < R ^ (2 * a₁ - a₂) := Real.rpow_pos_of_pos hR_pos _
      have hd_lo := mul_le_mul_of_nonneg_right hdR.1 hpos_2a.le
      have hd_hi := mul_le_mul_of_nonneg_right hdR.2 hpos_2a.le
      simp only [mul_assoc, hpow_βR, mul_one] at hd_lo hd_hi
      have hexp_mul : R ^ (-a₂) * ((hpSplitRight ξ i.castSucc + (c (rightBlockIdx i) : ℝ)) *
          R ^ (2 * a₁ - a₂)) =
          (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂) +
            hpSplitRight ξ i.castSucc * R ^ (2 * a₁ - 2 * a₂) := by
        rw [mul_comm (R ^ (-a₂)), mul_assoc, mul_comm (R ^ (2 * a₁ - a₂)) (R ^ (-a₂)),
          hpow_a2_2a1]; ring
      rw [hexp_mul] at hd_lo hd_hi
      rw [hpSplitRight_castSucc] at hd_lo hd_hi
      have hsR := hS_box i
      simp only [hpHorizProj_apply, hpSplitRight_castSucc, hpSmallCapExp_apply,
        Real.rpow_neg_one, hRt_inv, Set.mem_Icc] at hsR
      have hpos_2aa : 0 < R ^ (2 * a₁ - 2 * a₂) := Real.rpow_pos_of_pos hR_pos _
      have hs_lo := mul_le_mul_of_nonneg_right hsR.1 hpos_2aa.le
      have hs_hi := mul_le_mul_of_nonneg_right hsR.2 hpos_2aa.le
      simp only [mul_assoc] at hs_lo hs_hi
      rw [mul_comm (R ^ (2 * a₂ - 2 * a₁)), hpow_2a, mul_one] at hs_lo hs_hi
      exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  calc _ ≤ (J_M.image (hpGridPiece v β R)).card := Finset.card_le_card hsub_img
    _ ≤ J_M.card := Finset.card_image_le
    _ = ∏ k : Fin (2 * m),
          Finset.card (finTwoMulCases (P := fun _ ↦ Finset ℤ) leftSet rightSet k) :=
        Fintype.card_piFinset _
    _ = (∏ i : Fin m, (leftSet i).card) * (∏ i : Fin m, (rightSet i).card) := by
        rw [prod_fin_two_mul]; simp only [finTwoMulCases_left, finTwoMulCases_right]
    _ ≤ (∏ _i : Fin m, 3) * (∏ _i : Fin m, (Nat.floor K_m + 2)) := by
        refine Nat.mul_le_mul (Finset.prod_le_prod fun i _ ↦ ?_)
          (Finset.prod_le_prod fun i _ ↦ card_Icc_ceil_sub_one_floor_add_le_const _ _)
        dsimp only [leftSet]; rw [Int.card_Icc]; omega
    _ = 3 ^ m * (Nat.floor K_m + 2) ^ m := by simp

private theorem large_ratio_retile_overlap_card {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ}
    {a₁ a₂ R : ℝ} (hR : 1 ≤ R) (c : Fin (2 * m) → ℤ)
    {c₀ : EuclideanSpace ℝ (Fin (2 * m))}
    (hc₀ : c₀ = WithLp.toLp 2 fun k ↦ (c k : ℝ) * R ^ (-blockScaleVec a₁ a₂ k))
    {s : ℝ} (hs : s ≠ 0)
    (A : EuclideanSpace ℝ (Fin (2 * m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)))
    (hA : A = (parabDilCLE (2 * m) hs).trans (shearCLE v c₀))
    (hs_val : s = R ^ (-a₂)) (b : EuclideanSpace ℝ (Fin (2 * m + 1))) (hb : b = hpLift v c₀)
    {Rtilde : ℝ}
    (hRt_inv : Rtilde⁻¹ = lemVerticalConst m * R ^ (2 * a₂ - 2 * a₁))
    (c₂_of : Set (EuclideanSpace ℝ (Fin (m + 1))) → Fin m → ℤ)
    (hc₂_eq : ∀ γ ∈ hpGridCollection (rightSignBlock v) (hpSmallCapExp m) Rtilde,
      γ = hpGridPiece (rightSignBlock v) (hpSmallCapExp m) Rtilde (c₂_of γ))
    {θ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))}
    (hθ : θ ∈ hpGridCollection v (blockScaleVec a₁ (2 * a₁ - a₂)) R)
    (Q : Set (EuclideanSpace ℝ (Fin (m + 1))) → Prop) [DecidablePred Q]
    (hQ : ∀ γ, Q γ → (((fun ξ ↦ A ξ + b) ⁻¹' θ) ∩ ((hpSplitRight ⁻¹' γ) ∩
      ((fun ξ ↦ A ξ + b) ⁻¹' hpGridPiece v (blockScaleVec a₁ a₂) R c))).Nonempty) :
    ((hpGridCollection (rightSignBlock v) (hpSmallCapExp m) Rtilde).filter Q).card ≤
      3 ^ m := by
  classical
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let K_m : ℝ := lemVerticalConst m
  have hKm_ge : 1 ≤ K_m := lemVerticalConst_ge_one hm
  have hKm_pos : 0 < K_m := zero_lt_one.trans_le hKm_ge
  let α := blockScaleVec (m := m) a₁ a₂
  let β := blockScaleVec (m := m) a₁ (2 * a₁ - a₂)
  obtain ⟨d, _, rfl⟩ := (mem_hpGridCollection_iff hR_pos).mp hθ
  have hpow_2a : R ^ (2 * a₁ - 2 * a₂) * R ^ (2 * a₂ - 2 * a₁) = 1 := by
    rw [← Real.rpow_add hR_pos, show (2 * a₁ - 2 * a₂) + (2 * a₂ - 2 * a₁) = 0 by ring,
      Real.rpow_zero]
  have hpow_a2_2a1 : R ^ (-a₂) * R ^ (2 * a₁ - a₂) = R ^ (2 * a₁ - 2 * a₂) := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hpow_βR : R ^ (-(2 * a₁ - a₂)) * R ^ (2 * a₁ - a₂) = 1 := by
    rw [← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero]
  let J_K : Finset (Fin m → ℤ) := Fintype.piFinset fun i : Fin m ↦
    let w := ((d (rightBlockIdx i) : ℝ) -
      (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂)) / K_m
    Finset.Icc ⌈w - 1⌉ ⌊w + 1⌋
  have hfilt_img :
      ((hpGridCollection (rightSignBlock v) (hpSmallCapExp m) Rtilde).filter Q) ⊆
      J_K.image (hpGridPiece (rightSignBlock v) (hpSmallCapExp m) Rtilde) := by
    intro γ hγ
    obtain ⟨hγ𝓤, hQγ⟩ := Finset.mem_filter.mp hγ
    obtain ⟨ξ, hξV, hξS, _⟩ := hQ γ hQγ
    refine Finset.mem_image.mpr ⟨c₂_of γ, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_Icc.mpr ?_, (hc₂_eq γ hγ𝓤).symm⟩
    let ζ := A ξ + b
    have hhor_ζ : hpHorizProj ζ = R ^ (-a₂) • hpHorizProj ξ + c₀ := by
      dsimp only [ζ]; rw [hA, hb, map_add, ContinuousLinearEquiv.trans_apply,
        shearCLE_hpHorizProj, parabDilCLE_hpHorizProj, hpHorizProj_hpLift, hs_val]
    have hdR := (mem_hpGridPiece_iff.mp hξV).1 (rightBlockIdx i)
    have hβR : blockScaleVec a₁ (2 * a₁ - a₂) (rightBlockIdx i) = 2 * a₁ - a₂ :=
      blockScaleVec_right a₁ (2 * a₁ - a₂) i
    have hcoord : hpHorizProj ζ (rightBlockIdx i) =
        R ^ (-a₂) * (hpSplitRight ξ i.castSucc + (c (rightBlockIdx i) : ℝ)) := by
      have hh := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * m)) ↦ u (rightBlockIdx i)) hhor_ζ
      simp only [hpHorizProj_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hc₀, blockScaleVec_right] at hh
      rw [hpHorizProj_apply, hpSplitRight_castSucc, hh]; ring
    rw [hcoord, hβR, Set.mem_Icc] at hdR
    have hpos_2a : 0 < R ^ (2 * a₁ - a₂) := Real.rpow_pos_of_pos hR_pos _
    have hd_lo := mul_le_mul_of_nonneg_right hdR.1 hpos_2a.le
    have hd_hi := mul_le_mul_of_nonneg_right hdR.2 hpos_2a.le
    simp only [mul_assoc, hpow_βR, mul_one] at hd_lo hd_hi
    have hexp_mul : R ^ (-a₂) * ((hpSplitRight ξ i.castSucc + (c (rightBlockIdx i) : ℝ)) *
        R ^ (2 * a₁ - a₂)) =
        (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂) +
          hpSplitRight ξ i.castSucc * R ^ (2 * a₁ - 2 * a₂) := by
      rw [mul_comm (R ^ (-a₂)), mul_assoc, mul_comm (R ^ (2 * a₁ - a₂)) (R ^ (-a₂)),
        hpow_a2_2a1]; ring
    rw [hexp_mul] at hd_lo hd_hi
    rw [hpSplitRight_castSucc] at hd_lo hd_hi
    have hsR := (mem_hpGridPiece_iff.mp (hc₂_eq γ hγ𝓤 ▸ hξS)).1 i
    simp only [hpHorizProj_apply, hpSplitRight_castSucc, hpSmallCapExp_apply,
      Real.rpow_neg_one, hRt_inv, Set.mem_Icc] at hsR
    have hpos_2aa : 0 < R ^ (2 * a₁ - 2 * a₂) := Real.rpow_pos_of_pos hR_pos _
    have hs_lo := mul_le_mul_of_nonneg_right hsR.1 hpos_2aa.le
    have hs_hi := mul_le_mul_of_nonneg_right hsR.2 hpos_2aa.le
    simp only [mul_assoc] at hs_lo hs_hi
    rw [mul_comm (R ^ (2 * a₂ - 2 * a₁)), hpow_2a, mul_one] at hs_lo hs_hi
    have ht_lo : (d (rightBlockIdx i) : ℝ) - (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂) ≤
        ((c₂_of γ i : ℝ) + 1) * K_m := by linarith
    have ht_hi : (c₂_of γ i : ℝ) * K_m ≤
        (d (rightBlockIdx i) : ℝ) + 1 - (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂) := by
      linarith
    constructor
    · refine Int.ceil_le.mpr ?_
      have hdiv := (div_le_iff₀ hKm_pos).mpr ht_lo
      linarith
    · refine Int.le_floor.mpr ?_
      have hdiv := (le_div_iff₀ hKm_pos).mpr ht_hi
      have hinv_le : 1 / K_m ≤ 1 := div_le_one_of_le₀ hKm_ge hKm_pos.le
      have hdiv_eq : ((d (rightBlockIdx i) : ℝ) + 1 -
          (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂)) / K_m =
          ((d (rightBlockIdx i) : ℝ) -
            (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂)) / K_m + 1 / K_m := by ring
      linarith
  calc _ ≤ (J_K.image (hpGridPiece (rightSignBlock v) (hpSmallCapExp m) Rtilde)).card :=
        Finset.card_le_card hfilt_img
    _ ≤ J_K.card := Finset.card_image_le
    _ = ∏ i : Fin m, (Finset.Icc
          ⌈(((d (rightBlockIdx i) : ℝ) -
            (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂)) / K_m) - 1⌉
          ⌊(((d (rightBlockIdx i) : ℝ) -
            (c (rightBlockIdx i) : ℝ) * R ^ (2 * a₁ - 2 * a₂)) / K_m) + 1⌋).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin m, 3 :=
        Finset.prod_le_prod fun i _ ↦ card_Icc_ceil_sub_one_floor_add_one_le_three _
    _ = 3 ^ m := by simp

/-! ### Case 2: large scale ratio `K_m ≤ R^{2a₁ - 2a₂}` via slice decoupling and retiling -/

private theorem large_ratio_decoupling_step {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ}
    (hv : IsSignVec v) {p ε' : ℝ} (hp2 : 2 ≤ p) (hε' : 0 < ε')
    {C_sc : ℝ} (hCsc_pos : 0 < C_sc)
    (hslice : ∀ {Rtilde : ℝ}, 1 ≤ Rtilde →
      ∀ {leftBox : Set (EuclideanSpace ℝ (Fin m))},
        MeasurableSet leftBox → Bornology.IsBounded leftBox →
        ∀ G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))),
          HasFourierSupport
            {ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) |
              hpSplitLeft ξ ∈ leftBox ∧ hpSplitRight ξ ∈ hpNbhd (rightSignBlock v) Rtilde⁻¹} G →
            eLpNorm G (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')) *
                (∑ γ ∈ (hpGridCollection (rightSignBlock v) (hpSmallCapExp m) Rtilde).attach,
                  eLpNorm (freqProj (hpSplitRight ⁻¹' γ.1)
                    ((measurableSet_of_mem_hpGridCollection γ.2).preimage
                      continuous_hpSplitRight.measurable) G) (ENNReal.ofReal p) volume ^ p) ^
                  (1 / p))
    {C_strip : ℝ≥0}
    (hC_strip : ∀ (I₀ : Finset (Fin (2 * m + 1))) (a₀ b₀ : Fin (2 * m + 1) → ℝ)
      (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1))))),
      eLpNorm (freqProj (hpCoordStrip I₀ a₀ b₀) (measurableSet_hpCoordStrip I₀ a₀ b₀) g)
          (ENNReal.ofReal p) volume ≤
        (C_strip : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume)
    {a₁ a₂ R : ℝ} (ha₂ : 0 ≤ a₂) (ha₂₁ : a₂ ≤ a₁) (ha₁ : a₁ ≤ 1 / 2) (hR : 1 ≤ R)
    (hlarge : lemVerticalConst m ≤ R ^ (2 * a₁ - 2 * a₂))
    {τ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))}
    (hτ : τ ∈ hpGridCollection v (blockScaleVec a₁ a₂) R)
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))))
    (hF : HasFourierSupport τ F) :
    eLpNorm F (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_sc *
          ((C_strip : ℝ) *
            ((3 ^ m * (Nat.floor (lemVerticalConst m) + 2) ^ m : ℕ) : ℝ) ^ (1 - 1 / p) *
            ((3 ^ m : ℕ) : ℝ) ^ (1 / p)) *
          R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε')) *
        (∑ θ ∈ (hpGridCollection v (blockScaleVec a₁ (2 * a₁ - a₂)) R).attach,
          eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
            (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let K_m : ℝ := lemVerticalConst m
  have hKm_ge : 1 ≤ K_m := lemVerticalConst_ge_one hm
  have hKm_pos : 0 < K_m := zero_lt_one.trans_le hKm_ge
  let Rtilde : ℝ := R ^ (2 * a₁ - 2 * a₂) / K_m
  have hRt : 1 ≤ Rtilde := (one_le_div hKm_pos).mpr hlarge
  have hRt_pos : 0 < Rtilde := zero_lt_one.trans_le hRt
  have hRt_inv : Rtilde⁻¹ = K_m * R ^ (2 * a₂ - 2 * a₁) := by
    dsimp only [Rtilde]
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hR_pos.le]; congr 1; ring_nf
  let α := blockScaleVec (m := m) a₁ a₂
  let β := blockScaleVec (m := m) a₁ (2 * a₁ - a₂)
  obtain ⟨c, _, rfl⟩ := (mem_hpGridCollection_iff hR_pos).mp hτ
  let c₀ : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 fun k ↦ (c k : ℝ) * R ^ (-α k)
  let hs : R ^ (-a₂) ≠ 0 := (Real.rpow_pos_of_pos hR_pos _).ne'
  let A : EuclideanSpace ℝ (Fin (2 * m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    (parabDilCLE (2 * m) hs).trans (shearCLE v c₀)
  let b : EuclideanSpace ℝ (Fin (2 * m + 1)) := hpLift v c₀
  let G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))) :=
    freqAffinePullback A b F
  let E : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) := (fun ξ ↦ A ξ + b) ⁻¹' hpGridPiece v α R c
  have hG_E : HasFourierSupport E G := hasFourierSupport_freqAffinePullback A b hF
  let leftBox : Set (EuclideanSpace ℝ (Fin m)) := hpGridBox (fun _ : Fin m ↦ a₁ - a₂) R 0
  have hLB_meas : MeasurableSet leftBox := measurableSet_hpGridBox _ _ _
  have hLB_bd : Bornology.IsBounded leftBox := by
    have hsub_cube : leftBox ⊆ hpUnitCube m := by
      intro ξ' hξ' i
      have hi := hξ' i
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul, Set.mem_Icc] at hi
      have hpow_le : R ^ (-(a₁ - a₂)) ≤ 1 := by
        simpa [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hR (by linarith : -(a₁ - a₂) ≤ 0)
      exact ⟨hi.1, hi.2.trans hpow_le⟩
    exact (isCompact_hpUnitCube m).isBounded.subset hsub_cube
  have hE_sub : E ⊆ {ξ | hpSplitLeft ξ ∈ leftBox ∧
      hpSplitRight ξ ∈ hpNbhd (rightSignBlock v) Rtilde⁻¹} := by
    intro ξ hξ
    have hpre := lemTauPreimage_subset hm hv ha₁ hR c hξ
    refine ⟨hpre.1, ?_⟩
    simpa only [K_m, lemVerticalConst, hRt_inv] using hpre.2
  have hdec := hslice hRt hLB_meas hLB_bd G (hG_E.mono hE_sub)
  let 𝓤 := hpGridCollection (rightSignBlock v) (hpSmallCapExp m) Rtilde
  let 𝓥 := hpGridCollection v β R
  let I_R : Finset (Fin (2 * m + 1)) :=
    Finset.univ.image fun i : Fin m ↦ (rightBlockIdx i).castSucc
  let c₂_of : Set (EuclideanSpace ℝ (Fin (m + 1))) → Fin m → ℤ := fun γ ↦
    if h : γ ∈ 𝓤 then ((mem_hpGridCollection_iff hRt_pos).mp h).choose else 0
  have hc₂_eq : ∀ γ (hγ : γ ∈ 𝓤),
      γ = hpGridPiece (rightSignBlock v) (hpSmallCapExp m) Rtilde (c₂_of γ) := fun γ hγ ↦ by
    dsimp only [c₂_of]; split_ifs
    exact ((mem_hpGridCollection_iff hRt_pos).mp hγ).choose_spec.2
  let a_fn : Set (EuclideanSpace ℝ (Fin (m + 1))) → Fin (2 * m + 1) → ℝ := fun γ ↦
    Fin.lastCases 0 (finTwoMulCases (fun _ ↦ 0) fun i ↦ (c₂_of γ i : ℝ) * Rtilde⁻¹)
  let b_fn : Set (EuclideanSpace ℝ (Fin (m + 1))) → Fin (2 * m + 1) → ℝ := fun γ ↦
    Fin.lastCases 0 (finTwoMulCases (fun _ ↦ 0) fun i ↦ ((c₂_of γ i : ℝ) + 1) * Rtilde⁻¹)
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) → Set (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
    fun γ ↦ hpSplitRight ⁻¹' γ
  have hSu : ∀ γ ∈ 𝓤, MeasurableSet (S γ) := fun γ hγ ↦
    (measurableSet_of_mem_hpGridCollection hγ).preimage continuous_hpSplitRight.measurable
  have hStrip_eq : ∀ γ (hγ : γ ∈ 𝓤),
      S γ ∩ E = hpCoordStrip I_R (a_fn γ) (b_fn γ) ∩ E := by
    intro γ hγ
    ext ξ
    simp only [Set.mem_inter_iff, S]
    constructor
    · rintro ⟨hSξ, hEξ⟩
      refine ⟨?_, hEξ⟩
      rw [mem_hpCoordStrip_iff]
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      have hγ_mem : hpSplitRight ξ ∈
          hpGridPiece (rightSignBlock v) (hpSmallCapExp m) Rtilde (c₂_of γ) :=
        hc₂_eq γ hγ ▸ hSξ
      have hbox := (mem_hpGridPiece_iff.mp hγ_mem).1 i
      simp only [hpHorizProj_apply, hpSplitRight_castSucc, hpSmallCapExp_apply, Real.rpow_neg_one,
        Set.mem_Icc] at hbox
      simpa only [a_fn, b_fn, Fin.lastCases_castSucc, finTwoMulCases_right, Set.mem_Icc] using hbox
    · rintro ⟨hCξ, hEξ⟩
      refine ⟨?_, hEξ⟩
      rw [hc₂_eq γ hγ, Set.mem_preimage, mem_hpGridPiece_iff]
      refine ⟨fun i ↦ ?_, (hE_sub hEξ).2⟩
      have hk := (mem_hpCoordStrip_iff.mp hCξ) (rightBlockIdx i).castSucc
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [a_fn, b_fn, Fin.lastCases_castSucc, finTwoMulCases_right, Set.mem_Icc] at hk
      simpa only [hpHorizProj_apply, hpSplitRight_castSucc, hpSmallCapExp_apply, Real.rpow_neg_one,
        Set.mem_Icc] using hk
  have hSB : ∀ γ ∈ 𝓤, volume (symmDiff (S γ ∩ E) (hpCoordStrip I_R (a_fn γ) (b_fn γ) ∩ E)) = 0 :=
    fun γ hγ ↦ by rw [hStrip_eq γ hγ, symmDiff_self, Set.bot_eq_empty, measure_empty]
  let V : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) → Set (EuclideanSpace ℝ (Fin (2 * m + 1))) :=
    fun θ ↦ (fun ξ ↦ A ξ + b) ⁻¹' θ
  have haff_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ A ξ + b) :=
    (A.continuous.add continuous_const).measurable
  have hV_meas : ∀ θ ∈ 𝓥, MeasurableSet (V θ) := fun θ hθ ↦
    (measurableSet_of_mem_hpGridCollection hθ).preimage haff_meas
  let sub : Set (EuclideanSpace ℝ (Fin (m + 1))) →
      Finset (Set (EuclideanSpace ℝ (Fin (2 * m + 1)))) :=
    fun γ ↦ 𝓥.filter fun θ ↦ (V θ ∩ (S γ ∩ E)).Nonempty
  let M : ℕ := 3 ^ m * (Nat.floor K_m + 2) ^ m
  let K : ℕ := 3 ^ m
  have hM_bound : ∀ γ ∈ 𝓤, (sub γ).card ≤ M := fun γ hγ ↦
    large_ratio_retile_sub_card hR c rfl hs A rfl rfl b rfl hRt_inv (c₂_of γ)
      (hc₂_eq γ hγ) (fun θ ↦ (V θ ∩ (S γ ∩ E)).Nonempty) (fun _ h ↦ h)
  have hK_bound : ∀ θ ∈ 𝓥, (𝓤.filter fun γ ↦ θ ∈ sub γ).card ≤ K := fun θ hθ ↦ by
    have hfilt : (𝓤.filter fun γ ↦ θ ∈ sub γ) =
        𝓤.filter fun γ ↦ (V θ ∩ (S γ ∩ E)).Nonempty := by
      ext γ; simp only [Finset.mem_filter, sub]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hθ, h2⟩⟩
    rw [hfilt]
    exact large_ratio_retile_overlap_card hm hR c rfl hs A rfl rfl b rfl hRt_inv
      c₂_of hc₂_eq hθ (fun γ ↦ (V θ ∩ (S γ ∩ E)).Nonempty) (fun _ h ↦ h)
  have hdisj : ∀ γ ∈ 𝓤, ∀ θ₁ ∈ sub γ, ∀ θ₂ ∈ sub γ, θ₁ ≠ θ₂ → volume (V θ₁ ∩ V θ₂) = 0 := by
    intro γ _ θ₁ hθ₁ θ₂ hθ₂ hne
    have hθ₁𝓥 := (Finset.mem_filter.mp hθ₁).1
    have hθ₂𝓥 := (Finset.mem_filter.mp hθ₂).1
    have hZ0 := volume_inter_eq_zero_of_ne_mem_hpGrid hθ₁𝓥 hθ₂𝓥 hne
    have hZm := (measurableSet_of_mem_hpGridCollection hθ₁𝓥).inter
      (measurableSet_of_mem_hpGridCollection hθ₂𝓥)
    exact measure_preimage_affine_eq_zero A b hZm hZ0
  have hcov : ∀ γ ∈ 𝓤, volume ((hpCoordStrip I_R (a_fn γ) (b_fn γ) ∩ E) \
      ⋃ θ ∈ sub γ, V θ) = 0 := by
    intro γ hγ
    rw [← hStrip_eq γ hγ]
    have hemp : (S γ ∩ E) \ (⋃ θ ∈ sub γ, V θ) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨⟨hξS, hξE⟩, hnot⟩ ↦ hnot ?_
      have hnbhd_ξ : A ξ + b ∈ hpNbhd v R⁻¹ :=
        subset_hpNbhd_of_mem_hpGridCollection hτ hξE
      rw [← hpGridCollection_biUnion_eq v β hR_pos] at hnbhd_ξ
      obtain ⟨θ, hθ𝓥, hξθ⟩ := Set.mem_iUnion₂.mp hnbhd_ξ
      have hθ_sub : θ ∈ sub γ := Finset.mem_filter.mpr ⟨hθ𝓥, ⟨ξ, hξθ, hξS, hξE⟩⟩
      exact Set.mem_biUnion hθ_sub hξθ
    rw [hemp, measure_empty]
  have hretile := eLpNorm_sum_attach_hpCoordStrip_retile_le hp1 hC_strip 𝓤 (fun _ ↦ I_R)
    a_fn b_fn S hSu hSB 𝓥 V hV_meas sub (fun _ _ ↦ Finset.filter_subset _ _)
    hM_bound hK_bound hdisj hcov hG_E
  let D : ℝ := |A.toLinearEquiv.toLinearMap.det| ^ (-1 + 1 / (ENNReal.ofReal p).toReal)
  have hD_pos : 0 < D :=
    Real.rpow_pos_of_pos (abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero) _
  have hG_norm : eLpNorm G (ENNReal.ofReal p) volume =
      ENNReal.ofReal D * eLpNorm F (ENNReal.ofReal p) volume :=
    eLpNorm_freqAffinePullback A b F
  have hV_norm : ∀ θ : 𝓥,
      eLpNorm (freqProj (V θ.1) (hV_meas θ.1 θ.2) G) (ENNReal.ofReal p) volume =
        ENNReal.ofReal D *
          eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
            (ENNReal.ofReal p) volume := fun θ ↦ by
    have hproj : freqProj (V θ.1) (hV_meas θ.1 θ.2) G =
        freqAffinePullback A b
          (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F) :=
      freqProj_freqAffinePullback A b (measurableSet_of_mem_hpGridCollection θ.2) F
    rw [hproj, eLpNorm_freqAffinePullback A b _]
  have hrhs_pull : (∑ θ ∈ 𝓥.attach,
        eLpNorm (freqProj (V θ.1) (hV_meas θ.1 θ.2) G) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) =
      ENNReal.ofReal D * (∑ θ ∈ 𝓥.attach,
        eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
    have hcongr : (∑ θ ∈ 𝓥.attach,
          eLpNorm (freqProj (V θ.1) (hV_meas θ.1 θ.2) G) (ENNReal.ofReal p) volume ^ p) =
        ∑ θ ∈ 𝓥.attach,
          (ENNReal.ofReal D *
            eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
              (ENNReal.ofReal p) volume) ^ p :=
      Finset.sum_congr rfl fun θ _ ↦ by rw [hV_norm θ]
    rw [hcongr]
    exact ennreal_rpow_sum_mul 𝓥.attach (ENNReal.ofReal D) _ hp_pos
  have hcomb : ENNReal.ofReal D * eLpNorm F (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        (ENNReal.ofReal (C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')) *
          ENNReal.ofReal ((C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) *
          (∑ θ ∈ 𝓥.attach,
            eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
              (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) := by
    calc ENNReal.ofReal D * eLpNorm F (ENNReal.ofReal p) volume
        = eLpNorm G (ENNReal.ofReal p) volume := hG_norm.symm
      _ ≤ ENNReal.ofReal (C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')) *
            (∑ γ ∈ 𝓤.attach,
              eLpNorm (freqProj (S γ.1) (hSu γ.1 γ.2) G) (ENNReal.ofReal p) volume ^ p) ^
              (1 / p) := hdec
      _ ≤ ENNReal.ofReal (C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')) *
            (ENNReal.ofReal ((C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) *
              (∑ θ ∈ 𝓥.attach,
                eLpNorm (freqProj (V θ.1) (hV_meas θ.1 θ.2) G)
                  (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) :=
          mul_le_mul' le_rfl hretile
      _ = ENNReal.ofReal D * _ := by rw [hrhs_pull]; ring
  have hcancel : eLpNorm F (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')) *
        ENNReal.ofReal ((C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) *
        (∑ θ ∈ 𝓥.attach,
          eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
            (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
    have hD_ne0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hD_pos).ne'
    have hmul_inv := mul_le_mul' (le_refl (ENNReal.ofReal D)⁻¹) hcomb
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hD_ne0 ENNReal.ofReal_ne_top,
      one_mul, one_mul] at hmul_inv
  have hRt_pow_le : Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε') ≤
      R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε') := by
    have hexp_rt_nn : 0 ≤ (m : ℝ) * (1 / 2 - 1 / p) + ε' := by
      have h12 : 0 ≤ 1 / 2 - 1 / p := by
        have := one_div_le_one_div_of_le zero_lt_two hp2
        linarith
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) h12) hε'.le
    have hRt_le_R : Rtilde ≤ R ^ (2 * a₁ - 2 * a₂) :=
      div_le_self (Real.rpow_nonneg hR_pos.le _) hKm_ge
    have h1 := Real.rpow_le_rpow hRt_pos.le hRt_le_R hexp_rt_nn
    rw [← Real.rpow_mul hR_pos.le] at h1
    have hexp_le : (2 * a₁ - 2 * a₂) * ((m : ℝ) * (1 / 2 - 1 / p) + ε') ≤
        (2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε' := by
      have h2a_le1 : 2 * a₁ - 2 * a₂ ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2a_le1 hε'.le]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hR hexp_le)
  have hC_ret_nn : 0 ≤ (C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p) := by positivity
  have hmul_const :
      ENNReal.ofReal (C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε')) *
          ENNReal.ofReal ((C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) ≤
        ENNReal.ofReal (C_sc * ((C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) *
          R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε')) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C_sc * Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε') *
            ((C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p))
        = C_sc * ((C_strip : ℝ) * (M : ℝ) ^ (1 - 1 / p) * (K : ℝ) ^ (1 / p)) *
            Rtilde ^ ((m : ℝ) * (1 / 2 - 1 / p) + ε') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRt_pow_le (mul_nonneg hCsc_pos.le hC_ret_nn)
  exact hcancel.trans (mul_le_mul' hmul_const le_rfl)

/-! ### Lemma 2.2: single-step decoupling estimate -/

/-- **Lemma 2.2** (`\label{0224.lem22}`, `\eqref{0224.lem225}`), parameterized by
`HyperbolicParaboloidRestrictionConjectureFor m (rightSignBlock v)`: for `1 ≤ m`, `IsSignVec v`,
`2 ≤ p ≤ 2 + 4 / (2 * m)`, and `0 < ε'`, there exists `C > 0` (independent of `a₁, a₂, τ, R, F`)
refining `blockScaleVec a₁ a₂` to `blockScaleVec a₁ (2 * a₁ - a₂)` whenever `0 ≤ a₂ ≤ a₁ ≤ 1 / 2`.
-/
theorem lemma_2_2_for {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ} (hv : IsSignVec v)
    (hConj : HyperbolicParaboloidRestrictionConjectureFor m (rightSignBlock v))
    {p ε' : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 4 / ((2 * m : ℕ) : ℝ)) (hε' : 0 < ε') :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a₁ a₂ : ℝ}, 0 ≤ a₂ → a₂ ≤ a₁ → a₁ ≤ 1 / 2 →
        ∀ {R : ℝ}, 1 ≤ R →
          ∀ {τ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))},
            τ ∈ hpGridCollection v (blockScaleVec a₁ a₂) R →
            ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))),
              HasFourierSupport τ F →
                eLpNorm F (ENNReal.ofReal p) volume ≤
                  ENNReal.ofReal
                      (C * R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε')) *
                    (∑ θ ∈ (hpGridCollection v (blockScaleVec a₁ (2 * a₁ - a₂)) R).attach,
                      eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
                        (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
  have hp1 : 1 < p := by linarith
  have hp_hi_m : p ≤ 2 + 2 / (m : ℝ) := by rwa [← criticalExp_eq_two_mul hm]
  obtain ⟨C_sc, hCsc_pos, hslice⟩ := decoupling_rightSlice_of_smallCap hm
    (isSignVec_rightSignBlock hv) hConj hp2 hp_hi_m hε'
  obtain ⟨C_strip, hCstrip_pos, hCstrip⟩ := exists_eLpNorm_freqProj_hpCoordStrip_le (d := 2 * m + 1)
    (p := ENNReal.ofReal p) (ENNReal.one_lt_ofReal.mpr hp1) ENNReal.ofReal_ne_top
  obtain ⟨C_mono, hCmono_pos, hmono⟩ := eLpNorm_hpGridCollection_mono_le (2 * m) hp1
  let K_m : ℝ := lemVerticalConst m
  have hKm_pos : 0 < K_m := zero_lt_one.trans_le (lemVerticalConst_ge_one hm)
  let C_ret : ℝ := (C_strip : ℝ) *
    ((3 ^ m * (Nat.floor K_m + 2) ^ m : ℕ) : ℝ) ^ (1 - 1 / p) * ((3 ^ m : ℕ) : ℝ) ^ (1 / p)
  have hCret_pos : 0 < C_ret := by dsimp [C_ret]; positivity
  let C₁ : ℝ := C_mono * K_m ^ ((m : ℝ) * (1 - 1 / p))
  let C₂ : ℝ := C_sc * C_ret
  have hC1_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC1_pos (le_max_left C₁ C₂),
    fun {a₁ a₂} ha₂ ha₂₁ ha₁ {R} hR {τ} hτ F hF ↦ ?_⟩
  have hRpow_nn : 0 ≤ R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε') :=
    Real.rpow_nonneg (zero_lt_one.trans_le hR).le _
  by_cases hsmall : R ^ (2 * a₁ - 2 * a₂) ≤ K_m
  · have hstep := small_ratio_decoupling_step hm hp2 hε' hCmono_pos hmono ha₂₁ hR hsmall hτ F hF
    exact hstep.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hRpow_nn))
      le_rfl)
  · have hlarge : K_m ≤ R ^ (2 * a₁ - 2 * a₂) := le_of_not_ge hsmall
    have hstep := large_ratio_decoupling_step hm hv hp2 hε' hCsc_pos hslice hCstrip
      ha₂ ha₂₁ ha₁ hR hlarge hτ F hF
    exact hstep.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hRpow_nn))
      le_rfl)

/-- **Lemma 2.2** assuming
`HyperbolicParaboloidRestrictionConjectureAt m`. -/
theorem lemma_2_2 {m : ℕ} (hm : 1 ≤ m) {v : Fin (2 * m) → ℝ} (hv : IsSignVec v)
    (hConj : HyperbolicParaboloidRestrictionConjectureAt m)
    {p ε' : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 + 4 / ((2 * m : ℕ) : ℝ)) (hε' : 0 < ε') :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a₁ a₂ : ℝ}, 0 ≤ a₂ → a₂ ≤ a₁ → a₁ ≤ 1 / 2 →
        ∀ {R : ℝ}, 1 ≤ R →
          ∀ {τ : Set (EuclideanSpace ℝ (Fin (2 * m + 1)))},
            τ ∈ hpGridCollection v (blockScaleVec a₁ a₂) R →
            ∀ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * m + 1)))),
              HasFourierSupport τ F →
                eLpNorm F (ENNReal.ofReal p) volume ≤
                  ENNReal.ofReal
                      (C * R ^ ((2 * a₁ - 2 * a₂) * (m : ℝ) * (1 / 2 - 1 / p) + ε')) *
                    (∑ θ ∈ (hpGridCollection v (blockScaleVec a₁ (2 * a₁ - a₂)) R).attach,
                      eLpNorm (freqProj θ.1 (measurableSet_of_mem_hpGridCollection θ.2) F)
                        (ENNReal.ofReal p) volume ^ p) ^ (1 / p) :=
  lemma_2_2_for hm hv (hConj (rightSignBlock v)) hp2 hp_hi hε'

end Papers.arxiv_2503_14276
end
