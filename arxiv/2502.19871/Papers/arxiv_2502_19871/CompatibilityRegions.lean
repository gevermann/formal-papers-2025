module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Carmeli, T. Heinosaari, A. Toigo,
   "Postponing the choice: advantage of deferred measurements in quantum information
   processing", arXiv:2502.19871 (v1), https://arxiv.org/abs/2502.19871v1, DOI:
   https://doi.org/10.1088/1367-2630/adf87c. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19871.Definitions
public import Papers.arxiv_2502_19871.JointMetersAndLuders
public import Papers.arxiv_2502_19871.JointCloners
public import Papers.arxiv_2502_19871.MeterChannelBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compatibility Regions, Chain Inclusions, and Boundary Geometry

Formalization of Theorems 1 and 3, strict chain
inclusions between meter, meter–channel, and channel compatibility regions, the `d²` dimension
correspondence between `CR(I, I)` and `CR(Q, P)`, corner points `(m₁ d, m₁ d)` and
`(m₂ d, m₂ d)`, symmetry and asymmetry properties, and boundary-arc / half-plane geometry from
Figures 2, 4, and 5 of Carmeli, Heinosaari, and Toigo, *Postponing the choice: advantage of
deferred measurements in quantum information processing* (`arXiv:2502.19871v1`).

## Main declarations

- Convexity & zero-visibility helpers: `uniformNoisyMeter_convex`,
  `areCompatibleMeters_convex_params`, `depolarizingMap_convex`,
  `areCompatibleChannels_convex_params`, `areCompatibleMeters_uniformNoisyMeter_zero_right`,
  `areCompatibleMeters_uniformNoisyMeter_zero_left`,
  `areCompatibleChannels_depolarizingMap_zero_right`,
  `areCompatibleChannels_depolarizingMap_zero_left`.
- MUB operator bound & necessity: `trace_smul_add_smul_le_of_mub`,
  `snd_le_one_sub_paramA_sq_of_areCompatibleMeters`,
  `areCompatibleMeters_uniformNoisyMeter_neg_left_iff_of_card_two`,
  `areCompatibleMeters_uniformNoisyMeter_abs_iff_of_card_two`.
- Theorems 1 & 3: `thm_QP_II_a`, `mem_compatibilityRegionMeters_iff`, `thm_QP_II_b`,
  `mem_compatibilityRegionChannels_iff`, `thm_QP_II_neg_a`, `mem_extCompatibilityRegionMeters_iff`,
  `thm_QP_II_neg_b`, `mem_extCompatibilityRegionChannels_iff`.
- Chain inclusions, `d²` correspondence, corners, symmetry, and boundary geometry:
  `compatibilityRegionChannels_eq_meterChannel`, `compatibilityRegionMeterChannel_ssubset_meters`,
  `extCompatibilityRegionChannels_ssubset_meterChannel`,
  `extCompatibilityRegionMeterChannel_ssubset_meters`, `compatibilityRegionChannels_eq_meters_sq`,
  `corner_mem_extCompatibilityRegionMeters_iff`, `corner_mem_extCompatibilityRegionChannels`,
  `compatibilityRegionMeters_symm`, `compatibilityRegionChannels_symm`,
  `extCompatibilityRegionMeters_symm`, `extCompatibilityRegionChannels_symm`,
  `mem_extCompatibilityRegionMeters_card_two_iff`, `extCompatibilityRegionChannels_not_neg_symm`,
  `eq_QP_comp_imp_halfplane_and_ellipse`, `eq_II_comp_imp_halfplane_and_ellipse`,
  `eq_QP_comp_neg_imp_halfplane_and_ellipse`, `eq_II_comp_neg_imp_halfplane_and_ellipse`,
  `lower_qi_imp_halfplane`, `lower_qi_imp_halfplane_of_card_two`.

## Source correspondence

Corresponds to `CHT_postponing_choice.tex`:
- Section 2 (`\label{thm:QP+II}`,
  Figure 2): `thm_QP_II_a`, `thm_QP_II_b`, `compatibilityRegionChannels_eq_meters_sq`,
  `eq_QP_comp_imp_halfplane_and_ellipse`, `eq_II_comp_imp_halfplane_and_ellipse`.
- Section 3.1: `compatibilityRegionChannels_eq_meterChannel`,
  `compatibilityRegionMeterChannel_ssubset_meters`.
- Section 4.1 (`\label{thm:QP+II_neg}`, Figures 4 and 5): `thm_QP_II_neg_a`, `thm_QP_II_neg_b`,
  `extCompatibilityRegionChannels_ssubset_meterChannel`,
  `extCompatibilityRegionMeterChannel_ssubset_meters`,
  `corner_mem_extCompatibilityRegionMeters_iff`, `corner_mem_extCompatibilityRegionChannels`,
  `mem_extCompatibilityRegionMeters_card_two_iff`, `extCompatibilityRegionChannels_not_neg_symm`,
  `eq_QP_comp_neg_imp_halfplane_and_ellipse`, `eq_II_comp_neg_imp_halfplane_and_ellipse`,
  `lower_qi_imp_halfplane`, `lower_qi_imp_halfplane_of_card_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2502_19871

/-! ### 1. Convexity and Zero-Visibility Compatibility Helpers -/

section ConvexityAndZeroBounds

/-- Affine combination of uniformly noisy meters `(a : ℂ) • Q_{s₁} x + (b : ℂ) • Q_{s₂} x`
equals `Q_{a * s₁ + b * s₂} x` whenever `a + b = 1`. -/
theorem uniformNoisyMeter_convex {X n : Type*} [Fintype X] [DecidableEq n]
    (Q : X → Matrix n n ℂ) {s₁ s₂ a b : ℝ} (hab : a + b = 1) (x : X) :
    (a : ℂ) • Matrix.uniformNoisyMeter Q s₁ x + (b : ℂ) • Matrix.uniformNoisyMeter Q s₂ x =
      Matrix.uniformNoisyMeter Q (a * s₁ + b * s₂) x := by
  have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  simp only [Matrix.uniformNoisyMeter_apply]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast
  linear_combination ((1 : Matrix n n ℂ) i j * (Fintype.card X : ℂ)⁻¹) * habc

private lemma uniformNoisyMeter_real_convex {Z n : Type*} [Fintype Z] [DecidableEq n]
    (R : Z → Matrix n n ℂ) {u₁ u₂ a b : ℝ} (hab : a + b = 1) :
    a • Matrix.uniformNoisyMeter R u₁ + b • Matrix.uniformNoisyMeter R u₂ =
      Matrix.uniformNoisyMeter R (a * u₁ + b * u₂) := by
  funext z; ext i j
  have hpt := congrFun
    (congrFun (uniformNoisyMeter_convex R (s₁ := u₁) (s₂ := u₂) hab z) i) j
  simpa [Pi.add_apply, Pi.smul_apply, Complex.real_smul] using hpt

/-- Convex combinations of compatible uniformly noisy meter pairs remain compatible. -/
theorem areCompatibleMeters_convex_params {X Y n : Type*} [Fintype X] [Fintype Y] [DecidableEq n]
    {Q : X → Matrix n n ℂ} {P : Y → Matrix n n ℂ} {s₁ s₂ t₁ t₂ a b : ℝ}
    (h₁ : Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s₁)
      (Matrix.uniformNoisyMeter P t₁))
    (h₂ : Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s₂)
      (Matrix.uniformNoisyMeter P t₂))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q (a * s₁ + b * s₂))
      (Matrix.uniformNoisyMeter P (a * t₁ + b * t₂)) := by
  have hc := h₁.convex h₂ ha hb hab
  rwa [uniformNoisyMeter_real_convex Q hab, uniformNoisyMeter_real_convex P hab] at hc

/-- Affine combination of depolarizing maps `a • I_{s₁} + b • I_{s₂}` equals `I_{a * s₁ + b * s₂}`
whenever `a + b = 1`. -/
theorem depolarizingMap_convex (n : Type*) [Fintype n] [DecidableEq n] {s₁ s₂ a b : ℝ}
    (hab : a + b = 1) :
    a • Matrix.depolarizingMap n s₁ + b • Matrix.depolarizingMap n s₂ =
      Matrix.depolarizingMap n (a * s₁ + b * s₂) := by
  have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  ext ρ i j
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.depolarizingMap_apply,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  linear_combination (ρ.trace * (1 : Matrix n n ℂ) i j * (Fintype.card n : ℂ)⁻¹) * habc

/-- Convex combinations of compatible depolarizing channel pairs remain compatible. -/
theorem areCompatibleChannels_convex_params (n : Type*) [Fintype n] [DecidableEq n]
    {s₁ s₂ t₁ t₂ a b : ℝ}
    (h₁ : Matrix.AreCompatibleChannels (Matrix.depolarizingMap n s₁) (Matrix.depolarizingMap n t₁))
    (h₂ : Matrix.AreCompatibleChannels (Matrix.depolarizingMap n s₂) (Matrix.depolarizingMap n t₂))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matrix.AreCompatibleChannels (Matrix.depolarizingMap n (a * s₁ + b * s₂))
      (Matrix.depolarizingMap n (a * t₁ + b * t₂)) := by
  have hc := h₁.convex h₂ ha hb hab
  rwa [depolarizingMap_convex n hab, depolarizingMap_convex n hab] at hc

/-- Any valid uniformly noisy sharp meter `Q_s` (`m₁ d ≤ s ≤ 1`) is compatible with the trivial
meter `P_0`. -/
theorem areCompatibleMeters_uniformNoisyMeter_zero_right {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    {s : ℝ} (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P 0) := by
  have hQs : Matrix.IsPOVM (Matrix.uniformNoisyMeter Q s) :=
    (Matrix.isPOVM_uniformNoisyMeter_sharp_iff hcard hQ s).mpr ⟨by simpa [m₁_def] using hms, hs1⟩
  let G : X × Y → Matrix n n ℂ :=
    fun xy ↦ ((Fintype.card n : ℝ)⁻¹ : ℂ) • Matrix.uniformNoisyMeter Q s xy.1
  have hG_fst : ∀ x : X, ∑ y : Y, G (x, y) = Matrix.uniformNoisyMeter Q s x := fun x ↦ by
    dsimp only [G]
    rw [Finset.sum_const, Finset.card_univ, hP.card_eq, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : Fintype.card n ≠ 0)), one_smul]
  refine (Matrix.areCompatibleMeters_iff _ _).mpr ⟨G, (Matrix.isJointMeter_iff _ _ _).mpr
    ⟨(Matrix.isPOVM_iff).mpr ⟨fun xy ↦ ?_, ?_⟩, hG_fst, fun y ↦ ?_⟩⟩
  · dsimp only [G]
    have hsmul : ((Fintype.card n : ℝ)⁻¹ : ℂ) • Matrix.uniformNoisyMeter Q s xy.1 =
        (Fintype.card n : ℝ)⁻¹ • Matrix.uniformNoisyMeter Q s xy.1 := by
      ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; rfl
    rw [hsmul]
    exact (hQs.posSemidef xy.1).smul (by positivity)
  · rw [Fintype.sum_prod_type]; simp_rw [hG_fst]; exact hQs.sum_eq_one
  · dsimp only [G]
    rw [← Finset.smul_sum, hQs.sum_eq_one, Matrix.uniformNoisyMeter_apply, hP.card_eq]
    simp

/-- Any trivial meter `Q_0` is compatible with any valid uniformly noisy sharp meter `P_t`. -/
theorem areCompatibleMeters_uniformNoisyMeter_zero_left {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    {t : ℝ} (hmt : m₁ (Fintype.card n) ≤ t) (ht1 : t ≤ 1) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q 0)
      (Matrix.uniformNoisyMeter P t) :=
  (areCompatibleMeters_uniformNoisyMeter_zero_right hcard hP hQ hmt ht1).symm

/-- Any valid depolarizing channel `I_s` (`m₂ d ≤ s ≤ 1`) is compatible with the completely
depolarizing channel `I_0`. -/
theorem areCompatibleChannels_depolarizingMap_zero_right (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {s : ℝ} (hms : m₂ (Fintype.card n) ≤ s) (hs1 : s ≤ 1) :
    Matrix.AreCompatibleChannels (Matrix.depolarizingMap n s) (Matrix.depolarizingMap n 0) := by
  have hchan_s : Matrix.IsQuantumChannel (Matrix.depolarizingMap n s) :=
    (Matrix.isQuantumChannel_depolarizingMap_iff hcard s).mpr ⟨by simpa [m₂_def] using hms, hs1⟩
  have hkm : Matrix.IsQuantumChannel (kroneckerMixedMap n) :=
    isQuantumChannel_kroneckerMixedMap (by omega)
  refine (Matrix.areCompatibleChannels_iff _ _).mpr
    ⟨kroneckerMixedMap n ∘ₗ Matrix.depolarizingMap n s,
      (Matrix.isJointChannel_iff _ _ _).mpr ⟨hkm.comp hchan_s, ?_, ?_⟩⟩
  · ext ρ i j
    rw [LinearMap.comp_apply, Matrix.partialTraceRightLinearMap_apply, LinearMap.comp_apply,
      partialTraceRight_kroneckerMixedMap (by omega)]
  · ext ρ i j
    rw [LinearMap.comp_apply, Matrix.partialTraceLeftLinearMap_apply, LinearMap.comp_apply,
      partialTraceLeft_kroneckerMixedMap, Matrix.trace_depolarizingMap,
      Matrix.depolarizingMap_apply]
    simp; ring

/-- The completely depolarizing channel `I_0` is compatible with any valid `I_t`. -/
theorem areCompatibleChannels_depolarizingMap_zero_left (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {t : ℝ} (hmt : m₂ (Fintype.card n) ≤ t) (ht1 : t ≤ 1) :
    Matrix.AreCompatibleChannels (Matrix.depolarizingMap n 0) (Matrix.depolarizingMap n t) :=
  (areCompatibleChannels_depolarizingMap_zero_right n hcard hmt ht1).symm

end ConvexityAndZeroBounds

/-! ### 2. MUB Two-Outcome Operator Bound and Qubit Sign Symmetry -/

section MUBNecessity

private lemma posSemidef_re_trace_mul_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  classical
  let C : Matrix n n ℂ := CFC.sqrt B
  have hCH : Cᴴ = C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hB_eq : Cᴴ * C = B := by rw [hCH]; exact CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace = (C * A * Cᴴ).trace := by
    rw [← hB_eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hpsd : (C * A * Cᴴ).PosSemidef := hA.mul_mul_conjTranspose_same C
  rw [htr]; simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1

private lemma posSemidef_mub_op_bound {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {σ τ : ℝ} (hστ : 0 ≤ σ ∨ 0 ≤ τ)
    {φ ψ : EuclideanSpace ℂ n} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hMUB : ‖⟪φ, ψ⟫_ℂ‖ ^ 2 = (Fintype.card n : ℝ)⁻¹) :
    let d : ℝ := Fintype.card n
    let lam : ℝ := (σ + τ + Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d)) / 2
    ((lam : ℂ) • (1 : Matrix n n ℂ) - (σ : ℂ) • Matrix.ketBraProj φ -
      (τ : ℂ) • Matrix.ketBraProj ψ).PosSemidef := by
  intro d lam
  have hd2 : (2 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hcard
  have hd_pos : 0 < d := by linarith
  have hdisc_nonneg : 0 ≤ (σ - τ) ^ 2 + 4 * σ * τ / d := by
    have halg : (σ - τ) ^ 2 + 4 * σ * τ / d = ((d - 1) * (σ - τ) ^ 2 + (σ + τ) ^ 2) / d := by
      field_simp [hd_pos.ne']; ring
    rw [halg]
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) hd_pos.le
  have hlam_sq : (2 * lam - (σ + τ)) ^ 2 = (σ - τ) ^ 2 + 4 * σ * τ / d := by
    dsimp only [lam]
    rw [show 2 * ((σ + τ + Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d)) / 2) - (σ + τ) =
        Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d) by ring, Real.sq_sqrt hdisc_nonneg]
  have hlam0 : 0 ≤ lam := by
    by_cases hst : 0 ≤ σ + τ
    · dsimp only [lam]; linarith [Real.sqrt_nonneg ((σ - τ) ^ 2 + 4 * σ * τ / d)]
    · push Not at hst
      have hmul_nonpos : σ * τ ≤ 0 := by
        rcases hστ with hσ | hτ
        · exact mul_nonpos_of_nonneg_of_nonpos hσ (by linarith)
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ
      have hle_disc : (-(σ + τ)) ^ 2 ≤ (σ - τ) ^ 2 + 4 * σ * τ / d := by
        have hdiff : (σ - τ) ^ 2 + 4 * σ * τ / d - (-(σ + τ)) ^ 2 =
            4 * (-σ * τ) * (1 - 1 / d) := by field_simp [hd_pos.ne']; ring
        have h1d : 0 ≤ 1 - 1 / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr (by linarith))
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (neg_nonneg.mpr hmul_nonpos)) h1d]
      have hsqrt := Real.le_sqrt_of_sq_le hle_disc
      dsimp only [lam]; linarith
  let M : Matrix n n ℂ := (lam : ℂ) • 1 - (σ : ℂ) • Matrix.ketBraProj φ -
    (τ : ℂ) • Matrix.ketBraProj ψ
  have hM_herm : M.IsHermitian := by
    refine Matrix.IsHermitian.sub (Matrix.IsHermitian.sub ?_ ?_) ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (Matrix.isHermitian_ketBraProj φ).eq,
        Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (Matrix.isHermitian_ketBraProj ψ).eq,
        Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hv_coe : ⇑v = x := rfl
  have h1_dot : star ⇑v ⬝ᵥ ((1 : Matrix n n ℂ) *ᵥ ⇑v) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.one_mulVec]
    have hdot : (star ⇑v ⬝ᵥ ⇑v : ℂ) = ⟪v, v⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply,
        starRingEnd_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hproj_dot : ∀ u : EuclideanSpace ℂ n,
      star ⇑v ⬝ᵥ (Matrix.ketBraProj u *ᵥ ⇑v) = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    rw [Matrix.ketBraProj_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : (star ⇑v ⬝ᵥ ⇑u : ℂ) = ⟪v, u⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply,
        starRingEnd_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, ← inner_conj_symm v u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hform : star x ⬝ᵥ (M *ᵥ x) =
      ((lam * ‖v‖ ^ 2 - σ * ‖⟪φ, v⟫_ℂ‖ ^ 2 - τ * ‖⟪ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hv_coe]
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, h1_dot, hproj_dot]
    push_cast; rfl
  rw [hform, Complex.zero_le_real]
  by_cases hτ : τ = 0
  · subst hτ; simp only [zero_mul, sub_zero]
    have hcs : ‖⟪φ, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖⟪φ, v⟫_ℂ‖ ≤ ‖φ‖ * ‖v‖ := norm_inner_le_norm φ v
      rw [hφ, one_mul] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    by_cases hσ0 : 0 ≤ σ
    · have hlam_eq : lam = σ := by
        dsimp only [lam]; simp only [sub_zero, mul_zero, zero_div, add_zero]
        rw [Real.sqrt_sq hσ0]; ring
      rw [hlam_eq]; nlinarith
    · push Not at hσ0
      have hlam_eq : lam = 0 := by
        dsimp only [lam]; simp only [sub_zero, mul_zero, zero_div, add_zero]
        rw [← neg_sq σ, Real.sqrt_sq (neg_nonneg.mpr hσ0.le)]; ring
      rw [hlam_eq]; nlinarith [sq_nonneg ‖⟪φ, v⟫_ℂ‖]
  · let α : ℂ := ⟪φ, ψ⟫_ℂ
    have hα_sq : ‖α‖ ^ 2 = d⁻¹ := hMUB
    have hα_re_im : α.re ^ 2 + α.im ^ 2 - d⁻¹ = 0 := by
      have h1 : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      linarith
    have h1d_pos : 0 < 1 - d⁻¹ := by
      rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by linarith)
    let s₀ : ℝ := Real.sqrt (1 - d⁻¹)
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr h1d_pos
    have hs₀_sq : s₀ ^ 2 = 1 - d⁻¹ := Real.sq_sqrt h1d_pos.le
    let e₂ : EuclideanSpace ℂ n := ((s₀⁻¹ : ℝ) : ℂ) • (ψ - α • φ)
    have hφφ : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ]; simp
    have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
    have hφe₂ : ⟪φ, e₂⟫_ℂ = 0 := by
      simp only [e₂, inner_smul_right, inner_sub_right, hφφ, mul_one, α, sub_self, mul_zero]
    have he₂φ : ⟪e₂, φ⟫_ℂ = 0 := by rw [← inner_conj_symm, hφe₂, map_zero]
    have he₂_norm : ‖e₂‖ = 1 := by
      have hdiff_sq : ⟪ψ - α • φ, ψ - α • φ⟫_ℂ = ((s₀ ^ 2 : ℝ) : ℂ) := by
        have hαα : (starRingEnd ℂ) α * α = ((d⁻¹ : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_sq]
        have hψφ : ⟪ψ, φ⟫_ℂ = (starRingEnd ℂ) α := (inner_conj_symm ψ φ).symm
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hψψ, hφφ,
          hψφ, mul_one, show ⟪φ, ψ⟫_ℂ = α from rfl, sub_self]
        rw [mul_comm α, hαα, hs₀_sq]; push_cast; ring
      have he₂_self : ⟪e₂, e₂⟫_ℂ = 1 := by
        simp only [e₂, inner_smul_left, inner_smul_right, hdiff_sq, Complex.conj_ofReal]
        exact_mod_cast (by field_simp [hs₀_pos.ne'] : s₀⁻¹ * (s₀⁻¹ * s₀ ^ 2) = 1)
      rw [inner_self_eq_norm_sq_to_K] at he₂_self
      have h2 : ‖e₂‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact he₂_self)
      nlinarith [norm_nonneg e₂]
    have he₂e₂ : ⟪e₂, e₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₂_norm]; simp
    let z₁ : ℂ := ⟪φ, v⟫_ℂ
    let z₂ : ℂ := ⟪e₂, v⟫_ℂ
    let vp : EuclideanSpace ℂ n := v - z₁ • φ - z₂ • e₂
    have hφvp : ⟪φ, vp⟫_ℂ = 0 := by
      simp only [vp, inner_sub_right, inner_smul_right, hφφ, hφe₂, mul_one, mul_zero, sub_zero]
      exact sub_self _
    have he₂vp : ⟪e₂, vp⟫_ℂ = 0 := by
      simp only [vp, inner_sub_right, inner_smul_right, he₂φ, he₂e₂, mul_zero, sub_zero, mul_one]
      exact sub_self _
    have hv_norm : ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hv_eq : v = z₁ • φ + z₂ • e₂ + vp := by simp only [vp]; abel
      have hv_self : ⟪v, v⟫_ℂ = ((‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖vp‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hv_eq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hφφ, hφe₂,
          he₂φ, he₂e₂, hφvp, he₂vp, show ⟪vp, φ⟫_ℂ = 0 by rw [← inner_conj_symm, hφvp, map_zero],
          show ⟪vp, e₂⟫_ℂ = 0 by rw [← inner_conj_symm, he₂vp, map_zero], mul_one, mul_zero,
          add_zero, zero_add]
        have hsq : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hvp : ⟪vp, vp⟫_ℂ = ((‖vp‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [hsq z₁, hsq z₂, hvp]; push_cast; ring
      have hreal : ‖v‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖vp‖ ^ 2 := Complex.ofReal_injective <| by
        have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
        exact hvv.symm.trans hv_self
      linarith [sq_nonneg ‖vp‖]
    have hψ_decomp : ψ = α • φ + (s₀ : ℂ) • e₂ := by
      simp only [e₂, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs₀_pos.ne',
        Complex.ofReal_one, one_smul]; abel
    have hψv : ⟪ψ, v⟫_ℂ = star α * z₁ + (s₀ : ℂ) * z₂ := by
      conv_lhs => rw [hψ_decomp]
      simp only [inner_add_left, inner_smul_left, RCLike.star_def, Complex.conj_ofReal]; rfl
    let k : ℝ := lam - τ * (1 - d⁻¹)
    have hk_pos : 0 < k := by
      have hlt_disc : (-(σ - τ + 2 * τ / d)) ^ 2 < (σ - τ) ^ 2 + 4 * σ * τ / d := by
        have hdiff : (σ - τ) ^ 2 + 4 * σ * τ / d - (-(σ - τ + 2 * τ / d)) ^ 2 =
            4 * τ ^ 2 * (d - 1) / d ^ 2 := by field_simp [hd_pos.ne']; ring
        have hpos : 0 < 4 * τ ^ 2 * (d - 1) / d ^ 2 := by
          have := sq_pos_of_ne_zero hτ
          exact div_pos (mul_pos (mul_pos (by norm_num) this) (by linarith)) (sq_pos_of_pos hd_pos)
        linarith
      have hsqrt_gt : -(σ - τ + 2 * τ / d) < Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d) :=
        Real.lt_sqrt_of_sq_lt hlt_disc
      have h2k : 2 * k = (σ - τ + 2 * τ / d) + Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d) := by
        dsimp only [k, lam]; field_simp [hd_pos.ne']; ring
      linarith
    have hnormSq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hid_quad :
        k * (lam * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) - σ * ‖z₁‖ ^ 2 - τ * ‖⟪ψ, v⟫_ℂ‖ ^ 2) =
          ‖((τ * s₀ : ℝ) : ℂ) * star α * z₁ - (k : ℂ) * z₂‖ ^ 2 := by
      have hlam_d : d * (2 * lam - (σ + τ)) ^ 2 - (d * (σ - τ) ^ 2 + 4 * σ * τ) = 0 := by
        have h1 := congrArg (d * ·) hlam_sq
        field_simp [hd_pos.ne'] at h1; linarith
      have hk_lam : k * (lam - σ - τ * d⁻¹) - τ ^ 2 * s₀ ^ 2 * d⁻¹ = 0 := by
        rw [hs₀_sq]; dsimp only [k]; field_simp [hd_pos.ne']
        linear_combination (1 / 4 : ℝ) * d * hlam_d
      have hk_s0 : k * (lam - τ * s₀ ^ 2) - k ^ 2 = 0 := by
        rw [hs₀_sq]; dsimp only [k]; ring
      rw [hψv, hnormSq z₁, hnormSq z₂, hnormSq (star α * z₁ + (s₀ : ℂ) * z₂),
        hnormSq (((τ * s₀ : ℝ) : ℂ) * star α * z₁ - (k : ℂ) * z₂)]
      simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination (z₁.re ^ 2 + z₁.im ^ 2) * hk_lam + (z₂.re ^ 2 + z₂.im ^ 2) * hk_s0 +
        (z₁.re ^ 2 + z₁.im ^ 2) * (-k * τ - τ ^ 2 * s₀ ^ 2) * hα_re_im
    have hge_sub : 0 ≤ lam * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) - σ * ‖z₁‖ ^ 2 - τ * ‖⟪ψ, v⟫_ℂ‖ ^ 2 := by
      have hnonneg :
          0 ≤ k * (lam * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) - σ * ‖z₁‖ ^ 2 - τ * ‖⟪ψ, v⟫_ℂ‖ ^ 2) := by
        rw [hid_quad]; exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hnonneg hk_pos
    have hlam_norm : lam * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ lam * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hv_norm hlam0
    linarith

/-- Linear two-outcome MUB inequality: if `Q_s` and `P_t` are compatible for mutually unbiased
sharp meters `Q, P` in dimension `d ≥ 2`, then for any `σ, τ : ℝ` with `0 ≤ σ ∨ 0 ≤ τ`,
`σ * ((d - 1) * s + 1) + τ * ((d - 1) * t + 1) ≤ (d / 2) * (σ + τ + √((σ - τ)^2 + 4 σ τ / d))`.
-/
theorem trace_smul_add_smul_le_of_mub {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ}
    (hcomp : Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P t))
    {σ τ : ℝ} (hστ : 0 ≤ σ ∨ 0 ≤ τ) :
    let d : ℝ := Fintype.card n
    σ * ((d - 1) * s + 1) + τ * ((d - 1) * t + 1) ≤
      (d / 2) * (σ + τ + Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d)) := by
  classical
  intro d
  obtain ⟨G, hG⟩ := (Matrix.areCompatibleMeters_iff _ _).mp hcomp
  obtain ⟨bQ, hbQ⟩ := (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mp hQ
  obtain ⟨bP, hbP⟩ := (Matrix.isSharpPOVM_iff_exists_orthonormalBasis P).mp hP
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  let lam : ℝ := (σ + τ + Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d)) / 2
  have hxy : ∀ (x : X) (y : Y),
      Complex.re (((σ : ℂ) • Q x + (τ : ℂ) • P y) * G (x, y)).trace ≤
        lam * Complex.re (G (x, y)).trace := fun x y ↦ by
    have hM_mub : ‖⟪bQ x, bP y⟫_ℂ‖ ^ 2 = (Fintype.card n : ℝ)⁻¹ := by
      have htr := (Matrix.areMutuallyUnbiasedPOVMs_iff Q P).mp hMUB x y
      rw [hbQ x, hbP y, Matrix.trace_ketBraProj_mul_ketBraProj] at htr
      have htr_re := congrArg Complex.re htr
      simpa [← Complex.ofReal_pow] using htr_re
    have hpsd := posSemidef_mub_op_bound hcard hστ
      (bQ.orthonormal.norm_eq_one x) (bP.orthonormal.norm_eq_one y) hM_mub
    rw [← hbQ x, ← hbP y] at hpsd
    have hnonneg := posSemidef_re_trace_mul_nonneg hpsd (hG.isPOVM.posSemidef (x, y))
    have hexp : (((lam : ℂ) • (1 : Matrix n n ℂ) - (σ : ℂ) • Q x - (τ : ℂ) • P y) *
          G (x, y)).trace =
        (lam : ℂ) * (G (x, y)).trace -
          (((σ : ℂ) • Q x + (τ : ℂ) • P y) * G (x, y)).trace := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
    rw [hexp, Complex.sub_re, Complex.re_ofReal_mul] at hnonneg
    linarith
  have hsum_le : ∑ xy : X × Y, Complex.re (((σ : ℂ) • Q xy.1 + (τ : ℂ) • P xy.2) * G xy).trace ≤
      ∑ xy : X × Y, lam * Complex.re (G xy).trace :=
    Finset.sum_le_sum fun xy _ ↦ hxy xy.1 xy.2
  have htr_Q : ∀ x : X, (Q x * Matrix.uniformNoisyMeter Q s x).trace =
      ((s + (1 - s) / d : ℝ) : ℂ) := fun x ↦ by
    rw [Matrix.uniformNoisyMeter_apply, hQ.card_eq, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, hQ.mul_self x, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, hQ.trace_eq_one x, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    push_cast; rfl
  have htr_P : ∀ y : Y, (P y * Matrix.uniformNoisyMeter P t y).trace =
      ((t + (1 - t) / d : ℝ) : ℂ) := fun y ↦ by
    rw [Matrix.uniformNoisyMeter_apply, hP.card_eq, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, hP.mul_self y, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, hP.trace_eq_one y, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    push_cast; rfl
  have hLHS : ∑ xy : X × Y, Complex.re (((σ : ℂ) • Q xy.1 + (τ : ℂ) • P xy.2) * G xy).trace =
      σ * ((d - 1) * s + 1) + τ * ((d - 1) * t + 1) := by
    simp_rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Finset.sum_add_distrib]
    have hS1 : ∑ xy : X × Y, σ * Complex.re (Q xy.1 * G xy).trace = σ * ((d - 1) * s + 1) := by
      have hinner (x : X) : (∑ y : Y, σ * Complex.re (Q x * G (x, y)).trace) =
          σ * (s + (1 - s) / d) := by
        rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
          hG.sum_fst, htr_Q, Complex.ofReal_re]
      rw [Fintype.sum_prod_type]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, hQ.card_eq, nsmul_eq_mul]
      dsimp only [d]; field_simp [hd_pos.ne']; ring
    have hS2 : ∑ xy : X × Y, τ * Complex.re (P xy.2 * G xy).trace = τ * ((d - 1) * t + 1) := by
      have hinner (y : Y) : (∑ x : X, τ * Complex.re (P y * G (x, y)).trace) =
          τ * (t + (1 - t) / d) := by
        rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
          hG.sum_snd, htr_P, Complex.ofReal_re]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, hP.card_eq, nsmul_eq_mul]
      dsimp only [d]; field_simp [hd_pos.ne']; ring
    rw [hS1, hS2]
  have hRHS : ∑ xy : X × Y, lam * Complex.re (G xy).trace =
      (d / 2) * (σ + τ + Real.sqrt ((σ - τ) ^ 2 + 4 * σ * τ / d)) := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, hG.isPOVM.sum_eq_one,
      Matrix.trace_one, Complex.natCast_re]
    dsimp only [lam, d]; ring
  linarith

private lemma sqrt_sq_add_le {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    Real.sqrt (A ^ 2 + B) ≤ A + B / (2 * A) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, div_pow]
  have hcross : 2 * A * (B / (2 * A)) = B := by field_simp [hA.ne']
  linarith [sq_nonneg B, div_nonneg (sq_nonneg B) (show 0 ≤ (2 * A) ^ 2 by positivity)]

/-- Necessary upper bound on `t` for compatible MUB noisy meters `(Q_s, P_t)` when
`s ∈ [m₁ d, 1]`: `t ≤ 1 - paramA 1 d s ^ 2`. -/
theorem snd_le_one_sub_paramA_sq_of_areCompatibleMeters {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ}
    (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1)
    (hcomp : Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s)
      (Matrix.uniformNoisyMeter P t)) :
    t ≤ 1 - paramA 1 (Fintype.card n) s ^ 2 := by
  let d : ℝ := Fintype.card n
  have hd2 : 2 ≤ d := by dsimp only [d]; exact_mod_cast hcard
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have h1d : 0 < 1 - 1 / d := by rw [sub_pos, div_lt_one hd_pos]; linarith
  have hm_d : m₁ (Fintype.card n) = -(1 / (d - 1)) := by rw [m₁_def]
  let B : ℝ := 4 * (1 - 1 / d) / d
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) h1d.le) hd_pos.le
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · have ha1 : paramA 1 (Fintype.card n) 1 = 1 := by
      rw [paramA_def, pow_one, sub_self, Real.sqrt_zero, sub_zero, one_mul, sub_add_cancel,
        div_self (Real.sqrt_pos.mpr hd_pos).ne']
    rw [ha1, one_pow, sub_self]
    by_contra ht_pos; push Not at ht_pos
    let σ : ℝ := 1 + (1 - 1 / d) / ((d - 1) * t)
    have hσ_pos : 0 < σ := add_pos zero_lt_one (div_pos h1d (mul_pos hd1_pos ht_pos))
    have hA_pos : 0 < σ - 1 + 2 / d := by
      have hterm : 0 ≤ (1 - 1 / d) / ((d - 1) * t) :=
        div_nonneg h1d.le (mul_nonneg hd1_pos.le ht_pos.le)
      have h2d : 0 < 2 / d := div_pos zero_lt_two hd_pos
      dsimp only [σ]; linarith
    have hdisc : (σ - 1) ^ 2 + 4 * σ * 1 / d = (σ - 1 + 2 / d) ^ 2 + B := by
      dsimp only [B]; field_simp [hd_pos.ne']; ring
    have hbound := trace_smul_add_smul_le_of_mub hcard hQ hP hMUB hcomp
      (σ := σ) (τ := 1) (Or.inr zero_le_one)
    dsimp only at hbound
    have hsqrt := sqrt_sq_add_le hA_pos hB
    rw [← hdisc] at hsqrt
    have hRHS : (d / 2) * (σ + 1 + Real.sqrt ((σ - 1) ^ 2 + 4 * σ * 1 / d)) ≤
        d * σ + 1 + (1 - 1 / d) / (σ - 1 + 2 / d) := by
      set denom := σ - 1 + 2 / d
      have hdenom : denom ≠ 0 := hA_pos.ne'
      have h1 : (d / 2) * (σ + 1 + (denom + B / (2 * denom))) =
          d * σ + 1 + (1 - 1 / d) / denom := by
        dsimp only [B]
        calc (d / 2) * (σ + 1 + (denom + 4 * (1 - 1 / d) / d / (2 * denom)))
            = (d / 2) * (σ + 1 + (σ - 1 + 2 / d)) +
                (d / 2) * (4 * (1 - 1 / d) / d / (2 * denom)) := by dsimp only [denom]; ring
          _ = d * σ + 1 + (1 - 1 / d) / denom := by field_simp [hd_pos.ne', hdenom]; ring
      nlinarith
    have hLHS : σ * ((d - 1) * 1 + 1) + 1 * ((d - 1) * t + 1) = d * σ + (d - 1) * t + 1 := by
      ring
    have hlt_eps : (1 - 1 / d) / (σ - 1 + 2 / d) < (d - 1) * t := by
      have hlt_A : (1 - 1 / d) / ((d - 1) * t) < σ - 1 + 2 / d := by
        dsimp only [σ]; linarith [show 0 < 2 / d by positivity]
      have hprod : 0 < (d - 1) * t := mul_pos hd1_pos ht_pos
      calc (1 - 1 / d) / (σ - 1 + 2 / d)
          < (1 - 1 / d) / ((1 - 1 / d) / ((d - 1) * t)) :=
            div_lt_div_of_pos_left h1d (div_pos h1d hprod) hlt_A
        _ = (d - 1) * t := by field_simp [h1d.ne']
    linarith
  · rcases eq_or_lt_of_le hms with rfl | hs_gt
    · have ha_m : paramA 1 (Fintype.card n) (m₁ (Fintype.card n)) ^ 2 = 1 / (d - 1) := by
        have hrad : m₁ (Fintype.card n) * (d - 1) + 1 = 0 := by
          rw [hm_d]; field_simp [hd1_pos.ne']; ring
        have h1m : 1 - m₁ (Fintype.card n) = d / (d - 1) := by
          rw [hm_d]; field_simp [hd1_pos.ne']; ring
        rw [paramA_def, pow_one, div_pow]
        change (Real.sqrt (m₁ (Fintype.card n) * (d - 1) + 1) -
            Real.sqrt (1 - m₁ (Fintype.card n))) ^ 2 / Real.sqrt d ^ 2 = 1 / (d - 1)
        rw [hrad, Real.sqrt_zero, zero_sub, neg_sq, h1m,
          Real.sq_sqrt (div_nonneg hd_pos.le hd1_pos.le), Real.sq_sqrt hd_pos.le]
        field_simp [hd_pos.ne', hd1_pos.ne']
      rw [ha_m]
      by_contra ht_gt; push Not at ht_gt
      let ε : ℝ := (d - 1) * t - (d - 2)
      have hε : 0 < ε := by
        have hm1 : (d - 1) * (1 - 1 / (d - 1)) = d - 2 := by field_simp [hd1_pos.ne']; ring
        nlinarith
      let M : ℝ := 1 + (1 - 1 / d) / ε
      have hM_pos : 0 < M := add_pos zero_lt_one (div_pos h1d hε)
      let A : ℝ := M + 1 - 2 / d
      have hA_pos : 0 < A := by
        have : 2 / d ≤ 1 := (div_le_one hd_pos).mpr hd2
        dsimp only [A, M]; linarith
      have hdisc : (-M - 1) ^ 2 + 4 * (-M) * 1 / d = A ^ 2 + B := by
        dsimp only [A, B]; field_simp [hd_pos.ne']; ring
      have hbound := trace_smul_add_smul_le_of_mub hcard hQ hP hMUB hcomp
        (σ := -M) (τ := 1) (Or.inr zero_le_one)
      dsimp only at hbound
      have hm_zero : (d - 1) * m₁ (Fintype.card n) + 1 = 0 := by
        rw [hm_d]; field_simp [hd1_pos.ne']; ring
      have hsqrt := sqrt_sq_add_le hA_pos hB
      rw [← hdisc] at hsqrt
      have hRHS : (d / 2) * (-M + 1 + Real.sqrt ((-M - 1) ^ 2 + 4 * (-M) * 1 / d)) ≤
          d - 1 + (1 - 1 / d) / A := by
        have hA_eq' : -M + 1 + A = 2 - 2 / d := by dsimp only [A]; ring
        have h1 : (d / 2) * (-M + 1 + (A + B / (2 * A))) = d - 1 + (1 - 1 / d) / A := by
          dsimp only [B]
          calc (d / 2) * (-M + 1 + (A + 4 * (1 - 1 / d) / d / (2 * A)))
              = (d / 2) * (-M + 1 + A) + (d / 2) * (4 * (1 - 1 / d) / d / (2 * A)) := by ring
            _ = (d / 2) * (2 - 2 / d) + (d / 2) * (4 * (1 - 1 / d) / d / (2 * A)) := by
                  rw [hA_eq']
            _ = d - 1 + (1 - 1 / d) / A := by field_simp [hd_pos.ne', hA_pos.ne']; ring
        nlinarith
      have hlt_eps : (1 - 1 / d) / A < ε := by
        have hlt_A : (1 - 1 / d) / ε < A := by
          have : 2 / d ≤ 1 := (div_le_one hd_pos).mpr hd2
          dsimp only [A, M]; linarith
        calc (1 - 1 / d) / A < (1 - 1 / d) / ((1 - 1 / d) / ε) :=
              div_lt_div_of_pos_left h1d (div_pos h1d hε) hlt_A
          _ = ε := by field_simp [h1d.ne']
      rw [hm_zero, mul_zero, zero_add, one_mul] at hbound
      dsimp only [ε] at hlt_eps
      linarith
    · have hp_pos : 0 < (d - 1) * s + 1 := by
        have : -(1 : ℝ) < (d - 1) * s := by
          calc -(1 : ℝ) = (d - 1) * m₁ (Fintype.card n) := by
                rw [hm_d]; field_simp [hd1_pos.ne']
            _ < (d - 1) * s := mul_lt_mul_of_pos_left hs_gt hd1_pos
        linarith
      have hq_pos : 0 < 1 - s := sub_pos.mpr hs_lt
      let p : ℝ := Real.sqrt ((d - 1) * s + 1)
      let q : ℝ := Real.sqrt (1 - s)
      have hp0 : 0 < p := Real.sqrt_pos.mpr hp_pos
      have hq0 : 0 < q := Real.sqrt_pos.mpr hq_pos
      have hp2 : p ^ 2 = (d - 1) * s + 1 := Real.sq_sqrt hp_pos.le
      have hq2 : q ^ 2 = 1 - s := Real.sq_sqrt hq_pos.le
      have hpq_d : p ^ 2 + (d - 1) * q ^ 2 = d := by rw [hp2, hq2]; ring
      let σ : ℝ := (p - q) * (p + (d - 1) * q)
      let τ : ℝ := d * p * q
      have hτ0 : 0 < τ := by positivity
      have hdisc : (σ - τ) ^ 2 + 4 * σ * τ / d = d ^ 2 := by
        dsimp only [σ, τ]
        have hid : ((p - q) * (p + (d - 1) * q) - d * p * q) ^ 2 +
              4 * ((p - q) * (p + (d - 1) * q)) * (d * p * q) / d =
            (p ^ 2 + (d - 1) * q ^ 2) ^ 2 := by
          field_simp [hd_pos.ne']; ring
        rw [hid, hpq_d]
      have hbound := trace_smul_add_smul_le_of_mub hcard hQ hP hMUB hcomp
        (σ := σ) (τ := τ) (Or.inr hτ0.le)
      dsimp only at hbound
      rw [hdisc, Real.sqrt_sq hd_pos.le] at hbound
      have hRHS_eq : (d / 2) * (σ + τ + d) = d * p * (p + (d - 1) * q) := by
        dsimp only [σ, τ]
        have h1 : (p - q) * (p + (d - 1) * q) + d * p * q + d = 2 * p * (p + (d - 1) * q) := by
          linarith [show (p - q) * (p + (d - 1) * q) + d * p * q + (p ^ 2 + (d - 1) * q ^ 2) =
            2 * p * (p + (d - 1) * q) by ring]
        rw [h1]; ring
      have ha_eq : (p + (d - 1) * q) ^ 2 - d =
          d * (d - 1) * (1 - paramA 1 (Fintype.card n) s ^ 2) := by
        have hp_def : p = Real.sqrt (s * (d - 1) + 1) := by dsimp only [p]; ring_nf
        have hpa : paramA 1 (Fintype.card n) s = (p - q) / Real.sqrt d := by
          rw [paramA_def, pow_one, hp_def]
        rw [hpa, div_pow, Real.sq_sqrt hd_pos.le]
        have hid : d * (d - 1) * (1 - (p - q) ^ 2 / d) = (d - 1) * (d - (p - q) ^ 2) := by
          field_simp [hd_pos.ne']
        rw [hid]; linear_combination d * hpq_d
      have hdiff_eq : σ * ((d - 1) * s + 1) + τ * ((d - 1) * t + 1) -
          d * p * (p + (d - 1) * q) =
          d * (d - 1) * p * q * (t - (1 - paramA 1 (Fintype.card n) s ^ 2)) := by
        rw [← hp2]; dsimp only [σ, τ]
        have h1 : (p - q) * (p + (d - 1) * q) * p ^ 2 + d * p * q * ((d - 1) * t + 1) -
              d * p * (p + (d - 1) * q) =
            p * q * (d * (d - 1) * t + d - (p + (d - 1) * q) ^ 2) +
              p * (p + (d - 1) * q) * (p ^ 2 + (d - 1) * q ^ 2 - d) := by ring
        rw [h1, hpq_d, sub_self, mul_zero, add_zero,
          show d * (d - 1) * t + d - (p + (d - 1) * q) ^ 2 =
            d * (d - 1) * t - ((p + (d - 1) * q) ^ 2 - d) by ring, ha_eq]
        ring
      have hle0 : d * (d - 1) * p * q * (t - (1 - paramA 1 (Fintype.card n) s ^ 2)) ≤ 0 := by
        linarith
      have hfac_pos : 0 < d * (d - 1) * p * q := by positivity
      linarith [nonpos_of_mul_nonpos_right hle0 hfac_pos]

private lemma exists_swap_uniformNoisyMeter_neg {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    ∃ σ : X ≃ X, ∀ (s : ℝ) (x : X),
      Matrix.uniformNoisyMeter Q (-s) x = Matrix.uniformNoisyMeter Q s (σ x) := by
  classical
  have hX : Fintype.card X = 2 := by rw [hQ.card_eq, hcard]
  let e : X ≃ Fin 2 := Fintype.equivFinOfCardEq hX
  let σ : X ≃ X := (e.trans (Equiv.swap (0 : Fin 2) 1)).trans e.symm
  have hσ_ne : ∀ x : X, σ x ≠ x := fun x h ↦ by
    have he_apply : e (σ x) = Equiv.swap (0 : Fin 2) 1 (e x) :=
      Equiv.apply_symm_apply e (Equiv.swap (0 : Fin 2) 1 (e x))
    have he : Equiv.swap (0 : Fin 2) 1 (e x) = e x := by rw [← he_apply, h]
    have hfin : e x = 0 ∨ e x = 1 := by
      rcases Nat.eq_zero_or_pos (e x).val with hv | hv
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Fin.ext (by omega))
    rcases hfin with h0 | h1
    · simp [h0] at he
    · simp [h1] at he
  have hQ_swap : ∀ x : X, Q (σ x) = 1 - Q x := fun x ↦ by
    have herase : (Finset.univ.erase x : Finset X).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hX]
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp herase
    have hmem : σ x ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hσ_ne x, Finset.mem_univ _⟩
    rw [hx₀, Finset.mem_singleton] at hmem
    have hadd := Finset.add_sum_erase Finset.univ Q (Finset.mem_univ x)
    rw [hx₀, Finset.sum_singleton, hQ.isPOVM.sum_eq_one, ← hmem] at hadd
    exact eq_sub_of_add_eq' hadd
  refine ⟨σ, fun s x ↦ ?_⟩
  rw [Matrix.uniformNoisyMeter_apply, Matrix.uniformNoisyMeter_apply, hQ_swap x, hX]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_neg]; push_cast; ring

/-- In qubit dimension (`Fintype.card n = 2`), flipping the sign of `s` preserves compatibility
of uniformly noisy sharp meters. -/
theorem areCompatibleMeters_uniformNoisyMeter_neg_left_iff_of_card_two {X Y n : Type*} [Fintype X]
    [Fintype Y] [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2)
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (P : Y → Matrix n n ℂ) (s t : ℝ) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q (-s))
        (Matrix.uniformNoisyMeter P t) ↔
      Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s)
        (Matrix.uniformNoisyMeter P t) := by
  obtain ⟨σ, hσ⟩ := exists_swap_uniformNoisyMeter_neg hcard hQ
  have hcomp_reidx : ∀ (M₁ M₂ : X → Matrix n n ℂ) (N : Y → Matrix n n ℂ),
      (∀ x, M₁ x = M₂ (σ x)) → Matrix.AreCompatibleMeters M₂ N →
        Matrix.AreCompatibleMeters M₁ N := fun M₁ M₂ N hM h ↦ by
    obtain ⟨G, hG⟩ := (Matrix.areCompatibleMeters_iff _ _).mp h
    let eXY : X × Y ≃ X × Y := Equiv.prodCongr σ (Equiv.refl Y)
    refine (Matrix.areCompatibleMeters_iff _ _).mpr
      ⟨fun xy ↦ G (eXY xy), (Matrix.isJointMeter_iff _ _ _).mpr
        ⟨(Matrix.isPOVM_iff).mpr ⟨fun xy ↦ hG.isPOVM.posSemidef _, ?_⟩, fun x ↦ ?_, fun y ↦ ?_⟩⟩
    · rw [Equiv.sum_comp eXY]; exact hG.isPOVM.sum_eq_one
    · simpa [eXY, hM x] using hG.sum_fst (σ x)
    · simpa [eXY] using (Equiv.sum_comp σ (fun x ↦ G (x, y))).trans (hG.sum_snd y)
  constructor
  · intro h; refine hcomp_reidx _ _ _ (fun x ↦ ?_) h
    have h1 := hσ (-s) x; rwa [neg_neg] at h1
  · exact hcomp_reidx _ _ _ (hσ s)

/-- In qubit dimension (`Fintype.card n = 2`), flipping the sign of both visibilities preserves
compatibility of uniformly noisy sharp meters. -/
theorem areCompatibleMeters_uniformNoisyMeter_abs_iff_of_card_two {X Y n : Type*} [Fintype X]
    [Fintype Y] [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2)
    {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ}
    (hP : Matrix.IsSharpPOVM P) (s t : ℝ) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t) ↔
      Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q |s|)
        (Matrix.uniformNoisyMeter P |t|) := by
  have hL : ∀ a b : ℝ,
      Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q a) (Matrix.uniformNoisyMeter P b) ↔
        Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q |a|)
          (Matrix.uniformNoisyMeter P b) := fun a b ↦ by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha, ← areCompatibleMeters_uniformNoisyMeter_neg_left_iff_of_card_two
        hcard hQ P (-a) b, neg_neg]
  have hR : ∀ a b : ℝ,
      Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q a) (Matrix.uniformNoisyMeter P b) ↔
        Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q a)
          (Matrix.uniformNoisyMeter P |b|) := fun a b ↦ by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, Matrix.areCompatibleMeters_comm,
        Matrix.areCompatibleMeters_comm (Matrix.uniformNoisyMeter Q a),
        ← areCompatibleMeters_uniformNoisyMeter_neg_left_iff_of_card_two hcard hP Q (-b) a, neg_neg]
  exact (hL s t).trans (hR |s| t)

end MUBNecessity

/-! ### 3. Main Theorems: Theorems 1 and 3 (`\label{thm:QP+II}` and `\label{thm:QP+II_neg}`) -/

section MainCompatibilityTheorems

private lemma convex_seg_right {R : ℝ × ℝ → Prop}
    (hconv : ∀ p₁ p₂ : ℝ × ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → R p₁ → R p₂ →
      R (a * p₁.1 + b * p₂.1, a * p₁.2 + b * p₂.2))
    {s t u : ℝ} (ht0 : 0 ≤ t) (htu : t ≤ u) (hs0 : R (s, 0)) (hsu : R (s, u)) : R (s, t) := by
  rcases eq_or_lt_of_le (ht0.trans htu) with rfl | hu0
  · rwa [le_antisymm htu ht0]
  · have hab : (u - t) / u + t / u = 1 := by field_simp [hu0.ne']; ring
    have hpt := hconv (s, 0) (s, u) ((u - t) / u) (t / u)
      (div_nonneg (sub_nonneg.mpr htu) hu0.le) (div_nonneg ht0 hu0.le) hab hs0 hsu
    dsimp only at hpt
    have h1 : (u - t) / u * s + t / u * s = s := by field_simp [hu0.ne']; ring
    have h2 : (u - t) / u * 0 + t / u * u = t := by
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hu0.ne']
    rwa [h1, h2] at hpt

private lemma neg_triangle_hull {R : ℝ × ℝ → Prop}
    (hconv : ∀ p₁ p₂ : ℝ × ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → R p₁ → R p₂ →
      R (a * p₁.1 + b * p₂.1, a * p₁.2 + b * p₂.2))
    {m s t : ℝ} (hm0 : m < 0) (hms : m ≤ s) (hst : s ≤ t) (ht0 : t < 0)
    (h00 : R (0, 0)) (hm0' : R (m, 0)) (hmm : R (m, m)) : R (s, t) := by
  have hs0 : s < 0 := hst.trans_lt ht0
  let y : ℝ := (t / s) * m
  have hts_nonneg : 0 ≤ t / s := div_nonneg_of_nonpos ht0.le hs0.le
  have hts_le : t / s ≤ 1 := by rw [div_le_iff_of_neg hs0, one_mul]; exact hst
  have hmy : R (m, y) := by
    have h := hconv (m, 0) (m, m) (1 - t / s) (t / s) (sub_nonneg.mpr hts_le) hts_nonneg
      (sub_add_cancel _ _) hm0' hmm
    dsimp only at h
    rwa [show (1 - t / s) * m + t / s * m = m by ring, mul_zero, zero_add] at h
  have hsm_nonneg : 0 ≤ s / m := div_nonneg_of_nonpos hs0.le hm0.le
  have hsm_le : s / m ≤ 1 := by rw [div_le_iff_of_neg hm0, one_mul]; exact hms
  have hst' := hconv (0, 0) (m, y) (1 - s / m) (s / m) (sub_nonneg.mpr hsm_le) hsm_nonneg
    (sub_add_cancel _ _) h00 hmy
  dsimp only at hst'
  have hs_eq : (1 - s / m) * 0 + s / m * m = s := by
    rw [mul_zero, zero_add, div_mul_cancel₀ _ hm0.ne]
  have ht_eq : (1 - s / m) * 0 + s / m * y = t := by
    dsimp only [y]; rw [mul_zero, zero_add]
    calc s / m * (t / s * m) = (s / m * m) * (t / s) := by ring
      _ = s * (t / s) := by rw [div_mul_cancel₀ _ hm0.ne]
      _ = t := mul_div_cancel₀ _ hs0.ne
  rwa [hs_eq, ht_eq] at hst'

/-- **Theorem 1(a)**: for `2 ≤ d`, mutually unbiased sharp meters `Q, P`,
and `(s, t) ∈ [0, 1] × [0, 1]`, `Q_s` and `P_t` are compatible iff
`s + t - 1 ≤ (2 / √d) * √((1 - s) * (1 - t))`. -/
theorem thm_QP_II_a {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t) ↔
      s + t - 1 ≤ (2 / Real.sqrt (Fintype.card n)) * Real.sqrt ((1 - s) * (1 - t)) := by
  have hms : m₁ (Fintype.card n) ≤ s := (m₁_lt_zero hcard).le.trans hs0
  have hmt : m₁ (Fintype.card n) ≤ t := (m₁_lt_zero hcard).le.trans ht0
  have hequiv := comp_ineq_iff_le_one_sub_paramA_sq (by decide : 1 ≤ 1) hcard hs0 hs1 ht0 ht1
  simp only [pow_one] at hequiv
  rw [hequiv]
  constructor
  · intro hcomp
    exact ⟨snd_le_one_sub_paramA_sq_of_areCompatibleMeters hcard hQ hP hMUB hms hs1 hcomp,
      snd_le_one_sub_paramA_sq_of_areCompatibleMeters hcard hP hQ hMUB.symm hmt ht1 hcomp.symm⟩
  · rintro ⟨ht_ub, _⟩
    refine convex_seg_right (R := fun p ↦ Matrix.AreCompatibleMeters
        (Matrix.uniformNoisyMeter Q p.1) (Matrix.uniformNoisyMeter P p.2))
      (fun p₁ p₂ a b ha hb hab h₁ h₂ ↦ areCompatibleMeters_convex_params h₁ h₂ ha hb hab)
      ht0 ht_ub (areCompatibleMeters_uniformNoisyMeter_zero_right hcard hQ hP hms hs1)
      ((Matrix.areCompatibleMeters_iff _ _).mpr
        ⟨optJointMeter Q P s, isJointMeter_optJointMeter hcard hQ hP hMUB hms hs1⟩)

/-- Membership characterization for `compatibilityRegionMeters Q P`. -/
theorem mem_compatibilityRegionMeters_iff {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (s t : ℝ) :
    (s, t) ∈ compatibilityRegionMeters Q P ↔
      0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        s + t - 1 ≤ (2 / Real.sqrt (Fintype.card n)) * Real.sqrt ((1 - s) * (1 - t)) := by
  rw [mem_compatibilityRegionMeters]
  exact ⟨fun ⟨h1, h2, h3, h4, hc⟩ ↦ ⟨h1, h2, h3, h4, (thm_QP_II_a hcard hQ hP hMUB h1 h2 h3 h4).mp
      hc⟩, fun ⟨h1, h2, h3, h4, hi⟩ ↦ ⟨h1, h2, h3, h4,
      (thm_QP_II_a hcard hQ hP hMUB h1 h2 h3 h4).mpr hi⟩⟩

/-- **Theorem 1(b)**: for `2 ≤ d` and `(s, t) ∈ [0, 1] × [0, 1]`, the
depolarizing channels `I_s` and `I_t` are compatible iff
`s + t - 1 ≤ (2 / d) * √((1 - s) * (1 - t))`. -/
theorem thm_QP_II_b (n : Type*) [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Matrix.AreCompatibleChannels (Matrix.depolarizingMap n s) (Matrix.depolarizingMap n t) ↔
      s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t)) := by
  let Q : n → Matrix n n ℂ := fun x ↦ Matrix.ketBraProj (EuclideanSpace.basisFun n ℂ x)
  have hQ : Matrix.IsSharpPOVM Q :=
    (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mpr
      ⟨EuclideanSpace.basisFun n ℂ, fun _ ↦ rfl⟩
  constructor
  · intro hcomp
    have hmem : (s, t) ∈ compatibilityRegionMeterChannel Q :=
      compatibilityRegionChannels_subset_meterChannel hQ
        ((mem_compatibilityRegionChannels n s t).mpr ⟨hs0, hs1, ht0, ht1, hcomp⟩)
    exact (mem_compatibilityRegionMeterChannel_iff hcard hQ s t).mp hmem |>.2.2.2.2
  · intro hineq
    have hequiv := comp_ineq_iff_le_one_sub_paramA_sq (by decide : 1 ≤ 2) hcard hs0 hs1 ht0 ht1
    rw [show ((Fintype.card n : ℝ) ^ (2 : ℕ)) = (Fintype.card n : ℝ) ^ 2 by ring,
      Real.sqrt_sq (Nat.cast_nonneg _)] at hequiv
    obtain ⟨ht_ub, _⟩ := hequiv.mp hineq
    have hms : m₂ (Fintype.card n) ≤ s := (m₂_lt_zero hcard).le.trans hs0
    refine convex_seg_right (R := fun p ↦ Matrix.AreCompatibleChannels
        (Matrix.depolarizingMap n p.1) (Matrix.depolarizingMap n p.2))
      (fun p₁ p₂ a b ha hb hab h₁ h₂ ↦ areCompatibleChannels_convex_params n h₁ h₂ ha hb hab)
      ht0 ht_ub (areCompatibleChannels_depolarizingMap_zero_right n hcard hms hs1)
      ((Matrix.areCompatibleChannels_iff _ _).mpr
        ⟨optClonerChannel n s, isJointChannel_optClonerChannel hcard hms hs1⟩)

/-- Membership characterization for `compatibilityRegionChannels n`. -/
theorem mem_compatibilityRegionChannels_iff (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) (s t : ℝ) :
    (s, t) ∈ compatibilityRegionChannels n ↔
      0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * Real.sqrt ((1 - s) * (1 - t)) := by
  rw [mem_compatibilityRegionChannels]
  exact ⟨fun ⟨h1, h2, h3, h4, hc⟩ ↦ ⟨h1, h2, h3, h4, (thm_QP_II_b n hcard h1 h2 h3 h4).mp hc⟩,
    fun ⟨h1, h2, h3, h4, hi⟩ ↦ ⟨h1, h2, h3, h4, (thm_QP_II_b n hcard h1 h2 h3 h4).mpr hi⟩⟩

private lemma thm_QP_II_neg_a_aux {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hd3 : 3 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {a b : ℝ}
    (hma : m₁ (Fintype.card n) ≤ a) (ha1 : a ≤ 1)
    (hab : a ≤ b) (hbub : b ≤ 1 - paramA 1 (Fintype.card n) a ^ 2) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q a)
      (Matrix.uniformNoisyMeter P b) := by
  have hcard : 2 ≤ Fintype.card n := by omega
  by_cases hb0 : 0 ≤ b
  · exact convex_seg_right (R := fun p ↦ Matrix.AreCompatibleMeters
        (Matrix.uniformNoisyMeter Q p.1) (Matrix.uniformNoisyMeter P p.2))
      (fun p₁ p₂ c d hc hd hcd h₁ h₂ ↦ areCompatibleMeters_convex_params h₁ h₂ hc hd hcd)
      hb0 hbub (areCompatibleMeters_uniformNoisyMeter_zero_right hcard hQ hP hma ha1)
      ((Matrix.areCompatibleMeters_iff _ _).mpr
        ⟨optJointMeter Q P a, isJointMeter_optJointMeter hcard hQ hP hMUB hma ha1⟩)
  · push Not at hb0
    exact neg_triangle_hull (R := fun p ↦ Matrix.AreCompatibleMeters
        (Matrix.uniformNoisyMeter Q p.1) (Matrix.uniformNoisyMeter P p.2))
      (fun p₁ p₂ c d hc hd hcd h₁ h₂ ↦ areCompatibleMeters_convex_params h₁ h₂ hc hd hcd)
      (m₁_lt_zero hcard) hma hab hb0
      (areCompatibleMeters_uniformNoisyMeter_zero_right hcard hQ hP (m₁_lt_zero hcard).le
        zero_le_one)
      (areCompatibleMeters_uniformNoisyMeter_zero_right hcard hQ hP le_rfl
        ((m₁_lt_zero hcard).le.trans zero_le_one))
      ((Matrix.areCompatibleMeters_iff _ _).mpr
        ⟨cornerJointMeter Q P, isJointMeter_cornerJointMeter hd3 hQ hP hMUB⟩)

/-- **Theorem 3(a)**: for `2 ≤ d`, mutually unbiased sharp meters
`Q, P`, and `(s, t) ∈ [m₁ d, 1] × [m₁ d, 1]`, `Q_s` and `P_t` are compatible iff either
`d = 2 ∧ s^2 + t^2 ≤ 1`, or `3 ≤ d ∧ s + t - 1 ≤ (2 / d) * (min s t - 1 + √((min s t)^2 (1 - d) +
min s t (d - 2) + 1))`. -/
theorem thm_QP_II_neg_a {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ}
    (hms : m₁ (Fintype.card n) ≤ s) (hs1 : s ≤ 1)
    (hmt : m₁ (Fintype.card n) ≤ t) (ht1 : t ≤ 1) :
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t) ↔
      (Fintype.card n = 2 ∧ s ^ 2 + t ^ 2 ≤ 1) ∨
      (3 ≤ Fintype.card n ∧ s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * (min s t - 1 +
        Real.sqrt ((min s t) ^ 2 * (1 - (Fintype.card n : ℝ)) +
          min s t * ((Fintype.card n : ℝ) - 2) + 1))) := by
  rcases Nat.eq_or_lt_of_le hcard with hd2_eq | hd3
  · have hd2 : Fintype.card n = 2 := hd2_eq.symm
    have hms1 : -1 ≤ s := by rw [m₁_def, hd2] at hms; norm_num at hms; exact hms
    have hmt1 : -1 ≤ t := by rw [m₁_def, hd2] at hmt; norm_num at hmt; exact hmt
    have has1 : |s| ≤ 1 := abs_le.mpr ⟨hms1, hs1⟩
    have hat1 : |t| ≤ 1 := abs_le.mpr ⟨hmt1, ht1⟩
    rw [areCompatibleMeters_uniformNoisyMeter_abs_iff_of_card_two hd2 hQ hP s t,
      thm_QP_II_a hcard hQ hP hMUB (abs_nonneg s) has1 (abs_nonneg t) hat1, hd2, Nat.cast_two,
      comp_ineq_qubit_iff_sq_add_sq_le_one (abs_nonneg s) has1 (abs_nonneg t) hat1,
      sq_abs, sq_abs]
    simp only [true_and, show ¬(3 ≤ 2) by decide, false_and, or_false]
  · have hd3_le : 3 ≤ Fintype.card n := hd3
    have hfalse2 : ¬Fintype.card n = 2 := by omega
    simp only [hfalse2, false_and, hd3_le, true_and, false_or]
    have hequiv := neg_comp_ineq_iff_le_one_sub_paramA_sq (by decide : 1 ≤ 1) hcard
      (by simpa [m₁_def, pow_one] using hms) hs1 (by simpa [m₁_def, pow_one] using hmt)
    simp only [pow_one] at hequiv
    rw [hequiv]
    constructor
    · intro hcomp
      refine ⟨min_le_max, ?_⟩
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst, max_eq_right hst]
        exact snd_le_one_sub_paramA_sq_of_areCompatibleMeters hcard hQ hP hMUB hms hs1 hcomp
      · rw [min_eq_right hts, max_eq_left hts]
        exact snd_le_one_sub_paramA_sq_of_areCompatibleMeters hcard hP hQ hMUB.symm hmt ht1
          hcomp.symm
    · rintro ⟨_, hmax⟩
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst, max_eq_right hst] at hmax
        exact thm_QP_II_neg_a_aux hd3_le hQ hP hMUB hms hs1 hst hmax
      · rw [min_eq_right hts, max_eq_left hts] at hmax
        exact (thm_QP_II_neg_a_aux hd3_le hP hQ hMUB.symm hmt ht1 hts hmax).symm

/-- Membership characterization for `extCompatibilityRegionMeters Q P`. -/
theorem mem_extCompatibilityRegionMeters_iff {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (s t : ℝ) :
    (s, t) ∈ extCompatibilityRegionMeters Q P ↔
      m₁ (Fintype.card n) ≤ s ∧ s ≤ 1 ∧ m₁ (Fintype.card n) ≤ t ∧ t ≤ 1 ∧
        ((Fintype.card n = 2 ∧ s ^ 2 + t ^ 2 ≤ 1) ∨
         (3 ≤ Fintype.card n ∧ s + t - 1 ≤ (2 / (Fintype.card n : ℝ)) * (min s t - 1 +
           Real.sqrt ((min s t) ^ 2 * (1 - (Fintype.card n : ℝ)) +
             min s t * ((Fintype.card n : ℝ) - 2) + 1)))) := by
  rw [mem_extCompatibilityRegionMeters]
  exact ⟨fun ⟨h1, h2, h3, h4, hc⟩ ↦
      ⟨h1, h2, h3, h4, (thm_QP_II_neg_a hcard hQ hP hMUB h1 h2 h3 h4).mp hc⟩,
    fun ⟨h1, h2, h3, h4, hi⟩ ↦
      ⟨h1, h2, h3, h4, (thm_QP_II_neg_a hcard hQ hP hMUB h1 h2 h3 h4).mpr hi⟩⟩

/-- **Theorem 3(b)**: for `2 ≤ d` and `(s, t) ∈ [m₂ d, 1] × [m₂ d, 1]`,
`I_s` and `I_t` are compatible iff `s + t - 1 ≤ (2 / d^2) * (min s t - 1 + √((min s t)^2 (1 - d^2)
+ min s t (d^2 - 2) + 1))`. -/
theorem thm_QP_II_neg_b (n : Type*) [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n)
    {s t : ℝ} (hms : m₂ (Fintype.card n) ≤ s) (hs1 : s ≤ 1)
    (hmt : m₂ (Fintype.card n) ≤ t) (ht1 : t ≤ 1) :
    Matrix.AreCompatibleChannels (Matrix.depolarizingMap n s) (Matrix.depolarizingMap n t) ↔
      s + t - 1 ≤ (2 / (Fintype.card n : ℝ) ^ 2) * (min s t - 1 +
        Real.sqrt ((min s t) ^ 2 * (1 - (Fintype.card n : ℝ) ^ 2) +
          min s t * ((Fintype.card n : ℝ) ^ 2 - 2) + 1)) := by
  have hequiv := neg_comp_ineq_iff_le_one_sub_paramA_sq (by decide : 1 ≤ 2) hcard
    (by simpa [m₂_def] using hms) hs1 (by simpa [m₂_def] using hmt)
  rw [hequiv]
  let Q : n → Matrix n n ℂ := fun x ↦ Matrix.ketBraProj (EuclideanSpace.basisFun n ℂ x)
  have hQ : Matrix.IsSharpPOVM Q :=
    (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mpr
      ⟨EuclideanSpace.basisFun n ℂ, fun _ ↦ rfl⟩
  constructor
  · intro hcomp
    have hst_mem := (mem_extCompatibilityRegionMeterChannel_iff hcard hQ s t).mp
      (extCompatibilityRegionChannels_subset_meterChannel hcard hQ
        ((mem_extCompatibilityRegionChannels n s t).mpr ⟨hms, hs1, hmt, ht1, hcomp⟩))
    have hts_mem := (mem_extCompatibilityRegionMeterChannel_iff hcard hQ t s).mp
      (extCompatibilityRegionChannels_subset_meterChannel hcard hQ
        ((mem_extCompatibilityRegionChannels n t s).mpr ⟨hmt, ht1, hms, hs1, hcomp.symm⟩))
    refine ⟨min_le_max, ?_⟩
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, max_eq_right hst, one_sub_paramA_sq_eq_sMax hcard hms hs1]
      exact hts_mem.2.2.2.2.2
    · rw [min_eq_right hts, max_eq_left hts, one_sub_paramA_sq_eq_sMax hcard hmt ht1]
      exact hst_mem.2.2.2.2.2
  · rintro ⟨_, hmax⟩
    suffices haux : ∀ {a b : ℝ}, m₂ (Fintype.card n) ≤ a → a ≤ 1 →
        a ≤ b → b ≤ 1 - paramA 2 (Fintype.card n) a ^ 2 →
        Matrix.AreCompatibleChannels (Matrix.depolarizingMap n a)
          (Matrix.depolarizingMap n b) by
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst, max_eq_right hst] at hmax
        exact haux hms hs1 hst hmax
      · rw [min_eq_right hts, max_eq_left hts] at hmax
        exact (haux hmt ht1 hts hmax).symm
    intro a b hma ha1 hab hbub
    by_cases hb0 : 0 ≤ b
    · exact convex_seg_right (R := fun p ↦ Matrix.AreCompatibleChannels
          (Matrix.depolarizingMap n p.1) (Matrix.depolarizingMap n p.2))
        (fun p₁ p₂ c d hc hd hcd h₁ h₂ ↦ areCompatibleChannels_convex_params n h₁ h₂ hc hd hcd)
        hb0 hbub (areCompatibleChannels_depolarizingMap_zero_right n hcard hma ha1)
        ((Matrix.areCompatibleChannels_iff _ _).mpr
          ⟨optClonerChannel n a, isJointChannel_optClonerChannel hcard hma ha1⟩)
    · push Not at hb0
      exact neg_triangle_hull (R := fun p ↦ Matrix.AreCompatibleChannels
          (Matrix.depolarizingMap n p.1) (Matrix.depolarizingMap n p.2))
        (fun p₁ p₂ c d hc hd hcd h₁ h₂ ↦ areCompatibleChannels_convex_params n h₁ h₂ hc hd hcd)
        (m₂_lt_zero hcard) hma hab hb0
        (areCompatibleChannels_depolarizingMap_zero_right n hcard (m₂_lt_zero hcard).le zero_le_one)
        (areCompatibleChannels_depolarizingMap_zero_right n hcard le_rfl
          ((m₂_lt_zero hcard).le.trans zero_le_one))
        ((Matrix.areCompatibleChannels_iff _ _).mpr
          ⟨cornerClonerChannel n, isJointChannel_cornerClonerChannel hcard⟩)

/-- Membership characterization for `extCompatibilityRegionChannels n`. -/
theorem mem_extCompatibilityRegionChannels_iff (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) (s t : ℝ) :
    (s, t) ∈ extCompatibilityRegionChannels n ↔
      m₂ (Fintype.card n) ≤ s ∧ s ≤ 1 ∧ m₂ (Fintype.card n) ≤ t ∧ t ≤ 1 ∧
        s + t - 1 ≤ (2 / (Fintype.card n : ℝ) ^ 2) * (min s t - 1 +
          Real.sqrt ((min s t) ^ 2 * (1 - (Fintype.card n : ℝ) ^ 2) +
            min s t * ((Fintype.card n : ℝ) ^ 2 - 2) + 1)) := by
  rw [mem_extCompatibilityRegionChannels]
  exact ⟨fun ⟨h1, h2, h3, h4, hc⟩ ↦ ⟨h1, h2, h3, h4, (thm_QP_II_neg_b n hcard h1 h2 h3 h4).mp hc⟩,
    fun ⟨h1, h2, h3, h4, hi⟩ ↦ ⟨h1, h2, h3, h4, (thm_QP_II_neg_b n hcard h1 h2 h3 h4).mpr hi⟩⟩

end MainCompatibilityTheorems

/-! ### 4. Chain Inclusions, `d²` Correspondence, Corners, Symmetry, and Boundary Geometry -/

section ChainCornersSymmetryAndGeometry

/-- For nonnegative noise parameters, `CR(I, I) = CR(Q, I)` for every sharp meter `Q`
(`\label{eq:chain}`, line 842). -/
theorem compatibilityRegionChannels_eq_meterChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    compatibilityRegionChannels n = compatibilityRegionMeterChannel Q := by
  ext ⟨s, t⟩
  rw [mem_compatibilityRegionChannels_iff n hcard, mem_compatibilityRegionMeterChannel_iff hcard hQ]

/-- Strict chain inclusion `CR(Q, I) ⊂ CR(Q, P)` for mutually unbiased sharp meters `Q, P`
(`\label{eq:chain}`, line 842), witnessed at the symmetric point `(symmNoiseParam 1 d,
symmNoiseParam 1 d)`. -/
theorem compatibilityRegionMeterChannel_ssubset_meters {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    compatibilityRegionMeterChannel Q ⊂ compatibilityRegionMeters Q P := by
  refine ⟨compatibilityRegionMeterChannel_subset_meters hP, ?_⟩
  intro hsub
  let s := symmNoiseParam 1 (Fintype.card n)
  obtain ⟨hs0, hs1⟩ := symmNoiseParam_mem_Icc 1 (Fintype.card n)
  have hmem_meters : (s, s) ∈ compatibilityRegionMeters Q P :=
    (mem_compatibilityRegionMeters Q P s s).mpr ⟨hs0, hs1, hs0, hs1,
      (Matrix.areCompatibleMeters_iff _ _).mpr
        ⟨optJointMeter Q P s, isJointMeter_optJointMeter_symm hcard hQ hP hMUB⟩⟩
  have hineq :=
    ((mem_compatibilityRegionMeterChannel_iff hcard hQ s s).mp (hsub hmem_meters)).2.2.2.2
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hd_pos : (0 : ℝ) < Fintype.card n := by linarith
  let rd : ℝ := Real.sqrt (Fintype.card n)
  have hsd_gt1 : 1 < rd := Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < Fintype.card n)
  have hsd1 : rd + 1 ≠ 0 := by positivity
  have hs_def : s = (rd + 2) / (2 * (rd + 1)) := by simp only [s, symmNoiseParam_def, pow_one, rd]
  have h2s : s + s - 1 = 1 / (rd + 1) := by rw [hs_def]; field_simp [hsd1]; ring
  have h1s : 1 - s = rd / (2 * (rd + 1)) := by rw [hs_def]; field_simp [hsd1]; ring
  rw [h2s, Real.sqrt_mul_self (sub_nonneg.mpr hs1), h1s] at hineq
  have hsq : rd ^ 2 = Fintype.card n := Real.sq_sqrt hd_pos.le
  have hRHS : (2 / (Fintype.card n : ℝ)) * (rd / (2 * (rd + 1))) = 1 / (rd * (rd + 1)) := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * (rd + 1) * hsq
  rw [hRHS] at hineq
  have hlt : 1 / (rd * (rd + 1)) < 1 / (rd + 1) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by nlinarith)
  linarith

/-- Strict extended inclusion `ECR(I, I) ⊂ ECR(Q, I)` for every sharp meter `Q` in dimension
`2 ≤ d`, witnessed at `(m₂ d, 1 - 1 / d^2)`. -/
theorem extCompatibilityRegionChannels_ssubset_meterChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    extCompatibilityRegionChannels n ⊂ extCompatibilityRegionMeterChannel Q := by
  refine ⟨extCompatibilityRegionChannels_subset_meterChannel hcard hQ, ?_⟩
  intro hsub
  let d : ℕ := Fintype.card n
  let D : ℝ := (d : ℝ) ^ 2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hcard
  have hD4 : 4 ≤ D := by dsimp only [D]; nlinarith
  have hD1 : 0 < D - 1 := by linarith
  have hD0 : 0 < D := by linarith
  let s : ℝ := m₂ d
  let t : ℝ := 1 - 1 / D
  have hmt : m₂ d ≤ t :=
    (m₂_lt_zero hcard).le.trans (sub_nonneg.mpr ((div_le_one hD0).mpr (by linarith)))
  have ht1 : t ≤ 1 := sub_le_self 1 (by positivity)
  have hmem_mc : (s, t) ∈ extCompatibilityRegionMeterChannel Q := by
    rw [mem_extCompatibilityRegionMeterChannel_iff hcard hQ]
    refine ⟨m₁_le_m₂ hcard, (m₂_lt_zero hcard).le.trans zero_le_one, hmt, ht1, ?_,
      (m₂_lt_zero hcard).le.trans (sMax_nonneg hcard hmt ht1)⟩
    have hth : tThresh d t = t := by
      rcases Nat.eq_or_lt_of_le hcard with hd_eq | _
      · have hd2_nat : d = 2 := hd_eq.symm; rw [hd2_nat, tThresh_of_two]
      · apply tThresh_of_ge
        have hhalf : ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ 1 / 2 :=
          (div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
        have ht_half : 1 / 2 ≤ t := by
          dsimp only [t]
          have : 1 / D ≤ 1 / 2 := (div_le_div_iff₀ hD0 (by norm_num)).mpr (by linarith)
          linarith
        exact hhalf.trans ht_half
    have hrad_eq : (1 - D) * t ^ 2 + (D - 2) * t + 1 = (D ^ 2 - D + 1) / D ^ 2 := by
      dsimp only [t]; field_simp [hD0.ne']; ring
    have hrad_ge : (D - 1) / D ≤ Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1) := by
      rw [hrad_eq]; refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_div_iff₀ (pow_pos hD0 2) (pow_pos hD0 2)]
      nlinarith [sq_pos_of_pos hD0]
    have hge_fac : D / (2 * (D - 1)) ≤ 1 - t +
        Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1) := by
      have h1 : 1 - t + Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1) ≥ 1 := by
        have hadd : (1 / D) + (D - 1) / D = 1 := by field_simp [hD0.ne']; ring
        dsimp only [t]; linarith
      have hle1 : D / (2 * (D - 1)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    rw [sMin_def, hth]
    change -(2 / D) * (1 - t + Real.sqrt ((1 - D) * t ^ 2 + (D - 2) * t + 1)) ≤ s
    have hm_eq : s = -(2 / D) * (D / (2 * (D - 1))) := by
      dsimp only [s, D]; rw [m₂_def]; field_simp [hD0.ne', hD1.ne']
    rw [hm_eq]
    exact mul_le_mul_of_nonpos_left hge_fac (neg_nonpos.mpr (by positivity))
  have hineq := ((mem_extCompatibilityRegionChannels_iff n hcard s t).mp (hsub hmem_mc)).2.2.2.2
  have hs_lt_t : s ≤ t :=
    (m₂_lt_zero hcard).le.trans (sub_nonneg.mpr ((div_le_one hD0).mpr (by linarith)))
  rw [min_eq_left hs_lt_t] at hineq
  have hmD : s = -(1 / (D - 1)) := by dsimp only [s, D]; rw [m₂_def]
  have hrad_zero : s ^ 2 * (1 - D) + s * (D - 2) + 1 = 0 := by
    rw [hmD]; field_simp [hD1.ne']; ring
  change s + t - 1 ≤
      (2 / D) * (s - 1 + Real.sqrt (s ^ 2 * (1 - D) + s * (D - 2) + 1)) at hineq
  rw [hrad_zero, Real.sqrt_zero, add_zero] at hineq
  have hRHS : (2 / D) * (s - 1) = -(2 / (D - 1)) := by
    rw [hmD]; field_simp [hD0.ne', hD1.ne']; ring
  have hLHS : s + t - 1 = -(1 / (D - 1)) - 1 / D := by rw [hmD]; dsimp only [t]; ring
  rw [hRHS, hLHS] at hineq
  have hlt : 1 / D < 1 / (D - 1) := div_lt_div_of_pos_left one_pos hD1 (by linarith)
  have hle : 1 / (D - 1) ≤ 1 / D := by
    linarith [show -(2 / (D - 1)) = -2 * (1 / (D - 1)) by ring]
  linarith

/-- Strict extended inclusion `ECR(Q, I) ⊂ ECR(Q, P)` for mutually unbiased sharp meters `Q, P`
in dimension `2 ≤ d`. -/
theorem extCompatibilityRegionMeterChannel_ssubset_meters {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    extCompatibilityRegionMeterChannel Q ⊂ extCompatibilityRegionMeters Q P := by
  refine ⟨extCompatibilityRegionMeterChannel_subset_meters hcard hP, ?_⟩
  intro hsub
  obtain ⟨hcr_sub, hne⟩ := compatibilityRegionMeterChannel_ssubset_meters hcard hQ hP hMUB
  apply hne; intro p hp
  have hp_inter : p ∈ extCompatibilityRegionMeters Q P ∩
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rwa [← compatibilityRegionMeters_eq_inter hcard Q P]
  have hp_mc : p ∈ extCompatibilityRegionMeterChannel Q ∩
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := ⟨hsub hp_inter.1, hp_inter.2⟩
  rwa [← compatibilityRegionMeterChannel_eq_inter hcard Q] at hp_mc

/-- Dimension-squaring correspondence (Section 2): `CR(I, I)` in dimension `d` coincides with
`CR(Q', P')` for any mutually unbiased sharp meters `Q', P'` in dimension `d²`. -/
theorem compatibilityRegionChannels_eq_meters_sq {X' Y' n n' : Type*} [Fintype X'] [Fintype Y']
    [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (hcard : 2 ≤ Fintype.card n) (hsq : Fintype.card n' = Fintype.card n ^ 2)
    {Q' : X' → Matrix n' n' ℂ} (hQ' : Matrix.IsSharpPOVM Q')
    {P' : Y' → Matrix n' n' ℂ} (hP' : Matrix.IsSharpPOVM P')
    (hMUB' : Matrix.AreMutuallyUnbiasedPOVMs Q' P') :
    compatibilityRegionChannels n = compatibilityRegionMeters Q' P' := by
  have hcard' : 2 ≤ Fintype.card n' := by
    rw [hsq]; exact le_trans hcard (Nat.le_self_pow (by decide) _)
  ext ⟨s, t⟩
  rw [mem_compatibilityRegionChannels_iff n hcard,
    mem_compatibilityRegionMeters_iff hcard' hQ' hP' hMUB', hsq, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Corner admissibility for `ECR(Q, P)`: `(m₁ d, m₁ d) ∈ ECR(Q, P)` iff `3 ≤ d`. -/
theorem corner_mem_extCompatibilityRegionMeters_iff {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) :
    (m₁ (Fintype.card n), m₁ (Fintype.card n)) ∈ extCompatibilityRegionMeters Q P ↔
      3 ≤ Fintype.card n := by
  constructor
  · intro hmem
    by_contra hlt3; have hd2 : Fintype.card n = 2 := by omega
    have hcirc := ((mem_extCompatibilityRegionMeters_iff hcard hQ hP hMUB _ _).mp hmem).2.2.2.2
    rcases hcirc with ⟨_, hsq⟩ | ⟨h3, _⟩
    · rw [hd2, m₁_def] at hsq; norm_num at hsq
    · omega
  · intro hd3
    have hm1 : m₁ (Fintype.card n) ≤ 1 := (m₁_lt_zero hcard).le.trans zero_le_one
    exact (mem_extCompatibilityRegionMeters Q P _ _).mpr ⟨le_rfl, hm1, le_rfl, hm1,
      (Matrix.areCompatibleMeters_iff _ _).mpr
        ⟨cornerJointMeter Q P, isJointMeter_cornerJointMeter hd3 hQ hP hMUB⟩⟩

/-- Corner admissibility for `ECR(I, I)`: `(m₂ d, m₂ d) ∈ ECR(I, I)` in every dimension `2 ≤ d`. -/
theorem corner_mem_extCompatibilityRegionChannels (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    (m₂ (Fintype.card n), m₂ (Fintype.card n)) ∈ extCompatibilityRegionChannels n := by
  have hm2 : m₂ (Fintype.card n) ≤ 1 := (m₂_lt_zero hcard).le.trans zero_le_one
  exact (mem_extCompatibilityRegionChannels n _ _).mpr ⟨le_rfl, hm2, le_rfl, hm2,
    (Matrix.areCompatibleChannels_iff _ _).mpr
      ⟨cornerClonerChannel n, isJointChannel_cornerClonerChannel hcard⟩⟩

/-- Symmetry of `CR(Q, P)` across the diagonal `s = t` when `Q, P` are mutually unbiased. -/
theorem compatibilityRegionMeters_symm {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ}
    (hst : (s, t) ∈ compatibilityRegionMeters Q P) :
    (t, s) ∈ compatibilityRegionMeters Q P := by
  rcases (mem_compatibilityRegionMeters_iff hcard hQ hP hMUB s t).mp hst with
    ⟨h1, h2, h3, h4, hineq⟩
  refine (mem_compatibilityRegionMeters_iff hcard hQ hP hMUB t s).mpr ⟨h3, h4, h1, h2, ?_⟩
  rwa [add_comm t s, mul_comm (1 - t) (1 - s)]

/-- Symmetry of `CR(I, I)` across the diagonal `s = t`. -/
theorem compatibilityRegionChannels_symm {n : Type*} [Fintype n] [DecidableEq n] {s t : ℝ}
    (hst : (s, t) ∈ compatibilityRegionChannels n) :
    (t, s) ∈ compatibilityRegionChannels n := by
  rcases (mem_compatibilityRegionChannels n s t).mp hst with ⟨h1, h2, h3, h4, hcomp⟩
  exact (mem_compatibilityRegionChannels n t s).mpr ⟨h3, h4, h1, h2, hcomp.symm⟩

/-- Symmetry of `ECR(Q, P)` across the diagonal `s = t` when `Q, P` are mutually unbiased. -/
theorem extCompatibilityRegionMeters_symm {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) {s t : ℝ}
    (hst : (s, t) ∈ extCompatibilityRegionMeters Q P) :
    (t, s) ∈ extCompatibilityRegionMeters Q P := by
  rcases (mem_extCompatibilityRegionMeters_iff hcard hQ hP hMUB s t).mp hst with
    ⟨h1, h2, h3, h4, hdisj⟩
  refine (mem_extCompatibilityRegionMeters_iff hcard hQ hP hMUB t s).mpr ⟨h3, h4, h1, h2, ?_⟩
  rcases hdisj with ⟨hd2, hsq⟩ | ⟨hd3, hineq⟩
  · exact Or.inl ⟨hd2, by linarith⟩
  · exact Or.inr ⟨hd3, by rwa [add_comm t s, min_comm t s]⟩

/-- Symmetry of `ECR(I, I)` across the diagonal `s = t`. -/
theorem extCompatibilityRegionChannels_symm {n : Type*} [Fintype n] [DecidableEq n] {s t : ℝ}
    (hst : (s, t) ∈ extCompatibilityRegionChannels n) :
    (t, s) ∈ extCompatibilityRegionChannels n := by
  rcases (mem_extCompatibilityRegionChannels n s t).mp hst with ⟨h1, h2, h3, h4, hcomp⟩
  exact (mem_extCompatibilityRegionChannels n t s).mpr ⟨h3, h4, h1, h2, hcomp.symm⟩

/-- In qubit dimension (`Fintype.card n = 2`), `ECR(Q, P)` for mutually unbiased sharp meters
`Q, P` is the closed Euclidean unit disk `s^2 + t^2 ≤ 1`. -/
theorem mem_extCompatibilityRegionMeters_card_two_iff {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 2) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (s t : ℝ) :
    (s, t) ∈ extCompatibilityRegionMeters Q P ↔ s ^ 2 + t ^ 2 ≤ 1 := by
  rw [mem_extCompatibilityRegionMeters_iff (by omega) hQ hP hMUB s t, hcard, m₁_def]
  norm_num
  constructor
  · rintro ⟨_, _, _, _, hsq⟩; exact hsq
  · intro hsq
    exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s], hsq⟩

/-- Absence of sign-reflection symmetry for `ECR(I, I)`: `(0, 1) ∈ ECR(I, I)` while
`(0, -1) ∉ ECR(I, I)` in every dimension `2 ≤ d`. -/
theorem extCompatibilityRegionChannels_not_neg_symm (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) :
    (0, 1) ∈ extCompatibilityRegionChannels n ∧ (0, -1) ∉ extCompatibilityRegionChannels n := by
  refine ⟨(mem_extCompatibilityRegionChannels n 0 1).mpr
    ⟨(m₂_lt_zero hcard).le, zero_le_one, (m₂_lt_zero hcard).le.trans zero_le_one, le_rfl,
      areCompatibleChannels_depolarizingMap_zero_left n hcard
        ((m₂_lt_zero hcard).le.trans zero_le_one) le_rfl⟩, ?_⟩
  intro hmem
  have hmt := ((mem_extCompatibilityRegionChannels n 0 (-1)).mp hmem).2.2.1
  have hd2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hcard
  have hden : 0 < (Fintype.card n : ℝ) ^ 2 - 1 := by nlinarith
  have hm_gt : -1 < m₂ (Fintype.card n) := by
    rw [m₂_def, neg_lt_neg_iff, div_lt_one hden]; nlinarith
  linarith

private lemma comp_eq_imp_halfplane_and_ellipse_aux {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / Real.sqrt ((d : ℝ) ^ k)) * Real.sqrt ((1 - s) * (1 - t))) :
    1 ≤ s + t ∧
      (d : ℝ) ^ k * (s ^ 2 + t ^ 2) + 2 * ((d : ℝ) ^ k - 2) * (1 - s) * (1 - t) = (d : ℝ) ^ k := by
  have hDk : (2 : ℝ) ≤ (d : ℝ) ^ k := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    calc (2 : ℝ) ≤ d := hd2
      _ = (d : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hnonneg : 0 ≤ (2 / Real.sqrt ((d : ℝ) ^ k)) * Real.sqrt ((1 - s) * (1 - t)) := by
    positivity
  refine ⟨by linarith, ?_⟩
  have hm0 : -(1 / ((d : ℝ) ^ k - 1)) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg zero_le_one (by linarith))
  have heq_neg : s + t - 1 = (2 / (d : ℝ) ^ k) * (min s t - 1 + Real.sqrt
      ((min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1)) := by
    have habs : |paramA k d (min s t)| = paramB (max s t) := by
      have ha_eq := (paramA_eq_paramB_iff hk hd hs0 hs1 ht1).mpr heq
      have hb_eq := (paramA_eq_paramB_iff_symm hk hd hs0 hs1 ht0 ht1).mp ha_eq
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst, max_eq_right hst,
          abs_of_nonneg ((paramA_nonneg_iff hk hd (hm0.trans hs0) hs1).mpr hs0), ha_eq]
      · rw [min_eq_right hts, max_eq_left hts,
          abs_of_nonneg ((paramA_nonneg_iff hk hd (hm0.trans ht0) ht1).mpr ht0), hb_eq]
    exact (abs_paramA_min_eq_paramB_max_iff hk hd (hm0.trans hs0) hs1 (hm0.trans ht0) ht1).mp habs
  exact comp_eq_imp_ellipse hk hd (hm0.trans hs0) hs1 (hm0.trans ht0) ht1 heq_neg

/-- Figure 2 upper boundary (`k = 1`): points `(s, t) ∈ [0, 1]²` saturating `\eqref{eq:QP_comp}`
lie in the half-plane `1 ≤ s + t` and on the ellipse `\eqref{eq:poly}`. -/
theorem eq_QP_comp_imp_halfplane_and_ellipse {d : ℕ} (hd : 2 ≤ d) {s t : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / Real.sqrt d) * Real.sqrt ((1 - s) * (1 - t))) :
    1 ≤ s + t ∧ (d : ℝ) * (s ^ 2 + t ^ 2) + 2 * ((d : ℝ) - 2) * (1 - s) * (1 - t) = d := by
  simpa [pow_one] using comp_eq_imp_halfplane_and_ellipse_aux (k := 1) (by decide) hd
    hs0 hs1 ht0 ht1 (by simpa [pow_one] using heq)

/-- Figure 2 upper boundary (`k = 2`): points `(s, t) ∈ [0, 1]²` saturating `\eqref{eq:II_comp}`
lie in the half-plane `1 ≤ s + t` and on the ellipse `\eqref{eq:poly}`. -/
theorem eq_II_comp_imp_halfplane_and_ellipse {d : ℕ} (hd : 2 ≤ d) {s t : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / (d : ℝ)) * Real.sqrt ((1 - s) * (1 - t))) :
    1 ≤ s + t ∧
      (d : ℝ) ^ 2 * (s ^ 2 + t ^ 2) + 2 * ((d : ℝ) ^ 2 - 2) * (1 - s) * (1 - t) = (d : ℝ) ^ 2 :=
  comp_eq_imp_halfplane_and_ellipse_aux (k := 2) (by decide) hd hs0 hs1 ht0 ht1
    (by simpa [Real.sqrt_sq (Nat.cast_nonneg d)] using heq)

private lemma comp_neg_eq_imp_halfplane {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hms : -(1 / ((d : ℝ) ^ k - 1)) ≤ s) (hmt : -(1 / ((d : ℝ) ^ k - 1)) ≤ t)
    (heq : s + t - 1 = (2 / (d : ℝ) ^ k) * (min s t - 1 + Real.sqrt
      ((min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1))) :
    ((d : ℝ) ^ k - 3) / ((d : ℝ) ^ k - 1) ≤ s + t := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDk : (2 : ℝ) ≤ (d : ℝ) ^ k := by
    calc (2 : ℝ) ≤ d := hd2
      _ = (d : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hD_pos : 0 < (d : ℝ) ^ k := by linarith
  have hD1_pos : 0 < (d : ℝ) ^ k - 1 := by linarith
  set D : ℝ := (d : ℝ) ^ k
  set R : ℝ := Real.sqrt ((min s t) ^ 2 * (1 - D) + min s t * (D - 2) + 1)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hm_min : -(1 / (D - 1)) ≤ min s t := le_min hms hmt
  have hdiff : s + t - (D - 3) / (D - 1) = (2 / D) * (R + min s t + 1 / (D - 1)) := by
    have hs_eq : s + t = 1 + (2 / D) * (min s t - 1 + R) := by linarith
    rw [hs_eq]; field_simp [hD_pos.ne', hD1_pos.ne']; ring
  have hpos : 0 ≤ (2 / D) * (R + min s t + 1 / (D - 1)) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- Figure 4 boundary (`k = 1`): every point `(s, t) ∈ [m₁ d, 1]²`
saturating the extended meter compatibility inequality lies in the half-plane
`(d - 3) / (d - 1) ≤ s + t` and on the ellipse `\eqref{eq:poly}`. -/
theorem eq_QP_comp_neg_imp_halfplane_and_ellipse {d : ℕ} (hd : 2 ≤ d) {s t : ℝ}
    (hms : m₁ d ≤ s) (hs1 : s ≤ 1) (hmt : m₁ d ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / (d : ℝ)) * (min s t - 1 +
      Real.sqrt ((min s t) ^ 2 * (1 - (d : ℝ)) + min s t * ((d : ℝ) - 2) + 1))) :
    ((d : ℝ) - 3) / ((d : ℝ) - 1) ≤ s + t ∧
      (d : ℝ) * (s ^ 2 + t ^ 2) + 2 * ((d : ℝ) - 2) * (1 - s) * (1 - t) = d := by
  have hms' : -(1 / ((d : ℝ) ^ 1 - 1)) ≤ s := by simpa [m₁_def, pow_one] using hms
  have hmt' : -(1 / ((d : ℝ) ^ 1 - 1)) ≤ t := by simpa [m₁_def, pow_one] using hmt
  have heq' : s + t - 1 = (2 / (d : ℝ) ^ 1) * (min s t - 1 + Real.sqrt
      ((min s t) ^ 2 * (1 - (d : ℝ) ^ 1) + min s t * ((d : ℝ) ^ 1 - 2) + 1)) := by
    simpa [pow_one] using heq
  refine ⟨?_, ?_⟩
  · simpa [pow_one] using comp_neg_eq_imp_halfplane (by decide : 1 ≤ 1) hd hms' hmt' heq'
  · simpa [pow_one] using comp_eq_imp_ellipse (by decide : 1 ≤ 1) hd hms' hs1 hmt' ht1 heq'

/-- Figure 4 boundary (`k = 2`): every point `(s, t) ∈ [m₂ d, 1]²`
saturating the extended channel compatibility inequality lies in the half-plane
`(d^2 - 3) / (d^2 - 1) ≤ s + t` and on the ellipse `\eqref{eq:poly}`. -/
theorem eq_II_comp_neg_imp_halfplane_and_ellipse {d : ℕ} (hd : 2 ≤ d) {s t : ℝ}
    (hms : m₂ d ≤ s) (hs1 : s ≤ 1) (hmt : m₂ d ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / (d : ℝ) ^ 2) * (min s t - 1 +
      Real.sqrt ((min s t) ^ 2 * (1 - (d : ℝ) ^ 2) + min s t * ((d : ℝ) ^ 2 - 2) + 1))) :
    ((d : ℝ) ^ 2 - 3) / ((d : ℝ) ^ 2 - 1) ≤ s + t ∧
      (d : ℝ) ^ 2 * (s ^ 2 + t ^ 2) + 2 * ((d : ℝ) ^ 2 - 2) * (1 - s) * (1 - t) = (d : ℝ) ^ 2 := by
  have hms' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ s := by simpa [m₂_def] using hms
  have hmt' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hmt
  exact ⟨comp_neg_eq_imp_halfplane (by decide : 1 ≤ 2) hd hms' hmt' heq,
    comp_eq_imp_ellipse (by decide : 1 ≤ 2) hd hms' hs1 hmt' ht1 heq⟩

/-- Figure 5 lower boundary half-plane for `3 ≤ d`: any point `(s, t)` on the curved lower
boundary `s = sMin d t` with `(d - 2) / (2 * (d - 1)) ≤ t ≤ 1` lies in `1 ≤ t - (d / 2) * s`. -/
theorem lower_qi_imp_halfplane {d : ℕ} (hd : 3 ≤ d) {s t : ℝ}
    (hth : ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ t) (ht1 : t ≤ 1) (hs : s = sMin d t) :
    1 ≤ t - ((d : ℝ) / 2) * s := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [hs, sMin_def, tThresh_of_ge hth]
  set R : ℝ := Real.sqrt ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1)
  have hle_R : ((d : ℝ) - 1) * (1 - t) ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1) -
        (((d : ℝ) - 1) * (1 - t)) ^ 2 =
        (d : ℝ) * (1 - t) * (2 * ((d : ℝ) - 1) * t - ((d : ℝ) - 2)) := by ring
    have hlin : 0 ≤ 2 * ((d : ℝ) - 1) * t - ((d : ℝ) - 2) := by
      have := mul_le_mul_of_nonneg_left hth (by linarith : 0 ≤ 2 * ((d : ℝ) - 1))
      rw [mul_div_cancel₀ _ (by linarith)] at this; linarith
    linarith [mul_nonneg (mul_nonneg hd_pos.le (sub_nonneg.mpr ht1)) hlin]
  have hid : t - ((d : ℝ) / 2) * (-(2 / (d : ℝ) ^ 2) * (1 - t + R)) - 1 =
      (1 / (d : ℝ)) * (R - ((d : ℝ) - 1) * (1 - t)) := by field_simp [hd_pos.ne']; ring
  linarith [mul_nonneg (by positivity : 0 ≤ 1 / (d : ℝ)) (sub_nonneg.mpr hle_R)]

/-- Figure 5 lower boundary half-plane for `d = 2`: any point `(s, t)` on `s = sMin 2 t`
lies in the half-plane `1 ≤ t - 2 * s`. -/
theorem lower_qi_imp_halfplane_of_card_two {s t : ℝ} (hs : s = sMin 2 t) :
    1 ≤ t - 2 * s := by
  rw [hs, sMin_def, tThresh_of_two]; simp only [Nat.cast_ofNat]
  set R : ℝ := Real.sqrt ((1 - (2 : ℝ) ^ 2) * t ^ 2 + ((2 : ℝ) ^ 2 - 2) * t + 1)
  have hid : t - 2 * (-(2 / (2 : ℝ) ^ 2) * (1 - t + R)) - 1 = R := by ring
  linarith [show 0 ≤ R from Real.sqrt_nonneg _]

end ChainCornersSymmetryAndGeometry

end Papers.arxiv_2502_19871
