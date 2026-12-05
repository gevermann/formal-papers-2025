module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20631.EllipticCurveMeasure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.NonsingularReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Bound
public import TauCeti.AlgebraicGeometry.EllipticCurve.SingularPointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Papers.arxiv_2511_20631.Manifold

/-!
# Tate Elliptic Curves: Minimal Reduction, Tamagawa Index, and Volume

This module formalizes the Tate elliptic curve reduction properties and volume formula in
Section 4.2 (Corollary 4.6, `SerreNumber.tex` lines 630–641, and Remark 4.7, `SerreNumber.tex`
lines 643–649) of Bradley and Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
analytic manifold* (`arXiv:2511.20631`, `SerreNumber.tex`), building unconditionally on
`Papers.arxiv_2511_20631.EllipticCurveMeasure`:

1. **Integrality, minimality, and split multiplicative reduction**: Any Tate curve
   $E_{\tilde{q}} = \mathrm{TauCeti.tateCurveAt}\ \tilde{q}\ h_{\tilde{q}}$ with
   $v_K(\tilde{q}) = m \ge 1$ is minimal integral with split multiplicative reduction over
   `(ValuativeRel.valuation K).valuationSubring` (`isIntegral_valuationSubring_tateCurve`,
   `isMinimal_valuationSubring_tateCurve`,
   `hasSplitMultiplicativeReduction_valuationSubring_of_valuedInteger`).
2. **Tamagawa index and special-fibre nonsingular points**: We prove
   $(E_{\tilde{q}}(K) : E_{\tilde{q},0}(K)) = m$ (`tateCurve_index_nonsingularReduction`) and
   $|\overline{E}_{\tilde{q},\mathrm{ns}}(k)| = q - 1$
   (`tateCurve_card_nonsingularReduction_residue`).
3. **Unconditional Remark 4.7 (`measure_tateCurve_eq`, `SerreNumber.tex` lines 643–649)**:
   Combining Proposition 4.4 (`measure_ellipticCurve_eq` on `ellipticCurveVolumeMeasure`) with
   the Tamagawa index and residue count gives unconditionally
   $$\mu_E(E_{\tilde{q}}(K)) = \frac{m(q - 1)}{q}.$$

## Main declarations

* `Papers.arxiv_2511_20631.norm_tateParam_lt_one`:
  $0 < \|\tilde{q}\| < 1$ from $v_K(\tilde{q}) = m \ge 1$.
* `Papers.arxiv_2511_20631.isIntegral_valuationSubring_tateCurve`,
  `Papers.arxiv_2511_20631.isMinimal_valuationSubring_tateCurve`: integrality and minimality of
  $E_{\tilde{q}}$ over `(ValuativeRel.valuation K).valuationSubring`.
* `Papers.arxiv_2511_20631.tateCurve_index_nonsingularReduction`,
  `Papers.arxiv_2511_20631.tateCurve_card_nonsingularReduction_residue`: Tamagawa index $m$ and
  special-fibre nonsingular point count $q - 1$.
* `Papers.arxiv_2511_20631.measure_tateCurve_eq`: unconditional Remark 4.7
  ($\mu_E(E_{\tilde{q}}(K)) = m(q - 1) / q$).

## Source correspondence

* `SerreNumber.tex` (`arXiv:2511.20631`):
  - Section 4.2, Corollary 4.6 (`SerreNumber.tex` lines 630–641):
    `tateCurve_card_nonsingularReduction_residue`.
  - Section 4.2, Remark 4.7 (`SerreNumber.tex` lines 643–649):
    `tateCurve_index_nonsingularReduction`, `measure_tateCurve_eq`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

/-! ### Tate Elliptic Curves: Tamagawa Index and Volume (Remark 4.7, `SerreNumber.tex:643-649`) -/

section TateCurveVolume

open scoped NormedField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Normalized nontrivially normed field structure on `K` for Tate curve sections. -/
noncomputable local instance instNormedFieldTate : NontriviallyNormedField K :=
  TauCeti.normalizedNontriviallyNormedField K

local instance instCompleteSpaceTate : CompleteSpace K :=
  TauCeti.normalizedNormedField_completeSpace K

local instance instUltrametricDistTate : IsUltrametricDist K :=
  TauCeti.normalizedNormedField_isUltrametricDist K

/-- In the normalized norm `TauCeti.normalizedNontriviallyNormedField K`, any element `qtilde : Kˣ`
of positive normalized valuation `m ≥ 1` satisfies `‖(qtilde : K)‖ < 1`. -/
theorem norm_tateParam_lt_one (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ)) :
    ‖(qtilde : K)‖ < 1 := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  have hnorm : ‖(qtilde : K)‖ = ((Nat.card 𝓀[K] : ℝ) ^ m)⁻¹ := by
    change ((TauCeti.normalizedAbsoluteValue K (qtilde : K) : ℚ) : ℝ) = _
    rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero (qtilde : K) qtilde.ne_zero,
      Units.mk0_val, hqt, toAdd_ofAdd, zpow_neg, zpow_natCast]
    push_cast
    rfl
  rw [hnorm, Nat.card_eq_fintype_card]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀
    (Nat.one_lt_cast.mpr Fintype.one_lt_card) (by omega))

private theorem valuedInteger_eq_valuationSubring :
    Valued.integer K = (ValuativeRel.valuation K).valuationSubring.toSubring := by
  ext x
  rw [Valued.integer.mem_iff, TauCeti.normalizedNormedField_norm_def]
  exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one x).symm

private noncomputable def valuedIntegerRingEquiv :
    Valued.integer K ≃+* (ValuativeRel.valuation K).valuationSubring where
  toFun x := ⟨x.1, (valuedInteger_eq_valuationSubring K).le x.2⟩
  invFun x := ⟨x.1, (valuedInteger_eq_valuationSubring K).ge x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

local instance instDVRValuedIntegerTate : IsDiscreteValuationRing (Valued.integer K) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (valuedIntegerRingEquiv K).symm

theorem isIntegral_valuationSubring_of_valuedInteger {W : WeierstrassCurve K}
    (hW : WeierstrassCurve.IsIntegral (Valued.integer K) W) :
    WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring W := by
  rcases hW with ⟨⟨W₀, hW₀⟩⟩
  refine ⟨⟨W₀.map (valuedIntegerRingEquiv K).toRingHom, ?_⟩⟩
  rw [hW₀]
  ext <;> rfl

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem heightOne_valuation_le_one_iff_mem_algebraMap (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] (x : K) :
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 ↔ ∃ r : R, algebraMap R K r = x := by
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
    have hmul : x * algebraMap R K b = algebraMap R K a := by
      rw [← hab, mul_comm]
      exact IsLocalization.mk'_spec' K a b
    have hb_ne : algebraMap R K b ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) b.2
    by_cases ha0 : a = 0
    · refine ⟨0, ?_⟩
      apply mul_right_cancel₀ hb_ne
      rw [map_zero, zero_mul, hmul, ha0, map_zero]
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
      obtain ⟨k, u₁, hwu₁⟩ := IsDiscreteValuationRing.associated_pow_irreducible
        (nonZeroDivisors.ne_zero b.2) hϖ
      obtain ⟨m, u₂, hwu₂⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
      have hb_eq : (b : R) = ϖ ^ k * ↑u₁⁻¹ := by
        rw [← hwu₁, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      have ha_eq : a = ϖ ^ m * ↑u₂⁻¹ := by
        rw [← hwu₂, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rcases le_or_gt k m with hkm | hmk
      · refine ⟨ϖ ^ (m - k) * ↑u₁ * ↑u₂⁻¹, ?_⟩
        apply mul_right_cancel₀ hb_ne
        have hdiv : (b : R) * (ϖ ^ (m - k) * ↑u₁ * ↑u₂⁻¹) = a := by
          calc (b : R) * (ϖ ^ (m - k) * ↑u₁ * ↑u₂⁻¹)
            _ = (ϖ ^ k * ϖ ^ (m - k)) * (↑u₁⁻¹ * ↑u₁) * ↑u₂⁻¹ := by rw [hb_eq]; ring
            _ = ϖ ^ m * ↑u₂⁻¹ := by
                rw [← pow_add, Nat.add_sub_of_le hkm, ← Units.val_mul, inv_mul_cancel,
                  Units.val_one, mul_one]
            _ = a := ha_eq.symm
        rw [mul_comm, ← map_mul, hdiv, hmul]
      · exfalso
        let c : R := ϖ ^ (k - m) * ↑u₂ * ↑u₁⁻¹
        have hc : (b : R) = a * c := by
          calc (b : R)
            _ = ϖ ^ k * ↑u₁⁻¹ := hb_eq
            _ = (ϖ ^ m * ϖ ^ (k - m)) * (↑u₂⁻¹ * ↑u₂) * ↑u₁⁻¹ := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmk), ← Units.val_mul, inv_mul_cancel,
                  Units.val_one, mul_one]
            _ = a * c := by dsimp only [c]; rw [ha_eq]; ring
        have huc : ¬ IsUnit c := by
          intro hunit
          have hdvd : ϖ ∣ c := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hmk)
            refine ⟨ϖ ^ d * ↑u₂ * ↑u₁⁻¹, ?_⟩
            dsimp only [c]
            rw [hd, pow_succ']
            ring
          exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd hunit)
        have hc_mem : c ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal _).mpr huc
        have hc_lt : IsDedekindDomain.HeightOneSpectrum.intValuation
            (IsDiscreteValuationRing.maximalIdeal R) c < 1 :=
          (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr hc_mem
        have hv_b : IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b) <
            IsDedekindDomain.HeightOneSpectrum.valuation K
              (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) := by
          rw [hc, map_mul, map_mul,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact mul_lt_of_lt_one_right
            (zero_lt_iff.mpr ((IsDiscreteValuationRing.maximalIdeal R).intValuation_ne_zero a ha0))
            hc_lt
        have hv_a : IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) ≤
            IsDedekindDomain.HeightOneSpectrum.valuation K
              (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b) := by
          rw [← hmul, map_mul]
          exact mul_le_of_le_one_left zero_le hx
        exact not_lt_of_ge hv_a hv_b
  · rintro ⟨r, rfl⟩
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

theorem isMinimal_valuationSubring_of_valuedInteger {W : WeierstrassCurve K} [W.IsElliptic]
    (hmin : WeierstrassCurve.IsMinimal (Valued.integer K) W) :
    WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring W := by
  have hint : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring W :=
    isIntegral_valuationSubring_of_valuedInteger K inferInstance
  refine ⟨⟨by dsimp only; rw [one_smul]; exact hint, fun {C} hC hle ↦ ?_⟩⟩
  dsimp only at hC hle ⊢
  rw [one_smul] at hle ⊢
  have : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring (C • W) := hC
  have hC' : WeierstrassCurve.IsIntegral (Valued.integer K) (C • W) := by
    rcases hC with ⟨⟨W₁, hW₁⟩⟩
    refine ⟨⟨W₁.map (valuedIntegerRingEquiv K).symm.toRingHom, ?_⟩⟩
    rw [hW₁]
    ext <;> rfl
  rw [← Subtype.coe_le_coe,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (ValuativeRel.valuation K).valuationSubring W,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (ValuativeRel.valuation K).valuationSubring
      (C • W), WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val, map_mul] at hle ⊢
  have hΔ0 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
      W.Δ ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]
    exact W.isUnit_Δ.ne_zero
  have hle' : 1 ≤ IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
      ((C.u : K)⁻¹ ^ 12) := by
    calc (1 : WithZero (Multiplicative ℤ))
      _ = IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring) W.Δ *
          (IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
            W.Δ)⁻¹ :=
          (mul_inv_cancel₀ hΔ0).symm
      _ ≤ (IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
            ((C.u : K)⁻¹ ^ 12) *
          IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
            W.Δ) *
          (IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
            W.Δ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle zero_le
      _ = _ := mul_inv_cancel_right₀ hΔ0 _
  have hinv_ge : (1 : WithZero (Multiplicative ℤ)) ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
        (C.u : K)⁻¹ := by
    by_contra! hlt
    rw [map_pow] at hle'
    have hpow_lt : (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
        (C.u : K)⁻¹) ^ 12 < 1 :=
      pow_lt_one₀ zero_le hlt (by norm_num)
    exact not_lt_of_ge hle' hpow_lt
  have hval_u_le : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
      (C.u : K) ≤ 1 := by
    rw [map_inv₀] at hinv_ge
    simpa using inv_anti₀ zero_lt_one hinv_ge
  have hu_mem : (C.u : K) ∈ Valued.integer K := by
    obtain ⟨r, hr⟩ := (heightOne_valuation_le_one_iff_mem_algebraMap K
      (ValuativeRel.valuation K).valuationSubring (C.u : K)).mp hval_u_le
    rw [valuedInteger_eq_valuationSubring K, ← hr]
    exact r.2
  have hle_val : WeierstrassCurve.valuation_Δ_aux (Valued.integer K)
      ((1 : WeierstrassCurve.VariableChange K) • W) ≤
      WeierstrassCurve.valuation_Δ_aux (Valued.integer K) (C • W) := by
    rw [one_smul, ← Subtype.coe_le_coe,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (Valued.integer K) W,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (Valued.integer K) (C • W),
      WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val, map_mul]
    have hu_le1 : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) (C.u : K) ≤ 1 :=
      (heightOne_valuation_le_one_iff_mem_algebraMap K (Valued.integer K) (C.u : K)).mpr
        ⟨⟨(C.u : K), hu_mem⟩, rfl⟩
    have hinv_ge1 : (1 : WithZero (Multiplicative ℤ)) ≤
        IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) (C.u : K)⁻¹ := by
      rw [map_inv₀]
      exact (one_le_inv₀ (zero_lt_iff.mpr
        (by rw [ne_eq, Valuation.zero_iff]; exact C.u.ne_zero))).mpr hu_le1
    calc IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ
      _ = 1 * IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ := (one_mul _).symm
      _ ≤ (IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) (C.u : K)⁻¹) ^ 12 *
          IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hinv_ge1) zero_le
      _ = _ := by rw [map_pow]
  have hge_val := hmin.val_Δ_maximal.2 hC' hle_val
  dsimp only at hge_val
  rw [one_smul, ← Subtype.coe_le_coe,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (Valued.integer K) W,
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (Valued.integer K) (C • W),
    WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val, map_mul] at hge_val
  have hΔ0' : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]
    exact W.isUnit_Δ.ne_zero
  have hpow_le1 : (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) (C.u : K)⁻¹) ^ 12 ≤ 1 := by
    calc (IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) (C.u : K)⁻¹) ^ 12
      _ = ((IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) ((C.u : K)⁻¹ ^ 12)) *
          IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ) *
          (IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ)⁻¹ := by
          rw [map_pow, mul_inv_cancel_right₀ hΔ0']
      _ ≤ IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ *
          (IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) W.Δ)⁻¹ :=
          mul_le_mul_of_nonneg_right hge_val zero_le
      _ = 1 := mul_inv_cancel₀ hΔ0'
  have hinv_le1 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) (C.u : K)⁻¹ ≤ 1 := by
    by_contra! hgt1
    exact not_lt_of_ge hpow_le1 (one_lt_pow₀ hgt1 (by norm_num))
  have hu_inv_mem : (C.u : K)⁻¹ ∈ (ValuativeRel.valuation K).valuationSubring := by
    obtain ⟨r, hr⟩ := (heightOne_valuation_le_one_iff_mem_algebraMap K (Valued.integer K)
      (C.u : K)⁻¹).mp hinv_le1
    change (C.u : K)⁻¹ ∈ (ValuativeRel.valuation K).valuationSubring.toSubring
    rw [← valuedInteger_eq_valuationSubring K, ← hr]
    exact r.2
  have hinv_le_R : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
      (C.u : K)⁻¹ ≤ 1 :=
    (heightOne_valuation_le_one_iff_mem_algebraMap K (ValuativeRel.valuation K).valuationSubring
      (C.u : K)⁻¹).mpr ⟨⟨(C.u : K)⁻¹, hu_inv_mem⟩, rfl⟩
  rw [map_pow]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hinv_le_R)

theorem isIntegral_valuationSubring_tateCurve (qtilde : Kˣ) {m : ℕ}
    (hm : 1 ≤ m) (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ)) :
    WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)) :=
  isIntegral_valuationSubring_of_valuedInteger K
    (TauCeti.isIntegral_tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt))

theorem isMinimal_valuationSubring_tateCurve (qtilde : Kˣ) {m : ℕ}
    (hm : 1 ≤ m) (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ)) :
    WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)) := by
  have hq := norm_tateParam_lt_one K qtilde hm hqt
  have hsplit := TauCeti.hasSplitMultiplicativeReduction_tateCurveAt qtilde hq
  have : WeierstrassCurve.IsMinimal (Valued.integer K) (TauCeti.tateCurveAt qtilde hq) :=
    hsplit.toIsMinimal
  have : (TauCeti.tateCurveAt qtilde hq).IsElliptic := inferInstance
  exact isMinimal_valuationSubring_of_valuedInteger K inferInstance

theorem hasSplitMultiplicativeReduction_valuationSubring_of_valuedInteger
    {W : WeierstrassCurve K} [W.IsElliptic]
    (hsplit : W.HasSplitMultiplicativeReduction (Valued.integer K)) :
    W.HasSplitMultiplicativeReduction (ValuativeRel.valuation K).valuationSubring := by
  have : WeierstrassCurve.IsMinimal (Valued.integer K) W := hsplit.toIsMinimal
  have : WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring W :=
    isMinimal_valuationSubring_of_valuedInteger K inferInstance
  have hmult0 : W.HasMultiplicativeReduction (Valued.integer K) :=
    hsplit.toHasMultiplicativeReduction
  obtain ⟨hΔ0, hc₄0⟩ :=
    (WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄
      (Valued.integer K) W).mp hmult0
  have hΔ_eq : (valuedIntegerRingEquiv K) (WeierstrassCurve.integralModel (Valued.integer K) W).Δ =
      (WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring W).Δ :=
    Subtype.ext ((WeierstrassCurve.integralModel_Δ_eq (Valued.integer K) W).trans
      (WeierstrassCurve.integralModel_Δ_eq (ValuativeRel.valuation K).valuationSubring W).symm)
  have hc₄_eq :
      (valuedIntegerRingEquiv K) (WeierstrassCurve.integralModel (Valued.integer K) W).c₄ =
        (WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring W).c₄ :=
    Subtype.ext ((WeierstrassCurve.integralModel_c₄_eq (Valued.integer K) W).trans
      (WeierstrassCurve.integralModel_c₄_eq (ValuativeRel.valuation K).valuationSubring W).symm)
  have hmult : W.HasMultiplicativeReduction (ValuativeRel.valuation K).valuationSubring := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄]
    refine ⟨fun hu ↦ hΔ0 ?_, hc₄_eq ▸ hc₄0.map (valuedIntegerRingEquiv K).toRingHom⟩
    have h1 := hu.map (valuedIntegerRingEquiv K).symm.toRingHom
    change IsUnit ((valuedIntegerRingEquiv K).symm
      (WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring W).Δ) at h1
    rwa [← hΔ_eq, RingEquiv.symm_apply_apply] at h1
  rw [← WeierstrassCurve.HasMultiplicativeReduction.splits_nodePolynomial_reduction_iff
    (ValuativeRel.valuation K).valuationSubring hmult]
  let eRes := IsLocalRing.ResidueField.mapEquiv (valuedIntegerRingEquiv K)
  have hcurve : W.reduction (ValuativeRel.valuation K).valuationSubring =
      (W.reduction (Valued.integer K)).map eRes.toRingHom := by
    ext <;>
      · refine congrArg (IsLocalRing.residue (ValuativeRel.valuation K).valuationSubring)
          (Subtype.ext ?_)
        change algebraMap (ValuativeRel.valuation K).valuationSubring K _ =
          algebraMap (Valued.integer K) K _
        simp [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
          WeierstrassCurve.integralModel_a₆_eq]
  rw [hcurve, WeierstrassCurve.map_nodePolynomial]
  exact ((WeierstrassCurve.HasMultiplicativeReduction.splits_nodePolynomial_reduction_iff
    (Valued.integer K) hmult0).mpr hsplit).map eRes.toRingHom

/-- For a Tate curve $E_{\tilde{q}} = \mathrm{TauCeti.tateCurveAt}\ \tilde{q}\ h_{\tilde{q}}$
with $v_K(\tilde{q}) = m \ge 1$, the index $(E_{\tilde{q}}(K) : E_{\tilde{q},0}(K))$ equals `m`
(Remark 4.7, `SerreNumber.tex` lines 643–649, line 648). -/
theorem tateCurve_index_nonsingularReduction [DecidableEq K] (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ)) :
    let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring
        (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)) :=
      isIntegral_valuationSubring_tateCurve K qtilde hm hqt
    ((TauCeti.tateCurveAt qtilde
        (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.nonsingularReduction
      (ValuativeRel.valuation K)).index = m := by
  let _ : PerfectField (IsLocalRing.ResidueField (ValuativeRel.valuation K).valuationSubring) :=
    (inferInstance : PerfectField 𝓀[K])
  have hq : ‖(qtilde : K)‖ < 1 := norm_tateParam_lt_one K qtilde hm hqt
  let E := TauCeti.tateCurveAt qtilde hq
  have hsplit : E.HasSplitMultiplicativeReduction (Valued.integer K) :=
    TauCeti.hasSplitMultiplicativeReduction_tateCurveAt qtilde hq
  have : E.IsElliptic := inferInstance
  have : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
    isIntegral_valuationSubring_tateCurve K qtilde hm hqt
  have : WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E :=
    isMinimal_valuationSubring_tateCurve K qtilde hm hqt
  have : E.HasSplitMultiplicativeReduction (ValuativeRel.valuation K).valuationSubring :=
    hasSplitMultiplicativeReduction_valuationSubring_of_valuedInteger K hsplit
  have hidx :=
    WeierstrassCurve.Affine.index_nonsingularReduction_eq_localMinimalDiscriminantValuation
      (ValuativeRel.valuation K) E
  change (E.toAffine.nonsingularReduction (ValuativeRel.valuation K)).index = m
  rw [hidx]
  have hΔ_min := E.valuation_Δ_eq_exp_neg_of_isMinimal_smul
    (ValuativeRel.valuation K).valuationSubring (1 : WeierstrassCurve.VariableChange K)
    (one_smul _ E)
  have hΔ_tate := TauCeti.valuation_tateCurveAt_Δ qtilde hq
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hirr := irreducible_integer_of_normalizedValuation_eq_ofAdd_one K hϖ
  let ϖ₀ : (ValuativeRel.valuation K).valuationSubring :=
    ⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
      (by simp [hϖ])⟩
  have hirr₀ : Irreducible ϖ₀ := hirr
  have _hmax : IsLocalRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring =
      Ideal.span {ϖ₀} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ₀).mp hirr₀
  have hval_ϖ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring) (ϖ : K) =
      WithZero.exp (-1 : ℤ) := by
    have h1 : (ϖ : K) = algebraMap (ValuativeRel.valuation K).valuationSubring K ϖ₀ := rfl
    rw [h1, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDiscreteValuationRing.intValuation_maximalIdeal,
      IsDiscreteValuationRing.addVal_uniformizer hirr₀]
    rfl
  have hunit_q : qtilde * ϖ ^ (-(m : ℤ)) ∈
      (fun u : (ValuativeRel.valuation K).valuationSubringˣ ↦
        Units.map (algebraMap (ValuativeRel.valuation K).valuationSubring K) u) ''
      Set.univ := by
    have hv1 : TauCeti.normalizedValuation K (qtilde * ϖ ^ (-(m : ℤ))) = 1 := by
      rw [map_mul, map_zpow, hqt, hϖ, ← ofAdd_zsmul, ← ofAdd_add]
      simp
    have hmem1 : ((qtilde * ϖ ^ (-(m : ℤ)) : Kˣ) : K) ∈
        (ValuativeRel.valuation K).valuationSubring :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr (by rw [hv1]; simp)
    have hmem2 : (((qtilde * ϖ ^ (-(m : ℤ)))⁻¹ : Kˣ) : K) ∈
        (ValuativeRel.valuation K).valuationSubring :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr
        (by rw [map_inv, hv1]; simp)
    let u₀ : (ValuativeRel.valuation K).valuationSubringˣ :=
      { val := ⟨_, hmem1⟩
        inv := ⟨_, hmem2⟩
        val_inv := Subtype.ext (qtilde * ϖ ^ (-(m : ℤ))).mul_inv
        inv_val := Subtype.ext (qtilde * ϖ ^ (-(m : ℤ))).inv_mul }
    exact ⟨u₀, mem_univ _, Units.ext rfl⟩
  obtain ⟨u₀, -, hu₀⟩ := hunit_q
  have hq_decomp : (qtilde : K) =
      algebraMap (ValuativeRel.valuation K).valuationSubring K (u₀ : _) * (ϖ : K) ^ (m : ℤ) := by
    dsimp only at hu₀
    have h1 : qtilde =
        Units.map (algebraMap (ValuativeRel.valuation K).valuationSubring K) u₀ * ϖ ^ (m : ℤ) := by
      rw [hu₀, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have h2 := congrArg Units.val h1
    rw [Units.val_mul, Units.coe_map, Units.val_zpow_eq_zpow_val] at h2
    exact h2
  have hval_u₀ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
      (algebraMap (ValuativeRel.valuation K).valuationSubring K (u₀ : _)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    exact IsLocalRing.notMem_maximalIdeal.mpr u₀.isUnit
  have hval_q : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
      (qtilde : K) = WithZero.exp (-(m : ℤ)) := by
    rw [hq_decomp, map_mul, map_zpow₀, hval_u₀, one_mul, hval_ϖ, zpow_natCast,
      ← WithZero.exp_nsmul m (-1 : ℤ)]
    congr 1
    simp
  have hval_eq_int : ∀ r : (ValuativeRel.valuation K).valuationSubring, r ≠ 0 →
      IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
        (algebraMap (ValuativeRel.valuation K).valuationSubring K r) =
      IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (Valued.integer K))
        (algebraMap (Valued.integer K) K ((valuedIntegerRingEquiv K).symm r)) := by
    intro r hr0
    let e := (valuedIntegerRingEquiv K).symm
    let ϖ₀' : Valued.integer K := e ϖ₀
    have hirr' : Irreducible ϖ₀' := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hirr₀
    obtain ⟨k, u, hwu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr0 hirr₀
    let u' := u⁻¹
    have hr_eq : r = ϖ₀ ^ k * (u' : (ValuativeRel.valuation K).valuationSubring) := by
      dsimp only [u']
      rw [← hwu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have her_eq : e r = ϖ₀' ^ k * (Units.map e.toMonoidHom u' : Valued.integer K) := by
      rw [hr_eq, map_mul, map_pow]
      rfl
    have hval_ϖ' : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (Valued.integer K))
        (algebraMap (Valued.integer K) K ϖ₀') = WithZero.exp (-1 : ℤ) := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDiscreteValuationRing.intValuation_maximalIdeal,
        IsDiscreteValuationRing.addVal_uniformizer hirr']
      rfl
    have hval_u1 : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
        (algebraMap (ValuativeRel.valuation K).valuationSubring K (u' : _)) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr u'.isUnit
    have hval_u2 : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (Valued.integer K))
        (algebraMap (Valued.integer K) K (Units.map e.toMonoidHom u' : Valued.integer K)) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr (Units.map e.toMonoidHom u').isUnit
    conv_lhs => rw [hr_eq]
    conv_rhs => rw [show (valuedIntegerRingEquiv K).symm r = e r from rfl, her_eq]
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
      hval_u1, hval_u2, mul_one, mul_one, hval_ϖ',
      show (algebraMap (ValuativeRel.valuation K).valuationSubring K ϖ₀ : K) = (ϖ : K) from rfl,
      hval_ϖ]
  have hΔ_eq_R : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring) E.Δ =
      WithZero.exp (-(m : ℤ)) := by
    have hΔR_ne : (WeierstrassCurve.integralModel
        (ValuativeRel.valuation K).valuationSubring E).Δ ≠ 0 := by
      intro h0
      apply E.isUnit_Δ.ne_zero
      rw [← WeierstrassCurve.integralModel_Δ_eq (ValuativeRel.valuation K).valuationSubring E, h0,
        map_zero]
    have hΔ_int_eq : (valuedIntegerRingEquiv K).symm
        (WeierstrassCurve.integralModel (ValuativeRel.valuation K).valuationSubring E).Δ =
        (WeierstrassCurve.integralModel (Valued.integer K) E).Δ :=
      Subtype.ext ((WeierstrassCurve.integralModel_Δ_eq
        (ValuativeRel.valuation K).valuationSubring E).trans
        (WeierstrassCurve.integralModel_Δ_eq (Valued.integer K) E).symm)
    let q_R : (ValuativeRel.valuation K).valuationSubring :=
      ⟨(qtilde : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr
        (by simp [hqt])⟩
    have hqR_ne : q_R ≠ 0 := fun h0 ↦ qtilde.ne_zero (congrArg Subtype.val h0)
    have hq_val_eq : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal (Valued.integer K)) (qtilde : K) =
        IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal (ValuativeRel.valuation K).valuationSubring)
          (qtilde : K) :=
      (hval_eq_int q_R hqR_ne).symm
    rw [← WeierstrassCurve.integralModel_Δ_eq (ValuativeRel.valuation K).valuationSubring E,
      hval_eq_int _ hΔR_ne, hΔ_int_eq, WeierstrassCurve.integralModel_Δ_eq, hΔ_tate,
      hq_val_eq, hval_q]
  have hexp_eq : WithZero.exp (-(E.localMinimalDiscriminantValuation
      (ValuativeRel.valuation K).valuationSubring : ℤ)) = WithZero.exp (-(m : ℤ)) := by
    rw [← hΔ_min, hΔ_eq_R]
  rw [WithZero.exp_inj] at hexp_eq
  omega

/-- The special fibre of the Tate curve $E_{\tilde{q}}$ over the residue field $k$ is the split
nodal cubic $y^2 + xy = x^3$, which has `q - 1` nonsingular $k$-points (Corollary 4.6,
`SerreNumber.tex` lines 630–641, line 640). -/
theorem tateCurve_card_nonsingularReduction_residue (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ)) :
    let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring
        (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)) :=
      isIntegral_valuationSubring_tateCurve K qtilde hm hqt
    Nat.card ((WeierstrassCurve.integralModel
        (ValuativeRel.valuation K).valuationSubring
        (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt))).map
      (IsLocalRing.residue
        (ValuativeRel.valuation K).valuationSubring)).toAffine.Point = Nat.card 𝓀[K] - 1 := by
  have hfin_res : Finite (IsLocalRing.ResidueField (Valued.integer K)) :=
    Finite.of_equiv 𝓀[K]
      (IsLocalRing.ResidueField.mapEquiv (valuedIntegerRingEquiv K)).symm.toEquiv
  let _ : PerfectField (IsLocalRing.ResidueField (Valued.integer K)) := inferInstance
  have hq : ‖(qtilde : K)‖ < 1 := norm_tateParam_lt_one K qtilde hm hqt
  let E := TauCeti.tateCurveAt qtilde hq
  have hsplit : E.HasSplitMultiplicativeReduction (Valued.integer K) :=
    TauCeti.hasSplitMultiplicativeReduction_tateCurveAt qtilde hq
  have : WeierstrassCurve.IsMinimal (Valued.integer K) E := hsplit.toIsMinimal
  have : WeierstrassCurve.IsIntegral (Valued.integer K) E := inferInstance
  have hΔ : (E.reduction (Valued.integer K)).Δ = 0 :=
    (WeierstrassCurve.reduction_Δ_eq_zero_iff (Valued.integer K)).2
      (hsplit.not_hasGoodReduction (Valued.integer K))
  obtain ⟨x₀, y₀, hsing⟩ :=
    WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero
      (E.reduction (Valued.integer K)).toAffine hΔ
  have htrace : (E.reduction (Valued.integer K)).frobeniusTrace = 1 :=
    hsplit.frobeniusTrace_reduction_eq_one (Valued.integer K)
  have hcnt : (E.reduction (Valued.integer K)).pointCount =
      Nat.card (E.reduction (Valued.integer K)).toAffine.Point + 1 :=
    WeierstrassCurve.pointCount_eq_card_point_add_one_of_isSingular
      (E.reduction (Valued.integer K)) hsing
  rw [WeierstrassCurve.frobeniusTrace_def, hcnt] at htrace
  have hk_eq : Nat.card (IsLocalRing.ResidueField (Valued.integer K)) = Nat.card 𝓀[K] :=
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv (valuedIntegerRingEquiv K)).toEquiv
  rw [hk_eq] at htrace
  have : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
    isIntegral_valuationSubring_tateCurve K qtilde hm hqt
  have hcard_eq : Nat.card ((WeierstrassCurve.integralModel
      (ValuativeRel.valuation K).valuationSubring E).map
    (IsLocalRing.residue (ValuativeRel.valuation K).valuationSubring)).toAffine.Point =
    Nat.card (E.reduction (Valued.integer K)).toAffine.Point := by
    let eRes := IsLocalRing.ResidueField.mapEquiv (valuedIntegerRingEquiv K)
    have hcurve : ((WeierstrassCurve.integralModel
        (ValuativeRel.valuation K).valuationSubring E).map
      (IsLocalRing.residue (ValuativeRel.valuation K).valuationSubring)) =
      (E.reduction (Valued.integer K)).map eRes.toRingHom := by
      ext <;>
        · refine congrArg (IsLocalRing.residue (ValuativeRel.valuation K).valuationSubring)
            (Subtype.ext ?_)
          change algebraMap (ValuativeRel.valuation K).valuationSubring K _ =
            algebraMap (Valued.integer K) K _
          simp [WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
            WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
            WeierstrassCurve.integralModel_a₆_eq]
    rw [hcurve]
    let W₁ := E.reduction (Valued.integer K)
    have hnonsing : ∀ {x y : IsLocalRing.ResidueField (Valued.integer K)},
        W₁.toAffine.Nonsingular x y ↔
          (W₁.map eRes.toRingHom).toAffine.Nonsingular (eRes x) (eRes y) :=
      fun {x y} ↦ (WeierstrassCurve.Affine.map_nonsingular W₁.toAffine
        (f := eRes.toRingHom) eRes.injective x y).symm
    let f : W₁.toAffine.Point → (W₁.map eRes.toRingHom).toAffine.Point := fun P ↦
      match P with
      | .zero => .zero
      | .some (x := x) (y := y) h => .some (x := eRes x) (y := eRes y) (hnonsing.mp h)
    let g : (W₁.map eRes.toRingHom).toAffine.Point → W₁.toAffine.Point := fun Q ↦
      match Q with
      | .zero => .zero
      | .some (x := x) (y := y) h =>
        .some (x := eRes.symm x) (y := eRes.symm y)
          (hnonsing.mpr (by simpa only [eRes.apply_symm_apply] using h))
    refine (Nat.card_congr
      { toFun := f
        invFun := g
        left_inv := fun P ↦ by
          cases P with
          | zero => rfl
          | some _ _ _ =>
            dsimp only [f, g]
            simp only [eRes.symm_apply_apply]
        right_inv := fun Q ↦ by
          cases Q with
          | zero => rfl
          | some _ _ _ =>
            dsimp only [f, g]
            simp only [eRes.apply_symm_apply] }).symm
  dsimp only
  rw [hcard_eq]
  omega

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem ellipticNonsingularSubgroup_index_eq [DecidableEq K] (E : WeierstrassCurve K)
    [WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E] :
    (ellipticNonsingularSubgroup K E).index =
      (E.toAffine.nonsingularReduction (ValuativeRel.valuation K)).index := rfl

/-- **Remark 4.7 (`SerreNumber.tex` lines 643–649):**
For a Tate elliptic curve $E_{\tilde{q}}$ over $K$ with $v_K(\tilde{q}) = m \ge 1$, the canonical
invariant differential measure $\mu_E = |\omega|$ satisfies
$$\mu_E(E_{\tilde{q}}(K)) = \frac{m(q - 1)}{q}.$$ -/
theorem measure_tateCurve_eq [DecidableEq K] (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ)) :
    let E := TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)
    let _ : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
      isIntegral_valuationSubring_tateCurve K qtilde hm hqt
    (ellipticCurveVolumeMeasure K E).real Set.univ =
      ((m : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1)) / (Nat.card 𝓀[K] : ℝ) := by
  dsimp only
  have hq : ‖(qtilde : K)‖ < 1 := norm_tateParam_lt_one K qtilde hm hqt
  let E := TauCeti.tateCurveAt qtilde hq
  have : E.IsElliptic := inferInstance
  have : WeierstrassCurve.IsIntegral (ValuativeRel.valuation K).valuationSubring E :=
    isIntegral_valuationSubring_tateCurve K qtilde hm hqt
  have : WeierstrassCurve.IsMinimal (ValuativeRel.valuation K).valuationSubring E :=
    isMinimal_valuationSubring_tateCurve K qtilde hm hqt
  rw [measure_ellipticCurve_eq K E, ellipticNonsingularSubgroup_index_eq K E,
    tateCurve_index_nonsingularReduction K qtilde hm hqt,
    tateCurve_card_nonsingularReduction_residue K qtilde hm hqt,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_one, mul_div_assoc]

end TateCurveVolume


end Papers.arxiv_2511_20631
