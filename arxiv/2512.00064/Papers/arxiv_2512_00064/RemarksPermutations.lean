module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Witt type
   Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures", arXiv:2512.00064 (v1),
   https://arxiv.org/abs/2512.00064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00064.WittGlaisher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Remarks 2–4: Fractional-Curvature Witt Realizations, Bi-Orthogonality, and 12-Case Orbit

Formalizes Remarks 2–4 of Chakraborty (`arXiv:2512.00064v1`, Section 4.2):
- **Remark 2 (`CK_ijtp.tex:463-465`)**: unnormalized `{i ns ∂, i cs ∂, ds ∂}` realization
  `remark2UnnormNsCsDs` of `CayleyKleinLie ℂ (ω²) (γ²)`, its normalization equivalence
  `unnormToEllipticEquiv`, real normalization `remark2_ofImag_normalizeCKLieEquiv`, and the
  curvature-order erratum `remark2_literal_curvatures_erratum`.
- **Remark 3 (`CK_ijtp.tex:499-501`)**: `biortho_of_abs_lt_one` for all `|γ| < 1` and full
  bi-orthogonal → matrix → Witt isomorphism chains `remark3_biortho_to_witt_families` across
  `0 < γ < 1`.
- **Remark 4 (`CK_ijtp.tex:503-515`)**: permutation matrices `permM₁`, `permM₃`, repaired
  `permM₂Repaired` (plus erratum `remark4_permM2_erratum`), the 12-case signed-permutation orbit
  `lambdaOrbitTriple` (`card_lambdaOrbit_eq_twelve`), and general ODE/first-integral reduction
  `lambdaOrbit_reduction_satisfiesWittODE`.
-/

namespace Papers.arxiv_2512_00064

public section

open Complex Filter Matrix
open TauCeti (meromorphicGerms)
open scoped UpperHalfPlane

/-! ### Remark 2: Unnormalized `{ns, cs, ds}` Fractional-Curvature Algebra -/

section Remark2

private lemma sc_wronskian_r2 {z₀ : ℂ} {a b c d : ℂ} {f g h : meromorphicGerms ℂ z₀}
    (hw : f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f = c • h)
    (hd : a * b * c = d) : (a • f) * meromorphicGerms.derivation (b • g) -
      (b • g) * meromorphicGerms.derivation (a • f) = d • h := by
  rw [Derivation.map_smul, Derivation.map_smul]
  have hs : (a • f) * (b • meromorphicGerms.derivation g) -
      (b • g) * (a • meromorphicGerms.derivation f) =
      (a * b) • (f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f) := by
    simp only [Algebra.smul_def, map_mul]; ring
  rw [hs, hw, smul_smul, hd]

private lemma wronskian_ns_cs_r2 (τ : ℍ) (z₀ : ℂ) :
    nsGerm τ z₀ * meromorphicGerms.derivation (csGerm τ z₀) -
      csGerm τ z₀ * meromorphicGerms.derivation (nsGerm τ z₀) = (-1 : ℂ) • dsGerm τ z₀ := by
  simp only [derivation_csGerm, derivation_nsGerm, neg_smul, one_smul]
  linear_combination -dsGerm τ z₀ * nsGerm_sq_sub_csGerm_sq τ z₀

private lemma wronskian_ns_ds_r2 (τ : ℍ) (z₀ : ℂ) :
    nsGerm τ z₀ * meromorphicGerms.derivation (dsGerm τ z₀) -
      dsGerm τ z₀ * meromorphicGerms.derivation (nsGerm τ z₀) =
      (-τ.jacobiModulus ^ 2) • csGerm τ z₀ := by
  have h := nsGerm_sq_sub_dsGerm_sq τ z₀
  simp only [derivation_dsGerm, derivation_nsGerm, Algebra.smul_def, map_neg, map_pow,
    mul_one] at h ⊢
  linear_combination -csGerm τ z₀ * h

private lemma wronskian_cs_ds_r2 (τ : ℍ) (z₀ : ℂ) :
    csGerm τ z₀ * meromorphicGerms.derivation (dsGerm τ z₀) -
      dsGerm τ z₀ * meromorphicGerms.derivation (csGerm τ z₀) =
      (τ.jacobiCompModulus ^ 2) • nsGerm τ z₀ := by
  have h := dsGerm_sq_sub_csGerm_sq τ z₀
  simp only [derivation_dsGerm, derivation_csGerm, Algebra.smul_def, map_pow, mul_one] at h ⊢
  linear_combination nsGerm τ z₀ * h

/-- Unnormalized Witt realization of `CayleyKleinLie ℂ (ω²) (γ²)` sending
`(J, P₁, P₂) ↦ (i ns ∂, i cs ∂, ds ∂)` (`CK_ijtp.tex:463-465`, Remark 2 with repaired
curvature order `(ω², γ²)`). -/
noncomputable def remark2UnnormNsCsDs (τ : ℍ) (z₀ : ℂ) :
    CayleyKleinLie ℂ (τ.jacobiCompModulus ^ 2) (τ.jacobiModulus ^ 2) →ₗ⁅ℂ⁆
      Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let ns := nsGerm τ z₀; let cs := csGerm τ z₀; let ds := dsGerm τ z₀
  wittLieHom meromorphicGerms.derivation (I • ns) (I • cs) ds
    (by rw [← one_smul ℂ ds]
        exact sc_wronskian_r2 (wronskian_ns_cs_r2 τ z₀) (by rw [Complex.I_mul_I]; ring))
    (by rw [← one_smul ℂ ds, smul_smul]
        exact sc_wronskian_r2 (wronskian_ns_ds_r2 τ z₀) (by ring))
    (by rw [← one_smul ℂ ds, smul_smul]
        exact sc_wronskian_r2 (wronskian_cs_ds_r2 τ z₀) (by ring))

theorem remark2UnnormNsCsDs_apply (τ : ℍ) (z₀ : ℂ)
    (x : CayleyKleinLie ℂ (τ.jacobiCompModulus ^ 2) (τ.jacobiModulus ^ 2)) :
    remark2UnnormNsCsDs τ z₀ x =
      x.coordJ • meroWittField z₀ (I • nsGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (I • csGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (dsGerm τ z₀) := by
  dsimp only [remark2UnnormNsCsDs]; rw [wittLieHom_apply]; simp_rw [meroWittField_def]

@[simp] theorem remark2UnnormNsCsDs_genJ (τ : ℍ) (z₀ : ℂ) :
    remark2UnnormNsCsDs τ z₀ genJ = meroWittField z₀ (I • nsGerm τ z₀) := by
  rw [remark2UnnormNsCsDs_apply]; simp
@[simp] theorem remark2UnnormNsCsDs_genP₁ (τ : ℍ) (z₀ : ℂ) :
    remark2UnnormNsCsDs τ z₀ genP₁ = meroWittField z₀ (I • csGerm τ z₀) := by
  rw [remark2UnnormNsCsDs_apply]; simp
@[simp] theorem remark2UnnormNsCsDs_genP₂ (τ : ℍ) (z₀ : ℂ) :
    remark2UnnormNsCsDs τ z₀ genP₂ = meroWittField z₀ (dsGerm τ z₀) := by
  rw [remark2UnnormNsCsDs_apply]; simp

/-- Injectivity of `remark2UnnormNsCsDs`. -/
theorem injective_remark2UnnormNsCsDs (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (remark2UnnormNsCsDs τ z₀) := by
  dsimp only [remark2UnnormNsCsDs]
  apply injective_wittLieHom_of_deriv_eq_one meromorphicGerms.derivation
    (meromorphicGerms.derivation_coordinate (a := z₀))
  let u : Fin 3 → ℂˣ := ![Units.mk0 I I_ne_zero, Units.mk0 I I_ne_zero, 1]
  convert ((linearIndependent_ns_cs_ds_germs τ z₀).units_smul u) using 1
  ext i; fin_cases i <;> simp [u, Units.smul_def]

section Remark2Assoc
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Associative quadratic Casimir vanishes on `remark2UnnormNsCsDs`. -/
theorem assocCasimir_remark2UnnormNsCsDs_eq_zero (τ : ℍ) (z₀ : ℂ) :
    assocCasimir ((derivationToEndLieHom ℂ (meromorphicGerms ℂ z₀)).comp
      (remark2UnnormNsCsDs τ z₀)) = 0 := by
  dsimp only [remark2UnnormNsCsDs]; exact assocCasimir_wittLieHom_eq_zero _ _ _ _ _ _ _
end Remark2Assoc

/-- Normalization `LieEquiv` between `CayleyKleinLie ℂ (ω²) (γ²)` and `NormalizedCKLie ℂ .elliptic`
matching Table 1 Row 1 and Remark 2. -/
noncomputable def unnormToEllipticEquiv (τ : ℍ) :
    CayleyKleinLie ℂ (τ.jacobiCompModulus ^ 2) (τ.jacobiModulus ^ 2) ≃ₗ⁅ℂ⁆
      NormalizedCKLie ℂ .elliptic :=
  let k := τ.jacobiModulus; let ω := τ.jacobiCompModulus
  have hk : k ≠ 0 := τ.jacobiModulus_ne_zero; have hω : ω ≠ 0 := τ.jacobiCompModulus_ne_zero
  { toFun := fun x ↦ ⟨k * x.coordJ, ω * x.coordP₁, k * ω * x.coordP₂⟩
    invFun := fun y ↦ ⟨k⁻¹ * y.coordJ, ω⁻¹ * y.coordP₁, (k * ω)⁻¹ * y.coordP₂⟩
    left_inv := fun x ↦ by ext <;> simp <;> field_simp [hk, hω]
    right_inv := fun y ↦ by ext <;> simp <;> field_simp [hk, hω]
    map_add' := fun _ _ ↦ by ext <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring
    map_lie' := fun {x y} ↦ by ext <;> simp <;> ring }

private lemma unnormToEllipticEquiv_coords (τ : ℍ)
    (x : CayleyKleinLie ℂ (τ.jacobiCompModulus ^ 2) (τ.jacobiModulus ^ 2)) :
    (unnormToEllipticEquiv τ x).coordJ = τ.jacobiModulus * x.coordJ ∧
    (unnormToEllipticEquiv τ x).coordP₁ = τ.jacobiCompModulus * x.coordP₁ ∧
    (unnormToEllipticEquiv τ x).coordP₂ =
      τ.jacobiModulus * τ.jacobiCompModulus * x.coordP₂ := ⟨rfl, rfl, rfl⟩

/-- Composing Table 3 Row 1 (`wittNsCsDs .elliptic`) with `unnormToEllipticEquiv` recovers
`remark2UnnormNsCsDs`. -/
theorem wittNsCsDs_comp_unnormToEllipticEquiv (τ : ℍ) (z₀ : ℂ) :
    (wittNsCsDs .elliptic τ z₀).comp (unnormToEllipticEquiv τ).toLieHom =
      remark2UnnormNsCsDs τ z₀ := by
  ext x a
  rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, wittNsCsDs_elliptic_apply,
    remark2UnnormNsCsDs_apply]
  obtain ⟨hx0, hx1, hx2⟩ := unnormToEllipticEquiv_coords τ x
  rw [hx0, hx1, hx2]
  have hk : algebraMap ℂ (meromorphicGerms ℂ z₀) τ.jacobiModulus ≠ 0 :=
    (RingHom.injective (algebraMap ℂ (meromorphicGerms ℂ z₀))).ne τ.jacobiModulus_ne_zero
  have hω : algebraMap ℂ (meromorphicGerms ℂ z₀) τ.jacobiCompModulus ≠ 0 :=
    (RingHom.injective (algebraMap ℂ (meromorphicGerms ℂ z₀))).ne τ.jacobiCompModulus_ne_zero
  simp only [add_apply, smul_apply, meroWittField_apply, Algebra.smul_def, map_mul, map_div₀,
    map_inv₀]
  field_simp [hk, hω]

/-- On `τ = ofImag t ht`, `normalizeCKLieEquiv` identifies the real fractional-curvature algebra
`CayleyKleinLie ℝ (ω²) (γ²)` with `NormalizedCKLie ℝ .elliptic`. -/
theorem remark2_ofImag_normalizeCKLieEquiv (t : ℝ) (ht : 0 < t) :
    let γ := ((UpperHalfPlane.ofImag t ht).jacobiModulus).re
    let ω := ((UpperHalfPlane.ofImag t ht).jacobiCompModulus).re
    have hγ : 0 < γ := UpperHalfPlane.jacobiModulus_ofImag_re_pos t ht
    have hω : 0 < ω := by
      dsimp only [ω]; rw [UpperHalfPlane.jacobiCompModulus_ofImag_re_eq_sqrt]
      exact Real.sqrt_pos.mpr (by
        nlinarith [UpperHalfPlane.jacobiModulus_ofImag_re_pos t ht,
          UpperHalfPlane.jacobiModulus_ofImag_re_lt_one t ht])
    ckTypeOfSigns (ω ^ 2) (γ ^ 2) = .elliptic ∧
      (normalizeCKLieEquiv (pow_ne_zero 2 hω.ne') (pow_ne_zero 2 hγ.ne')).symm genJ =
        γ⁻¹ • genJ ∧
      (normalizeCKLieEquiv (pow_ne_zero 2 hω.ne') (pow_ne_zero 2 hγ.ne')).symm genP₁ =
        ω⁻¹ • genP₁ ∧
      (normalizeCKLieEquiv (pow_ne_zero 2 hω.ne') (pow_ne_zero 2 hγ.ne')).symm genP₂ =
        (ω * γ)⁻¹ • genP₂ := by
  intro γ ω hγ hω
  refine ⟨ckTypeOfSigns_pos_pos (pow_pos hω 2) (pow_pos hγ 2), ?_, ?_, ?_⟩
  · rw [normalizeCKLieEquiv_symm_genJ]; simp [abs_of_pos (pow_pos hγ 2), Real.sqrt_sq hγ.le]
  · rw [normalizeCKLieEquiv_symm_genP₁]; simp [abs_of_pos (pow_pos hω 2), Real.sqrt_sq hω.le]
  · rw [normalizeCKLieEquiv_symm_genP₂, abs_of_pos (mul_pos (pow_pos hω 2) (pow_pos hγ 2)),
      show ω ^ 2 * γ ^ 2 = (ω * γ) ^ 2 by ring, Real.sqrt_sq (mul_pos hω hγ).le]

/-- Erratum for Remark 2 (`CK_ijtp.tex:465`): `[i cs ∂, ds ∂] = (i ω²) ns ∂` and
`[i ns ∂, ds ∂] = -γ² (i cs ∂)` realize `(κ₁, κ₂) = (ω², γ²)`, so `(γ², ω²)` fails whenever
`γ² ≠ ω²` (exhibited concretely at `γ = 1 / 2`). -/
theorem remark2_literal_curvatures_erratum (z₀ : ℂ) :
    ∃ (t : ℝ) (ht : 0 < t),
      let τ := UpperHalfPlane.ofImag t ht
      let J := meroWittField z₀ (I • nsGerm τ z₀)
      let P₁ := meroWittField z₀ (I • csGerm τ z₀)
      let P₂ := meroWittField z₀ (dsGerm τ z₀)
      τ.jacobiModulus = (1 / 2 : ℝ) ∧
        ⁅P₁, P₂⁆ ≠ (τ.jacobiModulus ^ 2) • J ∧
        ⁅J, P₂⁆ ≠ (-(τ.jacobiCompModulus ^ 2)) • P₁ := by
  obtain ⟨t, ht, hk, hk'⟩ := UpperHalfPlane.exists_ofImag_jacobiModulus_eq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  set τ := UpperHalfPlane.ofImag t ht
  have hsq : ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨t, ht, hk, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hev := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
        (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) h1
    rw [← remark2UnnormNsCsDs_genP₁, ← remark2UnnormNsCsDs_genP₂, ← LieHom.map_lie,
      bracket_genP₁_genP₂, map_smul, remark2UnnormNsCsDs_genJ] at hev
    simp only [smul_apply, meroWittField_apply, meromorphicGerms.derivation_coordinate,
      mul_one, smul_smul] at hev
    have hdiff : ((τ.jacobiCompModulus ^ 2 - τ.jacobiModulus ^ 2) * I) • nsGerm τ z₀ = 0 := by
      rw [sub_mul, sub_smul, hev, sub_self]
    have hc := (mul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right
      (nsGerm_ne_zero _ z₀))).resolve_right I_ne_zero
    rw [show τ.jacobiModulus = (1 / 2 : ℝ) from hk,
      show τ.jacobiCompModulus = Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) from hk', hsq] at hc
    norm_num at hc
  · have hev := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
        (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) h2
    rw [← remark2UnnormNsCsDs_genJ, ← remark2UnnormNsCsDs_genP₂, ← LieHom.map_lie,
      bracket_genJ_genP₂, map_smul, remark2UnnormNsCsDs_genP₁] at hev
    simp only [smul_apply, meroWittField_apply, meromorphicGerms.derivation_coordinate,
      mul_one, smul_smul] at hev
    have hdiff : ((-(τ.jacobiModulus ^ 2) + τ.jacobiCompModulus ^ 2) * I) • csGerm τ z₀ = 0 := by
      dsimp only [τ] at hev ⊢
      rw [add_mul, add_smul, hev, neg_mul, neg_smul, neg_add_cancel]
    have hc := (mul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right
      (csGerm_ne_zero _ z₀))).resolve_right I_ne_zero
    rw [show τ.jacobiModulus = (1 / 2 : ℝ) from hk,
      show τ.jacobiCompModulus = Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) from hk', hsq] at hc
    norm_num at hc

end Remark2

/-! ### Remark 3: Bi-Orthogonality `|γ| < 1` and Isomorphism Chains -/

section Remark3

/-- Remark 3 (`CK_ijtp.tex:499-501`): whenever `|γ| < 1`, setting `θ = arcsin γ` yields a
bi-orthogonal pair `(biorthoPhi θ, biorthoChi θ)` in `ℂ²` with `sin θ = γ`, `cos θ = √(1 - γ²) ≠ 0`,
outer-product realizations of `sigmaGamma γ`, and injective `2 × 2` CK matrix representations. -/
theorem biortho_of_abs_lt_one {γ : ℝ} (hγ : |γ| < 1) :
    let θ := Real.arcsin γ; let ω := Real.sqrt (1 - γ ^ 2)
    Real.sin θ = γ ∧ Real.cos θ = ω ∧ Real.cos θ ≠ 0 ∧ (ω : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 ∧
      IsBiorthogonalPair (biorthoPhi θ) (biorthoChi θ) ∧
      (∀ m : Fin 3, sigmaGamma γ m =
        (I ^ ((m : ℕ) + 2) / 2 * (if m = 1 then (1 : ℂ) else ω)) •
          ∑ j : Fin 2, ∑ k : Fin 2, cCoeff m j k • ketBra (biorthoPhi θ j) (biorthoChi θ k)) ∧
      Function.Injective (matrixRepElliptic γ ω (Complex.ofReal_ne_zero.mpr (by
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hγ
        have h1 : γ ^ 2 < 1 := by nlinarith
        exact (Real.sqrt_pos.mpr (sub_pos.mpr h1)).ne'))
        (by
          obtain ⟨hlo, hhi⟩ := abs_lt.mp hγ
          have h1 : γ ^ 2 < 1 := by nlinarith
          exact_mod_cast (Real.sq_sqrt (sub_nonneg.mpr h1.le) : ω ^ 2 = 1 - γ ^ 2))) := by
  intro θ ω
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hγ
  have h1 : γ ^ 2 < 1 := by nlinarith
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (sub_pos.mpr h1)
  have hsin : Real.sin θ = γ := Real.sin_arcsin hlo.le hhi.le
  have hcos : Real.cos θ = ω := Real.cos_arcsin γ
  have hcos0 : Real.cos θ ≠ 0 := hcos ▸ hωpos.ne'
  refine ⟨hsin, hcos, hcos0, ?_, isBiorthogonalPair_biortho hcos0, fun m ↦ ?_,
    injective_matrixRepElliptic _ _ _ _⟩
  · exact_mod_cast (Real.sq_sqrt (sub_nonneg.mpr h1.le) : ω ^ 2 = 1 - γ ^ 2)
  · simpa only [hsin, hcos] using sigmaGamma_eq_ketBra_biortho hcos0 m

/-- For `0 < γ < 1`, there exists `τ = i t ∈ ℍ` matching `(γ, √(1 - γ²))` such that the
bi-orthogonal matrix realization is Lie-isomorphic to all four CK types of all three Glaisher
Witt families (Tables 2, 3, 4) as well as `{sn, cn, dn}`. -/
theorem remark3_biortho_to_witt_families {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (z₀ : ℂ) :
    ∃ (t : ℝ) (ht : 0 < t),
      let τ := UpperHalfPlane.ofImag t ht
      τ.jacobiModulus = γ ∧ τ.jacobiCompModulus = Real.sqrt (1 - γ ^ 2) ∧
        IsBiorthogonalPair (biorthoPhi (Real.arcsin γ)) (biorthoChi (Real.arcsin γ)) ∧
        (∀ ck : CKType, Nonempty (matrixRange ck τ ≃ₗ⁅ℂ⁆ (wittNcScDc ck τ z₀).range) ∧
          Nonempty (matrixRange ck τ ≃ₗ⁅ℂ⁆ (wittNsCsDs ck τ z₀).range) ∧
          Nonempty (matrixRange ck τ ≃ₗ⁅ℂ⁆ (wittNdCdSd ck τ z₀).range)) := by
  obtain ⟨t, ht, hk, hk'⟩ := UpperHalfPlane.exists_ofImag_jacobiModulus_eq hγ0 hγ1
  have hbio := (biortho_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hγ1⟩)).2.2.2.2.1
  exact ⟨t, ht, hk, hk', hbio, fun ck ↦
    ⟨⟨matrixToWittNcScDcEquiv ck _ z₀⟩, ⟨matrixToWittNsCsDsEquiv ck _ z₀⟩,
      ⟨matrixToWittNdCdSdEquiv ck _ z₀⟩⟩⟩

end Remark3

/-! ### Remark 4: Permutation Matrices and the 12-Case Orbit -/

section Remark4

/-- Vector `Ω = (k², k'², -1)` of Remark 4 (`CK_ijtp.tex:504`). -/
def omegaVec (k k' : ℂ) : Fin 3 → ℂ := ![k ^ 2, k' ^ 2, -1]

/-- First permutation matrix `(0 1)` mapping `-Ω` to Case 1 `(-k'², -k², 1)` (`CK_ijtp.tex:505`). -/
def permM₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- Second permutation matrix `(1 2)` mapping `-Ω` to Case 3 `(-k², 1, -k'²)`
(`CK_ijtp.tex:508`). -/
def permM₃ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Literally printed singular matrix of Remark 4 for Case 2 (`CK_ijtp.tex:511-514`). -/
def permM₂Lit : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 0, 1, 0]

/-- Repaired cyclic permutation matrix `(0 1 2)` mapping `Ω` to Case 2 `(k'², -1, k²)`
(`CK_ijtp.tex:511-514`). -/
def permM₂Repaired : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem permM₁_mulVec_neg_omegaVec (k k' : ℂ) :
    permM₁.mulVec (-omegaVec k k') = ![-k' ^ 2, -k ^ 2, 1] := by
  ext i; fin_cases i <;> simp [permM₁, omegaVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem permM₃_mulVec_neg_omegaVec (k k' : ℂ) :
    permM₃.mulVec (-omegaVec k k') = ![-k ^ 2, 1, -k' ^ 2] := by
  ext i; fin_cases i <;> simp [permM₃, omegaVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem permM₂Repaired_mulVec_omegaVec (k k' : ℂ) :
    permM₂Repaired.mulVec (omegaVec k k') = ![k' ^ 2, -1, k ^ 2] := by
  ext i; fin_cases i <;>
    simp [permM₂Repaired, omegaVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem isUnit_permMatrices : IsUnit permM₁ ∧ IsUnit permM₃ ∧ IsUnit permM₂Repaired := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Matrix.isUnit_iff_isUnit_det] <;>
    norm_num [Matrix.det_fin_three, permM₁, permM₃, permM₂Repaired]

/-- Erratum for Remark 4 (`CK_ijtp.tex:511-514`): `permM₂Lit` has determinant `0` (is not a
permutation matrix) and fails `permM₂Lit *ᵥ Ω = (k'², -1, k²)` whenever `k² ≠ k'²`. -/
theorem remark4_permM2_erratum :
    permM₂Lit.det = 0 ∧ ¬ IsUnit permM₂Lit ∧
      ∃ (t : ℝ) (ht : 0 < t),
        let τ := UpperHalfPlane.ofImag t ht
        τ.jacobiModulus = (1 / 2 : ℝ) ∧
          permM₂Lit.mulVec (omegaVec τ.jacobiModulus τ.jacobiCompModulus) ≠
            ![τ.jacobiCompModulus ^ 2, -1, τ.jacobiModulus ^ 2] := by
  have hdet : permM₂Lit.det = 0 := by norm_num [Matrix.det_fin_three, permM₂Lit]
  refine ⟨hdet, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  · obtain ⟨t, ht, hk, hk'⟩ := UpperHalfPlane.exists_ofImag_jacobiModulus_eq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨t, ht, hk, fun h ↦ ?_⟩
    have h2 : (UpperHalfPlane.ofImag t ht).jacobiCompModulus ^ 2 =
        (UpperHalfPlane.ofImag t ht).jacobiModulus ^ 2 := by
      have h2' := congrArg (· (2 : Fin 3)) h
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2'
      change 0 * (UpperHalfPlane.ofImag t ht).jacobiModulus ^ 2 +
          1 * (UpperHalfPlane.ofImag t ht).jacobiCompModulus ^ 2 + 0 * (-1) =
        (UpperHalfPlane.ofImag t ht).jacobiModulus ^ 2 at h2'
      linear_combination h2'
    have hsq : ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) ^ 2 = (3 / 4 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hk, hk', hsq] at h2
    norm_num at h2

/-- Twelve-element signed-permutation orbit `± Ω ∘ σ` (`CK_ijtp.tex:514`). -/
def lambdaOrbitTriple (k k' : ℂ) (p : Fin 2 × Equiv.Perm (Fin 3)) : Fin 3 → ℂ :=
  fun i ↦ (if p.1 = 0 then (1 : ℂ) else -1) * omegaVec k k' (p.2 i)

theorem lambdaOrbitTriple_sum_eq_zero {k k' : ℂ} (hk : k ^ 2 + k' ^ 2 = 1)
    (p : Fin 2 × Equiv.Perm (Fin 3)) :
    lambdaOrbitTriple k k' p 0 + lambdaOrbitTriple k k' p 1 + lambdaOrbitTriple k k' p 2 = 0 := by
  have hsum : ∑ i : Fin 3, omegaVec k k' (p.2 i) = 0 := by
    rw [Equiv.sum_comp p.2 (omegaVec k k'), Fin.sum_univ_three]
    simp only [omegaVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hk
  calc lambdaOrbitTriple k k' p 0 + lambdaOrbitTriple k k' p 1 + lambdaOrbitTriple k k' p 2
      = (if p.1 = 0 then (1 : ℂ) else -1) *
          (omegaVec k k' (p.2 0) + omegaVec k k' (p.2 1) + omegaVec k k' (p.2 2)) := by
        simp only [lambdaOrbitTriple]; ring
    _ = (if p.1 = 0 then (1 : ℂ) else -1) * ∑ i : Fin 3, omegaVec k k' (p.2 i) := by
        rw [Fin.sum_univ_three]
    _ = 0 := by rw [hsum, mul_zero]

private lemma omegaVec_injective {k k' : ℂ} (hk1 : k ^ 2 ≠ k' ^ 2) (hk2 : k ^ 2 ≠ -1)
    (hk'2 : k' ^ 2 ≠ -1) : Function.Injective (omegaVec k k') := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [omegaVec]

/-- Whenever `k² ≠ k'²`, `k² ≠ -1`, `k'² ≠ -1` and `k² + k'² = 1` with `k, k' ≠ 0`, the twelve
signed permutations `lambdaOrbitTriple k k'` are pairwise distinct (cardinality `12`). -/
theorem card_lambdaOrbit_eq_twelve {k k' : ℂ} (hk0 : k ≠ 0) (hk'0 : k' ≠ 0)
    (hk : k ^ 2 + k' ^ 2 = 1) (hk1 : k ^ 2 ≠ k' ^ 2) (hk2 : k ^ 2 ≠ -1) (hk'2 : k' ^ 2 ≠ -1) :
    (Finset.univ.image (lambdaOrbitTriple k k')).card = 12 := by
  have hinj : Function.Injective (lambdaOrbitTriple k k') := by
    rintro ⟨s₁, σ₁⟩ ⟨s₂, σ₂⟩ h
    have hs : s₁ = s₂ := by
      by_contra hsne
      have h1 : (1 : ℂ) ∈ Set.range (omegaVec k k') := by
        have h2 := congrFun h (σ₁⁻¹ 2)
        have hω2 : omegaVec k k' (σ₁ (σ₁⁻¹ 2)) = -1 := by simp [omegaVec]
        simp only [lambdaOrbitTriple] at h2; rw [hω2] at h2
        fin_cases s₁ <;> fin_cases s₂
        · exact absurd rfl hsne
        · exact ⟨σ₂ (σ₁⁻¹ 2), by simp only [Fin.isValue] at h2; norm_num at h2; exact h2.symm⟩
        · exact ⟨σ₂ (σ₁⁻¹ 2), by simp only [Fin.isValue] at h2; norm_num at h2; exact h2.symm⟩
        · exact absurd rfl hsne
      obtain ⟨j, hj⟩ := h1
      fin_cases j
      · have hsq : k ^ 2 = 1 := by simpa [omegaVec] using hj
        exact hk'0 (sq_eq_zero_iff.mp (by linear_combination hk - hsq))
      · have hsq : k' ^ 2 = 1 := by simpa [omegaVec] using hj
        exact hk0 (sq_eq_zero_iff.mp (by linear_combination hk - hsq))
      · norm_num [omegaVec] at hj
    subst hs
    have hσ : ∀ i, omegaVec k k' (σ₁ i) = omegaVec k k' (σ₂ i) := fun i ↦ by
      have hi := congrFun h i; simp only [lambdaOrbitTriple] at hi
      by_cases h0 : s₁ = 0
      · simp only [h0, ↓reduceIte, one_mul] at hi; exact hi
      · simp only [h0, ↓reduceIte, neg_mul, one_mul, neg_inj] at hi; exact hi
    exact Prod.ext rfl (Equiv.ext fun i ↦ omegaVec_injective hk1 hk2 hk'2 (hσ i))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]; decide

/-- Every real modulus `0 < γ < 1` with `γ² ≠ 1 / 2` generates all `12` distinct orbit cases. -/
theorem card_lambdaOrbit_of_real_eq_twelve {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγhalf : γ ^ 2 ≠ 1 / 2) :
    let ω : ℝ := Real.sqrt (1 - γ ^ 2)
    (Finset.univ.image (lambdaOrbitTriple (γ : ℂ) (ω : ℂ))).card = 12 := by
  intro ω
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (by nlinarith)
  have hsq : (γ : ℂ) ^ 2 + (ω : ℂ) ^ 2 = 1 := by exact_mod_cast
    (by rw [Real.sq_sqrt (by nlinarith)]; ring : γ ^ 2 + ω ^ 2 = 1)
  refine card_lambdaOrbit_eq_twelve (Complex.ofReal_ne_zero.mpr hγ0.ne')
    (Complex.ofReal_ne_zero.mpr hωpos.ne') hsq ?_ ?_ ?_
  · intro h; apply hγhalf
    have hr : γ ^ 2 = ω ^ 2 := by exact_mod_cast h
    rw [Real.sq_sqrt (by nlinarith)] at hr; linarith
  · intro h; have hr : γ ^ 2 = -1 := by exact_mod_cast h
    nlinarith [sq_nonneg γ]
  · intro h; have hr : ω ^ 2 = -1 := by exact_mod_cast h
    nlinarith [sq_nonneg ω]

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) := by
  have ha : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  rcases ha (σ 0) with h0 | h0 | h0 <;> rcases ha (σ 1) with h1 | h1 | h1 <;>
    rcases ha (σ 2) with h2 | h2 | h2 <;> simp_all

/-- General ODE/first-integral reduction for all `12` signed-permutation orbit cases: if
`(f₀, f₁, f₂)` satisfies `SatisfiesWittODE D l₀ l₁ l₂` with normalized first integrals
`(-1, -1, 1)`, then every `(s, σ) : Fin 2 × Equiv.Perm (Fin 3)` reduces to `D' = α • D` and
`g_i = β • f (σ i)` preserving both `SatisfiesWittODE` and all three first integrals `(-1, -1, 1)`,
hence yielding a `wittLieHomOfODE` realization. -/
theorem lambdaOrbit_reduction_satisfiesWittODE {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (l : Fin 3 → ℂ) (f : Fin 3 → A)
    (hode : SatisfiesWittODE D (l 0) (l 1) (l 2) (f 0) (f 1) (f 2))
    (h₁ : l 0 • f 1 ^ 2 - l 1 • f 0 ^ 2 = -1)
    (h₂ : l 1 • f 2 ^ 2 - l 2 • f 1 ^ 2 = -1)
    (h₃ : l 0 • f 2 ^ 2 - l 2 • f 0 ^ 2 = 1)
    (p : Fin 2 × Equiv.Perm (Fin 3)) :
    let ε : ℂ := if p.1 = 0 then 1 else -1
    let isEven : Bool := (p.2 0 == 0 && p.2 1 == 1) || (p.2 0 == 1 && p.2 1 == 2) ||
      (p.2 0 == 2 && p.2 1 == 0)
    let α : ℂ := if p.1 = 0 then (if isEven then 1 else I) else (if isEven then -I else -1)
    let β : ℂ := if (decide (p.1 = 0) == isEven) then 1 else I
    let l' : Fin 3 → ℂ := fun i ↦ ε * l (p.2 i)
    let g : Fin 3 → A := fun i ↦ β • f (p.2 i)
    SatisfiesWittODE (α • D) (l' 0) (l' 1) (l' 2) (g 0) (g 1) (g 2) ∧
      ((l' 0) • g 1 ^ 2 - (l' 1) • g 0 ^ 2 = -1 ∧
        (l' 1) • g 2 ^ 2 - (l' 2) • g 1 ^ 2 = -1 ∧
        (l' 0) • g 2 ^ 2 - (l' 2) • g 0 ^ 2 = 1) := by
  intro ε isEven α β l' g
  have hsmul_sq : ∀ (c : ℂ) (x : A), (c • x) ^ 2 = (c ^ 2) • x ^ 2 := fun c x ↦ by
    simp only [sq, Algebra.smul_def, map_mul]; ring
  have hsmul_mul : ∀ (c₁ c₂ : ℂ) (x y : A), (c₁ • x) * (c₂ • y) = (c₁ * c₂) • (x * y) :=
    fun c₁ c₂ x y ↦ by simp only [Algebra.smul_def, map_mul]; ring
  rw [satisfiesWittODE_iff] at hode ⊢
  obtain ⟨ha, hb, hc⟩ := hode
  have hode' (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      D (f i) + l i • (f j * f k) = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;>
      first | exact ha | exact hb | exact hc |
        (rw [mul_comm]; first | exact ha | exact hb | exact hc)
  have hchk : α * β = ε * β ^ 2 := by
    rcases p with ⟨s, σ⟩
    rcases perm_fin3_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      fin_cases s <;> simp [ε, isEven, α, β, h0, h1, I_sq]
  have hstep : ∀ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      (α • D) (g i) + l' i • (g j * g k) = 0 := fun i j k hij hik hjk ↦ by
    dsimp only [g, l']
    rw [smul_apply, Derivation.map_smul, smul_smul, hsmul_mul, smul_smul, ← sq,
      mul_right_comm ε _ (β ^ 2), ← hchk, ← smul_smul (α * β) (l (p.2 i)), ← smul_add,
      hode' (p.2 i) (p.2 j) (p.2 k) (p.2.injective.ne hij) (p.2.injective.ne hik)
        (p.2.injective.ne hjk),
      smul_zero]
  refine ⟨⟨hstep 0 1 2 (by decide) (by decide) (by decide),
    hstep 1 0 2 (by decide) (by decide) (by decide),
    hstep 2 1 0 (by decide) (by decide) (by decide)⟩, ?_⟩
  have hη : ε * β ^ 2 = if isEven then 1 else -1 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp p.1.isLt with h | h
    · have hs : p.1 = 0 := Fin.ext (by omega)
      cases hEv : isEven <;> simp [ε, β, hs, hEv, I_sq]
    · have hs : p.1 = 1 := Fin.ext (by omega)
      cases hEv : isEven <;> simp [ε, β, hs, hEv, I_sq]
  have hpair (i j : Fin 3) :
      l' i • g j ^ 2 - l' j • g i ^ 2 =
        (if isEven then (1 : ℂ) else -1) •
          (l (p.2 i) • f (p.2 j) ^ 2 - l (p.2 j) • f (p.2 i) ^ 2) := by
    dsimp only [l', g]
    simp only [hsmul_sq, smul_smul, mul_right_comm ε _ (β ^ 2), hη]
    rw [← smul_smul (if isEven then (1 : ℂ) else -1),
      ← smul_smul (if isEven then (1 : ℂ) else -1), ← smul_sub]
  rcases perm_fin3_cases p.2 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hEv : isEven = true := by dsimp only [isEven]; rw [h0, h1]; rfl
    simp only [hpair, h0, h1, h2, hEv, ↓reduceIte, one_smul]; exact ⟨h₁, h₂, h₃⟩
  · have hEv : isEven = true := by dsimp only [isEven]; rw [h0, h1]; rfl
    simp only [hpair, h0, h1, h2, hEv, ↓reduceIte, one_smul]
    exact ⟨h₂, by linear_combination -h₃, by linear_combination -h₁⟩
  · have hEv : isEven = true := by dsimp only [isEven]; rw [h0, h1]; rfl
    simp only [hpair, h0, h1, h2, hEv, ↓reduceIte, one_smul]
    exact ⟨by linear_combination -h₃, h₁, by linear_combination -h₂⟩
  · have hEv : isEven = false := by dsimp only [isEven]; rw [h0, h1]; rfl
    simp only [hpair, h0, h1, h2, hEv, Bool.false_eq_true, ↓reduceIte, neg_one_smul]
    exact ⟨by linear_combination h₁, by linear_combination -h₃, by linear_combination -h₂⟩
  · have hEv : isEven = false := by dsimp only [isEven]; rw [h0, h1]; rfl
    simp only [hpair, h0, h1, h2, hEv, Bool.false_eq_true, ↓reduceIte, neg_one_smul]
    exact ⟨by linear_combination h₂, by linear_combination h₁, by linear_combination h₃⟩
  · have hEv : isEven = false := by dsimp only [isEven]; rw [h0, h1]; rfl
    simp only [hpair, h0, h1, h2, hEv, Bool.false_eq_true, ↓reduceIte, neg_one_smul]
    exact ⟨by linear_combination -h₃, by linear_combination h₂, by linear_combination -h₁⟩

end Remark4

end
end Papers.arxiv_2512_00064
