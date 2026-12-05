module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin,
   "Inverse limits of CM points on certain Shimura varieties", arXiv:2505.09163,
   https://arxiv.org/abs/2505.09163, DOI: https://doi.org/10.1016/j.exmath.2026.125754. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_09163/README.md.
-/

public import Papers.arxiv_2505_09163.CMPointsShimura

/-!
# Form-Class Quotient Transitions, Lemma 3.3 Bijection, and CM Partitions

This module establishes level-transition and quotient-surjection maps on definite binary quadratic
form class spaces, proves Lemma 3.3 identifying
`Q(D, N)± / ~_Γ` with `CM(D, Γ \ ℍ±)` for `Γ ≤ Γ₁(N)` (in particular `Γ₁(N)` and `Γ(N)`),
proves naturality of `ρ` with respect to covering and forgetful maps, and establishes the
discriminant partition of CM points on `Y₁(N)±`, `Y(N)±`, `H̃₁±`, and `H̃±` used in Corollary 4.3
for Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits of CM points on certain Shimura
varieties* (`arXiv:2505.09163`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.definiteForms_anti_of_dvd`,
  `Papers.arxiv_2505_09163.signedDefiniteForms_anti_of_dvd`,
  `Papers.arxiv_2505_09163.cmHalfPlane_anti_of_dvd`: antitonicity of primitive forms and CM
  points under level divisibility `N ∣ M`.
* `Papers.arxiv_2505_09163.formClassQuotMap`,
  `Papers.arxiv_2505_09163.signedFormClassQuotMap`,
  `Papers.arxiv_2505_09163.signedFormClassQuotMap_gamma1_surjective`,
  `Papers.arxiv_2505_09163.signedFormClassQuotMap_gamma_surjective`,
  `Papers.arxiv_2505_09163.formClassLevelMap`,
  `Papers.arxiv_2505_09163.signedFormClassLevelMap`,
  `Papers.arxiv_2505_09163.formClassY1LevelMap`,
  `Papers.arxiv_2505_09163.formClassYLevelMap`,
  `Papers.arxiv_2505_09163.signedFormClassY1LevelMap`,
  `Papers.arxiv_2505_09163.signedFormClassYLevelMap`,
  `Papers.arxiv_2505_09163.formClassForgetMap`,
  `Papers.arxiv_2505_09163.signedFormClassForgetMap`: quotient surjections, level-transition
  maps, and forgetful maps on form class quotients (including Remark 2.3).
* `Papers.arxiv_2505_09163.signedFormQuotToCMQuot`,
  `Papers.arxiv_2505_09163.signedFormQuotEquivCMQuot`,
  `Papers.arxiv_2505_09163.signedFormY1EquivCMY1`,
  `Papers.arxiv_2505_09163.signedFormYEquivCMY`: Lemma 3.3 bijection `ρ` between signed form
  classes and CM points on Shimura curves.
* `Papers.arxiv_2505_09163.coverCMQuot`, `Papers.arxiv_2505_09163.coverCMY1PM`,
  `Papers.arxiv_2505_09163.coverCMYPM`, `Papers.arxiv_2505_09163.forgetCMYPM`, and
  naturality theorems: compatibility of `ρ` and `ρ⁻¹` with covering and forgetful maps.
* `Papers.arxiv_2505_09163.eq_of_mem_cmQuotSet`,
  `Papers.arxiv_2505_09163.allCMShimuraY1PM_eq_iUnion`,
  `Papers.arxiv_2505_09163.allCMShimuraYPM_eq_iUnion`,
  `Papers.arxiv_2505_09163.cm1PM_eq_iUnion`, `Papers.arxiv_2505_09163.cmPM_eq_iUnion`: CM
  discriminant disjointness and partitions across negative discriminants.

## Source correspondence

* `CM-points_0514_.tex`, Remark 2.3 (`\label{MNsurjective}`,
  lines 363–371): natural surjections on form class quotients at the same form level.
* `CM-points_0514_.tex`, Lemma 3.3 (`\label{formpoint}`, lines 426–496) and Definition 3.4
  (`\label{CMDH}`, lines 511–521): bijection `ρ`
  and inverse systems of CM points.
* `CM-points_0514_.tex`, Corollary 4.3 (lines 619–660): CM
  discriminant partition on `Y₁(N)±`, `Y(N)±`, `H̃₁±`, and `H̃±`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate

/-! ### Divisibility Antitonicity for Forms and CM Points -/

private theorem gcd_eq_one_of_dvd {a : ℤ} {N M : ℕ} (hNM : N ∣ M)
    (hcop : Int.gcd a M = 1) : Int.gcd a N = 1 := by
  obtain ⟨k, rfl⟩ := hNM
  have hcopZ : IsCoprime a ((N : ℤ) * (k : ℤ)) := by
    simpa [Nat.cast_mul] using Int.isCoprime_iff_gcd_eq_one.mpr hcop
  exact Int.isCoprime_iff_gcd_eq_one.mp hcopZ.of_mul_right_left

/-- Primitivity modulo `M` for positive definite forms implies primitivity modulo `N ∣ M`. -/
theorem definiteForms_anti_of_dvd {D : ℤ} {N M : ℕ} (hNM : N ∣ M) :
    definiteForms D M ⊆ definiteForms D N := fun _ hQ ↦
  let ⟨hprim, hdisc, ha, hcop⟩ := mem_definiteForms_iff.mp hQ
  mem_definiteForms_iff.mpr ⟨hprim, hdisc, ha, gcd_eq_one_of_dvd hNM hcop⟩

/-- Primitivity modulo `M` for negative definite forms implies primitivity modulo `N ∣ M`. -/
theorem negDefiniteForms_anti_of_dvd {D : ℤ} {N M : ℕ} (hNM : N ∣ M) :
    negDefiniteForms D M ⊆ negDefiniteForms D N := fun _ hQ ↦
  mem_negDefiniteForms_iff.mpr (definiteForms_anti_of_dvd hNM (mem_negDefiniteForms_iff.mp hQ))

/-- Primitivity modulo `M` for signed definite forms implies primitivity modulo `N ∣ M`. -/
theorem signedDefiniteForms_anti_of_dvd {D : ℤ} {N M : ℕ} (hNM : N ∣ M) :
    signedDefiniteForms D M ⊆ signedDefiniteForms D N := by
  intro _ hQ
  rcases mem_signedDefiniteForms_iff.mp hQ with hpos | hneg
  · exact mem_signedDefiniteForms_iff.mpr (Or.inl (definiteForms_anti_of_dvd hNM hpos))
  · exact mem_signedDefiniteForms_iff.mpr (Or.inr (definiteForms_anti_of_dvd hNM hneg))

/-- If a CM point `τ ∈ ℍ±` is primitive modulo `M` and `N ∣ M`, then it is primitive modulo `N`. -/
theorem isPrimitiveMod_anti_of_dvd {N M : ℕ} (hNM : N ∣ M) {τ : UpperLowerHalfPlane}
    (hτ : IsPrimitiveMod τ M) : IsPrimitiveMod τ N := by
  obtain ⟨a, b, c, ha, hgcd, hroot, hcop⟩ := (isPrimitiveMod_iff_exists_poly τ M).mp hτ
  exact (isPrimitiveMod_iff_exists_poly τ N).mpr
    ⟨a, b, c, ha, hgcd, hroot, gcd_eq_one_of_dvd hNM hcop⟩

/-- Level divisibility `N ∣ M` reverses the inclusion `ℍ(D, M)± ⊆ ℍ(D, N)±`. -/
theorem cmHalfPlane_anti_of_dvd {D : ℤ} {N M : ℕ} (hNM : N ∣ M) :
    cmHalfPlane D M ⊆ cmHalfPlane D N := fun _ hτ ↦
  let ⟨hcm, hdisc, hcop⟩ := mem_cmHalfPlane_iff.mp hτ
  mem_cmHalfPlane_iff.mpr ⟨hcm, hdisc, gcd_eq_one_of_dvd hNM hcop⟩

/-! ### Quotient, Level-Transition, and Forgetful Maps on Form Class Quotients -/

/-- Natural projection `Q(D, N) / ~_{Γ₁} → Q(D, N) / ~_{Γ₂}` associated to `Γ₁ ≤ Γ₂`. -/
def formClassQuotMap {D : ℤ} {N : ℕ} {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) :
    FormClassQuot D N Γ₁ → FormClassQuot D N Γ₂ :=
  Quotient.map (sa := formSetoid D N Γ₁) (sb := formSetoid D N Γ₂) id fun _ _ hrel ↦
    let ⟨γ, hγ, heq⟩ := (formSetoid_r Γ₁).mp hrel
    (formSetoid_r Γ₂).mpr ⟨γ, h hγ, heq⟩

/-- Action of `formClassQuotMap` on equivalence classes `[Q]_{Γ₁}`. -/
@[simp]
theorem formClassQuotMap_mk {D : ℤ} {N : ℕ} {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂)
    (Q : ↥(definiteForms D N)) :
    formClassQuotMap h (formClassMk Γ₁ Q) = formClassMk Γ₂ Q := by
  rw [formClassQuotMap, formClassMk_def, formClassMk_def]; rfl

/-- Every subgroup-inclusion projection `Q(D, N) / ~_{Γ₁} → Q(D, N) / ~_{Γ₂}` is surjective. -/
theorem formClassQuotMap_surjective {D : ℤ} {N : ℕ} {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) :
    Function.Surjective (formClassQuotMap (D := D) (N := N) h) := by
  intro x
  obtain ⟨Q, rfl⟩ := formClassMk_surjective Γ₂ x
  exact ⟨formClassMk Γ₁ Q, formClassQuotMap_mk h Q⟩

/-- Identity property of `formClassQuotMap`. -/
@[simp]
theorem formClassQuotMap_id {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)} (h : Γ ≤ Γ)
    (x : FormClassQuot D N Γ) : formClassQuotMap h x = x := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective Γ x
  exact formClassQuotMap_mk h Q

/-- Composition law for `formClassQuotMap`. -/
theorem formClassQuotMap_comp {D : ℤ} {N : ℕ} {Γ₁ Γ₂ Γ₃ : Subgroup SL(2, ℤ)}
    (h₁ : Γ₁ ≤ Γ₂) (h₂ : Γ₂ ≤ Γ₃) (x : FormClassQuot D N Γ₁) :
    formClassQuotMap h₂ (formClassQuotMap h₁ x) = formClassQuotMap (h₁.trans h₂) x := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective Γ₁ x
  simp only [formClassQuotMap_mk]

/-- Natural projection `Q(D, N)± / ~_{Γ₁} → Q(D, N)± / ~_{Γ₂}` associated to `Γ₁ ≤ Γ₂`. -/
def signedFormClassQuotMap {D : ℤ} {N : ℕ} {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂) :
    SignedFormClassQuot D N Γ₁ → SignedFormClassQuot D N Γ₂ :=
  Quotient.map (sa := signedFormSetoid D N Γ₁) (sb := signedFormSetoid D N Γ₂) id fun _ _ hrel ↦
    let ⟨γ, hγ, heq⟩ := (signedFormSetoid_r Γ₁).mp hrel
    (signedFormSetoid_r Γ₂).mpr ⟨γ, h hγ, heq⟩

/-- Action of `signedFormClassQuotMap` on equivalence classes `[Q]_{Γ₁}`. -/
@[simp]
theorem signedFormClassQuotMap_mk {D : ℤ} {N : ℕ} {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (h : Γ₁ ≤ Γ₂)
    (Q : ↥(signedDefiniteForms D N)) :
    signedFormClassQuotMap h (signedFormClassMk Γ₁ Q) = signedFormClassMk Γ₂ Q := by
  rw [signedFormClassQuotMap, signedFormClassMk_def, signedFormClassMk_def]; rfl

/-- Every subgroup-inclusion projection `Q(D, N)± / ~_{Γ₁} → Q(D, N)± / ~_{Γ₂}` is surjective. -/
theorem signedFormClassQuotMap_surjective {D : ℤ} {N : ℕ} {Γ₁ Γ₂ : Subgroup SL(2, ℤ)}
    (h : Γ₁ ≤ Γ₂) :
    Function.Surjective (signedFormClassQuotMap (D := D) (N := N) h) := by
  intro x
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective Γ₂ x
  exact ⟨signedFormClassMk Γ₁ Q, signedFormClassQuotMap_mk h Q⟩

/-- Identity property of `signedFormClassQuotMap`. -/
@[simp]
theorem signedFormClassQuotMap_id {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)} (h : Γ ≤ Γ)
    (x : SignedFormClassQuot D N Γ) : signedFormClassQuotMap h x = x := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective Γ x
  exact signedFormClassQuotMap_mk h Q

/-- Composition law for `signedFormClassQuotMap`. -/
theorem signedFormClassQuotMap_comp {D : ℤ} {N : ℕ} {Γ₁ Γ₂ Γ₃ : Subgroup SL(2, ℤ)}
    (h₁ : Γ₁ ≤ Γ₂) (h₂ : Γ₂ ≤ Γ₃) (x : SignedFormClassQuot D N Γ₁) :
    signedFormClassQuotMap h₂ (signedFormClassQuotMap h₁ x) =
      signedFormClassQuotMap (h₁.trans h₂) x := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective Γ₁ x
  simp only [signedFormClassQuotMap_mk]

/-- Remark 2.3: for `N ∣ M`, the natural map
`Q(D, N)± / ~_{Γ₁(M)} → Q(D, N)± / ~_{Γ₁(N)}` is surjective. -/
theorem signedFormClassQuotMap_gamma1_surjective (D : ℤ) {N M : ℕ} (hNM : N ∣ M) :
    Function.Surjective
      (signedFormClassQuotMap (D := D) (N := N) (gamma1_anti_of_dvd hNM)) :=
  signedFormClassQuotMap_surjective (gamma1_anti_of_dvd hNM)

/-- Remark 2.3: for `N ∣ M`, the natural map
`Q(D, N)± / ~_{Γ(M)} → Q(D, N)± / ~_{Γ(N)}` is surjective. -/
theorem signedFormClassQuotMap_gamma_surjective (D : ℤ) {N M : ℕ} (hNM : N ∣ M) :
    Function.Surjective
      (signedFormClassQuotMap (D := D) (N := N) (gamma_anti_of_dvd hNM)) :=
  signedFormClassQuotMap_surjective (gamma_anti_of_dvd hNM)

/-- Level-transition map `Q(D, M) / ~_{Γ_M} → Q(D, N) / ~_{Γ_N}` for `N ∣ M` and `Γ_M ≤ Γ_N`. -/
def formClassLevelMap {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN) :
    FormClassQuot D M ΓM → FormClassQuot D N ΓN :=
  Quotient.map (sa := formSetoid D M ΓM) (sb := formSetoid D N ΓN)
    (Set.inclusion (definiteForms_anti_of_dvd hNM)) fun _ _ hrel ↦
      let ⟨γ, hγ, heq⟩ := (formSetoid_r ΓM).mp hrel
      (formSetoid_r ΓN).mpr ⟨γ, hΓ hγ, heq⟩

/-- Action of `formClassLevelMap` on classes `[Q]_{Γ_M}`. -/
@[simp]
theorem formClassLevelMap_mk {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN) (Q : ↥(definiteForms D M)) :
    formClassLevelMap hNM hΓ (formClassMk ΓM Q) =
      formClassMk ΓN ⟨Q.1, definiteForms_anti_of_dvd hNM Q.2⟩ := by
  rw [formClassLevelMap, formClassMk_def, formClassMk_def]; rfl

/-- Reflexivity of `formClassLevelMap`. -/
@[simp]
theorem formClassLevelMap_refl {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hNN : N ∣ N) (hΓ : Γ ≤ Γ) (x : FormClassQuot D N Γ) :
    formClassLevelMap hNN hΓ x = x := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective Γ x
  rw [formClassLevelMap_mk]

/-- Composition law for `formClassLevelMap`. -/
theorem formClassLevelMap_comp {D : ℤ} {N M K : ℕ} {ΓK ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hMK : M ∣ K) (hΓ₁ : ΓK ≤ ΓM) (hΓ₂ : ΓM ≤ ΓN)
    (x : FormClassQuot D K ΓK) :
    formClassLevelMap hNM hΓ₂ (formClassLevelMap hMK hΓ₁ x) =
      formClassLevelMap (hNM.trans hMK) (hΓ₁.trans hΓ₂) x := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective ΓK x
  simp only [formClassLevelMap_mk]

/-- Level-transition map `Q(D, M)± / ~_{Γ_M} → Q(D, N)± / ~_{Γ_N}` for `N ∣ M` and
`Γ_M ≤ Γ_N`. -/
def signedFormClassLevelMap {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN) :
    SignedFormClassQuot D M ΓM → SignedFormClassQuot D N ΓN :=
  Quotient.map (sa := signedFormSetoid D M ΓM) (sb := signedFormSetoid D N ΓN)
    (Set.inclusion (signedDefiniteForms_anti_of_dvd hNM)) fun _ _ hrel ↦
      let ⟨γ, hγ, heq⟩ := (signedFormSetoid_r ΓM).mp hrel
      (signedFormSetoid_r ΓN).mpr ⟨γ, hΓ hγ, heq⟩

/-- Action of `signedFormClassLevelMap` on classes `[Q]_{Γ_M}`. -/
@[simp]
theorem signedFormClassLevelMap_mk {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN) (Q : ↥(signedDefiniteForms D M)) :
    signedFormClassLevelMap hNM hΓ (signedFormClassMk ΓM Q) =
      signedFormClassMk ΓN ⟨Q.1, signedDefiniteForms_anti_of_dvd hNM Q.2⟩ := by
  rw [signedFormClassLevelMap, signedFormClassMk_def, signedFormClassMk_def]; rfl

/-- Reflexivity of `signedFormClassLevelMap`. -/
@[simp]
theorem signedFormClassLevelMap_refl {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hNN : N ∣ N) (hΓ : Γ ≤ Γ) (x : SignedFormClassQuot D N Γ) :
    signedFormClassLevelMap hNN hΓ x = x := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective Γ x
  rw [signedFormClassLevelMap_mk]

/-- Composition law for `signedFormClassLevelMap`. -/
theorem signedFormClassLevelMap_comp {D : ℤ} {N M K : ℕ} {ΓK ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hMK : M ∣ K) (hΓ₁ : ΓK ≤ ΓM) (hΓ₂ : ΓM ≤ ΓN)
    (x : SignedFormClassQuot D K ΓK) :
    signedFormClassLevelMap hNM hΓ₂ (signedFormClassLevelMap hMK hΓ₁ x) =
      signedFormClassLevelMap (hNM.trans hMK) (hΓ₁.trans hΓ₂) x := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective ΓK x
  simp only [signedFormClassLevelMap_mk]

/-- Transition map `Q(D, m) / ~_{Γ₁(m)} → Q(D, n) / ~_{Γ₁(n)}` over `DivPoset`. -/
def formClassY1LevelMap {D : ℤ} {n m : DivPoset} (h : n ≤ m) :
    FormClassQuot D m.val (Gamma1 m.val) → FormClassQuot D n.val (Gamma1 n.val) :=
  formClassLevelMap h (gamma1_anti_of_dvd h)

/-- Action of `formClassY1LevelMap` on classes `[Q]_{Γ₁(m)}`. -/
@[simp]
theorem formClassY1LevelMap_mk {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (Q : ↥(definiteForms D m.val)) :
    formClassY1LevelMap h (formClassMk (Gamma1 m.val) Q) =
      formClassMk (Gamma1 n.val) ⟨Q.1, definiteForms_anti_of_dvd h Q.2⟩ := by
  rw [formClassY1LevelMap]; exact formClassLevelMap_mk h (gamma1_anti_of_dvd h) Q

/-- Reflexivity of `formClassY1LevelMap`. -/
@[simp]
theorem formClassY1LevelMap_refl {D : ℤ} {n : DivPoset} (h : n ≤ n)
    (x : FormClassQuot D n.val (Gamma1 n.val)) : formClassY1LevelMap h x = x :=
  formClassLevelMap_refl h (gamma1_anti_of_dvd h) x

/-- Composition law for `formClassY1LevelMap`. -/
@[simp]
theorem formClassY1LevelMap_comp {D : ℤ} {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : FormClassQuot D k.val (Gamma1 k.val)) :
    formClassY1LevelMap h₁ (formClassY1LevelMap h₂ x) = formClassY1LevelMap (h₁.trans h₂) x :=
  formClassLevelMap_comp h₁ h₂ (gamma1_anti_of_dvd h₂) (gamma1_anti_of_dvd h₁) x

/-- Transition map `Q(D, m) / ~_{Γ(m)} → Q(D, n) / ~_{Γ(n)}` over `DivPoset`. -/
def formClassYLevelMap {D : ℤ} {n m : DivPoset} (h : n ≤ m) :
    FormClassQuot D m.val (Gamma m.val) → FormClassQuot D n.val (Gamma n.val) :=
  formClassLevelMap h (gamma_anti_of_dvd h)

/-- Action of `formClassYLevelMap` on classes `[Q]_{Γ(m)}`. -/
@[simp]
theorem formClassYLevelMap_mk {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (Q : ↥(definiteForms D m.val)) :
    formClassYLevelMap h (formClassMk (Gamma m.val) Q) =
      formClassMk (Gamma n.val) ⟨Q.1, definiteForms_anti_of_dvd h Q.2⟩ := by
  rw [formClassYLevelMap]; exact formClassLevelMap_mk h (gamma_anti_of_dvd h) Q

/-- Reflexivity of `formClassYLevelMap`. -/
@[simp]
theorem formClassYLevelMap_refl {D : ℤ} {n : DivPoset} (h : n ≤ n)
    (x : FormClassQuot D n.val (Gamma n.val)) : formClassYLevelMap h x = x :=
  formClassLevelMap_refl h (gamma_anti_of_dvd h) x

/-- Composition law for `formClassYLevelMap`. -/
@[simp]
theorem formClassYLevelMap_comp {D : ℤ} {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : FormClassQuot D k.val (Gamma k.val)) :
    formClassYLevelMap h₁ (formClassYLevelMap h₂ x) = formClassYLevelMap (h₁.trans h₂) x :=
  formClassLevelMap_comp h₁ h₂ (gamma_anti_of_dvd h₂) (gamma_anti_of_dvd h₁) x

/-- Transition map `Q(D, m)± / ~_{Γ₁(m)} → Q(D, n)± / ~_{Γ₁(n)}` over `DivPoset`. -/
def signedFormClassY1LevelMap {D : ℤ} {n m : DivPoset} (h : n ≤ m) :
    SignedFormClassQuot D m.val (Gamma1 m.val) → SignedFormClassQuot D n.val (Gamma1 n.val) :=
  signedFormClassLevelMap h (gamma1_anti_of_dvd h)

/-- Action of `signedFormClassY1LevelMap` on classes `[Q]_{Γ₁(m)}`. -/
@[simp]
theorem signedFormClassY1LevelMap_mk {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (Q : ↥(signedDefiniteForms D m.val)) :
    signedFormClassY1LevelMap h (signedFormClassMk (Gamma1 m.val) Q) =
      signedFormClassMk (Gamma1 n.val) ⟨Q.1, signedDefiniteForms_anti_of_dvd h Q.2⟩ := by
  rw [signedFormClassY1LevelMap]; exact signedFormClassLevelMap_mk h (gamma1_anti_of_dvd h) Q

/-- Reflexivity of `signedFormClassY1LevelMap`. -/
@[simp]
theorem signedFormClassY1LevelMap_refl {D : ℤ} {n : DivPoset} (h : n ≤ n)
    (x : SignedFormClassQuot D n.val (Gamma1 n.val)) : signedFormClassY1LevelMap h x = x :=
  signedFormClassLevelMap_refl h (gamma1_anti_of_dvd h) x

/-- Composition law for `signedFormClassY1LevelMap`. -/
@[simp]
theorem signedFormClassY1LevelMap_comp {D : ℤ} {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : SignedFormClassQuot D k.val (Gamma1 k.val)) :
    signedFormClassY1LevelMap h₁ (signedFormClassY1LevelMap h₂ x) =
      signedFormClassY1LevelMap (h₁.trans h₂) x :=
  signedFormClassLevelMap_comp h₁ h₂ (gamma1_anti_of_dvd h₂) (gamma1_anti_of_dvd h₁) x

/-- Transition map `Q(D, m)± / ~_{Γ(m)} → Q(D, n)± / ~_{Γ(n)}` over `DivPoset`. -/
def signedFormClassYLevelMap {D : ℤ} {n m : DivPoset} (h : n ≤ m) :
    SignedFormClassQuot D m.val (Gamma m.val) → SignedFormClassQuot D n.val (Gamma n.val) :=
  signedFormClassLevelMap h (gamma_anti_of_dvd h)

/-- Action of `signedFormClassYLevelMap` on classes `[Q]_{Γ(m)}`. -/
@[simp]
theorem signedFormClassYLevelMap_mk {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (Q : ↥(signedDefiniteForms D m.val)) :
    signedFormClassYLevelMap h (signedFormClassMk (Gamma m.val) Q) =
      signedFormClassMk (Gamma n.val) ⟨Q.1, signedDefiniteForms_anti_of_dvd h Q.2⟩ := by
  rw [signedFormClassYLevelMap]; exact signedFormClassLevelMap_mk h (gamma_anti_of_dvd h) Q

/-- Reflexivity of `signedFormClassYLevelMap`. -/
@[simp]
theorem signedFormClassYLevelMap_refl {D : ℤ} {n : DivPoset} (h : n ≤ n)
    (x : SignedFormClassQuot D n.val (Gamma n.val)) : signedFormClassYLevelMap h x = x :=
  signedFormClassLevelMap_refl h (gamma_anti_of_dvd h) x

/-- Composition law for `signedFormClassYLevelMap`. -/
@[simp]
theorem signedFormClassYLevelMap_comp {D : ℤ} {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : SignedFormClassQuot D k.val (Gamma k.val)) :
    signedFormClassYLevelMap h₁ (signedFormClassYLevelMap h₂ x) =
      signedFormClassYLevelMap (h₁.trans h₂) x :=
  signedFormClassLevelMap_comp h₁ h₂ (gamma_anti_of_dvd h₂) (gamma_anti_of_dvd h₁) x

/-- Forgetful surjection `Q(D, N) / ~_{Γ(N)} → Q(D, N) / ~_{Γ₁(N)}`. -/
def formClassForgetMap (D : ℤ) (N : ℕ) :
    FormClassQuot D N (Gamma N) → FormClassQuot D N (Gamma1 N) :=
  formClassQuotMap (gamma_le_gamma1 N)

/-- Action of `formClassForgetMap` on classes `[Q]_{Γ(N)}`. -/
@[simp]
theorem formClassForgetMap_mk (D : ℤ) (N : ℕ) (Q : ↥(definiteForms D N)) :
    formClassForgetMap D N (formClassMk (Gamma N) Q) = formClassMk (Gamma1 N) Q := by
  rw [formClassForgetMap]; exact formClassQuotMap_mk (gamma_le_gamma1 N) Q

/-- `formClassForgetMap` is surjective. -/
theorem formClassForgetMap_surjective (D : ℤ) (N : ℕ) :
    Function.Surjective (formClassForgetMap D N) :=
  formClassQuotMap_surjective (gamma_le_gamma1 N)

/-- Compatibility of `formClassForgetMap` with `DivPoset` level transitions. -/
theorem formClassForgetMap_level {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (x : FormClassQuot D m.val (Gamma m.val)) :
    formClassY1LevelMap h (formClassForgetMap D m.val x) =
      formClassForgetMap D n.val (formClassYLevelMap h x) := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective (Gamma m.val) x
  simp only [formClassForgetMap_mk, formClassY1LevelMap_mk, formClassYLevelMap_mk]

/-- Forgetful surjection `Q(D, N)± / ~_{Γ(N)} → Q(D, N)± / ~_{Γ₁(N)}`. -/
def signedFormClassForgetMap (D : ℤ) (N : ℕ) :
    SignedFormClassQuot D N (Gamma N) → SignedFormClassQuot D N (Gamma1 N) :=
  signedFormClassQuotMap (gamma_le_gamma1 N)

/-- Action of `signedFormClassForgetMap` on classes `[Q]_{Γ(N)}`. -/
@[simp]
theorem signedFormClassForgetMap_mk (D : ℤ) (N : ℕ) (Q : ↥(signedDefiniteForms D N)) :
    signedFormClassForgetMap D N (signedFormClassMk (Gamma N) Q) =
      signedFormClassMk (Gamma1 N) Q := by
  rw [signedFormClassForgetMap]; exact signedFormClassQuotMap_mk (gamma_le_gamma1 N) Q

/-- `signedFormClassForgetMap` is surjective. -/
theorem signedFormClassForgetMap_surjective (D : ℤ) (N : ℕ) :
    Function.Surjective (signedFormClassForgetMap D N) :=
  signedFormClassQuotMap_surjective (gamma_le_gamma1 N)

/-- Compatibility of `signedFormClassForgetMap` with `DivPoset` level transitions. -/
theorem signedFormClassForgetMap_level {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (x : SignedFormClassQuot D m.val (Gamma m.val)) :
    signedFormClassY1LevelMap h (signedFormClassForgetMap D m.val x) =
      signedFormClassForgetMap D n.val (signedFormClassYLevelMap h x) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (Gamma m.val) x
  simp only [signedFormClassForgetMap_mk, signedFormClassY1LevelMap_mk, signedFormClassYLevelMap_mk]

/-! ### Lemma 3.3: Form-Class to CM-Point Bijection -/

private theorem signedFormPoint_im_pos_of_mem_definiteForms {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : ↥(signedDefiniteForms D N)} (hpos : Q.1 ∈ definiteForms D N) :
    0 < (signedFormPoint hD Q).1.im := by
  rw [signedFormPoint_of_mem_definiteForms hD hpos, coe_ofUpper]
  exact (formRoot hD ⟨Q.1, hpos⟩).2

private theorem signedFormPoint_im_neg_of_mem_negDefiniteForms {D : ℤ} {N : ℕ} (hD : D < 0)
    {Q : ↥(signedDefiniteForms D N)} (hneg : Q.1 ∈ negDefiniteForms D N) :
    (signedFormPoint hD Q).1.im < 0 := by
  rw [signedFormPoint_of_mem_negDefiniteForms hD hneg, coe_conjHalfPlane, coe_ofUpper]
  simpa using (formRoot hD ⟨-Q.1, mem_negDefiniteForms_iff.mp hneg⟩).2

private theorem signedFormPoint_injective {D : ℤ} {N : ℕ} (hD : D < 0) :
    Function.Injective (signedFormPoint (D := D) (N := N) hD) := by
  intro Q₁ Q₂ hτ
  apply Subtype.ext
  rcases mem_signedDefiniteForms_iff.mp Q₁.2 with hpos₁ | hneg₁ <;>
    rcases mem_signedDefiniteForms_iff.mp Q₂.2 with hpos₂ | hneg₂
  · have h₁ := cmPosForm_signedFormPoint_of_mem_definiteForms hD hpos₁
    have h₂ := cmPosForm_signedFormPoint_of_mem_definiteForms hD hpos₂
    rw [← h₁, ← h₂]; congr 1
  · exfalso
    have him₁ := signedFormPoint_im_pos_of_mem_definiteForms hD hpos₁
    have him₂ := signedFormPoint_im_neg_of_mem_negDefiniteForms hD
      (mem_negDefiniteForms_iff.mpr hneg₂)
    rw [hτ] at him₁; linarith
  · exfalso
    have him₁ := signedFormPoint_im_neg_of_mem_negDefiniteForms hD
      (mem_negDefiniteForms_iff.mpr hneg₁)
    have him₂ := signedFormPoint_im_pos_of_mem_definiteForms hD hpos₂
    rw [hτ] at him₁; linarith
  · have h₁ := cmPosForm_signedFormPoint_of_mem_negDefiniteForms hD
      (mem_negDefiniteForms_iff.mpr hneg₁)
    have h₂ := cmPosForm_signedFormPoint_of_mem_negDefiniteForms hD
      (mem_negDefiniteForms_iff.mpr hneg₂)
    exact neg_inj.mp (by rw [← h₁, ← h₂]; congr 1)

private theorem formRoot_eq_of_poly {D : ℤ} {N : ℕ} (hD : D < 0)
    (Q : ↥(definiteForms D N)) {z : ℍ}
    (hroot : (Q.1.a : ℂ) * (z : ℂ) ^ 2 + (Q.1.b : ℂ) * (z : ℂ) + (Q.1.c : ℂ) = 0) :
    formRoot hD Q = z := by
  obtain ⟨-, hdisc, ha, -⟩ := mem_definiteForms_iff.mp Q.2
  have haC : (Q.1.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hdiscC : (Q.1.b : ℂ) ^ 2 - 4 * (Q.1.a : ℂ) * (Q.1.c : ℂ) = (D : ℂ) := by
    have hd : Q.1.b ^ 2 - 4 * Q.1.a * Q.1.c = D := by
      simpa [BinaryQuadraticForm.discrim_def, discrim] using hdisc
    exact_mod_cast hd
  have hsq : (2 * (Q.1.a : ℂ) * (z : ℂ) + (Q.1.b : ℂ)) ^ 2 - sqrtDiscr D ^ 2 = 0 := by
    rw [sq_sqrtDiscr hD, ← hdiscC]
    linear_combination 4 * (Q.1.a : ℂ) * hroot
  have hfac : (2 * (Q.1.a : ℂ) * (z : ℂ) + (Q.1.b : ℂ) - sqrtDiscr D) *
      (2 * (Q.1.a : ℂ) * (z : ℂ) + (Q.1.b : ℂ) + sqrtDiscr D) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with hplus | hminus
  · apply UpperHalfPlane.ext
    rw [coe_formRoot]
    have hlin : (z : ℂ) * (2 * (Q.1.a : ℂ)) = -(Q.1.b : ℂ) + sqrtDiscr D := by
      linear_combination hplus
    exact (eq_div_of_mul_eq (mul_ne_zero two_ne_zero haC) hlin).symm
  · exfalso
    have him : 2 * (Q.1.a : ℝ) * z.im + Real.sqrt (-D : ℝ) = 0 := by
      simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hminus
    have haR : (0 : ℝ) < Q.1.a := by exact_mod_cast ha
    have hpos : 0 < 2 * (Q.1.a : ℝ) * z.im := by positivity
    have hnn : 0 ≤ Real.sqrt (-D : ℝ) := Real.sqrt_nonneg _
    linarith

/-- Well-defined map `ρ : Q(D, N)± / ~_Γ → CM(D, Γ \ ℍ±)` for `Γ ≤ Γ₁(N)` (Lemma 3.3). -/
def signedFormQuotToCMQuot {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) :
    SignedFormClassQuot D N Γ → ↥(cmQuotSet D N Γ) :=
  signedFormClassLift Γ
    (fun Q ↦ ⟨halfPlaneMk Γ (signedFormPoint hD.lt_zero Q), (mem_cmQuotSet_iff).mpr
      ⟨signedFormPoint hD.lt_zero Q, signedFormPoint_mem_cmHalfPlane hD.lt_zero Q, rfl⟩⟩)
    fun Q₁ Q₂ ⟨γ, hγ, heq⟩ ↦ by
      apply Subtype.ext
      change halfPlaneMk Γ (signedFormPoint hD.lt_zero Q₁) =
        halfPlaneMk Γ (signedFormPoint hD.lt_zero Q₂)
      let Q₁' : ↥(signedDefiniteForms D N) :=
        ⟨formRightAct Q₁.1 γ,
          formRightAct_mem_signedDefiniteForms_of_mem_gamma1 hD.lt_zero Q₁.2 (hΓ hγ)⟩
      have hval : signedFormPoint hD.lt_zero Q₂ = signedFormPoint hD.lt_zero Q₁' :=
        signedFormPoint_val_eq hD.lt_zero heq
      have hact : signedFormPoint hD.lt_zero Q₁' = γ⁻¹ • signedFormPoint hD.lt_zero Q₁ :=
        signedFormPoint_formRightAct hD.lt_zero Q₁ (hΓ hγ)
      exact (halfPlaneMk_eq_iff Γ).mpr ⟨γ, hγ, by rw [hval, hact, smul_inv_smul]⟩

/-- Evaluation of `signedFormQuotToCMQuot` on a class `[Q]_Γ`. -/
@[simp]
theorem signedFormQuotToCMQuot_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) (Q : ↥(signedDefiniteForms D N)) :
    signedFormQuotToCMQuot hD hΓ (signedFormClassMk Γ Q) =
      ⟨halfPlaneMk Γ (signedFormPoint hD.lt_zero Q), (mem_cmQuotSet_iff).mpr
        ⟨signedFormPoint hD.lt_zero Q, signedFormPoint_mem_cmHalfPlane hD.lt_zero Q, rfl⟩⟩ := by
  rw [signedFormQuotToCMQuot, signedFormClassLift_mk]

/-- Underlying quotient point of `signedFormQuotToCMQuot hD hΓ [Q]_Γ` in `Γ \ ℍ±`. -/
theorem coe_signedFormQuotToCMQuot_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) (Q : ↥(signedDefiniteForms D N)) :
    (signedFormQuotToCMQuot hD hΓ (signedFormClassMk Γ Q) : HalfPlaneQuot Γ) =
      halfPlaneMk Γ (signedFormPoint hD.lt_zero Q) := by
  rw [signedFormQuotToCMQuot_mk]

/-- Injectivity of `ρ : Q(D, N)± / ~_Γ → CM(D, Γ \ ℍ±)` for `Γ ≤ Γ₁(N)` (Lemma 3.3). -/
theorem signedFormQuotToCMQuot_injective {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) :
    Function.Injective (signedFormQuotToCMQuot (D := D) (N := N) hD hΓ) := by
  intro x₁ x₂ h
  obtain ⟨Q₁, rfl⟩ := signedFormClassMk_surjective Γ x₁
  obtain ⟨Q₂, rfl⟩ := signedFormClassMk_surjective Γ x₂
  have hmk : halfPlaneMk Γ (signedFormPoint hD.lt_zero Q₁) =
      halfPlaneMk Γ (signedFormPoint hD.lt_zero Q₂) := by
    simpa [coe_signedFormQuotToCMQuot_mk] using congrArg Subtype.val h
  obtain ⟨γ, hγ, hsmul⟩ := (halfPlaneMk_eq_iff Γ).mp hmk
  let Q₁' : ↥(signedDefiniteForms D N) :=
    ⟨formRightAct Q₁.1 γ,
      formRightAct_mem_signedDefiniteForms_of_mem_gamma1 hD.lt_zero Q₁.2 (hΓ hγ)⟩
  have hpt : signedFormPoint hD.lt_zero Q₁' = signedFormPoint hD.lt_zero Q₂ := by
    rw [signedFormPoint_formRightAct hD.lt_zero Q₁ (hΓ hγ), ← hsmul, inv_smul_smul]
  have heq : Q₁'.1 = Q₂.1 := congrArg Subtype.val (signedFormPoint_injective hD.lt_zero hpt)
  exact (signedFormClassMk_eq_iff Γ).mpr ⟨γ, hγ, heq.symm⟩

/-- Surjectivity of `ρ : Q(D, N)± / ~_Γ → CM(D, Γ \ ℍ±)` for `Γ ≤ Γ₁(N)` (Lemma 3.3). -/
theorem signedFormQuotToCMQuot_surjective {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) :
    Function.Surjective (signedFormQuotToCMQuot (D := D) (N := N) hD hΓ) := by
  rintro ⟨x, hx⟩
  obtain ⟨τ, hτmem, rfl⟩ := (mem_cmQuotSet_iff).mp hx
  obtain ⟨hτ, hdisc, hcop⟩ := (mem_cmHalfPlane_iff).mp hτmem
  obtain ⟨ha, -, hroot⟩ := cmPosForm_spec τ hτ
  have hQ₀ : cmPosForm τ hτ ∈ definiteForms D N := by
    refine mem_definiteForms_iff.mpr ⟨cmPosForm_isPrimitive τ hτ, ?_, ha, hcop⟩
    rw [← cmDiscr_eq_posForm_discrim τ hτ, hdisc]
  rcases lt_or_gt_of_ne τ.2 with hneg | hpos
  · have hnegQ' : -(-cmPosForm τ hτ) ∈ definiteForms D N := by rw [neg_neg]; exact hQ₀
    have hnegQ : -cmPosForm τ hτ ∈ negDefiniteForms D N := mem_negDefiniteForms_iff.mpr hnegQ'
    let Q : ↥(signedDefiniteForms D N) :=
      ⟨-cmPosForm τ hτ, mem_signedDefiniteForms_iff.mpr (Or.inr hnegQ')⟩
    refine ⟨signedFormClassMk Γ Q, Subtype.ext ?_⟩
    rw [coe_signedFormQuotToCMQuot_mk, signedFormPoint_of_mem_negDefiniteForms hD.lt_zero hnegQ]
    let z : ℍ := ⟨conj τ.1, by simp [hneg]⟩
    have hzroot : ((cmPosForm τ hτ).a : ℂ) * (z : ℂ) ^ 2 +
        ((cmPosForm τ hτ).b : ℂ) * (z : ℂ) + ((cmPosForm τ hτ).c : ℂ) = 0 := by
      simpa [z] using congrArg star hroot
    have hfr : formRoot hD.lt_zero ⟨-Q.1, mem_negDefiniteForms_iff.mp hnegQ⟩ = z := by
      rw [← formRoot_eq_of_poly hD.lt_zero ⟨cmPosForm τ hτ, hQ₀⟩ hzroot]
      apply UpperHalfPlane.ext
      simp only [coe_formRoot, Q, neg_neg]
    rw [hfr]
    congr 1
    apply Subtype.ext
    simp [z, coe_conjHalfPlane, coe_ofUpper]
  · let Q : ↥(signedDefiniteForms D N) :=
      ⟨cmPosForm τ hτ, mem_signedDefiniteForms_iff.mpr (Or.inl hQ₀)⟩
    refine ⟨signedFormClassMk Γ Q, Subtype.ext ?_⟩
    rw [coe_signedFormQuotToCMQuot_mk, signedFormPoint_of_mem_definiteForms hD.lt_zero hQ₀]
    let z : ℍ := ⟨τ.1, hpos⟩
    have hfr : formRoot hD.lt_zero ⟨Q.1, hQ₀⟩ = z :=
      formRoot_eq_of_poly hD.lt_zero ⟨Q.1, hQ₀⟩ hroot
    rw [hfr]
    congr 1
    exact Subtype.ext (coe_ofUpper z)

/-- Bijectivity of `ρ : Q(D, N)± / ~_Γ → CM(D, Γ \ ℍ±)` for `Γ ≤ Γ₁(N)` (Lemma 3.3). -/
theorem signedFormQuotToCMQuot_bijective {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) :
    Function.Bijective (signedFormQuotToCMQuot (D := D) (N := N) hD hΓ) :=
  ⟨signedFormQuotToCMQuot_injective hD hΓ, signedFormQuotToCMQuot_surjective hD hΓ⟩

/-- Lemma 3.3: explicit equivalence
`Q(D, N)± / ~_Γ ≃ CM(D, Γ \ ℍ±)` for `Γ ≤ Γ₁(N)`. -/
def signedFormQuotEquivCMQuot {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) :
    SignedFormClassQuot D N Γ ≃ ↥(cmQuotSet D N Γ) :=
  Equiv.ofBijective (signedFormQuotToCMQuot hD hΓ) (signedFormQuotToCMQuot_bijective hD hΓ)

/-- Underlying function of `signedFormQuotEquivCMQuot` is `signedFormQuotToCMQuot`. -/
theorem signedFormQuotEquivCMQuot_apply {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) (x : SignedFormClassQuot D N Γ) :
    signedFormQuotEquivCMQuot hD hΓ x = signedFormQuotToCMQuot hD hΓ x := (rfl)

/-- Action of `signedFormQuotEquivCMQuot` on a class `[Q]_Γ`. -/
@[simp]
theorem signedFormQuotEquivCMQuot_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) (Q : ↥(signedDefiniteForms D N)) :
    signedFormQuotEquivCMQuot hD hΓ (signedFormClassMk Γ Q) =
      ⟨halfPlaneMk Γ (signedFormPoint hD.lt_zero Q), (mem_cmQuotSet_iff).mpr
        ⟨signedFormPoint hD.lt_zero Q, signedFormPoint_mem_cmHalfPlane hD.lt_zero Q, rfl⟩⟩ :=
  signedFormQuotToCMQuot_mk hD hΓ Q

/-- Underlying quotient point of `signedFormQuotEquivCMQuot hD hΓ [Q]_Γ` in `Γ \ ℍ±`. -/
theorem coe_signedFormQuotEquivCMQuot_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) (Q : ↥(signedDefiniteForms D N)) :
    (signedFormQuotEquivCMQuot hD hΓ (signedFormClassMk Γ Q) : HalfPlaneQuot Γ) =
      halfPlaneMk Γ (signedFormPoint hD.lt_zero Q) :=
  coe_signedFormQuotToCMQuot_mk hD hΓ Q

/-- Inverse of `signedFormQuotEquivCMQuot` on the image of `signedFormPoint`. -/
@[simp]
theorem signedFormQuotEquivCMQuot_symm_mk_signedFormPoint {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Γ ≤ Gamma1 N) (Q : ↥(signedDefiniteForms D N)) :
    (signedFormQuotEquivCMQuot hD hΓ).symm
        ⟨halfPlaneMk Γ (signedFormPoint hD.lt_zero Q), (mem_cmQuotSet_iff).mpr
          ⟨signedFormPoint hD.lt_zero Q, signedFormPoint_mem_cmHalfPlane hD.lt_zero Q, rfl⟩⟩ =
      signedFormClassMk Γ Q := by
  rw [← signedFormQuotEquivCMQuot_mk hD hΓ Q]
  exact (signedFormQuotEquivCMQuot hD hΓ).left_inv (signedFormClassMk Γ Q)

/-- Specialization of Lemma 3.3 to `Γ = Γ₁(N)`. -/
def signedFormY1EquivCMY1 {D : ℤ} {N : ℕ} (hD : IsNegDiscr D) :
    SignedFormClassQuot D N (Gamma1 N) ≃ ↥(cmShimuraY1PM D N) :=
  signedFormQuotEquivCMQuot hD (le_refl (Gamma1 N))

/-- Action of `signedFormY1EquivCMY1` on `[Q]_{Γ₁(N)}`. -/
@[simp]
theorem signedFormY1EquivCMY1_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    (Q : ↥(signedDefiniteForms D N)) :
    signedFormY1EquivCMY1 hD (signedFormClassMk (Gamma1 N) Q) =
      ⟨halfPlaneMk (Gamma1 N) (signedFormPoint hD.lt_zero Q), (mem_cmQuotSet_iff).mpr
        ⟨signedFormPoint hD.lt_zero Q, signedFormPoint_mem_cmHalfPlane hD.lt_zero Q, rfl⟩⟩ :=
  signedFormQuotEquivCMQuot_mk hD (le_refl (Gamma1 N)) Q

/-- Underlying quotient point of `signedFormY1EquivCMY1 hD [Q]_{Γ₁(N)}` in `Y₁(N)±`. -/
theorem coe_signedFormY1EquivCMY1_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    (Q : ↥(signedDefiniteForms D N)) :
    (signedFormY1EquivCMY1 hD (signedFormClassMk (Gamma1 N) Q) : ShimuraCurveY1PM N) =
      halfPlaneMk (Gamma1 N) (signedFormPoint hD.lt_zero Q) :=
  coe_signedFormQuotEquivCMQuot_mk hD (le_refl (Gamma1 N)) Q

/-- Specialization of Lemma 3.3 to `Γ = Γ(N)`. -/
def signedFormYEquivCMY {D : ℤ} {N : ℕ} (hD : IsNegDiscr D) :
    SignedFormClassQuot D N (Gamma N) ≃ ↥(cmShimuraYPM D N) :=
  signedFormQuotEquivCMQuot hD (gamma_le_gamma1 N)

/-- Action of `signedFormYEquivCMY` on `[Q]_{Γ(N)}`. -/
@[simp]
theorem signedFormYEquivCMY_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    (Q : ↥(signedDefiniteForms D N)) :
    signedFormYEquivCMY hD (signedFormClassMk (Gamma N) Q) =
      ⟨halfPlaneMk (Gamma N) (signedFormPoint hD.lt_zero Q), (mem_cmQuotSet_iff).mpr
        ⟨signedFormPoint hD.lt_zero Q, signedFormPoint_mem_cmHalfPlane hD.lt_zero Q, rfl⟩⟩ :=
  signedFormQuotEquivCMQuot_mk hD (gamma_le_gamma1 N) Q

/-- Underlying quotient point of `signedFormYEquivCMY hD [Q]_{Γ(N)}` in `Y(N)±`. -/
theorem coe_signedFormYEquivCMY_mk {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    (Q : ↥(signedDefiniteForms D N)) :
    (signedFormYEquivCMY hD (signedFormClassMk (Gamma N) Q) : ShimuraCurveYPM N) =
      halfPlaneMk (Gamma N) (signedFormPoint hD.lt_zero Q) :=
  coe_signedFormQuotEquivCMQuot_mk hD (gamma_le_gamma1 N) Q

/-! ### Covers of `cmQuotSet` and Naturality of `ρ` -/

/-- Induced covering map `CM(D, Γ_M \ ℍ±) → CM(D, Γ_N \ ℍ±)` for `N ∣ M` and `Γ_M ≤ Γ_N`. -/
def coverCMQuot {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN) (x : ↥(cmQuotSet D M ΓM)) : ↥(cmQuotSet D N ΓN) :=
  ⟨halfPlaneQuotMap hΓ x.1, by
    obtain ⟨τ, hτ, heq⟩ := (mem_cmQuotSet_iff).mp x.2
    exact (mem_cmQuotSet_iff).mpr
      ⟨τ, cmHalfPlane_anti_of_dvd hNM hτ, by rw [← heq, halfPlaneQuotMap_mk]⟩⟩

/-- Coercion of `coverCMQuot` to the ambient quotient `Γ_N \ ℍ±`. -/
@[simp]
theorem coe_coverCMQuot {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN) (x : ↥(cmQuotSet D M ΓM)) :
    (coverCMQuot hNM hΓ x : HalfPlaneQuot ΓN) = halfPlaneQuotMap hΓ x.1 := (rfl)

/-- Reflexivity of `coverCMQuot`. -/
@[simp]
theorem coverCMQuot_refl {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hNN : N ∣ N) (hΓ : Γ ≤ Γ) (x : ↥(cmQuotSet D N Γ)) :
    coverCMQuot hNN hΓ x = x :=
  Subtype.ext (halfPlaneQuotMap_id hΓ x.1)

/-- Composition law for `coverCMQuot`. -/
@[simp]
theorem coverCMQuot_comp {D : ℤ} {N M K : ℕ} {ΓK ΓM ΓN : Subgroup SL(2, ℤ)}
    (hNM : N ∣ M) (hMK : M ∣ K) (hΓ₁ : ΓK ≤ ΓM) (hΓ₂ : ΓM ≤ ΓN)
    (x : ↥(cmQuotSet D K ΓK)) :
    coverCMQuot hNM hΓ₂ (coverCMQuot hMK hΓ₁ x) =
      coverCMQuot (hNM.trans hMK) (hΓ₁.trans hΓ₂) x :=
  Subtype.ext (halfPlaneQuotMap_comp hΓ₁ hΓ₂ x.1)

/-- Transition map `CM(D, Y₁(m)±) → CM(D, Y₁(n)±)` for `n ≤ m` in `DivPoset`. -/
def coverCMY1PM {D : ℤ} {n m : DivPoset} (h : n ≤ m) :
    ↥(cmShimuraY1PM D m.val) → ↥(cmShimuraY1PM D n.val) :=
  coverCMQuot h (gamma1_anti_of_dvd h)

/-- Coercion of `coverCMY1PM` to `ShimuraCurveY1PM n.val`. -/
@[simp]
theorem coe_coverCMY1PM {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (x : ↥(cmShimuraY1PM D m.val)) :
    (coverCMY1PM h x : ShimuraCurveY1PM n.val) = coverShimuraY1PM h x.1 := by
  rw [coverCMY1PM, coe_coverCMQuot, coverShimuraY1PM_def]

/-- Reflexivity of `coverCMY1PM`. -/
@[simp]
theorem coverCMY1PM_refl {D : ℤ} {n : DivPoset} (h : n ≤ n)
    (x : ↥(cmShimuraY1PM D n.val)) : coverCMY1PM h x = x :=
  coverCMQuot_refl h (gamma1_anti_of_dvd h) x

/-- Composition law for `coverCMY1PM`. -/
@[simp]
theorem coverCMY1PM_comp {D : ℤ} {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : ↥(cmShimuraY1PM D k.val)) :
    coverCMY1PM h₁ (coverCMY1PM h₂ x) = coverCMY1PM (h₁.trans h₂) x :=
  coverCMQuot_comp h₁ h₂ (gamma1_anti_of_dvd h₂) (gamma1_anti_of_dvd h₁) x

/-- Transition map `CM(D, Y(m)±) → CM(D, Y(n)±)` for `n ≤ m` in `DivPoset`. -/
def coverCMYPM {D : ℤ} {n m : DivPoset} (h : n ≤ m) :
    ↥(cmShimuraYPM D m.val) → ↥(cmShimuraYPM D n.val) :=
  coverCMQuot h (gamma_anti_of_dvd h)

/-- Coercion of `coverCMYPM` to `ShimuraCurveYPM n.val`. -/
@[simp]
theorem coe_coverCMYPM {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (x : ↥(cmShimuraYPM D m.val)) :
    (coverCMYPM h x : ShimuraCurveYPM n.val) = coverShimuraYPM h x.1 := by
  rw [coverCMYPM, coe_coverCMQuot, coverShimuraYPM_def]

/-- Reflexivity of `coverCMYPM`. -/
@[simp]
theorem coverCMYPM_refl {D : ℤ} {n : DivPoset} (h : n ≤ n)
    (x : ↥(cmShimuraYPM D n.val)) : coverCMYPM h x = x :=
  coverCMQuot_refl h (gamma_anti_of_dvd h) x

/-- Composition law for `coverCMYPM`. -/
@[simp]
theorem coverCMYPM_comp {D : ℤ} {n m k : DivPoset} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : ↥(cmShimuraYPM D k.val)) :
    coverCMYPM h₁ (coverCMYPM h₂ x) = coverCMYPM (h₁.trans h₂) x :=
  coverCMQuot_comp h₁ h₂ (gamma_anti_of_dvd h₂) (gamma_anti_of_dvd h₁) x

/-- Induced forgetful map `CM(D, Y(N)±) → CM(D, Y₁(N)±)`. -/
def forgetCMYPM {D : ℤ} {N : ℕ} :
    ↥(cmShimuraYPM D N) → ↥(cmShimuraY1PM D N) :=
  coverCMQuot (dvd_refl N) (gamma_le_gamma1 N)

/-- Coercion of `forgetCMYPM` to `ShimuraCurveY1PM N`. -/
@[simp]
theorem coe_forgetCMYPM {D : ℤ} {N : ℕ} (x : ↥(cmShimuraYPM D N)) :
    (forgetCMYPM x : ShimuraCurveY1PM N) = forgetShimuraPM N x.1 := by
  rw [forgetCMYPM, coe_coverCMQuot, forgetShimuraPM_def]

/-- Compatibility of `forgetCMYPM` with covering maps over `DivPoset`. -/
theorem forgetCMYPM_cover {D : ℤ} {n m : DivPoset} (h : n ≤ m)
    (x : ↥(cmShimuraYPM D m.val)) :
    coverCMY1PM h (forgetCMYPM x) = forgetCMYPM (coverCMYPM h x) := by
  apply Subtype.ext
  simp only [coe_coverCMY1PM, coe_forgetCMYPM, coe_coverCMYPM]
  exact forgetShimuraPM_cover h x.1

/-- Naturality of `signedFormQuotToCMQuot` with respect to level and subgroup transitions. -/
theorem coverCMQuot_signedFormQuotToCMQuot {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hD : IsNegDiscr D) (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN)
    (hΓM : ΓM ≤ Gamma1 M) (hΓN : ΓN ≤ Gamma1 N) (x : SignedFormClassQuot D M ΓM) :
    coverCMQuot hNM hΓ (signedFormQuotToCMQuot hD hΓM x) =
      signedFormQuotToCMQuot hD hΓN (signedFormClassLevelMap hNM hΓ x) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective ΓM x
  apply Subtype.ext
  simp only [coe_coverCMQuot, coe_signedFormQuotToCMQuot_mk, halfPlaneQuotMap_mk,
    signedFormClassLevelMap_mk]
  congr 1
  exact signedFormPoint_val_eq hD.lt_zero rfl

/-- Naturality of `signedFormQuotEquivCMQuot` with respect to level and subgroup transitions. -/
theorem coverCMQuot_signedFormQuotEquivCMQuot {D : ℤ} {N M : ℕ} {ΓM ΓN : Subgroup SL(2, ℤ)}
    (hD : IsNegDiscr D) (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN)
    (hΓM : ΓM ≤ Gamma1 M) (hΓN : ΓN ≤ Gamma1 N) (x : SignedFormClassQuot D M ΓM) :
    coverCMQuot hNM hΓ (signedFormQuotEquivCMQuot hD hΓM x) =
      signedFormQuotEquivCMQuot hD hΓN (signedFormClassLevelMap hNM hΓ x) :=
  coverCMQuot_signedFormQuotToCMQuot hD hNM hΓ hΓM hΓN x

/-- Naturality of `signedFormY1EquivCMY1` with `coverCMY1PM` over `DivPoset`. -/
theorem coverCMY1PM_signedFormY1EquivCMY1 {D : ℤ} (hD : IsNegDiscr D) {n m : DivPoset}
    (h : n ≤ m) (x : SignedFormClassQuot D m.val (Gamma1 m.val)) :
    coverCMY1PM h (signedFormY1EquivCMY1 hD x) =
      signedFormY1EquivCMY1 hD (signedFormClassY1LevelMap h x) :=
  coverCMQuot_signedFormQuotEquivCMQuot hD h (gamma1_anti_of_dvd h)
    (le_refl (Gamma1 m.val)) (le_refl (Gamma1 n.val)) x

/-- Naturality of `signedFormYEquivCMY` with `coverCMYPM` over `DivPoset`. -/
theorem coverCMYPM_signedFormYEquivCMY {D : ℤ} (hD : IsNegDiscr D) {n m : DivPoset}
    (h : n ≤ m) (x : SignedFormClassQuot D m.val (Gamma m.val)) :
    coverCMYPM h (signedFormYEquivCMY hD x) =
      signedFormYEquivCMY hD (signedFormClassYLevelMap h x) :=
  coverCMQuot_signedFormQuotEquivCMQuot hD h (gamma_anti_of_dvd h)
    (gamma_le_gamma1 m.val) (gamma_le_gamma1 n.val) x

/-- Naturality of `signedFormYEquivCMY` and `signedFormY1EquivCMY1` with `forgetCMYPM`. -/
theorem forgetCMYPM_signedFormYEquivCMY {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    (x : SignedFormClassQuot D N (Gamma N)) :
    forgetCMYPM (signedFormYEquivCMY hD x) =
      signedFormY1EquivCMY1 hD (signedFormClassForgetMap D N x) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (Gamma N) x
  apply Subtype.ext
  simp [coe_forgetCMYPM]

/-- Naturality of the inverse equivalence `signedFormQuotEquivCMQuot.symm` under `coverCMQuot`. -/
theorem signedFormQuotEquivCMQuot_symm_coverCMQuot {D : ℤ} {N M : ℕ}
    {ΓM ΓN : Subgroup SL(2, ℤ)} (hD : IsNegDiscr D) (hNM : N ∣ M) (hΓ : ΓM ≤ ΓN)
    (hΓM : ΓM ≤ Gamma1 M) (hΓN : ΓN ≤ Gamma1 N) (y : ↥(cmQuotSet D M ΓM)) :
    signedFormClassLevelMap hNM hΓ ((signedFormQuotEquivCMQuot hD hΓM).symm y) =
      (signedFormQuotEquivCMQuot hD hΓN).symm (coverCMQuot hNM hΓ y) := by
  apply (signedFormQuotEquivCMQuot hD hΓN).injective
  rw [(signedFormQuotEquivCMQuot hD hΓN).apply_symm_apply,
    ← coverCMQuot_signedFormQuotEquivCMQuot hD hNM hΓ hΓM hΓN,
    (signedFormQuotEquivCMQuot hD hΓM).apply_symm_apply]

/-- Naturality of `signedFormY1EquivCMY1.symm` with `coverCMY1PM` over `DivPoset`. -/
theorem signedFormY1EquivCMY1_symm_coverCMY1PM {D : ℤ} (hD : IsNegDiscr D) {n m : DivPoset}
    (h : n ≤ m) (y : ↥(cmShimuraY1PM D m.val)) :
    signedFormClassY1LevelMap h ((signedFormY1EquivCMY1 hD).symm y) =
      (signedFormY1EquivCMY1 hD).symm (coverCMY1PM h y) :=
  signedFormQuotEquivCMQuot_symm_coverCMQuot hD h (gamma1_anti_of_dvd h)
    (le_refl (Gamma1 m.val)) (le_refl (Gamma1 n.val)) y

/-- Naturality of `signedFormYEquivCMY.symm` with `coverCMYPM` over `DivPoset`. -/
theorem signedFormYEquivCMY_symm_coverCMYPM {D : ℤ} (hD : IsNegDiscr D) {n m : DivPoset}
    (h : n ≤ m) (y : ↥(cmShimuraYPM D m.val)) :
    signedFormClassYLevelMap h ((signedFormYEquivCMY hD).symm y) =
      (signedFormYEquivCMY hD).symm (coverCMYPM h y) :=
  signedFormQuotEquivCMQuot_symm_coverCMQuot hD h (gamma_anti_of_dvd h)
    (gamma_le_gamma1 m.val) (gamma_le_gamma1 n.val) y

/-- Naturality of the inverse equivalences with `forgetCMYPM`. -/
theorem signedFormY1EquivCMY1_symm_forgetCMYPM {D : ℤ} {N : ℕ} (hD : IsNegDiscr D)
    (y : ↥(cmShimuraYPM D N)) :
    signedFormClassForgetMap D N ((signedFormYEquivCMY hD).symm y) =
      (signedFormY1EquivCMY1 hD).symm (forgetCMYPM y) := by
  apply (signedFormY1EquivCMY1 hD).injective
  rw [(signedFormY1EquivCMY1 hD).apply_symm_apply, ← forgetCMYPM_signedFormYEquivCMY hD,
    (signedFormYEquivCMY hD).apply_symm_apply]

/-! ### CM Discriminant Partition Helpers (Corollary 4.3) and Non-Vacuity -/

/-- A point `x ∈ Γ \ ℍ±` belonging to both `cmQuotSet D₁ N₁ Γ` and `cmQuotSet D₂ N₂ Γ` forces
`D₁ = D₂`, proved via `quotCMDiscr`. -/
theorem eq_of_mem_cmQuotSet {D₁ D₂ : ℤ} {N₁ N₂ : ℕ} {Γ : Subgroup SL(2, ℤ)}
    {x : HalfPlaneQuot Γ} (h₁ : x ∈ cmQuotSet D₁ N₁ Γ) (h₂ : x ∈ cmQuotSet D₂ N₂ Γ) :
    D₁ = D₂ := by
  obtain ⟨τ₁, hτ₁, hmk₁⟩ := (mem_cmQuotSet_iff).mp h₁
  obtain ⟨hcm₁, hD₁, -⟩ := (mem_cmHalfPlane_iff).mp hτ₁
  obtain ⟨τ₂, hτ₂, hmk₂⟩ := (mem_cmQuotSet_iff).mp h₂
  obtain ⟨hcm₂, hD₂, -⟩ := (mem_cmHalfPlane_iff).mp hτ₂
  have hx : x ∈ halfPlaneMk Γ '' {τ | IsCMPoint τ} := ⟨τ₁, hcm₁, hmk₁⟩
  have e₁ : quotCMDiscr x hx = cmDiscr τ₁ hcm₁ := by cases hmk₁; exact quotCMDiscr_mk hcm₁ hx
  have e₂ : quotCMDiscr x hx = cmDiscr τ₂ hcm₂ := by cases hmk₂; exact quotCMDiscr_mk hcm₂ hx
  rw [← hD₁, ← hD₂, ← e₁, ← e₂]

/-- CM loci of distinct discriminants `D₁ ≠ D₂` inside `Γ \ ℍ±` are disjoint. -/
theorem disjoint_cmQuotSet {D₁ D₂ : ℤ} {N₁ N₂ : ℕ} {Γ : Subgroup SL(2, ℤ)} (hne : D₁ ≠ D₂) :
    Disjoint (cmQuotSet D₁ N₁ Γ) (cmQuotSet D₂ N₂ Γ) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_cmQuotSet h₁ h₂)

/-- `ℍ(D, N)±` is empty unless `IsNegDiscr D`. -/
theorem cmHalfPlane_eq_empty_of_not_isNegDiscr {D : ℤ} {N : ℕ} (hD : ¬ IsNegDiscr D) :
    cmHalfPlane D N = ∅ := by
  ext τ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hτ
  obtain ⟨hcm, hdisc, -⟩ := (mem_cmHalfPlane_iff).mp hτ
  exact hD (hdisc ▸ cmDiscr_isNegDiscr τ hcm)

/-- `CM(D, Γ \ ℍ±)` is empty unless `IsNegDiscr D`. -/
theorem cmQuotSet_eq_empty_of_not_isNegDiscr {D : ℤ} {N : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hD : ¬ IsNegDiscr D) : cmQuotSet D N Γ = ∅ := by
  ext x
  simp only [mem_cmQuotSet_iff, cmHalfPlane_eq_empty_of_not_isNegDiscr hD,
    Set.mem_empty_iff_false, false_and, exists_false]

private theorem isPrimitiveMod_iff_exists_cmHalfPlane (τ : UpperLowerHalfPlane) (N : ℕ) :
    IsPrimitiveMod τ N ↔ ∃ D : {D : ℤ // IsNegDiscr D}, τ ∈ cmHalfPlane D.1 N := by
  constructor
  · intro h
    obtain ⟨a, b, c, ha, hgcd, hroot, hcop⟩ := (isPrimitiveMod_iff_exists_poly τ N).mp h
    have hpos_ex : ∃ a' b' c' : ℤ, 0 < a' ∧ Int.gcd a' (Int.gcd b' c') = 1 ∧
        (a' : ℂ) * τ.1 ^ 2 + (b' : ℂ) * τ.1 + (c' : ℂ) = 0 ∧ Int.gcd a' N = 1 := by
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · refine ⟨-a, -b, -c, by omega, ?_, by push_cast; linear_combination -hroot, ?_⟩
        · simpa [Int.gcd_neg] using hgcd
        · simpa [Int.gcd_neg] using hcop
      · exact ⟨a, b, c, hpos, hgcd, hroot, hcop⟩
    obtain ⟨a', b', c', ha', hgcd', hroot', hcop'⟩ := hpos_ex
    have hcm : IsCMPoint τ := (isCMPoint_iff_pos_lead τ).mpr ⟨a', b', c', ha', hgcd', hroot'⟩
    obtain ⟨ha₀, hgcd₀, hroot₀⟩ := cmPosForm_spec τ hcm
    obtain ⟨hea, -, -⟩ := cm_quad_coeff_unique ha₀ hgcd₀ hroot₀ ha' hgcd' hroot'
    refine ⟨⟨cmDiscr τ hcm, cmDiscr_isNegDiscr τ hcm⟩, mem_cmHalfPlane_iff.mpr ⟨hcm, rfl, ?_⟩⟩
    simpa [hea] using hcop'
  · rintro ⟨D, hτ⟩
    obtain ⟨hcm, -, hcop⟩ := (mem_cmHalfPlane_iff).mp hτ
    obtain ⟨ha, hgcd, hroot⟩ := cmPosForm_spec τ hcm
    exact (isPrimitiveMod_iff_exists_poly τ N).mpr
      ⟨(cmPosForm τ hcm).a, (cmPosForm τ hcm).b, (cmPosForm τ hcm).c, ha.ne', hgcd, hroot, hcop⟩

/-- Levelwise discriminant partition of `allCMShimuraY1PM N` across negative discriminants
(Corollary 4.3). -/
theorem allCMShimuraY1PM_eq_iUnion (N : ℕ) :
    allCMShimuraY1PM N = ⋃ D : {D : ℤ // IsNegDiscr D}, cmShimuraY1PM D.1 N := by
  ext x
  simp only [mem_allCMShimuraY1PM_iff, Set.mem_iUnion, mem_cmQuotSet_iff]
  constructor
  · rintro ⟨τ, hprim, rfl⟩
    obtain ⟨D, hτ⟩ := (isPrimitiveMod_iff_exists_cmHalfPlane τ N).mp hprim
    exact ⟨D, τ, hτ, rfl⟩
  · rintro ⟨D, τ, hτ, rfl⟩
    exact ⟨τ, (isPrimitiveMod_iff_exists_cmHalfPlane τ N).mpr ⟨D, hτ⟩, rfl⟩

/-- Levelwise discriminant partition of `allCMShimuraYPM N` across negative discriminants
(Corollary 4.3). -/
theorem allCMShimuraYPM_eq_iUnion (N : ℕ) :
    allCMShimuraYPM N = ⋃ D : {D : ℤ // IsNegDiscr D}, cmShimuraYPM D.1 N := by
  ext x
  simp only [mem_allCMShimuraYPM_iff, Set.mem_iUnion, mem_cmQuotSet_iff]
  constructor
  · rintro ⟨τ, hprim, rfl⟩
    obtain ⟨D, hτ⟩ := (isPrimitiveMod_iff_exists_cmHalfPlane τ N).mp hprim
    exact ⟨D, τ, hτ, rfl⟩
  · rintro ⟨D, τ, hτ, rfl⟩
    exact ⟨τ, (isPrimitiveMod_iff_exists_cmHalfPlane τ N).mpr ⟨D, hτ⟩, rfl⟩

/-- Distinct discriminants give disjoint inverse-limit CM loci inside `H̃₁±`. -/
theorem disjoint_cmTildeH1PM {D₁ D₂ : ℤ} (hne : D₁ ≠ D₂) :
    Disjoint (cmTildeH1PM D₁) (cmTildeH1PM D₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (eq_of_mem_cmQuotSet ((mem_cmTildeH1PM_iff).mp h₁ ⊥) ((mem_cmTildeH1PM_iff).mp h₂ ⊥))

/-- Distinct discriminants give disjoint inverse-limit CM loci inside `H̃±`. -/
theorem disjoint_cmTildeHPM {D₁ D₂ : ℤ} (hne : D₁ ≠ D₂) :
    Disjoint (cmTildeHPM D₁) (cmTildeHPM D₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (eq_of_mem_cmQuotSet ((mem_cmTildeHPM_iff).mp h₁ ⊥) ((mem_cmTildeHPM_iff).mp h₂ ⊥))

/-- Inverse-limit discriminant partition `CM₁± = ⋃_D CM(D, H̃₁±)` (Corollary 4.3). -/
theorem cm1PM_eq_iUnion :
    cm1PM = ⋃ D : {D : ℤ // IsNegDiscr D}, cmTildeH1PM D.1 := by
  ext x
  simp only [mem_cm1PM_iff, Set.mem_iUnion, mem_cmTildeH1PM_iff]
  constructor
  · intro hx
    have hbot : x.coord ⊥ ∈ allCMShimuraY1PM (⊥ : DivPoset).val := hx ⊥
    rw [allCMShimuraY1PM_eq_iUnion] at hbot
    obtain ⟨D, hDbot⟩ := Set.mem_iUnion.mp hbot
    refine ⟨D, fun N ↦ ?_⟩
    have hN : x.coord N ∈ allCMShimuraY1PM N.val := hx N
    rw [allCMShimuraY1PM_eq_iUnion] at hN
    obtain ⟨DN, hDN⟩ := Set.mem_iUnion.mp hN
    have hle : (⊥ : DivPoset) ≤ N := bot_le
    let hcover := coverCMY1PM hle ⟨x.coord N, hDN⟩
    have hcompat : (hcover : ShimuraCurveY1PM (⊥ : DivPoset).val) = x.coord ⊥ := by
      simpa [hcover, coe_coverCMY1PM] using x.compat hle
    have hcov_mem : x.coord ⊥ ∈ cmShimuraY1PM DN.1 (⊥ : DivPoset).val := hcompat ▸ hcover.2
    have hDeq : DN.1 = D.1 := eq_of_mem_cmQuotSet hcov_mem hDbot
    rwa [← hDeq]
  · rintro ⟨D, hx⟩ N
    rw [allCMShimuraY1PM_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨D, hx N⟩

/-- Inverse-limit discriminant partition `CM± = ⋃_D CM(D, H̃±)` (Corollary 4.3). -/
theorem cmPM_eq_iUnion :
    cmPM = ⋃ D : {D : ℤ // IsNegDiscr D}, cmTildeHPM D.1 := by
  ext x
  simp only [mem_cmPM_iff, Set.mem_iUnion, mem_cmTildeHPM_iff]
  constructor
  · intro hx
    have hbot : x.coord ⊥ ∈ allCMShimuraYPM (⊥ : DivPoset).val := hx ⊥
    rw [allCMShimuraYPM_eq_iUnion] at hbot
    obtain ⟨D, hDbot⟩ := Set.mem_iUnion.mp hbot
    refine ⟨D, fun N ↦ ?_⟩
    have hN : x.coord N ∈ allCMShimuraYPM N.val := hx N
    rw [allCMShimuraYPM_eq_iUnion] at hN
    obtain ⟨DN, hDN⟩ := Set.mem_iUnion.mp hN
    have hle : (⊥ : DivPoset) ≤ N := bot_le
    let hcover := coverCMYPM hle ⟨x.coord N, hDN⟩
    have hcompat : (hcover : ShimuraCurveYPM (⊥ : DivPoset).val) = x.coord ⊥ := by
      simpa [hcover, coe_coverCMYPM] using x.compat hle
    have hcov_mem : x.coord ⊥ ∈ cmShimuraYPM DN.1 (⊥ : DivPoset).val := hcompat ▸ hcover.2
    have hDeq : DN.1 = D.1 := eq_of_mem_cmQuotSet hcov_mem hDbot
    rwa [← hDeq]
  · rintro ⟨D, hx⟩ N
    rw [allCMShimuraYPM_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨D, hx N⟩

/-- Intended-domain non-vacuity witness for `D = -7`, `N = 3`: `Q₀ = ⟨2, 1, 1⟩ ∈ Q(-7, 3)`
induces via `signedFormQuotEquivCMQuot` distinct upper and lower half-plane CM points in
`CM(-7, Y(3)±)`. -/
theorem cmShimuraYPM_negSeven_three_witness :
    let Q₀ : BinaryQuadraticForm ℤ := ⟨2, 1, 1⟩
    ∃ (h7 : IsNegDiscr (-7)) (hQ₀ : Q₀ ∈ definiteForms (-7) 3),
      (signedFormQuotEquivCMQuot h7 (gamma_le_gamma1 3)
        (signedFormClassMk (Gamma 3) ⟨Q₀, mem_signedDefiniteForms_iff.mpr (Or.inl hQ₀)⟩) :
          ShimuraCurveYPM 3) =
        halfPlaneMk (Gamma 3) (ofUpper (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩)) ∧
      (signedFormQuotEquivCMQuot h7 (gamma_le_gamma1 3)
        (signedFormClassMk (Gamma 3)
          ⟨-Q₀, mem_signedDefiniteForms_iff.mpr (Or.inr (by simpa using hQ₀))⟩) :
          ShimuraCurveYPM 3) =
        halfPlaneMk (Gamma 3) (conjHalfPlane (ofUpper (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩))) ∧
      signedFormQuotEquivCMQuot h7 (gamma_le_gamma1 3)
          (signedFormClassMk (Gamma 3) ⟨Q₀, mem_signedDefiniteForms_iff.mpr (Or.inl hQ₀)⟩) ≠
        signedFormQuotEquivCMQuot h7 (gamma_le_gamma1 3)
          (signedFormClassMk (Gamma 3)
            ⟨-Q₀, mem_signedDefiniteForms_iff.mpr (Or.inr (by simpa using hQ₀))⟩) := by
  intro Q₀
  have h7 : IsNegDiscr (-7) := (isNegDiscr_iff).mpr ⟨by omega, Or.inr (by decide)⟩
  have hprim : Q₀.IsPrimitive := by
    rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def]
    decide
  have hdisc : Q₀.discrim = -7 := by
    rw [BinaryQuadraticForm.discrim_def, discrim]
    decide
  have hQ₀ : Q₀ ∈ definiteForms (-7) 3 :=
    mem_definiteForms_iff.mpr ⟨hprim, hdisc, by decide, by decide⟩
  have hnegQ₀ : -Q₀ ∈ negDefiniteForms (-7) 3 := by
    rw [mem_negDefiniteForms_iff, neg_neg]
    exact hQ₀
  have hpos_val :
      (signedFormQuotEquivCMQuot h7 (gamma_le_gamma1 3)
        (signedFormClassMk (Gamma 3) ⟨Q₀, mem_signedDefiniteForms_iff.mpr (Or.inl hQ₀)⟩) :
          ShimuraCurveYPM 3) =
        halfPlaneMk (Gamma 3) (ofUpper (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩)) := by
    rw [coe_signedFormQuotEquivCMQuot_mk, signedFormPoint_of_mem_definiteForms h7.lt_zero hQ₀]
  have hneg_val :
      (signedFormQuotEquivCMQuot h7 (gamma_le_gamma1 3)
        (signedFormClassMk (Gamma 3)
          ⟨-Q₀, mem_signedDefiniteForms_iff.mpr (Or.inr (by simpa using hQ₀))⟩) :
          ShimuraCurveYPM 3) =
        halfPlaneMk (Gamma 3) (conjHalfPlane (ofUpper (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩))) := by
    rw [coe_signedFormQuotEquivCMQuot_mk,
      signedFormPoint_of_mem_negDefiniteForms h7.lt_zero hnegQ₀]
    congr 3
  refine ⟨h7, hQ₀, hpos_val, hneg_val, fun heq ↦ ?_⟩
  have hmk : halfPlaneMk (Gamma 3) (ofUpper (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩)) =
      halfPlaneMk (Gamma 3) (conjHalfPlane (ofUpper (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩))) := by
    rw [← hpos_val, ← hneg_val, heq]
  obtain ⟨γ, -, hsmul⟩ := (halfPlaneMk_eq_iff (Gamma 3)).mp hmk
  have him : 0 < (ofUpper (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩)).1.im := by
    rw [coe_ofUpper]
    exact (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩).2
  rw [← hsmul, im_sl2z_smul_pos_iff] at him
  simp only [coe_conjHalfPlane, coe_ofUpper, Complex.conj_im, Left.neg_pos_iff] at him
  exact absurd him (not_lt_of_gt (formRoot h7.lt_zero ⟨Q₀, hQ₀⟩).2)

end Papers.arxiv_2505_09163
