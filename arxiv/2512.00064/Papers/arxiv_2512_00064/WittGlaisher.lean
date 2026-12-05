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

public import Papers.arxiv_2512_00064.WittElliptic
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.GlaisherModular

/-!
# Glaisher Witt Realizations of Cayley-Klein Algebras (Tables 2–4)

Section 4.2 (`\label{witt2}`, `CK_ijtp.tex:397-496`) of Chakraborty (`arXiv:2512.00064v1`):
- Meromorphic germs `nsGerm`..`dcGerm` of Glaisher's nine quotient and reciprocal Jacobi elliptic
  functions on `TauCeti.meromorphicGerms ℂ z₀`, with derivations, quadratic identities,
  Wronskians, and `ℂ`-linear independence for each triplet `{nc, sc, dc}`, `{ns, cs, ds}`,
  `{nd, cd, sd}`.
- Coupled ODE realizations `table2_satisfiesWittODE`, `table3_satisfiesWittODE`, and
  `table4_satisfiesWittODE`.
- All twelve Glaisher Witt `LieHom`s (`wittNcScDc*`, `wittNsCsDs*`, `wittNdCdSd*`), injectivity,
  vanishing associative quadratic Casimirs, and matrix-to-Witt `LieEquiv` chains.

## Formalization Notes
- Table 2 (`\label{ta1}`, `CK_ijtp.tex:429`) Row 2 (Hyperbolic): prints `P₁ = (-sc/γ) ∂` and
  `P₂ = -i nc ∂`; repaired to `P₁ = -sc ∂` and `P₂ = (-i nc/γ) ∂`.
- Table 3 (`\label{ta2}`, `CK_ijtp.tex:457,459`) Row 2 (Hyperbolic) and Row 4
  (Doubly-Hyperbolic): Row 2 prints `P₂ = (-i cs/γ) ∂`, repaired to `(cs/ω) ∂`; Row 4 prints
  `J = (ns/γ) ∂`, repaired to `(-ns/γ) ∂`.
- Table 4 (`\label{ta3}`, `CK_ijtp.tex:493`) Row 4 (Doubly-Hyperbolic): prints
  `(sd ∂, -nd ∂, cd ∂)` (which yields `[P₁, P₂] = +J`); repaired to `(sd ∂, -i nd ∂, i cd ∂)`.
-/

namespace Papers.arxiv_2512_00064

public section

open Complex Filter
open TauCeti (meromorphicGerms)
open scoped Topology UpperHalfPlane

/-! ### Glaisher Meromorphic Germs, Quadratic Laws, and Derivations -/

section GlaisherGerms

open TauCeti.meromorphicGerms (coe_mk mk_eq_mk_iff mk_zero mk_one mk_add mk_mul mk_inv coe_div
  mk_smul derivation_mk derivation_coordinate)

private lemma mk_neg' {a : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f a) :
    meromorphicGerms.mk (-f) hf.neg = -meromorphicGerms.mk f hf :=
  Subtype.ext (by rw [coe_mk, Subring.coe_neg, coe_mk]; rfl)

private lemma mk_div' {a : ℂ} {f g : ℂ → ℂ} (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    meromorphicGerms.mk (fun z ↦ f z / g z) (hf.div hg) =
      meromorphicGerms.mk f hf / meromorphicGerms.mk g hg :=
  Subtype.ext (by rw [coe_mk, coe_div, coe_mk, coe_mk]; rfl)

private lemma mk_inv' {a : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f a) :
    meromorphicGerms.mk (fun z ↦ (f z)⁻¹) hf.inv = (meromorphicGerms.mk f hf)⁻¹ :=
  mk_inv hf

private lemma mk_ne_zero_of_ev {z₀ : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0) : meromorphicGerms.mk f hf ≠ 0 := by
  intro h; rw [← mk_zero, mk_eq_mk_iff] at h
  obtain ⟨z, h1, h2⟩ := (hne.and h).exists; exact h1 h2

private lemma mk_eq_of_reg {τ : ℍ} {z₀ : ℂ} {f g : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hg : MeromorphicAt g z₀) (h : ∀ z, τ.IsRegularJacobiPoint z → f z = g z) :
    meromorphicGerms.mk f hf = meromorphicGerms.mk g hg :=
  mk_eq_mk_iff.mpr <| (τ.eventually_isRegularJacobiPoint z₀).mono h

/-- Meromorphic germ of Glaisher's `ns(·, k(τ))` at `z₀`. -/
noncomputable def nsGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := (snGerm τ z₀)⁻¹
/-- Meromorphic germ of Glaisher's `nc(·, k(τ))` at `z₀`. -/
noncomputable def ncGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := (cnGerm τ z₀)⁻¹
/-- Meromorphic germ of Glaisher's `nd(·, k(τ))` at `z₀`. -/
noncomputable def ndGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := (dnGerm τ z₀)⁻¹
/-- Meromorphic germ of Glaisher's `sc(·, k(τ))` at `z₀`. -/
noncomputable def scGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := snGerm τ z₀ / cnGerm τ z₀
/-- Meromorphic germ of Glaisher's `sd(·, k(τ))` at `z₀`. -/
noncomputable def sdGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := snGerm τ z₀ / dnGerm τ z₀
/-- Meromorphic germ of Glaisher's `cd(·, k(τ))` at `z₀`. -/
noncomputable def cdGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := cnGerm τ z₀ / dnGerm τ z₀
/-- Meromorphic germ of Glaisher's `cs(·, k(τ))` at `z₀`. -/
noncomputable def csGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := cnGerm τ z₀ / snGerm τ z₀
/-- Meromorphic germ of Glaisher's `ds(·, k(τ))` at `z₀`. -/
noncomputable def dsGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := dnGerm τ z₀ / snGerm τ z₀
/-- Meromorphic germ of Glaisher's `dc(·, k(τ))` at `z₀`. -/
noncomputable def dcGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ := dnGerm τ z₀ / cnGerm τ z₀

theorem nsGerm_def (τ : ℍ) (z₀ : ℂ) : nsGerm τ z₀ = (snGerm τ z₀)⁻¹ := by rfl
theorem ncGerm_def (τ : ℍ) (z₀ : ℂ) : ncGerm τ z₀ = (cnGerm τ z₀)⁻¹ := by rfl
theorem ndGerm_def (τ : ℍ) (z₀ : ℂ) : ndGerm τ z₀ = (dnGerm τ z₀)⁻¹ := by rfl
theorem scGerm_def (τ : ℍ) (z₀ : ℂ) : scGerm τ z₀ = snGerm τ z₀ / cnGerm τ z₀ := by rfl
theorem sdGerm_def (τ : ℍ) (z₀ : ℂ) : sdGerm τ z₀ = snGerm τ z₀ / dnGerm τ z₀ := by rfl
theorem cdGerm_def (τ : ℍ) (z₀ : ℂ) : cdGerm τ z₀ = cnGerm τ z₀ / dnGerm τ z₀ := by rfl
theorem csGerm_def (τ : ℍ) (z₀ : ℂ) : csGerm τ z₀ = cnGerm τ z₀ / snGerm τ z₀ := by rfl
theorem dsGerm_def (τ : ℍ) (z₀ : ℂ) : dsGerm τ z₀ = dnGerm τ z₀ / snGerm τ z₀ := by rfl
theorem dcGerm_def (τ : ℍ) (z₀ : ℂ) : dcGerm τ z₀ = dnGerm τ z₀ / cnGerm τ z₀ := by rfl

theorem nsGerm_mk (τ : ℍ) (z₀ : ℂ) :
    nsGerm τ z₀ = meromorphicGerms.mk τ.jacobiNs (τ.meromorphicAt_jacobiNs z₀) := by
  rw [nsGerm_def, snGerm_def, ← mk_inv' _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiNs_def z).symm)
theorem ncGerm_mk (τ : ℍ) (z₀ : ℂ) :
    ncGerm τ z₀ = meromorphicGerms.mk τ.jacobiNc (τ.meromorphicAt_jacobiNc z₀) := by
  rw [ncGerm_def, cnGerm_def, ← mk_inv' _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiNc_def z).symm)
theorem ndGerm_mk (τ : ℍ) (z₀ : ℂ) :
    ndGerm τ z₀ = meromorphicGerms.mk τ.jacobiNd (τ.meromorphicAt_jacobiNd z₀) := by
  rw [ndGerm_def, dnGerm_def, ← mk_inv' _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiNd_def z).symm)
theorem scGerm_mk (τ : ℍ) (z₀ : ℂ) :
    scGerm τ z₀ = meromorphicGerms.mk τ.jacobiSc (τ.meromorphicAt_jacobiSc z₀) := by
  rw [scGerm_def, snGerm_def, cnGerm_def, ← mk_div' _ _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiSc_def z).symm)
theorem sdGerm_mk (τ : ℍ) (z₀ : ℂ) :
    sdGerm τ z₀ = meromorphicGerms.mk τ.jacobiSd (τ.meromorphicAt_jacobiSd z₀) := by
  rw [sdGerm_def, snGerm_def, dnGerm_def, ← mk_div' _ _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiSd_def z).symm)
theorem cdGerm_mk (τ : ℍ) (z₀ : ℂ) :
    cdGerm τ z₀ = meromorphicGerms.mk τ.jacobiCd (τ.meromorphicAt_jacobiCd z₀) := by
  rw [cdGerm_def, cnGerm_def, dnGerm_def, ← mk_div' _ _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiCd_def z).symm)
theorem csGerm_mk (τ : ℍ) (z₀ : ℂ) :
    csGerm τ z₀ = meromorphicGerms.mk τ.jacobiCs (τ.meromorphicAt_jacobiCs z₀) := by
  rw [csGerm_def, cnGerm_def, snGerm_def, ← mk_div' _ _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiCs_def z).symm)
theorem dsGerm_mk (τ : ℍ) (z₀ : ℂ) :
    dsGerm τ z₀ = meromorphicGerms.mk τ.jacobiDs (τ.meromorphicAt_jacobiDs z₀) := by
  rw [dsGerm_def, dnGerm_def, snGerm_def, ← mk_div' _ _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiDs_def z).symm)
theorem dcGerm_mk (τ : ℍ) (z₀ : ℂ) :
    dcGerm τ z₀ = meromorphicGerms.mk τ.jacobiDc (τ.meromorphicAt_jacobiDc z₀) := by
  rw [dcGerm_def, dnGerm_def, cnGerm_def, ← mk_div' _ _]
  exact mk_eq_mk_iff.mpr (.of_forall fun z ↦ (τ.jacobiDc_def z).symm)

theorem nsGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : nsGerm τ z₀ ≠ 0 := by
  rw [nsGerm_def]; exact inv_ne_zero (snGerm_ne_zero τ z₀)
theorem ncGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : ncGerm τ z₀ ≠ 0 := by
  rw [ncGerm_def]; exact inv_ne_zero (cnGerm_ne_zero τ z₀)
theorem ndGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : ndGerm τ z₀ ≠ 0 := by
  rw [ndGerm_def]; exact inv_ne_zero (dnGerm_ne_zero τ z₀)
theorem scGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : scGerm τ z₀ ≠ 0 := by
  rw [scGerm_def]; exact div_ne_zero (snGerm_ne_zero τ z₀) (cnGerm_ne_zero τ z₀)
theorem sdGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : sdGerm τ z₀ ≠ 0 := by
  rw [sdGerm_def]; exact div_ne_zero (snGerm_ne_zero τ z₀) (dnGerm_ne_zero τ z₀)
theorem cdGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : cdGerm τ z₀ ≠ 0 := by
  rw [cdGerm_def]; exact div_ne_zero (cnGerm_ne_zero τ z₀) (dnGerm_ne_zero τ z₀)
theorem csGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : csGerm τ z₀ ≠ 0 := by
  rw [csGerm_def]; exact div_ne_zero (cnGerm_ne_zero τ z₀) (snGerm_ne_zero τ z₀)
theorem dsGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : dsGerm τ z₀ ≠ 0 := by
  rw [dsGerm_def]; exact div_ne_zero (dnGerm_ne_zero τ z₀) (snGerm_ne_zero τ z₀)
theorem dcGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : dcGerm τ z₀ ≠ 0 := by
  rw [dcGerm_def]; exact div_ne_zero (dnGerm_ne_zero τ z₀) (cnGerm_ne_zero τ z₀)

private lemma deriv_inv_germ {A : Type*} [Field A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {x : A} (hx : x ≠ 0) : D x⁻¹ = -(x⁻¹ ^ 2 * D x) := by
  have h : D (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, D.map_one_eq_zero]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h1 : x * D x⁻¹ = -(x⁻¹ * D x) := eq_neg_of_add_eq_zero_left h
  calc D x⁻¹ = x⁻¹ * (x * D x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = -(x⁻¹ ^ 2 * D x) := by rw [h1, mul_neg, ← mul_assoc, sq]

private lemma deriv_div_germ {A : Type*} [Field A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {x y : A} (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [div_eq_mul_inv, D.leibniz, deriv_inv_germ D hy, smul_eq_mul, smul_eq_mul]
  field_simp [hy]; ring

theorem ncGerm_sq_sub_scGerm_sq (τ : ℍ) (z₀ : ℂ) : ncGerm τ z₀ ^ 2 - scGerm τ z₀ ^ 2 = 1 := by
  rw [ncGerm_def, scGerm_def]; field_simp [cnGerm_ne_zero τ z₀]
  linear_combination -snGerm_sq_add_cnGerm_sq τ z₀

theorem dcGerm_sq_sub_compModulus_sq_mul_scGerm_sq (τ : ℍ) (z₀ : ℂ) :
    dcGerm τ z₀ ^ 2 - τ.jacobiCompModulus ^ 2 • scGerm τ z₀ ^ 2 = 1 := by
  rw [dcGerm_def, scGerm_def, Algebra.smul_def]
  have h1 := snGerm_sq_add_cnGerm_sq τ z₀; have h2 := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀
  have hk : algebraMap ℂ (meromorphicGerms ℂ z₀) (τ.jacobiModulus ^ 2 + τ.jacobiCompModulus ^ 2) =
      1 := by rw [τ.jacobiModulus_sq_add_jacobiCompModulus_sq, map_one]
  rw [map_add, map_pow, map_pow] at hk; simp only [Algebra.smul_def, map_pow] at h2 ⊢
  field_simp [cnGerm_ne_zero τ z₀]; linear_combination h2 - h1 - snGerm τ z₀ ^ 2 * hk

theorem dcGerm_sq_sub_compModulus_sq_mul_ncGerm_sq (τ : ℍ) (z₀ : ℂ) :
    dcGerm τ z₀ ^ 2 - τ.jacobiCompModulus ^ 2 • ncGerm τ z₀ ^ 2 =
      τ.jacobiModulus ^ 2 • (1 : meromorphicGerms ℂ z₀) := by
  rw [dcGerm_def, ncGerm_def, Algebra.smul_def, Algebra.smul_def, mul_one]
  have h := dnGerm_sq_sub_k_sq_mul_cnGerm_sq τ z₀; simp only [Algebra.smul_def, mul_one] at h
  field_simp [cnGerm_ne_zero τ z₀]; linear_combination h

theorem nsGerm_sq_sub_csGerm_sq (τ : ℍ) (z₀ : ℂ) : nsGerm τ z₀ ^ 2 - csGerm τ z₀ ^ 2 = 1 := by
  rw [nsGerm_def, csGerm_def]; field_simp [snGerm_ne_zero τ z₀]
  linear_combination -snGerm_sq_add_cnGerm_sq τ z₀

theorem nsGerm_sq_sub_dsGerm_sq (τ : ℍ) (z₀ : ℂ) :
    nsGerm τ z₀ ^ 2 - dsGerm τ z₀ ^ 2 = τ.jacobiModulus ^ 2 • (1 : meromorphicGerms ℂ z₀) := by
  rw [nsGerm_def, dsGerm_def, Algebra.smul_def, mul_one]
  have h := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀; simp only [Algebra.smul_def] at h
  field_simp [snGerm_ne_zero τ z₀]; linear_combination -h

theorem dsGerm_sq_sub_csGerm_sq (τ : ℍ) (z₀ : ℂ) :
    dsGerm τ z₀ ^ 2 - csGerm τ z₀ ^ 2 = τ.jacobiCompModulus ^ 2 • (1 : meromorphicGerms ℂ z₀) := by
  have h1 := nsGerm_sq_sub_csGerm_sq τ z₀; have h2 := nsGerm_sq_sub_dsGerm_sq τ z₀
  have hk : algebraMap ℂ (meromorphicGerms ℂ z₀) (τ.jacobiModulus ^ 2 + τ.jacobiCompModulus ^ 2) =
      1 := by rw [τ.jacobiModulus_sq_add_jacobiCompModulus_sq, map_one]
  rw [map_add] at hk; simp only [Algebra.smul_def, mul_one] at h2 ⊢
  linear_combination h1 - h2 - hk

theorem ndGerm_sq_sub_modulus_sq_mul_sdGerm_sq (τ : ℍ) (z₀ : ℂ) :
    ndGerm τ z₀ ^ 2 - τ.jacobiModulus ^ 2 • sdGerm τ z₀ ^ 2 = 1 := by
  rw [ndGerm_def, sdGerm_def, Algebra.smul_def]
  have h := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀; simp only [Algebra.smul_def] at h
  field_simp [dnGerm_ne_zero τ z₀]; linear_combination -h

theorem cdGerm_sq_add_compModulus_sq_mul_sdGerm_sq (τ : ℍ) (z₀ : ℂ) :
    cdGerm τ z₀ ^ 2 + τ.jacobiCompModulus ^ 2 • sdGerm τ z₀ ^ 2 = 1 := by
  rw [cdGerm_def, sdGerm_def, Algebra.smul_def]
  have h1 := snGerm_sq_add_cnGerm_sq τ z₀; have h2 := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀
  have hk : algebraMap ℂ (meromorphicGerms ℂ z₀) (τ.jacobiModulus ^ 2 + τ.jacobiCompModulus ^ 2) =
      1 := by rw [τ.jacobiModulus_sq_add_jacobiCompModulus_sq, map_one]
  rw [map_add] at hk; simp only [Algebra.smul_def] at h2
  field_simp [dnGerm_ne_zero τ z₀]; linear_combination h1 - h2 + snGerm τ z₀ ^ 2 * hk

theorem compModulus_sq_mul_ndGerm_sq_add_modulus_sq_mul_cdGerm_sq (τ : ℍ) (z₀ : ℂ) :
    τ.jacobiCompModulus ^ 2 • ndGerm τ z₀ ^ 2 + τ.jacobiModulus ^ 2 • cdGerm τ z₀ ^ 2 = 1 := by
  rw [ndGerm_def, cdGerm_def, Algebra.smul_def, Algebra.smul_def]
  have h := dnGerm_sq_sub_k_sq_mul_cnGerm_sq τ z₀; simp only [Algebra.smul_def, mul_one] at h
  field_simp [dnGerm_ne_zero τ z₀]; linear_combination -h

@[simp] theorem derivation_ncGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (ncGerm τ z₀) = scGerm τ z₀ * dcGerm τ z₀ := by
  rw [ncGerm_def, scGerm_def, dcGerm_def, deriv_inv_germ _ (cnGerm_ne_zero τ z₀),
    derivation_cnGerm]; field_simp [cnGerm_ne_zero τ z₀]
@[simp] theorem derivation_scGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (scGerm τ z₀) = ncGerm τ z₀ * dcGerm τ z₀ := by
  rw [scGerm_def, ncGerm_def, dcGerm_def, deriv_div_germ _ (cnGerm_ne_zero τ z₀),
    derivation_snGerm, derivation_cnGerm]
  field_simp [cnGerm_ne_zero τ z₀]; linear_combination dnGerm τ z₀ * snGerm_sq_add_cnGerm_sq τ z₀
@[simp] theorem derivation_dcGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (dcGerm τ z₀) =
      τ.jacobiCompModulus ^ 2 • (scGerm τ z₀ * ncGerm τ z₀) := by
  rw [dcGerm_def, scGerm_def, ncGerm_def, deriv_div_germ _ (cnGerm_ne_zero τ z₀),
    derivation_dnGerm, derivation_cnGerm, Algebra.smul_def, Algebra.smul_def]
  have h := dnGerm_sq_sub_k_sq_mul_cnGerm_sq τ z₀; simp only [Algebra.smul_def, mul_one] at h
  field_simp [cnGerm_ne_zero τ z₀]; linear_combination snGerm τ z₀ * h

@[simp] theorem derivation_nsGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (nsGerm τ z₀) = -(csGerm τ z₀ * dsGerm τ z₀) := by
  rw [nsGerm_def, csGerm_def, dsGerm_def, deriv_inv_germ _ (snGerm_ne_zero τ z₀),
    derivation_snGerm]; field_simp [snGerm_ne_zero τ z₀]
@[simp] theorem derivation_csGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (csGerm τ z₀) = -(nsGerm τ z₀ * dsGerm τ z₀) := by
  rw [csGerm_def, nsGerm_def, dsGerm_def, deriv_div_germ _ (snGerm_ne_zero τ z₀),
    derivation_cnGerm, derivation_snGerm]
  field_simp [snGerm_ne_zero τ z₀]; linear_combination -dnGerm τ z₀ * snGerm_sq_add_cnGerm_sq τ z₀
@[simp] theorem derivation_dsGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (dsGerm τ z₀) = -(csGerm τ z₀ * nsGerm τ z₀) := by
  rw [dsGerm_def, csGerm_def, nsGerm_def, deriv_div_germ _ (snGerm_ne_zero τ z₀),
    derivation_dnGerm, derivation_snGerm, Algebra.smul_def]
  have h := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀; simp only [Algebra.smul_def] at h
  field_simp [snGerm_ne_zero τ z₀]; linear_combination -cnGerm τ z₀ * h

@[simp] theorem derivation_ndGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (ndGerm τ z₀) =
      τ.jacobiModulus ^ 2 • (cdGerm τ z₀ * sdGerm τ z₀) := by
  rw [ndGerm_def, cdGerm_def, sdGerm_def, deriv_inv_germ _ (dnGerm_ne_zero τ z₀),
    derivation_dnGerm, Algebra.smul_def, Algebra.smul_def]
  field_simp [dnGerm_ne_zero τ z₀]
@[simp] theorem derivation_cdGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (cdGerm τ z₀) =
      -(τ.jacobiCompModulus ^ 2 • (ndGerm τ z₀ * sdGerm τ z₀)) := by
  rw [cdGerm_def, ndGerm_def, sdGerm_def, deriv_div_germ _ (dnGerm_ne_zero τ z₀),
    derivation_cnGerm, derivation_dnGerm, Algebra.smul_def, Algebra.smul_def]
  have h := dnGerm_sq_sub_k_sq_mul_cnGerm_sq τ z₀; simp only [Algebra.smul_def, mul_one] at h
  field_simp [dnGerm_ne_zero τ z₀]; linear_combination -snGerm τ z₀ * h
@[simp] theorem derivation_sdGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (sdGerm τ z₀) = cdGerm τ z₀ * ndGerm τ z₀ := by
  rw [sdGerm_def, cdGerm_def, ndGerm_def, deriv_div_germ _ (dnGerm_ne_zero τ z₀),
    derivation_snGerm, derivation_dnGerm, Algebra.smul_def]
  have h := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀; simp only [Algebra.smul_def] at h
  field_simp [dnGerm_ne_zero τ z₀]; linear_combination cnGerm τ z₀ * h

/-! ### Linear Independence of the Three Glaisher Triplets -/

private lemma li_three_of_clear {z₀ : ℂ} {f₀ f₁ f₂ d h₁ h₂ : meromorphicGerms ℂ z₀}
    (hf₀ : f₀ * d = 1) (hf₁ : f₁ * d = h₁) (hf₂ : f₂ * d = h₂)
    (h12 : ∀ a b : ℂ, meromorphicGerms.derivation (a • h₁ + b • h₂) = 0 → a = 0 ∧ b = 0) :
    LinearIndependent ℂ ![f₀, f₁, f₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hm : (c 0 • (1 : meromorphicGerms ℂ z₀) + (c 1 • h₁ + c 2 • h₂)) = 0 := by
    have hmul := congrArg (· * d) hc
    simp only [add_mul, smul_mul_assoc, zero_mul, hf₀, hf₁, hf₂] at hmul
    linear_combination hmul
  have hd0 := congrArg meromorphicGerms.derivation hm
  rw [map_add, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, zero_add,
    Derivation.map_zero] at hd0
  obtain ⟨hc1, hc2⟩ := h12 (c 1) (c 2) hd0
  rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hm
  have hc0 : c 0 = 0 := RingHom.injective (algebraMap ℂ (meromorphicGerms ℂ z₀)) <| by
    simpa [Algebra.smul_def] using hm
  intro i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]

private lemma deriv_comb_sn_dn {τ : ℍ} {z₀ : ℂ} (a b : ℂ)
    (h : meromorphicGerms.derivation (a • snGerm τ z₀ + b • dnGerm τ z₀) = 0) :
    a = 0 ∧ b = 0 := by
  rw [map_add, Derivation.map_smul, Derivation.map_smul, derivation_snGerm,
    derivation_dnGerm] at h
  have hfact : cnGerm τ z₀ * (a • dnGerm τ z₀ + (-b * τ.jacobiModulus ^ 2) • snGerm τ z₀) = 0 := by
    simp only [Algebra.smul_def, map_neg, map_mul, map_pow] at h ⊢; linear_combination h
  have hlin := (mul_eq_zero.mp hfact).resolve_left (cnGerm_ne_zero τ z₀)
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_sn_cn_dn_germs τ z₀)
    ![-b * τ.jacobiModulus ^ 2, 0, a] <| by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero]
      rw [add_comm]; exact hlin
  refine ⟨by simpa using hli 2, ?_⟩
  have hb0 : -b * τ.jacobiModulus ^ 2 = 0 := by simpa using hli 0
  exact neg_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right (pow_ne_zero 2 τ.jacobiModulus_ne_zero))

private lemma deriv_comb_cn_dn {τ : ℍ} {z₀ : ℂ} (a b : ℂ)
    (h : meromorphicGerms.derivation (a • cnGerm τ z₀ + b • dnGerm τ z₀) = 0) :
    a = 0 ∧ b = 0 := by
  rw [map_add, Derivation.map_smul, Derivation.map_smul, derivation_cnGerm,
    derivation_dnGerm] at h
  have hfact : snGerm τ z₀ *
      ((-a) • dnGerm τ z₀ + (-b * τ.jacobiModulus ^ 2) • cnGerm τ z₀) = 0 := by
    simp only [Algebra.smul_def, map_neg, map_mul, map_pow] at h ⊢; linear_combination h
  have hlin := (mul_eq_zero.mp hfact).resolve_left (snGerm_ne_zero τ z₀)
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_sn_cn_dn_germs τ z₀)
    ![0, -b * τ.jacobiModulus ^ 2, -a] <| by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, zero_add]
      rw [add_comm]; exact hlin
  refine ⟨neg_eq_zero.mp (by simpa using hli 2), ?_⟩
  have hb0 : -b * τ.jacobiModulus ^ 2 = 0 := by simpa using hli 1
  exact neg_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right (pow_ne_zero 2 τ.jacobiModulus_ne_zero))

private lemma deriv_comb_cn_sn {τ : ℍ} {z₀ : ℂ} (a b : ℂ)
    (h : meromorphicGerms.derivation (a • cnGerm τ z₀ + b • snGerm τ z₀) = 0) :
    a = 0 ∧ b = 0 := by
  rw [map_add, Derivation.map_smul, Derivation.map_smul, derivation_cnGerm,
    derivation_snGerm] at h
  have hfact : dnGerm τ z₀ * (b • cnGerm τ z₀ + (-a) • snGerm τ z₀) = 0 := by
    simp only [Algebra.smul_def, map_neg] at h ⊢; linear_combination h
  have hlin := (mul_eq_zero.mp hfact).resolve_left (dnGerm_ne_zero τ z₀)
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_sn_cn_dn_germs τ z₀)
    ![-a, b, 0] <| by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero]
      rw [add_comm]; exact hlin
  exact ⟨neg_eq_zero.mp (by simpa using hli 0), by simpa using hli 1⟩

/-- Linear independence of `(ncGerm τ z₀, scGerm τ z₀, dcGerm τ z₀)` over `ℂ`. -/
theorem linearIndependent_nc_sc_dc_germs (τ : ℍ) (z₀ : ℂ) :
    LinearIndependent ℂ ![ncGerm τ z₀, scGerm τ z₀, dcGerm τ z₀] :=
  li_three_of_clear
    (by rw [ncGerm_def, inv_mul_cancel₀ (cnGerm_ne_zero τ z₀)])
    (by rw [scGerm_def, div_mul_cancel₀ _ (cnGerm_ne_zero τ z₀)])
    (by rw [dcGerm_def, div_mul_cancel₀ _ (cnGerm_ne_zero τ z₀)])
    deriv_comb_sn_dn

/-- Linear independence of `(nsGerm τ z₀, csGerm τ z₀, dsGerm τ z₀)` over `ℂ`. -/
theorem linearIndependent_ns_cs_ds_germs (τ : ℍ) (z₀ : ℂ) :
    LinearIndependent ℂ ![nsGerm τ z₀, csGerm τ z₀, dsGerm τ z₀] :=
  li_three_of_clear
    (by rw [nsGerm_def, inv_mul_cancel₀ (snGerm_ne_zero τ z₀)])
    (by rw [csGerm_def, div_mul_cancel₀ _ (snGerm_ne_zero τ z₀)])
    (by rw [dsGerm_def, div_mul_cancel₀ _ (snGerm_ne_zero τ z₀)])
    deriv_comb_cn_dn

/-- Linear independence of `(ndGerm τ z₀, cdGerm τ z₀, sdGerm τ z₀)` over `ℂ`. -/
theorem linearIndependent_nd_cd_sd_germs (τ : ℍ) (z₀ : ℂ) :
    LinearIndependent ℂ ![ndGerm τ z₀, cdGerm τ z₀, sdGerm τ z₀] :=
  li_three_of_clear
    (by rw [ndGerm_def, inv_mul_cancel₀ (dnGerm_ne_zero τ z₀)])
    (by rw [cdGerm_def, div_mul_cancel₀ _ (dnGerm_ne_zero τ z₀)])
    (by rw [sdGerm_def, div_mul_cancel₀ _ (dnGerm_ne_zero τ z₀)])
    deriv_comb_cn_sn

end GlaisherGerms

/-! ### Coupled ODE Solutions for Cases 1–3 (`CK_ijtp.tex:409-496`) -/

section GlaisherODEs

private lemma smul_mul_smul_g {A : Type*} [CommRing A] [Algebra ℂ A] (c₁ c₂ : ℂ) (x y : A) :
    (c₁ • x) * (c₂ • y) = (c₁ * c₂) • (x * y) := by simp only [Algebra.smul_def, map_mul]; ring
private lemma smul_sq_g {A : Type*} [CommRing A] [Algebra ℂ A] (c : ℂ) (x : A) :
    (c • x) ^ 2 = (c ^ 2) • (x ^ 2) := by simp only [sq, smul_mul_smul_g]

/-- Case-1 (`{nc, sc, dc}`) solution of `SatisfiesWittODE` with `(-k'², -k², 1)`. -/
theorem table2_satisfiesWittODE (τ : ℍ) (z₀ : ℂ) :
    let k := τ.jacobiModulus; let k' := τ.jacobiCompModulus
    let D := meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)
    let f₁ : meromorphicGerms ℂ z₀ := (I / k) • dcGerm τ z₀
    let f₂ : meromorphicGerms ℂ z₀ := I • scGerm τ z₀
    let f₃ : meromorphicGerms ℂ z₀ := k⁻¹ • ncGerm τ z₀
    SatisfiesWittODE D (-k' ^ 2) (-k ^ 2) 1 f₁ f₂ f₃ ∧ (-k' ^ 2) + (-k ^ 2) + 1 = 0 ∧
      ((-k' ^ 2) • f₂ ^ 2 - (-k ^ 2) • f₁ ^ 2 = -1 ∧
        (-k ^ 2) • f₃ ^ 2 - (1 : ℂ) • f₂ ^ 2 = -1 ∧
        (-k' ^ 2) • f₃ ^ 2 - (1 : ℂ) • f₁ ^ 2 = 1) := by
  intro k k' D f₁ f₂ f₃; have hk : k ≠ 0 := τ.jacobiModulus_ne_zero
  rw [satisfiesWittODE_iff]
  refine ⟨⟨?_, ?_, ?_⟩, by linear_combination -τ.jacobiModulus_sq_add_jacobiCompModulus_sq,
    ⟨?_, ?_, ?_⟩⟩ <;> dsimp only [f₁, f₂, f₃, D]
  · rw [Derivation.map_smul, smul_mul_smul_g, smul_smul, derivation_dcGerm, smul_smul, ← add_smul,
      show (I / k) * k' ^ 2 + (-k' ^ 2) * (I * k⁻¹) = 0 by ring, zero_smul]
  · rw [Derivation.map_smul, smul_mul_smul_g, smul_smul, derivation_scGerm, mul_comm (dcGerm τ z₀),
      ← add_smul, show I + (-k ^ 2) * (I / k * k⁻¹) = 0 by field_simp [hk]; ring, zero_smul]
  · rw [Derivation.map_smul, smul_mul_smul_g, smul_smul, derivation_ncGerm, ← add_smul,
      show k⁻¹ + (1 : ℂ) * (I * (I / k)) = 0 by field_simp [hk]; rw [I_sq]; ring, zero_smul]
  · simp only [smul_sq_g, smul_smul]
    rw [show (-k' ^ 2) * I ^ 2 = k' ^ 2 by rw [I_sq]; ring,
      show (-k ^ 2) * (I / k) ^ 2 = 1 by field_simp [hk]; rw [I_sq]; ring, one_smul]
    linear_combination -dcGerm_sq_sub_compModulus_sq_mul_scGerm_sq τ z₀
  · simp only [smul_sq_g, smul_smul]
    rw [show (-k ^ 2) * k⁻¹ ^ 2 = -1 by field_simp [hk],
      show (1 : ℂ) * I ^ 2 = -1 by rw [one_mul, I_sq], neg_one_smul, neg_one_smul]
    linear_combination -ncGerm_sq_sub_scGerm_sq τ z₀
  · simp only [smul_sq_g, smul_smul]
    calc ((-k' ^ 2) * k⁻¹ ^ 2) • ncGerm τ z₀ ^ 2 - ((1 : ℂ) * (I / k) ^ 2) • dcGerm τ z₀ ^ 2
        = k⁻¹ ^ 2 • (dcGerm τ z₀ ^ 2 - k' ^ 2 • ncGerm τ z₀ ^ 2) := by
          rw [show (-k' ^ 2) * k⁻¹ ^ 2 = -(k⁻¹ ^ 2 * k' ^ 2) by ring,
            show (1 : ℂ) * (I / k) ^ 2 = -(k⁻¹ ^ 2) by rw [div_pow, I_sq]; ring,
            neg_smul, neg_smul, sub_neg_eq_add, smul_sub, smul_smul]; abel
      _ = k⁻¹ ^ 2 • (k ^ 2 • (1 : meromorphicGerms ℂ z₀)) := by
          rw [dcGerm_sq_sub_compModulus_sq_mul_ncGerm_sq]
      _ = 1 := by rw [smul_smul, show k⁻¹ ^ 2 * k ^ 2 = 1 by field_simp [hk], one_smul]

/-- Case-2 (`{ns, cs, ds}`) solution of `SatisfiesWittODE` with `(k'², -1, k²)`. -/
theorem table3_satisfiesWittODE (τ : ℍ) (z₀ : ℂ) :
    let k := τ.jacobiModulus; let k' := τ.jacobiCompModulus
    let D := meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)
    let f₁ : meromorphicGerms ℂ z₀ := (I / k) • nsGerm τ z₀
    let f₂ : meromorphicGerms ℂ z₀ := (k * k')⁻¹ • dsGerm τ z₀
    let f₃ : meromorphicGerms ℂ z₀ := (I / k') • csGerm τ z₀
    SatisfiesWittODE D (k' ^ 2) (-1) (k ^ 2) f₁ f₂ f₃ ∧ k' ^ 2 + (-1 : ℂ) + k ^ 2 = 0 ∧
      ((k' ^ 2) • f₂ ^ 2 - (-1 : ℂ) • f₁ ^ 2 = -1 ∧
        (-1 : ℂ) • f₃ ^ 2 - (k ^ 2) • f₂ ^ 2 = -1 ∧
        (k' ^ 2) • f₃ ^ 2 - (k ^ 2) • f₁ ^ 2 = 1) := by
  intro k k' D f₁ f₂ f₃
  have hk : k ≠ 0 := τ.jacobiModulus_ne_zero; have hk' : k' ≠ 0 := τ.jacobiCompModulus_ne_zero
  rw [satisfiesWittODE_iff]
  refine ⟨⟨?_, ?_, ?_⟩, by linear_combination τ.jacobiModulus_sq_add_jacobiCompModulus_sq,
    ⟨?_, ?_, ?_⟩⟩ <;> dsimp only [f₁, f₂, f₃, D]
  · rw [Derivation.map_smul, smul_mul_smul_g, smul_smul, derivation_nsGerm, smul_neg, ← neg_smul,
      mul_comm (dsGerm τ z₀), ← add_smul,
      show -(I / k) + k' ^ 2 * ((k * k')⁻¹ * (I / k')) = 0 by field_simp [hk, hk']; ring,
      zero_smul]
  · rw [Derivation.map_smul, smul_mul_smul_g, smul_smul, derivation_dsGerm, smul_neg, ← neg_smul,
      mul_comm (csGerm τ z₀), ← add_smul,
      show -(k * k')⁻¹ + (-1 : ℂ) * ((I / k) * (I / k')) = 0 by
        field_simp [hk, hk']; rw [I_sq]; ring, zero_smul]
  · rw [Derivation.map_smul, smul_mul_smul_g, smul_smul, derivation_csGerm, smul_neg, ← neg_smul,
      mul_comm (dsGerm τ z₀), ← add_smul,
      show -(I / k') + k ^ 2 * ((k * k')⁻¹ * (I / k)) = 0 by field_simp [hk, hk']; ring, zero_smul]
  · simp only [smul_sq_g, smul_smul]
    calc (k' ^ 2 * (k * k')⁻¹ ^ 2) • dsGerm τ z₀ ^ 2 - ((-1 : ℂ) * (I / k) ^ 2) • nsGerm τ z₀ ^ 2
        = k⁻¹ ^ 2 • (dsGerm τ z₀ ^ 2 - nsGerm τ z₀ ^ 2) := by
          rw [show k' ^ 2 * (k * k')⁻¹ ^ 2 = k⁻¹ ^ 2 by field_simp [hk, hk'],
            show (-1 : ℂ) * (I / k) ^ 2 = k⁻¹ ^ 2 by rw [div_pow, I_sq]; ring, smul_sub]
      _ = k⁻¹ ^ 2 • (-(k ^ 2 • (1 : meromorphicGerms ℂ z₀))) := by
          rw [← neg_sub, nsGerm_sq_sub_dsGerm_sq]
      _ = -1 := by rw [smul_neg, smul_smul, show k⁻¹ ^ 2 * k ^ 2 = 1 by field_simp [hk], one_smul]
  · simp only [smul_sq_g, smul_smul]
    calc ((-1 : ℂ) * (I / k') ^ 2) • csGerm τ z₀ ^ 2 - (k ^ 2 * (k * k')⁻¹ ^ 2) • dsGerm τ z₀ ^ 2
        = k'⁻¹ ^ 2 • (csGerm τ z₀ ^ 2 - dsGerm τ z₀ ^ 2) := by
          rw [show (-1 : ℂ) * (I / k') ^ 2 = k'⁻¹ ^ 2 by rw [div_pow, I_sq]; ring,
            show k ^ 2 * (k * k')⁻¹ ^ 2 = k'⁻¹ ^ 2 by field_simp [hk, hk'], smul_sub]
      _ = k'⁻¹ ^ 2 • (-(k' ^ 2 • (1 : meromorphicGerms ℂ z₀))) := by
          rw [← neg_sub, dsGerm_sq_sub_csGerm_sq]
      _ = -1 := by
          rw [smul_neg, smul_smul, show k'⁻¹ ^ 2 * k' ^ 2 = 1 by field_simp [hk'], one_smul]
  · simp only [smul_sq_g, smul_smul]
    rw [show k' ^ 2 * (I / k') ^ 2 = -1 by field_simp [hk']; rw [I_sq],
      show k ^ 2 * (I / k) ^ 2 = -1 by field_simp [hk]; rw [I_sq]]
    simp only [neg_one_smul]; linear_combination nsGerm_sq_sub_csGerm_sq τ z₀

/-- Case-3 (`{nd, cd, sd}`) solution of `SatisfiesWittODE` with `(-k², 1, -k'²)`. -/
theorem table4_satisfiesWittODE (τ : ℍ) (z₀ : ℂ) :
    let k := τ.jacobiModulus; let k' := τ.jacobiCompModulus
    let D := meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)
    let f₁ : meromorphicGerms ℂ z₀ := -ndGerm τ z₀
    let f₂ : meromorphicGerms ℂ z₀ := I • sdGerm τ z₀
    let f₃ : meromorphicGerms ℂ z₀ := I • cdGerm τ z₀
    SatisfiesWittODE D (-k ^ 2) 1 (-k' ^ 2) f₁ f₂ f₃ ∧ (-k ^ 2) + 1 + (-k' ^ 2) = 0 ∧
      ((-k ^ 2) • f₂ ^ 2 - (1 : ℂ) • f₁ ^ 2 = -1 ∧
        (1 : ℂ) • f₃ ^ 2 - (-k' ^ 2) • f₂ ^ 2 = -1 ∧
        (-k ^ 2) • f₃ ^ 2 - (-k' ^ 2) • f₁ ^ 2 = 1) := by
  intro k k' D f₁ f₂ f₃
  rw [satisfiesWittODE_iff]
  refine ⟨⟨?_, ?_, ?_⟩, by linear_combination -τ.jacobiModulus_sq_add_jacobiCompModulus_sq,
    ⟨?_, ?_, ?_⟩⟩ <;> dsimp only [f₁, f₂, f₃, D]
  · rw [Derivation.map_neg, derivation_ndGerm, smul_mul_smul_g, smul_smul, ← neg_smul,
      mul_comm (sdGerm τ z₀), ← add_smul,
      show -k ^ 2 + (-k ^ 2) * (I * I) = 0 by rw [Complex.I_mul_I]; ring, zero_smul]
  · rw [Derivation.map_smul, derivation_sdGerm, one_smul, neg_mul, mul_smul_comm,
      mul_comm (ndGerm τ z₀), add_neg_cancel]
  · rw [Derivation.map_smul, derivation_cdGerm, smul_neg, mul_neg, smul_mul_assoc, smul_neg,
      smul_smul, smul_smul, ← neg_smul, ← neg_smul, mul_comm (sdGerm τ z₀), ← add_smul,
      show -(I * k' ^ 2) + -((-k' ^ 2) * I) = 0 by ring, zero_smul]
  · simp only [neg_sq, smul_sq_g, smul_smul, one_smul]
    rw [show (-k ^ 2) * I ^ 2 = k ^ 2 by rw [I_sq]; ring]
    linear_combination -ndGerm_sq_sub_modulus_sq_mul_sdGerm_sq τ z₀
  · simp only [smul_sq_g, smul_smul]
    rw [I_sq, mul_neg, mul_one, neg_one_smul, show (-k' ^ 2) * (-1 : ℂ) = k' ^ 2 by ring]
    linear_combination -cdGerm_sq_add_compModulus_sq_mul_sdGerm_sq τ z₀
  · simp only [neg_sq, smul_sq_g, smul_smul]
    rw [show (-k ^ 2) * I ^ 2 = k ^ 2 by rw [I_sq]; ring, neg_smul, sub_neg_eq_add, add_comm,
      compModulus_sq_mul_ndGerm_sq_add_modulus_sq_mul_cdGerm_sq]

end GlaisherODEs

/-! ### Tables 2, 3, 4 Witt Realizations, Injectivity, Casimirs, and Errata -/

section GlaisherWittTables
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma sc_wronskian {z₀ : ℂ} {a b c d : ℂ} {f g h : meromorphicGerms ℂ z₀}
    (hw : f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f = c • h)
    (hd : a * b * c = d) : (a • f) * meromorphicGerms.derivation (b • g) -
      (b • g) * meromorphicGerms.derivation (a • f) = d • h := by
  rw [Derivation.map_smul, Derivation.map_smul]
  have hs : (a • f) * (b • meromorphicGerms.derivation g) -
      (b • g) * (a • meromorphicGerms.derivation f) =
      (a * b) • (f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f) := by
    simp only [Algebra.smul_def, map_mul]; ring
  rw [hs, hw, smul_smul, hd]

private lemma sc_wronskian_neg {z₀ : ℂ} {a b c d : ℂ} {f g h : meromorphicGerms ℂ z₀}
    (hw : g * meromorphicGerms.derivation f - f * meromorphicGerms.derivation g = c • h)
    (hd : -(a * b * c) = d) : (a • f) * meromorphicGerms.derivation (b • g) -
      (b • g) * meromorphicGerms.derivation (a • f) = d • h := by
  refine sc_wronskian (c := -c) ?_ (by linear_combination hd); rw [← neg_sub, hw, neg_smul]

private lemma wronskian_dc_nc (τ : ℍ) (z₀ : ℂ) :
    dcGerm τ z₀ * meromorphicGerms.derivation (ncGerm τ z₀) -
      ncGerm τ z₀ * meromorphicGerms.derivation (dcGerm τ z₀) =
      (τ.jacobiModulus ^ 2) • scGerm τ z₀ := by
  have h := dcGerm_sq_sub_compModulus_sq_mul_ncGerm_sq τ z₀
  simp only [derivation_ncGerm, derivation_dcGerm, Algebra.smul_def, map_pow, mul_one] at h ⊢
  linear_combination scGerm τ z₀ * h

private lemma wronskian_dc_sc (τ : ℍ) (z₀ : ℂ) :
    dcGerm τ z₀ * meromorphicGerms.derivation (scGerm τ z₀) -
      scGerm τ z₀ * meromorphicGerms.derivation (dcGerm τ z₀) = (1 : ℂ) • ncGerm τ z₀ := by
  have h := dcGerm_sq_sub_compModulus_sq_mul_scGerm_sq τ z₀
  simp only [derivation_scGerm, derivation_dcGerm, Algebra.smul_def, map_pow, map_one] at h ⊢
  linear_combination ncGerm τ z₀ * h

private lemma wronskian_nc_sc (τ : ℍ) (z₀ : ℂ) :
    ncGerm τ z₀ * meromorphicGerms.derivation (scGerm τ z₀) -
      scGerm τ z₀ * meromorphicGerms.derivation (ncGerm τ z₀) = (1 : ℂ) • dcGerm τ z₀ := by
  simp only [derivation_scGerm, derivation_ncGerm, one_smul]
  linear_combination dcGerm τ z₀ * ncGerm_sq_sub_scGerm_sq τ z₀

private lemma wronskian_ns_cs (τ : ℍ) (z₀ : ℂ) :
    nsGerm τ z₀ * meromorphicGerms.derivation (csGerm τ z₀) -
      csGerm τ z₀ * meromorphicGerms.derivation (nsGerm τ z₀) = (-1 : ℂ) • dsGerm τ z₀ := by
  simp only [derivation_csGerm, derivation_nsGerm, neg_smul, one_smul]
  linear_combination -dsGerm τ z₀ * nsGerm_sq_sub_csGerm_sq τ z₀

private lemma wronskian_ns_ds (τ : ℍ) (z₀ : ℂ) :
    nsGerm τ z₀ * meromorphicGerms.derivation (dsGerm τ z₀) -
      dsGerm τ z₀ * meromorphicGerms.derivation (nsGerm τ z₀) =
      (-τ.jacobiModulus ^ 2) • csGerm τ z₀ := by
  have h := nsGerm_sq_sub_dsGerm_sq τ z₀
  simp only [derivation_dsGerm, derivation_nsGerm, Algebra.smul_def, map_neg, map_pow,
    mul_one] at h ⊢
  linear_combination -csGerm τ z₀ * h

private lemma wronskian_cs_ds (τ : ℍ) (z₀ : ℂ) :
    csGerm τ z₀ * meromorphicGerms.derivation (dsGerm τ z₀) -
      dsGerm τ z₀ * meromorphicGerms.derivation (csGerm τ z₀) =
      (τ.jacobiCompModulus ^ 2) • nsGerm τ z₀ := by
  have h := dsGerm_sq_sub_csGerm_sq τ z₀
  simp only [derivation_dsGerm, derivation_csGerm, Algebra.smul_def, map_pow, mul_one] at h ⊢
  linear_combination nsGerm τ z₀ * h

private lemma wronskian_nd_cd (τ : ℍ) (z₀ : ℂ) :
    ndGerm τ z₀ * meromorphicGerms.derivation (cdGerm τ z₀) -
      cdGerm τ z₀ * meromorphicGerms.derivation (ndGerm τ z₀) = (-1 : ℂ) • sdGerm τ z₀ := by
  have h := compModulus_sq_mul_ndGerm_sq_add_modulus_sq_mul_cdGerm_sq τ z₀
  simp only [derivation_cdGerm, derivation_ndGerm, Algebra.smul_def, map_neg, map_one] at h ⊢
  linear_combination -sdGerm τ z₀ * h

private lemma wronskian_nd_sd (τ : ℍ) (z₀ : ℂ) :
    ndGerm τ z₀ * meromorphicGerms.derivation (sdGerm τ z₀) -
      sdGerm τ z₀ * meromorphicGerms.derivation (ndGerm τ z₀) = (1 : ℂ) • cdGerm τ z₀ := by
  have h := ndGerm_sq_sub_modulus_sq_mul_sdGerm_sq τ z₀
  simp only [derivation_sdGerm, derivation_ndGerm, Algebra.smul_def, map_one] at h ⊢
  linear_combination cdGerm τ z₀ * h

private lemma wronskian_cd_sd (τ : ℍ) (z₀ : ℂ) :
    cdGerm τ z₀ * meromorphicGerms.derivation (sdGerm τ z₀) -
      sdGerm τ z₀ * meromorphicGerms.derivation (cdGerm τ z₀) = (1 : ℂ) • ndGerm τ z₀ := by
  have h := cdGerm_sq_add_compModulus_sq_mul_sdGerm_sq τ z₀
  simp only [derivation_sdGerm, derivation_cdGerm, Algebra.smul_def, map_one] at h ⊢
  linear_combination ndGerm τ z₀ * h

private lemma injective_glaisher_witt {z₀ : ℂ} {κ₁ κ₂ : ℂ} {fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂}
    {b : Fin 3 → meromorphicGerms ℂ z₀} (hb : LinearIndependent ℂ b)
    (c : Fin 3 → ℂ) (hc : ∀ i, c i ≠ 0) (σ : Fin 3 → Fin 3) (hσ : Function.Injective σ)
    (h0 : fJ = c 0 • b (σ 0)) (h1 : fP₁ = c 1 • b (σ 1)) (h2 : fP₂ = c 2 • b (σ 2)) :
    Function.Injective (wittLieHom (κ₁ := κ₁) (κ₂ := κ₂)
      meromorphicGerms.derivation fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂) := by
  apply injective_wittLieHom_of_deriv_eq_one meromorphicGerms.derivation
    (meromorphicGerms.derivation_coordinate (a := z₀))
  let u : Fin 3 → ℂˣ := fun i ↦ Units.mk0 (c i) (hc i)
  convert ((hb.comp σ hσ).units_smul u) using 1
  ext i; fin_cases i <;> simp [u, Units.smul_def, h0, h1, h2]

/-! #### Table 2 (`{nc, sc, dc}`) -/

/-- Table 2 (`{nc, sc, dc}`) Witt realization of `NormalizedCKLie ℂ t` (repaired Row 2). -/
noncomputable def wittNcScDc (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    NormalizedCKLie ℂ t →ₗ⁅ℂ⁆ Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let k := τ.jacobiModulus; let nc := ncGerm τ z₀; let sc := scGerm τ z₀; let dc := dcGerm τ z₀
  match t with
  | .elliptic => wittLieHom meromorphicGerms.derivation
      ((I / k) • dc) (k⁻¹ • nc) (I • sc)
      (sc_wronskian (wronskian_dc_nc τ z₀)
        (by dsimp only [k]; field_simp [τ.jacobiModulus_ne_zero]))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_elliptic, Int.cast_one, smul_smul]
          exact sc_wronskian (wronskian_dc_sc τ z₀)
            (by dsimp only [k]; rw [mul_one, div_mul_eq_mul_div, Complex.I_mul_I, div_eq_mul_inv]))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_elliptic, Int.cast_one, one_smul]
          exact sc_wronskian (wronskian_nc_sc τ z₀) (by ring))
  | .hyperbolic => wittLieHom meromorphicGerms.derivation
      ((I / k) • dc) ((-1 : ℂ) • sc) ((-I / k) • nc)
      (sc_wronskian (wronskian_dc_sc τ z₀) (by ring))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_hyperbolic, Int.cast_one, smul_smul]
          refine sc_wronskian (wronskian_dc_nc τ z₀) ?_
          dsimp only [k]; field_simp [τ.jacobiModulus_ne_zero]; rw [I_sq]; ring)
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_hyperbolic, Int.cast_neg, Int.cast_one, smul_smul]
          exact sc_wronskian_neg (wronskian_nc_sc τ z₀) (by ring))
  | .coHyperbolic => wittLieHom meromorphicGerms.derivation
      (k⁻¹ • dc) (k⁻¹ • nc) ((1 : ℂ) • sc)
      (sc_wronskian (wronskian_dc_nc τ z₀)
        (by dsimp only [k]; field_simp [τ.jacobiModulus_ne_zero]))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_coHyperbolic, Int.cast_neg, Int.cast_one,
            neg_neg, smul_smul]
          exact sc_wronskian (wronskian_dc_sc τ z₀) (by ring))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_coHyperbolic, Int.cast_one, smul_smul]
          exact sc_wronskian (wronskian_nc_sc τ z₀) (by ring))
  | .doublyHyperbolic => wittLieHom meromorphicGerms.derivation
      (k⁻¹ • dc) ((I / k) • nc) (I • sc)
      (sc_wronskian (wronskian_dc_nc τ z₀)
        (by dsimp only [k]; field_simp [τ.jacobiModulus_ne_zero]))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_doublyHyperbolic, Int.cast_neg, Int.cast_one,
            neg_neg, smul_smul]
          exact sc_wronskian (wronskian_dc_sc τ z₀) (by ring))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_doublyHyperbolic, Int.cast_neg, Int.cast_one,
            smul_smul]
          exact sc_wronskian (wronskian_nc_sc τ z₀)
            (by dsimp only [k]; rw [mul_one, div_mul_eq_mul_div, Complex.I_mul_I, div_eq_mul_inv]))

theorem wittNcScDc_elliptic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .elliptic) :
    wittNcScDc .elliptic τ z₀ x =
      x.coordJ • meroWittField z₀ ((I / τ.jacobiModulus) • dcGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (τ.jacobiModulus⁻¹ • ncGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (I • scGerm τ z₀) := by
  dsimp only [wittNcScDc]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

theorem wittNcScDc_hyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .hyperbolic) :
    wittNcScDc .hyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ ((I / τ.jacobiModulus) • dcGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ ((-1 : ℂ) • scGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ ((-I / τ.jacobiModulus) • ncGerm τ z₀) := by
  dsimp only [wittNcScDc]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

theorem wittNcScDc_coHyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .coHyperbolic) :
    wittNcScDc .coHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ (τ.jacobiModulus⁻¹ • dcGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (τ.jacobiModulus⁻¹ • ncGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ ((1 : ℂ) • scGerm τ z₀) := by
  dsimp only [wittNcScDc]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

theorem wittNcScDc_doublyHyperbolic_apply (τ : ℍ) (z₀ : ℂ)
    (x : NormalizedCKLie ℂ .doublyHyperbolic) :
    wittNcScDc .doublyHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ (τ.jacobiModulus⁻¹ • dcGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ ((I / τ.jacobiModulus) • ncGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (I • scGerm τ z₀) := by
  dsimp only [wittNcScDc]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

/-- Injectivity of `wittNcScDc` across all four CK types. -/
theorem injective_wittNcScDc (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (wittNcScDc t τ z₀) := by
  have hk := τ.jacobiModulus_ne_zero
  cases t with
  | elliptic =>
      dsimp only [wittNcScDc]
      exact injective_glaisher_witt (linearIndependent_nc_sc_dc_germs τ z₀)
        ![I / τ.jacobiModulus, τ.jacobiModulus⁻¹, I]
        (fun i ↦ by fin_cases i <;> simp [hk, I_ne_zero]) ![2, 0, 1] (by decide) rfl rfl rfl
  | hyperbolic =>
      dsimp only [wittNcScDc]
      exact injective_glaisher_witt (linearIndependent_nc_sc_dc_germs τ z₀)
        ![I / τ.jacobiModulus, -1, -I / τ.jacobiModulus]
        (fun i ↦ by fin_cases i <;> simp [hk, I_ne_zero]) ![2, 1, 0] (by decide) rfl rfl rfl
  | coHyperbolic =>
      dsimp only [wittNcScDc]
      exact injective_glaisher_witt (linearIndependent_nc_sc_dc_germs τ z₀)
        ![τ.jacobiModulus⁻¹, τ.jacobiModulus⁻¹, 1]
        (fun i ↦ by fin_cases i <;> simp [hk]) ![2, 0, 1] (by decide) rfl rfl rfl
  | doublyHyperbolic =>
      dsimp only [wittNcScDc]
      exact injective_glaisher_witt (linearIndependent_nc_sc_dc_germs τ z₀)
        ![τ.jacobiModulus⁻¹, I / τ.jacobiModulus, I]
        (fun i ↦ by fin_cases i <;> simp [hk, I_ne_zero]) ![2, 0, 1] (by decide) rfl rfl rfl

/-- Associative quadratic Casimir vanishes on `wittNcScDc t τ z₀` for every CK type `t`. -/
theorem assocCasimir_wittNcScDc_eq_zero (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    assocCasimir ((derivationToEndLieHom ℂ (meromorphicGerms ℂ z₀)).comp (wittNcScDc t τ z₀)) =
      0 := by
  cases t <;> dsimp only [wittNcScDc] <;> exact assocCasimir_wittLieHom_eq_zero _ _ _ _ _ _ _

/-- Erratum counterexample for literal Table 2 Row 2 (`CK_ijtp.tex:429`): `[(i dc/γ)∂, (-sc/γ)∂]`
equals `(-i/γ²) nc ∂ ≠ -i nc ∂` whenever `γ² ≠ 1`. -/
theorem table2_row2_literal_not_hyperbolic (τ : ℍ) (z₀ : ℂ) :
    ⁅meroWittField z₀ ((I / τ.jacobiModulus) • dcGerm τ z₀),
      meroWittField z₀ ((-τ.jacobiModulus⁻¹) • scGerm τ z₀)⁆ ≠
      meroWittField z₀ ((-I) • ncGerm τ z₀) := by
  rw [bracket_meroWittField, sc_wronskian (wronskian_dc_sc τ z₀) (d := -I / τ.jacobiModulus ^ 2)
    (by ring)]
  intro h
  have hev := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
      (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) h
  simp only [meroWittField_apply, meromorphicGerms.derivation_coordinate, mul_one] at hev
  have hdiff : (-I / τ.jacobiModulus ^ 2 - (-I)) • ncGerm τ z₀ = 0 := by
    rw [sub_smul, hev, sub_self]
  have hc := (smul_eq_zero.mp hdiff).resolve_right (ncGerm_ne_zero τ z₀)
  have hγ : τ.jacobiModulus ^ 2 = 1 := by
    have hc' : I * (τ.jacobiModulus ^ 2 - 1) = 0 := by
      field_simp [τ.jacobiModulus_ne_zero] at hc; linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_left I_ne_zero)
  exact τ.jacobiCompModulus_ne_zero <| sq_eq_zero_iff.mp <| by
    linear_combination τ.jacobiModulus_sq_add_jacobiCompModulus_sq - hγ

/-! #### Table 3 (`{ns, cs, ds}`) -/

/-- Table 3 (`{ns, cs, ds}`) Witt realization of `NormalizedCKLie ℂ t` (repaired Rows 2 & 4). -/
noncomputable def wittNsCsDs (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    NormalizedCKLie ℂ t →ₗ⁅ℂ⁆ Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let k := τ.jacobiModulus; let ω := τ.jacobiCompModulus
  let ns := nsGerm τ z₀; let cs := csGerm τ z₀; let ds := dsGerm τ z₀
  match t with
  | .elliptic => wittLieHom meromorphicGerms.derivation
      ((I / k) • ns) ((I / ω) • cs) ((k * ω)⁻¹ • ds)
      (sc_wronskian (wronskian_ns_cs τ z₀) (by
        dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]
        rw [I_sq]; ring))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_elliptic, Int.cast_one, smul_smul]
          exact sc_wronskian (wronskian_ns_ds τ z₀) (by
            dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_elliptic, Int.cast_one, one_smul]
          exact sc_wronskian (wronskian_cs_ds τ z₀) (by
            dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))
  | .hyperbolic => wittLieHom meromorphicGerms.derivation
      ((k * ω)⁻¹ • ds) (k⁻¹ • ns) (ω⁻¹ • cs)
      (sc_wronskian_neg (wronskian_ns_ds τ z₀) (by
        dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_hyperbolic, Int.cast_one, smul_smul]
          exact sc_wronskian_neg (wronskian_cs_ds τ z₀) (by
            dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_hyperbolic, Int.cast_neg, Int.cast_one, smul_smul]
          exact sc_wronskian (wronskian_ns_cs τ z₀) (by ring))
  | .coHyperbolic => wittLieHom meromorphicGerms.derivation
      (ω⁻¹ • cs) ((k * ω)⁻¹ • ds) (k⁻¹ • ns)
      (sc_wronskian (wronskian_cs_ds τ z₀) (by
        dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_coHyperbolic, Int.cast_neg, Int.cast_one,
            neg_neg, smul_smul]
          exact sc_wronskian_neg (wronskian_ns_cs τ z₀) (by ring))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_coHyperbolic, Int.cast_one, smul_smul]
          exact sc_wronskian_neg (wronskian_ns_ds τ z₀) (by
            dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))
  | .doublyHyperbolic => wittLieHom meromorphicGerms.derivation
      ((-k⁻¹) • ns) (ω⁻¹ • cs) ((k * ω)⁻¹ • ds)
      (sc_wronskian (wronskian_ns_cs τ z₀) (by ring))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_doublyHyperbolic, Int.cast_neg, Int.cast_one,
            neg_neg, smul_smul]
          exact sc_wronskian (wronskian_ns_ds τ z₀) (by
            dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_doublyHyperbolic, Int.cast_neg, Int.cast_one,
            smul_smul]
          exact sc_wronskian (wronskian_cs_ds τ z₀) (by
            dsimp only [k, ω]; field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero]))

theorem wittNsCsDs_elliptic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .elliptic) :
    wittNsCsDs .elliptic τ z₀ x =
      x.coordJ • meroWittField z₀ ((I / τ.jacobiModulus) • nsGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ ((I / τ.jacobiCompModulus) • csGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ ((τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ • dsGerm τ z₀) := by
  dsimp only [wittNsCsDs]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

theorem wittNsCsDs_hyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .hyperbolic) :
    wittNsCsDs .hyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ ((τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ • dsGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (τ.jacobiModulus⁻¹ • nsGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (τ.jacobiCompModulus⁻¹ • csGerm τ z₀) := by
  dsimp only [wittNsCsDs]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

theorem wittNsCsDs_coHyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .coHyperbolic) :
    wittNsCsDs .coHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ (τ.jacobiCompModulus⁻¹ • csGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ ((τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ • dsGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (τ.jacobiModulus⁻¹ • nsGerm τ z₀) := by
  dsimp only [wittNsCsDs]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

theorem wittNsCsDs_doublyHyperbolic_apply (τ : ℍ) (z₀ : ℂ)
    (x : NormalizedCKLie ℂ .doublyHyperbolic) :
    wittNsCsDs .doublyHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ ((-τ.jacobiModulus⁻¹) • nsGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (τ.jacobiCompModulus⁻¹ • csGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ ((τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ • dsGerm τ z₀) := by
  dsimp only [wittNsCsDs]; simp_rw [meroWittField_def]
  exact wittLieHom_apply (A := meromorphicGerms ℂ z₀) _ _ _ _ _ _ _ x

/-- Injectivity of `wittNsCsDs` across all four CK types. -/
theorem injective_wittNsCsDs (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (wittNsCsDs t τ z₀) := by
  have hk := τ.jacobiModulus_ne_zero; have hω := τ.jacobiCompModulus_ne_zero
  cases t with
  | elliptic =>
      dsimp only [wittNsCsDs]
      exact injective_glaisher_witt (linearIndependent_ns_cs_ds_germs τ z₀)
        ![I / τ.jacobiModulus, I / τ.jacobiCompModulus,
          (τ.jacobiModulus * τ.jacobiCompModulus)⁻¹]
        (fun i ↦ by fin_cases i <;> simp [hk, hω, I_ne_zero]) ![0, 1, 2] (by decide) rfl rfl rfl
  | hyperbolic =>
      dsimp only [wittNsCsDs]
      exact injective_glaisher_witt (linearIndependent_ns_cs_ds_germs τ z₀)
        ![(τ.jacobiModulus * τ.jacobiCompModulus)⁻¹, τ.jacobiModulus⁻¹, τ.jacobiCompModulus⁻¹]
        (fun i ↦ by fin_cases i <;> simp [hk, hω]) ![2, 0, 1] (by decide) rfl rfl rfl
  | coHyperbolic =>
      dsimp only [wittNsCsDs]
      exact injective_glaisher_witt (linearIndependent_ns_cs_ds_germs τ z₀)
        ![τ.jacobiCompModulus⁻¹, (τ.jacobiModulus * τ.jacobiCompModulus)⁻¹, τ.jacobiModulus⁻¹]
        (fun i ↦ by fin_cases i <;> simp [hk, hω]) ![1, 2, 0] (by decide) rfl rfl rfl
  | doublyHyperbolic =>
      dsimp only [wittNsCsDs]
      exact injective_glaisher_witt (linearIndependent_ns_cs_ds_germs τ z₀)
        ![-τ.jacobiModulus⁻¹, τ.jacobiCompModulus⁻¹, (τ.jacobiModulus * τ.jacobiCompModulus)⁻¹]
        (fun i ↦ by fin_cases i <;> simp [hk, hω]) ![0, 1, 2] (by decide) rfl rfl rfl

/-- Associative quadratic Casimir vanishes on `wittNsCsDs t τ z₀` for every CK type `t`. -/
theorem assocCasimir_wittNsCsDs_eq_zero (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    assocCasimir ((derivationToEndLieHom ℂ (meromorphicGerms ℂ z₀)).comp (wittNsCsDs t τ z₀)) =
      0 := by
  cases t <;> dsimp only [wittNsCsDs] <;> exact assocCasimir_wittLieHom_eq_zero _ _ _ _ _ _ _

/-- Erratum counterexample for literal Table 3 Row 2 (`CK_ijtp.tex:457`): `[(ns/γ)∂, (-i cs/γ)∂]`
equals `(i/γ²) ds ∂ ≠ -ds/(γω) ∂`. -/
theorem table3_row2_literal_not_hyperbolic (τ : ℍ) (z₀ : ℂ) :
    ⁅meroWittField z₀ (τ.jacobiModulus⁻¹ • nsGerm τ z₀),
      meroWittField z₀ ((-I / τ.jacobiModulus) • csGerm τ z₀)⁆ ≠
      -(meroWittField z₀ ((τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ • dsGerm τ z₀)) := by
  rw [bracket_meroWittField, sc_wronskian (wronskian_ns_cs τ z₀)
    (d := I / τ.jacobiModulus ^ 2) (by ring)]
  intro h
  have hev := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
      (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) h
  simp only [meroWittField_apply, neg_apply, meromorphicGerms.derivation_coordinate,
    mul_one] at hev
  have hdiff : (I / τ.jacobiModulus ^ 2 + (τ.jacobiModulus * τ.jacobiCompModulus)⁻¹) •
      dsGerm τ z₀ = 0 := by
    rw [add_smul, hev, neg_add_cancel]
  have hc := (smul_eq_zero.mp hdiff).resolve_right (dsGerm_ne_zero τ z₀)
  have h1 : I * τ.jacobiCompModulus + τ.jacobiModulus = 0 := by
    field_simp [τ.jacobiModulus_ne_zero, τ.jacobiCompModulus_ne_zero] at hc
    linear_combination hc
  have h2 : τ.jacobiModulus = -I * τ.jacobiCompModulus := by linear_combination h1
  have h3 : τ.jacobiModulus ^ 2 + τ.jacobiCompModulus ^ 2 = 0 := by
    rw [h2]; linear_combination τ.jacobiCompModulus ^ 2 * I_sq
  rw [τ.jacobiModulus_sq_add_jacobiCompModulus_sq] at h3; exact one_ne_zero h3

/-- Erratum counterexample for literal Table 3 Row 4 (`CK_ijtp.tex:459`): `[(ns/γ)∂, (cs/ω)∂]`
equals `-ds/(γω) ∂ ≠ +ds/(γω) ∂`. -/
theorem table3_row4_literal_not_doublyHyperbolic (τ : ℍ) (z₀ : ℂ) :
    ⁅meroWittField z₀ (τ.jacobiModulus⁻¹ • nsGerm τ z₀),
      meroWittField z₀ (τ.jacobiCompModulus⁻¹ • csGerm τ z₀)⁆ ≠
      meroWittField z₀ ((τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ • dsGerm τ z₀) := by
  rw [bracket_meroWittField, sc_wronskian (wronskian_ns_cs τ z₀)
    (d := -(τ.jacobiModulus * τ.jacobiCompModulus)⁻¹) (by ring)]
  intro h
  have hev := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
      (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) h
  simp only [meroWittField_apply, meromorphicGerms.derivation_coordinate, mul_one] at hev
  have hdiff : (-(2 : ℂ) * (τ.jacobiModulus * τ.jacobiCompModulus)⁻¹) • dsGerm τ z₀ = 0 := by
    rw [show -(2 : ℂ) * (τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ =
      -(τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ - (τ.jacobiModulus * τ.jacobiCompModulus)⁻¹ by
      ring, sub_smul, hev, sub_self]
  have hc := (smul_eq_zero.mp hdiff).resolve_right (dsGerm_ne_zero τ z₀)
  exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (inv_ne_zero (mul_ne_zero τ.jacobiModulus_ne_zero τ.jacobiCompModulus_ne_zero)) hc

/-! #### Table 4 (`{nd, cd, sd}`) -/

/-- Table 4 (`{nd, cd, sd}`) Witt realization of `NormalizedCKLie ℂ t` (repaired Row 4). -/
noncomputable def wittNdCdSd (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    NormalizedCKLie ℂ t →ₗ⁅ℂ⁆ Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let nd := ndGerm τ z₀; let cd := cdGerm τ z₀; let sd := sdGerm τ z₀
  match t with
  | .elliptic => wittLieHom meromorphicGerms.derivation
      ((-1 : ℂ) • nd) (I • cd) (I • sd)
      (sc_wronskian (wronskian_nd_cd τ z₀) (by ring))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_elliptic, Int.cast_one, smul_smul]
          exact sc_wronskian (wronskian_nd_sd τ z₀) (by ring))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_elliptic, Int.cast_one, one_smul]
          exact sc_wronskian (wronskian_cd_sd τ z₀) (by rw [mul_one, Complex.I_mul_I]))
  | .hyperbolic => wittLieHom meromorphicGerms.derivation
      ((1 : ℂ) • nd) ((1 : ℂ) • sd) ((1 : ℂ) • cd)
      (sc_wronskian (wronskian_nd_sd τ z₀) (by ring))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_hyperbolic, Int.cast_one, smul_smul]
          exact sc_wronskian (wronskian_nd_cd τ z₀) (by ring))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_hyperbolic, Int.cast_neg, Int.cast_one, smul_smul]
          exact sc_wronskian_neg (wronskian_cd_sd τ z₀) (by ring))
  | .coHyperbolic => wittLieHom meromorphicGerms.derivation
      (I • nd) (I • sd) ((-1 : ℂ) • cd)
      (sc_wronskian (wronskian_nd_sd τ z₀) (by rw [mul_one, Complex.I_mul_I]))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_coHyperbolic, Int.cast_neg, Int.cast_one,
            neg_neg, smul_smul]
          exact sc_wronskian (wronskian_nd_cd τ z₀) (by ring))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_coHyperbolic, Int.cast_one, smul_smul]
          exact sc_wronskian_neg (wronskian_cd_sd τ z₀) (by ring))
  | .doublyHyperbolic => wittLieHom meromorphicGerms.derivation
      ((1 : ℂ) • sd) ((-I) • nd) (I • cd)
      (sc_wronskian_neg (wronskian_nd_sd τ z₀) (by ring))
      (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_doublyHyperbolic, Int.cast_neg, Int.cast_one,
            neg_neg, smul_smul]
          exact sc_wronskian_neg (wronskian_cd_sd τ z₀) (by ring))
      (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_doublyHyperbolic, Int.cast_neg, Int.cast_one,
            smul_smul]
          exact sc_wronskian (wronskian_nd_cd τ z₀) (by rw [neg_mul, Complex.I_mul_I]; ring))

theorem wittNdCdSd_elliptic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .elliptic) :
    wittNdCdSd .elliptic τ z₀ x =
      x.coordJ • meroWittField z₀ (-ndGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (I • cdGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (I • sdGerm τ z₀) := by
  dsimp only [wittNdCdSd]; rw [wittLieHom_apply, neg_one_smul]; simp_rw [meroWittField_def]

theorem wittNdCdSd_hyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .hyperbolic) :
    wittNdCdSd .hyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ (ndGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (sdGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (cdGerm τ z₀) := by
  dsimp only [wittNdCdSd]; rw [wittLieHom_apply]; simp only [one_smul, meroWittField_def]

theorem wittNdCdSd_coHyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .coHyperbolic) :
    wittNdCdSd .coHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ (I • ndGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (I • sdGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (-cdGerm τ z₀) := by
  dsimp only [wittNdCdSd]; rw [wittLieHom_apply, neg_one_smul]; simp_rw [meroWittField_def]

theorem wittNdCdSd_doublyHyperbolic_apply (τ : ℍ) (z₀ : ℂ)
    (x : NormalizedCKLie ℂ .doublyHyperbolic) :
    wittNdCdSd .doublyHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ (sdGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ ((-I) • ndGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (I • cdGerm τ z₀) := by
  dsimp only [wittNdCdSd]; rw [wittLieHom_apply, one_smul]; simp_rw [meroWittField_def]

/-- Injectivity of `wittNdCdSd` across all four CK types. -/
theorem injective_wittNdCdSd (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (wittNdCdSd t τ z₀) := by
  cases t with
  | elliptic =>
      dsimp only [wittNdCdSd]
      exact injective_glaisher_witt (linearIndependent_nd_cd_sd_germs τ z₀) ![-1, I, I]
        (fun i ↦ by fin_cases i <;> simp [I_ne_zero]) ![0, 1, 2] (by decide) rfl rfl rfl
  | hyperbolic =>
      dsimp only [wittNdCdSd]
      exact injective_glaisher_witt (linearIndependent_nd_cd_sd_germs τ z₀) ![1, 1, 1]
        (fun i ↦ by fin_cases i <;> simp) ![0, 2, 1] (by decide) rfl rfl rfl
  | coHyperbolic =>
      dsimp only [wittNdCdSd]
      exact injective_glaisher_witt (linearIndependent_nd_cd_sd_germs τ z₀) ![I, I, -1]
        (fun i ↦ by fin_cases i <;> simp [I_ne_zero]) ![0, 2, 1] (by decide) rfl rfl rfl
  | doublyHyperbolic =>
      dsimp only [wittNdCdSd]
      exact injective_glaisher_witt (linearIndependent_nd_cd_sd_germs τ z₀) ![1, -I, I]
        (fun i ↦ by fin_cases i <;> simp [I_ne_zero]) ![2, 0, 1] (by decide) rfl rfl rfl

/-- Associative quadratic Casimir vanishes on `wittNdCdSd t τ z₀` for every CK type `t`. -/
theorem assocCasimir_wittNdCdSd_eq_zero (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    assocCasimir ((derivationToEndLieHom ℂ (meromorphicGerms ℂ z₀)).comp (wittNdCdSd t τ z₀)) =
      0 := by
  cases t <;> dsimp only [wittNdCdSd] <;> exact assocCasimir_wittLieHom_eq_zero _ _ _ _ _ _ _

/-- Erratum counterexample for literal Table 4 Row 4 (`CK_ijtp.tex:493`): `[-nd ∂, cd ∂]` equals
`+sd ∂ ≠ -sd ∂`. -/
theorem table4_row4_literal_not_doublyHyperbolic (τ : ℍ) (z₀ : ℂ) :
    ⁅meroWittField z₀ (-ndGerm τ z₀), meroWittField z₀ (cdGerm τ z₀)⁆ ≠
      -(meroWittField z₀ (sdGerm τ z₀)) := by
  have h1 : ⁅meroWittField z₀ ((-1 : ℂ) • ndGerm τ z₀),
      meroWittField z₀ ((1 : ℂ) • cdGerm τ z₀)⁆ = meroWittField z₀ ((1 : ℂ) • sdGerm τ z₀) := by
    rw [bracket_meroWittField, sc_wronskian (wronskian_nd_cd τ z₀) (d := (1 : ℂ)) (by ring)]
  simp only [neg_one_smul, one_smul] at h1; rw [h1]
  intro h
  have hev := congrArg (fun D : Derivation ℂ (meromorphicGerms ℂ z₀)
      (meromorphicGerms ℂ z₀) ↦ D (meromorphicGerms.coordinate z₀)) h
  simp only [meroWittField_apply, neg_apply, meromorphicGerms.derivation_coordinate,
    mul_one] at hev
  have hdiff : (2 : ℂ) • sdGerm τ z₀ = 0 := by
    rw [two_smul]; linear_combination hev
  exact sdGerm_ne_zero τ z₀ ((smul_eq_zero.mp hdiff).resolve_left two_ne_zero)

/-! #### Matrix-to-Witt Isomorphism Chains for Tables 2, 3, 4 -/

/-- Range Lie subalgebra of the `2 × 2` matrix realization for CK type `t` and modulus `k(τ)`. -/
noncomputable def matrixRange (t : CKType) (τ : ℍ) :
    LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  match t with
  | .elliptic => (matrixRepElliptic τ.jacobiModulus τ.jacobiCompModulus
      τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ)).range
  | .hyperbolic => (matrixRepHyperbolic τ.jacobiModulus τ.jacobiCompModulus
      τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ)).range
  | .coHyperbolic => (matrixRepCoHyperbolic τ.jacobiModulus τ.jacobiCompModulus
      τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ)).range
  | .doublyHyperbolic => (matrixRepDoublyHyperbolic τ.jacobiModulus τ.jacobiCompModulus
      τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ)).range

/-- Lie isomorphism from `NormalizedCKLie ℂ t` onto `matrixRange t τ`. -/
noncomputable def matrixEquiv (t : CKType) (τ : ℍ) :
    NormalizedCKLie ℂ t ≃ₗ⁅ℂ⁆ matrixRange t τ :=
  match t with
  | .elliptic => LieEquiv.ofInjective _ (injective_matrixRepElliptic _ _ _ _)
  | .hyperbolic => LieEquiv.ofInjective _ (injective_matrixRepHyperbolic _ _ _ _)
  | .coHyperbolic => LieEquiv.ofInjective _ (injective_matrixRepCoHyperbolic _ _ _ _)
  | .doublyHyperbolic => LieEquiv.ofInjective _ (injective_matrixRepDoublyHyperbolic _ _ _ _)

/-- Matrix-to-Witt isomorphism chain for Table 2 (`{nc, sc, dc}`) across all four CK types. -/
noncomputable def matrixToWittNcScDcEquiv (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    matrixRange t τ ≃ₗ⁅ℂ⁆ (wittNcScDc t τ z₀).range :=
  (matrixEquiv t τ).symm.trans (LieEquiv.ofInjective _ (injective_wittNcScDc t τ z₀))

/-- Matrix-to-Witt isomorphism chain for Table 3 (`{ns, cs, ds}`) across all four CK types. -/
noncomputable def matrixToWittNsCsDsEquiv (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    matrixRange t τ ≃ₗ⁅ℂ⁆ (wittNsCsDs t τ z₀).range :=
  (matrixEquiv t τ).symm.trans (LieEquiv.ofInjective _ (injective_wittNsCsDs t τ z₀))

/-- Matrix-to-Witt isomorphism chain for Table 4 (`{nd, cd, sd}`) across all four CK types. -/
noncomputable def matrixToWittNdCdSdEquiv (t : CKType) (τ : ℍ) (z₀ : ℂ) :
    matrixRange t τ ≃ₗ⁅ℂ⁆ (wittNdCdSd t τ z₀).range :=
  (matrixEquiv t τ).symm.trans (LieEquiv.ofInjective _ (injective_wittNdCdSd t τ z₀))

end GlaisherWittTables
end
end Papers.arxiv_2512_00064
