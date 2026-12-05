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

public import Papers.arxiv_2512_00064.BiorthogonalMatrix
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaRealization
public import TauCeti.Analysis.Meromorphic.Derivation
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Witt Realizations via Jacobi Elliptic Functions and Casimir Vanishing

Section 4.1 (`\label{witt1}`, `CK_ijtp.tex:294-396`) and Witt-realization quadratic Casimir
vanishing in Section 5 (`CK_ijtp.tex:592`) of Chakraborty (`arXiv:2512.00064v1`): `wittField`,
`meroWittField`, `wittLieHom`, `assocCasimir_wittLieHom_eq_zero`, `SatisfiesWittODE` (plus
Eq. (17a) errata counterexample), and four injective `{sn, cn, dn}` realizations with matrix chains.
-/

namespace Papers.arxiv_2512_00064
universe u v
public section
open Complex Filter
open TauCeti (meromorphicGerms)
open scoped Topology UpperHalfPlane

/-! ### General Witt Vector Fields and Lie Homomorphisms -/
section WittGeneral
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]

/-- Witt vector field `f • D` associated to a derivation `D` and element `f : A`. -/
def wittField (D : Derivation R A A) (f : A) : Derivation R A A := f • D
theorem wittField_def (D : Derivation R A A) (f : A) : wittField D f = f • D := by rfl
@[simp] theorem wittField_apply (D : Derivation R A A) (f g : A) :
    wittField D f g = f * D g := by simp [wittField_def]
@[simp] theorem wittField_zero (D : Derivation R A A) : wittField D 0 = 0 := by ext; simp
@[simp] theorem wittField_one (D : Derivation R A A) : wittField D 1 = D := by ext; simp
@[simp] theorem wittField_add (D : Derivation R A A) (f g : A) :
    wittField D (f + g) = wittField D f + wittField D g := by ext; simp [add_mul]
@[simp] theorem wittField_sub (D : Derivation R A A) (f g : A) :
    wittField D (f - g) = wittField D f - wittField D g := by ext; simp [sub_mul]
@[simp] theorem wittField_neg (D : Derivation R A A) (f : A) :
    wittField D (-f) = -wittField D f := by ext; simp
@[simp] theorem wittField_smul (D : Derivation R A A) (r : R) (f : A) :
    wittField D (r • f) = r • wittField D f := by ext; simp [Algebra.smul_def]; ring

/-- Witt commutator formula `[f D, g D] = (f D g - g D f) D` on any commutative `R`-algebra. -/
theorem bracket_wittField (D : Derivation R A A) (f g : A) :
    ⁅wittField D f, wittField D g⁆ = wittField D (f * D g - g * D f) := by
  ext; simp only [Derivation.commutator_apply, wittField_apply, Derivation.leibniz, smul_eq_mul]
  ring

section WittLieHom
variable (D : Derivation R A A) {κ₁ κ₂ : R} (fJ fP₁ fP₂ : A)
  (hJ₁ : fJ * D fP₁ - fP₁ * D fJ = fP₂) (hJ₂ : fJ * D fP₂ - fP₂ * D fJ = -κ₂ • fP₁)
  (h₁₂ : fP₁ * D fP₂ - fP₂ * D fP₁ = κ₁ • fJ)

/-- Universal Witt Lie-algebra homomorphism out of `CayleyKleinLie R κ₁ κ₂`. -/
def wittLieHom : CayleyKleinLie R κ₁ κ₂ →ₗ⁅R⁆ Derivation R A A :=
  liftLieHom (wittField D fJ) (wittField D fP₁) (wittField D fP₂)
    (by rw [bracket_wittField, hJ₁]) (by rw [bracket_wittField, hJ₂, wittField_smul])
    (by rw [bracket_wittField, h₁₂, wittField_smul])
theorem wittLieHom_def : ⇑(wittLieHom D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂) = fun x ↦ x.coordJ • wittField D fJ
    + x.coordP₁ • wittField D fP₁ + x.coordP₂ • wittField D fP₂ :=
  funext fun x ↦ liftLieHom_apply _ _ _ _ _ _ x
theorem wittLieHom_apply (x : CayleyKleinLie R κ₁ κ₂) : wittLieHom D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂ x =
    x.coordJ • wittField D fJ + x.coordP₁ • wittField D fP₁ + x.coordP₂ • wittField D fP₂ :=
  liftLieHom_apply _ _ _ _ _ _ x
@[simp] theorem wittLieHom_genJ :
    wittLieHom D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂ genJ = wittField D fJ := by simp [wittLieHom_apply]
@[simp] theorem wittLieHom_genP₁ :
    wittLieHom D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂ genP₁ = wittField D fP₁ := by simp [wittLieHom_apply]
@[simp] theorem wittLieHom_genP₂ :
    wittLieHom D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂ genP₂ = wittField D fP₂ := by simp [wittLieHom_apply]
end WittLieHom

/-- Linear independence of `f` lifts to `wittField D` whenever `D u = 1`. -/
theorem linearIndependent_wittField_of_deriv_eq_one {ι : Type*} (D : Derivation R A A)
    {u : A} (hu : D u = 1) {f : ι → A} (hli : LinearIndependent R f) :
    LinearIndependent R (fun i ↦ wittField D (f i)) := by
  rw [linearIndependent_iff'] at hli ⊢; intro s c hc; apply hli s c
  simpa [Finset.sum_apply, hu] using congrArg (fun der : Derivation R A A ↦ der u) hc

/-- Injectivity of `wittLieHom` when `fJ, fP₁, fP₂` are linearly independent and `D u = 1`. -/
theorem injective_wittLieHom_of_deriv_eq_one (D : Derivation R A A) {u : A} (hu : D u = 1)
    {κ₁ κ₂ : R} (fJ fP₁ fP₂ : A) (hJ₁ : fJ * D fP₁ - fP₁ * D fJ = fP₂)
    (hJ₂ : fJ * D fP₂ - fP₂ * D fJ = -κ₂ • fP₁) (h₁₂ : fP₁ * D fP₂ - fP₂ * D fP₁ = κ₁ • fJ)
    (hli : LinearIndependent R ![fJ, fP₁, fP₂]) :
    Function.Injective (wittLieHom D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂) := by
  apply injective_liftLieHom_of_linearIndependent
  convert linearIndependent_wittField_of_deriv_eq_one D hu hli using 1; ext i; fin_cases i <;> rfl
end WittGeneral

/-! ### Universal Vanishing of Associative Quadratic Casimirs on Witt Realizations -/
section WittCasimir
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical Lie-algebra inclusion `Derivation R A A →ₗ⁅R⁆ Module.End R A`. -/
def derivationToEndLieHom (R : Type u) [CommRing R] (A : Type v) [CommRing A] [Algebra R A] :
    Derivation R A A →ₗ⁅R⁆ Module.End R A where
  toFun D := (D : A →ₗ[R] A)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := Derivation.commutator_coe_linear_map
theorem derivationToEndLieHom_def (R : Type u) [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] : ⇑(derivationToEndLieHom R A) = fun D : Derivation R A A ↦ (D : A →ₗ[R] A) :=
  by rfl
@[simp] theorem derivationToEndLieHom_apply {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    [Algebra R A] (D : Derivation R A A) (a : A) : derivationToEndLieHom R A D a = D a := by rfl

section WittCasimirVanish
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
  (D : Derivation R A A) {κ₁ κ₂ : R} (fJ fP₁ fP₂ : A)
  (hJ₁ : fJ * D fP₁ - fP₁ * D fJ = fP₂) (hJ₂ : fJ * D fP₂ - fP₂ * D fJ = -κ₂ • fP₁)
  (h₁₂ : fP₁ * D fP₂ - fP₂ * D fP₁ = κ₁ • fJ)
private lemma wittField_end_sq_apply (f u : A) :
    ((derivationToEndLieHom R A (wittField D f)) ^ 2) u = f ^ 2 * D (D u) + (f * D f) * D u := by
  simp only [sq, mul_apply_eq_comp, derivationToEndLieHom_apply, wittField_apply,
    Derivation.leibniz, smul_eq_mul]; ring
include hJ₁ hJ₂ h₁₂

/-- Universal quadratic identity `κ₂ • fP₁² + fP₂² + κ₁ • fJ² = 0` for any Witt realization. -/
theorem witt_quad_invariant_eq_zero : κ₂ • fP₁ ^ 2 + fP₂ ^ 2 + κ₁ • fJ ^ 2 = 0 := by
  simp only [Algebra.smul_def, map_neg] at hJ₂ h₁₂ ⊢
  linear_combination -fP₂ * hJ₁ + fP₁ * hJ₂ - fJ * h₁₂
/-- Derivative partner `κ₂ • (fP₁ D fP₁) + fP₂ D fP₂ + κ₁ • (fJ D fJ) = 0`. -/
theorem witt_deriv_quad_invariant_eq_zero :
    κ₂ • (fP₁ * D fP₁) + fP₂ * D fP₂ + κ₁ • (fJ * D fJ) = 0 := by
  simp only [Algebra.smul_def, map_neg] at hJ₂ h₁₂ ⊢
  linear_combination -(D fP₂) * hJ₁ + (D fP₁) * hJ₂ - (D fJ) * h₁₂
/-- Universal vanishing of the associative quadratic Casimir on every Witt realization. -/
theorem assocCasimir_wittLieHom_eq_zero : assocCasimir
    ((derivationToEndLieHom R A).comp (wittLieHom D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂)) = 0 := by
  rw [assocCasimir_def]; ext u
  have hq := witt_quad_invariant_eq_zero D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂
  have hd := witt_deriv_quad_invariant_eq_zero D fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂
  simp only [LieHom.comp_apply, wittLieHom_genJ, wittLieHom_genP₁, wittLieHom_genP₂,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, wittField_end_sq_apply]
  simp only [Algebra.smul_def] at hq hd ⊢; linear_combination D (D u) * hq + D u * hd
end WittCasimirVanish
end WittCasimir

/-! ### Meromorphic Witt Fields and Jacobi Elliptic Germs -/
section MeroGerms
open TauCeti.meromorphicGerms (coe_mk mk_eq_mk_iff mk_zero mk_one mk_add mk_mul mk_smul
  derivation_mk derivation_coordinate)

private lemma mk_neg {a : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f a) :
    meromorphicGerms.mk (-f) hf.neg = -meromorphicGerms.mk f hf :=
  Subtype.ext (by rw [coe_mk, Subring.coe_neg, coe_mk]; rfl)

/-- Witt vector field `f d/dz` on `TauCeti.meromorphicGerms ℂ z₀`. -/
noncomputable def meroWittField (z₀ : ℂ) (f : meromorphicGerms ℂ z₀) :
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  wittField meromorphicGerms.derivation f
theorem meroWittField_def (z₀ : ℂ) (f : meromorphicGerms ℂ z₀) :
    meroWittField z₀ f = wittField meromorphicGerms.derivation f := by rfl
@[simp] theorem meroWittField_apply (z₀ : ℂ) (f g : meromorphicGerms ℂ z₀) :
    meroWittField z₀ f g = f * meromorphicGerms.derivation g := wittField_apply _ f g
theorem meroWittField_mk (z₀ : ℂ) {f g : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hg : MeromorphicAt g z₀) : meroWittField z₀ (meromorphicGerms.mk f hf)
      (meromorphicGerms.mk g hg) = meromorphicGerms.mk (f * deriv g) (hf.mul hg.deriv) := by
  rw [meroWittField_apply, derivation_mk, ← mk_mul]
theorem bracket_meroWittField (z₀ : ℂ) (f g : meromorphicGerms ℂ z₀) :
    ⁅meroWittField z₀ f, meroWittField z₀ g⁆ =
      meroWittField z₀ (f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f) :=
  bracket_wittField meromorphicGerms.derivation f g
theorem bracket_meroWittField_mk (z₀ : ℂ) {f g : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hg : MeromorphicAt g z₀) :
    ⁅meroWittField z₀ (meromorphicGerms.mk f hf), meroWittField z₀ (meromorphicGerms.mk g hg)⁆ =
      meroWittField z₀ (meromorphicGerms.mk (f * deriv g - g * deriv f)
        ((hf.mul hg.deriv).sub (hg.mul hf.deriv))) := by
  rw [bracket_meroWittField, derivation_mk, derivation_mk, sub_eq_add_neg, ← mk_mul, ← mk_mul,
    ← mk_neg, ← mk_add]; congr 2

private lemma mk_ne_zero_of_eventually {z₀ : ℂ} {f : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hne : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0) : meromorphicGerms.mk f hf ≠ 0 := by
  intro h; rw [← mk_zero, mk_eq_mk_iff] at h; obtain ⟨z, h1, h2⟩ := (hne.and h).exists; exact h1 h2
private lemma mk_eq_of_regular {τ : ℍ} {z₀ : ℂ} {f g : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hg : MeromorphicAt g z₀) (h : ∀ z, τ.IsRegularJacobiPoint z → f z = g z) :
    meromorphicGerms.mk f hf = meromorphicGerms.mk g hg :=
  mk_eq_mk_iff.mpr <| (τ.eventually_isRegularJacobiPoint z₀).mono h

/-- Meromorphic germ of `τ.jacobiSn` at `z₀`. -/
noncomputable def snGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ :=
  meromorphicGerms.mk τ.jacobiSn (τ.meromorphicAt_jacobiSn z₀)
/-- Meromorphic germ of `τ.jacobiCn` at `z₀`. -/
noncomputable def cnGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ :=
  meromorphicGerms.mk τ.jacobiCn (τ.meromorphicAt_jacobiCn z₀)
/-- Meromorphic germ of `τ.jacobiDn` at `z₀`. -/
noncomputable def dnGerm (τ : ℍ) (z₀ : ℂ) : meromorphicGerms ℂ z₀ :=
  meromorphicGerms.mk τ.jacobiDn (τ.meromorphicAt_jacobiDn z₀)
theorem snGerm_def (τ : ℍ) (z₀ : ℂ) :
    snGerm τ z₀ = meromorphicGerms.mk τ.jacobiSn (τ.meromorphicAt_jacobiSn z₀) := by rfl
theorem cnGerm_def (τ : ℍ) (z₀ : ℂ) :
    cnGerm τ z₀ = meromorphicGerms.mk τ.jacobiCn (τ.meromorphicAt_jacobiCn z₀) := by rfl
theorem dnGerm_def (τ : ℍ) (z₀ : ℂ) :
    dnGerm τ z₀ = meromorphicGerms.mk τ.jacobiDn (τ.meromorphicAt_jacobiDn z₀) := by rfl
theorem snGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : snGerm τ z₀ ≠ 0 :=
  mk_ne_zero_of_eventually (τ.meromorphicAt_jacobiSn z₀) (τ.eventually_jacobiSn_ne_zero z₀)
theorem cnGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : cnGerm τ z₀ ≠ 0 :=
  mk_ne_zero_of_eventually (τ.meromorphicAt_jacobiCn z₀) (τ.eventually_jacobiCn_ne_zero z₀)
theorem dnGerm_ne_zero (τ : ℍ) (z₀ : ℂ) : dnGerm τ z₀ ≠ 0 :=
  mk_ne_zero_of_eventually (τ.meromorphicAt_jacobiDn z₀) (τ.eventually_jacobiDn_ne_zero z₀)
@[simp] theorem derivation_snGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (snGerm τ z₀) = cnGerm τ z₀ * dnGerm τ z₀ := by
  rw [snGerm_def, cnGerm_def, dnGerm_def, derivation_mk, ← mk_mul]
  exact mk_eq_of_regular _ _ fun z hz ↦ (τ.hasDerivAt_jacobiSn hz).deriv
@[simp] theorem derivation_cnGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (cnGerm τ z₀) = -(snGerm τ z₀ * dnGerm τ z₀) := by
  rw [snGerm_def, cnGerm_def, dnGerm_def, derivation_mk, ← mk_mul, ← mk_neg]
  exact mk_eq_of_regular _ _ fun z hz ↦ by
    simpa [neg_mul] using (τ.hasDerivAt_jacobiCn hz).deriv
@[simp] theorem derivation_dnGerm (τ : ℍ) (z₀ : ℂ) :
    meromorphicGerms.derivation (dnGerm τ z₀) =
      -(τ.jacobiModulus ^ 2 • (snGerm τ z₀ * cnGerm τ z₀)) := by
  rw [dnGerm_def, snGerm_def, cnGerm_def, derivation_mk, ← mk_mul, ← mk_smul, ← mk_neg]
  exact mk_eq_of_regular _ _ fun z hz ↦ by
    simpa [smul_eq_mul, mul_assoc, neg_mul] using (τ.hasDerivAt_jacobiDn hz).deriv
theorem snGerm_sq_add_cnGerm_sq (τ : ℍ) (z₀ : ℂ) : snGerm τ z₀ ^ 2 + cnGerm τ z₀ ^ 2 = 1 := by
  rw [snGerm_def, cnGerm_def, sq, sq, ← mk_mul, ← mk_mul, ← mk_add, ← mk_one]
  exact mk_eq_of_regular _ _ fun z hz ↦ by simpa [sq] using τ.jacobiSn_sq_add_jacobiCn_sq hz
theorem dnGerm_sq_add_k_sq_mul_snGerm_sq (τ : ℍ) (z₀ : ℂ) :
    dnGerm τ z₀ ^ 2 + τ.jacobiModulus ^ 2 • snGerm τ z₀ ^ 2 = 1 := by
  rw [dnGerm_def, snGerm_def, sq (meromorphicGerms.mk τ.jacobiDn _),
    sq (meromorphicGerms.mk τ.jacobiSn _), ← mk_mul, ← mk_mul, ← mk_smul, ← mk_add, ← mk_one]
  exact mk_eq_of_regular _ _ fun z hz ↦ by
    simpa [sq, smul_eq_mul] using τ.jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq hz
theorem dnGerm_sq_sub_k_sq_mul_cnGerm_sq (τ : ℍ) (z₀ : ℂ) :
    dnGerm τ z₀ ^ 2 - τ.jacobiModulus ^ 2 • cnGerm τ z₀ ^ 2 =
      τ.jacobiCompModulus ^ 2 • (1 : meromorphicGerms ℂ z₀) := by
  have h1 := snGerm_sq_add_cnGerm_sq τ z₀; have h2 := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀
  have hkA : algebraMap ℂ (meromorphicGerms ℂ z₀) (τ.jacobiModulus ^ 2) +
      algebraMap ℂ (meromorphicGerms ℂ z₀) (τ.jacobiCompModulus ^ 2) = 1 := by
    rw [← map_add, τ.jacobiModulus_sq_add_jacobiCompModulus_sq, map_one]
  simp only [Algebra.smul_def] at h2 ⊢
  linear_combination h2 - algebraMap ℂ _ (τ.jacobiModulus ^ 2) * h1 - hkA

private lemma linearIndependent_of_jacobiODE {A : Type*} [Field A] [Algebra ℂ A]
    (D : Derivation ℂ A A) {k k' : ℂ} (hk' : k' ≠ 0) (hk : k ^ 2 + k' ^ 2 = 1)
    {S C Δ : A} (hS : S ≠ 0) (hC : C ≠ 0) (hΔ : Δ ≠ 0)
    (hSC : S ^ 2 + C ^ 2 = 1) (hΔS : Δ ^ 2 + (k ^ 2) • S ^ 2 = 1)
    (hdS : D S = C * Δ) (hdC : D C = -S * Δ) (hdΔ : D Δ = -(k ^ 2) • (S * C)) :
    ∀ a b c : ℂ, a • S + b • C + c • Δ = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c hlin; let ι := algebraMap ℂ A; have hinj := RingHom.injective ι
  have hd0 := congrArg D hlin
  rw [map_add, map_add, Derivation.map_smul, Derivation.map_smul, Derivation.map_smul,
    hdS, hdC, hdΔ, map_zero] at hd0
  simp only [Algebra.smul_def, map_neg, map_pow] at hlin hd0 hΔS
  let P : ℂ := b ^ 2 - a ^ 2 - c ^ 2 * k ^ 2; let Q : ℂ := a * b
  have hpq : ι P * (S * C) = ι Q * (C ^ 2 - S ^ 2) := by
    apply sub_eq_zero.mp; simp only [P, Q, ι, map_sub, map_mul, map_pow]
    linear_combination ι c * hd0 - (ι a * C - ι b * S) * hlin
  have hd1 := congrArg D (sub_eq_zero.mpr hpq)
  rw [map_zero, map_sub, ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul,
    Derivation.map_smul, show D (S * C) = (C ^ 2 - S ^ 2) * Δ by
      rw [D.leibniz, hdS, hdC, smul_eq_mul, smul_eq_mul]; ring,
    show D (C ^ 2 - S ^ 2) = -4 * (S * C) * Δ by
      rw [map_sub, sq, sq, D.leibniz, D.leibniz, hdC, hdS, smul_eq_mul, smul_eq_mul]; ring] at hd1
  simp only [Algebra.smul_def] at hd1
  have hpq' : ι P * (C ^ 2 - S ^ 2) + 4 * ι Q * (S * C) = 0 :=
    (mul_eq_zero.mp (by linear_combination hd1 : (_ * Δ) = 0)).resolve_right hΔ
  have hp2q2 : P ^ 2 + 4 * Q ^ 2 = 0 := hinj <| by
    have hm : ι (P ^ 2 + 4 * Q ^ 2) * (S * C) = 0 := by
      simp only [ι, map_add, map_mul, map_pow, map_ofNat]
      linear_combination ι P * hpq + ι Q * hpq'
    simpa only [map_zero] using (mul_eq_zero.mp hm).resolve_right (mul_ne_zero hS hC)
  have hQ : Q = 0 := sq_eq_zero_iff.mp <| hinj <| by
    have h1 : ι P ^ 2 + 4 * ι Q ^ 2 = 0 := by
      simpa only [ι, map_add, map_mul, map_pow, map_ofNat, map_zero] using congrArg ι hp2q2
    simpa only [map_pow, map_zero] using (by linear_combination (S ^ 2 * C ^ 2) * h1 -
      (ι P * (S * C) + ι Q * (C ^ 2 - S ^ 2)) * hpq - ι Q ^ 2 * (S ^ 2 + C ^ 2 + 1) * hSC :
      ι Q ^ 2 = 0)
  have hP : P = 0 := sq_eq_zero_iff.mp (by linear_combination hp2q2 - 4 * Q * hQ)
  rcases mul_eq_zero.mp hQ with ha | hb
  · have hck : ι (c ^ 2 * k' ^ 2) = 0 := by
      have h1 : ι (b ^ 2 - c ^ 2 * k ^ 2) = ι 0 := congrArg ι <|
        show b ^ 2 - c ^ 2 * k ^ 2 = 0 by dsimp [P] at hP; rw [ha] at hP; linear_combination hP
      have h2 : ι (k ^ 2 + k' ^ 2 - 1) = ι 0 :=
        congrArg ι (show k ^ 2 + k' ^ 2 - 1 = 0 by linear_combination hk)
      simp only [ι, map_sub, map_add, map_mul, map_pow, map_one, map_zero] at h1 h2 ⊢
      rw [ha, map_zero, zero_mul, zero_add] at hlin
      linear_combination -(ι b * C - ι c * Δ) * hlin + C ^ 2 * h1 +
        ι c ^ 2 * (h2 - hΔS + ι k ^ 2 * hSC)
    have hc : c = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hinj (by simpa using hck))).resolve_right
      (pow_ne_zero 2 hk'))
    simp only [ha, hc, map_zero, zero_mul, zero_add, add_zero] at hlin
    exact ⟨ha, hinj (by simpa using (mul_eq_zero.mp hlin).resolve_right hC), hc⟩
  · have hc2 : ι c ^ 2 = 0 := by
      have h1 : ι (a ^ 2 + c ^ 2 * k ^ 2) = ι 0 := congrArg ι <|
        show a ^ 2 + c ^ 2 * k ^ 2 = 0 by dsimp [P] at hP; rw [hb] at hP; linear_combination -hP
      simp only [ι, map_add, map_mul, map_pow, map_zero] at h1
      rw [hb, map_zero, zero_mul, add_zero] at hlin
      linear_combination -(ι a * S - ι c * Δ) * hlin + S ^ 2 * h1 - ι c ^ 2 * hΔS
    have hc : c = 0 := sq_eq_zero_iff.mp (hinj (by simpa using hc2))
    simp only [hb, hc, map_zero, zero_mul, add_zero] at hlin
    exact ⟨hinj (by simpa using (mul_eq_zero.mp hlin).resolve_right hS), hb, hc⟩

/-- Linear independence of `snGerm τ z₀, cnGerm τ z₀, dnGerm τ z₀` over `ℂ`. -/
theorem linearIndependent_sn_cn_dn_germs (τ : ℍ) (z₀ : ℂ) :
    LinearIndependent ℂ ![snGerm τ z₀, cnGerm τ z₀, dnGerm τ z₀] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  obtain ⟨h0, h1, h2⟩ := linearIndependent_of_jacobiODE meromorphicGerms.derivation
    (UpperHalfPlane.jacobiCompModulus_ne_zero τ) τ.jacobiModulus_sq_add_jacobiCompModulus_sq
    (snGerm_ne_zero τ z₀) (cnGerm_ne_zero τ z₀) (dnGerm_ne_zero τ z₀)
    (snGerm_sq_add_cnGerm_sq τ z₀) (dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀)
    (derivation_snGerm τ z₀) (by rw [derivation_cnGerm, neg_mul])
    (by rw [derivation_dnGerm, neg_smul]) (c 0) (c 1) (c 2)
    (by simpa [Fin.sum_univ_three, add_assoc] using hc)
  intro i; fin_cases i <;> [exact h0; exact h1; exact h2]

/-! ### Coupled Nonlinear ODEs and Elliptic Function Identities -/
section CoupledODE
variable {A : Type v} [CommRing A] [Algebra ℂ A]

/-- Coupled nonlinear ODE system `D f₁ + l₁ f₂ f₃ = 0`, `D f₂ + l₂ f₁ f₃ = 0`,
`D f₃ + l₃ f₂ f₁ = 0`. -/
def SatisfiesWittODE (D : Derivation ℂ A A) (l₁ l₂ l₃ : ℂ) (f₁ f₂ f₃ : A) : Prop :=
  D f₁ + l₁ • (f₂ * f₃) = 0 ∧ D f₂ + l₂ • (f₁ * f₃) = 0 ∧ D f₃ + l₃ • (f₂ * f₁) = 0
theorem satisfiesWittODE_def (D : Derivation ℂ A A) (l₁ l₂ l₃ : ℂ) (f₁ f₂ f₃ : A) :
    SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃ = (D f₁ + l₁ • (f₂ * f₃) = 0 ∧
      D f₂ + l₂ • (f₁ * f₃) = 0 ∧ D f₃ + l₃ • (f₂ * f₁) = 0) := by rfl
@[simp] theorem satisfiesWittODE_iff (D : Derivation ℂ A A) (l₁ l₂ l₃ : ℂ) (f₁ f₂ f₃ : A) :
    SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃ ↔ D f₁ + l₁ • (f₂ * f₃) = 0 ∧
      D f₂ + l₂ • (f₁ * f₃) = 0 ∧ D f₃ + l₃ • (f₂ * f₁) = 0 := Iff.rfl

private lemma deriv_firstIntegral_aux (D : Derivation ℂ A A) {a b : ℂ} {x y z : A}
    (hx : D x + a • (y * z) = 0) (hy : D y + b • (x * z) = 0) : D (a • y ^ 2 - b • x ^ 2) = 0 := by
  have hsq (u : A) : D (u ^ 2) = 2 * u * D u := by rw [sq, D.leibniz, smul_eq_mul]; ring
  rw [map_sub, Derivation.map_smul, Derivation.map_smul, hsq, hsq]
  simp only [Algebra.smul_def] at hx hy ⊢
  linear_combination 2 * algebraMap ℂ A a * y * hy - 2 * algebraMap ℂ A b * x * hx
theorem derivation_firstIntegral₁ {D : Derivation ℂ A A} {l₁ l₂ l₃ : ℂ} {f₁ f₂ f₃ : A}
    (h : SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃) : D (l₁ • f₂ ^ 2 - l₂ • f₁ ^ 2) = 0 :=
  deriv_firstIntegral_aux D h.1 h.2.1
theorem derivation_firstIntegral₂ {D : Derivation ℂ A A} {l₁ l₂ l₃ : ℂ} {f₁ f₂ f₃ : A}
    (h : SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃) : D (l₂ • f₃ ^ 2 - l₃ • f₂ ^ 2) = 0 :=
  deriv_firstIntegral_aux D (by rw [mul_comm]; exact h.2.1) h.2.2
theorem derivation_firstIntegral₃ {D : Derivation ℂ A A} {l₁ l₂ l₃ : ℂ} {f₁ f₂ f₃ : A}
    (h : SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃) : D (l₁ • f₃ ^ 2 - l₃ • f₁ ^ 2) = 0 :=
  deriv_firstIntegral_aux D (by rw [mul_comm]; exact h.1) (by rw [mul_comm]; exact h.2.2)

/-- Existence of constant-derivative first integrals for any solution of `SatisfiesWittODE`. -/
theorem wittODE_firstIntegrals {D : Derivation ℂ A A} {l₁ l₂ l₃ : ℂ} {f₁ f₂ f₃ : A}
    (h : SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃) :
    ∃ c₁ c₂ c₃ : A, D c₁ = 0 ∧ D c₂ = 0 ∧ D c₃ = 0 ∧ l₁ • f₂ ^ 2 - l₂ • f₁ ^ 2 = c₁ ∧
      l₂ • f₃ ^ 2 - l₃ • f₂ ^ 2 = c₂ ∧ l₁ • f₃ ^ 2 - l₃ • f₁ ^ 2 = c₃ :=
  ⟨_, _, _, derivation_firstIntegral₁ h, derivation_firstIntegral₂ h,
    derivation_firstIntegral₃ h, rfl, rfl, rfl⟩

/-- Normalized first integrals force `l₁ + l₂ + l₃ = 0` whenever `A` is nontrivial. -/
theorem lambda_sum_eq_zero_of_firstIntegrals [Nontrivial A] {l₁ l₂ l₃ : ℂ} {f₁ f₂ f₃ : A}
    (h₁ : l₁ • f₂ ^ 2 - l₂ • f₁ ^ 2 = -1) (h₂ : l₂ • f₃ ^ 2 - l₃ • f₂ ^ 2 = -1)
    (h₃ : l₁ • f₃ ^ 2 - l₃ • f₁ ^ 2 = 1) : l₁ + l₂ + l₃ = 0 := by
  simp only [Algebra.smul_def] at h₁ h₂ h₃
  exact RingHom.injective (algebraMap ℂ A) <| by
    rw [map_add, map_add, map_zero]
    linear_combination algebraMap ℂ A l₃ * h₁ + algebraMap ℂ A l₁ * h₂ - algebraMap ℂ A l₂ * h₃

section WittLieHomOfODE
variable (D : Derivation ℂ A A) {l₁ l₂ l₃ : ℂ} {f₁ f₂ f₃ : A}
  (hode : SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃) (h₁ : l₁ • f₂ ^ 2 - l₂ • f₁ ^ 2 = -1)
  (h₂ : l₂ • f₃ ^ 2 - l₃ • f₂ ^ 2 = -1) (h₃ : l₁ • f₃ ^ 2 - l₃ • f₁ ^ 2 = 1)
include hode h₁ h₂ h₃

/-- Elliptic CK Witt realization from a normalized solution `(f₁, f₂, f₃)` of `SatisfiesWittODE`,
mapping `(J, P₁, P₂) ↦ (f₁ D, f₃ D, f₂ D)`. -/
def wittLieHomOfODE : NormalizedCKLie ℂ .elliptic →ₗ⁅ℂ⁆ Derivation ℂ A A :=
  wittLieHom D f₁ f₃ f₂
    (by obtain ⟨ha, _, hc⟩ := hode; simp only [Algebra.smul_def] at ha hc h₃
        linear_combination f₁ * hc - f₃ * ha + f₂ * h₃)
    (by obtain ⟨ha, hb, _⟩ := hode; rw [CKType.coeff₂_eq_intCast, CKType.κ₂_elliptic, Int.cast_one]
        simp only [Algebra.smul_def, map_neg, map_one] at ha hb h₁ ⊢
        linear_combination f₁ * hb - f₂ * ha + f₃ * h₁)
    (by obtain ⟨_, hb, hc⟩ := hode; rw [CKType.coeff₁_eq_intCast, CKType.κ₁_elliptic, Int.cast_one]
        simp only [Algebra.smul_def, map_one] at hb hc h₂ ⊢
        linear_combination f₃ * hb - f₂ * hc - f₁ * h₂)
theorem wittLieHomOfODE_apply (x : NormalizedCKLie ℂ .elliptic) :
    wittLieHomOfODE D hode h₁ h₂ h₃ x =
      x.coordJ • wittField D f₁ + x.coordP₁ • wittField D f₃ + x.coordP₂ • wittField D f₂ :=
  wittLieHom_apply _ _ _ _ _ _ _ x
theorem wittLieHomOfODE_genJ :
    wittLieHomOfODE D hode h₁ h₂ h₃ genJ = wittField D f₁ := by rw [wittLieHomOfODE_apply]; simp
theorem wittLieHomOfODE_genP₁ :
    wittLieHomOfODE D hode h₁ h₂ h₃ genP₁ = wittField D f₃ := by rw [wittLieHomOfODE_apply]; simp
theorem wittLieHomOfODE_genP₂ :
    wittLieHomOfODE D hode h₁ h₂ h₃ genP₂ = wittField D f₂ := by rw [wittLieHomOfODE_apply]; simp
end WittLieHomOfODE

private lemma smul_mul_smul_alg (c₁ c₂ : ℂ) (x y : A) :
    (c₁ • x) * (c₂ • y) = (c₁ * c₂) • (x * y) := by simp only [Algebra.smul_def, map_mul]; ring
private lemma smul_sq_alg (c : ℂ) (x : A) : (c • x) ^ 2 = (c ^ 2) • (x ^ 2) := by
  simp only [sq, smul_mul_smul_alg]

section WittODEReduced
variable {D : Derivation ℂ A A} {l₁ l₂ l₃ s : ℂ} {f₁ f₂ f₃ g₁ g₂ g₃ : A}
  (hode : SatisfiesWittODE D l₁ l₂ l₃ f₁ f₂ f₃) (h₁ : l₁ • f₂ ^ 2 - l₂ • f₁ ^ 2 = -1)
  (h₂ : l₂ • f₃ ^ 2 - l₃ • f₂ ^ 2 = -1) (h₃ : l₁ • f₃ ^ 2 - l₃ • f₁ ^ 2 = 1)
  (hs0 : s ≠ 0) (hs : s ^ 2 = l₂)
  (hf₁ : f₁ = s⁻¹ • g₁) (hf₂ : f₂ = Complex.I • g₂) (hf₃ : f₃ = (-Complex.I * s⁻¹) • g₃)
include hode h₁ h₂ h₃ hs0 hs hf₁ hf₂ hf₃

/-- Derivative and quadratic relations for `(g₁, g₂, g₃)` under `f₁ = s⁻¹ g₁`, `f₂ = i g₂`,
`f₃ = -i s⁻¹ g₃` with `s² = l₂ ≠ 0`. -/
theorem wittODE_g_system :
    (D g₁ = -l₁ • (g₂ * g₃) ∧ D g₂ = g₁ * g₃ ∧ D g₃ = l₃ • (g₁ * g₂)) ∧
      (g₁ ^ 2 = 1 - l₁ • g₂ ^ 2 ∧ g₃ ^ 2 = 1 + l₃ • g₂ ^ 2 ∧
        l₁ • g₃ ^ 2 + l₃ • g₁ ^ 2 = -(l₂ • (1 : A))) := by
  obtain ⟨ha, hb, hc⟩ := hode; subst hf₁; subst hf₂; subst hf₃; let ι := algebraMap ℂ A
  have hsA : ι s * ι s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  have hs2 : ι l₂ * ι s⁻¹ ^ 2 = 1 := by
    rw [← hs, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hs0, one_pow, map_one]
  have hI : ι I ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
  rw [Derivation.map_smul, smul_mul_smul_alg, smul_smul] at ha hb hc
  simp only [smul_sq_alg, smul_smul] at h₁ h₂ h₃
  simp only [Algebra.smul_def, map_neg, map_mul, map_pow] at ha hb hc h₁ h₂ h₃ ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linear_combination ι s * ha - (D g₁ - ι l₁ * ι I ^ 2 * (g₂ * g₃)) * hsA + ι l₁ * (g₂ * g₃) * hI
  · linear_combination -ι I * hb + (D g₂ - ι l₂ * ι s⁻¹ ^ 2 * (g₁ * g₃)) * hI + (g₁ * g₃) * hs2
  · linear_combination ι I * ι s * hc +
      (ι s * ι s⁻¹ * D g₃ - ι l₃ * ι s * ι s⁻¹ * (g₁ * g₂)) * hI - (D g₃ - ι l₃ * (g₁ * g₂)) * hsA
  · linear_combination -h₁ - g₁ ^ 2 * hs2 + ι l₁ * g₂ ^ 2 * hI
  · linear_combination -h₂ + (ι l₂ * ι s⁻¹ ^ 2 * g₃ ^ 2 - ι l₃ * g₂ ^ 2) * hI - g₃ ^ 2 * hs2
  · linear_combination -ι l₂ * h₃ + ι l₁ * ι l₂ * ι s⁻¹ ^ 2 * g₃ ^ 2 * hI -
      (ι l₁ * g₃ ^ 2 + ι l₃ * g₁ ^ 2) * hs2

theorem wittODE_sq_eq13 : (D g₂) ^ 2 = (1 - l₁ • g₂ ^ 2) * (1 + l₃ • g₂ ^ 2) := by
  obtain ⟨⟨_, hdg₂, _⟩, hg₁, hg₃, _⟩ := wittODE_g_system hode h₁ h₂ h₃ hs0 hs hf₁ hf₂ hf₃
  rw [hdg₂, mul_pow, hg₁, hg₃]
theorem wittODE_sq_eq15 : (D g₁) ^ 2 = (l₂ • (1 : A) + l₃ • g₁ ^ 2) * (g₁ ^ 2 - 1) := by
  obtain ⟨⟨hdg₁, _, _⟩, hg₁, _, hg₃₁⟩ := wittODE_g_system hode h₁ h₂ h₃ hs0 hs hf₁ hf₂ hf₃
  rw [hdg₁, smul_sq_alg, neg_sq, mul_pow, sq, ← smul_mul_smul_alg,
    show l₁ • g₂ ^ 2 = 1 - g₁ ^ 2 by linear_combination hg₁,
    show l₁ • g₃ ^ 2 = -(l₂ • (1 : A) + l₃ • g₁ ^ 2) by linear_combination hg₃₁]; ring
theorem wittODE_sq_eq16 : (D g₃) ^ 2 = (l₂ • (1 : A) + l₁ • g₃ ^ 2) * (1 - g₃ ^ 2) := by
  obtain ⟨⟨_, _, hdg₃⟩, _, hg₃, hg₃₁⟩ := wittODE_g_system hode h₁ h₂ h₃ hs0 hs hf₁ hf₂ hf₃
  rw [hdg₃, smul_sq_alg, mul_pow, sq, ← smul_mul_smul_alg,
    show l₃ • g₂ ^ 2 = g₃ ^ 2 - 1 by linear_combination -hg₃,
    show l₃ • g₁ ^ 2 = -(l₂ • (1 : A) + l₁ • g₃ ^ 2) by linear_combination hg₃₁]; ring
end WittODEReduced

/-- Repaired squared elliptic ODEs for `(l₁, l₂, l₃) = (γ², ω², -1)` with `ω² = 1 - γ² ≠ 0`. -/
theorem wittODE_sq_eq17 {D : Derivation ℂ A A} {γ ω : ℂ} {f₁ f₂ f₃ g₁ g₂ g₃ : A}
    (hode : SatisfiesWittODE D (γ ^ 2) (ω ^ 2) (-1) f₁ f₂ f₃)
    (h₁ : (γ ^ 2) • f₂ ^ 2 - (ω ^ 2) • f₁ ^ 2 = -1)
    (h₂ : (ω ^ 2) • f₃ ^ 2 - (-1 : ℂ) • f₂ ^ 2 = -1)
    (h₃ : (γ ^ 2) • f₃ ^ 2 - (-1 : ℂ) • f₁ ^ 2 = 1) (hω : ω ≠ 0) (hωsq : ω ^ 2 = 1 - γ ^ 2)
    (hf₁ : f₁ = ω⁻¹ • g₁) (hf₂ : f₂ = Complex.I • g₂) (hf₃ : f₃ = (-Complex.I * ω⁻¹) • g₃) :
    (D g₁) ^ 2 = (1 - g₁ ^ 2) * (g₁ ^ 2 + γ ^ 2 • (1 : A) - 1) ∧
      (D g₂) ^ 2 = (1 - g₂ ^ 2) * (1 - γ ^ 2 • g₂ ^ 2) ∧
      (D g₃) ^ 2 = (1 - g₃ ^ 2) * (γ ^ 2 • g₃ ^ 2 + (1 - γ ^ 2) • (1 : A)) := by
  have he13 := wittODE_sq_eq13 hode h₁ h₂ h₃ hω rfl hf₁ hf₂ hf₃
  have he15 := wittODE_sq_eq15 hode h₁ h₂ h₃ hω rfl hf₁ hf₂ hf₃
  have he16 := wittODE_sq_eq16 hode h₁ h₂ h₃ hω rfl hf₁ hf₂ hf₃
  rw [hωsq] at he15 he16
  simp only [Algebra.smul_def, map_sub, map_one, map_neg] at he13 he15 he16 ⊢
  exact ⟨by linear_combination he15, by linear_combination he13, by linear_combination he16⟩

/-- Errata counterexample on `TauCeti.meromorphicGerms ℂ z₀`: `g₁ = -dnGerm τ z₀` satisfies
`(D g₁)² = (1 - g₁²)(g₁² + k² - 1)` and fails `(1 - g₁²)(g₁² - k² + 1)`. -/
theorem eq17a_errata_counterexample_germ (τ : ℍ) (z₀ : ℂ) :
    let g₁ : meromorphicGerms ℂ z₀ := -dnGerm τ z₀; let k : ℂ := τ.jacobiModulus
    let D := meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)
    (D g₁) ^ 2 = (1 - g₁ ^ 2) * (g₁ ^ 2 + k ^ 2 • (1 : meromorphicGerms ℂ z₀) - 1) ∧
      (D g₁) ^ 2 ≠ (1 - g₁ ^ 2) * (g₁ ^ 2 - k ^ 2 • (1 : meromorphicGerms ℂ z₀) + 1) := by
  intro g₁ k D
  have hdn : dnGerm τ z₀ ^ 2 = 1 - k ^ 2 • snGerm τ z₀ ^ 2 := by
    linear_combination dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀
  have heq : (D g₁) ^ 2 = (1 - g₁ ^ 2) * (g₁ ^ 2 + k ^ 2 • (1 : meromorphicGerms ℂ z₀) - 1) := by
    rw [show D g₁ = k ^ 2 • (snGerm τ z₀ * cnGerm τ z₀) by simp [g₁, k, D], smul_sq_alg, mul_pow]
    simp only [g₁, neg_sq]; rw [hdn]; simp only [Algebra.smul_def, map_pow]
    linear_combination algebraMap ℂ _ k ^ 4 * snGerm τ z₀ ^ 2 * snGerm_sq_add_cnGerm_sq τ z₀
  refine ⟨heq, fun hbad ↦ ?_⟩
  have h0 := heq.symm.trans hbad; simp only [g₁, neg_sq] at h0; rw [hdn] at h0
  have hdiff : (k ^ 2 * (2 * k ^ 2 - 2)) • snGerm τ z₀ ^ 2 = 0 := by
    simp only [Algebra.smul_def, map_mul, map_sub, map_pow, map_ofNat] at h0 ⊢
    linear_combination h0
  have hsc := (smul_eq_zero.mp hdiff).resolve_right (pow_ne_zero 2 (snGerm_ne_zero τ z₀))
  exact τ.jacobiCompModulus_ne_zero <| sq_eq_zero_iff.mp (by
    linear_combination τ.jacobiModulus_sq_add_jacobiCompModulus_sq -
      (mul_eq_zero.mp hsc).resolve_left (pow_ne_zero 2 τ.jacobiModulus_ne_zero) / 2)

/-- Pointwise errata counterexample on `ℂ`: at a regular point `z` with `τ.jacobiSn z ≠ 0`,
`g₁ = -τ.jacobiDn` satisfies `(deriv g₁ z)² = (1 - g₁(z)²)(g₁(z)² + k² - 1)` and fails
`(1 - g₁(z)²)(g₁(z)² - k² + 1)`. -/
theorem eq17a_errata_counterexample (τ : ℍ) :
    let g₁ : ℂ → ℂ := fun z ↦ -τ.jacobiDn z; let k : ℂ := τ.jacobiModulus
    ∃ z : ℂ, τ.IsRegularJacobiPoint z ∧ τ.jacobiSn z ≠ 0 ∧
      (deriv g₁ z) ^ 2 = (1 - g₁ z ^ 2) * (g₁ z ^ 2 + k ^ 2 - 1) ∧
      (deriv g₁ z) ^ 2 ≠ (1 - g₁ z ^ 2) * (g₁ z ^ 2 - k ^ 2 + 1) := by
  intro g₁ k
  obtain ⟨z, hz, hsn⟩ :=
    ((τ.eventually_isRegularJacobiPoint 0).and (τ.eventually_jacobiSn_ne_zero 0)).exists
  have hcn : τ.jacobiCn z ^ 2 = 1 - τ.jacobiSn z ^ 2 := by
    linear_combination τ.jacobiSn_sq_add_jacobiCn_sq hz
  have hdn : τ.jacobiDn z ^ 2 = 1 - k ^ 2 * τ.jacobiSn z ^ 2 := by
    linear_combination τ.jacobiDn_sq_add_jacobiModulus_sq_mul_jacobiSn_sq hz
  have heq : (deriv g₁ z) ^ 2 = (1 - g₁ z ^ 2) * (g₁ z ^ 2 + k ^ 2 - 1) := by
    rw [show deriv g₁ z = k ^ 2 * τ.jacobiSn z * τ.jacobiCn z by
      simpa [g₁, k, neg_mul] using (τ.hasDerivAt_jacobiDn hz).neg.deriv]
    dsimp only [g₁]; rw [neg_sq, mul_pow, mul_pow, hdn, hcn]; ring
  refine ⟨z, hz, hsn, heq, fun hbad ↦ ?_⟩
  have h0 := heq.symm.trans hbad; dsimp only [g₁] at h0; rw [neg_sq, hdn] at h0
  have hne : (2 : ℂ) * k ^ 2 * τ.jacobiSn z ^ 2 * τ.jacobiCompModulus ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 τ.jacobiModulus_ne_zero))
      (pow_ne_zero 2 hsn)) (pow_ne_zero 2 τ.jacobiCompModulus_ne_zero)
  exact hne (by linear_combination -h0 +
    2 * k ^ 2 * τ.jacobiSn z ^ 2 * τ.jacobiModulus_sq_add_jacobiCompModulus_sq)

/-- Elliptic-function solution `(f₁, f₂, f₃) = (-dn/k', i sn, i cn/k')` satisfies
`SatisfiesWittODE` with `(k², k'², -1)`, `k² + k'² - 1 = 0`, normalized first integrals, and
recovers the standard elliptic identities. -/
theorem jacobi_satisfiesWittODE (τ : ℍ) (z₀ : ℂ) :
    let k := τ.jacobiModulus; let k' := τ.jacobiCompModulus
    let D := meromorphicGerms.derivation (𝕜 := ℂ) (a := z₀)
    let f₁ : meromorphicGerms ℂ z₀ := (-k'⁻¹) • dnGerm τ z₀
    let f₂ : meromorphicGerms ℂ z₀ := Complex.I • snGerm τ z₀
    let f₃ : meromorphicGerms ℂ z₀ := (Complex.I * k'⁻¹) • cnGerm τ z₀
    SatisfiesWittODE D (k ^ 2) (k' ^ 2) (-1) f₁ f₂ f₃ ∧ k ^ 2 + k' ^ 2 + (-1 : ℂ) = 0 ∧
      ((k ^ 2) • f₂ ^ 2 - (k' ^ 2) • f₁ ^ 2 = -1 ∧ (k' ^ 2) • f₃ ^ 2 - (-1 : ℂ) • f₂ ^ 2 = -1 ∧
        (k ^ 2) • f₃ ^ 2 - (-1 : ℂ) • f₁ ^ 2 = 1) ∧
      ((snGerm τ z₀ ^ 2 + cnGerm τ z₀ ^ 2 = 1 ∧ dnGerm τ z₀ ^ 2 + k ^ 2 • snGerm τ z₀ ^ 2 = 1) ∧
        (D (snGerm τ z₀) = cnGerm τ z₀ * dnGerm τ z₀ ∧
          D (cnGerm τ z₀) = -snGerm τ z₀ * dnGerm τ z₀ ∧
          D (dnGerm τ z₀) = -(k ^ 2) • (cnGerm τ z₀ * snGerm τ z₀))) := by
  intro k k' D f₁ f₂ f₃; let ι := algebraMap ℂ (meromorphicGerms ℂ z₀)
  have hk'2 : ι k' ^ 2 * ι k'⁻¹ ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ τ.jacobiCompModulus_ne_zero,
      one_pow, map_one]
  have hI : ι I ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
  have h1 : SatisfiesWittODE D (k ^ 2) (k' ^ 2) (-1) f₁ f₂ f₃ := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [f₁, f₂, f₃, D] <;>
      rw [Derivation.map_smul, smul_mul_smul_alg, smul_smul]
    · rw [derivation_dnGerm, smul_neg, smul_smul]
      simp only [Algebra.smul_def, map_neg, map_mul, map_pow]
      linear_combination ι k ^ 2 * ι k'⁻¹ * (snGerm τ z₀ * cnGerm τ z₀) * hI
    · rw [derivation_snGerm]; simp only [Algebra.smul_def, map_neg, map_mul, map_pow]
      linear_combination -ι I * (cnGerm τ z₀ * dnGerm τ z₀) * hk'2
    · rw [derivation_cnGerm, smul_neg]; simp only [Algebra.smul_def, map_neg, map_mul, map_one]
      ring
  have hint : (k ^ 2) • f₂ ^ 2 - (k' ^ 2) • f₁ ^ 2 = -1 ∧
      (k' ^ 2) • f₃ ^ 2 - (-1 : ℂ) • f₂ ^ 2 = -1 ∧ (k ^ 2) • f₃ ^ 2 - (-1 : ℂ) • f₁ ^ 2 = 1 := by
    dsimp only [f₁, f₂, f₃]; simp only [smul_sq_alg, smul_smul]
    simp only [Algebra.smul_def, map_neg, map_mul, map_pow, map_one]; refine ⟨?_, ?_, ?_⟩
    · have h := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀; simp only [Algebra.smul_def, map_pow] at h
      linear_combination -h + ι k ^ 2 * snGerm τ z₀ ^ 2 * hI - dnGerm τ z₀ ^ 2 * hk'2
    · linear_combination -snGerm_sq_add_cnGerm_sq τ z₀ +
        (ι k' ^ 2 * ι k'⁻¹ ^ 2 * cnGerm τ z₀ ^ 2 + snGerm τ z₀ ^ 2) * hI - cnGerm τ z₀ ^ 2 * hk'2
    · have h := dnGerm_sq_sub_k_sq_mul_cnGerm_sq τ z₀; simp only [Algebra.smul_def, map_pow] at h
      linear_combination ι k'⁻¹ ^ 2 * h + ι k ^ 2 * ι k'⁻¹ ^ 2 * cnGerm τ z₀ ^ 2 * hI + hk'2
  refine ⟨h1, by linear_combination τ.jacobiModulus_sq_add_jacobiCompModulus_sq, hint,
    ⟨⟨snGerm_sq_add_cnGerm_sq τ z₀, dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀⟩,
      ⟨derivation_snGerm τ z₀, by rw [derivation_cnGerm, neg_mul],
        by rw [derivation_dnGerm, neg_smul, mul_comm]⟩⟩⟩

/-- Conversely, the normalized first integrals and `SatisfiesWittODE` with `(k², k'², -1)`
recover the standard Jacobi elliptic identities on `(sn, cn, dn)`. -/
theorem jacobi_identities_of_wittODE {D : Derivation ℂ A A} {k k' : ℂ} (hk' : k' ≠ 0)
    {sn cn dn : A}
    (hode : SatisfiesWittODE D (k ^ 2) (k' ^ 2) (-1)
      ((-k'⁻¹) • dn) (Complex.I • sn) ((Complex.I * k'⁻¹) • cn))
    (h₁ : (k ^ 2) • (Complex.I • sn) ^ 2 - (k' ^ 2) • ((-k'⁻¹) • dn) ^ 2 = -1)
    (h₂ : (k' ^ 2) • ((Complex.I * k'⁻¹) • cn) ^ 2 - (-1 : ℂ) • (Complex.I • sn) ^ 2 = -1)
    (h₃ : (k ^ 2) • ((Complex.I * k'⁻¹) • cn) ^ 2 - (-1 : ℂ) • ((-k'⁻¹) • dn) ^ 2 = 1) :
    (sn ^ 2 + cn ^ 2 = 1 ∧ dn ^ 2 + (k ^ 2) • sn ^ 2 = 1) ∧
      (D sn = cn * dn ∧ D cn = -sn * dn ∧ D dn = -(k ^ 2) • (cn * sn)) := by
  obtain ⟨⟨hdg₁, hdg₂, hdg₃⟩, hg₁, hg₃, _⟩ := wittODE_g_system hode h₁ h₂ h₃ hk' rfl
    (g₁ := -dn) (g₂ := sn) (g₃ := -cn)
    (by rw [smul_neg, neg_smul]) rfl (by rw [smul_neg, ← neg_smul]; congr 1; ring)
  simp only [neg_sq, map_neg, neg_mul, mul_neg, neg_neg, Algebra.smul_def,
    map_one] at hdg₁ hdg₂ hdg₃ hg₁ hg₃
  refine ⟨⟨by linear_combination hg₃, ?_⟩, by rw [hdg₂, mul_comm], ?_, ?_⟩
  · simp only [Algebra.smul_def]; linear_combination hg₁
  · linear_combination -hdg₃
  · simp only [Algebra.smul_def, map_neg]; rw [mul_comm]; linear_combination -hdg₁
end CoupledODE

/-! ### Four `{sn, cn, dn}` Witt Realizations and Isomorphism Chains -/

private lemma wronskian_dn_cn (τ : ℍ) (z₀ : ℂ) :
    dnGerm τ z₀ * meromorphicGerms.derivation (cnGerm τ z₀) -
      cnGerm τ z₀ * meromorphicGerms.derivation (dnGerm τ z₀) =
      (-τ.jacobiCompModulus ^ 2) • snGerm τ z₀ := by
  have h := dnGerm_sq_sub_k_sq_mul_cnGerm_sq τ z₀
  simp only [derivation_cnGerm, derivation_dnGerm, Algebra.smul_def, map_neg, map_pow] at h ⊢
  linear_combination -snGerm τ z₀ * h
private lemma wronskian_dn_sn (τ : ℍ) (z₀ : ℂ) :
    dnGerm τ z₀ * meromorphicGerms.derivation (snGerm τ z₀) -
      snGerm τ z₀ * meromorphicGerms.derivation (dnGerm τ z₀) = (1 : ℂ) • cnGerm τ z₀ := by
  have h := dnGerm_sq_add_k_sq_mul_snGerm_sq τ z₀
  simp only [derivation_snGerm, derivation_dnGerm, Algebra.smul_def, map_one] at h ⊢
  linear_combination cnGerm τ z₀ * h
private lemma wronskian_cn_sn (τ : ℍ) (z₀ : ℂ) :
    cnGerm τ z₀ * meromorphicGerms.derivation (snGerm τ z₀) -
      snGerm τ z₀ * meromorphicGerms.derivation (cnGerm τ z₀) = (1 : ℂ) • dnGerm τ z₀ := by
  simp only [derivation_snGerm, derivation_cnGerm, one_smul]
  linear_combination dnGerm τ z₀ * snGerm_sq_add_cnGerm_sq τ z₀

private lemma scaled_wronskian_eq {z₀ : ℂ} {a b c d : ℂ} {f g h : meromorphicGerms ℂ z₀}
    (hw : f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f = c • h)
    (hd : a * b * c = d) : (a • f) * meromorphicGerms.derivation (b • g) -
      (b • g) * meromorphicGerms.derivation (a • f) = d • h := by
  rw [Derivation.map_smul, Derivation.map_smul]
  have hs : (a • f) * (b • meromorphicGerms.derivation g) -
      (b • g) * (a • meromorphicGerms.derivation f) =
      (a * b) • (f * meromorphicGerms.derivation g - g * meromorphicGerms.derivation f) := by
    simp only [Algebra.smul_def, map_mul]; ring
  rw [hs, hw, smul_smul, hd]
private lemma scaled_wronskian_neg_eq {z₀ : ℂ} {a b c d : ℂ} {f g h : meromorphicGerms ℂ z₀}
    (hw : g * meromorphicGerms.derivation f - f * meromorphicGerms.derivation g = c • h)
    (hd : -(a * b * c) = d) : (a • f) * meromorphicGerms.derivation (b • g) -
      (b • g) * meromorphicGerms.derivation (a • f) = d • h := by
  refine scaled_wronskian_eq (c := -c) ?_ (by linear_combination hd); rw [← neg_sub, hw, neg_smul]

private lemma injective_wittGerms {τ : ℍ} {z₀ : ℂ} {κ₁ κ₂ : ℂ} {fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂}
    (c : Fin 3 → ℂ) (hc : ∀ i, c i ≠ 0) (σ : Fin 3 ≃ Fin 3)
    (h0 : fJ = c 0 • ![snGerm τ z₀, cnGerm τ z₀, dnGerm τ z₀] (σ 0))
    (h1 : fP₁ = c 1 • ![snGerm τ z₀, cnGerm τ z₀, dnGerm τ z₀] (σ 1))
    (h2 : fP₂ = c 2 • ![snGerm τ z₀, cnGerm τ z₀, dnGerm τ z₀] (σ 2)) :
    Function.Injective (wittLieHom (κ₁ := κ₁) (κ₂ := κ₂)
      meromorphicGerms.derivation fJ fP₁ fP₂ hJ₁ hJ₂ h₁₂) := by
  apply injective_wittLieHom_of_deriv_eq_one meromorphicGerms.derivation
    (derivation_coordinate (a := z₀))
  let u : Fin 3 → ℂˣ := fun i ↦ Units.mk0 (c i) (hc i)
  convert ((linearIndependent_sn_cn_dn_germs τ z₀).comp σ σ.injective).units_smul u using 1
  ext i; fin_cases i <;> simp [u, Units.smul_def, h0, h1, h2]

/-- Elliptic `{sn, cn, dn}` Witt realization of `NormalizedCKLie ℂ .elliptic`. -/
noncomputable def wittSnCnDnElliptic (τ : ℍ) (z₀ : ℂ) : NormalizedCKLie ℂ .elliptic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let ω := τ.jacobiCompModulus
  wittLieHom meromorphicGerms.derivation
    ((-ω⁻¹) • dnGerm τ z₀) ((I / ω) • cnGerm τ z₀) (I • snGerm τ z₀)
    (scaled_wronskian_eq (wronskian_dn_cn τ z₀) <| by
      dsimp only [ω]; field_simp [τ.jacobiCompModulus_ne_zero])
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_elliptic, Int.cast_one, smul_smul]
        exact scaled_wronskian_eq (wronskian_dn_sn τ z₀) (by ring))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_elliptic, Int.cast_one, one_smul]
        exact scaled_wronskian_eq (wronskian_cn_sn τ z₀) (by linear_combination ω⁻¹ * I_sq))

/-- Hyperbolic `{sn, cn, dn}` Witt realization of `NormalizedCKLie ℂ .hyperbolic`. -/
noncomputable def wittSnCnDnHyperbolic (τ : ℍ) (z₀ : ℂ) : NormalizedCKLie ℂ .hyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let ω := τ.jacobiCompModulus
  wittLieHom meromorphicGerms.derivation ((-ω⁻¹) • dnGerm τ z₀) (ω⁻¹ • cnGerm τ z₀) (snGerm τ z₀)
    (by rw [← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_eq (wronskian_dn_cn τ z₀)
          (by dsimp only [ω]; field_simp [τ.jacobiCompModulus_ne_zero]))
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_hyperbolic, Int.cast_one, smul_smul,
          ← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_eq (wronskian_dn_sn τ z₀) (by ring))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_hyperbolic, Int.cast_neg, Int.cast_one, smul_smul,
          ← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_eq (wronskian_cn_sn τ z₀) (by ring))

/-- Co-hyperbolic `{sn, cn, dn}` Witt realization of `NormalizedCKLie ℂ .coHyperbolic`. -/
noncomputable def wittSnCnDnCoHyperbolic (τ : ℍ) (z₀ : ℂ) : NormalizedCKLie ℂ .coHyperbolic →ₗ⁅ℂ⁆
    Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let ω := τ.jacobiCompModulus
  wittLieHom meromorphicGerms.derivation (ω⁻¹ • cnGerm τ z₀) (ω⁻¹ • dnGerm τ z₀) (snGerm τ z₀)
    (by rw [← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_neg_eq (wronskian_dn_cn τ z₀)
          (by dsimp only [ω]; field_simp [τ.jacobiCompModulus_ne_zero]))
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_coHyperbolic, Int.cast_neg, Int.cast_one,
          neg_neg, smul_smul, ← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_eq (wronskian_cn_sn τ z₀) (by ring))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_coHyperbolic, Int.cast_one, smul_smul,
          ← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_eq (wronskian_dn_sn τ z₀) (by ring))

/-- Doubly hyperbolic `{sn, cn, dn}` Witt realization of `NormalizedCKLie ℂ .doublyHyperbolic`. -/
noncomputable def wittSnCnDnDoublyHyperbolic (τ : ℍ) (z₀ : ℂ) :
    NormalizedCKLie ℂ .doublyHyperbolic →ₗ⁅ℂ⁆
      Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀) :=
  let ω := τ.jacobiCompModulus
  wittLieHom meromorphicGerms.derivation
    (snGerm τ z₀) ((-I / ω) • dnGerm τ z₀) ((I / ω) • cnGerm τ z₀)
    (by rw [← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_neg_eq (wronskian_dn_sn τ z₀) (by ring))
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_doublyHyperbolic, Int.cast_neg, Int.cast_one,
          neg_neg, smul_smul, ← one_smul ℂ (snGerm τ z₀)]
        exact scaled_wronskian_neg_eq (wronskian_cn_sn τ z₀) (by ring))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_doublyHyperbolic, Int.cast_neg, Int.cast_one]
        refine scaled_wronskian_eq (wronskian_dn_cn τ z₀) ?_
        dsimp only [ω]; field_simp [τ.jacobiCompModulus_ne_zero]; simp [I_sq])

theorem wittSnCnDnElliptic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .elliptic) :
    wittSnCnDnElliptic τ z₀ x =
      x.coordJ • meroWittField z₀ ((-τ.jacobiCompModulus⁻¹) • dnGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ ((I / τ.jacobiCompModulus) • cnGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (I • snGerm τ z₀) := by
  dsimp only [wittSnCnDnElliptic]; exact wittLieHom_apply _ _ _ _ _ _ _ x
theorem wittSnCnDnHyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .hyperbolic) :
    wittSnCnDnHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ ((-τ.jacobiCompModulus⁻¹) • dnGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (τ.jacobiCompModulus⁻¹ • cnGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (snGerm τ z₀) := by
  dsimp only [wittSnCnDnHyperbolic]; exact wittLieHom_apply _ _ _ _ _ _ _ x
theorem wittSnCnDnCoHyperbolic_apply (τ : ℍ) (z₀ : ℂ) (x : NormalizedCKLie ℂ .coHyperbolic) :
    wittSnCnDnCoHyperbolic τ z₀ x =
      x.coordJ • meroWittField z₀ (τ.jacobiCompModulus⁻¹ • cnGerm τ z₀) +
        x.coordP₁ • meroWittField z₀ (τ.jacobiCompModulus⁻¹ • dnGerm τ z₀) +
        x.coordP₂ • meroWittField z₀ (snGerm τ z₀) := by
  dsimp only [wittSnCnDnCoHyperbolic]; exact wittLieHom_apply _ _ _ _ _ _ _ x
theorem wittSnCnDnDoublyHyperbolic_apply (τ : ℍ) (z₀ : ℂ)
    (x : NormalizedCKLie ℂ .doublyHyperbolic) :
    wittSnCnDnDoublyHyperbolic τ z₀ x = x.coordJ • meroWittField z₀ (snGerm τ z₀) +
      x.coordP₁ • meroWittField z₀ ((-I / τ.jacobiCompModulus) • dnGerm τ z₀) +
      x.coordP₂ • meroWittField z₀ ((I / τ.jacobiCompModulus) • cnGerm τ z₀) := by
  dsimp only [wittSnCnDnDoublyHyperbolic]; exact wittLieHom_apply _ _ _ _ _ _ _ x

theorem wittSnCnDnElliptic_genJ (τ : ℍ) (z₀ : ℂ) : wittSnCnDnElliptic τ z₀ genJ =
    meroWittField z₀ (-(τ.jacobiCompModulus⁻¹ • dnGerm τ z₀)) := by
  rw [wittSnCnDnElliptic_apply]; simp
theorem wittSnCnDnElliptic_genP₁ (τ : ℍ) (z₀ : ℂ) : wittSnCnDnElliptic τ z₀ genP₁ =
    meroWittField z₀ ((I / τ.jacobiCompModulus) • cnGerm τ z₀) := by
  rw [wittSnCnDnElliptic_apply]; simp
theorem wittSnCnDnElliptic_genP₂ (τ : ℍ) (z₀ : ℂ) : wittSnCnDnElliptic τ z₀ genP₂ =
    meroWittField z₀ (I • snGerm τ z₀) := by rw [wittSnCnDnElliptic_apply]; simp

/-- Injectivity of all four `{sn, cn, dn}` Witt realizations. -/
theorem injective_wittSnCnDnElliptic (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (wittSnCnDnElliptic τ z₀) := by
  dsimp only [wittSnCnDnElliptic]
  exact injective_wittGerms ![-τ.jacobiCompModulus⁻¹, I / τ.jacobiCompModulus, I]
    (fun i ↦ by fin_cases i <;> simp [τ.jacobiCompModulus_ne_zero, I_ne_zero])
    (Equiv.swap 0 2) rfl rfl rfl
theorem injective_wittSnCnDnHyperbolic (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (wittSnCnDnHyperbolic τ z₀) := by
  dsimp only [wittSnCnDnHyperbolic]
  exact injective_wittGerms ![-τ.jacobiCompModulus⁻¹, τ.jacobiCompModulus⁻¹, 1]
    (fun i ↦ by fin_cases i <;> simp [τ.jacobiCompModulus_ne_zero])
    (Equiv.swap 0 2) rfl rfl (one_smul ℂ _).symm
theorem injective_wittSnCnDnCoHyperbolic (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (wittSnCnDnCoHyperbolic τ z₀) := by
  dsimp only [wittSnCnDnCoHyperbolic]
  exact injective_wittGerms ![τ.jacobiCompModulus⁻¹, τ.jacobiCompModulus⁻¹, 1]
    (fun i ↦ by fin_cases i <;> simp [τ.jacobiCompModulus_ne_zero])
    ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) rfl rfl (one_smul ℂ _).symm
theorem injective_wittSnCnDnDoublyHyperbolic (τ : ℍ) (z₀ : ℂ) :
    Function.Injective (wittSnCnDnDoublyHyperbolic τ z₀) := by
  dsimp only [wittSnCnDnDoublyHyperbolic]
  exact injective_wittGerms ![1, -I / τ.jacobiCompModulus, I / τ.jacobiCompModulus]
    (fun i ↦ by fin_cases i <;> simp [τ.jacobiCompModulus_ne_zero, I_ne_zero])
    (Equiv.swap 1 2) (one_smul ℂ _).symm rfl rfl

/-- Complementary modulus relation `k'(τ)² = 1 - k(τ)²` for any `τ : ℍ`. -/
theorem tauCompModulusSq_eq (τ : ℍ) : τ.jacobiCompModulus ^ 2 = 1 - τ.jacobiModulus ^ 2 := by
  linear_combination τ.jacobiModulus_sq_add_jacobiCompModulus_sq

/-- Lie-algebra isomorphism `NormalizedCKLie ℂ .elliptic ≃ₗ⁅ℂ⁆ (wittSnCnDnElliptic τ z₀).range`. -/
noncomputable def wittSnCnDnEllipticEquiv (τ : ℍ) (z₀ : ℂ) :
    NormalizedCKLie ℂ .elliptic ≃ₗ⁅ℂ⁆ (wittSnCnDnElliptic τ z₀).range :=
  LieEquiv.ofInjective _ (injective_wittSnCnDnElliptic τ z₀)

section WittRealizationChains
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Matrix-to-Witt Lie algebra isomorphism chain for the elliptic CK algebra. -/
noncomputable def matrixToWittEllipticEquiv (τ : ℍ) (z₀ : ℂ) :
    (matrixRepElliptic τ.jacobiModulus τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero
      (tauCompModulusSq_eq τ)).range ≃ₗ⁅ℂ⁆ (wittSnCnDnElliptic τ z₀).range :=
  (LieEquiv.ofInjective _ (injective_matrixRepElliptic _ _ _ _)).symm.trans
    (wittSnCnDnEllipticEquiv τ z₀)
/-- Matrix-to-Witt Lie algebra isomorphism chain for the hyperbolic CK algebra. -/
noncomputable def matrixToWittHyperbolicEquiv (τ : ℍ) (z₀ : ℂ) :
    (matrixRepHyperbolic τ.jacobiModulus τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero
      (tauCompModulusSq_eq τ)).range ≃ₗ⁅ℂ⁆ (wittSnCnDnHyperbolic τ z₀).range :=
  (LieEquiv.ofInjective _ (injective_matrixRepHyperbolic _ _ _ _)).symm.trans
    (LieEquiv.ofInjective _ (injective_wittSnCnDnHyperbolic τ z₀))
/-- Matrix-to-Witt Lie algebra isomorphism chain for the co-hyperbolic CK algebra. -/
noncomputable def matrixToWittCoHyperbolicEquiv (τ : ℍ) (z₀ : ℂ) :
    (matrixRepCoHyperbolic τ.jacobiModulus τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero
      (tauCompModulusSq_eq τ)).range ≃ₗ⁅ℂ⁆ (wittSnCnDnCoHyperbolic τ z₀).range :=
  (LieEquiv.ofInjective _ (injective_matrixRepCoHyperbolic _ _ _ _)).symm.trans
    (LieEquiv.ofInjective _ (injective_wittSnCnDnCoHyperbolic τ z₀))
/-- Matrix-to-Witt Lie algebra isomorphism chain for the doubly hyperbolic CK algebra. -/
noncomputable def matrixToWittDoublyHyperbolicEquiv (τ : ℍ) (z₀ : ℂ) :
    (matrixRepDoublyHyperbolic τ.jacobiModulus τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero
      (tauCompModulusSq_eq τ)).range ≃ₗ⁅ℂ⁆ (wittSnCnDnDoublyHyperbolic τ z₀).range :=
  (LieEquiv.ofInjective _ (injective_matrixRepDoublyHyperbolic _ _ _ _)).symm.trans
    (LieEquiv.ofInjective _ (injective_wittSnCnDnDoublyHyperbolic τ z₀))

/-- `matrixToWittEllipticEquiv` maps the matrix generators to the `{sn, cn, dn}` Witt fields. -/
theorem matrixToWittEllipticEquiv_gens (τ : ℍ) (z₀ : ℂ) :
    ((matrixToWittEllipticEquiv τ z₀ ⟨(I / τ.jacobiCompModulus) • sigmaGamma τ.jacobiModulus 0,
        ⟨genJ, matrixRepElliptic_genJ _ _ _ _⟩⟩ :
        Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀)) =
      meroWittField z₀ ((-τ.jacobiCompModulus⁻¹) • dnGerm τ z₀)) ∧
    ((matrixToWittEllipticEquiv τ z₀ ⟨I • sigmaGamma τ.jacobiModulus 1,
        ⟨genP₁, matrixRepElliptic_genP₁ _ _ _ _⟩⟩ :
        Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀)) =
      meroWittField z₀ ((I / τ.jacobiCompModulus) • cnGerm τ z₀)) ∧
    ((matrixToWittEllipticEquiv τ z₀ ⟨(-I / τ.jacobiCompModulus) • sigmaGamma τ.jacobiModulus 2,
        ⟨genP₂, matrixRepElliptic_genP₂ _ _ _ _⟩⟩ :
        Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀)) =
      meroWittField z₀ (I • snGerm τ z₀)) := by
  let e := LieEquiv.ofInjective _ (injective_matrixRepElliptic τ.jacobiModulus
    τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ))
  have step (x : NormalizedCKLie ℂ .elliptic) {M} (hM : matrixRepElliptic τ.jacobiModulus
      τ.jacobiCompModulus τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ) x = M) :
      (matrixToWittEllipticEquiv τ z₀ ⟨M, ⟨x, hM⟩⟩ :
        Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀)) =
      wittSnCnDnElliptic τ z₀ x := by
    change (wittSnCnDnEllipticEquiv τ z₀ (e.symm ⟨M, ⟨x, hM⟩⟩) :
      Derivation ℂ (meromorphicGerms ℂ z₀) (meromorphicGerms ℂ z₀)) = _
    rw [show (⟨M, ⟨x, hM⟩⟩ : _) = e x from Subtype.ext hM.symm, e.symm_apply_apply]; rfl
  refine ⟨(step genJ (matrixRepElliptic_genJ _ _ _ _)).trans ?_,
    (step genP₁ (matrixRepElliptic_genP₁ _ _ _ _)).trans (wittSnCnDnElliptic_genP₁ τ z₀),
    (step genP₂ (matrixRepElliptic_genP₂ _ _ _ _)).trans (wittSnCnDnElliptic_genP₂ τ z₀)⟩
  rw [wittSnCnDnElliptic_genJ, neg_smul]

/-- For any real modulus `γ ∈ (0, 1)`, there exists `τ = i t ∈ ℍ` matching `(γ, √(1 - γ²))`
and yielding the matrix-to-Witt Lie isomorphism. -/
theorem exists_matrixToWitt_realModulus {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (z₀ : ℂ) :
    ∃ (t : ℝ) (ht : 0 < t), (UpperHalfPlane.ofImag t ht).jacobiModulus = γ ∧
      (UpperHalfPlane.ofImag t ht).jacobiCompModulus = Real.sqrt (1 - γ ^ 2) ∧
      Nonempty ((matrixRepElliptic (UpperHalfPlane.ofImag t ht).jacobiModulus
        (UpperHalfPlane.ofImag t ht).jacobiCompModulus
        (UpperHalfPlane.ofImag t ht).jacobiCompModulus_ne_zero
        (tauCompModulusSq_eq (UpperHalfPlane.ofImag t ht))).range ≃ₗ⁅ℂ⁆
          (wittSnCnDnElliptic (UpperHalfPlane.ofImag t ht) z₀).range) := by
  obtain ⟨t, ht, hk, hk'⟩ := UpperHalfPlane.exists_ofImag_jacobiModulus_eq hγ0 hγ1
  exact ⟨t, ht, hk, hk', ⟨matrixToWittEllipticEquiv (UpperHalfPlane.ofImag t ht) z₀⟩⟩

/-- Associative quadratic Casimir of `wittSnCnDnElliptic τ z₀` vanishes identically. -/
theorem assocCasimir_wittSnCnDnElliptic_eq_zero (τ : ℍ) (z₀ : ℂ) :
    assocCasimir ((derivationToEndLieHom ℂ (meromorphicGerms ℂ z₀)).comp
      (wittSnCnDnElliptic τ z₀)) = 0 := by
  dsimp only [wittSnCnDnElliptic]; exact assocCasimir_wittLieHom_eq_zero _ _ _ _ _ _ _

/-- Contrast between the vanishing associative Casimir of `wittSnCnDnElliptic τ z₀` and the
non-vanishing `(-3/4) • 1` Casimir of `matrixRepElliptic`. -/
theorem elliptic_casimir_witt_zero_matrix_ne_zero (τ : ℍ) (z₀ : ℂ) :
    assocCasimir ((derivationToEndLieHom ℂ (meromorphicGerms ℂ z₀)).comp
        (wittSnCnDnElliptic τ z₀)) = 0 ∧
      assocCasimir (matrixRepElliptic τ.jacobiModulus τ.jacobiCompModulus
        τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ)) = (-3 / 4 : ℂ) • 1 ∧
      assocCasimir (matrixRepElliptic τ.jacobiModulus τ.jacobiCompModulus
        τ.jacobiCompModulus_ne_zero (tauCompModulusSq_eq τ)) ≠ 0 :=
  ⟨assocCasimir_wittSnCnDnElliptic_eq_zero τ z₀, assocCasimir_matrixRepElliptic _ _ _ _,
    assocCasimir_matrixRepElliptic_ne_zero _ _ _ _⟩
end WittRealizationChains
end MeroGerms
end
end Papers.arxiv_2512_00064
