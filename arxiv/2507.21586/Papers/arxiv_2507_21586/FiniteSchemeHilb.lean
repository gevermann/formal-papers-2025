module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weronika Buczyńska, Jarosław Buczyński,
   Maciej Gałązka, "Grassmann cactus variety and socle dimension", arXiv:2507.21586,
   https://arxiv.org/abs/2507.21586, DOI: https://doi.org/10.4064/ba250729-24-8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.HilbertScheme.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Papers.arxiv_2507_21586.Defs
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic

import PaperLib.AlgebraicGeometry.IdealSheaf.SubschemeLattice
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.AlgebraicGeometry.Grassmannian.Points
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Hilbert Scheme of Degree-`(r - 1)` Subschemes of a Finite Scheme (Lemma 2.3)

Formalization of Lemma 2.3 of
Buczyńska--Buczyński--Gałązka, *Grassmann cactus variety and socle dimension* (`arXiv:2507.21586`):

For a finite nonempty family of finite local `𝕜`-algebras `A i` of degrees `r_i = dim_𝕜 (A i)`
with `r = ∑ i, r_i`, the affine Hilbert scheme of degree-`(r - 1)` subschemes of
`Spec (∀ i, A i) ≅ ∐ i, Spec (A i)` decomposes canonically as a coproduct over `Spec 𝕜`:
`∐ i, Hilb_{r_i - 1} (Spec (A i)) ≅ Hilb_{r - 1} (Spec (∀ i, A i))` (`hilbProdIsoCoprod`),
together with the corresponding `𝕜`-point ideal bijection (`idealDegPredPiEquiv`).

## Main declarations

* `Papers.arxiv_2507_21586.specPiIsoCoprod`
* `Papers.arxiv_2507_21586.hilbFactorι`
* `Papers.arxiv_2507_21586.hilbProdIsoCoprod`
* `Papers.arxiv_2507_21586.idealDegPredPiEquiv`

## Source correspondence

* Lemma 2.3: `hilbProdIsoCoprod`,
  `idealDegPredPiEquiv`.

## Formalization Notes

None.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian
  Scheme.IdealSheafData

namespace Papers.arxiv_2507_21586

/-! ### Private algebraic and scheme helpers -/

section Helpers

private theorem eqToIso_scheme_hom_toSpec {𝕜 M : Type u} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (eqToIso (by rw [h] : scheme 𝕜 M k₁ = scheme 𝕜 M k₂)).hom ≫ toSpec 𝕜 M k₂ = toSpec 𝕜 M k₁ := by
  subst h; simp

private theorem eqToIso_scheme_inv_toSpec {𝕜 M : Type u} [Field 𝕜] [AddCommGroup M] [Module 𝕜 M]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    (eqToIso (by rw [h] : scheme 𝕜 M k₁ = scheme 𝕜 M k₂)).inv ≫ toSpec 𝕜 M k₁ = toSpec 𝕜 M k₂ := by
  subst h; simp

private theorem toSchemeHom_eqToIso_scheme_hom {𝕜 M B : Type u} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [CommRing B] [Algebra 𝕜 B] {k₁ k₂ : ℕ} (h : k₁ = k₂) (N : G(k₁, B ⊗[𝕜] M; B)) :
    toSchemeHom N ≫ (eqToIso (by rw [h] : scheme 𝕜 M k₁ = scheme 𝕜 M k₂)).hom =
      toSchemeHom (cast (by rw [h]) N : G(k₂, B ⊗[𝕜] M; B)) := by subst h; simp

private theorem toSubmodule_cast_point {𝕜 M B : Type u} [Field 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [CommRing B] [Algebra 𝕜 B] {k₁ k₂ : ℕ} (h : k₁ = k₂) (N : G(k₁, B ⊗[𝕜] M; B)) :
    (cast (by rw [h]) N : G(k₂, B ⊗[𝕜] M; B)).toSubmodule = N.toSubmodule := by subst h; rfl

private theorem baseChangeEvaluation_dualMap {𝕜 B M₁ M₂ : Type u} [Field 𝕜] [CommRing B]
    [Algebra 𝕜 B] [AddCommGroup M₁] [Module 𝕜 M₁] [AddCommGroup M₂] [Module 𝕜 M₂]
    (f : M₁ →ₗ[𝕜] M₂) (z : B ⊗[𝕜] Module.Dual 𝕜 M₂) (x : B ⊗[𝕜] M₁) :
    TauCeti.Module.Dual.baseChangeEvaluation z (f.baseChange B x) =
      TauCeti.Module.Dual.baseChangeEvaluation (f.dualMap.baseChange B z) x := by
  induction z using TensorProduct.inductionOn with
  | tmul b₁ φ => induction x using TensorProduct.inductionOn with
    | tmul b₂ m => simp [LinearMap.baseChange_tmul,
        TauCeti.Module.Dual.baseChangeEvaluation_tmul, LinearMap.dualMap_apply']
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private theorem ideal_eq_of_comap_fromSpec {X : Scheme.{u}} (U : X.affineOpens)
    (I : X.IdealSheafData) (J : Ideal Γ(X, U))
    (h : I.comap U.2.fromSpec = ofIdealTop (J.map (Scheme.ΓSpecIso Γ(X, U)).inv.hom)) :
    I.ideal U = J := by
  rw [Scheme.IdealSheafData.comap_fromSpec_eq_ofIdealTop I U.2] at h
  have htop := congrArg (fun K : (Spec Γ(X, U)).IdealSheafData ↦
    K.ideal ⟨⊤, isAffineOpen_top (Spec Γ(X, U))⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id] at htop
  simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    Ideal.map_id] using congrArg (Ideal.map (Scheme.ΓSpecIso Γ(X, U)).hom.hom) htop

private theorem ideal_eq_bot_of_forall_localization_atPrime {B : Type u} [CommRing B] (L : Ideal B)
    (h : ∀ p : PrimeSpectrum B, Ideal.map (algebraMap B (Localization.AtPrime p.asIdeal)) L = ⊥) :
    L = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]
  let ann : Ideal B :=
    { carrier := {b | b * x = 0}, zero_mem' := zero_mul x
      add_mem' := fun {a b} ha hb ↦ by change (a + b) * x = 0; rw [add_mul, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by change (c * a) * x = 0; rw [mul_assoc, ha, mul_zero] }
  have hann : ann = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal ann hne
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).1 (by
      have hmem := Ideal.mem_map_of_mem (algebraMap B (Localization.AtPrime m)) hx
      rwa [h ⟨m, hm.isPrime⟩, Ideal.mem_bot] at hmem)
    exact hs (hle hsx)
  simpa [ann] using (hann.symm ▸ Submodule.mem_top : (1 : B) ∈ ann)

private theorem exists_unique_sub_one_of_sum_eq_sub_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (r d : ι → ℕ) (hr : ∀ i, 1 ≤ r i) (hd : ∀ i, d i ≤ r i)
    (hsum : ∑ i, d i = (∑ i, r i) - 1) :
    ∃! j : ι, d j = r j - 1 ∧ ∀ i, i ≠ j → d i = r i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : 1 ≤ ∑ i, r i := (hr i₀).trans
    (Finset.single_le_sum (f := r) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hdiff : ∑ i, (r i - d i) = 1 := by
    have hadd : (∑ i, (r i - d i)) + ∑ i, d i = ∑ i, r i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hd i)
    omega
  obtain ⟨j, hj⟩ : ∃ j : ι, 1 ≤ r j - d j := by
    by_contra hall; push Not at hall
    have : ∑ i, (r i - d i) = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.1 (hall i)
    omega
  have := Finset.add_sum_erase Finset.univ (fun i ↦ r i - d i) (Finset.mem_univ j)
  have herase : ∑ i ∈ Finset.univ.erase j, (r i - d i) = 0 := by omega
  refine ⟨j, ⟨by have := hr j; have := hd j; omega, fun i hi ↦ ?_⟩, fun j' ⟨hj', _⟩ ↦ ?_⟩
  · have := (Finset.sum_eq_zero_iff.1 herase) i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    have := hd i; omega
  · by_contra hne
    have := (Finset.sum_eq_zero_iff.1 herase) j' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j'⟩)
    have := hr j'; omega

private theorem mem_ideal_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    (I : Ideal (∀ i, R i)) (f : ∀ i, R i) : f ∈ I ↔ ∀ i, f i ∈ I.map (Pi.evalRingHom R i) := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun hf i ↦ Ideal.mem_map_of_mem _ hf, fun hf ↦ ?_⟩
  rw [show f = ∑ i, Pi.single i (f i) by ext k; simp [Finset.sum_apply]]
  exact I.sum_mem fun i _ ↦ by
    obtain ⟨g, hgI, hgf⟩ :=
      (Ideal.mem_map_iff_of_surjective (Pi.evalRingHom R i) (Function.surjective_eval i)).1 (hf i)
    simpa [show Pi.single i (1 : R i) * g = Pi.single i (f i) by
      ext k; simp only [Pi.mul_apply]; by_cases hk : k = i
      · subst hk; simpa using hgf
      · simp [hk]] using I.mul_mem_left (Pi.single i (1 : R i)) hgI

private noncomputable def piQuotLinearEquiv {B : Type u} [CommRing B] {ι : Type u} [Fintype ι]
    {R : ι → Type u} [∀ i, CommRing (R i)] [∀ i, Algebra B (R i)] (I : Ideal (∀ i, R i)) :
    ((∀ i, R i) ⧸ I) ≃ₗ[B] ∀ i, R i ⧸ I.map (Pi.evalRingHom R i) := by
  let φ : (∀ i, R i) →ₗ[B] ∀ i, R i ⧸ I.map (Pi.evalRingHom R i) :=
    LinearMap.pi fun i ↦
      (Ideal.Quotient.mkₐ B (I.map (Pi.evalRingHom R i))).toLinearMap ∘ₗ LinearMap.proj i
  have hker : LinearMap.ker φ = I.restrictScalars B := by
    ext f; simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, φ, funext_iff,
      LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact (mem_ideal_pi_iff I f).symm
  exact (Submodule.Quotient.restrictScalarsEquiv B I).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective φ fun q ↦ by
      choose f hf using fun i ↦ Ideal.Quotient.mk_surjective (q i); exact ⟨f, funext hf⟩))

private theorem projective_of_linearEquiv_pi {B : Type u} [CommRing B] {ι : Type u}
    {Q : Type u} {Qfac : ι → Type u} [AddCommGroup Q] [Module B Q] [Module.Projective B Q]
    [∀ i, AddCommGroup (Qfac i)] [∀ i, Module B (Qfac i)] (eQ : Q ≃ₗ[B] ∀ i, Qfac i) (i : ι) :
    Module.Projective B (Qfac i) := by
  classical
  exact Module.Projective.of_split (eQ.symm.toLinearMap ∘ₗ LinearMap.single B Qfac i)
    (LinearMap.proj i ∘ₗ eQ.toLinearMap) (by ext q; simp)

end Helpers

/-! ### 1. Lemma 2.3: Hilbert scheme of degree-`(r - 1)` subschemes of a finite scheme -/

section Lemma23

variable (𝕜 : Type u) [Field 𝕜] {ι : Type u} (A : ι → Type u)
  [∀ i, CommRing (A i)] [∀ i, Algebra 𝕜 (A i)]

private noncomputable def singleLinear (j : ι) : A j →ₗ[𝕜] (∀ i, A i) :=
  let := Classical.decEq ι
  LinearMap.single 𝕜 A j

private theorem dualMap_singleLinear_surjective (j : ι) :
    Function.Surjective (singleLinear 𝕜 A j).dualMap := by
  classical
  exact fun φ ↦ ⟨φ ∘ₗ LinearMap.proj j, by ext a; simp [LinearMap.dualMap_apply', singleLinear]⟩

private theorem mul_baseChange_singleLinear {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (j : ι) (s : ∀ i, A i) (x : B ⊗[𝕜] A j) :
    ((1 : B) ⊗ₜ[𝕜] s) * ((singleLinear 𝕜 A j).baseChange B x) =
      (singleLinear 𝕜 A j).baseChange B (((1 : B) ⊗ₜ[𝕜] s j) * x) := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul b a =>
    simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 1; ext i; simp only [singleLinear, LinearMap.single_apply, Pi.mul_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  | add x₁ x₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]

private theorem ker_dualMap_singleLinear_sup_eq_top {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    LinearMap.ker (singleLinear 𝕜 A j₁).dualMap ⊔ LinearMap.ker (singleLinear 𝕜 A j₂).dualMap =
      ⊤ := by
  classical
  rw [eq_top_iff]; intro φ _
  let φ₁ : Module.Dual 𝕜 (∀ i, A i) := φ ∘ₗ (singleLinear 𝕜 A j₁ ∘ₗ LinearMap.proj j₁)
  rw [show φ = (φ - φ₁) + φ₁ from (sub_add_cancel φ φ₁).symm]
  exact Submodule.add_mem_sup
    (LinearMap.mem_ker.2 (by ext a; simp [φ₁, LinearMap.dualMap_apply', singleLinear]))
    (LinearMap.mem_ker.2 (by ext a; simp [φ₁, LinearMap.dualMap_apply', singleLinear, hne]))

variable [Fintype ι]

/-- Canonical isomorphism `∐ i, Spec (A i) ≅ Spec (∀ i, A i)` for a finite family of rings. -/
noncomputable def specPiIsoCoprod :
    (∐ fun i : ι ↦ Spec (.of (A i))) ≅ Spec (.of (∀ i, A i)) :=
  asIso (AlgebraicGeometry.sigmaSpec (fun i : ι ↦ CommRingCat.of (A i)))

/-- The `j`-th coproduct injection followed by `specPiIsoCoprod` is `Spec.map (Pi.evalRingHom A j)`.
-/
@[reassoc (attr := simp)]
theorem ι_specPiIsoCoprod_hom (j : ι) :
    Sigma.ι (fun i : ι ↦ Spec (.of (A i))) j ≫ (specPiIsoCoprod A).hom =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom A j)) :=
  AlgebraicGeometry.ι_sigmaSpec (fun i : ι ↦ CommRingCat.of (A i)) j

/-- `specPiIsoCoprod` is compatible with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem specPiIsoCoprod_hom_toSpec :
    (specPiIsoCoprod A).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (∀ i, A i))) =
      Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap 𝕜 (A i)))) := by
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  rw [ι_specPiIsoCoprod_hom_assoc, Sigma.ι_comp_desc, ← Spec.map_comp]; rfl

/-- The `𝕜`-dimension of a finite product of finite-dimensional `𝕜`-algebras is the sum of their
dimensions. -/
theorem finrank_pi_eq_sum [∀ i, Module.Finite 𝕜 (A i)] :
    Module.finrank 𝕜 (∀ i, A i) = ∑ i, Module.finrank 𝕜 (A i) :=
  Module.finrank_pi_fintype 𝕜

private theorem baseChange_singleLinear_apply_eq_piRight_symm [DecidableEq ι] {B : Type u}
    [CommRing B] [Algebra 𝕜 B] (j : ι) (x : B ⊗[𝕜] A j) :
    (singleLinear 𝕜 A j).baseChange B x = (TensorProduct.piRight 𝕜 B B A).symm (Pi.single j x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b a =>
    change b ⊗ₜ[𝕜] (singleLinear 𝕜 A j a) =
      (TensorProduct.piRight 𝕜 B B A).symm (Pi.single j (b ⊗ₜ[𝕜] a))
    rw [TensorProduct.piRight_symm_single]; congr 1; ext i
    simp only [singleLinear, LinearMap.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  | add x y hx hy => rw [map_add, Pi.single_add, map_add, hx, hy]

section HilbDecomposition

variable [Nonempty ι] [∀ i, Module.Finite 𝕜 (A i)] [∀ i, IsLocalRing (A i)]

omit [Fintype ι] [Nonempty ι] in
private theorem one_le_finrank_factor (j : ι) : 1 ≤ Module.finrank 𝕜 (A j) :=
  Nat.succ_le_of_lt (Module.finrank_pos (R := 𝕜) (M := A j))

omit [Fintype ι] [Nonempty ι] [∀ i, Module.Finite 𝕜 (A i)] [∀ i, IsLocalRing (A i)] in
private theorem rankAtStalk_factor (j : ι) (p : PrimeSpectrum 𝕜) :
    Module.rankAtStalk (R := 𝕜) (A j) p = Module.finrank 𝕜 (A j) := by
  simp [Module.rankAtStalk_eq_finrank_of_free]

omit [Nonempty ι] [∀ i, IsLocalRing (A i)] in
private theorem rankAtStalk_pi (p : PrimeSpectrum 𝕜) :
    Module.rankAtStalk (R := 𝕜) (∀ i, A i) p = ∑ i, Module.finrank 𝕜 (A i) := by
  simp [Module.rankAtStalk_eq_finrank_of_free, finrank_pi_eq_sum]

private theorem one_le_sum_finrank : 1 ≤ ∑ i, Module.finrank 𝕜 (A i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (one_le_finrank_factor 𝕜 A i₀).trans
    (Finset.single_le_sum (f := fun i ↦ Module.finrank 𝕜 (A i)) (fun i _ ↦ Nat.zero_le _)
      (Finset.mem_univ i₀))

private noncomputable def factorDualityIso (j : ι) :
    scheme 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) ≅ scheme 𝕜 (Module.Dual 𝕜 (A j)) 1 :=
  (Module.Grassmannian.dualityIso
      (fun p ↦ by simp [Module.rankAtStalk_eq_finrank_of_free]) (Nat.sub_le _ _)).trans
    (eqToIso (by have := Module.finrank_pos (R := 𝕜) (M := A j); congr 1; omega))

private noncomputable def piDualityIso :
    scheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) ≅
      scheme 𝕜 (Module.Dual 𝕜 (∀ i, A i)) 1 :=
  (Module.Grassmannian.dualityIso
      (fun p ↦ by simp [Module.rankAtStalk_eq_finrank_of_free, finrank_pi_eq_sum])
      (Nat.sub_le _ _)).trans
    (eqToIso (by have := one_le_sum_finrank 𝕜 A; congr 1; omega))

/-- The closed immersion `Gr(r_j - 1, A j) ↪ Gr(r - 1, ∀ i, A i)` dual to the surjection
`(∀ i, A i)^* ↠ (A j)^*` induced by `LinearMap.single 𝕜 A j`. -/
noncomputable def grassFactorι (j : ι) :
    scheme 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) ⟶
      scheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) :=
  (factorDualityIso 𝕜 A j).hom ≫
    Module.Grassmannian.schemeSurjectiveHom 1 (singleLinear 𝕜 A j).dualMap
      (dualMap_singleLinear_surjective 𝕜 A j) ≫
    (piDualityIso 𝕜 A).inv

/-- `grassFactorι 𝕜 A j` is a closed immersion. -/
instance isClosedImmersion_grassFactorι (j : ι) : IsClosedImmersion (grassFactorι 𝕜 A j) := by
  unfold grassFactorι; infer_instance

/-- `grassFactorι 𝕜 A j` commutes with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem grassFactorι_toSpec (j : ι) :
    grassFactorι 𝕜 A j ≫ toSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) =
      toSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) := by
  have h1j := Module.finrank_pos (R := 𝕜) (M := A j); have h1s := one_le_sum_finrank 𝕜 A
  have hsubj : Module.finrank 𝕜 (A j) - (Module.finrank 𝕜 (A j) - 1) = 1 := by omega
  have hsubs : (∑ i, Module.finrank 𝕜 (A i)) - ((∑ i, Module.finrank 𝕜 (A i)) - 1) = 1 := by omega
  have hpi : (piDualityIso 𝕜 A).inv ≫ toSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) =
      toSpec 𝕜 (Module.Dual 𝕜 (∀ i, A i)) 1 := by
    simp only [piDualityIso, Iso.trans_inv, Category.assoc,
      Module.Grassmannian.dualityIso_inv_toSpec, eqToIso_scheme_inv_toSpec hsubs]
  have hfac : (factorDualityIso 𝕜 A j).hom ≫ toSpec 𝕜 (Module.Dual 𝕜 (A j)) 1 =
      toSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) := by
    simp only [factorDualityIso, Iso.trans_hom, Category.assoc, eqToIso_scheme_hom_toSpec hsubj,
      Module.Grassmannian.dualityIso_hom, Module.Grassmannian.dualityHom_toSpec]
  rw [grassFactorι, Category.assoc, Category.assoc, hpi,
    Module.Grassmannian.schemeSurjectiveHom_toSpec, hfac]

private theorem ker_grassFactorι (j : ι) :
    (grassFactorι 𝕜 A j).ker =
      (Module.Grassmannian.schemeSubmoduleVanishingLocus 1
        (LinearMap.ker (singleLinear 𝕜 A j).dualMap)).comap (piDualityIso 𝕜 A).hom := by
  let s := Module.Grassmannian.schemeSurjectiveHom 1 (singleLinear 𝕜 A j).dualMap
    (dualMap_singleLinear_surjective 𝕜 A j)
  rw [grassFactorι, Scheme.Hom.ker_comp_of_isIso]
  have hsq : IsPullback (s ≫ (piDualityIso 𝕜 A).inv) (𝟙 _) (piDualityIso 𝕜 A).hom s :=
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := s ≫ (piDualityIso 𝕜 A).inv)
      (f := s) (g := (piDualityIso 𝕜 A).hom) ⟨by simp⟩).flip
  simpa [s, Module.Grassmannian.ker_schemeSurjectiveHom] using
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback s hsq

private noncomputable def grassFactorMap [DecidableEq ι] {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (j : ι) (N : G(Module.finrank 𝕜 (A j) - 1, B ⊗[𝕜] A j; B)) :
    B ⊗[𝕜] (∀ i, A i) →ₗ[B]
      ((B ⊗[𝕜] A j) ⧸ N.toSubmodule) × (∀ i : {i : ι // i ≠ j}, B ⊗[𝕜] A i.1) :=
  (N.toSubmodule.mkQ ∘ₗ LinearMap.proj j ∘ₗ (TensorProduct.piRight 𝕜 B B A).toLinearMap).prod
    ((LinearMap.pi fun i : {i : ι // i ≠ j} ↦ LinearMap.proj i.1) ∘ₗ
      (TensorProduct.piRight 𝕜 B B A).toLinearMap)

omit [Nonempty ι] [∀ i, Module.Finite 𝕜 (A i)] [∀ i, IsLocalRing (A i)] in
private theorem grassFactorMap_surjective [DecidableEq ι] {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (j : ι) (N : G(Module.finrank 𝕜 (A j) - 1, B ⊗[𝕜] A j; B)) :
    Function.Surjective (grassFactorMap 𝕜 A j N) := by
  rintro ⟨q, rest⟩
  obtain ⟨xj, hxj⟩ := N.toSubmodule.mkQ_surjective q
  let e := TensorProduct.piRight 𝕜 B B A
  let x : ∀ i, B ⊗[𝕜] A i := fun i ↦ if h : i = j then h ▸ xj else rest ⟨i, h⟩
  refine ⟨e.symm x, Prod.ext (by simp [grassFactorMap, e, x, hxj]) (funext fun ⟨i, hi⟩ ↦ by
    change e (e.symm x) i = rest ⟨i, hi⟩; rw [e.apply_symm_apply]; simp [x, hi])⟩

private noncomputable def grassFactorPoint [DecidableEq ι] {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (j : ι) (N : G(Module.finrank 𝕜 (A j) - 1, B ⊗[𝕜] A j; B)) :
    G((∑ i, Module.finrank 𝕜 (A i)) - 1, B ⊗[𝕜] (∀ i, A i); B) :=
  Module.Grassmannian.ofSurjective (grassFactorMap 𝕜 A j N) (grassFactorMap_surjective 𝕜 A j N)
    (fun p ↦ by
      rw [congrFun (Module.rankAtStalk_prod (R := B) (M := (B ⊗[𝕜] A j) ⧸ N.toSubmodule)
          (∀ i : {i : ι // i ≠ j}, B ⊗[𝕜] A i.1)) p,
        Pi.add_apply, N.rankAtStalk_eq p, Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
      have hrest : ∀ i : {i : ι // i ≠ j},
          Module.rankAtStalk (R := B) (B ⊗[𝕜] A i.1) p = Module.finrank 𝕜 (A i.1) := fun i ↦ by
        simp [Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free]
      simp_rw [hrest]
      rw [show (∑ i : {i : ι // i ≠ j}, Module.finrank 𝕜 (A i.1)) =
          ∑ i ∈ Finset.univ.erase j, Module.finrank 𝕜 (A i) from
        Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_erase.2 ⟨i.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.1 hi).1⟩,
            Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]
      have := Finset.add_sum_erase Finset.univ (fun i ↦ Module.finrank 𝕜 (A i)) (Finset.mem_univ j)
      have := Module.finrank_pos (R := 𝕜) (M := A j); omega)

omit [Nonempty ι] in
private theorem toSubmodule_grassFactorPoint [DecidableEq ι] {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (j : ι) (N : G(Module.finrank 𝕜 (A j) - 1, B ⊗[𝕜] A j; B)) :
    (grassFactorPoint 𝕜 A j N).toSubmodule =
      N.toSubmodule.map ((singleLinear 𝕜 A j).baseChange B) := by
  ext z
  rw [grassFactorPoint, Module.Grassmannian.toSubmodule_ofSurjective, LinearMap.mem_ker]
  change (N.toSubmodule.mkQ (TensorProduct.piRight 𝕜 B B A z j),
    fun i : {i : ι // i ≠ j} ↦ TensorProduct.piRight 𝕜 B B A z i.1) = (0, 0) ↔ _
  rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, funext_iff,
    Submodule.mem_map]
  refine ⟨fun ⟨hzj, hzrest⟩ ↦ ⟨TensorProduct.piRight 𝕜 B B A z j, hzj, ?_⟩, fun ⟨x, hx, hxz⟩ ↦ ?_⟩
  · rw [baseChange_singleLinear_apply_eq_piRight_symm]
    apply (TensorProduct.piRight 𝕜 B B A).injective
    rw [LinearEquiv.apply_symm_apply]; ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij, hzrest ⟨i, hij⟩]
  · subst hxz
    rw [baseChange_singleLinear_apply_eq_piRight_symm,
      (TensorProduct.piRight 𝕜 B B A).apply_symm_apply]
    exact ⟨by simpa using hx, fun ⟨i, hi⟩ ↦ Pi.single_eq_of_ne (M := fun k ↦ B ⊗[𝕜] A k) hi x⟩

private theorem toSchemeHom_grassFactorι [DecidableEq ι] {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (j : ι) (N : G(Module.finrank 𝕜 (A j) - 1, B ⊗[𝕜] A j; B)) :
    toSchemeHom N ≫ grassFactorι 𝕜 A j = toSchemeHom (grassFactorPoint 𝕜 A j N) := by
  have h1j := one_le_finrank_factor 𝕜 A j; have h1s := one_le_sum_finrank 𝕜 A
  have hsubj : Module.finrank 𝕜 (A j) - (Module.finrank 𝕜 (A j) - 1) = 1 := by omega
  have hsubs : (∑ i, Module.finrank 𝕜 (A i)) - ((∑ i, Module.finrank 𝕜 (A i)) - 1) = 1 := by omega
  rw [grassFactorι, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq]
  let P₁ : G(1, B ⊗[𝕜] Module.Dual 𝕜 (A j); B) :=
    cast (by rw [hsubj])
      (Module.Grassmannian.dualPoint (rankAtStalk_factor 𝕜 A j) (Nat.sub_le _ _) N)
  let P₂ : G(1, B ⊗[𝕜] Module.Dual 𝕜 (∀ i, A i); B) :=
    cast (by rw [hsubs]) (Module.Grassmannian.dualPoint
      (rankAtStalk_pi 𝕜 A) (Nat.sub_le _ _) (grassFactorPoint 𝕜 A j N))
  have hLHS : toSchemeHom N ≫ (factorDualityIso 𝕜 A j).hom = toSchemeHom P₁ := by
    dsimp only [factorDualityIso, P₁]
    rw [Iso.trans_hom, ← Category.assoc, Module.Grassmannian.dualityIso_hom,
      Module.Grassmannian.toSchemeHom_dualityHom, toSchemeHom_eqToIso_scheme_hom hsubj]
  have hRHS : toSchemeHom (grassFactorPoint 𝕜 A j N) ≫ (piDualityIso 𝕜 A).hom = toSchemeHom P₂ := by
    dsimp only [piDualityIso, P₂]
    rw [Iso.trans_hom, ← Category.assoc, Module.Grassmannian.dualityIso_hom,
      Module.Grassmannian.toSchemeHom_dualityHom, toSchemeHom_eqToIso_scheme_hom hsubs]
  rw [hLHS, Module.Grassmannian.toSchemeHom_schemeSurjectiveHom, hRHS]
  congr 1; ext z
  rw [Module.Grassmannian.toSubmodule_comapSurjective, Submodule.mem_comap,
    toSubmodule_cast_point hsubj, toSubmodule_cast_point hsubs,
    Module.Grassmannian.mem_toSubmodule_dualPoint_iff,
    Module.Grassmannian.mem_toSubmodule_dualPoint_iff, toSubmodule_grassFactorPoint]
  simp only [Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun x _ ↦ by rw [baseChangeEvaluation_dualMap]

omit [Nonempty ι] in
private theorem hilbIdealLocus_grassFactorPoint [DecidableEq ι] {B : Type u} [CommRing B]
    [Algebra 𝕜 B] (j : ι) (N : G(Module.finrank 𝕜 (A j) - 1, B ⊗[𝕜] A j; B)) :
    (grassFactorPoint 𝕜 A j N).hilbIdealLocus = N.hilbIdealLocus := by
  let sB := (singleLinear 𝕜 A j).baseChange B
  let pB := (LinearMap.proj j : (∀ i, A i) →ₗ[𝕜] A j).baseChange B
  have hpBsB : ∀ x : B ⊗[𝕜] A j, pB (sB x) = x := fun x ↦ by
    dsimp only [sB, pB]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show (LinearMap.proj j : (∀ i, A i) →ₗ[𝕜] A j) ∘ₗ singleLinear 𝕜 A j = LinearMap.id by
        ext a; simp only [LinearMap.comp_apply, LinearMap.proj_apply, singleLinear,
          LinearMap.single_apply, Pi.single_eq_same, LinearMap.id_apply],
      LinearMap.baseChange_id, LinearMap.id_apply]
  let qProj := Submodule.mapQ (grassFactorPoint 𝕜 A j N).toSubmodule N.toSubmodule pB (by
    rw [toSubmodule_grassFactorPoint]; rintro _ ⟨x, hx, rfl⟩
    change pB (sB x) ∈ N.toSubmodule; rwa [hpBsB])
  let qIncl := Submodule.mapQ N.toSubmodule (grassFactorPoint 𝕜 A j N).toSubmodule sB (by
    rw [toSubmodule_grassFactorPoint]; intro x hx; exact Submodule.mem_comap.2 ⟨x, hx, rfl⟩)
  refine le_antisymm
    (Module.Grassmannian.hilbIdealLocus_le_iff _ _ |>.2 fun s φ z hz ↦ ?_)
    (Module.Grassmannian.hilbIdealLocus_le_iff _ _ |>.2 fun a ψ x hx ↦ ?_)
  · rw [toSubmodule_grassFactorPoint] at hz; rcases hz with ⟨x, hx, rfl⟩
    rw [mul_baseChange_singleLinear]
    exact Module.Grassmannian.apply_mkQ_mul_mem_hilbIdealLocus (φ.comp qIncl) (s j) hx
  · have hx' : (singleLinear 𝕜 A j).baseChange B x ∈ (grassFactorPoint 𝕜 A j N).toSubmodule := by
      rw [toSubmodule_grassFactorPoint]; exact ⟨x, hx, rfl⟩
    have h1 := Module.Grassmannian.apply_mkQ_mul_mem_hilbIdealLocus
      (ψ.comp qProj) (singleLinear 𝕜 A j a) hx'
    rw [mul_baseChange_singleLinear,
      show singleLinear 𝕜 A j a j = a by
        simp only [singleLinear, LinearMap.single_apply, Pi.single_eq_same]] at h1
    have hproj : qProj ((grassFactorPoint 𝕜 A j N).toSubmodule.mkQ
        ((singleLinear 𝕜 A j).baseChange B (((1 : B) ⊗ₜ[𝕜] a) * x))) =
        N.toSubmodule.mkQ (((1 : B) ⊗ₜ[𝕜] a) * x) := by
      change N.toSubmodule.mkQ (pB (sB (((1 : B) ⊗ₜ[𝕜] a) * x))) = _; rw [hpBsB]
    simpa only [LinearMap.comp_apply, hproj] using h1

private theorem comap_grassFactorι_schemeHilbIdealLocus (j : ι) :
    (schemeHilbIdealLocus 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)).comap
        (grassFactorι 𝕜 A j) =
      schemeHilbIdealLocus 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) := by
  classical
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  let X := scheme 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1)
  let B : Type u := Γ(X, U)
  let h : Spec (.of B) ⟶ X := U.2.fromSpec
  let φ : CommRingCat.of 𝕜 ⟶ CommRingCat.of B :=
    (Scheme.Spec.preimage (h ≫ toSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1))).unop
  let := φ.hom.toAlgebra
  have hh_spec : h ≫ toSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) =
      Spec.map (CommRingCat.ofHom (algebraMap 𝕜 B)) :=
    (Scheme.Spec.map_preimage (h ≫ toSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1))).symm
  obtain ⟨N, hN⟩ := Module.Grassmannian.exists_toSchemeHom_eq h hh_spec
  let J : Ideal Γ(X, U) := N.hilbIdealLocus
  refine (ideal_eq_of_comap_fromSpec U _ J (by
    change ((schemeHilbIdealLocus 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)).comap
      (grassFactorι 𝕜 A j)).comap h = _
    rw [← Scheme.IdealSheafData.comap_comp, ← hN, toSchemeHom_grassFactorι,
      Module.Grassmannian.comap_toSchemeHom_schemeHilbIdealLocus,
      hilbIdealLocus_grassFactorPoint]; rfl)).trans (ideal_eq_of_comap_fromSpec U _ J (by
    change (schemeHilbIdealLocus 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1)).comap h = _
    rw [← hN, Module.Grassmannian.comap_toSchemeHom_schemeHilbIdealLocus]; rfl)).symm

/-- For each factor `j : ι`, the closed immersion
`Hilb_{r_j - 1} (Spec (A j)) ⟶ Hilb_{r - 1} (Spec (∀ i, A i))`. -/
noncomputable def hilbFactorι (j : ι) :
    hilbScheme 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) ⟶
      hilbScheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) :=
  IsClosedImmersion.lift (hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1))
    (hilbToGrassmannian 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) ≫ grassFactorι 𝕜 A j) (by
      rw [ker_hilbToGrassmannian, Scheme.Hom.ker_comp, ker_hilbToGrassmannian,
        ← comap_grassFactorι_schemeHilbIdealLocus 𝕜 A j,
        Scheme.IdealSheafData.map_comap_of_isClosedImmersion]; exact le_sup_left)

/-- `hilbFactorι 𝕜 A j` intertwines `hilbToGrassmannian` with `grassFactorι 𝕜 A j`. -/
@[reassoc (attr := simp)]
theorem hilbFactorι_hilbToGrassmannian (j : ι) :
    hilbFactorι 𝕜 A j ≫ hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) =
      hilbToGrassmannian 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) ≫ grassFactorι 𝕜 A j :=
  IsClosedImmersion.lift_fac _ _ _

/-- `hilbFactorι 𝕜 A j` commutes with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem hilbFactorι_hilbToSpec (j : ι) :
    hilbFactorι 𝕜 A j ≫ hilbToSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) =
      hilbToSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) := by
  rw [← hilbToGrassmannian_toSpec, hilbFactorι_hilbToGrassmannian_assoc, grassFactorι_toSpec,
    hilbToGrassmannian_toSpec]

/-- `hilbFactorι 𝕜 A j` is a closed immersion. -/
instance isClosedImmersion_hilbFactorι (j : ι) : IsClosedImmersion (hilbFactorι 𝕜 A j) := by
  have : IsClosedImmersion (hilbFactorι 𝕜 A j ≫
      hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)) := by
    rw [hilbFactorι_hilbToGrassmannian]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (hilbFactorι 𝕜 A j)
    (hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1))

private noncomputable def factorIdealSheaf (j : ι) :
    (hilbScheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)).IdealSheafData :=
  (grassFactorι 𝕜 A j).ker.comap
    (hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1))

private theorem ker_hilbFactorι (j : ι) :
    (hilbFactorι 𝕜 A j).ker = factorIdealSheaf 𝕜 A j := by
  let ιH := hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion (hilbFactorι 𝕜 A j) ιH,
    hilbFactorι_hilbToGrassmannian, Scheme.Hom.ker_comp, ker_hilbToGrassmannian,
    ← comap_grassFactorι_schemeHilbIdealLocus 𝕜 A j,
    Scheme.IdealSheafData.map_comap_of_isClosedImmersion, Scheme.IdealSheafData.comap_sup,
    show (schemeHilbIdealLocus 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)).comap ιH = ⊥ by
      simpa [ιH] using Scheme.Hom.comap_ker_comp_of_isClosedImmersion (𝟙 _) ιH, bot_sup_eq]
  rfl

private theorem factorIdealSheaf_sup_eq_top {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    factorIdealSheaf 𝕜 A j₁ ⊔ factorIdealSheaf 𝕜 A j₂ = ⊤ := by
  dsimp only [factorIdealSheaf]
  rw [ker_grassFactorι, ker_grassFactorι, ← Scheme.IdealSheafData.comap_sup,
    ← Scheme.IdealSheafData.comap_sup, ← Module.Grassmannian.schemeSubmoduleVanishingLocus_sup,
    ker_dualMap_singleLinear_sup_eq_top 𝕜 A hne,
    Module.Grassmannian.schemeSubmoduleVanishingLocus_top_of_one_le le_rfl,
    Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]

private theorem exists_submoduleVanishingIdeal_eq_bot_of_isLocalRing {B : Type u} [CommRing B]
    [Algebra 𝕜 B] [IsLocalRing B]
    (N : G((∑ i, Module.finrank 𝕜 (A i)) - 1, B ⊗[𝕜] (∀ i, A i); B))
    (hN : N.hilbIdealLocus = ⊥) :
    ∃ j : ι,
      Module.Grassmannian.submoduleVanishingIdeal
        (cast (by have := one_le_sum_finrank 𝕜 A; congr 1; omega)
          (Module.Grassmannian.dualPoint (rankAtStalk_pi 𝕜 A) (Nat.sub_le _ _) N) :
          G(1, B ⊗[𝕜] Module.Dual 𝕜 (∀ i, A i); B))
        (LinearMap.ker (singleLinear 𝕜 A j).dualMap) = ⊥ := by
  classical
  let e : B ⊗[𝕜] (∀ i, A i) ≃ₐ[B] ∀ i, B ⊗[𝕜] A i := Algebra.TensorProduct.piRight 𝕜 B B A
  let I : Ideal (B ⊗[𝕜] (∀ i, A i)) := N.hilbIdeal hN
  let I' : Ideal (∀ i, B ⊗[𝕜] A i) := I.map e.toRingHom
  let Ifac : ∀ i, Ideal (B ⊗[𝕜] A i) := fun i ↦ I'.map (Pi.evalRingHom (fun i ↦ B ⊗[𝕜] A i) i)
  let Q : Type u := (B ⊗[𝕜] (∀ i, A i)) ⧸ I
  let Qfac : ι → Type u := fun i ↦ (B ⊗[𝕜] A i) ⧸ Ifac i
  have hmapI : (I.restrictScalars B).map e.toLinearMap = I'.restrictScalars B := by
    ext x; simp only [Submodule.mem_map, Submodule.restrictScalars_mem, AlgEquiv.toLinearMap_apply]
    exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).symm
  obtain ⟨eQ⟩ : Nonempty (Q ≃ₗ[B] ∀ i, Qfac i) :=
    ⟨(Submodule.Quotient.restrictScalarsEquiv B I).symm.trans
      ((Submodule.Quotient.equiv (I.restrictScalars B) (I'.restrictScalars B) e.toLinearEquiv
        hmapI).trans ((Submodule.Quotient.restrictScalarsEquiv B I').trans (piQuotLinearEquiv I')))⟩
  have hfinFac : ∀ i, Module.Finite B (Qfac i) := fun i ↦
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ B (Ifac i)).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Module.Projective B Q := Module.Grassmannian.instProjectiveQuotientHilbIdeal N hN
  have hprojFac : ∀ i, Module.Projective B (Qfac i) := fun i ↦ projective_of_linearEquiv_pi eQ i
  have hflatFac : ∀ i, Module.Flat B (Qfac i) := fun i ↦ Module.Flat.of_projective
  let m : PrimeSpectrum B := ⟨IsLocalRing.maximalIdeal B,
    (IsLocalRing.maximalIdeal.isMaximal B).isPrime⟩
  have hle : ∀ i, Module.rankAtStalk (R := B) (Qfac i) m ≤ Module.finrank 𝕜 (A i) := fun i ↦ by
    rw [Module.rankAtStalk_eq]
    have h1 := LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.mkₐ B (Ifac i)).toLinearMap.baseChange m.asIdeal.ResidueField)
      (LinearMap.lTensor_surjective m.asIdeal.ResidueField
        (g := (Ideal.Quotient.mkₐ B (Ifac i)).toLinearMap) Ideal.Quotient.mk_surjective)
    rwa [← Module.rankAtStalk_eq (M := B ⊗[𝕜] A i) m, Module.rankAtStalk_baseChange,
      rankAtStalk_factor] at h1
  have hsum : ∑ i, Module.rankAtStalk (R := B) (Qfac i) m = (∑ i, Module.finrank 𝕜 (A i)) - 1 := by
    have h1 := Module.Grassmannian.rankAtStalk_quotient_hilbIdeal N hN m
    rwa [Module.rankAtStalk_eq_of_equiv eQ, Module.rankAtStalk_pi, finsum_eq_sum_of_fintype] at h1
  obtain ⟨j, ⟨_, hrest⟩, _⟩ := exists_unique_sub_one_of_sum_eq_sub_one
    (fun i ↦ Module.finrank 𝕜 (A i)) (fun i ↦ Module.rankAtStalk (R := B) (Qfac i) m)
    (one_le_finrank_factor 𝕜 A) hle hsum
  have hbot : ∀ i, i ≠ j → Ifac i = ⊥ := fun i hij ↦ by
    have hbij : Function.Bijective (Ideal.Quotient.mkₐ B (Ifac i)).toLinearMap :=
      Module.bijective_of_surjective_of_rankAtStalk_eq Ideal.Quotient.mk_surjective fun p hp ↦ by
        rw [show (⟨p, hp.isPrime⟩ : PrimeSpectrum B) = m from
          PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hp),
          hrest i hij, Module.rankAtStalk_baseChange, rankAtStalk_factor]
    rw [eq_bot_iff]; intro x hx; exact hbij.1 (by simp [Ideal.Quotient.eq_zero_iff_mem.2 hx])
  refine ⟨j, ?_⟩
  rw [Module.Grassmannian.submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
  intro φ hφ
  have h1 := one_le_sum_finrank 𝕜 A
  have hsub : (∑ i, Module.finrank 𝕜 (A i)) - ((∑ i, Module.finrank 𝕜 (A i)) - 1) = 1 := by omega
  rw [toSubmodule_cast_point hsub, Module.Grassmannian.mem_toSubmodule_dualPoint_iff]
  intro x hx
  have hex : e x ∈ I' := Ideal.mem_map_of_mem _ ((Module.Grassmannian.mem_hilbIdeal N hN).2 hx)
  have hx_eq : x = (singleLinear 𝕜 A j).baseChange B (e x j) := by
    rw [baseChange_singleLinear_apply_eq_piRight_symm]; apply e.injective
    have hsymm : e ((TensorProduct.piRight 𝕜 B B A).symm (Pi.single j (e x j))) =
        Pi.single j (e x j) := (TensorProduct.piRight 𝕜 B B A).apply_symm_apply _
    rw [hsymm]; ext i
    by_cases hij : i = j
    · subst hij; simp
    · rw [Pi.single_eq_of_ne hij]
      have hmem : e x i ∈ Ifac i := Ideal.mem_map_of_mem _ hex
      rwa [hbot i hij, Ideal.mem_bot] at hmem
  rw [hx_eq, baseChangeEvaluation_dualMap, LinearMap.baseChange_tmul, LinearMap.mem_ker.1 hφ,
    TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]

private theorem iInf_factorIdealSheaf_eq_bot : (⨅ j : ι, factorIdealSheaf 𝕜 A j) = ⊥ := by
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  let H := hilbScheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)
  let B : Type u := Γ(H, U)
  let h : Spec (.of B) ⟶ H := U.2.fromSpec
  let φ : CommRingCat.of 𝕜 ⟶ CommRingCat.of B :=
    (Scheme.Spec.preimage (h ≫ hilbToSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1))).unop
  let := φ.hom.toAlgebra
  have hh_spec : h ≫ hilbToSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) =
      Spec.map (CommRingCat.ofHom (algebraMap 𝕜 B)) :=
    (Scheme.Spec.map_preimage
      (h ≫ hilbToSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1))).symm
  let pair := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv 𝕜 (∀ i, A i)
    ((∑ i, Module.finrank 𝕜 (A i)) - 1) B).symm ⟨h, hh_spec⟩
  let N := pair.1
  have hN : N.hilbIdealLocus = ⊥ := pair.2
  have hN_hom : toSchemeHom N =
      h ≫ hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) :=
    Module.Grassmannian.toSchemeHom_schemeHilbIdealLocusHomEquiv_symm_apply ⟨h, hh_spec⟩
  have h1 := one_le_sum_finrank 𝕜 A
  have hsub : (∑ i, Module.finrank 𝕜 (A i)) - ((∑ i, Module.finrank 𝕜 (A i)) - 1) = 1 := by omega
  let P : G(1, B ⊗[𝕜] Module.Dual 𝕜 (∀ i, A i); B) :=
    cast (by rw [hsub]) (Module.Grassmannian.dualPoint (rankAtStalk_pi 𝕜 A) (Nat.sub_le _ _) N)
  have hP_hom : h ≫ hilbToGrassmannian 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) ≫
      (piDualityIso 𝕜 A).hom = toSchemeHom P := by
    rw [← Category.assoc, ← hN_hom]; dsimp only [piDualityIso, P]
    rw [Iso.trans_hom, ← Category.assoc, Module.Grassmannian.dualityIso_hom,
      Module.Grassmannian.toSchemeHom_dualityHom, toSchemeHom_eqToIso_scheme_hom hsub]
  have hideal : ∀ j : ι, (factorIdealSheaf 𝕜 A j).ideal U =
      Module.Grassmannian.submoduleVanishingIdeal P (LinearMap.ker (singleLinear 𝕜 A j).dualMap) :=
    fun j ↦ ideal_eq_of_comap_fromSpec U _ _ (by
      change (factorIdealSheaf 𝕜 A j).comap h = _; dsimp only [factorIdealSheaf]
      rw [ker_grassFactorι, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, hP_hom, Module.Grassmannian.schemeSubmoduleVanishingLocus_def,
        Module.Grassmannian.comap_toSchemeHom_schemeIdealLocus]; rfl)
  simp_rw [hideal]
  refine ideal_eq_bot_of_forall_localization_atPrime _ fun p ↦ ?_
  let Bp := Localization.AtPrime p.asIdeal
  let g : B →ₐ[𝕜] Bp := IsScalarTower.toAlgHom 𝕜 B Bp
  let Np := Module.Grassmannian.map g N
  obtain ⟨j, hj⟩ := exists_submoduleVanishingIdeal_eq_bot_of_isLocalRing 𝕜 A Np
    (Module.Grassmannian.hilbIdealLocus_map_eq_bot hN g)
  have hmapP : Module.Grassmannian.map g P =
      cast (by rw [hsub])
        (Module.Grassmannian.dualPoint (rankAtStalk_pi 𝕜 A) (Nat.sub_le _ _) Np) := by
    have hmap_cast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
        (Q : G(k₁, B ⊗[𝕜] Module.Dual 𝕜 (∀ i, A i); B)),
        Module.Grassmannian.map g (cast (by rw [hk]) Q :
          G(k₂, B ⊗[𝕜] Module.Dual 𝕜 (∀ i, A i); B)) =
          cast (by rw [hk]) (Module.Grassmannian.map g Q) := fun hk _ ↦ by subst hk; rfl
    dsimp only [P, Np]; rw [hmap_cast hsub, Module.Grassmannian.map_dualPoint]
  have hj' : Ideal.map (algebraMap B Bp)
      (Module.Grassmannian.submoduleVanishingIdeal P
        (LinearMap.ker (singleLinear 𝕜 A j).dualMap)) = ⊥ := by
    change Ideal.map g _ = ⊥; rw [← Module.Grassmannian.submoduleVanishingIdeal_map, hmapP, hj]
  rw [eq_bot_iff]; exact (Ideal.map_mono (iInf_le _ j)).trans hj'.le

private theorem isCompl_factorIdealSheaf [DecidableEq ι] (j : ι) :
    IsCompl (factorIdealSheaf 𝕜 A j) ((Finset.univ.erase j).inf (factorIdealSheaf 𝕜 A)) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, ← Finset.inf_insert, Finset.insert_erase (Finset.mem_univ j),
      Finset.inf_eq_iInf]
    simp [iInf_factorIdealSheaf_eq_bot 𝕜 A]
  · rw [codisjoint_iff, ← Scheme.IdealSheafData.disjoint_support_iff_sup_eq_top,
      Scheme.IdealSheafData.support_finset_inf, Finset.disjoint_sup_right]
    intro i hi; rw [Scheme.IdealSheafData.disjoint_support_iff_sup_eq_top]
    exact factorIdealSheaf_sup_eq_top 𝕜 A (Finset.mem_erase.1 hi).1.symm

private noncomputable def factorIdealSheafIso (j : ι) :
    hilbScheme 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1) ≅ (factorIdealSheaf 𝕜 A j).subscheme := by
  have hker : (factorIdealSheaf 𝕜 A j).subschemeι.ker = (hilbFactorι 𝕜 A j).ker := by
    rw [ker_subschemeι, ker_hilbFactorι]
  have : IsIso (IsClosedImmersion.lift (factorIdealSheaf 𝕜 A j).subschemeι
      (hilbFactorι 𝕜 A j) hker.le) := IsClosedImmersion.isIso_lift _ _ hker
  exact asIso (IsClosedImmersion.lift (factorIdealSheaf 𝕜 A j).subschemeι
    (hilbFactorι 𝕜 A j) hker.le)

private theorem factorIdealSheafIso_hom_subschemeι (j : ι) :
    (factorIdealSheafIso 𝕜 A j).hom ≫ (factorIdealSheaf 𝕜 A j).subschemeι = hilbFactorι 𝕜 A j :=
  IsClosedImmersion.lift_fac _ _ _

/-- Each `hilbFactorι 𝕜 A j` is an open immersion. -/
instance isOpenImmersion_hilbFactorι (j : ι) : IsOpenImmersion (hilbFactorι 𝕜 A j) := by
  classical
  have : IsOpenImmersion (factorIdealSheaf 𝕜 A j).subschemeι :=
    Scheme.IdealSheafData.isOpenImmersion_subschemeι_of_isCompl_left
      (isCompl_factorIdealSheaf 𝕜 A j)
  rw [← factorIdealSheafIso_hom_subschemeι 𝕜 A j]
  exact IsOpenImmersion.comp (factorIdealSheafIso 𝕜 A j).hom (factorIdealSheaf 𝕜 A j).subschemeι

/-- The canonical morphism
`∐ j, Hilb_{r_j - 1} (Spec (A j)) ⟶ Hilb_{r - 1} (Spec (∀ i, A i))`. -/
noncomputable def hilbFactorCoprod :
    (∐ fun j : ι ↦ hilbScheme 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1)) ⟶
      hilbScheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) :=
  Sigma.desc (hilbFactorι 𝕜 A)

/-- Composing the `j`-th coproduct injection with `hilbFactorCoprod` recovers `hilbFactorι 𝕜 A j`.
-/
@[reassoc (attr := simp)]
theorem ι_hilbFactorCoprod (j : ι) :
    Sigma.ι (fun i : ι ↦ hilbScheme 𝕜 (A i) (Module.finrank 𝕜 (A i) - 1)) j ≫
        hilbFactorCoprod 𝕜 A =
      hilbFactorι 𝕜 A j :=
  Sigma.ι_comp_desc _ _

/-- `hilbFactorCoprod 𝕜 A` commutes with the structure morphisms to `Spec 𝕜`. -/
@[reassoc (attr := simp)]
theorem hilbFactorCoprod_hilbToSpec :
    hilbFactorCoprod 𝕜 A ≫ hilbToSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) =
      Sigma.desc (fun j ↦ hilbToSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1)) := by
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  rw [ι_hilbFactorCoprod_assoc, Sigma.ι_comp_desc, hilbFactorι_hilbToSpec]

/-- **Lemma 2.3 (`isIso_hilbFactorCoprod`)**: `hilbFactorCoprod 𝕜 A` is an isomorphism of schemes
over `Spec 𝕜`. -/
instance isIso_hilbFactorCoprod : IsIso (hilbFactorCoprod 𝕜 A) := by
  let H := hilbScheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1)
  have hrange : ∀ j : ι,
      ((hilbFactorι 𝕜 A j).opensRange : Set H) = ((factorIdealSheaf 𝕜 A j).support : Set H) :=
    fun j ↦ by
      rw [Scheme.Hom.coe_opensRange, ← Scheme.IdealSheafData.range_subschemeι,
        ← factorIdealSheafIso_hom_subschemeι 𝕜 A j]
      ext x; refine ⟨fun ⟨y, hy⟩ ↦ ⟨(factorIdealSheafIso 𝕜 A j).hom y, hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨(factorIdealSheafIso 𝕜 A j).inv y, ?_⟩⟩
      change ((factorIdealSheafIso 𝕜 A j).inv ≫ (factorIdealSheafIso 𝕜 A j).hom ≫
        (factorIdealSheaf 𝕜 A j).subschemeι) y = x
      rw [Iso.inv_hom_id_assoc]; exact hy
  have hcov : ⨆ j : ι, (hilbFactorι 𝕜 A j).opensRange = ⊤ := by
    classical
    apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    simp_rw [hrange]; ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
    have hx : x ∈ (Finset.univ.inf (factorIdealSheaf 𝕜 A)).support := by
      rw [Finset.inf_eq_iInf]
      simp only [Finset.mem_univ, iInf_true, iInf_factorIdealSheaf_eq_bot 𝕜 A,
        Scheme.IdealSheafData.support_bot]; trivial
    rw [Scheme.IdealSheafData.support_finset_inf] at hx
    have hsup : ∀ (s : Finset ι), x ∈ s.sup (fun j ↦ (factorIdealSheaf 𝕜 A j).support) →
        ∃ j ∈ s, x ∈ (factorIdealSheaf 𝕜 A j).support := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro h; exact h.elim
      | insert a t _ ih =>
        rw [Finset.sup_insert]
        rintro (ha | ht)
        · exact ⟨a, Finset.mem_insert_self a t, ha⟩
        · obtain ⟨j, hj, hxj⟩ := ih ht; exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
    obtain ⟨j, _, hxj⟩ := hsup Finset.univ hx; exact ⟨j, hxj⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ι ↦ (hilbFactorι 𝕜 A j).opensRange) := by
    intro j₁ j₂ hne
    change Disjoint (hilbFactorι 𝕜 A j₁).opensRange (hilbFactorι 𝕜 A j₂).opensRange
    rw [← TopologicalSpace.Opens.coe_disjoint, hrange j₁, hrange j₂, Set.disjoint_iff]
    intro x ⟨h₁, h₂⟩
    have hbot : (factorIdealSheaf 𝕜 A j₁).support ⊓ (factorIdealSheaf 𝕜 A j₂).support = ⊥ :=
      disjoint_iff.1 (Scheme.IdealSheafData.disjoint_support_iff_sup_eq_top.2
        (factorIdealSheaf_sup_eq_top 𝕜 A hne))
    exact (hbot ▸ ⟨h₁, h₂⟩ : x ∈ (⊥ : TopologicalSpace.Closeds H))
  exact (Limits.Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk _ (hilbFactorι 𝕜 A))).1
    (AlgebraicGeometry.nonempty_isColimit_cofanMk_of (hilbFactorι 𝕜 A) hcov hdisj)

/-- **Lemma 2.3 (`lem_subschemes_of_a_finite_scheme`)**: for a finite disjoint union of finite
local schemes `∐ i, Spec (A i) ≅ Spec (∀ i, A i)` of degrees `r_i = dim_𝕜 (A i)` and total degree
`r = ∑ i, r_i`, the affine Hilbert scheme of degree-`(r - 1)` subschemes decomposes canonically as
`∐ i, Hilb_{r_i - 1} (Spec (A i)) ≅ Hilb_{r - 1} (Spec (∀ i, A i))`. -/
noncomputable def hilbProdIsoCoprod :
    (∐ fun i : ι ↦ hilbScheme 𝕜 (A i) (Module.finrank 𝕜 (A i) - 1)) ≅
      hilbScheme 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) :=
  asIso (hilbFactorCoprod 𝕜 A)

/-- The forward morphism of `hilbProdIsoCoprod` is `hilbFactorCoprod`. -/
@[simp]
theorem hilbProdIsoCoprod_hom : (hilbProdIsoCoprod 𝕜 A).hom = hilbFactorCoprod 𝕜 A := by rfl

/-- `hilbProdIsoCoprod` is an isomorphism over `Spec 𝕜`. -/
@[reassoc]
theorem hilbProdIsoCoprod_hom_toSpec :
    (hilbProdIsoCoprod 𝕜 A).hom ≫ hilbToSpec 𝕜 (∀ i, A i) ((∑ i, Module.finrank 𝕜 (A i)) - 1) =
      Sigma.desc (fun j ↦ hilbToSpec 𝕜 (A j) (Module.finrank 𝕜 (A j) - 1)) :=
  hilbFactorCoprod_hilbToSpec 𝕜 A

/-- **`𝕜`-point bijection for Lemma 2.3**: ideals `I ⊆ ∀ i, A i` with
`dim_𝕜 ((∀ i, A i) ⧸ I) = (∑ i, r_i) - 1` correspond bijectively to pairs `(j, I_j)` where `j : ι`
and `I_j ⊆ A j` has `dim_𝕜 (A j ⧸ I_j) = r_j - 1`. -/
noncomputable def idealDegPredPiEquiv :
    {I : Ideal (∀ i, A i) //
      Module.finrank 𝕜 ((∀ i, A i) ⧸ I) = (∑ i, Module.finrank 𝕜 (A i)) - 1} ≃
      Σ j : ι, {I : Ideal (A j) // Module.finrank 𝕜 (A j ⧸ I) = Module.finrank 𝕜 (A j) - 1} := by
  classical
  have huniq : ∀ I : {I : Ideal (∀ i, A i) //
      Module.finrank 𝕜 ((∀ i, A i) ⧸ I) = (∑ i, Module.finrank 𝕜 (A i)) - 1},
      ∃! j : ι,
        Module.finrank 𝕜 (A j ⧸ I.1.map (Pi.evalRingHom A j)) = Module.finrank 𝕜 (A j) - 1 ∧
        ∀ i, i ≠ j →
          Module.finrank 𝕜 (A i ⧸ I.1.map (Pi.evalRingHom A i)) = Module.finrank 𝕜 (A i) := by
    rintro ⟨I, hI⟩
    have : ∀ i, Module.Finite 𝕜 (A i ⧸ I.map (Pi.evalRingHom A i)) := fun i ↦
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ 𝕜 (I.map (Pi.evalRingHom A i))).toLinearMap
        Ideal.Quotient.mk_surjective
    exact exists_unique_sub_one_of_sum_eq_sub_one (fun i ↦ Module.finrank 𝕜 (A i))
      (fun i ↦ Module.finrank 𝕜 (A i ⧸ I.map (Pi.evalRingHom A i))) (one_le_finrank_factor 𝕜 A)
      (fun i ↦ LinearMap.finrank_le_finrank_of_surjective
        (f := (Ideal.Quotient.mkₐ 𝕜 (I.map (Pi.evalRingHom A i))).toLinearMap)
        Ideal.Quotient.mk_surjective)
      (by rw [← Module.finrank_pi_fintype 𝕜, ← (piQuotLinearEquiv (B := 𝕜) I).finrank_eq, hI])
  let embIdeal (j : ι) (J : Ideal (A j)) : Ideal (∀ i, A i) :=
    { carrier := {f | f j ∈ J ∧ ∀ i, i ≠ j → f i = 0}
      zero_mem' := ⟨J.zero_mem, fun _ _ ↦ rfl⟩
      add_mem' := fun {f g} hf hg ↦ ⟨J.add_mem hf.1 hg.1, fun i hi ↦ by
        simp [hf.2 i hi, hg.2 i hi]⟩
      smul_mem' := fun a {f} hf ↦ ⟨J.mul_mem_left (a j) hf.1, fun i hi ↦ by simp [hf.2 i hi]⟩ }
  have hemb_self : ∀ (j : ι) (J : Ideal (A j)), (embIdeal j J).map (Pi.evalRingHom A j) = J :=
    fun j J ↦ by
      ext x; rw [Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval j)]
      exact ⟨fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf.1,
        fun hx ↦ ⟨Pi.single j x, ⟨by simpa using hx, fun i hi ↦ by simp [hi]⟩, by simp⟩⟩
  have hemb_ne : ∀ (j : ι) (J : Ideal (A j)) (i : ι), i ≠ j →
      (embIdeal j J).map (Pi.evalRingHom A i) = ⊥ := fun j J i hi ↦ by
    ext x; rw [Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval i), Ideal.mem_bot]
    exact ⟨fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf.2 i hi, fun hx ↦ ⟨0, (embIdeal j J).zero_mem, hx.symm⟩⟩
  have hemb_fin : ∀ (j : ι) (J : Ideal (A j)),
      Module.finrank 𝕜 (A j ⧸ J) = Module.finrank 𝕜 (A j) - 1 →
      Module.finrank 𝕜 ((∀ i, A i) ⧸ embIdeal j J) = (∑ i, Module.finrank 𝕜 (A i)) - 1 := by
    intro j J hJ
    have : ∀ i, Module.Finite 𝕜 (A i ⧸ (embIdeal j J).map (Pi.evalRingHom A i)) := fun i ↦
      Module.Finite.of_surjective
        (Ideal.Quotient.mkₐ 𝕜 ((embIdeal j J).map (Pi.evalRingHom A i))).toLinearMap
        Ideal.Quotient.mk_surjective
    rw [(piQuotLinearEquiv (B := 𝕜) (embIdeal j J)).finrank_eq, Module.finrank_pi_fintype 𝕜,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hemb_self, hJ]
    have herase : ∑ i ∈ Finset.univ.erase j,
        Module.finrank 𝕜 (A i ⧸ (embIdeal j J).map (Pi.evalRingHom A i)) =
        ∑ i ∈ Finset.univ.erase j, Module.finrank 𝕜 (A i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hemb_ne j J i (Finset.mem_erase.1 hi).1]
        exact (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq
    rw [herase]
    have := Finset.add_sum_erase Finset.univ (fun i ↦ Module.finrank 𝕜 (A i)) (Finset.mem_univ j)
    have := one_le_finrank_factor 𝕜 A j; omega
  refine
    { toFun := fun I ↦
        ⟨(huniq I).choose, ⟨I.1.map (Pi.evalRingHom A (huniq I).choose), (huniq I).choose_spec.1.1⟩⟩
      invFun := fun ⟨j, ⟨J, hJ⟩⟩ ↦ ⟨embIdeal j J, hemb_fin j J hJ⟩
      left_inv := fun ⟨I, hI⟩ ↦ by
        apply Subtype.ext; ext f; rw [mem_ideal_pi_iff I f]
        let j := (huniq ⟨I, hI⟩).choose
        have hspec := (huniq ⟨I, hI⟩).choose_spec.1
        change (f j ∈ I.map (Pi.evalRingHom A j) ∧ ∀ i, i ≠ j → f i = 0) ↔ _
        have hbot : ∀ i, i ≠ j → I.map (Pi.evalRingHom A i) = ⊥ := fun i hi ↦ by
          have hadd := Submodule.finrank_quotient_add_finrank
            ((I.map (Pi.evalRingHom A i)).restrictScalars 𝕜)
          have hq : Module.finrank 𝕜 (A i ⧸ (I.map (Pi.evalRingHom A i)).restrictScalars 𝕜) =
              Module.finrank 𝕜 (A i) := by
            rw [← (Submodule.Quotient.restrictScalarsEquiv 𝕜 _).finrank_eq]; exact hspec.2 i hi
          have hsub : (I.map (Pi.evalRingHom A i)).restrictScalars 𝕜 = ⊥ :=
            Submodule.finrank_eq_zero.1 (by omega)
          exact Ideal.ext fun x ↦ by
            simpa using congrArg (fun S : Submodule 𝕜 (A i) ↦ x ∈ S) hsub
        refine ⟨fun ⟨hfj, hrest⟩ i ↦ ?_, fun hall ↦ ⟨hall j, fun i hi ↦ ?_⟩⟩
        · by_cases hij : i = j
          · subst hij; exact hfj
          · rw [hrest i hij]; exact Ideal.zero_mem _
        · have := hall i; rwa [hbot i hi, Ideal.mem_bot] at this
      right_inv := fun ⟨j, ⟨J, hJ⟩⟩ ↦ by
        let I : {I : Ideal (∀ i, A i) //
            Module.finrank 𝕜 ((∀ i, A i) ⧸ I) = (∑ i, Module.finrank 𝕜 (A i)) - 1} :=
          ⟨embIdeal j J, hemb_fin j J hJ⟩
        have hj_eq : (huniq I).choose = j :=
          ((huniq I).choose_spec.2 j ⟨by rw [hemb_self, hJ], fun i hi ↦ by
            rw [hemb_ne j J i hi]; exact (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq⟩).symm
        have hstep : ∀ (j' : ι) (h' : Module.finrank 𝕜 (A j' ⧸ I.1.map (Pi.evalRingHom A j')) =
            Module.finrank 𝕜 (A j') - 1) (_ : j' = j),
            (⟨j', ⟨I.1.map (Pi.evalRingHom A j'), h'⟩⟩ :
              Σ k : ι, {K : Ideal (A k) //
                Module.finrank 𝕜 (A k ⧸ K) = Module.finrank 𝕜 (A k) - 1}) =
              ⟨j, ⟨J, hJ⟩⟩ := by
          rintro _ h' rfl; congr 1; apply Subtype.ext; exact hemb_self _ J
        exact hstep _ _ hj_eq }

/-- Membership characterization of `(idealDegPredPiEquiv 𝕜 A).symm ⟨j, J⟩`. -/
@[simp]
theorem mem_idealDegPredPiEquiv_symm_iff (j : ι)
    (J : {I : Ideal (A j) // Module.finrank 𝕜 (A j ⧸ I) = Module.finrank 𝕜 (A j) - 1})
    (f : ∀ i, A i) :
    f ∈ ((idealDegPredPiEquiv 𝕜 A).symm ⟨j, J⟩).1 ↔ f j ∈ J.1 ∧ ∀ i, i ≠ j → f i = 0 := by
  dsimp [idealDegPredPiEquiv]; rfl

end HilbDecomposition

end Lemma23

end Papers.arxiv_2507_21586
