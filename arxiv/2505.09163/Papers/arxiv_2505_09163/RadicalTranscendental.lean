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

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Papers.arxiv_2505_09163.Defs

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Radical Transcendental Extensions, Kummer Galois Coordinates, and Directed Galois Limits

Transcendental, Kummer, and Galois-limit machinery for Jung–Koo–Shin (`arXiv:2505.09163`).
Main declarations: `galRestrictHom`, `galISupToStageHom`, `galISupEquivProjLim`,
`exists_transcendental_complex`, `exists_algebraicIndependent_complex`, `ratTransField`,
`quadTransField`, `adjTransOverRat`, `radFieldOverRat`, `radFieldOverQuad`,
`radInftyFieldOverRat`, `irreducible_X_pow_sub_C_over_adjTrans`, `galAdjTransEquiv`,
`liftOverRadRoot`, `kummerShiftHom`, `radZetaPow`, `zetaCycChar`, `galRadOverRatCoordEquiv`,
`galRadOverQuadCoordEquiv`, `galRadInftyQuotientEquiv`.
Source: `CM-points_0514_.tex` (`arXiv:2505.09163`), ll. 312–356, 558–660, 664–673. Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2505_09163
open Complex Polynomial IntermediateField
open scoped Cardinal

/-! ### Directed Unions of Galois Intermediate Fields -/
section DirectedGaloisLimit
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
private theorem algEquiv_mul_eq {L : IntermediateField F Ω} (σ₁ σ₂ : Gal(↥L/F)) {a : L} (b : L)
    (h : (σ₂ a : Ω) = b) : ((σ₁ * σ₂) a : Ω) = (σ₁ b : Ω) := by
  rw [AlgEquiv.mul_apply, Subtype.ext h]
private def subRestrictHom {A B : IntermediateField F Ω} (h : A ≤ B) [Normal F A] :
    Gal(B/F) →* Gal(A/F) :=
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgEquiv.restrictNormalHom A
private theorem coe_subRestrictHom {A B : IntermediateField F Ω} (h : A ≤ B) [Normal F A]
    (σ : Gal(B/F)) (x : A) : ((subRestrictHom h σ x : A) : Ω) = (σ ⟨x.1, h x.2⟩ : Ω) :=
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ A x)
/-- Restriction homomorphism `Gal(L j / F) →* Gal(L i / F)` for `i ≤ j`. -/
def galRestrictHom {ι : Type*} [Preorder ι] (L : ι → IntermediateField F Ω) (hmono : Monotone L)
    [∀ i, Normal F (L i)] ⦃i j : ι⦄ (hij : i ≤ j) : Gal(L j/F) →* Gal(L i/F) :=
  subRestrictHom (hmono hij)
/-- Restriction homomorphism `Gal(⨆ i, L i / F) →* Gal(L j / F)` onto stage `L j`. -/
def galISupToStageHom {ι : Type*} (L : ι → IntermediateField F Ω) (j : ι) [Normal F (L j)] :
    Gal(↥(⨆ i, L i : IntermediateField F Ω)/F) →* Gal(L j/F) := subRestrictHom (le_iSup L j)
@[simp] theorem coe_galISupToStageHom_apply {ι : Type*} (L : ι → IntermediateField F Ω) (j : ι)
    [Normal F (L j)] (σ : Gal(↥(⨆ i, L i : IntermediateField F Ω)/F)) (x : L j) :
    ((galISupToStageHom L j σ x : L j) : Ω) = (σ ⟨x.1, le_iSup L j x.2⟩ : Ω) :=
  coe_subRestrictHom (le_iSup L j) σ x
section
variable {ι : Type*} [Preorder ι] (L : ι → IntermediateField F Ω) (hmono : Monotone L)
  [∀ i, Normal F (L i)]
@[simp] theorem coe_galRestrictHom_apply ⦃i j : ι⦄ (hij : i ≤ j) (σ : Gal(L j/F)) (x : L i) :
    ((galRestrictHom L hmono hij σ x : L i) : Ω) = (σ ⟨x.1, hmono hij x.2⟩ : Ω) :=
  coe_subRestrictHom (hmono hij) σ x
theorem galRestrictHom_self (i : ι) : galRestrictHom L hmono (le_refl i) = MonoidHom.id _ :=
  MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ Subtype.ext (coe_galRestrictHom_apply _ _ _ σ x)
theorem galRestrictHom_comp ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k) (σ : Gal(L k/F)) :
    galRestrictHom L hmono hij (galRestrictHom L hmono hjk σ) =
      galRestrictHom L hmono (hij.trans hjk) σ := by
  ext x; rw [coe_galRestrictHom_apply, coe_galRestrictHom_apply, coe_galRestrictHom_apply]
theorem galRestrictHom_surjective ⦃i j : ι⦄ (hij : i ≤ j) :
    Function.Surjective (galRestrictHom L hmono hij) :=
  let : Algebra (L i) (L j) := (IntermediateField.inclusion (hmono hij)).toRingHom.toAlgebra
  have : IsScalarTower F (L i) (L j) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgEquiv.restrictNormalHom_surjective (L j)
theorem galRestrictHom_galISupToStageHom ⦃i j : ι⦄ (hij : i ≤ j)
    (σ : Gal(↥(⨆ k, L k : IntermediateField F Ω)/F)) :
    galRestrictHom L hmono hij (galISupToStageHom L j σ) = galISupToStageHom L i σ := by
  ext x; rw [coe_galRestrictHom_apply, coe_galISupToStageHom_apply, coe_galISupToStageHom_apply]
end
section
variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
  (L : ι → IntermediateField F Ω)
private theorem mem_iSup_of_monotone (hmono : Monotone L) {x : Ω} :
    x ∈ (⨆ i, L i : IntermediateField F Ω) ↔ ∃ i, x ∈ L i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hmono.directed_le, Set.mem_iUnion]; rfl
private def directedISupFun (hmono : Monotone L) (φ : ∀ i, Gal(L i/F))
    (x : ↥(⨆ i, L i : IntermediateField F Ω)) : ↥(⨆ i, L i : IntermediateField F Ω) :=
  let h := (mem_iSup_of_monotone L hmono).mp x.2
  ⟨φ h.choose ⟨x.1, h.choose_spec⟩, le_iSup L h.choose (φ h.choose ⟨x.1, h.choose_spec⟩).2⟩
private theorem directedISupFun_apply_of_mem (hmono : Monotone L) (φ : ∀ i, Gal(L i/F))
    (hc : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : L i), (φ j ⟨x.1, hmono hij x.2⟩ : Ω) = (φ i x : Ω))
    {i : ι} {x : ↥(⨆ k, L k : IntermediateField F Ω)} (hx : (x : Ω) ∈ L i) :
    (directedISupFun L hmono φ x : Ω) = (φ i ⟨x.1, hx⟩ : Ω) := by
  let h := (mem_iSup_of_monotone L hmono).mp x.2
  obtain ⟨k, h1, h2⟩ := directed_of (· ≤ ·) h.choose i
  exact (hc h1 ⟨x.1, h.choose_spec⟩).symm.trans (hc h2 ⟨x.1, hx⟩)
private def directedISupAlgEquiv (hmono : Monotone L) (φ : ∀ i, Gal(L i/F))
    (hc : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : L i), (φ j ⟨x.1, hmono hij x.2⟩ : Ω) = (φ i x : Ω)) :
    Gal(↥(⨆ i, L i : IntermediateField F Ω)/F) := let i0 := Classical.arbitrary ι
  have hval {i : ι} {x : ↥(⨆ k, L k : IntermediateField F Ω)} (hx : (x : Ω) ∈ L i) :=
    directedISupFun_apply_of_mem L hmono φ hc hx
  have hpair (x y : ↥(⨆ i, L i : IntermediateField F Ω)) :
      ∃ k, (x : Ω) ∈ L k ∧ (y : Ω) ∈ L k := by
    obtain ⟨ix, hx⟩ := (mem_iSup_of_monotone L hmono).mp x.2
    obtain ⟨iy, hy⟩ := (mem_iSup_of_monotone L hmono).mp y.2
    obtain ⟨k, hxk, hyk⟩ := directed_of (· ≤ ·) ix iy; exact ⟨k, hmono hxk hx, hmono hyk hy⟩
  let f : (⨆ i, L i : IntermediateField F Ω) →ₐ[F] (⨆ i, L i : IntermediateField F Ω) :=
  { toFun := directedISupFun L hmono φ
    map_one' := Subtype.ext <| (hval (L i0).one_mem).trans (congrArg Subtype.val (map_one _))
    map_mul' x y := Subtype.ext <| by
      obtain ⟨k, hx, hy⟩ := hpair x y
      rw [IntermediateField.coe_mul, hval ((L k).mul_mem hx hy), hval hx, hval hy]
      exact congrArg Subtype.val (map_mul (φ k) ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    map_zero' := Subtype.ext <| (hval (L i0).zero_mem).trans (congrArg Subtype.val (map_zero _))
    map_add' x y := Subtype.ext <| by
      obtain ⟨k, hx, hy⟩ := hpair x y
      rw [IntermediateField.coe_add, hval ((L k).add_mem hx hy), hval hx, hval hy]
      exact congrArg Subtype.val (map_add (φ k) ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    commutes' r := Subtype.ext <|
      (hval ((L i0).algebraMap_mem r)).trans (congrArg Subtype.val ((φ i0).commutes r)) }
  AlgEquiv.ofBijective f ⟨fun x y hxy ↦ by
      obtain ⟨k, hx, hy⟩ := hpair x y
      exact Subtype.ext <| congrArg (fun z : L k ↦ (z : Ω)) <| (φ k).injective <| Subtype.ext <|
        (hval hx).symm.trans ((congrArg Subtype.val hxy).trans (hval hy)),
    fun y ↦ by
      obtain ⟨i, hy⟩ := (mem_iSup_of_monotone L hmono).mp y.2
      exact ⟨⟨_, le_iSup L i ((φ i).symm ⟨y.1, hy⟩).2⟩, Subtype.ext <|
        (hval _).trans (congrArg (fun z : L i ↦ (z : Ω)) ((φ i).apply_symm_apply ⟨y.1, hy⟩))⟩⟩
private theorem directedISupAlgEquiv_apply_of_mem (hmono : Monotone L) (φ : ∀ i, Gal(L i/F))
    (hc : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : L i), (φ j ⟨x.1, hmono hij x.2⟩ : Ω) = (φ i x : Ω))
    {i : ι} {x : ↥(⨆ k, L k : IntermediateField F Ω)} (hx : (x : Ω) ∈ L i) :
    (directedISupAlgEquiv L hmono φ hc x : Ω) = (φ i ⟨x.1, hx⟩ : Ω) :=
  directedISupFun_apply_of_mem L hmono φ hc hx
variable [∀ i, Normal F (L i)]
/-- Canonical isomorphism `Gal(⨆ i, L i / F) ≃* ProjLim (Gal(L i / F))`. -/
def galISupEquivProjLim (hmono : Monotone L) : Gal(↥(⨆ i, L i : IntermediateField F Ω)/F) ≃*
    ProjLim (fun i ↦ Gal(L i/F)) (fun _ _ hij ↦ galRestrictHom L hmono hij) where
  toFun σ := ⟨fun i ↦ galISupToStageHom L i σ,
    fun _ _ hij ↦ galRestrictHom_galISupToStageHom L hmono hij σ⟩
  invFun g := directedISupAlgEquiv L hmono g.coord fun _ _ hij x ↦
    (coe_galRestrictHom_apply L hmono hij (g.coord _) x).symm.trans (by rw [g.compat hij])
  left_inv σ := AlgEquiv.ext fun x ↦ ((mem_iSup_of_monotone L hmono).mp x.2).elim fun i hx ↦
    Subtype.ext <| (directedISupAlgEquiv_apply_of_mem L hmono _ _ hx).trans
      (coe_galISupToStageHom_apply L i σ ⟨x.1, hx⟩)
  right_inv g := by
    ext i x; exact (coe_galISupToStageHom_apply L i _ x).trans
      (directedISupAlgEquiv_apply_of_mem L hmono g.coord _ x.2)
  map_mul' _ _ := by ext i x; simp only [ProjLim.mul_coord, map_mul]
@[simp] theorem galISupEquivProjLim_coord (hmono : Monotone L)
    (σ : Gal(↥(⨆ i, L i : IntermediateField F Ω)/F)) (i : ι) :
    (galISupEquivProjLim L hmono σ).coord i = galISupToStageHom L i σ := (rfl)
theorem galISupEquivProjLim_symm_apply_of_mem (hmono : Monotone L)
    (g : ProjLim (fun i ↦ Gal(L i/F)) fun _ _ hij ↦ galRestrictHom L hmono hij)
    {i : ι} {x : ↥(⨆ k, L k : IntermediateField F Ω)} (hx : (x : Ω) ∈ L i) :
    ((galISupEquivProjLim L hmono).symm g x : Ω) = (g.coord i ⟨x.1, hx⟩ : Ω) :=
  directedISupAlgEquiv_apply_of_mem L hmono g.coord (fun _ _ hij y ↦
    (coe_galRestrictHom_apply L hmono hij (g.coord _) y).symm.trans (by rw [g.compat hij])) hx
end
end DirectedGaloisLimit

/-! ### Transcendental Numbers and Algebraic Independence in `ℂ` -/
section TranscendentalComplex
theorem transcendental_ne_zero {t : ℂ} (ht : Transcendental ℚ t) : t ≠ 0 :=
  fun h ↦ ht (h ▸ isAlgebraic_zero)
theorem transcendental_over_algebraic {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) : Transcendental E t :=
  (Algebra.IsAlgebraic.transcendental_iff (R := ℚ) (S := E) (a := t)).mp ht
theorem transcendental_radRoot {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) : Transcendental E (radRoot t N) :=
  fun h ↦ transcendental_over_algebraic ht <| by
    simpa [radRoot_pow (transcendental_ne_zero ht) hN] using h.pow N
theorem exists_transcendental_complex : ∃ t : ℂ, Transcendental ℚ t := by
  by_contra h; push Not at h; have : Algebra.IsAlgebraic ℚ ℂ := ⟨fun x ↦ not_not.mp (h x)⟩
  have hle := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl)
  rw [Cardinal.mk_complex] at hle; exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
theorem exists_algebraicIndependent_complex (α : Type) [Countable α] :
    ∃ t : α → ℂ, AlgebraicIndependent ℚ t ∧ ∀ a : α, Transcendental ℚ (t a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (R := ℚ) (A := ℂ)
  have hinf : Infinite s := by
    by_contra hnot; have := not_infinite_iff_finite.mp hnot
    have : Finite (Set.range (Subtype.val : s → ℂ)) := Set.finite_range _
    have := hs.isAlgebraic_field
    have hcard : (#↥(adjoin ℚ (Set.range (Subtype.val : s → ℂ))) : Cardinal.{0}) ≤ ℵ₀ :=
      (cardinalMk_adjoin_le ℚ _).trans (sup_le (sup_le Cardinal.mk_le_aleph0
        (Cardinal.lt_aleph0_of_finite _).le) le_rfl)
    have hle := (Algebra.IsAlgebraic.cardinalMk_le_max _ ℂ).trans (max_le hcard le_rfl)
    rw [Cardinal.mk_complex] at hle; exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  let e : α ↪ s := ⟨Infinite.natEmbedding s ∘ f, (Infinite.natEmbedding s).injective.comp hf⟩
  have htr := hs.1.comp e e.injective; exact ⟨fun a ↦ (e a : ℂ), htr, htr.transcendental⟩
end TranscendentalComplex

/-! ### Transcendental and Radical Subfields in `ℂ` -/
section RadicalSubfields
/-- Purely transcendental rational subfield `ℚ(t) ⊆ ℂ`. -/
def ratTransField (t : ℂ) : IntermediateField ℚ ℂ := adjoin ℚ ({t} : Set ℂ)
theorem ratTransField_def (t : ℂ) : ratTransField t = adjoin ℚ ({t} : Set ℂ) := (rfl)
theorem mem_ratTransField_self (t : ℂ) : t ∈ ratTransField t := mem_adjoin_simple_self ℚ t
section
variable (D : ℤ) (t : ℂ)
/-- Transcendental extension `K(t) = ℚ(√D, t) ⊆ ℂ` of `K = ℚ(√D)`. -/
def quadTransField : IntermediateField ℚ ℂ := adjoin ℚ ({sqrtDiscr D, t} : Set ℂ)
theorem quadTransField_def : quadTransField D t = adjoin ℚ ({sqrtDiscr D, t} : Set ℂ) := (rfl)
theorem imagQuadField_le_quadTransField : imagQuadField D ≤ quadTransField D t :=
  imagQuadField_def D ▸ adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin ℚ _
    (by simp)))
theorem ratTransField_le_quadTransField : ratTransField t ≤ quadTransField D t :=
  ratTransField_def t ▸ adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin ℚ _
    (by simp)))
theorem sqrtDiscr_mem_quadTransField : sqrtDiscr D ∈ quadTransField D t :=
  imagQuadField_le_quadTransField D t (sqrtDiscr_mem_imagQuadField D)
theorem mem_quadTransField_self : t ∈ quadTransField D t :=
  ratTransField_le_quadTransField D t (mem_ratTransField_self t)
end
/-- Extension `E(t) ⊆ ℂ` over `ℚ(t)`. -/
def adjTransOverRat (E : IntermediateField ℚ ℂ) (t : ℂ) :
    IntermediateField ↥(ratTransField t) ℂ := adjoin ↥(ratTransField t) (E : Set ℂ)
theorem adjTransOverRat_def (E : IntermediateField ℚ ℂ) (t : ℂ) :
    adjTransOverRat E t = adjoin ↥(ratTransField t) (E : Set ℂ) := (rfl)
theorem adjTransOverRat_mono {E₁ E₂ : IntermediateField ℚ ℂ} (h : E₁ ≤ E₂) (t : ℂ) :
    adjTransOverRat E₁ t ≤ adjTransOverRat E₂ t := adjoin.mono _ _ _ h
theorem mem_adjTransOverRat_of_mem {E : IntermediateField ℚ ℂ} (t : ℂ) {x : ℂ} (hx : x ∈ E) :
    x ∈ adjTransOverRat E t := subset_adjoin _ _ hx
theorem mem_adjTransOverRat_of_mem_ratTransField (E : IntermediateField ℚ ℂ) (t : ℂ)
    {x : ℂ} (hx : x ∈ ratTransField t) : x ∈ adjTransOverRat E t :=
  IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : ↥(ratTransField t))
theorem adjTransOverRat_iSup {ι : Type*} (E : ι → IntermediateField ℚ ℂ) (t : ℂ) :
    adjTransOverRat (⨆ i, E i : IntermediateField ℚ ℂ) t = ⨆ i, adjTransOverRat (E i) t :=
  le_antisymm (adjoin_le_iff.mpr fun _ hx ↦ (iSup_le fun i _ hy ↦ le_iSup
    (fun j ↦ adjTransOverRat (E j) t) i (mem_adjTransOverRat_of_mem t hy) : (⨆ i, E i :
      IntermediateField ℚ ℂ) ≤ (⨆ i, adjTransOverRat (E i) t).restrictScalars ℚ) hx)
    (iSup_le fun i ↦ adjTransOverRat_mono (le_iSup E i) t)
/-- Radical extension `E(t^{1/N}) ⊆ ℂ` over `ℚ(t)`. -/
def radFieldOverRat (E : IntermediateField ℚ ℂ) (t : ℂ) (N : ℕ) :
    IntermediateField ↥(ratTransField t) ℂ :=
  adjoin ↥(ratTransField t) ((E : Set ℂ) ∪ {radRoot t N})
theorem radFieldOverRat_def (E : IntermediateField ℚ ℂ) (t : ℂ) (N : ℕ) :
    radFieldOverRat E t N = adjoin ↥(ratTransField t) ((E : Set ℂ) ∪ {radRoot t N}) := (rfl)
theorem adjTransOverRat_le_radFieldOverRat (E : IntermediateField ℚ ℂ) (t : ℂ) (N : ℕ) :
    adjTransOverRat E t ≤ radFieldOverRat E t N :=
  adjoin_le_iff.mpr (Set.subset_union_left.trans (subset_adjoin _ _))
theorem mem_radFieldOverRat_of_mem {E : IntermediateField ℚ ℂ} {t : ℂ} {N : ℕ}
    {x : ℂ} (hx : x ∈ E) : x ∈ radFieldOverRat E t N :=
  adjTransOverRat_le_radFieldOverRat E t N (mem_adjTransOverRat_of_mem t hx)
theorem radRoot_mem_radFieldOverRat (E : IntermediateField ℚ ℂ) (t : ℂ) (N : ℕ) :
    radRoot t N ∈ radFieldOverRat E t N := subset_adjoin _ _ (Set.subset_union_right rfl)
theorem radFieldOverRat_mono {E₁ E₂ : IntermediateField ℚ ℂ} (hE : E₁ ≤ E₂) (t : ℂ)
    {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M) :
    radFieldOverRat E₁ t N ≤ radFieldOverRat E₂ t M :=
  adjoin_le_iff.mpr fun _ hx ↦ hx.elim (fun h ↦ mem_radFieldOverRat_of_mem (hE h))
    fun r ↦ r ▸ (radRoot_pow_div t hN hM hdvd) ▸ pow_mem (radRoot_mem_radFieldOverRat E₂ t M) _
theorem radFieldOverRat_eq_adjoin_simple (E : IntermediateField ℚ ℂ) (t : ℂ) (N : ℕ) :
    (radFieldOverRat E t N).restrictScalars ℚ = ((adjoin ↥(adjTransOverRat E t)
      ({radRoot t N} : Set ℂ)).restrictScalars ↥(ratTransField t)).restrictScalars ℚ :=
  le_antisymm ((restrictScalars_le_iff _).mpr <| adjoin_le_iff.mpr fun _ hx ↦ hx.elim
    (fun h ↦ IntermediateField.algebraMap_mem _ (⟨_, mem_adjTransOverRat_of_mem t h⟩ :
      ↥(adjTransOverRat E t))) fun hr ↦ hr ▸ mem_adjoin_simple_self _ _)
    ((restrictScalars_le_iff ℚ).mpr <| (le_extendScalars_iff (adjTransOverRat_le_radFieldOverRat
      E t N) _).mp <| adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (radRoot_mem_radFieldOverRat E t N)))
/-- Radical extension `E(t^{1/N}) ⊆ ℂ` over `K(t)` when `K = ℚ(√D) ≤ E`. -/
def radFieldOverQuad {D : ℤ} {E : IntermediateField ℚ ℂ} (_hKE : imagQuadField D ≤ E)
    (t : ℂ) (N : ℕ) : IntermediateField ↥(quadTransField D t) ℂ :=
  adjoin ↥(quadTransField D t) ((E : Set ℂ) ∪ {radRoot t N})
theorem radFieldOverQuad_def {D : ℤ} {E : IntermediateField ℚ ℂ} (hKE : imagQuadField D ≤ E)
    (t : ℂ) (N : ℕ) :
    radFieldOverQuad hKE t N = adjoin ↥(quadTransField D t) ((E : Set ℂ) ∪ {radRoot t N}) := (rfl)
theorem quadTransField_le_radFieldOverRat {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) (t : ℂ) (N : ℕ) :
    quadTransField D t ≤ (radFieldOverRat E t N).restrictScalars ℚ := by
  rw [quadTransField, adjoin_le_iff]; rintro x (hx | hx) <;> rw [hx]
  exacts [mem_radFieldOverRat_of_mem (hKE (sqrtDiscr_mem_imagQuadField D)),
    (radFieldOverRat E t N).algebraMap_mem ⟨t, mem_ratTransField_self t⟩]
section
variable {D : ℤ} {E : IntermediateField ℚ ℂ} (hKE : imagQuadField D ≤ E) (t : ℂ) (N : ℕ)
theorem radRoot_mem_radFieldOverQuad : radRoot t N ∈ radFieldOverQuad hKE t N :=
  subset_adjoin _ _ (Set.subset_union_right rfl)
theorem mem_radFieldOverQuad_of_mem {x : ℂ} (hx : x ∈ E) : x ∈ radFieldOverQuad hKE t N :=
  subset_adjoin _ _ (Set.subset_union_left hx)
theorem ratTransField_le_radFieldOverQuad :
    ratTransField t ≤ (radFieldOverQuad hKE t N).restrictScalars ℚ :=
  (ratTransField_le_quadTransField D t).trans fun _ hx ↦
    (radFieldOverQuad hKE t N).algebraMap_mem ⟨_, hx⟩
theorem coe_radFieldOverQuad_eq :
    (radFieldOverQuad hKE t N : Set ℂ) = (radFieldOverRat E t N : Set ℂ) :=
  congrArg (fun F : IntermediateField ℚ ℂ ↦ (F : Set ℂ)) <| le_antisymm
    ((le_extendScalars_iff (quadTransField_le_radFieldOverRat hKE t N) _).mp <|
      radFieldOverQuad_def hKE t N ▸ adjoin_le_iff.mpr fun _ hx ↦ hx.elim
        (fun h ↦ (mem_extendScalars _).mpr (mem_radFieldOverRat_of_mem h))
        (fun r ↦ r ▸ (mem_extendScalars _).mpr (radRoot_mem_radFieldOverRat E t N)))
    ((le_extendScalars_iff (ratTransField_le_radFieldOverQuad hKE t N) _).mp <|
      radFieldOverRat_def E t N ▸ adjoin_le_iff.mpr fun _ hx ↦ hx.elim
        (fun h ↦ (mem_extendScalars _).mpr (mem_radFieldOverQuad_of_mem hKE t N h))
        (fun r ↦ r ▸ (mem_extendScalars _).mpr (radRoot_mem_radFieldOverQuad hKE t N)))
theorem mem_radFieldOverQuad_iff {x : ℂ} :
    x ∈ radFieldOverQuad hKE t N ↔ x ∈ radFieldOverRat E t N := by
  rw [← SetLike.mem_coe, coe_radFieldOverQuad_eq hKE t N, SetLike.mem_coe]
end
theorem radFieldOverQuad_mono {D : ℤ} {E₁ E₂ : IntermediateField ℚ ℂ}
    (hKE₁ : imagQuadField D ≤ E₁) (hKE₂ : imagQuadField D ≤ E₂) (hE : E₁ ≤ E₂) (t : ℂ)
    {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M) :
    radFieldOverQuad hKE₁ t N ≤ radFieldOverQuad hKE₂ t M :=
  adjoin_le_iff.mpr fun _ hx ↦ hx.elim (fun h ↦ mem_radFieldOverQuad_of_mem hKE₂ t M (hE h))
    fun r ↦ r ▸ radRoot_pow_div t hN hM hdvd ▸ pow_mem (radRoot_mem_radFieldOverQuad hKE₂ t M) _
section
variable (E : IntermediateField ℚ ℂ) (t : ℂ)
/-- Infinite radical union `E(t^{1/∞}) = ⋃_{N ≥ 1} E(t^{1/N})` over `ℚ(t)`. -/
def radInftyFieldOverRat : IntermediateField ↥(ratTransField t) ℂ :=
  ⨆ N : DivPoset, radFieldOverRat E t N.val
theorem radInftyFieldOverRat_def :
    radInftyFieldOverRat E t = ⨆ N : DivPoset, radFieldOverRat E t N.val := (rfl)
theorem radFieldOverRat_le_radInftyFieldOverRat (N : DivPoset) :
    radFieldOverRat E t N.val ≤ radInftyFieldOverRat E t :=
  le_iSup (fun M : DivPoset ↦ radFieldOverRat E t M.val) N
theorem adjTransOverRat_le_radInftyFieldOverRat :
    adjTransOverRat E t ≤ radInftyFieldOverRat E t :=
  (adjTransOverRat_le_radFieldOverRat E t 1).trans (radFieldOverRat_le_radInftyFieldOverRat E t ⊥)
end
theorem radInftyFieldOverRat_eq_iSup {E : ℕ+ → IntermediateField ℚ ℂ}
    (hmono : Monotone fun N : DivPoset ↦ E N.val) (t : ℂ) :
    radInftyFieldOverRat (⨆ N : DivPoset, E N.val) t =
      ⨆ N : DivPoset, radFieldOverRat (E N.val) t N.val :=
  le_antisymm (iSup_le fun N ↦ adjoin_le_iff.mpr <| by
    rintro x (hx | rfl)
    · change x ∈ ((⨆ M : DivPoset, E M.val : IntermediateField ℚ ℂ) : Set ℂ) at hx
      rw [coe_iSup_of_directed hmono.directed_le, Set.mem_iUnion] at hx; obtain ⟨M, hM⟩ := hx
      exact le_iSup (fun P : DivPoset ↦ radFieldOverRat (E P.val) t P.val) (DivPoset.mulUpper N M)
        (mem_radFieldOverRat_of_mem (hmono (DivPoset.le_mulUpper_right N M) hM))
    · exact le_iSup (fun P : DivPoset ↦ radFieldOverRat (E P.val) t P.val) N
        (radRoot_mem_radFieldOverRat _ t N.val))
    (iSup_le fun N ↦ (adjoin.mono _ _ _ fun _ hx ↦ Or.elim hx
      (fun h ↦ Or.inl (le_iSup (fun M : DivPoset ↦ E M.val) N h)) Or.inr).trans
      (radFieldOverRat_le_radInftyFieldOverRat _ t N))
end RadicalSubfields

/-! ### Galois Theory of `E(t) / ℚ(t)` and Irreducibility of `X ^ N - t` -/
section AdjTransGalois
private theorem isGalois_of_normal_of_charZero {F : IntermediateField ℚ ℂ} {L : Type*}
    [Field L] [Algebra ↥F L] [Normal ↥F L] : IsGalois ↥F L :=
  let : CharZero ↥F := RingHom.charZero F.val.toRingHom
  let : Algebra.IsSeparable ↥F L := ⟨fun x ↦
    (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).separable⟩; ⟨⟩
private def adjoinQAlgEquiv {F : IntermediateField ℚ ℂ} {S : Set ℂ} (hFS : F = adjoin ℚ S)
    {L : IntermediateField ↥F ℂ} (e : ↥L ≃+* ↥L) (hSL : ∀ s ∈ S, s ∈ L)
    (hfix : ∀ s (hs : s ∈ S), e ⟨s, hSL s hs⟩ = ⟨s, hSL s hs⟩) : Gal(↥L/↥F) :=
  let : CharZero ↥L := RingHom.charZero (L.restrictScalars ℚ).val.toRingHom
  let rhs : ↥F →ₐ[ℚ] ↥L := ⟨e.toRingHom.comp (algebraMap ↥F ↥L), fun q ↦ by simp [map_ratCast]⟩
  AlgEquiv.ofRingEquiv (f := e) fun r ↦ (DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hFS
    (fun s hs ↦ Subtype.ext (congrArg Subtype.val (hfix s hs)).symm) :
      IsScalarTower.toAlgHom ℚ ↥F ↥L = rhs) r).symm
private def ratTransAlgEquiv {t : ℂ} {L : IntermediateField ↥(ratTransField t) ℂ}
    (e : ↥L ≃+* ↥L) (htL : t ∈ L) (hfix : (e ⟨t, htL⟩ : ℂ) = t) : Gal(↥L/↥(ratTransField t)) :=
  adjoinQAlgEquiv (ratTransField_def t) e (fun _ hs ↦ Set.mem_singleton_iff.mp hs ▸ htL)
    fun _ hs ↦ Subtype.ext <| by simp only [Set.mem_singleton_iff.mp hs]; exact hfix
private theorem coe_ratTransAlgEquiv {t : ℂ} {L : IntermediateField ↥(ratTransField t) ℂ}
    (e : ↥L ≃+* ↥L) (htL : t ∈ L) (hfix : (e ⟨t, htL⟩ : ℂ) = t) (x : L) :
    (ratTransAlgEquiv e htL hfix x : ℂ) = (e x : ℂ) := rfl
section
variable {E F : IntermediateField ℚ ℂ} {L : IntermediateField ↥F ℂ} {u : ℂ}
  (hu : Transcendental ↥E u)
  (hEq : L.restrictScalars ℚ = (adjoin ↥E ({u} : Set ℂ)).restrictScalars ℚ)
private def ratFuncEquivOfAdjoin : RatFunc ↥E ≃+* ↥L :=
  (RatFunc.algEquivOfTranscendental u hu).toRingEquiv.trans
    (IntermediateField.equivOfEq hEq.symm).toRingEquiv
private theorem ratFuncEquivOfAdjoin_X (huL : u ∈ L) :
    ratFuncEquivOfAdjoin hu hEq RatFunc.X = ⟨u, huL⟩ :=
  Subtype.ext <| by change ((RatFunc.algEquivOfTranscendental u hu) RatFunc.X : ℂ) = u; simp
private theorem ratFuncEquivOfAdjoin_C (hEL : E ≤ L.restrictScalars ℚ) (z : E) :
    ratFuncEquivOfAdjoin hu hEq (RatFunc.C z) = ⟨z.1, hEL z.2⟩ := Subtype.ext <| by
  change ((RatFunc.algEquivOfTranscendental u hu) (algebraMap ↥E (RatFunc ↥E) z) : ℂ) = z.1
  rw [AlgEquiv.commutes]; rfl
private def conjRatFuncAdjoin (ψ : RatFunc ↥E ≃+* RatFunc ↥E) : ↥L ≃+* ↥L :=
  (ratFuncEquivOfAdjoin hu hEq).symm.trans (ψ.trans (ratFuncEquivOfAdjoin hu hEq))
private theorem coe_conjRatFuncAdjoin_C (ψ : RatFunc ↥E ≃+* RatFunc ↥E)
    (hEL : E ≤ L.restrictScalars ℚ) {x y : E} (hψ : ψ (RatFunc.C x) = RatFunc.C y) :
    (conjRatFuncAdjoin hu hEq ψ ⟨x.1, hEL x.2⟩ : ℂ) = y.1 := by
  dsimp only [conjRatFuncAdjoin]; rw [RingEquiv.trans_apply, RingEquiv.trans_apply,
    (ratFuncEquivOfAdjoin hu hEq).symm_apply_eq.mpr (ratFuncEquivOfAdjoin_C hu hEq hEL x).symm,
    hψ, ratFuncEquivOfAdjoin_C hu hEq hEL y]
private theorem conjRatFuncAdjoin_X_eq (ψ : RatFunc ↥E ≃+* RatFunc ↥E) (huL : u ∈ L)
    {r : RatFunc ↥E} (hψ : ψ RatFunc.X = r) :
    conjRatFuncAdjoin hu hEq ψ ⟨u, huL⟩ = ratFuncEquivOfAdjoin hu hEq r := by
  dsimp only [conjRatFuncAdjoin]; rw [RingEquiv.trans_apply, RingEquiv.trans_apply,
    (ratFuncEquivOfAdjoin hu hEq).symm_apply_eq.mpr (ratFuncEquivOfAdjoin_X hu hEq huL).symm, hψ]
end
section
variable {E : IntermediateField ℚ ℂ} (c : Gal(↥E/ℚ))
private def liftGalRatFunc : RatFunc ↥E ≃+* RatFunc ↥E :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv c.toRingEquiv)
private theorem liftGalRatFunc_C (x : E) : liftGalRatFunc c (RatFunc.C x) = RatFunc.C (c x) :=
  (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ (Polynomial.C x)).trans <| by simp
private theorem liftGalRatFunc_X : liftGalRatFunc c RatFunc.X = RatFunc.X :=
  (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ Polynomial.X).trans <| by simp
end
theorem adjTransOverRat_restrictScalars_eq_adjoin_simple (E : IntermediateField ℚ ℂ) (t : ℂ) :
    (adjTransOverRat E t).restrictScalars ℚ = (adjoin ↥E ({t} : Set ℂ)).restrictScalars ℚ :=
  le_antisymm ((le_extendScalars_iff (ratTransField_def t ▸ adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self _ t))) _).mp <| by
      rw [adjTransOverRat, adjoin_le_iff]; exact fun x hx ↦ (mem_extendScalars _).mpr
        (IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : ↥E)))
    ((le_extendScalars_iff (fun _ ↦ mem_adjTransOverRat_of_mem t) _).mp <| adjoin_le_iff.mpr <|
      Set.singleton_subset_iff.mpr <| (mem_extendScalars _).mpr
        (mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t)))
/-- `X ^ N - t` is irreducible over `E(t)` for `N ≥ 1` and `t` transcendental over `E`. -/
theorem irreducible_X_pow_sub_C_over_adjTrans_of_transcendental {E : IntermediateField ℚ ℂ}
    {t : ℂ} (htE : Transcendental E t) {N : ℕ} (hN : N ≠ 0) :
    Irreducible (Polynomial.X ^ N - Polynomial.C
      (⟨t, mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t)⟩ :
        ↥(adjTransOverRat E t))) := by
  let p : (Polynomial ↥E)[X] := Polynomial.X ^ N - Polynomial.C (Polynomial.X : Polynomial ↥E)
  let 𝓟 : Ideal (Polynomial ↥E) := Ideal.span {(Polynomial.X : Polynomial ↥E)}
  have hprime : 𝓟.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C _ hN
  have hp_c0 : p.coeff 0 = -Polynomial.X := by simp [p, Polynomial.coeff_X_pow, hN.symm]
  have hp_mem : ∀ {n : ℕ}, n < p.natDegree → p.coeff n ∈ 𝓟 := fun {n} hn ↦ by
    rw [Polynomial.natDegree_X_pow_sub_C] at hn; rcases eq_or_ne n 0 with rfl | hn0
    · exact hp_c0 ▸ neg_mem (Ideal.subset_span rfl)
    · simp [p, Polynomial.coeff_X_pow, hn.ne, Polynomial.coeff_C, hn0]
  have hp_notMem : p.coeff 0 ∉ 𝓟 ^ 2 := fun h ↦ by
    rw [hp_c0, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    exact absurd (Polynomial.natDegree_le_of_dvd (dvd_neg.mp h) Polynomial.X_ne_zero) (by simp)
  have hrat_irr : Irreducible (Polynomial.X ^ N - Polynomial.C (RatFunc.X : RatFunc ↥E)) := by
    simpa [p] using (hp_monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ↥E)).mp
      ((hp_monic.isEisensteinAt_of_mem_of_notMem hprime.ne_top hp_mem hp_notMem).irreducible
        hprime hp_monic.isPrimitive (by rw [Polynomial.natDegree_X_pow_sub_C]; omega))
  let φ := ratFuncEquivOfAdjoin htE (adjTransOverRat_restrictScalars_eq_adjoin_simple E t)
  simpa [φ, ratFuncEquivOfAdjoin_X htE (adjTransOverRat_restrictScalars_eq_adjoin_simple E t)
    (mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t))] using
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ).toMulEquiv).mpr hrat_irr
/-- `X ^ N - t` is irreducible over `E(t)` for `N ≥ 1`, algebraic `E / ℚ`, transcendental `t`. -/
theorem irreducible_X_pow_sub_C_over_adjTrans {E : IntermediateField ℚ ℂ}
    [Algebra.IsAlgebraic ℚ E] {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) :
    Irreducible (Polynomial.X ^ N - Polynomial.C
      (⟨t, mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t)⟩ :
        ↥(adjTransOverRat E t))) :=
  irreducible_X_pow_sub_C_over_adjTrans_of_transcendental (transcendental_over_algebraic ht) hN
private theorem splits_minpoly_of_mem_normal {E : IntermediateField ℚ ℂ} [hE : Normal ℚ E]
    {F : IntermediateField ℚ ℂ} {L : IntermediateField ↥F ℂ} (hEL : E ≤ L.restrictScalars ℚ)
    {x : ℂ} (hx : x ∈ E) :
    IsIntegral ↥F x ∧ ((minpoly ↥F x).map (algebraMap ↥F ↥L)).Splits := by
  have hxint : IsIntegral ℚ x := IsIntegral.map E.val (hE.isIntegral ⟨x, hx⟩)
  let g := IntermediateField.inclusion hEL; let f : ↥E →ₐ[ℚ] ↥L :=
    ⟨g.toRingHom, fun q ↦ (g.commutes q).trans (IsScalarTower.algebraMap_apply ℚ ↥F ↥L q)⟩
  have hspL : ((minpoly ℚ x).map (algebraMap ℚ ↥L)).Splits := by
    rw [← IntermediateField.minpoly_eq (⟨x, hx⟩ : ↥E)]
    simpa [Polynomial.map_map, f.comp_algebraMap] using (hE.splits ⟨x, hx⟩).map f.toRingHom
  exact ⟨hxint.tower_top, hspL.of_dvd (Polynomial.map_ne_zero (minpoly.ne_zero hxint)) <| by
    simpa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using
      Polynomial.map_dvd (algebraMap ↥F ↥L) (minpoly.dvd_map_of_isScalarTower ℚ ↥F x)⟩
private theorem normal_adjoin_of_splits {F : IntermediateField ℚ ℂ} {S : Set ℂ}
    (hS : ∀ x ∈ S, IsIntegral ↥F x ∧
      ((minpoly ↥F x).map (algebraMap ↥F ↥(adjoin ↥F S))).Splits) : Normal ↥F ↥(adjoin ↥F S) :=
  { toIsAlgebraic := isAlgebraic_adjoin fun x hx ↦ (hS x hx).1
    splits' x := by rw [IntermediateField.minpoly_eq x]; exact splits_of_mem_adjoin ↥F ℂ hS x.2 }
instance instNormalAdjTransOverRat (E : IntermediateField ℚ ℂ) [Normal ℚ E] (t : ℂ) :
    Normal ↥(ratTransField t) ↥(adjTransOverRat E t) := normal_adjoin_of_splits fun _ hx ↦
    splits_minpoly_of_mem_normal (L := adjoin ↥(ratTransField t) (E : Set ℂ))
      (fun _ hy ↦ subset_adjoin _ _ hy) hx
instance instIsGaloisAdjTransOverRat (E : IntermediateField ℚ ℂ) [Normal ℚ E] (t : ℂ) :
    IsGalois ↥(ratTransField t) ↥(adjTransOverRat E t) := isGalois_of_normal_of_charZero
private theorem finiteDimensional_adjoin_union {E F : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] {S : Set ℂ} [Finite S] (hS : ∀ s ∈ S, IsIntegral ↥F s) :
    FiniteDimensional ↥F ↥(adjoin ↥F ((E : Set ℂ) ∪ S)) := by
  let b := Module.finBasis ℚ ↥E; let T : Set ℂ := Set.range (fun i ↦ (b i : ℂ)) ∪ S
  rw [show adjoin ↥F ((E : Set ℂ) ∪ S) = adjoin ↥F T from le_antisymm (adjoin_le_iff.mpr <| by
    rintro x (hx | hxS)
    · rw [show x = ∑ i, (algebraMap ℚ ↥F (b.repr ⟨x, hx⟩ i) : ℂ) * (b i : ℂ) from by
        simpa [Algebra.smul_def] using congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm]
      exact sum_mem fun i _ ↦ mul_mem (IntermediateField.algebraMap_mem (adjoin ↥F T)
        (algebraMap ℚ ↥F (b.repr ⟨x, hx⟩ i))) (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩))
    · exact subset_adjoin _ _ (Or.inr hxS)) (adjoin_le_iff.mpr <| by
    rintro y (⟨i, rfl⟩ | hyS)
    exacts [subset_adjoin _ _ (Or.inl (b i).2), subset_adjoin _ _ (Or.inr hyS)])]
  have : Finite T := (Set.finite_range _).union (Set.toFinite S)
  refine finiteDimensional_adjoin ?_; rintro y (⟨i, rfl⟩ | hyS)
  exacts [(IsIntegral.map E.val (Algebra.IsIntegral.isIntegral (R := ℚ) (b i))).tower_top,
    hS y hyS]
instance instFiniteDimensionalAdjTransOverRat (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (t : ℂ) : FiniteDimensional ↥(ratTransField t) ↥(adjTransOverRat E t) := by
  rw [adjTransOverRat_def, ← Set.union_empty (E : Set ℂ)]
  exact finiteDimensional_adjoin_union (S := ∅) fun _ h ↦ False.elim h
section
variable (E : IntermediateField ℚ ℂ) [Normal ℚ E] {F : IntermediateField ℚ ℂ}
  (L : IntermediateField ↥F ℂ) (hEL : E ≤ L.restrictScalars ℚ)
private def restrictNormalToBase : Gal(↥L/↥F) →* Gal(↥E/ℚ) :=
  let : Algebra ↥E ↥L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥E ↥L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (AlgEquiv.restrictNormalHom ↥E).comp (AlgEquiv.restrictScalarsHom ℚ)
private theorem coe_restrictNormalToBase_apply (σ : Gal(↥L/↥F)) (x : E) :
    ((restrictNormalToBase E L hEL σ x : E) : ℂ) = (σ ⟨x.1, hEL x.2⟩ : ℂ) :=
  let : Algebra ↥E ↥L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥E ↥L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) ↥E x)
end
/-- Restriction homomorphism `Gal(E(t) / ℚ(t)) →* Gal(E / ℚ)`. -/
def galAdjTransRestrict (E : IntermediateField ℚ ℂ) [Normal ℚ E] (t : ℂ) :
    Gal(↥(adjTransOverRat E t)/↥(ratTransField t)) →* Gal(↥E/ℚ) :=
  restrictNormalToBase E (adjTransOverRat E t) fun _ hx ↦ mem_adjTransOverRat_of_mem t hx
@[simp] theorem coe_galAdjTransRestrict_apply (E : IntermediateField ℚ ℂ) [Normal ℚ E] (t : ℂ)
    (σ : Gal(↥(adjTransOverRat E t)/↥(ratTransField t))) (x : E) :
    ((galAdjTransRestrict E t σ x : E) : ℂ) = (σ ⟨x.1, mem_adjTransOverRat_of_mem t x.2⟩ : ℂ) :=
  coe_restrictNormalToBase_apply E (adjTransOverRat E t) _ σ x
private def liftAdjTrans {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E] {t : ℂ}
    (ht : Transcendental ℚ t) (c : Gal(↥E/ℚ)) : Gal(↥(adjTransOverRat E t)/↥(ratTransField t)) :=
  let htE := transcendental_over_algebraic (E := E) ht
  let hEq := adjTransOverRat_restrictScalars_eq_adjoin_simple E t
  have htm := mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t)
  ratTransAlgEquiv (conjRatFuncAdjoin htE hEq (liftGalRatFunc c)) htm <| congrArg Subtype.val <|
    (conjRatFuncAdjoin_X_eq htE hEq (liftGalRatFunc c) htm (liftGalRatFunc_X c)).trans
      (ratFuncEquivOfAdjoin_X htE hEq htm)
private theorem coe_liftAdjTrans_mem {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) (c : Gal(↥E/ℚ)) (x : E) :
    (liftAdjTrans ht c ⟨x.1, mem_adjTransOverRat_of_mem t x.2⟩ : ℂ) = (c x : ℂ) := by
  rw [liftAdjTrans, coe_ratTransAlgEquiv]; exact coe_conjRatFuncAdjoin_C
    (transcendental_over_algebraic (E := E) ht)
    (adjTransOverRat_restrictScalars_eq_adjoin_simple E t) (liftGalRatFunc c)
    (fun _ ↦ mem_adjTransOverRat_of_mem t) (liftGalRatFunc_C c x)
section
variable {E : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ} (ht : Transcendental ℚ t)
/-- Canonical Galois isomorphism `Gal(E(t) / ℚ(t)) ≃* Gal(E / ℚ)`. -/
def galAdjTransEquiv : Gal(↥(adjTransOverRat E t)/↥(ratTransField t)) ≃* Gal(↥E/ℚ) where
  toFun := galAdjTransRestrict E t
  invFun := liftAdjTrans ht
  left_inv σ := AlgEquiv.coe_toAlgHom_injective <| algHom_ext_of_eq_adjoin ↥(ratTransField t)
    (adjTransOverRat_def E t) fun x hx ↦ Subtype.ext <|
      (coe_liftAdjTrans_mem ht _ ⟨x, hx⟩).trans (coe_galAdjTransRestrict_apply E t σ ⟨x, hx⟩)
  right_inv c := by ext x; rw [coe_galAdjTransRestrict_apply, coe_liftAdjTrans_mem]
  map_mul' := (galAdjTransRestrict E t).map_mul'
@[simp] theorem galAdjTransEquiv_apply (σ : Gal(↥(adjTransOverRat E t)/↥(ratTransField t))) :
    galAdjTransEquiv ht σ = galAdjTransRestrict E t σ := (rfl)
@[simp] theorem coe_galAdjTransEquiv_symm_mem (c : Gal(↥E/ℚ)) (x : E) :
    ((galAdjTransEquiv ht).symm c ⟨x.1, mem_adjTransOverRat_of_mem t x.2⟩ : ℂ) = (c x : ℂ) :=
  coe_liftAdjTrans_mem ht c x
end
end AdjTransGalois

/-! ### Kummer Coordinates on `Gal(E(t^{1/N}) / ℚ(t))` -/
section KummerRadCoordinates
private theorem radRoot_ne_zero (t : ℂ) (N : ℕ) : radRoot t N ≠ 0 := by
  rw [radRoot_def]; exact Complex.exp_ne_zero _
theorem radFieldOverRat_restrictScalars_eq_adjoin_radRoot (E : IntermediateField ℚ ℂ) {t : ℂ}
    (ht : t ≠ 0) {N : ℕ} (hN : N ≠ 0) : (radFieldOverRat E t N).restrictScalars ℚ =
      (adjoin ↥E ({radRoot t N} : Set ℂ)).restrictScalars ℚ := by
  refine le_antisymm ?_ ?_
  · have hrt : ratTransField t ≤ (adjoin ↥E ({radRoot t N} : Set ℂ)).restrictScalars ℚ := by
      rw [ratTransField, adjoin_le_iff, Set.singleton_subset_iff]
      simpa [radRoot_pow ht hN] using pow_mem (mem_adjoin_simple_self ↥E (radRoot t N)) N
    rw [← le_extendScalars_iff hrt, radFieldOverRat, adjoin_le_iff]; rintro x (hx | rfl)
    exacts [IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : ↥E), mem_adjoin_simple_self ↥E _]
  · exact (le_extendScalars_iff (fun _ ↦ mem_radFieldOverRat_of_mem) _).mp <|
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (radRoot_mem_radFieldOverRat E t N))
theorem radFieldOverRat_eq_adjoin_radRoot (E : IntermediateField ℚ ℂ) {t : ℂ} (ht : t ≠ 0)
    {N : ℕ} (hN : N ≠ 0) :
    (radFieldOverRat E t N : Set ℂ) = (adjoin ↥E ({radRoot t N} : Set ℂ) : Set ℂ) :=
  congrArg (fun F : IntermediateField ℚ ℂ ↦ (F : Set ℂ))
    (radFieldOverRat_restrictScalars_eq_adjoin_radRoot E ht hN)
private theorem radFieldOverRat_ext {E : IntermediateField ℚ ℂ} {t : ℂ} {N : ℕ}
    {σ₁ σ₂ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))}
    (hE : ∀ x : E, (σ₁ ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ) =
      (σ₂ ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ))
    (hr : (σ₁ ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) =
      (σ₂ ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ)) : σ₁ = σ₂ :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext_of_eq_adjoin _ (radFieldOverRat_def E t N)
    fun _ hx ↦ Subtype.ext (by rcases hx with hxE | rfl; exacts [hE ⟨_, hxE⟩, hr])
section
variable {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E] {t : ℂ}
  (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0)
private theorem coe_radConj_X_mul (ψ : RatFunc ↥E ≃+* RatFunc ↥E) (u : E)
    (hψX : ψ RatFunc.X = RatFunc.C u * RatFunc.X) :
    (conjRatFuncAdjoin (transcendental_radRoot ht hN)
      (radFieldOverRat_restrictScalars_eq_adjoin_radRoot E (transcendental_ne_zero ht) hN) ψ
      ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) = (u : ℂ) * radRoot t N := by
  let hEq := radFieldOverRat_restrictScalars_eq_adjoin_radRoot E (transcendental_ne_zero ht) hN
  rw [conjRatFuncAdjoin_X_eq _ hEq ψ (radRoot_mem_radFieldOverRat E t N) hψX, map_mul,
    IntermediateField.coe_mul,
    ratFuncEquivOfAdjoin_C _ hEq (fun _ ↦ mem_radFieldOverRat_of_mem) u,
    ratFuncEquivOfAdjoin_X _ hEq (radRoot_mem_radFieldOverRat E t N)]
private def radMulXEquiv (ψ : RatFunc ↥E ≃+* RatFunc ↥E) (u : E) (hu : (u : ℂ) ^ N = 1)
    (hψX : ψ RatFunc.X = RatFunc.C u * RatFunc.X) :
    Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)) := let ht0 := transcendental_ne_zero ht
  have htm : t ∈ radFieldOverRat E t N := adjTransOverRat_le_radFieldOverRat E t N
    (mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t))
  ratTransAlgEquiv (conjRatFuncAdjoin (transcendental_radRoot ht hN)
    (radFieldOverRat_restrictScalars_eq_adjoin_radRoot E ht0 hN) ψ) htm <| by
      rw [show (⟨t, htm⟩ : ↥(radFieldOverRat E t N)) = ⟨radRoot t N,
        radRoot_mem_radFieldOverRat E t N⟩ ^ N from Subtype.ext (radRoot_pow ht0 hN).symm,
        map_pow, IntermediateField.coe_pow, coe_radConj_X_mul ht hN ψ u hψX, mul_pow, hu, one_mul,
        radRoot_pow ht0 hN]
private theorem coe_radMulXEquiv_mem (ψ : RatFunc ↥E ≃+* RatFunc ↥E) (u : E) (hu) (hψX)
    {x y : E} (hψ : ψ (RatFunc.C x) = RatFunc.C y) :
    (radMulXEquiv ht hN ψ u hu hψX ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ) = y.1 := by
  rw [radMulXEquiv, coe_ratTransAlgEquiv]
  exact coe_conjRatFuncAdjoin_C (transcendental_radRoot ht hN)
    (radFieldOverRat_restrictScalars_eq_adjoin_radRoot E (transcendental_ne_zero ht) hN)
    ψ (fun _ ↦ mem_radFieldOverRat_of_mem) hψ
private theorem coe_radMulXEquiv_radRoot (ψ : RatFunc ↥E ≃+* RatFunc ↥E) (u : E) (hu) (hψX) :
    (radMulXEquiv ht hN ψ u hu hψX ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) =
      (u : ℂ) * radRoot t N := coe_radConj_X_mul ht hN ψ u hψX
private def liftOverRadRootFun (c : Gal(↥E/ℚ)) :
    Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)) :=
  radMulXEquiv ht hN (liftGalRatFunc c) 1 (by simp) (by simp [liftGalRatFunc_X])
private theorem coe_liftOverRadRootFun_mem (c : Gal(↥E/ℚ)) (x : E) :
    (liftOverRadRootFun ht hN c ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ) = (c x : ℂ) :=
  coe_radMulXEquiv_mem ht hN _ 1 (by simp) (by simp [liftGalRatFunc_X]) (liftGalRatFunc_C c x)
private theorem coe_liftOverRadRootFun_radRoot (c : Gal(↥E/ℚ)) :
    (liftOverRadRootFun ht hN c ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) =
      radRoot t N := by rw [liftOverRadRootFun, coe_radMulXEquiv_radRoot]; simp
end
/-- Canonical lift `Gal(E / ℚ) →* Gal(E(t^{1/N}) / ℚ(t))` fixing `t^{1/N}`. -/
def liftOverRadRoot (E : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ E] {t : ℂ}
    (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) :
    Gal(↥E/ℚ) →* Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)) where
  toFun := liftOverRadRootFun ht hN
  map_one' := radFieldOverRat_ext (fun x ↦ coe_liftOverRadRootFun_mem ht hN 1 x)
    (coe_liftOverRadRootFun_radRoot ht hN 1)
  map_mul' c₁ c₂ := radFieldOverRat_ext
    (fun x ↦ (coe_liftOverRadRootFun_mem ht hN (c₁ * c₂) x).trans <|
      (coe_liftOverRadRootFun_mem ht hN c₁ (c₂ x)).symm.trans
        (algEquiv_mul_eq (liftOverRadRootFun ht hN c₁) (liftOverRadRootFun ht hN c₂)
          ⟨_, mem_radFieldOverRat_of_mem (c₂ x).2⟩ (coe_liftOverRadRootFun_mem ht hN c₂ x)).symm)
    ((coe_liftOverRadRootFun_radRoot ht hN (c₁ * c₂)).trans <|
      (coe_liftOverRadRootFun_radRoot ht hN c₁).symm.trans
        (algEquiv_mul_eq (liftOverRadRootFun ht hN c₁) (liftOverRadRootFun ht hN c₂)
          ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩
          (coe_liftOverRadRootFun_radRoot ht hN c₂)).symm)
@[simp] theorem coe_liftOverRadRoot_mem {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (c : Gal(↥E/ℚ)) (x : E) :
    (liftOverRadRoot E ht hN c ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ) = (c x : ℂ) :=
  coe_liftOverRadRootFun_mem ht hN c x
@[simp] theorem coe_liftOverRadRoot_radRoot {E : IntermediateField ℚ ℂ}
    [Algebra.IsAlgebraic ℚ E] {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0)
    (c : Gal(↥E/ℚ)) :
    (liftOverRadRoot E ht hN c ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) =
      radRoot t N := coe_liftOverRadRootFun_radRoot ht hN c
private theorem radFieldOverRat_mono_agree {E₁ E₂ : IntermediateField ℚ ℂ} (hE : E₁ ≤ E₂)
    {t : ℂ} {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M)
    (σ₂ : Gal(↥(radFieldOverRat E₂ t M)/↥(ratTransField t)))
    (σ₁ : Gal(↥(radFieldOverRat E₁ t N)/↥(ratTransField t)))
    (h1 : ∀ y : E₁, (σ₂ ⟨y.1, mem_radFieldOverRat_of_mem (hE y.2)⟩ : ℂ) =
      (σ₁ ⟨y.1, mem_radFieldOverRat_of_mem y.2⟩ : ℂ))
    (h2 : (σ₂ (⟨radRoot t M, radRoot_mem_radFieldOverRat E₂ t M⟩ ^ (M / N)) : ℂ) =
      (σ₁ ⟨radRoot t N, radRoot_mem_radFieldOverRat E₁ t N⟩ : ℂ)) (x : radFieldOverRat E₁ t N) :
    (σ₂ ⟨x.1, radFieldOverRat_mono hE t hN hM hdvd x.2⟩ : ℂ) = (σ₁ x : ℂ) := by
  have heq : ((radFieldOverRat E₂ t M).val.comp σ₂.toAlgHom).comp
      (IntermediateField.inclusion (radFieldOverRat_mono hE t hN hM hdvd)) =
      (radFieldOverRat E₁ t N).val.comp σ₁.toAlgHom :=
    algHom_ext_of_eq_adjoin ↥(ratTransField t) (radFieldOverRat_def E₁ t N) fun y hy ↦ by
      rcases hy with hyE | rfl; · exact h1 ⟨y, hyE⟩
      exact (congrArg (fun z : ↥(radFieldOverRat E₂ t M) ↦ (σ₂ z : ℂ))
        (Subtype.ext (radRoot_pow_div t hN hM hdvd).symm)).trans h2
  exact DFunLike.congr_fun heq x
theorem coe_liftOverRadRoot_mono {E₁ E₂ : IntermediateField ℚ ℂ}
    [Algebra.IsAlgebraic ℚ E₁] [Algebra.IsAlgebraic ℚ E₂] (hE : E₁ ≤ E₂)
    {t : ℂ} (ht : Transcendental ℚ t) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (hdvd : N ∣ M) (c₂ : Gal(↥E₂/ℚ)) (c₁ : Gal(↥E₁/ℚ))
    (hc : ∀ x : E₁, (c₁ x : ℂ) = (c₂ ⟨x.1, hE x.2⟩ : ℂ)) (x : radFieldOverRat E₁ t N) :
    (liftOverRadRoot E₂ ht hM c₂ ⟨x.1, radFieldOverRat_mono hE t hN hM hdvd x.2⟩ : ℂ) =
      (liftOverRadRoot E₁ ht hN c₁ x : ℂ) := radFieldOverRat_mono_agree hE hN hM hdvd _ _
    (fun y ↦ (coe_liftOverRadRoot_mem ht hM c₂ ⟨y.1, hE y.2⟩).trans
      ((hc y).symm.trans (coe_liftOverRadRoot_mem ht hN c₁ y).symm))
    (by rw [map_pow, IntermediateField.coe_pow, coe_liftOverRadRoot_radRoot,
      coe_liftOverRadRoot_radRoot, radRoot_pow_div t hN hM hdvd]) x
private def ratFuncScaleX {K : Type*} [Field K] (u : Kˣ) : RatFunc K ≃ₐ[K] RatFunc K :=
  let φ (v : Kˣ) : Polynomial K →ₐ[K] Polynomial K :=
    Polynomial.aeval (Polynomial.C (v : K) * Polynomial.X)
  have hcomp (v : Kˣ) : (φ v).comp (φ v⁻¹) = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext; simp [φ, ← mul_assoc, ← Polynomial.C_mul]
  IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.ofAlgHom (φ u) (φ u⁻¹) (hcomp u) (hcomp u⁻¹))
private theorem ratFuncScaleX_X {K : Type*} [Field K] (u : Kˣ) :
    (ratFuncScaleX u).toRingEquiv RatFunc.X = RatFunc.C (u : K) * RatFunc.X :=
  (IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _).trans <| by
    simp [AlgEquiv.ofAlgHom_apply, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
private theorem zetaN_pow_mod {N : ℕ} (hN : N ≠ 0) (a : ℕ) : zetaN N ^ (a % N) = zetaN N ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, (isPrimitiveRoot_zetaN hN).pow_eq_one,
    one_pow, one_mul]
private theorem zetaN_pow_zmod_add {N : ℕ} (hN : N ≠ 0) (k₁ k₂ : ZMod N) :
    zetaN N ^ (k₁ + k₂).val = zetaN N ^ k₁.val * zetaN N ^ k₂.val := by
  have : NeZero N := ⟨hN⟩; rw [ZMod.val_add, zetaN_pow_mod hN, pow_add]
private theorem zetaN_pow_zmod_mul {N : ℕ} (hN : N ≠ 0) (k₁ k₂ : ZMod N) :
    zetaN N ^ (k₁ * k₂).val = (zetaN N ^ k₁.val) ^ k₂.val := by
  rw [ZMod.val_mul, zetaN_pow_mod hN, pow_mul]
private theorem zetaN_pow_castHom {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M)
    (k : ZMod M) : zetaN N ^ (ZMod.castHom hdvd (ZMod N) k).val = zetaN N ^ k.val := by
  have : NeZero M := ⟨hM⟩; rw [ZMod.castHom_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val k, ZMod.cast_natCast hdvd, ZMod.val_natCast]
  exact zetaN_pow_mod hN k.val
private def kummerUnit {E : IntermediateField ℚ ℂ} {N : ℕ} (hN : N ≠ 0)
    (hζ : zetaN N ∈ E) (k : ZMod N) : (↥E)ˣ := Units.mk0 ((⟨zetaN N, hζ⟩ : ↥E) ^ k.val) <|
  pow_ne_zero _ fun h0 ↦ (isPrimitiveRoot_zetaN hN).ne_zero hN (congrArg Subtype.val h0)
/-- Kummer shift automorphism `radRoot t N ↦ zetaN N ^ k.val * radRoot t N` fixing `E(t)`. -/
def kummerShiftHom {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E] {t : ℂ}
    (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E) (k : ZMod N) :
    Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)) :=
  radMulXEquiv ht hN (ratFuncScaleX (kummerUnit hN hζ k)).toRingEquiv _ (by
    simp only [kummerUnit, Units.val_mk0, SubmonoidClass.coe_pow]
    rw [← pow_mul, mul_comm k.val N, pow_mul, (isPrimitiveRoot_zetaN hN).pow_eq_one, one_pow])
    (ratFuncScaleX_X _)
private theorem algEquiv_fix_adjTrans_of_fix_base {E : IntermediateField ℚ ℂ} {t : ℂ}
    {L : IntermediateField ↥(ratTransField t) ℂ} (hL : adjTransOverRat E t ≤ L)
    (σ : Gal(↥L/↥(ratTransField t)))
    (hfix : ∀ y : E, (σ ⟨y.1, hL (mem_adjTransOverRat_of_mem t y.2)⟩ : ℂ) = y.1)
    {x : ℂ} (hx : x ∈ adjTransOverRat E t) : (σ ⟨x, hL hx⟩ : ℂ) = x := by
  have heq : (L.val.comp σ.toAlgHom).comp (IntermediateField.inclusion hL) =
      (adjTransOverRat E t).val :=
    algHom_ext_of_eq_adjoin ↥(ratTransField t) (adjTransOverRat_def E t) fun y hy ↦ hfix ⟨y, hy⟩
  exact DFunLike.congr_fun heq ⟨x, hx⟩
section
variable {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E] {t : ℂ}
  (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E)
@[simp] theorem coe_kummerShiftHom_mem (k : ZMod N) (x : E) :
    (kummerShiftHom ht hN hζ k ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ) = x.1 :=
  coe_radMulXEquiv_mem ht hN _ _ _ _ ((ratFuncScaleX _).commutes x)
@[simp] theorem coe_kummerShiftHom_radRoot (k : ZMod N) :
    (kummerShiftHom ht hN hζ k ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) =
      zetaN N ^ k.val * radRoot t N := by
  dsimp [kummerShiftHom]; rw [coe_radMulXEquiv_radRoot]; simp [kummerUnit]
@[simp] theorem coe_kummerShiftHom_mem_adjTrans (k : ZMod N) {x : ℂ}
    (hx : x ∈ adjTransOverRat E t) :
    (kummerShiftHom ht hN hζ k ⟨x, adjTransOverRat_le_radFieldOverRat E t N hx⟩ : ℂ) = x :=
  algEquiv_fix_adjTrans_of_fix_base (adjTransOverRat_le_radFieldOverRat E t N)
    (kummerShiftHom ht hN hζ k) (fun y ↦ coe_kummerShiftHom_mem ht hN hζ k y) hx
/-- `kummerShiftHom k` promoted to an `E(t)`-automorphism of `E(t^{1/N})`. -/
def kummerShiftOverAdjTransHom (k : ZMod N) :
    Gal(↥(extendScalars (adjTransOverRat_le_radFieldOverRat E t N))/↥(adjTransOverRat E t)) :=
  AlgEquiv.ofRingEquiv (f := (kummerShiftHom ht hN hζ k).toRingEquiv) fun r ↦
    Subtype.ext (coe_kummerShiftHom_mem_adjTrans ht hN hζ k r.2)
@[simp] theorem kummerShiftHom_zero : kummerShiftHom ht hN hζ 0 = 1 :=
  radFieldOverRat_ext (fun x ↦ coe_kummerShiftHom_mem ht hN hζ 0 x) (by simp)
theorem kummerShiftHom_add (k₁ k₂ : ZMod N) : kummerShiftHom ht hN hζ (k₁ + k₂) =
    kummerShiftHom ht hN hζ k₁ * kummerShiftHom ht hN hζ k₂ := radFieldOverRat_ext
    (fun x ↦ (coe_kummerShiftHom_mem ht hN hζ (k₁ + k₂) x).trans <|
      (coe_kummerShiftHom_mem ht hN hζ k₁ x).symm.trans
        (algEquiv_mul_eq (kummerShiftHom ht hN hζ k₁) (kummerShiftHom ht hN hζ k₂)
          ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ (coe_kummerShiftHom_mem ht hN hζ k₂ x)).symm)
    (by rw [coe_kummerShiftHom_radRoot, algEquiv_mul_eq (kummerShiftHom ht hN hζ k₁)
      (kummerShiftHom ht hN hζ k₂) (⟨zetaN N, mem_radFieldOverRat_of_mem hζ⟩ ^ k₂.val *
        ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩) (coe_kummerShiftHom_radRoot ht hN hζ
      k₂), map_mul, map_pow, IntermediateField.coe_mul, IntermediateField.coe_pow,
      coe_kummerShiftHom_mem ht hN hζ k₁ ⟨zetaN N, hζ⟩, coe_kummerShiftHom_radRoot,
      zetaN_pow_zmod_add hN]; ring)
theorem kummerShiftHom_neg (k : ZMod N) :
    kummerShiftHom ht hN hζ (-k) = (kummerShiftHom ht hN hζ k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← kummerShiftHom_add, neg_add_cancel, kummerShiftHom_zero])
end
theorem coe_kummerShiftHom_mono {E₁ E₂ : IntermediateField ℚ ℂ}
    [Algebra.IsAlgebraic ℚ E₁] [Algebra.IsAlgebraic ℚ E₂] (hE : E₁ ≤ E₂)
    {t : ℂ} (ht : Transcendental ℚ t) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (hdvd : N ∣ M) (hζ₁ : zetaN N ∈ E₁) (hζ₂ : zetaN M ∈ E₂) (k : ZMod M)
    (x : radFieldOverRat E₁ t N) :
    (kummerShiftHom ht hM hζ₂ k ⟨x.1, radFieldOverRat_mono hE t hN hM hdvd x.2⟩ : ℂ) =
      (kummerShiftHom ht hN hζ₁ (ZMod.castHom hdvd (ZMod N) k) x : ℂ) :=
  radFieldOverRat_mono_agree hE hN hM hdvd _ _
    (fun y ↦ (coe_kummerShiftHom_mem ht hM hζ₂ k ⟨y.1, hE y.2⟩).trans
      (coe_kummerShiftHom_mem ht hN hζ₁ (ZMod.castHom hdvd (ZMod N) k) y).symm)
    (by rw [map_pow, IntermediateField.coe_pow, coe_kummerShiftHom_radRoot,
      coe_kummerShiftHom_radRoot, mul_pow, ← pow_mul, mul_comm k.val (M / N), pow_mul,
      zetaN_pow_div hN hM hdvd, radRoot_pow_div t hN hM hdvd, zetaN_pow_castHom hN hM hdvd]) x
private theorem normal_radFieldOverBase {E F : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ}
    (ht : t ≠ 0) (htF : t ∈ F) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E) :
    Normal ↥F ↥(adjoin ↥F ((E : Set ℂ) ∪ {radRoot t N})) := by
  refine normal_adjoin_of_splits ?_; rintro x (hxE | rfl)
  · exact splits_minpoly_of_mem_normal (L := adjoin ↥F ((E : Set ℂ) ∪ {radRoot t N}))
      (fun _ hx ↦ subset_adjoin _ _ (Or.inl hx)) hxE
  · let tF : ↥F := ⟨t, htF⟩; let L := adjoin ↥F ((E : Set ℂ) ∪ {radRoot t N})
    have hroot : Polynomial.aeval (radRoot t N) (Polynomial.X ^ N - Polynomial.C tF) = 0 := by
      simp [tF, radRoot_pow ht hN]
    refine ⟨⟨Polynomial.X ^ N - Polynomial.C tF, Polynomial.monic_X_pow_sub_C _ hN, hroot⟩, ?_⟩
    have hζL : IsPrimitiveRoot (⟨zetaN N, subset_adjoin _ _ (Or.inl hζ)⟩ : ↥L) N :=
      (isPrimitiveRoot_zetaN hN).of_map_of_injective L.val.injective
    have hr : (⟨radRoot t N, subset_adjoin _ _ (Or.inr rfl)⟩ : ↥L) ^ N =
        algebraMap ↥F ↥L tF := Subtype.ext (radRoot_pow ht hN)
    have hsp : ((Polynomial.X ^ N - Polynomial.C tF).map (algebraMap ↥F ↥L)).Splits := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζL hr
    exact hsp.of_dvd (Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero
      (Nat.pos_of_ne_zero hN) tF)) (Polynomial.map_dvd _ (minpoly.dvd _ _ hroot))
theorem normal_radFieldOverRat {E : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ}
    (ht : t ≠ 0) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E) :
    Normal ↥(ratTransField t) ↥(radFieldOverRat E t N) :=
  normal_radFieldOverBase ht (mem_ratTransField_self t) hN hζ
theorem isGalois_radFieldOverRat {E : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ}
    (ht : t ≠ 0) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E) :
    IsGalois ↥(ratTransField t) ↥(radFieldOverRat E t N) :=
  have := normal_radFieldOverRat ht hN hζ; isGalois_of_normal_of_charZero
private theorem finiteDimensional_adjoin_union_radRoot {E F : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] {t : ℂ} (htF : t ∈ F) (N : ℕ) :
    FiniteDimensional ↥F ↥(adjoin ↥F ((E : Set ℂ) ∪ {radRoot t N})) := by
  refine finiteDimensional_adjoin_union fun y hy ↦ ?_; rw [Set.mem_singleton_iff.mp hy]
  by_cases h : N = 0 ∨ t = 0
  · rcases h with rfl | rfl <;> simp [radRoot_def, isIntegral_one]
  · push Not at h; exact ⟨Polynomial.X ^ N - Polynomial.C ⟨t, htF⟩,
      Polynomial.monic_X_pow_sub_C _ h.1, by simp [radRoot_pow h.2 h.1]⟩
instance instFiniteDimensionalRadFieldOverRat (E : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ E] (t : ℂ) (N : ℕ) :
    FiniteDimensional ↥(ratTransField t) ↥(radFieldOverRat E t N) :=
  finiteDimensional_adjoin_union_radRoot (mem_ratTransField_self t) N
/-- Restriction homomorphism `Gal(E(t^{1/N}) / ℚ(t)) →* Gal(E / ℚ)`. -/
def galRadOverRatRestrict (E : IntermediateField ℚ ℂ) [Normal ℚ E] (t : ℂ) (N : ℕ) :
    Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)) →* Gal(↥E/ℚ) :=
  restrictNormalToBase E (radFieldOverRat E t N) fun _ hx ↦ mem_radFieldOverRat_of_mem hx
@[simp] theorem coe_galRadOverRatRestrict_apply (E : IntermediateField ℚ ℂ) [Normal ℚ E] (t : ℂ)
    (N : ℕ) (σ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) (x : E) :
    ((galRadOverRatRestrict E t N σ x : E) : ℂ) = (σ ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩ : ℂ) :=
  coe_restrictNormalToBase_apply E (radFieldOverRat E t N) _ σ x
@[simp] theorem galRadOverRatRestrict_liftOverRadRoot {E : IntermediateField ℚ ℂ} [Normal ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (c : Gal(↥E/ℚ)) :
    galRadOverRatRestrict E t N (liftOverRadRoot E ht hN c) = c := by
  ext x; rw [coe_galRadOverRatRestrict_apply, coe_liftOverRadRoot_mem]
@[simp] theorem galRadOverRatRestrict_kummerShiftHom {E : IntermediateField ℚ ℂ} [Normal ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E) (k : ZMod N) :
    galRadOverRatRestrict E t N (kummerShiftHom ht hN hζ k) = 1 := by
  ext x; rw [coe_galRadOverRatRestrict_apply, coe_kummerShiftHom_mem]; rfl
private theorem existsUnique_zmod_pow_eq {N : ℕ} (hN : N ≠ 0) {w : ℂ} (hw : w ^ N = 1) :
    ∃! k : ZMod N, zetaN N ^ k.val = w := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨i, hi, hiw⟩ := (isPrimitiveRoot_zetaN hN).eq_pow_of_pow_eq_one hw
  refine ⟨(i : ZMod N), by simpa [ZMod.val_natCast_of_lt hi] using hiw, fun j hj ↦ ?_⟩
  apply ZMod.val_injective N; rw [ZMod.val_natCast_of_lt hi]
  exact (isPrimitiveRoot_zetaN hN).pow_inj (ZMod.val_lt j) hi (hj.trans hiw.symm)
private def zmodZetaLog {N : ℕ} (hN : N ≠ 0) {w : ℂ} (hw : w ^ N = 1) : ZMod N :=
  (existsUnique_zmod_pow_eq hN hw).exists.choose
private theorem zetaN_pow_zmodZetaLog {N : ℕ} (hN : N ≠ 0) {w : ℂ} (hw : w ^ N = 1) :
    zetaN N ^ (zmodZetaLog hN hw).val = w := (existsUnique_zmod_pow_eq hN hw).exists.choose_spec
private theorem zmodZetaLog_eq_of_eq {N : ℕ} (hN : N ≠ 0) {w : ℂ} (hw : w ^ N = 1) {k : ZMod N}
    (hk : w = zetaN N ^ k.val) : zmodZetaLog hN hw = k :=
  (existsUnique_zmod_pow_eq hN hw).unique (zetaN_pow_zmodZetaLog hN hw) hk.symm
/-- Kummer cocycle exponent `radZetaPow σ : ZMod N` with `σ (t^{1/N}) = ζ_N ^ val * t^{1/N}`. -/
def radZetaPow {E : IntermediateField ℚ ℂ} {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ}
    (hN : N ≠ 0) (σ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) : ZMod N :=
  have hw : ((σ ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) / radRoot t N) ^ N = 1 := by
    have ht0 := transcendental_ne_zero ht
    have h1 : (σ ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) ^ N = t := by
      rw [← IntermediateField.coe_pow, ← map_pow, show (⟨radRoot t N, _⟩ :
        ↥(radFieldOverRat E t N)) ^ N = algebraMap ↥(ratTransField t) _
          ⟨t, mem_ratTransField_self t⟩ from Subtype.ext (radRoot_pow ht0 hN),
        AlgEquiv.commutes]; rfl
    rw [div_pow, h1, radRoot_pow ht0 hN, div_self ht0]
  zmodZetaLog hN hw
section
variable {E : IntermediateField ℚ ℂ} {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0)
theorem coe_radRoot_apply (σ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) :
    (σ ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) =
      zetaN N ^ (radZetaPow ht hN σ).val * radRoot t N := by
  rw [radZetaPow, zetaN_pow_zmodZetaLog, div_mul_cancel₀ _ (radRoot_ne_zero t N)]
theorem radZetaPow_eq_of_eq {σ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))} {k : ZMod N}
    (hk : (σ ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩ : ℂ) =
      zetaN N ^ k.val * radRoot t N) : radZetaPow ht hN σ = k := by
  rw [radZetaPow]
  exact zmodZetaLog_eq_of_eq hN _ (by rw [hk, mul_div_cancel_right₀ _ (radRoot_ne_zero t N)])
@[simp] theorem radZetaPow_one :
    radZetaPow ht hN (1 : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) = 0 :=
  radZetaPow_eq_of_eq ht hN (by simp)
end
@[simp] theorem radZetaPow_liftOverRadRoot {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (c : Gal(↥E/ℚ)) :
    radZetaPow ht hN (liftOverRadRoot E ht hN c) = 0 := radZetaPow_eq_of_eq ht hN (by simp)
@[simp] theorem radZetaPow_kummerShiftHom {E : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E) (k : ZMod N) :
    radZetaPow ht hN (kummerShiftHom ht hN hζ k) = k :=
  radZetaPow_eq_of_eq ht hN (coe_kummerShiftHom_radRoot ht hN hζ k)
theorem radZetaPow_mono {E₁ E₂ : IntermediateField ℚ ℂ} (hE : E₁ ≤ E₂) {t : ℂ}
    (ht : Transcendental ℚ t) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M)
    (σ₂ : Gal(↥(radFieldOverRat E₂ t M)/↥(ratTransField t)))
    (σ₁ : Gal(↥(radFieldOverRat E₁ t N)/↥(ratTransField t))) (hσ : ∀ x : radFieldOverRat E₁ t N,
      (σ₁ x : ℂ) = (σ₂ ⟨x.1, radFieldOverRat_mono hE t hN hM hdvd x.2⟩ : ℂ)) :
    radZetaPow ht hN σ₁ = ZMod.castHom hdvd (ZMod N) (radZetaPow ht hM σ₂) := by
  refine radZetaPow_eq_of_eq ht hN ?_; rw [hσ ⟨radRoot t N, radRoot_mem_radFieldOverRat E₁ t N⟩,
    show (⟨radRoot t N, _⟩ : ↥(radFieldOverRat E₂ t M)) =
      ⟨radRoot t M, radRoot_mem_radFieldOverRat E₂ t M⟩ ^ (M / N) from
      Subtype.ext (radRoot_pow_div t hN hM hdvd).symm,
    map_pow, IntermediateField.coe_pow, coe_radRoot_apply ht hM σ₂, mul_pow, ← pow_mul,
    mul_comm (radZetaPow ht hM σ₂).val (M / N), pow_mul, zetaN_pow_div hN hM hdvd,
    radRoot_pow_div t hN hM hdvd, zetaN_pow_castHom hN hM hdvd]
private theorem zetaN_aut_pow_eq_one {E : IntermediateField ℚ ℂ} {N : ℕ} (hN : N ≠ 0)
    (hζ : zetaN N ∈ E) (c : Gal(↥E/ℚ)) : (c ⟨zetaN N, hζ⟩ : ℂ) ^ N = 1 := by
  rw [← IntermediateField.coe_pow, ← map_pow, show (⟨zetaN N, hζ⟩ : ↥E) ^ N = 1 from
    Subtype.ext (isPrimitiveRoot_zetaN hN).pow_eq_one, map_one]; rfl
/-- Cyclotomic character `Gal(E / ℚ) → ZMod N` with `c (ζ_N) = ζ_N ^ val`. -/
def zetaCycChar {E : IntermediateField ℚ ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E)
    (c : Gal(↥E/ℚ)) : ZMod N := zmodZetaLog hN (zetaN_aut_pow_eq_one hN hζ c)
section
variable {E : IntermediateField ℚ ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E)
theorem coe_zetaN_apply (c : Gal(↥E/ℚ)) :
    (c ⟨zetaN N, hζ⟩ : ℂ) = zetaN N ^ (zetaCycChar hN hζ c).val :=
  (zetaN_pow_zmodZetaLog hN (zetaN_aut_pow_eq_one hN hζ c)).symm
theorem zetaCycChar_eq_of_eq {c : Gal(↥E/ℚ)} {a : ZMod N}
    (ha : (c ⟨zetaN N, hζ⟩ : ℂ) = zetaN N ^ a.val) : zetaCycChar hN hζ c = a :=
  zmodZetaLog_eq_of_eq hN _ ha
@[simp] theorem zetaCycChar_one : zetaCycChar hN hζ 1 = 1 := by
  have : NeZero N := ⟨hN⟩; refine zetaCycChar_eq_of_eq hN hζ ?_
  rcases eq_or_ne N 1 with rfl | hN1; · simp [zetaN_def]
  rw [show (1 : ZMod N).val = 1 from by rw [← Nat.cast_one, ZMod.val_natCast_of_lt
    (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hN) hN1.symm)], pow_one]; rfl
theorem zetaCycChar_mul (c₁ c₂ : Gal(↥E/ℚ)) :
    zetaCycChar hN hζ (c₁ * c₂) = zetaCycChar hN hζ c₁ * zetaCycChar hN hζ c₂ :=
  zetaCycChar_eq_of_eq hN hζ <| by rw [algEquiv_mul_eq c₁ c₂
    (⟨zetaN N, hζ⟩ ^ (zetaCycChar hN hζ c₂).val) (coe_zetaN_apply hN hζ c₂), map_pow,
    IntermediateField.coe_pow, coe_zetaN_apply hN hζ c₁, zetaN_pow_zmod_mul hN]
end
section
variable {E : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ} (ht : Transcendental ℚ t) {N : ℕ}
  (hN : N ≠ 0) (hζ : zetaN N ∈ E)
theorem radZetaPow_mul (σ₁ σ₂ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) :
    radZetaPow ht hN (σ₁ * σ₂) = radZetaPow ht hN σ₁ +
      zetaCycChar hN hζ (galRadOverRatRestrict E t N σ₁) * radZetaPow ht hN σ₂ :=
  radZetaPow_eq_of_eq ht hN <| by
    rw [algEquiv_mul_eq σ₁ σ₂ (⟨zetaN N, mem_radFieldOverRat_of_mem hζ⟩ ^
        (radZetaPow ht hN σ₂).val * ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩)
        (coe_radRoot_apply ht hN σ₂), map_mul, map_pow, IntermediateField.coe_mul,
      IntermediateField.coe_pow, coe_radRoot_apply ht hN σ₁,
      ← coe_galRadOverRatRestrict_apply E t N σ₁ ⟨zetaN N, hζ⟩, coe_zetaN_apply hN hζ,
      ← zetaN_pow_zmod_mul hN, mul_left_comm, ← mul_assoc, ← zetaN_pow_zmod_add hN]
/-- Explicit Kummer coordinate bijection `Gal(E(t^{1/N}) / ℚ(t)) ≃ Gal(E / ℚ) × ZMod N`. -/
def galRadOverRatCoordEquiv :
    Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)) ≃ Gal(↥E/ℚ) × ZMod N where
  toFun σ := (galRadOverRatRestrict E t N σ, radZetaPow ht hN σ)
  invFun p := kummerShiftHom ht hN hζ p.2 * liftOverRadRoot E ht hN p.1
  left_inv σ := radFieldOverRat_ext (fun x ↦ (algEquiv_mul_eq _ _ ⟨_, mem_radFieldOverRat_of_mem
      (galRadOverRatRestrict E t N σ x).2⟩ (coe_liftOverRadRoot_mem ht hN _ x)).trans
      ((coe_kummerShiftHom_mem ht hN hζ _ _).trans (coe_galRadOverRatRestrict_apply E t N σ x)))
    ((algEquiv_mul_eq _ _ ⟨radRoot t N, radRoot_mem_radFieldOverRat E t N⟩
      (coe_liftOverRadRoot_radRoot ht hN _)).trans
      ((coe_kummerShiftHom_radRoot ht hN hζ _).trans (coe_radRoot_apply ht hN σ).symm))
  right_inv p := by apply Prod.ext <;> simp [radZetaPow_mul ht hN hζ]
@[simp] theorem galRadOverRatCoordEquiv_apply (σ) : galRadOverRatCoordEquiv ht hN hζ σ =
    (galRadOverRatRestrict E t N σ, radZetaPow ht hN σ) := (rfl)
@[simp] theorem galRadOverRatCoordEquiv_symm_apply (p : Gal(↥E/ℚ) × ZMod N) :
    (galRadOverRatCoordEquiv ht hN hζ).symm p =
      kummerShiftHom ht hN hζ p.2 * liftOverRadRoot E ht hN p.1 := (rfl)
theorem galRadOverRatCoordEquiv_mul (σ₁ σ₂ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) :
    galRadOverRatCoordEquiv ht hN hζ (σ₁ * σ₂) =
      ((galRadOverRatCoordEquiv ht hN hζ σ₁).1 * (galRadOverRatCoordEquiv ht hN hζ σ₂).1,
       (galRadOverRatCoordEquiv ht hN hζ σ₁).2 + zetaCycChar hN hζ
        (galRadOverRatCoordEquiv ht hN hζ σ₁).1 * (galRadOverRatCoordEquiv ht hN hζ σ₂).2) := by
  simp [galRadOverRatCoordEquiv_apply, map_mul, radZetaPow_mul ht hN hζ]
end
theorem galRadOverRatRestrict_surjective {E : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ}
    (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) :
    Function.Surjective (galRadOverRatRestrict E t N) :=
  fun c ↦ ⟨liftOverRadRoot E ht hN c, galRadOverRatRestrict_liftOverRadRoot ht hN c⟩
theorem galRadOverRatCoordEquiv_restrict_mono {E₁ E₂ : IntermediateField ℚ ℂ}
    [Normal ℚ E₁] [Normal ℚ E₂] (hE : E₁ ≤ E₂) {t : ℂ} (ht : Transcendental ℚ t)
    {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M) (hζ₁ : zetaN N ∈ E₁) (hζ₂ : zetaN M ∈ E₂)
    (σ₂ : Gal(↥(radFieldOverRat E₂ t M)/↥(ratTransField t)))
    (σ₁ : Gal(↥(radFieldOverRat E₁ t N)/↥(ratTransField t))) (hσ : ∀ x : radFieldOverRat E₁ t N,
      (σ₁ x : ℂ) = (σ₂ ⟨x.1, radFieldOverRat_mono hE t hN hM hdvd x.2⟩ : ℂ)) :
    galRadOverRatCoordEquiv ht hN hζ₁ σ₁ =
      (let : Algebra ↥E₁ ↥E₂ := (IntermediateField.inclusion hE).toRingHom.toAlgebra
       have : IsScalarTower ℚ ↥E₁ ↥E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
       AlgEquiv.restrictNormalHom ↥E₁ (galRadOverRatCoordEquiv ht hM hζ₂ σ₂).1,
       ZMod.castHom hdvd (ZMod N) (galRadOverRatCoordEquiv ht hM hζ₂ σ₂).2) :=
  let : Algebra ↥E₁ ↥E₂ := (IntermediateField.inclusion hE).toRingHom.toAlgebra
  have : IsScalarTower ℚ ↥E₁ ↥E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  Prod.ext (AlgEquiv.ext fun x ↦ Subtype.ext <|
    (coe_galRadOverRatRestrict_apply E₁ t N σ₁ x).trans
      ((hσ ⟨x.1, mem_radFieldOverRat_of_mem x.2⟩).trans <|
        (coe_galRadOverRatRestrict_apply E₂ t M σ₂ ⟨x.1, hE x.2⟩).symm.trans
          (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes
            (galRadOverRatRestrict E₂ t M σ₂) ↥E₁ x)).symm))
    (radZetaPow_mono hE ht hN hM hdvd σ₂ σ₁ hσ)
theorem radFieldSeq_mono (E : IntermediateField ℚ ℂ) (t : ℂ) :
    Monotone (fun P : DivPoset ↦ radFieldOverRat E t P.val) :=
  fun _ _ h ↦ radFieldOverRat_mono le_rfl t (PNat.ne_zero _) (PNat.ne_zero _) h
theorem normal_radFieldSeq {E : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ}
    (ht : Transcendental ℚ t) (hζ : ∀ N : DivPoset, zetaN N.val ∈ E) (P : DivPoset) :
    Normal ↥(ratTransField t) ↥(radFieldOverRat E t P.val) :=
  normal_radFieldOverRat (transcendental_ne_zero ht) (PNat.ne_zero _) (hζ P)
section
variable {E : IntermediateField ℚ ℂ} [Normal ℚ E] {t : ℂ} (ht : Transcendental ℚ t)
  (hζ : ∀ N : DivPoset, zetaN N.val ∈ E) ⦃N M : DivPoset⦄ (hNM : N ≤ M)
theorem galRadOverRatCoordEquiv_galRestrictHom
    (σ : Gal(↥(radFieldOverRat E t M.val)/↥(ratTransField t))) : let _ := normal_radFieldSeq ht hζ
    galRadOverRatCoordEquiv ht (PNat.ne_zero N.val) (hζ N)
        (galRestrictHom (fun P : DivPoset ↦ radFieldOverRat E t P.val)
          (radFieldSeq_mono E t) hNM σ) =
      ((galRadOverRatCoordEquiv ht (PNat.ne_zero M.val) (hζ M) σ).1,
       ZMod.castHom (DivPoset.le_iff.mp hNM) (ZMod N.val)
        (galRadOverRatCoordEquiv ht (PNat.ne_zero M.val) (hζ M) σ).2) := by
  intro _; refine Prod.ext (AlgEquiv.ext fun x ↦ Subtype.ext <|
    (coe_galRadOverRatRestrict_apply _ _ _ _ x).trans <|
      (coe_galRestrictHom_apply _ (radFieldSeq_mono E t) hNM σ _).trans
        (coe_galRadOverRatRestrict_apply _ _ _ σ ⟨x.1, x.2⟩).symm)
    (radZetaPow_mono le_rfl ht (PNat.ne_zero _) (PNat.ne_zero _) (DivPoset.le_iff.mp hNM) σ _
      fun y ↦ coe_galRestrictHom_apply _ (radFieldSeq_mono E t) hNM σ y)
theorem galRestrictHom_liftOverRadRoot (c : Gal(↥E/ℚ)) : let _ := normal_radFieldSeq ht hζ
    galRestrictHom (fun P : DivPoset ↦ radFieldOverRat E t P.val) (radFieldSeq_mono E t) hNM
        (liftOverRadRoot E ht (PNat.ne_zero M.val) c) =
      liftOverRadRoot E ht (PNat.ne_zero N.val) c := by
  intro _; ext x; exact (coe_galRestrictHom_apply _ (radFieldSeq_mono E t) hNM _ x).trans
    (coe_liftOverRadRoot_mono le_rfl ht _ _ (DivPoset.le_iff.mp hNM) c c (fun _ ↦ rfl) x)
theorem galRestrictHom_kummerShiftHom (k : ZMod M.val) : let _ := normal_radFieldSeq ht hζ
    galRestrictHom (fun P : DivPoset ↦ radFieldOverRat E t P.val) (radFieldSeq_mono E t) hNM
        (kummerShiftHom ht (PNat.ne_zero M.val) (hζ M) k) =
      kummerShiftHom ht (PNat.ne_zero N.val) (hζ N)
        (ZMod.castHom (DivPoset.le_iff.mp hNM) (ZMod N.val) k) := by
  intro _; ext x; exact (coe_galRestrictHom_apply _ (radFieldSeq_mono E t) hNM _ x).trans
    (coe_kummerShiftHom_mono le_rfl ht _ _ (DivPoset.le_iff.mp hNM) (hζ N) (hζ M) k x)
end
end KummerRadCoordinates

/-! ### Galois Theory over `K(t)` and Profinite Radical Quotient -/
section QuadAndInftyGalois
theorem normal_radFieldOverQuad {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) [Normal ℚ E] {t : ℂ} (ht : t ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hζ : zetaN N ∈ E) : Normal ↥(quadTransField D t) ↥(radFieldOverQuad hKE t N) :=
  normal_radFieldOverBase ht (mem_quadTransField_self D t) hN hζ
theorem isGalois_radFieldOverQuad {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) [Normal ℚ E] {t : ℂ} (ht : t ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hζ : zetaN N ∈ E) : IsGalois ↥(quadTransField D t) ↥(radFieldOverQuad hKE t N) :=
  have := normal_radFieldOverQuad hKE ht hN hζ; isGalois_of_normal_of_charZero
instance instFiniteDimensionalRadFieldOverQuad {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) [FiniteDimensional ℚ E] (t : ℂ) (N : ℕ) :
    FiniteDimensional ↥(quadTransField D t) ↥(radFieldOverQuad hKE t N) :=
  finiteDimensional_adjoin_union_radRoot (mem_quadTransField_self D t) N
private def transportRingEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra F₁ ℂ]
    [Algebra F₂ ℂ] {A : IntermediateField F₁ ℂ} {B : IntermediateField F₂ ℂ}
    (hAB : ∀ x, x ∈ A ↔ x ∈ B) (e : ↥A ≃+* ↥A) : ↥B ≃+* ↥B :=
  let iso : ↥B ≃+* ↥A := ⟨⟨fun x ↦ ⟨x.1, (hAB x.1).mpr x.2⟩, fun x ↦ ⟨x.1, (hAB x.1).mp x.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  iso.trans (e.trans iso.symm)
section
variable {D : ℤ} {E : IntermediateField ℚ ℂ} (hKE : imagQuadField D ≤ E)
/-- Canonical embedding `Gal(E / K) →* Gal(E / ℚ)`. -/
def galExtendScalarsToRat : Gal(↥(extendScalars hKE)/↥(imagQuadField D)) →* Gal(↥E/ℚ) where
  toFun c := AlgEquiv.ofRingEquiv (f := transportRingEquiv (fun _ ↦ Iff.rfl) c.toRingEquiv)
    fun q ↦ Subtype.ext (congrArg Subtype.val ((c.restrictScalars ℚ).commutes q))
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
@[simp] theorem coe_galExtendScalarsToRat_apply (c) (x : E) : ((galExtendScalarsToRat hKE c x :
    E) : ℂ) = (c ⟨x.1, (mem_extendScalars hKE).mpr x.2⟩ : ℂ) := (rfl)
/-- Canonical embedding `Gal(E(t^{1/N}) / K(t)) →* Gal(E(t^{1/N}) / ℚ(t))`. -/
def galRadOverQuadToRat (t : ℂ) (N : ℕ) :
    Gal(↥(radFieldOverQuad hKE t N)/↥(quadTransField D t)) →*
      Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)) where
  toFun σ := ratTransAlgEquiv (transportRingEquiv (fun _ ↦ mem_radFieldOverQuad_iff hKE t N)
      σ.toRingEquiv) (adjTransOverRat_le_radFieldOverRat E t N
      (mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t)))
    (congrArg Subtype.val (σ.commutes ⟨t, mem_quadTransField_self D t⟩))
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
@[simp] theorem coe_galRadOverQuadToRat_apply (t : ℂ) (N : ℕ) (σ) (x : radFieldOverRat E t N) :
    (galRadOverQuadToRat hKE t N σ x : ℂ) =
      (σ ⟨x.1, (mem_radFieldOverQuad_iff hKE t N).mpr x.2⟩ : ℂ) := (rfl)
/-- Restriction homomorphism `Gal(E(t^{1/N}) / K(t)) →* Gal(E / K)`. -/
def galRadOverQuadRestrict [Normal ℚ E] (t : ℂ) (N : ℕ) :
    Gal(↥(radFieldOverQuad hKE t N)/↥(quadTransField D t)) →*
      Gal(↥(extendScalars hKE)/↥(imagQuadField D)) where
  toFun σ := AlgEquiv.ofRingEquiv (f := transportRingEquiv (fun _ ↦ Iff.rfl)
    (galRadOverRatRestrict E t N (galRadOverQuadToRat hKE t N σ)).toRingEquiv) fun r ↦
      Subtype.ext <| (coe_galRadOverRatRestrict_apply E t N _ ⟨r.1, hKE r.2⟩).trans <|
        (coe_galRadOverQuadToRat_apply hKE t N σ _).trans
          (congrArg Subtype.val (σ.commutes ⟨r.1, imagQuadField_le_quadTransField D t r.2⟩))
  map_one' := by ext x; change (galRadOverRatRestrict E t N (galRadOverQuadToRat hKE t N 1)
    ⟨x.1, x.2⟩ : ℂ) = _; rw [map_one, map_one]; rfl
  map_mul' σ₁ σ₂ := by ext x; change (galRadOverRatRestrict E t N (galRadOverQuadToRat hKE t N
    (σ₁ * σ₂)) ⟨x.1, x.2⟩ : ℂ) = _; rw [map_mul, map_mul]; rfl
@[simp] theorem coe_galRadOverQuadRestrict_apply [Normal ℚ E] (t : ℂ) (N : ℕ) (σ)
    (x : extendScalars hKE) : ((galRadOverQuadRestrict hKE t N σ x : extendScalars hKE) : ℂ) =
      (σ ⟨x.1, mem_radFieldOverQuad_of_mem hKE t N x.2⟩ : ℂ) :=
  coe_galRadOverRatRestrict_apply E t N _ ⟨x.1, x.2⟩
theorem galExtendScalarsToRat_galRadOverQuadRestrict [Normal ℚ E] (t : ℂ) (N : ℕ)
    (σ : Gal(↥(radFieldOverQuad hKE t N)/↥(quadTransField D t))) :
    galExtendScalarsToRat hKE (galRadOverQuadRestrict hKE t N σ) =
      galRadOverRatRestrict E t N (galRadOverQuadToRat hKE t N σ) := by
  ext x; simp [coe_galExtendScalarsToRat_apply, coe_galRadOverQuadRestrict_apply]
end
private def liftRatAutToQuad {D : ℤ} {E : IntermediateField ℚ ℂ} (hKE : imagQuadField D ≤ E)
    {t : ℂ} {N : ℕ} (τ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t)))
    (hD : (τ ⟨sqrtDiscr D, mem_radFieldOverRat_of_mem (hKE (sqrtDiscr_mem_imagQuadField D))⟩ :
      ℂ) = sqrtDiscr D) : Gal(↥(radFieldOverQuad hKE t N)/↥(quadTransField D t)) :=
  adjoinQAlgEquiv (quadTransField_def D t)
    (transportRingEquiv (fun _ ↦ (mem_radFieldOverQuad_iff hKE t N).symm) τ.toRingEquiv)
    (fun _ hs ↦ by
      rcases hs with rfl | hst
      · exact mem_radFieldOverQuad_of_mem hKE t N (hKE (sqrtDiscr_mem_imagQuadField D))
      · rw [Set.mem_singleton_iff.mp hst]
        exact (radFieldOverQuad hKE t N).algebraMap_mem ⟨t, mem_quadTransField_self D t⟩)
    fun s hs ↦ Subtype.ext <| by
      rcases hs with rfl | hst; · exact hD
      have hst' := Set.mem_singleton_iff.mp hst
      have htm := adjTransOverRat_le_radFieldOverRat E t N
        (mem_adjTransOverRat_of_mem_ratTransField E t (mem_ratTransField_self t))
      change (τ ⟨s, hst'.symm ▸ htm⟩ : ℂ) = s
      rw [show (⟨s, hst'.symm ▸ htm⟩ : ↥(radFieldOverRat E t N)) = ⟨t, htm⟩ from
        Subtype.ext hst', hst']
      exact congrArg Subtype.val (τ.commutes ⟨t, mem_ratTransField_self t⟩)
private theorem coe_liftRatAutToQuad_apply {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) {t : ℂ} {N : ℕ}
    (τ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) (hD) (x : radFieldOverQuad hKE t N) :
    (liftRatAutToQuad hKE τ hD x : ℂ) =
      (τ ⟨x.1, (mem_radFieldOverQuad_iff hKE t N).mp x.2⟩ : ℂ) := rfl
private theorem galRadOverQuadToRat_liftRatAutToQuad {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) {t : ℂ} {N : ℕ}
    (τ : Gal(↥(radFieldOverRat E t N)/↥(ratTransField t))) (hD) :
    galRadOverQuadToRat hKE t N (liftRatAutToQuad hKE τ hD) = τ := by ext x; rfl
private theorem coe_galQuadAut_sqrtDiscr {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) (c : Gal(↥(extendScalars hKE)/↥(imagQuadField D))) :
    (galExtendScalarsToRat hKE c ⟨sqrtDiscr D, hKE (sqrtDiscr_mem_imagQuadField D)⟩ : ℂ) =
      sqrtDiscr D := (coe_galExtendScalarsToRat_apply hKE c _).trans <|
    congrArg Subtype.val (c.commutes ⟨sqrtDiscr D, sqrtDiscr_mem_imagQuadField D⟩)
theorem galRadOverQuadRestrict_surjective {D : ℤ} {E : IntermediateField ℚ ℂ}
    (hKE : imagQuadField D ≤ E) [Normal ℚ E] {t : ℂ} (ht : Transcendental ℚ t)
    {N : ℕ} (hN : N ≠ 0) : Function.Surjective (galRadOverQuadRestrict hKE t N) := fun c ↦
  ⟨liftRatAutToQuad hKE (liftOverRadRoot E ht hN (galExtendScalarsToRat hKE c)) <|
      (coe_liftOverRadRoot_mem ht hN _ ⟨sqrtDiscr D, hKE (sqrtDiscr_mem_imagQuadField D)⟩).trans
        (coe_galQuadAut_sqrtDiscr hKE c), by
    ext x; rw [coe_galRadOverQuadRestrict_apply, coe_liftRatAutToQuad_apply]
    exact (coe_liftOverRadRoot_mem ht hN _ ⟨x.1, x.2⟩).trans
      (coe_galExtendScalarsToRat_apply hKE c ⟨x.1, x.2⟩)⟩
section
variable {D : ℤ} {E : IntermediateField ℚ ℂ} (hKE : imagQuadField D ≤ E) [Normal ℚ E] {t : ℂ}
  (ht : Transcendental ℚ t) {N : ℕ} (hN : N ≠ 0) (hζ : zetaN N ∈ E)
/-- Explicit Kummer coordinate bijection `Gal(E(t^{1/N}) / K(t)) ≃ Gal(E / K) × ZMod N`. -/
def galRadOverQuadCoordEquiv : Gal(↥(radFieldOverQuad hKE t N)/↥(quadTransField D t)) ≃
      Gal(↥(extendScalars hKE)/↥(imagQuadField D)) × ZMod N where
  toFun σ := (galRadOverQuadRestrict hKE t N σ, radZetaPow ht hN (galRadOverQuadToRat hKE t N σ))
  invFun p := liftRatAutToQuad hKE (kummerShiftHom ht hN hζ p.2 *
      liftOverRadRoot E ht hN (galExtendScalarsToRat hKE p.1)) <|
    let s : E := ⟨sqrtDiscr D, hKE (sqrtDiscr_mem_imagQuadField D)⟩
    (algEquiv_mul_eq _ _ ⟨s.1, mem_radFieldOverRat_of_mem s.2⟩ <|
      (coe_liftOverRadRoot_mem ht hN _ s).trans (coe_galQuadAut_sqrtDiscr hKE p.1)).trans
      (coe_kummerShiftHom_mem ht hN hζ p.2 s)
  left_inv σ := AlgEquiv.coe_toAlgHom_injective <| algHom_ext_of_eq_adjoin ↥(quadTransField D t)
    (radFieldOverQuad_def hKE t N) fun x hx ↦ Subtype.ext <| by
      have hx' := (mem_radFieldOverQuad_iff hKE t N).mp (subset_adjoin _ _ hx)
      simpa [coe_liftRatAutToQuad_apply, galExtendScalarsToRat_galRadOverQuadRestrict] using
        (congrArg (fun τ ↦ (τ ⟨x, hx'⟩ : ℂ)) ((galRadOverRatCoordEquiv ht hN
          hζ).symm_apply_apply (galRadOverQuadToRat hKE t N σ))).trans
          (coe_galRadOverQuadToRat_apply hKE t N σ ⟨x, hx'⟩)
  right_inv p := by
    have h := (galRadOverRatCoordEquiv ht hN hζ).right_inv (galExtendScalarsToRat hKE p.1, p.2)
    refine Prod.ext (AlgEquiv.ext fun x ↦ Subtype.ext ?_)
      (by dsimp only; rw [galRadOverQuadToRat_liftRatAutToQuad]; exact congrArg Prod.snd h)
    dsimp only; rw [coe_galRadOverQuadRestrict_apply, coe_liftRatAutToQuad_apply,
      ← coe_galRadOverRatRestrict_apply E t N _ ⟨x.1, (mem_extendScalars hKE).mp x.2⟩]
    exact (congrArg (fun q : Gal(↥E/ℚ) × ZMod N ↦ (q.1 ⟨x.1, _⟩ : ℂ)) h).trans
      (coe_galExtendScalarsToRat_apply hKE p.1 _)
@[simp] theorem galRadOverQuadCoordEquiv_apply (σ) : galRadOverQuadCoordEquiv hKE ht hN hζ σ =
    (galRadOverQuadRestrict hKE t N σ, radZetaPow ht hN (galRadOverQuadToRat hKE t N σ)) := (rfl)
theorem galRadOverQuadCoordEquiv_mul
    (σ₁ σ₂ : Gal(↥(radFieldOverQuad hKE t N)/↥(quadTransField D t))) :
    galRadOverQuadCoordEquiv hKE ht hN hζ (σ₁ * σ₂) =
      ((galRadOverQuadCoordEquiv hKE ht hN hζ σ₁).1 *
        (galRadOverQuadCoordEquiv hKE ht hN hζ σ₂).1,
       (galRadOverQuadCoordEquiv hKE ht hN hζ σ₁).2 + zetaCycChar hN hζ (galExtendScalarsToRat hKE
        (galRadOverQuadCoordEquiv hKE ht hN hζ σ₁).1) *
        (galRadOverQuadCoordEquiv hKE ht hN hζ σ₂).2) := by
  simp [galRadOverQuadCoordEquiv_apply, map_mul, radZetaPow_mul ht hN hζ,
    galExtendScalarsToRat_galRadOverQuadRestrict]
theorem galRadOverQuadCoordEquiv_toRat
    (σ : Gal(↥(radFieldOverQuad hKE t N)/↥(quadTransField D t))) :
    galRadOverRatCoordEquiv ht hN hζ (galRadOverQuadToRat hKE t N σ) =
      (galExtendScalarsToRat hKE (galRadOverQuadCoordEquiv hKE ht hN hζ σ).1,
       (galRadOverQuadCoordEquiv hKE ht hN hζ σ).2) := by
  simp [galRadOverQuadCoordEquiv_apply, galExtendScalarsToRat_galRadOverQuadRestrict]
end
theorem galRadOverQuadCoordEquiv_restrict_mono {D : ℤ} {E₁ E₂ : IntermediateField ℚ ℂ}
    (hKE₁ : imagQuadField D ≤ E₁) (hKE₂ : imagQuadField D ≤ E₂) (hE : E₁ ≤ E₂)
    [Normal ℚ E₁] [Normal ℚ E₂] {t : ℂ} (ht : Transcendental ℚ t)
    {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (hdvd : N ∣ M) (hζ₁ : zetaN N ∈ E₁) (hζ₂ : zetaN M ∈ E₂)
    (σ₂ : Gal(↥(radFieldOverQuad hKE₂ t M)/↥(quadTransField D t)))
    (σ₁ : Gal(↥(radFieldOverQuad hKE₁ t N)/↥(quadTransField D t)))
    (hσ : ∀ x : radFieldOverQuad hKE₁ t N,
      (σ₁ x : ℂ) = (σ₂ ⟨x.1, radFieldOverQuad_mono hKE₁ hKE₂ hE t hN hM hdvd x.2⟩ : ℂ)) :
    (∀ x : extendScalars hKE₁, ((galRadOverQuadCoordEquiv hKE₁ ht hN hζ₁ σ₁).1 x : ℂ) =
        ((galRadOverQuadCoordEquiv hKE₂ ht hM hζ₂ σ₂).1 ⟨x.1, hE x.2⟩ : ℂ)) ∧
      (galRadOverQuadCoordEquiv hKE₁ ht hN hζ₁ σ₁).2 =
        ZMod.castHom hdvd (ZMod N) (galRadOverQuadCoordEquiv hKE₂ ht hM hζ₂ σ₂).2 :=
  ⟨fun x ↦ by
      have h1 := hσ ⟨x.1, mem_radFieldOverQuad_of_mem hKE₁ t N x.2⟩
      simpa [galRadOverQuadCoordEquiv_apply] using h1,
   radZetaPow_mono hE ht hN hM hdvd _ _ fun x ↦
     hσ ⟨x.1, (mem_radFieldOverQuad_iff hKE₁ t N).mpr x.2⟩⟩
private def liftOverRadInfty (E : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ E] {t : ℂ}
    (ht : Transcendental ℚ t) (c : Gal(↥E/ℚ)) :
    Gal(↥(radInftyFieldOverRat E t)/↥(ratTransField t)) :=
  directedISupAlgEquiv (fun P : DivPoset ↦ radFieldOverRat E t P.val) (radFieldSeq_mono E t)
    (fun N ↦ liftOverRadRoot E ht (PNat.ne_zero N.val) c) fun _ _ hNM x ↦
      coe_liftOverRadRoot_mono le_rfl ht _ _ (DivPoset.le_iff.mp hNM) c c (fun _ ↦ rfl) x
section
variable (E : IntermediateField ℚ ℂ) [Normal ℚ E] (t : ℂ)
/-- Restriction homomorphism `Gal(E(t^{1/∞}) / ℚ(t)) →* Gal(E / ℚ)`. -/
def galRadInftyRestrict : Gal(↥(radInftyFieldOverRat E t)/↥(ratTransField t)) →* Gal(↥E/ℚ) :=
  restrictNormalToBase E (radInftyFieldOverRat E t) fun _ hx ↦
    adjTransOverRat_le_radInftyFieldOverRat E t (mem_adjTransOverRat_of_mem t hx)
@[simp] theorem coe_galRadInftyRestrict_apply
    (σ : Gal(↥(radInftyFieldOverRat E t)/↥(ratTransField t))) (x : E) :
    ((galRadInftyRestrict E t σ x : E) : ℂ) = (σ ⟨x.1, adjTransOverRat_le_radInftyFieldOverRat
      E t (mem_adjTransOverRat_of_mem t x.2)⟩ : ℂ) :=
  coe_restrictNormalToBase_apply E (radInftyFieldOverRat E t) _ σ x
theorem ker_galRadInftyRestrict : (galRadInftyRestrict E t).ker = (IntermediateField.restrict
    (adjTransOverRat_le_radInftyFieldOverRat E t)).fixingSubgroup := by
  ext σ; rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro hσ x hx; exact Subtype.ext <| algEquiv_fix_adjTrans_of_fix_base _ σ (fun y ↦
      (coe_galRadInftyRestrict_apply E t σ y).symm.trans
        (congrArg (fun f : Gal(↥E/ℚ) ↦ (f y : ℂ)) hσ)) ((mem_restrict _ _).mp hx)
  · intro hσ; ext x; rw [coe_galRadInftyRestrict_apply]; exact congrArg Subtype.val
      (hσ _ ((mem_restrict _ _).mpr (mem_adjTransOverRat_of_mem t x.2)))
instance instNormalFixingSubgroupAdjTrans : ((IntermediateField.restrict
    (adjTransOverRat_le_radInftyFieldOverRat E t)).fixingSubgroup).Normal :=
  ker_galRadInftyRestrict E t ▸ MonoidHom.normal_ker _
end
/-- Quotient isomorphism `Gal(E(t^{1/∞}) / ℚ(t)) ⧸ Gal(E(t^{1/∞}) / E(t)) ≃* Gal(E / ℚ)`. -/
def galRadInftyQuotientEquivOfNormal (E : IntermediateField ℚ ℂ) [Normal ℚ E] {t : ℂ}
    (ht : Transcendental ℚ t) : Gal(↥(radInftyFieldOverRat E t)/↥(ratTransField t)) ⧸
      (IntermediateField.restrict
        (adjTransOverRat_le_radInftyFieldOverRat E t)).fixingSubgroup ≃* Gal(↥E/ℚ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_galRadInftyRestrict E t).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (galRadInftyRestrict E t)
      (liftOverRadInfty E ht) fun c ↦ by
        ext x; rw [coe_galRadInftyRestrict_apply]
        exact (directedISupAlgEquiv_apply_of_mem (fun P : DivPoset ↦ radFieldOverRat E t P.val)
          _ _ _ (i := (⊥ : DivPoset)) (mem_radFieldOverRat_of_mem x.2)).trans
          (coe_liftOverRadRoot_mem ht (PNat.ne_zero _) c x))
@[simp] theorem galRadInftyQuotientEquivOfNormal_mk (E : IntermediateField ℚ ℂ) [Normal ℚ E]
    {t : ℂ} (ht : Transcendental ℚ t)
    (σ : Gal(↥(radInftyFieldOverRat E t)/↥(ratTransField t))) :
    galRadInftyQuotientEquivOfNormal E ht (QuotientGroup.mk σ) = galRadInftyRestrict E t σ := (rfl)
section
variable (E : DivPoset → IntermediateField ℚ ℂ) [∀ N, Normal ℚ (E N)] {t : ℂ}
  (ht : Transcendental ℚ t)
/-- Quotient isomorphism `Gal((⨆ N, E N)(t^{1/∞}) / ℚ(t)) ⧸ fixing ≃* Gal(⨆ N, E N / ℚ)`. -/
def galRadInftyQuotientEquiv : Gal(↥(radInftyFieldOverRat (⨆ N, E N) t)/↥(ratTransField t)) ⧸
    (IntermediateField.restrict
      (adjTransOverRat_le_radInftyFieldOverRat (⨆ N, E N) t)).fixingSubgroup ≃*
    Gal(↥(⨆ N, E N : IntermediateField ℚ ℂ)/ℚ) := galRadInftyQuotientEquivOfNormal (⨆ N, E N) ht
@[simp] theorem galRadInftyQuotientEquiv_mk
    (σ : Gal(↥(radInftyFieldOverRat (⨆ N, E N) t)/↥(ratTransField t))) :
    galRadInftyQuotientEquiv E ht (QuotientGroup.mk σ) =
      galRadInftyRestrict (⨆ N, E N) t σ := (rfl)
theorem coe_galRadInftyQuotientEquiv_mk_apply
    (σ : Gal(↥(radInftyFieldOverRat (⨆ N, E N) t)/↥(ratTransField t)))
    (x : (⨆ N, E N : IntermediateField ℚ ℂ)) : ((galRadInftyQuotientEquiv E ht
      (QuotientGroup.mk σ) x : (⨆ N, E N : IntermediateField ℚ ℂ)) : ℂ) = (σ ⟨x.1,
      adjTransOverRat_le_radInftyFieldOverRat (⨆ N, E N) t (mem_adjTransOverRat_of_mem t x.2)⟩ :
      ℂ) := by rw [galRadInftyQuotientEquiv_mk, coe_galRadInftyRestrict_apply]
end
end QuadAndInftyGalois
end Papers.arxiv_2505_09163
