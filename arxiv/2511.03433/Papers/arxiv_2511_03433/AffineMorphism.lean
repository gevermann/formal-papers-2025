module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvid Siqveland, "Categorical construction
   of Schemes", arXiv:2511.03433, https://arxiv.org/abs/2511.03433v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheaf
public import Papers.arxiv_2511_03433.GlobalFractionPresheaf
public import Papers.arxiv_2511_03433.PresheafSheafification
public import Papers.arxiv_2511_03433.RegularFunctionsSheaf
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Pushforward Sheaves and Affine Spectrum Morphisms

This module formalizes the pushforward sheaf construction and the functorial action of ring
homomorphisms on affine spectra from Section 3 of Arvid Siqveland, *Categorical construction
of Schemes* (`arXiv:2511.03433v1`), on canonical `Mathlib` carriers.

First, for any continuous map $f : X \to Y$, we define the direct-image sheaf `pushforwardSheaf`
(denoted $f^* \mathcal{F}_X(U) = \mathcal{F}_X(f^{-1}(U))$ in the source text and $f_*$ in
standard notation). Next, we bundle `(PrimeSpectrum.Top A, regularFunctionsSheaf A)` into the
`SheafedSpace` `categoricalSpecObj A` and prove its canonical isomorphism
`categoricalSpecObjIsoSpec A : categoricalSpecObj A ≅ Spec.sheafedSpaceObj (CommRingCat.of A)`.

We then verify continuity of $f = \mathrm{Spec}(\phi) : \mathrm{Spec}\,B \to \mathrm{Spec}\,A$,
establish the exact preimage formula for Zariski closed sets (with a counterexample showing
$f^{-1}(V(\mathfrak{a})) \neq V(\phi^{-1}(\mathfrak{a}))$), prove that the reversed sheaf
arrow $f_* \mathcal{O}_{\mathrm{Spec}\,B} \to \mathcal{O}_{\mathrm{Spec}\,A}$ fails for the
inclusion $\mathbb{R} \hookrightarrow \mathbb{C}$, and construct the contravariant sheaf
comorphism $\phi^\sharp : \mathcal{O}_{\mathrm{Spec}\,A} \to f_* \mathcal{O}_{\mathrm{Spec}\,B}$
via `globalFractionComap` and `associatedSheafLift`. Finally, we assemble `categoricalSpecMap φ`,
prove functoriality (`categoricalSpecFunctor ≅ Spec.toSheafedSpace`), and deduce that the induced
stalk maps are local ring homomorphisms.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03433.pushforwardSheaf` and
  `Papers.arxiv_2511_03433.isSheaf_pushforward`: direct-image sheaf
  $U \mapsto \mathcal{F}(f^{-1}(U))$ and preservation of the sheaf property.
* `Papers.arxiv_2511_03433.categoricalSpecObj` and
  `Papers.arxiv_2511_03433.categoricalSpecObjIsoSpec`: affine ringed space using
  `regularFunctionsSheaf` and its canonical isomorphism with `Spec.sheafedSpaceObj`.
* `Papers.arxiv_2511_03433.specComapTop`,
  `Papers.arxiv_2511_03433.specComap_continuous`,
  `Papers.arxiv_2511_03433.specComap_preimage_zeroLocus`, and
  `Papers.arxiv_2511_03433.specComap_preimage_zeroLocus_ne_comap`: continuous map
  $\mathrm{Spec}(\phi)$, Zariski closed preimage formula, and counterexample to
  $V(\phi^{-1}(\mathfrak{a}))$.
* `Papers.arxiv_2511_03433.not_exists_reversed_sheaf_hom_real_to_complex`: counterexample
  for the reversed sheaf arrow direction on $\mathbb{R} \hookrightarrow \mathbb{C}$.
* `Papers.arxiv_2511_03433.ambientProductComapRingHom`,
  `Papers.arxiv_2511_03433.globalFractionComap`, and
  `Papers.arxiv_2511_03433.regularFunctionsComap`: construction of the sheaf comorphism
  $\phi^\sharp : \mathcal{O}_{\mathrm{Spec}\,A} \to f_* \mathcal{O}_{\mathrm{Spec}\,B}$.
* `Papers.arxiv_2511_03433.categoricalSpecMap`,
  `Papers.arxiv_2511_03433.categoricalSpecFunctor`,
  `Papers.arxiv_2511_03433.categoricalSpecFunctorIsoSpec`, and
  `Papers.arxiv_2511_03433.isLocalHom_categoricalSpecMap_stalkMap`: functoriality and
  stalk locality of `categoricalSpecMap`.

## Source correspondence

* `S250.tex` (`arXiv:2511.03433v1`), Section 3, lines 133–140:
  pushforward sheaf (written $f^*$ in the paper and $f_*$ in standard notation) and Lemma 4.

## Formalization Notes

* In `S250.tex` (`arXiv:2511.03433v1`, Section 3, lines
  135–140), two mathematical discrepancies occur in Lemma 4 and its proof:
  1. Line 138 writes $f^{-1}(V(\mathfrak{a})) = V(\phi^{-1}(\mathfrak{a}))$ instead of the
     extended ideal $V(\phi(\mathfrak{a}) B)$ (`specComap_preimage_zeroLocus`). For the
     endomorphism $\phi : \mathbb{Q}[X] \to \mathbb{Q}[X]$, $X \mapsto X^2$, and
     $\mathfrak{a} = \ker(\mathrm{ev}_1)$, the prime $\ker(\mathrm{ev}_{-1})$ lies in
     $f^{-1}(V(\mathfrak{a})) \setminus V(\phi^{-1}(\mathfrak{a}))$
     (`specComap_preimage_zeroLocus_ne_comap`).
  2. Lines 135–140 state the induced sheaf morphism in the reversed direction
     $\phi^* : f_* \mathcal{O}_{\mathrm{Spec}\,B} \to \mathcal{O}_{\mathrm{Spec}\,A}$ instead
     of the contravariant comorphism
     $\phi^\sharp : \mathcal{O}_{\mathrm{Spec}\,A} \to f_* \mathcal{O}_{\mathrm{Spec}\,B}$.
     For $\phi : \mathbb{R} \hookrightarrow \mathbb{C}$, no morphism
     $f_* \mathcal{O}_{\mathrm{Spec}\,\mathbb{C}} \to \mathcal{O}_{\mathrm{Spec}\,\mathbb{R}}$
     exists (`not_exists_reversed_sheaf_hom_real_to_complex`), whereas the repaired construction
     `regularFunctionsComap` produces the canonical comorphism matching `Spec.sheafedSpaceMap`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03433

open CategoryTheory Opposite TopologicalSpace TopologicalSpace.Opens AlgebraicGeometry

universe w v u

/-! ### Pushforward sheaf -/

/-- Direct-image (pushforward) sheaf `U ↦ ℱ(f⁻¹(U))` along a continuous map `f : X ⟶ Y`. -/
@[expose]
def pushforwardSheaf {C : Type u} [Category.{v} C] {X Y : TopCat.{w}} (f : X ⟶ Y)
    (ℱ : TopCat.Sheaf C X) : TopCat.Sheaf C Y :=
  (TopCat.Sheaf.pushforward C f).obj ℱ

theorem pushforwardSheaf_def {C : Type u} [Category.{v} C] {X Y : TopCat.{w}} (f : X ⟶ Y)
    (ℱ : TopCat.Sheaf C X) :
    pushforwardSheaf f ℱ = (TopCat.Sheaf.pushforward C f).obj ℱ :=
  rfl

@[simp]
theorem pushforwardSheaf_presheaf {C : Type u} [Category.{v} C] {X Y : TopCat.{w}} (f : X ⟶ Y)
    (ℱ : TopCat.Sheaf C X) :
    (pushforwardSheaf f ℱ).presheaf = f _* ℱ.presheaf :=
  rfl

theorem pushforwardSheaf_obj {C : Type u} [Category.{v} C] {X Y : TopCat.{w}} (f : X ⟶ Y)
    (ℱ : TopCat.Sheaf C X) (U : Opens Y) :
    (pushforwardSheaf f ℱ).presheaf.obj (op U) =
      ℱ.presheaf.obj (op ((Opens.map f).obj U)) :=
  rfl

/-- The pushforward presheaf `f _* ℱ.presheaf` of a sheaf `ℱ` along a continuous map `f` is a
sheaf. -/
theorem isSheaf_pushforward {C : Type u} [Category.{v} C] {X Y : TopCat.{w}} (f : X ⟶ Y)
    (ℱ : TopCat.Sheaf C X) :
    (f _* ℱ.presheaf).IsSheaf :=
  TopCat.Sheaf.pushforward_sheaf_of_sheaf f ℱ.property

/-! ### Categorical affine ringed space and comparison with `Spec` -/

/-- The affine spectrum `PrimeSpectrum.Top A` equipped with the sheaf of regular functions
`regularFunctionsSheaf A`, packaged as a `SheafedSpace CommRingCat.{u}`. -/
@[expose]
def categoricalSpecObj (A : Type u) [CommRing A] : SheafedSpace CommRingCat.{u} where
  carrier := PrimeSpectrum.Top A
  presheaf := (regularFunctionsSheaf A).presheaf
  IsSheaf := (regularFunctionsSheaf A).property

theorem categoricalSpecObj_carrier (A : Type u) [CommRing A] :
    (categoricalSpecObj A : TopCat.{u}) = PrimeSpectrum.Top A :=
  rfl

@[simp]
theorem categoricalSpecObj_presheaf (A : Type u) [CommRing A] :
    (categoricalSpecObj A).presheaf = (regularFunctionsSheaf A).presheaf :=
  rfl

theorem categoricalSpecObj_sheaf (A : Type u) [CommRing A] :
    (categoricalSpecObj A).sheaf = regularFunctionsSheaf A :=
  rfl

/-- Canonical isomorphism of sheafed spaces between `categoricalSpecObj A` and
`AlgebraicGeometry.Spec.sheafedSpaceObj (CommRingCat.of A)`. -/
@[expose]
def categoricalSpecObjIsoSpec (A : Type u) [CommRing A] :
    categoricalSpecObj A ≅ Spec.sheafedSpaceObj (CommRingCat.of A) where
  hom :=
    { hom :=
        { base := 𝟙 (PrimeSpectrum.Top A)
          c := (regularFunctionsSheafIsoStructureSheaf A).inv.1 } }
  inv :=
    { hom :=
        { base := 𝟙 (PrimeSpectrum.Top A)
          c := (regularFunctionsSheafIsoStructureSheaf A).hom.1 } }
  hom_inv_id := by
    refine SheafedSpace.ext _ _ ?_ ?_
    · rfl
    · apply TopCat.Presheaf.ext
      intro U
      have happ := NatTrans.congr_app
        (congr_arg (fun f ↦ f.1) (regularFunctionsSheafIsoStructureSheaf A).hom_inv_id) (op U)
      erw [TopCat.Presheaf.comp_app, SheafedSpace.comp_hom_c_app, Functor.whiskerRight_app,
        eqToHom_app, eqToHom_map, eqToHom_refl, Category.comp_id, SheafedSpace.id_hom_c_app]
      exact happ
  inv_hom_id := by
    refine SheafedSpace.ext _ _ ?_ ?_
    · rfl
    · apply TopCat.Presheaf.ext
      intro U
      let V : Opens (PrimeSpectrum.Top A) := U
      have happ := NatTrans.congr_app
        (congr_arg (fun f ↦ f.1) (regularFunctionsSheafIsoStructureSheaf A).inv_hom_id) (op V)
      erw [TopCat.Presheaf.comp_app, SheafedSpace.comp_hom_c_app, Functor.whiskerRight_app,
        eqToHom_app, eqToHom_map, eqToHom_refl, Category.comp_id]
      exact happ

@[simp]
theorem categoricalSpecObjIsoSpec_hom_hom_base (A : Type u) [CommRing A] :
    (categoricalSpecObjIsoSpec A).hom.hom.base = 𝟙 (PrimeSpectrum.Top A) :=
  rfl

@[simp]
theorem categoricalSpecObjIsoSpec_inv_hom_base (A : Type u) [CommRing A] :
    (categoricalSpecObjIsoSpec A).inv.hom.base = 𝟙 (PrimeSpectrum.Top A) :=
  rfl

theorem categoricalSpecObjIsoSpec_hom_hom_c (A : Type u) [CommRing A] :
    (categoricalSpecObjIsoSpec A).hom.hom.c =
      (regularFunctionsSheafIsoStructureSheaf A).inv.1 :=
  rfl

theorem categoricalSpecObjIsoSpec_inv_hom_c (A : Type u) [CommRing A] :
    (categoricalSpecObjIsoSpec A).inv.hom.c =
      (regularFunctionsSheafIsoStructureSheaf A).hom.1 :=
  rfl

@[simp]
theorem categoricalSpecObjIsoSpec_hom_hom_c_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (categoricalSpecObjIsoSpec A).hom.hom.c.app (op U) =
      (regularFunctionsSheafIsoStructureSheaf A).inv.1.app (op U) :=
  rfl

@[simp]
theorem categoricalSpecObjIsoSpec_inv_hom_c_app (A : Type u) [CommRing A]
    (U : Opens (PrimeSpectrum.Top A)) :
    (categoricalSpecObjIsoSpec A).inv.hom.c.app (op U) =
      (regularFunctionsSheafIsoStructureSheaf A).hom.1.app (op U) :=
  rfl

/-! ### Continuous spectrum map and closed preimages -/

/-- Continuous map `Spec B ⟶ Spec A` induced by a commutative ring homomorphism `φ : A →+* B`,
sending `𝔮 ↦ φ⁻¹(𝔮)`. -/
@[expose]
def specComapTop {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    PrimeSpectrum.Top B ⟶ PrimeSpectrum.Top A :=
  Spec.topMap (CommRingCat.ofHom φ)

@[simp]
theorem specComapTop_apply {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (𝔮 : PrimeSpectrum.Top B) :
    specComapTop φ 𝔮 = PrimeSpectrum.comap φ 𝔮 :=
  rfl

/-- Continuity of `PrimeSpectrum.comap φ : PrimeSpectrum B → PrimeSpectrum A`. -/
theorem specComap_continuous {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    Continuous (PrimeSpectrum.comap φ) :=
  PrimeSpectrum.continuous_comap φ

/-- Preimage of a Zariski closed subset `V(𝔞)` under `PrimeSpectrum.comap φ` is the closed subset
`V(φ(𝔞) B)` cut out by the extended ideal `Ideal.map φ 𝔞`. -/
theorem specComap_preimage_zeroLocus {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (𝔞 : Ideal A) :
    (PrimeSpectrum.comap φ) ⁻¹' PrimeSpectrum.zeroLocus (𝔞 : Set A) =
      PrimeSpectrum.zeroLocus ((Ideal.map φ 𝔞 : Ideal B) : Set B) := by
  rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span]
  rfl

/-- Counterexample showing that for a ring homomorphism `φ : A →+* B` and ideal `𝔞 ⊆ A`,
`(PrimeSpectrum.comap φ) ⁻¹' V(𝔞)` need not equal `V(φ⁻¹(𝔞))` (`S250.tex:138`): for
`φ : ℚ[X] →+* ℚ[X]` sending `X ↦ X ^ 2` and `𝔞 = ker(ev₁)`, the prime ideal `𝔮 = ker(ev₋₁)`
lies in `(PrimeSpectrum.comap φ) ⁻¹' V(𝔞)` but not in `V(φ⁻¹(𝔞))`. -/
theorem specComap_preimage_zeroLocus_ne_comap :
    let φ : Polynomial ℚ →+* Polynomial ℚ := (Polynomial.aeval (Polynomial.X ^ 2)).toRingHom
    let 𝔞 : Ideal (Polynomial ℚ) := RingHom.ker (Polynomial.evalRingHom (1 : ℚ))
    (PrimeSpectrum.comap φ) ⁻¹' PrimeSpectrum.zeroLocus (𝔞 : Set (Polynomial ℚ)) ≠
      PrimeSpectrum.zeroLocus ((Ideal.comap φ 𝔞 : Ideal (Polynomial ℚ)) : Set (Polynomial ℚ)) := by
  intro φ 𝔞 hEq
  let evNeg : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (-1 : ℚ)
  let 𝔮 : PrimeSpectrum (Polynomial ℚ) := ⟨RingHom.ker evNeg, RingHom.ker_isPrime evNeg⟩
  have hmemL :
      𝔮 ∈ (PrimeSpectrum.comap φ) ⁻¹' PrimeSpectrum.zeroLocus (𝔞 : Set (Polynomial ℚ)) := by
    intro a ha
    have hcomp : evNeg.comp φ = Polynomial.evalRingHom (1 : ℚ) := by
      apply Polynomial.ringHom_ext
      · intro q
        simp [evNeg, φ]
      · simp [evNeg, φ]
    have ha0 : Polynomial.evalRingHom (1 : ℚ) a = 0 := ha
    change (evNeg.comp φ) a = 0
    rw [hcomp]
    exact ha0
  have hmemR :
      𝔮 ∈ PrimeSpectrum.zeroLocus
        ((Ideal.comap φ 𝔞 : Ideal (Polynomial ℚ)) : Set (Polynomial ℚ)) :=
    hEq ▸ hmemL
  have hXsub : Polynomial.X - 1 ∈ Ideal.comap φ 𝔞 := by
    change Polynomial.eval (1 : ℚ)
      (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) (Polynomial.X - 1)) = 0
    simp [Polynomial.aeval_def]
  have hcontra : evNeg (Polynomial.X - 1) = 0 := hmemR hXsub
  have hval : evNeg (Polynomial.X - 1) = -2 := by
    change Polynomial.eval (-1 : ℚ) (Polynomial.X - 1) = -2
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  norm_num [hcontra] at hval

/-! ### Counterexample to the reversed sheaf arrow on `ℝ ↪ ℂ` -/

/-- Counterexample showing that a ring homomorphism `φ : A →+* B` does not in general induce a
sheaf morphism `f_* 𝒪_{Spec B} ⟶ 𝒪_{Spec A}` in the reversed direction: for the inclusion
`ℝ ↪ ℂ`, any global section map `ℂ →+* ℝ` is impossible because `-1` is not a square in `ℝ`. -/
theorem not_exists_reversed_sheaf_hom_real_to_complex :
    let f : PrimeSpectrum.Top ℂ ⟶ PrimeSpectrum.Top ℝ := specComapTop Complex.ofRealHom
    IsEmpty (pushforwardSheaf f (regularFunctionsSheaf ℂ) ⟶ regularFunctionsSheaf ℝ) := by
  intro f
  refine ⟨fun α ↦ ?_⟩
  let g : CommRingCat.of ℂ ⟶ CommRingCat.of ℝ :=
    (regularFunctionsTopIso ℂ).inv ≫ α.1.app (op ⊤) ≫ (regularFunctionsTopIso ℝ).hom
  have hsq : (g.hom Complex.I) ^ 2 = -1 := by
    calc
      (g.hom Complex.I) ^ 2 = g.hom (Complex.I ^ 2) := (map_pow g.hom Complex.I 2).symm
      _ = g.hom (-1) := by rw [Complex.I_sq]
      _ = -1 := map_neg (g.hom) 1 |>.trans (by rw [map_one])
  have hnonneg : 0 ≤ (g.hom Complex.I) ^ 2 := sq_nonneg (g.hom Complex.I)
  rw [hsq] at hnonneg
  norm_num at hnonneg

/-! ### Construction of the sheaf comorphism `φ♯ : 𝒪_{Spec A} ⟶ f_* 𝒪_{Spec B}` -/

/-- Ring homomorphism between ambient localization products
`∏_{𝔭 ∈ U} A_𝔭 →+* ∏_{𝔮 ∈ f⁻¹(U)} B_𝔮` induced by `φ : A →+* B`. -/
def ambientProductComapRingHom {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (U : Opens (PrimeSpectrum.Top A)) :
    ambientProductRing A U →+*
      ambientProductRing B ((Opens.map (specComapTop φ)).obj U) where
  toFun s 𝔮 :=
    Localization.localRingHom (𝔮.1.comap φ).asIdeal 𝔮.1.asIdeal φ rfl
      (s ⟨𝔮.1.comap φ, 𝔮.2⟩)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

@[simp]
theorem ambientProductComapRingHom_apply {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (U : Opens (PrimeSpectrum.Top A)) (s : ambientProductRing A U)
    (𝔮 : (Opens.map (specComapTop φ)).obj U) :
    ambientProductComapRingHom φ U s 𝔮 =
      Localization.localRingHom (𝔮.1.comap φ).asIdeal 𝔮.1.asIdeal φ rfl
        (s ⟨𝔮.1.comap φ, 𝔮.2⟩) := by
  rfl

/-- Compatibility of `ambientProductComapRingHom` with the diagonal localization maps `ρ`. -/
@[simp]
theorem ambientProductComapRingHom_diag {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    ambientProductComapRingHom φ U (diagLocalizationMap A U a) =
      diagLocalizationMap B ((Opens.map (specComapTop φ)).obj U) (φ a) := by
  funext 𝔮
  rw [ambientProductComapRingHom_apply, diagLocalizationMap_apply, diagLocalizationMap_apply]
  exact Localization.localRingHom_to_map (𝔮.1.comap φ).asIdeal 𝔮.1.asIdeal φ rfl a

/-- `ambientProductComapRingHom` sends elements of the global fraction subring `O_{Spec A}(U)`
into `O_{Spec B}(f⁻¹(U))`. -/
theorem ambientProductComapRingHom_mem_globalFractionSubring {A B : Type u} [CommRing A]
    [CommRing B] (φ : A →+* B) (U : Opens (PrimeSpectrum.Top A)) {s : ambientProductRing A U}
    (hs : s ∈ globalFractionSubring A U) :
    ambientProductComapRingHom φ U s ∈
      globalFractionSubring B ((Opens.map (specComapTop φ)).obj U) := by
  obtain ⟨a, f, hf, hfs⟩ := (mem_globalFractionSubring_iff A U s).mp hs
  refine (mem_globalFractionSubring_iff B ((Opens.map (specComapTop φ)).obj U) _).mpr
    ⟨φ a, φ f, ?_, ?_⟩
  · have hunit := hf.map (ambientProductComapRingHom φ U)
    rwa [ambientProductComapRingHom_diag] at hunit
  · have heq := congr_arg (ambientProductComapRingHom φ U) hfs
    simpa [map_mul, ambientProductComapRingHom_diag] using heq

/-- Canonical presheaf morphism `O_{Spec A} ⟶ f_* O_{Spec B}` between global fraction presheaves
induced by a ring homomorphism `φ : A →+* B`. -/
def globalFractionComap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    globalFractionPresheaf A ⟶ (specComapTop φ) _* (globalFractionPresheaf B) where
  app U :=
    CommRingCat.ofHom
      (RingHom.codRestrict
        ((ambientProductComapRingHom φ (unop U)).comp (globalFractionSubring A (unop U)).subtype)
        (globalFractionSubring B ((Opens.map (specComapTop φ)).obj (unop U)))
        (fun s ↦ ambientProductComapRingHom_mem_globalFractionSubring φ (unop U) s.2))
  naturality _ _ _ := by
    ext s
    rfl

theorem globalFractionComap_app_diag {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    (globalFractionComap φ).app (op U) (diagToGlobalFraction A U a) =
      diagToGlobalFraction B ((Opens.map (specComapTop φ)).obj U) (φ a) := by
  apply Subtype.ext
  change ambientProductComapRingHom φ U (diagLocalizationMap A U a) =
    diagLocalizationMap B ((Opens.map (specComapTop φ)).obj U) (φ a)
  exact ambientProductComapRingHom_diag φ U a

/-- Canonical sheaf comorphism `φ♯ : 𝒪_{Spec A} ⟶ f_* 𝒪_{Spec B}` induced by `φ : A →+* B`,
constructed from `globalFractionComap` via the universal property of sheafification. -/
def regularFunctionsComap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    regularFunctionsSheaf A ⟶ pushforwardSheaf (specComapTop φ) (regularFunctionsSheaf B) :=
  associatedSheafLift (globalFractionPresheaf A)
    (globalFractionComap φ ≫
      (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map (toRegularFunctions B))

theorem regularFunctionsComap_def {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    regularFunctionsComap φ =
      associatedSheafLift (globalFractionPresheaf A)
        (globalFractionComap φ ≫
          (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
            (toRegularFunctions B)) := by
  rfl

@[reassoc (attr := simp)]
theorem toRegularFunctions_comp_regularFunctionsComap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    toRegularFunctions A ≫ (regularFunctionsComap φ).1 =
      globalFractionComap φ ≫
        (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
          (toRegularFunctions B) := by
  rw [regularFunctionsComap_def]
  exact toAssociatedSheaf_comp_associatedSheafLift (globalFractionPresheaf A)
    (G := pushforwardSheaf (specComapTop φ) (regularFunctionsSheaf B))
    (globalFractionComap φ ≫
      (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map (toRegularFunctions B))

private theorem globalFractionComap_comp_structureSheaf {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    globalFractionComap φ ≫
        (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
          (globalFractionToStructurePresheaf B) =
      globalFractionToStructurePresheaf A ≫
        (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c := by
  ext U s
  obtain ⟨a, f, hf, hfs⟩ := (mem_globalFractionSubring_iff A U s.1).mp s.2
  have hu : U ≤ PrimeSpectrum.basicOpen f :=
    (isUnit_diagLocalizationMap_iff_le_basicOpen A U f).mp hf
  have hv : (Opens.map (specComapTop φ)).obj U ≤ PrimeSpectrum.basicOpen (φ f) :=
    fun _ h𝔮 ↦ hu h𝔮
  let s' : globalFractionSubring B ((Opens.map (specComapTop φ)).obj U) :=
    (globalFractionComap φ).app (op U) s
  have hs' : s'.1 = ambientProductComapRingHom φ U s.1 := rfl
  have hfs' :
      diagLocalizationMap B ((Opens.map (specComapTop φ)).obj U) (φ f) * s'.1 =
        diagLocalizationMap B ((Opens.map (specComapTop φ)).obj U) (φ a) := by
    have heq := congr_arg (ambientProductComapRingHom φ U) hfs
    simpa [hs', map_mul, ambientProductComapRingHom_diag] using heq
  have hL :
      (globalFractionToStructurePresheaf B).app
          (op ((Opens.map (specComapTop φ)).obj U)) s' =
        StructureSheaf.const (φ a) (φ f) ((Opens.map (specComapTop φ)).obj U) hv :=
    globalFractionToStructurePresheaf_app_eq_const B
      ((Opens.map (specComapTop φ)).obj U) s' hv hfs'
  have hR :
      (globalFractionToStructurePresheaf A).app (op U) s =
        StructureSheaf.const a f U hu :=
    globalFractionToStructurePresheaf_app_eq_const A U s hu hfs
  change (globalFractionToStructurePresheaf B).app
      (op ((Opens.map (specComapTop φ)).obj U)) s' =
    (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c.app (op U)
      ((globalFractionToStructurePresheaf A).app (op U) s)
  rw [hL, hR, Spec.sheafedSpaceMap_hom_c_app]
  exact (StructureSheaf.comap_const φ U ((Opens.map (specComapTop φ)).obj U)
    (fun _ ↦ id) a f hu).symm

/-- Compatibility of `regularFunctionsComap φ` with the canonical comparison morphism
`regularFunctionsToStructureSheaf` and `Spec.sheafedSpaceMap`. -/
theorem regularFunctionsComap_comp_structureSheaf {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) :
    (regularFunctionsComap φ).1 ≫
        (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
          (regularFunctionsToStructureSheaf B).1 =
      (regularFunctionsToStructureSheaf A).1 ≫
        (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c := by
  let G : TopCat.Sheaf CommRingCat.{u} (PrimeSpectrum.Top A) :=
    pushforwardSheaf (specComapTop φ) (Spec.structureSheaf B)
  let lhs : regularFunctionsSheaf A ⟶ G :=
    ⟨(regularFunctionsComap φ).1 ≫
      (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
        (regularFunctionsToStructureSheaf B).1⟩
  let rhs : regularFunctionsSheaf A ⟶ G :=
    ⟨(regularFunctionsToStructureSheaf A).1 ≫
      (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c⟩
  have hpre : toRegularFunctions A ≫ lhs.1 = toRegularFunctions A ≫ rhs.1 := by
    have hL :
        toRegularFunctions A ≫ lhs.1 =
          globalFractionComap φ ≫
            (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
              (globalFractionToStructurePresheaf B) := by
      have h1 := congr_arg
        (· ≫ (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
          (regularFunctionsToStructureSheaf B).1)
        (toRegularFunctions_comp_regularFunctionsComap φ)
      rw [Category.assoc, ← Functor.map_comp,
        toRegularFunctions_comp_regularFunctionsToStructureSheaf] at h1
      exact (Category.assoc _ _ _).symm.trans h1
    have hR :
        toRegularFunctions A ≫ rhs.1 =
          globalFractionToStructurePresheaf A ≫
            (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c := by
      have h1 := congr_arg (· ≫ (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c)
        (toRegularFunctions_comp_regularFunctionsToStructureSheaf A)
      exact (Category.assoc _ _ _).symm.trans h1
    exact hL.trans ((globalFractionComap_comp_structureSheaf φ).trans hR.symm)
  have h1 := associatedSheafLift_unique (globalFractionPresheaf A) (G := G)
    (toRegularFunctions A ≫ lhs.1) lhs rfl
  have h2 := associatedSheafLift_unique (globalFractionPresheaf A) (G := G)
    (toRegularFunctions A ≫ lhs.1) rhs hpre.symm
  exact congr_arg (fun f ↦ f.1) (h1.trans h2.symm)

/-! ### Affine scheme morphism `categoricalSpecMap`, functoriality, and stalk locality -/

/-- Morphism `categoricalSpecObj B ⟶ categoricalSpecObj A` in `SheafedSpace CommRingCat.{u}`
induced by a ring homomorphism `φ : A →+* B`. -/
@[expose]
def categoricalSpecMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    categoricalSpecObj B ⟶ categoricalSpecObj A where
  hom :=
    { base := specComapTop φ
      c := (regularFunctionsComap φ).1 }

@[simp]
theorem categoricalSpecMap_hom_base {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    (categoricalSpecMap φ).hom.base = specComapTop φ :=
  rfl

theorem categoricalSpecMap_hom_c {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    (categoricalSpecMap φ).hom.c = (regularFunctionsComap φ).1 :=
  rfl

/-- Naturality of `categoricalSpecObjIsoSpec` relating `categoricalSpecMap φ` to
`AlgebraicGeometry.Spec.sheafedSpaceMap`. -/
theorem categoricalSpecMap_naturality {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    categoricalSpecMap φ ≫ (categoricalSpecObjIsoSpec A).hom =
      (categoricalSpecObjIsoSpec B).hom ≫ Spec.sheafedSpaceMap (CommRingCat.ofHom φ) := by
  have hnat_c :
      (regularFunctionsSheafIsoStructureSheaf A).inv.1 ≫ (regularFunctionsComap φ).1 =
        (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c ≫
          (TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)).map
            (regularFunctionsSheafIsoStructureSheaf B).inv.1 := by
    let iA := (regularFunctionsSheafIsoStructureSheaf A).inv.1
    let jA := (regularFunctionsToStructureSheaf A).1
    let iB := (regularFunctionsSheafIsoStructureSheaf B).inv.1
    let jB := (regularFunctionsToStructureSheaf B).1
    let F := TopCat.Presheaf.pushforward CommRingCat.{u} (specComapTop φ)
    have hidA : iA ≫ jA = 𝟙 (Spec.structureSheaf A).presheaf := by
      dsimp only [iA, jA]
      rw [← regularFunctionsSheafIsoStructureSheaf_hom]
      exact congr_arg (fun f ↦ f.1) (regularFunctionsSheafIsoStructureSheaf A).inv_hom_id
    have hidB : jB ≫ iB = 𝟙 (regularFunctionsSheaf B).presheaf := by
      dsimp only [iB, jB]
      rw [← regularFunctionsSheafIsoStructureSheaf_hom]
      exact congr_arg (fun f ↦ f.1) (regularFunctionsSheafIsoStructureSheaf B).hom_inv_id
    have hcomm : (regularFunctionsComap φ).1 ≫ F.map jB =
        jA ≫ (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c :=
      regularFunctionsComap_comp_structureSheaf φ
    have step :
        iA ≫ ((regularFunctionsComap φ).1 ≫ F.map (jB ≫ iB)) =
          (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom.c ≫ F.map iB := by
      erw [F.map_comp, ← Category.assoc, ← Category.assoc, Category.assoc iA, hcomm,
        ← Category.assoc, hidA, Category.id_comp]
      rfl
    erw [hidB, F.map_id, Category.comp_id] at step
    exact step
  refine SheafedSpace.ext _ _ ?_ ?_
  · rfl
  · apply TopCat.Presheaf.ext
    intro U
    erw [TopCat.Presheaf.comp_app, SheafedSpace.comp_hom_c_app, SheafedSpace.comp_hom_c_app,
      Functor.whiskerRight_app, eqToHom_app, eqToHom_map, eqToHom_refl, Category.comp_id]
    exact NatTrans.congr_app hnat_c (op U)

/-- `categoricalSpecMap` preserves identity ring homomorphisms. -/
@[simp]
theorem categoricalSpecMap_id (A : Type u) [CommRing A] :
    categoricalSpecMap (RingHom.id A) = 𝟙 (categoricalSpecObj A) := by
  have h := categoricalSpecMap_naturality (RingHom.id A)
  have hspec :
      Spec.sheafedSpaceMap (CommRingCat.ofHom (RingHom.id A)) =
        𝟙 (Spec.sheafedSpaceObj (CommRingCat.of A)) :=
    Spec.sheafedSpaceMap_id
  rw [hspec, Category.comp_id] at h
  exact (cancel_mono (categoricalSpecObjIsoSpec A).hom).mp (h.trans (Category.id_comp _).symm)

/-- `categoricalSpecMap` is contravariantly functorial under composition of ring homomorphisms. -/
theorem categoricalSpecMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) :
    categoricalSpecMap (ψ.comp φ) = categoricalSpecMap ψ ≫ categoricalSpecMap φ := by
  have h1 := categoricalSpecMap_naturality (ψ.comp φ)
  have h2 := categoricalSpecMap_naturality ψ
  have h3 := categoricalSpecMap_naturality φ
  have hcomp :
      Spec.sheafedSpaceMap (CommRingCat.ofHom (ψ.comp φ)) =
        Spec.sheafedSpaceMap (CommRingCat.ofHom ψ) ≫
          Spec.sheafedSpaceMap (CommRingCat.ofHom φ) := by
    change Spec.sheafedSpaceMap (CommRingCat.ofHom φ ≫ CommRingCat.ofHom ψ) = _
    exact Spec.sheafedSpaceMap_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)
  rw [hcomp, ← Category.assoc, ← h2, Category.assoc, ← h3, ← Category.assoc] at h1
  exact (cancel_mono (categoricalSpecObjIsoSpec A).hom).mp h1

/-- Contravariant functor `CommRingCat.{u}ᵒᵖ ⥤ SheafedSpace CommRingCat.{u}` sending a
commutative ring `A` to `categoricalSpecObj A` and `φ : A →+* B` to `categoricalSpecMap φ`. -/
@[expose]
def categoricalSpecFunctor : CommRingCat.{u}ᵒᵖ ⥤ SheafedSpace CommRingCat.{u} where
  obj R := categoricalSpecObj R.unop
  map f := categoricalSpecMap f.unop.hom
  map_id R := categoricalSpecMap_id R.unop
  map_comp f g := categoricalSpecMap_comp g.unop.hom f.unop.hom

@[simp]
theorem categoricalSpecFunctor_obj (R : CommRingCat.{u}ᵒᵖ) :
    categoricalSpecFunctor.obj R = categoricalSpecObj R.unop :=
  rfl

@[simp]
theorem categoricalSpecFunctor_map {R S : CommRingCat.{u}ᵒᵖ} (f : R ⟶ S) :
    categoricalSpecFunctor.map f = categoricalSpecMap f.unop.hom :=
  rfl

/-- Natural isomorphism `categoricalSpecFunctor ≅ Spec.toSheafedSpace` comparing the categorical
construction of affine spectra with Mathlib's `Spec.toSheafedSpace`. -/
def categoricalSpecFunctorIsoSpec :
    categoricalSpecFunctor.{u} ≅ Spec.toSheafedSpace.{u} :=
  NatIso.ofComponents
    (fun R ↦ categoricalSpecObjIsoSpec R.unop)
    (fun {R S} f ↦ by
      dsimp
      exact categoricalSpecMap_naturality f.unop.hom)

/-- For every ring homomorphism `φ : A →+* B` and every prime `𝔮 ∈ Spec B`, the induced stalk
map on `categoricalSpecObj` is a local ring homomorphism. -/
theorem isLocalHom_categoricalSpecMap_stalkMap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (𝔮 : PrimeSpectrum.Top B) :
    IsLocalHom ((categoricalSpecMap φ).hom.stalkMap 𝔮).hom := by
  let α₁ : (categoricalSpecObj B).toPresheafedSpace ⟶
      (categoricalSpecObj A).toPresheafedSpace := (categoricalSpecMap φ).hom
  let β₁ : (categoricalSpecObj A).toPresheafedSpace ⟶
      (Spec.sheafedSpaceObj (CommRingCat.of A)).toPresheafedSpace :=
    ((categoricalSpecObjIsoSpec A).hom).hom
  let α₂ : (categoricalSpecObj B).toPresheafedSpace ⟶
      (Spec.sheafedSpaceObj (CommRingCat.of B)).toPresheafedSpace :=
    ((categoricalSpecObjIsoSpec B).hom).hom
  let β₂ : (Spec.sheafedSpaceObj (CommRingCat.of B)).toPresheafedSpace ⟶
      (Spec.sheafedSpaceObj (CommRingCat.of A)).toPresheafedSpace :=
    (Spec.sheafedSpaceMap (CommRingCat.ofHom φ)).hom
  have hnat : α₁ ≫ β₁ = α₂ ≫ β₂ :=
    congr_arg (fun f ↦ f.hom) (categoricalSpecMap_naturality φ)
  have hstalk := PresheafedSpace.stalkMap.congr_hom _ _ hnat 𝔮
  have hc1 := PresheafedSpace.stalkMap.comp α₁ β₁ 𝔮
  have hc2 := PresheafedSpace.stalkMap.comp α₂ β₂ 𝔮
  have : IsIso β₁ := SheafedSpace.is_presheafedSpace_iso (categoricalSpecObjIsoSpec A).hom
  have : IsIso α₂ := SheafedSpace.is_presheafedSpace_iso (categoricalSpecObjIsoSpec B).hom
  let f₁ := β₁.stalkMap (specComapTop φ 𝔮)
  let g := α₁.stalkMap 𝔮
  let h := β₂.stalkMap 𝔮
  let f₂ := α₂.stalkMap 𝔮
  have : IsIso f₁ := PresheafedSpace.stalkMap.isIso β₁ (specComapTop φ 𝔮)
  have : IsIso f₂ := PresheafedSpace.stalkMap.isIso α₂ 𝔮
  have heq : f₁ ≫ g = h ≫ f₂ := by
    have h' : (α₁ ≫ β₁).stalkMap 𝔮 = (α₂ ≫ β₂).stalkMap 𝔮 := by
      erw [eqToHom_refl, Category.id_comp] at hstalk
      exact hstalk
    exact hc1.symm.trans (h'.trans hc2)
  have hloc : IsLocalHom h.hom :=
    (Spec.locallyRingedSpaceMap (CommRingCat.ofHom φ)).prop 𝔮
  refine IsLocalHom.mk fun a ha ↦ ?_
  let b := (inv f₁).hom a
  have hab : f₁.hom b = a := by
    change (inv f₁ ≫ f₁).hom a = a
    rw [IsIso.inv_hom_id]
    rfl
  have hfg : IsUnit ((f₁ ≫ g).hom b) := by
    change IsUnit (g.hom (f₁.hom b))
    rwa [hab]
  have hhf : IsUnit (f₂.hom (h.hom b)) := by
    change IsUnit ((h ≫ f₂).hom b)
    rwa [← heq]
  have hhb : IsUnit (h.hom b) := by
    have hinv := hhf.map (inv f₂).hom
    change IsUnit ((f₂ ≫ inv f₂).hom (h.hom b)) at hinv
    rwa [IsIso.hom_inv_id] at hinv
  have hb : IsUnit b := hloc.map_nonunit b hhb
  exact hab ▸ hb.map f₁.hom

end Papers.arxiv_2511_03433
