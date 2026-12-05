module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Zurab Janelidze,
   "Abelian objects in categories with normal projections", arXiv:2502.20474,
   https://arxiv.org/abs/2502.20474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Data.List.TFAE

/-!
# Categories with Normal Projections and Equivalent Formulations

Formalizes Section 1 of Michael Hoefnagel and Zurab Janelidze,
*Abelian objects in categories with normal projections* (`arXiv:2502.20474`).

## Main declarations
- `Papers.arxiv_2502_20474.prodInl_isLimit_kernelFork_snd`: canonical product inclusion
  `(1_X, 0) : X ⟶ X ⨯ Y` is always a kernel of `prod.snd : X ⨯ Y ⟶ Y`.
- `Papers.arxiv_2502_20474.HasNormalProjections`: predicate asserting that `prod.snd` is a
  cokernel of `prod.inl` for all `A, B : C`.
- `Papers.arxiv_2502_20474.splitEpi_factor_unique`,
  `Papers.arxiv_2502_20474.exists_splitEpi_factor_iff`: factorization lemma for split
  epimorphisms.
- `Papers.arxiv_2502_20474.hasNormalProjections_tfae`: five equivalent formulations of
  normality of projections.
- `Papers.arxiv_2502_20474.isColimit_cokernel_of_splitEpi_diagram`,
  `Papers.arxiv_2502_20474.cokernel_snd_of_diag_cokernel`: cokernel transfer along the
  split-epimorphism diagram and direct proof of `(b) ⇒ (a)`.

## Source correspondence
- Introduction (`main.tex`, lines 51-54) ↔
  `prodInl_isLimit_kernelFork_snd`, `HasNormalProjections`.
- Lemma `\label{LemC}` (`main.tex`, lines 79-89) ↔
  `splitEpi_factor_unique`, `exists_splitEpi_factor_iff`.
- Equation `\label{EqnA}` (`main.tex`, lines 91-95) ↔
  `isColimit_cokernelCofork_snd_iff`.
- Theorem `\label{ThmA}` (`main.tex`, lines 97-127) ↔
  `hasNormalProjections_tfae`, `hasNormalProjections_iff_eqnA`,
  `hasNormalProjections_iff_diag`, `hasNormalProjections_iff_eqnC`,
  `hasNormalProjections_iff_elem_diag`.
- Remark (`main.tex`, lines 129-145) ↔
  `isColimit_cokernel_of_splitEpi_diagram`, `cokernel_snd_of_diag_cokernel`.

## Formalization Notes
See `README.md#formalization-notes` for the omitted `f₂ ≫ g₂ = 0` hypothesis in the general
split-epimorphism diagram lemma of the Remark (`main.tex`, lines 137-145).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2502_20474

universe v u

section SplitEpi

variable {C : Type u} [Category.{v} C]

/-- If `r : R ⟶ S` is a split epimorphism with right inverse `s : S ⟶ R` (`s ≫ r = 𝟙 S`) and
`f : R ⟶ T` satisfies `r ≫ u = f`, then `u = s ≫ f`. -/
theorem splitEpi_factor_unique {R S T : C} {r : R ⟶ S} {s : S ⟶ R} (hsr : s ≫ r = 𝟙 S)
    {f : R ⟶ T} {u : S ⟶ T} (hu : r ≫ u = f) : u = s ≫ f := by
  rw [← hu, ← Category.assoc, hsr, Category.id_comp]

/-- Given a split epimorphism `r : R ⟶ S` with right inverse `s : S ⟶ R` and `f : R ⟶ T`,
there exists `u : S ⟶ T` with `r ≫ u = f` if and only if `f = r ≫ s ≫ f`. -/
theorem exists_splitEpi_factor_iff {R S T : C} {r : R ⟶ S} {s : S ⟶ R} (hsr : s ≫ r = 𝟙 S)
    (f : R ⟶ T) : (∃ u : S ⟶ T, r ≫ u = f) ↔ f = r ≫ s ≫ f := by
  constructor
  · rintro ⟨u, hu⟩
    have h := splitEpi_factor_unique hsr hu
    rw [← h, hu]
  · intro hf
    exact ⟨s ≫ f, hf.symm⟩

end SplitEpi

section NormalProjections

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]

/-- In any category with zero morphisms and binary products, the canonical inclusion
`prod.inl A B : A ⟶ A ⨯ B` is a kernel of `prod.snd : A ⨯ B ⟶ B`. -/
noncomputable def prodInl_isLimit_kernelFork_snd (A B : C) :
    IsLimit (KernelFork.ofι (prod.inl A B) (prod.inl_snd A B)) :=
  KernelFork.IsLimit.ofι _ _ (fun g _ ↦ g ≫ prod.fst)
    (fun g hg ↦ prod.hom_ext (by simp) (by simp [hg]))
    (fun _ _ m hm ↦ by simpa using hm =≫ prod.fst)

/-- Symmetrically, `prod.inr A B : B ⟶ A ⨯ B` is a kernel of `prod.fst : A ⨯ B ⟶ A`. -/
noncomputable def prodInr_isLimit_kernelFork_fst (A B : C) :
    IsLimit (KernelFork.ofι (prod.inr A B) (prod.inr_fst A B)) :=
  KernelFork.IsLimit.ofι _ _ (fun g _ ↦ g ≫ prod.snd)
    (fun g hg ↦ prod.hom_ext (by simp [hg]) (by simp))
    (fun _ _ m hm ↦ by simpa using hm =≫ prod.snd)

variable (C) in
/-- A category with zero morphisms and binary products has *normal projections* if every
canonical product projection `prod.snd : A ⨯ B ⟶ B` is a cokernel of `prod.inl A B`. -/
def HasNormalProjections : Prop :=
  ∀ (A B : C), Nonempty (IsColimit (CokernelCofork.ofπ (prod.snd : A ⨯ B ⟶ B) (prod.inl_snd A B)))

/-- Unfolding characterization of `HasNormalProjections`. -/
@[simp, grind =]
theorem hasNormalProjections_iff :
    HasNormalProjections C ↔
      ∀ (A B : C), Nonempty (IsColimit (CokernelCofork.ofπ (prod.snd : A ⨯ B ⟶ B)
        (prod.inl_snd A B))) :=
  Iff.rfl

/-- Characterization of `prod.snd : A ⨯ B ⟶ B` being a cokernel of `prod.inl A B` via the
implication `prod.inl A B ≫ f = 0 → f = prod.snd ≫ prod.inr A B ≫ f`. -/
theorem isColimit_cokernelCofork_snd_iff (A B : C) :
    Nonempty (IsColimit (CokernelCofork.ofπ (prod.snd : A ⨯ B ⟶ B) (prod.inl_snd A B))) ↔
      ∀ {Z : C} (f : A ⨯ B ⟶ Z),
        prod.inl A B ≫ f = 0 → f = prod.snd ≫ prod.inr A B ≫ f := by
  constructor
  · rintro ⟨hc⟩ Z f hf
    have hdesc : prod.snd ≫ hc.desc (CokernelCofork.ofπ f hf) = f :=
      Cofork.IsColimit.π_desc hc
    have hu : hc.desc (CokernelCofork.ofπ f hf) = prod.inr A B ≫ f :=
      splitEpi_factor_unique (prod.inr_snd A B) hdesc
    exact hdesc.symm.trans (congrArg (prod.snd ≫ ·) hu)
  · intro h
    refine ⟨CokernelCofork.IsColimit.ofπ (prod.snd : A ⨯ B ⟶ B) (prod.inl_snd A B)
      (fun g _ ↦ prod.inr A B ≫ g) (fun g hg ↦ (h g hg).symm) ?_⟩
    intro Z g hg m hm
    exact splitEpi_factor_unique (prod.inr_snd A B) hm

/-- Characterization of `prod.fst : A ⨯ B ⟶ A` being a cokernel of `prod.inr A B` via the
implication `prod.inr A B ≫ f = 0 → f = prod.fst ≫ prod.inl A B ≫ f`. -/
theorem isColimit_cokernelCofork_fst_iff (A B : C) :
    Nonempty (IsColimit (CokernelCofork.ofπ (prod.fst : A ⨯ B ⟶ A) (prod.inr_fst A B))) ↔
      ∀ {Z : C} (f : A ⨯ B ⟶ Z),
        prod.inr A B ≫ f = 0 → f = prod.fst ≫ prod.inl A B ≫ f := by
  constructor
  · rintro ⟨hc⟩ Z f hf
    have hdesc : prod.fst ≫ hc.desc (CokernelCofork.ofπ f hf) = f :=
      Cofork.IsColimit.π_desc hc
    have hu : hc.desc (CokernelCofork.ofπ f hf) = prod.inl A B ≫ f :=
      splitEpi_factor_unique (prod.inl_fst A B) hdesc
    exact hdesc.symm.trans (congrArg (prod.fst ≫ ·) hu)
  · intro h
    refine ⟨CokernelCofork.IsColimit.ofπ (prod.fst : A ⨯ B ⟶ A) (prod.inr_fst A B)
      (fun g _ ↦ prod.inl A B ≫ g) (fun g hg ↦ (h g hg).symm) ?_⟩
    intro Z g hg m hm
    exact splitEpi_factor_unique (prod.inl_fst A B) hm

/-- Normality of `prod.snd` for all `A, B` is equivalent to normality of `prod.fst` for all
`A, B`. -/
theorem hasNormalProjections_iff_fst :
    HasNormalProjections C ↔
      ∀ (A B : C), Nonempty (IsColimit (CokernelCofork.ofπ (prod.fst : A ⨯ B ⟶ A)
        (prod.inr_fst A B))) := by
  simp only [hasNormalProjections_iff, isColimit_cokernelCofork_snd_iff,
    isColimit_cokernelCofork_fst_iff]
  let swap (X Y : C) : X ⨯ Y ⟶ Y ⨯ X := prod.lift prod.snd prod.fst
  have hswap_comp (X Y : C) : swap X Y ≫ swap Y X = 𝟙 (X ⨯ Y) := by
    ext <;> simp [swap]
  have hswap_inl (X Y : C) : prod.inl X Y ≫ swap X Y = prod.inr Y X := by
    ext <;> simp [swap, prod.inl_fst, prod.inl_snd, prod.inr_fst, prod.inr_snd]
  have hswap_inr (X Y : C) : prod.inr X Y ≫ swap X Y = prod.inl Y X := by
    ext <;> simp [swap, prod.inl_fst, prod.inl_snd, prod.inr_fst, prod.inr_snd]
  have hswap_fst (X Y : C) : swap X Y ≫ (prod.fst : Y ⨯ X ⟶ Y) = prod.snd := by
    simp [swap]
  have hswap_snd (X Y : C) : swap X Y ≫ (prod.snd : Y ⨯ X ⟶ X) = prod.fst := by
    simp [swap]
  constructor
  · intro h A B Z f hf
    have h0 : prod.inl B A ≫ (swap B A ≫ f) = 0 := by
      rw [← Category.assoc, hswap_inl, hf]
    have h1 := h B A (swap B A ≫ f) h0
    calc f = (swap A B ≫ swap B A) ≫ f := by rw [hswap_comp, Category.id_comp]
      _ = swap A B ≫ (swap B A ≫ f) := by simp [Category.assoc]
      _ = swap A B ≫ prod.snd ≫ prod.inr B A ≫ swap B A ≫ f := by conv_lhs => rw [h1]
      _ = (swap A B ≫ prod.snd) ≫ (prod.inr B A ≫ swap B A) ≫ f := by simp [Category.assoc]
      _ = prod.fst ≫ prod.inl A B ≫ f := by rw [hswap_snd, hswap_inr]
  · intro h A B Z f hf
    have h0 : prod.inr B A ≫ (swap B A ≫ f) = 0 := by
      rw [← Category.assoc, hswap_inr, hf]
    have h1 := h B A (swap B A ≫ f) h0
    calc f = (swap A B ≫ swap B A) ≫ f := by rw [hswap_comp, Category.id_comp]
      _ = swap A B ≫ (swap B A ≫ f) := by simp [Category.assoc]
      _ = swap A B ≫ prod.fst ≫ prod.inl B A ≫ swap B A ≫ f := by conv_lhs => rw [h1]
      _ = (swap A B ≫ prod.fst) ≫ (prod.inl B A ≫ swap B A) ≫ f := by simp [Category.assoc]
      _ = prod.snd ≫ prod.inr A B ≫ f := by rw [hswap_fst, hswap_inl]

/-- Five equivalent characterizations of categories having normal projections:
(a) `(A ⨯ B)/A ≅ B`, i.e., `prod.snd` is a cokernel of `prod.inl`;
(b) `(X ⨯ X)/X ≅ X`, i.e., `prod.inl X X ≫ f = 0 → f = prod.snd ≫ prod.inr X X ≫ f`;
(c) `prod.lift (𝟙 X) 0 ≫ f = 0 → prod.lift (𝟙 X) (𝟙 X) ≫ f = prod.lift 0 (𝟙 X) ≫ f`;
(d) `prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f`;
(e) `prod.lift x 0 ≫ f = 0 → prod.lift x x ≫ f = prod.lift 0 x ≫ f`. -/
theorem hasNormalProjections_tfae :
    List.TFAE
      [ HasNormalProjections C
      , ∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
          prod.inl X X ≫ f = 0 → f = prod.snd ≫ prod.inr X X ≫ f
      , ∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
          prod.lift (𝟙 X) 0 ≫ f = 0 →
            prod.lift (𝟙 X) (𝟙 X) ≫ f = prod.lift 0 (𝟙 X) ≫ f
      , ∀ ⦃A B Z X : C⦄ (f : A ⨯ B ⟶ Z) (a : X ⟶ A) (b : X ⟶ B),
          prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f
      , ∀ ⦃X Y U : C⦄ (f : X ⨯ X ⟶ Y) (x : U ⟶ X),
          prod.lift x 0 ≫ f = 0 → prod.lift x x ≫ f = prod.lift 0 x ≫ f ] := by
  have h12 :
      HasNormalProjections C →
        ∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
          prod.inl X X ≫ f = 0 → f = prod.snd ≫ prod.inr X X ≫ f :=
    fun h A _ f hf ↦ (isColimit_cokernelCofork_snd_iff A A).mp (h A A) f hf
  have h23 :
      (∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
          prod.inl X X ≫ f = 0 → f = prod.snd ≫ prod.inr X X ≫ f) →
        ∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
          prod.lift (𝟙 X) 0 ≫ f = 0 →
            prod.lift (𝟙 X) (𝟙 X) ≫ f = prod.lift 0 (𝟙 X) ≫ f := by
    intro h X Y f hf
    have h1 : prod.inl X X ≫ f = 0 := by simpa [prod.inl] using hf
    have h2 := h f h1
    have h3 : prod.lift (𝟙 X) (𝟙 X) ≫ prod.snd = (𝟙 X : X ⟶ X) := by simp
    calc prod.lift (𝟙 X) (𝟙 X) ≫ f
        = prod.lift (𝟙 X) (𝟙 X) ≫ prod.snd ≫ prod.inr X X ≫ f := by
          conv_lhs => rw [h2]
      _ = (prod.lift (𝟙 X) (𝟙 X) ≫ prod.snd) ≫ prod.inr X X ≫ f := by
          simp only [Category.assoc]
      _ = prod.inr X X ≫ f := by rw [h3, Category.id_comp]
      _ = prod.lift 0 (𝟙 X) ≫ f := rfl
  have h34 :
      (∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
          prod.lift (𝟙 X) 0 ≫ f = 0 →
            prod.lift (𝟙 X) (𝟙 X) ≫ f = prod.lift 0 (𝟙 X) ≫ f) →
        ∀ ⦃A B Z X : C⦄ (f : A ⨯ B ⟶ Z) (a : X ⟶ A) (b : X ⟶ B),
          prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f := by
    intro h A B Z X f a b hf
    let g : X ⨯ X ⟶ Z := prod.map a b ≫ f
    have hg0 : prod.lift (𝟙 X) 0 ≫ g = 0 := by
      dsimp [g]
      rw [← Category.assoc, prod.lift_map, Category.id_comp, Limits.zero_comp, hf]
    have hgc := h g hg0
    simpa [g, prod.lift_map_assoc] using hgc
  have h45 :
      (∀ ⦃A B Z X : C⦄ (f : A ⨯ B ⟶ Z) (a : X ⟶ A) (b : X ⟶ B),
          prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f) →
        ∀ ⦃X Y U : C⦄ (f : X ⨯ X ⟶ Y) (x : U ⟶ X),
          prod.lift x 0 ≫ f = 0 → prod.lift x x ≫ f = prod.lift 0 x ≫ f :=
    fun h X Y U f x hf ↦ h f x x hf
  have h53 :
      (∀ ⦃X Y U : C⦄ (f : X ⨯ X ⟶ Y) (x : U ⟶ X),
          prod.lift x 0 ≫ f = 0 → prod.lift x x ≫ f = prod.lift 0 x ≫ f) →
        ∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
          prod.lift (𝟙 X) 0 ≫ f = 0 →
            prod.lift (𝟙 X) (𝟙 X) ≫ f = prod.lift 0 (𝟙 X) ≫ f :=
    fun h X Y f hf ↦ h f (𝟙 X) hf
  have h41 :
      (∀ ⦃A B Z X : C⦄ (f : A ⨯ B ⟶ Z) (a : X ⟶ A) (b : X ⟶ B),
          prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f) →
        HasNormalProjections C := by
    intro h A B
    rw [isColimit_cokernelCofork_snd_iff]
    intro Z f hf
    have hf' : prod.lift (prod.fst : A ⨯ B ⟶ A) 0 ≫ f = 0 := by
      have hfac : prod.lift (prod.fst : A ⨯ B ⟶ A) 0 = prod.fst ≫ prod.inl A B := by
        ext <;> simp [prod.inl_fst, prod.inl_snd]
      rw [hfac, Category.assoc, hf, Limits.comp_zero]
    have hc := h f (prod.fst : A ⨯ B ⟶ A) (prod.snd : A ⨯ B ⟶ B) hf'
    have hid : prod.lift (prod.fst : A ⨯ B ⟶ A) prod.snd = 𝟙 (A ⨯ B) := by simp
    have h0 : prod.lift (0 : A ⨯ B ⟶ A) prod.snd = prod.snd ≫ prod.inr A B := by
      ext <;> simp [prod.inr_fst, prod.inr_snd]
    rw [hid, Category.id_comp, h0, Category.assoc] at hc
    exact hc
  refine List.tfae_of_forall (b := HasNormalProjections C) fun a ha ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact ⟨fun h ↦ h41 (h34 (h53 (h45 (h34 (h23 h))))), h12⟩
  · exact ⟨fun h ↦ h41 (h34 h), fun h ↦ h23 (h12 h)⟩
  · exact ⟨h41, fun h ↦ h34 (h23 (h12 h))⟩
  · exact ⟨fun h ↦ h41 (h34 (h53 h)), fun h ↦ h45 (h34 (h23 (h12 h)))⟩

/-- Equivalence between `HasNormalProjections C` and the cokernel equation
`prod.inl A B ≫ f = 0 → f = prod.snd ≫ prod.inr A B ≫ f` for all morphisms `f : A ⨯ B ⟶ Z`. -/
theorem hasNormalProjections_iff_eqnA :
    HasNormalProjections C ↔
      ∀ ⦃A B Z : C⦄ (f : A ⨯ B ⟶ Z),
        prod.inl A B ≫ f = 0 → f = prod.snd ≫ prod.inr A B ≫ f := by
  simp only [hasNormalProjections_iff, isColimit_cokernelCofork_snd_iff]

/-- Equivalence between `HasNormalProjections C` and the diagonal condition
`prod.lift (𝟙 X) 0 ≫ f = 0 → prod.lift (𝟙 X) (𝟙 X) ≫ f = prod.lift 0 (𝟙 X) ≫ f`. -/
theorem hasNormalProjections_iff_diag :
    HasNormalProjections C ↔
      ∀ ⦃X Y : C⦄ (f : X ⨯ X ⟶ Y),
        prod.lift (𝟙 X) 0 ≫ f = 0 →
          prod.lift (𝟙 X) (𝟙 X) ≫ f = prod.lift 0 (𝟙 X) ≫ f :=
  hasNormalProjections_tfae.out 1 3

/-- Equivalence between `HasNormalProjections C` and the generalized-element law
`prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f`. -/
theorem hasNormalProjections_iff_eqnC :
    HasNormalProjections C ↔
      ∀ ⦃A B Z X : C⦄ (f : A ⨯ B ⟶ Z) (a : X ⟶ A) (b : X ⟶ B),
        prod.lift a 0 ≫ f = 0 → prod.lift a b ≫ f = prod.lift 0 b ≫ f :=
  hasNormalProjections_tfae.out 1 4

/-- Equivalence between `HasNormalProjections C` and the generalized-element diagonal law
`prod.lift x 0 ≫ f = 0 → prod.lift x x ≫ f = prod.lift 0 x ≫ f`. -/
theorem hasNormalProjections_iff_elem_diag :
    HasNormalProjections C ↔
      ∀ ⦃X Y U : C⦄ (f : X ⨯ X ⟶ Y) (x : U ⟶ X),
        prod.lift x 0 ≫ f = 0 → prod.lift x x ≫ f = prod.lift 0 x ≫ f :=
  hasNormalProjections_tfae.out 1 5

end NormalProjections

section RemarkDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- General cokernel-transfer lemma along a split-epimorphism diagram, with the explicit
zero-composite hypothesis `w₂ : f₂ ≫ g₂ = 0` on the bottom row (see
`README.md#formalization-notes`). -/
noncomputable def isColimit_cokernel_of_splitEpi_diagram
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Y₂} {g₂ : Y₂ ⟶ Z₂}
    {p : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {s : Y₂ ⟶ Y₁} {i : Z₂ ⟶ Z₁}
    (hsq1 : f₁ ≫ r = p ≫ f₂) (hsq2 : s ≫ g₁ = g₂ ≫ i) (hsr : s ≫ r = 𝟙 Y₂)
    {w₁ : f₁ ≫ g₁ = 0} (hg₁ : IsColimit (CokernelCofork.ofπ g₁ w₁))
    [Epi g₂] (w₂ : f₂ ≫ g₂ = 0) :
    IsColimit (CokernelCofork.ofπ g₂ w₂) :=
  CokernelCofork.IsColimit.ofπ' g₂ w₂ fun {T} h hh ↦ by
    have hcomp : f₁ ≫ (r ≫ h) = 0 := by
      rw [← Category.assoc, hsq1, Category.assoc, hh, Limits.comp_zero]
    refine ⟨i ≫ hg₁.desc (CokernelCofork.ofπ (r ≫ h) hcomp), ?_⟩
    rw [← Category.assoc, ← hsq2, Category.assoc]
    have hdesc : g₁ ≫ hg₁.desc (CokernelCofork.ofπ (r ≫ h) hcomp) = r ≫ h :=
      Cofork.IsColimit.π_desc hg₁
    rw [hdesc, ← Category.assoc, hsr, Category.id_comp]

/-- Direct proof that diagonal normality of `prod.snd` implies general normality of `prod.snd`
via the double-product split-epimorphism diagram. -/
noncomputable def cokernel_snd_of_diag_cokernel [HasBinaryProducts C]
    (hdiag : ∀ (X : C),
      Nonempty (IsColimit (CokernelCofork.ofπ (prod.snd : X ⨯ X ⟶ X) (prod.inl_snd X X))))
    (A B : C) :
    IsColimit (CokernelCofork.ofπ (prod.snd : A ⨯ B ⟶ B) (prod.inl_snd A B)) := by
  let hg₁ : IsColimit (CokernelCofork.ofπ (prod.snd : (A ⨯ B) ⨯ (A ⨯ B) ⟶ A ⨯ B)
      (prod.inl_snd (A ⨯ B) (A ⨯ B))) := (hdiag (A ⨯ B)).some
  have hsq1 : prod.inl (A ⨯ B) (A ⨯ B) ≫ prod.map (prod.fst : A ⨯ B ⟶ A) (prod.snd : A ⨯ B ⟶ B) =
      prod.fst ≫ prod.inl A B := by
    ext <;> simp [prod.inl_fst, prod.inl_snd]
  have hsq2 : prod.map (prod.inl A B) (prod.inr A B) ≫ (prod.snd : (A ⨯ B) ⨯ (A ⨯ B) ⟶ A ⨯ B) =
      (prod.snd : A ⨯ B ⟶ B) ≫ prod.inr A B := by
    simp
  have hsr : prod.map (prod.inl A B) (prod.inr A B) ≫
      prod.map (prod.fst : A ⨯ B ⟶ A) (prod.snd : A ⨯ B ⟶ B) = 𝟙 (A ⨯ B) := by
    ext <;> simp [prod.inl_fst, prod.inr_snd]
  have : Epi (prod.snd : A ⨯ B ⟶ B) :=
    (inferInstance : IsSplitEpi (prod.snd : A ⨯ B ⟶ B)).epi
  exact isColimit_cokernel_of_splitEpi_diagram hsq1 hsq2 hsr hg₁ (prod.inl_snd A B)

end RemarkDiagram

end Papers.arxiv_2502_20474
