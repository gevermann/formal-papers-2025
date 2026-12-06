module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barreto Joaquim Reizi, "A 2-Categorical
   Bridge Between Henkin Constructions and Lawvere's Fixed-Point Theorem: Unifying Completeness
   and Compactness", arXiv:2504.03797 (v1), https://arxiv.org/abs/2504.03797. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.SequentialTheory.FirstOrderZFC
public import PaperLib.ModelTheory.SequentialTheory.ZFCModels
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import PaperLib.SetTheory.CumulativeHierarchy.VonNeumannModels
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.ModelTheory.Encoding
public import Papers.arxiv_2504_03797.CompactnessRefutations

/-!
# Rigidity, 2-Categorical Equivalence Refutations, and PA/ZF Examples (`arXiv:2504.03797v1`)

This module formalizes Section 5, Section 6.1, and the corresponding Appendix claims of
`arXiv:2504.03797v1` on canonical `Mathlib` and `PaperLib` carriers:

1. **Section 5.1 2-category coherence (`main.tex:910-955`)**:
   - `twoCategory_coherence_laws` records the bicategorical pentagon and triangle identities
     for any `CategoryTheory.Bicategory` and instantiates them on the functor bicategory
     `LocallyDiscrete B ⥤ᵖ LocallyDiscrete D`.
2. **Refutation of 1-categorical Rigidity and 2-Categorical Equivalence (`Theorem (Rigidity)`,
`Lemma (2-Cat Homotopy Equivalence)`, `thm:main-rigorous-enhanced` Step 5, `main.tex:886-1135,
1386-1413,
   1496-1499`)**:
   - Even after restricting `ConsistentTheory` to the 1-object full subcategory `CompleteFin2Cat`
     on `completeFin2Theory := Language.empty.completeTheory (Fin 2)`, where a genuine one-step
     Henkin functor `F_rig`, a saturated-ultrapower functor `G_rig`, `CanonicalRep`, and a
     canonical isomorphism `η_rig : F_rig ≅ G_rig` (`[t] ↦ ⟦t⟧_{G(T)}`) all exist, there is a
     distinct natural isomorphism `θ_rig : F_rig ≅ G_rig` induced by the nontrivial swap
     automorphism of `Fin 2`, refuting `θ = η` (`rigidity_1cat_false`).
   - Lifting `F_rig, G_rig, η_rig, θ_rig` via `Functor.toPseudofunctor` to the functor bicategory
     `LocallyDiscrete CompleteFin2Cat ⥤ᵖ LocallyDiscrete SameTheoryModel`, we prove
     `locallyDiscrete_modification_iff` (`Nonempty (θ' ⟶ η') ↔ ∀ c, (θ'.app c).as = (η'.app c).as`)
     and conclude `IsEmpty (θ' ⟶ η')` and `¬ Nonempty (θ' ≅ η')` (`rigidity_2cat_false`), refuting
     unique invertible modification and contractible 2-cell spaces.
3. **Section 6.1 Examples — PA and ZF (Example 0.14, Section "Models of ZF", `main.tex:1151-1199,
1512-1523, 1537-1556`)**:
   - `pa_consistent_and_sound`, `pa_compactness_models_not_unique`, and
     `pa_canonical_representation_false` formalize the consistency of Peano Arithmetic and True
     Arithmetic while refuting uniqueness of compactness/saturated models and `CanonicalRep`.
   - `zfTheory` defines the syntactic first-order `ZF` axiom schema in `Language.setTheory`
     (Extensionality, Empty Set, Pairing, Union, Foundation, Powerset, Infinity, and the full
     Separation and Replacement schemas, with `zfTheory ⊆ FirstOrder.SetTheory.ZFC.zfcTheory` and
     `zfTheory ⊆ Language.setTheory.completeTheory ZFSet.{0}` via `zfset_models_zfcTheory`);
     `zf_theory_consistent_and_zfc_vonNeumann`, `zf_compactness_models_not_unique`, and
     `zf_canonical_representation_false` formalize syntactic consistency, `ZFSet.SatisfiesZFC`
     and `zfcTheory`/`zfTheory` satisfaction on `V_ Ordinal.univ`, and the countable transitive
     elementary submodel vs. uncountable and arbitrarily large saturated ultrapower refutations
     of uniqueness and `CanonicalRep`.

## Source correspondence

* `main.tex`:
  - Section 5.1 (`L910-955`): `twoCategory_coherence_laws`.
  - Section 4.4 Step 5 (`L886-898`), Section 5.2 Theorem 5.1 (`L963-1022`),
    Proposition 0.12 (`L1496-1499`): `CompleteFin2Cat`, `completeFin2Inclusion`,
    `rigidityHenkinTheory`, `rigidity_1cat_false`.
  - Section 5.3 Theorem 5.2 (`L1033-1135`), Proposition 0.2 (`L1386-1393`),
    Lemma 0.4 (`L1407-1413`):
    `natTransToStrongTrans`, `locallyDiscrete_modification_iff`, `rigidity_2cat_false`.
  - Section 6.1 Example 1 (`L1151-1174`), Example 0.14 (`L1512-1523`):
    `pa_consistent_and_sound`, `pa_compactness_models_not_unique`,
    `pa_canonical_representation_false`.
  - Section 6.1 Example 2 (`L1176-1199`), Appendix Section "Models of ZF" (`L1537-1556`):
    `zfTheory`, `zfset_models_zfcTheory`, `zfTheory_subset_completeTheory_zfset`,
    `zf_theory_consistent_and_zfc_vonNeumann`, `zf_compactness_models_not_unique`,
    `zf_canonical_representation_false`.

## Formalization Notes

* **Section 5 / Appendix Rigidity (`main.tex:886-1135, 1386-1413, 1496-1499`)**: Uniqueness up to
  isomorphism does not force uniqueness of isomorphisms when `Aut(G(T))` is nontrivial
  (`rigidity_1cat_false`), and in the locally discrete functor bicategory `LocallyDiscrete Th ⥤ᵖ
  LocallyDiscrete Mod`, distinct natural transformations admit zero modifications
  (`rigidity_2cat_false`).
* **Section 6.1 PA and ZF Examples (`main.tex:1151-1199, 1512-1523, 1537-1556`)**: Both PA
  (`peanoTheory ⊆ trueArithmetic`) and syntactic first-order ZF (`zfTheory ⊆ zfcTheory ⊆
  Language.setTheory.completeTheory ZFSet.{0}`) admit non-isomorphic models (and non-isomorphic
  saturated ultrapowers) of distinct cardinalities and fail `CanonicalRep` and `F(T) ≃ G(T)`.
-/

public section

namespace Papers.arxiv_2504_03797

open CategoryTheory FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open Filter Cardinal
open scoped FirstOrder CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans ZFSet

universe u v w

/-! ### 1. Section 5.1 2-Category Coherence Laws -/

section TwoCategoryLaws

open CategoryTheory.Bicategory

universe u₁ u₂ v₁ v₂

/-- **Section 5.1 (`main.tex:910-938`)**: in any bicategory (weak 2-category) `C`, the
associators satisfy the pentagon identity and the left/right unitors satisfy the triangle identity;
in particular this applies to the functor bicategory `LocallyDiscrete B ⥤ᵖ LocallyDiscrete D`. -/
theorem twoCategory_coherence_laws {C : Type u} [Bicategory.{w, v} C]
    {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    ((α_ f g h).hom ▷ i ≫ (α_ f (g ≫ h) i).hom ≫ f ◁ (α_ g h i).hom =
      (α_ (f ≫ g) h i).hom ≫ (α_ f g (h ≫ i)).hom) ∧
    ((α_ f (𝟙 b) g).hom ≫ f ◁ (λ_ g).hom = (ρ_ f).hom ▷ g) ∧
    ∀ {B : Type u₁} {D : Type u₂} [Category.{v₁} B] [Category.{v₂} D],
      Nonempty (Bicategory.{max u₁ v₂, max (max u₁ v₁) v₂}
        (LocallyDiscrete B ⥤ᵖ LocallyDiscrete D)) :=
  ⟨Bicategory.pentagon f g h i, Bicategory.triangle f g,
    fun {_ _ _ _} ↦ ⟨Pseudofunctor.StrongTrans.instBicategory _ _⟩⟩

end TwoCategoryLaws

/-! ### 2. Refutations of 1-Categorical and 2-Categorical Rigidity (`thm:2-cat-equiv`) -/

section RigidityRefutations

open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Complete consistent theory `Language.empty.completeTheory (Fin 2)` over `Language.empty`. -/
noncomputable def completeFin2Set : Language.empty.Theory :=
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  Language.empty.completeTheory (Fin 2)

/-- Complete consistent theory `Language.empty.completeTheory (Fin 2)` in `ConsistentTheory`. -/
@[expose] noncomputable def completeFin2Theory : ConsistentTheory.{0, 0} where
  toTheoryObj := ⟨Language.empty, completeFin2Set⟩
  consistent hbot := by
    let _ : Language.empty.Structure (Fin 2) := emptyStructure
    have _ : (Fin 2) ⊨ completeFin2Set := model_completeTheory
    exact (Theory.Provable.models hbot).realize_sentence (Fin 2)

/-- Single-object index for the full subcategory of `ConsistentTheory` spanned by
`completeFin2Theory`. -/
inductive CompleteFin2Cat : Type 0
  | pt

/-- Full subcategory structure on `CompleteFin2Cat` inheriting morphisms from `ConsistentTheory`. -/
noncomputable instance instCategoryCompleteFin2Cat : Category CompleteFin2Cat where
  Hom _ _ := completeFin2Theory ⟶ completeFin2Theory
  id _ := 𝟙 completeFin2Theory
  comp φ ψ := φ ≫ ψ
  id_comp φ := Category.id_comp φ
  comp_id φ := Category.comp_id φ
  assoc φ ψ χ := Category.assoc φ ψ χ

/-- Any endomorphism of `completeFin2Theory` in `ConsistentTheory` is unique. -/
theorem completeFin2_hom_subsingleton :
    Subsingleton (completeFin2Theory ⟶ completeFin2Theory) := by
  refine ⟨fun φ ψ ↦ ?_⟩
  rcases φ with ⟨⟨ff, fr⟩, _⟩
  rcases ψ with ⟨⟨gf, gr⟩, _⟩
  refine TheoryHom.ext ?_
  dsimp only
  congr 1
  · funext n f; exact Empty.elim f
  · funext n r; exact Empty.elim r

/-- Fully faithful embedding of `CompleteFin2Cat` into `ConsistentTheory`. -/
@[expose] noncomputable def completeFin2Inclusion :
    CompleteFin2Cat ⥤ ConsistentTheory.{0, 0} where
  obj _ := completeFin2Theory
  map φ := φ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `completeFin2Inclusion` is fully faithful. -/
noncomputable def completeFin2InclusionFullyFaithful : completeFin2Inclusion.FullyFaithful where
  preimage φ := φ
  map_preimage _ := rfl
  preimage_map _ := rfl

@[instance_reducible]
private noncomputable def rigidityConstStruct :
    (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure (Fin 2) := by
  classical
  exact constantsOn.structure fun φ ↦
    if φ = (⊤ : Language.empty.BoundedFormula Empty 1) then (1 : Fin 2) else 0

/-- Maximal consistent one-step Henkin extension of `completeFin2Theory` over `Fin 2` realizing
`c_⊤ = 1` and `c_φ = 0` (`φ ≠ ⊤`). -/
noncomputable def rigidityHenkinTheory : (oneStepHenkinLang Language.empty).Theory :=
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let _ : (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure (Fin 2) :=
    rigidityConstStruct
  (oneStepHenkinLang Language.empty).completeTheory (Fin 2)

private def empty_lang_hom_realize_const (M N : Type w) [Language.empty.Structure M]
    [Language.empty.Structure N] (e : M ≃ N) :
    Language.empty.Equiv M N where
  toEquiv := e
  map_fun' {_} f := Empty.elim f
  map_rel' {_} r := Empty.elim r

/-- `rigidityHenkinTheory` satisfies `IsOneStepHenkinMaximal` over `completeFin2Set`. -/
theorem rigidityHenkinTheory_isOneStepHenkinMaximal :
    IsOneStepHenkinMaximal completeFin2Set rigidityHenkinTheory := by
  classical
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let _ : (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure (Fin 2) :=
    rigidityConstStruct
  let ι := Language.empty.lhomWithConstants (Language.empty.BoundedFormula Empty 1)
  have hT_mod : (Fin 2) ⊨ completeFin2Set := model_completeTheory
  have hsub : ι.onTheory completeFin2Set ⊆ rigidityHenkinTheory := by
    intro σ hσ
    rw [LHom.mem_onTheory] at hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    change (Fin 2) ⊨ ι.onSentence τ
    rw [LHom.realize_onSentence]
    exact hτ
  have hcons :
      ¬ Theory.Provable rigidityHenkinTheory (⊥ : (oneStepHenkinLang Language.empty).Sentence) :=
    fun hbot ↦ by
      have _ : (Fin 2) ⊨ rigidityHenkinTheory := by
        change (Fin 2) ⊨ (oneStepHenkinLang Language.empty).completeTheory (Fin 2)
        exact model_completeTheory
      exact (Theory.Provable.models hbot).realize_sentence (Fin 2)
  have himp : ∀ φ : Language.empty.BoundedFormula Empty 1,
      (ι.onSentence φ.ex).imp (oneStepHenkinWitness φ) ∈ rigidityHenkinTheory := by
    intro φ
    change Sentence.Realize (Fin 2) _
    rw [Sentence.realize_imp, LHom.realize_onSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex]
    rintro ⟨x, hx⟩
    have hsnoc : ∀ (xs : Fin 0 → Fin 2) (c : Fin 2), Fin.snoc xs c = ![c] := fun xs c ↦ by
      ext i; fin_cases i; rfl
    have hx0 : φ.Realize Empty.elim ![x] := by
      have hlift : ∀ (v : Empty → Fin 2) (xs : Fin 0 → Fin 2),
          φ.Realize v (Fin.snoc xs x) → φ.Realize Empty.elim ![x] := fun v xs h ↦ by
        obtain rfl : v = Empty.elim := Subsingleton.elim _ _
        rwa [hsnoc] at h
      exact hlift _ _ hx
    have hsubst : ∀ (v : Empty → Fin 2) (xs : Fin 0 → Fin 2),
        ((ι.onBoundedFormula φ).substLast (oneStepHenkinConstTerm φ)).Realize v xs ↔
        φ.Realize Empty.elim
          (Fin.snoc xs ((oneStepHenkinConstTerm φ).realize (Sum.elim v xs))) := by
      intro v xs
      obtain rfl : v = Empty.elim := Subsingleton.elim _ _
      rw [BoundedFormula.realize_substLast, LHom.realize_onBoundedFormula]
    rw [oneStepHenkinWitness_def, Sentence.Realize, Formula.Realize]
    refine (hsubst _ _).mpr ?_
    let cval : Fin 2 := if φ = ⊤ then 1 else 0
    have hconst : ∀ v xs,
        (oneStepHenkinConstTerm φ).realize (Sum.elim v xs) = cval := fun _ _ ↦ rfl
    rw [hconst, hsnoc]
    let e := empty_lang_hom_realize_const (Fin 2) (Fin 2) (Equiv.swap cval x)
    have hswap := @StrongHomClass.realize_boundedFormula Language.empty (Fin 2) (Fin 2)
      emptyStructure emptyStructure Empty 1 _ _ _ e φ Empty.elim ![x]
    have hev : e ∘ (Empty.elim : Empty → Fin 2) = Empty.elim := funext fun z ↦ z.elim
    have hvec : e ∘ ![x] = ![cval] := funext fun i ↦ by
      fin_cases i; exact Equiv.swap_apply_right cval x
    rw [hev, hvec] at hswap
    exact hswap.mpr hx0
  rw [isOneStepHenkinMaximal_iff]
  refine ⟨hsub, hcons, completeTheory.mem_or_not_mem _ _, fun φ hprov ↦ ?_, himp⟩
  have hmod := (Theory.Provable.models hprov).realize_sentence (Fin 2)
  exact .ax ((Sentence.realize_imp (Fin 2)).mp (himp φ) (by rwa [LHom.realize_onSentence]))

private lemma bot_ne_top_empty_bf :
    (⊥ : Language.empty.BoundedFormula Empty 1) ≠ ⊤ := by
  intro h
  have := congrArg (fun ψ : Language.empty.BoundedFormula Empty 1 ↦
    @BoundedFormula.Realize Language.empty (Fin 2) emptyStructure Empty 1 ψ Empty.elim ![0]) h
  simp at this

private noncomputable def rigidityTermQuotEquivFin2 :
    TermQuotModel rigidityHenkinTheory ≃ Fin 2 := by
  classical
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let _ : (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure (Fin 2) :=
    rigidityConstStruct
  have hmod : (Fin 2) ⊨ rigidityHenkinTheory := by
    change (Fin 2) ⊨ (oneStepHenkinLang Language.empty).completeTheory (Fin 2)
    exact model_completeTheory
  have hinj : Function.Injective (termEvalHom rigidityHenkinTheory (Fin 2)) := fun x y hxy ↦ by
    obtain ⟨t, rfl⟩ := TermQuotModel.exists_rep x
    obtain ⟨s, rfl⟩ := TermQuotModel.exists_rep y
    apply TermQuotModel.sound
    apply Theory.Provable.ax
    change Sentence.Realize (Fin 2) ((closedTermLift t).bdEqual (closedTermLift s))
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      realize_closedTermLift, realize_closedTermLift]
    rw [termEvalHom_mk, termEvalHom_mk] at hxy
    have hv : ∀ v : Empty → Fin 2,
        t.realize (M := Fin 2) v = s.realize (M := Fin 2) v := fun _ ↦
      (congrArg (t.realize (M := Fin 2)) (Subsingleton.elim _ _)).trans
        (hxy.trans (congrArg (s.realize (M := Fin 2)) (Subsingleton.elim _ _)))
    exact hv _
  have hsurj : Function.Surjective (termEvalHom rigidityHenkinTheory (Fin 2)) := by
    intro y
    fin_cases y
    · let t₀ : (oneStepHenkinLang Language.empty).Term Empty :=
        Constants.term (L := oneStepHenkinLang Language.empty)
          (Language.empty.con (⊥ : Language.empty.BoundedFormula Empty 1))
      refine ⟨TermQuotModel.mk rigidityHenkinTheory t₀, ?_⟩
      rw [termEvalHom_mk]
      change (if (⊥ : Language.empty.BoundedFormula Empty 1) = ⊤ then (1 : Fin 2) else 0) = 0
      simp [bot_ne_top_empty_bf]
    · let t₁ : (oneStepHenkinLang Language.empty).Term Empty :=
        Constants.term (L := oneStepHenkinLang Language.empty)
          (Language.empty.con (⊤ : Language.empty.BoundedFormula Empty 1))
      refine ⟨TermQuotModel.mk rigidityHenkinTheory t₁, ?_⟩
      rw [termEvalHom_mk]
      change (if (⊤ : Language.empty.BoundedFormula Empty 1) = ⊤ then (1 : Fin 2) else 0) = 1
      simp
  exact Equiv.ofBijective (termEvalHom rigidityHenkinTheory (Fin 2)) ⟨hinj, hsurj⟩

private noncomputable def fin2UltrapowerEquiv {I : Type 0} (U : Ultrafilter I) :
    Fin 2 ≃ ((U : Filter I).Product (fun _ : I ↦ Fin 2)) := by
  let diag : Fin 2 → (U : Filter I).Product (fun _ : I ↦ Fin 2) :=
    fun x ↦ Quotient.mk _ (fun _ ↦ x)
  have hinj : Function.Injective diag := fun x y hxy ↦ by
    obtain ⟨_, h⟩ := Filter.Eventually.exists (Quotient.exact hxy)
    exact h
  have hsurj : Function.Surjective diag := fun y ↦ by
    induction y using Quotient.inductionOn with
    | h f =>
      let S₀ : Set I := {i | f i = 0}
      let S₁ : Set I := {i | f i = 1}
      have huniv : S₀ ∪ S₁ = Set.univ := by
        ext i
        change f i = 0 ∨ f i = 1 ↔ True
        simp only [iff_true]
        rcases Nat.eq_zero_or_pos (f i).val with h0 | hpos
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by omega))
      have hmem : S₀ ∈ U ∨ S₁ ∈ U := by
        rw [← Ultrafilter.union_mem_iff, huniv]
        exact U.univ_mem
      rcases hmem with h0 | h1
      · refine ⟨0, Quotient.sound' ?_⟩
        exact Filter.mem_of_superset h0 fun i hi ↦ hi.symm
      · refine ⟨1, Quotient.sound' ?_⟩
        exact Filter.mem_of_superset h1 fun i hi ↦ hi.symm
  exact Equiv.ofBijective diag ⟨hinj, hsurj⟩

/-- Index type for the nonprincipal saturated ultrapower over `Fin 2`. -/
abbrev rigiditySatIndex : Type 0 := ℕ

/-- Nonprincipal saturated ultrafilter over `rigiditySatIndex` (saturated for finite `Fin 2`). -/
noncomputable def rigiditySatUltrafilter : Ultrafilter rigiditySatIndex :=
  (hyperfilter ℕ : Ultrafilter ℕ)

private lemma rigiditySatUltrafilter_isSaturated :
    rigiditySatUltrafilter.IsSaturatedUltrapower (Fin 2) := by
  rw [Ultrafilter.isSaturatedUltrapower_iff]
  intro n F hF
  have hfin : F.Finite := Set.toFinite F
  have hne : (⋂ A ∈ hfin.toFinset, A).Nonempty :=
    hF _ (fun A hA ↦ hfin.mem_toFinset.mp hA)
  obtain ⟨a, ha⟩ := hne
  refine ⟨fun k ↦ (a k : Filter.Germ (rigiditySatUltrafilter : Filter ℕ) (Fin 2)),
    Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
  rw [Ultrafilter.const_mem_starTupleSet]
  exact Set.mem_iInter₂.mp ha A (hfin.mem_toFinset.mpr hA)

private lemma rigiditySatUltrafilter_ne_pure (n : ℕ) :
    rigiditySatUltrafilter ≠ pure n := by
  intro h
  have hmem : ({n} : Set ℕ) ∈ (rigiditySatUltrafilter : Filter ℕ) := by
    rw [h]
    exact Filter.mem_pure.mpr rfl
  have hcmem : ({n}ᶜ : Set ℕ) ∈ (rigiditySatUltrafilter : Filter ℕ) :=
    Filter.hyperfilter_le_cofinite (Set.finite_singleton n).compl_mem_cofinite
  have hempty : (∅ : Set ℕ) ∈ (rigiditySatUltrafilter : Filter ℕ) := by
    simpa only [Set.inter_compl_self] using Filter.inter_mem hmem hcmem
  exact Filter.empty_notMem _ hempty

/-- Saturated ultrapower model carrier over `Fin 2`. -/
abbrev rigidityGCarrier : Type 0 :=
  (rigiditySatUltrafilter : Filter rigiditySatIndex).Product (fun _ ↦ Fin 2)

@[instance_reducible]
private noncomputable def rigidityGConstStruct :
    (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure rigidityGCarrier := by
  classical
  exact constantsOn.structure fun φ ↦
    fin2UltrapowerEquiv rigiditySatUltrafilter
      (if φ = (⊤ : Language.empty.BoundedFormula Empty 1) then (1 : Fin 2) else 0)

private lemma rigidity_eval_eq_eta0 (t : (oneStepHenkinLang Language.empty).Term Empty) :
    let _ : Language.empty.Structure rigidityGCarrier := emptyStructure
    let _ : (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure rigidityGCarrier :=
      rigidityGConstStruct
    t.realize (M := rigidityGCarrier) Empty.elim =
      fin2UltrapowerEquiv rigiditySatUltrafilter
        (rigidityTermQuotEquivFin2 (TermQuotModel.mk rigidityHenkinTheory t)) := by
  classical
  intro inst1 inst2
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let _ : (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure (Fin 2) :=
    rigidityConstStruct
  have hterm : ∀ u : (oneStepHenkinLang Language.empty).Term Empty,
      u.realize (M := rigidityGCarrier) Empty.elim =
        fin2UltrapowerEquiv rigiditySatUltrafilter (u.realize (M := Fin 2) Empty.elim) := by
    intro u
    induction u with
    | var e => exact e.elim
    | @func n f ts =>
      cases n with
      | zero =>
        cases f with
        | inl f0 => exact Empty.elim f0
        | inr c =>
          change @Structure.funMap (oneStepHenkinLang Language.empty) rigidityGCarrier _ 0
              (Sum.inr c) default =
            fin2UltrapowerEquiv rigiditySatUltrafilter
              (@Structure.funMap (oneStepHenkinLang Language.empty) (Fin 2) _ 0
                (Sum.inr c) default)
          rfl
      | succ _ =>
        cases f with
        | inl f0 => exact Empty.elim f0
        | inr c => exact PEmpty.elim c
  rw [hterm t]
  congr 1
  have _ : (Fin 2) ⊨ rigidityHenkinTheory := by
    change (Fin 2) ⊨ (oneStepHenkinLang Language.empty).completeTheory (Fin 2)
    exact model_completeTheory
  change _ = termEvalHom rigidityHenkinTheory (Fin 2) (TermQuotModel.mk rigidityHenkinTheory t)
  rw [termEvalHom_mk]
  exact congrArg (t.realize (M := Fin 2)) (Subsingleton.elim _ _)

/-- **Refutation of 1-categorical Rigidity (Theorem 5.1 `main.tex:963-1022`,
Proposition 0.12 `main.tex:1496-1499`)**: on the 1-object full subcategory
`CompleteFin2Cat` of `ConsistentTheory`, there exist genuine Henkin and nonprincipal
saturated-ultrapower functors `F, G : CompleteFin2Cat ⥤ SameTheoryModel` with
`IsOneStepHenkinMaximal`, `CanonicalRep`, and canonical isomorphism `η : F ≅ G`
(`η.hom.app .pt ([t]) = ⟦t⟧_{G}`), yet there exists a distinct natural isomorphism `θ : F ≅ G`
(`θ.hom ≠ η.hom`). -/
theorem rigidity_1cat_false :
    ∃ (F G : CompleteFin2Cat ⥤ SameTheoryModel.{0, 0, 0})
      (instG_ext : (oneStepHenkinLang Language.empty).Structure rigidityGCarrier)
      (η θ : F ≅ G)
      (hF_eq : (F.obj .pt).model = TermQuotModel rigidityHenkinTheory)
      (hG_eq : (G.obj .pt).model = rigidityGCarrier),
      (F.obj .pt).theoryObj = completeFin2Theory.toTheoryObj ∧
      (G.obj .pt).theoryObj = completeFin2Theory.toTheoryObj ∧
      rigiditySatUltrafilter.IsSaturatedUltrapower (Fin 2) ∧
      (∀ i : rigiditySatIndex, rigiditySatUltrafilter ≠ pure i) ∧
      IsOneStepHenkinMaximal completeFin2Set rigidityHenkinTheory ∧
      @CanonicalRep (oneStepHenkinLang Language.empty) rigidityHenkinTheory rigidityGCarrier
        instG_ext ∧
      (∀ t : (oneStepHenkinLang Language.empty).Term Empty,
        cast hG_eq ((η.hom.app .pt).toFun
          (cast hF_eq.symm (TermQuotModel.mk rigidityHenkinTheory t))) =
          @Term.realize _ rigidityGCarrier instG_ext Empty Empty.elim t) ∧
      θ.hom ≠ η.hom := by
  classical
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let instF_lang : Language.empty.Structure (TermQuotModel rigidityHenkinTheory) := emptyStructure
  let instG_lang : Language.empty.Structure rigidityGCarrier := emptyStructure
  let instG_ext : (oneStepHenkinLang Language.empty).Structure rigidityGCarrier :=
    @Language.withConstantsStructure Language.empty rigidityGCarrier instG_lang _
      rigidityGConstStruct
  have hmodF : @Theory.Model Language.empty (TermQuotModel rigidityHenkinTheory) instF_lang
      completeFin2Set := by
    let e := empty_lang_hom_realize_const (TermQuotModel rigidityHenkinTheory) (Fin 2)
      rigidityTermQuotEquivFin2
    have hfin2 : @Theory.Model Language.empty (Fin 2) emptyStructure completeFin2Set :=
      model_completeTheory
    refine ⟨fun σ hσ ↦ ?_⟩
    exact (StrongHomClass.realize_sentence e σ).mpr
      (@Theory.realize_sentence_of_mem Language.empty (Fin 2) emptyStructure _ hfin2 σ hσ)
  have hmodG : @Theory.Model Language.empty rigidityGCarrier instG_lang completeFin2Set := by
    let e := empty_lang_hom_realize_const (Fin 2) rigidityGCarrier
      (fin2UltrapowerEquiv rigiditySatUltrafilter)
    have hfin2 : @Theory.Model Language.empty (Fin 2) emptyStructure completeFin2Set :=
      model_completeTheory
    refine ⟨fun σ hσ ↦ ?_⟩
    exact (StrongHomClass.realize_sentence e σ).mp
      (@Theory.realize_sentence_of_mem Language.empty (Fin 2) emptyStructure _ hfin2 σ hσ)
  have _ : Nonempty (TermQuotModel rigidityHenkinTheory) :=
    ⟨rigidityTermQuotEquivFin2.symm 0⟩
  have _ : Nonempty rigidityGCarrier :=
    ⟨fin2UltrapowerEquiv rigiditySatUltrafilter 0⟩
  let mF : SameTheoryModel.{0, 0, 0} :=
    ⟨completeFin2Theory.toTheoryObj,
      @Theory.ModelType.of Language.empty completeFin2Set
        (TermQuotModel rigidityHenkinTheory) instF_lang hmodF inferInstance⟩
  let mG : SameTheoryModel.{0, 0, 0} :=
    ⟨completeFin2Theory.toTheoryObj,
      @Theory.ModelType.of Language.empty completeFin2Set
        rigidityGCarrier instG_lang hmodG inferInstance⟩
  let F : CompleteFin2Cat ⥤ SameTheoryModel.{0, 0, 0} :=
    { obj := fun _ ↦ mF
      map := fun _ ↦ 𝟙 mF
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ (Category.comp_id (𝟙 mF)).symm }
  let G : CompleteFin2Cat ⥤ SameTheoryModel.{0, 0, 0} :=
    { obj := fun _ ↦ mG
      map := fun _ ↦ 𝟙 mG
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ (Category.comp_id (𝟙 mG)).symm }
  let ηEquiv := rigidityTermQuotEquivFin2.trans (fin2UltrapowerEquiv rigiditySatUltrafilter)
  let swapG := Equiv.swap (fin2UltrapowerEquiv rigiditySatUltrafilter 0)
    (fin2UltrapowerEquiv rigiditySatUltrafilter 1)
  let θEquiv := ηEquiv.trans swapG
  let mkHom : (e : TermQuotModel rigidityHenkinTheory ≃ rigidityGCarrier) →
      SameTheoryModelHom mF mG := fun e ↦
    { theory_eq := rfl
      toFun := e
      map_fun' := fun {_} f _ ↦ Empty.elim f
      map_rel' := fun {_} r _ _ ↦ Empty.elim r }
  let mkInv : (e : TermQuotModel rigidityHenkinTheory ≃ rigidityGCarrier) →
      SameTheoryModelHom mG mF := fun e ↦
    { theory_eq := rfl
      toFun := e.symm
      map_fun' := fun {_} f _ ↦ Empty.elim f
      map_rel' := fun {_} r _ _ ↦ Empty.elim r }
  let mkNatIso : (e : TermQuotModel rigidityHenkinTheory ≃ rigidityGCarrier) → (F ≅ G) :=
    fun e ↦
      NatIso.ofComponents (fun _ ↦ ⟨mkHom e, mkInv e,
        SameTheoryModelHom.ext fun x ↦ e.symm_apply_apply x,
        SameTheoryModelHom.ext fun y ↦ e.apply_symm_apply y⟩)
        fun _ ↦ by
          dsimp [F, G]
          rw [Category.id_comp, Category.comp_id]
  let η : F ≅ G := mkNatIso ηEquiv
  let θ : F ≅ G := mkNatIso θEquiv
  have hrep : @CanonicalRep (oneStepHenkinLang Language.empty) rigidityHenkinTheory
      rigidityGCarrier instG_ext := by
    let _ := instG_ext
    refine ⟨fun y ↦ ?_, fun t s hts ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := ηEquiv.surjective y
      obtain ⟨t, rfl⟩ := TermQuotModel.exists_rep x
      exact ⟨t, rigidity_eval_eq_eta0 t⟩
    · have heval := (rigidity_eval_eq_eta0 t).symm.trans (hts.trans (rigidity_eval_eq_eta0 s))
      exact TermQuotModel.exact (ηEquiv.injective heval)
  have hne : θ.hom ≠ η.hom := by
    intro heq
    have hcomp := congrArg (fun α : F ⟶ G ↦ (α.app .pt).toFun (rigidityTermQuotEquivFin2.symm 0))
      heq
    change swapG (fin2UltrapowerEquiv rigiditySatUltrafilter
        (rigidityTermQuotEquivFin2 (rigidityTermQuotEquivFin2.symm 0))) =
      fin2UltrapowerEquiv rigiditySatUltrafilter
        (rigidityTermQuotEquivFin2 (rigidityTermQuotEquivFin2.symm 0)) at hcomp
    simp only [Equiv.apply_symm_apply, swapG, Equiv.swap_apply_left] at hcomp
    exact Fin.zero_ne_one ((fin2UltrapowerEquiv rigiditySatUltrafilter).injective hcomp.symm)
  exact ⟨F, G, instG_ext, η, θ, rfl, rfl, rfl, rfl, rigiditySatUltrafilter_isSaturated,
    rigiditySatUltrafilter_ne_pure, rigidityHenkinTheory_isOneStepHenkinMaximal, hrep,
    fun t ↦ (rigidity_eval_eq_eta0 t).symm, hne⟩

/-- Lift a natural transformation `α : F ⟶ G` between 1-functors to a `Pseudofunctor.StrongTrans`
between their `Functor.toPseudofunctor` lifts. -/
@[expose] def natTransToStrongTrans {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (α : F ⟶ G) : F.toPseudofunctor ⟶ G.toPseudofunctor where
  app a := (α.app a.as).toLoc
  naturality {a b} f :=
    eqToIso (by
      apply Discrete.ext
      change ((F.map f.as) ≫ α.app b.as) = (α.app a.as ≫ (G.map f.as))
      exact α.naturality f.as)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- In `LocallyDiscrete C ⥤ᵖ LocallyDiscrete D`, a modification `θ' ⟶ η'` exists iff `θ'` and
`η'` agree componentwise (`(θ'.app c).as = (η'.app c).as`). -/
theorem locallyDiscrete_modification_iff {C D : Type*} [Category* C] [Category* D]
    {F' G' : LocallyDiscrete C ⥤ᵖ LocallyDiscrete D} (θ' η' : F' ⟶ G') :
    Nonempty (θ' ⟶ η') ↔ ∀ c : LocallyDiscrete C, (θ'.app c).as = (η'.app c).as := by
  constructor
  · rintro ⟨m⟩ c
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom (m.as.app c))
  · intro h
    refine ⟨⟨⟨fun c ↦ eqToHom (Discrete.ext (h c)), fun _ ↦ Subsingleton.elim _ _⟩⟩⟩

/-- **Refutation of 2-Categorical Rigidity & Homotopy Equivalence
(Theorem 5.2(iii), Lemma 0.4, Theorem 4.5 Step 5,
`main.tex:886-898, 1065-1135, 1386-1413`)**: lifting `F, G, η, θ` from
`rigidity_1cat_false` (satisfying `IsOneStepHenkinMaximal`, nonprincipal saturated ultrapower,
`CanonicalRep`, and `η.hom.app .pt ([t]) = ⟦t⟧_{G}`) via `Functor.toPseudofunctor` into
`LocallyDiscrete CompleteFin2Cat ⥤ᵖ LocallyDiscrete SameTheoryModel`, there are **zero**
modifications `θ' ⟶ η'` or `η' ⟶ θ'`, so `Hom(θ', η')` is empty (not contractible) and
`θ' ≇ η'`. -/
theorem rigidity_2cat_false :
    ∃ (F G : CompleteFin2Cat ⥤ SameTheoryModel.{0, 0, 0})
      (instG_ext : (oneStepHenkinLang Language.empty).Structure rigidityGCarrier)
      (η θ : F ≅ G)
      (hF_eq : (F.obj .pt).model = TermQuotModel rigidityHenkinTheory)
      (hG_eq : (G.obj .pt).model = rigidityGCarrier),
      let F' := F.toPseudofunctor
      let G' := G.toPseudofunctor
      let η' : F' ⟶ G' := natTransToStrongTrans η.hom
      let θ' : F' ⟶ G' := natTransToStrongTrans θ.hom
      (F.obj .pt).theoryObj = completeFin2Theory.toTheoryObj ∧
      (G.obj .pt).theoryObj = completeFin2Theory.toTheoryObj ∧
      rigiditySatUltrafilter.IsSaturatedUltrapower (Fin 2) ∧
      (∀ i : rigiditySatIndex, rigiditySatUltrafilter ≠ pure i) ∧
      IsOneStepHenkinMaximal completeFin2Set rigidityHenkinTheory ∧
      @CanonicalRep (oneStepHenkinLang Language.empty) rigidityHenkinTheory rigidityGCarrier
        instG_ext ∧
      (∀ t : (oneStepHenkinLang Language.empty).Term Empty,
        cast hG_eq ((η.hom.app .pt).toFun
          (cast hF_eq.symm (TermQuotModel.mk rigidityHenkinTheory t))) =
          @Term.realize _ rigidityGCarrier instG_ext Empty Empty.elim t) ∧
      θ.hom ≠ η.hom ∧
      IsEmpty (θ' ⟶ η') ∧ IsEmpty (η' ⟶ θ') ∧ ¬ Nonempty (θ' ≅ η') := by
  obtain ⟨F, G, instG_ext, η, θ, hF_eq, hG_eq, hFT, hGT, hsat, hnonp, hmax, hrep, heta, hne⟩ :=
    rigidity_1cat_false
  refine ⟨F, G, instG_ext, η, θ, hF_eq, hG_eq, hFT, hGT, hsat, hnonp, hmax, hrep, heta, hne,
    ⟨fun m ↦ hne ?_⟩, ⟨fun m ↦ hne ?_⟩, ?_⟩
  · ext c
    cases c
    exact (locallyDiscrete_modification_iff (natTransToStrongTrans θ.hom)
      (natTransToStrongTrans η.hom)).mp ⟨m⟩ ⟨.pt⟩
  · ext c
    cases c
    exact ((locallyDiscrete_modification_iff (natTransToStrongTrans η.hom)
      (natTransToStrongTrans θ.hom)).mp ⟨m⟩ ⟨.pt⟩).symm
  · rintro ⟨iso⟩
    exact hne (by
      ext c
      cases c
      exact (locallyDiscrete_modification_iff (natTransToStrongTrans θ.hom)
        (natTransToStrongTrans η.hom)).mp ⟨iso.hom⟩ ⟨.pt⟩)

end RigidityRefutations

/-! ### 3. Section 6.1 Examples: Peano Arithmetic and Zermelo-Fraenkel Set Theory -/

section PeanoAndZFExamples

private lemma card_le_ultrapower {I M : Type u} (U : Ultrafilter I) :
    #M ≤ #((U : Filter I).Product (fun _ : I ↦ M)) := by
  have hinj : Function.Injective (fun x : M ↦
      (Quotient.mk _ (fun _ : I ↦ x) : (U : Filter I).Product (fun _ : I ↦ M))) := by
    intro x y hxy
    obtain ⟨_, hxy'⟩ := (Quotient.exact hxy : ∀ᶠ _ : I in (U : Filter I), x = y).exists
    exact hxy'
  exact Cardinal.mk_le_of_injective hinj

/-- **Section 6.1 Example 1 (Example 0.14,
`main.tex:1151-1174, 1512-1523`) — sound core**: both `peanoTheory` and `trueArithmetic` are
syntactically consistent, `ℕ` models both, `peanoTheory ⊆ trueArithmetic`, and `trueArithmetic`
is complete and maximal. -/
theorem pa_consistent_and_sound :
    (¬ Theory.Provable FirstOrder.Arithmetic.peanoTheory (⊥ : Language.arithmetic.Sentence)) ∧
    (¬ Theory.Provable FirstOrder.Arithmetic.trueArithmetic (⊥ : Language.arithmetic.Sentence)) ∧
    FirstOrder.Arithmetic.peanoTheory ⊆ FirstOrder.Arithmetic.trueArithmetic ∧
    FirstOrder.Arithmetic.trueArithmetic.IsComplete ∧
    FirstOrder.Arithmetic.trueArithmetic.IsMaximal ∧
    (ℕ ⊨ FirstOrder.Arithmetic.peanoTheory) ∧
    (ℕ ⊨ FirstOrder.Arithmetic.trueArithmetic) :=
  ⟨fun hbot ↦ (Theory.Provable.models hbot).realize_sentence ℕ,
   fun hbot ↦ (Theory.Provable.models hbot).realize_sentence ℕ,
   FirstOrder.Arithmetic.peanoTheory_subset_trueArithmetic,
   FirstOrder.Arithmetic.trueArithmetic_isComplete,
   FirstOrder.Arithmetic.trueArithmetic_isMaximal,
   inferInstance, inferInstance⟩

/-- **Section 6.1 Example 1 (Example 0.14,
`main.tex:1173, 1512-1523`) — refutation of `G(PA)` uniqueness**: `peanoTheory` and
`trueArithmetic` admit a countable nonstandard model not isomorphic to `ℕ`, the uncountable
nonprincipal ultrapower `(hyperfilter ℕ).Product ℕ` not isomorphic to `ℕ`, and two saturated
ultrapowers of `peanoTheory` of strictly different cardinalities; neither theory is
`ℵ₀`-categorical. -/
theorem pa_compactness_models_not_unique :
    (∃ (M : Type 0) (_ : Language.arithmetic.Structure M)
      (_ : M ⊨ FirstOrder.Arithmetic.trueArithmetic),
      Countable M ∧ M ⊨ FirstOrder.Arithmetic.peanoTheory ∧
        IsEmpty (ℕ ≃[Language.arithmetic] M)) ∧
    (((((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) ⊨
        FirstOrder.Arithmetic.peanoTheory) ∧
      Uncountable (((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) ∧
      IsEmpty (ℕ ≃[Language.arithmetic]
        (((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)))) ∧
    (¬ (Cardinal.aleph0 : Cardinal.{0}).Categorical FirstOrder.Arithmetic.peanoTheory) ∧
    (¬ (Cardinal.aleph0 : Cardinal.{0}).Categorical FirstOrder.Arithmetic.trueArithmetic) ∧
    ∃ (I₁ I₂ : Type 0) (U₁ : Ultrafilter I₁) (U₂ : Ultrafilter I₂)
      (N₁ N₂ : Type 0) (_ : Nonempty N₁) (_ : Nonempty N₂)
      (_ : Language.arithmetic.Structure N₁) (_ : Language.arithmetic.Structure N₂),
      U₁.IsSaturatedUltrapower N₁ ∧ U₂.IsSaturatedUltrapower N₂ ∧
      ((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ⊨ FirstOrder.Arithmetic.peanoTheory ∧
      ((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ⊨ FirstOrder.Arithmetic.peanoTheory ∧
      #((U₁ : Filter I₁).Product (fun _ ↦ N₁)) < #((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ∧
      IsEmpty (((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ≃[Language.arithmetic]
        ((U₂ : Filter I₂).Product (fun _ ↦ N₂))) := by
  obtain ⟨M, instM, hM_true, hM_cnt, _, _, _, hM_empty, _⟩ :=
    FirstOrder.Arithmetic.exists_countable_nonstandard_model_trueArithmetic
  have hM_pa : @Theory.Model Language.arithmetic M instM FirstOrder.Arithmetic.peanoTheory :=
    @FirstOrder.Arithmetic.instModelsPeanoOfModelsTrueArithmetic M instM hM_true
  obtain ⟨hP_true, hP_empty⟩ := trueArithmetic_nat_not_equiv_hyperfilter_ultrapower
  have hP_pa : (((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) ⊨
      FirstOrder.Arithmetic.peanoTheory :=
    FirstOrder.Arithmetic.instModelsPeanoOfModelsTrueArithmetic _
  obtain ⟨I₁, I₂, U₁, U₂, N₁, N₂, hne1, hne2, inst1, inst2, hsat1, hsat2, ht1, ht2, hlt, hemp⟩ :=
    compactness_saturated_ultrapowers_not_unique_complete
  refine ⟨⟨M, instM, hM_true, hM_cnt, hM_pa, hM_empty⟩,
    ⟨hP_pa, hyperfilter_nat_uncountable, hP_empty⟩,
    FirstOrder.Arithmetic.not_aleph0_categorical_peanoTheory,
    FirstOrder.Arithmetic.not_aleph0_categorical_trueArithmetic,
    I₁, I₂, U₁, U₂, N₁, N₂, hne1, hne2, inst1, inst2, hsat1, hsat2,
    @Theory.Model.mono _ _ _ _ _ ht1 FirstOrder.Arithmetic.peanoTheory_subset_trueArithmetic,
    @Theory.Model.mono _ _ _ _ _ ht2 FirstOrder.Arithmetic.peanoTheory_subset_trueArithmetic,
    hlt, hemp⟩

/-- **Section 6.1 Example 1 (Example 0.14, `main.tex:1166-1174, 1512-1523`) —
refutation of `F(PA) ≃ G(PA)`**: for any extension `Tstar` over any language `Lstar`, a saturated
ultrapower model `M_sat` of `peanoTheory` strictly exceeds `TermQuotModel Tstar` in cardinality and
fails `CanonicalRep Tstar M_sat`; moreover, for `oneStepHenkinLang Language.arithmetic`,
`TermQuotModel Tstar` is countable and therefore not isomorphic to `(hyperfilter ℕ).Product ℕ`. -/
theorem pa_canonical_representation_false {Lstar : Language.{u, v}} (Tstar : Lstar.Theory) :
    (∃ (M : Type u) (_ : Language.arithmetic.Structure M) (_ : Nonempty M)
      (I : Type u) (U : Ultrafilter I),
      let M_sat := (U : Filter I).Product (fun _ : I ↦ M)
      U.IsSaturatedUltrapower M ∧ M_sat ⊨ FirstOrder.Arithmetic.peanoTheory ∧
        Cardinal.lift.{u, u} #(TermQuotModel Tstar) < Cardinal.lift.{u, u} #M_sat ∧
        IsEmpty (TermQuotModel Tstar ≃ M_sat) ∧
        ∀ (_ : Lstar.Structure M_sat), ¬ CanonicalRep Tstar M_sat) ∧
    ∀ (T_henk : (oneStepHenkinLang Language.arithmetic).Theory),
      Countable (TermQuotModel T_henk) ∧
      IsEmpty (TermQuotModel T_henk ≃
        ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) := by
  refine ⟨canonical_representation_infinite_theory_false FirstOrder.Arithmetic.peanoTheory ℕ Tstar,
    fun T_henk ↦ ?_⟩
  have _ : Countable (Language.arithmetic.BoundedFormula Empty 1) :=
    Function.Injective.countable
      (f := fun φ : Language.arithmetic.BoundedFormula Empty 1 ↦
        (⟨1, φ⟩ : Σ n, Language.arithmetic.BoundedFormula Empty n))
      sigma_mk_injective
  have h := canonical_representation_hyperfilter_nat_false T_henk
  exact ⟨h.1, h.2.2⟩

/-- Syntactic first-order Zermelo–Fraenkel set theory (`ZF`) in `Language.setTheory`:
Extensionality, Empty Set, Pairing, Union, Foundation, Powerset, Infinity, and the full first-order
Separation and Replacement axiom schemas (omitting Choice). -/
def zfTheory : Language.setTheory.Theory :=
  ({FirstOrder.SetTheory.ZFC.zfcExtensionality,
    FirstOrder.SetTheory.ZFC.zfcEmptySet,
    FirstOrder.SetTheory.ZFC.zfcPairing,
    FirstOrder.SetTheory.ZFC.zfcUnion,
    FirstOrder.SetTheory.ZFC.zfcFoundation,
    FirstOrder.SetTheory.ZFC.zfcPowerset,
    FirstOrder.SetTheory.ZFC.zfcInfinity} : Set Language.setTheory.Sentence) ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
      σ = FirstOrder.SetTheory.ZFC.zfcSeparationSentence k φ} ∪
    {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
      σ = FirstOrder.SetTheory.ZFC.zfcReplacementSentence k φ}

/-- Definitional unfolding of `zfTheory`. -/
theorem zfTheory_def :
    zfTheory =
      ({FirstOrder.SetTheory.ZFC.zfcExtensionality,
        FirstOrder.SetTheory.ZFC.zfcEmptySet,
        FirstOrder.SetTheory.ZFC.zfcPairing,
        FirstOrder.SetTheory.ZFC.zfcUnion,
        FirstOrder.SetTheory.ZFC.zfcFoundation,
        FirstOrder.SetTheory.ZFC.zfcPowerset,
        FirstOrder.SetTheory.ZFC.zfcInfinity} : Set Language.setTheory.Sentence) ∪
        {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 2)),
          σ = FirstOrder.SetTheory.ZFC.zfcSeparationSentence k φ} ∪
        {σ | ∃ (k : ℕ) (φ : Language.setTheory.BoundedFormula Empty (k + 3)),
          σ = FirstOrder.SetTheory.ZFC.zfcReplacementSentence k φ} := by rfl

/-- Syntactic first-order `ZF` (`zfTheory`) is a subtheory of `FirstOrder.SetTheory.ZFC.zfcTheory`.
-/
theorem zfTheory_subset_zfcTheory : zfTheory ⊆ FirstOrder.SetTheory.ZFC.zfcTheory := by
  intro σ hσ
  rw [FirstOrder.SetTheory.ZFC.mem_zfcTheory_iff]
  rcases hσ with (h7 | ⟨k, φ, rfl⟩) | ⟨k, φ, rfl⟩
  · rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inl ⟨k, φ, rfl⟩)
  · exact Or.inr (Or.inr ⟨k, φ, rfl⟩)

private lemma zfcPairFormula_zfset_iff (a b p : ZFSet.{u}) :
    FirstOrder.SetTheory.zfcPairFormula.Realize Empty.elim ![a, b, p] ↔ p = ZFSet.pair a b := by
  rw [FirstOrder.SetTheory.realize_zfcPairFormula_iff]
  simp only [ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s = ({a} : ZFSet.{u}) := ZFSet.ext fun w ↦ (hs w).trans ZFSet.mem_singleton.symm
    have ht_eq : t = ({a, b} : ZFSet.{u}) := ZFSet.ext fun w ↦ (ht w).trans ZFSet.mem_pair.symm
    subst hs_eq ht_eq
    exact ZFSet.ext fun w ↦ (hp w).trans ZFSet.mem_pair.symm
  · rintro rfl
    exact ⟨{a}, {a, b}, fun _ ↦ ZFSet.mem_singleton, fun _ ↦ ZFSet.mem_pair,
      fun _ ↦ ZFSet.mem_pair⟩

/-- The ambient set-theoretic universe `ZFSet.{u}` models every sentence of first-order `ZFC`
(`FirstOrder.SetTheory.ZFC.zfcTheory`). -/
theorem zfset_models_zfcTheory : ZFSet.{u} ⊨ FirstOrder.SetTheory.ZFC.zfcTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  rw [FirstOrder.SetTheory.ZFC.mem_zfcTheory_iff] at hσ
  rcases hσ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, φ, rfl⟩ | ⟨k, φ, rfl⟩
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcExtensionality_iff]
    intro x y hxy
    exact ZFSet.ext fun z ↦ hxy z
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcEmptySet_iff]
    exact ⟨∅, ZFSet.notMem_empty⟩
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcPairing_iff]
    intro x y
    exact ⟨{x, y}, fun _ ↦ ZFSet.mem_pair⟩
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcUnion_iff]
    intro x
    exact ⟨⋃₀ x, fun _ ↦ ZFSet.mem_sUnion⟩
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcFoundation_iff]
    intro x ⟨y₀, hy₀⟩
    let S : Set ZFSet.{u} := {y : ZFSet.{u} | y ∈ x}
    have hS : S.Nonempty := ⟨y₀, hy₀⟩
    refine ⟨ZFSet.mem_wf.min S hS, ZFSet.mem_wf.min_mem S hS, fun z hzm hzx ↦ ?_⟩
    exact ZFSet.mem_wf.not_lt_min S hzx hzm
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcPowerset_iff]
    intro x
    exact ⟨x.powerset, fun z ↦ by
      simp only [ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
        ZFSet.mem_powerset, ZFSet.subset_def]⟩
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcInfinity_iff]
    refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun z ↦ ZFSet.notMem_empty z⟩, fun x hx ↦ ?_⟩
    exact ⟨insert x x, ZFSet.omega_succ hx, fun z ↦ by
      simp only [ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
        ZFSet.mem_insert_iff, or_comm]⟩
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcChoice_iff]
    intro x hx
    let c : ZFSet.{u} → ZFSet.{u} := fun y ↦
      @dite _ (∃ z : ZFSet.{u}, z ∈ y) (Classical.dec _) (fun h ↦ Classical.choose h) (fun _ ↦ ∅)
    have hc : ∀ y : ZFSet.{u}, y ∈ x → c y ∈ y := fun y hyx ↦ by
      have hex : ∃ z : ZFSet.{u}, z ∈ y := hx y hyx
      simpa [c, dite_eq_left hex] using Classical.choose_spec hex
    let mkPair : ZFSet.{u} → ZFSet.{u} := fun y ↦ ZFSet.pair y (c y)
    let f : ZFSet.{u} := @ZFSet.image mkPair (Classical.allZFSetDefinable _) x
    refine ⟨f, ?_, ?_, ?_⟩
    · intro p hpf
      obtain ⟨y, hyx, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hpf
      exact ⟨y, hyx, c y, hc y hyx, (zfcPairFormula_zfset_iff y (c y) (mkPair y)).mpr rfl⟩
    · intro y hyx
      exact ⟨c y, hc y hyx, mkPair y,
        (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mpr ⟨y, hyx, rfl⟩,
        (zfcPairFormula_zfset_iff y (c y) (mkPair y)).mpr rfl⟩
    · intro y z₁ z₂ p₁ p₂ hp₁f hp₂f h1 h2
      have heq1 := (zfcPairFormula_zfset_iff y z₁ p₁).mp h1
      have heq2 := (zfcPairFormula_zfset_iff y z₂ p₂).mp h2
      obtain ⟨y₁, -, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hp₁f
      obtain ⟨y₂, -, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hp₂f
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq1.symm
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq2.symm
      rfl
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcSeparationSentence_iff]
    intro p a
    refine ⟨a.sep (fun z ↦ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p a) z)), fun z ↦ ?_⟩
    simp [ZFSet.mem_sep]
  · rw [FirstOrder.SetTheory.ZFC.realize_zfcReplacementSentence_iff]
    intro p a hfun
    let dom : ZFSet.{u} := a.sep fun x ↦ ∃ y : ZFSet.{u},
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y)
    let g : ZFSet.{u} → ZFSet.{u} := fun x ↦
      @dite _ (∃ y : ZFSet.{u}, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y))
        (Classical.dec _) (fun h ↦ Classical.choose h) (fun _ ↦ ∅)
    refine ⟨@ZFSet.image g (Classical.allZFSetDefinable _) dom, fun y ↦ ?_⟩
    simp only [ZFSet.relMap_setTheory_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [@ZFSet.mem_image g (Classical.allZFSetDefinable _)]
    constructor
    · rintro ⟨x, hxdom, hgxy⟩
      obtain ⟨hxa, hex⟩ := ZFSet.mem_sep.mp hxdom
      have hch : Classical.choose hex = y := by simpa [g, dite_eq_left hex] using hgxy
      exact ⟨x, hxa, hch ▸ Classical.choose_spec hex⟩
    · rintro ⟨x, hxa, hφ⟩
      have hex : ∃ y' : ZFSet.{u},
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y') := ⟨y, hφ⟩
      refine ⟨x, ZFSet.mem_sep.mpr ⟨hxa, hex⟩, ?_⟩
      have heq : Classical.choose hex = y :=
        hfun x hxa (Classical.choose hex) y (Classical.choose_spec hex) hφ
      simpa [g, dite_eq_left hex] using heq

/-- The ambient set-theoretic universe `ZFSet.{u}` models syntactic first-order `ZF` (`zfTheory`).
-/
theorem zfset_models_zfTheory : ZFSet.{u} ⊨ zfTheory :=
  Theory.Model.mono zfset_models_zfcTheory zfTheory_subset_zfcTheory

/-- First-order `ZFC` is contained in the complete theory of `ZFSet.{0}`. -/
theorem zfcTheory_subset_completeTheory_zfset :
    FirstOrder.SetTheory.ZFC.zfcTheory ⊆ Language.setTheory.completeTheory ZFSet.{0} := by
  have : ZFSet.{0} ⊨ FirstOrder.SetTheory.ZFC.zfcTheory := zfset_models_zfcTheory
  exact fun _ hσ ↦ Theory.realize_sentence_of_mem FirstOrder.SetTheory.ZFC.zfcTheory hσ

/-- Syntactic first-order `ZF` (`zfTheory`) is contained in the complete theory of `ZFSet.{0}`. -/
theorem zfTheory_subset_completeTheory_zfset :
    zfTheory ⊆ Language.setTheory.completeTheory ZFSet.{0} :=
  zfTheory_subset_zfcTheory.trans zfcTheory_subset_completeTheory_zfset

/-- **Section 6.1 Example 2 (Section "Models of ZF", `main.tex:1176-1199, 1537-1556`) — sound
core**: syntactic first-order `ZF` (`zfTheory`) and `ZFC` (`FirstOrder.SetTheory.ZFC.zfcTheory`)
are syntactically consistent and satisfiable, embed into the complete maximal consistent theory
`T_ZF_comp := Language.setTheory.completeTheory ZFSet.{0}`, are modeled by `ZFSet.{0}` and by
the von Neumann stage `V_ Ordinal.univ` (which also satisfies `ZFSet.SatisfiesZFC`), and admit a
countable transitive elementary submodel `M_cnt.toSubstructure` modeling `zfTheory`, `zfcTheory`,
and `T_ZF_comp`. -/
theorem zf_theory_consistent_and_zfc_vonNeumann :
    let T_ZF := zfTheory
    let T_ZFC := FirstOrder.SetTheory.ZFC.zfcTheory
    let T_ZF_comp := Language.setTheory.completeTheory ZFSet.{0}
    T_ZF ⊆ T_ZFC ∧
    T_ZF ⊆ T_ZF_comp ∧
    T_ZFC ⊆ T_ZF_comp ∧
    (¬ Theory.Provable T_ZF (⊥ : Language.setTheory.Sentence)) ∧
    T_ZF.IsSatisfiable ∧
    (¬ Theory.Provable T_ZFC (⊥ : Language.setTheory.Sentence)) ∧
    T_ZFC.IsSatisfiable ∧
    (¬ Theory.Provable T_ZF_comp (⊥ : Language.setTheory.Sentence)) ∧
    T_ZF_comp.IsComplete ∧ T_ZF_comp.IsMaximal ∧
    (ZFSet.{0} ⊨ T_ZF) ∧ (ZFSet.{0} ⊨ T_ZFC) ∧
    ZFSet.SatisfiesZFC (V_ Ordinal.univ.{u, u + 1}) ∧
    ((V_ Ordinal.univ.{u, u + 1}).toSubstructure ⊨ T_ZFC) ∧
    ((V_ Ordinal.univ.{u, u + 1}).toSubstructure ⊨ T_ZF) ∧
    ∃ M_cnt : ZFSet.{0}, M_cnt.IsTransitive ∧
      M_cnt.toSubstructure ⊨ T_ZF ∧ M_cnt.toSubstructure ⊨ T_ZFC ∧
      M_cnt.toSubstructure ⊨ T_ZF_comp ∧ Countable M_cnt.toSubstructure ∧
      (M_cnt.toSubstructure ≅[Language.setTheory] ZFSet.{0}) := by
  intro T_ZF T_ZFC T_ZF_comp
  have : ZFSet.{0} ⊨ T_ZFC := zfset_models_zfcTheory
  have : ZFSet.{0} ⊨ T_ZF := zfset_models_zfTheory
  have hcons_comp : ¬ Theory.Provable T_ZF_comp (⊥ : Language.setTheory.Sentence) := fun hbot ↦
    (Theory.Provable.models hbot).realize_sentence ZFSet.{0}
  have hcons_zfc : ¬ Theory.Provable T_ZFC (⊥ : Language.setTheory.Sentence) := fun hbot ↦
    (Theory.Provable.models hbot).realize_sentence ZFSet.{0}
  have hcons_zf : ¬ Theory.Provable T_ZF (⊥ : Language.setTheory.Sentence) := fun hbot ↦
    (Theory.Provable.models hbot).realize_sentence ZFSet.{0}
  have hv_zfc : (V_ Ordinal.univ.{u, u + 1}).toSubstructure ⊨ T_ZFC :=
    (ZFSet.satisfiesZFC_iff_models_zfcTheory _).mp ZFSet.satisfiesZFC_vonNeumann_univ
  have hv_zf : (V_ Ordinal.univ.{u, u + 1}).toSubstructure ⊨ T_ZF :=
    Theory.Model.mono hv_zfc zfTheory_subset_zfcTheory
  obtain ⟨M_cnt, htrans, hcard, _, hel⟩ :=
    ZFSet.exists_countable_transitive_elementarilyEquivalent.{0}
  have hM_comp : M_cnt.toSubstructure ⊨ T_ZF_comp := by
    refine ⟨fun σ hσ ↦ ?_⟩
    exact (hel.realize_sentence σ).mpr hσ
  have hM_zfc : M_cnt.toSubstructure ⊨ T_ZFC :=
    Theory.Model.mono hM_comp zfcTheory_subset_completeTheory_zfset
  have hM_zf : M_cnt.toSubstructure ⊨ T_ZF :=
    Theory.Model.mono hM_zfc zfTheory_subset_zfcTheory
  have hcnt : Countable M_cnt.toSubstructure := by
    rw [← Cardinal.mk_le_aleph0_iff, ZFSet.cardinalMk_toSubstructure, hcard]
    simp
  refine ⟨zfTheory_subset_zfcTheory, zfTheory_subset_completeTheory_zfset,
    zfcTheory_subset_completeTheory_zfset, hcons_zf,
    (Theory.isSatisfiable_iff_not_provable_bot T_ZF).mpr hcons_zf,
    hcons_zfc, (Theory.isSatisfiable_iff_not_provable_bot T_ZFC).mpr hcons_zfc, hcons_comp,
    completeTheory.isComplete Language.setTheory ZFSet.{0},
    completeTheory.isMaximal Language.setTheory ZFSet.{0},
    zfset_models_zfTheory, zfset_models_zfcTheory,
    ZFSet.satisfiesZFC_vonNeumann_univ, hv_zfc, hv_zf,
    M_cnt, htrans, hM_zf, hM_zfc, hM_comp, hcnt, hel⟩

/-- **Section 6.1 Example 2 (Section "Models of ZF", `main.tex:1190, 1549-1550`) — refutation of
`G(ZF)` uniqueness**: syntactic first-order `zfTheory` (and `zfcTheory`, and even the complete
theory `Language.setTheory.completeTheory ZFSet.{0}`) admits both a countable transitive model
`M_cnt.toSubstructure` and an uncountable saturated ultrapower `M_big`, as well as two saturated
ultrapowers `M₁, M₂` of strictly different cardinalities. -/
theorem zf_compactness_models_not_unique :
    let T_ZF := zfTheory
    let T_ZFC := FirstOrder.SetTheory.ZFC.zfcTheory
    let T_ZF_comp := Language.setTheory.completeTheory ZFSet.{0}
    (∃ (M_cnt : ZFSet.{0}) (M_big : Type 1) (_ : Language.setTheory.Structure M_big)
      (_ : Nonempty M_big) (I : Type 1) (U : Ultrafilter I),
      M_cnt.IsTransitive ∧ M_cnt.toSubstructure ⊨ T_ZF ∧ M_cnt.toSubstructure ⊨ T_ZFC ∧
      M_cnt.toSubstructure ⊨ T_ZF_comp ∧ Countable M_cnt.toSubstructure ∧
      U.IsSaturatedUltrapower M_big ∧
      ((U : Filter I).Product (fun _ ↦ M_big)) ⊨ T_ZF ∧
      ((U : Filter I).Product (fun _ ↦ M_big)) ⊨ T_ZFC ∧
      ((U : Filter I).Product (fun _ ↦ M_big)) ⊨ T_ZF_comp ∧
      Uncountable ((U : Filter I).Product (fun _ ↦ M_big)) ∧
      IsEmpty (M_cnt.toSubstructure ≃[Language.setTheory]
        ((U : Filter I).Product (fun _ ↦ M_big)))) ∧
    (∃ (N₁ N₂ : Type 1) (_ : Nonempty N₁) (_ : Nonempty N₂)
      (_ : Language.setTheory.Structure N₁) (_ : Language.setTheory.Structure N₂)
      (I₁ I₂ : Type 1) (U₁ : Ultrafilter I₁) (U₂ : Ultrafilter I₂),
      U₁.IsSaturatedUltrapower N₁ ∧ U₂.IsSaturatedUltrapower N₂ ∧
      ((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ⊨ T_ZF ∧
      ((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ⊨ T_ZFC ∧
      ((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ⊨ T_ZF_comp ∧
      ((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ⊨ T_ZF ∧
      ((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ⊨ T_ZFC ∧
      ((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ⊨ T_ZF_comp ∧
      #((U₁ : Filter I₁).Product (fun _ ↦ N₁)) < #((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ∧
      IsEmpty (((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ≃[Language.setTheory]
        ((U₂ : Filter I₂).Product (fun _ ↦ N₂)))) := by
  intro T_ZF T_ZFC T_ZF_comp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, M_cnt, htrans, hM_zf, hM_zfc, hM_comp,
    hcnt, _⟩ := zf_theory_consistent_and_zfc_vonNeumann.{0}
  obtain ⟨M_big, hcard_big⟩ :=
    Theory.exists_large_model_of_infinite_model T_ZF_comp (Order.succ ℵ₀ : Cardinal.{1}) ZFSet.{0}
  rw [Cardinal.lift_id] at hcard_big
  let U := Ultrafilter.saturatedUltrafilter (M_big : Type 1)
  let M_sat := (U : Filter (Ultrafilter.SaturatedIndex (M_big : Type 1))).Product
    (fun _ ↦ (M_big : Type 1))
  have hMsat_comp : M_sat ⊨ T_ZF_comp := ultrapower_models_theory U M_big.is_model
  have hMsat_zfc : M_sat ⊨ T_ZFC :=
    Theory.Model.mono hMsat_comp zfcTheory_subset_completeTheory_zfset
  have hMsat_zf : M_sat ⊨ T_ZF := Theory.Model.mono hMsat_zfc zfTheory_subset_zfcTheory
  have hunc : Uncountable M_sat := by
    rw [← Cardinal.aleph0_lt_mk_iff]
    exact (Order.lt_succ (ℵ₀ : Cardinal.{1})).trans_le
      (hcard_big.trans (card_le_ultrapower U))
  have hemp1 : IsEmpty (M_cnt.toSubstructure ≃[Language.setTheory] M_sat) := ⟨fun e ↦ by
    have hcntSat : Countable M_sat := e.symm.toEquiv.injective.countable
    exact not_countable_iff.mpr hunc hcntSat⟩
  let U₁ := Ultrafilter.saturatedUltrafilter ZFSet.{0}
  let M₁ := (U₁ : Filter (Ultrafilter.SaturatedIndex ZFSet.{0})).Product (fun _ ↦ ZFSet.{0})
  have hM1_comp : M₁ ⊨ T_ZF_comp := ultrapower_models_theory U₁ model_completeTheory
  have hM1_zfc : M₁ ⊨ T_ZFC := Theory.Model.mono hM1_comp zfcTheory_subset_completeTheory_zfset
  have hM1_zf : M₁ ⊨ T_ZF := Theory.Model.mono hM1_zfc zfTheory_subset_zfcTheory
  let κ₂ : Cardinal.{1} := Order.succ #M₁
  obtain ⟨N₂, hcardN₂⟩ := Theory.exists_large_model_of_infinite_model T_ZF_comp κ₂ ZFSet.{0}
  rw [Cardinal.lift_id] at hcardN₂
  let U₂ := Ultrafilter.saturatedUltrafilter (N₂ : Type 1)
  let M₂ := (U₂ : Filter (Ultrafilter.SaturatedIndex (N₂ : Type 1))).Product
    (fun _ ↦ (N₂ : Type 1))
  have hM2_comp : M₂ ⊨ T_ZF_comp := ultrapower_models_theory U₂ N₂.is_model
  have hM2_zfc : M₂ ⊨ T_ZFC := Theory.Model.mono hM2_comp zfcTheory_subset_completeTheory_zfset
  have hM2_zf : M₂ ⊨ T_ZF := Theory.Model.mono hM2_zfc zfTheory_subset_zfcTheory
  have hlt : #M₁ < #M₂ :=
    (Order.lt_succ #M₁).trans_le (hcardN₂.trans (card_le_ultrapower U₂))
  refine ⟨⟨M_cnt, M_big, M_big.struc, inferInstance, Ultrafilter.SaturatedIndex (M_big : Type 1),
      U, htrans, hM_zf, hM_zfc, hM_comp, hcnt,
      Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter (M_big : Type 1),
      hMsat_zf, hMsat_zfc, hMsat_comp, hunc, hemp1⟩,
    ⟨ZFSet.{0}, N₂, inferInstance, inferInstance, inferInstance, N₂.struc,
      Ultrafilter.SaturatedIndex ZFSet.{0}, Ultrafilter.SaturatedIndex (N₂ : Type 1), U₁, U₂,
      Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter ZFSet.{0},
      Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter (N₂ : Type 1),
      hM1_zf, hM1_zfc, hM1_comp, hM2_zf, hM2_zfc, hM2_comp, hlt,
      ⟨fun e ↦ hlt.ne (Cardinal.mk_congr e.toEquiv)⟩⟩⟩

/-- **Section 6.1 Example 2 (Section "Models of ZF", `main.tex:1198, 1552-1554`) — refutation of
`F(ZF) ≃ G(ZF)`**: for syntactic `zfTheory` (and `zfcTheory`, and `completeTheory ZFSet.{0}`) and
**any** extended language `Lstar` and theory `Tstar`, there exists a saturated ultrapower
`M_sat` modeling `zfTheory` (and `zfcTheory` and `completeTheory ZFSet.{0}`) strictly larger than
`TermQuotModel Tstar` in cardinality, non-isomorphic to `TermQuotModel Tstar`, and failing
`CanonicalRep Tstar M_sat`. -/
theorem zf_canonical_representation_false {Lstar : Language.{u, v}} (Tstar : Lstar.Theory) :
    let T_ZF := zfTheory
    let T_ZFC := FirstOrder.SetTheory.ZFC.zfcTheory
    let T_ZF_comp := Language.setTheory.completeTheory ZFSet.{0}
    ∃ (M : Type u) (_ : Language.setTheory.Structure M) (_ : Nonempty M)
      (I : Type u) (U : Ultrafilter I),
      let M_sat := (U : Filter I).Product (fun _ : I ↦ M)
      U.IsSaturatedUltrapower M ∧ M_sat ⊨ T_ZF ∧ M_sat ⊨ T_ZFC ∧ M_sat ⊨ T_ZF_comp ∧
        Cardinal.lift.{u, u} #(TermQuotModel Tstar) < Cardinal.lift.{u, u} #M_sat ∧
        IsEmpty (TermQuotModel Tstar ≃ M_sat) ∧
        ∀ (_ : Lstar.Structure M_sat), ¬ CanonicalRep Tstar M_sat := by
  intro T_ZF T_ZFC T_ZF_comp
  obtain ⟨M, instM, hneM, I, U, hsat, hcomp, hlt, hemp, hnorep⟩ :=
    canonical_representation_infinite_theory_false T_ZF_comp ZFSet.{0} Tstar
  have hzfc : ((U : Filter I).Product (fun _ : I ↦ M)) ⊨ T_ZFC :=
    Theory.Model.mono hcomp zfcTheory_subset_completeTheory_zfset
  have hzf : ((U : Filter I).Product (fun _ : I ↦ M)) ⊨ T_ZF :=
    Theory.Model.mono hzfc zfTheory_subset_zfcTheory
  exact ⟨M, instM, hneM, I, U, hsat, hzf, hzfc, hcomp, hlt, hemp, hnorep⟩

end PeanoAndZFExamples

end Papers.arxiv_2504_03797
