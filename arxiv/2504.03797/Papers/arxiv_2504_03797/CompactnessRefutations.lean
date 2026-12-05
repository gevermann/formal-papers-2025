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

public import PaperLib.ModelTheory.Arithmetic.NonstandardModel
public import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
public import Papers.arxiv_2504_03797.HenkinRefutations

/-!
# Compactness, Ultrapowers, Evaluation Maps, and Canonical Representation (`arXiv:2504.03797v1`)

This module formalizes Sections 3.2 and 4 (plus the corresponding Appendix definitions/lemmas) of
`arXiv:2504.03797v1` on canonical `Mathlib` and `PaperLib` carriers, separating the valid
conditional theorems from the claims refuted on canonical first-order theories:

1. **Compactness and saturated ultrapowers (`\label{def:compactness-construction}`,
   `main.tex:559-581`, `1431-1438`)**:
   - `compactness_ultraproduct_model` proves that every finitely satisfiable theory `T` is modeled
     by the ultraproduct along `Ultrafilter.directedUltrafilter T` via Łoś's theorem.
   - `ultrapower_models_theory` and `saturated_ultrapower_model_exists` build saturated ultrapower
     models via `Ultrafilter.saturatedUltrafilter`.
2. **Refutation of uniqueness of `G(T)` (`\label{lem:compactness-model}`, `main.tex:185, 494,
   577-580, 1397-1403, 1437`)**:
   - `compactness_model_not_unique_incomplete` produces non-isomorphic saturated ultrapowers for
     `T = ∅` over `Language.empty`.
   - `compactness_saturated_ultrapowers_not_unique_complete` constructs two saturated ultrapowers
     of the complete countable-language theory `FirstOrder.Arithmetic.trueArithmetic` of strictly
     different cardinalities (`IsEmpty (M₁ ≃[Language.arithmetic] M₂)`).
   - `trueArithmetic_nat_not_equiv_hyperfilter_ultrapower` and `hyperfilter_nat_uncountable`
     establish that the nonprincipal ultrapower `(hyperfilter ℕ).Product ℕ` is uncountable and
     not isomorphic to `ℕ`.
3. **Refutation of `G(φ)` well-definedness (`main.tex:188-197, 588-610, 809`)**:
   - `empty_lang_no_closed_terms` and `G_morphism_semantic_eq_not_preserved` refute both the
     claim that `⟦t⟧_{G(T)}` exhausts `G(T)` and the claim that `⟦t⟧_{G(T)} = ⟦s⟧_{G(T)}` is
     preserved across `TheoryHom`.
4. **Well-definedness of `η_T` (`\label{prop:well_defined}`,
   `main.tex:649-658, 1464-1475`)**:
   - `eta_well_defined_of_models_extension` proves the conditional statement when `M ⊨ T*`.
   - `eta_well_defined_false_complete` and `eta_well_defined_L_terms_false` refute the
     unconditional statement for `G(T) ⊨ T`, both on `T*`-terms (even for complete `T`) and on
     base `L`-terms.
5. **Preservation of structure and evaluation (`\label{lem:preservation_final}`,
`main.tex:671-723, 1202-1246, 1477-1486`)**:
   - `eta_preserves_operations` proves that `termEvalHom T* M` preserves all `L*`-operations.
   - `henkin_no_surjection_to_endofunctions`, `cantor_no_injection_endofunctions`, and
     `sec6_2_evaluation_fixedPoint_false` refute the `f = [t_f]` surjection in `L695-698` and
     Section 6.2's unguarded diagonal fixed-point claim via Lawvere/Cantor.
6. **Canonical Representation Property and `η_T` isomorphism
   (`\label{lem:canonical-representation}`,
   `\label{thm:main-rigorous-enhanced}` (i)–(ii), `main.tex:787-885, 1365-1384, 1451-1460`)**:
   - `CanonicalRep`, `prop_eta_isomorphism_of_canonicalRep`, `canonicalRep_nonvacuity`, and
     `eta_naturality_conditional` formalize the conditional isomorphism and conditional pointwise
     naturality together with a joint non-vacuity witness.
   - `canonical_representation_infinite_theory_false` and
     `canonical_representation_hyperfilter_nat_false` refute `CanonicalRep` and `F(T) ≃ G(T)` for
     every theory admitting an infinite model (even `T = ∅` over `Language.empty`), regardless of
     the size or universe of `T*`.

## Source correspondence

* `main.tex`:
  - Section 3.2 (`L559-610`), `\label{def:compactness-construction}` (`L1431-1438`):
    `compactness_ultraproduct_model`, `ultrapower_models_theory`,
    `saturated_ultrapower_model_exists`, `empty_lang_no_closed_terms`,
    `G_morphism_semantic_eq_not_preserved`.
  - `\label{lem:compactness-model}` (`L1397-1403`):
    `compactness_model_not_unique_incomplete`,
    `compactness_saturated_ultrapowers_not_unique_complete`,
    `trueArithmetic_nat_not_equiv_hyperfilter_ultrapower`, `hyperfilter_nat_uncountable`.
  - `\label{prop:well_defined}` (`L649-658`), `\label{lem:eta_well_defined}` (`L1464-1475`):
    `eta_well_defined_of_models_extension`, `eta_well_defined_false_complete`,
    `eta_well_defined_L_terms_false`.
  - `\label{lem:preservation_final}` (`L671-723`), `\label{prop:evaluation_compatibility}`
    (`L1477-1486`), Section 6.2 (`L1202-1246`):
    `eta_preserves_operations`, `henkin_no_surjection_to_endofunctions`,
    `cantor_no_injection_endofunctions`, `sec6_2_evaluation_fixedPoint_false`.
  - `\label{lem:canonical-representation}` (`L1365-1384`), `\label{prop:eta-isomorphism}`
    (`L1451-1460`), `\label{thm:naturality_rigorous}` (`L729-782`), `\label{lem:eta_naturality}`
    (`L1488-1494`), `\label{thm:main-rigorous-enhanced}` (i)–(ii) (`L787-885`):
    `CanonicalRep`, `prop_eta_isomorphism_of_canonicalRep`, `canonicalRep_nonvacuity`,
    `eta_naturality_conditional`, `canonical_representation_infinite_theory_false`,
    `canonical_representation_hyperfilter_nat_false`.
-/

public section

namespace Papers.arxiv_2504_03797

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open Filter Cardinal CategoryTheory

universe u v u' v' w

/-! ### 1. Compactness, Ultraproducts, and Saturated Ultrapowers (`def:compactness-construction`) -/

/-- **Compactness / Ultraproduct Construction (`main.tex:569-574`, `1431-1438`)**: if a
first-order theory `T` is finitely satisfiable, choosing a model `M s ⊨ s` for each finite subset
`s : Finset T` and forming the ultraproduct along `Ultrafilter.directedUltrafilter T` yields a model
of `T` via Łoś's theorem. -/
theorem compactness_ultraproduct_model {L : Language.{u, v}} (T : L.Theory)
    (hfin : T.IsFinitelySatisfiable) :
    ∃ (M : Finset T → Type max u v) (_ : ∀ s, L.Structure (M s)) (_ : ∀ s, Nonempty (M s)),
      (∀ s : Finset T, M s ⊨ (s.map (Function.Embedding.subtype (· ∈ T)) : L.Theory)) ∧
        ((Ultrafilter.directedUltrafilter T : Filter (Finset T)).Product M) ⊨ T := by
  let M : Finset T → Type max u v := fun s ↦
    (hfin (s.map (Function.Embedding.subtype (· ∈ T))) s.map_subtype_subset).some.Carrier
  have hmod : ∀ s : Finset T,
      M s ⊨ (s.map (Function.Embedding.subtype (· ∈ T)) : L.Theory) := fun s ↦
    (hfin (s.map (Function.Embedding.subtype (· ∈ T))) s.map_subtype_subset).some.is_model
  refine ⟨M, inferInstance, inferInstance, hmod, ⟨fun σ hσ ↦ ?_⟩⟩
  rw [Ultraproduct.sentence_realize]
  refine (Ultrafilter.eventually_mem_directedUltrafilter (⟨σ, hσ⟩ : T)).mono fun s hs ↦ ?_
  have := hmod s
  refine Theory.realize_sentence_of_mem
    (s.map (Function.Embedding.subtype (· ∈ T)) : L.Theory) ?_
  simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨hσ, hs⟩

/-- By Łoś's theorem (`FirstOrder.Language.Ultraproduct.sentence_realize`), any ultrapower of a
model of `T` also models `T`. -/
theorem ultrapower_models_theory {L : Language.{u, v}} {I : Type w} (U : Ultrafilter I)
    {N : Type u'} [L.Structure N] [Nonempty N] {T : L.Theory} (hN : N ⊨ T) :
    (U : Filter I).Product (fun _ : I ↦ N) ⊨ T := by
  refine ⟨fun σ hσ ↦ ?_⟩
  rw [Ultraproduct.sentence_realize]
  exact eventually_const.mpr (@Theory.realize_sentence_of_mem L N _ T hN σ hσ)

/-- **Compactness + Saturated Ultrapower Existence (`main.tex:576-578`, `1431-1438`)**: every
finitely satisfiable theory `T` has a model `M₀` whose saturated ultrapower over
`Ultrafilter.saturatedUltrafilter M₀` satisfies `Ultrafilter.IsSaturatedUltrapower` and models
`T`. -/
theorem saturated_ultrapower_model_exists {L : Language.{u, v}} (T : L.Theory)
    (hfin : T.IsFinitelySatisfiable) :
    ∃ (M₀ : Type max u v) (_ : L.Structure M₀) (_ : Nonempty M₀)
      (I : Type max u v) (U : Ultrafilter I),
      U.IsSaturatedUltrapower M₀ ∧ (U : Filter I).Product (fun _ : I ↦ M₀) ⊨ T := by
  obtain ⟨M₀⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin
  refine ⟨M₀, M₀.struc, inferInstance, Ultrafilter.SaturatedIndex M₀,
    Ultrafilter.saturatedUltrafilter M₀,
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter M₀,
    ultrapower_models_theory _ M₀.is_model⟩

/-! ### 2. Refutation of Uniqueness of `G(T)` (`lem:compactness-model`) -/

private lemma card_le_ultrapower_same {I M : Type u} (U : Ultrafilter I) :
    #M ≤ #((U : Filter I).Product (fun _ : I ↦ M)) := by
  have hinj : Function.Injective (fun x : M ↦
      (Quotient.mk _ (fun _ : I ↦ x) : (U : Filter I).Product (fun _ : I ↦ M))) := by
    intro x y hxy
    have hev : ∀ᶠ _ : I in (U : Filter I), x = y := Quotient.exact hxy
    obtain ⟨_, hxy'⟩ := hev.exists
    exact hxy'
  exact Cardinal.mk_le_of_injective hinj

private lemma subsingleton_ultrapower_of_subsingleton {I : Type v} (U : Ultrafilter I)
    (M : Type u) [Subsingleton M] :
    Subsingleton ((U : Filter I).Product (fun _ : I ↦ M)) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using Quotient.inductionOn with
  | h f =>
    induction y using Quotient.inductionOn with
    | h g =>
      exact Quotient.sound' (Filter.Eventually.of_forall fun i ↦ Subsingleton.elim (f i) (g i))

private lemma nontrivial_ultrapower_of_nontrivial {I : Type v} (U : Ultrafilter I)
    (M : Type u) [Nontrivial M] :
    Nontrivial ((U : Filter I).Product (fun _ : I ↦ M)) := by
  obtain ⟨a, b, hab⟩ := ‹Nontrivial M›
  refine ⟨⟨(Quotient.mk _ (fun _ : I ↦ a) : (U : Filter I).Product (fun _ : I ↦ M)),
    (Quotient.mk _ (fun _ : I ↦ b) : (U : Filter I).Product (fun _ : I ↦ M)), fun h ↦ ?_⟩⟩
  obtain ⟨_, hab'⟩ := (Quotient.exact h : ∀ᶠ _ : I in (U : Filter I), a = b).exists
  exact hab hab'

private lemma ultrafilter_isSaturatedUltrapower_finite {I : Type*} (U : Ultrafilter I)
    (M : Type u) [Finite M] : U.IsSaturatedUltrapower M := by
  rw [Ultrafilter.isSaturatedUltrapower_iff]
  intro n F hF
  have hfin : F.Finite := Set.toFinite F
  have hne : (⋂ A ∈ hfin.toFinset, A).Nonempty :=
    hF _ (fun A hA ↦ hfin.mem_toFinset.mp hA)
  obtain ⟨a, ha⟩ := hne
  refine ⟨fun k ↦ (a k : Filter.Germ (U : Filter I) M), Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
  rw [Ultrafilter.const_mem_starTupleSet]
  exact Set.mem_iInter₂.mp ha A (hfin.mem_toFinset.mpr hA)

private lemma hyperfilter_nat_ne_pure (n : ℕ) : (hyperfilter ℕ : Ultrafilter ℕ) ≠ pure n := by
  intro h
  have hmem : ({n} : Set ℕ) ∈ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) := by
    rw [h]
    exact Filter.mem_pure.mpr rfl
  have hcmem : ({n}ᶜ : Set ℕ) ∈ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) :=
    Filter.hyperfilter_le_cofinite (Set.finite_singleton n).compl_mem_cofinite
  have hempty : (∅ : Set ℕ) ∈ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) := by
    simpa only [Set.inter_compl_self] using Filter.inter_mem hmem hcmem
  exact Filter.empty_notMem _ hempty

/-- **Refutation of `lem:compactness-model` (incomplete theory `T = ∅` over `Language.empty`)**:
`PUnit` and `Fin 2` yield two nonprincipal saturated ultrapowers modeling
`∅ : Language.empty.Theory`, one a subsingleton and one nontrivial, so no isomorphism exists between
them. -/
theorem compactness_model_not_unique_incomplete :
    ∃ (I₁ I₂ : Type 0) (U₁ : Ultrafilter I₁) (U₂ : Ultrafilter I₂)
      (N₁ N₂ : Type 0) (_ : Nonempty N₁) (_ : Nonempty N₂)
      (_ : Language.empty.Structure N₁) (_ : Language.empty.Structure N₂),
      U₁.IsSaturatedUltrapower N₁ ∧ U₂.IsSaturatedUltrapower N₂ ∧
      (∀ i₁ : I₁, U₁ ≠ pure i₁) ∧ (∀ i₂ : I₂, U₂ ≠ pure i₂) ∧
      ((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ⊨ (∅ : Language.empty.Theory) ∧
      ((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ⊨ (∅ : Language.empty.Theory) ∧
      IsEmpty (((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ≃[Language.empty]
        ((U₂ : Filter I₂).Product (fun _ ↦ N₂))) := by
  let _ : Language.empty.Structure PUnit.{1} := emptyStructure
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let U : Ultrafilter ℕ := (hyperfilter ℕ : Ultrafilter ℕ)
  have _ : Subsingleton ((U : Filter ℕ).Product (fun _ ↦ PUnit.{1})) :=
    subsingleton_ultrapower_of_subsingleton U PUnit.{1}
  have _ : Nontrivial ((U : Filter ℕ).Product (fun _ ↦ Fin 2)) :=
    nontrivial_ultrapower_of_nontrivial U (Fin 2)
  refine ⟨ℕ, ℕ, U, U, PUnit.{1}, Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, ultrafilter_isSaturatedUltrapower_finite U PUnit.{1},
    ultrafilter_isSaturatedUltrapower_finite U (Fin 2),
    hyperfilter_nat_ne_pure, hyperfilter_nat_ne_pure,
    ultrapower_models_theory U ⟨fun _ h ↦ False.elim h⟩,
    ultrapower_models_theory U ⟨fun _ h ↦ False.elim h⟩, ⟨fun e ↦ ?_⟩⟩
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial ((U : Filter ℕ).Product (fun _ ↦ Fin 2))›
  exact hxy (e.symm.injective (Subsingleton.elim _ _))

/-- **Refutation of `lem:compactness-model` even for a complete theory over a countable language**:
for `FirstOrder.Arithmetic.trueArithmetic` (`IsComplete` and `IsMaximal` over the 5-symbol language
`Language.arithmetic`), there exist two saturated ultrapowers `M₁, M₂ : Type 0` modeling
`trueArithmetic` with strictly different cardinalities `#M₁ < #M₂`, so no isomorphism exists. -/
theorem compactness_saturated_ultrapowers_not_unique_complete :
    ∃ (I₁ I₂ : Type 0) (U₁ : Ultrafilter I₁) (U₂ : Ultrafilter I₂)
      (N₁ N₂ : Type 0) (_ : Nonempty N₁) (_ : Nonempty N₂)
      (_ : Language.arithmetic.Structure N₁) (_ : Language.arithmetic.Structure N₂),
      U₁.IsSaturatedUltrapower N₁ ∧ U₂.IsSaturatedUltrapower N₂ ∧
      ((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ⊨ FirstOrder.Arithmetic.trueArithmetic ∧
      ((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ⊨ FirstOrder.Arithmetic.trueArithmetic ∧
      #((U₁ : Filter I₁).Product (fun _ ↦ N₁)) < #((U₂ : Filter I₂).Product (fun _ ↦ N₂)) ∧
      IsEmpty (((U₁ : Filter I₁).Product (fun _ ↦ N₁)) ≃[Language.arithmetic]
        ((U₂ : Filter I₂).Product (fun _ ↦ N₂))) := by
  let U₁ := Ultrafilter.saturatedUltrafilter ℕ
  let M₁ := (U₁ : Filter (Ultrafilter.SaturatedIndex ℕ)).Product (fun _ ↦ ℕ)
  let κ : Cardinal.{0} := max ℵ₀ (Order.succ #M₁)
  obtain ⟨N₂, instN₂, hN₂_true, hcardN₂, _⟩ :=
    FirstOrder.Arithmetic.exists_nonstandard_model_trueArithmetic_card_eq κ (le_max_left _ _)
  have hneN₂ : Nonempty N₂ := by
    rw [← Cardinal.mk_ne_zero_iff, hcardN₂]
    exact ((Cardinal.aleph0_pos.trans_le (le_max_left _ _)).ne')
  let U₂ := Ultrafilter.saturatedUltrafilter N₂
  let M₂ := (U₂ : Filter (Ultrafilter.SaturatedIndex N₂)).Product (fun _ ↦ N₂)
  have hlt : #M₁ < #M₂ :=
    (Order.lt_succ #M₁).trans_le ((le_max_right ℵ₀ (Order.succ #M₁)).trans
      (hcardN₂.symm.trans_le (card_le_ultrapower_same U₂)))
  refine ⟨_, _, U₁, U₂, ℕ, N₂, inferInstance, hneN₂, inferInstance, instN₂,
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter ℕ,
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter N₂,
    ultrapower_models_theory U₁ inferInstance,
    @ultrapower_models_theory _ _ U₂ N₂ instN₂ hneN₂ _ hN₂_true, hlt,
    ⟨fun e ↦ hlt.ne (Cardinal.mk_congr e.toEquiv)⟩⟩

/-- The canonical nonprincipal ultrapower `(hyperfilter ℕ).Product ℕ` models `trueArithmetic` (and
`peanoTheory`) yet is not `Language.arithmetic`-isomorphic to `ℕ`. -/
theorem trueArithmetic_nat_not_equiv_hyperfilter_ultrapower :
    let P := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)
    P ⊨ FirstOrder.Arithmetic.trueArithmetic ∧
      IsEmpty (ℕ ≃[Language.arithmetic] P) := by
  intro P
  refine ⟨inferInstance, ?_⟩
  have hns : ¬ Function.Surjective (FirstOrder.Arithmetic.standardEmbedding P) := by
    rw [← FirstOrder.Arithmetic.ultrapowerElementaryEmbedding_toEmbedding_eq_standardEmbedding]
    exact (FirstOrder.Arithmetic.isProperEndExtension_hyperfilter_nat).2
  exact FirstOrder.Arithmetic.isEmpty_equiv_nat_of_not_surjective_standardEmbedding hns

private def prefixBoolNat (f : ℕ → Bool) (n : ℕ) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin n ↦ f i)

/-- Direct Cantor/prefix proof that the nonprincipal ultrapower `(hyperfilter ℕ).Product ℕ` is
uncountable. -/
theorem hyperfilter_nat_uncountable :
    Uncountable (((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) := by
  let U := (hyperfilter ℕ : Ultrafilter ℕ)
  let emb : (ℕ → Bool) → (U : Filter ℕ).Product (fun _ : ℕ ↦ ℕ) :=
    fun f ↦ (prefixBoolNat f : (U : Filter ℕ).Product (fun _ : ℕ ↦ ℕ))
  have hinj : Function.Injective emb := fun f g hfg ↦ by
    by_contra hne
    have hneq : ∃ k, f k ≠ g k := by
      by_contra hall
      apply hne
      funext k
      by_contra hfk
      exact hall ⟨k, hfk⟩
    obtain ⟨k, hk⟩ := hneq
    have heq : ∀ᶠ n in (U : Filter ℕ), prefixBoolNat f n = prefixBoolNat g n := Quotient.exact hfg
    have hgt : ∀ᶠ n in (U : Filter ℕ), k < n :=
      Filter.hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ Filter.eventually_gt_atTop k)
    obtain ⟨n, hn_eq, hkn⟩ := (heq.and hgt).exists
    have hlist :
        (List.ofFn fun i : Fin n ↦ f i) = (List.ofFn fun i : Fin n ↦ g i) :=
      Encodable.encode_injective hn_eq
    have hget := congrArg (fun l : List Bool ↦ l[k]?) hlist
    simp only [List.getElem?_ofFn, hkn, ↓reduceDIte] at hget
    exact hk (Option.some.inj hget)
  have hle : #(ℕ → Bool) ≤ #((U : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) :=
    Cardinal.mk_le_of_injective hinj
  have hcard : (2 : Cardinal.{0}) ^ ℵ₀ = #(ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat]
  have hlt : ℵ₀ < #((U : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) :=
    (Cardinal.cantor ℵ₀).trans_le (hcard ▸ hle)
  exact Cardinal.aleph0_lt_mk_iff.mp hlt

/-! ### 3. Refutation of `G(φ)` Well-Definedness (`main.tex:588-610`) -/

/-- Over `Language.empty`, there are no closed terms (`IsEmpty (Language.empty.Term Empty)`),
whereas `G(∅)` can be any nontrivial nonprincipal saturated ultrapower; hence
`G(φ)(⟦t⟧_{G(T)}) := ⟦φ(t)⟧` leaves the entire domain of `G(∅)` unaddressed. -/
theorem empty_lang_no_closed_terms :
    IsEmpty (Language.empty.Term Empty) ∧
      ∃ (I : Type 0) (U : Ultrafilter I) (M : Type 0) (_ : Language.empty.Structure M),
        U.IsSaturatedUltrapower M ∧
        (∀ i : I, U ≠ pure i) ∧
        Nontrivial ((U : Filter I).Product (fun _ ↦ M)) ∧
        ((U : Filter I).Product (fun _ ↦ M)) ⊨ (∅ : Language.empty.Theory) := by
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let I := ℕ
  let U := (hyperfilter ℕ : Ultrafilter ℕ)
  have _ : Nontrivial ((U : Filter I).Product (fun _ ↦ Fin 2)) :=
    nontrivial_ultrapower_of_nontrivial U (Fin 2)
  refine ⟨⟨fun t ↦ ?_⟩, I, U, Fin 2, emptyStructure,
    ultrafilter_isSaturatedUltrapower_finite U (Fin 2), hyperfilter_nat_ne_pure, inferInstance,
    ultrapower_models_theory U ⟨fun _ h ↦ False.elim h⟩⟩
  cases t with
  | var e => exact e.elim
  | func f _ => exact Empty.elim f

private lemma ultraproduct_realize_const {L : Language.{u, v}} {I : Type w} (U : Ultrafilter I)
    {M : Type u'} (instM : L.Structure M) (c : L.Constants) :
    @Term.realize L ((U : Filter I).Product (fun _ ↦ M))
      (@Ultraproduct.structure I (fun _ ↦ M) U L (fun _ ↦ instM))
      Empty Empty.elim (Constants.term c) =
    (Quotient.mk _ (fun _ : I ↦ @Structure.funMap L M instM 0 c default) :
      (U : Filter I).Product (fun _ ↦ M)) := by
  let _ := instM
  let _ : L.Structure ((U : Filter I).Product (fun _ ↦ M)) :=
    @Ultraproduct.structure I (fun _ ↦ M) U L (fun _ ↦ instM)
  rw [Term.realize_constants]
  apply Quotient.sound'
  exact Filter.Eventually.of_forall fun i ↦
    congrArg (@Structure.funMap L M instM 0 c) (Subsingleton.elim (α := Fin 0 → M) _ _)

/-- **Refutation of `G(φ)` well-definedness (`main.tex:594-601`, item `(a)`)**: along the
inclusion translation `disjToNeABHom : {a = b ∨ b = c} ⟶ {a = b ∨ b = c, a ≠ b}`, there exist
nonprincipal saturated ultrapower models `M₀ ⊨ T` and `M₁ ⊨ T₁` such that `a` and `b` have the
same semantic interpretation in `M₀`, yet `φ(a)` and `φ(b)` have distinct interpretations in
`M₁`. -/
theorem G_morphism_semantic_eq_not_preserved :
    ∃ (I : Type 0) (U : Ultrafilter I)
      (inst₀ : threeConstLang.Structure (Fin 2)) (inst₁ : threeConstLang.Structure (Fin 2)),
      let M₀ := (U : Filter I).Product (fun _ : I ↦ Fin 2)
      let M₁ := (U : Filter I).Product (fun _ : I ↦ Fin 2)
      U.IsSaturatedUltrapower (Fin 2) ∧
      (∀ i : I, U ≠ pure i) ∧
      @Theory.Model threeConstLang M₀
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ inst₀))
        threeConstDisjSet ∧
      @Theory.Model threeConstLang M₁
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ inst₁))
        threeConstNeABSet ∧
      (@Term.realize threeConstLang M₀
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ inst₀))
        Empty Empty.elim (threeConstTerm 0) =
       @Term.realize threeConstLang M₀
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ inst₀))
        Empty Empty.elim (threeConstTerm 1)) ∧
      (@Term.realize threeConstLang M₁
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ inst₁))
        Empty Empty.elim (disjToNeABHom.toLHom.onTerm (threeConstTerm 0)) ≠
       @Term.realize threeConstLang M₁
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ inst₁))
        Empty Empty.elim (disjToNeABHom.toLHom.onTerm (threeConstTerm 1))) := by
  let I := ℕ
  let U := (hyperfilter ℕ : Ultrafilter ℕ)
  refine ⟨I, U, fin2ModelNeBCStruct, fin2ModelNeABStruct,
    ultrafilter_isSaturatedUltrapower_finite U (Fin 2), hyperfilter_nat_ne_pure, ?_, ?_, ?_, ?_⟩
  · let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeBCStruct
    have hdisj : (Fin 2) ⊨ threeConstDisjSet := Theory.Model.mono fin2ModelNeBC_models (by
      intro x hx
      simp only [mem_threeConstDisjSet_iff] at hx
      subst hx
      exact (mem_threeConstNeBCSet_iff _).mpr (Or.inl rfl))
    exact ultrapower_models_theory U hdisj
  · let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
    exact ultrapower_models_theory U fin2ModelNeAB_models
  · change @Term.realize threeConstLang _
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ fin2ModelNeBCStruct))
        Empty Empty.elim (Constants.term (threeConstSymb 0)) =
      @Term.realize threeConstLang _
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ fin2ModelNeBCStruct))
        Empty Empty.elim (Constants.term (threeConstSymb 1))
    rw [ultraproduct_realize_const U fin2ModelNeBCStruct (threeConstSymb 0),
      ultraproduct_realize_const U fin2ModelNeBCStruct (threeConstSymb 1)]
    apply Quotient.sound'
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  · have h0 : disjToNeABHom.toLHom.onTerm (threeConstTerm 0) = threeConstTerm 0 :=
      congrFun (LHom.id_onTerm (L := threeConstLang)) (threeConstTerm 0)
    have h1 : disjToNeABHom.toLHom.onTerm (threeConstTerm 1) = threeConstTerm 1 :=
      congrFun (LHom.id_onTerm (L := threeConstLang)) (threeConstTerm 1)
    rw [h0, h1]
    change @Term.realize threeConstLang _
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ fin2ModelNeABStruct))
        Empty Empty.elim (Constants.term (threeConstSymb 0)) ≠
      @Term.realize threeConstLang _
        (@Ultraproduct.structure I (fun _ ↦ Fin 2) U threeConstLang (fun _ ↦ fin2ModelNeABStruct))
        Empty Empty.elim (Constants.term (threeConstSymb 1))
    rw [ultraproduct_realize_const U fin2ModelNeABStruct (threeConstSymb 0),
      ultraproduct_realize_const U fin2ModelNeABStruct (threeConstSymb 1)]
    intro heq
    have h01 : ∀ᶠ _ in (U : Filter I), ((![0, 1, 1] : Fin 3 → Fin 2) 0) =
        ((![0, 1, 1] : Fin 3 → Fin 2) 1) := Quotient.exact heq
    obtain ⟨_, h01'⟩ := h01.exists
    revert h01'; decide

/-! ### 4. Well-Definedness of `η_T` (`prop:well_defined`, `lem:eta_well_defined`) -/

/-- **Conditional well-definedness of `η_T` (`prop:well_defined`, `lem:eta_well_defined`)**:
whenever a nonempty `L'`-structure `M` models the expanded theory `T'`, provably equal closed
terms `termRel T' t s` receive identical semantic interpretations in `M`. -/
theorem eta_well_defined_of_models_extension {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w)
    [L'.Structure M] [M ⊨ T'] [Nonempty M] {t s : L'.Term Empty} (hrel : termRel T' t s) :
    t.realize (M := M) Empty.elim = s.realize (M := M) Empty.elim := by
  rw [show (Empty.elim : Empty → M) = default from Subsingleton.elim _ _]
  rw [← termEvalHom_mk T' M t, ← termEvalHom_mk T' M s, TermQuotModel.sound hrel]

/-- **Refutation of `prop:well_defined` / `lem:eta_well_defined` even for a complete theory**:
for `T := Language.empty.completeTheory (Fin 2)` (consistent and complete), there exist a
maximal consistent one-step Henkin extension `Tstar` (`IsOneStepHenkinMaximal T Tstar`), a
nonprincipal saturated ultrapower `G_M` modeling `T` with an
`oneStepHenkinLang Language.empty`-expansion, and two closed terms `t₀, t₁` such that
`termRel Tstar t₀ t₁` holds yet `⟦t₀⟧_{G_M} ≠ ⟦t₁⟧_{G_M}`. -/
theorem eta_well_defined_false_complete :
    ∃ (Tstar : (oneStepHenkinLang Language.empty).Theory) (I : Type 0) (U : Ultrafilter I)
      (instU : (oneStepHenkinLang Language.empty).Structure ((U : Filter I).Product
        (fun _ : I ↦ Fin 2))),
      let T : Language.empty.Theory :=
        @Language.completeTheory Language.empty (Fin 2) emptyStructure
      let ι := Language.empty.lhomWithConstants (Language.empty.BoundedFormula Empty 1)
      let G_M := (U : Filter I).Product (fun _ : I ↦ Fin 2)
      IsOneStepHenkinMaximal T Tstar ∧
        U.IsSaturatedUltrapower (Fin 2) ∧
        (∀ i : I, U ≠ pure i) ∧
        @Theory.Model Language.empty G_M (ι.reduct G_M) T ∧
        ∃ t₀ t₁ : (oneStepHenkinLang Language.empty).Term Empty,
          termRel Tstar t₀ t₁ ∧
          @Term.realize _ G_M instU Empty Empty.elim t₀ ≠
            @Term.realize _ G_M instU Empty Empty.elim t₁ := by
  classical
  let _ : Language.empty.Structure (Fin 2) := emptyStructure
  let T := Language.empty.completeTheory (Fin 2)
  let c₀ : (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure (Fin 2) :=
    constantsOn.structure (fun _ ↦ (0 : Fin 2))
  let Tstar : (oneStepHenkinLang Language.empty).Theory :=
    @Language.completeTheory (oneStepHenkinLang Language.empty) (Fin 2)
      (@Language.withConstantsStructure Language.empty (Fin 2) emptyStructure _ c₀)
  let U := (hyperfilter ℕ : Ultrafilter ℕ)
  let G_M := (U : Filter ℕ).Product (fun _ ↦ Fin 2)
  let φ₀ : Language.empty.BoundedFormula Empty 1 := ⊥
  let φ₁ : Language.empty.BoundedFormula Empty 1 := ⊤
  let instC : (constantsOn (Language.empty.BoundedFormula Empty 1)).Structure G_M :=
    constantsOn.structure fun φ ↦
      if φ = φ₁ then (Quotient.mk _ (fun _ ↦ (1 : Fin 2)) : G_M)
      else (Quotient.mk _ (fun _ ↦ (0 : Fin 2)) : G_M)
  let instG : (oneStepHenkinLang Language.empty).Structure G_M :=
    @Language.withConstantsStructure Language.empty G_M emptyStructure _ instC
  let t₀ : (oneStepHenkinLang Language.empty).Term Empty :=
    Constants.term (L := oneStepHenkinLang Language.empty) (Language.empty.con φ₀)
  let t₁ : (oneStepHenkinLang Language.empty).Term Empty :=
    Constants.term (L := oneStepHenkinLang Language.empty) (Language.empty.con φ₁)
  have hmax : IsOneStepHenkinMaximal T Tstar := by
    let _ := @Language.withConstantsStructure Language.empty (Fin 2) emptyStructure _ c₀
    have hT_mod : (Fin 2) ⊨ T := model_completeTheory
    have hsub : (Language.empty.lhomWithConstants _).onTheory T ⊆ Tstar := by
      intro σ hσ
      rw [LHom.mem_onTheory] at hσ
      rcases hσ with ⟨τ, hτ, rfl⟩
      change (Fin 2) ⊨ (Language.empty.lhomWithConstants _).onSentence τ
      rw [LHom.realize_onSentence]
      exact hτ
    have hcons : ¬ Theory.Provable Tstar (⊥ : (oneStepHenkinLang Language.empty).Sentence) :=
      fun hbot ↦ (Theory.Provable.models hbot).realize_sentence (Fin 2)
    have himp : ∀ φ : Language.empty.BoundedFormula Empty 1,
        ((Language.empty.lhomWithConstants _).onSentence φ.ex).imp
          (oneStepHenkinWitness φ) ∈ Tstar := by
      intro φ
      change Sentence.Realize (Fin 2) _
      rw [Sentence.realize_imp, LHom.realize_onSentence, Sentence.Realize, Formula.Realize,
        BoundedFormula.realize_ex]
      rintro ⟨x, hx⟩
      rw [oneStepHenkinWitness_def, Sentence.Realize, Formula.Realize]
      let ι := Language.empty.lhomWithConstants (Language.empty.BoundedFormula Empty 1)
      have hsubst : ∀ (v : Empty → Fin 2) (xs : Fin 0 → Fin 2),
          ((ι.onBoundedFormula φ).substLast (oneStepHenkinConstTerm φ)).Realize v xs ↔
          φ.Realize Empty.elim
            (Fin.snoc xs ((oneStepHenkinConstTerm φ).realize (Sum.elim v xs))) := by
        intro v xs
        obtain rfl : v = Empty.elim := Subsingleton.elim _ _
        rw [BoundedFormula.realize_substLast, LHom.realize_onBoundedFormula]
      refine (hsubst _ _).mpr ?_
      have hsnoc : ∀ (xs : Fin 0 → Fin 2) (c : Fin 2), Fin.snoc xs c = ![c] := fun xs c ↦ by
        ext i; fin_cases i; rfl
      have hx0 : φ.Realize Empty.elim ![x] := by
        have hlift : ∀ (v : Empty → Fin 2) (xs : Fin 0 → Fin 2),
            φ.Realize v (Fin.snoc xs x) → φ.Realize Empty.elim ![x] := fun v xs h ↦ by
          obtain rfl : v = Empty.elim := Subsingleton.elim _ _
          rwa [hsnoc] at h
        exact hlift _ _ hx
      let e : Fin 2 ≃[Language.empty] Fin 2 :=
        { toEquiv := Equiv.swap (0 : Fin 2) x
          map_fun' := fun {_} f ↦ Empty.elim f
          map_rel' := fun {_} r ↦ Empty.elim r }
      have hconst : ∀ v xs,
          (oneStepHenkinConstTerm φ).realize (Sum.elim v xs) = (0 : Fin 2) := fun _ _ ↦ rfl
      rw [hconst, hsnoc]
      have hswap := @StrongHomClass.realize_boundedFormula Language.empty (Fin 2) (Fin 2)
        emptyStructure emptyStructure Empty 1 _ _ _ e φ Empty.elim ![x]
      have hev : e ∘ (Empty.elim : Empty → Fin 2) = Empty.elim := funext fun z ↦ z.elim
      have hvec : e ∘ ![x] = ![(0 : Fin 2)] := funext fun i ↦ by
        fin_cases i; exact Equiv.swap_apply_right 0 x
      rw [hev, hvec] at hswap
      exact hswap.mpr hx0
    refine ⟨hsub, hcons, completeTheory.mem_or_not_mem _ _, fun φ hprov ↦ ?_, himp⟩
    have hmod := (Theory.Provable.models hprov).realize_sentence (Fin 2)
    exact .ax ((Sentence.realize_imp (Fin 2)).mp (himp φ) (by rwa [LHom.realize_onSentence]))
  have hG_T : @Theory.Model Language.empty G_M
      ((Language.empty.lhomWithConstants (Language.empty.BoundedFormula Empty 1)).reduct G_M)
      T := by
    change @Theory.Model Language.empty G_M emptyStructure T
    let instUlt : Language.empty.Structure G_M :=
      @Ultraproduct.structure ℕ (fun _ ↦ Fin 2) U Language.empty (fun _ ↦ emptyStructure)
    have hinf_fin2 : @Theory.Model Language.empty G_M instUlt T :=
      @ultrapower_models_theory Language.empty _ U (Fin 2) emptyStructure _ T
        (@Language.model_completeTheory Language.empty (Fin 2) emptyStructure)
    have heqS : instUlt = (emptyStructure : Language.empty.Structure G_M) := by
      cases instUlt
      congr 1
      · funext n f; exact Empty.elim f
      · funext n r; exact Empty.elim r
    rw [← heqS]
    exact hinf_fin2
  have hrel : termRel Tstar t₀ t₁ := by
    let _ := @Language.withConstantsStructure Language.empty (Fin 2) emptyStructure _ c₀
    apply Theory.Provable.ax
    change Sentence.Realize (Fin 2) _
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      realize_closedTermLift, realize_closedTermLift]
    simp only [t₀, t₁, Term.realize_constants]
    rfl
  have hne : @Term.realize _ G_M instG Empty Empty.elim t₀ ≠
      @Term.realize _ G_M instG Empty Empty.elim t₁ := by
    let _ := instG
    have h01 : φ₀ ≠ φ₁ := by
      intro h
      have := congrArg (fun ψ : Language.empty.BoundedFormula Empty 1 ↦
        @BoundedFormula.Realize Language.empty (Fin 2) emptyStructure Empty 1 ψ Empty.elim ![0])
        h
      simp [φ₀, φ₁] at this
    simp only [t₀, t₁, Term.realize_constants]
    change (if φ₀ = φ₁ then (Quotient.mk _ (fun _ ↦ (1 : Fin 2)) : G_M)
        else (Quotient.mk _ (fun _ ↦ (0 : Fin 2)) : G_M)) ≠
      (if φ₁ = φ₁ then (Quotient.mk _ (fun _ ↦ (1 : Fin 2)) : G_M)
        else (Quotient.mk _ (fun _ ↦ (0 : Fin 2)) : G_M))
    simp only [h01, ↓reduceIte]
    intro heq
    have hex := Quotient.exact heq
    obtain ⟨_, h01'⟩ := Filter.Eventually.exists hex
    exact Fin.zero_ne_one h01'
  exact ⟨Tstar, ℕ, U, instG, hmax, ultrafilter_isSaturatedUltrapower_finite U (Fin 2),
    hyperfilter_nat_ne_pure, hG_T, t₀, t₁, hrel, hne⟩

/-- **Refutation of `prop:well_defined` / `lem:eta_well_defined` on base `L`-terms**:
for `threeConstDisjSet`, there exist a maximal consistent Henkin extension `Tstar` and a
nonprincipal saturated ultrapower `G_M ⊨ threeConstDisjSet` such that `t₀, t₁` are base
`L`-terms with `termRel Tstar` equality yet distinct interpretations in `G_M`. -/
theorem eta_well_defined_L_terms_false :
    ∃ (Tstar : (oneStepHenkinLang threeConstLang).Theory) (I : Type 0) (U : Ultrafilter I),
      let ι := threeConstLang.lhomWithConstants (threeConstLang.BoundedFormula Empty 1)
      let G_M := (U : Filter I).Product (fun _ : I ↦ Fin 2)
      let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
      IsOneStepHenkinMaximal threeConstDisjSet Tstar ∧
        U.IsSaturatedUltrapower (Fin 2) ∧
        (∀ i : I, U ≠ pure i) ∧
        G_M ⊨ threeConstDisjSet ∧
        termRel Tstar (ι.onTerm (threeConstTerm 0)) (ι.onTerm (threeConstTerm 1)) ∧
        (threeConstTerm 0).realize (M := G_M) Empty.elim ≠
          (threeConstTerm 1).realize (M := G_M) Empty.elim := by
  classical
  let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeBCStruct
  let ι := threeConstLang.lhomWithConstants (threeConstLang.BoundedFormula Empty 1)
  let cStruct : (constantsOn (threeConstLang.BoundedFormula Empty 1)).Structure (Fin 2) :=
    constantsOn.structure fun φ ↦
      if φ.Realize Empty.elim ![(0 : Fin 2)] then (0 : Fin 2)
      else if φ.Realize Empty.elim ![(1 : Fin 2)] then 1
      else 0
  let Tstar : (oneStepHenkinLang threeConstLang).Theory :=
    @Language.completeTheory (oneStepHenkinLang threeConstLang) (Fin 2)
      (@Language.withConstantsStructure threeConstLang (Fin 2) fin2ModelNeBCStruct _ cStruct)
  have hmax : IsOneStepHenkinMaximal threeConstDisjSet Tstar := by
    let _ := @Language.withConstantsStructure threeConstLang (Fin 2) fin2ModelNeBCStruct _ cStruct
    have hdisj : (Fin 2) ⊨ threeConstDisjSet := Theory.Model.mono fin2ModelNeBC_models (by
      intro x hx
      simp only [mem_threeConstDisjSet_iff] at hx
      subst hx
      exact (mem_threeConstNeBCSet_iff _).mpr (Or.inl rfl))
    have hsub : ι.onTheory threeConstDisjSet ⊆ Tstar := by
      intro σ hσ
      rw [LHom.mem_onTheory] at hσ
      rcases hσ with ⟨τ, hτ, rfl⟩
      change (Fin 2) ⊨ ι.onSentence τ
      rw [LHom.realize_onSentence]
      exact Theory.realize_sentence_of_mem threeConstDisjSet hτ
    have hcons : ¬ Theory.Provable Tstar (⊥ : (oneStepHenkinLang threeConstLang).Sentence) :=
      fun hbot ↦ (Theory.Provable.models hbot).realize_sentence (Fin 2)
    have himp : ∀ φ : threeConstLang.BoundedFormula Empty 1,
        (ι.onSentence φ.ex).imp (oneStepHenkinWitness φ) ∈ Tstar := by
      intro φ
      change Sentence.Realize (Fin 2) _
      rw [Sentence.realize_imp, LHom.realize_onSentence, Sentence.Realize, Formula.Realize,
        BoundedFormula.realize_ex]
      rintro ⟨x, hx⟩
      have hsnocx : ∀ xs : Fin 0 → Fin 2, Fin.snoc xs x = ![x] := fun xs ↦ by
        ext i; fin_cases i; rfl
      rw [hsnocx] at hx
      have hx' : φ.Realize Empty.elim ![x] := by
        simpa [Subsingleton.elim _ (Empty.elim : Empty → Fin 2)] using hx
      have hsubst : ∀ (v : Empty → Fin 2) (xs : Fin 0 → Fin 2),
          ((ι.onBoundedFormula φ).substLast (oneStepHenkinConstTerm φ)).Realize v xs ↔
          φ.Realize Empty.elim
            (Fin.snoc xs ((oneStepHenkinConstTerm φ).realize (Sum.elim v xs))) := by
        intro v xs
        obtain rfl : v = Empty.elim := Subsingleton.elim _ _
        rw [BoundedFormula.realize_substLast, LHom.realize_onBoundedFormula]
      rw [oneStepHenkinWitness_def, Sentence.Realize, Formula.Realize]
      refine (hsubst _ _).mpr ?_
      have hsnoc : ∀ (xs : Fin 0 → Fin 2) (c : Fin 2), Fin.snoc xs c = ![c] := fun xs c ↦ by
        ext i; fin_cases i; rfl
      have hval : ∀ (v : Empty → Fin 2) (xs : Fin 0 → Fin 2),
          (oneStepHenkinConstTerm φ).realize (Sum.elim v xs) =
            if φ.Realize Empty.elim ![(0 : Fin 2)] then (0 : Fin 2)
            else if φ.Realize Empty.elim ![(1 : Fin 2)] then 1
            else 0 := fun _ _ ↦ rfl
      rw [hval, hsnoc]
      by_cases h0 : φ.Realize Empty.elim ![(0 : Fin 2)]
      · simp [h0]
      · have hx1 : x = 1 := by
          fin_cases x
          · exact absurd hx' h0
          · rfl
        subst hx1
        simp [h0, hx']
    rw [isOneStepHenkinMaximal_iff]
    refine ⟨hsub, hcons, completeTheory.mem_or_not_mem _ _, fun φ hprov ↦ ?_, himp⟩
    have hmod := (Theory.Provable.models hprov).realize_sentence (Fin 2)
    exact .ax ((Sentence.realize_imp (Fin 2)).mp (himp φ) (by rwa [LHom.realize_onSentence]))
  have hrel : termRel Tstar (ι.onTerm (threeConstTerm 0)) (ι.onTerm (threeConstTerm 1)) := by
    let _ := @Language.withConstantsStructure threeConstLang (Fin 2) fin2ModelNeBCStruct _ cStruct
    apply Theory.Provable.ax
    change Sentence.Realize (Fin 2) _
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
      realize_closedTermLift, realize_closedTermLift, LHom.realize_onTerm, LHom.realize_onTerm,
      threeConstTerm_realize, threeConstTerm_realize]
    rfl
  let I := ℕ
  let U := (hyperfilter ℕ : Ultrafilter ℕ)
  let _ : threeConstLang.Structure (Fin 2) := fin2ModelNeABStruct
  let G_M := (U : Filter I).Product (fun _ ↦ Fin 2)
  have hdisjAB : (Fin 2) ⊨ threeConstDisjSet := Theory.Model.mono fin2ModelNeAB_models (by
    intro x hx
    simp only [mem_threeConstDisjSet_iff] at hx
    subst hx
    exact (mem_threeConstNeABSet_iff _).mpr (Or.inl rfl))
  have hG_mod : G_M ⊨ threeConstDisjSet := ultrapower_models_theory U hdisjAB
  have hne : (threeConstTerm 0).realize (M := G_M) Empty.elim ≠
      (threeConstTerm 1).realize (M := G_M) Empty.elim := by
    change @Term.realize threeConstLang G_M _ Empty Empty.elim (Constants.term (threeConstSymb 0)) ≠
      @Term.realize threeConstLang G_M _ Empty Empty.elim (Constants.term (threeConstSymb 1))
    rw [ultraproduct_realize_const U fin2ModelNeABStruct (threeConstSymb 0),
      ultraproduct_realize_const U fin2ModelNeABStruct (threeConstSymb 1)]
    intro heq
    have h01 : ∀ᶠ _ in (U : Filter I), ((![0, 1, 1] : Fin 3 → Fin 2) 0) =
        ((![0, 1, 1] : Fin 3 → Fin 2) 1) := Quotient.exact heq
    obtain ⟨_, h01'⟩ := h01.exists
    revert h01'; decide
  exact ⟨Tstar, I, U, hmax, ultrafilter_isSaturatedUltrapower_finite U (Fin 2),
    hyperfilter_nat_ne_pure, hG_mod, hrel, hne⟩

/-! ### 5. Preservation of Operations and Cantor/Lawvere Obstructions (`lem:preservation_final`) -/

/-- **Conditional preservation of signature operations (`lem:preservation_final`, positive part)**:
whenever `M` models `T'`, `termEvalHom T' M` preserves every `n`-ary function symbol and relation
symbol of `L'`. -/
theorem eta_preserves_operations {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w)
    [L'.Structure M] [M ⊨ T'] [Nonempty M] :
    (∀ {n : ℕ} (f : L'.Functions n) (xs : Fin n → TermQuotModel T'),
      termEvalHom T' M (Structure.funMap f xs) =
        Structure.funMap f (termEvalHom T' M ∘ xs)) ∧
    (∀ {n : ℕ} (R : L'.Relations n) (xs : Fin n → TermQuotModel T'),
      Structure.RelMap R xs → Structure.RelMap R (termEvalHom T' M ∘ xs)) :=
  ⟨fun f xs ↦ (termEvalHom T' M).map_fun f xs, fun R xs h ↦ (termEvalHom T' M).map_rel R xs h⟩

/-- **Refutation of the `f = [t_f]` surjection in `lem:preservation_final` (`main.tex:695-698`)**:
for any theory `T'` with `Nontrivial (TermQuotModel T')` (inhabited e.g. by
`henkin_extension_nonvacuity`), no map `TermQuotModel T' → (TermQuotModel T' → TermQuotModel T')`
can be surjective, by Lawvere's / Cantor's diagonal argument. -/
theorem henkin_no_surjection_to_endofunctions {L' : Language.{u, v}} (T' : L'.Theory)
    [Nontrivial (TermQuotModel T')]
    (ev : TermQuotModel T' → (TermQuotModel T' → TermQuotModel T')) :
    ¬ Function.Surjective ev := by
  classical
  obtain ⟨a, b, hab⟩ := ‹Nontrivial (TermQuotModel T')›
  let g : TermQuotModel T' → TermQuotModel T' := fun x ↦ if x = a then b else a
  have hfree : ∀ x, g x ≠ x := fun x ↦ by
    by_cases hx : x = a
    · subst hx; simp [g, hab.symm]
    · simp [g, hx, Ne.symm hx]
  exact PaperLib.CategoryTheory.Types.not_surjective_of_exists_fixedPointFree ⟨g, hfree⟩ ev

/-- Equivalently, no injection `(TermQuotModel T' → TermQuotModel T') ↪ TermQuotModel T'` exists
when `TermQuotModel T'` is nontrivial. -/
theorem cantor_no_injection_endofunctions {L' : Language.{u, v}} (T' : L'.Theory)
    [Nontrivial (TermQuotModel T')]
    (ι : (TermQuotModel T' → TermQuotModel T') → TermQuotModel T') :
    ¬ Function.Injective ι := by
  classical
  obtain ⟨a⟩ := ‹Nontrivial (TermQuotModel T')›.to_nonempty
  intro hinj
  let inv : TermQuotModel T' → (TermQuotModel T' → TermQuotModel T') :=
    Function.invFun ι
  have hsurj : Function.Surjective inv := fun f ↦ ⟨ι f, Function.leftInverse_invFun hinj f⟩
  exact henkin_no_surjection_to_endofunctions T' inv hsurj

/-- **Refutation of Section 6.2's unguarded diagonal fixed-point claim (`main.tex:1202-1246`)**:
on any nontrivial semantic model `G_M` (in particular, a nonprincipal saturated ultrapower of
`Fin 2`), there exists an endomorphism `f : G_M → G_M` with no fixed point; hence no
compatibility square `(Δ_{F(T)}, ev_{G(T)}, η_T)` can produce a fixed point of `f` in `G_M`
for any `F_carrier`, `η : F_carrier → G_M`, or `ev_G : G_M → G_M → G_M`. -/
theorem sec6_2_evaluation_fixedPoint_false :
    ∃ (I : Type 0) (U : Ultrafilter I),
      let G_M := (U : Filter I).Product (fun _ : I ↦ Fin 2)
      U.IsSaturatedUltrapower (Fin 2) ∧ (∀ i : I, U ≠ pure i) ∧ Nontrivial G_M ∧
        ∃ f : G_M → G_M, (∀ y : G_M, f y ≠ y) ∧
          (∀ ev_G : G_M → G_M → G_M, ¬ Function.Surjective ev_G) ∧
          ∀ (F_carrier : Type 0) (η : F_carrier → G_M) (d x : F_carrier)
            (ev_G : G_M → G_M → G_M),
            f (ev_G (η d) (η x)) ≠ ev_G (η d) (η x) := by
  classical
  let U := (hyperfilter ℕ : Ultrafilter ℕ)
  let G_M := (U : Filter ℕ).Product (fun _ ↦ Fin 2)
  have _ : Nontrivial G_M := nontrivial_ultrapower_of_nontrivial U (Fin 2)
  obtain ⟨a, b, hab⟩ := ‹Nontrivial G_M›
  let f : G_M → G_M := fun x ↦ if x = a then b else a
  have hfree : ∀ y : G_M, f y ≠ y := fun y ↦ by
    by_cases hy : y = a
    · subst hy; simp [f, hab.symm]
    · simp [f, hy, Ne.symm hy]
  refine ⟨ℕ, U, ultrafilter_isSaturatedUltrapower_finite U (Fin 2), hyperfilter_nat_ne_pure,
    inferInstance, f, hfree,
    fun ev_G ↦
      PaperLib.CategoryTheory.Types.not_surjective_of_exists_fixedPointFree ⟨f, hfree⟩ ev_G,
    fun _ η d x ev_G ↦ hfree (ev_G (η d) (η x))⟩

/-! ### 6. Canonical Representation and `η_T` Isomorphism (`lem:canonical-representation`) -/

/-- **Canonical Representation Property (`\label{lem:canonical-representation}`,
`main.tex:1376-1380`)**: every element `y : M` is the semantic interpretation of some closed term
`t : L'.Term Empty`, and semantic equality forces provable equality `termRel T'`. -/
@[expose] def CanonicalRep {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w)
    [L'.Structure M] : Prop :=
  Function.Surjective (fun t : L'.Term Empty ↦ t.realize (M := M) Empty.elim) ∧
    ∀ t s : L'.Term Empty,
      t.realize (M := M) Empty.elim = s.realize (M := M) Empty.elim → termRel T' t s

/-- Definitional unfolding lemma for `CanonicalRep`. -/
theorem canonicalRep_def {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w) [L'.Structure M] :
    CanonicalRep T' M =
      (Function.Surjective (fun t : L'.Term Empty ↦ t.realize (M := M) Empty.elim) ∧
        ∀ t s : L'.Term Empty,
          t.realize (M := M) Empty.elim = s.realize (M := M) Empty.elim → termRel T' t s) :=
  rfl

/-- Logical equivalence unfolding `CanonicalRep`. -/
@[simp]
theorem canonicalRep_iff {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w) [L'.Structure M] :
    CanonicalRep T' M ↔
      Function.Surjective (fun t : L'.Term Empty ↦ t.realize (M := M) Empty.elim) ∧
        ∀ t s : L'.Term Empty,
          t.realize (M := M) Empty.elim = s.realize (M := M) Empty.elim → termRel T' t s :=
  Iff.rfl

/-- **Conditional `prop:eta-isomorphism` and `thm:main-rigorous-enhanced` (i)**: if `M ⊨ T'` is
nonempty, `CanonicalRep T' M` holds, and `T'` decides atomic relational sentences (e.g. `T'` is
maximal), then `termEvalHom T' M` is bijective and lifts to an `L'`-isomorphism
`TermQuotModel T' ≃[L'] M` sending `[t] ↦ t^M`. -/
theorem prop_eta_isomorphism_of_canonicalRep {L' : Language.{u, v}} (T' : L'.Theory) (M : Type w)
    [L'.Structure M] [M ⊨ T'] [Nonempty M]
    (hrep : CanonicalRep T' M)
    (hdec : ∀ {n : ℕ} (R : L'.Relations n) (ts : Fin n → L'.Term Empty),
      Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (ts i)) ∨
        Theory.Provable T' (BoundedFormula.rel R fun i ↦ closedTermLift (ts i)).not) :
    Function.Bijective (termEvalHom T' M) ∧
      ∃ e : TermQuotModel T' ≃[L'] M,
        (∀ x : TermQuotModel T', e x = termEvalHom T' M x) ∧
        (∀ t : L'.Term Empty, e (TermQuotModel.mk T' t) = t.realize Empty.elim) := by
  have hrealize_eq : ∀ t : L'.Term Empty,
      termEvalHom T' M (TermQuotModel.mk T' t) = t.realize (M := M) Empty.elim := fun t ↦ by
    rw [termEvalHom_mk]
    exact congrArg (t.realize (M := M)) (Subsingleton.elim _ _)
  have hsurj : Function.Surjective (termEvalHom T' M) := fun y ↦ by
    obtain ⟨t, ht⟩ := hrep.1 y
    exact ⟨TermQuotModel.mk T' t, (hrealize_eq t).trans ht⟩
  have hinj : Function.Injective (termEvalHom T' M) := fun x y hxy ↦ by
    obtain ⟨t, rfl⟩ := TermQuotModel.exists_rep x
    obtain ⟨s, rfl⟩ := TermQuotModel.exists_rep y
    rw [hrealize_eq t, hrealize_eq s] at hxy
    exact TermQuotModel.sound (hrep.2 t s hxy)
  let eqv := Equiv.ofBijective (termEvalHom T' M) ⟨hinj, hsurj⟩
  let e : TermQuotModel T' ≃[L'] M :=
    { toEquiv := eqv
      map_fun' := fun {n} f xs ↦ (termEvalHom T' M).map_fun f xs
      map_rel' := fun {n} R xs ↦ by
        refine ⟨fun hrel ↦ ?_, fun hrel ↦ (termEvalHom T' M).map_rel R xs hrel⟩
        choose ts hts using fun i ↦ TermQuotModel.exists_rep (xs i)
        have hxs : xs = fun i ↦ TermQuotModel.mk T' (ts i) := funext fun i ↦ (hts i).symm
        rw [hxs, TermQuotModel.relMap_mk]
        rcases hdec R ts with hprov | hnot
        · exact hprov
        · exfalso
          have hmod := (Theory.Provable.models hnot).realize_sentence M
          rw [Sentence.realize_not] at hmod
          apply hmod
          dsimp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
          have hv : ∀ v : Empty → M, (fun i ↦ (closedTermLift (ts i)).realize (Sum.elim v
              default)) = (eqv.toFun ∘ xs) := fun v ↦ by
            ext i
            obtain rfl : v = Empty.elim := Subsingleton.elim _ _
            rw [realize_closedTermLift]
            change (ts i).realize Empty.elim = termEvalHom T' M (xs i)
            rw [← hrealize_eq (ts i), hxs]
          change Structure.RelMap (M := M) R
            (fun i ↦ (closedTermLift (ts i)).realize (Sum.elim default default))
          rwa [hv default] }
  refine ⟨⟨hinj, hsurj⟩, e, fun x ↦ rfl, hrealize_eq⟩

/-- **Non-vacuity for `prop_eta_isomorphism_of_canonicalRep`**: the maximal consistent extension
`Tstar` of `threeConstNeABSet` over `Fin 2` from `henkin_extension_nonvacuity` satisfies
`CanonicalRep Tstar (Fin 2)` and maximal completeness, yielding a nontrivial isomorphism
`TermQuotModel Tstar ≃[oneStepHenkinLang threeConstLang] Fin 2`. -/
theorem canonicalRep_nonvacuity :
    ∃ (Tstar : (oneStepHenkinLang threeConstLang).Theory)
      (_ : (oneStepHenkinLang threeConstLang).Structure (Fin 2))
      (_ : Fin 2 ⊨ Tstar),
      CanonicalRep Tstar (Fin 2) ∧
        (∀ σ : (oneStepHenkinLang threeConstLang).Sentence, σ ∈ Tstar ∨ σ.not ∈ Tstar) ∧
        Nontrivial (TermQuotModel Tstar) ∧
        Nonempty (TermQuotModel Tstar ≃[oneStepHenkinLang threeConstLang] Fin 2) := by
  obtain ⟨Tstar, hmax, hnt, instS, hmod, hsurj⟩ := henkin_extension_nonvacuity
  let _ := instS
  have _ := hmod
  have hcomp : ∀ σ : (oneStepHenkinLang threeConstLang).Sentence, σ ∈ Tstar ∨ σ.not ∈ Tstar :=
    (isOneStepHenkinMaximal_iff threeConstNeABSet Tstar).mp hmax |>.2.2.1
  have hrep : CanonicalRep Tstar (Fin 2) := by
    refine ⟨fun y ↦ ?_, fun t s hts ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hsurj y
      obtain ⟨t, rfl⟩ := TermQuotModel.exists_rep x
      refine ⟨t, ?_⟩
      rw [← hx, termEvalHom_mk]
      exact congrArg (fun v ↦ t.realize (M := Fin 2) v) (Subsingleton.elim _ _)
    · rcases hcomp ((closedTermLift t).bdEqual (closedTermLift s)) with hmem | hnot
      · exact .ax hmem
      · exfalso
        have hmodNot := Theory.realize_sentence_of_mem (M := Fin 2) Tstar hnot
        rw [Sentence.realize_not] at hmodNot
        apply hmodNot
        rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
          realize_closedTermLift, realize_closedTermLift]
        have hv : ∀ v : Empty → Fin 2, t.realize (M := Fin 2) v = s.realize (M := Fin 2) v :=
          fun v ↦ by obtain rfl : v = Empty.elim := Subsingleton.elim _ _; exact hts
        exact hv _
  have hdec : ∀ {n : ℕ} (R : (oneStepHenkinLang threeConstLang).Relations n)
      (ts : Fin n → (oneStepHenkinLang threeConstLang).Term Empty),
      Theory.Provable Tstar (BoundedFormula.rel R fun i ↦ closedTermLift (ts i)) ∨
        Theory.Provable Tstar (BoundedFormula.rel R fun i ↦ closedTermLift (ts i)).not :=
    fun R ts ↦ (hcomp _).imp .ax .ax
  obtain ⟨_, e, _⟩ := prop_eta_isomorphism_of_canonicalRep Tstar (Fin 2) hrep hdec
  exact ⟨Tstar, instS, hmod, hrep, hcomp, hnt, ⟨e⟩⟩

/-- **Conditional naturality (`thm:naturality_rigorous`, `lem:eta_naturality`)**: assuming explicit
models `M ⊨ T'`, `N ⊨ T''`, a provable-equality-preserving translation `φ : L' →ᴸ L''`, and a
term-interpreting map `g : M → N`, the evaluation homomorphisms commute pointwise on
`TermQuotModel T'`. -/
theorem eta_naturality_conditional {L' : Language.{u, v}} {L'' : Language.{u', v'}}
    (T' : L'.Theory) (T'' : L''.Theory) (M : Type w) (N : Type*)
    [L'.Structure M] [L''.Structure N] [M ⊨ T'] [N ⊨ T''] [Nonempty M] [Nonempty N]
    (φ : L' →ᴸ L'')
    (hφ : ∀ t s : L'.Term Empty, termRel T' t s → termRel T'' (φ.onTerm t) (φ.onTerm s))
    (g : M → N)
    (hg : ∀ t : L'.Term Empty, g (t.realize (M := M) Empty.elim) =
      (φ.onTerm t).realize (M := N) Empty.elim)
    (x : TermQuotModel T') :
    termEvalHom T'' N (Quotient.liftOn x.toQuot
      (fun t ↦ TermQuotModel.mk T'' (φ.onTerm t)) (fun _ _ h ↦ TermQuotModel.sound (hφ _ _ h))) =
      g (termEvalHom T' M x) := by
  induction x using TermQuotModel.inductionOn with
  | h t =>
    change termEvalHom T'' N (TermQuotModel.mk T'' (φ.onTerm t)) =
      g (termEvalHom T' M (TermQuotModel.mk T' t))
    rw [termEvalHom_mk, termEvalHom_mk]
    have h1 : (φ.onTerm t).realize (M := N) default = (φ.onTerm t).realize (M := N) Empty.elim :=
      congrArg ((φ.onTerm t).realize (M := N)) (Subsingleton.elim _ _)
    have h2 : t.realize (M := M) default = t.realize (M := M) Empty.elim :=
      congrArg (t.realize (M := M)) (Subsingleton.elim _ _)
    rw [h1, h2, hg t]

/-- **Refutation of `thm:main-rigorous-enhanced` (ii) and Canonical Representation Property for ANY
theory with an infinite model (including `∅ : Language.empty.Theory`, PA, and ZF)**: regardless of
how large the expanded language `L*` or its extension `T*` is, there exists a saturated ultrapower
model `M_sat` of `T` strictly larger in cardinality than `TermQuotModel T*`, so under every
`L*`-expansion `M_sat` fails `CanonicalRep T* M_sat` and is non-isomorphic to `TermQuotModel T*`. -/
theorem canonical_representation_infinite_theory_false {L : Language.{u, v}} (T : L.Theory)
    (M₀ : Type w) [L.Structure M₀] [M₀ ⊨ T] [Infinite M₀]
    {Lstar : Language.{u', v'}} (Tstar : Lstar.Theory) :
    ∃ (M : Type max u v u') (_ : L.Structure M) (_ : Nonempty M)
      (I : Type max u v u') (U : Ultrafilter I),
      let M_sat := (U : Filter I).Product (fun _ : I ↦ M)
      U.IsSaturatedUltrapower M ∧ M_sat ⊨ T ∧
        Cardinal.lift.{max u v u', u'} #(TermQuotModel Tstar) <
          Cardinal.lift.{u', max u v u'} #M_sat ∧
        IsEmpty (TermQuotModel Tstar ≃ M_sat) ∧
        ∀ (_ : Lstar.Structure M_sat), ¬ CanonicalRep Tstar M_sat := by
  let κ : Cardinal.{u'} := Order.succ #(Lstar.Term Empty)
  obtain ⟨M, hM_card⟩ := Theory.exists_large_model_of_infinite_model T κ M₀
  let U := Ultrafilter.saturatedUltrafilter (M : Type max u v u')
  let M_sat := (U : Filter (Ultrafilter.SaturatedIndex (M : Type max u v u'))).Product
    (fun _ ↦ (M : Type max u v u'))
  have hterm_le : #(TermQuotModel Tstar) ≤ #(Lstar.Term Empty) := by
    have hsurj : Function.Surjective (TermQuotModel.mk Tstar) := fun x ↦
      TermQuotModel.exists_rep x
    exact Cardinal.mk_le_of_surjective hsurj
  have hterm_lt : Cardinal.lift.{max u v u', u'} #(Lstar.Term Empty) <
      Cardinal.lift.{u', max u v u'} #M_sat := by
    have h1 : Cardinal.lift.{max u v u', u'} #(Lstar.Term Empty) <
        Cardinal.lift.{max u v u', u'} κ :=
      Cardinal.lift_strictMono (Order.lt_succ #(Lstar.Term Empty))
    have h2 : Cardinal.lift.{max u v u', u'} κ ≤ #(M : Type max u v u') := hM_card
    have h3 : #(M : Type max u v u') ≤ #M_sat := card_le_ultrapower_same U
    exact lt_of_lt_of_le h1
      (h2.trans (h3.trans (le_of_eq (Cardinal.lift_id'.{u', max u v u'} _).symm)))
  have hlt_lift : Cardinal.lift.{max u v u', u'} #(TermQuotModel Tstar) <
      Cardinal.lift.{u', max u v u'} #M_sat :=
    (Cardinal.lift_le.mpr hterm_le).trans_lt hterm_lt
  refine ⟨M, M.struc, inferInstance, Ultrafilter.SaturatedIndex (M : Type max u v u'), U,
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter (M : Type max u v u'),
    ultrapower_models_theory U M.is_model, hlt_lift, ⟨fun e ↦ ?_⟩, fun _ hrep ↦ ?_⟩
  · have heq := Cardinal.lift_mk_eq'.mpr ⟨e⟩
    exact hlt_lift.ne heq
  · have hle : Cardinal.lift.{u', max u v u'} #M_sat ≤
        Cardinal.lift.{max u v u', u'} #(Lstar.Term Empty) :=
      Cardinal.lift_mk_le'.mpr ⟨⟨Function.surjInv hrep.1, Function.injective_surjInv hrep.1⟩⟩
    exact not_lt_of_ge hle hterm_lt

/-- **Countable-language vs. `hyperfilter ℕ` refutation of Canonical Representation**: for any
countable language `Lstar` and any `Lstar`-theory `Tstar`, `TermQuotModel Tstar` is countable
whereas `(hyperfilter ℕ).Product ℕ` is uncountable, so `IsEmpty (TermQuotModel Tstar ≃ _)`. -/
theorem canonical_representation_hyperfilter_nat_false {Lstar : Language.{0, 0}}
    [Countable Lstar.Symbols] (Tstar : Lstar.Theory) :
    Countable (TermQuotModel Tstar) ∧
      Uncountable (((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) ∧
      IsEmpty (TermQuotModel Tstar ≃
        ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) := by
  have _ : Countable (Lstar.Term Empty) := inferInstance
  have hcnt : Countable (TermQuotModel Tstar) := by
    have hsurj : Function.Surjective (TermQuotModel.mk Tstar) := fun x ↦
      TermQuotModel.exists_rep x
    exact Function.Surjective.countable hsurj
  refine ⟨hcnt, hyperfilter_nat_uncountable, ⟨fun e ↦ ?_⟩⟩
  have hcntP : Countable (((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) :=
    e.symm.injective.countable
  exact not_countable_iff.mpr hyperfilter_nat_uncountable hcntP

end Papers.arxiv_2504_03797
