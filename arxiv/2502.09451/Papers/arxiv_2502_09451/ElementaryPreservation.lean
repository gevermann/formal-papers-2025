module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09451.ElementaryPreservationHelpers

import Mathlib.Tactic.FinCases

/-!
# Preservation of Elementary Extensions Under Ultrafilter Extensions

Formalization of Section 2.4 (Theorem 2.10) of Zalán Molnár,
*"Notes on ultrafilter extensions of almost bounded structures"* (`arXiv:2502.09451`):
- `thm_cor_elementary_same_univ` and `thm_cor_elementary` (Theorem 2.10): if $\mathcal{A}_0$ and
  $\mathcal{A}_1$ are almost bounded and $\mathcal{A}_0 \preceq \mathcal{A}_1$, then
  $\mathcal{A}_0^{\mathrm{ue}} \preceq \mathcal{A}_1^{\mathrm{ue}}$ via `Ultrafilter.map`.
- `thm_cor_elementary_equiv`: consequently $\mathcal{A}_0^{\mathrm{ue}} \equiv
  \mathcal{A}_1^{\mathrm{ue}}$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open Cardinal Filter FirstOrder FirstOrder.Language

/-! ### Theorem 2.10 (`thm:cor_elementary`) -/

section Theorem210

/-- Same-universe specialization of Theorem 2.10 (`cor:elementary`): if $\mathcal{A}_0$ and
$\mathcal{A}_1$ lie in the same universe `Type u` and are almost bounded, then any elementary
embedding $\mathcal{A}_0 \preceq \mathcal{A}_1$ lifts via `Ultrafilter.map` to
$\mathcal{A}_0^{\mathrm{ue}} \preceq \mathcal{A}_1^{\mathrm{ue}}$. -/
noncomputable def thm_cor_elementary_same_univ {A₀ A₁ : Type u}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    [Finite (infDegreeNodes R₀)] [Finite (infDegreeNodes R₁)]
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure) :
    @Language.ElementaryEmbedding Language.graph (Ultrafilter A₀) (Ultrafilter A₁)
      R₀.ultrafilterExtension.toGraphStructure R₁.ultrafilterExtension.toGraphStructure := by
  classical
  let _ : Language.graph.Structure A₀ := R₀.toGraphStructure
  let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A₀) := R₀.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A₁) := R₁.ultrafilterExtension.toGraphStructure
  by_cases hfin₀ : Finite A₀
  · have _ : Fintype A₀ := Fintype.ofFinite A₀
    let n₀ := Fintype.card A₀
    let e₀ := Fintype.equivFin A₀
    let exactCardSent : Language.graph.Sentence :=
      BoundedFormula.exs
        ((BoundedFormula.iInf fun p : Fin n₀ × Fin n₀ ↦
          if p.1 < p.2 then
            ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
          else ⊤) ⊓
         BoundedFormula.all
          (BoundedFormula.iSup fun i : Fin n₀ ↦
            BoundedFormula.equal (Term.var (Sum.inr (Fin.last n₀)))
              (Term.var (Sum.inr i.castSucc))))
    have hsent₀ : @Sentence.Realize Language.graph A₀ R₀.toGraphStructure exactCardSent := by
      refine BoundedFormula.realize_exs.mpr ⟨e₀.symm, BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
      · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
        split_ifs with hlt
        · rw [BoundedFormula.realize_not]
          exact fun heq ↦ ne_of_lt hlt (e₀.symm.injective heq)
        · exact BoundedFormula.realize_top.mpr trivial
      · refine BoundedFormula.realize_all.mpr fun a ↦ BoundedFormula.realize_iSup.mpr ?_
        refine ⟨e₀ a, ?_⟩
        simp [BoundedFormula.Realize, Fin.snoc]
    have hsent₁ : @Sentence.Realize Language.graph A₁ R₁.toGraphStructure exactCardSent :=
      (e.map_sentence exactCardSent).mp hsent₀
    have hsurj : Function.Surjective e := by
      obtain ⟨g₁, hg₁⟩ := BoundedFormula.realize_exs.mp hsent₁
      have hrange_all : Set.range g₁ = Set.univ := by
        ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        obtain ⟨k, hk⟩ := BoundedFormula.realize_iSup.mp
          (BoundedFormula.realize_all.mp (BoundedFormula.realize_inf.mp hg₁).2 z)
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
          Fin.snoc_last, Fin.snoc_castSucc] at hk
        exact ⟨k, hk.symm⟩
      have _ : Finite A₁ := by
        rw [← Set.finite_univ_iff, ← hrange_all]
        exact Set.finite_range g₁
      have _ : Fintype A₁ := Fintype.ofFinite A₁
      have hcard_le : Fintype.card A₁ ≤ n₀ := by
        calc Fintype.card A₁ = (Finset.univ : Finset A₁).card := by simp
          _ ≤ (Finset.univ.image g₁).card := by
            refine Finset.card_le_card fun z _ ↦ ?_
            obtain ⟨k, hk⟩ := hrange_all ▸ Set.mem_univ z
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
          _ ≤ (Finset.univ : Finset (Fin n₀)).card := Finset.card_image_le
          _ = n₀ := Finset.card_fin n₀
      have hbij : Function.Bijective e :=
        (Fintype.bijective_iff_injective_and_card e).mpr
          ⟨e.injective, le_antisymm (Fintype.card_le_of_injective e e.injective) hcard_le⟩
      exact hbij.surjective
    let e_equiv : @Language.Equiv Language.graph A₀ A₁ R₀.toGraphStructure R₁.toGraphStructure :=
      { toEquiv := Equiv.ofBijective e ⟨e.injective, hsurj⟩
        map_rel' := by
          intro m r x
          match m, r with
          | 2, .adj => exact e.map_rel Language.graphRel.adj x }
    exact (FirstOrder.Language.Equiv.ultrafilterGraphEquiv e_equiv).toElementaryEmbedding
  · have _ : Infinite A₀ := not_finite_iff_infinite.mp hfin₀
    have _ : Infinite A₁ := Infinite.of_injective e e.injective
    let eInf := infDegreeNodesEquivOfElementary hR₀ hR₁ e
    let e_circ := circElementaryEmbedding hR₀ hR₁ e
    let κ : Cardinal.{u} := max ((2 : Cardinal.{u}) ^ #A₀) ((2 : Cardinal.{u}) ^ #A₁)
    have hkappa_ge : ℵ₀ ≤ κ :=
      le_trans (le_trans (Cardinal.aleph0_le_mk A₀) (le_of_lt (Cardinal.cantor #A₀)))
        (le_max_left _ _)
    let reg := exists_isRegularUltrafilter κ
    let I := reg.choose
    let D := reg.choose_spec.choose
    have hD : IsRegularUltrafilter D κ := reg.choose_spec.choose_spec
    have hD₀ : IsRegularUltrafilter D ((2 : Cardinal.{u}) ^ #A₀) :=
      hD.mono (le_max_left _ _)
    have hD₁ : IsRegularUltrafilter D ((2 : Cardinal.{u}) ^ #A₁) :=
      hD.mono (le_max_right _ _)
    let f₀_ex := exists_flatToSharpElementary hR₀ hD₀
    let f₀ := f₀_ex.choose
    have hf₀_pure := f₀_ex.choose_spec.1
    have hf₀_iso := f₀_ex.choose_spec.2
    let f₁_ex := exists_flatToSharpElementary hR₁ hD₁
    let f₁ := f₁_ex.choose
    have hf₁_pure := f₁_ex.choose_spec.1
    have hf₁_iso := f₁_ex.choose_spec.2
    let S₀ := boundedPart R₀
    let P₀ := infEdges R₀
    let S₁ := boundedPart R₁
    let P₁ := infEdges R₁
    let S₀_ue := S₀.ultrafilterExtension
    let P₀_ue := P₀.ultrafilterExtension
    let S₁_ue := S₁.ultrafilterExtension
    let P₁_ue := P₁.ultrafilterExtension
    let d₀_ue : infDegreeNodes R₀ → Ultrafilter A₀ := fun t ↦ pure t.1
    let d₁_ue : infDegreeNodes R₁ → Ultrafilter A₁ := fun t ↦ pure t.1
    let S₀_star := ultrapowerRel S₀ D
    let P₀_star := ultrapowerRel P₀ D
    let d₀_star : infDegreeNodes R₀ → Language.Ultrapower D A₀ :=
      fun t ↦ Language.Ultrapower.const D t.1
    let S₁_star := ultrapowerRel S₁ D
    let P₁_star := ultrapowerRel P₁ D
    let d₁_star : infDegreeNodes R₁ → Language.Ultrapower D A₁ :=
      fun t ↦ Language.Ultrapower.const D t.1
    have hA₀ : Nonempty A₀ := inferInstance
    have hA₁ : Nonempty A₁ := inferInstance
    let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
    let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₁ :=
      reindexDecomposedStructure eInf (structCirc R₁)
    let _ : (decomposedLang (infDegreeNodes R₀)).Structure (Ultrafilter A₀) := structFlat R₀
    let _ : (decomposedLang (infDegreeNodes R₀)).Structure (Ultrafilter A₁) :=
      reindexDecomposedStructure eInf (structFlat R₁)
    let _ : (decomposedLang (infDegreeNodes R₀)).Structure (Language.Ultrapower D A₀) :=
      structSharp R₀ D
    let _ : (decomposedLang (infDegreeNodes R₀)).Structure (Language.Ultrapower D A₁) :=
      reindexDecomposedStructure eInf (structSharp R₁ D)
    have he_S : ∀ x y : A₀, (e x, e y) ∈ S₁ ↔ (x, y) ∈ S₀ := fun x y ↦
      e_circ.map_rel (decomposedSRel (infDegreeNodes R₀)) ![x, y]
    have he_P : ∀ x y : A₀, (e x, e y) ∈ P₁ ↔ (x, y) ∈ P₀ := fun x y ↦
      e_circ.map_rel (decomposedPRel (infDegreeNodes R₀)) ![x, y]
    let mapUE : @Language.Embedding (decomposedLang (infDegreeNodes R₀))
        (Ultrafilter A₀) (Ultrafilter A₁)
        (structFlat R₀) (reindexDecomposedStructure eInf (structFlat R₁)) :=
      { toFun := Ultrafilter.map e
        inj' := ultrafilter_map_injective e.injective
        map_fun' := by
          intro m fn x
          match m, fn with
          | 0, w =>
            change Ultrafilter.map e (pure w.1) = pure (eInf w).1
            rw [Ultrafilter.map_pure]; rfl
          | _ + 1, f => exact PEmpty.elim f
        map_rel' := by
          intro m r x
          match m, r with
          | 2, DecomposedRel.S_rel =>
            change (Ultrafilter.map e (x 0), Ultrafilter.map e (x 1)) ∈ S₁_ue ↔
              (x 0, x 1) ∈ S₀_ue
            exact SetRel.map_mem_ultrafilterExtension_iff e.injective he_S (x 0) (x 1)
          | 2, DecomposedRel.P_rel =>
            change (Ultrafilter.map e (x 0), Ultrafilter.map e (x 1)) ∈ P₁_ue ↔
              (x 0, x 1) ∈ P₀_ue
            exact SetRel.map_mem_ultrafilterExtension_iff e.injective he_P (x 0) (x 1)
          | 0, r => exact PEmpty.elim r
          | 1, r => exact PEmpty.elim r
          | _ + 3, r => exact PEmpty.elim r }
    have hmapUE_comp_inj : ∀ {u₁ u₂ : Ultrafilter A₀},
        reachOmega S₁_ue (Ultrafilter.map e u₁) = reachOmega S₁_ue (Ultrafilter.map e u₂) →
          reachOmega S₀_ue u₁ = reachOmega S₀_ue u₂ := by
      intro u₁ u₂ hcomp
      have hu₂_in : Ultrafilter.map e u₂ ∈ reachOmega S₁_ue (Ultrafilter.map e u₁) := by
        rw [hcomp]; exact mem_reachOmega_self S₁_ue _
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hu₂_in
      have hv_mem_img : Ultrafilter.map e u₂ ∈ (Ultrafilter.map e) '' (reachBall S₀_ue k u₁) := by
        rw [map_reachBall_eq hR₀ hR₁ e k u₁]; exact hk
      obtain ⟨w, hw_ball, hw_eq⟩ := hv_mem_img
      have hw_u₂ : w = u₂ := ultrafilter_map_injective e.injective hw_eq
      subst hw_u₂
      exact (reachOmega_eq_of_mem S₀_ue (Set.mem_iUnion.mpr ⟨k, hw_ball⟩)).symm
    let e_sharp : @Language.ElementaryEmbedding (decomposedLang (infDegreeNodes R₀))
        (Language.Ultrapower D A₀) (Language.Ultrapower D A₁)
        (structSharp R₀ D) (reindexDecomposedStructure eInf (structSharp R₁ D)) :=
      { toFun := fun x ↦ ((e ∘ Quotient.out x : I → A₁) : Language.Ultrapower D A₁)
        map_formula' := by
          intro m φ xs
          let v₀ : Fin m → I → A₀ := fun j ↦ Quotient.out (xs j)
          have hxs₀ : (fun j ↦ (v₀ j : Language.Ultrapower D A₀)) = xs := by
            ext j; exact Quotient.out_eq (xs j)
          let v₁ : Fin m → I → A₁ := fun j i ↦ e (v₀ j i)
          let mk₁ : (I → A₁) → Language.Ultrapower D A₁ :=
            Quotient.mk ((D : Filter I).productSetoid fun _ ↦ A₁)
          change @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀))
              (Language.Ultrapower D A₁)
              (reindexDecomposedStructure eInf (structSharp R₁ D)) (Fin m) 0 φ
              (fun j ↦ mk₁ (v₁ j)) default ↔
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Language.Ultrapower D A₀)
              (structSharp R₀ D) (Fin m) φ xs
          rw [← realize_mapDecomposedBoundedFormula_iff eInf (structSharp R₁ D) φ _ default]
          change @Formula.Realize (decomposedLang (infDegreeNodes R₁)) (Language.Ultrapower D A₁)
              (structSharp R₁ D) (Fin m) (mapDecomposedFormula eInf φ)
              (fun j ↦ mk₁ (v₁ j)) ↔
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Language.Ultrapower D A₀)
              (structSharp R₀ D) (Fin m) φ xs
          rw [← hxs₀]
          have _ : ∀ _ : I, Nonempty A₀ := fun _ ↦ hA₀
          have _ : ∀ _ : I, Nonempty A₁ := fun _ ↦ hA₁
          let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
          let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
          have hstr₀ : structSharp R₀ D =
              (Ultraproduct.structure :
                (decomposedLang (infDegreeNodes R₀)).Structure
                  ((D : Filter I).Product (fun _ ↦ A₀))) :=
            structSharp_eq_ultrapower_structCirc R₀ D
          have hstr₁ : structSharp R₁ D =
              (Ultraproduct.structure :
                (decomposedLang (infDegreeNodes R₁)).Structure
                  ((D : Filter I).Product (fun _ ↦ A₁))) :=
            structSharp_eq_ultrapower_structCirc R₁ D
          have hlos₀ : @Formula.Realize (decomposedLang (infDegreeNodes R₀))
              (Language.Ultrapower D A₀) (structSharp R₀ D) (Fin m) φ
              (fun j ↦ (v₀ j : Language.Ultrapower D A₀)) ↔
              ∀ᶠ i : I in D, @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₀
                (structCirc R₀) (Fin m) φ (fun j ↦ v₀ j i) := by
            have hu₀ : @Formula.Realize (decomposedLang (infDegreeNodes R₀))
                ((D : Filter I).Product (fun _ ↦ A₀)) Ultraproduct.structure (Fin m) φ
                (fun j ↦ (v₀ j : Language.Ultrapower D A₀)) ↔
                @Formula.Realize (decomposedLang (infDegreeNodes R₀))
                  (Language.Ultrapower D A₀) (structSharp R₀ D) (Fin m) φ
                  (fun j ↦ (v₀ j : Language.Ultrapower D A₀)) := by
              rw [← hstr₀]
            exact hu₀.symm.trans (Ultraproduct.realize_formula_cast φ (fun j i ↦ v₀ j i))
          have hlos₁ : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
              (Language.Ultrapower D A₁) (structSharp R₁ D) (Fin m)
              (mapDecomposedFormula eInf φ)
              (fun j ↦ mk₁ (v₁ j)) ↔
              ∀ᶠ i : I in D, @Formula.Realize (decomposedLang (infDegreeNodes R₁)) A₁
                (structCirc R₁) (Fin m) (mapDecomposedFormula eInf φ) (fun j ↦ v₁ j i) := by
            have hu₁ : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
                ((D : Filter I).Product (fun _ ↦ A₁)) Ultraproduct.structure (Fin m)
                (mapDecomposedFormula eInf φ) (fun j ↦ mk₁ (v₁ j)) ↔
                @Formula.Realize (decomposedLang (infDegreeNodes R₁))
                  (Language.Ultrapower D A₁) (structSharp R₁ D) (Fin m)
                  (mapDecomposedFormula eInf φ) (fun j ↦ mk₁ (v₁ j)) := by
              rw [← hstr₁]
            exact hu₁.symm.trans
              (Ultraproduct.realize_formula_cast (mapDecomposedFormula eInf φ) (fun j i ↦ v₁ j i))
          refine (hlos₁.trans ?_).trans hlos₀.symm
          refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
          change @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₁)) A₁
              (structCirc R₁) (Fin m) 0 (mapDecomposedBoundedFormula eInf φ)
              (fun j ↦ v₁ j i) default ↔
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₀
              (structCirc R₀) (Fin m) φ (fun j ↦ v₀ j i)
          rw [realize_mapDecomposedBoundedFormula_iff eInf (structCirc R₁) φ _ default]
          exact e_circ.map_formula φ (fun j ↦ v₀ j i) }
    have he_sharp_const : ∀ a₀ : A₀,
        e_sharp (Language.Ultrapower.const D a₀) = Language.Ultrapower.const D (e a₀) := by
      intro a₀
      dsimp only [e_sharp]
      have hconst_eq : {i : I | Quotient.out (Language.Ultrapower.const D a₀) i = a₀} ∈ D :=
        Quotient.exact' (Quotient.out_eq (Language.Ultrapower.const D a₀))
      exact Quotient.sound' (Filter.mem_of_superset hconst_eq fun i hi ↦ congrArg e hi)
    have hround_bf : ∀ {α : Type} {k : ℕ}
        (ψ : (decomposedLang (infDegreeNodes R₁)).BoundedFormula α k),
        mapDecomposedBoundedFormula eInf (mapDecomposedBoundedFormula eInf.symm ψ) = ψ := by
      have hterm : ∀ {α : Type} (t : (decomposedLang (infDegreeNodes R₁)).Term α),
          mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm t) = t := by
        intro α t
        induction t with
        | var _ => rfl
        | @func l fn ts =>
          cases l with
          | zero =>
            have hfn : eInf (eInf.symm (fn : infDegreeNodes R₁)) = fn :=
              eInf.apply_symm_apply (fn : infDegreeNodes R₁)
            have hstep :
                mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm (@Term.func _ _ 0 fn ts)) =
                  Term.func (decomposedConst (eInf (eInf.symm (fn : infDegreeNodes R₁))))
                    Fin.elim0 := rfl
            rw [hstep, hfn]
            congr 1; funext j; exact Fin.elim0 j
          | succ _ => exact PEmpty.elim fn
      intro α k ψ
      induction ψ with
      | falsum => rfl
      | equal t₁ t₂ =>
        change BoundedFormula.equal (mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm t₁))
          (mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm t₂)) = BoundedFormula.equal t₁ t₂
        rw [hterm, hterm]
      | @rel _ l r ts =>
        match l, r with
        | 2, DecomposedRel.S_rel =>
          have hstep :
              mapDecomposedBoundedFormula eInf
                (mapDecomposedBoundedFormula eInf.symm
                  (BoundedFormula.rel (l := 2) DecomposedRel.S_rel ts)) =
              BoundedFormula.rel (l := 2) DecomposedRel.S_rel
                ![mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm (ts 0)),
                  mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm (ts 1))] := rfl
          rw [hstep]
          congr 1; ext j; fin_cases j <;> simp [hterm]
        | 2, DecomposedRel.P_rel =>
          have hstep :
              mapDecomposedBoundedFormula eInf
                (mapDecomposedBoundedFormula eInf.symm
                  (BoundedFormula.rel (l := 2) DecomposedRel.P_rel ts)) =
              BoundedFormula.rel (l := 2) DecomposedRel.P_rel
                ![mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm (ts 0)),
                  mapDecomposedTerm eInf (mapDecomposedTerm eInf.symm (ts 1))] := rfl
          rw [hstep]
          congr 1; ext j; fin_cases j <;> simp [hterm]
      | imp ψ₁ ψ₂ ih₁ ih₂ =>
        change BoundedFormula.imp
          (mapDecomposedBoundedFormula eInf (mapDecomposedBoundedFormula eInf.symm ψ₁))
          (mapDecomposedBoundedFormula eInf (mapDecomposedBoundedFormula eInf.symm ψ₂)) =
          BoundedFormula.imp ψ₁ ψ₂
        rw [ih₁, ih₂]
      | all ψ₁ ih =>
        change BoundedFormula.all
          (mapDecomposedBoundedFormula eInf (mapDecomposedBoundedFormula eInf.symm ψ₁)) =
          BoundedFormula.all ψ₁
        rw [ih]
    let mapUE_elem := isElementaryEmbedding_of_exists_equiv mapUE fun m a v ↦ by
      by_cases hv_in : v ∈ Set.range mapUE
      · exact ⟨Language.Equiv.refl _ _, fun _ ↦ rfl, hv_in⟩
      · have hv_ned₁ : ∀ t₁ : infDegreeNodes R₁, v ≠ d₁_ue t₁ := by
          intro t₁ heq
          let t₀ := eInf.symm t₁
          have ht₀ : (eInf t₀).1 = t₁.1 := congrArg Subtype.val (eInf.apply_symm_apply t₁)
          refine hv_in ⟨pure t₀.1, ?_⟩
          change pure (e t₀.1) = v
          rw [← infDegreeNodesEquivOfElementary_apply hR₀ hR₁ e t₀, ht₀]
          exact heq.symm
        let p₀ : Set ((decomposedLang (infDegreeNodes R₀)).Formula (Fin 1)) :=
          Set.range fun n : ℕ ↦ mapDecomposedFormula eInf.symm (ballTypeFormula hR₁ v n)
        have hp₀_count : p₀.Countable := Set.countable_range _
        have _ : ∀ _ : I, Nonempty A₀ := fun _ ↦ hA₀
        have hp₀_fin : ∀ s : Finset ((decomposedLang (infDegreeNodes R₀)).Formula (Fin 1)),
            (↑s : Set _) ⊆ p₀ →
            ∃ a₀ : A₀, ∀ φ ∈ s,
              @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₀
                (structCirc R₀) (Fin 1) φ ![a₀] := by
          intro s hs
          let l : List ((decomposedLang (infDegreeNodes R₀)).Formula (Fin 1)) := s.toList
          let conj : (decomposedLang (infDegreeNodes R₀)).Formula (Fin 1) := l.foldr (· ⊓ ·) ⊤
          let sentEx : (decomposedLang (infDegreeNodes R₀)).Sentence :=
            BoundedFormula.exs (BoundedFormula.relabel Sum.inr conj)
          have hreal₁_all : ∀ φ ∈ s,
              @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Language.Ultrapower D A₁)
                (reindexDecomposedStructure eInf (structSharp R₁ D)) (Fin 1) φ ![f₁ v] := by
            intro φ hφ
            obtain ⟨n, rfl⟩ := hs hφ
            change @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀))
                (Language.Ultrapower D A₁)
                (reindexDecomposedStructure eInf (structSharp R₁ D)) (Fin 1) 0
                (mapDecomposedBoundedFormula eInf.symm (ballTypeFormula hR₁ v n)) ![f₁ v] default
            rw [← realize_mapDecomposedBoundedFormula_iff eInf (structSharp R₁ D) _ ![f₁ v] default,
              hround_bf]
            let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Ultrafilter A₁) :=
              structFlat R₁
            let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D A₁) :=
              structSharp R₁ D
            have hv_ne_d₁ : ∀ t₁ : infDegreeNodes R₁, f₁ v ≠ d₁_star t₁ := fun t₁ heq ↦
              hv_ned₁ t₁ (f₁.injective (heq.trans (hf₁_pure t₁.1).symm))
            exact ((realize_ballType_iff_nonempty_pointedPOmegaIso hR₁ S₁_star P₁_star d₁_star
              (structSharp_hd_iso R₁ D) v (f₁ v) hv_ne_d₁).mpr (hf₁_iso v))
              (ballTypeFormula hR₁ v n) ⟨n, rfl⟩
          have hsent₁ : @Sentence.Realize (decomposedLang (infDegreeNodes R₀))
              (Language.Ultrapower D A₁)
              (reindexDecomposedStructure eInf (structSharp R₁ D)) sentEx := by
            refine BoundedFormula.realize_exs.mpr ⟨fun _ ↦ f₁ v, ?_⟩
            have hlist₁ : ∀ (xs : List ((decomposedLang (infDegreeNodes R₀)).Formula (Fin 1))),
                (∀ φ ∈ xs, φ ∈ s) →
                @Formula.Realize (decomposedLang (infDegreeNodes R₀))
                  (Language.Ultrapower D A₁)
                  (reindexDecomposedStructure eInf (structSharp R₁ D)) (Fin 1)
                  (xs.foldr (· ⊓ ·) ⊤) (fun _ : Fin 1 ↦ f₁ v) := by
              intro xs hxs
              induction xs with
              | nil => exact Formula.realize_top.mpr trivial
              | cons ψ rest ih =>
                rw [List.foldr_cons, Formula.realize_inf]
                refine ⟨?_, ih fun φ hφ ↦ hxs φ (List.mem_cons_of_mem _ hφ)⟩
                have hvec : (fun _ : Fin 1 ↦ f₁ v) = ![f₁ v] := by ext j; fin_cases j; rfl
                rw [hvec]
                exact hreal₁_all ψ (hxs ψ List.mem_cons_self)
            have hlist_s := hlist₁ l fun φ hφ ↦ Finset.mem_toList.mp hφ
            rw [BoundedFormula.realize_relabel]
            suffices h : @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀))
                (Language.Ultrapower D A₁)
                (reindexDecomposedStructure eInf (structSharp R₁ D)) (Fin 1) 0 conj
                (Sum.elim (default : Fin 0 → Language.Ultrapower D A₁)
                  ((fun _ : Fin 1 ↦ f₁ v) ∘ Fin.castAdd 0) ∘ Sum.inr)
                ((fun _ : Fin 1 ↦ f₁ v) ∘ (Fin.natAdd 1 : Fin 0 → Fin (1 + 0))) =
                @Formula.Realize (decomposedLang (infDegreeNodes R₀))
                  (Language.Ultrapower D A₁)
                  (reindexDecomposedStructure eInf (structSharp R₁ D)) (Fin 1)
                  conj (fun _ : Fin 1 ↦ f₁ v) from (iff_of_eq h).mpr hlist_s
            congr 1
            ext j; exact Fin.elim0 j
          have hsent₀ : @Sentence.Realize (decomposedLang (infDegreeNodes R₀))
              (Language.Ultrapower D A₀) (structSharp R₀ D) sentEx :=
            (e_sharp.map_sentence sentEx).mpr hsent₁
          have hsent_base : @Sentence.Realize (decomposedLang (infDegreeNodes R₀))
              A₀ (structCirc R₀) sentEx := by
            let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
            have hstr₀ : structSharp R₀ D =
                (Ultraproduct.structure :
                  (decomposedLang (infDegreeNodes R₀)).Structure
                    ((D : Filter I).Product (fun _ ↦ A₀))) :=
              structSharp_eq_ultrapower_structCirc R₀ D
            have hsent₀_ultra : @Sentence.Realize (decomposedLang (infDegreeNodes R₀))
                ((D : Filter I).Product (fun _ ↦ A₀)) Ultraproduct.structure sentEx := by
              rw [← hstr₀]; exact hsent₀
            have hvec_empty : (fun j : Empty ↦ (((fun _ : I ↦ (Empty.elim j : A₀)) : I → A₀) :
                (D : Filter I).Product (fun _ ↦ A₀))) = default :=
              Subsingleton.elim _ _
            have hlos := (Ultraproduct.realize_formula_cast
              (L := decomposedLang (infDegreeNodes R₀)) (M := fun _ : I ↦ A₀) (u := D)
              sentEx (fun j : Empty ↦ fun _ : I ↦ (Empty.elim j : A₀))).mp
              (by rw [hvec_empty]; exact hsent₀_ultra)
            obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hlos
            rw [Set.mem_ofPred_eq] at hi
            have hvec_i : (fun j : Empty ↦ (Empty.elim j : A₀)) = default :=
              Subsingleton.elim _ _
            rwa [hvec_i] at hi
          obtain ⟨y, hy⟩ := BoundedFormula.realize_exs.mp hsent_base
          rw [BoundedFormula.realize_relabel] at hy
          have hvec_y : (Sum.elim (default : Fin 0 → A₀) (y ∘ Fin.castAdd 0) ∘ Sum.inr) = y := by
            ext j; simp
          have hnat_y : (y ∘ (Fin.natAdd 1 : Fin 0 → Fin (1 + 0))) = default :=
            Subsingleton.elim _ _
          have hy' : @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀))
              A₀ (structCirc R₀) (Fin 1) 0 conj y default := by
            simpa [hvec_y, hnat_y] using hy
          have hlist₀ : ∀ (xs : List ((decomposedLang (infDegreeNodes R₀)).Formula (Fin 1))),
              @Formula.Realize (decomposedLang (infDegreeNodes R₀))
                A₀ (structCirc R₀) (Fin 1) (xs.foldr (· ⊓ ·) ⊤) y →
              ∀ φ ∈ xs,
                @Formula.Realize (decomposedLang (infDegreeNodes R₀))
                  A₀ (structCirc R₀) (Fin 1) φ y := by
            intro xs hxs φ hφ
            induction xs with
            | nil => cases hφ
            | cons ψ rest ih =>
              rw [List.foldr_cons, Formula.realize_inf] at hxs
              rcases List.mem_cons.mp hφ with rfl | hφ'
              · exact hxs.1
              · exact ih hxs.2 hφ'
          refine ⟨y 0, fun φ hφ ↦ ?_⟩
          have h1 := hlist₀ l hy' φ (Finset.mem_toList.mpr hφ)
          have hvec : y = ![y 0] := by ext j; fin_cases j; rfl
          rwa [hvec] at h1
        obtain ⟨y₀, hy₀_real_up⟩ := (hD.isAlephOneIncomplete hkappa_ge).exists_realize_of_countable
          (M := A₀) p₀ hp₀_count hp₀_fin
        have hy₀_real : ∀ φ ∈ p₀,
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Language.Ultrapower D A₀)
              (structSharp R₀ D) (Fin 1) φ ![y₀] := by
          intro φ hφ
          let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
          have hstr₀ : structSharp R₀ D =
              (Ultraproduct.structure :
                (decomposedLang (infDegreeNodes R₀)).Structure
                  ((D : Filter I).Product (fun _ ↦ A₀))) :=
            structSharp_eq_ultrapower_structCirc R₀ D
          rw [hstr₀]
          exact hy₀_real_up φ hφ
        have hey₀_ballType : ∀ φ ∈ ballType hR₁ v,
            @Formula.Realize (decomposedLang (infDegreeNodes R₁)) (Language.Ultrapower D A₁)
              (structSharp R₁ D) (Fin 1) φ ![e_sharp y₀] := by
          rintro _ ⟨n, rfl⟩
          have hy₀_n := hy₀_real _ ⟨n, rfl⟩
          have hvec₀ : (e_sharp ∘ (![y₀] : Fin 1 → Language.Ultrapower D A₀)) = ![e_sharp y₀] := by
            ext j; fin_cases j; rfl
          have he₁ := (e_sharp.map_formula
            (mapDecomposedFormula eInf.symm (ballTypeFormula hR₁ v n)) ![y₀]).mpr hy₀_n
          rw [hvec₀] at he₁
          change @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀))
            (Language.Ultrapower D A₁)
            (reindexDecomposedStructure eInf (structSharp R₁ D)) (Fin 1) 0
            (mapDecomposedBoundedFormula eInf.symm (ballTypeFormula hR₁ v n))
            ![e_sharp y₀] default at he₁
          rw [← realize_mapDecomposedBoundedFormula_iff eInf (structSharp R₁ D) _
            ![e_sharp y₀] default, hround_bf] at he₁
          exact he₁
        obtain ⟨η_v_ey₀⟩ := lemma_26_i hR₁ D v (e_sharp y₀) hey₀_ballType
        have hey₀_ne : ∀ t₁ : infDegreeNodes R₁, e_sharp y₀ ≠ d₁_star t₁ := by
          intro t₁ heq
          have h0 := hey₀_ballType (ballTypeFormula hR₁ v 0) ⟨0, rfl⟩
          let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D A₁) :=
            structSharp R₁ D
          obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp h0
          have h1 := (BoundedFormula.realize_inf.mp hxs).1
          have h2 := (BoundedFormula.realize_inf.mp h1).1
          have h3 := (BoundedFormula.realize_inf.mp h2).2
          have h4 := BoundedFormula.realize_iInf.mp h3 (t₁, ⟨0, Nat.zero_lt_succ _⟩)
          exact (BoundedFormula.realize_not.mp h4) heq.symm
        have hy₀_ne_d₀ : ∀ t₀ : infDegreeNodes R₀, y₀ ≠ d₀_star t₀ := by
          intro t₀ heq
          refine hey₀_ne (eInf t₀) ?_
          change e_sharp y₀ = Language.Ultrapower.const D (eInf t₀).1
          rw [heq]
          change e_sharp (Language.Ultrapower.const D t₀.1) = _
          rw [he_sharp_const, infDegreeNodesEquivOfElementary_apply]
        have hex_nonp_seed : ∃ u_seed : Ultrafilter A₀, (∀ c₀ : A₀, u_seed ≠ pure c₀) ∧
            Nonempty (PointedPOmegaIso S₀_ue P₀_ue d₀_ue S₀_star P₀_star d₀_star u_seed y₀) := by
          by_cases hy₀_diag : ∃ c₀ : A₀, y₀ = Language.Ultrapower.const D c₀
          · obtain ⟨c₀, rfl⟩ := hy₀_diag
            have hey₀_eq : e_sharp (Language.Ultrapower.const D c₀) =
                Language.Ultrapower.const D (e c₀) := he_sharp_const c₀
            have η_v_const : PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_star P₁_star d₁_star
                v (Language.Ultrapower.const D (e c₀)) := by
              rwa [hey₀_eq] at η_v_ey₀
            exact exists_nonprincipal_pointedPOmegaIso_of_const_image
              hR₀ hR₁ e D f₁ hf₁_pure v hv_in hv_ned₁ c₀ η_v_const
          · push Not at hy₀_diag
            have hcount := lemma_26_ii hR₀ D y₀ hy₀_diag
            have hpos : (0 : Cardinal.{u}) <
                (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
              Cardinal.power_pos ((2 : Cardinal.{u}) ^ ℵ₀) two_pos
            by_contra hnone
            push Not at hnone
            have hempty : {S : Set (Ultrafilter A₀) |
                ∃ u : Ultrafilter A₀, (∀ c₀ : A₀, u ≠ pure c₀) ∧
                  Nonempty (PointedPOmegaIso S₀_ue P₀_ue d₀_ue S₀_star P₀_star d₀_star u y₀) ∧
                  reachOmega S₀_ue u = S} = ∅ := by
              ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨u, hu, hη, _⟩; exact (hnone u hu).elim hη.some
            rw [hempty] at hcount
            simp at hcount
            exact not_lt_of_ge hcount.le hpos
        obtain ⟨u_seed, hu_seed_nonp, ⟨η_seed_y₀⟩⟩ := hex_nonp_seed
        let x₀ := f₀ u_seed
        have hx₀_nondiag : ∀ c₀ : A₀, x₀ ≠ Language.Ultrapower.const D c₀ := fun c₀ heq ↦
          hu_seed_nonp c₀ (f₀.injective (heq.trans (hf₀_pure c₀).symm))
        have hcount_seed := lemma_26_ii hR₀ D x₀ hx₀_nondiag
        rw [Cardinal.lift_id] at hcount_seed
        have hcount₀ : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
            #{S : Set (Ultrafilter A₀) |
              ∃ u : Ultrafilter A₀, (∀ c₀ : A₀, u ≠ pure c₀) ∧
                Nonempty (PointedPOmegaIso S₀_ue P₀_ue d₀_ue S₀_star P₀_star d₀_star u y₀) ∧
                reachOmega S₀_ue u = S} := by
          refine hcount_seed.trans (Cardinal.mk_le_of_injective (f := fun S ↦
            ⟨S.1, by
              obtain ⟨u, hu, ⟨η⟩, hS⟩ := S.2
              obtain ⟨η_seed_x₀⟩ := hf₀_iso u_seed
              exact ⟨u, hu, ⟨η.trans (η_seed_x₀.symm.trans η_seed_y₀)⟩, hS⟩⟩)
            fun S₁ S₂ h ↦ Subtype.ext (Subtype.mk.inj h))
        let Avoid : Set (Set (Ultrafilter A₁)) :=
          Set.range fun i : Fin m ↦ reachOmega S₁_ue (Ultrafilter.map e (a i))
        have hAvoid_lt : #Avoid < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
          lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _)
            (le_of_lt (lt_trans (Cardinal.cantor ℵ₀) (Cardinal.cantor ((2 : Cardinal.{u}) ^ ℵ₀))))
        let Good₀ := {S : Set (Ultrafilter A₀) |
          ∃ u : Ultrafilter A₀, (∀ c₀ : A₀, u ≠ pure c₀) ∧
            Nonempty (PointedPOmegaIso S₀_ue P₀_ue d₀_ue S₀_star P₀_star d₀_star u y₀) ∧
            reachOmega S₀_ue u = S}
        have hex_good : ∃ S : Good₀,
            reachOmega S₁_ue (Ultrafilter.map e (Classical.choose S.2)) ∉ Avoid := by
          by_contra hall
          push Not at hall
          let mapG : Good₀ → Avoid := fun S ↦
            ⟨reachOmega S₁_ue (Ultrafilter.map e (Classical.choose S.2)), hall S⟩
          have hmapG_inj : Function.Injective mapG := by
            intro S₁ S₂ h
            have hcomp := hmapUE_comp_inj (congrArg Subtype.val h)
            exact Subtype.ext (by
              rw [← (Classical.choose_spec S₁.2).2.2, ← (Classical.choose_spec S₂.2).2.2]
              exact hcomp)
          exact not_lt_of_ge (hcount₀.trans (Cardinal.mk_le_of_injective hmapG_inj)) hAvoid_lt
        obtain ⟨S_good, hS_avoid⟩ := hex_good
        let u₀ := Classical.choose S_good.2
        obtain ⟨hu₀_nonp, ⟨η_uy₀⟩, _⟩ := Classical.choose_spec S_good.2
        have hmap_u₀_nonp : ∀ c₁ : A₁, Ultrafilter.map e u₀ ≠ pure c₁ := by
          intro c₁ heq
          obtain ⟨c₀, hc₀, _⟩ := (ultrafilter_map_eq_pure_iff e.injective).mp heq
          exact hu₀_nonp c₀ hc₀
        have hmap_u₀_ned₁ : ∀ t₁ : infDegreeNodes R₁, Ultrafilter.map e u₀ ≠ d₁_ue t₁ :=
          fun t₁ ↦ hmap_u₀_nonp t₁.1
        have he_u₀_ballType : ∀ φ ∈ ballType hR₁ (Ultrafilter.map e u₀),
            @Formula.Realize (decomposedLang (infDegreeNodes R₁)) (Language.Ultrapower D A₁)
              (structSharp R₁ D) (Fin 1) φ ![e_sharp y₀] := by
          rintro _ ⟨n, rfl⟩
          have hball_u₀_y₀ : @Formula.Realize (decomposedLang (infDegreeNodes R₀))
              (Language.Ultrapower D A₀) (structSharp R₀ D) (Fin 1)
              (ballTypeFormula hR₀ u₀ n) ![y₀] :=
            ((realize_ballType_iff_nonempty_pointedPOmegaIso hR₀ S₀_star P₀_star d₀_star
              (structSharp_hd_iso R₀ D) u₀ y₀ hy₀_ne_d₀).mpr ⟨η_uy₀⟩)
              (ballTypeFormula hR₀ u₀ n) ⟨n, rfl⟩
          have hvec₀ : (e_sharp ∘ (![y₀] : Fin 1 → Language.Ultrapower D A₀)) = ![e_sharp y₀] := by
            ext j; fin_cases j; rfl
          have he₁ := (e_sharp.map_formula (ballTypeFormula hR₀ u₀ n) ![y₀]).mpr hball_u₀_y₀
          rw [hvec₀] at he₁
          have hreidx_sharp₁ : reindexDecomposedStructure eInf (structSharp R₁ D) =
              mkDecomposedStructure S₁_star P₁_star
                (fun t₀ : infDegreeNodes R₀ ↦ d₁_star (eInf t₀)) := by
            refine Structure.ext ?_ ?_
            · funext m fn x
              cases m with | zero => rfl | succ _ => exact PEmpty.elim fn
            · funext m r x
              cases m with
              | zero => exact PEmpty.elim r
              | succ l =>
                cases l with
                | zero => exact PEmpty.elim r
                | succ k => cases k with | zero => cases r <;> rfl | succ _ => exact PEmpty.elim r
          have he₁' : @Formula.Realize (decomposedLang (infDegreeNodes R₀))
              (Language.Ultrapower D A₁)
              (mkDecomposedStructure S₁_star P₁_star
                (fun t₀ : infDegreeNodes R₀ ↦ d₁_star (eInf t₀)))
              (Fin 1) (ballTypeFormula hR₀ u₀ n) ![e_sharp y₀] :=
            hreidx_sharp₁ ▸ he₁
          obtain ⟨η_u₀_ey₀⟩ := (realize_ballTypeFormula_iff hR₀ n S₁_star P₁_star
            (fun t₀ : infDegreeNodes R₀ ↦ d₁_star (eInf t₀))
            (fun t₀ z ↦ structSharp_hd_iso R₁ D (eInf t₀) z) u₀ (e_sharp y₀)
            (fun t₀ ↦ hey₀_ne (eInf t₀))).mp he₁'
          have himg_eq := map_reachBall_eq hR₀ hR₁ e n u₀
          let bEquiv : reachBall S₀_ue n u₀ ≃ reachBall S₁_ue n (Ultrafilter.map e u₀) :=
            { toFun := fun x ↦ ⟨Ultrafilter.map e x.1, himg_eq ▸ ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦
                let hy : y.1 ∈ (Ultrafilter.map e) '' (reachBall S₀_ue n u₀) :=
                  himg_eq.symm ▸ y.2
                ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
              left_inv := fun x ↦ by
                have hy : Ultrafilter.map e x.1 ∈ (Ultrafilter.map e) '' (reachBall S₀_ue n u₀) :=
                  ⟨x.1, x.2, rfl⟩
                exact Subtype.ext
                  (ultrafilter_map_injective e.injective (Classical.choose_spec hy).2)
              right_inv := fun y ↦ by
                have hy : y.1 ∈ (Ultrafilter.map e) '' (reachBall S₀_ue n u₀) :=
                  himg_eq.symm ▸ y.2
                exact Subtype.ext (Classical.choose_spec hy).2 }
          let η_ball_map : PointedPBallIso S₁_ue P₁_ue d₁_ue S₁_star P₁_star d₁_star
              n (Ultrafilter.map e u₀) (e_sharp y₀) :=
            { toBallIso :=
              { toEquiv := bEquiv.symm.trans η_u₀_ey₀.toBallIso.toEquiv
                map_root := by
                  have hsym : bEquiv.symm ⟨Ultrafilter.map e u₀, mem_reachBall_self S₁_ue n _⟩ =
                      ⟨u₀, mem_reachBall_self S₀_ue n u₀⟩ :=
                    bEquiv.symm_apply_eq.mpr rfl
                  change η_u₀_ey₀.toBallIso (bEquiv.symm _) = ⟨e_sharp y₀, _⟩
                  rw [hsym]
                  exact η_u₀_ey₀.toBallIso.map_root
                map_rel_iff' := by
                  intro x y
                  have hx_eq : Ultrafilter.map e (bEquiv.symm x).1 = x.1 :=
                    congrArg Subtype.val (bEquiv.apply_symm_apply x)
                  have hy_eq : Ultrafilter.map e (bEquiv.symm y).1 = y.1 :=
                    congrArg Subtype.val (bEquiv.apply_symm_apply y)
                  refine (η_u₀_ey₀.toBallIso.map_rel_iff (bEquiv.symm x) (bEquiv.symm y)).trans ?_
                  change ((bEquiv.symm x).1, (bEquiv.symm y).1) ∈ S₀_ue ↔ (x.1, y.1) ∈ S₁_ue
                  rw [← hx_eq, ← hy_eq]
                  exact (SetRel.map_mem_ultrafilterExtension_iff e.injective he_S _ _).symm }
              map_left_rel_iff' := by
                intro x t₁
                let t₀ := eInf.symm t₁
                have ht₀ : (eInf t₀).1 = t₁.1 := congrArg Subtype.val (eInf.apply_symm_apply t₁)
                have hx_eq : Ultrafilter.map e (bEquiv.symm x).1 = x.1 :=
                  congrArg Subtype.val (bEquiv.apply_symm_apply x)
                have hd_eq : d₁_star (eInf t₀) = d₁_star t₁ := by
                  change Language.Ultrapower.const D (eInf t₀).1 = Language.Ultrapower.const D t₁.1
                  rw [ht₀]
                have hd_ue_eq : Ultrafilter.map e (d₀_ue t₀) = d₁_ue t₁ := by
                  change Ultrafilter.map e (pure t₀.1) = pure t₁.1
                  rw [Ultrafilter.map_pure, ← ht₀, infDegreeNodesEquivOfElementary_apply]
                have hleft := η_u₀_ey₀.map_left_rel_iff (bEquiv.symm x) t₀
                rw [hd_eq] at hleft
                refine hleft.trans ?_
                change ((bEquiv.symm x).1, d₀_ue t₀) ∈ P₀_ue ↔ (x.1, d₁_ue t₁) ∈ P₁_ue
                rw [← hd_ue_eq, ← hx_eq]
                exact (SetRel.map_mem_ultrafilterExtension_iff e.injective he_P _ _).symm
              map_right_rel_iff' := by
                intro t₁ y
                let t₀ := eInf.symm t₁
                have ht₀ : (eInf t₀).1 = t₁.1 := congrArg Subtype.val (eInf.apply_symm_apply t₁)
                have hy_eq : Ultrafilter.map e (bEquiv.symm y).1 = y.1 :=
                  congrArg Subtype.val (bEquiv.apply_symm_apply y)
                have hd_eq : d₁_star (eInf t₀) = d₁_star t₁ := by
                  change Language.Ultrapower.const D (eInf t₀).1 = Language.Ultrapower.const D t₁.1
                  rw [ht₀]
                have hd_ue_eq : Ultrafilter.map e (d₀_ue t₀) = d₁_ue t₁ := by
                  change Ultrafilter.map e (pure t₀.1) = pure t₁.1
                  rw [Ultrafilter.map_pure, ← ht₀, infDegreeNodesEquivOfElementary_apply]
                have hright := η_u₀_ey₀.map_right_rel_iff t₀ (bEquiv.symm y)
                rw [hd_eq] at hright
                refine hright.trans ?_
                change (d₀_ue t₀, (bEquiv.symm y).1) ∈ P₀_ue ↔ (d₁_ue t₁, y.1) ∈ P₁_ue
                rw [← hd_ue_eq, ← hy_eq]
                exact (SetRel.map_mem_ultrafilterExtension_iff e.injective he_P _ _).symm }
          exact (realize_ballTypeFormula_iff hR₁ n S₁_star P₁_star d₁_star
            (structSharp_hd_iso R₁ D) (Ultrafilter.map e u₀) (e_sharp y₀)
            (fun t₁ ↦ hey₀_ne t₁)).mpr ⟨η_ball_map⟩
        obtain ⟨η_map_ey₀⟩ := lemma_26_i hR₁ D (Ultrafilter.map e u₀) (e_sharp y₀) he_u₀_ballType
        let η_swap : PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue
            v (Ultrafilter.map e u₀) :=
          η_v_ey₀.trans η_map_ey₀.symm
        have hne_comp : reachOmega S₁_ue v ≠ reachOmega S₁_ue (Ultrafilter.map e u₀) := by
          intro heq
          have hv_mem : v ∈ reachOmega S₁_ue (Ultrafilter.map e u₀) := by
            rw [← heq]; exact mem_reachOmega_self S₁_ue v
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv_mem
          have hv_mem_img : v ∈ (Ultrafilter.map e) '' (reachBall S₀_ue k u₀) := by
            rw [map_reachBall_eq hR₀ hR₁ e k u₀]; exact hk
          obtain ⟨w, _, rfl⟩ := hv_mem_img
          exact hv_in ⟨w, rfl⟩
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Ultrafilter A₁) := structFlat R₁
        let σ₁ : @Language.Equiv (decomposedLang (infDegreeNodes R₁))
            (Ultrafilter A₁) (Ultrafilter A₁) (structFlat R₁) (structFlat R₁) :=
          swapOmegaComponentEquiv (structFlat_hd_iso R₁) (fun u v ↦ structFlat_P_endpoints u v)
            hv_ned₁ hmap_u₀_ned₁ hne_comp η_swap
        let σ : @Language.Equiv (decomposedLang (infDegreeNodes R₀))
            (Ultrafilter A₁) (Ultrafilter A₁)
            (reindexDecomposedStructure eInf (structFlat R₁))
            (reindexDecomposedStructure eInf (structFlat R₁)) :=
          { toEquiv := σ₁.toEquiv
            map_fun' := by
              intro r fn x
              match r, fn with
              | 0, w =>
                let w₀ : infDegreeNodes R₀ := w
                exact σ₁.map_fun (decomposedConst (eInf w₀)) x
              | _ + 1, f => exact PEmpty.elim f
            map_rel' := by
              intro r rel x
              match r, rel with
              | 2, DecomposedRel.S_rel => exact σ₁.map_rel (decomposedSRel _) x
              | 2, DecomposedRel.P_rel => exact σ₁.map_rel (decomposedPRel _) x
              | 0, r => exact PEmpty.elim r
              | 1, r => exact PEmpty.elim r
              | _ + 3, r => exact PEmpty.elim r }
        refine ⟨σ, fun i ↦ ?_, ⟨u₀, ?_⟩⟩
        · have hdisj_v : Disjoint (reachOmega S₁_ue v)
              (reachOmega S₁_ue (Ultrafilter.map e (a i))) :=
            reachOmega_disjoint_of_ne fun heq ↦ by
              have hv_mem : v ∈ reachOmega S₁_ue (Ultrafilter.map e (a i)) := by
                rw [← heq]; exact mem_reachOmega_self S₁_ue v
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv_mem
              have hv_mem_img : v ∈ (Ultrafilter.map e) '' (reachBall S₀_ue k (a i)) := by
                rw [map_reachBall_eq hR₀ hR₁ e k (a i)]; exact hk
              obtain ⟨w, _, rfl⟩ := hv_mem_img
              exact hv_in ⟨w, rfl⟩
          have hnot_v : Ultrafilter.map e (a i) ∉ reachOmega S₁_ue v :=
            Set.disjoint_right.mp hdisj_v (mem_reachOmega_self S₁_ue _)
          have hdisj_u₀ : Disjoint (reachOmega S₁_ue (Ultrafilter.map e u₀))
              (reachOmega S₁_ue (Ultrafilter.map e (a i))) :=
            reachOmega_disjoint_of_ne fun heq ↦ hS_avoid ⟨i, heq.symm⟩
          have hnot_u₀ : Ultrafilter.map e (a i) ∉ reachOmega S₁_ue (Ultrafilter.map e u₀) :=
            Set.disjoint_right.mp hdisj_u₀ (mem_reachOmega_self S₁_ue _)
          have hσ₁_apply : ∀ u : Ultrafilter A₁, σ₁ u =
              if h1 : u ∈ reachOmega S₁_ue v then (η_swap.toOmegaIso.toEquiv ⟨u, h1⟩).1
              else if h2 : u ∈ reachOmega S₁_ue (Ultrafilter.map e u₀) then
                (η_swap.toOmegaIso.symm.toEquiv ⟨u, h2⟩).1
              else u := fun _ ↦ rfl
          have hmap_ai : mapUE (a i) = Ultrafilter.map e (a i) := rfl
          change σ₁ (mapUE (a i)) = mapUE (a i)
          rw [hmap_ai, hσ₁_apply, dite_eq_right hnot_v, dite_eq_right hnot_u₀]
        · have hv_self : v ∈ reachOmega S₁_ue v := mem_reachOmega_self S₁_ue v
          have hσ₁_v : σ₁ v = (η_swap.toOmegaIso.toEquiv ⟨v, hv_self⟩).1 :=
            dite_eq_left hv_self
          change mapUE u₀ = σ₁ v
          rw [hσ₁_v]
          exact (congrArg Subtype.val η_swap.apply_root).symm
    let _ : (graphConstLang (infDegreeNodes R₀)).Structure (Ultrafilter A₀) := graphConstFlat R₀
    let _ : (graphConstLang (infDegreeNodes R₁)).Structure (Ultrafilter A₁) := graphConstFlat R₁
    have _ : (graphToGraphConstLHom (infDegreeNodes R₀)).IsExpansionOn (Ultrafilter A₀) :=
      ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ by cases r; rfl⟩
    have _ : (graphToGraphConstLHom (infDegreeNodes R₁)).IsExpansionOn (Ultrafilter A₁) :=
      ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ by cases r; rfl⟩
    exact
    { toFun := Ultrafilter.map e
      map_formula' := fun {m} φ x ↦ by
        let ψ₀ : (graphConstLang (infDegreeNodes R₀)).Formula (Fin m) :=
          (graphToGraphConstLHom (infDegreeNodes R₀)).onFormula φ
        let ψ₁ : (graphConstLang (infDegreeNodes R₁)).Formula (Fin m) :=
          (graphToGraphConstLHom (infDegreeNodes R₁)).onFormula φ
        have h1 : @Formula.Realize Language.graph (Ultrafilter A₁)
            R₁.ultrafilterExtension.toGraphStructure (Fin m) φ (Ultrafilter.map e ∘ x) ↔
            @Formula.Realize (decomposedLang (infDegreeNodes R₁)) (Ultrafilter A₁)
              (structFlat R₁) (Fin m) (sharpFormula ψ₁) (Ultrafilter.map e ∘ x) :=
          (LHom.realize_onFormula (graphToGraphConstLHom (infDegreeNodes R₁)) φ).symm.trans
            (lem_transfer_ue R₁ ψ₁ (Ultrafilter.map e ∘ x)).symm
        have h2 : @Formula.Realize Language.graph (Ultrafilter A₀)
            R₀.ultrafilterExtension.toGraphStructure (Fin m) φ x ↔
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Ultrafilter A₀)
              (structFlat R₀) (Fin m) (sharpFormula ψ₀) x :=
          (LHom.realize_onFormula (graphToGraphConstLHom (infDegreeNodes R₀)) φ).symm.trans
            (lem_transfer_ue R₀ ψ₀ x).symm
        have hreidx : @Formula.Realize (decomposedLang (infDegreeNodes R₁)) (Ultrafilter A₁)
            (structFlat R₁) (Fin m) (sharpFormula ψ₁) (Ultrafilter.map e ∘ x) ↔
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Ultrafilter A₁)
              (reindexDecomposedStructure eInf (structFlat R₁)) (Fin m)
              (mapDecomposedFormula eInf.symm (sharpFormula ψ₁)) (Ultrafilter.map e ∘ x) := by
          have h := realize_mapDecomposedBoundedFormula_iff eInf (structFlat R₁)
            (mapDecomposedFormula eInf.symm (sharpFormula ψ₁)) (Ultrafilter.map e ∘ x) default
          have hr : mapDecomposedBoundedFormula eInf
              (mapDecomposedFormula eInf.symm (sharpFormula ψ₁)) = sharpFormula ψ₁ :=
            hround_bf (sharpFormula ψ₁)
          rw [hr] at h
          exact h
        have hsharp_eq :
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Ultrafilter A₁)
              (reindexDecomposedStructure eInf (structFlat R₁)) (Fin m)
              (mapDecomposedFormula eInf.symm (sharpFormula ψ₁)) (Ultrafilter.map e ∘ x) ↔
            @Formula.Realize (decomposedLang (infDegreeNodes R₀)) (Ultrafilter A₁)
              (reindexDecomposedStructure eInf (structFlat R₁)) (Fin m)
              (sharpFormula ψ₀) (Ultrafilter.map e ∘ x) := by
          let _ : (decomposedLang (infDegreeNodes R₀)).Structure (Ultrafilter A₁) :=
            reindexDecomposedStructure eInf (structFlat R₁)
          have hbf : ∀ {k : ℕ} (χ : Language.graph.BoundedFormula (Fin m) k)
              (v : Fin m → Ultrafilter A₁) (ys : Fin k → Ultrafilter A₁),
              (mapDecomposedBoundedFormula eInf.symm
                (sharpBoundedFormula
                  ((graphToGraphConstLHom (infDegreeNodes R₁)).onBoundedFormula χ))).Realize v ys ↔
              (sharpBoundedFormula
                ((graphToGraphConstLHom (infDegreeNodes R₀)).onBoundedFormula χ)).Realize v ys := by
            intro k χ
            induction χ with
            | falsum => intro _ _; rfl
            | equal t₁ t₂ =>
              intro _ _
              cases t₁ with
              | var _ =>
                cases t₂ with
                | var _ => rfl
                | func fn _ => exact isEmptyElim fn
              | func fn _ => exact isEmptyElim fn
            | @rel n' l r ts =>
              match l, r with
              | 2, .adj =>
                intro v ys
                have hterm : ∀ t : Language.graph.Term (Fin m ⊕ Fin n'),
                    mapDecomposedTerm eInf.symm
                      (sharpTerm ((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm t)) =
                    sharpTerm ((graphToGraphConstLHom (infDegreeNodes R₀)).onTerm t) := by
                  intro t; cases t with | var _ => rfl | func fn _ => exact isEmptyElim fn
                have hsharp_adj :
                    sharpBoundedFormula
                      ((graphToGraphConstLHom (infDegreeNodes R₁)).onBoundedFormula
                        (BoundedFormula.rel Language.graphRel.adj ts)) =
                    (BoundedFormula.rel (decomposedSRel (infDegreeNodes R₁)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm ∘ ts) i)) ⊔
                    (BoundedFormula.rel (decomposedPRel (infDegreeNodes R₁)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm ∘ ts) i)) :=
                  rfl
                have hsharp_adj₀ :
                    sharpBoundedFormula
                      ((graphToGraphConstLHom (infDegreeNodes R₀)).onBoundedFormula
                        (BoundedFormula.rel Language.graphRel.adj ts)) =
                    (BoundedFormula.rel (decomposedSRel (infDegreeNodes R₀)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₀)).onTerm ∘ ts) i)) ⊔
                    (BoundedFormula.rel (decomposedPRel (infDegreeNodes R₀)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₀)).onTerm ∘ ts) i)) :=
                  rfl
                have hS_eq : mapDecomposedBoundedFormula eInf.symm
                    (BoundedFormula.rel (decomposedSRel (infDegreeNodes R₁)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm ∘ ts) i)) =
                    BoundedFormula.rel (decomposedSRel (infDegreeNodes R₀)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₀)).onTerm ∘ ts) i) := by
                  change BoundedFormula.rel (decomposedSRel (infDegreeNodes R₀))
                    ![mapDecomposedTerm eInf.symm
                        (sharpTerm ((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm (ts 0))),
                      mapDecomposedTerm eInf.symm
                        (sharpTerm ((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm (ts 1)))] =
                    BoundedFormula.rel (decomposedSRel (infDegreeNodes R₀)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₀)).onTerm ∘ ts) i)
                  congr 1; ext j; fin_cases j <;> exact hterm _
                have hP_eq : mapDecomposedBoundedFormula eInf.symm
                    (BoundedFormula.rel (decomposedPRel (infDegreeNodes R₁)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm ∘ ts) i)) =
                    BoundedFormula.rel (decomposedPRel (infDegreeNodes R₀)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₀)).onTerm ∘ ts) i) := by
                  change BoundedFormula.rel (decomposedPRel (infDegreeNodes R₀))
                    ![mapDecomposedTerm eInf.symm
                        (sharpTerm ((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm (ts 0))),
                      mapDecomposedTerm eInf.symm
                        (sharpTerm ((graphToGraphConstLHom (infDegreeNodes R₁)).onTerm (ts 1)))] =
                    BoundedFormula.rel (decomposedPRel (infDegreeNodes R₀)) fun i ↦
                      sharpTerm (((graphToGraphConstLHom (infDegreeNodes R₀)).onTerm ∘ ts) i)
                  congr 1; ext j; fin_cases j <;> exact hterm _
                rw [hsharp_adj, hsharp_adj₀]
                change (mapDecomposedBoundedFormula eInf.symm _ ⊔
                    mapDecomposedBoundedFormula eInf.symm _).Realize v ys ↔ _
                rw [BoundedFormula.realize_sup, hS_eq, hP_eq]
                exact BoundedFormula.realize_sup.symm
            | imp χ₁ χ₂ ih₁ ih₂ =>
              intro v ys
              have hsharp_imp :
                  mapDecomposedBoundedFormula eInf.symm
                    (sharpBoundedFormula
                      ((graphToGraphConstLHom (infDegreeNodes R₁)).onBoundedFormula
                        (χ₁.imp χ₂))) =
                  .imp
                    (mapDecomposedBoundedFormula eInf.symm
                      (sharpBoundedFormula
                        ((graphToGraphConstLHom (infDegreeNodes R₁)).onBoundedFormula χ₁)))
                    (mapDecomposedBoundedFormula eInf.symm
                      (sharpBoundedFormula
                        ((graphToGraphConstLHom (infDegreeNodes R₁)).onBoundedFormula χ₂))) :=
                rfl
              have hsharp_imp₀ :
                  sharpBoundedFormula
                    ((graphToGraphConstLHom (infDegreeNodes R₀)).onBoundedFormula
                      (χ₁.imp χ₂)) =
                  .imp
                    (sharpBoundedFormula
                      ((graphToGraphConstLHom (infDegreeNodes R₀)).onBoundedFormula χ₁))
                    (sharpBoundedFormula
                      ((graphToGraphConstLHom (infDegreeNodes R₀)).onBoundedFormula χ₂)) :=
                rfl
              rw [hsharp_imp, hsharp_imp₀, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
                ih₁, ih₂]
            | all χ₁ ih =>
              intro v ys
              have hsharp_all :
                  mapDecomposedBoundedFormula eInf.symm
                    (sharpBoundedFormula
                      ((graphToGraphConstLHom (infDegreeNodes R₁)).onBoundedFormula
                        χ₁.all)) =
                  .all
                    (mapDecomposedBoundedFormula eInf.symm
                      (sharpBoundedFormula
                        ((graphToGraphConstLHom (infDegreeNodes R₁)).onBoundedFormula χ₁))) :=
                rfl
              have hsharp_all₀ :
                  sharpBoundedFormula
                    ((graphToGraphConstLHom (infDegreeNodes R₀)).onBoundedFormula
                      χ₁.all) =
                  .all
                    (sharpBoundedFormula
                      ((graphToGraphConstLHom (infDegreeNodes R₀)).onBoundedFormula χ₁)) :=
                rfl
              rw [hsharp_all, hsharp_all₀, BoundedFormula.realize_all, BoundedFormula.realize_all]
              exact forall_congr' fun a ↦ ih v (Fin.snoc ys a)
          exact hbf φ (Ultrafilter.map e ∘ x) default
        rw [h1, h2, hreidx, hsharp_eq]
        exact mapUE_elem.map_formula (sharpFormula ψ₀) x }

/-- Theorem 2.10 (`cor:elementary`): if $\mathcal{A}_0 = \langle A_0, R_0 \rangle$ and
$\mathcal{A}_1 = \langle A_1, R_1 \rangle$ are almost bounded and $e : \mathcal{A}_0 \preceq
\mathcal{A}_1$ is an elementary embedding, then $\mathrm{Ultrafilter.map}\ e$ defines an
elementary embedding $\mathcal{A}_0^{\mathrm{ue}} \preceq \mathcal{A}_1^{\mathrm{ue}}$. -/
noncomputable def thm_cor_elementary {A₀ : Type u} {A₁ : Type v}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure) :
    @Language.ElementaryEmbedding Language.graph (Ultrafilter A₀) (Ultrafilter A₁)
      R₀.ultrafilterExtension.toGraphStructure R₁.ultrafilterExtension.toGraphStructure := by
  let R₀' : SetRel (ULift.{v} A₀) (ULift.{v} A₀) := {p | (p.1.down, p.2.down) ∈ R₀}
  let R₁' : SetRel (ULift.{u} A₁) (ULift.{u} A₁) := {p | (p.1.down, p.2.down) ∈ R₁}
  have hfin_inf₀ : (infDegreeNodes R₀').Finite := by
    refine (hR₀.1.preimage (fun t₁ _ t₂ _ h ↦ ULift.down_injective h)).subset fun x hx ↦ ?_
    change (R₀.pred {x.down}).Infinite ∨ (R₀.succ x.down).Infinite
    rw [← Set.infinite_union]
    intro hfin
    refine Set.infinite_union.mpr hx ((hfin.image ULift.up).subset fun y hy ↦ ?_)
    rcases hy with ⟨z, hz, hyz⟩ | h
    · rw [Set.mem_singleton_iff] at hz
      exact ⟨y.down, Or.inl ⟨x.down, rfl, hz ▸ hyz⟩, rfl⟩
    · exact ⟨y.down, Or.inr h, rfl⟩
  have hfin_inf₁ : (infDegreeNodes R₁').Finite := by
    refine (hR₁.1.preimage (fun t₁ _ t₂ _ h ↦ ULift.down_injective h)).subset fun x hx ↦ ?_
    change (R₁.pred {x.down}).Infinite ∨ (R₁.succ x.down).Infinite
    rw [← Set.infinite_union]
    intro hfin
    refine Set.infinite_union.mpr hx ((hfin.image ULift.up).subset fun y hy ↦ ?_)
    rcases hy with ⟨z, hz, hyz⟩ | h
    · rw [Set.mem_singleton_iff] at hz
      exact ⟨y.down, Or.inl ⟨x.down, rfl, hz ▸ hyz⟩, rfl⟩
    · exact ⟨y.down, Or.inr h, rfl⟩
  have hR₀' : IsAlmostBoundedWith R₀' d₀ := by
    refine ⟨hfin_inf₀, fun x hx ↦ ?_⟩
    have hx' : x.down ∉ infDegreeNodes R₀ := by
      intro hinf
      apply hx
      change (R₀'.pred {x}).Infinite ∨ (R₀'.succ x).Infinite
      rw [← Set.infinite_union]
      intro hfin
      refine Set.infinite_union.mpr hinf ((hfin.image ULift.down).subset fun y hy ↦ ?_)
      rcases hy with ⟨z, hz, hyz⟩ | h
      · rw [Set.mem_singleton_iff] at hz
        have hyx : (y, x.down) ∈ R₀ := hz ▸ hyz
        exact ⟨⟨y⟩, Or.inl ⟨x, rfl, hyx⟩, rfl⟩
      · exact ⟨⟨y⟩, Or.inr h, rfl⟩
    have hpred_sub : ULift.down '' (R₀'.pred {x}) ⊆ R₀.pred {x.down} := by
      rintro _ ⟨y, ⟨z, hz, hyz⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hz
      exact ⟨x.down, rfl, hz ▸ hyz⟩
    have hsucc_sub : ULift.down '' (R₀'.succ x) ⊆ R₀.succ x.down := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    have hb := hR₀.2 x.down hx'
    refine ⟨(hb.1.subset hpred_sub).of_finite_image ULift.down_injective.injOn, ?_,
      (hb.2.2.1.subset hsucc_sub).of_finite_image ULift.down_injective.injOn, ?_⟩
    · calc (R₀'.pred {x}).ncard = (ULift.down '' (R₀'.pred {x})).ncard :=
            (Set.ncard_image_of_injective _ ULift.down_injective).symm
        _ ≤ (R₀.pred {x.down}).ncard := Set.ncard_le_ncard hpred_sub hb.1
        _ ≤ d₀ := hb.2.1
    · calc (R₀'.succ x).ncard = (ULift.down '' (R₀'.succ x)).ncard :=
            (Set.ncard_image_of_injective _ ULift.down_injective).symm
        _ ≤ (R₀.succ x.down).ncard := Set.ncard_le_ncard hsucc_sub hb.2.2.1
        _ ≤ d₀ := hb.2.2.2
  have hR₁' : IsAlmostBoundedWith R₁' d₁ := by
    refine ⟨hfin_inf₁, fun x hx ↦ ?_⟩
    have hx' : x.down ∉ infDegreeNodes R₁ := by
      intro hinf
      apply hx
      change (R₁'.pred {x}).Infinite ∨ (R₁'.succ x).Infinite
      rw [← Set.infinite_union]
      intro hfin
      refine Set.infinite_union.mpr hinf ((hfin.image ULift.down).subset fun y hy ↦ ?_)
      rcases hy with ⟨z, hz, hyz⟩ | h
      · rw [Set.mem_singleton_iff] at hz
        have hyx : (y, x.down) ∈ R₁ := hz ▸ hyz
        exact ⟨⟨y⟩, Or.inl ⟨x, rfl, hyx⟩, rfl⟩
      · exact ⟨⟨y⟩, Or.inr h, rfl⟩
    have hpred_sub : ULift.down '' (R₁'.pred {x}) ⊆ R₁.pred {x.down} := by
      rintro _ ⟨y, ⟨z, hz, hyz⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hz
      exact ⟨x.down, rfl, hz ▸ hyz⟩
    have hsucc_sub : ULift.down '' (R₁'.succ x) ⊆ R₁.succ x.down := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    have hb := hR₁.2 x.down hx'
    refine ⟨(hb.1.subset hpred_sub).of_finite_image ULift.down_injective.injOn, ?_,
      (hb.2.2.1.subset hsucc_sub).of_finite_image ULift.down_injective.injOn, ?_⟩
    · calc (R₁'.pred {x}).ncard = (ULift.down '' (R₁'.pred {x})).ncard :=
            (Set.ncard_image_of_injective _ ULift.down_injective).symm
        _ ≤ (R₁.pred {x.down}).ncard := Set.ncard_le_ncard hpred_sub hb.1
        _ ≤ d₁ := hb.2.1
    · calc (R₁'.succ x).ncard = (ULift.down '' (R₁'.succ x)).ncard :=
            (Set.ncard_image_of_injective _ ULift.down_injective).symm
        _ ≤ (R₁.succ x.down).ncard := Set.ncard_le_ncard hsucc_sub hb.2.2.1
        _ ≤ d₁ := hb.2.2.2
  have _ : Finite (infDegreeNodes R₀') := hfin_inf₀.to_subtype
  have _ : Finite (infDegreeNodes R₁') := hfin_inf₁.to_subtype
  let _ : Language.graph.Structure A₀ := R₀.toGraphStructure
  let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
  let _ : Language.graph.Structure (ULift.{v} A₀) := R₀'.toGraphStructure
  let _ : Language.graph.Structure (ULift.{u} A₁) := R₁'.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A₀) := R₀.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A₁) := R₁.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter (ULift.{v} A₀)) :=
    R₀'.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter (ULift.{u} A₁)) :=
    R₁'.ultrafilterExtension.toGraphStructure
  let eq₀ : @Language.Equiv Language.graph (ULift.{v} A₀) A₀
      R₀'.toGraphStructure R₀.toGraphStructure :=
    { toEquiv := Equiv.ulift
      map_rel' := by intro m r x; match m, r with | 2, .adj => rfl }
  let eq₁ : @Language.Equiv Language.graph A₁ (ULift.{u} A₁)
      R₁.toGraphStructure R₁'.toGraphStructure :=
    { toEquiv := Equiv.ulift.symm
      map_rel' := by intro m r x; match m, r with | 2, .adj => rfl }
  let e' : @Language.ElementaryEmbedding Language.graph (ULift.{v} A₀) (ULift.{u} A₁)
      R₀'.toGraphStructure R₁'.toGraphStructure :=
    eq₁.toElementaryEmbedding.comp (e.comp eq₀.toElementaryEmbedding)
  let f' := thm_cor_elementary_same_univ hR₀' hR₁' e'
  let eq₀_ue := FirstOrder.Language.Equiv.ultrafilterGraphEquiv eq₀.symm
  let eq₁_ue := FirstOrder.Language.Equiv.ultrafilterGraphEquiv eq₁.symm
  exact
  { toFun := Ultrafilter.map e
    map_formula' := fun {m} φ x ↦ by
      have hf'_apply : ∀ w : Ultrafilter (ULift.{v} A₀), f' w = Ultrafilter.map e' w := by
        intro w
        dsimp only [f', thm_cor_elementary_same_univ]
        by_cases hfin' : Finite (ULift.{v} A₀)
        · simp only [hfin', ↓reduceDIte]
          change FirstOrder.Language.Equiv.ultrafilterGraphEquiv _ w = _
          rw [FirstOrder.Language.Equiv.ultrafilterGraphEquiv_apply]; rfl
        · simp only [hfin', ↓reduceDIte]; rfl
      have hcomp_fun : ∀ u : Ultrafilter A₀,
          eq₁_ue (f' (eq₀_ue u)) = Ultrafilter.map e u := by
        intro u
        rw [hf'_apply]
        dsimp only [eq₀_ue, eq₁_ue]
        rw [FirstOrder.Language.Equiv.ultrafilterGraphEquiv_apply,
          FirstOrder.Language.Equiv.ultrafilterGraphEquiv_apply]
        dsimp only [eq₀, eq₁, Language.Equiv.symm, Equiv.coe_fn_symm_mk, Equiv.symm_symm]
        rw [Ultrafilter.map_map, Ultrafilter.map_map]
        rfl
      have hcomp_vec :
          ⇑(eq₁_ue.toElementaryEmbedding.comp (f'.comp eq₀_ue.toElementaryEmbedding)) ∘ x =
            Ultrafilter.map e ∘ x :=
        funext fun j ↦ hcomp_fun (x j)
      have h1 := (eq₁_ue.toElementaryEmbedding.comp
        (f'.comp eq₀_ue.toElementaryEmbedding)).map_formula φ x
      rwa [hcomp_vec] at h1 }

/-- Corollary to Theorem 2.10: if $\mathcal{A}_0$ and $\mathcal{A}_1$ are almost bounded and
$\mathcal{A}_0 \preceq \mathcal{A}_1$, then
$\mathcal{A}_0^{\mathrm{ue}} \equiv \mathcal{A}_1^{\mathrm{ue}}$. -/
theorem thm_cor_elementary_equiv {A₀ : Type u} {A₁ : Type v}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure) :
    @Language.ElementarilyEquivalent Language.graph (Ultrafilter A₀) (Ultrafilter A₁)
      R₀.ultrafilterExtension.toGraphStructure R₁.ultrafilterExtension.toGraphStructure := by
  let _ : Language.graph.Structure (Ultrafilter A₀) := R₀.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A₁) := R₁.ultrafilterExtension.toGraphStructure
  exact (thm_cor_elementary hR₀ hR₁ e).elementarilyEquivalent

end Theorem210

end Papers.arxiv_2502_09451
