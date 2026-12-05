module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12523.SahlqvistCorrespondence

/-!
# Worked First-Order Correspondents (Sections 4.2--4.4)

This module formalizes the worked correspondence calculations of Sections 4.2, 4.3, and 4.4 of
*Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence* (`arXiv:2503.12523v1`),
computing explicit simplified first-order correspondents and `(F3)` simplifications via
`LocalCorrespondent` and `SahlqvistCorrespondence`.

## Main declarations

- `Papers.arxiv_2503_12523.ex_box_p_correspondent`,
  `Papers.arxiv_2503_12523.ex_p_dia_correspondent`,
  `Papers.arxiv_2503_12523.ex_p_dia_one_simplifies_of_F3`,
  `Papers.arxiv_2503_12523.ex_dia_dia_correspondent`: Section 4.2 worked correspondents for
  `□p ⊢ p`, `p ⊢ ◇p` (both translations and `(F3)` reduction), and `◇◇p ⊢ ◇p`.
- `Papers.arxiv_2503_12523.ex_p_wn_wn_correspondent`,
  `Papers.arxiv_2503_12523.ex_p_wn_wn_equiv_of_F3`,
  `Papers.arxiv_2503_12523.ex_wn_wn_p_correspondent`: Section 4.3 weak-negation correspondents
  for `p ⊢ ▽▽p` (including symmetry of `I ∘ R^{∂1}_▽` and `RNeg'` under `(F3)`) and `▽▽p ⊢ p`.
- `Papers.arxiv_2503_12523.ex_weakening_correspondent`,
  `Papers.arxiv_2503_12523.ex_contraction_co_correspondent`,
  `Papers.arxiv_2503_12523.ex_contraction_one_correspondent`,
  `Papers.arxiv_2503_12523.ex_exchange_one_correspondent`,
  `Papers.arxiv_2503_12523.ex_fischer_servi_1_correspondent`,
  `Papers.arxiv_2503_12523.ex_fischer_servi_2_correspondent`,
  `Papers.arxiv_2503_12523.ex_k1_valid_implies_correspondent`,
  `Papers.arxiv_2503_12523.ex_k2_valid_implies_correspondent`: Section 4.2/4.4 implicational
  correspondents and conditional `(R5.9)`/`(R8)`/`(R9)` correspondences.

## Source correspondence

- `main.tex`: Examples `\label{box p proves p example}`, `\label{K1-K2}` (Section 4.2),
  Section 4.3 (`p ⊢ ▽▽p`, Equation `\eqref{galois negation}`, `▽▽p ⊢ p`), and Section 4.4
  (Contraction, Weakening, Exchange, and Fischer--Servi axioms).

## Formalization Notes

See `ErrataCounterexamples.lean` and `README.md#formalization-notes` for why `(K1)`, `(K2)`,
Exchange, and the
1-translation of Contraction hold unconditionally in the validity-implies-correspondent direction
and achieve full equivalence under explicit `(R5.9)`/`(R8)`/`(R9)` side conditions. In
Example `(K1)` (`main.tex` lines 1426--1430), the bound existential world inside `POS` is `w`
(`w R_◇ u`, written typographically as `z R_◇ u`), and the minimal instantiation
`λ(P₁) = λ s. z ≤ s` yields `z ≤ u` (written typographically as `x ≤ u`).
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section Section42Correspondents

universe u

private lemma preceqOne_iff_closureOne {F : SortedFrame.{u}} (x z : F.Z₁) :
    preceqOne F.I x z ↔ z ∈ closureOne F.I {x} := by
  rw [mem_closureOne_iff, preceqOne_iff_forall]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h y hx ↦ fun hy ↦ hx (h y hy), fun h y hy ↦ by_contra fun hx ↦ h y hx hy⟩

private lemma preceqDual_iff_closureDual {F : SortedFrame.{u}} (y v : F.Z₂) :
    preceqDual F.I y v ↔ v ∈ closureDual F.I {y} := by
  rw [mem_closureDual_iff, preceqDual_iff_forall]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h x hy ↦ fun hx ↦ hy (h x hx), fun h x hx ↦ by_contra fun hy ↦ h x hy hx⟩

/-- Canonical system for Example `\label{box p proves p example}` (`□p ⊢ p`). -/
def exBoxPSystem : InequalitySystem .one :=
  ⟨[(.one, 0)], [], .boxMinus (.var .one 0), .var .one 0⟩

/-- Local correspondent characterization for `□p ⊢ p` (`main.tex` Example
`\label{box p proves p example}`): `S.localCorrespondent` holds at `x` iff `x R''_□ x`. -/
theorem ex_box_p_localCorrespondent (F : SortedFrame.{u}) (x : F.Z₁) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exBoxPSystem.localCorrespondent (RootVar.eval x) ↔
      F.RBox'' x x := by
  have hloc := (exBoxPSystem.localCorrespondent_correct_local (by decide) (by decide) F x).symm
  rw [hloc]
  constructor
  · intro h
    exact h ⟨fun _ ↦ {z | F.RBox'' x z}, fun _ ↦ ∅⟩ (by
      intro p hp
      simp only [exBoxPSystem, InequalitySystem.isConstrained_def, List.mem_singleton,
        decide_eq_true_eq, List.any_nil, Bool.or_false] at hp
      subst hp
      change IsGaloisOne F.I (polarDual F.I {v | F.RBox' x v})
      exact isGaloisOne_polarDual _) (fun z hz ↦ hz)
  · intro hxx M _ hbox
    exact hbox x hxx

/-- Correspondence theorem for `□p ⊢ p` on every smooth frame (no `(F0)` required):
`□p ⊢ p` is frame-valid on `F` iff `R''_□` is reflexive (`∀ x, x R''_□ x`), and reflexivity of
`R_□` suffices for reflexivity of `R''_□`. -/
theorem ex_box_p_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    ((DfMLSequent.mk (.box (.var 0)) (.var 0)).ValidOnFrame F ↔ ∀ x : F.Z₁, F.RBox'' x x) ∧
    ((∀ y : F.Z₂, F.RBox y y) → (DfMLSequent.mk (.box (.var 0)) (.var 0)).ValidOnFrame F) := by
  let seq : DfMLSequent := ⟨.box (.var 0), .var 0⟩
  let α : SortedFormula .one := .boxMinus (.closure (.var .one 0))
  let η : SortedFormula .one := .closure (.var .one 0)
  have hα : α ∈ seq.ant.allTranslations := by decide
  have hη : η ∈ seq.cons.allTranslations := by decide
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨α, η⟩) exBoxPSystem :=
    Relation.ReflTransGen.single (.r4 [] [] _ _ (.one, 0) (by decide) (by decide))
  have hfe := SoundReduces.frameEquiv hF2 hred
  have hwf : exBoxPSystem.WellFormedCvc :=
    hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc ⟨α, η⟩)
  have hcorr := exBoxPSystem.localCorrespondent_correct (by decide) hwf F
  rw [realize_localFormulaToSentence_iff] at hcorr
  have hvalid : seq.ValidOnFrame F ↔ ∀ x : F.Z₁, F.RBox'' x x := by
    rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2 hα hη]
    calc (∀ M : SortedModel F, (SortedSequent.mk α η).ValidInModel M)
        ↔ ∀ M : SortedModel F, exBoxPSystem.SatisfiesConstraints M →
            exBoxPSystem.mainSequent.ValidInModel M :=
          ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
           fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
      _ ↔ ∀ x : F.Z₁, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
            exBoxPSystem.localCorrespondent (RootVar.eval x) := hcorr
      _ ↔ ∀ x : F.Z₁, F.RBox'' x x :=
          forall_congr' fun x ↦ ex_box_p_localCorrespondent F x
  refine ⟨hvalid, fun hrefl ↦ hvalid.mpr fun x v hv hIx ↦ hv v (hrefl v) hIx⟩

/-- Canonical co-translation system for Example `\label{p proves diamond p example}` (`p ⊢ ◇p`). -/
def exPDiaCoSystem : InequalitySystem .dual :=
  ⟨[], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1), .var .dual 1⟩

/-- Canonical 1-translation system for Example `\label{p proves diamond p example}` (`p ⊢ ◇p`). -/
def exPDiaOneSystem : InequalitySystem .one :=
  ⟨[(.one, 0)], [], .var .one 0, .closure (.diaVert (.var .one 0))⟩

/-- Local co-translation correspondent for `p ⊢ ◇p`: `exPDiaCoSystem.localCorrespondent` holds at
`y : F.Z₂` iff `y R''_◇ y`. -/
theorem ex_p_dia_co_localCorrespondent (F : SortedFrame.{u}) (y : F.Z₂) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exPDiaCoSystem.localCorrespondent (RootVar.eval y) ↔
      F.RDia'' y y := by
  rw [← exPDiaCoSystem.localCorrespondent_correct_local (by decide) (by decide) F y]
  constructor
  · intro h
    let M : SortedModel F := ⟨fun _ ↦ ∅, fun _ ↦ {v | F.RDia'' y v}⟩
    have hgal : ∀ p, exPDiaCoSystem.isConstrained p = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      intro ⟨sp, jp⟩ hp
      cases sp
      · simp only [exPDiaCoSystem, InequalitySystem.isConstrained_def, List.not_mem_nil,
          decide_false, List.any_cons, List.any_nil, Bool.false_or, Bool.or_false, beq_iff_eq] at hp
        change (FrameSort.dual, 1) = (FrameSort.one, jp) at hp
        cases hp
      · rw [isGaloisAt_dual]
        change IsGaloisDual F.I (polarOne F.I {z | F.RDia' y z})
        exact isGaloisDual_polarOne _
    exact h M hgal (fun v hv ↦ hv)
  · intro hyy M _ hbox
    exact hbox y hyy

/-- Local 1-translation correspondent for `p ⊢ ◇p` (Equation `\eqref{so}` in `main.tex` line
1364): `∀ v, x I v → ∃ z, z I v ∧ ∃ u, z R^{11}_◇ u ∧ x ≤ u`. -/
theorem ex_p_dia_one_localCorrespondent (F : SortedFrame.{u}) (x : F.Z₁) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exPDiaOneSystem.localCorrespondent (RootVar.eval x) ↔
      ∀ v : F.Z₂, F.I x v → ∃ z : F.Z₁, F.I z v ∧ ∃ u : F.Z₁, F.RDia z u ∧ preceqOne F.I x u := by
  rw [← exPDiaOneSystem.localCorrespondent_correct_local (by decide) (by decide) F x]
  constructor
  · intro h v hxv
    let M : SortedModel F := ⟨fun _ ↦ closureOne F.I {x}, fun _ ↦ ∅⟩
    have hgal : ∀ p, exPDiaOneSystem.isConstrained p = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      intro p hp
      simp only [exPDiaOneSystem, InequalitySystem.isConstrained_def, List.mem_singleton,
        decide_eq_true_eq, List.any_nil, Bool.or_false] at hp
      subst hp
      change IsGaloisOne F.I (closureOne F.I {x})
      exact isGaloisOne_closureOne {x}
    have hmem := h M hgal (subset_closureOne {x} (Set.mem_singleton x))
    change x ∈ (SortedFormula.closure (.diaVert (.var .one 0))).evalSet M at hmem
    rw [SortedFormula.evalSet_closure_one, SortedFormula.evalSet_diaVert,
      mem_closureOne_iff] at hmem
    by_contra hneg
    push Not at hneg
    exact hmem v (fun z ⟨u, hzu, hu⟩ hzv ↦
      hneg z hzv u hzu ((preceqOne_iff_closureOne x u).mpr hu)) hxv
  · intro h M hgal hx
    have hgal0 : IsGaloisOne F.I (M.valOne 0) := hgal (.one, 0) (by decide)
    have hsub : closureOne F.I {x} ⊆ M.valOne 0 :=
      (closureOne_subset_iff hgal0 _).mpr (Set.singleton_subset_iff.mpr hx)
    change x ∈ (SortedFormula.closure (.diaVert (.var .one 0))).evalSet M
    rw [SortedFormula.evalSet_closure_one, SortedFormula.evalSet_diaVert, mem_closureOne_iff]
    intro v hforall hxv
    obtain ⟨z, hzv, u, hzu, hxu⟩ := h v hxv
    exact hforall z ⟨u, hzu, hsub ((preceqOne_iff_closureOne x u).mp hxu)⟩ hzv

/-- Correspondence for `p ⊢ ◇p` on every smooth frame (no `(F0)` required): `ValidOnFrame F` is
equivalent to reflexivity of `R''_◇` via the co-translation, and to the 1-translation local
condition via `exPDiaOneSystem`. -/
theorem ex_p_dia_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    ((DfMLSequent.mk (.var 0) (.dia (.var 0))).ValidOnFrame F ↔ ∀ y : F.Z₂, F.RDia'' y y) ∧
    ((DfMLSequent.mk (.var 0) (.dia (.var 0))).ValidOnFrame F ↔
      ∀ x : F.Z₁, ∀ v : F.Z₂, F.I x v →
        ∃ z : F.Z₁, F.I z v ∧ ∃ u : F.Z₁, F.RDia z u ∧ preceqOne F.I x u) := by
  let seq : DfMLSequent := ⟨.var 0, .dia (.var 0)⟩
  let pVar : DfMLFormula := .var 0
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have hco_red : SoundReduces
      (InequalitySystem.ofSequent ⟨(DfMLFormula.dia pVar).circ, pVar.circ⟩) exPDiaCoSystem := by
    have s1 : SoundReductionStep (s := .dual)
        (InequalitySystem.ofSequent ⟨(DfMLFormula.dia pVar).circ, pVar.circ⟩)
        ⟨[], [], .boxVert (.closure (.prime (.var .one 0))), .prime (.var .one 0)⟩ :=
      .r5_ant _ _ _ _ _ (by decide)
    have s2 : SoundReductionStep (s := .dual)
        ⟨[], [], .boxVert (.closure (.prime (.var .one 0))), .prime (.var .one 0)⟩
        ⟨[], [], .boxVert (.prime (.var .one 0)), .prime (.var .one 0)⟩ :=
      .r5_ant _ _ _ _ _ (by decide)
    have s3 : SoundReductionStep (s := .dual)
        ⟨[], [], .boxVert (.prime (.var .one 0)), .prime (.var .one 0)⟩ exPDiaCoSystem :=
      .r6 _ _ _ _ (.one, 0) 1 (by decide) (by decide) (by decide)
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3
  have hone_red : SoundReduces
      (InequalitySystem.ofSequent ⟨pVar.bullet, (DfMLFormula.dia pVar).bullet⟩) exPDiaOneSystem :=
    Relation.ReflTransGen.single (.r4 [] [] _ _ (.one, 0) (by decide) (by decide))
  have hco_fe := SoundReduces.frameEquiv hF2 hco_red
  have hone_fe := SoundReduces.frameEquiv hF2 hone_red
  have hco_corr := exPDiaCoSystem.localCorrespondent_correct (by decide)
    (hco_red.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F
  have hone_corr := exPDiaOneSystem.localCorrespondent_correct (by decide)
    (hone_red.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F
  rw [realize_localFormulaToSentence_iff] at hco_corr hone_corr
  constructor
  · rw [seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2
      (DfMLFormula.dia pVar).circ_mem_allCotranslations pVar.circ_mem_allCotranslations]
    calc (∀ M : SortedModel F,
            (SortedSequent.mk (DfMLFormula.dia pVar).circ pVar.circ).ValidInModel M)
        ↔ ∀ M : SortedModel F, exPDiaCoSystem.SatisfiesConstraints M →
            exPDiaCoSystem.mainSequent.ValidInModel M :=
          ⟨fun h M hM ↦ hco_fe.mp (fun N _ ↦ h N) M hM,
           fun h M ↦ hco_fe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
      _ ↔ ∀ y : F.Z₂, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
            exPDiaCoSystem.localCorrespondent (RootVar.eval y) := hco_corr
      _ ↔ ∀ y : F.Z₂, F.RDia'' y y :=
          forall_congr' fun y ↦ ex_p_dia_co_localCorrespondent F y
  · rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2
      pVar.bullet_mem_allTranslations (DfMLFormula.dia pVar).bullet_mem_allTranslations]
    calc (∀ M : SortedModel F,
            (SortedSequent.mk pVar.bullet (DfMLFormula.dia pVar).bullet).ValidInModel M)
        ↔ ∀ M : SortedModel F, exPDiaOneSystem.SatisfiesConstraints M →
            exPDiaOneSystem.mainSequent.ValidInModel M :=
          ⟨fun h M hM ↦ hone_fe.mp (fun N _ ↦ h N) M hM,
           fun h M ↦ hone_fe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
      _ ↔ ∀ x : F.Z₁, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
            exPDiaOneSystem.localCorrespondent (RootVar.eval x) := hone_corr
      _ ↔ ∀ x : F.Z₁, ∀ v : F.Z₂, F.I x v →
            ∃ z : F.Z₁, F.I z v ∧ ∃ u : F.Z₁, F.RDia z u ∧ preceqOne F.I x u :=
          forall_congr' fun x ↦ ex_p_dia_one_localCorrespondent F x

/-- Under frame axiom `(F3)` (`IsMonotoneRels`), the 1-translation correspondent of `p ⊢ ◇p`
simplifies to `∀ x v, x I v → ∃ z, z I v ∧ z R^{11}_◇ x` (`main.tex` line 1368), which in turn
is equivalent to reflexivity of `R''_◇` (`main.tex` lines 1371--1379). -/
theorem ex_p_dia_one_simplifies_of_F3 {F : SortedFrame.{u}} (hF3 : F.IsMonotoneRels) :
    ((∀ x : F.Z₁, ∀ v : F.Z₂, F.I x v →
        ∃ z : F.Z₁, F.I z v ∧ ∃ u : F.Z₁, F.RDia z u ∧ preceqOne F.I x u) ↔
      (∀ x : F.Z₁, ∀ v : F.Z₂, F.I x v → ∃ z : F.Z₁, F.I z v ∧ F.RDia z x)) ∧
    ((∀ x : F.Z₁, ∀ v : F.Z₂, F.I x v → ∃ z : F.Z₁, F.I z v ∧ F.RDia z x) ↔
      ∀ v : F.Z₂, F.RDia'' v v) := by
  constructor
  · constructor
    · intro h x v hxv
      obtain ⟨z, hzv, u, hzu, hxu⟩ := h x v hxv
      exact ⟨z, hzv, hF3.1 z z u x (preceqOne_refl z) hxu hzu⟩
    · intro h x v hxv
      obtain ⟨z, hzv, hzx⟩ := h x v hxv
      exact ⟨z, hzv, x, hzx, preceqOne_refl x⟩
  · constructor
    · intro h v x hRD hIxv
      obtain ⟨z, hzv, hzx⟩ := h x v hIxv
      exact hRD z hzx hzv
    · intro h x v hxv
      by_contra hneg
      push Not at hneg
      exact h v x (fun z hzx hzv ↦ hneg z hzv hzx) hxv

/-- Canonical co-translation system for Example `\label{s4 diamond}` (`◇◇p ⊢ ◇p`). -/
def exDiaDiaCoSystem : InequalitySystem .dual :=
  ⟨[], [⟨.dual, 2, 0⟩], .boxVert (.var .dual 2),
    .prime (.diaVert (.prime (.boxVert (.var .dual 2))))⟩

/-- Local correspondent characterization for `◇◇p ⊢ ◇p` (`main.tex` Example `\label{s4 diamond}`):
under `SmoothRDia`, `exDiaDiaCoSystem.localCorrespondent` holds at `y` iff
`∀ w₁ w₂, y R''_◇ w₁ → w₁ R''_◇ w₂ → y R''_◇ w₂`. -/
theorem ex_dia_dia_localCorrespondent {F : SortedFrame.{u}} (hR : F.SmoothRDia) (y : F.Z₂) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exDiaDiaCoSystem.localCorrespondent (RootVar.eval y) ↔
      ∀ w₁ w₂ : F.Z₂, F.RDia'' y w₁ → F.RDia'' w₁ w₂ → F.RDia'' y w₂ := by
  rw [← exDiaDiaCoSystem.localCorrespondent_correct_local (by decide) (by decide) F y]
  have hgalY : IsGaloisDual F.I {w | F.RDia'' y w} := by
    change IsGaloisDual F.I (polarOne F.I {z | F.RDia' y z})
    exact isGaloisDual_polarOne _
  constructor
  · intro h w₁ w₂ hyw₁ hw₁w₂
    let M : SortedModel F := ⟨fun _ ↦ ∅, fun _ ↦ {w | F.RDia'' y w}⟩
    have hgal : ∀ p, exDiaDiaCoSystem.isConstrained p = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      intro ⟨sp, jp⟩ hp
      cases sp
      · simp only [exDiaDiaCoSystem, InequalitySystem.isConstrained_def, List.not_mem_nil,
          decide_false, List.any_cons, List.any_nil, Bool.false_or, Bool.or_false, beq_iff_eq] at hp
        change (FrameSort.dual, 2) = (FrameSort.one, jp) at hp
        cases hp
      · exact hgalY
    have hmem := h M hgal (fun w hw ↦ hw)
    change y ∈ polarOne F.I (F.diaVert (polarDual F.I (F.boxVert {w | F.RDia'' y w}))) at hmem
    have hboxGal : IsGaloisDual F.I (F.boxVert {w | F.RDia'' y w}) := by
      rw [← F.polarOne_diaVert_polarDual_eq_boxVert hR hgalY]
      exact isGaloisDual_polarOne _
    rw [F.polarOne_diaVert_polarDual_eq_boxVert hR hboxGal] at hmem
    exact hmem w₁ hyw₁ w₂ hw₁w₂
  · intro h M hgal hy
    have hgal2 : IsGaloisDual F.I (M.valDual 2) := hgal (.dual, 2) (by decide)
    have hsub : {w | F.RDia'' y w} ⊆ M.valDual 2 := fun w hw ↦ hy w hw
    change y ∈ polarOne F.I (F.diaVert (polarDual F.I (F.boxVert (M.valDual 2))))
    have hboxGal : IsGaloisDual F.I (F.boxVert (M.valDual 2)) := by
      rw [← F.polarOne_diaVert_polarDual_eq_boxVert hR hgal2]
      exact isGaloisDual_polarOne _
    rw [F.polarOne_diaVert_polarDual_eq_boxVert hR hboxGal]
    intro w₁ hyw₁ w₂ hw₁w₂
    exact hsub (h w₁ w₂ hyw₁ hw₁w₂)

/-- Correspondence theorem for `◇◇p ⊢ ◇p` on every smooth frame (no `(F0)` required):
`◇◇p ⊢ ◇p` is frame-valid on `F` iff `R''_◇` is transitive. -/
theorem ex_dia_dia_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    (DfMLSequent.mk (.dia (.dia (.var 0))) (.dia (.var 0))).ValidOnFrame F ↔
      IsTrans F.Z₂ F.RDia'' := by
  let seq : DfMLSequent := ⟨.dia (.dia (.var 0)), .dia (.var 0)⟩
  let pVar : DfMLFormula := .var 0
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have hco_red : SoundReduces
      (InequalitySystem.ofSequent ⟨(DfMLFormula.dia pVar).circ,
        (DfMLFormula.dia (.dia pVar)).circ⟩) exDiaDiaCoSystem := by
    have s1 : SoundReductionStep (s := .dual)
        (InequalitySystem.ofSequent ⟨(DfMLFormula.dia pVar).circ,
          (DfMLFormula.dia (.dia pVar)).circ⟩)
        ⟨[(.one, 0)], [], .prime (.diaVert (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩ :=
      .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
    have s2 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [], .prime (.diaVert (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩ :=
      .r5_ant _ _ _ _ _ (by decide)
    have s3 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.prime (.boxVert (.prime (.var .one 0)))))⟩ :=
      .r5_cons _ _ _ _ _ (by decide)
    have s4 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.prime (.boxVert (.prime (.var .one 0)))))⟩
        ⟨[(.one, 0)], [⟨.dual, 2, 0⟩], .boxVert (.var .dual 2),
          .prime (.diaVert (.prime (.boxVert (.var .dual 2))))⟩ :=
      .r6 [(.one, 0)] [] (.boxVert (.prime (.var .one 0)))
        (.prime (.diaVert (.prime (.boxVert (.prime (.var .one 0))))))
        (.one, 0) 2 (by decide) (by decide) (by decide)
    have s5 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [⟨.dual, 2, 0⟩], .boxVert (.var .dual 2),
          .prime (.diaVert (.prime (.boxVert (.var .dual 2))))⟩
        exDiaDiaCoSystem :=
      .r1 [] _ (.one, 0) _ _ _ ⟨by decide, by decide⟩
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4 |>.tail s5
  have hfe := SoundReduces.frameEquiv hF2 hco_red
  have hcorr := exDiaDiaCoSystem.localCorrespondent_correct (by decide)
    (hco_red.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F
  rw [realize_localFormulaToSentence_iff] at hcorr
  rw [seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2
    (DfMLFormula.dia pVar).circ_mem_allCotranslations
    (DfMLFormula.dia (.dia pVar)).circ_mem_allCotranslations]
  calc (∀ M : SortedModel F, (SortedSequent.mk (DfMLFormula.dia pVar).circ
          (DfMLFormula.dia (.dia pVar)).circ).ValidInModel M)
      ↔ ∀ M : SortedModel F, exDiaDiaCoSystem.SatisfiesConstraints M →
          exDiaDiaCoSystem.mainSequent.ValidInModel M :=
        ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
         fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    _ ↔ ∀ y : F.Z₂, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
          exDiaDiaCoSystem.localCorrespondent (RootVar.eval y) := hcorr
    _ ↔ ∀ y w₁ w₂ : F.Z₂, F.RDia'' y w₁ → F.RDia'' w₁ w₂ → F.RDia'' y w₂ :=
        forall_congr' fun y ↦ ex_dia_dia_localCorrespondent hF2.1 y
    _ ↔ IsTrans F.Z₂ F.RDia'' :=
        ⟨fun h ↦ ⟨fun _ _ _ h1 h2 ↦ h _ _ _ h1 h2⟩, fun h _ _ _ h1 h2 ↦ h.trans _ _ _ h1 h2⟩

end Section42Correspondents

section Section43NegationCorrespondents

universe u

/-- Canonical 1-system for `p ⊢ ▽▽p` (`main.tex` Section 4.3, lines 1476--1495). -/
def exPWnWnSystem : InequalitySystem .one :=
  ⟨[(.one, 0)], [], .var .one 0, .prime (.tdown (.prime (.tdown (.var .one 0))))⟩

/-- Local correspondent of `p ⊢ ▽▽p` at `x : F.Z₁`. -/
theorem ex_p_wn_wn_localCorrespondent (F : SortedFrame.{u}) (x : F.Z₁) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exPWnWnSystem.localCorrespondent (RootVar.eval x) ↔
      ∀ y : F.Z₂, F.I x y → ∀ z : F.Z₁, F.RNeg y z →
        ∃ v : F.Z₂, F.I z v ∧ ∃ u : F.Z₁, F.RNeg v u ∧ preceqOne F.I x u := by
  rw [← exPWnWnSystem.localCorrespondent_correct_local (by decide) (by decide) F x]
  constructor
  · intro h y hxy z hyz
    let M : SortedModel F := ⟨fun _ ↦ closureOne F.I {x}, fun _ ↦ ∅⟩
    have hgal : ∀ p, exPWnWnSystem.isConstrained p = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      intro p hp
      simp only [exPWnWnSystem, InequalitySystem.isConstrained_def, List.mem_singleton,
        decide_eq_true_eq, List.any_nil, Bool.or_false] at hp
      subst hp
      exact isGaloisOne_closureOne {x}
    have hmem := h M hgal (subset_closureOne {x} (Set.mem_singleton x))
    change ∀ y' ∈ F.tdown (polarDual F.I (F.tdown (closureOne F.I {x}))), ¬ F.I x y' at hmem
    by_contra hneg
    push Not at hneg
    apply hmem y ⟨z, hyz, ?_⟩ hxy
    rintro v ⟨u, hvu, hu⟩ hzv
    exact hneg v hzv u hvu ((preceqOne_iff_closureOne x u).mpr hu)
  · intro h M hgal hx
    have hgal0 : IsGaloisOne F.I (M.valOne 0) := hgal (.one, 0) (by decide)
    have hsub : closureOne F.I {x} ⊆ M.valOne 0 :=
      (closureOne_subset_iff hgal0 _).mpr (Set.singleton_subset_iff.mpr hx)
    change ∀ y ∈ F.tdown (polarDual F.I (F.tdown (M.valOne 0))), ¬ F.I x y
    rintro y ⟨z, hyz, hz⟩ hxy
    obtain ⟨v, hzv, u, hvu, hxu⟩ := h y hxy z hyz
    exact hz ⟨u, hvu, hsub ((preceqOne_iff_closureOne x u).mp hxu)⟩ hzv

/-- Smooth-frame correspondence for `p ⊢ ▽▽p` (no `(F0)` required), plus unconditional
sufficiency of `Std.Symm F.RNeg'`. -/
theorem ex_p_wn_wn_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    ((DfMLSequent.mk (.var 0) (.wn (.wn (.var 0)))).ValidOnFrame F ↔
      ∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y → ∀ z : F.Z₁, F.RNeg y z →
        ∃ v : F.Z₂, F.I z v ∧ ∃ u : F.Z₁, F.RNeg v u ∧ preceqOne F.I x u) ∧
    (Std.Symm F.RNeg' → (DfMLSequent.mk (.var 0) (.wn (.wn (.var 0)))).ValidOnFrame F) := by
  let seq : DfMLSequent := ⟨.var 0, .wn (.wn (.var 0))⟩
  let pVar : DfMLFormula := .var 0
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have hred : SoundReduces
      (InequalitySystem.ofSequent ⟨pVar.bullet, (DfMLFormula.wn (.wn pVar)).bullet⟩)
      exPWnWnSystem :=
    Relation.ReflTransGen.single (.r4 [] [] _ _ (.one, 0) (by decide) (by decide))
  have hfe := SoundReduces.frameEquiv hF2 hred
  have hcorr := exPWnWnSystem.localCorrespondent_correct (by decide)
    (hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F
  rw [realize_localFormulaToSentence_iff] at hcorr
  have hiff : seq.ValidOnFrame F ↔
      ∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y → ∀ z : F.Z₁, F.RNeg y z →
        ∃ v : F.Z₂, F.I z v ∧ ∃ u : F.Z₁, F.RNeg v u ∧ preceqOne F.I x u := by
    rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2
      pVar.bullet_mem_allTranslations (DfMLFormula.wn (.wn pVar)).bullet_mem_allTranslations]
    calc (∀ M : SortedModel F,
            (SortedSequent.mk pVar.bullet (DfMLFormula.wn (.wn pVar)).bullet).ValidInModel M)
        ↔ ∀ M : SortedModel F, exPWnWnSystem.SatisfiesConstraints M →
            exPWnWnSystem.mainSequent.ValidInModel M :=
          ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
           fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
      _ ↔ ∀ x : F.Z₁, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
            exPWnWnSystem.localCorrespondent (RootVar.eval x) := hcorr
      _ ↔ _ := forall_congr' fun x ↦ ex_p_wn_wn_localCorrespondent F x
  refine ⟨hiff, fun hsym M x hx ↦ ?_⟩
  change x ∈ M.sat (.wn (.wn (.var 0)))
  change x ∈ M.sat (.var 0) at hx
  rw [DfMLModel.sat_eq_eval_extent hF2 M (.var 0)] at hx
  rw [DfMLModel.mem_sat_wn_iff_RNeg' hF2 M (.wn (.var 0)) x]
  intro z hz
  rw [DfMLModel.mem_sat_wn_iff_RNeg' hF2 M (.var 0) z,
    DfMLModel.sat_eq_eval_extent hF2 M (.var 0)] at hz
  exact hsym.symm z x (hz x hx)

/-- Under frame axiom `(F3)` (`IsMonotoneRels`), validity of `p ⊢ ▽▽p`, Equation
`\eqref{galois negation}`, symmetry of `I ∘ R^{∂1}_▽`, and symmetry of `R'_▽` are all
equivalent (`main.tex` lines 1492--1509, including the converse exercise left to the reader). -/
theorem ex_p_wn_wn_equiv_of_F3 {F : SortedFrame.{u}} (hF2 : F.IsSmooth)
    (hF3 : F.IsMonotoneRels) :
    let compRel : F.Z₁ → F.Z₁ → Prop := fun x z ↦ ∃ y : F.Z₂, F.I x y ∧ F.RNeg y z
    ((DfMLSequent.mk (.var 0) (.wn (.wn (.var 0)))).ValidOnFrame F ↔
      ∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y → ∀ z : F.Z₁, F.RNeg y z →
        ∃ v : F.Z₂, F.I z v ∧ F.RNeg v x) ∧
    ((∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y → ∀ z : F.Z₁, F.RNeg y z →
        ∃ v : F.Z₂, F.I z v ∧ F.RNeg v x) ↔ Std.Symm compRel) ∧
    (Std.Symm compRel ↔ Std.Symm F.RNeg') := by
  intro compRel
  have h1 : (DfMLSequent.mk (.var 0) (.wn (.wn (.var 0)))).ValidOnFrame F ↔
      ∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y → ∀ z : F.Z₁, F.RNeg y z →
        ∃ v : F.Z₂, F.I z v ∧ F.RNeg v x := by
    rw [(ex_p_wn_wn_correspondent hF2).1]
    refine ⟨fun h x y hxy z hyz ↦ ?_, fun h x y hxy z hyz ↦ ?_⟩
    · obtain ⟨v, hzv, u, hvu, hxu⟩ := h x y hxy z hyz
      exact ⟨v, hzv, hF3.2.2.1 v v u x (preceqDual_refl v) hxu hvu⟩
    · obtain ⟨v, hzv, hvx⟩ := h x y hxy z hyz
      exact ⟨v, hzv, x, hvx, preceqOne_refl x⟩
  have h2 : (∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y → ∀ z : F.Z₁, F.RNeg y z →
        ∃ v : F.Z₂, F.I z v ∧ F.RNeg v x) ↔ Std.Symm compRel :=
    ⟨fun h ↦ ⟨fun _ _ ⟨y, hxy, hyz⟩ ↦ h _ y hxy _ hyz⟩,
     fun h x y hxy z hyz ↦ h.symm x z ⟨y, hxy, hyz⟩⟩
  have h3 : Std.Symm compRel ↔ Std.Symm F.RNeg' := by
    constructor
    · refine fun hsym ↦ ⟨fun x z hxz ↦ ?_⟩
      by_contra hneg
      have hzx : compRel z x := by
        by_contra hnone
        apply hneg
        intro v hvx hzv
        exact hnone ⟨v, hzv, hvx⟩
      obtain ⟨y, hxy, hyz⟩ := hsym.symm z x hzx
      exact hxz y hyz hxy
    · refine fun hsym ↦ ⟨fun x z ⟨y, hxy, hyz⟩ ↦ ?_⟩
      by_contra hnone
      have hzx : F.RNeg' z x := fun v hvx hzv ↦ hnone ⟨v, hzv, hvx⟩
      exact hsym.symm z x hzx y hyz hxy
  exact ⟨h1, h2, h3⟩

/-- Canonical co-translation system for `▽▽p ⊢ p` (`main.tex` lines 1513--1524). -/
def exWnWnPSystem : InequalitySystem .dual :=
  ⟨[], [⟨.dual, 1, 0⟩], .var .dual 1, .closure (.tdown (.bnegPow (.var .dual 1)))⟩

/-- Local correspondent of `▽▽p ⊢ p` at `y : F.Z₂` (`main.tex` lines 1522--1524). -/
theorem ex_wn_wn_p_localCorrespondent (F : SortedFrame.{u}) (y : F.Z₂) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exWnWnPSystem.localCorrespondent (RootVar.eval y) ↔
      ∀ z : F.Z₁, F.I z y → ∃ v : F.Z₂, F.I z v ∧ ∃ x : F.Z₁, F.RNeg v x ∧
        ∀ u : F.Z₂, F.RNeg'' x u → preceqDual F.I y u := by
  rw [← exWnWnPSystem.localCorrespondent_correct_local (by decide) (by decide) F y]
  constructor
  · intro h z hzy
    let M : SortedModel F := ⟨fun _ ↦ ∅, fun _ ↦ closureDual F.I {y}⟩
    have hgal : ∀ p, exWnWnPSystem.isConstrained p = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      intro ⟨sp, jp⟩ hp
      cases sp
      · simp only [exWnWnPSystem, InequalitySystem.isConstrained_def, List.not_mem_nil,
          decide_false, List.any_cons, List.any_nil, Bool.false_or, Bool.or_false, beq_iff_eq] at hp
        change (FrameSort.dual, 1) = (FrameSort.one, jp) at hp
        cases hp
      · exact isGaloisDual_closureDual {y}
    have hmem := h M hgal (subset_closureDual {y} (Set.mem_singleton y))
    change y ∈ (SortedFormula.closure (.tdown (.bnegPow (.var .dual 1)))).evalSet M at hmem
    rw [SortedFormula.evalSet_closure_dual, SortedFormula.evalSet_tdown,
      SortedFormula.evalSet_bnegPow, mem_closureDual_iff] at hmem
    by_contra hneg
    push Not at hneg
    apply hmem z _ hzy
    rintro v ⟨x, hvx, hx⟩ hzv
    obtain ⟨u, hu, hnot⟩ := hneg v hzv x hvx
    exact hnot ((preceqDual_iff_closureDual y u).mpr (hx u hu))
  · intro h M hgal hy
    have hgal1 : IsGaloisDual F.I (M.valDual 1) := hgal (.dual, 1) (by decide)
    have hsub : closureDual F.I {y} ⊆ M.valDual 1 :=
      (closureDual_subset_iff hgal1 _).mpr (Set.singleton_subset_iff.mpr hy)
    change y ∈ (SortedFormula.closure (.tdown (.bnegPow (.var .dual 1)))).evalSet M
    rw [SortedFormula.evalSet_closure_dual, SortedFormula.evalSet_tdown,
      SortedFormula.evalSet_bnegPow, mem_closureDual_iff]
    intro z hforall hzy
    obtain ⟨v, hzv, x, hvx, hxu⟩ := h z hzy
    exact hforall v ⟨x, hvx, fun u hu ↦ hsub ((preceqDual_iff_closureDual y u).mp (hxu u hu))⟩ hzv

/-- Smooth-frame correspondence for `▽▽p ⊢ p` (no `(F0)` required). -/
theorem ex_wn_wn_p_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    (DfMLSequent.mk (.wn (.wn (.var 0))) (.var 0)).ValidOnFrame F ↔
      ∀ y : F.Z₂, ∀ z : F.Z₁, F.I z y → ∃ v : F.Z₂, F.I z v ∧ ∃ x : F.Z₁, F.RNeg v x ∧
        ∀ u : F.Z₂, F.RNeg'' x u → preceqDual F.I y u := by
  let seq : DfMLSequent := ⟨.wn (.wn (.var 0)), .var 0⟩
  let pVar : DfMLFormula := .var 0
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have s1 : SoundReductionStep (s := .dual)
      (InequalitySystem.ofSequent ⟨pVar.circ, (DfMLFormula.wn (.wn pVar)).circ⟩)
      ⟨[], [], .prime (.var .one 0),
        .closure (.tdown (.bnegPow (.prime (.var .one 0))))⟩ :=
    .r5_cons _ _ _ _ _ (by decide)
  have s2 : SoundReductionStep (s := .dual)
      ⟨[], [], .prime (.var .one 0),
        .closure (.tdown (.bnegPow (.prime (.var .one 0))))⟩
      exWnWnPSystem :=
    .r6 _ _ _ _ (.one, 0) 1 (by decide) (by decide) (by decide)
  have hred : SoundReduces
      (InequalitySystem.ofSequent ⟨pVar.circ, (DfMLFormula.wn (.wn pVar)).circ⟩)
      exWnWnPSystem :=
    Relation.ReflTransGen.single s1 |>.tail s2
  have hfe := SoundReduces.frameEquiv hF2 hred
  have hcorr := exWnWnPSystem.localCorrespondent_correct (by decide)
    (hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F
  rw [realize_localFormulaToSentence_iff] at hcorr
  rw [seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2
    pVar.circ_mem_allCotranslations (DfMLFormula.wn (.wn pVar)).circ_mem_allCotranslations]
  calc (∀ M : SortedModel F,
          (SortedSequent.mk pVar.circ (DfMLFormula.wn (.wn pVar)).circ).ValidInModel M)
      ↔ ∀ M : SortedModel F, exWnWnPSystem.SatisfiesConstraints M →
          exWnWnPSystem.mainSequent.ValidInModel M :=
        ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
         fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    _ ↔ ∀ y : F.Z₂, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
          exWnWnPSystem.localCorrespondent (RootVar.eval y) := hcorr
    _ ↔ _ := forall_congr' fun y ↦ ex_wn_wn_p_localCorrespondent F y

end Section43NegationCorrespondents

section Section44AndConditionalCorrespondents

universe u

private lemma impPow_closureOne_left {F : SortedFrame.{u}} (hT : F.SmoothTImp)
    (A : Set F.Z₁) {C : Set F.Z₁} (hC : IsGaloisOne F.I C) :
    F.impPow (closureOne F.I A) C = F.impPow A C := by
  rw [← F.cImp_eq_impPow hT (closureOne F.I A) hC, ← F.cImp_eq_impPow hT A hC]
  exact F.polarDual_tright_closureOne hT A (polarOne F.I C)

private lemma r8_frameEquiv_repaired_stb {F : SortedFrame.{u}}
    (stb : List (FrameSort × ℕ)) (ζ ξ : SortedFormula .one) (pIdx : ℕ)
    (hfreshAnt : (.one, pIdx) ∉ ξ.vars)
    (hfreshCons : (.one, pIdx) ∉ ζ.vars)
    (hgal : ∀ M : SortedModel F,
      (InequalitySystem.mk stb [] ξ ζ).SatisfiesConstraints M →
      IsGaloisOne F.I (ζ.evalSet M))
    (hrefl : ∀ u : F.Z₁, ∃ x : F.Z₁, F.R111 u u x)
    (hup : ∀ z u x : F.Z₁, F.R111 z u x → preceqOne F.I u z) :
    InequalitySystem.FrameEquiv F
      ⟨stb, [], .impPow ζ (.var .one pIdx), .impPow ξ (.var .one pIdx)⟩
      ⟨stb, [], ξ, ζ⟩ := by
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ r8_backward M ζ ξ pIdx (h M hM)⟩
  let S₀ : InequalitySystem .one := ⟨stb, [], ξ, ζ⟩
  let M' := M.updateAt .one pIdx (ζ.evalSet M)
  have hgalζ : IsGaloisOne F.I (ζ.evalSet M) := hgal M hM
  have hM' : S₀.SatisfiesConstraints M' := by
    refine ⟨fun r hr ↦ ?_, fun _ hc ↦ by cases hc⟩
    by_cases heq : r = (.one, pIdx)
    · subst heq
      change closureAt F.I .one (M'.valAt .one pIdx) ⊆ M'.valAt .one pIdx
      rw [M.valAt_updateAt_self .one pIdx]
      exact subset_of_eq (isGaloisOne_iff.mp hgalζ)
    · rw [M.valAt_updateAt_ne (Ne.symm heq)]
      exact hM.1 r hr
  have hv := h M' hM'
  have hζ_eq : ζ.evalSet M' = ζ.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M ζ
    fun ⟨sr, jr⟩ hr ↦ M.valAt_updateAt_ne (s₁ := .one) (i₁ := pIdx)
      (fun heqr ↦ hfreshCons (heqr.symm ▸ hr)) (ζ.evalSet M)
  have hξ_eq : ξ.evalSet M' = ξ.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M ξ
    fun ⟨sr, jr⟩ hr ↦ M.valAt_updateAt_ne (s₁ := .one) (i₁ := pIdx)
      (fun heqr ↦ hfreshAnt (heqr.symm ▸ hr)) (ζ.evalSet M)
  have hp_eq : M'.valOne pIdx = ζ.evalSet M := M.valAt_updateAt_self .one pIdx (ζ.evalSet M)
  intro u hu
  obtain ⟨x, hxR⟩ := hrefl u
  have hx_lhs : x ∈ (SortedFormula.impPow ζ (.var .one pIdx)).evalSet M' := by
    simp only [SortedFormula.evalSet_impPow, SortedFrame.mem_impPow_iff,
      SortedFormula.evalSet_var_one, hζ_eq, hp_eq]
    intro z w hw hRzw; exact gammaOne_subset_of_mem hgalζ hw (hup z w x hRzw)
  have hx_rhs : x ∈ (SortedFormula.impPow ξ (.var .one pIdx)).evalSet M' := hv hx_lhs
  simp only [SortedFormula.evalSet_impPow, SortedFrame.mem_impPow_iff,
    SortedFormula.evalSet_var_one, hξ_eq, hp_eq] at hx_rhs
  exact hx_rhs u u hu hxR

/-- Canonical system for Weakening `p ⊢ q ↣ p` (`main.tex` line 1593). -/
def exWeakeningSystem : InequalitySystem .one :=
  ⟨[(.one, 0), (.one, 1)], [], .odot (.var .one 1) (.var .one 0), .var .one 0⟩

/-- Local correspondent for Weakening `p ⊢ q ↣ p`: `∀ u z, x R^{111} u z → z ≤ x`. -/
theorem ex_weakening_localCorrespondent (F : SortedFrame.{u}) (x : F.Z₁) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exWeakeningSystem.localCorrespondent (RootVar.eval x) ↔
      ∀ u z : F.Z₁, F.R111 x u z → preceqOne F.I z x := by
  rw [← exWeakeningSystem.localCorrespondent_correct_local (by decide) (by decide) F x]
  constructor
  · intro h u z hR
    let M : SortedModel F := ⟨fun k ↦ if k = 0 then closureOne F.I {z} else closureOne F.I {u},
      fun _ ↦ ∅⟩
    have hgal : ∀ p, exWeakeningSystem.isConstrained p = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      intro ⟨sp, j⟩ hp
      cases sp
      · change IsGaloisOne F.I (if j = 0 then closureOne F.I {z} else closureOne F.I {u})
        split_ifs <;> exact isGaloisOne_closureOne _
      · simp [exWeakeningSystem, InequalitySystem.isConstrained_def] at hp
    have hx := h M hgal ⟨u, z, by simp [M], by simp [M], hR⟩
    change x ∈ closureOne F.I {z} at hx
    rwa [preceqOne_iff_closureOne]
  · intro h M hgal ⟨u, z, _, hz, hR⟩
    have hgal0 : IsGaloisOne F.I (M.valOne 0) := hgal (.one, 0) (by decide)
    have hsub : closureOne F.I {z} ⊆ M.valOne 0 :=
      (closureOne_subset_iff hgal0 _).mpr (Set.singleton_subset_iff.mpr hz)
    exact hsub ((preceqOne_iff_closureOne z x).mp (h u z hR))

/-- Smooth-frame correspondence for Weakening `p ⊢ q ↣ p` (no `(F0)` required). -/
theorem ex_weakening_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    (DfMLSequent.mk (.var 0) (.imp (.var 1) (.var 0))).ValidOnFrame F ↔
      ∀ x u z : F.Z₁, F.R111 x u z → preceqOne F.I z x := by
  let seq : DfMLSequent := ⟨.var 0, .imp (.var 1) (.var 0)⟩
  let α0 : SortedFormula .one := .closure (.var .one 0)
  let η0 : SortedFormula .one := .impPow (.closure (.var .one 1)) (.closure (.var .one 0))
  have hα0 : α0 ∈ seq.ant.allTranslations := by decide
  have hη0 : η0 ∈ seq.cons.allTranslations := by decide
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨α0, η0⟩)
      ⟨[], [], .odot (.closure (.var .one 1)) α0, α0⟩ := .r7_imp _ _ _ _ _
  have s2 : SoundReductionStep ⟨[], [], .odot (.closure (.var .one 1)) α0, α0⟩
      ⟨[(.one, 0)], [], .odot (.closure (.var .one 1)) (.var .one 0), .var .one 0⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s3 : SoundReductionStep
      ⟨[(.one, 0)], [], .odot (.closure (.var .one 1)) (.var .one 0), .var .one 0⟩
      exWeakeningSystem :=
    .r4 _ _ _ _ (.one, 1) (by decide) (by decide)
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨α0, η0⟩) exWeakeningSystem :=
    Relation.ReflTransGen.single s1 |>.tail s2 |>.tail s3
  have hfe := SoundReduces.frameEquiv hF2 hred
  have hcorr := exWeakeningSystem.localCorrespondent_correct (by decide)
    (hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F
  rw [realize_localFormulaToSentence_iff] at hcorr
  rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2 hα0 hη0]
  calc (∀ M : SortedModel F, (SortedSequent.mk α0 η0).ValidInModel M)
      ↔ ∀ M : SortedModel F, exWeakeningSystem.SatisfiesConstraints M →
          exWeakeningSystem.mainSequent.ValidInModel M :=
        ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
         fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    _ ↔ ∀ x : F.Z₁, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
          exWeakeningSystem.localCorrespondent (RootVar.eval x) := hcorr
    _ ↔ ∀ x u z : F.Z₁, F.R111 x u z → preceqOne F.I z x :=
        forall_congr' fun x ↦ ex_weakening_localCorrespondent F x

/-- Canonical co-translation system for Contraction `p ↣ (p ↣ q) ⊢ p ↣ q`. -/
def exContractionCoSystem : InequalitySystem .dual :=
  ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
    .tright (.var .one 0) (.var .dual 2),
    .closure (.tright (.var .one 0) (.closure (.tright (.var .one 0) (.var .dual 2))))⟩

/-- Sound smooth-frame correspondence for Contraction via its canonical co-translation
(no `(F0)` required). -/
theorem ex_contraction_co_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    (DfMLSequent.mk (.imp (.var 0) (.imp (.var 0) (.var 1)))
      (.imp (.var 0) (.var 1))).ValidOnFrame F ↔
      ∀ y : F.Z₂, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exContractionCoSystem.localCorrespondent (RootVar.eval y) := by
  let pVar : DfMLFormula := .var 0
  let qVar : DfMLFormula := .var 1
  let seq : DfMLSequent := ⟨.imp pVar (.imp pVar qVar), .imp pVar qVar⟩
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq, pVar, qVar]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq, pVar, qVar]
  have s1 : SoundReductionStep
      (InequalitySystem.ofSequent (SortedSequent.mk
        (DfMLFormula.imp pVar qVar).circ (DfMLFormula.imp pVar (.imp pVar qVar)).circ))
      ⟨[(.one, 0)], [],
        .closure (.tright (.var .one 0) (.prime (.var .one 1))),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.prime (.var .one 1)))))⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s2 : SoundReductionStep
      ⟨[(.one, 0)], [],
        .closure (.tright (.var .one 0) (.prime (.var .one 1))),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.prime (.var .one 1)))))⟩
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.tright (.var .one 0) (.var .dual 2)),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.var .dual 2))))⟩ :=
    .r6 _ _ _ _ (.one, 1) 2 (by decide) (by decide) (by decide)
  have s3 : SoundReductionStep
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.tright (.var .one 0) (.var .dual 2)),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.var .dual 2))))⟩
      exContractionCoSystem :=
    .r3 _ _ _ _
  have hred : SoundReduces
      (InequalitySystem.ofSequent (SortedSequent.mk
        (DfMLFormula.imp pVar qVar).circ (DfMLFormula.imp pVar (.imp pVar qVar)).circ))
      exContractionCoSystem :=
    Relation.ReflTransGen.single s1 |>.tail s2 |>.tail s3
  have hfe := SoundReduces.frameEquiv hF2 hred
  have hcorr := exContractionCoSystem.localCorrespondent_correct (by decide)
    (hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F
  rw [realize_localFormulaToSentence_iff] at hcorr
  rw [seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2
    (DfMLFormula.imp pVar qVar).circ_mem_allCotranslations
    (DfMLFormula.imp pVar (.imp pVar qVar)).circ_mem_allCotranslations]
  calc (∀ M : SortedModel F, (SortedSequent.mk
          (DfMLFormula.imp pVar qVar).circ
          (DfMLFormula.imp pVar (.imp pVar qVar)).circ).ValidInModel M)
      ↔ ∀ M : SortedModel F, exContractionCoSystem.SatisfiesConstraints M →
          exContractionCoSystem.mainSequent.ValidInModel M :=
        ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
         fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    _ ↔ ∀ y : F.Z₂, @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
          exContractionCoSystem.localCorrespondent (RootVar.eval y) := hcorr

/-- Canonical 1-system for Contraction `p ↣ (p ↣ q) ⊢ p ↣ q` with explicit closure on `⊙`
(used when `F.odot A A` is not assumed Galois stable). -/
def exContractionOneClosedSystem : InequalitySystem .one :=
  ⟨[(.one, 0)], [], .var .one 0, .closure (.odot (.var .one 0) (.var .one 0))⟩

/-- Conditional 1-translation correspondence for Contraction (`main.tex` lines 1560--1570):
under `R111` associativity (repaired `(R5.9)`), `R111` reflexivity/monotonicity (repaired `(R8)`),
and smooth `F`, Contraction is valid on `F` iff `∀ x, x ∈ (↑x ⊙ ↑x)''`, and whenever
`F.odot` preserves Galois stability (`hgalOdot`), this simplifies to
`∀ x, ∃ u z, x R^{111} u z ∧ x ≤ u ∧ x ≤ z`. -/
theorem ex_contraction_one_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth)
    (hassoc : ∀ w x u₁ u₂ : F.Z₁,
      (∃ z : F.Z₁, F.R111 z u₂ x ∧ F.R111 w u₁ z) ↔
      (∃ r : F.Z₁, F.R111 r u₁ u₂ ∧ F.R111 w r x))
    (hrefl : ∀ u : F.Z₁, ∃ x : F.Z₁, F.R111 u u x)
    (hup : ∀ z u x : F.Z₁, F.R111 z u x → preceqOne F.I u z) :
    ((DfMLSequent.mk (.imp (.var 0) (.imp (.var 0) (.var 1)))
        (.imp (.var 0) (.var 1))).ValidOnFrame F ↔
      ∀ x : F.Z₁,
        x ∈ closureOne F.I (F.odot (closureOne F.I {x}) (closureOne F.I {x}))) ∧
    ((∀ A : Set F.Z₁, IsGaloisOne F.I A → IsGaloisOne F.I (F.odot A A)) →
      ((DfMLSequent.mk (.imp (.var 0) (.imp (.var 0) (.var 1)))
          (.imp (.var 0) (.var 1))).ValidOnFrame F ↔
        ∀ x : F.Z₁, ∃ u z : F.Z₁, F.R111 x u z ∧ preceqOne F.I x u ∧ preceqOne F.I x z)) := by
  let seq : DfMLSequent := ⟨.imp (.var 0) (.imp (.var 0) (.var 1)), .imp (.var 0) (.var 1)⟩
  let α0 : SortedFormula .one :=
    .impPow (.closure (.var .one 0)) (.impPow (.closure (.var .one 0)) (.closure (.var .one 1)))
  let η0 : SortedFormula .one := .impPow (.closure (.var .one 0)) (.closure (.var .one 1))
  have hα0 : α0 ∈ seq.ant.allTranslations := by decide
  have hη0 : η0 ∈ seq.cons.allTranslations := by decide
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  let S₁ : InequalitySystem .one := ⟨[(.one, 0), (.one, 1)], [],
    .impPow (.var .one 0) (.impPow (.var .one 0) (.var .one 1)),
    .impPow (.var .one 0) (.var .one 1)⟩
  let S₂ : InequalitySystem .one := ⟨[(.one, 0), (.one, 1)], [],
    .impPow (.closure (.odot (.var .one 0) (.var .one 0))) (.var .one 1),
    .impPow (.var .one 0) (.var .one 1)⟩
  let S₃ : InequalitySystem .one := ⟨[(.one, 0), (.one, 1)], [],
    .var .one 0, .closure (.odot (.var .one 0) (.var .one 0))⟩
  have hred01 : SoundReduces (InequalitySystem.ofSequent ⟨α0, η0⟩) S₁ := by
    have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨α0, η0⟩)
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.var .one 0) (.closure (.var .one 1))),
          .impPow (.var .one 0) (.closure (.var .one 1))⟩ :=
      .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
    have s2 : SoundReductionStep
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.var .one 0) (.closure (.var .one 1))),
          .impPow (.var .one 0) (.closure (.var .one 1))⟩ S₁ :=
      .r4 _ _ _ _ (.one, 1) (by decide) (by decide)
    exact Relation.ReflTransGen.single s1 |>.tail s2
  have hfe01 := SoundReduces.frameEquiv hF2 hred01
  have hfe12 : InequalitySystem.FrameEquiv F S₁ S₂ := by
    have heq : ∀ M : SortedModel F, S₁.SatisfiesConstraints M →
        (S₁.mainSequent.ValidInModel M ↔ S₂.mainSequent.ValidInModel M) := by
      intro M hM
      have hgal1 : IsGaloisOne F.I (M.valOne 1) := by
        have hg := hM.1 (.one, 1) (by decide)
        change closureOne F.I (M.valOne 1) ⊆ M.valOne 1 at hg
        exact isGaloisOne_iff.mpr (Set.Subset.antisymm hg (subset_closureOne _))
      have hLHS : (SortedFormula.impPow (.var .one 0)
          (.impPow (.var .one 0) (.var .one 1))).evalSet M =
          (SortedFormula.impPow (.closure (.odot (.var .one 0) (.var .one 0)))
            (.var .one 1)).evalSet M := by
        simp only [SortedFormula.evalSet_impPow, SortedFormula.evalSet_closure_one,
          SortedFormula.evalSet_odot, SortedFormula.evalSet_var_one]
        rw [impPow_impPow_eq_odot_impPow_of_assoc hassoc, impPow_closureOne_left hF2.2.2.2 _ hgal1]
      rw [SortedSequent.validInModel_iff, SortedSequent.validInModel_iff]
      change (SortedFormula.impPow (.var .one 0)
          (.impPow (.var .one 0) (.var .one 1))).evalSet M ⊆
          (SortedFormula.impPow (.var .one 0) (.var .one 1)).evalSet M ↔
        (SortedFormula.impPow (.closure (.odot (.var .one 0) (.var .one 0)))
          (.var .one 1)).evalSet M ⊆
          (SortedFormula.impPow (.var .one 0) (.var .one 1)).evalSet M
      rw [hLHS]
    exact ⟨fun h M hM ↦ (heq M hM).mp (h M hM), fun h M hM ↦ (heq M hM).mpr (h M hM)⟩
  have hfe23 : InequalitySystem.FrameEquiv F S₂ S₃ := by
    apply r8_frameEquiv_repaired_stb [(.one, 0), (.one, 1)]
      (.closure (.odot (.var .one 0) (.var .one 0))) (.var .one 0) 1 (by decide) (by decide)
      (fun M _ ↦ by
        change IsGaloisOne F.I (closureOne F.I (F.odot (M.valOne 0) (M.valOne 0)))
        exact isGaloisOne_closureOne _)
      hrefl hup
  have hfe34 : InequalitySystem.FrameEquiv F S₃ exContractionOneClosedSystem :=
    (SoundReductionStep.r1 [(.one, 0)] [] (.one, 1) [] _ _ ⟨by decide, by decide⟩).frameEquiv hF2
  have hmain : seq.ValidOnFrame F ↔
      ∀ x : F.Z₁, x ∈ closureOne F.I (F.odot (closureOne F.I {x}) (closureOne F.I {x})) := by
    rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2 hα0 hη0]
    have hfe := ((hfe01.trans hfe12).trans hfe23).trans hfe34
    have hsys : (∀ M : SortedModel F, (SortedSequent.mk α0 η0).ValidInModel M) ↔
        ∀ M : SortedModel F, exContractionOneClosedSystem.SatisfiesConstraints M →
          exContractionOneClosedSystem.mainSequent.ValidInModel M :=
      ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
       fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    rw [hsys]
    constructor
    · intro h x
      let M : SortedModel F := ⟨fun _ ↦ closureOne F.I {x}, fun _ ↦ ∅⟩
      have hM : exContractionOneClosedSystem.SatisfiesConstraints M := by
        refine ⟨fun p hp ↦ ?_, fun c hc ↦ by cases hc⟩
        simp only [exContractionOneClosedSystem, List.mem_singleton] at hp
        subst hp
        exact subset_of_eq (isGaloisOne_iff.mp (isGaloisOne_closureOne {x}))
      exact h M hM (subset_closureOne {x} (Set.mem_singleton x))
    · intro h M hM x hx
      have hg0 : IsGaloisOne F.I (M.valOne 0) := by
        have hs0 := hM.1 (.one, 0) (by decide)
        change closureOne F.I (M.valOne 0) ⊆ M.valOne 0 at hs0
        exact isGaloisOne_iff.mpr (Set.Subset.antisymm hs0 (subset_closureOne _))
      have hsub : closureOne F.I {x} ⊆ M.valOne 0 :=
        (closureOne_subset_iff hg0 _).mpr (Set.singleton_subset_iff.mpr hx)
      have hmono : F.odot (closureOne F.I {x}) (closureOne F.I {x}) ⊆
          F.odot (M.valOne 0) (M.valOne 0) := by
        rintro w ⟨u, z, hu, hz, hR⟩
        exact ⟨u, z, hsub hu, hsub hz, hR⟩
      exact closureOne_mono hmono (h x)
  refine ⟨hmain, fun hgalOdot ↦ ?_⟩
  rw [hmain]
  refine forall_congr' fun x ↦ ?_
  have hg := hgalOdot (closureOne F.I {x}) (isGaloisOne_closureOne {x})
  rw [isGaloisOne_iff.mp hg]
  constructor
  · rintro ⟨u, z, hu, hz, hR⟩
    exact ⟨u, z, hR, (preceqOne_iff_closureOne x u).mpr hu,
      (preceqOne_iff_closureOne x z).mpr hz⟩
  · rintro ⟨u, z, hR, hxu, hxz⟩
    exact ⟨u, z, (preceqOne_iff_closureOne x u).mp hxu,
      (preceqOne_iff_closureOne x z).mp hxz, hR⟩

/-- Conditional 1-translation correspondence for Exchange
`p₁ ↣ (p₂ ↣ p₃) ⊢ p₂ ↣ (p₁ ↣ p₃)` (`main.tex` lines 1597--1605) under `R111` associativity
(repaired `(R5.9)`) and `R111` reflexivity/monotonicity (repaired `(R8)`). -/
theorem ex_exchange_one_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth)
    (hassoc : ∀ w x u₁ u₂ : F.Z₁,
      (∃ z : F.Z₁, F.R111 z u₂ x ∧ F.R111 w u₁ z) ↔
      (∃ r : F.Z₁, F.R111 r u₁ u₂ ∧ F.R111 w r x))
    (hrefl : ∀ u : F.Z₁, ∃ x : F.Z₁, F.R111 u u x)
    (hup : ∀ z u x : F.Z₁, F.R111 z u x → preceqOne F.I u z) :
    ((DfMLSequent.mk (.imp (.var 0) (.imp (.var 1) (.var 2)))
        (.imp (.var 1) (.imp (.var 0) (.var 2)))).ValidOnFrame F ↔
      ∀ x u₁ u₂ : F.Z₁, F.R111 x u₁ u₂ →
        x ∈ closureOne F.I (F.odot (closureOne F.I {u₂}) (closureOne F.I {u₁}))) ∧
    ((∀ A B : Set F.Z₁, IsGaloisOne F.I A → IsGaloisOne F.I B → IsGaloisOne F.I (F.odot A B)) →
      ((DfMLSequent.mk (.imp (.var 0) (.imp (.var 1) (.var 2)))
          (.imp (.var 1) (.imp (.var 0) (.var 2)))).ValidOnFrame F ↔
        ∀ x u₁ u₂ : F.Z₁, F.R111 x u₁ u₂ →
          ∃ w₁ w₂ : F.Z₁, F.R111 x w₂ w₁ ∧ preceqOne F.I u₂ w₂ ∧ preceqOne F.I u₁ w₁)) := by
  let seq : DfMLSequent :=
    ⟨.imp (.var 0) (.imp (.var 1) (.var 2)), .imp (.var 1) (.imp (.var 0) (.var 2))⟩
  let α0 : SortedFormula .one :=
    .impPow (.closure (.var .one 0)) (.impPow (.closure (.var .one 1)) (.closure (.var .one 2)))
  let η0 : SortedFormula .one :=
    .impPow (.closure (.var .one 1)) (.impPow (.closure (.var .one 0)) (.closure (.var .one 2)))
  have hα0 : α0 ∈ seq.ant.allTranslations := by decide
  have hη0 : η0 ∈ seq.cons.allTranslations := by decide
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  let S₁ : InequalitySystem .one := ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
    .impPow (.var .one 0) (.impPow (.var .one 1) (.var .one 2)),
    .impPow (.var .one 1) (.impPow (.var .one 0) (.var .one 2))⟩
  let S₂ : InequalitySystem .one := ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
    .impPow (.closure (.odot (.var .one 1) (.var .one 0))) (.var .one 2),
    .impPow (.odot (.var .one 0) (.var .one 1)) (.var .one 2)⟩
  let S₃ : InequalitySystem .one := ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
    .odot (.var .one 0) (.var .one 1), .closure (.odot (.var .one 1) (.var .one 0))⟩
  let S₄ : InequalitySystem .one := ⟨[(.one, 0), (.one, 1)], [],
    .odot (.var .one 0) (.var .one 1), .closure (.odot (.var .one 1) (.var .one 0))⟩
  have hred01 : SoundReduces (InequalitySystem.ofSequent ⟨α0, η0⟩) S₁ := by
    have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨α0, η0⟩)
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.closure (.var .one 1)) (.closure (.var .one 2))),
          .impPow (.closure (.var .one 1)) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩ :=
      .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
    have s2 : SoundReductionStep
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.closure (.var .one 1)) (.closure (.var .one 2))),
          .impPow (.closure (.var .one 1)) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.var .one 0) (.impPow (.var .one 1) (.closure (.var .one 2))),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩ :=
      .r4 _ _ _ _ (.one, 1) (by decide) (by decide)
    have s3 : SoundReductionStep
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.var .one 0) (.impPow (.var .one 1) (.closure (.var .one 2))),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩ S₁ :=
      .r4 _ _ _ _ (.one, 2) (by decide) (by decide)
    exact Relation.ReflTransGen.single s1 |>.tail s2 |>.tail s3
  have hfe01 := SoundReduces.frameEquiv hF2 hred01
  have hfe12 : InequalitySystem.FrameEquiv F S₁ S₂ := by
    have heq : ∀ M : SortedModel F, S₁.SatisfiesConstraints M →
        (S₁.mainSequent.ValidInModel M ↔ S₂.mainSequent.ValidInModel M) := by
      intro M hM
      have hgal2 : IsGaloisOne F.I (M.valOne 2) := by
        have hg := hM.1 (.one, 2) (by decide)
        change closureOne F.I (M.valOne 2) ⊆ M.valOne 2 at hg
        exact isGaloisOne_iff.mpr (Set.Subset.antisymm hg (subset_closureOne _))
      have hLHS : (SortedFormula.impPow (.var .one 0)
          (.impPow (.var .one 1) (.var .one 2))).evalSet M =
          (SortedFormula.impPow (.closure (.odot (.var .one 1) (.var .one 0)))
            (.var .one 2)).evalSet M := by
        simp only [SortedFormula.evalSet_impPow, SortedFormula.evalSet_closure_one,
          SortedFormula.evalSet_odot, SortedFormula.evalSet_var_one]
        rw [impPow_impPow_eq_odot_impPow_of_assoc hassoc, impPow_closureOne_left hF2.2.2.2 _ hgal2]
      have hRHS : (SortedFormula.impPow (.var .one 1)
          (.impPow (.var .one 0) (.var .one 2))).evalSet M =
          (SortedFormula.impPow (.odot (.var .one 0) (.var .one 1))
            (.var .one 2)).evalSet M := by
        simp only [SortedFormula.evalSet_impPow, SortedFormula.evalSet_odot,
          SortedFormula.evalSet_var_one]
        exact impPow_impPow_eq_odot_impPow_of_assoc hassoc (M.valOne 0) (M.valOne 1) (M.valOne 2)
      rw [SortedSequent.validInModel_iff, SortedSequent.validInModel_iff]
      change (SortedFormula.impPow (.var .one 0)
          (.impPow (.var .one 1) (.var .one 2))).evalSet M ⊆
          (SortedFormula.impPow (.var .one 1)
            (.impPow (.var .one 0) (.var .one 2))).evalSet M ↔
        (SortedFormula.impPow (.closure (.odot (.var .one 1) (.var .one 0)))
          (.var .one 2)).evalSet M ⊆
          (SortedFormula.impPow (.odot (.var .one 0) (.var .one 1))
            (.var .one 2)).evalSet M
      rw [hLHS, hRHS]
    exact ⟨fun h M hM ↦ (heq M hM).mp (h M hM), fun h M hM ↦ (heq M hM).mpr (h M hM)⟩
  have hfe23 : InequalitySystem.FrameEquiv F S₂ S₃ := by
    apply r8_frameEquiv_repaired_stb [(.one, 0), (.one, 1), (.one, 2)]
      (.closure (.odot (.var .one 1) (.var .one 0))) (.odot (.var .one 0) (.var .one 1)) 2
      (by decide) (by decide) (fun M _ ↦ by
        change IsGaloisOne F.I (closureOne F.I (F.odot (M.valOne 1) (M.valOne 0)))
        exact isGaloisOne_closureOne _)
      hrefl hup
  have hfe34 : InequalitySystem.FrameEquiv F S₃ S₄ :=
    (SoundReductionStep.r1 [(.one, 0), (.one, 1)] [] (.one, 2) [] _ _
      ⟨by decide, by decide⟩).frameEquiv hF2
  have hmain : seq.ValidOnFrame F ↔
      ∀ x u₁ u₂ : F.Z₁, F.R111 x u₁ u₂ →
        x ∈ closureOne F.I (F.odot (closureOne F.I {u₂}) (closureOne F.I {u₁})) := by
    rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2 hα0 hη0]
    have hfe := ((hfe01.trans hfe12).trans hfe23).trans hfe34
    have hsys : (∀ M : SortedModel F, (SortedSequent.mk α0 η0).ValidInModel M) ↔
        ∀ M : SortedModel F, S₄.SatisfiesConstraints M → S₄.mainSequent.ValidInModel M :=
      ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
       fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    rw [hsys]
    constructor
    · intro h x u₁ u₂ hR
      let M : SortedModel F := ⟨fun k ↦ if k = 0 then closureOne F.I {u₁} else closureOne F.I {u₂},
        fun _ ↦ ∅⟩
      have hM : S₄.SatisfiesConstraints M := by
        refine ⟨fun ⟨sp, j⟩ hp ↦ ?_, fun c hc ↦ by cases hc⟩
        cases sp
        · rw [SortedModel.valAt_one]
          change closureOne F.I (if j = 0 then closureOne F.I {u₁} else closureOne F.I {u₂}) ⊆
            if j = 0 then closureOne F.I {u₁} else closureOne F.I {u₂}
          split_ifs <;> exact subset_of_eq (isGaloisOne_iff.mp (isGaloisOne_closureOne _))
        · simp [S₄] at hp
      exact h M hM ⟨u₁, u₂, by simp [M], by simp [M], hR⟩
    · rintro h M hM x ⟨u₁, u₂, hu₁, hu₂, hR⟩
      have hg0 : IsGaloisOne F.I (M.valOne 0) := by
        have hs0 := hM.1 (.one, 0) (by decide)
        change closureOne F.I (M.valOne 0) ⊆ M.valOne 0 at hs0
        exact isGaloisOne_iff.mpr (Set.Subset.antisymm hs0 (subset_closureOne _))
      have hg1 : IsGaloisOne F.I (M.valOne 1) := by
        have hs1 := hM.1 (.one, 1) (by decide)
        change closureOne F.I (M.valOne 1) ⊆ M.valOne 1 at hs1
        exact isGaloisOne_iff.mpr (Set.Subset.antisymm hs1 (subset_closureOne _))
      have hs0 : closureOne F.I {u₁} ⊆ M.valOne 0 :=
        (closureOne_subset_iff hg0 _).mpr (Set.singleton_subset_iff.mpr hu₁)
      have hs1 : closureOne F.I {u₂} ⊆ M.valOne 1 :=
        (closureOne_subset_iff hg1 _).mpr (Set.singleton_subset_iff.mpr hu₂)
      have hmono : F.odot (closureOne F.I {u₂}) (closureOne F.I {u₁}) ⊆
          F.odot (M.valOne 1) (M.valOne 0) := by
        rintro w ⟨a, b, ha, hb, hRw⟩
        exact ⟨a, b, hs1 ha, hs0 hb, hRw⟩
      exact closureOne_mono hmono (h x u₁ u₂ hR)
  refine ⟨hmain, fun hgalOdot ↦ ?_⟩
  rw [hmain]
  refine forall₃_congr fun x u₁ u₂ ↦ imp_congr_right fun _ ↦ ?_
  have hg := hgalOdot (closureOne F.I {u₂}) (closureOne F.I {u₁})
    (isGaloisOne_closureOne {u₂}) (isGaloisOne_closureOne {u₁})
  rw [isGaloisOne_iff.mp hg]
  constructor
  · rintro ⟨w₂, w₁, hw₂, hw₁, hR⟩
    exact ⟨w₁, w₂, hR, (preceqOne_iff_closureOne u₂ w₂).mpr hw₂,
      (preceqOne_iff_closureOne u₁ w₁).mpr hw₁⟩
  · rintro ⟨w₁, w₂, hR, hu₂, hu₁⟩
    exact ⟨w₂, w₁, (preceqOne_iff_closureOne u₂ w₂).mp hu₂,
      (preceqOne_iff_closureOne u₁ w₁).mp hu₁, hR⟩

/-- Canonical system for Fischer--Servi 1 (`◇(p ↣ q) ⊢ □p ↣ ◇q`, `main.tex` line 1617). -/
def exFischerServi1System : InequalitySystem .dual :=
  ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
    .tright (.boxMinus (.var .one 0)) (.boxVert (.var .dual 2)),
    .boxVert (.closure (.tright (.var .one 0) (.var .dual 2)))⟩

/-- Smooth-frame correspondence for Fischer--Servi 1 (no `(F0)` required). -/
theorem ex_fischer_servi_1_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    (DfMLSequent.mk (.dia (.imp (.var 0) (.var 1)))
      (.imp (.box (.var 0)) (.dia (.var 1)))).ValidOnFrame F ↔
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence exFischerServi1System.localCorrespondent) := by
  let seq : DfMLSequent := ⟨.dia (.imp (.var 0) (.var 1)), .imp (.box (.var 0)) (.dia (.var 1))⟩
  let β0 : SortedFormula .dual := .closure (.tright (.boxMinus (.closure (.var .one 0)))
    (.boxVert (.prime (.var .one 1))))
  let δ0 : SortedFormula .dual := .boxVert (.closure (.tright (.closure (.var .one 0))
    (.prime (.var .one 1))))
  let S_mid : InequalitySystem .dual :=
    ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
      .closure (.tright (.boxMinus (.var .one 0)) (.boxVert (.var .dual 2))),
      .boxVert (.closure (.tright (.var .one 0) (.var .dual 2)))⟩
  have hβ0 : β0 ∈ seq.cons.allCotranslations := by decide
  have hδ0 : δ0 ∈ seq.ant.allCotranslations := by decide
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨β0, δ0⟩)
      ⟨[(.one, 0)], [],
        .closure (.tright (.boxMinus (.var .one 0)) (.boxVert (.prime (.var .one 1)))),
        .boxVert (.closure (.tright (.var .one 0) (.prime (.var .one 1))))⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s2 : SoundReductionStep
      ⟨[(.one, 0)], [],
        .closure (.tright (.boxMinus (.var .one 0)) (.boxVert (.prime (.var .one 1)))),
        .boxVert (.closure (.tright (.var .one 0) (.prime (.var .one 1))))⟩ S_mid :=
    .r6 _ _ _ _ (.one, 1) 2 (by decide) (by decide) (by decide)
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨β0, δ0⟩) S_mid :=
    Relation.ReflTransGen.single s1 |>.tail s2
  have hfe1 := SoundReduces.frameEquiv hF2 hred
  have hfe2 : InequalitySystem.FrameEquiv F S_mid exFischerServi1System :=
    r2_galoisClosed_frameEquiv hF2 [(.one, 0)] [⟨.dual, 2, 1⟩] _ _ (by decide)
  have hwf : exFischerServi1System.WellFormedCvc := by
    have hwf0 := hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc ⟨β0, δ0⟩)
    exact ⟨fun c hc ↦ ⟨(hwf0.1 c hc).1, (hwf0.1 c hc).2⟩, hwf0.2⟩
  have hcorr := exFischerServi1System.localCorrespondent_correct (by decide) hwf F
  rw [seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2 hβ0 hδ0]
  have hfe := hfe1.trans hfe2
  rw [← hcorr]
  exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
    fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩

/-- Canonical system for Fischer--Servi 2 (`◇p ↣ □q ⊢ □(p ↣ q)`, `main.tex` line 1629). -/
def exFischerServi2System : InequalitySystem .dual :=
  ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
    .tright (.var .one 0) (.var .dual 2),
    .bboxDual (.closure (.tright (.closure (.diaVert (.var .one 0)))
      (.closure (.diaMinus (.var .dual 2)))))⟩

/-- Smooth-frame correspondence for Fischer--Servi 2 (no `(F0)` required). -/
theorem ex_fischer_servi_2_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    (DfMLSequent.mk (.imp (.dia (.var 0)) (.box (.var 1)))
      (.box (.imp (.var 0) (.var 1)))).ValidOnFrame F ↔
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence exFischerServi2System.localCorrespondent) := by
  let pVar : DfMLFormula := .var 0
  let qVar : DfMLFormula := .var 1
  let seq : DfMLSequent := ⟨.imp (.dia pVar) (.box qVar), .box (.imp pVar qVar)⟩
  let β0 : SortedFormula .dual := (DfMLFormula.box (.imp pVar qVar)).circ
  let δ0 : SortedFormula .dual := (DfMLFormula.imp (.dia pVar) (.box qVar)).circ
  let S_mid : InequalitySystem .dual :=
    ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
      .closure (.tright (.var .one 0) (.var .dual 2)),
      .bboxDual (.closure (.tright (.closure (.diaVert (.var .one 0)))
        (.closure (.diaMinus (.var .dual 2)))))⟩
  have hβ0 : β0 ∈ seq.cons.allCotranslations := DfMLFormula.circ_mem_allCotranslations _
  have hδ0 : δ0 ∈ seq.ant.allCotranslations := DfMLFormula.circ_mem_allCotranslations _
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq, pVar, qVar]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq, pVar, qVar]
  have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨β0, δ0⟩)
      ⟨[(.one, 0)], [],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.prime (.var .one 1))))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.prime (.var .one 1)))))⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s2 : SoundReductionStep
      ⟨[(.one, 0)], [],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.prime (.var .one 1))))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.prime (.var .one 1)))))⟩
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.var .dual 2)))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩ :=
    .r6 _ _ _ _ (.one, 1) 2 (by decide) (by decide) (by decide)
  have s3 : SoundReductionStep
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.var .dual 2)))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .diaMinus (.closure (.tright (.var .one 0) (.var .dual 2))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩ :=
    .r3 _ _ _ _
  have s4 : SoundReductionStep
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .diaMinus (.closure (.tright (.var .one 0) (.var .dual 2))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩ S_mid :=
    .r7_diaMinus _ _ _ _
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨β0, δ0⟩) S_mid :=
    Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4
  have hfe1 := SoundReduces.frameEquiv hF2 hred
  have hfe2 : InequalitySystem.FrameEquiv F S_mid exFischerServi2System :=
    r2_galoisClosed_frameEquiv hF2 [(.one, 0)] [⟨.dual, 2, 1⟩] _ _ (by decide)
  have hwf : exFischerServi2System.WellFormedCvc := by
    have hwf0 := hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc ⟨β0, δ0⟩)
    exact ⟨fun c hc ↦ ⟨(hwf0.1 c hc).1, (hwf0.1 c hc).2⟩, hwf0.2⟩
  have hcorr := exFischerServi2System.localCorrespondent_correct (by decide) hwf F
  rw [seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2 hβ0 hδ0]
  have hfe := hfe1.trans hfe2
  rw [← hcorr]
  exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
    fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩

/-- Canonical system for `(K1)` (`◇p ∧ □q ⊢ ◇(p ∧ q)`) after `(R9)` (`main.tex` line 1416). -/
def exK1System : InequalitySystem .one :=
  ⟨[(.one, 0), (.one, 1)], [],
    .inter (.diaVert (.var .one 0)) (.boxMinus (.var .one 1)),
    .closure (.diaVert (.inter (.var .one 0) (.var .one 1)))⟩

/-- Explicit simplified first-order formula for `exK1System` (`main.tex` line 1430, with the
minimal instantiation `λ(P₁) = λ s. z ≤ s` yielding `z ≤ u` and bound world `w R_◇ u`). -/
theorem ex_k1_localCorrespondent (F : SortedFrame.{u}) (x : F.Z₁) :
    @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
        exK1System.localCorrespondent (RootVar.eval x) ↔
      ∀ z : F.Z₁, F.RDia x z → ∀ y : F.Z₂, F.I x y →
        ∃ w u : F.Z₁, F.I w y ∧ F.RDia w u ∧ preceqOne F.I z u ∧ F.RBox'' x u := by
  rw [← exK1System.localCorrespondent_correct_local (by decide) (by decide) F x]
  constructor
  · intro h z hxz y hxy
    let M : SortedModel F := ⟨fun k ↦ if k = 0 then closureOne F.I {z} else {s | F.RBox'' x s},
      fun _ ↦ ∅⟩
    have hgal : ∀ p, exK1System.isConstrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
      intro ⟨sp, j⟩ hp
      cases sp
      · rw [SortedModel.valAt_one, isGaloisAt_one]
        change IsGaloisOne F.I (if j = 0 then closureOne F.I {z} else {s | F.RBox'' x s})
        split_ifs
        · exact isGaloisOne_closureOne _
        · change IsGaloisOne F.I (polarDual F.I {v | F.RBox' x v})
          exact isGaloisOne_polarDual _
      · simp [exK1System, InequalitySystem.isConstrained_def] at hp
    have hmem := h M hgal ⟨⟨z, hxz, by simp [M]⟩, fun s hs ↦ hs⟩
    have hmem' : x ∈ (SortedFormula.closure
        (.diaVert (.inter (.var .one 0) (.var .one 1)))).evalSet M := hmem
    rw [SortedFormula.evalSet_closure_one, SortedFormula.evalSet_diaVert,
      mem_closureOne_iff] at hmem'
    by_contra hneg
    push Not at hneg
    apply hmem' y _ hxy
    rintro w ⟨u, hwu, hu0, hu1⟩ hwy
    change u ∈ closureOne F.I {z} at hu0
    change F.RBox'' x u at hu1
    exact hneg w u hwy hwu ((preceqOne_iff_closureOne z u).mpr hu0) hu1
  · intro h M hgal ⟨⟨z, hxz, hz⟩, hbox⟩
    have hgal0 : IsGaloisOne F.I (M.valOne 0) := hgal (.one, 0) (by decide)
    have hsub0 : closureOne F.I {z} ⊆ M.valOne 0 :=
      (closureOne_subset_iff hgal0 _).mpr (Set.singleton_subset_iff.mpr hz)
    have hsub1 : {s | F.RBox'' x s} ⊆ M.valOne 1 := fun s hs ↦ hbox s hs
    change x ∈ (SortedFormula.closure (.diaVert (.inter (.var .one 0) (.var .one 1)))).evalSet M
    rw [SortedFormula.evalSet_closure_one, SortedFormula.evalSet_diaVert, mem_closureOne_iff]
    intro y hy hxy
    obtain ⟨w, u, hwy, hwu, hzu, hRxu⟩ := h z hxz y hxy
    exact hy w ⟨u, hwu, hsub0 ((preceqOne_iff_closureOne z u).mp hzu), hsub1 hRxu⟩ hwy

/-- Conditional correspondence for `(K1)` (`◇p ∧ □q ⊢ ◇(p ∧ q)`): on any smooth frame `F`
(no `(F0)` required), `(K1)` frame validity implies `exK1System.localCorrespondent` (equivalently
its simplified first-order formula) unconditionally via `r9_forward`. The converse fails in
general (see `ErrataCounterexamples.lean`), and full equivalence holds whenever `F.diaVert`
preserves Galois stability. -/
theorem ex_k1_valid_implies_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    ((DfMLSequent.mk (.and (.dia (.var 0)) (.box (.var 1)))
        (.dia (.and (.var 0) (.var 1)))).ValidOnFrame F →
      ∀ x z : F.Z₁, F.RDia x z → ∀ y : F.Z₂, F.I x y →
        ∃ w u : F.Z₁, F.I w y ∧ F.RDia w u ∧ preceqOne F.I z u ∧ F.RBox'' x u) ∧
    ((∀ A : Set F.Z₁, IsGaloisOne F.I A → IsGaloisOne F.I (F.diaVert A)) →
      ((DfMLSequent.mk (.and (.dia (.var 0)) (.box (.var 1)))
          (.dia (.and (.var 0) (.var 1)))).ValidOnFrame F ↔
        ∀ x z : F.Z₁, F.RDia x z → ∀ y : F.Z₂, F.I x y →
          ∃ w u : F.Z₁, F.I w y ∧ F.RDia w u ∧ preceqOne F.I z u ∧ F.RBox'' x u)) := by
  let seq : DfMLSequent := ⟨.and (.dia (.var 0)) (.box (.var 1)), .dia (.and (.var 0) (.var 1))⟩
  let α0 : SortedFormula .one :=
    .inter (.closure (.diaVert (.closure (.var .one 0))))
      (.prime (.diaMinus (.prime (.var .one 1))))
  let η0 : SortedFormula .one :=
    .closure (.diaVert (.inter (.closure (.var .one 0)) (.closure (.var .one 1))))
  let S_pre9 : InequalitySystem .one :=
    ⟨[(.one, 0), (.one, 1)], [],
      .inter (.closure (.diaVert (.var .one 0))) (.boxMinus (.var .one 1)),
      .closure (.diaVert (.inter (.var .one 0) (.var .one 1)))⟩
  have hα0 : α0 ∈ seq.ant.allTranslations := by decide
  have hη0 : η0 ∈ seq.cons.allTranslations := by decide
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨α0, η0⟩)
      ⟨[], [], .inter (.closure (.diaVert (.closure (.var .one 0))))
          (.boxMinus (.closure (.var .one 1))), η0⟩ :=
    .r5_ant _ _ _ _ _ (by decide)
  have s2 : SoundReductionStep
      ⟨[], [], .inter (.closure (.diaVert (.closure (.var .one 0))))
          (.boxMinus (.closure (.var .one 1))), η0⟩
      ⟨[(.one, 0)], [],
        .inter (.closure (.diaVert (.var .one 0))) (.boxMinus (.closure (.var .one 1))),
        .closure (.diaVert (.inter (.var .one 0) (.closure (.var .one 1))))⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s3 : SoundReductionStep
      ⟨[(.one, 0)], [],
        .inter (.closure (.diaVert (.var .one 0))) (.boxMinus (.closure (.var .one 1))),
        .closure (.diaVert (.inter (.var .one 0) (.closure (.var .one 1))))⟩
      S_pre9 :=
    .r4 _ _ _ _ (.one, 1) (by decide) (by decide)
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨α0, η0⟩) S_pre9 :=
    Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3
  have hfe := SoundReduces.frameEquiv hF2 hred
  have hwf : exK1System.WellFormedCvc := ⟨(fun _ h ↦ by cases h), List.Pairwise.nil⟩
  have hcorr := exK1System.localCorrespondent_correct (by decide) hwf F
  rw [realize_localFormulaToSentence_iff] at hcorr
  have hpre_iff : seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, S_pre9.SatisfiesConstraints M → S_pre9.mainSequent.ValidInModel M := by
    rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2 hα0 hη0]
    exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
      fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
  have hfo_iff : (∀ M : SortedModel F, exK1System.SatisfiesConstraints M →
        exK1System.mainSequent.ValidInModel M) ↔
      ∀ x z : F.Z₁, F.RDia x z → ∀ y : F.Z₂, F.I x y →
        ∃ w u : F.Z₁, F.I w y ∧ F.RDia w u ∧ preceqOne F.I z u ∧ F.RBox'' x u := by
    rw [hcorr]
    exact forall_congr' fun x ↦ ex_k1_localCorrespondent F x
  refine ⟨fun hvalid ↦ ?_, fun hgalDia ↦ ?_⟩
  · rw [← hfo_iff]
    intro M hM
    exact r9_forward M (.diaVert (.var .one 0)) (.boxMinus (.var .one 1))
      (.closure (.diaVert (.inter (.var .one 0) (.var .one 1)))) (hpre_iff.mp hvalid M hM)
  · rw [hpre_iff, ← hfo_iff]
    refine forall_congr' fun M ↦ imp_congr_right fun hM ↦ ?_
    have hgal0 : IsGaloisAt F.I .one ((SortedFormula.diaVert (.var .one 0)).evalSet M) := by
      have hg0 : IsGaloisOne F.I (M.valOne 0) := by
        have hs0 := hM.1 (.one, 0) (by decide)
        change closureOne F.I (M.valOne 0) ⊆ M.valOne 0 at hs0
        exact isGaloisOne_iff.mpr (Set.Subset.antisymm hs0 (subset_closureOne _))
      exact hgalDia (M.valOne 0) hg0
    exact r9_equiv_of_isGalois M (.diaVert (.var .one 0)) (.boxMinus (.var .one 1))
      (.closure (.diaVert (.inter (.var .one 0) (.var .one 1)))) hgal0

/-- Canonical system for `(K2)` (`□(p ∨ q) ⊢ ◇p ∨ □q`) after `(R9)` (`main.tex` line 1443). -/
def exK2System : InequalitySystem .dual :=
  ⟨[], [⟨.dual, 2, 0⟩, ⟨.dual, 3, 1⟩],
    .inter (.boxVert (.var .dual 2)) (.diaMinus (.var .dual 3)),
    .closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))⟩

/-- Conditional correspondence for `(K2)` (`□(p ∨ q) ⊢ ◇p ∨ □q`): on any smooth frame `F`
(no `(F0)` required), `(K2)` frame validity implies `exK2System.localCorrespondent` unconditionally
via `r9_forward`, and equivalence holds whenever `F.diaMinus` preserves Galois co-stability. -/
theorem ex_k2_valid_implies_correspondent {F : SortedFrame.{u}} (hF2 : F.IsSmooth) :
    ((DfMLSequent.mk (.box (.or (.var 0) (.var 1)))
        (.or (.dia (.var 0)) (.box (.var 1)))).ValidOnFrame F →
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence exK2System.localCorrespondent)) ∧
    ((∀ B : Set F.Z₂, IsGaloisDual F.I B → IsGaloisDual F.I (F.diaMinus B)) →
      ((DfMLSequent.mk (.box (.or (.var 0) (.var 1)))
          (.or (.dia (.var 0)) (.box (.var 1)))).ValidOnFrame F ↔
        @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
          (localFormulaToSentence exK2System.localCorrespondent))) := by
  let seq : DfMLSequent := ⟨.box (.or (.var 0) (.var 1)), .or (.dia (.var 0)) (.box (.var 1))⟩
  let β0 : SortedFormula .dual :=
    .inter (.prime (.diaVert (.closure (.var .one 0))))
      (.closure (.diaMinus (.prime (.var .one 1))))
  let δ0 : SortedFormula .dual :=
    .closure (.diaMinus (.inter (.prime (.var .one 0)) (.prime (.var .one 1))))
  let S_pre9 : InequalitySystem .dual :=
    ⟨[], [⟨.dual, 2, 0⟩, ⟨.dual, 3, 1⟩],
      .inter (.boxVert (.var .dual 2)) (.closure (.diaMinus (.var .dual 3))),
      .closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))⟩
  have hβ0 : β0 ∈ seq.cons.allCotranslations := by decide
  have hδ0 : δ0 ∈ seq.ant.allCotranslations := by decide
  have hbt1 : seq.ant.IsBotTopFree := by simp [seq]
  have hbt2 : seq.cons.IsBotTopFree := by simp [seq]
  have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨β0, δ0⟩)
      ⟨[], [], .inter (.boxVert (.closure (.prime (.var .one 0))))
          (.closure (.diaMinus (.prime (.var .one 1)))), δ0⟩ :=
    .r5_ant _ _ _ _ _ (by decide)
  have s2 : SoundReductionStep
      ⟨[], [], .inter (.boxVert (.closure (.prime (.var .one 0))))
          (.closure (.diaMinus (.prime (.var .one 1)))), δ0⟩
      ⟨[], [], .inter (.boxVert (.prime (.var .one 0)))
          (.closure (.diaMinus (.prime (.var .one 1)))), δ0⟩ :=
    .r5_ant _ _ _ _ _ (by decide)
  have s3 : SoundReductionStep
      ⟨[], [], .inter (.boxVert (.prime (.var .one 0)))
          (.closure (.diaMinus (.prime (.var .one 1)))), δ0⟩
      ⟨[], [⟨.dual, 2, 0⟩],
        .inter (.boxVert (.var .dual 2)) (.closure (.diaMinus (.prime (.var .one 1)))),
        .closure (.diaMinus (.inter (.var .dual 2) (.prime (.var .one 1))))⟩ :=
    .r6 _ _ _ _ (.one, 0) 2 (by decide) (by decide) (by decide)
  have s4 : SoundReductionStep
      ⟨[], [⟨.dual, 2, 0⟩],
        .inter (.boxVert (.var .dual 2)) (.closure (.diaMinus (.prime (.var .one 1)))),
        .closure (.diaMinus (.inter (.var .dual 2) (.prime (.var .one 1))))⟩
      S_pre9 :=
    .r6 _ _ _ _ (.one, 1) 3 (by decide) (by decide) (by decide)
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨β0, δ0⟩) S_pre9 :=
    Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4
  have hfe := SoundReduces.frameEquiv hF2 hred
  have hwf : exK2System.WellFormedCvc :=
    hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc ⟨β0, δ0⟩)
  have hcorr := exK2System.localCorrespondent_correct (by decide) hwf F
  have hpre_iff : seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, S_pre9.SatisfiesConstraints M → S_pre9.mainSequent.ValidInModel M := by
    rw [seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2 hβ0 hδ0]
    exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
      fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
  have hswap : ∀ M : SortedModel F,
      (SortedFormula.inter (.diaMinus (.var .dual 3)) (.boxVert (.var .dual 2))).evalSet M =
        (SortedFormula.inter (.boxVert (.var .dual 2)) (.diaMinus (.var .dual 3))).evalSet M ∧
      (SortedFormula.inter (.closure (.diaMinus (.var .dual 3)))
          (.boxVert (.var .dual 2))).evalSet M =
        (SortedFormula.inter (.boxVert (.var .dual 2))
          (.closure (.diaMinus (.var .dual 3)))).evalSet M := fun M ↦ by
    exact ⟨by simp only [SortedFormula.evalSet_inter, Set.inter_comm],
      by simp only [SortedFormula.evalSet_inter, Set.inter_comm]⟩
  refine ⟨fun hvalid ↦ ?_, fun hgalDia ↦ ?_⟩
  · rw [← hcorr]
    intro M hM
    have hm := hpre_iff.mp hvalid M hM
    rw [SortedSequent.validInModel_iff] at hm
    change (SortedFormula.inter (.boxVert (.var .dual 2))
        (.closure (.diaMinus (.var .dual 3)))).evalSet M ⊆
      (SortedFormula.closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))).evalSet M at hm
    rw [← (hswap M).2] at hm
    have hf := r9_forward M (.diaMinus (.var .dual 3)) (.boxVert (.var .dual 2))
      (.closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))) hm
    change exK2System.mainSequent.ValidInModel M
    rw [SortedSequent.validInModel_iff]
    change (SortedFormula.inter (.boxVert (.var .dual 2)) (.diaMinus (.var .dual 3))).evalSet M ⊆
      (SortedFormula.closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))).evalSet M
    rwa [← (hswap M).1]
  · rw [hpre_iff, ← hcorr]
    refine forall_congr' fun M ↦ imp_congr_right fun hM ↦ ?_
    have hgal3 : IsGaloisAt F.I .dual ((SortedFormula.diaMinus (.var .dual 3)).evalSet M) := by
      have hg3 : IsGaloisDual F.I (M.valDual 3) :=
        isGaloisAt_dual.mp (InequalitySystem.isGaloisAt_of_isConstrained hM (p := (.dual, 3))
          (by decide))
      exact hgalDia (M.valDual 3) hg3
    have heqv := r9_equiv_of_isGalois M (.diaMinus (.var .dual 3)) (.boxVert (.var .dual 2))
      (.closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))) hgal3
    change S_pre9.mainSequent.ValidInModel M ↔ exK2System.mainSequent.ValidInModel M
    rw [SortedSequent.validInModel_iff, SortedSequent.validInModel_iff]
    change (SortedFormula.inter (.boxVert (.var .dual 2))
          (.closure (.diaMinus (.var .dual 3)))).evalSet M ⊆
        (SortedFormula.closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))).evalSet M ↔
      (SortedFormula.inter (.boxVert (.var .dual 2)) (.diaMinus (.var .dual 3))).evalSet M ⊆
        (SortedFormula.closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))).evalSet M
    rw [← (hswap M).2, ← (hswap M).1]
    exact heqv

end Section44AndConditionalCorrespondents

end Papers.arxiv_2503_12523
