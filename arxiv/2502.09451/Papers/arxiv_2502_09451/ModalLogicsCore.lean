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

public import PaperLib.Logic.Modal.UltrafilterExtension
public import PaperLib.ModelTheory.Saturation.Frayne
public import Papers.arxiv_2502_09451.DecomposedEquiv
public import Papers.arxiv_2502_09451.ElementaryExtensions
public import Papers.arxiv_2502_09451.ElementaryPreservation
public import Papers.arxiv_2502_09451.PointedBisimulation

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Valuation-Bisimulation Equivalence for Modal Frame Logics (Section 2.5)

Helper theorem `frameLogic_ue_eq_ultrapower_of_decomposed_equiv` establishing
$\Lambda(\mathcal{A}_1^{\mathrm{ue}}) = \Lambda(\mathcal{A}_2^*)$ via valuation-restricted
Kripke bisimulations (`frameLogic_subset_of_pOmegaSystem`) and neighborhood counting
(`lemma_26_ii`, `lemma_26_iii`) for almost bounded structures with elementarily equivalent
decomposed structures.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451
universe u v w
open Cardinal Filter FirstOrder FirstOrder.Language SetRel
/-! ### Valuation-Bisimulation Proof of Theorem 2.12 and Corollary 2.13 -/
private theorem realize_relabel_inr_zero {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} (v : α → M) (φ : L.Formula (Fin 1)) (xs : Fin 1 → M) :
    (BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) φ).Realize v xs ↔
      φ.Realize ![xs 0] := by
  rw [BoundedFormula.realize_relabel]; unfold Formula.Realize
  refine iff_of_eq ?_; congr 1
  · ext j; fin_cases j; simp
  · ext (j : Fin 0); exact Fin.elim0 j

private lemma ne_d_of_realize_ballTypeFormula {A M : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (S_M P_M : SetRel M M) (d_M : infDegreeNodes R → M) (u : Ultrafilter A) (n : ℕ) (a : M)
    (h : @Formula.Realize (decomposedLang (infDegreeNodes R)) M
      (mkDecomposedStructure S_M P_M d_M) (Fin 1) (ballTypeFormula hR u n) ![a]) :
    ∀ t : infDegreeNodes R, a ≠ d_M t := by
  intro t heq
  let _ : (decomposedLang (infDegreeNodes R)).Structure M := mkDecomposedStructure S_M P_M d_M
  rw [ballTypeFormula_def] at h; dsimp only at h
  rw [BoundedFormula.realize_exs] at h
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
    BoundedFormula.realize_not] at h
  obtain ⟨xs, ⟨⟨⟨_, hneC⟩, _⟩, _⟩⟩ := h
  have h0 := hneC (t, ⟨0, Nat.zero_lt_succ _⟩)
  simp only [BoundedFormula.Realize, Term.realize_func] at h0
  exact h0 heq.symm

/-- Auxiliary lemma: if `R₁` and `R₂` are almost bounded on `Type u` with a bijection
`eInf : infDegreeNodes R₁ ≃ infDegreeNodes R₂` inducing `structCirc R₁ ≡ structCirc R₂`, and
`D : Ultrafilter I` is $\aleph_1$-incomplete (`I : Type u`), then
`ModalFormula.frameLogic K R₁.ultrafilterExtension` equals
`ModalFormula.frameLogic K (ultrapowerRel R₂ D)`. -/
theorem frameLogic_ue_eq_ultrapower_of_decomposed_equiv
    {A₁ A₂ I : Type u} {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {d₁ d₂ : ℕ}
    (hR₁ : IsAlmostBoundedWith R₁ d₁) (hR₂ : IsAlmostBoundedWith R₂ d₂)
    [Finite (infDegreeNodes R₁)] [Finite (infDegreeNodes R₂)]
    (eInf : infDegreeNodes R₁ ≃ infDegreeNodes R₂)
    (hcirc_eq : @Language.ElementarilyEquivalent (decomposedLang (infDegreeNodes R₁)) A₁ A₂
      (structCirc R₁) (reindexDecomposedStructure eInf (structCirc R₂)))
    {D : Ultrafilter I} (hD_inc : IsAlephOneIncomplete D) (K : Type w) :
    ModalFormula.frameLogic K R₁.ultrafilterExtension =
      ModalFormula.frameLogic K (ultrapowerRel R₂ D) := by
  classical
  rcases isEmpty_or_nonempty A₁ with hA₁_emp | hA₁_ne
  · have hA₂_emp : IsEmpty A₂ := by
      refine ⟨fun a₂ ↦ ?_⟩
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
        reindexDecomposedStructure eInf (structCirc R₂)
      let exTop : (decomposedLang (infDegreeNodes R₁)).Sentence := BoundedFormula.exs (n := 1) ⊤
      have hex₂ : @Sentence.Realize (decomposedLang (infDegreeNodes R₁)) A₂
          (reindexDecomposedStructure eInf (structCirc R₂)) exTop :=
        BoundedFormula.realize_exs.mpr ⟨fun _ : Fin 1 ↦ a₂, BoundedFormula.realize_top.mpr trivial⟩
      obtain ⟨f₁, _⟩ := BoundedFormula.realize_exs.mp
        ((Language.elementarilyEquivalent_iff.mp hcirc_eq exTop).mpr hex₂)
      exact hA₁_emp.false (f₁ 0)
    have hue_emp : IsEmpty (Ultrafilter A₁) :=
      ⟨fun u ↦ let ⟨a, _⟩ := u.nonempty_of_mem Filter.univ_mem; hA₁_emp.false a⟩
    have hustar_emp : IsEmpty (Language.Ultrapower D A₂) :=
      (Language.Ultrapower.isEmpty_iff A₂ D).mpr hA₂_emp
    ext φ
    simp only [ModalFormula.mem_frameLogic_iff, ModalFormula.validOnFrame_iff]
    exact ⟨fun _ _ w ↦ False.elim (hustar_emp.false w),
      fun _ _ w ↦ False.elim (hue_emp.false w)⟩
  by_cases hfin₁ : Finite A₁
  · let _ : Fintype A₁ := Fintype.ofFinite A₁
    let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
    let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
      reindexDecomposedStructure eInf (structCirc R₂)
    let n₁ := Fintype.card A₁
    let e₁ := Fintype.equivFin A₁
    let diagSent : (decomposedLang (infDegreeNodes R₁)).Sentence :=
      BoundedFormula.exs
        ((BoundedFormula.iInf fun p : Fin n₁ × Fin n₁ ↦
          if p.1 < p.2 then
            ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
          else ⊤) ⊓
         (BoundedFormula.iInf fun p : Fin n₁ × Fin n₁ ↦
          if (e₁.symm p.1, e₁.symm p.2) ∈ boundedPart R₁ then
            BoundedFormula.rel (decomposedSRel (infDegreeNodes R₁))
              ![Term.var (Sum.inr p.1), Term.var (Sum.inr p.2)]
          else ∼(BoundedFormula.rel (decomposedSRel (infDegreeNodes R₁))
              ![Term.var (Sum.inr p.1), Term.var (Sum.inr p.2)])) ⊓
         (BoundedFormula.iInf fun p : Fin n₁ × Fin n₁ ↦
          if (e₁.symm p.1, e₁.symm p.2) ∈ infEdges R₁ then
            BoundedFormula.rel (decomposedPRel (infDegreeNodes R₁))
              ![Term.var (Sum.inr p.1), Term.var (Sum.inr p.2)]
          else ∼(BoundedFormula.rel (decomposedPRel (infDegreeNodes R₁))
              ![Term.var (Sum.inr p.1), Term.var (Sum.inr p.2)])) ⊓
         BoundedFormula.all
          (BoundedFormula.iSup fun i : Fin n₁ ↦
            BoundedFormula.equal (Term.var (Sum.inr (Fin.last n₁)))
              (Term.var (Sum.inr i.castSucc))))
    have hdiag₀ : @Sentence.Realize (decomposedLang (infDegreeNodes R₁)) A₁
        (structCirc R₁) diagSent := by
      refine BoundedFormula.realize_exs.mpr ⟨fun i ↦ e₁.symm i,
        BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr ⟨
          BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
        split_ifs with hlt
        · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
          exact fun heq' ↦ ne_of_lt hlt (e₁.symm.injective heq')
        · exact BoundedFormula.realize_top.mpr trivial
      · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
        split_ifs with hp <;> simp [BoundedFormula.Realize, mkDecomposedStructure_S, hp]
      · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
        split_ifs with hp <;> simp [BoundedFormula.Realize, mkDecomposedStructure_P, hp]
      · refine BoundedFormula.realize_all.mpr fun a ↦ BoundedFormula.realize_iSup.mpr ⟨e₁ a, ?_⟩
        simp [BoundedFormula.Realize]
    have hdiag₁ : @Sentence.Realize (decomposedLang (infDegreeNodes R₁)) A₂
        (reindexDecomposedStructure eInf (structCirc R₂)) diagSent :=
      (Language.elementarilyEquivalent_iff.mp hcirc_eq diagSent).mp hdiag₀
    obtain ⟨f₂, hf₂⟩ := BoundedFormula.realize_exs.mp hdiag₁
    rcases BoundedFormula.realize_inf.mp hf₂ with ⟨hf₂_123, hf₂_all⟩
    rcases BoundedFormula.realize_inf.mp hf₂_123 with ⟨hf₂_12, hf₂_P⟩
    rcases BoundedFormula.realize_inf.mp hf₂_12 with ⟨hf₂_inj, hf₂_S⟩
    have hf₂_bij : Function.Bijective f₂ := by
      refine ⟨fun i j hij ↦ ?_, fun y ↦ ?_⟩
      · by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h := BoundedFormula.realize_iInf.mp hf₂_inj (i, j)
          dsimp only at h
          rw [ite_eq_left (show i < j from hlt)] at h
          simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
          exact h hij
        · have h := BoundedFormula.realize_iInf.mp hf₂_inj (j, i)
          dsimp only at h
          rw [ite_eq_left (show j < i from hgt)] at h
          simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
          exact h hij.symm
      · obtain ⟨i, hi⟩ := BoundedFormula.realize_iSup.mp (BoundedFormula.realize_all.mp hf₂_all y)
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
          Fin.snoc_last, Fin.snoc_castSucc] at hi
        exact ⟨i, hi.symm⟩
    have hfin₂ : Finite A₂ := Finite.of_equiv (Fin n₁) (Equiv.ofBijective f₂ hf₂_bij)
    let _ : Fintype A₂ := Fintype.ofFinite A₂
    let φ₁₂ : A₁ ≃ A₂ := e₁.trans (Equiv.ofBijective f₂ hf₂_bij)
    have hφ₁₂_R : ∀ x y : A₁, (φ₁₂ x, φ₁₂ y) ∈ R₂ ↔ (x, y) ∈ R₁ := by
      intro x y
      have hS := BoundedFormula.realize_iInf.mp hf₂_S (e₁ x, e₁ y)
      have hP := BoundedFormula.realize_iInf.mp hf₂_P (e₁ x, e₁ y)
      dsimp only at hS hP
      have hS' : (φ₁₂ x, φ₁₂ y) ∈ boundedPart R₂ ↔ (x, y) ∈ boundedPart R₁ := by
        by_cases hp : (e₁.symm (e₁ x), e₁.symm (e₁ y)) ∈ boundedPart R₁
        · rw [ite_eq_left hp] at hS
          change (f₂ (e₁ x), f₂ (e₁ y)) ∈ boundedPart R₂ at hS
          simp only [Equiv.symm_apply_apply] at hp
          simpa [φ₁₂, hp] using hS
        · rw [ite_eq_right hp] at hS
          change (f₂ (e₁ x), f₂ (e₁ y)) ∉ boundedPart R₂ at hS
          simp only [Equiv.symm_apply_apply] at hp
          simpa [φ₁₂, hp] using hS
      have hP' : (φ₁₂ x, φ₁₂ y) ∈ infEdges R₂ ↔ (x, y) ∈ infEdges R₁ := by
        by_cases hp : (e₁.symm (e₁ x), e₁.symm (e₁ y)) ∈ infEdges R₁
        · rw [ite_eq_left hp] at hP
          change (f₂ (e₁ x), f₂ (e₁ y)) ∈ infEdges R₂ at hP
          simp only [Equiv.symm_apply_apply] at hp
          simpa [φ₁₂, hp] using hP
        · rw [ite_eq_right hp] at hP
          change (f₂ (e₁ x), f₂ (e₁ y)) ∉ infEdges R₂ at hP
          simp only [Equiv.symm_apply_apply] at hp
          simpa [φ₁₂, hp] using hP
      rw [← boundedPart_union_infEdges R₁, ← boundedPart_union_infEdges R₂]
      simp only [Set.mem_union, hS', hP']
    let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
    let _ : Language.graph.Structure A₂ := R₂.toGraphStructure
    let _ : Language.graph.Structure (Ultrafilter A₁) := R₁.ultrafilterExtension.toGraphStructure
    let _ : Language.graph.Structure (Ultrapower D A₂) := (ultrapowerRel R₂ D).toGraphStructure
    let eq_ue1 : @Language.Equiv Language.graph A₁ (Ultrafilter A₁)
        R₁.toGraphStructure R₁.ultrafilterExtension.toGraphStructure :=
      { toEquiv := Equiv.ofBijective pure ⟨Ultrafilter.pure_injective, fun u ↦
          let ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem Set.finite_univ Filter.univ_mem
          ⟨a, ha.symm⟩⟩
        map_rel' := by
          intro m r x; match m, r with
          | 2, .adj => exact SetRel.pure_mem_ultrafilterExtension_iff }
    let eq_star2 : @Language.Equiv Language.graph A₂ (Ultrapower D A₂)
        R₂.toGraphStructure (ultrapowerRel R₂ D).toGraphStructure :=
      { toEquiv := Equiv.ofBijective (Language.Ultrapower.const D)
          ⟨Language.Ultrapower.const_injective D, fun b ↦ by
            obtain ⟨a, _, ha⟩ := eq_const_of_finite_mem_ultrapower Set.finite_univ
              (a := Quotient.out b) Filter.univ_mem
            exact ⟨a, (ha.symm.trans (Quotient.out_eq b))⟩⟩
        map_rel' := by
          intro m r x; match m, r with
          | 2, .adj => exact const_mem_ultrapowerRel_iff R₂ D (x 0) (x 1) }
    let eq_all : @Language.Equiv Language.graph (Ultrafilter A₁) (Ultrapower D A₂)
        R₁.ultrafilterExtension.toGraphStructure (ultrapowerRel R₂ D).toGraphStructure :=
      { toEquiv := eq_ue1.toEquiv.symm.trans (φ₁₂.trans eq_star2.toEquiv)
        map_rel' := by
          intro m r x; match m, r with
          | 2, .adj =>
            have h1 : (eq_star2 (φ₁₂ (eq_ue1.symm (x 0))),
                eq_star2 (φ₁₂ (eq_ue1.symm (x 1)))) ∈ ultrapowerRel R₂ D ↔
                (φ₁₂ (eq_ue1.symm (x 0)), φ₁₂ (eq_ue1.symm (x 1))) ∈ R₂ :=
              eq_star2.map_rel Language.graphRel.adj
                ![φ₁₂ (eq_ue1.symm (x 0)), φ₁₂ (eq_ue1.symm (x 1))]
            have h2 := hφ₁₂_R (eq_ue1.symm (x 0)) (eq_ue1.symm (x 1))
            have h3 : (eq_ue1.symm (x 0), eq_ue1.symm (x 1)) ∈ R₁ ↔
                (x 0, x 1) ∈ R₁.ultrafilterExtension :=
              eq_ue1.symm.map_rel Language.graphRel.adj ![x 0, x 1]
            exact h1.trans (h2.trans h3) }
    have hrel_ue : @Language.graphRelSet (Ultrafilter A₁)
        R₁.ultrafilterExtension.toGraphStructure = R₁.ultrafilterExtension :=
      FirstOrder.Language.graphRelSet_toGraphStructure R₁.ultrafilterExtension
    have hrel_star : @Language.graphRelSet (Ultrapower D A₂)
        (ultrapowerRel R₂ D).toGraphStructure = ultrapowerRel R₂ D :=
      FirstOrder.Language.graphRelSet_toGraphStructure (ultrapowerRel R₂ D)
    rw [← hrel_ue, ← hrel_star]
    exact FirstOrder.Language.Equiv.frameLogic_graphRelSet_eq (K := K) eq_all
  · -- Infinite case: valuation-restricted bisimulations in both directions
    have _ : Infinite A₁ := not_finite_iff_infinite.mp hfin₁
    have hA₁_ne : Nonempty A₁ := inferInstance
    let S₁ := boundedPart R₁
    let P₁ := infEdges R₁
    let S₂ := boundedPart R₂
    let P₂ := infEdges R₂
    have hS₁ : IsBoundedWith S₁ d₁ := isBoundedWith_boundedPart hR₁
    have hS₂ : IsBoundedWith S₂ d₂ := isBoundedWith_boundedPart hR₂
    let S₁_ue := S₁.ultrafilterExtension
    let P₁_ue := P₁.ultrafilterExtension
    let d₁_ue : infDegreeNodes R₁ → Ultrafilter A₁ := fun t ↦ pure t.1
    let S₂_star := ultrapowerRel S₂ D
    let P₂_star := ultrapowerRel P₂ D
    let d₂_star : infDegreeNodes R₁ → Language.Ultrapower D A₂ :=
      fun t ↦ Language.Ultrapower.const D (eInf t).1
    have hS₁_ue : IsBoundedWith S₁_ue d₁ := hS₁.ultrafilterExtension
    have hS₂_star : IsBoundedWith S₂_star d₂ := hS₂.ultrapowerRel_isBoundedWith D
    have hR₁_ue_eq : R₁.ultrafilterExtension = S₁_ue ∪ P₁_ue := by
      rw [← boundedPart_union_infEdges R₁, SetRel.ultrafilterExtension_union]
    have hR₂_star_eq : ultrapowerRel R₂ D = S₂_star ∪ P₂_star := by
      ext ⟨a, b⟩
      obtain ⟨fa, rfl⟩ := Quotient.exists_rep a
      obtain ⟨fb, rfl⟩ := Quotient.exists_rep b
      change ((fa : Language.Ultrapower D A₂), (fb : Language.Ultrapower D A₂)) ∈
          ultrapowerRel R₂ D ↔
        ((fa : Language.Ultrapower D A₂), (fb : Language.Ultrapower D A₂)) ∈ S₂_star ∨
        ((fa : Language.Ultrapower D A₂), (fb : Language.Ultrapower D A₂)) ∈ P₂_star
      rw [mem_ultrapowerRel_iff, mem_ultrapowerRel_iff, mem_ultrapowerRel_iff,
        ← boundedPart_union_infEdges R₂]
      simp only [Set.mem_union, Set.ofPred_or, Ultrafilter.union_mem_iff]
      rfl
    have hd₁_ue_inj : Function.Injective d₁_ue := fun t₁ t₂ h ↦
      Subtype.ext (Ultrafilter.pure_injective h)
    have hd₂_star_inj : Function.Injective d₂_star := fun t₁ t₂ h ↦
      eInf.injective (Subtype.ext (Language.Ultrapower.const_injective D h))
    have hd₁_ue_iso : ∀ (t : infDegreeNodes R₁) (u : Ultrafilter A₁),
        (d₁_ue t, u) ∉ S₁_ue ∧ (u, d₁_ue t) ∉ S₁_ue :=
      structFlat_hd_iso R₁
    have hd₂_star_iso : ∀ (t : infDegreeNodes R₁) (b : Language.Ultrapower D A₂),
        (d₂_star t, b) ∉ S₂_star ∧ (b, d₂_star t) ∉ S₂_star :=
      fun t b ↦ structSharp_hd_iso R₂ D (eInf t) b
    have hP₁_ue_end : ∀ u v : Ultrafilter A₁,
        (u, v) ∈ P₁_ue → (∃ t : infDegreeNodes R₁, u = d₁_ue t) ∨
          (∃ t : infDegreeNodes R₁, v = d₁_ue t) :=
      fun u v huv ↦ structFlat_P_endpoints u v huv
    have hP₂_star_end : ∀ a b : Language.Ultrapower D A₂,
        (a, b) ∈ P₂_star → (∃ t : infDegreeNodes R₁, a = d₂_star t) ∨
          (∃ t : infDegreeNodes R₁, b = d₂_star t) := by
      intro a b hab
      rcases structSharp_P_endpoints D a b hab with ⟨t₂, ht₂⟩ | ⟨t₂, ht₂⟩
      · left; exact ⟨eInf.symm t₂, by simp [d₂_star, ht₂]⟩
      · right; exact ⟨eInf.symm t₂, by simp [d₂_star, ht₂]⟩
    have hP_const_iff : ∀ t₁ t₂ : infDegreeNodes R₁,
        (d₁_ue t₁, d₁_ue t₂) ∈ P₁_ue ↔ (d₂_star t₁, d₂_star t₂) ∈ P₂_star := by
      intro t₁ t₂
      rw [SetRel.pure_mem_ultrafilterExtension_iff, const_mem_ultrapowerRel_iff]
      have h1 : (t₁.1, t₂.1) ∈ P₁ ↔
          @Structure.RelMap (decomposedLang (infDegreeNodes R₁)) A₁ (structCirc R₁) 2
            (decomposedPRel (infDegreeNodes R₁)) ![t₁.1, t₂.1] := Iff.rfl
      have h2 : ((eInf t₁).1, (eInf t₂).1) ∈ P₂ ↔
          @Structure.RelMap (decomposedLang (infDegreeNodes R₁)) A₂
            (reindexDecomposedStructure eInf (structCirc R₂)) 2
            (decomposedPRel (infDegreeNodes R₁)) ![(eInf t₁).1, (eInf t₂).1] := Iff.rfl
      rw [h1, h2]
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
        reindexDecomposedStructure eInf (structCirc R₂)
      let σ : (decomposedLang (infDegreeNodes R₁)).Sentence :=
        BoundedFormula.rel (decomposedPRel (infDegreeNodes R₁))
          ![Term.func (l := 0) (decomposedConst t₁) Fin.elim0,
            Term.func (l := 0) (decomposedConst t₂) Fin.elim0]
      exact Language.elementarilyEquivalent_iff.mp hcirc_eq σ
    let κ₁ : Cardinal.{u} := max ℵ₀ ((2 : Cardinal.{u}) ^ #A₁)
    obtain ⟨I₁, D₁, hD₁_reg⟩ := exists_isRegularUltrafilter κ₁
    have hD₁_inc : IsAlephOneIncomplete D₁ := hD₁_reg.isAlephOneIncomplete (le_max_left _ _)
    obtain ⟨f₁_elem, hf₁_pure, hf₁_iso⟩ :=
      exists_flatToSharpElementary hR₁ (hD₁_reg.mono (le_max_right _ _))
    let S₁_star := ultrapowerRel S₁ D₁
    let P₁_star := ultrapowerRel P₁ D₁
    let d₁_star : infDegreeNodes R₁ → Language.Ultrapower D₁ A₁ :=
      fun t ↦ Language.Ultrapower.const D₁ t.1
    have hcirc₁_eq_sharp₁ :
        @Language.ElementarilyEquivalent (decomposedLang (infDegreeNodes R₁)) A₁
          (Language.Ultrapower D₁ A₁) (structCirc R₁) (structSharp R₁ D₁) := by
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D₁ A₁) :=
        structSharp R₁ D₁
      rw [structSharp_eq_ultrapower_structCirc R₁ D₁]
      exact Language.Ultrapower.elementarilyEquivalent (decomposedLang (infDegreeNodes R₁)) A₁ D₁
    have ultraproduct_reindex_structCirc_eq :
        (let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
          reindexDecomposedStructure eInf (structCirc R₂)
        (inferInstance : (decomposedLang (infDegreeNodes R₁)).Structure
          ((D : Filter I).Product (fun _ ↦ A₂)))) =
          reindexDecomposedStructure eInf (structSharp R₂ D) := by
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
        reindexDecomposedStructure eInf (structCirc R₂)
      refine Structure.ext ?_ ?_
      · funext n fn x
        cases n with
        | zero =>
          have hx : x = fun _ : Fin 0 ↦ ((fun _ : I ↦ (eInf fn).1 : I → A₂) :
              (D : Filter I).Product (fun _ ↦ A₂)) := by ext i; exact Fin.elim0 i
          cases hx
          change _ = Language.Ultrapower.const D (eInf fn).1
          rw [Language.Ultrapower.const_def]
          exact Ultraproduct.funMap_cast fn (fun _ _ ↦ (eInf fn).1)
        | succ _ => exact PEmpty.elim fn
      · funext n r x
        cases n with
        | zero => exact PEmpty.elim r
        | succ m =>
          cases m with
          | zero => exact PEmpty.elim r
          | succ l =>
            cases l with
            | zero =>
              obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep (x 0)
              obtain ⟨a₁, ha₁⟩ := Quotient.exists_rep (x 1)
              have hx : x = fun k : Fin 2 ↦
                  ((fun i : I ↦ ![a₀ i, a₁ i] k : I → A₂) :
                    (D : Filter I).Product (fun _ ↦ A₂)) := by
                ext k; fin_cases k
                · exact ha₀.symm
                · exact ha₁.symm
              let pstr := @Ultraproduct.setoidPrestructure I (fun _ ↦ A₂) D
                (decomposedLang (infDegreeNodes R₁))
                (fun _ ↦ reindexDecomposedStructure eInf (structCirc R₂))
              cases r with
              | S_rel =>
                rw [hx]; refine propext ?_
                have h1 := @relMap_quotient_mk' (decomposedLang (infDegreeNodes R₁)) (I → A₂)
                  ((D : Filter I).productSetoid (fun _ ↦ A₂)) pstr 2
                  (decomposedSRel (infDegreeNodes R₁)) (fun k i ↦ ![a₀ i, a₁ i] k)
                exact h1.trans (mem_ultrapowerRel_iff S₂ D a₀ a₁).symm
              | P_rel =>
                rw [hx]; refine propext ?_
                have h1 := @relMap_quotient_mk' (decomposedLang (infDegreeNodes R₁)) (I → A₂)
                  ((D : Filter I).productSetoid (fun _ ↦ A₂)) pstr 2
                  (decomposedPRel (infDegreeNodes R₁)) (fun k i ↦ ![a₀ i, a₁ i] k)
                exact h1.trans (mem_ultrapowerRel_iff P₂ D a₀ a₁).symm
            | succ _ => exact PEmpty.elim r
    have hcirc₂_eq_sharp₂ :
        @Language.ElementarilyEquivalent (decomposedLang (infDegreeNodes R₁)) A₂
          (Language.Ultrapower D A₂)
          (reindexDecomposedStructure eInf (structCirc R₂))
          (reindexDecomposedStructure eInf (structSharp R₂ D)) := by
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
        reindexDecomposedStructure eInf (structCirc R₂)
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D A₂) :=
        reindexDecomposedStructure eInf (structSharp R₂ D)
      rw [← ultraproduct_reindex_structCirc_eq]
      exact Language.Ultrapower.elementarilyEquivalent (decomposedLang (infDegreeNodes R₁)) A₂ D
    have hflat₁_eq_circ₂ :
        @Language.ElementarilyEquivalent (decomposedLang (infDegreeNodes R₁))
          (Ultrafilter A₁) A₂
          (structFlat R₁) (reindexDecomposedStructure eInf (structCirc R₂)) := by
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Ultrafilter A₁) := structFlat R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D₁ A₁) :=
        structSharp R₁ D₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
        reindexDecomposedStructure eInf (structCirc R₂)
      exact ((f₁_elem.elementarilyEquivalent).trans hcirc₁_eq_sharp₁.symm).trans hcirc_eq
    have hA₂_ne : Nonempty A₂ := by
      have _ := hA₁_ne
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
        reindexDecomposedStructure eInf (structCirc R₂)
      let exTop : (decomposedLang (infDegreeNodes R₁)).Sentence := BoundedFormula.exs (n := 1) ⊤
      have hsent : @Sentence.Realize (decomposedLang (infDegreeNodes R₁)) A₁ (structCirc R₁)
          exTop :=
        BoundedFormula.realize_exs.mpr ⟨fun _ : Fin 1 ↦ Classical.arbitrary A₁,
          BoundedFormula.realize_top.mpr trivial⟩
      obtain ⟨g, _⟩ := BoundedFormula.realize_exs.mp
        ((Language.elementarilyEquivalent_iff.mp hcirc_eq exTop).mp hsent)
      exact ⟨g 0⟩
    have hsharp₂_str :
        reindexDecomposedStructure eInf (structSharp R₂ D) =
          mkDecomposedStructure S₂_star P₂_star d₂_star := by
      refine Structure.ext ?_ ?_
      · funext n fn x; cases n with | zero => rfl | succ _ => exact PEmpty.elim fn
      · funext n r x
        cases n with
        | zero => exact PEmpty.elim r
        | succ m => cases m with | zero => exact PEmpty.elim r | succ l =>
          cases l with | zero => cases r <;> rfl | succ _ => exact PEmpty.elim r
    -- Every non-constant u in Ultrafilter A₁ has a matching PointedPOmegaIso partner
    have hex_star_of_ue : ∀ u : Ultrafilter A₁, (∀ t : infDegreeNodes R₁, u ≠ d₁_ue t) →
        ∃ b : Language.Ultrapower D A₂, (∀ t : infDegreeNodes R₁, b ≠ d₂_star t) ∧
          Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₂_star P₂_star d₂_star u b) := by
      intro u hu_ne
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Ultrafilter A₁) := structFlat R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
        reindexDecomposedStructure eInf (structCirc R₂)
      have hp_fin : ∀ s : Finset ((decomposedLang (infDegreeNodes R₁)).Formula (Fin 1)),
          (↑s : Set ((decomposedLang (infDegreeNodes R₁)).Formula (Fin 1))) ⊆ ballType hR₁ u →
          ∃ m : A₂, ∀ φ ∈ s, Formula.Realize φ ![m] := by
        intro s hs_sub
        let conjSent : (decomposedLang (infDegreeNodes R₁)).Sentence :=
          BoundedFormula.exs (BoundedFormula.iInf fun φ : s ↦
            BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) φ.1)
        have hflat_real : @Sentence.Realize (decomposedLang (infDegreeNodes R₁))
            (Ultrafilter A₁) (structFlat R₁) conjSent :=
          BoundedFormula.realize_exs.mpr ⟨fun _ : Fin 1 ↦ u,
            BoundedFormula.realize_iInf.mpr fun φ ↦
              (realize_relabel_inr_zero default φ.1 (fun _ : Fin 1 ↦ u)).mpr
                ((realize_ballType_iff_nonempty_pointedPOmegaIso hR₁
                  S₁_ue P₁_ue d₁_ue hd₁_ue_iso u u hu_ne).mpr
                  ⟨PointedPOmegaIso.refl S₁_ue P₁_ue d₁_ue u⟩ φ.1 (hs_sub φ.2))⟩
        obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp
          ((Language.elementarilyEquivalent_iff.mp hflat₁_eq_circ₂ conjSent).mp hflat_real)
        exact ⟨xs 0, fun φ hφ ↦ (realize_relabel_inr_zero default φ xs).mp
          (BoundedFormula.realize_iInf.mp hxs ⟨φ, hφ⟩)⟩
      obtain ⟨b, hb_real⟩ := hD_inc.exists_realize_of_countable
        (M := A₂) (ballType hR₁ u)
        (Set.countable_range (ballTypeFormula hR₁ u)) hp_fin
      have hb_real' : ∀ φ ∈ ballType hR₁ u,
          @Formula.Realize (decomposedLang (infDegreeNodes R₁)) (Language.Ultrapower D A₂)
            (mkDecomposedStructure S₂_star P₂_star d₂_star) (Fin 1) φ ![b] := by
        intro φ hφ
        rw [← hsharp₂_str, ← ultraproduct_reindex_structCirc_eq]
        exact hb_real φ hφ
      have hb_ne := ne_d_of_realize_ballTypeFormula hR₁ S₂_star P₂_star d₂_star u 0 b
        (hb_real' (ballTypeFormula hR₁ u 0) ⟨0, rfl⟩)
      exact ⟨b, hb_ne, (realize_ballType_iff_nonempty_pointedPOmegaIso hR₁
        S₂_star P₂_star d₂_star hd₂_star_iso u b hb_ne).mp hb_real'⟩
    have hex_ue_of_star : ∀ b : Language.Ultrapower D A₂, (∀ t : infDegreeNodes R₁, b ≠ d₂_star t) →
        ∃ u : Ultrafilter A₁, (∀ t : infDegreeNodes R₁, u ≠ d₁_ue t) ∧
          Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₂_star P₂_star d₂_star u b) := by
      intro b hb_ne
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D A₂) :=
        reindexDecomposedStructure eInf (structSharp R₂ D)
      let psiSeq : ℕ → (decomposedLang (infDegreeNodes R₁)).Formula (Fin 1) := fun n ↦
        generalBallFormula S₂_star P₂_star d₂_star b n (hS₂_star.finite_reachBall n b)
      let pStar : Set ((decomposedLang (infDegreeNodes R₁)).Formula (Fin 1)) := Set.range psiSeq
      have hp_fin : ∀ s : Finset ((decomposedLang (infDegreeNodes R₁)).Formula (Fin 1)),
          (↑s : Set ((decomposedLang (infDegreeNodes R₁)).Formula (Fin 1))) ⊆ pStar →
          ∃ m : A₁, ∀ φ ∈ s, Formula.Realize φ ![m] := by
        intro s hs_sub
        let conjSent : (decomposedLang (infDegreeNodes R₁)).Sentence :=
          BoundedFormula.exs (BoundedFormula.iInf fun φ : s ↦
            BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1)) φ.1)
        have hsharp₂_real : @Sentence.Realize (decomposedLang (infDegreeNodes R₁))
            (Language.Ultrapower D A₂)
            (reindexDecomposedStructure eInf (structSharp R₂ D)) conjSent := by
          refine BoundedFormula.realize_exs.mpr ⟨fun _ : Fin 1 ↦ b,
            BoundedFormula.realize_iInf.mpr fun φ ↦
              (realize_relabel_inr_zero default φ.1 (fun _ : Fin 1 ↦ b)).mpr ?_⟩
          obtain ⟨n, hn⟩ := hs_sub φ.2
          have hφ_b : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
              (Language.Ultrapower D A₂)
              (mkDecomposedStructure S₂_star P₂_star d₂_star) (Fin 1) (psiSeq n) ![b] :=
            (realize_generalBallFormula_iff S₂_star P₂_star d₂_star b n
              (hS₂_star.finite_reachBall n b) S₂_star P₂_star d₂_star hd₂_star_iso
              b hb_ne).mpr ⟨PointedPBallIso.refl _ _ _ _ _⟩
          rw [← hsharp₂_str, hn] at hφ_b; exact hφ_b
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
          reindexDecomposedStructure eInf (structCirc R₂)
        have hcirc₁_eq_sharp₂ :
            @Language.ElementarilyEquivalent (decomposedLang (infDegreeNodes R₁))
              A₁ (Language.Ultrapower D A₂)
              (structCirc R₁) (reindexDecomposedStructure eInf (structSharp R₂ D)) :=
          hcirc_eq.trans hcirc₂_eq_sharp₂
        obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp
          ((Language.elementarilyEquivalent_iff.mp hcirc₁_eq_sharp₂ conjSent).mpr hsharp₂_real)
        exact ⟨xs 0, fun φ hφ ↦ (realize_relabel_inr_zero default φ xs).mp
          (BoundedFormula.realize_iInf.mp hxs ⟨φ, hφ⟩)⟩
      obtain ⟨x₁, hx₁_real⟩ :=
        hD₁_inc.exists_realize_of_countable (M := A₁)
          pStar (Set.countable_range psiSeq) hp_fin
      have hx₁_ne_d : ∀ t : infDegreeNodes R₁, x₁ ≠ d₁_star t := by
        intro t heq
        have h0 := hx₁_real (psiSeq 0) ⟨0, rfl⟩
        dsimp only [psiSeq] at h0
        rw [generalBallFormula_def] at h0; dsimp only at h0
        rw [BoundedFormula.realize_exs] at h0
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
          BoundedFormula.realize_not] at h0
        obtain ⟨xs, ⟨⟨⟨_, hneC⟩, _⟩, _⟩⟩ := h0
        have h := hneC (t, ⟨0, Nat.zero_lt_succ _⟩)
        simp only [BoundedFormula.Realize, Term.realize_func] at h
        exact h heq.symm
      obtain ⟨η_b_x₁⟩ := nonempty_pointedPOmegaIso_of_forall_ball
        (hS₂_star.finite_reachBall · b) fun n ↦
          (realize_generalBallFormula_iff S₂_star P₂_star d₂_star b n
            (hS₂_star.finite_reachBall n b) S₁_star P₁_star d₁_star
            (structSharp_hd_iso R₁ D₁) x₁ hx₁_ne_d).mp (by
              convert hx₁_real (psiSeq n) ⟨n, rfl⟩
              exact structSharp_eq_ultrapower_structCirc R₁ D₁)
      by_cases hx₁_diag : ∃ a : A₁, x₁ = Language.Ultrapower.const D₁ a
      · obtain ⟨a, rfl⟩ := hx₁_diag
        have ha_ne_t : ∀ t : infDegreeNodes R₁, a ≠ t.1 := fun t heq ↦
          hx₁_ne_d t (congrArg (Language.Ultrapower.const D₁) heq)
        exact ⟨pure a, fun t heq ↦ ha_ne_t t (Ultrafilter.pure_injective heq),
          ⟨(purePointedPOmegaIsoConst hR₁ D₁ a).trans η_b_x₁.symm⟩⟩
      · push Not at hx₁_diag
        have hcard := lemma_26_ii hR₁ D₁ x₁ hx₁_diag
        have hpos : (0 : Cardinal.{u}) < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
          Cardinal.power_pos _ two_pos
        have hnonempty_set : {S : Set (Ultrafilter A₁) |
            ∃ u : Ultrafilter A₁, (∀ a : A₁, u ≠ pure a) ∧
              Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_star P₁_star d₁_star u x₁) ∧
              reachOmega S₁_ue u = S}.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Cardinal.mk_eq_zero, Cardinal.lift_zero] at hcard
          exact not_lt_of_ge hcard hpos
        obtain ⟨_, u₁, hu₁_nonp, ⟨η_u₁_x₁⟩, _⟩ := hnonempty_set
        exact ⟨u₁, fun t heq ↦ hu₁_nonp t.1 heq, ⟨η_u₁_x₁.trans η_b_x₁.symm⟩⟩
    have hd₁_orig_iso : ∀ (t : infDegreeNodes R₁) (x : A₁), (t.1, x) ∉ S₁ ∧ (x, t.1) ∉ S₁ :=
      fun t x ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩
    have hd₂_orig_iso : ∀ (t : infDegreeNodes R₁) (x : A₂),
        ((eInf t).1, x) ∉ S₂ ∧ (x, (eInf t).1) ∉ S₂ :=
      fun t x ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl (eInf t).2⟩, fun h ↦ h.2 ⟨h.1, Or.inr (eInf t).2⟩⟩
    have hfinite_case : ∀ (a₀ : A₁) (_ : ∀ t : infDegreeNodes R₁, a₀ ≠ t.1)
        (_ : ∀ u₀ : Ultrafilter A₁, (∀ a : A₁, u₀ ≠ pure a) →
          ¬ Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue (pure a₀) u₀)),
        Nonempty ({C₁ : Set (Ultrafilter A₁) |
            ∃ y₁ : Ultrafilter A₁, (∀ t : infDegreeNodes R₁, y₁ ≠ d₁_ue t) ∧
              Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue (pure a₀) y₁) ∧
              reachOmega S₁_ue y₁ = C₁} ≃
           {C₂ : Set (Language.Ultrapower D A₂) |
            ∃ y₂ : Language.Ultrapower D A₂, (∀ t : infDegreeNodes R₁, y₂ ≠ d₂_star t) ∧
              Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₂_star P₂_star d₂_star (pure a₀) y₂) ∧
              reachOmega S₂_star y₂ = C₂}) := by
      intro a₀ ha₀_ne hno_nonp
      let Diag₁ : Set A₁ := {a : A₁ | (∀ t : infDegreeNodes R₁, a ≠ t.1) ∧
        Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue (pure a₀) (pure a))}
      have ha₀_diag : a₀ ∈ Diag₁ := ⟨ha₀_ne, ⟨PointedPOmegaIso.refl _ _ _ _⟩⟩
      let BallSet₁ (N : ℕ) : Set A₁ := {a : A₁ | (∀ t : infDegreeNodes R₁, a ≠ t.1) ∧
        Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₁ P₁ Subtype.val N (pure a₀) a)}
      have hDiag_sub_ball : ∀ N : ℕ, Diag₁ ⊆ BallSet₁ N := by
        rintro N a ⟨ha_ne, ⟨η⟩⟩
        exact ⟨ha_ne, ⟨(η.trans (purePointedPOmegaIsoOrig hR₁ a)).toBallIso N⟩⟩
      have hball_all_diag : ∀ a : A₁, (∀ N : ℕ, a ∈ BallSet₁ N) → a ∈ Diag₁ := by
        intro a hall
        obtain ⟨η⟩ := nonempty_pointedPOmegaIso_of_forall_ball
          (hS₁_ue.finite_reachBall · (pure a₀)) fun N ↦ (hall N).2
        exact ⟨(hall 0).1, ⟨η.trans (purePointedPOmegaIsoOrig hR₁ a).symm⟩⟩
      have hDiag₁_fin : Diag₁.Finite := by
        by_contra hinf
        obtain ⟨u_new, hu_new_nonp, hu_new_mem⟩ :=
          exists_nonprincipal_ultrafilter_of_antitone_infinite
            (fun _ : ℕ ↦ Diag₁) (fun _ _ _ ↦ Set.Subset.rfl) (fun _ ↦ hinf)
        have hball_new : ∀ n : ℕ,
            Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue n (pure a₀) u_new) := by
          intro n
          obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite
            (hS₁_ue.finite_reachBall n u_new)
          have hlos := lemma_local_los_almost_bounded hR₁ u_new n D_n hD_n
          obtain ⟨w, ⟨f_ball, _⟩, hw_diag⟩ := Ultrafilter.nonempty_of_mem
            (Filter.inter_mem hlos (hu_new_mem n))
          obtain ⟨η⟩ := hw_diag.2
          exact ⟨((η.trans (purePointedPOmegaIsoOrig hR₁ w)).toBallIso n).trans f_ball.symm⟩
        obtain ⟨η_all⟩ := nonempty_pointedPOmegaIso_of_forall_ball
          (hS₁_ue.finite_reachBall · (pure a₀)) hball_new
        exact hno_nonp u_new hu_new_nonp ⟨η_all⟩
      have hex_N₀ : ∃ N₀ : ℕ, BallSet₁ N₀ = Diag₁ := by
        by_contra hno_N₀
        push Not at hno_N₀
        let Diff (N : ℕ) : Set A₁ := BallSet₁ N \ Diag₁
        have hDiff_ne : ∀ N : ℕ, (Diff N).Nonempty := by
          intro N; by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          exact hno_N₀ N (Set.Subset.antisymm hempty (hDiag_sub_ball N))
        have hDiff_anti : Antitone Diff := by
          intro m n hmn a ha
          obtain ⟨f⟩ := ha.1.2
          exact ⟨⟨ha.1.1, ⟨f.restrict hmn⟩⟩, ha.2⟩
        have hDiff_inter : (⋂ N : ℕ, Diff N) = ∅ := by
          ext a; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
          exact fun hall ↦ (hall 0).2 (hball_all_diag a fun N ↦ (hall N).1)
        have hDiff_inf : ∀ N : ℕ, (Diff N).Infinite := by
          intro N₀ hfin_diff
          let fam₀ : Set (Set A₁) := Set.range Diff
          have hgen₀ : (Filter.generate fam₀).NeBot := by
            refine Filter.generate_neBot_iff.mpr fun G hG_sub hG_fin ↦ ?_
            have _ : Fintype G := hG_fin.fintype
            let idxOf (S : G) : ℕ := Classical.choose (hG_sub S.2)
            let N_max : ℕ := Finset.univ.sup idxOf
            obtain ⟨z, hz⟩ := hDiff_ne N_max
            refine ⟨z, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
            have hle : idxOf ⟨S, hS⟩ ≤ N_max := Finset.le_sup (Finset.mem_univ _)
            rw [← Classical.choose_spec (hG_sub hS)]
            exact hDiff_anti hle hz
          let _ : (Filter.generate fam₀).NeBot := hgen₀
          let u₀ : Ultrafilter A₁ := Ultrafilter.of (Filter.generate fam₀)
          have hu₀_diff : ∀ N : ℕ, Diff N ∈ u₀ := fun N ↦
            Ultrafilter.of_le (Filter.generate fam₀) (Filter.mem_generate_of_mem ⟨N, rfl⟩)
          obtain ⟨z, hz_mem, hz_pure⟩ := Ultrafilter.eq_pure_of_finite_mem hfin_diff (hu₀_diff N₀)
          have hz_inter : z ∈ ⋂ N : ℕ, Diff N := Set.mem_iInter.mpr fun N ↦ by
            have hmem := hu₀_diff N; rwa [hz_pure, Ultrafilter.mem_pure] at hmem
          rw [hDiff_inter] at hz_inter; exact hz_inter
        obtain ⟨u_new, hu_new_nonp, hu_new_mem⟩ :=
          exists_nonprincipal_ultrafilter_of_antitone_infinite Diff hDiff_anti hDiff_inf
        have hball_new : ∀ n : ℕ,
            Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue n (pure a₀) u_new) := by
          intro n
          obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite
            (hS₁_ue.finite_reachBall n u_new)
          have hlos := lemma_local_los_almost_bounded hR₁ u_new n D_n hD_n
          obtain ⟨w, ⟨f_ball, _⟩, hw_diff⟩ := Ultrafilter.nonempty_of_mem
            (Filter.inter_mem hlos (hu_new_mem n))
          obtain ⟨f_a₀_w⟩ := hw_diff.1.2
          exact ⟨f_a₀_w.trans f_ball.symm⟩
        obtain ⟨η_all⟩ := nonempty_pointedPOmegaIso_of_forall_ball
          (hS₁_ue.finite_reachBall · (pure a₀)) hball_new
        exact hno_nonp u_new hu_new_nonp ⟨η_all⟩
      obtain ⟨N₀, hN₀_eq⟩ := hex_N₀
      have hBallSet₁_eq : ∀ N : ℕ, N₀ ≤ N → BallSet₁ N = Diag₁ := by
        intro N hN
        refine Set.Subset.antisymm (fun a ha ↦ ?_) (hDiag_sub_ball N)
        rw [← hN₀_eq]; obtain ⟨f⟩ := ha.2; exact ⟨ha.1, ⟨f.restrict hN⟩⟩
      let m := Diag₁.ncard
      let e₁ : Fin m ≃ Diag₁ := hDiag₁_fin.equivFin.symm
      let sameComp (i j : Fin m) : Prop := reachOmega S₁ (e₁ i).1 = reachOmega S₁ (e₁ j).1
      have hex_dist : ∀ i j : Fin m, sameComp i j →
          ∃ r : ℕ, ReachIn S₁ r (e₁ i).1 (e₁ j).1 := by
        intro i j hsame
        have hmem : (e₁ j).1 ∈ reachOmega S₁ (e₁ i).1 := by
          rw [hsame]; exact mem_reachOmega_self S₁ _
        exact Set.mem_iUnion.mp hmem
      let distIdx (i j : Fin m) : ℕ :=
        if h : sameComp i j then Classical.choose (hex_dist i j h) else 0
      have hdistIdx_spec : ∀ i j : Fin m, sameComp i j →
          ReachIn S₁ (distIdx i j) (e₁ i).1 (e₁ j).1 := by
        intro i j hsame
        dsimp only [distIdx]; simp only [hsame, ↓reduceDIte]
        exact Classical.choose_spec (hex_dist i j hsame)
      let Ψ (N : ℕ) : (decomposedLang (infDegreeNodes R₁)).Sentence :=
        BoundedFormula.exs
          ((BoundedFormula.iInf fun p : Fin m × Fin m ↦
            if p.1 < p.2 then
              ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
            else ⊤) ⊓
           (BoundedFormula.iInf fun i : Fin m ↦
            BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr i) (ballTypeFormula hR₁ (pure a₀) N)) ⊓
           BoundedFormula.all
            ((BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (Fin.last m))
                (ballTypeFormula hR₁ (pure a₀) N)) ⟹
              (BoundedFormula.iSup fun i : Fin m ↦
                BoundedFormula.equal (Term.var (Sum.inr (Fin.last m)))
                  (Term.var (Sum.inr i.castSucc)))) ⊓
           (BoundedFormula.iInf fun p : Fin m × Fin m ↦
            if sameComp p.1 p.2 then
              BoundedFormula.relabel ![Sum.inr p.1, Sum.inr p.2]
                (BoundedFormula.iSup fun r : Fin (distIdx p.1 p.2 + 1) ↦
                  roadFormula (infDegreeNodes R₁) r.1)
            else
              ∼(BoundedFormula.relabel ![Sum.inr p.1, Sum.inr p.2]
                (BoundedFormula.iSup fun r : Fin (N + 1) ↦
                  roadFormula (infDegreeNodes R₁) r.1))))
      have hΨ_real₁ : ∀ (N : ℕ) (hN : N₀ ≤ N),
          @Sentence.Realize (decomposedLang (infDegreeNodes R₁)) A₁ (structCirc R₁) (Ψ N) := by
        intro N hN
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
        refine BoundedFormula.realize_exs.mpr ⟨fun i ↦ (e₁ i).1,
          BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr ⟨
            BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
          split_ifs with hlt
          · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
            exact fun heq' ↦ ne_of_lt hlt (e₁.injective (Subtype.ext heq'))
          · exact BoundedFormula.realize_top.mpr trivial
        · refine BoundedFormula.realize_iInf.mpr fun i ↦ ?_
          rw [BoundedFormula.realize_relabel]
          have hmem_ball : (e₁ i).1 ∈ BallSet₁ N :=
            (hBallSet₁_eq N hN).symm ▸ (e₁ i).2
          have hreal := (realize_ballTypeFormula_iff hR₁ N S₁ P₁ Subtype.val
            hd₁_orig_iso (pure a₀) (e₁ i).1 hmem_ball.1).mpr hmem_ball.2
          rw [Formula.Realize] at hreal
          refine Eq.mp ?_ hreal
          congr 1
          · funext j; fin_cases j; simp
          · funext j; exact Fin.elim0 j
        · refine BoundedFormula.realize_all.mpr fun z hreal_z ↦ ?_
          rw [BoundedFormula.realize_relabel] at hreal_z
          have hreal_z' : @Formula.Realize (decomposedLang (infDegreeNodes R₁)) A₁
              (structCirc R₁) (Fin 1) (ballTypeFormula hR₁ (pure a₀) N) ![z] := by
            rw [Formula.Realize]
            refine Eq.mp ?_ hreal_z
            congr 1
            · funext j; fin_cases j; simp
            · funext j; exact Fin.elim0 j
          have hz_ne_d :=
            ne_d_of_realize_ballTypeFormula hR₁ S₁ P₁ Subtype.val (pure a₀) N z hreal_z'
          have hz_ball := (realize_ballTypeFormula_iff hR₁ N S₁ P₁ Subtype.val
            hd₁_orig_iso (pure a₀) z hz_ne_d).mp hreal_z'
          have hz_diag : z ∈ Diag₁ := (hBallSet₁_eq N hN) ▸ ⟨hz_ne_d, hz_ball⟩
          refine BoundedFormula.realize_iSup.mpr ⟨e₁.symm ⟨z, hz_diag⟩, ?_⟩
          simp [BoundedFormula.Realize, Equiv.apply_symm_apply]
        · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
          split_ifs with hsame
          · rw [BoundedFormula.realize_relabel]
            have hroad := (realize_ballFormula_iff (IInf := infDegreeNodes R₁) S₁ P₁ Subtype.val
              (distIdx p.1 p.2) (e₁ p.1).1 (e₁ p.2).1).mpr (hdistIdx_spec p.1 p.2 hsame)
            rw [Formula.Realize] at hroad; refine Eq.mp ?_ hroad
            congr 1
            · funext j; fin_cases j <;> simp
            · funext j; exact Fin.elim0 j
          · rw [BoundedFormula.realize_not, BoundedFormula.realize_relabel]
            intro hroad
            have hroad' : @Formula.Realize (decomposedLang (infDegreeNodes R₁)) A₁
                (structCirc R₁) (Fin 2)
                (BoundedFormula.iSup fun r : Fin (N + 1) ↦ roadFormula (infDegreeNodes R₁) r.1)
                ![(e₁ p.1).1, (e₁ p.2).1] := by
              rw [Formula.Realize]; refine Eq.mp ?_ hroad
              congr 1
              · funext j; fin_cases j <;> simp
              · funext j; exact Fin.elim0 j
            have hreach := (realize_ballFormula_iff (IInf := infDegreeNodes R₁) S₁ P₁ Subtype.val
              N (e₁ p.1).1 (e₁ p.2).1).mp hroad'
            exact hsame (reachOmega_eq_of_mem S₁ (Set.mem_iUnion.mpr ⟨N, hreach⟩)).symm
      have hΨ_real₂ : ∀ (N : ℕ) (hN : N₀ ≤ N),
          @Sentence.Realize (decomposedLang (infDegreeNodes R₁)) A₂
            (reindexDecomposedStructure eInf (structCirc R₂)) (Ψ N) := by
        intro N hN
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
          reindexDecomposedStructure eInf (structCirc R₂)
        exact (Language.elementarilyEquivalent_iff.mp hcirc_eq (Ψ N)).mp (hΨ_real₁ N hN)
      have hstr₂_eq : reindexDecomposedStructure eInf (structCirc R₂) =
          mkDecomposedStructure S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1) := by
        refine Structure.ext ?_ ?_
        · funext n fn x; cases n with | zero => rfl | succ _ => exact PEmpty.elim fn
        · funext n r x
          cases n with
          | zero => exact PEmpty.elim r
          | succ l => cases l with | zero => exact PEmpty.elim r | succ k =>
            cases k with | zero => cases r <;> rfl | succ _ => exact PEmpty.elim r
      have hex_wit₂ : ∀ (N : ℕ) (hN : N₀ ≤ N),
          ∃ g₂ : Fin m → A₂, Function.Injective g₂ ∧
            (∀ i : Fin m, (∀ t : infDegreeNodes R₁, g₂ i ≠ (eInf t).1) ∧
              Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₂ P₂ (fun t ↦ (eInf t).1) N
                (pure a₀) (g₂ i))) ∧
            (∀ b : A₂, (∀ t : infDegreeNodes R₁, b ≠ (eInf t).1) →
              Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₂ P₂ (fun t ↦ (eInf t).1) N
                (pure a₀) b) →
              ∃ i : Fin m, b = g₂ i) ∧
            (∀ i j : Fin m,
              (sameComp i j → ReachIn S₂ (distIdx i j) (g₂ i) (g₂ j)) ∧
              (¬ sameComp i j → ¬ ReachIn S₂ N (g₂ i) (g₂ j))) := by
        intro N hN
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
          reindexDecomposedStructure eInf (structCirc R₂)
        obtain ⟨g₂, hg₂⟩ := BoundedFormula.realize_exs.mp (hΨ_real₂ N hN)
        rcases BoundedFormula.realize_inf.mp hg₂ with ⟨hg₂_123, hg₂_road⟩
        rcases BoundedFormula.realize_inf.mp hg₂_123 with ⟨hg₂_12, hg₂_all⟩
        rcases BoundedFormula.realize_inf.mp hg₂_12 with ⟨hg₂_inj, hg₂_ball⟩
        refine ⟨g₂, fun i j hij ↦ ?_, fun i ↦ ?_, fun b hb_ne hb_ball ↦ ?_, fun i j ↦ ?_⟩
        · by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h := BoundedFormula.realize_iInf.mp hg₂_inj (i, j)
            dsimp only at h; rw [ite_eq_left (show i < j from hlt)] at h
            simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
            exact h hij
          · have h := BoundedFormula.realize_iInf.mp hg₂_inj (j, i)
            dsimp only at h; rw [ite_eq_left (show j < i from hgt)] at h
            simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
            exact h hij.symm
        · have h := BoundedFormula.realize_iInf.mp hg₂_ball i
          rw [BoundedFormula.realize_relabel] at h
          have h' : @Formula.Realize (decomposedLang (infDegreeNodes R₁)) A₂
              (mkDecomposedStructure S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1))
              (Fin 1) (ballTypeFormula hR₁ (pure a₀) N) ![g₂ i] := by
            rw [← hstr₂_eq, Formula.Realize]; refine Eq.mp ?_ h
            congr 1
            · funext j; fin_cases j; simp
            · funext j; exact Fin.elim0 j
          have hne_d := ne_d_of_realize_ballTypeFormula hR₁ S₂ P₂
            (fun t : infDegreeNodes R₁ ↦ (eInf t).1) (pure a₀) N (g₂ i) h'
          exact ⟨hne_d, (realize_ballTypeFormula_iff hR₁ N S₂ P₂
            (fun t : infDegreeNodes R₁ ↦ (eInf t).1) hd₂_orig_iso (pure a₀) (g₂ i) hne_d).mp h'⟩
        · have hreal := (realize_ballTypeFormula_iff hR₁ N S₂ P₂
            (fun t : infDegreeNodes R₁ ↦ (eInf t).1) hd₂_orig_iso (pure a₀) b hb_ne).mpr hb_ball
          rw [← hstr₂_eq, Formula.Realize] at hreal
          have hprem : BoundedFormula.Realize
              (BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (Fin.last m))
                (ballTypeFormula hR₁ (pure a₀) N)) (default : Empty → A₂) (Fin.snoc g₂ b) := by
            rw [BoundedFormula.realize_relabel]; refine Eq.mp ?_ hreal
            congr 1
            · funext j; fin_cases j; simp [Fin.snoc_last]
            · funext j; exact Fin.elim0 j
          obtain ⟨i, hi⟩ :=
            BoundedFormula.realize_iSup.mp (BoundedFormula.realize_all.mp hg₂_all b hprem)
          simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
            Fin.snoc_last, Fin.snoc_castSucc] at hi
          exact ⟨i, hi⟩
        · have h := BoundedFormula.realize_iInf.mp hg₂_road (i, j)
          refine ⟨fun hsame ↦ ?_, fun hdiff hreach ↦ ?_⟩
          · dsimp only at h
            rw [ite_eq_left hsame, BoundedFormula.realize_relabel] at h
            have h' : @Formula.Realize (decomposedLang (infDegreeNodes R₁)) A₂
                (mkDecomposedStructure S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1))
                (Fin 2) (BoundedFormula.iSup fun r : Fin (distIdx i j + 1) ↦
                  roadFormula (infDegreeNodes R₁) r.1) ![g₂ i, g₂ j] := by
              rw [← hstr₂_eq, Formula.Realize]
              refine Eq.mp ?_ h
              congr 1
              · funext k; fin_cases k <;> simp
              · funext k; exact Fin.elim0 k
            exact (realize_ballFormula_iff S₂ P₂
              (fun t : infDegreeNodes R₁ ↦ (eInf t).1) (distIdx i j) (g₂ i) (g₂ j)).mp h'
          · dsimp only at h
            rw [ite_eq_right hdiff, BoundedFormula.realize_not,
              BoundedFormula.realize_relabel] at h
            apply h
            have h' := (realize_ballFormula_iff S₂ P₂
              (fun t : infDegreeNodes R₁ ↦ (eInf t).1) N (g₂ i) (g₂ j)).mpr hreach
            rw [← hstr₂_eq, Formula.Realize] at h'
            refine Eq.mp ?_ h'
            congr 1
            · funext k; fin_cases k <;> simp
            · funext k; exact Fin.elim0 k
      let constToOrig₂ : ∀ b : A₂,
          PointedPOmegaIso S₂_star P₂_star d₂_star S₂ P₂
            (fun t : infDegreeNodes R₁ ↦ (eInf t).1) (Language.Ultrapower.const D b) b :=
        fun b ↦
          let iso := (purePointedPOmegaIsoConst hR₂ D b).symm.trans (purePointedPOmegaIsoOrig hR₂ b)
          { toOmegaIso := iso.toOmegaIso
            map_left_rel_iff' := fun x t ↦ iso.map_left_rel_iff' x (eInf t)
            map_right_rel_iff' := fun t x ↦ iso.map_right_rel_iff' (eInf t) x }
      obtain ⟨g₂₀, hg₂₀_inj, hg₂₀_ball, hg₂₀_all, hg₂₀_road⟩ := hex_wit₂ N₀ le_rfl
      let Diag₂ : Set A₂ := {b : A₂ | (∀ t : infDegreeNodes R₁, b ≠ (eInf t).1) ∧
        Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₂_star P₂_star d₂_star (pure a₀)
          (Language.Ultrapower.const D b))}
      have hDiag₂_eq_range : Diag₂ = Set.range g₂₀ := by
        ext b
        refine ⟨fun hb ↦ ?_, ?_⟩
        · obtain ⟨η⟩ := hb.2
          let η' := η.trans (constToOrig₂ b)
          obtain ⟨i, hi⟩ := hg₂₀_all b hb.1 ⟨η'.toBallIso N₀⟩
          exact ⟨i, hi.symm⟩
        · rintro ⟨i, rfl⟩
          refine ⟨(hg₂₀_ball i).1, ?_⟩
          have hall_N : ∀ N : ℕ,
              Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₂ P₂
                (fun t : infDegreeNodes R₁ ↦ (eInf t).1) N (pure a₀) (g₂₀ i)) := by
            intro N
            let M := max N₀ N
            obtain ⟨g₂M, hg₂M_inj, hg₂M_ball, _, _⟩ := hex_wit₂ M (le_max_left N₀ N)
            have hsub_range : Set.range g₂M ⊆ Set.range g₂₀ := by
              rintro _ ⟨j, rfl⟩
              obtain ⟨f⟩ := (hg₂M_ball j).2
              obtain ⟨k, hk⟩ := hg₂₀_all (g₂M j) (hg₂M_ball j).1 ⟨f.restrict (le_max_left N₀ N)⟩
              exact ⟨k, hk.symm⟩
            have hcard_eq : (Set.range g₂M).ncard = (Set.range g₂₀).ncard := by
              rw [Set.ncard_range_of_injective hg₂M_inj, Set.ncard_range_of_injective hg₂₀_inj]
            have hrange_eq : Set.range g₂M = Set.range g₂₀ :=
              Set.eq_of_subset_of_ncard_le hsub_range (le_of_eq hcard_eq.symm)
                (Set.finite_range g₂₀)
            obtain ⟨j, hj⟩ : g₂₀ i ∈ Set.range g₂M := hrange_eq ▸ ⟨i, rfl⟩
            obtain ⟨f⟩ := (hg₂M_ball j).2
            rw [← hj]
            exact ⟨f.restrict (le_max_right N₀ N)⟩
          obtain ⟨η⟩ := nonempty_pointedPOmegaIso_of_forall_ball
            (hS₁_ue.finite_reachBall · (pure a₀)) hall_N
          exact ⟨η.trans (constToOrig₂ (g₂₀ i)).symm⟩
      have reachIn_pure : ∀ {r : ℕ} {a b : A₁},
          ReachIn S₁ r a b → ReachIn S₁_ue r (pure a) (pure b) := by
        intro r
        induction r with
        | zero => intro a b h; exact congrArg pure h
        | succ r ih =>
          intro a b h
          rcases h with h' | ⟨w, hw, hwb⟩
          · exact reachIn_mono (Nat.le_succ r) (ih h')
          · refine Or.inr ⟨pure w, ih hw, ?_⟩
            rcases hwb with h1 | h2
            · exact Or.inl (SetRel.pure_mem_ultrafilterExtension_iff.mpr h1)
            · exact Or.inr (SetRel.pure_mem_ultrafilterExtension_iff.mpr h2)
      have reachIn_const : ∀ {r : ℕ} {a b : A₂},
          ReachIn S₂ r a b →
            ReachIn S₂_star r (Language.Ultrapower.const D a) (Language.Ultrapower.const D b) := by
        intro r
        induction r with
        | zero => intro a b h; exact congrArg (Language.Ultrapower.const D) h
        | succ r ih =>
          intro a b h
          rcases h with h' | ⟨w, hw, hwb⟩
          · exact reachIn_mono (Nat.le_succ r) (ih h')
          · refine Or.inr ⟨Language.Ultrapower.const D w, ih hw, ?_⟩
            rcases hwb with h1 | h2
            · exact Or.inl ((const_mem_ultrapowerRel_iff S₂ D w b).mpr h1)
            · exact Or.inr ((const_mem_ultrapowerRel_iff S₂ D b w).mpr h2)
      let sameCompSetoid : Setoid (Fin m) :=
        { r := sameComp
          iseqv :=
            { refl := fun _ ↦ rfl
              symm := fun h ↦ h.symm
              trans := fun h₁ h₂ ↦ h₁.trans h₂ } }
      let Q := Quotient sameCompSetoid
      let Comp₁ := {C₁ : Set (Ultrafilter A₁) |
        ∃ y₁ : Ultrafilter A₁, (∀ t : infDegreeNodes R₁, y₁ ≠ d₁_ue t) ∧
          Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue (pure a₀) y₁) ∧
          reachOmega S₁_ue y₁ = C₁}
      let Comp₂ := {C₂ : Set (Language.Ultrapower D A₂) |
        ∃ y₂ : Language.Ultrapower D A₂, (∀ t : infDegreeNodes R₁, y₂ ≠ d₂_star t) ∧
          Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₂_star P₂_star d₂_star (pure a₀) y₂) ∧
          reachOmega S₂_star y₂ = C₂}
      let φ₁ : Q → Comp₁ := Quotient.lift
        (fun i : Fin m ↦ ⟨reachOmega S₁_ue (pure (e₁ i).1), pure (e₁ i).1,
          fun t heq ↦ (e₁ i).2.1 t (Ultrafilter.pure_injective heq), (e₁ i).2.2, rfl⟩)
        (fun i j (hsame : reachOmega S₁ (e₁ i).1 = reachOmega S₁ (e₁ j).1) ↦ by
          apply Subtype.ext
          change reachOmega S₁_ue (pure (e₁ i).1) = reachOmega S₁_ue (pure (e₁ j).1)
          have hmem : (e₁ j).1 ∈ reachOmega S₁ (e₁ i).1 := by
            rw [hsame]; exact mem_reachOmega_self S₁ _
          obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
          exact (reachOmega_eq_of_mem S₁_ue (Set.mem_iUnion.mpr ⟨r, reachIn_pure hr⟩)).symm)
      have hφ₁_bij : Function.Bijective φ₁ := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨C₁, y₁, hy₁_ne, ⟨η⟩, hC₁⟩ ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn' with | h i =>
          induction q₂ using Quotient.inductionOn' with | h j =>
          have hcomp : reachOmega S₁_ue (pure (e₁ i).1) = reachOmega S₁_ue (pure (e₁ j).1) :=
            congrArg Subtype.val h
          have hmem : pure (e₁ j).1 ∈ reachOmega S₁_ue (pure (e₁ i).1) := by
            rw [hcomp]; exact mem_reachOmega_self S₁_ue _
          obtain ⟨b, hb_eq, hb_mem⟩ := pure_reachOmega_unpack hS₁ hmem
          have hbj : b = (e₁ j).1 := Ultrafilter.pure_injective hb_eq.symm
          exact Quotient.sound' (reachOmega_eq_of_mem S₁ (hbj ▸ hb_mem)).symm
        · have hex_a : ∃ a : A₁, y₁ = pure a := by
            by_contra hall
            push Not at hall
            exact hno_nonp y₁ hall ⟨η⟩
          obtain ⟨a, rfl⟩ := hex_a
          have ha_diag : a ∈ Diag₁ :=
            ⟨fun t heq ↦ hy₁_ne t (congrArg pure heq), ⟨η⟩⟩
          refine ⟨⟦e₁.symm ⟨a, ha_diag⟩⟧, Subtype.ext ?_⟩
          change reachOmega S₁_ue (pure (e₁ (e₁.symm ⟨a, ha_diag⟩)).1) = C₁
          rw [Equiv.apply_symm_apply]
          exact hC₁
      let φ₂ : Q → Comp₂ := Quotient.lift
        (fun i : Fin m ↦ ⟨reachOmega S₂_star (Language.Ultrapower.const D (g₂₀ i)),
          Language.Ultrapower.const D (g₂₀ i),
          fun t heq ↦ (hg₂₀_ball i).1 t (Language.Ultrapower.const_injective D heq),
          (hDiag₂_eq_range ▸ ⟨i, rfl⟩ : g₂₀ i ∈ Diag₂).2, rfl⟩)
        (fun i j (hsame : sameComp i j) ↦ by
          apply Subtype.ext
          change reachOmega S₂_star (Language.Ultrapower.const D (g₂₀ i)) =
            reachOmega S₂_star (Language.Ultrapower.const D (g₂₀ j))
          have hr := reachIn_const ((hg₂₀_road i j).1 hsame)
          exact (reachOmega_eq_of_mem S₂_star
            (Set.mem_iUnion.mpr ⟨distIdx i j, hr⟩)).symm)
      have hφ₂_surj : Function.Surjective φ₂ := by
        rintro ⟨C₂, y₂, hy₂_ne, ⟨η₂⟩, hC₂⟩
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D A₂) :=
          reindexDecomposedStructure eInf (structSharp R₂ D)
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
          reindexDecomposedStructure eInf (structCirc R₂)
        have hreal_y₂ : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
            (Language.Ultrapower D A₂) (mkDecomposedStructure S₂_star P₂_star d₂_star)
            (Fin 1) (ballTypeFormula hR₁ (pure a₀) N₀) ![y₂] :=
          (realize_ballType_iff_nonempty_pointedPOmegaIso hR₁ S₂_star P₂_star d₂_star
            hd₂_star_iso (pure a₀) y₂ hy₂_ne).mpr ⟨η₂⟩ _ ⟨N₀, rfl⟩
        rw [← hsharp₂_str] at hreal_y₂
        let f_rep : I → A₂ := Quotient.out y₂
        have hy₂_rep : (f_rep : Language.Ultrapower D A₂) = y₂ := Quotient.out_eq y₂
        let φ_N₀ : (decomposedLang (infDegreeNodes R₂)).Formula (Fin 1) :=
          mapDecomposedFormula eInf (ballTypeFormula hR₁ (pure a₀) N₀)
        have hreal_y₂_2 : @Formula.Realize (decomposedLang (infDegreeNodes R₂))
            (Language.Ultrapower D A₂) (structSharp R₂ D) (Fin 1) φ_N₀
            ![(f_rep : Language.Ultrapower D A₂)] := by
          rw [hy₂_rep]
          exact (realize_mapDecomposedBoundedFormula_iff eInf (structSharp R₂ D)
            (ballTypeFormula hR₁ (pure a₀) N₀) ![y₂] default).mpr hreal_y₂
        let _ : (decomposedLang (infDegreeNodes R₂)).Structure A₂ := structCirc R₂
        have hu1 : @Formula.Realize (decomposedLang (infDegreeNodes R₂))
            (Language.Ultrapower D A₂) inferInstance (Fin 1) φ_N₀
            ![(f_rep : Language.Ultrapower D A₂)] ↔
          @Formula.Realize (decomposedLang (infDegreeNodes R₂))
            (Language.Ultrapower D A₂) (structSharp R₂ D) (Fin 1) φ_N₀
            ![(f_rep : Language.Ultrapower D A₂)] := by
          rw [← structSharp_eq_ultrapower_structCirc R₂ D]
        have hlos_set : ∀ᶠ idx : I in D,
            @Formula.Realize (decomposedLang (infDegreeNodes R₂)) A₂ (structCirc R₂)
              (Fin 1) φ_N₀ ![f_rep idx] := by
          have harg_eq : (fun _ : Fin 1 ↦ (f_rep : Language.Ultrapower D A₂)) =
              ![(f_rep : Language.Ultrapower D A₂)] := by ext k; fin_cases k; rfl
          have hlos := (Ultraproduct.realize_formula_cast φ_N₀ (fun _ : Fin 1 ↦ f_rep)).mp
            (harg_eq ▸ hu1.mpr hreal_y₂_2)
          refine Filter.mem_of_superset hlos fun idx hidx ↦ ?_
          have harg0 : (fun _ : Fin 1 ↦ f_rep idx) = ![f_rep idx] := by ext k; fin_cases k; rfl
          change φ_N₀.Realize ![f_rep idx]; rw [← harg0]; exact hidx
        have hmem_range : {idx : I | f_rep idx ∈ Set.range g₂₀} ∈ D := by
          refine Filter.mem_of_superset hlos_set fun idx hidx ↦ ?_
          have hidx1 : @Formula.Realize (decomposedLang (infDegreeNodes R₁)) A₂
              (mkDecomposedStructure S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1))
              (Fin 1) (ballTypeFormula hR₁ (pure a₀) N₀) ![f_rep idx] := by
            rw [← hstr₂_eq]
            exact (realize_mapDecomposedBoundedFormula_iff eInf (structCirc R₂)
              (ballTypeFormula hR₁ (pure a₀) N₀) ![f_rep idx] default).mp hidx
          have hf_ne_d := ne_d_of_realize_ballTypeFormula hR₁ S₂ P₂
            (fun t : infDegreeNodes R₁ ↦ (eInf t).1) (pure a₀) N₀ (f_rep idx) hidx1
          obtain ⟨k, hk⟩ := hg₂₀_all (f_rep idx) hf_ne_d
            ((realize_ballTypeFormula_iff hR₁ N₀ S₂ P₂
              (fun t : infDegreeNodes R₁ ↦ (eInf t).1) hd₂_orig_iso
              (pure a₀) (f_rep idx) hf_ne_d).mp hidx1)
          exact ⟨k, hk.symm⟩
        obtain ⟨b_val, ⟨k, rfl⟩, hb_eq⟩ :=
          eq_const_of_finite_mem_ultrapower (Set.finite_range g₂₀) hmem_range
        refine ⟨⟦k⟧, Subtype.ext ?_⟩
        change reachOmega S₂_star (Language.Ultrapower.const D (g₂₀ k)) = C₂
        rw [← hb_eq, hy₂_rep]
        exact hC₂
      -- Show `φ₂` is injective by counting `S₂`-components intersecting `Diag₂`
      let Comp₂_orig := {C : Set A₂ | ∃ b ∈ Diag₂, reachOmega S₂ b = C}
      have hComp₂_orig_fin : Comp₂_orig.Finite := by
        refine ((Set.finite_range g₂₀).image (reachOmega S₂)).subset ?_
        rintro C ⟨b, hb, rfl⟩
        rw [hDiag₂_eq_range] at hb
        obtain ⟨i, rfl⟩ := hb
        exact ⟨g₂₀ i, ⟨i, rfl⟩, rfl⟩
      have hComp₂_fin : Comp₂.Finite := by
        refine ((Set.finite_range φ₂).image Subtype.val).subset fun C hC ↦ ?_
        obtain ⟨q, hq⟩ := hφ₂_surj ⟨C, hC⟩
        exact ⟨φ₂ q, ⟨q, rfl⟩, congrArg Subtype.val hq⟩
      let _ : Fintype Comp₂_orig := hComp₂_orig_fin.fintype
      let _ : Fintype Comp₂ := hComp₂_fin.fintype
      let _ : Fintype Q := Quotient.fintype sameCompSetoid
      have hex_dist₂ : ∀ p : Fin m × Fin m,
          reachOmega S₂ (g₂₀ p.1) = reachOmega S₂ (g₂₀ p.2) →
          ∃ r : ℕ, ReachIn S₂ r (g₂₀ p.1) (g₂₀ p.2) := by
        intro p hsame
        have hmem : g₂₀ p.2 ∈ reachOmega S₂ (g₂₀ p.1) := by
          rw [hsame]; exact mem_reachOmega_self S₂ _
        exact Set.mem_iUnion.mp hmem
      let R_max : ℕ := Finset.univ.sup fun p : Fin m × Fin m ↦
        if h : reachOmega S₂ (g₂₀ p.1) = reachOmega S₂ (g₂₀ p.2) then
          Classical.choose (hex_dist₂ p h)
        else 0
      let M := max N₀ R_max
      obtain ⟨g₂M, hg₂M_inj, hg₂M_ball, _, hg₂M_road⟩ := hex_wit₂ M (le_max_left N₀ R_max)
      have hsub_rangeM : Set.range g₂M ⊆ Set.range g₂₀ := by
        rintro _ ⟨j, rfl⟩
        obtain ⟨f⟩ := (hg₂M_ball j).2
        obtain ⟨k, hk⟩ := hg₂₀_all (g₂M j) (hg₂M_ball j).1 ⟨f.restrict (le_max_left N₀ R_max)⟩
        exact ⟨k, hk.symm⟩
      have hrangeM_eq : Set.range g₂M = Set.range g₂₀ :=
        Set.eq_of_subset_of_ncard_le hsub_rangeM
          (by rw [Set.ncard_range_of_injective hg₂M_inj, Set.ncard_range_of_injective hg₂₀_inj])
          (Set.finite_range g₂₀)
      let ψM : Q → Comp₂_orig := Quotient.lift
        (fun i : Fin m ↦ ⟨reachOmega S₂ (g₂M i), g₂M i,
          hDiag₂_eq_range ▸ hrangeM_eq ▸ ⟨i, rfl⟩, rfl⟩)
        (fun i j (hsame : sameComp i j) ↦ by
          apply Subtype.ext
          change reachOmega S₂ (g₂M i) = reachOmega S₂ (g₂M j)
          exact (reachOmega_eq_of_mem S₂
            (Set.mem_iUnion.mpr ⟨distIdx i j, (hg₂M_road i j).1 hsame⟩)).symm)
      have hψM_inj : Function.Injective ψM := by
        intro q₁ q₂ h
        induction q₁ using Quotient.inductionOn' with | h i =>
        induction q₂ using Quotient.inductionOn' with | h j =>
        apply Quotient.sound'
        by_contra hdiff
        have hcomp : reachOmega S₂ (g₂M i) = reachOmega S₂ (g₂M j) := congrArg Subtype.val h
        obtain ⟨i₀, hi₀⟩ : g₂M i ∈ Set.range g₂₀ := hrangeM_eq ▸ ⟨i, rfl⟩
        obtain ⟨j₀, hj₀⟩ : g₂M j ∈ Set.range g₂₀ := hrangeM_eq ▸ ⟨j, rfl⟩
        have hcomp₀ : reachOmega S₂ (g₂₀ i₀) = reachOmega S₂ (g₂₀ j₀) := by
          rw [hi₀, hj₀]; exact hcomp
        have hr_le : Classical.choose (hex_dist₂ (i₀, j₀) hcomp₀) ≤ R_max := by
          have hle := Finset.le_sup (f := fun p : Fin m × Fin m ↦
            if h : reachOmega S₂ (g₂₀ p.1) = reachOmega S₂ (g₂₀ p.2) then
              Classical.choose (hex_dist₂ p h)
            else 0) (Finset.mem_univ (i₀, j₀))
          simp only [hcomp₀, ↓reduceDIte] at hle
          exact hle
        have hreach_M : ReachIn S₂ M (g₂M i) (g₂M j) := by
          rw [← hi₀, ← hj₀]
          exact reachIn_mono (le_trans hr_le (le_max_right N₀ R_max))
            (Classical.choose_spec (hex_dist₂ (i₀, j₀) hcomp₀))
        exact (hg₂M_road i j).2 hdiff hreach_M
      let ψ₀ : Q → Comp₂_orig := Quotient.lift
        (fun i : Fin m ↦ ⟨reachOmega S₂ (g₂₀ i), g₂₀ i,
          hDiag₂_eq_range ▸ ⟨i, rfl⟩, rfl⟩)
        (fun i j (hsame : sameComp i j) ↦ by
          apply Subtype.ext
          change reachOmega S₂ (g₂₀ i) = reachOmega S₂ (g₂₀ j)
          exact (reachOmega_eq_of_mem S₂
            (Set.mem_iUnion.mpr ⟨distIdx i j, (hg₂₀_road i j).1 hsame⟩)).symm)
      have hψ₀_surj : Function.Surjective ψ₀ := by
        rintro ⟨C, b, hb, rfl⟩
        rw [hDiag₂_eq_range] at hb
        obtain ⟨i, rfl⟩ := hb
        exact ⟨⟦i⟧, rfl⟩
      have hψ₀_bij : Function.Bijective ψ₀ :=
        (Fintype.bijective_iff_surjective_and_card ψ₀).mpr
          ⟨hψ₀_surj, le_antisymm (Fintype.card_le_of_injective ψM hψM_inj)
            (Fintype.card_le_of_surjective ψ₀ hψ₀_surj)⟩
      have hφ₂_inj : Function.Injective φ₂ := by
        intro q₁ q₂ h
        induction q₁ using Quotient.inductionOn' with | h i =>
        induction q₂ using Quotient.inductionOn' with | h j =>
        have hcomp : reachOmega S₂_star (Language.Ultrapower.const D (g₂₀ i)) =
            reachOmega S₂_star (Language.Ultrapower.const D (g₂₀ j)) :=
          congrArg Subtype.val h
        have hmem : Language.Ultrapower.const D (g₂₀ j) ∈
            reachOmega S₂_star (Language.Ultrapower.const D (g₂₀ i)) := by
          rw [hcomp]; exact mem_reachOmega_self S₂_star _
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D A₂) :=
          reindexDecomposedStructure eInf (structSharp R₂ D)
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
          reindexDecomposedStructure eInf (structCirc R₂)
        let roadF : (decomposedLang (infDegreeNodes R₁)).Formula (Fin 2) :=
          BoundedFormula.iSup fun s : Fin (r + 1) ↦ roadFormula (infDegreeNodes R₁) s.1
        have hreal_star : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
            (Language.Ultrapower D A₂) (mkDecomposedStructure S₂_star P₂_star d₂_star)
            (Fin 2) roadF
            ![Language.Ultrapower.const D (g₂₀ i), Language.Ultrapower.const D (g₂₀ j)] :=
          (realize_ballFormula_iff S₂_star P₂_star d₂_star r
            (Language.Ultrapower.const D (g₂₀ i)) (Language.Ultrapower.const D (g₂₀ j))).mpr hr
        rw [← hsharp₂_str] at hreal_star
        let roadF₂ : (decomposedLang (infDegreeNodes R₂)).Formula (Fin 2) :=
          mapDecomposedFormula eInf roadF
        have hreal_star2 : @Formula.Realize (decomposedLang (infDegreeNodes R₂))
            (Language.Ultrapower D A₂) (structSharp R₂ D) (Fin 2) roadF₂
            ![Language.Ultrapower.const D (g₂₀ i), Language.Ultrapower.const D (g₂₀ j)] :=
          (realize_mapDecomposedBoundedFormula_iff eInf (structSharp R₂ D) roadF
            ![Language.Ultrapower.const D (g₂₀ i), Language.Ultrapower.const D (g₂₀ j)]
            default).mpr hreal_star
        let _ : (decomposedLang (infDegreeNodes R₂)).Structure A₂ := structCirc R₂
        have hu2 : @Formula.Realize (decomposedLang (infDegreeNodes R₂))
            (Language.Ultrapower D A₂) inferInstance (Fin 2) roadF₂
            (Language.Ultrapower.const D ∘ ![g₂₀ i, g₂₀ j]) ↔
          @Formula.Realize (decomposedLang (infDegreeNodes R₂))
            (Language.Ultrapower D A₂) (structSharp R₂ D) (Fin 2) roadF₂
            (Language.Ultrapower.const D ∘ ![g₂₀ i, g₂₀ j]) := by
          rw [← structSharp_eq_ultrapower_structCirc R₂ D]
        have hreal_orig2 : @Formula.Realize (decomposedLang (infDegreeNodes R₂))
            A₂ (structCirc R₂) (Fin 2) roadF₂ ![g₂₀ i, g₂₀ j] :=
          (Language.Ultrapower.formula_realize_const D roadF₂ ![g₂₀ i, g₂₀ j]).mp
            (hu2.mpr (by convert hreal_star2 using 1; ext k; fin_cases k <;> rfl))
        have hreal_orig1 : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
            A₂ (mkDecomposedStructure S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1))
            (Fin 2) roadF ![g₂₀ i, g₂₀ j] := by
          rw [← hstr₂_eq]
          exact (realize_mapDecomposedBoundedFormula_iff eInf (structCirc R₂) roadF
            ![g₂₀ i, g₂₀ j] default).mp hreal_orig2
        have hr_orig : ReachIn S₂ r (g₂₀ i) (g₂₀ j) :=
          (realize_ballFormula_iff S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1)
            r (g₂₀ i) (g₂₀ j)).mp hreal_orig1
        exact hψ₀_bij.1 (Subtype.ext
          (reachOmega_eq_of_mem S₂ (Set.mem_iUnion.mpr ⟨r, hr_orig⟩)).symm)
      exact ⟨(Equiv.ofBijective φ₁ hφ₁_bij).symm.trans (Equiv.ofBijective φ₂ ⟨hφ₂_inj, hφ₂_surj⟩)⟩
    have hstr₂_eq : reindexDecomposedStructure eInf (structCirc R₂) =
        mkDecomposedStructure S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1) := by
      refine Structure.ext ?_ ?_
      · funext n fn x
        cases n with | zero => rfl | succ _ => exact PEmpty.elim fn
      · funext n r x
        cases n with
        | zero => exact PEmpty.elim r
        | succ l =>
          cases l with
          | zero => exact PEmpty.elim r
          | succ k => cases k with | zero => cases r <;> rfl | succ _ => exact PEmpty.elim r
    -- Direction 1: Λ(R₁.ultrafilterExtension) ⊆ Λ(ultrapowerRel R₂ D)
    have hdir₁ : ModalFormula.frameLogic K R₁.ultrafilterExtension ⊆
        ModalFormula.frameLogic K (ultrapowerRel R₂ D) := by
      rw [hR₁_ue_eq, hR₂_star_eq]
      refine frameLogic_subset_of_pOmegaSystem hS₁_ue hS₂_star hd₁_ue_inj hd₂_star_inj
        hd₁_ue_iso hd₂_star_iso hP₁_ue_end hP₂_star_end hP_const_iff
        hex_star_of_ue hex_ue_of_star (fun u hu_ne ↦ ?_) K
      by_cases hnonp : ∃ u₀ : Ultrafilter A₁, (∀ a : A₁, u₀ ≠ pure a) ∧
          Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue u u₀)
      · left
        obtain ⟨u₀, hu₀_nonp, ⟨η_u_u₀⟩⟩ := hnonp
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Ultrafilter A₁) := structFlat R₁
        let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D₁ A₁) :=
          structSharp R₁ D₁
        have hf₁_nondiag : ∀ a : A₁, f₁_elem u₀ ≠ Language.Ultrapower.const D₁ a := by
          intro a heq
          exact hu₀_nonp a (f₁_elem.injective (heq.trans (hf₁_pure a).symm))
        have hcount := lemma_26_ii hR₁ D₁ (f₁_elem u₀) hf₁_nondiag
        rw [Cardinal.lift_id] at hcount
        obtain ⟨η_u₀_f⟩ := hf₁_iso u₀
        have hsub : {S : Set (Ultrafilter A₁) |
            ∃ y₁ : Ultrafilter A₁, (∀ a : A₁, y₁ ≠ pure a) ∧
              Nonempty
                (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_star P₁_star d₁_star y₁ (f₁_elem u₀)) ∧
              reachOmega S₁_ue y₁ = S} ⊆
            {C₁ : Set (Ultrafilter A₁) |
              ∃ y₁ : Ultrafilter A₁, (∀ t : infDegreeNodes R₁, y₁ ≠ d₁_ue t) ∧
                Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue u y₁) ∧
                reachOmega S₁_ue y₁ = C₁} := by
          rintro C₁ ⟨y₁, hy₁_nonp, ⟨η_y_f⟩, rfl⟩
          exact ⟨y₁, fun t heq ↦ hy₁_nonp t.1 heq,
            ⟨η_u_u₀.trans (η_u₀_f.trans η_y_f.symm)⟩, rfl⟩
        exact (le_of_lt (Cardinal.cantor _)).trans
          (hcount.trans (Cardinal.mk_le_mk_of_subset hsub))
      · right
        push Not at hnonp
        have hex_a₀ : ∃ a₀ : A₁, u = pure a₀ := by
          by_contra hall
          push Not at hall
          exact (hnonp u hall).false (PointedPOmegaIso.refl S₁_ue P₁_ue d₁_ue u)
        obtain ⟨a₀, rfl⟩ := hex_a₀
        exact hfinite_case a₀ (fun t heq ↦ hu_ne t (congrArg pure heq))
          fun u₀ hu₀_nonp ⟨η⟩ ↦ (hnonp u₀ hu₀_nonp).false η
    -- Direction 2: Λ(ultrapowerRel R₂ D) ⊆ Λ(R₁.ultrafilterExtension)
    have hdir₂ : ModalFormula.frameLogic K (ultrapowerRel R₂ D) ⊆
        ModalFormula.frameLogic K R₁.ultrafilterExtension := by
      rw [hR₁_ue_eq, hR₂_star_eq]
      refine frameLogic_subset_of_pOmegaSystem hS₂_star hS₁_ue hd₂_star_inj hd₁_ue_inj
        hd₂_star_iso hd₁_ue_iso hP₂_star_end hP₁_ue_end
        (fun t₁ t₂ ↦ (hP_const_iff t₁ t₂).symm)
        (fun b hb_ne ↦ by
          obtain ⟨u, hu_ne, ⟨η⟩⟩ := hex_ue_of_star b hb_ne
          exact ⟨u, hu_ne, ⟨η.symm⟩⟩)
        (fun u hu_ne ↦ by
          obtain ⟨b, hb_ne, ⟨η⟩⟩ := hex_star_of_ue u hu_ne
          exact ⟨b, hb_ne, ⟨η.symm⟩⟩)
        (fun b hb_ne ↦ ?_) K
      by_cases hnondiag : ∃ b₀ : Language.Ultrapower D A₂,
          (∀ a : A₂, b₀ ≠ Language.Ultrapower.const D a) ∧
          Nonempty (PointedPOmegaIso S₂_star P₂_star d₂_star S₂_star P₂_star d₂_star b b₀)
      · left
        obtain ⟨b₀, hb₀_nondiag, ⟨η_b_b₀⟩⟩ := hnondiag
        have hD_reg0 : IsRegularUltrafilter D (ℵ₀ : Cardinal.{u}) := by
          obtain ⟨I', hI'_anti, hI'_mem, hI'_inter⟩ := hD_inc
          obtain ⟨e0⟩ := Cardinal.eq.mp
            (by simp : #((ℵ₀ : Cardinal.{u}).out) = #(ULift.{u} ℕ))
          have hanti_le : ∀ a b : ℕ, a ≤ b → I' b ⊆ I' a := by
            intro a b hab
            induction hab with
            | refl => exact Set.Subset.rfl
            | @step k _ ih => exact (hI'_anti k).trans ih
          refine ⟨fun α ↦ I' (e0 α).down, fun α ↦ hI'_mem (e0 α).down, fun i ↦ ?_⟩
          by_cases hi0 : i ∈ I' 0
          · have hex : ∃ n : ℕ, i ∉ I' n := by
              by_contra hall
              push Not at hall
              have hi : i ∈ ⋂ n : ℕ, I' n := Set.mem_iInter.mpr hall
              rw [hI'_inter] at hi
              exact hi
            obtain ⟨N, hN⟩ := hex
            have hfin_N : {n : ℕ | i ∈ I' n}.Finite :=
              (Set.finite_lt_nat N).subset fun n (hn : i ∈ I' n) ↦ by
                by_contra hge
                exact hN (hanti_le N n (Nat.not_lt.mp hge) hn)
            have hinj0 : Function.Injective (fun α : (ℵ₀ : Cardinal.{u}).out ↦ (e0 α).down) :=
              fun α₁ α₂ h ↦ e0.injective (ULift.ext h)
            exact hfin_N.preimage hinj0.injOn
          · have hemp : {α : (ℵ₀ : Cardinal.{u}).out | i ∈ I' (e0 α).down} = ∅ := by
              ext α
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              exact fun hα ↦ hi0 (hanti_le 0 (e0 α).down (Nat.zero_le _) hα)
            rw [hemp]
            exact Set.finite_empty
        have hcount := lemma_26_iii hR₂ (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀)
          hD_reg0 b₀ hb₀_nondiag
        rw [Cardinal.lift_id] at hcount
        have hsub : {S : Set (Language.Ultrapower D A₂) |
            ∃ y₂ : Language.Ultrapower D A₂,
              (∀ a : A₂, y₂ ≠ Language.Ultrapower.const D a) ∧
              Nonempty (PointedPOmegaIso
                (ultrapowerRel (boundedPart R₂) D) (ultrapowerRel (infEdges R₂) D)
                (fun t : infDegreeNodes R₂ ↦ Language.Ultrapower.const D t.1)
                (ultrapowerRel (boundedPart R₂) D) (ultrapowerRel (infEdges R₂) D)
                (fun t : infDegreeNodes R₂ ↦ Language.Ultrapower.const D t.1) y₂ b₀) ∧
              reachOmega (ultrapowerRel (boundedPart R₂) D) y₂ = S} ⊆
            {C₂ : Set (Language.Ultrapower D A₂) |
              ∃ y₂ : Language.Ultrapower D A₂, (∀ t : infDegreeNodes R₁, y₂ ≠ d₂_star t) ∧
                Nonempty (PointedPOmegaIso S₂_star P₂_star d₂_star S₂_star P₂_star d₂_star b y₂) ∧
                reachOmega S₂_star y₂ = C₂} := by
          rintro C₂ ⟨y₂, hy₂_nondiag, ⟨η_y_b₀⟩, rfl⟩
          let η' : PointedPOmegaIso S₂_star P₂_star d₂_star S₂_star P₂_star d₂_star y₂ b₀ :=
            { toOmegaIso := η_y_b₀.toOmegaIso
              map_left_rel_iff' := fun x t ↦ η_y_b₀.map_left_rel_iff' x (eInf t)
              map_right_rel_iff' := fun t x ↦ η_y_b₀.map_right_rel_iff' (eInf t) x }
          exact ⟨y₂, fun t heq ↦ hy₂_nondiag (eInf t).1 heq,
            ⟨η_b_b₀.trans η'.symm⟩, rfl⟩
        exact hcount.trans (Cardinal.mk_le_mk_of_subset hsub)
      · right
        push Not at hnondiag
        have hno_nonp_iso_b : ∀ u₀ : Ultrafilter A₁, (∀ a : A₁, u₀ ≠ pure a) →
            ¬ Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₂_star P₂_star d₂_star u₀ b) := by
          intro u₀ hu₀_nonp ⟨η_u₀_b⟩
          let B (n : ℕ) : Set A₂ := {a₂ : A₂ | (∀ t : infDegreeNodes R₁, a₂ ≠ (eInf t).1) ∧
            Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₂ P₂ (fun t ↦ (eInf t).1) n u₀ a₂)}
          have hB_inf : ∀ n : ℕ, (B n).Infinite := by
            intro n; by_contra hfinB; rw [Set.not_infinite] at hfinB
            let k := (B n).ncard
            let eB : Fin k ≃ B n := hfinB.equivFin.symm
            let avoidSent : (decomposedLang (infDegreeNodes R₁)).Sentence :=
              BoundedFormula.exs
                ((BoundedFormula.iInf fun i : Fin (k + 1) ↦
                  BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr i) (ballTypeFormula hR₁ u₀ n)) ⊓
                 (BoundedFormula.iInf fun p : Fin (k + 1) × Fin (k + 1) ↦
                  if p.1 < p.2 then
                    ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
                  else ⊤))
            have hreal₁ : @Sentence.Realize (decomposedLang (infDegreeNodes R₁)) A₁
                (structCirc R₁) avoidSent := by
              let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
              obtain ⟨D_n, hD_n⟩ :=
                exists_distinguishing_sets_of_finite (hS₁_ue.finite_reachBall n u₀)
              have hlos := lemma_local_los_almost_bounded hR₁ u₀ n D_n hD_n
              have hgood_mem : {a : A₁ | (∀ t : infDegreeNodes R₁, a ≠ t.1) ∧
                  Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₁ P₁ Subtype.val n u₀ a)} ∈ u₀ := by
                have hcompl : (⋃ t : infDegreeNodes R₁, ({t.1} : Set A₁))ᶜ ∈ u₀ := by
                  refine Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦ ?_
                  have hmem' :
                      (⋃ t ∈ (Set.univ : Set (infDegreeNodes R₁)), ({t.1} : Set A₁)) ∈ u₀ := by
                    convert hmem using 1; ext x; simp
                  obtain ⟨t, _, htu⟩ :=
                    (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hmem'
                  exact hu₀_nonp t.1 (Ultrafilter.coe_inj.mp (Ultrafilter.unique (pure t.1)
                    (Filter.le_pure_iff.mpr htu)))
                refine Filter.mem_of_superset (Filter.inter_mem hlos hcompl) ?_
                rintro a ⟨⟨f_ball, _⟩, ha_ne⟩
                exact ⟨fun t heq ↦ ha_ne (Set.mem_iUnion.mpr ⟨t, heq⟩), ⟨f_ball⟩⟩
              have hgood_inf : Set.Infinite {a : A₁ | (∀ t : infDegreeNodes R₁, a ≠ t.1) ∧
                  Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₁ P₁ Subtype.val n u₀ a)} :=
                fun hfin_g ↦ let ⟨a, _, ha_eq⟩ := Ultrafilter.eq_pure_of_finite_mem hfin_g hgood_mem
                  hu₀_nonp a ha_eq
              obtain ⟨g_inj, hg_inj⟩ := Set.Infinite.natEmbedding _ hgood_inf
              refine BoundedFormula.realize_exs.mpr ⟨fun i : Fin (k + 1) ↦ (g_inj i).1,
                BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
              · refine BoundedFormula.realize_iInf.mpr fun i ↦ ?_
                rw [BoundedFormula.realize_relabel]
                have hreal := (realize_ballTypeFormula_iff hR₁ n S₁ P₁ Subtype.val
                  hd₁_orig_iso u₀ (g_inj i).1 (g_inj i).2.1).mpr (g_inj i).2.2
                rw [Formula.Realize] at hreal; refine Eq.mp ?_ hreal
                congr 1
                · funext j; fin_cases j; simp
                · funext j; exact Fin.elim0 j
              · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
                split_ifs with hlt
                · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
                  exact fun heq' ↦ ne_of_lt hlt (Fin.ext (hg_inj (Subtype.ext heq')))
                · exact BoundedFormula.realize_top.mpr trivial
            let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
            let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₂ :=
              reindexDecomposedStructure eInf (structCirc R₂)
            obtain ⟨ys, hys⟩ := BoundedFormula.realize_exs.mp
              ((Language.elementarilyEquivalent_iff.mp hcirc_eq avoidSent).mp hreal₁)
            obtain ⟨hys_ball, hys_inj⟩ := BoundedFormula.realize_inf.mp hys
            have hys_in_B : ∀ i : Fin (k + 1), ys i ∈ B n := by
              intro i
              have h := BoundedFormula.realize_iInf.mp hys_ball i
              rw [BoundedFormula.realize_relabel] at h
              have h' : @Formula.Realize (decomposedLang (infDegreeNodes R₁)) A₂
                  (mkDecomposedStructure S₂ P₂ (fun t : infDegreeNodes R₁ ↦ (eInf t).1))
                  (Fin 1) (ballTypeFormula hR₁ u₀ n) ![ys i] := by
                rw [← hstr₂_eq]
                refine Eq.mp ?_ h
                congr 1
                · funext j; fin_cases j; simp
                · funext j; exact Fin.elim0 j
              have hne_d := ne_d_of_realize_ballTypeFormula hR₁ S₂ P₂
                (fun t : infDegreeNodes R₁ ↦ (eInf t).1) u₀ n (ys i) h'
              exact ⟨hne_d, (realize_ballTypeFormula_iff hR₁ n S₂ P₂
                (fun t : infDegreeNodes R₁ ↦ (eInf t).1) hd₂_orig_iso u₀ (ys i) hne_d).mp h'⟩
            let mapB : Fin (k + 1) → Fin k := fun i ↦ eB.symm ⟨ys i, hys_in_B i⟩
            have hmapB_inj : Function.Injective mapB := by
              intro i j hij
              have heq_y : ys i = ys j := congrArg Subtype.val (eB.symm.injective hij)
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have h := BoundedFormula.realize_iInf.mp hys_inj (i, j)
                dsimp only at h; rw [ite_eq_left (show i < j from hlt)] at h
                simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
                exact h heq_y
              · have h := BoundedFormula.realize_iInf.mp hys_inj (j, i)
                dsimp only at h; rw [ite_eq_left (show j < i from hgt)] at h
                simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
                exact h heq_y.symm
            have hle_card := Fintype.card_le_of_injective mapB hmapB_inj
            simp at hle_card
          have hB_anti : Antitone B := fun _ _ hmn _ ha ↦ ⟨ha.1, ⟨ha.2.some.restrict hmn⟩⟩
          obtain ⟨v, hv_nonp, hv_mem⟩ :=
            exists_nonprincipal_ultrafilter_of_antitone_infinite B hB_anti hB_inf
          have hball_v' : ∀ n : ℕ, Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue
              (boundedPart R₂).ultrafilterExtension (infEdges R₂).ultrafilterExtension
              (fun t : infDegreeNodes R₁ ↦ pure (eInf t).1) n u₀ v) := by
            intro n
            obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite
              ((hS₂.ultrafilterExtension).finite_reachBall n v)
            obtain ⟨w, ⟨f_ball, _⟩, _, ⟨f_u₀_w⟩⟩ := Ultrafilter.nonempty_of_mem
              (Filter.inter_mem (lemma_local_los_almost_bounded hR₂ v n D_n hD_n) (hv_mem n))
            exact ⟨f_u₀_w.trans
              { toBallIso := f_ball.symm.toBallIso
                map_left_rel_iff' := fun x t ↦ f_ball.symm.map_left_rel_iff' x (eInf t)
                map_right_rel_iff' := fun t x ↦ f_ball.symm.map_right_rel_iff' (eInf t) x }⟩
          obtain ⟨η_u₀_v⟩ := nonempty_pointedPOmegaIso_of_forall_ball
            (hS₁_ue.finite_reachBall · u₀) hball_v'
          obtain ⟨b₀, hb₀_nondiag, ⟨η_v_b₀⟩⟩ :=
            exists_nondiag_pointedPOmegaIso_of_nonprincipal hR₂ hD_inc v hv_nonp
          exact (hnondiag b₀ hb₀_nondiag).false (η_u₀_b.symm.trans (η_u₀_v.trans
            ⟨η_v_b₀.toOmegaIso, fun x t ↦ η_v_b₀.map_left_rel_iff' x (eInf t),
              fun t x ↦ η_v_b₀.map_right_rel_iff' (eInf t) x⟩))
        obtain ⟨u₁, hu₁_ne, ⟨η_u₁_b⟩⟩ := hex_ue_of_star b hb_ne
        have hex_a₀ : ∃ a₀ : A₁, u₁ = pure a₀ := by
          by_contra hall; push Not at hall; exact hno_nonp_iso_b u₁ hall ⟨η_u₁_b⟩
        obtain ⟨a₀, rfl⟩ := hex_a₀
        obtain ⟨e_comp⟩ := hfinite_case a₀ (fun t heq ↦ hu₁_ne t (congrArg pure heq))
          (fun u₀ hu₀_nonp ⟨η_a₀_u₀⟩ ↦ hno_nonp_iso_b u₀ hu₀_nonp ⟨η_a₀_u₀.symm.trans η_u₁_b⟩)
        have hset₁ : {C₁ : Set (Ultrafilter A₁) | ∃ y₁ : Ultrafilter A₁,
            (∀ t : infDegreeNodes R₁, y₁ ≠ d₁_ue t) ∧
            Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue (pure a₀) y₁) ∧
            reachOmega S₁_ue y₁ = C₁} = {C₁ : Set (Ultrafilter A₁) | ∃ y₁ : Ultrafilter A₁,
            (∀ t : infDegreeNodes R₁, y₁ ≠ d₁_ue t) ∧
            Nonempty (PointedPOmegaIso S₂_star P₂_star d₂_star S₁_ue P₁_ue d₁_ue b y₁) ∧
            reachOmega S₁_ue y₁ = C₁} :=
          Set.ext fun _ ↦ ⟨fun ⟨y₁, hy₁, ⟨η⟩, h⟩ ↦ ⟨y₁, hy₁, ⟨η_u₁_b.symm.trans η⟩, h⟩,
            fun ⟨y₁, hy₁, ⟨η⟩, h⟩ ↦ ⟨y₁, hy₁, ⟨η_u₁_b.trans η⟩, h⟩⟩
        have hset₂ : {C₂ : Set (Language.Ultrapower D A₂) | ∃ y₂ : Language.Ultrapower D A₂,
            (∀ t : infDegreeNodes R₁, y₂ ≠ d₂_star t) ∧
            Nonempty (PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₂_star P₂_star d₂_star (pure a₀) y₂) ∧
            reachOmega S₂_star y₂ = C₂} = {C₂ : Set (Language.Ultrapower D A₂) |
            ∃ y₂ : Language.Ultrapower D A₂, (∀ t : infDegreeNodes R₁, y₂ ≠ d₂_star t) ∧
            Nonempty (PointedPOmegaIso S₂_star P₂_star d₂_star S₂_star P₂_star d₂_star b y₂) ∧
            reachOmega S₂_star y₂ = C₂} := Set.ext fun _ ↦
          ⟨fun ⟨y₂, hy₂, ⟨η⟩, h⟩ ↦ ⟨y₂, hy₂, ⟨η_u₁_b.symm.trans η⟩, h⟩,
           fun ⟨y₂, hy₂, ⟨η⟩, h⟩ ↦ ⟨y₂, hy₂, ⟨η_u₁_b.trans η⟩, h⟩⟩
        rw [← hset₁, ← hset₂]; exact ⟨e_comp.symm⟩
    exact Set.Subset.antisymm hdir₁ hdir₂
end Papers.arxiv_2502_09451
