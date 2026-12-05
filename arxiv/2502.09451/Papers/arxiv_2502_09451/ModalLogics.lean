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
public import Papers.arxiv_2502_09451.ModalLogicsCore
public import PaperLib.ModelTheory.Saturation.Frayne
public import Papers.arxiv_2502_09451.DecomposedEquiv
public import Papers.arxiv_2502_09451.ElementaryExtensions
public import Papers.arxiv_2502_09451.ElementaryPreservation
public import Papers.arxiv_2502_09451.PointedBisimulation

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Modal Logics of Ultrafilter Extensions and Ultrapowers (Section 2.5)

Formalization of Theorem 2.12 (`thm:almost_modal`) and Corollary 2.13 (`cor`) from Section 2.5
of Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451`):
1. `IsAlmostBoundedWith.ultrafilterExtension`: if $\mathcal{A}$ is almost bounded with bound $d$
   and finitely many infinite-degree nodes, then $\mathcal{A}^{\mathrm{ue}}$ is also almost
   bounded with bound $d$ and finitely many infinite-degree nodes.
2. `frameLogic_ue_eq_ultrapower_of_decomposed_equiv`: via valuation-restricted Kripke
   bisimulations (`frameLogic_subset_of_pOmegaSystem`) and neighborhood counting (`lemma_26_ii`,
   `lemma_26_iii`), for any $\aleph_1$-incomplete ultrafilter $\mathcal{D}$,
   $\Lambda(\mathcal{A}_1^{\mathrm{ue}}) = \Lambda(\mathcal{A}_2^*)$.
3. `thm_almost_modal`: for any almost bounded structure $\mathcal{A}$ and any ultrapower
   $\mathcal{A}^*$ over an $\aleph_1$-incomplete ultrafilter,
   $\Lambda(\mathcal{A}^{\mathrm{ue}}) = \Lambda((\mathcal{A}^{\mathrm{ue}})^{\mathrm{ue}}) =
   \Lambda(\mathcal{A}^*)$.
4. `cor_elem_equiv_modal_logic_eq`: if $\mathcal{A}$ and $\mathcal{B}$ are almost bounded and
   $\mathcal{A} \equiv \mathcal{B}$, then $\Lambda(\mathcal{A}^{\mathrm{ue}}) =
   \Lambda(\mathcal{B}^{\mathrm{ue}})$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language SetRel

section UltrafilterExtensionAlmostBounded

private lemma finite_succ_ue_of_almostBounded {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    {u : Ultrafilter A} (hu_not_pure : u ∉ pure '' infDegreeNodes R) :
    (R.ultrafilterExtension.succ u).Finite ∧ (R.ultrafilterExtension.succ u).ncard ≤ d := by
  have hcompl_mem : (infDegreeNodes R)ᶜ ∈ u := by
    by_contra hnot
    obtain ⟨a, ha_inf, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.toFinite (infDegreeNodes R))
      (Ultrafilter.compl_notMem_iff.mp hnot)
    exact hu_not_pure ⟨a, ha_inf, rfl⟩
  have hno_inj : ¬ ∃ f : Fin (d + 1) → Ultrafilter A,
      (∀ i, f i ∈ R.ultrafilterExtension.succ u) ∧ Function.Injective f := by
    rintro ⟨v, hv, hinj⟩
    obtain ⟨D, hD⟩ := exists_distinguishing_sets_of_finite (Set.finite_range v)
    have hmem : ∀ i : Fin (d + 1), R.pred (D (v i)) ∈ u := fun i ↦ by
      have hvi : (u, v i) ∈ R.ultrafilterExtension := by
        simpa [SetRel.mem_succ_iff] using hv i
      rw [SetRel.mem_ultrafilterExtension_iff] at hvi
      refine hvi (D (v i)) ?_
      have hi : v i ∈ Set.range v := Set.mem_range_self i
      exact (hD (v i) hi (v i) hi).1.2 rfl
    have hinter : (⋂ i : Fin (d + 1), R.pred (D (v i))) ∩ (infDegreeNodes R)ᶜ ∈ u :=
      Filter.inter_mem (Filter.iInter_mem.2 hmem) hcompl_mem
    obtain ⟨w, hw_inter, hw_not_inf⟩ := Ultrafilter.nonempty_of_mem hinter
    have hw_ex : ∀ i : Fin (d + 1), ∃ s ∈ D (v i), (w, s) ∈ R := fun i ↦ by
      simpa [SetRel.mem_pred_iff] using Set.mem_iInter.1 hw_inter i
    choose s hsD hws using hw_ex
    have hs_inj : Function.Injective s := by
      intro i j hij
      by_contra hne
      have hdisj : Disjoint (D (v i)) (D (v j)) :=
        (hD (v i) (Set.mem_range_self i) (v j) (Set.mem_range_self j)).2
          (fun heq ↦ hne (hinj heq))
      exact Set.disjoint_left.1 hdisj (hsD i) (hij ▸ hsD j)
    have hsub : Set.range s ⊆ R.succ w := by
      rintro _ ⟨i, rfl⟩
      exact hws i
    have hcard : d + 1 ≤ (R.succ w).ncard := by
      calc d + 1 = Fintype.card (Fin (d + 1)) := (Fintype.card_fin (d + 1)).symm
        _ = Nat.card (Fin (d + 1)) := (Nat.card_eq_fintype_card).symm
        _ = (Set.range s).ncard := (Set.ncard_range_of_injective hs_inj).symm
        _ ≤ (R.succ w).ncard := Set.ncard_le_ncard hsub (hR.2 w hw_not_inf).2.2.1
    have hle := (hR.2 w hw_not_inf).2.2.2
    omega
  rw [← Set.le_encard_iff_exists_fin_injective] at hno_inj
  have hlt : (R.ultrafilterExtension.succ u).encard < ((d + 1 : ℕ) : ℕ∞) := lt_of_not_ge hno_inj
  have hle : (R.ultrafilterExtension.succ u).encard ≤ (d : ℕ) :=
    Order.le_of_lt_add_one (by simpa [Nat.cast_add] using hlt)
  exact Set.encard_le_coe_iff_finite_ncard_le.mp hle

/-- If `R : SetRel A A` is almost bounded with bound `d` and finitely many infinite-degree nodes,
then `R.ultrafilterExtension` is also almost bounded with bound `d` and has finitely many
infinite-degree nodes (all contained in `pure '' infDegreeNodes R`). -/
theorem IsAlmostBoundedWith.ultrafilterExtension {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] :
    IsAlmostBoundedWith R.ultrafilterExtension d ∧
      Finite (infDegreeNodes R.ultrafilterExtension) := by
  classical
  have hinf_inv : infDegreeNodes R.inv = infDegreeNodes R := by
    ext w
    have hpred : R.inv.pred {w} = R.succ w := by
      ext a; simp [SetRel.pred_inv_eq_image, SetRel.succ_eq_image_singleton]
    have hsucc : R.inv.succ w = R.pred {w} := by
      ext a; simp [SetRel.mem_succ_iff, SetRel.mem_pred_iff]
    simp only [mem_infDegreeNodes_iff, hasInfiniteDegree_iff, hpred, hsucc, or_comm]
  have hR_inv : IsAlmostBoundedWith R.inv d := by
    refine ⟨hinf_inv ▸ hR.1, fun w hw ↦ ?_⟩
    have hpred : R.inv.pred {w} = R.succ w := by
      ext a; simp [SetRel.pred_inv_eq_image, SetRel.succ_eq_image_singleton]
    have hsucc : R.inv.succ w = R.pred {w} := by
      ext a; simp [SetRel.mem_succ_iff, SetRel.mem_pred_iff]
    obtain ⟨hf1, hn1, hf2, hn2⟩ := hR.2 w (hinf_inv ▸ hw)
    simpa only [hpred, hsucc] using ⟨hf2, hn2, hf1, hn1⟩
  have _ : Finite (infDegreeNodes R.inv) := by rw [hinf_inv]; infer_instance
  have hdeg_of_not_pure : ∀ {u : Ultrafilter A}, u ∉ pure '' infDegreeNodes R →
      (R.ultrafilterExtension.pred {u}).Finite ∧ (R.ultrafilterExtension.pred {u}).ncard ≤ d ∧
      (R.ultrafilterExtension.succ u).Finite ∧ (R.ultrafilterExtension.succ u).ncard ≤ d := by
    intro u hu
    have hpred_eq : R.ultrafilterExtension.pred {u} = R.inv.ultrafilterExtension.succ u := by
      ext v
      rw [SetRel.mem_pred_iff, SetRel.mem_succ_iff, SetRel.ultrafilterExtension_inv]
      simp
    obtain ⟨hfp, hnp⟩ := finite_succ_ue_of_almostBounded hR_inv (hinf_inv ▸ hu)
    obtain ⟨hfs, hns⟩ := finite_succ_ue_of_almostBounded hR hu
    rw [← hpred_eq] at hfp hnp
    exact ⟨hfp, hnp, hfs, hns⟩
  have hsub_inf : infDegreeNodes R.ultrafilterExtension ⊆ pure '' infDegreeNodes R := by
    intro u hu
    by_contra hnot
    obtain ⟨hfp, _, hfs, _⟩ := hdeg_of_not_pure hnot
    rcases (mem_infDegreeNodes_iff.mp hu) with hp | hs
    · exact hp hfp
    · exact hs hfs
  have hpure_inf : ∀ t : infDegreeNodes R, pure t.1 ∈ infDegreeNodes R.ultrafilterExtension := by
    intro t
    rw [mem_infDegreeNodes_iff, hasInfiniteDegree_iff]
    rcases (mem_infDegreeNodes_iff.mp t.2) with hp | hs
    · left
      refine (hp.image Ultrafilter.pure_injective.injOn).mono ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [SetRel.mem_pred_iff] at ha ⊢
      obtain ⟨y, hy, hya⟩ := ha
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨pure t.1, Set.mem_singleton _, SetRel.pure_mem_ultrafilterExtension_iff.mpr hya⟩
    · right
      refine (hs.image Ultrafilter.pure_injective.injOn).mono ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [SetRel.mem_succ_iff] at ha ⊢
      exact SetRel.pure_mem_ultrafilterExtension_iff.mpr ha
  have hfin_ue : (infDegreeNodes R.ultrafilterExtension).Finite :=
    ((Set.toFinite (infDegreeNodes R)).image pure).subset hsub_inf
  have _ : Finite (infDegreeNodes R.ultrafilterExtension) := hfin_ue
  refine ⟨⟨hfin_ue, fun u hu ↦ hdeg_of_not_pure ?_⟩, inferInstance⟩
  rintro ⟨a, ha, rfl⟩
  exact hu (hpure_inf ⟨a, ha⟩)

end UltrafilterExtensionAlmostBounded

section ModalLogicEquality

/-- Lift a binary relation `R` along `ULift.{v}` and establish preservation of almost-boundedness,
finiteness of `infDegreeNodes`, and modal frame logics of ultrafilter extensions and ultrapowers. -/
private def uliftRel {A : Type u} (R : SetRel A A) : SetRel (ULift.{v} A) (ULift.{v} A) :=
  {p | (p.1.down, p.2.down) ∈ R}

private def uliftGraphEquiv {A : Type u} (R : SetRel A A) :
    @Language.Equiv Language.graph A (ULift.{v} A)
      R.toGraphStructure (uliftRel.{u, v} R).toGraphStructure :=
  let _ : Language.graph.Structure A := R.toGraphStructure
  let _ : Language.graph.Structure (ULift.{v} A) := (uliftRel.{u, v} R).toGraphStructure
  { toEquiv := Equiv.ulift.symm
    map_fun' := fun {n} fn _ ↦ isEmptyElim fn
    map_rel' := fun {n} r x ↦ by match n, r with | 2, .adj => rfl }

private lemma uliftRel_isAlmostBoundedWith {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] :
    IsAlmostBoundedWith (uliftRel.{u, v} R) d ∧
      Finite (infDegreeNodes (uliftRel.{u, v} R)) := by
  have hinf_iff : ∀ x : ULift.{v} A, x ∈ infDegreeNodes (uliftRel.{u, v} R) ↔
      x.down ∈ infDegreeNodes R := by
    intro x
    simp only [mem_infDegreeNodes_iff, hasInfiniteDegree_iff]
    have hpred : (uliftRel.{u, v} R).pred {x} = Equiv.ulift.symm '' R.pred {x.down} := by
      ext y
      simp only [uliftRel, SetRel.mem_pred_iff, Set.mem_singleton_iff, exists_eq_left,
        Set.mem_image]
      exact ⟨fun h ↦ ⟨y.down, h, rfl⟩, fun ⟨a, ha, hay⟩ ↦ hay ▸ ha⟩
    have hsucc : (uliftRel.{u, v} R).succ x = Equiv.ulift.symm '' R.succ x.down := by
      ext y
      simp only [uliftRel, SetRel.mem_succ_iff, Set.mem_image]
      exact ⟨fun h ↦ ⟨y.down, h, rfl⟩, fun ⟨a, ha, hay⟩ ↦ hay ▸ ha⟩
    rw [hpred, hsucc, Set.infinite_image_iff Equiv.ulift.symm.injective.injOn,
      Set.infinite_image_iff Equiv.ulift.symm.injective.injOn]
  have hfin : (infDegreeNodes (uliftRel.{u, v} R)).Finite :=
    ((Set.toFinite (infDegreeNodes R)).preimage Equiv.ulift.injective.injOn).subset
      fun x hx ↦ (hinf_iff x).mp hx
  have _ : Finite (infDegreeNodes (uliftRel.{u, v} R)) := hfin
  refine ⟨⟨hfin, fun x hx ↦ ?_⟩, inferInstance⟩
  have hpred : (uliftRel.{u, v} R).pred {x} = Equiv.ulift ⁻¹' R.pred {x.down} := by
    ext y; simp [uliftRel, SetRel.mem_pred_iff]
  have hsucc : (uliftRel.{u, v} R).succ x = Equiv.ulift ⁻¹' R.succ x.down := by
    ext y; simp [uliftRel, SetRel.mem_succ_iff]
  have hx' : x.down ∉ infDegreeNodes R := fun h ↦ hx ((hinf_iff x).mpr h)
  obtain ⟨hfp, hnp, hfs, hns⟩ := hR.2 x.down hx'
  rw [hpred, hsucc]
  refine ⟨hfp.preimage Equiv.ulift.injective.injOn, ?_,
    hfs.preimage Equiv.ulift.injective.injOn, ?_⟩
  · rw [Set.ncard_preimage_of_injective_subset_range Equiv.ulift.injective
      (fun _ _ ↦ Equiv.ulift.surjective _)]
    exact hnp
  · rw [Set.ncard_preimage_of_injective_subset_range Equiv.ulift.injective
      (fun _ _ ↦ Equiv.ulift.surjective _)]
    exact hns

private lemma frameLogic_uliftRel_ue_eq {A : Type u} (R : SetRel A A) (K : Type w) :
    ModalFormula.frameLogic K (uliftRel.{u, v} R).ultrafilterExtension =
      ModalFormula.frameLogic K R.ultrafilterExtension := by
  let _ : Language.graph.Structure A := R.toGraphStructure
  let _ : Language.graph.Structure (ULift.{v} A) := (uliftRel.{u, v} R).toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter (ULift.{v} A)) :=
    (uliftRel.{u, v} R).ultrafilterExtension.toGraphStructure
  let eq_ue : @Language.Equiv Language.graph (Ultrafilter (ULift.{v} A)) (Ultrafilter A)
      (uliftRel.{u, v} R).ultrafilterExtension.toGraphStructure
      R.ultrafilterExtension.toGraphStructure :=
    { toEquiv :=
        { toFun := Ultrafilter.map Equiv.ulift
          invFun := Ultrafilter.map Equiv.ulift.symm
          left_inv := fun u ↦ by
            ext s; simp only [Ultrafilter.mem_map]; convert Iff.rfl; ext z; simp
          right_inv := fun u ↦ by
            ext s; simp only [Ultrafilter.mem_map]; convert Iff.rfl; ext z; simp }
      map_fun' := fun {n} fn _ ↦ isEmptyElim fn
      map_rel' := fun {n} r x ↦ by
        match n, r with
        | 2, .adj =>
          change (Ultrafilter.map Equiv.ulift (x 0), Ultrafilter.map Equiv.ulift (x 1)) ∈
            R.ultrafilterExtension ↔ (x 0, x 1) ∈ (uliftRel.{u, v} R).ultrafilterExtension
          rw [SetRel.mem_ultrafilterExtension_iff, SetRel.mem_ultrafilterExtension_iff]
          refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
          · have hmem : Equiv.ulift.symm ⁻¹' S ∈ Ultrafilter.map Equiv.ulift (x 1) := by
              rw [Ultrafilter.mem_map]
              convert hS using 1
              ext z; simp
            simpa [Ultrafilter.mem_map, uliftRel, SetRel.pred_def] using
              h (Equiv.ulift.symm ⁻¹' S) hmem
          · have h1 := h (Equiv.ulift ⁻¹' S) hS
            simpa [Ultrafilter.mem_map, uliftRel, SetRel.pred_def] using h1 }
  have h1 := FirstOrder.Language.graphRelSet_toGraphStructure
    (uliftRel.{u, v} R).ultrafilterExtension
  have h2 := FirstOrder.Language.graphRelSet_toGraphStructure R.ultrafilterExtension
  rw [← h1, ← h2]
  exact FirstOrder.Language.Equiv.frameLogic_graphRelSet_eq (K := K) eq_ue

private noncomputable def uliftUltrapowerEquiv {A : Type u} {I : Type v}
    (R : SetRel A A) (D : Ultrafilter I) :
    @Language.Equiv Language.graph
      (Language.Ultrapower (D.map (Equiv.ulift.{u, v}).symm) (ULift.{v} A))
      (Language.Ultrapower D A)
      (ultrapowerRel (uliftRel.{u, v} R) (D.map (Equiv.ulift.{u, v}).symm)).toGraphStructure
      (ultrapowerRel R D).toGraphStructure :=
  let _ : Language.graph.Structure (Language.Ultrapower (D.map (Equiv.ulift.{u, v}).symm)
      (ULift.{v} A)) :=
    (ultrapowerRel (uliftRel.{u, v} R) (D.map (Equiv.ulift.{u, v}).symm)).toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower D A) :=
    (ultrapowerRel R D).toGraphStructure
  { toEquiv :=
      { toFun := Quotient.lift (fun f : ULift.{u} I → ULift.{v} A ↦
            ((fun i : I ↦ (f (Equiv.ulift.symm i)).down : I → A) : Language.Ultrapower D A))
          (fun f g h ↦ Quotient.sound' (by
            change {i : ULift.{u} I | f i = g i} ∈ D.map (Equiv.ulift.{u, v}).symm at h
            rw [Ultrafilter.mem_map] at h
            change {i : I | (f (Equiv.ulift.symm i)).down = (g (Equiv.ulift.symm i)).down} ∈ D
            exact Filter.mem_of_superset h fun i hi ↦ congrArg ULift.down hi))
        invFun := Quotient.lift (fun f : I → A ↦
            ((fun i : ULift.{u} I ↦ Equiv.ulift.symm (f i.down) : ULift.{u} I → ULift.{v} A) :
              Language.Ultrapower (D.map (Equiv.ulift.{u, v}).symm) (ULift.{v} A)))
          (fun f g h ↦ Quotient.sound' (by
            change {i : I | f i = g i} ∈ D at h
            change {i : ULift.{u} I | Equiv.ulift.symm (f i.down) = Equiv.ulift.symm (g i.down)} ∈
              D.map (Equiv.ulift.{u, v}).symm
            rw [Ultrafilter.mem_map]
            exact Filter.mem_of_superset h fun i hi ↦ by dsimp; rw [hi]))
        left_inv := fun x ↦ by
          induction x using Quotient.inductionOn' with | h f =>
          apply Quotient.sound'
          filter_upwards with i
          cases i; rfl
        right_inv := fun x ↦ by
          induction x using Quotient.inductionOn' with | h f =>
          apply Quotient.sound'
          filter_upwards with i
          simp }
    map_fun' := fun {n} fn _ ↦ isEmptyElim fn
    map_rel' := fun {n} r x ↦ by
      match n, r with
      | 2, .adj =>
        obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep (x 0)
        obtain ⟨f₁, hf₁⟩ := Quotient.exists_rep (x 1)
        change (Quotient.lift (fun f : ULift.{u} I → ULift.{v} A ↦
              ((fun i : I ↦ (f (Equiv.ulift.symm i)).down : I → A) : Language.Ultrapower D A))
              _ (x 0),
            Quotient.lift (fun f : ULift.{u} I → ULift.{v} A ↦
              ((fun i : I ↦ (f (Equiv.ulift.symm i)).down : I → A) : Language.Ultrapower D A))
              _ (x 1)) ∈ ultrapowerRel R D ↔
          (x 0, x 1) ∈ ultrapowerRel (uliftRel.{u, v} R) (D.map (Equiv.ulift.{u, v}).symm)
        rw [← hf₀, ← hf₁]
        change (((fun i : I ↦ (f₀ (Equiv.ulift.symm i)).down : I → A) : Language.Ultrapower D A),
            ((fun i : I ↦ (f₁ (Equiv.ulift.symm i)).down : I → A) : Language.Ultrapower D A)) ∈
            ultrapowerRel R D ↔
          ((f₀ : Language.Ultrapower (D.map (Equiv.ulift.{u, v}).symm) (ULift.{v} A)),
            (f₁ : Language.Ultrapower (D.map (Equiv.ulift.{u, v}).symm) (ULift.{v} A))) ∈
            ultrapowerRel (uliftRel.{u, v} R) (D.map (Equiv.ulift.{u, v}).symm)
        rw [mem_ultrapowerRel_iff, mem_ultrapowerRel_iff]
        simp [Ultrafilter.mem_map, uliftRel]
        rfl }

/-- **Theorem 2.12 (`thm:almost_modal`)**: Let $\mathcal{A}$ be an almost bounded structure and
$\mathcal{A}^*$ be an ultrapower over an $\aleph_1$-incomplete ultrafilter. Then
$\Lambda(\mathcal{A}^{\mathrm{ue}}) = \Lambda((\mathcal{A}^{\mathrm{ue}})^{\mathrm{ue}}) =
\Lambda(\mathcal{A}^*)$. -/
theorem thm_almost_modal {A : Type u} {I : Type v}
    {R : SetRel A A} {d : ℕ} (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    {D : Ultrafilter I} (hD : IsAlephOneIncomplete D) (K : Type w) :
    ModalFormula.frameLogic K R.ultrafilterExtension =
      ModalFormula.frameLogic K R.ultrafilterExtension.ultrafilterExtension ∧
    ModalFormula.frameLogic K R.ultrafilterExtension =
      ModalFormula.frameLogic K (ultrapowerRel R D) := by
  have h1 : ModalFormula.frameLogic K R.ultrafilterExtension =
      ModalFormula.frameLogic K (ultrapowerRel R D) := by
    let R_up := uliftRel.{u, v} R
    let D_up : Ultrafilter (ULift.{u} I) := D.map Equiv.ulift.symm
    have hD_up : IsAlephOneIncomplete D_up := by
      obtain ⟨I', hI'_anti, hI'_mem, hI'_empty⟩ := hD
      refine ⟨fun n ↦ Equiv.ulift ⁻¹' I' n,
        fun n _ hx ↦ hI'_anti n hx,
        fun n ↦ ?_, ?_⟩
      · rw [Ultrafilter.mem_map]
        convert hI'_mem n using 1
        ext i; simp
      · ext x
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx
        have hmem : x.down ∈ ⋂ n, I' n := Set.mem_iInter.mpr hx
        rw [hI'_empty] at hmem
        exact hmem
    obtain ⟨hR_up, hfin_up⟩ := uliftRel_isAlmostBoundedWith.{u, v} hR
    have _ : Finite (infDegreeNodes R_up) := hfin_up
    let _ : (decomposedLang (infDegreeNodes R_up)).Structure (ULift.{v} A) := structCirc R_up
    have heq_main := frameLogic_ue_eq_ultrapower_of_decomposed_equiv hR_up hR_up
      (Equiv.refl _) (Language.Equiv.refl _ _).toElementaryEmbedding.elementarilyEquivalent
      hD_up K
    rw [frameLogic_uliftRel_ue_eq] at heq_main
    let _ : Language.graph.Structure (Language.Ultrapower D_up (ULift.{v} A)) :=
      (ultrapowerRel R_up D_up).toGraphStructure
    let _ : Language.graph.Structure (Language.Ultrapower D A) :=
      (ultrapowerRel R D).toGraphStructure
    have heq_star : ModalFormula.frameLogic K (ultrapowerRel R_up D_up) =
        ModalFormula.frameLogic K (ultrapowerRel R D) := by
      have hg1 := FirstOrder.Language.graphRelSet_toGraphStructure (ultrapowerRel R_up D_up)
      have hg2 := FirstOrder.Language.graphRelSet_toGraphStructure (ultrapowerRel R D)
      rw [← hg1, ← hg2]
      exact FirstOrder.Language.Equiv.frameLogic_graphRelSet_eq (K := K) (uliftUltrapowerEquiv R D)
    exact heq_main.trans heq_star
  refine ⟨?_, h1⟩
  obtain ⟨hR_ue, hfin_ue⟩ := hR.ultrafilterExtension
  have _ : Finite (infDegreeNodes R.ultrafilterExtension) := hfin_ue
  let κ : Cardinal.{u} := max ℵ₀ ((2 : Cardinal.{u}) ^ #A)
  obtain ⟨I₀, D₀, hD₀_reg⟩ := exists_isRegularUltrafilter κ
  have hD₀_inc : IsAlephOneIncomplete D₀ := hD₀_reg.isAlephOneIncomplete (le_max_left _ _)
  obtain ⟨⟨f_A_ue, _⟩, _⟩ := thm_almost_bounded hR (hD₀_reg.mono (le_max_right _ _))
  let _ : Language.graph.Structure A := R.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  have hgraph_ue_A : @Language.ElementarilyEquivalent Language.graph (Ultrafilter A) A
      R.ultrafilterExtension.toGraphStructure R.toGraphStructure :=
    f_A_ue.elementarilyEquivalent.symm
  obtain ⟨eInf, hcirc_eq⟩ := exists_decomposed_equiv_of_graph_equiv hR_ue hR hgraph_ue_A
  have hA : ModalFormula.frameLogic K R.ultrafilterExtension.ultrafilterExtension =
      ModalFormula.frameLogic K (ultrapowerRel R D₀) :=
    frameLogic_ue_eq_ultrapower_of_decomposed_equiv hR_ue hR eInf hcirc_eq hD₀_inc K
  let _ : (decomposedLang (infDegreeNodes R)).Structure A := structCirc R
  have h4 : ModalFormula.frameLogic K R.ultrafilterExtension =
      ModalFormula.frameLogic K (ultrapowerRel R D₀) :=
    frameLogic_ue_eq_ultrapower_of_decomposed_equiv hR hR
      (Equiv.refl _) (Language.Equiv.refl _ _).toElementaryEmbedding.elementarilyEquivalent
      hD₀_inc K
  exact h4.trans hA.symm

/-- **Corollary 2.13 (`cor`)**: Suppose $\mathcal{A}$ and $\mathcal{B}$ are almost bounded
structures. If $\mathcal{A} \equiv \mathcal{B}$, then
$\Lambda(\mathcal{A}^{\mathrm{ue}}) = \Lambda(\mathcal{B}^{\mathrm{ue}})$. -/
theorem cor_elem_equiv_modal_logic_eq {A : Type u} {B : Type v}
    {R_A : SetRel A A} {R_B : SetRel B B} {d_A d_B : ℕ}
    (hR_A : IsAlmostBoundedWith R_A d_A) (hR_B : IsAlmostBoundedWith R_B d_B)
    [Finite (infDegreeNodes R_A)] [Finite (infDegreeNodes R_B)]
    (heq : @Language.ElementarilyEquivalent Language.graph A B
      R_A.toGraphStructure R_B.toGraphStructure) (K : Type w) :
    ModalFormula.frameLogic K R_A.ultrafilterExtension =
      ModalFormula.frameLogic K R_B.ultrafilterExtension := by
  let R_A' := uliftRel.{u, v} R_A
  let R_B' := uliftRel.{v, u} R_B
  obtain ⟨hR_A', hfin_A'⟩ := uliftRel_isAlmostBoundedWith.{u, v} hR_A
  obtain ⟨hR_B', hfin_B'⟩ := uliftRel_isAlmostBoundedWith.{v, u} hR_B
  have _ : Finite (infDegreeNodes R_A') := hfin_A'
  have _ : Finite (infDegreeNodes R_B') := hfin_B'
  let _ : Language.graph.Structure A := R_A.toGraphStructure
  let _ : Language.graph.Structure B := R_B.toGraphStructure
  let _ : Language.graph.Structure (ULift.{v} A) := R_A'.toGraphStructure
  let _ : Language.graph.Structure (ULift.{u} B) := R_B'.toGraphStructure
  have heq' : @Language.ElementarilyEquivalent Language.graph (ULift.{v} A) (ULift.{u} B)
      R_A'.toGraphStructure R_B'.toGraphStructure :=
    ((uliftGraphEquiv.{u, v} R_A).symm.toElementaryEmbedding.elementarilyEquivalent.trans
      heq).trans (uliftGraphEquiv.{v, u} R_B).toElementaryEmbedding.elementarilyEquivalent
  obtain ⟨eInf, hcirc_eq⟩ := exists_decomposed_equiv_of_graph_equiv hR_A' hR_B' heq'
  obtain ⟨I₀, D₀, hD₀_reg⟩ := exists_isRegularUltrafilter (ℵ₀ : Cardinal.{max u v})
  have hD₀_inc : IsAlephOneIncomplete D₀ := hD₀_reg.isAlephOneIncomplete le_rfl
  have h1 := frameLogic_ue_eq_ultrapower_of_decomposed_equiv hR_A' hR_B' eInf hcirc_eq hD₀_inc K
  let _ : (decomposedLang (infDegreeNodes R_B')).Structure (ULift.{u} B) := structCirc R_B'
  have h2 := frameLogic_ue_eq_ultrapower_of_decomposed_equiv hR_B' hR_B'
    (Equiv.refl _) (Language.Equiv.refl _ _).toElementaryEmbedding.elementarilyEquivalent
    hD₀_inc K
  rw [← frameLogic_uliftRel_ue_eq.{u, v} R_A K, ← frameLogic_uliftRel_ue_eq.{v, u} R_B K]
  exact h1.trans h2.symm

end ModalLogicEquality

end Papers.arxiv_2502_09451
