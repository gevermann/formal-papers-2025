module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.DynamicForestSpecs
import Mathlib.Data.Finset.Card


/-!
# Reducing Dynamic Cut-Edge Spanning Forest (DCS) to Dynamic MSF (`lemma:reducetoMSF`, Part 2)

This module proves Part 2 of Lemma `lemma:reducetoMSF` (Section 3.1, lines 292–295; Appendix B,
lines 684–696) of `main.tex` unconditionally under standard Lean
axioms, together with a general amortized potential-lifting theorem `module_amortized_lift` for
`Cslib.DataStructure.Module`.

## Main definitions

* `liftPotential`: minimum lower-layer potential over all witnesses of `(M.realize R).rep s c`.
* `dcsBackendSpec`, `dcsBackendRep`, `dcsModuleOfMSF`: semantic
  `Module (dcsSpec n) (dcsBackendSpec n)` reducing DCS to dynamic MSF plus two Sleator–Tarjan
  dynamic trees and one Euler-tour tree, using at most 2 MSF operations and 10 tree operations
  per DCS operation.

## Main results

* `module_amortized_lift`: lifts any lower-layer `Amortized` certificate through a semantic
  `Module D E` into a native `Amortized` certificate on `M.realize R`.
* `dcsModuleOfMSF_cost_le`: every DCS operation executes at most `2 * U_MSF + 10 * U_Tree` cost.
* `dcsModuleOfMSF_bound`, `dcsModuleOfMSF_amortized`: Lemma `lemma:reducetoMSF` (Part 2), both
  worst-case and amortized.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.DataStructure

/-- Minimum lower-layer potential over all lower states witnessing `(M.realize R).rep s c`. -/
noncomputable def liftPotential {D E : StateTransitionSpec.{0, 0, 0}}
    {C τ : Type} {exec : Execution E C τ}
    (M : Module D E) (R : StateTransitionImpl E exec)
    (Φ : E.State → C → ℕ) (s : D.State) (c : C) : ℕ :=
  sInf { k : ℕ | ∃ e, M.rep s e ∧ R.rep e c ∧ k = Φ e c }

/-- `liftPotential` is bounded above by the lower-layer potential of any witnessing state. -/
theorem liftPotential_le {D E : StateTransitionSpec.{0, 0, 0}}
    {C τ : Type} {exec : Execution E C τ}
    (M : Module D E) (R : StateTransitionImpl E exec)
    (Φ : E.State → C → ℕ) {s : D.State} {e : E.State} {c : C}
    (hM : M.rep s e) (hR : R.rep e c) :
    liftPotential M R Φ s c ≤ Φ e c :=
  Nat.sInf_le ⟨e, hM, hR, rfl⟩

/-- Any represented state `(s, c)` admits a lower-layer witness attaining `liftPotential`. -/
theorem liftPotential_exists_witness {D E : StateTransitionSpec.{0, 0, 0}}
    {C τ : Type} {exec : Execution E C τ}
    (M : Module D E) (R : StateTransitionImpl E exec)
    (Φ : E.State → C → ℕ) {s : D.State} {c : C}
    (hr : (M.realize R).rep s c) :
    ∃ e, M.rep s e ∧ R.rep e c ∧ liftPotential M R Φ s c = Φ e c := by
  have hne : { k : ℕ | ∃ e, M.rep s e ∧ R.rep e c ∧ k = Φ e c }.Nonempty := by
    obtain ⟨e, hM, hR⟩ := hr
    exact ⟨Φ e c, e, hM, hR, rfl⟩
  exact Nat.sInf_mem hne

/-- Lifting a lower-layer `Amortized` certificate through any semantic `Module D E` to a native
`Amortized` certificate on `M.realize R`. -/
theorem module_amortized_lift {D E : StateTransitionSpec.{0, 0, 0}}
    {C τ : Type} {exec : Execution E C τ}
    (M : Module D E) (R : StateTransitionImpl E exec)
    {weight : τ → ℕ} {Φ : E.State → C → ℕ} {lowerCharge : E.State → E.Op → ℕ}
    (A : Amortized R weight Φ lowerCharge)
    (budget : D.State → D.Op → ℕ)
    (hbudget : ∀ {s e} (o : D.Op) {a : D.Result o} {e' tr}, M.rep s e → D.valid s o →
      E.ClientRun e (M.methods o) a e' tr →
        E.totalCostTranscript lowerCharge e tr ≤ budget s o) :
    Amortized (M.realize R) (total weight) (liftPotential M R Φ) budget where
  step {s c o a c' ts} hr hv hm := by
    have hne : { k : ℕ | ∃ e, M.rep s e ∧ R.rep e c ∧ k = Φ e c }.Nonempty := by
      obtain ⟨e, hM, hR⟩ := hr
      exact ⟨Φ e c, e, hM, hR, rfl⟩
    obtain ⟨e₀, hM₀, hR₀, hΦ₀⟩ := Nat.sInf_mem hne
    obtain ⟨e₁, tr₁, hrun₁, hR₁, _, hpot₁⟩ := A.demonic hR₀ (M.valid o hM₀ hv) hm
    obtain ⟨s₁, hstep₁, hM₁⟩ := M.correct o hM₀ hv hrun₁
    have hbud := hbudget o hM₀ hv hrun₁
    have hle : liftPotential M R Φ s₁ c' ≤ Φ e₁ c' :=
      Nat.sInf_le ⟨e₁, hM₁, hR₁, rfl⟩
    refine ⟨s₁, hstep₁, ⟨e₁, hM₁, hR₁⟩, ?_⟩
    change total weight ts + liftPotential M R Φ s₁ c' ≤
      budget s o + sInf { k : ℕ | ∃ e, M.rep s e ∧ R.rep e c ∧ k = Φ e c }
    rw [hΦ₀]
    omega

/-! ### Part 2 of Lemma `lemma:reducetoMSF`: Reducing DCS to Dynamic MSF + ST + ET -/

section DCStoMSF

/-- Combined lower specification for DCS (Appendix B, lines 684–695):
`(MSF on F', (ST on F', (ST on F, ET on F')))`. -/
@[expose] def dcsBackendSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  specProd (msfSpec n)
    (specProd (dynamicTreeSpec n)
      (specProd (dynamicTreeSpec n) (eulerTourSpec n)))

private theorem dcsBackendSpec_valid_st'_link {n : ℕ} (st : (dcsBackendSpec n).State)
    (e : Sym2 (Fin n)) (w : ℕ) :
    (dcsBackendSpec n).valid st (.inr (.inl (.link e w))) ↔
      ¬e.IsDiag ∧ e ∉ st.2.1.forest ∧
      ¬Joins id (st.2.1.forest : Set (Sym2 (Fin n)))
        (edgeEndpoints e).1 (edgeEndpoints e).2 := Iff.rfl

private theorem dcsBackendSpec_valid_stf_link {n : ℕ} (st : (dcsBackendSpec n).State)
    (e : Sym2 (Fin n)) (w : ℕ) :
    (dcsBackendSpec n).valid st (.inr (.inr (.inl (.link e w)))) ↔
      ¬e.IsDiag ∧ e ∉ st.2.2.1.forest ∧
      ¬Joins id (st.2.2.1.forest : Set (Sym2 (Fin n)))
        (edgeEndpoints e).1 (edgeEndpoints e).2 := Iff.rfl

private theorem dcsBackendSpec_valid_et'_link {n : ℕ} (st : (dcsBackendSpec n).State)
    (e : Sym2 (Fin n)) (w : ℕ) :
    (dcsBackendSpec n).valid st (.inr (.inr (.inr (.link e w)))) ↔
      ¬e.IsDiag ∧ e ∉ st.2.2.2.forest ∧
      ¬Joins id (st.2.2.2.forest : Set (Sym2 (Fin n)))
        (edgeEndpoints e).1 (edgeEndpoints e).2 := Iff.rfl

private theorem dcsBackendSpec_valid_et'_cut {n : ℕ} (st : (dcsBackendSpec n).State)
    (e : Sym2 (Fin n)) :
    (dcsBackendSpec n).valid st (.inr (.inr (.inr (.cut e)))) ↔ e ∈ st.2.2.2.forest := Iff.rfl

/-- Call an operation on the MSF component of `dcsBackendSpec n`. -/
@[expose] def callMSF {n : ℕ} (o : MSFOp n) : (dcsBackendSpec n).Client o.Result :=
  (dcsBackendSpec n).call (.inl o)

/-- Direct `ST(F')` call helper. -/
@[expose] def callST' {n : ℕ} (o : DynamicTreeOp n) : (dcsBackendSpec n).Client o.Result :=
  (dcsBackendSpec n).call (.inr (.inl o))

/-- Direct `ST(F)` call helper. -/
@[expose] def callSTF {n : ℕ} (o : DynamicTreeOp n) : (dcsBackendSpec n).Client o.Result :=
  (dcsBackendSpec n).call (.inr (.inr (.inl o)))

/-- Direct `ET(F')` call helper. -/
@[expose] def callETF' {n : ℕ} (o : EulerTourOp n) : (dcsBackendSpec n).Client o.Result :=
  (dcsBackendSpec n).call (.inr (.inr (.inr o)))

/-- Insert edge `(e, w)` into MSF and mirror any 1-edge diff on `ST(F')` and `ET(F')`. -/
@[expose] def syncMSFInsert {n : ℕ} (e : Sym2 (Fin n)) (w : ℕ) :
    (dcsBackendSpec n).Client Unit := do
  let res ← callMSF (.insert e w)
  match res with
  | (none, false) => pure ()
  | (none, true) =>
      let _ ← callST' (.link e w)
      callETF' (.link e w)
  | (some e', true) =>
      let _ ← callST' (.cutIfMem e')
      let _ ← callETF' (.cut e')
      let _ ← callST' (.link e w)
      callETF' (.link e w)
  | (some _, false) => pure ()

/-- Delete edge `e` from MSF and mirror any 1-edge diff on `ST(F')` and `ET(F')`. -/
@[expose] def syncMSFDelete {n : ℕ} (e : Sym2 (Fin n)) :
    (dcsBackendSpec n).Client Unit := do
  let res ← callMSF (.delete e)
  match res with
  | (false, _) => pure ()
  | (true, none) =>
      let _ ← callST' (.cutIfMem e)
      callETF' (.cut e)
  | (true, some (e', w')) =>
      let _ ← callST' (.cutIfMem e)
      let _ ← callETF' (.cut e)
      let _ ← callST' (.link e' w')
      callETF' (.link e' w')

/-- Method bodies reducing `dcsSpec n` to `dcsBackendSpec n` (Appendix B, lines 690–695). -/
@[expose] def dcsOfMSFMethods (n : ℕ) : Methods (dcsSpec n) (dcsBackendSpec n)
  | .insertG e => syncMSFInsert e 1
  | .insertF e => do
      let p := edgeEndpoints e
      let same : Bool ← callSTF (.connected p.1 p.2)
      if same then
        pure false
      else
        let _ ← callSTF (.link e 0)
        let _ ← syncMSFDelete e
        let _ ← syncMSFInsert e 0
        pure true
  | .deleteG e => do
      let _ ← callSTF (.cutIfMem e)
      syncMSFDelete e
  | .deleteF e => do
      let wasInF : Bool ← callSTF (.cutIfMem e)
      if wasInF then
        let _ ← syncMSFDelete e
        let _ ← syncMSFInsert e 1
        pure true
      else
        pure false
  | .findCutEdge v => do
      let szF : ℕ ← callSTF (.compSize v)
      let szF' : ℕ ← callST' (.compSize v)
      match szF == szF' with
      | true => pure none
      | false =>
          let e'? : Option (Sym2 (Fin n)) ← callETF' (.maxWeightEdgeInComp v)
          match e'? with
          | none => pure none
          | some e' =>
              let p := edgeEndpoints e'
              let hx : Bool ← callSTF (.connected v p.1)
              if hx then
                pure (some e')
              else
                let hy : Bool ← callSTF (.connected v p.2)
                if hy then
                  pure (some e')
                else
                  callST' (.maxEdgeClosest v p.1)

/-- Invariants (1)–(3) of Appendix B (`main.tex:684–689`) linking `DCSState n` with the four
backend components `(msf, (stF', (stF, etF')))`. -/
def dcsBackendRep {n : ℕ} (s : DCSState n) (e : (dcsBackendSpec n).State) : Prop :=
  let msf := e.1
  let stF' := e.2.1
  let stF := e.2.2.1
  let etF' := e.2.2.2
  msf.edges = s.edges ∧
  (∀ g ∈ s.edges, msf.wt g = 0 ∨ msf.wt g = 1) ∧
  (∀ g ∈ s.edges, msf.wt g = 0 ↔ g ∈ s.forest) ∧
  stF'.forest = msf.forest ∧
  (∀ g ∈ msf.forest, stF'.wt g = msf.wt g) ∧
  stF.forest = s.forest ∧
  etF'.forest = msf.forest ∧
  (∀ g ∈ msf.forest, etF'.wt g = msf.wt g)

/-- Invariant (3) (`s.forest ⊆ msf.forest`) follows automatically from `dcsBackendRep`. -/
theorem dcsBackendRep_forest_subset {n : ℕ} {s : DCSState n} {e : (dcsBackendSpec n).State}
    (hr : dcsBackendRep s e) : s.forest ⊆ e.1.forest := by
  obtain ⟨hE, _, hwt0, _, _, _, _, _⟩ := hr
  exact subset_msf_of_zero_weight (hE.symm ▸ s.forest_subset) s.acyclic
    (fun g hg => hwt0 g (hE ▸ hg)) e.1.spanning e.1.minimal

/-- Helper: `syncMSFInsert e w` is demonically valid and preserves exact mirroring of `F'` in
`ST(F')` and `ET(F')` while leaving `ST(F)` untouched. -/
private theorem syncMSFInsert_valid_and_post {n : ℕ} {e₀ : (dcsBackendSpec n).State}
    {edge : Sym2 (Fin n)} {w : ℕ}
    (hnd : ¬edge.IsDiag) (hnot : edge ∉ e₀.1.edges)
    (hST' : e₀.2.1.forest = e₀.1.forest ∧ ∀ g ∈ e₀.1.forest, e₀.2.1.wt g = e₀.1.wt g)
    (hET' : e₀.2.2.2.forest = e₀.1.forest ∧ ∀ g ∈ e₀.1.forest, e₀.2.2.2.wt g = e₀.1.wt g) :
    (dcsBackendSpec n).DemonicValid e₀ (syncMSFInsert edge w) ∧
    ∀ {a e₁ tr}, (dcsBackendSpec n).ClientRun e₀ (syncMSFInsert edge w) a e₁ tr →
      e₁.1.edges = Insert.insert edge e₀.1.edges ∧
      e₁.1.wt = Function.update e₀.1.wt edge w ∧
      e₁.2.1.forest = e₁.1.forest ∧ (∀ g ∈ e₁.1.forest, e₁.2.1.wt g = e₁.1.wt g) ∧
      e₁.2.2.1 = e₀.2.2.1 ∧
      e₁.2.2.2.forest = e₁.1.forest ∧ (∀ g ∈ e₁.1.forest, e₁.2.2.2.wt g = e₁.1.wt g) := by
  constructor
  · dsimp only [syncMSFInsert, callMSF]
    refine .liftBind _ _ ⟨hnd, hnot⟩ fun e₁ res ⟨hstM, heqR⟩ => ?_
    rcases res with ⟨ev?, added⟩
    cases ev? with
    | none =>
      cases added with
      | false => exact .pure _ _
      | true =>
        obtain ⟨hE1, hwt1, hF1⟩ := hstM
        have he_not_F : edge ∉ e₀.1.forest := fun hm => hnot (e₀.1.spanning.subset hm)
        have hsep : ¬Joins id (e₀.1.forest : Set _)
            (edgeEndpoints edge).1 (edgeEndpoints edge).2 := by
          have hacyc := (isAcyclic_iff.mp e₁.1.spanning.isAcyclic) edge
            (hF1 ▸ Finset.mem_insert_self edge _) _ _ (edgeEndpoints_mk edge).symm
          have hsub : (e₀.1.forest : Set (Sym2 (Fin n))) ⊆
              (e₁.1.forest : Set (Sym2 (Fin n))) \ {edge} := fun g hg =>
            ⟨hF1 ▸ Finset.mem_insert_of_mem hg, fun h => he_not_F (h ▸ hg)⟩
          exact fun hj => hacyc (hj.mono hsub)
        refine .liftBind _ _ ?_ fun e₂ _ ⟨he2M, he2ST', he2R⟩ => ?_
        · rw [dcsBackendSpec_valid_st'_link, heqR, hST'.1]; exact ⟨hnd, he_not_F, hsep⟩
        · refine .liftBind _ _ ?_ fun _ _ _ => .pure _ _
          rw [dcsBackendSpec_valid_et'_link, he2R, heqR, hET'.1]; exact ⟨hnd, he_not_F, hsep⟩
    | some ev =>
      cases added with
      | false => exact False.elim hstM.2.2
      | true =>
        obtain ⟨hE1, hwt1, hevF, hF1⟩ := hstM
        have he_not_Fer : edge ∉ e₀.1.forest.erase ev := fun hm =>
          hnot (e₀.1.spanning.subset (Finset.mem_of_mem_erase hm))
        have hsep : ¬Joins id ((e₀.1.forest.erase ev : Finset _) : Set _)
            (edgeEndpoints edge).1 (edgeEndpoints edge).2 := by
          have hacyc := (isAcyclic_iff.mp e₁.1.spanning.isAcyclic) edge
            (hF1 ▸ Finset.mem_insert_self edge _) _ _ (edgeEndpoints_mk edge).symm
          have hsub : ((e₀.1.forest.erase ev : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
              (e₁.1.forest : Set (Sym2 (Fin n))) \ {edge} := fun g hg =>
            ⟨hF1 ▸ Finset.mem_insert_of_mem (Finset.mem_coe.mp hg),
              fun h => he_not_Fer (h ▸ Finset.mem_coe.mp hg)⟩
          exact fun hj => hacyc (hj.mono hsub)
        refine .liftBind _ _ trivial fun e₂ _ ⟨he2M, he2ST', he2R⟩ => ?_
        refine .liftBind _ _ ?_ fun e₃ _ ⟨he3M, he3ST', he3STF, he3ET'⟩ => ?_
        · rw [dcsBackendSpec_valid_et'_cut, he2R, heqR, hET'.1]; exact hevF
        · have he2ST'_F : e₂.2.1.forest = e₀.1.forest.erase ev :=
            (he2ST'.2.1 (by rw [heqR, hST'.1]; exact hevF)).2.trans (by rw [heqR, hST'.1])
          refine .liftBind _ _ ?_ fun e₄ _ ⟨he4M, he4ST', he4R⟩ => ?_
          · rw [dcsBackendSpec_valid_st'_link, he3ST', he2ST'_F]; exact ⟨hnd, he_not_Fer, hsep⟩
          · refine .liftBind _ _ ?_ fun _ _ _ => .pure _ _
            rw [dcsBackendSpec_valid_et'_link, he4R, he3ET'.1, he2R, heqR, hET'.1]
            exact ⟨hnd, he_not_Fer, hsep⟩
  · intro a e₁ tr hrun
    dsimp only [syncMSFInsert, callMSF] at hrun
    cases hrun with
    | liftBind _ _ res _ hstM hrun₁ =>
      obtain ⟨hstM, heqR⟩ := hstM
      rcases res with ⟨ev?, added⟩
      cases ev? with
      | none =>
        cases added with
        | false =>
          cases hrun₁
          obtain ⟨hE1, hwt1, hF1⟩ := hstM
          refine ⟨hE1, hwt1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [heqR, hST'.1, hF1]
          · intro g hg
            have hg0 : g ∈ e₀.1.forest := hF1 ▸ hg
            have hne : g ≠ edge := fun h => hnot (h ▸ e₀.1.spanning.subset hg0)
            rw [heqR, hST'.2 g hg0, hwt1, Function.update_of_ne hne]
          · rw [heqR]
          · rw [heqR, hET'.1, hF1]
          · intro g hg
            have hg0 : g ∈ e₀.1.forest := hF1 ▸ hg
            have hne : g ≠ edge := fun h => hnot (h ▸ e₀.1.spanning.subset hg0)
            rw [heqR, hET'.2 g hg0, hwt1, Function.update_of_ne hne]
        | true =>
          cases hrun₁ with
          | liftBind _ _ _ _ hst2 hrun2 =>
            cases hrun2 with
            | liftBind _ _ _ _ hst3 hrun3 =>
              cases hrun3
              obtain ⟨hE1, hwt1, hF1⟩ := hstM
              obtain ⟨he2M, he2ST', he2R⟩ := hst2
              obtain ⟨he3M, he3ST', he3STF, he3ET'⟩ := hst3
              refine ⟨by rw [he3M, he2M, hE1], by rw [he3M, he2M, hwt1], ?_, ?_, ?_, ?_, ?_⟩
              · rw [he3ST', he2ST'.1, heqR, hST'.1, he3M, he2M, hF1]
              · intro g hg
                rw [he3M, he2M, hF1] at hg
                rw [he3ST', he2ST'.2, he3M, he2M, hwt1]
                by_cases hge : g = edge
                · subst hge; simp
                · have hg0 : g ∈ e₀.1.forest := (Finset.mem_insert.mp hg).resolve_left hge
                  rw [Function.update_of_ne hge, Function.update_of_ne hge, heqR, hST'.2 g hg0]
              · rw [he3STF, he2R, heqR]
              · rw [he3ET'.1, he2R, heqR, hET'.1, he3M, he2M, hF1]
              · intro g hg
                rw [he3M, he2M, hF1] at hg
                rw [he3ET'.2, he3M, he2M, hwt1]
                by_cases hge : g = edge
                · subst hge; simp
                · have hg0 : g ∈ e₀.1.forest := (Finset.mem_insert.mp hg).resolve_left hge
                  rw [Function.update_of_ne hge, Function.update_of_ne hge, he2R, heqR,
                    hET'.2 g hg0]
      | some ev =>
        cases added with
        | false => exact False.elim hstM.2.2
        | true =>
          cases hrun₁ with
          | liftBind _ _ _ _ hst2 hrun2 =>
            cases hrun2 with
            | liftBind _ _ _ _ hst3 hrun3 =>
              cases hrun3 with
              | liftBind _ _ _ _ hst4 hrun4 =>
                cases hrun4 with
                | liftBind _ _ _ _ hst5 hrun5 =>
                  cases hrun5
                  obtain ⟨hE1, hwt1, hevF, hF1⟩ := hstM
                  obtain ⟨he2M, he2ST', he2R⟩ := hst2
                  obtain ⟨he3M, he3ST', he3STF, he3ET'⟩ := hst3
                  obtain ⟨he4M, he4ST', he4R⟩ := hst4
                  obtain ⟨he5M, he5ST', he5STF, he5ET'⟩ := hst5
                  have he2F : _ = e₀.1.forest.erase ev :=
                    (he2ST'.2.1 (by rw [heqR, hST'.1]; exact hevF)).2.trans (by rw [heqR, hST'.1])
                  refine ⟨by rw [he5M, he4M, he3M, he2M, hE1],
                    by rw [he5M, he4M, he3M, he2M, hwt1], ?_, ?_, ?_, ?_, ?_⟩
                  · rw [he5ST', he4ST'.1, he3ST', he2F, he5M, he4M, he3M, he2M, hF1]
                  · intro g hg
                    rw [he5M, he4M, he3M, he2M, hF1] at hg
                    rw [he5ST', he4ST'.2, he5M, he4M, he3M, he2M, hwt1]
                    by_cases hge : g = edge
                    · subst hge; simp
                    · have hg0 : g ∈ e₀.1.forest :=
                        Finset.mem_of_mem_erase ((Finset.mem_insert.mp hg).resolve_left hge)
                      rw [Function.update_of_ne hge, Function.update_of_ne hge,
                        he3ST', he2ST'.1, heqR, hST'.2 g hg0]
                  · rw [he5STF, he4R, he3STF, he2R, heqR]
                  · rw [he5ET'.1, he4R, he3ET'.1, he2R, heqR, hET'.1,
                      he5M, he4M, he3M, he2M, hF1]
                  · intro g hg
                    rw [he5M, he4M, he3M, he2M, hF1] at hg
                    rw [he5ET'.2, he5M, he4M, he3M, he2M, hwt1]
                    by_cases hge : g = edge
                    · subst hge; simp
                    · have hg0 : g ∈ e₀.1.forest :=
                        Finset.mem_of_mem_erase ((Finset.mem_insert.mp hg).resolve_left hge)
                      rw [Function.update_of_ne hge, Function.update_of_ne hge,
                        he4R, he3ET'.2, he2R, heqR, hET'.2 g hg0]

/-- Helper: `syncMSFDelete edge` is demonically valid and preserves exact mirroring of `F'` in
`ST(F')` and `ET(F')` while leaving `ST(F)` untouched. -/
private theorem syncMSFDelete_valid_and_post {n : ℕ} {e₀ : (dcsBackendSpec n).State}
    {edge : Sym2 (Fin n)} (hmem : edge ∈ e₀.1.edges)
    (hST' : e₀.2.1.forest = e₀.1.forest ∧ ∀ g ∈ e₀.1.forest, e₀.2.1.wt g = e₀.1.wt g)
    (hET' : e₀.2.2.2.forest = e₀.1.forest ∧ ∀ g ∈ e₀.1.forest, e₀.2.2.2.wt g = e₀.1.wt g) :
    (dcsBackendSpec n).DemonicValid e₀ (syncMSFDelete edge) ∧
    ∀ {a e₁ tr}, (dcsBackendSpec n).ClientRun e₀ (syncMSFDelete edge) a e₁ tr →
      e₁.1.edges = e₀.1.edges.erase edge ∧
      e₁.1.wt = e₀.1.wt ∧
      e₁.2.1.forest = e₁.1.forest ∧ (∀ g ∈ e₁.1.forest, e₁.2.1.wt g = e₁.1.wt g) ∧
      e₁.2.2.1 = e₀.2.2.1 ∧
      e₁.2.2.2.forest = e₁.1.forest ∧ (∀ g ∈ e₁.1.forest, e₁.2.2.2.wt g = e₁.1.wt g) := by
  constructor
  · dsimp only [syncMSFDelete, callMSF]
    refine .liftBind _ _ hmem fun e₁ res ⟨hstM, heqR⟩ => ?_
    rcases res with ⟨wasInF, rep?⟩
    cases wasInF with
    | false => exact .pure _ _
    | true =>
      cases rep? with
      | none =>
        obtain ⟨hE1, hwt1, heF, hF1⟩ := hstM
        refine .liftBind _ _ trivial fun e₂ _ ⟨he2M, he2ST', he2R⟩ => ?_
        refine .liftBind _ _ ?_ fun _ _ _ => .pure _ _
        rw [dcsBackendSpec_valid_et'_cut, he2R, heqR, hET'.1]; exact heF
      | some rw' =>
        rcases rw' with ⟨rep, w'⟩
        obtain ⟨hE1, hwt1, heF, hrepG, hrep_notF, hw', hF1⟩ := hstM
        have hrep_nd : ¬rep.IsDiag := e₀.1.loopless rep (Finset.mem_of_mem_erase hrepG)
        have hrep_not_Fer : rep ∉ e₀.1.forest.erase edge := fun hm =>
          hrep_notF (Finset.mem_of_mem_erase hm)
        have hsep : ¬Joins id ((e₀.1.forest.erase edge : Finset _) : Set _)
            (edgeEndpoints rep).1 (edgeEndpoints rep).2 := by
          have hacyc := (isAcyclic_iff.mp e₁.1.spanning.isAcyclic) rep
            (hF1 ▸ Finset.mem_insert_self rep _) _ _ (edgeEndpoints_mk rep).symm
          have hsub : ((e₀.1.forest.erase edge : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
              (e₁.1.forest : Set (Sym2 (Fin n))) \ {rep} := fun g hg =>
            ⟨hF1 ▸ Finset.mem_insert_of_mem (Finset.mem_coe.mp hg),
              fun h => hrep_not_Fer (h ▸ Finset.mem_coe.mp hg)⟩
          exact fun hj => hacyc (hj.mono hsub)
        refine .liftBind _ _ trivial fun e₂ _ ⟨he2M, he2ST', he2R⟩ => ?_
        refine .liftBind _ _ ?_ fun e₃ _ ⟨he3M, he3ST', he3STF, he3ET'⟩ => ?_
        · rw [dcsBackendSpec_valid_et'_cut, he2R, heqR, hET'.1]; exact heF
        · have he2ST'_F : e₂.2.1.forest = e₀.1.forest.erase edge :=
            (he2ST'.2.1 (by rw [heqR, hST'.1]; exact heF)).2.trans (by rw [heqR, hST'.1])
          refine .liftBind _ _ ?_ fun e₄ _ ⟨he4M, he4ST', he4R⟩ => ?_
          · rw [dcsBackendSpec_valid_st'_link, he3ST', he2ST'_F]
            exact ⟨hrep_nd, hrep_not_Fer, hsep⟩
          · refine .liftBind _ _ ?_ fun _ _ _ => .pure _ _
            rw [dcsBackendSpec_valid_et'_link, he4R, he3ET'.1, he2R, heqR, hET'.1]
            exact ⟨hrep_nd, hrep_not_Fer, hsep⟩
  · intro a e₁ tr hrun
    dsimp only [syncMSFDelete, callMSF] at hrun
    cases hrun with
    | liftBind _ _ res _ hstM hrun₁ =>
      obtain ⟨hstM, heqR⟩ := hstM
      rcases res with ⟨wasInF, rep?⟩
      cases wasInF with
      | false =>
        cases rep? with
        | none =>
          cases hrun₁
          obtain ⟨hE1, hwt1, _, hF1⟩ := hstM
          refine ⟨hE1, hwt1, by rw [heqR, hST'.1, hF1], ?_, by rw [heqR],
            by rw [heqR, hET'.1, hF1], ?_⟩
          · intro g hg; rw [heqR, hwt1, hST'.2 g (hF1 ▸ hg)]
          · intro g hg; rw [heqR, hwt1, hET'.2 g (hF1 ▸ hg)]
        | some _ => exact False.elim hstM.2.2
      | true =>
        cases rep? with
        | none =>
          cases hrun₁ with
          | liftBind _ _ _ _ hst2 hrun2 =>
            cases hrun2 with
            | liftBind _ _ _ _ hst3 hrun3 =>
              cases hrun3
              obtain ⟨hE1, hwt1, heF, hF1⟩ := hstM
              obtain ⟨he2M, he2ST', he2R⟩ := hst2
              obtain ⟨he3M, he3ST', he3STF, he3ET'⟩ := hst3
              have he2F : _ = e₀.1.forest.erase edge :=
                (he2ST'.2.1 (by rw [heqR, hST'.1]; exact heF)).2.trans (by rw [heqR, hST'.1])
              refine ⟨by rw [he3M, he2M, hE1], by rw [he3M, he2M, hwt1],
                by rw [he3ST', he2F, he3M, he2M, hF1], ?_, by rw [he3STF, he2R, heqR],
                by rw [he3ET'.1, he2R, heqR, hET'.1, he3M, he2M, hF1], ?_⟩
              · intro g hg
                rw [he3M, he2M, hF1] at hg
                rw [he3ST', he2ST'.1, heqR, he3M, he2M, hwt1,
                  hST'.2 g (Finset.mem_of_mem_erase hg)]
              · intro g hg
                rw [he3M, he2M, hF1] at hg
                rw [he3ET'.2, he2R, heqR, he3M, he2M, hwt1,
                  hET'.2 g (Finset.mem_of_mem_erase hg)]
        | some rw' =>
          rcases rw' with ⟨rep, w'⟩
          cases hrun₁ with
          | liftBind _ _ _ _ hst2 hrun2 =>
            cases hrun2 with
            | liftBind _ _ _ _ hst3 hrun3 =>
              cases hrun3 with
              | liftBind _ _ _ _ hst4 hrun4 =>
                cases hrun4 with
                | liftBind _ _ _ _ hst5 hrun5 =>
                  cases hrun5
                  obtain ⟨hE1, hwt1, heF, _, _, hw', hF1⟩ := hstM
                  obtain ⟨he2M, he2ST', he2R⟩ := hst2
                  obtain ⟨he3M, he3ST', he3STF, he3ET'⟩ := hst3
                  obtain ⟨he4M, he4ST', he4R⟩ := hst4
                  obtain ⟨he5M, he5ST', he5STF, he5ET'⟩ := hst5
                  have he2F : _ = e₀.1.forest.erase edge :=
                    (he2ST'.2.1 (by rw [heqR, hST'.1]; exact heF)).2.trans (by rw [heqR, hST'.1])
                  refine ⟨by rw [he5M, he4M, he3M, he2M, hE1],
                    by rw [he5M, he4M, he3M, he2M, hwt1],
                    by rw [he5ST', he4ST'.1, he3ST', he2F, he5M, he4M, he3M, he2M, hF1], ?_,
                    by rw [he5STF, he4R, he3STF, he2R, heqR],
                    by rw [he5ET'.1, he4R, he3ET'.1, he2R, heqR, hET'.1,
                      he5M, he4M, he3M, he2M, hF1], ?_⟩
                  · intro g hg
                    rw [he5M, he4M, he3M, he2M, hF1] at hg
                    rw [he5ST', he4ST'.2, he5M, he4M, he3M, he2M, hwt1]
                    by_cases hgr : g = rep
                    · subst hgr; rw [Function.update_self, hw']
                    · have hg0 : g ∈ e₀.1.forest :=
                        Finset.mem_of_mem_erase ((Finset.mem_insert.mp hg).resolve_left hgr)
                      rw [Function.update_of_ne hgr, he3ST', he2ST'.1, heqR, hST'.2 g hg0]
                  · intro g hg
                    rw [he5M, he4M, he3M, he2M, hF1] at hg
                    rw [he5ET'.2, he5M, he4M, he3M, he2M, hwt1]
                    by_cases hgr : g = rep
                    · subst hgr; rw [Function.update_self, hw']
                    · have hg0 : g ∈ e₀.1.forest :=
                        Finset.mem_of_mem_erase ((Finset.mem_insert.mp hg).resolve_left hgr)
                      rw [Function.update_of_ne hgr, he4R, he3ET'.2, he2R, heqR, hET'.2 g hg0]

/-- **Lemma `lemma:reducetoMSF` (Part 2, Semantic Module)**: `dcsSpec n` reduces to dynamic MSF
plus two Sleator–Tarjan dynamic trees and one Euler-tour tree (`dcsBackendSpec n`). -/
def dcsModuleOfMSF (n : ℕ) : Module (dcsSpec n) (dcsBackendSpec n) where
  methods := dcsOfMSFMethods n
  rep := dcsBackendRep
  valid {s e} o hr hv := by
    obtain ⟨hE, hwt01, hwt0, hST'F, hST'W, hSTF, hET'F, hET'W⟩ := hr
    cases o with
    | insertG edge =>
      exact (syncMSFInsert_valid_and_post hv.1 (hE.symm ▸ hv.2) ⟨hST'F, hST'W⟩ ⟨hET'F, hET'W⟩).1
    | insertF edge =>
      dsimp only [dcsOfMSFMethods, callSTF]
      refine .liftBind _ _ trivial fun e₁ same ⟨he1M, he1ST', he1STF, he1ET'⟩ => ?_
      cases same with
      | true => exact .pure _ _
      | false =>
        have hsep : ¬Joins id (s.forest : Set _) (edgeEndpoints edge).1 (edgeEndpoints edge).2 := by
          intro hj
          have := he1STF.2.mpr (hSTF.symm ▸ hj)
          cases this
        have hedge_not_F : edge ∉ s.forest := fun hm =>
          hsep (Joins.of_mem (Finset.mem_coe.mpr hm) (edgeEndpoints_mk edge).symm)
        have hnd : ¬edge.IsDiag := s.loopless edge hv
        dsimp only [Bool.false_eq_true, ↓reduceIte]
        refine .liftBind _ _ ?_ fun e₂ _ ⟨he2M, he2ST', he2STF, he2ET'⟩ => ?_
        · rw [dcsBackendSpec_valid_stf_link, he1STF.1, hSTF]; exact ⟨hnd, hedge_not_F, hsep⟩
        · have hdel := syncMSFDelete_valid_and_post (e₀ := e₂) (edge := edge)
            (by rw [he2M, he1M, hE]; exact hv)
            ⟨by rw [he2ST', he1ST', he2M, he1M, hST'F],
             fun g hg => by rw [he2ST', he1ST', he2M, he1M]; exact hST'W g (he1M ▸ he2M ▸ hg)⟩
            ⟨by rw [he2ET', he1ET', he2M, he1M, hET'F],
             fun g hg => by rw [he2ET', he1ET', he2M, he1M]; exact hET'W g (he1M ▸ he2M ▸ hg)⟩
          dsimp only [PFunctor.FreeM.bind]
          refine StateTransitionSpec.DemonicValid.bind hdel.1 fun _ e₃ tr₃ hrun₃ => ?_
          obtain ⟨h3E, _, h3ST'F, h3ST'W, _, h3ET'F, h3ET'W⟩ := hdel.2 hrun₃
          have hins := syncMSFInsert_valid_and_post (e₀ := e₃) (edge := edge) (w := 0)
            hnd (by rw [h3E]; exact Finset.notMem_erase edge _)
            ⟨h3ST'F, h3ST'W⟩ ⟨h3ET'F, h3ET'W⟩
          exact StateTransitionSpec.DemonicValid.bind hins.1 fun _ _ _ _ => .pure _ _
    | deleteG edge =>
      dsimp only [dcsOfMSFMethods, callSTF]
      refine .liftBind _ _ trivial fun e₁ _ ⟨he1M, he1ST', _, he1ET'⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      exact (syncMSFDelete_valid_and_post (e₀ := e₁) (edge := edge)
        (by rw [he1M, hE]; exact hv)
        ⟨by rw [he1ST', he1M, hST'F], fun g hg => by rw [he1ST', he1M]; exact hST'W g (he1M ▸ hg)⟩
        ⟨by rw [he1ET', he1M, hET'F], fun g hg => by
          rw [he1ET', he1M]; exact hET'W g (he1M ▸ hg)⟩).1
    | deleteF edge =>
      dsimp only [dcsOfMSFMethods, callSTF]
      refine .liftBind _ _ trivial fun e₁ wasInF ⟨he1M, he1ST', he1STF, he1ET'⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      cases wasInF with
      | false => exact .pure _ _
      | true =>
        have hedgeF : edge ∈ s.forest := by
          by_contra hnot
          have := (he1STF.2.2 (hSTF.symm ▸ hnot)).1
          cases this
        have hedgeG : edge ∈ s.edges := s.forest_subset hedgeF
        have hdel := syncMSFDelete_valid_and_post (e₀ := e₁) (edge := edge)
          (by rw [he1M, hE]; exact hedgeG)
          ⟨by rw [he1ST', he1M, hST'F], fun g hg => by rw [he1ST', he1M]; exact hST'W g (he1M ▸ hg)⟩
          ⟨by rw [he1ET', he1M, hET'F], fun g hg => by rw [he1ET', he1M]; exact hET'W g (he1M ▸ hg)⟩
        refine StateTransitionSpec.DemonicValid.bind hdel.1 fun _ e₂ tr₂ hrun₂ => ?_
        obtain ⟨h2E, _, h2ST'F, h2ST'W, _, h2ET'F, h2ET'W⟩ := hdel.2 hrun₂
        have hins := syncMSFInsert_valid_and_post (e₀ := e₂) (edge := edge) (w := 1)
          (s.loopless edge hedgeG) (by rw [h2E]; exact Finset.notMem_erase edge _)
          ⟨h2ST'F, h2ST'W⟩ ⟨h2ET'F, h2ET'W⟩
        exact StateTransitionSpec.DemonicValid.bind hins.1 fun _ _ _ _ => .pure _ _
    | findCutEdge v =>
      dsimp only [dcsOfMSFMethods, callSTF, callST', callETF']
      refine .liftBind _ _ trivial fun _ szF _ => .liftBind _ _ trivial fun _ szF' _ => ?_
      dsimp only [PFunctor.FreeM.bind]
      change ℕ at szF szF'
      cases (szF == szF') with
      | true => exact .pure _ _
      | false =>
        refine .liftBind _ _ trivial fun _ e'? _ => ?_
        dsimp only [PFunctor.FreeM.bind]
        cases e'? with
        | none => exact .pure _ _
        | some e' =>
          refine .liftBind _ _ trivial fun _ hx _ => ?_
          dsimp only [PFunctor.FreeM.bind]
          cases hx with
          | true => exact .pure _ _
          | false =>
            refine .liftBind _ _ trivial fun _ hy _ => ?_
            dsimp only [PFunctor.FreeM.bind]
            cases hy with
            | true => exact .pure _ _
            | false =>
              exact .liftBind _ _ trivial fun _ _ _ => .pure _ _
  correct {s e} o {a e' tr} hr hv hrun := by
    obtain ⟨hE, hwt01, hwt0, hST'F, hST'W, hSTF, hET'F, hET'W⟩ := hr
    cases o with
    | insertG edge =>
      obtain ⟨he'E, he'wt, he'ST'F, he'ST'W, he'STF, he'ET'F, he'ET'W⟩ :=
        (syncMSFInsert_valid_and_post hv.1 (hE.symm ▸ hv.2)
          ⟨hST'F, hST'W⟩ ⟨hET'F, hET'W⟩).2 hrun
      let s' : DCSState n :=
        ⟨Insert.insert edge s.edges, s.forest,
         fun f hf => (Finset.mem_insert.mp hf).elim (fun h => h ▸ hv.1) (s.loopless f),
         s.forest_subset.trans (Finset.subset_insert edge _), s.acyclic⟩
      refine ⟨s', ⟨rfl, rfl⟩, by rw [he'E, hE], ?_, ?_, he'ST'F, he'ST'W,
        by rw [he'STF, hSTF], he'ET'F, he'ET'W⟩
      · intro g hg
        rw [he'wt]
        by_cases hge : g = edge
        · subst hge; simp
        · rw [Function.update_of_ne hge]
          exact hwt01 g ((Finset.mem_insert.mp hg).resolve_left hge)
      · intro g hg
        rw [he'wt]
        by_cases hge : g = edge
        · subst hge
          have hnotF : g ∉ s.forest := fun hm => hv.2 (s.forest_subset hm)
          simp [s', hnotF]
        · rw [Function.update_of_ne hge]
          exact hwt0 g ((Finset.mem_insert.mp hg).resolve_left hge)
    | insertF edge =>
      dsimp only [dcsOfMSFMethods, callSTF] at hrun
      cases hrun with
      | liftBind _ _ same _ hst1 hrun1 =>
        obtain ⟨he1M, he1ST', he1STF, he1ET'⟩ := hst1
        cases same with
        | true =>
          cases hrun1
          have hj : Joins id (s.forest : Set _) (edgeEndpoints edge).1 (edgeEndpoints edge).2 :=
            hSTF ▸ he1STF.2.mp rfl
          refine ⟨s, ⟨rfl, fun hc => absurd hj hc.2, fun _ => ⟨rfl, rfl⟩⟩,
            by rw [he1M, hE], fun g hg => by rw [he1M]; exact hwt01 g hg,
            fun g hg => by rw [he1M]; exact hwt0 g hg,
            by rw [he1ST', he1M, hST'F],
            fun g hg => by rw [he1ST', he1M]; exact hST'W g (he1M ▸ hg),
            by rw [he1STF.1, hSTF],
            by rw [he1ET', he1M, hET'F],
            fun g hg => by rw [he1ET', he1M]; exact hET'W g (he1M ▸ hg)⟩
        | false =>
          have hsep : ¬Joins id (s.forest : Set _) (edgeEndpoints edge).1 (edgeEndpoints edge).2 :=
            fun hj => by cases (he1STF.2.mpr (hSTF.symm ▸ hj))
          cases hrun1 with
          | liftBind _ _ _ _ hst2 hrun2 =>
            obtain ⟨he2M, he2ST', he2STF, he2ET'⟩ := hst2
            dsimp only [PFunctor.FreeM.bind] at hrun2
            obtain ⟨_, e₃, _, _, hrun3, hrun4, _⟩ :=
              StateTransitionSpec.clientRun_bind_iff.mp hrun2
            obtain ⟨_, e₄, _, _, hrun5, hrun6, _⟩ :=
              StateTransitionSpec.clientRun_bind_iff.mp hrun4
            cases hrun6
            have hdel := (syncMSFDelete_valid_and_post (e₀ := _) (edge := edge)
              (by rw [he2M, he1M, hE]; exact hv)
              ⟨by rw [he2ST', he1ST', he2M, he1M, hST'F],
               fun g hg => by rw [he2ST', he1ST', he2M, he1M]; exact hST'W g (he1M ▸ he2M ▸ hg)⟩
              ⟨by rw [he2ET', he1ET', he2M, he1M, hET'F], fun g hg => by
                rw [he2ET', he1ET', he2M, he1M]; exact hET'W g (he1M ▸ he2M ▸ hg)⟩).2 hrun3
            obtain ⟨h3E, h3wt, h3ST'F, h3ST'W, h3STF, h3ET'F, h3ET'W⟩ := hdel
            have hins := (syncMSFInsert_valid_and_post (e₀ := e₃) (edge := edge) (w := 0)
              (s.loopless edge hv) (by rw [h3E]; exact Finset.notMem_erase edge _)
              ⟨h3ST'F, h3ST'W⟩ ⟨h3ET'F, h3ET'W⟩).2 hrun5
            obtain ⟨h4E, h4wt, h4ST'F, h4ST'W, h4STF, h4ET'F, h4ET'W⟩ := hins
            let s' : DCSState n :=
              ⟨s.edges, Insert.insert edge s.forest, s.loopless,
               Finset.insert_subset hv s.forest_subset,
               isAcyclic_insert_of_not_joins s.acyclic (edgeEndpoints_mk edge).symm hsep⟩
            have h4E_eq : e'.1.edges = s.edges := by
              rw [h4E, h3E, he2M, he1M, hE, Finset.insert_erase hv]
            have h4STF_eq : e'.2.2.1.forest = Insert.insert edge s.forest := by
              rw [h4STF, h3STF, he2STF.1, he1STF.1, hSTF]
            refine ⟨s', ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun hnot => absurd ⟨hv, hsep⟩ hnot⟩,
              h4E_eq, ?_, ?_, h4ST'F, h4ST'W, h4STF_eq, h4ET'F, h4ET'W⟩
            · intro g hg
              rw [h4wt]
              by_cases hge : g = edge
              · subst hge; simp
              · rw [Function.update_of_ne hge, h3wt, he2M, he1M]; exact hwt01 g hg
            · intro g hg
              rw [h4wt]
              by_cases hge : g = edge
              · subst hge; simp [s']
              · rw [Function.update_of_ne hge, h3wt, he2M, he1M]
                simpa [s', Finset.mem_insert, hge] using hwt0 g hg
    | deleteG edge =>
      dsimp only [dcsOfMSFMethods, callSTF] at hrun
      cases hrun with
      | liftBind _ _ wasInF _ hst1 hrun1 =>
        obtain ⟨he1M, he1ST', he1STF, he1ET'⟩ := hst1
        have hdel := (syncMSFDelete_valid_and_post (e₀ := _) (edge := edge)
          (by rw [he1M, hE]; exact hv)
          ⟨by rw [he1ST', he1M, hST'F],
           fun g hg => by rw [he1ST', he1M]; exact hST'W g (he1M ▸ hg)⟩
          ⟨by rw [he1ET', he1M, hET'F],
           fun g hg => by rw [he1ET', he1M]; exact hET'W g (he1M ▸ hg)⟩).2 hrun1
        obtain ⟨h2E, h2wt, h2ST'F, h2ST'W, h2STF, h2ET'F, h2ET'W⟩ := hdel
        let s' : DCSState n :=
          ⟨s.edges.erase edge, s.forest.erase edge,
           fun f hf => s.loopless f (Finset.mem_of_mem_erase hf),
           Finset.erase_subset_erase edge s.forest_subset,
           s.acyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset edge _))⟩
        have hSTF_eq : e'.2.2.1.forest = s.forest.erase edge := by
          rw [h2STF]
          by_cases hm : edge ∈ s.forest
          · exact (he1STF.2.1 (hSTF.symm ▸ hm)).2.trans (by rw [hSTF])
          · rw [(he1STF.2.2 (hSTF.symm ▸ hm)).2, hSTF, Finset.erase_eq_of_notMem hm]
        refine ⟨s', ⟨rfl, rfl⟩, by rw [h2E, he1M, hE], ?_, ?_, h2ST'F, h2ST'W,
          hSTF_eq, h2ET'F, h2ET'W⟩
        · intro g hg
          rw [h2wt, he1M]; exact hwt01 g (Finset.mem_of_mem_erase hg)
        · intro g hg
          rw [h2wt, he1M]
          have hne : g ≠ edge := Finset.ne_of_mem_erase hg
          simpa [s', Finset.mem_erase, hne] using hwt0 g (Finset.mem_of_mem_erase hg)
    | deleteF edge =>
      dsimp only [dcsOfMSFMethods, callSTF] at hrun
      cases hrun with
      | liftBind _ _ wasInF _ hst1 hrun1 =>
        obtain ⟨he1M, he1ST', he1STF, he1ET'⟩ := hst1
        cases wasInF with
        | false =>
          cases hrun1
          have hnotF : edge ∉ s.forest := fun hm => by
            cases (he1STF.2.1 (hSTF.symm ▸ hm)).1
          have he1F : _ = s.forest := (he1STF.2.2 (hSTF.symm ▸ hnotF)).2.trans hSTF
          refine ⟨s, ⟨rfl, fun hm => absurd hm hnotF, fun _ => ⟨rfl, rfl⟩⟩,
            by rw [he1M, hE], fun g hg => by rw [he1M]; exact hwt01 g hg,
            fun g hg => by rw [he1M]; exact hwt0 g hg,
            by rw [he1ST', he1M, hST'F],
            fun g hg => by rw [he1ST', he1M]; exact hST'W g (he1M ▸ hg),
            he1F, by rw [he1ET', he1M, hET'F],
            fun g hg => by rw [he1ET', he1M]; exact hET'W g (he1M ▸ hg)⟩
        | true =>
          have hedgeF : edge ∈ s.forest := by
            by_contra hnot
            cases (he1STF.2.2 (hSTF.symm ▸ hnot)).1
          have hedgeG : edge ∈ s.edges := s.forest_subset hedgeF
          have he1F : _ = s.forest.erase edge :=
            (he1STF.2.1 (hSTF.symm ▸ hedgeF)).2.trans (by rw [hSTF])
          dsimp only [PFunctor.FreeM.bind, ↓reduceIte] at hrun1
          obtain ⟨_, e₂, _, _, hrun2, hrun3, _⟩ :=
            StateTransitionSpec.clientRun_bind_iff.mp hrun1
          obtain ⟨_, e₃, _, _, hrun4, hrun5, _⟩ :=
            StateTransitionSpec.clientRun_bind_iff.mp hrun3
          cases hrun5
          have hdel := (syncMSFDelete_valid_and_post (e₀ := _) (edge := edge)
            (by rw [he1M, hE]; exact hedgeG)
            ⟨by rw [he1ST', he1M, hST'F],
             fun g hg => by rw [he1ST', he1M]; exact hST'W g (he1M ▸ hg)⟩
            ⟨by rw [he1ET', he1M, hET'F],
             fun g hg => by rw [he1ET', he1M]; exact hET'W g (he1M ▸ hg)⟩).2 hrun2
          obtain ⟨h2E, h2wt, h2ST'F, h2ST'W, h2STF, h2ET'F, h2ET'W⟩ := hdel
          have hins := (syncMSFInsert_valid_and_post (e₀ := e₂) (edge := edge) (w := 1)
            (s.loopless edge hedgeG) (by rw [h2E]; exact Finset.notMem_erase edge _)
            ⟨h2ST'F, h2ST'W⟩ ⟨h2ET'F, h2ET'W⟩).2 hrun4
          obtain ⟨h3E, h3wt, h3ST'F, h3ST'W, h3STF, h3ET'F, h3ET'W⟩ := hins
          let s' : DCSState n :=
            ⟨s.edges, s.forest.erase edge, s.loopless,
             (Finset.erase_subset edge _).trans s.forest_subset,
             s.acyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset edge _))⟩
          have h3E_eq : e'.1.edges = s.edges := by
            rw [h3E, h2E, he1M, hE, Finset.insert_erase hedgeG]
          refine ⟨s', ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun hnot => absurd hedgeF hnot⟩,
            h3E_eq, ?_, ?_, h3ST'F, h3ST'W, by rw [h3STF, h2STF, he1F], h3ET'F, h3ET'W⟩
          · intro g hg
            rw [h3wt]
            by_cases hge : g = edge
            · subst hge; simp
            · rw [Function.update_of_ne hge, h2wt, he1M]; exact hwt01 g hg
          · intro g hg
            rw [h3wt]
            by_cases hge : g = edge
            · subst hge; simp [s']
            · rw [Function.update_of_ne hge, h2wt, he1M]
              simpa [s', Finset.mem_erase, hge] using hwt0 g hg
    | findCutEdge v =>
      -- All queries in `findCutEdge` are read-only, so `e' = e` in every branch.
      have hsubFF' : s.forest ⊆ e.1.forest :=
        dcsBackendRep_forest_subset ⟨hE, hwt01, hwt0, hST'F, hST'W, hSTF, hET'F, hET'W⟩
      dsimp only [dcsOfMSFMethods, callSTF, callST', callETF'] at hrun
      cases hrun with
      | liftBind _ _ szF _ hst1 hrun1 =>
        obtain ⟨he1M, he1ST', ⟨he1STF, C_F, hCF_mem, hszF⟩, he1ET'⟩ := hst1
        have he1_eq : _ = e := Prod.ext he1M (Prod.ext he1ST' (Prod.ext he1STF he1ET'))
        rw [he1_eq] at hrun1
        dsimp only [PFunctor.FreeM.bind] at hrun1
        cases hrun1 with
        | liftBind _ _ szF' _ hst2 hrun2 =>
          obtain ⟨he2M, ⟨he2ST', C_F', hCF'_mem, hszF'⟩, he2R⟩ := hst2
          have he2_eq : _ = e := Prod.ext he2M (Prod.ext he2ST' he2R)
          rw [he2_eq] at hrun2
          dsimp only [PFunctor.FreeM.bind] at hrun2
          have hCF_sub : C_F ⊆ C_F' := fun u hu => by
            rw [hCF'_mem, hST'F]
            exact (hSTF ▸ (hCF_mem u).mp hu).mono (Finset.coe_subset.mpr hsubFF')
          change ℕ at szF szF'
          cases hbeq : (szF == szF') with
          | true =>
            have hsz : szF = szF' := beq_iff_eq.mp hbeq
            rw [hbeq] at hrun2
            cases hrun2
            have hCeq : C_F = C_F' := Finset.eq_of_subset_of_card_le hCF_sub
              (le_of_eq (hszF'.symm.trans (hsz.symm.trans hszF)))
            refine ⟨s, ⟨rfl, fun edge hedge a' b' hab => ?_⟩,
              hE, hwt01, hwt0, hST'F, hST'W, hSTF, hET'F, hET'W⟩
            have hjF' : Joins id (e.1.forest : Set _) a' b' :=
              e.1.spanning.joins edge (hE.symm ▸ hedge) a' b' hab
            have hiff : ∀ u, Joins id (s.forest : Set _) v u ↔
              Joins id (e.1.forest : Set _) v u := by
              intro u
              rw [← hSTF, ← hCF_mem, hCeq, hCF'_mem, hST'F]
            rw [hiff a', hiff b']
            exact ⟨fun h => h.trans hjF', fun h => h.trans hjF'.symm⟩
          | false =>
            have hsz : szF ≠ szF' := fun h => by simp [h] at hbeq
            rw [hbeq] at hrun2
            -- `C_F ⊂ C_F'`, so there exists a weight-1 edge in `e.1.forest` in `v`'s component.
            have hCneq : C_F ≠ C_F' := fun heq => hsz (by rw [hszF, hszF', heq])
            have hCdiff : (C_F' \ C_F).Nonempty := by
              rw [Finset.sdiff_nonempty]
              intro hsub; exact hCneq (Finset.Subset.antisymm hCF_sub hsub)
            obtain ⟨u₀, hu₀⟩ := hCdiff
            obtain ⟨hu₀F', hu₀notF⟩ := Finset.mem_sdiff.mp hu₀
            have hv_in : Joins id (e.1.forest : Set _) v u₀ := hST'F ▸ (hCF'_mem u₀).mp hu₀F'
            have hv_not : ¬Joins id (s.forest : Set _) v u₀ := fun hj =>
              hu₀notF ((hCF_mem u₀).mpr (hSTF.symm ▸ hj))
            obtain ⟨g₀, hg₀F', hcut₀⟩ :=
              hv_in.exists_mem_edgeCut (P := {u | Joins id (s.forest : Set _) v u})
                (Joins.refl v) hv_not
            obtain ⟨a₀, b₀, hab₀, ha₀, hb₀⟩ := Graph.mem_edgeCut_iff.mp hcut₀
            simp only [Set.mem_ofPred_eq] at ha₀ hb₀
            have hg₀_not_F : g₀ ∉ s.forest := fun hm =>
              hb₀ (ha₀.trans (Joins.of_mem (Finset.mem_coe.mpr hm) hab₀))
            have hg₀_wt : e.1.wt g₀ = 1 :=
              (hwt01 g₀ (hE ▸ e.1.spanning.subset (Finset.mem_coe.mp hg₀F'))).resolve_left
                fun h0 => hg₀_not_F
                  ((hwt0 g₀ (hE ▸ e.1.spanning.subset (Finset.mem_coe.mp hg₀F'))).mp h0)
            have ha₀_F' : Joins id (e.1.forest : Set _) v a₀ :=
              ha₀.mono (Finset.coe_subset.mpr hsubFF')
            cases hrun2 with
            | liftBind _ _ e'? _ hst3 hrun3 =>
              obtain ⟨he3M, he3ST', he3STF, he3ET', hmax⟩ := hst3
              have he3_eq : _ = e := Prod.ext he3M (Prod.ext he3ST' (Prod.ext he3STF he3ET'))
              rw [he3_eq] at hrun3
              cases e'? with
              | none =>
                exfalso
                exact hmax g₀ (hET'F.symm ▸ Finset.mem_coe.mp hg₀F') a₀ b₀ hab₀
                  (hET'F.symm ▸ ha₀_F')
              | some e0 =>
                obtain ⟨he0F', ⟨x₀, y₀, hxy₀, hvx₀⟩, hmax0⟩ := hmax
                have he0F'_m : e0 ∈ e.1.forest := hET'F ▸ he0F'
                have he0G : e0 ∈ s.edges := hE ▸ e.1.spanning.subset he0F'_m
                have hwt_e0_ge : 1 ≤ e.1.wt e0 := by
                  have hle := hmax0 g₀ (hET'F.symm ▸ Finset.mem_coe.mp hg₀F')
                    ⟨a₀, b₀, hab₀, hET'F.symm ▸ ha₀_F'⟩
                  rw [hET'W g₀ (Finset.mem_coe.mp hg₀F'), hET'W e0 he0F'_m, hg₀_wt] at hle
                  exact hle
                have he0_not_F : e0 ∉ s.forest := fun hm => by
                  have := (hwt0 e0 he0G).mpr hm; omega
                have hvp_F' : Joins id (e.1.forest : Set _) v (edgeEndpoints e0).1 ∧
                    Joins id (e.1.forest : Set _) v (edgeEndpoints e0).2 := by
                  have hvx₀' : Joins id (e.1.forest : Set _) v x₀ := hET'F ▸ hvx₀
                  have hxy_F' : Joins id (e.1.forest : Set _) x₀ y₀ :=
                    Joins.of_mem (Finset.mem_coe.mpr he0F'_m) hxy₀
                  rcases Sym2.eq_iff.mp ((edgeEndpoints_mk e0).trans hxy₀) with
                    ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact ⟨h1 ▸ hvx₀', h2 ▸ hvx₀'.trans hxy_F'⟩
                  · exact ⟨h1 ▸ hvx₀'.trans hxy_F', h2 ▸ hvx₀'⟩
                have hnot_both :
                    ¬(Joins id (s.forest : Set _) v (edgeEndpoints e0).1 ∧
                      Joins id (s.forest : Set _) v (edgeEndpoints e0).2) := by
                  rintro ⟨h1, h2⟩
                  have hj12 : Joins id (s.forest : Set _)
                      (edgeEndpoints e0).1 (edgeEndpoints e0).2 := h1.symm.trans h2
                  have hsub : (s.forest : Set (Sym2 (Fin n))) ⊆
                      (e.1.forest : Set (Sym2 (Fin n))) \ {e0} := fun g hg =>
                    ⟨hsubFF' hg, fun h => he0_not_F (h ▸ hg)⟩
                  exact (isAcyclic_iff.mp e.1.spanning.isAcyclic) e0 he0F'_m _ _
                    (edgeEndpoints_mk e0).symm (hj12.mono hsub)
                cases hrun3 with
                | liftBind _ _ hx _ hst4 hrun4 =>
                  obtain ⟨he4M, he4ST', ⟨he4STF, hx_iff⟩, he4ET'⟩ := hst4
                  have he4_eq : _ = e := Prod.ext he4M (Prod.ext he4ST' (Prod.ext he4STF he4ET'))
                  rw [he4_eq] at hrun4
                  cases hx with
                  | true =>
                    cases hrun4
                    have h1 : Joins id (s.forest : Set _) v (edgeEndpoints e0).1 :=
                      hSTF ▸ hx_iff.mp rfl
                    refine ⟨s, ⟨rfl, he0G, (edgeEndpoints e0).1, (edgeEndpoints e0).2,
                      (edgeEndpoints_mk e0).symm, h1, fun h2 => hnot_both ⟨h1, h2⟩⟩,
                      hE, hwt01, hwt0, hST'F, hST'W, hSTF, hET'F, hET'W⟩
                  | false =>
                    have h1not : ¬Joins id (s.forest : Set _) v (edgeEndpoints e0).1 := fun hj => by
                      cases (hx_iff.mpr (hSTF.symm ▸ hj))
                    cases hrun4 with
                    | liftBind _ _ hy _ hst5 hrun5 =>
                      obtain ⟨he5M, he5ST', ⟨he5STF, hy_iff⟩, he5ET'⟩ := hst5
                      have he5_eq : _ = e :=
                        Prod.ext he5M (Prod.ext he5ST' (Prod.ext he5STF he5ET'))
                      rw [he5_eq] at hrun5
                      cases hy with
                      | true =>
                        cases hrun5
                        have h2 : Joins id (s.forest : Set _) v (edgeEndpoints e0).2 :=
                          hSTF ▸ hy_iff.mp rfl
                        refine ⟨s, ⟨rfl, he0G, (edgeEndpoints e0).2, (edgeEndpoints e0).1,
                          (edgeEndpoints_mk e0).symm.trans Sym2.eq_swap, h2, h1not⟩,
                          hE, hwt01, hwt0, hST'F, hST'W, hSTF, hET'F, hET'W⟩
                      | false =>
                        cases hrun5 with
                        | liftBind _ _ eRes _ hst6 hrun6 =>
                          cases hrun6
                          obtain ⟨he6M, ⟨he6ST', hpos, _⟩, he6R⟩ := hst6
                          have he6_eq : e' = e := Prod.ext he6M (Prod.ext he6ST' he6R)
                          rw [he6_eq]
                          have hv_ne_p1 : v ≠ (edgeEndpoints e0).1 := fun heq =>
                            h1not (heq ▸ Joins.refl v)
                          obtain ⟨ec, hec_eq, hec_closest⟩ :=
                            hpos ⟨hv_ne_p1, hST'F.symm ▸ hvp_F'.1⟩
                          subst hec_eq
                          have hec_closest' :
                              IsClosestMaxPathEdge id e.1.forest e.1.wt v
                                (edgeEndpoints e0).1 ec := by
                            rw [isClosestMaxPathEdge_iff] at hec_closest ⊢
                            rw [hST'F] at hec_closest
                            obtain ⟨hecF, hnot, hmaxc, a', b', hab', hva', hpref⟩ := hec_closest
                            refine ⟨hecF, hnot, fun g hg hgn => ?_, a', b', hab', hva',
                              fun g hg hgn => ?_⟩
                            · rw [← hST'W g hg, ← hST'W ec hecF]; exact hmaxc g hg hgn
                            · rw [← hST'W g hg, ← hST'W ec hecF]; exact hpref g hg hgn
                          obtain ⟨hecF', a', b', hab', hva', hvb'⟩ :=
                            isClosestMaxPathEdge_crosses_component hsubFF' e.1.spanning.isAcyclic
                              (fun g hg => hwt01 g (hE ▸ e.1.spanning.subset hg))
                              (fun g hg => hwt0 g (hE ▸ e.1.spanning.subset hg))
                              hvp_F'.1 h1not hec_closest'
                          refine ⟨s, ⟨rfl, hE ▸ e.1.spanning.subset hecF', a', b', hab', hva',
                            hvb'⟩,
                            hE, hwt01, hwt0, hST'F, hST'W, hSTF, hET'F, hET'W⟩

/-- Additive charge on `dcsBackendSpec n` assigning cost `U_MSF` to dynamic MSF operations and
`U_Tree` to dynamic tree (ST/ET) operations. -/
@[expose] def dcsBackendCharge (n : ℕ) (U_MSF U_Tree : ℕ) :
    (dcsBackendSpec n).State → (dcsBackendSpec n).Op → ℕ :=
  sumCharge (fun _ _ => U_MSF)
    (sumCharge (fun _ _ => U_Tree)
      (sumCharge (fun _ _ => U_Tree) (fun _ _ => U_Tree)))

private theorem dcsBackendCharge_msf {n U_MSF U_Tree : ℕ}
    (st : (dcsBackendSpec n).State) (o : MSFOp n) :
    dcsBackendCharge n U_MSF U_Tree st (.inl o) = U_MSF := rfl

private theorem dcsBackendCharge_st' {n U_MSF U_Tree : ℕ}
    (st : (dcsBackendSpec n).State) (o : DynamicTreeOp n) :
    dcsBackendCharge n U_MSF U_Tree st (.inr (.inl o)) = U_Tree := rfl

private theorem dcsBackendCharge_stf {n U_MSF U_Tree : ℕ}
    (st : (dcsBackendSpec n).State) (o : DynamicTreeOp n) :
    dcsBackendCharge n U_MSF U_Tree st (.inr (.inr (.inl o))) = U_Tree := rfl

private theorem dcsBackendCharge_et' {n U_MSF U_Tree : ℕ}
    (st : (dcsBackendSpec n).State) (o : EulerTourOp n) :
    dcsBackendCharge n U_MSF U_Tree st (.inr (.inr (.inr o))) = U_Tree := rfl

private theorem totalCost_nil (n : ℕ) (ch : (dcsBackendSpec n).State → (dcsBackendSpec n).Op → ℕ)
    (e : (dcsBackendSpec n).State) :
    (dcsBackendSpec n).totalCostTranscript ch e [] = 0 :=
  StateTransitionSpec.totalCostTranscript_nil _ _ _

private theorem totalCost_cons (n : ℕ) (ch : (dcsBackendSpec n).State → (dcsBackendSpec n).Op → ℕ)
    (e : (dcsBackendSpec n).State) (st) (tr : (dcsBackendSpec n).Transcript) :
    (dcsBackendSpec n).totalCostTranscript ch e (st :: tr) =
      ch e st.op + (dcsBackendSpec n).totalCostTranscript ch st.nextState tr :=
  StateTransitionSpec.totalCostTranscript_cons _ _ _ _ _

private theorem syncMSFInsert_cost_le {n U_MSF U_Tree : ℕ} {e₀ e₁ : (dcsBackendSpec n).State}
    {edge : Sym2 (Fin n)} {w : ℕ} {a : Unit} {tr : (dcsBackendSpec n).Transcript}
    (hrun : (dcsBackendSpec n).ClientRun e₀ (syncMSFInsert edge w) a e₁ tr) :
    (dcsBackendSpec n).totalCostTranscript (dcsBackendCharge n U_MSF U_Tree) e₀ tr ≤
      U_MSF + 4 * U_Tree := by
  dsimp only [syncMSFInsert, callMSF] at hrun
  cases hrun with
  | liftBind _ _ res _ hstM h1 =>
    dsimp only [PFunctor.FreeM.bind] at h1
    rcases res with ⟨ev?, added⟩
    cases ev? with
    | none =>
      cases added with
      | false =>
        cases h1
        simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_msf]
        omega
      | true =>
        cases h1 with
        | liftBind _ _ _ _ _ h2 =>
          cases h2 with
          | liftBind _ _ _ _ _ h3 =>
            cases h3
            simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_msf, dcsBackendCharge_st',
              dcsBackendCharge_et']
            omega
    | some ev =>
      cases added with
      | false => exact False.elim hstM.1.2.2
      | true =>
        cases h1 with
        | liftBind _ _ _ _ _ h2 =>
          cases h2 with
          | liftBind _ _ _ _ _ h3 =>
            cases h3 with
            | liftBind _ _ _ _ _ h4 =>
              cases h4 with
              | liftBind _ _ _ _ _ h5 =>
                cases h5
                simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_msf,
                  dcsBackendCharge_st', dcsBackendCharge_et']
                omega

private theorem syncMSFDelete_cost_le {n U_MSF U_Tree : ℕ} {e₀ e₁ : (dcsBackendSpec n).State}
    {edge : Sym2 (Fin n)} {a : Unit} {tr : (dcsBackendSpec n).Transcript}
    (hrun : (dcsBackendSpec n).ClientRun e₀ (syncMSFDelete edge) a e₁ tr) :
    (dcsBackendSpec n).totalCostTranscript (dcsBackendCharge n U_MSF U_Tree) e₀ tr ≤
      U_MSF + 4 * U_Tree := by
  dsimp only [syncMSFDelete, callMSF] at hrun
  cases hrun with
  | liftBind _ _ res _ _ h1 =>
    dsimp only [PFunctor.FreeM.bind] at h1
    rcases res with ⟨wasInF, rep?⟩
    cases wasInF with
    | false =>
      cases h1
      simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_msf]
      omega
    | true =>
      cases rep? with
      | none =>
        cases h1 with
        | liftBind _ _ _ _ _ h2 =>
          cases h2 with
          | liftBind _ _ _ _ _ h3 =>
            cases h3
            simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_msf, dcsBackendCharge_st',
              dcsBackendCharge_et']
            omega
      | some _ =>
        cases h1 with
        | liftBind _ _ _ _ _ h2 =>
          cases h2 with
          | liftBind _ _ _ _ _ h3 =>
            cases h3 with
            | liftBind _ _ _ _ _ h4 =>
              cases h4 with
              | liftBind _ _ _ _ _ h5 =>
                cases h5
                simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_msf,
                  dcsBackendCharge_st', dcsBackendCharge_et']
                omega

/-- Every `dcsModuleOfMSF` method incurs at most `2 * U_MSF + 10 * U_Tree` cost (`O(1)` MSF ops
plus `O(log n)` additive tree overhead, Lemma `lemma:reducetoMSF`). -/
theorem dcsModuleOfMSF_cost_le {n U_MSF U_Tree : ℕ} {e₀ e₁ : (dcsBackendSpec n).State}
    (o : DCSOp n) {a : o.Result} {tr : (dcsBackendSpec n).Transcript}
    (hrun : (dcsBackendSpec n).ClientRun e₀ (dcsOfMSFMethods n o) a e₁ tr) :
    (dcsBackendSpec n).totalCostTranscript (dcsBackendCharge n U_MSF U_Tree) e₀ tr ≤
      2 * U_MSF + 10 * U_Tree := by
  have hbind_cost : ∀ {α β : Type} {p : (dcsBackendSpec n).Client α}
      {k : α → (dcsBackendSpec n).Client β} {st₀ st₁ : (dcsBackendSpec n).State}
      {b : β} {tr₀ : (dcsBackendSpec n).Transcript}
      (h : (dcsBackendSpec n).ClientRun st₀ (p >>= k) b st₁ tr₀),
      ∃ x st_m tr₁ tr₂, (dcsBackendSpec n).ClientRun st₀ p x st_m tr₁ ∧
        (dcsBackendSpec n).ClientRun st_m (k x) b st₁ tr₂ ∧
        (dcsBackendSpec n).totalCostTranscript (dcsBackendCharge n U_MSF U_Tree) st₀ tr₀ =
          (dcsBackendSpec n).totalCostTranscript (dcsBackendCharge n U_MSF U_Tree) st₀ tr₁ +
          (dcsBackendSpec n).totalCostTranscript (dcsBackendCharge n U_MSF U_Tree) st_m tr₂ := by
    intro α β p k st₀ st₁ b tr₀ h
    obtain ⟨x, st_m, tr₁, tr₂, h1, h2, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp h
    refine ⟨x, st_m, tr₁, tr₂, h1, h2, ?_⟩
    exact StateTransitionSpec.totalCostTranscript_append _ h1.validTranscript _
  cases o with
  | insertG edge =>
    have := syncMSFInsert_cost_le (U_MSF := U_MSF) (U_Tree := U_Tree) hrun
    omega
  | insertF edge =>
    dsimp only [dcsOfMSFMethods, callSTF] at hrun
    cases hrun with
    | liftBind _ _ same _ _ h1 =>
      dsimp only [PFunctor.FreeM.bind] at h1
      cases same with
      | true =>
        cases h1
        simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_stf]
        omega
      | false =>
        cases h1 with
        | liftBind _ _ _ _ _ h2 =>
          dsimp only [PFunctor.FreeM.bind] at h2
          obtain ⟨_, _, _, _, hd, h3, hcost1⟩ := hbind_cost h2
          obtain ⟨_, _, _, _, hi, h4, hcost2⟩ := hbind_cost h3
          cases h4
          have hcd := syncMSFDelete_cost_le (U_MSF := U_MSF) (U_Tree := U_Tree) hd
          have hci := syncMSFInsert_cost_le (U_MSF := U_MSF) (U_Tree := U_Tree) hi
          simp only [totalCost_cons, totalCost_nil, hcost1, hcost2, dcsBackendCharge_stf] at *
          omega
  | deleteG edge =>
    dsimp only [dcsOfMSFMethods, callSTF] at hrun
    cases hrun with
    | liftBind _ _ _ _ _ h1 =>
      dsimp only [PFunctor.FreeM.bind] at h1
      have hcd := syncMSFDelete_cost_le (U_MSF := U_MSF) (U_Tree := U_Tree) h1
      simp only [totalCost_cons, dcsBackendCharge_stf]
      omega
  | deleteF edge =>
    dsimp only [dcsOfMSFMethods, callSTF] at hrun
    cases hrun with
    | liftBind _ _ wasInF _ _ h1 =>
      dsimp only [PFunctor.FreeM.bind] at h1
      cases wasInF with
      | false =>
        cases h1
        simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_stf]
        omega
      | true =>
        obtain ⟨_, _, _, _, hd, h2, hcost1⟩ := hbind_cost h1
        obtain ⟨_, _, _, _, hi, h3, hcost2⟩ := hbind_cost h2
        cases h3
        have hcd := syncMSFDelete_cost_le (U_MSF := U_MSF) (U_Tree := U_Tree) hd
        have hci := syncMSFInsert_cost_le (U_MSF := U_MSF) (U_Tree := U_Tree) hi
        simp only [totalCost_cons, totalCost_nil, hcost1, hcost2, dcsBackendCharge_stf] at *
        omega
  | findCutEdge v =>
    dsimp only [dcsOfMSFMethods, callSTF, callST', callETF'] at hrun
    cases hrun with
    | liftBind _ _ szF _ _ h1 =>
      dsimp only [PFunctor.FreeM.bind] at h1
      cases h1 with
      | liftBind _ _ szF' _ _ h2 =>
        dsimp only [PFunctor.FreeM.bind] at h2
        change ℕ at szF szF'
        cases hbeq : (szF == szF') with
        | true =>
          rw [hbeq] at h2
          cases h2
          simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_stf, dcsBackendCharge_st']
          omega
        | false =>
          rw [hbeq] at h2
          cases h2 with
          | liftBind _ _ e'? _ _ h3 =>
            dsimp only [PFunctor.FreeM.bind] at h3
            cases e'? with
            | none =>
              cases h3
              simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_stf, dcsBackendCharge_st',
                dcsBackendCharge_et']
              omega
            | some e' =>
              cases h3 with
              | liftBind _ _ hx _ _ h4 =>
                dsimp only [PFunctor.FreeM.bind] at h4
                cases hx with
                | true =>
                  cases h4
                  simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_stf,
                    dcsBackendCharge_st', dcsBackendCharge_et']
                  omega
                | false =>
                  cases h4 with
                  | liftBind _ _ hy _ _ h5 =>
                    dsimp only [PFunctor.FreeM.bind] at h5
                    cases hy with
                    | true =>
                      cases h5
                      simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_stf,
                        dcsBackendCharge_st', dcsBackendCharge_et']
                      omega
                    | false =>
                      cases h5 with
                      | liftBind _ _ _ _ _ h6 =>
                        cases h6
                        simp only [totalCost_cons, totalCost_nil, dcsBackendCharge_stf,
                          dcsBackendCharge_st', dcsBackendCharge_et']
                        omega

/-- **Lemma `lemma:reducetoMSF` (Part 2, Worst-Case Bound)**: any worst-case `U_MSF` dynamic MSF
realization plus `U_Tree` dynamic-tree and Euler-tour realizations yield a worst-case
`2 * U_MSF + 10 * U_Tree` DCS realization. -/
theorem dcsModuleOfMSF_bound {n U_MSF U_Tree : ℕ}
    {C₁ C₂ C₃ C₄ τ₁ τ₂ τ₃ τ₄ : Type}
    {exec₁ : Execution (msfSpec n) C₁ τ₁}
    {exec₂ : Execution (dynamicTreeSpec n) C₂ τ₂}
    {exec₃ : Execution (dynamicTreeSpec n) C₃ τ₃}
    {exec₄ : Execution (eulerTourSpec n) C₄ τ₄}
    (R₁ : StateTransitionImpl (msfSpec n) exec₁)
    (R₂ : StateTransitionImpl (dynamicTreeSpec n) exec₂)
    (R₃ : StateTransitionImpl (dynamicTreeSpec n) exec₃)
    (R₄ : StateTransitionImpl (eulerTourSpec n) exec₄)
    {w₁ : τ₁ → ℕ} {w₂ : τ₂ → ℕ} {w₃ : τ₃ → ℕ} {w₄ : τ₄ → ℕ}
    (B₁ : Bound R₁ w₁ (fun _ _ => U_MSF))
    (B₂ : Bound R₂ w₂ (fun _ _ => U_Tree))
    (B₃ : Bound R₃ w₃ (fun _ _ => U_Tree))
    (B₄ : Bound R₄ w₄ (fun _ _ => U_Tree)) :
    Bound ((dcsModuleOfMSF n).realize (implProd R₁ (implProd R₂ (implProd R₃ R₄))))
      (total (sumWeight w₁ (sumWeight w₂ (sumWeight w₃ w₄))))
      (fun _ _ => 2 * U_MSF + 10 * U_Tree) := by
  have hBprod : Bound (implProd R₁ (implProd R₂ (implProd R₃ R₄)))
      (sumWeight w₁ (sumWeight w₂ (sumWeight w₃ w₄))) (dcsBackendCharge n U_MSF U_Tree) :=
    boundProd B₁ (boundProd B₂ (boundProd B₃ B₄))
  intro s c o a c' ts hr hv he
  refine (dcsModuleOfMSF n).bound_demonic _ hBprod (fun _ _ => 2 * U_MSF + 10 * U_Tree) ?_ hr hv he
  intro s₀ e₀ o₀ a₀ e₁ tr _ _ hrun
  exact dcsModuleOfMSF_cost_le o₀ hrun

/-- **Lemma `lemma:reducetoMSF` (Part 2, Amortized Bound)**: any amortized `U_MSF` dynamic MSF
realization plus worst-case (or amortized) `U_Tree` ST/ET realizations yield a native amortized
`2 * U_MSF + 10 * U_Tree` DCS realization. -/
theorem dcsModuleOfMSF_amortized {n U_MSF U_Tree : ℕ}
    {C₁ C₂ C₃ C₄ τ₁ τ₂ τ₃ τ₄ : Type}
    {exec₁ : Execution (msfSpec n) C₁ τ₁}
    {exec₂ : Execution (dynamicTreeSpec n) C₂ τ₂}
    {exec₃ : Execution (dynamicTreeSpec n) C₃ τ₃}
    {exec₄ : Execution (eulerTourSpec n) C₄ τ₄}
    (R₁ : StateTransitionImpl (msfSpec n) exec₁)
    (R₂ : StateTransitionImpl (dynamicTreeSpec n) exec₂)
    (R₃ : StateTransitionImpl (dynamicTreeSpec n) exec₃)
    (R₄ : StateTransitionImpl (eulerTourSpec n) exec₄)
    {w₁ : τ₁ → ℕ} {w₂ : τ₂ → ℕ} {w₃ : τ₃ → ℕ} {w₄ : τ₄ → ℕ}
    {Φ₁ : MSFState n → C₁ → ℕ}
    {Φ₂ : DynamicTreeState n → C₂ → ℕ}
    {Φ₃ : DynamicTreeState n → C₃ → ℕ}
    {Φ₄ : DynamicTreeState n → C₄ → ℕ}
    (A₁ : Amortized R₁ w₁ Φ₁ (fun _ _ => U_MSF))
    (A₂ : Amortized R₂ w₂ Φ₂ (fun _ _ => U_Tree))
    (A₃ : Amortized R₃ w₃ Φ₃ (fun _ _ => U_Tree))
    (A₄ : Amortized R₄ w₄ Φ₄ (fun _ _ => U_Tree)) :
    Amortized ((dcsModuleOfMSF n).realize (implProd R₁ (implProd R₂ (implProd R₃ R₄))))
      (total (sumWeight w₁ (sumWeight w₂ (sumWeight w₃ w₄))))
      (liftPotential (dcsModuleOfMSF n) (implProd R₁ (implProd R₂ (implProd R₃ R₄)))
        (fun st cc =>
          Φ₁ st.1 cc.1 + (Φ₂ st.2.1 cc.2.1 + (Φ₃ st.2.2.1 cc.2.2.1 + Φ₄ st.2.2.2 cc.2.2.2))))
      (fun _ _ => 2 * U_MSF + 10 * U_Tree) := by
  have hAprod := amortizedProd A₁ (amortizedProd A₂ (amortizedProd A₃ A₄))
  refine module_amortized_lift (dcsModuleOfMSF n) _ hAprod (fun _ _ => 2 * U_MSF + 10 * U_Tree) ?_
  intro s e o a e' tr _ _ hrun
  exact dcsModuleOfMSF_cost_le o hrun

/-- Any all-empty DCS and backend states satisfy `dcsBackendRep` (non-vacuity). -/
theorem dcsBackendRep_of_empty {n : ℕ} {s : DCSState n} {e : (dcsBackendSpec n).State}
    (hsE : s.edges = ∅) (hsF : s.forest = ∅) (hM : e.1.edges = ∅) (hMF : e.1.forest = ∅)
    (hST' : e.2.1.forest = ∅) (hSTF : e.2.2.1.forest = ∅) (hET' : e.2.2.2.forest = ∅) :
    dcsBackendRep s e := by
  refine ⟨by rw [hM, hsE], by simp [hsE], by simp [hsE],
    by rw [hST', hMF], by simp [hMF], by rw [hSTF, hsF],
    by rw [hET', hMF], by simp [hMF]⟩

/-- The representation relation of `dcsModuleOfMSF` is `dcsBackendRep`. -/
theorem dcsModuleOfMSF_rep_iff {n : ℕ} {s : DCSState n} {e : (dcsBackendSpec n).State} :
    (dcsModuleOfMSF n).rep s e ↔ dcsBackendRep s e := by
  unfold dcsModuleOfMSF; rfl

end DCStoMSF


end Papers.arxiv_2509_05157
